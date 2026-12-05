module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Yu. Osipenko, "Optimal recovery of
   linear operators from information of random functions", arXiv:2405.11363v1,
   https://arxiv.org/abs/2405.11363v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11363.Defs
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution

/-!
# Whole-Line Sobolev Spaces $W_2^r(\mathbb{R})$ and Fourier Parseval Equivalence

This module develops the genuine whole-line $L_2$ Sobolev space $W_2^r(\mathbb{R}; \mathbb{C})$
using `TauCeti.HasWeakLineDerivOn`, establishes its exact equivalence with the angular-frequency
weighted $L_2$ subspace and ellipsoid under `Papers.arxiv_2405_11363.fourierL2`, proves equivalence
with classical representatives whose $(r - 1)$-th derivative is locally absolutely continuous and
whose $r$-th derivative lies in $L_2(\mathbb{R})$, and derives the pointwise boundedness of
continuous representatives for $r \ge 1$.

## Main declarations

* **Fourier dilation and weak-derivative equivalence**:
  `Papers.arxiv_2405_11363.coeFn_fourierL2_eq_dilate`,
  `Papers.arxiv_2405_11363.coeFn_fourier_eq_dilate_fourierL2`,
  `Papers.arxiv_2405_11363.hasWeakLineDerivOn_iff_fourierL2`.
* **Whole-line Sobolev space $W_2^r(\mathbb{R})$ and derivatives**:
  `Papers.arxiv_2405_11363.MemSobolevW2`, `Papers.arxiv_2405_11363.memSobolevW2_zero`,
  `Papers.arxiv_2405_11363.memSobolevW2_succ`, `Papers.arxiv_2405_11363.sobolevSubspaceW2`,
  `Papers.arxiv_2405_11363.sobolevSubspaceW2_def`,
  `Papers.arxiv_2405_11363.mem_sobolevSubspaceW2_iff`,
  `Papers.arxiv_2405_11363.sobolevDerivLp`, `Papers.arxiv_2405_11363.sobolevDerivLp_def`,
  `Papers.arxiv_2405_11363.sobolevDerivLp_zero`,
  `Papers.arxiv_2405_11363.memSobolevW2_iff_memLp_pow_mul_fourierL2`,
  `Papers.arxiv_2405_11363.memSobolevW2_of_le`,
  `Papers.arxiv_2405_11363.coeFn_fourierL2_sobolevDerivLp`,
  `Papers.arxiv_2405_11363.fourierL2_sobolevDerivLp`,
  `Papers.arxiv_2405_11363.sobolevDerivLp_one_hasWeakLineDerivOn`,
  `Papers.arxiv_2405_11363.hasWeakLineDerivOn_sobolevDerivLp`,
  `Papers.arxiv_2405_11363.sobolevDerivLp_add_order`, `Papers.arxiv_2405_11363.sobolevDerivLp_succ`,
  `Papers.arxiv_2405_11363.sobolevDerivLp_memSobolevW2`,
  `Papers.arxiv_2405_11363.norm_sq_sobolevDerivLp_eq`,
  `Papers.arxiv_2405_11363.zero_memSobolevW2`, `Papers.arxiv_2405_11363.MemSobolevW2.add`,
  `Papers.arxiv_2405_11363.MemSobolevW2.neg`, `Papers.arxiv_2405_11363.MemSobolevW2.sub`,
  `Papers.arxiv_2405_11363.MemSobolevW2.smul`, `Papers.arxiv_2405_11363.sobolevDerivLp_zero_fun`,
  `Papers.arxiv_2405_11363.sobolevDerivLp_add`, `Papers.arxiv_2405_11363.sobolevDerivLp_neg`,
  `Papers.arxiv_2405_11363.sobolevDerivLp_sub`, `Papers.arxiv_2405_11363.sobolevDerivLp_smul`,
  `Papers.arxiv_2405_11363.sobolevBallW2`, `Papers.arxiv_2405_11363.sobolevBallW2_def`,
  `Papers.arxiv_2405_11363.mem_sobolevBallW2_iff`,
  `Papers.arxiv_2405_11363.mem_sobolevBallW2_iff_sq`,
  `Papers.arxiv_2405_11363.zero_mem_sobolevBallW2`,
  `Papers.arxiv_2405_11363.memSobolevW2_iff_memWeightedL2Subspace`,
  `Papers.arxiv_2405_11363.mem_sobolevBallW2_iff_mem_weightedL2Ellipsoid`,
  `Papers.arxiv_2405_11363.image_fourierL2_sobolevSubspaceW2`,
  `Papers.arxiv_2405_11363.image_fourierL2_sobolevBallW2`.
* **Classical locally absolutely continuous characterization**:
  `Papers.arxiv_2405_11363.coeFn_sobolevDerivLp_ae_eq_iteratedDeriv`,
  `Papers.arxiv_2405_11363.exists_locallyAC_of_memSobolevW2`,
  `Papers.arxiv_2405_11363.memSobolevW2_iff_exists_locallyAC`.
* **Bounded continuous representative for $r \ge 1$**:
  `Papers.arxiv_2405_11363.exists_continuous_bounded_of_memSobolevW2_one`.

## Source correspondence

Read against `main.tex` (Section 3, lines 416–438):

* Whole-line Sobolev space $\mathcal{W}_2^r(\mathbb{R})$ (lines 416–417):
  `MemSobolevW2`, `sobolevSubspaceW2`, `memSobolevW2_iff_exists_locallyAC`,
  `memSobolevW2_iff_memWeightedL2Subspace`.
* Unit Sobolev ball $W_2^r(\mathbb{R})$ (line 418):
  `sobolevBallW2`, `mem_sobolevBallW2_iff_mem_weightedL2Ellipsoid`.
* Sobolev derivatives $x^{(k)}$ and Parseval norm identity (lines 432–436):
  `sobolevDerivLp`, `coeFn_fourierL2_sobolevDerivLp`, `norm_sq_sobolevDerivLp_eq`.

-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace FourierTransform LineDeriv SchwartzMap ContDiff
open scoped Distributions

namespace Papers.arxiv_2405_11363

section Helpers

private theorem pow_mul_le_norm_add_pow_mul (k r : ℕ) (hkr : k ≤ r) (t : ℝ) (z : ℂ) :
    ‖(Complex.I * (t : ℂ)) ^ k * z‖ ≤ ‖z‖ + ‖(Complex.I * (t : ℂ)) ^ r * z‖ := by
  have hpow : ‖(Complex.I * (t : ℂ)) ^ k‖ ≤ 1 + ‖(Complex.I * (t : ℂ)) ^ r‖ := by
    simp only [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases le_or_gt |t| 1 with h1 | h1
    · exact (pow_le_one₀ (abs_nonneg t) h1).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ h1.le hkr).trans (le_add_of_nonneg_left zero_le_one)
  calc
    ‖(Complex.I * (t : ℂ)) ^ k * z‖ = ‖(Complex.I * (t : ℂ)) ^ k‖ * ‖z‖ := norm_mul _ _
    _ ≤ (1 + ‖(Complex.I * (t : ℂ)) ^ r‖) * ‖z‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg z)
    _ = ‖z‖ + ‖(Complex.I * (t : ℂ)) ^ r * z‖ := by rw [add_mul, one_mul, norm_mul]

private theorem memLp_pow_mul_of_le {g : ℝ → ℂ} (hg : MemLp g 2 volume) {k r : ℕ} (hkr : k ≤ r)
    (hr : MemLp (fun t : ℝ ↦ (Complex.I * (t : ℂ)) ^ r * g t) 2 volume) :
    MemLp (fun t : ℝ ↦ (Complex.I * (t : ℂ)) ^ k * g t) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (Complex.I * (t : ℂ)) ^ k * g t) volume :=
    ((continuous_const.mul Complex.continuous_ofReal).pow k).measurable.aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  have hsum : MemLp (fun t : ℝ ↦ ‖g t‖ + ‖(Complex.I * (t : ℂ)) ^ r * g t‖) 2 volume :=
    hg.norm.add hr.norm
  exact hsum.mono' hmeas (.of_forall fun t ↦ pow_mul_le_norm_add_pow_mul k r hkr t (g t))

private theorem norm_I_mul_ofReal_pow_sq (k : ℕ) (t : ℝ) :
    ‖(Complex.I * (t : ℂ)) ^ k‖ ^ 2 = t ^ (2 * k) := by
  rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    ← pow_mul, mul_comm k 2, pow_mul, sq_abs, ← pow_mul, mul_comm 2 k]

private theorem hasTemperateGrowth_ofReal_pow (k : ℕ) :
    (fun ξ : ℝ ↦ ((ξ : ℂ) ^ k)).HasTemperateGrowth := by
  have hc : (Complex.ofRealCLM ∘ fun ξ : ℝ ↦ ξ ^ k).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (Function.HasTemperateGrowth.id.pow k)
  simpa [Function.comp_def] using hc

private theorem hasCompactSupport_lineDerivOp_one {φ : 𝓢(ℝ, ℝ)}
    (hφ : HasCompactSupport (φ : ℝ → ℝ)) :
    HasCompactSupport (⇑(∂_{(1 : ℝ)} φ : 𝓢(ℝ, ℝ))) := by
  refine HasCompactSupport.of_support_subset_isCompact hφ.isCompact fun t ht ↦ ?_
  rw [Function.mem_support] at ht
  by_contra hnot; apply ht
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hzero : (φ : ℝ → ℝ) =ᶠ[𝓝 t] 0 := by
    filter_upwards [(isClosed_tsupport (φ : ℝ → ℝ)).isOpen_compl.mem_nhds hnot] with s hs
    exact image_eq_zero_of_notMem_tsupport hs
  simp [hzero.fderiv_eq]

private theorem integrableOn_Ioo_of_memLp_two (g : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) :
    IntegrableOn (g : ℝ → ℂ) (Ioo a b) volume := by
  have hfin : Fact (volume (Ioo a b) < (⊤ : ℝ≥0∞)) := ⟨measure_Ioo_lt_top⟩
  rw [IntegrableOn, ← memLp_one_iff_integrable]
  exact ((Lp.memLp g).restrict (Ioo a b)).mono_exponent (by norm_num)

private theorem lp_norm_sq_eq_integral_norm_sq (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ t : ℝ, ‖(g : ℝ → ℂ) t‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun t ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g t))

private theorem setIntegral_norm_Ioo_le_norm_Lp (g : Lp ℂ 2 (volume : Measure ℝ)) {a b : ℝ}
    (hlen : b - a = 1) : ∫ s in Ioo a b, ‖(g : ℝ → ℂ) s‖ ≤ ‖g‖ := by
  rcases eq_or_lt_of_le (norm_nonneg g) with h0 | hpos
  · have hg0 : g = 0 := norm_eq_zero.mp h0.symm
    have hae : (fun s ↦ ‖(g : ℝ → ℂ) s‖) =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ))] with s _
      simp [hg0]
    rw [integral_congr_ae hae, integral_zero, ← h0]
  · have hgi1 := (integrableOn_Ioo_of_memLp_two g a b).norm
    have hgi2 : Integrable (fun s : ℝ ↦ ‖(g : ℝ → ℂ) s‖ ^ 2) volume := by
      simpa using (Lp.memLp g).integrable_norm_rpow (by norm_num) (by norm_num)
    have hvol : volume.real (Ioo a b) = 1 := by simp [Measure.real, hlen]
    have hmul : (2 * ‖g‖) * ∫ s in Ioo a b, ‖(g : ℝ → ℂ) s‖ ≤ (2 * ‖g‖) * ‖g‖ := by
      calc (2 * ‖g‖) * ∫ s in Ioo a b, ‖(g : ℝ → ℂ) s‖
          = ∫ s in Ioo a b, 2 * ‖g‖ * ‖(g : ℝ → ℂ) s‖ := by rw [← integral_const_mul]
        _ ≤ ∫ s in Ioo a b, (‖g‖ ^ 2 + ‖(g : ℝ → ℂ) s‖ ^ 2) := by
              refine setIntegral_mono_on (hgi1.const_mul (2 * ‖g‖))
                ((integrableOn_const measure_Ioo_lt_top.ne).add hgi2.integrableOn)
                measurableSet_Ioo fun s _ ↦ two_mul_le_add_sq ‖g‖ ‖(g : ℝ → ℂ) s‖
        _ = (∫ _ in Ioo a b, ‖g‖ ^ 2) + ∫ s in Ioo a b, ‖(g : ℝ → ℂ) s‖ ^ 2 :=
              integral_add (integrableOn_const measure_Ioo_lt_top.ne) hgi2.integrableOn
        _ ≤ 1 * ‖g‖ ^ 2 + ∫ s : ℝ, ‖(g : ℝ → ℂ) s‖ ^ 2 :=
              add_le_add (by rw [setIntegral_const, hvol, smul_eq_mul])
                (setIntegral_le_integral hgi2 (.of_forall fun _ ↦ sq_nonneg _))
        _ = (2 * ‖g‖) * ‖g‖ := by rw [one_mul, ← lp_norm_sq_eq_integral_norm_sq g]; ring
    exact le_of_mul_le_mul_left hmul (by positivity)

private theorem coe_sub_one_nat_eq (m : ℕ) : ((m : ℕ∞ω) + 1) - 1 = (m : ℕ∞ω) := by
  have h : (↑((m + 1) - 1 : ℕ) : ℕ∞ω) = ((m + 1 : ℕ) : ℕ∞ω) - 1 := by
    change (((((m + 1) - 1 : ℕ) : ℕ∞) : ℕ∞ω)) =
      (((m + 1 : ℕ) : ℕ∞) : ℕ∞ω) - ((1 : ℕ∞) : ℕ∞ω)
    rw [ENat.natCast_sub (m + 1) 1, WithTop.coe_sub]; rfl
  simpa [Nat.cast_succ] using h.symm

end Helpers

section FourierDilationAndWeakDeriv

/-- Pointwise a.e. dilation relation between `OptimalRecovery.fourierL2` and Mathlib's
`L²` Fourier transform `𝓕`:
`(fourierL2 u) t = (𝓕 u) ((2π)⁻¹ * t)` almost everywhere. -/
theorem coeFn_fourierL2_eq_dilate (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(fourierL2 u) : ℝ → ℂ) =ᵐ[volume]
      fun t ↦ (⇑(𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ((2 * Real.pi)⁻¹ * t) := by
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have hsmul := Lp.coeFn_smul ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
    (Lp.bochnerPlancherelEquivReal ℂ u)
  have hdil := Lp.coeFn_dilateLinearIsometryEquiv (E := ℝ) (H := ℂ) (2 * Real.pi)⁻¹ hc
    (𝓕 u : Lp ℂ 2 (volume : Measure ℝ))
  filter_upwards [hsmul, hdil] with t ht1 ht2
  rw [fourierL2_apply, ht1, Pi.smul_apply, Lp.bochnerPlancherelEquivReal_def,
    Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
  change ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) •
      (⇑(Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹ hc
        (Lp.fourierTransformₗᵢ ℝ ℂ u)) : ℝ → ℂ) t =
      (⇑(𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ((2 * Real.pi)⁻¹ * t)
  have hfu : Lp.fourierTransformₗᵢ ℝ ℂ u = (𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) := rfl
  rw [hfu, ht2]
  simp only [Module.finrank_self, Nat.cast_one, smul_eq_mul, Complex.real_smul]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hcoeff : Real.sqrt (2 * Real.pi) * |(2 * Real.pi)⁻¹| ^ ((1 : ℝ) / 2) = 1 := by
    rw [abs_of_pos (inv_pos.mpr hpi), Real.inv_rpow hpi.le, Real.sqrt_eq_rpow,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hpi _).ne']
  rw [← mul_assoc, ← Complex.ofReal_mul, hcoeff, Complex.ofReal_one, one_mul]

/-- Inverse dilation relation between Mathlib's `L²` Fourier transform `𝓕` and `fourierL2`:
`(𝓕 u) ξ = (fourierL2 u) ((2π) * ξ)` almost everywhere. -/
theorem coeFn_fourier_eq_dilate_fourierL2 (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (⇑(fourierL2 u) : ℝ → ℂ) ((2 * Real.pi) * ξ) := by
  have hc : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ (2 * Real.pi) • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hc
  filter_upwards [hqmp.ae_eq_comp (coeFn_fourierL2_eq_dilate u)] with ξ hξ
  dsimp only [Function.comp_apply, smul_eq_mul] at hξ
  rw [hξ, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

private theorem fourier_iterated_lineDerivOp_eq (T : 𝓢'(ℝ, ℂ)) (k : ℕ) :
    𝓕 ((∂_{(1 : ℝ)}^[k]) T) =
      (2 * Real.pi * Complex.I) ^ k •
        TemperedDistribution.smulLeftCLM ℂ (fun ξ : ℝ ↦ (ξ : ℂ) ^ k) (𝓕 T) := by
  induction k with
  | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, one_smul]
      change 𝓕 T = TemperedDistribution.smulLeftCLM ℂ (fun _ : ℝ ↦ (1 : ℂ)) (𝓕 T)
      rw [TemperedDistribution.smulLeftCLM_const, one_smul]
  | succ k ih =>
      rw [Function.iterate_succ_apply', TemperedDistribution.fourier_lineDerivOp_eq, ih]
      have htg1 : (fun ξ : ℝ ↦ ((inner ℝ ξ (1 : ℝ) : ℝ) : ℂ)).HasTemperateGrowth := by
        change (Complex.ofReal ∘ fun ξ : ℝ ↦ inner ℝ ξ (1 : ℝ)).HasTemperateGrowth
        exact Complex.ofRealCLM.hasTemperateGrowth.comp (by fun_prop)
      have htg2 : (fun ξ : ℝ ↦ (ξ : ℂ) ^ k).HasTemperateGrowth :=
        hasTemperateGrowth_ofReal_pow k
      rw [ContinuousLinearMap.map_smul, smul_smul, ← pow_succ',
        TemperedDistribution.smulLeftCLM_smulLeftCLM_apply htg2 htg1]
      have hmul :
          ((fun ξ : ℝ ↦ (ξ : ℂ) ^ k) * fun ξ : ℝ ↦ ((inner ℝ ξ (1 : ℝ) : ℝ) : ℂ)) =
            fun ξ : ℝ ↦ (ξ : ℂ) ^ (k + 1) := by
        ext ξ
        simp [pow_succ]
      rw [hmul]

private theorem fourier_iterated_lineDerivOp_toTemperedDistribution_iff_fourierL2
    (k : ℕ) (x y : Lp ℂ 2 (volume : Measure ℝ)) :
    𝓕 ((∂_{(1 : ℝ)}^[k]) (Lp.toTemperedDistribution x)) = 𝓕 (Lp.toTemperedDistribution y) ↔
      (⇑(fourierL2 y) : ℝ → ℂ) =ᵐ[volume]
        fun t ↦ (Complex.I * (t : ℂ)) ^ k * (fourierL2 x : ℝ → ℂ) t := by
  have htg : (fun ξ : ℝ ↦ (ξ : ℂ) ^ k).HasTemperateGrowth := hasTemperateGrowth_ofReal_pow k
  have hsmul_apply : ∀ ψ : 𝓢(ℝ, ℂ),
      ((2 * Real.pi * Complex.I) ^ k •
          TemperedDistribution.smulLeftCLM ℂ (fun ξ : ℝ ↦ (ξ : ℂ) ^ k)
            ((𝓕 x : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ))) ψ =
        ∫ ξ : ℝ, ψ ξ • ((2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k *
          (⇑(𝓕 x : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) := by
    intro ψ
    have h1 := Lp.smulLeftCLM_toTemperedDistribution_apply (F := ℂ) htg
      (𝓕 x : Lp ℂ 2 (volume : Measure ℝ)) ψ
    change (2 * Real.pi * Complex.I) ^ k •
        TemperedDistribution.smulLeftCLM ℂ (fun ξ : ℝ ↦ (ξ : ℂ) ^ k)
          ((𝓕 x : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) ψ = _
    rw [h1, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [smul_eq_mul, mul_pow]
    ring
  have hloc : LocallyIntegrable
      (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k *
        (⇑(𝓕 x : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) volume := by
    have hcont : Continuous (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k) := by fun_prop
    exact ((Lp.memLp (𝓕 x : Lp ℂ 2 (volume : Measure ℝ))).locallyIntegrable
      (by norm_num)).continuous_mul hcont
  have hFF :
      (𝓕 ((∂_{(1 : ℝ)}^[k]) (Lp.toTemperedDistribution x)) = 𝓕 (Lp.toTemperedDistribution y)) ↔
        (⇑(𝓕 y : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
          fun ξ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k *
            (⇑(𝓕 x : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ := by
    rw [fourier_iterated_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq x,
      Lp.fourier_toTemperedDistribution_eq y]
    constructor
    · intro h
      refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕 y : Lp ℂ 2 (volume : Measure ℝ))
        hloc fun ψ ↦ ?_
      have hev := congrArg (fun T : 𝓢'(ℝ, ℂ) ↦ T ψ) h.symm
      rw [hsmul_apply ψ] at hev
      exact hev
    · intro hae
      ext ψ
      rw [hsmul_apply ψ, Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [hae] with ξ hξ
      simp only [smul_eq_mul, hξ]
  have hc1 : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have hc2 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hqmp1 : QuasiMeasurePreserving (fun t : ℝ ↦ (2 * Real.pi)⁻¹ • t) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hc1
  have hqmp2 : QuasiMeasurePreserving (fun ξ : ℝ ↦ (2 * Real.pi) • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hc2
  have hdil :
      ((⇑(𝓕 y : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
          fun ξ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k *
            (⇑(𝓕 x : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) ↔
        (⇑(fourierL2 y) : ℝ → ℂ) =ᵐ[volume]
          fun t ↦ (Complex.I * (t : ℂ)) ^ k * (fourierL2 x : ℝ → ℂ) t := by
    constructor
    · intro h
      filter_upwards [coeFn_fourierL2_eq_dilate y, coeFn_fourierL2_eq_dilate x,
        hqmp1.ae_eq_comp h] with t ht1 ht2 ht3
      dsimp only [Function.comp_apply, smul_eq_mul] at ht3
      rw [ht1, ht2, ht3]
      push_cast
      have hpi_c : ((2 : ℂ) * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast hc2
      congr 1
      field_simp [hpi_c]
    · intro h
      filter_upwards [coeFn_fourier_eq_dilate_fourierL2 y, coeFn_fourier_eq_dilate_fourierL2 x,
        hqmp2.ae_eq_comp h] with ξ hξ1 hξ2 hξ3
      dsimp only [Function.comp_apply, smul_eq_mul] at hξ3
      rw [hξ1, hξ2, hξ3]
      push_cast
      ring
  exact hFF.trans hdil

/-- Whole-line weak derivative equivalence under `fourierL2`: `u'` is the weak derivative of `u`
on `ℝ` in direction `1` if and only if `(fourierL2 u') t = (I * t) * (fourierL2 u) t` almost
everywhere. -/
theorem hasWeakLineDerivOn_iff_fourierL2 (u u' : Lp ℂ 2 (volume : Measure ℝ)) :
    TauCeti.HasWeakLineDerivOn volume ⊤ (u : ℝ → ℂ) (u' : ℝ → ℂ) (1 : ℝ) ↔
      (⇑(fourierL2 u') : ℝ → ℂ) =ᵐ[volume]
        fun t ↦ (Complex.I * (t : ℂ)) * (fourierL2 u : ℝ → ℂ) t := by
  have htd := TauCeti.hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_eq u u' (1 : ℝ)
  have hF : (∂_{(1 : ℝ)} (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution u') ↔
      𝓕 ((∂_{(1 : ℝ)}^[1]) (Lp.toTemperedDistribution u)) = 𝓕 (Lp.toTemperedDistribution u') := by
    simp only [Function.iterate_one]
    refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
    have hinv := congrArg 𝓕⁻ h
    simpa [FourierPair.fourierInv_fourier_eq] using hinv
  have hpow1 :
      ((⇑(fourierL2 u') : ℝ → ℂ) =ᵐ[volume]
          fun t ↦ (Complex.I * (t : ℂ)) ^ 1 * (fourierL2 u : ℝ → ℂ) t) ↔
        (⇑(fourierL2 u') : ℝ → ℂ) =ᵐ[volume]
          fun t ↦ (Complex.I * (t : ℂ)) * (fourierL2 u : ℝ → ℂ) t := by
    simp only [pow_one]
  exact htd.trans (hF.trans
    ((fourier_iterated_lineDerivOp_toTemperedDistribution_iff_fourierL2 1 u u').trans hpow1))

end FourierDilationAndWeakDeriv

section SobolevSpaceAndDerivatives

/-- Recursive predicate expressing membership in the whole-line $L_2$ Sobolev space
$\mathcal{W}_2^r(\mathbb{R}; \mathbb{C})$ via existence of an iterated chain of whole-line
weak derivatives in $L_2(\mathbb{R}; \mathbb{C})$. -/
def MemSobolevW2 : ℕ → Lp ℂ 2 (volume : Measure ℝ) → Prop
  | 0, _ => True
  | r + 1, x => ∃ x' : Lp ℂ 2 (volume : Measure ℝ),
      TauCeti.HasWeakLineDerivOn volume ⊤ (x : ℝ → ℂ) (x' : ℝ → ℂ) 1 ∧ MemSobolevW2 r x'

/-- Base case of `MemSobolevW2`: every $L_2$ function lies in $\mathcal{W}_2^0(\mathbb{R})$. -/
@[simp] theorem memSobolevW2_zero (x : Lp ℂ 2 (volume : Measure ℝ)) : MemSobolevW2 0 x :=
  trivial

/-- Inductive unfolding of `MemSobolevW2` at order `r + 1`. -/
theorem memSobolevW2_succ (r : ℕ) (x : Lp ℂ 2 (volume : Measure ℝ)) :
    MemSobolevW2 (r + 1) x ↔
      ∃ x' : Lp ℂ 2 (volume : Measure ℝ),
        TauCeti.HasWeakLineDerivOn volume ⊤ (x : ℝ → ℂ) (x' : ℝ → ℂ) 1 ∧ MemSobolevW2 r x' :=
  Iff.rfl

/-- The whole-line Sobolev subspace $\mathcal{W}_2^r(\mathbb{R}) \subseteq L_2(\mathbb{R})$. -/
def sobolevSubspaceW2 (r : ℕ) : Set (Lp ℂ 2 (volume : Measure ℝ)) :=
  {x | MemSobolevW2 r x}

/-- Definitional unfolding of `sobolevSubspaceW2`. -/
theorem sobolevSubspaceW2_def (r : ℕ) :
    sobolevSubspaceW2 r = {x | MemSobolevW2 r x} := rfl

/-- Membership characterization for `sobolevSubspaceW2`. -/
@[simp, grind =] theorem mem_sobolevSubspaceW2_iff (r : ℕ) (x : Lp ℂ 2 (volume : Measure ℝ)) :
    x ∈ sobolevSubspaceW2 r ↔ MemSobolevW2 r x := Iff.rfl

/-- The $k$-th Sobolev derivative operator $x^{(k)}$ in $L_2(\mathbb{R}; \mathbb{C})$, defined via
inverse `fourierL2` of multiplication by $(it)^k$. When `MemSobolevW2 k x` fails, `mulOp` returns
`0`. -/
def sobolevDerivLp (k : ℕ) (x : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  fourierL2.symm (mulOp (fun t : ℝ ↦ (Complex.I * (t : ℂ)) ^ k) (fourierL2 x))

/-- Definitional unfolding of `sobolevDerivLp`. -/
theorem sobolevDerivLp_def (k : ℕ) (x : Lp ℂ 2 (volume : Measure ℝ)) :
    sobolevDerivLp k x =
      fourierL2.symm (mulOp (fun t : ℝ ↦ (Complex.I * (t : ℂ)) ^ k) (fourierL2 x)) := rfl

/-- The zeroth Sobolev derivative is the identity on $L_2(\mathbb{R})$. -/
@[simp] theorem sobolevDerivLp_zero (x : Lp ℂ 2 (volume : Measure ℝ)) :
    sobolevDerivLp 0 x = x := by
  have hmem : MemLp (fun t : ℝ ↦ (Complex.I * (t : ℂ)) ^ 0 * (fourierL2 x : ℝ → ℂ) t) 2 volume :=
    (Lp.memLp (fourierL2 x)).ae_eq (.of_forall fun t ↦ by simp)
  have hmul : mulOp (fun t : ℝ ↦ (Complex.I * (t : ℂ)) ^ 0) (fourierL2 x) = fourierL2 x := by
    apply Lp.ext_iff.mpr
    filter_upwards [coeFn_mulOp hmem] with t ht
    simpa using ht
  rw [sobolevDerivLp_def, hmul, fourierL2.symm_apply_apply]

/-- Fourier-side characterization of $\mathcal{W}_2^r(\mathbb{R})$: `MemSobolevW2 r x` holds if
and only if $t \mapsto (it)^r (\mathrm{fourierL2}\ x)(t)$ belongs to $L_2(\mathbb{R})$. -/
theorem memSobolevW2_iff_memLp_pow_mul_fourierL2 (r : ℕ) (x : Lp ℂ 2 (volume : Measure ℝ)) :
    MemSobolevW2 r x ↔
      MemLp (fun t : ℝ ↦ (Complex.I * (t : ℂ)) ^ r * (fourierL2 x : ℝ → ℂ) t) 2 volume := by
  induction r generalizing x with
  | zero =>
      simp only [memSobolevW2_zero, pow_zero, one_mul, true_iff]
      exact Lp.memLp (fourierL2 x)
  | succ r ih =>
      constructor
      · intro hx
        obtain ⟨x', hderiv, hmem⟩ := (memSobolevW2_succ r x).mp hx
        have hfd := (hasWeakLineDerivOn_iff_fourierL2 x x').mp hderiv
        have ihx' := (ih x').mp hmem
        refine ihx'.ae_eq ?_
        filter_upwards [hfd] with t ht
        rw [pow_succ, mul_assoc, ← ht]
      · intro hr
        have h1 : MemLp (fun t : ℝ ↦ (Complex.I * (t : ℂ)) ^ 1 * (fourierL2 x : ℝ → ℂ) t)
            2 volume :=
          memLp_pow_mul_of_le (Lp.memLp (fourierL2 x)) (by omega : 1 ≤ r + 1) hr
        let x' : Lp ℂ 2 (volume : Measure ℝ) :=
          fourierL2.symm (h1.toLp (fun t : ℝ ↦ (Complex.I * (t : ℂ)) ^ 1 * (fourierL2 x : ℝ → ℂ) t))
        have hx'F : (⇑(fourierL2 x') : ℝ → ℂ) =ᵐ[volume]
            fun t ↦ (Complex.I * (t : ℂ)) * (fourierL2 x : ℝ → ℂ) t := by
          rw [show fourierL2 x' = _ from fourierL2.apply_symm_apply _]
          filter_upwards [h1.coeFn_toLp] with t ht
          simpa [pow_one] using ht
        refine (memSobolevW2_succ r x).mpr
          ⟨x', (hasWeakLineDerivOn_iff_fourierL2 x x').mpr hx'F, ?_⟩
        refine (ih x').mpr (hr.ae_eq ?_)
        filter_upwards [hx'F] with t ht
        rw [pow_succ, mul_assoc, ht]

/-- Monotonicity of `MemSobolevW2` in the differentiability order `k ≤ r`. -/
theorem memSobolevW2_of_le {k r : ℕ} (hkr : k ≤ r) {x : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : MemSobolevW2 r x) : MemSobolevW2 k x := by
  rw [memSobolevW2_iff_memLp_pow_mul_fourierL2] at hx ⊢
  exact memLp_pow_mul_of_le (Lp.memLp (fourierL2 x)) hkr hx

/-- Fourier representation of `sobolevDerivLp k x` for `x ∈ W_2^k(ℝ)`:
`(fourierL2 (sobolevDerivLp k x)) t = (I * t)^k * (fourierL2 x) t` almost everywhere. -/
theorem coeFn_fourierL2_sobolevDerivLp {k : ℕ} {x : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : MemSobolevW2 k x) :
    (⇑(fourierL2 (sobolevDerivLp k x)) : ℝ → ℂ) =ᵐ[volume]
      fun t ↦ (Complex.I * (t : ℂ)) ^ k * (fourierL2 x : ℝ → ℂ) t := by
  rw [sobolevDerivLp_def, fourierL2.apply_symm_apply]
  exact coeFn_mulOp ((memSobolevW2_iff_memLp_pow_mul_fourierL2 k x).mp hx)

/-- Fourier-side multiplier identity for `sobolevDerivLp`:
`fourierL2 (sobolevDerivLp k x) = mulOp ((I * ·)^k) (fourierL2 x)`. -/
theorem fourierL2_sobolevDerivLp (k : ℕ) (x : Lp ℂ 2 (volume : Measure ℝ)) :
    fourierL2 (sobolevDerivLp k x) =
      mulOp (fun t : ℝ ↦ (Complex.I * (t : ℂ)) ^ k) (fourierL2 x) := by
  rw [sobolevDerivLp_def, fourierL2.apply_symm_apply]

/-- For `x ∈ W_2^1(ℝ)`, `sobolevDerivLp 1 x` is the whole-line weak derivative of `x`. -/
theorem sobolevDerivLp_one_hasWeakLineDerivOn {x : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : MemSobolevW2 1 x) :
    TauCeti.HasWeakLineDerivOn volume ⊤ (x : ℝ → ℂ) (sobolevDerivLp 1 x : ℝ → ℂ) 1 := by
  rw [hasWeakLineDerivOn_iff_fourierL2]
  filter_upwards [coeFn_fourierL2_sobolevDerivLp hx] with t ht
  simpa [pow_one] using ht

/-- For `x ∈ W_2^{k+1}(ℝ)`, `sobolevDerivLp (k + 1) x` is the whole-line weak derivative of
`sobolevDerivLp k x`. -/
theorem hasWeakLineDerivOn_sobolevDerivLp {k : ℕ} {x : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : MemSobolevW2 (k + 1) x) :
    TauCeti.HasWeakLineDerivOn volume ⊤
      (sobolevDerivLp k x : ℝ → ℂ) (sobolevDerivLp (k + 1) x : ℝ → ℂ) 1 := by
  rw [hasWeakLineDerivOn_iff_fourierL2]
  filter_upwards [coeFn_fourierL2_sobolevDerivLp hx,
    coeFn_fourierL2_sobolevDerivLp (memSobolevW2_of_le (Nat.le_succ k) hx)] with t ht1 ht2
  rw [ht1, ht2, pow_succ]
  ring

/-- Shifting identity for Sobolev derivatives:
`sobolevDerivLp (k + m) x = sobolevDerivLp m (sobolevDerivLp k x)` when `MemSobolevW2 (k + m) x`. -/
theorem sobolevDerivLp_add_order {k m : ℕ} {x : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : MemSobolevW2 (k + m) x) :
    sobolevDerivLp (k + m) x = sobolevDerivLp m (sobolevDerivLp k x) := by
  have hkm : MemSobolevW2 k x := memSobolevW2_of_le (Nat.le_add_right k m) hx
  have hmk : MemSobolevW2 m (sobolevDerivLp k x) := by
    rw [memSobolevW2_iff_memLp_pow_mul_fourierL2]
    refine ((memSobolevW2_iff_memLp_pow_mul_fourierL2 (k + m) x).mp hx).ae_eq ?_
    filter_upwards [coeFn_fourierL2_sobolevDerivLp hkm] with t ht
    rw [ht, pow_add, mul_comm ((Complex.I * (t : ℂ)) ^ k), mul_assoc]
  apply fourierL2.injective
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_fourierL2_sobolevDerivLp hx, coeFn_fourierL2_sobolevDerivLp hmk,
    coeFn_fourierL2_sobolevDerivLp hkm] with t ht1 ht2 ht3
  rw [ht1, ht2, ht3, pow_add, mul_comm ((Complex.I * (t : ℂ)) ^ k), mul_assoc]

/-- Recursive step identity `sobolevDerivLp (k + 1) x = sobolevDerivLp 1 (sobolevDerivLp k x)`
when `MemSobolevW2 (k + 1) x`. -/
theorem sobolevDerivLp_succ {k : ℕ} {x : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : MemSobolevW2 (k + 1) x) :
    sobolevDerivLp (k + 1) x = sobolevDerivLp 1 (sobolevDerivLp k x) :=
  sobolevDerivLp_add_order hx

/-- Regularity transfer: if `MemSobolevW2 (k + m) x`, then `MemSobolevW2 m (sobolevDerivLp k x)`. -/
theorem sobolevDerivLp_memSobolevW2 {k m : ℕ} {x : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : MemSobolevW2 (k + m) x) : MemSobolevW2 m (sobolevDerivLp k x) := by
  have hkm : MemSobolevW2 k x := memSobolevW2_of_le (Nat.le_add_right k m) hx
  rw [memSobolevW2_iff_memLp_pow_mul_fourierL2]
  refine ((memSobolevW2_iff_memLp_pow_mul_fourierL2 (k + m) x).mp hx).ae_eq ?_
  filter_upwards [coeFn_fourierL2_sobolevDerivLp hkm] with t ht
  rw [ht, pow_add, mul_comm ((Complex.I * (t : ℂ)) ^ k), mul_assoc]

/-- Parseval norm-squared identity for Sobolev derivatives (`main.tex` line 434):
`‖sobolevDerivLp k x‖^2 = (2π)⁻¹ ∫ t, t^(2k) * ‖(fourierL2 x) t‖^2`. -/
theorem norm_sq_sobolevDerivLp_eq {k : ℕ} {x : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : MemSobolevW2 k x) :
    ‖sobolevDerivLp k x‖ ^ 2 =
      (2 * Real.pi)⁻¹ * ∫ t : ℝ, t ^ (2 * k) * ‖(fourierL2 x : ℝ → ℂ) t‖ ^ 2 := by
  rw [norm_sq_eq_inv_two_pi_mul_fourierL2, fourierL2_sobolevDerivLp,
    norm_sq_mulOp ((memSobolevW2_iff_memLp_pow_mul_fourierL2 k x).mp hx)]
  simp_rw [norm_I_mul_ofReal_pow_sq]

/-- `0` belongs to `MemSobolevW2 r`. -/
@[simp] theorem zero_memSobolevW2 (r : ℕ) : MemSobolevW2 r (0 : Lp ℂ 2 (volume : Measure ℝ)) := by
  rw [memSobolevW2_iff_memLp_pow_mul_fourierL2]
  have hae : (fun t : ℝ ↦ (Complex.I * (t : ℂ)) ^ r *
      (fourierL2 (0 : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) t) =ᵐ[volume] fun _ ↦ (0 : ℂ) := by
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t ht
    simp
  exact (MemLp.zero (p := 2) (μ := volume)).ae_eq hae.symm

/-- `MemSobolevW2 r` is closed under addition. -/
theorem MemSobolevW2.add {r : ℕ} {x y : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : MemSobolevW2 r x) (hy : MemSobolevW2 r y) : MemSobolevW2 r (x + y) := by
  rw [memSobolevW2_iff_memLp_pow_mul_fourierL2] at hx hy ⊢
  have hae : (fun t : ℝ ↦ (Complex.I * (t : ℂ)) ^ r *
      (fourierL2 (x + y) : ℝ → ℂ) t) =ᵐ[volume]
      fun t ↦ (Complex.I * (t : ℂ)) ^ r * (fourierL2 x : ℝ → ℂ) t +
        (Complex.I * (t : ℂ)) ^ r * (fourierL2 y : ℝ → ℂ) t := by
    rw [map_add]
    filter_upwards [Lp.coeFn_add (fourierL2 x) (fourierL2 y)] with t ht
    rw [ht, Pi.add_apply, mul_add]
  exact (hx.add hy).ae_eq hae.symm

/-- `MemSobolevW2 r` is closed under negation. -/
theorem MemSobolevW2.neg {r : ℕ} {x : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : MemSobolevW2 r x) : MemSobolevW2 r (-x) := by
  rw [memSobolevW2_iff_memLp_pow_mul_fourierL2] at hx ⊢
  have hae : (fun t : ℝ ↦ (Complex.I * (t : ℂ)) ^ r *
      (fourierL2 (-x) : ℝ → ℂ) t) =ᵐ[volume]
      fun t ↦ -((Complex.I * (t : ℂ)) ^ r * (fourierL2 x : ℝ → ℂ) t) := by
    rw [map_neg]
    filter_upwards [Lp.coeFn_neg (fourierL2 x)] with t ht
    rw [ht, Pi.neg_apply, mul_neg]
  exact hx.neg.ae_eq hae.symm

/-- `MemSobolevW2 r` is closed under subtraction. -/
theorem MemSobolevW2.sub {r : ℕ} {x y : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : MemSobolevW2 r x) (hy : MemSobolevW2 r y) : MemSobolevW2 r (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

/-- `MemSobolevW2 r` is closed under complex scalar multiplication. -/
theorem MemSobolevW2.smul {r : ℕ} (c : ℂ) {x : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : MemSobolevW2 r x) : MemSobolevW2 r (c • x) := by
  rw [memSobolevW2_iff_memLp_pow_mul_fourierL2] at hx ⊢
  have hae : (fun t : ℝ ↦ (Complex.I * (t : ℂ)) ^ r *
      (fourierL2 (c • x) : ℝ → ℂ) t) =ᵐ[volume]
      fun t ↦ c * ((Complex.I * (t : ℂ)) ^ r * (fourierL2 x : ℝ → ℂ) t) := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (fourierL2 x)] with t ht
    rw [ht, Pi.smul_apply, smul_eq_mul]
    ring
  exact (hx.const_smul c).ae_eq hae.symm

/-- `sobolevDerivLp k` sends `0` to `0`. -/
@[simp] theorem sobolevDerivLp_zero_fun (k : ℕ) :
    sobolevDerivLp k (0 : Lp ℂ 2 (volume : Measure ℝ)) = 0 := by
  rw [sobolevDerivLp_def, map_zero, mulOp_zero, map_zero]

/-- Additivity of `sobolevDerivLp k` on `W_2^k(ℝ)`. -/
theorem sobolevDerivLp_add {k : ℕ} {x y : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : MemSobolevW2 k x) (hy : MemSobolevW2 k y) :
    sobolevDerivLp k (x + y) = sobolevDerivLp k x + sobolevDerivLp k y := by
  rw [sobolevDerivLp_def, map_add,
    mulOp_add ((memSobolevW2_iff_memLp_pow_mul_fourierL2 k x).mp hx)
      ((memSobolevW2_iff_memLp_pow_mul_fourierL2 k y).mp hy),
    map_add]
  rfl

/-- Negation compatibility of `sobolevDerivLp k` on `W_2^k(ℝ)`. -/
theorem sobolevDerivLp_neg {k : ℕ} {x : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : MemSobolevW2 k x) :
    sobolevDerivLp k (-x) = -sobolevDerivLp k x := by
  rw [sobolevDerivLp_def, map_neg,
    mulOp_neg ((memSobolevW2_iff_memLp_pow_mul_fourierL2 k x).mp hx), map_neg]
  rfl

/-- Subtractivity of `sobolevDerivLp k` on `W_2^k(ℝ)`. -/
theorem sobolevDerivLp_sub {k : ℕ} {x y : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : MemSobolevW2 k x) (hy : MemSobolevW2 k y) :
    sobolevDerivLp k (x - y) = sobolevDerivLp k x - sobolevDerivLp k y := by
  rw [sobolevDerivLp_def, map_sub,
    mulOp_sub ((memSobolevW2_iff_memLp_pow_mul_fourierL2 k x).mp hx)
      ((memSobolevW2_iff_memLp_pow_mul_fourierL2 k y).mp hy),
    map_sub]
  rfl

/-- Scalar homogeneity of `sobolevDerivLp k` on `W_2^k(ℝ)`. -/
theorem sobolevDerivLp_smul {k : ℕ} (c : ℂ) {x : Lp ℂ 2 (volume : Measure ℝ)}
    (hx : MemSobolevW2 k x) :
    sobolevDerivLp k (c • x) = c • sobolevDerivLp k x := by
  rw [sobolevDerivLp_def, map_smul,
    mulOp_smul c ((memSobolevW2_iff_memLp_pow_mul_fourierL2 k x).mp hx), map_smul]
  rfl

/-- The unit Sobolev ball
$W_2^r(\mathbb{R}) = \{x \in \mathcal{W}_2^r(\mathbb{R}) : \|x^{(r)}\|_{L_2} \le 1\}$
(`main.tex` line 418). -/
def sobolevBallW2 (r : ℕ) : Set (Lp ℂ 2 (volume : Measure ℝ)) :=
  {x | MemSobolevW2 r x ∧ ‖sobolevDerivLp r x‖ ≤ 1}

/-- Definitional unfolding of `sobolevBallW2`. -/
theorem sobolevBallW2_def (r : ℕ) :
    sobolevBallW2 r = {x | MemSobolevW2 r x ∧ ‖sobolevDerivLp r x‖ ≤ 1} := rfl

/-- Membership characterization for `sobolevBallW2`. -/
@[simp, grind =] theorem mem_sobolevBallW2_iff (r : ℕ) (x : Lp ℂ 2 (volume : Measure ℝ)) :
    x ∈ sobolevBallW2 r ↔ MemSobolevW2 r x ∧ ‖sobolevDerivLp r x‖ ≤ 1 := Iff.rfl

/-- Squared-norm membership characterization for `sobolevBallW2`. -/
theorem mem_sobolevBallW2_iff_sq (r : ℕ) (x : Lp ℂ 2 (volume : Measure ℝ)) :
    x ∈ sobolevBallW2 r ↔ MemSobolevW2 r x ∧ ‖sobolevDerivLp r x‖ ^ 2 ≤ 1 := by
  rw [mem_sobolevBallW2_iff]
  constructor
  · rintro ⟨hx, hnorm⟩
    exact ⟨hx, by nlinarith [norm_nonneg (sobolevDerivLp r x)]⟩
  · rintro ⟨hx, hsq⟩
    exact ⟨hx, by nlinarith [norm_nonneg (sobolevDerivLp r x)]⟩

/-- `0` belongs to `sobolevBallW2 r`. -/
theorem zero_mem_sobolevBallW2 (r : ℕ) :
    (0 : Lp ℂ 2 (volume : Measure ℝ)) ∈ sobolevBallW2 r := by
  simp [zero_memSobolevW2]

/-- Parseval equivalence between the whole-line Sobolev space $\mathcal{W}_2^r(\mathbb{R})$ and the
angular-frequency weighted $L_2$ subspace with weight $\nu(t) = (2\pi)^{-1} t^{2r}$. -/
theorem memSobolevW2_iff_memWeightedL2Subspace (r : ℕ) (x : Lp ℂ 2 (volume : Measure ℝ)) :
    MemSobolevW2 r x ↔
      memWeightedL2Subspace (fun t : ℝ ↦ (2 * Real.pi)⁻¹ * t ^ (2 * r)) (fourierL2 x) := by
  rw [memSobolevW2_iff_memLp_pow_mul_fourierL2, memWeightedL2Subspace_iff]
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (Complex.I * (t : ℂ)) ^ r * (fourierL2 x : ℝ → ℂ) t) volume :=
    ((continuous_const.mul Complex.continuous_ofReal).pow r).measurable.aestronglyMeasurable.mul
      (Lp.memLp (fourierL2 x)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have heq : (fun t : ℝ ↦ ‖(Complex.I * (t : ℂ)) ^ r * (fourierL2 x : ℝ → ℂ) t‖ ^ 2) =
      fun t : ℝ ↦ t ^ (2 * r) * ‖(fourierL2 x : ℝ → ℂ) t‖ ^ 2 := by
    ext t
    rw [norm_mul, mul_pow, norm_I_mul_ofReal_pow_sq]
  rw [heq]
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  simpa only [mul_assoc] using
    (integrable_const_mul_iff (c := (2 * Real.pi)⁻¹) (isUnit_iff_ne_zero.mpr hc)
      (f := fun t : ℝ ↦ t ^ (2 * r) * ‖(fourierL2 x : ℝ → ℂ) t‖ ^ 2)).symm

/-- Parseval equivalence between the unit Sobolev ball $W_2^r(\mathbb{R})$ and the weighted $L_2$
ellipsoid with weight $\nu(t) = (2\pi)^{-1} t^{2r}$. -/
theorem mem_sobolevBallW2_iff_mem_weightedL2Ellipsoid (r : ℕ) (x : Lp ℂ 2 (volume : Measure ℝ)) :
    x ∈ sobolevBallW2 r ↔
      fourierL2 x ∈ weightedL2Ellipsoid (fun t : ℝ ↦ (2 * Real.pi)⁻¹ * t ^ (2 * r)) := by
  rw [mem_sobolevBallW2_iff_sq, mem_weightedL2Ellipsoid_iff,
    memSobolevW2_iff_memWeightedL2Subspace]
  refine and_congr_right fun hmem ↦ ?_
  have hx : MemSobolevW2 r x := (memSobolevW2_iff_memWeightedL2Subspace r x).mpr hmem
  rw [norm_sq_sobolevDerivLp_eq hx, ← integral_const_mul]
  simp_rw [mul_assoc]

/-- Image of `sobolevSubspaceW2 r` under `fourierL2` is the weighted $L_2$ subspace with weight
$\nu(t) = (2\pi)^{-1} t^{2r}$. -/
theorem image_fourierL2_sobolevSubspaceW2 (r : ℕ) :
    fourierL2 '' sobolevSubspaceW2 r =
      {y | memWeightedL2Subspace (fun t : ℝ ↦ (2 * Real.pi)⁻¹ * t ^ (2 * r)) y} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (memSobolevW2_iff_memWeightedL2Subspace r x).mp hx
  · intro hy
    refine ⟨fourierL2.symm y, ?_, fourierL2.apply_symm_apply y⟩
    rw [mem_sobolevSubspaceW2_iff, memSobolevW2_iff_memWeightedL2Subspace,
      fourierL2.apply_symm_apply]
    exact hy

/-- Full bijection of balls: the image of `sobolevBallW2 r` under `fourierL2` is
`weightedL2Ellipsoid (fun t ↦ (2π)⁻¹ * t ^ (2r))`. -/
theorem image_fourierL2_sobolevBallW2 (r : ℕ) :
    fourierL2 '' sobolevBallW2 r =
      weightedL2Ellipsoid (fun t : ℝ ↦ (2 * Real.pi)⁻¹ * t ^ (2 * r)) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_sobolevBallW2_iff_mem_weightedL2Ellipsoid r x).mp hx
  · intro hy
    refine ⟨fourierL2.symm y, ?_, fourierL2.apply_symm_apply y⟩
    rw [mem_sobolevBallW2_iff_mem_weightedL2Ellipsoid, fourierL2.apply_symm_apply]
    exact hy

end SobolevSpaceAndDerivatives

section ClassicalACCharacterization

private theorem hasWeakLineDerivOn_iteratedDeriv_of_locallyAC {r : ℕ} (hr : 1 ≤ r)
    {f : ℝ → ℂ} (hcd : ContDiff ℝ (r - 1) f)
    (hac : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval (iteratedDeriv (r - 1) f) a b) :
    ∀ k < r,
      TauCeti.HasWeakLineDerivOn volume ⊤ (iteratedDeriv k f) (iteratedDeriv (k + 1) f) 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hr)
  have hcd_m : ContDiff ℝ (m : ℕ∞ω) f := by
    rw [Nat.cast_succ, coe_sub_one_nat_eq] at hcd
    exact hcd
  intro k hk
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
  · have hlt_cast : (k : ℕ∞ω) < (m : ℕ∞ω) := by exact_mod_cast hlt
    have hk_le : (k : ℕ∞ω) ≤ (m : ℕ∞ω) := hlt_cast.le
    have hk1_le : ((k + 1 : ℕ) : ℕ∞ω) ≤ (m : ℕ∞ω) := by
      exact_mod_cast (Nat.succ_le_of_lt hlt)
    have hd : ∀ t : ℝ, DifferentiableAt ℝ (iteratedDeriv k f) t :=
      fun t ↦ (hcd_m.differentiable_iteratedDeriv k hlt_cast) t
    have hc1 : Continuous (iteratedDeriv k f) := hcd_m.continuous_iteratedDeriv k hk_le
    have hc2 : Continuous (iteratedDeriv (k + 1) f) := hcd_m.continuous_iteratedDeriv (k + 1) hk1_le
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hc1.locallyIntegrable.locallyIntegrableOn _)
      (hc2.locallyIntegrable.locallyIntegrableOn _) fun t _ ↦ ?_
    simpa [iteratedDeriv_succ] using (hd t).hasDerivAt.hasFDerivAt.hasLineDerivAt 1
  · rw [Nat.succ_sub_one] at hac
    rw [iteratedDeriv_succ]
    have hsup : (⊤ : TopologicalSpace.Opens ℝ) =
        ⨆ N : ℕ, ⟨Ioo (-(N : ℝ)) N, isOpen_Ioo⟩ := by
      apply SetLike.coe_injective
      simp only [TopologicalSpace.Opens.coe_top, TopologicalSpace.Opens.coe_iSup,
        TopologicalSpace.Opens.coe_mk]
      refine (eq_univ_of_forall fun t ↦ mem_iUnion.2 ?_).symm
      obtain ⟨N, hN⟩ := exists_nat_gt |t|
      exact ⟨N, abs_lt.1 hN⟩
    rw [hsup]
    refine (TauCeti.hasWeakLineDerivOn_iSup_iff _).2 fun N ↦ ?_
    exact (hac (-(N : ℝ)) N (by linarith)).hasWeakLineDerivOn

private theorem iterate_lineDerivOp_neg (k : ℕ) (ψ : 𝓢(ℝ, ℂ)) :
    (∂_{(1 : ℝ)}^[k]) (-ψ) = -((∂_{(1 : ℝ)}^[k]) ψ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, LineDeriv.lineDerivOp_neg, Function.iterate_succ_apply']

private theorem iterated_lineDerivOp_toTemperedDistribution_apply
    (T : 𝓢'(ℝ, ℂ)) (ψ : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ((∂_{(1 : ℝ)}^[k]) T) ψ = T ((-1 : ℂ) ^ k • ((∂_{(1 : ℝ)}^[k]) ψ)) := by
  induction k generalizing T ψ with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', TemperedDistribution.lineDerivOp_apply_apply,
        ih T (-∂_{(1 : ℝ)} ψ), iterate_lineDerivOp_neg, smul_neg, ← neg_smul,
        ← neg_one_smul ℂ, smul_eq_mul, ← pow_succ', Function.iterate_succ_apply]

private theorem integral_iterated_lineDerivOp_mul_eq {r : ℕ}
    {u : ℕ → ℝ → ℂ}
    (hw : ∀ k < r, TauCeti.HasWeakLineDerivOn volume ⊤ (u k) (u (k + 1)) 1) :
    ∀ k ≤ r, ∀ φ : 𝓢(ℝ, ℝ), HasCompactSupport (φ : ℝ → ℝ) →
      ∫ t : ℝ, ((∂_{(1 : ℝ)}^[k] (φ.postcompCLM Complex.ofRealCLM)) t) * u 0 t =
        (-1 : ℂ) ^ k * ∫ t : ℝ, (φ.postcompCLM Complex.ofRealCLM t) * u k t := by
  intro k
  induction k with
  | zero =>
      intro _ φ _
      simp
  | succ k ih =>
      intro hk φ hφ
      have hk_le : k ≤ r := Nat.le_of_succ_le hk
      have hderiv_supp : HasCompactSupport (⇑(∂_{(1 : ℝ)} φ : 𝓢(ℝ, ℝ))) :=
        hasCompactSupport_lineDerivOp_one hφ
      have ih_step := ih hk_le (∂_{(1 : ℝ)} φ : 𝓢(ℝ, ℝ)) hderiv_supp
      have hcomm : ∂_{(1 : ℝ)} (φ.postcompCLM Complex.ofRealCLM) =
          (∂_{(1 : ℝ)} φ : 𝓢(ℝ, ℝ)).postcompCLM Complex.ofRealCLM :=
        TauCeti.lineDerivOp_postcompCLM (1 : ℝ) Complex.ofRealCLM φ
      rw [Function.iterate_succ_apply, hcomm, ih_step]
      let ψ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) :=
        ⟨(φ : ℝ → ℝ), φ.smooth ⊤, hφ, by simp⟩
      have hibp := (hw k hk).integral_lineDeriv_smul_eq_neg_integral_smul ψ
      change ∫ t : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • u k t =
        -∫ t : ℝ, (φ : ℝ → ℝ) t • u (k + 1) t at hibp
      have hleft_eq :
          ∫ t : ℝ, ((∂_{(1 : ℝ)} φ : 𝓢(ℝ, ℝ)).postcompCLM Complex.ofRealCLM t) * u k t =
            ∫ t : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • u k t := by
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only
        rw [SchwartzMap.postcompCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
          ← φ.differentiableAt.lineDeriv_eq_fderiv]
        simp [Complex.real_smul]
      have hright_eq :
          ∫ t : ℝ, (φ.postcompCLM Complex.ofRealCLM t) * u (k + 1) t =
            ∫ t : ℝ, (φ : ℝ → ℝ) t • u (k + 1) t := by
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        simp [SchwartzMap.postcompCLM_apply, Complex.real_smul]
      rw [hleft_eq, hibp, ← hright_eq, pow_succ]
      ring

/-- Classical regularity implies `MemSobolevW2 r x` via tempered-distribution Fourier transform. -/
private theorem memSobolevW2_of_locallyAC {r : ℕ} (hr : 1 ≤ r)
    {x : Lp ℂ 2 (volume : Measure ℝ)} {f : ℝ → ℂ} (hxf : (x : ℝ → ℂ) =ᵐ[volume] f)
    (hcd : ContDiff ℝ (r - 1) f)
    (hac : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval (iteratedDeriv (r - 1) f) a b)
    (hm : MemLp (iteratedDeriv r f) 2 volume) :
    MemSobolevW2 r x := by
  have hw := hasWeakLineDerivOn_iteratedDeriv_of_locallyAC hr hcd hac
  let y : Lp ℂ 2 (volume : Measure ℝ) := hm.toLp (iteratedDeriv r f)
  have hxy : (y : ℝ → ℂ) =ᵐ[volume] iteratedDeriv r f := hm.coeFn_toLp
  have htd : (∂_{(1 : ℝ)}^[r]) (Lp.toTemperedDistribution x) = Lp.toTemperedDistribution y := by
    refine TemperedDistribution.ext_real fun φ hφ ↦ ?_
    rw [iterated_lineDerivOp_toTemperedDistribution_apply]
    have hxs :
        (Lp.toTemperedDistribution x)
            ((-1 : ℂ) ^ r • ((∂_{(1 : ℝ)}^[r]) (φ.postcompCLM Complex.ofRealCLM))) =
          (-1 : ℂ) ^ r *
            ∫ t : ℝ, ((∂_{(1 : ℝ)}^[r] (φ.postcompCLM Complex.ofRealCLM)) t) *
              iteratedDeriv 0 f t := by
      rw [Lp.toTemperedDistribution_apply, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hxf] with t ht
      simp only [smul_apply, smul_eq_mul, iteratedDeriv_zero, ht]
      ring
    have hys :
        (Lp.toTemperedDistribution y) (φ.postcompCLM Complex.ofRealCLM) =
          ∫ t : ℝ, (φ.postcompCLM Complex.ofRealCLM t) * iteratedDeriv r f t := by
      rw [Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [hxy] with t ht
      simp [smul_eq_mul, ht]
    rw [hxs, hys, integral_iterated_lineDerivOp_mul_eq (u := fun k ↦ iteratedDeriv k f) hw r
      le_rfl φ hφ]
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  have hae_f2 :=
    (fourier_iterated_lineDerivOp_toTemperedDistribution_iff_fourierL2 r x y).mp
      (congrArg 𝓕 htd)
  exact (memSobolevW2_iff_memLp_pow_mul_fourierL2 r x).mpr
    ((Lp.memLp (fourierL2 y)).ae_eq hae_f2)

/-- For any classical locally absolutely continuous representative `f` of `x ∈ L²(ℝ)` with
`ContDiff ℝ (r - 1) f`,
`∀ a b, a ≤ b → AbsolutelyContinuousOnInterval (iteratedDeriv (r - 1) f) a b`,
and `MemLp (iteratedDeriv r f) 2 volume`, each Sobolev derivative `sobolevDerivLp k x` (`k ≤ r`)
agrees almost everywhere with the classical `iteratedDeriv k f`. -/
theorem coeFn_sobolevDerivLp_ae_eq_iteratedDeriv {r : ℕ} (hr : 1 ≤ r)
    {x : Lp ℂ 2 (volume : Measure ℝ)} {f : ℝ → ℂ} (hxf : (x : ℝ → ℂ) =ᵐ[volume] f)
    (hcd : ContDiff ℝ (r - 1) f)
    (hac : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval (iteratedDeriv (r - 1) f) a b)
    (hm : MemLp (iteratedDeriv r f) 2 volume) :
    ∀ k ≤ r, (sobolevDerivLp k x : ℝ → ℂ) =ᵐ[volume] iteratedDeriv k f := by
  have hw := hasWeakLineDerivOn_iteratedDeriv_of_locallyAC hr hcd hac
  have hmem_r : MemSobolevW2 r x := memSobolevW2_of_locallyAC hr hxf hcd hac hm
  intro k hk
  induction k with
  | zero =>
      simpa using hxf
  | succ k ih =>
      have hk_lt : k < r := Nat.lt_of_succ_le hk
      have ihk : (sobolevDerivLp k x : ℝ → ℂ) =ᵐ[volume.restrict (⊤ : TopologicalSpace.Opens ℝ)]
          iteratedDeriv k f := by
        simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using ih hk_lt.le
      have hwk : TauCeti.HasWeakLineDerivOn volume ⊤
          (iteratedDeriv k f) (sobolevDerivLp (k + 1) x : ℝ → ℂ) 1 :=
        (hasWeakLineDerivOn_sobolevDerivLp (memSobolevW2_of_le hk hmem_r)).congr_ae ihk
      have hae := hwk.ae_eq (hw k hk_lt)
      simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hae

/-- Forward classical locally absolutely continuous representative for `MemSobolevW2 r x` when
`1 ≤ r`, also recording agreement with all Sobolev derivatives `sobolevDerivLp k x` for `k ≤ r`. -/
theorem exists_locallyAC_of_memSobolevW2 {r : ℕ} (hr : 1 ≤ r)
    {x : Lp ℂ 2 (volume : Measure ℝ)} (hx : MemSobolevW2 r x) :
    ∃ f : ℝ → ℂ, (x : ℝ → ℂ) =ᵐ[volume] f ∧ ContDiff ℝ (r - 1) f ∧
      (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval (iteratedDeriv (r - 1) f) a b) ∧
      MemLp (iteratedDeriv r f) 2 volume ∧
      ∀ k ≤ r, (sobolevDerivLp k x : ℝ → ℂ) =ᵐ[volume] iteratedDeriv k f := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hr)
  have aux : ∀ m (y : Lp ℂ 2 (volume : Measure ℝ)), MemSobolevW2 (m + 1) y →
      ∃ f : ℝ → ℂ, (y : ℝ → ℂ) =ᵐ[volume] f ∧ ContDiff ℝ (m : ℕ∞ω) f ∧
        (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b) ∧
        MemLp (iteratedDeriv (m + 1) f) 2 volume := by
    intro m
    induction m with
    | zero =>
        intro y hy
        have hweak := sobolevDerivLp_one_hasWeakLineDerivOn hy
        obtain ⟨c, hc⟩ := hweak.exists_ae_eq_add_intervalIntegral_top 0
        let u₁ : ℝ → ℂ := (sobolevDerivLp 1 y : ℝ → ℂ)
        let f : ℝ → ℂ := fun t ↦ c + ∫ s in (0 : ℝ)..t, u₁ s
        have hloc : LocallyIntegrable u₁ volume :=
          (Lp.memLp (sobolevDerivLp 1 y)).locallyIntegrable (by norm_num)
        have hint_all : ∀ a b : ℝ, IntervalIntegrable u₁ volume a b := fun a b ↦
          intervalIntegrable_iff.mpr
            ((hloc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
        have hcont : Continuous f := by
          rw [continuous_iff_continuousAt]
          intro t₀
          let A : ℝ := min 0 t₀ - 1
          let B : ℝ := max 0 t₀ + 1
          have hAB : A ≤ B := by linarith [min_le_max (a := (0 : ℝ)) (b := t₀)]
          have hmem0 : (0 : ℝ) ∈ uIcc A B := by
            rw [uIcc_of_le hAB]
            exact ⟨by linarith [min_le_left (0 : ℝ) t₀], by linarith [le_max_left (0 : ℝ) t₀]⟩
          have hcontOn : ContinuousOn (fun t ↦ c + ∫ s in (0 : ℝ)..t, u₁ s) (Icc A B) :=
            continuousOn_const.add <| by
              simpa only [uIcc_of_le hAB] using
                intervalIntegral.continuousOn_primitive_interval' (hint_all A B) hmem0
          exact hcontOn.continuousAt (Icc_mem_nhds
            (by linarith [min_le_right (0 : ℝ) t₀]) (by linarith [le_max_right (0 : ℝ) t₀]))
        have hac : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval (iteratedDeriv 0 f) a b := by
          intro a b hab
          rw [iteratedDeriv_zero]
          let A : ℝ := min 0 a
          let B : ℝ := max 0 b
          have hAB : A ≤ B := (min_le_left 0 a).trans (le_max_left 0 b)
          have h0 : (0 : ℝ) ∈ uIcc A B := by
            rw [uIcc_of_le hAB]; exact ⟨min_le_left 0 a, le_max_left 0 b⟩
          have hsub : uIcc a b ⊆ uIcc A B := by
            rw [uIcc_of_le hab, uIcc_of_le hAB]
            exact Icc_subset_Icc (min_le_right 0 a) (le_max_right 0 b)
          exact ((LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval.add
            ((hint_all A B).absolutelyContinuousOnInterval_intervalIntegral' h0)).mono hsub
        have hderiv : deriv f =ᵐ[volume] u₁ := by
          filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hloc] with t ht
          exact ((ht 0).const_add c).deriv
        refine ⟨f, hc, contDiff_zero.mpr hcont, hac, ?_⟩
        rw [iteratedDeriv_one]
        exact (Lp.memLp (sobolevDerivLp 1 y)).ae_eq hderiv.symm
    | succ m ih =>
        intro y hy
        let y₁ := sobolevDerivLp 1 y
        have hy₁ : MemSobolevW2 (m + 1) y₁ :=
          sobolevDerivLp_memSobolevW2 (k := 1) (m := m + 1)
            (by rw [Nat.add_comm 1 (m + 1)]; exact hy)
        obtain ⟨g, hyg, hg_cd, hg_ac, hg_mem⟩ := ih y₁ hy₁
        have hyg_top : (y₁ : ℝ → ℂ) =ᵐ[volume.restrict (⊤ : TopologicalSpace.Opens ℝ)] g := by
          simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hyg
        have hweak1 : TauCeti.HasWeakLineDerivOn volume ⊤ (y : ℝ → ℂ) g 1 :=
          (sobolevDerivLp_one_hasWeakLineDerivOn
            (memSobolevW2_of_le (by omega) hy)).congr_ae_deriv hyg_top
        obtain ⟨c, hc⟩ := hweak1.exists_ae_eq_add_intervalIntegral_top 0
        let f : ℝ → ℂ := fun t ↦ c + ∫ s in (0 : ℝ)..t, g s
        have hgc : Continuous g := hg_cd.continuous
        have hderiv : ∀ t : ℝ, HasDerivAt f (g t) t := fun t ↦
          (intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable 0 t)
            (hgc.stronglyMeasurableAtFilter volume (𝓝 t)) hgc.continuousAt).const_add c
        have hfd : deriv f = g := funext fun t ↦ (hderiv t).deriv
        have hf_cd : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞ω) f := by
          rw [Nat.cast_succ, contDiff_succ_iff_deriv]
          refine ⟨fun t ↦ (hderiv t).differentiableAt, fun hω ↦ by simp at hω, ?_⟩
          simpa [hfd] using hg_cd
        exact ⟨f, hc, hf_cd, by simpa [iteratedDeriv_succ', hfd] using hg_ac,
          by simpa [iteratedDeriv_succ', hfd] using hg_mem⟩
  obtain ⟨f, hxf, hcd, hac, hm⟩ := aux n x hx
  have hcd_sub : ContDiff ℝ ((n + 1 : ℕ∞ω) - 1) f := by rw [coe_sub_one_nat_eq n]; exact hcd
  have hac_sub : ∀ a b : ℝ, a ≤ b →
      AbsolutelyContinuousOnInterval (iteratedDeriv (n + 1 - 1) f) a b := by simpa using hac
  exact ⟨f, hxf, hcd_sub, hac_sub, hm,
    coeFn_sobolevDerivLp_ae_eq_iteratedDeriv (by omega : 1 ≤ n + 1) hxf hcd_sub hac_sub hm⟩

/-- Classical equivalence for whole-line Sobolev regularity (`main.tex` lines 416–417): for `1 ≤ r`,
`MemSobolevW2 r x` holds if and only if `x` has an a.e. representative `f : ℝ → ℂ` of class
$C^{r-1}$ whose $(r - 1)$-th derivative is locally absolutely continuous and whose $r$-th derivative
lies in $L_2(\mathbb{R})$. -/
theorem memSobolevW2_iff_exists_locallyAC {r : ℕ} (hr : 1 ≤ r) (x : Lp ℂ 2 (volume : Measure ℝ)) :
    MemSobolevW2 r x ↔
      ∃ f : ℝ → ℂ, (x : ℝ → ℂ) =ᵐ[volume] f ∧ ContDiff ℝ (r - 1) f ∧
        (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval (iteratedDeriv (r - 1) f) a b) ∧
        MemLp (iteratedDeriv r f) 2 volume := by
  constructor
  · intro hx
    obtain ⟨f, hxf, hcd, hac, hm, -⟩ := exists_locallyAC_of_memSobolevW2 hr hx
    exact ⟨f, hxf, hcd, hac, hm⟩
  · rintro ⟨f, hxf, hcd, hac, hm⟩
    exact memSobolevW2_of_locallyAC hr hxf hcd hac hm

end ClassicalACCharacterization

section BoundedContinuousRepresentative

/-- Bounded continuous representative for `x ∈ W_2^r(ℝ)` when `1 ≤ r`: `x` agrees almost
everywhere with a continuous function `f : ℝ → ℂ` bounded pointwise by
`‖f t‖ ≤ ‖x‖ + ‖sobolevDerivLp 1 x‖`. -/
theorem exists_continuous_bounded_of_memSobolevW2_one {r : ℕ} (hr : 1 ≤ r)
    {x : Lp ℂ 2 (volume : Measure ℝ)} (hx : MemSobolevW2 r x) :
    ∃ f : ℝ → ℂ, (x : ℝ → ℂ) =ᵐ[volume] f ∧ Continuous f ∧
      ∀ t : ℝ, ‖f t‖ ≤ ‖x‖ + ‖sobolevDerivLp 1 x‖ := by
  have hx1 : MemSobolevW2 1 x := memSobolevW2_of_le hr hx
  obtain ⟨f, hxf, hcd, -, -, -⟩ := exists_locallyAC_of_memSobolevW2 le_rfl hx1
  have hfc : Continuous f := hcd.continuous
  refine ⟨f, hxf, hfc, fun t ↦ ?_⟩
  let a : ℝ := t - 1 / 2
  let b : ℝ := t + 1 / 2
  have hab : a < b := by dsimp [a, b]; linarith
  have hlen : b - a = 1 := by dsimp [a, b]; ring
  have hbound := ((sobolevDerivLp_one_hasWeakLineDerivOn hx1).mono
    (Ω' := ⟨Ioo a b, isOpen_Ioo⟩) le_top).norm_le_setAverage_add_integral hab
      (integrableOn_Ioo_of_memLp_two (sobolevDerivLp 1 x) a b) hfc.continuousOn
      (ae_restrict_of_ae hxf) (t := t) ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hvol : volume.real (Ioo a b) = 1 := by simp [Measure.real, hlen]
  have havg : (⨍ s in Ioo a b, ‖(x : ℝ → ℂ) s‖) ≤ ‖x‖ := by
    rw [setAverage_eq, hvol, inv_one, one_smul]
    exact setIntegral_norm_Ioo_le_norm_Lp x hlen
  exact hbound.trans (add_le_add havg (setIntegral_norm_Ioo_le_norm_Lp (sobolevDerivLp 1 x) hlen))

end BoundedContinuousRepresentative

end Papers.arxiv_2405_11363
