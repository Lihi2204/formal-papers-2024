module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinh Van Duong, Tuan Anh Dao, "Sharp
   higher-order $L^2$-asymptotic expansion of solutions to \sigma-evolution equations with
   different damping types", arXiv:2409.04287, https://arxiv.org/abs/2409.04287. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.HausdorffYoungLp
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Convolution
public import Papers.arxiv_2409_04287.Defs

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.HausdorffYoung
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radial Multiplier Scaling and $L^1$ Concentration Estimates

This module establishes the radial Fourier-multiplier integrability, exact $L^2$ dilation scaling,
non-vanishing leading-order norm, smooth Fourier-inversion bridge, and $L^1$-data multiplier
concentration estimates on $\mathbb{R}^n$ under standard Lean axioms.

## Main declarations

* `integrable_rpow_mul_exp_neg_rpow`: integrability of $\|\xi\|^p e^{-c \|\xi\|^\beta}$ on
  $\mathbb{R}^n$ ($n \ge 1$) for $c > 0$, $\beta > 0$, and $p > -n$.
* `memLp_lemma2_7`, `lemma2_7`: $L^2$ membership and $(1 + t)^{-n/(2\beta) - \alpha/\beta}$ decay
  bound for $\|\xi\|^\alpha e^{-c \|\xi\|^\beta t} \chi_{\mathrm{L}}(\|\xi\|)$ when $\alpha > -n/2$.
* `radialPolyExp`, `memLp_radial_poly_exp`, `eLpNorm_radial_poly_exp_scaling`,
  `eLpNorm_radial_poly_exp_pos`, `memLp_and_smooth_invFourier_radial_poly_exp`: exact homogeneity
  scaling, strict positivity when the constant polynomial coefficient is nonzero, moment
  integrability, $C^\infty$ smoothness of the inverse Fourier transform, and $L^2$ Fourier
  inversion for radial polynomial-exponential profiles.
* `memLp_convolution_l2_l1`, `fourier_toLp_convolution_l2_l1_ae`: Young's $L^2 * L^1 \to L^2$
  convolution bound and unitary $L^2$ Fourier convolution identity via Schwartz density.
* `lemma2_8_fourier`, `lemma2_8_fourier_isLittleO`, `lemma2_8`: Fourier-multiplier and
  physical-space convolution $o(t^{-\alpha})$ concentration estimates for $h \in L^1(\mathbb{R}^n)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.04287v2`), Section 3.4:
Lemma 2.7 (`lemma2.7`), Lemma 2.8 (`L^1.Lemma`), and the radial polynomial-exponential scaling and
positivity steps (`Re4.1.4`), formalized under standard Lean axioms.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2409_04287

public section

noncomputable section

open Asymptotics Complex Convolution Filter FourierTransform MeasureTheory Metric SchwartzMap Set
open scoped ContDiff Convolution ENNReal Real Topology

/-! ### Radial Integrability, Dilation Scaling, and Low-Frequency Decay -/

private lemma nontrivial_euclideanSpace_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), fun h ↦ ?_⟩
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) h
  simp at h0

private lemma ae_ne_zero_euclidean {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ξ : EuclideanSpace ℝ (Fin n) ∂volume, ξ ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  rw [ae_iff]
  have hbot : {a : EuclideanSpace ℝ (Fin n) | ¬ a ≠ 0} =
      ((⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Set _) := by
    ext x; simp
  rw [hbot]
  exact Measure.addHaar_submodule volume ⊥ bot_ne_top

private lemma lintegral_comp_smul_euclidean {n : ℕ} {s : ℝ} (hs : 0 < s)
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    (∫⁻ ξ : EuclideanSpace ℝ (Fin n), g (s • ξ) ∂volume) =
      ENNReal.ofReal (s ^ (-(n : ℝ))) * ∫⁻ η : EuclideanSpace ℝ (Fin n), g η ∂volume := by
  let φ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    Homeomorph.smulOfNeZero s hs.ne'
  have hφ : ∀ ξ : EuclideanSpace ℝ (Fin n), g (s • ξ) = g (φ ξ) := fun _ ↦ rfl
  simp_rw [hφ]
  rw [← φ.measurableEmbedding.lintegral_map]
  have hmap : Measure.map (⇑φ) (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal |(s ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹| • volume :=
    Measure.map_addHaar_smul volume hs.ne'
  rw [hmap, lintegral_smul_measure, finrank_euclideanSpace_fin]
  congr 2
  rw [abs_of_pos (inv_pos.mpr (pow_pos hs n)), Real.rpow_neg hs.le, Real.rpow_natCast]

private lemma eLpNorm_comp_smul_two {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {s : ℝ} (hs : 0 < s) (f : EuclideanSpace ℝ (Fin n) → F) :
    eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦ f (s • ξ)) 2 volume =
      ENNReal.ofReal (s ^ (-(n : ℝ) / 2)) * eLpNorm f 2 volume := by
  by_cases hf : AEStronglyMeasurable f volume
  · have hf_smul : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ f (s • ξ)) volume :=
      hf.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume hs.ne')
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hf_smul,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hf]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [lintegral_comp_smul_euclidean hs (fun η ↦ ‖f η‖ₑ ^ (2 : ℝ)),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hs.le _) (by positivity),
      ← Real.rpow_mul hs.le]
    congr 2
  · have hf_smul : ¬ AEStronglyMeasurable
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦ f (s • ξ)) volume := by
      intro h
      have hback := h.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hs.ne'))
      refine hf (hback.congr (Filter.Eventually.of_forall fun ξ ↦ ?_))
      dsimp only [Function.comp_def]
      rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [eLpNorm_of_not_aestronglyMeasurable hf_smul, eLpNorm_of_not_aestronglyMeasurable hf,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs _)).ne']

/-- Radial integrability of $\|\xi\|^p e^{-c \|\xi\|^\beta}$ on $\mathbb{R}^n$ ($n \ge 1$) for
$c > 0$, $\beta > 0$, and $p > -n$. -/
theorem integrable_rpow_mul_exp_neg_rpow {n : ℕ} (hn : 1 ≤ n) {p c β : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hp : -(n : ℝ) < p) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ p * Real.exp (-c * ‖ξ‖ ^ β)) volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  rw [MeasureTheory.integrable_fun_norm_addHaar volume
      (f := fun y : ℝ ↦ y ^ p * Real.exp (-c * y ^ β)),
    finrank_euclideanSpace_fin]
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  have hcont : ContinuousOn
      (fun y : ℝ ↦ y ^ (n - 1) • (y ^ p * Real.exp (-c * y ^ β))) (Ioi 0) := by
    refine ContinuousOn.smul (continuousOn_pow (n - 1)) (ContinuousOn.mul ?_ ?_)
    · exact ContinuousOn.rpow_const continuousOn_id (fun y hy ↦ Or.inl (ne_of_gt hy))
    · exact Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          (fun y hy ↦ Or.inl (ne_of_gt hy))))
  refine IntegrableOn.union ?_ ?_
  · rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    have hpow : IntegrableOn (fun y : ℝ ↦ y ^ ((n : ℝ) - 1 + p)) (Ioo 0 1) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    refine hpow.mono' (hcont.mono Ioo_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun y hy ↦ ?_))
    have hy0 : 0 < y := hy.1
    have hexp_le : Real.exp (-c * y ^ β) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg hy0.le β)
    have hnonneg : 0 ≤ y ^ (n - 1) * (y ^ p * Real.exp (-c * y ^ β)) :=
      mul_nonneg (pow_nonneg hy0.le _)
        (mul_nonneg (Real.rpow_nonneg hy0.le _) (Real.exp_nonneg _))
    rw [smul_eq_mul, Real.norm_of_nonneg hnonneg]
    calc y ^ (n - 1) * (y ^ p * Real.exp (-c * y ^ β))
        ≤ y ^ (n - 1) * (y ^ p * 1) := by gcongr
      _ = y ^ (((n - 1 : ℕ) : ℝ)) * y ^ p := by rw [mul_one, Real.rpow_natCast]
      _ = y ^ ((n : ℝ) - 1 + p) := by
          rw [Nat.cast_sub hn, Nat.cast_one, ← Real.rpow_add hy0]
  · obtain ⟨m, hm⟩ := exists_nat_gt (((n : ℝ) - 1 + p + 2) / β)
    have hmβ : (n : ℝ) - 1 + p + 2 < (m : ℝ) * β := (div_lt_iff₀ hβ).mp hm
    let K : ℝ := (m.factorial : ℝ) / c ^ m
    have hdom : IntegrableOn (fun y : ℝ ↦ K * y ^ (-2 : ℝ)) (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul K
    refine hdom.mono'
      (hcont.mono (Ioi_subset_Ioi zero_le_one) |>.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun y hy ↦ ?_))
    have hy1 : 1 < y := hy
    have hy0 : 0 < y := zero_lt_one.trans hy1
    have hx_pos : 0 < c * y ^ β := mul_pos hc (Real.rpow_pos_of_pos hy0 β)
    have hfact := Real.pow_div_factorial_le_exp (c * y ^ β) hx_pos.le m
    have hpos_lhs : 0 < (c * y ^ β) ^ m / (m.factorial : ℝ) :=
      div_pos (pow_pos hx_pos m) (Nat.cast_pos.mpr (Nat.factorial_pos m))
    have hexp_le : Real.exp (-c * y ^ β) ≤ K * y ^ (-(m : ℝ) * β) := by
      have h1 : (Real.exp (c * y ^ β))⁻¹ ≤ ((c * y ^ β) ^ m / (m.factorial : ℝ))⁻¹ :=
        inv_anti₀ hpos_lhs hfact
      rw [neg_mul, Real.exp_neg]
      refine h1.trans_eq ?_
      rw [inv_div, mul_pow, ← div_div, div_eq_mul_inv K, ← Real.rpow_natCast (y ^ β) m,
        ← Real.rpow_mul hy0.le, ← Real.rpow_neg hy0.le]
      congr 2
      ring
    have hnonneg : 0 ≤ y ^ (n - 1) * (y ^ p * Real.exp (-c * y ^ β)) :=
      mul_nonneg (pow_nonneg hy0.le _)
        (mul_nonneg (Real.rpow_nonneg hy0.le _) (Real.exp_nonneg _))
    rw [smul_eq_mul, Real.norm_of_nonneg hnonneg]
    calc y ^ (n - 1) * (y ^ p * Real.exp (-c * y ^ β))
        ≤ y ^ (n - 1) * (y ^ p * (K * y ^ (-(m : ℝ) * β))) := by gcongr
      _ = K * (y ^ (((n - 1 : ℕ) : ℝ)) * y ^ p * y ^ (-(m : ℝ) * β)) := by
          rw [Real.rpow_natCast]; ring
      _ = K * y ^ ((n : ℝ) - 1 + p - (m : ℝ) * β) := by
          rw [Nat.cast_sub hn, Nat.cast_one, ← Real.rpow_add hy0, ← Real.rpow_add hy0]
          congr 2; ring
      _ ≤ K * y ^ (-2 : ℝ) := by
          have hK : 0 ≤ K := div_nonneg (Nat.cast_nonneg _) (pow_nonneg hc.le _)
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hy1.le (by linarith)) hK

/-- Square-integrability of the radial monomial-exponential profile
$\|\xi\|^\alpha e^{-c \|\xi\|^\beta t}$ on $\mathbb{R}^n$ ($n \ge 1$) for $c, \beta, t > 0$ and
$\alpha > -n / 2$. -/
theorem memLp_rpow_mul_exp_neg_rpow {n : ℕ} (hn : 1 ≤ n) {c β α t : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hα : -(n : ℝ) / 2 < α) (ht : 0 < t) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (((‖ξ‖ ^ α * Real.exp (-c * ‖ξ‖ ^ β * t)) : ℝ) : ℂ)) 2 volume := by
  have hm : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (((‖ξ‖ ^ α * Real.exp (-c * ‖ξ‖ ^ β * t)) : ℝ) : ℂ)) := by
    refine Complex.measurable_ofReal.comp (Measurable.mul ?_ ?_)
    · exact measurable_norm.pow_const α
    · exact Real.measurable_exp.comp (((measurable_norm.pow_const β).const_mul (-c)).mul_const t)
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  have hint := integrable_rpow_mul_exp_neg_rpow (n := n) hn (p := 2 * α) (c := 2 * c * t)
    (by positivity) hβ (by linarith)
  refine hint.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ← Real.rpow_natCast (‖ξ‖ ^ α) 2,
    ← Real.rpow_mul (norm_nonneg ξ), ← Real.exp_nat_mul]
  congr 1
  · congr 1; ring
  · congr 1; push_cast; ring

/-- Exact $L^2$ dilation scaling of $\|\xi\|^\alpha e^{-c \|\xi\|^\beta t}$ on $\mathbb{R}^n$ for
$t > 0$ and $\beta > 0$. -/
theorem eLpNorm_rpow_mul_exp_neg_rpow_scaling {n : ℕ} {c β α t : ℝ}
    (hβ : 0 < β) (ht : 0 < t) :
    (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (((‖ξ‖ ^ α * Real.exp (-c * ‖ξ‖ ^ β * t)) : ℝ) : ℂ)) 2 volume).toReal =
      (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (((‖ξ‖ ^ α * Real.exp (-c * ‖ξ‖ ^ β)) : ℝ) : ℂ)) 2 volume).toReal *
        t ^ (-(n : ℝ) / (2 * β) - α / β) := by
  let s : ℝ := t ^ (1 / β)
  have hs : 0 < s := Real.rpow_pos_of_pos ht _
  let g₀ : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun η ↦ (((‖η‖ ^ α * Real.exp (-c * ‖η‖ ^ β)) : ℝ) : ℂ)
  have hpoint : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (((‖ξ‖ ^ α * Real.exp (-c * ‖ξ‖ ^ β * t)) : ℝ) : ℂ)) =
      ((t ^ (-α / β) : ℝ) : ℂ) • (fun ξ ↦ g₀ (s • ξ)) := by
    funext ξ
    have hnorm : ‖s • ξ‖ = s * ‖ξ‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
    have hsβ : s ^ β = t := by
      rw [← Real.rpow_mul ht.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
    have hsα : s ^ α = t ^ (α / β) := by
      rw [← Real.rpow_mul ht.le]; congr 1; ring
    have hnorm_β : ‖s • ξ‖ ^ β = ‖ξ‖ ^ β * t := by
      rw [hnorm, Real.mul_rpow hs.le (norm_nonneg ξ), hsβ, mul_comm]
    have hnorm_α : ‖s • ξ‖ ^ α = t ^ (α / β) * ‖ξ‖ ^ α := by
      rw [hnorm, Real.mul_rpow hs.le (norm_nonneg ξ), hsα]
    have hcancel : t ^ (-α / β) * t ^ (α / β) = 1 := by
      rw [← Real.rpow_add ht]
      have h0 : -α / β + α / β = 0 := by ring
      rw [h0, Real.rpow_zero]
    simp only [g₀, Pi.smul_apply, smul_eq_mul, hnorm_α, hnorm_β, ← Complex.ofReal_mul]
    congr 1
    calc ‖ξ‖ ^ α * Real.exp (-c * ‖ξ‖ ^ β * t)
        = (t ^ (-α / β) * t ^ (α / β)) * ‖ξ‖ ^ α * Real.exp (-c * ‖ξ‖ ^ β * t) := by
            rw [hcancel, one_mul]
      _ = t ^ (-α / β) * (t ^ (α / β) * ‖ξ‖ ^ α * Real.exp (-c * (‖ξ‖ ^ β * t))) := by ring_nf
  rw [hpoint, eLpNorm_const_smul, eLpNorm_comp_smul_two hs g₀]
  have hnorm_c : ‖((t ^ (-α / β) : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (t ^ (-α / β)) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  have hs_exp : s ^ (-(n : ℝ) / 2) = t ^ (-(n : ℝ) / (2 * β)) := by
    rw [← Real.rpow_mul ht.le]; congr 1; ring
  have hexp_sum : -α / β + -(n : ℝ) / (2 * β) = -(n : ℝ) / (2 * β) - α / β := by ring
  rw [hnorm_c, hs_exp, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht, hexp_sum,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _), mul_comm]

/-- Square-integrability of the low-frequency radial multiplier
$\|\xi\|^\alpha e^{-c \|\xi\|^\beta t} \chi_{\mathrm{L}}(\|\xi\|)$ on $\mathbb{R}^n$ ($n \ge 1$) for
$c, \beta, t > 0$ and $\alpha > -n / 2$. -/
theorem memLp_lemma2_7 {n : ℕ} (hn : 1 ≤ n) (σ σ₁ σ₂ : ℝ) {c β α t : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hα : -(n : ℝ) / 2 < α) (ht : 0 < t) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (((‖ξ‖ ^ α * Real.exp (-c * ‖ξ‖ ^ β * t) *
        cutoffLow σ σ₁ σ₂ ‖ξ‖) : ℝ) : ℂ)) 2 volume := by
  have hm : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (((‖ξ‖ ^ α * Real.exp (-c * ‖ξ‖ ^ β * t) *
        cutoffLow σ σ₁ σ₂ ‖ξ‖) : ℝ) : ℂ)) := by
    refine Complex.measurable_ofReal.comp (Measurable.mul ?_ ?_)
    · exact (measurable_norm.pow_const α).mul
        (Real.measurable_exp.comp (((measurable_norm.pow_const β).const_mul (-c)).mul_const t))
    · exact (continuous_cutoffLow σ σ₁ σ₂).measurable.comp measurable_norm
  refine (memLp_rpow_mul_exp_neg_rpow hn hc hβ hα ht).mono hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (cutoffLow_nonneg σ σ₁ σ₂ ‖ξ‖)]
  exact mul_le_of_le_one_right (abs_nonneg _) (cutoffLow_le_one σ σ₁ σ₂ ‖ξ‖)

/-- Low-frequency radial $L^2$ decay estimate: for $n \ge 1$, $c > 0$, $\beta > 0$, and
$\alpha > -n / 2$, there exists $C > 0$ such that
$\|\|\xi\|^\alpha e^{-c \|\xi\|^\beta t} \chi_{\mathrm{L}}(\|\xi\|)\|_{L^2(\mathbb{R}^n)} \le
C (1 + t)^{-n / (2\beta) - \alpha / \beta}$ for all $t > 0$. -/
theorem lemma2_7 {n : ℕ} (hn : 1 ≤ n) (σ σ₁ σ₂ : ℝ) {c β α : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hα : -(n : ℝ) / 2 < α) :
    ∃ C > 0, ∀ t : ℝ, 0 < t →
      (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (((‖ξ‖ ^ α * Real.exp (-c * ‖ξ‖ ^ β * t) *
          cutoffLow σ σ₁ σ₂ ‖ξ‖) : ℝ) : ℂ)) 2 volume).toReal ≤
        C * (1 + t) ^ (-(n : ℝ) / (2 * β) - α / β) := by
  let g₀ : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun η ↦ (((‖η‖ ^ α * Real.exp (-c * ‖η‖ ^ β)) : ℝ) : ℂ)
  let K : ℝ := Real.exp (c * (epsStar σ σ₁ σ₂) ^ β)
  refine ⟨K * ((eLpNorm g₀ 2 volume).toReal + 1), by positivity, fun t ht ↦ ?_⟩
  have h1t : 0 < 1 + t := by linarith
  let f : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦
    (((‖ξ‖ ^ α * Real.exp (-c * ‖ξ‖ ^ β * t) * cutoffLow σ σ₁ σ₂ ‖ξ‖) : ℝ) : ℂ)
  let dom : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦
    (((K * ‖ξ‖ ^ α * Real.exp (-c * ‖ξ‖ ^ β * (1 + t))) : ℝ) : ℂ)
  have hf_mem : MemLp f 2 volume := memLp_lemma2_7 hn σ σ₁ σ₂ hc hβ hα ht
  have hdom_eq : dom = (K : ℂ) • fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (((‖ξ‖ ^ α * Real.exp (-c * ‖ξ‖ ^ β * (1 + t))) : ℝ) : ℂ) := by
    funext ξ; simp [dom, mul_assoc]
  have hdom_mem : MemLp dom 2 volume := by
    rw [hdom_eq]
    exact (memLp_rpow_mul_exp_neg_rpow hn hc hβ hα h1t).const_smul (K : ℂ)
  have hle_pt : ∀ ξ : EuclideanSpace ℝ (Fin n), ‖f ξ‖ ≤ ‖dom ξ‖ := by
    intro ξ
    by_cases hξ : epsStar σ σ₁ σ₂ ≤ ‖ξ‖
    · have hcut : cutoffLow σ σ₁ σ₂ ‖ξ‖ = 0 := cutoffLow_eq_zero_of_ge σ σ₁ σ₂ hξ
      simp [f, hcut]
    · push Not at hξ
      have hpow_le : ‖ξ‖ ^ β ≤ (epsStar σ σ₁ σ₂) ^ β :=
        Real.rpow_le_rpow (norm_nonneg ξ) hξ.le hβ.le
      have hexp_le : Real.exp (-c * ‖ξ‖ ^ β * t) ≤
          K * Real.exp (-c * ‖ξ‖ ^ β * (1 + t)) := by
        have hsplit : -c * ‖ξ‖ ^ β * t = c * ‖ξ‖ ^ β + (-c * ‖ξ‖ ^ β * (1 + t)) := by ring
        rw [hsplit, Real.exp_add]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
        exact mul_le_mul_of_nonneg_left hpow_le hc.le
      have hcut_abs : |cutoffLow σ σ₁ σ₂ ‖ξ‖| ≤ 1 := by
        rw [abs_of_nonneg (cutoffLow_nonneg σ σ₁ σ₂ ‖ξ‖)]
        exact cutoffLow_le_one σ σ₁ σ₂ ‖ξ‖
      dsimp only [f, dom, K] at hexp_le ⊢
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.abs_exp]
      calc |‖ξ‖ ^ α| * Real.exp (-c * ‖ξ‖ ^ β * t) * |cutoffLow σ σ₁ σ₂ ‖ξ‖|
          ≤ |‖ξ‖ ^ α| * (Real.exp (c * epsStar σ σ₁ σ₂ ^ β) *
              Real.exp (-c * ‖ξ‖ ^ β * (1 + t))) * 1 := by gcongr
        _ = Real.exp (c * epsStar σ σ₁ σ₂ ^ β) * |‖ξ‖ ^ α| *
              Real.exp (-c * ‖ξ‖ ^ β * (1 + t)) := by ring
  have heLp_le : eLpNorm f 2 volume ≤ eLpNorm dom 2 volume :=
    eLpNorm_mono hf_mem.aestronglyMeasurable hle_pt
  have htoReal_le : (eLpNorm f 2 volume).toReal ≤ (eLpNorm dom 2 volume).toReal :=
    ENNReal.toReal_mono hdom_mem.eLpNorm_lt_top.ne heLp_le
  have hdom_norm : (eLpNorm dom 2 volume).toReal =
      K * ((eLpNorm g₀ 2 volume).toReal * (1 + t) ^ (-(n : ℝ) / (2 * β) - α / β)) := by
    rw [hdom_eq, eLpNorm_const_smul]
    have hK_norm : ‖(K : ℂ)‖ₑ = ENNReal.ofReal K := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hK_norm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      eLpNorm_rpow_mul_exp_neg_rpow_scaling hβ h1t]
  refine htoReal_le.trans ?_
  rw [hdom_norm]
  have hpos_pow : 0 ≤ (1 + t) ^ (-(n : ℝ) / (2 * β) - α / β) := Real.rpow_nonneg h1t.le _
  have hK_nonneg : 0 ≤ K := by positivity
  nlinarith

/-! ### Radial Polynomial-Exponential Multipliers and Smooth Inverse Fourier Bridge -/

/-- Radial polynomial-exponential Fourier multiplier
$e^{-c \|\xi\|^\beta t} \|\xi\|^\alpha \sum_{h=0}^M a_h (\|\xi\|^\beta t)^h$ on $\mathbb{R}^n$. -/
def radialPolyExp {n : ℕ} (c β α : ℝ) (M : ℕ) (coeff : ℕ → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (((Real.exp (-c * ‖ξ‖ ^ β * t) * ‖ξ‖ ^ α *
    ∑ h ∈ Finset.range (M + 1), coeff h * (‖ξ‖ ^ β * t) ^ h) : ℝ) : ℂ)

/-- Unapplied unfolding lemma for `radialPolyExp`. -/
theorem radialPolyExp_def {n : ℕ} (c β α : ℝ) (M : ℕ) (coeff : ℕ → ℝ) (t : ℝ) :
    radialPolyExp (n := n) c β α M coeff t = fun ξ ↦
      (((Real.exp (-c * ‖ξ‖ ^ β * t) * ‖ξ‖ ^ α *
        ∑ h ∈ Finset.range (M + 1), coeff h * (‖ξ‖ ^ β * t) ^ h) : ℝ) : ℂ) := by rfl

@[simp]
theorem radialPolyExp_apply {n : ℕ} (c β α : ℝ) (M : ℕ) (coeff : ℕ → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    radialPolyExp c β α M coeff t ξ =
      (((Real.exp (-c * ‖ξ‖ ^ β * t) * ‖ξ‖ ^ α *
        ∑ h ∈ Finset.range (M + 1), coeff h * (‖ξ‖ ^ β * t) ^ h) : ℝ) : ℂ) := by rfl

private lemma measurable_radialPolyExp {n : ℕ} (c β α : ℝ) (M : ℕ) (coeff : ℕ → ℝ) (t : ℝ) :
    Measurable (radialPolyExp (n := n) c β α M coeff t) := by
  rw [radialPolyExp_def]
  refine Complex.measurable_ofReal.comp (Measurable.mul (Measurable.mul ?_ ?_) ?_)
  · exact Real.measurable_exp.comp (((measurable_norm.pow_const β).const_mul (-c)).mul_const t)
  · exact measurable_norm.pow_const α
  · refine Finset.measurable_sum (Finset.range (M + 1)) fun h _ ↦ ?_
    exact measurable_const.mul (((measurable_norm.pow_const β).mul_const t).pow_const h)

/-- Moment integrability of `radialPolyExp`: for $n \ge 1$, $c > 0$, $\beta > 0$,
$\alpha > -n / 2$, $t > 0$, and every $k \in \mathbb{N}$,
$\xi \mapsto \|\xi\|^k \|F(t, \xi)\|$ is integrable on $\mathbb{R}^n$. -/
theorem integrable_norm_pow_mul_radial_poly_exp {n : ℕ} (hn : 1 ≤ n) {c β α : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hα : -(n : ℝ) / 2 < α) (M : ℕ) (coeff : ℕ → ℝ)
    {t : ℝ} (ht : 0 < t) (k : ℕ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖ξ‖ ^ k * ‖radialPolyExp c β α M coeff t ξ‖) volume := by
  have hae_ne := ae_ne_zero_euclidean hn
  let dom : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦
    ∑ h ∈ Finset.range (M + 1), (|coeff h| * t ^ h) *
      (‖ξ‖ ^ (α + (k : ℝ) + (h : ℝ) * β) * Real.exp (-(c * t) * ‖ξ‖ ^ β))
  have hdom : Integrable dom volume := by
    refine integrable_finsetSum (Finset.range (M + 1)) fun h _ ↦ ?_
    have hp : -(n : ℝ) < α + (k : ℝ) + (h : ℝ) * β := by
      have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hh_nonneg : (0 : ℝ) ≤ (h : ℝ) * β := mul_nonneg (Nat.cast_nonneg h) hβ.le
      linarith
    exact (integrable_rpow_mul_exp_neg_rpow hn (mul_pos hc ht) hβ hp).const_mul _
  have hm : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖ξ‖ ^ k * ‖radialPolyExp c β α M coeff t ξ‖) :=
    (measurable_norm.pow_const k).mul (measurable_radialPolyExp c β α M coeff t).norm
  refine hdom.mono' hm.aestronglyMeasurable (hae_ne.mono fun ξ hξ ↦ ?_)
  have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hnonneg : 0 ≤ ‖ξ‖ ^ k * ‖radialPolyExp c β α M coeff t ξ‖ := by positivity
  rw [Real.norm_of_nonneg hnonneg, radialPolyExp_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_mul, Real.abs_exp, abs_of_pos (Real.rpow_pos_of_pos hr α)]
  calc ‖ξ‖ ^ k * (Real.exp (-c * ‖ξ‖ ^ β * t) * ‖ξ‖ ^ α *
        |∑ h ∈ Finset.range (M + 1), coeff h * (‖ξ‖ ^ β * t) ^ h|)
      ≤ ‖ξ‖ ^ k * (Real.exp (-c * ‖ξ‖ ^ β * t) * ‖ξ‖ ^ α *
          ∑ h ∈ Finset.range (M + 1), |coeff h * (‖ξ‖ ^ β * t) ^ h|) := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ h ∈ Finset.range (M + 1),
          ‖ξ‖ ^ k * (Real.exp (-c * ‖ξ‖ ^ β * t) * ‖ξ‖ ^ α *
            |coeff h * (‖ξ‖ ^ β * t) ^ h|) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ = dom ξ := by
        dsimp only [dom]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        have hbt_pos : 0 < ‖ξ‖ ^ β * t := mul_pos (Real.rpow_pos_of_pos hr β) ht
        rw [abs_mul, abs_of_pos (pow_pos hbt_pos h), mul_pow,
          ← Real.rpow_natCast ‖ξ‖ k, ← Real.rpow_natCast (‖ξ‖ ^ β) h,
          ← Real.rpow_mul hr.le]
        have hexp_eq : -c * ‖ξ‖ ^ β * t = -(c * t) * ‖ξ‖ ^ β := by ring
        have hrpow_eq : ‖ξ‖ ^ (k : ℝ) * ‖ξ‖ ^ α * ‖ξ‖ ^ (β * (h : ℝ)) =
            ‖ξ‖ ^ (α + (k : ℝ) + (h : ℝ) * β) := by
          rw [← Real.rpow_add hr, ← Real.rpow_add hr]
          congr 1; ring
        rw [hexp_eq, ← hrpow_eq]
        ring

/-- Integrability ($L^1$ membership) of `radialPolyExp` on $\mathbb{R}^n$ ($n \ge 1$) for
$c, \beta, t > 0$ and $\alpha > -n / 2$. -/
theorem integrable_radial_poly_exp {n : ℕ} (hn : 1 ≤ n) {c β α : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hα : -(n : ℝ) / 2 < α) (M : ℕ) (coeff : ℕ → ℝ)
    {t : ℝ} (ht : 0 < t) :
    Integrable (radialPolyExp (n := n) c β α M coeff t) volume := by
  rw [← integrable_norm_iff (measurable_radialPolyExp c β α M coeff t).aestronglyMeasurable]
  simpa using integrable_norm_pow_mul_radial_poly_exp hn hc hβ hα M coeff ht 0

/-- Square-integrability ($L^2$ membership) of `radialPolyExp` on $\mathbb{R}^n$ ($n \ge 1$) for
$c, \beta, t > 0$ and $\alpha > -n / 2$. -/
theorem memLp_radial_poly_exp {n : ℕ} (hn : 1 ≤ n) {c β α : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hα : -(n : ℝ) / 2 < α) (M : ℕ) (coeff : ℕ → ℝ)
    {t : ℝ} (ht : 0 < t) :
    MemLp (radialPolyExp (n := n) c β α M coeff t) 2 volume := by
  have hsum_mem : MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ∑ h ∈ Finset.range (M + 1), ((coeff h * t ^ h : ℝ) : ℂ) •
        (((‖ξ‖ ^ (α + (h : ℝ) * β) * Real.exp (-c * ‖ξ‖ ^ β * t)) : ℝ) : ℂ)) 2 volume := by
    refine memLp_finsetSum (Finset.range (M + 1)) fun h _ ↦ ?_
    have hαh : -(n : ℝ) / 2 < α + (h : ℝ) * β := by
      have : (0 : ℝ) ≤ (h : ℝ) * β := mul_nonneg (Nat.cast_nonneg h) hβ.le
      linarith
    exact (memLp_rpow_mul_exp_neg_rpow hn hc hβ hαh ht).const_smul
      ((coeff h * t ^ h : ℝ) : ℂ)
  refine hsum_mem.ae_eq ((ae_ne_zero_euclidean hn).mono fun ξ hξ ↦ ?_)
  have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  simp only [radialPolyExp_apply, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [mul_pow, ← Real.rpow_natCast (‖ξ‖ ^ β) h, ← Real.rpow_mul hr.le]
  have hrpow_eq : ‖ξ‖ ^ (α + (h : ℝ) * β) = ‖ξ‖ ^ α * ‖ξ‖ ^ (β * (h : ℝ)) := by
    rw [← Real.rpow_add hr]
    congr 1; ring
  rw [hrpow_eq]
  ring

/-- Exact homogeneity scaling of the $L^2$ norm of `radialPolyExp` for $t > 0$ and $\beta > 0$:
$\|F(t)\|_{L^2(\mathbb{R}^n)} = \|F(1)\|_{L^2(\mathbb{R}^n)} t^{-n / (2\beta) - \alpha / \beta}$. -/
theorem eLpNorm_radial_poly_exp_scaling {n : ℕ} {c β α : ℝ} (hβ : 0 < β)
    (M : ℕ) (coeff : ℕ → ℝ) {t : ℝ} (ht : 0 < t) :
    (eLpNorm (radialPolyExp (n := n) c β α M coeff t) 2 volume).toReal =
      (eLpNorm (radialPolyExp (n := n) c β α M coeff 1) 2 volume).toReal *
        t ^ (-(n : ℝ) / (2 * β) - α / β) := by
  let s : ℝ := t ^ (1 / β)
  have hs : 0 < s := Real.rpow_pos_of_pos ht _
  have hpoint : radialPolyExp (n := n) c β α M coeff t =
      ((t ^ (-α / β) : ℝ) : ℂ) • fun ξ ↦ radialPolyExp c β α M coeff 1 (s • ξ) := by
    funext ξ
    have hnorm : ‖s • ξ‖ = s * ‖ξ‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
    have hsβ : s ^ β = t := by
      rw [← Real.rpow_mul ht.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
    have hsα : s ^ α = t ^ (α / β) := by
      rw [← Real.rpow_mul ht.le]; congr 1; ring
    have hnorm_β : ‖s • ξ‖ ^ β = ‖ξ‖ ^ β * t := by
      rw [hnorm, Real.mul_rpow hs.le (norm_nonneg ξ), hsβ, mul_comm]
    have hnorm_α : ‖s • ξ‖ ^ α = t ^ (α / β) * ‖ξ‖ ^ α := by
      rw [hnorm, Real.mul_rpow hs.le (norm_nonneg ξ), hsα]
    have hcancel : t ^ (-α / β) * t ^ (α / β) = 1 := by
      rw [← Real.rpow_add ht]
      have h0 : -α / β + α / β = 0 := by ring
      rw [h0, Real.rpow_zero]
    simp only [radialPolyExp_apply, Pi.smul_apply, smul_eq_mul, hnorm_α, hnorm_β, mul_one,
      ← Complex.ofReal_mul]
    congr 1
    calc Real.exp (-c * ‖ξ‖ ^ β * t) * ‖ξ‖ ^ α *
            ∑ h ∈ Finset.range (M + 1), coeff h * (‖ξ‖ ^ β * t) ^ h
        = (t ^ (-α / β) * t ^ (α / β)) * Real.exp (-c * ‖ξ‖ ^ β * t) * ‖ξ‖ ^ α *
            ∑ h ∈ Finset.range (M + 1), coeff h * (‖ξ‖ ^ β * t) ^ h := by
          rw [hcancel, one_mul]
      _ = t ^ (-α / β) * (Real.exp (-c * (‖ξ‖ ^ β * t)) * (t ^ (α / β) * ‖ξ‖ ^ α) *
            ∑ h ∈ Finset.range (M + 1), coeff h * (‖ξ‖ ^ β * t) ^ h) := by ring_nf
  rw [hpoint, eLpNorm_const_smul, eLpNorm_comp_smul_two hs]
  have hnorm_c : ‖((t ^ (-α / β) : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (t ^ (-α / β)) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  have hs_exp : s ^ (-(n : ℝ) / 2) = t ^ (-(n : ℝ) / (2 * β)) := by
    rw [← Real.rpow_mul ht.le]; congr 1; ring
  have hexp_sum : -α / β + -(n : ℝ) / (2 * β) = -(n : ℝ) / (2 * β) - α / β := by ring
  rw [hnorm_c, hs_exp, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht, hexp_sum,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _), mul_comm]

/-- Strict positivity of the $L^2$ norm of `radialPolyExp` at $t = 1$ whenever $n \ge 1$,
$c > 0$, $\beta > 0$, $\alpha > -n / 2$, and the constant coefficient `coeff 0` is nonzero. -/
theorem eLpNorm_radial_poly_exp_pos {n : ℕ} (hn : 1 ≤ n) {c β α : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hα : -(n : ℝ) / 2 < α) (M : ℕ) (coeff : ℕ → ℝ)
    (h0 : coeff 0 ≠ 0) :
    0 < (eLpNorm (radialPolyExp (n := n) c β α M coeff 1) 2 volume).toReal := by
  have hmem := memLp_radial_poly_exp (n := n) hn hc hβ hα M coeff zero_lt_one
  rw [← Lp.norm_toLp (radialPolyExp (n := n) c β α M coeff 1) hmem, norm_pos_iff]
  intro hzero_lp
  have hae_zero : radialPolyExp (n := n) c β α M coeff 1 =ᵐ[volume] 0 := by
    have h1 := hmem.coeFn_toLp.symm
    rw [hzero_lp] at h1
    exact h1.trans (Lp.coeFn_zero ℂ 2 volume)
  let P : ℝ → ℝ := fun z ↦ ∑ h ∈ Finset.range (M + 1), coeff h * z ^ h
  have hP_cont : Continuous P := by fun_prop
  have hP0 : P 0 = coeff 0 := by
    simp only [P, Finset.sum_range_succ']
    simp
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦ P (‖ξ‖ ^ β)
  have hg_cont : Continuous g :=
    hP_cont.comp (continuous_norm.rpow_const fun _ ↦ Or.inr hβ.le)
  have hg0 : g 0 ≠ 0 := by
    simp only [g, norm_zero, Real.zero_rpow hβ.ne', hP0]
    exact h0
  let W : Set (EuclideanSpace ℝ (Fin n)) := {ξ | g ξ ≠ 0}
  have hW_open : IsOpen W := isOpen_compl_singleton.preimage hg_cont
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hW_open 0 hg0
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let ξ₀ : EuclideanSpace ℝ (Fin n) := (r / 2) • e₀
  have hξ₀_norm : ‖ξ₀‖ = r / 2 := by
    rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]
  have hξ₀_ne : ξ₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hξ₀_norm
    linarith
  have hξ₀_W : ξ₀ ∈ W := hr_sub (by rw [mem_ball_zero_iff, hξ₀_norm]; linarith)
  let V : Set (EuclideanSpace ℝ (Fin n)) := W \ {0}
  have hV_open : IsOpen V := hW_open.sdiff isClosed_singleton
  have hV_pos : 0 < volume V := hV_open.measure_pos volume ⟨ξ₀, hξ₀_W, hξ₀_ne⟩
  have hV_sub : V ⊆ {ξ | radialPolyExp (n := n) c β α M coeff 1 ξ ≠ 0} := by
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := hξ.2
    have hgξ : g ξ ≠ 0 := hξ.1
    change radialPolyExp (n := n) c β α M coeff 1 ξ ≠ 0
    rw [radialPolyExp_apply]
    simp only [mul_one, Complex.ofReal_ne_zero]
    exact mul_ne_zero
      (mul_ne_zero (Real.exp_ne_zero _) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hξ0) α).ne') hgξ
  have hmeas0 : volume {ξ | radialPolyExp (n := n) c β α M coeff 1 ξ ≠ 0} = 0 := hae_zero
  exact hV_pos.ne' (nonpos_iff_eq_zero.mp ((measure_mono hV_sub).trans_eq hmeas0))

/-- On $L^1(\mathbb{R}^n) \cap L^2(\mathbb{R}^n)$, the unitary $L^2$ Fourier transform agrees
almost everywhere with the classical integral Fourier transform `𝓕 f`. -/
theorem coeFn_fourier_toLp_two_ae {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    (𝓕 (hf₂.toLp f) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) =ᵐ[volume] 𝓕 f :=
  (MeasureTheory.fourierTransformLp_two_eq (hf₂.toLp f)).symm.trans
    (MeasureTheory.fourierTransformLp_eq_fourier_ae (p := 2) le_rfl hf₁ hf₂)

private def negLp (n : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ((Lp.memLp u).comp_measurePreserving (Measure.measurePreserving_neg volume)).toLp
          ((u : EuclideanSpace ℝ (Fin n) → ℂ) ∘ Neg.neg)
      map_add' := fun u v ↦ Lp.ext <| by
        have hmp := Measure.measurePreserving_neg
          (volume : Measure (EuclideanSpace ℝ (Fin n)))
        have hu := (Lp.memLp u).comp_measurePreserving hmp
        have hv := (Lp.memLp v).comp_measurePreserving hmp
        have huv := (Lp.memLp (u + v)).comp_measurePreserving hmp
        filter_upwards [huv.coeFn_toLp, Lp.coeFn_add (hu.toLp _) (hv.toLp _),
          hu.coeFn_toLp, hv.coeFn_toLp,
          hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add u v)]
          with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        exact h5
      map_smul' := fun c u ↦ Lp.ext <| by
        have hmp := Measure.measurePreserving_neg
          (volume : Measure (EuclideanSpace ℝ (Fin n)))
        have hu := (Lp.memLp u).comp_measurePreserving hmp
        have hcu := (Lp.memLp (c • u)).comp_measurePreserving hmp
        filter_upwards [hcu.coeFn_toLp, Lp.coeFn_smul c (hu.toLp _), hu.coeFn_toLp,
          hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c u)]
          with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
        exact h4 }
    1
    (fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_toLp]
      have hmp := Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin n)))
      rw [eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable u) hmp, Lp.norm_def])

private lemma coeFn_negLp {n : ℕ}
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (negLp n u : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x ↦ (u : EuclideanSpace ℝ (Fin n) → ℂ) (-x) :=
  ((Lp.memLp u).comp_measurePreserving (Measure.measurePreserving_neg volume)).coeFn_toLp

private lemma fourierInv_lp_eq_negLp_fourier {n : ℕ}
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (𝓕⁻ u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) =
      negLp n (𝓕 u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
  have hdense : DenseRange
      (SchwartzMap.toLpCLM ℂ (E := EuclideanSpace ℝ (Fin n)) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  refine congrFun (hdense.equalizer
    (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).symm.continuous
    ((negLp n).continuous.comp (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).continuous)
    (funext fun ψ ↦ Lp.ext ?_)) u
  simp only [Function.comp_apply, toLpCLM_apply]
  have h1 : (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).symm (ψ.toLp 2 volume) =
      (𝓕⁻ ψ).toLp 2 volume := SchwartzMap.toLp_fourierInv_eq ψ
  have h2 : Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ (ψ.toLp 2 volume) =
      (𝓕 ψ).toLp 2 volume := SchwartzMap.toLp_fourier_eq ψ
  rw [h1, h2]
  have hmp := Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin n)))
  filter_upwards [(𝓕⁻ ψ).coeFn_toLp 2 volume, coeFn_negLp ((𝓕 ψ).toLp 2 volume),
    hmp.quasiMeasurePreserving.ae_eq_comp ((𝓕 ψ).coeFn_toLp 2 volume)] with x hx1 hx2 hx3
  rw [hx1, hx2]
  have hx3' : (((𝓕 ψ).toLp 2 volume : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin n) → ℂ) (-x) =
      (𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (-x) := hx3
  rw [hx3', SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq_fourier_neg]

/-- Smoothness ($C^\infty$) of the classical inverse Fourier transform `𝓕⁻ f` when all polynomial
moments $\xi \mapsto \|\xi\|^k \|f(\xi)\|$ ($k \in \mathbb{N}$) are integrable. -/
theorem contDiff_fourierInv_of_moment_integrable {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : ∀ k : ℕ, Integrable (fun ξ ↦ ‖ξ‖ ^ k * ‖f ξ‖) volume) :
    ContDiff ℝ (⊤ : ℕ∞) (𝓕⁻ f) := by
  have hfour : ContDiff ℝ (⊤ : ℕ∞) (𝓕 f) :=
    Real.contDiff_fourier fun k _ ↦ hf k
  have heq : 𝓕⁻ f = (𝓕 f) ∘ Neg.neg := funext (Real.fourierInv_eq_fourier_neg f)
  rw [heq]
  exact hfour.comp contDiff_neg

private lemma coeFn_fourierInv_toLp_two_ae {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ((𝓕⁻ (hf₂.toLp f) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
      EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] 𝓕⁻ f := by
  let u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := hf₂.toLp f
  have hmp := Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin n)))
  rw [fourierInv_lp_eq_negLp_fourier u]
  filter_upwards [coeFn_negLp (𝓕 u),
    hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_fourier_toLp_two_ae hf₁ hf₂)] with x hx1 hx2
  rw [hx1]
  have hx2' : ((𝓕 u : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin n) → ℂ) (-x) = 𝓕 f (-x) := hx2
  rw [hx2', Real.fourierInv_eq_fourier_neg]

/-- For $f \in L^1(\mathbb{R}^n) \cap L^2(\mathbb{R}^n)$, the classical inverse Fourier transform
`𝓕⁻ f` belongs to $L^2(\mathbb{R}^n)$. -/
theorem memLp_fourierInv_of_integrable_of_memLp {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    MemLp (𝓕⁻ f) 2 volume :=
  (Lp.memLp (𝓕⁻ (hf₂.toLp f) : Lp ℂ 2 volume)).ae_eq (coeFn_fourierInv_toLp_two_ae hf₁ hf₂)

/-- Unitary $L^2$ Fourier inversion for $f \in L^1(\mathbb{R}^n) \cap L^2(\mathbb{R}^n)$: the
unitary $L^2$ Fourier transform of `𝓕⁻ f` equals `f` almost everywhere. -/
theorem fourier_toLp_fourierInv_ae {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hφ : MemLp (𝓕⁻ f) 2 volume := memLp_fourierInv_of_integrable_of_memLp hf₁ hf₂) :
    (𝓕 (hφ.toLp (𝓕⁻ f)) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) =ᵐ[volume] f := by
  have heq_lp : hφ.toLp (𝓕⁻ f) =
      (𝓕⁻ (hf₂.toLp f) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
    Lp.ext (hφ.coeFn_toLp.trans (coeFn_fourierInv_toLp_two_ae hf₁ hf₂).symm)
  rw [heq_lp, FourierInvPair.fourier_fourierInv_eq]
  exact hf₂.coeFn_toLp

/-- Combined moment integrability, $C^\infty$ smoothness, $L^2$ membership, and unitary $L^2$
Fourier inversion for the inverse Fourier transform of `radialPolyExp`. -/
theorem memLp_and_smooth_invFourier_radial_poly_exp {n : ℕ} (hn : 1 ≤ n) {c β α : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hα : -(n : ℝ) / 2 < α) (M : ℕ) (coeff : ℕ → ℝ)
    {t : ℝ} (ht : 0 < t) :
    (∀ k : ℕ, Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖ξ‖ ^ k * ‖radialPolyExp c β α M coeff t ξ‖) volume) ∧
    ContDiff ℝ (⊤ : ℕ∞) (𝓕⁻ (radialPolyExp (n := n) c β α M coeff t)) ∧
    ∃ hφ : MemLp (𝓕⁻ (radialPolyExp (n := n) c β α M coeff t)) 2 volume,
      (𝓕 (hφ.toLp (𝓕⁻ (radialPolyExp (n := n) c β α M coeff t))) :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) =ᵐ[volume]
        radialPolyExp (n := n) c β α M coeff t := by
  have hmom := fun k : ℕ ↦ integrable_norm_pow_mul_radial_poly_exp hn hc hβ hα M coeff ht k
  have hf₁ := integrable_radial_poly_exp hn hc hβ hα M coeff ht
  have hf₂ := memLp_radial_poly_exp hn hc hβ hα M coeff ht
  exact ⟨hmom, contDiff_fourierInv_of_moment_integrable hmom,
    memLp_fourierInv_of_integrable_of_memLp hf₁ hf₂,
    fourier_toLp_fourierInv_ae hf₁ hf₂⟩

/-! ### Young's $L^2 * L^1$ Convolution Bridge and $L^1$ Concentration Estimates -/

/-- Young's convolution membership: if $\varphi \in L^2(\mathbb{R}^n)$ and
$h \in L^1(\mathbb{R}^n)$, then $\varphi * h \in L^2(\mathbb{R}^n)$. -/
theorem memLp_convolution_l2_l1 {n : ℕ} {φ h : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : MemLp φ 2 volume) (hh : Integrable h volume) :
    MemLp (φ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) 2 volume := by
  rw [memLp_iff]
  have hle := MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq
    (ContinuousLinearMap.mul ℂ ℂ) (p := 2) (q := 2) (r := 1)
    one_le_two le_rfl (by rw [inv_one, add_comm])
    hφ.aestronglyMeasurable hh.aestronglyMeasurable
  exact hle.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top eNorm_lt_top hφ.eLpNorm_lt_top)
    ((memLp_one_iff_integrable.mpr hh).eLpNorm_lt_top))

/-- Young's $L^2 * L^1 \to L^2$ norm inequality on $\mathbb{R}^n$. -/
theorem eLpNorm_convolution_l2_l1_le {n : ℕ} {φ h : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : MemLp φ 2 volume) (hh : Integrable h volume) :
    (eLpNorm (φ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) 2 volume).toReal ≤
      (eLpNorm φ 2 volume).toReal * ∫ x, ‖h x‖ := by
  have hle := MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq
    (ContinuousLinearMap.mul ℂ ℂ) (p := 2) (q := 2) (r := 1)
    one_le_two le_rfl (by rw [inv_one, add_comm])
    hφ.aestronglyMeasurable hh.aestronglyMeasurable
  have hmul_norm : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_le_one]
    exact ContinuousLinearMap.opNorm_mul_le ℂ ℂ
  have hle' : eLpNorm (φ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) 2 volume ≤
      eLpNorm φ 2 volume * eLpNorm h 1 volume := by
    refine hle.trans ?_
    calc ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm φ 2 volume * eLpNorm h 1 volume
        ≤ 1 * eLpNorm φ 2 volume * eLpNorm h 1 volume := by gcongr
      _ = eLpNorm φ 2 volume * eLpNorm h 1 volume := by rw [one_mul]
  have hfin : eLpNorm φ 2 volume * eLpNorm h 1 volume ≠ ⊤ :=
    (ENNReal.mul_lt_top hφ.eLpNorm_lt_top
      (memLp_one_iff_integrable.mpr hh).eLpNorm_lt_top).ne
  have htr := ENNReal.toReal_mono hfin hle'
  rw [ENNReal.toReal_mul, eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hh.aestronglyMeasurable] at htr
  exact htr

private lemma ae_convolutionExistsAt_l2_l1 {n : ℕ} {φ h : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : MemLp φ 2 volume) (hh : Integrable h volume) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
      ConvolutionExistsAt φ h x (ContinuousLinearMap.mul ℂ ℂ) volume := by
  have hl := MeasureTheory.eLpNorm_lconvolution_le
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (p := 2) (q := 2) (r := 1) one_le_two le_rfl (by rw [inv_one, add_comm])
    hφ.aestronglyMeasurable.eNorm hh.aestronglyMeasurable.eNorm
  have hlt : eLpNorm (((fun t ↦ ‖φ t‖ₑ) ⋆ₗ[volume] fun t ↦ ‖h t‖ₑ)) 2 volume < ⊤ := by
    rw [eLpNorm_eNorm φ hφ.aestronglyMeasurable, eLpNorm_eNorm h hh.aestronglyMeasurable] at hl
    exact hl.trans_lt (ENNReal.mul_lt_top hφ.eLpNorm_lt_top
      (memLp_one_iff_integrable.mpr hh).eLpNorm_lt_top)
  have hm_lconv : AEMeasurable (((fun t ↦ ‖φ t‖ₑ) ⋆ₗ[volume] fun t ↦ ‖h t‖ₑ)) volume :=
    (aestronglyMeasurable_of_eLpNorm_ne_top hlt.ne).aemeasurable
  have hlint_lt := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hlt
  simp only [ENNReal.toReal_ofNat, eNorm_eq_self] at hlint_lt
  have hae_fin := ae_lt_top' (hm_lconv.pow_const (2 : ℝ)) hlint_lt.ne
  filter_upwards [hae_fin] with x hx
  have hx' : ((fun t ↦ ‖φ t‖ₑ) ⋆ₗ[volume] fun t ↦ ‖h t‖ₑ) x < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hx
    exact lt_irrefl ⊤ hx
  have hm_prod : AEStronglyMeasurable (fun t ↦ ContinuousLinearMap.mul ℂ ℂ (φ t) (h (x - t)))
      volume := by
    have hsub : QuasiMeasurePreserving (fun t : EuclideanSpace ℝ (Fin n) ↦ x - t) volume volume :=
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
    exact hφ.aestronglyMeasurable.mul (hh.aestronglyMeasurable.comp_quasiMeasurePreserving hsub)
  refine ⟨hm_prod, ?_⟩
  rw [HasFiniteIntegral]
  refine (lintegral_mono fun t ↦ ?_).trans_lt hx'
  simp [sub_eq_add_neg, add_comm]

private lemma convolution_congr_left {n : ℕ} {φ₁ φ₂ h : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : φ₁ =ᵐ[volume] φ₂) :
    (φ₁ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) =
      (φ₂ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) := by
  funext x
  simp only [convolution_def]
  refine integral_congr_ae (hφ.mono fun t ht ↦ ?_)
  dsimp only
  rw [ht]

private def convRightLp {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh : Integrable h volume) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        (memLp_convolution_l2_l1 (Lp.memLp u) hh).toLp
          ((u : EuclideanSpace ℝ (Fin n) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h)
      map_add' := fun u v ↦ Lp.ext <| by
        have hu := memLp_convolution_l2_l1 (Lp.memLp u) hh
        have hv := memLp_convolution_l2_l1 (Lp.memLp v) hh
        have huv := memLp_convolution_l2_l1 (Lp.memLp (u + v)) hh
        have hcongr := convolution_congr_left (h := h) (Lp.coeFn_add u v)
        filter_upwards [huv.coeFn_toLp, Lp.coeFn_add (hu.toLp _) (hv.toLp _),
          hu.coeFn_toLp, hv.coeFn_toLp,
          ae_convolutionExistsAt_l2_l1 (Lp.memLp u) hh,
          ae_convolutionExistsAt_l2_l1 (Lp.memLp v) hh]
          with x h1 h2 h3 h4 hex_u hex_v
        rw [h1, hcongr, h2, Pi.add_apply, h3, h4]
        simp only [convolution_def]
        have hadd : ∀ t : EuclideanSpace ℝ (Fin n),
            ContinuousLinearMap.mul ℂ ℂ (((u : EuclideanSpace ℝ (Fin n) → ℂ) +
              (v : EuclideanSpace ℝ (Fin n) → ℂ)) t) (h (x - t)) =
              ContinuousLinearMap.mul ℂ ℂ ((u : EuclideanSpace ℝ (Fin n) → ℂ) t) (h (x - t)) +
                ContinuousLinearMap.mul ℂ ℂ ((v : EuclideanSpace ℝ (Fin n) → ℂ) t) (h (x - t)) :=
          fun t ↦ by rw [Pi.add_apply, map_add, add_apply]
        simp_rw [hadd]
        exact integral_add hex_u hex_v
      map_smul' := fun c u ↦ Lp.ext <| by
        have hu := memLp_convolution_l2_l1 (Lp.memLp u) hh
        have hcu := memLp_convolution_l2_l1 (Lp.memLp (c • u)) hh
        have hcongr := convolution_congr_left (h := h) (Lp.coeFn_smul c u)
        filter_upwards [hcu.coeFn_toLp, Lp.coeFn_smul c (hu.toLp _), hu.coeFn_toLp]
          with x h1 h2 h3
        rw [h1, hcongr, RingHom.id_apply, h2, Pi.smul_apply, h3, smul_convolution, Pi.smul_apply] }
    (∫ x, ‖h x‖)
    (fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def, mul_comm]
      exact eLpNorm_convolution_l2_l1_le (Lp.memLp u) hh)

private lemma coeFn_convRightLp {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : Integrable h volume)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (convRightLp hh u : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      ((u : EuclideanSpace ℝ (Fin n) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) :=
  (memLp_convolution_l2_l1 (Lp.memLp u) hh).coeFn_toLp

private lemma memLp_mul_fourier_l1 {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : Integrable h volume)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    MemLp (fun ξ ↦ (u : EuclideanSpace ℝ (Fin n) → ℂ) ξ * 𝓕 h ξ) 2 volume := by
  have hcont : Continuous (𝓕 h) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hh
  have hm : AEStronglyMeasurable (fun ξ ↦ (u : EuclideanSpace ℝ (Fin n) → ℂ) ξ * 𝓕 h ξ) volume :=
    (Lp.aestronglyMeasurable u).mul hcont.aestronglyMeasurable
  let C : ℝ := ∫ x, ‖h x‖
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ norm_nonneg _
  refine ((Lp.memLp u).const_smul (C : ℂ)).mono hm (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [Pi.smul_apply]
  rw [norm_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hC, mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.norm_fourier_le_integral_norm h ξ) (norm_nonneg _)

private def mulFourierLp {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh : Integrable h volume) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_mul_fourier_l1 hh u).toLp
        (fun ξ ↦ (u : EuclideanSpace ℝ (Fin n) → ℂ) ξ * 𝓕 h ξ)
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [(memLp_mul_fourier_l1 hh (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mul_fourier_l1 hh u).toLp _) ((memLp_mul_fourier_l1 hh v).toLp _),
          (memLp_mul_fourier_l1 hh u).coeFn_toLp, (memLp_mul_fourier_l1 hh v).coeFn_toLp,
          Lp.coeFn_add u v] with ξ h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, add_mul]
      map_smul' := fun c u ↦ Lp.ext <| by
        filter_upwards [(memLp_mul_fourier_l1 hh (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mul_fourier_l1 hh u).toLp _),
          (memLp_mul_fourier_l1 hh u).coeFn_toLp, Lp.coeFn_smul c u] with ξ h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, mul_assoc] }
    (∫ x, ‖h x‖)
    (fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp]
      let C : ℝ := ∫ x, ‖h x‖
      have hC : 0 ≤ C := integral_nonneg fun _ ↦ norm_nonneg _
      have hle : eLpNorm (fun ξ ↦ (u : EuclideanSpace ℝ (Fin n) → ℂ) ξ * 𝓕 h ξ) 2 volume ≤
          ENNReal.ofReal C * eLpNorm u 2 volume := by
        have hmono : eLpNorm (fun ξ ↦ (u : EuclideanSpace ℝ (Fin n) → ℂ) ξ * 𝓕 h ξ) 2 volume ≤
            eLpNorm ((C : ℂ) • (u : EuclideanSpace ℝ (Fin n) → ℂ)) 2 volume := by
          refine eLpNorm_mono (memLp_mul_fourier_l1 hh u).aestronglyMeasurable fun ξ ↦ ?_
          dsimp only [Pi.smul_apply]
          rw [norm_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hC, mul_comm]
          exact mul_le_mul_of_nonneg_right (Real.norm_fourier_le_integral_norm h ξ) (norm_nonneg _)
        rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg hC] at hmono
        exact hmono
      have hfin : (ENNReal.ofReal C * eLpNorm u 2 volume) ≠ ⊤ :=
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp u).eLpNorm_lt_top).ne
      have htr := ENNReal.toReal_mono hfin hle
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ← Lp.norm_def] at htr
      exact htr)

private lemma coeFn_mulFourierLp {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : Integrable h volume)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (mulFourierLp hh u : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ ↦ (u : EuclideanSpace ℝ (Fin n) → ℂ) ξ * 𝓕 h ξ :=
  (memLp_mul_fourier_l1 hh u).coeFn_toLp

/-- Unitary $L^2$ Fourier convolution theorem for $\varphi \in L^2(\mathbb{R}^n)$ and
$h \in L^1(\mathbb{R}^n)$: $\mathcal{F}(\varphi * h) = \mathcal{F}(\varphi) \cdot \widehat{h}$
almost everywhere. -/
theorem fourier_toLp_convolution_l2_l1_ae {n : ℕ} {φ h : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : MemLp φ 2 volume) (hh : Integrable h volume)
    (hconv : MemLp (φ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) 2 volume :=
      memLp_convolution_l2_l1 hφ hh) :
    (𝓕 (hconv.toLp (φ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h)) :
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) =ᵐ[volume]
      fun ξ ↦ (𝓕 (hφ.toLp φ) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ *
        𝓕 h ξ := by
  have hdense : DenseRange
      (SchwartzMap.toLpCLM ℂ (E := EuclideanSpace ℝ (Fin n)) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hop : ∀ u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      (𝓕 (convRightLp hh u) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) =
        mulFourierLp hh (𝓕 u) := by
    intro u
    refine congrFun (hdense.equalizer
      ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).continuous.comp
        (convRightLp hh).continuous)
      ((mulFourierLp hh).continuous.comp
        (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).continuous)
      (funext fun ψ ↦ Lp.ext ?_)) u
    simp only [Function.comp_apply, toLpCLM_apply]
    have hψ1 : Integrable (ψ : EuclideanSpace ℝ (Fin n) → ℂ) volume := ψ.integrable
    have hconv_int : Integrable
        ((ψ : EuclideanSpace ℝ (Fin n) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) volume := by
      rw [← memLp_one_iff_integrable, memLp_iff]
      have hle1 := MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq
        (ContinuousLinearMap.mul ℂ ℂ) (p := 1) (q := 1) (r := 1)
        le_rfl le_rfl (by rw [inv_one])
        hψ1.aestronglyMeasurable hh.aestronglyMeasurable
      exact hle1.trans_lt (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top eNorm_lt_top (memLp_one_iff_integrable.mpr hψ1).eLpNorm_lt_top)
        (memLp_one_iff_integrable.mpr hh).eLpNorm_lt_top)
    have hconv_eq : convRightLp hh (ψ.toLp 2 volume) =
        (memLp_convolution_l2_l1 (ψ.memLp 2 volume) hh).toLp
          ((ψ : EuclideanSpace ℝ (Fin n) → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) := by
      refine Lp.ext ?_
      have hcongr := convolution_congr_left (h := h) (ψ.coeFn_toLp 2 volume)
      filter_upwards [coeFn_convRightLp hh (ψ.toLp 2 volume),
        (memLp_convolution_l2_l1 (ψ.memLp 2 volume) hh).coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, hcongr]
    have h1 : Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ
        (convRightLp hh (ψ.toLp 2 volume)) =
        (𝓕 (convRightLp hh (ψ.toLp 2 volume)) :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) := rfl
    have h2 : Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ (ψ.toLp 2 volume) =
        (𝓕 ψ).toLp 2 volume := SchwartzMap.toLp_fourier_eq ψ
    rw [h1, h2, hconv_eq]
    filter_upwards [coeFn_fourier_toLp_two_ae hconv_int
      (memLp_convolution_l2_l1 (ψ.memLp 2 volume) hh),
      coeFn_mulFourierLp hh ((𝓕 ψ).toLp 2 volume),
      (𝓕 ψ).coeFn_toLp 2 volume] with ξ hx1 hx2 hx3
    rw [hx1, hx2, hx3, SchwartzMap.fourier_coe, Real.fourier_mul_convolution_eq hψ1 hh]
  have hu_conv : hconv.toLp (φ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) =
      convRightLp hh (hφ.toLp φ) := by
    refine Lp.ext ?_
    have hcongr := convolution_congr_left (h := h) hφ.coeFn_toLp
    filter_upwards [hconv.coeFn_toLp, coeFn_convRightLp hh (hφ.toLp φ)] with x hx1 hx2
    rw [hx1, hx2, hcongr]
  rw [hu_conv, hop (hφ.toLp φ)]
  exact coeFn_mulFourierLp hh (𝓕 (hφ.toLp φ))

/-- $L^2$ membership of the convolution-minus-mean-profile difference
$\varphi * h - (\int_{\mathbb{R}^n} h) \varphi$. -/
theorem memLp_convolution_sub_integral_mul {n : ℕ} {φ h : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : MemLp φ 2 volume) (hh : Integrable h volume) :
    MemLp (fun x ↦ (φ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) x -
      (∫ y, h y) * φ x) 2 volume :=
  (memLp_convolution_l2_l1 hφ hh).sub (hφ.const_mul (∫ y, h y))

/-- Unitary $L^2$ Fourier transform of $\varphi * h - (\int_{\mathbb{R}^n} h) \varphi$. -/
theorem fourier_toLp_convolution_sub_integral_mul_ae {n : ℕ}
    {φ h : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : MemLp φ 2 volume) (hh : Integrable h volume) :
    (𝓕 ((memLp_convolution_sub_integral_mul hφ hh).toLp
      (fun x ↦ (φ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) x - (∫ y, h y) * φ x)) :
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) =ᵐ[volume]
      fun ξ ↦ (𝓕 (hφ.toLp φ) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ *
        (𝓕 h ξ - ∫ y, h y) := by
  let hconv := memLp_convolution_l2_l1 hφ hh
  have hsub_lp : (memLp_convolution_sub_integral_mul hφ hh).toLp
      (fun x ↦ (φ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) x - (∫ y, h y) * φ x) =
      hconv.toLp (φ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) +
        (-(∫ y, h y)) • hφ.toLp φ := by
    refine Lp.ext ?_
    filter_upwards [(memLp_convolution_sub_integral_mul hφ hh).coeFn_toLp,
      Lp.coeFn_add (hconv.toLp _) ((-(∫ y, h y)) • hφ.toLp φ),
      hconv.coeFn_toLp, Lp.coeFn_smul (-(∫ y, h y)) (hφ.toLp φ), hφ.coeFn_toLp]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, h5, smul_eq_mul]
    ring
  rw [hsub_lp, FourierAdd.fourier_add, FourierSMul.fourier_smul]
  filter_upwards [Lp.coeFn_add (𝓕 (hconv.toLp _)) ((-(∫ y, h y)) • 𝓕 (hφ.toLp φ)),
    Lp.coeFn_smul (-(∫ y, h y)) (𝓕 (hφ.toLp φ)),
    fourier_toLp_convolution_l2_l1_ae hφ hh hconv] with ξ h1 h2 h3
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, smul_eq_mul]
  ring

private lemma norm_fourierChar_sub_one_le (θ : ℝ) :
    ‖(Real.fourierChar θ : ℂ) - 1‖ ≤ 2 * Real.pi * |θ| := by
  rw [Real.fourierChar_apply]
  set x : ℝ := 2 * Real.pi * θ
  have hhalf : Complex.exp (↑x * Complex.I) - 1 =
      Complex.exp (↑(x / 2) * Complex.I) * (2 * Complex.I * ↑(Real.sin (x / 2))) := by
    have h1 : Complex.exp (↑x * Complex.I) =
        Complex.exp (↑(x / 2) * Complex.I) * Complex.exp (↑(x / 2) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : (1 : ℂ) =
        Complex.exp (↑(x / 2) * Complex.I) * Complex.exp (↑(-(x / 2)) * Complex.I) := by
      rw [← Complex.exp_add]; push_cast; ring_nf; simp
    rw [h1, h2, ← mul_sub, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hhalf, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_ofNat, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, mul_one]
  calc 2 * |Real.sin (x / 2)|
      ≤ 2 * |x / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
    _ = |x| := by rw [abs_div, abs_two]; ring
    _ = 2 * Real.pi * |θ| := by
        rw [abs_mul, abs_of_pos Real.two_pi_pos]

private lemma norm_fourierChar_sub_one_le_two (θ : ℝ) :
    ‖(Real.fourierChar θ : ℂ) - 1‖ ≤ 2 := by
  calc ‖(Real.fourierChar θ : ℂ) - 1‖
      ≤ ‖(Real.fourierChar θ : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [Circle.norm_coe, norm_one]; norm_num

private lemma exists_ball_compl_integral_norm_lt {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh : Integrable h volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ, ‖h y‖ < ε := by
  have htend : Tendsto
      (fun R : ℝ ↦ ∫ y, ((closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ).indicator
        (fun z ↦ ‖h z‖) y) atTop (nhds (∫ _ : EuclideanSpace ℝ (Fin n), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖h y‖)
      (Filter.Eventually.of_forall fun R ↦
        hh.norm.aestronglyMeasurable.indicator measurableSet_closedBall.compl)
      (Filter.Eventually.of_forall fun R ↦ Filter.Eventually.of_forall fun y ↦
        (norm_indicator_le_norm_self _ _).trans_eq (Real.norm_of_nonneg (norm_nonneg _)))
      hh.norm (Filter.Eventually.of_forall fun y ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ‖y‖] with R hR
    symm
    refine indicator_of_notMem ?_ _
    rw [mem_compl_iff, Classical.not_not, mem_closedBall_zero_iff]
    exact hR
  rw [integral_zero] at htend
  have hev := ((htend.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop (0 : ℝ))).exists
  obtain ⟨R, hR_lt, hR_pos⟩ := hev
  rw [integral_indicator measurableSet_closedBall.compl] at hR_lt
  exact ⟨R, hR_pos, hR_lt⟩

private lemma norm_fourier_sub_integral_le_of_radius {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh : Integrable h volume)
    {R : ℝ} (hR : 0 ≤ R) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖𝓕 h ξ - ∫ y, h y‖ ≤
      (2 * Real.pi * R * ∫ y, ‖h y‖) * ‖ξ‖ +
        2 * ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ, ‖h y‖ := by
  have hf_int : Integrable (fun y ↦ Real.fourierChar (-inner ℝ y ξ) • h y) volume :=
    (Real.fourierIntegral_convergent_iff ξ).mpr hh
  have hsub_eq : 𝓕 h ξ - ∫ y, h y =
      ∫ y, ((Real.fourierChar (-inner ℝ y ξ) : ℂ) - 1) * h y := by
    rw [Real.fourier_eq, ← integral_sub hf_int hh]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [Pi.sub_apply]
    rw [Circle.smul_def, smul_eq_mul, sub_mul, one_mul]
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ ‖((Real.fourierChar (-inner ℝ y ξ) : ℂ) - 1) * h y‖
  have hg_meas : AEStronglyMeasurable g volume := by
    have hc : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
        (Real.fourierChar (-inner ℝ y ξ) : ℂ) - 1) :=
      (continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)).sub
        continuous_const
    exact (hc.aestronglyMeasurable.mul hh.aestronglyMeasurable).norm
  have hg_int : Integrable g volume := by
    refine (hh.norm.const_mul 2).mono' hg_meas (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [g]
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_fourierChar_sub_one_le_two _) (norm_nonneg _)
  rw [hsub_eq]
  refine (norm_integral_le_integral_norm _).trans ?_
  let B : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 R
  have hsplit : (∫ y in B, g y) + (∫ y in Bᶜ, g y) = ∫ y, g y :=
    integral_add_compl measurableSet_closedBall hg_int
  rw [← hsplit]
  refine add_le_add ?_ ?_
  · have hB : ∫ y in B, g y ≤ ∫ y in B, (2 * Real.pi * R * ‖ξ‖) * ‖h y‖ := by
      refine setIntegral_mono_on hg_int.integrableOn (hh.norm.const_mul _).integrableOn
        measurableSet_closedBall fun y hy ↦ ?_
      rw [mem_closedBall_zero_iff] at hy
      dsimp only [g]
      calc ‖((Real.fourierChar (-inner ℝ y ξ) : ℂ) - 1) * h y‖
          = ‖(Real.fourierChar (-inner ℝ y ξ) : ℂ) - 1‖ * ‖h y‖ := norm_mul _ _
        _ ≤ (2 * Real.pi * |-inner ℝ y ξ|) * ‖h y‖ := by
            gcongr; exact norm_fourierChar_sub_one_le _
        _ ≤ (2 * Real.pi * (R * ‖ξ‖)) * ‖h y‖ := by
            rw [abs_neg]
            gcongr
            exact (abs_real_inner_le_norm y ξ).trans
              (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
        _ = (2 * Real.pi * R * ‖ξ‖) * ‖h y‖ := by ring
    refine hB.trans ?_
    have hall : ∫ y in B, (2 * Real.pi * R * ‖ξ‖) * ‖h y‖ ≤
        ∫ y, (2 * Real.pi * R * ‖ξ‖) * ‖h y‖ :=
      setIntegral_le_integral (hh.norm.const_mul _)
        (Filter.Eventually.of_forall fun _ ↦ by positivity)
    refine hall.trans_eq ?_
    rw [integral_const_mul]
    ring
  · have hBc : ∫ y in Bᶜ, g y ≤ ∫ y in Bᶜ, 2 * ‖h y‖ := by
      refine setIntegral_mono_on hg_int.integrableOn (hh.norm.const_mul 2).integrableOn
        measurableSet_closedBall.compl fun y _ ↦ ?_
      dsimp only [g]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_fourierChar_sub_one_le_two _) (norm_nonneg _)
    exact hBc.trans_eq (integral_const_mul 2 _)

/-- Fourier-multiplier $L^1$ concentration lemma: if $h \in L^1(\mathbb{R}^n)$ and the multiplier
family $M(t, \xi)$ satisfies $\|\|\xi\|^s M(t, \xi)\|_{L^2} \le C_0 t^{-\alpha}$ and
$\|\|\xi\|^{s+1} M(t, \xi)\|_{L^2} \le C_1 t^{-\alpha - \beta}$ for $t \ge 1$ with $s \ge 0$ and
$\beta > 0$, then
$t^\alpha \|\|\xi\|^s M(t, \xi) (\widehat{h}(\xi) - \int h)\|_{L^2(\mathbb{R}^n)} \to 0$ as
$t \to \infty$. -/
theorem lemma2_8_fourier {n : ℕ} {s α β : ℝ} (hs : 0 ≤ s) (hβ : 0 < β)
    {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh : Integrable h volume)
    {M : ℝ → EuclideanSpace ℝ (Fin n) → ℂ} {C₀ C₁ : ℝ}
    (hM₀ : ∀ t : ℝ, 1 ≤ t →
      MemLp (fun ξ ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) * M t ξ) 2 volume ∧
        (eLpNorm (fun ξ ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) * M t ξ) 2 volume).toReal ≤ C₀ * t ^ (-α))
    (hM₁ : ∀ t : ℝ, 1 ≤ t →
      MemLp (fun ξ ↦ ((‖ξ‖ ^ (s + 1) : ℝ) : ℂ) * M t ξ) 2 volume ∧
        (eLpNorm (fun ξ ↦ ((‖ξ‖ ^ (s + 1) : ℝ) : ℂ) * M t ξ) 2 volume).toReal ≤
          C₁ * t ^ (-α - β)) :
    Tendsto (fun t : ℝ ↦
      t ^ α * (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ((‖ξ‖ ^ s : ℝ) : ℂ) * M t ξ * (𝓕 h ξ - ∫ y, h y)) 2 volume).toReal)
      atTop (nhds 0) := by
  have hC₀_nonneg : 0 ≤ C₀ := by
    have h1 := (hM₀ 1 le_rfl).2
    rw [Real.one_rpow, mul_one] at h1
    exact ENNReal.toReal_nonneg.trans h1
  have hC₁_nonneg : 0 ≤ C₁ := by
    have h1 := (hM₁ 1 le_rfl).2
    rw [Real.one_rpow, mul_one] at h1
    exact ENNReal.toReal_nonneg.trans h1
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let ε : ℝ := δ / (4 * (C₀ + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨R, hR_pos, hR_tail⟩ := exists_ball_compl_integral_norm_lt hh hε
  let K_R : ℝ := 2 * Real.pi * R * ∫ y, ‖h y‖
  have hK_R : 0 ≤ K_R := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  have htend_β : Tendsto (fun t : ℝ ↦ K_R * C₁ * t ^ (-β)) atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_rpow_neg_atTop hβ).const_mul (K_R * C₁)
  have hev := (htend_β.eventually (gt_mem_nhds (half_pos hδ))).and (eventually_ge_atTop (1 : ℝ))
  refine hev.mono fun t ⟨ht_small, ht1⟩ ↦ ?_
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  obtain ⟨hm₀, hb₀⟩ := hM₀ t ht1
  obtain ⟨hm₁, hb₁⟩ := hM₁ t ht1
  let g₀ : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) * M t ξ
  let g₁ : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦ ((‖ξ‖ ^ (s + 1) : ℝ) : ℂ) * M t ξ
  have hmeas_prod : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ((‖ξ‖ ^ s : ℝ) : ℂ) * M t ξ * (𝓕 h ξ - ∫ y, h y)) volume := by
    have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦ 𝓕 h ξ - ∫ y, h y) :=
      (VectorFourier.fourierIntegral_continuous
        Real.continuous_fourierChar (innerSL ℝ).continuous₂ hh).sub continuous_const
    exact hm₀.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin n),
      ‖((‖ξ‖ ^ s : ℝ) : ℂ) * M t ξ * (𝓕 h ξ - ∫ y, h y)‖ ≤
        K_R * ‖g₁ ξ‖ + (2 * ε) * ‖g₀ ξ‖ := by
    intro ξ
    have hdiff := norm_fourier_sub_integral_le_of_radius hh hR_pos.le ξ
    have htail_le : 2 * ∫ y in (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ, ‖h y‖ ≤ 2 * ε :=
      by linarith
    have hrpow : ‖ξ‖ ^ s * ‖ξ‖ = ‖ξ‖ ^ (s + 1) := by
      rcases eq_or_lt_of_le (norm_nonneg ξ) with h0 | hpos
      · rw [← h0, mul_zero, Real.zero_rpow (by positivity)]
      · exact (Real.rpow_add_one hpos.ne' s).symm
    have hg₀_norm : ‖g₀ ξ‖ = ‖ξ‖ ^ s * ‖M t ξ‖ := by
      simp [g₀, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) s)]
    have hg₁_norm : ‖g₁ ξ‖ = ‖ξ‖ ^ (s + 1) * ‖M t ξ‖ := by
      simp [g₁, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) (s + 1))]
    rw [norm_mul, hg₁_norm, hg₀_norm]
    calc (‖ξ‖ ^ s * ‖M t ξ‖) * ‖𝓕 h ξ - ∫ y, h y‖
        ≤ (‖ξ‖ ^ s * ‖M t ξ‖) * (K_R * ‖ξ‖ + 2 * ε) := by
          gcongr
          exact hdiff.trans (by linarith)
      _ = K_R * ((‖ξ‖ ^ s * ‖ξ‖) * ‖M t ξ‖) + (2 * ε) * (‖ξ‖ ^ s * ‖M t ξ‖) := by ring
      _ = K_R * (‖ξ‖ ^ (s + 1) * ‖M t ξ‖) + (2 * ε) * (‖ξ‖ ^ s * ‖M t ξ‖) := by rw [hrpow]
  let maj : EuclideanSpace ℝ (Fin n) → ℝ :=
    (K_R • fun ξ ↦ ‖g₁ ξ‖) + ((2 * ε) • fun ξ ↦ ‖g₀ ξ‖)
  have heLp_le : eLpNorm (fun ξ ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) * M t ξ * (𝓕 h ξ - ∫ y, h y)) 2 volume ≤
      eLpNorm maj 2 volume :=
    eLpNorm_mono_real hmeas_prod hpt
  have hmaj_tri : eLpNorm maj 2 volume ≤
      ENNReal.ofReal K_R * eLpNorm g₁ 2 volume +
        ENNReal.ofReal (2 * ε) * eLpNorm g₀ 2 volume := by
    refine (eLpNorm_add_le one_le_two).trans ?_
    gcongr
    · rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hK_R,
        eLpNorm_norm g₁ hm₁.aestronglyMeasurable]
    · rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity),
        eLpNorm_norm g₀ hm₀.aestronglyMeasurable]
  have hfin_rhs : ENNReal.ofReal K_R * eLpNorm g₁ 2 volume +
      ENNReal.ofReal (2 * ε) * eLpNorm g₀ 2 volume ≠ ⊤ :=
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm₁.eLpNorm_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm₀.eLpNorm_lt_top⟩).ne
  have htr_le := ENNReal.toReal_mono hfin_rhs (heLp_le.trans hmaj_tri)
  rw [ENNReal.toReal_add
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm₁.eLpNorm_lt_top).ne
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm₀.eLpNorm_lt_top).ne,
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hK_R, ENNReal.toReal_ofReal (by positivity)] at htr_le
  have hnonneg_val : 0 ≤ t ^ α * (eLpNorm (fun ξ ↦
      ((‖ξ‖ ^ s : ℝ) : ℂ) * M t ξ * (𝓕 h ξ - ∫ y, h y)) 2 volume).toReal :=
    mul_nonneg (Real.rpow_nonneg ht_pos.le α) ENNReal.toReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg_val]
  have hmul_le : t ^ α * (eLpNorm (fun ξ ↦
      ((‖ξ‖ ^ s : ℝ) : ℂ) * M t ξ * (𝓕 h ξ - ∫ y, h y)) 2 volume).toReal ≤
      K_R * C₁ * t ^ (-β) + 2 * ε * C₀ := by
    calc t ^ α * (eLpNorm (fun ξ ↦
            ((‖ξ‖ ^ s : ℝ) : ℂ) * M t ξ * (𝓕 h ξ - ∫ y, h y)) 2 volume).toReal
        ≤ t ^ α * (K_R * (eLpNorm g₁ 2 volume).toReal +
            2 * ε * (eLpNorm g₀ 2 volume).toReal) :=
          mul_le_mul_of_nonneg_left htr_le (Real.rpow_nonneg ht_pos.le α)
      _ ≤ t ^ α * (K_R * (C₁ * t ^ (-α - β)) + 2 * ε * (C₀ * t ^ (-α))) := by
          gcongr
      _ = K_R * C₁ * (t ^ α * t ^ (-α - β)) + 2 * ε * C₀ * (t ^ α * t ^ (-α)) := by ring
      _ = K_R * C₁ * t ^ (-β) + 2 * ε * C₀ := by
          rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
          have h1 : α + (-α - β) = -β := by ring
          have h2 : α + -α = 0 := by ring
          rw [h1, h2, Real.rpow_zero, mul_one]
  have hεC₀ : 2 * ε * C₀ < δ / 2 := by
    have hpos_den : 0 < C₀ + 1 := by linarith
    have heq_ε : 2 * ε * C₀ = (δ / 2) * (C₀ / (C₀ + 1)) := by
      dsimp only [ε]
      field_simp [hpos_den.ne']
      ring
    rw [heq_ε]
    calc (δ / 2) * (C₀ / (C₀ + 1))
        < (δ / 2) * 1 := by
          gcongr
          rw [div_lt_one hpos_den]
          linarith
      _ = δ / 2 := mul_one _
  linarith

/-- `IsLittleO` formulation of the Fourier-multiplier $L^1$ concentration lemma. -/
theorem lemma2_8_fourier_isLittleO {n : ℕ} {s α β : ℝ} (hs : 0 ≤ s) (hβ : 0 < β)
    {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh : Integrable h volume)
    {M : ℝ → EuclideanSpace ℝ (Fin n) → ℂ} {C₀ C₁ : ℝ}
    (hM₀ : ∀ t : ℝ, 1 ≤ t →
      MemLp (fun ξ ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) * M t ξ) 2 volume ∧
        (eLpNorm (fun ξ ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) * M t ξ) 2 volume).toReal ≤ C₀ * t ^ (-α))
    (hM₁ : ∀ t : ℝ, 1 ≤ t →
      MemLp (fun ξ ↦ ((‖ξ‖ ^ (s + 1) : ℝ) : ℂ) * M t ξ) 2 volume ∧
        (eLpNorm (fun ξ ↦ ((‖ξ‖ ^ (s + 1) : ℝ) : ℂ) * M t ξ) 2 volume).toReal ≤
          C₁ * t ^ (-α - β)) :
    (fun t : ℝ ↦ (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ((‖ξ‖ ^ s : ℝ) : ℂ) * M t ξ * (𝓕 h ξ - ∫ y, h y)) 2 volume).toReal) =o[atTop]
      (fun t : ℝ ↦ t ^ (-α)) := by
  have htend := lemma2_8_fourier hs hβ hh hM₀ hM₁
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [(Metric.tendsto_nhds.mp htend c hc), eventually_gt_atTop (0 : ℝ)]
    with t ht ht_pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (Real.rpow_nonneg ht_pos.le α) ENNReal.toReal_nonneg)] at ht
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg,
    Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le (-α))]
  have hmul := mul_le_mul_of_nonneg_left ht.le (Real.rpow_nonneg ht_pos.le (-α))
  calc (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ((‖ξ‖ ^ s : ℝ) : ℂ) * M t ξ * (𝓕 h ξ - ∫ y, h y)) 2 volume).toReal
      = (t ^ (-α) * t ^ α) * (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ((‖ξ‖ ^ s : ℝ) : ℂ) * M t ξ * (𝓕 h ξ - ∫ y, h y)) 2 volume).toReal := by
        rw [← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    _ = t ^ (-α) * (t ^ α * (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ((‖ξ‖ ^ s : ℝ) : ℂ) * M t ξ * (𝓕 h ξ - ∫ y, h y)) 2 volume).toReal) := by ring
    _ ≤ t ^ (-α) * c := hmul
    _ = c * t ^ (-α) := mul_comm _ _

/-- Physical-space convolution $L^1$ concentration lemma: if $h \in L^1(\mathbb{R}^n)$ and
$\varphi(t, \cdot) \in L^2(\mathbb{R}^n)$ satisfies
$\||D|^s \varphi(t)\|_{L^2} \le C_0 t^{-\alpha}$ and
$\||D|^{s+1} \varphi(t)\|_{L^2} \le C_1 t^{-\alpha - \beta}$ for $t \ge 1$ with $s \ge 0$ and
$\beta > 0$, then
$\||D|^s (\varphi(t) * h - (\int_{\mathbb{R}^n} h) \varphi(t))\|_{L^2(\mathbb{R}^n)} =
o(t^{-\alpha})$ as $t \to \infty$ (generalizing smooth $\varphi(t, \cdot)$ to arbitrary
$L^2(\mathbb{R}^n)$ profiles across all dimensions $n \in \mathbb{N}$ and $\alpha \in \mathbb{R}$).
-/
theorem lemma2_8 {n : ℕ} {s α β : ℝ} (hs : 0 ≤ s) (hβ : 0 < β)
    {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh : Integrable h volume)
    {φ : ℝ → EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ_L2 : ∀ t : ℝ, 0 < t → MemLp (φ t) 2 volume)
    {C₀ C₁ : ℝ}
    (hD₀ : ∀ (t : ℝ) (ht : 1 ≤ t),
      MemLp (fun ξ ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
        (𝓕 ((hφ_L2 t (zero_lt_one.trans_le ht)).toLp (φ t)) :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ) 2 volume ∧
        (eLpNorm (fun ξ ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
          (𝓕 ((hφ_L2 t (zero_lt_one.trans_le ht)).toLp (φ t)) :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ) 2 volume).toReal ≤
          C₀ * t ^ (-α))
    (hD₁ : ∀ (t : ℝ) (ht : 1 ≤ t),
      MemLp (fun ξ ↦ ((‖ξ‖ ^ (s + 1) : ℝ) : ℂ) *
        (𝓕 ((hφ_L2 t (zero_lt_one.trans_le ht)).toLp (φ t)) :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ) 2 volume ∧
        (eLpNorm (fun ξ ↦ ((‖ξ‖ ^ (s + 1) : ℝ) : ℂ) *
          (𝓕 ((hφ_L2 t (zero_lt_one.trans_le ht)).toLp (φ t)) :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ) 2 volume).toReal ≤
          C₁ * t ^ (-α - β)) :
    (fun t : Ioi (0 : ℝ) ↦
      (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ((‖ξ‖ ^ s : ℝ) : ℂ) *
          (𝓕 ((memLp_convolution_sub_integral_mul (hφ_L2 t.1 t.2) hh).toLp
            (fun x ↦ (φ t.1 ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) x -
              (∫ y, h y) * φ t.1 x)) :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ) 2 volume).toReal) =o[atTop]
      (fun t : Ioi (0 : ℝ) ↦ (t : ℝ) ^ (-α)) := by
  let M : ℝ → EuclideanSpace ℝ (Fin n) → ℂ := fun t ξ ↦
    if ht : 0 < t then
      (𝓕 ((hφ_L2 t ht).toLp (φ t)) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ
    else 0
  have hM₀ : ∀ t : ℝ, 1 ≤ t →
      MemLp (fun ξ ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) * M t ξ) 2 volume ∧
        (eLpNorm (fun ξ ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) * M t ξ) 2 volume).toReal ≤ C₀ * t ^ (-α) := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have heq : (fun ξ ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) * M t ξ) =
        fun ξ ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
          (𝓕 ((hφ_L2 t ht0).toLp (φ t)) : Lp ℂ 2 volume) ξ := by
      funext ξ; simp only [M, ht0, ↓reduceDIte]
    rw [heq]
    exact hD₀ t ht
  have hM₁ : ∀ t : ℝ, 1 ≤ t →
      MemLp (fun ξ ↦ ((‖ξ‖ ^ (s + 1) : ℝ) : ℂ) * M t ξ) 2 volume ∧
        (eLpNorm (fun ξ ↦ ((‖ξ‖ ^ (s + 1) : ℝ) : ℂ) * M t ξ) 2 volume).toReal ≤
          C₁ * t ^ (-α - β) := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have heq : (fun ξ ↦ ((‖ξ‖ ^ (s + 1) : ℝ) : ℂ) * M t ξ) =
        fun ξ ↦ ((‖ξ‖ ^ (s + 1) : ℝ) : ℂ) *
          (𝓕 ((hφ_L2 t ht0).toLp (φ t)) : Lp ℂ 2 volume) ξ := by
      funext ξ; simp only [M, ht0, ↓reduceDIte]
    rw [heq]
    exact hD₁ t ht
  have ho := lemma2_8_fourier_isLittleO hs hβ hh hM₀ hM₁
  rw [Asymptotics.isLittleO_iff] at ho ⊢
  intro c hc
  obtain ⟨T, hT⟩ := eventually_atTop.mp (ho hc)
  refine eventually_atTop.mpr ⟨⟨max T 1, lt_max_of_lt_right zero_lt_one⟩, fun t ht ↦ ?_⟩
  have htT : T ≤ (t : ℝ) := (le_max_left T 1).trans (Subtype.coe_le_coe.mpr ht)
  have heLp_eq : eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ((‖ξ‖ ^ s : ℝ) : ℂ) *
        (𝓕 ((memLp_convolution_sub_integral_mul (hφ_L2 t.1 t.2) hh).toLp
          (fun x ↦ (φ t.1 ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] h) x -
            (∫ y, h y) * φ t.1 x)) :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ) 2 volume =
      eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ((‖ξ‖ ^ s : ℝ) : ℂ) * M t.1 ξ * (𝓕 h ξ - ∫ y, h y)) 2 volume := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [fourier_toLp_convolution_sub_integral_mul_ae (hφ_L2 t.1 t.2) hh] with ξ hξ
    have ht0 : 0 < (t : ℝ) := t.2
    rw [hξ]
    simp only [M, ht0, ↓reduceDIte, mul_assoc]
  rw [heLp_eq]
  exact hT t.1 htT

end

end

end Papers.arxiv_2409_04287
