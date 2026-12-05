module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Daniel Abreu, Franz Luef, and Mohammed Ziyat, "Beurling density theorems for sampling and
interpolation on the flat cylinder", arXiv:2412.21094 (v2), https://arxiv.org/abs/2412.21094
(DOI: 10.1016/j.bulsci.2026.103892). Original paper copyright (c) 2024-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_21094.CylinderFock
public import Papers.arxiv_2412_21094.QuasiPeriodicL2

import PaperLib.Analysis.SeipSamplingInterpolation.CarlesonMeasure
import PaperLib.Analysis.SeipSamplingInterpolation.FrameSynthesis
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Cylindrical Bargmann Transform and Theta-Gabor Frame/Riesz Duality

This module formalizes the cylindrical Bargmann transform connecting the quasi-periodic $L^2$
space $L^2_\nu(0, 1)$ to the cylindrical Bargmann--Fock space $\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}
/ \mathbb{Z})$, uniform Gaussian weight pinching of the cylindrical reproducing kernel, and the
exact equivalence between theta-Gabor frames/Riesz sequences in $L^2_\nu(0, 1)$ and
sampling/interpolating sets in $\mathcal{F}_{2,\nu}^\pi(\mathbb{C} / \mathbb{Z})$.

## Main declarations

- Cylindrical Bargmann kernel and integral: `cylinderBargmannKernel`,
  `norm_cylinderBargmannKernel`, `cylinderBargmannIntegral`,
  `integrable_mul_cylinderBargmannKernel`, `cylinderBargmannIntegral_quasiPeriodicMode`.
- Unitary $\pi$-scaled and general $\alpha$-scaled Bargmann transforms:
  `cylinderBargmannPi`, `cylinderBargmannPi_quasiPeriodicModeBasis`,
  `cylinderBargmannPi_apply_eq_integral`, `cylinderBargmannPi_apply_eq_inner_thetaGabor`,
  `norm_inner_thetaGaborFamily_eq`, `cylinderBargmannAlpha`,
  `cylinderBargmannAlpha_apply_eq_integral`, `norm_cylinderBargmannAlpha_apply`.
- Reproducing kernel Gaussian weight bounds and Riesz characterization:
  `cylinderKernelLowerBound`, `cylinderKernelLowerBound_pos`,
  `cylinderKernelLowerBound_le_norm_cylinderFockKernel_mul_exp`,
  `norm_cylinderFockKernel_mul_exp_le`,
  `exists_isInterpolatingSet_cylinderFock_iff_exists_isRieszSequence`.
- Theta-Gabor frame and Riesz sequence duality:
  `isHilbertFrame_thetaGaborFamily_iff_rkhs`, `isRieszSequence_thetaGaborFamily_iff_rkhs`.

## Source correspondence

From `Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`):
- Bargmann transform & modes (§§1.1, 2.1): `cylinderBargmannKernel`,
  `cylinderBargmannIntegral`, `integrable_mul_cylinderBargmannKernel`,
  `cylinderBargmannIntegral_quasiPeriodicMode`.
- Bargmann–STFT & periodization identities (§§1.1, 1.3): `cylinderBargmannPi`,
  `cylinderBargmannPi_apply_eq_integral`,
  `cylinderBargmannPi_apply_eq_inner_thetaGabor`,
  `norm_inner_thetaGaborFamily_eq`, `cylinderBargmannAlpha`.
- Sampling, theta-Gabor frames, & Theorem 2 (§§1.2, 1.3, 2.3):
  `cylinderKernelLowerBound`,
  `cylinderKernelLowerBound_le_norm_cylinderFockKernel_mul_exp`,
  `norm_cylinderFockKernel_mul_exp_le`,
  `isHilbertFrame_thetaGaborFamily_iff_rkhs`,
  `isRieszSequence_thetaGaborFamily_iff_rkhs`.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace Complex Gabor
open scoped Real ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2412_21094

/-! ### 1. Cylindrical Bargmann Kernel and Integral -/

/-- Cylindrical Bargmann kernel
`K_B^α(z, t) = 2^{1/4} exp (2 α t z - α t² - (α / 2) z²)`. -/
def cylinderBargmannKernel (α : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
    Complex.exp (2 * (α : ℂ) * (t : ℂ) * z - (α : ℂ) * (t : ℂ) ^ 2 - (α / 2 : ℂ) * z ^ 2)

/-- Definitional equation for `Complex.cylinderBargmannKernel`. -/
theorem cylinderBargmannKernel_def (α : ℝ) (z : ℂ) (t : ℝ) :
    cylinderBargmannKernel α z t =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        Complex.exp (2 * (α : ℂ) * (t : ℂ) * z - (α : ℂ) * (t : ℂ) ^ 2 - (α / 2 : ℂ) * z ^ 2) := by
  rfl

@[simp, grind =]
theorem cylinderBargmannKernel_apply (α : ℝ) (z : ℂ) (t : ℝ) :
    cylinderBargmannKernel α z t =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        Complex.exp (2 * (α : ℂ) * (t : ℂ) * z - (α : ℂ) * (t : ℂ) ^ 2 - (α / 2 : ℂ) * z ^ 2) := by
  rfl

/-- Continuity of `t ↦ cylinderBargmannKernel α z t`. -/
@[fun_prop]
theorem continuous_cylinderBargmannKernel (α : ℝ) (z : ℂ) :
    Continuous (cylinderBargmannKernel α z) := by
  unfold cylinderBargmannKernel; fun_prop

/-- Exact pointwise modulus
`‖cylinderBargmannKernel α z t‖ = 2^{1/4} exp ((α / 2) ‖z‖²) exp (-α (t - Re z)²)`. -/
theorem norm_cylinderBargmannKernel (α : ℝ) (z : ℂ) (t : ℝ) :
    ‖cylinderBargmannKernel α z t‖ =
      (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp ((α / 2) * ‖z‖ ^ 2) * Real.exp (-α * (t - z.re) ^ 2) := by
  rw [cylinderBargmannKernel_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _), Complex.norm_exp,
    mul_assoc ((2 : ℝ) ^ (1 / 4 : ℝ)), ← Real.exp_add]
  congr 2
  have hre : (2 * (α : ℂ) * (t : ℂ) * z - (α : ℂ) * (t : ℂ) ^ 2 - (α / 2 : ℂ) * z ^ 2).re =
      2 * α * t * z.re - α * t ^ 2 - (α / 2) * (z.re ^ 2 - z.im ^ 2) := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, sq, Complex.div_ofNat_re,
      Complex.div_ofNat_im]
    ring
  rw [hre, Complex.sq_norm, Complex.normSq_apply]; ring

private lemma norm_cylinderBargmannKernel_le_exp_abs {α : ℝ} (hα : 0 < α) (z : ℂ) (t : ℝ) :
    ‖cylinderBargmannKernel α z t‖ ≤
      ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp ((α / 2) * ‖z‖ ^ 2 + α * (|z.re| + 1))) *
        Real.exp (-α * |t|) := by
  rw [norm_cylinderBargmannKernel, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg zero_le_two _)
  have htri : |t| ≤ |t - z.re| + |z.re| := by
    simpa only [sub_add_cancel] using abs_add_le (t - z.re) z.re
  nlinarith [sq_nonneg (|t - z.re| - 1 / 2), sq_abs (t - z.re)]

private lemma memWienerShiftSpace_cylinderBargmannKernel {α : ℝ} (hα : 0 < α) (z : ℂ) :
    Gabor.MemWienerShiftSpace (cylinderBargmannKernel α z) :=
  Gabor.memWienerShiftSpace_of_exp_decay
    (continuous_cylinderBargmannKernel α z).aestronglyMeasurable hα
    (C := (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp ((α / 2) * ‖z‖ ^ 2 + α * (|z.re| + 1)))
    (by positivity) (norm_cylinderBargmannKernel_le_exp_abs hα z)

private lemma memWienerShiftSpace_conj_cylinderBargmannKernel {α : ℝ} (hα : 0 < α) (z : ℂ) :
    Gabor.MemWienerShiftSpace (fun t : ℝ ↦ conj (cylinderBargmannKernel α z t)) :=
  Gabor.memWienerShiftSpace_of_exp_decay
    (continuous_star.comp (continuous_cylinderBargmannKernel α z)).aestronglyMeasurable hα
    (C := (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp ((α / 2) * ‖z‖ ^ 2 + α * (|z.re| + 1)))
    (by positivity) fun t ↦ by
      simpa only [RCLike.norm_conj] using norm_cylinderBargmannKernel_le_exp_abs hα z t

/-- Cylindrical Bargmann integral operator
`(ℬ^α f)(z) = ∫ t : ℝ, f t * cylinderBargmannKernel α z t`. -/
def cylinderBargmannIntegral (α : ℝ) (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, f t * cylinderBargmannKernel α z t

/-- Definitional equation for `Complex.cylinderBargmannIntegral`. -/
theorem cylinderBargmannIntegral_def (α : ℝ) (f : ℝ → ℂ) (z : ℂ) :
    cylinderBargmannIntegral α f z = ∫ t : ℝ, f t * cylinderBargmannKernel α z t := by rfl

@[simp, grind =]
theorem cylinderBargmannIntegral_apply (α : ℝ) (f : ℝ → ℂ) (z : ℂ) :
    cylinderBargmannIntegral α f z = ∫ t : ℝ, f t * cylinderBargmannKernel α z t := by rfl

private lemma setLIntegral_Ico_int_shift_real (g : ℝ → ℝ≥0∞) (k : ℤ) :
    ∫⁻ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), g x ∂volume =
      ∫⁻ x in Set.Ico (0 : ℝ) 1, g (x + k) ∂volume := by
  have hpre : (fun x : ℝ ↦ x + (k : ℝ)) ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1) = Set.Ico (0 : ℝ) 1 := by
    ext x; simp only [mem_preimage, mem_Ico]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [← hpre, ← (measurePreserving_add_right (volume : Measure ℝ)
    (k : ℝ)).setLIntegral_comp_preimage_emb (measurableEmbedding_addRight (k : ℝ)) g]

/-- Integrability of `t ↦ f t * cylinderBargmannKernel α z t` on `ℝ` for `α > 0` and
`f : QuasiPeriodicL2 ν`, using `1`-periodicity of `‖f t‖` and Gaussian decay on `[k, k+1)`. -/
theorem integrable_mul_cylinderBargmannKernel {α ν : ℝ} (hα : 0 < α)
    (f : QuasiPeriodicL2 ν) (z : ℂ) :
    Integrable (fun t : ℝ ↦ (f : ℝ → ℂ) t * cylinderBargmannKernel α z t) volume := by
  obtain ⟨hmeas, w, hw0, hwsum, hbound⟩ :=
    Gabor.memWienerShiftSpace_iff.mp (memWienerShiftSpace_cylinderBargmannKernel hα z)
  refine ⟨(aestronglyMeasurable_coe f).mul hmeas, ?_⟩
  change ∫⁻ t : ℝ, ‖(f : ℝ → ℂ) t * cylinderBargmannKernel α z t‖ₑ ∂volume < ⊤
  have hf1 : ∫⁻ u in Set.Ico (0 : ℝ) 1, ‖(f : ℝ → ℂ) u‖ₑ ∂volume < ⊤ :=
    ((memLp_Ico_coe f).integrable one_le_two).2
  have hunion : (⋃ k : ℤ, Set.Ico (k : ℝ) ((k : ℝ) + 1)) = Set.univ := by
    ext x; exact ⟨fun _ ↦ trivial,
      fun _ ↦ mem_iUnion.mpr ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℤ ↦ Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
    intro j k _; rw [Function.onFun, Set.disjoint_left]; intro x ⟨hj1, hj2⟩ ⟨hk1, hk2⟩
    have h1 : j < k + 1 := by exact_mod_cast hj1.trans_lt hk2
    have h2 : k < j + 1 := by exact_mod_cast hk1.trans_lt hj2
    omega
  have hnorm_per : ∀ (u : ℝ) (k : ℤ), ‖(f : ℝ → ℂ) (u + k)‖ = ‖(f : ℝ → ℂ) u‖ := fun u k ↦ by
    rw [isQuasiPeriodic_iff.mp (isQuasiPeriodic_coe f) u k, norm_mul,
      show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (ν : ℂ) =
        ((2 * Real.pi * (k : ℝ) * ν : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hle_lint : ∫⁻ t : ℝ, ‖(f : ℝ → ℂ) t * cylinderBargmannKernel α z t‖ₑ ∂volume ≤
      (∑' k : ℤ, ENNReal.ofReal (w k)) * ∫⁻ u in Set.Ico (0 : ℝ) 1, ‖(f : ℝ → ℂ) u‖ₑ ∂volume := by
    rw [← setLIntegral_univ, ← hunion, lintegral_iUnion (fun _ ↦ measurableSet_Ico) hdisj,
      ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun k ↦ ?_
    rw [setLIntegral_Ico_int_shift_real, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' measurableSet_Ico (.of_forall fun u hu ↦ ?_)
    rw [eNorm_mul, ← ofReal_norm ((f : ℝ → ℂ) (u + k)), hnorm_per u k, ofReal_norm,
      ← ofReal_norm (cylinderBargmannKernel α z (u + k)), mul_comm]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hbound k u hu)) bot_le
  have hw_top : ∑' k : ℤ, ENNReal.ofReal (w k) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hw0 hwsum]; exact ENNReal.ofReal_lt_top
  exact hle_lint.trans_lt (ENNReal.mul_lt_top hw_top hf1)

private lemma cylinderBargmannIntegral_eq_inner_periodizeQuasiLp {α ν : ℝ} (hα : 0 < α)
    (f : QuasiPeriodicL2 ν) (z : ℂ) :
    cylinderBargmannIntegral α (f : ℝ → ℂ) z =
      ⟪periodizeQuasiLp ν (memWienerShiftSpace_conj_cylinderBargmannKernel hα z), f⟫_ℂ := by
  rw [← inner_conj_symm, inner_periodizeQuasiLp_eq_integral, ← integral_conj,
    cylinderBargmannIntegral_apply]
  exact integral_congr_ae (.of_forall fun t ↦ by simp only [map_mul, RCLike.conj_conj])

/-- Exact evaluation of `cylinderBargmannIntegral α` on the quasi-periodic exponential mode
`t ↦ exp (2π i (k + ν) t)`. -/
theorem cylinderBargmannIntegral_quasiPeriodicMode {α : ℝ} [hα : Fact (0 < α)] (ν : ℝ)
    (k : ℤ) (z : ℂ) :
    cylinderBargmannIntegral α
        (fun t ↦ Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) + ν) * t)) z =
      (((2 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.pi / α) *
        Real.exp (-(Real.pi ^ 2 * ((k : ℝ) + ν) ^ 2 / α)) : ℝ) : ℂ) *
        cylinderFockMode α ν k z := by
  have hpos : 0 < α := hα.out
  rw [cylinderBargmannIntegral_apply]
  let c : ℂ := 2 * (α : ℂ) * z + 2 * Real.pi * Complex.I * ((k : ℂ) + (ν : ℂ))
  have hfun : (fun t : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) + ν) * t) * cylinderBargmannKernel α z t) =
      fun t : ℝ ↦ (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-(α : ℂ) * (t : ℂ) ^ 2 + c * (t : ℂ) + (-(α / 2 : ℂ) * z ^ 2)) := by
    ext t; rw [cylinderBargmannKernel_apply, mul_left_comm, ← Complex.exp_add]
    congr 2; dsimp only [c]; ring
  rw [hfun, integral_const_mul,
    integral_cexp_quadratic (b := -(α : ℂ)) (by simpa using hpos) c (-(α / 2 : ℂ) * z ^ 2),
    neg_neg, cylinderFockMode_apply]
  have hsqrt : ((Real.pi : ℂ) / (α : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / α) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
  have hexp_arg : -(α / 2 : ℂ) * z ^ 2 - c ^ 2 / (4 * -(α : ℂ)) =
      ((-(Real.pi ^ 2 * ((k : ℝ) + ν) ^ 2 / α) : ℝ) : ℂ) +
        ((α / 2 : ℂ) * z ^ 2 + 2 * Real.pi * Complex.I * ((k : ℂ) + (ν : ℂ)) * z) := by
    dsimp only [c]; push_cast; field_simp [hpos.ne']; ring_nf; rw [Complex.I_sq]; ring
  rw [hsqrt, hexp_arg, Complex.exp_add, ← Complex.ofReal_exp]; push_cast; ring

/-! ### 2. Unitary `π`-Scaled and General `α`-Scaled Bargmann Isomorphisms -/

private def cylinderBargmannUnitary (α ν : ℝ) [Fact (0 < α)] :
    QuasiPeriodicL2 ν ≃ₗᵢ[ℂ] CylinderFockSpace α ν :=
  (quasiPeriodicModeBasis ν).repr.trans (cylinderFockBasis α ν).repr.symm

private lemma cylinderBargmannUnitary_quasiPeriodicModeBasis {α ν : ℝ} [Fact (0 < α)] (k : ℤ) :
    cylinderBargmannUnitary α ν (quasiPeriodicModeBasis ν k) =
      cylinderFockBasis α ν k := by
  classical
  rw [cylinderBargmannUnitary, LinearIsometryEquiv.trans_apply, HilbertBasis.repr_self,
    HilbertBasis.repr_symm_single]

private lemma mode_scalar_eq_rpow_mul_inv_norm {α : ℝ} [hα : Fact (0 < α)] (ν : ℝ) (k : ℤ) :
    (2 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.pi / α) *
        Real.exp (-(Real.pi ^ 2 * ((k : ℝ) + ν) ^ 2 / α)) =
      (Real.pi / α) ^ (3 / 4 : ℝ) * ‖cylinderFockMode α ν k‖⁻¹ := by
  have hpos : 0 < α := hα.out
  have hnorm_pos : 0 < ‖cylinderFockMode α ν k‖ := norm_pos_iff.mpr (cylinderFockMode_ne_zero k)
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, mul_pow, inv_pow, norm_cylinderFockMode_sq,
    Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)),
    ← Real.rpow_mul zero_le_two, show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, ← Real.rpow_natCast ((Real.pi / α) ^ (3 / 4 : ℝ)),
    ← Real.rpow_mul (by positivity), show (3 / 4 : ℝ) * (2 : ℕ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow,
    ← Real.exp_nat_mul, Nat.cast_ofNat, mul_inv, ← Real.exp_neg, ← Real.sqrt_inv, inv_div]
  have hrad : Real.sqrt 2 * (Real.pi / α) =
      Real.pi / α * Real.sqrt (Real.pi / α) * Real.sqrt (2 * α / Real.pi) := by
    rw [mul_assoc (Real.pi / α), ← Real.sqrt_mul (by positivity),
      show (Real.pi / α) * (2 * α / Real.pi) = 2 by field_simp [hpos.ne', Real.pi_pos.ne'],
      mul_comm]
  have hexp : 2 * -(Real.pi ^ 2 * ((k : ℝ) + ν) ^ 2 / α) =
      -(2 * Real.pi ^ 2 * ((k : ℝ) + ν) ^ 2 / α) := by ring
  rw [hexp]; linear_combination hrad * Real.exp (-(2 * Real.pi ^ 2 * ((k : ℝ) + ν) ^ 2 / α))

private lemma cylinderBargmannIntegral_eq_rpow_mul_unitary {α ν : ℝ} [hα : Fact (0 < α)]
    (f : QuasiPeriodicL2 ν) (z : ℂ) :
    cylinderBargmannIntegral α (f : ℝ → ℂ) z =
      (((Real.pi / α) ^ (3 / 4 : ℝ) : ℝ) : ℂ) * cylinderBargmannUnitary α ν f z := by
  let L₁ : QuasiPeriodicL2 ν →L[ℂ] ℂ :=
    innerSL ℂ (periodizeQuasiLp ν (memWienerShiftSpace_conj_cylinderBargmannKernel hα.out z))
  let L₂ : QuasiPeriodicL2 ν →L[ℂ] ℂ :=
    (((Real.pi / α) ^ (3 / 4 : ℝ) : ℝ) : ℂ) •
      (RKHS.eval (CylinderFockSpace α ν) z).comp
        (cylinderBargmannUnitary α ν).toLinearIsometry.toContinuousLinearMap
  have hbasis : ∀ k : ℤ,
      L₁ (quasiPeriodicModeBasis ν k) = L₂ (quasiPeriodicModeBasis ν k) := fun k ↦ by
    dsimp only [L₁, L₂]
    rw [innerSL_apply_apply, ← cylinderBargmannIntegral_eq_inner_periodizeQuasiLp hα.out,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      cylinderBargmannUnitary_quasiPeriodicModeBasis, RKHS.eval_apply, smul_eq_mul,
      cylinderFockBasis_apply, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      ← mode_scalar_eq_rpow_mul_inv_norm ν k, ← cylinderBargmannIntegral_quasiPeriodicMode ν k z,
      cylinderBargmannIntegral_apply, cylinderBargmannIntegral_apply]
    refine integral_congr_ae ?_
    rw [quasiPeriodicModeBasis_apply]
    filter_upwards [coeFn_quasiPeriodicMode ν k] with t ht
    rw [ht]
  have hspan : ∀ g ∈ Submodule.span ℂ (Set.range (quasiPeriodicModeBasis ν)),
      L₁ g = L₂ g := fun g hg ↦
    Submodule.span_induction (fun _ ⟨k, hk⟩ ↦ hk ▸ hbasis k) (by simp)
      (fun u v _ _ hu hv ↦ by simp [hu, hv]) (fun c u _ hu ↦ by simp [hu]) hg
  have hL : L₁ = L₂ := ContinuousLinearMap.ext fun g ↦ by
    have hcl : g ∈ closure (Submodule.span ℂ (Set.range (quasiPeriodicModeBasis ν)) :
        Set (QuasiPeriodicL2 ν)) := by
      rw [← Submodule.topologicalClosure_coe, (quasiPeriodicModeBasis ν).dense_span]; trivial
    exact (isClosed_eq L₁.continuous L₂.continuous).closure_subset_iff.mpr
      (fun u hu ↦ hspan u hu) hcl
  simpa only [L₁, L₂, innerSL_apply_apply,
    ← cylinderBargmannIntegral_eq_inner_periodizeQuasiLp hα.out, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, RKHS.eval_apply, smul_eq_mul] using
    DFunLike.congr_fun hL f

/-- Unitary `π`-scaled cylindrical Bargmann isomorphism
`ℬ : QuasiPeriodicL2 ν ≃ₗᵢ[ℂ] CylinderFockSpace π ν` transporting `quasiPeriodicModeBasis ν`
onto `cylinderFockBasis π ν`. -/
def cylinderBargmannPi (ν : ℝ) :
    QuasiPeriodicL2 ν ≃ₗᵢ[ℂ] CylinderFockSpace Real.pi ν :=
  (quasiPeriodicModeBasis ν).repr.trans (cylinderFockBasis Real.pi ν).repr.symm

/-- Definitional equation for `cylinderBargmannPi`. -/
theorem cylinderBargmannPi_def (ν : ℝ) :
    cylinderBargmannPi ν =
      (quasiPeriodicModeBasis ν).repr.trans (cylinderFockBasis Real.pi ν).repr.symm := by rfl

/-- `cylinderBargmannPi ν` sends `quasiPeriodicModeBasis ν k` to `cylinderFockBasis π ν k`. -/
theorem cylinderBargmannPi_quasiPeriodicModeBasis (ν : ℝ) (k : ℤ) :
    cylinderBargmannPi ν (quasiPeriodicModeBasis ν k) = cylinderFockBasis Real.pi ν k :=
  cylinderBargmannUnitary_quasiPeriodicModeBasis k

@[simp]
theorem cylinderBargmannPi_quasiPeriodicMode (ν : ℝ) (k : ℤ) :
    cylinderBargmannPi ν (quasiPeriodicMode ν k) = cylinderFockBasis Real.pi ν k := by
  rw [← quasiPeriodicModeBasis_apply, cylinderBargmannPi_quasiPeriodicModeBasis]

/-- Pointwise integral formula `cylinderBargmannPi ν f z = cylinderBargmannIntegral π f z` for
all `f : QuasiPeriodicL2 ν` and `z : ℂ`. -/
theorem cylinderBargmannPi_apply_eq_integral (ν : ℝ) (f : QuasiPeriodicL2 ν) (z : ℂ) :
    cylinderBargmannPi ν f z = cylinderBargmannIntegral Real.pi (f : ℝ → ℂ) z := by
  have h := cylinderBargmannIntegral_eq_rpow_mul_unitary (α := Real.pi) f z
  rw [div_self Real.pi_ne_zero, Real.one_rpow, Complex.ofReal_one, one_mul] at h
  exact h.symm

/-- Theta-Gabor STFT representation of `cylinderBargmannPi`:
`(ℬ f)(Re z - i Im z) = exp (-π i Re z (-Im z) + (π / 2) ‖z‖²) * ⟪Σ_ν(π(z) g₀), f⟫_ℂ`. -/
theorem cylinderBargmannPi_apply_eq_inner_thetaGabor (ν : ℝ) (f : QuasiPeriodicL2 ν)
    (z : ℂ) :
    cylinderBargmannPi ν f ((z.re : ℂ) + ((-z.im : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-Real.pi * Complex.I * (z.re : ℂ) * ((-z.im : ℝ) : ℂ) +
        (Real.pi / 2 : ℂ) * (‖z‖ ^ 2 : ℂ)) *
        ⟪thetaGaborFamily ν Set.univ ⟨z, trivial⟩, f⟫_ℂ := by
  rw [cylinderBargmannPi_apply_eq_integral, cylinderBargmannIntegral_apply,
    ← inner_conj_symm, inner_thetaGaborFamily_eq_integral, ← integral_conj,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  have hgw_conj : starRingEnd ℂ (Gabor.gaussianWindow (t - z.re)) =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (-(Real.pi * (t - z.re) ^ 2 : ℝ)) := by
    rw [← Complex.star_def, Gabor.star_gaussianWindow, Gabor.gaussianWindow_apply]
  rw [map_mul, RCLike.conj_conj, Gabor.timeFreqShiftFun_apply, map_mul, hgw_conj,
    ← Complex.exp_conj, cylinderBargmannKernel_apply]
  have hnorm_sq : (‖z‖ ^ 2 : ℂ) = (z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply]; push_cast; ring
  calc (f : ℝ → ℂ) t * ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * (t : ℂ) * ((z.re : ℂ) + ((-z.im : ℝ) : ℂ) * Complex.I) -
          (Real.pi : ℂ) * (t : ℂ) ^ 2 -
          (Real.pi / 2 : ℂ) * ((z.re : ℂ) + ((-z.im : ℝ) : ℂ) * Complex.I) ^ 2))
      = (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (f : ℝ → ℂ) t *
          (Complex.exp (-Real.pi * Complex.I * (z.re : ℂ) * ((-z.im : ℝ) : ℂ) +
              (Real.pi / 2 : ℂ) * (‖z‖ ^ 2 : ℂ)) *
            Complex.exp (starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I * (z.im : ℂ) * (t : ℂ))) *
            Complex.exp (-(Real.pi * (t - z.re) ^ 2 : ℝ))) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          ring_nf
          congr 2
          rw [hnorm_sq]
          simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
          push_cast; ring_nf; rw [Complex.I_sq]; ring
    _ = _ := by ring

private lemma re_add_neg_im_mul_I (z : ℂ) :
    (z.re : ℂ) + ((-z.im : ℝ) : ℂ) * Complex.I = star z := by
  apply Complex.ext <;> simp

private lemma thetaGaborFamily_eq_univ (ν : ℝ) (Z : Set ℂ) (z : Z) :
    thetaGaborFamily ν Z z = thetaGaborFamily ν Set.univ ⟨z.1, trivial⟩ := by
  rw [thetaGaborFamily_def, thetaGaborFamily_def]

/-- Modulus identity between theta-Gabor inner products and the cylindrical Bargmann transform:
`‖⟪Σ_ν(π(z) g₀), f⟫_ℂ‖ = ‖cylinderBargmannPi ν f (star z)‖ * exp (-(π / 2) ‖star z‖²)`. -/
theorem norm_inner_thetaGaborFamily_eq (ν : ℝ) (Z : Set ℂ) (z : Z)
    (f : QuasiPeriodicL2 ν) :
    ‖⟪thetaGaborFamily ν Z z, f⟫_ℂ‖ =
      ‖cylinderBargmannPi ν f (star z.1)‖ * Real.exp (-(Real.pi / 2) * ‖star z.1‖ ^ 2) := by
  have h := congrArg norm (cylinderBargmannPi_apply_eq_inner_thetaGabor ν f z.1)
  rw [re_add_neg_im_mul_I, ← thetaGaborFamily_eq_univ ν Z z, norm_mul, Complex.norm_exp] at h
  have hre : (-Real.pi * Complex.I * (z.1.re : ℂ) * ((-z.1.im : ℝ) : ℂ) +
      (Real.pi / 2 : ℂ) * (‖z.1‖ ^ 2 : ℂ)).re = (Real.pi / 2) * ‖star z.1‖ ^ 2 := by
    rw [norm_star, ← Complex.ofReal_pow]
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_ofNat_re]
    ring
  rw [hre] at h
  rw [h, mul_right_comm, ← Real.exp_add,
    show Real.pi / 2 * ‖star z.1‖ ^ 2 + -(Real.pi / 2) * ‖star z.1‖ ^ 2 = 0 by ring,
    Real.exp_zero, one_mul]

/-- Scaled cylindrical Bargmann operator `ℬ^α : QuasiPeriodicL2 ν →L[ℂ] CylinderFockSpace α ν`
realizing `cylinderBargmannIntegral α` for arbitrary `α > 0`. -/
def cylinderBargmannAlpha (α ν : ℝ) [Fact (0 < α)] :
    QuasiPeriodicL2 ν →L[ℂ] CylinderFockSpace α ν :=
  (((Real.pi / α) ^ (3 / 4 : ℝ) : ℝ) : ℂ) •
    (cylinderBargmannUnitary α ν).toLinearIsometry.toContinuousLinearMap

/-- Definitional equation for `cylinderBargmannAlpha`. -/
theorem cylinderBargmannAlpha_def (α ν : ℝ) [Fact (0 < α)] :
    cylinderBargmannAlpha α ν =
      (((Real.pi / α) ^ (3 / 4 : ℝ) : ℝ) : ℂ) •
        ((quasiPeriodicModeBasis ν).repr.trans
          (cylinderFockBasis α ν).repr.symm).toLinearIsometry.toContinuousLinearMap := by rfl

/-- Pointwise integral formula `cylinderBargmannAlpha α ν f z = cylinderBargmannIntegral α f z`. -/
theorem cylinderBargmannAlpha_apply_eq_integral (α ν : ℝ) [Fact (0 < α)]
    (f : QuasiPeriodicL2 ν) (z : ℂ) :
    cylinderBargmannAlpha α ν f z = cylinderBargmannIntegral α (f : ℝ → ℂ) z := by
  rw [cylinderBargmannIntegral_eq_rpow_mul_unitary f z, cylinderBargmannAlpha,
    FunLike.coe_smul, Pi.smul_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- Action of `cylinderBargmannAlpha α ν` on `quasiPeriodicModeBasis ν k`. -/
theorem cylinderBargmannAlpha_quasiPeriodicModeBasis (α ν : ℝ) [Fact (0 < α)] (k : ℤ) :
    cylinderBargmannAlpha α ν (quasiPeriodicModeBasis ν k) =
      (((Real.pi / α) ^ (3 / 4 : ℝ) : ℝ) : ℂ) • cylinderFockBasis α ν k := by
  rw [cylinderBargmannAlpha, FunLike.coe_smul, Pi.smul_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    cylinderBargmannUnitary_quasiPeriodicModeBasis]

/-- Exact norm scaling `‖cylinderBargmannAlpha α ν f‖ = (π / α)^{3/4} * ‖f‖`. -/
theorem norm_cylinderBargmannAlpha_apply (α ν : ℝ) [hα : Fact (0 < α)]
    (f : QuasiPeriodicL2 ν) :
    ‖cylinderBargmannAlpha α ν f‖ = (Real.pi / α) ^ (3 / 4 : ℝ) * ‖f‖ := by
  have hpos : 0 < α := hα.out
  rw [cylinderBargmannAlpha, FunLike.coe_smul, Pi.smul_apply, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.norm_map]

/-! ### 3. Reproducing Kernel Uniform Weight Bounds and Interpolating/Riesz Equivalence -/

/-- Explicit uniform positive lower bound `√(√(2 α / π) * exp (-2 π² / α))` for the
Gaussian-weighted reproducing kernel norm `‖cylinderFockKernel α ν z‖ * exp (-(α / 2) * ‖z‖²)`. -/
def cylinderKernelLowerBound (α : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (2 * α / Real.pi) * Real.exp (-2 * Real.pi ^ 2 / α))

/-- Definitional equation for `Complex.cylinderKernelLowerBound`. -/
theorem cylinderKernelLowerBound_def (α : ℝ) :
    cylinderKernelLowerBound α =
      Real.sqrt (Real.sqrt (2 * α / Real.pi) * Real.exp (-2 * Real.pi ^ 2 / α)) := by rfl

/-- Strict positivity of `cylinderKernelLowerBound α` for `0 < α`. -/
theorem cylinderKernelLowerBound_pos {α : ℝ} (hα : 0 < α) :
    0 < cylinderKernelLowerBound α := by
  rw [cylinderKernelLowerBound_def]
  exact Real.sqrt_pos.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _))

/-- Weyl shift reduction
`‖cylinderFockKernel α ν z‖ * exp (-(α / 2) ‖z‖²) = ‖K_{ν + (α/π) Im z, 0}‖`. -/
theorem norm_cylinderFockKernel_mul_exp_eq {α ν : ℝ} [Fact (0 < α)] (z : ℂ) :
    ‖cylinderFockKernel α ν z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) =
      ‖cylinderFockKernel α (ν + (α / Real.pi) * z.im) 0‖ := by
  let μ : ℝ := ν - (α / Real.pi) * (-z).im
  have hμ : μ = ν + (α / Real.pi) * z.im := by simp [μ]
  have heval : ∀ G : CylinderFockSpace α μ,
      ⟪cylinderWeylShift α ν (-z) (cylinderFockKernel α ν z), G⟫_ℂ =
        ⟪(((Real.exp ((α / 2) * ‖z‖ ^ 2) : ℝ) : ℂ)) • cylinderFockKernel α μ 0, G⟫_ℂ := fun G ↦ by
    rw [inner_smul_left, Complex.conj_ofReal, inner_cylinderFockKernel_left,
      (cylinderWeylShift α ν (-z)).inner_map_eq_flip, inner_cylinderFockKernel_left,
      cylinderWeylShift_symm_apply, neg_neg, cylinderWeylRaw_apply, sub_self]
    congr 1; rw [Complex.ofReal_exp]; congr 1
    rw [mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow]; push_cast; ring
  have hker_eq : cylinderWeylShift α ν (-z) (cylinderFockKernel α ν z) =
      (((Real.exp ((α / 2) * ‖z‖ ^ 2) : ℝ) : ℂ)) • cylinderFockKernel α μ 0 :=
    ext_inner_right ℂ heval
  have hnorm : ‖cylinderFockKernel α ν z‖ =
      Real.exp ((α / 2) * ‖z‖ ^ 2) * ‖cylinderFockKernel α μ 0‖ := by
    rw [← (cylinderWeylShift α ν (-z)).norm_map, hker_eq, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hnorm, hμ, mul_right_comm, ← Real.exp_add,
    show α / 2 * ‖z‖ ^ 2 + -(α / 2) * ‖z‖ ^ 2 = 0 by ring, Real.exp_zero, one_mul]

/-- Uniform positive lower bound
`cylinderKernelLowerBound α ≤ ‖cylinderFockKernel α ν z‖ * exp (-(α / 2) ‖z‖²)`. -/
theorem cylinderKernelLowerBound_le_norm_cylinderFockKernel_mul_exp {α ν : ℝ}
    [hα : Fact (0 < α)] (z : ℂ) :
    cylinderKernelLowerBound α ≤
      ‖cylinderFockKernel α ν z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) := by
  have hpos : 0 < α := hα.out
  rw [norm_cylinderFockKernel_mul_exp_eq]
  set μ : ℝ := ν + (α / Real.pi) * z.im
  let k₀ : ℤ := -⌊μ⌋
  have hk₀_nonneg : 0 ≤ (k₀ : ℝ) + μ := by
    simp only [k₀, Int.cast_neg]; linarith [Int.floor_le μ]
  have hk₀_lt : (k₀ : ℝ) + μ < 1 := by
    simp only [k₀, Int.cast_neg]; linarith [Int.lt_floor_add_one μ]
  have hk₀_sq : ((k₀ : ℝ) + μ) ^ 2 ≤ 1 := by nlinarith
  have hcoord_le : ‖((cylinderFockBasis α μ).repr (cylinderFockKernel α μ 0) : ℤ → ℂ) k₀‖ ≤
      ‖cylinderFockKernel α μ 0‖ :=
    (lp.norm_apply_le_norm two_ne_zero
      ((cylinderFockBasis α μ).repr (cylinderFockKernel α μ 0)) k₀).trans_eq
      ((cylinderFockBasis α μ).repr.norm_map _)
  have hcoord_val : ((cylinderFockBasis α μ).repr (cylinderFockKernel α μ 0) : ℤ → ℂ) k₀ =
      (‖cylinderFockMode α μ k₀‖ : ℂ)⁻¹ := by
    rw [HilbertBasis.repr_apply_apply, ← inner_conj_symm, inner_cylinderFockKernel_left,
      cylinderFockBasis_apply, cylinderFockMode_apply]; simp
  have hsq : Real.sqrt (2 * α / Real.pi) * Real.exp (-2 * Real.pi ^ 2 / α) ≤
      ‖cylinderFockKernel α μ 0‖ ^ 2 := by
    calc Real.sqrt (2 * α / Real.pi) * Real.exp (-2 * Real.pi ^ 2 / α)
        ≤ Real.sqrt (2 * α / Real.pi) * Real.exp (-(2 * Real.pi ^ 2 * ((k₀ : ℝ) + μ) ^ 2 / α)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <| by
            rw [← neg_div]; exact div_le_div_of_nonneg_right
              (by nlinarith [Real.pi_pos]) hpos.le) (Real.sqrt_nonneg _)
      _ = ‖((cylinderFockBasis α μ).repr (cylinderFockKernel α μ 0) : ℤ → ℂ) k₀‖ ^ 2 := by
          rw [hcoord_val, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            inv_pow, norm_cylinderFockMode_sq, mul_inv, ← Real.exp_neg, ← Real.sqrt_inv, inv_div]
      _ ≤ ‖cylinderFockKernel α μ 0‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcoord_le 2
  rw [cylinderKernelLowerBound_def]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))

/-- Uniform Gaussian upper bound
`‖cylinderFockKernel α ν z‖ * exp (-(α / 2) ‖z‖²) ≤ cylinderFockPointwiseConst α`. -/
theorem norm_cylinderFockKernel_mul_exp_le {α ν : ℝ} [Fact (0 < α)] (z : ℂ) :
    ‖cylinderFockKernel α ν z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) ≤
      cylinderFockPointwiseConst α := by
  calc ‖cylinderFockKernel α ν z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)
      ≤ (cylinderFockPointwiseConst α * Real.exp (α / 2 * ‖z‖ ^ 2)) *
          Real.exp (-(α / 2) * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (norm_cylinderFockKernel_le z) (Real.exp_pos _).le
    _ = cylinderFockPointwiseConst α := by
        rw [mul_assoc, ← Real.exp_add,
          show α / 2 * ‖z‖ ^ 2 + -(α / 2) * ‖z‖ ^ 2 = 0 by ring, Real.exp_zero, mul_one]

private lemma periodic_sep_of_isInterpolatingSet_cylinderFock {α ν : ℝ} [hα : Fact (0 < α)]
    {Λ : Set ℂ} {M : ℝ} (hi : RKHS.IsInterpolatingSet (CylinderFockSpace α ν) Λ M) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
      ∀ ⦃x : ℂ⦄, x ∈ Λ → ∀ ⦃y : ℂ⦄, y ∈ Λ → x ≠ y → ∀ m : ℤ, r₀ ≤ ‖x - (y + (m : ℂ))‖ := by
  classical
  have hM : 0 < M := (RKHS.isInterpolatingSet_iff.mp hi).1
  let K : ℝ := cylinderFockPointwiseConst α * M * Real.exp (α / 2) + 1
  have hK : 0 < K := by have := cylinderFockPointwiseConst_pos α; positivity
  let r₀ : ℝ := min (1 / 4) (cylinderKernelLowerBound α / (2 * K))
  have hr₀_pos : 0 < r₀ :=
    lt_min (by norm_num) (div_pos (cylinderKernelLowerBound_pos hα.out) (by positivity))
  refine ⟨r₀, hr₀_pos, min_le_left _ _, fun x hx y hy hxy m ↦ ?_⟩
  let η₀ : ℂ := (y + (m : ℂ)) - x
  rw [show x - (y + (m : ℂ)) = -η₀ by dsimp only [η₀]; ring, norm_neg]
  by_cases hη_lt : ‖η₀‖ < 1
  · let c : lp (fun _ : Λ ↦ ℂ) 2 := lp.single 2 ⟨x, hx⟩ 1
    have hc_norm : ‖c‖ = 1 := by simp [c, lp.norm_single]
    obtain ⟨F, hFeq, hFnorm⟩ := (RKHS.isInterpolatingSet_iff.mp hi).2.2 c
    have hF_le : ‖F‖ ≤ M := by simpa [hc_norm] using hFnorm
    have hFx : ‖F x‖ = ‖cylinderFockKernel α ν x‖ := by
      have hx1 := hFeq ⟨x, hx⟩
      have hc1 : (c : Λ → ℂ) ⟨x, hx⟩ = 1 := by simp [c]
      rw [hc1, show ((⟨x, hx⟩ : Λ) : ℂ) = x from rfl, ← cylinderFockKernel_def] at hx1
      have hnx := congrArg norm hx1
      rwa [norm_div, norm_one, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
        div_eq_one_iff_eq (norm_cylinderFockKernel_pos x).ne'] at hnx
    have hFy : F y = 0 := by
      have hyx : (⟨y, hy⟩ : Λ) ≠ ⟨x, hx⟩ := fun h ↦ hxy (congrArg Subtype.val h).symm
      have hy0 := hFeq ⟨y, hy⟩
      have hcy : (c : Λ → ℂ) ⟨y, hy⟩ = 0 := by simp [c, lp.single_apply, Pi.single_eq_of_ne hyx]
      rw [hcy, show ((⟨y, hy⟩ : Λ) : ℂ) = y from rfl, ← cylinderFockKernel_def] at hy0
      exact (div_eq_zero_iff.mp hy0).resolve_right
        (Complex.ofReal_ne_zero.mpr (norm_cylinderFockKernel_pos y).ne')
    have hFym : F (y + (m : ℂ)) = 0 := by rw [F.isCylinderQuasiPeriodic y m, hFy, mul_zero]
    let h : ℂ → ℂ := cylinderWeylRaw α (-x) F
    have hh_diff : Differentiable ℂ h := by
      have := F.differentiable
      change Differentiable ℂ fun η ↦ cylinderWeylRaw α (-x) F η
      simp_rw [cylinderWeylRaw_apply]; fun_prop
    have hh0_low : cylinderKernelLowerBound α ≤ ‖h 0‖ := by
      have h0 := norm_cylinderWeylRaw_mul_exp α (-x) F 0
      simp only [norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one,
        zero_sub, neg_neg] at h0
      change cylinderKernelLowerBound α ≤ ‖cylinderWeylRaw α (-x) F 0‖
      rw [h0, hFx]; exact cylinderKernelLowerBound_le_norm_cylinderFockKernel_mul_exp x
    have hh_η₀ : h η₀ = 0 := by
      change cylinderWeylRaw α (-x) F η₀ = 0
      rw [cylinderWeylRaw_apply, show η₀ - -x = y + (m : ℂ) by dsimp only [η₀]; ring, hFym,
        mul_zero]
    have hbd : ∀ η ∈ ball (0 : ℂ) 1, ‖h η‖ ≤ K := fun η hη ↦ by
      have hη1 : ‖η‖ < 1 := by simpa [mem_ball_zero_iff] using hη
      have hη_sq : ‖η‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg η]
      have hw := norm_cylinderWeylRaw_mul_exp α (-x) F η
      have h1 : ‖h η‖ =
          (‖F (η - -x)‖ * Real.exp (-(α / 2) * ‖η - -x‖ ^ 2)) * Real.exp ((α / 2) * ‖η‖ ^ 2) := by
        change ‖cylinderWeylRaw α (-x) F η‖ = _
        rw [← hw, mul_assoc, ← Real.exp_add,
          show -(α / 2) * ‖η‖ ^ 2 + α / 2 * ‖η‖ ^ 2 = 0 by ring, Real.exp_zero, mul_one]
      have h2 : ‖F (η - -x)‖ * Real.exp (-(α / 2) * ‖η - -x‖ ^ 2) ≤
          cylinderFockPointwiseConst α * M := by
        calc ‖F (η - -x)‖ * Real.exp (-(α / 2) * ‖η - -x‖ ^ 2)
            ≤ (cylinderFockPointwiseConst α * Real.exp (α / 2 * ‖η - -x‖ ^ 2) * ‖F‖) *
                Real.exp (-(α / 2) * ‖η - -x‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (F.norm_apply_le _) (Real.exp_pos _).le
          _ = cylinderFockPointwiseConst α * ‖F‖ := by
              rw [mul_right_comm _ ‖F‖, mul_assoc (cylinderFockPointwiseConst α), ← Real.exp_add,
                show α / 2 * ‖η - -x‖ ^ 2 + -(α / 2) * ‖η - -x‖ ^ 2 = 0 by ring,
                Real.exp_zero, mul_one]
          _ ≤ cylinderFockPointwiseConst α * M :=
              mul_le_mul_of_nonneg_left hF_le (cylinderFockPointwiseConst_pos α).le
      have hexp_le : Real.exp ((α / 2) * ‖η‖ ^ 2) ≤ Real.exp (α / 2) :=
        Real.exp_le_exp.mpr (by nlinarith [hα.out])
      have hprod : ‖h η‖ ≤ cylinderFockPointwiseConst α * M * Real.exp (α / 2) := by
        rw [h1]; exact mul_le_mul h2 hexp_le (Real.exp_pos _).le
          (by have := cylinderFockPointwiseConst_pos α; positivity)
      dsimp only [K]; linarith
    have hmaps : MapsTo h (ball (0 : ℂ) 1) (closedBall (h 0) (2 * K)) := fun η hη ↦ by
      rw [mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans
        ((add_le_add (hbd η hη) (hbd 0 (mem_ball_self zero_lt_one))).trans_eq (two_mul K).symm)
    have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hh_diff.differentiableOn hmaps
      (by simpa [mem_ball_zero_iff] using hη_lt : η₀ ∈ ball (0 : ℂ) 1)
    rw [hh_η₀, dist_zero_left, div_one, dist_zero_right] at hsch
    exact (min_le_right _ _).trans ((div_le_iff₀' (by positivity)).mpr (hh0_low.trans hsch))
  · exact (min_le_left _ _).trans (by linarith)

private lemma exists_isBesselFamily_of_isInterpolatingSet_cylinderFock {α ν : ℝ}
    [hα : Fact (0 < α)] {Λ : Set ℂ} {M : ℝ}
    (hi : RKHS.IsInterpolatingSet (CylinderFockSpace α ν) Λ M) :
    ∃ B : ℝ, InnerProductSpace.IsBesselFamily ℂ
      (fun x : Λ ↦ cylinderFockNormKernel α ν x.1) B := by
  have hpos : 0 < α := hα.out
  obtain ⟨r₀, hr₀_pos, hr₀_le, hsep⟩ := periodic_sep_of_isInterpolatingSet_cylinderFock hi
  let δ : ℝ := r₀ / 2
  have hδ : 0 < δ := half_pos hr₀_pos
  have hδ1 : δ < 1 := by dsimp only [δ]; linarith
  let p : Λ → ℂ := fun x ↦ x.1 - (⌊x.1.re⌋ : ℂ)
  have hp_strip : ∀ x : Λ, p x ∈ cylinderStrip := fun x ↦ by
    rw [mem_cylinderStrip_iff]; simp only [p, Complex.sub_re, Complex.intCast_re]
    exact ⟨by linarith [Int.floor_le x.1.re], by linarith [Int.lt_floor_add_one x.1.re]⟩
  have hp_disj : Pairwise (Function.onFun Disjoint fun x : Λ ↦ ball (p x) δ) := by
    intro x y hxy; rw [Function.onFun, Set.disjoint_left]; intro ζ hζx hζy
    have hpxy : r₀ ≤ dist (p x) (p y) := by
      rw [dist_eq_norm, show p x - p y = x.1 - (y.1 + ((⌊x.1.re⌋ - ⌊y.1.re⌋ : ℤ) : ℂ)) by
        dsimp only [p]; push_cast; ring]
      exact hsep x.2 y.2 (fun h ↦ hxy (Subtype.ext h)) (⌊x.1.re⌋ - ⌊y.1.re⌋)
    have hlt : dist (p x) (p y) < δ + δ :=
      (dist_triangle_left _ _ ζ).trans_lt (add_lt_add hζx hζy)
    dsimp only [δ] at hlt; linarith
  let S : ℤ → Set ℂ := fun k ↦ (fun w : ℂ ↦ w + (k : ℂ)) '' cylinderStrip
  have hball_sub : ∀ x : Λ, ball (p x) δ ⊆ S (-1) ∪ S 0 ∪ S 1 := fun x ζ hζ ↦ by
    have hre_diff := (Complex.abs_re_le_norm (ζ - p x)).trans_lt
      (by simpa [mem_ball, dist_eq_norm] using hζ)
    rw [Complex.sub_re, abs_lt] at hre_diff
    have hx0 := (mem_cylinderStrip_iff.mp (hp_strip x))
    have hfl_lo : (-1 : ℤ) ≤ ⌊ζ.re⌋ := Int.le_floor.mpr (by push_cast; linarith)
    have hfl_hi : ⌊ζ.re⌋ ≤ 1 := Int.le_of_lt_add_one (by
      exact_mod_cast (by push_cast; linarith [Int.floor_le ζ.re] :
        (⌊ζ.re⌋ : ℝ) < ((1 + 1 : ℤ) : ℝ)))
    have hmem : ζ ∈ S ⌊ζ.re⌋ := ⟨ζ - (⌊ζ.re⌋ : ℂ), by
      rw [mem_cylinderStrip_iff]; simp only [Complex.sub_re, Complex.intCast_re]
      exact ⟨by linarith [Int.floor_le ζ.re], by linarith [Int.lt_floor_add_one ζ.re]⟩, by ring⟩
    rcases (show ⌊ζ.re⌋ = -1 ∨ ⌊ζ.re⌋ = 0 ∨ ⌊ζ.re⌋ = 1 by omega) with hm1 | h0 | h1
    · exact Or.inl (Or.inl (hm1 ▸ hmem))
    · exact Or.inl (Or.inr (h0 ▸ hmem))
    · exact Or.inr (h1 ▸ hmem)
  let c_lo := cylinderKernelLowerBound α
  have hc_lo_pos : 0 < c_lo := cylinderKernelLowerBound_pos hpos
  let B : ℝ := c_lo⁻¹ ^ 2 * (Real.exp (α * δ ^ 2) / (Real.pi * δ ^ 2)) * 3
  refine ⟨B, InnerProductSpace.isBesselFamily_iff.mpr ⟨by positivity, fun F ↦ ?_⟩⟩
  let H : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (Real.exp (-α * ‖w‖ ^ 2) * ‖F w‖ ^ 2)
  have hH_meas : Measurable H := by have := F.continuous; unfold H; fun_prop
  have hH_per : ∀ w : ℂ, H (w + 1) = H w := fun w ↦ by
    have hsq := congrArg (fun u : ℝ ↦ ENNReal.ofReal (u ^ 2))
      (norm_mul_exp_add_int_of_isCylinderQuasiPeriodic F.isCylinderQuasiPeriodic w 1)
    have hform : ∀ z : ℂ, ENNReal.ofReal ((‖F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) ^ 2) = H z :=
      fun z ↦ by
        dsimp only [H]; congr 1; rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
          show 2 * (-(α / 2) * ‖z‖ ^ 2) = -α * ‖z‖ ^ 2 by ring, mul_comm]
    simpa only [Int.cast_one, hform] using hsq
  have hstrip_int : ∫⁻ w in cylinderStrip, H w = ENNReal.ofReal (‖F‖ ^ 2) := by
    have hint_s : IntegrableOn (fun w : ℂ ↦ Real.exp (-α * ‖w‖ ^ 2) * ‖F w‖ ^ 2)
        cylinderStrip volume := by
      simpa only [smul_eq_mul] using (integrable_cylinderGaussianMeasure_iff α).mp
        F.integrable_norm_sq
    have hval_s : (∫ w in cylinderStrip, Real.exp (-α * ‖w‖ ^ 2) * ‖F w‖ ^ 2) = ‖F‖ ^ 2 := by
      simpa only [smul_eq_mul] using
        (F.norm_sq_eq_integral.trans (integral_cylinderGaussianMeasure α _)).symm
    rw [← hval_s, ofReal_integral_eq_lintegral_ofReal hint_s
      (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
  have hunion_le : ∀ A₁ A₂ : Set ℂ,
      ∫⁻ w in A₁ ∪ A₂, H w ≤ (∫⁻ w in A₁, H w) + ∫⁻ w in A₂, H w := fun A₁ A₂ ↦ by
    rw [← lintegral_add_measure]
    exact lintegral_mono' (Measure.restrict_union_le _ _) fun _ ↦ le_rfl
  have hS3 : ∫⁻ w in S (-1) ∪ S 0 ∪ S 1, H w ≤ ENNReal.ofReal (3 * ‖F‖ ^ 2) :=
    ((hunion_le _ _).trans (add_le_add (hunion_le _ _) le_rfl)).trans_eq <| by
      simp_rw [S, lintegral_cylinderStrip_shift hH_per, hstrip_int]
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
  have hpt_ball : ∀ x : Λ,
      ENNReal.ofReal (‖⟪cylinderFockNormKernel α ν x.1, F⟫_ℂ‖ ^ 2) ≤
        ENNReal.ofReal (c_lo⁻¹ ^ 2 * (Real.exp (α * δ ^ 2) / (Real.pi * δ ^ 2))) *
          ∫⁻ ζ in ball (p x) δ, H ζ := fun x ↦ by
    have hshift_x : ‖F x.1‖ * Real.exp (-(α / 2) * ‖x.1‖ ^ 2) =
        ‖F (p x)‖ * Real.exp (-(α / 2) * ‖p x‖ ^ 2) := by
      simpa [p] using
        norm_mul_exp_add_int_of_isCylinderQuasiPeriodic F.isCylinderQuasiPeriodic (p x) ⌊x.1.re⌋
    have hk_low := cylinderKernelLowerBound_le_norm_cylinderFockKernel_mul_exp (α := α) (ν := ν) x.1
    have hquot : ‖⟪cylinderFockNormKernel α ν x.1, F⟫_ℂ‖ ^ 2 ≤
        c_lo⁻¹ ^ 2 * (‖F (p x)‖ ^ 2 * Real.exp (-α * ‖p x‖ ^ 2)) := by
      rw [inner_cylinderFockNormKernel_left, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _),
        show ‖F x.1‖ / ‖cylinderFockKernel α ν x.1‖ =
          (‖F x.1‖ * Real.exp (-(α / 2) * ‖x.1‖ ^ 2)) /
            (‖cylinderFockKernel α ν x.1‖ * Real.exp (-(α / 2) * ‖x.1‖ ^ 2)) by
          rw [mul_div_mul_right _ _ (Real.exp_pos _).ne'],
        hshift_x, div_pow, div_eq_mul_inv, ← inv_pow, mul_comm _ (_⁻¹ ^ 2)]
      refine (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (inv_anti₀ hc_lo_pos hk_low) 2) (sq_nonneg _)).trans_eq ?_
      rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
        show 2 * (-(α / 2) * ‖p x‖ ^ 2) = -α * ‖p x‖ ^ 2 by ring]
    have hsmv := norm_sq_mul_exp_le_setIntegral_ball hpos F.differentiable (p x) hδ
    have hint_bv : IntegrableOn (fun ζ : ℂ ↦ Real.exp (-α * ‖ζ‖ ^ 2) * ‖F ζ‖ ^ 2)
        (ball (p x) δ) volume := by
      have hc : Continuous (fun ζ : ℂ ↦ Real.exp (-α * ‖ζ‖ ^ 2) * ‖F ζ‖ ^ 2) := by
        have := F.continuous; fun_prop
      exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall (p x) δ)).mono_set
        ball_subset_closedBall
    have hgauss_real : (∫ ζ in ball (p x) δ, ‖F ζ‖ ^ 2 ∂gaussianPlanarMeasure α) =
        (α / Real.pi) * ∫ ζ in ball (p x) δ, Real.exp (-α * ‖ζ‖ ^ 2) * ‖F ζ‖ ^ 2 := by
      rw [← integral_indicator measurableSet_ball, integral_gaussianPlanarMeasure hpos.le,
        ← integral_indicator measurableSet_ball, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
      by_cases hζ : ζ ∈ ball (p x) δ <;> simp [hζ, smul_eq_mul, mul_assoc]
    have hgauss_eq : ENNReal.ofReal (∫ ζ in ball (p x) δ, ‖F ζ‖ ^ 2 ∂gaussianPlanarMeasure α) =
        ENNReal.ofReal (α / Real.pi) * ∫⁻ ζ in ball (p x) δ, H ζ := by
      rw [hgauss_real, ENNReal.ofReal_mul (by positivity),
        ofReal_integral_eq_lintegral_ofReal hint_bv
          (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    calc ENNReal.ofReal (‖⟪cylinderFockNormKernel α ν x.1, F⟫_ℂ‖ ^ 2)
        ≤ ENNReal.ofReal (c_lo⁻¹ ^ 2 * ((Real.exp (α * δ ^ 2) / (α * δ ^ 2)) *
            ∫ ζ in ball (p x) δ, ‖F ζ‖ ^ 2 ∂gaussianPlanarMeasure α)) :=
          ENNReal.ofReal_le_ofReal (hquot.trans (mul_le_mul_of_nonneg_left hsmv (sq_nonneg _)))
      _ = ENNReal.ofReal (c_lo⁻¹ ^ 2 * (Real.exp (α * δ ^ 2) / (α * δ ^ 2))) *
            (ENNReal.ofReal (α / Real.pi) * ∫⁻ ζ in ball (p x) δ, H ζ) := by
          rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), hgauss_eq]
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; field_simp [hpos.ne', hδ.ne', Real.pi_pos.ne']
  have hfin : ∀ s : Finset Λ,
      ∑ x ∈ s, ‖⟪cylinderFockNormKernel α ν x.1, F⟫_ℂ‖ ^ 2 ≤ B * ‖F‖ ^ 2 := fun s ↦ by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    calc ∑ x ∈ s, ENNReal.ofReal (‖⟪cylinderFockNormKernel α ν x.1, F⟫_ℂ‖ ^ 2)
        ≤ ∑ x ∈ s, ENNReal.ofReal (c_lo⁻¹ ^ 2 * (Real.exp (α * δ ^ 2) / (Real.pi * δ ^ 2))) *
            ∫⁻ ζ in ball (p x) δ, H ζ := Finset.sum_le_sum fun x _ ↦ hpt_ball x
      _ = ENNReal.ofReal (c_lo⁻¹ ^ 2 * (Real.exp (α * δ ^ 2) / (Real.pi * δ ^ 2))) *
            ∫⁻ ζ in ⋃ x ∈ s, ball (p x) δ, H ζ := by
          rw [← Finset.mul_sum,
            lintegral_biUnion_finset (hp_disj.set_pairwise _) fun _ _ ↦ measurableSet_ball]
      _ ≤ ENNReal.ofReal (c_lo⁻¹ ^ 2 * (Real.exp (α * δ ^ 2) / (Real.pi * δ ^ 2))) *
            ENNReal.ofReal (3 * ‖F‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            ((lintegral_mono_set (iUnion₂_subset fun x _ ↦ hball_sub x)).trans hS3) bot_le
      _ = ENNReal.ofReal (B * ‖F‖ ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; dsimp only [B]; congr 1; ring
  have hs := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

/-- Unconditional equivalence between interpolating sets `Λ` for `CylinderFockSpace α ν` and Riesz
sequences of normalized reproducing kernels `(cylinderFockNormKernel α ν x)_{x ∈ Λ}`. -/
theorem exists_isInterpolatingSet_cylinderFock_iff_exists_isRieszSequence {α ν : ℝ} [Fact (0 < α)]
    (Λ : Set ℂ) :
    (∃ M : ℝ, RKHS.IsInterpolatingSet (CylinderFockSpace α ν) Λ M) ↔
      ∃ A B : ℝ, InnerProductSpace.IsRieszSequence ℂ
        (fun x : Λ ↦ cylinderFockNormKernel α ν x.1) A B := by
  have hfun : (fun x : Λ ↦ RKHS.normKerFun (CylinderFockSpace α ν) x.1) =
      fun x : Λ ↦ cylinderFockNormKernel α ν x.1 :=
    funext fun x ↦ (cylinderFockNormKernel_def α ν x.1).symm
  have hker : ∀ z ∈ Λ, RKHS.scalarKer (CylinderFockSpace α ν) z ≠ 0 := fun z _ ↦ by
    rw [← cylinderFockKernel_def]; exact cylinderFockKernel_ne_zero z
  refine ⟨fun ⟨M, hi⟩ ↦ ?_, fun ⟨A, B, hr⟩ ↦ ?_⟩
  · have hM : 0 < M := (RKHS.isInterpolatingSet_iff.mp hi).1
    obtain ⟨B₀, hB₀⟩ := exists_isBesselFamily_of_isInterpolatingSet_cylinderFock hi
    let B := max B₀ (M⁻¹ ^ 2)
    have hB : InnerProductSpace.IsBesselFamily ℂ
        (fun x : Λ ↦ RKHS.normKerFun (CylinderFockSpace α ν) x.1) B := by
      rw [hfun]; exact hB₀.mono (le_max_left _ _)
    have hr := (RKHS.isInterpolatingSet_iff_isRieszSequence hker hB hM (le_max_right _ _)).mp hi
    rw [hfun] at hr; exact ⟨M⁻¹ ^ 2, B, hr⟩
  · have hA : 0 < A := (InnerProductSpace.isRieszSequence_iff.mp hr).1
    have hAB : A ≤ B := (InnerProductSpace.isRieszSequence_iff.mp hr).2.1
    have hB : InnerProductSpace.IsBesselFamily ℂ
        (fun x : Λ ↦ RKHS.normKerFun (CylinderFockSpace α ν) x.1) B := by
      rw [hfun]; exact hr.isBesselFamily
    let M := (Real.sqrt A)⁻¹
    have hM : 0 < M := inv_pos.mpr (Real.sqrt_pos.mpr hA)
    have hM_inv : M⁻¹ ^ 2 = A := by dsimp only [M]; rw [inv_inv, Real.sq_sqrt hA.le]
    have hr' : InnerProductSpace.IsRieszSequence ℂ
        (fun x : Λ ↦ RKHS.normKerFun (CylinderFockSpace α ν) x.1) (M⁻¹ ^ 2) B := by
      rwa [hfun, hM_inv]
    exact ⟨M,
      (RKHS.isInterpolatingSet_iff_isRieszSequence hker hB hM (hM_inv.trans_le hAB)).mpr hr'⟩

private def thetaGaborWeight (ν : ℝ) (z : ℂ) : ℂ :=
  star ((Complex.exp (-Real.pi * Complex.I * (z.re : ℂ) * ((-z.im : ℝ) : ℂ) +
      (Real.pi / 2 : ℂ) * (‖z‖ ^ 2 : ℂ)))⁻¹) *
    (‖cylinderFockKernel Real.pi ν (star z)‖ : ℂ)

private lemma cylinderBargmannPi_thetaGaborFamily (ν : ℝ) (Z : Set ℂ) (z : Z) :
    cylinderBargmannPi ν (thetaGaborFamily ν Z z) =
      thetaGaborWeight ν z.1 • cylinderFockNormKernel Real.pi ν (star z.1) := by
  refine ext_inner_right ℂ fun F ↦ ?_
  let f : QuasiPeriodicL2 ν := (cylinderBargmannPi ν).symm F
  have hF : cylinderBargmannPi ν f = F := (cylinderBargmannPi ν).apply_symm_apply F
  have htg := cylinderBargmannPi_apply_eq_inner_thetaGabor ν f z.1
  rw [re_add_neg_im_mul_I, hF, ← thetaGaborFamily_eq_univ ν Z z] at htg
  have hexp_ne : Complex.exp (-Real.pi * Complex.I * (z.1.re : ℂ) * ((-z.1.im : ℝ) : ℂ) +
      (Real.pi / 2 : ℂ) * (‖z.1‖ ^ 2 : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hinner_f : ⟪thetaGaborFamily ν Z z, f⟫_ℂ =
      (Complex.exp (-Real.pi * Complex.I * (z.1.re : ℂ) * ((-z.1.im : ℝ) : ℂ) +
        (Real.pi / 2 : ℂ) * (‖z.1‖ ^ 2 : ℂ)))⁻¹ * F (star z.1) :=
    (eq_inv_mul_iff_mul_eq₀ hexp_ne).mpr htg.symm
  have hstar_real : star (‖cylinderFockKernel Real.pi ν (star z.1)‖ : ℂ) =
      (‖cylinderFockKernel Real.pi ν (star z.1)‖ : ℂ) := RCLike.conj_ofReal _
  rw [(cylinderBargmannPi ν).inner_map_eq_flip, hinner_f, inner_smul_left,
    inner_cylinderFockNormKernel_left, thetaGaborWeight, ← Complex.star_def, star_mul',
    star_star, hstar_real]
  have hk_ne : (‖cylinderFockKernel Real.pi ν (star z.1)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_cylinderFockKernel_pos (star z.1)).ne'
  rw [mul_assoc _ (‖cylinderFockKernel Real.pi ν (star z.1)‖ : ℂ), mul_div_cancel₀ _ hk_ne]

private lemma norm_thetaGaborWeight (ν : ℝ) (z : ℂ) :
    ‖thetaGaborWeight ν z‖ =
      ‖cylinderFockKernel Real.pi ν (star z)‖ * Real.exp (-(Real.pi / 2) * ‖star z‖ ^ 2) := by
  rw [thetaGaborWeight, norm_mul, norm_star, norm_inv, Complex.norm_exp, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), ← Real.exp_neg, mul_comm]
  congr 2
  rw [norm_star, ← Complex.ofReal_pow]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_ofNat_re]
  ring

/-! ### 4. Theta-Gabor Frame and Riesz Sequence Duality -/

private lemma isHilbertFrame_smul_of_pinched {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {v : ι → H} {d : ι → ℂ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hpinch : ∀ i : ι, c₁ ≤ ‖d i‖ ∧ ‖d i‖ ≤ c₂)
    {A B : ℝ} (hf : InnerProductSpace.IsHilbertFrame ℂ v A B) :
    InnerProductSpace.IsHilbertFrame ℂ (fun i ↦ d i • v i) (c₁ ^ 2 * A) (c₂ ^ 2 * B) := by
  obtain ⟨hA, hAB, hfx⟩ := InnerProductSpace.isHilbertFrame_iff.mp hf
  refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨by positivity,
    mul_le_mul (pow_le_pow_left₀ hc₁.le hc₁₂ 2) hAB hA.le (sq_nonneg _), fun x ↦ ?_⟩
  obtain ⟨hsum, hlo, hhi⟩ := hfx x
  have hle_up : ∀ i : ι, ‖⟪d i • v i, x⟫_ℂ‖ ^ 2 ≤ c₂ ^ 2 * ‖⟪v i, x⟫_ℂ‖ ^ 2 := fun i ↦ by
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hpinch i).2 2) (sq_nonneg _)
  have hle_dn : ∀ i : ι, c₁ ^ 2 * ‖⟪v i, x⟫_ℂ‖ ^ 2 ≤ ‖⟪d i • v i, x⟫_ℂ‖ ^ 2 := fun i ↦ by
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc₁.le (hpinch i).1 2) (sq_nonneg _)
  have hsum' : Summable (fun i ↦ ‖⟪d i • v i, x⟫_ℂ‖ ^ 2) :=
    (hsum.mul_left (c₂ ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle_up
  refine ⟨hsum', ?_, ?_⟩
  · calc (c₁ ^ 2 * A) * ‖x‖ ^ 2 = c₁ ^ 2 * (A * ‖x‖ ^ 2) := by ring
      _ ≤ c₁ ^ 2 * ∑' i, ‖⟪v i, x⟫_ℂ‖ ^ 2 := mul_le_mul_of_nonneg_left hlo (sq_nonneg _)
      _ = ∑' i, c₁ ^ 2 * ‖⟪v i, x⟫_ℂ‖ ^ 2 := tsum_mul_left.symm
      _ ≤ ∑' i, ‖⟪d i • v i, x⟫_ℂ‖ ^ 2 := (hsum.mul_left _).tsum_le_tsum hle_dn hsum'
  · calc (∑' i, ‖⟪d i • v i, x⟫_ℂ‖ ^ 2)
        ≤ ∑' i, c₂ ^ 2 * ‖⟪v i, x⟫_ℂ‖ ^ 2 := hsum'.tsum_le_tsum hle_up (hsum.mul_left _)
      _ = c₂ ^ 2 * ∑' i, ‖⟪v i, x⟫_ℂ‖ ^ 2 := tsum_mul_left
      _ ≤ (c₂ ^ 2 * B) * ‖x‖ ^ 2 := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hhi (by positivity)

private lemma isRieszSequence_smul_of_pinched {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {v : ι → H} {d : ι → ℂ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hpinch : ∀ i : ι, c₁ ≤ ‖d i‖ ∧ ‖d i‖ ≤ c₂)
    {A B : ℝ} (hr : InnerProductSpace.IsRieszSequence ℂ v A B) :
    InnerProductSpace.IsRieszSequence ℂ (fun i ↦ d i • v i) (c₁ ^ 2 * A) (c₂ ^ 2 * B) := by
  obtain ⟨hA, hAB, hrs⟩ := InnerProductSpace.isRieszSequence_iff_finset.mp hr
  refine InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨by positivity,
    mul_le_mul (pow_le_pow_left₀ hc₁.le hc₁₂ 2) hAB hA.le (sq_nonneg _), fun s c ↦ ?_⟩
  let c' : ι → ℂ := fun i ↦ c i * d i
  have hsum_vec : ∑ i ∈ s, c i • (d i • v i) = ∑ i ∈ s, c' i • v i :=
    Finset.sum_congr rfl fun i _ ↦ smul_smul (c i) (d i) (v i)
  have hsum_lo : c₁ ^ 2 * ∑ i ∈ s, ‖c i‖ ^ 2 ≤ ∑ i ∈ s, ‖c' i‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    dsimp only [c']; rw [norm_mul, mul_pow, mul_comm (c₁ ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₁.le (hpinch i).1 2) (sq_nonneg _)
  have hsum_hi : ∑ i ∈ s, ‖c' i‖ ^ 2 ≤ c₂ ^ 2 * ∑ i ∈ s, ‖c i‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    dsimp only [c']; rw [norm_mul, mul_pow, mul_comm (c₂ ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hpinch i).2 2) (sq_nonneg _)
  obtain ⟨hr_lo, hr_hi⟩ := hrs s c'
  rw [hsum_vec]
  exact ⟨(by ring_nf; linarith [mul_le_mul_of_nonneg_left hsum_lo hA.le] :
      (c₁ ^ 2 * A) * ∑ i ∈ s, ‖c i‖ ^ 2 ≤ _).trans hr_lo,
    hr_hi.trans ((mul_le_mul_of_nonneg_left hsum_hi (hA.le.trans hAB)).trans_eq (by ring))⟩

private lemma thetaGaborWeight_pinch (ν : ℝ) (z : ℂ) :
    cylinderKernelLowerBound Real.pi ≤ ‖thetaGaborWeight ν z‖ ∧
      ‖thetaGaborWeight ν z‖ ≤ cylinderFockPointwiseConst Real.pi := by
  rw [norm_thetaGaborWeight]
  exact ⟨cylinderKernelLowerBound_le_norm_cylinderFockKernel_mul_exp (star z),
    norm_cylinderFockKernel_mul_exp_le (star z)⟩

private lemma thetaGaborWeight_inv_pinch (ν : ℝ) (z : ℂ) :
    (cylinderFockPointwiseConst Real.pi)⁻¹ ≤ ‖(thetaGaborWeight ν z)⁻¹‖ ∧
      ‖(thetaGaborWeight ν z)⁻¹‖ ≤ (cylinderKernelLowerBound Real.pi)⁻¹ := by
  have hc₁ : 0 < cylinderKernelLowerBound Real.pi :=
    cylinderKernelLowerBound_pos Real.pi_pos
  have hp := thetaGaborWeight_pinch ν z
  rw [norm_inv]
  exact ⟨inv_anti₀ (hc₁.trans_le hp.1) hp.2, inv_anti₀ hc₁ hp.1⟩

/-- **Theta-Gabor frame / RKHS sampling duality**: the theta-Gabor system
`thetaGaborFamily ν Z` is a Hilbert frame in `QuasiPeriodicL2 ν` if and only if `star '' Z` is a
sampling set for `CylinderFockSpace π ν`. -/
theorem isHilbertFrame_thetaGaborFamily_iff_rkhs (ν : ℝ) (Z : Set ℂ) :
    (∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ (thetaGaborFamily ν Z) A B) ↔
      ∃ A' B' : ℝ, RKHS.IsSamplingSet (CylinderFockSpace Real.pi ν) (star '' Z) A' B' := by
  let σ : Z ≃ ↥(star '' Z) := Equiv.Set.image star Z star_injective
  let v : ↥(star '' Z) → CylinderFockSpace Real.pi ν :=
    fun w ↦ RKHS.normKerFun (CylinderFockSpace Real.pi ν) w.1
  have hc₁ : 0 < cylinderKernelLowerBound Real.pi :=
    cylinderKernelLowerBound_pos Real.pi_pos
  have hc₁₂ : cylinderKernelLowerBound Real.pi ≤
      cylinderFockPointwiseConst Real.pi :=
    (thetaGaborWeight_pinch ν 0).1.trans (thetaGaborWeight_pinch ν 0).2
  have hmap : (fun z : Z ↦ cylinderBargmannPi ν (thetaGaborFamily ν Z z)) =
      fun z : Z ↦ thetaGaborWeight ν z.1 • (v ∘ σ) z := funext fun z ↦ by
    rw [cylinderBargmannPi_thetaGaborFamily, Function.comp_apply]
    simp [v, σ, cylinderFockNormKernel_def]
  have hker : ∀ w ∈ star '' Z,
      RKHS.scalarKer (CylinderFockSpace Real.pi ν) w ≠ 0 := fun w _ ↦ by
    rw [← cylinderFockKernel_def]; exact cylinderFockKernel_ne_zero w
  simp_rw [← InnerProductSpace.isHilbertFrame_map_linearIsometryEquiv_iff
    (cylinderBargmannPi ν), hmap, RKHS.isSamplingSet_iff_isHilbertFrame hker,
    ← InnerProductSpace.isHilbertFrame_comp_equiv_iff σ]
  refine ⟨fun ⟨_, _, hf⟩ ↦ ?_, fun ⟨_, _, hf⟩ ↦
    ⟨_, _, isHilbertFrame_smul_of_pinched hc₁ hc₁₂ (fun z ↦ thetaGaborWeight_pinch ν z.1) hf⟩⟩
  have hv_eq : (v ∘ σ) = fun z : Z ↦
      (thetaGaborWeight ν z.1)⁻¹ • (thetaGaborWeight ν z.1 • (v ∘ σ) z) :=
    funext fun z ↦ by
      rw [smul_smul, inv_mul_cancel₀
        (norm_ne_zero_iff.mp (hc₁.trans_le (thetaGaborWeight_pinch ν z.1).1).ne'), one_smul]
  change ∃ A' B', InnerProductSpace.IsHilbertFrame ℂ (v ∘ σ) A' B'
  rw [hv_eq]
  exact ⟨_, _, isHilbertFrame_smul_of_pinched (inv_pos.mpr (hc₁.trans_le hc₁₂))
    (inv_anti₀ hc₁ hc₁₂) (fun z ↦ thetaGaborWeight_inv_pinch ν z.1) hf⟩

/-- **Theta-Gabor Riesz sequence / RKHS interpolation duality**: the theta-Gabor system
`thetaGaborFamily ν Z` is a Riesz sequence in `QuasiPeriodicL2 ν` if and only if `star '' Z` is an
interpolating set for `CylinderFockSpace π ν`. -/
theorem isRieszSequence_thetaGaborFamily_iff_rkhs (ν : ℝ) (Z : Set ℂ) :
    (∃ A B : ℝ, InnerProductSpace.IsRieszSequence ℂ (thetaGaborFamily ν Z) A B) ↔
      ∃ M : ℝ, RKHS.IsInterpolatingSet (CylinderFockSpace Real.pi ν) (star '' Z) M := by
  let σ : Z ≃ ↥(star '' Z) := Equiv.Set.image star Z star_injective
  let v : ↥(star '' Z) → CylinderFockSpace Real.pi ν :=
    fun w ↦ cylinderFockNormKernel Real.pi ν w.1
  have hc₁ : 0 < cylinderKernelLowerBound Real.pi :=
    cylinderKernelLowerBound_pos Real.pi_pos
  have hc₁₂ : cylinderKernelLowerBound Real.pi ≤
      cylinderFockPointwiseConst Real.pi :=
    (thetaGaborWeight_pinch ν 0).1.trans (thetaGaborWeight_pinch ν 0).2
  have hmap : (fun z : Z ↦ cylinderBargmannPi ν (thetaGaborFamily ν Z z)) =
      fun z : Z ↦ thetaGaborWeight ν z.1 • (v ∘ σ) z := funext fun z ↦ by
    rw [cylinderBargmannPi_thetaGaborFamily, Function.comp_apply]
    simp [v, σ]
  simp_rw [← InnerProductSpace.isRieszSequence_map_linearIsometryEquiv_iff
    (cylinderBargmannPi ν), hmap,
    exists_isInterpolatingSet_cylinderFock_iff_exists_isRieszSequence (star '' Z),
    ← InnerProductSpace.isRieszSequence_comp_equiv_iff σ]
  refine ⟨fun ⟨_, _, hr⟩ ↦ ?_, fun ⟨_, _, hr⟩ ↦
    ⟨_, _, isRieszSequence_smul_of_pinched hc₁ hc₁₂ (fun z ↦ thetaGaborWeight_pinch ν z.1) hr⟩⟩
  have hv_eq : (v ∘ σ) = fun z : Z ↦
      (thetaGaborWeight ν z.1)⁻¹ • (thetaGaborWeight ν z.1 • (v ∘ σ) z) :=
    funext fun z ↦ by
      rw [smul_smul, inv_mul_cancel₀
        (norm_ne_zero_iff.mp (hc₁.trans_le (thetaGaborWeight_pinch ν z.1).1).ne'), one_smul]
  change ∃ A' B', InnerProductSpace.IsRieszSequence ℂ (v ∘ σ) A' B'
  rw [hv_eq]
  exact ⟨_, _, isRieszSequence_smul_of_pinched (inv_pos.mpr (hc₁.trans_le hc₁₂))
    (inv_anti₀ hc₁ hc₁₂) (fun z ↦ thetaGaborWeight_inv_pinch ν z.1) hr⟩

end Papers.arxiv_2412_21094
