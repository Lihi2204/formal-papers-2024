module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A Zalik, "On the Hartree-Fock
   Eigenvalue Problem", arXiv:2408.07708, https://arxiv.org/abs/2408.07708. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07708.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Orbital Regularity and Potential Estimates (Theorem 1)

This module formalizes Section 3 of `arXiv:2408.07708` (`Theorem 1` and
`\eqref{eq3}`–`\eqref{eq5}`): local `L²` and `L¹` estimates for `h_τ ψ`, uniform boundedness
and continuity of the exchange and Coulomb potentials `s_{a, c}` and `q`, and regularity
`∇² ψ_a ∈ C(V) ∩ L²(ℝ³)` (as well as `∇² ψ_a ∈ L¹(ℝ³)` when all spin orbitals `ψ_c` belong to
`L¹(ℝ³)`, or when `n = 1` and `ψ_a ∈ L¹(ℝ³)`).

## Main declarations

* `Papers.«arxiv-2408.07708».coulombKernel_memLp_two_ball`,
  `Papers.«arxiv-2408.07708».integral_sq_coulombKernel_ball`,
  `Papers.«arxiv-2408.07708».integral_sq_coulombKernel_ball_one`,
  `Papers.«arxiv-2408.07708».integral_coulombKernel_ball`.
* `Papers.«arxiv-2408.07708».memLp_two_coulombKernelShift_mul`,
  `Papers.«arxiv-2408.07708».integral_sq_norm_coulombKernelShift_mul_le`,
  `Papers.«arxiv-2408.07708».eLpNorm_two_coulombKernelShift_mul_sq_le`,
  `Papers.«arxiv-2408.07708».integrable_coulombKernelShift_mul`,
  `Papers.«arxiv-2408.07708».integral_norm_coulombKernelShift_mul_le`.
* `Papers.«arxiv-2408.07708».integrable_exchangeKernel_integrand`,
  `Papers.«arxiv-2408.07708».exchangeKernel_norm_le`,
  `Papers.«arxiv-2408.07708».continuous_exchangeKernel`,
  `Papers.«arxiv-2408.07708».continuousOn_exchangeKernel`,
  `Papers.«arxiv-2408.07708».memLp_infty_exchangeKernel`.
* `Papers.«arxiv-2408.07708».continuous_coulombPotential`,
  `Papers.«arxiv-2408.07708».continuousOn_coulombPotential`,
  `Papers.«arxiv-2408.07708».coulombPotential_norm_le`,
  `Papers.«arxiv-2408.07708».memLp_infty_coulombPotential`.
* `Papers.«arxiv-2408.07708».memLp_two_nuclearPotential_mul`,
  `Papers.«arxiv-2408.07708».memLp_one_nuclearPotential_mul`.
* `Papers.«arxiv-2408.07708».thm1_continuousOn_coordLaplacian`,
  `Papers.«arxiv-2408.07708».thm1_memLp_two_coordLaplacian`,
  `Papers.«arxiv-2408.07708».thm1_memLp_one_coordLaplacian`,
  `Papers.«arxiv-2408.07708».thm1_memLp_one_coordLaplacian_single`,
  `Papers.«arxiv-2408.07708».thm1`, `Papers.«arxiv-2408.07708».thm1_laplacian`.
-/

public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2408_07708

section Helpers

private theorem finrank_euclid3 : Module.finrank ℝ Euclid3 = 3 :=
  finrank_euclideanSpace_fin

private theorem volume_real_ball_one_euclid3 :
    (volume : Measure Euclid3).real (ball (0 : Euclid3) 1) = 4 * Real.pi / 3 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
    ENNReal.toReal_ofReal (by positivity)]
  ring

private theorem measurable_coulombKernel : Measurable coulombKernel := by
  have heq : coulombKernel = fun x : Euclid3 ↦ ‖x‖⁻¹ := funext coulombKernel_def
  rw [heq]
  exact continuous_norm.measurable.inv

private theorem measurable_ofReal_coulombKernel :
    Measurable (fun x : Euclid3 ↦ (coulombKernel x : ℂ)) :=
  Complex.continuous_ofReal.measurable.comp measurable_coulombKernel

private theorem measurable_coulombKernelShift (c : Euclid3) :
    Measurable (coulombKernelShift c) := by
  have heq : coulombKernelShift c = fun x : Euclid3 ↦ coulombKernel (x - c) :=
    funext (coulombKernelShift_def c)
  rw [heq]
  exact measurable_coulombKernel.comp (measurable_id.sub_const c)

private theorem measurable_ofReal_coulombKernelShift (c : Euclid3) :
    Measurable (fun x : Euclid3 ↦ (coulombKernelShift c x : ℂ)) :=
  Complex.continuous_ofReal.measurable.comp (measurable_coulombKernelShift c)

private theorem coulombKernel_sub_comm (x s : Euclid3) :
    coulombKernel (x - s) = coulombKernelShift x s := by
  rw [coulombKernelShift_def, coulombKernel_def, coulombKernel_def, norm_sub_rev]

private theorem coulombKernel_le_one_of_notMem_ball {s : Euclid3}
    (hs : s ∉ ball (0 : Euclid3) 1) : coulombKernel s ≤ 1 := by
  rw [mem_ball, dist_zero_right, not_lt] at hs
  rw [coulombKernel_def]
  exact inv_le_one_of_one_le₀ hs

private theorem aestronglyMeasurable_comp_add_right {F : Type*} [TopologicalSpace F]
    {f : Euclid3 → F} (hf : AEStronglyMeasurable f volume) (τ : Euclid3) :
    AEStronglyMeasurable (fun s ↦ f (s + τ)) volume :=
  hf.comp_quasiMeasurePreserving (measurePreserving_add_right volume τ).quasiMeasurePreserving

private theorem memLp_finset_sum_fun {ι F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞}
    (s : Finset ι) {f : ι → Euclid3 → F} (hf : ∀ i ∈ s, MemLp (f i) p volume) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p volume := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
    have ha : MemLp (f a) p volume := hf a (Finset.mem_insert_self a t)
    have ht : MemLp (fun x ↦ ∑ i ∈ t, f i x) p volume :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert hat, Pi.add_def] using ha.add ht

end Helpers

section CoulombKernelEstimates

/-- The Coulomb kernel `h(x) = ‖x‖⁻¹` belongs to `L²(B(0, R))` for every `R : ℝ`. -/
theorem coulombKernel_memLp_two_ball {R : ℝ} :
    MemLp coulombKernel 2 (volume.restrict (ball (0 : Euclid3) R)) := by
  rw [memLp_two_iff_integrable_sq measurable_coulombKernel.aestronglyMeasurable]
  have hint : IntegrableOn (fun x : Euclid3 ↦ ‖x‖ ^ (-2 : ℝ)) (ball (0 : Euclid3) R) volume :=
    TauCeti.integrableOn_norm_rpow_ball (E := Euclid3) (s := -2)
      (by rw [finrank_euclid3]; norm_num)
  refine hint.congr_fun (fun x _ ↦ ?_) measurableSet_ball
  dsimp only
  rw [coulombKernel_def]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Real.rpow_neg (norm_nonneg x), Real.rpow_two, inv_pow]

/-- Exact `L²` integral of `coulombKernel` on `ball 0 R` for `0 ≤ R`:
`∫ x in ball 0 R, (coulombKernel x) ^ 2 = 4 * π * R`. -/
theorem integral_sq_coulombKernel_ball {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in ball (0 : Euclid3) R, (coulombKernel x) ^ 2 = 4 * Real.pi * R := by
  have heq : EqOn (fun x : Euclid3 ↦ (coulombKernel x) ^ 2)
      (fun x : Euclid3 ↦ ‖x‖ ^ (-2 : ℝ)) (ball 0 R) := by
    intro x _
    dsimp only
    rw [coulombKernel_def]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [Real.rpow_neg (norm_nonneg x), Real.rpow_two, inv_pow]
  rw [setIntegral_congr_fun measurableSet_ball heq]
  rw [TauCeti.integral_norm_rpow_ball (E := Euclid3) (s := -2)
    (by rw [finrank_euclid3]; norm_num) hR]
  rw [finrank_euclid3, volume_real_ball_one_euclid3,
    show ((3 : ℕ) : ℝ) + -2 = 1 by norm_num, Real.rpow_one]
  ring

/-- Exact `L²` integral of `coulombKernel` on the unit ball:
`∫ x in ball (0 : Euclid3) 1, (coulombKernel x) ^ 2 = 4 * Real.pi`. -/
theorem integral_sq_coulombKernel_ball_one :
    ∫ x in ball (0 : Euclid3) 1, (coulombKernel x) ^ 2 = 4 * Real.pi := by
  simpa using integral_sq_coulombKernel_ball zero_le_one

/-- Exact `L¹` integral of `coulombKernel` on `ball (0 : Euclid3) M` for `0 ≤ M`:
`∫ x in ball (0 : Euclid3) M, coulombKernel x = 2 * Real.pi * M ^ 2`. -/
theorem integral_coulombKernel_ball {M : ℝ} (hM : 0 ≤ M) :
    ∫ x in ball (0 : Euclid3) M, coulombKernel x = 2 * Real.pi * M ^ 2 := by
  have heq : EqOn coulombKernel (fun x : Euclid3 ↦ ‖x‖ ^ (-1 : ℝ)) (ball 0 M) := by
    intro x _
    dsimp only
    rw [coulombKernel_def, Real.rpow_neg_one]
  rw [setIntegral_congr_fun measurableSet_ball heq]
  rw [TauCeti.integral_norm_rpow_ball (E := Euclid3) (s := -1)
    (by rw [finrank_euclid3]; norm_num) hM]
  rw [finrank_euclid3, volume_real_ball_one_euclid3,
    show ((3 : ℕ) : ℝ) + -1 = 2 by norm_num, Real.rpow_two]
  ring

private theorem integrable_sq_coulombKernel_mul_shift {ψ : Euclid3 → ℂ}
    (hψ_bd : ∀ x, ‖ψ x‖ ≤ 1) (hψ_L2 : MemLp ψ 2 volume) (τ : Euclid3) :
    Integrable (fun s : Euclid3 ↦ ‖(coulombKernel s : ℂ) * ψ (s + τ)‖ ^ 2) volume := by
  have hmeas_ψ : AEStronglyMeasurable (fun s ↦ ψ (s + τ)) volume :=
    aestronglyMeasurable_comp_add_right hψ_L2.aestronglyMeasurable τ
  have hmeas : AEStronglyMeasurable
      (fun s : Euclid3 ↦ ‖(coulombKernel s : ℂ) * ψ (s + τ)‖ ^ 2) volume :=
    (measurable_ofReal_coulombKernel.aestronglyMeasurable.mul hmeas_ψ).norm.pow 2
  have hsq_ψ : Integrable (fun s ↦ ‖ψ (s + τ)‖ ^ 2) volume := by
    have h0 := hψ_L2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h0
    exact h0.comp_add_right τ
  have hball_ker : IntegrableOn (fun s : Euclid3 ↦ (coulombKernel s) ^ 2)
      (ball (0 : Euclid3) 1) volume :=
    (memLp_two_iff_integrable_sq measurable_coulombKernel.aestronglyMeasurable).1
      (coulombKernel_memLp_two_ball (R := 1))
  have hball : IntegrableOn
      (fun s : Euclid3 ↦ ‖(coulombKernel s : ℂ) * ψ (s + τ)‖ ^ 2) (ball 0 1) volume := by
    refine hball_ker.mono' hmeas.restrict (.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (coulombKernel_nonneg s), mul_pow]
    calc (coulombKernel s) ^ 2 * ‖ψ (s + τ)‖ ^ 2
        ≤ (coulombKernel s) ^ 2 * 1 ^ 2 := by
          gcongr; exact hψ_bd (s + τ)
      _ = (coulombKernel s) ^ 2 := by ring
  have hcompl : IntegrableOn
      (fun s : Euclid3 ↦ ‖(coulombKernel s : ℂ) * ψ (s + τ)‖ ^ 2) (ball 0 1)ᶜ volume := by
    refine hsq_ψ.integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with s hs
    have hle : coulombKernel s ≤ 1 := coulombKernel_le_one_of_notMem_ball hs
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (coulombKernel_nonneg s), mul_pow]
    calc (coulombKernel s) ^ 2 * ‖ψ (s + τ)‖ ^ 2
        ≤ 1 ^ 2 * ‖ψ (s + τ)‖ ^ 2 := by
          gcongr
          exact coulombKernel_nonneg s
      _ = ‖ψ (s + τ)‖ ^ 2 := by ring
  rw [← integrableOn_univ, ← Set.union_compl_self (ball (0 : Euclid3) 1)]
  exact hball.union hcompl

/-- If `ψ ∈ L²(ℝ³)` and `‖ψ x‖ ≤ 1` everywhere, then `h_τ ψ ∈ L²(ℝ³)` (`\eqref{eq4}`). -/
theorem memLp_two_coulombKernelShift_mul {ψ : Euclid3 → ℂ} (hψ_bd : ∀ x, ‖ψ x‖ ≤ 1)
    (hψ_L2 : MemLp ψ 2 volume) (τ : Euclid3) :
    MemLp (fun s ↦ (coulombKernelShift τ s : ℂ) * ψ s) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun s ↦ (coulombKernelShift τ s : ℂ) * ψ s) volume :=
    (measurable_ofReal_coulombKernelShift τ).aestronglyMeasurable.mul hψ_L2.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hint := (integrable_sq_coulombKernel_mul_shift hψ_bd hψ_L2 τ).comp_add_right (-τ)
  refine hint.congr (.of_forall fun s ↦ ?_)
  dsimp only
  rw [coulombKernelShift_def, sub_eq_add_neg, neg_add_cancel_right]

/-- Under `‖ψ x‖ ≤ 1`, `ψ ∈ L²(ℝ³)`, and `∫ ‖ψ‖² ≤ 1`, we have
`∫ ‖h_τ ψ‖² ≤ 4 * π + 1` (`\eqref{eq4}`). -/
theorem integral_sq_norm_coulombKernelShift_mul_le {ψ : Euclid3 → ℂ}
    (hψ_bd : ∀ x, ‖ψ x‖ ≤ 1) (hψ_L2 : MemLp ψ 2 volume)
    (hψ_sq : ∫ x : Euclid3, ‖ψ x‖ ^ 2 ≤ 1) (τ : Euclid3) :
    ∫ s : Euclid3, ‖(coulombKernelShift τ s : ℂ) * ψ s‖ ^ 2 ≤ 4 * Real.pi + 1 := by
  have hint : Integrable (fun s : Euclid3 ↦ ‖(coulombKernel s : ℂ) * ψ (s + τ)‖ ^ 2) volume :=
    integrable_sq_coulombKernel_mul_shift hψ_bd hψ_L2 τ
  have htrans : ∫ s : Euclid3, ‖(coulombKernelShift τ s : ℂ) * ψ s‖ ^ 2 =
      ∫ s : Euclid3, ‖(coulombKernel s : ℂ) * ψ (s + τ)‖ ^ 2 := by
    rw [← integral_add_right_eq_self (μ := volume)
      (fun s : Euclid3 ↦ ‖(coulombKernelShift τ s : ℂ) * ψ s‖ ^ 2) τ]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only
    rw [coulombKernelShift_def, add_sub_cancel_right]
  rw [htrans, ← integral_add_compl (measurableSet_ball (x := (0 : Euclid3)) (ε := 1)) hint]
  have hball_ker : IntegrableOn (fun s : Euclid3 ↦ (coulombKernel s) ^ 2)
      (ball (0 : Euclid3) 1) volume :=
    (memLp_two_iff_integrable_sq measurable_coulombKernel.aestronglyMeasurable).1
      (coulombKernel_memLp_two_ball (R := 1))
  have h1 : ∫ s in ball (0 : Euclid3) 1, ‖(coulombKernel s : ℂ) * ψ (s + τ)‖ ^ 2 ≤
      4 * Real.pi := by
    calc ∫ s in ball (0 : Euclid3) 1, ‖(coulombKernel s : ℂ) * ψ (s + τ)‖ ^ 2
        ≤ ∫ s in ball (0 : Euclid3) 1, (coulombKernel s) ^ 2 := by
          refine setIntegral_mono_on hint.integrableOn hball_ker measurableSet_ball fun s _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (coulombKernel_nonneg s), mul_pow]
          calc (coulombKernel s) ^ 2 * ‖ψ (s + τ)‖ ^ 2
              ≤ (coulombKernel s) ^ 2 * 1 ^ 2 := by gcongr; exact hψ_bd (s + τ)
            _ = (coulombKernel s) ^ 2 := by ring
      _ = 4 * Real.pi := integral_sq_coulombKernel_ball_one
  have hsq_ψ : Integrable (fun s ↦ ‖ψ (s + τ)‖ ^ 2) volume := by
    have h0 := hψ_L2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h0
    exact h0.comp_add_right τ
  have h2 : ∫ s in (ball (0 : Euclid3) 1)ᶜ, ‖(coulombKernel s : ℂ) * ψ (s + τ)‖ ^ 2 ≤ 1 := by
    calc ∫ s in (ball (0 : Euclid3) 1)ᶜ, ‖(coulombKernel s : ℂ) * ψ (s + τ)‖ ^ 2
        ≤ ∫ s in (ball (0 : Euclid3) 1)ᶜ, ‖ψ (s + τ)‖ ^ 2 := by
          refine setIntegral_mono_on hint.integrableOn hsq_ψ.integrableOn
            measurableSet_ball.compl fun s hs ↦ ?_
          have hle := coulombKernel_le_one_of_notMem_ball hs
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (coulombKernel_nonneg s), mul_pow]
          calc (coulombKernel s) ^ 2 * ‖ψ (s + τ)‖ ^ 2
              ≤ 1 ^ 2 * ‖ψ (s + τ)‖ ^ 2 := by gcongr; exact coulombKernel_nonneg s
            _ = ‖ψ (s + τ)‖ ^ 2 := by ring
      _ ≤ ∫ s : Euclid3, ‖ψ (s + τ)‖ ^ 2 :=
          setIntegral_le_integral hsq_ψ (.of_forall fun _ ↦ sq_nonneg _)
      _ = ∫ s : Euclid3, ‖ψ s‖ ^ 2 :=
          integral_add_right_eq_self (μ := volume) (fun s : Euclid3 ↦ ‖ψ s‖ ^ 2) τ
      _ ≤ 1 := hψ_sq
  linarith

/-- `L²` seminorm version of `\eqref{eq4}`: `(‖h_τ ψ‖₂.toReal) ^ 2 ≤ 4 * π + 1`. -/
theorem eLpNorm_two_coulombKernelShift_mul_sq_le {ψ : Euclid3 → ℂ}
    (hψ_bd : ∀ x, ‖ψ x‖ ≤ 1) (hψ_L2 : MemLp ψ 2 volume)
    (hψ_sq : ∫ x : Euclid3, ‖ψ x‖ ^ 2 ≤ 1) (τ : Euclid3) :
    (eLpNorm (fun s ↦ (coulombKernelShift τ s : ℂ) * ψ s) 2 volume).toReal ^ 2 ≤
      4 * Real.pi + 1 := by
  have hmem := memLp_two_coulombKernelShift_mul hψ_bd hψ_L2 τ
  have hsq_int : Integrable
      (fun s : Euclid3 ↦ ‖(coulombKernelShift τ s : ℂ) * ψ s‖ ^ 2) volume := by
    have h0 := hmem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h0
  have heq : eLpNorm (fun s ↦ (coulombKernelShift τ s : ℂ) * ψ s) 2 volume =
      ENNReal.ofReal (Real.sqrt (∫ s : Euclid3, ‖(coulombKernelShift τ s : ℂ) * ψ s‖ ^ 2)) := by
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hmem.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm]
    simp only [ENNReal.toReal_ofNat]
    rw [Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)]
    congr 1
    rw [ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only
    rw [← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      ofReal_norm]
  rw [heq, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact integral_sq_norm_coulombKernelShift_mul_le hψ_bd hψ_L2 hψ_sq τ

private theorem integrable_coulombKernel_mul_shift {ψ : Euclid3 → ℂ}
    (hψ_L2 : MemLp ψ 2 volume) (hψ_L1 : Integrable ψ volume) (τ : Euclid3) :
    Integrable (fun s : Euclid3 ↦ (coulombKernel s : ℂ) * ψ (s + τ)) volume := by
  have hmeas_ψ : AEStronglyMeasurable (fun s ↦ ψ (s + τ)) volume :=
    aestronglyMeasurable_comp_add_right hψ_L2.aestronglyMeasurable τ
  have hmeas :
      AEStronglyMeasurable (fun s : Euclid3 ↦ (coulombKernel s : ℂ) * ψ (s + τ)) volume :=
    measurable_ofReal_coulombKernel.aestronglyMeasurable.mul hmeas_ψ
  have hsq_ψ : Integrable (fun s ↦ ‖ψ (s + τ)‖ ^ 2) volume := by
    have h0 := hψ_L2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h0
    exact h0.comp_add_right τ
  have hball_ker : IntegrableOn (fun s : Euclid3 ↦ (coulombKernel s) ^ 2)
      (ball (0 : Euclid3) 1) volume :=
    (memLp_two_iff_integrable_sq measurable_coulombKernel.aestronglyMeasurable).1
      (coulombKernel_memLp_two_ball (R := 1))
  have hball : IntegrableOn (fun s : Euclid3 ↦ (coulombKernel s : ℂ) * ψ (s + τ))
      (ball 0 1) volume := by
    refine (hball_ker.add hsq_ψ.integrableOn).mono' hmeas.restrict (.of_forall fun s ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (coulombKernel_nonneg s)]
    nlinarith [sq_nonneg (coulombKernel s - ‖ψ (s + τ)‖),
      mul_nonneg (coulombKernel_nonneg s) (norm_nonneg (ψ (s + τ)))]
  have hcompl : IntegrableOn (fun s : Euclid3 ↦ (coulombKernel s : ℂ) * ψ (s + τ))
      (ball 0 1)ᶜ volume := by
    refine ((hψ_L1.comp_add_right τ).norm.integrableOn (s := (ball 0 1)ᶜ)).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with s hs
    have hle := coulombKernel_le_one_of_notMem_ball hs
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (coulombKernel_nonneg s)]
    calc coulombKernel s * ‖ψ (s + τ)‖ ≤ 1 * ‖ψ (s + τ)‖ := by gcongr
      _ = ‖ψ (s + τ)‖ := one_mul _
  rw [← integrableOn_univ, ← Set.union_compl_self (ball (0 : Euclid3) 1)]
  exact hball.union hcompl

/-- If `ψ ∈ L²(ℝ³) ∩ L¹(ℝ³)`, then `h_τ ψ ∈ L¹(ℝ³)` (second part of `\eqref{eq3}`). -/
theorem integrable_coulombKernelShift_mul {ψ : Euclid3 → ℂ} (hψ_L2 : MemLp ψ 2 volume)
    (hψ_L1 : Integrable ψ volume) (τ : Euclid3) :
    Integrable (fun s : Euclid3 ↦ (coulombKernelShift τ s : ℂ) * ψ s) volume := by
  have hint := (integrable_coulombKernel_mul_shift hψ_L2 hψ_L1 τ).comp_add_right (-τ)
  refine hint.congr (.of_forall fun s ↦ ?_)
  dsimp only
  rw [coulombKernelShift_def, sub_eq_add_neg, neg_add_cancel_right]

/-- Under `ψ ∈ L²(ℝ³) ∩ L¹(ℝ³)` and `∫ ‖ψ‖² ≤ 1`,
`∫ ‖h_τ ψ‖ ≤ 2 * √π + ∫ ‖ψ‖`. -/
theorem integral_norm_coulombKernelShift_mul_le {ψ : Euclid3 → ℂ} (hψ_L2 : MemLp ψ 2 volume)
    (hψ_sq : ∫ x : Euclid3, ‖ψ x‖ ^ 2 ≤ 1) (hψ_L1 : Integrable ψ volume) (τ : Euclid3) :
    ∫ s : Euclid3, ‖(coulombKernelShift τ s : ℂ) * ψ s‖ ≤
      2 * Real.sqrt Real.pi + ∫ s : Euclid3, ‖ψ s‖ := by
  have hint : Integrable (fun s : Euclid3 ↦ ‖(coulombKernel s : ℂ) * ψ (s + τ)‖) volume :=
    (integrable_coulombKernel_mul_shift hψ_L2 hψ_L1 τ).norm
  have htrans : ∫ s : Euclid3, ‖(coulombKernelShift τ s : ℂ) * ψ s‖ =
      ∫ s : Euclid3, ‖(coulombKernel s : ℂ) * ψ (s + τ)‖ := by
    rw [← integral_add_right_eq_self (μ := volume)
      (fun s : Euclid3 ↦ ‖(coulombKernelShift τ s : ℂ) * ψ s‖) τ]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only
    rw [coulombKernelShift_def, add_sub_cancel_right]
  rw [htrans, ← integral_add_compl (measurableSet_ball (x := (0 : Euclid3)) (ε := 1)) hint]
  have hsq_ψ : Integrable (fun s ↦ ‖ψ (s + τ)‖ ^ 2) volume := by
    have h0 := hψ_L2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h0
    exact h0.comp_add_right τ
  have hmem_ψ_shift : MemLp (fun s ↦ ‖ψ (s + τ)‖) 2 (volume.restrict (ball 0 1)) := by
    rw [memLp_two_iff_integrable_sq
      (aestronglyMeasurable_comp_add_right hψ_L2.aestronglyMeasurable τ).norm.restrict]
    exact hsq_ψ.integrableOn
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (coulombKernel_memLp_two_ball (R := 1)) hmem_ψ_shift
  have hball_eq : ∫ s in ball (0 : Euclid3) 1, ‖(coulombKernel s : ℂ) * ψ (s + τ)‖ =
      ∫ s in ball (0 : Euclid3) 1, coulombKernel s * ‖ψ (s + τ)‖ := by
    refine setIntegral_congr_fun measurableSet_ball fun s _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (coulombKernel_nonneg s)]
  have h1 : ∫ s in ball (0 : Euclid3) 1, ‖(coulombKernel s : ℂ) * ψ (s + τ)‖ ≤
      2 * Real.sqrt Real.pi := by
    rw [hball_eq]
    have hsq_le : (∫ s in ball (0 : Euclid3) 1, coulombKernel s * ‖ψ (s + τ)‖) ^ 2 ≤
        (2 * Real.sqrt Real.pi) ^ 2 := by
      calc (∫ s in ball (0 : Euclid3) 1, coulombKernel s * ‖ψ (s + τ)‖) ^ 2
          ≤ (∫ s in ball (0 : Euclid3) 1, (coulombKernel s) ^ 2) *
              (∫ s in ball (0 : Euclid3) 1, ‖ψ (s + τ)‖ ^ 2) := hcs
        _ = (4 * Real.pi) * (∫ s in ball (0 : Euclid3) 1, ‖ψ (s + τ)‖ ^ 2) := by
            rw [integral_sq_coulombKernel_ball_one]
        _ ≤ (4 * Real.pi) * (∫ s : Euclid3, ‖ψ (s + τ)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hsq_ψ (.of_forall fun _ ↦ sq_nonneg _)) (by positivity)
        _ = (4 * Real.pi) * (∫ s : Euclid3, ‖ψ s‖ ^ 2) := by
            rw [integral_add_right_eq_self (μ := volume) (fun s : Euclid3 ↦ ‖ψ s‖ ^ 2) τ]
        _ ≤ (4 * Real.pi) * 1 := by gcongr
        _ = (2 * Real.sqrt Real.pi) ^ 2 := by
            rw [mul_one, mul_pow, Real.sq_sqrt Real.pi_nonneg]; ring
    exact le_of_sq_le_sq hsq_le (by positivity)
  have h2 : ∫ s in (ball (0 : Euclid3) 1)ᶜ, ‖(coulombKernel s : ℂ) * ψ (s + τ)‖ ≤
      ∫ s : Euclid3, ‖ψ s‖ := by
    calc ∫ s in (ball (0 : Euclid3) 1)ᶜ, ‖(coulombKernel s : ℂ) * ψ (s + τ)‖
        ≤ ∫ s in (ball (0 : Euclid3) 1)ᶜ, ‖ψ (s + τ)‖ := by
          refine setIntegral_mono_on hint.integrableOn (hψ_L1.comp_add_right τ).norm.integrableOn
            measurableSet_ball.compl fun s hs ↦ ?_
          have hle := coulombKernel_le_one_of_notMem_ball hs
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (coulombKernel_nonneg s)]
          calc coulombKernel s * ‖ψ (s + τ)‖ ≤ 1 * ‖ψ (s + τ)‖ := by gcongr
            _ = ‖ψ (s + τ)‖ := one_mul _
      _ ≤ ∫ s : Euclid3, ‖ψ (s + τ)‖ :=
          setIntegral_le_integral (hψ_L1.comp_add_right τ).norm (.of_forall fun _ ↦ norm_nonneg _)
      _ = ∫ s : Euclid3, ‖ψ s‖ :=
          integral_add_right_eq_self (μ := volume) (fun s : Euclid3 ↦ ‖ψ s‖) τ
  linarith

end CoulombKernelEstimates

section ExchangeAndCoulombPotentials

/-- Under `IsClosedShellOrbitals ψ`, every spin orbital satisfies `∫ ‖ψ_a‖² = 1`. -/
theorem integral_norm_sq_eq_one_of_isClosedShellOrbitals {n : ℕ} {ψ : Fin n → Euclid3 → ℂ}
    (hψ : IsClosedShellOrbitals ψ) (a : Fin n) : ∫ x : Euclid3, ‖ψ a x‖ ^ 2 = 1 := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  have hsq_int : Integrable (fun x : Euclid3 ↦ ‖ψ a x‖ ^ 2) volume := by
    have h0 := (hcs.2.2.1 a).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h0
  have hint_c : Integrable (fun x : Euclid3 ↦ star (ψ a x) * ψ a x) volume := by
    have heq : (fun x : Euclid3 ↦ star (ψ a x) * ψ a x) =
        fun x ↦ Complex.ofRealCLM (‖ψ a x‖ ^ 2) := by
      ext x; simp [Complex.conj_mul', Complex.ofRealCLM_apply]
    rw [heq]
    exact Complex.ofRealCLM.integrable_comp hsq_int
  have hre : ∫ x : Euclid3, ‖ψ a x‖ ^ 2 =
      (∫ x : Euclid3, star (ψ a x) * ψ a x).re := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [Complex.conj_mul', ← Complex.ofReal_pow]
  rw [hre, hcs.2.2.2 a a, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Complex.one_re]

/-- Under `IsClosedShellOrbitals ψ`, the pair product `s ↦ star (ψ_c s) * ψ_a s` is
integrable on `ℝ³`. -/
theorem integrable_star_mul_of_isClosedShellOrbitals {n : ℕ} {ψ : Fin n → Euclid3 → ℂ}
    (hψ : IsClosedShellOrbitals ψ) (a c : Fin n) :
    Integrable (fun s : Euclid3 ↦ star (ψ c s) * ψ a s) volume := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  have hcont : Continuous (fun s : Euclid3 ↦ star (ψ c s) * ψ a s) :=
    (continuous_star.comp (hcs.1 c)).mul (hcs.1 a)
  have hsq_c : Integrable (fun s : Euclid3 ↦ ‖ψ c s‖ ^ 2) volume := by
    have h0 := (hcs.2.2.1 c).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h0
  have hsq_a : Integrable (fun s : Euclid3 ↦ ‖ψ a s‖ ^ 2) volume := by
    have h0 := (hcs.2.2.1 a).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h0
  refine (hsq_c.add hsq_a).mono' hcont.aestronglyMeasurable (.of_forall fun s ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖ψ c s‖ - ‖ψ a s‖),
    mul_nonneg (norm_nonneg (ψ c s)) (norm_nonneg (ψ a s))]

private theorem integral_norm_star_mul_le_one {n : ℕ} {ψ : Fin n → Euclid3 → ℂ}
    (hψ : IsClosedShellOrbitals ψ) (a c : Fin n) :
    ∫ s : Euclid3, ‖star (ψ c s) * ψ a s‖ ≤ 1 := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  have hcs_ineq := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (hcs.2.2.1 c).norm (hcs.2.2.1 a).norm
  rw [integral_norm_sq_eq_one_of_isClosedShellOrbitals hψ c,
    integral_norm_sq_eq_one_of_isClosedShellOrbitals hψ a, mul_one] at hcs_ineq
  have heq : (fun s : Euclid3 ↦ ‖star (ψ c s) * ψ a s‖) = fun s ↦ ‖ψ c s‖ * ‖ψ a s‖ := by
    ext s; rw [norm_mul, norm_star]
  rw [heq]
  have hsq : (∫ s : Euclid3, ‖ψ c s‖ * ‖ψ a s‖) ^ 2 ≤ 1 ^ 2 := by
    simpa only [one_pow] using hcs_ineq
  exact le_of_sq_le_sq hsq zero_le_one

private theorem memLp_two_star_mul_of_isClosedShellOrbitals {n : ℕ} {ψ : Fin n → Euclid3 → ℂ}
    (hψ : IsClosedShellOrbitals ψ) (a c : Fin n) :
    MemLp (fun s : Euclid3 ↦ star (ψ c s) * ψ a s) 2 volume := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  have hcont : Continuous (fun s : Euclid3 ↦ star (ψ c s) * ψ a s) :=
    (continuous_star.comp (hcs.1 c)).mul (hcs.1 a)
  refine (hcs.2.2.1 a).of_le_mul (c := 1) hcont.aestronglyMeasurable (.of_forall fun s ↦ ?_)
  rw [norm_mul, norm_star, one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hcs.2.1 c s)

/-- Under `IsClosedShellOrbitals ψ`, the integrand of `exchangeKernel ψ a c x` is integrable on
`ℝ³` for every `x : Euclid3`. -/
theorem integrable_exchangeKernel_integrand {n : ℕ} {ψ : Fin n → Euclid3 → ℂ}
    (hψ : IsClosedShellOrbitals ψ) (a c : Fin n) (x : Euclid3) :
    Integrable (fun s : Euclid3 ↦ star (ψ c s) * ψ a s * (coulombKernel (x - s) : ℂ)) volume := by
  have hint := integrable_coulombKernelShift_mul
    (memLp_two_star_mul_of_isClosedShellOrbitals hψ a c)
    (integrable_star_mul_of_isClosedShellOrbitals hψ a c) x
  refine hint.congr (.of_forall fun s ↦ ?_)
  dsimp only
  rw [coulombKernel_sub_comm x s, mul_comm]

/-- Uniform pointwise bound `\eqref{eq5}` on the exchange kernel:
`‖s_{a, c}(x)‖ ≤ 2 * √π + 1`. -/
theorem exchangeKernel_norm_le {n : ℕ} {ψ : Fin n → Euclid3 → ℂ}
    (hψ : IsClosedShellOrbitals ψ) (a c : Fin n) (x : Euclid3) :
    ‖exchangeKernel ψ a c x‖ ≤ 2 * Real.sqrt Real.pi + 1 := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  let g : Euclid3 → ℂ := fun s ↦ star (ψ c s) * ψ a s
  have hg_L2 : MemLp g 2 volume := memLp_two_star_mul_of_isClosedShellOrbitals hψ a c
  have hg_L1 : Integrable g volume := integrable_star_mul_of_isClosedShellOrbitals hψ a c
  have hg_sq : ∫ s : Euclid3, ‖g s‖ ^ 2 ≤ 1 := by
    have hsq_g : Integrable (fun s : Euclid3 ↦ ‖g s‖ ^ 2) volume := by
      have h0 := hg_L2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h0
    have hsq_a : Integrable (fun s : Euclid3 ↦ ‖ψ a s‖ ^ 2) volume := by
      have h0 := (hcs.2.2.1 a).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h0
    calc ∫ s : Euclid3, ‖g s‖ ^ 2
        ≤ ∫ s : Euclid3, ‖ψ a s‖ ^ 2 := by
          refine integral_mono hsq_g hsq_a fun s ↦ ?_
          have hle : ‖g s‖ ≤ ‖ψ a s‖ := by
            dsimp only [g]
            rw [norm_mul, norm_star]
            exact mul_le_of_le_one_left (norm_nonneg _) (hcs.2.1 c s)
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = 1 := integral_norm_sq_eq_one_of_isClosedShellOrbitals hψ a
  have hbound := integral_norm_coulombKernelShift_mul_le hg_L2 hg_sq hg_L1 x
  have hg_int_le : ∫ s : Euclid3, ‖g s‖ ≤ 1 := integral_norm_star_mul_le_one hψ a c
  rw [exchangeKernel_def]
  calc ‖∫ s : Euclid3, g s * (coulombKernel (x - s) : ℂ)‖
      ≤ ∫ s : Euclid3, ‖g s * (coulombKernel (x - s) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ s : Euclid3, ‖(coulombKernelShift x s : ℂ) * g s‖ := by
        refine integral_congr_ae (.of_forall fun s ↦ ?_)
        dsimp only
        rw [coulombKernel_sub_comm x s, mul_comm]
    _ ≤ 2 * Real.sqrt Real.pi + ∫ s : Euclid3, ‖g s‖ := hbound
    _ ≤ 2 * Real.sqrt Real.pi + 1 := by linarith

/-- Under `IsClosedShellOrbitals ψ`, `s_{a, c}` is continuous on all of `ℝ³` (`\eqref{eq3}`). -/
theorem continuous_exchangeKernel {n : ℕ} {ψ : Fin n → Euclid3 → ℂ}
    (hψ : IsClosedShellOrbitals ψ) (a c : Fin n) : Continuous (exchangeKernel ψ a c) := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  let g : Euclid3 → ℂ := fun s ↦ star (ψ c s) * ψ a s
  have hg_cont : Continuous g := (continuous_star.comp (hcs.1 c)).mul (hcs.1 a)
  have hg_L1 : Integrable g volume := integrable_star_mul_of_isClosedShellOrbitals hψ a c
  have hg_norm_le : ∫ s : Euclid3, ‖g s‖ ≤ 1 := integral_norm_star_mul_le_one hψ a c
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := 4 / ε
  have hM_pos : 0 < M := by positivity
  let K : ℝ := (8 * Real.pi * M ^ 2)⁻¹
  have hKε_pos : 0 < K * ε := by positivity
  have huc : UniformContinuousOn g (closedBall x₀ (M + 1)) :=
    (isCompact_closedBall x₀ (M + 1)).uniformContinuousOn_of_continuous hg_cont.continuousOn
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.1 huc (K * ε) hKε_pos
  refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁_pos, fun {x} hx ↦ ?_⟩
  rw [dist_eq_norm]
  have hint_sub : ∀ y : Euclid3,
      Integrable (fun u : Euclid3 ↦ g (y - u) * (coulombKernel u : ℂ)) volume := by
    intro y
    have h1 := (integrable_exchangeKernel_integrand hψ a c y).comp_sub_left y
    refine h1.congr (.of_forall fun u ↦ ?_)
    dsimp only [g]
    rw [sub_sub_cancel]
  have hex_sub : ∀ y : Euclid3,
      exchangeKernel ψ a c y = ∫ u : Euclid3, g (y - u) * (coulombKernel u : ℂ) := by
    intro y
    rw [exchangeKernel_def, ← integral_sub_left_eq_self _ volume y]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [g]
    rw [sub_sub_cancel]
  rw [hex_sub x, hex_sub x₀, ← integral_sub (hint_sub x) (hint_sub x₀)]
  have hdiff_eq : (fun u : Euclid3 ↦ g (x - u) * (coulombKernel u : ℂ) -
        g (x₀ - u) * (coulombKernel u : ℂ)) =
      fun u : Euclid3 ↦ (g (x - u) - g (x₀ - u)) * (coulombKernel u : ℂ) := by
    ext u; ring
  have hint_diff : Integrable
      (fun u : Euclid3 ↦ ‖g (x - u) - g (x₀ - u)‖ * coulombKernel u) volume := by
    have h0 := ((hint_sub x).sub (hint_sub x₀)).norm
    refine h0.congr (.of_forall fun u ↦ ?_)
    dsimp only [Pi.sub_apply]
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (coulombKernel_nonneg u)]
  have hnorm_le : ‖∫ u : Euclid3, (g (x - u) - g (x₀ - u)) * (coulombKernel u : ℂ)‖ ≤
      ∫ u : Euclid3, ‖g (x - u) - g (x₀ - u)‖ * coulombKernel u := by
    calc ‖∫ u : Euclid3, (g (x - u) - g (x₀ - u)) * (coulombKernel u : ℂ)‖
        ≤ ∫ u : Euclid3, ‖(g (x - u) - g (x₀ - u)) * (coulombKernel u : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ u : Euclid3, ‖g (x - u) - g (x₀ - u)‖ * coulombKernel u := by
          refine integral_congr_ae (.of_forall fun u ↦ ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (coulombKernel_nonneg u)]
  have hsplit := integral_add_compl (measurableSet_ball (x := (0 : Euclid3)) (ε := M)) hint_diff
  have hball_ker : IntegrableOn coulombKernel (ball (0 : Euclid3) M) volume := by
    have heq : EqOn coulombKernel (fun u : Euclid3 ↦ ‖u‖ ^ (-1 : ℝ)) (ball 0 M) := by
      intro u _; dsimp only; rw [coulombKernel_def, Real.rpow_neg_one]
    exact (TauCeti.integrableOn_norm_rpow_ball (E := Euclid3) (s := -1)
      (by rw [finrank_euclid3]; norm_num)).congr_fun heq.symm measurableSet_ball
  have hI3 : ∫ u in ball (0 : Euclid3) M, ‖g (x - u) - g (x₀ - u)‖ * coulombKernel u ≤
      ε / 4 := by
    have hbound : ∫ u in ball (0 : Euclid3) M, ‖g (x - u) - g (x₀ - u)‖ * coulombKernel u ≤
        ∫ u in ball (0 : Euclid3) M, (K * ε) * coulombKernel u := by
      refine setIntegral_mono_on hint_diff.integrableOn (hball_ker.const_mul (K * ε))
        measurableSet_ball fun u hu ↦ ?_
      rw [mem_ball, dist_zero_right] at hu
      have hx0u : x₀ - u ∈ closedBall x₀ (M + 1) := by
        rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        linarith
      have hxu : x - u ∈ closedBall x₀ (M + 1) := by
        rw [mem_closedBall, dist_eq_norm]
        have hxx0 : ‖x - x₀‖ < 1 :=
          (dist_eq_norm x x₀).symm ▸ (lt_of_lt_of_le hx (min_le_left _ _))
        calc ‖(x - u) - x₀‖ = ‖(x - x₀) - u‖ := by congr 1; abel
          _ ≤ ‖x - x₀‖ + ‖u‖ := norm_sub_le _ _
          _ ≤ M + 1 := by linarith
      have hdist : dist (x - u) (x₀ - u) < δ₁ := by
        rw [dist_eq_norm]
        have heq_sub : (x - u) - (x₀ - u) = x - x₀ := by abel
        rw [heq_sub, ← dist_eq_norm]
        exact lt_of_lt_of_le hx (min_le_right _ _)
      have hg_lt := hδ₁ (x - u) hxu (x₀ - u) hx0u hdist
      rw [dist_eq_norm] at hg_lt
      exact mul_le_mul_of_nonneg_right hg_lt.le (coulombKernel_nonneg u)
    calc ∫ u in ball (0 : Euclid3) M, ‖g (x - u) - g (x₀ - u)‖ * coulombKernel u
        ≤ ∫ u in ball (0 : Euclid3) M, (K * ε) * coulombKernel u := hbound
      _ = (K * ε) * ∫ u in ball (0 : Euclid3) M, coulombKernel u := integral_const_mul _ _
      _ = (K * ε) * (2 * Real.pi * M ^ 2) := by rw [integral_coulombKernel_ball hM_pos.le]
      _ = ε / 4 := by
          dsimp only [K]
          field_simp [Real.pi_ne_zero, hM_pos.ne']
          ring
  have hnorm_sum_int : Integrable (fun u : Euclid3 ↦ ‖g (x - u)‖ + ‖g (x₀ - u)‖) volume :=
    (hg_L1.comp_sub_left x).norm.add (hg_L1.comp_sub_left x₀).norm
  have hI4 : ∫ u in (ball (0 : Euclid3) M)ᶜ, ‖g (x - u) - g (x₀ - u)‖ * coulombKernel u ≤
      ε / 2 := by
    calc ∫ u in (ball (0 : Euclid3) M)ᶜ, ‖g (x - u) - g (x₀ - u)‖ * coulombKernel u
        ≤ ∫ u in (ball (0 : Euclid3) M)ᶜ, (ε / 4) * (‖g (x - u)‖ + ‖g (x₀ - u)‖) := by
          refine setIntegral_mono_on hint_diff.integrableOn
            (hnorm_sum_int.const_mul (ε / 4)).integrableOn measurableSet_ball.compl fun u hu ↦ ?_
          rw [mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hu
          have hker_le : coulombKernel u ≤ ε / 4 := by
            rw [coulombKernel_def]
            have hMinv : M⁻¹ = ε / 4 := by dsimp only [M]; field_simp
            rw [← hMinv]
            exact inv_anti₀ hM_pos hu
          calc ‖g (x - u) - g (x₀ - u)‖ * coulombKernel u
              ≤ (‖g (x - u)‖ + ‖g (x₀ - u)‖) * (ε / 4) :=
                mul_le_mul (norm_sub_le _ _) hker_le (coulombKernel_nonneg u) (by positivity)
            _ = (ε / 4) * (‖g (x - u)‖ + ‖g (x₀ - u)‖) := mul_comm _ _
      _ ≤ ∫ u : Euclid3, (ε / 4) * (‖g (x - u)‖ + ‖g (x₀ - u)‖) :=
          setIntegral_le_integral (hnorm_sum_int.const_mul (ε / 4))
            (.of_forall fun _ ↦ by positivity)
      _ = (ε / 4) * ((∫ u : Euclid3, ‖g (x - u)‖) + (∫ u : Euclid3, ‖g (x₀ - u)‖)) := by
          rw [integral_const_mul, integral_add (hg_L1.comp_sub_left x).norm
            (hg_L1.comp_sub_left x₀).norm]
      _ = (ε / 4) * ((∫ s : Euclid3, ‖g s‖) + (∫ s : Euclid3, ‖g s‖)) := by
          rw [integral_sub_left_eq_self (fun u : Euclid3 ↦ ‖g u‖) volume x,
            integral_sub_left_eq_self (fun u : Euclid3 ↦ ‖g u‖) volume x₀]
      _ ≤ (ε / 4) * (1 + 1) := by gcongr
      _ = ε / 2 := by ring
  change ‖∫ u : Euclid3, (g (x - u) * (coulombKernel u : ℂ) -
      g (x₀ - u) * (coulombKernel u : ℂ))‖ < ε
  rw [hdiff_eq]
  linarith

/-- Under `IsClosedShellOrbitals ψ`, `s_{a, c}` is continuous on `V = nonsingularSet ξ`. -/
theorem continuousOn_exchangeKernel {n : ℕ} {ψ : Fin n → Euclid3 → ℂ}
    (hψ : IsClosedShellOrbitals ψ) (ξ : Fin n → Euclid3) (a c : Fin n) :
    ContinuousOn (exchangeKernel ψ a c) (nonsingularSet ξ) :=
  (continuous_exchangeKernel hψ a c).continuousOn

/-- Under `IsClosedShellOrbitals ψ`, `s_{a, c} ∈ L^∞(ℝ³)` (`\eqref{eq3}`). -/
theorem memLp_infty_exchangeKernel {n : ℕ} {ψ : Fin n → Euclid3 → ℂ}
    (hψ : IsClosedShellOrbitals ψ) (a c : Fin n) :
    MemLp (exchangeKernel ψ a c) ∞ volume :=
  memLp_top_of_bound (continuous_exchangeKernel hψ a c).aestronglyMeasurable
    (2 * Real.sqrt Real.pi + 1) (.of_forall (exchangeKernel_norm_le hψ a c))

/-- Under `IsClosedShellOrbitals ψ`, the Coulomb direct potential `q` is continuous on `ℝ³`. -/
theorem continuous_coulombPotential {n : ℕ} {ψ : Fin n → Euclid3 → ℂ}
    (hψ : IsClosedShellOrbitals ψ) : Continuous (coulombPotential ψ) := by
  have heq : coulombPotential ψ = fun x ↦ 4 * ∑ c : Fin n, exchangeKernel ψ c c x :=
    funext (coulombPotential_def ψ)
  rw [heq]
  have hsum : Continuous (fun x : Euclid3 ↦ ∑ c : Fin n, exchangeKernel ψ c c x) := by
    have hcomp : ∀ c : Fin n, Continuous (exchangeKernel ψ c c) :=
      fun c ↦ continuous_exchangeKernel hψ c c
    fun_prop
  exact continuous_const.mul hsum

/-- Under `IsClosedShellOrbitals ψ`, `q` is continuous on `V = nonsingularSet ξ`. -/
theorem continuousOn_coulombPotential {n : ℕ} {ψ : Fin n → Euclid3 → ℂ}
    (hψ : IsClosedShellOrbitals ψ) (ξ : Fin n → Euclid3) :
    ContinuousOn (coulombPotential ψ) (nonsingularSet ξ) :=
  (continuous_coulombPotential hψ).continuousOn

/-- Uniform pointwise bound on `q(x)`: `‖q(x)‖ ≤ 4 * n * (2 * √π + 1)`. -/
theorem coulombPotential_norm_le {n : ℕ} {ψ : Fin n → Euclid3 → ℂ}
    (hψ : IsClosedShellOrbitals ψ) (x : Euclid3) :
    ‖coulombPotential ψ x‖ ≤ 4 * (n : ℝ) * (2 * Real.sqrt Real.pi + 1) := by
  rw [coulombPotential_def, norm_mul]
  have hnorm4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [hnorm4]
  calc 4 * ‖∑ c : Fin n, exchangeKernel ψ c c x‖
      ≤ 4 * ∑ c : Fin n, ‖exchangeKernel ψ c c x‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ 4 * ∑ _c : Fin n, (2 * Real.sqrt Real.pi + 1) := by
        gcongr with c _; exact exchangeKernel_norm_le hψ c c x
    _ = 4 * (n : ℝ) * (2 * Real.sqrt Real.pi + 1) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Under `IsClosedShellOrbitals ψ`, `q ∈ L^∞(ℝ³)`. -/
theorem memLp_infty_coulombPotential {n : ℕ} {ψ : Fin n → Euclid3 → ℂ}
    (hψ : IsClosedShellOrbitals ψ) : MemLp (coulombPotential ψ) ∞ volume :=
  memLp_top_of_bound (continuous_coulombPotential hψ).aestronglyMeasurable
    (4 * (n : ℝ) * (2 * Real.sqrt Real.pi + 1)) (.of_forall (coulombPotential_norm_le hψ))

end ExchangeAndCoulombPotentials

section Theorem1

/-- Under `IsClosedShellOrbitals ψ`, `p * ψ_a ∈ L²(ℝ³)`. -/
theorem memLp_two_nuclearPotential_mul {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    {ψ : Fin n → Euclid3 → ℂ} (hψ : IsClosedShellOrbitals ψ) (a : Fin n) :
    MemLp (fun x : Euclid3 ↦ (nuclearPotential Z ξ x : ℂ) * ψ a x) 2 volume := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  have heq : (fun x : Euclid3 ↦ (nuclearPotential Z ξ x : ℂ) * ψ a x) =
      fun x ↦ (2 : ℂ) * ∑ j : Fin n, (Z j : ℂ) * ((coulombKernelShift (ξ j) x : ℂ) * ψ a x) := by
    ext x
    rw [nuclearPotential_def]
    push_cast
    simp only [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  rw [heq]
  refine MemLp.const_mul (memLp_finset_sum_fun Finset.univ fun j _ ↦ ?_) (2 : ℂ)
  exact (memLp_two_coulombKernelShift_mul (hcs.2.1 a) (hcs.2.2.1 a) (ξ j)).const_mul (Z j : ℂ)

/-- Under `IsClosedShellOrbitals ψ` and `ψ_a ∈ L¹(ℝ³)`, `p * ψ_a ∈ L¹(ℝ³)`. -/
theorem memLp_one_nuclearPotential_mul {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    {ψ : Fin n → Euclid3 → ℂ} (hψ : IsClosedShellOrbitals ψ) {a : Fin n}
    (ha : MemLp (ψ a) 1 volume) :
    MemLp (fun x : Euclid3 ↦ (nuclearPotential Z ξ x : ℂ) * ψ a x) 1 volume := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  have heq : (fun x : Euclid3 ↦ (nuclearPotential Z ξ x : ℂ) * ψ a x) =
      fun x ↦ (2 : ℂ) * ∑ j : Fin n, (Z j : ℂ) * ((coulombKernelShift (ξ j) x : ℂ) * ψ a x) := by
    ext x
    rw [nuclearPotential_def]
    push_cast
    simp only [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  rw [heq]
  refine MemLp.const_mul (memLp_finset_sum_fun Finset.univ fun j _ ↦ ?_) (2 : ℂ)
  rw [memLp_one_iff_integrable]
  exact (integrable_coulombKernelShift_mul (hcs.2.2.1 a)
    (memLp_one_iff_integrable.1 ha) (ξ j)).const_mul (Z j : ℂ)

private noncomputable def reducedRhs {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    (ψ : Fin n → Euclid3 → ℂ) (ε : Fin n → ℝ) (a : Fin n) (x : Euclid3) : ℂ :=
  (coulombPotential ψ x - (nuclearPotential Z ξ x : ℂ) - 2 * (ε a : ℂ)) * ψ a x -
    2 * ∑ c : Fin n, exchangeKernel ψ a c x * ψ c x

private theorem coordLaplacian_eq_reducedRhs_on {n : ℕ} {Z : Fin n → ℝ} {ξ : Fin n → Euclid3}
    {ψ : Fin n → Euclid3 → ℂ} {ε : Fin n → ℝ} (hhf : IsHartreeFockEq Z ξ ψ ε) (a : Fin n) :
    EqOn (coordLaplacian (ψ a)) (reducedRhs Z ξ ψ ε a) (nonsingularSet ξ) := by
  intro x hx
  exact (isReducedHartreeFockEq_iff Z ξ ψ ε).1
    ((isHartreeFockEq_iff_isReducedHartreeFockEq Z ξ ψ ε).1 hhf) a x hx

private theorem coordLaplacian_ae_eq_reducedRhs {n : ℕ} {Z : Fin n → ℝ} {ξ : Fin n → Euclid3}
    {ψ : Fin n → Euclid3 → ℂ} {ε : Fin n → ℝ} (hhf : IsHartreeFockEq Z ξ ψ ε) (a : Fin n) :
    coordLaplacian (ψ a) =ᵐ[volume] reducedRhs Z ξ ψ ε a := by
  filter_upwards [ae_mem_nonsingularSet ξ] with x hx
  exact coordLaplacian_eq_reducedRhs_on hhf a hx

private theorem continuousOn_reducedRhs {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    {ψ : Fin n → Euclid3 → ℂ} (hψ : IsClosedShellOrbitals ψ) (ε : Fin n → ℝ) (a : Fin n) :
    ContinuousOn (reducedRhs Z ξ ψ ε a) (nonsingularSet ξ) := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  have hq := continuousOn_coulombPotential hψ ξ
  have hp : ContinuousOn (fun x ↦ (nuclearPotential Z ξ x : ℂ)) (nonsingularSet ξ) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_nuclearPotential Z ξ)
  have hsum : ContinuousOn (fun x ↦ ∑ c : Fin n, exchangeKernel ψ a c x * ψ c x)
      (nonsingularSet ξ) := by
    have hterm : ∀ c : Fin n, ContinuousOn (fun x ↦ exchangeKernel ψ a c x * ψ c x)
        (nonsingularSet ξ) :=
      fun c ↦ (continuousOn_exchangeKernel hψ ξ a c).mul (hcs.1 c).continuousOn
    fun_prop
  exact (((hq.sub hp).sub continuousOn_const).mul (hcs.1 a).continuousOn).sub
    (continuousOn_const.mul hsum)

private theorem memLp_two_reducedRhs {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    {ψ : Fin n → Euclid3 → ℂ} (hψ : IsClosedShellOrbitals ψ) (ε : Fin n → ℝ) (a : Fin n) :
    MemLp (reducedRhs Z ξ ψ ε a) 2 volume := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  have hqψ : MemLp (fun x ↦ coulombPotential ψ x * ψ a x) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun x ↦ coulombPotential ψ x * ψ a x) volume :=
      (continuous_coulombPotential hψ).aestronglyMeasurable.mul (hcs.2.2.1 a).aestronglyMeasurable
    refine (hcs.2.2.1 a).of_le_mul
      (c := 4 * (n : ℝ) * (2 * Real.sqrt Real.pi + 1)) hmeas (.of_forall fun x ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (coulombPotential_norm_le hψ x) (norm_nonneg _)
  have hpψ : MemLp (fun x ↦ (nuclearPotential Z ξ x : ℂ) * ψ a x) 2 volume :=
    memLp_two_nuclearPotential_mul Z ξ hψ a
  have hεψ : MemLp (fun x ↦ 2 * (ε a : ℂ) * ψ a x) 2 volume :=
    (hcs.2.2.1 a).const_mul (2 * (ε a : ℂ))
  have hex : MemLp (fun x ↦ 2 * ∑ c : Fin n, exchangeKernel ψ a c x * ψ c x) 2 volume := by
    refine MemLp.const_mul (memLp_finset_sum_fun Finset.univ fun c _ ↦ ?_) 2
    have hmeas : AEStronglyMeasurable (fun x ↦ exchangeKernel ψ a c x * ψ c x) volume :=
      (continuous_exchangeKernel hψ a c).aestronglyMeasurable.mul
        (hcs.2.2.1 c).aestronglyMeasurable
    refine (hcs.2.2.1 c).of_le_mul (c := 2 * Real.sqrt Real.pi + 1) hmeas (.of_forall fun x ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (exchangeKernel_norm_le hψ a c x) (norm_nonneg _)
  have heq : reducedRhs Z ξ ψ ε a = fun x ↦
      (coulombPotential ψ x * ψ a x - (nuclearPotential Z ξ x : ℂ) * ψ a x -
        2 * (ε a : ℂ) * ψ a x) - 2 * ∑ c : Fin n, exchangeKernel ψ a c x * ψ c x := by
    ext x
    dsimp only [reducedRhs]
    ring
  rw [heq]
  exact ((hqψ.sub hpψ).sub hεψ).sub hex

private theorem memLp_one_reducedRhs {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    {ψ : Fin n → Euclid3 → ℂ} (hψ : IsClosedShellOrbitals ψ) (ε : Fin n → ℝ)
    (hL1 : ∀ c : Fin n, MemLp (ψ c) 1 volume) (a : Fin n) :
    MemLp (reducedRhs Z ξ ψ ε a) 1 volume := by
  have hqψ : MemLp (fun x ↦ coulombPotential ψ x * ψ a x) 1 volume := by
    have hmeas : AEStronglyMeasurable (fun x ↦ coulombPotential ψ x * ψ a x) volume :=
      (continuous_coulombPotential hψ).aestronglyMeasurable.mul (hL1 a).aestronglyMeasurable
    refine (hL1 a).of_le_mul (c := 4 * (n : ℝ) * (2 * Real.sqrt Real.pi + 1))
      hmeas (.of_forall fun x ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (coulombPotential_norm_le hψ x) (norm_nonneg _)
  have hpψ : MemLp (fun x ↦ (nuclearPotential Z ξ x : ℂ) * ψ a x) 1 volume :=
    memLp_one_nuclearPotential_mul Z ξ hψ (hL1 a)
  have hεψ : MemLp (fun x ↦ 2 * (ε a : ℂ) * ψ a x) 1 volume :=
    (hL1 a).const_mul (2 * (ε a : ℂ))
  have hex : MemLp (fun x ↦ 2 * ∑ c : Fin n, exchangeKernel ψ a c x * ψ c x) 1 volume := by
    refine MemLp.const_mul (memLp_finset_sum_fun Finset.univ fun c _ ↦ ?_) 2
    have hmeas : AEStronglyMeasurable (fun x ↦ exchangeKernel ψ a c x * ψ c x) volume :=
      (continuous_exchangeKernel hψ a c).aestronglyMeasurable.mul (hL1 c).aestronglyMeasurable
    refine (hL1 c).of_le_mul (c := 2 * Real.sqrt Real.pi + 1) hmeas (.of_forall fun x ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (exchangeKernel_norm_le hψ a c x) (norm_nonneg _)
  have heq : reducedRhs Z ξ ψ ε a = fun x ↦
      (coulombPotential ψ x * ψ a x - (nuclearPotential Z ξ x : ℂ) * ψ a x -
        2 * (ε a : ℂ) * ψ a x) - 2 * ∑ c : Fin n, exchangeKernel ψ a c x * ψ c x := by
    ext x
    dsimp only [reducedRhs]
    ring
  rw [heq]
  exact ((hqψ.sub hpψ).sub hεψ).sub hex

/-- Theorem 1 (continuity part): for any closed-shell solution of the Hartree–Fock equations,
`∇² ψ_a` is continuous on the nonsingular set `V = ℝ³ \ {ξ₁, ..., ξ_n}`. -/
theorem thm1_continuousOn_coordLaplacian {n : ℕ} {Z : Fin n → ℝ} {ξ : Fin n → Euclid3}
    {ψ : Fin n → Euclid3 → ℂ} {ε : Fin n → ℝ}
    (hψ : IsClosedShellOrbitals ψ) (hhf : IsHartreeFockEq Z ξ ψ ε) (a : Fin n) :
    ContinuousOn (coordLaplacian (ψ a)) (nonsingularSet ξ) :=
  (continuousOn_reducedRhs Z ξ hψ ε a).congr (coordLaplacian_eq_reducedRhs_on hhf a)

/-- Theorem 1 (`L²` part): for any closed-shell solution of the Hartree–Fock equations,
`∇² ψ_a ∈ L²(ℝ³)`. -/
theorem thm1_memLp_two_coordLaplacian {n : ℕ} {Z : Fin n → ℝ} {ξ : Fin n → Euclid3}
    {ψ : Fin n → Euclid3 → ℂ} {ε : Fin n → ℝ}
    (hψ : IsClosedShellOrbitals ψ) (hhf : IsHartreeFockEq Z ξ ψ ε) (a : Fin n) :
    MemLp (coordLaplacian (ψ a)) 2 volume :=
  (memLp_two_reducedRhs Z ξ hψ ε a).ae_eq (coordLaplacian_ae_eq_reducedRhs hhf a).symm

/-- Theorem 1 (`L¹` part): if every spin orbital `ψ_c` belongs to `L¹(ℝ³)`, then
`∇² ψ_a ∈ L¹(ℝ³)`. -/
theorem thm1_memLp_one_coordLaplacian {n : ℕ} {Z : Fin n → ℝ} {ξ : Fin n → Euclid3}
    {ψ : Fin n → Euclid3 → ℂ} {ε : Fin n → ℝ}
    (hψ : IsClosedShellOrbitals ψ) (hhf : IsHartreeFockEq Z ξ ψ ε)
    (hL1 : ∀ c : Fin n, MemLp (ψ c) 1 volume) (a : Fin n) :
    MemLp (coordLaplacian (ψ a)) 1 volume :=
  (memLp_one_reducedRhs Z ξ hψ ε hL1 a).ae_eq (coordLaplacian_ae_eq_reducedRhs hhf a).symm

/-- Single-orbital (`n = 1`) specialization of Theorem 1 (`L¹` part): `ψ_a ∈ L¹(ℝ³)` alone
implies `∇² ψ_a ∈ L¹(ℝ³)`. -/
theorem thm1_memLp_one_coordLaplacian_single {Z : Fin 1 → ℝ} {ξ : Fin 1 → Euclid3}
    {ψ : Fin 1 → Euclid3 → ℂ} {ε : Fin 1 → ℝ}
    (hψ : IsClosedShellOrbitals ψ) (hhf : IsHartreeFockEq Z ξ ψ ε)
    (a : Fin 1) (ha : MemLp (ψ a) 1 volume) :
    MemLp (coordLaplacian (ψ a)) 1 volume :=
  thm1_memLp_one_coordLaplacian hψ hhf (fun c ↦ Subsingleton.elim c a ▸ ha) a

/-- Theorem 1 (`\label{thm1}`): for closed-shell orbitals solving `\eqref{eq1}`, `∇² ψ_a` belongs
to `C(V) ∩ L²(ℝ³)`, and belongs to `L¹(ℝ³)` whenever every `ψ_c` belongs to `L¹(ℝ³)`. -/
theorem thm1 {n : ℕ} {Z : Fin n → ℝ} {ξ : Fin n → Euclid3}
    {ψ : Fin n → Euclid3 → ℂ} {ε : Fin n → ℝ}
    (hψ : IsClosedShellOrbitals ψ) (hhf : IsHartreeFockEq Z ξ ψ ε) (a : Fin n) :
    ContinuousOn (coordLaplacian (ψ a)) (nonsingularSet ξ) ∧
      MemLp (coordLaplacian (ψ a)) 2 volume ∧
      ((∀ c : Fin n, MemLp (ψ c) 1 volume) → MemLp (coordLaplacian (ψ a)) 1 volume) :=
  ⟨thm1_continuousOn_coordLaplacian hψ hhf a,
    thm1_memLp_two_coordLaplacian hψ hhf a,
    fun hL1 ↦ thm1_memLp_one_coordLaplacian hψ hhf hL1 a⟩

/-- Bridge from `coordLaplacian` to `InnerProductSpace.laplacian` (`Δ`) in Theorem 1 when
`ψ_a` is `C²` on `V = nonsingularSet ξ`. -/
theorem thm1_laplacian {n : ℕ} {Z : Fin n → ℝ} {ξ : Fin n → Euclid3}
    {ψ : Fin n → Euclid3 → ℂ} {ε : Fin n → ℝ}
    (hψ : IsClosedShellOrbitals ψ) (hhf : IsHartreeFockEq Z ξ ψ ε)
    {a : Fin n} (hdiff : ∀ x ∈ nonsingularSet ξ, ContDiffAt ℝ 2 (ψ a) x) :
    ContinuousOn (Δ (ψ a)) (nonsingularSet ξ) ∧
      MemLp (Δ (ψ a)) 2 volume ∧
      ((∀ c : Fin n, MemLp (ψ c) 1 volume) → MemLp (Δ (ψ a)) 1 volume) := by
  have heq_on : EqOn (Δ (ψ a)) (coordLaplacian (ψ a)) (nonsingularSet ξ) :=
    fun _ hx ↦ (coordLaplacian_eq_laplacian (hdiff _ hx)).symm
  have heq_ae : Δ (ψ a) =ᵐ[volume] coordLaplacian (ψ a) := by
    filter_upwards [ae_mem_nonsingularSet ξ] with x hx
    exact heq_on hx
  have h1 := thm1 hψ hhf a
  refine ⟨h1.1.congr heq_on, h1.2.1.ae_eq heq_ae.symm, fun hL1 ↦ (h1.2.2 hL1).ae_eq heq_ae.symm⟩

end Theorem1

end Papers.arxiv_2408_07708
