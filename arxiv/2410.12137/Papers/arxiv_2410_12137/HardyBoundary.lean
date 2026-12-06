module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Yong Long, "Boundary behavior of
   alppha-harmonic functions and their Riesz-Fejer inequalities", arXiv:2410.12137,
   https://arxiv.org/abs/2410.12137. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12137.Defs
public import Papers.arxiv_2410_12137.KernelProperties
public import Papers.arxiv_2410_12137.BoundaryBehavior
public import Papers.arxiv_2410_12137.DirichletUniqueness

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

/-!
# Boundary $L^p(\mathbb{T})$ Poisson Representation for $h_\alpha^p(\mathbb{D})$ ($p > 1$)

This module establishes the boundary $L^p(\mathbb{T})$ Poisson representation used in Section 1.4
and Section 3 (`Proof of Theorem 1.5`) of Bo-Yong Long's paper *Boundary behavior of
$\alpha$-harmonic functions and their Riesz-Fejér inequalities* (`arXiv:2410.12137`):

For $\alpha > -1$, $p > 1$, and $u \in h_\alpha^p(\mathbb{D})$, there exists a measurable boundary
function $f \in L^p(\mathbb{T})$ such that $u(z) = P_\alpha[f](z)$ for all $z \in \mathbb{D}$
and $\|f\|_{L^p(\mathbb{T})}^p \le 2\pi M^p$ whenever $M_p(r, u) \le M$ for all $r \in [0, 1)$.

## Main declarations

* `Papers.arxiv_2410_12137.tendsto_radialFourierCoeff_alphaPoissonIntegral`: convergence of the
  $k$-th radial Fourier coefficient of $P_\alpha[f]$ to $\widehat{f}(k)$ as $r \to 1^-$.
* `Papers.arxiv_2410_12137.exists_boundary_function_of_inAlphaHardySpace`: boundary
  $L^p(\mathbb{T})$ Poisson representation for $u \in h_\alpha^p(\mathbb{D})$ ($p > 1$).

## Source correspondence

Source: `main.tex` (`arXiv:2410.12137`):
* Section 1.4 and Section 3 (`Proof of Theorem 1.5`): boundary
  function $u(e^{i\theta}) \in L^p(\mathbb{T})$ for $u \in h_\alpha^p(\mathbb{D})$.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2410_12137

open Complex Filter InnerProductSpace Metric MeasureTheory Real Set
open scoped ENNReal Nat Real Topology

/-- **Boundary limit of radial Fourier coefficients of $P_\alpha[f]$**: for $\alpha > -1$, any
circle-integrable $f : \mathbb{C} \to \mathbb{C}$, and any $k \in \mathbb{Z}$, the $k$-th radial
Fourier coefficient of $P_\alpha[f]$ tends to the $k$-th Fourier coefficient of $f$ as
$r \to 1^-$. -/
theorem tendsto_radialFourierCoeff_alphaPoissonIntegral {α : ℝ} (hα : -1 < α)
    {f : ℂ → ℂ} (hf_ci : CircleIntegrable f 0 1) (k : ℤ) :
    Tendsto (radialFourierCoeff (alphaPoissonIntegral α f) k) (𝓝[<] 1)
      (𝓝 (circleAverage (fun ζ ↦ f ζ * ζ ^ (-k)) 0 1)) := by
  let ek : ℂ → ℂ := fun ζ ↦ ζ ^ k
  have hek_cont : ContinuousOn ek unitCircle :=
    continuousOn_id.zpow₀ k fun z hz ↦ Or.inl (by
      rw [mem_unitCircle_iff] at hz
      exact norm_ne_zero_iff.mp (by dsimp; rw [hz]; exact one_ne_zero))
  have hek_ci : CircleIntegrable ek 0 1 :=
    (hek_cont.comp (continuous_circleMap 0 1).continuousOn
      (fun t _ ↦ circleMap_mem_sphere 0 zero_le_one t)).intervalIntegrable
  have hek_tend : Tendsto (fun r : ℝ ↦ alphaPoissonIntegral α ek (r : ℂ)) (𝓝[<] 1) (𝓝 1) := by
    have ht := tendsto_alphaPoissonIntegral_of_continuousWithinAt hα hek_ci
      ((isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hek_cont).choose_spec
      (mem_unitCircle_iff.mpr norm_one) (hek_cont 1 (mem_unitCircle_iff.mpr norm_one))
    have hpath : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[<] 1) (𝓝[unitDisk] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[<] 1) (𝓝 ((1 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using h1
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        rw [mem_unitDisk_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
        exact hr.2
    have h1 : ek 1 = 1 := one_zpow k
    rw [h1] at ht
    exact ht.comp hpath
  have hcm_ne : ∀ t : ℝ, circleMap 0 1 t ≠ 0 := fun t ↦ by
    rw [← norm_ne_zero_iff, norm_circleMap_zero]
    exact abs_ne_zero.mpr one_ne_zero
  have hrad_factor : ∀ r ∈ Ioo (0 : ℝ) 1,
      radialFourierCoeff (alphaPoissonIntegral α f) k r =
        circleAverage (fun ζ ↦ f ζ * ζ ^ (-k)) 0 1 * alphaPoissonIntegral α ek (r : ℂ) := by
    intro r hr
    have hK_cont : Continuous (fun u : ℝ ↦
        (alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 u)) : ℂ)) := by
      have hfun : (fun u : ℝ ↦
          (alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 u)) : ℂ)) =
          fun u : ℝ ↦ ((alphaNormConst α * (1 - r ^ 2) ^ (α + 1) /
            ‖1 - (r : ℂ) * star (circleMap 0 1 u)‖ ^ (α + 2) : ℝ) : ℂ) := by
        ext u
        have hn : ‖(r : ℂ) * star (circleMap 0 1 u)‖ = r := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, norm_star,
            norm_circleMap_zero, abs_one, mul_one]
        simp only [alphaPoissonKernel_def, hn]
      rw [hfun]
      refine Complex.continuous_ofReal.comp (Continuous.div continuous_const ?_ ?_)
      · refine Continuous.rpow_const ?_ fun u ↦ Or.inl ?_
        · fun_prop
        · rw [norm_ne_zero_iff, sub_ne_zero]
          intro h
          have h1 : ‖(r : ℂ) * star (circleMap 0 1 u)‖ = 1 := by rw [← h, norm_one]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, norm_star,
            norm_circleMap_zero, abs_one, mul_one] at h1
          linarith [hr.2]
      · intro u
        apply ne_of_gt
        refine Real.rpow_pos_of_pos ?_ _
        rw [norm_pos_iff, sub_ne_zero]
        intro h
        have h1 : ‖(r : ℂ) * star (circleMap 0 1 u)‖ = 1 := by rw [← h, norm_one]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, norm_star,
          norm_circleMap_zero, abs_one, mul_one] at h1
        linarith [hr.2]
    obtain ⟨M_K, hM_K⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 2 * π) |>.exists_bound_of_continuousOn
      hK_cont.continuousOn
    let μ₀ : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
    have : IsFiniteMeasure μ₀ := ⟨by
      simp only [μ₀, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_lt_top⟩
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦
        ((alphaPoissonKernel α ((r : ℂ) * circleMap 0 1 p.1 * star (circleMap 0 1 p.2)) : ℂ) *
          f (circleMap 0 1 p.2)) * (circleMap 0 1 p.1) ^ (-k)) (μ₀.prod μ₀) := by
      have hf_int : Integrable (fun ψ : ℝ ↦ f (circleMap 0 1 ψ)) μ₀ := hf_ci.1
      have h_eq_shift : ∀ p : ℝ × ℝ,
          ((alphaPoissonKernel α ((r : ℂ) * circleMap 0 1 p.1 * star (circleMap 0 1 p.2)) : ℂ) *
            f (circleMap 0 1 p.2)) * (circleMap 0 1 p.1) ^ (-k) =
          (alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 (p.2 - p.1))) : ℂ) *
            (f (circleMap 0 1 p.2) * (circleMap 0 1 p.1) ^ (-k)) := by
        intro p
        have harg : (r : ℂ) * circleMap 0 1 p.1 * star (circleMap 0 1 p.2) =
            (r : ℂ) * star (circleMap 0 1 (p.2 - p.1)) := by
          simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.star_def,
            ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
          rw [mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
        rw [harg]; ring
      have haesm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
          ((alphaPoissonKernel α ((r : ℂ) * circleMap 0 1 p.1 * star (circleMap 0 1 p.2)) : ℂ) *
            f (circleMap 0 1 p.2)) * (circleMap 0 1 p.1) ^ (-k)) (μ₀.prod μ₀) := by
        have hcongr_fn : (fun p : ℝ × ℝ ↦
            ((alphaPoissonKernel α ((r : ℂ) * circleMap 0 1 p.1 * star (circleMap 0 1 p.2)) : ℂ) *
              f (circleMap 0 1 p.2)) * (circleMap 0 1 p.1) ^ (-k)) =
            fun p : ℝ × ℝ ↦
              ((alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 (p.2 - p.1))) : ℂ) *
                f (circleMap 0 1 p.2)) * (circleMap 0 1 p.1) ^ (-k) := by
          ext p
          have h1 := h_eq_shift p
          linear_combination h1
        rw [hcongr_fn]
        refine ((hK_cont.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable.mul
          hf_int.aestronglyMeasurable.comp_snd).mul ?_
        exact (((continuous_circleMap 0 1).comp continuous_fst).zpow₀ (-k)
          fun p ↦ Or.inl (hcm_ne p.1)).aestronglyMeasurable
      refine ⟨haesm, ?_⟩
      have hbound : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀),
          ‖((alphaPoissonKernel α ((r : ℂ) * circleMap 0 1 p.1 * star (circleMap 0 1 p.2)) : ℂ) *
            f (circleMap 0 1 p.2)) * (circleMap 0 1 p.1) ^ (-k)‖ ≤
          max M_K 0 * ‖f (circleMap 0 1 p.2)‖ := by
        refine Filter.Eventually.of_forall fun p ↦ ?_
        have hnorm_k : ‖(circleMap 0 1 p.1) ^ (-k)‖ = 1 := by
          rw [norm_zpow, norm_circleMap_zero, abs_one, one_zpow]
        have hnorm_ker :
            ‖(alphaPoissonKernel α ((r : ℂ) * circleMap 0 1 p.1 * star (circleMap 0 1 p.2)) : ℂ)‖ ≤
              max M_K 0 := by
          have harg : (r : ℂ) * circleMap 0 1 p.1 * star (circleMap 0 1 p.2) =
              (r : ℂ) * star (circleMap 0 1 (p.2 - p.1)) := by
            simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.star_def,
              ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
            rw [mul_assoc, ← Complex.exp_add]
            congr 2; push_cast; ring
          rw [harg]
          let m : ℤ := ⌊(p.2 - p.1) / (2 * π)⌋
          let u₀ : ℝ := Int.fract ((p.2 - p.1) / (2 * π)) * (2 * π)
          have hu₀_mem : u₀ ∈ Icc (0 : ℝ) (2 * π) := by
            dsimp only [u₀]
            refine ⟨mul_nonneg (Int.fract_nonneg _) (by positivity), ?_⟩
            nlinarith [Int.fract_lt_one ((p.2 - p.1) / (2 * π)), Real.pi_pos]
          have hc : circleMap 0 1 (p.2 - p.1) = circleMap 0 1 u₀ := by
            have hdecomp : p.2 - p.1 = u₀ + (m : ℝ) * (2 * π) := by
              dsimp only [u₀, m]
              have hfl := Int.floor_add_fract ((p.2 - p.1) / (2 * π))
              have hpi : (2 * π : ℝ) ≠ 0 := by positivity
              calc p.2 - p.1 = ((p.2 - p.1) / (2 * π)) * (2 * π) := by field_simp [hpi]
                _ = ((⌊(p.2 - p.1) / (2 * π)⌋ : ℝ) + Int.fract ((p.2 - p.1) / (2 * π))) *
                    (2 * π) := by rw [hfl]
                _ = Int.fract ((p.2 - p.1) / (2 * π)) * (2 * π) +
                    (⌊(p.2 - p.1) / (2 * π)⌋ : ℝ) * (2 * π) := by ring
            have harg2 : ((p.2 - p.1 : ℝ) : ℂ) * Complex.I =
                (u₀ : ℂ) * Complex.I +
                  (m : ℂ) * (2 * (π : ℂ) * Complex.I) := by
              rw [hdecomp]; push_cast; ring
            simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, harg2,
              Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
          rw [hc]
          exact (hM_K u₀ hu₀_mem).trans (le_max_left _ _)
        rw [norm_mul, norm_mul, hnorm_k, mul_one]
        exact mul_le_mul_of_nonneg_right hnorm_ker (norm_nonneg _)
      have hdom_int : Integrable (fun p : ℝ × ℝ ↦ max M_K 0 * ‖f (circleMap 0 1 p.2)‖)
          (μ₀.prod μ₀) :=
        (hf_int.norm.const_mul (max M_K 0)).comp_snd μ₀
      exact hdom_int.hasFiniteIntegral.mono' hbound
    rw [radialFourierCoeff_def, circleAverage_def, Complex.real_smul]
    simp_rw [alphaPoissonIntegral_def, circleAverage_def, Complex.real_smul,
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    have hpull :
        (∫ a : ℝ in Ioc 0 (2 * π),
          ((((2 * π)⁻¹ : ℝ) : ℂ) *
            ∫ θ : ℝ in Ioc 0 (2 * π),
              (alphaPoissonKernel α ((r : ℂ) * circleMap 0 1 a * star (circleMap 0 1 θ)) : ℂ) *
                f (circleMap 0 1 θ)) * (circleMap 0 1 a) ^ (-k)) =
        (((2 * π)⁻¹ : ℝ) : ℂ) *
          ∫ a : ℝ, ∫ θ : ℝ,
            ((alphaPoissonKernel α ((r : ℂ) * circleMap 0 1 a * star (circleMap 0 1 θ)) : ℂ) *
              f (circleMap 0 1 θ)) * (circleMap 0 1 a) ^ (-k) ∂μ₀ ∂μ₀ := by
      have h1 : ∀ a : ℝ,
          ((((2 * π)⁻¹ : ℝ) : ℂ) *
            ∫ θ : ℝ in Ioc 0 (2 * π),
              (alphaPoissonKernel α ((r : ℂ) * circleMap 0 1 a * star (circleMap 0 1 θ)) : ℂ) *
                f (circleMap 0 1 θ)) * (circleMap 0 1 a) ^ (-k) =
          (((2 * π)⁻¹ : ℝ) : ℂ) *
            ∫ θ : ℝ in Ioc 0 (2 * π),
              ((alphaPoissonKernel α ((r : ℂ) * circleMap 0 1 a * star (circleMap 0 1 θ)) : ℂ) *
                f (circleMap 0 1 θ)) * (circleMap 0 1 a) ^ (-k) := by
        intro a
        rw [mul_assoc, ← MeasureTheory.integral_mul_const]
      simp_rw [h1]
      rw [MeasureTheory.integral_const_mul]
    rw [hpull,
      MeasureTheory.integral_integral_swap
        (f := fun a b : ℝ ↦
          ((alphaPoissonKernel α ((r : ℂ) * circleMap 0 1 a * star (circleMap 0 1 b)) : ℂ) *
            f (circleMap 0 1 b)) * (circleMap 0 1 a) ^ (-k))
        (μ := μ₀) (ν := μ₀) hprod_int]
    have hinner_swap : ∀ ψ : ℝ,
        (∫ θ : ℝ in Ioc 0 (2 * π),
          ((alphaPoissonKernel α ((r : ℂ) * circleMap 0 1 θ * star (circleMap 0 1 ψ)) : ℂ) *
            f (circleMap 0 1 ψ)) * (circleMap 0 1 θ) ^ (-k)) =
        (f (circleMap 0 1 ψ) * (circleMap 0 1 ψ) ^ (-k)) *
          (∫ t : ℝ in Ioc 0 (2 * π),
            (alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 t)) : ℂ) *
              ek (circleMap 0 1 t)) := by
      intro ψ
      have hcongr_inner : ∀ θ : ℝ,
          ((alphaPoissonKernel α ((r : ℂ) * circleMap 0 1 θ * star (circleMap 0 1 ψ)) : ℂ) *
            f (circleMap 0 1 ψ)) * (circleMap 0 1 θ) ^ (-k) =
          (f (circleMap 0 1 ψ) * (circleMap 0 1 ψ) ^ (-k)) *
            ((alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 (ψ - θ))) : ℂ) *
              ek (circleMap 0 1 (ψ - θ))) := by
        intro θ
        have harg : (r : ℂ) * circleMap 0 1 θ * star (circleMap 0 1 ψ) =
            (r : ℂ) * star (circleMap 0 1 (ψ - θ)) := by
          simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.star_def,
            ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
          rw [mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
        have hpow : (circleMap 0 1 θ) ^ (-k) =
            (circleMap 0 1 ψ) ^ (-k) * ek (circleMap 0 1 (ψ - θ)) := by
          dsimp only [ek]
          simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, ← Complex.exp_int_mul,
            ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [harg, hpow]; ring
      simp_rw [hcongr_inner]
      rw [MeasureTheory.integral_const_mul]
      congr 1
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun t : ℝ ↦ (alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 t)) : ℂ) *
          ek (circleMap 0 1 t)) ψ (a := 0) (b := 2 * π)
      have hperiod : Function.Periodic
          (fun t : ℝ ↦ (alphaPoissonKernel α ((r : ℂ) * star (circleMap 0 1 t)) : ℂ) *
            ek (circleMap 0 1 t)) (2 * π) := by
        intro t
        have hcmap : circleMap 0 1 (t + 2 * π) = circleMap 0 1 t := by
          have ha : ((t + 2 * π : ℝ) : ℂ) * Complex.I =
              (t : ℂ) * Complex.I + 2 * (π : ℂ) * Complex.I := by push_cast; ring
          simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, ha,
            Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        simp only [hcmap]
      have hshift := hperiod.intervalIntegral_add_eq (ψ - 2 * π) 0
      have harg_eq : ψ - 2 * π + 2 * π = ψ := sub_add_cancel ψ (2 * π)
      rw [harg_eq, zero_add] at hshift
      rw [hsub, sub_zero, hshift]
    rw [MeasureTheory.integral_congr_ae (ae_of_all _ hinner_swap)]
    rw [MeasureTheory.integral_mul_const]
    ring
  have hmul_tend := tendsto_const_nhds
    (x := circleAverage (fun ζ ↦ f ζ * ζ ^ (-k)) 0 1) |>.mul hek_tend
  rw [mul_one] at hmul_tend
  refine hmul_tend.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (hrad_factor r hr).symm

/-- **Boundary $L^p(\mathbb{T})$ Poisson representation for $h_\alpha^p(\mathbb{D})$ ($p > 1$)**:
for $\alpha > -1$, $p > 1$, and $u \in h_\alpha^p(\mathbb{D})$, there exists a measurable boundary
function $f : \mathbb{C} \to \mathbb{C}$ in $L^p(\mathbb{T})$ such that $u = P_\alpha[f]$ on
$\mathbb{D}$ and $\int_0^{2\pi} \|f(e^{i\theta})\|^p \, d\theta \le 2\pi M^p$ whenever
$M_p(r, u) \le M$ for all $r \in [0, 1)$. -/
theorem exists_boundary_function_of_inAlphaHardySpace {α p : ℝ}
    (hα : -1 < α) (hp : 1 < p) {u : ℂ → ℂ} (hu : InAlphaHardySpace α p u) :
    ∃ f : ℂ → ℂ,
      Measurable (fun θ : ℝ ↦ f (circleMap 0 1 θ)) ∧
      CircleIntegrable f 0 1 ∧
      IntegrableOn (fun θ : ℝ ↦ ‖f (circleMap 0 1 θ)‖ ^ p) (Ioc 0 (2 * π)) volume ∧
      EqOn u (alphaPoissonIntegral α f) unitDisk ∧
      ∀ M : ℝ, (∀ r ∈ Ico (0 : ℝ) 1, diskIntegralMean p r u ≤ M) →
        ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap 0 1 θ)‖ ^ p ≤ 2 * π * M ^ p := by
  obtain ⟨hu_harm, M₀, hM₀, hbound₀⟩ := hu
  have hp0 : 0 < p := zero_lt_one.trans hp
  let q : ℝ := p / (p - 1)
  have hpq : Real.HolderConjugate p q := Real.HolderConjugate.conjExponent hp
  have hq1 : 1 < q := hpq.symm.lt
  have hq0 : 0 < q := zero_lt_one.trans hq1
  let ep : ℝ≥0∞ := ENNReal.ofReal p
  let eq : ℝ≥0∞ := ENNReal.ofReal q
  have hep_q : ep.HolderConjugate eq := ⟨by
    dsimp only [ep, eq]
    rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hq0,
      ← ENNReal.ofReal_add (by positivity) (by positivity), hpq.inv_add_inv_eq_one,
      ENNReal.ofReal_one, inv_one]⟩
  classical
  have : Fact (1 ≤ ep) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have : Fact (1 ≤ eq) := ⟨ENNReal.one_le_ofReal.mpr hq1.le⟩
  have hep_ne_top : ep ≠ ⊤ := ENNReal.ofReal_ne_top
  have heq_ne_top : eq ≠ ⊤ := ENNReal.ofReal_ne_top
  have : Fact (eq ≠ ⊤) := ⟨heq_ne_top⟩
  let μ₀ : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  have : IsFiniteMeasure μ₀ := ⟨by
    simp only [μ₀, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_lt_top⟩
  have hLp_norm_eq : ∀ {r_exp : ℝ} (hr0 : 0 < r_exp) {w : ℝ → ℂ}
      (hw : MemLp w (ENNReal.ofReal r_exp) μ₀),
      ‖hw.toLp w‖ = (∫ θ : ℝ, ‖w θ‖ ^ r_exp ∂μ₀) ^ (1 / r_exp) := by
    intro r_exp hr0 w hw
    have her_ne_top : ENNReal.ofReal r_exp ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [Lp.norm_def, eLpNorm_congr_ae hw.coeFn_toLp,
      MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal
        (ENNReal.ofReal_pos.mpr hr0).ne' her_ne_top hw.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofReal hr0.le]
    have hcongr_e : (fun θ : ℝ ↦ ‖w θ‖ₑ ^ r_exp) =
        fun θ : ℝ ↦ ENNReal.ofReal (‖w θ‖ ^ r_exp) := by
      ext θ
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
    rw [hcongr_e]
    have hint_r : Integrable (fun θ : ℝ ↦ ‖w θ‖ ^ r_exp) μ₀ := by
      simpa only [ENNReal.toReal_ofReal hr0.le] using
        hw.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne' her_ne_top
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_r
      (ae_of_all _ fun θ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal
        (MeasureTheory.integral_nonneg fun θ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  let E := MeasureTheory.Lp ℂ eq μ₀
  have : TopologicalSpace.SeparableSpace E := by dsimp only [E]; infer_instance
  let B : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.mul ℂ ℂ
  let r : ℕ → ℝ := fun n ↦ 1 - ((n + 2 : ℝ))⁻¹
  have hr_mem : ∀ n : ℕ, r n ∈ Ioo (0 : ℝ) 1 := by
    intro n
    dsimp only [r]
    have hinv_pos : 0 < ((n + 2 : ℝ))⁻¹ := by positivity
    have hinv_lt : ((n + 2 : ℝ))⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by linarith, by linarith⟩
  have hr_tend : Tendsto r atTop (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ (hr_mem n).2⟩
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 2 : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [r] using tendsto_const_nhds.sub hinv
  have hu_cont_disk : ContinuousOn u unitDisk := hu_harm.1.continuousOn
  have hv_mem : ∀ n : ℕ, MemLp (fun θ : ℝ ↦ u ((r n : ℂ) * circleMap 0 1 θ)) ep μ₀ := by
    intro n
    have hcont : Continuous (fun θ : ℝ ↦ u ((r n : ℂ) * circleMap 0 1 θ)) := by
      refine hu_cont_disk.comp_continuous (continuous_const.mul (continuous_circleMap 0 1)) ?_
      intro θ
      rw [mem_unitDisk_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_mem n).1.le,
        norm_circleMap_zero, abs_one, mul_one]
      exact (hr_mem n).2
    obtain ⟨C_n, hC_n⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 2 * π) |>.exists_bound_of_continuousOn
      hcont.continuousOn
    refine (memLp_top_of_bound hcont.aestronglyMeasurable (max C_n 0) ?_).mono_exponent le_top
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun θ hθ ↦ ?_
    exact (hC_n θ ⟨hθ.1.le, hθ.2⟩).trans (le_max_left _ _)
  let v : ℕ → MeasureTheory.Lp ℂ ep μ₀ := fun n ↦ (hv_mem n).toLp _
  have hv_norm_le : ∀ (n : ℕ) {M : ℝ}, 0 ≤ M →
      (∀ s ∈ Ico (0 : ℝ) 1, diskIntegralMean p s u ≤ M) →
      ‖v n‖ ≤ (2 * π * M ^ p) ^ (1 / p) := by
    intro n M hM hM_bound
    have hm := hM_bound (r n) ⟨(hr_mem n).1.le, (hr_mem n).2⟩
    rw [diskIntegralMean_def, circleAverage_def, smul_eq_mul,
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)] at hm
    have hmean_nonneg : 0 ≤ (2 * π)⁻¹ *
        ∫ θ : ℝ in Ioc 0 (2 * π), ‖u ((r n : ℂ) * circleMap 0 1 θ)‖ ^ p :=
      mul_nonneg (by positivity)
        (MeasureTheory.integral_nonneg fun θ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    have hpow_le : ((2 * π)⁻¹ *
        ∫ θ : ℝ in Ioc 0 (2 * π), ‖u ((r n : ℂ) * circleMap 0 1 θ)‖ ^ p) ≤ M ^ p := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hmean_nonneg _) hm hp0.le
      rwa [← Real.rpow_mul hmean_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one] at h1
    have hint_le : ∫ θ : ℝ in Ioc 0 (2 * π), ‖u ((r n : ℂ) * circleMap 0 1 θ)‖ ^ p ≤
        2 * π * M ^ p := by
      rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 2 * π)] at hpow_le
      exact hpow_le
    dsimp only [v]
    rw [hLp_norm_eq hp0 (hv_mem n)]
    refine Real.rpow_le_rpow
      (MeasureTheory.integral_nonneg fun θ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_
      (by positivity)
    exact hint_le
  have hB_norm : ‖B‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    dsimp only [B, ContinuousLinearMap.mul_apply']
    rw [one_mul]
    exact norm_mul_le x y
  have hlpPairing_le : ∀ (w : MeasureTheory.Lp ℂ ep μ₀) (g : E),
      ‖B.lpPairing μ₀ ep eq w g‖ ≤ ‖w‖ * ‖g‖ := by
    intro w g
    rw [B.lpPairing_eq_integral w g]
    have hint_norm : ‖∫ θ : ℝ, B (w θ) (g θ) ∂μ₀‖ ≤ ∫ θ : ℝ, ‖B (w θ) (g θ)‖ ∂μ₀ :=
      MeasureTheory.norm_integral_le_integral_norm _
    have hholder_norm : ∫ θ : ℝ, ‖B (w θ) (g θ)‖ ∂μ₀ = ‖B.holder (r := 1) w g‖ := by
      rw [Lp.norm_def,
        MeasureTheory.eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
      have hae_h : (B.holder (r := 1) w g : ℝ → ℂ) =ᵐ[μ₀] fun θ : ℝ ↦ B (w θ) (g θ) :=
        B.coeFn_holder w g
      rw [lintegral_congr_ae (by
        filter_upwards [hae_h] with θ hθ
        rw [hθ, ← ofReal_norm])]
      have hint_h : Integrable (fun θ : ℝ ↦ ‖B (w θ) (g θ)‖) μ₀ :=
        (((Lp.memLp (B.holder (r := 1) w g)).integrable le_rfl).norm).congr
          (hae_h.fun_comp norm)
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_h
        (ae_of_all _ fun _ ↦ norm_nonneg _),
        ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)]
    refine hint_norm.trans ?_
    rw [hholder_norm]
    calc ‖B.holder (r := 1) w g‖ ≤ ‖B‖ * ‖w‖ * ‖g‖ := B.norm_holder_apply_apply_le w g
      _ ≤ 1 * ‖w‖ * ‖g‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hB_norm (norm_nonneg w)) (norm_nonneg g)
      _ = ‖w‖ * ‖g‖ := by ring
  let Λ : ℕ → WeakDual ℂ E := fun n ↦
    StrongDual.toWeakDual (B.lpPairing μ₀ ep eq (v n))
  let R₀ : ℝ := (2 * π * M₀ ^ p) ^ (1 / p)
  have hR₀_nn : 0 ≤ R₀ := Real.rpow_nonneg (by positivity) _
  have hΛ_mem : ∀ n : ℕ,
      Λ n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ E) R₀ := by
    intro n
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound _ hR₀_nn fun g ↦ ?_
    exact (hlpPairing_le (v n) g).trans
      (mul_le_mul_of_nonneg_right (hv_norm_le n hM₀ hbound₀) (norm_nonneg g))
  obtain ⟨Λ_lim, _, ψ, hψ_mono, hψ_tend⟩ :=
    WeakDual.isSeqCompact_closedBall ℂ E (0 : StrongDual ℂ E) R₀ hΛ_mem
  let Λ_strong : StrongDual ℂ E := WeakDual.toStrongDual Λ_lim
  let indLp : Set ℝ → E := fun A ↦
    if hA : MeasurableSet A then indicatorConstLp eq hA (measure_ne_top μ₀ A) (1 : ℂ) else 0
  have hindLp_apply : ∀ {A : Set ℝ} (hA : MeasurableSet A),
      indLp A = indicatorConstLp eq hA (measure_ne_top μ₀ A) (1 : ℂ) := by
    intro A hA
    simp [indLp, hA]
  have hindLp_norm_le : ∀ A : Set ℝ, ‖indLp A‖ ≤ (μ₀ univ).toReal ^ (1 / q) := by
    intro A
    by_cases hA : MeasurableSet A
    · rw [hindLp_apply hA, norm_indicatorConstLp (ENNReal.ofReal_pos.mpr hq0).ne' heq_ne_top]
      simp only [ENNReal.toReal_ofReal hq0.le, norm_one, one_mul]
      exact Real.rpow_le_rpow ENNReal.toReal_nonneg
        (ENNReal.toReal_mono (measure_ne_top μ₀ univ) (measure_mono (subset_univ A)))
        (one_div_nonneg.mpr hq0.le)
    · simp only [indLp, hA, ↓reduceDIte, norm_zero]
      exact Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hindLp_tend : ∀ {A : ℕ → Set ℝ}, (∀ i, MeasurableSet (A i)) →
      Pairwise (fun i j ↦ Disjoint (A i) (A j)) →
      Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, indLp (A i)) atTop (𝓝 (indLp (⋃ i, A i))) := by
    intro A hA_meas hA_disj
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hfn_all : ∀ N : ℕ, (∑ i ∈ Finset.range N, indLp (A i) : E) =ᵐ[μ₀]
        fun θ : ℝ ↦ ∑ i ∈ Finset.range N, (A i).indicator (fun _ ↦ (1 : ℂ)) θ := by
      intro N
      induction N with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        exact Lp.coeFn_zero ℂ eq μ₀
      | succ N ih =>
        simp only [Finset.sum_range_succ]
        have hN_coe : (indLp (A N) : E) =ᵐ[μ₀] (A N).indicator (fun _ ↦ (1 : ℂ)) := by
          rw [hindLp_apply (hA_meas N)]
          exact indicatorConstLp_coeFn
        filter_upwards [ih, Lp.coeFn_add (∑ i ∈ Finset.range N, indLp (A i)) (indLp (A N)),
          hN_coe] with θ h1 h2 h3
        rw [h2, Pi.add_apply, h1, h3]
    have hfn_union : (indLp (⋃ i, A i) : E) =ᵐ[μ₀] (⋃ i, A i).indicator (fun _ ↦ (1 : ℂ)) := by
      rw [hindLp_apply (MeasurableSet.iUnion hA_meas)]
      exact indicatorConstLp_coeFn
    have hnorm_eq : ∀ N : ℕ, ‖∑ i ∈ Finset.range N, indLp (A i) - indLp (⋃ i, A i)‖ =
        (∫ θ : ℝ, ‖(∑ i ∈ Finset.range N, indLp (A i) : E) θ -
          (indLp (⋃ i, A i) : E) θ‖ ^ q ∂μ₀) ^ (1 / q) := by
      intro N
      let dN : E := ∑ i ∈ Finset.range N, indLp (A i) - indLp (⋃ i, A i)
      have hmem : MemLp (dN : ℝ → ℂ) (ENNReal.ofReal q) μ₀ := Lp.memLp dN
      have htoLp : hmem.toLp (dN : ℝ → ℂ) = dN := Lp.ext hmem.coeFn_toLp
      have h1 := hLp_norm_eq hq0 hmem
      rw [htoLp] at h1
      rw [h1]
      congr 1
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (∑ i ∈ Finset.range N, indLp (A i)) (indLp (⋃ i, A i))]
        with θ hθ
      dsimp only [dN]
      rw [hθ, Pi.sub_apply]
    simp_rw [hnorm_eq]
    have hint_zero : Tendsto (fun N : ℕ ↦
        ∫ θ : ℝ, ‖(∑ i ∈ Finset.range N, indLp (A i) : E) θ -
          (indLp (⋃ i, A i) : E) θ‖ ^ q ∂μ₀) atTop (𝓝 0) := by
      have hzero_eq : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂μ₀ := by simp
      rw [hzero_eq]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun _ : ℝ ↦ (2 : ℝ) ^ q)
        (fun N ↦ (Real.continuous_rpow_const hq0.le).comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable (∑ i ∈ Finset.range N, indLp (A i))).sub
            (Lp.aestronglyMeasurable (indLp (⋃ i, A i)))).norm)
        (integrable_const ((2 : ℝ) ^ q)) (fun N ↦ ?_) ?_
      · filter_upwards [hfn_all N, hfn_union] with θ hθN hθU
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ hq0.le
        have hb1 : ‖(∑ i ∈ Finset.range N, indLp (A i) : E) θ‖ ≤ 1 := by
          rw [hθN]
          by_cases hmem : ∃ i ∈ Finset.range N, θ ∈ A i
          · obtain ⟨i₀, hi₀_mem, hi₀_in⟩ := hmem
            have hsum_eq : ∑ i ∈ Finset.range N, (A i).indicator (fun _ ↦ (1 : ℂ)) θ = 1 := by
              rw [Finset.sum_eq_single i₀]
              · exact Set.indicator_of_mem hi₀_in _
              · intro j _ hji₀
                exact Set.indicator_of_notMem (Set.disjoint_right.mp (hA_disj hji₀) hi₀_in) _
              · intro hnot; exact absurd hi₀_mem hnot
            rw [hsum_eq, norm_one]
          · push Not at hmem
            have hsum_eq : ∑ i ∈ Finset.range N, (A i).indicator (fun _ ↦ (1 : ℂ)) θ = 0 :=
              Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (hmem i hi) _
            rw [hsum_eq, norm_zero]; exact zero_le_one
        have hb2 : ‖(indLp (⋃ i, A i) : E) θ‖ ≤ 1 := by
          rw [hθU]
          by_cases hmem : θ ∈ ⋃ i, A i
          · rw [Set.indicator_of_mem hmem, norm_one]
          · rw [Set.indicator_of_notMem hmem, norm_zero]; exact zero_le_one
        calc ‖(∑ i ∈ Finset.range N, indLp (A i) : E) θ - (indLp (⋃ i, A i) : E) θ‖
            ≤ ‖(∑ i ∈ Finset.range N, indLp (A i) : E) θ‖ +
              ‖(indLp (⋃ i, A i) : E) θ‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add hb1 hb2
          _ = 2 := by ring
      · have hall_ae : ∀ᵐ θ : ℝ ∂μ₀, ∀ N : ℕ,
            (∑ i ∈ Finset.range N, indLp (A i) : E) θ =
              ∑ i ∈ Finset.range N, (A i).indicator (fun _ ↦ (1 : ℂ)) θ :=
          ae_all_iff.mpr hfn_all
        filter_upwards [hall_ae, hfn_union] with θ hθ_N hθ_union
        have hlim0 : Tendsto (fun N : ℕ ↦
            (∑ i ∈ Finset.range N, indLp (A i) : E) θ -
              (indLp (⋃ i, A i) : E) θ) atTop (𝓝 0) := by
          rw [tendsto_sub_nhds_zero_iff, hθ_union]
          simp_rw [hθ_N]
          by_cases hmem : ∃ i : ℕ, θ ∈ A i
          · obtain ⟨i₀, hi₀⟩ := hmem
            rw [Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨i₀, hi₀⟩)]
            refine tendsto_atTop_of_eventually_const (i₀ := i₀ + 1) fun N hN ↦ ?_
            rw [Finset.sum_eq_single i₀]
            · exact Set.indicator_of_mem hi₀ _
            · intro j _ hji₀
              exact Set.indicator_of_notMem (Set.disjoint_right.mp (hA_disj hji₀) hi₀) _
            · intro hnot
              exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · push Not at hmem
            rw [Set.indicator_of_notMem (by simp [hmem])]
            refine tendsto_const_nhds.congr fun N ↦ ?_
            symm
            exact Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hmem i) _
        have hpow_lim := (hlim0.norm).rpow_const (Or.inr hq0.le)
        rw [norm_zero, Real.zero_rpow hq0.ne'] at hpow_lim
        exact hpow_lim
    have hpow0 := hint_zero.rpow_const (Or.inr (one_div_nonneg.mpr hq0.le))
    rw [Real.zero_rpow (one_div_ne_zero hq0.ne')] at hpow0
    exact hpow0
  have hsum_functional : ∀ (Φ : StrongDual ℂ E) {A : ℕ → Set ℝ},
      (∀ i, MeasurableSet (A i)) → Pairwise (fun i j ↦ Disjoint (A i) (A j)) →
      HasSum (fun i : ℕ ↦ (Φ (indLp (A i))).re) ((Φ (indLp (⋃ i, A i))).re) := by
    intro Φ A hA_meas hA_disj
    have htend_re : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, (Φ (indLp (A i))).re)
        atTop (𝓝 ((Φ (indLp (⋃ i, A i))).re)) := by
      have h1 := (Complex.continuous_re.comp Φ.continuous).continuousAt.tendsto.comp
        (hindLp_tend hA_meas hA_disj)
      refine h1.congr fun N ↦ ?_
      simp [map_sum]
    have hsumm : Summable (fun i : ℕ ↦ (Φ (indLp (A i))).re) := by
      let C_s : ℝ := ‖Φ‖ * (μ₀ univ).toReal ^ (1 / q)
      have hind_biUnion : ∀ (s : Finset ℕ), ∑ i ∈ s, indLp (A i) = indLp (⋃ i ∈ s, A i) := by
        intro s
        apply Lp.ext
        have hleft : (∑ i ∈ s, indLp (A i) : E) =ᵐ[μ₀]
            fun θ : ℝ ↦ ∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℂ)) θ := by
          induction s using Finset.cons_induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            filter_upwards [Lp.coeFn_zero ℂ eq μ₀] with θ h0
            rw [h0]
            simp
          | cons a b ha ih =>
            simp only [Finset.cons_eq_insert, Finset.sum_insert ha]
            have ha_coe : (indLp (A a) : ℝ → ℂ) =ᵐ[μ₀]
                (A a).indicator (fun _ ↦ (1 : ℂ)) := by
              rw [hindLp_apply (hA_meas a)]
              exact indicatorConstLp_coeFn
            filter_upwards [ih, Lp.coeFn_add (indLp (A a)) (∑ i ∈ b, indLp (A i)),
              ha_coe] with θ h1 h2 h3
            rw [h2, Pi.add_apply, h3, h1]
        rw [hindLp_apply (s.measurableSet_biUnion fun i _ ↦ hA_meas i)]
        filter_upwards [hleft, indicatorConstLp_coeFn (c := (1 : ℂ))] with θ hl hr
        rw [hl, hr]
        by_cases hmem : ∃ i ∈ s, θ ∈ A i
        · obtain ⟨i₀, hi₀_mem, hi₀_in⟩ := hmem
          have hmem_u : θ ∈ ⋃ b ∈ s, A b := Set.mem_biUnion hi₀_mem hi₀_in
          rw [Set.indicator_of_mem hmem_u, Finset.sum_eq_single i₀]
          · exact Set.indicator_of_mem hi₀_in _
          · intro j _ hji₀
            exact Set.indicator_of_notMem (Set.disjoint_left.mp (hA_disj hji₀.symm) hi₀_in) _
          · intro hnot; exact absurd hi₀_mem hnot
        · push Not at hmem
          have hnmem_u : θ ∉ ⋃ b ∈ s, A b := by simpa using hmem
          rw [Set.indicator_of_notMem hnmem_u]
          exact Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (hmem i hi) _
      have hpos_sum : Summable (fun i : ℕ ↦ max ((Φ (indLp (A i))).re) 0) := by
        refine summable_of_sum_le (c := C_s) (fun i ↦ le_max_right _ _) fun s ↦ ?_
        let s_pos := s.filter (fun i ↦ 0 ≤ (Φ (indLp (A i))).re)
        have hs_eq : ∑ i ∈ s, max ((Φ (indLp (A i))).re) 0 =
            ∑ i ∈ s_pos, (Φ (indLp (A i))).re := by
          rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ 0 ≤ (Φ (indLp (A i))).re)]
          have hzero : ∑ i ∈ s.filter (fun i ↦ ¬0 ≤ (Φ (indLp (A i))).re),
              max ((Φ (indLp (A i))).re) 0 = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            simp only [Finset.mem_filter, not_le] at hi
            exact max_eq_right hi.2.le
          rw [hzero, add_zero]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [s_pos, Finset.mem_filter] at hi
          exact max_eq_left hi.2
        rw [hs_eq]
        have hre_eq : ∑ i ∈ s_pos, (Φ (indLp (A i))).re = (Φ (indLp (⋃ i ∈ s_pos, A i))).re := by
          rw [← hind_biUnion s_pos, map_sum, Complex.re_sum]
        rw [hre_eq]
        calc (Φ (indLp (⋃ i ∈ s_pos, A i))).re
            ≤ ‖Φ (indLp (⋃ i ∈ s_pos, A i))‖ := Complex.re_le_norm _
          _ ≤ ‖Φ‖ * ‖indLp (⋃ i ∈ s_pos, A i)‖ := Φ.le_opNorm _
          _ ≤ C_s := mul_le_mul_of_nonneg_left (hindLp_norm_le _) (norm_nonneg _)
      have hneg_sum : Summable (fun i : ℕ ↦ max (-(Φ (indLp (A i))).re) 0) := by
        refine summable_of_sum_le (c := C_s) (fun i ↦ le_max_right _ _) fun s ↦ ?_
        let s_neg := s.filter (fun i ↦ (Φ (indLp (A i))).re ≤ 0)
        have hs_eq : ∑ i ∈ s, max (-(Φ (indLp (A i))).re) 0 =
            -(∑ i ∈ s_neg, (Φ (indLp (A i))).re) := by
          rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ (Φ (indLp (A i))).re ≤ 0)]
          have hzero : ∑ i ∈ s.filter (fun i ↦ ¬(Φ (indLp (A i))).re ≤ 0),
              max (-(Φ (indLp (A i))).re) 0 = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            simp only [Finset.mem_filter, not_le] at hi
            exact max_eq_right (by linarith)
          rw [hzero, add_zero, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [s_neg, Finset.mem_filter] at hi
          exact max_eq_left (by linarith)
        rw [hs_eq]
        have hre_eq : -(∑ i ∈ s_neg, (Φ (indLp (A i))).re) =
            ((-Φ) (indLp (⋃ i ∈ s_neg, A i))).re := by
          rw [← hind_biUnion s_neg, map_sum, Complex.re_sum]
          simp only [neg_apply, Complex.neg_re, Finset.sum_neg_distrib]
        rw [hre_eq]
        calc ((-Φ) (indLp (⋃ i ∈ s_neg, A i))).re
            ≤ ‖(-Φ) (indLp (⋃ i ∈ s_neg, A i))‖ := Complex.re_le_norm _
          _ = ‖Φ (indLp (⋃ i ∈ s_neg, A i))‖ := by simp
          _ ≤ ‖Φ‖ * ‖indLp (⋃ i ∈ s_neg, A i)‖ := Φ.le_opNorm _
          _ ≤ C_s := mul_le_mul_of_nonneg_left (hindLp_norm_le _) (norm_nonneg _)
      have hdecomp : (fun i : ℕ ↦ (Φ (indLp (A i))).re) =
          fun i : ℕ ↦ max ((Φ (indLp (A i))).re) 0 - max (-(Φ (indLp (A i))).re) 0 := by
        ext i
        rcases le_total 0 ((Φ (indLp (A i))).re) with hge | hle
        · rw [max_eq_left hge, max_eq_right (by linarith), sub_zero]
        · rw [max_eq_right hle, max_eq_left (by linarith), zero_sub, neg_neg]
      rw [hdecomp]
      exact hpos_sum.sub hneg_sum
    exact hsumm.hasSum_iff_tendsto_nat.mpr htend_re
  let s_re : SignedMeasure ℝ :=
    { measureOf' := fun A ↦ (Λ_strong (indLp A)).re
      empty' := by simp [indLp]
      not_measurable' := fun A hA ↦ by simp [indLp, hA]
      m_iUnion' := fun A hA_meas hA_disj ↦ hsum_functional Λ_strong hA_meas hA_disj }
  let s_im : SignedMeasure ℝ :=
    { measureOf' := fun A ↦ (((-Complex.I) • Λ_strong) (indLp A)).re
      empty' := by simp [indLp]
      not_measurable' := fun A hA ↦ by simp [indLp, hA]
      m_iUnion' := fun A hA_meas hA_disj ↦
        hsum_functional ((-Complex.I) • Λ_strong) hA_meas hA_disj }
  have hs_ac_re : s_re ≪ᵥ μ₀.toENNRealVectorMeasure := by
    rw [VectorMeasure.AbsolutelyContinuous]
    intro A hA_zero
    simp only [Measure.toENNRealVectorMeasure_apply] at hA_zero
    by_cases hA : MeasurableSet A
    · have hind_zero : indLp A = 0 := by
        apply Lp.ext
        rw [hindLp_apply hA]
        filter_upwards [indicatorConstLp_coeFn (c := (1 : ℂ)),
          Lp.coeFn_zero ℂ eq μ₀,
          compl_mem_ae_iff.mpr (by simpa [hA] using hA_zero)] with θ h1 h2 h3
        rw [h1, h2, Set.indicator_of_notMem h3, Pi.zero_apply]
      simp [s_re, hind_zero]
    · simp [s_re, indLp, hA]
  have hs_ac_im : s_im ≪ᵥ μ₀.toENNRealVectorMeasure := by
    rw [VectorMeasure.AbsolutelyContinuous]
    intro A hA_zero
    simp only [Measure.toENNRealVectorMeasure_apply] at hA_zero
    by_cases hA : MeasurableSet A
    · have hind_zero : indLp A = 0 := by
        apply Lp.ext
        rw [hindLp_apply hA]
        filter_upwards [indicatorConstLp_coeFn (c := (1 : ℂ)),
          Lp.coeFn_zero ℂ eq μ₀,
          compl_mem_ae_iff.mpr (by simpa [hA] using hA_zero)] with θ h1 h2 h3
        rw [h1, h2, Set.indicator_of_notMem h3, Pi.zero_apply]
      simp [s_im, hind_zero]
    · simp [s_im, indLp, hA]
  let f_raw : ℝ → ℂ := fun θ ↦ (s_re.rnDeriv μ₀ θ : ℂ) + (s_im.rnDeriv μ₀ θ : ℂ) * Complex.I
  have hf_raw_meas : Measurable f_raw := by
    unfold f_raw
    fun_prop
  have hf_raw_int : Integrable f_raw μ₀ :=
    (SignedMeasure.integrable_rnDeriv s_re μ₀).ofReal.add
      ((SignedMeasure.integrable_rnDeriv s_im μ₀).ofReal.mul_const Complex.I)
  have hΛ_ind : ∀ {A : Set ℝ} (hA : MeasurableSet A),
      Λ_strong (indLp A) = ∫ θ : ℝ in A, f_raw θ ∂μ₀ := by
    intro A hA
    have hre_rn := SignedMeasure.withDensityᵥ_rnDeriv_eq s_re μ₀ hs_ac_re
    have him_rn := SignedMeasure.withDensityᵥ_rnDeriv_eq s_im μ₀ hs_ac_im
    have h1 := congrArg (fun v : SignedMeasure ℝ ↦ v A) hre_rn
    have h2 := congrArg (fun v : SignedMeasure ℝ ↦ v A) him_rn
    rw [withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv s_re μ₀) hA] at h1
    rw [withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv s_im μ₀) hA] at h2
    have hsplit : ∫ θ : ℝ in A, f_raw θ ∂μ₀ =
        ((∫ θ : ℝ in A, s_re.rnDeriv μ₀ θ ∂μ₀ : ℝ) : ℂ) +
          ((∫ θ : ℝ in A, s_im.rnDeriv μ₀ θ ∂μ₀ : ℝ) : ℂ) * Complex.I := by
      have hre_intA : Integrable (fun θ : ℝ ↦ (s_re.rnDeriv μ₀ θ : ℂ)) (μ₀.restrict A) :=
        (SignedMeasure.integrable_rnDeriv s_re μ₀).ofReal.restrict
      have him_intA : Integrable (fun θ : ℝ ↦ (s_im.rnDeriv μ₀ θ : ℂ) * Complex.I)
          (μ₀.restrict A) :=
        ((SignedMeasure.integrable_rnDeriv s_im μ₀).ofReal.mul_const Complex.I).restrict
      dsimp only [f_raw]
      rw [MeasureTheory.integral_add hre_intA him_intA, MeasureTheory.integral_mul_const]
      have hre_comm := Complex.ofRealCLM.integral_comp_comm
        ((SignedMeasure.integrable_rnDeriv s_re μ₀).restrict (s := A))
      have him_comm := Complex.ofRealCLM.integral_comp_comm
        ((SignedMeasure.integrable_rnDeriv s_im μ₀).restrict (s := A))
      simp only [Complex.ofRealCLM_apply] at hre_comm him_comm
      rw [hre_comm, him_comm]
    rw [hsplit, h1, h2]
    apply Complex.ext <;> simp [s_re, s_im]
  have hΛ_simple : ∀ (s : SimpleFunc ℝ ℂ) (hs_mem : MemLp s eq μ₀),
      Λ_strong (hs_mem.toLp s) = ∫ θ : ℝ, f_raw θ * s θ ∂μ₀ := by
    intro s hs_mem
    induction s using SimpleFunc.induction with
    | @const c A hA =>
      let sp : SimpleFunc ℝ ℂ :=
        SimpleFunc.piecewise A hA (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)
      have hlp_eq : hs_mem.toLp sp = c • indLp A := by
        apply Lp.ext
        rw [hindLp_apply hA]
        filter_upwards [hs_mem.coeFn_toLp,
          Lp.coeFn_smul c (indicatorConstLp eq hA (measure_ne_top μ₀ A) (1 : ℂ)),
          indicatorConstLp_coeFn (c := (1 : ℂ))] with θ h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3]
        by_cases hθ : θ ∈ A <;> simp [SimpleFunc.coe_piecewise, Set.piecewise, hθ]
      rw [hlp_eq, map_smul, hΛ_ind hA, smul_eq_mul]
      have hcongr_rhs : (fun θ : ℝ ↦ f_raw θ * sp θ) =
          A.indicator (fun θ : ℝ ↦ c * f_raw θ) := by
        ext θ
        dsimp only [sp]
        simp only [SimpleFunc.coe_piecewise, Set.piecewise, SimpleFunc.const_apply]
        by_cases hθ : θ ∈ A
        · simp only [Set.indicator_of_mem hθ]
          split_ifs
          ring
        · simp only [Set.indicator_of_notMem hθ]
          split_ifs
          ring
      rw [hcongr_rhs, MeasureTheory.integral_indicator hA, MeasureTheory.integral_const_mul]
    | @add s₁ s₂ _ ih₁ ih₂ =>
      have hs₁_bdd : ∀ θ : ℝ, ‖s₁ θ‖ ≤ ∑ c ∈ s₁.range, ‖c‖ := fun θ ↦
        Finset.single_le_sum (f := fun c : ℂ ↦ ‖c‖) (fun _ _ ↦ norm_nonneg _)
          (s₁.mem_range_self θ)
      have hs₂_bdd : ∀ θ : ℝ, ‖s₂ θ‖ ≤ ∑ c ∈ s₂.range, ‖c‖ := fun θ ↦
        Finset.single_le_sum (f := fun c : ℂ ↦ ‖c‖) (fun _ _ ↦ norm_nonneg _)
          (s₂.mem_range_self θ)
      have hs₁_mem : MemLp s₁ eq μ₀ :=
        (memLp_top_of_bound s₁.aestronglyMeasurable (∑ c ∈ s₁.range, ‖c‖)
          (ae_of_all _ hs₁_bdd)).mono_exponent le_top
      have hs₂_mem : MemLp s₂ eq μ₀ :=
        (memLp_top_of_bound s₂.aestronglyMeasurable (∑ c ∈ s₂.range, ‖c‖)
          (ae_of_all _ hs₂_bdd)).mono_exponent le_top
      have hlp_add : hs_mem.toLp (s₁ + s₂) = hs₁_mem.toLp s₁ + hs₂_mem.toLp s₂ := by
        apply Lp.ext
        filter_upwards [hs_mem.coeFn_toLp, Lp.coeFn_add (hs₁_mem.toLp s₁) (hs₂_mem.toLp s₂),
          hs₁_mem.coeFn_toLp, hs₂_mem.coeFn_toLp] with θ h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, FunLike.coe_add, Pi.add_apply]
      rw [hlp_add, map_add, ih₁ hs₁_mem, ih₂ hs₂_mem]
      have hmul_add : (fun θ : ℝ ↦ f_raw θ * (s₁ + s₂) θ) =
          fun θ : ℝ ↦ f_raw θ * s₁ θ + f_raw θ * s₂ θ := by
        ext θ; simp [mul_add]
      have hint1 : Integrable (fun θ : ℝ ↦ f_raw θ * s₁ θ) μ₀ :=
        (hf_raw_int.bdd_mul s₁.aestronglyMeasurable
          (ae_of_all _ hs₁_bdd)).congr (ae_of_all _ fun θ ↦ mul_comm _ _)
      have hint2 : Integrable (fun θ : ℝ ↦ f_raw θ * s₂ θ) μ₀ :=
        (hf_raw_int.bdd_mul s₂.aestronglyMeasurable
          (ae_of_all _ hs₂_bdd)).congr (ae_of_all _ fun θ ↦ mul_comm _ _)
      rw [hmul_add, MeasureTheory.integral_add hint1 hint2]
  have hΛ_bdd : ∀ {g : ℝ → ℂ} (hg_meas : Measurable g) {C_g : ℝ}
      (hg_bdd : ∀ θ : ℝ, ‖g θ‖ ≤ C_g),
      ∃ hg_mem : MemLp g eq μ₀, Λ_strong (hg_mem.toLp g) = ∫ θ : ℝ, f_raw θ * g θ ∂μ₀ := by
    intro g hg_meas C_g hg_bdd
    have hCg_nn : 0 ≤ C_g := (norm_nonneg (g 0)).trans (hg_bdd 0)
    have hg_mem : MemLp g eq μ₀ :=
      (memLp_top_of_bound hg_meas.aestronglyMeasurable C_g
        (ae_of_all _ hg_bdd)).mono_exponent le_top
    refine ⟨hg_mem, ?_⟩
    let s_seq : ℕ → SimpleFunc ℝ ℂ := SimpleFunc.approxOn g hg_meas Set.univ 0 (Set.mem_univ 0)
    have hs_bound_ae : ∀ k : ℕ, ∀ᵐ θ : ℝ ∂μ₀, ‖(s_seq k : ℝ → ℂ) θ‖ ≤ 2 * C_g := fun k ↦
      ae_of_all _ fun θ ↦
        (SimpleFunc.norm_approxOn_zero_le hg_meas (Set.mem_univ 0) θ k).trans
          ((add_le_add (hg_bdd θ) (hg_bdd θ)).trans (by linarith))
    have hs_mem : ∀ k : ℕ, MemLp (s_seq k) eq μ₀ := fun k ↦
      (memLp_top_of_bound (s_seq k).aestronglyMeasurable (2 * C_g) (hs_bound_ae k)).mono_exponent
        le_top
    have hs_tend_ae : ∀ᵐ θ : ℝ ∂μ₀,
        Tendsto (fun k : ℕ ↦ (s_seq k : ℝ → ℂ) θ) atTop (𝓝 (g θ)) :=
      ae_of_all _ fun θ ↦ SimpleFunc.tendsto_approxOn hg_meas (Set.mem_univ 0) (by simp)
    have hLp_tend : Tendsto (fun k : ℕ ↦ (hs_mem k).toLp (s_seq k)) atTop (𝓝 (hg_mem.toLp g)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnorm_eq : ∀ k : ℕ, ‖(hs_mem k).toLp (s_seq k) - hg_mem.toLp g‖ =
          (∫ θ : ℝ, ‖(s_seq k : ℝ → ℂ) θ - g θ‖ ^ q ∂μ₀) ^ (1 / q) := by
        intro k
        have hdiff_eq : (hs_mem k).toLp (s_seq k) - hg_mem.toLp g =
            ((hs_mem k).sub hg_mem).toLp ((s_seq k : ℝ → ℂ) - g) := by
          apply Lp.ext
          filter_upwards [Lp.coeFn_sub ((hs_mem k).toLp (s_seq k)) (hg_mem.toLp g),
            (hs_mem k).coeFn_toLp, hg_mem.coeFn_toLp,
            ((hs_mem k).sub hg_mem).coeFn_toLp] with θ h1 h2 h3 h4
          rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply]
        rw [hdiff_eq, hLp_norm_eq hq0 ((hs_mem k).sub hg_mem)]
        simp only [Pi.sub_apply]
      simp_rw [hnorm_eq]
      have hint_zero : Tendsto (fun k : ℕ ↦ ∫ θ : ℝ, ‖(s_seq k : ℝ → ℂ) θ - g θ‖ ^ q ∂μ₀)
          atTop (𝓝 0) := by
        have hzero_eq : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂μ₀ := by simp
        rw [hzero_eq]
        refine MeasureTheory.tendsto_integral_of_dominated_convergence
          (fun _ : ℝ ↦ (3 * C_g) ^ q)
          (fun k ↦ (((s_seq k).measurable.sub hg_meas).norm.pow_const q).aestronglyMeasurable)
          (integrable_const ((3 * C_g) ^ q)) (fun k ↦ ?_) ?_
        · filter_upwards [hs_bound_ae k] with θ hθ
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          refine Real.rpow_le_rpow (norm_nonneg _) ?_ hq0.le
          calc ‖(s_seq k : ℝ → ℂ) θ - g θ‖
              ≤ ‖(s_seq k : ℝ → ℂ) θ‖ + ‖g θ‖ := norm_sub_le _ _
            _ ≤ 2 * C_g + C_g := add_le_add hθ (hg_bdd θ)
            _ = 3 * C_g := by ring
        · filter_upwards [hs_tend_ae] with θ hθ
          have hsub0 : Tendsto (fun k : ℕ ↦ ‖(s_seq k : ℝ → ℂ) θ - g θ‖ ^ q) atTop
              (𝓝 (‖g θ - g θ‖ ^ q)) :=
            ((hθ.sub tendsto_const_nhds).norm).rpow_const (Or.inr hq0.le)
          simpa [Real.zero_rpow hq0.ne'] using hsub0
      have hpow0 : Tendsto (fun k : ℕ ↦
          (∫ θ : ℝ, ‖(s_seq k : ℝ → ℂ) θ - g θ‖ ^ q ∂μ₀) ^ (1 / q)) atTop
          (𝓝 ((0 : ℝ) ^ (1 / q))) :=
        hint_zero.rpow_const (Or.inr (one_div_nonneg.mpr hq0.le))
      have hzero_pow : (0 : ℝ) ^ (1 / q) = 0 := Real.zero_rpow (one_div_ne_zero hq0.ne')
      rwa [hzero_pow] at hpow0
    have hlim_lhs : Tendsto (fun k : ℕ ↦ Λ_strong ((hs_mem k).toLp (s_seq k)))
        atTop (𝓝 (Λ_strong (hg_mem.toLp g))) :=
      Λ_strong.continuous.continuousAt.tendsto.comp hLp_tend
    have hlim_rhs : Tendsto (fun k : ℕ ↦ ∫ θ : ℝ, f_raw θ * (s_seq k : ℝ → ℂ) θ ∂μ₀)
        atTop (𝓝 (∫ θ : ℝ, f_raw θ * g θ ∂μ₀)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun θ : ℝ ↦ ‖f_raw θ‖ * (2 * C_g))
        (fun k ↦ (hf_raw_meas.mul (s_seq k).measurable).aestronglyMeasurable)
        (hf_raw_int.norm.mul_const (2 * C_g))
        (fun k ↦ ?_) ?_
      · filter_upwards [hs_bound_ae k] with θ hθ
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left hθ (norm_nonneg _)
      · filter_upwards [hs_tend_ae] with θ hθ
        exact tendsto_const_nhds.mul hθ
    have h_eq_seq : (fun k : ℕ ↦ Λ_strong ((hs_mem k).toLp (s_seq k))) =
        fun k : ℕ ↦ ∫ θ : ℝ, f_raw θ * (s_seq k : ℝ → ℂ) θ ∂μ₀ := by
      ext k
      exact hΛ_simple (s_seq k) (hs_mem k)
    rw [h_eq_seq] at hlim_lhs
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  -- Truncation duality bound: `‖f_raw‖_{L^p(μ₀)} ≤ ‖Λ_strong‖`
  have hf_raw_lp_bound :
      MemLp f_raw ep μ₀ ∧ ∫ θ : ℝ, ‖f_raw θ‖ ^ p ∂μ₀ ≤ ‖Λ_strong‖ ^ p := by
    let f_N : ℕ → ℝ → ℂ := fun N θ ↦ if ‖f_raw θ‖ ≤ (N + 1 : ℝ) then f_raw θ else 0
    have hfN_meas : ∀ N : ℕ, Measurable (f_N N) := fun N ↦
      Measurable.ite (measurableSet_le hf_raw_meas.norm measurable_const)
        hf_raw_meas measurable_const
    have hfN_bound : ∀ N : ℕ, ∀ θ : ℝ, ‖f_N N θ‖ ≤ (N + 1 : ℝ) := by
      intro N θ
      dsimp only [f_N]
      split_ifs with h
      · exact h
      · rw [norm_zero]; positivity
    have hfN_step : ∀ N : ℕ, ∫ θ : ℝ, ‖f_N N θ‖ ^ p ∂μ₀ ≤ ‖Λ_strong‖ ^ p := by
      intro N
      let g_N : ℝ → ℂ := fun θ ↦
        if f_N N θ = 0 then 0 else ((‖f_N N θ‖ ^ (p - 2) : ℝ) : ℂ) * star (f_N N θ)
      have hgN_meas : Measurable g_N := by
        unfold g_N
        exact Measurable.ite (measurableSet_eq_fun (hfN_meas N) measurable_const)
          measurable_const
          ((Complex.continuous_ofReal.measurable.comp
            ((hfN_meas N).norm.pow_const _)).mul (continuous_star.measurable.comp (hfN_meas N)))
      have hgN_norm : ∀ θ : ℝ, ‖g_N θ‖ = ‖f_N N θ‖ ^ (p - 1) := by
        intro θ
        dsimp only [g_N]
        split_ifs with h0
        · simp [h0, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
        · have hpos : 0 < ‖f_N N θ‖ := norm_pos_iff.mpr h0
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
            norm_star]
          conv_lhs => rhs; rw [← Real.rpow_one ‖f_N N θ‖]
          rw [← Real.rpow_add hpos]
          congr 1; ring
      have hgN_bdd : ∀ θ : ℝ, ‖g_N θ‖ ≤ (N + 1 : ℝ) ^ (p - 1) := by
        intro θ
        rw [hgN_norm]
        exact Real.rpow_le_rpow (norm_nonneg _) (hfN_bound N θ) (by linarith)
      obtain ⟨hgN_mem, hΛ_gN⟩ := hΛ_bdd hgN_meas hgN_bdd
      have hprod_eq : ∀ θ : ℝ, f_raw θ * g_N θ = ((‖f_N N θ‖ ^ p : ℝ) : ℂ) := by
        intro θ
        dsimp only [g_N, f_N]
        split_ifs with hle h0
        · simp [h0, Real.zero_rpow hp0.ne']
        · have hpos : 0 < ‖f_raw θ‖ := norm_pos_iff.mpr h0
          calc f_raw θ * (((‖f_raw θ‖ ^ (p - 2) : ℝ) : ℂ) * star (f_raw θ))
              = ((‖f_raw θ‖ ^ (p - 2) : ℝ) : ℂ) * (f_raw θ * star (f_raw θ)) := by ring
            _ = ((‖f_raw θ‖ ^ (p - 2) : ℝ) : ℂ) * ((‖f_raw θ‖ ^ (2 : ℕ) : ℝ) : ℂ) := by
                rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                  Complex.ofReal_pow]
            _ = ((‖f_raw θ‖ ^ (p - 2) * ‖f_raw θ‖ ^ (2 : ℕ) : ℝ) : ℂ) := by
                rw [← Complex.ofReal_mul]
            _ = ((‖f_raw θ‖ ^ p : ℝ) : ℂ) := by
                congr 1
                rw [← Real.rpow_natCast ‖f_raw θ‖ 2, ← Real.rpow_add hpos]
                congr 1; push_cast; ring
        · simp [Real.zero_rpow hp0.ne']
        · simp [Real.zero_rpow hp0.ne']
      simp_rw [hprod_eq] at hΛ_gN
      have hint_fN_eq : ∫ θ : ℝ, ‖f_N N θ‖ ^ p ∂μ₀ = (Λ_strong (hgN_mem.toLp g_N)).re := by
        have hint_N : Integrable (fun θ : ℝ ↦ ((‖f_N N θ‖ ^ p : ℝ) : ℂ)) μ₀ :=
          (Integrable.of_bound (hfN_meas N |>.norm.pow_const p).aestronglyMeasurable
            ((N + 1 : ℝ) ^ p) (ae_of_all _ fun θ ↦ by
              rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
              exact Real.rpow_le_rpow (norm_nonneg _) (hfN_bound N θ) hp0.le)).ofReal
        rw [hΛ_gN]
        have hcomm := (Complex.reCLM.integral_comp_comm hint_N).symm
        simp only [Complex.reCLM_apply, Complex.ofReal_re] at hcomm
        exact hcomm.symm
      have hI_nn : 0 ≤ ∫ θ : ℝ, ‖f_N N θ‖ ^ p ∂μ₀ :=
        MeasureTheory.integral_nonneg fun θ ↦ Real.rpow_nonneg (norm_nonneg _) _
      rcases eq_or_lt_of_le hI_nn with h0 | hI_pos
      · rw [← h0]; positivity
      · have hgN_norm_eq : ‖hgN_mem.toLp g_N‖ = (∫ θ : ℝ, ‖f_N N θ‖ ^ p ∂μ₀) ^ (1 / q) := by
          rw [hLp_norm_eq hq0 hgN_mem]
          congr 1
          refine MeasureTheory.integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
          dsimp only
          rw [hgN_norm, ← Real.rpow_mul (norm_nonneg _)]
          congr 1
          have hqp : (p - 1) * q = p := by
            dsimp only [q]
            field_simp [show p - 1 ≠ 0 by linarith]
          exact hqp
        have hle1 : ∫ θ : ℝ, ‖f_N N θ‖ ^ p ∂μ₀ ≤
            ‖Λ_strong‖ * (∫ θ : ℝ, ‖f_N N θ‖ ^ p ∂μ₀) ^ (1 / q) := by
          calc ∫ θ : ℝ, ‖f_N N θ‖ ^ p ∂μ₀
              = (Λ_strong (hgN_mem.toLp g_N)).re := hint_fN_eq
            _ ≤ ‖Λ_strong (hgN_mem.toLp g_N)‖ := Complex.re_le_norm _
            _ ≤ ‖Λ_strong‖ * ‖hgN_mem.toLp g_N‖ := Λ_strong.le_opNorm _
            _ = ‖Λ_strong‖ * (∫ θ : ℝ, ‖f_N N θ‖ ^ p ∂μ₀) ^ (1 / q) := by rw [hgN_norm_eq]
        have hΛ_pos : 0 < ‖Λ_strong‖ := by
          by_contra hle0
          push Not at hle0
          have h0_eq : ‖Λ_strong‖ = 0 := le_antisymm hle0 (norm_nonneg _)
          rw [h0_eq, zero_mul] at hle1
          linarith
        have hdiv : (∫ θ : ℝ, ‖f_N N θ‖ ^ p ∂μ₀) ^ (1 / p) ≤ ‖Λ_strong‖ := by
          have hrpow_pos : 0 < (∫ θ : ℝ, ‖f_N N θ‖ ^ p ∂μ₀) ^ (1 / q) :=
            Real.rpow_pos_of_pos hI_pos _
          have h1 : (∫ θ : ℝ, ‖f_N N θ‖ ^ p ∂μ₀) *
              ((∫ θ : ℝ, ‖f_N N θ‖ ^ p ∂μ₀) ^ (1 / q))⁻¹ ≤ ‖Λ_strong‖ := by
            rw [mul_inv_le_iff₀ hrpow_pos]
            linarith
          have hexp_eq : (∫ θ : ℝ, ‖f_N N θ‖ ^ p ∂μ₀) *
              ((∫ θ : ℝ, ‖f_N N θ‖ ^ p ∂μ₀) ^ (1 / q))⁻¹ =
              (∫ θ : ℝ, ‖f_N N θ‖ ^ p ∂μ₀) ^ (1 / p) := by
            conv_lhs => lhs; rw [← Real.rpow_one (∫ θ : ℝ, ‖f_N N θ‖ ^ p ∂μ₀)]
            rw [← Real.rpow_neg hI_nn, ← Real.rpow_add hI_pos]
            congr 1
            have hconj := hpq.inv_add_inv_eq_one
            simp only [one_div]
            linarith
          rwa [hexp_eq] at h1
        have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hI_nn _) hdiv hp0.le
        rwa [← Real.rpow_mul hI_nn, one_div_mul_cancel hp0.ne', Real.rpow_one] at h2
    -- Pass `N → ∞` by Monotone Convergence
    let Φ_N : ℕ → ℝ → ℝ≥0∞ := fun N θ ↦ ENNReal.ofReal (‖f_N N θ‖ ^ p)
    have hΦ_meas : ∀ N : ℕ, Measurable (Φ_N N) := fun N ↦
      ENNReal.measurable_ofReal.comp ((hfN_meas N).norm.pow_const p)
    have hΦ_mono : Monotone Φ_N := by
      intro m n hmn θ
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le)
      dsimp only [f_N]
      split_ifs with hm hn hn
      · exact le_rfl
      · exfalso; apply hn
        have : (m + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hmn 1
        linarith
      · rw [norm_zero]; exact norm_nonneg _
      · exact le_rfl
    have hΦ_lim : ∀ θ : ℝ, Tendsto (fun N : ℕ ↦ Φ_N N θ) atTop
        (𝓝 (ENNReal.ofReal (‖f_raw θ‖ ^ p))) := by
      intro θ
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ‖f_raw θ‖
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
      dsimp only [Φ_N, f_N]
      have hle : ‖f_raw θ‖ ≤ (N + 1 : ℝ) := by
        have : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
        linarith
      simp [hle]
    have hlim_lint := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone (μ := μ₀)
      (fun N ↦ (hΦ_meas N).aemeasurable)
      (Eventually.of_forall fun θ m n hmn ↦ hΦ_mono hmn θ)
      (ae_of_all _ hΦ_lim)
    have hlint_le : ∀ N : ℕ, ∫⁻ θ : ℝ, Φ_N N θ ∂μ₀ ≤ ENNReal.ofReal (‖Λ_strong‖ ^ p) := by
      intro N
      have hint_N : Integrable (fun θ : ℝ ↦ ‖f_N N θ‖ ^ p) μ₀ :=
        Integrable.of_bound ((hfN_meas N).norm.pow_const p).aestronglyMeasurable ((N + 1 : ℝ) ^ p)
          (ae_of_all _ fun θ ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            exact Real.rpow_le_rpow (norm_nonneg _) (hfN_bound N θ) hp0.le)
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_N
        (ae_of_all _ fun θ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      exact ENNReal.ofReal_le_ofReal (hfN_step N)
    have hlint_raw : ∫⁻ θ : ℝ, ENNReal.ofReal (‖f_raw θ‖ ^ p) ∂μ₀ ≤
        ENNReal.ofReal (‖Λ_strong‖ ^ p) :=
      le_of_tendsto hlim_lint (Eventually.of_forall hlint_le)
    have hmem_ep : MemLp f_raw ep μ₀ := by
      dsimp only [MemLp]
      rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal
        (ENNReal.ofReal_pos.mpr hp0).ne' hep_ne_top hf_raw_meas.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofReal hp0.le, one_div]
      have hcongr_enorm : (fun θ : ℝ ↦ ‖f_raw θ‖ₑ ^ p) =
          fun θ : ℝ ↦ ENNReal.ofReal (‖f_raw θ‖ ^ p) := by
        ext θ
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      rw [hcongr_enorm]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (lt_of_le_of_lt hlint_raw ENNReal.ofReal_lt_top).ne
    refine ⟨hmem_ep, ?_⟩
    have hint_raw_p : Integrable (fun θ : ℝ ↦ ‖f_raw θ‖ ^ p) μ₀ := by
      simpa only [ep, ENNReal.toReal_ofReal hp0.le] using
        hmem_ep.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' hep_ne_top
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_raw_p
        (ae_of_all _ fun θ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact hlint_raw
  obtain ⟨hf_raw_ep, hf_raw_bound⟩ := hf_raw_lp_bound
  -- Lift `f_raw` to `f : ℂ → ℂ` on the unit circle via `Complex.arg`
  let f : ℂ → ℂ := fun ζ ↦
    f_raw (if Complex.arg ζ ≤ 0 then Complex.arg ζ + 2 * π else Complex.arg ζ)
  have hf_meas : Measurable (fun θ : ℝ ↦ f (circleMap 0 1 θ)) := by
    unfold f
    refine hf_raw_meas.comp (Measurable.ite (measurableSet_le ?_ measurable_const) ?_ ?_)
    · exact Complex.measurable_arg.comp (continuous_circleMap 0 1).measurable
    · exact (Complex.measurable_arg.comp (continuous_circleMap 0 1).measurable).add measurable_const
    · exact Complex.measurable_arg.comp (continuous_circleMap 0 1).measurable
  have hf_ae_eq : (fun θ : ℝ ↦ f (circleMap 0 1 θ)) =ᵐ[μ₀] f_raw := by
    have hnull : volume ({π, 2 * π} : Set ℝ) = 0 :=
      (Set.toFinite ({π, 2 * π} : Set ℝ)).measure_zero volume
    have hae_ne : ∀ᵐ θ : ℝ, θ ∉ ({π, 2 * π} : Set ℝ) := compl_mem_ae_iff.mpr hnull
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    filter_upwards [hae_ne] with θ hne hθ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    dsimp only [f]
    rcases lt_or_gt_of_ne hne.1 with hlt_pi | hgt_pi
    · have harg : Complex.arg (circleMap 0 1 θ) = θ := by
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.arg_exp_mul_I]
        exact (toIocMod_eq_self two_pi_pos).mpr
          ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hlt_pi]⟩
      rw [harg]
      split_ifs with h_if
      · linarith [hθ.1]
      · rfl
    · have hcmap : circleMap 0 1 θ = Complex.exp (((θ - 2 * π : ℝ) : ℂ) * Complex.I) := by
        have ha : ((θ - 2 * π : ℝ) : ℂ) * Complex.I =
            (θ : ℂ) * Complex.I - 2 * (π : ℂ) * Complex.I := by push_cast; ring
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, ha, Complex.exp_sub,
          Complex.exp_two_pi_mul_I, div_one]
      have harg : Complex.arg (circleMap 0 1 θ) = θ - 2 * π := by
        rw [hcmap, Complex.arg_exp_mul_I]
        exact (toIocMod_eq_self two_pi_pos).mpr
          ⟨by linarith [hgt_pi], by linarith [hθ.2, Real.pi_pos]⟩
      have hlt2pi : θ < 2 * π := lt_of_le_of_ne hθ.2 hne.2
      rw [harg]
      split_ifs with h_if
      · congr 1; ring
      · linarith
  have hf_ci : CircleIntegrable f 0 1 := by
    rw [CircleIntegrable, intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    exact hf_raw_int.congr hf_ae_eq.symm
  have hf_lp : IntegrableOn (fun θ : ℝ ↦ ‖f (circleMap 0 1 θ)‖ ^ p) (Ioc 0 (2 * π)) volume := by
    have h1 : Integrable (fun θ : ℝ ↦ ‖f_raw θ‖ ^ p) μ₀ := by
      simpa only [ep, ENNReal.toReal_ofReal hp0.le] using
        hf_raw_ep.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' hep_ne_top
    exact h1.congr (by filter_upwards [hf_ae_eq] with θ hθ; rw [hθ])
  -- Identify `u = P_α[f]` on `unitDisk` via radial Fourier coefficients along `r (ψ k) → 1⁻`
  have hu_eq : EqOn u (alphaPoissonIntegral α f) unitDisk := by
    let w : ℂ → ℂ := fun z ↦ u z - alphaPoissonIntegral α f z
    have hPf_harm := isAlphaHarmonic_alphaPoissonIntegral α hf_ci
    have hw_harm : IsAlphaHarmonic α w := by
      refine ⟨hu_harm.1.sub hPf_harm.1, fun z hz ↦ ?_⟩
      have hu_at : ContDiffAt ℝ 2 u z := hu_harm.1.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
      have hP_at : ContDiffAt ℝ 2 (alphaPoissonIntegral α f) z :=
        hPf_harm.1.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
      have hfd_sub : fderiv ℝ w z = fderiv ℝ u z - fderiv ℝ (alphaPoissonIntegral α f) z :=
        fderiv_sub (hu_at.differentiableAt two_ne_zero) (hP_at.differentiableAt two_ne_zero)
      have hlap_sub : Laplacian.laplacian w z =
          Laplacian.laplacian u z - Laplacian.laplacian (alphaPoissonIntegral α f) z :=
        hu_at.laplacian_sub hP_at
      have hop_eq : alphaOperator α w z =
          alphaOperator α u z - alphaOperator α (alphaPoissonIntegral α f) z := by
        dsimp only [w]
        rw [alphaOperator_def, alphaOperator_def, alphaOperator_def, hfd_sub, hlap_sub, sub_apply]
        ring
      rw [hop_eq, hu_harm.2 z hz, hPf_harm.2 z hz, sub_self]
    have hw_cont : ContinuousOn w unitDisk := hw_harm.1.continuousOn
    have hcm_ne : ∀ t : ℝ, circleMap 0 1 t ≠ 0 := fun t ↦ by
      rw [← norm_ne_zero_iff, norm_circleMap_zero]
      exact abs_ne_zero.mpr one_ne_zero
    have hrad_w_zero : ∀ (k : ℤ) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 → radialFourierCoeff w k s = 0 := by
      intro k s hs
      obtain ⟨C_k, hC_k⟩ := radialFourierCoeff_eq_mul_alphaRadialBasis hα hw_harm k
      let gk_fn : ℝ → ℂ := fun θ ↦ (((2 * π)⁻¹ : ℝ) : ℂ) * (circleMap 0 1 θ) ^ (-k)
      have hgk_bdd : ∀ θ : ℝ, ‖gk_fn θ‖ ≤ (2 * π)⁻¹ := by
        intro θ
        dsimp only [gk_fn]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_zpow,
          norm_circleMap_zero, abs_one, one_zpow, mul_one]
      obtain ⟨hgk_mem, hΛ_gk⟩ := hΛ_bdd (by
        unfold gk_fn
        refine continuous_const.measurable.mul ?_
        exact ((continuous_circleMap 0 1).zpow₀ (-k)
          fun t ↦ Or.inl (hcm_ne t)).measurable) hgk_bdd
      have hlim_u : Tendsto (fun m : ℕ ↦ radialFourierCoeff u k (r (ψ m))) atTop
          (𝓝 (circleAverage (fun ζ ↦ f ζ * ζ ^ (-k)) 0 1)) := by
        have heval := (WeakDual.eval_continuous (hgk_mem.toLp gk_fn)).continuousAt.tendsto.comp
          hψ_tend
        have heq_m : ∀ m : ℕ,
            (Λ (ψ m)) (hgk_mem.toLp gk_fn) = radialFourierCoeff u k (r (ψ m)) := by
          intro m
          dsimp only [Λ]
          rw [StrongDual.toWeakDual_apply, B.lpPairing_eq_integral,
            radialFourierCoeff_def, circleAverage_def, Complex.real_smul,
            intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
            ← MeasureTheory.integral_const_mul]
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards [(hv_mem (ψ m)).coeFn_toLp, hgk_mem.coeFn_toLp] with θ h1 h2
          dsimp only [B, ContinuousLinearMap.mul_apply', gk_fn]
          rw [h1, h2]
          ring
        have hlim_val : Λ_lim (hgk_mem.toLp gk_fn) =
            circleAverage (fun ζ ↦ f ζ * ζ ^ (-k)) 0 1 := by
          have h1 : Λ_lim (hgk_mem.toLp gk_fn) = Λ_strong (hgk_mem.toLp gk_fn) := rfl
          rw [h1, hΛ_gk, circleAverage_def, Complex.real_smul,
            intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
            ← MeasureTheory.integral_const_mul]
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards [hf_ae_eq] with θ hθ
          dsimp only [gk_fn]
          rw [hθ]
          ring
        rw [hlim_val] at heval
        exact heval.congr fun m ↦ heq_m m
      have hlim_P : Tendsto (fun m : ℕ ↦ radialFourierCoeff (alphaPoissonIntegral α f) k (r (ψ m)))
          atTop (𝓝 (circleAverage (fun ζ ↦ f ζ * ζ ^ (-k)) 0 1)) :=
        (tendsto_radialFourierCoeff_alphaPoissonIntegral hα hf_ci k).comp
          (hr_tend.comp hψ_mono.tendsto_atTop)
      have hlim_w : Tendsto (fun m : ℕ ↦ radialFourierCoeff w k (r (ψ m))) atTop (𝓝 0) := by
        have hsub_eq : (fun m : ℕ ↦ radialFourierCoeff w k (r (ψ m))) =
            fun m : ℕ ↦ radialFourierCoeff u k (r (ψ m)) -
              radialFourierCoeff (alphaPoissonIntegral α f) k (r (ψ m)) := by
          ext m
          dsimp only [w]
          rw [radialFourierCoeff_def, radialFourierCoeff_def, radialFourierCoeff_def,
            circleAverage_def, circleAverage_def, circleAverage_def, Complex.real_smul,
            Complex.real_smul, Complex.real_smul, ← mul_sub,
            ← intervalIntegral.integral_sub
              (Continuous.intervalIntegrable (by
                have hc : ContinuousOn u (Metric.closedBall (0 : ℂ) (r (ψ m))) :=
                  hu_cont_disk.mono (Metric.closedBall_subset_ball (hr_mem (ψ m)).2)
                exact (hc.comp_continuous (continuous_const.mul (continuous_circleMap 0 1))
                  (fun θ ↦ by
                    rw [Metric.mem_closedBall, dist_zero_right, Pi.mul_apply, norm_mul,
                      Complex.norm_real, Real.norm_of_nonneg (hr_mem (ψ m)).1.le,
                      norm_circleMap_zero, abs_one, mul_one])).mul
                  ((continuous_circleMap 0 1).zpow₀ (-k) fun t ↦ Or.inl (hcm_ne t))) _ _)
              (Continuous.intervalIntegrable (by
                have hc : ContinuousOn (alphaPoissonIntegral α f)
                    (Metric.closedBall (0 : ℂ) (r (ψ m))) :=
                  hPf_harm.1.continuousOn.mono
                    (Metric.closedBall_subset_ball (hr_mem (ψ m)).2)
                exact (hc.comp_continuous (continuous_const.mul (continuous_circleMap 0 1))
                  (fun θ ↦ by
                    rw [Metric.mem_closedBall, dist_zero_right, Pi.mul_apply, norm_mul,
                      Complex.norm_real, Real.norm_of_nonneg (hr_mem (ψ m)).1.le,
                      norm_circleMap_zero, abs_one, mul_one])).mul
                  ((continuous_circleMap 0 1).zpow₀ (-k) fun t ↦ Or.inl (hcm_ne t))) _ _)]
          congr 1
          refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          ring
        rw [hsub_eq]
        simpa using hlim_u.sub hlim_P
      set n : ℕ := k.natAbs
      let L : ℝ := Real.Gamma ((n : ℝ) + 1) * Real.Gamma (1 + α) /
        (Real.Gamma ((n : ℝ) + 1 + α / 2) * Real.Gamma (1 + α / 2))
      have hL_pos : 0 < L := by
        dsimp only [L]
        exact div_pos
          (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by linarith)))
          (mul_pos (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
            (Real.Gamma_pos_of_pos (by linarith)))
      have hsq_tend : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[<] 1) (𝓝[<] 1) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h1 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[<] 1) (𝓝 ((1 : ℝ) ^ 2)) :=
            ((continuous_id.pow 2).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
          rwa [one_pow] at h1
        · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
          rw [mem_Iio]
          have hpos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
          have ht2 := ht.2
          nlinarith
      have hbasis_tend : Tendsto (alphaRadialBasis α n) (𝓝[<] 1) (𝓝 L) := by
        have hF := (tendsto_ordinaryHypergeometric_one_of_neg_half hα n).comp hsq_tend
        have hpow : Tendsto (fun t : ℝ ↦ t ^ n) (𝓝[<] 1) (𝓝 ((1 : ℝ) ^ n)) :=
          ((continuous_id.pow n).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        rw [one_pow] at hpow
        have hmul := hF.mul hpow
        rwa [mul_one] at hmul
      have hC_tend : Tendsto (fun m : ℕ ↦ C_k * (alphaRadialBasis α n (r (ψ m)) : ℂ)) atTop
          (𝓝 (C_k * (L : ℂ))) :=
        tendsto_const_nhds.mul
          (Complex.continuous_ofReal.continuousAt.tendsto.comp
            (hbasis_tend.comp (hr_tend.comp hψ_mono.tendsto_atTop)))
      have hC_tend0 : Tendsto (fun m : ℕ ↦ C_k * (alphaRadialBasis α n (r (ψ m)) : ℂ)) atTop
          (𝓝 0) :=
        hlim_w.congr fun m ↦ hC_k (r (ψ m)) (hr_mem (ψ m))
      have hCL_zero : C_k * (L : ℂ) = 0 := tendsto_nhds_unique hC_tend hC_tend0
      have hC_zero : C_k = 0 :=
        (mul_eq_zero.mp hCL_zero).resolve_right (Complex.ofReal_ne_zero.mpr hL_pos.ne')
      rw [hC_k s hs, hC_zero, zero_mul]
    have : Fact (0 < 2 * π) := ⟨by positivity⟩
    have hcircle : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ θ : ℝ, w ((s : ℂ) * circleMap 0 1 θ) = 0 := by
      intro s hs θ
      have hmaps : ∀ t : AddCircle (2 * π),
          (s : ℂ) * (AddCircle.homeomorphCircle' t : ℂ) ∈ unitDisk := by
        intro t
        rw [mem_unitDisk_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hs.1.le, Circle.norm_coe, mul_one]
        exact hs.2
      let g : C(AddCircle (2 * π), ℂ) :=
        ⟨fun t ↦ w ((s : ℂ) * (AddCircle.homeomorphCircle' t : ℂ)),
          hw_cont.comp_continuous (continuous_const.mul
            (continuous_subtype_val.comp AddCircle.homeomorphCircle'.continuous)) hmaps⟩
      have hg_apply : ∀ t : ℝ, g (t : AddCircle (2 * π)) = w ((s : ℂ) * circleMap 0 1 t) := by
        intro t
        dsimp only [g, ContinuousMap.coe_mk]
        rw [AddCircle.homeomorphCircle'_apply_mk]
        congr 2
        simp [Circle.coe_exp, circleMap]
      have hcoeff_zero : ∀ k : ℤ, fourierCoeff g k = 0 := by
        intro k
        rw [fourierCoeff_eq_intervalIntegral, zero_add, one_div, Complex.real_smul]
        have hint_eq :
            ∫ t in (0 : ℝ)..(2 * π),
                fourier (-k) (t : AddCircle (2 * π)) • g (t : AddCircle (2 * π)) =
              ∫ t in (0 : ℝ)..(2 * π),
                w ((s : ℂ) * circleMap 0 1 t) * (circleMap 0 1 t) ^ (-k) := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [smul_eq_mul, hg_apply t, fourier_coe_apply]
          simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, ← Complex.exp_int_mul]
          have hexp_eq :
              2 * π * Complex.I * ((-k : ℤ) : ℂ) * (t : ℂ) / (((2 * π : ℝ) : ℂ)) =
                ((-k : ℤ) : ℂ) * ((t : ℂ) * Complex.I) := by
            have hpi : (((2 * π : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
            field_simp [hpi]; push_cast; ring
          rw [hexp_eq, mul_comm]
        rw [hint_eq]
        have hrad_eq :
            (((2 * π)⁻¹ : ℝ) : ℂ) *
              ∫ t in (0 : ℝ)..(2 * π),
                w ((s : ℂ) * circleMap 0 1 t) * (circleMap 0 1 t) ^ (-k) =
              radialFourierCoeff w k s := by
          rw [radialFourierCoeff_def, circleAverage_def, Complex.real_smul]
        rw [hrad_eq]
        exact hrad_w_zero k s hs
      have hsum_coeff : Summable (fourierCoeff g) := by
        have hzero : fourierCoeff g = 0 := funext hcoeff_zero
        rw [hzero]; exact summable_zero
      have hpt := has_pointwise_sum_fourier_series_of_summable hsum_coeff (θ : AddCircle (2 * π))
      have hterms_zero :
          (fun i : ℤ ↦ fourierCoeff g i • fourier i (θ : AddCircle (2 * π))) = fun _ ↦ 0 := by
        ext i; rw [hcoeff_zero i, zero_smul]
      rw [hterms_zero] at hpt
      have hg0 : g (θ : AddCircle (2 * π)) = 0 := (hasSum_zero.unique hpt).symm
      rwa [hg_apply θ] at hg0
    intro z hz
    have hw_zero : w z = 0 := by
      by_cases hz0 : z = 0
      · subst hz0
        have hlim_seq : Tendsto (fun s : ℝ ↦ w ((s : ℂ) * circleMap 0 1 0)) (𝓝[>] 0) (𝓝 (w 0)) := by
          have hpath_tend : Tendsto (fun s : ℝ ↦ (s : ℂ) * circleMap 0 1 0)
              (𝓝[>] 0) (𝓝[unitDisk] 0) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, ?_⟩
            · have h1 : Tendsto (fun s : ℝ ↦ (s : ℂ) * circleMap 0 1 0) (𝓝[>] 0)
                  (𝓝 (((0 : ℝ) : ℂ) * circleMap 0 1 0)) :=
                ((Complex.continuous_ofReal.continuousAt.tendsto).mul tendsto_const_nhds).mono_left
                  nhdsWithin_le_nhds
              simpa using h1
            · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
              rw [mem_unitDisk_iff, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hs.1.le, norm_circleMap_zero, abs_one, mul_one]
              exact hs.2
          exact (hw_cont 0 (Metric.mem_ball_self zero_lt_one)).tendsto.comp hpath_tend
        have hlim_zero : Tendsto (fun s : ℝ ↦ w ((s : ℂ) * circleMap 0 1 0)) (𝓝[>] 0) (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
          exact (hcircle s hs 0).symm
        exact tendsto_nhds_unique hlim_seq hlim_zero
      · have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hr_lt : ‖z‖ < 1 := mem_unitDisk_iff.mp hz
        have hpolar : (‖z‖ : ℂ) * circleMap 0 1 (Complex.arg z) = z := by
          simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
          exact Complex.norm_mul_exp_arg_mul_I z
        rw [← hpolar]
        exact hcircle ‖z‖ ⟨hr_pos, hr_lt⟩ (Complex.arg z)
    dsimp only [w] at hw_zero
    exact sub_eq_zero.mp hw_zero
  refine ⟨f, hf_meas, hf_ci, hf_lp, hu_eq, ?_⟩
  intro M hM_bound
  have hM_nn : 0 ≤ M := by
    have h0 : 0 ≤ diskIntegralMean p 0 u :=
      Real.rpow_nonneg (circleAverage_nonneg_of_nonneg
        fun ζ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
    exact h0.trans (hM_bound 0 ⟨le_rfl, zero_lt_one⟩)
  let R_M : ℝ := (2 * π * M ^ p) ^ (1 / p)
  have hRM_nn : 0 ≤ R_M := Real.rpow_nonneg (by positivity) _
  have hΛ_mem_M : ∀ k : ℕ,
      Λ (ψ k) ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ E) R_M := by
    intro k
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound _ hRM_nn fun g ↦ ?_
    exact (hlpPairing_le (v (ψ k)) g).trans
      (mul_le_mul_of_nonneg_right (hv_norm_le (ψ k) hM_nn hM_bound) (norm_nonneg g))
  have hΛ_lim_M : Λ_lim ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ E) R_M :=
    (WeakDual.isClosed_closedBall (0 : StrongDual ℂ E) R_M).mem_of_tendsto hψ_tend
      (Eventually.of_forall hΛ_mem_M)
  have hΛ_norm_M : ‖Λ_strong‖ ≤ R_M := by
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hΛ_lim_M
    exact hΛ_lim_M
  have hint_f_eq : ∫ θ : ℝ in (0 : ℝ)..2 * π, ‖f (circleMap 0 1 θ)‖ ^ p =
      ∫ θ : ℝ, ‖f_raw θ‖ ^ p ∂μ₀ := by
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hf_ae_eq] with θ hθ
    rw [hθ]
  rw [hint_f_eq]
  calc ∫ θ : ℝ, ‖f_raw θ‖ ^ p ∂μ₀
      ≤ ‖Λ_strong‖ ^ p := hf_raw_bound
    _ ≤ R_M ^ p := Real.rpow_le_rpow (norm_nonneg _) hΛ_norm_M hp0.le
    _ = 2 * π * M ^ p := by
        dsimp only [R_M]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]

end Papers.arxiv_2410_12137
