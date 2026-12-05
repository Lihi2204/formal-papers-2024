module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian-Jin Li, "On the spectrum of a
   differential operator on a Hilbert-P\'olya space", arXiv:2404.11902,
   https://arxiv.org/abs/2404.11902. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2404_11902.Eigenfunction
public import Papers.arxiv_2404_11902.FourierDirichletKernel
public import Papers.arxiv_2404_11902.HMinus

import PaperLib.Analysis.MellinTransform.Inversion
import PaperLib.Analysis.MellinTransform.Strip
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.PNat.Equiv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2404_11902.EigenfunctionZetaInvMellin
import Papers.arxiv_2404_11902.HilbertPolyaSpace
import Papers.arxiv_2404_11902.L2ErrorLemmas

/-!
# Remainder $L^2$ Error Estimate (`lem3.2`)

This module formalizes Lemma 3.2 and the equality of the asymmetric and
symmetric Dirichlet remainders for $f = Z^{-1}F_\rho$ from Section 3 of Xian-Jin Li,
*"On the spectrum of a differential operator on a Hilbert–Pólya space"* (`arXiv:2404.11902`).

## Main declarations

* `dirichletRemainder_zetaInv_eigenfunctionF_eq_symmetric`: equality of `dirichletRemainder` and
  `dirichletRemainderSymmetric` for $Z^{-1}F_\rho$ whenever $\mathrm{Re}\,\rho < 2$ and $x > 0$.
* `lem3_2`: $L^2(0, \infty)$ bound
  $\int_0^\infty \|R(Z^{-1}F_\rho, x)\|^2\,dx \le C / (2l + 1)^4$ for $\mathrm{Re}\,\rho < 1/2$.
* `lem3_2_memLp`: $L^2(0, \infty)$ membership and norm bound
  $\|R(Z^{-1}F_\rho, \cdot)\|_{L^2(0, \infty)} \le C / (2l + 1)^2$ for $\mathrm{Re}\,\rho < 1/2$.
-/

public section

open Complex MeasureTheory Real Set Filter
open scoped ContDiff Topology ENNReal

namespace Papers.arxiv_2404_11902

/-! ### 1. Mellin Representation, Vertical Integrability, and Continuity -/

private noncomputable def eigenMellin (ρ s : ℂ) : ℂ :=
  mellin liEta s / (s - ρ)

private lemma continuous_eigenMellin_vertical {ρ : ℂ} {σ : ℝ} (hσ : max ρ.re 0 < σ) :
    Continuous (fun τ : ℝ ↦ eigenMellin ρ ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
  have hm_conv : MellinConvergent liEta (σ : ℂ) :=
    mellinConvergent_liEta_of_gt (by
      have hσ_pos : 0 < σ := (le_max_right ρ.re 0).trans_lt hσ
      simpa using by linarith)
  have hcont_num : Continuous (fun τ : ℝ ↦ mellin liEta ((σ : ℂ) + (τ : ℂ) * Complex.I)) :=
    continuous_mellin_vertical hm_conv
  have hne : ∀ τ : ℝ, ((σ : ℂ) + (τ : ℂ) * Complex.I) - ρ ≠ 0 := by
    intro τ h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.zero_re] at hre
    linarith [le_max_left ρ.re 0]
  exact hcont_num.div ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
    continuous_const) hne

private lemma verticalIntegrable_eigenMellin {ρ : ℂ} (hρ2 : ρ.re < 2) {σ : ℝ}
    (hσ : max ρ.re 0 < σ) : Complex.VerticalIntegrable (eigenMellin ρ) σ := by
  have hcont := continuous_eigenMellin_vertical hσ
  have hnorm_int : Integrable
      (fun τ : ℝ ↦ ‖eigenMellin ρ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖) volume := by
    simpa [eigenMellin] using (zetaInv_eigenfunctionF_mellin_data hρ2 hσ).2 0
  exact (integrable_norm_iff hcont.aestronglyMeasurable).mp hnorm_int

private lemma continuousOn_zetaInv_eigenfunctionF {ρ : ℂ} (hρ2 : ρ.re < 2) :
    ContinuousOn (zetaInv (eigenfunctionF ρ)) (Set.Ioi 0) := by
  let σ : ℝ := max ρ.re 0 + 1
  have hσ : max ρ.re 0 < σ := by dsimp [σ]; linarith
  have hcont := continuousOn_mellinInv (verticalIntegrable_eigenMellin hρ2 hσ)
  refine hcont.congr fun y hy ↦ ?_
  exact (zetaInv_eigenfunctionF_mellin_data hρ2 hσ).1 y hy

private lemma summable_pnat_rpow_neg {p : ℝ} (hp : 1 < p) :
    Summable (fun m : ℕ+ ↦ (m : ℝ) ^ (-p)) :=
  ((Real.summable_nat_rpow_inv.mpr hp).comp_injective PNat.coe_injective).congr
    fun n ↦ (Real.rpow_neg (Nat.cast_nonneg (n : ℕ)) p).symm

/-! ### 2. Difference Kernel and Parametric Differentiation -/

private noncomputable def diffKernel (k : ℕ) (α : ℂ) (m : ℕ+) (t : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..1, (u : ℂ) ^ k * ((1 + (t / (m : ℝ)) * u : ℝ) : ℂ) ^ α

private lemma one_add_div_mul_pos_bound {m : ℕ+} {t u M : ℝ} (ht : |t| ≤ M) (_hM : M < 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 1 - M ≤ 1 + (t / (m : ℝ)) * u := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr m.pos
  have htm : |t / (m : ℝ)| ≤ M := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ))]
    exact (div_le_self (abs_nonneg t) hm1).trans ht
  have habs : |(t / (m : ℝ)) * u| ≤ M := by
    rw [abs_mul, abs_of_nonneg hu0]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu1).trans htm
  linarith [(abs_le.mp habs).1]

private lemma one_add_div_mul_upper_bound {m : ℕ+} {t u M : ℝ} (ht : |t| ≤ M)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 1 + (t / (m : ℝ)) * u ≤ 1 + M := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr m.pos
  have htm : |t / (m : ℝ)| ≤ M := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ))]
    exact (div_le_self (abs_nonneg t) hm1).trans ht
  have habs : |(t / (m : ℝ)) * u| ≤ M := by
    rw [abs_mul, abs_of_nonneg hu0]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu1).trans htm
  linarith [(abs_le.mp habs).2]

private lemma diffKernel_identity (s : ℂ) (m : ℕ+) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    ((1 + t / (m : ℝ) : ℝ) : ℂ) ^ (-s) - 1 =
      (-s * ((t : ℂ) / (m : ℂ))) * diffKernel 0 (-s - 1) m t := by
  let g : ℝ → ℂ := fun u ↦ ((1 + (t / (m : ℝ)) * u : ℝ) : ℂ) ^ (-s)
  let g' : ℝ → ℂ := fun u ↦
    (-s * ((t : ℂ) / (m : ℂ))) * ((1 + (t / (m : ℝ)) * u : ℝ) : ℂ) ^ (-s - 1)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' u) u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hpos : 0 < 1 + (t / (m : ℝ)) * u := by
      have hlo := one_add_div_mul_pos_bound (m := m) ht (by norm_num) hu.1 hu.2
      linarith
    have hlin : HasDerivAt (fun v : ℝ ↦ ((1 + (t / (m : ℝ)) * v : ℝ) : ℂ))
        (((t / (m : ℝ) : ℝ) : ℂ)) u := by
      have hreal : HasDerivAt (fun v : ℝ ↦ 1 + (t / (m : ℝ)) * v) (t / (m : ℝ)) u := by
        simpa using ((hasDerivAt_id u).const_mul (t / (m : ℝ))).const_add 1
      exact hreal.ofReal_comp
    have hpow : HasDerivAt (fun z : ℂ ↦ z ^ (-s))
        ((-s) * ((1 + (t / (m : ℝ)) * u : ℝ) : ℂ) ^ (-s - 1))
        ((1 + (t / (m : ℝ)) * u : ℝ) : ℂ) :=
      (Complex.hasStrictDerivAt_cpow_const (c := -s)
        (Or.inl (by simpa using hpos))).hasDerivAt
    refine (hpow.comp u hlin).congr_deriv ?_
    dsimp [g']
    push_cast
    ring
  have hcont : ContinuousOn g' (Set.Icc 0 1) := by
    refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.cpow_const ?_ fun u hu ↦ Or.inl ?_
    · exact (Complex.continuous_ofReal.comp
        (by fun_prop : Continuous fun u : ℝ ↦ 1 + (t / (m : ℝ)) * u)).continuousOn
    · have hlo := one_add_div_mul_pos_bound (m := m) ht (by norm_num) hu.1 hu.2
      simp only [Complex.ofReal_re]
      linarith
  have hint : IntervalIntegrable g' volume 0 1 := hcont.intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hg1 : g 1 = ((1 + t / (m : ℝ) : ℝ) : ℂ) ^ (-s) := by simp [g]
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg1, hg0] at hftc
  rw [← hftc, diffKernel, intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp

private lemma norm_diffKernel_le (k : ℕ) {α : ℂ} (hα : α.re ≤ 0) (m : ℕ+) {t : ℝ}
    (ht : |t| ≤ 1 / 2) : ‖diffKernel k α m t‖ ≤ 2 ^ (-α.re) := by
  have hbd : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖(u : ℂ) ^ k * ((1 + (t / (m : ℝ)) * u : ℝ) : ℂ) ^ α‖ ≤ 2 ^ (-α.re) := by
    intro u hu
    have hlo : 1 / 2 ≤ 1 + (t / (m : ℝ)) * u := by
      have h := one_add_div_mul_pos_bound (m := m) ht (by norm_num) hu.1 hu.2
      linarith
    have hpos : 0 < 1 + (t / (m : ℝ)) * u := by linarith
    have hu_pow : u ^ k ≤ 1 := pow_le_one₀ hu.1 hu.2
    have hrpow : (1 + (t / (m : ℝ)) * u) ^ α.re ≤ 2 ^ (-α.re) := by
      calc (1 + (t / (m : ℝ)) * u) ^ α.re
          ≤ (1 / 2 : ℝ) ^ α.re := Real.rpow_le_rpow_of_nonpos (by norm_num) hlo hα
        _ = 2 ^ (-α.re) := by rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.1,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    calc u ^ k * (1 + (t / (m : ℝ)) * u) ^ α.re
        ≤ 1 * 2 ^ (-α.re) := mul_le_mul hu_pow hrpow (Real.rpow_nonneg hpos.le _) zero_le_one
      _ = 2 ^ (-α.re) := one_mul _
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 ^ (-α.re))
    fun u hu ↦ ?_).trans_eq (by norm_num)
  rw [Set.uIoc_of_le zero_le_one] at hu
  exact hbd u ⟨hu.1.le, hu.2⟩

private lemma hasDerivAt_diffKernel (k : ℕ) (α : ℂ) (m : ℕ+) {t₀ : ℝ} (ht₀ : |t₀| < 3 / 4) :
    HasDerivAt (diffKernel k α m)
      ((α / (m : ℂ)) * diffKernel (k + 1) (α - 1) m t₀) t₀ := by
  let δ : ℝ := (3 / 4 - |t₀|) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let M : ℝ := |t₀| + δ
  have hM : M < 1 := by dsimp [M, δ]; linarith
  let F : ℝ → ℝ → ℂ := fun t u ↦ (u : ℂ) ^ k * ((1 + (t / (m : ℝ)) * u : ℝ) : ℂ) ^ α
  let F' : ℝ → ℝ → ℂ := fun t u ↦
    (α / (m : ℂ)) * ((u : ℂ) ^ (k + 1) * ((1 + (t / (m : ℝ)) * u : ℝ) : ℂ) ^ (α - 1))
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hball_le : ∀ t ∈ Metric.ball t₀ δ, |t| ≤ M := fun t ht ↦ by
    have hdist : |t - t₀| < δ := by simpa [Real.dist_eq] using ht
    calc |t| = |(t - t₀) + t₀| := by ring_nf
      _ ≤ |t - t₀| + |t₀| := abs_add_le _ _
      _ ≤ δ + |t₀| := add_le_add hdist.le le_rfl
      _ = M := by ring
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) μ := by
    filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
    have hcont : ContinuousOn (F t) (Set.Icc 0 1) := by
      refine ContinuousOn.mul (by fun_prop) (ContinuousOn.cpow_const ?_ fun u hu ↦ Or.inl ?_)
      · exact (Complex.continuous_ofReal.comp
          (by fun_prop : Continuous fun u : ℝ ↦ 1 + (t / (m : ℝ)) * u)).continuousOn
      · have hlo := one_add_div_mul_pos_bound (m := m) (hball_le t ht) hM hu.1 hu.2
        simp only [Complex.ofReal_re]
        linarith
    exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : Integrable (F t₀) μ := by
    have hcont : ContinuousOn (F t₀) (Set.Icc 0 1) := by
      refine ContinuousOn.mul (by fun_prop) (ContinuousOn.cpow_const ?_ fun u hu ↦ Or.inl ?_)
      · exact (Complex.continuous_ofReal.comp
          (by fun_prop : Continuous fun u : ℝ ↦ 1 + (t₀ / (m : ℝ)) * u)).continuousOn
      · have hlo := one_add_div_mul_pos_bound (m := m)
          (show |t₀| ≤ M by dsimp [M]; linarith) hM hu.1 hu.2
        simp only [Complex.ofReal_re]
        linarith
    exact (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hF'_meas : AEStronglyMeasurable (F' t₀) μ := by
    have hcont : ContinuousOn (F' t₀) (Set.Icc 0 1) := by
      refine ContinuousOn.mul continuousOn_const
        (ContinuousOn.mul (by fun_prop) (ContinuousOn.cpow_const ?_ fun u hu ↦ Or.inl ?_))
      · exact (Complex.continuous_ofReal.comp
          (by fun_prop : Continuous fun u : ℝ ↦ 1 + (t₀ / (m : ℝ)) * u)).continuousOn
      · have hlo := one_add_div_mul_pos_bound (m := m)
          (show |t₀| ≤ M by dsimp [M]; linarith) hM hu.1 hu.2
        simp only [Complex.ofReal_re]
        linarith
    exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  let C_bd : ℝ := (‖α‖ / (m : ℝ)) * max ((1 - M) ^ (α.re - 1)) ((1 + M) ^ (α.re - 1))
  have hbound_le : ∀ᵐ u ∂μ, ∀ t ∈ Metric.ball t₀ δ, ‖F' t u‖ ≤ C_bd := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu t ht ↦ ?_
    have hlo := one_add_div_mul_pos_bound (m := m) (hball_le t ht) hM hu.1.le hu.2
    have hhi := one_add_div_mul_upper_bound (m := m) (hball_le t ht) hu.1.le hu.2
    have hpos : 0 < 1 + (t / (m : ℝ)) * u := by linarith
    have hrpow : (1 + (t / (m : ℝ)) * u) ^ (α.re - 1) ≤
        max ((1 - M) ^ (α.re - 1)) ((1 + M) ^ (α.re - 1)) := by
      rcases le_total 0 (α.re - 1) with hre | hre
      · exact (Real.rpow_le_rpow hpos.le hhi hre).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by linarith) hlo hre).trans (le_max_left _ _)
    have hu_pow : u ^ (k + 1) ≤ 1 := pow_le_one₀ hu.1.le hu.2
    dsimp [F', C_bd]
    rw [norm_mul, norm_div, Complex.norm_natCast, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hu.1.le, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
      show (α - 1).re = α.re - 1 by simp]
    calc (‖α‖ / (m : ℝ)) * (u ^ (k + 1) * (1 + (t / (m : ℝ)) * u) ^ (α.re - 1))
        ≤ (‖α‖ / (m : ℝ)) * (1 * max ((1 - M) ^ (α.re - 1)) ((1 + M) ^ (α.re - 1))) := by
          gcongr
      _ = (‖α‖ / (m : ℝ)) * max ((1 - M) ^ (α.re - 1)) ((1 + M) ^ (α.re - 1)) := by ring
  have hderiv : ∀ᵐ u ∂μ, ∀ t ∈ Metric.ball t₀ δ,
      HasDerivAt (fun x ↦ F x u) (F' t u) t := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu t ht ↦ ?_
    have hlo := one_add_div_mul_pos_bound (m := m) (hball_le t ht) hM hu.1.le hu.2
    have hpos : 0 < 1 + (t / (m : ℝ)) * u := by linarith
    have hlin : HasDerivAt (fun x : ℝ ↦ ((1 + (x / (m : ℝ)) * u : ℝ) : ℂ))
        (((u / (m : ℝ) : ℝ) : ℂ)) t := by
      have hreal : HasDerivAt (fun x : ℝ ↦ 1 + (x / (m : ℝ)) * u) (u / (m : ℝ)) t := by
        have h1 : HasDerivAt (fun x : ℝ ↦ x / (m : ℝ)) (1 / (m : ℝ)) t :=
          (hasDerivAt_id t).div_const (m : ℝ)
        exact ((h1.mul_const u).const_add 1).congr_deriv (by ring)
      exact hreal.ofReal_comp
    have hpow : HasDerivAt (fun z : ℂ ↦ z ^ α)
        (α * ((1 + (t / (m : ℝ)) * u : ℝ) : ℂ) ^ (α - 1))
        ((1 + (t / (m : ℝ)) * u : ℝ) : ℂ) :=
      (Complex.hasStrictDerivAt_cpow_const (c := α)
        (Or.inl (by simpa using hpos))).hasDerivAt
    refine ((hpow.comp t hlin).const_mul ((u : ℂ) ^ k)).congr_deriv ?_
    dsimp [F']
    push_cast
    rw [pow_succ]
    ring
  have hbound_int : Integrable (fun _ : ℝ ↦ C_bd) μ := integrableOn_const (hs := by simp)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ hδ)
    hF_meas hF_int hF'_meas hbound_le hbound_int hderiv).2
  have hfun_eq : (fun t : ℝ ↦ ∫ u : ℝ, F t u ∂μ) = diffKernel k α m := by
    ext t
    dsimp [diffKernel, F, μ]
    rw [intervalIntegral.integral_of_le zero_le_one]
  rw [hfun_eq] at hmain
  refine hmain.congr_deriv ?_
  dsimp [F', diffKernel, μ]
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]

/-! ### 3. Equality of Asymmetric and Symmetric Dirichlet Remainders -/

private lemma norm_zetaInv_eigenfunctionF_sub_le {ρ : ℂ} (hρ2 : ρ.re < 2) {σ : ℝ}
    (hσ : max ρ.re 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 0 < x → ∀ (m : ℕ+) {t : ℝ}, |t| ≤ 1 / 2 →
      ‖zetaInv (eigenfunctionF ρ) (t * x + (m : ℝ) * x) -
        zetaInv (eigenfunctionF ρ) ((m : ℝ) * x)‖ ≤
          C * x ^ (-σ) * (m : ℝ) ^ (-(1 + σ)) * |t| := by
  have hσ_pos : 0 < σ := (le_max_right ρ.re 0).trans_lt hσ
  have hvi := verticalIntegrable_eigenMellin hρ2 hσ
  have hcpow_int : ∀ {y : ℝ}, 0 < y → Integrable (fun τ : ℝ ↦
      (y : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)) •
        eigenMellin ρ ((σ : ℂ) + (τ : ℂ) * Complex.I)) volume := fun {y} hy ↦ by
    simp only [smul_eq_mul]
    refine hvi.bdd_mul (c := y ^ (-σ)) ?_ (Filter.Eventually.of_forall fun τ ↦ ?_)
    · exact (Continuous.cpow continuous_const ((continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)).neg) (fun _ ↦
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hy)))).aestronglyMeasurable
    · rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp
  let I₁ : ℝ := ∫ τ : ℝ, ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ *
    ‖eigenMellin ρ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
  have hI₁_int : Integrable (fun τ : ℝ ↦ ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ *
      ‖eigenMellin ρ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖) volume := by
    simpa [eigenMellin] using (zetaInv_eigenfunctionF_mellin_data hρ2 hσ).2 1
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  let C : ℝ := (2 * Real.pi)⁻¹ * 2 ^ (σ + 1) * max I₁ 1
  refine ⟨C, by positivity, fun {x} hx m {t} ht ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
  have hmt_pos : 0 < 1 + t / (m : ℝ) := by
    have h := one_add_div_mul_pos_bound (m := m) ht (by norm_num) zero_le_one le_rfl
    linarith [show (t / (m : ℝ)) * 1 = t / (m : ℝ) by ring]
  have htx_pos : 0 < t * x + (m : ℝ) * x := by
    have h1 : t * x + (m : ℝ) * x = x * (m : ℝ) * (1 + t / (m : ℝ)) := by
      field_simp [hm_pos.ne']; ring
    rw [h1]
    positivity
  have hmx_pos : 0 < (m : ℝ) * x := mul_pos hm_pos hx
  have heig : ∀ z : ℂ, mellin liEta z / (z - ρ) = eigenMellin ρ z := fun _ ↦ rfl
  rw [(zetaInv_eigenfunctionF_mellin_data hρ2 hσ).1 _ htx_pos,
    (zetaInv_eigenfunctionF_mellin_data hρ2 hσ).1 _ hmx_pos,
    mellinInv, mellinInv, one_div]
  simp only [heig]
  rw [← smul_sub, ← integral_sub (hcpow_int htx_pos) (hcpow_int hmx_pos)]
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hbd : ∀ τ : ℝ,
      ‖((t * x + (m : ℝ) * x : ℝ) : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)) •
          eigenMellin ρ ((σ : ℂ) + (τ : ℂ) * Complex.I) -
        (((m : ℝ) * x : ℝ) : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)) •
          eigenMellin ρ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
      (2 ^ (σ + 1) * x ^ (-σ) * (m : ℝ) ^ (-(1 + σ)) * |t|) *
        (‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ *
          ‖eigenMellin ρ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖) := by
    intro τ
    let s : ℂ := (σ : ℂ) + (τ : ℂ) * Complex.I
    have htx_eq : ((t * x + (m : ℝ) * x : ℝ) : ℂ) ^ (-s) =
        (x : ℂ) ^ (-s) * (m : ℂ) ^ (-s) * ((1 + t / (m : ℝ) : ℝ) : ℂ) ^ (-s) := by
      have h1 : (t * x + (m : ℝ) * x : ℝ) = (x * (m : ℝ)) * (1 + t / (m : ℝ)) := by
        field_simp [hm_pos.ne']; ring
      rw [h1, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (mul_pos hx hm_pos).le hmt_pos.le,
        Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le hm_pos.le, Complex.ofReal_natCast]
    have hmx_eq : (((m : ℝ) * x : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ (-s) * (m : ℂ) ^ (-s) := by
      rw [mul_comm (m : ℝ) x, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le hm_pos.le,
        Complex.ofReal_natCast]
    have hdiff : ((t * x + (m : ℝ) * x : ℝ) : ℂ) ^ (-s) - (((m : ℝ) * x : ℝ) : ℂ) ^ (-s) =
        (x : ℂ) ^ (-s) * (m : ℂ) ^ (-s) *
          ((-s * ((t : ℂ) / (m : ℂ))) * diffKernel 0 (-s - 1) m t) := by
      rw [htx_eq, hmx_eq, ← mul_sub_one, diffKernel_identity s m ht]
    have hsub_eq :
        ((t * x + (m : ℝ) * x : ℝ) : ℂ) ^ (-s) • eigenMellin ρ s -
          (((m : ℝ) * x : ℝ) : ℂ) ^ (-s) • eigenMellin ρ s =
        (((t * x + (m : ℝ) * x : ℝ) : ℂ) ^ (-s) - (((m : ℝ) * x : ℝ) : ℂ) ^ (-s)) *
          eigenMellin ρ s := by
      rw [smul_eq_mul, smul_eq_mul, sub_mul]
    rw [show (-((σ : ℂ) + (τ : ℂ) * Complex.I)) = -s from rfl, hsub_eq, hdiff]
    have hQ := norm_diffKernel_le 0 (α := -s - 1) (by
      simp only [s, Complex.sub_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_zero, add_zero, Complex.one_re]
      linarith) m ht
    have hQ' : ‖diffKernel 0 (-s - 1) m t‖ ≤ 2 ^ (σ + 1) := by
      simpa [s, add_comm] using hQ
    have hxs : ‖(x : ℂ) ^ (-s)‖ = x ^ (-σ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp [s]
    have hms : ‖(m : ℂ) ^ (-s)‖ = (m : ℝ) ^ (-σ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos]; simp [s]
    have hmpow : (m : ℝ) ^ (-σ) * (m : ℝ)⁻¹ = (m : ℝ) ^ (-(1 + σ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hm_pos]; congr 1; ring
    simp only [norm_mul, hxs, hms, norm_neg, norm_div, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_natCast]
    calc x ^ (-σ) * (m : ℝ) ^ (-σ) * (‖s‖ * (|t| / (m : ℝ)) * ‖diffKernel 0 (-s - 1) m t‖) *
          ‖eigenMellin ρ s‖
        ≤ x ^ (-σ) * (m : ℝ) ^ (-σ) * (‖s‖ * (|t| / (m : ℝ)) * 2 ^ (σ + 1)) *
            ‖eigenMellin ρ s‖ := by gcongr
      _ = (2 ^ (σ + 1) * x ^ (-σ) * ((m : ℝ) ^ (-σ) * (m : ℝ)⁻¹) * |t|) *
            (‖s‖ * ‖eigenMellin ρ s‖) := by ring
      _ = (2 ^ (σ + 1) * x ^ (-σ) * (m : ℝ) ^ (-(1 + σ)) * |t|) *
            (‖s‖ * ‖eigenMellin ρ s‖) := by rw [hmpow]
  have hint_bd := norm_integral_le_of_norm_le
    (hI₁_int.const_mul (2 ^ (σ + 1) * x ^ (-σ) * (m : ℝ) ^ (-(1 + σ)) * |t|))
    (Filter.Eventually.of_forall hbd)
  rw [integral_const_mul] at hint_bd
  calc (2 * Real.pi)⁻¹ * ‖∫ τ : ℝ, _‖
      ≤ (2 * Real.pi)⁻¹ *
          (2 ^ (σ + 1) * x ^ (-σ) * (m : ℝ) ^ (-(1 + σ)) * |t| * I₁) := by gcongr
    _ ≤ (2 * Real.pi)⁻¹ *
          (2 ^ (σ + 1) * x ^ (-σ) * (m : ℝ) ^ (-(1 + σ)) * |t| * max I₁ 1) := by
        gcongr; exact le_max_left I₁ 1
    _ = C * x ^ (-σ) * (m : ℝ) ^ (-(1 + σ)) * |t| := by dsimp [C]; ring

/-- Equality of `dirichletRemainder` and `dirichletRemainderSymmetric` for `Z⁻¹ F_ρ` whenever
`ρ.re < 2` and `0 < x`. -/
theorem dirichletRemainder_zetaInv_eigenfunctionF_eq_symmetric {ρ : ℂ} (hρ2 : ρ.re < 2) (l : ℕ)
    {x : ℝ} (hx : 0 < x) :
    dirichletRemainder (zetaInv (eigenfunctionF ρ)) l x =
      dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l x := by
  let f : ℝ → ℂ := zetaInv (eigenfunctionF ρ)
  have hf_cont : ContinuousOn f (Set.Ioi 0) := continuousOn_zetaInv_eigenfunctionF hρ2
  let σ : ℝ := max ρ.re 0 + 1
  have hσ : max ρ.re 0 < σ := by dsimp [σ]; linarith
  have hσ1 : (1 : ℝ) ≤ σ := by dsimp [σ]; linarith [le_max_right ρ.re 0]
  obtain ⟨C, hC_pos, hC⟩ := norm_zetaInv_eigenfunctionF_sub_le hρ2 hσ
  have hsum : Summable (fun m : ℕ+ ↦ ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      ‖(f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)‖) := by
    refine Summable.of_nonneg_of_le
      (fun m ↦ intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ norm_nonneg _)
      (fun m ↦ ?_) (summable_pnat_rpow_neg_two.mul_left (C * x ^ (-σ) / 2))
    have hcont_f : ContinuousOn (fun t : ℝ ↦
        (f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
          ((dirichletKernelSum l t : ℝ) : ℂ)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
      refine ContinuousOn.mul ?_
        (Complex.continuous_ofReal.comp (continuous_dirichletKernelSum l)).continuousOn
      refine ContinuousOn.sub ?_ continuousOn_const
      refine hf_cont.comp (by fun_prop) fun t ht ↦ ?_
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr m.pos
      change 0 < t * x + (m : ℝ) * x
      nlinarith [ht.1]
    have hint_ivl : IntervalIntegrable (fun t : ℝ ↦
        ‖(f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) /
            Real.sin (Real.pi * t) : ℝ) : ℂ)‖) volume (-1 / 2) (1 / 2) := by
      refine (hcont_f.norm.intervalIntegrable_of_Icc (by norm_num)).congr_ae ?_
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))),
        ae_restrict_mem measurableSet_uIoc] with t ht0 ht_mem
      rw [Set.uIoc_of_le (by norm_num), Set.mem_Ioc] at ht_mem
      have hne_sin : Real.sin (Real.pi * t) ≠ 0 := by
        have habs_le : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht_mem.1], ht_mem.2⟩
        have hge := two_le_abs_sin_pi_div ht0 habs_le
        intro hzero; rw [hzero, zero_div, abs_zero] at hge; linarith
      change ‖(f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
          ((dirichletKernelSum l t : ℝ) : ℂ)‖ = _
      rw [dirichletKernelSum_def, dirichletKernel_eq l hne_sin]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr m.pos
    have hm_rpow : (m : ℝ) ^ (-(1 + σ)) ≤ (m : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
    have hae_le : ∀ᵐ t ∂(volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))),
        ‖(f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) /
            Real.sin (Real.pi * t) : ℝ) : ℂ)‖ ≤
          (C * x ^ (-σ) / 2) * (m : ℝ) ^ (-2 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with t ht_mem ht0
      have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht_mem.1], ht_mem.2⟩
      have hsin_ge := two_le_abs_sin_pi_div ht0 ht_abs
      have ht_pos : 0 < |t| := abs_pos.mpr ht0
      have hsin_abs : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
        rwa [abs_div, le_div_iff₀ ht_pos] at hsin_ge
      have hker_le : |Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t)| ≤
          1 / (2 * |t|) := by
        rw [abs_div]
        exact div_le_div₀ zero_le_one (Real.abs_sin_le_one _) (by positivity) hsin_abs
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)‖ *
            |Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t)|
          ≤ (C * x ^ (-σ) * (m : ℝ) ^ (-(1 + σ)) * |t|) * (1 / (2 * |t|)) :=
            mul_le_mul (hC hx m ht_abs) hker_le (abs_nonneg _) (by positivity)
        _ = (C * x ^ (-σ) / 2) * (m : ℝ) ^ (-(1 + σ)) := by
            field_simp [ht_pos.ne']
        _ ≤ (C * x ^ (-σ) / 2) * (m : ℝ) ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_left hm_rpow (by positivity)
    have hmono := intervalIntegral.integral_mono_ae_restrict (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
      hint_ivl intervalIntegrable_const hae_le
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  exact dirichletRemainder_eq_symmetric_of_norm_summable hx hf_cont hsum

/-! ### 4. Double Integration by Parts and Pointwise Decay of the Remainder -/

private lemma sincPiInv_c2_bounds :
    ∃ D₁ D₂ : ℝ, 0 ≤ D₁ ∧ 0 ≤ D₂ ∧
      ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt sincPiInv (deriv sincPiInv t) t ∧
        HasDerivAt (deriv sincPiInv) (iteratedDeriv 2 sincPiInv t) t ∧
        |sincPiInv t| ≤ 1 / 2 ∧
        |deriv sincPiInv t| ≤ D₁ ∧
        |iteratedDeriv 2 sincPiInv t| ≤ D₂ := by
  let U : Set ℝ := {t : ℝ | sincPi t ≠ 0}
  have hU_open : IsOpen U := isOpen_compl_iff.mpr (isClosed_eq contDiff_sincPi.continuous
    continuous_const)
  have hIcc_sub : Set.Icc (-1 / 2 : ℝ) (1 / 2) ⊆ U := fun t ht ↦ by
    have h2 := two_le_sincPi (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
    change sincPi t ≠ 0
    linarith
  have h_cd : ContDiffOn ℝ (⊤ : ℕ∞) sincPiInv U :=
    (contDiff_sincPi.contDiffOn.inv fun _ ht ↦ ht).congr fun t _ ↦ sincPiInv_def t
  have hcont1 : ContinuousOn (deriv sincPiInv) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    ((h_cd.continuousOn_iteratedDerivWithin (m := 1) (by simp) hU_open.uniqueDiffOn).mono
      hIcc_sub).congr fun t ht ↦ by
      rw [iteratedDerivWithin_of_isOpen hU_open (hIcc_sub ht), iteratedDeriv_one]
  have hcont2 : ContinuousOn (iteratedDeriv 2 sincPiInv) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    ((h_cd.continuousOn_iteratedDerivWithin (m := 2) (by simp) hU_open.uniqueDiffOn).mono
      hIcc_sub).congr fun t ht ↦
      (iteratedDerivWithin_of_isOpen hU_open (hIcc_sub ht)).symm
  obtain ⟨D₁, hD₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont1
  obtain ⟨D₂, hD₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont2
  have hD₁_nn : 0 ≤ D₁ := (norm_nonneg _).trans (hD₁ 0 (by constructor <;> norm_num))
  have hD₂_nn : 0 ≤ D₂ := (norm_nonneg _).trans (hD₂ 0 (by constructor <;> norm_num))
  refine ⟨D₁, D₂, hD₁_nn, hD₂_nn, fun t ht ↦ ?_⟩
  have hdiff0 : HasDerivAt sincPiInv (deriv sincPiInv t) t := by
    have htU : t ∈ U := hIcc_sub ht
    have hda := ((h_cd.differentiableOn_iteratedDerivWithin (mod_cast WithTop.coe_lt_top 0)
      hU_open.uniqueDiffOn t htU).differentiableAt (hU_open.mem_nhds htU)).congr_of_eventuallyEq
      (Filter.Eventually.mono (hU_open.mem_nhds htU) fun z hz ↦ by
        rw [iteratedDerivWithin_of_isOpen hU_open hz, iteratedDeriv_zero])
    exact hda.hasDerivAt
  have hdiff1 : HasDerivAt (deriv sincPiInv) (iteratedDeriv 2 sincPiInv t) t := by
    have htU : t ∈ U := hIcc_sub ht
    have hda := ((h_cd.differentiableOn_iteratedDerivWithin (mod_cast WithTop.coe_lt_top 1)
      hU_open.uniqueDiffOn t htU).differentiableAt (hU_open.mem_nhds htU)).congr_of_eventuallyEq
      (Filter.Eventually.mono (hU_open.mem_nhds htU) fun z hz ↦ by
        rw [iteratedDerivWithin_of_isOpen hU_open hz, iteratedDeriv_one])
    simpa [iteratedDeriv_succ] using hda.hasDerivAt
  have hsinc_bd : |sincPiInv t| ≤ 1 / 2 := by
    have h2 := two_le_sincPi (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
    rw [sincPiInv_def, abs_inv, abs_of_pos (by linarith)]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact h2)
  exact ⟨hdiff0, hdiff1, hsinc_bd, by simpa [Real.norm_eq_abs] using hD₁ t ht,
    by simpa [Real.norm_eq_abs] using hD₂ t ht⟩

private lemma integral_diffKernel_mul_sincPiInv_mul_sin_le {σ : ℝ} (hσ : 0 < σ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : ℂ), s.re = σ → ∀ (m : ℕ+) (l : ℕ),
      ‖∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        diffKernel 0 (-s - 1) m t * (sincPiInv t : ℂ) *
          (Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℂ)‖ ≤
        K * (‖s‖ + 2) ^ 2 / (2 * (l : ℝ) + 1) ^ 2 := by
  obtain ⟨D₁, D₂, hD₁_nn, hD₂_nn, hsinc⟩ := sincPiInv_c2_bounds
  let C₁ : ℝ := 2 ^ (σ + 2) * (1 / 2) + 2 ^ (σ + 1) * D₁
  let C₂ : ℝ := 2 ^ (σ + 3) * (1 / 2) + 2 * 2 ^ (σ + 2) * D₁ + 2 ^ (σ + 1) * D₂
  let K : ℝ := (2 * C₁ + C₂) / Real.pi ^ 2
  have hK_pos : 0 < K := by
    have h2s : (0 : ℝ) < 2 ^ (σ + 2) := by positivity
    have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
    have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
    dsimp [K]
    positivity
  refine ⟨K, hK_pos, fun s hs_re m l ↦ ?_⟩
  let freq : ℝ := (2 * (l : ℝ) + 1) * Real.pi
  have hfreq_pos : 0 < freq := by positivity
  let Q₀ : ℝ → ℂ := diffKernel 0 (-s - 1) m
  let Q₁ : ℝ → ℂ := fun t ↦ ((-s - 1) / (m : ℂ)) * diffKernel 1 (-s - 2) m t
  let Q₂ : ℝ → ℂ := fun t ↦
    ((-s - 1) / (m : ℂ)) * (((-s - 2) / (m : ℂ)) * diffKernel 2 (-s - 3) m t)
  let H : ℝ → ℂ := fun t ↦ Q₀ t * (sincPiInv t : ℂ)
  let H' : ℝ → ℂ := fun t ↦ Q₁ t * (sincPiInv t : ℂ) + Q₀ t * ((deriv sincPiInv t : ℝ) : ℂ)
  let H'' : ℝ → ℂ := fun t ↦
    Q₂ t * (sincPiInv t : ℂ) + 2 * (Q₁ t * ((deriv sincPiInv t : ℝ) : ℂ)) +
      Q₀ t * ((iteratedDeriv 2 sincPiInv t : ℝ) : ℂ)
  have hQ₀_deriv : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt Q₀ (Q₁ t) t := fun t ht ↦
    (hasDerivAt_diffKernel 0 (-s - 1) m (t₀ := t) (by
      have : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      linarith)).congr_deriv (by dsimp [Q₁]; rw [show -s - 1 - 1 = -s - 2 by ring])
  have hQ₁_deriv : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt Q₁ (Q₂ t) t := fun t ht ↦
    ((hasDerivAt_diffKernel 1 (-s - 2) m (t₀ := t) (by
      have : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      linarith)).const_mul ((-s - 1) / (m : ℂ))).congr_deriv
      (by dsimp [Q₂]; rw [show -s - 2 - 1 = -s - 3 by ring])
  have hH_deriv : ∀ t ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2), HasDerivAt H (H' t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact (hQ₀_deriv t ht).mul (hsinc t ht).1.ofReal_comp
  have hH'_deriv : ∀ t ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2), HasDerivAt H' (H'' t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht1 := (hQ₁_deriv t ht).mul (hsinc t ht).1.ofReal_comp
    have ht2 := (hQ₀_deriv t ht).mul (hsinc t ht).2.1.ofReal_comp
    refine (ht1.add ht2).congr_deriv ?_
    dsimp [H'']
    ring
  have hQ₀_cont : ContinuousOn Q₀ (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    fun t ht ↦ (hQ₀_deriv t ht).continuousAt.continuousWithinAt
  have hQ₁_cont : ContinuousOn Q₁ (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    fun t ht ↦ (hQ₁_deriv t ht).continuousAt.continuousWithinAt
  have hQ₂_cont : ContinuousOn Q₂ (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    refine continuousOn_const.mul (continuousOn_const.mul fun t ht ↦ ?_)
    have hlt : |t| < 3 / 4 := by
      have : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      linarith
    exact (hasDerivAt_diffKernel 2 (-s - 3) m hlt).continuousAt.continuousWithinAt
  have hsinc_cont : ContinuousOn sincPiInv (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    fun t ht ↦ (hsinc t ht).1.continuousAt.continuousWithinAt
  have hsinc'_cont : ContinuousOn (deriv sincPiInv) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    fun t ht ↦ (hsinc t ht).2.1.continuousAt.continuousWithinAt
  have hsinc''_cont :
      ContinuousOn (iteratedDeriv 2 sincPiInv) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    let U : Set ℝ := {t : ℝ | sincPi t ≠ 0}
    have hU_open : IsOpen U := isOpen_compl_iff.mpr (isClosed_eq contDiff_sincPi.continuous
      continuous_const)
    have hIcc_sub : Set.Icc (-1 / 2 : ℝ) (1 / 2) ⊆ U := fun t ht ↦ by
      have h2 := two_le_sincPi (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
      change sincPi t ≠ 0; linarith
    have h_cd : ContDiffOn ℝ (⊤ : ℕ∞) sincPiInv U :=
      (contDiff_sincPi.contDiffOn.inv fun _ ht ↦ ht).congr fun t _ ↦ sincPiInv_def t
    exact ((h_cd.continuousOn_iteratedDerivWithin (m := 2) (by simp)
      hU_open.uniqueDiffOn).mono hIcc_sub).congr fun t ht ↦
      (iteratedDerivWithin_of_isOpen hU_open (hIcc_sub ht)).symm
  have hH'_int : IntervalIntegrable H' volume (-1 / 2) (1 / 2) := by
    have hcont : ContinuousOn H' (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
      (hQ₁_cont.mul (Complex.continuous_ofReal.comp_continuousOn hsinc_cont)).add
        (hQ₀_cont.mul (Complex.continuous_ofReal.comp_continuousOn hsinc'_cont))
    exact hcont.intervalIntegrable_of_Icc (by norm_num)
  have hH''_int : IntervalIntegrable H'' volume (-1 / 2) (1 / 2) := by
    have hcont : ContinuousOn H'' (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
      ((hQ₂_cont.mul (Complex.continuous_ofReal.comp_continuousOn hsinc_cont)).add
        (continuousOn_const.mul (hQ₁_cont.mul
          (Complex.continuous_ofReal.comp_continuousOn hsinc'_cont)))).add
        (hQ₀_cont.mul (Complex.continuous_ofReal.comp_continuousOn hsinc''_cont))
    exact hcont.intervalIntegrable_of_Icc (by norm_num)
  let v₁ : ℝ → ℂ := fun t ↦ ((-Real.cos (freq * t) / freq : ℝ) : ℂ)
  let v₁' : ℝ → ℂ := fun t ↦ (Real.sin (freq * t) : ℂ)
  have hv₁_deriv : ∀ t ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2), HasDerivAt v₁ (v₁' t) t := by
    intro t _
    have hc : HasDerivAt (fun x : ℝ ↦ -Real.cos (freq * x) / freq) (Real.sin (freq * t)) t := by
      have d1 : HasDerivAt (fun x : ℝ ↦ Real.cos (freq * x)) (-Real.sin (freq * t) * freq) t :=
        (Real.hasDerivAt_cos (freq * t)).comp t (by simpa using (hasDerivAt_id t).const_mul freq)
      exact (d1.neg.div_const freq).congr_deriv (by field_simp [hfreq_pos.ne'])
    exact hc.ofReal_comp
  have hv₁'_int : IntervalIntegrable v₁' volume (-1 / 2) (1 / 2) :=
    (Complex.continuous_ofReal.comp (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hv₁_half : v₁ (1 / 2) = 0 := by
    have harg : freq * (1 / 2) = (l : ℝ) * Real.pi + Real.pi / 2 := by dsimp [freq]; ring
    dsimp [v₁]
    rw [harg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]
    simp
  have hv₁_neg_half : v₁ (-1 / 2) = 0 := by
    have harg : freq * (-1 / 2) = -((l : ℝ) * Real.pi + Real.pi / 2) := by dsimp [freq]; ring
    dsimp [v₁]
    rw [harg, Real.cos_neg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]
    simp
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hH_deriv hv₁_deriv hH'_int hv₁'_int
  rw [hv₁_half, hv₁_neg_half, mul_zero, mul_zero, sub_zero, zero_sub] at hibp1
  let v₂ : ℝ → ℂ := fun t ↦ ((Real.sin (freq * t) / freq : ℝ) : ℂ)
  let v₂' : ℝ → ℂ := fun t ↦ (Real.cos (freq * t) : ℂ)
  have hv₂_deriv : ∀ t ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2), HasDerivAt v₂ (v₂' t) t := by
    intro t _
    have hs : HasDerivAt (fun x : ℝ ↦ Real.sin (freq * x) / freq) (Real.cos (freq * t)) t := by
      have d1 : HasDerivAt (fun x : ℝ ↦ Real.sin (freq * x)) (Real.cos (freq * t) * freq) t :=
        (Real.hasDerivAt_sin (freq * t)).comp t (by simpa using (hasDerivAt_id t).const_mul freq)
      exact (d1.div_const freq).congr_deriv (mul_div_cancel_right₀ _ hfreq_pos.ne')
    exact hs.ofReal_comp
  have hv₂'_int : IntervalIntegrable v₂' volume (-1 / 2) (1 / 2) :=
    (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hibp2 :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul hH'_deriv hv₂_deriv hH''_int hv₂'_int
  have hcos_eq : (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), H' t * v₁ t) =
      -(freq : ℂ)⁻¹ * ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), H' t * v₂' t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [v₁, v₂']
    push_cast
    ring
  have hibp_eq : (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      Q₀ t * (sincPiInv t : ℂ) * (Real.sin (freq * t) : ℂ)) =
      (freq : ℂ)⁻¹ * (H' (1 / 2) * v₂ (1 / 2) - H' (-1 / 2) * v₂ (-1 / 2) -
        ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), H'' t * v₂ t) := by
    change (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), H t * v₁' t) = _
    rw [hibp1, hcos_eq, neg_mul, neg_neg, hibp2]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr m.pos
  have hs1_le : ‖(-s - 1) / (m : ℂ)‖ ≤ ‖s‖ + 1 := by
    rw [norm_div, Complex.norm_natCast, show -s - 1 = -(s + 1) by ring, norm_neg]
    exact (div_le_self (norm_nonneg _) hm1).trans ((norm_add_le s 1).trans_eq (by simp))
  have hs2_le : ‖(-s - 2) / (m : ℂ)‖ ≤ ‖s‖ + 2 := by
    rw [norm_div, Complex.norm_natCast, show -s - 2 = -(s + 2) by ring, norm_neg]
    exact (div_le_self (norm_nonneg _) hm1).trans ((norm_add_le s 2).trans_eq (by simp))
  have hH'_bd : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ‖H' t‖ ≤ C₁ * (‖s‖ + 2) ^ 2 := by
    intro t ht
    have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hq0 := norm_diffKernel_le 0 (α := -s - 1) (by simp [hs_re]; linarith) m ht_abs
    have hq1 := norm_diffKernel_le 1 (α := -s - 2) (by simp [hs_re]; linarith) m ht_abs
    have hre0 : -(-s - 1).re = σ + 1 := by simp [hs_re]; ring
    have hre1 : -(-s - 2).re = σ + 2 := by simp [hs_re]; ring
    have hq0' : ‖Q₀ t‖ ≤ 2 ^ (σ + 1) := by dsimp [Q₀]; rwa [hre0] at hq0
    have hq1' : ‖Q₁ t‖ ≤ (‖s‖ + 1) * 2 ^ (σ + 2) := by
      dsimp [Q₁]; rw [norm_mul]; rw [hre1] at hq1
      exact mul_le_mul hs1_le hq1 (norm_nonneg _) (by positivity)
    have hs1_sq : ‖s‖ + 1 ≤ (‖s‖ + 2) ^ 2 := by nlinarith [norm_nonneg s]
    have h1_sq : (1 : ℝ) ≤ (‖s‖ + 2) ^ 2 := by nlinarith [norm_nonneg s]
    dsimp [H']
    calc ‖Q₁ t * (sincPiInv t : ℂ) + Q₀ t * ((deriv sincPiInv t : ℝ) : ℂ)‖
        ≤ ‖Q₁ t‖ * |sincPiInv t| + ‖Q₀ t‖ * |deriv sincPiInv t| := by
          refine (norm_add_le _ _).trans ?_
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; rfl
      _ ≤ ((‖s‖ + 1) * 2 ^ (σ + 2)) * (1 / 2) + 2 ^ (σ + 1) * D₁ := by
          gcongr
          · exact (hsinc t ht).2.2.1
          · exact (hsinc t ht).2.2.2.1
      _ ≤ ((‖s‖ + 2) ^ 2 * 2 ^ (σ + 2)) * (1 / 2) + 2 ^ (σ + 1) * (‖s‖ + 2) ^ 2 * D₁ := by
          gcongr
          exact le_mul_of_one_le_right (by positivity) h1_sq
      _ = C₁ * (‖s‖ + 2) ^ 2 := by dsimp [C₁]; ring
  have hH''_bd : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ‖H'' t‖ ≤ C₂ * (‖s‖ + 2) ^ 2 := by
    intro t ht
    have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hq0 := norm_diffKernel_le 0 (α := -s - 1) (by simp [hs_re]; linarith) m ht_abs
    have hq1 := norm_diffKernel_le 1 (α := -s - 2) (by simp [hs_re]; linarith) m ht_abs
    have hq2 := norm_diffKernel_le 2 (α := -s - 3) (by simp [hs_re]; linarith) m ht_abs
    have hre0 : -(-s - 1).re = σ + 1 := by simp [hs_re]; ring
    have hre1 : -(-s - 2).re = σ + 2 := by simp [hs_re]; ring
    have hre2 : -(-s - 3).re = σ + 3 := by simp [hs_re]; ring
    have hq0' : ‖Q₀ t‖ ≤ 2 ^ (σ + 1) := by dsimp [Q₀]; rwa [hre0] at hq0
    have hq1' : ‖Q₁ t‖ ≤ (‖s‖ + 1) * 2 ^ (σ + 2) := by
      dsimp [Q₁]; rw [norm_mul]; rw [hre1] at hq1
      exact mul_le_mul hs1_le hq1 (norm_nonneg _) (by positivity)
    have hq2' : ‖Q₂ t‖ ≤ (‖s‖ + 1) * (‖s‖ + 2) * 2 ^ (σ + 3) := by
      dsimp [Q₂]; rw [norm_mul, norm_mul]
      have hq2'' : ‖diffKernel 2 (-s - 3) m t‖ ≤ 2 ^ (σ + 3) := by rwa [hre2] at hq2
      calc ‖(-s - 1) / (m : ℂ)‖ * (‖(-s - 2) / (m : ℂ)‖ * ‖diffKernel 2 (-s - 3) m t‖)
          ≤ (‖s‖ + 1) * ((‖s‖ + 2) * 2 ^ (σ + 3)) := by gcongr
        _ = (‖s‖ + 1) * (‖s‖ + 2) * 2 ^ (σ + 3) := by ring
    have hs12_sq : (‖s‖ + 1) * (‖s‖ + 2) ≤ (‖s‖ + 2) ^ 2 := by nlinarith [norm_nonneg s]
    have hs1_sq : ‖s‖ + 1 ≤ (‖s‖ + 2) ^ 2 := by nlinarith [norm_nonneg s]
    have h1_sq : (1 : ℝ) ≤ (‖s‖ + 2) ^ 2 := by nlinarith [norm_nonneg s]
    dsimp [H'']
    calc ‖Q₂ t * (sincPiInv t : ℂ) + 2 * (Q₁ t * ((deriv sincPiInv t : ℝ) : ℂ)) +
            Q₀ t * ((iteratedDeriv 2 sincPiInv t : ℝ) : ℂ)‖
        ≤ ‖Q₂ t‖ * |sincPiInv t| + 2 * (‖Q₁ t‖ * |deriv sincPiInv t|) +
            ‖Q₀ t‖ * |iteratedDeriv 2 sincPiInv t| := by
          refine (norm_add_le _ _).trans ?_
          refine add_le_add ((norm_add_le _ _).trans ?_) ?_
          · simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]; rfl
          · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; rfl
      _ ≤ ((‖s‖ + 1) * (‖s‖ + 2) * 2 ^ (σ + 3)) * (1 / 2) +
            2 * (((‖s‖ + 1) * 2 ^ (σ + 2)) * D₁) + 2 ^ (σ + 1) * D₂ := by
          gcongr
          · exact (hsinc t ht).2.2.1
          · exact (hsinc t ht).2.2.2.1
          · exact (hsinc t ht).2.2.2.2
      _ ≤ ((‖s‖ + 2) ^ 2 * 2 ^ (σ + 3)) * (1 / 2) +
            2 * (((‖s‖ + 2) ^ 2 * 2 ^ (σ + 2)) * D₁) +
            2 ^ (σ + 1) * (‖s‖ + 2) ^ 2 * D₂ := by
          gcongr
          exact le_mul_of_one_le_right (by positivity) h1_sq
      _ = C₂ * (‖s‖ + 2) ^ 2 := by dsimp [C₂]; ring
  have hv₂_bd : ∀ t : ℝ, ‖v₂ t‖ ≤ freq⁻¹ := fun t ↦ by
    dsimp [v₂]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hfreq_pos, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hfreq_pos.le) (Real.abs_sin_le_one _)
  have hint2_bd : ‖∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), H'' t * v₂ t‖ ≤
      C₂ * (‖s‖ + 2) ^ 2 * freq⁻¹ := by
    have hint_le : ‖∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), H'' t * v₂ t‖ ≤
        (C₂ * (‖s‖ + 2) ^ 2 * freq⁻¹) * |1 / 2 - (-1 / 2 : ℝ)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
        rw [Set.uIoc_of_le (by norm_num)] at ht
        rw [norm_mul]
        exact mul_le_mul (hH''_bd t ⟨ht.1.le, ht.2⟩) (hv₂_bd t) (norm_nonneg _) (by positivity)
    refine hint_le.trans_eq ?_
    norm_num
  change ‖∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
    Q₀ t * (sincPiInv t : ℂ) * (Real.sin (freq * t) : ℂ)‖ ≤ _
  rw [hibp_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hfreq_pos.le]
  have h1_mem : (1 / 2 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by constructor <;> norm_num
  have h2_mem : (-1 / 2 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by constructor <;> norm_num
  have htri : ‖H' (1 / 2) * v₂ (1 / 2) - H' (-1 / 2) * v₂ (-1 / 2) -
        ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), H'' t * v₂ t‖ ≤
      (2 * C₁ + C₂) * (‖s‖ + 2) ^ 2 * freq⁻¹ := by
    calc ‖H' (1 / 2) * v₂ (1 / 2) - H' (-1 / 2) * v₂ (-1 / 2) -
            ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), H'' t * v₂ t‖
        ≤ ‖H' (1 / 2) * v₂ (1 / 2)‖ + ‖H' (-1 / 2) * v₂ (-1 / 2)‖ +
            ‖∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), H'' t * v₂ t‖ := by
          refine (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (C₁ * (‖s‖ + 2) ^ 2 * freq⁻¹) + (C₁ * (‖s‖ + 2) ^ 2 * freq⁻¹) +
            (C₂ * (‖s‖ + 2) ^ 2 * freq⁻¹) := by
          refine add_le_add (add_le_add ?_ ?_) hint2_bd
          · rw [norm_mul]; exact mul_le_mul (hH'_bd _ h1_mem) (hv₂_bd _) (norm_nonneg _)
              (by positivity)
          · rw [norm_mul]; exact mul_le_mul (hH'_bd _ h2_mem) (hv₂_bd _) (norm_nonneg _)
              (by positivity)
      _ = (2 * C₁ + C₂) * (‖s‖ + 2) ^ 2 * freq⁻¹ := by ring
  calc freq⁻¹ * ‖H' (1 / 2) * v₂ (1 / 2) - H' (-1 / 2) * v₂ (-1 / 2) -
        ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), H'' t * v₂ t‖
      ≤ freq⁻¹ * ((2 * C₁ + C₂) * (‖s‖ + 2) ^ 2 * freq⁻¹) :=
        mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hfreq_pos.le)
    _ = K * (‖s‖ + 2) ^ 2 / (2 * (l : ℝ) + 1) ^ 2 := by
        dsimp [K, freq]; field_simp [Real.pi_ne_zero]

private noncomputable def dirichletTerm (ρ : ℂ) (l : ℕ) (x : ℝ) (m : ℕ+) : ℂ :=
  ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
    (zetaInv (eigenfunctionF ρ) (t * x + (m : ℝ) * x) -
      zetaInv (eigenfunctionF ρ) ((m : ℝ) * x)) *
      ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)

private lemma norm_dirichletTerm_le {ρ : ℂ} (hρ2 : ρ.re < 2) {σ : ℝ} (hσ : max ρ.re 0 < σ) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (l : ℕ) {x : ℝ}, 0 < x → ∀ (m : ℕ+),
      ‖dirichletTerm ρ l x m‖ ≤ A₀ * x ^ (-σ) * (m : ℝ) ^ (-(1 + σ)) / (2 * (l : ℝ) + 1) ^ 2 := by
  have hσ_pos : 0 < σ := (le_max_right ρ.re 0).trans_lt hσ
  have hvi := verticalIntegrable_eigenMellin hρ2 hσ
  have hcpow_int : ∀ {y : ℝ}, 0 < y → Integrable (fun τ : ℝ ↦
      (y : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I)) •
        eigenMellin ρ ((σ : ℂ) + (τ : ℂ) * Complex.I)) volume := fun {y} hy ↦ by
    simp only [smul_eq_mul]
    refine hvi.bdd_mul (c := y ^ (-σ)) ?_ (Filter.Eventually.of_forall fun τ ↦ ?_)
    · exact (Continuous.cpow continuous_const ((continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)).neg) (fun _ ↦
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hy)))).aestronglyMeasurable
    · rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp
  obtain ⟨K, hK_pos, hK⟩ := integral_diffKernel_mul_sincPiInv_mul_sin_le hσ_pos
  have hint_m : ∀ n : ℕ, Integrable (fun τ : ℝ ↦
      ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ ^ n *
        ‖eigenMellin ρ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖) volume :=
    fun n ↦ by simpa [eigenMellin] using (zetaInv_eigenfunctionF_mellin_data hρ2 hσ).2 n
  have hint_poly : Integrable (fun τ : ℝ ↦
      ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ * (‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ + 2) ^ 2 *
        ‖eigenMellin ρ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖) volume := by
    have h1 := ((hint_m 3).add ((hint_m 2).const_mul 4)).add ((hint_m 1).const_mul 4)
    refine h1.congr (Filter.Eventually.of_forall fun τ ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [pow_one]
    ring
  let I_poly : ℝ := ∫ τ : ℝ, ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ *
    (‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ + 2) ^ 2 * ‖eigenMellin ρ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
  let A₀ : ℝ := (2 * Real.pi)⁻¹ * K * max I_poly 1
  refine ⟨A₀, by positivity, fun l {x} hx m ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
  have hf_cont := continuousOn_zetaInv_eigenfunctionF hρ2
  let sFn : ℝ → ℂ := fun τ ↦ (σ : ℂ) + (τ : ℂ) * Complex.I
  let G : ℝ × ℝ → ℂ := fun p ↦
    (((p.1 * x + (m : ℝ) * x : ℝ) : ℂ) ^ (-sFn p.2) -
      (((m : ℝ) * x : ℝ) : ℂ) ^ (-sFn p.2)) *
      eigenMellin ρ (sFn p.2) *
      ((dirichletKernelSum l p.1 : ℝ) : ℂ)
  let μ_t : Measure ℝ := volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))
  have hdir_eq : dirichletTerm ρ l x m = (2 * Real.pi)⁻¹ • ∫ t : ℝ, (∫ τ : ℝ, G (t, τ)) ∂μ_t := by
    have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2) →
        (zetaInv (eigenfunctionF ρ) (t * x + (m : ℝ) * x) -
          zetaInv (eigenfunctionF ρ) ((m : ℝ) * x)) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ) =
        (2 * Real.pi)⁻¹ • ∫ τ : ℝ, G (t, τ) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht0 ht_mem
      rw [Set.uIoc_of_le (by norm_num)] at ht_mem
      have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht_mem.1], ht_mem.2⟩
      have hne_sin : Real.sin (Real.pi * t) ≠ 0 := by
        have hge := two_le_abs_sin_pi_div ht0 ht_abs
        intro hzero; rw [hzero, zero_div, abs_zero] at hge; linarith
      have hker : Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) =
          dirichletKernelSum l t := by
        rw [dirichletKernelSum_def, dirichletKernel_eq l hne_sin]
      have htx_pos : 0 < t * x + (m : ℝ) * x := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr m.pos
        nlinarith [ht_mem.1]
      have hmx_pos : 0 < (m : ℝ) * x := mul_pos hm_pos hx
      have heig : ∀ z : ℂ, mellin liEta z / (z - ρ) = eigenMellin ρ z := fun _ ↦ rfl
      rw [(zetaInv_eigenfunctionF_mellin_data hρ2 hσ).1 _ htx_pos,
        (zetaInv_eigenfunctionF_mellin_data hρ2 hσ).1 _ hmx_pos,
        mellinInv, mellinInv, one_div]
      simp only [heig]
      rw [← smul_sub, ← integral_sub (hcpow_int htx_pos) (hcpow_int hmx_pos),
        hker, Complex.real_smul, Complex.real_smul, mul_assoc, ← integral_mul_const]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
      dsimp [G, sFn]
      ring
    rw [dirichletTerm, intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2), integral_smul]
  have hG_meas : AEStronglyMeasurable G (μ_t.prod volume) := by
    have hs_cont : Continuous (fun p : ℝ × ℝ ↦ -sFn p.2) :=
      (continuous_const.add (Complex.continuous_ofReal.comp continuous_snd |>.mul
        continuous_const)).neg
    have hpow1 : ContinuousOn (fun p : ℝ × ℝ ↦ ((p.1 * x + (m : ℝ) * x : ℝ) : ℂ) ^ (-sFn p.2))
        (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.univ) := by
      refine ContinuousOn.cpow
        (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn hs_cont.continuousOn
        fun p hp ↦ Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr m.pos
      have hpos : 0 < p.1 * x + (m : ℝ) * x := by nlinarith [hp.1.1]
      simpa using hpos
    have hpow2 : ContinuousOn (fun p : ℝ × ℝ ↦ (((m : ℝ) * x : ℝ) : ℂ) ^ (-sFn p.2))
        (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.univ) :=
      ContinuousOn.cpow continuousOn_const hs_cont.continuousOn
        fun _ _ ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using mul_pos hm_pos hx))
    have hcont_m : ContinuousOn (fun p : ℝ × ℝ ↦ eigenMellin ρ (sFn p.2))
        (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.univ) :=
      ((continuous_eigenMellin_vertical hσ).comp continuous_snd).continuousOn
    have hcont_k : ContinuousOn (fun p : ℝ × ℝ ↦ ((dirichletKernelSum l p.1 : ℝ) : ℂ))
        (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.univ) :=
      ((Complex.continuous_ofReal.comp (continuous_dirichletKernelSum l)).comp
        continuous_fst).continuousOn
    have hcont_G : ContinuousOn G (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.univ) :=
      ((hpow1.sub hpow2).mul hcont_m).mul hcont_k
    rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
    exact hcont_G.aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ)
  have : IsFiniteMeasure μ_t :=
    ⟨by dsimp [μ_t]; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let C_G : ℝ := 2 ^ (σ + 1) * x ^ (-σ) * (m : ℝ) ^ (-(1 + σ)) * (1 / 2) * (2 * (l : ℝ) + 1)
  have hτ_int : Integrable (fun τ : ℝ ↦ C_G * (‖sFn τ‖ * ‖eigenMellin ρ (sFn τ)‖)) volume := by
    have h1 := hint_m 1
    simp only [pow_one] at h1
    exact h1.const_mul C_G
  have hG_int : Integrable G (μ_t.prod volume) := by
    refine (hτ_int.comp_snd μ_t).mono' hG_meas ?_
    rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
    refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod MeasurableSet.univ)
      fun p ⟨hp1, _⟩ ↦ ?_
    have ht_abs : |p.1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hp1.1], hp1.2⟩
    let s : ℂ := sFn p.2
    have hmt_pos : 0 < 1 + p.1 / (m : ℝ) := by
      have h := one_add_div_mul_pos_bound (m := m) ht_abs (by norm_num) zero_le_one le_rfl
      linarith [show (p.1 / (m : ℝ)) * 1 = p.1 / (m : ℝ) by ring]
    have htx_eq : ((p.1 * x + (m : ℝ) * x : ℝ) : ℂ) ^ (-s) =
        (x : ℂ) ^ (-s) * (m : ℂ) ^ (-s) * ((1 + p.1 / (m : ℝ) : ℝ) : ℂ) ^ (-s) := by
      have h1 : (p.1 * x + (m : ℝ) * x : ℝ) = (x * (m : ℝ)) * (1 + p.1 / (m : ℝ)) := by
        field_simp [hm_pos.ne']; ring
      rw [h1, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (mul_pos hx hm_pos).le hmt_pos.le,
        Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le hm_pos.le, Complex.ofReal_natCast]
    have hmx_eq : (((m : ℝ) * x : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ (-s) * (m : ℂ) ^ (-s) := by
      rw [mul_comm (m : ℝ) x, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le hm_pos.le,
        Complex.ofReal_natCast]
    have hdiff : ((p.1 * x + (m : ℝ) * x : ℝ) : ℂ) ^ (-s) - (((m : ℝ) * x : ℝ) : ℂ) ^ (-s) =
        (x : ℂ) ^ (-s) * (m : ℂ) ^ (-s) *
          ((-s * ((p.1 : ℂ) / (m : ℂ))) * diffKernel 0 (-s - 1) m p.1) := by
      rw [htx_eq, hmx_eq, ← mul_sub_one, diffKernel_identity s m ht_abs]
    have hQ := norm_diffKernel_le 0 (α := -s - 1) (by
      simp only [s, sFn, Complex.sub_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_zero, add_zero, Complex.one_re]
      linarith) m ht_abs
    have hQ' : ‖diffKernel 0 (-s - 1) m p.1‖ ≤ 2 ^ (σ + 1) := by
      have hre : -(-s - 1).re = σ + 1 := by
        dsimp only [s, sFn]
        simp only [Complex.sub_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
          sub_zero, add_zero, Complex.one_re]
        ring
      rwa [hre] at hQ
    have hxs : ‖(x : ℂ) ^ (-s)‖ = x ^ (-σ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp [s, sFn]
    have hms : ‖(m : ℂ) ^ (-s)‖ = (m : ℝ) ^ (-σ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos]; simp [s, sFn]
    have hmpow : (m : ℝ) ^ (-σ) * (m : ℝ)⁻¹ = (m : ℝ) ^ (-(1 + σ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hm_pos]; congr 1; ring
    have hk_bd : |dirichletKernelSum l p.1| ≤ 2 * (l : ℝ) + 1 :=
      abs_dirichletKernelSum_le l p.1
    dsimp only [G]
    rw [show sFn p.2 = s from rfl, hdiff]
    simp only [norm_mul, hxs, hms, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast]
    calc x ^ (-σ) * (m : ℝ) ^ (-σ) * (‖s‖ * (|p.1| / (m : ℝ)) * ‖diffKernel 0 (-s - 1) m p.1‖) *
          ‖eigenMellin ρ s‖ * |dirichletKernelSum l p.1|
        ≤ x ^ (-σ) * (m : ℝ) ^ (-σ) * (‖s‖ * ((1 / 2) / (m : ℝ)) * 2 ^ (σ + 1)) *
            ‖eigenMellin ρ s‖ * (2 * (l : ℝ) + 1) := by gcongr
      _ = (2 ^ (σ + 1) * x ^ (-σ) * ((m : ℝ) ^ (-σ) * (m : ℝ)⁻¹) * (1 / 2) *
            (2 * (l : ℝ) + 1)) * (‖s‖ * ‖eigenMellin ρ s‖) := by ring
      _ = C_G * (‖sFn p.2‖ * ‖eigenMellin ρ (sFn p.2)‖) := by rw [hmpow]
  have hinner_bd : ∀ τ : ℝ, ‖∫ t : ℝ, G (t, τ) ∂μ_t‖ ≤
      (x ^ (-σ) * (m : ℝ) ^ (-(1 + σ)) * K / (2 * (l : ℝ) + 1) ^ 2) *
        (‖sFn τ‖ * (‖sFn τ‖ + 2) ^ 2 * ‖eigenMellin ρ (sFn τ)‖) := by
    intro τ
    let s : ℂ := sFn τ
    have hinner_eq : (∫ t : ℝ, G (t, τ) ∂μ_t) =
        ((x : ℂ) ^ (-s) * (m : ℂ) ^ (-s) * (-s / (m : ℂ)) * eigenMellin ρ s) *
          ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            diffKernel 0 (-s - 1) m t * (sincPiInv t : ℂ) *
              (Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℂ) := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht0 ht_mem
      rw [Set.uIoc_of_le (by norm_num)] at ht_mem
      have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht_mem.1], ht_mem.2⟩
      have hmt_pos : 0 < 1 + t / (m : ℝ) := by
        have h := one_add_div_mul_pos_bound (m := m) ht_abs (by norm_num) zero_le_one le_rfl
        linarith [show (t / (m : ℝ)) * 1 = t / (m : ℝ) by ring]
      have htx_eq : ((t * x + (m : ℝ) * x : ℝ) : ℂ) ^ (-s) =
          (x : ℂ) ^ (-s) * (m : ℂ) ^ (-s) * ((1 + t / (m : ℝ) : ℝ) : ℂ) ^ (-s) := by
        have h1 : (t * x + (m : ℝ) * x : ℝ) = (x * (m : ℝ)) * (1 + t / (m : ℝ)) := by
          field_simp [hm_pos.ne']; ring
        rw [h1, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg (mul_pos hx hm_pos).le hmt_pos.le,
          Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg hx.le hm_pos.le, Complex.ofReal_natCast]
      have hmx_eq : (((m : ℝ) * x : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ (-s) * (m : ℂ) ^ (-s) := by
        rw [mul_comm (m : ℝ) x, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le hm_pos.le,
          Complex.ofReal_natCast]
      have hdiff : ((t * x + (m : ℝ) * x : ℝ) : ℂ) ^ (-s) - (((m : ℝ) * x : ℝ) : ℂ) ^ (-s) =
          (x : ℂ) ^ (-s) * (m : ℂ) ^ (-s) *
            ((-s * ((t : ℂ) / (m : ℂ))) * diffKernel 0 (-s - 1) m t) := by
        rw [htx_eq, hmx_eq, ← mul_sub_one, diffKernel_identity s m ht_abs]
      have hne_sin : Real.sin (Real.pi * t) ≠ 0 := by
        have hge := two_le_abs_sin_pi_div ht0 ht_abs
        intro hzero; rw [hzero, zero_div, abs_zero] at hge; linarith
      have hker : Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) =
          dirichletKernelSum l t := by
        rw [dirichletKernelSum_def, dirichletKernel_eq l hne_sin]
      have ht_dir : (t : ℂ) * ((dirichletKernelSum l t : ℝ) : ℂ) =
          (sincPiInv t : ℂ) * (Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℂ) := by
        rw [← hker, sincPiInv_eq_div ht0]
        push_cast
        ring
      dsimp only [G]
      rw [show sFn τ = s from rfl, hdiff]
      calc (x : ℂ) ^ (-s) * (m : ℂ) ^ (-s) *
            ((-s * ((t : ℂ) / (m : ℂ))) * diffKernel 0 (-s - 1) m t) *
            eigenMellin ρ s * ((dirichletKernelSum l t : ℝ) : ℂ)
          = ((x : ℂ) ^ (-s) * (m : ℂ) ^ (-s) * (-s / (m : ℂ)) * eigenMellin ρ s) *
              (diffKernel 0 (-s - 1) m t *
                ((t : ℂ) * ((dirichletKernelSum l t : ℝ) : ℂ))) := by ring
        _ = ((x : ℂ) ^ (-s) * (m : ℂ) ^ (-s) * (-s / (m : ℂ)) * eigenMellin ρ s) *
              (diffKernel 0 (-s - 1) m t * (sincPiInv t : ℂ) *
                (Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℂ)) := by
            rw [ht_dir]; ring
    have hK_bd := hK s (by simp [s, sFn]) m l
    have hxs : ‖(x : ℂ) ^ (-s)‖ = x ^ (-σ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp [s, sFn]
    have hms : ‖(m : ℂ) ^ (-s)‖ = (m : ℝ) ^ (-σ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos]; simp [s, sFn]
    have hmpow : (m : ℝ) ^ (-σ) * (m : ℝ)⁻¹ = (m : ℝ) ^ (-(1 + σ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hm_pos]; congr 1; ring
    rw [hinner_eq, norm_mul, norm_mul, norm_mul, norm_mul, hxs, hms, norm_div, norm_neg,
      Complex.norm_natCast]
    calc x ^ (-σ) * (m : ℝ) ^ (-σ) * (‖s‖ / (m : ℝ)) * ‖eigenMellin ρ s‖ *
          ‖∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), diffKernel 0 (-s - 1) m t * (sincPiInv t : ℂ) *
            (Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℂ)‖
        ≤ x ^ (-σ) * (m : ℝ) ^ (-σ) * (‖s‖ / (m : ℝ)) * ‖eigenMellin ρ s‖ *
            (K * (‖s‖ + 2) ^ 2 / (2 * (l : ℝ) + 1) ^ 2) := by gcongr
      _ = (x ^ (-σ) * ((m : ℝ) ^ (-σ) * (m : ℝ)⁻¹) * K / (2 * (l : ℝ) + 1) ^ 2) *
            (‖s‖ * (‖s‖ + 2) ^ 2 * ‖eigenMellin ρ s‖) := by ring
      _ = (x ^ (-σ) * (m : ℝ) ^ (-(1 + σ)) * K / (2 * (l : ℝ) + 1) ^ 2) *
            (‖sFn τ‖ * (‖sFn τ‖ + 2) ^ 2 * ‖eigenMellin ρ (sFn τ)‖) := by rw [hmpow]
  have hτ_int2 : Integrable (fun τ : ℝ ↦ ∫ t : ℝ, G (t, τ) ∂μ_t) volume :=
    hG_int.integral_prod_right
  have hint_bd : (∫ τ : ℝ, ‖∫ t : ℝ, G (t, τ) ∂μ_t‖) ≤
      (x ^ (-σ) * (m : ℝ) ^ (-(1 + σ)) * K / (2 * (l : ℝ) + 1) ^ 2) * I_poly := by
    calc (∫ τ : ℝ, ‖∫ t : ℝ, G (t, τ) ∂μ_t‖)
        ≤ ∫ τ : ℝ, (x ^ (-σ) * (m : ℝ) ^ (-(1 + σ)) * K / (2 * (l : ℝ) + 1) ^ 2) *
            (‖sFn τ‖ * (‖sFn τ‖ + 2) ^ 2 * ‖eigenMellin ρ (sFn τ)‖) :=
          integral_mono hτ_int2.norm (hint_poly.const_mul _) hinner_bd
      _ = (x ^ (-σ) * (m : ℝ) ^ (-(1 + σ)) * K / (2 * (l : ℝ) + 1) ^ 2) * I_poly :=
          integral_const_mul _ _
  rw [hdir_eq, MeasureTheory.integral_integral_swap hG_int, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  calc (2 * Real.pi)⁻¹ * ‖∫ τ : ℝ, ∫ t : ℝ, G (t, τ) ∂μ_t‖
      ≤ (2 * Real.pi)⁻¹ * ∫ τ : ℝ, ‖∫ t : ℝ, G (t, τ) ∂μ_t‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ *
          ((x ^ (-σ) * (m : ℝ) ^ (-(1 + σ)) * K / (2 * (l : ℝ) + 1) ^ 2) * I_poly) :=
        mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ *
          ((x ^ (-σ) * (m : ℝ) ^ (-(1 + σ)) * K / (2 * (l : ℝ) + 1) ^ 2) * max I_poly 1) := by
        gcongr; exact le_max_left _ _
    _ = A₀ * x ^ (-σ) * (m : ℝ) ^ (-(1 + σ)) / (2 * (l : ℝ) + 1) ^ 2 := by
        dsimp [A₀]; ring

private lemma continuousOn_dirichletRemainderSymmetric {ρ : ℂ} (hρ2 : ρ.re < 2) (l : ℕ) :
    ContinuousOn (dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l) (Set.Ioi 0) := by
  let σ : ℝ := max ρ.re 0 + 1
  have hσ : max ρ.re 0 < σ := by dsimp [σ]; linarith
  have hσ1 : (1 : ℝ) ≤ σ := by dsimp [σ]; linarith [le_max_right ρ.re 0]
  have hf_cont : ContinuousOn (zetaInv (eigenfunctionF ρ)) (Set.Ioi 0) :=
    continuousOn_zetaInv_eigenfunctionF hρ2
  obtain ⟨C, _, hC⟩ := norm_zetaInv_eigenfunctionF_sub_le hρ2 hσ
  intro x₀ (hx₀ : 0 < x₀)
  obtain ⟨a, ha0, hax₀⟩ := exists_between hx₀
  have hcont_m : ∀ m : ℕ+, ContinuousOn (fun x : ℝ ↦ dirichletTerm ρ l x m) (Set.Ioi a) := by
    intro m x₁ (hx₁ : a < x₁)
    let M_bd : ℝ := C * a ^ (-σ) * (m : ℝ) ^ (-(1 + σ)) * (1 / 2) * (2 * (l : ℝ) + 1)
    have hball : Set.Ioi a ∈ 𝓝 x₁ := isOpen_Ioi.mem_nhds hx₁
    have hterm_eq : ∀ x : ℝ, dirichletTerm ρ l x m =
        ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          (zetaInv (eigenfunctionF ρ) (t * x + (m : ℝ) * x) -
            zetaInv (eigenfunctionF ρ) ((m : ℝ) * x)) *
            ((dirichletKernelSum l t : ℝ) : ℂ) := by
      intro x
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht0 ht_mem
      rw [Set.uIoc_of_le (by norm_num)] at ht_mem
      have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht_mem.1], ht_mem.2⟩
      have hne_sin : Real.sin (Real.pi * t) ≠ 0 := by
        have hge := two_le_abs_sin_pi_div ht0 ht_abs
        intro hzero; rw [hzero, zero_div, abs_zero] at hge; linarith
      rw [dirichletKernelSum_def, dirichletKernel_eq l hne_sin]
    have hcont_at : ContinuousAt (fun x : ℝ ↦
        ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          (zetaInv (eigenfunctionF ρ) (t * x + (m : ℝ) * x) -
            zetaInv (eigenfunctionF ρ) ((m : ℝ) * x)) *
            ((dirichletKernelSum l t : ℝ) : ℂ)) x₁ := by
      refine intervalIntegral.continuousAt_of_dominated_interval (μ := volume)
        (bound := fun _ : ℝ ↦ M_bd) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [hball] with x (hx : a < x)
        have hcont_t : ContinuousOn (fun t : ℝ ↦
            (zetaInv (eigenfunctionF ρ) (t * x + (m : ℝ) * x) -
              zetaInv (eigenfunctionF ρ) ((m : ℝ) * x)) *
              ((dirichletKernelSum l t : ℝ) : ℂ)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
          refine ContinuousOn.mul ?_
            (Complex.continuous_ofReal.comp (continuous_dirichletKernelSum l)).continuousOn
          refine ContinuousOn.sub ?_ continuousOn_const
          refine hf_cont.comp (by fun_prop) fun t ht ↦ ?_
          have hx0 : 0 < x := ha0.trans hx
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr m.pos
          change 0 < t * x + (m : ℝ) * x
          nlinarith [ht.1]
        rw [Set.uIoc_of_le (by norm_num)]
        exact (hcont_t.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [hball] with x (hx : a < x)
        refine Filter.Eventually.of_forall fun t ht_mem ↦ ?_
        rw [Set.uIoc_of_le (by norm_num)] at ht_mem
        have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht_mem.1], ht_mem.2⟩
        have hx0 : 0 < x := ha0.trans hx
        have hxa : x ^ (-σ) ≤ a ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos ha0 hx.le (by linarith)
        have hbd := hC hx0 m ht_abs
        have hk_bd : ‖((dirichletKernelSum l t : ℝ) : ℂ)‖ ≤ 2 * (l : ℝ) + 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_dirichletKernelSum_le l t
        rw [norm_mul]
        calc ‖zetaInv (eigenfunctionF ρ) (t * x + (m : ℝ) * x) -
              zetaInv (eigenfunctionF ρ) ((m : ℝ) * x)‖ *
              ‖((dirichletKernelSum l t : ℝ) : ℂ)‖
            ≤ (C * x ^ (-σ) * (m : ℝ) ^ (-(1 + σ)) * |t|) * (2 * (l : ℝ) + 1) :=
              mul_le_mul hbd hk_bd (norm_nonneg _) (by positivity)
          _ ≤ (C * a ^ (-σ) * (m : ℝ) ^ (-(1 + σ)) * (1 / 2)) * (2 * (l : ℝ) + 1) := by
              gcongr
          _ = M_bd := by dsimp [M_bd]
      · refine Filter.Eventually.of_forall fun t ht_mem ↦ ?_
        rw [Set.uIoc_of_le (by norm_num)] at ht_mem
        have hx₁_pos : 0 < x₁ := ha0.trans hx₁
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr m.pos
        have htx₁ : 0 < t * x₁ + (m : ℝ) * x₁ := by nlinarith [ht_mem.1]
        have hmx₁ : 0 < (m : ℝ) * x₁ := mul_pos (Nat.cast_pos.mpr m.pos) hx₁_pos
        have hc1 : ContinuousAt (fun x : ℝ ↦ zetaInv (eigenfunctionF ρ) (t * x + (m : ℝ) * x))
            x₁ := (hf_cont.continuousAt (isOpen_Ioi.mem_nhds htx₁)).comp
          (x := x₁) ((continuousAt_const.mul continuousAt_id).add
            (continuousAt_const.mul continuousAt_id))
        have hc2 : ContinuousAt (fun x : ℝ ↦ zetaInv (eigenfunctionF ρ) ((m : ℝ) * x)) x₁ :=
          (hf_cont.continuousAt (isOpen_Ioi.mem_nhds hmx₁)).comp
            (x := x₁) (continuousAt_const.mul continuousAt_id)
        exact (hc1.sub hc2).mul continuousAt_const
    exact (hcont_at.congr (Filter.Eventually.of_forall fun x ↦
      (hterm_eq x).symm)).continuousWithinAt
  have hsum_bd : ∃ M : ℝ, 0 < M ∧ ∀ m : ℕ+, ∀ x ∈ Set.Ioi a,
      ‖dirichletTerm ρ l x m‖ ≤ M * (m : ℝ) ^ (-2 : ℝ) := by
    refine ⟨C * a ^ (-σ) / 2, by positivity, fun m x (hx : a < x) ↦ ?_⟩
    have hx0 : 0 < x := ha0.trans hx
    have hxa : x ^ (-σ) ≤ a ^ (-σ) := Real.rpow_le_rpow_of_nonpos ha0 hx.le (by linarith)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr m.pos
    have hm_rpow : (m : ℝ) ^ (-(1 + σ)) ≤ (m : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
    have hcont_f : ContinuousOn (fun t : ℝ ↦
        (zetaInv (eigenfunctionF ρ) (t * x + (m : ℝ) * x) -
          zetaInv (eigenfunctionF ρ) ((m : ℝ) * x)) *
          ((dirichletKernelSum l t : ℝ) : ℂ)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
      refine ContinuousOn.mul ?_
        (Complex.continuous_ofReal.comp (continuous_dirichletKernelSum l)).continuousOn
      refine ContinuousOn.sub ?_ continuousOn_const
      refine hf_cont.comp (by fun_prop) fun t ht ↦ ?_
      change 0 < t * x + (m : ℝ) * x
      nlinarith [ht.1]
    have hint_ivl : IntervalIntegrable (fun t : ℝ ↦
        ‖(zetaInv (eigenfunctionF ρ) (t * x + (m : ℝ) * x) -
            zetaInv (eigenfunctionF ρ) ((m : ℝ) * x)) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) /
            Real.sin (Real.pi * t) : ℝ) : ℂ)‖) volume (-1 / 2) (1 / 2) := by
      refine (hcont_f.norm.intervalIntegrable_of_Icc (by norm_num)).congr_ae ?_
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))),
        ae_restrict_mem measurableSet_uIoc] with t ht0 ht_mem
      rw [Set.uIoc_of_le (by norm_num), Set.mem_Ioc] at ht_mem
      have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht_mem.1], ht_mem.2⟩
      have hne_sin : Real.sin (Real.pi * t) ≠ 0 := by
        have hge := two_le_abs_sin_pi_div ht0 ht_abs
        intro hzero; rw [hzero, zero_div, abs_zero] at hge; linarith
      change ‖(zetaInv (eigenfunctionF ρ) (t * x + (m : ℝ) * x) -
          zetaInv (eigenfunctionF ρ) ((m : ℝ) * x)) *
          ((dirichletKernelSum l t : ℝ) : ℂ)‖ = _
      rw [dirichletKernelSum_def, dirichletKernel_eq l hne_sin]
    have hae_le : ∀ᵐ t ∂(volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))),
        ‖(zetaInv (eigenfunctionF ρ) (t * x + (m : ℝ) * x) -
            zetaInv (eigenfunctionF ρ) ((m : ℝ) * x)) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) /
            Real.sin (Real.pi * t) : ℝ) : ℂ)‖ ≤
          (C * a ^ (-σ) / 2) * (m : ℝ) ^ (-2 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with t ht_mem ht0
      have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht_mem.1], ht_mem.2⟩
      have hsin_ge := two_le_abs_sin_pi_div ht0 ht_abs
      have ht_pos : 0 < |t| := abs_pos.mpr ht0
      have hsin_abs : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
        rwa [abs_div, le_div_iff₀ ht_pos] at hsin_ge
      have hker_le : |Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t)| ≤
          1 / (2 * |t|) := by
        rw [abs_div]
        exact div_le_div₀ zero_le_one (Real.abs_sin_le_one _) (by positivity) hsin_abs
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖zetaInv (eigenfunctionF ρ) (t * x + (m : ℝ) * x) -
            zetaInv (eigenfunctionF ρ) ((m : ℝ) * x)‖ *
            |Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t)|
          ≤ (C * x ^ (-σ) * (m : ℝ) ^ (-(1 + σ)) * |t|) * (1 / (2 * |t|)) :=
            mul_le_mul (hC hx0 m ht_abs) hker_le (abs_nonneg _) (by positivity)
        _ = (C * x ^ (-σ) / 2) * (m : ℝ) ^ (-(1 + σ)) := by
            field_simp [ht_pos.ne']
        _ ≤ (C * a ^ (-σ) / 2) * (m : ℝ) ^ (-2 : ℝ) := by
            have hmul : C * x ^ (-σ) / 2 ≤ C * a ^ (-σ) / 2 := by gcongr
            exact mul_le_mul hmul hm_rpow (by positivity) (by positivity)
    refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
    have hmono := intervalIntegral.integral_mono_ae_restrict (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
      hint_ivl intervalIntegrable_const hae_le
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  obtain ⟨M, _, hM⟩ := hsum_bd
  have hcont_tsum : ContinuousOn (fun x : ℝ ↦ ∑' m : ℕ+, dirichletTerm ρ l x m) (Set.Ioi a) :=
    continuousOn_tsum hcont_m (summable_pnat_rpow_neg_two.mul_left M) fun m x hx ↦
      (hM m x hx).trans_eq (by ring)
  exact ((hcont_tsum.continuousAt (isOpen_Ioi.mem_nhds hax₀)).continuousWithinAt).congr
    (fun x _ ↦ dirichletRemainderSymmetric_def _ l x)
    (dirichletRemainderSymmetric_def _ l x₀)

private lemma norm_dirichletRemainderSymmetric_le_of_abscissa {ρ : ℂ} (hρ2 : ρ.re < 2)
    {σ : ℝ} (hσ : max ρ.re 0 < σ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (l : ℕ) {x : ℝ}, 0 < x →
      ‖dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l x‖ ≤
        A * x ^ (-σ) / (2 * (l : ℝ) + 1) ^ 2 := by
  have hσ_pos : 0 < σ := (le_max_right ρ.re 0).trans_lt hσ
  obtain ⟨A₀, hA₀_pos, hA₀⟩ := norm_dirichletTerm_le hρ2 hσ
  have hsum_pnat : Summable (fun m : ℕ+ ↦ (m : ℝ) ^ (-(1 + σ))) :=
    summable_pnat_rpow_neg (by linarith)
  let S : ℝ := ∑' m : ℕ+, (m : ℝ) ^ (-(1 + σ))
  have hS_pos : 0 < S := hsum_pnat.tsum_pos
    (fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) 1
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (1 : ℕ+).pos) _)
  refine ⟨A₀ * S, mul_pos hA₀_pos hS_pos, fun l {x} hx ↦ ?_⟩
  rw [dirichletRemainderSymmetric_def]
  have hterm : ∀ m : ℕ+, ‖dirichletTerm ρ l x m‖ ≤
      (A₀ * x ^ (-σ) / (2 * (l : ℝ) + 1) ^ 2) * (m : ℝ) ^ (-(1 + σ)) := fun m ↦
    (hA₀ l hx m).trans_eq (by ring)
  have hsum_norm : Summable (fun m : ℕ+ ↦ ‖dirichletTerm ρ l x m‖) :=
    (hsum_pnat.mul_left (A₀ * x ^ (-σ) / (2 * (l : ℝ) + 1) ^ 2)).of_norm_bounded
      (fun m ↦ by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hterm m)
  refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
  refine (hsum_norm.tsum_mono (hsum_pnat.mul_left _) hterm).trans_eq ?_
  rw [tsum_mul_left]
  dsimp [S]
  ring

/-- **Lemma 3.2**: $L^2(0, \infty)$ bound for the Dirichlet remainder of
$Z^{-1}F_\rho$ when $\mathrm{Re}\,\rho < 1/2$, proving the decay $O((2l + 1)^{-4})$. -/
theorem lem3_2 {ρ : ℂ} (hρ : ρ.re < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ,
      IntegrableOn (fun x : ℝ ↦
        ‖∑' m : ℕ+, ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          (zetaInv (eigenfunctionF ρ) (t * x + (m : ℝ) * x) -
            zetaInv (eigenfunctionF ρ) ((m : ℝ) * x)) *
            ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) /
              Real.sin (Real.pi * t) : ℝ) : ℂ)‖ ^ 2)
        (Set.Ioi 0) ∧
      (∫ x in Set.Ioi (0 : ℝ),
        ‖∑' m : ℕ+, ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          (zetaInv (eigenfunctionF ρ) (t * x + (m : ℝ) * x) -
            zetaInv (eigenfunctionF ρ) ((m : ℝ) * x)) *
            ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) /
              Real.sin (Real.pi * t) : ℝ) : ℂ)‖ ^ 2) ≤
        C / (2 * (l : ℝ) + 1) ^ 4 := by
  have hρ2 : ρ.re < 2 := by linarith
  let σ₁ : ℝ := (max ρ.re 0 + 1 / 2) / 2
  have hσ₁ : max ρ.re 0 < σ₁ := by
    dsimp [σ₁]; linarith [max_lt hρ (by norm_num : (0 : ℝ) < 1 / 2)]
  have hσ₁_lt : σ₁ < 1 / 2 := by
    dsimp [σ₁]; linarith [max_lt hρ (by norm_num : (0 : ℝ) < 1 / 2)]
  have hσ₂ : max ρ.re 0 < (1 : ℝ) := lt_trans (max_lt hρ (by norm_num : (0 : ℝ) < 1 / 2))
    (by norm_num)
  obtain ⟨A₁, hA₁_pos, hA₁⟩ := norm_dirichletRemainderSymmetric_le_of_abscissa hρ2 hσ₁
  obtain ⟨A₂, hA₂_pos, hA₂⟩ := norm_dirichletRemainderSymmetric_le_of_abscissa hρ2 hσ₂
  have hrpow₁_int : IntegrableOn (fun x : ℝ ↦ x ^ (-2 * σ₁)) (Set.Ioc 0 1) := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (by linarith : -1 < -2 * σ₁)
    rwa [intervalIntegrable_iff, Set.uIoc_of_le zero_le_one] at h
  have hrpow₂_int : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
  let I₁ : ℝ := ∫ x in Set.Ioc (0 : ℝ) 1, x ^ (-2 * σ₁)
  let I₂ : ℝ := ∫ x in Set.Ioi (1 : ℝ), x ^ (-2 : ℝ)
  let C : ℝ := max (A₁ ^ 2 * I₁ + A₂ ^ 2 * I₂) 1
  refine ⟨C, by positivity, fun l ↦ ?_⟩
  change IntegrableOn
    (fun x : ℝ ↦ ‖dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l x‖ ^ 2)
    (Set.Ioi 0) ∧
    (∫ x in Set.Ioi (0 : ℝ),
      ‖dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l x‖ ^ 2) ≤
      C / (2 * (l : ℝ) + 1) ^ 4
  have hmeas_sq : AEStronglyMeasurable
      (fun x : ℝ ↦ ‖dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l x‖ ^ 2)
      (volume.restrict (Set.Ioi 0)) :=
    ((continuous_norm.comp_continuousOn
      (continuousOn_dirichletRemainderSymmetric hρ2 l)).pow 2).aestronglyMeasurable
      measurableSet_Ioi
  have hbot : IntegrableOn
      (fun x : ℝ ↦ ‖dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l x‖ ^ 2)
      (Set.Ioc 0 1) := by
    refine (hrpow₁_int.const_mul (A₁ ^ 2 / (2 * (l : ℝ) + 1) ^ 4)).mono'
      (hmeas_sq.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x ⟨(hx0 : 0 < x), _⟩ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hnn1 : 0 ≤ A₁ * x ^ (-σ₁) / (2 * (l : ℝ) + 1) ^ 2 := by positivity
    have hnn2 := norm_nonneg (dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l x)
    have h1 := sq_le_sq' (by linarith [hnn1, hnn2]) (hA₁ l hx0)
    have hpow : (x ^ (-σ₁)) ^ 2 = x ^ (-2 * σ₁) := by
      rw [← Real.rpow_natCast (x ^ (-σ₁)) 2, ← Real.rpow_mul hx0.le]
      congr 1; ring
    refine h1.trans_eq ?_
    rw [div_pow, mul_pow, hpow]
    ring
  have htop : IntegrableOn
      (fun x : ℝ ↦ ‖dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l x‖ ^ 2)
      (Set.Ioi 1) := by
    refine (hrpow₂_int.const_mul (A₂ ^ 2 / (2 * (l : ℝ) + 1) ^ 4)).mono'
      (hmeas_sq.mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi zero_le_one) le_rfl))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx1 : 1 < x) ↦ ?_)
    have hx0 : 0 < x := zero_lt_one.trans hx1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hnn1 : 0 ≤ A₂ * x ^ (-1 : ℝ) / (2 * (l : ℝ) + 1) ^ 2 := by positivity
    have hnn2 := norm_nonneg (dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l x)
    have h1 := sq_le_sq' (by linarith [hnn1, hnn2]) (hA₂ l hx0)
    have hpow : (x ^ (-1 : ℝ)) ^ 2 = x ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast (x ^ (-1 : ℝ)) 2, ← Real.rpow_mul hx0.le]
      congr 1; ring
    refine h1.trans_eq ?_
    rw [div_pow, mul_pow, hpow]
    ring
  have hint_all : IntegrableOn
      (fun x : ℝ ↦ ‖dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l x‖ ^ 2)
      (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hbot.union htop
  refine ⟨hint_all, ?_⟩
  have hbot_int :
      (∫ x in Set.Ioc (0 : ℝ) 1,
        ‖dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l x‖ ^ 2) ≤
      (A₁ ^ 2 * I₁) / (2 * (l : ℝ) + 1) ^ 4 := by
    have hm := setIntegral_mono_on hbot (hrpow₁_int.const_mul (A₁ ^ 2 / (2 * (l : ℝ) + 1) ^ 4))
      measurableSet_Ioc fun x ⟨(hx0 : 0 < x), _⟩ ↦ by
        have hnn1 : 0 ≤ A₁ * x ^ (-σ₁) / (2 * (l : ℝ) + 1) ^ 2 := by positivity
        have hnn2 := norm_nonneg (dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l x)
        have h1 := sq_le_sq' (by linarith [hnn1, hnn2]) (hA₁ l hx0)
        have hpow : (x ^ (-σ₁)) ^ 2 = x ^ (-2 * σ₁) := by
          rw [← Real.rpow_natCast (x ^ (-σ₁)) 2, ← Real.rpow_mul hx0.le]
          congr 1; ring
        refine h1.trans_eq ?_
        rw [div_pow, mul_pow, hpow]
        ring
    refine hm.trans_eq ?_
    rw [integral_const_mul]
    dsimp [I₁]; ring
  have htop_int :
      (∫ x in Set.Ioi (1 : ℝ),
        ‖dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l x‖ ^ 2) ≤
      (A₂ ^ 2 * I₂) / (2 * (l : ℝ) + 1) ^ 4 := by
    have hm := setIntegral_mono_on htop (hrpow₂_int.const_mul (A₂ ^ 2 / (2 * (l : ℝ) + 1) ^ 4))
      measurableSet_Ioi fun x (hx1 : 1 < x) ↦ by
        have hx0 : 0 < x := zero_lt_one.trans hx1
        have hnn1 : 0 ≤ A₂ * x ^ (-1 : ℝ) / (2 * (l : ℝ) + 1) ^ 2 := by positivity
        have hnn2 := norm_nonneg (dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l x)
        have h1 := sq_le_sq' (by linarith [hnn1, hnn2]) (hA₂ l hx0)
        have hpow : (x ^ (-1 : ℝ)) ^ 2 = x ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast (x ^ (-1 : ℝ)) 2, ← Real.rpow_mul hx0.le]
          congr 1; ring
        refine h1.trans_eq ?_
        rw [div_pow, mul_pow, hpow]
        ring
    refine hm.trans_eq ?_
    rw [integral_const_mul]
    dsimp [I₂]; ring
  have hunion :
      (∫ x in Set.Ioi (0 : ℝ),
        ‖dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l x‖ ^ 2) =
      (∫ x in Set.Ioc (0 : ℝ) 1,
        ‖dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l x‖ ^ 2) +
        ∫ x in Set.Ioi (1 : ℝ),
          ‖dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l x‖ ^ 2 := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hbot htop
  rw [hunion]
  calc (∫ x in Set.Ioc (0 : ℝ) 1,
        ‖dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l x‖ ^ 2) +
        ∫ x in Set.Ioi (1 : ℝ),
          ‖dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l x‖ ^ 2
      ≤ (A₁ ^ 2 * I₁) / (2 * (l : ℝ) + 1) ^ 4 + (A₂ ^ 2 * I₂) / (2 * (l : ℝ) + 1) ^ 4 :=
        add_le_add hbot_int htop_int
    _ = (A₁ ^ 2 * I₁ + A₂ ^ 2 * I₂) / (2 * (l : ℝ) + 1) ^ 4 := by ring
    _ ≤ C / (2 * (l : ℝ) + 1) ^ 4 := by gcongr; exact le_max_left _ _

/-- The $L^2(0, \infty)$ membership and $O((2l + 1)^{-2})$ norm bound for the Dirichlet
remainder $R(Z^{-1}F_\rho, \cdot)$ when $\mathrm{Re}\,\rho < 1/2$. -/
theorem lem3_2_memLp {ρ : ℂ} (hρ : ρ.re < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ,
      MemLp (dirichletRemainder (zetaInv (eigenfunctionF ρ)) l) 2
        (volume.restrict (Set.Ioi 0)) ∧
      (eLpNorm (dirichletRemainder (zetaInv (eigenfunctionF ρ)) l) 2
        (volume.restrict (Set.Ioi 0))).toReal ≤ C / (2 * (l : ℝ) + 1) ^ 2 := by
  have hρ2 : ρ.re < 2 := by linarith
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := lem3_2 hρ
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀_pos, fun l ↦ ?_⟩
  obtain ⟨hsq_int, hsq_le⟩ := hC₀ l
  change IntegrableOn
    (fun x : ℝ ↦ ‖dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l x‖ ^ 2)
    (Set.Ioi 0) at hsq_int
  change (∫ x in Set.Ioi (0 : ℝ),
    ‖dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l x‖ ^ 2) ≤
    C₀ / (2 * (l : ℝ) + 1) ^ 4 at hsq_le
  have heq : dirichletRemainder (zetaInv (eigenfunctionF ρ)) l =ᵐ[volume.restrict (Set.Ioi 0)]
      dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun _ hx ↦
      dirichletRemainder_zetaInv_eigenfunctionF_eq_symmetric hρ2 l hx
  have hT_meas : AEStronglyMeasurable
      (dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l)
      (volume.restrict (Set.Ioi 0)) :=
    (continuousOn_dirichletRemainderSymmetric hρ2 l).aestronglyMeasurable measurableSet_Ioi
  have hmem_sym : MemLp (dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l) 2
      (volume.restrict (Set.Ioi 0)) :=
    (memLp_two_iff_integrable_sq_norm hT_meas).mpr hsq_int
  have hmem : MemLp (dirichletRemainder (zetaInv (eigenfunctionF ρ)) l) 2
      (volume.restrict (Set.Ioi 0)) :=
    hmem_sym.ae_eq heq.symm
  refine ⟨hmem, ?_⟩
  have heLp_sym :
      (eLpNorm (dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l) 2
        (volume.restrict (Set.Ioi 0))).toReal =
      Real.sqrt (∫ x in Set.Ioi (0 : ℝ),
        ‖dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l x‖ ^ 2) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hT_meas,
      ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow]
    congr 1
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hT_meas.norm.pow 2)]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [← Real.rpow_natCast
        (‖dirichletRemainderSymmetric (zetaInv (eigenfunctionF ρ)) l x‖) 2,
      Nat.cast_ofNat, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      ofReal_norm]
  rw [eLpNorm_congr_ae heq, heLp_sym]
  refine (Real.sqrt_le_sqrt hsq_le).trans_eq ?_
  rw [Real.sqrt_div hC₀_pos.le,
    show (2 * (l : ℝ) + 1) ^ 4 = ((2 * (l : ℝ) + 1) ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

end Papers.arxiv_2404_11902
