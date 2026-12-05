module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Peraza, Martin Reiris, "Static
   vacuum 3+1 black holes that cannot be put into stationary rotation", arXiv:2407.16960 (v1),
   https://arxiv.org/abs/2407.16960. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2407_16960.WeylBochnerIdentities
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.PathELength
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-!
# Conformal Boundary Distance and Complete Cutoff Plane Metrics

This module develops the Riemannian conformal distance $d((z, \rho), \partial S)$ (`distBdy`) to
the inner axis/horizon boundary $\partial S = \{\rho = 0\}$ on the quotient 2-manifold
$(S = S^1_L \times \mathbb{R}^+, q = e^{2\gamma}(dz^2 + d\rho^2))$ of a periodic stationary
axisymmetric vacuum black hole (`PeriodicStationaryAxisymmetricBlackHole`), together with the
complete conformal model metric on `WithLp 2 (ℝ × ℝ)` induced by any globally $C^\infty$, bounded
function $\hat\gamma : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ via `TauCeti`.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2407_16960

open Bundle Filter Manifold MeasureTheory Real Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

/-! ### 1. Smooth curve reparametrization, concatenation, and boundary-circle distance -/

/-- Admissible $C^1$ path on $[0, 1]$ inside $\mathbb{R} \times (0, \infty)$ joining $(z, \rho)$
to the inner coordinate circle $\{\rho' = \varepsilon\}$. -/
def AdmissibleCurveToCircle (ε z ρ : ℝ) (σ : ℝ → ℝ × ℝ) : Prop :=
  ContDiff ℝ 1 σ ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 < (σ t).2) ∧ σ 0 = (z, ρ) ∧ (σ 1).2 = ε

/-- Monotone smooth transition reparametrization $\tau(t) = \mathrm{smoothTransition}(3t - 1)$
that equals $0$ on $(-\infty, 1/3]$ and $1$ on $[2/3, \infty)$. -/
def smoothReparam (t : ℝ) : ℝ :=
  Real.smoothTransition (3 * t - 1)

theorem contDiff_smoothReparam {n : ℕ∞} : ContDiff ℝ n smoothReparam :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem smoothReparam_zero_of_le {t : ℝ} (ht : t ≤ 1 / 3) : smoothReparam t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem smoothReparam_one_of_ge {t : ℝ} (ht : 2 / 3 ≤ t) : smoothReparam t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem smoothReparam_mem_Icc (t : ℝ) : smoothReparam t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem monotone_smoothReparam : Monotone smoothReparam :=
  Real.smoothTransition.monotone.comp fun _ _ h ↦ by linarith

theorem deriv_smoothReparam_nonneg (t : ℝ) : 0 ≤ deriv smoothReparam t :=
  monotone_smoothReparam.deriv_nonneg

theorem conformalSpeed_continuous (gamma : ℝ → ℝ → ℝ)
    (hg : ContinuousOn (Function.uncurry gamma) (univ ×ˢ Ioi 0))
    {σ : ℝ → ℝ × ℝ} (hσ : ContDiff ℝ 1 σ) (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (σ t).2) :
    ContinuousOn
      (fun t ↦ exp (gamma (σ t).1 (σ t).2) *
        Real.sqrt (deriv (Prod.fst ∘ σ) t ^ 2 + deriv (Prod.snd ∘ σ) t ^ 2))
      (Icc 0 1) := by
  have h1 : ContDiff ℝ 1 (Prod.fst ∘ σ) := contDiff_fst.comp hσ
  have h2 : ContDiff ℝ 1 (Prod.snd ∘ σ) := contDiff_snd.comp hσ
  have hg_on : ContinuousOn (fun t ↦ gamma (σ t).1 (σ t).2) (Icc 0 1) :=
    hg.comp hσ.continuous.continuousOn fun t ht ↦ ⟨trivial, hpos t ht⟩
  exact (Real.continuous_exp.comp_continuousOn hg_on).mul
    (Real.continuous_sqrt.comp
      (((h1.continuous_deriv le_rfl).pow 2).add ((h2.continuous_deriv le_rfl).pow 2))).continuousOn

/-- Truncating and smoothly reparametrizing a $C^1$ curve $\sigma$ onto a subinterval
$[a, b] \subseteq [0, 1]$ ($a \le b$) produces a globally $C^1$ curve on $[0, 1]$ whose
conformal arc length equals the integral of the conformal speed over $[a, b]$. -/
theorem conformalArcLength_subsegment {gamma : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry gamma) (univ ×ˢ Ioi 0))
    {σ : ℝ → ℝ × ℝ} (hσ : ContDiff ℝ 1 σ) (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (σ t).2)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    let φ : ℝ → ℝ := fun s ↦ a + (b - a) * smoothReparam s
    ContDiff ℝ 1 (σ ∘ φ) ∧
      (∀ s, φ s ∈ Icc a b) ∧
      (σ ∘ φ) 0 = σ a ∧ (σ ∘ φ) 1 = σ b ∧
      conformalArcLength gamma (σ ∘ φ) =
        ∫ t in a..b, exp (gamma (σ t).1 (σ t).2) *
          Real.sqrt (deriv (Prod.fst ∘ σ) t ^ 2 + deriv (Prod.snd ∘ σ) t ^ 2) := by
  intro φ
  have hφ_cd : ContDiff ℝ ∞ φ :=
    contDiff_const.add (contDiff_const.mul contDiff_smoothReparam)
  have hφ_mem : ∀ s, φ s ∈ Icc a b := fun s ↦ by
    have hs := smoothReparam_mem_Icc s
    exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hφ0 : φ 0 = a := by
    dsimp only [φ]; rw [smoothReparam_zero_of_le (by norm_num), mul_zero, add_zero]
  have hφ1 : φ 1 = b := by
    dsimp only [φ]; rw [smoothReparam_one_of_ge (by norm_num), mul_one, add_sub_cancel]
  refine ⟨hσ.comp (hφ_cd.of_le (by simp)), hφ_mem,
    by simp only [Function.comp_apply, hφ0], by simp only [Function.comp_apply, hφ1], ?_⟩
  have hφ_deriv_nn : ∀ s, 0 ≤ deriv φ s := fun s ↦ by
    have hd : HasDerivAt φ ((b - a) * deriv smoothReparam s) s :=
      (((contDiff_smoothReparam (n := 1)).differentiable
        one_ne_zero s).hasDerivAt.const_mul (b - a)).const_add a
    rw [hd.deriv]
    exact mul_nonneg (sub_nonneg.mpr hab) (deriv_smoothReparam_nonneg s)
  let F : ℝ → ℝ := fun t ↦ exp (gamma (σ t).1 (σ t).2) *
    Real.sqrt (deriv (Prod.fst ∘ σ) t ^ 2 + deriv (Prod.snd ∘ σ) t ^ 2)
  have hF_cont : ContinuousOn F (φ '' uIcc 0 1) :=
    (conformalSpeed_continuous gamma hg hσ hpos).mono
      (by rintro _ ⟨s, _, rfl⟩; exact (Icc_subset_Icc ha hb) (hφ_mem s))
  have hcomp := intervalIntegral.integral_comp_mul_deriv'
    (f := φ) (f' := deriv φ) (g := F) (a := 0) (b := 1)
    (fun s _ ↦ (hφ_cd.differentiable (by simp) s).hasDerivAt)
    (hφ_cd.continuous_deriv (by simp)).continuousOn hF_cont
  rw [hφ0, hφ1] at hcomp
  rw [← hcomp, conformalArcLength_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have h1 : deriv (Prod.fst ∘ (σ ∘ φ)) s = deriv (Prod.fst ∘ σ) (φ s) * deriv φ s :=
    deriv_comp s ((contDiff_fst.comp hσ).differentiable one_ne_zero (φ s))
      (hφ_cd.differentiable (by simp) s)
  have h2 : deriv (Prod.snd ∘ (σ ∘ φ)) s = deriv (Prod.snd ∘ σ) (φ s) * deriv φ s :=
    deriv_comp s ((contDiff_snd.comp hσ).differentiable one_ne_zero (φ s))
      (hφ_cd.differentiable (by simp) s)
  rw [h1, h2]
  have hsq : (deriv (Prod.fst ∘ σ) (φ s) * deriv φ s) ^ 2 +
      (deriv (Prod.snd ∘ σ) (φ s) * deriv φ s) ^ 2 =
      deriv φ s ^ 2 * (deriv (Prod.fst ∘ σ) (φ s) ^ 2 + deriv (Prod.snd ∘ σ) (φ s) ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hφ_deriv_nn s)]
  dsimp only [F, Function.comp_apply]
  ring

/-- Smooth concatenation of two $C^1$ curves $\sigma_1, \sigma_2$ on $[0, 1]$ with
$\sigma_1(1) = \sigma_2(0)$, preserving $C^1$ regularity and summing conformal arc lengths. -/
theorem exists_concat_admissible {gamma : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry gamma) (univ ×ˢ Ioi 0))
    {σ₁ σ₂ : ℝ → ℝ × ℝ} (hσ₁ : ContDiff ℝ 1 σ₁) (hσ₂ : ContDiff ℝ 1 σ₂)
    (hpos₁ : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (σ₁ t).2)
    (hpos₂ : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (σ₂ t).2)
    (hjoin : σ₁ 1 = σ₂ 0) :
    ∃ η : ℝ → ℝ × ℝ, ContDiff ℝ 1 η ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < (η t).2) ∧
      η 0 = σ₁ 0 ∧ η 1 = σ₂ 1 ∧
      conformalArcLength gamma η =
        conformalArcLength gamma σ₁ + conformalArcLength gamma σ₂ := by
  obtain ⟨hα_cd, hα_mem, hα0, hα1, hα_len⟩ :=
    conformalArcLength_subsegment hg hσ₁ hpos₁ le_rfl zero_le_one le_rfl
  obtain ⟨hβ_cd, hβ_mem, hβ0, hβ1, hβ_len⟩ :=
    conformalArcLength_subsegment hg hσ₂ hpos₂ le_rfl zero_le_one le_rfl
  simp only [zero_add, sub_zero, one_mul] at hα_cd hα0 hα1 hα_len hβ_cd hβ0 hβ1 hβ_len
  let α := σ₁ ∘ smoothReparam
  let β := σ₂ ∘ smoothReparam
  let f : ℝ → ℝ × ℝ := fun t ↦ α (2 * t)
  let g : ℝ → ℝ × ℝ := fun t ↦ β (2 * t - 1)
  let η : ℝ → ℝ × ℝ := piecewise (Iic (1 / 2 : ℝ)) f g
  have hf_cd : ContDiff ℝ 1 f := hα_cd.comp (by fun_prop)
  have hg_cd : ContDiff ℝ 1 g := hβ_cd.comp (by fun_prop)
  have hconst_f : ∀ t, 1 / 3 < t → f t = σ₁ 1 := fun t ht ↦ by
    change σ₁ (smoothReparam (2 * t)) = σ₁ 1
    rw [smoothReparam_one_of_ge (by linarith)]
  have hconst_g : ∀ t, t < 2 / 3 → g t = σ₂ 0 := fun t ht ↦ by
    change σ₂ (smoothReparam (2 * t - 1)) = σ₂ 0
    rw [smoothReparam_zero_of_le (by linarith)]
  have hη_cd : ContDiff ℝ 1 η := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht1 : t < 5 / 12
    · refine hf_cd.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ht1] with s hs
      exact piecewise_eq_of_mem _ _ _ (Set.mem_Iic.mpr (by linarith [Set.mem_Iio.mp hs]))
    · refine hg_cd.contDiffAt.congr_of_eventuallyEq ?_
      have ht_gt : (3 / 8 : ℝ) < t := by linarith
      filter_upwards [Ioi_mem_nhds ht_gt] with s hs
      by_cases hs_le : s ∈ Iic (1 / 2 : ℝ)
      · dsimp only [η]
        rw [piecewise_eq_of_mem _ _ _ hs_le, hconst_f s (by linarith [Set.mem_Ioi.mp hs]),
          hjoin, ← hconst_g s (by linarith [Set.mem_Iic.mp hs_le])]
      · exact piecewise_eq_of_notMem _ _ _ hs_le
  have hη_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (η t).2 := fun t ht ↦ by
    by_cases hs : t ≤ 1 / 2
    · rw [show η t = f t from piecewise_eq_of_mem _ _ _ hs]
      exact hpos₁ _ (smoothReparam_mem_Icc _)
    · rw [show η t = g t from piecewise_eq_of_notMem _ _ _ hs]
      exact hpos₂ _ (smoothReparam_mem_Icc _)
  have hη0 : η 0 = σ₁ 0 := by
    rw [show η 0 = f 0 from piecewise_eq_of_mem _ _ _ (Set.mem_Iic.mpr (by norm_num))]
    dsimp only [f, α, Function.comp_apply]
    rw [mul_zero]; exact hα0
  have hη1 : η 1 = σ₂ 1 := by
    rw [show η 1 = g 1 from piecewise_eq_of_notMem _ _ _ (by rw [Set.mem_Iic]; norm_num)]
    dsimp only [g, β, Function.comp_apply]
    rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num]; exact hβ1
  refine ⟨η, hη_cd, hη_pos, hη0, hη1, ?_⟩
  let S_η : ℝ → ℝ := fun t ↦ exp (gamma (η t).1 (η t).2) *
    Real.sqrt (deriv (Prod.fst ∘ η) t ^ 2 + deriv (Prod.snd ∘ η) t ^ 2)
  have hS_cont : ContinuousOn S_η (Icc 0 1) := conformalSpeed_continuous gamma hg hη_cd hη_pos
  rw [conformalArcLength_def,
    ← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 2 : ℝ))
      ((hS_cont.mono (Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc
        (μ := volume) (by norm_num))
      ((hS_cont.mono (Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc
        (μ := volume) (by norm_num))]
  have h_left : (∫ t in (0 : ℝ)..(1 / 2), S_η t) = conformalArcLength gamma α := by
    have hcongr : (∫ t in (0 : ℝ)..(1 / 2), S_η t) =
        ∫ t in (0 : ℝ)..(1 / 2), exp (gamma (α (2 * t)).1 (α (2 * t)).2) *
          (Real.sqrt (deriv (Prod.fst ∘ α) (2 * t) ^ 2 +
            deriv (Prod.snd ∘ α) (2 * t) ^ 2) * 2) := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hev : η =ᶠ[𝓝 t] f := by
        filter_upwards [Iio_mem_nhds ht.2] with s hs
        exact piecewise_eq_of_mem _ _ _ (le_of_lt hs)
      have hd_mul2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hd1 : deriv (Prod.fst ∘ η) t = deriv (Prod.fst ∘ α) (2 * t) * 2 := by
        rw [(hev.fun_comp Prod.fst).deriv_eq]
        exact (deriv_comp t ((contDiff_fst.comp hα_cd).differentiable one_ne_zero _)
          hd_mul2.differentiableAt).trans (by rw [hd_mul2.deriv])
      have hd2 : deriv (Prod.snd ∘ η) t = deriv (Prod.snd ∘ α) (2 * t) * 2 := by
        rw [(hev.fun_comp Prod.snd).deriv_eq]
        exact (deriv_comp t ((contDiff_snd.comp hα_cd).differentiable one_ne_zero _)
          hd_mul2.differentiableAt).trans (by rw [hd_mul2.deriv])
      dsimp only [S_η]
      rw [hev.eq_of_nhds, hd1, hd2]
      have hsq : (deriv (Prod.fst ∘ α) (2 * t) * 2) ^ 2 +
          (deriv (Prod.snd ∘ α) (2 * t) * 2) ^ 2 =
          4 * (deriv (Prod.fst ∘ α) (2 * t) ^ 2 + deriv (Prod.snd ∘ α) (2 * t) ^ 2) := by ring
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq, Real.sqrt_mul (by norm_num), hsqrt4]
      dsimp only [f]; ring
    rw [hcongr]
    let Fα : ℝ → ℝ := fun u ↦ exp (gamma (α u).1 (α u).2) *
      Real.sqrt (deriv (Prod.fst ∘ α) u ^ 2 + deriv (Prod.snd ∘ α) u ^ 2)
    have hFα_cont : ContinuousOn Fα ((fun s : ℝ ↦ 2 * s) '' uIcc 0 (1 / 2)) := by
      refine (conformalSpeed_continuous gamma hg hα_cd
        fun s _ ↦ hpos₁ _ (smoothReparam_mem_Icc s)).mono ?_
      rintro _ ⟨s, hs, rfl⟩
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), Set.mem_Icc] at hs
      exact Set.mem_Icc.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (f := fun s : ℝ ↦ 2 * s) (f' := fun _ ↦ (2 : ℝ)) (g := Fα) (a := 0) (b := 1 / 2)
      (fun s _ ↦ by simpa using (hasDerivAt_id s).const_mul (2 : ℝ))
      continuousOn_const hFα_cont
    rw [mul_zero, show (2 : ℝ) * (1 / 2) = 1 by norm_num] at hcomp
    rw [conformalArcLength_def, ← hcomp]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [Fα, Function.comp_apply]; ring
  have h_right : (∫ t in (1 / 2 : ℝ)..1, S_η t) = conformalArcLength gamma β := by
    have hcongr : (∫ t in (1 / 2 : ℝ)..1, S_η t) =
        ∫ t in (1 / 2 : ℝ)..1, exp (gamma (β (2 * t - 1)).1 (β (2 * t - 1)).2) *
          (Real.sqrt (deriv (Prod.fst ∘ β) (2 * t - 1) ^ 2 +
            deriv (Prod.snd ∘ β) (2 * t - 1) ^ 2) * 2) := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hev : η =ᶠ[𝓝 t] g := by
        filter_upwards [Ioi_mem_nhds ht.1] with s hs
        exact piecewise_eq_of_notMem _ _ _ (not_le_of_gt hs)
      have hd_aff : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) 2 t := by
        simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1
      have hd1 : deriv (Prod.fst ∘ η) t = deriv (Prod.fst ∘ β) (2 * t - 1) * 2 := by
        rw [(hev.fun_comp Prod.fst).deriv_eq]
        exact (deriv_comp t ((contDiff_fst.comp hβ_cd).differentiable one_ne_zero _)
          hd_aff.differentiableAt).trans (by rw [hd_aff.deriv])
      have hd2 : deriv (Prod.snd ∘ η) t = deriv (Prod.snd ∘ β) (2 * t - 1) * 2 := by
        rw [(hev.fun_comp Prod.snd).deriv_eq]
        exact (deriv_comp t ((contDiff_snd.comp hβ_cd).differentiable one_ne_zero _)
          hd_aff.differentiableAt).trans (by rw [hd_aff.deriv])
      dsimp only [S_η]
      rw [hev.eq_of_nhds, hd1, hd2]
      have hsq : (deriv (Prod.fst ∘ β) (2 * t - 1) * 2) ^ 2 +
          (deriv (Prod.snd ∘ β) (2 * t - 1) * 2) ^ 2 =
          4 * (deriv (Prod.fst ∘ β) (2 * t - 1) ^ 2 +
            deriv (Prod.snd ∘ β) (2 * t - 1) ^ 2) := by ring
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq, Real.sqrt_mul (by norm_num), hsqrt4]
      dsimp only [g]; ring
    rw [hcongr]
    let Fβ : ℝ → ℝ := fun u ↦ exp (gamma (β u).1 (β u).2) *
      Real.sqrt (deriv (Prod.fst ∘ β) u ^ 2 + deriv (Prod.snd ∘ β) u ^ 2)
    have hFβ_cont : ContinuousOn Fβ ((fun s : ℝ ↦ 2 * s - 1) '' uIcc (1 / 2) 1) := by
      refine (conformalSpeed_continuous gamma hg hβ_cd
        fun s _ ↦ hpos₂ _ (smoothReparam_mem_Icc s)).mono ?_
      rintro _ ⟨s, hs, rfl⟩
      rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), mem_Icc] at hs
      exact Set.mem_Icc.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (f := fun s : ℝ ↦ 2 * s - 1) (f' := fun _ ↦ (2 : ℝ)) (g := Fβ) (a := 1 / 2) (b := 1)
      (fun s _ ↦ by simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).sub_const 1)
      continuousOn_const hFβ_cont
    rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, show (2 : ℝ) * 1 - 1 = 1 by norm_num] at hcomp
    rw [conformalArcLength_def, ← hcomp]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [Fβ, Function.comp_apply]; ring
  rw [h_left, h_right, hα_len, hβ_len, conformalArcLength_def, conformalArcLength_def]

namespace PeriodicStationaryAxisymmetricBlackHole

variable (bh : PeriodicStationaryAxisymmetricBlackHole)

/-- Infimal $q$-distance from $(z, \rho)$ to the coordinate circle $\{\rho' = \varepsilon\}$
($0 < \varepsilon < \rho$). -/
def distToCircle (ε z ρ : ℝ) : ℝ :=
  sInf (conformalArcLength bh.gamma '' {σ | AdmissibleCurveToCircle ε z ρ σ})

theorem distToCircle_def (ε z ρ : ℝ) :
    bh.distToCircle ε z ρ =
      sInf (conformalArcLength bh.gamma '' {σ | AdmissibleCurveToCircle ε z ρ σ}) := rfl

/-- Genuine Riemannian distance $d((z, \rho), \partial S) = \sup_{\varepsilon \in (0, \rho)}
\mathrm{distToCircle}\;\varepsilon\;z\;\rho$ to the inner boundary $\partial S = \{\rho = 0\}$. -/
def distBdy (z ρ : ℝ) : ℝ :=
  ⨆ ε : Ioo (0 : ℝ) ρ, bh.distToCircle ε.1 z ρ

theorem distBdy_def (z ρ : ℝ) :
    bh.distBdy z ρ = ⨆ ε : Ioo (0 : ℝ) ρ, bh.distToCircle ε.1 z ρ := rfl

/-- Riemannian $q$-length $\ell(S_\rho) = \int_{-L/2}^{L/2} e^{\gamma(z, \rho)}\,dz$ of the
symmetry circle $S_\rho = S^1_L \times \{\rho\}$. -/
def circleLength (ρ : ℝ) : ℝ :=
  ∫ z in -bh.period / 2..bh.period / 2, exp (bh.gamma z ρ)

theorem circleLength_def (ρ : ℝ) :
    bh.circleLength ρ = ∫ z in -bh.period / 2..bh.period / 2, exp (bh.gamma z ρ) := rfl

/-- Minimum of $e^{\gamma(\cdot, \rho)}$ around the periodic circle $S_\rho$. -/
def circleMinExpGamma (ρ : ℝ) : ℝ :=
  sInf ((fun z ↦ exp (bh.gamma z ρ)) '' Icc (-bh.period / 2) (bh.period / 2))

theorem circleMinExpGamma_def (ρ : ℝ) :
    bh.circleMinExpGamma ρ =
      sInf ((fun z ↦ exp (bh.gamma z ρ)) '' Icc (-bh.period / 2) (bh.period / 2)) := rfl

theorem gamma_shift_int (z ρ : ℝ) (k : ℤ) :
    bh.gamma (z + k * bh.period) ρ = bh.gamma z ρ := by
  have hper : Function.Periodic (fun t ↦ bh.gamma t ρ) bh.period := fun t ↦ bh.gamma_periodic t ρ
  simpa [add_comm] using hper.int_mul k z

theorem exists_shift_mem_Icc_period (z : ℝ) :
    ∃ k : ℤ, z - k * bh.period ∈ Icc (-bh.period / 2) (bh.period / 2) := by
  have hL := bh.period_pos
  let k : ℤ := ⌊(z + bh.period / 2) / bh.period⌋
  refine ⟨k, ?_, ?_⟩
  · have h1 : (k : ℝ) ≤ (z + bh.period / 2) / bh.period :=
      Int.floor_le ((z + bh.period / 2) / bh.period)
    have h2 := (le_div_iff₀ hL).mp h1
    linarith
  · have h1 : (z + bh.period / 2) / bh.period - 1 < (k : ℝ) :=
      Int.sub_one_lt_floor ((z + bh.period / 2) / bh.period)
    have h2 : (z + bh.period / 2) / bh.period < (k : ℝ) + 1 := by linarith
    have h3 := (div_lt_iff₀ hL).mp h2
    linarith

theorem circleMinExpGamma_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < bh.circleMinExpGamma ρ := by
  have hne : (Icc (-bh.period / 2) (bh.period / 2)).Nonempty :=
    nonempty_Icc.mpr (by linarith [bh.period_pos])
  have hcont : ContinuousOn (fun z ↦ exp (bh.gamma z ρ)) (Icc (-bh.period / 2) (bh.period / 2)) :=
    (Real.continuous_exp.comp (bh.gamma_continuous_z hρ)).continuousOn
  obtain ⟨z₀, hz₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  have heq : bh.circleMinExpGamma ρ = exp (bh.gamma z₀ ρ) := by
    apply le_antisymm
    · exact csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact (exp_pos _).le⟩ ⟨z₀, hz₀, rfl⟩
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hmin hz
  rw [heq]
  exact exp_pos _

theorem circleMinExpGamma_le {ρ : ℝ} (_hρ : 0 < ρ) (z : ℝ) :
    bh.circleMinExpGamma ρ ≤ exp (bh.gamma z ρ) := by
  obtain ⟨k, hk⟩ := bh.exists_shift_mem_Icc_period z
  have hper : bh.gamma (z - k * bh.period) ρ = bh.gamma z ρ := by
    have := bh.gamma_shift_int (z - k * bh.period) ρ k
    simpa [sub_add_cancel] using this.symm
  rw [← hper]
  exact csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact (exp_pos _).le⟩ ⟨z - k * bh.period, hk, rfl⟩

theorem continuousOn_circleMinExpGamma : ContinuousOn bh.circleMinExpGamma (Ioi 0) := by
  rw [isOpen_Ioi.continuousOn_iff]
  intro ρ₀ hρ₀
  rw [mem_Ioi] at hρ₀
  rw [Metric.continuousAt_iff]
  intro δ hδ
  let K : Set (ℝ × ℝ) := Icc (-bh.period / 2) (bh.period / 2) ×ˢ Icc (ρ₀ / 2) (ρ₀ + 1)
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ univ ×ˢ Ioi 0 := fun p hp ↦
    ⟨trivial, Set.mem_Ioi.mpr (by linarith [(Set.mem_Icc.mp hp.2).1])⟩
  have huc : UniformContinuousOn (fun p : ℝ × ℝ ↦ exp (bh.gamma p.1 p.2)) K :=
    hK_comp.uniformContinuousOn_of_continuous
      (Real.continuous_exp.comp_continuousOn (bh.gamma_continuous.mono hK_sub))
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη, hclose⟩ := huc (δ / 2) (half_pos hδ)
  refine ⟨min η (min (ρ₀ / 2) 1), lt_min hη (lt_min (half_pos hρ₀) zero_lt_one), fun ρ hρ_dist ↦ ?_⟩
  rw [Real.dist_eq] at hρ_dist ⊢
  have hρ_mem : ρ ∈ Icc (ρ₀ / 2) (ρ₀ + 1) := by
    have h1 : |ρ - ρ₀| < ρ₀ / 2 := hρ_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : |ρ - ρ₀| < 1 := hρ_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [abs_lt] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hρ₀_mem : ρ₀ ∈ Icc (ρ₀ / 2) (ρ₀ + 1) := ⟨by linarith, by linarith⟩
  have hρ_pos : 0 < ρ := by linarith [hρ_mem.1]
  have hpt : ∀ z ∈ Icc (-bh.period / 2) (bh.period / 2),
      |exp (bh.gamma z ρ) - exp (bh.gamma z ρ₀)| < δ / 2 := fun z hz ↦ by
    have hdist_prod : dist (z, ρ) (z, ρ₀) < η := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
      exact hρ_dist.trans_le (min_le_left _ _)
    exact hclose (z, ρ) ⟨hz, hρ_mem⟩ (z, ρ₀) ⟨hz, hρ₀_mem⟩ hdist_prod
  have hne : (Icc (-bh.period / 2) (bh.period / 2)).Nonempty :=
    nonempty_Icc.mpr (by linarith [bh.period_pos])
  have hle1 : bh.circleMinExpGamma ρ ≤ bh.circleMinExpGamma ρ₀ + δ / 2 := by
    have : bh.circleMinExpGamma ρ - δ / 2 ≤ bh.circleMinExpGamma ρ₀ := by
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      have h1 := bh.circleMinExpGamma_le hρ_pos z
      have h2 := (abs_lt.mp (hpt z hz)).2
      linarith
    linarith
  have hle2 : bh.circleMinExpGamma ρ₀ ≤ bh.circleMinExpGamma ρ + δ / 2 := by
    have : bh.circleMinExpGamma ρ₀ - δ / 2 ≤ bh.circleMinExpGamma ρ := by
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      have h1 := bh.circleMinExpGamma_le hρ₀ z
      have h2 := (abs_lt.mp (hpt z hz)).1
      linarith
    linarith
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

theorem admissible_radialRay {ε z ρ : ℝ} (hε : 0 < ε) (hερ : ε ≤ ρ) :
    AdmissibleCurveToCircle ε z ρ (fun t ↦ (z, (1 - t) * ρ + t * ε)) ∧
      conformalArcLength bh.gamma (fun t ↦ (z, (1 - t) * ρ + t * ε)) =
        ∫ r in ε..ρ, exp (bh.gamma z r) := by
  let σ : ℝ → ℝ × ℝ := fun t ↦ (z, (1 - t) * ρ + t * ε)
  have hσ : ContDiff ℝ 1 σ := by fun_prop
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (σ t).2 := fun t ht ↦ by
    dsimp only [σ]; nlinarith [ht.1, ht.2]
  refine ⟨⟨hσ, hpos, by simp, by simp⟩, ?_⟩
  rw [conformalArcLength_def]
  have hd1 : ∀ t, deriv (Prod.fst ∘ σ) t = 0 := fun t ↦ deriv_const t z
  have hd2 : ∀ t, deriv (Prod.snd ∘ σ) t = ε - ρ := fun t ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ (1 - s) * ρ + s * ε) (ε - ρ) t :=
      ((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).mul_const ρ).fun_add
        ((hasDerivAt_id t).mul_const ε)).congr_deriv (by ring)
    exact hd.deriv
  have hsimp : (∫ t in (0 : ℝ)..1, exp (bh.gamma (σ t).1 (σ t).2) *
      Real.sqrt (deriv (Prod.fst ∘ σ) t ^ 2 + deriv (Prod.snd ∘ σ) t ^ 2)) =
      ∫ t in (0 : ℝ)..1, exp (bh.gamma z ((1 - t) * ρ + t * ε)) * (ρ - ε) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hd1, hd2, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs,
      abs_of_nonpos (by linarith), neg_sub]
  rw [hsimp]
  have hcomp := intervalIntegral.integral_comp_mul_deriv'
    (f := fun t : ℝ ↦ (1 - t) * ρ + t * ε) (f' := fun _ ↦ ε - ρ)
    (g := fun r ↦ exp (bh.gamma z r)) (a := 0) (b := 1)
    (fun t _ ↦
      ((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).mul_const ρ).fun_add
        ((hasDerivAt_id t).mul_const ε)).congr_deriv (by ring))
    continuousOn_const
    ((Real.continuous_exp.comp_continuousOn
      (bh.gamma_continuous.comp (continuous_const.prodMk continuous_id).continuousOn
        fun r hr ↦ ⟨trivial, Set.mem_Ioi.mpr (by
          dsimp only [id_eq]
          rcases hr with ⟨s, hs, rfl⟩
          rw [uIcc_of_le zero_le_one, Set.mem_Icc] at hs
          nlinarith [hs.1, hs.2, hε, hερ])⟩)))
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at hcomp
  rw [← neg_neg (∫ r in ε..ρ, exp (bh.gamma z r)), ← intervalIntegral.integral_symm ε ρ,
    ← hcomp, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [Function.comp_apply]; ring

theorem distToCircle_le_of_admissible {ε z ρ : ℝ} {σ : ℝ → ℝ × ℝ}
    (hσ : AdmissibleCurveToCircle ε z ρ σ) :
    bh.distToCircle ε z ρ ≤ conformalArcLength bh.gamma σ :=
  csInf_le ⟨0, by rintro _ ⟨η, _, rfl⟩; exact conformalArcLength_nonneg _ η⟩ ⟨σ, hσ, rfl⟩

/-- **Integrated circle minimum bounds `distToCircle` from below**:
$\int_\varepsilon^\rho \min_{z'} e^{\gamma(z', u)}\,du \le$
$\mathrm{distToCircle}\;bh\;\varepsilon\;z\;\rho$. -/
theorem integral_circleMinExpGamma_le_distToCircle {ε z ρ : ℝ} (hε : 0 < ε) (hερ : ε ≤ ρ) :
    (∫ u in ε..ρ, bh.circleMinExpGamma u) ≤ bh.distToCircle ε z ρ := by
  have hne : (conformalArcLength bh.gamma '' {σ | AdmissibleCurveToCircle ε z ρ σ}).Nonempty :=
    ⟨_, _, (bh.admissible_radialRay hε hερ).1, rfl⟩
  refine le_csInf hne ?_
  rintro _ ⟨σ, ⟨hσ_cd, hpos, hσ0, hσ1⟩, rfl⟩
  let G : ℝ → ℝ := fun r ↦ ∫ u in ε..r, bh.circleMinExpGamma u
  have hG_deriv : ∀ r > 0, HasDerivAt G (bh.circleMinExpGamma r) r := fun r hr ↦ by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_
      (bh.continuousOn_circleMinExpGamma.continuousAt (isOpen_Ioi.mem_nhds hr))
    · exact (bh.continuousOn_circleMinExpGamma.mono (by
        intro u hu; rw [uIcc] at hu; exact lt_of_lt_of_le (lt_min hε hr) hu.1)).intervalIntegrable
    · exact ⟨Ioi 0, isOpen_Ioi.mem_nhds hr,
        bh.continuousOn_circleMinExpGamma.aestronglyMeasurable measurableSet_Ioi⟩
  have hcomp_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ -G (σ s).2)
        (-bh.circleMinExpGamma (σ t).2 * deriv (Prod.snd ∘ σ) t) t := fun t ht ↦ by
    have hd_snd : HasDerivAt (Prod.snd ∘ σ) (deriv (Prod.snd ∘ σ) t) t :=
      ((contDiff_snd.comp hσ_cd).differentiable one_ne_zero t).hasDerivAt
    refine (((hG_deriv (σ t).2 (hpos t ht)).comp t hd_snd).fun_neg).congr_deriv ?_
    ring
  have hint_lhs : IntervalIntegrable
      (fun t ↦ -bh.circleMinExpGamma (σ t).2 * deriv (Prod.snd ∘ σ) t) volume 0 1 := by
    have hc1 : ContinuousOn (fun t ↦ -bh.circleMinExpGamma (σ t).2) (Icc 0 1) :=
      (bh.continuousOn_circleMinExpGamma.comp (contDiff_snd.comp hσ_cd).continuous.continuousOn
        fun t ht ↦ hpos t ht).neg
    have hc2 : ContinuousOn (deriv (Prod.snd ∘ σ)) (Icc 0 1) :=
      ((contDiff_snd.comp hσ_cd).continuous_deriv le_rfl).continuousOn
    exact (hc1.mul hc2).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hcomp_deriv t (by rwa [uIcc_of_le zero_le_one] at ht)) hint_lhs
  have hGε : G ε = 0 := intervalIntegral.integral_same
  have hG0 : -G (σ 1).2 - -G (σ 0).2 = ∫ u in ε..ρ, bh.circleMinExpGamma u := by
    rw [hσ1, hGε, neg_zero, zero_sub, neg_neg, hσ0]
  rw [← hG0, ← hftc, conformalArcLength_def]
  refine intervalIntegral.integral_mono_on zero_le_one hint_lhs
    ((conformalSpeed_continuous bh.gamma bh.gamma_continuous hσ_cd hpos).intervalIntegrable_of_Icc
      zero_le_one) fun t ht ↦ ?_
  have hm_nn : 0 ≤ bh.circleMinExpGamma (σ t).2 := (bh.circleMinExpGamma_pos (hpos t ht)).le
  have hm_le : bh.circleMinExpGamma (σ t).2 ≤ exp (bh.gamma (σ t).1 (σ t).2) :=
    bh.circleMinExpGamma_le (hpos t ht) (σ t).1
  have habs : -deriv (Prod.snd ∘ σ) t ≤
      Real.sqrt (deriv (Prod.fst ∘ σ) t ^ 2 + deriv (Prod.snd ∘ σ) t ^ 2) := by
    calc -deriv (Prod.snd ∘ σ) t
        ≤ |deriv (Prod.snd ∘ σ) t| := neg_le_abs _
      _ = Real.sqrt (deriv (Prod.snd ∘ σ) t ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (deriv (Prod.fst ∘ σ) t ^ 2 + deriv (Prod.snd ∘ σ) t ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (deriv (Prod.fst ∘ σ) t)])
  calc -bh.circleMinExpGamma (σ t).2 * deriv (Prod.snd ∘ σ) t
      = bh.circleMinExpGamma (σ t).2 * (-deriv (Prod.snd ∘ σ) t) := by ring
    _ ≤ bh.circleMinExpGamma (σ t).2 *
          Real.sqrt (deriv (Prod.fst ∘ σ) t ^ 2 + deriv (Prod.snd ∘ σ) t ^ 2) :=
        mul_le_mul_of_nonneg_left habs hm_nn
    _ ≤ exp (bh.gamma (σ t).1 (σ t).2) *
          Real.sqrt (deriv (Prod.fst ∘ σ) t ^ 2 + deriv (Prod.snd ∘ σ) t ^ 2) :=
        mul_le_mul_of_nonneg_right hm_le (Real.sqrt_nonneg _)

theorem distToCircle_pos {ε z ρ : ℝ} (hε : 0 < ε) (hερ : ε < ρ) :
    0 < bh.distToCircle ε z ρ := by
  have hne : (Icc ε ρ).Nonempty := nonempty_Icc.mpr hερ.le
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne
    (bh.continuousOn_circleMinExpGamma.mono fun u hu ↦
      show 0 < u by linarith [hε, (mem_Icc.mp hu).1])
  have hu₀_pos : 0 < bh.circleMinExpGamma u₀ :=
    bh.circleMinExpGamma_pos (by linarith [hε, (mem_Icc.mp hu₀).1])
  calc 0 < (ρ - ε) * bh.circleMinExpGamma u₀ := mul_pos (sub_pos.mpr hερ) hu₀_pos
    _ = ∫ _ in ε..ρ, bh.circleMinExpGamma u₀ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ ∫ u in ε..ρ, bh.circleMinExpGamma u :=
          intervalIntegral.integral_mono_on hερ.le intervalIntegrable_const
            ((bh.continuousOn_circleMinExpGamma.mono
              fun u hu ↦ show 0 < u by linarith [hε, (mem_Icc.mp hu).1]).intervalIntegrable_of_Icc
              hερ.le)
            fun u hu ↦ hmin hu
    _ ≤ bh.distToCircle ε z ρ := bh.integral_circleMinExpGamma_le_distToCircle hε hερ.le

theorem distToCircle_horiz_triangle {ε z₁ z₂ ρ : ℝ} (hε : 0 < ε) (hερ : ε ≤ ρ) :
    bh.distToCircle ε z₁ ρ ≤
      |∫ w in z₁..z₂, exp (bh.gamma w ρ)| + bh.distToCircle ε z₂ ρ := by
  have hρ : 0 < ρ := lt_of_lt_of_le hε hερ
  have hne : (conformalArcLength bh.gamma '' {σ | AdmissibleCurveToCircle ε z₂ ρ σ}).Nonempty :=
    ⟨_, _, (bh.admissible_radialRay hε hερ).1, rfl⟩
  have h_le : bh.distToCircle ε z₁ ρ - |∫ w in z₁..z₂, exp (bh.gamma w ρ)| ≤
      bh.distToCircle ε z₂ ρ := by
    refine le_csInf hne ?_
    rintro _ ⟨σ₂, ⟨hσ₂_cd, hpos₂, hσ₂0, hσ₂1⟩, rfl⟩
    let σ₁ : ℝ → ℝ × ℝ := fun t ↦ ((1 - t) * z₁ + t * z₂, ρ)
    have hσ₁_cd : ContDiff ℝ 1 σ₁ := by fun_prop
    have hpos₁ : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (σ₁ t).2 := fun _ _ ↦ hρ
    have hjoin : σ₁ 1 = σ₂ 0 := by simp [σ₁, hσ₂0]
    obtain ⟨η, hη_cd, hη_pos, hη0, hη1, hη_len⟩ :=
      exists_concat_admissible bh.gamma_continuous hσ₁_cd hσ₂_cd hpos₁ hpos₂ hjoin
    have hη_adm : AdmissibleCurveToCircle ε z₁ ρ η :=
      ⟨hη_cd, hη_pos, by simpa [σ₁] using hη0, by rw [hη1, hσ₂1]⟩
    have hlen₁ : conformalArcLength bh.gamma σ₁ = |∫ w in z₁..z₂, exp (bh.gamma w ρ)| := by
      rw [conformalArcLength_def]
      have hd1 : ∀ t, deriv (Prod.fst ∘ σ₁) t = z₂ - z₁ := fun t ↦ by
        have hd : HasDerivAt (fun s : ℝ ↦ (1 - s) * z₁ + s * z₂) (z₂ - z₁) t :=
          ((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).mul_const z₁).fun_add
            ((hasDerivAt_id t).mul_const z₂)).congr_deriv (by ring)
        exact hd.deriv
      have hd2 : ∀ t, deriv (Prod.snd ∘ σ₁) t = 0 := fun t ↦ deriv_const t ρ
      have hsimp : (∫ t in (0 : ℝ)..1, exp (bh.gamma (σ₁ t).1 (σ₁ t).2) *
          Real.sqrt (deriv (Prod.fst ∘ σ₁) t ^ 2 + deriv (Prod.snd ∘ σ₁) t ^ 2)) =
          ∫ t in (0 : ℝ)..1, exp (bh.gamma ((1 - t) * z₁ + t * z₂) ρ) * |z₂ - z₁| := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [hd1, hd2, sq (0 : ℝ), mul_zero, add_zero, Real.sqrt_sq_eq_abs]
      rw [hsimp]
      rcases le_total z₁ z₂ with hz | hz
      · have hcomp := intervalIntegral.integral_comp_mul_deriv
          (f := fun t : ℝ ↦ (1 - t) * z₁ + t * z₂) (f' := fun _ ↦ z₂ - z₁)
          (g := fun w ↦ exp (bh.gamma w ρ)) (a := 0) (b := 1)
          (fun t _ ↦
            ((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).mul_const z₁).fun_add
              ((hasDerivAt_id t).mul_const z₂)).congr_deriv (by ring))
          continuousOn_const (Real.continuous_exp.comp (bh.gamma_continuous_z hρ))
        simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at hcomp
        rw [abs_of_nonneg (intervalIntegral.integral_nonneg hz fun _ _ ↦ (exp_pos _).le),
          ← hcomp]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp only [Function.comp_apply]
        rw [abs_of_nonneg (sub_nonneg.mpr hz)]
      · have hcomp := intervalIntegral.integral_comp_mul_deriv
          (f := fun t : ℝ ↦ (1 - t) * z₁ + t * z₂) (f' := fun _ ↦ z₂ - z₁)
          (g := fun w ↦ exp (bh.gamma w ρ)) (a := 0) (b := 1)
          (fun t _ ↦
            ((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).mul_const z₁).fun_add
              ((hasDerivAt_id t).mul_const z₂)).congr_deriv (by ring))
          continuousOn_const (Real.continuous_exp.comp (bh.gamma_continuous_z hρ))
        simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at hcomp
        rw [intervalIntegral.integral_symm z₂ z₁, abs_neg,
          abs_of_nonneg (intervalIntegral.integral_nonneg hz fun _ _ ↦ (exp_pos _).le),
          intervalIntegral.integral_symm z₁ z₂, ← hcomp, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp only [Function.comp_apply]
        rw [abs_of_nonpos (sub_nonpos.mpr hz)]; ring
    have hbd := bh.distToCircle_le_of_admissible hη_adm
    linarith [hη_len, hlen₁]
  linarith

theorem bddAbove_distToCircle {z ρ : ℝ} (_hρ : 0 < ρ) :
    BddAbove (range fun ε : Ioo (0 : ℝ) ρ ↦ bh.distToCircle ε.1 z ρ) := by
  obtain ⟨z₀, hz₀_int⟩ := bh.bdy_integrable
  have h1_int : IntegrableOn (fun r ↦ exp (bh.gamma z₀ r)) (Ioo 0 (max ρ 1)) := by
    have hsplit : Ioo 0 (max ρ 1) = Ioo 0 1 ∪ Icc 1 (max ρ 1) \ {max ρ 1} := by
      ext r
      simp only [Set.mem_Ioo, Set.mem_union, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff]
      constructor
      · intro ⟨hr0, hrm⟩
        rcases lt_or_ge r 1 with hlt | hge
        · exact Or.inl ⟨hr0, hlt⟩
        · exact Or.inr ⟨⟨hge, hrm.le⟩, hrm.ne⟩
      · rintro (⟨hr0, hlt⟩ | ⟨⟨hge, hle⟩, hne⟩)
        · exact ⟨hr0, lt_of_lt_of_le hlt (le_max_right ρ 1)⟩
        · exact ⟨by linarith, lt_of_le_of_ne hle hne⟩
    rw [hsplit]
    refine hz₀_int.union ?_
    exact ((Real.continuous_exp.comp_continuousOn
      (bh.gamma_continuous.comp (continuous_const.prodMk continuous_id).continuousOn
        fun r hr ↦ ⟨trivial, Set.mem_Ioi.mpr (by
          dsimp only [id_eq]
          linarith [(Set.mem_Icc.mp hr).1])⟩)).integrableOn_Icc).mono_set sdiff_subset
  refine ⟨|∫ w in z..z₀, exp (bh.gamma w ρ)| +
    ∫ r in Ioo 0 (max ρ 1), exp (bh.gamma z₀ r), ?_⟩
  rintro _ ⟨⟨ε, hε0, hερ⟩, rfl⟩
  have hray := bh.admissible_radialRay (z := z₀) hε0 hερ.le
  have htri := bh.distToCircle_horiz_triangle (z₁ := z) (z₂ := z₀) hε0 hερ.le
  have hd_z₀ : bh.distToCircle ε z₀ ρ ≤ ∫ r in ε..ρ, exp (bh.gamma z₀ r) :=
    hray.2 ▸ bh.distToCircle_le_of_admissible hray.1
  have hint_sub : (∫ r in ε..ρ, exp (bh.gamma z₀ r)) ≤
      ∫ r in Ioo 0 (max ρ 1), exp (bh.gamma z₀ r) := by
    rw [intervalIntegral.integral_of_le hερ.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set h1_int (Eventually.of_forall fun _ ↦ (exp_pos _).le)
      (Eventually.of_forall fun r hr ↦ ⟨lt_trans hε0 hr.1,
        lt_of_lt_of_le hr.2 (le_max_left ρ 1)⟩)
  linarith

theorem distToCircle_le_distBdy {ε z ρ : ℝ} (hε : 0 < ε) (hερ : ε < ρ) :
    bh.distToCircle ε z ρ ≤ bh.distBdy z ρ :=
  le_ciSup (bh.bddAbove_distToCircle (lt_trans hε hερ)) ⟨ε, hε, hερ⟩

theorem distBdy_pos {z ρ : ℝ} (hρ : 0 < ρ) : 0 < bh.distBdy z ρ :=
  lt_of_lt_of_le (bh.distToCircle_pos (half_pos hρ) (half_lt_self hρ))
    (bh.distToCircle_le_distBdy (half_pos hρ) (half_lt_self hρ))

theorem distToCircle_periodic (ε z ρ : ℝ) :
    bh.distToCircle ε (z + bh.period) ρ = bh.distToCircle ε z ρ := by
  unfold distToCircle
  congr 1
  ext L_val
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨σ, ⟨hcd, hpos, h0, h1⟩, rfl⟩
    let η : ℝ → ℝ × ℝ := fun t ↦ ((σ t).1 - bh.period, (σ t).2)
    refine ⟨η, ⟨by fun_prop, hpos, ?_, h1⟩, ?_⟩
    · ext <;> simp [η, h0]
    · rw [conformalArcLength_def, conformalArcLength_def]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hd1 : deriv (Prod.fst ∘ η) t = deriv (Prod.fst ∘ σ) t :=
        deriv_sub_const (f := Prod.fst ∘ σ) bh.period
      have hd2 : Prod.snd ∘ η = Prod.snd ∘ σ := rfl
      have hg_per : bh.gamma (η t).1 (η t).2 = bh.gamma (σ t).1 (σ t).2 := by
        dsimp only [η]
        have := bh.gamma_periodic ((σ t).1 - bh.period) (σ t).2
        simpa [sub_add_cancel] using this.symm
      rw [hg_per, hd1, hd2]
  · rintro ⟨σ, ⟨hcd, hpos, h0, h1⟩, rfl⟩
    let η : ℝ → ℝ × ℝ := fun t ↦ ((σ t).1 + bh.period, (σ t).2)
    refine ⟨η, ⟨by fun_prop, hpos, ?_, h1⟩, ?_⟩
    · ext <;> simp [η, h0]
    · rw [conformalArcLength_def, conformalArcLength_def]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hd1 : deriv (Prod.fst ∘ η) t = deriv (Prod.fst ∘ σ) t :=
        deriv_add_const (f := Prod.fst ∘ σ) bh.period
      have hd2 : Prod.snd ∘ η = Prod.snd ∘ σ := rfl
      rw [show bh.gamma (η t).1 (η t).2 = bh.gamma (σ t).1 (σ t).2 from
        bh.gamma_periodic (σ t).1 (σ t).2, hd1, hd2]

theorem distBdy_periodic (z ρ : ℝ) : bh.distBdy (z + bh.period) ρ = bh.distBdy z ρ := by
  simp only [distBdy, bh.distToCircle_periodic]

theorem distBdy_shift_int (z ρ : ℝ) (k : ℤ) :
    bh.distBdy (z + k * bh.period) ρ = bh.distBdy z ρ := by
  have hper : Function.Periodic (fun t ↦ bh.distBdy t ρ) bh.period :=
    fun t ↦ bh.distBdy_periodic t ρ
  simpa [add_comm] using hper.int_mul k z

/-- **Oscillation of $d(\cdot, \partial S)$ along a symmetry circle $S_\rho$**:
$$|\mathrm{distBdy}\;bh\;z_1\;\rho - \mathrm{distBdy}\;bh\;z_2\;\rho| \le \ell(S_\rho).$$ -/
theorem distBdy_osc_le_circleLength {z₁ z₂ ρ : ℝ} (hρ : 0 < ρ) :
    |bh.distBdy z₁ ρ - bh.distBdy z₂ ρ| ≤ bh.circleLength ρ := by
  have hhalf : ∀ w₁ w₂ : ℝ, 0 < ρ →
      bh.distBdy w₁ ρ ≤ bh.circleLength ρ + bh.distBdy w₂ ρ := fun w₁ w₂ _ ↦ by
    obtain ⟨k₁, hk₁⟩ := bh.exists_shift_mem_Icc_period w₁
    obtain ⟨k₂, hk₂⟩ := bh.exists_shift_mem_Icc_period w₂
    set u₁ := w₁ - k₁ * bh.period
    set u₂ := w₂ - k₂ * bh.period
    have hd₁ : bh.distBdy u₁ ρ = bh.distBdy w₁ ρ := by
      have := bh.distBdy_shift_int u₁ ρ k₁
      simpa [u₁, sub_add_cancel] using this.symm
    have hd₂ : bh.distBdy u₂ ρ = bh.distBdy w₂ ρ := by
      have := bh.distBdy_shift_int u₂ ρ k₂
      simpa [u₂, sub_add_cancel] using this.symm
    rw [← hd₁, ← hd₂]
    have hlen_le : |∫ w in u₁..u₂, exp (bh.gamma w ρ)| ≤ bh.circleLength ρ := by
      have hint : IntegrableOn (fun w ↦ exp (bh.gamma w ρ))
          (Ioc (-bh.period / 2) (bh.period / 2)) :=
        ((Real.continuous_exp.comp (bh.gamma_continuous_z hρ)).continuousOn.integrableOn_Icc)
          |>.mono_set Ioc_subset_Icc_self
      rcases le_total u₁ u₂ with hu | hu
      · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hu fun _ _ ↦ (exp_pos _).le),
          intervalIntegral.integral_of_le hu, circleLength,
          intervalIntegral.integral_of_le (by linarith [bh.period_pos])]
        exact setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ (exp_pos _).le)
          (Eventually.of_forall fun w hw ↦ ⟨lt_of_le_of_lt hk₁.1 hw.1, le_trans hw.2 hk₂.2⟩)
      · rw [intervalIntegral.integral_symm u₂ u₁, abs_neg,
          abs_of_nonneg (intervalIntegral.integral_nonneg hu fun _ _ ↦ (exp_pos _).le),
          intervalIntegral.integral_of_le hu, circleLength,
          intervalIntegral.integral_of_le (by linarith [bh.period_pos])]
        exact setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ (exp_pos _).le)
          (Eventually.of_forall fun w hw ↦ ⟨lt_of_le_of_lt hk₂.1 hw.1, le_trans hw.2 hk₁.2⟩)
    unfold distBdy
    have : Nonempty (Ioo (0 : ℝ) ρ) := ⟨⟨ρ / 2, half_pos hρ, half_lt_self hρ⟩⟩
    refine ciSup_le fun ⟨ε, hε0, hερ⟩ ↦ ?_
    calc bh.distToCircle ε u₁ ρ
        ≤ |∫ w in u₁..u₂, exp (bh.gamma w ρ)| + bh.distToCircle ε u₂ ρ :=
          bh.distToCircle_horiz_triangle hε0 hερ.le
      _ ≤ bh.circleLength ρ + bh.distBdy u₂ ρ :=
          add_le_add hlen_le (bh.distToCircle_le_distBdy hε0 hερ)
  rw [abs_sub_le_iff]
  exact ⟨by linarith [hhalf z₁ z₂ hρ], by linarith [hhalf z₂ z₁ hρ]⟩

end PeriodicStationaryAxisymmetricBlackHole

/-! ### 2. Complete conformal model metric on `WithLp 2 (ℝ × ℝ)` -/

section GlobalConformalPlane

/-- Euclidean $\ell^2$ plane $\mathbb{R}^2$ for the conformal metric. -/
abbrev PlaneL2 := WithLp 2 (ℝ × ℝ)

private def toPlaneL2 (q : ℝ × ℝ) : PlaneL2 := WithLp.toLp 2 q
private def ofPlaneL2 (p : PlaneL2) : ℝ × ℝ := WithLp.ofLp p

private lemma contDiff_toPlaneL2 {n : ℕ∞} : ContDiff ℝ n toPlaneL2 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.contDiff

private lemma contDiff_ofPlaneL2 {n : ℕ∞} : ContDiff ℝ n ofPlaneL2 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff

private lemma norm_toPlaneL2_sq (q : ℝ × ℝ) : ‖toPlaneL2 q‖ ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [toPlaneL2, Real.norm_eq_abs, sq_abs]

private lemma norm_toPlaneL2 (q : ℝ × ℝ) : ‖toPlaneL2 q‖ = Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (toPlaneL2 q)), norm_toPlaneL2_sq]

/-- Given any globally $C^\infty$, bounded function $\hat\gamma : \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$ and a base point $p_0 \in \mathbb{R} \times \mathbb{R}$, there exists a continuous
conformal distance function $d_{\hat\gamma} : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ from
$p_0$ satisfying:
1. $d_{\hat\gamma}(p_0) = 0$ and $0 \le d_{\hat\gamma}(q)$ for all $q$;
2. Closed metric balls $\{q \mid d_{\hat\gamma}(q) \le r\}$ are compact in
   $\mathbb{R} \times \mathbb{R}$;
3. Triangle / path-length upper bound: for every $C^1$ curve $c : \mathbb{R} \to \mathbb{R} \times
   \mathbb{R}$ and $a \le b$,
   $$d_{\hat\gamma}(c(b)) \le d_{\hat\gamma}(c(a)) +
     \int_a^b e^{\hat\gamma(c(s))} \sqrt{c_1'(s)^2 + c_2'(s)^2}\,ds;$$
4. Path realization: whenever $d_{\hat\gamma}(q) < r$, there exists a $C^1$ curve $\sigma$ on
   $\mathbb{R}$ with $\sigma(0) = p_0$, $\sigma(1) = q$, and
   $\int_0^1 e^{\hat\gamma(\sigma(t))} \sqrt{\sigma_1'(t)^2 + \sigma_2'(t)^2}\,dt < r$;
5. Unit-speed minimizing geodesic realization: whenever $0 < r_0 := d_{\hat\gamma}(q_0)$, there
   exists a $C^\infty$ curve $\sigma : \mathbb{R} \to \mathbb{R} \times \mathbb{R}$ with
   $\sigma(0) = p_0$, $\sigma(r_0) = q_0$, $d_{\hat\gamma}(\sigma(s)) = s$ for all $s \in [0, r_0]$,
   $d_{\hat\gamma}(\sigma(s)) \le s$ for all $s \ge 0$, and unit speed
   $e^{2\hat\gamma(\sigma(s))} (\sigma_1'(s)^2 + \sigma_2'(s)^2) = 1$ for all $s \in \mathbb{R}$. -/
theorem exists_conformalPlaneDistance
    {γ_hat : ℝ × ℝ → ℝ} (hγ_smooth : ContDiff ℝ ∞ γ_hat)
    {M_γ : ℝ} (_hM_pos : 0 ≤ M_γ) (hγ_bdd : ∀ q, |γ_hat q| ≤ M_γ) (p₀ : ℝ × ℝ) :
    ∃ d : ℝ × ℝ → ℝ,
      Continuous d ∧
      d p₀ = 0 ∧
      (∀ q, 0 ≤ d q) ∧
      (∀ r : ℝ, IsCompact {q : ℝ × ℝ | d q ≤ r}) ∧
      (∀ (c : ℝ → ℝ × ℝ) {a b : ℝ}, ContDiff ℝ 1 c → a ≤ b →
        d (c b) ≤ d (c a) +
          ∫ s in a..b, exp (γ_hat (c s)) *
            Real.sqrt (deriv (Prod.fst ∘ c) s ^ 2 + deriv (Prod.snd ∘ c) s ^ 2)) ∧
      (∀ {q : ℝ × ℝ} {r : ℝ}, d q < r →
        ∃ σ : ℝ → ℝ × ℝ, ContDiff ℝ 1 σ ∧ σ 0 = p₀ ∧ σ 1 = q ∧
          (∫ t in (0 : ℝ)..1, exp (γ_hat (σ t)) *
            Real.sqrt (deriv (Prod.fst ∘ σ) t ^ 2 + deriv (Prod.snd ∘ σ) t ^ 2)) < r) ∧
      (∀ {q₀ : ℝ × ℝ}, 0 < d q₀ →
        ∃ σ : ℝ → ℝ × ℝ, ContDiff ℝ ∞ σ ∧ σ 0 = p₀ ∧ σ (d q₀) = q₀ ∧
          (∀ s ∈ Icc (0 : ℝ) (d q₀), d (σ s) = s) ∧
          (∀ s : ℝ, 0 ≤ s → d (σ s) ≤ s) ∧
          (∀ s : ℝ, exp (2 * γ_hat (σ s)) *
            (deriv (Prod.fst ∘ σ) s ^ 2 + deriv (Prod.snd ∘ σ) s ^ 2) = 1)) := by
  let I₂ := 𝓘(ℝ, PlaneL2)
  let f_scale : PlaneL2 → ℝ := fun p ↦ exp (2 * γ_hat (ofPlaneL2 p))
  have hf_smooth : ContMDiff I₂ 𝓘(ℝ) ∞ f_scale :=
    (Real.contDiff_exp.comp (contDiff_const.mul (hγ_smooth.comp contDiff_ofPlaneL2))).contMDiff
  have hf_pos : ∀ p, 0 < f_scale p := fun _ ↦ exp_pos _
  let g_eucl := (riemannianMetricVectorSpace PlaneL2).ofLE (m := ∞) le_top
  let g_hat := g_eucl.rescale f_scale hf_smooth hf_pos
  have : T3Space (TauCeti.WithMetric g_hat) :=
    (TauCeti.WithMetric.homeomorph g_hat).symm.t3Space
  have : PreconnectedSpace (TauCeti.WithMetric g_hat) :=
    (TauCeti.WithMetric.homeomorph g_hat).symm.surjective.denseRange.preconnectedSpace
      (TauCeti.WithMetric.homeomorph g_hat).symm.continuous
  let _ms : MetricSpace (TauCeti.WithMetric g_hat) :=
    TauCeti.MetricSpace.ofRiemannianMetric I₂ (TauCeti.WithMetric g_hat)
  have : IsRiemannianManifold I₂ (TauCeti.WithMetric g_hat) := inferInstance
  let toM : ℝ × ℝ → TauCeti.WithMetric g_hat :=
    fun q ↦ TauCeti.WithMetric.toWithMetric g_hat (toPlaneL2 q)
  let ofM : TauCeti.WithMetric g_hat → ℝ × ℝ := fun x ↦ ofPlaneL2 x.ofWithMetric
  have h_norm_vec : ∀ (x : TauCeti.WithMetric g_hat) (v : TangentSpace I₂ x),
      ‖v‖ = exp (γ_hat (ofM x)) * ‖(NormedSpace.fromTangentSpace x.ofWithMetric
        (mfderiv I₂ I₂ TauCeti.WithMetric.ofWithMetric x v) : PlaneL2)‖ := fun x v ↦ by
    have hsq : ‖v‖ ^ 2 = (exp (γ_hat (ofM x)) *
        ‖(NormedSpace.fromTangentSpace x.ofWithMetric
          (mfderiv I₂ I₂ TauCeti.WithMetric.ofWithMetric x v) : PlaneL2)‖) ^ 2 := by
      let w_vec : PlaneL2 := NormedSpace.fromTangentSpace x.ofWithMetric
        (mfderiv I₂ I₂ TauCeti.WithMetric.ofWithMetric x v)
      have hin : inner ℝ v v = f_scale x.ofWithMetric * inner ℝ w_vec w_vec := by
        rw [TauCeti.WithMetric.inner_def, Bundle.ContMDiffRiemannianMetric.rescale_inner,
          Bundle.ContMDiffRiemannianMetric.ofLE_inner]
        rfl
      rw [← real_inner_self_eq_norm_sq, hin, real_inner_self_eq_norm_sq]
      dsimp only [f_scale, ofM, w_vec]
      rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
    exact (sq_eq_sq₀ (norm_nonneg v) (mul_nonneg (exp_pos _).le (norm_nonneg _))).mp hsq
  -- Speed of a C¹ coordinate curve `c : ℝ → ℝ × ℝ` lifted to `WithMetric g_hat`
  have h_curve_speed : ∀ (c : ℝ → ℝ × ℝ), ContDiff ℝ 1 c → ∀ s : ℝ,
      ‖TauCeti.Manifold.curveVelocity I₂ (toM ∘ c) s‖ =
        exp (γ_hat (c s)) *
          Real.sqrt (deriv (Prod.fst ∘ c) s ^ 2 + deriv (Prod.snd ∘ c) s ^ 2) := fun c hc s ↦ by
    rw [h_norm_vec]
    have h_ofM : ofM ((toM ∘ c) s) = c s := rfl
    rw [h_ofM]
    have hcomp_vel : mfderiv I₂ I₂ TauCeti.WithMetric.ofWithMetric ((toM ∘ c) s)
        (TauCeti.Manifold.curveVelocity I₂ (toM ∘ c) s) =
        TauCeti.Manifold.curveVelocity I₂ (toPlaneL2 ∘ c) s := by
      have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I₂ (toM ∘ c) s :=
        (TauCeti.WithMetric.contMDiff_toWithMetric (g := g_hat) (k := 1)).contMDiffAt.comp s
          ((contDiff_toPlaneL2.comp hc).contMDiff.contMDiffAt) |>.mdifferentiableAt one_ne_zero
      rw [← TauCeti.Manifold.curveVelocityWithin_univ,
        ← TauCeti.Manifold.curveVelocityWithin_map
          (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric _).mdifferentiableAt
          uniqueDiffWithinAt_univ hmd.mdifferentiableWithinAt,
        TauCeti.Manifold.curveVelocityWithin_univ]
      rfl
    rw [hcomp_vel]
    have h_vec : NormedSpace.fromTangentSpace ((toM ∘ c) s).ofWithMetric
        (TauCeti.Manifold.curveVelocity I₂ (toPlaneL2 ∘ c) s) =
        toPlaneL2 (deriv (Prod.fst ∘ c) s, deriv (Prod.snd ∘ c) s) := by
      have hd1 : HasDerivAt (Prod.fst ∘ c) (deriv (Prod.fst ∘ c) s) s :=
        ((contDiff_fst.comp hc).differentiable one_ne_zero s).hasDerivAt
      have hd2 : HasDerivAt (Prod.snd ∘ c) (deriv (Prod.snd ∘ c) s) s :=
        ((contDiff_snd.comp hc).differentiable one_ne_zero s).hasDerivAt
      have hd_prod : HasDerivAt c (deriv (Prod.fst ∘ c) s, deriv (Prod.snd ∘ c) s) s :=
        hd1.prodMk hd2
      have hd_lp : HasDerivAt (toPlaneL2 ∘ c)
          (toPlaneL2 (deriv (Prod.fst ∘ c) s, deriv (Prod.snd ∘ c) s)) s :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.hasFDerivAt
          |>.comp_hasDerivAt s hd_prod
      rw [TauCeti.Manifold.curveVelocity_apply, mfderiv_eq_fderiv]
      exact hd_lp.deriv
    rw [h_vec, norm_toPlaneL2]
  -- Lipschitz bound `edist x.ofWithMetric y.ofWithMetric ≤ exp(M_γ) * edist x y` for completeness
  let C_lip : ℝ≥0 := ⟨exp M_γ, (exp_pos M_γ).le⟩
  have hC_ne : C_lip ≠ 0 := by
    intro h; exact (exp_pos M_γ).ne' (congrArg Subtype.val h)
  have h_edist_lip : ∀ x y : TauCeti.WithMetric g_hat,
      edist x.ofWithMetric y.ofWithMetric ≤ C_lip * edist x y := fun x y ↦ by
    rw [IsRiemannianManifold.out (I := I₂) x y]
    refine TauCeti.Manifold.edist_le_mul_riemannianEDist
      (TauCeti.WithMetric.contMDiff_ofWithMetric (k := 1)) hC_ne (fun z v ↦ ?_) x y
    have hv_norm := h_norm_vec z v
    have hlow : exp (-M_γ) ≤ exp (γ_hat (ofM z)) :=
      Real.exp_le_exp.mpr (neg_le_of_abs_le (hγ_bdd (ofM z)))
    have hmv : ‖mvfderiv I₂
        (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g_hat → PlaneL2) z v‖ =
        ‖(NormedSpace.fromTangentSpace z.ofWithMetric
          (mfderiv I₂ I₂ TauCeti.WithMetric.ofWithMetric z v) : PlaneL2)‖ := rfl
    have hle_real : ‖mvfderiv I₂
        (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g_hat → PlaneL2) z v‖ ≤
        (C_lip : ℝ) * ‖v‖ := by
      rw [hmv, hv_norm]
      have h1 : 1 ≤ (C_lip : ℝ) * exp (γ_hat (ofM z)) := by
        calc (1 : ℝ) = exp M_γ * exp (-M_γ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ ≤ (C_lip : ℝ) * exp (γ_hat (ofM z)) :=
              mul_le_mul_of_nonneg_left hlow (exp_pos M_γ).le
      nlinarith [norm_nonneg (NormedSpace.fromTangentSpace z.ofWithMetric
        (mfderiv I₂ I₂ TauCeti.WithMetric.ofWithMetric z v) : PlaneL2)]
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C_lip.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal hle_real
  have h_lip_of : LipschitzWith C_lip
      (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g_hat → PlaneL2) :=
    fun x y ↦ h_edist_lip x y
  -- Metric completeness of `WithMetric g_hat`
  have _h_complete : CompleteSpace (TauCeti.WithMetric g_hat) := by
    refine ⟨fun {ℱ} hℱ ↦ ?_⟩
    have : ℱ.NeBot := hℱ.1
    have hℱ_map : Cauchy
        (ℱ.map (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g_hat → PlaneL2)) :=
      hℱ.map h_lip_of.uniformContinuous
    obtain ⟨p_lim, hp_lim⟩ := CompleteSpace.complete hℱ_map
    refine ⟨TauCeti.WithMetric.toWithMetric g_hat p_lim, ?_⟩
    have hcont_to :
        Continuous (TauCeti.WithMetric.toWithMetric g_hat : PlaneL2 → TauCeti.WithMetric g_hat) :=
      TauCeti.WithMetric.continuous_toWithMetric
    have hid : (TauCeti.WithMetric.toWithMetric g_hat ∘
        (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g_hat → PlaneL2)) = id :=
      funext (TauCeti.WithMetric.toWithMetric_ofWithMetric g_hat)
    have hmap2 : Tendsto id ℱ (𝓝 (TauCeti.WithMetric.toWithMetric g_hat p_lim)) :=
      hid ▸ (hcont_to.tendsto p_lim).comp hp_lim
    simpa only [Tendsto, Filter.map_id] using hmap2
  have h_exp_univ : ∀ q : TauCeti.WithMetric g_hat,
      TauCeti.Manifold.expDomain I₂ (TauCeti.WithMetric g_hat) q = univ :=
    fun q ↦ TauCeti.Manifold.expDomain_eq_univ_of_completeSpace
      (I := I₂) (M := TauCeti.WithMetric g_hat) q
  have _h_proper : ProperSpace (TauCeti.WithMetric g_hat) :=
    TauCeti.Manifold.properSpace_of_expDomain_eq_univ (h_exp_univ (toM p₀))
  -- Define `d` on `ℝ × ℝ`
  let x_base : TauCeti.WithMetric g_hat := toM p₀
  let d : ℝ × ℝ → ℝ := fun q ↦ dist x_base (toM q)
  have h_cont_toM : Continuous toM :=
    TauCeti.WithMetric.continuous_toWithMetric.comp (contDiff_toPlaneL2 (n := 0)).continuous
  have h_cont_ofM : Continuous ofM :=
    (contDiff_ofPlaneL2 (n := 0)).continuous.comp TauCeti.WithMetric.continuous_ofWithMetric
  refine ⟨d, continuous_const.dist h_cont_toM, dist_self x_base, fun _ ↦ dist_nonneg,
    fun r ↦ ?_, fun c {a b} hc hab ↦ ?_, fun {q r} hlt ↦ ?_, fun {q₀} hpos ↦ ?_⟩
  · -- (4) Compactness of `{q | d q ≤ r}`
    have himg : {q : ℝ × ℝ | d q ≤ r} = ofM '' Metric.closedBall x_base r := by
      ext q
      simp only [mem_ofPred_eq, Metric.mem_closedBall, d, mem_image]
      refine ⟨fun h ↦ ⟨toM q, by rwa [dist_comm], rfl⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩
      have h_id : toM (ofM x) = x :=
        TauCeti.WithMetric.toWithMetric_ofWithMetric g_hat x
      rwa [h_id, dist_comm]
    rw [himg]
    exact (isCompact_closedBall x_base r).image h_cont_ofM
  · -- (5) Triangle + path length bound
    have hc_md : ContMDiff 𝓘(ℝ, ℝ) I₂ 1 (toM ∘ c) :=
      (TauCeti.WithMetric.contMDiff_toWithMetric (g := g_hat) (k := 1)).comp
        (contDiff_toPlaneL2.comp hc).contMDiff
    have hplen : pathELength I₂ (toM ∘ c) a b =
        ENNReal.ofReal (∫ s in a..b, ‖TauCeti.Manifold.curveVelocityWithin I₂ (toM ∘ c) univ s‖) :=
      (contMDiffOn_univ.mpr hc_md).pathELength_eq_ofReal_integral_norm_curveVelocityWithin
        (subset_univ _)
    have hfin : pathELength I₂ (toM ∘ c) a b ≠ ⊤ := by
      rw [hplen]; exact ENNReal.ofReal_ne_top
    have hd_ab : dist (toM (c a)) (toM (c b)) ≤
        ∫ s in a..b, exp (γ_hat (c s)) *
          Real.sqrt (deriv (Prod.fst ∘ c) s ^ 2 + deriv (Prod.snd ∘ c) s ^ 2) := by
      have h1 := TauCeti.IsRiemannianManifold.dist_le_toReal_pathELength I₂
        (hc_md.contMDiffOn.mono (subset_univ _)) rfl rfl hab hfin
      rw [hplen] at h1
      have hint_eq :
          (∫ s in a..b, ‖TauCeti.Manifold.curveVelocityWithin I₂ (toM ∘ c) univ s‖) =
            ∫ s in a..b, exp (γ_hat (c s)) *
              Real.sqrt (deriv (Prod.fst ∘ c) s ^ 2 + deriv (Prod.snd ∘ c) s ^ 2) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [TauCeti.Manifold.curveVelocityWithin_univ, h_curve_speed c hc s]
      have hnn : 0 ≤ ∫ s in a..b, exp (γ_hat (c s)) *
          Real.sqrt (deriv (Prod.fst ∘ c) s ^ 2 + deriv (Prod.snd ∘ c) s ^ 2) :=
        intervalIntegral.integral_nonneg hab fun _ _ ↦
          mul_nonneg (exp_pos _).le (Real.sqrt_nonneg _)
      rwa [hint_eq, ENNReal.toReal_ofReal hnn] at h1
    linarith [dist_triangle x_base (toM (c a)) (toM (c b)), hd_ab]
  · -- (6) Existence of global C¹ curve of length `< r`
    obtain ⟨γ_m, hγ0, hγ1, hγ_c1, hγ_lt⟩ :=
      TauCeti.IsRiemannianManifold.exists_pathELength_lt_of_dist_lt I₂ hlt
    obtain ⟨η_m, hη_cd, hη0, hη1, hη_len, -, -, -⟩ :=
      TauCeti.Manifold.exists_contMDiff_pathELength_eq hγ_c1 one_ne_zero
    let σ : ℝ → ℝ × ℝ := ofM ∘ η_m
    have hσ_cd : ContDiff ℝ 1 σ :=
      contDiff_ofPlaneL2.comp
        (contMDiff_iff_contDiff.mp
          ((TauCeti.WithMetric.contMDiff_ofWithMetric (k := 1)).comp hη_cd))
    have h_toM_σ : toM ∘ σ = η_m := funext fun t ↦ by simp [toM, ofM, σ, toPlaneL2, ofPlaneL2]
    have hplen : pathELength I₂ η_m 0 1 =
        ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖TauCeti.Manifold.curveVelocityWithin I₂ η_m univ t‖) :=
      (contMDiffOn_univ.mpr hη_cd).pathELength_eq_ofReal_integral_norm_curveVelocityWithin
        (subset_univ _)
    rw [hη_len] at hplen
    have hlt_en : ENNReal.ofReal
        (∫ t in (0 : ℝ)..1, exp (γ_hat (σ t)) *
          Real.sqrt (deriv (Prod.fst ∘ σ) t ^ 2 + deriv (Prod.snd ∘ σ) t ^ 2)) <
        ENNReal.ofReal r := by
      have heq_int :
          (∫ t in (0 : ℝ)..1, ‖TauCeti.Manifold.curveVelocityWithin I₂ η_m univ t‖) =
            ∫ t in (0 : ℝ)..1, exp (γ_hat (σ t)) *
              Real.sqrt (deriv (Prod.fst ∘ σ) t ^ 2 + deriv (Prod.snd ∘ σ) t ^ 2) := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [TauCeti.Manifold.curveVelocityWithin_univ, ← h_toM_σ, h_curve_speed σ hσ_cd t]
      rwa [← heq_int, ← hplen]
    have hr_pos : 0 < r := lt_of_le_of_lt dist_nonneg hlt
    refine ⟨σ, hσ_cd, ?_, ?_, (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hlt_en⟩
    · simp [σ, hη0, hγ0, x_base, toM, ofM, toPlaneL2, ofPlaneL2]
    · simp [σ, hη1, hγ1, toM, ofM, toPlaneL2, ofPlaneL2]
  · -- (7) Unit-speed C^∞ minimizing geodesic
    set r₀ := d q₀
    obtain ⟨v, hv_exp, hv_norm⟩ :=
      TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist (h_exp_univ x_base) (toM q₀)
    change ‖v‖ = r₀ at hv_norm
    let u : TangentSpace I₂ x_base := r₀⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, hv_norm, inv_mul_cancel₀ hpos.ne']
    have hr₀_u : r₀ • u = v := smul_inv_smul₀ hpos.ne' v
    let γ_geo : ℝ → TauCeti.WithMetric g_hat :=
      TauCeti.Manifold.maximalGeodesic I₂ (TauCeti.WithMetric g_hat) x_base u
    have hJ : TauCeti.Manifold.geodesicInterval I₂ (TauCeti.WithMetric g_hat) x_base u = univ := by
      rw [TauCeti.Manifold.geodesicInterval_eq_preimage_expDomain, h_exp_univ x_base, preimage_univ]
    have hgeo_univ := TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic_univ (I := I₂)
      (M := TauCeti.WithMetric g_hat) x_base u
    have hγ_smooth_m : ContMDiff 𝓘(ℝ, ℝ) I₂ ∞ γ_geo :=
      contMDiffOn_univ.mp hgeo_univ.isGeodesicCurveOn.contMDiffOn_infty
    let σ : ℝ → ℝ × ℝ := ofM ∘ γ_geo
    have hσ_smooth : ContDiff ℝ ∞ σ :=
      contDiff_ofPlaneL2.comp
        (contMDiff_iff_contDiff.mp
          ((TauCeti.WithMetric.contMDiff_ofWithMetric (k := ∞)).comp hγ_smooth_m))
    have h_toM_σ : toM ∘ σ = γ_geo := funext fun s ↦ by simp [toM, ofM, σ, toPlaneL2, ofPlaneL2]
    have hmin_r0 : dist x_base
        (TauCeti.Manifold.riemannianExp I₂ (TauCeti.WithMetric g_hat) x_base (r₀ • u)) =
        ‖r₀ • u‖ := by
      rw [hr₀_u, hv_exp, hv_norm]
    refine ⟨σ, hσ_smooth, ?_, ?_, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s ↦ ?_⟩
    · dsimp only [σ, γ_geo, Function.comp_apply]
      rw [TauCeti.Manifold.maximalGeodesic_zero]
      rfl
    · dsimp only [σ, γ_geo, Function.comp_apply]
      rw [← TauCeti.Manifold.riemannianExp_smul, hr₀_u, hv_exp]
      rfl
    · dsimp only [d]
      rw [show toM (σ s) = γ_geo s from congrFun h_toM_σ s]
      dsimp only [γ_geo]
      rw [← TauCeti.Manifold.riemannianExp_smul,
        TauCeti.Manifold.dist_riemannianExp_smul_eq_norm_of_le hmin_r0 hs.1 hs.2,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, hu_norm, mul_one]
    · dsimp only [d]
      rw [show toM (σ s) = γ_geo s from congrFun h_toM_σ s]
      dsimp only [γ_geo]
      rw [← TauCeti.Manifold.riemannianExp_smul]
      exact (TauCeti.Manifold.dist_riemannianExp_le x_base (s • u)).trans (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, hu_norm, mul_one])
    · have hspeed_1 : ‖TauCeti.Manifold.curveVelocity I₂ γ_geo s‖ = 1 := by
        rw [← TauCeti.Manifold.curveVelocityWithin_univ, ← hJ]
        exact (TauCeti.Manifold.norm_curveVelocityWithin_maximalGeodesic
          (hJ ▸ mem_univ s)).trans hu_norm
      have hspeed_eq := h_curve_speed σ (hσ_smooth.of_le (by simp)) s
      rw [h_toM_σ, hspeed_1] at hspeed_eq
      have hsq := congrArg (· ^ 2) hspeed_eq
      rw [one_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, Nat.cast_ofNat] at hsq
      exact hsq.symm

end GlobalConformalPlane

end Papers.arxiv_2407_16960
