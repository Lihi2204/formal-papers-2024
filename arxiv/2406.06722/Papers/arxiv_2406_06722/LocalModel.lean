module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Locke, Dmitry E. Pelinovsky, "On
   smooth and peaked traveling waves in a local model for shallow water waves",
   arXiv:2406.06722, https://arxiv.org/abs/2406.06722. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06722.NonlocalModel

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Local Shallow-Water Model, Conserved Quantities, and Euler-Lagrange Structure

This module formalizes the local shallow-water evolution model (`toy-model`, Section 1.2) and its
asymptotic scaling derivation (`lin-toy-model`, Appendix B) of Spencer Locke and Dmitry E.
Pelinovsky, *On smooth and peaked traveling waves in a local model for shallow water waves*
(`arXiv:2406.06722`).

## Main declarations

* `Papers.arxiv_2406_06722.SatisfiesLocalModel`, `Papers.arxiv_2406_06722.IsLocalZeroMean`,
  `Papers.arxiv_2406_06722.localProjZeroMean`,
  `Papers.arxiv_2406_06722.localInvDerivZeroMean`,
  `Papers.arxiv_2406_06722.SatisfiesLocalEvolution`,
  `Papers.arxiv_2406_06722.localMomentum`, `Papers.arxiv_2406_06722.localMass`,
  `Papers.arxiv_2406_06722.localEnergy`: the local evolution equation, zero-mean constraint,
  periodic zero-mean antiderivative $\Pi_0 \partial_u^{-1} \Pi_0$, nonlocal-in-space form
  (`local-evolution`), momentum $Q(\eta)$, mass $M(\eta)$, and energy $H(\eta)$.
* `Papers.arxiv_2406_06722.localZeroMean_of_sol`,
  `Papers.arxiv_2406_06722.satisfiesLocalModel_iff_satisfiesLocalEvolution_and_zeroMean`,
  `Papers.arxiv_2406_06722.localMomentum_deriv_eq_zero`,
  `Papers.arxiv_2406_06722.localMass_deriv_eq_zero`,
  `Papers.arxiv_2406_06722.localEnergy_deriv_eq_zero`,
  `Papers.arxiv_2406_06722.hasDerivAt_localLagrangian`: zero-mean constraint, equivalence
  between `toy-model` and `local-evolution` under the zero-mean constraint, conservation of
  momentum, mass, and energy along smooth $2\pi$-periodic solutions, and the Euler-Lagrange
  variational derivative of $\frac{1}{2} c^2 Q(\eta) - \frac{1}{2} H(\eta)$.
* `Papers.arxiv_2406_06722.SatisfiesLinToyModel`,
  `Papers.arxiv_2406_06722.satisfiesLinToyModel_iff_satisfiesLocalModel`,
  `Papers.arxiv_2406_06722.rescaled_truncated_nonlocal_iff_satisfiesLinToyModel`: Appendix B
  equivalence between `lin-toy-model`, the shallow-water rescaled truncated nonlocal model, and
  `SatisfiesLocalModel`.

## Source correspondence

* `ToyModelBabenkoFin.tex` (`arXiv:2406.06722`):
  - `\label{toy-model}`, `\label{H}`: `SatisfiesLocalModel`, `IsLocalZeroMean`,
    `localProjZeroMean`, `localInvDerivZeroMean`, `SatisfiesLocalEvolution`,
    `satisfiesLocalModel_iff_satisfiesLocalEvolution_and_zeroMean`, `localMomentum`, `localMass`,
    `localEnergy`, `localZeroMean_of_sol`, `localMomentum_deriv_eq_zero`,
    `localMass_deriv_eq_zero`, `localEnergy_deriv_eq_zero`, `hasDerivAt_localLagrangian`.
  - Appendix B: `SatisfiesLinToyModel`,
    `satisfiesLinToyModel_iff_satisfiesLocalModel`,
    `rescaled_truncated_nonlocal_iff_satisfiesLinToyModel`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real
open scoped Interval Topology

namespace Papers.arxiv_2406_06722

/-! ### Local shallow-water model (`toy-model`), conserved quantities, and Euler-Lagrange -/

/-- The local shallow-water evolution equation (`toy-model`):
$2 c \partial_u \partial_t \eta = (c^2 - 2\eta) \partial_u^2 \eta - (\partial_u \eta)^2 + \eta$. -/
def SatisfiesLocalModel (c : ℝ) (η : ℝ → ℝ → ℝ) : Prop :=
  ∀ u t : ℝ, 2 * c * deriv (fun v ↦ deriv (η v) t) u =
    (c ^ 2 - 2 * η u t) * deriv (fun v ↦ deriv (fun w ↦ η w t) v) u -
      (deriv (fun v ↦ η v t) u) ^ 2 + η u t

/-- Zero-mean constraint $\int_{-\pi}^{\pi} [\eta(u) + (\partial_u \eta(u))^2]\,du = 0$ for the
local shallow-water model (`zero-mean-toy`). -/
def IsLocalZeroMean (η : ℝ → ℝ) : Prop := ∫ u in (-π)..π, (η u + (deriv η u) ^ 2) = 0

/-- Conserved momentum $Q(\eta) = \int_{-\pi}^{\pi} (\partial_u \eta(u))^2\,du$ of the local
model (`Q`). -/
def localMomentum (η : ℝ → ℝ) : ℝ := ∫ u in (-π)..π, (deriv η u) ^ 2

/-- Conserved mass $M(\eta) = \int_{-\pi}^{\pi} \eta(u)\,du$ of the local model (`M`). -/
def localMass (η : ℝ → ℝ) : ℝ := ∫ u in (-π)..π, η u

/-- Conserved energy $H(\eta) = \int_{-\pi}^{\pi} [\eta(u)^2 + 2\eta(u)(\partial_u \eta(u))^2]\,du$
of the local model (`H`). -/
def localEnergy (η : ℝ → ℝ) : ℝ := ∫ u in (-π)..π, (η u ^ 2 + 2 * η u * (deriv η u) ^ 2)

private lemma cd_deriv {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (deriv f) := hf.deriv'

private lemma ii_loc {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume (-π) π :=
  hf.intervalIntegrable _ _

private lemma l2Inner_deriv_zero_loc {h : ℝ → ℝ} (hh_per : Function.Periodic h (2 * π))
    (hh_diff : ∀ u, DifferentiableAt ℝ h u) (hh_cont : Continuous (deriv h)) :
    ∫ u in (-π)..π, deriv h u = 0 := by
  have h1 := l2Inner_deriv_left (fun _ ↦ rfl) hh_per
    (fun _ ↦ differentiableAt_const 1) (by simpa using continuous_const) hh_diff hh_cont
  simpa [l2Inner_def] using h1.symm

private lemma periodic_deriv_of_periodic {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π)) :
    Function.Periodic (deriv f) (2 * π) := fun u ↦ by
  have h1 : deriv (fun v ↦ f (v + 2 * π)) u = deriv f (u + 2 * π) := by
    simpa using (deriv_comp_add_const f (2 * π) u)
  rw [← h1, show (fun v ↦ f (v + 2 * π)) = f from funext hf]

private lemma periodic_at_pi {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π)) : f π = f (-π) := by
  have h := hf (-π); have hpi : -π + 2 * π = π := by ring
  rwa [hpi] at h

private lemma hasDerivAt_fst_uncurry {η : ℝ → ℝ → ℝ} (h_smooth : ContDiff ℝ 3 (Function.uncurry η))
    (u t : ℝ) : HasDerivAt (fun v ↦ η v t) (fderiv ℝ (Function.uncurry η) (u, t) (1, 0)) u := by
  have hd := (h_smooth.differentiable (by norm_num)).differentiableAt (x := (u, t))
  have hp : HasDerivAt (fun v : ℝ ↦ (v, t)) (1, 0) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u t)
  simpa [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt u hp

private lemma hasDerivAt_snd_uncurry {η : ℝ → ℝ → ℝ} (h_smooth : ContDiff ℝ 3 (Function.uncurry η))
    (u t : ℝ) : HasDerivAt (η u) (fderiv ℝ (Function.uncurry η) (u, t) (0, 1)) t := by
  have hd := (h_smooth.differentiable (by norm_num)).differentiableAt (x := (u, t))
  have hp : HasDerivAt (fun s : ℝ ↦ (u, s)) (0, 1) t :=
    (hasDerivAt_const t u).prodMk (hasDerivAt_id t)
  simpa [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt t hp

private lemma contDiff_time_slice {η : ℝ → ℝ → ℝ} (h_smooth : ContDiff ℝ 3 (Function.uncurry η))
    (t : ℝ) : ContDiff ℝ 2 (fun u ↦ deriv (η u) t) := by
  rw [show (fun u ↦ deriv (η u) t) = fun u ↦ fderiv ℝ (Function.uncurry η) (u, t) (0, 1) from
    funext fun u ↦ (hasDerivAt_snd_uncurry h_smooth u t).deriv]
  exact ((h_smooth.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const).comp
    (contDiff_id.prodMk contDiff_const)

private lemma mixed_partial_symm {η : ℝ → ℝ → ℝ} (h_smooth : ContDiff ℝ 3 (Function.uncurry η))
    (u t : ℝ) :
    deriv (fun v ↦ deriv (η v) t) u =
      fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry η) p (1, 0)) (u, t) (0, 1) := by
  have hft_eq : (fun v ↦ deriv (η v) t) = fun v ↦ fderiv ℝ (Function.uncurry η) (v, t) (0, 1) :=
    funext fun v ↦ (hasDerivAt_snd_uncurry h_smooth v t).deriv
  have h2_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry η) p (0, 1)) :=
    (h_smooth.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hd_ft : HasDerivAt (fun v ↦ deriv (η v) t)
      (fderiv ℝ (fun p ↦ fderiv ℝ (Function.uncurry η) p (0, 1)) (u, t) (1, 0)) u := by
    rw [hft_eq]
    have hd2 := (h2_cd.differentiable (by norm_num)).differentiableAt (x := (u, t))
    have hpath_u : HasDerivAt (fun v : ℝ ↦ (v, t)) (1, 0) u :=
      (hasDerivAt_id u).prodMk (hasDerivAt_const u t)
    simpa [Function.comp_def] using hd2.hasFDerivAt.comp_hasDerivAt u hpath_u
  have hsymm := (h_smooth.contDiffAt (x := (u, t))).isSymmSndFDerivAt (by norm_num)
  have hcd := ((h_smooth.fderiv_right (m := 2) (by norm_num)).differentiable
    (by norm_num)).differentiableAt (x := (u, t))
  have h1 : fderiv ℝ (fun p ↦ fderiv ℝ (Function.uncurry η) p (0, 1)) (u, t) (1, 0) =
      fderiv ℝ (fderiv ℝ (Function.uncurry η)) (u, t) (1, 0) (0, 1) := by
    simpa using congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (1, 0))
      (fderiv_clm_apply hcd (differentiableAt_const ((0, 1) : ℝ × ℝ)))
  have h2 : fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry η) p (1, 0)) (u, t) (0, 1) =
      fderiv ℝ (fderiv ℝ (Function.uncurry η)) (u, t) (0, 1) (1, 0) := by
    simpa using congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (0, 1))
      (fderiv_clm_apply hcd (differentiableAt_const ((1, 0) : ℝ × ℝ)))
  rw [hd_ft.deriv, h1, h2, hsymm.eq]

private lemma hasDerivAt_integral_cubic_loc {f₀ f₁ f₂ f₃ : ℝ → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) :
    HasDerivAt (fun ε : ℝ ↦ ∫ u in (-π)..π, (f₀ u + ε * f₁ u + ε ^ 2 * f₂ u + ε ^ 3 * f₃ u))
      (∫ u in (-π)..π, f₁ u) 0 := by
  have heq : (fun ε : ℝ ↦ ∫ u in (-π)..π, (f₀ u + ε * f₁ u + ε ^ 2 * f₂ u + ε ^ 3 * f₃ u)) =
      fun ε : ℝ ↦ (∫ u in (-π)..π, f₀ u) + ε * (∫ u in (-π)..π, f₁ u) +
        ε ^ 2 * (∫ u in (-π)..π, f₂ u) + ε ^ 3 * (∫ u in (-π)..π, f₃ u) := by
    ext ε
    rw [intervalIntegral.integral_add (ii_loc (by fun_prop)) (ii_loc (by fun_prop)),
      intervalIntegral.integral_add (ii_loc (by fun_prop)) (ii_loc (by fun_prop)),
      intervalIntegral.integral_add (ii_loc h₀) (ii_loc (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [heq]
  convert (((hasDerivAt_const (0 : ℝ) (∫ u in (-π)..π, f₀ u)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (∫ u in (-π)..π, f₁ u))).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (∫ u in (-π)..π, f₂ u))).add
    ((hasDerivAt_pow 3 (0 : ℝ)).mul_const (∫ u in (-π)..π, f₃ u)) using 1
  · ext ε; simp
  · simp

/-- Integrating the local model (`toy-model`) over $[-\pi, \pi]$ for smooth $2\pi$-periodic
solutions yields the zero-mean constraint `IsLocalZeroMean` (`zero-mean-toy`). -/
theorem localZeroMean_of_sol {c : ℝ} {η : ℝ → ℝ → ℝ}
    (h_smooth : ContDiff ℝ 3 (Function.uncurry η))
    (h_per : ∀ t, Function.Periodic (fun u ↦ η u t) (2 * π))
    (h_sol : SatisfiesLocalModel c η) (t : ℝ) :
    IsLocalZeroMean (fun u ↦ η u t) := by
  let f : ℝ → ℝ := fun u ↦ η u t
  let ft : ℝ → ℝ := fun u ↦ deriv (η u) t
  have hf_c3 : ContDiff ℝ 3 f := h_smooth.comp (contDiff_id.prodMk contDiff_const)
  have hf'_c2 : ContDiff ℝ 2 (deriv f) := cd_deriv (n := 2) hf_c3
  have hf''_c1 : ContDiff ℝ 1 (deriv (deriv f)) := cd_deriv (n := 1) hf'_c2
  have hft_c2 : ContDiff ℝ 2 ft := contDiff_time_slice h_smooth t
  have hf_diff : ∀ u, DifferentiableAt ℝ f u :=
    fun u ↦ (hf_c3.differentiable (by norm_num)).differentiableAt
  have hf'_diff : ∀ u, DifferentiableAt ℝ (deriv f) u :=
    fun u ↦ (hf'_c2.differentiable (by norm_num)).differentiableAt
  have hft_per : Function.Periodic ft (2 * π) := fun u ↦ by
    dsimp [ft]; rw [show η (u + 2 * π) = η u from funext fun s ↦ h_per s u]
  have hL : ∫ u in (-π)..π, (2 * c * deriv ft u) = 0 := by
    rw [intervalIntegral.integral_const_mul]
    rw [l2Inner_deriv_zero_loc hft_per
      (fun u ↦ (hft_c2.differentiable (by norm_num)).differentiableAt)
      (cd_deriv (n := 1) hft_c2).continuous, mul_zero]
  have h_ibp := l2Inner_deriv_left (h_per t) (periodic_deriv_of_periodic (h_per t))
    hf_diff hf'_c2.continuous hf'_diff hf''_c1.continuous
  have h01 : ∫ u in (-π)..π, deriv (deriv f) u = 0 :=
    l2Inner_deriv_zero_loc (periodic_deriv_of_periodic (h_per t)) hf'_diff hf''_c1.continuous
  have h02 : ∫ u in (-π)..π, (f u * deriv (deriv f) u) = -∫ u in (-π)..π, (deriv f u) ^ 2 := by
    rw [l2Inner_def, l2Inner_def] at h_ibp
    change ∫ u in (-π)..π, deriv f u * deriv f u = -∫ u in (-π)..π, f u * deriv (deriv f) u at h_ibp
    have hsq : (fun u ↦ deriv f u * deriv f u) = fun u ↦ deriv f u ^ 2 :=
      funext fun u ↦ (sq (deriv f u)).symm
    rw [hsq] at h_ibp; linarith
  have h_int : ∫ u in (-π)..π, (2 * c * deriv ft u) =
      c ^ 2 * (∫ u in (-π)..π, deriv (deriv f) u) -
        2 * (∫ u in (-π)..π, f u * deriv (deriv f) u) -
        (∫ u in (-π)..π, (deriv f u) ^ 2) + (∫ u in (-π)..π, f u) := by
    have hf_c := hf_c3.continuous; have hf'_c := hf'_c2.continuous
    have hf''_c := hf''_c1.continuous
    rw [intervalIntegral.integral_congr (fun u _ ↦ h_sol u t),
      show (fun u ↦ (c ^ 2 - 2 * f u) * deriv (deriv f) u - deriv f u ^ 2 + f u) =
            fun u ↦ c ^ 2 * deriv (deriv f) u - 2 * (f u * deriv (deriv f) u) -
              deriv f u ^ 2 + f u by ext u; ring,
      intervalIntegral.integral_add (ii_loc (by fun_prop)) (ii_loc hf_c),
      intervalIntegral.integral_sub (ii_loc (by fun_prop)) (ii_loc (by fun_prop)),
      intervalIntegral.integral_sub (ii_loc (by fun_prop)) (ii_loc (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hL, h01, h02] at h_int
  simp only [IsLocalZeroMean]
  rw [intervalIntegral.integral_add (ii_loc hf_c3.continuous)
    (ii_loc (by have := hf'_c2.continuous; fun_prop))]
  linarith

/-- Conservation of momentum $Q(\eta)$ (`Q`): for smooth $2\pi$-periodic solutions of
(`toy-model`), $c \frac{d}{dt} Q(\eta(\cdot, t)) = 0$. -/
theorem localMomentum_deriv_eq_zero {c : ℝ} {η : ℝ → ℝ → ℝ}
    (h_smooth : ContDiff ℝ 3 (Function.uncurry η))
    (h_per : ∀ t, Function.Periodic (fun u ↦ η u t) (2 * π))
    (h_sol : SatisfiesLocalModel c η) (t : ℝ) :
    c * deriv (fun s ↦ localMomentum (fun u ↦ η u s)) t = 0 := by
  let f : ℝ → ℝ := fun u ↦ η u t
  let ft : ℝ → ℝ := fun u ↦ deriv (η u) t
  have hf_c3 : ContDiff ℝ 3 f := h_smooth.comp (contDiff_id.prodMk contDiff_const)
  have hf'_c2 : ContDiff ℝ 2 (deriv f) := cd_deriv (n := 2) hf_c3
  have hft_c2 : ContDiff ℝ 2 ft := contDiff_time_slice h_smooth t
  let d1 : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ (Function.uncurry η) p (1, 0)
  let d12 : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ d1 p (0, 1)
  have hd1_c2 : ContDiff ℝ 2 d1 :=
    (h_smooth.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hd12_c1 : ContDiff ℝ 1 d12 :=
    (hd1_c2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hpi_le : -π ≤ π := by linarith [Real.pi_pos]
  have h_dq : deriv (fun s ↦ localMomentum (fun u ↦ η u s)) t =
      ∫ u in (-π)..π, (2 * deriv f u * deriv ft u) := by
    have h_fn : (fun s ↦ localMomentum (fun u ↦ η u s)) =
        fun s ↦ ∫ u in Set.Ioc (-π) π, d1 (u, s) ^ 2 := by
      ext s; simp only [localMomentum, d1]; rw [intervalIntegral.integral_of_le hpi_le]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only; rw [(hasDerivAt_fst_uncurry h_smooth u s).deriv]
    rw [h_fn]
    have h_diff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Set.Ioc (-π) π))
      (F := fun s u ↦ d1 (u, s) ^ 2) (F' := fun s u ↦ 2 * d1 (u, s) * d12 (u, s))
      (x₀ := t) (s := Metric.ball t 1) (Metric.ball_mem_nhds t zero_lt_one)
      (Eventually.of_forall fun s ↦
        ((hd1_c2.continuous.comp
          (continuous_id.prodMk continuous_const)).pow 2).aestronglyMeasurable)
      (by
        have hc : Continuous fun u ↦ d1 (u, t) ^ 2 := by fun_prop
        exact hc.integrableOn_Ioc)
      (by
        have hc : Continuous fun u ↦ 2 * d1 (u, t) * d12 (u, t) := by fun_prop
        exact hc.aestronglyMeasurable)
      (bound := fun _ ↦ sSup ((fun p : ℝ × ℝ ↦ ‖2 * d1 p * d12 p‖) ''
        (Set.Icc (-π) π ×ˢ Metric.closedBall t 1)))
      (by
        refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu s hs ↦ ?_
        have hcomp : IsCompact (Set.Icc (-π) π ×ˢ Metric.closedBall t 1) :=
          isCompact_Icc.prod (isCompact_closedBall t 1)
        have hcb : Continuous fun p : ℝ × ℝ ↦ ‖2 * d1 p * d12 p‖ := by fun_prop
        exact le_csSup (hcomp.bddAbove_image hcb.continuousOn)
          ⟨(u, s), ⟨Set.Ioc_subset_Icc_self hu, Metric.ball_subset_closedBall hs⟩, rfl⟩)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (by
        refine Eventually.of_forall fun u s _ ↦ ?_
        have hd := (hd1_c2.differentiable (by norm_num)).differentiableAt (x := (u, s))
        have hpath : HasDerivAt (fun r : ℝ ↦ (u, r)) (0, 1) s :=
          (hasDerivAt_const s u).prodMk (hasDerivAt_id s)
        have hd_s : HasDerivAt (fun r ↦ d1 (u, r)) (d12 (u, s)) s := by
          simpa [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt s hpath
        have hpow : HasDerivAt (fun r ↦ d1 (u, r) ^ 2)
            ((2 : ℕ) * d1 (u, s) ^ (2 - 1) * d12 (u, s)) s := by
          simpa [Function.comp_def] using (hasDerivAt_pow 2 (d1 (u, s))).comp s hd_s
        simpa [pow_one, mul_assoc] using hpow)
    rw [h_diff.2.deriv, intervalIntegral.integral_of_le hpi_le]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [(hasDerivAt_fst_uncurry h_smooth u t).deriv, mixed_partial_symm h_smooth u t]
  rw [h_dq, ← intervalIntegral.integral_const_mul]
  let E : ℝ → ℝ := fun u ↦
    (1 / 2 : ℝ) * (c ^ 2 - 2 * f u) * (deriv f u) ^ 2 + (1 / 2 : ℝ) * (f u) ^ 2
  have hE_deriv : ∀ u, HasDerivAt E (c * (2 * deriv f u * deriv ft u)) u := fun u ↦ by
    have hf1 := (hf_c3.differentiable (by norm_num)).differentiableAt (x := u) |>.hasDerivAt
    have hf2 := (hf'_c2.differentiable (by norm_num)).differentiableAt (x := u) |>.hasDerivAt
    simp only [E]
    convert ((((hf1.const_mul 2).const_sub (c ^ 2)).const_mul (1 / 2 : ℝ)).mul
      ((hasDerivAt_pow 2 (deriv f u)).comp u hf2)).add
      (((hasDerivAt_pow 2 (f u)).comp u hf1).const_mul (1 / 2 : ℝ)) using 1
    · ext v; simp [Function.comp_def]
    · have hsol := h_sol u t
      dsimp only [f, ft] at hsol ⊢
      simp only [Function.comp_def, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      set a0 : ℝ := η u t
      set a1 : ℝ := deriv (fun v ↦ η v t) u
      set a2 : ℝ := deriv (fun v ↦ deriv (fun w ↦ η w t) v) u
      set at1 : ℝ := deriv (fun v ↦ deriv (η v) t) u
      change c * (2 * a1 * at1) = 1 / 2 * -(2 * a1) * a1 ^ 2 +
        1 / 2 * (c ^ 2 - 2 * a0) * (2 * a1 * a2) + 1 / 2 * (2 * a0 * a1)
      have hsol' : 2 * c * at1 = (c ^ 2 - 2 * a0) * a2 - a1 ^ 2 + a0 := hsol
      calc c * (2 * a1 * at1) = a1 * (2 * c * at1) := by ring
        _ = a1 * ((c ^ 2 - 2 * a0) * a2 - a1 ^ 2 + a0) := by rw [hsol']
        _ = 1 / 2 * -(2 * a1) * a1 ^ 2 +
              1 / 2 * (c ^ 2 - 2 * a0) * (2 * a1 * a2) + 1 / 2 * (2 * a0 * a1) := by ring
  have hE_cont : Continuous (fun u ↦ c * (2 * deriv f u * deriv ft u)) := by
    have := hf'_c2.continuous; have := (cd_deriv (n := 1) hft_c2).continuous; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hE_deriv u) (ii_loc hE_cont)]
  have hE_per : E π = E (-π) := by
    simp only [E, f]
    rw [periodic_at_pi (h_per t), periodic_at_pi (periodic_deriv_of_periodic (h_per t))]
  linarith

/-- Conservation of mass $M(\eta)$ (`M`) for smooth $2\pi$-periodic solutions of (`toy-model`),
following from `IsLocalZeroMean` and `localMomentum_deriv_eq_zero`. -/
theorem localMass_deriv_eq_zero {c : ℝ} (hc : c ≠ 0) {η : ℝ → ℝ → ℝ}
    (h_smooth : ContDiff ℝ 3 (Function.uncurry η))
    (h_per : ∀ t, Function.Periodic (fun u ↦ η u t) (2 * π))
    (h_sol : SatisfiesLocalModel c η) (t : ℝ) :
    deriv (fun s ↦ localMass (fun u ↦ η u s)) t = 0 := by
  have h_eq : (fun s ↦ localMass (fun u ↦ η u s)) =
      fun s ↦ -localMomentum (fun u ↦ η u s) := by
    ext s
    have hzm := localZeroMean_of_sol h_smooth h_per h_sol s
    have hf_c : ContDiff ℝ 3 (fun u ↦ η u s) := h_smooth.comp (contDiff_id.prodMk contDiff_const)
    dsimp [IsLocalZeroMean] at hzm
    rw [intervalIntegral.integral_add (ii_loc hf_c.continuous)
      (ii_loc (by have := (cd_deriv (n := 2) hf_c).continuous; fun_prop))] at hzm
    dsimp [localMass, localMomentum]; linarith
  have hq : deriv (fun s ↦ localMomentum (fun u ↦ η u s)) t = 0 :=
    mul_eq_zero.mp (localMomentum_deriv_eq_zero h_smooth h_per h_sol t) |>.resolve_left hc
  rw [h_eq]; change deriv (-fun s ↦ localMomentum (fun u ↦ η u s)) t = 0
  rw [deriv.neg, hq, neg_zero]

/-- Conservation of energy $H(\eta)$ (`H`) for smooth $2\pi$-periodic solutions of (`toy-model`):
$c \frac{d}{dt} H(\eta(\cdot, t)) = 0$. -/
theorem localEnergy_deriv_eq_zero {c : ℝ} {η : ℝ → ℝ → ℝ}
    (h_smooth : ContDiff ℝ 3 (Function.uncurry η))
    (h_per : ∀ t, Function.Periodic (fun u ↦ η u t) (2 * π))
    (h_sol : SatisfiesLocalModel c η) (t : ℝ) :
    c * deriv (fun s ↦ localEnergy (fun u ↦ η u s)) t = 0 := by
  let f : ℝ → ℝ := fun u ↦ η u t
  let ft : ℝ → ℝ := fun u ↦ deriv (η u) t
  have hf_c3 : ContDiff ℝ 3 f := h_smooth.comp (contDiff_id.prodMk contDiff_const)
  have hf'_c2 : ContDiff ℝ 2 (deriv f) := cd_deriv (n := 2) hf_c3
  have hft_c2 : ContDiff ℝ 2 ft := contDiff_time_slice h_smooth t
  let d1 : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ (Function.uncurry η) p (1, 0)
  let d2 : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ (Function.uncurry η) p (0, 1)
  let d12 : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ d1 p (0, 1)
  have hd1_c2 : ContDiff ℝ 2 d1 :=
    (h_smooth.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hd2_c2 : ContDiff ℝ 2 d2 :=
    (h_smooth.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hd12_c1 : ContDiff ℝ 1 d12 :=
    (hd1_c2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hpi_le : -π ≤ π := by linarith [Real.pi_pos]
  let H' : ℝ × ℝ → ℝ := fun p ↦
    2 * Function.uncurry η p * d2 p + 2 * d2 p * d1 p ^ 2 +
      4 * Function.uncurry η p * d1 p * d12 p
  have h_dH : deriv (fun s ↦ localEnergy (fun u ↦ η u s)) t =
      ∫ u in (-π)..π, (2 * f u * ft u + 2 * ft u * (deriv f u) ^ 2 +
        4 * f u * deriv f u * deriv ft u) := by
    have h_fn : (fun s ↦ localEnergy (fun u ↦ η u s)) =
        fun s ↦ ∫ u in Set.Ioc (-π) π,
          (Function.uncurry η (u, s) ^ 2 + 2 * Function.uncurry η (u, s) * d1 (u, s) ^ 2) := by
      ext s; simp only [localEnergy, d1]; rw [intervalIntegral.integral_of_le hpi_le]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only [Function.uncurry]; rw [(hasDerivAt_fst_uncurry h_smooth u s).deriv]
    rw [h_fn]
    have h_diff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Set.Ioc (-π) π))
      (F := fun s u ↦
        Function.uncurry η (u, s) ^ 2 + 2 * Function.uncurry η (u, s) * d1 (u, s) ^ 2)
      (F' := fun s u ↦ H' (u, s))
      (x₀ := t) (s := Metric.ball t 1) (Metric.ball_mem_nhds t zero_lt_one)
      (Eventually.of_forall fun s ↦
        ((h_smooth.continuous.comp (continuous_id.prodMk continuous_const)).pow 2 |>.add
          (((continuous_const.mul
            (h_smooth.continuous.comp (continuous_id.prodMk continuous_const)))).mul
            ((hd1_c2.continuous.comp
              (continuous_id.prodMk continuous_const)).pow 2))).aestronglyMeasurable)
      (by
        have hc : Continuous fun u ↦
            Function.uncurry η (u, t) ^ 2 + 2 * Function.uncurry η (u, t) * d1 (u, t) ^ 2 := by
          have := h_smooth.continuous; have := hd1_c2.continuous; fun_prop
        exact hc.integrableOn_Ioc)
      (by
        have hc : Continuous fun u ↦ H' (u, t) := by
          have := h_smooth.continuous; have := hd1_c2.continuous
          have := hd2_c2.continuous; have := hd12_c1.continuous
          fun_prop
        exact hc.aestronglyMeasurable)
      (bound := fun _ ↦ sSup ((fun p : ℝ × ℝ ↦ ‖H' p‖) ''
        (Set.Icc (-π) π ×ˢ Metric.closedBall t 1)))
      (by
        refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu s hs ↦ ?_
        have hcomp : IsCompact (Set.Icc (-π) π ×ˢ Metric.closedBall t 1) :=
          isCompact_Icc.prod (isCompact_closedBall t 1)
        have hcb : Continuous fun p : ℝ × ℝ ↦ ‖H' p‖ := by
          have := h_smooth.continuous; have := hd1_c2.continuous
          have := hd2_c2.continuous; have := hd12_c1.continuous
          fun_prop
        exact le_csSup (hcomp.bddAbove_image hcb.continuousOn)
          ⟨(u, s), ⟨Set.Ioc_subset_Icc_self hu, Metric.ball_subset_closedBall hs⟩, rfl⟩)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (by
        refine Eventually.of_forall fun u s _ ↦ ?_
        have hη_s : HasDerivAt (fun r ↦ Function.uncurry η (u, r)) (d2 (u, s)) s :=
          hasDerivAt_snd_uncurry h_smooth u s
        have hd := (hd1_c2.differentiable (by norm_num)).differentiableAt (x := (u, s))
        have hpath : HasDerivAt (fun r : ℝ ↦ (u, r)) (0, 1) s :=
          (hasDerivAt_const s u).prodMk (hasDerivAt_id s)
        have hd1_s : HasDerivAt (fun r ↦ d1 (u, r)) (d12 (u, s)) s := by
          simpa [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt s hpath
        have hpow_η : HasDerivAt (fun r ↦ Function.uncurry η (u, r) ^ 2)
            ((2 : ℕ) * Function.uncurry η (u, s) ^ (2 - 1) * d2 (u, s)) s := by
          simpa [Function.comp_def] using (hasDerivAt_pow 2 (Function.uncurry η (u, s))).comp s hη_s
        have hpow_d1 : HasDerivAt (fun r ↦ d1 (u, r) ^ 2)
            ((2 : ℕ) * d1 (u, s) ^ (2 - 1) * d12 (u, s)) s := by
          simpa [Function.comp_def] using (hasDerivAt_pow 2 (d1 (u, s))).comp s hd1_s
        convert hpow_η.add ((hη_s.const_mul 2).mul hpow_d1) using 1
        dsimp only [H']
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
        ring)
    rw [h_diff.2.deriv, intervalIntegral.integral_of_le hpi_le]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only [H', f, ft]
    rw [show Function.uncurry η (u, t) = η u t from rfl,
      (hasDerivAt_fst_uncurry h_smooth u t).deriv,
      (hasDerivAt_snd_uncurry h_smooth u t).deriv, mixed_partial_symm h_smooth u t]
  rw [h_dH]
  have hf_diff : ∀ u, DifferentiableAt ℝ f u :=
    fun u ↦ (hf_c3.differentiable (by norm_num)).differentiableAt
  have hf'_diff : ∀ u, DifferentiableAt ℝ (deriv f) u :=
    fun u ↦ (hf'_c2.differentiable (by norm_num)).differentiableAt
  have hft_diff : ∀ u, DifferentiableAt ℝ ft u :=
    fun u ↦ (hft_c2.differentiable (by norm_num)).differentiableAt
  let q : ℝ → ℝ := fun u ↦ f u + (deriv f u) ^ 2
  have hq_cont : Continuous q := by
    have := hf_c3.continuous; have := hf'_c2.continuous; fun_prop
  let w : ℝ → ℝ := fun u ↦ ∫ v in (-π)..u, q v
  have hw_deriv : ∀ u, HasDerivAt w (q u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hq_cont.intervalIntegrable _ _)
      (hq_cont.stronglyMeasurableAtFilter _ _) hq_cont.continuousAt
  have hw_pi : w π = 0 := localZeroMean_of_sol h_smooth h_per h_sol t
  let r : ℝ → ℝ := fun u ↦ 2 * c * ft u - (c ^ 2 - 2 * f u) * deriv f u - w u
  have hr_deriv : ∀ u, HasDerivAt r 0 u := fun u ↦ by
    have hd := (((hft_diff u).hasDerivAt.const_mul (2 * c)).sub
      ((((hf_diff u).hasDerivAt.const_mul 2).const_sub (c ^ 2)).mul (hf'_diff u).hasDerivAt)).sub
      (hw_deriv u)
    convert hd using 1; dsimp [q, f, ft]; linarith [h_sol u t]
  have hr_const : ∀ u, r u = r 0 := fun u ↦ by
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := u)
      (fun x _ ↦ hr_deriv x) (continuous_const.intervalIntegrable 0 u)
    simp only [intervalIntegral.integral_zero] at h0; linarith
  let Φ : ℝ → ℝ := fun u ↦
    (1 / 2 : ℝ) * w u ^ 2 + (1 / 2 : ℝ) * c ^ 2 * f u ^ 2 +
      (c ^ 2 - 2 * f u) * f u * (deriv f u) ^ 2
  have hΦ_deriv : ∀ u, HasDerivAt Φ
      (c * (2 * f u * ft u + 2 * ft u * (deriv f u) ^ 2 + 4 * f u * deriv f u * deriv ft u) -
        r 0 * q u) u := fun u ↦ by
    have hd1 : HasDerivAt (fun v ↦ (1 / 2 : ℝ) * w v ^ 2) (w u * q u) u := by
      have h := ((hasDerivAt_pow 2 (w u)).comp u (hw_deriv u)).const_mul (1 / 2 : ℝ)
      simpa [Function.comp_def, pow_one, mul_assoc] using h
    have hd2 : HasDerivAt (fun v ↦ (1 / 2 : ℝ) * c ^ 2 * f v ^ 2) (c ^ 2 * f u * deriv f u) u := by
      convert ((hasDerivAt_pow 2 (f u)).comp u (hf_diff u).hasDerivAt).const_mul
        ((1 / 2 : ℝ) * c ^ 2) using 1
      · ext v; simp
      · norm_num; ring
    have hd3 := ((((hf_diff u).hasDerivAt.const_mul 2).const_sub (c ^ 2)).mul
      (hf_diff u).hasDerivAt).mul ((hasDerivAt_pow 2 (deriv f u)).comp u (hf'_diff u).hasDerivAt)
    simp only [Φ]
    convert (hd1.add hd2).add hd3 using 1
    · ext v; simp [Function.comp_def]
    · have hft_eq : 2 * c * ft u = r 0 + (c ^ 2 - 2 * f u) * deriv f u + w u := by
        have := hr_const u; simp only [r] at this; linarith
      have hsol := h_sol u t
      dsimp only [q, f, ft] at hft_eq hsol ⊢
      simp only [Function.comp_def, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      set a0 : ℝ := η u t; set a1 : ℝ := deriv (fun v ↦ η v t) u
      set a2 : ℝ := deriv (fun v ↦ deriv (fun w ↦ η w t) v) u
      set at0 : ℝ := deriv (η u) t; set at1 : ℝ := deriv (fun v ↦ deriv (η v) t) u
      have hft_eq' : 2 * c * at0 = r 0 + (c ^ 2 - 2 * a0) * a1 + w u := hft_eq
      have hsol' : 2 * c * at1 = (c ^ 2 - 2 * a0) * a2 - a1 ^ 2 + a0 := hsol
      change c * (2 * a0 * at0 + 2 * at0 * a1 ^ 2 + 4 * a0 * a1 * at1) - r 0 * (a0 + a1 ^ 2) =
        w u * (a0 + a1 ^ 2) + c ^ 2 * a0 * a1 +
          ((-(2 * a1) * a0 + (c ^ 2 - 2 * a0) * a1) * a1 ^ 2 +
            (c ^ 2 - 2 * a0) * a0 * (2 * a1 * a2))
      calc c * (2 * a0 * at0 + 2 * at0 * a1 ^ 2 + 4 * a0 * a1 * at1) - r 0 * (a0 + a1 ^ 2)
          = (a0 + a1 ^ 2) * (2 * c * at0) + 2 * a0 * a1 * (2 * c * at1) -
              r 0 * (a0 + a1 ^ 2) := by ring
        _ = (a0 + a1 ^ 2) * (r 0 + (c ^ 2 - 2 * a0) * a1 + w u) +
              2 * a0 * a1 * ((c ^ 2 - 2 * a0) * a2 - a1 ^ 2 + a0) -
              r 0 * (a0 + a1 ^ 2) := by rw [hft_eq', hsol']
        _ = w u * (a0 + a1 ^ 2) + c ^ 2 * a0 * a1 +
              ((-(2 * a1) * a0 + (c ^ 2 - 2 * a0) * a1) * a1 ^ 2 +
                (c ^ 2 - 2 * a0) * a0 * (2 * a1 * a2)) := by ring
  have h_sub_cont1 : Continuous (fun u ↦ c * (2 * f u * ft u + 2 * ft u * (deriv f u) ^ 2 +
      4 * f u * deriv f u * deriv ft u)) := by
    have := hf_c3.continuous; have := hf'_c2.continuous; have := hft_c2.continuous
    have := (cd_deriv (n := 1) hft_c2).continuous; fun_prop
  have h_integrand_cont : Continuous (fun u ↦ c * (2 * f u * ft u + 2 * ft u * (deriv f u) ^ 2 +
      4 * f u * deriv f u * deriv ft u) - r 0 * q u) :=
    h_sub_cont1.sub (continuous_const.mul hq_cont)
  rw [← intervalIntegral.integral_const_mul]
  have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hΦ_deriv u)
    (ii_loc h_integrand_cont)
  have hΦ_per : Φ π = Φ (-π) := by
    simp only [Φ]; rw [hw_pi]; simp only [f, w]
    rw [intervalIntegral.integral_same, periodic_at_pi (h_per t),
      periodic_at_pi (periodic_deriv_of_periodic (h_per t))]
  rw [hΦ_per, sub_self, intervalIntegral.integral_sub (ii_loc h_sub_cont1) (ii_loc (by fun_prop)),
    intervalIntegral.integral_const_mul (r := r 0) (f := q)] at h_ftc
  have hq0 : ∫ u in (-π)..π, q u = 0 := hw_pi
  rw [hq0, mul_zero, sub_zero] at h_ftc; exact h_ftc

/-- Euler-Lagrange variational derivative of $\frac{1}{2} c^2 Q(\eta) - \frac{1}{2} H(\eta)$
(`action-toy`) along $\eta + \varepsilon \delta$, yielding
$\int_{-\pi}^{\pi} \delta(u)[-(c^2 - 2\eta(u))\eta''(u) + (\eta'(u))^2 - \eta(u)]\,du$. -/
theorem hasDerivAt_localLagrangian {c : ℝ} {η δ : ℝ → ℝ}
    (hη_per : Function.Periodic η (2 * π)) (hδ_per : Function.Periodic δ (2 * π))
    (hη_c2 : ContDiff ℝ 2 η) (hδ_c1 : ContDiff ℝ 1 δ) :
    HasDerivAt
      (fun ε : ℝ ↦ (1 / 2 : ℝ) * c ^ 2 * localMomentum (fun u ↦ η u + ε * δ u) -
        (1 / 2 : ℝ) * localEnergy (fun u ↦ η u + ε * δ u))
      (l2Inner δ (fun u ↦ -(c ^ 2 - 2 * η u) * deriv (deriv η) u + (deriv η u) ^ 2 - η u)) 0 := by
  have hη'_c1 : ContDiff ℝ 1 (deriv η) := cd_deriv (n := 1) hη_c2
  have hη''_c0 : ContDiff ℝ 0 (deriv (deriv η)) := cd_deriv (n := 0) hη'_c1
  have hδ'_c0 : ContDiff ℝ 0 (deriv δ) := cd_deriv (n := 0) hδ_c1
  have hη_diff : ∀ u, DifferentiableAt ℝ η u :=
    fun u ↦ (hη_c2.differentiable (by norm_num)).differentiableAt
  have hη'_diff : ∀ u, DifferentiableAt ℝ (deriv η) u :=
    fun u ↦ (hη'_c1.differentiable (by norm_num)).differentiableAt
  have hδ_diff : ∀ u, DifferentiableAt ℝ δ u :=
    fun u ↦ (hδ_c1.differentiable (by norm_num)).differentiableAt
  have h_deriv_sum : ∀ (ε u : ℝ),
      deriv (fun v ↦ η v + ε * δ v) u = deriv η u + ε * deriv δ u := fun ε u ↦
    ((hη_diff u).hasDerivAt.add ((hδ_diff u).hasDerivAt.const_mul ε)).deriv
  let p0 := fun u ↦ (1 / 2 : ℝ) * c ^ 2 * (deriv η u) ^ 2 -
    (1 / 2 : ℝ) * (η u ^ 2 + 2 * η u * (deriv η u) ^ 2)
  let p1 := fun u ↦ c ^ 2 * (deriv η u * deriv δ u) - δ u * η u -
    δ u * (deriv η u) ^ 2 - 2 * (η u * deriv η u * deriv δ u)
  let p2 := fun u ↦ (1 / 2 : ℝ) * c ^ 2 * (deriv δ u) ^ 2 - η u * (deriv δ u) ^ 2 -
    (1 / 2 : ℝ) * (δ u * δ u) - 2 * (δ u * (deriv η u * deriv δ u))
  let p3 := fun u ↦ -(δ u * (deriv δ u) ^ 2)
  have hη_c := hη_c2.continuous; have hη'_c := hη'_c1.continuous
  have hδ_c := hδ_c1.continuous; have hδ'_c := hδ'_c0.continuous
  have heq : (fun ε : ℝ ↦ (1 / 2 : ℝ) * c ^ 2 * localMomentum (fun u ↦ η u + ε * δ u) -
      (1 / 2 : ℝ) * localEnergy (fun u ↦ η u + ε * δ u)) =
      fun ε : ℝ ↦ ∫ u in (-π)..π, (p0 u + ε * p1 u + ε ^ 2 * p2 u + ε ^ 3 * p3 u) := by
    ext ε
    have hd_cont : Continuous (deriv (fun v ↦ η v + ε * δ v)) := by
      rw [funext (h_deriv_sum ε)]; fun_prop
    have h_pert_cont : Continuous (fun v ↦ η v + ε * δ v) := by fun_prop
    dsimp [localMomentum, localEnergy]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (ii_loc (by fun_prop)) (ii_loc (by fun_prop))]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [h_deriv_sum]; dsimp [p0, p1, p2, p3]; ring
  rw [heq]
  convert hasDerivAt_integral_cubic_loc
    (by fun_prop : Continuous p0) (by fun_prop : Continuous p1)
    (by fun_prop : Continuous p2) (by fun_prop : Continuous p3) using 1
  have h_ibp1 : l2Inner (deriv η) (deriv δ) = -l2Inner (deriv (deriv η)) δ := by
    have := l2Inner_deriv_left (periodic_deriv_of_periodic hη_per) hδ_per
      hη'_diff hη''_c0.continuous hδ_diff hδ'_c0.continuous; linarith
  have h_ibp2 : l2Inner (fun u ↦ η u * deriv η u) (deriv δ) =
      -l2Inner (fun u ↦ (deriv η u) ^ 2 + η u * deriv (deriv η) u) δ := by
    have hp : Function.Periodic (fun u ↦ η u * deriv η u) (2 * π) := fun u ↦ by
      simp [hη_per u, periodic_deriv_of_periodic hη_per u]
    have hd : ∀ u, HasDerivAt (fun v ↦ η v * deriv η v)
        ((deriv η u) ^ 2 + η u * deriv (deriv η) u) u := fun u ↦ by
      convert (hη_diff u).hasDerivAt.mul (hη'_diff u).hasDerivAt using 1; ring
    have hdeq : deriv (fun v ↦ η v * deriv η v) =
        fun u ↦ (deriv η u) ^ 2 + η u * deriv (deriv η) u := funext fun u ↦ (hd u).deriv
    have h := l2Inner_deriv_left hp hδ_per (fun u ↦ (hd u).differentiableAt)
      (by rw [hdeq]; fun_prop) hδ_diff hδ'_c0.continuous
    rw [hdeq] at h; linarith
  have h1 : ∫ u in (-π)..π, p1 u = c ^ 2 * l2Inner (deriv η) (deriv δ) - l2Inner δ η -
      l2Inner δ (fun u ↦ (deriv η u) ^ 2) - 2 * l2Inner (fun u ↦ η u * deriv η u) (deriv δ) := by
    simp only [p1, l2Inner_def]
    rw [intervalIntegral.integral_sub (ii_loc (by fun_prop)) (ii_loc (by fun_prop)),
      intervalIntegral.integral_sub (ii_loc (by fun_prop)) (ii_loc (by fun_prop)),
      intervalIntegral.integral_sub (ii_loc (by fun_prop)) (ii_loc (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h2 : l2Inner δ (fun u ↦ -(c ^ 2 - 2 * η u) * deriv (deriv η) u + (deriv η u) ^ 2 - η u) =
      (-c ^ 2) * l2Inner (deriv (deriv η)) δ - l2Inner δ η - l2Inner δ (fun u ↦ (deriv η u) ^ 2) +
        2 * l2Inner (fun u ↦ (deriv η u) ^ 2 + η u * deriv (deriv η) u) δ := by
    simp only [l2Inner_def]
    rw [show (fun u ↦ δ u * (-(c ^ 2 - 2 * η u) * deriv (deriv η) u + (deriv η u) ^ 2 - η u)) =
          fun u ↦ (-c ^ 2) * (deriv (deriv η) u * δ u) - δ u * η u -
            δ u * (deriv η u) ^ 2 + 2 * ((deriv η u ^ 2 + η u * deriv (deriv η) u) * δ u) by
        ext u; ring,
      intervalIntegral.integral_add (ii_loc (by fun_prop)) (ii_loc (by fun_prop)),
      intervalIntegral.integral_sub (ii_loc (by fun_prop)) (ii_loc (by fun_prop)),
      intervalIntegral.integral_sub (ii_loc (by fun_prop)) (ii_loc (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linear_combination h2 - h1 - c ^ 2 * h_ibp1 + 2 * h_ibp2

/-- Periodic zero-mean projection $(\Pi_0 f)(u) = f(u) - \frac{1}{2\pi} \int_{-\pi}^{\pi} f(v)\,dv$
on $\mathbb{R} \to \mathbb{R}$. -/
@[expose] def localProjZeroMean (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  f u - (2 * π)⁻¹ * ∫ v in (-π)..π, f v

/-- Definitional unfolding of `localProjZeroMean`. -/
theorem localProjZeroMean_def (f : ℝ → ℝ) (u : ℝ) :
    localProjZeroMean f u = f u - (2 * π)⁻¹ * ∫ v in (-π)..π, f v := rfl

/-- Periodic zero-mean antiderivative $\Pi_0 \partial_u^{-1} \Pi_0 f$ on $2\pi$-periodic continuous
functions: the unique $2\pi$-periodic mean-zero antiderivative of $\Pi_0 f$. -/
@[expose] def localInvDerivZeroMean (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  localProjZeroMean (fun w ↦ ∫ v in (-π)..w, localProjZeroMean f v) u

/-- Definitional unfolding of `localInvDerivZeroMean`. -/
theorem localInvDerivZeroMean_def (f : ℝ → ℝ) (u : ℝ) :
    localInvDerivZeroMean f u =
      localProjZeroMean (fun w ↦ ∫ v in (-π)..w, localProjZeroMean f v) u := rfl

/-- `localProjZeroMean` preserves $2\pi$-periodicity. -/
theorem localProjZeroMean_periodic {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π)) :
    Function.Periodic (localProjZeroMean f) (2 * π) := fun u ↦ by
  simp only [localProjZeroMean, hf u]

/-- The integral of `localProjZeroMean f` over $[-\pi, \pi]$ vanishes for continuous $f$. -/
theorem localProjZeroMean_integral_eq_zero {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ u in (-π)..π, localProjZeroMean f u = 0 := by
  simp only [localProjZeroMean]
  rw [intervalIntegral.integral_sub (ii_loc hf) (ii_loc continuous_const),
    intervalIntegral.integral_const, smul_eq_mul,
    show (π - -π) * ((2 * π)⁻¹ * ∫ v in (-π)..π, f v) =
      ((2 * π) * (2 * π)⁻¹) * ∫ v in (-π)..π, f v by ring,
    mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul, sub_self]

/-- Spatial derivative of `localInvDerivZeroMean f` equals `localProjZeroMean f`. -/
theorem localInvDerivZeroMean_hasDerivAt {f : ℝ → ℝ} (hf : Continuous f) (u : ℝ) :
    HasDerivAt (localInvDerivZeroMean f) (localProjZeroMean f u) u := by
  have hp : Continuous (localProjZeroMean f) := hf.sub continuous_const
  have hd : HasDerivAt (fun w ↦ ∫ v in (-π)..w, localProjZeroMean f v)
      (localProjZeroMean f u) u :=
    intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable _ _)
      (hp.stronglyMeasurableAtFilter _ _) hp.continuousAt
  exact hd.sub_const
    ((2 * π)⁻¹ * ∫ x in (-π)..π, ∫ v in (-π)..x, localProjZeroMean f v)

/-- `localInvDerivZeroMean f` is $2\pi$-periodic whenever $f$ is continuous and $2\pi$-periodic. -/
theorem localInvDerivZeroMean_periodic {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * π)) (hf : Continuous f) :
    Function.Periodic (localInvDerivZeroMean f) (2 * π) := fun u ↦ by
  have hp_per : Function.Periodic (localProjZeroMean f) (2 * π) :=
    localProjZeroMean_periodic hf_per
  have hp_cont : Continuous (localProjZeroMean f) := hf.sub continuous_const
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hp_cont.intervalIntegrable (μ := volume) (-π) u)
    (hp_cont.intervalIntegrable (μ := volume) u (u + 2 * π))
  have hper_int : ∫ v in u..(u + 2 * π), localProjZeroMean f v =
      ∫ v in (-π)..π, localProjZeroMean f v := by
    simpa [show -π + 2 * π = π by ring] using (hp_per.intervalIntegral_add_eq u (-π))
  have hzero : ∫ v in (-π)..π, localProjZeroMean f v = 0 :=
    localProjZeroMean_integral_eq_zero hf
  have hint_eq : ∫ v in (-π)..(u + 2 * π), localProjZeroMean f v =
      ∫ v in (-π)..u, localProjZeroMean f v := by
    linarith
  change (∫ v in (-π)..(u + 2 * π), localProjZeroMean f v) -
      (2 * π)⁻¹ * ∫ w in (-π)..π, ∫ v in (-π)..w, localProjZeroMean f v =
    (∫ v in (-π)..u, localProjZeroMean f v) -
      (2 * π)⁻¹ * ∫ w in (-π)..π, ∫ v in (-π)..w, localProjZeroMean f v
  rw [hint_eq]

/-- `localInvDerivZeroMean f` has zero mean over $[-\pi, \pi]$ for continuous $f$. -/
theorem localInvDerivZeroMean_integral_eq_zero {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ u in (-π)..π, localInvDerivZeroMean f u = 0 := by
  have hp_cont : Continuous (localProjZeroMean f) := hf.sub continuous_const
  have hprim_cont : Continuous fun w ↦ ∫ v in (-π)..w, localProjZeroMean f v :=
    continuous_iff_continuousAt.mpr fun u ↦
      (intervalIntegral.integral_hasDerivAt_right (hp_cont.intervalIntegrable _ _)
        (hp_cont.stronglyMeasurableAtFilter _ _) hp_cont.continuousAt).continuousAt
  exact localProjZeroMean_integral_eq_zero hprim_cont

/-- Nonlocal-in-space evolution form (`local-evolution`, eq. 222) of the local shallow-water
model: $2 c \partial_t \eta = (c^2 - 2\eta) \partial_u \eta +
\Pi_0 \partial_u^{-1} \Pi_0 [(\partial_u \eta)^2 + \eta]$. -/
def SatisfiesLocalEvolution (c : ℝ) (η : ℝ → ℝ → ℝ) : Prop :=
  ∀ u t : ℝ, 2 * c * deriv (η u) t =
    (c ^ 2 - 2 * η u t) * deriv (fun v ↦ η v t) u +
      localInvDerivZeroMean (fun v ↦ (deriv (fun w ↦ η w t) v) ^ 2 + η v t) u

/-- Definitional characterization of `SatisfiesLocalEvolution`. -/
theorem satisfiesLocalEvolution_iff (c : ℝ) (η : ℝ → ℝ → ℝ) :
    SatisfiesLocalEvolution c η ↔
      ∀ u t : ℝ, 2 * c * deriv (η u) t =
        (c ^ 2 - 2 * η u t) * deriv (fun v ↦ η v t) u +
          localInvDerivZeroMean (fun v ↦ (deriv (fun w ↦ η w t) v) ^ 2 + η v t) u :=
  Iff.rfl

private lemma hasDerivAt_localMass_uncurry {η : ℝ → ℝ → ℝ}
    (h_smooth : ContDiff ℝ 3 (Function.uncurry η)) (t : ℝ) :
    HasDerivAt (fun s ↦ localMass (fun u ↦ η u s))
      (∫ u in (-π)..π, deriv (η u) t) t := by
  let d2 : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ (Function.uncurry η) p (0, 1)
  have hd2_c2 : ContDiff ℝ 2 d2 :=
    (h_smooth.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hpi_le : -π ≤ π := by linarith [Real.pi_pos]
  have h_fn : (fun s ↦ localMass (fun u ↦ η u s)) =
      fun s ↦ ∫ u in Set.Ioc (-π) π, Function.uncurry η (u, s) := by
    ext s; simp only [localMass, Function.uncurry]; rw [intervalIntegral.integral_of_le hpi_le]
  rw [h_fn]
  have h_diff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioc (-π) π))
    (F := fun s u ↦ Function.uncurry η (u, s)) (F' := fun s u ↦ d2 (u, s))
    (x₀ := t) (s := Metric.ball t 1) (Metric.ball_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun s ↦
      (h_smooth.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    ((h_smooth.continuous.comp (continuous_id.prodMk continuous_const)).integrableOn_Ioc)
    ((hd2_c2.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (bound := fun _ ↦ sSup ((fun p : ℝ × ℝ ↦ ‖d2 p‖) ''
      (Set.Icc (-π) π ×ˢ Metric.closedBall t 1)))
    (by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu s hs ↦ ?_
      have hcomp : IsCompact (Set.Icc (-π) π ×ˢ Metric.closedBall t 1) :=
        isCompact_Icc.prod (isCompact_closedBall t 1)
      exact le_csSup (hcomp.bddAbove_image hd2_c2.continuous.norm.continuousOn)
        ⟨(u, s), ⟨Set.Ioc_subset_Icc_self hu, Metric.ball_subset_closedBall hs⟩, rfl⟩)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (Eventually.of_forall fun u s _ ↦ hasDerivAt_snd_uncurry h_smooth u s)
  refine h_diff.2.congr_deriv ?_
  rw [intervalIntegral.integral_of_le hpi_le]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  exact (hasDerivAt_snd_uncurry h_smooth u t).deriv.symm

private lemma localSlice_props {η : ℝ → ℝ → ℝ}
    (h_smooth : ContDiff ℝ 3 (Function.uncurry η)) (t : ℝ) :
    ContDiff ℝ 3 (fun v ↦ η v t) ∧
      ContDiff ℝ 2 (deriv fun v ↦ η v t) ∧
      ContDiff ℝ 2 (fun v ↦ deriv (η v) t) ∧
      Continuous fun v ↦ (deriv (fun w ↦ η w t) v) ^ 2 + η v t := by
  have hf_c3 : ContDiff ℝ 3 fun v ↦ η v t := h_smooth.comp (contDiff_id.prodMk contDiff_const)
  have hf'_c2 : ContDiff ℝ 2 (deriv fun v ↦ η v t) := cd_deriv (n := 2) hf_c3
  have hft_c2 : ContDiff ℝ 2 fun v ↦ deriv (η v) t := contDiff_time_slice h_smooth t
  have hg_cont : Continuous fun v ↦ (deriv (fun w ↦ η w t) v) ^ 2 + η v t := by
    have := hf_c3.continuous; have := hf'_c2.continuous; fun_prop
  exact ⟨hf_c3, hf'_c2, hft_c2, hg_cont⟩

/-- Every smooth $2\pi$-periodic solution of (`toy-model`) with $c \ne 0$ solves the nonlocal-in-
space evolution equation (`local-evolution`). -/
theorem localEvolution_of_localModel {c : ℝ} (hc : c ≠ 0) {η : ℝ → ℝ → ℝ}
    (h_smooth : ContDiff ℝ 3 (Function.uncurry η))
    (h_per : ∀ t, Function.Periodic (fun u ↦ η u t) (2 * π))
    (h_sol : SatisfiesLocalModel c η) :
    SatisfiesLocalEvolution c η := by
  intro u t
  let f : ℝ → ℝ := fun v ↦ η v t
  let ft : ℝ → ℝ := fun v ↦ deriv (η v) t
  let g : ℝ → ℝ := fun v ↦ (deriv f v) ^ 2 + f v
  obtain ⟨hf_c3, hf'_c2, hft_c2, hg_cont⟩ := localSlice_props h_smooth t
  have hzm : ∫ v in (-π)..π, g v = 0 := by
    simpa only [IsLocalZeroMean, g, f, add_comm] using localZeroMean_of_sol h_smooth h_per h_sol t
  let R : ℝ → ℝ := fun v ↦ 2 * c * ft v - (c ^ 2 - 2 * f v) * deriv f v -
    localInvDerivZeroMean g v
  have hR_deriv : ∀ v, HasDerivAt R 0 v := fun v ↦ by
    have hf1 := ((hf_c3.differentiable (by norm_num)).differentiableAt (x := v)).hasDerivAt
    have hf2 := ((hf'_c2.differentiable (by norm_num)).differentiableAt (x := v)).hasDerivAt
    have hft1 := ((hft_c2.differentiable (by norm_num)).differentiableAt (x := v)).hasDerivAt
    have hinv := localInvDerivZeroMean_hasDerivAt hg_cont v
    have hlp : localProjZeroMean g v = g v := by simp [localProjZeroMean, hzm]
    rw [hlp] at hinv
    have hd := ((hft1.const_mul (2 * c)).sub
      ((((hf1.const_mul 2).const_sub (c ^ 2)).mul hf2))).sub hinv
    convert hd using 1
    have hsol := h_sol v t
    dsimp [f, ft, g] at hsol ⊢
    linarith
  have hR_const : ∀ v, R v = R 0 := fun v ↦ by
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := v)
      (fun x _ ↦ hR_deriv x) (continuous_const.intervalIntegrable 0 v)
    simp only [intervalIntegral.integral_zero] at h0; linarith
  have h_dmass : ∫ v in (-π)..π, ft v = 0 := by
    have hd := (hasDerivAt_localMass_uncurry h_smooth t).deriv
    have hzero := localMass_deriv_eq_zero hc h_smooth h_per h_sol t
    dsimp [ft]; linarith
  have h_flux : ∫ v in (-π)..π, (c ^ 2 - 2 * f v) * deriv f v = 0 := by
    let P : ℝ → ℝ := fun v ↦ c ^ 2 * f v - (f v) ^ 2
    have hP_d : ∀ v, HasDerivAt P ((c ^ 2 - 2 * f v) * deriv f v) v := fun v ↦ by
      have hf1 := ((hf_c3.differentiable (by norm_num)).differentiableAt (x := v)).hasDerivAt
      have hsq : HasDerivAt (fun x ↦ (f x) ^ 2) ((2 : ℕ) * f v ^ (2 - 1) * deriv f v) v :=
        (hasDerivAt_pow 2 (f v)).comp v hf1
      have hd := (hf1.const_mul (c ^ 2)).sub hsq
      refine hd.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    have hP_cont : Continuous fun v ↦ (c ^ 2 - 2 * f v) * deriv f v := by
      have := hf_c3.continuous; have := hf'_c2.continuous; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hP_d x) (ii_loc hP_cont)]
    simp only [P, f, periodic_at_pi (h_per t), sub_self]
  have h_inv_int : ∫ v in (-π)..π, localInvDerivZeroMean g v = 0 :=
    localInvDerivZeroMean_integral_eq_zero hg_cont
  have hR_int : ∫ v in (-π)..π, R v = 0 := by
    have hft_cont : Continuous ft := hft_c2.continuous
    have hflux_cont : Continuous fun v ↦ (c ^ 2 - 2 * f v) * deriv f v := by
      have := hf_c3.continuous; have := hf'_c2.continuous; fun_prop
    have hinv_cont : Continuous (localInvDerivZeroMean g) :=
      continuous_iff_continuousAt.mpr fun v ↦
        (localInvDerivZeroMean_hasDerivAt hg_cont v).continuousAt
    simp only [R]
    rw [intervalIntegral.integral_sub (ii_loc (by fun_prop)) (ii_loc hinv_cont),
      intervalIntegral.integral_sub (ii_loc (by fun_prop)) (ii_loc hflux_cont),
      intervalIntegral.integral_const_mul, h_dmass, mul_zero, h_flux, h_inv_int, sub_zero,
      sub_zero]
  have h_cst_int : ∫ v in (-π)..π, R v = (2 * π) * R 0 := by
    rw [intervalIntegral.integral_congr (fun v _ ↦ hR_const v), intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  have hR0 : R 0 = 0 := by
    have hprod : (2 * π) * R 0 = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left Real.two_pi_pos.ne'
  have hRu : R u = 0 := (hR_const u).trans hR0
  dsimp [R, f, ft, g] at hRu
  linarith

/-- Any smooth solution of (`local-evolution`) satisfying the zero-mean constraint `IsLocalZeroMean`
solves (`toy-model`) (`SatisfiesLocalModel`). -/
theorem localModel_of_localEvolution_and_zeroMean {c : ℝ} {η : ℝ → ℝ → ℝ}
    (h_smooth : ContDiff ℝ 3 (Function.uncurry η))
    (h_ev : SatisfiesLocalEvolution c η)
    (h_zm : ∀ t, IsLocalZeroMean (fun u ↦ η u t)) :
    SatisfiesLocalModel c η := by
  intro u t
  let f : ℝ → ℝ := fun v ↦ η v t
  let ft : ℝ → ℝ := fun v ↦ deriv (η v) t
  let g : ℝ → ℝ := fun v ↦ (deriv f v) ^ 2 + f v
  obtain ⟨hf_c3, hf'_c2, hft_c2, hg_cont⟩ := localSlice_props h_smooth t
  have hzm_eq : ∫ v in (-π)..π, g v = 0 := by
    simpa only [IsLocalZeroMean, g, f, add_comm] using h_zm t
  have hd_lhs : HasDerivAt (fun v ↦ 2 * c * ft v) (2 * c * deriv ft u) u :=
    ((hft_c2.differentiable (by norm_num)).differentiableAt (x := u)).hasDerivAt.const_mul (2 * c)
  have hf1 := ((hf_c3.differentiable (by norm_num)).differentiableAt (x := u)).hasDerivAt
  have hf2 := ((hf'_c2.differentiable (by norm_num)).differentiableAt (x := u)).hasDerivAt
  have hinv := localInvDerivZeroMean_hasDerivAt hg_cont u
  have hlp : localProjZeroMean g u = g u := by simp [localProjZeroMean, hzm_eq]
  rw [hlp] at hinv
  have hd_rhs := (((hf1.const_mul 2).const_sub (c ^ 2)).mul hf2).add hinv
  have hfn_eq : (fun v ↦ 2 * c * ft v) =
      fun v ↦ (c ^ 2 - 2 * f v) * deriv f v + localInvDerivZeroMean g v :=
    funext fun v ↦ h_ev v t
  rw [hfn_eq] at hd_lhs
  have heq := hd_lhs.unique hd_rhs
  dsimp [f, ft, g] at heq
  linarith

/-- Equivalence between (`toy-model`) (`SatisfiesLocalModel`) and (`local-evolution`)
(`SatisfiesLocalEvolution`) paired with the zero-mean constraint `IsLocalZeroMean` for smooth
$2\pi$-periodic functions with $c \ne 0$. -/
theorem satisfiesLocalModel_iff_satisfiesLocalEvolution_and_zeroMean {c : ℝ} (hc : c ≠ 0)
    {η : ℝ → ℝ → ℝ} (h_smooth : ContDiff ℝ 3 (Function.uncurry η))
    (h_per : ∀ t, Function.Periodic (fun u ↦ η u t) (2 * π)) :
    SatisfiesLocalModel c η ↔
      (SatisfiesLocalEvolution c η ∧ ∀ t, IsLocalZeroMean (fun u ↦ η u t)) :=
  ⟨fun h ↦
      ⟨localEvolution_of_localModel hc h_smooth h_per h, localZeroMean_of_sol h_smooth h_per h⟩,
   fun h ↦ localModel_of_localEvolution_and_zeroMean h_smooth h.1 h.2⟩

/-! ### Appendix B: Shallow-water rescaled form (`lin-toy-model`) and local model equivalence -/

/-- The intermediate form (`lin-toy-model`, Appendix B) arising from the shallow-water rescaling:
$-2\tilde{c}\,\partial_{\tilde{u}}\partial_{\tilde{t}}\tilde{\eta} = (-\tilde{c}^2
\partial_{\tilde{u}}^2 - 1)\tilde{\eta} + \tilde{\eta}\partial_{\tilde{u}}^2\tilde{\eta} +
\frac{1}{2}\partial_{\tilde{u}}^2(\tilde{\eta}^2)$. -/
def SatisfiesLinToyModel (c : ℝ) (η : ℝ → ℝ → ℝ) : Prop :=
  ∀ u t : ℝ, -2 * c * deriv (fun v ↦ deriv (η v) t) u =
    (-c ^ 2 * deriv (fun v ↦ deriv (fun w ↦ η w t) v) u - η u t) +
      η u t * deriv (fun v ↦ deriv (fun w ↦ η w t) v) u +
      (1 / 2 : ℝ) * deriv (fun v ↦ deriv (fun w ↦ (η w t) ^ 2) v) u

/-- Algebraic equivalence between (`lin-toy-model`) and (`toy-model`) (`SatisfiesLocalModel`) for
smooth functions (`ContDiff ℝ 3 (uncurry η)`). -/
theorem satisfiesLinToyModel_iff_satisfiesLocalModel (c : ℝ) {η : ℝ → ℝ → ℝ}
    (h_smooth : ContDiff ℝ 3 (Function.uncurry η)) :
    SatisfiesLinToyModel c η ↔ SatisfiesLocalModel c η := by
  have hsq : ∀ u t : ℝ,
      deriv (fun v ↦ deriv (fun w ↦ (η w t) ^ 2) v) u =
        2 * (deriv (fun v ↦ η v t) u) ^ 2 +
          2 * η u t * deriv (fun v ↦ deriv (fun w ↦ η w t) v) u := fun u t ↦ by
    have hf : ContDiff ℝ 3 (fun w ↦ η w t) := h_smooth.comp (contDiff_id.prodMk contDiff_const)
    have hf' : ContDiff ℝ 2 (deriv (fun w ↦ η w t)) := cd_deriv (n := 2) hf
    have hdiff : ∀ v, DifferentiableAt ℝ (fun w ↦ η w t) v :=
      fun v ↦ (hf.differentiable (by norm_num)).differentiableAt
    have h1 : (fun v ↦ deriv (fun w ↦ (η w t) ^ 2) v) =
        fun v ↦ 2 * η v t * deriv (fun w ↦ η w t) v := by
      ext v
      have hd := (hasDerivAt_pow 2 (η v t)).comp v (hdiff v).hasDerivAt
      simpa [Function.comp_def, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_assoc] using hd.deriv
    rw [h1]
    have hd2 := ((hdiff u).hasDerivAt.const_mul 2).mul
      ((hf'.differentiable (by norm_num)).differentiableAt (x := u)).hasDerivAt
    have hd2' : deriv (fun v ↦ 2 * η v t * deriv (fun w ↦ η w t) v) u =
        2 * (deriv (fun v ↦ η v t) u) ^ 2 +
          2 * η u t * deriv (fun v ↦ deriv (fun w ↦ η w t) v) u := by
      have hdeq : ((fun y ↦ 2 * η y t) * deriv (fun w ↦ η w t)) =
          fun v ↦ 2 * η v t * deriv (fun w ↦ η w t) v := rfl
      rw [hdeq] at hd2
      rw [hd2.deriv]
      ring
    exact hd2'
  constructor
  · intro h u t
    have h0 := h u t
    rw [hsq u t] at h0
    linarith
  · intro h u t
    have h0 := h u t
    rw [hsq u t]
    linarith

/-- Shallow-water scaling transformation (`app-B`, eq. 1327–1338): substituting the shallow-water
truncations $\tilde{T}_h^{-1} \mapsto -\frac{1}{3} h \partial_u$ and $\tilde{K}_h \mapsto
-\frac{1}{3} h \partial_u^2$ into the scalar model under $\tilde{\eta}(\tilde{u}, \tilde{t}) =
h\,\eta(3^{-1/2}\tilde{u}, 3^{-1/2}h^{1/2}\tilde{t})$ and $\tilde{c} = h^{1/2} c$ yields
`SatisfiesLinToyModel`. -/
theorem rescaled_truncated_nonlocal_iff_satisfiesLinToyModel {h c : ℝ} (hh : 0 < h)
    {η : ℝ → ℝ → ℝ} (h_smooth : ContDiff ℝ 3 (Function.uncurry η)) :
    let α : ℝ := (Real.sqrt 3)⁻¹
    let β : ℝ := Real.sqrt h * (Real.sqrt 3)⁻¹
    let ηTilde : ℝ → ℝ → ℝ := fun uT tT ↦ h * η (α * uT) (β * tT)
    let cTilde : ℝ := Real.sqrt h * c
    (∀ u t : ℝ,
      2 * c * (-(1 / 3 : ℝ) * h * deriv (fun v ↦ deriv (η v) t) u) =
        c ^ 2 * (-(1 / 3 : ℝ) * h * deriv (fun v ↦ deriv (fun w ↦ η w t) v) u) - η u t -
          η u t * (-(1 / 3 : ℝ) * h * deriv (fun v ↦ deriv (fun w ↦ η w t) v) u) -
          (1 / 2 : ℝ) * (-(1 / 3 : ℝ) * h * deriv (fun v ↦ deriv (fun w ↦ (η w t) ^ 2) v) u)) ↔
      SatisfiesLinToyModel cTilde ηTilde := by
  intro α β ηTilde cTilde
  have hα_ne : α ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hβ_ne : β ≠ 0 := mul_ne_zero (Real.sqrt_pos.mpr hh).ne' hα_ne
  have h_ut : ∀ uT tT : ℝ,
      deriv (fun v ↦ deriv (ηTilde v) tT) uT =
        h * α * β * deriv (fun v ↦ deriv (η v) (β * tT)) (α * uT) := fun uT tT ↦ by
    have hft : ∀ v, deriv (ηTilde v) tT = h * β * deriv (η (α * v)) (β * tT) := fun v ↦ by
      have hd := (hasDerivAt_snd_uncurry h_smooth (α * v) (β * tT)).comp tT
        ((hasDerivAt_id tT).const_mul β)
      have hd' := hd.const_mul h
      have heq : (fun y ↦ h * (η (α * v) ∘ HMul.hMul β) y) = ηTilde v := rfl
      rw [heq] at hd'
      have hsd := (hasDerivAt_snd_uncurry h_smooth (α * v) (β * tT)).deriv
      rw [hd'.deriv, hsd]
      ring
    simp_rw [hft]
    let ft : ℝ → ℝ := fun w ↦ deriv (η w) (β * tT)
    have hft_c2 : ContDiff ℝ 2 ft := contDiff_time_slice h_smooth (β * tT)
    have h1 := ((hft_c2.differentiable (by norm_num)).differentiableAt
      (x := α * uT)).hasDerivAt.comp uT ((hasDerivAt_id uT).const_mul α)
    have h2 := h1.const_mul (h * β)
    simpa [ft, Function.comp_def] using h2.deriv.trans (by ring)
  have h_uu : ∀ (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (uT : ℝ),
      deriv (fun v ↦ deriv (fun w ↦ f (α * w)) v) uT =
        α ^ 2 * deriv (fun v ↦ deriv f v) (α * uT) := fun f hf uT ↦ by
    have hf1 : ContDiff ℝ 1 (deriv f) := cd_deriv (n := 1) hf
    have h1 : ∀ v, deriv (fun w ↦ f (α * w)) v = α * deriv f (α * v) := fun v ↦ by
      have hd := ((hf.differentiable (by norm_num)).differentiableAt
        (x := α * v)).hasDerivAt.comp v ((hasDerivAt_id v).const_mul α)
      simpa [Function.comp_def] using hd.deriv.trans (by ring)
    simp_rw [h1]
    have hd2 := (((hf1.differentiable (by norm_num)).differentiableAt
      (x := α * uT)).hasDerivAt.comp uT ((hasDerivAt_id uT).const_mul α)).const_mul α
    simpa [Function.comp_def, sq] using hd2.deriv.trans (by ring)
  have h_scale : ∀ uT tT : ℝ,
      (-2 * cTilde * deriv (fun v ↦ deriv (ηTilde v) tT) uT -
        ((-cTilde ^ 2 * deriv (fun v ↦ deriv (fun w ↦ ηTilde w tT) v) uT - ηTilde uT tT) +
          ηTilde uT tT * deriv (fun v ↦ deriv (fun w ↦ ηTilde w tT) v) uT +
          (1 / 2 : ℝ) * deriv (fun v ↦ deriv (fun w ↦ (ηTilde w tT) ^ 2) v) uT)) =
      h * (2 * c * (-(1 / 3 : ℝ) * h * deriv (fun v ↦ deriv (η v) (β * tT)) (α * uT)) -
        (c ^ 2 * (-(1 / 3 : ℝ) * h * deriv (fun v ↦ deriv (fun w ↦ η w (β * tT)) v) (α * uT)) -
          η (α * uT) (β * tT) -
          η (α * uT) (β * tT) *
            (-(1 / 3 : ℝ) * h * deriv (fun v ↦ deriv (fun w ↦ η w (β * tT)) v) (α * uT)) -
          (1 / 2 : ℝ) * (-(1 / 3 : ℝ) * h *
            deriv (fun v ↦ deriv (fun w ↦ (η w (β * tT)) ^ 2) v) (α * uT)))) := by
    intro uT tT
    have hη_s : ContDiff ℝ 3 (fun w ↦ η w (β * tT)) :=
      h_smooth.comp (contDiff_id.prodMk contDiff_const)
    have hη_sq_s : ContDiff ℝ 3 (fun w ↦ (η w (β * tT)) ^ 2) := hη_s.pow 2
    have huu1 : deriv (fun v ↦ deriv (fun w ↦ ηTilde w tT) v) uT =
        h * α ^ 2 * deriv (fun v ↦ deriv (fun w ↦ η w (β * tT)) v) (α * uT) := by
      have heq : (fun w ↦ ηTilde w tT) = fun w ↦ h * η (α * w) (β * tT) := rfl
      have hconst : ∀ v, deriv (fun w ↦ h * η (α * w) (β * tT)) v =
          h * deriv (fun w ↦ η (α * w) (β * tT)) v := fun v ↦ by
        have hd := ((hη_s.differentiable (by norm_num)).differentiableAt
          (x := α * v)).hasDerivAt.comp v ((hasDerivAt_id v).const_mul α)
        have hderiv : deriv (fun w ↦ η (α * w) (β * tT)) v =
            deriv (fun w ↦ η w (β * tT)) (α * v) * α := by
          simpa [Function.comp_def] using hd.deriv
        have hd' := hd.const_mul h
        simp [hderiv] at hd' ⊢
      have hconst2 : deriv (fun v ↦ h * deriv (fun w ↦ η (α * w) (β * tT)) v) uT =
          h * deriv (fun v ↦ deriv (fun w ↦ η (α * w) (β * tT)) v) uT := by
        have hf1 : ContDiff ℝ 1 (deriv fun w ↦ η (α * w) (β * tT)) :=
          cd_deriv (n := 1) (hη_s.comp (contDiff_const.mul contDiff_id) |>.of_le (by norm_num))
        exact (((hf1.differentiable (by norm_num)).differentiableAt
          (x := uT)).hasDerivAt.const_mul h).deriv
      rw [heq]; simp_rw [hconst]; rw [hconst2, h_uu _ (hη_s.of_le (by norm_num)) uT]; ring
    have huu2 : deriv (fun v ↦ deriv (fun w ↦ (ηTilde w tT) ^ 2) v) uT =
        h ^ 2 * α ^ 2 * deriv (fun v ↦ deriv (fun w ↦ (η w (β * tT)) ^ 2) v) (α * uT) := by
      have heq : (fun w ↦ (ηTilde w tT) ^ 2) = fun w ↦ h ^ 2 * (η (α * w) (β * tT)) ^ 2 := by
        ext w; dsimp [ηTilde]; ring
      have hconst : ∀ v, deriv (fun w ↦ h ^ 2 * (η (α * w) (β * tT)) ^ 2) v =
          h ^ 2 * deriv (fun w ↦ (η (α * w) (β * tT)) ^ 2) v := fun v ↦ by
        have hd := ((hη_sq_s.differentiable (by norm_num)).differentiableAt
          (x := α * v)).hasDerivAt.comp v ((hasDerivAt_id v).const_mul α)
        have hderiv : deriv (fun w ↦ (η (α * w) (β * tT)) ^ 2) v =
            deriv (fun w ↦ (η w (β * tT)) ^ 2) (α * v) * α := by
          simpa [Function.comp_def] using hd.deriv
        have hd' := hd.const_mul (h ^ 2)
        simp [hderiv] at hd' ⊢
      have hconst2 : deriv (fun v ↦ h ^ 2 * deriv (fun w ↦ (η (α * w) (β * tT)) ^ 2) v) uT =
          h ^ 2 * deriv (fun v ↦ deriv (fun w ↦ (η (α * w) (β * tT)) ^ 2) v) uT := by
        have hf1 : ContDiff ℝ 1 (deriv fun w ↦ (η (α * w) (β * tT)) ^ 2) :=
          cd_deriv (n := 1) (hη_sq_s.comp (contDiff_const.mul contDiff_id) |>.of_le (by norm_num))
        exact (((hf1.differentiable (by norm_num)).differentiableAt
          (x := uT)).hasDerivAt.const_mul (h ^ 2)).deriv
      rw [heq]; simp_rw [hconst]; rw [hconst2, h_uu _ (hη_sq_s.of_le (by norm_num)) uT]; ring
    have hα2 : α ^ 2 = (1 / 3 : ℝ) := by
      dsimp [α]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hsh2 : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh.le
    have hαβ : α * β = (1 / 3 : ℝ) * Real.sqrt h := by
      dsimp [α, β]
      calc (Real.sqrt 3)⁻¹ * (Real.sqrt h * (Real.sqrt 3)⁻¹)
          = ((Real.sqrt 3)⁻¹) ^ 2 * Real.sqrt h := by ring
        _ = (1 / 3 : ℝ) * Real.sqrt h := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h_ut, huu1, huu2, mul_assoc h α β, hαβ, hα2]
    dsimp [cTilde, ηTilde]
    calc (-2 * (Real.sqrt h * c) * (h * ((1 / 3 : ℝ) * Real.sqrt h) *
            deriv (fun v ↦ deriv (η v) (β * tT)) (α * uT)) -
          ((-(Real.sqrt h * c) ^ 2 *
              (h * (1 / 3 : ℝ) * deriv (fun v ↦ deriv (fun w ↦ η w (β * tT)) v) (α * uT)) -
              h * η (α * uT) (β * tT)) +
            h * η (α * uT) (β * tT) *
              (h * (1 / 3 : ℝ) * deriv (fun v ↦ deriv (fun w ↦ η w (β * tT)) v) (α * uT)) +
            (1 / 2 : ℝ) * (h ^ 2 * (1 / 3 : ℝ) *
              deriv (fun v ↦ deriv (fun w ↦ (η w (β * tT)) ^ 2) v) (α * uT))))
        = h * (-(2 / 3 : ℝ) * c * Real.sqrt h ^ 2 *
              deriv (fun v ↦ deriv (η v) (β * tT)) (α * uT) +
            (1 / 3 : ℝ) * c ^ 2 * Real.sqrt h ^ 2 *
              deriv (fun v ↦ deriv (fun w ↦ η w (β * tT)) v) (α * uT) +
            η (α * uT) (β * tT) -
            (1 / 3 : ℝ) * h * η (α * uT) (β * tT) *
              deriv (fun v ↦ deriv (fun w ↦ η w (β * tT)) v) (α * uT) -
            (1 / 6 : ℝ) * h * deriv (fun v ↦ deriv (fun w ↦ (η w (β * tT)) ^ 2) v) (α * uT)) := by
          ring
      _ = h * (2 * c * (-(1 / 3 : ℝ) * h * deriv (fun v ↦ deriv (η v) (β * tT)) (α * uT)) -
            (c ^ 2 * (-(1 / 3 : ℝ) * h * deriv (fun v ↦ deriv (fun w ↦ η w (β * tT)) v) (α * uT)) -
              η (α * uT) (β * tT) -
              η (α * uT) (β * tT) *
                (-(1 / 3 : ℝ) * h * deriv (fun v ↦ deriv (fun w ↦ η w (β * tT)) v) (α * uT)) -
              (1 / 2 : ℝ) * (-(1 / 3 : ℝ) * h *
                deriv (fun v ↦ deriv (fun w ↦ (η w (β * tT)) ^ 2) v) (α * uT)))) := by
          rw [hsh2]; ring
  constructor
  · intro h_eq uT tT
    have h0 := h_eq (α * uT) (β * tT)
    have h1 := h_scale uT tT
    have hR : h * (2 * c * (-(1 / 3 : ℝ) * h * deriv (fun v ↦ deriv (η v) (β * tT)) (α * uT)) -
        (c ^ 2 * (-(1 / 3 : ℝ) * h * deriv (fun v ↦ deriv (fun w ↦ η w (β * tT)) v) (α * uT)) -
          η (α * uT) (β * tT) -
          η (α * uT) (β * tT) *
            (-(1 / 3 : ℝ) * h * deriv (fun v ↦ deriv (fun w ↦ η w (β * tT)) v) (α * uT)) -
          (1 / 2 : ℝ) * (-(1 / 3 : ℝ) * h *
            deriv (fun v ↦ deriv (fun w ↦ (η w (β * tT)) ^ 2) v) (α * uT)))) = 0 := by
      have hsub : 2 * c * (-(1 / 3 : ℝ) * h * deriv (fun v ↦ deriv (η v) (β * tT)) (α * uT)) -
          (c ^ 2 * (-(1 / 3 : ℝ) * h * deriv (fun v ↦ deriv (fun w ↦ η w (β * tT)) v) (α * uT)) -
            η (α * uT) (β * tT) -
            η (α * uT) (β * tT) *
              (-(1 / 3 : ℝ) * h * deriv (fun v ↦ deriv (fun w ↦ η w (β * tT)) v) (α * uT)) -
            (1 / 2 : ℝ) * (-(1 / 3 : ℝ) * h *
              deriv (fun v ↦ deriv (fun w ↦ (η w (β * tT)) ^ 2) v) (α * uT))) = 0 := by
        linarith [h0]
      rw [hsub, mul_zero]
    rw [← h1] at hR
    linarith
  · intro h_eq u t
    have h0 := h_eq (α⁻¹ * u) (β⁻¹ * t)
    have h1 := h_scale (α⁻¹ * u) (β⁻¹ * t)
    have hα_cancel : α * (α⁻¹ * u) = u := by field_simp [hα_ne]
    have hβ_cancel : β * (β⁻¹ * t) = t := by field_simp [hβ_ne]
    rw [hα_cancel, hβ_cancel] at h1
    have hL : h * (2 * c * (-(1 / 3 : ℝ) * h * deriv (fun v ↦ deriv (η v) t) u) -
        (c ^ 2 * (-(1 / 3 : ℝ) * h * deriv (fun v ↦ deriv (fun w ↦ η w t) v) u) - η u t -
          η u t * (-(1 / 3 : ℝ) * h * deriv (fun v ↦ deriv (fun w ↦ η w t) v) u) -
          (1 / 2 : ℝ) * (-(1 / 3 : ℝ) * h *
            deriv (fun v ↦ deriv (fun w ↦ (η w t) ^ 2) v) u))) = 0 := by
      rw [← h1]
      linarith [h0]
    have hsub := (mul_eq_zero.mp hL).resolve_left hh.ne'
    linarith

end Papers.arxiv_2406_06722
