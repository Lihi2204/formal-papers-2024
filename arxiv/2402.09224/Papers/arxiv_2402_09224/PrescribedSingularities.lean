module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Petraszczuk, "Prescribing
   singularities of weak solutions of a nonlinear elliptic system in the plane",
   arXiv:2402.09224, https://arxiv.org/abs/2402.09224, DOI:
   https://doi.org/10.1007/s00209-025-03851-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09224.WeakSolution

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Denumerable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Metrizable.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Off-Set Smoothness, Essential Discontinuity, and Theorem 1.1

This file completes the formalization of Bogdan Petraszczuk's Theorem 1.1 (`arXiv:2402.09224`,
`\label{Main theorem}`): for every `0 < r < e⁻¹` and every compact subset `K ⊆ B(0, r) ⊂ ℝ²`,
there exists a bounded weak `W^{1,2}(B(0, r), ℝ²) ∩ L^∞` solution `u` of Frehse's planar elliptic
system `Δ u = F(u, Du)` that is `C^∞` and solves `Δ u = F(u, Du)` classically on `B(0, r) \ K`
while being essentially discontinuous at every point of `K` (no representative agreeing with `u`
almost everywhere on `B(0, r)` is continuous at any `x ∈ K`).

Away from a closed pole set `K`, the multi-pole potential `logPotential a p` converges locally
uniformly by the Weierstrass M-test, so it is harmonic
(`TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn`), real analytic
(`InnerProductSpace.HarmonicOnNhd.analyticOnNhd`), and termwise Fréchet differentiable
(`hasFDerivAt_tsum_of_isPreconnected`). Near every pole `p_m`, exact radial averages of
`log(‖x - c‖⁻¹)` on planar balls and Markov's inequality on shrinking annuli
`B(p_m, ρ) \ B(p_m, ρ / 2)` force `sin(log(logPotential a p x))` to take values `≥ 1 / 2` and
`≤ -1 / 2` on positive-measure subsets arbitrarily close to `p_m`, establishing essential
discontinuity at every point of `closure (range p) ∩ B(0, r)` (and in particular for Frehse's
1973 map `frehseMap` at `0`).

## Main declarations

* `Papers.«arxiv-2402.09224».tendstoLocallyUniformlyOn_logPotentialPartial`,
  `Papers.«arxiv-2402.09224».harmonicOnNhd_logPotential`,
  `Papers.«arxiv-2402.09224».hasFDerivAt_logPotential_of_notMem`: local uniform convergence,
  harmonicity, and termwise differentiability of `logPotential a p` on `B(0, r) \ K`.
* `Papers.«arxiv-2402.09224».contDiffOn_prescribedSingularitySol`,
  `Papers.«arxiv-2402.09224».fderiv_prescribedSingularitySol_of_notMem`,
  `Papers.«arxiv-2402.09224».laplacian_prescribedSingularitySol`: `C^∞` regularity, classical
  derivative agreement, and classical Frehse PDE satisfaction on `B(0, r) \ K`.
* `Papers.«arxiv-2402.09224».not_continuousAt_ae_eq_prescribedSingularityApprox`,
  `Papers.«arxiv-2402.09224».not_continuousAt_ae_eq_frehseMap`,
  `Papers.«arxiv-2402.09224».not_continuousAt_frehseMap`,
  `Papers.«arxiv-2402.09224».not_continuousAt_ae_eq_prescribedSingularitySol`,
  `Papers.«arxiv-2402.09224».not_continuousAt_prescribedSingularitySol`: essential and pointwise
  discontinuity at poles and their closure points.
* `Papers.«arxiv-2402.09224».exists_weakFrehseSolution_singularOn_and_smoothOn`: **Theorem 1.1**
  (`\label{Main theorem}`).

## Source correspondence

* `\label{Frehse function}` (`main.tex`, lines 80–88):
  `Papers.«arxiv-2402.09224».not_continuousAt_ae_eq_frehseMap`,
  `Papers.«arxiv-2402.09224».not_continuousAt_frehseMap`.
* `\label{Main theorem}` (`main.tex`, lines 90–97) and Section 3 (`main.tex`, lines 128–160):
  `Papers.«arxiv-2402.09224».contDiffOn_prescribedSingularitySol`,
  `Papers.«arxiv-2402.09224».laplacian_prescribedSingularitySol`,
  `Papers.«arxiv-2402.09224».not_continuousAt_ae_eq_prescribedSingularitySol`,
  `Papers.«arxiv-2402.09224».exists_weakFrehseSolution_singularOn_and_smoothOn`.

## Formalization notes

* Line 129 of `main.tex` states smoothness on `B_r \ P` instead of `B_r \ K = B_r \ \overline{P}`;
  Theorem 1.1 (`main.tex`, line 96) states the accurate domain `B_r \ K` formalized here.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2402_09224

/-! ### Off-set harmonicity, smoothness, and classical PDE on `B(0, r) \ K` -/

private lemma exists_ball_dist_lower_bound {r : ℝ} {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsClosed K) {p : ℕ → EuclideanSpace ℝ (Fin 2)} (hpK : ∀ i, p i ∈ K)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r \ K) :
    ∃ δ > 0, Metric.ball x δ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r \ K ∧
      ∀ y ∈ Metric.ball x δ, ∀ i : ℕ, δ < ‖y - p i‖ := by
  have hopen : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r \ K) :=
    Metric.isOpen_ball.sdiff hK
  obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.1 hopen x hx
  refine ⟨ε / 2, half_pos hε,
    (Metric.ball_subset_ball (half_le_self hε.le)).trans hε_sub, fun y hy i ↦ ?_⟩
  have hpi_not : p i ∉ Metric.ball x ε := fun hmem ↦ (hε_sub hmem).2 (hpK i)
  have hge : ε ≤ ‖x - p i‖ := by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hpi_not
    exact not_lt.1 hpi_not
  have hyx : ‖x - y‖ < ε / 2 := by
    rw [norm_sub_rev]
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  have htri : ‖x - p i‖ ≤ ‖x - y‖ + ‖y - p i‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (x - y) (y - p i)
  linarith

/-- On `B(0, r) \ K` for a closed set `K` containing all poles `p i`, the finite logarithmic
potentials `logPotentialPartial a p N` converge locally uniformly to `logPotential a p`. -/
theorem tendstoLocallyUniformlyOn_logPotentialPartial {a : ℕ → ℝ}
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} {r : ℝ} {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hr : 2 * r < 1) (hK : IsClosed K) (ha : ∀ i, 0 < a i) (ha_sum : Summable a)
    (hp : ∀ i, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) (hpK : ∀ i, p i ∈ K) :
    TendstoLocallyUniformlyOn (logPotentialPartial a p) (logPotential a p) Filter.atTop
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r \ K) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨δ, hδ, hδ_sub, hdist⟩ := exists_ball_dist_lower_bound hK hpK hx
  let δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  have hunif := tendstoUniformlyOn_tsum_nat
    (f := fun i (y : EuclideanSpace ℝ (Fin 2)) ↦ a i * Real.log (‖y - p i‖⁻¹))
    (u := fun i ↦ a i * Real.log (δ'⁻¹)) (ha_sum.mul_right (Real.log (δ'⁻¹)))
    (s := Metric.ball x δ) fun i y hy ↦ by
      have hge : δ' < ‖y - p i‖ := (min_le_left _ _).trans_lt (hdist y hy i)
      have hlt : ‖y - p i‖ < 2 * r := by
        have hyB : ‖y‖ < r := by simpa using (hδ_sub hy).1
        have hpiB : ‖p i‖ < r := by simpa using hp i
        calc ‖y - p i‖ ≤ ‖y‖ + ‖p i‖ := norm_sub_le y (p i)
          _ < r + r := add_lt_add hyB hpiB
          _ = 2 * r := by ring
      have hpos_norm : 0 < ‖y - p i‖ := hδ'_pos.trans hge
      have hlog_nonneg : 0 ≤ Real.log (‖y - p i‖⁻¹) :=
        Real.log_nonneg ((one_le_inv₀ hpos_norm).2 (hlt.le.trans hr.le))
      have hlog_le : Real.log (‖y - p i‖⁻¹) ≤ Real.log (δ'⁻¹) :=
        Real.log_le_log (inv_pos.2 hpos_norm) (inv_anti₀ hδ'_pos hge.le)
      rw [Real.norm_of_nonneg (mul_nonneg (ha i).le hlog_nonneg)]
      exact mul_le_mul_of_nonneg_left hlog_le (ha i).le
  have hfun_eq : (fun N y ↦ ∑ i ∈ Finset.range N, a i * Real.log (‖y - p i‖⁻¹)) =
      logPotentialPartial a p := by
    funext N y; exact (logPotentialPartial_def a p N y).symm
  have hlim_eq : (fun y ↦ ∑' i, a i * Real.log (‖y - p i‖⁻¹)) = logPotential a p := by
    funext y; exact (logPotential_def a p y).symm
  rw [hfun_eq, hlim_eq] at hunif
  exact ⟨Metric.ball x δ, mem_nhdsWithin.2 ⟨Metric.ball x δ, Metric.isOpen_ball,
    Metric.mem_ball_self hδ, Set.inter_subset_left⟩,
    Metric.tendstoUniformlyOn_iff.1 hunif ε hε⟩

/-- On `B(0, r) \ K`, the infinite logarithmic potential `logPotential a p` is harmonic. -/
theorem harmonicOnNhd_logPotential {a : ℕ → ℝ} {p : ℕ → EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hr : 2 * r < 1) (hK : IsClosed K) (ha : ∀ i, 0 < a i)
    (ha_sum : Summable a) (hp : ∀ i, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (hpK : ∀ i, p i ∈ K) :
    HarmonicOnNhd (logPotential a p) (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r \ K) := by
  refine harmonicOnNhd_of_tendstoLocallyUniformlyOn (Metric.isOpen_ball.sdiff hK)
    (Filter.Eventually.of_forall fun N ↦ ?_)
    (tendstoLocallyUniformlyOn_logPotentialPartial hr hK ha ha_sum hp hpK)
  intro x hx
  refine harmonicAt_logPotentialPartial a p N fun hmem ↦ ?_
  rcases Finset.mem_image.1 (Finset.mem_coe.1 hmem) with ⟨i, _, rfl⟩
  exact hx.2 (hpK i)

/-- At every point `x ∈ B(0, r) \ K`, the infinite logarithmic potential `logPotential a p` is
strictly positive. -/
theorem logPotential_pos_of_notMem {a : ℕ → ℝ} {p : ℕ → EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    (hr : 2 * r < 1) (hK : IsClosed K) (ha : ∀ i, 0 < a i) (ha_sum : Summable a)
    (hp : ∀ i, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) (hpK : ∀ i, p i ∈ K)
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r \ K) :
    0 < logPotential a p x := by
  obtain ⟨δ, hδ, hδ_sub, hdist⟩ := exists_ball_dist_lower_bound hK hpK hx
  let δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  have hsum : Summable fun i ↦ a i * Real.log (‖x - p i‖⁻¹) := by
    refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_)
      (ha_sum.mul_right (Real.log (δ'⁻¹)))
    · have hge : δ' < ‖x - p i‖ := (min_le_left _ _).trans_lt (hdist x (Metric.mem_ball_self hδ) i)
      have hlt : ‖x - p i‖ < 2 * r := by
        calc ‖x - p i‖ ≤ ‖x‖ + ‖p i‖ := norm_sub_le x (p i)
          _ < r + r := add_lt_add (by simpa using hx.1) (by simpa using hp i)
          _ = 2 * r := by ring
      exact mul_nonneg (ha i).le
        (Real.log_nonneg ((one_le_inv₀ (hδ'_pos.trans hge)).2 (hlt.le.trans hr.le)))
    · have hge : δ' < ‖x - p i‖ := (min_le_left _ _).trans_lt (hdist x (Metric.mem_ball_self hδ) i)
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (inv_pos.2 (hδ'_pos.trans hge)) (inv_anti₀ hδ'_pos hge.le)) (ha i).le
  have h0_lt : ‖x - p 0‖ < 1 := by
    calc ‖x - p 0‖ ≤ ‖x‖ + ‖p 0‖ := norm_sub_le x (p 0)
      _ < r + r := add_lt_add (by simpa using hx.1) (by simpa using hp 0)
      _ = 2 * r := by ring
      _ < 1 := hr
  have h0_pos : 0 < ‖x - p 0‖ :=
    hδ.trans (hdist x (Metric.mem_ball_self hδ) 0)
  have hterm0_pos : 0 < a 0 * Real.log (‖x - p 0‖⁻¹) :=
    mul_pos (ha 0) (Real.log_pos ((one_lt_inv₀ h0_pos).2 h0_lt))
  rw [logPotential_def]
  exact hterm0_pos.trans_le (hsum.le_tsum 0 fun i _ ↦ by
    have hge : δ' < ‖x - p i‖ := (min_le_left _ _).trans_lt (hdist x (Metric.mem_ball_self hδ) i)
    have hlt : ‖x - p i‖ < 2 * r := by
      calc ‖x - p i‖ ≤ ‖x‖ + ‖p i‖ := norm_sub_le x (p i)
        _ < r + r := add_lt_add (by simpa using hx.1) (by simpa using hp i)
        _ = 2 * r := by ring
    exact mul_nonneg (ha i).le
      (Real.log_nonneg ((one_le_inv₀ (hδ'_pos.trans hge)).2 (hlt.le.trans hr.le))))

/-- At every point `x ∈ B(0, r) \ K`, `logPotential a p` is Fréchet differentiable with derivative
equal to the termwise series `logPotentialFDeriv a p x`. -/
theorem hasFDerivAt_logPotential_of_notMem {a : ℕ → ℝ} {p : ℕ → EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    (hr : 2 * r < 1) (hK : IsClosed K) (ha : ∀ i, 0 < a i) (ha_sum : Summable a)
    (hp : ∀ i, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) (hpK : ∀ i, p i ∈ K)
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r \ K) :
    HasFDerivAt (logPotential a p) (logPotentialFDeriv a p x) x := by
  obtain ⟨δ, hδ, hδ_sub, hdist⟩ := exists_ball_dist_lower_bound hK hpK hx
  let δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  have hsum0 : Summable fun i ↦ a i * Real.log (‖x - p i‖⁻¹) := by
    refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_)
      (ha_sum.mul_right (Real.log (δ'⁻¹)))
    · have hge : δ' < ‖x - p i‖ := (min_le_left _ _).trans_lt (hdist x (Metric.mem_ball_self hδ) i)
      have hlt : ‖x - p i‖ < 2 * r := by
        calc ‖x - p i‖ ≤ ‖x‖ + ‖p i‖ := norm_sub_le x (p i)
          _ < r + r := add_lt_add (by simpa using hx.1) (by simpa using hp i)
          _ = 2 * r := by ring
      exact mul_nonneg (ha i).le
        (Real.log_nonneg ((one_le_inv₀ (hδ'_pos.trans hge)).2 (hlt.le.trans hr.le)))
    · have hge : δ' < ‖x - p i‖ := (min_le_left _ _).trans_lt (hdist x (Metric.mem_ball_self hδ) i)
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (inv_pos.2 (hδ'_pos.trans hge)) (inv_anti₀ hδ'_pos hge.le)) (ha i).le
  have hfd := hasFDerivAt_tsum_of_isPreconnected
    (f := fun i (y : EuclideanSpace ℝ (Fin 2)) ↦ a i * Real.log (‖y - p i‖⁻¹))
    (f' := fun i (y : EuclideanSpace ℝ (Fin 2)) ↦ a i • logNormInvFDeriv (p i) y)
    (u := fun i ↦ a i * δ⁻¹) (s := Metric.ball x δ)
    (ha_sum.mul_right δ⁻¹) Metric.isOpen_ball (convex_ball x δ).isPreconnected
    (fun i y hy ↦ by
      have hne : y ≠ p i := sub_ne_zero.1 (norm_pos_iff.1 (hδ.trans (hdist y hy i)))
      exact (hasFDerivAt_log_norm_inv hne).const_mul (a i))
    (fun i y hy ↦ by
      have hne : y ≠ p i := sub_ne_zero.1 (norm_pos_iff.1 (hδ.trans (hdist y hy i)))
      rw [norm_smul, Real.norm_of_nonneg (ha i).le, norm_logNormInvFDeriv hne]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hδ (hdist y hy i).le) (ha i).le)
    (Metric.mem_ball_self hδ) hsum0 (Metric.mem_ball_self hδ)
  have hfun_eq : (fun y ↦ ∑' i, a i * Real.log (‖y - p i‖⁻¹)) = logPotential a p :=
    funext fun y ↦ (logPotential_def a p y).symm
  rw [hfun_eq, ← logPotentialFDeriv_def a p x] at hfd
  exact hfd

/-- `prescribedSingularitySol a p` is smooth (`C^∞`) on `B(0, r) \ K`. -/
theorem contDiffOn_prescribedSingularitySol {a : ℕ → ℝ} {p : ℕ → EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hr : 2 * r < 1) (hK : IsClosed K) (ha : ∀ i, 0 < a i)
    (ha_sum : Summable a) (hp : ∀ i, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (hpK : ∀ i, p i ∈ K) :
    ContDiffOn ℝ ∞ (prescribedSingularitySol a p)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r \ K) := by
  have hharm := harmonicOnNhd_logPotential hr hK ha ha_sum hp hpK
  intro x hx
  have hf_smooth : ContDiffAt ℝ ∞ (logPotential a p) x :=
    (hharm.analyticOnNhd x hx).contDiffAt.of_le le_top
  have hf_ne : logPotential a p x ≠ 0 :=
    (logPotential_pos_of_notMem hr hK ha ha_sum hp hpK hx).ne'
  rw [prescribedSingularitySol_def]
  exact (contDiffAt_sinCosLogMap hf_smooth hf_ne).contDiffWithinAt

/-- At every point `x ∈ B(0, r) \ K`, the classical Fréchet derivative of
`prescribedSingularitySol a p` equals `prescribedSingularityFDeriv a p x`. -/
theorem hasFDerivAt_prescribedSingularitySol_of_notMem {a : ℕ → ℝ}
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} {r : ℝ} {K : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hr : 2 * r < 1) (hK : IsClosed K) (ha : ∀ i, 0 < a i)
    (ha_sum : Summable a) (hp : ∀ i, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (hpK : ∀ i, p i ∈ K) (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r \ K) :
    HasFDerivAt (prescribedSingularitySol a p) (prescribedSingularityFDeriv a p x) x := by
  have hfd := hasFDerivAt_logPotential_of_notMem hr hK ha ha_sum hp hpK hx
  have hf_ne : logPotential a p x ≠ 0 :=
    (logPotential_pos_of_notMem hr hK ha ha_sum hp hpK hx).ne'
  rw [prescribedSingularitySol_def, prescribedSingularityFDeriv_apply,
    sinCosLogFDeriv_congr hfd.fderiv.symm]
  exact hasFDerivAt_sinCosLogMap hfd.differentiableAt hf_ne

/-- Formula `fderiv ℝ (prescribedSingularitySol a p) x = prescribedSingularityFDeriv a p x` for
`x ∈ B(0, r) \ K`. -/
theorem fderiv_prescribedSingularitySol_of_notMem {a : ℕ → ℝ}
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} {r : ℝ} {K : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hr : 2 * r < 1) (hK : IsClosed K) (ha : ∀ i, 0 < a i)
    (ha_sum : Summable a) (hp : ∀ i, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (hpK : ∀ i, p i ∈ K) (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r \ K) :
    fderiv ℝ (prescribedSingularitySol a p) x = prescribedSingularityFDeriv a p x :=
  (hasFDerivAt_prescribedSingularitySol_of_notMem hr hK ha ha_sum hp hpK hx).fderiv

/-- `prescribedSingularitySol a p` solves Frehse's elliptic system `Δ u = F(u, Du)` classically at
every point of `B(0, r) \ K`. -/
theorem laplacian_prescribedSingularitySol {a : ℕ → ℝ} {p : ℕ → EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    (hr : 2 * r < 1) (hK : IsClosed K) (ha : ∀ i, 0 < a i) (ha_sum : Summable a)
    (hp : ∀ i, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) (hpK : ∀ i, p i ∈ K)
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r \ K) :
    Δ (prescribedSingularitySol a p) x =
      frehseNonlinearity (prescribedSingularitySol a p x)
        (fderiv ℝ (prescribedSingularitySol a p) x) := by
  have hharm := harmonicOnNhd_logPotential hr hK ha ha_sum hp hpK x hx
  have hf_ne : logPotential a p x ≠ 0 :=
    (logPotential_pos_of_notMem hr hK ha ha_sum hp hpK hx).ne'
  rw [prescribedSingularitySol_def]
  exact laplacian_sinCosLogMap_of_laplacian_eq_zero hharm.1 hf_ne hharm.2.eq_of_nhds

/-! ### Radial ball averages of `log(‖x - c‖⁻¹)` and sine oscillation bounds -/

private lemma setIntegral_radial_ball_eq (c : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn (fun s : ℝ ↦ s * f s) (Set.Ioo 0 ρ) volume) :
    ∫ x in Metric.ball c ρ, f ‖x - c‖ =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real Set.univ *
        ∫ s in Set.Ioo 0 ρ, s * f s := by
  have hint0 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ f ‖x‖)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ) volume := by
    have h0 := (integrableOn_fun_norm_sub_addHaar (μ := volume) (f := f)
      (c := (0 : EuclideanSpace ℝ (Fin 2))) (r := ρ)).2
      (by simpa [finrank_euclideanSpace_fin] using hf)
    exact h0.congr_fun (fun x _ ↦ by simp) Metric.isOpen_ball.measurableSet
  have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - c) volume volume :=
    measurePreserving_sub_right volume c
  have hpre : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - c) ⁻¹'
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ = Metric.ball c ρ := by
    ext x; simp [Metric.mem_ball, dist_eq_norm]
  rw [← hpre, hmp.setIntegral_preimage_emb (Homeomorph.subRight c).measurableEmbedding
    (fun y : EuclideanSpace ℝ (Fin 2) ↦ f ‖y‖) (Metric.ball 0 ρ),
    setIntegral_ball_zero_eq_integral_Ioo (μ := volume) hint0]
  simp only [finrank_euclideanSpace_fin, Nat.add_one_sub_one, pow_one, smul_eq_mul]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hsphere : ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      f ‖s • (θ : EuclideanSpace ℝ (Fin 2))‖
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real Set.univ * f s := by
    have hconst : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        f ‖s • (θ : EuclideanSpace ℝ (Fin 2))‖ = f s := fun θ ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le]
    simp_rw [hconst]
    rw [integral_const, smul_eq_mul]
  rw [hsphere]
  ring

private lemma volume_real_ball_eq_sphere_mul (c : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : 0 < ρ) :
    volume.real (Metric.ball c ρ) =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real Set.univ * (ρ ^ 2 / 2) := by
  have h1 : IntegrableOn (fun s : ℝ ↦ s * (1 : ℝ)) (Set.Ioo 0 ρ) volume :=
    ((continuous_id.mul continuous_const).continuousOn.integrableOn_Icc).mono_set
      Set.Ioo_subset_Icc_self
  have hball := setIntegral_radial_ball_eq c h1
  have hlhs : ∫ _ in Metric.ball c ρ, (1 : ℝ) = volume.real (Metric.ball c ρ) := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  have hrhs : ∫ s in Set.Ioo (0 : ℝ) ρ, s * 1 = ρ ^ 2 / 2 := by
    have hIoc : ∫ s in Set.Ioo (0 : ℝ) ρ, s * 1 = ∫ s in (0 : ℝ)..ρ, s := by
      rw [intervalIntegral.integral_of_le hρ.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
    rw [hIoc, integral_id]
    ring
  rw [← hlhs, hball, hrhs]

private lemma setIntegral_Ioo_mul_log_inv {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∫ s in Set.Ioo (0 : ℝ) ρ, s * Real.log (s⁻¹) = (ρ ^ 2 / 2) * (Real.log (ρ⁻¹) + 1 / 2) := by
  let F : ℝ → ℝ := fun s ↦ (s ^ 2 / 2) * Real.log (s⁻¹) + s ^ 2 / 4
  have hderiv : ∀ s > 0, HasDerivAt F (s * Real.log (s⁻¹)) s := by
    intro s hs
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s := by
      have h := (hasDerivAt_pow 2 s).div_const 2
      convert h using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (t⁻¹)) (-s⁻¹) s := by
      have h := (Real.hasDerivAt_log hs.ne').neg
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds hs.ne'] with t _
      exact Real.log_inv t
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) (s / 2) s := by
      have h := (hasDerivAt_pow 2 s).div_const 4
      convert h using 1
      ring
    have hmul := (h1.mul h2).add h3
    convert hmul using 1
    field_simp [hs.ne']
    ring
  have hint_full : IntegrableOn (fun s : ℝ ↦ s * Real.log (s⁻¹)) (Set.Ioo 0 ρ) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (by simp)).mono'
      (by fun_prop : Measurable fun y : ℝ ↦ y * Real.log (y⁻¹)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ ?_)
    have hlog_pos : 0 < Real.log (y⁻¹) := Real.log_pos ((one_lt_inv₀ hy.1).2 (hy.2.trans hρ1))
    rw [Real.norm_of_nonneg (mul_nonneg hy.1.le hlog_pos.le)]
    calc y * Real.log (y⁻¹)
        ≤ y * (y⁻¹ - 1) := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (inv_pos.2 hy.1)) hy.1.le
      _ ≤ y * y⁻¹ := mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hy.1.le
      _ = 1 := mul_inv_cancel₀ hy.1.ne'
  let a_seq : ℕ → ℝ := fun n ↦ ρ / (n + 2 : ℝ)
  have ha_pos : ∀ n, 0 < a_seq n := fun n ↦ div_pos hρ0 (by positivity)
  have ha_lt : ∀ n, a_seq n < ρ := fun n ↦ by
    have hgt : (1 : ℝ) < (n + 2 : ℝ) := by linarith
    exact div_lt_self hρ0 hgt
  have ha_lim : Filter.Tendsto a_seq Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hF_lim : Filter.Tendsto (fun n ↦ F (a_seq n)) Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun n ↦ (a_seq n ^ 2 / 2) * Real.log ((a_seq n)⁻¹))
        Filter.atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) (by simpa using ha_lim.div_const 2)
      · have hlog : 0 ≤ Real.log ((a_seq n)⁻¹) :=
          Real.log_nonneg ((one_le_inv₀ (ha_pos n)).2 ((ha_lt n).le.trans hρ1.le))
        exact mul_nonneg (by positivity) hlog
      · have hlog_le : Real.log ((a_seq n)⁻¹) ≤ (a_seq n)⁻¹ :=
          (Real.log_le_sub_one_of_pos (inv_pos.2 (ha_pos n))).trans (sub_le_self _ zero_le_one)
        calc (a_seq n ^ 2 / 2) * Real.log ((a_seq n)⁻¹)
            ≤ (a_seq n ^ 2 / 2) * (a_seq n)⁻¹ := mul_le_mul_of_nonneg_left hlog_le (by positivity)
          _ = a_seq n / 2 := by field_simp [(ha_pos n).ne']
    have h2 : Filter.Tendsto (fun n ↦ a_seq n ^ 2 / 4) Filter.atTop (𝓝 0) := by
      simpa using (ha_lim.pow 2).div_const 4
    simpa [F] using h1.add h2
  have hftc : ∀ n, ∫ s in Set.Ioo (a_seq n) ρ, s * Real.log (s⁻¹) = F ρ - F (a_seq n) := by
    intro n
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (ha_lt n).le]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ ?_) ?_
    · have hs_pos : 0 < s := (ha_pos n).trans_le (Set.uIcc_of_le (ha_lt n).le ▸ hs).1
      exact hderiv s hs_pos
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (ha_lt n).le]
      exact hint_full.mono_set fun s hs ↦ ⟨(ha_pos n).trans hs.1, hs.2⟩
  have hint_lim : Filter.Tendsto
      (fun n ↦ ∫ s in Set.Ioo (a_seq n) ρ, s * Real.log (s⁻¹)) Filter.atTop
      (𝓝 (∫ s in Set.Ioo (0 : ℝ) ρ, s * Real.log (s⁻¹))) := by
    have heq : (fun n ↦ ∫ s in Set.Ioo (a_seq n) ρ, s * Real.log (s⁻¹)) =
        fun n ↦ ∫ s in Set.Ioo (0 : ℝ) ρ,
          (Set.Ioo (a_seq n) ρ).indicator (fun t ↦ t * Real.log (t⁻¹)) s := by
      funext n
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.2 (Set.Ioo_subset_Ioo (ha_pos n).le le_rfl)]
    rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun s ↦ |s * Real.log (s⁻¹)|)
      (fun n ↦ (hint_full.aestronglyMeasurable).indicator measurableSet_Ioo)
      hint_full.norm (fun n ↦ Filter.Eventually.of_forall fun s ↦ ?_) ?_
    · by_cases hs : s ∈ Set.Ioo (a_seq n) ρ
      · simp [Set.indicator_of_mem hs]
      · simp only [Set.indicator_of_notMem hs, norm_zero]
        exact abs_nonneg _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_order.1 ha_lim).2 s hs.1] with n hn
      exact (Set.indicator_of_mem (show s ∈ Set.Ioo (a_seq n) ρ from ⟨hn, hs.2⟩)
        (fun t ↦ t * Real.log (t⁻¹))).symm
  have hval := tendsto_nhds_unique hint_lim
    ((tendsto_const_nhds (x := F ρ)).sub hF_lim |>.congr fun n ↦ (hftc n).symm)
  rw [hval, sub_zero]
  dsimp only [F]
  ring

private lemma setIntegral_log_norm_sub_inv_ball_eq (c : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∫ x in Metric.ball c ρ, Real.log (‖x - c‖⁻¹) =
      (Real.log (ρ⁻¹) + 1 / 2) * volume.real (Metric.ball c ρ) := by
  have h1 : IntegrableOn (fun s : ℝ ↦ s * Real.log (s⁻¹)) (Set.Ioo 0 ρ) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (by simp)).mono'
      (by fun_prop : Measurable fun y : ℝ ↦ y * Real.log (y⁻¹)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ ?_)
    have hlog_pos : 0 < Real.log (y⁻¹) := Real.log_pos ((one_lt_inv₀ hy.1).2 (hy.2.trans hρ1))
    rw [Real.norm_of_nonneg (mul_nonneg hy.1.le hlog_pos.le)]
    calc y * Real.log (y⁻¹)
        ≤ y * (y⁻¹ - 1) := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (inv_pos.2 hy.1)) hy.1.le
      _ ≤ y * y⁻¹ := mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hy.1.le
      _ = 1 := mul_inv_cancel₀ hy.1.ne'
  rw [setIntegral_radial_ball_eq c h1, setIntegral_Ioo_mul_log_inv hρ0 hρ1,
    volume_real_ball_eq_sphere_mul c hρ0]
  ring

private lemma setIntegral_log_norm_sub_inv_ball_le (x₀ c : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.log (‖x - c‖⁻¹))
      (Metric.ball x₀ ρ) volume ∧
    ∫ x in Metric.ball x₀ ρ, Real.log (‖x - c‖⁻¹) ≤
      (Real.log (ρ⁻¹) + 1 / 2) * volume.real (Metric.ball x₀ ρ) := by
  let B₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball x₀ ρ
  let B₂ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball c ρ
  have hB₁_m : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hB₂_m : MeasurableSet B₂ := Metric.isOpen_ball.measurableSet
  have hdisj₁ : Disjoint (B₁ ∩ B₂) (B₁ \ B₂) := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2
  have hdisj₂ : Disjoint (B₁ ∩ B₂) (B₂ \ B₁) := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.1
  have hint_B₂ : IntegrableOn (fun x ↦ Real.log (‖x - c‖⁻¹)) B₂ volume :=
    (integrableOn_log_norm_sub_inv_ball c hρ0 hρ1).1
  have hint_inter : IntegrableOn (fun x ↦ Real.log (‖x - c‖⁻¹)) (B₁ ∩ B₂) volume :=
    hint_B₂.mono_set Set.inter_subset_right
  have hint_diff₁ : IntegrableOn (fun x ↦ Real.log (‖x - c‖⁻¹)) (B₁ \ B₂) volume := by
    let M : ℝ := max |Real.log (ρ⁻¹)| |Real.log ((ρ + ‖x₀ - c‖)⁻¹)|
    have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.log (‖x - c‖⁻¹))
        (volume.restrict (B₁ \ B₂)) :=
      ((continuous_id.sub continuous_const).norm.measurable.inv.log).aestronglyMeasurable
    have hfin : volume (B₁ \ B₂) ≠ ⊤ :=
      ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne
    refine (integrableOn_const (C := M) hfin).mono' hmeas
      ((ae_restrict_mem (hB₁_m.diff hB₂_m)).mono fun x hx ↦ ?_)
    have hge : ρ ≤ ‖x - c‖ := by
      simpa [B₂, Metric.mem_ball, dist_eq_norm, not_lt] using hx.2
    have hle : ‖x - c‖ ≤ ρ + ‖x₀ - c‖ := by
      have hx₁ : ‖x - x₀‖ < ρ := by simpa [B₁, Metric.mem_ball, dist_eq_norm] using hx.1
      have htri : ‖x - c‖ ≤ ‖x - x₀‖ + ‖x₀ - c‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x - x₀) (x₀ - c)
      linarith
    have hpos_x : 0 < ‖x - c‖ := hρ0.trans_le hge
    have hlog_hi : Real.log (‖x - c‖⁻¹) ≤ Real.log (ρ⁻¹) :=
      Real.log_le_log (inv_pos.2 hpos_x) (inv_anti₀ hρ0 hge)
    have hlog_lo : Real.log ((ρ + ‖x₀ - c‖)⁻¹) ≤ Real.log (‖x - c‖⁻¹) :=
      Real.log_le_log (inv_pos.2 (by positivity)) (inv_anti₀ hpos_x hle)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · exact (neg_le_neg (le_max_right _ _)).trans ((neg_abs_le _).trans hlog_lo)
    · exact hlog_hi.trans ((le_abs_self _).trans (le_max_left _ _))
  have hint_B₁ : IntegrableOn (fun x ↦ Real.log (‖x - c‖⁻¹)) B₁ volume := by
    have hunion : B₁ = (B₁ ∩ B₂) ∪ (B₁ \ B₂) := (Set.inter_union_sdiff B₁ B₂).symm
    rw [hunion]
    exact hint_inter.union hint_diff₁
  refine ⟨hint_B₁, ?_⟩
  have hvol_eq : volume B₁ = volume B₂ := by
    dsimp only [B₁, B₂]
    rw [Measure.addHaar_ball_center volume x₀ ρ, Measure.addHaar_ball_center volume c ρ]
  have hvol_diff : volume.real (B₁ \ B₂) = volume.real (B₂ \ B₁) := by
    have h1 : volume (B₁ ∩ B₂) + volume (B₁ \ B₂) = volume B₁ := by
      rw [← measure_union hdisj₁ (hB₁_m.diff hB₂_m), Set.inter_union_sdiff]
    have h2 : volume (B₁ ∩ B₂) + volume (B₂ \ B₁) = volume B₂ := by
      rw [← measure_union hdisj₂ (hB₂_m.diff hB₁_m), Set.inter_comm B₁ B₂, Set.inter_union_sdiff]
    have hfin_int : volume (B₁ ∩ B₂) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne
    have hveq : volume (B₁ \ B₂) = volume (B₂ \ B₁) :=
      (ENNReal.add_right_inj hfin_int).1 (by rw [h1, h2, hvol_eq])
    simp [measureReal_def, hveq]
  have hle_diff₁ : ∫ x in B₁ \ B₂, Real.log (‖x - c‖⁻¹) ≤
      Real.log (ρ⁻¹) * volume.real (B₁ \ B₂) := by
    have hfin : volume (B₁ \ B₂) ≠ ⊤ :=
      ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne
    have hmono := setIntegral_mono_on hint_diff₁ (integrableOn_const (C := Real.log (ρ⁻¹)) hfin)
      (hB₁_m.diff hB₂_m) fun x hx ↦ by
        have hge : ρ ≤ ‖x - c‖ := by
          simpa [B₂, Metric.mem_ball, dist_eq_norm, not_lt] using hx.2
        exact Real.log_le_log (inv_pos.2 (hρ0.trans_le hge)) (inv_anti₀ hρ0 hge)
    refine hmono.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hle_diff₂ : Real.log (ρ⁻¹) * volume.real (B₂ \ B₁) ≤
      ∫ x in B₂ \ B₁, Real.log (‖x - c‖⁻¹) := by
    have hfin : volume (B₂ \ B₁) ≠ ⊤ :=
      ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne
    have hae_ne : ∀ᵐ x ∂volume.restrict (B₂ \ B₁), x ≠ c := by
      rw [ae_restrict_iff' (hB₂_m.diff hB₁_m), ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton c)
      by_contra hne
      exact hx fun _ ↦ hne
    have hmono := integral_mono_ae (integrableOn_const (C := Real.log (ρ⁻¹)) hfin)
      (hint_B₂.mono_set Set.sdiff_subset) (by
        filter_upwards [ae_restrict_mem (hB₂_m.diff hB₁_m), hae_ne] with x hx hne
        have hlt : ‖x - c‖ < ρ := by simpa [B₂, Metric.mem_ball, dist_eq_norm] using hx.1
        exact Real.log_le_log (inv_pos.2 hρ0)
          (inv_anti₀ (norm_pos_iff.2 (sub_ne_zero.2 hne)) hlt.le))
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    exact hmono
  have hsplit₁ : ∫ x in B₁, Real.log (‖x - c‖⁻¹) =
      (∫ x in B₁ ∩ B₂, Real.log (‖x - c‖⁻¹)) + ∫ x in B₁ \ B₂, Real.log (‖x - c‖⁻¹) := by
    rw [← setIntegral_union hdisj₁ (hB₁_m.diff hB₂_m) hint_inter hint_diff₁, Set.inter_union_sdiff]
  have hsplit₂ : ∫ x in B₂, Real.log (‖x - c‖⁻¹) =
      (∫ x in B₁ ∩ B₂, Real.log (‖x - c‖⁻¹)) + ∫ x in B₂ \ B₁, Real.log (‖x - c‖⁻¹) := by
    rw [← setIntegral_union hdisj₂ (hB₂_m.diff hB₁_m) hint_inter
        (hint_B₂.mono_set Set.sdiff_subset),
      Set.inter_comm B₁ B₂, Set.inter_union_sdiff]
  have hvol_real : volume.real B₁ = volume.real B₂ := by simp [measureReal_def, hvol_eq]
  calc ∫ x in B₁, Real.log (‖x - c‖⁻¹)
      = (∫ x in B₁ ∩ B₂, Real.log (‖x - c‖⁻¹)) + ∫ x in B₁ \ B₂, Real.log (‖x - c‖⁻¹) := hsplit₁
    _ ≤ (∫ x in B₁ ∩ B₂, Real.log (‖x - c‖⁻¹)) + Real.log (ρ⁻¹) * volume.real (B₁ \ B₂) := by
        linarith
    _ = (∫ x in B₁ ∩ B₂, Real.log (‖x - c‖⁻¹)) + Real.log (ρ⁻¹) * volume.real (B₂ \ B₁) := by
        rw [hvol_diff]
    _ ≤ (∫ x in B₁ ∩ B₂, Real.log (‖x - c‖⁻¹)) + ∫ x in B₂ \ B₁, Real.log (‖x - c‖⁻¹) := by
        linarith
    _ = ∫ x in B₂, Real.log (‖x - c‖⁻¹) := hsplit₂.symm
    _ = (Real.log (ρ⁻¹) + 1 / 2) * volume.real B₂ := setIntegral_log_norm_sub_inv_ball_eq c hρ0 hρ1
    _ = (Real.log (ρ⁻¹) + 1 / 2) * volume.real B₁ := by rw [hvol_real]

private lemma sin_ge_half_of_mem_Icc {k : ℕ} {θ : ℝ}
    (hlo : (k : ℝ) * (2 * Real.pi) + Real.pi / 4 ≤ θ)
    (hhi : θ ≤ (k : ℝ) * (2 * Real.pi) + 3 * Real.pi / 4) :
    (1 / 2 : ℝ) ≤ Real.sin θ := by
  let t : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hsin_eq : Real.sin θ = Real.sin t := by
    have : θ = t + (k : ℤ) * (2 * Real.pi) := by simp [t]
    rw [this, Real.sin_add_int_mul_two_pi]
  rw [hsin_eq]
  have ht_lo : Real.pi / 4 ≤ t := by dsimp only [t]; linarith
  have ht_hi : t ≤ 3 * Real.pi / 4 := by dsimp only [t]; linarith
  have hhalf_lt : (1 / 2 : ℝ) ≤ Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    have h1 : (1 : ℝ) ≤ √2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  by_cases hmid : t ≤ Real.pi / 2
  · exact hhalf_lt.trans (Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hmid⟩ ht_lo)
  · push Not at hmid
    rw [← Real.sin_pi_sub]
    exact hhalf_lt.trans (Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith))

private lemma sin_le_neg_half_of_mem_Icc {k : ℕ} {θ : ℝ}
    (hlo : (k : ℝ) * (2 * Real.pi) + 5 * Real.pi / 4 ≤ θ)
    (hhi : θ ≤ (k : ℝ) * (2 * Real.pi) + 7 * Real.pi / 4) :
    Real.sin θ ≤ -(1 / 2 : ℝ) := by
  have hshift : θ = (θ - Real.pi) + Real.pi := by ring
  rw [hshift, Real.sin_add_pi]
  have hge := sin_ge_half_of_mem_Icc (k := k) (θ := θ - Real.pi) (by linarith) (by linarith)
  linarith

private lemma log_three_halves_lt_half : Real.log (3 / 2 : ℝ) < 1 / 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]

private lemma not_continuousAt_of_essential_oscillation
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : MeasurableSet B)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hosc : ∀ ε > 0,
      (∃ Ep ⊆ Metric.ball x₀ ε ∩ B, volume Ep ≠ 0 ∧ ∀ x ∈ Ep, (1 / 2 : ℝ) ≤ u x 0) ∧
      (∃ Em ⊆ Metric.ball x₀ ε ∩ B, volume Em ≠ 0 ∧ ∀ x ∈ Em, u x 0 ≤ -(1 / 2 : ℝ)))
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hvu : v =ᵐ[volume.restrict B] u) :
    ¬ ContinuousAt v x₀ := by
  intro hcont
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.1 hcont (1 / 2) (by norm_num)
  obtain ⟨⟨Ep, hEp_sub, hEp_pos, hEp_val⟩, ⟨Em, hEm_sub, hEm_pos, hEm_val⟩⟩ := hosc ε hε
  have hnull : volume {x ∈ B | v x ≠ u x} = 0 := by
    have h := (ae_restrict_iff' hB).1 hvu
    simpa [ae_iff] using h
  have hex : ∀ {E : Set (EuclideanSpace ℝ (Fin 2))}, E ⊆ Metric.ball x₀ ε ∩ B → volume E ≠ 0 →
      ∃ x ∈ E, v x = u x := by
    intro E hE_sub hE_pos
    by_contra hnone
    push Not at hnone
    have hsub : E ⊆ {x ∈ B | v x ≠ u x} := fun x hx ↦ ⟨(hE_sub hx).2, hnone x hx⟩
    exact hE_pos (measure_mono_null hsub hnull)
  obtain ⟨xp, hxp, hvp⟩ := hex hEp_sub hEp_pos
  obtain ⟨xm, hxm, hvm⟩ := hex hEm_sub hEm_pos
  have h1 : |v xp 0 - v x₀ 0| < 1 / 2 := by
    have hd : ‖v xp - v x₀‖ < 1 / 2 := by
      simpa [dist_eq_norm] using hball (hEp_sub hxp).1
    exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v xp - v x₀) 0) hd
  have h2 : |v xm 0 - v x₀ 0| < 1 / 2 := by
    have hd : ‖v xm - v x₀‖ < 1 / 2 := by
      simpa [dist_eq_norm] using hball (hEm_sub hxm).1
    exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v xm - v x₀) 0) hd
  have hup := hEp_val xp hxp
  have hum := hEm_val xm hxm
  rw [← hvp] at hup
  rw [← hvm] at hum
  rw [abs_lt] at h1 h2
  linarith

private lemma volume_annulus_eq_three_fourths (c : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : 0 < ρ) :
    volume.real (Metric.ball c ρ \ Metric.ball c (ρ / 2)) =
      (3 / 4 : ℝ) * volume.real (Metric.ball c ρ) := by
  have hsub : Metric.ball c (ρ / 2) ⊆ Metric.ball c ρ :=
    Metric.ball_subset_ball (half_le_self hρ.le)
  have h1 : volume (Metric.ball c (ρ / 2)) =
      ENNReal.ofReal ((1 / 4 : ℝ)) * volume (Metric.ball c ρ) := by
    rw [Measure.addHaar_ball_of_pos volume c (half_pos hρ),
      Measure.addHaar_ball_of_pos volume c hρ, finrank_euclideanSpace_fin]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    congr 2
    ring
  have hdiff : volume (Metric.ball c ρ \ Metric.ball c (ρ / 2)) =
      volume (Metric.ball c ρ) - volume (Metric.ball c (ρ / 2)) :=
    measure_sdiff hsub Metric.isOpen_ball.nullMeasurableSet measure_ball_lt_top.ne
  rw [measureReal_def, hdiff, ENNReal.toReal_sub_of_le (measure_mono hsub) measure_ball_lt_top.ne,
    h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ← measureReal_def]
  ring

/-! ### Essential discontinuity of finite approximations, Frehse's map, and infinite-pole maps -/

/-- Near any pole `p m` of a finite-pole approximation `prescribedSingularityApprox a p N` with
distinct poles in `B(0, r)` (`2 * r < 1`) and positive weights, no a.e. representative on
`B(0, r)` is continuous at `p m`. -/
theorem not_continuousAt_ae_eq_prescribedSingularityApprox {a : ℕ → ℝ}
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} {N m : ℕ} {r : ℝ}
    (hm : m < N) (hr : 2 * r < 1) (ha : ∀ i < N, 0 < a i)
    (hp : ∀ i < N, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (hinj : Set.InjOn p (Finset.range N))
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hvu : v =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)]
      prescribedSingularityApprox a p N) :
    ¬ ContinuousAt v (p m) := by
  have hr_dist : 0 < r - ‖p m‖ := sub_pos.2 (by simpa using hp m hm)
  let other := (Finset.range N).erase m
  have hsep : ∃ d > 0, ∀ i ∈ other, d ≤ ‖p m - p i‖ := by
    by_cases hne : other.Nonempty
    · obtain ⟨i₀, hi₀, hmin⟩ := other.exists_min_image (fun i ↦ ‖p m - p i‖) hne
      have hi₀_ne : i₀ ≠ m := (Finset.mem_erase.1 hi₀).1
      have hpos : 0 < ‖p m - p i₀‖ := norm_pos_iff.2 (sub_ne_zero.2 fun heq ↦
        hi₀_ne (hinj (Finset.mem_coe.2 (Finset.mem_erase.1 hi₀).2)
          (Finset.mem_coe.2 (Finset.mem_range.2 hm)) heq.symm))
      exact ⟨‖p m - p i₀‖, hpos, fun i hi ↦ hmin i hi⟩
    · exact ⟨1, zero_lt_one, fun i hi ↦ False.elim (hne ⟨i, hi⟩)⟩
  obtain ⟨d, hd_pos, hd_le⟩ := hsep
  let d' : ℝ := min (d / 2) (1 / 2)
  have hd'_pos : 0 < d' := lt_min (half_pos hd_pos) (by norm_num)
  let C_other : ℝ := ∑ i ∈ other, a i * Real.log (d'⁻¹)
  have hC_other_nonneg : 0 ≤ C_other := Finset.sum_nonneg fun i hi ↦
    mul_nonneg (ha i (Finset.mem_range.1 (Finset.mem_erase.1 hi).2)).le
      (Real.log_nonneg ((one_le_inv₀ hd'_pos).2 ((min_le_right _ _).trans (by norm_num))))
  have hosc_phase : ∀ ε > 0, ∀ φ₀ : ℝ,
      ∃ E ⊆ Metric.ball (p m) ε ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
        volume E ≠ 0 ∧ ∀ x ∈ E, ∃ k : ℕ,
          (k : ℝ) * (2 * Real.pi) + φ₀ ≤ Real.log (logPotentialPartial a p N x) ∧
          Real.log (logPotentialPartial a p N x) ≤ (k : ℝ) * (2 * Real.pi) + φ₀ + 1 / 2 := by
    intro ε hε φ₀
    let ρ₀ : ℝ := min (min ε (r - ‖p m‖)) (min (d / 2) (1 / 2))
    have hρ₀_pos : 0 < ρ₀ := lt_min (lt_min hε hr_dist) (lt_min (half_pos hd_pos) (by norm_num))
    let T_req : ℝ := max (Real.log (ρ₀⁻¹))
      (2 * (Real.log 2 + C_other / a m)) + 1
    have hT_pos : 0 < T_req := by
      have : 0 ≤ Real.log (ρ₀⁻¹) := Real.log_nonneg ((one_le_inv₀ hρ₀_pos).2
        ((min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))))
      linarith [le_max_left (Real.log (ρ₀⁻¹)) (2 * (Real.log 2 + C_other / a m))]
    obtain ⟨k, hk⟩ := exists_nat_gt ((Real.log (a m * T_req) - φ₀) / (2 * Real.pi))
    let θ : ℝ := (k : ℝ) * (2 * Real.pi) + φ₀
    have hθ_gt : Real.log (a m * T_req) < θ := by
      have := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).1 hk
      dsimp only [θ]
      linarith
    have hT_lt : T_req < Real.exp θ / a m := by
      rw [lt_div_iff₀ (ha m hm), mul_comm]
      exact (Real.log_lt_iff_lt_exp (mul_pos (ha m hm) hT_pos)).1 hθ_gt
    let ρ : ℝ := Real.exp (-(Real.exp θ / a m))
    have hρ_pos : 0 < ρ := Real.exp_pos _
    have hlog_ρ : Real.log (ρ⁻¹) = Real.exp θ / a m := by
      rw [show ρ⁻¹ = Real.exp (Real.exp θ / a m) by simp [ρ, Real.exp_neg], Real.log_exp]
    have hρ_lt_ρ₀ : ρ < ρ₀ := by
      have h1 : Real.log (ρ₀⁻¹) < Real.log (ρ⁻¹) := by
        rw [hlog_ρ]
        have := le_max_left (Real.log (ρ₀⁻¹)) (2 * (Real.log 2 + C_other / a m))
        linarith
      have h2 : ρ₀⁻¹ < ρ⁻¹ := (Real.log_lt_log_iff (inv_pos.2 hρ₀_pos) (inv_pos.2 hρ_pos)).1 h1
      exact (inv_lt_inv₀ hρ₀_pos hρ_pos).1 h2
    have hρ_lt_ε : ρ < ε := hρ_lt_ρ₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hρ_lt_r : ρ < r - ‖p m‖ := hρ_lt_ρ₀.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hρ_lt_d : ρ < d / 2 := hρ_lt_ρ₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    let A : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball (p m) ρ \ Metric.ball (p m) (ρ / 2)
    refine ⟨A, fun x hx ↦ ?_, ?_, fun x hx ↦ ?_⟩
    · refine ⟨Metric.ball_subset_ball hρ_lt_ε.le hx.1, ?_⟩
      have hx1 : ‖x - p m‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hx.1
      have htri : ‖x‖ ≤ ‖x - p m‖ + ‖p m‖ := by
        simpa [sub_add_cancel] using norm_add_le (x - p m) (p m)
      simpa using (htri.trans_lt (by linarith))
    · intro hvol0
      have hpos_b : 0 < volume.real (Metric.ball (p m) ρ) :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume (p m) hρ_pos).ne'
          measure_ball_lt_top.ne
      have hpos_A : 0 < volume.real A := by
        rw [volume_annulus_eq_three_fourths (p m) hρ_pos]
        positivity
      rw [measureReal_def, hvol0, ENNReal.toReal_zero] at hpos_A
      exact lt_irrefl 0 hpos_A
    · refine ⟨k, ?_⟩
      have hx_lt_ρ : ‖x - p m‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hx.1
      have hx_ge_half : ρ / 2 ≤ ‖x - p m‖ := by
        simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hx.2
      have hx_B : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
        have htri : ‖x‖ ≤ ‖x - p m‖ + ‖p m‖ := by
          simpa [sub_add_cancel] using norm_add_le (x - p m) (p m)
        simpa using (htri.trans_lt (by linarith))
      have hsplit : logPotentialPartial a p N x =
          a m * Real.log (‖x - p m‖⁻¹) + ∑ i ∈ other, a i * Real.log (‖x - p i‖⁻¹) := by
        rw [logPotentialPartial_def, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hm)]
      have hother_nonneg : 0 ≤ ∑ i ∈ other, a i * Real.log (‖x - p i‖⁻¹) := by
        refine Finset.sum_nonneg fun i hi ↦ ?_
        have hiN : i < N := Finset.mem_range.1 (Finset.mem_erase.1 hi).2
        have hge_d : d / 2 < ‖x - p i‖ := by
          have htri : ‖p m - p i‖ ≤ ‖p m - x‖ + ‖x - p i‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (p m - x) (x - p i)
          have hpx : ‖p m - x‖ < d / 2 := by rw [norm_sub_rev]; exact hx_lt_ρ.trans hρ_lt_d
          linarith [hd_le i hi]
        have hlt1 : ‖x - p i‖ < 1 := by
          calc ‖x - p i‖ ≤ ‖x‖ + ‖p i‖ := norm_sub_le x (p i)
            _ < r + r := add_lt_add (by simpa using hx_B) (by simpa using hp i hiN)
            _ = 2 * r := by ring
            _ < 1 := hr
        exact mul_nonneg (ha i hiN).le
          (Real.log_nonneg ((one_le_inv₀ ((half_pos hd_pos).trans hge_d)).2 hlt1.le))
      have hother_le : ∑ i ∈ other, a i * Real.log (‖x - p i‖⁻¹) ≤ C_other := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hiN : i < N := Finset.mem_range.1 (Finset.mem_erase.1 hi).2
        have hge_d : d' < ‖x - p i‖ := by
          have htri : ‖p m - p i‖ ≤ ‖p m - x‖ + ‖x - p i‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (p m - x) (x - p i)
          have hpx : ‖p m - x‖ < d / 2 := by rw [norm_sub_rev]; exact hx_lt_ρ.trans hρ_lt_d
          exact (min_le_left _ _).trans_lt (by linarith [hd_le i hi])
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (inv_pos.2 (hd'_pos.trans hge_d)) (inv_anti₀ hd'_pos hge_d.le))
          (ha i hiN).le
      have hlow : Real.exp θ ≤ logPotentialPartial a p N x := by
        have hlog_ge : Real.log (ρ⁻¹) ≤ Real.log (‖x - p m‖⁻¹) :=
          Real.log_le_log (inv_pos.2 hρ_pos)
            (inv_anti₀ ((half_pos hρ_pos).trans_le hx_ge_half) hx_lt_ρ.le)
        rw [hsplit]
        have h1 : Real.exp θ = a m * Real.log (ρ⁻¹) := by
          rw [hlog_ρ]; field_simp [(ha m hm).ne']
        linarith [mul_le_mul_of_nonneg_left hlog_ge (ha m hm).le]
      have hhigh : logPotentialPartial a p N x ≤ (3 / 2 : ℝ) * Real.exp θ := by
        have hlog_le : Real.log (‖x - p m‖⁻¹) ≤ Real.log (ρ⁻¹) + Real.log 2 := by
          have h1 : Real.log (‖x - p m‖⁻¹) ≤ Real.log ((ρ / 2)⁻¹) :=
            Real.log_le_log (inv_pos.2 ((half_pos hρ_pos).trans_le hx_ge_half))
              (inv_anti₀ (half_pos hρ_pos) hx_ge_half)
          have h2 : Real.log ((ρ / 2)⁻¹) = Real.log (ρ⁻¹) + Real.log 2 := by
            rw [inv_div, div_eq_mul_inv, Real.log_mul (by norm_num) (inv_ne_zero hρ_pos.ne'),
              add_comm]
          linarith
        have hbound_tail : a m * Real.log 2 + C_other ≤ (1 / 2 : ℝ) * (a m * Real.log (ρ⁻¹)) := by
          have h1 : 2 * (Real.log 2 + C_other / a m) ≤ Real.log (ρ⁻¹) := by
            rw [hlog_ρ]
            have := le_max_right (Real.log (ρ₀⁻¹)) (2 * (Real.log 2 + C_other / a m))
            linarith
          have h2 := mul_le_mul_of_nonneg_left h1 (ha m hm).le
          have h3 : a m * (2 * (Real.log 2 + C_other / a m)) =
              2 * (a m * Real.log 2 + C_other) := by
            field_simp [(ha m hm).ne']
          linarith
        have h1 : a m * Real.log (ρ⁻¹) = Real.exp θ := by
          rw [hlog_ρ]; field_simp [(ha m hm).ne']
        rw [hsplit]
        have h2 : a m * Real.log (‖x - p m‖⁻¹) ≤ a m * Real.log (ρ⁻¹) + a m * Real.log 2 := by
          nlinarith [mul_le_mul_of_nonneg_left hlog_le (ha m hm).le]
        linarith
      constructor
      · have h := Real.log_le_log (Real.exp_pos θ) hlow
        rwa [Real.log_exp] at h
      · have h := Real.log_le_log ((Real.exp_pos θ).trans_le hlow) hhigh
        rw [Real.log_mul (by norm_num) (Real.exp_pos θ).ne', Real.log_exp] at h
        linarith [log_three_halves_lt_half]
  refine not_continuousAt_of_essential_oscillation Metric.isOpen_ball.measurableSet
    (fun ε hε ↦ ⟨?_, ?_⟩) hvu
  · obtain ⟨Ep, hsub, hpos, hval⟩ := hosc_phase ε hε (Real.pi / 4)
    refine ⟨Ep, hsub, hpos, fun x hx ↦ ?_⟩
    obtain ⟨k, hlo, hhi⟩ := hval x hx
    rw [prescribedSingularityApprox_apply_zero]
    exact sin_ge_half_of_mem_Icc hlo (by linarith [Real.pi_gt_three])
  · obtain ⟨Em, hsub, hpos, hval⟩ := hosc_phase ε hε (5 * Real.pi / 4)
    refine ⟨Em, hsub, hpos, fun x hx ↦ ?_⟩
    obtain ⟨k, hlo, hhi⟩ := hval x hx
    rw [prescribedSingularityApprox_apply_zero]
    exact sin_le_neg_half_of_mem_Icc hlo (by linarith [Real.pi_gt_three])

/-- Frehse's 1973 map `frehseMap` is essentially discontinuous at the origin: no function agreeing
with `frehseMap` almost everywhere on `B(0, e⁻¹)` is continuous at `0`. -/
theorem not_continuousAt_ae_eq_frehseMap
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hvu : v =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.exp (-1)))]
      frehseMap) :
    ¬ ContinuousAt v 0 := by
  rw [← prescribedSingularityApprox_one_zero] at hvu
  exact not_continuousAt_ae_eq_prescribedSingularityApprox (a := fun _ ↦ 1) (p := fun _ ↦ 0)
    (N := 1) (m := 0) Nat.one_pos two_mul_exp_neg_one_lt_one (fun _ _ ↦ zero_lt_one)
    (fun _ _ ↦ Metric.mem_ball_self (Real.exp_pos (-1))) (by simp [Set.InjOn]) hvu

/-- Pointwise discontinuity of Frehse's 1973 map `frehseMap` at `0`. -/
theorem not_continuousAt_frehseMap : ¬ ContinuousAt frehseMap 0 :=
  not_continuousAt_ae_eq_frehseMap Filter.EventuallyEq.rfl

private lemma essential_oscillation_at_pole_sol {a : ℕ → ℝ} {p : ℕ → EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} (hr : 2 * r < 1) (ha : ∀ i, 0 < a i) (ha_sum : Summable a)
    (hp : ∀ i, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) (hinj : Function.Injective p)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) (φ₀ : ℝ) :
    ∃ E ⊆ Metric.ball (p m) ε ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
      volume E ≠ 0 ∧ ∀ x ∈ E, ∃ k : ℕ,
        (k : ℝ) * (2 * Real.pi) + φ₀ ≤ Real.log (logPotential a p x) ∧
        Real.log (logPotential a p x) ≤ (k : ℝ) * (2 * Real.pi) + φ₀ + 1 / 2 := by
  have htail_lim : Filter.Tendsto (fun M ↦ ∑' k, a (k + M)) Filter.atTop (𝓝 0) := by
    have heq : (fun M ↦ ∑' k, a (k + M)) =
        fun M ↦ (∑' i, a i) - ∑ i ∈ Finset.range M, a i := by
      funext M
      have h := ha_sum.sum_add_tsum_nat_add M
      linarith
    rw [heq]
    simpa using (tendsto_const_nhds (x := ∑' i, a i)).sub ha_sum.hasSum.tendsto_sum_nat
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1
    ((tendsto_order.1 htail_lim).2 ((1 / 8 : ℝ) * a m) (mul_pos (by norm_num) (ha m)))
  let M : ℕ := max M₀ (m + 1)
  have hmM : m < M := lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _)
  have htail_le : (∑' k, a (k + M)) ≤ (1 / 8 : ℝ) * a m :=
    (hM₀ M (le_max_left _ _)).le
  have hr_dist : 0 < r - ‖p m‖ := sub_pos.2 (by simpa using hp m)
  let other := (Finset.range M).erase m
  have hsep : ∃ d > 0, ∀ i ∈ other, d ≤ ‖p m - p i‖ := by
    by_cases hne : other.Nonempty
    · obtain ⟨i₀, hi₀, hmin⟩ := other.exists_min_image (fun i ↦ ‖p m - p i‖) hne
      have hi₀_ne : i₀ ≠ m := (Finset.mem_erase.1 hi₀).1
      have hpos : 0 < ‖p m - p i₀‖ := norm_pos_iff.2 (sub_ne_zero.2 fun heq ↦
        hi₀_ne (hinj heq.symm))
      exact ⟨‖p m - p i₀‖, hpos, fun i hi ↦ hmin i hi⟩
    · exact ⟨1, zero_lt_one, fun i hi ↦ False.elim (hne ⟨i, hi⟩)⟩
  obtain ⟨d, hd_pos, hd_le⟩ := hsep
  let d' : ℝ := min (d / 2) (1 / 2)
  have hd'_pos : 0 < d' := lt_min (half_pos hd_pos) (by norm_num)
  let C_other : ℝ := ∑ i ∈ other, a i * Real.log (d'⁻¹)
  have hC_other_nonneg : 0 ≤ C_other := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (ha i).le
      (Real.log_nonneg ((one_le_inv₀ hd'_pos).2 ((min_le_right _ _).trans (by norm_num))))
  let ρ₀ : ℝ := min (min ε (r - ‖p m‖)) (min (d / 2) (1 / 2))
  have hρ₀_pos : 0 < ρ₀ := lt_min (lt_min hε hr_dist) (lt_min (half_pos hd_pos) (by norm_num))
  let T_req : ℝ := max (Real.log (ρ₀⁻¹))
    (6 * (Real.log 2 + C_other / a m + 1 / 6)) + 1
  have hT_pos : 0 < T_req := by
    have : 0 ≤ Real.log (ρ₀⁻¹) := Real.log_nonneg ((one_le_inv₀ hρ₀_pos).2
      ((min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))))
    linarith [le_max_left (Real.log (ρ₀⁻¹)) (6 * (Real.log 2 + C_other / a m + 1 / 6))]
  obtain ⟨k, hk⟩ := exists_nat_gt ((Real.log (a m * T_req) - φ₀) / (2 * Real.pi))
  let θ : ℝ := (k : ℝ) * (2 * Real.pi) + φ₀
  have hθ_gt : Real.log (a m * T_req) < θ := by
    have := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).1 hk
    dsimp only [θ]
    linarith
  have hT_lt : T_req < Real.exp θ / a m := by
    rw [lt_div_iff₀ (ha m), mul_comm]
    exact (Real.log_lt_iff_lt_exp (mul_pos (ha m) hT_pos)).1 hθ_gt
  let ρ : ℝ := Real.exp (-(Real.exp θ / a m))
  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hlog_ρ : Real.log (ρ⁻¹) = Real.exp θ / a m := by
    rw [show ρ⁻¹ = Real.exp (Real.exp θ / a m) by simp [ρ, Real.exp_neg], Real.log_exp]
  have hρ_lt_ρ₀ : ρ < ρ₀ := by
    have h1 : Real.log (ρ₀⁻¹) < Real.log (ρ⁻¹) := by
      rw [hlog_ρ]
      have := le_max_left (Real.log (ρ₀⁻¹)) (6 * (Real.log 2 + C_other / a m + 1 / 6))
      linarith
    exact (inv_lt_inv₀ hρ₀_pos hρ_pos).1
      ((Real.log_lt_log_iff (inv_pos.2 hρ₀_pos) (inv_pos.2 hρ_pos)).1 h1)
  have hρ_lt_ε : ρ < ε := hρ_lt_ρ₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hρ_lt_r : ρ < r - ‖p m‖ := hρ_lt_ρ₀.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hρ_lt_d : ρ < d / 2 := hρ_lt_ρ₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_lt_1 : ρ < 1 := by
    have hρ₀_le : ρ₀ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let Bρ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball (p m) ρ
  let A : Set (EuclideanSpace ℝ (Fin 2)) := Bρ \ Metric.ball (p m) (ρ / 2)
  have hBρ_sub_r : Bρ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    intro x hx
    have hx1 : ‖x - p m‖ < ρ := by simpa [Bρ, Metric.mem_ball, dist_eq_norm] using hx
    have htri : ‖x‖ ≤ ‖x - p m‖ + ‖p m‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - p m) (p m)
    simpa using htri.trans_lt (by linarith)
  let hterm : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun j x ↦ a (j + M) * Real.log (‖x - p (j + M)‖⁻¹)
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ∑' j, hterm j x
  have hterm_nonneg : ∀ j, ∀ x ∈ Bρ, 0 ≤ hterm j x := by
    intro j x hx
    have hxB := hBρ_sub_r hx
    by_cases hne : x = p (j + M)
    · simp [hterm, hne]
    · have hpos : 0 < ‖x - p (j + M)‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      have hlt : ‖x - p (j + M)‖ < 1 := by
        calc ‖x - p (j + M)‖ ≤ ‖x‖ + ‖p (j + M)‖ := norm_sub_le x (p (j + M))
          _ < r + r := add_lt_add (by simpa using hxB) (by simpa using hp (j + M))
          _ = 2 * r := by ring
          _ < 1 := hr
      exact mul_nonneg (ha (j + M)).le (Real.log_nonneg ((one_le_inv₀ hpos).2 hlt.le))
  let L : ℝ := a m * (Real.log (ρ⁻¹) + 1 / 2)
  have hL_pos : 0 < L := by
    have hlog_pos : 0 < Real.log (ρ⁻¹) := Real.log_pos ((one_lt_inv₀ hρ_pos).2 hρ_lt_1)
    exact mul_pos (ha m) (by linarith)
  have hterm_meas : ∀ j, Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal (hterm j x) := fun j ↦
    (measurable_const.mul
      ((continuous_id.sub continuous_const).norm.measurable.inv.log)).ennreal_ofReal
  have hlint_tail : ∫⁻ x in Bρ, ∑' j, ENNReal.ofReal (hterm j x) ≤
      ENNReal.ofReal ((1 / 8 : ℝ) * L * volume.real Bρ) := by
    rw [lintegral_tsum fun j ↦ (hterm_meas j).aemeasurable]
    have hbound : ∀ j, ∫⁻ x in Bρ, ENNReal.ofReal (hterm j x) ≤
        ENNReal.ofReal (a (j + M) * ((Real.log (ρ⁻¹) + 1 / 2) * volume.real Bρ)) := by
      intro j
      obtain ⟨hint_j, hle_j⟩ :=
        setIntegral_log_norm_sub_inv_ball_le (p m) (p (j + M)) hρ_pos hρ_lt_1
      have hint_mul : IntegrableOn (hterm j) Bρ volume := hint_j.const_mul (a (j + M))
      rw [← ofReal_integral_eq_lintegral_ofReal hint_mul
        ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun x hx ↦ hterm_nonneg j x hx)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hle_j (ha (j + M)).le
    have hsum_tail : Summable fun j ↦ a (j + M) := (summable_nat_add_iff M).2 ha_sum
    have hfac : 0 ≤ (Real.log (ρ⁻¹) + 1 / 2) * volume.real Bρ :=
      mul_nonneg (by have := Real.log_pos ((one_lt_inv₀ hρ_pos).2 hρ_lt_1); linarith)
        ENNReal.toReal_nonneg
    have htsum_le : (∑' j, ∫⁻ x in Bρ, ENNReal.ofReal (hterm j x)) ≤
        ∑' j, ENNReal.ofReal (a (j + M) * ((Real.log (ρ⁻¹) + 1 / 2) * volume.real Bρ)) :=
      tsum_le_tsum hbound
    refine htsum_le.trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun j ↦ mul_nonneg (ha (j + M)).le hfac)
      (hsum_tail.mul_right ((Real.log (ρ⁻¹) + 1 / 2) * volume.real Bρ)), tsum_mul_right]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := mul_le_mul_of_nonneg_right htail_le hfac
    dsimp only [L]
    linarith
  have hae_fin : ∀ᵐ x ∂volume.restrict Bρ, (∑' j, ENNReal.ofReal (hterm j x)) < ⊤ :=
    ae_lt_top (Measurable.tsum hterm_meas)
      (hlint_tail.trans_lt ENNReal.ofReal_lt_top).ne
  have hae_sum_g : ∀ᵐ x ∂volume.restrict Bρ,
      Summable (fun j ↦ hterm j x) ∧ ENNReal.ofReal (g x) = ∑' j, ENNReal.ofReal (hterm j x) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hae_fin] with x hx hfin
    have hsum_x : Summable fun j ↦ hterm j x := by
      refine summable_of_sum_le (fun j ↦ hterm_nonneg j x hx)
        (c := (∑' j, ENNReal.ofReal (hterm j x)).toReal) fun s ↦ ?_
      have hs_le : ∑ j ∈ s, ENNReal.ofReal (hterm j x) ≤ ∑' j, ENNReal.ofReal (hterm j x) :=
        sum_le_tsum s
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hterm_nonneg j x hx] at hs_le
      exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).1 hs_le
    exact ⟨hsum_x, ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hterm_nonneg j x hx) hsum_x⟩
  have hg_meas : AEStronglyMeasurable g (volume.restrict Bρ) := by
    have hmeas : Measurable (fun x ↦ (∑' j, ENNReal.ofReal (hterm j x)).toReal) :=
      (Measurable.tsum hterm_meas).ennreal_toReal
    refine hmeas.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hae_sum_g]
      with x hx ⟨_, heq⟩
    have hg_nn : 0 ≤ g x := tsum_nonneg fun j ↦ hterm_nonneg j x hx
    rw [← heq, ENNReal.toReal_ofReal hg_nn]
  have hg_int_B : IntegrableOn g Bρ volume := by
    refine ⟨hg_meas, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ x in Bρ, ‖g x‖ₑ = ∫⁻ x in Bρ, ∑' j, ENNReal.ofReal (hterm j x) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hae_sum_g]
        with x hx ⟨_, heq⟩
      have hg_nn : 0 ≤ g x := tsum_nonneg fun j ↦ hterm_nonneg j x hx
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hg_nn, heq]
    rw [heq]
    exact hlint_tail.trans_lt ENNReal.ofReal_lt_top
  have hg_int_le_B : ∫ x in Bρ, g x ≤ (1 / 8 : ℝ) * L * volume.real Bρ := by
    have hof : ENNReal.ofReal (∫ x in Bρ, g x) ≤
        ENNReal.ofReal ((1 / 8 : ℝ) * L * volume.real Bρ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_int_B
        ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun x hx ↦
          tsum_nonneg fun j ↦ hterm_nonneg j x hx)]
      refine (lintegral_congr_ae ?_).le.trans hlint_tail
      filter_upwards [hae_sum_g] with x ⟨_, heq⟩
      exact heq
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hof
  have hA_meas : MeasurableSet A :=
    Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hg_int_A : IntegrableOn g A volume := hg_int_B.mono_set Set.sdiff_subset
  have hg_int_le_A : ∫ x in A, g x ≤ (1 / 6 : ℝ) * L * volume.real A := by
    have h1 : ∫ x in A, g x ≤ ∫ x in Bρ, g x :=
      setIntegral_mono_set hg_int_B
        ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun x hx ↦
          tsum_nonneg fun j ↦ hterm_nonneg j x hx)
        (Filter.Eventually.of_forall Set.sdiff_subset)
    have hvolA : volume.real A = (3 / 4 : ℝ) * volume.real Bρ :=
      volume_annulus_eq_three_fourths (p m) hρ_pos
    have hprod : (1 / 6 : ℝ) * L * volume.real A = (1 / 8 : ℝ) * L * volume.real Bρ := by
      rw [hvolA]; ring
    linarith [h1.trans hg_int_le_B]
  let E : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x ∈ A | Summable (fun j ↦ hterm j x) ∧ g x ≤ (1 / 3 : ℝ) * L}
  have hE_pos : volume E ≠ 0 := by
    intro hvol0
    have hae_sum_A : ∀ᵐ x ∂volume.restrict A, Summable (fun j ↦ hterm j x) :=
      (ae_restrict_of_ae_restrict_of_subset (s := A) Set.sdiff_subset hae_sum_g).mono
        fun _ hx ↦ hx.1
    have hae_ge : ∀ᵐ x ∂volume.restrict A, (1 / 3 : ℝ) * L ≤ g x := by
      have hnotE : ∀ᵐ x ∂volume.restrict A, x ∉ E := by
        rw [ae_restrict_iff' hA_meas, ae_iff]
        exact measure_mono_null (fun x hx ↦ by by_contra h; exact hx fun _ ↦ h) hvol0
      filter_upwards [ae_restrict_mem hA_meas, hae_sum_A, hnotE] with x hxA hsum hnE
      by_contra hlt
      push Not at hlt
      exact hnE ⟨hxA, hsum, hlt.le⟩
    have hfinA : volume A ≠ ⊤ :=
      ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne
    have hmono := integral_mono_ae (integrableOn_const (C := (1 / 3 : ℝ) * L) hfinA)
      hg_int_A hae_ge
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    have hpos_B : 0 < volume.real Bρ :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume (p m) hρ_pos).ne' measure_ball_lt_top.ne
    have hpos_A : 0 < volume.real A := by
      rw [volume_annulus_eq_three_fourths (p m) hρ_pos]; positivity
    nlinarith
  refine ⟨E, fun x hx ↦ ⟨Metric.ball_subset_ball hρ_lt_ε.le hx.1.1, hBρ_sub_r hx.1.1⟩, hE_pos,
    fun x hx ↦ ⟨k, ?_, ?_⟩⟩
  · have hx_lt_ρ : ‖x - p m‖ < ρ := by simpa [Bρ, Metric.mem_ball, dist_eq_norm] using hx.1.1
    have hx_ge_half : ρ / 2 ≤ ‖x - p m‖ := by
      simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hx.1.2
    have hsum_all : Summable fun i ↦ a i * Real.log (‖x - p i‖⁻¹) :=
      (summable_nat_add_iff M).1 hx.2.1
    have hsplit : logPotential a p x =
        a m * Real.log (‖x - p m‖⁻¹) + (∑ i ∈ other, a i * Real.log (‖x - p i‖⁻¹)) + g x := by
      rw [logPotential_def, ← hsum_all.sum_add_tsum_nat_add M,
        ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hmM)]
    have hother_nonneg : 0 ≤ ∑ i ∈ other, a i * Real.log (‖x - p i‖⁻¹) := by
      refine Finset.sum_nonneg fun i hi ↦ ?_
      have hge_d : d / 2 < ‖x - p i‖ := by
        have htri : ‖p m - p i‖ ≤ ‖p m - x‖ + ‖x - p i‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (p m - x) (x - p i)
        have hpx : ‖p m - x‖ < d / 2 := by rw [norm_sub_rev]; exact hx_lt_ρ.trans hρ_lt_d
        linarith [hd_le i hi]
      have hlt1 : ‖x - p i‖ < 1 := by
        calc ‖x - p i‖ ≤ ‖x‖ + ‖p i‖ := norm_sub_le x (p i)
          _ < r + r := add_lt_add (by simpa using hBρ_sub_r hx.1.1) (by simpa using hp i)
          _ = 2 * r := by ring
          _ < 1 := hr
      exact mul_nonneg (ha i).le
        (Real.log_nonneg ((one_le_inv₀ ((half_pos hd_pos).trans hge_d)).2 hlt1.le))
    have hg_nn : 0 ≤ g x := tsum_nonneg fun j ↦ hterm_nonneg j x hx.1.1
    have hlow : Real.exp θ ≤ logPotential a p x := by
      have hlog_ge : Real.log (ρ⁻¹) ≤ Real.log (‖x - p m‖⁻¹) :=
        Real.log_le_log (inv_pos.2 hρ_pos)
          (inv_anti₀ ((half_pos hρ_pos).trans_le hx_ge_half) hx_lt_ρ.le)
      have h1 : Real.exp θ = a m * Real.log (ρ⁻¹) := by
        rw [hlog_ρ]; field_simp [(ha m).ne']
      rw [hsplit]
      linarith [mul_le_mul_of_nonneg_left hlog_ge (ha m).le]
    have h := Real.log_le_log (Real.exp_pos θ) hlow
    rwa [Real.log_exp] at h
  · have hx_lt_ρ : ‖x - p m‖ < ρ := by simpa [Bρ, Metric.mem_ball, dist_eq_norm] using hx.1.1
    have hx_ge_half : ρ / 2 ≤ ‖x - p m‖ := by
      simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hx.1.2
    have hsum_all : Summable fun i ↦ a i * Real.log (‖x - p i‖⁻¹) :=
      (summable_nat_add_iff M).1 hx.2.1
    have hsplit : logPotential a p x =
        a m * Real.log (‖x - p m‖⁻¹) + (∑ i ∈ other, a i * Real.log (‖x - p i‖⁻¹)) + g x := by
      rw [logPotential_def, ← hsum_all.sum_add_tsum_nat_add M,
        ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hmM)]
    have hother_le : ∑ i ∈ other, a i * Real.log (‖x - p i‖⁻¹) ≤ C_other := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hge_d : d' < ‖x - p i‖ := by
        have htri : ‖p m - p i‖ ≤ ‖p m - x‖ + ‖x - p i‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (p m - x) (x - p i)
        have hpx : ‖p m - x‖ < d / 2 := by rw [norm_sub_rev]; exact hx_lt_ρ.trans hρ_lt_d
        exact (min_le_left _ _).trans_lt (by linarith [hd_le i hi])
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (inv_pos.2 (hd'_pos.trans hge_d)) (inv_anti₀ hd'_pos hge_d.le)) (ha i).le
    have hlog_le : Real.log (‖x - p m‖⁻¹) ≤ Real.log (ρ⁻¹) + Real.log 2 := by
      have h1 : Real.log (‖x - p m‖⁻¹) ≤ Real.log ((ρ / 2)⁻¹) :=
        Real.log_le_log (inv_pos.2 ((half_pos hρ_pos).trans_le hx_ge_half))
          (inv_anti₀ (half_pos hρ_pos) hx_ge_half)
      have h2 : Real.log ((ρ / 2)⁻¹) = Real.log (ρ⁻¹) + Real.log 2 := by
        rw [inv_div, div_eq_mul_inv, Real.log_mul (by norm_num) (inv_ne_zero hρ_pos.ne'), add_comm]
      linarith
    have hlow_pos : 0 < logPotential a p x := by
      have hother_nn : 0 ≤ ∑ i ∈ other, a i * Real.log (‖x - p i‖⁻¹) := by
        refine Finset.sum_nonneg fun i hi ↦ ?_
        have hge_d : d / 2 < ‖x - p i‖ := by
          have htri : ‖p m - p i‖ ≤ ‖p m - x‖ + ‖x - p i‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (p m - x) (x - p i)
          have hpx : ‖p m - x‖ < d / 2 := by rw [norm_sub_rev]; exact hx_lt_ρ.trans hρ_lt_d
          linarith [hd_le i hi]
        have hlt1 : ‖x - p i‖ < 1 := by
          calc ‖x - p i‖ ≤ ‖x‖ + ‖p i‖ := norm_sub_le x (p i)
            _ < r + r := add_lt_add (by simpa using hBρ_sub_r hx.1.1) (by simpa using hp i)
            _ = 2 * r := by ring
            _ < 1 := hr
        exact mul_nonneg (ha i).le
          (Real.log_nonneg ((one_le_inv₀ ((half_pos hd_pos).trans hge_d)).2 hlt1.le))
      have hg_nn : 0 ≤ g x := tsum_nonneg fun j ↦ hterm_nonneg j x hx.1.1
      have hlog_ge : Real.log (ρ⁻¹) ≤ Real.log (‖x - p m‖⁻¹) :=
        Real.log_le_log (inv_pos.2 hρ_pos)
          (inv_anti₀ ((half_pos hρ_pos).trans_le hx_ge_half) hx_lt_ρ.le)
      have h1 : Real.exp θ = a m * Real.log (ρ⁻¹) := by
        rw [hlog_ρ]; field_simp [(ha m).ne']
      rw [hsplit]
      linarith [Real.exp_pos θ, mul_le_mul_of_nonneg_left hlog_ge (ha m).le]
    have hbound_tail : a m * Real.log 2 + C_other + (1 / 6 : ℝ) * a m ≤
        (1 / 6 : ℝ) * (a m * Real.log (ρ⁻¹)) := by
      have h1 : 6 * (Real.log 2 + C_other / a m + 1 / 6) ≤ Real.log (ρ⁻¹) := by
        rw [hlog_ρ]
        have := le_max_right (Real.log (ρ₀⁻¹)) (6 * (Real.log 2 + C_other / a m + 1 / 6))
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (ha m).le
      have h3 : a m * (6 * (Real.log 2 + C_other / a m + 1 / 6)) =
          6 * (a m * Real.log 2 + C_other + (1 / 6 : ℝ) * a m) := by
        field_simp [(ha m).ne']
      linarith
    have hhigh : logPotential a p x ≤ (3 / 2 : ℝ) * Real.exp θ := by
      have h1 : a m * Real.log (ρ⁻¹) = Real.exp θ := by
        rw [hlog_ρ]; field_simp [(ha m).ne']
      have h2 : a m * Real.log (‖x - p m‖⁻¹) ≤ a m * Real.log (ρ⁻¹) + a m * Real.log 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hlog_le (ha m).le]
      have h3 : g x ≤ (1 / 3 : ℝ) * (a m * Real.log (ρ⁻¹)) + (1 / 6 : ℝ) * a m := by
        have := hx.2.2
        dsimp only [L] at this
        linarith
      rw [hsplit]
      linarith
    have h := Real.log_le_log hlow_pos hhigh
    rw [Real.log_mul (by norm_num) (Real.exp_pos θ).ne', Real.log_exp] at h
    linarith [log_three_halves_lt_half]

/-- For any positive summable weight sequence `a` and injective pole sequence `p` in `B(0, r)`
(`2 * r < 1`), `prescribedSingularitySol a p` is essentially discontinuous at every point of
`closure (range p)`: no function agreeing with it almost everywhere on `B(0, r)` is continuous
there. -/
theorem not_continuousAt_ae_eq_prescribedSingularitySol {a : ℕ → ℝ}
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 2 * r < 1) (ha : ∀ i, 0 < a i)
    (ha_sum : Summable a) (hp : ∀ i, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (hinj : Function.Injective p) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ closure (Set.range p))
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hvu : v =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)]
      prescribedSingularitySol a p) :
    ¬ ContinuousAt v x₀ := by
  refine not_continuousAt_of_essential_oscillation Metric.isOpen_ball.measurableSet
    (fun ε hε ↦ ?_) hvu
  obtain ⟨y, hy_range, hy_ball⟩ := Metric.mem_closure_iff.1 hx₀ (ε / 2) (half_pos hε)
  rcases hy_range with ⟨m, rfl⟩
  have hsub_ball : Metric.ball (p m) (ε / 2) ⊆ Metric.ball x₀ ε := by
    intro x hx
    rw [Metric.mem_ball] at hx ⊢
    exact (dist_triangle x (p m) x₀).trans_lt (by rw [dist_comm (p m) x₀]; linarith)
  constructor
  · obtain ⟨Ep, hsub, hpos, hval⟩ := essential_oscillation_at_pole_sol hr ha ha_sum hp hinj m
      (half_pos hε) (Real.pi / 4)
    refine ⟨Ep, fun x hx ↦ ⟨hsub_ball (hsub hx).1, (hsub hx).2⟩, hpos, fun x hx ↦ ?_⟩
    obtain ⟨k, hlo, hhi⟩ := hval x hx
    rw [prescribedSingularitySol_apply_zero]
    exact sin_ge_half_of_mem_Icc hlo (by linarith [Real.pi_gt_three])
  · obtain ⟨Em, hsub, hpos, hval⟩ := essential_oscillation_at_pole_sol hr ha ha_sum hp hinj m
      (half_pos hε) (5 * Real.pi / 4)
    refine ⟨Em, fun x hx ↦ ⟨hsub_ball (hsub hx).1, (hsub hx).2⟩, hpos, fun x hx ↦ ?_⟩
    obtain ⟨k, hlo, hhi⟩ := hval x hx
    rw [prescribedSingularitySol_apply_zero]
    exact sin_le_neg_half_of_mem_Icc hlo (by linarith [Real.pi_gt_three])

/-- Pointwise discontinuity of `prescribedSingularitySol a p` at every point of
`closure (range p)`. -/
theorem not_continuousAt_prescribedSingularitySol {a : ℕ → ℝ} {p : ℕ → EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} (hr : 2 * r < 1) (ha : ∀ i, 0 < a i) (ha_sum : Summable a)
    (hp : ∀ i, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) (hinj : Function.Injective p)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ closure (Set.range p)) :
    ¬ ContinuousAt (prescribedSingularitySol a p) x₀ :=
  not_continuousAt_ae_eq_prescribedSingularitySol hr ha ha_sum hp hinj hx₀ Filter.EventuallyEq.rfl

/-! ### Existence of bounded weak solutions with prescribed compact singular set -/

private lemma exists_injective_dense_seq_of_isCompact_infinite
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hinf : K.Infinite) :
    ∃ p : ℕ → EuclideanSpace ℝ (Fin 2),
      Function.Injective p ∧ (∀ i, p i ∈ K) ∧ closure (Set.range p) = K := by
  obtain ⟨t, ht_sub, ht_count, hK_cl⟩ := hK.exists_countable_dense_subset
  have ht_inf : t.Infinite := by
    intro hfin
    have hcl_eq : closure t = t := hfin.isClosed.closure_eq
    have hK_sub_t : K ⊆ t := hcl_eq ▸ hK_cl
    exact hinf (hfin.subset hK_sub_t)
  have : Countable t := ht_count.to_subtype
  have : Infinite t := ht_inf.to_subtype
  obtain ⟨d⟩ := nonempty_denumerable t
  let e : ℕ ≃ t := (Denumerable.eqv t).symm
  let p : ℕ → EuclideanSpace ℝ (Fin 2) := fun i ↦ (e i : EuclideanSpace ℝ (Fin 2))
  refine ⟨p, ?_, fun i ↦ ht_sub (e i).2, ?_⟩
  · intro i j hij
    exact e.injective (Subtype.ext hij)
  · have hrange : Set.range p = t := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩; exact (e i).2
      · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp [p]⟩
    rw [hrange]
    exact Set.Subset.antisymm (closure_minimal ht_sub hK.isClosed) hK_cl

/-- For every radius `0 < r < e⁻¹` and every compact subset `K ⊆ B(0, r) ⊂ ℝ²`, there exists a
bounded weak solution `u ∈ W^{1,2}(B(0, r), ℝ²) ∩ L^∞` (with weak Fréchet derivative `Du`) of
Frehse's nonlinear elliptic system `Δ u = F(u, Du)` that is `C^∞` and solves `Δ u = F(u, Du)`
classically on `B(0, r) \ K` (with `fderiv ℝ u = Du` there), while being essentially discontinuous
at every point of `K` (no representative agreeing with `u` almost everywhere on `B(0, r)` is
continuous at any `x ∈ K`). -/
theorem exists_weakFrehseSolution_singularOn_and_smoothOn {r : ℝ} (hr0 : 0 < r)
    (hr : r < Real.exp (-1)) {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hK_sub : K ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
    ∃ (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Du : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      IsWeakFrehseSolution Ω u Du ∧
      MemLp u ∞ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ContDiffOn ℝ ∞ u ((Ω : Set (EuclideanSpace ℝ (Fin 2))) \ K) ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) \ K,
        fderiv ℝ u x = Du x ∧ Δ u x = frehseNonlinearity (u x) (fderiv ℝ u x)) ∧
      (∀ x ∈ K, ∀ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        v =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] u → ¬ ContinuousAt v x) := by
  intro Ω
  have h2r : 2 * r < 1 := two_mul_lt_one_of_lt_exp_neg_one hr
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨0, 0, isWeakFrehseSolution_zero Ω, MemLp.zero, contDiffOn_const, fun x _ ↦ ?_,
      fun _ hx ↦ False.elim hx⟩
    have hΔ0 : Δ (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = 0 :=
      congrFun (laplacian_const (c := (0 : EuclideanSpace ℝ (Fin 2)))) x
    simp [hΔ0]
  · by_cases hKfin : K.Finite
    · classical
      let S : Finset (EuclideanSpace ℝ (Fin 2)) := hKfin.toFinset
      have hS_coe : (S : Set (EuclideanSpace ℝ (Fin 2))) = K := hKfin.coe_toFinset
      have hN : 0 < S.card := Finset.card_pos.2 (by rwa [← Finset.coe_nonempty, hS_coe])
      obtain ⟨x₀, hx₀⟩ := hKne
      let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      let p : ℕ → EuclideanSpace ℝ (Fin 2) := fun i ↦
        if hi : i < S.card then (e ⟨i, hi⟩ : EuclideanSpace ℝ (Fin 2)) else x₀
      have hp_mem : ∀ i < S.card, p i ∈ K := fun i hi ↦ by
        simp only [p, hi, ↓reduceDIte]
        exact hS_coe ▸ (e ⟨i, hi⟩).2
      have hp_ball : ∀ i < S.card, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r :=
        fun i hi ↦ hK_sub (hp_mem i hi)
      have hp_inj : Set.InjOn p (Finset.range S.card) := by
        intro i hi j hj hij
        have hi' : i < S.card := Finset.mem_range.1 hi
        have hj' : j < S.card := Finset.mem_range.1 hj
        simp only [p, hi', hj', ↓reduceDIte] at hij
        have hfin : (⟨i, hi'⟩ : Fin S.card) = ⟨j, hj'⟩ := e.injective (Subtype.ext hij)
        exact congrArg Fin.val hfin
      have himg : (((Finset.range S.card).image p : Finset _) :
          Set (EuclideanSpace ℝ (Fin 2))) = K := by
        ext x
        simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hp_mem i hi
        · intro hx
          let xs : S := ⟨x, hKfin.mem_toFinset.2 hx⟩
          refine ⟨(e.symm xs).1, (e.symm xs).2, ?_⟩
          simp [p, xs]
      let u := prescribedSingularityApprox (fun _ ↦ 1) p S.card
      let Du := fderiv ℝ u
      have hweak := isWeakFrehseSolution_prescribedSingularityApprox hr0 h2r
        (fun _ _ ↦ zero_lt_one) hp_ball
      have htop : MemLp u ∞ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
        memLp_top_of_bound hweak.memLp.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun x ↦ by simp [u])
      refine ⟨u, Du, hweak, htop, ?_, fun x hx ↦ ⟨rfl, ?_⟩, fun x hx v hvu ↦ ?_⟩
      · rw [← himg]
        exact contDiffOn_prescribedSingularityApprox hN h2r (fun _ _ ↦ zero_lt_one) hp_ball
      · rw [← himg] at hx
        exact laplacian_prescribedSingularityApprox hN h2r (fun _ _ ↦ zero_lt_one) hp_ball hx
      · have hx' : x ∈ (((Finset.range S.card).image p : Finset _) :
            Set (EuclideanSpace ℝ (Fin 2))) := himg.symm ▸ hx
        rcases Finset.mem_image.1 (Finset.mem_coe.1 hx') with ⟨m, hm, rfl⟩
        exact not_continuousAt_ae_eq_prescribedSingularityApprox (Finset.mem_range.1 hm) h2r
          (fun _ _ ↦ zero_lt_one) hp_ball hp_inj hvu
    · obtain ⟨p, hp_inj, hpK, hcl⟩ :=
        exists_injective_dense_seq_of_isCompact_infinite hK hKfin
      let a : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) ^ i
      have ha : ∀ i, 0 < a i := fun i ↦ pow_pos (by norm_num) i
      have ha_sum : Summable a := summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have ha2 : Summable fun i : ℕ ↦ a i ^ (1 / 2 : ℝ) := by
        have hq2 : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) < 1 := by
          simpa using Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
            (by norm_num : (0 : ℝ) < 1 / 2)
        refine (summable_geometric_of_lt_one
          (Real.rpow_nonneg (by norm_num) _) hq2).congr fun i ↦ ?_
        dsimp only [a]
        rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) i, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (1 / 2 : ℝ) i, ← Real.rpow_mul (by norm_num), mul_comm]
      have hp_ball : ∀ i, p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r :=
        fun i ↦ hK_sub (hpK i)
      refine ⟨prescribedSingularitySol a p, prescribedSingularityFDeriv a p,
        isWeakFrehseSolution_prescribedSingularitySol_geometric (by norm_num) (by norm_num)
          hr0 h2r hp_ball,
        (memLp_prescribedSingularitySol hr0 h2r ha hp_ball ha2).2,
        contDiffOn_prescribedSingularitySol h2r hK.isClosed ha ha_sum hp_ball hpK,
        fun x hx ↦ ⟨fderiv_prescribedSingularitySol_of_notMem h2r hK.isClosed ha ha_sum hp_ball
            hpK hx,
          laplacian_prescribedSingularitySol h2r hK.isClosed ha ha_sum hp_ball hpK hx⟩,
        fun x hx v hvu ↦ not_continuousAt_ae_eq_prescribedSingularitySol h2r ha ha_sum hp_ball
          hp_inj (hcl.symm ▸ hx) hvu⟩

end Papers.arxiv_2402_09224
