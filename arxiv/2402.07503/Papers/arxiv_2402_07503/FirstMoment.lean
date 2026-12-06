module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Barski, Rafał Łochowski, "Affine
   term structure models driven by independent L\'evy processes", arXiv:2402.07503,
   https://arxiv.org/abs/2402.07503. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07503.LevyProjection
public import Papers.arxiv_2402_07503.MomentBounds

import PaperLib.Probability.AffineTermStructure.Riccati
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Process.Progressive

/-!
# First Moment, Riccati Estimates, and Discounted-Drift Martingale

This module proves under standard Lean axioms the first-moment theory and small-argument
Riccati estimates for canonical $\mathbb{A}_g$ short-rate processes (`arXiv:2402.07503v1`,
Section 3.2):

1. **Laplace and Riccati estimates**: `integrable_exp_neg_mul`,
   `integral_exp_neg_sub_one_add_mul_eq`, `one_sub_exp_neg_bounds`, `riccati_psi_upper_bound`,
   `abs_riccati_psi_div_sub_exp_le`, `riccati_exp_sub_psi_eq`, and `riccati_exp_sub_psi_ge`.
2. **First moment and discounted-drift martingale**:
   `integrable_id_and_integral_eq_of_tendsto_laplace`, `integrable_rate_of_isAgProcess`,
   `integral_rate_eq_meanRate`, `continuous_meanRate`, and
   `martingale_exp_neg_mul_rate_sub_meanRate`.

## Source correspondence

Corresponds to the first-moment identity, discounted-drift martingale, and Riccati asymptotic
preliminaries in Section 3.2 (`\label{tail_fatness}`) of
`CIR_independent_new12022024.tex` (`arXiv:2402.07503`).

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2402_07503

/-- Continuity of the deterministic first-moment trajectory $t \mapsto \mathcal{E}_P(r_0, t)$. -/
theorem continuous_meanRate (P : AgParams) (r₀ : ℝ) : Continuous (P.meanRate r₀) :=
  continuous_iff_continuousAt.mpr fun t ↦ (P.hasDerivAt_meanRate r₀ t).continuousAt

/-- Integrability of $\omega \mapsto e^{-\lambda Z(\omega)}$ for $\lambda \ge 0$ and a.e.
nonnegative measurable $Z$ under a probability measure. -/
theorem integrable_exp_neg_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZm : Measurable Z) (hZnn : ∀ᵐ ω ∂μ, 0 ≤ Z ω)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (fun ω ↦ Real.exp (-lam * Z ω)) μ :=
  Integrable.of_bound
    ((Real.continuous_exp.measurable.comp (hZm.const_mul (-lam))).aestronglyMeasurable) 1
    (hZnn.mono fun _ hω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith))

/-- Exact expectation identity for $\omega \mapsto e^{-\lambda Z(\omega)} - 1 + \lambda Z(\omega)$
when $Z$ is integrable and a.e. nonnegative ($\lambda \ge 0$). -/
theorem integral_exp_neg_sub_one_add_mul_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZm : Measurable Z)
    (hZnn : ∀ᵐ ω ∂μ, 0 ≤ Z ω) (hZi : Integrable Z μ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, (Real.exp (-lam * Z ω) - 1 + lam * Z ω) ∂μ =
      (∫ ω, Real.exp (-lam * Z ω) ∂μ) - 1 + lam * (∫ ω, Z ω ∂μ) := by
  have hexp := integrable_exp_neg_mul hZm hZnn hlam
  have h1 : (∫ ω, (Real.exp (-lam * Z ω) - 1) ∂μ) = (∫ ω, Real.exp (-lam * Z ω) ∂μ) - 1 := by
    simpa [Pi.sub_def] using integral_sub hexp (integrable_const (1 : ℝ))
  have hadd : (∫ ω, (Real.exp (-lam * Z ω) - 1 + lam * Z ω) ∂μ) =
      (∫ ω, (Real.exp (-lam * Z ω) - 1) ∂μ) + ∫ ω, lam * Z ω ∂μ := by
    simpa [Pi.add_def, Pi.sub_def] using
      integral_add (hexp.sub (integrable_const (1 : ℝ))) (hZi.const_mul lam)
  rw [hadd, h1, MeasureTheory.integral_const_mul]

/-! ### 1. First Moment, Riccati Estimates, and Discounted-Drift Martingale -/

private lemma hasDerivAt_exp_mul (c r : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * r)) r :=
  (((hasDerivAt_id' r).const_mul c).exp).congr_deriv (by ring)

private lemma meanRate_add (P : AgParams) (r₀ s u : ℝ) :
    P.meanRate r₀ (s + u) = P.meanRate (P.meanRate r₀ s) u := by
  rcases eq_or_ne P.a 0 with ha | ha
  · simp only [P.meanRate_of_eq_zero ha]; ring
  · simp only [P.meanRate_of_ne_zero ha, mul_add, Real.exp_add]; ring

/-- Quadratic Taylor bounds $x - x^2 / 2 \le 1 - e^{-x} \le x$ for all $x \ge 0$. -/
theorem one_sub_exp_neg_bounds {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ x := by
  refine ⟨?_, by linarith [Real.add_one_le_exp (-x)]⟩
  let g : ℝ → ℝ := fun u ↦ u ^ 2 / 2 - (Real.exp (-u) - 1 + u)
  have hg' : ∀ u, HasDerivAt g (u - 1 + Real.exp (-u)) u := fun u ↦
    ((((hasDerivAt_pow 2 u).div_const 2).sub
      ((((hasDerivAt_id' u).neg.exp).sub_const 1).add (hasDerivAt_id' u))).congr_deriv
      (by simp; ring))
  have h0 := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun u _ ↦ (hg' u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hg' u).differentiableAt.differentiableWithinAt)
    (fun u _ ↦ by rw [(hg' u).deriv]; linarith [Real.add_one_le_exp (-u)])
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, sub_self, add_zero] at h0; linarith

/-- Upper bound $\psi(s) \le u e^{a s}$ for every positive global Riccati solution $\psi$
starting at $u$ ($s \ge 0$). -/
theorem riccati_psi_upper_bound (P : AgParams) {u : ℝ} {ψ : ℝ → ℝ}
    (hψ : ODE.IsGlobalODESolutionIci (fun _ y ↦ P.toCBIParams.branchingMechanism y) u ψ)
    (hψ_pos : ∀ ⦃s : ℝ⦄, 0 ≤ s → 0 < ψ s) {s : ℝ} (hs : 0 ≤ s) :
    ψ s ≤ u * Real.exp (P.a * s) := by
  let g : ℝ → ℝ := fun r ↦ Real.exp (-P.a * r) * ψ r
  have hg_d : ∀ r > (0 : ℝ),
      HasDerivAt g (Real.exp (-P.a * r) * (P.branchingMech (ψ r) - P.a * ψ r)) r := fun r hr ↦
    ((hasDerivAt_exp_mul (-P.a) r).mul
      (P.branchingMechanism_toCBIParams (hψ_pos hr.le).le ▸ hψ.hasDerivAt hr)).congr_deriv
      (by ring)
  have hanti : AntitoneOn g (Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    ((Continuous.continuousOn (by fun_prop)).mul hψ.continuousOn)
    (fun r hr ↦ (hg_d r (by simpa [interior_Ici] using hr)).differentiableAt.differentiableWithinAt)
    fun r hr ↦ by
      rw [interior_Ici] at hr; rw [(hg_d r hr).deriv, P.branchingMech_def]
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) ?_
      linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦
        mul_nonneg (P.hη_pos k).le (Real.rpow_nonneg (hψ_pos hr.le).le (P.α k))]
  have hle := hanti (mem_Ici.mpr le_rfl) hs hs
  dsimp only [g] at hle; rw [mul_zero, Real.exp_zero, one_mul, hψ.apply_zero] at hle
  have := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (P.a * s))
  rwa [← mul_assoc, ← Real.exp_add, show P.a * s + -P.a * s = 0 by ring, Real.exp_zero, one_mul,
    mul_comm] at this

/-- Small-$u$ linear-response error bound for $|\psi(s) / u - e^{a s}|$ uniformly on
$s \in [0, T]$. -/
theorem abs_riccati_psi_div_sub_exp_le (P : AgParams) {T u : ℝ} (hu : 0 < u) {ψ : ℝ → ℝ}
    (hψ : ODE.IsGlobalODESolutionIci (fun _ y ↦ P.toCBIParams.branchingMechanism y) u ψ)
    (hψ_pos : ∀ ⦃s : ℝ⦄, 0 ≤ s → 0 < ψ s) {s : ℝ} (hs : s ∈ Icc 0 T) :
    |ψ s / u - Real.exp (P.a * s)| ≤ T * Real.exp (2 * |P.a| * T) *
      ∑ k : Fin P.g, P.η k * u ^ (P.α k - 1) * Real.exp (P.α k * |P.a| * T) := by
  let g : ℝ → ℝ := fun r ↦ Real.exp (-P.a * r) * ψ r / u
  let dg : ℝ → ℝ := fun r ↦ -Real.exp (-P.a * r) * (∑ k : Fin P.g, P.η k * ψ r ^ P.α k) / u
  have hg_d : ∀ r ∈ Ioo 0 s, HasDerivAt g (dg r) r := fun r hr ↦ by
    refine (((hasDerivAt_exp_mul (-P.a) r).mul
      (P.branchingMechanism_toCBIParams (hψ_pos hr.1.le).le ▸ hψ.hasDerivAt hr.1)).div_const
      u).congr_deriv ?_
    dsimp [dg]; rw [P.branchingMech_def]; ring
  have hd_cont : ContinuousOn dg (Icc 0 s) := ((Continuous.continuousOn (by fun_prop)).neg.mul <|
    continuousOn_finsetSum _ fun k _ ↦ ((hψ.continuousOn_Icc s).rpow_const fun r hr ↦
      Or.inl (hψ_pos hr.1).ne').const_mul _).div_const u
  have h1_sub : 1 - g s = ∫ r in (0 : ℝ)..s, (-dg r) := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (uIcc_of_le hs.1 ▸ ((Continuous.continuousOn (by fun_prop)).mul
        (hψ.continuousOn_Icc s)).div_const u)
      (fun r hr ↦ (hg_d r (by simpa [min_eq_left hs.1, max_eq_right hs.1] using
        hr)).hasDerivWithinAt) (hd_cont.intervalIntegrable_of_Icc hs.1)]
    simp [g, hψ.apply_zero, hu.ne']
  let S_err : ℝ := ∑ k : Fin P.g, P.η k * u ^ (P.α k - 1) * Real.exp (P.α k * |P.a| * T)
  have hexp_b : ∀ r ∈ Icc 0 s, Real.exp (-P.a * r) ≤ Real.exp (|P.a| * T) ∧
      Real.exp (P.a * r) ≤ Real.exp (|P.a| * T) := fun r hr ↦
    ⟨Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (neg_le_abs P.a) hr.1).trans
        (mul_le_mul_of_nonneg_left (hr.2.trans hs.2) (abs_nonneg _))),
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self P.a) hr.1).trans
        (mul_le_mul_of_nonneg_left (hr.2.trans hs.2) (abs_nonneg _)))⟩
  have hupp : ∀ r ∈ Icc 0 s, -dg r ≤ Real.exp (|P.a| * T) * S_err := fun r hr ↦ by
    have hψ_le : ψ r ≤ u * Real.exp (|P.a| * T) :=
      (riccati_psi_upper_bound P hψ hψ_pos hr.1).trans
        (mul_le_mul_of_nonneg_left (hexp_b r hr).2 hu.le)
    have hsum_le : (∑ k : Fin P.g, P.η k * ψ r ^ P.α k) / u ≤ S_err := by
      rw [Finset.sum_div]; refine Finset.sum_le_sum fun k _ ↦ ?_
      have hpow := Real.rpow_le_rpow (hψ_pos hr.1).le hψ_le (zero_lt_one.trans (P.hα_mem k).1).le
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (P.hη_pos k).le)
        hu.le).trans_eq ?_
      rw [Real.mul_rpow hu.le (Real.exp_nonneg _), ← Real.exp_mul, Real.rpow_sub hu,
        Real.rpow_one]; field_simp [hu.ne']
    rw [show -dg r = Real.exp (-P.a * r) * ((∑ k : Fin P.g, P.η k * ψ r ^ P.α k) / u) by
      dsimp [dg]; ring]
    exact mul_le_mul (hexp_b r hr).1 hsum_le (div_nonneg (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (P.hη_pos k).le (Real.rpow_nonneg (hψ_pos hr.1).le _)) hu.le) (Real.exp_nonneg _)
  have hint_le : 1 - g s ≤ T * Real.exp (|P.a| * T) * S_err := by
    rw [h1_sub]
    have hm := intervalIntegral.integral_mono_on hs.1 (hd_cont.neg.intervalIntegrable_of_Icc hs.1)
      (intervalIntegrable_const (μ := volume)) hupp
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
    have hS_nn : 0 ≤ S_err := Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (P.hη_pos k).le (Real.rpow_nonneg hu.le _)) (Real.exp_nonneg _)
    exact hm.trans ((mul_le_mul_of_nonneg_right hs.2
      (mul_nonneg (Real.exp_nonneg _) hS_nn)).trans_eq (by ring))
  have h1_ge : 0 ≤ 1 - g s := sub_nonneg.mpr <| (div_le_one hu).mpr <|
    (mul_le_mul_of_nonneg_left (riccati_psi_upper_bound P hψ hψ_pos hs.1)
      (Real.exp_nonneg _)).trans_eq (by rw [mul_left_comm, ← Real.exp_add]; simp)
  have hdiff : Real.exp (P.a * s) - ψ s / u = Real.exp (P.a * s) * (1 - g s) := by
    dsimp [g]; rw [mul_sub, mul_one, mul_div_assoc', ← mul_assoc, ← Real.exp_add]; simp
  rw [abs_sub_comm, abs_of_nonneg (hdiff ▸ mul_nonneg (Real.exp_nonneg _) h1_ge), hdiff]
  exact (mul_le_mul (hexp_b s ⟨hs.1, le_rfl⟩).2 hint_le h1_ge (Real.exp_nonneg _)).trans_eq <| by
    rw [show 2 * |P.a| * T = |P.a| * T + |P.a| * T by ring, Real.exp_add]; ring

/-- Exact integral identity for the discrepancy $u e^{a s} - \psi(s)$ of a positive global Riccati
solution $\psi$ starting at $\psi(0) = u$ ($s \ge 0$). -/
theorem riccati_exp_sub_psi_eq (P : AgParams) {u : ℝ} {ψ : ℝ → ℝ}
    (hψ : ODE.IsGlobalODESolutionIci (fun _ y ↦ P.toCBIParams.branchingMechanism y) u ψ)
    (hψ_pos : ∀ ⦃s : ℝ⦄, 0 ≤ s → 0 < ψ s) {s : ℝ} (hs : 0 ≤ s) :
    u * Real.exp (P.a * s) - ψ s = Real.exp (P.a * s) *
      ∫ r in (0 : ℝ)..s, Real.exp (-P.a * r) * ∑ k : Fin P.g, P.η k * ψ r ^ P.α k := by
  let h : ℝ → ℝ := fun r ↦ Real.exp (-P.a * r) * ψ r
  let dh : ℝ → ℝ := fun r ↦ -(Real.exp (-P.a * r) * ∑ k : Fin P.g, P.η k * ψ r ^ P.α k)
  have hh_d : ∀ r ∈ Ioo 0 s, HasDerivAt h (dh r) r := fun r hr ↦ by
    refine ((hasDerivAt_exp_mul (-P.a) r).mul
      (P.branchingMechanism_toCBIParams (hψ_pos hr.1.le).le ▸ hψ.hasDerivAt hr.1)).congr_deriv ?_
    dsimp [dh]; rw [P.branchingMech_def]; ring
  have hdh_cont : ContinuousOn dh (Icc 0 s) :=
    ((Continuous.continuousOn (f := fun r : ℝ ↦ Real.exp (-P.a * r)) (by fun_prop)).mul <|
      continuousOn_finsetSum Finset.univ fun k _ ↦ ((hψ.continuousOn_Icc s).rpow_const fun r hr ↦
        Or.inl (hψ_pos hr.1).ne').const_mul (P.η k)).neg
  have hsub : u - Real.exp (-P.a * s) * ψ s =
      ∫ r in (0 : ℝ)..s, Real.exp (-P.a * r) * ∑ k : Fin P.g, P.η k * ψ r ^ P.α k := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (uIcc_of_le hs ▸
        ((Continuous.continuousOn (f := fun r : ℝ ↦ Real.exp (-P.a * r)) (by fun_prop)).mul
          (hψ.continuousOn_Icc s)))
      (fun r hr ↦ (hh_d r (by simpa [min_eq_left hs, max_eq_right hs] using hr)).hasDerivWithinAt)
      (hdh_cont.intervalIntegrable_of_Icc hs)
    have hneg := congrArg Neg.neg hftc
    rw [← intervalIntegral.integral_neg] at hneg
    have h0 : h 0 = u := by simp [h, hψ.apply_zero]
    have hneg_eq : (fun r ↦ -dh r) =
        fun r ↦ Real.exp (-P.a * r) * ∑ k : Fin P.g, P.η k * ψ r ^ P.α k := by
      ext r; simp [dh]
    rw [hneg_eq, h0] at hneg
    dsimp only [h] at hneg
    linarith
  calc u * Real.exp (P.a * s) - ψ s
      = Real.exp (P.a * s) * (u - Real.exp (-P.a * s) * ψ s) := by
        rw [mul_sub, mul_comm u (Real.exp (P.a * s)), ← mul_assoc, ← Real.exp_add,
          show P.a * s + -P.a * s = 0 by ring, Real.exp_zero, one_mul]
    _ = _ := by rw [hsub]

/-- Quantitative small-$u$ lower bound $C s u^{\alpha_g} \le u e^{a s} - \psi(s)$ uniformly for
$u \in (0, u_0]$ and $s \in [0, T]$. -/
theorem riccati_exp_sub_psi_ge (P : AgParams) (T : ℝ) :
    ∃ u₀ > 0, ∃ C > 0, ∀ u ∈ Ioc (0 : ℝ) u₀, ∀ ψ : ℝ → ℝ,
      ODE.IsGlobalODESolutionIci (fun _ y ↦ P.toCBIParams.branchingMechanism y) u ψ →
      (∀ ⦃s : ℝ⦄, 0 ≤ s → 0 < ψ s) →
      ∀ s ∈ Icc (0 : ℝ) T, C * s * u ^ P.α P.lastIdx ≤ u * Real.exp (P.a * s) - ψ s := by
  let err (u : ℝ) : ℝ := T * Real.exp (2 * |P.a| * T) *
    ∑ k : Fin P.g, P.η k * u ^ (P.α k - 1) * Real.exp (P.α k * |P.a| * T)
  have herr_lim : Tendsto err (𝓝[>] 0) (𝓝 0) := by
    have hsum : Tendsto (fun u : ℝ ↦
        ∑ k : Fin P.g, P.η k * u ^ (P.α k - 1) * Real.exp (P.α k * |P.a| * T))
        (𝓝[>] 0) (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _ : Fin P.g, 0 by simp]
      exact tendsto_finsetSum (Finset.univ : Finset (Fin P.g)) fun k _ ↦ by
        have h0 : Tendsto (fun u : ℝ ↦ u ^ (P.α k - 1)) (𝓝[>] 0) (𝓝 0) := by
          have hc := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
            (Real.continuousAt_rpow_const 0 (P.α k - 1)
              (Or.inr (by linarith [(P.hα_mem k).1]))).tendsto
          rwa [Real.zero_rpow (by linarith [(P.hα_mem k).1])] at hc
        simpa using (h0.const_mul (P.η k)).mul_const (Real.exp (P.α k * |P.a| * T))
    simpa [err] using hsum.const_mul (T * Real.exp (2 * |P.a| * T))
  let c : ℝ := (1 / 2 : ℝ) * Real.exp (-|P.a| * T)
  have hc_pos : 0 < c := mul_pos one_half_pos (Real.exp_pos _)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (herr_lim (Iio_mem_nhds hc_pos))
  let u₀ : ℝ := δ / 2
  have hu₀_pos : 0 < u₀ := half_pos hδ_pos
  let C : ℝ := Real.exp (-2 * |P.a| * T) * P.η P.lastIdx * c ^ P.α P.lastIdx
  have hC_pos : 0 < C :=
    mul_pos (mul_pos (Real.exp_pos _) (P.hη_pos _)) (Real.rpow_pos_of_pos hc_pos _)
  refine ⟨u₀, hu₀_pos, C, hC_pos, fun u hu ψ hψ hψ_pos s hs ↦ ?_⟩
  have herr_lt : err u < c := hδ ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu.1]
    exact hu.2.trans_lt (half_lt_self hδ_pos), hu.1⟩
  have hexp_ge : ∀ r ∈ Icc (0 : ℝ) T,
      Real.exp (-|P.a| * T) ≤ Real.exp (P.a * r) ∧
      Real.exp (-|P.a| * T) ≤ Real.exp (-P.a * r) := fun r hr ↦
    ⟨Real.exp_le_exp.mpr ((mul_le_mul_of_nonpos_left hr.2 (neg_nonpos.mpr (abs_nonneg _))).trans
        (mul_le_mul_of_nonneg_right (neg_abs_le P.a) hr.1)),
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonpos_left hr.2 (neg_nonpos.mpr (abs_nonneg _))).trans
        (mul_le_mul_of_nonneg_right (by linarith [le_abs_self P.a]) hr.1))⟩
  have hψ_ge : ∀ r ∈ Icc (0 : ℝ) s, c * u ≤ ψ r := fun r hr ↦ by
    have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans hs.2⟩
    have hbd := (abs_le.mp (abs_riccati_psi_div_sub_exp_le P hu.1 hψ hψ_pos hrT)).1
    have hge_div : c ≤ ψ r / u := by
      have h1 : Real.exp (-|P.a| * T) ≤ Real.exp (P.a * r) := (hexp_ge r hrT).1
      dsimp only [c] at hbd herr_lt ⊢
      linarith
    exact (le_div_iff₀ hu.1).mp hge_div
  let f : ℝ → ℝ := fun r ↦ Real.exp (-P.a * r) * ∑ k : Fin P.g, P.η k * ψ r ^ P.α k
  have hf_cont : ContinuousOn f (Icc 0 s) :=
    (Continuous.continuousOn (f := fun r : ℝ ↦ Real.exp (-P.a * r)) (by fun_prop)).mul <|
      continuousOn_finsetSum _ fun k _ ↦ ((hψ.continuousOn_Icc s).rpow_const fun r hr ↦
        Or.inl (hψ_pos hr.1).ne').const_mul _
  have hf_ge : ∀ r ∈ Icc (0 : ℝ) s,
      Real.exp (-|P.a| * T) * P.η P.lastIdx * (c * u) ^ P.α P.lastIdx ≤ f r := fun r hr ↦ by
    have hsum_ge : P.η P.lastIdx * (c * u) ^ P.α P.lastIdx ≤
        ∑ k : Fin P.g, P.η k * ψ r ^ P.α k := by
      have hpow := Real.rpow_le_rpow (mul_nonneg hc_pos.le hu.1.le) (hψ_ge r hr)
        (zero_lt_one.trans (P.hα_mem P.lastIdx).1).le
      exact (mul_le_mul_of_nonneg_left hpow (P.hη_pos _).le).trans
        (Finset.single_le_sum (fun k _ ↦ mul_nonneg (P.hη_pos k).le
          (Real.rpow_nonneg (hψ_pos hr.1).le _)) (Finset.mem_univ P.lastIdx))
    have hexp_r : Real.exp (-|P.a| * T) ≤ Real.exp (-P.a * r) :=
      (hexp_ge r ⟨hr.1, hr.2.trans hs.2⟩).2
    calc Real.exp (-|P.a| * T) * P.η P.lastIdx * (c * u) ^ P.α P.lastIdx
        = Real.exp (-|P.a| * T) * (P.η P.lastIdx * (c * u) ^ P.α P.lastIdx) := by ring
      _ ≤ Real.exp (-P.a * r) * ∑ k : Fin P.g, P.η k * ψ r ^ P.α k :=
          mul_le_mul hexp_r hsum_ge (mul_nonneg (P.hη_pos _).le (Real.rpow_nonneg
            (mul_nonneg hc_pos.le hu.1.le) _)) (Real.exp_nonneg _)
  have hint_ge : s * (Real.exp (-|P.a| * T) * P.η P.lastIdx * (c * u) ^ P.α P.lastIdx) ≤
      ∫ r in (0 : ℝ)..s, f r := by
    have hm := intervalIntegral.integral_mono_on hs.1 (intervalIntegrable_const (μ := volume))
      (hf_cont.intervalIntegrable_of_Icc hs.1) hf_ge
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hm
  rw [riccati_exp_sub_psi_eq P hψ hψ_pos hs.1]
  have hmul : Real.exp (-|P.a| * T) *
        (s * (Real.exp (-|P.a| * T) * P.η P.lastIdx * (c * u) ^ P.α P.lastIdx)) ≤
      Real.exp (P.a * s) * ∫ r in (0 : ℝ)..s, f r :=
    mul_le_mul (hexp_ge s hs).1 hint_ge (mul_nonneg hs.1 (mul_nonneg (mul_nonneg (Real.exp_nonneg _)
      (P.hη_pos _).le) (Real.rpow_nonneg (mul_nonneg hc_pos.le hu.1.le) _))) (Real.exp_nonneg _)
  refine le_trans ?_ hmul
  rw [Real.mul_rpow hc_pos.le hu.1.le]
  have hexp2 : Real.exp (-2 * |P.a| * T) = Real.exp (-|P.a| * T) * Real.exp (-|P.a| * T) := by
    rw [← Real.exp_add]; congr 1; ring
  dsimp only [C]; rw [hexp2]; exact le_of_eq (by ring)

private lemma tendsto_one_sub_laplace_div_nhdsGT_zero (P : AgParams) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hAg : IsAgProcess P ℱ Prob R) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (t : ℝ≥0) :
    Tendsto (fun u : ℝ ↦ (1 - ∫ ω, Real.exp (-u * R t ω) ∂(Prob r₀)) / u)
      (𝓝[>] 0) (𝓝 (P.meanRate r₀ (t : ℝ))) := by
  have hCBI := isAgProcess_iff.mp hAg
  let err (u : ℝ) : ℝ := (t : ℝ) * Real.exp (2 * |P.a| * (t : ℝ)) *
    ∑ k : Fin P.g, P.η k * u ^ (P.α k - 1) * Real.exp (P.α k * |P.a| * (t : ℝ))
  have herr_lim : Tendsto err (𝓝[>] 0) (𝓝 0) := by
    have hsum : Tendsto (fun u : ℝ ↦
        ∑ k : Fin P.g, P.η k * u ^ (P.α k - 1) * Real.exp (P.α k * |P.a| * (t : ℝ)))
        (𝓝[>] 0) (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _ : Fin P.g, 0 by simp]
      exact tendsto_finsetSum (Finset.univ : Finset (Fin P.g)) fun k _ ↦ by
        have h0 : Tendsto (fun u : ℝ ↦ u ^ (P.α k - 1)) (𝓝[>] 0) (𝓝 0) := by
          have hc := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
            (Real.continuousAt_rpow_const 0 (P.α k - 1)
              (Or.inr (by linarith [(P.hα_mem k).1]))).tendsto
          rwa [Real.zero_rpow (by linarith [(P.hα_mem k).1])] at hc
        simpa using (h0.const_mul (P.η k)).mul_const (Real.exp (P.α k * |P.a| * (t : ℝ)))
    simpa [err] using hsum.const_mul ((t : ℝ) * Real.exp (2 * |P.a| * (t : ℝ)))
  have herr_bound : ∀ᶠ u : ℝ in 𝓝[>] 0,
      |(1 - ∫ ω, Real.exp (-u * R t ω) ∂(Prob r₀)) / u - P.meanRate r₀ (t : ℝ)| ≤
        (P.b * (t : ℝ) + r₀) * err u +
          u / 2 * (P.meanRate r₀ (t : ℝ) + (P.b * (t : ℝ) + r₀) * err u) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    obtain ⟨ψ, _, hψ_ode, hψ_pos, _⟩ :=
      ProbabilityTheory.exists_unique_riccati_psi_pos P.toCBIParams hu
    let L_u : ℝ := (∫ s in (0 : ℝ)..(t : ℝ), P.toCBIParams.immigrationMechanism (ψ s)) +
      ψ (t : ℝ) * r₀
    have hLu_nn : 0 ≤ L_u := add_nonneg (intervalIntegral.integral_nonneg t.coe_nonneg fun s hs ↦ by
      rw [P.immigrationMechanism_toCBIParams, P.immigrationMech_def]
      exact mul_nonneg P.hb (hψ_pos hs.1).le) (mul_nonneg (hψ_pos t.coe_nonneg).le hr₀)
    have hlap : ∫ ω, Real.exp (-u * R t ω) ∂(Prob r₀) = Real.exp (-L_u) := by
      simpa only [zero_mul, neg_zero, zero_sub, zero_add, neg_mul, L_u, neg_add, sub_eq_add_neg]
        using hCBI.laplacePricing le_rfl hu.le ψ (by simpa only [zero_add] using hψ_ode)
          (fun _ hs ↦ (hψ_pos hs).le) hr₀ t
    have hψ_bd : ∀ s ∈ Icc 0 (t : ℝ), |ψ s / u - Real.exp (P.a * s)| ≤ err u := fun s hs ↦
      abs_riccati_psi_div_sub_exp_le P hu hψ_ode hψ_pos hs
    have hdiv_eq : L_u / u = P.b * (∫ s in (0 : ℝ)..(t : ℝ), ψ s / u) + (ψ (t : ℝ) / u) * r₀ := by
      have hc : ∫ s in (0 : ℝ)..(t : ℝ), P.toCBIParams.immigrationMechanism (ψ s) =
          P.b * u * ∫ s in (0 : ℝ)..(t : ℝ), ψ s / u := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by
          rw [P.immigrationMechanism_toCBIParams, P.immigrationMech_def]; field_simp [hu.ne']
      dsimp [L_u]; rw [hc, add_div]; field_simp [hu.ne']
    have hint_diff : |(∫ s in (0 : ℝ)..(t : ℝ), ψ s / u) -
        (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (P.a * s))| ≤ (t : ℝ) * err u := by
      rw [← intervalIntegral.integral_sub
        (((hψ_ode.continuousOn_Icc (t : ℝ)).div_const u).intervalIntegrable_of_Icc t.coe_nonneg)
        (Continuous.intervalIntegrable (by fun_prop) 0 (t : ℝ)), ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := err u) fun s hs ↦ ?_).trans
        (by rw [sub_zero, abs_of_nonneg t.coe_nonneg, mul_comm])
      rw [uIoc_of_le t.coe_nonneg] at hs
      simpa [Real.norm_eq_abs] using hψ_bd s ⟨hs.1.le, hs.2⟩
    have hbd : |L_u / u - P.meanRate r₀ (t : ℝ)| ≤ (P.b * (t : ℝ) + r₀) * err u := by
      rw [hdiv_eq, P.meanRate_def, show (P.b * (∫ s in (0 : ℝ)..(t : ℝ), ψ s / u) +
            (ψ (t : ℝ) / u) * r₀) - (r₀ * Real.exp (P.a * (t : ℝ)) +
            P.b * (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (P.a * s))) =
          P.b * ((∫ s in (0 : ℝ)..(t : ℝ), ψ s / u) -
            (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (P.a * s))) +
            r₀ * (ψ (t : ℝ) / u - Real.exp (P.a * (t : ℝ))) by ring]
      exact ((abs_add_le _ _).trans_eq
        (by rw [abs_mul, abs_mul, abs_of_nonneg P.hb, abs_of_nonneg hr₀])).trans
        ((add_le_add (mul_le_mul_of_nonneg_left hint_diff P.hb)
          (mul_le_mul_of_nonneg_left (hψ_bd (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩) hr₀)).trans_eq
          (by ring))
    have hsq : L_u ^ 2 / (2 * u) ≤
        u / 2 * (P.meanRate r₀ (t : ℝ) + (P.b * (t : ℝ) + r₀) * err u) ^ 2 := by
      rw [show L_u ^ 2 / (2 * u) = u / 2 * (L_u / u) ^ 2 by field_simp [hu.ne']]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hLu_nn hu.le)
        (by linarith [(abs_le.mp hbd).2]) 2) (half_pos hu).le
    have hexp := one_sub_exp_neg_bounds hLu_nn
    have hb1 : (1 - Real.exp (-L_u)) / u ≤ L_u / u := div_le_div_of_nonneg_right hexp.2 hu.le
    have hb2 : L_u / u - L_u ^ 2 / (2 * u) ≤ (1 - Real.exp (-L_u)) / u :=
      (show L_u / u - L_u ^ 2 / (2 * u) = (L_u - L_u ^ 2 / 2) / u by field_simp [hu.ne']) ▸
        div_le_div_of_nonneg_right hexp.1 hu.le
    rw [hlap, abs_le]
    exact ⟨by linarith [(abs_le.mp hbd).1, hb2, hsq], by
      linarith [(abs_le.mp hbd).2, hb1, mul_nonneg (half_pos hu).le (sq_nonneg
        (P.meanRate r₀ (t : ℝ) + (P.b * (t : ℝ) + r₀) * err u))]⟩
  have hrhs_lim : Tendsto (fun u : ℝ ↦ (P.b * (t : ℝ) + r₀) * err u +
      u / 2 * (P.meanRate r₀ (t : ℝ) + (P.b * (t : ℝ) + r₀) * err u) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h1 := herr_lim.const_mul (P.b * (t : ℝ) + r₀)
    have hu0 : Tendsto (fun u : ℝ ↦ u / 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
        (((continuous_id : Continuous (id : ℝ → ℝ)).div_const 2).tendsto 0)
    simpa using h1.add (hu0.mul ((tendsto_const_nhds.add (by simpa using h1)).pow 2))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (herr_bound.mono fun u hu ↦ by simpa [Real.norm_eq_abs] using hu) hrhs_lim

/-- Integrability of the identity and exact expectation from the small-argument derivative of the
Laplace transform for a probability measure supported on $[0, \infty)$. -/
theorem integrable_id_and_integral_eq_of_tendsto_laplace {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (Iio 0) = 0) {m : ℝ} (hm : 0 ≤ m)
    (hlap : Tendsto (fun u : ℝ ↦ (1 - ∫ y, Real.exp (-u * y) ∂μ) / u) (𝓝[>] 0) (𝓝 m)) :
    Integrable id μ ∧ ∫ y, y ∂μ = m := by
  have hae_nn : ∀ᵐ y ∂μ, 0 ≤ y := ae_iff.mpr <|
    measure_mono_null (fun _ hy ↦ lt_of_not_ge hy) hsupp
  let uSeq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hu_pos : ∀ n : ℕ, 0 < uSeq n := fun n ↦ inv_pos.mpr (by positivity)
  have hu_lim : Tendsto uSeq atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [uSeq] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
      Eventually.of_forall hu_pos⟩
  let f : ℕ → ℝ → ℝ := fun n y ↦ if 0 ≤ y then (1 - Real.exp (-uSeq n * y)) / uSeq n else 0
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n ↦ Measurable.ite
    (measurableSet_le measurable_const measurable_id)
    ((measurable_const.sub ((measurable_id.const_mul (-uSeq n)).exp)).div_const _) measurable_const
  have hf_nn : ∀ n y, 0 ≤ f n y := fun n y ↦ by
    dsimp [f]; split_ifs
    · exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hu_pos n])))
        (hu_pos n).le
    · exact le_rfl
  have hf_le_y : ∀ n y, 0 ≤ y → f n y ≤ y := fun n y hy ↦ by
    rw [show f n y = (1 - Real.exp (-(uSeq n * y))) / uSeq n from by simp [f, hy, neg_mul],
      div_le_iff₀ (hu_pos n), mul_comm y (uSeq n)]
    exact (one_sub_exp_neg_bounds (mul_nonneg (hu_pos n).le hy)).2
  have hf_tend : ∀ y, Tendsto (fun n ↦ ENNReal.ofReal (f n y)) atTop
      (𝓝 (ENNReal.ofReal (max 0 y))) := fun y ↦
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp <| by
      by_cases h : 0 ≤ y
      · rw [max_eq_right h]; refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
          squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa [uSeq] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (y ^ 2 / 2))
        have hb := one_sub_exp_neg_bounds (mul_nonneg (hu_pos n).le h)
        have h2 : y - uSeq n * (y ^ 2 / 2) ≤ f n y := by
          rw [show f n y = (1 - Real.exp (-(uSeq n * y))) / uSeq n from by simp [f, h, neg_mul],
            le_div_iff₀ (hu_pos n), sub_mul, mul_comm y (uSeq n),
            show uSeq n * (y ^ 2 / 2) * uSeq n = (uSeq n * y) ^ 2 / 2 by ring]; exact hb.1
        rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hf_le_y n y h)), neg_sub]; linarith
      · rw [max_eq_left (not_le.mp h).le]; exact tendsto_const_nhds.congr fun n ↦ by simp [f, h]
  have hf_int : ∀ n : ℕ, Integrable (f n) μ := fun n ↦
    Integrable.of_bound (hf_meas n).aestronglyMeasurable (uSeq n)⁻¹ (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (hf_nn n y)]; dsimp [f]; split_ifs
      · exact mul_le_of_le_one_left (inv_nonneg.mpr (hu_pos n).le)
          (by linarith [Real.exp_pos (-uSeq n * y)])
      · exact inv_nonneg.mpr (hu_pos n).le)
  have hlim_fn : Tendsto (fun n ↦ ∫ y, f n y ∂μ) atTop (𝓝 m) :=
    (hlap.comp hu_lim).congr fun n ↦ by
      have h1 : (fun y ↦ f n y) =ᵐ[μ] fun y ↦ (1 - Real.exp (-uSeq n * y)) / uSeq n :=
        hae_nn.mono fun y hy ↦ by simp [f, hy]
      have hexp := integrable_exp_neg_mul (Z := fun y : ℝ ↦ y) measurable_id hae_nn (hu_pos n).le
      rw [integral_congr_ae h1, integral_div, integral_sub (integrable_const 1) hexp,
        integral_const, probReal_univ, smul_eq_mul, mul_one]; rfl
  have hfatou : ∫⁻ y, ENNReal.ofReal (max 0 y) ∂μ ≤ ENNReal.ofReal m := by
    have h1 := MeasureTheory.lintegral_liminf_le (u := atTop) (μ := μ)
      (fun n ↦ (hf_meas n).ennreal_ofReal)
    have hlhs : ∫⁻ y, liminf (fun n ↦ ENNReal.ofReal (f n y)) atTop ∂μ =
        ∫⁻ y, ENNReal.ofReal (max 0 y) ∂μ :=
      lintegral_congr_ae (ae_of_all _ fun y ↦ (hf_tend y).liminf_eq)
    have hrhs : liminf (fun n ↦ ∫⁻ y, ENNReal.ofReal (f n y) ∂μ) atTop = ENNReal.ofReal m :=
      Tendsto.liminf_eq <| (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_fn).congr
        fun n ↦ ofReal_integral_eq_lintegral_ofReal (hf_int n) (ae_of_all _ (hf_nn n))
    rwa [hlhs, hrhs] at h1
  have heq_lt : ∫⁻ y, ‖y‖ₑ ∂μ ≤ ENNReal.ofReal m :=
    (lintegral_congr_ae (hae_nn.mono fun y hy ↦ by
      rw [Real.eNorm_eq_ofReal hy, max_eq_right hy])).trans_le hfatou
  have hint_id : Integrable id μ :=
    ⟨measurable_id.aestronglyMeasurable, heq_lt.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint_id, le_antisymm ?_ (le_of_tendsto hlim_fn (Eventually.of_forall fun n ↦
    integral_mono_ae (hf_int n) hint_id (hae_nn.mono fun y hy ↦ hf_le_y n y hy)))⟩
  rw [integral_eq_lintegral_of_nonneg_ae hae_nn hint_id.aestronglyMeasurable,
    lintegral_congr_ae (hae_nn.mono fun y hy ↦ (Real.eNorm_eq_ofReal hy).symm)]
  exact ENNReal.toReal_le_of_le_ofReal hm heq_lt

private lemma integrable_rate_and_integral_eq (P : AgParams) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hAg : IsAgProcess P ℱ Prob R) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (t : ℝ≥0) :
    Integrable (R t) (Prob r₀) ∧ ∫ ω, R t ω ∂(Prob r₀) = P.meanRate r₀ (t : ℝ) := by
  have hCBI := isAgProcess_iff.mp hAg
  let _ : IsProbabilityMeasure (Prob r₀) := hCBI.markov.isProbabilityMeasure hr₀
  have hmR : Measurable (R t) := ((hCBI.markov.stronglyAdapted t).mono (ℱ.le t)).measurable
  let μ : Measure ℝ := (Prob r₀).map (R t)
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hmR.aemeasurable).mpr inferInstance
  have hsupp : μ (Iio 0) = 0 := by
    rw [Measure.map_apply hmR measurableSet_Iio]
    exact measure_mono_null (fun ω (hω : R t ω < 0) ↦ by
      simp only [mem_ofPred_eq, not_forall, not_le]; exact ⟨t, hω⟩)
      (ae_iff.mp (hCBI.markov.ae_nonneg hr₀))
  have hlap : Tendsto (fun u : ℝ ↦ (1 - ∫ y, Real.exp (-u * y) ∂μ) / u)
      (𝓝[>] 0) (𝓝 (P.meanRate r₀ (t : ℝ))) :=
    (tendsto_one_sub_laplace_div_nhdsGT_zero P hAg hr₀ t).congr fun u ↦ by
      congr 2; exact (integral_map hmR.aemeasurable
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).symm
  obtain ⟨hint_id, hint_eq⟩ := integrable_id_and_integral_eq_of_tendsto_laplace hsupp
    (P.meanRate_nonneg hr₀ t.coe_nonneg) hlap
  exact ⟨(integrable_map_measure hint_id.aestronglyMeasurable hmR.aemeasurable).mp hint_id,
    (show ∫ ω, R t ω ∂(Prob r₀) = ∫ y, y ∂μ from
      (integral_map hmR.aemeasurable measurable_id.aestronglyMeasurable).symm).trans hint_eq⟩

/-- Integrability of the first moment of `R t` under `Prob r₀` for any canonical $\mathbb{A}_g$
process (`r₀ ≥ 0`). -/
theorem integrable_rate_of_isAgProcess (P : AgParams) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hAg : IsAgProcess P ℱ Prob R) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (t : ℝ≥0) :
    Integrable (R t) (Prob r₀) :=
  (integrable_rate_and_integral_eq P hAg hr₀ t).1

/-- Exact first moment of `R t` under `Prob r₀` for any canonical $\mathbb{A}_g$ process:
$\mathbb{E}_{r_0}[R(t)] = \mathcal{E}_P(r_0, t)$ (`r₀ ≥ 0`). -/
theorem integral_rate_eq_meanRate (P : AgParams) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hAg : IsAgProcess P ℱ Prob R) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (t : ℝ≥0) :
    ∫ ω, R t ω ∂(Prob r₀) = P.meanRate r₀ (t : ℝ) :=
  (integrable_rate_and_integral_eq P hAg hr₀ t).2

private lemma tendsto_setIntegral_trunc_min {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {Z : Ω → ℝ} (hZm : Measurable Z) (hZnn : ∀ᵐ ω ∂μ, 0 ≤ Z ω) (hZi : Integrable Z μ)
    {A : Set Ω} (g : ℕ → ℝ →ᵇ ℝ) (hg : ∀ (n : ℕ) (z : ℝ), 0 ≤ z → g n z = min z (n : ℝ)) :
    Tendsto (fun n ↦ ∫ ω in A, g n (Z ω) ∂μ) atTop (𝓝 (∫ ω in A, Z ω ∂μ)) :=
  tendsto_integral_of_dominated_convergence (bound := fun ω ↦ ‖Z ω‖)
    (fun n ↦ ((g n).continuous.measurable.comp hZm).aestronglyMeasurable) hZi.norm.integrableOn
    (fun n ↦ ae_restrict_of_ae <| hZnn.mono fun ω hω ↦ by
      rw [hg n _ hω, Real.norm_of_nonneg (le_min hω (Nat.cast_nonneg n)), Real.norm_of_nonneg hω]
      exact min_le_left _ _)
    (ae_restrict_of_ae <| hZnn.mono fun ω hω ↦ by
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (Z ω)
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [hg n _ hω, min_eq_left (hN.trans (Nat.cast_le.mpr hn))])

private lemma condExp_rate_add (P : AgParams) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hAg : IsAgProcess P ℱ Prob R) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (s u : ℝ≥0) :
    (Prob r₀)[R (s + u) | ℱ s] =ᵐ[Prob r₀] fun ω ↦ P.meanRate (R s ω) (u : ℝ) := by
  have hCBI := isAgProcess_iff.mp hAg
  let _ : IsProbabilityMeasure (Prob r₀) := hCBI.markov.isProbabilityMeasure hr₀
  have hmean_rew : (fun ω ↦ P.meanRate (R s ω) (u : ℝ)) = fun ω ↦
      R s ω * Real.exp (P.a * (u : ℝ)) + P.b * ∫ r in (0 : ℝ)..(u : ℝ), Real.exp (P.a * r) :=
    funext fun _ ↦ P.meanRate_def _ _
  have hint_rhs : Integrable (fun ω ↦ P.meanRate (R s ω) (u : ℝ)) (Prob r₀) := by
    rw [hmean_rew]; exact ((integrable_rate_of_isAgProcess P hAg hr₀ s).mul_const _).add
      (integrable_const _)
  have hsm_rhs : StronglyMeasurable[ℱ s] (fun ω ↦ P.meanRate (R s ω) (u : ℝ)) := by
    rw [hmean_rew]; exact ((hCBI.markov.stronglyAdapted s).mul_const _).add stronglyMeasurable_const
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s)
    (integrable_rate_of_isAgProcess P hAg hr₀ (s + u))
    (fun _ _ _ ↦ hint_rhs.integrableOn) (fun A hA _ ↦ ?_) hsm_rhs.aestronglyMeasurable).symm
  let g : ℕ → ℝ →ᵇ ℝ := fun n ↦ BoundedContinuousFunction.mkOfBound
    ⟨fun y : ℝ ↦ min (max y 0) (n : ℝ), by fun_prop⟩ (n : ℝ) fun x y ↦ by
      have hbd : ∀ z : ℝ, min (max z 0) (n : ℝ) ∈ Icc (0 : ℝ) (n : ℝ) := fun z ↦
        ⟨le_min (le_max_right z 0) (Nat.cast_nonneg n), min_le_right _ _⟩
      simp only [ContinuousMap.coe_mk, Real.dist_eq, abs_le]
      exact ⟨by linarith [(hbd x).1, (hbd y).2], by linarith [(hbd x).2, (hbd y).1]⟩
  have hg_eq : ∀ (n : ℕ) (z : ℝ), 0 ≤ z → g n z = min z (n : ℝ) := fun n z hz ↦ by
    simp [g, max_eq_left hz]
  have hm_t : ∀ t' : ℝ≥0, Measurable (R t') := fun t' ↦
    ((hCBI.markov.stronglyAdapted t').mono (ℱ.le t')).measurable
  have hg_int_on : ∀ (n : ℕ) (t' : ℝ≥0) (x : ℝ), 0 ≤ x →
      Integrable (fun ω ↦ g n (R t' ω)) (Prob x) := fun n t' x hx ↦
    let _ : IsProbabilityMeasure (Prob x) := hCBI.markov.isProbabilityMeasure hx
    Integrable.of_bound ((g n).continuous.measurable.comp (hm_t t')).aestronglyMeasurable (n : ℝ)
      (ae_of_all _ fun ω ↦ by
        have hb : g n (R t' ω) ∈ Icc (0 : ℝ) (n : ℝ) :=
          ⟨le_min (le_max_right _ _) (Nat.cast_nonneg n), min_le_right _ _⟩
        rw [Real.norm_of_nonneg hb.1]; exact hb.2)
  have hrhs_tend : Tendsto (fun n ↦ ∫ ω in A, (∫ ω', g n (R u ω') ∂(Prob (R s ω))) ∂(Prob r₀))
      atTop (𝓝 (∫ ω in A, P.meanRate (R s ω) (u : ℝ) ∂(Prob r₀))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦
      ((hCBI.markov.measurable_semigroup u (g n)).comp
        (continuous_real_toNNReal.measurable.comp (hm_t s))).aestronglyMeasurable.congr
        (ae_restrict_of_ae ((hCBI.markov.ae_nonneg hr₀).mono fun ω hω ↦ by
          dsimp only [Function.comp_apply]; rw [Real.coe_toNNReal _ (hω s)])))
      hint_rhs.integrableOn
      (fun n ↦ ae_restrict_of_ae <| (hCBI.markov.ae_nonneg hr₀).mono fun ω hω ↦ by
        let _ : IsProbabilityMeasure (Prob (R s ω)) := hCBI.markov.isProbabilityMeasure (hω s)
        have hnn : 0 ≤ ∫ ω', g n (R u ω') ∂(Prob (R s ω)) := integral_nonneg_of_ae <|
          (hCBI.markov.ae_nonneg (hω s)).mono fun ω' hω' ↦ by
            dsimp only [Pi.zero_apply]; rw [hg_eq n _ (hω' u)]
            exact le_min (hω' u) (Nat.cast_nonneg n)
        have hle := integral_mono_ae (hg_int_on n u (R s ω) (hω s))
          (integrable_rate_of_isAgProcess P hAg (hω s) u)
          ((hCBI.markov.ae_nonneg (hω s)).mono fun ω' hω' ↦ by
            dsimp only; rw [hg_eq n _ (hω' u)]; exact min_le_left _ _)
        rw [Real.norm_of_nonneg hnn]
        exact hle.trans_eq (integral_rate_eq_meanRate P hAg (hω s) u))
      (ae_restrict_of_ae <| (hCBI.markov.ae_nonneg hr₀).mono fun ω hω ↦ by
        rw [← integral_rate_eq_meanRate P hAg (hω s) u]
        simpa only [Measure.restrict_univ] using tendsto_setIntegral_trunc_min (hm_t u)
          ((hCBI.markov.ae_nonneg (hω s)).mono fun ω' hω' ↦ hω' u)
          (integrable_rate_of_isAgProcess P hAg (hω s) u) (A := univ) g hg_eq)
  have hlhs_tend := tendsto_setIntegral_trunc_min (hm_t (s + u))
    ((hCBI.markov.ae_nonneg hr₀).mono fun ω hω ↦ hω (s + u))
    (integrable_rate_of_isAgProcess P hAg hr₀ (s + u)) (A := A) g hg_eq
  exact tendsto_nhds_unique hrhs_tend (hlhs_tend.congr fun n ↦
    ((setIntegral_congr_ae (ℱ.le s A hA) ((hCBI.markov.markov_condExp hr₀ s u (g n)).mono
      fun _ hω _ ↦ hω.symm)).trans
      (setIntegral_condExp (ℱ.le s) (hg_int_on n (s + u) r₀ hr₀) hA)).symm)

/-- The discounted centered process $t \mapsto e^{-a t} (R(t) - \mathcal{E}_P(r_0, t))$ is a
true $(\mathcal{F}_t)$-martingale under $P_{r_0}$ for every canonical $\mathbb{A}_g$ process
($r_0 \ge 0$). -/
theorem martingale_exp_neg_mul_rate_sub_meanRate (P : AgParams) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hAg : IsAgProcess P ℱ Prob R) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    Martingale (fun (t : ℝ≥0) ω ↦ Real.exp (-P.a * (t : ℝ)) * (R t ω - P.meanRate r₀ (t : ℝ)))
      ℱ (Prob r₀) := by
  have hCBI := isAgProcess_iff.mp hAg
  let _ : IsProbabilityMeasure (Prob r₀) := hCBI.markov.isProbabilityMeasure hr₀
  refine ⟨fun t ↦ ((hCBI.markov.stronglyAdapted t).sub stronglyMeasurable_const).const_mul _, ?_⟩
  intro s t hst; obtain ⟨u, rfl⟩ := exists_add_of_le hst
  have h1 : (Prob r₀)[fun ω ↦ Real.exp (-P.a * ((s + u : ℝ≥0) : ℝ)) *
      (R (s + u) ω - P.meanRate r₀ ((s + u : ℝ≥0) : ℝ)) | ℱ s] =ᵐ[Prob r₀]
      Real.exp (-P.a * ((s + u : ℝ≥0) : ℝ)) •
        (Prob r₀)[fun ω ↦ R (s + u) ω - P.meanRate r₀ ((s + u : ℝ≥0) : ℝ) | ℱ s] := by
    simpa only [Pi.smul_def, smul_eq_mul] using condExp_smul (Real.exp (-P.a * ((s + u : ℝ≥0) : ℝ)))
      (fun ω ↦ R (s + u) ω - P.meanRate r₀ ((s + u : ℝ≥0) : ℝ)) (ℱ s)
  have h2 : (Prob r₀)[fun ω ↦ R (s + u) ω - P.meanRate r₀ ((s + u : ℝ≥0) : ℝ) | ℱ s] =ᵐ[Prob r₀]
      (Prob r₀)[R (s + u) | ℱ s] -
        (Prob r₀)[fun _ ↦ P.meanRate r₀ ((s + u : ℝ≥0) : ℝ) | ℱ s] :=
    condExp_sub (integrable_rate_of_isAgProcess P hAg hr₀ (s + u))
      (integrable_const (P.meanRate r₀ ((s + u : ℝ≥0) : ℝ))) (ℱ s)
  have h3 := condExp_const (μ := Prob r₀) (ℱ.le s) (P.meanRate r₀ ((s + u : ℝ≥0) : ℝ))
  filter_upwards [h1, h2, condExp_rate_add P hAg hr₀ s u] with ω hω₁ hω₂ hω₃
  simp only [Pi.sub_apply] at hω₂
  rw [hω₁, Pi.smul_apply, smul_eq_mul, hω₂, hω₃, h3, NNReal.coe_add,
    meanRate_add P r₀ (s : ℝ) (u : ℝ), P.meanRate_def (R s ω) (u : ℝ),
    P.meanRate_def (P.meanRate r₀ (s : ℝ)) (u : ℝ)]
  have hexp : Real.exp (-P.a * ((s : ℝ) + (u : ℝ))) * Real.exp (P.a * (u : ℝ)) =
      Real.exp (-P.a * (s : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-P.a * ((s : ℝ) + (u : ℝ))) *
        ((R s ω * Real.exp (P.a * (u : ℝ)) + P.b * ∫ x in (0 : ℝ)..(u : ℝ), Real.exp (P.a * x)) -
          (P.meanRate r₀ (s : ℝ) * Real.exp (P.a * (u : ℝ)) +
            P.b * ∫ x in (0 : ℝ)..(u : ℝ), Real.exp (P.a * x)))
      = (Real.exp (-P.a * ((s : ℝ) + (u : ℝ))) * Real.exp (P.a * (u : ℝ))) *
          (R s ω - P.meanRate r₀ (s : ℝ)) := by ring
    _ = Real.exp (-P.a * (s : ℝ)) * (R s ω - P.meanRate r₀ (s : ℝ)) := by rw [hexp]

end Papers.arxiv_2402_07503
