module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Márcia Lemos-Silva, Sandra Vaz, Delfim F.
   M. Torres, "Exact solution for a discrete-time SIR model", arXiv:2409.09157v1,
   https://arxiv.org/abs/2409.09157v1, DOI: https://doi.org/10.1016/j.apnum.2024.09.014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09157.LongTerm
public import Papers.arxiv_2409_09157.PriorModels

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Illustrative Examples and Asymptotic Consistency of the SIR Models

Formalization of Section 4 (`\label{sec4}`, "Illustrative examples", lines 683–745) of
Márcia Lemos-Silva, Sandra Vaz, and Delfim F. M. Torres, *Exact solution for a discrete-time SIR
model* (`arXiv:2409.09157v1`, `Lemos-Silva_Vaz_Torres-final.tex`).

Because Section 4 plots the closed-form autonomous continuous-time Gleissner trajectories alongside
the closed-form nonstandard finite-difference (NSFD) discrete-time trajectories for supercritical
($\mathcal{R}_0 > 1$) and subcritical ($\mathcal{R}_0 < 1$) parameter regimes, this module proves:
1. Long-term convergence of Gleissner's continuous-time solution as `t → ∞` in both regimes,
   first- and second-order integral/Euler–Maclaurin sandwich bounds for `limitingSusceptible`, and
   step-size consistency `limitingSusceptible b c h x₀ y₀ → x₀ * (1 + y₀ / x₀) ^ (b / (b - c))` as
   `h → 0⁺` when `reproductionNumber b c < 1`.
2. Supercritical (`b = 3 / 10`, `c = 1 / 10`), multi-recovery-rate (`c ∈ {1 / 20, 1 / 10, 1 / 5}`),
   and critical (`b = c = 3 / 10`) epidemic benchmarks on `h = 1 / 20`, `x₀ = 4 / 5`, `y₀ = 1 / 5`,
   `z₀ = 0`.
3. Subcritical continuous-time convergence to `(16 / 25, 0, 9 / 25)` and discrete-time convergence
   to `(α, 0, 1 - α)` for `b = 3 / 10`, `c = 3 / 5`, `h = 1 / 20`, `x₀ = 4 / 5`, `y₀ = 1 / 5`,
   `z₀ = 0`, with certified enclosure `6357 / 10000 < α ∧ α < 6363 / 10000`
   (`|α - 636 / 1000| < 5 / 10000` and `α < 16 / 25`).

## Main declarations

- `DiscreteSIR.tendsto_gleissner_equilibrium_of_one_lt_reproductionNumber`,
  `DiscreteSIR.tendsto_gleissner_equilibrium_of_reproductionNumber_lt_one`: long-term limits of
  Gleissner's continuous-time SIR trajectories for $\mathcal{R}_0 > 1$ and $\mathcal{R}_0 < 1$.
- `DiscreteSIR.exp_integral_bound_le_limitingSusceptible`,
  `DiscreteSIR.limitingSusceptible_le_exp_integral_bound`,
  `DiscreteSIR.tendsto_limitingSusceptible_gleissner_nhdsWithin_zero`,
  `DiscreteSIR.exp_midpoint_bound_le_limitingSusceptible`,
  `DiscreteSIR.limitingSusceptible_le_exp_trapezoid_bound`: integral sandwich bounds and `h → 0⁺`
  consistency of `limitingSusceptible`.
- `DiscreteSIR.supercritical_benchmark_continuous_and_discrete`,
  `DiscreteSIR.supercritical_recovery_sweep_tendsto_zero`,
  `DiscreteSIR.critical_benchmark_discrete`: supercritical and critical epidemic benchmarks.
- `DiscreteSIR.subcritical_benchmark_continuous`,
  `DiscreteSIR.subcritical_limitingSusceptible_bounds`,
  `DiscreteSIR.subcritical_limitingSusceptible_abs_sub_lt`,
  `DiscreteSIR.subcritical_benchmark_discrete`: subcritical disease-free benchmark and certified
  three-decimal enclosure `\alpha \approx 0.636`.

## Source correspondence

- Section 4 overview and step-size consistency (`\label{sec4}`, lines 683–697, 722–727):
  `DiscreteSIR.tendsto_gleissner_equilibrium_of_one_lt_reproductionNumber`,
  `DiscreteSIR.tendsto_gleissner_equilibrium_of_reproductionNumber_lt_one`,
  `DiscreteSIR.exp_integral_bound_le_limitingSusceptible`,
  `DiscreteSIR.limitingSusceptible_le_exp_integral_bound`,
  `DiscreteSIR.tendsto_limitingSusceptible_gleissner_nhdsWithin_zero`.
- Supercritical continuous-time and discrete-time example (`\label{Fig.1}`, lines 694–709):
  `DiscreteSIR.supercritical_benchmark_continuous_and_discrete`,
  `DiscreteSIR.critical_benchmark_discrete`.
- Supercritical multi-recovery-rate infected sweep (`\label{Fig.2}`, lines 711–720):
  `DiscreteSIR.supercritical_recovery_sweep_tendsto_zero`.
- Subcritical continuous-time and discrete-time example with `\alpha \approx 0.636`
  (`\label{Fig.3}`, lines 722–741): `DiscreteSIR.exp_midpoint_bound_le_limitingSusceptible`,
  `DiscreteSIR.limitingSusceptible_le_exp_trapezoid_bound`,
  `DiscreteSIR.subcritical_benchmark_continuous`,
  `DiscreteSIR.subcritical_limitingSusceptible_bounds`,
  `DiscreteSIR.subcritical_limitingSusceptible_abs_sub_lt`,
  `DiscreteSIR.subcritical_benchmark_discrete`.

-/

@[expose] public section

namespace Papers.arxiv_2409_09157.DiscreteSIR

/-! ### 1. Continuous-Time Gleissner Long-Term Convergence -/

private lemma tendsto_add_mul_exp_atTop {a p r t₀ : ℝ} (hp : 0 < p) (hr : 0 < r) :
    Filter.Tendsto (fun t ↦ a + p * Real.exp (r * (t - t₀))) Filter.atTop Filter.atTop := by
  have hsub : Filter.Tendsto (fun t : ℝ ↦ t - t₀) Filter.atTop Filter.atTop := by
    simpa [sub_eq_add_neg] using Filter.tendsto_atTop_add_const_right Filter.atTop (-t₀)
      Filter.tendsto_id
  have hexp := Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop hr hsub)
  exact Filter.tendsto_atTop_add_const_left Filter.atTop a (Filter.Tendsto.const_mul_atTop hp hexp)

private lemma tendsto_exp_neg_rate_nhds_zero {r : ℝ} (hr : r < 0) (t₀ : ℝ) :
    Filter.Tendsto (fun t ↦ Real.exp (r * (t - t₀))) Filter.atTop (nhds 0) := by
  have hsub : Filter.Tendsto (fun t : ℝ ↦ t - t₀) Filter.atTop Filter.atTop := by
    simpa [sub_eq_add_neg] using Filter.tendsto_atTop_add_const_right Filter.atTop (-t₀)
      Filter.tendsto_id
  have hlin := Filter.Tendsto.const_mul_atTop (neg_pos.2 hr) hsub
  exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).congr fun t ↦ by
    dsimp; congr 1; ring

/-- When `1 < reproductionNumber b c` and `0 < b`, `0 < c`, `0 < x₀`, `0 < y₀`, Gleissner's
closed-form continuous-time solution triple `(gleissnerSusceptible, gleissnerInfected,
gleissnerRemoved)` converges to the extinction equilibrium `(0, 0, x₀ + y₀ + z₀)` as `t → ∞`. -/
theorem tendsto_gleissner_equilibrium_of_one_lt_reproductionNumber {b c x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hR₀ : 1 < reproductionNumber b c)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (t₀ z₀ : ℝ) :
    Filter.Tendsto (fun t ↦ (gleissnerSusceptible b c t₀ x₀ y₀ t,
      gleissnerInfected b c t₀ x₀ y₀ t, gleissnerRemoved b c t₀ x₀ y₀ z₀ t))
      Filter.atTop (nhds (0, 0, x₀ + y₀ + z₀)) := by
  have hcb : c < b := (one_lt_reproductionNumber_iff hc).1 hR₀
  have hsub : 0 < b - c := sub_pos.2 hcb
  have hx : Filter.Tendsto (gleissnerSusceptible b c t₀ x₀ y₀) Filter.atTop (nhds 0) := by
    have hmul := ((tendsto_rpow_neg_atTop (div_pos hb hsub)).comp
      (tendsto_add_mul_exp_atTop (a := 1) (t₀ := t₀) (div_pos hy₀ hx₀) hsub)).const_mul
      (x₀ * (1 + y₀ / x₀) ^ (b / (b - c)))
    rw [mul_zero] at hmul
    exact hmul.congr fun t ↦ (gleissnerSusceptible_def b c t₀ x₀ y₀ t).symm
  have hz : Filter.Tendsto (gleissnerRemoved b c t₀ x₀ y₀ z₀)
      Filter.atTop (nhds (x₀ + y₀ + z₀)) := by
    have hterm := ((tendsto_rpow_neg_atTop (div_pos hc hsub)).comp
      (tendsto_add_mul_exp_atTop (a := x₀) (t₀ := t₀) hy₀ hsub)).const_mul
      ((x₀ + y₀) ^ (b / (b - c)))
    rw [mul_zero] at hterm
    have hlim := tendsto_const_nhds (x := x₀ + y₀ + z₀).sub hterm
    rw [sub_zero] at hlim
    exact hlim.congr fun t ↦ (gleissnerRemoved_def b c t₀ x₀ y₀ z₀ t).symm
  have hy : Filter.Tendsto (gleissnerInfected b c t₀ x₀ y₀) Filter.atTop (nhds 0) := by
    have hlim := (tendsto_const_nhds (x := x₀ + y₀ + z₀).sub hx).sub hz
    rw [show x₀ + y₀ + z₀ - 0 - (x₀ + y₀ + z₀) = 0 by ring] at hlim
    exact hlim.congr fun t ↦ by linarith [gleissner_sum_eq hcb.ne' hx₀ hy₀ t₀ z₀ t]
  exact hx.prodMk_nhds (hy.prodMk_nhds hz)

/-- When `reproductionNumber b c < 1` and `0 < c`, `0 < x₀`, `0 < y₀`, Gleissner's closed-form
continuous-time solution triple `(gleissnerSusceptible, gleissnerInfected, gleissnerRemoved)`
converges as `t → ∞` to the disease-free equilibrium
`(x₀ * (1 + y₀ / x₀) ^ (b / (b - c)), 0, (x₀ + y₀ + z₀) - x₀ * (1 + y₀ / x₀) ^ (b / (b - c)))`. -/
theorem tendsto_gleissner_equilibrium_of_reproductionNumber_lt_one {b c x₀ y₀ : ℝ}
    (hc : 0 < c) (hR₀ : reproductionNumber b c < 1)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (t₀ z₀ : ℝ) :
    Filter.Tendsto (fun t ↦ (gleissnerSusceptible b c t₀ x₀ y₀ t,
      gleissnerInfected b c t₀ x₀ y₀ t, gleissnerRemoved b c t₀ x₀ y₀ z₀ t)) Filter.atTop
      (nhds (x₀ * (1 + y₀ / x₀) ^ (b / (b - c)), 0,
             (x₀ + y₀ + z₀) - x₀ * (1 + y₀ / x₀) ^ (b / (b - c)))) := by
  have hbc : b < c := (reproductionNumber_lt_one_iff hc).1 hR₀
  have hexp := tendsto_exp_neg_rate_nhds_zero (sub_neg.2 hbc) t₀
  have hu : Filter.Tendsto (fun t ↦ 1 + y₀ / x₀ * Real.exp ((b - c) * (t - t₀)))
      Filter.atTop (nhds 1) := by simpa using tendsto_const_nhds.add (hexp.const_mul (y₀ / x₀))
  have hpow : Filter.Tendsto
      (fun t ↦ (1 + y₀ / x₀ * Real.exp ((b - c) * (t - t₀))) ^ (-(b / (b - c))))
      Filter.atTop (nhds 1) := by
    have h := (Real.continuousAt_rpow_const 1 (-(b / (b - c))) (Or.inl one_ne_zero)).tendsto.comp hu
    rwa [Real.one_rpow] at h
  have hx : Filter.Tendsto (gleissnerSusceptible b c t₀ x₀ y₀) Filter.atTop
      (nhds (x₀ * (1 + y₀ / x₀) ^ (b / (b - c)))) := by
    have hmul := hpow.const_mul (x₀ * (1 + y₀ / x₀) ^ (b / (b - c)))
    rw [mul_one] at hmul; exact hmul.congr fun t ↦ (gleissnerSusceptible_def b c t₀ x₀ y₀ t).symm
  have hy : Filter.Tendsto (gleissnerInfected b c t₀ x₀ y₀) Filter.atTop (nhds 0) := by
    have hmul := (hpow.const_mul (y₀ * (1 + y₀ / x₀) ^ (b / (b - c)))).mul hexp
    simp only [mul_one, mul_zero] at hmul
    exact hmul.congr fun t ↦ (gleissnerInfected_def b c t₀ x₀ y₀ t).symm
  have hz : Filter.Tendsto (gleissnerRemoved b c t₀ x₀ y₀ z₀) Filter.atTop
      (nhds ((x₀ + y₀ + z₀) - x₀ * (1 + y₀ / x₀) ^ (b / (b - c)))) := by
    have hlim := (tendsto_const_nhds (x := x₀ + y₀ + z₀).sub hx).sub hy
    rw [sub_zero] at hlim
    exact hlim.congr fun t ↦ by linarith [gleissner_sum_eq hbc.ne hx₀ hy₀ t₀ z₀ t]
  exact hx.prodMk_nhds (hy.prodMk_nhds hz)

/-! ### 2. Integral Sandwich Bounds and `h → 0⁺` Consistency of `limitingSusceptible` -/

private lemma le_of_hasDerivAt_nonneg_Icc {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ g' x) :
    g a ≤ g b :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ hnn x (interior_subset hx))
    (Set.left_mem_Icc.2 hab) (Set.right_mem_Icc.2 hab) hab

private noncomputable def logKernel (bh κ L u : ℝ) : ℝ :=
  bh / (1 + κ * Real.exp (u * L))

private noncomputable def logKernelAntideriv (bh κ L u : ℝ) : ℝ :=
  -(bh / L) * Real.log (1 + κ⁻¹ * Real.exp (-L * u))

private noncomputable def logKernelDeriv (bh κ L u : ℝ) : ℝ :=
  -(bh * L) * (κ * Real.exp (u * L)) / (1 + κ * Real.exp (u * L)) ^ 2

private lemma logKernel_pos {bh κ : ℝ} (hbh : 0 < bh) (hκ : 0 < κ) (L u : ℝ) :
    0 < logKernel bh κ L u := by
  dsimp [logKernel]; positivity

private lemma antitone_logKernel {bh κ L : ℝ} (hbh : 0 ≤ bh) (hκ : 0 ≤ κ) (hL : 0 ≤ L) :
    Antitone (logKernel bh κ L) := fun _ _ hu ↦
  div_le_div_of_nonneg_left hbh (by positivity)
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hu hL)) hκ) 1)

private lemma hasDerivAt_logKernelAntideriv {bh κ L : ℝ} (hκ : 0 < κ) (hL : L ≠ 0) (u : ℝ) :
    HasDerivAt (logKernelAntideriv bh κ L) (logKernel bh κ L u) u := by
  have hd_exp : HasDerivAt (fun s ↦ Real.exp (-L * s)) (-L * Real.exp (-L * u)) u := by
    simpa [mul_comm] using (((hasDerivAt_id u).const_mul (-L)).congr_deriv (mul_one (-L))).exp
  have hd_in : HasDerivAt (fun s ↦ 1 + κ⁻¹ * Real.exp (-L * s))
      (κ⁻¹ * (-L * Real.exp (-L * u))) u := by simpa using (hd_exp.const_mul κ⁻¹).const_add 1
  have hin_pos : 0 < 1 + κ⁻¹ * Real.exp (-L * u) := by positivity
  refine ((hd_in.log hin_pos.ne').const_mul (-(bh / L)) :
    HasDerivAt (logKernelAntideriv bh κ L) _ u).congr_deriv ?_
  dsimp [logKernel]
  rw [show Real.exp (-L * u) = (Real.exp (u * L))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
  have hE_pos : 0 < Real.exp (u * L) := Real.exp_pos _
  have hden1 : 0 < 1 + κ * Real.exp (u * L) := by positivity
  have hden2 : 0 < 1 + κ⁻¹ * (Real.exp (u * L))⁻¹ := by positivity
  field_simp [hκ.ne', hL, hE_pos.ne', hden1.ne', hden2.ne']; ring

private lemma logKernelAntideriv_neg {bh κ L : ℝ} (hbh : 0 < bh) (hκ : 0 < κ) (hL : 0 < L)
    (u : ℝ) : logKernelAntideriv bh κ L u < 0 := by
  dsimp [logKernelAntideriv]
  have hlog : 0 < Real.log (1 + κ⁻¹ * Real.exp (-L * u)) :=
    Real.log_pos (by linarith [mul_pos (inv_pos.2 hκ) (Real.exp_pos (-L * u))])
  nlinarith [div_pos hbh hL]

private lemma logKernel_step_bounds {bh κ L : ℝ} (hbh : 0 < bh) (hκ : 0 < κ) (hL : 0 < L)
    (a : ℝ) :
    logKernel bh κ L (a + 1) ≤ logKernelAntideriv bh κ L (a + 1) - logKernelAntideriv bh κ L a ∧
      logKernelAntideriv bh κ L (a + 1) - logKernelAntideriv bh κ L a ≤ logKernel bh κ L a := by
  have hanti := antitone_logKernel hbh.le hκ.le hL.le
  have hab : a ≤ a + 1 := by linarith
  refine ⟨?_, ?_⟩
  · linarith [le_of_hasDerivAt_nonneg_Icc hab
      (g := fun u ↦ logKernelAntideriv bh κ L u - u * logKernel bh κ L (a + 1))
      (g' := fun u ↦ logKernel bh κ L u - logKernel bh κ L (a + 1))
      (fun u _ ↦ (hasDerivAt_logKernelAntideriv hκ hL.ne' u).sub
        ((hasDerivAt_id u).mul_const _ |>.congr_deriv (by ring)))
      (fun u hu ↦ sub_nonneg.2 (hanti hu.2))]
  · linarith [le_of_hasDerivAt_nonneg_Icc hab
      (g := fun u ↦ u * logKernel bh κ L a - logKernelAntideriv bh κ L u)
      (g' := fun u ↦ logKernel bh κ L a - logKernel bh κ L u)
      (fun u _ ↦ ((hasDerivAt_id u).mul_const _ |>.congr_deriv (by ring)).sub
        (hasDerivAt_logKernelAntideriv hκ hL.ne' u))
      (fun u hu ↦ sub_nonneg.2 (hanti hu.1))]

private lemma exactSusceptible_eq_mul_exp_neg_sum_log {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (n : ℕ) :
    exactSusceptible b c h x₀ y₀ n = x₀ * Real.exp (-(∑ k ∈ Finset.range n,
      Real.log (1 + logKernel (b * h) (susceptibleRatio x₀ y₀)
        (Real.log (stepRateRatio b c h)) k))) := by
  rw [exactSusceptible_eq_prod_inv_one_add hb hc hh hx₀ hy₀ n, ← Finset.sum_neg_distrib,
    Real.exp_sum]
  congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hκ : 0 < susceptibleRatio x₀ y₀ := susceptibleRatio_pos hx₀ hy₀
  have hξ : 0 < stepRateRatio b c h := stepRateRatio_pos hb hc hh
  have hbh : 0 < b * h := mul_pos hb hh
  dsimp [logKernel]; rw [Real.exp_nat_mul, Real.exp_log hξ]
  rw [Real.exp_neg, Real.exp_log (by positivity), one_div]

private lemma log_one_add_bounds {u : ℝ} (hu : 0 ≤ u) :
    u / (1 + u) ≤ Real.log (1 + u) ∧ Real.log (1 + u) ≤ u := by
  have h1u : 0 < 1 + u := by linarith
  refine ⟨?_, by linarith [Real.log_le_sub_one_of_pos h1u]⟩
  have h := Real.one_sub_inv_le_log_of_pos h1u
  rwa [show 1 - (1 + u)⁻¹ = u / (1 + u) by field_simp [h1u.ne']; ring] at h

private lemma tendsto_logKernelAntideriv_atTop_zero (bh κ : ℝ) {L : ℝ} (hL : 0 < L) :
    Filter.Tendsto (fun n : ℕ ↦ logKernelAntideriv bh κ L n) Filter.atTop (nhds 0) := by
  have hexp : Filter.Tendsto (fun u : ℝ ↦ Real.exp (-L * u)) Filter.atTop (nhds 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.Tendsto.const_mul_atTop hL Filter.tendsto_id)).congr fun u ↦ by dsimp; congr 1; ring
  have hin : Filter.Tendsto (fun u : ℝ ↦ 1 + κ⁻¹ * Real.exp (-L * u)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (hexp.const_mul κ⁻¹)
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hin
  rw [Real.log_one] at hlog
  have hreal : Filter.Tendsto (logKernelAntideriv bh κ L) Filter.atTop (nhds 0) := by
    have h := hlog.const_mul (-(bh / L)); rwa [mul_zero] at h
  exact hreal.comp tendsto_natCast_atTop_atTop

private lemma sum_log_one_add_logKernel_le_shift {bh κ : ℝ} (hbh : 0 < bh) (hκ : 0 < κ)
    (L : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, Real.log (1 + logKernel bh κ L k)) ≤
      logKernel bh κ L 0 + ∑ k ∈ Finset.range n, logKernel bh κ L ((k : ℝ) + 1) := by
  have h1 : (∑ k ∈ Finset.range n, Real.log (1 + logKernel bh κ L k)) ≤
      ∑ k ∈ Finset.range (n + 1), logKernel bh κ L k := by
    rw [Finset.sum_range_succ]
    linarith [Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦
      (log_one_add_bounds (logKernel_pos hbh hκ L k).le).2, logKernel_pos hbh hκ L n]
  rw [Finset.sum_range_succ'] at h1
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at h1; linarith

private lemma div_one_add_le_sum_log_logKernel {bh κ L : ℝ} (hbh : 0 < bh) (hκ : 0 < κ)
    (hL : 0 < L) {A : ℝ} (n : ℕ) (hA : A ≤ ∑ k ∈ Finset.range n, logKernel bh κ L k) :
    A / (1 + logKernel bh κ L 0) ≤ ∑ k ∈ Finset.range n, Real.log (1 + logKernel bh κ L k) := by
  have h1f0_pos : 0 < 1 + logKernel bh κ L 0 := by linarith [logKernel_pos hbh hκ L 0]
  have hdiv : A / (1 + logKernel bh κ L 0) ≤
      ∑ k ∈ Finset.range n, logKernel bh κ L k / (1 + logKernel bh κ L 0) := by
    rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hA h1f0_pos.le
  refine hdiv.trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have hfk_pos : 0 < logKernel bh κ L k := logKernel_pos hbh hκ L k
  have hfk_le := antitone_logKernel hbh.le hκ.le hL.le (Nat.cast_nonneg k)
  exact (div_le_div_of_nonneg_left hfk_pos.le (by linarith) (by linarith)).trans
    (log_one_add_bounds hfk_pos.le).1

private lemma exp_le_limitingSusceptible_of_shift_sum_le {b c h x₀ y₀ B : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hB : ∀ n : ℕ, logKernel (b * h) (susceptibleRatio x₀ y₀) (Real.log (stepRateRatio b c h)) 0 +
      (∑ k ∈ Finset.range n, logKernel (b * h) (susceptibleRatio x₀ y₀)
        (Real.log (stepRateRatio b c h)) ((k : ℝ) + 1)) ≤ B) :
    x₀ * Real.exp (-B) ≤ limitingSusceptible b c h x₀ y₀ := by
  refine le_csInf (Set.range_nonempty _) fun _ ⟨n, h_eq⟩ ↦ h_eq ▸ ?_
  rw [exactSusceptible_eq_mul_exp_neg_sum_log hb hc hh hx₀ hy₀ n]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
    ((sum_log_one_add_logKernel_le_shift (mul_pos hb hh) (susceptibleRatio_pos hx₀ hy₀) _ n).trans
      (hB n)))) hx₀.le

private lemma limitingSusceptible_le_exp_of_tendsto {b c h x₀ y₀ A_lim : ℝ} {A : ℕ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hR₀ : reproductionNumber b c < 1)
    (hA : ∀ n : ℕ, A n ≤ ∑ k ∈ Finset.range n,
      logKernel (b * h) (susceptibleRatio x₀ y₀) (Real.log (stepRateRatio b c h)) k)
    (htend : Filter.Tendsto A Filter.atTop (nhds A_lim)) :
    limitingSusceptible b c h x₀ y₀ ≤
      x₀ * Real.exp (-(A_lim / (1 + b * h / (1 + susceptibleRatio x₀ y₀)))) := by
  set κ := susceptibleRatio x₀ y₀
  set L := Real.log (stepRateRatio b c h)
  have hL := Real.log_pos ((one_lt_stepRateRatio_iff_reproductionNumber_lt_one hb hc hh).2 hR₀)
  set f := logKernel (b * h) κ L
  have hf0_eq : f 0 = b * h / (1 + κ) := by dsimp [f, logKernel]; simp
  have hbound : ∀ n : ℕ, limitingSusceptible b c h x₀ y₀ ≤
      x₀ * Real.exp (-(A n / (1 + f 0))) := fun n ↦ by
    refine (limitingSusceptible_le_exactSusceptible hb hc hh hx₀ hy₀ n).trans ?_
    rw [exactSusceptible_eq_mul_exp_neg_sum_log hb hc hh hx₀ hy₀ n]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
      (div_one_add_le_sum_log_logKernel (mul_pos hb hh) (susceptibleRatio_pos hx₀ hy₀) hL n
        (hA n)))) hx₀.le
  have hlim : Filter.Tendsto (fun n : ℕ ↦ x₀ * Real.exp (-(A n / (1 + f 0)))) Filter.atTop
      (nhds (x₀ * Real.exp (-(A_lim / (1 + b * h / (1 + κ)))))) := by
    rw [← hf0_eq]
    exact ((Real.continuous_exp.tendsto _).comp (htend.div_const (1 + f 0)).neg).const_mul x₀
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hbound

/-- First-order integral lower bound on `limitingSusceptible b c h x₀ y₀` in the subcritical regime
`reproductionNumber b c < 1`. -/
theorem exp_integral_bound_le_limitingSusceptible {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hR₀ : reproductionNumber b c < 1) :
    x₀ * Real.exp (-(b * h / (1 + susceptibleRatio x₀ y₀) +
      b * h / Real.log (stepRateRatio b c h) * Real.log (1 + (susceptibleRatio x₀ y₀)⁻¹))) ≤
      limitingSusceptible b c h x₀ y₀ := by
  set κ := susceptibleRatio x₀ y₀
  set L := Real.log (stepRateRatio b c h)
  have hbh : 0 < b * h := mul_pos hb hh
  have hκ : 0 < κ := susceptibleRatio_pos hx₀ hy₀
  have hL := Real.log_pos ((one_lt_stepRateRatio_iff_reproductionNumber_lt_one hb hc hh).2 hR₀)
  refine exp_le_limitingSusceptible_of_shift_sum_le hb hc hh hx₀ hy₀ fun n ↦ ?_
  set G := logKernelAntideriv (b * h) κ L
  have hstep : (∑ k ∈ Finset.range n, logKernel (b * h) κ L ((k : ℝ) + 1)) ≤ G n - G 0 := by
    calc
      (∑ k ∈ Finset.range n, logKernel (b * h) κ L ((k : ℝ) + 1)) ≤
          ∑ k ∈ Finset.range n, (G ((k : ℝ) + 1) - G k) :=
        Finset.sum_le_sum fun k _ ↦ (logKernel_step_bounds hbh hκ hL k).1
      _ = G n - G 0 := by simpa using Finset.sum_range_sub (fun k : ℕ ↦ G k) n
  have hGn : G n < 0 := logKernelAntideriv_neg hbh hκ hL n
  have hG0 : -G 0 = b * h / L * Real.log (1 + κ⁻¹) := by dsimp [G, logKernelAntideriv]; simp
  have hf0 : logKernel (b * h) κ L 0 = b * h / (1 + κ) := by dsimp [logKernel]; simp
  linarith

/-- First-order integral upper bound on `limitingSusceptible b c h x₀ y₀` in the subcritical regime
`reproductionNumber b c < 1`. -/
theorem limitingSusceptible_le_exp_integral_bound {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hR₀ : reproductionNumber b c < 1) :
    limitingSusceptible b c h x₀ y₀ ≤
      x₀ * Real.exp (-((b * h / Real.log (stepRateRatio b c h) *
        Real.log (1 + (susceptibleRatio x₀ y₀)⁻¹)) /
        (1 + b * h / (1 + susceptibleRatio x₀ y₀)))) := by
  set κ := susceptibleRatio x₀ y₀
  set L := Real.log (stepRateRatio b c h)
  have hL := Real.log_pos ((one_lt_stepRateRatio_iff_reproductionNumber_lt_one hb hc hh).2 hR₀)
  set G := logKernelAntideriv (b * h) κ L
  refine limitingSusceptible_le_exp_of_tendsto (A := fun n ↦ G n - G 0) hb hc hh hx₀ hy₀ hR₀
    (fun n ↦ ?_) ?_
  · calc
      G n - G 0 = ∑ k ∈ Finset.range n, (G ((k : ℝ) + 1) - G k) := by
        simpa using (Finset.sum_range_sub (fun k : ℕ ↦ G k) n).symm
      _ ≤ ∑ k ∈ Finset.range n, logKernel (b * h) κ L k :=
        Finset.sum_le_sum fun k _ ↦
          (logKernel_step_bounds (mul_pos hb hh) (susceptibleRatio_pos hx₀ hy₀) hL k).2
  · rw [show b * h / L * Real.log (1 + κ⁻¹) = 0 - G 0 by dsimp [G, logKernelAntideriv]; simp]
    exact (tendsto_logKernelAntideriv_atTop_zero (b * h) κ hL).sub tendsto_const_nhds

/-- Asymptotic step-size consistency in the subcritical regime `reproductionNumber b c < 1`: as
`h → 0` through positive step sizes, the discrete-time final susceptible population
`limitingSusceptible b c h x₀ y₀` converges to Gleissner's continuous-time final susceptible
population `x₀ * (1 + y₀ / x₀) ^ (b / (b - c))`. -/
theorem tendsto_limitingSusceptible_gleissner_nhdsWithin_zero {b c x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hR₀ : reproductionNumber b c < 1)
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    Filter.Tendsto (fun h ↦ limitingSusceptible b c h x₀ y₀)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (x₀ * (1 + y₀ / x₀) ^ (b / (b - c)))) := by
  have hbc : b < c := (reproductionNumber_lt_one_iff hc).1 hR₀
  have hcb_ne : c - b ≠ 0 := (sub_pos.2 hbc).ne'
  set κ := susceptibleRatio x₀ y₀
  have hκ_inv : 1 + κ⁻¹ = 1 + y₀ / x₀ := by
    dsimp only [κ]; rw [susceptibleRatio_def, inv_div]
  have hd_c : HasDerivAt (fun h : ℝ ↦ Real.log (1 + c * h)) c 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul c).const_add 1).log (by norm_num)
  have hd_b : HasDerivAt (fun h : ℝ ↦ Real.log (1 + b * h)) b 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul b).const_add 1).log (by norm_num)
  have hlog_div : Filter.Tendsto (fun h : ℝ ↦ Real.log (stepRateRatio b c h) / h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (c - b)) := by
    refine ((hd_c.sub hd_b).tendsto_slope_zero.mono_left
      (nhdsWithin_mono 0 fun h (hh : h ∈ Set.Ioi (0 : ℝ)) ↦ hh.ne')).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hch : 0 < 1 + c * h := by positivity
    have hbh : 0 < 1 + b * h := by positivity
    rw [stepRateRatio_def, Real.log_div hch.ne' hbh.ne']
    simp [div_eq_inv_mul]
  have hratio : Filter.Tendsto (fun h : ℝ ↦ b * h / Real.log (stepRateRatio b c h))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (b / (c - b))) := by
    refine ((hlog_div.inv₀ hcb_ne).const_mul b).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    rw [inv_div, mul_div_assoc]
  have hbh_zero : Filter.Tendsto (fun h : ℝ ↦ b * h / (1 + κ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : Continuous (fun h : ℝ ↦ b * h / (1 + κ)) :=
      (continuous_const.mul continuous_id).div_const _
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  set targetExp := -(b / (c - b) * Real.log (1 + κ⁻¹))
  have htarget_eq : x₀ * Real.exp targetExp = x₀ * (1 + y₀ / x₀) ^ (b / (b - c)) := by
    have hpos : 0 < 1 + y₀ / x₀ := by positivity
    rw [Real.rpow_def_of_pos hpos]
    congr 2; dsimp [targetExp]
    have hneg : -(b / (c - b)) = b / (b - c) := by rw [← neg_sub b c, div_neg, neg_neg]
    rw [hκ_inv, neg_mul_eq_neg_mul, hneg, mul_comm]
  have harg_lo : Filter.Tendsto
      (fun h : ℝ ↦ -(b * h / (1 + κ) +
        b * h / Real.log (stepRateRatio b c h) * Real.log (1 + κ⁻¹)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds targetExp) := by
    simpa [targetExp] using (hbh_zero.add (hratio.mul_const (Real.log (1 + κ⁻¹)))).neg
  have hden : Filter.Tendsto (fun h : ℝ ↦ 1 + b * h / (1 + κ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by simpa using tendsto_const_nhds.add hbh_zero
  have harg_hi : Filter.Tendsto
      (fun h : ℝ ↦ -((b * h / Real.log (stepRateRatio b c h) *
        Real.log (1 + κ⁻¹)) / (1 + b * h / (1 + κ))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds targetExp) := by
    simpa [targetExp] using ((hratio.mul_const (Real.log (1 + κ⁻¹))).div hden one_ne_zero).neg
  rw [← htarget_eq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (((Real.continuous_exp.tendsto _).comp harg_lo).const_mul x₀)
    (((Real.continuous_exp.tendsto _).comp harg_hi).const_mul x₀) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact exp_integral_bound_le_limitingSusceptible hb hc hh hx₀ hy₀ hR₀
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact limitingSusceptible_le_exp_integral_bound hb hc hh hx₀ hy₀ hR₀

/-! ### 3. Second-Order Euler–Maclaurin Bounds for `y₀ ≤ x₀` -/

private lemma hasDerivAt_comp_add {g g' : ℝ → ℝ} (hg : ∀ u, HasDerivAt g (g' u) u) (a s : ℝ) :
    HasDerivAt (fun r ↦ g (a + r)) (g' (a + s)) s :=
  ((hg (a + s)).comp s ((hasDerivAt_id s).const_add a)).congr_deriv (by ring)

private lemma hasDerivAt_comp_sub {g g' : ℝ → ℝ} (hg : ∀ u, HasDerivAt g (g' u) u) (a s : ℝ) :
    HasDerivAt (fun r ↦ g (a - r)) (-g' (a - s)) s :=
  ((hg (a - s)).comp s ((hasDerivAt_const s a).sub (hasDerivAt_id s))).congr_deriv (by ring)

private lemma hasDerivAt_sq_div_two (s : ℝ) : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) s s :=
  ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by norm_num)

private lemma hasDerivAt_logKernel {bh κ L : ℝ} (hκ : 0 < κ) (u : ℝ) :
    HasDerivAt (logKernel bh κ L) (logKernelDeriv bh κ L u) u := by
  have hd_lin : HasDerivAt (fun s ↦ s * L) L u := by simpa using (hasDerivAt_id u).mul_const L
  have hd_den : HasDerivAt (fun s ↦ 1 + κ * Real.exp (s * L))
      (κ * (Real.exp (u * L) * L)) u := by simpa using (hd_lin.exp.const_mul κ).const_add 1
  have hden_pos : 0 < 1 + κ * Real.exp (u * L) := by positivity
  rw [show logKernel bh κ L = fun s ↦ bh * (1 + κ * Real.exp (s * L))⁻¹ by
    ext s; exact div_eq_mul_inv _ _]
  exact ((hd_den.inv hden_pos.ne').const_mul bh).congr_deriv (by dsimp [logKernelDeriv]; ring)

private lemma monotoneOn_logKernelDeriv_Ici {bh κ L : ℝ}
    (hbh : 0 < bh) (hκ : 1 ≤ κ) (hL : 0 < L) :
    MonotoneOn (logKernelDeriv bh κ L) (Set.Ici 0) := by
  intro u₁ hu₁ u₂ _ hu
  set w₁ := κ * Real.exp (u₁ * L)
  set w₂ := κ * Real.exp (u₂ * L)
  have hw₁_ge : 1 ≤ w₁ := by
    nlinarith [Real.one_le_exp (mul_nonneg hu₁ hL.le)]
  have hw_le : w₁ ≤ w₂ :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hu hL.le))
      (zero_le_one.trans hκ)
  have hfrac : w₂ / (1 + w₂) ^ 2 ≤ w₁ / (1 + w₁) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hw_le) (show 0 ≤ w₁ * w₂ - 1 by nlinarith)]
  have hmul := mul_le_mul_of_nonpos_left hfrac (neg_nonpos.2 (mul_pos hbh hL).le)
  rwa [← mul_div_assoc, ← mul_div_assoc] at hmul

private lemma logKernelDeriv_le_of_le {bh κ L u₁ u₂ : ℝ}
    (hbh : 0 < bh) (hκ : 1 ≤ κ) (hL : 0 < L) (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₂) :
    logKernelDeriv bh κ L u₁ ≤ logKernelDeriv bh κ L u₂ :=
  monotoneOn_logKernelDeriv_Ici hbh hκ hL (Set.mem_Ici.2 hu₁) (Set.mem_Ici.2 (hu₁.trans hu)) hu

private lemma logKernel_trapezoid_step {bh κ L : ℝ}
    (hbh : 0 < bh) (hκ : 1 ≤ κ) (hL : 0 < L) {a : ℝ} (ha : 0 ≤ a) :
    logKernelAntideriv bh κ L (a + 1) - logKernelAntideriv bh κ L a ≤
      (logKernel bh κ L a + logKernel bh κ L (a + 1)) / 2 := by
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ
  have hd_f := hasDerivAt_logKernel (bh := bh) (L := L) hκ_pos
  have hd_G := hasDerivAt_logKernelAntideriv (bh := bh) hκ_pos hL.ne'
  have hsec : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      logKernel bh κ L (a + t) + logKernel bh κ L (a + 1 - t) ≤
        logKernel bh κ L a + logKernel bh κ L (a + 1) := fun t ht ↦ by
    have h := le_of_hasDerivAt_nonneg_Icc ht.1
      (g := fun s ↦ -(logKernel bh κ L (a + s) + logKernel bh κ L (a + 1 - s)))
      (g' := fun s ↦ logKernelDeriv bh κ L (a + 1 - s) - logKernelDeriv bh κ L (a + s))
      (fun s _ ↦ ((hasDerivAt_comp_add hd_f a s).add
        (hasDerivAt_comp_sub hd_f (a + 1) s)).neg.congr_deriv (by ring))
      (fun s hs ↦ sub_nonneg.2 (logKernelDeriv_le_of_le hbh hκ hL (by linarith [hs.1])
        (by linarith [hs.2, ht.2])))
    rw [add_zero, sub_zero] at h; linarith
  have hint := le_of_hasDerivAt_nonneg_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (g := fun t ↦ t * (logKernel bh κ L a + logKernel bh κ L (a + 1)) -
      logKernelAntideriv bh κ L (a + t) + logKernelAntideriv bh κ L (a + 1 - t))
    (g' := fun t ↦ logKernel bh κ L a + logKernel bh κ L (a + 1) -
      logKernel bh κ L (a + t) - logKernel bh κ L (a + 1 - t))
    (fun t _ ↦ by
      have hd0 : HasDerivAt (fun r ↦ r * (logKernel bh κ L a + logKernel bh κ L (a + 1)))
          (logKernel bh κ L a + logKernel bh κ L (a + 1)) t := by
        simpa using (hasDerivAt_id t).mul_const _
      exact ((hd0.sub (hasDerivAt_comp_add hd_G a t)).add
        (hasDerivAt_comp_sub hd_G (a + 1) t)).congr_deriv (by ring))
    (fun t ht ↦ by linarith [hsec t ht])
  rw [show a + 1 - (1 / 2 : ℝ) = a + 1 / 2 by ring, add_zero, sub_zero] at hint
  linarith

private lemma logKernel_midpoint_step {bh κ L : ℝ}
    (hbh : 0 < bh) (hκ : 1 ≤ κ) (hL : 0 < L) {a : ℝ} (ha : 1 / 2 ≤ a) :
    logKernel bh κ L a ≤
      logKernelAntideriv bh κ L (a + 1 / 2) - logKernelAntideriv bh κ L (a - 1 / 2) := by
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ
  have hd_f := hasDerivAt_logKernel (bh := bh) (L := L) hκ_pos
  have hd_G := hasDerivAt_logKernelAntideriv (bh := bh) hκ_pos hL.ne'
  have hmid : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      2 * logKernel bh κ L a ≤ logKernel bh κ L (a + t) + logKernel bh κ L (a - t) := fun t ht ↦ by
    have h := le_of_hasDerivAt_nonneg_Icc ht.1
      (g := fun s ↦ logKernel bh κ L (a + s) + logKernel bh κ L (a - s))
      (g' := fun s ↦ logKernelDeriv bh κ L (a + s) - logKernelDeriv bh κ L (a - s))
      (fun s _ ↦ ((hasDerivAt_comp_add hd_f a s).add
        (hasDerivAt_comp_sub hd_f a s)).congr_deriv (by ring))
      (fun s hs ↦ sub_nonneg.2 (logKernelDeriv_le_of_le hbh hκ hL (by linarith [hs.2, ht.2])
        (by linarith [hs.1])))
    rw [add_zero, sub_zero] at h; linarith
  have hint := le_of_hasDerivAt_nonneg_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (g := fun t ↦ logKernelAntideriv bh κ L (a + t) - logKernelAntideriv bh κ L (a - t) -
      2 * t * logKernel bh κ L a)
    (g' := fun t ↦ logKernel bh κ L (a + t) + logKernel bh κ L (a - t) - 2 * logKernel bh κ L a)
    (fun t _ ↦ by
      have hd0 : HasDerivAt (fun r ↦ 2 * r * logKernel bh κ L a) (2 * logKernel bh κ L a) t := by
        simpa [mul_assoc] using ((hasDerivAt_id t).const_mul 2).mul_const _
      exact (((hasDerivAt_comp_add hd_G a t).sub (hasDerivAt_comp_sub hd_G a t)).sub
        hd0).congr_deriv (by ring))
    (fun t ht ↦ by linarith [hmid t ht])
  rw [add_zero, sub_zero] at hint; linarith

private lemma logKernel_half_tangent_le {bh κ L : ℝ}
    (hbh : 0 < bh) (hκ : 1 ≤ κ) (hL : 0 < L) :
    logKernel bh κ L 0 / 2 + logKernelDeriv bh κ L 0 / 8 ≤
      logKernelAntideriv bh κ L (1 / 2) - logKernelAntideriv bh κ L 0 := by
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ
  have htan : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      logKernel bh κ L 0 + logKernelDeriv bh κ L 0 * t ≤ logKernel bh κ L t := fun t ht ↦ by
    linarith [le_of_hasDerivAt_nonneg_Icc ht.1
      (g := fun s ↦ logKernel bh κ L s - logKernelDeriv bh κ L 0 * s)
      (g' := fun s ↦ logKernelDeriv bh κ L s - logKernelDeriv bh κ L 0)
      (fun s _ ↦ (hasDerivAt_logKernel hκ_pos s).sub
        ((hasDerivAt_id s).const_mul _ |>.congr_deriv (by ring)))
      (fun s hs ↦ sub_nonneg.2 (logKernelDeriv_le_of_le hbh hκ hL le_rfl hs.1))]
  linarith [le_of_hasDerivAt_nonneg_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (g := fun t ↦ logKernelAntideriv bh κ L t - logKernel bh κ L 0 * t -
      logKernelDeriv bh κ L 0 * (t ^ 2 / 2))
    (g' := fun t ↦ logKernel bh κ L t - logKernel bh κ L 0 - logKernelDeriv bh κ L 0 * t)
    (fun t _ ↦ by
      have hd1 : HasDerivAt (fun r ↦ logKernel bh κ L 0 * r) (logKernel bh κ L 0) t := by
        simpa using (hasDerivAt_id t).const_mul _
      exact (((hasDerivAt_logKernelAntideriv hκ_pos hL.ne' t).sub hd1).sub
        ((hasDerivAt_sq_div_two t).const_mul _)).congr_deriv (by ring))
    (fun t ht ↦ by linarith [htan t ht])]

/-- Second-order midpoint/tangent lower bound on `limitingSusceptible b c h x₀ y₀` when
`reproductionNumber b c < 1` and `y₀ ≤ x₀`. -/
theorem exp_midpoint_bound_le_limitingSusceptible {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hyx : y₀ ≤ x₀)
    (hR₀ : reproductionNumber b c < 1) :
    x₀ * Real.exp (-(b * h / (2 * (1 + susceptibleRatio x₀ y₀)) +
      b * h / Real.log (stepRateRatio b c h) * Real.log (1 + (susceptibleRatio x₀ y₀)⁻¹) +
      b * h * Real.log (stepRateRatio b c h) * susceptibleRatio x₀ y₀ /
        (8 * (1 + susceptibleRatio x₀ y₀) ^ 2))) ≤
      limitingSusceptible b c h x₀ y₀ := by
  set κ := susceptibleRatio x₀ y₀
  set L := Real.log (stepRateRatio b c h)
  have hbh : 0 < b * h := mul_pos hb hh
  have hκ_pos : 0 < κ := susceptibleRatio_pos hx₀ hy₀
  have hκ_ge : 1 ≤ κ := by dsimp only [κ]; rw [susceptibleRatio_def]; exact (one_le_div hy₀).2 hyx
  have hL : 0 < L :=
    Real.log_pos ((one_lt_stepRateRatio_iff_reproductionNumber_lt_one hb hc hh).2 hR₀)
  refine exp_le_limitingSusceptible_of_shift_sum_le hb hc hh hx₀ hy₀ fun n ↦ ?_
  set f := logKernel (b * h) κ L
  set f' := logKernelDeriv (b * h) κ L
  set G := logKernelAntideriv (b * h) κ L
  have hmid_sum : (∑ k ∈ Finset.range n, f ((k : ℝ) + 1)) ≤ G ((n : ℝ) + 1 / 2) - G (1 / 2) := by
    calc
      (∑ k ∈ Finset.range n, f ((k : ℝ) + 1)) ≤
          ∑ k ∈ Finset.range n, (G ((k : ℝ) + 1 + 1 / 2) - G ((k : ℝ) + 1 / 2)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hstep := logKernel_midpoint_step hbh hκ_ge hL (a := (k : ℝ) + 1)
          (by linarith [Nat.cast_nonneg (α := ℝ) k])
        rwa [show (k : ℝ) + 1 - 1 / 2 = (k : ℝ) + 1 / 2 by ring] at hstep
      _ = G ((n : ℝ) + 1 / 2) - G (1 / 2) := by
        simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
          Finset.sum_range_sub (fun k : ℕ ↦ G ((k : ℝ) + 1 / 2)) n
  have htan := logKernel_half_tangent_le hbh hκ_ge hL
  have hGn : G ((n : ℝ) + 1 / 2) < 0 := logKernelAntideriv_neg hbh hκ_pos hL ((n : ℝ) + 1 / 2)
  have hf0 : f 0 / 2 = b * h / (2 * (1 + κ)) := by
    dsimp [f, logKernel]; simp [div_div, mul_comm 2 (1 + κ)]
  have hG0 : -G 0 = b * h / L * Real.log (1 + κ⁻¹) := by dsimp [G, logKernelAntideriv]; simp
  have hfp0 : -f' 0 / 8 = b * h * L * κ / (8 * (1 + κ) ^ 2) := by
    have h1κ : 1 + κ ≠ 0 := by positivity
    dsimp [f', logKernelDeriv]; simp only [zero_mul, Real.exp_zero, mul_one]; field_simp [h1κ]
  linarith

/-- Second-order trapezoid upper bound on `limitingSusceptible b c h x₀ y₀` when
`reproductionNumber b c < 1` and `y₀ ≤ x₀`. -/
theorem limitingSusceptible_le_exp_trapezoid_bound {b c h x₀ y₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hyx : y₀ ≤ x₀)
    (hR₀ : reproductionNumber b c < 1) :
    limitingSusceptible b c h x₀ y₀ ≤
      x₀ * Real.exp (-((b * h / (2 * (1 + susceptibleRatio x₀ y₀)) +
        b * h / Real.log (stepRateRatio b c h) * Real.log (1 + (susceptibleRatio x₀ y₀)⁻¹)) /
        (1 + b * h / (1 + susceptibleRatio x₀ y₀)))) := by
  set κ := susceptibleRatio x₀ y₀
  set L := Real.log (stepRateRatio b c h)
  have hbh : 0 < b * h := mul_pos hb hh
  have hκ_pos : 0 < κ := susceptibleRatio_pos hx₀ hy₀
  have hκ_ge : 1 ≤ κ := by dsimp only [κ]; rw [susceptibleRatio_def]; exact (one_le_div hy₀).2 hyx
  have hL : 0 < L :=
    Real.log_pos ((one_lt_stepRateRatio_iff_reproductionNumber_lt_one hb hc hh).2 hR₀)
  set f := logKernel (b * h) κ L
  set G := logKernelAntideriv (b * h) κ L
  refine limitingSusceptible_le_exp_of_tendsto
    (A := fun n ↦ G n - G 0 + f 0 / 2 - f n / 2) hb hc hh hx₀ hy₀ hR₀ (fun n ↦ ?_) ?_
  · have h1 : G n - G 0 ≤ ∑ k ∈ Finset.range n, (f k + f ((k : ℝ) + 1)) / 2 :=
      (by simpa using (Finset.sum_range_sub (fun k : ℕ ↦ G k) n).symm : G n - G 0 = _).trans_le
        (Finset.sum_le_sum fun k _ ↦ logKernel_trapezoid_step hbh hκ_ge hL (Nat.cast_nonneg k))
    have htel : (∑ k ∈ Finset.range n, (f k + f ((k : ℝ) + 1)) / 2) =
        (∑ k ∈ Finset.range n, f k) + (f n - f 0) / 2 := by
      simp_rw [show ∀ k : ℕ, (f k + f ((k : ℝ) + 1)) / 2 =
        f k + (f ((k : ℝ) + 1) - f k) / 2 from fun _ ↦ by ring,
        Finset.sum_add_distrib, ← Finset.sum_div]
      rw [show (∑ k ∈ Finset.range n, (f ((k : ℝ) + 1) - f k)) = f n - f 0 by
        simpa [Nat.cast_add, Nat.cast_one] using Finset.sum_range_sub (fun k : ℕ ↦ f k) n]
    linarith
  · have hfn_zero : Filter.Tendsto (fun n : ℕ ↦ f n) Filter.atTop (nhds 0) := by
      have he := Real.tendsto_exp_atTop.comp (Filter.Tendsto.atTop_mul_const hL Filter.tendsto_id)
      have hexp := Filter.tendsto_atTop_add_const_left Filter.atTop 1
        (Filter.Tendsto.const_mul_atTop hκ_pos he)
      have h1 := tendsto_const_nhds (x := b * h).mul (Filter.Tendsto.inv_tendsto_atTop hexp)
      rw [mul_zero] at h1
      exact (h1.congr fun u ↦ (div_eq_mul_inv _ _).symm).comp tendsto_natCast_atTop_atTop
    have hG0 : 0 - G 0 = b * h / L * Real.log (1 + κ⁻¹) := by dsimp [G, logKernelAntideriv]; simp
    have hf0_half : f 0 / 2 = b * h / (2 * (1 + κ)) := by
      dsimp [f, logKernel]; simp [div_div, mul_comm 2 (1 + κ)]
    have h1 := (((tendsto_logKernelAntideriv_atTop_zero (b * h) κ hL).sub
      (tendsto_const_nhds (x := G 0))).add (tendsto_const_nhds (x := f 0 / 2))).sub
      (hfn_zero.div_const 2)
    rwa [show 0 - G 0 + f 0 / 2 - 0 / 2 =
      b * h / (2 * (1 + κ)) + b * h / L * Real.log (1 + κ⁻¹) by rw [hG0, hf0_half]; ring] at h1

/-! ### 4. Supercritical and Critical Epidemic Benchmarks -/

/-- Comprehensive verification of the supercritical benchmark `b = 3 / 10`, `c = 1 / 10`,
`h = 1 / 20`, `x₀ = 4 / 5`, `y₀ = 1 / 5`, `z₀ = 0` (`N = 1`, `reproductionNumber = 3 > 1`) for
both Gleissner's autonomous continuous-time SIR solution and the discrete-time NSFD SIR exact
solution. -/
theorem supercritical_benchmark_continuous_and_discrete :
    reproductionNumber (3 / 10) (1 / 10) = 3 ∧ 1 < reproductionNumber (3 / 10) (1 / 10) ∧
      IsAutonomousContinuousSIRSol (3 / 10) (1 / 10) 0
        (gleissnerSusceptible (3 / 10) (1 / 10) 0 (4 / 5) (1 / 5))
        (gleissnerInfected (3 / 10) (1 / 10) 0 (4 / 5) (1 / 5))
        (gleissnerRemoved (3 / 10) (1 / 10) 0 (4 / 5) (1 / 5) 0) ∧
      (gleissnerSusceptible (3 / 10) (1 / 10) 0 (4 / 5) (1 / 5) 0,
       gleissnerInfected (3 / 10) (1 / 10) 0 (4 / 5) (1 / 5) 0,
       gleissnerRemoved (3 / 10) (1 / 10) 0 (4 / 5) (1 / 5) 0 0) = (4 / 5, 1 / 5, 0) ∧
      (∀ t : ℝ, gleissnerSusceptible (3 / 10) (1 / 10) 0 (4 / 5) (1 / 5) t +
        gleissnerInfected (3 / 10) (1 / 10) 0 (4 / 5) (1 / 5) t +
        gleissnerRemoved (3 / 10) (1 / 10) 0 (4 / 5) (1 / 5) 0 t = 1) ∧
      Filter.Tendsto (fun t ↦ (gleissnerSusceptible (3 / 10) (1 / 10) 0 (4 / 5) (1 / 5) t,
        gleissnerInfected (3 / 10) (1 / 10) 0 (4 / 5) (1 / 5) t,
        gleissnerRemoved (3 / 10) (1 / 10) 0 (4 / 5) (1 / 5) 0 t)) Filter.atTop (nhds (0, 0, 1)) ∧
      IsImplicitNSFDSIRSol (3 / 10) (1 / 10) (1 / 20)
        (exactSusceptible (3 / 10) (1 / 10) (1 / 20) (4 / 5) (1 / 5))
        (exactInfected (3 / 10) (1 / 10) (1 / 20) (4 / 5) (1 / 5))
        (exactRemoved (3 / 10) (1 / 10) (1 / 20) (4 / 5) (1 / 5) 0) ∧
      IsExplicitNSFDSIRSol (3 / 10) (1 / 10) (1 / 20)
        (exactSusceptible (3 / 10) (1 / 10) (1 / 20) (4 / 5) (1 / 5))
        (exactInfected (3 / 10) (1 / 10) (1 / 20) (4 / 5) (1 / 5))
        (exactRemoved (3 / 10) (1 / 10) (1 / 20) (4 / 5) (1 / 5) 0) ∧
      (exactSusceptible (3 / 10) (1 / 10) (1 / 20) (4 / 5) (1 / 5) 0,
       exactInfected (3 / 10) (1 / 10) (1 / 20) (4 / 5) (1 / 5) 0,
       exactRemoved (3 / 10) (1 / 10) (1 / 20) (4 / 5) (1 / 5) 0 0) = (4 / 5, 1 / 5, 0) ∧
      (∀ n : ℕ, 0 < exactSusceptible (3 / 10) (1 / 10) (1 / 20) (4 / 5) (1 / 5) n ∧
        0 < exactInfected (3 / 10) (1 / 10) (1 / 20) (4 / 5) (1 / 5) n ∧
        0 ≤ exactRemoved (3 / 10) (1 / 10) (1 / 20) (4 / 5) (1 / 5) 0 n ∧
        exactSusceptible (3 / 10) (1 / 10) (1 / 20) (4 / 5) (1 / 5) n +
          exactInfected (3 / 10) (1 / 10) (1 / 20) (4 / 5) (1 / 5) n +
          exactRemoved (3 / 10) (1 / 10) (1 / 20) (4 / 5) (1 / 5) 0 n = 1) ∧
      Filter.Tendsto (fun n ↦ (exactSusceptible (3 / 10) (1 / 10) (1 / 20) (4 / 5) (1 / 5) n,
        exactInfected (3 / 10) (1 / 10) (1 / 20) (4 / 5) (1 / 5) n,
        exactRemoved (3 / 10) (1 / 10) (1 / 20) (4 / 5) (1 / 5) 0 n))
        Filter.atTop (nhds (0, 0, 1)) := by
  have hb : (0 : ℝ) < 3 / 10 := by norm_num
  have hc : (0 : ℝ) < 1 / 10 := by norm_num
  have hh : (0 : ℝ) < 1 / 20 := by norm_num
  have hx₀ : (0 : ℝ) < 4 / 5 := by norm_num
  have hy₀ : (0 : ℝ) < 1 / 5 := by norm_num
  have hN : (4 / 5 : ℝ) + 1 / 5 + 0 = 1 := by norm_num
  have hR₀_eq : reproductionNumber (3 / 10) (1 / 10) = 3 := by rw [reproductionNumber_def]; norm_num
  have hR₀_gt : 1 < reproductionNumber (3 / 10) (1 / 10) := by linarith
  have hgleiss := gleissner_isAutonomousContinuousSIRSol (t₀ := 0) hb hc (by norm_num) hx₀ hy₀
    le_rfl
  refine ⟨hR₀_eq, hR₀_gt, hgleiss.1, by rw [hgleiss.2.1, hgleiss.2.2.1, hgleiss.2.2.2.1],
    fun t ↦ by rw [hgleiss.2.2.2.2.2.2.2.2 t, hN],
    by simpa only [hN] using
      tendsto_gleissner_equilibrium_of_one_lt_reproductionNumber hb hc hR₀_gt hx₀ hy₀ 0 0,
    exactSolution_isImplicitNSFDSIRSol hb hc hh hx₀ hy₀ 0,
    exactSolution_isExplicitNSFDSIRSol hb hc hh hx₀ hy₀ 0, by simp,
    fun n ↦ ⟨exactSusceptible_pos hb hc hh hx₀ hy₀ n, exactInfected_pos hb hc hh hx₀ hy₀ n,
      exactRemoved_nonneg hb hc hh hx₀ hy₀ le_rfl n,
      by rw [exactSusceptible_add_exactInfected_add_exactRemoved, hN]⟩,
    by simpa only [hN] using
      tendsto_exactSolution_equilibrium_of_one_le_reproductionNumber hb hc hh hx₀ hy₀ hR₀_gt.le 0⟩

/-- Multi-recovery-rate supercritical family on `b = 3 / 10`,
`c ∈ ({1 / 20, 1 / 10, 1 / 5} : Set ℝ)`, `h = 1 / 20`, `x₀ = 4 / 5`, `y₀ = 1 / 5`, `z₀ = 0`:
for each recovery rate in the family, `1 < reproductionNumber (3 / 10) c`, the closed-form
sequences satisfy both the implicit and explicit NSFD SIR schemes, the infected sequence converges
to `0`, and the full state converges to `(0, 0, 1)`. -/
theorem supercritical_recovery_sweep_tendsto_zero {c : ℝ}
    (hc : c ∈ ({1 / 20, 1 / 10, 1 / 5} : Set ℝ)) :
    1 < reproductionNumber (3 / 10) c ∧
      IsImplicitNSFDSIRSol (3 / 10) c (1 / 20)
        (exactSusceptible (3 / 10) c (1 / 20) (4 / 5) (1 / 5))
        (exactInfected (3 / 10) c (1 / 20) (4 / 5) (1 / 5))
        (exactRemoved (3 / 10) c (1 / 20) (4 / 5) (1 / 5) 0) ∧
      IsExplicitNSFDSIRSol (3 / 10) c (1 / 20)
        (exactSusceptible (3 / 10) c (1 / 20) (4 / 5) (1 / 5))
        (exactInfected (3 / 10) c (1 / 20) (4 / 5) (1 / 5))
        (exactRemoved (3 / 10) c (1 / 20) (4 / 5) (1 / 5) 0) ∧
      Filter.Tendsto (exactInfected (3 / 10) c (1 / 20) (4 / 5) (1 / 5)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n ↦ (exactSusceptible (3 / 10) c (1 / 20) (4 / 5) (1 / 5) n,
        exactInfected (3 / 10) c (1 / 20) (4 / 5) (1 / 5) n,
        exactRemoved (3 / 10) c (1 / 20) (4 / 5) (1 / 5) 0 n)) Filter.atTop (nhds (0, 0, 1)) := by
  have hc_bounds : 0 < c ∧ c < 3 / 10 := by rcases hc with rfl | rfl | rfl <;> norm_num
  have hb : (0 : ℝ) < 3 / 10 := by norm_num
  have hh : (0 : ℝ) < 1 / 20 := by norm_num
  have hx₀ : (0 : ℝ) < 4 / 5 := by norm_num
  have hy₀ : (0 : ℝ) < 1 / 5 := by norm_num
  have hR₀ := (one_lt_reproductionNumber_iff hc_bounds.1).2 hc_bounds.2
  refine ⟨hR₀, exactSolution_isImplicitNSFDSIRSol hb hc_bounds.1 hh hx₀ hy₀ 0,
    exactSolution_isExplicitNSFDSIRSol hb hc_bounds.1 hh hx₀ hy₀ 0,
    tendsto_exactInfected_zero_of_one_le_reproductionNumber hb hc_bounds.1 hh hx₀ hy₀ hR₀.le,
    by simpa only [show (4 / 5 : ℝ) + 1 / 5 + 0 = 1 by norm_num] using
      tendsto_exactSolution_equilibrium_of_one_le_reproductionNumber
        hb hc_bounds.1 hh hx₀ hy₀ hR₀.le 0⟩

/-- Critical threshold benchmark `b = 3 / 10`, `c = 3 / 10`, `h = 1 / 20`, `x₀ = 4 / 5`,
`y₀ = 1 / 5`, `z₀ = 0` (`reproductionNumber = 1`): the discrete NSFD trajectories satisfy the
implicit and explicit schemes, follow the exact geometric law `(4 / 5) * (1000 / 1003) ^ n` and
`(1 / 5) * (1000 / 1003) ^ n`, and converge to `(0, 0, 1)`. -/
theorem critical_benchmark_discrete :
    reproductionNumber (3 / 10) (3 / 10) = 1 ∧
      IsImplicitNSFDSIRSol (3 / 10) (3 / 10) (1 / 20)
        (exactSusceptible (3 / 10) (3 / 10) (1 / 20) (4 / 5) (1 / 5))
        (exactInfected (3 / 10) (3 / 10) (1 / 20) (4 / 5) (1 / 5))
        (exactRemoved (3 / 10) (3 / 10) (1 / 20) (4 / 5) (1 / 5) 0) ∧
      IsExplicitNSFDSIRSol (3 / 10) (3 / 10) (1 / 20)
        (exactSusceptible (3 / 10) (3 / 10) (1 / 20) (4 / 5) (1 / 5))
        (exactInfected (3 / 10) (3 / 10) (1 / 20) (4 / 5) (1 / 5))
        (exactRemoved (3 / 10) (3 / 10) (1 / 20) (4 / 5) (1 / 5) 0) ∧
      (∀ n : ℕ, exactSusceptible (3 / 10) (3 / 10) (1 / 20) (4 / 5) (1 / 5) n =
        (4 / 5) * (1000 / 1003) ^ n) ∧
      (∀ n : ℕ, exactInfected (3 / 10) (3 / 10) (1 / 20) (4 / 5) (1 / 5) n =
        (1 / 5) * (1000 / 1003) ^ n) ∧
      Filter.Tendsto (fun n ↦ (exactSusceptible (3 / 10) (3 / 10) (1 / 20) (4 / 5) (1 / 5) n,
        exactInfected (3 / 10) (3 / 10) (1 / 20) (4 / 5) (1 / 5) n,
        exactRemoved (3 / 10) (3 / 10) (1 / 20) (4 / 5) (1 / 5) 0 n))
        Filter.atTop (nhds (0, 0, 1)) := by
  have hb : (0 : ℝ) < 3 / 10 := by norm_num
  have hh : (0 : ℝ) < 1 / 20 := by norm_num
  have hx₀ : (0 : ℝ) < 4 / 5 := by norm_num
  have hy₀ : (0 : ℝ) < 1 / 5 := by norm_num
  have hR₀_eq : reproductionNumber (3 / 10) (3 / 10) = 1 := reproductionNumber_self hb.ne'
  have hratio : (1 + susceptibleRatio (4 / 5) (1 / 5)) /
      (1 + (3 / 10 : ℝ) * (1 / 20) + susceptibleRatio (4 / 5) (1 / 5)) = 1000 / 1003 := by
    rw [susceptibleRatio_def]; norm_num
  refine ⟨hR₀_eq, exactSolution_isImplicitNSFDSIRSol hb hb hh hx₀ hy₀ 0,
    exactSolution_isExplicitNSFDSIRSol hb hb hh hx₀ hy₀ 0,
    fun n ↦ by rw [exactSusceptible_of_eq hb hh n, hratio],
    fun n ↦ by rw [exactInfected_of_eq hb hh n, hratio],
    by simpa only [show (4 / 5 : ℝ) + 1 / 5 + 0 = 1 by norm_num] using
      tendsto_exactSolution_equilibrium_of_one_le_reproductionNumber hb hb hh hx₀ hy₀ hR₀_eq.ge 0⟩

/-! ### 5. Subcritical Disease-Free Benchmark and Certified `0.636` Enclosure -/

private lemma zero_le_of_hasDerivAt_nonneg {g g' : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) (h0 : g 0 = 0)
    (hd : ∀ r ∈ Set.Icc 0 x, HasDerivAt g (g' r) r) (hnn : ∀ r ∈ Set.Icc 0 x, 0 ≤ g' r) :
    0 ≤ g x :=
  h0 ▸ le_of_hasDerivAt_nonneg_Icc hx hd hnn

private lemma log_one_add_div_one_sub_bounds {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    2 * t + 2 / 3 * t ^ 3 ≤ Real.log ((1 + t) / (1 - t)) ∧
      Real.log ((1 + t) / (1 - t)) ≤ 2 * t + 2 * t ^ 3 / (3 * (1 - t ^ 2)) := by
  have hd_log : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt (fun r ↦ Real.log ((1 + r) / (1 - r))) (2 / (1 - s ^ 2)) s := fun s hs ↦ by
    have hs_lt : s < 1 := hs.2.trans_lt ht₁
    have h1p : 0 < 1 + s := by linarith [hs.1]
    have h1m : 0 < 1 - s := by linarith
    have hd1 : HasDerivAt (fun r ↦ Real.log (1 + r)) (1 / (1 + s)) s := by
      simpa [one_div] using ((hasDerivAt_id s).const_add 1).log h1p.ne'
    have hd2 : HasDerivAt (fun r ↦ Real.log (1 - r)) ((-1) / (1 - s)) s := by
      simpa using ((hasDerivAt_const s 1).sub (hasDerivAt_id s)).log h1m.ne'
    refine ((hd1.sub hd2).congr_deriv (by
      rw [show 1 - s ^ 2 = (1 + s) * (1 - s) by ring]
      field_simp [h1p.ne', h1m.ne']; ring)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (show s ∈ Set.Ioo (-1) 1 from ⟨by linarith [hs.1], hs_lt⟩)]
      with r hr
    exact Real.log_div (by linarith [hr.1]) (by linarith [hr.2])
  have ht2_pos : 0 < 1 - t ^ 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · linarith [zero_le_of_hasDerivAt_nonneg ht₀ (by simp)
      (g := fun r ↦ Real.log ((1 + r) / (1 - r)) - (2 * r + 2 / 3 * r ^ 3))
      (g' := fun r ↦ 2 / (1 - r ^ 2) - (2 + 2 * r ^ 2))
      (fun s hs ↦ (hd_log s hs).sub
        (((hasDerivAt_id s).const_mul 2).add ((hasDerivAt_pow 3 s).const_mul (2 / 3 : ℝ))
          |>.congr_deriv (by norm_num; ring)))
      (fun s hs ↦ by
        have hs_lt : s < 1 := hs.2.trans_lt ht₁
        rw [sub_nonneg, le_div_iff₀ (by nlinarith [hs.1] : 0 < 1 - s ^ 2)]
        nlinarith [show 0 ≤ s ^ 4 by positivity])]
  · linarith [zero_le_of_hasDerivAt_nonneg ht₀ (by simp)
      (g := fun r ↦ 2 * r + 2 * r ^ 3 / (3 * (1 - t ^ 2)) - Real.log ((1 + r) / (1 - r)))
      (g' := fun r ↦ 2 + 2 * r ^ 2 / (1 - t ^ 2) - 2 / (1 - r ^ 2))
      (fun s hs ↦ ((((hasDerivAt_id s).const_mul 2).add
        (((hasDerivAt_pow 3 s).const_mul 2).div_const (3 * (1 - t ^ 2)))).congr_deriv
          (by norm_num; field_simp [ht2_pos.ne'])).sub (hd_log s hs))
      (fun s hs ↦ by
        have hs_lt : s < 1 := hs.2.trans_lt ht₁
        have h1s2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1]
        have hs2_le : s ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith [hs.1]) hs.2
        rw [show 2 / (1 - s ^ 2) = 2 + 2 * s ^ 2 / (1 - s ^ 2) by field_simp [h1s2.ne']; ring]
        linarith [div_le_div_of_nonneg_left (show 0 ≤ 2 * s ^ 2 by positivity) ht2_pos
          (sub_le_sub_left hs2_le 1)])]

private lemma exp_neg_bounds_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) ∧
      Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 := by
  have hd_exp : ∀ s : ℝ, HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-s)) s := fun s ↦ by
    simpa using (hasDerivAt_id s).neg.exp
  have hd_cu : ∀ s : ℝ, HasDerivAt (fun r ↦ r ^ 3 / 6) (s ^ 2 / 2) s := fun s ↦
    ((hasDerivAt_pow 3 s).div_const 6).congr_deriv (by norm_num; ring)
  have hd_qu : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ r ^ 4 / 24) (s ^ 3 / 6) s := fun s ↦
    ((hasDerivAt_pow 4 s).div_const 24).congr_deriv (by norm_num; ring)
  have hb1 : ∀ s ≥ (0 : ℝ), 1 - s ≤ Real.exp (-s) := fun s hs ↦ by
    linarith [zero_le_of_hasDerivAt_nonneg hs (by simp)
      (g := fun r ↦ Real.exp (-r) - (1 - r)) (g' := fun r ↦ 1 - Real.exp (-r))
      (fun r _ ↦ ((hd_exp r).sub ((hasDerivAt_const r 1).sub (hasDerivAt_id r))).congr_deriv
        (by ring))
      (fun r hr ↦ sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith [hr.1])))]
  have hb2 : ∀ s ≥ (0 : ℝ), Real.exp (-s) ≤ 1 - s + s ^ 2 / 2 := fun s hs ↦ by
    linarith [zero_le_of_hasDerivAt_nonneg hs (by simp)
      (g := fun r ↦ 1 - r + r ^ 2 / 2 - Real.exp (-r)) (g' := fun r ↦ Real.exp (-r) - (1 - r))
      (fun r _ ↦ (((((hasDerivAt_const r 1).sub (hasDerivAt_id r)).add
        (hasDerivAt_sq_div_two r))).sub (hd_exp r)).congr_deriv (by ring))
      (fun r hr ↦ sub_nonneg.2 (hb1 r hr.1))]
  have hb3 : ∀ s ≥ (0 : ℝ), 1 - s + s ^ 2 / 2 - s ^ 3 / 6 ≤ Real.exp (-s) := fun s hs ↦ by
    linarith [zero_le_of_hasDerivAt_nonneg hs (by simp)
      (g := fun r ↦ Real.exp (-r) - (1 - r + r ^ 2 / 2 - r ^ 3 / 6))
      (g' := fun r ↦ 1 - r + r ^ 2 / 2 - Real.exp (-r))
      (fun r _ ↦ ((hd_exp r).sub ((((hasDerivAt_const r 1).sub (hasDerivAt_id r)).add
        (hasDerivAt_sq_div_two r)).sub (hd_cu r))).congr_deriv (by ring))
      (fun r hr ↦ sub_nonneg.2 (hb2 r hr.1))]
  refine ⟨hb3 x hx, ?_⟩
  linarith [zero_le_of_hasDerivAt_nonneg hx (by simp)
    (g := fun r ↦ 1 - r + r ^ 2 / 2 - r ^ 3 / 6 + r ^ 4 / 24 - Real.exp (-r))
    (g' := fun r ↦ Real.exp (-r) - (1 - r + r ^ 2 / 2 - r ^ 3 / 6))
    (fun r _ ↦ ((((((hasDerivAt_const r 1).sub (hasDerivAt_id r)).add
      (hasDerivAt_sq_div_two r)).sub (hd_cu r)).add (hd_qu r)).sub (hd_exp r)).congr_deriv
      (by ring))
    (fun r hr ↦ sub_nonneg.2 (hb3 r hr.1))]

/-- Continuous-time subcritical benchmark `b = 3 / 10`, `c = 3 / 5`, `t₀ = 0`, `x₀ = 4 / 5`,
`y₀ = 1 / 5`, `z₀ = 0` (`reproductionNumber = 1 / 2 < 1`): Gleissner's closed-form solution solves
the autonomous continuous-time SIR system, conserves total population `1`, and converges to the
disease-free equilibrium `(16 / 25, 0, 9 / 25)` as `t → ∞`. -/
theorem subcritical_benchmark_continuous :
    reproductionNumber (3 / 10) (3 / 5) = 1 / 2 ∧ reproductionNumber (3 / 10) (3 / 5) < 1 ∧
      IsAutonomousContinuousSIRSol (3 / 10) (3 / 5) 0
        (gleissnerSusceptible (3 / 10) (3 / 5) 0 (4 / 5) (1 / 5))
        (gleissnerInfected (3 / 10) (3 / 5) 0 (4 / 5) (1 / 5))
        (gleissnerRemoved (3 / 10) (3 / 5) 0 (4 / 5) (1 / 5) 0) ∧
      (gleissnerSusceptible (3 / 10) (3 / 5) 0 (4 / 5) (1 / 5) 0,
       gleissnerInfected (3 / 10) (3 / 5) 0 (4 / 5) (1 / 5) 0,
       gleissnerRemoved (3 / 10) (3 / 5) 0 (4 / 5) (1 / 5) 0 0) = (4 / 5, 1 / 5, 0) ∧
      (∀ t : ℝ, gleissnerSusceptible (3 / 10) (3 / 5) 0 (4 / 5) (1 / 5) t +
        gleissnerInfected (3 / 10) (3 / 5) 0 (4 / 5) (1 / 5) t +
        gleissnerRemoved (3 / 10) (3 / 5) 0 (4 / 5) (1 / 5) 0 t = 1) ∧
      Filter.Tendsto (fun t ↦ (gleissnerSusceptible (3 / 10) (3 / 5) 0 (4 / 5) (1 / 5) t,
        gleissnerInfected (3 / 10) (3 / 5) 0 (4 / 5) (1 / 5) t,
        gleissnerRemoved (3 / 10) (3 / 5) 0 (4 / 5) (1 / 5) 0 t))
        Filter.atTop (nhds (16 / 25, 0, 9 / 25)) := by
  have hb : (0 : ℝ) < 3 / 10 := by norm_num
  have hc : (0 : ℝ) < 3 / 5 := by norm_num
  have hx₀ : (0 : ℝ) < 4 / 5 := by norm_num
  have hy₀ : (0 : ℝ) < 1 / 5 := by norm_num
  have hN : (4 / 5 : ℝ) + 1 / 5 + 0 = 1 := by norm_num
  have hR₀_eq : reproductionNumber (3 / 10) (3 / 5) = 1 / 2 := by
    rw [reproductionNumber_def]; norm_num
  have hgleiss :=
    gleissner_isAutonomousContinuousSIRSol (t₀ := 0) hb hc (by norm_num) hx₀ hy₀ le_rfl
  refine ⟨hR₀_eq, by linarith, hgleiss.1, by rw [hgleiss.2.1, hgleiss.2.2.1, hgleiss.2.2.2.1],
    fun t ↦ by rw [hgleiss.2.2.2.2.2.2.2.2 t, hN], ?_⟩
  have hlim := tendsto_gleissner_equilibrium_of_reproductionNumber_lt_one (b := 3 / 10) hc
    (by linarith) hx₀ hy₀ 0 0
  rwa [show (3 / 10 : ℝ) / (3 / 10 - 3 / 5) = -1 by norm_num,
    show (1 : ℝ) + (1 / 5) / (4 / 5) = 5 / 4 by norm_num, Real.rpow_neg_one,
    show ((4 / 5 : ℝ) * (5 / 4 : ℝ)⁻¹, (0 : ℝ), (4 / 5 + 1 / 5 + 0) - (4 / 5) * (5 / 4 : ℝ)⁻¹) =
      (16 / 25, 0, 9 / 25) by norm_num] at hlim

/-- Tight certified rational enclosure for the discrete-time limiting susceptible population
`limitingSusceptible (3 / 10) (3 / 5) (1 / 20) (4 / 5) (1 / 5)`:
`6357 / 10000 < α ∧ α < 6363 / 10000`. -/
theorem subcritical_limitingSusceptible_bounds :
    6357 / 10000 < limitingSusceptible (3 / 10) (3 / 5) (1 / 20) (4 / 5) (1 / 5) ∧
      limitingSusceptible (3 / 10) (3 / 5) (1 / 20) (4 / 5) (1 / 5) < 6363 / 10000 := by
  have hb : (0 : ℝ) < 3 / 10 := by norm_num
  have hc : (0 : ℝ) < 3 / 5 := by norm_num
  have hh : (0 : ℝ) < 1 / 20 := by norm_num
  have hx₀ : (0 : ℝ) < 4 / 5 := by norm_num
  have hy₀ : (0 : ℝ) < 1 / 5 := by norm_num
  have hR₀ : reproductionNumber (3 / 10) (3 / 5) < 1 := by rw [reproductionNumber_def]; norm_num
  have hκ : susceptibleRatio (4 / 5) (1 / 5) = 4 := by rw [susceptibleRatio_def]; norm_num
  have hξ : stepRateRatio (3 / 10) (3 / 5) (1 / 20) = 206 / 203 := by
    rw [stepRateRatio_def]; norm_num
  have hlog_ξ := log_one_add_div_one_sub_bounds (t := 3 / 409) (by norm_num) (by norm_num)
  rw [show (1 + (3 / 409 : ℝ)) / (1 - 3 / 409) = 206 / 203 by norm_num] at hlog_ξ
  have hlog_κ := log_one_add_div_one_sub_bounds (t := 1 / 9) (by norm_num) (by norm_num)
  rw [show (1 + (1 / 9 : ℝ)) / (1 - 1 / 9) = 5 / 4 by norm_num] at hlog_κ
  set L := Real.log (206 / 203); set K := Real.log (5 / 4)
  set L_lo : ℝ := 2 * (3 / 409) + 2 / 3 * (3 / 409) ^ 3
  set L_hi : ℝ := 2 * (3 / 409) + 2 * (3 / 409) ^ 3 / (3 * (1 - (3 / 409) ^ 2))
  set K_lo : ℝ := 2 * (1 / 9) + 2 / 3 * (1 / 9) ^ 3
  set K_hi : ℝ := 2 * (1 / 9) + 2 * (1 / 9) ^ 3 / (3 * (1 - (1 / 9) ^ 2))
  have hL_pos : 0 < L := by have := hlog_ξ.1; dsimp [L_lo] at this; linarith
  have hK_pos : 0 ≤ K := by have := hlog_κ.1; dsimp [K_lo] at this; linarith
  have hKL_hi : K / L ≤ K_hi / L_lo :=
    div_le_div₀ (by dsimp [K_hi]; norm_num) hlog_κ.2 (by dsimp [L_lo]; norm_num) hlog_ξ.1
  have hKL_lo := div_le_div₀ hK_pos hlog_κ.1 hL_pos hlog_ξ.2
  constructor
  · have hlo := exp_midpoint_bound_le_limitingSusceptible hb hc hh hx₀ hy₀ (by norm_num) hR₀
    rw [hκ, hξ, show (1 : ℝ) + 4⁻¹ = 5 / 4 by norm_num] at hlo
    set s_hi : ℝ := 3 / 2000 + (3 / 200) * (K / L) + (3 / 10000) * L
    rw [show (3 / 10 : ℝ) * (1 / 20) / (2 * (1 + 4)) + (3 / 10) * (1 / 20) / L * K +
      (3 / 10) * (1 / 20) * L * 4 / (8 * (1 + 4) ^ 2) = s_hi by dsimp [s_hi]; ring] at hlo
    have hs_le : s_hi ≤ 22967 / 100000 := by
      have hLh := hlog_ξ.2; dsimp [s_hi, K_hi, L_lo, L_hi] at hKL_hi hLh ⊢; linarith
    have hpoly := (exp_neg_bounds_of_nonneg (x := (22967 / 100000 : ℝ)) (by norm_num)).1
    have hnum : (6357 / 10000 : ℝ) < (4 / 5) *
        (1 - 22967 / 100000 + (22967 / 100000) ^ 2 / 2 - (22967 / 100000) ^ 3 / 6) := by norm_num
    linarith [mul_le_mul_of_nonneg_left (hpoly.trans (Real.exp_le_exp.2 (neg_le_neg hs_le))) hx₀.le]
  · have hhi := limitingSusceptible_le_exp_trapezoid_bound hb hc hh hx₀ hy₀ (by norm_num) hR₀
    rw [hκ, hξ, show (1 : ℝ) + 4⁻¹ = 5 / 4 by norm_num] at hhi
    set s_lo : ℝ := (3 / 2000 + (3 / 200) * (K / L)) * (1000 / 1003)
    rw [show ((3 / 10 : ℝ) * (1 / 20) / (2 * (1 + 4)) + (3 / 10) * (1 / 20) / L * K) /
      (1 + (3 / 10) * (1 / 20) / (1 + 4)) = s_lo by dsimp [s_lo]; ring] at hhi
    have hs_ge : 22896 / 100000 ≤ s_lo := by dsimp [s_lo, K_lo, L_hi] at hKL_lo ⊢; linarith
    have hpoly := (exp_neg_bounds_of_nonneg (x := (22896 / 100000 : ℝ)) (by norm_num)).2
    have hnum : (4 / 5 : ℝ) *
        (1 - 22896 / 100000 + (22896 / 100000) ^ 2 / 2 - (22896 / 100000) ^ 3 / 6 +
          (22896 / 100000) ^ 4 / 24) < 6363 / 10000 := by norm_num
    linarith [mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 (neg_le_neg hs_ge)).trans hpoly) hx₀.le]

/-- Three-decimal rounding certificate for the subcritical limiting susceptible population:
`|limitingSusceptible (3 / 10) (3 / 5) (1 / 20) (4 / 5) (1 / 5) - 636 / 1000| < 5 / 10000`,
and the discrete-time limit lies strictly below the continuous-time limit `16 / 25`. -/
theorem subcritical_limitingSusceptible_abs_sub_lt :
    |limitingSusceptible (3 / 10) (3 / 5) (1 / 20) (4 / 5) (1 / 5) - 636 / 1000| < 5 / 10000 ∧
      limitingSusceptible (3 / 10) (3 / 5) (1 / 20) (4 / 5) (1 / 5) < 16 / 25 := by
  rcases subcritical_limitingSusceptible_bounds with ⟨hlo, hhi⟩
  exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, by linarith⟩

/-- Discrete-time subcritical benchmark `b = 3 / 10`, `c = 3 / 5`, `h = 1 / 20`, `x₀ = 4 / 5`,
`y₀ = 1 / 5`, `z₀ = 0` (`reproductionNumber = 1 / 2 < 1`): the closed-form solution satisfies both
the implicit and explicit NSFD SIR schemes, conserves total population `1`, and converges to the
disease-free equilibrium `(α, 0, 1 - α)` where
`α = limitingSusceptible (3 / 10) (3 / 5) (1 / 20) (4 / 5) (1 / 5)` satisfies `α ∈ Set.Ioo 0 1`,
`|α - 636 / 1000| < 5 / 10000`, `α < 16 / 25`, and `limitingSusceptible (3 / 10) (3 / 5) h'
(4 / 5) (1 / 5) → 16 / 25` as `h' → 0⁺`. -/
theorem subcritical_benchmark_discrete :
    let α := limitingSusceptible (3 / 10) (3 / 5) (1 / 20) (4 / 5) (1 / 5)
    reproductionNumber (3 / 10) (3 / 5) = 1 / 2 ∧ susceptibleRatio (4 / 5) (1 / 5) = 4 ∧
      stepRateRatio (3 / 10) (3 / 5) (1 / 20) = 206 / 203 ∧
      IsImplicitNSFDSIRSol (3 / 10) (3 / 5) (1 / 20)
        (exactSusceptible (3 / 10) (3 / 5) (1 / 20) (4 / 5) (1 / 5))
        (exactInfected (3 / 10) (3 / 5) (1 / 20) (4 / 5) (1 / 5))
        (exactRemoved (3 / 10) (3 / 5) (1 / 20) (4 / 5) (1 / 5) 0) ∧
      IsExplicitNSFDSIRSol (3 / 10) (3 / 5) (1 / 20)
        (exactSusceptible (3 / 10) (3 / 5) (1 / 20) (4 / 5) (1 / 5))
        (exactInfected (3 / 10) (3 / 5) (1 / 20) (4 / 5) (1 / 5))
        (exactRemoved (3 / 10) (3 / 5) (1 / 20) (4 / 5) (1 / 5) 0) ∧
      nsfdStep (3 / 10) (3 / 5) (1 / 20) (α, 0, 1 - α) = (α, 0, 1 - α) ∧
      α ∈ Set.Ioo 0 1 ∧ |α - 636 / 1000| < 5 / 10000 ∧ α < 16 / 25 ∧
      Filter.Tendsto (fun n ↦ (exactSusceptible (3 / 10) (3 / 5) (1 / 20) (4 / 5) (1 / 5) n,
        exactInfected (3 / 10) (3 / 5) (1 / 20) (4 / 5) (1 / 5) n,
        exactRemoved (3 / 10) (3 / 5) (1 / 20) (4 / 5) (1 / 5) 0 n))
        Filter.atTop (nhds (α, 0, 1 - α)) ∧
      Filter.Tendsto (fun h' ↦ limitingSusceptible (3 / 10) (3 / 5) h' (4 / 5) (1 / 5))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (16 / 25)) := by
  dsimp only
  have hb : (0 : ℝ) < 3 / 10 := by norm_num
  have hc : (0 : ℝ) < 3 / 5 := by norm_num
  have hh : (0 : ℝ) < 1 / 20 := by norm_num
  have hx₀ : (0 : ℝ) < 4 / 5 := by norm_num
  have hy₀ : (0 : ℝ) < 1 / 5 := by norm_num
  have hN : (4 / 5 : ℝ) + 1 / 5 + 0 = 1 := by norm_num
  have hR₀_eq : reproductionNumber (3 / 10) (3 / 5) = 1 / 2 := by
    rw [reproductionNumber_def]; norm_num
  have hR₀_lt : reproductionNumber (3 / 10) (3 / 5) < 1 := by linarith
  rcases subcritical_limitingSusceptible_abs_sub_lt with ⟨habs, hlt_cont⟩
  refine ⟨hR₀_eq, by rw [susceptibleRatio_def]; norm_num, by rw [stepRateRatio_def]; norm_num,
    exactSolution_isImplicitNSFDSIRSol hb hc hh hx₀ hy₀ 0,
    exactSolution_isExplicitNSFDSIRSol hb hc hh hx₀ hy₀ 0, nsfdStep_equilibrium ..,
    by simpa only [hN] using limitingSusceptible_mem_Ioo hb hc hh hx₀ hy₀ le_rfl hR₀_lt,
    habs, hlt_cont,
    by simpa only [hN] using
      tendsto_exactSolution_limitingSusceptible_of_reproductionNumber_lt_one hb hc hh hx₀ hy₀
        hR₀_lt 0, ?_⟩
  have hlim := tendsto_limitingSusceptible_gleissner_nhdsWithin_zero hb hc hR₀_lt hx₀ hy₀
  rwa [show (3 / 10 : ℝ) / (3 / 10 - 3 / 5) = -1 by norm_num,
    show (1 : ℝ) + (1 / 5) / (4 / 5) = 5 / 4 by norm_num, Real.rpow_neg_one,
    show (4 / 5 : ℝ) * (5 / 4 : ℝ)⁻¹ = 16 / 25 by norm_num] at hlim

end Papers.arxiv_2409_09157.DiscreteSIR
