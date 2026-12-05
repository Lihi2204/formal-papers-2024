module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Threshold-Coercivity ODE Exponential Decay Lemma

Quantitative exponential decay estimates for nonnegative scalar energy-dissipation pairs
$(H, D)$ on $[0, \infty)$ and $[t_0, \infty)$ satisfying the dissipation identity $-H' = D$ and a
small-dissipation linear coercivity implication $D \le q \implies c_0 H \le D$ ($q, c_0 > 0$).
Once $H$ enters the sublevel set $\{H \le q / c_0\}$ at a time $\bar{t} \le H(0) / q$, monotonicity
traps the trajectory inside $\{H \le q / c_0\}$ and yields global exponential decay
$H(t) \le H(0) \exp(c_0 H(0) / q) e^{-c_0 t}$ for all $t \ge H(0) / q$.

## Main declarations

- `Papers.arxiv_2401_02877.antitoneOn_of_hasDerivWithinAt_neg_nonneg`: monotonicity of $H$ on
  $[0, \infty)$ under right-interval derivative $-D \le 0$.
- `Papers.arxiv_2401_02877.le_div_of_le_div_of_ge`: forward invariance of the sublevel bound
  $H(t) \le q / c_0$ for $t \ge t_0 \ge 0$.
- `Papers.arxiv_2401_02877.exp_decay_from_sublevel`: post-threshold exponential decay
  $H(t) \le H(t_0) \exp(-c_0 (t - t_0))$ once $H(t_0) \le q / c_0$.
- `Papers.arxiv_2401_02877.exists_sublevel_le_div`: existence of a hitting time
  $t_0 \in [0, H(0) / q]$ with $H(t_0) \le q / c_0$.
- `Papers.arxiv_2401_02877.exp_decay_of_hasDerivWithinAt`: threshold-dissipation exponential
  decay on $[0, \infty)$ in `HasDerivWithinAt` generality.
- `Papers.arxiv_2401_02877.exp_decay_of_threshold_dissipation`: $C^1$/$C^0$ threshold-dissipation
  exponential decay on $[0, \infty)$.
- `Papers.arxiv_2401_02877.exp_decay_of_hasDerivWithinAt_shift`: time-shifted `HasDerivWithinAt`
  exponential decay on $[t_0, \infty)$.
- `Papers.arxiv_2401_02877.exp_decay_of_threshold_dissipation_shift`: time-shifted $C^1$/$C^0$
  threshold-dissipation exponential decay on $[t_0, \infty)$.
- `Papers.arxiv_2401_02877.exists_two_phase_threshold_decay_witness`: explicit two-phase $C^1$
  linear-to-exponential pair exercising both the constant-dissipation pre-threshold regime and the
  exponential post-threshold regime.
- `Papers.arxiv_2401_02877.exists_polynomial_decay_without_threshold`: algebraic decay
  counterexample $H(t) = (1 + t)^{-1}$, $D(t) = (1 + t)^{-2}$ showing failure of exponential decay
  when linear coercivity at small dissipation is dropped.

## Source correspondence

- `main.tex` (`arXiv:2401.02877`), Section 3:
  - Lemma 1 (`\label{l1}`, equations `\eqref{qc}` and `\eqref{ll}`):
    `Papers.arxiv_2401_02877.exp_decay_of_threshold_dissipation` and
    `Papers.arxiv_2401_02877.exp_decay_of_hasDerivWithinAt`.
  - Intermediate proof estimates `\eqref{ll2}`, `\eqref{ll3}`, and hitting-time bound
    $\bar{t} \le H(0) / q$: `Papers.arxiv_2401_02877.antitoneOn_of_hasDerivWithinAt_neg_nonneg`,
    `Papers.arxiv_2401_02877.le_div_of_le_div_of_ge`,
    `Papers.arxiv_2401_02877.exp_decay_from_sublevel`, and
    `Papers.arxiv_2401_02877.exists_sublevel_le_div`.
  - Time-translated application on $[t_0, \infty)$:
    `Papers.arxiv_2401_02877.exp_decay_of_threshold_dissipation_shift` and
    `Papers.arxiv_2401_02877.exp_decay_of_hasDerivWithinAt_shift`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Set Topology

namespace Papers.arxiv_2401_02877

/-! ### 1. Monotonicity, Sublevel Invariance, and `HasDerivWithinAt` Exponential Decay -/

/-- If `H : ℝ → ℝ` has derivative `-D t` within `[0, ∞)` at every `t ≥ 0` and `D` is nonnegative on
`[0, ∞)`, then `H` is antitone on `[0, ∞)`. -/
theorem antitoneOn_of_hasDerivWithinAt_neg_nonneg {H D : ℝ → ℝ}
    (hD_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ D t)
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt H (-D t) (Set.Ici 0) t) :
    AntitoneOn H (Set.Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht ↦ (hderiv t ht).continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ neg_nonpos.mpr (hD_nonneg t (interior_subset ht)))

/-- Forward invariance of the sublevel set `{H ≤ q / c₀}` along a dissipative trajectory on
`[0, ∞)`: if `0 ≤ t₀ ≤ t` and `H t₀ ≤ q / c₀`, then `H t ≤ q / c₀`. -/
theorem le_div_of_le_div_of_ge {H D : ℝ → ℝ} {q c₀ t₀ t : ℝ}
    (ht₀ : 0 ≤ t₀) (htt₀ : t₀ ≤ t)
    (hD_nonneg : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ D s)
    (hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt H (-D s) (Set.Ici 0) s)
    (hsub : H t₀ ≤ q / c₀) :
    H t ≤ q / c₀ :=
  (antitoneOn_of_hasDerivWithinAt_neg_nonneg hD_nonneg hderiv ht₀ (ht₀.trans htt₀) htt₀).trans hsub

private lemma exp_decay_from_unit_sublevel {H D : ℝ → ℝ} {c₀ t₀ t : ℝ}
    (hc₀ : 0 < c₀) (ht₀ : 0 ≤ t₀) (htt₀ : t₀ ≤ t)
    (hD_nonneg : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ D s)
    (hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt H (-D s) (Set.Ici 0) s)
    (hthresh : ∀ s ∈ Set.Ici (0 : ℝ), D s ≤ 1 → c₀ * H s ≤ D s)
    (hsub : H t₀ ≤ 1 / c₀) :
    H t ≤ H t₀ * Real.exp (-c₀ * (t - t₀)) := by
  let G : ℝ → ℝ := fun u ↦ H (t₀ + u) * Real.exp (c₀ * u)
  let DG : ℝ → ℝ := fun u ↦ (D (t₀ + u) - c₀ * H (t₀ + u)) * Real.exp (c₀ * u)
  have hDG_nonneg : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ DG u := by
    intro u hu
    have hu0 : 0 ≤ u := hu
    have htu0 : 0 ≤ t₀ + u := add_nonneg ht₀ hu0
    have hH_le : H (t₀ + u) ≤ 1 / c₀ :=
      le_div_of_le_div_of_ge ht₀ (le_add_of_nonneg_right hu0) hD_nonneg hderiv hsub
    have hcH_le_one : c₀ * H (t₀ + u) ≤ 1 := (le_div_iff₀' hc₀).mp hH_le
    have hcH_le_D : c₀ * H (t₀ + u) ≤ D (t₀ + u) := by
      rcases le_total (D (t₀ + u)) 1 with hD_le | hD_ge
      · exact hthresh (t₀ + u) htu0 hD_le
      · exact hcH_le_one.trans hD_ge
    exact mul_nonneg (sub_nonneg.mpr hcH_le_D) (Real.exp_nonneg _)
  have hG_deriv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivWithinAt G (-DG u) (Set.Ici 0) u := by
    intro u hu
    have hu0 : 0 ≤ u := hu
    have hshift : HasDerivWithinAt (fun v ↦ t₀ + v) 1 (Set.Ici 0) u :=
      ((hasDerivAt_id u).const_add t₀).hasDerivWithinAt
    have hH_comp : HasDerivWithinAt (fun v ↦ H (t₀ + v)) (-D (t₀ + u)) (Set.Ici 0) u :=
      ((hderiv (t₀ + u) (add_nonneg ht₀ hu0)).comp u hshift
        (fun _ hv ↦ add_nonneg ht₀ hv)).congr_deriv (mul_one _)
    have hexp : HasDerivWithinAt (fun v ↦ Real.exp (c₀ * v))
        (c₀ * Real.exp (c₀ * u)) (Set.Ici 0) u := by
      have hlin : HasDerivAt (fun v ↦ c₀ * v) c₀ u :=
        ((hasDerivAt_id u).const_mul c₀).congr_deriv (mul_one c₀)
      exact ((Real.hasDerivAt_exp (c₀ * u)).comp u hlin).hasDerivWithinAt.congr_deriv
        (mul_comm _ _)
    exact (hH_comp.mul hexp).congr_deriv (by dsimp only [DG]; ring)
  have hant := antitoneOn_of_hasDerivWithinAt_neg_nonneg hDG_nonneg hG_deriv
  have hle : G (t - t₀) ≤ G 0 :=
    hant (le_refl (0 : ℝ)) (sub_nonneg.mpr htt₀) (sub_nonneg.mpr htt₀)
  have hmul : H t * Real.exp (c₀ * (t - t₀)) ≤ H t₀ := by
    simpa [G, add_sub_cancel] using hle
  calc H t = H t * Real.exp (c₀ * (t - t₀)) * Real.exp (-c₀ * (t - t₀)) := by
        rw [mul_assoc, ← Real.exp_add]
        simp [neg_mul]
    _ ≤ H t₀ * Real.exp (-c₀ * (t - t₀)) :=
        mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg _)

/-- Once a dissipative trajectory enters the sublevel set `H t₀ ≤ q / c₀` at `t₀ ≥ 0`, small-
dissipation linear coercivity `D s ≤ q → c₀ * H s ≤ D s` forces `c₀ * H s ≤ D s` for all `s ≥ t₀`
and yields `H t ≤ H t₀ * exp (-c₀ * (t - t₀))` for every `t ≥ t₀`. -/
theorem exp_decay_from_sublevel {H D : ℝ → ℝ} {q c₀ t₀ t : ℝ}
    (hq : 0 < q) (hc₀ : 0 < c₀) (ht₀ : 0 ≤ t₀) (htt₀ : t₀ ≤ t)
    (hD_nonneg : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ D s)
    (hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt H (-D s) (Set.Ici 0) s)
    (hthresh : ∀ s ∈ Set.Ici (0 : ℝ), D s ≤ q → c₀ * H s ≤ D s)
    (hsub : H t₀ ≤ q / c₀) :
    H t ≤ H t₀ * Real.exp (-c₀ * (t - t₀)) := by
  have hunit : H t / q ≤ (H t₀ / q) * Real.exp (-c₀ * (t - t₀)) := by
    refine exp_decay_from_unit_sublevel (H := fun s ↦ H s / q) (D := fun s ↦ D s / q)
      hc₀ ht₀ htt₀ (fun s hs ↦ div_nonneg (hD_nonneg s hs) hq.le)
      (fun s hs ↦ ((hderiv s hs).div_const q).congr_deriv (by ring))
      (fun s hs hDs ↦ ?_) ?_
    · have hDq : D s ≤ q := (div_le_one hq).mp hDs
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hthresh s hs hDq) hq.le
    · rw [div_le_iff₀ hq, one_div_mul_eq_div]
      exact hsub
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hq] at hunit
  exact hunit

/-- For any nonnegative dissipative trajectory `H` on `[0, ∞)` satisfying the threshold coercivity
condition `D s ≤ q → c₀ * H s ≤ D s` with `q > 0` and `c₀ > 0`, there exists a time
`t₀ ∈ [0, H 0 / q]` at which `H t₀ ≤ q / c₀`. -/
theorem exists_sublevel_le_div {H D : ℝ → ℝ} {q c₀ : ℝ}
    (hq : 0 < q) (hc₀ : 0 < c₀)
    (hH_nonneg : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ H s)
    (hD_nonneg : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ D s)
    (hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt H (-D s) (Set.Ici 0) s)
    (hthresh : ∀ s ∈ Set.Ici (0 : ℝ), D s ≤ q → c₀ * H s ≤ D s) :
    ∃ t₀ ∈ Set.Icc (0 : ℝ) (H 0 / q), H t₀ ≤ q / c₀ := by
  let T : ℝ := H 0 / q
  have hT_nonneg : 0 ≤ T := div_nonneg (hH_nonneg 0 (le_refl 0)) hq.le
  refine ⟨T, ⟨hT_nonneg, le_rfl⟩, ?_⟩
  by_contra hnot
  have hHT_gt : q / c₀ < H T := lt_of_not_ge hnot
  have hant := antitoneOn_of_hasDerivWithinAt_neg_nonneg hD_nonneg hderiv
  have hH0_pos : 0 < H 0 :=
    (div_pos hq hc₀).trans_le (hHT_gt.le.trans (hant (le_refl 0) hT_nonneg hT_nonneg))
  have hT_pos : 0 < T := div_pos hH0_pos hq
  have hcont_Ici : ContinuousOn H (Set.Ici 0) :=
    fun s hs ↦ (hderiv s hs).continuousWithinAt
  have hcont : ContinuousOn H (Set.Icc 0 T) := hcont_Ici.mono (fun _ hs ↦ hs.1)
  have hderiv_Ioo : ∀ s ∈ Set.Ioo 0 T, HasDerivAt H (-D s) s :=
    fun s hs ↦ (hderiv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
  obtain ⟨c, hc_mem, hc_slope⟩ :=
    exists_hasDerivAt_eq_slope H (fun s ↦ -D s) hT_pos hcont hderiv_Ioo
  have hHc_gt : q / c₀ < H c :=
    hHT_gt.trans_le (hant hc_mem.1.le hT_nonneg hc_mem.2.le)
  have hDc_gt : q < D c := by
    by_contra hDc_not
    have hDc_le : D c ≤ q := le_of_not_gt hDc_not
    have hcH_le : c₀ * H c ≤ q := (hthresh c hc_mem.1.le hDc_le).trans hDc_le
    exact (not_le_of_gt hHc_gt) ((le_div_iff₀' hc₀).mpr hcH_le)
  have hHT_eq : H T = H 0 - D c * T := by
    have hmul : -D c * (T - 0) = H T - H 0 :=
      (eq_div_iff (sub_ne_zero.mpr hT_pos.ne')).mp hc_slope
    linarith
  have hqT : q * T = H 0 := mul_div_cancel₀ (H 0) hq.ne'
  have hDcT : H 0 < D c * T := by
    rw [← hqT]
    exact mul_lt_mul_of_pos_right hDc_gt hT_pos
  linarith [hH_nonneg T hT_nonneg]

private lemma exp_decay_combine_bound {H D : ℝ → ℝ} {q c₀ t₀ t : ℝ}
    (hc₀ : 0 < c₀) (ht₀_nonneg : 0 ≤ t₀) (ht₀_le : t₀ ≤ H 0 / q)
    (hHt₀_nonneg : 0 ≤ H t₀)
    (hD_nonneg : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ D s)
    (hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt H (-D s) (Set.Ici 0) s)
    (hdecay : H t ≤ H t₀ * Real.exp (-c₀ * (t - t₀))) :
    H t ≤ H 0 * Real.exp (c₀ * H 0 / q) * Real.exp (-c₀ * t) := by
  have hant := antitoneOn_of_hasDerivWithinAt_neg_nonneg hD_nonneg hderiv
  have hHt₀_le : H t₀ ≤ H 0 := hant (le_refl 0) ht₀_nonneg ht₀_nonneg
  have hexp_le :
      Real.exp (-c₀ * (t - t₀)) ≤ Real.exp (c₀ * H 0 / q) * Real.exp (-c₀ * t) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmul : c₀ * t₀ ≤ c₀ * H 0 / q := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ht₀_le hc₀.le
    linarith
  calc H t ≤ H t₀ * Real.exp (-c₀ * (t - t₀)) := hdecay
    _ ≤ H 0 * (Real.exp (c₀ * H 0 / q) * Real.exp (-c₀ * t)) :=
        mul_le_mul hHt₀_le hexp_le (Real.exp_nonneg _) (hHt₀_nonneg.trans hHt₀_le)
    _ = H 0 * Real.exp (c₀ * H 0 / q) * Real.exp (-c₀ * t) := (mul_assoc _ _ _).symm

/-- Exponential decay on `[0, ∞)` for a nonnegative trajectory `H` with right-interval derivative
`-D` satisfying small-dissipation linear coercivity `D s ≤ q → c₀ * H s ≤ D s`: for all
`t ≥ H 0 / q`, `H t ≤ H 0 * exp (c₀ * H 0 / q) * exp (-c₀ * t)`. -/
theorem exp_decay_of_hasDerivWithinAt {H D : ℝ → ℝ} {q c₀ : ℝ}
    (hq : 0 < q) (hc₀ : 0 < c₀)
    (hH_nonneg : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ H s)
    (hD_nonneg : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ D s)
    (hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt H (-D s) (Set.Ici 0) s)
    (hthresh : ∀ s ∈ Set.Ici (0 : ℝ), D s ≤ q → c₀ * H s ≤ D s)
    {t : ℝ} (ht : H 0 / q ≤ t) :
    H t ≤ H 0 * Real.exp (c₀ * H 0 / q) * Real.exp (-c₀ * t) := by
  obtain ⟨t₀, ⟨ht₀_nonneg, ht₀_le⟩, hsub⟩ :=
    exists_sublevel_le_div hq hc₀ hH_nonneg hD_nonneg hderiv hthresh
  have htt₀ : t₀ ≤ t := ht₀_le.trans ht
  have hdecay := exp_decay_from_sublevel hq hc₀ ht₀_nonneg htt₀ hD_nonneg hderiv hthresh hsub
  exact exp_decay_combine_bound hc₀ ht₀_nonneg ht₀_le (hH_nonneg t₀ ht₀_nonneg)
    hD_nonneg hderiv hdecay

/-! ### 2. `C¹` / `C⁰` Threshold-Dissipation Exponential Decay on `[0, ∞)` -/

/-- If `H : ℝ → ℝ` is `C¹` and nonnegative on `[0, ∞)`, `D : ℝ → ℝ` is continuous and nonnegative
on `[0, ∞)`, `-derivWithin H (Set.Ici 0) t = D t` on `[0, ∞)`, and `D t ≤ q → c₀ * H t ≤ D t` for
positive constants `q, c₀ > 0`, then `H t ≤ H 0 * exp (c₀ * H 0 / q) * exp (-c₀ * t)` for every
`t ≥ H 0 / q`. -/
theorem exp_decay_of_threshold_dissipation {H D : ℝ → ℝ} {q c₀ : ℝ}
    (hH_c1 : ContDiffOn ℝ 1 H (Set.Ici 0))
    (hD_cont : ContinuousOn D (Set.Ici 0))
    (hH_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ H t)
    (hD_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ D t)
    (hode : ∀ t ∈ Set.Ici (0 : ℝ), -derivWithin H (Set.Ici 0) t = D t)
    (hq : 0 < q) (hc₀ : 0 < c₀)
    (hthresh : ∀ t ∈ Set.Ici (0 : ℝ), D t ≤ q → c₀ * H t ≤ D t)
    {t : ℝ} (ht : H 0 / q ≤ t) :
    H t ≤ H 0 * Real.exp (c₀ * H 0 / q) * Real.exp (-c₀ * t) := by
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt H (-D s) (Set.Ici 0) s := by
    intro s hs
    have hd := (hH_c1.differentiableOn one_ne_zero s hs).hasDerivWithinAt
    exact hd.congr_deriv (neg_eq_iff_eq_neg.mp (hode s hs))
  let T : ℝ := H 0 / q
  have hT_nonneg : 0 ≤ T := div_nonneg (hH_nonneg 0 (le_refl 0)) hq.le
  have hHT_sub : H T ≤ q / c₀ := by
    by_contra hnot
    have hHT_gt : q / c₀ < H T := lt_of_not_ge hnot
    have hant := antitoneOn_of_hasDerivWithinAt_neg_nonneg hD_nonneg hderiv
    have hH0_pos : 0 < H 0 :=
      (div_pos hq hc₀).trans_le (hHT_gt.le.trans (hant (le_refl 0) hT_nonneg hT_nonneg))
    have hT_pos : 0 < T := div_pos hH0_pos hq
    have hsub_Icc : Set.Icc (0 : ℝ) T ⊆ Set.Ici 0 := fun _ hs ↦ hs.1
    have hD_Icc : ContinuousOn D (Set.Icc 0 T) := hD_cont.mono hsub_Icc
    have hH_Icc : ContinuousOn H (Set.Icc 0 T) := hH_c1.continuousOn.mono hsub_Icc
    have hderiv_Ioo : ∀ s ∈ Set.Ioo 0 T, HasDerivAt H (-D s) s :=
      fun s hs ↦ (hderiv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
    have hint_negD : IntervalIntegrable (fun s ↦ -D s) volume 0 T :=
      hD_Icc.neg.intervalIntegrable_of_Icc hT_pos.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT_pos.le
      hH_Icc hderiv_Ioo hint_negD
    have hint_eq : ∫ s in (0 : ℝ)..T, D s = H 0 - H T := by
      have hneg : ∫ s in (0 : ℝ)..T, -D s = -(∫ s in (0 : ℝ)..T, D s) :=
        intervalIntegral.integral_neg
      linarith
    have hD_gt_on : ∀ s ∈ Set.Icc 0 T, q < D s := by
      intro s hs
      have hHs_gt : q / c₀ < H s := hHT_gt.trans_le (hant hs.1 hT_nonneg hs.2)
      by_contra hDs_not
      have hDs_le : D s ≤ q := le_of_not_gt hDs_not
      have hcH_le : c₀ * H s ≤ q := (hthresh s hs.1 hDs_le).trans hDs_le
      exact (not_le_of_gt hHs_gt) ((le_div_iff₀' hc₀).mpr hcH_le)
    have hlt_int : (∫ _ in (0 : ℝ)..T, q) < ∫ s in (0 : ℝ)..T, D s :=
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT_pos
        continuousOn_const hD_Icc (fun s hs ↦ (hD_gt_on s ⟨hs.1.le, hs.2⟩).le)
        ⟨0, ⟨le_refl 0, hT_pos.le⟩, hD_gt_on 0 ⟨le_refl 0, hT_pos.le⟩⟩
    have hconst_int : (∫ _ in (0 : ℝ)..T, q) = H 0 := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm,
        mul_div_cancel₀ (H 0) hq.ne']
    linarith [hH_nonneg T hT_nonneg]
  have hdecay :=
    exp_decay_from_sublevel hq hc₀ hT_nonneg ht hD_nonneg hderiv hthresh hHT_sub
  exact exp_decay_combine_bound hc₀ hT_nonneg le_rfl (hH_nonneg T hT_nonneg)
    hD_nonneg hderiv hdecay

/-! ### 3. Time-Shifted Threshold-Dissipation Exponential Decay on `[t₀, ∞)` -/

/-- Time-shifted `HasDerivWithinAt` version on `[t₀, ∞)`: if `H, D ≥ 0` on `[t₀, ∞)` satisfy
`HasDerivWithinAt H (-D s) (Set.Ici t₀) s` and `D s ≤ q → c₀ * H s ≤ D s` for `q, c₀ > 0`, then
`H t ≤ H t₀ * exp (c₀ * H t₀ / q) * exp (-c₀ * (t - t₀))` for all `t ≥ t₀ + H t₀ / q`. -/
theorem exp_decay_of_hasDerivWithinAt_shift {H D : ℝ → ℝ} {t₀ q c₀ : ℝ}
    (hq : 0 < q) (hc₀ : 0 < c₀)
    (hH_nonneg : ∀ s ∈ Set.Ici t₀, 0 ≤ H s)
    (hD_nonneg : ∀ s ∈ Set.Ici t₀, 0 ≤ D s)
    (hderiv : ∀ s ∈ Set.Ici t₀, HasDerivWithinAt H (-D s) (Set.Ici t₀) s)
    (hthresh : ∀ s ∈ Set.Ici t₀, D s ≤ q → c₀ * H s ≤ D s)
    {t : ℝ} (ht : t₀ + H t₀ / q ≤ t) :
    H t ≤ H t₀ * Real.exp (c₀ * H t₀ / q) * Real.exp (-c₀ * (t - t₀)) := by
  have hmaps : Set.MapsTo (fun u : ℝ ↦ t₀ + u) (Set.Ici 0) (Set.Ici t₀) :=
    fun u (hu : 0 ≤ u) ↦ le_add_of_nonneg_right hu
  have hderiv_shift :
      ∀ u ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun v ↦ H (t₀ + v)) (-D (t₀ + u)) (Set.Ici 0) u := by
    intro u hu
    have hlin : HasDerivWithinAt (fun v ↦ t₀ + v) 1 (Set.Ici 0) u :=
      ((hasDerivAt_id u).const_add t₀).hasDerivWithinAt
    exact ((hderiv (t₀ + u) (hmaps hu)).comp u hlin hmaps).congr_deriv (mul_one _)
  have hht : H (t₀ + 0) / q ≤ t - t₀ := by
    rw [add_zero]
    linarith
  have hres := exp_decay_of_hasDerivWithinAt (H := fun u ↦ H (t₀ + u))
    (D := fun u ↦ D (t₀ + u)) hq hc₀ (fun u hu ↦ hH_nonneg (t₀ + u) (hmaps hu))
    (fun u hu ↦ hD_nonneg (t₀ + u) (hmaps hu)) hderiv_shift
    (fun u hu ↦ hthresh (t₀ + u) (hmaps hu)) hht
  simpa [add_sub_cancel] using hres

/-- Time-shifted `C¹` / `C⁰` version on `[t₀, ∞)`: if `H` is `C¹` and nonnegative on `[t₀, ∞)`,
`D` is continuous and nonnegative on `[t₀, ∞)`, `-derivWithin H (Set.Ici t₀) s = D s`, and
`D s ≤ q → c₀ * H s ≤ D s` for `q, c₀ > 0`, then
`H t ≤ H t₀ * exp (c₀ * H t₀ / q) * exp (-c₀ * (t - t₀))` for all `t ≥ t₀ + H t₀ / q`. -/
theorem exp_decay_of_threshold_dissipation_shift {H D : ℝ → ℝ} {t₀ q c₀ : ℝ}
    (hH_c1 : ContDiffOn ℝ 1 H (Set.Ici t₀))
    (hD_cont : ContinuousOn D (Set.Ici t₀))
    (hH_nonneg : ∀ s ∈ Set.Ici t₀, 0 ≤ H s)
    (hD_nonneg : ∀ s ∈ Set.Ici t₀, 0 ≤ D s)
    (hode : ∀ s ∈ Set.Ici t₀, -derivWithin H (Set.Ici t₀) s = D s)
    (hq : 0 < q) (hc₀ : 0 < c₀)
    (hthresh : ∀ s ∈ Set.Ici t₀, D s ≤ q → c₀ * H s ≤ D s)
    {t : ℝ} (ht : t₀ + H t₀ / q ≤ t) :
    H t ≤ H t₀ * Real.exp (c₀ * H t₀ / q) * Real.exp (-c₀ * (t - t₀)) := by
  have hmaps : Set.MapsTo (fun u : ℝ ↦ t₀ + u) (Set.Ici 0) (Set.Ici t₀) :=
    fun u (hu : 0 ≤ u) ↦ le_add_of_nonneg_right hu
  have hH_c1_shift : ContDiffOn ℝ 1 (fun u ↦ H (t₀ + u)) (Set.Ici 0) :=
    hH_c1.comp (contDiffOn_const.add contDiffOn_id) hmaps
  have hD_cont_shift : ContinuousOn (fun u ↦ D (t₀ + u)) (Set.Ici 0) :=
    hD_cont.comp (continuousOn_const.add continuousOn_id) hmaps
  have hode_shift :
      ∀ u ∈ Set.Ici (0 : ℝ), -derivWithin (fun v ↦ H (t₀ + v)) (Set.Ici 0) u = D (t₀ + u) := by
    intro u hu
    have hlin : HasDerivWithinAt (fun v ↦ t₀ + v) 1 (Set.Ici 0) u :=
      ((hasDerivAt_id u).const_add t₀).hasDerivWithinAt
    have hd_base : HasDerivWithinAt H (-D (t₀ + u)) (Set.Ici t₀) (t₀ + u) := by
      have hd := (hH_c1.differentiableOn one_ne_zero (t₀ + u) (hmaps hu)).hasDerivWithinAt
      exact hd.congr_deriv (neg_eq_iff_eq_neg.mp (hode (t₀ + u) (hmaps hu)))
    have hd_comp : HasDerivWithinAt (fun v ↦ H (t₀ + v)) (-D (t₀ + u)) (Set.Ici 0) u :=
      (hd_base.comp u hlin hmaps).congr_deriv (mul_one _)
    rw [hd_comp.derivWithin (uniqueDiffOn_Ici 0 u hu), neg_neg]
  have hht : H (t₀ + 0) / q ≤ t - t₀ := by
    rw [add_zero]
    linarith
  have hres := exp_decay_of_threshold_dissipation hH_c1_shift hD_cont_shift
    (fun u hu ↦ hH_nonneg (t₀ + u) (hmaps hu)) (fun u hu ↦ hD_nonneg (t₀ + u) (hmaps hu))
    hode_shift hq hc₀ (fun u hu ↦ hthresh (t₀ + u) (hmaps hu)) hht
  simpa [add_sub_cancel] using hres

/-! ### 4. Intended-Domain Two-Phase Witness and Polynomial-Decay Counterexample -/

/-- Explicit non-degenerate two-phase `C¹` energy-dissipation pair
`H t = if t ≤ 1 then 2 - t else exp (1 - t)` and `D t = if t ≤ 1 then 1 else exp (1 - t)`
satisfying all hypotheses of `exp_decay_of_threshold_dissipation`, starting strictly above the
sublevel threshold (`q / c₀ < H 0`) in a constant-dissipation linear-decay regime on `[0, 1]` and
entering the sub-threshold exponential-decay regime `D t ≤ q` on `[1, ∞)`. -/
theorem exists_two_phase_threshold_decay_witness :
    ∃ (H D : ℝ → ℝ) (q c₀ : ℝ),
      0 < q ∧ 0 < c₀ ∧ q / c₀ < H 0 ∧
      (∀ t, H t = if t ≤ 1 then 2 - t else Real.exp (1 - t)) ∧
      (∀ t, D t = if t ≤ 1 then 1 else Real.exp (1 - t)) ∧
      ContDiffOn ℝ 1 H (Set.Ici 0) ∧
      ContinuousOn D (Set.Ici 0) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), 0 < H t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), 0 < D t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), -derivWithin H (Set.Ici 0) t = D t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), D t ≤ q → c₀ * H t ≤ D t) ∧
      (∃ t₂ ∈ Set.Ici (0 : ℝ), D t₂ ≤ q) ∧
      ∀ t : ℝ, H 0 / q ≤ t →
        H t ≤ H 0 * Real.exp (c₀ * H 0 / q) * Real.exp (-c₀ * t) := by
  let H : ℝ → ℝ := fun t ↦ if t ≤ 1 then 2 - t else Real.exp (1 - t)
  let D : ℝ → ℝ := fun t ↦ if t ≤ 1 then 1 else Real.exp (1 - t)
  have hH_le : ∀ s ≤ (1 : ℝ), H s = 2 - s := fun s hs ↦ by simp [H, hs]
  have hH_ge : ∀ s : ℝ, 1 ≤ s → H s = Real.exp (1 - s) := fun s hs ↦ by
    dsimp only [H]
    split_ifs with h1
    · have hs1 : s = 1 := le_antisymm h1 hs
      rw [hs1]
      norm_num
    · rfl
  have hD_le : ∀ s ≤ (1 : ℝ), D s = 1 := fun s hs ↦ by simp [D, hs]
  have hD_ge : ∀ s : ℝ, 1 ≤ s → D s = Real.exp (1 - s) := fun s hs ↦ by
    dsimp only [D]
    split_ifs with h1
    · have hs1 : s = 1 := le_antisymm h1 hs
      rw [hs1]
      norm_num
    · rfl
  have hD_cont_all : Continuous D := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    rcases lt_trichotomy t 1 with ht | rfl | ht
    · have hc : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) t := continuousAt_const
      refine hc.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact hD_le s (le_of_lt hs)
    · rw [← continuousWithinAt_univ, ← Iic_union_Ici (a := (1 : ℝ))]
      refine ContinuousWithinAt.union ?_ ?_
      · have hc : ContinuousWithinAt (fun _ : ℝ ↦ (1 : ℝ)) (Set.Iic 1) 1 :=
          continuousWithinAt_const
        exact hc.congr (fun s hs ↦ hD_le s hs) (hD_le 1 le_rfl)
      · have hexp : ContinuousWithinAt (fun s : ℝ ↦ Real.exp (1 - s)) (Set.Ici 1) 1 :=
          (Real.continuous_exp.comp (continuous_const.sub continuous_id)).continuousWithinAt
        exact hexp.congr (fun s hs ↦ hD_ge s hs) (hD_ge 1 le_rfl)
    · have hexp : ContinuousAt (fun s : ℝ ↦ Real.exp (1 - s)) t :=
        (Real.continuous_exp.comp (continuous_const.sub continuous_id)).continuousAt
      refine hexp.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hD_ge s (le_of_lt hs)
  have hH_deriv_all : ∀ t : ℝ, HasDerivAt H (-D t) t := by
    intro t
    have hexp_deriv : ∀ u : ℝ,
        HasDerivAt (fun s : ℝ ↦ Real.exp (1 - s)) (-Real.exp (1 - u)) u := by
      intro u
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) u :=
        ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
      exact ((Real.hasDerivAt_exp (1 - u)).comp u hlin).congr_deriv (by ring)
    have hlin2 : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) u := fun u ↦
      ((hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
    rcases lt_trichotomy t 1 with ht | rfl | ht
    · have heq : H =ᶠ[𝓝 t] fun s : ℝ ↦ 2 - s := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        exact hH_le s (le_of_lt hs)
      rw [hD_le t (le_of_lt ht)]
      exact (hlin2 t).congr_of_eventuallyEq heq
    · rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 : ℝ)), hD_le 1 le_rfl]
      have hleft : HasDerivWithinAt H (-1) (Set.Iic 1) 1 :=
        (hlin2 1).hasDerivWithinAt.congr (fun s hs ↦ hH_le s hs) (hH_le 1 le_rfl)
      have hright : HasDerivWithinAt H (-1) (Set.Ici 1) 1 := by
        have hr : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (1 - s)) (-1) (Set.Ici 1) 1 :=
          (hexp_deriv 1).hasDerivWithinAt.congr_deriv (by norm_num)
        exact hr.congr (fun s hs ↦ hH_ge s hs) (hH_ge 1 le_rfl)
      exact hleft.union hright
    · have heq : H =ᶠ[𝓝 t] fun s : ℝ ↦ Real.exp (1 - s) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact hH_ge s (le_of_lt hs)
      rw [hD_ge t (le_of_lt ht)]
      exact (hexp_deriv t).congr_of_eventuallyEq heq
  have hH_c1 : ContDiffOn ℝ 1 H (Set.Ici 0) := by
    have hdiff : Differentiable ℝ H := fun t ↦ (hH_deriv_all t).differentiableAt
    have hderiv_eq : deriv H = fun t ↦ -D t := funext fun t ↦ (hH_deriv_all t).deriv
    exact (contDiff_one_iff_deriv.mpr ⟨hdiff, hderiv_eq ▸ hD_cont_all.neg⟩).contDiffOn
  have hD_cont : ContinuousOn D (Set.Ici 0) := hD_cont_all.continuousOn
  have hH_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < H t := by
    intro t _
    dsimp only [H]
    split_ifs with hle
    · linarith
    · exact Real.exp_pos _
  have hD_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < D t := by
    intro t _
    dsimp only [D]
    split_ifs with hle
    · norm_num
    · exact Real.exp_pos _
  have hode : ∀ t ∈ Set.Ici (0 : ℝ), -derivWithin H (Set.Ici 0) t = D t := by
    intro t ht
    rw [((hH_deriv_all t).hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici 0 t ht), neg_neg]
  have hthresh : ∀ t ∈ Set.Ici (0 : ℝ), D t ≤ (1 / 2 : ℝ) → (1 : ℝ) * H t ≤ D t := by
    intro t _ hDt
    dsimp only [H, D] at hDt ⊢
    split_ifs at hDt ⊢ with hle
    · norm_num at hDt
    · linarith
  have hactive : ∃ t₂ ∈ Set.Ici (0 : ℝ), D t₂ ≤ (1 / 2 : ℝ) := by
    refine ⟨2, by norm_num, ?_⟩
    rw [hD_ge 2 (by norm_num), show (1 : ℝ) - 2 = -1 by ring, Real.exp_neg]
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num), one_div, inv_inv]
    exact hexp1
  have hH0_gt : (1 / 2 : ℝ) / 1 < H 0 := by
    rw [hH_le 0 (by norm_num)]
    norm_num
  refine ⟨H, D, 1 / 2, 1, by norm_num, by norm_num, hH0_gt,
    fun _ ↦ rfl, fun _ ↦ rfl, hH_c1, hD_cont, hH_pos, hD_pos, hode, hthresh, hactive, ?_⟩
  intro t ht
  exact exp_decay_of_threshold_dissipation hH_c1 hD_cont
    (fun s hs ↦ (hH_pos s hs).le) (fun s hs ↦ (hD_pos s hs).le)
    hode (by norm_num) (by norm_num) hthresh ht

/-- Sharpness counterexample showing that positivity and smoothness of `(H, D)` with `-H' = D` do
not imply exponential decay when the small-dissipation linear coercivity hypothesis is omitted:
`H t = (1 + t)⁻¹` and `D t = ((1 + t) ^ 2)⁻¹` satisfy `D = H ^ 2` on `[0, ∞)` and decay only
algebraically, dominating `C * exp (-c₀ * t)` at large times for every `c₀ > 0` and `C > 0`. -/
theorem exists_polynomial_decay_without_threshold :
    ∃ H D : ℝ → ℝ,
      (∀ t, H t = (1 + t)⁻¹) ∧
      (∀ t, D t = ((1 + t) ^ 2)⁻¹) ∧
      ContDiffOn ℝ 1 H (Set.Ici 0) ∧
      ContinuousOn D (Set.Ici 0) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), 0 < H t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), 0 < D t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), -derivWithin H (Set.Ici 0) t = D t) ∧
      ∀ c₀ > 0, ∀ C > 0, ∃ t ∈ Set.Ici (0 : ℝ), C * Real.exp (-c₀ * t) < H t := by
  let H : ℝ → ℝ := fun t ↦ (1 + t)⁻¹
  let D : ℝ → ℝ := fun t ↦ ((1 + t) ^ 2)⁻¹
  have h1t_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < 1 + t := fun t (ht : 0 ≤ t) ↦ by linarith
  have hH_c1 : ContDiffOn ℝ 1 H (Set.Ici 0) :=
    (contDiffOn_const.add contDiffOn_id).inv fun t ht ↦ (h1t_pos t ht).ne'
  have hD_cont : ContinuousOn D (Set.Ici 0) :=
    ((continuousOn_const.add continuousOn_id).pow 2).inv₀
      fun t ht ↦ pow_ne_zero 2 (h1t_pos t ht).ne'
  have hH_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < H t :=
    fun t ht ↦ inv_pos.mpr (h1t_pos t ht)
  have hD_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < D t :=
    fun t ht ↦ inv_pos.mpr (pow_pos (h1t_pos t ht) 2)
  have hode : ∀ t ∈ Set.Ici (0 : ℝ), -derivWithin H (Set.Ici 0) t = D t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t :=
      (hasDerivAt_id t).const_add (1 : ℝ)
    have hinv : HasDerivWithinAt H (-1 / (1 + t) ^ 2) (Set.Ici 0) t :=
      (hlin.inv (h1t_pos t ht).ne').hasDerivWithinAt
    rw [hinv.derivWithin (uniqueDiffOn_Ici 0 t ht)]
    simp [D, neg_div, one_div]
  refine ⟨H, D, fun _ ↦ rfl, fun _ ↦ rfl, hH_c1, hD_cont, hH_pos, hD_pos, hode, ?_⟩
  intro c₀ hc₀ C hC
  let t : ℝ := max 1 (8 * C / c₀ ^ 2)
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht_nonneg : 0 ≤ t := by linarith
  have ht_bound : 8 * C / c₀ ^ 2 ≤ t := le_max_right _ _
  refine ⟨t, ht_nonneg, ?_⟩
  have hc0_sq_pos : 0 < c₀ ^ 2 := sq_pos_of_pos hc₀
  have h8C : 8 * C ≤ c₀ ^ 2 * t := by
    have hmul := mul_le_mul_of_nonneg_left ht_bound hc0_sq_pos.le
    rwa [mul_div_cancel₀ _ hc0_sq_pos.ne'] at hmul
  have hquad_dom : C * (1 + t) < 1 + c₀ * t + (c₀ * t / 2) ^ 2 := by
    have h1t_le : C * (1 + t) ≤ 2 * C * t := by nlinarith
    have hsq_ge : 2 * C * t ≤ (c₀ * t / 2) ^ 2 := by
      have hrew : (c₀ * t / 2) ^ 2 = (c₀ ^ 2 * t) * t / 4 := by ring
      rw [hrew]
      nlinarith
    have hpos_lin : 0 < 1 + c₀ * t := by positivity
    linarith
  have hexp_half : 1 + c₀ * t / 2 ≤ Real.exp (c₀ * t / 2) := by
    linarith [Real.add_one_le_exp (c₀ * t / 2)]
  have hexp_quad : 1 + c₀ * t + (c₀ * t / 2) ^ 2 ≤ Real.exp (c₀ * t) := by
    have hnonneg : 0 ≤ 1 + c₀ * t / 2 := by positivity
    have hsq : (1 + c₀ * t / 2) ^ 2 ≤ Real.exp (c₀ * t / 2) * Real.exp (c₀ * t / 2) := by
      rw [sq]
      exact mul_le_mul hexp_half hexp_half hnonneg (Real.exp_nonneg _)
    calc 1 + c₀ * t + (c₀ * t / 2) ^ 2 = (1 + c₀ * t / 2) ^ 2 := by ring
      _ ≤ Real.exp (c₀ * t / 2) * Real.exp (c₀ * t / 2) := hsq
      _ = Real.exp (c₀ * t) := by rw [← Real.exp_add]; ring_nf
  have hlt_exp : C * (1 + t) < Real.exp (c₀ * t) := hquad_dom.trans_le hexp_quad
  have h1t_pos' : 0 < 1 + t := by linarith
  have hexp_neg : C * Real.exp (-c₀ * t) = C / Real.exp (c₀ * t) := by
    rw [neg_mul, Real.exp_neg, div_eq_mul_inv]
  rw [hexp_neg, div_lt_iff₀ (Real.exp_pos _)]
  have hdiv : C < Real.exp (c₀ * t) * (1 + t)⁻¹ := (lt_div_iff₀ h1t_pos').mpr hlt_exp
  simpa [H, mul_comm] using hdiv

end Papers.arxiv_2401_02877

end
