module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Karagodin, Yury Polyanskiy, Philippe
   Rigollet, "Clustering in Causal Attention Masking", arXiv:2411.04990 (v1),
   https://arxiv.org/abs/2411.04990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04990.SequentialGradientDefs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Counterexample to `Lemma \ref{lemma:convergence}` under $C^1$ Energy Regularity

Explicit $n = 2$, $2\pi$-periodic causal sequential gradient-like system `(c1CounterexampleE,
c1CounterexampleZ)` satisfying every stated hypothesis of `Lemma \ref{lemma:convergence}`
(`main_arxiv.tex:765-777`) — $E_k, Z_k \in C^1$, $Z_k \in (1/2, 2)$, isolated 1D critical points,
and hyperbolic dichotomy at all prefix equilibria — whose trajectories from an open rectangle
$S \subset \mathbb{R}^2$ of positive Lebesgue measure slide onto $\phi_1 = 0$ and converge to the
strongly unstable equilibrium $(0, 0)$.

## Source correspondence & errata

Addresses `Lemma \ref{lemma:convergence}` (`main_arxiv.tex`, line
771 vs. lines 1655 and 1678).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_04990

open Filter MeasureTheory Metric Real Set Topology
open scoped BigOperators ContDiff ENNReal NNReal

section C1CutoffAndPotential

private lemma hasDerivAt_posPartSq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ max 0 s ^ 2) (2 * max 0 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simpa [max_eq_left ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds ht] with s hs; simp [max_eq_left hs.le])
  · simp only [max_self, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
    have ht0 : Filter.Tendsto (fun s : ℝ ↦ |s|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero (g := fun s : ℝ ↦ |s|) (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) ht0
    by_cases hs : s ≤ 0
    · simp [slope_def_field, max_eq_left hs]
    · have hp : 0 < s := lt_of_not_ge hs
      rw [slope_def_field, max_eq_right hp.le, max_self, zero_pow two_ne_zero, sub_zero,
        sub_zero, sq, mul_div_cancel_right₀ _ hp.ne', Real.norm_eq_abs]
  · simpa [max_eq_right ht.le] using (hasDerivAt_pow 2 t).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds ht] with s hs; simp [max_eq_right hs.le])

private lemma contDiff_posPartSq : ContDiff ℝ 1 (fun s : ℝ ↦ max 0 s ^ 2) :=
  contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_posPartSq t).differentiableAt, by
    rw [show deriv (fun s : ℝ ↦ max 0 s ^ 2) = fun t ↦ 2 * max 0 t from
      funext fun t ↦ (hasDerivAt_posPartSq t).deriv]
    exact continuous_const.mul (continuous_const.max continuous_id)⟩

private def smoothUnitStep (t : ℝ) : ℝ :=
  2 * max 0 t ^ 2 - 4 * max 0 (t - 1 / 2) ^ 2 + 2 * max 0 (t - 1) ^ 2

private lemma smoothUnitStep_eq_zero {t : ℝ} (ht : t ≤ 0) : smoothUnitStep t = 0 := by
  rw [smoothUnitStep, max_eq_left ht, max_eq_left (by linarith : t - 1 / 2 ≤ 0),
    max_eq_left (by linarith : t - 1 ≤ 0)]; ring

private lemma smoothUnitStep_eq_one {t : ℝ} (ht : 1 ≤ t) : smoothUnitStep t = 1 := by
  rw [smoothUnitStep, max_eq_right (by linarith : 0 ≤ t),
    max_eq_right (by linarith : 0 ≤ t - 1 / 2), max_eq_right (by linarith : 0 ≤ t - 1)]; ring

private lemma smoothUnitStep_bounds (t : ℝ) : 0 ≤ smoothUnitStep t ∧ smoothUnitStep t ≤ 1 := by
  rcases le_or_gt t 0 with h0 | h0
  · simp [smoothUnitStep_eq_zero h0]
  · rcases le_or_gt t (1 / 2) with h12 | h12
    · rw [smoothUnitStep, max_eq_right h0.le, max_eq_left (by linarith : t - 1 / 2 ≤ 0),
        max_eq_left (by linarith : t - 1 ≤ 0)]; exact ⟨by nlinarith, by nlinarith⟩
    · rcases le_or_gt t 1 with h1 | h1
      · rw [smoothUnitStep, max_eq_right h0.le, max_eq_right (by linarith : 0 ≤ t - 1 / 2),
          max_eq_left (by linarith : t - 1 ≤ 0)]; exact ⟨by nlinarith, by nlinarith⟩
      · simp [smoothUnitStep_eq_one h1.le]

/-- Smooth $C^1$ $2\pi$-periodic cutoff vanishing when `sin x ≤ 1/2` and `1` on `[π/3, 2π/3]`. -/
def c1CounterexampleCutoff (x : ℝ) : ℝ := smoothUnitStep (4 * (Real.sin x - 1 / 2))

/-- Definitional unfolding of `c1CounterexampleCutoff`. -/
theorem c1CounterexampleCutoff_def (x : ℝ) :
    c1CounterexampleCutoff x =
      2 * max 0 (4 * (Real.sin x - 1 / 2)) ^ 2 -
        4 * max 0 (4 * (Real.sin x - 1 / 2) - 1 / 2) ^ 2 +
        2 * max 0 (4 * (Real.sin x - 1 / 2) - 1) ^ 2 := by
  rw [c1CounterexampleCutoff, smoothUnitStep]

private lemma c1CounterexampleCutoff_eq_one_on_Icc {x : ℝ}
    (hx : x ∈ Icc (Real.pi / 3) (2 * Real.pi / 3)) : c1CounterexampleCutoff x = 1 := by
  have hsin3 : (3 / 4 : ℝ) ≤ Real.sin (Real.pi / 3) := by
    rw [Real.sin_pi_div_three]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hsin_ge : (3 / 4 : ℝ) ≤ Real.sin x := by
    rcases le_or_gt x (Real.pi / 2) with hle | hgt
    · exact hsin3.trans (Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [hx.1, Real.pi_pos], hle⟩ hx.1)
    · have hmono := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [hx.2, Real.pi_pos], by linarith [hgt]⟩
        (by linarith [hx.2] : Real.pi / 3 ≤ Real.pi - x)
      rw [Real.sin_pi_sub] at hmono; exact hsin3.trans hmono
  exact smoothUnitStep_eq_one (by linarith)

private def wHalf (y : ℝ) : ℝ := (1 - Real.cos y) / 2

private lemma continuous_wHalf : Continuous wHalf :=
  (continuous_const.sub Real.continuous_cos).div_const 2

private lemma wHalf_bounds (y : ℝ) : 0 ≤ wHalf y ∧ wHalf y ≤ 1 := by
  dsimp [wHalf]; constructor <;> linarith [Real.neg_one_le_cos y, Real.cos_le_one y]

/-- Periodic $C^1$ singular driving potential
$H(y) = 4(w(y)^{1/4} - \arctan(w(y)^{1/4}))$ with $w(y) = (1 - \cos y)/2$. -/
def c1CounterexampleH (y : ℝ) : ℝ :=
  4 * ((wHalf y) ^ (1 / 4 : ℝ) - Real.arctan ((wHalf y) ^ (1 / 4 : ℝ)))

/-- Definitional unfolding of `c1CounterexampleH`. -/
theorem c1CounterexampleH_def (y : ℝ) :
    c1CounterexampleH y =
      4 * (((1 - Real.cos y) / 2) ^ (1 / 4 : ℝ) -
        Real.arctan (((1 - Real.cos y) / 2) ^ (1 / 4 : ℝ))) := by
  rw [c1CounterexampleH, wHalf]

private def c1CounterexampleHDeriv (y : ℝ) : ℝ :=
  if wHalf y = 0 then 0
  else ((wHalf y) ^ (-(1 / 4 : ℝ)) * Real.sin y) / (2 * (1 + (wHalf y) ^ (1 / 2 : ℝ)))

private lemma id_sub_arctan_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u - Real.arctan u ∧ u - Real.arctan u ≤ u ^ 3 / 3 := by
  have hd1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t - Real.arctan t) (1 - 1 / (1 + x ^ 2)) x :=
    fun x ↦ (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
  have hd2 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3 - (t - Real.arctan t))
      (3 * x ^ 2 / 3 - (1 - 1 / (1 + x ^ 2))) x :=
    fun x ↦ ((hasDerivAt_pow 3 x).div_const 3).sub (hd1 x)
  have h1 : MonotoneOn (fun t : ℝ ↦ t - Real.arctan t) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_id.sub Real.continuous_arctan).continuousOn
      (fun x _ ↦ (hd1 x).differentiableAt.differentiableWithinAt) fun x _ ↦ by
      rw [(hd1 x).deriv, sub_nonneg, one_div, inv_le_one_iff₀]
      exact Or.inr (by linarith [sq_nonneg x])
  have h2 : MonotoneOn (fun t : ℝ ↦ t ^ 3 / 3 - (t - Real.arctan t)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (((continuous_pow 3).div_const 3).sub (continuous_id.sub Real.continuous_arctan)).continuousOn
      (fun x _ ↦ (hd2 x).differentiableAt.differentiableWithinAt) fun x _ ↦ by
      rw [(hd2 x).deriv]
      have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
      rw [show 3 * x ^ 2 / 3 - (1 - 1 / (1 + x ^ 2)) = x ^ 4 / (1 + x ^ 2) by
        field_simp [hpos.ne']; ring]; positivity
  have h01 := h1 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
  have h02 := h2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
  simp only [sub_zero, Real.arctan_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div] at h01 h02
  exact ⟨h01, by linarith⟩

private lemma hasDerivAt_c1CounterexampleH (y : ℝ) :
    HasDerivAt c1CounterexampleH (c1CounterexampleHDeriv y) y := by
  by_cases hw : wHalf y = 0
  · simp only [c1CounterexampleHDeriv, hw, ↓reduceIte]
    have hcos : Real.cos y = 1 := by dsimp [wHalf] at hw; linarith
    have hsin : Real.sin y = 0 := by nlinarith [Real.cos_sq_add_sin_sq y]
    rw [hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
    have htend : Filter.Tendsto (fun s : ℝ ↦ (4 / 3 : ℝ) * √|s - y|) (𝓝[≠] y) (𝓝 0) := by
      simpa using (((continuous_sub_right y).abs.sqrt.const_mul (4 / 3 : ℝ)).tendsto y).mono_left
        nhdsWithin_le_nhds
    refine squeeze_zero (g := fun s : ℝ ↦ (4 / 3 : ℝ) * √|s - y|)
      (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) htend
    by_cases hs : s = y
    · simp [hs]
    · have hw_s : wHalf s = Real.sin ((s - y) / 2) ^ 2 := by
        dsimp [wHalf]
        conv_lhs => rw [show s = (s - y) + y by ring, Real.cos_add, hcos, hsin, mul_one, mul_zero,
          sub_zero, show s - y = 2 * ((s - y) / 2) by ring, Real.cos_two_mul']
        nlinarith [Real.cos_sq_add_sin_sq ((s - y) / 2)]
      have hw_le : wHalf s ≤ (s - y) ^ 2 := by
        rw [hw_s, ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2).trans
          (by rw [sq_abs]; nlinarith [sq_nonneg (s - y)])
      have hr_nn : 0 ≤ (wHalf s) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (wHalf_bounds s).1 _
      have hr_le : (wHalf s) ^ (1 / 4 : ℝ) ≤ √|s - y| := by
        have h1 := Real.rpow_le_rpow (wHalf_bounds s).1 hw_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← sq_abs (s - y), ← Real.rpow_natCast |s - y| 2, ← Real.rpow_mul (abs_nonneg _)] at h1
        push_cast at h1
        rwa [show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h1
      have hHb := id_sub_arctan_bounds hr_nn
      have hcube := pow_le_pow_left₀ hr_nn hr_le 3
      have hsqrt3 : (√|s - y|) ^ 3 = |s - y| * √|s - y| := by
        rw [show (√|s - y|) ^ 3 = (√|s - y|) ^ 2 * √|s - y| by ring, Real.sq_sqrt (abs_nonneg _)]
      have hH_le : c1CounterexampleH s ≤ (4 / 3 : ℝ) * |s - y| * √|s - y| := by
        dsimp [c1CounterexampleH]; linarith [hHb.2]
      rw [Real.norm_eq_abs, slope_def_field, show c1CounterexampleH y = 0 by
        simp [c1CounterexampleH, hw], sub_zero, abs_div,
        abs_of_nonneg (show 0 ≤ c1CounterexampleH s by dsimp [c1CounterexampleH]; linarith [hHb.1])]
      exact (div_le_div_of_nonneg_right hH_le (abs_nonneg _)).trans_eq
        (by field_simp [abs_ne_zero.mpr (sub_ne_zero.mpr hs)])
  · simp only [c1CounterexampleHDeriv, hw, ↓reduceIte]
    have hw_pos : 0 < wHalf y := lt_of_le_of_ne (wHalf_bounds y).1 (Ne.symm hw)
    have hw_d : HasDerivAt wHalf (Real.sin y / 2) y :=
      (((hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y)).div_const 2).congr_deriv (by ring)
    have hr_d : HasDerivAt (fun s ↦ (wHalf s) ^ (1 / 4 : ℝ))
        ((1 / 4 : ℝ) * (wHalf y) ^ (1 / 4 - 1 : ℝ) * (Real.sin y / 2)) y :=
      (hw_d.rpow_const (Or.inl hw)).congr_deriv (by ring)
    refine ((hr_d.sub ((Real.hasDerivAt_arctan _).comp y hr_d)).const_mul 4).congr_deriv ?_
    have hsq : ((wHalf y) ^ (1 / 4 : ℝ)) ^ 2 = (wHalf y) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hw_pos.le]; norm_num
    have hexp : (wHalf y) ^ (1 / 4 - 1 : ℝ) * (wHalf y) ^ (1 / 2 : ℝ) =
        (wHalf y) ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hw_pos]; norm_num
    have hden : (0 : ℝ) < 1 + (wHalf y) ^ (1 / 2 : ℝ) := by
      linarith [Real.rpow_nonneg hw_pos.le (1 / 2 : ℝ)]
    have hpow : (wHalf y) ^ ((1 - 4) / 4 : ℝ) * (wHalf y) ^ (1 / 2 : ℝ) =
        (wHalf y) ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hw_pos]; norm_num
    rw [hsq]; field_simp [hden.ne']; linear_combination Real.sin y * hpow

private lemma continuous_c1CounterexampleHDeriv : Continuous c1CounterexampleHDeriv := by
  rw [continuous_iff_continuousAt]; intro y
  by_cases hw : wHalf y = 0
  · have hnorm_le : ∀ s : ℝ, ‖c1CounterexampleHDeriv s‖ ≤ (wHalf s) ^ (1 / 4 : ℝ) := by
      intro s; by_cases hws : wHalf s = 0
      · simp [c1CounterexampleHDeriv, hws]
      · have hws_pos : 0 < wHalf s := lt_of_le_of_ne (wHalf_bounds s).1 (Ne.symm hws)
        have hsin_le : |Real.sin s| ≤ 2 * (wHalf s) ^ (1 / 2 : ℝ) := by
          refine abs_le.mpr (abs_le_of_sq_le_sq' ?_
            (mul_nonneg zero_le_two (Real.rpow_nonneg hws_pos.le _)))
          rw [show Real.sin s ^ 2 = 4 * wHalf s * (1 - wHalf s) by
              dsimp [wHalf]; nlinarith [Real.cos_sq_add_sin_sq s],
            mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hws_pos.le]
          nlinarith [wHalf_bounds s]
        have hden_pos : 0 < 2 * (1 + (wHalf s) ^ (1 / 2 : ℝ)) := by
          linarith [Real.rpow_nonneg hws_pos.le (1 / 2 : ℝ)]
        have hexp : (wHalf s) ^ (-(1 / 4 : ℝ)) * (wHalf s) ^ (1 / 2 : ℝ) =
            (wHalf s) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hws_pos]; norm_num
        simp only [c1CounterexampleHDeriv, hws, ↓reduceIte, Real.norm_eq_abs, abs_div]
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hws_pos.le _), abs_of_pos hden_pos]
        refine le_trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsin_le (Real.rpow_nonneg hws_pos.le _)) hden_pos.le) ?_
        rw [show (wHalf s) ^ (-(1 / 4 : ℝ)) * (2 * (wHalf s) ^ (1 / 2 : ℝ)) =
          2 * (wHalf s) ^ (1 / 4 : ℝ) by rw [← hexp]; ring]
        refine le_trans (le_of_eq (by
          have hne : (1 + (wHalf s) ^ (1 / 2 : ℝ)) ≠ 0 := by positivity
          field_simp [hne])) (div_le_self (Real.rpow_nonneg hws_pos.le _)
          (le_add_of_nonneg_right (Real.rpow_nonneg hws_pos.le (1 / 2 : ℝ))))
    have h0 : Filter.Tendsto (fun s ↦ (wHalf s) ^ (1 / 4 : ℝ)) (𝓝 y) (𝓝 0) := by
      have ht := (continuous_wHalf.continuousAt (x := y)).rpow_const
        (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 4))
      change Filter.Tendsto (fun s ↦ (wHalf s) ^ (1 / 4 : ℝ)) (𝓝 y)
        (𝓝 ((wHalf y) ^ (1 / 4 : ℝ))) at ht
      rwa [hw, Real.zero_rpow (by norm_num)] at ht
    rw [ContinuousAt, show c1CounterexampleHDeriv y = 0 by simp [c1CounterexampleHDeriv, hw]]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le h0)
  · have h_ev : c1CounterexampleHDeriv =ᶠ[𝓝 y] fun s ↦
        ((wHalf s) ^ (-(1 / 4 : ℝ)) * Real.sin s) / (2 * (1 + (wHalf s) ^ (1 / 2 : ℝ))) := by
      filter_upwards [(isOpen_ne.preimage continuous_wHalf).mem_nhds hw] with s hs
      simp only [mem_preimage, mem_ofPred_eq] at hs; simp [c1CounterexampleHDeriv, hs]
    refine ContinuousAt.congr ?_ h_ev.symm
    have hden_ne : 2 * (1 + (wHalf y) ^ (1 / 2 : ℝ)) ≠ 0 := by
      linarith [Real.rpow_nonneg (wHalf_bounds y).1 (1 / 2 : ℝ)]
    exact ((continuous_wHalf.continuousAt.rpow_const (Or.inl hw)).mul
      Real.continuous_sin.continuousAt).div (continuousAt_const.mul (continuousAt_const.add
      (continuous_wHalf.continuousAt.rpow_const (Or.inr (by norm_num))))) hden_ne

private lemma c1CounterexampleH_contDiff_one : ContDiff ℝ 1 c1CounterexampleH :=
  contDiff_one_iff_deriv.mpr ⟨fun y ↦ (hasDerivAt_c1CounterexampleH y).differentiableAt, by
    rw [show deriv c1CounterexampleH = c1CounterexampleHDeriv from
      funext fun y ↦ (hasDerivAt_c1CounterexampleH y).deriv]
    exact continuous_c1CounterexampleHDeriv⟩

end C1CutoffAndPotential

section C1CounterexampleSystem

/-- Two-particle $C^1$ counterexample energies (`n = 2`):
`E₀(φ) = -cos(φ₀)` and `E₁(φ) = (1 - χ(φ₀)) cos(φ₁) + χ(φ₀) H(φ₁)`. -/
def c1CounterexampleE : Fin 2 → (Fin 2 → ℝ) → ℝ
  | 0, φ => -Real.cos (φ 0)
  | 1, φ => (1 - c1CounterexampleCutoff (φ 0)) * Real.cos (φ 1) +
      c1CounterexampleCutoff (φ 0) * c1CounterexampleH (φ 1)

/-- Definitional unfolding of `c1CounterexampleE`. -/
theorem c1CounterexampleE_def (k : Fin 2) (φ : Fin 2 → ℝ) :
    c1CounterexampleE k φ = match k with
      | 0 => -Real.cos (φ 0)
      | 1 => (1 - c1CounterexampleCutoff (φ 0)) * Real.cos (φ 1) +
          c1CounterexampleCutoff (φ 0) * c1CounterexampleH (φ 1) := by
  fin_cases k <;> dsimp <;> rw [c1CounterexampleE]

/-- Evaluation of `c1CounterexampleE` at index `0`. -/
@[simp, grind =]
theorem c1CounterexampleE_zero (φ : Fin 2 → ℝ) : c1CounterexampleE 0 φ = -Real.cos (φ 0) := by
  rw [c1CounterexampleE]

/-- Evaluation of `c1CounterexampleE` at index `1`. -/
@[simp, grind =]
theorem c1CounterexampleE_one (φ : Fin 2 → ℝ) :
    c1CounterexampleE 1 φ = (1 - c1CounterexampleCutoff (φ 0)) * Real.cos (φ 1) +
      c1CounterexampleCutoff (φ 0) * c1CounterexampleH (φ 1) := by
  rw [c1CounterexampleE]

/-- Constant normalizing weights `Z_k(φ) = 1` (`c_low = 1/2`, `C_high = 2`). -/
def c1CounterexampleZ : Fin 2 → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ 1

/-- Definitional unfolding of `c1CounterexampleZ`. -/
theorem c1CounterexampleZ_def (k : Fin 2) (φ : Fin 2 → ℝ) : c1CounterexampleZ k φ = 1 := by
  rw [c1CounterexampleZ]

/-- Evaluation of `c1CounterexampleZ`. -/
@[simp, grind =]
theorem c1CounterexampleZ_apply (k : Fin 2) (φ : Fin 2 → ℝ) : c1CounterexampleZ k φ = 1 := by
  rw [c1CounterexampleZ]

/-- Coordinatewise $2\pi$-periodicity of `c1CounterexampleE`. -/
theorem c1CounterexampleE_periodic (k i : Fin 2) (φ : Fin 2 → ℝ) :
    c1CounterexampleE k (Function.update φ i (φ i + 2 * Real.pi)) = c1CounterexampleE k φ := by
  have hcp : ∀ x : ℝ, c1CounterexampleCutoff (x + 2 * Real.pi) = c1CounterexampleCutoff x :=
    fun x ↦ by simp [c1CounterexampleCutoff, Real.sin_add_two_pi]
  have hHp : ∀ y : ℝ, c1CounterexampleH (y + 2 * Real.pi) = c1CounterexampleH y := fun y ↦ by
    simp [c1CounterexampleH, wHalf, Real.cos_add_two_pi]
  fin_cases k <;> fin_cases i <;> simp [Real.cos_add_two_pi, hcp, hHp]

/-- Coordinatewise $2\pi$-periodicity of `c1CounterexampleZ`. -/
theorem c1CounterexampleZ_periodic (k i : Fin 2) (φ : Fin 2 → ℝ) :
    c1CounterexampleZ k (Function.update φ i (φ i + 2 * Real.pi)) = c1CounterexampleZ k φ := by
  simp

/-- Causality of `c1CounterexampleE`. -/
theorem c1CounterexampleE_causal (k : Fin 2) (φ ψ : Fin 2 → ℝ)
    (h : ∀ j : Fin 2, j ≤ k → φ j = ψ j) : c1CounterexampleE k φ = c1CounterexampleE k ψ := by
  fin_cases k <;> dsimp <;> [simp [h 0 le_rfl]; simp [h 0 (by decide), h 1 le_rfl]]

/-- Causality of `c1CounterexampleZ`. -/
theorem c1CounterexampleZ_causal (k : Fin 2) (φ ψ : Fin 2 → ℝ)
    (_h : ∀ j : Fin 2, j ≤ k → φ j = ψ j) : c1CounterexampleZ k φ = c1CounterexampleZ k ψ := by
  simp

/-- $C^1$ regularity of `c1CounterexampleE k` for each `k : Fin 2`. -/
theorem c1CounterexampleE_contDiff_one (k : Fin 2) : ContDiff ℝ 1 (c1CounterexampleE k) := by
  have hproj0 : ContDiff ℝ 1 (fun φ : Fin 2 → ℝ ↦ φ 0) :=
    contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)
  have hproj1 : ContDiff ℝ 1 (fun φ : Fin 2 → ℝ ↦ φ 1) :=
    contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
  have hstep : ContDiff ℝ 1 smoothUnitStep := ((contDiff_const.mul contDiff_posPartSq).sub
    (contDiff_const.mul (contDiff_posPartSq.comp (contDiff_id.sub contDiff_const)))).add
    (contDiff_const.mul (contDiff_posPartSq.comp (contDiff_id.sub contDiff_const)))
  have hcut : ContDiff ℝ 1 c1CounterexampleCutoff := hstep.comp
    (contDiff_const.mul ((Real.contDiff_sin.of_le le_top).sub contDiff_const))
  fin_cases k <;> dsimp
  · rw [show c1CounterexampleE 0 = fun φ : Fin 2 → ℝ ↦ -Real.cos (φ 0) from
      funext c1CounterexampleE_zero]
    exact ((Real.contDiff_cos.of_le le_top).comp hproj0).neg
  · rw [show c1CounterexampleE 1 = fun φ : Fin 2 → ℝ ↦
        (1 - c1CounterexampleCutoff (φ 0)) * Real.cos (φ 1) +
          c1CounterexampleCutoff (φ 0) * c1CounterexampleH (φ 1) from
      funext c1CounterexampleE_one]
    have h0 := hcut.comp hproj0
    exact ((contDiff_const.sub h0).mul ((Real.contDiff_cos.of_le le_top).comp hproj1)).add
      (h0.mul (c1CounterexampleH_contDiff_one.comp hproj1))

/-- $C^1$ regularity of `c1CounterexampleZ k` for each `k : Fin 2`. -/
theorem c1CounterexampleZ_contDiff_one (k : Fin 2) : ContDiff ℝ 1 (c1CounterexampleZ k) := by
  rw [show c1CounterexampleZ k = fun _ ↦ (1 : ℝ) from funext (c1CounterexampleZ_apply k)]
  exact contDiff_const

/-- Uniform bounds `1/2 < c1CounterexampleZ k φ < 2`. -/
theorem c1CounterexampleZ_bounds (k : Fin 2) (φ : Fin 2 → ℝ) :
    (1 / 2 : ℝ) < c1CounterexampleZ k φ ∧ c1CounterexampleZ k φ < 2 := by
  rw [c1CounterexampleZ_apply]; constructor <;> norm_num

private lemma deriv_c1CounterexampleE_zero (φ : Fin 2 → ℝ) (ψ : ℝ) :
    deriv (fun s : ℝ ↦ c1CounterexampleE 0 (Function.update φ 0 s)) ψ = Real.sin ψ := by
  rw [show (fun s : ℝ ↦ c1CounterexampleE 0 (Function.update φ 0 s)) = fun s ↦ -Real.cos s by
    ext s; simp]
  exact (Real.hasDerivAt_cos ψ).neg.deriv.trans (neg_neg _)

private lemma deriv_c1CounterexampleE_one (φ : Fin 2 → ℝ) (ψ : ℝ) :
    deriv (fun s : ℝ ↦ c1CounterexampleE 1 (Function.update φ 1 s)) ψ =
      -(1 - c1CounterexampleCutoff (φ 0)) * Real.sin ψ +
        c1CounterexampleCutoff (φ 0) * c1CounterexampleHDeriv ψ := by
  rw [show (fun s : ℝ ↦ c1CounterexampleE 1 (Function.update φ 1 s)) =
      fun s ↦ (1 - c1CounterexampleCutoff (φ 0)) * Real.cos s +
        c1CounterexampleCutoff (φ 0) * c1CounterexampleH s by ext s; simp]
  exact (((Real.hasDerivAt_cos ψ).const_mul (1 - c1CounterexampleCutoff (φ 0))).add
    ((hasDerivAt_c1CounterexampleH ψ).const_mul (c1CounterexampleCutoff (φ 0)))).deriv.trans
    (by ring)

private lemma seqGradField_c1Counterexample_zero (φ : Fin 2 → ℝ) :
    seqGradField c1CounterexampleE c1CounterexampleZ φ 0 = -Real.sin (φ 0) := by
  rw [seqGradField_apply, c1CounterexampleZ_apply, deriv_c1CounterexampleE_zero]; ring

private lemma seqGradField_c1Counterexample_one (φ : Fin 2 → ℝ) :
    seqGradField c1CounterexampleE c1CounterexampleZ φ 1 =
      (1 - c1CounterexampleCutoff (φ 0)) * Real.sin (φ 1) -
        c1CounterexampleCutoff (φ 0) * c1CounterexampleHDeriv (φ 1) := by
  rw [seqGradField_apply, c1CounterexampleZ_apply, deriv_c1CounterexampleE_one]; ring

private noncomputable def phiCrit (w : ℝ) : ℝ :=
  (2 * w ^ (1 / 4 : ℝ) * (1 + w ^ (1 / 2 : ℝ)))⁻¹

private lemma continuousAt_phiCrit_wHalf {ψ : ℝ} (h : wHalf ψ ≠ 0) :
    ContinuousAt (fun s ↦ phiCrit (wHalf s)) ψ := by
  have hden : 2 * (wHalf ψ) ^ (1 / 4 : ℝ) * (1 + (wHalf ψ) ^ (1 / 2 : ℝ)) ≠ 0 := by
    have hp := Real.rpow_pos_of_pos (lt_of_le_of_ne (wHalf_bounds ψ).1 (Ne.symm h)) (1 / 4 : ℝ)
    have hq : 0 ≤ (wHalf ψ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (wHalf_bounds ψ).1 _
    positivity
  exact ((continuousAt_const.mul (continuous_wHalf.continuousAt.rpow_const (Or.inl h))).mul
    (continuousAt_const.add (continuous_wHalf.continuousAt.rpow_const (Or.inl h)))).inv₀ hden

private lemma phiCrit_strictAntiOn : StrictAntiOn phiCrit (Ioo 0 1) := fun w₁ hw₁ _ _ hlt ↦ by
  have h1 := Real.rpow_lt_rpow hw₁.1.le hlt (by norm_num : (0 : ℝ) < 1 / 4)
  have h2 := Real.rpow_lt_rpow hw₁.1.le hlt (by norm_num : (0 : ℝ) < 1 / 2)
  have hp1 : 0 < w₁ ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hw₁.1 _
  have hp2 : 0 < 1 + w₁ ^ (1 / 2 : ℝ) := by linarith [Real.rpow_nonneg hw₁.1.le (1 / 2 : ℝ)]
  exact inv_strictAnti₀ (by positivity) (by nlinarith)

private lemma sin_ne_zero_near_zero {ψ s : ℝ} (hψ : Real.sin ψ = 0)
    (hne : s ≠ ψ) (hdist : |s - ψ| < Real.pi / 2) : Real.sin s ≠ 0 := by
  intro hs0; obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hψ
  obtain ⟨m', hm'⟩ := Real.sin_eq_zero_iff.mp hs0
  have h1 : |((m' : ℝ) - m) * Real.pi| < Real.pi / 2 := by rw [sub_mul, hm', hm]; exact hdist
  rw [abs_mul, abs_of_pos Real.pi_pos] at h1
  have hm_eq : m' = m := by
    by_contra h
    have hge : (1 : ℝ) ≤ |(m' : ℝ) - m| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)
    linarith [le_mul_of_one_le_left Real.pi_pos.le hge, Real.pi_pos]
  exact hne (by rw [← hm', ← hm, hm_eq])

private lemma wHalf_mem_Ioo_of_sin_ne {s : ℝ} (hs : Real.sin s ≠ 0) : wHalf s ∈ Ioo 0 1 := by
  refine ⟨lt_of_le_of_ne (wHalf_bounds s).1 fun hw0 ↦ hs ?_,
    lt_of_le_of_ne (wHalf_bounds s).2 fun hw1 ↦ hs ?_⟩
  · have : Real.cos s = 1 := by dsimp [wHalf] at hw0; linarith
    nlinarith [Real.cos_sq_add_sin_sq s]
  · have : Real.cos s = -1 := by dsimp [wHalf] at hw1; linarith
    nlinarith [Real.cos_sq_add_sin_sq s]

private lemma wHalf_injOn_Ioo (k : ℤ) :
    Set.InjOn wHalf (Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi)) := by
  have wlog_lt : ∀ {a b : ℝ}, a ∈ Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) →
      b ∈ Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) →
      a < b → wHalf a = wHalf b → False := by
    intro a b ha hb hab heq
    obtain ⟨ξ, hξ, hderiv⟩ :=
      exists_deriv_eq_zero hab (f := wHalf) continuous_wHalf.continuousOn heq
    have hd : HasDerivAt wHalf (Real.sin ξ / 2) ξ :=
      (((hasDerivAt_const ξ (1 : ℝ)).sub (Real.hasDerivAt_cos ξ)).div_const 2).congr_deriv (by ring)
    rw [hd.deriv] at hderiv
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp (by linarith : Real.sin ξ = 0)
    have hkm : k < m := Int.cast_lt.mp ((mul_lt_mul_iff_left₀ Real.pi_pos).mp
      (by linarith [ha.1, hξ.1]))
    have hmk : m < k + 1 := Int.cast_lt.mp (by
      push_cast; exact (mul_lt_mul_iff_left₀ Real.pi_pos).mp (by linarith [hξ.2, hb.2]))
    omega
  intro s₁ hs₁ s₂ hs₂ heq
  rcases lt_trichotomy s₁ s₂ with h12 | rfl | h21
  · exact (wlog_lt hs₁ hs₂ h12 heq).elim
  · rfl
  · exact (wlog_lt hs₂ hs₁ h21 heq.symm).elim

/-- Every 1D coordinate slice of `c1CounterexampleE k` has isolated critical points. -/
theorem c1Counterexample_isolated_critPts (k : Fin 2) (φ : Fin 2 → ℝ) (ψ : ℝ)
    (_h0 : deriv (fun s : ℝ ↦ c1CounterexampleE k (Function.update φ k s)) ψ = 0) :
    ∃ δ > 0, ∀ ψ' : ℝ, |ψ' - ψ| < δ →
      deriv (fun s : ℝ ↦ c1CounterexampleE k (Function.update φ k s)) ψ' = 0 → ψ' = ψ := by
  fin_cases k <;> dsimp at _h0 ⊢
  · simp_rw [deriv_c1CounterexampleE_zero] at _h0 ⊢
    exact ⟨Real.pi / 2, by positivity, fun ψ' hdist hsin' ↦ by_contra fun hne ↦
      sin_ne_zero_near_zero _h0 hne hdist hsin'⟩
  · simp_rw [deriv_c1CounterexampleE_one] at _h0 ⊢
    set c : ℝ := c1CounterexampleCutoff (φ 0)
    have hc_bounds : 0 ≤ c ∧ c ≤ 1 := smoothUnitStep_bounds _
    have hfactor : ∀ s : ℝ, Real.sin s ≠ 0 →
        -(1 - c) * Real.sin s + c * c1CounterexampleHDeriv s =
          Real.sin s * (-(1 - c) + c * phiCrit (wHalf s)) := by
      intro s hs_ne; have hws := (wHalf_mem_Ioo_of_sin_ne hs_ne).1
      have hpos : 0 < (wHalf s) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hws _
      have hden : (0 : ℝ) < 1 + (wHalf s) ^ (1 / 2 : ℝ) := by
        linarith [Real.rpow_nonneg hws.le (1 / 2 : ℝ)]
      simp only [c1CounterexampleHDeriv, hws.ne', ↓reduceIte]
      rw [Real.rpow_neg hws.le, phiCrit]; field_simp [hpos.ne', hden.ne']
    by_cases hsin_psi : Real.sin ψ = 0
    · suffices h : ∃ δ > 0, ∀ ψ' : ℝ, |ψ' - ψ| < δ → Real.sin ψ' ≠ 0 →
          -(1 - c) + c * phiCrit (wHalf ψ') ≠ 0 by
        obtain ⟨δ, hδ, hne0⟩ := h
        refine ⟨min δ (Real.pi / 2), lt_min hδ (by positivity), fun ψ' hdist h0' ↦ ?_⟩
        by_contra hne
        have hsin' := sin_ne_zero_near_zero hsin_psi hne (hdist.trans_le (min_le_right _ _))
        rw [hfactor ψ' hsin', mul_eq_zero] at h0'
        exact h0'.elim hsin' (hne0 ψ' (hdist.trans_le (min_le_left _ _)) hsin')
      by_cases hw_psi : wHalf ψ = 0
      · by_cases hc0 : c = 0
        · exact ⟨1, zero_lt_one, fun _ _ _ ↦ by simp [hc0]⟩
        · have hc_pos : 0 < c := lt_of_le_of_ne hc_bounds.1 (Ne.symm hc0)
          obtain ⟨δ₁, hδ₁, hsmall⟩ := Metric.continuousAt_iff.mp
            (continuous_wHalf.continuousAt (x := ψ)) ((c / 4) ^ 4) (by positivity)
          refine ⟨δ₁, hδ₁, fun ψ' hdist hsin' ↦ ?_⟩
          have hw' := wHalf_mem_Ioo_of_sin_ne hsin'
          have hsm := hsmall hdist
          rw [Real.dist_eq, hw_psi, sub_zero, abs_of_pos hw'.1] at hsm
          have hpow4 : (wHalf ψ') ^ (1 / 4 : ℝ) < c / 4 := by
            have h1 := Real.rpow_lt_rpow hw'.1.le hsm (by norm_num : (0 : ℝ) < 1 / 4)
            rwa [← Real.rpow_natCast (c / 4) 4, ← Real.rpow_mul (by positivity),
              show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
          have hden_pos : 0 < 2 * (wHalf ψ') ^ (1 / 4 : ℝ) * (1 + (wHalf ψ') ^ (1 / 2 : ℝ)) :=
            mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos hw'.1 _))
              (by linarith [Real.rpow_nonneg hw'.1.le (1 / 2 : ℝ)])
          have hsqrt_le : (wHalf ψ') ^ (1 / 2 : ℝ) ≤ 1 := by
            simpa using Real.rpow_le_rpow hw'.1.le hw'.2.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have hden_lt : 2 * (wHalf ψ') ^ (1 / 4 : ℝ) * (1 + (wHalf ψ') ^ (1 / 2 : ℝ)) < c := by
            nlinarith [Real.rpow_pos_of_pos hw'.1 (1 / 4 : ℝ)]
          have hmul : 1 < c * phiCrit (wHalf ψ') := by
            calc 1 = c * (1 / c) := by field_simp [hc_pos.ne']
              _ < c * phiCrit (wHalf ψ') := mul_lt_mul_of_pos_left
                (by rw [phiCrit, ← one_div]; exact one_div_lt_one_div_of_lt hden_pos hden_lt) hc_pos
          exact ne_of_gt (by linarith [hc_bounds.2])
      · by_cases hc_ge : (4 / 5 : ℝ) ≤ c
        · refine ⟨1, zero_lt_one, fun ψ' _ hsin' ↦ ?_⟩
          have hw' := wHalf_mem_Ioo_of_sin_ne hsin'
          have h1 : (wHalf ψ') ^ (1 / 4 : ℝ) < 1 := by
            simpa using Real.rpow_lt_rpow hw'.1.le hw'.2 (by norm_num : (0 : ℝ) < 1 / 4)
          have h2 : (wHalf ψ') ^ (1 / 2 : ℝ) < 1 := by
            simpa using Real.rpow_lt_rpow hw'.1.le hw'.2 (by norm_num : (0 : ℝ) < 1 / 2)
          have hpos : 0 < 2 * (wHalf ψ') ^ (1 / 4 : ℝ) * (1 + (wHalf ψ') ^ (1 / 2 : ℝ)) :=
            mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos hw'.1 _))
              (by linarith [Real.rpow_nonneg hw'.1.le (1 / 2 : ℝ)])
          have hq : (1 / 4 : ℝ) < phiCrit (wHalf ψ') := by
            rw [phiCrit, ← one_div]
            exact one_div_lt_one_div_of_lt hpos
              (by nlinarith [Real.rpow_pos_of_pos hw'.1 (1 / 4 : ℝ)])
          exact ne_of_gt (by nlinarith)
        · have hw1 : wHalf ψ = 1 := by
            rcases Real.sin_eq_zero_iff_cos_eq.mp hsin_psi with hcos | hcos
            · exfalso; apply hw_psi; dsimp [wHalf]; linarith
            · dsimp [wHalf]; linarith
          have hneg0 : -(1 - c) + c * phiCrit (wHalf ψ) < 0 := by
            rw [phiCrit, hw1, Real.one_rpow, Real.one_rpow]; norm_num; linarith
          obtain ⟨δ₁, hδ₁, hneg⟩ := Metric.eventually_nhds_iff.mp
            ((continuousAt_const.add (continuousAt_const.mul
              (continuousAt_phiCrit_wHalf hw_psi))).eventually (Iio_mem_nhds hneg0))
          exact ⟨δ₁, hδ₁, fun ψ' hdist _ ↦ ne_of_lt (mem_Iio.mp (hneg hdist))⟩
    · let k_int : ℤ := ⌊ψ / Real.pi⌋
      have hk_lt : (k_int : ℝ) * Real.pi < ψ := by
        have hle := mul_le_mul_of_nonneg_right (Int.floor_le (ψ / Real.pi)) Real.pi_pos.le
        rw [div_mul_cancel₀ _ Real.pi_pos.ne'] at hle
        exact lt_of_le_of_ne hle fun heq ↦ hsin_psi (by rw [← heq, Real.sin_int_mul_pi])
      have hk_gt : ψ < ((k_int : ℝ) + 1) * Real.pi := by
        have hlt := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (ψ / Real.pi)) Real.pi_pos
        rwa [div_mul_cancel₀ _ Real.pi_pos.ne'] at hlt
      let δ₁ : ℝ := ψ - (k_int : ℝ) * Real.pi
      let δ₂ : ℝ := ((k_int : ℝ) + 1) * Real.pi - ψ
      refine ⟨min δ₁ δ₂, lt_min (sub_pos.mpr hk_lt) (sub_pos.mpr hk_gt), fun ψ' hdist h0' ↦ ?_⟩
      have hψ'_Ioo : ψ' ∈ Ioo ((k_int : ℝ) * Real.pi) (((k_int : ℝ) + 1) * Real.pi) :=
        ⟨by linarith [(abs_lt.mp hdist).1, min_le_left δ₁ δ₂],
         by linarith [(abs_lt.mp hdist).2, min_le_right δ₁ δ₂]⟩
      have hsin' : Real.sin ψ' ≠ 0 := fun hs0 ↦ by
        obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hs0
        have h1 : k_int < m := Int.cast_lt.mp ((mul_lt_mul_iff_left₀ Real.pi_pos).mp
          (hm.symm ▸ hψ'_Ioo.1))
        have h2 : m < k_int + 1 := Int.cast_lt.mp (by
          push_cast; exact (mul_lt_mul_iff_left₀ Real.pi_pos).mp (hm.symm ▸ hψ'_Ioo.2))
        omega
      rw [hfactor ψ hsin_psi, mul_eq_zero] at _h0
      rw [hfactor ψ' hsin', mul_eq_zero] at h0'
      have hfac1 : -(1 - c) + c * phiCrit (wHalf ψ) = 0 := _h0.resolve_left hsin_psi
      have hfac2 : -(1 - c) + c * phiCrit (wHalf ψ') = 0 := h0'.resolve_left hsin'
      have hc0 : c ≠ 0 := fun hc ↦ by simp [hc] at hfac1
      exact wHalf_injOn_Ioo k_int hψ'_Ioo ⟨hk_lt, hk_gt⟩
        (phiCrit_strictAntiOn.injOn (wHalf_mem_Ioo_of_sin_ne hsin')
          (wHalf_mem_Ioo_of_sin_ne hsin_psi) (mul_left_cancel₀ hc0 (by linarith)))

private lemma c1Counterexample_fderiv_trig {p : Fin 2 → ℝ} (hp : Real.sin (p 0) < 1 / 2) :
    DifferentiableAt ℝ (seqGradField c1CounterexampleE c1CounterexampleZ) p ∧
      (∀ (k : Fin 2) (u v : Fin 2 → ℝ), (∀ j : Fin 2, j ≤ k → u j = v j) →
        seqGradField c1CounterexampleE c1CounterexampleZ u k =
          seqGradField c1CounterexampleE c1CounterexampleZ v k) ∧
      deriv (fun s : ℝ ↦
        seqGradField c1CounterexampleE c1CounterexampleZ (Function.update p 0 s) 0) (p 0) =
        -Real.cos (p 0) ∧
      deriv (fun s : ℝ ↦
        seqGradField c1CounterexampleE c1CounterexampleZ (Function.update p 1 s) 1) (p 1) =
        Real.cos (p 1) := by
  have hcut : c1CounterexampleCutoff (p 0) = 0 := smoothUnitStep_eq_zero (by linarith)
  have hopen : IsOpen {u : Fin 2 → ℝ | Real.sin (u 0) < 1 / 2} :=
    isOpen_Iio.preimage (Real.continuous_sin.comp (continuous_apply (0 : Fin 2)))
  have h_ev : seqGradField c1CounterexampleE c1CounterexampleZ =ᶠ[𝓝 p]
      fun u : Fin 2 → ℝ ↦ ![-Real.sin (u 0), Real.sin (u 1)] := by
    filter_upwards [hopen.mem_nhds hp] with u hu
    have hcu : c1CounterexampleCutoff (u 0) = 0 :=
      smoothUnitStep_eq_zero (by linarith [mem_ofPred_eq.mp hu])
    ext k; fin_cases k <;> dsimp
    · exact seqGradField_c1Counterexample_zero u
    · rw [seqGradField_c1Counterexample_one, hcu]; ring
  have hdiff : DifferentiableAt ℝ (fun u : Fin 2 → ℝ ↦ ![-Real.sin (u 0), Real.sin (u 1)]) p := by
    rw [differentiableAt_pi]; intro k; fin_cases k <;> dsimp
    · exact (Real.differentiableAt_sin.comp p (differentiableAt_apply (0 : Fin 2) p)).neg
    · exact Real.differentiableAt_sin.comp p (differentiableAt_apply (1 : Fin 2) p)
  refine ⟨hdiff.congr_of_eventuallyEq h_ev, fun k u v huv ↦ by
      simpa [seqGradPrefixField_apply] using causal_seqGradPrefixField
        c1CounterexampleE_causal c1CounterexampleZ_causal 2 le_rfl k u v huv, ?_, ?_⟩
  · rw [show (fun s : ℝ ↦
        seqGradField c1CounterexampleE c1CounterexampleZ (Function.update p 0 s) 0) =
      fun s ↦ -Real.sin s by ext s; rw [seqGradField_c1Counterexample_zero]; rfl]
    exact (Real.hasDerivAt_sin (p 0)).neg.deriv
  · rw [show (fun s : ℝ ↦
        seqGradField c1CounterexampleE c1CounterexampleZ (Function.update p 1 s) 1) =
      fun s ↦ Real.sin s by ext s; rw [seqGradField_c1Counterexample_one]; simp [hcut]]
    exact (Real.hasDerivAt_sin (p 1)).deriv

/-- All prefix equilibria (`m ≤ 2`) of `(c1CounterexampleE, c1CounterexampleZ)` satisfy the
strong-stability / strong-instability hyperbolic dichotomy. -/
theorem c1Counterexample_hyperbolic_dichotomy (m : ℕ) (hm : m ≤ 2) (p : Fin m → ℝ)
    (hp : seqGradPrefixField c1CounterexampleE c1CounterexampleZ m hm p = 0) :
    IsStronglyStableCritPt (seqGradPrefixField c1CounterexampleE c1CounterexampleZ m hm) p ∨
      IsStronglyUnstableCritPt (seqGradPrefixField c1CounterexampleE c1CounterexampleZ m hm) p := by
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hm_cases with rfl | rfl | rfl
  · left; rw [isStronglyStableCritPt_iff]; refine ⟨hp, fun z hz ↦ ?_⟩
    have hlin : ((fderiv ℝ (seqGradPrefixField c1CounterexampleE c1CounterexampleZ 0 hm) p :
        (Fin 0 → ℝ) →L[ℝ] (Fin 0 → ℝ)) : (Fin 0 → ℝ) →ₗ[ℝ] (Fin 0 → ℝ)) = 0 :=
      Subsingleton.elim _ _
    simp [hlin] at hz
  · have hfield_eq : seqGradPrefixField c1CounterexampleE c1CounterexampleZ 1 hm =
        fun u : Fin 1 → ℝ ↦ ![-Real.sin (u 0)] := by
      ext u j; fin_cases j; dsimp; rw [seqGradPrefixField_apply]; dsimp
      rw [seqGradField_c1Counterexample_zero, extendByZero_lt u (by decide)]; rfl
    have hdiff : DifferentiableAt ℝ
        (seqGradPrefixField c1CounterexampleE c1CounterexampleZ 1 hm) p := by
      rw [hfield_eq, differentiableAt_pi]; intro j; fin_cases j; dsimp
      exact (Real.differentiableAt_sin.comp p (differentiableAt_apply (0 : Fin 1) p)).neg
    have hcausal := causal_seqGradPrefixField c1CounterexampleE_causal c1CounterexampleZ_causal 1 hm
    have hp0 : Real.sin (p 0) = 0 := by
      have h0 := congr_fun hp 0; rw [hfield_eq] at h0; simpa using h0
    have hderiv0 : deriv (fun s : ℝ ↦
        seqGradPrefixField c1CounterexampleE c1CounterexampleZ 1 hm (Function.update p 0 s) 0)
        (p 0) = -Real.cos (p 0) := by
      rw [hfield_eq]; simp
    rcases Real.sin_eq_zero_iff_cos_eq.mp hp0 with hcos | hcos
    · left; rw [isStronglyStableCritPt_causal_iff hdiff hcausal]
      refine ⟨hp, fun k ↦ ?_⟩; fin_cases k; dsimp; rw [hderiv0, hcos]; norm_num
    · right; rw [isStronglyUnstableCritPt_causal_iff hdiff hcausal]
      exact ⟨hp, 0, by rw [hderiv0, hcos]; norm_num⟩
  · have heq_self : seqGradPrefixField c1CounterexampleE c1CounterexampleZ 2 hm =
        seqGradField c1CounterexampleE c1CounterexampleZ := by
      ext u k; simp [seqGradPrefixField_apply]
    rw [heq_self] at hp ⊢
    have hp0 : Real.sin (p 0) = 0 := by
      have h0 := congr_fun hp 0; rw [seqGradField_c1Counterexample_zero] at h0; simpa using h0
    obtain ⟨hdiff, hcausal, hderiv0, hderiv1⟩ :=
      c1Counterexample_fderiv_trig (by rw [hp0]; norm_num)
    have hcut : c1CounterexampleCutoff (p 0) = 0 := smoothUnitStep_eq_zero (by rw [hp0]; norm_num)
    have hp1 : Real.sin (p 1) = 0 := by
      have h1 := congr_fun hp 1; rw [seqGradField_c1Counterexample_one, hcut] at h1; simpa using h1
    rcases Real.sin_eq_zero_iff_cos_eq.mp hp0 with hcos0 | hcos0
    · rcases Real.sin_eq_zero_iff_cos_eq.mp hp1 with hcos1 | hcos1
      · right; rw [isStronglyUnstableCritPt_causal_iff hdiff hcausal]
        exact ⟨hp, 1, by rw [hderiv1, hcos1]; norm_num⟩
      · left; rw [isStronglyStableCritPt_causal_iff hdiff hcausal]
        refine ⟨hp, fun k ↦ ?_⟩; fin_cases k <;> dsimp
        · rw [hderiv0, hcos0]; norm_num
        · rw [hderiv1, hcos1]; norm_num
    · right; rw [isStronglyUnstableCritPt_causal_iff hdiff hcausal]
      exact ⟨hp, 0, by rw [hderiv0, hcos0]; norm_num⟩

/-- The origin `(0, 0) : Fin 2 → ℝ` is a strongly unstable equilibrium of the counterexample system
(with eigenvalues `-1` and `+1`). -/
theorem zero_isStronglyUnstableCritPt_c1Counterexample :
    IsStronglyUnstableCritPt (seqGradField c1CounterexampleE c1CounterexampleZ) 0 := by
  have hp0 : seqGradField c1CounterexampleE c1CounterexampleZ 0 = 0 := by
    have hcut0 : c1CounterexampleCutoff 0 = 0 :=
      smoothUnitStep_eq_zero (by norm_num [Real.sin_zero])
    ext k; fin_cases k <;> dsimp
    · rw [seqGradField_c1Counterexample_zero]; simp
    · rw [seqGradField_c1Counterexample_one]; simp [hcut0]
  obtain ⟨hdiff, hcausal, _, hderiv1⟩ :=
    c1Counterexample_fderiv_trig (p := 0) (by norm_num [Real.sin_zero])
  rw [isStronglyUnstableCritPt_causal_iff hdiff hcausal]
  exact ⟨hp0, 1, by rw [hderiv1]; simp⟩

end C1CounterexampleSystem

section SlidingTrajectoryAndNegation

private lemma arcsin_le_two_mul_of_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.arcsin x ≤ 2 * x := by
  have hd : ∀ t : ℝ, t ≠ -1 → t ≠ 1 →
      HasDerivAt (fun s : ℝ ↦ 2 * s - Real.arcsin s) (2 * 1 - 1 / √(1 - t ^ 2)) t :=
    fun t h1 h2 ↦ ((hasDerivAt_id t).const_mul 2).sub (Real.hasDerivAt_arcsin h1 h2)
  have hmono : MonotoneOn (fun s : ℝ ↦ 2 * s - Real.arcsin s) (Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      ((continuous_const.mul continuous_id).sub Real.continuous_arcsin).continuousOn
      (fun t ht ↦ (hd t (by linarith [(interior_subset ht).1])
        (by linarith [(interior_subset ht).2])).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
      have ht' := interior_subset ht
      rw [(hd t (by linarith [ht'.1]) (by linarith [ht'.2])).deriv, mul_one, sub_nonneg, one_div]
      have h14 : (2 : ℝ)⁻¹ ≤ √(1 - t ^ 2) := by
        calc (2 : ℝ)⁻¹ = √((1 / 2 : ℝ) ^ 2) := by
              rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
          _ ≤ √(1 - t ^ 2) := Real.sqrt_le_sqrt (by nlinarith [ht'.1, ht'.2])
      exact inv_le_of_inv_le₀ (by linarith) h14
  have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  simp only [mul_zero, sub_zero, Real.arcsin_zero] at h0; linarith

private lemma neg_c1CounterexampleHDeriv_two_arcsin_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    -c1CounterexampleHDeriv (2 * Real.arcsin (r ^ 2)) = -(r * (1 - r ^ 2)) / √(1 - r ^ 4) := by
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hcs := Real.cos_sq_add_sin_sq (Real.arcsin (r ^ 2))
  rw [Real.sin_arcsin (by linarith [hr2_pos]) hr2_lt.le] at hcs
  have hw_eq : wHalf (2 * Real.arcsin (r ^ 2)) = r ^ 4 := by
    dsimp [wHalf]; rw [Real.cos_two_mul', Real.sin_arcsin (by linarith [hr2_pos]) hr2_lt.le]
    nlinarith
  have hw_ne : wHalf (2 * Real.arcsin (r ^ 2)) ≠ 0 := by rw [hw_eq]; exact (pow_pos hr0 4).ne'
  have hsin_eq : Real.sin (2 * Real.arcsin (r ^ 2)) = 2 * r ^ 2 * √(1 - r ^ 4) := by
    rw [Real.sin_two_mul, Real.sin_arcsin (by linarith [hr2_pos]) hr2_lt.le,
      Real.cos_arcsin, show (r ^ 2) ^ 2 = r ^ 4 by ring]
  have hr12 : (r ^ 4) ^ (1 / 2 : ℝ) = r ^ 2 := by
    rw [← Real.rpow_natCast r 4, ← Real.rpow_mul hr0.le]; norm_num
  have hrn14 : (r ^ 4) ^ (-(1 / 4 : ℝ)) = r⁻¹ := by
    rw [← Real.rpow_natCast r 4, ← Real.rpow_mul hr0.le]
    push_cast; rw [show (4 : ℝ) * -(1 / 4 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  simp only [c1CounterexampleHDeriv, hw_ne, ↓reduceIte]; rw [hw_eq, hr12, hrn14, hsin_eq]
  have hpos4 : 0 < 1 - r ^ 4 := by nlinarith [hr2_lt, hr2_pos]
  field_simp [hr0.ne', (Real.sqrt_pos.mpr hpos4).ne', (by positivity : (0 : ℝ) < 1 + r ^ 2).ne']
  rw [Real.sq_sqrt hpos4.le]; ring

/-- Explicit open rectangle $S = (5\pi/12, 7\pi/12) \times (0, 1/1000) \subset \mathbb{R}^2$
of positive Lebesgue measure such that every $\phi_0 \in S$ admits a global forward solution
`IsSeqGradForwardSolution c1CounterexampleE c1CounterexampleZ φ` sliding onto $\phi_1 = 0$ and
converging to $(0, 0)$. -/
theorem c1Counterexample_pos_measure_sliding_basin :
    let S : Set (Fin 2 → ℝ) :=
      {φ₀ : Fin 2 → ℝ | φ₀ 0 ∈ Ioo (5 * Real.pi / 12) (7 * Real.pi / 12) ∧
        φ₀ 1 ∈ Ioo 0 (1 / 1000)}
    0 < (volume : Measure (Fin 2 → ℝ)) S ∧
      ∀ φ₀ ∈ S, ∃ φ : ℝ → Fin 2 → ℝ, φ 0 = φ₀ ∧
        IsSeqGradForwardSolution c1CounterexampleE c1CounterexampleZ φ ∧
        Filter.Tendsto φ Filter.atTop (𝓝 0) := by
  intro S
  have hS_eq : S = Set.univ.pi ![Ioo (5 * Real.pi / 12) (7 * Real.pi / 12), Ioo 0 (1 / 1000)] := by
    ext u; simp only [S, mem_ofPred_eq, mem_univ_pi, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  refine ⟨?_, ?_⟩
  · rw [hS_eq, volume_pi, Measure.pi_pi, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])).ne'
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  · rintro φ₀ ⟨hφ0_box, hφ1_box⟩
    let r₀ : ℝ := √(Real.sin (φ₀ 1 / 2))
    let t_hit : ℝ := 4 * Real.artanh r₀
    have hsin_pos : 0 < Real.sin (φ₀ 1 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ1_box.1])
        (by linarith [hφ1_box.2, Real.two_le_pi])
    have hsin_lt : Real.sin (φ₀ 1 / 2) < 1 / 2000 := by
      have := Real.sin_lt (by linarith [hφ1_box.1] : 0 < φ₀ 1 / 2); linarith [hφ1_box.2]
    have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hsin_pos
    have hr₀_lt : r₀ < 1 / 40 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith : Real.sin (φ₀ 1 / 2) < (1 / 40 : ℝ) ^ 2)
    have hr₀_lt1 : r₀ < 1 := lt_trans hr₀_lt (by norm_num)
    have ht_pos : 0 < t_hit := mul_pos (by norm_num) (Real.artanh_pos ⟨hr₀_pos, hr₀_lt1⟩)
    have ht_lt : t_hit < 1 / 4 := by
      have h1 := Real.artanh_le_self_div_one_sub_sq hr₀_pos.le hr₀_lt1
      have h2 : r₀ / (1 - r₀ ^ 2) < 1 / 16 := by rw [div_lt_iff₀ (by nlinarith)]; nlinarith
      dsimp [t_hit]; linarith
    let φ0_fn : ℝ → ℝ := fun t ↦ 2 * Real.arctan (Real.tan (φ₀ 0 / 2) * Real.exp (-t))
    let φ1_fn : ℝ → ℝ := fun t ↦
      if t < t_hit then 2 * Real.arcsin (Real.tanh ((t_hit - t) / 4) ^ 2) else 0
    let φ : ℝ → Fin 2 → ℝ := fun t ↦ ![φ0_fn t, φ1_fn t]
    have hφ0_deriv : ∀ t : ℝ, HasDerivAt φ0_fn (-Real.sin (φ0_fn t)) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.tan (φ₀ 0 / 2) * Real.exp (-s))
          (-(Real.tan (φ₀ 0 / 2) * Real.exp (-t))) t :=
        ((hasDerivAt_neg t).exp.const_mul (Real.tan (φ₀ 0 / 2))).congr_deriv (by ring)
      refine (((Real.hasDerivAt_arctan _).comp t h1).const_mul 2).congr_deriv ?_
      set u : ℝ := Real.tan (φ₀ 0 / 2) * Real.exp (-t)
      have hsin2 : Real.sin (φ0_fn t) =
          2 * Real.sin (Real.arctan u) * Real.cos (Real.arctan u) := by
        dsimp [φ0_fn, u]; rw [Real.sin_two_mul]
      rw [hsin2, Real.sin_arctan, Real.cos_arctan]
      have hpos : 0 < 1 + u ^ 2 := by positivity
      field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']; rw [Real.sq_sqrt hpos.le]
    have hφ0_init : φ0_fn 0 = φ₀ 0 := by
      dsimp [φ0_fn]
      rw [neg_zero, Real.exp_zero, mul_one, Real.arctan_tan
        (by linarith [hφ0_box.1, Real.pi_pos]) (by linarith [hφ0_box.2, Real.pi_pos])]; ring
    refine ⟨φ, ?_, ?_, ?_⟩
    · ext k; fin_cases k <;> dsimp [φ, φ1_fn]
      · exact hφ0_init
      · simp only [ht_pos, ↓reduceIte, sub_zero]
        have hth : Real.tanh (t_hit / 4) = r₀ := by
          rw [show t_hit / 4 = Real.artanh r₀ by dsimp [t_hit]; ring]
          exact Real.tanh_artanh ⟨by linarith, hr₀_lt1⟩
        rw [hth, Real.sq_sqrt hsin_pos.le, Real.arcsin_sin
          (by linarith [hφ1_box.1, Real.pi_pos]) (by linarith [hφ1_box.2, Real.two_le_pi])]; ring
    · rw [isSeqGradForwardSolution_iff]
      intro t ht k; fin_cases k <;> dsimp
      · rw [show (fun s : ℝ ↦ φ s 0) = φ0_fn from funext fun _ ↦ rfl,
          seqGradField_c1Counterexample_zero]
        exact (hφ0_deriv t).hasDerivWithinAt
      · rw [show (fun s : ℝ ↦ φ s 1) = φ1_fn from funext fun _ ↦ rfl,
          seqGradField_c1Counterexample_one]
        refine HasDerivAt.hasDerivWithinAt ?_
        rcases lt_trichotomy t t_hit with hlt | rfl | hgt
        · have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
            (fun s _ ↦ (hφ0_deriv s).differentiableAt) (fun s _ ↦ by
              rw [(hφ0_deriv s).deriv, Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one _)
            (convex_Icc 0 t) (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
          rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, one_mul, abs_of_nonneg ht] at hmv
          have hφ0_ge : Real.pi / 3 ≤ φ0_fn t := by
            linarith [(abs_le.mp hmv).1, hφ0_init, hφ0_box.1, hlt, ht_lt, Real.pi_gt_three]
          have hφ0_le : φ0_fn t ≤ 2 * Real.pi / 3 := by
            linarith [(abs_le.mp hmv).2, hφ0_init, hφ0_box.2, hlt, ht_lt, Real.pi_gt_three]
          have hcut1 : c1CounterexampleCutoff (φ t 0) = 1 :=
            c1CounterexampleCutoff_eq_one_on_Icc ⟨hφ0_ge, hφ0_le⟩
          rw [hcut1, sub_self, zero_mul, zero_sub, one_mul]
          let r : ℝ := Real.tanh ((t_hit - t) / 4)
          have hr_pos : 0 < r := by
            have := Real.tanh_strictMono (by linarith : 0 < (t_hit - t) / 4)
            rwa [Real.tanh_zero] at this
          have hr_lt : r < 1 := Real.tanh_lt_one _
          have hr2_lt : r ^ 2 < 1 := by nlinarith
          have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
          have h_ev : φ1_fn =ᶠ[𝓝 t] fun s ↦ 2 * Real.arcsin (Real.tanh ((t_hit - s) / 4) ^ 2) := by
            filter_upwards [Iio_mem_nhds hlt] with s hs; simp [φ1_fn, mem_Iio.mp hs]
          have hr_d : HasDerivAt (fun s ↦ Real.tanh ((t_hit - s) / 4))
              ((1 - r ^ 2) * -(1 / 4 : ℝ)) t := by
            have hlin := (((hasDerivAt_const t t_hit).sub (hasDerivAt_id t)).div_const 4)
              |>.congr_deriv (by ring : (0 - 1 : ℝ) / 4 = -(1 / 4 : ℝ))
            exact ((Real.hasDerivAt_tanh ((t_hit - t) / 4)).comp t hlin).congr_deriv
              (by rw [← Real.one_sub_tanh_sq ((t_hit - t) / 4)])
          have hr2_d : HasDerivAt (fun s ↦ Real.tanh ((t_hit - s) / 4) ^ 2)
              (-(r * (1 - r ^ 2)) / 2) t := (hr_d.pow 2).congr_deriv (by dsimp [r]; ring)
          have harc_d : HasDerivAt Real.arcsin (1 / √(1 - (r ^ 2) ^ 2)) (r ^ 2) :=
            Real.hasDerivAt_arcsin (by linarith [hr2_pos]) hr2_lt.ne
          have hfn_d : HasDerivAt (fun s ↦ 2 * Real.arcsin (Real.tanh ((t_hit - s) / 4) ^ 2))
              (-(r * (1 - r ^ 2)) / √(1 - r ^ 4)) t :=
            ((harc_d.comp_of_eq t hr2_d rfl).const_mul 2).congr_deriv (by
              rw [show (r ^ 2) ^ 2 = r ^ 4 by ring]; ring)
          rw [show φ t 1 = 2 * Real.arcsin (r ^ 2) by simp [φ, φ1_fn, hlt, r],
            neg_c1CounterexampleHDeriv_two_arcsin_sq hr_pos hr_lt]
          exact hfn_d.congr_of_eventuallyEq h_ev
        · rw [show φ t_hit 1 = 0 by simp [φ, φ1_fn]]
          simp only [Real.sin_zero, mul_zero, c1CounterexampleHDeriv, wHalf,
            Real.cos_zero, sub_self, zero_div, ↓reduceIte]
          rw [hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
          have htend : Filter.Tendsto (fun s : ℝ ↦ |s - t_hit| / 4) (𝓝[≠] t_hit) (𝓝 0) := by
            simpa using (((continuous_sub_right t_hit).abs.div_const 4).tendsto t_hit).mono_left
              nhdsWithin_le_nhds
          refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend
          filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith : t_hit - 1 < t_hit)
            (by linarith : t_hit < t_hit + 1))] with s hs
          by_cases hlt : s < t_hit
          · have hu0 : 0 ≤ (t_hit - s) / 4 := by linarith
            have hr2_le := pow_le_pow_left₀ (Real.tanh_nonneg hu0) (Real.tanh_le_self hu0) 2
            have harc := arcsin_le_two_mul_of_nonneg (sq_nonneg _)
              (by nlinarith [hs.1] : Real.tanh ((t_hit - s) / 4) ^ 2 ≤ 1 / 2)
            rw [Real.norm_eq_abs, slope_def_field, show φ1_fn s - φ1_fn t_hit =
              2 * Real.arcsin (Real.tanh ((t_hit - s) / 4) ^ 2) by simp [φ1_fn, hlt], abs_div,
              abs_of_nonneg (mul_nonneg zero_le_two (Real.arcsin_nonneg.mpr (sq_nonneg _)))]
            have hle : 2 * Real.arcsin (Real.tanh ((t_hit - s) / 4) ^ 2) ≤ (t_hit - s) ^ 2 / 4 := by
              linarith
            exact (div_le_div_of_nonneg_right hle (abs_nonneg _)).trans_eq (by
              rw [show (t_hit - s) ^ 2 = |s - t_hit| ^ 2 by rw [sq_abs]; ring]
              field_simp [abs_ne_zero.mpr (sub_ne_zero.mpr hlt.ne)])
          · simp only [φ1_fn, hlt, lt_irrefl, ↓reduceIte, sub_self, slope_def_field, zero_div,
              norm_zero]
            exact div_nonneg (abs_nonneg _) (by norm_num)
        · rw [show φ t 1 = 0 by simp [φ, φ1_fn, not_lt.mpr hgt.le]]
          simp only [Real.sin_zero, mul_zero, c1CounterexampleHDeriv, wHalf,
            Real.cos_zero, sub_self, zero_div, ↓reduceIte, sub_self]
          have h_ev : φ1_fn =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
            filter_upwards [Ioi_mem_nhds hgt] with s hs; simp [φ1_fn, not_lt.mpr hs.le]
          exact (hasDerivAt_const t 0).congr_of_eventuallyEq h_ev
    · rw [tendsto_pi_nhds]; intro k; fin_cases k <;> dsimp
      · have h0 : Filter.Tendsto (fun t : ℝ ↦ Real.tan (φ₀ 0 / 2) * Real.exp (-t))
            Filter.atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
        simpa [φ, φ0_fn] using tendsto_const_nhds.mul (Real.continuous_arctan.tendsto 0 |>.comp h0)
      · exact tendsto_const_nhds.congr' (by
          filter_upwards [Filter.eventually_ge_atTop t_hit] with t ht
          simp [φ, φ1_fn, not_lt.mpr ht])

/-- **Main counterexample theorem (`Lemma \ref{lemma:convergence}` $C^1$ regularity necessity)**:
`(c1CounterexampleE, c1CounterexampleZ)` satisfies every $C^1$ hypothesis of
`Lemma \ref{lemma:convergence}` (`main_arxiv.tex:765-777`) for `n = 2`, `c_low = 1/2`,
`C_high = 2`, yet almost-everywhere convergence to strongly stable equilibria fails. -/
theorem lemma_convergence_c1_counterexample :
    (∀ (k i : Fin 2) (φ : Fin 2 → ℝ),
      c1CounterexampleE k (Function.update φ i (φ i + 2 * Real.pi)) = c1CounterexampleE k φ) ∧
    (∀ (k i : Fin 2) (φ : Fin 2 → ℝ),
      c1CounterexampleZ k (Function.update φ i (φ i + 2 * Real.pi)) = c1CounterexampleZ k φ) ∧
    (∀ (k : Fin 2) (φ ψ : Fin 2 → ℝ), (∀ j : Fin 2, j ≤ k → φ j = ψ j) →
      c1CounterexampleE k φ = c1CounterexampleE k ψ) ∧
    (∀ (k : Fin 2) (φ ψ : Fin 2 → ℝ), (∀ j : Fin 2, j ≤ k → φ j = ψ j) →
      c1CounterexampleZ k φ = c1CounterexampleZ k ψ) ∧
    (∀ k : Fin 2, ContDiff ℝ 1 (c1CounterexampleE k)) ∧
    (∀ k : Fin 2, ContDiff ℝ 1 (c1CounterexampleZ k)) ∧
    ((0 : ℝ) < 1 / 2) ∧
    (∀ (k : Fin 2) (φ : Fin 2 → ℝ),
      (1 / 2 : ℝ) < c1CounterexampleZ k φ ∧ c1CounterexampleZ k φ < 2) ∧
    (∀ (k : Fin 2) (φ : Fin 2 → ℝ) (ψ : ℝ),
      deriv (fun s : ℝ ↦ c1CounterexampleE k (Function.update φ k s)) ψ = 0 →
      ∃ δ > 0, ∀ ψ' : ℝ, |ψ' - ψ| < δ →
        deriv (fun s : ℝ ↦ c1CounterexampleE k (Function.update φ k s)) ψ' = 0 → ψ' = ψ) ∧
    (∀ (m : ℕ) (hm : m ≤ 2) (p : Fin m → ℝ),
      seqGradPrefixField c1CounterexampleE c1CounterexampleZ m hm p = 0 →
      IsStronglyStableCritPt (seqGradPrefixField c1CounterexampleE c1CounterexampleZ m hm) p ∨
        IsStronglyUnstableCritPt (seqGradPrefixField c1CounterexampleE c1CounterexampleZ m hm) p) ∧
    ¬ (∀ᵐ φ₀ : Fin 2 → ℝ ∂(volume : Measure (Fin 2 → ℝ)),
        ∃ φ_star : Fin 2 → ℝ,
          IsStronglyStableCritPt (seqGradField c1CounterexampleE c1CounterexampleZ) φ_star ∧
            ∀ φ : ℝ → Fin 2 → ℝ, φ 0 = φ₀ →
              IsSeqGradForwardSolution c1CounterexampleE c1CounterexampleZ φ →
              Filter.Tendsto φ Filter.atTop (𝓝 φ_star)) := by
  refine ⟨c1CounterexampleE_periodic, c1CounterexampleZ_periodic, c1CounterexampleE_causal,
    c1CounterexampleZ_causal, c1CounterexampleE_contDiff_one, c1CounterexampleZ_contDiff_one,
    by norm_num, c1CounterexampleZ_bounds, c1Counterexample_isolated_critPts,
    c1Counterexample_hyperbolic_dichotomy, ?_⟩
  intro h_ae
  obtain ⟨hS_pos, hS_slide⟩ := c1Counterexample_pos_measure_sliding_basin
  set S : Set (Fin 2 → ℝ) :=
    {φ₀ : Fin 2 → ℝ | φ₀ 0 ∈ Ioo (5 * Real.pi / 12) (7 * Real.pi / 12) ∧
      φ₀ 1 ∈ Ioo 0 (1 / 1000)}
  set Good : Set (Fin 2 → ℝ) :=
    {φ₀ : Fin 2 → ℝ | ∃ φ_star : Fin 2 → ℝ,
      IsStronglyStableCritPt (seqGradField c1CounterexampleE c1CounterexampleZ) φ_star ∧
        ∀ φ : ℝ → Fin 2 → ℝ, φ 0 = φ₀ →
          IsSeqGradForwardSolution c1CounterexampleE c1CounterexampleZ φ →
          Filter.Tendsto φ Filter.atTop (𝓝 φ_star)}
  have hS_inter : (S ∩ Good).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : S ⊆ Goodᶜ := fun φ₀ hφ₀ hgood ↦ by
      have hm : φ₀ ∈ S ∩ Good := ⟨hφ₀, hgood⟩; rwa [hemp] at hm
    exact hS_pos.ne' (measure_mono_null hsub (ae_iff.mp h_ae))
  obtain ⟨φ₀, hφ₀_S, φ_star, hstab, hconv⟩ := hS_inter
  obtain ⟨φ, hφ0, hsol, htend0⟩ := hS_slide φ₀ hφ₀_S
  rw [tendsto_nhds_unique (hconv φ hφ0 hsol) htend0] at hstab
  obtain ⟨_, hroots⟩ := (isStronglyStableCritPt_iff _ _).mp hstab
  obtain ⟨_, z, hz, hz_pos⟩ := (isStronglyUnstableCritPt_iff _ _).mp
    zero_isStronglyUnstableCritPt_c1Counterexample
  exact lt_asymm hz_pos (hroots z hz)

end SlidingTrajectoryAndNegation

end Papers.arxiv_2411_04990
