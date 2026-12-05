/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Maria
   Fantinatti, Tiago Roux Oliveira, Wilton dos Santos Freitas, "Population Control of Giardia
   lamblia", arXiv:2408.12573 (v1), https://arxiv.org/abs/2408.12573v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Scalar Differential Inequalities, Linear Filter Bounds, and Logistic Comparison

This module proves the scalar differential-inequality, integrating-factor, and Bernoulli/logistic
comparison lemmas invoked in the norm-observer and closed-loop stabilization proofs of
`arXiv:2408.12573v1` (*Population Control of Giardia lamblia*).

## Main declarations

* `Papers.arxiv_2408_12573.nonpos_of_hasDerivAt_le_mul_on_Ici`: Gronwall-type nonpositivity for
  `f' t ≤ q t * f t` on `[0, ∞)` via `TauCeti.le_mul_exp_integral_of_deriv_le_mul`.
* `Papers.arxiv_2408_12573.nonpos_of_hasDerivAt_nonpos_where_pos`: barrier comparison principle
  requiring `f' t ≤ 0` only where `f t > 0`.
* `Papers.arxiv_2408_12573.linear_ode_explicit_formula`, `linear_ode_iss_bound`,
  `linear_ode_exp_decay_of_input_decay`: integrating-factor representation, input-to-state
  stability (ISS) bound, and exponential input-to-state decay for `z' = -λ z + g(t)`.
* `Papers.arxiv_2408_12573.logistic_invariance_Icc`: forward invariance of `[0, K]` under
  `x₁' = r(t) x₁ (1 - x₁ / K)`.
* `Papers.arxiv_2408_12573.bernoulliUpper`, `bernoulli_decay_bound`: exact Bernoulli/logistic
  comparison trajectory and exponential decay estimates for `y' ≤ -δ y (1 - y / K)`.

## Source correspondence

* `IFAC2023_giardia_arxiv.tex:157-169` (`eq:dotAbsX3`–`eq:dotAbsX4`, comparison lemma in
  `lemma:normObserver`): `nonpos_of_hasDerivAt_nonpos_where_pos`, `linear_ode_explicit_formula`.
* `IFAC2023_giardia_arxiv.tex:222-238` (`eq:dotY2-0`–`eq:barY2-0`, Riccati comparison in
  `theorem:drugDelivery`): `logistic_invariance_Icc`, `bernoulliUpper`, `bernoulli_decay_bound`.
* `IFAC2023_giardia_arxiv.tex:244-246` (Corollary 1, ISS and exponential cascade):
  `linear_ode_iss_bound`, `linear_ode_exp_decay_of_input_decay`.

## Formalization Notes

* `bernoulliUpper_eq` records the exact solution
  `y₀ e^{-δ t} / (1 - (y₀ / K)(1 - e^{-δ t}))` of `ȳ' = -δ ȳ (1 - ȳ / K)` (`eq:dotBarY2-0`),
  correcting the denominator sign `1 - (y₀ / K)(e^{-δ t} - 1)` written in `eq:barY2-0`.
-/

public section

open Set MeasureTheory
open scoped intervalIntegral Topology

namespace Papers.arxiv_2408_12573

/-- If `f 0 ≤ 0` and `f' t ≤ q t * f t` for all `t ≥ 0` with `q` continuous on `[0, ∞)`, then
`f t ≤ 0` for all `t ≥ 0`. -/
theorem nonpos_of_hasDerivAt_le_mul_on_Ici {f f' q : ℝ → ℝ}
    (hf0 : f 0 ≤ 0) (hq : ContinuousOn q (Ici 0))
    (hf' : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f (f' t) t)
    (hineq : ∀ t ∈ Ici (0 : ℝ), f' t ≤ q t * f t) :
    ∀ t ∈ Ici (0 : ℝ), f t ≤ 0 := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hf0
  · have hf_cont : ContinuousOn f (Icc 0 t) :=
      fun s hs ↦ (hf' s hs.1).continuousAt.continuousWithinAt
    have hq_cont : ContinuousOn q (Icc 0 t) := hq.mono Icc_subset_Ici_self
    have hq_int : IntervalIntegrable q volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht]
      exact hq_cont
    have hcomp := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht
      hf_cont (hq_cont.mono Ioo_subset_Icc_self) hq_int
      (fun s hs ↦ hf' s hs.1.le) (fun s hs ↦ hineq s hs.1.le)
    exact hcomp.trans (mul_nonpos_of_nonpos_of_nonneg hf0 (Real.exp_nonneg _))

/-- Barrier comparison lemma on `[0, ∞)`: if `f` is continuous on `[0, ∞)`, `f 0 ≤ 0`, and
whenever `t > 0` and `0 < f t` we have `HasDerivAt f (f' t) t` with `f' t ≤ 0`, then `f t ≤ 0`
for all `t ≥ 0`. -/
theorem nonpos_of_hasDerivAt_nonpos_where_pos {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf0 : f 0 ≤ 0)
    (hf' : ∀ t : ℝ, 0 < t → 0 < f t → HasDerivAt f (f' t) t ∧ f' t ≤ 0) :
    ∀ t ∈ Ici (0 : ℝ), f t ≤ 0 := by
  intro t ht
  by_contra hpos
  push Not at hpos
  have ht_pos : 0 < t := lt_of_le_of_ne ht (by rintro rfl; linarith)
  let S : Set ℝ := {s ∈ Icc (0 : ℝ) t | f s ≤ 0}
  have hS_ne : S.Nonempty := ⟨0, ⟨left_mem_Icc.mpr ht, hf0⟩⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hS_eq : S = Icc 0 t ∩ (Icc 0 t ∩ f ⁻¹' Iic 0) := by
    ext s
    simp [S]
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact isClosed_Icc.inter
      ((hf_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
  have ht₀_mem : sSup S ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_lt : sSup S < t :=
    lt_of_le_of_ne ht₀_mem.1.2 (by rintro h; rw [h] at ht₀_mem; linarith [ht₀_mem.2])
  have hpos_open : ∀ s ∈ Ioo (sSup S) t, 0 < f s := by
    intro s hs
    by_contra hs_le
    push Not at hs_le
    have hs_mem : s ∈ S := ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2.le⟩, hs_le⟩
    exact not_lt_of_ge (le_csSup hS_bdd hs_mem) hs.1
  have hmvt := exists_hasDerivAt_eq_slope f f' ht₀_lt
    (hf_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀_mem.1.1)))
    (fun s hs ↦ (hf' s (ht₀_mem.1.1.trans_lt hs.1) (hpos_open s hs)).1)
  rcases hmvt with ⟨c, hc, hslope⟩
  have hfc_le : f' c ≤ 0 :=
    (hf' c (ht₀_mem.1.1.trans_lt hc.1) (hpos_open c hc)).2
  have hnum_le : f t - f (sSup S) ≤ 0 := by
    have hdiv : (f t - f (sSup S)) / (t - sSup S) ≤ 0 := hslope ▸ hfc_le
    exact (div_nonpos_iff.mp hdiv).resolve_left (fun h ↦ by linarith) |>.1
  linarith [ht₀_mem.2]

/-- Integrating-factor variation-of-constants formula for the scalar linear ODE
`z'(t) = -λ z(t) + g(t)` on `[0, ∞)`. -/
theorem linear_ode_explicit_formula {lam : ℝ} {z g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0))
    (hz : ∀ t ∈ Ici (0 : ℝ), HasDerivAt z (-lam * z t + g t) t) :
    ∀ t ∈ Ici (0 : ℝ),
      z t = Real.exp (-lam * t) * z 0 + ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * g s := by
  intro t ht
  let F : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * z s
  let G : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, Real.exp (lam * u) * g u
  have hintegrand_cont : ContinuousOn (fun u ↦ Real.exp (lam * u) * g u) (Ici 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hg
  have hF_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt F (Real.exp (lam * s) * g s) s := by
    intro s hs
    have hexp : HasDerivAt (fun u ↦ Real.exp (lam * u)) (Real.exp (lam * s) * lam) s := by
      simpa using ((hasDerivAt_id s).const_mul lam).exp
    exact (hexp.mul (hz s hs)).congr_deriv (by ring)
  have hG_cont : ContinuousOn G (Ici 0) := by
    intro s hs
    have hs1 : 0 ≤ s + 1 := by linarith [show (0 : ℝ) ≤ s from hs]
    have hint : IntervalIntegrable (fun u ↦ Real.exp (lam * u) * g u) volume 0 (s + 1) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hs1]
      exact hintegrand_cont.mono Icc_subset_Ici_self
    have hprim := intervalIntegral.continuousOn_primitive_interval' hint
      (left_mem_uIcc (a := 0) (b := s + 1))
    rw [uIcc_of_le hs1] at hprim
    have hsub : Icc (0 : ℝ) (s + 1) ∈ 𝓝[Ici 0] s := by
      rw [mem_nhdsWithin]
      refine ⟨Ioo (-1) (s + 1), isOpen_Ioo,
        ⟨by linarith [show (0 : ℝ) ≤ s from hs], by linarith⟩, ?_⟩
      intro u hu
      exact ⟨hu.2, hu.1.2.le⟩
    exact ContinuousWithinAt.mono_of_mem_nhdsWithin (hprim s ⟨hs, by linarith⟩) hsub
  have hG_deriv : ∀ s : ℝ, 0 < s → HasDerivAt G (Real.exp (lam * s) * g s) s := by
    intro s hs
    have hint : IntervalIntegrable (fun u ↦ Real.exp (lam * u) * g u) volume 0 s := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hs.le]
      exact hintegrand_cont.mono Icc_subset_Ici_self
    have hmeas : StronglyMeasurableAtFilter (fun u ↦ Real.exp (lam * u) * g u) (𝓝 s) :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
        (hintegrand_cont.mono Ioi_subset_Ici_self) s hs
    have hcontAt : ContinuousAt (fun u ↦ Real.exp (lam * u) * g u) s :=
      (hintegrand_cont.mono Ioi_subset_Ici_self).continuousAt (Ioi_mem_nhds hs)
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
  have hdiff_zero : F t - G t = F 0 - G 0 := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rfl
    · have hF_cont : ContinuousOn F (Icc 0 t) :=
        fun s hs ↦ (hF_deriv s hs.1).continuousAt.continuousWithinAt
      have hmvt := exists_hasDerivAt_eq_slope (fun s ↦ F s - G s) (fun _ ↦ 0) ht_pos
        (hF_cont.sub (hG_cont.mono Icc_subset_Ici_self))
        (fun s hs ↦ ((hF_deriv s hs.1.le).sub (hG_deriv s hs.1)).congr_deriv (sub_self _))
      rcases hmvt with ⟨c, _, hslope⟩
      have hdiv : ((F t - G t) - (F 0 - G 0)) / (t - 0) = 0 := hslope.symm
      rw [sub_zero, div_eq_zero_iff] at hdiv
      linarith [hdiv.resolve_right ht_pos.ne']
  have hF0 : F 0 = z 0 := by simp [F]
  have hG0 : G 0 = 0 := by simp [G]
  have hFt : F t = z 0 + G t := by linarith
  have hmul := congrArg (fun x ↦ Real.exp (-lam * t) * x) hFt
  dsimp only [F, G] at hmul
  rw [← mul_assoc, ← Real.exp_add, show -lam * t + lam * t = 0 by ring, Real.exp_zero,
    one_mul, mul_add, ← intervalIntegral.integral_const_mul] at hmul
  rw [hmul]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Input-to-state stability (ISS) bound for `z'(t) = -λ z(t) + g(t)` when `λ > 0` and
`|g(s)| ≤ M` on `[0, t]`. -/
theorem linear_ode_iss_bound {lam M t : ℝ} {z g : ℝ → ℝ}
    (hlam : 0 < lam) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hg : ContinuousOn g (Ici 0))
    (hz : ∀ s ∈ Ici (0 : ℝ), HasDerivAt z (-lam * z s + g s) s)
    (hg_bound : ∀ s ∈ Icc (0 : ℝ) t, |g s| ≤ M) :
    |z t| ≤ Real.exp (-lam * t) * |z 0| + M / lam * (1 - Real.exp (-lam * t)) ∧
    |z t| ≤ Real.exp (-lam * t) * |z 0| + M / lam := by
  have hexp_eq := linear_ode_explicit_formula hg hz t ht
  have hint_bound :
      ‖∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * g s‖ ≤
        ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * M := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht
      (Filter.Eventually.of_forall fun s hs ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hg_bound s ⟨hs.1.le, hs.2⟩) (Real.exp_nonneg _)
    · exact ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).mul
        continuous_const).intervalIntegrable 0 t
  have hint_eval :
      ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * M = M / lam * (1 - Real.exp (-lam * t)) := by
    have hanti : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun u ↦ M / lam * Real.exp (-lam * (t - u)))
          (Real.exp (-lam * (t - s)) * M) s := by
      intro s _
      have hinner : HasDerivAt (fun u ↦ -lam * (t - u)) lam s := by
        simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-lam)
      refine ((hinner.exp).const_mul (M / lam)).congr_deriv ?_
      field_simp [hlam.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
      (((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).mul
        continuous_const).intervalIntegrable 0 t)]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
    ring
  have habs : |z t| ≤ Real.exp (-lam * t) * |z 0| + M / lam * (1 - Real.exp (-lam * t)) := by
    calc
      |z t| = |Real.exp (-lam * t) * z 0 + ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * g s| := by
        rw [hexp_eq]
      _ ≤ |Real.exp (-lam * t) * z 0| +
          ‖∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * g s‖ := by
        simpa only [Real.norm_eq_abs] using
          abs_add_le (Real.exp (-lam * t) * z 0)
            (∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * g s)
      _ = Real.exp (-lam * t) * |z 0| +
          ‖∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * g s‖ := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (-lam * t) * |z 0| + M / lam * (1 - Real.exp (-lam * t)) := by
        linarith [hint_bound, hint_eval]
  refine ⟨habs, habs.trans ?_⟩
  have h1 : M / lam * (1 - Real.exp (-lam * t)) ≤ M / lam := by
    have : 0 ≤ M / lam * Real.exp (-lam * t) := by positivity
    linarith
  linarith

/-- Exponential input-to-state decay for `z'(t) = -λ z(t) + g(t)` when `λ > 0` and
`|g(s)| ≤ C₁ e^{-μ s}` (`μ > 0`): with `α = min λ μ / 2 > 0`,
`|z(t)| ≤ (|z(0)| + 2 C₁ / λ) e^{-α t}` for all `t ≥ 0`. -/
theorem linear_ode_exp_decay_of_input_decay {lam mu C₁ : ℝ} {z g : ℝ → ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hC₁ : 0 ≤ C₁)
    (hg : ContinuousOn g (Ici 0))
    (hz : ∀ s ∈ Ici (0 : ℝ), HasDerivAt z (-lam * z s + g s) s)
    (hg_decay : ∀ s ∈ Ici (0 : ℝ), |g s| ≤ C₁ * Real.exp (-mu * s)) :
    let alpha := min lam mu / 2
    0 < alpha ∧ ∀ t ∈ Ici (0 : ℝ), |z t| ≤ (|z 0| + 2 * C₁ / lam) * Real.exp (-alpha * t) := by
  intro alpha
  have halpha_pos : 0 < alpha := by
    change 0 < min lam mu / 2
    have : 0 < min lam mu := lt_min hlam hmu
    linarith
  have halpha_le_lam : alpha ≤ lam := by
    change min lam mu / 2 ≤ lam
    linarith [min_le_left lam mu]
  have halpha_le_mu : alpha ≤ mu := by
    change min lam mu / 2 ≤ mu
    linarith [min_le_right lam mu]
  have hlam_sub_pos : 0 < lam - alpha := by
    change 0 < lam - min lam mu / 2
    linarith [min_le_left lam mu]
  refine ⟨halpha_pos, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := ht
  have hexp_eq := linear_ode_explicit_formula hg hz t ht0
  have hint_bound :
      ‖∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * g s‖ ≤
        ∫ s in (0 : ℝ)..t, C₁ * Real.exp (-alpha * t) * Real.exp (-(lam - alpha) * (t - s)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht0
      (Filter.Eventually.of_forall fun s hs ↦ ?_) ?_
    · have hs0 : 0 ≤ s := hs.1.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        Real.exp (-lam * (t - s)) * |g s| ≤
            Real.exp (-lam * (t - s)) * (C₁ * Real.exp (-mu * s)) :=
          mul_le_mul_of_nonneg_left (hg_decay s hs0) (Real.exp_nonneg _)
        _ = C₁ * (Real.exp (-lam * (t - s)) * Real.exp (-mu * s)) := by ring
        _ ≤ C₁ * (Real.exp (-lam * (t - s)) * Real.exp (-alpha * s)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)) hC₁
          exact Real.exp_le_exp.mpr (by nlinarith)
        _ = C₁ * Real.exp (-alpha * t) * Real.exp (-(lam - alpha) * (t - s)) := by
          rw [← Real.exp_add, mul_assoc C₁, ← Real.exp_add]
          congr 2
          ring
    · exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable 0 t
  have hint_eval :
      ∫ s in (0 : ℝ)..t, C₁ * Real.exp (-alpha * t) * Real.exp (-(lam - alpha) * (t - s)) =
        C₁ * Real.exp (-alpha * t) / (lam - alpha) * (1 - Real.exp (-(lam - alpha) * t)) := by
    let c := C₁ * Real.exp (-alpha * t)
    let b := lam - alpha
    have hb : b ≠ 0 := hlam_sub_pos.ne'
    have hanti : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun u ↦ c / b * Real.exp (-b * (t - u))) (c * Real.exp (-b * (t - s))) s := by
      intro s _
      have hinner : HasDerivAt (fun u ↦ -b * (t - u)) b s := by
        simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-b)
      refine ((hinner.exp).const_mul (c / b)).congr_deriv ?_
      field_simp [hb]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable 0 t)]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
    ring
  have hterm1 : Real.exp (-lam * t) * |z 0| ≤ |z 0| * Real.exp (-alpha * t) := by
    rw [mul_comm (Real.exp (-lam * t)) |z 0|]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (abs_nonneg _)
  have hterm2 :
      C₁ * Real.exp (-alpha * t) / (lam - alpha) * (1 - Real.exp (-(lam - alpha) * t)) ≤
        (2 * C₁ / lam) * Real.exp (-alpha * t) := by
    have h1 : C₁ * Real.exp (-alpha * t) / (lam - alpha) * (1 - Real.exp (-(lam - alpha) * t)) ≤
        C₁ * Real.exp (-alpha * t) / (lam - alpha) := by
      have : 0 ≤ C₁ * Real.exp (-alpha * t) / (lam - alpha) * Real.exp (-(lam - alpha) * t) := by
        positivity
      linarith
    have h2 :
        C₁ * Real.exp (-alpha * t) / (lam - alpha) ≤ (2 * C₁ / lam) * Real.exp (-alpha * t) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hlam_sub_pos hlam]
      have hlam_half : lam / 2 ≤ lam - alpha := by
        change lam / 2 ≤ lam - min lam mu / 2
        linarith [min_le_left lam mu]
      have hnonneg : 0 ≤ C₁ * Real.exp (-alpha * t) := by positivity
      nlinarith
    exact h1.trans h2
  calc
    |z t| = |Real.exp (-lam * t) * z 0 + ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * g s| := by
      rw [hexp_eq]
    _ ≤ |Real.exp (-lam * t) * z 0| +
        ‖∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * g s‖ := by
      simpa only [Real.norm_eq_abs] using
        abs_add_le (Real.exp (-lam * t) * z 0)
          (∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * g s)
    _ = Real.exp (-lam * t) * |z 0| +
        ‖∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * g s‖ := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ |z 0| * Real.exp (-alpha * t) + (2 * C₁ / lam) * Real.exp (-alpha * t) := by
      linarith [hint_bound, hint_eval, hterm1, hterm2]
    _ = (|z 0| + 2 * C₁ / lam) * Real.exp (-alpha * t) := by ring

/-- Forward invariance of `[0, K]` for the logistic-type ODE `x₁'(t) = r(t) x₁(t) (1 - x₁(t) / K)`
when `K > 0`, `r` is continuous on `[0, ∞)`, and `x₁(0) ∈ [0, K]`. -/
theorem logistic_invariance_Icc {K : ℝ} {x₁ r : ℝ → ℝ}
    (hK : 0 < K) (hr : ContinuousOn r (Ici 0)) (hx₁₀ : x₁ 0 ∈ Icc 0 K)
    (hx₁ : ∀ t ∈ Ici (0 : ℝ), HasDerivAt x₁ (r t * x₁ t * (1 - x₁ t / K)) t) :
    ∀ t ∈ Ici (0 : ℝ), x₁ t ∈ Icc 0 K := by
  have hx₁_cont : ContinuousOn x₁ (Ici 0) :=
    fun t ht ↦ (hx₁ t ht).continuousAt.continuousWithinAt
  have hlower : ∀ t ∈ Ici (0 : ℝ), 0 ≤ x₁ t := by
    have h := nonpos_of_hasDerivAt_le_mul_on_Ici
      (f := fun s ↦ -x₁ s) (f' := fun s ↦ -(r s * x₁ s * (1 - x₁ s / K)))
      (q := fun s ↦ r s * (1 - x₁ s / K))
      (by linarith [hx₁₀.1])
      (hr.mul (continuousOn_const.sub (hx₁_cont.div_const K)))
      (fun s hs ↦ (hx₁ s hs).neg)
      (fun s _ ↦ le_of_eq (by ring))
    intro t ht
    linarith [h t ht]
  have hupper : ∀ t ∈ Ici (0 : ℝ), x₁ t ≤ K := by
    have h := nonpos_of_hasDerivAt_le_mul_on_Ici
      (f := fun s ↦ x₁ s - K) (f' := fun s ↦ r s * x₁ s * (1 - x₁ s / K))
      (q := fun s ↦ -(r s * x₁ s / K))
      (by linarith [hx₁₀.2])
      ((hr.mul hx₁_cont).div_const K |>.neg)
      (fun s hs ↦ (hx₁ s hs).sub_const K)
      (fun s _ ↦ le_of_eq (by field_simp [hK.ne']; ring))
    intro t ht
    linarith [h t ht]
  intro t ht
  exact ⟨hlower t ht, hupper t ht⟩

/-- Exact Bernoulli/logistic comparison trajectory
`ȳ(t) = y₀ e^{-δ t} / (1 - (y₀ / K)(1 - e^{-δ t}))` solving `ȳ'(t) = -δ ȳ(t) (1 - ȳ(t) / K)`
with `ȳ(0) = y₀`. -/
@[expose]
noncomputable def bernoulliUpper (K delta y₀ t : ℝ) : ℝ :=
  y₀ * Real.exp (-delta * t) / (1 - (y₀ / K) * (1 - Real.exp (-delta * t)))

theorem bernoulliUpper_def (K delta y₀ t : ℝ) :
    bernoulliUpper K delta y₀ t =
      y₀ * Real.exp (-delta * t) / (1 - (y₀ / K) * (1 - Real.exp (-delta * t))) := rfl

@[simp]
theorem bernoulliUpper_apply (K delta y₀ t : ℝ) :
    bernoulliUpper K delta y₀ t =
      y₀ * Real.exp (-delta * t) / (1 - (y₀ / K) * (1 - Real.exp (-delta * t))) := rfl

/-- Closed-form formula for `bernoulliUpper K δ y₀ t`. -/
theorem bernoulliUpper_eq {K delta y₀ t : ℝ}
    (_hK : 0 < K) (_hdelta : 0 < delta) (_hy₀ : 0 ≤ y₀) (_hy₀_lt : y₀ < K) (_ht : 0 ≤ t) :
    bernoulliUpper K delta y₀ t =
      y₀ * Real.exp (-delta * t) / (1 - (y₀ / K) * (1 - Real.exp (-delta * t))) := rfl

/-- Initial value `bernoulliUpper K δ y₀ 0 = y₀`. -/
theorem bernoulliUpper_zero (K delta y₀ : ℝ) :
    bernoulliUpper K delta y₀ 0 = y₀ := by
  simp [bernoulliUpper_apply]

/-- Positivity of the denominator `1 - (y₀ / K)(1 - e^{-δ t})` for `K > 0`, `δ > 0`, `0 ≤ y₀ < K`,
and `t ≥ 0`. -/
theorem bernoulliUpper_denom_pos {K delta y₀ t : ℝ}
    (hK : 0 < K) (hdelta : 0 < delta) (hy₀ : 0 ≤ y₀) (hy₀_lt : y₀ < K) (ht : 0 ≤ t) :
    0 < 1 - (y₀ / K) * (1 - Real.exp (-delta * t)) := by
  have hexp_le : Real.exp (-delta * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hsub_ge : 0 ≤ 1 - Real.exp (-delta * t) := sub_nonneg.mpr hexp_le
  have hsub_lt : 1 - Real.exp (-delta * t) < 1 := by linarith [Real.exp_pos (-delta * t)]
  have hy₀K_lt : y₀ / K < 1 := (div_lt_one hK).mpr hy₀_lt
  have hy₀K_nonneg : 0 ≤ y₀ / K := div_nonneg hy₀ hK.le
  nlinarith

/-- Exact ODE derivative `ȳ'(t) = -δ ȳ(t) (1 - ȳ(t) / K)` of `bernoulliUpper`. -/
theorem hasDerivAt_bernoulliUpper {K delta y₀ t : ℝ}
    (hK : 0 < K) (hdelta : 0 < delta) (hy₀ : 0 ≤ y₀) (hy₀_lt : y₀ < K) (ht : 0 ≤ t) :
    HasDerivAt (bernoulliUpper K delta y₀)
      (-delta * bernoulliUpper K delta y₀ t * (1 - bernoulliUpper K delta y₀ t / K)) t := by
  let N : ℝ → ℝ := fun s ↦ y₀ * Real.exp (-delta * s)
  let D : ℝ → ℝ := fun s ↦ 1 - (y₀ / K) * (1 - Real.exp (-delta * s))
  have hexp_deriv : HasDerivAt (fun s ↦ Real.exp (-delta * s))
      (Real.exp (-delta * t) * (-delta)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-delta)).exp
  have hN : HasDerivAt N (y₀ * (Real.exp (-delta * t) * (-delta))) t :=
    hexp_deriv.const_mul y₀
  have hD : HasDerivAt D (0 - (y₀ / K) * (0 - Real.exp (-delta * t) * (-delta))) t :=
    (hasDerivAt_const t (1 : ℝ)).sub
      (((hasDerivAt_const t (1 : ℝ)).sub hexp_deriv).const_mul (y₀ / K))
  have hD_pos : 0 < D t := bernoulliUpper_denom_pos hK hdelta hy₀ hy₀_lt ht
  have hdiv := hN.div hD hD_pos.ne'
  rw [show bernoulliUpper K delta y₀ = fun s ↦ N s / D s from
    funext (bernoulliUpper_apply K delta y₀)]
  refine hdiv.congr_deriv ?_
  have hD_ne : D t ≠ 0 := hD_pos.ne'
  dsimp only [N, D] at hD_ne ⊢
  generalize Real.exp (-delta * t) = E at hD_ne ⊢
  have hDen2 : K - y₀ * (1 - E) ≠ 0 := by
    intro h
    apply hD_ne
    have : y₀ / K * (1 - E) = 1 := by
      rw [div_mul_eq_mul_div, div_eq_one_iff_eq hK.ne']
      linarith
    linarith
  field_simp [hK.ne', hDen2]
  ring

/-- Exponential upper bound `bernoulliUpper K δ y₀ t ≤ (y₀ / (1 - y₀ / K)) e^{-δ t}`. -/
theorem bernoulliUpper_le_scaled_exp {K delta y₀ t : ℝ}
    (hK : 0 < K) (hy₀ : 0 ≤ y₀) (hy₀_lt : y₀ < K) :
    bernoulliUpper K delta y₀ t ≤ (y₀ / (1 - y₀ / K)) * Real.exp (-delta * t) := by
  rw [bernoulliUpper_apply]
  have h1 : 0 < 1 - y₀ / K := sub_pos.mpr ((div_lt_one hK).mpr hy₀_lt)
  have hexp_nonneg : 0 ≤ Real.exp (-delta * t) := Real.exp_nonneg _
  have h2 : 1 - y₀ / K ≤ 1 - (y₀ / K) * (1 - Real.exp (-delta * t)) := by
    have : 0 ≤ (y₀ / K) * Real.exp (-delta * t) := mul_nonneg (div_nonneg hy₀ hK.le) hexp_nonneg
    linarith
  calc
    y₀ * Real.exp (-delta * t) / (1 - (y₀ / K) * (1 - Real.exp (-delta * t)))
      ≤ y₀ * Real.exp (-delta * t) / (1 - y₀ / K) :=
        div_le_div_of_nonneg_left (mul_nonneg hy₀ hexp_nonneg) h1 h2
    _ = (y₀ / (1 - y₀ / K)) * Real.exp (-delta * t) := by ring

/-- Differential inequality comparison for `y'(t) ≤ -δ y(t) (1 - y(t) / K)` on `[0, ∞)` when
`0 ≤ y(0) ≤ y₀ < K`: yields the sharp Bernoulli trajectory bound, the scaled exponential bound
`(y₀ / (1 - y₀ / K)) e^{-δ t}`, and the direct exponential bound `y₀ e^{-δ(1 - y₀/K) t}`. -/
theorem bernoulli_decay_bound {K delta y₀ : ℝ} {y y' : ℝ → ℝ}
    (hK : 0 < K) (hdelta : 0 < delta) (hy₀ : 0 ≤ y₀) (hy₀_lt : y₀ < K)
    (hy_init : y 0 ≤ y₀)
    (hy_in : ∀ t ∈ Ici (0 : ℝ), y t ∈ Icc 0 K)
    (hy' : ∀ t ∈ Ici (0 : ℝ), HasDerivAt y (y' t) t)
    (hineq : ∀ t ∈ Ici (0 : ℝ), y' t ≤ -delta * y t * (1 - y t / K)) :
    ∀ t ∈ Ici (0 : ℝ),
      y t ≤ bernoulliUpper K delta y₀ t ∧
      y t ≤ y₀ * Real.exp (-delta * t) / (1 - (y₀ / K) * (1 - Real.exp (-delta * t))) ∧
      y t ≤ (y₀ / (1 - y₀ / K)) * Real.exp (-delta * t) ∧
      y t ≤ y₀ * Real.exp (-(delta * (1 - y₀ / K)) * t) := by
  intro t ht
  have hy_cont : ContinuousOn y (Ici 0) :=
    fun s hs ↦ (hy' s hs).continuousAt.continuousWithinAt
  let yb : ℝ → ℝ := bernoulliUpper K delta y₀
  let yb' : ℝ → ℝ := fun s ↦ -delta * yb s * (1 - yb s / K)
  have hyb_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt yb (yb' s) s :=
    fun s hs ↦ hasDerivAt_bernoulliUpper hK hdelta hy₀ hy₀_lt hs
  have hyb_cont : ContinuousOn yb (Ici 0) :=
    fun s hs ↦ (hyb_deriv s hs).continuousAt.continuousWithinAt
  have hbern : y t ≤ bernoulliUpper K delta y₀ t := by
    have hcomp := nonpos_of_hasDerivAt_le_mul_on_Ici
      (f := fun s ↦ y s - yb s) (f' := fun s ↦ y' s - yb' s)
      (q := fun s ↦ -delta * (1 - (y s + yb s) / K))
      (by simp [yb, hy_init])
      (continuousOn_const.mul (continuousOn_const.sub ((hy_cont.add hyb_cont).div_const K)))
      (fun s hs ↦ (hy' s hs).sub (hyb_deriv s hs))
      (fun s hs ↦ by
        dsimp only [yb']
        have h1 : y' s - -delta * yb s * (1 - yb s / K) ≤
            -delta * y s * (1 - y s / K) - -delta * yb s * (1 - yb s / K) :=
          sub_le_sub_right (hineq s hs) _
        refine h1.trans_eq ?_
        field_simp [hK.ne']
        ring)
      t ht
    linarith
  have hclosed :
      y t ≤ y₀ * Real.exp (-delta * t) / (1 - (y₀ / K) * (1 - Real.exp (-delta * t))) := by
    rw [← bernoulliUpper_apply]
    exact hbern
  have hscaled : y t ≤ (y₀ / (1 - y₀ / K)) * Real.exp (-delta * t) :=
    hbern.trans (bernoulliUpper_le_scaled_exp hK hy₀ hy₀_lt)
  have hdirect : y t ≤ y₀ * Real.exp (-(delta * (1 - y₀ / K)) * t) := by
    have hy_le_y₀ : ∀ s ∈ Ici (0 : ℝ), y s ≤ y₀ := by
      intro s hs
      have hsub := nonpos_of_hasDerivAt_le_mul_on_Ici
        (f := fun u ↦ y u - y₀) (f' := y') (q := fun _ ↦ 0)
        (by linarith) continuousOn_const
        (fun u hu ↦ (hy' u hu).sub_const y₀)
        (fun u hu ↦ by
          simp only [zero_mul]
          have h1 := (hy_in u hu).1
          have h2 : 0 ≤ 1 - y u / K := sub_nonneg.mpr ((div_le_one hK).mpr (hy_in u hu).2)
          have hprod : 0 ≤ y u * (1 - y u / K) := mul_nonneg h1 h2
          exact (hineq u hu).trans (by nlinarith))
        s hs
      linarith
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa using hy_init
    · let alpha := delta * (1 - y₀ / K)
      have hlin := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht
        (hy_cont.mono Icc_subset_Ici_self) continuousOn_const intervalIntegrable_const
        (fun s hs ↦ hy' s hs.1.le)
        (fun s hs ↦ by
          have hs0 : 0 ≤ s := hs.1.le
          have hys0 : 0 ≤ y s := (hy_in s hs0).1
          have hys_le : y s ≤ y₀ := hy_le_y₀ s hs0
          have hfac : 1 - y₀ / K ≤ 1 - y s / K := by
            have : y s / K ≤ y₀ / K := div_le_div_of_nonneg_right hys_le hK.le
            linarith
          have hmul_fac : y s * (1 - y₀ / K) ≤ y s * (1 - y s / K) :=
            mul_le_mul_of_nonneg_left hfac hys0
          calc
            y' s ≤ -delta * y s * (1 - y s / K) := hineq s hs0
            _ ≤ -delta * y s * (1 - y₀ / K) := by nlinarith
            _ = -alpha * y s := by
              change -delta * y s * (1 - y₀ / K) = -(delta * (1 - y₀ / K)) * y s
              ring)
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hlin
      have hmul : y 0 * Real.exp (t * -alpha) ≤ y₀ * Real.exp (-alpha * t) := by
        rw [show t * -alpha = -alpha * t by ring]
        exact mul_le_mul_of_nonneg_right hy_init (Real.exp_nonneg _)
      exact hlin.trans hmul
  exact ⟨hbern, hclosed, hscaled, hdirect⟩

end Papers.arxiv_2408_12573
