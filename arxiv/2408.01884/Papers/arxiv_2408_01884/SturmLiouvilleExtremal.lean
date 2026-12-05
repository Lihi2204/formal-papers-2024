module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Michael M. H. Pang,
   "Optimal power‐weighted Birman–Hardy–Rellich‐type inequalities on finite intervals and
   annuli", arXiv:2408.01884, https://arxiv.org/abs/2408.01884, DOI:
   https://doi.org/10.1112/blms.70063. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01884.TranscendentalRoot
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sturm--Liouville Fundamental Solutions and Extremals for Integral Hardy Inequalities

This module formalizes Lemma 2.1 (eqs. `\lb{2.1}`--`\lb{2.10}`) and the unified all-`α`
extremal functions and double-integral eigenfunction identities from Section 2 of Fritz Gesztesy
and Michael M. H. Pang, *Optimal Power-Weighted Birman--Hardy--Rellich-type Inequalities on Finite
Intervals and Annuli* (`arXiv:2408.01884`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2408.01884».tanHardyExtremal`,
  `Papers.«arxiv-2408.01884».optimalIntegralHardyExtremal`:
  the trigonometric and unified all-`α` extremal functions for the power-weighted integral Hardy
  inequality on finite intervals.
* `Papers.«arxiv-2408.01884».sturmLiouvilleSolCos`,
  `Papers.«arxiv-2408.01884».sturmLiouvilleSolSin`,
  `Papers.«arxiv-2408.01884».sturmLiouvilleSolCos_ode`,
  `Papers.«arxiv-2408.01884».sturmLiouvilleSolSin_ode`,
  `Papers.«arxiv-2408.01884».linearIndependent_sturmLiouvilleSol`:
  linearly independent fundamental solutions of `-(x^(2 - α) (x^α y)')' = L y` on `[1, b]`
  (Lemma `\lb{l2.1}`(i)).
* `Papers.«arxiv-2408.01884».tanHardyExtremal_ode`,
  `Papers.«arxiv-2408.01884».tanHardyExtremal_bc_left`,
  `Papers.«arxiv-2408.01884».tanHardyExtremal_bc_right`,
  `Papers.«arxiv-2408.01884».tanHardyExtremal_ne_zero`,
  `Papers.«arxiv-2408.01884».tanHardyExtremal_double_integral`,
  `Papers.«arxiv-2408.01884».tanHardyExtremal_abs_double_integral`,
  `Papers.«arxiv-2408.01884».optimalIntegralHardyExtremal_abs_double_integral`:
  regular Sturm--Liouville boundary value problem, non-vanishing on `[1, b)`, and double-integral
  eigenfunction identities (Lemma `\lb{l2.1}`(ii)--(iii) and all-`α` extension).

## Source correspondence

* Lemma `\lb{l2.1}` (Eq. `\lb{2.1}`--`\lb{2.10}`): `sturmLiouvilleSolCos`,
  `sturmLiouvilleSolSin`, `sturmLiouvilleSolCos_ode`, `sturmLiouvilleSolSin_ode`,
  `linearIndependent_sturmLiouvilleSol`, `tanHardyExtremal_ode`, `tanHardyExtremal_bc_left`,
  `tanHardyExtremal_bc_right`, `tanHardyExtremal_ne_zero`, `tanHardyExtremal_double_integral`,
  `tanHardyExtremal_abs_double_integral`.

## Formalization Notes

* Consistent with `TranscendentalRoot.lean`, Lemma `\lb{l2.1}`(ii)--(iii) assumes a solution `C₀`
  of `\lb{2.4}`, which exists if and only if `(α - 1) * log b < 2`;
  `optimalIntegralHardyExtremal_ne_zero` and `optimalIntegralHardyExtremal_abs_double_integral`
  extend these properties unconditionally to all `α : ℝ`.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2408_01884

/-! ### Private analytic helpers -/

private lemma cos_ne_zero_of_mem_Ioo_pi {t : ℝ} (ht : t ∈ Ioo 0 Real.pi)
    (ht_ne : t ≠ Real.pi / 2) : Real.cos t ≠ 0 := by
  rcases lt_or_gt_of_ne ht_ne with hlt | hgt
  · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], hlt⟩).ne'
  · have hcos : Real.cos t < 0 := by
      rw [← neg_pos, ← Real.cos_sub_pi]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [ht.2]⟩
    exact hcos.ne


private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h : HasDerivAt (fun t ↦ Real.sinh t / Real.cosh t)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hcosh
  have hfn : (fun t ↦ Real.sinh t / Real.cosh t) = Real.tanh :=
    funext fun t ↦ (Real.tanh_eq_sinh_div_cosh t).symm
  rw [hfn] at h
  convert h using 1
  have hsq := Real.cosh_sq_sub_sinh_sq x
  field_simp [hcosh]; linarith

private lemma continuous_tanh : Continuous Real.tanh :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_tanh x).continuousAt

private lemma strictMono_tanh : StrictMono Real.tanh :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [(hasDerivAt_tanh x).deriv]
    exact div_pos one_pos (sq_pos_of_pos (Real.cosh_pos x))


private lemma hasDerivAt_cos_mul (C u : ℝ) :
    HasDerivAt (fun x ↦ Real.cos (C * x)) (-C * Real.sin (C * u)) u := by
  have h : HasDerivAt (fun x ↦ Real.cos (C * x)) (-Real.sin (C * u) * (C * 1)) u :=
    (Real.hasDerivAt_cos (C * u)).comp u ((hasDerivAt_id u).const_mul C)
  convert h using 1; ring

private lemma hasDerivAt_sin_mul (C u : ℝ) :
    HasDerivAt (fun x ↦ Real.sin (C * x)) (C * Real.cos (C * u)) u := by
  have h : HasDerivAt (fun x ↦ Real.sin (C * x)) (Real.cos (C * u) * (C * 1)) u :=
    (Real.hasDerivAt_sin (C * u)).comp u ((hasDerivAt_id u).const_mul C)
  convert h using 1; ring

private lemma hasDerivAt_cosh_mul (γ u : ℝ) :
    HasDerivAt (fun x ↦ Real.cosh (γ * x)) (γ * Real.sinh (γ * u)) u := by
  have h : HasDerivAt (fun x ↦ Real.cosh (γ * x)) (Real.sinh (γ * u) * (γ * 1)) u :=
    (Real.hasDerivAt_cosh (γ * u)).comp u ((hasDerivAt_id u).const_mul γ)
  convert h using 1; ring

private lemma hasDerivAt_sinh_mul (γ u : ℝ) :
    HasDerivAt (fun x ↦ Real.sinh (γ * x)) (γ * Real.cosh (γ * u)) u := by
  have h : HasDerivAt (fun x ↦ Real.sinh (γ * x)) (Real.cosh (γ * u) * (γ * 1)) u :=
    (Real.hasDerivAt_sinh (γ * u)).comp u ((hasDerivAt_id u).const_mul γ)
  convert h using 1; ring

private lemma continuousOn_rpow_mul_comp_log {r a b : ℝ} {g : ℝ → ℝ}
    (ha : 0 < a) (hg : Continuous g) :
    ContinuousOn (fun x ↦ x ^ r * g (Real.log x)) (Icc a b) :=
  ContinuousOn.mul
    (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (lt_of_lt_of_le ha hx.1).ne')
    (hg.comp_continuousOn (Real.continuousOn_log.mono fun _ hx ↦ (lt_of_lt_of_le ha hx.1).ne'))

/-! ### Part 1: Trigonometric transcendental root predicate -/

/-- The trigonometric extremal function
`(x / a) ^ (-(α + 1) / 2) * ((2 / (1 - α)) * β * cos(β * log(x / a)) + sin(β * log(x / a)))`
for the power-weighted integral Hardy inequality. -/
noncomputable def tanHardyExtremal (α a β x : ℝ) : ℝ :=
  (x / a) ^ (-(α + 1) / 2) *
    ((2 / (1 - α)) * β * Real.cos (β * Real.log (x / a)) + Real.sin (β * Real.log (x / a)))

/-- Definitional unfolding of `tanHardyExtremal`. -/
theorem tanHardyExtremal_def (α a β x : ℝ) :
    tanHardyExtremal α a β x =
      (x / a) ^ (-(α + 1) / 2) *
        ((2 / (1 - α)) * β * Real.cos (β * Real.log (x / a)) +
          Real.sin (β * Real.log (x / a))) :=
  rfl

/-- Scale reduction of `tanHardyExtremal` to `a = 1`. -/
theorem tanHardyExtremal_scale (α a β x : ℝ) :
    tanHardyExtremal α a β x = tanHardyExtremal α 1 β (x / a) := by
  simp [tanHardyExtremal]

/-- The unified extremal function for the power-weighted integral Hardy inequality on `(a, b)`
covering all `α : ℝ` across the `α = 1`, subcritical trigonometric, critical logarithmic, and
supercritical hyperbolic regimes. -/
noncomputable def optimalIntegralHardyExtremal (α a b x : ℝ) : ℝ :=
  if α = 1 then
    (x / a) ^ (-1 : ℝ) * Real.cos (Real.pi * Real.log (x / a) / (2 * Real.log (b / a)))
  else if (α - 1) * Real.log (b / a) < 2 then
    tanHardyExtremal α a (tanHardyRoot α a b) x
  else if (α - 1) * Real.log (b / a) = 2 then
    (x / a) ^ (-(α + 1) / 2) * (1 - Real.log (x / a) / Real.log (b / a))
  else
    (x / a) ^ (-(α + 1) / 2) *
      ((2 / (α - 1)) * tanhHardyRoot α a b *
        Real.cosh (tanhHardyRoot α a b * Real.log (x / a)) -
      Real.sinh (tanhHardyRoot α a b * Real.log (x / a)))

/-- Definitional unfolding of `optimalIntegralHardyExtremal`. -/
theorem optimalIntegralHardyExtremal_def (α a b x : ℝ) :
    optimalIntegralHardyExtremal α a b x =
      if α = 1 then
        (x / a) ^ (-1 : ℝ) * Real.cos (Real.pi * Real.log (x / a) / (2 * Real.log (b / a)))
      else if (α - 1) * Real.log (b / a) < 2 then
        tanHardyExtremal α a (tanHardyRoot α a b) x
      else if (α - 1) * Real.log (b / a) = 2 then
        (x / a) ^ (-(α + 1) / 2) * (1 - Real.log (x / a) / Real.log (b / a))
      else
        (x / a) ^ (-(α + 1) / 2) *
          ((2 / (α - 1)) * tanhHardyRoot α a b *
            Real.cosh (tanhHardyRoot α a b * Real.log (x / a)) -
          Real.sinh (tanhHardyRoot α a b * Real.log (x / a))) :=
  rfl

/-- Evaluation of `optimalIntegralHardyExtremal` at `α = 1`. -/
theorem optimalIntegralHardyExtremal_eq_one (a b x : ℝ) :
    optimalIntegralHardyExtremal 1 a b x =
      (x / a) ^ (-1 : ℝ) * Real.cos (Real.pi * Real.log (x / a) / (2 * Real.log (b / a))) := by
  simp [optimalIntegralHardyExtremal]

/-- Evaluation of `optimalIntegralHardyExtremal` in the subcritical trigonometric regime. -/
theorem optimalIntegralHardyExtremal_eq_tan {α a b : ℝ} (hα : α ≠ 1)
    (hcond : (α - 1) * Real.log (b / a) < 2) (x : ℝ) :
    optimalIntegralHardyExtremal α a b x = tanHardyExtremal α a (tanHardyRoot α a b) x := by
  simp [optimalIntegralHardyExtremal, hα, hcond]

/-- Evaluation of `optimalIntegralHardyExtremal` at the critical threshold
`(α - 1) * log(b / a) = 2`. -/
theorem optimalIntegralHardyExtremal_eq_crit {α a b : ℝ}
    (hcond : (α - 1) * Real.log (b / a) = 2) (x : ℝ) :
    optimalIntegralHardyExtremal α a b x =
      (x / a) ^ (-(α + 1) / 2) * (1 - Real.log (x / a) / Real.log (b / a)) := by
  have hα : α ≠ 1 := fun h ↦ by rw [h] at hcond; norm_num at hcond
  simp [optimalIntegralHardyExtremal, hα, hcond]

/-- Evaluation of `optimalIntegralHardyExtremal` in the supercritical hyperbolic regime. -/
theorem optimalIntegralHardyExtremal_eq_tanh {α a b : ℝ}
    (hcond : 2 < (α - 1) * Real.log (b / a)) (x : ℝ) :
    optimalIntegralHardyExtremal α a b x =
      (x / a) ^ (-(α + 1) / 2) *
        ((2 / (α - 1)) * tanhHardyRoot α a b *
          Real.cosh (tanhHardyRoot α a b * Real.log (x / a)) -
        Real.sinh (tanhHardyRoot α a b * Real.log (x / a))) := by
  have hα : α ≠ 1 := fun h ↦ by rw [h] at hcond; norm_num at hcond
  have hlt : ¬ (α - 1) * Real.log (b / a) < 2 := not_lt.mpr hcond.le
  have hne : (α - 1) * Real.log (b / a) ≠ 2 := ne_of_gt hcond
  simp [optimalIntegralHardyExtremal, hα, hlt, hne]

/-- Scale invariance of `optimalIntegralHardyExtremal`: for `0 < a`,
`optimalIntegralHardyExtremal α a b x = optimalIntegralHardyExtremal α 1 (b / a) (x / a)`. -/
theorem optimalIntegralHardyExtremal_scale {α a b x : ℝ} (ha : 0 < a) :
    optimalIntegralHardyExtremal α a b x = optimalIntegralHardyExtremal α 1 (b / a) (x / a) := by
  simp only [optimalIntegralHardyExtremal, div_one, tanHardyRoot_div_one ha,
    tanhHardyRoot_div_one ha, tanHardyExtremal_scale]

/-! ### Part 4: Master Sturm--Liouville calculus helpers and Lemma 2.1 -/

private lemma hasDerivAt_rpow_mul_comp_log {r x : ℝ} {h : ℝ → ℝ} {h' : ℝ}
    (hx : 0 < x) (hh : HasDerivAt h h' (Real.log x)) :
    HasDerivAt (fun s ↦ s ^ r * h (Real.log s))
      (x ^ (r - 1) * (r * h (Real.log x) + h')) x := by
  have hd : HasDerivAt (fun s ↦ s ^ r * h (Real.log s))
      (r * x ^ (r - 1) * h (Real.log x) + x ^ r * (h' * x⁻¹)) x :=
    (Real.hasDerivAt_rpow_const (p := r) (Or.inl hx.ne')).mul
      (hh.comp x (Real.hasDerivAt_log hx.ne'))
  convert hd using 1
  have hpow : x ^ r * x⁻¹ = x ^ (r - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hx, sub_eq_add_neg]
  calc x ^ (r - 1) * (r * h (Real.log x) + h')
      = r * x ^ (r - 1) * h (Real.log x) + (x ^ r * x⁻¹) * h' := by rw [hpow]; ring
    _ = r * x ^ (r - 1) * h (Real.log x) + x ^ r * (h' * x⁻¹) := by ring

private lemma rpow_mul_comp_log_ode {α L x : ℝ} {g g' g'' : ℝ → ℝ}
    (hx : 0 < x) (hg : ∀ u, HasDerivAt g (g' u) u) (hg' : ∀ u, HasDerivAt g' (g'' u) u)
    (hode : ((1 - α) ^ 2 / 4) * g (Real.log x) - g'' (Real.log x) = L * g (Real.log x)) :
    -deriv (fun t ↦ t ^ (2 - α) *
      deriv (fun s ↦ s ^ α * (s ^ (-(α + 1) / 2) * g (Real.log s))) t) x =
      L * (x ^ (-(α + 1) / 2) * g (Real.log x)) := by
  have hinner : ∀ t > 0,
      HasDerivAt (fun s ↦ s ^ α * (s ^ (-(α + 1) / 2) * g (Real.log s)))
        (t ^ ((α - 3) / 2) * (((α - 1) / 2) * g (Real.log t) + g' (Real.log t))) t := by
    intro t ht
    have h1 := hasDerivAt_rpow_mul_comp_log (r := (α - 1) / 2) ht (hg (Real.log t))
    have heq : (fun s ↦ s ^ α * (s ^ (-(α + 1) / 2) * g (Real.log s))) =ᶠ[𝓝 t]
        (fun s ↦ s ^ ((α - 1) / 2) * g (Real.log s)) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [← mul_assoc, ← Real.rpow_add hs]; congr 2; ring
    convert h1.congr_of_eventuallyEq heq using 1; congr 2; ring
  have houter_fn : (fun t ↦ t ^ (2 - α) *
      deriv (fun s ↦ s ^ α * (s ^ (-(α + 1) / 2) * g (Real.log s))) t) =ᶠ[𝓝 x]
      (fun t ↦ t ^ ((1 - α) / 2) * (((α - 1) / 2) * g (Real.log t) + g' (Real.log t))) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [(hinner t ht).deriv, ← mul_assoc, ← Real.rpow_add ht]; congr 2; ring
  have hcomb : HasDerivAt (fun u ↦ ((α - 1) / 2) * g u + g' u)
      (((α - 1) / 2) * g' (Real.log x) + g'' (Real.log x)) (Real.log x) :=
    ((hg (Real.log x)).const_mul ((α - 1) / 2)).add (hg' (Real.log x))
  have houter := (hasDerivAt_rpow_mul_comp_log (r := (1 - α) / 2) hx hcomb).congr_of_eventuallyEq
    houter_fn
  rw [houter.deriv, show (1 - α) / 2 - 1 = -(α + 1) / 2 by ring]
  calc -(x ^ (-(α + 1) / 2) * ((1 - α) / 2 * (((α - 1) / 2) * g (Real.log x) + g' (Real.log x)) +
        (((α - 1) / 2) * g' (Real.log x) + g'' (Real.log x))))
      = x ^ (-(α + 1) / 2) * (((1 - α) ^ 2 / 4) * g (Real.log x) - g'' (Real.log x)) := by ring
    _ = L * (x ^ (-(α + 1) / 2) * g (Real.log x)) := by rw [hode]; ring

private lemma rpow_mul_comp_log_double_integral {α b L x : ℝ} {g g' g'' : ℝ → ℝ}
    (hL : L ≠ 0) (hx : x ∈ Icc 1 b)
    (hg : ∀ u, HasDerivAt g (g' u) u) (hg' : ∀ u, HasDerivAt g' (g'' u) u)
    (hg_cont : Continuous g) (hg'_cont : Continuous g')
    (hode : ∀ u, ((1 - α) ^ 2 / 4) * g u - g'' u = L * g u)
    (hbc1 : ((α - 1) / 2) * g 0 + g' 0 = 0) (hbcb : g (Real.log b) = 0) :
    ∫ s in x..b, s ^ (α - 2) *
      (∫ t in (1 : ℝ)..s, t ^ (-(α + 1) / 2) * g (Real.log t)) =
      L⁻¹ * x ^ α * (x ^ (-(α + 1) / 2) * g (Real.log x)) := by
  let y : ℝ → ℝ := fun t ↦ t ^ (-(α + 1) / 2) * g (Real.log t)
  let u : ℝ → ℝ := fun t ↦ t ^ ((α - 1) / 2) * g (Real.log t)
  let u' : ℝ → ℝ := fun t ↦ t ^ ((α - 3) / 2) * (((α - 1) / 2) * g (Real.log t) + g' (Real.log t))
  let v : ℝ → ℝ := fun t ↦ t ^ ((1 - α) / 2) * (((α - 1) / 2) * g (Real.log t) + g' (Real.log t))
  have hv_deriv : ∀ t > 0, HasDerivAt (fun s ↦ -L⁻¹ * v s) (y t) t := by
    intro t ht
    have hcomb : HasDerivAt (fun w ↦ ((α - 1) / 2) * g w + g' w)
        (((α - 1) / 2) * g' (Real.log t) + g'' (Real.log t)) (Real.log t) :=
      ((hg (Real.log t)).const_mul ((α - 1) / 2)).add (hg' (Real.log t))
    have hv := (hasDerivAt_rpow_mul_comp_log (r := (1 - α) / 2) ht hcomb).const_mul (-L⁻¹)
    convert hv using 1
    rw [show (1 - α) / 2 - 1 = -(α + 1) / 2 by ring]
    calc y t = L⁻¹ * (t ^ (-(α + 1) / 2) * (L * g (Real.log t))) := by
          dsimp [y]; field_simp [hL]
      _ = L⁻¹ * (t ^ (-(α + 1) / 2) * (((1 - α) ^ 2 / 4) * g (Real.log t) - g'' (Real.log t))) :=
          by rw [← hode (Real.log t)]
      _ = -L⁻¹ * (t ^ (-(α + 1) / 2) *
          ((1 - α) / 2 * (((α - 1) / 2) * g (Real.log t) + g' (Real.log t)) +
            (((α - 1) / 2) * g' (Real.log t) + g'' (Real.log t)))) := by ring
  have hcongr : ∫ s in x..b, s ^ (α - 2) * (∫ t in (1 : ℝ)..s, y t) =
      ∫ s in x..b, -L⁻¹ * u' s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hx.2] at hs
    have hs1 : 1 ≤ s := le_trans hx.1 hs.1
    have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs1
    have hint : ∫ t in (1 : ℝ)..s, y t = -L⁻¹ * v s - (-L⁻¹ * v 1) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ -L⁻¹ * v t)
        (fun t ht ↦ ?_)
        ((continuousOn_rpow_mul_comp_log (r := -(α + 1) / 2) zero_lt_one
          hg_cont).intervalIntegrable_of_Icc hs1)
      rw [uIcc_of_le hs1] at ht
      exact hv_deriv t (lt_of_lt_of_le zero_lt_one ht.1)
    have hv1 : v 1 = 0 := by simp [v, hbc1]
    rw [hint, hv1, mul_zero, sub_zero]
    calc s ^ (α - 2) * (-L⁻¹ * v s)
        = -L⁻¹ * ((s ^ (α - 2) * s ^ ((1 - α) / 2)) *
            (((α - 1) / 2) * g (Real.log s) + g' (Real.log s))) := by dsimp [v]; ring
      _ = -L⁻¹ * u' s := by rw [← Real.rpow_add hs0]; dsimp [u']; congr 3; ring
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
  have hu'_cont : ContinuousOn (fun s ↦ -L⁻¹ * u' s) (Icc x b) :=
    continuousOn_const.mul (continuousOn_rpow_mul_comp_log (r := (α - 3) / 2) hx0
      ((continuous_const.mul hg_cont).add hg'_cont))
  have houter : ∫ s in x..b, -L⁻¹ * u' s = -L⁻¹ * u b - (-L⁻¹ * u x) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ -L⁻¹ * u s)
      (fun s hs ↦ ?_) (hu'_cont.intervalIntegrable_of_Icc hx.2)
    rw [uIcc_of_le hx.2] at hs
    have hs0 : 0 < s := lt_of_lt_of_le hx0 hs.1
    have hu := (hasDerivAt_rpow_mul_comp_log (r := (α - 1) / 2) hs0 (hg (Real.log s))).const_mul
      (-L⁻¹)
    convert hu using 2; dsimp [u']; congr 2; ring
  rw [hcongr, houter, show u b = 0 by simp [u, hbcb], mul_zero, zero_sub, neg_mul, neg_neg]
  calc L⁻¹ * u x = L⁻¹ * ((x ^ α * x ^ (-(α + 1) / 2)) * g (Real.log x)) := by
        rw [← Real.rpow_add hx0]; dsimp [u]; congr 3; ring
    _ = L⁻¹ * x ^ α * (x ^ (-(α + 1) / 2) * g (Real.log x)) := by ring

private lemma abs_double_integral_of_const_sign {α b L₀ x : ℝ} {y : ℝ → ℝ}
    (hx : x ∈ Icc 1 b)
    (hdouble : ∫ s in x..b, s ^ (α - 2) * (∫ t in (1 : ℝ)..s, y t) = L₀⁻¹ * x ^ α * y x)
    (hsign : (∀ t ∈ Icc 1 b, 0 ≤ y t) ∨ (∀ t ∈ Icc 1 b, y t ≤ 0)) :
    ∫ s in x..b, s ^ (α - 2) * (∫ t in (1 : ℝ)..s, |y t|) = L₀⁻¹ * x ^ α * |y x| := by
  rcases hsign with hnn | hnp
  · rw [abs_of_nonneg (hnn x hx), ← hdouble]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hx.2] at hs; congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (le_trans hx.1 hs.1)] at ht
    exact abs_of_nonneg (hnn t ⟨ht.1, le_trans ht.2 hs.2⟩)
  · rw [abs_of_nonpos (hnp x hx)]
    have hcongr : ∫ s in x..b, s ^ (α - 2) * (∫ t in (1 : ℝ)..s, |y t|) =
        ∫ s in x..b, -(s ^ (α - 2) * (∫ t in (1 : ℝ)..s, y t)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hx.2] at hs
      have hinner : ∫ t in (1 : ℝ)..s, |y t| = -(∫ t in (1 : ℝ)..s, y t) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (le_trans hx.1 hs.1)] at ht
        exact abs_of_nonpos (hnp t ⟨ht.1, le_trans ht.2 hs.2⟩)
      rw [hinner, mul_neg]
    rw [hcongr, intervalIntegral.integral_neg, hdouble]; ring

/-- First fundamental solution `x ^ (-(α + 1) / 2) * cos(C * log x)` of the regular
Sturm--Liouville equation `-(x ^ (2 - α) * (x ^ α * y)')' = L * y`. -/
noncomputable def sturmLiouvilleSolCos (α C x : ℝ) : ℝ :=
  x ^ (-(α + 1) / 2) * Real.cos (C * Real.log x)

/-- Definitional unfolding of `sturmLiouvilleSolCos`. -/
theorem sturmLiouvilleSolCos_def (α C x : ℝ) :
    sturmLiouvilleSolCos α C x = x ^ (-(α + 1) / 2) * Real.cos (C * Real.log x) :=
  rfl

/-- Second fundamental solution `x ^ (-(α + 1) / 2) * sin(C * log x)` of the regular
Sturm--Liouville equation `-(x ^ (2 - α) * (x ^ α * y)')' = L * y`. -/
noncomputable def sturmLiouvilleSolSin (α C x : ℝ) : ℝ :=
  x ^ (-(α + 1) / 2) * Real.sin (C * Real.log x)

/-- Definitional unfolding of `sturmLiouvilleSolSin`. -/
theorem sturmLiouvilleSolSin_def (α C x : ℝ) :
    sturmLiouvilleSolSin α C x = x ^ (-(α + 1) / 2) * Real.sin (C * Real.log x) :=
  rfl

/-- `sturmLiouvilleSolCos α C` satisfies `-(x ^ (2 - α) * (x ^ α * y)')' = L * y` on `[1, b]`
whenever `(1 - α) ^ 2 / 4 < L` and `C = sqrt(4 * L - (1 - α) ^ 2) / 2`. -/
theorem sturmLiouvilleSolCos_ode {α b L C x : ℝ} (hL : (1 - α) ^ 2 / 4 < L)
    (hC : C = Real.sqrt (4 * L - (1 - α) ^ 2) / 2) (hx : x ∈ Icc 1 b) :
    -deriv (fun t ↦ t ^ (2 - α) * deriv (fun s ↦ s ^ α * sturmLiouvilleSolCos α C s) t) x =
      L * sturmLiouvilleSolCos α C x := by
  have hCsq : C ^ 2 = L - (1 - α) ^ 2 / 4 := by
    rw [hC, div_pow, Real.sq_sqrt (by linarith)]; ring
  refine rpow_mul_comp_log_ode (lt_of_lt_of_le zero_lt_one hx.1)
    (g := fun u ↦ Real.cos (C * u))
    (g' := fun u ↦ -C * Real.sin (C * u))
    (g'' := fun u ↦ -(C ^ 2) * Real.cos (C * u))
    (hasDerivAt_cos_mul C) (fun u ↦ ?_) (by linear_combination Real.cos (C * Real.log x) * hCsq)
  have h : HasDerivAt (fun t ↦ -C * Real.sin (C * t)) (-C * (C * Real.cos (C * u))) u :=
    (hasDerivAt_sin_mul C u).const_mul (-C)
  convert h using 1; ring

/-- `sturmLiouvilleSolSin α C` satisfies `-(x ^ (2 - α) * (x ^ α * y)')' = L * y` on `[1, b]`
whenever `(1 - α) ^ 2 / 4 < L` and `C = sqrt(4 * L - (1 - α) ^ 2) / 2`. -/
theorem sturmLiouvilleSolSin_ode {α b L C x : ℝ} (hL : (1 - α) ^ 2 / 4 < L)
    (hC : C = Real.sqrt (4 * L - (1 - α) ^ 2) / 2) (hx : x ∈ Icc 1 b) :
    -deriv (fun t ↦ t ^ (2 - α) * deriv (fun s ↦ s ^ α * sturmLiouvilleSolSin α C s) t) x =
      L * sturmLiouvilleSolSin α C x := by
  have hCsq : C ^ 2 = L - (1 - α) ^ 2 / 4 := by
    rw [hC, div_pow, Real.sq_sqrt (by linarith)]; ring
  refine rpow_mul_comp_log_ode (lt_of_lt_of_le zero_lt_one hx.1)
    (g := fun u ↦ Real.sin (C * u))
    (g' := fun u ↦ C * Real.cos (C * u))
    (g'' := fun u ↦ -(C ^ 2) * Real.sin (C * u))
    (hasDerivAt_sin_mul C) (fun u ↦ ?_) (by linear_combination Real.sin (C * Real.log x) * hCsq)
  have h : HasDerivAt (fun t ↦ C * Real.cos (C * t)) (C * (-C * Real.sin (C * u))) u :=
    (hasDerivAt_cos_mul C u).const_mul C
  convert h using 1; ring

/-- The restrictions of `sturmLiouvilleSolCos α C` and `sturmLiouvilleSolSin α C` to `(1, b]` are
linearly independent over `ℝ` whenever `1 < b`, `(1 - α) ^ 2 / 4 < L`, and
`C = sqrt(4 * L - (1 - α) ^ 2) / 2`. -/
theorem linearIndependent_sturmLiouvilleSol {α b L C : ℝ} (hb : 1 < b)
    (hL : (1 - α) ^ 2 / 4 < L) (hC : C = Real.sqrt (4 * L - (1 - α) ^ 2) / 2) :
    LinearIndependent ℝ
      ![Set.domRestrict (Ioc 1 b) (sturmLiouvilleSolCos α C),
        Set.domRestrict (Ioc 1 b) (sturmLiouvilleSolSin α C)] := by
  have hCpos : 0 < C := by rw [hC]; exact div_pos (Real.sqrt_pos.mpr (by linarith)) two_pos
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let h : ℝ → ℝ := fun x ↦ c 0 * Real.cos (C * Real.log x) + c 1 * Real.sin (C * Real.log x)
  have hzero : ∀ x ∈ Ioc 1 b, h x = 0 := by
    intro x hx
    have hpt := congr_fun hc ⟨x, hx⟩
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Set.domRestrict_apply,
      sturmLiouvilleSolCos, sturmLiouvilleSolSin] at hpt
    have hpow : x ^ (-(α + 1) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (lt_trans zero_lt_one hx.1) _).ne'
    have hfac : x ^ (-(α + 1) / 2) * h x = 0 := by dsimp [h]; linarith
    exact (mul_eq_zero.mp hfac).resolve_left hpow
  let x₀ : ℝ := (1 + b) / 2
  have hx₀_mem : x₀ ∈ Ioo 1 b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  have hx₀_pos : 0 < x₀ := lt_trans zero_lt_one hx₀_mem.1
  have h0 : h x₀ = 0 := hzero x₀ ⟨hx₀_mem.1, hx₀_mem.2.le⟩
  have hev : h =ᶠ[𝓝 x₀] fun _ ↦ 0 := by
    filter_upwards [Ioo_mem_nhds hx₀_mem.1 hx₀_mem.2] with x hx
    exact hzero x ⟨hx.1, hx.2.le⟩
  have hderiv0 : deriv h x₀ = 0 := by rw [hev.deriv_eq, deriv_const]
  have hhderiv : HasDerivAt h
      ((C / x₀) * (-c 0 * Real.sin (C * Real.log x₀) + c 1 * Real.cos (C * Real.log x₀))) x₀ := by
    have hlog := Real.hasDerivAt_log hx₀_pos.ne'
    have hd : HasDerivAt h
        (c 0 * (-C * Real.sin (C * Real.log x₀) * x₀⁻¹) +
          c 1 * (C * Real.cos (C * Real.log x₀) * x₀⁻¹)) x₀ :=
      (((hasDerivAt_cos_mul C (Real.log x₀)).comp x₀ hlog).const_mul (c 0)).add
        (((hasDerivAt_sin_mul C (Real.log x₀)).comp x₀ hlog).const_mul (c 1))
    convert hd using 1; ring
  rw [hhderiv.deriv] at hderiv0
  have h1 : -c 0 * Real.sin (C * Real.log x₀) + c 1 * Real.cos (C * Real.log x₀) = 0 :=
    (mul_eq_zero.mp hderiv0).resolve_left (div_pos hCpos hx₀_pos).ne'
  have htrig := Real.cos_sq_add_sin_sq (C * Real.log x₀)
  have hc0 : c 0 = 0 := by
    have : c 0 * (Real.cos (C * Real.log x₀) ^ 2 + Real.sin (C * Real.log x₀) ^ 2) = 0 := by
      dsimp [h] at h0
      linear_combination Real.cos (C * Real.log x₀) * h0 - Real.sin (C * Real.log x₀) * h1
    rwa [htrig, mul_one] at this
  have hc1 : c 1 = 0 := by
    have : c 1 * (Real.cos (C * Real.log x₀) ^ 2 + Real.sin (C * Real.log x₀) ^ 2) = 0 := by
      dsimp [h] at h0
      linear_combination Real.sin (C * Real.log x₀) * h0 + Real.cos (C * Real.log x₀) * h1
    rwa [htrig, mul_one] at this
  intro i; fin_cases i <;> assumption

private lemma hasDerivAt_tanExtremal_inner (α C₀ u : ℝ) :
    HasDerivAt (fun t ↦ (2 / (1 - α)) * C₀ * Real.cos (C₀ * t) + Real.sin (C₀ * t))
      (-(2 / (1 - α)) * C₀ ^ 2 * Real.sin (C₀ * u) + C₀ * Real.cos (C₀ * u)) u := by
  have h : HasDerivAt (fun t ↦ (2 / (1 - α)) * C₀ * Real.cos (C₀ * t) + Real.sin (C₀ * t))
      ((2 / (1 - α)) * C₀ * (-C₀ * Real.sin (C₀ * u)) + C₀ * Real.cos (C₀ * u)) u :=
    ((hasDerivAt_cos_mul C₀ u).const_mul ((2 / (1 - α)) * C₀)).add (hasDerivAt_sin_mul C₀ u)
  convert h using 1; ring

private lemma hasDerivAt_tanExtremal_inner' (α C₀ u : ℝ) :
    HasDerivAt (fun t ↦ -(2 / (1 - α)) * C₀ ^ 2 * Real.sin (C₀ * t) + C₀ * Real.cos (C₀ * t))
      (-(C₀ ^ 2) * ((2 / (1 - α)) * C₀ * Real.cos (C₀ * u) + Real.sin (C₀ * u))) u := by
  have h : HasDerivAt
      (fun t ↦ -(2 / (1 - α)) * C₀ ^ 2 * Real.sin (C₀ * t) + C₀ * Real.cos (C₀ * t))
      (-(2 / (1 - α)) * C₀ ^ 2 * (C₀ * Real.cos (C₀ * u)) + C₀ * (-C₀ * Real.sin (C₀ * u))) u :=
    ((hasDerivAt_sin_mul C₀ u).const_mul (-(2 / (1 - α)) * C₀ ^ 2)).add
      ((hasDerivAt_cos_mul C₀ u).const_mul C₀)
  convert h using 1; ring

/-- `tanHardyExtremal α 1 C₀` satisfies the Sturm--Liouville equation
`-(x ^ (2 - α) * (x ^ α * y₀)')' = ((1 - α) ^ 2 / 4 + C₀ ^ 2) * y₀` on `[1, b]`. -/
theorem tanHardyExtremal_ode {α b C₀ x : ℝ} (hx : x ∈ Icc 1 b) :
    -deriv (fun t ↦ t ^ (2 - α) * deriv (fun s ↦ s ^ α * tanHardyExtremal α 1 C₀ s) t) x =
      ((1 - α) ^ 2 / 4 + C₀ ^ 2) * tanHardyExtremal α 1 C₀ x := by
  have hfn : ∀ s, tanHardyExtremal α 1 C₀ s =
      s ^ (-(α + 1) / 2) * ((2 / (1 - α)) * C₀ * Real.cos (C₀ * Real.log s) +
        Real.sin (C₀ * Real.log s)) := fun s ↦ by simp [tanHardyExtremal]
  simp_rw [hfn]
  exact rpow_mul_comp_log_ode (lt_of_lt_of_le zero_lt_one hx.1)
    (hasDerivAt_tanExtremal_inner α C₀) (hasDerivAt_tanExtremal_inner' α C₀) (by ring)

/-- Left Robin boundary condition `y₀'(1) + α * y₀(1) = 0` for `tanHardyExtremal α 1 C₀` when
`α ≠ 1`. -/
theorem tanHardyExtremal_bc_left {α C₀ : ℝ} (hα : α ≠ 1) :
    deriv (tanHardyExtremal α 1 C₀) 1 + α * tanHardyExtremal α 1 C₀ 1 = 0 := by
  have hd := hasDerivAt_rpow_mul_comp_log (r := -(α + 1) / 2) zero_lt_one
    (hasDerivAt_tanExtremal_inner α C₀ (Real.log 1))
  have hfn : (fun s ↦ s ^ (-(α + 1) / 2) * ((2 / (1 - α)) * C₀ * Real.cos (C₀ * Real.log s) +
      Real.sin (C₀ * Real.log s))) = tanHardyExtremal α 1 C₀ :=
    funext fun s ↦ by simp [tanHardyExtremal]
  rw [hfn] at hd
  rw [hd.deriv]
  simp only [tanHardyExtremal, div_one, Real.log_one, mul_zero, Real.cos_zero, Real.sin_zero,
    Real.one_rpow, one_mul, mul_one, add_zero, zero_add]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  field_simp [h1α]; ring

/-- Right Dirichlet boundary condition `y₀(b) = 0` for `tanHardyExtremal α 1 C₀` when `1 < b` and
`IsTanHardyRoot α 1 b C₀`. -/
theorem tanHardyExtremal_bc_right {α b C₀ : ℝ} (hb : 1 < b) (hC₀ : IsTanHardyRoot α 1 b C₀) :
    tanHardyExtremal α 1 C₀ b = 0 := by
  have hL : 0 < Real.log b := Real.log_pos hb
  have hroot := hC₀
  simp only [isTanHardyRoot_iff, div_one] at hroot
  have hthalf : C₀ * Real.log b ≠ Real.pi / 2 := fun h ↦ hroot.2.1 <| by
    rw [eq_div_iff (by positivity : 2 * Real.log b ≠ 0)]; linarith
  have hcos : Real.cos (C₀ * Real.log b) ≠ 0 :=
    cos_ne_zero_of_mem_Ioo_pi ⟨mul_pos hroot.1.1 hL, (lt_div_iff₀ hL).mp hroot.1.2⟩ hthalf
  simp only [tanHardyExtremal, div_one]
  have hcomb : (2 / (1 - α)) * C₀ * Real.cos (C₀ * Real.log b) +
      Real.sin (C₀ * Real.log b) = 0 := by
    have htan := hroot.2.2
    rw [Real.tan_eq_sin_div_cos] at htan
    have := congr_arg (· * Real.cos (C₀ * Real.log b)) htan
    simp only [zero_mul] at this
    rwa [add_mul, div_mul_cancel₀ _ hcos] at this
  rw [hcomb, mul_zero]

private lemma tan_combo_eq_cos_mul {c θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    c * Real.cos θ + Real.sin θ = Real.cos θ * (c + Real.tan θ) := by
  rw [Real.tan_eq_sin_div_cos, mul_add, mul_div_cancel₀ _ hcos]; ring

/-- Strict positivity of `tanHardyExtremal α 1 C₀` on `[1, b)` when `α < 1` and
`IsTanHardyRoot α 1 b C₀`. -/
theorem tanHardyExtremal_pos {α b C₀ x : ℝ} (hb : 1 < b) (hα : α < 1)
    (hC₀ : IsTanHardyRoot α 1 b C₀) (hx : x ∈ Ico 1 b) :
    0 < tanHardyExtremal α 1 C₀ x := by
  have hL : 0 < Real.log b := Real.log_pos hb
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
  have hroot := hC₀
  simp only [isTanHardyRoot_iff, div_one] at hroot
  have hC0 : 0 < C₀ := hroot.1.1
  have htb_gt : Real.pi / 2 < C₀ * Real.log b := by
    have h := isTanHardyRoot_gt_half zero_lt_one hb hα hC₀; rw [div_one] at h
    linarith [(div_lt_iff₀ (by positivity : 0 < 2 * Real.log b)).mp h]
  have htb_lt : C₀ * Real.log b < Real.pi := (lt_div_iff₀ hL).mp hroot.1.2
  have htx_nn : 0 ≤ C₀ * Real.log x := mul_nonneg hC0.le (Real.log_nonneg hx.1)
  have htx_lt : C₀ * Real.log x < C₀ * Real.log b :=
    mul_lt_mul_of_pos_left (Real.log_lt_log hxpos hx.2) hC0
  simp only [tanHardyExtremal, div_one]
  refine mul_pos (Real.rpow_pos_of_pos hxpos _) ?_
  have hcoeff : 0 < (2 / (1 - α)) * C₀ := mul_pos (div_pos two_pos (sub_pos.mpr hα)) hC0
  rcases lt_trichotomy (C₀ * Real.log x) (Real.pi / 2) with hlt | heq | hgt
  · have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi htx_nn (by linarith [Real.pi_pos])
    nlinarith
  · rw [heq, Real.cos_pi_div_two, mul_zero, zero_add, Real.sin_pi_div_two]; exact zero_lt_one
  · have hcos : Real.cos (C₀ * Real.log x) < 0 := by
      rw [← neg_pos, ← Real.cos_sub_pi]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have htan_lt : Real.tan (C₀ * Real.log x) < Real.tan (C₀ * Real.log b) := by
      simpa only [Real.tan_sub_pi] using Real.strictMonoOn_tan
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (show C₀ * Real.log x - Real.pi <
          C₀ * Real.log b - Real.pi by linarith)
    rw [tan_combo_eq_cos_mul hcos.ne]
    exact mul_pos_of_neg_of_neg hcos (by linarith [hroot.2.2])

/-- Strict negativity of `tanHardyExtremal α 1 C₀` on `[1, b)` when `1 < α` and
`IsTanHardyRoot α 1 b C₀`. -/
theorem tanHardyExtremal_neg {α b C₀ x : ℝ} (hb : 1 < b) (hα : 1 < α)
    (hC₀ : IsTanHardyRoot α 1 b C₀) (hx : x ∈ Ico 1 b) :
    tanHardyExtremal α 1 C₀ x < 0 := by
  have hL : 0 < Real.log b := Real.log_pos hb
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
  have hroot := hC₀
  simp only [isTanHardyRoot_iff, div_one] at hroot
  have hC0 : 0 < C₀ := hroot.1.1
  have htb_lt : C₀ * Real.log b < Real.pi / 2 := by
    have h := isTanHardyRoot_lt_half zero_lt_one hb hα hC₀; rw [div_one] at h
    linarith [(lt_div_iff₀ (by positivity : 0 < 2 * Real.log b)).mp h]
  have htx_nn : 0 ≤ C₀ * Real.log x := mul_nonneg hC0.le (Real.log_nonneg hx.1)
  have htx_lt : C₀ * Real.log x < C₀ * Real.log b :=
    mul_lt_mul_of_pos_left (Real.log_lt_log hxpos hx.2) hC0
  simp only [tanHardyExtremal, div_one]
  refine mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hxpos _) ?_
  have hcos : 0 < Real.cos (C₀ * Real.log x) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], lt_trans htx_lt htb_lt⟩
  have htan_lt : Real.tan (C₀ * Real.log x) < Real.tan (C₀ * Real.log b) :=
    Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], lt_trans htx_lt htb_lt⟩
      ⟨by linarith [Real.pi_pos], htb_lt⟩ htx_lt
  rw [tan_combo_eq_cos_mul hcos.ne']
  exact mul_neg_of_pos_of_neg hcos (by linarith [hroot.2.2])

/-- Non-vanishing of `tanHardyExtremal α 1 C₀` on `[1, b)` whenever `1 < b`, `α ≠ 1`, and
`IsTanHardyRoot α 1 b C₀`. -/
theorem tanHardyExtremal_ne_zero {α b C₀ x : ℝ} (hb : 1 < b) (hα : α ≠ 1)
    (hC₀ : IsTanHardyRoot α 1 b C₀) (hx : x ∈ Ico 1 b) :
    tanHardyExtremal α 1 C₀ x ≠ 0 := by
  rcases lt_or_gt_of_ne hα with hlt | hgt
  · exact (tanHardyExtremal_pos hb hlt hC₀ hx).ne'
  · exact (tanHardyExtremal_neg hb hgt hC₀ hx).ne

/-- Continuity of `tanHardyExtremal α 1 C₀` on `[1, b]`. -/
theorem continuousOn_tanHardyExtremal (α C₀ b : ℝ) :
    ContinuousOn (tanHardyExtremal α 1 C₀) (Icc 1 b) := by
  have hfn : tanHardyExtremal α 1 C₀ = fun x ↦
      x ^ (-(α + 1) / 2) * ((2 / (1 - α)) * C₀ * Real.cos (C₀ * Real.log x) +
        Real.sin (C₀ * Real.log x)) := funext fun x ↦ by simp [tanHardyExtremal]
  rw [hfn]
  exact continuousOn_rpow_mul_comp_log (g := fun u ↦ (2 / (1 - α)) * C₀ * Real.cos (C₀ * u) +
    Real.sin (C₀ * u)) zero_lt_one (by fun_prop)

/-- Double-integral eigenfunction identity for `tanHardyExtremal α 1 C₀` on `[1, b]`:
`∫ s in x..b, s ^ (α - 2) * (∫ t in 1..s, y₀ t) = ((1 - α) ^ 2 / 4 + C₀ ^ 2)⁻¹ * x ^ α * y₀ x`. -/
theorem tanHardyExtremal_double_integral {α b C₀ x : ℝ} (hb : 1 < b) (hα : α ≠ 1)
    (hC₀ : IsTanHardyRoot α 1 b C₀) (hx : x ∈ Icc 1 b) :
    ∫ s in x..b, s ^ (α - 2) * (∫ t in (1 : ℝ)..s, tanHardyExtremal α 1 C₀ t) =
      ((1 - α) ^ 2 / 4 + C₀ ^ 2)⁻¹ * x ^ α * tanHardyExtremal α 1 C₀ x := by
  have hfn : ∀ s, tanHardyExtremal α 1 C₀ s =
      s ^ (-(α + 1) / 2) * ((2 / (1 - α)) * C₀ * Real.cos (C₀ * Real.log s) +
        Real.sin (C₀ * Real.log s)) := fun s ↦ by simp [tanHardyExtremal]
  simp_rw [hfn]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hL0 : (1 - α) ^ 2 / 4 + C₀ ^ 2 ≠ 0 := by positivity
  have hbc_b : (2 / (1 - α)) * C₀ * Real.cos (C₀ * Real.log b) +
      Real.sin (C₀ * Real.log b) = 0 := by
    have hr := tanHardyExtremal_bc_right hb hC₀
    simp only [tanHardyExtremal, div_one] at hr
    exact (mul_eq_zero.mp hr).resolve_left
      (Real.rpow_pos_of_pos (lt_trans zero_lt_one hb) _).ne'
  refine rpow_mul_comp_log_double_integral hL0 hx
    (hasDerivAt_tanExtremal_inner α C₀) (hasDerivAt_tanExtremal_inner' α C₀)
    (by fun_prop) (by fun_prop) (fun _ ↦ by ring) ?_ hbc_b
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero, zero_add]
  field_simp [h1α]; ring

/-- Absolute-value double-integral eigenfunction identity for `tanHardyExtremal α 1 C₀` on `[1, b]`.
-/
theorem tanHardyExtremal_abs_double_integral {α b C₀ x : ℝ} (hb : 1 < b) (hα : α ≠ 1)
    (hC₀ : IsTanHardyRoot α 1 b C₀) (hx : x ∈ Icc 1 b) :
    ∫ s in x..b, s ^ (α - 2) * (∫ t in (1 : ℝ)..s, |tanHardyExtremal α 1 C₀ t|) =
      ((1 - α) ^ 2 / 4 + C₀ ^ 2)⁻¹ * x ^ α * |tanHardyExtremal α 1 C₀ x| := by
  refine abs_double_integral_of_const_sign hx (tanHardyExtremal_double_integral hb hα hC₀ hx) ?_
  rcases lt_or_gt_of_ne hα with hlt | hgt
  · refine Or.inl fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.2 with rfl | htb
    · rw [tanHardyExtremal_bc_right hb hC₀]
    · exact (tanHardyExtremal_pos hb hlt hC₀ ⟨ht.1, htb⟩).le
  · refine Or.inr fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.2 with rfl | htb
    · rw [tanHardyExtremal_bc_right hb hC₀]
    · exact (tanHardyExtremal_neg hb hgt hC₀ ⟨ht.1, htb⟩).le

/-- Continuity of `optimalIntegralHardyExtremal α 1 b` on `[1, b]` for all `α : ℝ`. -/
theorem continuousOn_optimalIntegralHardyExtremal (α b : ℝ) :
    ContinuousOn (optimalIntegralHardyExtremal α 1 b) (Icc 1 b) := by
  by_cases hα : α = 1
  · subst hα
    rw [show optimalIntegralHardyExtremal 1 1 b = fun x ↦
        x ^ (-1 : ℝ) * Real.cos (Real.pi * Real.log x / (2 * Real.log b)) from
      funext fun x ↦ by simp [optimalIntegralHardyExtremal]]
    exact continuousOn_rpow_mul_comp_log
      (g := fun u ↦ Real.cos (Real.pi * u / (2 * Real.log b))) zero_lt_one (by fun_prop)
  · by_cases hlt : (α - 1) * Real.log b < 2
    · rw [show optimalIntegralHardyExtremal α 1 b = tanHardyExtremal α 1 (tanHardyRoot α 1 b) from
        funext fun x ↦ by simp [optimalIntegralHardyExtremal, hα, hlt]]
      exact continuousOn_tanHardyExtremal α (tanHardyRoot α 1 b) b
    · by_cases heq : (α - 1) * Real.log b = 2
      · rw [show optimalIntegralHardyExtremal α 1 b = fun x ↦
            x ^ (-(α + 1) / 2) * (1 - Real.log x / Real.log b) from
          funext fun x ↦ by simp [optimalIntegralHardyExtremal, hα, heq]]
        exact continuousOn_rpow_mul_comp_log
          (g := fun u ↦ 1 - u / Real.log b) zero_lt_one (by fun_prop)
      · rw [show optimalIntegralHardyExtremal α 1 b = fun x ↦
            x ^ (-(α + 1) / 2) * ((2 / (α - 1)) * tanhHardyRoot α 1 b *
              Real.cosh (tanhHardyRoot α 1 b * Real.log x) -
              Real.sinh (tanhHardyRoot α 1 b * Real.log x)) from
          funext fun x ↦ by simp [optimalIntegralHardyExtremal, hα, hlt, heq]]
        exact continuousOn_rpow_mul_comp_log
          (g := fun u ↦ (2 / (α - 1)) * tanhHardyRoot α 1 b *
            Real.cosh (tanhHardyRoot α 1 b * u) - Real.sinh (tanhHardyRoot α 1 b * u))
          zero_lt_one (by fun_prop)

private lemma tanh_combo_eq_cosh_mul (c θ : ℝ) :
    c * Real.cosh θ - Real.sinh θ = Real.cosh θ * (c - Real.tanh θ) := by
  rw [Real.tanh_eq_sinh_div_cosh, mul_sub, mul_div_cancel₀ _ (Real.cosh_pos θ).ne']; ring

/-- Non-vanishing of `optimalIntegralHardyExtremal α 1 b` on `[1, b)` for all `α : ℝ` and `1 < b`.
-/
theorem optimalIntegralHardyExtremal_ne_zero {α b x : ℝ} (hb : 1 < b) (hx : x ∈ Ico 1 b) :
    optimalIntegralHardyExtremal α 1 b x ≠ 0 := by
  have hL : 0 < Real.log b := Real.log_pos hb
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
  by_cases hα : α = 1
  · subst hα
    simp only [optimalIntegralHardyExtremal, ↓reduceIte, div_one]
    refine (mul_pos (Real.rpow_pos_of_pos hxpos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)).ne'
    · have : 0 ≤ Real.pi * Real.log x / (2 * Real.log b) :=
        div_nonneg (mul_nonneg Real.pi_pos.le (Real.log_nonneg hx.1)) (by positivity)
      linarith [Real.pi_pos]
    · rw [div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith [Real.pi_pos, Real.log_lt_log hxpos hx.2]
  · rcases lt_trichotomy ((α - 1) * Real.log b) 2 with hlt | heq | hgt
    · have hcond : (α - 1) * Real.log (b / 1) < 2 := by simpa using hlt
      simp only [optimalIntegralHardyExtremal, hα, ↓reduceIte, div_one, hlt]
      exact tanHardyExtremal_ne_zero hb hα (tanHardyRoot_spec zero_lt_one hb hα hcond) hx
    · simp only [optimalIntegralHardyExtremal, hα, ↓reduceIte, div_one, heq, lt_irrefl]
      refine (mul_pos (Real.rpow_pos_of_pos hxpos _) ?_).ne'
      rw [sub_pos, div_lt_one hL]
      exact Real.log_lt_log hxpos hx.2
    · have hlt' : ¬ (α - 1) * Real.log b < 2 := not_lt.mpr hgt.le
      have hne' : (α - 1) * Real.log b ≠ 2 := ne_of_gt hgt
      simp only [optimalIntegralHardyExtremal, hα, ↓reduceIte, div_one, hlt', hne']
      have hcond : 2 < (α - 1) * Real.log (b / 1) := by simpa using hgt
      have hγ := tanhHardyRoot_spec zero_lt_one hb hcond
      set γ := tanhHardyRoot α 1 b
      rw [tanh_combo_eq_cosh_mul]
      have htanh_lt : Real.tanh (γ * Real.log x) < Real.tanh (γ * Real.log b) :=
        strictMono_tanh (mul_lt_mul_of_pos_left (Real.log_lt_log hxpos hx.2) hγ.1)
      have heqγ := hγ.2.2; rw [div_one] at heqγ
      exact (mul_pos (Real.rpow_pos_of_pos hxpos _)
        (mul_pos (Real.cosh_pos _) (by linarith))).ne'

/-- Unified absolute-value double-integral eigenfunction identity on `[1, b]` valid for every
real exponent `α : ℝ` and `1 < b`. -/
theorem optimalIntegralHardyExtremal_abs_double_integral {α b x : ℝ} (hb : 1 < b)
    (hx : x ∈ Icc 1 b) :
    ∫ s in x..b, s ^ (α - 2) * (∫ t in (1 : ℝ)..s, |optimalIntegralHardyExtremal α 1 b t|) =
      (optimalIntegralHardyConst α 1 b)⁻¹ * x ^ α * |optimalIntegralHardyExtremal α 1 b x| := by
  have hL : 0 < Real.log b := Real.log_pos hb
  by_cases hα : α = 1
  · subst hα
    rw [optimalIntegralHardyConst_eq_one, div_one]
    set C : ℝ := Real.pi / (2 * Real.log b)
    have hfn : ∀ t, optimalIntegralHardyExtremal 1 1 b t =
        t ^ (-(1 + 1 : ℝ) / 2) * Real.cos (C * Real.log t) := fun t ↦ by
      simp only [optimalIntegralHardyExtremal, ↓reduceIte, div_one, C]
      congr 1; · norm_num
      · ring_nf
    simp_rw [hfn]
    have harg : C * Real.log b = Real.pi / 2 := by dsimp [C]; field_simp [hL.ne']
    have hdouble : ∫ s in x..b, s ^ ((1 : ℝ) - 2) *
        (∫ t in (1 : ℝ)..s, t ^ (-(1 + 1 : ℝ) / 2) * Real.cos (C * Real.log t)) =
        (C ^ 2)⁻¹ * x ^ (1 : ℝ) * (x ^ (-(1 + 1 : ℝ) / 2) * Real.cos (C * Real.log x)) := by
      refine rpow_mul_comp_log_double_integral (α := 1) (by positivity) hx
        (g := fun u ↦ Real.cos (C * u))
        (g' := fun u ↦ -C * Real.sin (C * u))
        (g'' := fun u ↦ -(C ^ 2) * Real.cos (C * u))
        (hasDerivAt_cos_mul C) (fun u ↦ ?_) (by fun_prop) (by fun_prop) (fun _ ↦ by ring)
        (by simp) (by rw [harg, Real.cos_pi_div_two])
      have h : HasDerivAt (fun t ↦ -C * Real.sin (C * t)) (-C * (C * Real.cos (C * u))) u :=
        (hasDerivAt_sin_mul C u).const_mul (-C)
      convert h using 1; ring
    refine abs_double_integral_of_const_sign hx hdouble (Or.inl fun t ht ↦ ?_)
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    refine mul_nonneg (Real.rpow_nonneg htpos.le _) (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
    · linarith [Real.pi_pos, mul_nonneg (show 0 ≤ C by positivity) (Real.log_nonneg ht.1)]
    · linarith [mul_le_mul_of_nonneg_left (Real.log_le_log htpos ht.2) (show 0 ≤ C by positivity)]
  · rcases lt_trichotomy ((α - 1) * Real.log b) 2 with hlt | heq | hgt
    · have hcond : (α - 1) * Real.log (b / 1) < 2 := by simpa using hlt
      rw [optimalIntegralHardyConst_eq_tan hα hcond]
      simp_rw [show ∀ t, optimalIntegralHardyExtremal α 1 b t =
          tanHardyExtremal α 1 (tanHardyRoot α 1 b) t from fun t ↦ by
        simp [optimalIntegralHardyExtremal, hα, hlt]]
      exact tanHardyExtremal_abs_double_integral hb hα
        (tanHardyRoot_spec zero_lt_one hb hα hcond) hx
    · have hcond : (α - 1) * Real.log (b / 1) = 2 := by simpa using heq
      rw [optimalIntegralHardyConst_eq_crit hcond]
      simp_rw [show ∀ t, optimalIntegralHardyExtremal α 1 b t =
          t ^ (-(α + 1) / 2) * (1 - Real.log t / Real.log b) from fun t ↦ by
        simp [optimalIntegralHardyExtremal, hα, heq]]
      have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
      have hdouble : ∫ s in x..b, s ^ (α - 2) *
          (∫ t in (1 : ℝ)..s, t ^ (-(α + 1) / 2) * (1 - Real.log t / Real.log b)) =
          ((1 - α) ^ 2 / 4)⁻¹ * x ^ α *
            (x ^ (-(α + 1) / 2) * (1 - Real.log x / Real.log b)) := by
        refine rpow_mul_comp_log_double_integral (by positivity) hx
          (g := fun u ↦ 1 - u / Real.log b) (g' := fun _ ↦ -(1 / Real.log b)) (g'' := fun _ ↦ 0)
          (fun u ↦ ?_) (fun _ ↦ hasDerivAt_const _ _) (by fun_prop) continuous_const
          (fun _ ↦ by ring) ?_ (by simp [div_self hL.ne'])
        · have h : HasDerivAt (fun w ↦ 1 - w / Real.log b) (0 - 1 / Real.log b) u :=
            (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).div_const (Real.log b))
          convert h using 1; ring
        · simp only [zero_div, sub_zero, mul_one]; field_simp [hL.ne']; linarith
      refine abs_double_integral_of_const_sign hx hdouble (Or.inl fun t ht ↦ ?_)
      refine mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one ht.1).le _) ?_
      rw [sub_nonneg, div_le_one hL]
      exact Real.log_le_log (lt_of_lt_of_le zero_lt_one ht.1) ht.2
    · have hcond : 2 < (α - 1) * Real.log (b / 1) := by simpa using hgt
      rw [optimalIntegralHardyConst_eq_tanh hcond]
      have hlt' : ¬ (α - 1) * Real.log b < 2 := not_lt.mpr hgt.le
      have hne' : (α - 1) * Real.log b ≠ 2 := ne_of_gt hgt
      set γ := tanhHardyRoot α 1 b
      have hγ := tanhHardyRoot_spec zero_lt_one hb hcond
      simp_rw [show ∀ t, optimalIntegralHardyExtremal α 1 b t =
          t ^ (-(α + 1) / 2) *
            ((2 / (α - 1)) * γ * Real.cosh (γ * Real.log t) - Real.sinh (γ * Real.log t)) from
        fun t ↦ by simp [optimalIntegralHardyExtremal, hα, hlt', hne', γ]]
      have hα1 : 0 < α - 1 := by linarith [hγ.1, hγ.2.1]
      have hL0 : (1 - α) ^ 2 / 4 - γ ^ 2 ≠ 0 := by
        have : γ ^ 2 < ((α - 1) / 2) ^ 2 := by nlinarith [hγ.1, hγ.2.1]
        linarith [show ((α - 1) / 2) ^ 2 = (1 - α) ^ 2 / 4 by ring]
      have heqγ := hγ.2.2; rw [div_one] at heqγ
      have hbc_b : (2 / (α - 1)) * γ * Real.cosh (γ * Real.log b) -
          Real.sinh (γ * Real.log b) = 0 := by
        rw [tanh_combo_eq_cosh_mul, heqγ, mul_zero]
      have hdouble : ∫ s in x..b, s ^ (α - 2) *
          (∫ t in (1 : ℝ)..s, t ^ (-(α + 1) / 2) *
            ((2 / (α - 1)) * γ * Real.cosh (γ * Real.log t) - Real.sinh (γ * Real.log t))) =
          ((1 - α) ^ 2 / 4 - γ ^ 2)⁻¹ * x ^ α *
            (x ^ (-(α + 1) / 2) *
              ((2 / (α - 1)) * γ * Real.cosh (γ * Real.log x) - Real.sinh (γ * Real.log x))) := by
        refine rpow_mul_comp_log_double_integral hL0 hx
          (g := fun u ↦ (2 / (α - 1)) * γ * Real.cosh (γ * u) - Real.sinh (γ * u))
          (g' := fun u ↦ (2 / (α - 1)) * γ ^ 2 * Real.sinh (γ * u) - γ * Real.cosh (γ * u))
          (g'' := fun u ↦ γ ^ 2 * ((2 / (α - 1)) * γ * Real.cosh (γ * u) - Real.sinh (γ * u)))
          (fun u ↦ ?_) (fun u ↦ ?_) (by fun_prop) (by fun_prop) (fun _ ↦ by ring) ?_ hbc_b
        · have h : HasDerivAt
              (fun t ↦ (2 / (α - 1)) * γ * Real.cosh (γ * t) - Real.sinh (γ * t))
              ((2 / (α - 1)) * γ * (γ * Real.sinh (γ * u)) - γ * Real.cosh (γ * u)) u :=
            ((hasDerivAt_cosh_mul γ u).const_mul ((2 / (α - 1)) * γ)).sub (hasDerivAt_sinh_mul γ u)
          convert h using 1; ring
        · have h : HasDerivAt
              (fun t ↦ (2 / (α - 1)) * γ ^ 2 * Real.sinh (γ * t) - γ * Real.cosh (γ * t))
              ((2 / (α - 1)) * γ ^ 2 * (γ * Real.cosh (γ * u)) - γ * (γ * Real.sinh (γ * u))) u :=
            ((hasDerivAt_sinh_mul γ u).const_mul ((2 / (α - 1)) * γ ^ 2)).sub
              ((hasDerivAt_cosh_mul γ u).const_mul γ)
          convert h using 1; ring
        · simp only [mul_zero, Real.cosh_zero, Real.sinh_zero, mul_one, sub_zero, zero_sub]
          field_simp [hα1.ne']; ring
      refine abs_double_integral_of_const_sign hx hdouble (Or.inl fun t ht ↦ ?_)
      have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      rw [tanh_combo_eq_cosh_mul]
      have htanh_le : Real.tanh (γ * Real.log t) ≤ Real.tanh (γ * Real.log b) :=
        strictMono_tanh.monotone (mul_le_mul_of_nonneg_left (Real.log_le_log htpos ht.2) hγ.1.le)
      exact mul_nonneg (Real.rpow_nonneg htpos.le _)
        (mul_nonneg (Real.cosh_pos _).le (by linarith))


end Papers.arxiv_2408_01884
