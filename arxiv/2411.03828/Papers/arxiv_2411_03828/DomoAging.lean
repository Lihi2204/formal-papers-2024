module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idir Arab, Milto Hadjikyriakou, Paulo
   Eduardo Oliveira, "Stochastic orders and shape properties for a new distorted proportional
   odds model", arXiv:2411.03828, https://arxiv.org/abs/2411.03828. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03828.DomoModel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Aging-Class Preservation for the d-oMO Model

Formalization of Section 4.1 (*Preservation of monotonicity properties*) of *Stochastic orders
and shape properties for a new distorted proportional odds model* (`arXiv:2411.03828`,
`ModPropOddsREV1_v5.tex`, lines 493–546) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_03828.dOmoT_monotoneOn_of_dOmoD_nonpos`,
  `Papers.arxiv_2411_03828.dOmoT_antitoneOn_of_dOmoD_nonneg`,
  `Papers.arxiv_2411_03828.dOmoD_neg_on_Ici`,
  `Papers.arxiv_2411_03828.dOmoD_pos_on_Ici`: sign propagation of $D_{\alpha,\beta,\theta}$
  and monotonicity of the hazard-ratio multiplier $T_{\alpha,\beta,\theta}$.
- `Papers.arxiv_2411_03828.isIFR_dOmoMeasure_of_dOmoD_neg`,
  `Papers.arxiv_2411_03828.isDFR_dOmoMeasure_of_dOmoD_pos`,
  `Papers.arxiv_2411_03828.isIFR_dOmoMeasure_of_one_or_one`,
  `Papers.arxiv_2411_03828.isDFR_dOmoMeasure_of_one_or_one`: preservation of increasing and
  decreasing failure rates under the d-oMO transformation.
- `Papers.arxiv_2411_03828.isIOR_dOmoMeasure`,
  `Papers.arxiv_2411_03828.isDOR_dOmoMeasure`: preservation of increasing and decreasing odds
  rates under the d-oMO transformation.
- `Papers.arxiv_2411_03828.dOmoAging_nonvacuous_witnesses`: intended-domain non-vacuity
  witnesses for the strict-sign IFR and DFR preservation regimes.

## Source correspondence

Formalizes Section 4.1 (`ModPropOddsREV1_v5.tex`, lines 493–546) of `arXiv:2411.03828`:
- `thm:GLL-IHR`: `isIFR_dOmoMeasure_of_dOmoD_neg`, `isDFR_dOmoMeasure_of_dOmoD_pos`,
  `isIFR_dOmoMeasure_of_one_or_one`, `isDFR_dOmoMeasure_of_one_or_one`.
- `thm:GLL-IOR`: `isIOR_dOmoMeasure`, `isDOR_dOmoMeasure`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2411_03828

/-! ### Monotonicity of `dOmoT` and cumulative-hazard composition `dOmoPsi` -/

section MonotoneFailureRatePreservation

private noncomputable def dOmoU (α β θ x : ℝ) : ℝ :=
  (1 + β * ((α + x) ^ θ - α ^ θ)) / ((α + x) ^ (θ - 1) * (x + 1))

private lemma dOmoU_pos {α β θ x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hx : 0 ≤ x) :
    0 < dOmoU α β θ x := by
  have h1 := Real.rpow_le_rpow hα.le (by linarith : α ≤ α + x) hθ.le
  have hnum : 0 < 1 + β * ((α + x) ^ θ - α ^ θ) := by
    linarith [mul_nonneg hβ.le (sub_nonneg.mpr h1)]
  exact div_pos hnum (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith))

private lemma continuousOn_dOmoU {α β θ : ℝ} (hα : 0 < α) :
    ContinuousOn (dOmoU α β θ) (Set.Ici 0) := fun x (hx : 0 ≤ x) ↦ by
  have hax : 0 < α + x := by linarith
  have h1 : ContinuousAt (fun t : ℝ ↦ 1 + β * ((α + t) ^ θ - α ^ θ)) x :=
    continuousAt_const.add (continuousAt_const.mul
      (((continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl hax.ne')).sub continuousAt_const))
  have h2 : ContinuousAt (fun t : ℝ ↦ (α + t) ^ (θ - 1) * (t + 1)) x :=
    ((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl hax.ne')).mul (continuousAt_id.add continuousAt_const)
  exact (h1.div h2 (mul_pos (Real.rpow_pos_of_pos hax _) (by linarith)).ne').continuousWithinAt

private lemma hasDerivAt_dOmoU {α β θ x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    HasDerivAt (dOmoU α β θ) (dOmoD α β θ x / ((x + 1) ^ 2 * (α + x) ^ θ)) x := by
  have hax : 0 < α + x := by linarith
  have hlin : HasDerivAt (fun t : ℝ ↦ α + t) 1 x := by simpa using (hasDerivAt_id x).const_add α
  have hN : HasDerivAt (fun t : ℝ ↦ 1 + β * ((α + t) ^ θ - α ^ θ))
      (β * θ * (α + x) ^ (θ - 1)) x :=
    ((((hlin.rpow_const (p := θ) (Or.inl hax.ne')).sub_const (α ^ θ)).const_mul β).const_add
      1).congr_deriv (by ring)
  have hM : HasDerivAt (fun t : ℝ ↦ (α + t) ^ (θ - 1) * (t + 1))
      ((α + x) ^ (θ - 2) * (θ * x + α + θ - 1)) x := by
    have hpow_eq : (α + x) ^ (θ - 1) = (α + x) ^ (θ - 2) * (α + x) := by
      conv_lhs => rw [show θ - 1 = (θ - 2) + 1 by ring]
      rw [Real.rpow_add hax, Real.rpow_one]
    have h1 : HasDerivAt (fun t : ℝ ↦ (α + t) ^ (θ - 1))
        ((θ - 1) * (α + x) ^ (θ - 2)) x := by
      refine (hlin.rpow_const (p := θ - 1) (Or.inl hax.ne')).congr_deriv ?_
      have he : θ - 1 - 1 = θ - 2 := by ring
      rw [he]; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x := (hasDerivAt_id x).add_const 1
    refine (h1.mul h2).congr_deriv ?_
    rw [hpow_eq]; ring
  refine (hN.div hM (mul_pos (Real.rpow_pos_of_pos hax _) (by linarith)).ne').congr_deriv ?_
  have hpow1 : (α + x) ^ (θ - 1) * (α + x) ^ (θ - 1) = (α + x) ^ (θ - 2) * (α + x) ^ θ := by
    rw [← Real.rpow_add hax, ← Real.rpow_add hax]; congr 1; ring
  have hpow2 : ((α + x) ^ (θ - 1) * (x + 1)) ^ 2 =
      (α + x) ^ (θ - 2) * ((x + 1) ^ 2 * (α + x) ^ θ) := by
    calc _ = ((α + x) ^ (θ - 1) * (α + x) ^ (θ - 1)) * (x + 1) ^ 2 := by ring
      _ = (α + x) ^ (θ - 2) * ((x + 1) ^ 2 * (α + x) ^ θ) := by rw [hpow1]; ring
  have hnum_eq : (β * θ * (α + x) ^ (θ - 1)) * ((α + x) ^ (θ - 1) * (x + 1)) -
      (1 + β * ((α + x) ^ θ - α ^ θ)) * ((α + x) ^ (θ - 2) * (θ * x + α + θ - 1)) =
      (α + x) ^ (θ - 2) * dOmoD α β θ x := by
    calc _ = β * θ * ((α + x) ^ (θ - 1) * (α + x) ^ (θ - 1)) * (x + 1) -
          (1 + β * ((α + x) ^ θ - α ^ θ)) * ((α + x) ^ (θ - 2) * (θ * x + α + θ - 1)) := by ring
      _ = (α + x) ^ (θ - 2) * dOmoD α β θ x := by rw [hpow1]; simp only [dOmoD_apply]; ring
  rw [hnum_eq, hpow2, mul_div_mul_left _ _ (Real.rpow_pos_of_pos hax _).ne']

/-- If `dOmoD α β θ x ≤ 0` for all `x ≥ 0` (with `α, β, θ > 0`), then `dOmoT α β θ` is monotone
nondecreasing on `[0, ∞)`. -/
theorem dOmoT_monotoneOn_of_dOmoD_nonpos {α β θ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hD : ∀ x ≥ 0, dOmoD α β θ x ≤ 0) :
    MonotoneOn (dOmoT α β θ) (Set.Ici 0) := by
  have hU_anti : AntitoneOn (dOmoU α β θ) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (continuousOn_dOmoU hα)
      (fun x hx ↦ (hasDerivAt_dOmoU hα (by rw [interior_Ici] at hx; exact hx)).differentiableAt
        |>.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hx
    rw [(hasDerivAt_dOmoU hα hx0).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (hD x hx0.le)
      (mul_pos (sq_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos (by linarith) θ)).le
  intro x hx y hy hxy
  simp only [show ∀ t, dOmoT α β θ t = (dOmoU α β θ t)⁻¹ from fun t ↦ by simp [dOmoT_apply, dOmoU]]
  exact inv_anti₀ (dOmoU_pos hα hβ hθ hy) (hU_anti hx hy hxy)

/-- If `0 ≤ dOmoD α β θ x` for all `x ≥ 0` (with `α, β, θ > 0`), then `dOmoT α β θ` is antitone
on `[0, ∞)`. -/
theorem dOmoT_antitoneOn_of_dOmoD_nonneg {α β θ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hD : ∀ x ≥ 0, 0 ≤ dOmoD α β θ x) :
    AntitoneOn (dOmoT α β θ) (Set.Ici 0) := by
  have hU_mono : MonotoneOn (dOmoU α β θ) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuousOn_dOmoU hα)
      (fun x hx ↦ (hasDerivAt_dOmoU hα (by rw [interior_Ici] at hx; exact hx)).differentiableAt
        |>.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hx
    rw [(hasDerivAt_dOmoU hα hx0).deriv]
    exact div_nonneg (hD x hx0.le)
      (mul_pos (sq_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos (by linarith) θ)).le
  intro x hx y hy hxy
  simp only [show ∀ t, dOmoT α β θ t = (dOmoU α β θ t)⁻¹ from fun t ↦ by simp [dOmoT_apply, dOmoU]]
  exact inv_anti₀ (dOmoU_pos hα hβ hθ hx) (hU_mono hx hy hxy)

private lemma continuousOn_dOmoD {α β θ : ℝ} (hα : 0 < α) :
    ContinuousOn (dOmoD α β θ) (Set.Ici 0) := by
  intro t (ht : 0 ≤ t)
  have h1 : ContinuousAt (fun x : ℝ ↦ β * (1 - α) * (α + x) ^ θ) t :=
    continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (by linarith : 0 < α + t).ne'))
  have h2 : ContinuousAt (fun x : ℝ ↦ (β * α ^ θ - 1) * (θ * x + α + θ - 1)) t :=
    continuousAt_const.mul ((((continuousAt_const.mul continuousAt_id).add continuousAt_const).add
      continuousAt_const).sub continuousAt_const)
  exact (h1.add h2).continuousWithinAt

private lemma hasDerivAt_dOmoD {α β θ t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    HasDerivAt (dOmoD α β θ)
      (θ * β * (1 - α) * (α + t) ^ (θ - 1) + θ * (β * α ^ θ - 1)) t := by
  have hat : 0 < α + t := by linarith
  have hlin : HasDerivAt (fun u : ℝ ↦ α + u) 1 t := by simpa using (hasDerivAt_id t).const_add α
  have hd1 : HasDerivAt (fun u : ℝ ↦ β * (1 - α) * (α + u) ^ θ)
      (θ * β * (1 - α) * (α + t) ^ (θ - 1)) t :=
    ((hlin.rpow_const (p := θ) (Or.inl hat.ne')).const_mul (β * (1 - α))).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun u : ℝ ↦ (β * α ^ θ - 1) * (θ * u + α + θ - 1))
      (θ * (β * α ^ θ - 1)) t := by
    have haff : HasDerivAt (fun u : ℝ ↦ θ * u + α + θ - 1) θ t := by
      have h0 : HasDerivAt (fun u : ℝ ↦ θ * u) θ t := by
        simpa using (hasDerivAt_id t).const_mul θ
      exact ((h0.add_const α).add_const θ).sub_const 1
    exact (haff.const_mul (β * α ^ θ - 1)).congr_deriv (by ring)
  exact hd1.add hd2

private lemma hasDerivAt_dOmoD_deriv {α β θ t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ θ * β * (1 - α) * (α + u) ^ (θ - 1) + θ * (β * α ^ θ - 1))
      ((1 - α) * β * θ * (θ - 1) * (α + t) ^ (θ - 2)) t := by
  have hat : 0 < α + t := by linarith
  have hlin : HasDerivAt (fun u : ℝ ↦ α + u) 1 t := by simpa using (hasDerivAt_id t).const_add α
  have hd : HasDerivAt (fun u : ℝ ↦ (α + u) ^ (θ - 1))
      ((θ - 1) * (α + t) ^ (θ - 2)) t := by
    refine (hlin.rpow_const (p := θ - 1) (Or.inl hat.ne')).congr_deriv ?_
    have he : θ - 1 - 1 = θ - 2 := by ring
    rw [he]; ring
  exact ((hd.const_mul (θ * β * (1 - α))).add_const (θ * (β * α ^ θ - 1))).congr_deriv (by ring)

/-- If `dOmoD α β θ 0 < 0` and `(1 - α) * (θ - 1) < 0` (with `0 ≤ α`, `0 < β`, `0 < θ`), then
`0 < α` and `dOmoD α β θ x ≤ 0` for all `x ≥ 0`. -/
theorem dOmoD_neg_on_Ici {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hD0 : dOmoD α β θ 0 < 0) (hsign : (1 - α) * (θ - 1) < 0) :
    0 < α ∧ ∀ x ≥ 0, dOmoD α β θ x ≤ 0 := by
  have hα_pos : 0 < α := lt_of_le_of_ne hα fun h0 ↦ by
    rw [← h0, sub_zero, one_mul] at hsign
    rw [← h0, dOmoD_zero, Real.zero_rpow hθ.ne'] at hD0
    linarith
  refine ⟨hα_pos, fun x hx ↦ ?_⟩
  have hpow_self : α ^ θ = α * α ^ (θ - 1) := by
    conv_lhs => rw [show θ = 1 + (θ - 1) by ring]
    rw [Real.rpow_add hα_pos, Real.rpow_one]
  have hβ_lt : β * α ^ (θ - 1) < 1 := by
    have hprod : α ^ θ * β * θ < α * θ := by
      have h1 : α ^ θ * β * θ < α + θ - 1 := by rw [dOmoD_zero] at hD0; linarith
      have h2 : 0 < (α - 1) * (θ - 1) := by linarith
      linarith
    have hmul : (β * α ^ (θ - 1)) * (α * θ) < 1 * (α * θ) := by
      calc _ = (α * α ^ (θ - 1)) * β * θ := by ring
        _ = α ^ θ * β * θ := by rw [← hpow_self]
        _ < 1 * (α * θ) := by linarith
    exact lt_of_mul_lt_mul_right hmul (mul_pos hα_pos hθ).le
  set D' : ℝ → ℝ := fun t ↦ θ * β * (1 - α) * (α + t) ^ (θ - 1) + θ * (β * α ^ θ - 1)
  have hD'_cont : ContinuousOn D' (Set.Ici 0) := fun t (ht : 0 ≤ t) ↦
    ((continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (by linarith : 0 < α + t).ne'))).add continuousAt_const).continuousWithinAt
  have hD'_anti : AntitoneOn D' (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hD'_cont
      (fun t ht ↦ (hasDerivAt_dOmoD_deriv hα_pos
        (by rw [interior_Ici] at ht; exact ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ici] at ht; have ht0 : 0 < t := ht
    rw [(hasDerivAt_dOmoD_deriv hα_pos ht0).deriv]
    have hneg : (1 - α) * β * θ * (θ - 1) < 0 := by
      have := mul_neg_of_neg_of_pos hsign (mul_pos hβ hθ); linarith
    exact (mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos (by linarith) _)).le
  have hD_anti : AntitoneOn (dOmoD α β θ) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (continuousOn_dOmoD hα_pos)
      (fun t ht ↦ (hasDerivAt_dOmoD hα_pos
        (by rw [interior_Ici] at ht; exact ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ici] at ht; have ht0 : 0 < t := ht
    rw [(hasDerivAt_dOmoD hα_pos ht0).deriv]
    have hD'0 : D' 0 ≤ 0 := by
      simp only [D', add_zero]
      calc _ = θ * (β * α ^ (θ - 1) - β * (α * α ^ (θ - 1)) + β * α ^ θ - 1) := by ring
        _ = θ * (β * α ^ (θ - 1) - 1) := by rw [← hpow_self]; ring
        _ ≤ 0 := by nlinarith
    exact (hD'_anti le_rfl ht0.le ht0.le).trans hD'0
  exact (hD_anti le_rfl hx hx).trans hD0.le

/-- If `0 < dOmoD α β θ 0` and `0 < (1 - α) * (θ - 1)` (with `0 ≤ α`, `0 < β`, `0 < θ`), then
`0 < α` and `0 ≤ dOmoD α β θ x` for all `x ≥ 0`. -/
theorem dOmoD_pos_on_Ici {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hD0 : 0 < dOmoD α β θ 0) (hsign : 0 < (1 - α) * (θ - 1)) :
    0 < α ∧ ∀ x ≥ 0, 0 ≤ dOmoD α β θ x := by
  have hα_pos : 0 < α := lt_of_le_of_ne hα fun h0 ↦ by
    rw [← h0, sub_zero, one_mul] at hsign
    rw [← h0, dOmoD_zero, Real.zero_rpow hθ.ne'] at hD0
    linarith
  refine ⟨hα_pos, fun x hx ↦ ?_⟩
  have hpow_self : α ^ θ = α * α ^ (θ - 1) := by
    conv_lhs => rw [show θ = 1 + (θ - 1) by ring]
    rw [Real.rpow_add hα_pos, Real.rpow_one]
  have hβ_gt : 1 < β * α ^ (θ - 1) := by
    have hprod : α * θ < α ^ θ * β * θ := by
      have h1 : α + θ - 1 < α ^ θ * β * θ := by rw [dOmoD_zero] at hD0; linarith
      have h2 : (α - 1) * (θ - 1) < 0 := by linarith
      linarith
    have hmul : 1 * (α * θ) < (β * α ^ (θ - 1)) * (α * θ) := by
      calc 1 * (α * θ) = α * θ := one_mul _
        _ < α ^ θ * β * θ := hprod
        _ = (β * α ^ (θ - 1)) * (α * θ) := by rw [hpow_self]; ring
    exact lt_of_mul_lt_mul_right hmul (mul_pos hα_pos hθ).le
  set D' : ℝ → ℝ := fun t ↦ θ * β * (1 - α) * (α + t) ^ (θ - 1) + θ * (β * α ^ θ - 1)
  have hD'_cont : ContinuousOn D' (Set.Ici 0) := fun t (ht : 0 ≤ t) ↦
    ((continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (by linarith : 0 < α + t).ne'))).add continuousAt_const).continuousWithinAt
  have hD'_mono : MonotoneOn D' (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hD'_cont
      (fun t ht ↦ (hasDerivAt_dOmoD_deriv hα_pos
        (by rw [interior_Ici] at ht; exact ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ici] at ht; have ht0 : 0 < t := ht
    rw [(hasDerivAt_dOmoD_deriv hα_pos ht0).deriv]
    have hpos : 0 < (1 - α) * β * θ * (θ - 1) := by
      have := mul_pos hsign (mul_pos hβ hθ); linarith
    exact (mul_pos hpos (Real.rpow_pos_of_pos (by linarith) _)).le
  have hD_mono : MonotoneOn (dOmoD α β θ) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuousOn_dOmoD hα_pos)
      (fun t ht ↦ (hasDerivAt_dOmoD hα_pos
        (by rw [interior_Ici] at ht; exact ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ici] at ht; have ht0 : 0 < t := ht
    rw [(hasDerivAt_dOmoD hα_pos ht0).deriv]
    have hD'0 : 0 ≤ D' 0 := by
      simp only [D', add_zero]
      calc 0 ≤ θ * (β * α ^ (θ - 1) - 1) := by nlinarith
        _ = θ * (β * α ^ (θ - 1) - β * (α * α ^ (θ - 1)) + β * α ^ θ - 1) := by
            rw [← hpow_self]; ring
        _ = θ * β * (1 - α) * α ^ (θ - 1) + θ * (β * α ^ θ - 1) := by ring
    exact hD'0.trans (hD'_mono le_rfl ht0.le ht0.le)
  exact hD0.le.trans (hD_mono le_rfl hx hx)

/-- Cumulative-hazard link function $\psi_{\alpha,\beta,\theta}(u) =
\log(1 + \beta((\alpha + e^u - 1)^\theta - \alpha^\theta))$ for `dOmoMeasure`. -/
@[expose] noncomputable def dOmoPsi (α β θ u : ℝ) : ℝ :=
  Real.log (1 + β * ((α + Real.exp u - 1) ^ θ - α ^ θ))

/-- Definitional expansion of `dOmoPsi`. -/
theorem dOmoPsi_def (α β θ u : ℝ) :
    dOmoPsi α β θ u = Real.log (1 + β * ((α + Real.exp u - 1) ^ θ - α ^ θ)) := rfl

/-- Pointwise evaluation of `dOmoPsi`. -/
@[simp, grind =]
theorem dOmoPsi_apply (α β θ u : ℝ) :
    dOmoPsi α β θ u = Real.log (1 + β * ((α + Real.exp u - 1) ^ θ - α ^ θ)) := rfl

/-- Cumulative hazard composition identity:
`cumHazardFun (dOmoMeasure μ α β θ) t = dOmoPsi α β θ (cumHazardFun μ t)` whenever
`0 < survivalFun μ t`. -/
theorem cumHazardFun_dOmoMeasure_eq_dOmoPsi (μ : Measure ℝ)
    {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    {t : ℝ} (ht : 0 < survivalFun μ t) :
    cumHazardFun (dOmoMeasure μ α β θ hα hβ hθ) t = dOmoPsi α β θ (cumHazardFun μ t) := by
  rw [cumHazardFun_def, survivalFun_dOmoMeasure_eq_inv μ α β θ hα hβ hθ ht,
    oddsFun_eq_exp_cumHazardFun_sub_one ht, dOmoPsi_apply]
  have heu : 1 ≤ Real.exp (cumHazardFun μ t) := Real.one_le_exp (cumHazardFun_nonneg μ t)
  have hle : α ^ θ ≤ (α + Real.exp (cumHazardFun μ t) - 1) ^ θ :=
    Real.rpow_le_rpow hα (by linarith) hθ.le
  rw [Real.log_inv, neg_neg, add_sub_assoc]

/-- Derivative of `dOmoPsi α β θ` on `[0, ∞)` equals `β * θ * dOmoT α β θ (Real.exp u - 1)`. -/
theorem hasDerivAt_dOmoPsi {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ)
    {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (dOmoPsi α β θ) (β * θ * dOmoT α β θ (Real.exp u - 1)) u := by
  have heu : 1 ≤ Real.exp u := Real.one_le_exp hu
  have harg_pos : 0 < α + Real.exp u - 1 := by linarith
  have hle := Real.rpow_le_rpow hα.le (by linarith : α ≤ α + Real.exp u - 1) hθ.le
  have hden_pos : 0 < 1 + β * ((α + Real.exp u - 1) ^ θ - α ^ θ) := by
    linarith [mul_nonneg hβ.le (sub_nonneg.mpr hle)]
  have hinner : HasDerivAt (fun v ↦ α + Real.exp v - 1) (Real.exp u) u := by
    simpa using ((Real.hasDerivAt_exp u).const_add α).sub_const 1
  have hfull := (((hinner.rpow_const (p := θ) (Or.inl harg_pos.ne')).sub_const (α ^ θ)).const_mul
    β).const_add 1
  refine (hfull.log hden_pos.ne').congr_deriv ?_
  simp only [dOmoT_apply, show α + (Real.exp u - 1) = α + Real.exp u - 1 by ring,
    show Real.exp u - 1 + 1 = Real.exp u by ring]
  ring

private lemma continuousOn_dOmoPsi {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) :
    ContinuousOn (dOmoPsi α β θ) (Set.Ici 0) := fun _ (hu : 0 ≤ _) ↦
  (hasDerivAt_dOmoPsi hα hβ hθ hu).continuousAt.continuousWithinAt

private lemma differentiableOn_dOmoPsi {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) :
    DifferentiableOn ℝ (dOmoPsi α β θ) (interior (Set.Ici (0 : ℝ))) := fun _ hu ↦
  (hasDerivAt_dOmoPsi hα hβ hθ (interior_subset hu)).differentiableAt.differentiableWithinAt

private lemma monotoneOn_dOmoPsi {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) :
    MonotoneOn (dOmoPsi α β θ) (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (continuousOn_dOmoPsi hα hβ hθ) (differentiableOn_dOmoPsi hα hβ hθ) fun u hu ↦ ?_
  rw [(hasDerivAt_dOmoPsi hα hβ hθ (interior_subset hu)).deriv]
  rw [interior_Ici] at hu
  exact mul_nonneg (mul_pos hβ hθ).le
    (dOmoT_pos hα hβ hθ (sub_nonneg.mpr (Real.one_le_exp hu.le))).le

private lemma isIFR_dOmoMeasure_of_pos_alpha {μ : Measure ℝ} [IsIFR μ]
    {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ)
    (hT : MonotoneOn (dOmoT α β θ) (Set.Ici 0)) :
    IsIFR (dOmoMeasure μ α β θ hα.le hβ hθ) := by
  rw [isIFR_iff_convexOn_cumHazardFun]
  set D : Set ℝ := {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t}
  rw [show {t : ℝ | 0 ≤ t ∧ 0 < survivalFun (dOmoMeasure μ α β θ hα.le hβ hθ) t} = D by
    ext t; simp only [D, Set.mem_ofPred_eq, survivalFun_dOmoMeasure_pos_iff]]
  have hΛ := isIFR_iff_convexOn_cumHazardFun.mp ‹IsIFR μ›
  have hconv : ConvexOn ℝ (Set.Ici 0) (dOmoPsi α β θ) := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ici 0)
      (continuousOn_dOmoPsi hα hβ hθ) (differentiableOn_dOmoPsi hα hβ hθ) fun u hu v hv huv ↦ ?_
    rw [(hasDerivAt_dOmoPsi hα hβ hθ (interior_subset hu)).deriv,
      (hasDerivAt_dOmoPsi hα hβ hθ (interior_subset hv)).deriv]
    rw [interior_Ici] at hu hv
    exact mul_le_mul_of_nonneg_left (hT (sub_nonneg.mpr (Real.one_le_exp hu.le))
      (sub_nonneg.mpr (Real.one_le_exp hv.le)) (sub_le_sub_right (Real.exp_le_exp.mpr huv) 1))
      (mul_pos hβ hθ).le
  refine ⟨hΛ.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ D := hΛ.1 hx hy ha hb hab
  rw [cumHazardFun_dOmoMeasure_eq_dOmoPsi μ hα.le hβ hθ hxy.2,
    cumHazardFun_dOmoMeasure_eq_dOmoPsi μ hα.le hβ hθ hx.2,
    cumHazardFun_dOmoMeasure_eq_dOmoPsi μ hα.le hβ hθ hy.2]
  exact (monotoneOn_dOmoPsi hα hβ hθ (cumHazardFun_nonneg μ _)
    (add_nonneg (smul_nonneg ha (cumHazardFun_nonneg μ x))
      (smul_nonneg hb (cumHazardFun_nonneg μ y))) (hΛ.2 hx hy ha hb hab)).trans
    (hconv.2 (cumHazardFun_nonneg μ x) (cumHazardFun_nonneg μ y) ha hb hab)

private lemma isDFR_dOmoMeasure_of_pos_alpha {μ : Measure ℝ} [IsDFR μ]
    {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ)
    (hT : AntitoneOn (dOmoT α β θ) (Set.Ici 0)) :
    IsDFR (dOmoMeasure μ α β θ hα.le hβ hθ) := by
  set ν := dOmoMeasure μ α β θ hα.le hβ hθ
  rcases (survivalFun_nonneg μ 0).eq_or_lt with hS0 | hS0
  · rw [isDFR_iff]
    intro s t δ hs hst _
    have hSt0 : survivalFun μ t = 0 :=
      le_antisymm ((antitone_survivalFun μ (hs.trans hst)).trans hS0.symm.le)
        (survivalFun_nonneg μ t)
    have hνt0 : survivalFun ν t = 0 := by
      by_contra hne
      have hpos : 0 < survivalFun ν t := lt_of_le_of_ne (survivalFun_nonneg ν t) (Ne.symm hne)
      rw [survivalFun_dOmoMeasure_pos_iff] at hpos; linarith
    rw [hνt0, mul_zero]
    exact mul_nonneg (survivalFun_nonneg ν (t + δ)) (survivalFun_nonneg ν s)
  · have hν0 : 0 < survivalFun ν 0 :=
      (survivalFun_dOmoMeasure_pos_iff μ α β θ hα.le hβ hθ 0).mpr hS0
    obtain ⟨hμ_pos, hΛ⟩ := (isDFR_iff_concaveOn_cumHazardFun hS0).mp ‹IsDFR μ›
    have hν_pos : ∀ t ≥ 0, 0 < survivalFun ν t := fun t ht ↦
      (survivalFun_dOmoMeasure_pos_iff μ α β θ hα.le hβ hθ t).mpr (hμ_pos t ht)
    have hconc : ConcaveOn ℝ (Set.Ici 0) (dOmoPsi α β θ) := by
      refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
        (continuousOn_dOmoPsi hα hβ hθ) (differentiableOn_dOmoPsi hα hβ hθ) fun u hu v hv huv ↦ ?_
      rw [(hasDerivAt_dOmoPsi hα hβ hθ (interior_subset hu)).deriv,
        (hasDerivAt_dOmoPsi hα hβ hθ (interior_subset hv)).deriv]
      rw [interior_Ici] at hu hv
      exact mul_le_mul_of_nonneg_left (hT (sub_nonneg.mpr (Real.one_le_exp hu.le))
        (sub_nonneg.mpr (Real.one_le_exp hv.le)) (sub_le_sub_right (Real.exp_le_exp.mpr huv) 1))
        (mul_pos hβ hθ).le
    refine (isDFR_iff_concaveOn_cumHazardFun hν0).mpr ⟨hν_pos, convex_Ici 0, ?_⟩
    intro x hx y hy a b ha hb hab
    have hxy : a • x + b • y ∈ Set.Ici (0 : ℝ) := convex_Ici 0 hx hy ha hb hab
    rw [cumHazardFun_dOmoMeasure_eq_dOmoPsi μ hα.le hβ hθ (hμ_pos _ hxy),
      cumHazardFun_dOmoMeasure_eq_dOmoPsi μ hα.le hβ hθ (hμ_pos x hx),
      cumHazardFun_dOmoMeasure_eq_dOmoPsi μ hα.le hβ hθ (hμ_pos y hy)]
    exact (hconc.2 (cumHazardFun_nonneg μ x) (cumHazardFun_nonneg μ y) ha hb hab).trans
      (monotoneOn_dOmoPsi hα hβ hθ (add_nonneg (smul_nonneg ha (cumHazardFun_nonneg μ x))
        (smul_nonneg hb (cumHazardFun_nonneg μ y))) (cumHazardFun_nonneg μ _)
        (hΛ.2 hx hy ha hb hab))

private lemma theta_one_denom_pos {A β : ℝ} (hβ : 0 < β) (hA0 : 0 ≤ A) (hA1 : A ≤ 1) :
    0 < A + β * (1 - A) := by
  rcases hA0.eq_or_lt with rfl | hA_pos
  · linarith
  · linarith [mul_nonneg hβ.le (sub_nonneg.mpr hA1)]

private lemma theta_one_ratio_le {A B C D β : ℝ} (hβ : 0 < β)
    (hB0 : 0 ≤ B) (hC0 : 0 ≤ C) (hA1 : A ≤ 1) (hB1 : B ≤ 1) (hC1 : C ≤ 1) (hD1 : D ≤ 1)
    (hA0 : 0 ≤ A) (hD0 : 0 ≤ D)
    (hAB : A ≤ B) (hDB : D ≤ B) (hprod : C * B ≤ A * D) (hβ1 : β ≤ 1) :
    (C * B) / ((C + β * (1 - C)) * (B + β * (1 - B))) ≤
      (A * D) / ((A + β * (1 - A)) * (D + β * (1 - D))) := by
  rw [div_le_div_iff₀ (mul_pos (theta_one_denom_pos hβ hC0 hC1) (theta_one_denom_pos hβ hB0 hB1))
    (mul_pos (theta_one_denom_pos hβ hA0 hA1) (theta_one_denom_pos hβ hD0 hD1))]
  have hdiff : (A * D) * ((C + β * (1 - C)) * (B + β * (1 - B))) -
      (C * B) * ((A + β * (1 - A)) * (D + β * (1 - D))) =
      β ^ 2 * (A * D - C * B) + β * (1 - β) *
        (B * (A * D - C * B) + C * (B - A) * (B - D)) := by ring
  have h1 : 0 ≤ β ^ 2 * (A * D - C * B) := mul_nonneg (sq_nonneg β) (sub_nonneg.mpr hprod)
  have h2 : 0 ≤ β * (1 - β) * (B * (A * D - C * B) + C * (B - A) * (B - D)) :=
    mul_nonneg (mul_nonneg hβ.le (sub_nonneg.mpr hβ1))
      (add_nonneg (mul_nonneg hB0 (sub_nonneg.mpr hprod))
        (mul_nonneg (mul_nonneg hC0 (sub_nonneg.mpr hAB)) (sub_nonneg.mpr hDB)))
  linarith

private lemma theta_one_ratio_ge {A B C D β : ℝ} (hβ : 0 < β)
    (hB0 : 0 ≤ B) (hC0 : 0 ≤ C) (hA1 : A ≤ 1) (hB1 : B ≤ 1) (hC1 : C ≤ 1) (hD1 : D ≤ 1)
    (hA0 : 0 ≤ A) (hD0 : 0 ≤ D)
    (hAB : A ≤ B) (hDB : D ≤ B) (hprod : A * D ≤ C * B) (hβ1 : 1 ≤ β) :
    (A * D) / ((A + β * (1 - A)) * (D + β * (1 - D))) ≤
      (C * B) / ((C + β * (1 - C)) * (B + β * (1 - B))) := by
  rw [div_le_div_iff₀ (mul_pos (theta_one_denom_pos hβ hA0 hA1) (theta_one_denom_pos hβ hD0 hD1))
    (mul_pos (theta_one_denom_pos hβ hC0 hC1) (theta_one_denom_pos hβ hB0 hB1))]
  have hdiff : (C * B) * ((A + β * (1 - A)) * (D + β * (1 - D))) -
      (A * D) * ((C + β * (1 - C)) * (B + β * (1 - B))) =
      β * (1 + (β - 1) * (1 - B)) * (C * B - A * D) +
        β * (β - 1) * C * (B - A) * (B - D) := by ring
  have h1 : 0 ≤ β * (1 + (β - 1) * (1 - B)) * (C * B - A * D) :=
    mul_nonneg (mul_nonneg hβ.le (by nlinarith)) (sub_nonneg.mpr hprod)
  have h2 : 0 ≤ β * (β - 1) * C * (B - A) * (B - D) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hβ.le (sub_nonneg.mpr hβ1)) hC0)
      (sub_nonneg.mpr hAB)) (sub_nonneg.mpr hDB)
  linarith

/-- Preservation of `IsIFR` under the d-oMO transformation when $D_{\alpha,\beta,\theta}(0) < 0$
and $(1 - \alpha)(\theta - 1) < 0$. -/
theorem isIFR_dOmoMeasure_of_dOmoD_neg (μ : Measure ℝ) [IsIFR μ]
    (α β θ : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hD0 : dOmoD α β θ 0 < 0) (hsign : (1 - α) * (θ - 1) < 0) :
    IsIFR (dOmoMeasure μ α β θ hα hβ hθ) := by
  obtain ⟨hα_pos, hD⟩ := dOmoD_neg_on_Ici hα hβ hθ hD0 hsign
  exact isIFR_dOmoMeasure_of_pos_alpha hα_pos hβ hθ
    (dOmoT_monotoneOn_of_dOmoD_nonpos hα_pos hβ hθ hD)

/-- Preservation of `IsDFR` under the d-oMO transformation when $D_{\alpha,\beta,\theta}(0) > 0$
and $(1 - \alpha)(\theta - 1) > 0$. -/
theorem isDFR_dOmoMeasure_of_dOmoD_pos (μ : Measure ℝ) [IsDFR μ]
    (α β θ : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hD0 : 0 < dOmoD α β θ 0) (hsign : 0 < (1 - α) * (θ - 1)) :
    IsDFR (dOmoMeasure μ α β θ hα hβ hθ) := by
  obtain ⟨hα_pos, hD⟩ := dOmoD_pos_on_Ici hα hβ hθ hD0 hsign
  exact isDFR_dOmoMeasure_of_pos_alpha hα_pos hβ hθ
    (dOmoT_antitoneOn_of_dOmoD_nonneg hα_pos hβ hθ hD)

/-- Preservation of `IsIFR` under the d-oMO transformation when $\alpha = 1$ or $\theta = 1$ and
$\beta \le 1$. -/
theorem isIFR_dOmoMeasure_of_one_or_one (μ : Measure ℝ) [IsIFR μ]
    (α β θ : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (h1 : α = 1 ∨ θ = 1) (hβ1 : β ≤ 1) :
    IsIFR (dOmoMeasure μ α β θ hα hβ hθ) := by
  rcases h1 with rfl | rfl
  · refine isIFR_dOmoMeasure_of_pos_alpha zero_lt_one hβ hθ
      (dOmoT_monotoneOn_of_dOmoD_nonpos zero_lt_one hβ hθ fun x hx ↦ ?_)
    rw [dOmoD_apply, sub_self, mul_zero, zero_mul, Real.one_rpow, mul_one, zero_add]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hβ1) (by nlinarith)
  · rw [isIFR_iff]
    intro s t δ hs hst hδ
    rw [survivalFun_dOmoMeasure_theta_one μ hα hβ (t + δ),
      survivalFun_dOmoMeasure_theta_one μ hα hβ s,
      survivalFun_dOmoMeasure_theta_one μ hα hβ (s + δ),
      survivalFun_dOmoMeasure_theta_one μ hα hβ t, div_mul_div_comm, div_mul_div_comm]
    exact theta_one_ratio_le hβ (survivalFun_nonneg μ s) (survivalFun_nonneg μ (t + δ))
      (survivalFun_le_one μ (s + δ)) (survivalFun_le_one μ s)
      (survivalFun_le_one μ (t + δ)) (survivalFun_le_one μ t)
      (survivalFun_nonneg μ (s + δ)) (survivalFun_nonneg μ t)
      (antitone_survivalFun μ (le_add_of_nonneg_right hδ)) (antitone_survivalFun μ hst)
      (survivalFun_add_mul_le μ hs hst hδ) hβ1

/-- Preservation of `IsDFR` under the d-oMO transformation when $\alpha = 1$ or $\theta = 1$ and
$\beta \ge 1$. -/
theorem isDFR_dOmoMeasure_of_one_or_one (μ : Measure ℝ) [IsDFR μ]
    (α β θ : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (h1 : α = 1 ∨ θ = 1) (hβ1 : 1 ≤ β) :
    IsDFR (dOmoMeasure μ α β θ hα hβ hθ) := by
  rcases h1 with rfl | rfl
  · refine isDFR_dOmoMeasure_of_pos_alpha zero_lt_one hβ hθ
      (dOmoT_antitoneOn_of_dOmoD_nonneg zero_lt_one hβ hθ fun x hx ↦ ?_)
    rw [dOmoD_apply, sub_self, mul_zero, zero_mul, Real.one_rpow, mul_one, zero_add]
    exact mul_nonneg (sub_nonneg.mpr hβ1) (by nlinarith)
  · rw [isDFR_iff]
    intro s t δ hs hst hδ
    rw [survivalFun_dOmoMeasure_theta_one μ hα hβ (s + δ),
      survivalFun_dOmoMeasure_theta_one μ hα hβ t,
      survivalFun_dOmoMeasure_theta_one μ hα hβ (t + δ),
      survivalFun_dOmoMeasure_theta_one μ hα hβ s, div_mul_div_comm, div_mul_div_comm]
    exact theta_one_ratio_ge hβ (survivalFun_nonneg μ s) (survivalFun_nonneg μ (t + δ))
      (survivalFun_le_one μ (s + δ)) (survivalFun_le_one μ s)
      (survivalFun_le_one μ (t + δ)) (survivalFun_le_one μ t)
      (survivalFun_nonneg μ (s + δ)) (survivalFun_nonneg μ t)
      (antitone_survivalFun μ (le_add_of_nonneg_right hδ)) (antitone_survivalFun μ hst)
      (survivalFun_mul_le_add_mul μ hs hst hδ) hβ1

end MonotoneFailureRatePreservation

/-! ### Preservation of monotone odds rates (IOR / DOR) and non-vacuity witnesses -/

section MonotoneOddsRatePreservation

/-- Preservation of increasing odds rate (`IsIOR`) under the d-oMO transformation for `1 ≤ θ` and
`0 ≤ α`. -/
theorem isIOR_dOmoMeasure (μ : Measure ℝ)
    (α β θ : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 1 ≤ θ) [IsIOR μ] :
    IsIOR (dOmoMeasure μ α β θ hα hβ (zero_lt_one.trans_le hθ)) := by
  have hθ0 : 0 < θ := zero_lt_one.trans_le hθ
  rw [isIOR_iff]
  set D : Set ℝ := {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t}
  rw [show {t : ℝ | 0 ≤ t ∧ 0 < survivalFun (dOmoMeasure μ α β θ hα hβ hθ0) t} = D by
    ext t; simp only [D, Set.mem_ofPred_eq, survivalFun_dOmoMeasure_pos_iff]]
  have hO := convexOn_oddsFun_of_isIOR μ
  have hrpow : ConvexOn ℝ (Set.Ici 0) (fun z : ℝ ↦ z ^ θ) := convexOn_rpow hθ
  refine ⟨hO.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [oddsFun_dOmoMeasure μ α β θ hα hβ hθ0 (a • x + b • y),
    oddsFun_dOmoMeasure μ α β θ hα hβ hθ0 x, oddsFun_dOmoMeasure μ α β θ hα hβ hθ0 y]
  have hOx := oddsFun_nonneg μ x
  have hOy := oddsFun_nonneg μ y
  have hmono : (α + oddsFun μ (a • x + b • y)) ^ θ ≤
      (α + (a * oddsFun μ x + b * oddsFun μ y)) ^ θ := by
    have hOconv := hO.2 hx hy ha hb hab
    simp only [smul_eq_mul] at hOconv ⊢
    exact Real.rpow_le_rpow (add_nonneg hα (oddsFun_nonneg μ (a * x + b * y)))
      (by linarith) hθ0.le
  have hconv_pow : (α + (a * oddsFun μ x + b * oddsFun μ y)) ^ θ ≤
      a * (α + oddsFun μ x) ^ θ + b * (α + oddsFun μ y) ^ θ := by
    rw [show α + (a * oddsFun μ x + b * oddsFun μ y) =
        a • (α + oddsFun μ x) + b • (α + oddsFun μ y) by simp only [smul_eq_mul]; nlinarith]
    simpa only [smul_eq_mul] using hrpow.2 (add_nonneg hα hOx) (add_nonneg hα hOy) ha hb hab
  have hab_pow : (a + b) * α ^ θ = α ^ θ := by rw [hab, one_mul]
  simp only [smul_eq_mul] at hmono ⊢
  linarith [mul_le_mul_of_nonneg_left (show (α + oddsFun μ (a * x + b * y)) ^ θ - α ^ θ ≤
    a * ((α + oddsFun μ x) ^ θ - α ^ θ) + b * ((α + oddsFun μ y) ^ θ - α ^ θ) by linarith) hβ.le]

/-- Preservation of decreasing odds rate (`IsDOR`) under the d-oMO transformation for
`0 < θ ≤ 1` and `0 ≤ α`. -/
theorem isDOR_dOmoMeasure (μ : Measure ℝ)
    (α β θ : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) [IsDOR μ] :
    IsDOR (dOmoMeasure μ α β θ hα hβ hθ0) := by
  rw [isDOR_iff]
  set D : Set ℝ := {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t}
  rw [show {t : ℝ | 0 ≤ t ∧ 0 < survivalFun (dOmoMeasure μ α β θ hα hβ hθ0) t} = D by
    ext t; simp only [D, Set.mem_ofPred_eq, survivalFun_dOmoMeasure_pos_iff]]
  have hO := concaveOn_oddsFun_of_isDOR μ
  have hrpow : ConcaveOn ℝ (Set.Ici 0) (fun z : ℝ ↦ z ^ θ) := Real.concaveOn_rpow hθ0.le hθ1
  refine ⟨hO.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [oddsFun_dOmoMeasure μ α β θ hα hβ hθ0 (a • x + b • y),
    oddsFun_dOmoMeasure μ α β θ hα hβ hθ0 x, oddsFun_dOmoMeasure μ α β θ hα hβ hθ0 y]
  have hOx := oddsFun_nonneg μ x
  have hOy := oddsFun_nonneg μ y
  have hconc_pow : a * (α + oddsFun μ x) ^ θ + b * (α + oddsFun μ y) ^ θ ≤
      (α + (a * oddsFun μ x + b * oddsFun μ y)) ^ θ := by
    rw [show α + (a * oddsFun μ x + b * oddsFun μ y) =
        a • (α + oddsFun μ x) + b • (α + oddsFun μ y) by simp only [smul_eq_mul]; nlinarith]
    simpa only [smul_eq_mul] using hrpow.2 (add_nonneg hα hOx) (add_nonneg hα hOy) ha hb hab
  have hmono : (α + (a * oddsFun μ x + b * oddsFun μ y)) ^ θ ≤
      (α + oddsFun μ (a • x + b • y)) ^ θ := by
    have hOconc := hO.2 hx hy ha hb hab
    simp only [smul_eq_mul] at hOconc ⊢
    exact Real.rpow_le_rpow (add_nonneg hα (add_nonneg (mul_nonneg ha hOx) (mul_nonneg hb hOy)))
      (by linarith) hθ0.le
  have hab_pow : (a + b) * α ^ θ = α ^ θ := by rw [hab, one_mul]
  simp only [smul_eq_mul] at hmono ⊢
  linarith [mul_le_mul_of_nonneg_left (show a * ((α + oddsFun μ x) ^ θ - α ^ θ) +
    b * ((α + oddsFun μ y) ^ θ - α ^ θ) ≤ (α + oddsFun μ (a * x + b * y)) ^ θ - α ^ θ by
      linarith) hβ.le]

/-- Intended-domain non-vacuity witnesses for the strict-sign IFR and DFR preservation regimes:
`(α, β, θ) = (2, 1/10, 2)` on `stdExpMeasure` satisfies `dOmoD < 0`, `(1 - α)(θ - 1) < 0`,
and yields `IsIFR`; `(α, β, θ) = (2, 10, 1/2)` on `stdExpMeasure` satisfies `dOmoD > 0`,
`(1 - α)(θ - 1) > 0`, and yields `IsDFR`. -/
theorem dOmoAging_nonvacuous_witnesses :
    (dOmoD 2 (1 / 10) 2 0 < 0 ∧ (1 - (2 : ℝ)) * (2 - 1) < 0 ∧
      IsIFR (dOmoMeasure stdExpMeasure 2 (1 / 10) 2
        (by norm_num) (by norm_num) (by norm_num))) ∧
    (0 < dOmoD 2 10 (1 / 2) 0 ∧ 0 < (1 - (2 : ℝ)) * (1 / 2 - 1) ∧
      IsDFR (dOmoMeasure stdExpMeasure 2 10 (1 / 2)
        (by norm_num) (by norm_num) (by norm_num))) := by
  have _ : IsIFR stdExpMeasure := by rw [stdExpMeasure_def]; exact isIFR_expMeasure one_pos
  have _ : IsDFR stdExpMeasure := by rw [stdExpMeasure_def]; exact isDFR_expMeasure one_pos
  have hD1 : dOmoD 2 (1 / 10) 2 0 < 0 := by rw [dOmoD_zero]; norm_num
  have hD2 : 0 < dOmoD 2 10 (1 / 2) 0 := by
    rw [dOmoD_zero]
    have hsqrt : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.one_lt_rpow one_lt_two (by norm_num)
    linarith
  exact ⟨⟨hD1, by norm_num,
      isIFR_dOmoMeasure_of_dOmoD_neg stdExpMeasure 2 (1 / 10) 2
        (by norm_num) (by norm_num) (by norm_num) hD1 (by norm_num)⟩,
    ⟨hD2, by norm_num,
      isDFR_dOmoMeasure_of_dOmoD_pos stdExpMeasure 2 10 (1 / 2)
        (by norm_num) (by norm_num) (by norm_num) hD2 (by norm_num)⟩⟩

end MonotoneOddsRatePreservation

end Papers.arxiv_2411_03828
