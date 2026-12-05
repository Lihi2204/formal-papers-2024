module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Carter, Arjen Doelman, Peter van
   Heijster, Daniel Levy, Philip Maini, Erin Okey, Paige Yeung, "Deformations of acid-mediated
   invasive tumors in a model with Allee effect", arXiv:2408.16172,
   https://arxiv.org/abs/2408.16172. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2408_16172.Model
public import Papers.arxiv_2408_16172.TravelingWaveODE
public import TauCeti.MeasureTheory.Integral.Exp.Decay

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formalization Notes: Genuine-Carrier Counterexamples and Repaired Statements

This module formalizes genuine-carrier disproofs and sharp repaired statements for four
discrepancies in `main.tex` (`arXiv:2408.16172`), with every
counterexample satisfying all standing model assumptions (`0 < a < 1`, `0 < κ < 1`, `0 < ε < κ`,
`0 < ρ`, `0 < δ₃`, `0 ≤ δ₂ < δ₁`, `0 < steadyDisc`, `0 < V⁻ < V⁺ ≤ 1`, `1 + κ - U₀ > 0`).

1. **Erratum 1 (`main.tex:155–156, 382, 1163–1165`)** — Missing upper bound on `δ₂` for
   `P₃⁺`/`P₄⁺` linear stability and `M⁺` equilibrium (repaired by
   `isHurwitzStable_P3Plus_of_benign` and `isHurwitzStable_P4Plus_of_malignant` in `Model.lean`).
2. **Erratum 2 (`main.tex:331, 354`)** — Wrong factor `1/ρ` instead of `ρ` in `c₁(w), c₀(w)`
   (repaired by `fastFront_satisfiesPlanarVQODE`, `fastFront1_satisfiesLayerODE`, and
   `fastFront0_satisfiesLayerODE` in `TravelingWaveODE.lean`).
3. **Erratum 3 (`main.tex:205, 269, 314, 317`)** — Sign and algebraic typos in `\eqref{eq:fast}`,
   Remark 2.1, and the layer Jacobian.
4. **Erratum 4 (`main.tex:849, 940, 948`)** — Unstated `0 < c_*` assumption in `\bar{u}_*(ξ)`.
-/

namespace Papers.arxiv_2408_16172

open Filter Matrix MeasureTheory Set
open scoped Topology

@[expose] public section

/-! ### 1. Erratum 1: Missing Upper Bound on `δ₂` for `P₃⁺` / `P₄⁺` and `M⁺` -/

section Erratum1

/-- When `ρ (1 - a)² / (2 (1 + a)) < δ₂ ≤ ρ (1 - √a)²`, `V⁺ < (1 + a) / 2`, so
`V⁺ = v⁻(V⁺) < v⁺(V⁺)` and `(V⁺, 0)` is not an equilibrium of the reduced system on `M⁺`. -/
theorem vPlusBranch_vEquilPlus_ne_of_gt_threshold {a δ₂ ρ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hρ : 0 < ρ)
    (hgt : ρ * (1 - a) ^ 2 / (2 * (1 + a)) < δ₂) (hle : δ₂ ≤ ρ * (1 - Real.sqrt a) ^ 2) :
    2 * vEquilPlus a δ₂ ρ < 1 + a ∧
      vMinusBranch a δ₂ ρ (vEquilPlus a δ₂ ρ) = vEquilPlus a δ₂ ρ ∧
      vEquilPlus a δ₂ ρ < vPlusBranch a δ₂ ρ (vEquilPlus a δ₂ ρ) ∧
      vPlusBranch a δ₂ ρ (vEquilPlus a δ₂ ρ) ≠ vEquilPlus a δ₂ ρ := by
  have hthr : 0 < ρ * (1 - a) ^ 2 / (2 * (1 + a)) :=
    div_pos (mul_pos hρ (sq_pos_of_pos (sub_pos.mpr ha1))) (by positivity)
  have hdisc := steadyDisc_nonneg_of_le ha.le hρ hle
  have hlt_sqrt : Real.sqrt (steadyDisc a δ₂ ρ) < δ₂ := by
    by_contra hle_sqrt; push Not at hle_sqrt
    linarith [(delta2_le_sqrt_steadyDisc_iff ha hρ (hthr.trans hgt).le hle).mp hle_sqrt]
  have h2v : 2 * vEquilPlus a δ₂ ρ < 1 + a := by
    have hmul : 2 * ρ * vEquilPlus a δ₂ ρ = ρ * (1 + a) - δ₂ + Real.sqrt (steadyDisc a δ₂ ρ) := by
      simp only [vEquilPlus_apply]; field_simp [hρ.ne']
    nlinarith
  have hsqrt_ld : Real.sqrt (layerDisc a δ₂ ρ (vEquilPlus a δ₂ ρ)) =
      1 + a - 2 * vEquilPlus a δ₂ ρ := by
    rw [show layerDisc a δ₂ ρ (vEquilPlus a δ₂ ρ) = (1 + a - 2 * vEquilPlus a δ₂ ρ) ^ 2 by
        simp only [layerDisc_apply]; linear_combination -4 * (vEquilPlus_sq_eq hρ.ne' hdisc),
      Real.sqrt_sq (by linarith)]
  exact ⟨h2v, by simp only [vMinusBranch_apply, hsqrt_ld]; ring,
    by simp only [vPlusBranch_apply, hsqrt_ld]; linarith,
    by simp only [vPlusBranch_apply, hsqrt_ld]; linarith⟩

private lemma erratum1_steady_witness_props :
    0 < steadyDisc (1 / 100) (3 / 5) 1 ∧ 0 < vEquilMinus (1 / 100) (3 / 5) 1 ∧
      vEquilMinus (1 / 100) (3 / 5) 1 < vEquilPlus (1 / 100) (3 / 5) 1 ∧
      vEquilPlus (1 / 100) (3 / 5) 1 < 1 ∧ 38 / 100 < vEquilPlus (1 / 100) (3 / 5) 1 ∧
      vEquilPlus (1 / 100) (3 / 5) 1 < 77 / 200 ∧
      1 / 100 < reactionGv (1 / 100) (3 / 5) 1
        (vEquilPlus (1 / 100) (3 / 5) 1) (vEquilPlus (1 / 100) (3 / 5) 1) ∧
      vPlusBranch (1 / 100) (3 / 5) 1 (vEquilPlus (1 / 100) (3 / 5) 1) ≠
        vEquilPlus (1 / 100) (3 / 5) 1 := by
  have hthr : (3 / 5 : ℝ) < 1 * (1 - Real.sqrt (1 / 100)) ^ 2 := by
    rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hdisc_val : steadyDisc (1 / 100) (3 / 5) 1 = 1281 / 10000 := by
    simp only [steadyDisc_apply]; norm_num
  have hdisc_pos : 0 < steadyDisc (1 / 100) (3 / 5) 1 := by rw [hdisc_val]; norm_num
  have hsq_lo : (35 / 100 : ℝ) < Real.sqrt (steadyDisc (1 / 100) (3 / 5) 1) :=
    Real.lt_sqrt_of_sq_lt (by rw [hdisc_val]; norm_num)
  have hsq_hi : Real.sqrt (steadyDisc (1 / 100) (3 / 5) 1) < 36 / 100 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by rw [hdisc_val]; norm_num)
  have hvp_lo : (38 / 100 : ℝ) < vEquilPlus (1 / 100) (3 / 5) 1 := by
    simp only [vEquilPlus_apply]; linarith
  have hvp_hi : vEquilPlus (1 / 100) (3 / 5) 1 < 77 / 200 := by
    simp only [vEquilPlus_apply]; linarith
  exact ⟨hdisc_pos, vEquilMinus_pos (by norm_num) one_pos hthr.le,
    vEquilMinus_lt_vEquilPlus (by norm_num) one_pos hthr,
    vEquilPlus_lt_one_of_pos (by norm_num) (by norm_num) one_pos (by norm_num) hthr.le,
    hvp_lo, hvp_hi, by rw [reactionGv_at_vEquilPlus one_ne_zero hdisc_pos.le]; nlinarith,
    (vPlusBranch_vEquilPlus_ne_of_gt_threshold (by norm_num) (by norm_num) one_pos (by norm_num)
      hthr.le).2.2.2⟩

/-- Counterexample to Section 1 and Appendix `\ref{app:steadystates}` for `P₄⁺`: at
`(a, κ, δ₁, δ₂, δ₃, ρ, ε) = (1/100, 1/10, 5, 3/5, 1/100, 1, 1/1000)`, every standing assumption
holds, `P₄⁺` is a homogeneous steady state, `δ₁ V⁺ > 1`, yet `P₄⁺` is unstable (`G_v - δ₃ > 0`).
Repaired by `isHurwitzStable_P4Plus_of_malignant`. -/
theorem not_isHurwitzStable_P4Plus_counterexample :
    (0 < (1 / 100 : ℝ) ∧ (1 / 100 : ℝ) < 1) ∧ (0 < (1 / 10 : ℝ) ∧ (1 / 10 : ℝ) < 1) ∧
    (0 < (1 / 1000 : ℝ) ∧ (1 / 1000 : ℝ) < 1 / 10) ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 100 ∧
    ((0 : ℝ) ≤ 3 / 5 ∧ (3 / 5 : ℝ) < 5) ∧ 0 < steadyDisc (1 / 100) (3 / 5) 1 ∧
    0 < vEquilMinus (1 / 100) (3 / 5) 1 ∧
    vEquilMinus (1 / 100) (3 / 5) 1 < vEquilPlus (1 / 100) (3 / 5) 1 ∧
    vEquilPlus (1 / 100) (3 / 5) 1 < 1 ∧
    0 < 1 + (1 / 10 : ℝ) - (steadyStateP4Plus (1 / 100) (3 / 5) 1).1 ∧
    IsMalignantParams (1 / 100) 5 (3 / 5) 1 ∧
    SatisfiesGGPDE (1 / 100) (1 / 10) 5 (3 / 5) (1 / 100) 1 (1 / 1000)
      (fun _ _ _ ↦ (steadyStateP4Plus (1 / 100) (3 / 5) 1).1)
      (fun _ _ _ ↦ (steadyStateP4Plus (1 / 100) (3 / 5) 1).2.1)
      (fun _ _ _ ↦ (steadyStateP4Plus (1 / 100) (3 / 5) 1).2.2) ∧
    vPlusBranch (1 / 100) (3 / 5) 1 (vEquilPlus (1 / 100) (3 / 5) 1) ≠
      vEquilPlus (1 / 100) (3 / 5) 1 ∧
    ¬ (steadyLinearMatrix (1 / 100) (1 / 10) 5 (3 / 5) (1 / 100) 1 (1 / 1000)
        0 (vEquilPlus (1 / 100) (3 / 5) 1) (vEquilPlus (1 / 100) (3 / 5) 1)
        0 0).IsHurwitzStable := by
  obtain ⟨hdisc, hvm, hvm_vp, hvp1, hvp_lo, _, hGv, hne⟩ := erratum1_steady_witness_props
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, hdisc, hvm, hvm_vp, hvp1,
    show (0 : ℝ) < 1 + 1 / 10 - 0 by norm_num, by rw [isMalignantParams_iff]; linarith, ?_,
    hne, ?_⟩
  · rw [const_satisfiesGGPDE_iff, eq_steadyState_iff one_ne_zero (by norm_num) _ _ _]
    exact Or.inr (Or.inr ⟨hdisc.le, Or.inr (Or.inr (Or.inl rfl))⟩)
  · rw [steadyLinearMatrix_isHurwitzStable_iff, steadyReducedBlock_isHurwitzStable_iff]
    rintro ⟨_, htr, _⟩; simp only [sq, add_zero, mul_zero, zero_add] at htr; linarith

/-- Counterexample to Section 1 and Appendix `\ref{app:steadystates}` for `P₃⁺`: at
`(a, κ, δ₁, δ₂, δ₃, ρ, ε) = (1/100, 1/10, 2, 3/5, 1/100, 1, 1/1000)`, every standing assumption
holds, `P₃⁺` is a homogeneous steady state, `δ₁ V⁺ < 1`, yet `P₃⁺` is unstable (`G_v - δ₃ > 0`).
Repaired by `isHurwitzStable_P3Plus_of_benign`. -/
theorem not_isHurwitzStable_P3Plus_counterexample :
    (0 < (1 / 100 : ℝ) ∧ (1 / 100 : ℝ) < 1) ∧ (0 < (1 / 10 : ℝ) ∧ (1 / 10 : ℝ) < 1) ∧
    (0 < (1 / 1000 : ℝ) ∧ (1 / 1000 : ℝ) < 1 / 10) ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 100 ∧
    ((0 : ℝ) ≤ 3 / 5 ∧ (3 / 5 : ℝ) < 2) ∧ 0 < steadyDisc (1 / 100) (3 / 5) 1 ∧
    0 < vEquilMinus (1 / 100) (3 / 5) 1 ∧
    vEquilMinus (1 / 100) (3 / 5) 1 < vEquilPlus (1 / 100) (3 / 5) 1 ∧
    vEquilPlus (1 / 100) (3 / 5) 1 < 1 ∧
    0 < 1 + (1 / 10 : ℝ) - (steadyStateP3Plus (1 / 100) 2 (3 / 5) 1).1 ∧
    IsBenignParams (1 / 100) 2 (3 / 5) 1 ∧
    SatisfiesGGPDE (1 / 100) (1 / 10) 2 (3 / 5) (1 / 100) 1 (1 / 1000)
      (fun _ _ _ ↦ (steadyStateP3Plus (1 / 100) 2 (3 / 5) 1).1)
      (fun _ _ _ ↦ (steadyStateP3Plus (1 / 100) 2 (3 / 5) 1).2.1)
      (fun _ _ _ ↦ (steadyStateP3Plus (1 / 100) 2 (3 / 5) 1).2.2) ∧
    vPlusBranch (1 / 100) (3 / 5) 1 (vEquilPlus (1 / 100) (3 / 5) 1) ≠
      vEquilPlus (1 / 100) (3 / 5) 1 ∧
    ¬ (steadyLinearMatrix (1 / 100) (1 / 10) 2 (3 / 5) (1 / 100) 1 (1 / 1000)
        (1 - 2 * vEquilPlus (1 / 100) (3 / 5) 1)
        (vEquilPlus (1 / 100) (3 / 5) 1) (vEquilPlus (1 / 100) (3 / 5) 1)
        0 0).IsHurwitzStable := by
  obtain ⟨hdisc, hvm, hvm_vp, hvp1, _, hvp_hi, hGv, hne⟩ := erratum1_steady_witness_props
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, hdisc, hvm, hvm_vp, hvp1,
    show (0 : ℝ) < 1 + 1 / 10 - (1 - 2 * vEquilPlus (1 / 100) (3 / 5) 1) by linarith,
    by rw [isBenignParams_iff]; linarith, ?_, hne, ?_⟩
  · rw [const_satisfiesGGPDE_iff, eq_steadyState_iff one_ne_zero (by norm_num) _ _ _]
    exact Or.inr (Or.inr ⟨hdisc.le, Or.inl rfl⟩)
  · rw [steadyLinearMatrix_isHurwitzStable_iff, steadyReducedBlock_isHurwitzStable_iff]
    rintro ⟨_, htr, _⟩; simp only [sq, add_zero, mul_zero, zero_add] at htr; linarith

end Erratum1

/-! ### 2. Erratum 2: Wrong Factor `1/ρ` Instead of `ρ` in `c₁(w)` and `c₀(w)` -/

section Erratum2

/-- Literal layer wave-speed formula printed in Section 2.1 (`main.tex:331, 354`),
with `2 * D / ρ` inside the square root in place of `2 * ρ * D`. -/
noncomputable def paperFastFrontSpeed (a δ₂ ρ D w : ℝ) : ℝ :=
  Real.sqrt (2 * D / ρ) * (vPlusBranch a δ₂ ρ w / 2 - vMinusBranch a δ₂ ρ w)

theorem paperFastFrontSpeed_def (a δ₂ ρ D : ℝ) : paperFastFrontSpeed a δ₂ ρ D =
    fun w ↦ Real.sqrt (2 * D / ρ) * (vPlusBranch a δ₂ ρ w / 2 - vMinusBranch a δ₂ ρ w) := rfl

@[simp, grind =]
theorem paperFastFrontSpeed_apply (a δ₂ ρ D w : ℝ) : paperFastFrontSpeed a δ₂ ρ D w =
    Real.sqrt (2 * D / ρ) * (vPlusBranch a δ₂ ρ w / 2 - vMinusBranch a δ₂ ρ w) := rfl

/-- Uniqueness of the wave speed `c` for which `fastFrontProfile` solves `SatisfiesPlanarVQODE`
with *any* companion profile `q`. -/
theorem planarVQODE_speed_unique {a δ₂ ρ D c w : ℝ} {q : ℝ → ℝ}
    (hρ : 0 < ρ) (hD : 0 < D) (hdisc : 0 ≤ layerDisc a δ₂ ρ w) (hV : 0 < vPlusBranch a δ₂ ρ w)
    (hq : SatisfiesPlanarVQODE a δ₂ ρ D c w (fastFrontProfile a δ₂ ρ D w) q) :
    c = fastFrontSpeed a δ₂ ρ D w := by
  set v := fastFrontProfile a δ₂ ρ D w; set c₀ := fastFrontSpeed a δ₂ ρ D w
  set q₀ := fastFrontQ a δ₂ ρ D w
  have hq₀ := fastFront_satisfiesPlanarVQODE (a := a) (δ₂ := δ₂) (w := w) hρ hD hdisc
  rw [satisfiesPlanarVQODE_iff] at hq hq₀
  obtain ⟨hv_diff, hq_diff, hq_eq⟩ := hq; obtain ⟨_, hq₀_diff, hq₀_eq⟩ := hq₀
  have hdiff_fn : (fun ξ ↦ q ξ - q₀ ξ) = fun ξ ↦ (c₀ - c) * v ξ := funext fun ξ ↦ by
    have h1 := (hq_eq ξ).1; have h2 := (hq₀_eq ξ).1; field_simp [hD.ne'] at h1 h2; linarith
  have hd1 : HasDerivAt (fun ξ ↦ q ξ - q₀ ξ) 0 0 := by
    have hd := (hq_diff 0).hasDerivAt.sub (hq₀_diff 0).hasDerivAt
    rwa [show deriv q 0 - deriv q₀ 0 = 0 by rw [(hq_eq 0).2, (hq₀_eq 0).2, sub_self]] at hd
  rw [hdiff_fn] at hd1
  have hmul := ((hv_diff 0).hasDerivAt.const_mul (c₀ - c)).unique hd1
  linarith [(mul_eq_zero.mp hmul).resolve_right (deriv_fastFrontProfile_pos hρ hD hV 0).ne']

/-- Whenever `ρ ≠ 1` and `v⁺(w) / 2 ≠ v⁻(w)`, `paperFastFrontSpeed ≠ fastFrontSpeed`. -/
theorem paperFastFrontSpeed_ne_fastFrontSpeed {a δ₂ ρ D w : ℝ}
    (hD : 0 < D) (hρ : 0 < ρ) (hρ1 : ρ ≠ 1)
    (hgap : vPlusBranch a δ₂ ρ w / 2 ≠ vMinusBranch a δ₂ ρ w) :
    paperFastFrontSpeed a δ₂ ρ D w ≠ fastFrontSpeed a δ₂ ρ D w := by
  have hsqrt : Real.sqrt (2 * ρ * D) = ρ * Real.sqrt (2 * D / ρ) :=
    (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      (by rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp [hρ.ne'])
  intro heq; simp only [paperFastFrontSpeed_apply, fastFrontSpeed_apply, hsqrt] at heq
  have h1 : 1 * Real.sqrt (2 * D / ρ) = ρ * Real.sqrt (2 * D / ρ) := by
    linarith [mul_right_cancel₀ (sub_ne_zero.mpr hgap) heq]
  exact hρ1 (mul_right_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne' h1).symm

/-- No `q` makes `(fastFrontProfile, q)` solve `SatisfiesPlanarVQODE` at `paperFastFrontSpeed`. -/
theorem not_satisfiesPlanarVQODE_paperFastFrontSpeed {a δ₂ ρ D w : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≠ 1) (hD : 0 < D) (hdisc : 0 ≤ layerDisc a δ₂ ρ w)
    (hV : 0 < vPlusBranch a δ₂ ρ w)
    (hgap : vPlusBranch a δ₂ ρ w / 2 ≠ vMinusBranch a δ₂ ρ w) (q : ℝ → ℝ) :
    ¬ SatisfiesPlanarVQODE a δ₂ ρ D (paperFastFrontSpeed a δ₂ ρ D w) w
      (fastFrontProfile a δ₂ ρ D w) q :=
  fun hq ↦ paperFastFrontSpeed_ne_fastFrontSpeed hD hρ hρ1 hgap
    (planarVQODE_speed_unique hρ hD hdisc hV hq)

/-- Concrete standing-parameter counterexample at
`(a, κ, δ₁, δ₂, ρ, w) = (1/4, 1/10, 1/2, 0, 2, 0)` for `c₁(w)` (`D = 1/10`) and
`c₀(w)` (`D = 1 + 1/10`), paired with `fastFront_satisfiesPlanarVQODE`. -/
theorem paperFastFrontSpeed_counterexample :
    (0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 1) ∧ (0 < (1 / 10 : ℝ) ∧ (1 / 10 : ℝ) < 1) ∧
    ((0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 / 2) ∧ (0 : ℝ) < 2 ∧
    0 < steadyDisc (1 / 4) 0 2 ∧ 0 < layerDisc (1 / 4) 0 2 0 ∧
    (paperFastFrontSpeed (1 / 4) 0 2 (1 / 10) 0 ≠ fastFrontSpeed (1 / 4) 0 2 (1 / 10) 0) ∧
    (∀ q : ℝ → ℝ, ¬ SatisfiesPlanarVQODE (1 / 4) 0 2 (1 / 10)
      (paperFastFrontSpeed (1 / 4) 0 2 (1 / 10) 0) 0
      (fastFrontProfile (1 / 4) 0 2 (1 / 10) 0) q) ∧
    SatisfiesPlanarVQODE (1 / 4) 0 2 (1 / 10) (fastFrontSpeed (1 / 4) 0 2 (1 / 10) 0) 0
      (fastFrontProfile (1 / 4) 0 2 (1 / 10) 0) (fastFrontQ (1 / 4) 0 2 (1 / 10) 0) ∧
    (paperFastFrontSpeed (1 / 4) 0 2 (1 + 1 / 10) 0 ≠
      fastFrontSpeed (1 / 4) 0 2 (1 + 1 / 10) 0) ∧
    (∀ q : ℝ → ℝ, ¬ SatisfiesPlanarVQODE (1 / 4) 0 2 (1 + 1 / 10)
      (paperFastFrontSpeed (1 / 4) 0 2 (1 + 1 / 10) 0) 0
      (fastFrontProfile (1 / 4) 0 2 (1 + 1 / 10) 0) q) ∧
    SatisfiesPlanarVQODE (1 / 4) 0 2 (1 + 1 / 10) (fastFrontSpeed (1 / 4) 0 2 (1 + 1 / 10) 0) 0
      (fastFrontProfile (1 / 4) 0 2 (1 + 1 / 10) 0) (fastFrontQ (1 / 4) 0 2 (1 + 1 / 10) 0) := by
  have hld : 0 < layerDisc (1 / 4) 0 2 0 := by simp [layerDisc_apply]; norm_num
  have hvp : vPlusBranch (1 / 4) 0 2 0 = 1 := vPlusBranch_zero_acid (by norm_num) (mul_zero 0)
  have hgap : vPlusBranch (1 / 4) 0 2 0 / 2 ≠ vMinusBranch (1 / 4) 0 2 0 := by
    rw [hvp, vMinusBranch_zero_acid (by norm_num) (mul_zero 0)]; norm_num
  have hvp_pos : 0 < vPlusBranch (1 / 4) 0 2 0 := by rw [hvp]; norm_num
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨le_rfl, by norm_num⟩,
    by norm_num, by simp [steadyDisc_apply]; norm_num, hld,
    paperFastFrontSpeed_ne_fastFrontSpeed (by norm_num) (by norm_num) (by norm_num) hgap,
    not_satisfiesPlanarVQODE_paperFastFrontSpeed (by norm_num) (by norm_num) (by norm_num) hld.le
      hvp_pos hgap,
    fastFront_satisfiesPlanarVQODE (by norm_num) (by norm_num) hld.le,
    paperFastFrontSpeed_ne_fastFrontSpeed (by norm_num) (by norm_num) (by norm_num) hgap,
    not_satisfiesPlanarVQODE_paperFastFrontSpeed (by norm_num) (by norm_num) (by norm_num) hld.le
      hvp_pos hgap,
    fastFront_satisfiesPlanarVQODE (by norm_num) (by norm_num) hld.le⟩

end Erratum2

/-! ### 3. Erratum 3: Sign & Algebraic Typos in `\eqref{eq:fast}`, Remark 2.1, and `J` -/

section Erratum3

/-- Literal equilibrium `p₃⁺` (`main.tex:205`) with `+c V⁺` instead of `-c V⁺`. -/
noncomputable def paperFastEqP3Plus (a δ₁ δ₂ ρ c : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (1 - δ₁ * vEquilPlus a δ₂ ρ, vEquilPlus a δ₂ ρ, c * vEquilPlus a δ₂ ρ, vEquilPlus a δ₂ ρ, 0)

/-- Literal equilibrium `p₄⁺` (`main.tex:205`) with `+c V⁺` instead of `-c V⁺`. -/
noncomputable def paperFastEqP4Plus (a δ₂ ρ c : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (0, vEquilPlus a δ₂ ρ, c * vEquilPlus a δ₂ ρ, vEquilPlus a δ₂ ρ, 0)

@[simp, grind =]
theorem paperFastEqP3Plus_apply (a δ₁ δ₂ ρ c : ℝ) : paperFastEqP3Plus a δ₁ δ₂ ρ c =
    (1 - δ₁ * vEquilPlus a δ₂ ρ, vEquilPlus a δ₂ ρ,
      c * vEquilPlus a δ₂ ρ, vEquilPlus a δ₂ ρ, 0) := rfl

@[simp, grind =]
theorem paperFastEqP4Plus_apply (a δ₂ ρ c : ℝ) : paperFastEqP4Plus a δ₂ ρ c =
    (0, vEquilPlus a δ₂ ρ, c * vEquilPlus a δ₂ ρ, vEquilPlus a δ₂ ρ, 0) := rfl

theorem paperFastEqP3Plus_not_equilibrium {a κ δ₁ δ₂ δ₃ ρ ε c : ℝ} (ν : ℤ)
    (hε : ε ≠ 0) (hc : c ≠ 0) (hV : 0 < vEquilPlus a δ₂ ρ)
    (hreg : 1 + κ - (1 - δ₁ * vEquilPlus a δ₂ ρ) ≠ 0) :
    (fastSlowVectorField a κ δ₁ δ₂ δ₃ ρ ε ν c (paperFastEqP3Plus a δ₁ δ₂ ρ c)).2.1 =
      2 * ε ^ ν * c * vEquilPlus a δ₂ ρ / (1 + κ - (1 - δ₁ * vEquilPlus a δ₂ ρ)) ∧
    fastSlowVectorField a κ δ₁ δ₂ δ₃ ρ ε ν c (paperFastEqP3Plus a δ₁ δ₂ ρ c) ≠ 0 := by
  have hc2 : (fastSlowVectorField a κ δ₁ δ₂ δ₃ ρ ε ν c (paperFastEqP3Plus a δ₁ δ₂ ρ c)).2.1 =
      2 * ε ^ ν * c * vEquilPlus a δ₂ ρ / (1 + κ - (1 - δ₁ * vEquilPlus a δ₂ ρ)) := by
    simp only [paperFastEqP3Plus_apply, fastSlowVectorField_apply]; ring
  exact ⟨hc2, fun h0 ↦ div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (zpow_ne_zero ν hε)) hc) hV.ne') hreg (by rw [← hc2, h0]; rfl)⟩

theorem paperFastEqP4Plus_not_equilibrium {a κ δ₁ δ₂ δ₃ ρ ε c : ℝ} (ν : ℤ)
    (hε : ε ≠ 0) (hc : c ≠ 0) (hV : 0 < vEquilPlus a δ₂ ρ) (hreg : 1 + κ ≠ 0) :
    (fastSlowVectorField a κ δ₁ δ₂ δ₃ ρ ε ν c (paperFastEqP4Plus a δ₂ ρ c)).2.1 =
      2 * ε ^ ν * c * vEquilPlus a δ₂ ρ / (1 + κ) ∧
    fastSlowVectorField a κ δ₁ δ₂ δ₃ ρ ε ν c (paperFastEqP4Plus a δ₂ ρ c) ≠ 0 := by
  have hc2 : (fastSlowVectorField a κ δ₁ δ₂ δ₃ ρ ε ν c (paperFastEqP4Plus a δ₂ ρ c)).2.1 =
      2 * ε ^ ν * c * vEquilPlus a δ₂ ρ / (1 + κ) := by
    simp only [paperFastEqP4Plus_apply, fastSlowVectorField_apply, sub_zero]; ring
  exact ⟨hc2, fun h0 ↦ div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (zpow_ne_zero ν hε)) hc) hV.ne') hreg (by rw [← hc2, h0]; rfl)⟩

/-- Concrete standing-parameter counterexample for `\eqref{eq:fast}` fixed points at
`(a, κ, δ₁, δ₂, δ₃, ρ, ε, c) = (1/4, 1/10, 1/2, 0, 70, 1, 1/100, 1)` and any `ν : ℤ`. -/
theorem paperFastEq_counterexample (ν : ℤ) :
    (0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 1) ∧ (0 < (1 / 10 : ℝ) ∧ (1 / 10 : ℝ) < 1) ∧
    (0 < (1 / 100 : ℝ) ∧ (1 / 100 : ℝ) < 1 / 10) ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 70 ∧
    ((0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 / 2) ∧ 0 < steadyDisc (1 / 4) 0 1 ∧
    fastSlowVectorField (1 / 4) (1 / 10) (1 / 2) 0 70 1 (1 / 100) ν 1
      (paperFastEqP3Plus (1 / 4) (1 / 2) 0 1 1) ≠ 0 ∧
    fastSlowVectorField (1 / 4) (1 / 10) (1 / 2) 0 70 1 (1 / 100) ν 1
      (paperFastEqP4Plus (1 / 4) 0 1 1) ≠ 0 ∧
    fastSlowVectorField (1 / 4) (1 / 10) (1 / 2) 0 70 1 (1 / 100) ν 1
      (fastEqP3Plus (1 / 4) (1 / 2) 0 1 1) = 0 ∧
    fastSlowVectorField (1 / 4) (1 / 10) (1 / 2) 0 70 1 (1 / 100) ν 1
      (fastEqP4Plus (1 / 4) 0 1 1) = 0 := by
  have hsdisc : 0 < steadyDisc (1 / 4) 0 1 := by simp [steadyDisc_apply]; norm_num
  have hvp : vEquilPlus (1 / 4) 0 1 = 1 := vEquilPlus_zero_acid (by norm_num) one_pos
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, ⟨le_rfl, by norm_num⟩, hsdisc,
    (paperFastEqP3Plus_not_equilibrium ν (by norm_num) one_ne_zero (by rw [hvp]; norm_num)
      (by rw [hvp]; norm_num)).2,
    (paperFastEqP4Plus_not_equilibrium ν (by norm_num) one_ne_zero (by rw [hvp]; norm_num)
      (by norm_num)).2,
    fastSlowVectorField_fastEqP3Plus ν 1 one_ne_zero hsdisc.le,
    fastSlowVectorField_fastEqP4Plus ν 1 one_ne_zero hsdisc.le⟩

/-- Literal rescaled fast-front system from Remark 2.1 (`main.tex:266–272`), carrying an
extraneous `ε²` on `δ₂ v w`. -/
def paperFastFrontRescaledODE (a δ₁ δ₂ δ₃ ρ ε c : ℝ) (u v q w p : ℝ → ℝ) : Prop :=
  Differentiable ℝ u ∧ Differentiable ℝ v ∧ Differentiable ℝ q ∧
  Differentiable ℝ w ∧ Differentiable ℝ p ∧ ∀ ξbar : ℝ,
    deriv u ξbar = (u ξbar / c) * (1 - u ξbar - δ₁ * w ξbar) ∧ deriv q ξbar =
      -ρ * v ξbar * (1 - v ξbar) * (v ξbar - a) + ε ^ 2 * δ₂ * v ξbar * w ξbar ∧
    deriv w ξbar = p ξbar ∧ deriv p ξbar = c * p ξbar - δ₃ * (v ξbar - w ξbar)

theorem paperFastFrontRescaledODE_iff (a δ₁ δ₂ δ₃ ρ ε c : ℝ) (u v q w p : ℝ → ℝ) :
    paperFastFrontRescaledODE a δ₁ δ₂ δ₃ ρ ε c u v q w p ↔
      Differentiable ℝ u ∧ Differentiable ℝ v ∧ Differentiable ℝ q ∧
      Differentiable ℝ w ∧ Differentiable ℝ p ∧ ∀ ξbar : ℝ,
        deriv u ξbar = (u ξbar / c) * (1 - u ξbar - δ₁ * w ξbar) ∧ deriv q ξbar =
          -ρ * v ξbar * (1 - v ξbar) * (v ξbar - a) + ε ^ 2 * δ₂ * v ξbar * w ξbar ∧
        deriv w ξbar = p ξbar ∧ deriv p ξbar = c * p ξbar - δ₃ * (v ξbar - w ξbar) := Iff.rfl

/-- Any rescaled solution of `SatisfiesFastSlowSystem` with `ν = -1` solves
`SatisfiesFastFrontRescaled` and fails `paperFastFrontRescaledODE` wherever `δ₂, v, w ≠ 0` and
`0 < ε ≠ 1`. -/
theorem not_paperFastFrontRescaledODE_of_fastSlow {a κ δ₁ δ₂ δ₃ ρ ε c : ℝ}
    {u v q w p : ℝ → ℝ} (hε : 0 < ε) (hε1 : ε ≠ 1) (hδ₂ : δ₂ ≠ 0) (ξ₀ : ℝ)
    (hv0 : v ξ₀ ≠ 0) (hw0 : w ξ₀ ≠ 0)
    (hFS : SatisfiesFastSlowSystem a κ δ₁ δ₂ δ₃ ρ ε (-1) c
      (fun ξ ↦ u (ε * ξ)) (fun ξ ↦ v (ε * ξ)) (fun ξ ↦ q (ε * ξ))
      (fun ξ ↦ w (ε * ξ)) (fun ξ ↦ p (ε * ξ))) :
    SatisfiesFastFrontRescaled a κ δ₁ δ₂ δ₃ ρ ε c u v q w p ∧
      ¬ paperFastFrontRescaledODE a δ₁ δ₂ δ₃ ρ ε c u v q w p := by
  have hres := (satisfiesFastSlowSystem_negOne_iff_rescaled hε).mp hFS
  refine ⟨hres, fun hpaper ↦ ?_⟩
  rw [satisfiesFastFrontRescaled_iff] at hres; rw [paperFastFrontRescaledODE_iff] at hpaper
  have h1 := (hres.2.2.2.2.2 ξ₀).2.2.1; have h2 := (hpaper.2.2.2.2.2 ξ₀).2.1
  have hdiff : (1 - ε ^ 2) * δ₂ * v ξ₀ * w ξ₀ = 0 := by linarith
  have h1e : (1 : ℝ) - ε ^ 2 ≠ 0 := fun h ↦ hε1 ((sq_eq_sq₀ hε.le zero_le_one).mp (by linarith))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1e hδ₂) hv0) hw0 (by simpa [mul_assoc] using hdiff)

private lemma steadyDisc_quarter_tenth :
    0 < steadyDisc (1 / 4) (1 / 10) 1 ∧ 0 < vEquilPlus (1 / 4) (1 / 10) 1 := by
  have hthr : (1 / 10 : ℝ) < 1 * (1 - Real.sqrt (1 / 4)) ^ 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  exact ⟨steadyDisc_pos_of_lt (by norm_num) one_pos hthr,
    vEquilPlus_pos (by norm_num) one_pos hthr.le⟩

/-- Concrete standing-parameter counterexample for Remark 2.1 at
`(a, κ, δ₁, δ₂, δ₃, ρ, ε, c) = (1/4, 1/10, 1/2, 1/10, 70, 1, 1/100, 1)`: exhibits an exact global
rescaled solution (`fastEqP4Plus`) and the general `(v, w) = (1/2, 1/2)` mismatch. -/
theorem paperRemark21_counterexample :
    (0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 1) ∧ (0 < (1 / 10 : ℝ) ∧ (1 / 10 : ℝ) < 1) ∧
    (0 < (1 / 100 : ℝ) ∧ (1 / 100 : ℝ) < 1 / 10) ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 70 ∧
    ((0 : ℝ) ≤ 1 / 10 ∧ (1 / 10 : ℝ) < 1 / 2) ∧ 0 < steadyDisc (1 / 4) (1 / 10) 1 ∧
    (let V := vEquilPlus (1 / 4) (1 / 10) 1
     SatisfiesFastSlowSystem (1 / 4) (1 / 10) (1 / 2) (1 / 10) 70 1 (1 / 100) (-1) 1
       (fun _ ↦ 0) (fun _ ↦ V) (fun _ ↦ -V) (fun _ ↦ V) (fun _ ↦ 0) ∧
     SatisfiesFastFrontRescaled (1 / 4) (1 / 10) (1 / 2) (1 / 10) 70 1 (1 / 100) 1
       (fun _ ↦ 0) (fun _ ↦ V) (fun _ ↦ -V) (fun _ ↦ V) (fun _ ↦ 0) ∧
     ¬ paperFastFrontRescaledODE (1 / 4) (1 / 2) (1 / 10) 70 1 (1 / 100) 1
       (fun _ ↦ 0) (fun _ ↦ V) (fun _ ↦ -V) (fun _ ↦ V) (fun _ ↦ 0)) ∧
    (∀ u v q w p : ℝ → ℝ, v 0 = 1 / 2 → w 0 = 1 / 2 →
      SatisfiesFastSlowSystem (1 / 4) (1 / 10) (1 / 2) (1 / 10) 70 1 (1 / 100) (-1) 1
        (fun ξ ↦ u ((1 / 100) * ξ)) (fun ξ ↦ v ((1 / 100) * ξ))
        (fun ξ ↦ q ((1 / 100) * ξ)) (fun ξ ↦ w ((1 / 100) * ξ))
        (fun ξ ↦ p ((1 / 100) * ξ)) →
      ¬ paperFastFrontRescaledODE (1 / 4) (1 / 2) (1 / 10) 70 1 (1 / 100) 1 u v q w p) := by
  obtain ⟨hsdisc, hvp_pos⟩ := steadyDisc_quarter_tenth
  have hG := reactionG_vEquilPlus_eq_zero (a := 1 / 4) (δ₂ := 1 / 10) one_ne_zero hsdisc.le
  simp only [reactionG_apply] at hG
  have hFS : SatisfiesFastSlowSystem (1 / 4) (1 / 10) (1 / 2) (1 / 10) 70 1 (1 / 100) (-1) 1
      (fun _ ↦ 0) (fun _ ↦ vEquilPlus (1 / 4) (1 / 10) 1)
      (fun _ ↦ -vEquilPlus (1 / 4) (1 / 10) 1) (fun _ ↦ vEquilPlus (1 / 4) (1 / 10) 1)
      (fun _ ↦ 0) := by
    rw [satisfiesFastSlowSystem_iff]
    exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop, fun _ ↦
      ⟨by simp, by simp, by simp only [deriv_const']; linarith, by simp, by simp⟩⟩
  have hconst := not_paperFastFrontRescaledODE_of_fastSlow (ε := 1 / 100) (δ₂ := 1 / 10)
    (u := fun _ ↦ 0) (v := fun _ ↦ _) (q := fun _ ↦ _) (w := fun _ ↦ _) (p := fun _ ↦ _)
    (by norm_num) (by norm_num) (by norm_num) 0 hvp_pos.ne' hvp_pos.ne' hFS
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, hsdisc, ⟨hFS, hconst.1, hconst.2⟩,
    fun u v q w p hv0 hw0 hsol ↦ (not_paperFastFrontRescaledODE_of_fastSlow (by norm_num)
      (by norm_num) (by norm_num) 0 (by rw [hv0]; norm_num) (by rw [hw0]; norm_num) hsol).2⟩

/-- Literal `3 × 3` layer Jacobian (`main.tex:314`), omitting `(1 +)` in the `(2, 1)` entry. -/
noncomputable def paperLayerJacobian (a κ δ₁ δ₂ ρ c w u v q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (1 - 2 * u - δ₁ * w) / c | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => (q + c * v) / (1 + κ - u) ^ 2 | 1, 1 => c / (1 + κ - u) | 1, 2 => 1 / (1 + κ - u)
    | 2, 0 => 0 | 2, 1 => ρ * (3 * v ^ 2 - 2 * a * v + a) + δ₂ * w | 2, 2 => 0

@[simp, grind =]
theorem paperLayerJacobian_apply (a κ δ₁ δ₂ ρ c w u v q : ℝ) (i j : Fin 3) :
    paperLayerJacobian a κ δ₁ δ₂ ρ c w u v q i j = (match i, j with
      | 0, 0 => (1 - 2 * u - δ₁ * w) / c | 0, 1 => 0 | 0, 2 => 0
      | 1, 0 => (q + c * v) / (1 + κ - u) ^ 2 | 1, 1 => c / (1 + κ - u) | 1, 2 => 1 / (1 + κ - u)
      | 2, 0 => 0 | 2, 1 => ρ * (3 * v ^ 2 - 2 * a * v + a) + δ₂ * w | 2, 2 => 0) := rfl

/-- Literal fold polynomial `ρ (3 v² - 2 a v + a) + δ₂ w` printed in `main.tex:317`. -/
def paperFoldPoly (a δ₂ ρ w v : ℝ) : ℝ := ρ * (3 * v ^ 2 - 2 * a * v + a) + δ₂ * w

@[simp, grind =]
theorem paperFoldPoly_apply (a δ₂ ρ w v : ℝ) :
    paperFoldPoly a δ₂ ρ w v = ρ * (3 * v ^ 2 - 2 * a * v + a) + δ₂ * w := rfl

theorem paperLayerJacobian_ne_fderiv {a κ δ₁ δ₂ ρ c w u v q : ℝ}
    (hreg : 1 + κ - u ≠ 0) (hρ : ρ ≠ 0) (hv : v ≠ 0) :
    (fderiv ℝ (layerVectorField a κ δ₁ δ₂ ρ c w) (u, v, q) (0, 1, 0)).2.2 =
      layerJacobian a κ δ₁ δ₂ ρ c w u v q 2 1 ∧
    paperLayerJacobian a κ δ₁ δ₂ ρ c w u v q 2 1 =
      layerJacobian a κ δ₁ δ₂ ρ c w u v q 2 1 + 2 * ρ * v ∧
    paperLayerJacobian a κ δ₁ δ₂ ρ c w u v q 2 1 ≠
      (fderiv ℝ (layerVectorField a κ δ₁ δ₂ ρ c w) (u, v, q) (0, 1, 0)).2.2 := by
  have htrue : (fderiv ℝ (layerVectorField a κ δ₁ δ₂ ρ c w) (u, v, q) (0, 1, 0)).2.2 =
      layerJacobian a κ δ₁ δ₂ ρ c w u v q 2 1 := by
    rw [(hasFDerivAt_layerVectorField (a := a) (κ := κ) (δ₁ := δ₁) (δ₂ := δ₂)
      (ρ := ρ) (c := c) (w := w) (u := u) (v := v) (q := q) hreg).fderiv]
    have h2 := congrFun (layerJacobianCLM_mulVec a κ δ₁ δ₂ ρ c w u v q 0 1 0) 2
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h2; simpa using h2
  have hdiff : paperLayerJacobian a κ δ₁ δ₂ ρ c w u v q 2 1 =
      layerJacobian a κ δ₁ δ₂ ρ c w u v q 2 1 + 2 * ρ * v := by
    change ρ * (3 * v ^ 2 - 2 * a * v + a) + δ₂ * w =
      (ρ * (3 * v ^ 2 - 2 * (1 + a) * v + a) + δ₂ * w) + 2 * ρ * v; ring
  exact ⟨htrue, hdiff, fun heq ↦ mul_ne_zero (mul_ne_zero two_ne_zero hρ) hv (by linarith)⟩

/-- At `w = ρ (1 - a)² / (4 δ₂)`, `v = (1 + a) / 2`, the true `(2, 1)` Jacobian entry vanishes
whereas `paperFoldPoly` evaluates to `ρ * (1 + a) ≠ 0`. -/
theorem paperFoldPoly_ne_zero {a κ δ₁ δ₂ ρ c u q : ℝ} (ha : -1 < a) (hρ : 0 < ρ)
    (hδ₂ : δ₂ ≠ 0) :
    let w := ρ * (1 - a) ^ 2 / (4 * δ₂)
    let v := (1 + a) / 2
    layerDisc a δ₂ ρ w = 0 ∧ vPlusBranch a δ₂ ρ w = v ∧ vMinusBranch a δ₂ ρ w = v ∧
      layerJacobian a κ δ₁ δ₂ ρ c w u v q 2 1 = 0 ∧
      paperFoldPoly a δ₂ ρ w v = ρ * (1 + a) ∧ paperFoldPoly a δ₂ ρ w v ≠ 0 := by
  intro w v
  have hdisc : layerDisc a δ₂ ρ w = 0 := by
    simp only [layerDisc_apply, w]; field_simp [hρ.ne', hδ₂]; ring
  have hpoly : paperFoldPoly a δ₂ ρ w v = ρ * (1 + a) := by
    simp only [paperFoldPoly_apply, w, v]; field_simp [hδ₂]; ring
  exact ⟨hdisc, by rw [vPlusBranch_apply, hdisc, Real.sqrt_zero, add_zero],
    by rw [vMinusBranch_apply, hdisc, Real.sqrt_zero, sub_zero],
    by change ρ * (3 * v ^ 2 - 2 * (1 + a) * v + a) + δ₂ * w = 0
       dsimp only [w, v]; field_simp [hδ₂]; ring,
    hpoly, by rw [hpoly]; exact mul_ne_zero hρ.ne' (by linarith)⟩

/-- Concrete standing-parameter counterexample for the layer Jacobian and fold polynomial at
`(a, κ, δ₁, δ₂, δ₃, ρ, ε) = (1/4, 1/10, 1/2, 1/10, 70, 1, 1/100)`, `w = 45/32`, `v = 5/8`. -/
theorem paperLayerJacobian_fold_counterexample :
    (0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 1) ∧ (0 < (1 / 10 : ℝ) ∧ (1 / 10 : ℝ) < 1) ∧
    (0 < (1 / 100 : ℝ) ∧ (1 / 100 : ℝ) < 1 / 10) ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 70 ∧
    ((0 : ℝ) ≤ 1 / 10 ∧ (1 / 10 : ℝ) < 1 / 2) ∧ 0 < steadyDisc (1 / 4) (1 / 10) 1 ∧
    layerDisc (1 / 4) (1 / 10) 1 (45 / 32) = 0 ∧
    paperLayerJacobian (1 / 4) (1 / 10) (1 / 2) (1 / 10) 1 1 (45 / 32) 0 (5 / 8) 0 2 1 ≠
      (fderiv ℝ (layerVectorField (1 / 4) (1 / 10) (1 / 2) (1 / 10) 1 1 (45 / 32))
        (0, 5 / 8, 0) (0, 1, 0)).2.2 ∧
    layerJacobian (1 / 4) (1 / 10) (1 / 2) (1 / 10) 1 1 (45 / 32) 0 (5 / 8) 0 2 1 = 0 ∧
    paperFoldPoly (1 / 4) (1 / 10) 1 (45 / 32) (5 / 8) = 5 / 4 ∧
    paperFoldPoly (1 / 4) (1 / 10) 1 (45 / 32) (5 / 8) ≠ 0 := by
  have hfold := paperFoldPoly_ne_zero (a := 1 / 4) (κ := 1 / 10) (δ₁ := 1 / 2) (δ₂ := 1 / 10)
    (ρ := 1) (c := 1) (u := 0) (q := 0) (by norm_num) one_pos (by norm_num)
  rw [show (1 : ℝ) * (1 - 1 / 4) ^ 2 / (4 * (1 / 10)) = 45 / 32 by norm_num,
    show (1 + (1 / 4 : ℝ)) / 2 = 5 / 8 by norm_num] at hfold
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, steadyDisc_quarter_tenth.1, hfold.1,
    (paperLayerJacobian_ne_fderiv (by norm_num) one_ne_zero (by norm_num)).2.2,
    hfold.2.2.2.1, by linarith [hfold.2.2.2.2.1], hfold.2.2.2.2.2⟩

end Erratum3

/-! ### 4. Erratum 4: Unstated `0 < c_*` Assumption in `\bar{u}_*(ξ)` -/

section Erratum4

/-- Integrand of `\bar{u}_*(ξ)` in Section 3.2 (`main.tex:849, 940, 948`) for the no-gap case
`u_* = 1 - δ₁ w`, where `c_* = fastFrontSpeed a δ₂ ρ D w`. -/
noncomputable def paperUBarIntegrand (a δ₁ δ₂ ρ D w ξ s : ℝ) : ℝ :=
  Real.exp (-((1 - 2 * (1 - δ₁ * w) - δ₁ * w) / fastFrontSpeed a δ₂ ρ D w) * (ξ - s)) *
    deriv (fastFrontProfile a δ₂ ρ D w) s *
    deriv (fun t ↦ deriv (fastFrontProfile a δ₂ ρ D w) t *
      Real.exp (-(fastFrontSpeed a δ₂ ρ D w / D) * t)) s

theorem paperUBarIntegrand_def (a δ₁ δ₂ ρ D w ξ : ℝ) : paperUBarIntegrand a δ₁ δ₂ ρ D w ξ =
    fun s ↦ Real.exp (-((1 - 2 * (1 - δ₁ * w) - δ₁ * w) / fastFrontSpeed a δ₂ ρ D w) * (ξ - s)) *
      deriv (fastFrontProfile a δ₂ ρ D w) s *
      deriv (fun t ↦ deriv (fastFrontProfile a δ₂ ρ D w) t *
        Real.exp (-(fastFrontSpeed a δ₂ ρ D w / D) * t)) s := rfl

@[simp, grind =]
theorem paperUBarIntegrand_apply (a δ₁ δ₂ ρ D w ξ s : ℝ) :
    paperUBarIntegrand a δ₁ δ₂ ρ D w ξ s =
      Real.exp (-((1 - 2 * (1 - δ₁ * w) - δ₁ * w) / fastFrontSpeed a δ₂ ρ D w) * (ξ - s)) *
        deriv (fastFrontProfile a δ₂ ρ D w) s *
        deriv (fun t ↦ deriv (fastFrontProfile a δ₂ ρ D w) t *
          Real.exp (-(fastFrontSpeed a δ₂ ρ D w / D) * t)) s := rfl

/-- Repaired `\bar{u}_*(ξ)` integral representation over `(-∞, ξ]` valid when `c_* < 0`. -/
noncomputable def repairedUBar (a δ₁ δ₂ ρ D w ξ : ℝ) : ℝ :=
  (-1 / fastFrontSpeed a δ₂ ρ D w) * ∫ s in Set.Iic ξ, paperUBarIntegrand a δ₁ δ₂ ρ D w ξ s

theorem repairedUBar_def (a δ₁ δ₂ ρ D w : ℝ) : repairedUBar a δ₁ δ₂ ρ D w = fun ξ ↦
    (-1 / fastFrontSpeed a δ₂ ρ D w) * ∫ s in Set.Iic ξ, paperUBarIntegrand a δ₁ δ₂ ρ D w ξ s :=
  rfl

@[simp, grind =]
theorem repairedUBar_apply (a δ₁ δ₂ ρ D w ξ : ℝ) : repairedUBar a δ₁ δ₂ ρ D w ξ =
    (-1 / fastFrontSpeed a δ₂ ρ D w) * ∫ s in Set.Iic ξ, paperUBarIntegrand a δ₁ δ₂ ρ D w ξ s :=
  rfl

private lemma fastFrontSpeed_div_D {a δ₂ ρ D w : ℝ} (hρ : 0 < ρ) (hD : 0 < D) :
    fastFrontSpeed a δ₂ ρ D w / D =
      2 * Real.sqrt (ρ / (2 * D)) * (vPlusBranch a δ₂ ρ w / 2 - vMinusBranch a δ₂ ρ w) := by
  have hsq : Real.sqrt (2 * ρ * D) / D = 2 * Real.sqrt (ρ / (2 * D)) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp
      (by rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp [hD.ne'])
  simp only [fastFrontSpeed_apply, mul_div_right_comm, hsq]

private lemma deriv_fastFrontProfile_mul_exp {a δ₂ ρ D w : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    (s : ℝ) :
    deriv (fun t ↦ deriv (fastFrontProfile a δ₂ ρ D w) t *
        Real.exp (-(fastFrontSpeed a δ₂ ρ D w / D) * t)) s =
      2 * Real.sqrt (ρ / (2 * D)) * (vMinusBranch a δ₂ ρ w - fastFrontProfile a δ₂ ρ D w s) *
        deriv (fastFrontProfile a δ₂ ρ D w) s *
        Real.exp (-(fastFrontSpeed a δ₂ ρ D w / D) * s) := by
  set V := vPlusBranch a δ₂ ρ w; set v := fastFrontProfile a δ₂ ρ D w
  set r := Real.sqrt (ρ / (2 * D)); set c := fastFrontSpeed a δ₂ ρ D w
  have hfn : (fun t ↦ deriv v t * Real.exp (-(c / D) * t)) =
      fun t ↦ r * v t * (V - v t) * Real.exp (-(c / D) * t) :=
    funext fun t ↦ by rw [deriv_fastFrontProfile]
  have hv : HasDerivAt v (deriv v s) s := by
    rw [deriv_fastFrontProfile]; exact hasDerivAt_fastFrontProfile a δ₂ ρ D w s
  have hp : HasDerivAt (fun t ↦ r * v t * (V - v t)) (r * deriv v s * (V - 2 * v s)) s :=
    ((hv.const_mul r).fun_mul ((hasDerivAt_const s V).fun_sub hv)).congr_deriv (by ring)
  have he : HasDerivAt (fun t ↦ Real.exp (-(c / D) * t))
      (-(c / D) * Real.exp (-(c / D) * s)) s := by
    simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-(c / D))).exp
  rw [hfn, (hp.fun_mul he).deriv, (deriv_fastFrontProfile a δ₂ ρ D w s).symm,
    fastFrontSpeed_div_D hρ hD]; ring

private lemma paperUBarIntegrand_factor (a δ₁ δ₂ ρ D w ξ s : ℝ) :
    paperUBarIntegrand a δ₁ δ₂ ρ D w ξ s =
      Real.exp (-((1 - 2 * (1 - δ₁ * w) - δ₁ * w) / fastFrontSpeed a δ₂ ρ D w * ξ)) *
        (Real.exp ((1 - 2 * (1 - δ₁ * w) - δ₁ * w) / fastFrontSpeed a δ₂ ρ D w * s) *
          (deriv (fastFrontProfile a δ₂ ρ D w) s *
            deriv (fun t ↦ deriv (fastFrontProfile a δ₂ ρ D w) t *
              Real.exp (-(fastFrontSpeed a δ₂ ρ D w / D) * t)) s)) := by
  simp only [paperUBarIntegrand_apply]; rw [← mul_assoc, ← Real.exp_add, ← mul_assoc]
  congr 3; ring

private lemma paperUBar_source_continuous {a δ₂ ρ D w : ℝ} (hρ : 0 < ρ) (hD : 0 < D) :
    Continuous fun s : ℝ ↦
      deriv (fastFrontProfile a δ₂ ρ D w) s *
        deriv (fun t ↦ deriv (fastFrontProfile a δ₂ ρ D w) t *
          Real.exp (-(fastFrontSpeed a δ₂ ρ D w / D) * t)) s := by
  have hcongr : (fun s : ℝ ↦ deriv (fastFrontProfile a δ₂ ρ D w) s *
      deriv (fun t ↦ deriv (fastFrontProfile a δ₂ ρ D w) t *
        Real.exp (-(fastFrontSpeed a δ₂ ρ D w / D) * t)) s) = fun s : ℝ ↦
      2 * Real.sqrt (ρ / (2 * D)) * (vMinusBranch a δ₂ ρ w - fastFrontProfile a δ₂ ρ D w s) *
        (Real.sqrt (ρ / (2 * D)) * fastFrontProfile a δ₂ ρ D w s *
          (vPlusBranch a δ₂ ρ w - fastFrontProfile a δ₂ ρ D w s)) ^ 2 *
        Real.exp (-(fastFrontSpeed a δ₂ ρ D w / D) * s) :=
    funext fun s ↦ by rw [deriv_fastFrontProfile_mul_exp hρ hD s, deriv_fastFrontProfile]; ring
  have hv := (contDiff_fastFrontProfile a δ₂ ρ D w (n := 1)).continuous; rw [hcongr]; fun_prop

private lemma paperUBar_source_norm_le {a δ₂ ρ D w : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    (hV : 0 < vPlusBranch a δ₂ ρ w) (hc : fastFrontSpeed a δ₂ ρ D w < 0) (s : ℝ) :
    ‖deriv (fastFrontProfile a δ₂ ρ D w) s *
      deriv (fun t ↦ deriv (fastFrontProfile a δ₂ ρ D w) t *
        Real.exp (-(fastFrontSpeed a δ₂ ρ D w / D) * t)) s‖ ≤
      2 * Real.sqrt (ρ / (2 * D)) * (|vMinusBranch a δ₂ ρ w| + vPlusBranch a δ₂ ρ w) *
        (Real.sqrt (ρ / (2 * D)) * vPlusBranch a δ₂ ρ w ^ 2) ^ 2 := by
  set V := vPlusBranch a δ₂ ρ w; set Vm := vMinusBranch a δ₂ ρ w
  set v := fastFrontProfile a δ₂ ρ D w; set r := Real.sqrt (ρ / (2 * D))
  set c := fastFrontSpeed a δ₂ ρ D w; have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hm := fastFrontProfile_mem_Ioo (a := a) (δ₂ := δ₂) (ρ := ρ) (D := D) (w := w) hV s
  have hdv_pos : 0 ≤ deriv v s := (deriv_fastFrontProfile_pos hρ hD hV s).le
  have hdv_le := deriv_fastFrontProfile_le_exp (a := a) (δ₂ := δ₂) (ρ := ρ) (D := D) (w := w) hV s
  have hexp_bound : deriv v s ^ 2 * Real.exp (-(c / D) * s) ≤ (r * V ^ 2) ^ 2 := by
    rcases le_total s 0 with hs | hs
    · have h1 : deriv v s ≤ r * V ^ 2 := hdv_le.trans (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
      exact (mul_le_mul (pow_le_pow_left₀ hdv_pos h1 2) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos (by linarith [div_nonpos_of_nonpos_of_nonneg hc.le hD.le])
          hs)) (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _)
    · rw [abs_of_nonneg hs] at hdv_le
      have hVm_le : Vm ≤ V := by
        simp only [Vm, V, vMinusBranch_apply, vPlusBranch_apply]
        linarith [Real.sqrt_nonneg (layerDisc a δ₂ ρ w)]
      calc deriv v s ^ 2 * Real.exp (-(c / D) * s)
          ≤ (r * V ^ 2 * Real.exp (-(V * r * s))) ^ 2 * Real.exp (-(c / D) * s) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hdv_pos hdv_le 2) (Real.exp_pos _).le
        _ = (r * V ^ 2) ^ 2 * Real.exp ((2 * Vm - 3 * V) * r * s) := by
            rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add,
              fastFrontSpeed_div_D hρ hD]
            congr 2; dsimp only [r, V, Vm]; ring
        _ ≤ (r * V ^ 2) ^ 2 := mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hr) hs))
  have hVm_abs : |Vm - v s| ≤ |Vm| + V :=
    (abs_sub Vm (v s)).trans (by rw [abs_of_pos hm.1]; linarith [hm.2])
  rw [deriv_fastFrontProfile_mul_exp hρ hD s, Real.norm_eq_abs,
    show deriv v s * (2 * r * (Vm - v s) * deriv v s * Real.exp (-(c / D) * s)) =
      2 * r * (Vm - v s) * (deriv v s ^ 2 * Real.exp (-(c / D) * s)) by ring,
    abs_mul, abs_mul, abs_mul, abs_of_nonneg two_pos.le, abs_of_nonneg hr,
    abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hVm_abs (by positivity)) hexp_bound
    (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (by positivity)

private lemma erratum4_fastFrontSpeed_val :
    fastFrontSpeed (3 / 5) 0 1 (7 / 20) (1 / 2) = -Real.sqrt (7 / 10) / 10 := by
  rw [fastFrontSpeed_apply, vPlusBranch_zero_acid (by norm_num) (zero_mul _),
    vMinusBranch_zero_acid (by norm_num) (zero_mul _),
    show (2 * 1 * (7 / 20 : ℝ)) = 7 / 10 by norm_num]; ring

private lemma erratum4_fastFrontSpeed_neg : fastFrontSpeed (3 / 5) 0 1 (7 / 20) (1 / 2) < 0 := by
  rw [erratum4_fastFrontSpeed_val]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by norm_num))) (by norm_num)

/-- Standing-parameter verification at `(a, κ, δ₁, δ₂, ρ, w_*) = (3/5, 1/10, 1/2, 0, 1, 1/2)`:
no-gap benign regime, `w_* = 1/2` satisfies `\eqref{eq:wstar_def}`, `D_* = 7/20 > 0`,
`F_u = -3/4`, and `c_* = fastFrontSpeed < 0`. -/
theorem erratum4_noGap_params_valid :
    (0 < (3 / 5 : ℝ) ∧ (3 / 5 : ℝ) < 1) ∧ (0 < (1 / 10 : ℝ) ∧ (1 / 10 : ℝ) < 1) ∧
    (0 : ℝ) < 1 ∧ ((0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 / 2) ∧
    0 < steadyDisc (3 / 5) 0 1 ∧ vEquilPlus (3 / 5) 0 1 = 1 ∧
    vEquilMinus (3 / 5) 0 1 = 3 / 5 ∧ IsBenignParams (3 / 5) (1 / 2) 0 1 ∧
    (1 / 2 : ℝ) * (1 / 2) < 1 ∧ 0 < (1 / 10 : ℝ) + (1 / 2) * (1 / 2) ∧
    (1 : ℝ) - 2 * (1 - (1 / 2) * (1 / 2)) - (1 / 2) * (1 / 2) = -3 / 4 ∧
    (vEquilPlus (3 / 5) 0 1 ^ 2 +
      ∫ z in (vEquilPlus (3 / 5) 0 1)..(1 / 2 : ℝ),
        (1 + 3 / 5 + Real.sqrt ((1 - 3 / 5) ^ 2 - 4 * 0 * z / 1)) = 0) ∧
    fastFrontSpeed (3 / 5) 0 1 (7 / 20) (1 / 2) = -Real.sqrt (7 / 10) / 10 ∧
    fastFrontSpeed (3 / 5) 0 1 (7 / 20) (1 / 2) < 0 := by
  have hvp : vEquilPlus (3 / 5) 0 1 = 1 := vEquilPlus_zero_acid (by norm_num) one_pos
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, one_pos, ⟨le_rfl, by norm_num⟩,
    by simp [steadyDisc_apply]; norm_num, hvp, vEquilMinus_zero_acid (by norm_num) one_pos,
    by rw [isBenignParams_iff, hvp]; norm_num, by norm_num, by norm_num, by norm_num, ?_,
    erratum4_fastFrontSpeed_val, erratum4_fastFrontSpeed_neg⟩
  rw [hvp]; simp only [mul_zero, zero_mul, zero_div, sub_zero]
  rw [Real.sqrt_sq (by norm_num), intervalIntegral.integral_const]; norm_num

/-- Disproof of the `∫_ξ^∞` formula in `main.tex:849, 940, 948` when `c_* < 0`: at
`(a, κ, δ₁, δ₂, ρ, w_*) = (3/5, 1/10, 1/2, 0, 1, 1/2)` (`D_* = 7/20`), `paperUBarIntegrand`
grows faster in magnitude than `C * exp (5 * s)` as `s → +∞`, hence is not integrable on
`Set.Ioi ξ` for any `ξ : ℝ`. -/
theorem not_integrableOn_paperUBarIntegrand_Ioi (ξ : ℝ) :
    ¬ IntegrableOn (paperUBarIntegrand (3 / 5) (1 / 2) 0 1 (7 / 20) (1 / 2) ξ) (Set.Ioi ξ) := by
  set a := (3 / 5 : ℝ); set δ₁ := (1 / 2 : ℝ); set δ₂ := (0 : ℝ); set ρ := (1 : ℝ)
  set D := (7 / 20 : ℝ); set w := (1 / 2 : ℝ); set r := Real.sqrt (ρ / (2 * D))
  set v := fastFrontProfile a δ₂ ρ D w; set c := fastFrontSpeed a δ₂ ρ D w
  have hvp_b : vPlusBranch a δ₂ ρ w = 1 := vPlusBranch_zero_acid (by norm_num) (zero_mul _)
  have hvm_b : vMinusBranch a δ₂ ρ w = 3 / 5 := vMinusBranch_zero_acid (by norm_num) (zero_mul _)
  have hc : c = -Real.sqrt (7 / 10) / 10 := erratum4_fastFrontSpeed_val
  have hr_eq : r = Real.sqrt (10 / 7) := by simp only [r, ρ, D]; congr 1; norm_num
  have hr_gt1 : 1 < r := by
    rw [hr_eq, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hmu : -((1 - 2 * (1 - δ₁ * w) - δ₁ * w) / c) = -((15 / 2) * r) := by
    have hr_inv : (Real.sqrt (7 / 10))⁻¹ = r := by
      rw [hr_eq, ← Real.sqrt_inv]; congr 1; norm_num
    rw [hc, show (1 - 2 * (1 - δ₁ * w) - δ₁ * w : ℝ) = -3 / 4 by norm_num, ← hr_inv]
    field_simp; ring
  have h1sub_tanh : ∀ x : ℝ, 0 ≤ x → Real.exp (-2 * x) ≤ 1 - Real.tanh x := fun x hx ↦ by
    rw [Real.one_sub_tanh x, Real.cosh_eq x, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (by linarith [Real.exp_le_exp.mpr (by linarith : -x ≤ x)] :
      (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp x) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)
  have hlim := tendsto_fastFrontProfile_atTop (a := a) (δ₂ := δ₂) (ρ := ρ) (D := D) (w := w)
    one_pos (by norm_num) (by rw [hvp_b]; norm_num)
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp
    ((hvp_b ▸ hlim).eventually (Ici_mem_nhds (by norm_num : (4 / 5 : ℝ) < 1)))
  set S := max S₀ (max ξ 0); set C := (r ^ 3 / 40) * Real.exp (-((15 / 2) * r) * ξ)
  have hC : 0 < C := by positivity
  have hbound : ∀ s ∈ Set.Ioi S,
      C * Real.exp (5 * s) ≤ -paperUBarIntegrand a δ₁ δ₂ ρ D w ξ s := by
    intro s hs; have hs_gt : S < s := mem_Ioi.mp hs
    have hs0 : 0 ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs_gt.le
    have hvs45 : 4 / 5 ≤ v s := hS₀ s (le_trans (le_max_left _ _) hs_gt.le)
    have h1sub_v : 1 / 2 * Real.exp (-r * s) ≤ 1 - v s := by
      have hth := h1sub_tanh ((1 / 2 : ℝ) * r * s) (by positivity)
      rw [show -2 * ((1 / 2 : ℝ) * r * s) = -r * s by ring] at hth
      rw [show 1 - v s = 1 / 2 * (1 - Real.tanh ((1 / 2 : ℝ) * r * s)) by
        simp only [v, fastFrontProfile_apply, hvp_b]; ring]; linarith
    have hdv_lb : (r / 4) * Real.exp (-r * s) ≤ deriv v s := by
      rw [deriv_fastFrontProfile, hvp_b,
        show (r / 4) * Real.exp (-r * s) = r * (1 / 2) * (1 / 2 * Real.exp (-r * s)) by ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) h1sub_v
        (by positivity) (by positivity)
    have hdv_sq : (r ^ 2 / 16) * Real.exp (-2 * r * s) ≤ deriv v s ^ 2 := by
      refine (pow_le_pow_left₀ (by positivity) hdv_lb 2).trans_eq' ?_
      rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    have hexp_cd : 1 ≤ Real.exp (-(c / D) * s) :=
      Real.one_le_exp (by rw [hc]; simp only [neg_div, neg_neg]; positivity)
    have hexp_5 : Real.exp (5 * s) ≤ Real.exp (((15 / 2) * r - 2 * r) * s) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hs0)
    have hsub_ge : 1 / 5 ≤ v s - vMinusBranch a δ₂ ρ w := by rw [hvm_b]; linarith
    calc C * Real.exp (5 * s) ≤ C * Real.exp (((15 / 2) * r - 2 * r) * s) :=
          mul_le_mul_of_nonneg_left hexp_5 hC.le
      _ = Real.exp (-((15 / 2) * r) * ξ) * Real.exp ((15 / 2) * r * s) *
            (2 * r * (1 / 5) * ((r ^ 2 / 16) * Real.exp (-2 * r * s)) * 1) := by
          simp only [C, show ((15 / 2) * r - 2 * r) * s = (15 / 2) * r * s + -2 * r * s by ring,
            Real.exp_add]; ring
      _ ≤ Real.exp (-((15 / 2) * r) * ξ) * Real.exp ((15 / 2) * r * s) *
            (2 * r * (v s - vMinusBranch a δ₂ ρ w) * deriv v s ^ 2 * Real.exp (-(c / D) * s)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
            hsub_ge (by positivity)) hdv_sq (by positivity) (mul_nonneg (by positivity)
            (by linarith))) hexp_cd zero_le_one (by positivity)) (by positivity)
      _ = -paperUBarIntegrand a δ₁ δ₂ ρ D w ξ s := by
          rw [paperUBarIntegrand_apply, deriv_fastFrontProfile_mul_exp one_pos (by norm_num) s,
            hmu, show -((15 / 2) * r) * (ξ - s) = -((15 / 2) * r) * ξ + (15 / 2) * r * s by ring,
            Real.exp_add]; ring
  intro hint
  have hint_exp : IntegrableOn (fun s ↦ C * Real.exp (5 * s)) (Set.Ioi S) :=
    (hint.mono_set (Ioi_subset_Ioi (le_trans (le_max_left _ _) (le_max_right _ _)))).neg.mono'
      (by fun_prop) (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
                        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; exact hbound s hs)
  have hint_exp1 : Integrable (fun s ↦ Real.exp (5 * s)) (volume.restrict (Set.Ioi S)) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] using hint_exp.const_mul C⁻¹
  linarith [(TauCeti.integrableOn_exp_mul_Ioi_iff (a := 5) (c := S)).mp hint_exp1]

private lemma paperUBarIntegrand_norm_le {a δ₁ δ₂ ρ D w : ℝ}
    (hρ : 0 < ρ) (hD : 0 < D) (hV : 0 < vPlusBranch a δ₂ ρ w)
    (hc : fastFrontSpeed a δ₂ ρ D w < 0) (ξ s : ℝ) :
    ‖paperUBarIntegrand a δ₁ δ₂ ρ D w ξ s‖ ≤
      (2 * Real.sqrt (ρ / (2 * D)) * (|vMinusBranch a δ₂ ρ w| + vPlusBranch a δ₂ ρ w) *
        (Real.sqrt (ρ / (2 * D)) * vPlusBranch a δ₂ ρ w ^ 2) ^ 2) *
        Real.exp (-((1 - 2 * (1 - δ₁ * w) - δ₁ * w) / fastFrontSpeed a δ₂ ρ D w * ξ)) *
        Real.exp ((1 - 2 * (1 - δ₁ * w) - δ₁ * w) / fastFrontSpeed a δ₂ ρ D w * s) := by
  rw [paperUBarIntegrand_factor, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
    mul_assoc _ (Real.exp _) (Real.exp _), mul_comm _ (Real.exp _ * Real.exp _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (paperUBar_source_norm_le hρ hD hV hc s) (Real.exp_pos _).le) (Real.exp_pos _).le

/-- General integrability on `Set.Iic ξ` whenever `0 < ρ`, `0 < D`, `0 < vPlusBranch`, `c_* < 0`,
and `0 < 1 - δ₁ * w`. -/
theorem integrableOn_paperUBarIntegrand_Iic_of_speed_neg {a δ₁ δ₂ ρ D w : ℝ}
    (hρ : 0 < ρ) (hD : 0 < D) (hV : 0 < vPlusBranch a δ₂ ρ w)
    (hc : fastFrontSpeed a δ₂ ρ D w < 0) (hwu : 0 < 1 - δ₁ * w) (ξ : ℝ) :
    IntegrableOn (paperUBarIntegrand a δ₁ δ₂ ρ D w ξ) (Set.Iic ξ) := by
  set c := fastFrontSpeed a δ₂ ρ D w; set μ := (1 - 2 * (1 - δ₁ * w) - δ₁ * w) / c
  set C₀ := 2 * Real.sqrt (ρ / (2 * D)) * (|vMinusBranch a δ₂ ρ w| + vPlusBranch a δ₂ ρ w) *
    (Real.sqrt (ρ / (2 * D)) * vPlusBranch a δ₂ ρ w ^ 2) ^ 2
  have hdom : IntegrableOn (fun s ↦ C₀ * Real.exp (-(μ * ξ)) * Real.exp (μ * s)) (Set.Iic ξ) :=
    ((TauCeti.integrableOn_exp_mul_Iic_iff (a := μ) (c := ξ)).mpr
      (div_pos_of_neg_of_neg (by linarith) hc)).const_mul _
  have hcont : Continuous (paperUBarIntegrand a δ₁ δ₂ ρ D w ξ) := by
    simp only [paperUBarIntegrand_def, mul_assoc]
    exact (Continuous.comp Real.continuous_exp (by fun_prop)).mul
      (paperUBar_source_continuous hρ hD)
  exact hdom.mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ paperUBarIntegrand_norm_le hρ hD hV hc ξ s)

/-- On `Set.Iic ξ`, `paperUBarIntegrand` IS integrable at `(3/5, 1/2, 0, 1, 7/20, 1/2)`. -/
theorem integrableOn_paperUBarIntegrand_Iic (ξ : ℝ) :
    IntegrableOn (paperUBarIntegrand (3 / 5) (1 / 2) 0 1 (7 / 20) (1 / 2) ξ) (Set.Iic ξ) :=
  integrableOn_paperUBarIntegrand_Iic_of_speed_neg one_pos (by norm_num)
    (by rw [vPlusBranch_zero_acid (by norm_num) (zero_mul _)]; norm_num)
    erratum4_fastFrontSpeed_neg (by norm_num) ξ

/-- Repaired `\bar{u}_*(ξ)` satisfies the inhomogeneous first-order ODE
`c_* u'(ξ) + F_u u(ξ) + v_*'(ξ) \bar{v}_*'(ξ) = 0` whenever `c_* < 0` and `0 < 1 - δ₁ w`. -/
theorem hasDerivAt_repairedUBar {a δ₁ δ₂ ρ D w : ℝ}
    (hρ : 0 < ρ) (hD : 0 < D) (hV : 0 < vPlusBranch a δ₂ ρ w)
    (hc : fastFrontSpeed a δ₂ ρ D w < 0) (hwu : 0 < 1 - δ₁ * w) (ξ : ℝ) :
    HasDerivAt (repairedUBar a δ₁ δ₂ ρ D w)
      ((-(1 - 2 * (1 - δ₁ * w) - δ₁ * w) / fastFrontSpeed a δ₂ ρ D w) *
          repairedUBar a δ₁ δ₂ ρ D w ξ -
        (1 / fastFrontSpeed a δ₂ ρ D w) * deriv (fastFrontProfile a δ₂ ρ D w) ξ *
          deriv (fun t ↦ deriv (fastFrontProfile a δ₂ ρ D w) t *
            Real.exp (-(fastFrontSpeed a δ₂ ρ D w / D) * t)) ξ) ξ := by
  set c := fastFrontSpeed a δ₂ ρ D w; set μ := (1 - 2 * (1 - δ₁ * w) - δ₁ * w) / c
  set g : ℝ → ℝ := fun s ↦ deriv (fastFrontProfile a δ₂ ρ D w) s *
    deriv (fun t ↦ deriv (fastFrontProfile a δ₂ ρ D w) t * Real.exp (-(c / D) * t)) s
  set h : ℝ → ℝ := fun s ↦ Real.exp (μ * s) * g s
  have hint_Iic : ∀ x : ℝ, IntegrableOn h (Set.Iic x) := fun x ↦ by
    rw [show h = fun s ↦ Real.exp (μ * x) * paperUBarIntegrand a δ₁ δ₂ ρ D w x s from
      funext fun s ↦ by symm; rw [paperUBarIntegrand_factor, ← mul_assoc, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_mul]]
    exact (integrableOn_paperUBarIntegrand_Iic_of_speed_neg hρ hD hV hc hwu x).const_mul _
  have hcont_h : Continuous h :=
    (Continuous.comp Real.continuous_exp (by fun_prop)).mul (paperUBar_source_continuous hρ hD)
  have hH_hd : HasDerivAt (fun x ↦ ∫ s in Set.Iic x, h s) (h ξ) ξ := by
    rw [show (fun x ↦ ∫ s in Set.Iic x, h s) =
        fun x ↦ (∫ s in Set.Iic (0 : ℝ), h s) + ∫ s in (0 : ℝ)..x, h s from funext fun x ↦ by
      linarith [intervalIntegral.integral_Iic_sub_Iic (hint_Iic 0) (hint_Iic x)]]
    exact (intervalIntegral.integral_hasDerivAt_right (hcont_h.intervalIntegrable 0 ξ)
      (hcont_h.stronglyMeasurableAtFilter volume (𝓝 ξ)) hcont_h.continuousAt).const_add _
  have hexp_hd : HasDerivAt (fun x ↦ Real.exp (-(μ * x))) (-(μ * Real.exp (-(μ * ξ)))) ξ := by
    simpa [mul_comm] using ((hasDerivAt_id ξ).const_mul (-μ)).exp
  rw [show repairedUBar a δ₁ δ₂ ρ D w =
      fun x ↦ (-1 / c) * (Real.exp (-(μ * x)) * ∫ s in Set.Iic x, h s) from funext fun x ↦ by
    simp only [repairedUBar_apply, paperUBarIntegrand_factor, integral_const_mul]; rfl]
  refine ((hexp_hd.mul hH_hd).const_mul (-1 / c)).congr_deriv ?_
  have hexp_cancel : Real.exp (-(μ * ξ)) * Real.exp (μ * ξ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hre : (-1 / c) * (-(μ * Real.exp (-(μ * ξ))) * (∫ s in Set.Iic ξ, h s) +
      Real.exp (-(μ * ξ)) * h ξ) =
      -μ * ((-1 / c) * (Real.exp (-(μ * ξ)) * ∫ s in Set.Iic ξ, h s)) -
        (1 / c) * (Real.exp (-(μ * ξ)) * Real.exp (μ * ξ)) * g ξ := by simp only [h]; ring
  rw [hre, hexp_cancel, mul_one]; simp only [μ, g, c]; ring

/-- Repaired `\bar{u}_*(ξ)` satisfies the inhomogeneous ODE and is uniformly bounded on `ℝ`
whenever `c_* < 0` and `0 < 1 - δ₁ w`. -/
theorem repairedUBar_satisfies_ode_and_bounded {a δ₁ δ₂ ρ D w : ℝ}
    (hρ : 0 < ρ) (hD : 0 < D) (hV : 0 < vPlusBranch a δ₂ ρ w)
    (hc : fastFrontSpeed a δ₂ ρ D w < 0) (hwu : 0 < 1 - δ₁ * w) :
    (∀ ξ : ℝ,
      fastFrontSpeed a δ₂ ρ D w * deriv (repairedUBar a δ₁ δ₂ ρ D w) ξ +
        (1 - 2 * (1 - δ₁ * w) - δ₁ * w) * repairedUBar a δ₁ δ₂ ρ D w ξ +
        deriv (fastFrontProfile a δ₂ ρ D w) ξ *
          deriv (fun t ↦ deriv (fastFrontProfile a δ₂ ρ D w) t *
            Real.exp (-(fastFrontSpeed a δ₂ ρ D w / D) * t)) ξ = 0) ∧
    (∃ M : ℝ, ∀ ξ : ℝ, |repairedUBar a δ₁ δ₂ ρ D w ξ| ≤ M) := by
  have hc_ne : fastFrontSpeed a δ₂ ρ D w ≠ 0 := hc.ne
  refine ⟨fun ξ ↦ ?_, ?_⟩
  · rw [(hasDerivAt_repairedUBar hρ hD hV hc hwu ξ).deriv]
    have hd_id : ∀ c fu u d1 d2 : ℝ, c ≠ 0 →
        c * (-fu / c * u - 1 / c * d1 * d2) + fu * u + d1 * d2 = 0 := fun _ _ _ _ _ hc0 ↦ by
      field_simp [hc0]; ring
    exact hd_id _ _ _ _ _ hc_ne
  · set c := fastFrontSpeed a δ₂ ρ D w; set μ := (1 - 2 * (1 - δ₁ * w) - δ₁ * w) / c
    have hμ_pos : 0 < μ := div_pos_of_neg_of_neg (by linarith) hc
    set C₀ := 2 * Real.sqrt (ρ / (2 * D)) * (|vMinusBranch a δ₂ ρ w| + vPlusBranch a δ₂ ρ w) *
      (Real.sqrt (ρ / (2 * D)) * vPlusBranch a δ₂ ρ w ^ 2) ^ 2
    refine ⟨C₀ / (1 - δ₁ * w), fun ξ ↦ ?_⟩
    have hint_eval : (∫ s in Set.Iic ξ, C₀ * Real.exp (-(μ * ξ)) * Real.exp (μ * s)) =
        C₀ / μ := by
      rw [integral_const_mul, integral_exp_mul_Iic hμ_pos ξ,
        show C₀ * Real.exp (-(μ * ξ)) * (Real.exp (μ * ξ) / μ) =
          C₀ * (Real.exp (-(μ * ξ)) * Real.exp (μ * ξ)) / μ by ring,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hpos_coeff : 0 < -1 / c := div_pos_of_neg_of_neg (by norm_num) hc
    rw [repairedUBar_apply, abs_mul, abs_of_pos hpos_coeff, ← Real.norm_eq_abs]
    calc (-1 / c) * ‖∫ s in Set.Iic ξ, paperUBarIntegrand a δ₁ δ₂ ρ D w ξ s‖
        ≤ (-1 / c) * (C₀ / μ) := mul_le_mul_of_nonneg_left ((norm_integral_le_of_norm_le
            (((TauCeti.integrableOn_exp_mul_Iic_iff (a := μ) (c := ξ)).mpr hμ_pos).const_mul _)
            (Filter.Eventually.of_forall fun s ↦
              paperUBarIntegrand_norm_le hρ hD hV hc ξ s)).trans_eq hint_eval) hpos_coeff.le
      _ = C₀ / (1 - δ₁ * w) := by
          rw [show μ = -(1 - δ₁ * w) / c by simp only [μ]; ring]; field_simp [hc_ne, hwu.ne']

end Erratum4

end

end Papers.arxiv_2408_16172
