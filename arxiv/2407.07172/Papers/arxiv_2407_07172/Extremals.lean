module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Z. Ali, Yu. L. Sachkov, "Lorentzian
   anti-de Sitter plane", arXiv:2407.07172v1, https://arxiv.org/abs/2407.07172v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07172.Basic
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Abnormal and Normal Extremals on the Anti-de Sitter Plane

Formalization of Sections 1.5–1.7 and 2.5–2.7 of A. Z. Ali and Yu. L. Sachkov,
"Lorentzian anti-de Sitter plane" (`arXiv:2407.07172v1`, Russian original), under standard
Lean axioms.

## Main declarations

* Abnormal maximality and extremals (§§1.5, 2.5):
  `Papers.arxiv_2407_07172.abnormal_pmpHam_max_exists_iff`,
  `Papers.arxiv_2407_07172.abnormal_pmpHam_max_eq_zero_and_control`,
  `Papers.arxiv_2407_07172.abnormalCurveNeg`, `abnormalCurvePos`,
  `Papers.arxiv_2407_07172.isPMPExtremalOn_abnormalCurveNeg`,
  `Papers.arxiv_2407_07172.isPMPExtremalOn_abnormalCurvePos`,
  `Papers.arxiv_2407_07172.abnormal_extremal_classification`
* Normal maximality, first integral, and ODE (§§1.6, 2.6.1–2.6.2):
  `Papers.arxiv_2407_07172.normal_pmpHam_max_exists_iff`,
  `Papers.arxiv_2407_07172.normal_pmpHam_max_eq_zero_iff`,
  `Papers.arxiv_2407_07172.normal_extremal_first_integral`,
  `Papers.arxiv_2407_07172.normal_extremal_case_D_eq_one`
* Explicit normal extremals from `(0, 0)`, continuation, and uniqueness (§§1.6–1.7, 2.6.3, 2.7):
  `Papers.arxiv_2407_07172.normalTheta`, `normalPsi`, `normalPhi`, `normalCurve`,
  `Papers.arxiv_2407_07172.normalControl`, `normalCostate`, `normalPhiPiecewise`,
  `Papers.arxiv_2407_07172.contDiff_normalCurve`,
  `Papers.arxiv_2407_07172.isPMPExtremalOn_normalCurve`,
  `Papers.arxiv_2407_07172.normalPhi_eq_arctan_tan`,
  `Papers.arxiv_2407_07172.normalPhi_eq_piecewise`,
  `Papers.arxiv_2407_07172.normal_extremal_unique_unit_speed`,
  `Papers.arxiv_2407_07172.normal_extremal_unique_reparam`

## Source correspondence

* `variantAli.tex`:
  - §§1.5, 2.5.1 (`L177–194, L575–718`): abnormal maximality classification and exhaustive
    non-attainment cases.
  - §§1.5, 2.5.2 (`L195–211, L720–832`): `abnormalCurveNeg`, `abnormalCurvePos`, PMP
    verification, and general classification of abnormal extremals.
  - §§1.6, 2.6.1 (`L213–225, L868–1048`): normal maximality classification and non-attainment.
  - §§1.6, 2.6.2 (`L227–243, L1049–1164`): first integral `cosh ψ cosh θ = D ≥ 1`, case `D = 1`,
    and Hamiltonian system in `(θ, φ, ψ)`.
  - §§1.6–1.7, 2.6.3, 2.7 (`L244–265, L1165–1285`): explicit normal extremals from `(0, 0)`,
    global smoothness, `arctan-tan` continuation beyond `t = π / 2`, and uniqueness.

## Formalization Notes

None in §§1.5–1.7 / 2.5–2.7.
-/

public section

open Filter MeasureTheory Set Topology TauCeti.Manifold
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

namespace Papers.arxiv_2407_07172

private theorem objectiveELength_eq (u : ℝ → ℝ × ℝ) (t₀ t₁ : ℝ) :
    objectiveELength u t₀ t₁ =
      ∫⁻ t in Icc t₀ t₁, ENNReal.ofReal (Real.sqrt ((u t).1 ^ 2 - (u t).2 ^ 2)) := rfl

private theorem objectiveJ_eq (u : ℝ → ℝ × ℝ) (t₀ t₁ : ℝ) :
    objectiveJ u t₀ t₁ = ∫ t in t₀..t₁, Real.sqrt ((u t).1 ^ 2 - (u t).2 ^ 2) := rfl

private theorem is_const_on_Icc_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hf : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt f 0 (Icc t₀ t₁) t) :
    ∀ t ∈ Icc t₀ t₁, f t = f t₀ := by
  intro t ht'
  refine (convex_Icc t₀ t₁).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableWithinAt) (fun s hs ↦ ?_) ht' (left_mem_Icc.mpr ht.le)
  rw [(hf s hs).hasFDerivWithinAt.fderivWithin ((uniqueDiffOn_Icc ht) s hs)]
  ext; simp

/-! ### 1. Abnormal Maximality Condition (`ν = 0`, §§1.5, 2.5.1) -/

private theorem pmpHam_zero_eq (q ξ u : ℝ × ℝ) :
    pmpHam 0 q ξ u = linHam1 q ξ * u.1 + linHam2 q ξ * u.2 := by simp [pmpHam_apply]

/-- Non-attainment when `h₁ + h₂ > 0`: `h_u^0 → +∞` along `u = (t, t) ∈ U` (§2.5.1). -/
theorem abnormal_pmpHam_unbounded_of_add_pos {q ξ : ℝ × ℝ}
    (h : 0 < linHam1 q ξ + linHam2 q ξ) (M : ℝ) :
    ∃ u ∈ controlSet, M < pmpHam 0 q ξ u := by
  let t : ℝ := max 1 ((M + 1) / (linHam1 q ξ + linHam2 q ξ))
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨(t, t), by rw [mem_controlSet_iff]; exact ⟨by simp, ht⟩, ?_⟩
  rw [pmpHam_zero_eq]
  have hmul : M + 1 ≤ t * (linHam1 q ξ + linHam2 q ξ) := (div_le_iff₀ h).mp (le_max_right _ _)
  linarith

/-- Non-attainment when `h₁ - h₂ > 0`: `h_u^0 → +∞` along `u = (t, -t) ∈ U` (§2.5.1). -/
theorem abnormal_pmpHam_unbounded_of_sub_pos {q ξ : ℝ × ℝ}
    (h : 0 < linHam1 q ξ - linHam2 q ξ) (M : ℝ) :
    ∃ u ∈ controlSet, M < pmpHam 0 q ξ u := by
  let t : ℝ := max 1 ((M + 1) / (linHam1 q ξ - linHam2 q ξ))
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨(t, -t), by rw [mem_controlSet_iff]; exact ⟨by simp, ht⟩, ?_⟩
  rw [pmpHam_zero_eq]
  have hmul : M + 1 ≤ t * (linHam1 q ξ - linHam2 q ξ) := (div_le_iff₀ h).mp (le_max_right _ _)
  linarith

/-- Non-attainment when `h₁ + h₂ < 0` and `h₁ - h₂ < 0`: `h_u^0 < 0` on `U` with supremum `0`
unattained (§2.5.1, cases 1, 8, 9). -/
theorem abnormal_pmpHam_no_max_of_strict_neg {q ξ : ℝ × ℝ}
    (hadd : linHam1 q ξ + linHam2 q ξ < 0) (hsub : linHam1 q ξ - linHam2 q ξ < 0) :
    ∀ u ∈ controlSet,
      pmpHam 0 q ξ u < 0 ∧ ∃ u' ∈ controlSet, pmpHam 0 q ξ u < pmpHam 0 q ξ u' := by
  intro u hu
  rcases (mem_controlSet_iff_add_sub u).mp hu with ⟨hu_add, hu_sub, hu1⟩
  have h2 : 2 * pmpHam 0 q ξ u =
      (linHam1 q ξ + linHam2 q ξ) * (u.1 + u.2) + (linHam1 q ξ - linHam2 q ξ) * (u.1 - u.2) := by
    rw [pmpHam_zero_eq]; ring
  have hneg : pmpHam 0 q ξ u < 0 := by
    rcases lt_or_eq_of_le hu_add with hpos | heq
    · nlinarith [mul_neg_of_neg_of_pos hadd hpos, mul_nonpos_of_nonpos_of_nonneg hsub.le hu_sub]
    · have hpos : 0 < u.1 - u.2 := by linarith
      rw [← heq] at h2; nlinarith [mul_neg_of_neg_of_pos hsub hpos]
  refine ⟨hneg, ?_⟩
  have hh1 : linHam1 q ξ < 0 := by linarith
  let ε : ℝ := pmpHam 0 q ξ u / (2 * linHam1 q ξ)
  have hε : 0 < ε := div_pos_of_neg_of_neg hneg (by linarith)
  refine ⟨(ε, 0), by rw [mem_controlSet_iff]; exact ⟨by nlinarith, hε⟩, ?_⟩
  rw [pmpHam_zero_eq q ξ (ε, 0)]
  have hval : linHam1 q ξ * ε + linHam2 q ξ * 0 = pmpHam 0 q ξ u / 2 := by
    rw [mul_zero, add_zero]; dsimp only [ε]
    rw [mul_div_assoc', mul_comm (2 : ℝ) (linHam1 q ξ), mul_div_mul_left _ _ hh1.ne]
  linarith

/-- Exhaustive non-attainment cases of §2.5.1: if `ξ ≠ (0, 0)` and neither `h₁ = h₂ < 0` nor
`h₁ = -h₂ < 0`, then no `u ∈ U` maximizes `pmpHam 0 q ξ`. -/
theorem abnormal_pmpHam_not_exists_max {q ξ : ℝ × ℝ} (hξ : ξ ≠ (0, 0))
    (h1 : ¬(linHam1 q ξ = linHam2 q ξ ∧ linHam1 q ξ < 0))
    (h2 : ¬(linHam1 q ξ = -linHam2 q ξ ∧ linHam1 q ξ < 0)) :
    ¬∃ u ∈ controlSet, ∀ u' ∈ controlSet, pmpHam 0 q ξ u' ≤ pmpHam 0 q ξ u := by
  rintro ⟨u, hu, hmax⟩
  by_cases ha : 0 < linHam1 q ξ + linHam2 q ξ
  · obtain ⟨u', hu', hlt⟩ := abnormal_pmpHam_unbounded_of_add_pos ha (pmpHam 0 q ξ u)
    exact not_lt.mpr (hmax u' hu') hlt
  · by_cases hs : 0 < linHam1 q ξ - linHam2 q ξ
    · obtain ⟨u', hu', hlt⟩ := abnormal_pmpHam_unbounded_of_sub_pos hs (pmpHam 0 q ξ u)
      exact not_lt.mpr (hmax u' hu') hlt
    · push Not at ha hs
      by_cases hlt1 : linHam1 q ξ + linHam2 q ξ < 0
      · by_cases hlt2 : linHam1 q ξ - linHam2 q ξ < 0
        · obtain ⟨_, u', hu', hgt⟩ := abnormal_pmpHam_no_max_of_strict_neg hlt1 hlt2 u hu
          exact not_lt.mpr (hmax u' hu') hgt
        · exact h1 ⟨by linarith, by linarith⟩
      · by_cases hlt2 : linHam1 q ξ - linHam2 q ξ < 0
        · exact h2 ⟨by linarith, by linarith⟩
        · have h01 : linHam1 q ξ = 0 := by linarith
          have hξ1 : ξ.1 = 0 := by simpa [linHam2_apply] using (show linHam2 q ξ = 0 by linarith)
          have hξ2 : ξ.2 = 0 :=
            (div_eq_zero_iff.mp (by simpa [linHam1_apply] using h01)).resolve_right
              (Real.cosh_pos q.1).ne'
          exact hξ (Prod.ext hξ1 hξ2)

/-- Complete abnormal maximality classification (§§1.5, 2.5.1): for `ξ ≠ (0, 0)`, `pmpHam 0 q ξ`
attains a maximum on `U` iff `(h₁ = h₂ ∧ h₁ < 0) ∨ (h₁ = -h₂ ∧ h₁ < 0)`. -/
theorem abnormal_pmpHam_max_exists_iff {q ξ : ℝ × ℝ} (hξ : ξ ≠ (0, 0)) :
    (∃ u ∈ controlSet, ∀ u' ∈ controlSet, pmpHam 0 q ξ u' ≤ pmpHam 0 q ξ u) ↔
      (linHam1 q ξ = linHam2 q ξ ∧ linHam1 q ξ < 0) ∨
        (linHam1 q ξ = -linHam2 q ξ ∧ linHam1 q ξ < 0) := by
  constructor
  · intro hex; by_contra hnot; rw [not_or] at hnot
    exact abnormal_pmpHam_not_exists_max hξ hnot.1 hnot.2 hex
  · rintro (⟨heq, hneg⟩ | ⟨heq, hneg⟩)
    · refine ⟨(1, -1), by rw [mem_controlSet_iff]; norm_num, fun u' hu' ↦ ?_⟩
      rw [pmpHam_zero_eq, pmpHam_zero_eq, ← heq]
      linarith [mul_nonpos_of_nonpos_of_nonneg hneg.le ((mem_controlSet_iff_add_sub u').mp hu').1]
    · refine ⟨(1, 1), by rw [mem_controlSet_iff]; norm_num, fun u' hu' ↦ ?_⟩
      rw [pmpHam_zero_eq, pmpHam_zero_eq, show linHam2 q ξ = -linHam1 q ξ by linarith]
      linarith [mul_nonpos_of_nonpos_of_nonneg hneg.le ((mem_controlSet_iff_add_sub u').mp hu').2.1]

/-- Characterization of abnormal maximizers (§§1.5, 2.5.1): when `ξ ≠ (0, 0)`, every maximizer
`u ∈ U` of `pmpHam 0 q ξ` achieves value `0` and satisfies `u₂ = -u₁` (when `h₁ = h₂ < 0`) or
`u₂ = u₁` (when `h₁ = -h₂ < 0`). -/
theorem abnormal_pmpHam_max_eq_zero_and_control {q ξ u : ℝ × ℝ} (hξ : ξ ≠ (0, 0))
    (hu : u ∈ controlSet) (hmax : ∀ u' ∈ controlSet, pmpHam 0 q ξ u' ≤ pmpHam 0 q ξ u) :
    pmpHam 0 q ξ u = 0 ∧
      ((linHam1 q ξ = linHam2 q ξ ∧ linHam1 q ξ < 0 ∧ u.2 = -u.1) ∨
        (linHam1 q ξ = -linHam2 q ξ ∧ linHam1 q ξ < 0 ∧ u.2 = u.1)) := by
  have hcases := (abnormal_pmpHam_max_exists_iff hξ).mp ⟨u, hu, hmax⟩
  have hu' := (mem_controlSet_iff_add_sub u).mp hu
  rcases hcases with ⟨heq, hneg⟩ | ⟨heq, hneg⟩
  · have hge : 0 ≤ pmpHam 0 q ξ u := by
      have hle := hmax (1, -1) (by rw [mem_controlSet_iff]; norm_num)
      rw [pmpHam_zero_eq, ← heq] at hle; linarith
    have hle : pmpHam 0 q ξ u ≤ 0 := by
      rw [pmpHam_zero_eq, ← heq]; linarith [mul_nonpos_of_nonpos_of_nonneg hneg.le hu'.1]
    have h0 : pmpHam 0 q ξ u = 0 := le_antisymm hle hge
    have hmul : linHam1 q ξ * (u.1 + u.2) = 0 := by rw [pmpHam_zero_eq, ← heq] at h0; linarith
    exact ⟨h0, Or.inl ⟨heq, hneg, by linarith [(mul_eq_zero.mp hmul).resolve_left hneg.ne]⟩⟩
  · have h2 : linHam2 q ξ = -linHam1 q ξ := by linarith
    have hge : 0 ≤ pmpHam 0 q ξ u := by
      have hle := hmax (1, 1) (by rw [mem_controlSet_iff]; norm_num)
      rw [pmpHam_zero_eq, h2] at hle; linarith
    have hle : pmpHam 0 q ξ u ≤ 0 := by
      rw [pmpHam_zero_eq, h2]; linarith [mul_nonpos_of_nonpos_of_nonneg hneg.le hu'.2.1]
    have h0 : pmpHam 0 q ξ u = 0 := le_antisymm hle hge
    have hmul : linHam1 q ξ * (u.1 - u.2) = 0 := by rw [pmpHam_zero_eq, h2] at h0; linarith
    exact ⟨h0, Or.inr ⟨heq, hneg, by linarith [(mul_eq_zero.mp hmul).resolve_left hneg.ne]⟩⟩

/-! ### 2. Abnormal Hamiltonian System, Explicit Curves, and Classification (§§1.5, 2.5.2) -/

/-- Derivative of the Gudermannian function `θ ↦ arctan (sinh θ)` is `1 / cosh θ` (§2.5.2). -/
theorem hasDerivAt_arctan_sinh (θ : ℝ) :
    HasDerivAt (fun x ↦ Real.arctan (Real.sinh x)) (1 / Real.cosh θ) θ := by
  have h := (Real.hasDerivAt_arctan (Real.sinh θ)).comp θ (Real.hasDerivAt_sinh θ)
  have heq : 1 / (1 + Real.sinh θ ^ 2) * Real.cosh θ = 1 / Real.cosh θ := by
    rw [← Real.cosh_sq']; field_simp [(Real.cosh_pos θ).ne']
  rwa [heq] at h

/-- First family of unit-`u₁` abnormal extremals (`u = (1, -1)`) starting at `q₀` (§§1.5, 2.5.2). -/
def abnormalCurveNeg (q₀ : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (-t + q₀.1, -Real.arctan (Real.sinh (-t + q₀.1)) + q₀.2 + Real.arctan (Real.sinh q₀.1))

/-- Second family of unit-`u₁` abnormal extremals (`u = (1, 1)`) starting at `q₀` (§§1.5, 2.5.2). -/
def abnormalCurvePos (q₀ : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (t + q₀.1, Real.arctan (Real.sinh (t + q₀.1)) + q₀.2 - Real.arctan (Real.sinh q₀.1))

theorem abnormalCurveNeg_def (q₀ : ℝ × ℝ) : abnormalCurveNeg q₀ = fun t ↦
    (-t + q₀.1, -Real.arctan (Real.sinh (-t + q₀.1)) + q₀.2 + Real.arctan (Real.sinh q₀.1)) := by
  rfl

theorem abnormalCurvePos_def (q₀ : ℝ × ℝ) : abnormalCurvePos q₀ = fun t ↦
    (t + q₀.1, Real.arctan (Real.sinh (t + q₀.1)) + q₀.2 - Real.arctan (Real.sinh q₀.1)) := by
  rfl

@[simp] theorem abnormalCurveNeg_apply (q₀ : ℝ × ℝ) (t : ℝ) : abnormalCurveNeg q₀ t =
    (-t + q₀.1, -Real.arctan (Real.sinh (-t + q₀.1)) + q₀.2 + Real.arctan (Real.sinh q₀.1)) := by
  rfl

@[simp] theorem abnormalCurvePos_apply (q₀ : ℝ × ℝ) (t : ℝ) : abnormalCurvePos q₀ t =
    (t + q₀.1, Real.arctan (Real.sinh (t + q₀.1)) + q₀.2 - Real.arctan (Real.sinh q₀.1)) := by
  rfl

theorem abnormalCurveNeg_zero (q₀ : ℝ × ℝ) : abnormalCurveNeg q₀ 0 = q₀ := by ext <;> simp
theorem abnormalCurvePos_zero (q₀ : ℝ × ℝ) : abnormalCurvePos q₀ 0 = q₀ := by ext <;> simp

private theorem hasDerivAt_abnormalCurveNeg_fst (q₀ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (abnormalCurveNeg q₀ s).1) (-1) t := by
  simpa [abnormalCurveNeg_apply] using (hasDerivAt_id t).neg.add_const q₀.1

private theorem hasDerivAt_abnormalCurveNeg_snd (q₀ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (abnormalCurveNeg q₀ s).2) (1 / Real.cosh (-t + q₀.1)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -s + q₀.1) (-1) t := by
    simpa using (hasDerivAt_id t).neg.add_const q₀.1
  have h := (((hasDerivAt_arctan_sinh (-t + q₀.1)).comp t h1).neg.add_const q₀.2).add_const
    (Real.arctan (Real.sinh q₀.1))
  rwa [show -(1 / Real.cosh (-t + q₀.1) * -1) = 1 / Real.cosh (-t + q₀.1) by ring] at h

private theorem hasDerivAt_abnormalCurvePos_fst (q₀ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (abnormalCurvePos q₀ s).1) 1 t := by
  simpa [abnormalCurvePos_apply] using (hasDerivAt_id t).add_const q₀.1

private theorem hasDerivAt_abnormalCurvePos_snd (q₀ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (abnormalCurvePos q₀ s).2) (1 / Real.cosh (t + q₀.1)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s + q₀.1) 1 t := by
    simpa using (hasDerivAt_id t).add_const q₀.1
  have h := (((hasDerivAt_arctan_sinh (t + q₀.1)).comp t h1).add_const q₀.2).sub_const
    (Real.arctan (Real.sinh q₀.1))
  rwa [show 1 / Real.cosh (t + q₀.1) * 1 = 1 / Real.cosh (t + q₀.1) by ring] at h

theorem hasDerivAt_abnormalCurveNeg (q₀ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (abnormalCurveNeg q₀) (controlField (1, -1) (abnormalCurveNeg q₀ t)) t := by
  rw [controlField_apply, abnormalCurveNeg_apply]
  exact (hasDerivAt_abnormalCurveNeg_fst q₀ t).prodMk (hasDerivAt_abnormalCurveNeg_snd q₀ t)

theorem hasDerivAt_abnormalCurvePos (q₀ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (abnormalCurvePos q₀) (controlField (1, 1) (abnormalCurvePos q₀ t)) t := by
  rw [controlField_apply, abnormalCurvePos_apply]
  exact (hasDerivAt_abnormalCurvePos_fst q₀ t).prodMk (hasDerivAt_abnormalCurvePos_snd q₀ t)

theorem contDiff_abnormalCurveNeg (q₀ : ℝ × ℝ) : ContDiff ℝ ∞ (abnormalCurveNeg q₀) := by
  rw [abnormalCurveNeg_def]; have h1 : ContDiff ℝ ∞ (fun t : ℝ ↦ -t + q₀.1) := by fun_prop
  exact h1.prodMk ((((Real.contDiff_arctan.comp Real.contDiff_sinh).comp h1).neg.add
    contDiff_const).add contDiff_const)

theorem contDiff_abnormalCurvePos (q₀ : ℝ × ℝ) : ContDiff ℝ ∞ (abnormalCurvePos q₀) := by
  rw [abnormalCurvePos_def]; have h1 : ContDiff ℝ ∞ (fun t : ℝ ↦ t + q₀.1) := by fun_prop
  exact h1.prodMk ((((Real.contDiff_arctan.comp Real.contDiff_sinh).comp h1).add
    contDiff_const).sub contDiff_const)

/-- `abnormalCurveNeg q₀` is an abnormal PMP extremal on every `[t₀, t₁]` (§§1.5, 2.5.2). -/
theorem isPMPExtremalOn_abnormalCurveNeg (q₀ : ℝ × ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    IsPMPExtremalOn 0 (abnormalCurveNeg q₀)
      (fun t ↦ (-(Real.cosh (-t + q₀.1))⁻¹, -1)) (fun _ ↦ (1, -1)) t₀ t₁ := by
  rw [isPMPExtremalOn_iff]; refine ⟨Or.inr rfl, ht, fun t _ ↦ ?_⟩
  have hlin : HasDerivAt (fun s : ℝ ↦ -s + q₀.1) (-1) t := by
    simpa using (hasDerivAt_id t).neg.add_const q₀.1
  have hξ1 : HasDerivAt (fun s : ℝ ↦ -(Real.cosh (-s + q₀.1))⁻¹)
      ((-1) * 1 * Real.sinh (-t + q₀.1) / Real.cosh (-t + q₀.1) ^ 2) t := by
    have h := (((Real.hasDerivAt_cosh (-t + q₀.1)).inv (Real.cosh_pos _).ne').comp t hlin).neg
    rwa [show -(-Real.sinh (-t + q₀.1) / Real.cosh (-t + q₀.1) ^ 2 * -1) =
      (-1) * 1 * Real.sinh (-t + q₀.1) / Real.cosh (-t + q₀.1) ^ 2 by ring] at h
  refine ⟨by rw [mem_controlSet_iff]; norm_num, Or.inr (Or.inl (by norm_num)),
    hξ1.hasDerivWithinAt, (hasDerivAt_const t (-1 : ℝ)).hasDerivWithinAt,
    (hasDerivAt_abnormalCurveNeg_fst q₀ t).hasDerivWithinAt,
    (hasDerivAt_abnormalCurveNeg_snd q₀ t).hasDerivWithinAt, fun u' hu' ↦ ?_⟩
  rw [pmpHam_zero_eq, pmpHam_zero_eq, linHam1_apply, linHam2_apply, abnormalCurveNeg_apply,
    show (-1 : ℝ) / Real.cosh (-t + q₀.1) = -(Real.cosh (-t + q₀.1))⁻¹ by rw [neg_div, one_div]]
  have hneg : -(Real.cosh (-t + q₀.1))⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr (Real.cosh_pos _))
  linarith [mul_nonpos_of_nonpos_of_nonneg hneg.le ((mem_controlSet_iff_add_sub u').mp hu').1]

/-- `abnormalCurvePos q₀` is an abnormal PMP extremal on every `[t₀, t₁]` (§§1.5, 2.5.2). -/
theorem isPMPExtremalOn_abnormalCurvePos (q₀ : ℝ × ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    IsPMPExtremalOn 0 (abnormalCurvePos q₀)
      (fun t ↦ ((Real.cosh (t + q₀.1))⁻¹, -1)) (fun _ ↦ (1, 1)) t₀ t₁ := by
  rw [isPMPExtremalOn_iff]; refine ⟨Or.inr rfl, ht, fun t _ ↦ ?_⟩
  have hlin : HasDerivAt (fun s : ℝ ↦ s + q₀.1) 1 t := by
    simpa using (hasDerivAt_id t).add_const q₀.1
  have hξ1 : HasDerivAt (fun s : ℝ ↦ (Real.cosh (s + q₀.1))⁻¹)
      ((-1) * 1 * Real.sinh (t + q₀.1) / Real.cosh (t + q₀.1) ^ 2) t := by
    have h := ((Real.hasDerivAt_cosh (t + q₀.1)).inv (Real.cosh_pos _).ne').comp t hlin
    rwa [show -Real.sinh (t + q₀.1) / Real.cosh (t + q₀.1) ^ 2 * 1 =
      (-1) * 1 * Real.sinh (t + q₀.1) / Real.cosh (t + q₀.1) ^ 2 by ring] at h
  refine ⟨by rw [mem_controlSet_iff]; norm_num, Or.inr (Or.inl (by norm_num)),
    hξ1.hasDerivWithinAt, (hasDerivAt_const t (-1 : ℝ)).hasDerivWithinAt,
    (hasDerivAt_abnormalCurvePos_fst q₀ t).hasDerivWithinAt,
    (hasDerivAt_abnormalCurvePos_snd q₀ t).hasDerivWithinAt, fun u' hu' ↦ ?_⟩
  rw [pmpHam_zero_eq, pmpHam_zero_eq, linHam1_apply, linHam2_apply, abnormalCurvePos_apply,
    show (-1 : ℝ) / Real.cosh (t + q₀.1) = -(Real.cosh (t + q₀.1))⁻¹ by rw [neg_div, one_div]]
  have hneg : -(Real.cosh (t + q₀.1))⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr (Real.cosh_pos _))
  linarith [mul_nonpos_of_nonpos_of_nonneg hneg.le ((mem_controlSet_iff_add_sub u').mp hu').2.1]

/-- `abnormalCurveNeg q₀` is admissible with zero Lorentzian length (§§1.5, 2.5.2). -/
theorem isAdmissibleControlOn_abnormalCurveNeg (q₀ : ℝ × ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    IsAdmissibleControlOn (abnormalCurveNeg q₀) (fun _ ↦ (1, -1)) t₀ t₁ ∧
      objectiveELength (fun _ ↦ (1, -1)) t₀ t₁ = 0 ∧
      objectiveJ (fun _ ↦ (1, -1)) t₀ t₁ = 0 := by
  rw [isAdmissibleControlOn_iff, objectiveELength_eq, objectiveJ_eq]
  refine ⟨⟨ht, ((contDiff_abnormalCurveNeg q₀).of_le (by simp)).contMDiff.contMDiffOn
    |>.isLocalLipschitzCurveOn (convex_Icc t₀ t₁), Filter.Eventually.of_forall fun t ↦
      ⟨hasDerivAt_abnormalCurveNeg q₀ t, by rw [mem_controlSet_iff]; norm_num⟩⟩, by simp, by simp⟩

/-- `abnormalCurvePos q₀` is admissible with zero Lorentzian length (§§1.5, 2.5.2). -/
theorem isAdmissibleControlOn_abnormalCurvePos (q₀ : ℝ × ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    IsAdmissibleControlOn (abnormalCurvePos q₀) (fun _ ↦ (1, 1)) t₀ t₁ ∧
      objectiveELength (fun _ ↦ (1, 1)) t₀ t₁ = 0 ∧
      objectiveJ (fun _ ↦ (1, 1)) t₀ t₁ = 0 := by
  rw [isAdmissibleControlOn_iff, objectiveELength_eq, objectiveJ_eq]
  refine ⟨⟨ht, ((contDiff_abnormalCurvePos q₀).of_le (by simp)).contMDiff.contMDiffOn
    |>.isLocalLipschitzCurveOn (convex_Icc t₀ t₁), Filter.Eventually.of_forall fun t ↦
      ⟨hasDerivAt_abnormalCurvePos q₀ t, by rw [mem_controlSet_iff]; norm_num⟩⟩, by simp, by simp⟩

/-- General classification of abnormal extremals (§§1.5, 2.5.2): along any `IsPMPExtremalOn 0`
trajectory on `[t₀, t₁]`, `ξ₂` is a negative constant, the control lies identically on one of the
two null rays `u₂ = -u₁` or `u₂ = u₁`, the Lorentzian length vanishes, and `q` traces one of the
two Gudermannian null curves through `q t₀`. -/
theorem abnormal_extremal_classification {q ξ u : ℝ → ℝ × ℝ} {t₀ t₁ : ℝ}
    (h : IsPMPExtremalOn 0 q ξ u t₀ t₁) :
    (∀ t ∈ Icc t₀ t₁, (ξ t).2 = (ξ t₀).2) ∧
      (ξ t₀).2 < 0 ∧
      objectiveELength u t₀ t₁ = 0 ∧
      objectiveJ u t₀ t₁ = 0 ∧
      ((∀ t ∈ Icc t₀ t₁, (ξ t).1 = (ξ t₀).2 / Real.cosh (q t).1 ∧ (u t).2 = -(u t).1 ∧
          (q t).2 - (q t₀).2 =
            -(Real.arctan (Real.sinh (q t).1) - Real.arctan (Real.sinh (q t₀).1))) ∨
        (∀ t ∈ Icc t₀ t₁, (ξ t).1 = -(ξ t₀).2 / Real.cosh (q t).1 ∧ (u t).2 = (u t).1 ∧
          (q t).2 - (q t₀).2 =
            Real.arctan (Real.sinh (q t).1) - Real.arctan (Real.sinh (q t₀).1))) := by
  rcases (isPMPExtremalOn_iff _ _ _ _ _ _).mp h with ⟨_, ht, hpt⟩
  have hξ2_const : ∀ t ∈ Icc t₀ t₁, (ξ t).2 = (ξ t₀).2 :=
    is_const_on_Icc_of_hasDerivWithinAt_zero ht fun t ht' ↦ (hpt t ht').2.2.2.1
  have hpt_max : ∀ t ∈ Icc t₀ t₁,
      ((ξ t).2 / Real.cosh (q t).1 = (ξ t).1 ∧ (ξ t).2 / Real.cosh (q t).1 < 0 ∧
          (u t).2 = -(u t).1) ∨
        ((ξ t).2 / Real.cosh (q t).1 = -(ξ t).1 ∧ (ξ t).2 / Real.cosh (q t).1 < 0 ∧
          (u t).2 = (u t).1) := fun t ht' ↦ by
    rcases hpt t ht' with ⟨hu, hnt, _, _, _, _, hmax⟩
    have hξne : ξ t ≠ (0, 0) := fun heq ↦
      hnt.elim (· (congrArg Prod.fst heq)) (·.elim (· (congrArg Prod.snd heq)) (· rfl))
    simpa [linHam1_apply, linHam2_apply] using
      (abnormal_pmpHam_max_eq_zero_and_control hξne hu hmax).2
  have hξ2_neg : (ξ t₀).2 < 0 := by
    have hch := Real.cosh_pos (q t₀).1
    rcases hpt_max t₀ (left_mem_Icc.mpr ht.le) with ⟨_, hd, _⟩ | ⟨_, hd, _⟩ <;>
      · have hm := mul_neg_of_neg_of_pos hd hch; rwa [div_mul_cancel₀ _ hch.ne'] at hm
  have hξ1_ne : ∀ t ∈ Icc t₀ t₁, (ξ t).1 ≠ 0 := fun t ht' ↦ by
    rcases hpt_max t ht' with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> linarith
  have hξ1_cont : ContinuousOn (fun s ↦ (ξ s).1) (Icc t₀ t₁) :=
    fun t ht' ↦ (hpt t ht').2.2.1.continuousWithinAt
  have hlen0 : ∀ t ∈ Icc t₀ t₁, (u t).1 ^ 2 - (u t).2 ^ 2 = 0 := fun t ht' ↦ by
    rcases hpt_max t ht' with ⟨_, _, hu2⟩ | ⟨_, _, hu2⟩ <;> rw [hu2] <;> ring
  have hEL : objectiveELength u t₀ t₁ = 0 := by
    rw [objectiveELength_eq, ← lintegral_zero (μ := volume.restrict (Icc t₀ t₁))]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht'
    rw [hlen0 t ht', Real.sqrt_zero, ENNReal.ofReal_zero]
  have hJ : objectiveJ u t₀ t₁ = 0 := by
    rw [objectiveJ_eq, intervalIntegral.integral_of_le ht.le]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht' ↦ by
      rw [hlen0 t (Ioc_subset_Icc_self ht'), Real.sqrt_zero]
  refine ⟨hξ2_const, hξ2_neg, hEL, hJ, ?_⟩
  have hsign : (∀ t ∈ Icc t₀ t₁, (ξ t).1 < 0) ∨ (∀ t ∈ Icc t₀ t₁, 0 < (ξ t).1) := by
    rcases lt_or_gt_of_ne (hξ1_ne t₀ (left_mem_Icc.mpr ht.le)) with hlt | hgt
    · refine Or.inl fun t ht' ↦ by_contra fun hge ↦ ?_
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht'.1
        (hξ1_cont.mono (Icc_subset_Icc_right ht'.2)) ⟨hlt.le, not_lt.mp hge⟩
      exact hξ1_ne s ⟨hs.1, hs.2.trans ht'.2⟩ hs0
    · refine Or.inr fun t ht' ↦ by_contra fun hle ↦ ?_
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht'.1
        (hξ1_cont.mono (Icc_subset_Icc_right ht'.2)) ⟨not_lt.mp hle, hgt.le⟩
      exact hξ1_ne s ⟨hs.1, hs.2.trans ht'.2⟩ hs0
  rcases hsign with hneg_all | hpos_all
  · left
    have hbr : ∀ t ∈ Icc t₀ t₁, (ξ t).1 = (ξ t₀).2 / Real.cosh (q t).1 ∧ (u t).2 = -(u t).1 :=
      fun t ht' ↦ (hpt_max t ht').elim (fun ⟨h1, _, hu2⟩ ↦ ⟨by rw [← h1, hξ2_const t ht'], hu2⟩)
        fun ⟨h1, h2, _⟩ ↦ by exfalso; linarith [hneg_all t ht']
    have hconst := is_const_on_Icc_of_hasDerivWithinAt_zero ht (f := fun t ↦
      (q t).2 + Real.arctan (Real.sinh (q t).1)) fun t ht' ↦ by
        have hs := (hpt t ht').2.2.2.2.2.1.add
          ((hasDerivAt_arctan_sinh (q t).1).comp_hasDerivWithinAt t (hpt t ht').2.2.2.2.1)
        rwa [show (u t).1 / Real.cosh (q t).1 + 1 / Real.cosh (q t).1 * (u t).2 = 0 by
          rw [(hbr t ht').2]; ring] at hs
    exact fun t ht' ↦ ⟨(hbr t ht').1, (hbr t ht').2, by linarith [hconst t ht']⟩
  · right
    have hbr : ∀ t ∈ Icc t₀ t₁, (ξ t).1 = -(ξ t₀).2 / Real.cosh (q t).1 ∧ (u t).2 = (u t).1 :=
      fun t ht' ↦ (hpt_max t ht').elim (fun ⟨h1, h2, _⟩ ↦ by exfalso; linarith [hpos_all t ht'])
        fun ⟨h1, _, hu2⟩ ↦ by rw [hξ2_const t ht'] at h1; exact ⟨by rw [neg_div]; linarith, hu2⟩
    have hconst := is_const_on_Icc_of_hasDerivWithinAt_zero ht (f := fun t ↦
      (q t).2 - Real.arctan (Real.sinh (q t).1)) fun t ht' ↦ by
        have hs := (hpt t ht').2.2.2.2.2.1.sub
          ((hasDerivAt_arctan_sinh (q t).1).comp_hasDerivWithinAt t (hpt t ht').2.2.2.2.1)
        rwa [show (u t).1 / Real.cosh (q t).1 - 1 / Real.cosh (q t).1 * (u t).2 = 0 by
          rw [(hbr t ht').2]; ring] at hs
    exact fun t ht' ↦ ⟨(hbr t ht').1, (hbr t ht').2, by linarith [hconst t ht']⟩

/-- Unit-`u₁` specialization: any abnormal extremal on `[0, t₁]` with `u₁ ≡ 1` coincides with
`abnormalCurveNeg (q 0)` or `abnormalCurvePos (q 0)`. -/
theorem abnormal_extremal_eq_explicit {q ξ u : ℝ → ℝ × ℝ} {t₁ : ℝ}
    (h : IsPMPExtremalOn 0 q ξ u 0 t₁) (hu1 : ∀ t ∈ Icc 0 t₁, (u t).1 = 1) :
    (∀ t ∈ Icc 0 t₁, q t = abnormalCurveNeg (q 0) t) ∨
      (∀ t ∈ Icc 0 t₁, q t = abnormalCurvePos (q 0) t) := by
  rcases (isPMPExtremalOn_iff _ _ _ _ _ _).mp h with ⟨_, ht, hpt⟩
  rcases (abnormal_extremal_classification h).2.2.2.2 with hneg | hpos
  · left
    have hθ := is_const_on_Icc_of_hasDerivWithinAt_zero ht (f := fun t ↦ (q t).1 + t) fun t ht' ↦ by
      have hd := (hpt t ht').2.2.2.2.1
      rw [(hneg t ht').2.1, hu1 t ht'] at hd
      have hs := hd.add (hasDerivAt_id t).hasDerivWithinAt
      rwa [show (-1 : ℝ) + 1 = 0 by ring] at hs
    intro t ht'; have hθt : (q t).1 = -t + (q 0).1 := by linarith [hθ t ht']
    exact Prod.ext (by simpa [abnormalCurveNeg_apply] using hθt)
      (by simp only [abnormalCurveNeg_apply, ← hθt]; linarith [(hneg t ht').2.2])
  · right
    have hθ := is_const_on_Icc_of_hasDerivWithinAt_zero ht (f := fun t ↦ (q t).1 - t) fun t ht' ↦ by
      have hd := (hpt t ht').2.2.2.2.1
      rw [(hpos t ht').2.1, hu1 t ht'] at hd
      have hs := hd.sub (hasDerivAt_id t).hasDerivWithinAt
      rwa [show (1 : ℝ) - 1 = 0 by ring] at hs
    intro t ht'; have hθt : (q t).1 = t + (q 0).1 := by linarith [hθ t ht']
    exact Prod.ext (by simpa [abnormalCurvePos_apply] using hθt)
      (by simp only [abnormalCurvePos_apply, ← hθt]; linarith [(hpos t ht').2.2])

/-! ### 3. Normal Maximality Condition (`ν = -1`, §§1.6, 2.6.1) -/

private theorem pmpHam_neg_one_eq (q ξ u : ℝ × ℝ) :
    pmpHam (-1) q ξ u = linHam1 q ξ * u.1 + linHam2 q ξ * u.2 + Real.sqrt (u.1 ^ 2 - u.2 ^ 2) := by
  simp [pmpHam_apply]

private theorem hyp_control_mem (ρ α : ℝ) (hρ : 0 < ρ) :
    (ρ * Real.cosh α, ρ * Real.sinh α) ∈ controlSet := by
  rw [mem_controlSet_iff]
  refine ⟨?_, mul_pos hρ (Real.cosh_pos α)⟩
  nlinarith [Real.cosh_sq_sub_sinh_sq α, sq_nonneg ρ]

private theorem hyp_control_sqrt (ρ α : ℝ) (hρ : 0 < ρ) :
    Real.sqrt ((ρ * Real.cosh α) ^ 2 - (ρ * Real.sinh α) ^ 2) = ρ := by
  have h1 : (ρ * Real.cosh α) ^ 2 - (ρ * Real.sinh α) ^ 2 = ρ ^ 2 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq α]
  rw [h1, Real.sqrt_sq hρ.le]

private theorem lorentz_cauchy_schwarz (β : ℝ) {u : ℝ × ℝ} (hu : u ∈ controlSet) :
    0 < Real.cosh β * u.1 - Real.sinh β * u.2 ∧
      Real.sqrt (u.1 ^ 2 - u.2 ^ 2) ≤ Real.cosh β * u.1 - Real.sinh β * u.2 ∧
      (Real.sqrt (u.1 ^ 2 - u.2 ^ 2) = Real.cosh β * u.1 - Real.sinh β * u.2 ↔
        Real.sinh β * u.1 = Real.cosh β * u.2) := by
  have habs := (mem_controlSet_iff_abs u).mp hu
  have hsh_lt : |Real.sinh β| < Real.cosh β :=
    abs_lt_of_sq_lt_sq (by linarith [Real.cosh_sq_sub_sinh_sq β]) (Real.cosh_pos β).le
  have hpos : 0 < Real.cosh β * u.1 - Real.sinh β * u.2 := by
    have h1 : Real.sinh β * u.2 ≤ |Real.sinh β| * |u.2| := by rw [← abs_mul]; exact le_abs_self _
    have h2 : |Real.sinh β| * |u.2| ≤ |Real.sinh β| * u.1 :=
      mul_le_mul_of_nonneg_left habs.1 (abs_nonneg _)
    linarith [mul_lt_mul_of_pos_right hsh_lt habs.2]
  have hident : (Real.cosh β * u.1 - Real.sinh β * u.2) ^ 2 - (u.1 ^ 2 - u.2 ^ 2) =
      (Real.sinh β * u.1 - Real.cosh β * u.2) ^ 2 := by nlinarith [Real.cosh_sq_sub_sinh_sq β]
  have hu_nn : 0 ≤ u.1 ^ 2 - u.2 ^ 2 := ((mem_controlSet_iff u).mp hu).1
  have hle_sq : u.1 ^ 2 - u.2 ^ 2 ≤ (Real.cosh β * u.1 - Real.sinh β * u.2) ^ 2 := by
    nlinarith [sq_nonneg (Real.sinh β * u.1 - Real.cosh β * u.2)]
  refine ⟨hpos, Real.sqrt_le_iff.mpr ⟨hpos.le, hle_sq⟩, ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩⟩
  · have hsq : u.1 ^ 2 - u.2 ^ 2 = (Real.cosh β * u.1 - Real.sinh β * u.2) ^ 2 := by
      rw [← heq, Real.sq_sqrt hu_nn]
    linarith [sq_eq_zero_iff.mp (show (Real.sinh β * u.1 - Real.cosh β * u.2) ^ 2 = 0 by linarith)]
  · have hsq : (Real.cosh β * u.1 - Real.sinh β * u.2) ^ 2 = u.1 ^ 2 - u.2 ^ 2 := by
      rw [show Real.sinh β * u.1 - Real.cosh β * u.2 = 0 by linarith, zero_pow two_ne_zero]
        at hident
      linarith
    rw [← hsq, Real.sqrt_sq hpos.le]

/-- Non-attainment in normal case when `h₁ ≥ 0`: `h_u^{-1} → +∞` along `u = (ρ, 0)` (§2.6.1). -/
theorem normal_pmpHam_unbounded_of_h1_nonneg {q ξ : ℝ × ℝ} (h1 : 0 ≤ linHam1 q ξ) (M : ℝ) :
    ∃ u ∈ controlSet, M < pmpHam (-1) q ξ u := by
  let ρ : ℝ := max 1 (M + 1)
  have hρ : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨(ρ, 0), by rw [mem_controlSet_iff]; exact ⟨by nlinarith, hρ⟩, ?_⟩
  rw [pmpHam_neg_one_eq]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, mul_zero, add_zero, Real.sqrt_sq hρ.le]
  nlinarith [le_max_right (1 : ℝ) (M + 1)]

/-- Non-attainment in normal case when `h₁² - h₂² ≤ 0` and `h₁ < 0` (§2.6.1, cases 3–5). -/
theorem normal_pmpHam_unbounded_of_sq_sub_nonpos {q ξ : ℝ × ℝ}
    (h1 : linHam1 q ξ < 0) (hle : linHam1 q ξ ^ 2 - linHam2 q ξ ^ 2 ≤ 0) (M : ℝ) :
    ∃ u ∈ controlSet, M < pmpHam (-1) q ξ u := by
  by_cases hlt : linHam1 q ξ ^ 2 - linHam2 q ξ ^ 2 < 0
  · have hsum : 0 < linHam1 q ξ + |linHam2 q ξ| := by
      have hsq : (-linHam1 q ξ) ^ 2 < |linHam2 q ξ| ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (linHam2 q ξ)]
    let ρ : ℝ := max 1 ((M + 1) / (linHam1 q ξ + |linHam2 q ξ|))
    have hρ : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hmul : M + 1 ≤ ρ * (linHam1 q ξ + |linHam2 q ξ|) :=
      (div_le_iff₀ hsum).mp (le_max_right _ _)
    by_cases h2 : 0 ≤ linHam2 q ξ
    · refine ⟨(ρ, ρ), by rw [mem_controlSet_iff]; exact ⟨by simp, hρ⟩, ?_⟩
      rw [pmpHam_neg_one_eq]; simp only [sub_self, Real.sqrt_zero, add_zero]
      rw [abs_of_nonneg h2] at hmul; linarith
    · push Not at h2
      refine ⟨(ρ, -ρ), by rw [mem_controlSet_iff]; exact ⟨by simp, hρ⟩, ?_⟩
      rw [pmpHam_neg_one_eq]; simp only [neg_sq, sub_self, Real.sqrt_zero, add_zero]
      rw [abs_of_neg h2] at hmul; linarith
  · have heq : linHam2 q ξ ^ 2 = linHam1 q ξ ^ 2 := by linarith
    let ρ : ℝ := max 1 (2 * M + 2)
    have hρ : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hρM : 2 * M + 2 ≤ ρ := le_max_right _ _
    have hneg1 : 0 < -linHam1 q ξ := by linarith
    have hcancel : linHam1 q ξ * (1 / (2 * (-linHam1 q ξ))) = -(1 / 2) := by
      rw [mul_one_div, mul_neg, div_neg, mul_comm (2 : ℝ), ← div_div, div_self h1.ne]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h2 | h2
    · let α : ℝ := Real.log (1 / (2 * (-linHam1 q ξ)))
      refine ⟨(ρ * Real.cosh α, ρ * Real.sinh α), hyp_control_mem ρ α hρ, ?_⟩
      rw [pmpHam_neg_one_eq, hyp_control_sqrt ρ α hρ, h2,
        show linHam1 q ξ * (ρ * Real.cosh α) + linHam1 q ξ * (ρ * Real.sinh α) + ρ =
          ρ * (1 + linHam1 q ξ * (Real.cosh α + Real.sinh α)) by ring,
        Real.cosh_add_sinh, Real.exp_log (by positivity), hcancel]
      linarith
    · let α : ℝ := Real.log (2 * (-linHam1 q ξ))
      refine ⟨(ρ * Real.cosh α, ρ * Real.sinh α), hyp_control_mem ρ α hρ, ?_⟩
      rw [pmpHam_neg_one_eq, hyp_control_sqrt ρ α hρ, h2,
        show linHam1 q ξ * (ρ * Real.cosh α) + -linHam1 q ξ * (ρ * Real.sinh α) + ρ =
          ρ * (1 + linHam1 q ξ * (Real.cosh α - Real.sinh α)) by ring,
        Real.cosh_sub_sinh, Real.exp_neg, Real.exp_log (by linarith), ← one_div, hcancel]
      linarith

private theorem exists_polar_of_h1_neg_sq_pos {h₁ h₂ : ℝ} (h1 : h₁ < 0)
    (hsq : 0 < h₁ ^ 2 - h₂ ^ 2) :
    ∃ r β : ℝ,
      0 < r ∧ r ^ 2 = h₁ ^ 2 - h₂ ^ 2 ∧ h₁ = -r * Real.cosh β ∧ h₂ = r * Real.sinh β := by
  let r : ℝ := Real.sqrt (h₁ ^ 2 - h₂ ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hsq
  have hr2 : r ^ 2 = h₁ ^ 2 - h₂ ^ 2 := Real.sq_sqrt hsq.le
  let β : ℝ := Real.arsinh (h₂ / r)
  have hsh : r * Real.sinh β = h₂ := by rw [Real.sinh_arsinh]; field_simp [hr.ne']
  have hch_sq : (r * Real.cosh β) ^ 2 = (-h₁) ^ 2 := by
    calc (r * Real.cosh β) ^ 2 = r ^ 2 * (1 + Real.sinh β ^ 2) := by rw [mul_pow, Real.cosh_sq']
      _ = r ^ 2 + (r * Real.sinh β) ^ 2 := by ring
      _ = (-h₁) ^ 2 := by rw [hr2, hsh]; ring
  have hch : r * Real.cosh β = -h₁ := by
    nlinarith [mul_pos hr (Real.cosh_pos β), sq_eq_sq_iff_eq_or_eq_neg.mp hch_sq]
  exact ⟨r, β, hr, hr2, by linarith, hsh.symm⟩

/-- Non-attainment in normal case when `h₁ < 0` and `0 < h₁² - h₂² < 1` (`r < 1`, §2.6.1). -/
theorem normal_pmpHam_unbounded_of_sq_sub_lt_one {q ξ : ℝ × ℝ}
    (h1 : linHam1 q ξ < 0) (hpos : 0 < linHam1 q ξ ^ 2 - linHam2 q ξ ^ 2)
    (hlt : linHam1 q ξ ^ 2 - linHam2 q ξ ^ 2 < 1) (M : ℝ) :
    ∃ u ∈ controlSet, M < pmpHam (-1) q ξ u := by
  obtain ⟨r, β, hr, hr2, hh1, hh2⟩ := exists_polar_of_h1_neg_sq_pos h1 hpos
  have hr_lt : r < 1 := by nlinarith
  let ρ : ℝ := max 1 ((M + 1) / (1 - r))
  have hρ : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨(ρ * Real.cosh β, ρ * Real.sinh β), hyp_control_mem ρ β hρ, ?_⟩
  rw [pmpHam_neg_one_eq, hyp_control_sqrt ρ β hρ, hh1, hh2,
    show -r * Real.cosh β * (ρ * Real.cosh β) + r * Real.sinh β * (ρ * Real.sinh β) + ρ =
      ρ * (1 - r * (Real.cosh β ^ 2 - Real.sinh β ^ 2)) by ring,
    Real.cosh_sq_sub_sinh_sq, mul_one]
  linarith [(div_le_iff₀ (by linarith : 0 < 1 - r)).mp (le_max_right (1 : ℝ) ((M + 1) / (1 - r)))]

/-- Non-attainment in normal case when `h₁ < 0` and `1 < h₁² - h₂²` (`r > 1`, §2.6.1):
`h_u^{-1} < 0` everywhere on `U` with supremum `0` unattained. -/
theorem normal_pmpHam_no_max_of_sq_sub_gt_one {q ξ : ℝ × ℝ}
    (h1 : linHam1 q ξ < 0) (hgt : 1 < linHam1 q ξ ^ 2 - linHam2 q ξ ^ 2) :
    ∀ u ∈ controlSet,
      pmpHam (-1) q ξ u < 0 ∧ ∃ u' ∈ controlSet, pmpHam (-1) q ξ u < pmpHam (-1) q ξ u' := by
  obtain ⟨r, β, hr, hr2, hh1, hh2⟩ := exists_polar_of_h1_neg_sq_pos h1 (by linarith)
  have hr_gt : 1 < r := by nlinarith
  intro u hu
  obtain ⟨hpos, hle, _⟩ := lorentz_cauchy_schwarz β hu
  have hneg : pmpHam (-1) q ξ u < 0 := by
    rw [pmpHam_neg_one_eq, hh1, hh2]; nlinarith
  refine ⟨hneg, ?_⟩
  let ε : ℝ := pmpHam (-1) q ξ u / (2 * (1 - r))
  have hε : 0 < ε := div_pos_of_neg_of_neg hneg (by linarith)
  refine ⟨(ε * Real.cosh β, ε * Real.sinh β), hyp_control_mem ε β hε, ?_⟩
  rw [pmpHam_neg_one_eq q ξ (ε * Real.cosh β, ε * Real.sinh β), hyp_control_sqrt ε β hε, hh1, hh2,
    show -r * Real.cosh β * (ε * Real.cosh β) + r * Real.sinh β * (ε * Real.sinh β) + ε =
      ε * (1 - r * (Real.cosh β ^ 2 - Real.sinh β ^ 2)) by ring,
    Real.cosh_sq_sub_sinh_sq, mul_one]
  have hhalf : ε * (1 - r) = pmpHam (-1) q ξ u / 2 := by
    dsimp only [ε]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (by linarith : 1 - r ≠ 0)]
  linarith

/-- Complete normal maximality classification (§§1.6, 2.6.1): `pmpHam (-1) q ξ` attains a maximum
on `U` iff `h₁ < 0` and `h₁² - h₂² = 1`. -/
theorem normal_pmpHam_max_exists_iff (q ξ : ℝ × ℝ) :
    (∃ u ∈ controlSet, ∀ u' ∈ controlSet, pmpHam (-1) q ξ u' ≤ pmpHam (-1) q ξ u) ↔
      linHam1 q ξ < 0 ∧ linHam1 q ξ ^ 2 - linHam2 q ξ ^ 2 = 1 := by
  constructor
  · rintro ⟨u, hu, hmax⟩
    by_cases h1 : 0 ≤ linHam1 q ξ
    · obtain ⟨u', hu', hgt⟩ := normal_pmpHam_unbounded_of_h1_nonneg h1 (pmpHam (-1) q ξ u)
      exact absurd hgt (not_lt.mpr (hmax u' hu'))
    · push Not at h1
      by_cases hsq : linHam1 q ξ ^ 2 - linHam2 q ξ ^ 2 ≤ 0
      · obtain ⟨u', hu', hgt⟩ :=
          normal_pmpHam_unbounded_of_sq_sub_nonpos h1 hsq (pmpHam (-1) q ξ u)
        exact absurd hgt (not_lt.mpr (hmax u' hu'))
      · push Not at hsq
        rcases lt_trichotomy (linHam1 q ξ ^ 2 - linHam2 q ξ ^ 2) 1 with hlt | heq | hgt
        · obtain ⟨u', hu', hgt'⟩ :=
            normal_pmpHam_unbounded_of_sq_sub_lt_one h1 hsq hlt (pmpHam (-1) q ξ u)
          exact absurd hgt' (not_lt.mpr (hmax u' hu'))
        · exact ⟨h1, heq⟩
        · obtain ⟨_, u', hu', hgt'⟩ := normal_pmpHam_no_max_of_sq_sub_gt_one h1 hgt u hu
          exact absurd hgt' (not_lt.mpr (hmax u' hu'))
  · rintro ⟨h1, hsq⟩
    obtain ⟨r, β, hr, hr2, hh1, hh2⟩ := exists_polar_of_h1_neg_sq_pos h1 (by linarith)
    have hr1 : r = 1 := by nlinarith
    rw [hr1] at hh1 hh2; simp only [one_mul, neg_one_mul] at hh1 hh2
    refine ⟨(Real.cosh β, Real.sinh β), by simpa using hyp_control_mem 1 β zero_lt_one,
      fun u' hu' ↦ ?_⟩
    rw [pmpHam_neg_one_eq, pmpHam_neg_one_eq, hh1, hh2, Real.cosh_sq_sub_sinh_sq, Real.sqrt_one]
    linarith [(lorentz_cauchy_schwarz β hu').2.1, Real.cosh_sq_sub_sinh_sq β]

/-- Hyperbolic-angle form of the normal maximality locus (§§1.6, 2.6.1). -/
theorem normal_maximality_locus_iff (q ξ : ℝ × ℝ) :
    (linHam1 q ξ < 0 ∧ linHam1 q ξ ^ 2 - linHam2 q ξ ^ 2 = 1) ↔
      ∃ β : ℝ, linHam1 q ξ = -Real.cosh β ∧ linHam2 q ξ = Real.sinh β := by
  constructor
  · rintro ⟨h1, hsq⟩
    obtain ⟨r, β, hr, hr2, hh1, hh2⟩ := exists_polar_of_h1_neg_sq_pos h1 (by linarith)
    have hr1 : r = 1 := by nlinarith
    exact ⟨β, by rw [hh1, hr1]; ring, by rw [hh2, hr1]; ring⟩
  · rintro ⟨β, hh1, hh2⟩
    exact ⟨by rw [hh1]; linarith [Real.cosh_pos β],
      by rw [hh1, hh2]; nlinarith [Real.cosh_sq_sub_sinh_sq β]⟩

/-- Characterization of normal maximizers (§§1.6, 2.6.1): when `h₁ = -cosh β` and `h₂ = sinh β`,
the maximum of `pmpHam (-1) q ξ` on `U` is `0`, achieved iff `u = (ρ cosh β, ρ sinh β)` for some
`ρ > 0`. -/
theorem normal_pmpHam_max_eq_zero_iff {q ξ u : ℝ × ℝ} {β : ℝ}
    (hh1 : linHam1 q ξ = -Real.cosh β) (hh2 : linHam2 q ξ = Real.sinh β)
    (hu : u ∈ controlSet) :
    (∀ u' ∈ controlSet, pmpHam (-1) q ξ u' ≤ pmpHam (-1) q ξ u) ↔
      pmpHam (-1) q ξ u = 0 ∧ ∃ ρ : ℝ, 0 < ρ ∧ u = (ρ * Real.cosh β, ρ * Real.sinh β) := by
  obtain ⟨_, hle, heq_iff⟩ := lorentz_cauchy_schwarz β hu
  have hval : pmpHam (-1) q ξ u =
      Real.sqrt (u.1 ^ 2 - u.2 ^ 2) - (Real.cosh β * u.1 - Real.sinh β * u.2) := by
    rw [pmpHam_neg_one_eq, hh1, hh2]; ring
  constructor
  · intro hmax
    have hge : 0 ≤ pmpHam (-1) q ξ u := by
      have h1 := hmax (Real.cosh β, Real.sinh β) (by simpa using hyp_control_mem 1 β zero_lt_one)
      rw [pmpHam_neg_one_eq, hh1, hh2, Real.cosh_sq_sub_sinh_sq, Real.sqrt_one] at h1
      nlinarith [Real.cosh_sq_sub_sinh_sq β]
    have h0 : pmpHam (-1) q ξ u = 0 := le_antisymm (by linarith) hge
    have hrel : Real.sinh β * u.1 = Real.cosh β * u.2 := heq_iff.mp (by linarith)
    let ρ : ℝ := u.1 / Real.cosh β
    refine ⟨h0, ρ, div_pos ((mem_controlSet_iff u).mp hu).2 (Real.cosh_pos β), Prod.ext ?_ ?_⟩
    · dsimp only [ρ]; field_simp [(Real.cosh_pos β).ne']
    · dsimp only [ρ]; field_simp [(Real.cosh_pos β).ne']; linarith
  · rintro ⟨h0, _, _, _⟩ u' hu'
    rw [h0, pmpHam_neg_one_eq, hh1, hh2]; linarith [(lorentz_cauchy_schwarz β hu').2.1]

/-! ### 4. First Integral and Hamiltonian ODE for Normal Extremals (§§1.6, 2.6.2) -/

private theorem eq_zero_of_cosh_eq_one {x : ℝ} (h : Real.cosh x = 1) : x = 0 :=
  Real.sinh_injective <| by
    rw [Real.sinh_zero]
    exact sq_eq_zero_iff.mp (by nlinarith [Real.cosh_sq_sub_sinh_sq x])

/-- Along any normal PMP extremal `IsPMPExtremalOn (-1) q ξ u t₀ t₁`, setting
`ψ(t) := arsinh (h₂(q(t), ξ(t)))` and `ρ(t) := √(u₁(t)² - u₂(t)²)`:
`ξ₂` is constant with `-(ξ t₀).2 ≥ 1`, `h₁ = -cosh ψ`, `h₂ = sinh ψ`, the first integral
`cosh ψ(t) * cosh θ(t) = -(ξ t₀).2` holds, and `(θ, φ, ψ)` satisfy the Hamiltonian ODE
(§§1.6, 2.6.2). -/
theorem normal_extremal_first_integral {q ξ u : ℝ → ℝ × ℝ} {t₀ t₁ : ℝ}
    (h : IsPMPExtremalOn (-1) q ξ u t₀ t₁) :
    let ψ : ℝ → ℝ := fun t ↦ Real.arsinh (linHam2 (q t) (ξ t))
    let ρ : ℝ → ℝ := fun t ↦ Real.sqrt ((u t).1 ^ 2 - (u t).2 ^ 2)
    (∀ t ∈ Icc t₀ t₁, (ξ t).2 = (ξ t₀).2) ∧
      1 ≤ -(ξ t₀).2 ∧
      ∀ t ∈ Icc t₀ t₁,
        linHam1 (q t) (ξ t) = -Real.cosh (ψ t) ∧
        linHam2 (q t) (ξ t) = Real.sinh (ψ t) ∧
        Real.cosh (ψ t) * Real.cosh (q t).1 = -(ξ t₀).2 ∧
        0 < ρ t ∧
        (u t).1 = ρ t * Real.cosh (ψ t) ∧
        (u t).2 = ρ t * Real.sinh (ψ t) ∧
        HasDerivWithinAt (fun s ↦ (q s).1) (ρ t * Real.sinh (ψ t)) (Icc t₀ t₁) t ∧
        HasDerivWithinAt (fun s ↦ (q s).2) (ρ t * Real.cosh (ψ t) / Real.cosh (q t).1)
          (Icc t₀ t₁) t ∧
        HasDerivWithinAt ψ (-ρ t * Real.cosh (ψ t) * Real.tanh (q t).1) (Icc t₀ t₁) t := by
  intro ψ ρ
  rcases (isPMPExtremalOn_iff _ _ _ _ _ _).mp h with ⟨_, ht, hpt⟩
  have hξ2_const : ∀ t ∈ Icc t₀ t₁, (ξ t).2 = (ξ t₀).2 :=
    is_const_on_Icc_of_hasDerivWithinAt_zero ht fun t ht' ↦ (hpt t ht').2.2.2.1
  have hpoint : ∀ t ∈ Icc t₀ t₁,
      linHam1 (q t) (ξ t) = -Real.cosh (ψ t) ∧ linHam2 (q t) (ξ t) = Real.sinh (ψ t) ∧
      Real.cosh (ψ t) * Real.cosh (q t).1 = -(ξ t₀).2 ∧ 0 < ρ t ∧
      (u t).1 = ρ t * Real.cosh (ψ t) ∧ (u t).2 = ρ t * Real.sinh (ψ t) := fun t ht' ↦ by
    rcases hpt t ht' with ⟨hu, _, _, _, _, _, hmax⟩
    have hloc := (normal_pmpHam_max_exists_iff (q t) (ξ t)).mp ⟨u t, hu, hmax⟩
    have hsh : linHam2 (q t) (ξ t) = Real.sinh (ψ t) := (Real.sinh_arsinh _).symm
    have hch : linHam1 (q t) (ξ t) = -Real.cosh (ψ t) := by
      have hsq : Real.cosh (ψ t) ^ 2 = (-linHam1 (q t) (ξ t)) ^ 2 := by
        have := Real.cosh_sq' (ψ t); rw [← hsh] at this; linarith [hloc.2]
      nlinarith [Real.cosh_pos (ψ t), hloc.1, sq_eq_sq_iff_eq_or_eq_neg.mp hsq]
    have hD : Real.cosh (ψ t) * Real.cosh (q t).1 = -(ξ t₀).2 := by
      have h1 : (ξ t₀).2 / Real.cosh (q t).1 = -Real.cosh (ψ t) := by
        rw [← hξ2_const t ht']; simpa [linHam1_apply] using hch
      linarith [(div_eq_iff (Real.cosh_pos (q t).1).ne').mp h1]
    obtain ⟨_, r, hr, hu_eq⟩ := (normal_pmpHam_max_eq_zero_iff hch hsh hu).mp hmax
    have hρ_eq : ρ t = r := by dsimp only [ρ]; rw [hu_eq]; exact hyp_control_sqrt r (ψ t) hr
    exact ⟨hch, hsh, hD, hρ_eq ▸ hr, hρ_eq ▸ congrArg Prod.fst hu_eq,
      hρ_eq ▸ congrArg Prod.snd hu_eq⟩
  have hD_ge : 1 ≤ -(ξ t₀).2 := by
    nlinarith [(hpoint t₀ (left_mem_Icc.mpr ht.le)).2.2.1,
      Real.one_le_cosh (ψ t₀), Real.one_le_cosh (q t₀).1]
  refine ⟨hξ2_const, hD_ge, fun t ht' ↦ ?_⟩
  rcases hpoint t ht' with ⟨hch, hsh, hD, hρ, hu1, hu2⟩
  refine ⟨hch, hsh, hD, hρ, hu1, hu2, by simpa [hu2] using (hpt t ht').2.2.2.2.1,
    by simpa [hu1] using (hpt t ht').2.2.2.2.2.1, ?_⟩
  have hcomp := (Real.hasDerivAt_arsinh (ξ t).1).comp_hasDerivWithinAt t (hpt t ht').2.2.1
  have heq : (Real.sqrt (1 + (ξ t).1 ^ 2))⁻¹ *
      ((ξ t).2 * (u t).1 * Real.sinh (q t).1 / Real.cosh (q t).1 ^ 2) =
      -ρ t * Real.cosh (ψ t) * Real.tanh (q t).1 := by
    have hsqrt : Real.sqrt (1 + (ξ t).1 ^ 2) = Real.cosh (ψ t) := by
      rw [show (ξ t).1 = Real.sinh (ψ t) by simpa [linHam2_apply] using hsh,
        ← Real.cosh_sq', Real.sqrt_sq (Real.cosh_pos _).le]
    rw [hsqrt, hξ2_const t ht', hu1, Real.tanh_eq_sinh_div_cosh,
      show (ξ t₀).2 = -(Real.cosh (ψ t) * Real.cosh (q t).1) by linarith]
    field_simp [(Real.cosh_pos (ψ t)).ne', (Real.cosh_pos (q t).1).ne']
  rwa [heq] at hcomp

/-- Case `D = 1` of the normal Hamiltonian system (§§1.6, 2.6.2): when `-(ξ t₀).2 = 1`, we have
`θ ≡ 0` and `ψ ≡ 0` on `[t₀, t₁]`; if moreover `u` has unit speed, then
`φ(t) = (t - t₀) + φ(t₀)`. -/
theorem normal_extremal_case_D_eq_one {q ξ u : ℝ → ℝ × ℝ} {t₀ t₁ : ℝ}
    (h : IsPMPExtremalOn (-1) q ξ u t₀ t₁) (hD : -(ξ t₀).2 = 1) :
    (∀ t ∈ Icc t₀ t₁, (q t).1 = 0 ∧ Real.arsinh (linHam2 (q t) (ξ t)) = 0) ∧
      ((∀ t ∈ Icc t₀ t₁, (u t).1 ^ 2 - (u t).2 ^ 2 = 1) →
        ∀ t ∈ Icc t₀ t₁, (q t).2 = (t - t₀) + (q t₀).2) := by
  have ht : t₀ < t₁ := ((isPMPExtremalOn_iff _ _ _ _ _ _).mp h).2.1
  have hfi := (normal_extremal_first_integral h).2.2
  have hzero : ∀ t ∈ Icc t₀ t₁, (q t).1 = 0 ∧ Real.arsinh (linHam2 (q t) (ξ t)) = 0 :=
    fun t ht' ↦ by
      have hprod : Real.cosh (Real.arsinh (linHam2 (q t) (ξ t))) * Real.cosh (q t).1 = 1 := by
        rw [(hfi t ht').2.2.1, hD]
      have h1 := Real.one_le_cosh (Real.arsinh (linHam2 (q t) (ξ t)))
      have h2 := Real.one_le_cosh (q t).1
      exact ⟨eq_zero_of_cosh_eq_one (by nlinarith), eq_zero_of_cosh_eq_one (by nlinarith)⟩
  refine ⟨hzero, fun hunit ↦ ?_⟩
  have hconst := is_const_on_Icc_of_hasDerivWithinAt_zero ht (f := fun t ↦ (q t).2 - t)
    fun t ht' ↦ by
      have hφ := (hfi t ht').2.2.2.2.2.2.2.1; dsimp only at hφ
      rw [hunit t ht', Real.sqrt_one, (hzero t ht').1, (hzero t ht').2, Real.cosh_zero,
        mul_one, div_one] at hφ
      have hs := hφ.sub (hasDerivAt_id t).hasDerivWithinAt
      rwa [show (1 : ℝ) - 1 = 0 by ring] at hs
  exact fun t ht' ↦ by linarith [hconst t ht']

/-! ### 5. Explicit Normal Extremals from `(0, 0)` and Global Smoothness (§§1.6, 2.6.3) -/

/-- Spacelike coordinate `θ(t) = arsinh (sinh ψ₀ * sin t)` of the normal extremal from `(0, 0)`. -/
def normalTheta (ψ₀ t : ℝ) : ℝ := Real.arsinh (Real.sinh ψ₀ * Real.sin t)

/-- Hyperbolic angle `ψ(t) = arsinh (sinh ψ₀ * cos t / √(1 + sinh² ψ₀ * sin² t))`. -/
def normalPsi (ψ₀ t : ℝ) : ℝ :=
  Real.arsinh (Real.sinh ψ₀ * Real.cos t / Real.sqrt (1 + Real.sinh ψ₀ ^ 2 * Real.sin t ^ 2))

/-- Timelike coordinate `φ(t) = ∫₀ᵗ cosh ψ₀ / (1 + sinh² ψ₀ * sin² τ) dτ`, smooth on `ℝ`. -/
def normalPhi (ψ₀ t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, Real.cosh ψ₀ / (1 + Real.sinh ψ₀ ^ 2 * Real.sin τ ^ 2)

/-- Explicit normal extremal trajectory `t ↦ (θ(t), φ(t))` from `(0, 0)` with angle `ψ₀`. -/
def normalCurve (ψ₀ t : ℝ) : ℝ × ℝ := (normalTheta ψ₀ t, normalPhi ψ₀ t)

/-- Unit-speed normal extremal control `u(t) = (cosh ψ(t), sinh ψ(t))`. -/
def normalControl (ψ₀ t : ℝ) : ℝ × ℝ := (Real.cosh (normalPsi ψ₀ t), Real.sinh (normalPsi ψ₀ t))

/-- Normal extremal costate `ξ(t) = (sinh ψ(t), -cosh ψ₀)`. -/
def normalCostate (ψ₀ t : ℝ) : ℝ × ℝ := (Real.sinh (normalPsi ψ₀ t), -Real.cosh ψ₀)

theorem normalTheta_def (ψ₀ : ℝ) :
    normalTheta ψ₀ = fun t ↦ Real.arsinh (Real.sinh ψ₀ * Real.sin t) := by rfl
theorem normalPsi_def (ψ₀ : ℝ) : normalPsi ψ₀ = fun t ↦
    Real.arsinh (Real.sinh ψ₀ * Real.cos t / Real.sqrt (1 + Real.sinh ψ₀ ^ 2 * Real.sin t ^ 2)) :=
  by rfl
theorem normalPhi_def (ψ₀ : ℝ) : normalPhi ψ₀ = fun t ↦
    ∫ τ in (0 : ℝ)..t, Real.cosh ψ₀ / (1 + Real.sinh ψ₀ ^ 2 * Real.sin τ ^ 2) := by rfl
theorem normalCurve_def (ψ₀ : ℝ) :
    normalCurve ψ₀ = fun t ↦ (normalTheta ψ₀ t, normalPhi ψ₀ t) := by rfl
theorem normalTheta_apply (ψ₀ t : ℝ) :
    normalTheta ψ₀ t = Real.arsinh (Real.sinh ψ₀ * Real.sin t) := by rfl
theorem normalPsi_apply (ψ₀ t : ℝ) : normalPsi ψ₀ t =
    Real.arsinh (Real.sinh ψ₀ * Real.cos t / Real.sqrt (1 + Real.sinh ψ₀ ^ 2 * Real.sin t ^ 2)) :=
  by rfl
theorem normalPhi_apply (ψ₀ t : ℝ) : normalPhi ψ₀ t =
    ∫ τ in (0 : ℝ)..t, Real.cosh ψ₀ / (1 + Real.sinh ψ₀ ^ 2 * Real.sin τ ^ 2) := by rfl
@[simp] theorem normalCurve_apply (ψ₀ t : ℝ) :
    normalCurve ψ₀ t = (normalTheta ψ₀ t, normalPhi ψ₀ t) := by rfl
@[simp] theorem normalControl_apply (ψ₀ t : ℝ) :
    normalControl ψ₀ t = (Real.cosh (normalPsi ψ₀ t), Real.sinh (normalPsi ψ₀ t)) := by rfl
@[simp] theorem normalCostate_apply (ψ₀ t : ℝ) :
    normalCostate ψ₀ t = (Real.sinh (normalPsi ψ₀ t), -Real.cosh ψ₀) := by rfl
@[simp] theorem normalTheta_zero (ψ₀ : ℝ) : normalTheta ψ₀ 0 = 0 := by simp [normalTheta_apply]
@[simp] theorem normalPsi_zero (ψ₀ : ℝ) : normalPsi ψ₀ 0 = ψ₀ := by simp [normalPsi_apply]
@[simp] theorem normalPhi_zero (ψ₀ : ℝ) : normalPhi ψ₀ 0 = 0 := by simp [normalPhi_apply]
theorem normalCurve_zero (ψ₀ : ℝ) : normalCurve ψ₀ 0 = (0, 0) := by simp

private theorem normalDenom_pos (ψ₀ t : ℝ) : 0 < 1 + Real.sinh ψ₀ ^ 2 * Real.sin t ^ 2 := by
  positivity

theorem sinh_normalTheta (ψ₀ t : ℝ) :
    Real.sinh (normalTheta ψ₀ t) = Real.sinh ψ₀ * Real.sin t := by
  rw [normalTheta_apply, Real.sinh_arsinh]

theorem cosh_normalTheta (ψ₀ t : ℝ) :
    Real.cosh (normalTheta ψ₀ t) = Real.sqrt (1 + Real.sinh ψ₀ ^ 2 * Real.sin t ^ 2) := by
  rw [normalTheta_apply, Real.cosh_arsinh, mul_pow]

theorem sinh_normalPsi (ψ₀ t : ℝ) :
    Real.sinh (normalPsi ψ₀ t) = Real.sinh ψ₀ * Real.cos t / Real.cosh (normalTheta ψ₀ t) := by
  rw [normalPsi_apply, Real.sinh_arsinh, cosh_normalTheta]

theorem cosh_normalPsi_mul_cosh_normalTheta (ψ₀ t : ℝ) :
    Real.cosh (normalPsi ψ₀ t) * Real.cosh (normalTheta ψ₀ t) = Real.cosh ψ₀ := by
  have hD := Real.cosh_pos (normalTheta ψ₀ t)
  have hsq : (Real.cosh (normalPsi ψ₀ t) * Real.cosh (normalTheta ψ₀ t)) ^ 2 =
      Real.cosh ψ₀ ^ 2 := by
    have h2 : Real.cosh (normalTheta ψ₀ t) ^ 2 = 1 + Real.sinh ψ₀ ^ 2 * Real.sin t ^ 2 := by
      rw [cosh_normalTheta, Real.sq_sqrt (normalDenom_pos ψ₀ t).le]
    rw [mul_pow, Real.cosh_sq', sinh_normalPsi]
    calc (1 + (Real.sinh ψ₀ * Real.cos t / Real.cosh (normalTheta ψ₀ t)) ^ 2) *
            Real.cosh (normalTheta ψ₀ t) ^ 2
        = Real.cosh (normalTheta ψ₀ t) ^ 2 + Real.sinh ψ₀ ^ 2 * Real.cos t ^ 2 := by
          field_simp [hD.ne']
      _ = 1 + Real.sinh ψ₀ ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by rw [h2]; ring
      _ = Real.cosh ψ₀ ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one, ← Real.cosh_sq']
  nlinarith [mul_pos (Real.cosh_pos (normalPsi ψ₀ t)) hD, Real.cosh_pos ψ₀,
    sq_eq_sq_iff_eq_or_eq_neg.mp hsq]

theorem cosh_normalPsi (ψ₀ t : ℝ) :
    Real.cosh (normalPsi ψ₀ t) = Real.cosh ψ₀ / Real.cosh (normalTheta ψ₀ t) :=
  eq_div_of_mul_eq (Real.cosh_pos _).ne' (cosh_normalPsi_mul_cosh_normalTheta ψ₀ t)

theorem hasDerivAt_normalTheta (ψ₀ t : ℝ) :
    HasDerivAt (normalTheta ψ₀) (Real.sinh (normalPsi ψ₀ t)) t := by
  rw [normalTheta_def]
  have h := (Real.hasDerivAt_arsinh (Real.sinh ψ₀ * Real.sin t)).comp t
    ((Real.hasDerivAt_sin t).const_mul (Real.sinh ψ₀))
  rwa [show (Real.sqrt (1 + (Real.sinh ψ₀ * Real.sin t) ^ 2))⁻¹ * (Real.sinh ψ₀ * Real.cos t) =
    Real.sinh (normalPsi ψ₀ t) by
      rw [sinh_normalPsi, cosh_normalTheta, mul_pow, div_eq_inv_mul, mul_comm]] at h

theorem hasDerivAt_normalPhi (ψ₀ t : ℝ) :
    HasDerivAt (normalPhi ψ₀)
      (Real.cosh (normalPsi ψ₀ t) / Real.cosh (normalTheta ψ₀ t)) t := by
  rw [normalPhi_def]
  have hc : Continuous (fun τ : ℝ ↦ Real.cosh ψ₀ / (1 + Real.sinh ψ₀ ^ 2 * Real.sin τ ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_const.mul (Real.continuous_sin.pow 2)))
      fun τ ↦ (normalDenom_pos ψ₀ τ).ne'
  have h := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt
  rwa [show Real.cosh ψ₀ / (1 + Real.sinh ψ₀ ^ 2 * Real.sin t ^ 2) =
    Real.cosh (normalPsi ψ₀ t) / Real.cosh (normalTheta ψ₀ t) by
      rw [cosh_normalPsi, div_div, ← sq, cosh_normalTheta,
        Real.sq_sqrt (normalDenom_pos ψ₀ t).le]] at h

theorem hasDerivAt_normalPsi (ψ₀ t : ℝ) :
    HasDerivAt (normalPsi ψ₀)
      (-Real.cosh (normalPsi ψ₀ t) * Real.tanh (normalTheta ψ₀ t)) t := by
  rw [normalPsi_def]
  have hd_pos := normalDenom_pos ψ₀ t
  set D : ℝ := Real.sqrt (1 + Real.sinh ψ₀ ^ 2 * Real.sin t ^ 2)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hd_pos
  have hnum : HasDerivAt (fun τ ↦ Real.sinh ψ₀ * Real.cos τ) (-(Real.sinh ψ₀ * Real.sin t)) t := by
    have h := (Real.hasDerivAt_cos t).const_mul (Real.sinh ψ₀)
    rwa [show Real.sinh ψ₀ * -Real.sin t = -(Real.sinh ψ₀ * Real.sin t) by ring] at h
  have hden : HasDerivAt (fun τ ↦ Real.sqrt (1 + Real.sinh ψ₀ ^ 2 * Real.sin τ ^ 2))
      (Real.sinh ψ₀ ^ 2 * Real.sin t * Real.cos t / D) t := by
    have hs2 : HasDerivAt (fun τ ↦ Real.sin τ ^ 2) (2 * Real.sin t * Real.cos t) t := by
      have h := (Real.hasDerivAt_sin t).pow 2
      rwa [show (2 : ℕ) * Real.sin t ^ (2 - 1) * Real.cos t = 2 * Real.sin t * Real.cos t by simp]
        at h
    have hin := (hs2.const_mul (Real.sinh ψ₀ ^ 2)).const_add 1
    have h := hin.sqrt hd_pos.ne'
    rwa [show Real.sinh ψ₀ ^ 2 * (2 * Real.sin t * Real.cos t) / (2 * D) =
      Real.sinh ψ₀ ^ 2 * Real.sin t * Real.cos t / D by ring] at h
  have hcomp := (Real.hasDerivAt_arsinh (Real.sinh ψ₀ * Real.cos t / D)).comp t
    (hnum.div hden hD_pos.ne')
  have heq : (Real.sqrt (1 + (Real.sinh ψ₀ * Real.cos t / D) ^ 2))⁻¹ *
      ((-(Real.sinh ψ₀ * Real.sin t) * D -
        Real.sinh ψ₀ * Real.cos t * (Real.sinh ψ₀ ^ 2 * Real.sin t * Real.cos t / D)) / D ^ 2) =
      -Real.cosh (normalPsi ψ₀ t) * Real.tanh (normalTheta ψ₀ t) := by
    have hsqrt_eq : Real.sqrt (1 + (Real.sinh ψ₀ * Real.cos t / D) ^ 2) = Real.cosh ψ₀ / D := by
      have hc : Real.cosh (normalPsi ψ₀ t) = Real.sqrt (1 + (Real.sinh ψ₀ * Real.cos t / D) ^ 2) :=
        by rw [normalPsi_apply, Real.cosh_arsinh]
      rw [← hc, cosh_normalPsi, cosh_normalTheta]
    rw [hsqrt_eq, cosh_normalPsi, Real.tanh_eq_sinh_div_cosh, sinh_normalTheta, cosh_normalTheta,
      show Real.sqrt (1 + Real.sinh ψ₀ ^ 2 * Real.sin t ^ 2) = D from rfl]
    have hD_add : -D ^ 2 - Real.sinh ψ₀ ^ 2 * Real.cos t ^ 2 = -Real.cosh ψ₀ ^ 2 := by
      have := Real.sq_sqrt hd_pos.le
      nlinarith [Real.sin_sq_add_cos_sq t, Real.cosh_sq' ψ₀]
    field_simp [hD_pos.ne', (Real.cosh_pos ψ₀).ne']; rw [hD_add]; ring
  rwa [heq] at hcomp

/-- Global `C^∞` smoothness of `normalTheta`, `normalPsi`, `normalPhi`, and `normalCurve`
(§§1.7, 2.7). -/
theorem contDiff_normalTheta (ψ₀ : ℝ) : ContDiff ℝ ∞ (normalTheta ψ₀) := by
  rw [normalTheta_def]; exact Real.contDiff_arsinh.comp (contDiff_const.mul Real.contDiff_sin)

theorem contDiff_normalPsi (ψ₀ : ℝ) : ContDiff ℝ ∞ (normalPsi ψ₀) := by
  rw [normalPsi_def]
  exact Real.contDiff_arsinh.comp <| (contDiff_const.mul Real.contDiff_cos).div
    ((contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.pow 2))).sqrt
      fun t ↦ (normalDenom_pos ψ₀ t).ne')
    fun t ↦ (Real.sqrt_pos.mpr (normalDenom_pos ψ₀ t)).ne'

theorem contDiff_normalPhi (ψ₀ : ℝ) : ContDiff ℝ ∞ (normalPhi ψ₀) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_normalPhi ψ₀ t).differentiableAt, ?_⟩
  rw [show deriv (normalPhi ψ₀) =
      fun t ↦ Real.cosh ψ₀ / (1 + Real.sinh ψ₀ ^ 2 * Real.sin t ^ 2) from funext fun t ↦ by
    rw [(hasDerivAt_normalPhi ψ₀ t).deriv, cosh_normalPsi, div_div, ← sq, cosh_normalTheta,
      Real.sq_sqrt (normalDenom_pos ψ₀ t).le]]
  exact contDiff_const.div (contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.pow 2)))
    fun t ↦ (normalDenom_pos ψ₀ t).ne'

theorem contDiff_normalCurve (ψ₀ : ℝ) : ContDiff ℝ ∞ (normalCurve ψ₀) :=
  (contDiff_normalTheta ψ₀).prodMk (contDiff_normalPhi ψ₀)

/-- `normalCurve ψ₀` is a unit-speed normal PMP extremal on `[0, t₁]` (`t₁ > 0`) (§§1.6–1.7). -/
theorem isPMPExtremalOn_normalCurve (ψ₀ : ℝ) {t₁ : ℝ} (ht : 0 < t₁) :
    IsPMPExtremalOn (-1) (normalCurve ψ₀) (normalCostate ψ₀) (normalControl ψ₀) 0 t₁ := by
  rw [isPMPExtremalOn_iff]; refine ⟨Or.inl rfl, ht, fun t _ ↦ ?_⟩
  have hu : normalControl ψ₀ t ∈ controlSet := by
    simpa [normalControl_apply] using hyp_control_mem 1 (normalPsi ψ₀ t) zero_lt_one
  have hh1 : linHam1 (normalCurve ψ₀ t) (normalCostate ψ₀ t) = -Real.cosh (normalPsi ψ₀ t) := by
    rw [linHam1_apply, normalCostate_apply, normalCurve_apply, neg_div, cosh_normalPsi]
  have hh2 : linHam2 (normalCurve ψ₀ t) (normalCostate ψ₀ t) = Real.sinh (normalPsi ψ₀ t) := by
    rw [linHam2_apply, normalCostate_apply]
  have hmax : ∀ u' ∈ controlSet,
      pmpHam (-1) (normalCurve ψ₀ t) (normalCostate ψ₀ t) u' ≤
        pmpHam (-1) (normalCurve ψ₀ t) (normalCostate ψ₀ t) (normalControl ψ₀ t) := by
    refine (normal_pmpHam_max_eq_zero_iff hh1 hh2 hu).mpr ⟨?_, 1, zero_lt_one, by simp⟩
    rw [pmpHam_neg_one_eq, hh1, hh2, normalControl_apply, Real.cosh_sq_sub_sinh_sq, Real.sqrt_one]
    nlinarith [Real.cosh_sq_sub_sinh_sq (normalPsi ψ₀ t)]
  have hξ1 : HasDerivAt (fun s ↦ (normalCostate ψ₀ s).1)
      ((normalCostate ψ₀ t).2 * (normalControl ψ₀ t).1 *
          Real.sinh (normalCurve ψ₀ t).1 / Real.cosh (normalCurve ψ₀ t).1 ^ 2) t := by
    have h := (Real.hasDerivAt_sinh (normalPsi ψ₀ t)).comp t (hasDerivAt_normalPsi ψ₀ t)
    rw [show (fun s ↦ (normalCostate ψ₀ s).1) = fun s ↦ Real.sinh (normalPsi ψ₀ s) from
      funext fun s ↦ rfl]
    have heq : Real.cosh (normalPsi ψ₀ t) *
        (-Real.cosh (normalPsi ψ₀ t) * Real.tanh (normalTheta ψ₀ t)) =
        (normalCostate ψ₀ t).2 * (normalControl ψ₀ t).1 *
          Real.sinh (normalCurve ψ₀ t).1 / Real.cosh (normalCurve ψ₀ t).1 ^ 2 := by
      simp only [normalCostate_apply, normalControl_apply, normalCurve_apply,
        Real.tanh_eq_sinh_div_cosh]
      field_simp [(Real.cosh_pos (normalTheta ψ₀ t)).ne']
      calc -(Real.cosh (normalPsi ψ₀ t) * Real.sinh (normalTheta ψ₀ t) *
              Real.cosh (normalTheta ψ₀ t))
          = -(Real.sinh (normalTheta ψ₀ t) *
              (Real.cosh (normalPsi ψ₀ t) * Real.cosh (normalTheta ψ₀ t))) := by ring
        _ = -(Real.sinh (normalTheta ψ₀ t) * Real.cosh ψ₀) := by
            rw [cosh_normalPsi_mul_cosh_normalTheta]
    rwa [heq] at h
  exact ⟨hu, Or.inr (Or.inr (by norm_num)), hξ1.hasDerivWithinAt,
    (hasDerivAt_const t (-Real.cosh ψ₀)).hasDerivWithinAt,
    (hasDerivAt_normalTheta ψ₀ t).hasDerivWithinAt,
    (hasDerivAt_normalPhi ψ₀ t).hasDerivWithinAt, hmax⟩

/-- `normalCurve ψ₀` is admissible with unit speed and Lorentzian length `t₁` (§§1.6–1.7). -/
theorem isAdmissibleControlOn_normalCurve (ψ₀ : ℝ) {t₁ : ℝ} (ht : 0 < t₁) :
    IsAdmissibleControlOn (normalCurve ψ₀) (normalControl ψ₀) 0 t₁ ∧
      (∀ t : ℝ, (normalControl ψ₀ t).1 ^ 2 - (normalControl ψ₀ t).2 ^ 2 = 1) ∧
      objectiveJ (normalControl ψ₀) 0 t₁ = t₁ ∧
      objectiveELength (normalControl ψ₀) 0 t₁ = ENNReal.ofReal t₁ := by
  have hunit : ∀ t : ℝ, (normalControl ψ₀ t).1 ^ 2 - (normalControl ψ₀ t).2 ^ 2 = 1 :=
    fun t ↦ Real.cosh_sq_sub_sinh_sq (normalPsi ψ₀ t)
  rw [isAdmissibleControlOn_iff, objectiveJ_eq, objectiveELength_eq]
  refine ⟨⟨ht, ((contDiff_normalCurve ψ₀).of_le (by simp)).contMDiff.contMDiffOn
    |>.isLocalLipschitzCurveOn (convex_Icc 0 t₁), Filter.Eventually.of_forall fun t ↦
      ⟨by rw [normalCurve_def, controlField_apply, normalControl_apply]
          exact (hasDerivAt_normalTheta ψ₀ t).prodMk (hasDerivAt_normalPhi ψ₀ t),
       by simpa [normalControl_apply] using hyp_control_mem 1 (normalPsi ψ₀ t) zero_lt_one⟩⟩,
    hunit, by simp, by simp⟩

/-! ### 6. Continuation Beyond `t = π / 2` and Piecewise `arctan-tan` Formula (§§1.7, 2.7) -/

/-- Exact `arctan-tan` formula for `normalPhi ψ₀` on `(-π / 2, π / 2)` (§§1.6–1.7, 2.6.3, 2.7). -/
theorem normalPhi_eq_arctan_tan (ψ₀ : ℝ) {t : ℝ} (ht : t ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    normalPhi ψ₀ t = Real.arctan (Real.cosh ψ₀ * Real.tan t) := by
  have hdiff : ∀ s ∈ Ioo (-Real.pi / 2) (Real.pi / 2),
      HasDerivAt (fun τ ↦ normalPhi ψ₀ τ - Real.arctan (Real.cosh ψ₀ * Real.tan τ)) 0 s := by
    intro s hs
    have hcos : Real.cos s ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩).ne'
    have htan : HasDerivAt (fun τ ↦ Real.cosh ψ₀ * Real.tan τ)
        (Real.cosh ψ₀ / Real.cos s ^ 2) s := by
      have h := (Real.hasDerivAt_tan hcos).const_mul (Real.cosh ψ₀)
      rwa [show Real.cosh ψ₀ * (1 / Real.cos s ^ 2) = Real.cosh ψ₀ / Real.cos s ^ 2 by ring] at h
    have hsub := (hasDerivAt_normalPhi ψ₀ s).sub
      ((Real.hasDerivAt_arctan (Real.cosh ψ₀ * Real.tan s)).comp s htan)
    have h0 : Real.cosh (normalPsi ψ₀ s) / Real.cosh (normalTheta ψ₀ s) -
        1 / (1 + (Real.cosh ψ₀ * Real.tan s) ^ 2) * (Real.cosh ψ₀ / Real.cos s ^ 2) = 0 := by
      rw [cosh_normalPsi, div_div, ← sq, cosh_normalTheta,
        Real.sq_sqrt (normalDenom_pos ψ₀ s).le, Real.tan_eq_sin_div_cos]
      have hden2 : 1 + (Real.cosh ψ₀ * (Real.sin s / Real.cos s)) ^ 2 ≠ 0 := by positivity
      field_simp [hcos, (normalDenom_pos ψ₀ s).ne', hden2]
      have heq : Real.cos s ^ 2 + Real.cosh ψ₀ ^ 2 * Real.sin s ^ 2 =
          1 + Real.sinh ψ₀ ^ 2 * Real.sin s ^ 2 := by
        rw [Real.cosh_sq' ψ₀]
        calc Real.cos s ^ 2 + (1 + Real.sinh ψ₀ ^ 2) * Real.sin s ^ 2
            = (Real.cos s ^ 2 + Real.sin s ^ 2) + Real.sinh ψ₀ ^ 2 * Real.sin s ^ 2 := by ring
          _ = 1 + Real.sinh ψ₀ ^ 2 * Real.sin s ^ 2 := by rw [Real.cos_sq_add_sin_sq]
      rw [heq]; ring
    rwa [h0] at hsub
  have h0_mem : (0 : ℝ) ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (f := fun τ ↦ normalPhi ψ₀ τ - Real.arctan (Real.cosh ψ₀ * Real.tan τ))
    (fun r hr ↦ (hdiff r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hdiff r hr).deriv) ht h0_mem
  simp only [normalPhi_zero, Real.tan_zero, mul_zero, Real.arctan_zero, sub_zero] at h
  linarith

/-- Continuity limit `normalPhi ψ₀ (π / 2) = π / 2` (§2.7). -/
theorem normalPhi_pi_div_two (ψ₀ : ℝ) : normalPhi ψ₀ (Real.pi / 2) = Real.pi / 2 := by
  have hcont : Tendsto (normalPhi ψ₀) (𝓝[<] (Real.pi / 2)) (𝓝 (normalPhi ψ₀ (Real.pi / 2))) :=
    ((contDiff_normalPhi ψ₀).continuous.tendsto (Real.pi / 2)).mono_left nhdsWithin_le_nhds
  have hsin : Tendsto Real.sin (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
    have h := (Real.continuous_sin.tendsto (Real.pi / 2)).mono_left
      (nhdsWithin_le_nhds (s := Iio (Real.pi / 2)))
    rwa [Real.sin_pi_div_two] at h
  have hcos_0 : Tendsto Real.cos (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
      have h := (Real.continuous_cos.tendsto (Real.pi / 2)).mono_left
        (nhdsWithin_le_nhds (s := Iio (Real.pi / 2)))
      rwa [Real.cos_pi_div_two] at h) (by
        filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : (-Real.pi / 2) < Real.pi / 2)]
          with t ht
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩)
  have htan : Tendsto (fun t ↦ Real.cosh ψ₀ * Real.tan t) (𝓝[<] (Real.pi / 2)) atTop := by
    have hdiv : Tendsto Real.tan (𝓝[<] (Real.pi / 2)) atTop := by
      rw [show Real.tan = fun t ↦ Real.sin t * (Real.cos t)⁻¹ from funext fun t ↦ by
        rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]]
      exact Filter.Tendsto.pos_mul_atTop zero_lt_one hsin (tendsto_inv_nhdsGT_zero.comp hcos_0)
    exact Filter.Tendsto.const_mul_atTop (Real.cosh_pos ψ₀) hdiv
  have harc : Tendsto (fun t ↦ Real.arctan (Real.cosh ψ₀ * Real.tan t))
      (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp htan
  have heq : normalPhi ψ₀ =ᶠ[𝓝[<] (Real.pi / 2)]
      fun t ↦ Real.arctan (Real.cosh ψ₀ * Real.tan t) := by
    filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : (-Real.pi / 2) < Real.pi / 2)]
      with t ht
    exact normalPhi_eq_arctan_tan ψ₀ ht
  exact tendsto_nhds_unique hcont (harc.congr' heq.symm)

/-- Reflection symmetry `normalPhi ψ₀ (π - t) = normalPhi ψ₀ π - normalPhi ψ₀ t` (§2.7). -/
theorem normalPhi_pi_sub (ψ₀ t : ℝ) :
    normalPhi ψ₀ (Real.pi - t) = normalPhi ψ₀ Real.pi - normalPhi ψ₀ t := by
  have hd : ∀ τ : ℝ, HasDerivAt (fun s ↦ normalPhi ψ₀ (Real.pi - s) + normalPhi ψ₀ s) 0 τ :=
    fun τ ↦ by
      have h1 := ((hasDerivAt_normalPhi ψ₀ (Real.pi - τ)).comp τ
        ((hasDerivAt_id τ).const_sub Real.pi)).add (hasDerivAt_normalPhi ψ₀ τ)
      rwa [show Real.cosh (normalPsi ψ₀ (Real.pi - τ)) / Real.cosh (normalTheta ψ₀ (Real.pi - τ)) *
          (-1) + Real.cosh (normalPsi ψ₀ τ) / Real.cosh (normalTheta ψ₀ τ) = 0 by
        rw [cosh_normalPsi, cosh_normalPsi, div_div, div_div, ← sq, ← sq, cosh_normalTheta,
          cosh_normalTheta, Real.sq_sqrt (normalDenom_pos ψ₀ _).le,
          Real.sq_sqrt (normalDenom_pos ψ₀ _).le, Real.sin_pi_sub]; ring] at h1
  have h := is_const_of_deriv_eq_zero (f := fun s ↦ normalPhi ψ₀ (Real.pi - s) + normalPhi ψ₀ s)
    (fun τ ↦ (hd τ).differentiableAt) (fun τ ↦ (hd τ).deriv) t 0
  simp only [sub_zero, normalPhi_zero, add_zero] at h; linarith

/-- Value `normalPhi ψ₀ π = π` (§2.7). -/
theorem normalPhi_pi (ψ₀ : ℝ) : normalPhi ψ₀ Real.pi = Real.pi := by
  have h := normalPhi_pi_sub ψ₀ (Real.pi / 2)
  rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, normalPhi_pi_div_two] at h; linarith

/-- Quasi-periodicity `normalPhi ψ₀ (t + π) = normalPhi ψ₀ t + π` (§2.7). -/
theorem normalPhi_add_pi (ψ₀ t : ℝ) : normalPhi ψ₀ (t + Real.pi) = normalPhi ψ₀ t + Real.pi := by
  have hd : ∀ τ : ℝ, HasDerivAt (fun s ↦ normalPhi ψ₀ (s + Real.pi) - normalPhi ψ₀ s) 0 τ :=
    fun τ ↦ by
      have h1 := ((hasDerivAt_normalPhi ψ₀ (τ + Real.pi)).comp τ
        ((hasDerivAt_id τ).add_const Real.pi)).sub (hasDerivAt_normalPhi ψ₀ τ)
      rwa [show Real.cosh (normalPsi ψ₀ (τ + Real.pi)) / Real.cosh (normalTheta ψ₀ (τ + Real.pi)) *
          1 - Real.cosh (normalPsi ψ₀ τ) / Real.cosh (normalTheta ψ₀ τ) = 0 by
        rw [cosh_normalPsi, cosh_normalPsi, div_div, div_div, ← sq, ← sq, cosh_normalTheta,
          cosh_normalTheta, Real.sq_sqrt (normalDenom_pos ψ₀ _).le,
          Real.sq_sqrt (normalDenom_pos ψ₀ _).le, Real.sin_add_pi, neg_sq]; ring] at h1
  have h := is_const_of_deriv_eq_zero (f := fun s ↦ normalPhi ψ₀ (s + Real.pi) - normalPhi ψ₀ s)
    (fun τ ↦ (hd τ).differentiableAt) (fun τ ↦ (hd τ).deriv) t 0
  simp only [zero_add, normalPhi_pi, normalPhi_zero, sub_zero] at h; linarith

/-- Integer quasi-periodicity `normalPhi ψ₀ (t + n * π) = normalPhi ψ₀ t + n * π` (§2.7). -/
theorem normalPhi_add_int_mul_pi (ψ₀ t : ℝ) (n : ℤ) :
    normalPhi ψ₀ (t + n * Real.pi) = normalPhi ψ₀ t + n * Real.pi := by
  refine Int.induction_on n (by simp) (fun k ih ↦ ?_) (fun k ih ↦ ?_)
  · push_cast at ih ⊢
    rw [show t + ((k : ℝ) + 1) * Real.pi = (t + k * Real.pi) + Real.pi by ring,
      normalPhi_add_pi, ih]; ring
  · push_cast at ih ⊢
    have h2 := normalPhi_add_pi ψ₀ (t + (-(k : ℝ) - 1) * Real.pi)
    rw [show t + (-(k : ℝ) - 1) * Real.pi + Real.pi = t + -(k : ℝ) * Real.pi by ring, ih] at h2
    linarith

theorem normalPhi_int_mul_pi (ψ₀ : ℝ) (n : ℤ) :
    normalPhi ψ₀ (n * Real.pi) = n * Real.pi := by
  simpa using normalPhi_add_int_mul_pi ψ₀ 0 n

theorem normalPhi_eq_half_pi_odd (ψ₀ : ℝ) (n : ℤ) :
    normalPhi ψ₀ ((2 * (n : ℝ) + 1) * Real.pi / 2) = (2 * (n : ℝ) + 1) * Real.pi / 2 := by
  rw [show (2 * (n : ℝ) + 1) * Real.pi / 2 = Real.pi / 2 + n * Real.pi by ring,
    normalPhi_add_int_mul_pi, normalPhi_pi_div_two]

/-- First-half continuation formula on `[nπ, (2n+1)π/2)` (§§1.7, 2.7). -/
theorem normalPhi_eq_first_half (ψ₀ : ℝ) (n : ℤ) {t : ℝ}
    (ht : t ∈ Ico ((n : ℝ) * Real.pi) ((2 * (n : ℝ) + 1) * Real.pi / 2)) :
    normalPhi ψ₀ t =
      (n : ℝ) * Real.pi + Real.arctan (Real.cosh ψ₀ * Real.tan (t - n * Real.pi)) := by
  rw [show t = (t - n * Real.pi) + n * Real.pi by ring, normalPhi_add_int_mul_pi,
    normalPhi_eq_arctan_tan ψ₀ ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩]; ring

/-- Second-half continuation formula on `((2n+1)π/2, (n+1)π]` (§§1.7, 2.7). -/
theorem normalPhi_eq_second_half (ψ₀ : ℝ) (n : ℤ) {t : ℝ}
    (ht : t ∈ Ioc ((2 * (n : ℝ) + 1) * Real.pi / 2) (((n : ℝ) + 1) * Real.pi)) :
    normalPhi ψ₀ t =
      ((n : ℝ) + 1) * Real.pi -
        Real.arctan (Real.cosh ψ₀ * Real.tan (((n : ℝ) + 1) * Real.pi - t)) := by
  rw [show t = (Real.pi - (((n : ℝ) + 1) * Real.pi - t)) + n * Real.pi by ring,
    normalPhi_add_int_mul_pi, normalPhi_pi_sub, normalPhi_pi,
    normalPhi_eq_arctan_tan ψ₀ ⟨by linarith [ht.2, Real.pi_pos], by linarith [ht.1]⟩]; ring

/-- Continuation on `(π / 2, π)` (§§1.7, 2.7): `φ(t) = π - arctan (cosh ψ₀ * tan (π - t))`. -/
theorem normalPhi_eq_pi_sub_arctan_tan (ψ₀ : ℝ) {t : ℝ} (ht : t ∈ Ioo (Real.pi / 2) Real.pi) :
    normalPhi ψ₀ t = Real.pi - Real.arctan (Real.cosh ψ₀ * Real.tan (Real.pi - t)) := by
  simpa using normalPhi_eq_second_half ψ₀ 0 ⟨by simpa using ht.1, by simpa using ht.2.le⟩

/-- Piecewise `arctan-tan` continuation formula for `φ(t)` on all of `ℝ`, resolving the removable
singularity at `t = (2n + 1)π / 2` by its continuous limit `(2n + 1)π / 2` (§§1.7, 2.7). -/
def normalPhiPiecewise (ψ₀ t : ℝ) : ℝ :=
  let n : ℤ := ⌊t / Real.pi⌋
  let r : ℝ := t - n * Real.pi
  if r < Real.pi / 2 then n * Real.pi + Real.arctan (Real.cosh ψ₀ * Real.tan r)
  else if r = Real.pi / 2 then (2 * (n : ℝ) + 1) * Real.pi / 2
  else ((n : ℝ) + 1) * Real.pi - Real.arctan (Real.cosh ψ₀ * Real.tan (((n : ℝ) + 1) * Real.pi - t))

theorem normalPhiPiecewise_def (ψ₀ : ℝ) :
    normalPhiPiecewise ψ₀ = fun t ↦
      let n : ℤ := ⌊t / Real.pi⌋
      let r : ℝ := t - n * Real.pi
      if r < Real.pi / 2 then n * Real.pi + Real.arctan (Real.cosh ψ₀ * Real.tan r)
      else if r = Real.pi / 2 then (2 * (n : ℝ) + 1) * Real.pi / 2
      else ((n : ℝ) + 1) * Real.pi -
        Real.arctan (Real.cosh ψ₀ * Real.tan (((n : ℝ) + 1) * Real.pi - t)) := by rfl

/-- Global agreement of `normalPhi` with `normalPhiPiecewise` for all `t ∈ ℝ` (§§1.7, 2.7). -/
theorem normalPhi_eq_piecewise (ψ₀ t : ℝ) : normalPhi ψ₀ t = normalPhiPiecewise ψ₀ t := by
  rw [normalPhiPiecewise]
  set n : ℤ := ⌊t / Real.pi⌋
  set r : ℝ := t - n * Real.pi
  have hlo : (n : ℝ) * Real.pi ≤ t := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le _)
  have hhi : t < ((n : ℝ) + 1) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one _)
  split_ifs with h1 h2
  · exact normalPhi_eq_first_half ψ₀ n ⟨hlo, by linarith⟩
  · rw [show t = (2 * (n : ℝ) + 1) * Real.pi / 2 by linarith, normalPhi_eq_half_pi_odd]
  · have hgt : Real.pi / 2 < r := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
    exact normalPhi_eq_second_half ψ₀ n ⟨by linarith, hhi.le⟩

/-! ### 7. Uniqueness of Normal Extremals from `(0, 0)` (§§1.6–1.7, 2.6.2–2.6.3) -/

private theorem normal_harmonic_deriv {q ξ u : ℝ → ℝ × ℝ} {t₀ t₁ : ℝ}
    (h : IsPMPExtremalOn (-1) q ξ u t₀ t₁) :
    let ψ : ℝ → ℝ := fun t ↦ Real.arsinh (linHam2 (q t) (ξ t))
    let ρ : ℝ → ℝ := fun t ↦ Real.sqrt ((u t).1 ^ 2 - (u t).2 ^ 2)
    let x : ℝ → ℝ := fun t ↦ Real.sinh (q t).1
    let y : ℝ → ℝ := fun t ↦ Real.cosh (q t).1 * Real.sinh (ψ t)
    ∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt x (ρ t * y t) (Icc t₀ t₁) t ∧
        HasDerivWithinAt y (-ρ t * x t) (Icc t₀ t₁) t := by
  intro ψ ρ x y t ht'
  rcases (normal_extremal_first_integral h).2.2 t ht' with ⟨_, _, _, _, _, _, hθ, _, hψ⟩
  refine ⟨?_, ?_⟩
  · have hx := (Real.hasDerivAt_sinh (q t).1).comp_hasDerivWithinAt t hθ
    rwa [show Real.cosh (q t).1 * (ρ t * Real.sinh (ψ t)) = ρ t * y t by dsimp only [y]; ring]
      at hx
  · dsimp only at hθ hψ
    have hy := ((Real.hasDerivAt_cosh (q t).1).comp_hasDerivWithinAt t hθ).mul
      ((Real.hasDerivAt_sinh (ψ t)).comp_hasDerivWithinAt t hψ)
    dsimp only [Function.comp_apply] at hy
    have heq : Real.sinh (q t).1 * (ρ t * Real.sinh (ψ t)) * Real.sinh (ψ t) +
        Real.cosh (q t).1 * (Real.cosh (ψ t) * (-ρ t * Real.cosh (ψ t) * Real.tanh (q t).1)) =
        -ρ t * x t := by
      dsimp only [x]; rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [(Real.cosh_pos (q t).1).ne']
      calc Real.sinh (q t).1 * ρ t * (Real.sinh (ψ t) ^ 2 - Real.cosh (ψ t) ^ 2)
          = -(Real.sinh (q t).1 * ρ t * (Real.cosh (ψ t) ^ 2 - Real.sinh (ψ t) ^ 2)) := by ring
        _ = -(Real.sinh (q t).1 * ρ t) := by rw [Real.cosh_sq_sub_sinh_sq, mul_one]
    dsimp only [ρ, ψ] at heq hy; rwa [heq] at hy

/-- Uniqueness of unit-speed normal extremals from `(0, 0)` (§§1.6–1.7, 2.6.3):
any normal PMP extremal on `[0, t₁]` starting at `(0, 0)` with `u₁² - u₂² = 1` coincides with
`normalCurve ψ₀` for `ψ₀ = arsinh (ξ 0).1`. -/
theorem normal_extremal_unique_unit_speed {q ξ u : ℝ → ℝ × ℝ} {t₁ : ℝ}
    (h : IsPMPExtremalOn (-1) q ξ u 0 t₁) (hq0 : q 0 = (0, 0))
    (hunit : ∀ t ∈ Icc 0 t₁, (u t).1 ^ 2 - (u t).2 ^ 2 = 1) :
    ∃ ψ₀ : ℝ, ∀ t ∈ Icc 0 t₁, q t = normalCurve ψ₀ t := by
  have ht : 0 < t₁ := ((isPMPExtremalOn_iff _ _ _ _ _ _).mp h).2.1
  let ψ : ℝ → ℝ := fun t ↦ Real.arsinh (linHam2 (q t) (ξ t))
  let ψ₀ : ℝ := ψ 0
  let s₀ : ℝ := Real.sinh ψ₀
  let x : ℝ → ℝ := fun t ↦ Real.sinh (q t).1
  let y : ℝ → ℝ := fun t ↦ Real.cosh (q t).1 * Real.sinh (ψ t)
  let E : ℝ → ℝ := fun t ↦ (x t - s₀ * Real.sin t) ^ 2 + (y t - s₀ * Real.cos t) ^ 2
  have hE0 : E 0 = 0 := by dsimp only [E, x, y, s₀, ψ₀]; rw [hq0]; simp
  have hE_const : ∀ t ∈ Icc 0 t₁, E t = E 0 :=
    is_const_on_Icc_of_hasDerivWithinAt_zero ht fun t ht' ↦ by
      obtain ⟨hx, hy⟩ := normal_harmonic_deriv h t ht'
      dsimp only at hx hy; rw [hunit t ht', Real.sqrt_one] at hx hy
      rw [one_mul] at hx; rw [neg_one_mul] at hy
      have h1 := hx.sub ((Real.hasDerivAt_sin t).const_mul s₀).hasDerivWithinAt
      have h2 := hy.sub (show HasDerivWithinAt (fun τ ↦ s₀ * Real.cos τ) (s₀ * -Real.sin t)
        (Icc 0 t₁) t from ((Real.hasDerivAt_cos t).const_mul s₀).hasDerivWithinAt)
      have hsq := (h1.pow 2).add (h2.pow 2)
      convert hsq using 1; simp; ring
  have hθ_eq : ∀ t ∈ Icc 0 t₁, (q t).1 = normalTheta ψ₀ t := fun t ht' ↦ by
    have hEt : E t = 0 := by rw [hE_const t ht', hE0]
    have hx_eq : x t = s₀ * Real.sin t := by
      linarith [sq_eq_zero_iff.mp (show (x t - s₀ * Real.sin t) ^ 2 = 0 by
        nlinarith [sq_nonneg (x t - s₀ * Real.sin t), sq_nonneg (y t - s₀ * Real.cos t)])]
    exact Real.sinh_injective (by simpa [x, s₀, sinh_normalTheta] using hx_eq)
  have hfi := normal_extremal_first_integral h
  have hD_eq : -(ξ 0).2 = Real.cosh ψ₀ := by
    have h0 : Real.cosh ψ₀ * Real.cosh (q 0).1 = -(ξ 0).2 :=
      (hfi.2.2 0 (left_mem_Icc.mpr ht.le)).2.2.1
    rw [hq0, Real.cosh_zero, mul_one] at h0; exact h0.symm
  have hφ_const := is_const_on_Icc_of_hasDerivWithinAt_zero ht (f := fun t ↦
    (q t).2 - normalPhi ψ₀ t) fun t ht' ↦ by
      have hφ := (hfi.2.2 t ht').2.2.2.2.2.2.2.1; dsimp only at hφ
      rw [hunit t ht', Real.sqrt_one, one_mul] at hφ
      have hsub := hφ.sub (hasDerivAt_normalPhi ψ₀ t).hasDerivWithinAt
      have hψ_eq : Real.cosh (ψ t) = Real.cosh ψ₀ / Real.cosh (normalTheta ψ₀ t) :=
        eq_div_of_mul_eq (Real.cosh_pos _).ne'
          (by rw [← hθ_eq t ht', (hfi.2.2 t ht').2.2.1, hD_eq])
      rwa [show Real.cosh (ψ t) / Real.cosh (q t).1 -
        Real.cosh (normalPsi ψ₀ t) / Real.cosh (normalTheta ψ₀ t) = 0 by
          rw [hθ_eq t ht', cosh_normalPsi, hψ_eq]; ring] at hsub
  refine ⟨ψ₀, fun t ht' ↦ Prod.ext (hθ_eq t ht') ?_⟩
  have hφt := hφ_const t ht'; rw [hq0, normalPhi_zero] at hφt
  simp only [normalCurve_apply]; linarith

private theorem ac_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : ℝ → E} {g : ℝ → F} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ (f t, g t)) a b := by
  have hadd : Tendsto (fun x : ℕ × (ℕ → ℝ × ℝ) ↦
      (∑ i ∈ Finset.range x.1, dist (f (x.2 i).1) (f (x.2 i).2)) +
        (∑ i ∈ Finset.range x.1, dist (g (x.2 i).1) (g (x.2 i).2)))
      (AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
        𝓟 (AbsolutelyContinuousOnInterval.disjWithin a b)) (𝓝 (0 + 0)) :=
    Filter.Tendsto.add hf hg
  rw [add_zero] at hadd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) fun x ↦ ?_
  dsimp only; rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦
    max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)

private theorem ac_comp_eq_of_ae_deriv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} (V : ℝ → E) {φ : E → ℝ} {a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hV : ∀ᵐ τ, τ ∈ uIoc a b → HasDerivAt γ (V τ) τ) (hφ : ContDiff ℝ 1 φ)
    (h0 : ∀ᵐ τ, τ ∈ uIoc a b → HasDerivAt (φ ∘ γ) 0 τ) : φ (γ b) = φ (γ a) := by
  have hftc := hγ.integral_fderiv_apply_eq_sub hV hφ
  have hint0 : ∫ τ in a..b, fderiv ℝ φ (γ τ) (V τ) = 0 := by
    refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
    filter_upwards [hV, h0] with τ hτ hτ0 hm
    exact ((hφ.differentiable one_ne_zero (γ τ)).hasFDerivAt.comp_hasDerivAt τ (hτ hm)).unique
      (hτ0 hm)
  linarith

/-- General reparametrized uniqueness of normal extremals from `(0, 0)` (§§1.6–1.7, 2.6.2–2.6.3):
any admissible normal PMP extremal `(q, u)` on `[0, t₁]` with `q 0 = (0, 0)` is a reparametrization
of `normalCurve ψ₀` by Lorentzian arc length `s(t) = ∫₀ᵗ √(u₁(τ)² - u₂(τ)²) dτ`. -/
theorem normal_extremal_unique_reparam {q ξ u : ℝ → ℝ × ℝ} {t₁ : ℝ}
    (hadm : IsAdmissibleControlOn q u 0 t₁) (h : IsPMPExtremalOn (-1) q ξ u 0 t₁)
    (hq0 : q 0 = (0, 0)) :
    ∃ ψ₀ : ℝ,
      (∀ t ∈ Icc 0 t₁,
        q t = normalCurve ψ₀ (∫ τ in (0 : ℝ)..t, Real.sqrt ((u τ).1 ^ 2 - (u τ).2 ^ 2))) ∧
      q t₁ = normalCurve ψ₀ (objectiveJ u 0 t₁) ∧
      0 < objectiveJ u 0 t₁ := by
  rcases (isAdmissibleControlOn_iff q u 0 t₁).mp hadm with ⟨ht, hlip, _⟩
  let ψ : ℝ → ℝ := fun t ↦ Real.arsinh (linHam2 (q t) (ξ t))
  let ψ₀ : ℝ := ψ 0
  let s₀ : ℝ := Real.sinh ψ₀
  let ρ : ℝ → ℝ := fun t ↦ Real.sqrt ((u t).1 ^ 2 - (u t).2 ^ 2)
  let s : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, ρ τ
  let x : ℝ → ℝ := fun t ↦ Real.sinh (q t).1
  let y : ℝ → ℝ := fun t ↦ Real.cosh (q t).1 * Real.sinh (ψ t)
  have hfi := normal_extremal_first_integral h
  have hD_eq : -(ξ 0).2 = Real.cosh ψ₀ := by
    have h0 : Real.cosh ψ₀ * Real.cosh (q 0).1 = -(ξ 0).2 :=
      (hfi.2.2 0 (left_mem_Icc.mpr ht.le)).2.2.1
    rw [hq0, Real.cosh_zero, mul_one] at h0; exact h0.symm
  have hq_cont : ContinuousOn q (Icc 0 t₁) := hlip.continuousOn
  have hφ_ac : AbsolutelyContinuousOnInterval (Prod.snd ∘ q) 0 t₁ :=
    hlip.absolutelyContinuousOnInterval_comp ht.le contDiff_snd.contMDiff
  have hφ_deriv_Ioo : ∀ t ∈ Ioo 0 t₁,
      HasDerivAt (Prod.snd ∘ q) (ρ t * Real.cosh (ψ t) / Real.cosh (q t).1) t := fun t ht' ↦
    (hfi.2.2 t (Ioo_subset_Icc_self ht')).2.2.2.2.2.2.2.1.hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
  have hρ_int : IntervalIntegrable ρ volume 0 t₁ := by
    have hc : ContinuousOn (fun t ↦ Real.cosh (q t).1 ^ 2 / Real.cosh ψ₀) (uIcc 0 t₁) := by
      rw [uIcc_of_le ht.le]
      exact ((Real.continuous_cosh.comp_continuousOn
        (continuous_fst.comp_continuousOn hq_cont)).pow 2).div_const _
    refine (hφ_ac.intervalIntegrable_deriv_of_finiteDimensional.mul_continuousOn hc).congr_ae ?_
    have hmem : ∀ᵐ t ∂(volume.restrict (uIoc 0 t₁)), t ∈ Ioo 0 t₁ := by
      rw [uIoc_of_le ht.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hmem] with t ht'
    rw [(hφ_deriv_Ioo t ht').deriv]
    have hprod : Real.cosh (ψ t) * Real.cosh (q t).1 = -(ξ 0).2 :=
      (hfi.2.2 t (Ioo_subset_Icc_self ht')).2.2.1
    field_simp [(Real.cosh_pos (q t).1).ne', (Real.cosh_pos (ψ t)).ne', (Real.cosh_pos ψ₀).ne']
    calc ρ t * Real.cosh (ψ t) * Real.cosh (q t).1
        = ρ t * (Real.cosh (ψ t) * Real.cosh (q t).1) := by ring
      _ = ρ t * Real.cosh ψ₀ := by rw [hprod, hD_eq]
  have hs_ac : AbsolutelyContinuousOnInterval s 0 t₁ :=
    hρ_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hx_ac : AbsolutelyContinuousOnInterval x 0 t₁ :=
    hlip.absolutelyContinuousOnInterval_comp ht.le (Real.contDiff_sinh.comp contDiff_fst).contMDiff
  have hy_ac : AbsolutelyContinuousOnInterval y 0 t₁ := by
    have hy_cont : ContinuousOn y (uIcc 0 t₁) := by
      rw [uIcc_of_le ht.le]; exact fun t ht' ↦ (normal_harmonic_deriv h t ht').2.continuousWithinAt
    have hy_deriv : ∀ t ∈ Ioo (min 0 t₁) (max 0 t₁) \ (∅ : Set ℝ), HasDerivAt y (-ρ t * x t) t :=
      fun t ht' ↦ by
        rw [min_eq_left ht.le, max_eq_right ht.le, sdiff_empty] at ht'
        exact (normal_harmonic_deriv h t (Ioo_subset_Icc_self ht')).2.hasDerivAt
          (Icc_mem_nhds ht'.1 ht'.2)
    have hxc : ContinuousOn x (uIcc 0 t₁) := by
      rw [uIcc_of_le ht.le]
      exact Real.continuous_sinh.comp_continuousOn (continuous_fst.comp_continuousOn hq_cont)
    exact hy_cont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
      hy_deriv (hρ_int.neg.mul_continuousOn hxc)
  have hs_ae : ∀ᵐ t, t ∈ uIcc 0 t₁ → HasDerivAt s (ρ t) t := by
    filter_upwards [hρ_int.ae_hasDerivAt_integral] with t ht' hm; exact ht' hm 0 left_mem_uIcc
  have hne_end : ∀ᵐ τ : ℝ, τ ≠ t₁ := by rw [ae_iff]; simp
  have hsub_of : ∀ {t : ℝ}, t ∈ Icc 0 t₁ → uIcc 0 t ⊆ uIcc 0 t₁ := fun ht' ↦ by
    rw [uIcc_of_le ht'.1, uIcc_of_le ht.le]; exact Icc_subset_Icc_right ht'.2
  have hθ_eq : ∀ t ∈ Icc 0 t₁, (q t).1 = normalTheta ψ₀ (s t) := fun t ht' ↦ by
    let γ : ℝ → ℝ × (ℝ × ℝ) := fun τ ↦ (x τ, (y τ, s τ))
    let φ : ℝ × (ℝ × ℝ) → ℝ := fun p ↦
      (p.1 - s₀ * Real.sin p.2.2) ^ 2 + (p.2.1 - s₀ * Real.cos p.2.2) ^ 2
    have hφ_cd : ContDiff ℝ 1 φ :=
      ((contDiff_fst.sub (contDiff_const.mul
        (Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)))).pow 2).add
      (((contDiff_fst.comp contDiff_snd).sub (contDiff_const.mul
        (Real.contDiff_cos.comp (contDiff_snd.comp contDiff_snd)))).pow 2)
    have hφt : φ (γ t) = φ (γ 0) :=
      ac_comp_eq_of_ae_deriv_zero (fun τ ↦ (ρ τ * y τ, (-ρ τ * x τ, ρ τ)))
        (ac_prodMk (hx_ac.mono (hsub_of ht'))
          (ac_prodMk (hy_ac.mono (hsub_of ht')) (hs_ac.mono (hsub_of ht'))))
        (by
          filter_upwards [hs_ae, hne_end] with τ hτs hτne hm
          rw [uIoc_of_le ht'.1] at hm
          have hIoo : τ ∈ Ioo 0 t₁ := ⟨hm.1, lt_of_le_of_ne (hm.2.trans ht'.2) hτne⟩
          obtain ⟨hx', hy'⟩ := normal_harmonic_deriv h τ (Ioo_subset_Icc_self hIoo)
          exact (hx'.hasDerivAt (Icc_mem_nhds hIoo.1 hIoo.2)).prodMk
            ((hy'.hasDerivAt (Icc_mem_nhds hIoo.1 hIoo.2)).prodMk
              (hτs (by rw [uIcc_of_le ht.le]; exact Ioo_subset_Icc_self hIoo))))
        hφ_cd
        (by
          filter_upwards [hs_ae, hne_end] with τ hτs hτne hm
          rw [uIoc_of_le ht'.1] at hm
          have hIoo : τ ∈ Ioo 0 t₁ := ⟨hm.1, lt_of_le_of_ne (hm.2.trans ht'.2) hτne⟩
          obtain ⟨hxw, hyw⟩ := normal_harmonic_deriv h τ (Ioo_subset_Icc_self hIoo)
          have hs' : HasDerivAt s (ρ τ) τ :=
            hτs (by rw [uIcc_of_le ht.le]; exact Ioo_subset_Icc_self hIoo)
          have h1 := (hxw.hasDerivAt (Icc_mem_nhds hIoo.1 hIoo.2)).sub
            (((Real.hasDerivAt_sin (s τ)).comp τ hs').const_mul s₀)
          have h2 := (hyw.hasDerivAt (Icc_mem_nhds hIoo.1 hIoo.2)).sub
            (((Real.hasDerivAt_cos (s τ)).comp τ hs').const_mul s₀)
          have hsq : HasDerivAt (φ ∘ γ) _ τ := (h1.pow 2).add (h2.pow 2)
          convert hsq using 1; simp; ring)
    have hφ0 : φ (γ 0) = 0 := by dsimp only [φ, γ, x, y, s, s₀, ψ₀]; rw [hq0]; simp
    rw [hφ0] at hφt
    have hx_eq : x t = s₀ * Real.sin (s t) := by
      dsimp only [φ, γ] at hφt
      linarith [sq_eq_zero_iff.mp (show (x t - s₀ * Real.sin (s t)) ^ 2 = 0 by
        nlinarith [sq_nonneg (x t - s₀ * Real.sin (s t)), sq_nonneg (y t - s₀ * Real.cos (s t))])]
    exact Real.sinh_injective (by simpa [x, s₀, sinh_normalTheta] using hx_eq)
  have hφ_eq : ∀ t ∈ Icc 0 t₁, (q t).2 = normalPhi ψ₀ (s t) := fun t ht' ↦ by
    let γ : ℝ → ℝ × ℝ := fun τ ↦ ((q τ).2, s τ)
    let φ : ℝ × ℝ → ℝ := fun p ↦ p.1 - normalPhi ψ₀ p.2
    have hφt : φ (γ t) = φ (γ 0) :=
      ac_comp_eq_of_ae_deriv_zero (fun τ ↦ (ρ τ * Real.cosh (ψ τ) / Real.cosh (q τ).1, ρ τ))
        (ac_prodMk (hφ_ac.mono (hsub_of ht')) (hs_ac.mono (hsub_of ht')))
        (by
          filter_upwards [hs_ae, hne_end] with τ hτs hτne hm
          rw [uIoc_of_le ht'.1] at hm
          have hIoo : τ ∈ Ioo 0 t₁ := ⟨hm.1, lt_of_le_of_ne (hm.2.trans ht'.2) hτne⟩
          exact (hφ_deriv_Ioo τ hIoo).prodMk
            (hτs (by rw [uIcc_of_le ht.le]; exact Ioo_subset_Icc_self hIoo)))
        (contDiff_fst.sub (((contDiff_normalPhi ψ₀).of_le (by simp)).comp contDiff_snd))
        (by
          filter_upwards [hs_ae, hne_end] with τ hτs hτne hm
          rw [uIoc_of_le ht'.1] at hm
          have hIoo : τ ∈ Ioo 0 t₁ := ⟨hm.1, lt_of_le_of_ne (hm.2.trans ht'.2) hτne⟩
          have hIcc : τ ∈ Icc 0 t₁ := Ioo_subset_Icc_self hIoo
          have hsub' := (hφ_deriv_Ioo τ hIoo).sub
            ((hasDerivAt_normalPhi ψ₀ (s τ)).comp τ (hτs (by rw [uIcc_of_le ht.le]; exact hIcc)))
          have hψ_eq : Real.cosh (ψ τ) = Real.cosh ψ₀ / Real.cosh (normalTheta ψ₀ (s τ)) :=
            eq_div_of_mul_eq (Real.cosh_pos _).ne'
              (by rw [← hθ_eq τ hIcc, (hfi.2.2 τ hIcc).2.2.1, hD_eq])
          rwa [show ρ τ * Real.cosh (ψ τ) / Real.cosh (q τ).1 -
            Real.cosh (normalPsi ψ₀ (s τ)) / Real.cosh (normalTheta ψ₀ (s τ)) * ρ τ = 0 by
              rw [hθ_eq τ hIcc, cosh_normalPsi, hψ_eq]; ring] at hsub')
    dsimp only [φ, γ, s] at hφt; rw [hq0] at hφt; simp only [intervalIntegral.integral_same,
      normalPhi_zero, sub_zero] at hφt; linarith
  have hJ_pos : 0 < objectiveJ u 0 t₁ := by
    rw [objectiveJ_eq, intervalIntegral.integral_of_le ht.le]
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp hρ_int)).mpr ?_
    have hsub : Ioc 0 t₁ ⊆ Function.support ρ := fun τ hτ ↦
      (hfi.2.2 τ (Ioc_subset_Icc_self hτ)).2.2.2.1.ne'
    rw [Set.inter_eq_right.mpr hsub, Real.volume_Ioc, ENNReal.ofReal_pos]; linarith
  exact ⟨ψ₀, fun t ht' ↦ Prod.ext (hθ_eq t ht') (hφ_eq t ht'),
    Prod.ext (hθ_eq t₁ (right_mem_Icc.mpr ht.le)) (hφ_eq t₁ (right_mem_Icc.mpr ht.le)), hJ_pos⟩

end Papers.arxiv_2407_07172

end
