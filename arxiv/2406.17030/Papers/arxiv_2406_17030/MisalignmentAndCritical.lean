/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Shiu, Flavio Tonioni, Hung V. Tran,
   "Analytic bounds on late-time axion-scalar cosmologies", arXiv:2406.17030 (v1),
   https://arxiv.org/abs/2406.17030. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2406_17030.Defs
public import Papers.arxiv_2406_17030.PhysicalBridge
public import Papers.arxiv_2406_17030.PrelimAndReparam

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Partial Coupling Misalignment, Critical Points, and Exact Scaling Solutions

Formalizes partial coupling misalignment bounds (Section 2.3, Appendix A.2.3), critical-point
classification (Appendix A.2.4, repaired Lemma 6 and Remarks 2–3), and exact power-law FLRW
scaling solutions (Section 4.1) from Shiu–Tonioni–Tran (`arXiv:2406.17030v1`), all verified
under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2406.17030v1`):
  - Section 2.3 (eq. 480, lines 472–515), Section 4.1 (eqs. 620–639, lines 616–651).
  - Appendix A.2.3 (lines 1071–1120), Appendix A.2.4 (lines 1123–1160).

## Formalization Notes

* Lemma 6 (`main.tex:1130-1143`) omits `couplingMatrix l * lInv = 1` (`p = n`),
  `0 < 1 + ∑ a r, c iStar a * lInv a r`, and `0 ≤ critWStarSq c lInv iStar r`.
* Section 4.1 (`main.tex:630`) omits `Real.exp ((1 / 2 : ℝ) * κ * ⟪lam r, φ₀⟫)` when `φ₀ ≠ 0`.
-/

public section

open Filter Set MeasureTheory
open scoped RealInnerProductSpace Matrix Topology

namespace Papers.arxiv_2406_17030

section PartialMisalignment

private lemma hasDerivWithinAt_x_coord {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) {t : ℝ} (ht : t ∈ Ici t₀) (a : Fin n) :
    HasDerivWithinAt (fun s ↦ x s a) (-(∑ i : Fin m, (y t i) ^ 2) * x t a +
      ∑ i : Fin m, (y t i) ^ 2 * c i a - ∑ r : Fin p, (w t r) ^ 2 * l r a) (Ici t₀) t := by
  refine ((EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp_hasDerivWithinAt t
    (hsol.hasDerivWithinAt_x ht)).congr_deriv ?_
  simp [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, Finset.sum_apply,
    WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul]

private lemma x_coord_deriv_ge_of_partialMisalignment {n m p : ℕ} (hm : 0 < m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    (x_t : EuclideanSpace ℝ (Fin n)) (w_t : Fin p → ℝ) (y_t : Fin m → ℝ)
    {a : Fin n} (hL : coordMax l a ≤ 0) :
    (-x_t a + (coordMin c a + coordMax l a)) * (∑ i : Fin m, (y_t i) ^ 2) ≤
      -(∑ i : Fin m, (y_t i) ^ 2) * x_t a + ∑ i : Fin m, (y_t i) ^ 2 * c i a -
        ∑ r : Fin p, (w_t r) ^ 2 * l r a := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hc : coordMin c a * ∑ i : Fin m, (y_t i) ^ 2 ≤ ∑ i : Fin m, (y_t i) ^ 2 * c i a := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      (mul_le_mul_of_nonneg_right (coordMin_le c i a) (sq_nonneg _)).trans_eq (mul_comm _ _)
  have hl : ∑ r : Fin p, (w_t r) ^ 2 * l r a ≤ coordMax l a * ∑ r : Fin p, (w_t r) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ ↦
      (mul_le_mul_of_nonneg_left (le_coordMax l r a) (sq_nonneg _)).trans_eq (mul_comm _ _)
  have hLy : coordMax l a * ∑ i : Fin m, (y_t i) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hL (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hLw : coordMax l a * ∑ r : Fin p, (w_t r) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hL (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  nlinarith

private lemma coord_le_one {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) {t : ℝ} (ht : t ∈ Ici t₀) (a : Fin n) : x t a ≤ 1 := by
  have hsq : (x t a) ^ 2 ≤ ‖x t‖ ^ 2 := EuclideanSpace.real_norm_sq_eq (x t) ▸
    Finset.single_le_sum (fun b _ ↦ sq_nonneg (x t b)) (Finset.mem_univ a)
  nlinarith [hsol.norm_x_le_one ht, norm_nonneg (x t)]

/-- Finite-time integrating-factor lower bound under partial coupling misalignment. -/
theorem x_ge_of_partialMisalignment {n m p : ℕ} (hm : 0 < m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) {a : Fin n} (hL : coordMax l a ≤ 0) {t : ℝ}
    (ht : t ∈ Ici t₀) : coordMin c a + coordMax l a +
      (x t₀ a - (coordMin c a + coordMax l a)) *
        Real.exp (-∫ s in t₀..t, ∑ i : Fin m, (y s i) ^ 2) ≤ x t a :=
  le_of_hasDerivWithinAt_ge_sub_mul
    ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp_continuousOn hsol.continuousOn_x)
    hsol.continuousOn_ySq (fun _ hs ↦ hasDerivWithinAt_x_coord hsol hs a)
    (fun s _ ↦ x_coord_deriv_ge_of_partialMisalignment hm (x s) (w s) (y s) hL) ht

/-- Asymptotic `liminf` lower bound `coordMin c a + coordMax l a ≤ liminf (x · a) atTop`. -/
theorem liminf_x_ge_of_partialMisalignment {n m p : ℕ} (hm : 0 < m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) {a : Fin n} (hL : coordMax l a ≤ 0)
    (hdiv : Tendsto (fun t ↦ ∫ s in t₀..t, ∑ i : Fin m, (y s i) ^ 2) atTop atTop) :
    coordMin c a + coordMax l a ≤ liminf (fun t ↦ x t a) atTop :=
  le_liminf_of_hasDerivWithinAt_ge_sub_mul
    ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp_continuousOn hsol.continuousOn_x)
    hsol.continuousOn_ySq (fun _ hs ↦ hasDerivWithinAt_x_coord hsol hs a)
    (fun s _ ↦ x_coord_deriv_ge_of_partialMisalignment hm (x s) (w s) (y s) hL) hdiv
    (fun _ hs ↦ coord_le_one hsol hs a)

/-- Strict partial coupling misalignment forces `∫_{t₀}^t ∑ i, (y s i)^2` to be bounded above. -/
theorem bddAbove_integral_ySq_of_partialMisalignment_strict {n m p : ℕ} (hm : 0 < m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y)
    (hex : ∃ a : Fin n, coordMax l a ≤ 0 ∧ 1 < coordMin c a + coordMax l a) :
    ∃ M : ℝ, ∀ t ∈ Ici t₀, ∫ s in t₀..t, ∑ i : Fin m, (y s i) ^ 2 ≤ M := by
  obtain ⟨a, hL, hcL⟩ := hex; let A := coordMin c a + coordMax l a
  refine ⟨Real.log ((A - x t₀ a) / (A - 1)), fun t ht ↦ ?_⟩
  let Φt := ∫ s in t₀..t, ∑ i : Fin m, (y s i) ^ 2
  have hexp_ge : A - 1 ≤ (A - x t₀ a) * Real.exp (-Φt) := by
    have := x_ge_of_partialMisalignment hm hsol hL ht; have := coord_le_one hsol ht a
    dsimp only [A, Φt] at *; linarith
  have hmul : (A - 1) * Real.exp Φt ≤ A - x t₀ a := by
    simpa [mul_assoc, ← Real.exp_add] using mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos Φt).le
  change Φt ≤ _; rw [← Real.log_exp Φt]
  exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀' (sub_pos.mpr hcL)).mpr hmul)

/-- Convergence `xiAut (x t) (w t) → 1` under partial coupling misalignment in rescaled time. -/
theorem tendsto_xiAut_one_of_partialMisalignment {n m p : ℕ} (hm : 0 < m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y)
    (hex : ∃ a : Fin n, coordMax l a ≤ 0 ∧ 1 ≤ coordMin c a + coordMax l a) :
    Tendsto (fun t ↦ xiAut (x t) (w t)) atTop (𝓝 1) := by
  obtain ⟨a, hL, hcL⟩ := hex
  rcases lt_or_eq_of_le hcL with hcL_lt | hcL_eq
  · exact tendsto_xiAut_one_of_bddAbove_integral hsol
      (bddAbove_integral_ySq_of_partialMisalignment_strict hm hsol ⟨a, hL, hcL_lt⟩).choose_spec
  · by_cases hbdd : ∃ M : ℝ, ∀ t ∈ Ici t₀, ∫ s in t₀..t, ∑ i : Fin m, (y s i) ^ 2 ≤ M
    · exact tendsto_xiAut_one_of_bddAbove_integral hsol hbdd.choose_spec
    · have hdiv : Tendsto (fun t ↦ ∫ s in t₀..t, ∑ i : Fin m, (y s i) ^ 2) atTop atTop := by
        rw [tendsto_atTop_atTop]; intro B; push Not at hbdd; obtain ⟨T, hT, hBT⟩ := hbdd B
        refine ⟨T, fun t ht ↦ ?_⟩
        have hy1 : IntervalIntegrable (fun s ↦ ∑ i : Fin m, (y s i) ^ 2) volume t₀ T :=
          (hsol.continuousOn_ySq.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
        have hy2 : IntervalIntegrable (fun s ↦ ∑ i : Fin m, (y s i) ^ 2) volume T t :=
          (hsol.continuousOn_ySq.mono (Icc_subset_Ici_self.trans
            (Ici_subset_Ici.mpr hT))).intervalIntegrable_of_Icc ht
        have hnn : 0 ≤ ∫ s in T..t, ∑ i : Fin m, (y s i) ^ 2 := intervalIntegral.integral_nonneg
          ht fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith [intervalIntegral.integral_add_adjacent_intervals hy1 hy2]
      have hexp : Tendsto (fun t ↦ Real.exp (-∫ s in t₀..t, ∑ i : Fin m, (y s i) ^ 2))
          atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr hdiv)
      have hlow_lim : Tendsto (fun t ↦ 1 + (x t₀ a - 1) *
          Real.exp (-∫ s in t₀..t, ∑ i : Fin m, (y s i) ^ 2)) atTop (𝓝 1) := by
        simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hexp.const_mul (x t₀ a - 1))
      have hx_lim : Tendsto (fun t ↦ x t a) atTop (𝓝 1) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds
          (eventually_ge_atTop t₀ |>.mono fun _ ht ↦
            hcL_eq ▸ x_ge_of_partialMisalignment hm hsol hL ht)
          (eventually_ge_atTop t₀ |>.mono fun _ ht ↦ coord_le_one hsol ht a)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa only [one_pow] using hx_lim.pow 2) tendsto_const_nhds
        (eventually_ge_atTop t₀ |>.mono fun t _ ↦ by
          rw [xiAut_def, EuclideanSpace.real_norm_sq_eq]
          have h1 := Finset.single_le_sum (fun b _ ↦ sq_nonneg (x t b)) (Finset.mem_univ a)
          linarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦ sq_nonneg (w t r)])
        (eventually_ge_atTop t₀ |>.mono fun _ ht ↦
          (norm_le_one_of_xiAut_add_sq_eq_one (hsol.sphere ht)).2.2.2)

/-- Autonomous-time version of `tendsto_xiAut_one_of_partialMisalignment`. -/
theorem tendsto_xiAut_one_of_partialMisalignment_aut {n m p : ℕ} (hm : 0 < m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ} {f : ℝ → ℝ}
    (hsol : IsAutonomousSol c l t₀ x w y f) (hf0 : 0 < f t₀)
    (hex : ∃ a : Fin n, coordMax l a ≤ 0 ∧ 1 ≤ coordMin c a + coordMax l a) :
    Tendsto (fun t ↦ xiAut (x t) (w t)) atTop (𝓝 1) :=
  (tendsto_comp_rescaledTime_iff hsol hf0).mpr
    (tendsto_xiAut_one_of_partialMisalignment hm (isRescaledSol_of_isAutonomousSol hsol hf0) hex)

/-- Physical FLRW kination limit `ε(t) → d - 1` under partial coupling misalignment. -/
theorem tendsto_flrwEps_sub_one_of_partialMisalignment {n m p : ℕ} (hm : 0 < m)
    {d κ : ℝ} {Λ : Fin m → ℝ} {γ : Fin m → EuclideanSpace ℝ (Fin n)}
    {lam : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} {H : ℝ → ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} {ζ : ℝ → Fin p → ℝ}
    (hsol : IsPhysicalFLRW d κ Λ γ lam t₀ H φ ζ)
    (hex : ∃ a : Fin n, coordMax lam a ≤ 0 ∧ gammaBound d ≤ coordMin γ a + coordMax lam a) :
    Tendsto (flrwEps t₀ H) atTop (𝓝 (d - 1)) := by
  have hd : 2 < d := hsol.1; have hgpos := gammaBound_pos hd
  have hginv : 0 ≤ (gammaBound d)⁻¹ := inv_nonneg.mpr hgpos.le
  obtain ⟨a, hlam_le, hgam_ge⟩ := hex
  have hc_min : coordMin (autC d γ) a = (gammaBound d)⁻¹ * coordMin γ a :=
    (congrArg (coordMin · a) (funext (autC_eq_inv_gammaBound_smul hd γ))).trans
      (coordMin_smul hm hginv γ a)
  have hl_max : coordMax (autL d lam) a = (gammaBound d)⁻¹ * coordMax lam a := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · have h0 : ∀ v : Fin 0 → EuclideanSpace ℝ (Fin n), coordMax v a = 0 := fun _ ↦ rfl
      rw [h0 (autL d lam), h0 lam, mul_zero]
    · exact (congrArg (coordMax · a) (funext (autL_eq_inv_gammaBound_smul hd lam))).trans
        (coordMax_smul hp hginv lam a)
  have hxi := tendsto_xiAut_one_of_partialMisalignment_aut hm
    (isAutonomousSol_of_isPhysicalFLRW hsol)
    (by rw [autF_def]; exact mul_pos (by linarith) (hsol.2.2.2.1 t₀ self_mem_Ici))
    ⟨a, by rw [hl_max]; exact mul_nonpos_of_nonneg_of_nonpos hginv hlam_le,
      by rw [hc_min, hl_max, ← mul_add, ← inv_mul_cancel₀ hgpos.ne']
         exact mul_le_mul_of_nonneg_left hgam_ge hginv⟩
  refine (by simpa only [mul_one] using hxi.const_mul (d - 1) : Tendsto (fun t ↦
    (d - 1) * xiAut (autX d κ t₀ H φ t) (autW d κ t₀ lam H φ ζ t)) atTop (𝓝 (d - 1))).congr'
    (eventually_ge_atTop t₀ |>.mono fun _ ht ↦ (flrwEps_eq_mul_xiAut hsol ht).symm)

end PartialMisalignment

section CriticalPoints

private lemma sum_left_inv_mul {n p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin n)}
    {vInv : Matrix (Fin n) (Fin p) ℝ} (hv_left : vInv * couplingMatrix v = 1)
    (g : Fin n → ℝ) (a : Fin n) : ∑ r : Fin p, v r a * ∑ b : Fin n, vInv b r * g b = g a := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hcol (b : Fin n) : ∑ r : Fin p, v r a * (vInv b r * g b) =
      (if b = a then 1 else 0) * g b := by
    have hm := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M b a) hv_left
    simp only [Matrix.mul_apply, couplingMatrix_apply, Matrix.one_apply] at hm
    simp_rw [mul_left_comm (v _ a) (vInv b _), ← mul_assoc, ← Finset.sum_mul, hm]
  simp [Finset.sum_congr rfl fun b _ ↦ hcol b]

private lemma sum_right_inv_sum {n p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin n)}
    {vInv : Matrix (Fin n) (Fin p) ℝ} (hv_right : couplingMatrix v * vInv = 1)
    (r : Fin p) : ∑ a : Fin n, (∑ s : Fin p, vInv a s) * v r a = 1 := by
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  have hrow (s : Fin p) : ∑ a : Fin n, vInv a s * v r a = if r = s then 1 else 0 := by
    have hm := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M r s) hv_right
    simp only [Matrix.mul_apply, couplingMatrix_apply, Matrix.one_apply] at hm
    simpa only [mul_comm] using hm
  simp [Finset.sum_congr rfl fun s _ ↦ hrow s]

/-- Critical-point potential square `(y_*^{i_*})^2` for a two-sided inverse `lInv` of `l`. -/
noncomputable def critYStarSq {n m p : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n))
    (lInv : Matrix (Fin n) (Fin p) ℝ) (iStar : Fin m) : ℝ :=
  (1 + ∑ a : Fin n, ∑ r : Fin p, c iStar a * lInv a r)⁻¹
/-- Definitional equation for `critYStarSq`. -/
theorem critYStarSq_def {n m p : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n))
    (lInv : Matrix (Fin n) (Fin p) ℝ) (iStar : Fin m) :
    critYStarSq c lInv iStar = (1 + ∑ a : Fin n, ∑ r : Fin p, c iStar a * lInv a r)⁻¹ := by rfl
/-- Positivity of `critYStarSq` when its denominator is positive. -/
theorem critYStarSq_pos {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {lInv : Matrix (Fin n) (Fin p) ℝ} {iStar : Fin m}
    (hdenom : 0 < 1 + ∑ a : Fin n, ∑ r : Fin p, c iStar a * lInv a r) :
    0 < critYStarSq c lInv iStar := by rw [critYStarSq_def]; exact inv_pos.mpr hdenom

/-- Critical-point scalar vector `x_*` with components `y_*^2 * ∑ r, lInv a r`. -/
noncomputable def critXStar {n m p : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n))
    (lInv : Matrix (Fin n) (Fin p) ℝ) (iStar : Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun a ↦ critYStarSq c lInv iStar * ∑ r : Fin p, lInv a r)
/-- Definitional equation for `critXStar`. -/
theorem critXStar_def {n m p : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n))
    (lInv : Matrix (Fin n) (Fin p) ℝ) (iStar : Fin m) : critXStar c lInv iStar =
      WithLp.toLp 2 (fun a ↦ critYStarSq c lInv iStar * ∑ r : Fin p, lInv a r) := by rfl
/-- Coordinate-wise evaluation of `critXStar`. -/
@[simp] theorem critXStar_apply {n m p : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n))
    (lInv : Matrix (Fin n) (Fin p) ℝ) (iStar : Fin m) (a : Fin n) :
    critXStar c lInv iStar a = critYStarSq c lInv iStar * ∑ r : Fin p, lInv a r := by rfl

/-- Critical-point axion square `(w_*^r)^2 = -y_*^2 * ∑ a, lInv a r * (x_* a - c iStar a)`. -/
noncomputable def critWStarSq {n m p : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n))
    (lInv : Matrix (Fin n) (Fin p) ℝ) (iStar : Fin m) (r : Fin p) : ℝ :=
  -critYStarSq c lInv iStar * ∑ a : Fin n, lInv a r * (critXStar c lInv iStar a - c iStar a)
/-- Definitional equation for `critWStarSq`. -/
theorem critWStarSq_def {n m p : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n))
    (lInv : Matrix (Fin n) (Fin p) ℝ) (iStar : Fin m) (r : Fin p) :
    critWStarSq c lInv iStar r = -critYStarSq c lInv iStar *
      ∑ a : Fin n, lInv a r * (critXStar c lInv iStar a - c iStar a) := by rfl

/-- Critical-point kinetic fraction `ξ_*` (equal to `1 / k_*`). -/
noncomputable def critXiStar {n m p : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n))
    (lInv : Matrix (Fin n) (Fin p) ℝ) (iStar : Fin m) : ℝ :=
  (∑ a : Fin n, ∑ r : Fin p, c iStar a * lInv a r) /
    (1 + ∑ a : Fin n, ∑ r : Fin p, c iStar a * lInv a r)
/-- Definitional equation for `critXiStar`. -/
theorem critXiStar_def {n m p : ℕ} (c : Fin m → EuclideanSpace ℝ (Fin n))
    (lInv : Matrix (Fin n) (Fin p) ℝ) (iStar : Fin m) :
    critXiStar c lInv iStar = (∑ a : Fin n, ∑ r : Fin p, c iStar a * lInv a r) /
      (1 + ∑ a : Fin n, ∑ r : Fin p, c iStar a * lInv a r) := by rfl
/-- Identity `critXiStar = 1 - critYStarSq` whenever the denominator is nonzero. -/
theorem critXiStar_eq_one_sub_critYStarSq {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {lInv : Matrix (Fin n) (Fin p) ℝ} {iStar : Fin m}
    (hdenom : 1 + ∑ a : Fin n, ∑ r : Fin p, c iStar a * lInv a r ≠ 0) :
    critXiStar c lInv iStar = 1 - critYStarSq c lInv iStar := by
  rw [critXiStar_def, critYStarSq_def]; field_simp [hdenom]; ring

/-- Critical-point friction evolution `f(t) = (ξ * (t - t₀) + f₀⁻¹)⁻¹`. -/
noncomputable def critF (f₀ ξ t₀ t : ℝ) : ℝ := (ξ * (t - t₀) + f₀⁻¹)⁻¹
/-- Definitional equation for `critF`. -/
theorem critF_def (f₀ ξ t₀ t : ℝ) : critF f₀ ξ t₀ t = (ξ * (t - t₀) + f₀⁻¹)⁻¹ := by rfl
/-- Initial value `critF f₀ ξ t₀ t₀ = f₀`. -/
@[simp] theorem critF_init (f₀ ξ t₀ : ℝ) : critF f₀ ξ t₀ t₀ = f₀ := by
  rw [critF_def, sub_self, mul_zero, zero_add, inv_inv]
/-- Positivity of `critF` on `[t₀, ∞)` for `f₀ > 0` and `ξ ≥ 0`. -/
theorem critF_pos {f₀ ξ t₀ t : ℝ} (hf₀ : 0 < f₀) (hξ : 0 ≤ ξ) (ht : t ∈ Ici t₀) :
    0 < critF f₀ ξ t₀ t := by
  rw [critF_def]; have ht0 : 0 ≤ t - t₀ := sub_nonneg.mpr ht
  exact inv_pos.mpr (by nlinarith [inv_pos.mpr hf₀])

/-- Evaluation of `xiAut` at the critical point `(critXStar, wStar)`. -/
theorem critXiStar_eq_xiAut {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {lInv : Matrix (Fin n) (Fin p) ℝ} {iStar : Fin m} {wStar : Fin p → ℝ}
    (hw : ∀ r : Fin p, (wStar r) ^ 2 = critWStarSq c lInv iStar r) :
    xiAut (critXStar c lInv iStar) wStar = critXiStar c lInv iStar := by
  have hwsum : ∑ r : Fin p, critWStarSq c lInv iStar r =
      -∑ a : Fin n, critXStar c lInv iStar a * (critXStar c lInv iStar a - c iStar a) := by
    simp_rw [critWStarSq_def, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]; refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [critXStar_apply, ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
  have hx_inner : ∑ a : Fin n, critXStar c lInv iStar a * c iStar a =
      critYStarSq c lInv iStar * ∑ a : Fin n, ∑ r : Fin p, c iStar a * lInv a r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [critXStar_apply, ← Finset.mul_sum]; ring
  rw [xiAut_def, Finset.sum_congr rfl (fun r _ ↦ hw r), hwsum, EuclideanSpace.real_norm_sq_eq,
    ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
    show ∑ a : Fin n, (critXStar c lInv iStar a ^ 2 - critXStar c lInv iStar a *
      (critXStar c lInv iStar a - c iStar a)) =
      ∑ a : Fin n, critXStar c lInv iStar a * c iStar a from
      Finset.sum_congr rfl fun a _ ↦ by ring,
    hx_inner, critYStarSq_def, critXiStar_def, div_eq_inv_mul]

private lemma crit_rhs_eq_zero {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {lInv : Matrix (Fin n) (Fin p) ℝ} {iStar : Fin m}
    {wStar : Fin p → ℝ} {yStar : Fin m → ℝ}
    (hl_left : lInv * couplingMatrix l = 1) (hl_right : couplingMatrix l * lInv = 1)
    (hdenom : 1 + ∑ a : Fin n, ∑ r : Fin p, c iStar a * lInv a r ≠ 0)
    (hw : ∀ r : Fin p, (wStar r) ^ 2 = critWStarSq c lInv iStar r)
    (hy : ∀ i : Fin m, (yStar i) ^ 2 = if i = iStar then critYStarSq c lInv iStar else 0) :
    (-(∑ i : Fin m, (yStar i) ^ 2) • critXStar c lInv iStar +
        ∑ i : Fin m, (yStar i) ^ 2 • c i - ∑ r : Fin p, (wStar r) ^ 2 • l r = 0) ∧
      (∀ r : Fin p, -(∑ i : Fin m, (yStar i) ^ 2) + ⟪l r, critXStar c lInv iStar⟫ = 0) ∧
      (1 - ∑ j : Fin m, (yStar j) ^ 2 - ⟪c iStar, critXStar c lInv iStar⟫ = 0) ∧
      (xiAut (critXStar c lInv iStar) wStar + ∑ i : Fin m, (yStar i) ^ 2 = 1) := by
  have hySq : ∑ i : Fin m, (yStar i) ^ 2 = critYStarSq c lInv iStar := by simp [hy]
  have hyc : ∑ i : Fin m, (yStar i) ^ 2 • c i = critYStarSq c lInv iStar • c iStar := by simp [hy]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext a; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, Finset.sum_apply,
      WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, PiLp.zero_apply, smul_eq_mul, hySq, hyc]
    rw [show ∑ r : Fin p, (wStar r) ^ 2 * l r a = -critYStarSq c lInv iStar *
      ∑ r : Fin p, l r a * ∑ b : Fin n, lInv b r * (critXStar c lInv iStar b - c iStar b) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by
        rw [hw r, critWStarSq_def]; ring, sum_left_inv_mul hl_left]; ring
  · intro r; rw [hySq, PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    rw [show ∑ a : Fin n, critXStar c lInv iStar a * l r a =
      critYStarSq c lInv iStar * ∑ a : Fin n, (∑ s : Fin p, lInv a s) * l r a by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by rw [critXStar_apply]; ring,
      sum_right_inv_sum hl_right r, mul_one, neg_add_cancel]
  · rw [hySq, PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    rw [show ∑ a : Fin n, critXStar c lInv iStar a * c iStar a =
      critYStarSq c lInv iStar * ∑ a : Fin n, ∑ r : Fin p, c iStar a * lInv a r by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by
        rw [critXStar_apply, ← Finset.mul_sum]; ring, critYStarSq_def]; field_simp [hdenom]; ring
  · rw [hySq, critXiStar_eq_xiAut hw, critXiStar_eq_one_sub_critYStarSq hdenom]; ring

/-- General critical-point theorem for any sign choices of `wStar` and `yStar`. -/
theorem isRescaledSol_criticalPoint_of_sq {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {lInv : Matrix (Fin n) (Fin p) ℝ} {iStar : Fin m} {t₀ : ℝ}
    {wStar : Fin p → ℝ} {yStar : Fin m → ℝ}
    (hl_left : lInv * couplingMatrix l = 1) (hl_right : couplingMatrix l * lInv = 1)
    (hdenom : 0 < 1 + ∑ a : Fin n, ∑ r : Fin p, c iStar a * lInv a r)
    (hw : ∀ r : Fin p, (wStar r) ^ 2 = critWStarSq c lInv iStar r)
    (hy : ∀ i : Fin m, (yStar i) ^ 2 = if i = iStar then critYStarSq c lInv iStar else 0) :
    IsRescaledSol c l t₀ (fun _ ↦ critXStar c lInv iStar) (fun _ ↦ wStar) (fun _ ↦ yStar) := by
  intro t _; obtain ⟨hx0, hw0, hy0, hsph⟩ := crit_rhs_eq_zero hl_left hl_right hdenom.ne' hw hy
  refine ⟨by simpa only [hx0] using hasDerivWithinAt_const t (Ici t₀) (critXStar c lInv iStar),
    fun r ↦ by simpa only [hw0 r, zero_mul] using hasDerivWithinAt_const t (Ici t₀) (wStar r),
    fun i ↦ ?_, hsph⟩
  by_cases hi : i = iStar
  · subst hi; simpa only [hy0, zero_mul] using hasDerivWithinAt_const t (Ici t₀) (yStar i)
  · have hyi0 : yStar i = 0 := sq_eq_zero_iff.mp (by rw [hy i]; simp [hi])
    simpa only [hyi0, mul_zero] using hasDerivWithinAt_const t (Ici t₀) (yStar i)

/-- Repaired critical-point solution of `IsRescaledSol` under two-sided inverse, positive
denominator, and nonnegative `critWStarSq`. -/
theorem isRescaledSol_criticalPoint {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {lInv : Matrix (Fin n) (Fin p) ℝ} {iStar : Fin m} (t₀ : ℝ)
    (hl_left : lInv * couplingMatrix l = 1) (hl_right : couplingMatrix l * lInv = 1)
    (hdenom : 0 < 1 + ∑ a : Fin n, ∑ r : Fin p, c iStar a * lInv a r)
    (hw_nonneg : ∀ r : Fin p, 0 ≤ critWStarSq c lInv iStar r) :
    IsRescaledSol c l t₀ (fun _ ↦ critXStar c lInv iStar)
      (fun _ r ↦ Real.sqrt (critWStarSq c lInv iStar r))
      (fun _ i ↦ if i = iStar then Real.sqrt (critYStarSq c lInv iStar) else 0) :=
  isRescaledSol_criticalPoint_of_sq hl_left hl_right hdenom (fun r ↦ Real.sq_sqrt (hw_nonneg r))
    (fun i ↦ by split_ifs <;> simp [Real.sq_sqrt (critYStarSq_pos hdenom).le])

/-- Repaired critical-point solution of `IsAutonomousSol` with friction evolution `critF`,
verified under standard Lean axioms. -/
theorem isAutonomousSol_criticalPoint {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {lInv : Matrix (Fin n) (Fin p) ℝ} {iStar : Fin m} {f₀ : ℝ} (hf₀ : 0 < f₀) (t₀ : ℝ)
    (hl_left : lInv * couplingMatrix l = 1) (hl_right : couplingMatrix l * lInv = 1)
    (hdenom : 0 < 1 + ∑ a : Fin n, ∑ r : Fin p, c iStar a * lInv a r)
    (hw_nonneg : ∀ r : Fin p, 0 ≤ critWStarSq c lInv iStar r) :
    IsAutonomousSol c l t₀ (fun _ ↦ critXStar c lInv iStar)
      (fun _ r ↦ Real.sqrt (critWStarSq c lInv iStar r))
      (fun _ i ↦ if i = iStar then Real.sqrt (critYStarSq c lInv iStar) else 0)
      (critF f₀ (critXiStar c lInv iStar) t₀) := by
  let wStar : Fin p → ℝ := fun r ↦ Real.sqrt (critWStarSq c lInv iStar r)
  let yStar : Fin m → ℝ := fun i ↦ if i = iStar then Real.sqrt (critYStarSq c lInv iStar) else 0
  have hw (r : Fin p) : (wStar r) ^ 2 = critWStarSq c lInv iStar r := Real.sq_sqrt (hw_nonneg r)
  have hy (i : Fin m) : (yStar i) ^ 2 = if i = iStar then critYStarSq c lInv iStar else 0 := by
    dsimp only [yStar]; split_ifs <;> simp [Real.sq_sqrt (critYStarSq_pos hdenom).le]
  have hxi_eq := critXiStar_eq_xiAut hw
  have hxi_nn : 0 ≤ critXiStar c lInv iStar := hxi_eq ▸ xiAut_nonneg _ _
  obtain ⟨hx0, hw0, hy0, hsph⟩ := crit_rhs_eq_zero hl_left hl_right hdenom.ne' hw hy
  intro t ht; refine ⟨(hasDerivWithinAt_const t (Ici t₀) _).congr_deriv
      (smul_eq_zero_of_right (critF f₀ (critXiStar c lInv iStar) t₀ t) hx0).symm,
    fun r ↦ (hasDerivWithinAt_const t (Ici t₀) _).congr_deriv
      (mul_eq_zero_of_left (mul_eq_zero_of_left (hw0 r) (wStar r)) _).symm,
    fun i ↦ ?_, ?_, hsph⟩
  · by_cases hi : i = iStar
    · subst hi; exact (hasDerivWithinAt_const t (Ici t₀) _).congr_deriv
        (mul_eq_zero_of_left (mul_eq_zero_of_left hy0 (yStar i)) _).symm
    · simpa [yStar, hi] using hasDerivWithinAt_const t (Ici t₀) (yStar i)
  · have hpos : 0 < critXiStar c lInv iStar * (t - t₀) + f₀⁻¹ := by
      have ht0 : 0 ≤ t - t₀ := sub_nonneg.mpr ht; nlinarith [inv_pos.mpr hf₀]
    have hlin : HasDerivWithinAt (fun s ↦ critXiStar c lInv iStar * (s - t₀) + f₀⁻¹)
        (critXiStar c lInv iStar) (Ici t₀) t := by
      simpa only [mul_one] using (((hasDerivAt_id' t).sub_const t₀).const_mul
        (critXiStar c lInv iStar)).add_const f₀⁻¹ |>.hasDerivWithinAt
    refine ((hlin.inv hpos.ne').congr (fun s _ ↦ (critF_def _ _ _ s).symm)
      (critF_def _ _ _ t).symm).congr_deriv ?_; rw [hxi_eq, critF_def]; field_simp [hpos.ne']

/-- Degenerate critical points with `y_* = 0` and `∃ r, w_* r ≠ 0` satisfy
`∑ r, (w_* r)^2 • l r = 0` and `⟪l r, x_*⟫ = 0`, forcing linear dependence and `rank < p`. -/
theorem remark2_y_zero_criticalPoint {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {wStar : Fin p → ℝ}
    (hsol : IsRescaledSol c l t₀ (fun _ ↦ xStar) (fun _ ↦ wStar) (fun _ _ ↦ 0))
    (hw : ∃ r : Fin p, wStar r ≠ 0) :
    (∑ r : Fin p, (wStar r) ^ 2 • l r = 0) ∧
      (∀ r : Fin p, wStar r ≠ 0 → ⟪l r, xStar⟫ = 0) ∧
      ¬ LinearIndependent ℝ l ∧ Matrix.rank (couplingMatrix l) < p := by
  have huniq := uniqueDiffOn_Ici t₀ t₀ self_mem_Ici
  have hx_eq : ∑ r : Fin p, (wStar r) ^ 2 • l r = 0 := by
    simpa [zero_pow] using huniq.eq_deriv (Ici t₀) (hsol.hasDerivWithinAt_x self_mem_Ici)
      (hasDerivWithinAt_const t₀ (Ici t₀) xStar)
  have hw_eq : ∀ r : Fin p, wStar r ≠ 0 → ⟪l r, xStar⟫ = 0 := fun r hr ↦ by
    have heq := huniq.eq_deriv (Ici t₀) (hsol.hasDerivWithinAt_w self_mem_Ici r)
      (hasDerivWithinAt_const t₀ (Ici t₀) (wStar r))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      neg_zero, zero_add, mul_eq_zero] at heq; exact heq.resolve_right hr
  obtain ⟨r₀, hr₀⟩ := hw
  refine ⟨hx_eq, hw_eq, Fintype.not_linearIndependent_iff.mpr
    ⟨fun r ↦ (wStar r) ^ 2, hx_eq, r₀, pow_ne_zero 2 hr₀⟩,
    lt_of_le_of_ne (Matrix.rank_le_height (couplingMatrix l)) fun heq ↦ ?_⟩
  obtain ⟨v, hv⟩ := (Matrix.mulVec_surjective_iff_rank_eq_card
    (M := couplingMatrix l)).mpr (by simpa using heq) (fun r ↦ (wStar r) ^ 2)
  have ha (a : Fin n) : ∑ r : Fin p, (wStar r) ^ 2 * l r a = 0 := by
    have h := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u a) hx_eq
    simp only [Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      PiLp.zero_apply] at h; exact h
  have hsum_zero : ∑ r : Fin p, (wStar r) ^ 2 * ((couplingMatrix l).mulVec v r) = 0 := by
    simp_rw [Matrix.mulVec, dotProduct, couplingMatrix_apply, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp_rw [← mul_assoc, ← Finset.sum_mul, ha a, zero_mul]
  rw [hv] at hsum_zero; dsimp only at hsum_zero
  have hsum_pos : 0 < ∑ r : Fin p, (wStar r) ^ 2 * (wStar r) ^ 2 :=
    Finset.sum_pos' (fun r _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      ⟨r₀, Finset.mem_univ r₀, mul_pos (sq_pos_of_ne_zero hr₀) (sq_pos_of_ne_zero hr₀)⟩
  linarith

/-- Characterization of `∀ r, ⟪l r, xStar⟫ = 0` via the kernel of `couplingMatrix l`. -/
theorem remark2_inner_zero_iff_mem_ker {n p : ℕ} (l : Fin p → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    (∀ r : Fin p, ⟪l r, xStar⟫ = 0) ↔
      xStar.ofLp ∈ LinearMap.ker (couplingMatrix l).mulVecLin := by
  rw [LinearMap.mem_ker, funext_iff]; refine forall_congr' fun r ↦ ?_
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Non-vacuity witness for `y_* = 0` critical points with `p = 2 > n = 1` and `rank < 2`. -/
theorem remark2_y_zero_witness (c : Fin 1 → EuclideanSpace ℝ (Fin 1)) (t₀ : ℝ) :
    let l : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun r ↦ WithLp.toLp 2 (fun _ ↦ if r = 0 then (1 : ℝ) else -1)
    let wStar : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / Real.sqrt 2
    IsRescaledSol c l t₀ (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) (fun _ ↦ wStar)
      (fun _ _ ↦ 0) ∧ (∃ r : Fin 2, wStar r ≠ 0) ∧ Matrix.rank (couplingMatrix l) < 2 := by
  intro l wStar; have hw0 : wStar 0 ≠ 0 := by simp [wStar]
  have hsol : IsRescaledSol c l t₀ (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) (fun _ ↦ wStar)
      (fun _ _ ↦ 0) := fun t _ ↦ ⟨by
    have hl0 : ∑ r : Fin 2, (wStar r) ^ 2 • l r = 0 := by ext a; simp [l, wStar, Fin.sum_univ_two]
    simpa [hl0] using hasDerivWithinAt_const t (Ici t₀) (0 : EuclideanSpace ℝ (Fin 1)),
    fun r ↦ by simpa using hasDerivWithinAt_const t (Ici t₀) (wStar r),
    fun _ ↦ by simpa using hasDerivWithinAt_const t (Ici t₀) (0 : ℝ),
    by rw [xiAut_def]; simp [wStar, Real.sq_sqrt zero_lt_two.le]⟩
  exact ⟨hsol, ⟨0, hw0⟩, (remark2_y_zero_criticalPoint hsol ⟨0, hw0⟩).2.2.2⟩

/-- Minimal non-geodesic critical point (`n = m = p = 1`) and `1/k_* ≤ c^2 ↔ l ≥ (1 - c^2)/c`. -/
theorem remark3_minimal_nongeodesic {c₀ l₀ : ℝ} (hc₀ : 0 < c₀) (hl₀ : 0 < l₀) (t₀ : ℝ) :
    let c : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ c₀)
    let l : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ l₀)
    let lInv : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ ↦ l₀⁻¹)
    critXStar c lInv 0 0 = 1 / (c₀ + l₀) ∧ critYStarSq c lInv 0 = l₀ / (c₀ + l₀) ∧
      critWStarSq c lInv 0 0 = (c₀ * (c₀ + l₀) - 1) / (c₀ + l₀) ^ 2 ∧
      critXiStar c lInv 0 = c₀ / (c₀ + l₀) ∧
      (critXiStar c lInv 0 ≤ c₀ ^ 2 ↔ (1 - c₀ ^ 2) / c₀ ≤ l₀) ∧
      ((1 - c₀ ^ 2) / c₀ ≤ l₀ → IsRescaledSol c l t₀ (fun _ ↦ critXStar c lInv 0)
          (fun _ r ↦ Real.sqrt (critWStarSq c lInv 0 r))
          (fun _ i ↦ if i = 0 then Real.sqrt (critYStarSq c lInv 0) else 0)) := by
  intro c l lInv; have hsum_pos : 0 < c₀ + l₀ := add_pos hc₀ hl₀
  have hdenom : 0 < 1 + ∑ a : Fin 1, ∑ r : Fin 1, c 0 a * lInv a r := by
    rw [show 1 + ∑ a : Fin 1, ∑ r : Fin 1, c 0 a * lInv a r = (l₀ + c₀) / l₀ by
      simp [c, lInv]; field_simp [hl₀.ne']]; exact div_pos (by linarith) hl₀
  have hy : critYStarSq c lInv 0 = l₀ / (c₀ + l₀) := by
    rw [critYStarSq_def]; simp [c, lInv]; field_simp [hl₀.ne', hsum_pos.ne']; ring
  have hx : critXStar c lInv 0 0 = 1 / (c₀ + l₀) := by
    rw [critXStar_apply, hy]; simp [lInv]; field_simp [hl₀.ne', hsum_pos.ne']
  have hw : critWStarSq c lInv 0 0 = (c₀ * (c₀ + l₀) - 1) / (c₀ + l₀) ^ 2 := by
    rw [critWStarSq_def]; simp [c, lInv, hy]; field_simp [hl₀.ne', hsum_pos.ne']; ring
  have hxi : critXiStar c lInv 0 = c₀ / (c₀ + l₀) := by
    rw [critXiStar_def]; simp [c, lInv]; field_simp [hl₀.ne', hsum_pos.ne']; ring
  have hiff : critXiStar c lInv 0 ≤ c₀ ^ 2 ↔ (1 - c₀ ^ 2) / c₀ ≤ l₀ := by
    rw [hxi, div_le_iff₀ hsum_pos, div_le_iff₀ hc₀]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  refine ⟨hx, hy, hw, hxi, hiff, fun hl_ge ↦ isRescaledSol_criticalPoint t₀
    (by ext a b; fin_cases a; fin_cases b; simp [l, lInv, Matrix.mul_apply, hl₀.ne'])
    (by ext r s; fin_cases r; fin_cases s; simp [l, lInv, Matrix.mul_apply, hl₀.ne']) hdenom ?_⟩
  intro r; fin_cases r; change 0 ≤ critWStarSq c lInv 0 0; rw [hw]
  exact div_nonneg (by linarith [(div_le_iff₀ hc₀).mp hl_ge]) (sq_nonneg _)

end CriticalPoints

section ExactScalingSolution

/-- Exact scaling exponent `ρ_* = (∑ a r, γ iStar a * lamInv a r)⁻¹`. -/
noncomputable def rhoStar {n m p : ℕ} (γ : Fin m → EuclideanSpace ℝ (Fin n))
    (lamInv : Matrix (Fin n) (Fin p) ℝ) (iStar : Fin m) : ℝ :=
  (∑ a : Fin n, ∑ r : Fin p, γ iStar a * lamInv a r)⁻¹
/-- Definitional equation for `rhoStar`. -/
theorem rhoStar_def {n m p : ℕ} (γ : Fin m → EuclideanSpace ℝ (Fin n))
    (lamInv : Matrix (Fin n) (Fin p) ℝ) (iStar : Fin m) :
    rhoStar γ lamInv iStar = (∑ a : Fin n, ∑ r : Fin p, γ iStar a * lamInv a r)⁻¹ := by rfl

/-- Constant slow-roll parameter `ε_* = (d - 1) / (1 + ρ)` of the exact scaling solution. -/
noncomputable def epsStar (d ρ : ℝ) : ℝ := (d - 1) / (1 + ρ)
/-- Definitional equation for `epsStar`. -/
theorem epsStar_def (d ρ : ℝ) : epsStar d ρ = (d - 1) / (1 + ρ) := by rfl
/-- Cosmic acceleration criterion `ε_* < 1 ↔ d - 2 < ρ` for `ρ > -1`. -/
theorem epsStar_lt_one_iff {d ρ : ℝ} (hρ : -1 < ρ) : epsStar d ρ < 1 ↔ d - 2 < ρ := by
  rw [epsStar_def, div_lt_one (by linarith)]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Unphysical negative regime `ε_* < 0` for `d > 1` and `ρ < -1`. -/
theorem epsStar_lt_zero_of_lt_neg_one {d ρ : ℝ} (hd : 1 < d) (hρ : ρ < -1) : epsStar d ρ < 0 := by
  rw [epsStar_def]; exact div_neg_of_pos_of_neg (by linarith) (by linarith)

/-- Squared axion-amplitude parameter `(υ_*^r)^2` of the exact physical scaling solution. -/
noncomputable def upsilonStarSq {n m p : ℕ} (d : ℝ)
    (γ : Fin m → EuclideanSpace ℝ (Fin n)) (lamInv : Matrix (Fin n) (Fin p) ℝ)
    (iStar : Fin m) (r : Fin p) : ℝ :=
  let ρ := rhoStar γ lamInv iStar
  ∑ a : Fin n, lamInv a r *
    (γ iStar a - 4 * ((d - 1) / (d - 2)) * (ρ / (1 + ρ)) * ∑ s : Fin p, lamInv a s)
/-- Definitional equation for `upsilonStarSq`. -/
theorem upsilonStarSq_def {n m p : ℕ} (d : ℝ) (γ : Fin m → EuclideanSpace ℝ (Fin n))
    (lamInv : Matrix (Fin n) (Fin p) ℝ) (iStar : Fin m) (r : Fin p) :
    upsilonStarSq d γ lamInv iStar r = ∑ a : Fin n, lamInv a r * (γ iStar a -
      4 * ((d - 1) / (d - 2)) * (rhoStar γ lamInv iStar / (1 + rhoStar γ lamInv iStar)) *
        ∑ s : Fin p, lamInv a s) := by rfl

/-- Power-law Hubble evolution `H_*(t) = H₀ * (t₀ / t)` of the exact scaling solution. -/
noncomputable def HExact (H₀ t₀ t : ℝ) : ℝ := H₀ * (t₀ / t)
/-- Definitional equation for `HExact`. -/
theorem HExact_def (H₀ t₀ t : ℝ) : HExact H₀ t₀ t = H₀ * (t₀ / t) := by rfl

/-- Logarithmic scalar trajectory `φ_*(t)` of the exact scaling solution. -/
noncomputable def phiExact {n p : ℕ} (κ : ℝ) (lamInv : Matrix (Fin n) (Fin p) ℝ)
    (ρ t₀ : ℝ) (φ₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun a ↦ φ₀ a + (2 * ρ / κ) * (∑ r : Fin p, lamInv a r) * Real.log (t / t₀))
/-- Definitional equation for `phiExact`. -/
theorem phiExact_def {n p : ℕ} (κ : ℝ) (lamInv : Matrix (Fin n) (Fin p) ℝ)
    (ρ t₀ : ℝ) (φ₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) : phiExact κ lamInv ρ t₀ φ₀ t =
      WithLp.toLp 2 (fun a ↦ φ₀ a + (2 * ρ / κ) * (∑ r : Fin p, lamInv a r) *
        Real.log (t / t₀)) := by rfl
/-- Coordinate-wise evaluation of `phiExact`. -/
@[simp] theorem phiExact_apply {n p : ℕ} (κ : ℝ) (lamInv : Matrix (Fin n) (Fin p) ℝ)
    (ρ t₀ : ℝ) (φ₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) (a : Fin n) :
    phiExact κ lamInv ρ t₀ φ₀ t a =
      φ₀ a + (2 * ρ / κ) * (∑ r : Fin p, lamInv a r) * Real.log (t / t₀) := by rfl

/-- Power-law axion trajectory `ζ_*(t)` including `Real.exp ((1 / 2 : ℝ) * κ * ⟪lam r, φ₀⟫)`. -/
noncomputable def zetaExact {n p : ℕ} (d κ : ℝ) (lam : Fin p → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (υ : Fin p → ℝ) (t₀ : ℝ) (φ₀ : EuclideanSpace ℝ (Fin n))
    (ζ₀ : Fin p → ℝ) (t : ℝ) (r : Fin p) : ℝ :=
  ζ₀ r + Real.exp ((1 / 2 : ℝ) * κ * ⟪lam r, φ₀⟫) *
    (Real.sqrt (1 + ρ) / (κ * Real.sqrt ρ)) * (Real.sqrt (d - 2) / Real.sqrt (d - 1)) *
    υ r * ((t / t₀) ^ ρ - 1)
/-- Definitional equation for `zetaExact`. -/
theorem zetaExact_def {n p : ℕ} (d κ : ℝ) (lam : Fin p → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (υ : Fin p → ℝ) (t₀ : ℝ) (φ₀ : EuclideanSpace ℝ (Fin n))
    (ζ₀ : Fin p → ℝ) (t : ℝ) (r : Fin p) :
    zetaExact d κ lam ρ υ t₀ φ₀ ζ₀ t r = ζ₀ r + Real.exp ((1 / 2 : ℝ) * κ * ⟪lam r, φ₀⟫) *
      (Real.sqrt (1 + ρ) / (κ * Real.sqrt ρ)) * (Real.sqrt (d - 2) / Real.sqrt (d - 1)) *
      υ r * ((t / t₀) ^ ρ - 1) := by rfl

private noncomputable def zetaAmp {n p : ℕ} (d κ : ℝ) (lam : Fin p → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (υ : Fin p → ℝ) (φ₀ : EuclideanSpace ℝ (Fin n)) (r : Fin p) : ℝ :=
  Real.exp ((1 / 2 : ℝ) * κ * ⟪lam r, φ₀⟫) *
    (Real.sqrt (1 + ρ) / (κ * Real.sqrt ρ)) * (Real.sqrt (d - 2) / Real.sqrt (d - 1)) * υ r

private lemma exactScaling_ht₀_pos {d H₀ ρ t₀ : ℝ} (hd : 2 < d) (hH₀ : 0 < H₀) (hρ : -1 < ρ)
    (ht₀ : t₀ = (epsStar d ρ * H₀)⁻¹) : 0 < t₀ := by
  have heps : 0 < epsStar d ρ := by rw [epsStar_def]; exact div_pos (by linarith) (by linarith)
  rw [ht₀]; exact inv_pos.mpr (mul_pos heps hH₀)
private lemma exactScaling_H_eq {d H₀ ρ t₀ t : ℝ} (hd : 2 < d) (hH₀ : 0 < H₀) (hρ : -1 < ρ)
    (ht₀ : t₀ = (epsStar d ρ * H₀)⁻¹) (ht : t ≠ 0) :
    HExact H₀ t₀ t = (1 + ρ) / ((d - 1) * t) := by
  rw [HExact_def, ht₀, epsStar_def]
  field_simp [hH₀.ne', ht, (show d - 1 ≠ 0 by linarith), (show 1 + ρ ≠ 0 by linarith)]
private lemma hasDerivWithinAt_HExact {H₀ t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t ∈ Ici t₀) :
    HasDerivWithinAt (HExact H₀ t₀) (-(H₀ * t₀) / t ^ 2) (Ici t₀) t :=
  (((hasDerivAt_inv (ht₀.trans_le ht).ne').const_mul (H₀ * t₀)).hasDerivWithinAt.congr
    (fun _ _ ↦ by rw [HExact_def]; ring) (by rw [HExact_def]; ring)).congr_deriv (by ring)
private lemma exp_add_mul_log {a b t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 < t) :
    Real.exp (a + b * Real.log (t / t₀)) = Real.exp a * (t / t₀) ^ b := by
  rw [Real.exp_add, mul_comm b, Real.rpow_def_of_pos (div_pos ht ht₀)]

private lemma phiExact_hasDeriv {n p : ℕ} (κ : ℝ) (lamInv : Matrix (Fin n) (Fin p) ℝ) (ρ : ℝ)
    {t₀ : ℝ} (φ₀ : EuclideanSpace ℝ (Fin n)) (ht₀ : 0 < t₀) (a : Fin n) {t : ℝ}
    (ht : t ∈ Ici t₀) :
    HasDerivWithinAt (fun s ↦ phiExact κ lamInv ρ t₀ φ₀ s a)
        ((2 * ρ / κ) * (∑ r : Fin p, lamInv a r) / t) (Ici t₀) t ∧
      HasDerivWithinAt (fun s ↦ derivWithin (fun u ↦ phiExact κ lamInv ρ t₀ φ₀ u a) (Ici t₀) s)
        (-((2 * ρ / κ) * ∑ r : Fin p, lamInv a r) / t ^ 2) (Ici t₀) t := by
  have h1 s (hs : s ∈ Ici t₀) : HasDerivWithinAt (fun u ↦ phiExact κ lamInv ρ t₀ φ₀ u a)
      ((2 * ρ / κ) * (∑ r : Fin p, lamInv a r) / s) (Ici t₀) s := by
    have hs_pos := ht₀.trans_le hs
    exact ((((((hasDerivAt_id' s).div_const t₀).log (div_pos hs_pos ht₀).ne').const_mul
      ((2 * ρ / κ) * ∑ r : Fin p, lamInv a r)).const_add (φ₀ a)).hasDerivWithinAt.congr
      (fun _ _ ↦ by rw [phiExact_apply]) (by rw [phiExact_apply])).congr_deriv
      (by field_simp [ht₀.ne', hs_pos.ne'])
  have heqOn : EqOn (fun s ↦ derivWithin (fun u ↦ phiExact κ lamInv ρ t₀ φ₀ u a) (Ici t₀) s)
      (fun s ↦ ((2 * ρ / κ) * ∑ r : Fin p, lamInv a r) * s⁻¹) (Ici t₀) := fun s hs ↦ by
    dsimp only; rw [(h1 s hs).derivWithin (uniqueDiffOn_Ici t₀ s hs), div_eq_mul_inv]
  exact ⟨h1 t ht, (((hasDerivAt_inv (ht₀.trans_le ht).ne').const_mul ((2 * ρ / κ) *
    ∑ r : Fin p, lamInv a r)).hasDerivWithinAt.congr heqOn (heqOn ht)).congr_deriv (by ring)⟩

private lemma zetaExact_hasDeriv {n p : ℕ} (d κ : ℝ) (lam : Fin p → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (υ : Fin p → ℝ) {t₀ : ℝ} (φ₀ : EuclideanSpace ℝ (Fin n)) (ζ₀ : Fin p → ℝ)
    (ht₀ : 0 < t₀) (r : Fin p) {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt (fun s ↦ zetaExact d κ lam ρ υ t₀ φ₀ ζ₀ s r)
        (zetaAmp d κ lam ρ υ φ₀ r * (ρ / t₀) * (t / t₀) ^ (ρ - 1)) (Ici t₀) t ∧
      HasDerivWithinAt
        (fun s ↦ derivWithin (fun u ↦ zetaExact d κ lam ρ υ t₀ φ₀ ζ₀ u r) (Ici t₀) s)
        (((ρ - 1) / t) * (zetaAmp d κ lam ρ υ φ₀ r * (ρ / t₀) * (t / t₀) ^ (ρ - 1)))
        (Ici t₀) t := by
  have h1 s (hs : s ∈ Ici t₀) : HasDerivWithinAt (fun u ↦ zetaExact d κ lam ρ υ t₀ φ₀ ζ₀ u r)
      (zetaAmp d κ lam ρ υ φ₀ r * (ρ / t₀) * (s / t₀) ^ (ρ - 1)) (Ici t₀) s :=
    ((((((hasDerivAt_id' s).div_const t₀).rpow_const (p := ρ)
      (Or.inl (div_pos (ht₀.trans_le hs) ht₀).ne')).sub_const 1).const_mul
      (zetaAmp d κ lam ρ υ φ₀ r)).const_add (ζ₀ r)).hasDerivWithinAt.congr
      (fun _ _ ↦ by rw [zetaExact_def, zetaAmp]) (by rw [zetaExact_def, zetaAmp])
      |>.congr_deriv (by ring)
  have ht_pos := ht₀.trans_le ht; have hdiv_pos : 0 < t / t₀ := div_pos ht_pos ht₀
  have heqOn : EqOn (fun s ↦ derivWithin (fun u ↦ zetaExact d κ lam ρ υ t₀ φ₀ ζ₀ u r) (Ici t₀) s)
      (fun s ↦ zetaAmp d κ lam ρ υ φ₀ r * (ρ / t₀) * (s / t₀) ^ (ρ - 1)) (Ici t₀) :=
    fun s hs ↦ (h1 s hs).derivWithin (uniqueDiffOn_Ici t₀ s hs)
  have hrpow := (((hasDerivAt_id' t).div_const t₀).rpow_const (p := ρ - 1)
    (Or.inl hdiv_pos.ne')).const_mul (zetaAmp d κ lam ρ υ φ₀ r * (ρ / t₀))
  refine ⟨h1 t ht, (hrpow.hasDerivWithinAt.congr heqOn (heqOn ht)).congr_deriv ?_⟩
  rw [sub_eq_add_neg (ρ - 1) 1, Real.rpow_add hdiv_pos, Real.rpow_neg_one, inv_div]
  field_simp [ht₀.ne', ht_pos.ne']

private lemma inner_lam_phiExact {n p : ℕ} (κ : ℝ) (lam : Fin p → EuclideanSpace ℝ (Fin n))
    {lamInv : Matrix (Fin n) (Fin p) ℝ} (hlam_right : couplingMatrix lam * lamInv = 1)
    (ρ t₀ : ℝ) (φ₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) (r : Fin p) :
    ⟪lam r, phiExact κ lamInv ρ t₀ φ₀ t⟫ = ⟪lam r, φ₀⟫ + (2 * ρ / κ) * Real.log (t / t₀) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, phiExact_apply, add_mul, Finset.sum_add_distrib]
  congr 1; rw [show ∑ a : Fin n, (2 * ρ / κ) * (∑ s : Fin p, lamInv a s) * Real.log (t / t₀) *
    lam r a = (2 * ρ / κ) * Real.log (t / t₀) * ∑ a : Fin n, (∑ s : Fin p, lamInv a s) *
    lam r a by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring,
    sum_right_inv_sum hlam_right r, mul_one]

private lemma exactScaling_compat_rad {n p : ℕ} {d κ : ℝ} {Λ : Fin 1 → ℝ}
    {γ : Fin 1 → EuclideanSpace ℝ (Fin n)} {lamInv : Matrix (Fin n) (Fin p) ℝ} {t₀ t : ℝ}
    (hκ : 0 < κ) (ht₀ : 0 < t₀) (ht : 0 < t) (hρ : 0 < rhoStar γ lamInv 0)
    {φ₀ : EuclideanSpace ℝ (Fin n)}
    (hcompat : (1 / 2 : ℝ) * ((d - 2) / (d - 1)) * rhoStar γ lamInv 0 *
      (1 + rhoStar γ lamInv 0) = κ ^ 2 * t₀ ^ 2 * Λ 0 * Real.exp (-κ * ⟪γ 0, φ₀⟫)) :
    Λ 0 * Real.exp (-κ * ⟪γ 0, phiExact κ lamInv (rhoStar γ lamInv 0) t₀ φ₀ t⟫) =
      ((1 / 2 : ℝ) * ((d - 2) / (d - 1)) * rhoStar γ lamInv 0 *
        (1 + rhoStar γ lamInv 0)) / (κ ^ 2 * t ^ 2) := by
  let ρ := rhoStar γ lamInv 0
  have hsum_ne : (∑ a : Fin n, ∑ r : Fin p, γ 0 a * lamInv a r) ≠ 0 := fun h0 ↦ by
    have : 0 < ρ := hρ; dsimp only [ρ] at this
    rw [rhoStar_def, h0, inv_zero] at this; exact lt_irrefl 0 this
  have hρ_inv : ρ * ∑ a : Fin n, ∑ r : Fin p, γ 0 a * lamInv a r = 1 := inv_mul_cancel₀ hsum_ne
  have hinner : ⟪γ 0, phiExact κ lamInv ρ t₀ φ₀ t⟫ = ⟪γ 0, φ₀⟫ + (2 / κ) * Real.log (t / t₀) := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, phiExact_apply, add_mul, Finset.sum_add_distrib]
    congr 1; rw [show ∑ a : Fin n, (2 * ρ / κ) * (∑ r : Fin p, lamInv a r) *
        Real.log (t / t₀) * γ 0 a = (2 / κ) * Real.log (t / t₀) *
        (ρ * ∑ a : Fin n, ∑ r : Fin p, γ 0 a * lamInv a r) by
      simp_rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun r _ ↦ by ring, hρ_inv, mul_one]
  rw [hinner, show -κ * (⟪γ 0, φ₀⟫ + 2 / κ * Real.log (t / t₀)) =
      -κ * ⟪γ 0, φ₀⟫ + (-2) * Real.log (t / t₀) by field_simp [hκ.ne']; ring,
    exp_add_mul_log ht₀ ht, Real.rpow_neg (div_pos ht ht₀).le, Real.rpow_two, ← inv_pow, inv_div,
    show Λ 0 * (Real.exp (-κ * ⟪γ 0, φ₀⟫) * (t₀ / t) ^ 2) =
      (κ ^ 2 * t₀ ^ 2 * Λ 0 * Real.exp (-κ * ⟪γ 0, φ₀⟫)) / (κ ^ 2 * t ^ 2) by
      field_simp [hκ.ne', ht.ne'], hcompat]

/-- Exact physical scaling solution (`IsPhysicalFLRW`) for `m = 1` and any `υ` satisfying
`(υ r)^2 = upsilonStarSq d γ lamInv 0 r`, verified under standard Lean axioms. -/
theorem isPhysicalFLRW_exactScaling_of_sq {n p : ℕ} {d κ : ℝ} {Λ : Fin 1 → ℝ}
    {γ : Fin 1 → EuclideanSpace ℝ (Fin n)} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    {lamInv : Matrix (Fin n) (Fin p) ℝ} {t₀ H₀ : ℝ} {φ₀ : EuclideanSpace ℝ (Fin n)}
    {ζ₀ υ : Fin p → ℝ} (hd : 2 < d) (hκ : 0 < κ) (hH₀ : 0 < H₀)
    (hlam_left : lamInv * couplingMatrix lam = 1) (hlam_right : couplingMatrix lam * lamInv = 1)
    (hρ : 0 < rhoStar γ lamInv 0) (hups : ∀ r : Fin p, (υ r) ^ 2 = upsilonStarSq d γ lamInv 0 r)
    (ht₀ : t₀ = (epsStar d (rhoStar γ lamInv 0) * H₀)⁻¹)
    (hcompat : (1 / 2 : ℝ) * ((d - 2) / (d - 1)) * rhoStar γ lamInv 0 *
      (1 + rhoStar γ lamInv 0) = κ ^ 2 * t₀ ^ 2 * Λ 0 * Real.exp (-κ * ⟪γ 0, φ₀⟫)) :
    IsPhysicalFLRW d κ Λ γ lam t₀ (HExact H₀ t₀)
      (phiExact κ lamInv (rhoStar γ lamInv 0) t₀ φ₀)
      (zetaExact d κ lam (rhoStar γ lamInv 0) υ t₀ φ₀ ζ₀) := by
  let ρ := rhoStar γ lamInv 0
  have ⟨hd1, hd2, h1ρ⟩ : 0 < d - 1 ∧ 0 < d - 2 ∧ 1 + ρ ≠ 0 :=
    ⟨by linarith, by linarith, by linarith⟩
  have ht₀_pos := exactScaling_ht₀_pos hd hH₀ (by linarith) ht₀
  have hΛ0_pos : 0 < Λ 0 := by
    have : 0 < (1 / 2 : ℝ) * ((d - 2) / (d - 1)) * ρ * (1 + ρ) := by positivity
    have : 0 < κ ^ 2 * t₀ ^ 2 * Real.exp (-κ * ⟪γ 0, φ₀⟫) := by positivity
    nlinarith
  refine ⟨hd, hκ, fun i ↦ by fin_cases i; exact hΛ0_pos,
    fun t ht ↦ by rw [HExact_def]; exact mul_pos hH₀ (div_pos ht₀_pos (ht₀_pos.trans_le ht)),
    fun _ ht ↦ (hasDerivWithinAt_HExact ht₀_pos ht).differentiableWithinAt,
    fun a ↦ ⟨fun _ ht ↦ (phiExact_hasDeriv κ lamInv ρ φ₀ ht₀_pos a ht).1.differentiableWithinAt,
      fun _ ht ↦ (phiExact_hasDeriv κ lamInv ρ φ₀ ht₀_pos a ht).2.differentiableWithinAt⟩,
    fun r ↦ ⟨fun _ ht ↦
        (zetaExact_hasDeriv d κ lam ρ υ φ₀ ζ₀ ht₀_pos r ht).1.differentiableWithinAt,
      fun _ ht ↦
        (zetaExact_hasDeriv d κ lam ρ υ φ₀ ζ₀ ht₀_pos r ht).2.differentiableWithinAt⟩,
    fun t ht ↦ ?_⟩
  have ht_pos := ht₀_pos.trans_le ht; have huniq := uniqueDiffOn_Ici t₀ t ht
  have hφ' a := (phiExact_hasDeriv κ lamInv ρ φ₀ ht₀_pos a ht).1.derivWithin huniq
  have hφ'' a := (phiExact_hasDeriv κ lamInv ρ φ₀ ht₀_pos a ht).2.derivWithin huniq
  have hζ' r := (zetaExact_hasDeriv d κ lam ρ υ φ₀ ζ₀ ht₀_pos r ht).1.derivWithin huniq
  have hζ'' r := (zetaExact_hasDeriv d κ lam ρ υ φ₀ ζ₀ ht₀_pos r ht).2.derivWithin huniq
  have hH_val := exactScaling_H_eq hd hH₀ (by linarith) ht₀ ht_pos.ne'
  have hexp_zeta_sq (r : Fin p) : Real.exp (-κ * ⟪lam r, phiExact κ lamInv ρ t₀ φ₀ t⟫) *
      (derivWithin (fun s ↦ zetaExact d κ lam ρ υ t₀ φ₀ ζ₀ s r) (Ici t₀) t) ^ 2 =
      (ρ * (1 + ρ) / κ ^ 2) * ((d - 2) / (d - 1)) * upsilonStarSq d γ lamInv 0 r / t ^ 2 := by
    have hdiv := div_pos ht_pos ht₀_pos
    rw [hζ', inner_lam_phiExact κ lam hlam_right ρ t₀ φ₀ t r,
      show -κ * (⟪lam r, φ₀⟫ + 2 * ρ / κ * Real.log (t / t₀)) =
        -(κ * ⟪lam r, φ₀⟫) + (-2 * ρ) * Real.log (t / t₀) by field_simp [hκ.ne']; ring,
      exp_add_mul_log ht₀_pos ht_pos, Real.exp_neg, show -2 * ρ = -ρ * 2 by ring,
      Real.rpow_mul hdiv.le, Real.rpow_two, Real.rpow_neg hdiv.le, zetaAmp, Real.rpow_sub hdiv,
      Real.rpow_one, show κ * ⟪lam r, φ₀⟫ = ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * κ * ⟪lam r, φ₀⟫) by
        norm_num; ring, Real.exp_nat_mul]
    dsimp only [ρ] at hρ ⊢
    simp only [mul_pow, div_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 + rhoStar γ lamInv 0),
      Real.sq_sqrt hρ.le, Real.sq_sqrt hd2.le, Real.sq_sqrt hd1.le, hups r]
    field_simp [(Real.exp_pos _).ne', (Real.rpow_pos_of_pos hdiv (rhoStar γ lamInv 0)).ne',
      hκ.ne', hρ.ne', ht₀_pos.ne', ht_pos.ne', hd1.ne']
  have hV_val := exactScaling_compat_rad hκ ht₀_pos ht_pos hρ hcompat
  refine ⟨fun r ↦ ?_, fun a ↦ ?_, ?_⟩
  · dsimp only; rw [hζ'', hζ', hH_val]
    simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change _ - κ * _ *
      (∑ a : Fin n, derivWithin (fun s ↦ phiExact κ lamInv ρ t₀ φ₀ s a) (Ici t₀) t * lam r a) +
      _ = 0
    simp_rw [hφ',
      show ∀ a, ((2 * ρ / κ) * (∑ s : Fin p, lamInv a s) / t) * lam r a =
        (2 * ρ / (κ * t)) * ((∑ s : Fin p, lamInv a s) * lam r a) from fun _ ↦ by ring,
      ← Finset.mul_sum, sum_right_inv_sum hlam_right r, mul_one]
    field_simp [hκ.ne', ht_pos.ne', hd1.ne']; ring
  · dsimp only; rw [hφ'', hφ', hH_val, show ∑ r : Fin p, lam r a *
        Real.exp (-κ * ⟪lam r, phiExact κ lamInv ρ t₀ φ₀ t⟫) *
        (derivWithin (fun s ↦ zetaExact d κ lam ρ υ t₀ φ₀ ζ₀ s r) (Ici t₀) t) ^ 2 =
        ((ρ * (1 + ρ) / κ ^ 2) * ((d - 2) / (d - 1)) / t ^ 2) *
          ∑ r : Fin p, lam r a * upsilonStarSq d γ lamInv 0 r by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_assoc, hexp_zeta_sq r]; ring,
      show ∑ r : Fin p, lam r a * upsilonStarSq d γ lamInv 0 r = γ 0 a - 4 * ((d - 1) / (d - 2)) *
        (ρ / (1 + ρ)) * ∑ s : Fin p, lamInv a s by
        simp_rw [upsilonStarSq_def]; exact sum_left_inv_mul hlam_left _ a,
      Fin.sum_univ_one, mul_assoc (γ 0 a), hV_val]
    dsimp only [ρ] at *; field_simp [hκ.ne', ht_pos.ne', hd1.ne', hd2.ne', h1ρ]; ring
  · have hsum_ups : ∑ r : Fin p, upsilonStarSq d γ lamInv 0 r = ρ⁻¹ -
        4 * ((d - 1) / (d - 2)) * (ρ / (1 + ρ)) * ∑ a : Fin n, (∑ r : Fin p, lamInv a r) ^ 2 := by
      simp_rw [upsilonStarSq_def]; rw [Finset.sum_comm]; simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      · rw [show ρ = rhoStar γ lamInv 0 from rfl, rhoStar_def, inv_inv]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul]; ring
    dsimp only; rw [kineticEnergy_def, potentialEnergy_def, EuclideanSpace.real_norm_sq_eq,
      hH_val, Fin.sum_univ_one, hV_val]
    change ((1 + ρ) / ((d - 1) * t)) ^ 2 =
      2 * κ ^ 2 / ((d - 1) * (d - 2)) *
        (1 / 2 * ∑ a : Fin n,
            (derivWithin (fun s ↦ phiExact κ lamInv ρ t₀ φ₀ s a) (Ici t₀) t) ^ 2 +
          1 / 2 * ∑ r : Fin p, Real.exp (-κ * ⟪lam r, phiExact κ lamInv ρ t₀ φ₀ t⟫) *
            (derivWithin (fun s ↦ zetaExact d κ lam ρ υ t₀ φ₀ ζ₀ s r) (Ici t₀) t) ^ 2 +
          (1 / 2 * ((d - 2) / (d - 1)) * ρ * (1 + ρ) / (κ ^ 2 * t ^ 2)))
    simp_rw [hφ', hexp_zeta_sq,
      show ∀ a, ((2 * ρ / κ) * (∑ r : Fin p, lamInv a r) / t) ^ 2 =
        (4 * ρ ^ 2 / (κ ^ 2 * t ^ 2)) * (∑ r : Fin p, lamInv a r) ^ 2 from fun _ ↦ by ring,
      show ∀ r, ((ρ * (1 + ρ) / κ ^ 2) * ((d - 2) / (d - 1)) * upsilonStarSq d γ lamInv 0 r /
        t ^ 2) = ((ρ * (1 + ρ) / κ ^ 2) * ((d - 2) / (d - 1)) / t ^ 2) *
        upsilonStarSq d γ lamInv 0 r from fun _ ↦ by ring,
      ← Finset.mul_sum, hsum_ups]
    dsimp only [ρ] at *; field_simp [hκ.ne', hρ.ne', ht_pos.ne', hd1.ne', hd2.ne', h1ρ]; ring

/-- Exact physical scaling solution (`IsPhysicalFLRW`) for `m = 1` with `√(upsilonStarSq)`. -/
theorem isPhysicalFLRW_exactScaling {n p : ℕ} {d κ : ℝ} {Λ : Fin 1 → ℝ}
    {γ : Fin 1 → EuclideanSpace ℝ (Fin n)} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    {lamInv : Matrix (Fin n) (Fin p) ℝ} {t₀ H₀ : ℝ} {φ₀ : EuclideanSpace ℝ (Fin n)}
    {ζ₀ : Fin p → ℝ} (hd : 2 < d) (hκ : 0 < κ) (hH₀ : 0 < H₀)
    (hlam_left : lamInv * couplingMatrix lam = 1) (hlam_right : couplingMatrix lam * lamInv = 1)
    (hρ : 0 < rhoStar γ lamInv 0) (hups : ∀ r : Fin p, 0 ≤ upsilonStarSq d γ lamInv 0 r)
    (ht₀ : t₀ = (epsStar d (rhoStar γ lamInv 0) * H₀)⁻¹)
    (hcompat : (1 / 2 : ℝ) * ((d - 2) / (d - 1)) * rhoStar γ lamInv 0 *
      (1 + rhoStar γ lamInv 0) = κ ^ 2 * t₀ ^ 2 * Λ 0 * Real.exp (-κ * ⟪γ 0, φ₀⟫)) :
    IsPhysicalFLRW d κ Λ γ lam t₀ (HExact H₀ t₀)
      (phiExact κ lamInv (rhoStar γ lamInv 0) t₀ φ₀)
      (zetaExact d κ lam (rhoStar γ lamInv 0)
        (fun r ↦ Real.sqrt (upsilonStarSq d γ lamInv 0 r)) t₀ φ₀ ζ₀) :=
  isPhysicalFLRW_exactScaling_of_sq hd hκ hH₀ hlam_left hlam_right hρ
    (fun r ↦ Real.sq_sqrt (hups r)) ht₀ hcompat

/-- Constant slow-roll parameter `flrwEps t₀ (HExact H₀ t₀) t = epsStar d ρ` on `[t₀, ∞)`. -/
theorem flrwEps_exactScaling {d H₀ ρ t₀ t : ℝ} (hd : 2 < d) (hH₀ : 0 < H₀) (hρ : -1 < ρ)
    (ht₀ : t₀ = (epsStar d ρ * H₀)⁻¹) (ht : t ∈ Ici t₀) :
    flrwEps t₀ (HExact H₀ t₀) t = epsStar d ρ := by
  have heps : 0 < epsStar d ρ := by rw [epsStar_def]; exact div_pos (by linarith) (by linarith)
  have ht₀_pos := exactScaling_ht₀_pos hd hH₀ hρ ht₀; have ht_pos := ht₀_pos.trans_le ht
  rw [flrwEps_def, (hasDerivWithinAt_HExact (H₀ := H₀) ht₀_pos ht).derivWithin
    (uniqueDiffOn_Ici t₀ t ht), HExact_def, ht₀]
  field_simp [hH₀.ne', ht_pos.ne', heps.ne']

/-- Late-time limit `Tendsto (flrwEps t₀ (HExact H₀ t₀)) atTop (𝓝 (epsStar d ρ))`. -/
theorem tendsto_flrwEps_exactScaling {d H₀ ρ t₀ : ℝ} (hd : 2 < d) (hH₀ : 0 < H₀) (hρ : -1 < ρ)
    (ht₀ : t₀ = (epsStar d ρ * H₀)⁻¹) :
    Tendsto (flrwEps t₀ (HExact H₀ t₀)) atTop (𝓝 (epsStar d ρ)) :=
  tendsto_const_nhds.congr'
    (eventually_ge_atTop t₀ |>.mono fun _ ht ↦ (flrwEps_exactScaling hd hH₀ hρ ht₀ ht).symm)

/-- Identification of autonomous coordinates of the exact physical scaling solution with the
critical point `(critXStar, critWStarSq, critYStarSq, critXiStar)`. -/
theorem exactScaling_aut_eq_criticalPoint {n p : ℕ} {d κ : ℝ} {Λ : Fin 1 → ℝ}
    {γ : Fin 1 → EuclideanSpace ℝ (Fin n)} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    {lamInv : Matrix (Fin n) (Fin p) ℝ} {t₀ H₀ : ℝ} {φ₀ : EuclideanSpace ℝ (Fin n)}
    {ζ₀ υ : Fin p → ℝ} (hd : 2 < d) (hκ : 0 < κ) (hH₀ : 0 < H₀)
    (hlam_right : couplingMatrix lam * lamInv = 1) (hρ : 0 < rhoStar γ lamInv 0)
    (hups : ∀ r : Fin p, (υ r) ^ 2 = upsilonStarSq d γ lamInv 0 r)
    (ht₀ : t₀ = (epsStar d (rhoStar γ lamInv 0) * H₀)⁻¹)
    (hcompat : (1 / 2 : ℝ) * ((d - 2) / (d - 1)) * rhoStar γ lamInv 0 *
      (1 + rhoStar γ lamInv 0) = κ ^ 2 * t₀ ^ 2 * Λ 0 * Real.exp (-κ * ⟪γ 0, φ₀⟫))
    {t : ℝ} (ht : t ∈ Ici t₀) :
    let ρ := rhoStar γ lamInv 0; let c := autC d γ; let lInv := gammaBound d • lamInv
    let φ := phiExact κ lamInv ρ t₀ φ₀; let ζ := zetaExact d κ lam ρ υ t₀ φ₀ ζ₀
    let H := HExact H₀ t₀
    autX d κ t₀ H φ t = critXStar c lInv 0 ∧
      (∀ r : Fin p, autW d κ t₀ lam H φ ζ t r = Real.sqrt (critYStarSq c lInv 0) * υ r) ∧
      (∀ r : Fin p, (autW d κ t₀ lam H φ ζ t r) ^ 2 = critWStarSq c lInv 0 r) ∧
      autY d κ Λ γ H φ t 0 = Real.sqrt (critYStarSq c lInv 0) ∧
      xiAut (autX d κ t₀ H φ t) (autW d κ t₀ lam H φ ζ t) = critXiStar c lInv 0 := by
  intro ρ c lInv φ ζ H; have ht₀_pos := exactScaling_ht₀_pos hd hH₀ (by linarith) ht₀
  have ht_pos := ht₀_pos.trans_le ht; have hdiv_pos : 0 < t / t₀ := div_pos ht_pos ht₀_pos
  have hgpos := gammaBound_pos hd
  have ⟨hd1, hd2, h1ρ⟩ : 0 < d - 1 ∧ 0 < d - 2 ∧ 1 + ρ ≠ 0 :=
    ⟨by linarith, by linarith, by linarith⟩
  have hs1 := Real.sqrt_pos.mpr hd1; have hs2 := Real.sqrt_pos.mpr hd2
  have hρ_sum : ∑ a : Fin n, ∑ r : Fin p, c 0 a * lInv a r = ρ⁻¹ := by
    change ∑ a : Fin n, ∑ r : Fin p, autC d γ 0 a * (gammaBound d • lamInv) a r =
      (rhoStar γ lamInv 0)⁻¹; rw [rhoStar_def, inv_inv]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [autC_eq_inv_gammaBound_smul hd, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul]; field_simp [hgpos.ne']
  have hy_eq : critYStarSq c lInv 0 = ρ / (1 + ρ) := by
    have h1 : (1 + ρ⁻¹) * ρ = 1 + ρ := by rw [add_mul, one_mul, inv_mul_cancel₀ hρ.ne', add_comm]
    rw [critYStarSq_def, hρ_sum, eq_div_iff h1ρ, ← h1, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
  have hsum_l (a : Fin n) : ∑ r : Fin p, lInv a r = gammaBound d * ∑ r : Fin p, lamInv a r := by
    simp only [lInv, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have hH_val : H t = (1 + ρ) / ((d - 1) * t) :=
    exactScaling_H_eq hd hH₀ (by linarith) ht₀ ht_pos.ne'
  have huniq := uniqueDiffOn_Ici t₀ t ht
  have hx_eq : autX d κ t₀ H φ t = critXStar c lInv 0 := by
    ext a; rw [autX_apply, critXStar_apply, hy_eq, hsum_l a,
      (phiExact_hasDeriv κ lamInv ρ φ₀ ht₀_pos a ht).1.derivWithin huniq,
      hH_val, gammaBound_def, Real.sqrt_div hd1.le]
    field_simp [hκ.ne', hs1.ne', hs2.ne', ht_pos.ne', hd1.ne', h1ρ]; rw [Real.sq_sqrt hd1.le]
  have hw_eq : ∀ r : Fin p,
      autW d κ t₀ lam H φ ζ t r = Real.sqrt (critYStarSq c lInv 0) * υ r := by
    intro r; rw [autW_def, hy_eq,
      (zetaExact_hasDeriv d κ lam ρ υ φ₀ ζ₀ ht₀_pos r ht).1.derivWithin huniq,
      inner_lam_phiExact κ lam hlam_right ρ t₀ φ₀ t r,
      show -(1 / 2 : ℝ) * κ * (⟪lam r, φ₀⟫ + 2 * ρ / κ * Real.log (t / t₀)) =
        -((1 / 2 : ℝ) * κ * ⟪lam r, φ₀⟫) + (-ρ) * Real.log (t / t₀) by
        field_simp [hκ.ne']; ring,
      exp_add_mul_log ht₀_pos ht_pos, Real.exp_neg, Real.rpow_neg hdiv_pos.le,
      Real.rpow_sub hdiv_pos, Real.rpow_one, zetaAmp, hH_val, Real.sqrt_div hρ.le]
    dsimp only [ρ] at *
    field_simp [(Real.exp_pos _).ne', (Real.rpow_pos_of_pos hdiv_pos (rhoStar γ lamInv 0)).ne',
      hκ.ne', hs1.ne', hs2.ne', Real.sqrt_ne_zero'.mpr hρ,
      Real.sqrt_ne_zero'.mpr (by linarith : 0 < 1 + rhoStar γ lamInv 0), ht₀_pos.ne',
      ht_pos.ne', hd1.ne', h1ρ]
    simp only [Real.sq_sqrt hd1.le, Real.sq_sqrt (by linarith : 0 ≤ 1 + rhoStar γ lamInv 0),
      Real.sq_sqrt hρ.le]; ring
  have hw_sq : ∀ r : Fin p, (autW d κ t₀ lam H φ ζ t r) ^ 2 = critWStarSq c lInv 0 r := fun r ↦ by
    rw [hw_eq r, mul_pow, Real.sq_sqrt (critYStarSq_pos (by rw [hρ_sum]; positivity)).le, hups r,
      critWStarSq_def, hy_eq, upsilonStarSq_def, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [← gammaBound_sq hd]; dsimp only [c, lInv]
    rw [critXStar_apply, hy_eq, autC_eq_inv_gammaBound_smul hd, PiLp.smul_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hsum_l a]
    dsimp only [ρ]; field_simp [hgpos.ne', (show 1 + rhoStar γ lamInv 0 ≠ 0 by linarith)]; ring
  have hy_val : autY d κ Λ γ H φ t 0 = Real.sqrt (critYStarSq c lInv 0) := by
    have hrad := exactScaling_compat_rad hκ ht₀_pos ht_pos hρ hcompat
    refine (sq_eq_sq₀ (by rw [autY_def, hH_val, hrad]; positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [autY_def, hH_val]; simp only [mul_pow, div_pow]
    rw [Real.sq_sqrt zero_lt_two.le, Real.sq_sqrt hd1.le, Real.sq_sqrt hd2.le,
      Real.sq_sqrt (by rw [hrad]; positivity), hrad, hy_eq,
      Real.sq_sqrt (by positivity : 0 ≤ ρ / (1 + ρ))]
    dsimp only [ρ]; field_simp [hκ.ne', ht_pos.ne', hd1.ne', hd2.ne',
      (show 1 + rhoStar γ lamInv 0 ≠ 0 by linarith)]
  exact ⟨hx_eq, hw_eq, hw_sq, hy_val, hx_eq ▸ critXiStar_eq_xiAut hw_sq⟩

/-- Joint non-vacuity check on `d = 4, n = m = p = 1` with `φ₀ ≠ 0` and `υ 0 ≠ 0`. -/
theorem exactScaling_witness_d4 :
    let γ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (3 : ℝ))
    let lam : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let lamInv : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
    let t₀ : ℝ := (4 : ℝ) / 9
    let φ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let Λ : Fin 1 → ℝ := fun _ ↦ (3 : ℝ) / 4 * Real.exp 3
    IsPhysicalFLRW 4 1 Λ γ lam t₀ (HExact 1 t₀)
      (phiExact 1 lamInv (rhoStar γ lamInv 0) t₀ φ₀)
      (zetaExact 4 1 lam (rhoStar γ lamInv 0)
        (fun r ↦ Real.sqrt (upsilonStarSq 4 γ lamInv 0 r)) t₀ φ₀ 0) ∧
      ∀ t ∈ Ici t₀, flrwEps t₀ (HExact 1 t₀) t = (9 : ℝ) / 4 := by
  intro γ lam lamInv t₀ φ₀ Λ
  have hρ_eq : rhoStar γ lamInv 0 = (1 : ℝ) / 3 := by rw [rhoStar_def]; simp [γ, lamInv, one_div]
  have ht₀ : t₀ = (epsStar 4 (rhoStar γ lamInv 0) * 1)⁻¹ := by
    rw [epsStar_def, hρ_eq]; dsimp only [t₀]; norm_num
  have hcompat : (1 / 2 : ℝ) * ((4 - 2) / (4 - 1)) * rhoStar γ lamInv 0 *
      (1 + rhoStar γ lamInv 0) = 1 ^ 2 * t₀ ^ 2 * Λ 0 * Real.exp (-1 * ⟪γ 0, φ₀⟫) := by
    rw [hρ_eq, show ⟪γ 0, φ₀⟫ = 3 by rw [PiLp.inner_apply]; simp [γ, φ₀]]
    dsimp only [t₀, Λ]; rw [show -1 * (3 : ℝ) = -(3 : ℝ) by norm_num, Real.exp_neg]
    field_simp [(Real.exp_pos 3).ne']; norm_num
  refine ⟨isPhysicalFLRW_exactScaling (by norm_num) zero_lt_one zero_lt_one
    (by ext a b; fin_cases a; fin_cases b; simp [lam, lamInv, Matrix.mul_apply])
    (by ext r s; fin_cases r; fin_cases s; simp [lam, lamInv, Matrix.mul_apply])
    (by rw [hρ_eq]; norm_num)
    (fun r ↦ by fin_cases r; rw [upsilonStarSq_def, hρ_eq]; simp [γ, lamInv]; norm_num)
    ht₀ hcompat, fun t ht ↦ ?_⟩
  rw [flrwEps_exactScaling (by norm_num) zero_lt_one (by rw [hρ_eq]; norm_num) ht₀ ht,
    epsStar_def, hρ_eq]; norm_num

end ExactScalingSolution

end Papers.arxiv_2406_17030
