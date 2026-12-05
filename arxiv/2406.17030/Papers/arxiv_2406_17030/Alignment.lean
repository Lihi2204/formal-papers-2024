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
public import Papers.arxiv_2406_17030.Defs
public import Papers.arxiv_2406_17030.PhysicalBridge
public import Papers.arxiv_2406_17030.PrelimAndReparam

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp

/-!
# Axion-Scalar Alignment Bounds

Formalizes the axion-scalar alignment analysis of Shiu–Tonioni–Tran (`arXiv:2406.17030v1`),
covering Section 2.2 (`ssec.: axion-scalar alignment`, eqs. 345–395, 435–469, Figures 3–4) and
Appendix A.2.2 (`Axion-scalar alignment`, eqs. 949–1068):

* Divergence of `∫ y^2` under `q^r ≥ 0` (`tendsto_integral_ySq_atTop_of_alignMinProj_nonneg`).
* Repaired Lemma 3 (`limsup_dot_lInv_le_alignMaxProj_of_nonneg` and
  `limsup_dot_lInv_le_alignMaxProj`) plus the `p ≥ n` coordinate upper bound
  (`limsup_x_le_coordMax`, `limsup_x_le_alignUpperVec`).
* Lemma 4 (`tendsto_w_zero_of_alignment`, `liminf_x_ge_coordMin_of_alignment`).
* Theorem 5 (`norm_sq_coordMinVec_le_norm_sq_chMinimal`, `xiAut_bounds_of_alignment`,
  `tendsto_xiAut_eq_of_alignment`).
* Theorem 6 (`limsup_xiAut_le_inner_coordMax_alignUpper`).
* Lifts to `IsAutonomousSol`, `IsPhysicalFLRW` (`flrwEps_bounds_of_alignment`,
  `tendsto_flrwEps_eq_of_alignment`, `limsup_flrwEps_le_of_alignment`), and the `n = m = p = 2`
  orthogonal and non-orthogonal specializations (`alignUpperVec_diag_eq_coordMaxVec`,
  `flrwEps_orth_twoField_bound`, `twoFieldDualInv`, `alignMinProj_twoField_nonneg_iff_cone`,
  `flrwEps_nonorth_twoField_bound`).

All theorems hold under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2406.17030v1`):
  - Section 2.2.1 (`Minimal setup: 2-dimensional coupling space`, lines 345–395, Figs. 3–4).
  - Section 2.2.2 (`General axion-scalar alignment`, lines 435–469, eqs. 439–464).
  - Appendix A.2.2 (`Axion-scalar alignment`, lines 949–1068, Lemmas 3–4, Theorems 5–6).

## Formalization Notes

* Appendix A.2.2 Lemma 3 (`main.tex:953-959`, eq. 981) writes `-(w)^2` instead of
  `-∑ s, (w^s)^2 * (couplingMatrix l * lInv)_{s,r}` and fails when `p > n` without nonnegativity
  of `couplingMatrix l * lInv`. Here Lemma 3 is proved under `∀ s r, 0 ≤ (couplingMatrix l * lInv)
  s r` (and the square two-sided inverse `couplingMatrix l * lInv = 1`), while Lemma 4, Theorem 5,
  and Theorem 6 remain valid for all `p ≥ n` with `lInv * couplingMatrix l = 1` via direct
  coordinatewise bounds `x_a' ≤ (-x_a + coordMax c a) * y^2` and `coordMax c a ≤ alignUpperVec`.
-/

public section

open Filter Set MeasureTheory
open scoped RealInnerProductSpace Matrix Topology

namespace Papers.arxiv_2406_17030

section Helpers

private lemma inner_eq_sum {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫ = ∑ a : Fin n, u a * v a := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma single_inner {n : ℕ} (a : Fin n) (u : EuclideanSpace ℝ (Fin n)) :
    ⟪WithLp.toLp 2 (Pi.single a (1 : ℝ)), u⟫ = u a := by
  rw [inner_eq_sum]; simp [Pi.single_apply]

private lemma alignMaxProj_le_iff {n m p : ℕ} (hm : 0 < m)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) (lInv : Matrix (Fin n) (Fin p) ℝ)
    (r : Fin p) (M : ℝ) :
    alignMaxProj c lInv r ≤ M ↔ ∀ i : Fin m, ∑ a : Fin n, c i a * lInv a r ≤ M := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨fun h i ↦ (le_alignMaxProj c lInv i r).trans h, fun h ↦ ?_⟩
  have hdef : alignMaxProj c lInv r =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ∑ a : Fin n, c i a * lInv a r) :=
    dite_eq_left hm
  rw [hdef, Finset.sup'_le_iff]; exact fun i _ ↦ h i

private lemma le_alignMinProj_iff {n m p : ℕ} (hm : 0 < m)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) (lInv : Matrix (Fin n) (Fin p) ℝ)
    (r : Fin p) (M : ℝ) :
    M ≤ alignMinProj c lInv r ↔ ∀ i : Fin m, M ≤ ∑ a : Fin n, c i a * lInv a r := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨fun h i ↦ h.trans (alignMinProj_le c lInv i r), fun h ↦ ?_⟩
  have hdef : alignMinProj c lInv r =
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m ↦ ∑ a : Fin n, c i a * lInv a r) :=
    dite_eq_left hm
  rw [hdef, Finset.le_inf'_iff]; exact fun i _ ↦ h i

private lemma x_mem_Icc {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ} (hsol : IsRescaledSol c l t₀ x w y)
    {t : ℝ} (ht : t ∈ Ici t₀) (a : Fin n) : -1 ≤ x t a ∧ x t a ≤ 1 := by
  have h1 : ‖x t‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_nonneg (x t), hsol.norm_x_le_one ht]
  have hsum := Finset.single_le_sum (fun b _ ↦ sq_nonneg (x t b)) (Finset.mem_univ a)
  rw [EuclideanSpace.real_norm_sq_eq] at h1
  exact abs_le_of_sq_le_sq' (hsum.trans h1) zero_le_one

private lemma hasDerivWithinAt_inner_x {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ} (hsol : IsRescaledSol c l t₀ x w y)
    (v : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt (fun s ↦ ⟪v, x s⟫)
      (-(∑ i : Fin m, (y t i) ^ 2) * ⟪v, x t⟫ + ∑ i : Fin m, (y t i) ^ 2 * ⟪v, c i⟫ -
        ∑ r : Fin p, (w t r) ^ 2 * ⟪v, l r⟫) (Ici t₀) t := by
  refine ((innerSL ℝ v).hasFDerivAt.comp_hasDerivWithinAt t
    (hsol.hasDerivWithinAt_x ht)).congr_deriv ?_
  dsimp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [inner_sub_right, inner_add_right, real_inner_smul_right, inner_sum, inner_sum]
  simp only [real_inner_smul_right]

private lemma tendsto_integral_tail {t₀ tstar : ℝ} {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ici t₀)) (ht : t₀ ≤ tstar)
    (hdiv : Tendsto (fun t ↦ ∫ s in t₀..t, u s) atTop atTop) :
    Tendsto (fun t ↦ ∫ s in tstar..t, u s) atTop atTop := by
  refine (tendsto_atTop_add_const_right atTop (-(∫ s in t₀..tstar, u s)) hdiv).congr' ?_
  filter_upwards [eventually_ge_atTop tstar] with t hts
  have h1 : IntervalIntegrable u volume t₀ tstar :=
    (hu_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have h2 : IntervalIntegrable u volume tstar t :=
    ((hu_cont.mono (Ici_subset_Ici.mpr ht)).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc hts
  linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]

private lemma isBoundedUnder_le_of_Ici {t₀ b : ℝ} {g : ℝ → ℝ}
    (hb : ∀ t ∈ Ici t₀, g t ≤ b) : atTop.IsBoundedUnder (· ≤ ·) g :=
  ⟨b, eventually_ge_atTop t₀ |>.mono fun t ht ↦ hb t ht⟩

private lemma isBoundedUnder_ge_of_Ici {t₀ a : ℝ} {g : ℝ → ℝ}
    (ha : ∀ t ∈ Ici t₀, a ≤ g t) : atTop.IsBoundedUnder (· ≥ ·) g :=
  ⟨a, eventually_ge_atTop t₀ |>.mono fun t ht ↦ ha t ht⟩

private lemma mul_le_liminf_const_mul {t₀ a b α A : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hg : ∀ t ∈ Ici t₀, a ≤ g t ∧ g t ≤ b)
    (hle : A ≤ liminf g atTop) : α * A ≤ liminf (fun t ↦ α * g t) atTop := by
  have hcob := (isBoundedUnder_le_of_Ici fun t ht ↦
    mul_le_mul_of_nonneg_left (hg t ht).2 hα.le).isCoboundedUnder_ge
  refine le_of_forall_lt_imp_le_of_dense fun u hu ↦ ?_
  have hev := eventually_lt_of_lt_liminf (((div_lt_iff₀ hα).mpr (by linarith)).trans_le hle)
    (isBoundedUnder_ge_of_Ici fun t ht ↦ (hg t ht).1)
  exact le_liminf_of_le hcob (hev.mono fun t ht ↦ by linarith [(div_lt_iff₀ hα).mp ht])

private lemma limsup_const_mul_le {t₀ a b α B : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hg : ∀ t ∈ Ici t₀, a ≤ g t ∧ g t ≤ b)
    (hle : limsup g atTop ≤ B) : limsup (fun t ↦ α * g t) atTop ≤ α * B := by
  have hcob := (isBoundedUnder_ge_of_Ici fun t ht ↦
    mul_le_mul_of_nonneg_left (hg t ht).1 hα.le).isCoboundedUnder_le
  refine le_of_forall_gt_imp_ge_of_dense fun u hu ↦ ?_
  have hev := eventually_lt_of_limsup_lt (hle.trans_lt ((lt_div_iff₀ hα).mpr (by linarith)))
    (isBoundedUnder_le_of_Ici fun t ht ↦ (hg t ht).2)
  exact limsup_le_of_le hcob (hev.mono fun t ht ↦ by linarith [(lt_div_iff₀ hα).mp ht])

private lemma tendsto_mul_exp_neg_sub (C : ℝ) {α : ℝ} (hα : 0 < α) (t₁ : ℝ) :
    Tendsto (fun t ↦ C * Real.exp (-α * (t - t₁))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ t - t₁) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-t₁) tendsto_id
  have hexp : Tendsto (fun t ↦ Real.exp (-α * (t - t₁))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (h1.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
  simpa only [mul_zero] using hexp.const_mul C

end Helpers

section DivergenceAndLemma3

/-- **Linear log-combination identity (eq. 973)** for any `IsRescaledSol` with left inverse
`lInv * couplingMatrix l = 1` and `w t₀ r > 0`, `y t₀ i > 0`. Holds for all `p ≥ n`. -/
theorem align_log_linear_comb_eq {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {lInv : Matrix (Fin n) (Fin p) ℝ} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) (hlInv : lInv * couplingMatrix l = 1)
    (hw0 : ∀ r : Fin p, 0 < w t₀ r) {i : Fin m} (hy0 : 0 < y t₀ i)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    ∑ r : Fin p, (∑ a : Fin n, c i a * lInv a r) * Real.log (w t r / w t₀ r) +
        Real.log (y t i / y t₀ i) =
      -(∫ s in t₀..t, ∑ j : Fin m, (y s j) ^ 2) *
        (1 + ∑ r : Fin p, ∑ a : Fin n, c i a * lInv a r) + (t - t₀) := by
  let X : EuclideanSpace ℝ (Fin n) := ∫ s in t₀..t, x s
  have hw_log : ∀ r : Fin p, Real.log (w t r / w t₀ r) =
      -(∫ s in t₀..t, ∑ j : Fin m, (y s j) ^ 2) + ⟪l r, X⟫ :=
    fun r ↦ log_w_div_init hsol (hw0 r) ht
  have hcancel : ∑ r : Fin p, (∑ a : Fin n, c i a * lInv a r) * ⟪l r, X⟫ = ⟪c i, X⟫ := by
    calc ∑ r : Fin p, (∑ a : Fin n, c i a * lInv a r) * ⟪l r, X⟫
      _ = ∑ r : Fin p, ∑ a : Fin n, ∑ b : Fin n, c i a * lInv a r * l r b * X b :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [inner_eq_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
      _ = ∑ a : Fin n, ∑ b : Fin n, (c i a * ∑ r : Fin p, lInv a r * l r b) * X b := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ a : Fin n, ∑ b : Fin n, (c i a * (if a = b then 1 else 0)) * X b :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
            have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M a b) hlInv
            simp only [Matrix.mul_apply, couplingMatrix_apply, Matrix.one_apply] at h; rw [h]
      _ = ⟪c i, X⟫ := by simp [inner_eq_sum]
  simp_rw [hw_log, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [log_y_div_init hsol hy0 ht, hcancel]; ring

/-- **Divergence of `φ(t) = ∫_{t₀}^t y^2` under `q^r ≥ 0` (eqs. 975–978)**, valid for all
`p ≥ n` when `lInv * couplingMatrix l = 1`. -/
theorem tendsto_integral_ySq_atTop_of_alignMinProj_nonneg {n m p : ℕ} (hm : 0 < m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {lInv : Matrix (Fin n) (Fin p) ℝ} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) (hlInv : lInv * couplingMatrix l = 1)
    (hq : ∀ r : Fin p, 0 ≤ alignMinProj c lInv r)
    (hw0 : ∀ r : Fin p, 0 < w t₀ r) (hy0 : ∀ i : Fin m, 0 < y t₀ i) :
    Tendsto (fun t ↦ ∫ s in t₀..t, ∑ i : Fin m, (y s i) ^ 2) atTop atTop := by
  let i₀ : Fin m := ⟨0, hm⟩
  let A : Fin p → ℝ := fun r ↦ ∑ a : Fin n, c i₀ a * lInv a r
  have hA_nn : ∀ r : Fin p, 0 ≤ A r := fun r ↦ (hq r).trans (alignMinProj_le c lInv i₀ r)
  let D : ℝ := 1 + ∑ r : Fin p, A r
  have hD_pos : 0 < D := by
    have : 0 ≤ ∑ r : Fin p, A r := Finset.sum_nonneg fun r _ ↦ hA_nn r; linarith
  let C₀ : ℝ := ∑ r : Fin p, A r * (-Real.log (w t₀ r)) + (-Real.log (y t₀ i₀))
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_atTop_add_const_right atTop (-C₀)
    (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)).atTop_div_const hD_pos)
  filter_upwards [eventually_ge_atTop t₀] with t ht
  have hw_log_le : ∀ r : Fin p, Real.log (w t r / w t₀ r) ≤ -Real.log (w t₀ r) := fun r ↦ by
    have hwp := w_pos_of_init_pos hsol (hw0 r) ht
    have hwl := (abs_le.mp ((norm_le_one_of_xiAut_add_sq_eq_one (hsol.sphere ht)).2.1 r)).2
    rw [Real.log_div hwp.ne' (hw0 r).ne']; linarith [Real.log_nonpos hwp.le hwl]
  have hy_log_le : Real.log (y t i₀ / y t₀ i₀) ≤ -Real.log (y t₀ i₀) := by
    have hyp := y_pos_of_init_pos hsol (hy0 i₀) ht
    have hyl := (abs_le.mp ((norm_le_one_of_xiAut_add_sq_eq_one (hsol.sphere ht)).2.2.1 i₀)).2
    rw [Real.log_div hyp.ne' (hy0 i₀).ne']; linarith [Real.log_nonpos hyp.le hyl]
  have hlhs_le : ∑ r : Fin p, A r * Real.log (w t r / w t₀ r) +
      Real.log (y t i₀ / y t₀ i₀) ≤ C₀ := by
    have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hw_log_le r) (hA_nn r)
    linarith
  have hid := align_log_linear_comb_eq hsol hlInv hw0 (hy0 i₀) ht
  change ∑ r : Fin p, A r * Real.log (w t r / w t₀ r) + Real.log (y t i₀ / y t₀ i₀) =
    -(∫ s in t₀..t, ∑ j : Fin m, (y s j) ^ 2) * D + (t - t₀) at hid
  rw [hid] at hlhs_le
  exact (div_le_iff₀ hD_pos).mpr (by linarith [show (id t : ℝ) = t from rfl])

/-- **Repaired Appendix A.2.2 Lemma 3 (`main.tex:953-959`)**:
`limsup (∑ a, x t a * lInv a r) ≤ Q^r` under `lInv * couplingMatrix l = 1` and
`∀ s r, 0 ≤ (couplingMatrix l * lInv) s r` (repairing eq. 981 where
`-∑ s, (w t s)^2 * (couplingMatrix l * lInv) s r` replaces `-(w)^2`). -/
theorem limsup_dot_lInv_le_alignMaxProj_of_nonneg {n m p : ℕ} (hm : 0 < m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {lInv : Matrix (Fin n) (Fin p) ℝ} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) (hlInv : lInv * couplingMatrix l = 1)
    (hll_nonneg : ∀ s r : Fin p, 0 ≤ (couplingMatrix l * lInv) s r)
    (hq : ∀ r : Fin p, 0 ≤ alignMinProj c lInv r)
    (hw0 : ∀ r : Fin p, 0 < w t₀ r) (hy0 : ∀ i : Fin m, 0 < y t₀ i) (r : Fin p) :
    limsup (fun t ↦ ∑ a : Fin n, x t a * lInv a r) atTop ≤ alignMaxProj c lInv r := by
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun a ↦ lInv a r)
  have hv_dot : ∀ u : EuclideanSpace ℝ (Fin n), ⟪v, u⟫ = ∑ a : Fin n, u a * lInv a r :=
    fun u ↦ by rw [inner_eq_sum]; exact Finset.sum_congr rfl fun a _ ↦ by simp [v, mul_comm]
  have hg_le : ∀ t ∈ Ici t₀,
      -(∑ i : Fin m, (y t i) ^ 2) * ⟪v, x t⟫ + ∑ i : Fin m, (y t i) ^ 2 * ⟪v, c i⟫ -
        ∑ s : Fin p, (w t s) ^ 2 * ⟪v, l s⟫ ≤
        (-⟪v, x t⟫ + alignMaxProj c lInv r) * ∑ i : Fin m, (y t i) ^ 2 := fun t _ ↦ by
    have hc_le : ∑ i : Fin m, (y t i) ^ 2 * ⟪v, c i⟫ ≤
        alignMaxProj c lInv r * ∑ i : Fin m, (y t i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hv_dot (c i), mul_comm (alignMaxProj c lInv r)]
      exact mul_le_mul_of_nonneg_left (le_alignMaxProj c lInv i r) (sq_nonneg _)
    have hw_nn : 0 ≤ ∑ s : Fin p, (w t s) ^ 2 * ⟪v, l s⟫ :=
      Finset.sum_nonneg fun s _ ↦ mul_nonneg (sq_nonneg _) <| by
        have h := hll_nonneg s r; rw [Matrix.mul_apply] at h
        simpa only [hv_dot (l s), couplingMatrix_apply] using h
    linarith
  have hbd : ∀ t ∈ Ici t₀, -(∑ a : Fin n, |lInv a r|) ≤ ⟪v, x t⟫ := fun t ht ↦ by
    rw [hv_dot (x t)]
    have hab : |∑ a : Fin n, x t a * lInv a r| ≤ ∑ a : Fin n, |lInv a r| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr (x_mem_Icc hsol ht a)))
    exact (abs_le.mp hab).1
  have hlim := limsup_le_of_hasDerivWithinAt_le_sub_mul
    (continuousOn_const.inner hsol.continuousOn_x) hsol.continuousOn_ySq
    (fun t ht ↦ hasDerivWithinAt_inner_x hsol v ht) hg_le
    (tendsto_integral_ySq_atTop_of_alignMinProj_nonneg hm hsol hlInv hq hw0 hy0) hbd
  rwa [limsup_congr (Eventually.of_forall fun t ↦ hv_dot (x t))] at hlim

/-- **Repaired Appendix A.2.2 Lemma 3 (square two-sided inverse `p = n` case)**:
when `lInv * couplingMatrix l = 1` and `couplingMatrix l * lInv = 1`. -/
theorem limsup_dot_lInv_le_alignMaxProj {n m p : ℕ} (hm : 0 < m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {lInv : Matrix (Fin n) (Fin p) ℝ} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) (hlInv : lInv * couplingMatrix l = 1)
    (hlInv_right : couplingMatrix l * lInv = 1)
    (hq : ∀ r : Fin p, 0 ≤ alignMinProj c lInv r)
    (hw0 : ∀ r : Fin p, 0 < w t₀ r) (hy0 : ∀ i : Fin m, 0 < y t₀ i) (r : Fin p) :
    limsup (fun t ↦ ∑ a : Fin n, x t a * lInv a r) atTop ≤ alignMaxProj c lInv r :=
  limsup_dot_lInv_le_alignMaxProj_of_nonneg hm hsol hlInv (fun s r' ↦ by
    rw [hlInv_right, Matrix.one_apply]; split_ifs <;> norm_num) hq hw0 hy0 r

/-- **Direct coordinate upper bound `limsup x_a ≤ C_a`** for all `p ≥ n` when
`lInv * couplingMatrix l = 1`, `l_{ra} ≥ 0`, and `q^r ≥ 0`. -/
theorem limsup_x_le_coordMax {n m p : ℕ} (hm : 0 < m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {lInv : Matrix (Fin n) (Fin p) ℝ} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) (hlInv : lInv * couplingMatrix l = 1)
    (hl_nonneg : ∀ r : Fin p, ∀ a : Fin n, 0 ≤ l r a)
    (hq : ∀ r : Fin p, 0 ≤ alignMinProj c lInv r)
    (hw0 : ∀ r : Fin p, 0 < w t₀ r) (hy0 : ∀ i : Fin m, 0 < y t₀ i) (a : Fin n) :
    limsup (fun t ↦ x t a) atTop ≤ coordMax c a := by
  let e : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single a 1)
  have hg_le : ∀ t ∈ Ici t₀,
      -(∑ i : Fin m, (y t i) ^ 2) * ⟪e, x t⟫ + ∑ i : Fin m, (y t i) ^ 2 * ⟪e, c i⟫ -
        ∑ r : Fin p, (w t r) ^ 2 * ⟪e, l r⟫ ≤
        (-⟪e, x t⟫ + coordMax c a) * ∑ i : Fin m, (y t i) ^ 2 := fun t _ ↦ by
    have hc_le : ∑ i : Fin m, (y t i) ^ 2 * ⟪e, c i⟫ ≤
        coordMax c a * ∑ i : Fin m, (y t i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [single_inner a (c i), mul_comm (coordMax c a)]
      exact mul_le_mul_of_nonneg_left (le_coordMax c i a) (sq_nonneg _)
    have hw_nn : 0 ≤ ∑ r : Fin p, (w t r) ^ 2 * ⟪e, l r⟫ :=
      Finset.sum_nonneg fun r _ ↦ by
        rw [single_inner]; exact mul_nonneg (sq_nonneg _) (hl_nonneg r a)
    linarith
  have hlim := limsup_le_of_hasDerivWithinAt_le_sub_mul
    (continuousOn_const.inner hsol.continuousOn_x) hsol.continuousOn_ySq
    (fun t ht ↦ hasDerivWithinAt_inner_x hsol e ht) hg_le
    (tendsto_integral_ySq_atTop_of_alignMinProj_nonneg hm hsol hlInv hq hw0 hy0)
    (fun t ht ↦ by rw [single_inner]; exact (x_mem_Icc hsol ht a).1)
  rwa [limsup_congr (Eventually.of_forall fun t ↦ single_inner a (x t))] at hlim

/-- **Aligned upper coordinate bound `limsup x_a ≤ C̃_a`** (`main.tex:1059`), valid for all
`p ≥ n` when `lInv * couplingMatrix l = 1`, `l_{ra} ≥ 0`, and `q^r ≥ 0`. -/
theorem limsup_x_le_alignUpperVec {n m p : ℕ} (hm : 0 < m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {lInv : Matrix (Fin n) (Fin p) ℝ} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) (hlInv : lInv * couplingMatrix l = 1)
    (hl_nonneg : ∀ r : Fin p, ∀ a : Fin n, 0 ≤ l r a)
    (hq : ∀ r : Fin p, 0 ≤ alignMinProj c lInv r)
    (hw0 : ∀ r : Fin p, 0 < w t₀ r) (hy0 : ∀ i : Fin m, 0 < y t₀ i) (a : Fin n) :
    limsup (fun t ↦ x t a) atTop ≤ alignUpperVec c l lInv a :=
  (limsup_x_le_coordMax hm hsol hlInv hl_nonneg hq hw0 hy0 a).trans
    (coordMax_le_alignUpperVec hm hl_nonneg hlInv c a)

end DivergenceAndLemma3

section Lemma4AndTheorem5

private lemma eventually_x_le_alignUpperVec {n m p : ℕ} (hm : 0 < m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {lInv : Matrix (Fin n) (Fin p) ℝ} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) (hlInv : lInv * couplingMatrix l = 1)
    (hl_nonneg : ∀ r : Fin p, ∀ a : Fin n, 0 ≤ l r a)
    (hq : ∀ r : Fin p, 0 ≤ alignMinProj c lInv r)
    (hw0 : ∀ r : Fin p, 0 < w t₀ r) (hy0 : ∀ i : Fin m, 0 < y t₀ i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ a : Fin n, x t a ≤ alignUpperVec c l lInv a + ε :=
  eventually_all.mpr fun a ↦ (eventually_lt_of_limsup_lt
    ((limsup_x_le_alignUpperVec hm hsol hlInv hl_nonneg hq hw0 hy0 a).trans_lt (by linarith))
    (isBoundedUnder_le_of_Ici fun t ht ↦ (x_mem_Icc hsol ht a).2)).mono fun _ h ↦ h.le

private lemma w_sq_le_exp_mul_ySq {n m p : ℕ} (hm : 0 < m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {lInv : Matrix (Fin n) (Fin p) ℝ} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) (hlInv : lInv * couplingMatrix l = 1)
    (hl_nonneg : ∀ r : Fin p, ∀ a : Fin n, 0 ≤ l r a)
    (hc_nonneg : ∀ i : Fin m, ∀ a : Fin n, 0 ≤ c i a)
    (hq : ∀ r : Fin p, 0 ≤ alignMinProj c lInv r)
    (hw0 : ∀ r : Fin p, 0 < w t₀ r) (hy0 : ∀ i : Fin m, 0 < y t₀ i)
    {r : Fin p} (hcond : ∀ i : Fin m, ⟪c i + l r, alignUpperVec c l lInv⟫ < 1) :
    ∃ K > 0, ∃ δ > 0, ∃ t₁ ∈ Ici t₀, ∀ t ∈ Ici t₁,
      w t r ≤ K * Real.exp (-δ * (t - t₁)) ∧
        (w t r) ^ 2 ≤ K ^ 2 * Real.exp (-2 * δ * (t - t₁)) * ∑ j : Fin m, (y t j) ^ 2 := by
  let i₀ : Fin m := ⟨0, hm⟩; let u : EuclideanSpace ℝ (Fin n) := c i₀ + l r
  let θ : ℝ := ⟪u, alignUpperVec c l lInv⟫; have hθ_lt : θ < 1 := hcond i₀
  let δ : ℝ := (1 - θ) / 2; have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  let S : ℝ := ∑ a : Fin n, (c i₀ a + l r a)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun a _ ↦ add_nonneg (hc_nonneg i₀ a) (hl_nonneg r a)
  let ε : ℝ := δ / (S + 1); have hε_pos : 0 < ε := div_pos hδ_pos (by linarith)
  obtain ⟨t₁, ht₁_ge⟩ := eventually_atTop.mp ((eventually_ge_atTop t₀).and
    (eventually_x_le_alignUpperVec hm hsol hlInv hl_nonneg hq hw0 hy0 hε_pos))
  have ht₁_t₀ : t₀ ≤ t₁ := (ht₁_ge t₁ le_rfl).1
  let C₁ : ℝ := (t₁ - t₀) - ⟪u, ∫ s in t₀..t₁, x s⟫
  let K : ℝ := (w t₀ r / y t₀ i₀) * Real.exp (-C₁)
  refine ⟨K, mul_pos (div_pos (hw0 r) (hy0 i₀)) (Real.exp_pos _), δ, hδ_pos, t₁, ht₁_t₀, ?_⟩
  intro t ht
  have ht_t₀ : t ∈ Ici t₀ := ht₁_t₀.trans ht
  have hw_t := w_pos_of_init_pos hsol (hw0 r) ht_t₀
  have hy_t := y_pos_of_init_pos hsol (hy0 i₀) ht_t₀
  have hdiff : Real.log (y t i₀ / y t₀ i₀) - Real.log (w t r / w t₀ r) =
      (t - t₀) - ⟪u, ∫ s in t₀..t, x s⟫ := by
    rw [log_y_div_init hsol (hy0 i₀) ht_t₀, log_w_div_init hsol (hw0 r) ht_t₀,
      show u = c i₀ + l r from rfl, inner_add_left]; ring
  have hint1 : IntervalIntegrable x volume t₀ t₁ :=
    (hsol.continuousOn_x.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht₁_t₀
  have hint2 : IntervalIntegrable x volume t₁ t :=
    ((hsol.continuousOn_x.mono (Ici_subset_Ici.mpr ht₁_t₀)).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hcomm : ⟪u, ∫ s in t₁..t, x s⟫ = ∫ s in t₁..t, ⟪u, x s⟫ := by
    simpa only [innerSL_apply_apply] using ((innerSL ℝ u).intervalIntegral_comp_comm hint2).symm
  have hsplit : ⟪u, ∫ s in t₀..t, x s⟫ = ⟪u, ∫ s in t₀..t₁, x s⟫ + ∫ s in t₁..t, ⟪u, x s⟫ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, inner_add_right, hcomm]
  have hint_dot : IntervalIntegrable (fun s ↦ ⟪u, x s⟫) volume t₁ t :=
    (((continuousOn_const.inner hsol.continuousOn_x).mono (Ici_subset_Ici.mpr ht₁_t₀)).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hmono : ∫ s in t₁..t, ⟪u, x s⟫ ≤ (θ + ε * S) * (t - t₁) := by
    refine (intervalIntegral.integral_mono_on ht hint_dot
      (intervalIntegrable_const (c := θ + ε * S)) ?_).trans_eq ?_
    · intro s hs
      have h1 : ∑ a : Fin n, u a * x s a ≤ ∑ a : Fin n, u a * (alignUpperVec c l lInv a + ε) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ((ht₁_ge s hs.1).2 a)
          (add_nonneg (hc_nonneg i₀ a) (hl_nonneg r a))
      have h2 : ∑ a : Fin n, u a * (alignUpperVec c l lInv a + ε) = θ + ε * S := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← inner_eq_sum]
        simp only [θ, S, u, PiLp.add_apply]; ring
      rw [inner_eq_sum]; exact h1.trans_eq h2
    · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hlog_ge : C₁ + δ * (t - t₁) ≤ Real.log (y t i₀ / y t₀ i₀) - Real.log (w t r / w t₀ r) := by
    have hεS : ε * S ≤ δ := by
      dsimp only [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    have hδ_le : δ ≤ 1 - (θ + ε * S) := by dsimp only [δ] at hεS ⊢; linarith
    have hmul := mul_le_mul_of_nonneg_right hδ_le (sub_nonneg.mpr ht)
    linarith [hdiff, hsplit, hmono]
  have hexp := Real.exp_le_exp.mpr hlog_ge
  rw [Real.exp_sub, Real.exp_log (div_pos hy_t (hy0 i₀)),
    Real.exp_log (div_pos hw_t (hw0 r)), Real.exp_add] at hexp
  have hw_mul : w t r ≤ K * Real.exp (-δ * (t - t₁)) * y t i₀ := by
    have hdiv_le := (le_div_iff₀ (div_pos hw_t (hw0 r))).mp hexp
    have hp := (hw0 r).le; have h1 := (Real.exp_pos C₁).ne'
    have h2 := (Real.exp_pos (δ * (t - t₁))).ne'; have h3 := (hw0 r).ne'
    have hle : w t r ≤ w t₀ r * (y t i₀ / y t₀ i₀) * (Real.exp C₁)⁻¹ *
        (Real.exp (δ * (t - t₁)))⁻¹ := by
      calc w t r = w t₀ r * (Real.exp C₁ * Real.exp (δ * (t - t₁)) * (w t r / w t₀ r)) *
            (Real.exp C₁)⁻¹ * (Real.exp (δ * (t - t₁)))⁻¹ := by field_simp [h1, h2, h3]
        _ ≤ w t₀ r * (y t i₀ / y t₀ i₀) * (Real.exp C₁)⁻¹ * (Real.exp (δ * (t - t₁)))⁻¹ := by
            gcongr
    refine hle.trans_eq ?_
    rw [← Real.exp_neg C₁, show Real.exp (-δ * (t - t₁)) = (Real.exp (δ * (t - t₁)))⁻¹ from by
      rw [← Real.exp_neg]; congr 1; ring]
    dsimp only [K]; ring
  have hy_le := (abs_le.mp ((norm_le_one_of_xiAut_add_sq_eq_one (hsol.sphere ht_t₀)).2.2.1 i₀)).2
  have hw_bd1 : w t r ≤ K * Real.exp (-δ * (t - t₁)) :=
    (hw_mul.trans (mul_le_mul_of_nonneg_left hy_le
      (mul_nonneg (mul_pos (div_pos (hw0 r) (hy0 i₀)) (Real.exp_pos _)).le
        (Real.exp_pos _).le))).trans_eq (mul_one _)
  have hw_sq : (w t r) ^ 2 ≤ K ^ 2 * Real.exp (-2 * δ * (t - t₁)) * ∑ j : Fin m, (y t j) ^ 2 := by
    have hexp2 : (Real.exp (-δ * (t - t₁))) ^ 2 = Real.exp (-2 * δ * (t - t₁)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hsum_y := Finset.single_le_sum (fun j _ ↦ sq_nonneg (y t j)) (Finset.mem_univ i₀)
    calc (w t r) ^ 2 ≤ (K * Real.exp (-δ * (t - t₁)) * y t i₀) ^ 2 :=
          pow_le_pow_left₀ hw_t.le hw_mul 2
      _ = K ^ 2 * Real.exp (-2 * δ * (t - t₁)) * (y t i₀) ^ 2 := by rw [← hexp2]; ring
      _ ≤ K ^ 2 * Real.exp (-2 * δ * (t - t₁)) * ∑ j : Fin m, (y t j) ^ 2 := by gcongr
  exact ⟨hw_bd1, hw_sq⟩

private lemma w_sq_decay_all {n m p : ℕ} (hm : 0 < m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {lInv : Matrix (Fin n) (Fin p) ℝ} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) (hlInv : lInv * couplingMatrix l = 1)
    (hl_nonneg : ∀ r : Fin p, ∀ a : Fin n, 0 ≤ l r a)
    (hc_nonneg : ∀ i : Fin m, ∀ a : Fin n, 0 ≤ c i a)
    (hq : ∀ r : Fin p, 0 ≤ alignMinProj c lInv r)
    (hw0 : ∀ r : Fin p, 0 < w t₀ r) (hy0 : ∀ i : Fin m, 0 < y t₀ i)
    (hcond : ∀ i : Fin m, ∀ r : Fin p, ⟪c i + l r, alignUpperVec c l lInv⟫ < 1) (r : Fin p) :
    ∃ K > 0, ∃ δ > 0, ∃ t₁ ∈ Ici t₀, ∀ t ∈ Ici t₁,
      (w t r) ^ 2 ≤ K ^ 2 * Real.exp (-2 * δ * (t - t₁)) * ∑ j : Fin m, (y t j) ^ 2 := by
  obtain ⟨K, hK, δ, hδ, t₁, ht₁, hbd⟩ :=
    w_sq_le_exp_mul_ySq hm hsol hlInv hl_nonneg hc_nonneg hq hw0 hy0 fun i ↦ hcond i r
  exact ⟨K, hK, δ, hδ, t₁, ht₁, fun t ht ↦ (hbd t ht).2⟩

private lemma le_liminf_inner_of_w_decay {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y)
    (hdiv : Tendsto (fun t ↦ ∫ s in t₀..t, ∑ i : Fin m, (y s i) ^ 2) atTop atTop)
    (hw_dec : ∀ r : Fin p, ∃ K > 0, ∃ δ > 0, ∃ t₁ ∈ Ici t₀, ∀ t ∈ Ici t₁,
      (w t r) ^ 2 ≤ K ^ 2 * Real.exp (-2 * δ * (t - t₁)) * ∑ j : Fin m, (y t j) ^ 2)
    (v : EuclideanSpace ℝ (Fin n)) (A : ℝ) (hA : ∀ i : Fin m, A ≤ ⟪v, c i⟫) :
    A ≤ liminf (fun t ↦ ⟪v, x t⟫) atTop := by
  choose K _ δ hδ t₁ _ hbd using hw_dec
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev_w : ∀ᶠ t in atTop, ∀ r : Fin p,
      |⟪v, l r⟫| * (w t r) ^ 2 ≤ (ε / ((p : ℝ) + 1)) * ∑ j : Fin m, (y t j) ^ 2 := by
    rw [eventually_all]; intro r
    have hcoeff_lim : Tendsto (fun t ↦ |⟪v, l r⟫| * (K r) ^ 2 *
        Real.exp (-2 * δ r * (t - t₁ r))) atTop (𝓝 0) :=
      (tendsto_mul_exp_neg_sub (|⟪v, l r⟫| * (K r) ^ 2) (by linarith [hδ r] : 0 < 2 * δ r)
        (t₁ r)).congr fun t ↦ by ring_nf
    filter_upwards [eventually_ge_atTop (t₁ r),
      hcoeff_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / ((p : ℝ) + 1) by positivity))]
      with t ht hct
    calc |⟪v, l r⟫| * (w t r) ^ 2
      _ ≤ (|⟪v, l r⟫| * (K r) ^ 2 * Real.exp (-2 * δ r * (t - t₁ r))) *
            ∑ j : Fin m, (y t j) ^ 2 := by
          have := mul_le_mul_of_nonneg_left (hbd r t ht) (abs_nonneg ⟪v, l r⟫); linarith
      _ ≤ (ε / ((p : ℝ) + 1)) * ∑ j : Fin m, (y t j) ^ 2 :=
          mul_le_mul_of_nonneg_right hct.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  obtain ⟨tstar, htstar_ge⟩ := eventually_atTop.mp ((eventually_ge_atTop t₀).and hev_w)
  have htstar_t₀ : t₀ ≤ tstar := (htstar_ge tstar le_rfl).1
  have hge_w : ∀ t ∈ Ici tstar,
      ∑ r : Fin p, (w t r) ^ 2 * ⟪v, l r⟫ ≤ ε * ∑ j : Fin m, (y t j) ^ 2 := fun t ht ↦ by
    have hsum : ∑ r : Fin p, (w t r) ^ 2 * ⟪v, l r⟫ ≤
        ∑ r : Fin p, |⟪v, l r⟫| * (w t r) ^ 2 := Finset.sum_le_sum fun r _ ↦ by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    refine hsum.trans ((Finset.sum_le_sum fun r _ ↦ (htstar_ge t ht).2 r).trans ?_)
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
    have hle1 : (p : ℝ) * (ε / ((p : ℝ) + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (p : ℝ) + 1)]; nlinarith [hε.le]
    exact mul_le_mul_of_nonneg_right hle1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hg_ge : ∀ t ∈ Ici tstar,
      (-⟪v, x t⟫ + (A - ε)) * ∑ i : Fin m, (y t i) ^ 2 ≤
        -(∑ i : Fin m, (y t i) ^ 2) * ⟪v, x t⟫ + ∑ i : Fin m, (y t i) ^ 2 * ⟪v, c i⟫ -
          ∑ r : Fin p, (w t r) ^ 2 * ⟪v, l r⟫ := fun t ht ↦ by
    have hc_ge : A * ∑ i : Fin m, (y t i) ^ 2 ≤ ∑ i : Fin m, (y t i) ^ 2 * ⟪v, c i⟫ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_comm A]; exact mul_le_mul_of_nonneg_left (hA i) (sq_nonneg _)
    linarith [hge_w t ht]
  have hbd_in : ∀ t ∈ Ici tstar, ⟪v, x t⟫ ≤ ‖v‖ := fun t ht ↦
    (real_inner_le_norm v (x t)).trans ((mul_le_mul_of_nonneg_left
      (hsol.norm_x_le_one (htstar_t₀.trans ht)) (norm_nonneg _)).trans_eq (mul_one _))
  have hlim := le_liminf_of_hasDerivWithinAt_ge_sub_mul
    ((continuousOn_const.inner hsol.continuousOn_x).mono (Ici_subset_Ici.mpr htstar_t₀))
    (hsol.continuousOn_ySq.mono (Ici_subset_Ici.mpr htstar_t₀))
    (fun t ht ↦ (hasDerivWithinAt_inner_x hsol v (htstar_t₀.trans ht)).mono
      (Ici_subset_Ici.mpr htstar_t₀))
    hg_ge (tendsto_integral_tail hsol.continuousOn_ySq htstar_t₀ hdiv) hbd_in
  linarith

/-- **Appendix A.2.2 Lemma 4, Part 1 (`main.tex:998-1002`)**: if `w t₀ r > 0`, `y t₀ i > 0`,
`c_{ia}, l_{ra} ≥ 0`, `q^r ≥ 0`, and `⟪c i + l r, C̃⟫ < 1` for all `i`, then `w t r → 0`. -/
theorem tendsto_w_zero_of_alignment {n m p : ℕ} (hm : 0 < m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {lInv : Matrix (Fin n) (Fin p) ℝ} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) (hlInv : lInv * couplingMatrix l = 1)
    (hl_nonneg : ∀ r : Fin p, ∀ a : Fin n, 0 ≤ l r a)
    (hc_nonneg : ∀ i : Fin m, ∀ a : Fin n, 0 ≤ c i a)
    (hq : ∀ r : Fin p, 0 ≤ alignMinProj c lInv r)
    (hw0 : ∀ r : Fin p, 0 < w t₀ r) (hy0 : ∀ i : Fin m, 0 < y t₀ i)
    {r : Fin p} (hcond : ∀ i : Fin m, ⟪c i + l r, alignUpperVec c l lInv⟫ < 1) :
    Tendsto (fun t ↦ w t r) atTop (𝓝 0) := by
  obtain ⟨K, -, δ, hδ, t₁, -, hbd⟩ :=
    w_sq_le_exp_mul_ySq hm hsol hlInv hl_nonneg hc_nonneg hq hw0 hy0 hcond
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_mul_exp_neg_sub K hδ t₁)
    (eventually_ge_atTop t₀ |>.mono fun t ht ↦ (w_pos_of_init_pos hsol (hw0 r) ht).le)
    (eventually_ge_atTop t₁ |>.mono fun t ht ↦ (hbd t ht).1)

/-- **Appendix A.2.2 Lemma 4, Part 2 (`main.tex:1003-1006`)**: if `⟪c i + l r, C̃⟫ < 1` holds for
all `i` and `r`, then `c_a = coordMin c a ≤ liminf x_a(t)` for every coordinate `a`. -/
theorem liminf_x_ge_coordMin_of_alignment {n m p : ℕ} (hm : 0 < m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {lInv : Matrix (Fin n) (Fin p) ℝ} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) (hlInv : lInv * couplingMatrix l = 1)
    (hl_nonneg : ∀ r : Fin p, ∀ a : Fin n, 0 ≤ l r a)
    (hc_nonneg : ∀ i : Fin m, ∀ a : Fin n, 0 ≤ c i a)
    (hq : ∀ r : Fin p, 0 ≤ alignMinProj c lInv r)
    (hw0 : ∀ r : Fin p, 0 < w t₀ r) (hy0 : ∀ i : Fin m, 0 < y t₀ i)
    (hcond : ∀ i : Fin m, ∀ r : Fin p, ⟪c i + l r, alignUpperVec c l lInv⟫ < 1)
    (a : Fin n) :
    coordMin c a ≤ liminf (fun t ↦ x t a) atTop := by
  have hlim := le_liminf_inner_of_w_decay hsol
    (tendsto_integral_ySq_atTop_of_alignMinProj_nonneg hm hsol hlInv hq hw0 hy0)
    (w_sq_decay_all hm hsol hlInv hl_nonneg hc_nonneg hq hw0 hy0 hcond)
    (WithLp.toLp 2 (Pi.single a 1)) (coordMin c a)
    (fun i ↦ by rw [single_inner]; exact coordMin_le c i a)
  rwa [liminf_congr (Eventually.of_forall fun t ↦ single_inner a (x t))] at hlim

/-- **Coordinatewise dominance of the minimal convex-hull vector**: `c_a ≤ (c_∞)_a` and hence
`(c)^2 = ‖coordMinVec c‖^2 ≤ ‖chMinimal c‖^2` whenever `c_{ia} ≥ 0`. -/
theorem norm_sq_coordMinVec_le_norm_sq_chMinimal {n m : ℕ} (hm : 0 < m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} (hc_nonneg : ∀ i : Fin m, ∀ a : Fin n, 0 ≤ c i a) :
    ‖coordMinVec c‖ ^ 2 ≤ ‖chMinimal c‖ ^ 2 := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {v | ∀ a : Fin n, coordMin c a ≤ v a}
  have hconv : Convex ℝ S := fun u hu v hv α β hα hβ hsum a ↦ by
    calc coordMin c a = α * coordMin c a + β * coordMin c a := by rw [← add_mul, hsum, one_mul]
      _ ≤ α * u a + β * v a :=
          add_le_add (mul_le_mul_of_nonneg_left (hu a) hα) (mul_le_mul_of_nonneg_left (hv a) hβ)
      _ = (α • u + β • v) a := by simp
  have hmem := convexHull_min
    (fun _ hv ↦ by rcases hv with ⟨i, rfl⟩; exact fun a ↦ coordMin_le c i a) hconv
    (chMinimal_mem hm c)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hnn : 0 ≤ coordMin c a := (le_coordMin_iff hm c a 0).mpr fun i ↦ hc_nonneg i a
  rw [coordMinVec_apply]; exact pow_le_pow_left₀ hnn (hmem a) 2

/-- **Appendix A.2.2 Theorem 5 (`main.tex:1031-1047`, eqs. 455, 1035–1036)**:
under `(c_i + l_r) · C̃ < 1` with `c_{ia}, l_{ra} ≥ 0` and `q^r ≥ 0`, all axion modes satisfy
`w t r → 0`, and `xiAut` obeys the lower bounds `‖coordMinVec c‖^2 ≤ ‖chMinimal c‖^2 ≤ liminf ξ`
and the upper bounds `limsup ξ ≤ ‖coordMaxVec c‖^2 ≤ ‖alignUpperVec c l lInv‖^2`. -/
theorem xiAut_bounds_of_alignment {n m p : ℕ} (hm : 0 < m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {lInv : Matrix (Fin n) (Fin p) ℝ} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) (hlInv : lInv * couplingMatrix l = 1)
    (hl_nonneg : ∀ r : Fin p, ∀ a : Fin n, 0 ≤ l r a)
    (hc_nonneg : ∀ i : Fin m, ∀ a : Fin n, 0 ≤ c i a)
    (hq : ∀ r : Fin p, 0 ≤ alignMinProj c lInv r)
    (hw0 : ∀ r : Fin p, 0 < w t₀ r) (hy0 : ∀ i : Fin m, 0 < y t₀ i)
    (hcond : ∀ i : Fin m, ∀ r : Fin p, ⟪c i + l r, alignUpperVec c l lInv⟫ < 1) :
    (∀ r : Fin p, Tendsto (fun t ↦ w t r) atTop (𝓝 0)) ∧
      ‖chMinimal c‖ ^ 2 ≤ liminf (fun t ↦ xiAut (x t) (w t)) atTop ∧
      ‖coordMinVec c‖ ^ 2 ≤ liminf (fun t ↦ xiAut (x t) (w t)) atTop ∧
      limsup (fun t ↦ xiAut (x t) (w t)) atTop ≤ ‖coordMaxVec c‖ ^ 2 ∧
      limsup (fun t ↦ xiAut (x t) (w t)) atTop ≤ ‖alignUpperVec c l lInv‖ ^ 2 := by
  let cInf : EuclideanSpace ℝ (Fin n) := chMinimal c
  have hcob_ge := (isBoundedUnder_le_of_Ici fun t ht ↦
    (norm_le_one_of_xiAut_add_sq_eq_one (hsol.sphere ht)).2.2.2).isCoboundedUnder_ge
  have hcob_le := (isBoundedUnder_ge_of_Ici (t₀ := t₀) fun t _ ↦
    xiAut_nonneg (x t) (w t)).isCoboundedUnder_le
  have hch_lo : ‖cInf‖ ^ 2 ≤ liminf (fun t ↦ xiAut (x t) (w t)) atTop := by
    rcases eq_or_lt_of_le (norm_nonneg cInf) with hc0 | hc_pos
    · rw [← hc0]; norm_num
      exact le_liminf_of_le hcob_ge (Eventually.of_forall fun t ↦ xiAut_nonneg (x t) (w t))
    · have hinner_lim := le_liminf_inner_of_w_decay hsol
        (tendsto_integral_ySq_atTop_of_alignMinProj_nonneg hm hsol hlInv hq hw0 hy0)
        (w_sq_decay_all hm hsol hlInv hl_nonneg hc_nonneg hq hw0 hy0 hcond) cInf
        (‖cInf‖ ^ 2) fun i ↦ by
          rw [real_inner_comm]
          simpa only [cInf] using norm_sq_chMinimal_le_inner hm c
            (subset_convexHull ℝ (Set.range c) ⟨i, rfl⟩)
      have hbdd_ge := isBoundedUnder_ge_of_Ici (a := -‖cInf‖) fun t ht ↦
        (abs_le.mp ((abs_real_inner_le_norm cInf (x t)).trans ((mul_le_mul_of_nonneg_left
          (hsol.norm_x_le_one ht) (norm_nonneg _)).trans_eq (mul_one _)))).1
      refine le_of_forall_lt_imp_le_of_dense fun u hu ↦ ?_
      rcases le_or_gt u 0 with hu0 | hu_pos
      · exact hu0.trans (le_liminf_of_le hcob_ge
          (Eventually.of_forall fun t ↦ xiAut_nonneg (x t) (w t)))
      · let b : ℝ := Real.sqrt u * ‖cInf‖
        have hb_nn : 0 ≤ b := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
        have hb_sq : b ^ 2 = u * ‖cInf‖ ^ 2 := by
          dsimp only [b]; rw [mul_pow, Real.sq_sqrt hu_pos.le]
        have hb_lt : b < ‖cInf‖ ^ 2 := by
          have hsq : b ^ 2 < (‖cInf‖ ^ 2) ^ 2 := by
            rw [hb_sq]; nlinarith [sq_pos_of_pos hc_pos]
          nlinarith [sq_nonneg ‖cInf‖]
        refine le_liminf_of_le hcob_ge ((eventually_lt_of_lt_liminf
          (hb_lt.trans_le hinner_lim) hbdd_ge).mono fun t ht ↦ ?_)
        have hcs : ⟪cInf, x t⟫ ^ 2 ≤ ‖cInf‖ ^ 2 * xiAut (x t) (w t) := by
          have hx_xi : ‖x t‖ ^ 2 ≤ xiAut (x t) (w t) := by
            rw [xiAut_def]
            linarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦ sq_nonneg (w t r)]
          calc ⟪cInf, x t⟫ ^ 2 ≤ (‖cInf‖ * ‖x t‖) ^ 2 :=
                pow_le_pow_left₀ (hb_nn.trans ht.le) (real_inner_le_norm cInf (x t)) 2
            _ = ‖cInf‖ ^ 2 * ‖x t‖ ^ 2 := by ring
            _ ≤ ‖cInf‖ ^ 2 * xiAut (x t) (w t) := mul_le_mul_of_nonneg_left hx_xi (sq_nonneg _)
        have hsq_b := pow_le_pow_left₀ hb_nn ht.le 2
        have hc2_pos : 0 < ‖cInf‖ ^ 2 := sq_pos_of_pos hc_pos
        nlinarith [hb_sq, hsq_b, hcs]
  have hmax_hi : limsup (fun t ↦ xiAut (x t) (w t)) atTop ≤ ‖coordMaxVec c‖ ^ 2 := by
    have hw_sq_lim : Tendsto (fun t ↦ ∑ r : Fin p, (w t r) ^ 2) atTop (𝓝 0) := by
      have hind : ∀ s : Finset (Fin p), Tendsto (fun t ↦ ∑ r ∈ s, (w t r) ^ 2) atTop (𝓝 0) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert r s hr ih =>
            have hw_r := (tendsto_w_zero_of_alignment hm hsol hlInv hl_nonneg hc_nonneg hq hw0 hy0
              fun i ↦ hcond i r).pow 2
            rw [zero_pow (by decide : 2 ≠ 0)] at hw_r
            simpa [Finset.sum_insert hr, add_zero] using hw_r.add ih
      exact hind Finset.univ
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hmax_nn : ∀ a : Fin n, 0 ≤ coordMax c a :=
      fun a ↦ (hc_nonneg ⟨0, hm⟩ a).trans (le_coordMax c ⟨0, hm⟩ a)
    let M : ℝ := ∑ a : Fin n, (2 * coordMax c a + 1)
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun a _ ↦ by linarith [hmax_nn a]
    let η : ℝ := min 1 (δ / (M + 1))
    have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hδ (by linarith))
    have hx_lo : ∀ᶠ t in atTop, ∀ a : Fin n, -η < x t a := eventually_all.mpr fun a ↦
      eventually_lt_of_lt_liminf (by
        have hmin_nn := (le_coordMin_iff hm c a 0).mpr fun i ↦ hc_nonneg i a
        linarith [liminf_x_ge_coordMin_of_alignment hm hsol hlInv hl_nonneg hc_nonneg hq hw0 hy0
          hcond a]) (isBoundedUnder_ge_of_Ici fun t ht ↦ (x_mem_Icc hsol ht a).1)
    have hx_hi : ∀ᶠ t in atTop, ∀ a : Fin n, x t a < coordMax c a + η :=
      eventually_all.mpr fun a ↦ eventually_lt_of_limsup_lt (by
        linarith [limsup_x_le_coordMax hm hsol hlInv hl_nonneg hq hw0 hy0 a])
        (isBoundedUnder_le_of_Ici fun t ht ↦ (x_mem_Icc hsol ht a).2)
    refine le_trans (limsup_le_of_le hcob_le (a := (∑ a : Fin n, (coordMax c a + η) ^ 2) + η) ?_)
      ?_
    · filter_upwards [hx_lo, hx_hi, hw_sq_lim.eventually (Iio_mem_nhds hη_pos)] with t hlo hhi hw
      have hx_sq : ‖x t‖ ^ 2 ≤ ∑ a : Fin n, (coordMax c a + η) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [← sq_abs (x t a)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_le.mpr ⟨by linarith [hlo a, hmax_nn a], (hhi a).le⟩) 2
      rw [xiAut_def]; exact add_le_add hx_sq hw.le
    · have hη_le1 : η ≤ 1 := min_le_left _ _
      have hsum_le : ∑ a : Fin n, (coordMax c a + η) ^ 2 ≤ ‖coordMaxVec c‖ ^ 2 + η * M := by
        have hexp : ∑ a : Fin n, (coordMax c a + η) ^ 2 ≤
            ∑ a : Fin n, ((coordMax c a) ^ 2 + η * (2 * coordMax c a + 1)) :=
          Finset.sum_le_sum fun a _ ↦ by nlinarith
        refine hexp.trans_eq ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
        simp only [coordMaxVec_apply]; rfl
      have hηM : η * (M + 1) ≤ δ := (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (by linarith)).trans_eq (div_mul_cancel₀ δ (by linarith : M + 1 ≠ 0))
      linarith
  have hup_hi : limsup (fun t ↦ xiAut (x t) (w t)) atTop ≤ ‖alignUpperVec c l lInv‖ ^ 2 := by
    refine hmax_hi.trans ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [coordMaxVec_apply]
    exact pow_le_pow_left₀ ((hc_nonneg ⟨0, hm⟩ a).trans (le_coordMax c ⟨0, hm⟩ a))
      (coordMax_le_alignUpperVec hm hl_nonneg hlInv c a) 2
  exact ⟨fun r ↦ tendsto_w_zero_of_alignment hm hsol hlInv hl_nonneg hc_nonneg hq hw0 hy0
    (fun i ↦ hcond i r), hch_lo, (norm_sq_coordMinVec_le_norm_sq_chMinimal hm hc_nonneg).trans
    hch_lo, hmax_hi, hup_hi⟩

/-- **Appendix A.2.2 Theorem 5 equality case (eq. 1041)**: if `alignUpperVec = coordMinVec c`,
then `xiAut (x t) (w t) → ‖coordMinVec c‖^2`. -/
theorem tendsto_xiAut_eq_of_alignment {n m p : ℕ} (hm : 0 < m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {lInv : Matrix (Fin n) (Fin p) ℝ} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) (hlInv : lInv * couplingMatrix l = 1)
    (hl_nonneg : ∀ r : Fin p, ∀ a : Fin n, 0 ≤ l r a)
    (hc_nonneg : ∀ i : Fin m, ∀ a : Fin n, 0 ≤ c i a)
    (hq : ∀ r : Fin p, 0 ≤ alignMinProj c lInv r)
    (hw0 : ∀ r : Fin p, 0 < w t₀ r) (hy0 : ∀ i : Fin m, 0 < y t₀ i)
    (hcond : ∀ i : Fin m, ∀ r : Fin p, ⟪c i + l r, alignUpperVec c l lInv⟫ < 1)
    (heq : alignUpperVec c l lInv = coordMinVec c) :
    Tendsto (fun t ↦ xiAut (x t) (w t)) atTop (𝓝 (‖coordMinVec c‖ ^ 2)) := by
  obtain ⟨-, -, hlo, -, hhi⟩ :=
    xiAut_bounds_of_alignment hm hsol hlInv hl_nonneg hc_nonneg hq hw0 hy0 hcond
  rw [heq] at hhi
  exact tendsto_of_le_liminf_of_limsup_le hlo hhi
    (isBoundedUnder_le_of_Ici fun t ht ↦
      (norm_le_one_of_xiAut_add_sq_eq_one (hsol.sphere ht)).2.2.2)
    (isBoundedUnder_ge_of_Ici (t₀ := t₀) fun t _ ↦ xiAut_nonneg (x t) (w t))

end Lemma4AndTheorem5

section Theorem6AndSignSymmetry

/-- **Appendix A.2.2 Theorem 6 (`main.tex:1051-1068`)**: if `⟪coordMaxVec c, alignUpperVec⟫ ≤ 1`,
then `limsup (xiAut (x t) (w t)) atTop ≤ ⟪coordMaxVec c, alignUpperVec c l lInv⟫`. Holds for all
`p ≥ n` with `lInv * couplingMatrix l = 1`. -/
theorem limsup_xiAut_le_inner_coordMax_alignUpper {n m p : ℕ} (hm : 0 < m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {lInv : Matrix (Fin n) (Fin p) ℝ} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) (hlInv : lInv * couplingMatrix l = 1)
    (hl_nonneg : ∀ r : Fin p, ∀ a : Fin n, 0 ≤ l r a)
    (hc_nonneg : ∀ i : Fin m, ∀ a : Fin n, 0 ≤ c i a)
    (hq : ∀ r : Fin p, 0 ≤ alignMinProj c lInv r)
    (hw0 : ∀ r : Fin p, 0 < w t₀ r) (hy0 : ∀ i : Fin m, 0 < y t₀ i)
    (hcond : ⟪coordMaxVec c, alignUpperVec c l lInv⟫ ≤ 1) :
    limsup (fun t ↦ xiAut (x t) (w t)) atTop ≤ ⟪coordMaxVec c, alignUpperVec c l lInv⟫ := by
  have hcob_le := (isBoundedUnder_ge_of_Ici (t₀ := t₀) fun t _ ↦
    xiAut_nonneg (x t) (w t)).isCoboundedUnder_le
  rcases hcond.eq_or_lt with heq | hlt
  · rw [heq]; exact limsup_le_of_le hcob_le (eventually_ge_atTop t₀ |>.mono fun t ht ↦
      (norm_le_one_of_xiAut_add_sq_eq_one (hsol.sphere ht)).2.2.2)
  · refine le_of_forall_pos_lt_add fun η' hη' ↦ ?_
    let η : ℝ := min (η' / 3) ((1 - ⟪coordMaxVec c, alignUpperVec c l lInv⟫) / 2)
    have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
    have hη_lt : η < 1 - ⟪coordMaxVec c, alignUpperVec c l lInv⟫ :=
      (min_le_right _ _).trans_lt (by linarith)
    let S_c : ℝ := ∑ a : Fin n, coordMax c a
    have hSc_nn : 0 ≤ S_c :=
      Finset.sum_nonneg fun a _ ↦ (hc_nonneg ⟨0, hm⟩ a).trans (le_coordMax c ⟨0, hm⟩ a)
    let ε : ℝ := η / (S_c + 1); have hε_pos : 0 < ε := div_pos hη_pos (by linarith)
    obtain ⟨tstar, htstar_ge⟩ := eventually_atTop.mp ((eventually_ge_atTop t₀).and
      (eventually_x_le_alignUpperVec hm hsol hlInv hl_nonneg hq hw0 hy0 hε_pos))
    have htstar_t₀ : t₀ ≤ tstar := (htstar_ge tstar le_rfl).1
    let ζ : ℝ → ℝ := fun s ↦ ∑ i : Fin m, (y s i) ^ 2
    let ζ' : ℝ → ℝ := fun s ↦ ∑ i : Fin m, 2 * (1 - ζ s - ⟪c i, x s⟫) * (y s i) ^ 2
    let α : ℝ := 1 - ⟪coordMaxVec c, alignUpperVec c l lInv⟫ - η
    have hα_pos : 0 < α := by dsimp only [α]; linarith
    have hζ_pos : ∀ s ∈ Ici tstar, 0 < ζ s := fun s hs ↦
      (sq_pos_of_pos (y_pos_of_init_pos hsol (hy0 ⟨0, hm⟩) (htstar_t₀.trans hs))).trans_le
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (y s j)) (Finset.mem_univ _))
    have hζ_le : ∀ s ∈ Ici tstar, ζ s ≤ 1 :=
      fun s hs ↦ (hsol.ySq_nonneg_le_one (htstar_t₀.trans hs)).2
    have hζ_deriv : ∀ s ∈ Ici tstar, HasDerivWithinAt ζ (ζ' s) (Ici tstar) s := fun s hs ↦
      (HasDerivWithinAt.fun_sum fun i _ ↦
        ((hsol.hasDerivWithinAt_y (htstar_t₀.trans hs) i).pow 2).congr_deriv (by ring)).mono
        (Ici_subset_Ici.mpr htstar_t₀)
    have hζ_ge : ∀ s ∈ Ici tstar, 2 * ζ s * (α - ζ s) ≤ ζ' s := fun s hs ↦ by
      have hdot_le : ∀ i : Fin m, ⟪c i, x s⟫ ≤ ⟪coordMaxVec c, alignUpperVec c l lInv⟫ + η :=
        fun i ↦ by
          have h2 : ∑ a : Fin n, c i a * x s a ≤
              ∑ a : Fin n, c i a * (alignUpperVec c l lInv a + ε) := Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left ((htstar_ge s hs).2 a) (hc_nonneg i a)
          have h3 : ∑ a : Fin n, c i a * (alignUpperVec c l lInv a + ε) ≤
              ∑ a : Fin n, coordMax c a * (alignUpperVec c l lInv a + ε) :=
            Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (le_coordMax c i a) <| by
              have := (hc_nonneg ⟨0, hm⟩ a).trans (le_coordMax c ⟨0, hm⟩ a)
              linarith [coordMax_le_alignUpperVec hm hl_nonneg hlInv c a]
          have h4 : ∑ a : Fin n, coordMax c a * (alignUpperVec c l lInv a + ε) =
              ⟪coordMaxVec c, alignUpperVec c l lInv⟫ + ε * S_c := by
            rw [inner_eq_sum]
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, coordMaxVec_apply]
            rw [mul_comm S_c ε]
          have hεS : ε * S_c ≤ η := by
            dsimp only [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
          rw [inner_eq_sum]; linarith
      calc 2 * ζ s * (α - ζ s)
        _ = ∑ i : Fin m, 2 * (α - ζ s) * (y s i) ^ 2 := by
            dsimp only [ζ]; rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ ∑ i : Fin m, 2 * (1 - ζ s - ⟪c i, x s⟫) * (y s i) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by nlinarith [hdot_le i, sq_nonneg (y s i)]
        _ = ζ' s := rfl
    have hlim_ζ := le_liminf_of_hasDerivWithinAt_logistic hα_pos.le
      (hsol.continuousOn_ySq.mono (Ici_subset_Ici.mpr htstar_t₀)) hζ_pos hζ_le hζ_deriv hζ_ge
    have hev_ζ := eventually_lt_of_lt_liminf (show α - η < liminf ζ atTop by linarith)
      (isBoundedUnder_ge_of_Ici fun s hs ↦ (hζ_pos s hs).le)
    have hxi_le : limsup (fun t ↦ xiAut (x t) (w t)) atTop ≤
        ⟪coordMaxVec c, alignUpperVec c l lInv⟫ + 2 * η := by
      refine limsup_le_of_le hcob_le ?_
      filter_upwards [eventually_ge_atTop t₀, hev_ζ] with t ht hζt
      have hsph := hsol.sphere ht; change xiAut (x t) (w t) + ζ t = 1 at hsph; linarith
    have hη_le : η ≤ η' / 3 := min_le_left _ _
    linarith

private lemma isRescaledSol_sign_w {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) (σ : Fin p → ℝ) (hσ : ∀ r : Fin p, (σ r) ^ 2 = 1) :
    IsRescaledSol c l t₀ x (fun t r ↦ σ r * w t r) y := fun t ht ↦ by
  obtain ⟨hxd, hwd, hyd, hsph⟩ := hsol t ht
  have hw_sq : ∀ r : Fin p, (σ r * w t r) ^ 2 = (w t r) ^ 2 :=
    fun r ↦ by rw [mul_pow, hσ r, one_mul]
  refine ⟨hxd.congr_deriv (by simp only [hw_sq]),
    fun r ↦ ((hwd r).const_mul (σ r)).congr_deriv (by ring), hyd, ?_⟩
  have hxi : xiAut (x t) (fun r ↦ σ r * w t r) = xiAut (x t) (w t) := by
    rw [xiAut_def, xiAut_def]; simp only [hw_sq]
  rwa [hxi]

private lemma signFlip_pos {x : ℝ} (hx : x ≠ 0) :
    0 < (if 0 < x then (1 : ℝ) else -1) * x ∧ (if 0 < x then (1 : ℝ) else -1) ^ 2 = 1 := by
  split_ifs with h
  · exact ⟨by linarith, by norm_num⟩
  · exact ⟨by nlinarith [lt_of_le_of_ne (not_lt.mp h) hx], by norm_num⟩

private lemma aut_to_rescaled_pos {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    {f : ℝ → ℝ} (hsol : IsAutonomousSol c l t₀ x w y f) (hf0 : 0 < f t₀)
    (hw0 : ∀ r : Fin p, w t₀ r ≠ 0) (hy0 : ∀ i : Fin m, 0 < y t₀ i) :
    let s := rescaledTime t₀ f
    let σ : Fin p → ℝ := fun r ↦ if 0 < w t₀ r then 1 else -1
    IsRescaledSol c l t₀ (x ∘ s) (fun t r ↦ σ r * (w ∘ s) t r) (y ∘ s) ∧
      (∀ r : Fin p, (σ r) ^ 2 = 1) ∧ (∀ r : Fin p, 0 < σ r * (w ∘ s) t₀ r) ∧
      (∀ i : Fin m, 0 < (y ∘ s) t₀ i) ∧
      (∀ t : ℝ, xiAut ((x ∘ s) t) (fun r ↦ σ r * (w ∘ s) t r) =
        xiAut ((x ∘ s) t) ((w ∘ s) t)) ∧
      (∀ t ∈ Ici t₀, (0 : ℝ) ≤ xiAut (x t) (w t) ∧ xiAut (x t) (w t) ≤ 1) := by
  intro s σ
  have hσ_sq : ∀ r : Fin p, (σ r) ^ 2 = 1 := fun r ↦ (signFlip_pos (hw0 r)).2
  have hs0 : s t₀ = t₀ := rescaledTime_init hsol hf0
  refine ⟨isRescaledSol_sign_w (isRescaledSol_of_isAutonomousSol hsol hf0) σ hσ_sq, hσ_sq,
    fun r ↦ by dsimp only [Function.comp_apply]; rw [hs0]; exact (signFlip_pos (hw0 r)).1,
    fun i ↦ by dsimp only [Function.comp_apply]; rw [hs0]; exact hy0 i,
    fun t ↦ by rw [xiAut_def, xiAut_def]; simp only [mul_pow, hσ_sq, one_mul],
    fun t ht ↦ ⟨xiAut_nonneg _ _,
      (norm_le_one_of_xiAut_add_sq_eq_one (hsol t ht).2.2.2.2).2.2.2⟩⟩

/-- **Autonomous-system Theorem 5 lift (`IsAutonomousSol`)**: lifts `w → 0` and `xiAut` bounds
from `IsRescaledSol` to `IsAutonomousSol` for arbitrary nonzero initial `w t₀ r ≠ 0`. -/
theorem xiAut_bounds_of_isAutonomousSol_alignment {n m p : ℕ} (hm : 0 < m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {lInv : Matrix (Fin n) (Fin p) ℝ} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    {f : ℝ → ℝ} (hsol : IsAutonomousSol c l t₀ x w y f) (hf0 : 0 < f t₀)
    (hlInv : lInv * couplingMatrix l = 1)
    (hl_nonneg : ∀ r : Fin p, ∀ a : Fin n, 0 ≤ l r a)
    (hc_nonneg : ∀ i : Fin m, ∀ a : Fin n, 0 ≤ c i a)
    (hq : ∀ r : Fin p, 0 ≤ alignMinProj c lInv r)
    (hw0 : ∀ r : Fin p, w t₀ r ≠ 0) (hy0 : ∀ i : Fin m, 0 < y t₀ i)
    (hcond : ∀ i : Fin m, ∀ r : Fin p, ⟪c i + l r, alignUpperVec c l lInv⟫ < 1) :
    (∀ r : Fin p, Tendsto (fun t ↦ w t r) atTop (𝓝 0)) ∧
      ‖chMinimal c‖ ^ 2 ≤ liminf (fun t ↦ xiAut (x t) (w t)) atTop ∧
      limsup (fun t ↦ xiAut (x t) (w t)) atTop ≤ ‖alignUpperVec c l lInv‖ ^ 2 := by
  obtain ⟨hres, hσ_sq, hw_pos, hy_pos, hxi_eq, hxi_bd⟩ :=
    aut_to_rescaled_pos hsol hf0 hw0 hy0
  obtain ⟨hw_lim, hlo, -, -, hhi⟩ := xiAut_bounds_of_alignment hm hres hlInv hl_nonneg hc_nonneg
    hq hw_pos hy_pos hcond
  refine ⟨fun r ↦ ?_, ?_, ?_⟩
  · have hmul := (hw_lim r).const_mul (if 0 < w t₀ r then (1 : ℝ) else -1)
    rw [mul_zero] at hmul
    exact (tendsto_comp_rescaledTime_iff hsol hf0).mpr (hmul.congr fun t ↦ by
      dsimp only [Function.comp_apply]
      calc _ = ((if 0 < w t₀ r then (1 : ℝ) else -1) ^ 2) * w (rescaledTime t₀ f t) r := by ring
        _ = w (rescaledTime t₀ f t) r := by rw [hσ_sq r, one_mul])
  · rw [← liminf_comp_rescaledTime hsol hf0 hxi_bd]
    exact hlo.trans_eq (liminf_congr (Eventually.of_forall hxi_eq))
  · rw [← limsup_comp_rescaledTime hsol hf0 hxi_bd]
    exact (limsup_congr (Eventually.of_forall hxi_eq)).symm.trans_le hhi

/-- **Autonomous-system Theorem 6 lift (`IsAutonomousSol`)**: lifts
`limsup xiAut ≤ ⟪coordMaxVec c, alignUpperVec c l lInv⟫` to `IsAutonomousSol` for `w t₀ r ≠ 0`. -/
theorem limsup_xiAut_le_of_isAutonomousSol_alignment {n m p : ℕ} (hm : 0 < m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {lInv : Matrix (Fin n) (Fin p) ℝ} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    {f : ℝ → ℝ} (hsol : IsAutonomousSol c l t₀ x w y f) (hf0 : 0 < f t₀)
    (hlInv : lInv * couplingMatrix l = 1)
    (hl_nonneg : ∀ r : Fin p, ∀ a : Fin n, 0 ≤ l r a)
    (hc_nonneg : ∀ i : Fin m, ∀ a : Fin n, 0 ≤ c i a)
    (hq : ∀ r : Fin p, 0 ≤ alignMinProj c lInv r)
    (hw0 : ∀ r : Fin p, w t₀ r ≠ 0) (hy0 : ∀ i : Fin m, 0 < y t₀ i)
    (hcond : ⟪coordMaxVec c, alignUpperVec c l lInv⟫ ≤ 1) :
    limsup (fun t ↦ xiAut (x t) (w t)) atTop ≤ ⟪coordMaxVec c, alignUpperVec c l lInv⟫ := by
  obtain ⟨hres, -, hw_pos, hy_pos, hxi_eq, hxi_bd⟩ :=
    aut_to_rescaled_pos hsol hf0 hw0 hy0
  have hhi := limsup_xiAut_le_inner_coordMax_alignUpper hm hres hlInv hl_nonneg hc_nonneg
    hq hw_pos hy_pos hcond
  rw [← limsup_comp_rescaledTime hsol hf0 hxi_bd]
  exact (limsup_congr (Eventually.of_forall hxi_eq)).symm.trans_le hhi

end Theorem6AndSignSymmetry

section PhysicalAlignmentAndTwoField

private lemma autL_leftInv {n p : ℕ} {d : ℝ} (hd : 2 < d)
    {lam : Fin p → EuclideanSpace ℝ (Fin n)} {lamInv : Matrix (Fin n) (Fin p) ℝ}
    (hlamInv : lamInv * couplingMatrix lam = 1) :
    (gammaBound d • lamInv) * couplingMatrix (autL d lam) = 1 := by
  have hg_ne := (gammaBound_pos hd).ne'; ext a b
  simp only [Matrix.mul_apply, Matrix.smul_apply, couplingMatrix_apply,
    autL_eq_inv_gammaBound_smul hd, PiLp.smul_apply, smul_eq_mul, Matrix.one_apply]
  have hmul := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M a b) hlamInv
  simp only [Matrix.mul_apply, couplingMatrix_apply, Matrix.one_apply] at hmul
  rw [← hmul]; exact Finset.sum_congr rfl fun r _ ↦ by field_simp [hg_ne]

private lemma alignMinProj_aut {n m p : ℕ} (hm : 0 < m) {d : ℝ} (hd : 2 < d)
    (γ : Fin m → EuclideanSpace ℝ (Fin n)) (lamInv : Matrix (Fin n) (Fin p) ℝ) (r : Fin p) :
    alignMinProj (autC d γ) (gammaBound d • lamInv) r = alignMinProj γ lamInv r := by
  have hg_ne := (gammaBound_pos hd).ne'
  have hsum : ∀ i : Fin m,
      ∑ a : Fin n, autC d γ i a * (gammaBound d • lamInv) a r = ∑ a : Fin n, γ i a * lamInv a r :=
    fun i ↦ Finset.sum_congr rfl fun a _ ↦ by
      rw [autC_eq_inv_gammaBound_smul hd, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul,
        smul_eq_mul]; field_simp [hg_ne]
  refine le_antisymm ((le_alignMinProj_iff hm _ _ _ _).mpr fun i ↦ ?_)
    ((le_alignMinProj_iff hm _ _ _ _).mpr fun i ↦ ?_)
  · have h := alignMinProj_le (autC d γ) (gammaBound d • lamInv) i r; rwa [hsum i] at h
  · have h := alignMinProj_le γ lamInv i r; rwa [← hsum i] at h

private lemma alignUpperVec_aut {n m p : ℕ} (hm : 0 < m) {d : ℝ} (hd : 2 < d)
    (γ : Fin m → EuclideanSpace ℝ (Fin n)) (lam : Fin p → EuclideanSpace ℝ (Fin n))
    (lamInv : Matrix (Fin n) (Fin p) ℝ) :
    alignUpperVec (autC d γ) (autL d lam) (gammaBound d • lamInv) =
      (gammaBound d)⁻¹ • alignUpperVec γ lam lamInv := by
  rw [show autC d γ = fun i ↦ (gammaBound d)⁻¹ • γ i from
    funext fun i ↦ autC_eq_inv_gammaBound_smul hd γ i,
    show autL d lam = fun r ↦ (gammaBound d)⁻¹ • lam r from
      funext fun r ↦ autL_eq_inv_gammaBound_smul hd lam r]
  simpa only [inv_inv] using alignUpperVec_smul hm (inv_pos.mpr (gammaBound_pos hd)) γ lam lamInv

private lemma coordMinVec_aut {n m : ℕ} (hm : 0 < m) {d : ℝ} (hd : 2 < d)
    (γ : Fin m → EuclideanSpace ℝ (Fin n)) :
    coordMinVec (autC d γ) = (gammaBound d)⁻¹ • coordMinVec γ := by
  ext a
  rw [show autC d γ = fun i ↦ (gammaBound d)⁻¹ • γ i from
    funext fun i ↦ autC_eq_inv_gammaBound_smul hd γ i, coordMinVec_apply, PiLp.smul_apply,
    smul_eq_mul, coordMin_smul hm (inv_pos.mpr (gammaBound_pos hd)).le γ a, coordMinVec_apply]

private lemma coordMaxVec_aut {n m : ℕ} (hm : 0 < m) {d : ℝ} (hd : 2 < d)
    (γ : Fin m → EuclideanSpace ℝ (Fin n)) :
    coordMaxVec (autC d γ) = (gammaBound d)⁻¹ • coordMaxVec γ := by
  ext a
  rw [show autC d γ = fun i ↦ (gammaBound d)⁻¹ • γ i from
    funext fun i ↦ autC_eq_inv_gammaBound_smul hd γ i, coordMaxVec_apply, PiLp.smul_apply,
    smul_eq_mul, coordMax_smul hm (inv_pos.mpr (gammaBound_pos hd)).le γ a, coordMaxVec_apply]

private lemma chMinimal_aut {n m : ℕ} (hm : 0 < m) {d : ℝ} (hd : 2 < d)
    (γ : Fin m → EuclideanSpace ℝ (Fin n)) :
    chMinimal (autC d γ) = (gammaBound d)⁻¹ • chMinimal γ := by
  rw [show autC d γ = fun i ↦ (gammaBound d)⁻¹ • γ i from
    funext fun i ↦ autC_eq_inv_gammaBound_smul hd γ i,
    chMinimal_smul hm (inv_pos.mpr (gammaBound_pos hd)) γ]

private lemma sub_one_div_gammaBound_sq {d : ℝ} (hd : 2 < d) :
    (d - 1) * ((gammaBound d)⁻¹) ^ 2 = (d - 2) / 4 := by
  have hg_ne := (gammaBound_pos hd).ne'; rw [inv_pow, gammaBound_sq hd]
  have hd1 : d - 1 ≠ 0 := by linarith
  have hd2 : d - 2 ≠ 0 := by linarith
  field_simp [hd1, hd2, hg_ne]

private lemma flrw_cond_aut {n m p : ℕ} (hm : 0 < m) {d : ℝ} (hd : 2 < d)
    (γ : Fin m → EuclideanSpace ℝ (Fin n)) (lam : Fin p → EuclideanSpace ℝ (Fin n))
    (lamInv : Matrix (Fin n) (Fin p) ℝ)
    (hcond : ∀ i : Fin m, ∀ r : Fin p,
      ⟪γ i + lam r, alignUpperVec γ lam lamInv⟫ < (gammaBound d) ^ 2) :
    ∀ i r, ⟪autC d γ i + autL d lam r,
      alignUpperVec (autC d γ) (autL d lam) (gammaBound d • lamInv)⟫ < 1 := fun i r ↦ by
  have hsm : autC d γ i + autL d lam r = (gammaBound d)⁻¹ • (γ i + lam r) := by
    rw [autC_eq_inv_gammaBound_smul hd, autL_eq_inv_gammaBound_smul hd, smul_add]
  rw [hsm, alignUpperVec_aut hm hd, real_inner_smul_left, real_inner_smul_right]
  have hg_sq := sq_pos_of_pos (gammaBound_pos hd)
  calc _ = ⟪γ i + lam r, alignUpperVec γ lam lamInv⟫ / (gammaBound d) ^ 2 := by ring
    _ < (gammaBound d) ^ 2 / (gammaBound d) ^ 2 := div_lt_div_of_pos_right (hcond i r) hg_sq
    _ = 1 := div_self hg_sq.ne'

private lemma flrw_aut_setup {n m p : ℕ} (hm : 0 < m) {d κ : ℝ} {Λ : Fin m → ℝ}
    {γ : Fin m → EuclideanSpace ℝ (Fin n)} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    {lamInv : Matrix (Fin n) (Fin p) ℝ} {t₀ : ℝ}
    {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {ζ : ℝ → Fin p → ℝ}
    (hflrw : IsPhysicalFLRW d κ Λ γ lam t₀ H φ ζ)
    (hlamInv : lamInv * couplingMatrix lam = 1)
    (hlam_nonneg : ∀ r : Fin p, ∀ a : Fin n, 0 ≤ lam r a)
    (hγ_nonneg : ∀ i : Fin m, ∀ a : Fin n, 0 ≤ γ i a)
    (hq : ∀ r : Fin p, 0 ≤ alignMinProj γ lamInv r)
    (hζ0 : ∀ r : Fin p, derivWithin (fun s ↦ ζ s r) (Ici t₀) t₀ ≠ 0) :
    0 < autF d H t₀ ∧ (gammaBound d • lamInv) * couplingMatrix (autL d lam) = 1 ∧
      (∀ (r : Fin p) (a : Fin n), 0 ≤ autL d lam r a) ∧
      (∀ (i : Fin m) (a : Fin n), 0 ≤ autC d γ i a) ∧
      (∀ r : Fin p, 0 ≤ alignMinProj (autC d γ) (gammaBound d • lamInv) r) ∧
      (∀ r : Fin p, autW d κ t₀ lam H φ ζ t₀ r ≠ 0) ∧
      (∀ i : Fin m, 0 < autY d κ Λ γ H φ t₀ i) ∧
      (∀ t ∈ Ici t₀, (0 : ℝ) ≤ xiAut (autX d κ t₀ H φ t) (autW d κ t₀ lam H φ ζ t) ∧
        xiAut (autX d κ t₀ H φ t) (autW d κ t₀ lam H φ ζ t) ≤ 1) ∧
      (flrwEps t₀ H =ᶠ[atTop]
        fun t ↦ (d - 1) * xiAut (autX d κ t₀ H φ t) (autW d κ t₀ lam H φ ζ t)) := by
  have hd := hflrw.1; have hκ := hflrw.2.1; have hHt₀ := hflrw.2.2.2.1 t₀ self_mem_Ici
  have hα := (inv_pos.mpr (gammaBound_pos hd)).le
  refine ⟨by rw [autF_def]; exact mul_pos (by linarith) hHt₀, autL_leftInv hd hlamInv,
    fun r a ↦ by
      rw [autL_eq_inv_gammaBound_smul hd, PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg hα (hlam_nonneg r a),
    fun i a ↦ by
      rw [autC_eq_inv_gammaBound_smul hd, PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg hα (hγ_nonneg i a),
    fun r ↦ by rw [alignMinProj_aut hm hd]; exact hq r,
    fun r ↦ by
      rw [autW_def]
      have h1 := (Real.sqrt_pos.mpr (by linarith : 0 < d - 1)).ne'
      have h2 := (Real.sqrt_pos.mpr (by linarith : 0 < d - 2)).ne'
      exact mul_ne_zero (mul_ne_zero (div_ne_zero hκ.ne'
        (mul_ne_zero (mul_ne_zero h1 h2) hHt₀.ne')) (hζ0 r)) (Real.exp_ne_zero _),
    fun i ↦ autY_pos hd hκ hflrw.2.2.1 γ φ hHt₀ i,
    fun t ht ↦ ⟨xiAut_nonneg _ _,
      (norm_le_one_of_xiAut_add_sq_eq_one (xiAut_add_autY_sq_eq_one hflrw ht)).2.2.2⟩,
    eventually_ge_atTop t₀ |>.mono fun t ht ↦ flrwEps_eq_mul_xiAut hflrw ht⟩

/-- **Section 2.2.2 physical FLRW Theorem 5 (`main.tex:449-457`, eq. 455)**:
under `(γ_i + λ_r) · Γ̃ < Γ(d)^2` with `π_r ≥ 0` and `γ_{ia}, λ_{ra} ≥ 0`, all axion
autonomous modes decay `autW → 0` and the physical slow-roll parameter satisfies
`((d - 2) / 4) ‖chMinimal γ‖^2 ≤ liminf ε ≤ limsup ε ≤ ((d - 2) / 4) ‖alignUpperVec‖^2`. -/
theorem flrwEps_bounds_of_alignment {n m p : ℕ} (hm : 0 < m) {d κ : ℝ} {Λ : Fin m → ℝ}
    {γ : Fin m → EuclideanSpace ℝ (Fin n)} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    {lamInv : Matrix (Fin n) (Fin p) ℝ} {t₀ : ℝ}
    {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {ζ : ℝ → Fin p → ℝ}
    (hflrw : IsPhysicalFLRW d κ Λ γ lam t₀ H φ ζ) (hlamInv : lamInv * couplingMatrix lam = 1)
    (hlam_nonneg : ∀ r : Fin p, ∀ a : Fin n, 0 ≤ lam r a)
    (hγ_nonneg : ∀ i : Fin m, ∀ a : Fin n, 0 ≤ γ i a)
    (hq : ∀ r : Fin p, 0 ≤ alignMinProj γ lamInv r)
    (hζ0 : ∀ r : Fin p, derivWithin (fun s ↦ ζ s r) (Ici t₀) t₀ ≠ 0)
    (hcond : ∀ i : Fin m, ∀ r : Fin p,
      ⟪γ i + lam r, alignUpperVec γ lam lamInv⟫ < (gammaBound d) ^ 2) :
    (∀ r : Fin p, Tendsto (fun t ↦ autW d κ t₀ lam H φ ζ t r) atTop (𝓝 0)) ∧
      ((d - 2) / 4) * ‖chMinimal γ‖ ^ 2 ≤ liminf (flrwEps t₀ H) atTop ∧
      limsup (flrwEps t₀ H) atTop ≤ ((d - 2) / 4) * ‖alignUpperVec γ lam lamInv‖ ^ 2 := by
  have hd := hflrw.1
  obtain ⟨hf0, hlInv, hl_nn, hc_nn, hq_aut, hw0, hy0, hxi_bd, heps_eq⟩ :=
    flrw_aut_setup hm hflrw hlamInv hlam_nonneg hγ_nonneg hq hζ0
  obtain ⟨hw_lim, hxi_lo, hxi_hi⟩ := xiAut_bounds_of_isAutonomousSol_alignment hm
    (isAutonomousSol_of_isPhysicalFLRW hflrw) hf0 hlInv hl_nn hc_nn hq_aut hw0 hy0
    (flrw_cond_aut hm hd γ lam lamInv hcond)
  have hα_nn := (inv_pos.mpr (gammaBound_pos hd)).le
  refine ⟨hw_lim, ?_, ?_⟩
  · have hmul := mul_le_liminf_const_mul (show 0 < d - 1 by linarith) hxi_bd hxi_lo
    rw [liminf_congr heps_eq]; refine hmul.trans' (le_of_eq ?_)
    rw [chMinimal_aut hm hd, norm_smul, Real.norm_of_nonneg hα_nn, mul_pow, ← mul_assoc,
      sub_one_div_gammaBound_sq hd]
  · have hmul := limsup_const_mul_le (show 0 < d - 1 by linarith) hxi_bd hxi_hi
    rw [limsup_congr heps_eq]; refine hmul.trans_eq ?_
    rw [alignUpperVec_aut hm hd, norm_smul, Real.norm_of_nonneg hα_nn, mul_pow, ← mul_assoc,
      sub_one_div_gammaBound_sq hd]

/-- **Section 2.2.2 physical FLRW Theorem 5 equality case**: when `Γ̃ = coordMinVec γ`,
`flrwEps t₀ H t → ((d - 2) / 4) * ‖coordMinVec γ‖^2`. -/
theorem tendsto_flrwEps_eq_of_alignment {n m p : ℕ} (hm : 0 < m) {d κ : ℝ} {Λ : Fin m → ℝ}
    {γ : Fin m → EuclideanSpace ℝ (Fin n)} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    {lamInv : Matrix (Fin n) (Fin p) ℝ} {t₀ : ℝ}
    {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {ζ : ℝ → Fin p → ℝ}
    (hflrw : IsPhysicalFLRW d κ Λ γ lam t₀ H φ ζ) (hlamInv : lamInv * couplingMatrix lam = 1)
    (hlam_nonneg : ∀ r : Fin p, ∀ a : Fin n, 0 ≤ lam r a)
    (hγ_nonneg : ∀ i : Fin m, ∀ a : Fin n, 0 ≤ γ i a)
    (hq : ∀ r : Fin p, 0 ≤ alignMinProj γ lamInv r)
    (hζ0 : ∀ r : Fin p, derivWithin (fun s ↦ ζ s r) (Ici t₀) t₀ ≠ 0)
    (hcond : ∀ i : Fin m, ∀ r : Fin p,
      ⟪γ i + lam r, alignUpperVec γ lam lamInv⟫ < (gammaBound d) ^ 2)
    (heq : alignUpperVec γ lam lamInv = coordMinVec γ) :
    Tendsto (flrwEps t₀ H) atTop (𝓝 (((d - 2) / 4) * ‖coordMinVec γ‖ ^ 2)) := by
  have hd := hflrw.1; have hsol := isAutonomousSol_of_isPhysicalFLRW hflrw
  obtain ⟨hf0, hlInv, hl_nn, hc_nn, hq_aut, hw0, hy0, -, heps_eq⟩ :=
    flrw_aut_setup hm hflrw hlamInv hlam_nonneg hγ_nonneg hq hζ0
  obtain ⟨hres, -, hw_pos, hy_pos, hxi_eq, -⟩ := aut_to_rescaled_pos hsol hf0 hw0 hy0
  have heq_aut : alignUpperVec (autC d γ) (autL d lam) (gammaBound d • lamInv) =
      coordMinVec (autC d γ) := by rw [alignUpperVec_aut hm hd, coordMinVec_aut hm hd, heq]
  have hxi_s : Tendsto ((fun t ↦ xiAut (autX d κ t₀ H φ t) (autW d κ t₀ lam H φ ζ t)) ∘
      rescaledTime t₀ (autF d H)) atTop (𝓝 (‖coordMinVec (autC d γ)‖ ^ 2)) :=
    (tendsto_xiAut_eq_of_alignment hm hres hlInv hl_nn hc_nn hq_aut hw_pos hy_pos
      (flrw_cond_aut hm hd γ lam lamInv hcond) heq_aut).congr fun t ↦ hxi_eq t
  have heps_lim := (((tendsto_comp_rescaledTime_iff hsol hf0).mpr hxi_s).const_mul (d - 1)).congr'
    heps_eq.symm
  refine heps_lim.trans_eq ?_
  rw [coordMinVec_aut hm hd, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (gammaBound_pos hd)).le,
    mul_pow, ← mul_assoc, sub_one_div_gammaBound_sq hd]

/-- **Section 2.2.2 physical FLRW Theorem 6 (`main.tex:459-465`, eq. 464)**:
under `⟪coordMaxVec γ, alignUpperVec γ lam lamInv⟫ ≤ (gammaBound d)^2`,
`limsup (flrwEps t₀ H) atTop ≤ ((d - 2) / 4) * ⟪coordMaxVec γ, alignUpperVec γ lam lamInv⟫`. -/
theorem limsup_flrwEps_le_of_alignment {n m p : ℕ} (hm : 0 < m) {d κ : ℝ} {Λ : Fin m → ℝ}
    {γ : Fin m → EuclideanSpace ℝ (Fin n)} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    {lamInv : Matrix (Fin n) (Fin p) ℝ} {t₀ : ℝ}
    {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {ζ : ℝ → Fin p → ℝ}
    (hflrw : IsPhysicalFLRW d κ Λ γ lam t₀ H φ ζ) (hlamInv : lamInv * couplingMatrix lam = 1)
    (hlam_nonneg : ∀ r : Fin p, ∀ a : Fin n, 0 ≤ lam r a)
    (hγ_nonneg : ∀ i : Fin m, ∀ a : Fin n, 0 ≤ γ i a)
    (hq : ∀ r : Fin p, 0 ≤ alignMinProj γ lamInv r)
    (hζ0 : ∀ r : Fin p, derivWithin (fun s ↦ ζ s r) (Ici t₀) t₀ ≠ 0)
    (hcond : ⟪coordMaxVec γ, alignUpperVec γ lam lamInv⟫ ≤ (gammaBound d) ^ 2) :
    limsup (flrwEps t₀ H) atTop ≤
      ((d - 2) / 4) * ⟪coordMaxVec γ, alignUpperVec γ lam lamInv⟫ := by
  have hd := hflrw.1
  obtain ⟨hf0, hlInv, hl_nn, hc_nn, hq_aut, hw0, hy0, hxi_bd, heps_eq⟩ :=
    flrw_aut_setup hm hflrw hlamInv hlam_nonneg hγ_nonneg hq hζ0
  have hcond_aut : ⟪coordMaxVec (autC d γ),
      alignUpperVec (autC d γ) (autL d lam) (gammaBound d • lamInv)⟫ ≤ 1 := by
    rw [coordMaxVec_aut hm hd, alignUpperVec_aut hm hd, real_inner_smul_left,
      real_inner_smul_right]
    have hg_sq := sq_pos_of_pos (gammaBound_pos hd)
    calc _ = ⟪coordMaxVec γ, alignUpperVec γ lam lamInv⟫ / (gammaBound d) ^ 2 := by ring
      _ ≤ (gammaBound d) ^ 2 / (gammaBound d) ^ 2 := div_le_div_of_nonneg_right hcond hg_sq.le
      _ = 1 := div_self hg_sq.ne'
  have hxi_hi := limsup_xiAut_le_of_isAutonomousSol_alignment hm
    (isAutonomousSol_of_isPhysicalFLRW hflrw) hf0 hlInv hl_nn hc_nn hq_aut hw0 hy0 hcond_aut
  have hmul := limsup_const_mul_le (show 0 < d - 1 by linarith) hxi_bd hxi_hi
  rw [limsup_congr heps_eq]; refine hmul.trans_eq ?_
  rw [coordMaxVec_aut hm hd, alignUpperVec_aut hm hd, real_inner_smul_left, real_inner_smul_right]
  calc _ = ((d - 1) * ((gammaBound d)⁻¹) ^ 2) * ⟪coordMaxVec γ, alignUpperVec γ lam lamInv⟫ := by
        ring
    _ = ((d - 2) / 4) * ⟪coordMaxVec γ, alignUpperVec γ lam lamInv⟫ := by
        rw [sub_one_div_gammaBound_sq hd]

/-- **Section 2.2.1 diagonal specialization (`main.tex:350-352, 390`, Figure 3)**:
when `l` has positive diagonal entries `μ r > 0` and `lInv` is the diagonal inverse,
`alignUpperVec c l lInv = coordMaxVec c`. -/
theorem alignUpperVec_diag_eq_coordMaxVec {n m : ℕ} (hm : 0 < m)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) {μ : Fin n → ℝ} (hμ : ∀ r : Fin n, 0 < μ r) :
    let l : Fin n → EuclideanSpace ℝ (Fin n) :=
      fun r ↦ WithLp.toLp 2 (fun a ↦ if a = r then μ r else 0)
    let lInv : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a r ↦ if a = r then (μ r)⁻¹ else 0
    lInv * couplingMatrix l = 1 ∧ alignUpperVec c l lInv = coordMaxVec c := by
  intro l lInv; refine ⟨?_, ?_⟩
  · ext a b; simp only [Matrix.mul_apply, couplingMatrix_apply, Matrix.one_apply, l, lInv,
      Matrix.of_apply]
    by_cases hab : a = b
    · subst hab; rw [Finset.sum_eq_single a (fun r _ hr ↦ by simp [hr.symm])
        (fun h ↦ absurd (Finset.mem_univ a) h)]; simp [(hμ a).ne']
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases har : a = r
      · subst har; simp [Ne.symm hab]
      · simp [har]
  · ext a; rw [alignUpperVec_apply, coordMaxVec_apply]
    have hQ : ∀ r : Fin n, alignMaxProj c lInv r = coordMax c r * (μ r)⁻¹ := fun r ↦ by
      have hsum : ∀ i : Fin m, ∑ b : Fin n, c i b * lInv b r = c i r * (μ r)⁻¹ := fun i ↦ by
        rw [Finset.sum_eq_single r (fun b _ hb ↦ by simp [lInv, hb])
          (fun h ↦ absurd (Finset.mem_univ r) h)]; simp [lInv]
      apply le_antisymm
      · rw [alignMaxProj_le_iff hm]; intro i; rw [hsum i]
        exact mul_le_mul_of_nonneg_right (le_coordMax c i r) (inv_pos.mpr (hμ r)).le
      · rw [← div_eq_mul_inv, div_le_iff₀ (hμ r), coordMax_le_iff hm]; intro i
        calc c i r = (c i r * (μ r)⁻¹) * μ r := by field_simp [(hμ r).ne']
          _ ≤ alignMaxProj c lInv r * μ r := by
              rw [← hsum i]
              exact mul_le_mul_of_nonneg_right (le_alignMaxProj c lInv i r) (hμ r).le
    rw [Finset.sum_eq_single a (fun r _ hr ↦ by simp [l, hr.symm])
      (fun h ↦ absurd (Finset.mem_univ a) h)]
    simp only [l, ite_true, hQ a]; field_simp [(hμ a).ne']

/-- **Section 2.2.1 orthogonal `n = m = p = 2` bound (`main.tex:350-352`, Figure 3)**:
for orthogonal couplings `γ 0 = ![g₀, 0]`, `γ 1 = ![0, g₁]` (`0 ≤ g₀, g₁`) and
`lam 0 = ![l₀, 0]`, `lam 1 = ![0, l₁]` (`0 < l₀, l₁`), if `g₀^2 + g₁^2 ≤ (gammaBound d)^2`,
then `limsup (flrwEps t₀ H) atTop ≤ ((d - 2) / 4) * (g₀^2 + g₁^2)`. -/
theorem flrwEps_orth_twoField_bound {d κ t₀ g₀ g₁ l₀ l₁ : ℝ}
    (hg₀ : 0 ≤ g₀) (hg₁ : 0 ≤ g₁) (hl₀ : 0 < l₀) (hl₁ : 0 < l₁)
    {Λ : Fin 2 → ℝ} {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin 2)} {ζ : ℝ → Fin 2 → ℝ}
    (hflrw : IsPhysicalFLRW d κ Λ
      ![WithLp.toLp 2 ![g₀, 0], WithLp.toLp 2 ![0, g₁]]
      ![WithLp.toLp 2 ![l₀, 0], WithLp.toLp 2 ![0, l₁]] t₀ H φ ζ)
    (hζ0 : ∀ r : Fin 2, derivWithin (fun s ↦ ζ s r) (Ici t₀) t₀ ≠ 0)
    (hcond : g₀ ^ 2 + g₁ ^ 2 ≤ (gammaBound d) ^ 2) :
    limsup (flrwEps t₀ H) atTop ≤ ((d - 2) / 4) * (g₀ ^ 2 + g₁ ^ 2) := by
  let γ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![g₀, 0], WithLp.toLp 2 ![0, g₁]]
  let lam : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![l₀, 0], WithLp.toLp 2 ![0, l₁]]
  let μ : Fin 2 → ℝ := ![l₀, l₁]
  have hdiag := alignUpperVec_diag_eq_coordMaxVec (by decide : 0 < 2) γ (μ := μ)
    (fun r ↦ by fin_cases r <;> [exact hl₀; exact hl₁])
  let l_diag : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun r ↦ WithLp.toLp 2 (fun a ↦ if a = r then μ r else 0)
  let lamInv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a r ↦ if a = r then (μ r)⁻¹ else 0
  have hlam_eq : lam = l_diag := by ext r a; fin_cases r <;> fin_cases a <;> simp [lam, l_diag, μ]
  have hq : ∀ r : Fin 2, 0 ≤ alignMinProj γ lamInv r := fun r ↦ by
    rw [le_alignMinProj_iff (by decide : 0 < 2)]; intro i
    fin_cases r <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.sum_univ_two, γ, lamInv, μ,
        Matrix.of_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
        one_ne_zero, zero_ne_one, ↓reduceIte] <;> positivity
  have hcoordMax : coordMaxVec γ = WithLp.toLp 2 ![g₀, g₁] := by
    ext a; rw [coordMaxVec_apply]; fin_cases a
    · exact le_antisymm ((coordMax_le_iff (by decide : 0 < 2) γ 0 g₀).mpr fun i ↦ by
        fin_cases i <;> simp [γ, hg₀]) (by simpa [γ] using le_coordMax γ 0 0)
    · exact le_antisymm ((coordMax_le_iff (by decide : 0 < 2) γ 1 g₁).mpr fun i ↦ by
        fin_cases i <;> simp [γ, hg₁]) (by simpa [γ] using le_coordMax γ 1 1)
  have hinner : ⟪coordMaxVec γ, alignUpperVec γ lam lamInv⟫ = g₀ ^ 2 + g₁ ^ 2 := by
    rw [hlam_eq, hdiag.2, real_inner_self_eq_norm_sq, hcoordMax, EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_two]
  have hlInv : lamInv * couplingMatrix lam = 1 := by rw [hlam_eq]; exact hdiag.1
  have hres := limsup_flrwEps_le_of_alignment (by decide : 0 < 2) hflrw hlInv
    (fun r a ↦ by fin_cases r <;> fin_cases a <;> simp [hl₀.le, hl₁.le])
    (fun i a ↦ by fin_cases i <;> fin_cases a <;> simp [hg₀, hg₁]) hq hζ0 (hinner.symm ▸ hcond)
  rwa [hinner] at hres

/-- Explicit `2 × 2` inverse matrix `λ^{-1}` (`main.tex:385-386`, Section 2.2.1) for a pair of
non-orthogonal axion coupling vectors `lam : Fin 2 → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def twoFieldDualInv (lam : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let det := lam 0 0 * lam 1 1 - lam 0 1 * lam 1 0
  !![lam 1 1 / det, -lam 0 1 / det; -lam 1 0 / det, lam 0 0 / det]

/-- Entry-wise equation for `twoFieldDualInv`. -/
theorem twoFieldDualInv_def (lam : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    twoFieldDualInv lam =
      let det := lam 0 0 * lam 1 1 - lam 0 1 * lam 1 0
      !![lam 1 1 / det, -lam 0 1 / det; -lam 1 0 / det, lam 0 0 / det] := by rfl

/-- Dual vectors `λ^⊥_r` with components `(λ^⊥_r)_a = [(λ^{-1})^t]^{r a}` (`main.tex:386`). -/
noncomputable def twoFieldDualVec (lam : Fin 2 → EuclideanSpace ℝ (Fin 2)) (r : Fin 2) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun a ↦ twoFieldDualInv lam a r)

/-- Coordinate evaluation of `twoFieldDualVec`. -/
@[simp]
theorem twoFieldDualVec_apply (lam : Fin 2 → EuclideanSpace ℝ (Fin 2)) (r a : Fin 2) :
    twoFieldDualVec lam r a = twoFieldDualInv lam a r := by rfl

/-- Left inverse identity `twoFieldDualInv lam * couplingMatrix lam = 1` whenever
`lam 0 0 * lam 1 1 - lam 0 1 * lam 1 0 ≠ 0`. -/
theorem twoFieldDualInv_mul_couplingMatrix {lam : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (hdet : lam 0 0 * lam 1 1 - lam 0 1 * lam 1 0 ≠ 0) :
    twoFieldDualInv lam * couplingMatrix lam = 1 := by
  ext a b; revert a b
  simp only [Fin.forall_fin_two, twoFieldDualInv_def, Matrix.mul_apply, couplingMatrix_apply,
    Matrix.one_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, ↓reduceIte, zero_ne_one, one_ne_zero, div_mul_eq_mul_div, ← add_div]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [div_eq_one_iff_eq hdet]; ring
  · rw [div_eq_zero_iff]; left; ring
  · rw [div_eq_zero_iff]; left; ring
  · rw [div_eq_one_iff_eq hdet]; ring

/-- Right inverse identity `couplingMatrix lam * twoFieldDualInv lam = 1` whenever
`lam 0 0 * lam 1 1 - lam 0 1 * lam 1 0 ≠ 0`. -/
theorem couplingMatrix_mul_twoFieldDualInv {lam : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (hdet : lam 0 0 * lam 1 1 - lam 0 1 * lam 1 0 ≠ 0) :
    couplingMatrix lam * twoFieldDualInv lam = 1 := by
  ext r s; revert r s
  simp only [Fin.forall_fin_two, twoFieldDualInv_def, Matrix.mul_apply, couplingMatrix_apply,
    Matrix.one_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, ↓reduceIte, zero_ne_one, one_ne_zero, mul_div_assoc', ← add_div]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [div_eq_one_iff_eq hdet]; ring
  · rw [div_eq_zero_iff]; left; ring
  · rw [div_eq_zero_iff]; left; ring
  · rw [div_eq_one_iff_eq hdet]; ring

/-- Biorthogonality `⟪lam r, twoFieldDualVec lam s⟫ = if r = s then 1 else 0` (`main.tex:385`). -/
theorem inner_twoFieldDualVec {lam : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (hdet : lam 0 0 * lam 1 1 - lam 0 1 * lam 1 0 ≠ 0) (r s : Fin 2) :
    ⟪lam r, twoFieldDualVec lam s⟫ = if r = s then 1 else 0 := by
  rw [inner_eq_sum]
  have hmul := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M r s)
    (couplingMatrix_mul_twoFieldDualInv hdet)
  simp only [Matrix.mul_apply, couplingMatrix_apply, Matrix.one_apply] at hmul
  simpa only [twoFieldDualVec_apply] using hmul

/-- **Cone characterization (`main.tex:348`, Figure 4)**:
`∀ r : Fin 2, 0 ≤ alignMinProj γ (twoFieldDualInv lam) r` holds iff every `γ i` lies in the
convex cone `C(lam 0, lam 1)` generated by `lam 0` and `lam 1`. -/
theorem alignMinProj_twoField_nonneg_iff_cone {m : ℕ} (hm : 0 < m)
    {γ : Fin m → EuclideanSpace ℝ (Fin 2)} {lam : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (hdet : lam 0 0 * lam 1 1 - lam 0 1 * lam 1 0 ≠ 0) :
    (∀ r : Fin 2, 0 ≤ alignMinProj γ (twoFieldDualInv lam) r) ↔
      ∀ i : Fin m, ∃ α₀ : ℝ, 0 ≤ α₀ ∧ ∃ α₁ : ℝ, 0 ≤ α₁ ∧
        γ i = α₀ • lam 0 + α₁ • lam 1 := by
  have hlInv := twoFieldDualInv_mul_couplingMatrix hdet; constructor
  · intro hq i
    refine ⟨∑ a : Fin 2, γ i a * twoFieldDualInv lam a 0, (hq 0).trans (alignMinProj_le γ _ i 0),
      ∑ a : Fin 2, γ i a * twoFieldDualInv lam a 1, (hq 1).trans (alignMinProj_le γ _ i 1), ?_⟩
    ext b; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc γ i b = ∑ a : Fin 2, γ i a * (if a = b then (1 : ℝ) else 0) := by fin_cases b <;> simp
      _ = ∑ a : Fin 2, γ i a * ∑ r : Fin 2, twoFieldDualInv lam a r * lam r b :=
          Finset.sum_congr rfl fun a _ ↦ by
            have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M a b) hlInv
            simp only [Matrix.mul_apply, couplingMatrix_apply, Matrix.one_apply] at h; rw [h]
      _ = _ := by simp only [Fin.sum_univ_two]; ring
  · intro hcone r; rw [le_alignMinProj_iff hm]; intro i
    obtain ⟨α₀, hα₀, α₁, hα₁, hi⟩ := hcone i
    have h0 := inner_twoFieldDualVec hdet 0 r; have h1 := inner_twoFieldDualVec hdet 1 r
    rw [inner_eq_sum] at h0 h1
    have hdot : ∑ a : Fin 2, γ i a * twoFieldDualInv lam a r =
        α₀ * (if (0 : Fin 2) = r then 1 else 0) + α₁ * (if (1 : Fin 2) = r then 1 else 0) := by
      rw [← h0, ← h1, hi]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, twoFieldDualVec_apply,
        Fin.sum_univ_two]; ring
    rw [hdot]; fin_cases r <;> simp [hα₀, hα₁]

/-- **Section 2.2.1 non-orthogonal `n = m = p = 2` bound (`main.tex:393`, Figure 4)**:
when `lam 0, lam 1` are linearly independent in the first quadrant and `γ 0, γ 1` fall in the
convex cone `C(lam 0, lam 1)` with `⟪coordMaxVec γ, alignUpperVec γ lam (twoFieldDualInv lam)⟫
≤ (gammaBound d)^2`, `limsup (flrwEps t₀ H) atTop ≤ ((d - 2)/4) * ⟪coordMaxVec, alignUpperVec⟫`.
-/
theorem flrwEps_nonorth_twoField_bound {d κ t₀ : ℝ} {Λ : Fin 2 → ℝ}
    {γ lam : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin 2)} {ζ : ℝ → Fin 2 → ℝ}
    (hflrw : IsPhysicalFLRW d κ Λ γ lam t₀ H φ ζ)
    (hlam_nonneg : ∀ r a : Fin 2, 0 ≤ lam r a)
    (hdet : lam 0 0 * lam 1 1 - lam 0 1 * lam 1 0 ≠ 0)
    (hcone : ∀ i : Fin 2, ∃ α₀ : ℝ, 0 ≤ α₀ ∧ ∃ α₁ : ℝ, 0 ≤ α₁ ∧
      γ i = α₀ • lam 0 + α₁ • lam 1)
    (hζ0 : ∀ r : Fin 2, derivWithin (fun s ↦ ζ s r) (Ici t₀) t₀ ≠ 0)
    (hcond : ⟪coordMaxVec γ, alignUpperVec γ lam (twoFieldDualInv lam)⟫ ≤ (gammaBound d) ^ 2) :
    limsup (flrwEps t₀ H) atTop ≤
      ((d - 2) / 4) * ⟪coordMaxVec γ, alignUpperVec γ lam (twoFieldDualInv lam)⟫ := by
  have hγ_nn : ∀ i a : Fin 2, 0 ≤ γ i a := fun i a ↦ by
    obtain ⟨α₀, hα₀, α₁, hα₁, hi⟩ := hcone i
    rw [hi]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hα₀ (hlam_nonneg 0 a)) (mul_nonneg hα₁ (hlam_nonneg 1 a))
  exact limsup_flrwEps_le_of_alignment (by decide : 0 < 2) hflrw
    (twoFieldDualInv_mul_couplingMatrix hdet) hlam_nonneg hγ_nn
    ((alignMinProj_twoField_nonneg_iff_cone (by decide : 0 < 2) hdet).mpr hcone) hζ0 hcond

end PhysicalAlignmentAndTwoField

end Papers.arxiv_2406_17030
