module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, Ion Necoara, "Moving
   higher-order Taylor approximations method for smooth constrained minimization problems",
   arXiv:2402.15022, https://arxiv.org/abs/2402.15022. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15022.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Regularized Taylor Model Calculus and Subproblem Slater Condition

Proves Fréchet and Hilbert-gradient formulas, joint two-point continuity, and the Mangasarian–
Fromovitz Slater-point construction for the regularized moving Taylor models `mtaConModel` and
`mtaObjModel` in Yassine Nabou and Ion Necoara, *Moving higher-order Taylor approximations method
for smooth constrained minimization problems* (`arXiv:2402.15022`,
`ex_article_rev2.tex`).

## Main declarations

- `Papers.arxiv_2402_15022.hasFDerivAt_norm_sub_pow`,
  `Papers.arxiv_2402_15022.hasFDerivAt_regPowerTerm`
- `Papers.arxiv_2402_15022.hasGradientAt_mtaConModel`,
  `Papers.arxiv_2402_15022.gradient_mtaConModel`,
  `Papers.arxiv_2402_15022.gradient_highOrderTaylorPoly_self`,
  `Papers.arxiv_2402_15022.gradient_mtaConModel_self`
- `Papers.arxiv_2402_15022.hasGradientAt_mtaObjModel`,
  `Papers.arxiv_2402_15022.gradient_mtaObjModel`
- `Papers.arxiv_2402_15022.continuous_gradient_mtaConModel`,
  `Papers.arxiv_2402_15022.continuous_gradient_mtaObjModel`,
  `Papers.arxiv_2402_15022.continuous_mtaConModel`
- `Papers.arxiv_2402_15022.exists_strict_mtaConModel_of_hasMFCQ`

## Source correspondence

Compiled TeX `ex_article_rev2.tex` (`arXiv:2402.15022`):
- Section 3 and Section 4 (`\label{lem:3}`, lines 459–466):
  `gradient_mtaConModel`, `gradient_mtaObjModel`, `continuous_gradient_mtaConModel`,
  `continuous_gradient_mtaObjModel`, `continuous_mtaConModel`.
- Section 4 Slater-condition derivation under `\label{ass:3}` (lines 356–370):
  `exists_strict_mtaConModel_of_hasMFCQ`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology Finset
open scoped BigOperators RealInnerProductSpace Gradient

namespace Papers.arxiv_2402_15022

/-! ### 1. Differentiation and Joint Continuity of Regularized Taylor Models -/

section ModelDifferentiation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fréchet derivative of `z ↦ ‖z - x‖ ^ (k + 1)` at `y : E` for `k ≥ 1`. -/
theorem hasFDerivAt_norm_sub_pow {k : ℕ} (hk : 1 ≤ k) (x y : E) :
    HasFDerivAt (fun z : E ↦ ‖z - x‖ ^ (k + 1))
      ((((k + 1 : ℕ) : ℝ) * ‖y - x‖ ^ (k - 1)) • innerSL ℝ (y - x)) y := by
  have hk1 : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < k + 1)
  convert (hasFDerivAt_norm_rpow (y - x) hk1).comp y ((hasFDerivAt_id y).sub_const x) using 1
  · ext z; exact (Real.rpow_natCast ‖z - x‖ (k + 1)).symm
  · rw [ContinuousLinearMap.comp_id]; congr 2
    rw [show (((k + 1 : ℕ) : ℝ) - 2) = ((k - 1 : ℕ) : ℝ) by
      have : ((k - 1 : ℕ) : ℝ) + 2 = ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k - 1 + 2 = k + 1)
      linarith, Real.rpow_natCast]

/-- Fréchet derivative of the scaled power regularizer `z ↦ (c / (k + 1)!) * ‖z - x‖ ^ (k + 1)` at
`y : E` for `k ≥ 1`. -/
theorem hasFDerivAt_regPowerTerm {k : ℕ} (hk : 1 ≤ k) (c : ℝ) (x y : E) :
    HasFDerivAt (fun z : E ↦ (c / ((k + 1).factorial : ℝ)) * ‖z - x‖ ^ (k + 1))
      (((c / (k.factorial : ℝ)) * ‖y - x‖ ^ (k - 1)) • innerSL ℝ (y - x)) y := by
  convert (hasFDerivAt_norm_sub_pow hk x y).const_mul (c / ((k + 1).factorial : ℝ)) using 1
  rw [smul_smul]; congr 1
  rw [Nat.factorial_succ]; push_cast
  have hk0 : (k.factorial : ℝ) ≠ 0 := by positivity
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hk0, hk1]

private lemma toDual_eq_innerSL [CompleteSpace E] (v : E) :
    InnerProductSpace.toDual ℝ E v = innerSL ℝ v := by
  ext u; simp

/-- Hilbert gradient of `z ↦ mtaConModel Fi q M_q z x` at `y` for a `C^q` function `Fi`
(`q ≥ 1`). -/
theorem hasGradientAt_mtaConModel [CompleteSpace E] {Fi : E → ℝ} {q : ℕ} (hq : 1 ≤ q) {x : E}
    (hFi : ContDiffAt ℝ q Fi x) (M_q : ℝ) (y : E) :
    HasGradientAt (fun z ↦ mtaConModel Fi q M_q z x)
      (∇ (fun z ↦ Optimization.highOrderTaylorPoly Fi q x z) y +
        ((M_q / (q.factorial : ℝ)) * ‖y - x‖ ^ (q - 1)) • (y - x)) y := by
  have htay_diff : DifferentiableAt ℝ (fun z ↦ Optimization.highOrderTaylorPoly Fi q x z) y :=
    (Optimization.hasFDerivAt_highOrderTaylorPoly hFi y).differentiableAt
  simp only [mtaConModel_def]
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, toDual_eq_innerSL (y - x)]
  have h1 : HasFDerivAt (fun z ↦ Optimization.highOrderTaylorPoly Fi q x z)
      (InnerProductSpace.toDual ℝ E (∇ (fun z ↦ Optimization.highOrderTaylorPoly Fi q x z) y)) y :=
    hasGradientAt_iff_hasFDerivAt.mp htay_diff.hasGradientAt
  have h2 := hasFDerivAt_regPowerTerm hq M_q x y
  exact h1.fun_add h2

/-- Explicit gradient formula for `z ↦ mtaConModel Fi q M_q z x` at `y`. -/
theorem gradient_mtaConModel [CompleteSpace E] {Fi : E → ℝ} {q : ℕ} (hq : 1 ≤ q) {x : E}
    (hFi : ContDiffAt ℝ q Fi x) (M_q : ℝ) (y : E) :
    ∇ (fun z ↦ mtaConModel Fi q M_q z x) y =
      ∇ (fun z ↦ Optimization.highOrderTaylorPoly Fi q x z) y +
        ((M_q / (q.factorial : ℝ)) * ‖y - x‖ ^ (q - 1)) • (y - x) :=
  (hasGradientAt_mtaConModel hq hFi M_q y).gradient

/-- At the expansion center `x`, the gradient of `z ↦ Optimization.highOrderTaylorPoly Fi q x z`
equals `∇ Fi x`. -/
theorem gradient_highOrderTaylorPoly_self [CompleteSpace E] {Fi : E → ℝ} {q : ℕ} (hq : 1 ≤ q)
    {x : E} (hFi : ContDiffAt ℝ q Fi x) :
    ∇ (fun z ↦ Optimization.highOrderTaylorPoly Fi q x z) x = ∇ Fi x := by
  have hfd := Optimization.hasFDerivAt_highOrderTaylorPoly hFi x
  have hsum : (∑ j ∈ Finset.range q, (1 / (j.factorial : ℝ)) •
      ((iteratedFDeriv ℝ (j + 1) Fi x).toContinuousLinearMap
        (fun _ : Fin (j + 1) ↦ x - x) 0)) = fderiv ℝ Fi x := by
    rw [Finset.sum_eq_single 0]
    · ext v
      simp only [Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
        ContinuousMultilinearMap.toContinuousLinearMap_apply]
      rw [iteratedFDeriv_one_apply]
      rfl
    · intro j hj hne
      ext v
      simp only [FunLike.coe_smul, Pi.smul_apply,
        ContinuousMultilinearMap.toContinuousLinearMap_apply,
        sub_self, smul_eq_mul, zero_apply]
      have hcoord : Function.update (fun _ : Fin (j + 1) ↦ (0 : E)) 0 v ⟨1, by omega⟩ = 0 := by
        simp [Function.update_of_ne]
      rw [(iteratedFDeriv ℝ (j + 1) Fi x).map_coord_zero ⟨1, by omega⟩ hcoord, mul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  rw [hsum] at hfd
  have h1 : fderiv ℝ (fun z ↦ Optimization.highOrderTaylorPoly Fi q x z) x = fderiv ℝ Fi x :=
    hfd.fderiv
  simp only [gradient, h1]

/-- At the expansion center `x`, the gradient of `z ↦ mtaConModel Fi q M_q z x` equals `∇ Fi x`. -/
theorem gradient_mtaConModel_self [CompleteSpace E] {Fi : E → ℝ} {q : ℕ} (hq : 1 ≤ q) {x : E}
    (hFi : ContDiffAt ℝ q Fi x) (M_q : ℝ) :
    ∇ (fun z ↦ mtaConModel Fi q M_q z x) x = ∇ Fi x := by
  rw [gradient_mtaConModel hq hFi M_q x, sub_self, smul_zero, add_zero,
    gradient_highOrderTaylorPoly_self hq hFi]

/-- Hilbert gradient of `z ↦ mtaObjModel F₀ p q M_p M z x` at `y` for a `C^p` function `F₀`
(`p, q ≥ 1`). -/
theorem hasGradientAt_mtaObjModel [CompleteSpace E] {F₀ : E → ℝ} {p q : ℕ} (hp : 1 ≤ p)
    (hq : 1 ≤ q) {x : E} (hF₀ : ContDiffAt ℝ p F₀ x) (M_p M : ℝ) (y : E) :
    HasGradientAt (fun z ↦ mtaObjModel F₀ p q M_p M z x)
      (∇ (fun z ↦ Optimization.highOrderTaylorPoly F₀ p x z) y +
        ((M_p / (p.factorial : ℝ)) * ‖y - x‖ ^ (p - 1)) • (y - x) +
        ((M / (q.factorial : ℝ)) * ‖y - x‖ ^ (q - 1)) • (y - x)) y := by
  have htay_diff : DifferentiableAt ℝ (fun z ↦ Optimization.highOrderTaylorPoly F₀ p x z) y :=
    (Optimization.hasFDerivAt_highOrderTaylorPoly hF₀ y).differentiableAt
  simp only [mtaObjModel_def]
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_add, map_smul, map_smul,
    toDual_eq_innerSL (y - x)]
  have h1 : HasFDerivAt (fun z ↦ Optimization.highOrderTaylorPoly F₀ p x z)
      (InnerProductSpace.toDual ℝ E (∇ (fun z ↦ Optimization.highOrderTaylorPoly F₀ p x z) y)) y :=
    hasGradientAt_iff_hasFDerivAt.mp htay_diff.hasGradientAt
  have h2 := hasFDerivAt_regPowerTerm hp M_p x y
  have h3 := hasFDerivAt_regPowerTerm hq M x y
  exact (h1.fun_add h2).fun_add h3

/-- Explicit gradient formula for `z ↦ mtaObjModel F₀ p q M_p M z x` at `y`. -/
theorem gradient_mtaObjModel [CompleteSpace E] {F₀ : E → ℝ} {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {x : E} (hF₀ : ContDiffAt ℝ p F₀ x) (M_p M : ℝ) (y : E) :
    ∇ (fun z ↦ mtaObjModel F₀ p q M_p M z x) y =
      ∇ (fun z ↦ Optimization.highOrderTaylorPoly F₀ p x z) y +
        ((M_p / (p.factorial : ℝ)) * ‖y - x‖ ^ (p - 1)) • (y - x) +
        ((M / (q.factorial : ℝ)) * ‖y - x‖ ^ (q - 1)) • (y - x) :=
  (hasGradientAt_mtaObjModel hp hq hF₀ M_p M y).gradient

private lemma continuous_iteratedFDeriv_toCLM {Fi : E → ℝ} {j : ℕ}
    (hcd : Continuous (iteratedFDeriv ℝ (j + 1) Fi)) :
    Continuous (fun p : E × E ↦
      (iteratedFDeriv ℝ (j + 1) Fi p.2).toContinuousLinearMap
        (fun _ : Fin (j + 1) ↦ p.1 - p.2) 0) := by
  rw [Metric.continuous_iff]
  intro ⟨y₀, x₀⟩ ε hε
  have hD_cont := Metric.continuous_iff.mp hcd x₀
  let D₀ := iteratedFDeriv ℝ (j + 1) Fi x₀
  let R : ℝ := ‖y₀ - x₀‖ + 2
  have hR_pos : 0 < R := by positivity
  have hδ₁_ex : ∃ δ₁ > 0, ∀ x : E, dist x x₀ < δ₁ →
      ‖iteratedFDeriv ℝ (j + 1) Fi x - D₀‖ * R ^ j < ε / 2 := by
    have hRj : 0 < R ^ j := pow_pos hR_pos j
    obtain ⟨δ₁, hδ₁, hD₁⟩ := hD_cont ((ε / 2) / R ^ j) (div_pos (half_pos hε) hRj)
    exact ⟨δ₁, hδ₁, fun x hx ↦ by
      have h1 := hD₁ x hx
      rw [dist_eq_norm] at h1
      exact (lt_div_iff₀ hRj).mp h1⟩
  obtain ⟨δ₁, hδ₁, hD₁⟩ := hδ₁_ex
  let L : ℝ := (j : ℝ) * ‖D₀‖ * R ^ j + 1
  have hL_pos : 0 < L := by positivity
  let δ : ℝ := min (min δ₁ (1 / 2)) ((ε / 4) / L)
  refine ⟨δ, lt_min (lt_min hδ₁ (by norm_num)) (div_pos (by linarith) hL_pos), ?_⟩
  rintro ⟨y, x⟩ hxy
  have hdy : ‖y - y₀‖ < δ := lt_of_le_of_lt (le_max_left _ _)
    (by simpa [Prod.dist_eq, dist_eq_norm] using hxy)
  have hdx : ‖x - x₀‖ < δ := lt_of_le_of_lt (le_max_right _ _)
    (by simpa [Prod.dist_eq, dist_eq_norm] using hxy)
  have hdx1 : dist x x₀ < δ₁ := by
    rw [dist_eq_norm]; exact hdx.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hdx_half : ‖x - x₀‖ < 1 / 2 := hdx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hdy_half : ‖y - y₀‖ < 1 / 2 := hdy.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  set v := y - x
  set v₀ := y₀ - x₀
  have hv_sub : ‖v - v₀‖ < 2 * δ := by
    have : v - v₀ = (y - y₀) - (x - x₀) := by simp [v, v₀]; abel
    rw [this]
    calc ‖(y - y₀) - (x - x₀)‖ ≤ ‖y - y₀‖ + ‖x - x₀‖ := norm_sub_le _ _
      _ < δ + δ := add_lt_add hdy hdx
      _ = 2 * δ := by ring
  have hv_le : ‖v‖ ≤ R := by
    have hv_eq : v = v₀ + (y - y₀) - (x - x₀) := by simp only [v, v₀]; abel
    rw [hv_eq]
    have htri1 : ‖v₀ + (y - y₀) - (x - x₀)‖ ≤ ‖v₀ + (y - y₀)‖ + ‖x - x₀‖ := norm_sub_le _ _
    have htri2 : ‖v₀ + (y - y₀)‖ ≤ ‖v₀‖ + ‖y - y₀‖ := norm_add_le _ _
    dsimp [R]; linarith
  have hv₀_le : ‖v₀‖ ≤ R := by dsimp [R]; linarith
  rw [dist_eq_norm]
  let A := (iteratedFDeriv ℝ (j + 1) Fi x).toContinuousLinearMap (fun _ : Fin (j + 1) ↦ v) 0
  let B := D₀.toContinuousLinearMap (fun _ : Fin (j + 1) ↦ v) 0
  let C := D₀.toContinuousLinearMap (fun _ : Fin (j + 1) ↦ v₀) 0
  have hAB : ‖A - B‖ ≤ ‖iteratedFDeriv ℝ (j + 1) Fi x - D₀‖ * R ^ j := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    change ‖(iteratedFDeriv ℝ (j + 1) Fi x - D₀) (Function.update (fun _ ↦ v) 0 u)‖ ≤ _
    calc ‖(iteratedFDeriv ℝ (j + 1) Fi x - D₀) (Function.update (fun _ ↦ v) 0 u)‖
        ≤ ‖iteratedFDeriv ℝ (j + 1) Fi x - D₀‖ *
            ∏ k : Fin (j + 1), ‖Function.update (fun _ : Fin (j + 1) ↦ v) 0 u k‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ (j + 1) Fi x - D₀‖ * (‖u‖ * ‖v‖ ^ j) := by
          congr 1; rw [Fin.prod_univ_succ]
          simp [Function.update_of_ne, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ‖iteratedFDeriv ℝ (j + 1) Fi x - D₀‖ * (‖u‖ * R ^ j) := by gcongr
      _ = ‖iteratedFDeriv ℝ (j + 1) Fi x - D₀‖ * R ^ j * ‖u‖ := by ring
  have hBC : ‖B - C‖ ≤ (j : ℝ) * ‖D₀‖ * R ^ j * ‖v - v₀‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    change ‖D₀ (Function.update (fun _ ↦ v) 0 u) - D₀ (Function.update (fun _ ↦ v₀) 0 u)‖ ≤ _
    let w : ℕ → Fin (j + 1) → E := fun k r ↦
      if r = 0 then u else if r.1 ≤ k then v else v₀
    have hw0 : w 0 = Function.update (fun _ ↦ v₀) 0 u := by
      ext r; by_cases hr : r = 0
      · subst hr; simp [w]
      · have hr1 : ¬ r.1 ≤ 0 := by
          have := Fin.val_ne_of_ne hr
          rw [Fin.val_zero] at this
          omega
        simp [w, hr, hr1]
    have hwj : w j = Function.update (fun _ ↦ v) 0 u := by
      ext r; by_cases hr : r = 0
      · subst hr; simp [w]
      · have hrj : r.1 ≤ j := Nat.lt_succ_iff.mp r.2
        simp [w, hr, hrj]
    rw [← hwj, ← hw0]
    have htele : ∀ n : ℕ, D₀ (w n) - D₀ (w 0) =
        ∑ k ∈ Finset.range n, (D₀ (w (k + 1)) - D₀ (w k)) := fun n ↦ by
      induction n with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
    rw [htele j]
    calc ‖∑ k ∈ Finset.range j, (D₀ (w (k + 1)) - D₀ (w k))‖
        ≤ ∑ k ∈ Finset.range j, ‖D₀ (w (k + 1)) - D₀ (w k)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range j, ‖D₀‖ * (‖u‖ * ‖v - v₀‖ * R ^ (j - 1)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkj : k < j := Finset.mem_range.mp hk
          let idx : Fin (j + 1) := ⟨k + 1, by omega⟩
          have hidx_ne : idx ≠ 0 := fun h ↦ absurd (congrArg Fin.val h) (by simp [idx])
          have hw_eq : w (k + 1) = Function.update (w k) idx v := by
            ext r
            by_cases hr : r = idx
            · subst hr; simp [w, hidx_ne, idx]
            · rw [Function.update_of_ne hr]
              by_cases hr0 : r = 0
              · simp [w, hr0]
              · simp only [w, hr0, ↓reduceIte]
                have hne : r.1 ≠ k + 1 := fun heq ↦ hr (Fin.ext heq)
                have hiff : r.1 ≤ k + 1 ↔ r.1 ≤ k := by omega
                simp [hiff]
          have hwk_idx : w k idx = v₀ := by simp [w, hidx_ne, idx]
          have hsub_eq : D₀ (w (k + 1)) - D₀ (w k) =
              D₀ (Function.update (w k) idx (v - v₀)) := by
            have hwk_upd : Function.update (w k) idx v₀ = w k :=
              Function.update_eq_self_iff.mpr hwk_idx.symm
            rw [D₀.map_update_sub (w k) idx v v₀, hwk_upd, hw_eq]
          rw [hsub_eq]
          calc ‖D₀ (Function.update (w k) idx (v - v₀))‖
              ≤ ‖D₀‖ * ∏ r : Fin (j + 1), ‖Function.update (w k) idx (v - v₀) r‖ :=
                D₀.le_opNorm _
            _ ≤ ‖D₀‖ * (‖u‖ * ‖v - v₀‖ * R ^ (j - 1)) := by
                gcongr
                rw [Fin.prod_univ_succ]
                simp only [Function.update_of_ne (Ne.symm hidx_ne), w, ↓reduceIte]
                rw [mul_assoc]
                gcongr
                let t : Fin j := ⟨k, hkj⟩
                have ht : t.succ = idx := rfl
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t), ht,
                  Function.update_self]
                gcongr
                have hcard : (Finset.univ.erase t).card = j - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ,
                    Fintype.card_fin]
                have hprod_le :
                    ∏ z ∈ Finset.univ.erase t, ‖Function.update (w k) idx (v - v₀) z.succ‖ ≤
                      ∏ _z ∈ Finset.univ.erase t, R := by
                  gcongr with z hz
                  have hne : z.succ ≠ idx := fun heq ↦
                    (Finset.mem_erase.mp hz).1 (Fin.succ_injective _ (heq.trans ht.symm))
                  rw [Function.update_of_ne hne]
                  simp only [w, Fin.succ_ne_zero, ↓reduceIte]
                  split_ifs <;> assumption
                exact hprod_le.trans_eq (by rw [Finset.prod_const, hcard])
      _ = (j : ℝ) * (‖D₀‖ * (‖u‖ * ‖v - v₀‖ * R ^ (j - 1))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (j : ℝ) * ‖D₀‖ * R ^ j * ‖v - v₀‖ * ‖u‖ := by
          cases j with
          | zero => simp
          | succ n =>
            have hR1 : (1 : ℝ) ≤ R := by dsimp [R]; linarith [norm_nonneg (y₀ - x₀)]
            have hpow : R ^ n ≤ R ^ (n + 1) := by
              rw [pow_succ]; nlinarith [pow_nonneg hR_pos.le n]
            have hmul : ‖D₀‖ * ‖u‖ * ‖v - v₀‖ * R ^ n ≤ ‖D₀‖ * ‖u‖ * ‖v - v₀‖ * R ^ (n + 1) := by
              gcongr
            have hcast : ((n + 1 : ℕ) : ℝ) * (‖D₀‖ * (‖u‖ * ‖v - v₀‖ * R ^ n)) ≤
                ((n + 1 : ℕ) : ℝ) * ‖D₀‖ * R ^ (n + 1) * ‖v - v₀‖ * ‖u‖ := by
              nlinarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
            simpa [Nat.add_sub_cancel] using hcast
  have hBC_lt : ‖B - C‖ < ε / 2 := by
    have h1 : (j : ℝ) * ‖D₀‖ * R ^ j ≤ L := by dsimp [L]; linarith
    have h2 : L * (2 * δ) ≤ ε / 2 := by
      have := (le_div_iff₀ hL_pos).mp (min_le_right (min δ₁ (1 / 2)) ((ε / 4) / L))
      linarith
    calc ‖B - C‖ ≤ (j : ℝ) * ‖D₀‖ * R ^ j * ‖v - v₀‖ := hBC
      _ ≤ L * ‖v - v₀‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ < L * (2 * δ) := mul_lt_mul_of_pos_left hv_sub hL_pos
      _ ≤ ε / 2 := h2
  calc ‖A - C‖ = ‖(A - B) + (B - C)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖A - B‖ + ‖B - C‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hAB.trans_lt (hD₁ x hdx1)) hBC_lt
    _ = ε := add_halves ε

/-- Joint continuity of `(y, x) ↦ ∇ (mtaConModel Fi q M_q · x) y` for `C^q` functions `Fi`
(`q ≥ 1`). -/
theorem continuous_gradient_mtaConModel [CompleteSpace E] {Fi : E → ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hFi : ContDiff ℝ q Fi) (M_q : ℝ) :
    Continuous (fun p : E × E ↦ ∇ (fun z ↦ mtaConModel Fi q M_q z p.2) p.1) := by
  have hgrad_eq : ∀ y x : E,
      ∇ (fun z ↦ mtaConModel Fi q M_q z x) y =
        (InnerProductSpace.toDual ℝ E).symm
          (∑ j ∈ Finset.range q, (1 / (j.factorial : ℝ)) •
            ((iteratedFDeriv ℝ (j + 1) Fi x).toContinuousLinearMap
              (fun _ : Fin (j + 1) ↦ y - x) 0)) +
          ((M_q / (q.factorial : ℝ)) * ‖y - x‖ ^ (q - 1)) • (y - x) := by
    intro y x
    rw [gradient_mtaConModel hq hFi.contDiffAt M_q y]
    congr 1
    rw [gradient, (Optimization.hasFDerivAt_highOrderTaylorPoly hFi.contDiffAt y).fderiv]
  simp_rw [hgrad_eq]
  refine Continuous.add ?_ (by fun_prop)
  refine (InnerProductSpace.toDual ℝ E).symm.continuous.comp ?_
  refine continuous_finsetSum _ fun j hj ↦ ?_
  have hjp : ((j + 1 : ℕ) : WithTop ℕ∞) ≤ q := by exact_mod_cast Finset.mem_range.mp hj
  exact (continuous_const (y := (1 / (j.factorial : ℝ)))).smul
    (continuous_iteratedFDeriv_toCLM (hFi.continuous_iteratedFDeriv hjp))

/-- Joint continuity of `(y, x) ↦ ∇ (mtaObjModel F₀ p q M_p M · x) y` for `C^p` functions `F₀`
(`p, q ≥ 1`). -/
theorem continuous_gradient_mtaObjModel [CompleteSpace E] {F₀ : E → ℝ} {p q : ℕ} (hp : 1 ≤ p)
    (hq : 1 ≤ q) (hF₀ : ContDiff ℝ p F₀) (M_p M : ℝ) :
    Continuous (fun z : E × E ↦ ∇ (fun w ↦ mtaObjModel F₀ p q M_p M w z.2) z.1) := by
  have heq : (fun z : E × E ↦ ∇ (fun w ↦ mtaObjModel F₀ p q M_p M w z.2) z.1) =
      fun z : E × E ↦ ∇ (fun w ↦ mtaConModel F₀ p M_p w z.2) z.1 +
        ((M / (q.factorial : ℝ)) * ‖z.1 - z.2‖ ^ (q - 1)) • (z.1 - z.2) := by
    ext ⟨y, x⟩
    rw [gradient_mtaObjModel hp hq hF₀.contDiffAt M_p M y,
      gradient_mtaConModel hp hF₀.contDiffAt M_p y]
  rw [heq]
  exact (continuous_gradient_mtaConModel hp hF₀ M_p).add (by fun_prop)

/-- Joint continuity of `(y, x) ↦ mtaConModel Fi q M_q y x` for `C^q` functions `Fi`. -/
theorem continuous_mtaConModel {Fi : E → ℝ} {q : ℕ} (hFi : ContDiff ℝ q Fi) (M_q : ℝ) :
    Continuous (fun z : E × E ↦ mtaConModel Fi q M_q z.1 z.2) := by
  have heq : (fun z : E × E ↦ mtaConModel Fi q M_q z.1 z.2) =
      fun z : E × E ↦ Fi z.2 + (∑ i ∈ Finset.Icc 1 q, (1 / (i.factorial : ℝ)) *
        iteratedFDeriv ℝ i Fi z.2 (fun _ : Fin i ↦ z.1 - z.2)) +
        (M_q / ((q + 1).factorial : ℝ)) * ‖z.1 - z.2‖ ^ (q + 1) := by
    ext ⟨y, x⟩
    simp [mtaConModel_def, Optimization.highOrderTaylorPoly_def,
      Optimization.iteratedDirectionalDeriv_def]
  rw [heq]
  refine ((hFi.continuous.comp continuous_snd).add (continuous_finsetSum _ fun i hi ↦ ?_)).add
    (by fun_prop)
  refine continuous_const.mul ?_
  have hiq : (i : WithTop ℕ∞) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hi).2
  have hcd : Continuous (iteratedFDeriv ℝ i Fi) := hFi.continuous_iteratedFDeriv hiq
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hi).1)
  have hclm := continuous_iteratedFDeriv_toCLM hcd
  have heval : (fun z : E × E ↦ iteratedFDeriv ℝ (r + 1) Fi z.2 (fun _ : Fin (r + 1) ↦ z.1 - z.2)) =
      fun z : E × E ↦ ((iteratedFDeriv ℝ (r + 1) Fi z.2).toContinuousLinearMap
        (fun _ : Fin (r + 1) ↦ z.1 - z.2) 0) (z.1 - z.2) := funext fun z ↦ by
    simp [ContinuousMultilinearMap.toContinuousLinearMap_apply]
  rw [heval]
  exact hclm.clm_apply (continuous_fst.sub continuous_snd)

end ModelDifferentiation

/-! ### 2. Slater Condition for the Moving Taylor Subproblem under MFCQ -/

section SlaterUnderMFCQ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If `x ∈ feasibleSet F`, every `F i` is `C^q` at `x` (`q ≥ 1`), and there exists a direction `d`
with `⟪∇ (F i) x, d⟫ < 0` on `activeSet F x`, then for any regularization parameters
`M_q : Fin m → ℝ` there exists a strict Slater point `ζ : E` satisfying
`mtaConModel (F i) q (M_q i) ζ x < 0` for all `i : Fin m`. -/
theorem exists_strict_mtaConModel_of_hasMFCQ {m : ℕ} {F : Fin m → E → ℝ} {q : ℕ} (hq : 1 ≤ q)
    {x : E} (hF : ∀ i, ContDiffAt ℝ q (F i) x) (hx : x ∈ feasibleSet F)
    (hmfcq : ∃ d : E, ∀ i ∈ activeSet F x, ⟪∇ (F i) x, d⟫ < 0) (M_q : Fin m → ℝ) :
    ∃ ζ : E, ∀ i : Fin m, mtaConModel (F i) q (M_q i) ζ x < 0 := by
  obtain ⟨d, hd⟩ := hmfcq
  have hev : ∀ i : Fin m, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      mtaConModel (F i) q (M_q i) (x + t • d) x < 0 := by
    intro i
    have hval : ∀ t : ℝ, 0 ≤ t →
        mtaConModel (F i) q (M_q i) (x + t • d) x =
          F i x + t * ⟪∇ (F i) x, d⟫ +
            ∑ j ∈ Finset.Icc 2 q,
              (1 / (j.factorial : ℝ)) * t ^ j *
                Optimization.iteratedDirectionalDeriv (F i) j x d +
            (M_q i / ((q + 1).factorial : ℝ)) * (t * ‖d‖) ^ (q + 1) := by
      intro t ht
      rw [mtaConModel_def, Optimization.highOrderTaylorPoly_def, add_sub_cancel_left]
      have hIcc : Finset.Icc 1 q = insert 1 (Finset.Icc 2 q) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have h1 : (1 / ((1 : ℕ).factorial : ℝ)) *
          Optimization.iteratedDirectionalDeriv (F i) 1 x (t • d) =
          t * ⟪∇ (F i) x, d⟫ := by
        have hq0 : (q : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        rw [Nat.factorial_one, Nat.cast_one, div_one, one_mul,
          Optimization.iteratedDirectionalDeriv_one,
          ((hF i).differentiableAt hq0).hasGradientAt.hasFDerivAt.fderiv,
          InnerProductSpace.toDual_apply_apply, real_inner_smul_right]
      have hsum : ∑ j ∈ Finset.Icc 2 q,
            (1 / (j.factorial : ℝ)) * Optimization.iteratedDirectionalDeriv (F i) j x (t • d) =
          ∑ j ∈ Finset.Icc 2 q,
            (1 / (j.factorial : ℝ)) * t ^ j *
              Optimization.iteratedDirectionalDeriv (F i) j x d := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Optimization.iteratedDirectionalDeriv_smul]; ring
      rw [h1, hsum, norm_smul, Real.norm_of_nonneg ht]
      ring
    by_cases hact : i ∈ activeSet F x
    · have hFi0 : F i x = 0 := mem_activeSet_iff.mp hact
      have hneg : ⟪∇ (F i) x, d⟫ < 0 := hd i hact
      let r : ℝ → ℝ := fun t ↦ ⟪∇ (F i) x, d⟫ +
        ∑ j ∈ Finset.Icc 2 q,
          (1 / (j.factorial : ℝ)) * t ^ (j - 1) *
            Optimization.iteratedDirectionalDeriv (F i) j x d +
        (M_q i / ((q + 1).factorial : ℝ)) * t ^ q * ‖d‖ ^ (q + 1)
      have hr0 : r 0 = ⟪∇ (F i) x, d⟫ := by
        simp only [r]
        have hsum0 : ∑ j ∈ Finset.Icc 2 q,
            (1 / (j.factorial : ℝ)) * (0 : ℝ) ^ (j - 1) *
              Optimization.iteratedDirectionalDeriv (F i) j x d = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
            rw [zero_pow (by omega : j - 1 ≠ 0), mul_zero, zero_mul]
        rw [hsum0, zero_pow (by omega : q ≠ 0), mul_zero, zero_mul, add_zero, add_zero]
      have hr_cont : Continuous r := by
        dsimp only [r]
        refine Continuous.add (Continuous.add continuous_const ?_) (by fun_prop)
        exact continuous_finsetSum _ fun j _ ↦ by fun_prop
      have hr_neg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), r t < 0 :=
        ((hr_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (Iio_mem_nhds (hr0.symm ▸ hneg)))
      filter_upwards [self_mem_nhdsWithin, hr_neg] with t (ht : 0 < t) hrt
      rw [hval t ht.le, hFi0, zero_add]
      have hfactor : t * ⟪∇ (F i) x, d⟫ +
          ∑ j ∈ Finset.Icc 2 q,
            (1 / (j.factorial : ℝ)) * t ^ j *
              Optimization.iteratedDirectionalDeriv (F i) j x d +
          (M_q i / ((q + 1).factorial : ℝ)) * (t * ‖d‖) ^ (q + 1) = t * r t := by
        dsimp only [r]
        rw [mul_add, mul_add, Finset.mul_sum]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
          have hpow : t * t ^ (j - 1) = t ^ j := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          calc (1 / (j.factorial : ℝ)) * t ^ j * Optimization.iteratedDirectionalDeriv (F i) j x d
              = (1 / (j.factorial : ℝ)) * (t * t ^ (j - 1)) *
                  Optimization.iteratedDirectionalDeriv (F i) j x d := by rw [hpow]
            _ = t * ((1 / (j.factorial : ℝ)) * t ^ (j - 1) *
                  Optimization.iteratedDirectionalDeriv (F i) j x d) := by ring
        · rw [mul_pow, pow_succ']; ring
      rw [hfactor]
      exact mul_neg_of_pos_of_neg ht hrt
    · have hFi_neg : F i x < 0 :=
        lt_of_le_of_ne (mem_feasibleSet_iff.mp hx i) (mt mem_activeSet_iff.mpr hact)
      have hcont_t : Continuous (fun t : ℝ ↦ mtaConModel (F i) q (M_q i) (x + t • d) x) := by
        have hpoly : Continuous
            (fun t : ℝ ↦ Optimization.highOrderTaylorPoly (F i) q x (x + t • d)) := by
          have : (fun t : ℝ ↦ Optimization.highOrderTaylorPoly (F i) q x (x + t • d)) =
              fun t : ℝ ↦ F i x + ∑ j ∈ Finset.Icc 1 q,
                (1 / (j.factorial : ℝ)) *
                  (t ^ j * Optimization.iteratedDirectionalDeriv (F i) j x d) := by
            ext t
            simp [Optimization.highOrderTaylorPoly_def, Optimization.iteratedDirectionalDeriv_smul]
          rw [this]
          exact continuous_const.add (continuous_finsetSum _ fun j _ ↦ by fun_prop)
        simp only [mtaConModel_def]
        exact hpoly.add (by fun_prop)
      have h0 : mtaConModel (F i) q (M_q i) (x + (0 : ℝ) • d) x = F i x := by simp
      exact (hcont_t.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (h0.symm ▸ hFi_neg))
  have hall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ∀ i : Fin m, mtaConModel (F i) q (M_q i) (x + t • d) x < 0 :=
    Filter.eventually_all.mpr hev
  obtain ⟨t, ht⟩ := hall.exists
  exact ⟨x + t • d, ht⟩

end SlaterUnderMFCQ

end Papers.arxiv_2402_15022
