module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinzi Zhang, Ashok Cutkosky, "Random
   Scaling and Momentum for Non-smooth Non-convex Optimization", arXiv:2405.09742 (v1),
   https://arxiv.org/abs/2405.09742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Group.SpecialOrthogonal
public import Papers.arxiv_2405_09742.LowerBoundHermite

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth Lipschitz Zero-Chain Hard Instance (`LowerBoundSpline`)

Establishes gradient and Hessian bounds for `zeroChainBase`, constructs the radially truncated
objective `zeroChainTruncated`, and derives the rescaled and $SO(d)$-rotated hard objectives
`hardObjective` and `untruncatedHardObjective` on `EuclideanSpace ℝ (Fin d)` used in
`Section \ref{sec:lower}` (`Corollary \ref{cor:lower-bound}`).

## Main declarations

- `norm_gradient_zeroChainBase_le`, `inner_gradient_zeroChainBase_single_eq_zero`,
  `norm_gradient_zeroChainBase_ge`, `norm_fderiv_gradient_zeroChainBase_le`: dimension-free
  gradient and Hessian bounds and zero-chain support propagation for `zeroChainBase`.
- `zeroChainTruncated`: radially truncated zero-chain objective (`stepQuintic (9 - ‖x‖ ^ 2 / T)`)
  with $O(T)$ suboptimality gap, $O(\sqrt{T})$ gradient norm, and $O(1)$-Lipschitz gradient.
- `hardObjective`, `untruncatedHardObjective`: rescaled and $SO(d)$-rotated hard objectives
  satisfying `TauCeti.HasLipschitzGrad`, `IsLipschitzObjective`, `HasBoundedSuboptimality`,
  zero-chain support propagation, and the stationary-point gradient lower bound.

## Source correspondence

- `lower.tex`: `Corollary \ref{cor:lower-bound}` (Arjevani–Carmon–Duchi–Foster–Srebro 2019 and
  Cutkosky–Mehta–Orabona 2023 construction).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2405_09742

/-! ### 1. Gradient and Hessian Bounds for `zeroChainBase` -/

section ZeroChainBaseBounds

private lemma abs_signed_pair_le {a₁ a₂ b₁ b₂ A B : ℝ}
    (ha₁ : |a₁| ≤ A) (ha₂ : |a₂| ≤ A) (hb₁ : |b₁| ≤ B) (hb₂ : |b₂| ≤ B) (hA : 0 ≤ A) :
    |a₁ * b₁ + a₂ * b₂| ≤ 2 * (A * B) := by
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
  have h1 := mul_le_mul ha₁ hb₁ (abs_nonneg _) hA
  have h2 := mul_le_mul ha₂ hb₂ (abs_nonneg _) hA
  linarith

private lemma psiChain_neg_or_self_eq_zero (u : ℝ) : psiChain (-u) = 0 ∨ psiChain u = 0 := by
  by_cases hu : u ≤ 2⁻¹
  · exact Or.inr (psiChain_of_le_half hu)
  · exact Or.inl (psiChain_of_le_half (by linarith))

private lemma deriv_psiChain_neg_or_self_eq_zero (u : ℝ) :
    deriv psiChain (-u) = 0 ∨ deriv psiChain u = 0 := by
  by_cases hu : u ≤ 2⁻¹
  · exact Or.inr (deriv_psiChain_of_le_half hu)
  · exact Or.inl (deriv_psiChain_of_le_half (by linarith))

private lemma abs_disjoint_pair_le {a₁ a₂ b₁ b₂ A B : ℝ}
    (hdisj : a₁ = 0 ∨ a₂ = 0)
    (ha₁ : |a₁| ≤ A) (ha₂ : |a₂| ≤ A) (hb₁ : |b₁| ≤ B) (hb₂ : |b₂| ≤ B) (hA : 0 ≤ A) :
    |a₁ * b₁ + a₂ * b₂| ≤ A * B := by
  rcases hdisj with rfl | rfl
  · simp only [zero_mul, zero_add, abs_mul]; exact mul_le_mul ha₂ hb₂ (abs_nonneg _) hA
  · simp only [zero_mul, add_zero, abs_mul]; exact mul_le_mul ha₁ hb₁ (abs_nonneg _) hA

private lemma zeroChainBaseGradCoord_nonpos {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin d) : zeroChainBaseGradCoord T x k ≤ 0 := by
  rw [zeroChainBaseGradCoord_def]
  by_cases h : 0 < T ∧ T ≤ d
  · simp only [h, true_and, ↓reduceDIte, neg_nonpos]
    have ha : 0 ≤ if k.val = 0 then
        deriv phiChain (x.ofLp ⟨0, Nat.lt_of_lt_of_le h.1 h.2⟩) else 0 := by
      split_ifs
      · exact deriv_phiChain_nonneg _
      · exact le_rfl
    have hb : 0 ≤ if h1 : 1 ≤ k.val ∧ k.val < T then
        psiChain (-x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (-x.ofLp k) +
          psiChain (x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (x.ofLp k) else 0 := by
      split_ifs
      · exact add_nonneg (mul_nonneg (psiChain_nonneg _) (deriv_phiChain_nonneg _))
          (mul_nonneg (psiChain_nonneg _) (deriv_phiChain_nonneg _))
      · exact le_rfl
    have hc : 0 ≤ if h2 : k.val < T - 1 then
        deriv psiChain (-x.ofLp k) * phiChain (-x.ofLp ⟨k.val + 1, by omega⟩) +
          deriv psiChain (x.ofLp k) * phiChain (x.ofLp ⟨k.val + 1, by omega⟩) else 0 := by
      split_ifs
      · exact add_nonneg (mul_nonneg (deriv_psiChain_nonneg _) (phiChain_nonneg _))
          (mul_nonneg (deriv_psiChain_nonneg _) (phiChain_nonneg _))
      · exact le_rfl
    linarith
  · simp only [h, ↓reduceDIte, le_rfl]

private lemma abs_deriv_psiChain_le (u : ℝ) : |deriv psiChain u| ≤ 4 := by
  rw [abs_of_nonneg (deriv_psiChain_nonneg u)]; exact (deriv_psiChain_le u).trans (by norm_num)

private lemma abs_deriv_phiChain_le (u : ℝ) : |deriv phiChain u| ≤ 1 := by
  rw [abs_of_nonneg (deriv_phiChain_nonneg u)]; exact (deriv_phiChain_le u).trans (by norm_num)

private lemma abs_psiChain_le_one (u : ℝ) : |psiChain u| ≤ 1 := by
  rw [abs_of_nonneg (psiChain_nonneg u)]; exact psiChain_le_one u

private lemma abs_phiChain_le_one (u : ℝ) : |phiChain u| ≤ 1 := by
  rw [abs_of_nonneg (phiChain_nonneg u)]; exact phiChain_le_one u

private lemma abs_zeroChainBaseGradCoord_le_five {d : ℕ} (T : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    |zeroChainBaseGradCoord T x k| ≤ 5 := by
  rw [abs_of_nonpos (zeroChainBaseGradCoord_nonpos T x k), zeroChainBaseGradCoord_def]
  by_cases h : 0 < T ∧ T ≤ d
  · simp only [h, true_and, ↓reduceDIte, neg_neg]
    have hc : (if h2 : k.val < T - 1 then
        deriv psiChain (-x.ofLp k) * phiChain (-x.ofLp ⟨k.val + 1, by omega⟩) +
          deriv psiChain (x.ofLp k) * phiChain (x.ofLp ⟨k.val + 1, by omega⟩) else 0) ≤ 4 := by
      split_ifs
      · have hpair := abs_disjoint_pair_le (deriv_psiChain_neg_or_self_eq_zero (x.ofLp k))
          (abs_deriv_psiChain_le (-x.ofLp k)) (abs_deriv_psiChain_le (x.ofLp k))
          (abs_phiChain_le_one (-x.ofLp ⟨k.val + 1, by omega⟩))
          (abs_phiChain_le_one (x.ofLp ⟨k.val + 1, by omega⟩)) (by norm_num)
        linarith [(abs_le.mp hpair).2]
      · norm_num
    by_cases hk0 : k.val = 0
    · have hnot1 : ¬(1 ≤ k.val ∧ k.val < T) := by omega
      rw [ite_eq_left hk0, dite_eq_right hnot1]
      linarith [deriv_phiChain_le (x.ofLp ⟨0, Nat.lt_of_lt_of_le h.1 h.2⟩)]
    · rw [ite_eq_right hk0, zero_add]
      have hb : (if h1 : 1 ≤ k.val ∧ k.val < T then
          psiChain (-x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (-x.ofLp k) +
            psiChain (x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (x.ofLp k) else 0) ≤ 1 := by
        split_ifs
        · have hpair := abs_disjoint_pair_le
            (psiChain_neg_or_self_eq_zero (x.ofLp ⟨k.val - 1, by omega⟩))
            (abs_psiChain_le_one (-x.ofLp ⟨k.val - 1, by omega⟩))
            (abs_psiChain_le_one (x.ofLp ⟨k.val - 1, by omega⟩))
            (abs_deriv_phiChain_le (-x.ofLp k)) (abs_deriv_phiChain_le (x.ofLp k)) zero_le_one
          linarith [(abs_le.mp hpair).2]
        · norm_num
      linarith
  · simp only [h, ↓reduceDIte]; norm_num

private lemma abs_zeroChainBaseGradCoord_le {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin d) : |zeroChainBaseGradCoord T x k| ≤ 10 :=
  (abs_zeroChainBaseGradCoord_le_five T x k).trans (by norm_num)

private lemma zeroChainBaseGradCoord_eq_zero_of_ge {d : ℕ} (T : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) {k : Fin d} (hk : T ≤ k.val) :
    zeroChainBaseGradCoord T x k = 0 := by
  rw [zeroChainBaseGradCoord_def]
  by_cases h : 0 < T ∧ T ≤ d
  · have h0 : k.val ≠ 0 := by omega
    have h1 : ¬ (1 ≤ k.val ∧ k.val < T) := by omega
    have h2 : ¬ (k.val < T - 1) := by omega
    simp only [h, true_and, ↓reduceDIte, h0, ↓reduceIte, h1, h2, add_zero, neg_zero]
  · simp only [h, ↓reduceDIte]

private lemma norm_gradient_zeroChainBase_le_five {d : ℕ} (T : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (zeroChainBase T) x‖ ≤ 5 * Real.sqrt T := by
  rw [gradient_zeroChainBase_eq]
  have hsq : ‖zeroChainBaseGrad T x‖ ^ 2 ≤ (5 * Real.sqrt T) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ k : Fin d, ‖(zeroChainBaseGrad T x).ofLp k‖ ^ 2
        ≤ ∑ k : Fin d, if k.val < T then (5 : ℝ) ^ 2 else 0 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs, zeroChainBaseGrad_apply]
          split_ifs with hk
          · exact sq_le_sq.mpr (by
              rw [abs_of_pos (by norm_num : (0 : ℝ) < 5)]
              exact abs_zeroChainBaseGradCoord_le_five T x k)
          · push Not at hk; simp [zeroChainBaseGradCoord_eq_zero_of_ge T x hk]
      _ = ((Finset.univ.filter fun k : Fin d ↦ k.val < T).card : ℝ) * 5 ^ 2 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (T : ℝ) * 5 ^ 2 := by
          gcongr
          have hcard : (Finset.univ.filter fun k : Fin d ↦ k.val < T).card ≤ T := by
            calc (Finset.univ.filter fun k : Fin d ↦ k.val < T).card
                ≤ (Finset.range T).card :=
                  Finset.card_le_card_of_injOn (fun k : Fin d ↦ k.val)
                    (fun k hk ↦ by
                      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
                        true_and] at hk
                      exact Finset.mem_coe.mpr (Finset.mem_range.mpr hk))
                    (fun _ _ _ _ heq ↦ Fin.ext heq)
              _ = T := Finset.card_range T
          exact_mod_cast hcard
      _ = (5 * Real.sqrt T) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]; ring
  nlinarith [norm_nonneg (zeroChainBaseGrad T x), Real.sqrt_nonneg T]

theorem norm_gradient_zeroChainBase_le {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (zeroChainBase T) x‖ ≤ 10 * Real.sqrt T :=
  (norm_gradient_zeroChainBase_le_five T x).trans (by nlinarith [Real.sqrt_nonneg T])

/-- Zero-chain support propagation: if `x k = 0` for all `k ≥ m` (`m < T`), then
`⟪gradient (zeroChainBase T) x, EuclideanSpace.single j 1⟫_ℝ = 0` for all `j > m`. -/
theorem inner_gradient_zeroChainBase_single_eq_zero {d : ℕ} {T m : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hm : m < T)
    (hx : ∀ k : Fin d, m ≤ k.val → x.ofLp k = 0)
    (j : Fin d) (hj : m < j.val) :
    ⟪gradient (zeroChainBase T) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 0 := by
  simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul, gradient_zeroChainBase_eq,
    zeroChainBaseGrad_apply, zeroChainBaseGradCoord_def]
  have hT : 0 < T := Nat.lt_of_le_of_lt (Nat.zero_le m) hm
  by_cases hTd : T ≤ d
  · have h : 0 < T ∧ T ≤ d := ⟨hT, hTd⟩
    have hj0 : j.val ≠ 0 := by omega
    simp only [h, true_and, ↓reduceDIte, hj0, ↓reduceIte, zero_add]
    have h1 : (if h1 : 1 ≤ j.val ∧ j.val < T then
        psiChain (-x.ofLp ⟨j.val - 1, by omega⟩) * deriv phiChain (-x.ofLp j) +
          psiChain (x.ofLp ⟨j.val - 1, by omega⟩) * deriv phiChain (x.ofLp j) else 0) = 0 := by
      split_ifs with h1'
      · have hmle : m ≤ (⟨j.val - 1, by omega⟩ : Fin d).val := by simp; omega
        have hprev0 := hx ⟨j.val - 1, by omega⟩ hmle
        simp [hprev0]
      · rfl
    have h2 : (if h2 : j.val < T - 1 then
        deriv psiChain (-x.ofLp j) * phiChain (-x.ofLp ⟨j.val + 1, by omega⟩) +
          deriv psiChain (x.ofLp j) * phiChain (x.ofLp ⟨j.val + 1, by omega⟩) else 0) = 0 := by
      split_ifs with h2'
      · have hj0' := hx j (by omega)
        simp [hj0', deriv_psiChain_of_le_half (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
      · rfl
    rw [h1, h2]; ring
  · have h : ¬(0 < T ∧ T ≤ d) := fun h' ↦ hTd h'.2
    simp only [h, ↓reduceDIte]

/-- Stationary-point gradient lower bound for `zeroChainBase`: if `T ≤ d` and some coordinate
`i < T` has `|x i| ≤ 1 / 2`, then `‖gradient (zeroChainBase T) x‖ ≥ 1 / 24`. -/
theorem norm_gradient_zeroChainBase_ge {d : ℕ} {T : ℕ} (hTd : T ≤ d)
    {x : EuclideanSpace ℝ (Fin d)}
    (hex : ∃ i : ℕ, ∃ hi : i < T, |x.ofLp ⟨i, Nat.lt_of_lt_of_le hi hTd⟩| ≤ 1 / 2) :
    (1 : ℝ) / 24 ≤ ‖gradient (zeroChainBase T) x‖ := by
  classical
  have hex34 : ∃ i : ℕ, ∃ hi : i < T, |x.ofLp ⟨i, Nat.lt_of_lt_of_le hi hTd⟩| ≤ 3 / 4 := by
    rcases hex with ⟨i, hi, hle⟩; exact ⟨i, hi, by linarith⟩
  let j₁ : ℕ := Nat.find hex34
  rcases Nat.find_spec hex34 with ⟨hj₁T, hj₁_le⟩
  have hTpos : 0 < T := lt_of_le_of_lt (Nat.zero_le _) hj₁T
  let k₁ : Fin d := ⟨j₁, Nat.lt_of_lt_of_le hj₁T hTd⟩
  have hcoord : (1 : ℝ) / 24 ≤ |zeroChainBaseGradCoord T x k₁| := by
    rw [abs_of_nonpos (zeroChainBaseGradCoord_nonpos T x k₁), zeroChainBaseGradCoord_def]
    simp only [hTpos, hTd, and_self, ↓reduceDIte, neg_neg]
    have ha_nn : 0 ≤ if k₁.val = 0 then
        deriv phiChain (x.ofLp ⟨0, Nat.lt_of_lt_of_le hTpos hTd⟩) else 0 := by
      split_ifs
      · exact deriv_phiChain_nonneg _
      · exact le_rfl
    have hb_nn : 0 ≤ if h1 : 1 ≤ k₁.val ∧ k₁.val < T then
        psiChain (-x.ofLp ⟨k₁.val - 1, by omega⟩) * deriv phiChain (-x.ofLp k₁) +
          psiChain (x.ofLp ⟨k₁.val - 1, by omega⟩) * deriv phiChain (x.ofLp k₁) else 0 := by
      split_ifs
      · exact add_nonneg (mul_nonneg (psiChain_nonneg _) (deriv_phiChain_nonneg _))
          (mul_nonneg (psiChain_nonneg _) (deriv_phiChain_nonneg _))
      · exact le_rfl
    have hc_nn : 0 ≤ if h2 : k₁.val < T - 1 then
        deriv psiChain (-x.ofLp k₁) * phiChain (-x.ofLp ⟨k₁.val + 1, by omega⟩) +
          deriv psiChain (x.ofLp k₁) * phiChain (x.ofLp ⟨k₁.val + 1, by omega⟩) else 0 := by
      split_ifs
      · exact add_nonneg (mul_nonneg (deriv_psiChain_nonneg _) (phiChain_nonneg _))
          (mul_nonneg (deriv_psiChain_nonneg _) (phiChain_nonneg _))
      · exact le_rfl
    by_cases hj₁0 : j₁ = 0
    · have hk0 : k₁.val = 0 := hj₁0
      have ha_ge : (1 : ℝ) / 12 ≤ if k₁.val = 0 then
          deriv phiChain (x.ofLp ⟨0, Nat.lt_of_lt_of_le hTpos hTd⟩) else 0 := by
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hk0 h]
        have h0eq : (⟨0, Nat.lt_of_lt_of_le hTpos hTd⟩ : Fin d) = k₁ := Fin.ext hk0.symm
        rw [h0eq]; exact deriv_phiChain_ge_twelfth_of_abs_le_three_quarters hj₁_le
      linarith
    · have h1k : 1 ≤ k₁.val ∧ k₁.val < T := ⟨by dsimp [k₁]; omega, hj₁T⟩
      have hprev_gt : 3 / 4 < |x.ofLp ⟨j₁ - 1, by omega⟩| := by
        by_contra hle_prev; push Not at hle_prev
        exact Nat.find_min hex34 (by omega : j₁ - 1 < j₁) ⟨by omega, hle_prev⟩
      have hphi_neg : 1 / 12 ≤ deriv phiChain (-x.ofLp k₁) :=
        deriv_phiChain_ge_twelfth_of_abs_le_three_quarters (by rw [abs_neg]; exact hj₁_le)
      have hphi_pos : 1 / 12 ≤ deriv phiChain (x.ofLp k₁) :=
        deriv_phiChain_ge_twelfth_of_abs_le_three_quarters hj₁_le
      have hb_ge : (1 : ℝ) / 24 ≤ if h1 : 1 ≤ k₁.val ∧ k₁.val < T then
          psiChain (-x.ofLp ⟨k₁.val - 1, by omega⟩) * deriv phiChain (-x.ofLp k₁) +
            psiChain (x.ofLp ⟨k₁.val - 1, by omega⟩) * deriv phiChain (x.ofLp k₁) else 0 := by
        rw [dite_eq_left h1k]
        have hkeq : (⟨k₁.val - 1, by omega⟩ : Fin d) = ⟨j₁ - 1, by omega⟩ := rfl
        rw [hkeq]
        rcases lt_or_ge (x.ofLp ⟨j₁ - 1, by omega⟩) 0 with hneg | hpos
        · have hgt : 3 / 4 ≤ -x.ofLp ⟨j₁ - 1, by omega⟩ := by
            rw [abs_of_neg hneg] at hprev_gt; linarith
          have hpsi : 1 / 2 ≤ psiChain (-x.ofLp ⟨j₁ - 1, by omega⟩) :=
            psiChain_ge_half_of_three_quarters_le hgt
          nlinarith [hpsi, hphi_neg, psiChain_nonneg (x.ofLp ⟨j₁ - 1, by omega⟩),
            deriv_phiChain_nonneg (x.ofLp k₁)]
        · have hgt : 3 / 4 ≤ x.ofLp ⟨j₁ - 1, by omega⟩ := by
            rw [abs_of_nonneg hpos] at hprev_gt; linarith
          have hpsi : 1 / 2 ≤ psiChain (x.ofLp ⟨j₁ - 1, by omega⟩) :=
            psiChain_ge_half_of_three_quarters_le hgt
          nlinarith [hpsi, hphi_pos, psiChain_nonneg (-x.ofLp ⟨j₁ - 1, by omega⟩),
            deriv_phiChain_nonneg (-x.ofLp k₁)]
      linarith
  rw [gradient_zeroChainBase_eq]
  calc (1 : ℝ) / 24
      ≤ |zeroChainBaseGradCoord T x k₁| := hcoord
    _ = ‖(zeroChainBaseGrad T x).ofLp k₁‖ := by simp [zeroChainBaseGrad_apply, Real.norm_eq_abs]
    _ ≤ ‖zeroChainBaseGrad T x‖ := PiLp.norm_apply_le _ k₁

private def zeroChainBaseHessDiag {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin d) : ℝ :=
  if h : 0 < T ∧ T ≤ d then
    -((if k.val = 0 then deriv (deriv phiChain) (x.ofLp ⟨0, Nat.lt_of_lt_of_le h.1 h.2⟩) else 0) +
      (if h1 : 1 ≤ k.val ∧ k.val < T then
        -(psiChain (-x.ofLp ⟨k.val - 1, by omega⟩) * deriv (deriv phiChain) (-x.ofLp k)) +
          psiChain (x.ofLp ⟨k.val - 1, by omega⟩) * deriv (deriv phiChain) (x.ofLp k)
      else 0) +
      (if h2 : k.val < T - 1 then
        -(deriv (deriv psiChain) (-x.ofLp k) * phiChain (-x.ofLp ⟨k.val + 1, by omega⟩)) +
          deriv (deriv psiChain) (x.ofLp k) * phiChain (x.ofLp ⟨k.val + 1, by omega⟩)
      else 0))
  else 0

private def zeroChainBaseHessPrev {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin d) : ℝ :=
  if h : 0 < T ∧ T ≤ d ∧ 1 ≤ k.val ∧ k.val < T then
    -(-deriv psiChain (-x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (-x.ofLp k) +
      deriv psiChain (x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (x.ofLp k))
  else 0

private def zeroChainBaseHessNext {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin d) : ℝ :=
  if h : 0 < T ∧ T ≤ d ∧ k.val < T - 1 then
    -(deriv psiChain (-x.ofLp k) * (-deriv phiChain (-x.ofLp ⟨k.val + 1, by omega⟩)) +
      deriv psiChain (x.ofLp k) * deriv phiChain (x.ofLp ⟨k.val + 1, by omega⟩))
  else 0

private def zeroChainBaseHessianLin {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun v := WithLp.toLp 2 fun k : Fin d ↦
    zeroChainBaseHessDiag T x k * v.ofLp k +
      (if hk1 : 1 ≤ k.val then zeroChainBaseHessPrev T x k * v.ofLp ⟨k.val - 1, by omega⟩ else 0) +
      (if hk2 : k.val + 1 < d then zeroChainBaseHessNext T x k * v.ofLp ⟨k.val + 1, hk2⟩ else 0)
  map_add' u v := by
    ext k; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> ring
  map_smul' c v := by
    ext k; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private def zeroChainBaseHessian {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (zeroChainBaseHessianLin T x).toContinuousLinearMap

private lemma abs_zeroChainBaseHessDiag_le {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin d) : |zeroChainBaseHessDiag T x k| ≤ 53 := by
  unfold zeroChainBaseHessDiag
  by_cases h : 0 < T ∧ T ≤ d
  · simp only [h, true_and, ↓reduceDIte, abs_neg]
    have ha : |if k.val = 0 then
        deriv (deriv phiChain) (x.ofLp ⟨0, Nat.lt_of_lt_of_le h.1 h.2⟩) else 0| ≤ 2 := by
      split_ifs
      · linarith [abs_deriv_deriv_phiChain_le (x.ofLp ⟨0, Nat.lt_of_lt_of_le h.1 h.2⟩)]
      · norm_num
    have hb : |if h1 : 1 ≤ k.val ∧ k.val < T then
        -(psiChain (-x.ofLp ⟨k.val - 1, by omega⟩) * deriv (deriv phiChain) (-x.ofLp k)) +
          psiChain (x.ofLp ⟨k.val - 1, by omega⟩) * deriv (deriv phiChain) (x.ofLp k)
        else 0| ≤ 3 := by
      split_ifs
      · have hpair := abs_signed_pair_le
          (by
            rw [abs_neg, abs_of_nonneg (psiChain_nonneg (-x.ofLp ⟨k.val - 1, by omega⟩))]
            exact psiChain_le_one (-x.ofLp ⟨k.val - 1, by omega⟩))
          (abs_of_nonneg (psiChain_nonneg (x.ofLp ⟨k.val - 1, by omega⟩)) ▸
            psiChain_le_one (x.ofLp ⟨k.val - 1, by omega⟩))
          (abs_deriv_deriv_phiChain_le (-x.ofLp k))
          (abs_deriv_deriv_phiChain_le (x.ofLp k)) zero_le_one
        rw [← neg_mul]; linarith
      · norm_num
    have hc : |if h2 : k.val < T - 1 then
        -(deriv (deriv psiChain) (-x.ofLp k) * phiChain (-x.ofLp ⟨k.val + 1, by omega⟩)) +
          deriv (deriv psiChain) (x.ofLp k) * phiChain (x.ofLp ⟨k.val + 1, by omega⟩)
        else 0| ≤ 48 := by
      split_ifs
      · have hpair := abs_signed_pair_le
          (by rw [abs_neg]; exact abs_deriv_deriv_psiChain_le (-x.ofLp k))
          (abs_deriv_deriv_psiChain_le (x.ofLp k))
          (abs_of_nonneg (phiChain_nonneg (-x.ofLp ⟨k.val + 1, by omega⟩)) ▸
            phiChain_le_one (-x.ofLp ⟨k.val + 1, by omega⟩))
          (abs_of_nonneg (phiChain_nonneg (x.ofLp ⟨k.val + 1, by omega⟩)) ▸
            phiChain_le_one (x.ofLp ⟨k.val + 1, by omega⟩))
          (by norm_num)
        rw [← neg_mul]; linarith
      · norm_num
    exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))
  · simp [h]

private lemma abs_zeroChainBaseHessPrev_le {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin d) : |zeroChainBaseHessPrev T x k| ≤ 8 := by
  unfold zeroChainBaseHessPrev
  split_ifs with h
  · rw [abs_neg]
    have hpair := abs_signed_pair_le
      (by
        rw [abs_neg, abs_of_nonneg (deriv_psiChain_nonneg (-x.ofLp ⟨k.val - 1, by omega⟩))]
        exact deriv_psiChain_le (-x.ofLp ⟨k.val - 1, by omega⟩))
      (abs_of_nonneg (deriv_psiChain_nonneg (x.ofLp ⟨k.val - 1, by omega⟩)) ▸
        deriv_psiChain_le (x.ofLp ⟨k.val - 1, by omega⟩))
      (abs_of_nonneg (deriv_phiChain_nonneg (-x.ofLp k)) ▸ deriv_phiChain_le (-x.ofLp k))
      (abs_of_nonneg (deriv_phiChain_nonneg (x.ofLp k)) ▸ deriv_phiChain_le (x.ofLp k))
      (by norm_num)
    linarith
  · norm_num

private lemma abs_zeroChainBaseHessNext_le {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin d) : |zeroChainBaseHessNext T x k| ≤ 8 := by
  unfold zeroChainBaseHessNext
  split_ifs with h
  · rw [abs_neg]
    have hpair := abs_signed_pair_le
      (abs_of_nonneg (deriv_psiChain_nonneg (-x.ofLp k)) ▸ deriv_psiChain_le (-x.ofLp k))
      (abs_of_nonneg (deriv_psiChain_nonneg (x.ofLp k)) ▸ deriv_psiChain_le (x.ofLp k))
      (by
        rw [abs_neg, abs_of_nonneg (deriv_phiChain_nonneg (-x.ofLp ⟨k.val + 1, by omega⟩))]
        exact deriv_phiChain_le (-x.ofLp ⟨k.val + 1, by omega⟩))
      (abs_of_nonneg (deriv_phiChain_nonneg (x.ofLp ⟨k.val + 1, by omega⟩)) ▸
        deriv_phiChain_le (x.ofLp ⟨k.val + 1, by omega⟩))
      (by norm_num)
    linarith
  · norm_num

private lemma norm_zeroChainBaseHessian_le {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖zeroChainBaseHessian T x‖ ≤ 95 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  have hsq : ‖zeroChainBaseHessian T x v‖ ^ 2 ≤ (95 * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    have hrow : ∀ k : Fin d,
        ‖(zeroChainBaseHessian T x v).ofLp k‖ ^ 2 ≤
          3 * (53 ^ 2 * (v.ofLp k) ^ 2 +
            (if hk1 : 1 ≤ k.val then 8 ^ 2 * (v.ofLp ⟨k.val - 1, by omega⟩) ^ 2 else 0) +
            (if hk2 : k.val + 1 < d then 8 ^ 2 * (v.ofLp ⟨k.val + 1, hk2⟩) ^ 2 else 0)) := by
      intro k
      simp only [zeroChainBaseHessian, LinearMap.coe_toContinuousLinearMap',
        zeroChainBaseHessianLin, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
        Real.norm_eq_abs, sq_abs]
      set a := zeroChainBaseHessDiag T x k * v.ofLp k
      set b :=
        if hk1 : 1 ≤ k.val then zeroChainBaseHessPrev T x k * v.ofLp ⟨k.val - 1, by omega⟩ else 0
      set c :=
        if hk2 : k.val + 1 < d then zeroChainBaseHessNext T x k * v.ofLp ⟨k.val + 1, hk2⟩ else 0
      have h3 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
        nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
      have ha : a ^ 2 ≤ 53 ^ 2 * (v.ofLp k) ^ 2 := by
        dsimp [a]; rw [mul_pow]
        have hd : zeroChainBaseHessDiag T x k ^ 2 ≤ 53 ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 53)]
          exact abs_zeroChainBaseHessDiag_le T x k)
        exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)
      have hb : b ^ 2 ≤
          if hk1 : 1 ≤ k.val then 8 ^ 2 * (v.ofLp ⟨k.val - 1, by omega⟩) ^ 2 else 0 := by
        dsimp [b]; split_ifs with hk1
        · rw [mul_pow]
          have hp : zeroChainBaseHessPrev T x k ^ 2 ≤ 8 ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 8)]
            exact abs_zeroChainBaseHessPrev_le T x k)
          exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)
        · simp
      have hc : c ^ 2 ≤
          if hk2 : k.val + 1 < d then 8 ^ 2 * (v.ofLp ⟨k.val + 1, hk2⟩) ^ 2 else 0 := by
        dsimp [c]; split_ifs with hk2
        · rw [mul_pow]
          have hn : zeroChainBaseHessNext T x k ^ 2 ≤ 8 ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 8)]
            exact abs_zeroChainBaseHessNext_le T x k)
          exact mul_le_mul_of_nonneg_right hn (sq_nonneg _)
        · simp
      linarith
    have hsum1 : ∑ k : Fin d,
        (if hk1 : 1 ≤ k.val then 8 ^ 2 * (v.ofLp ⟨k.val - 1, by omega⟩) ^ 2 else 0) ≤
        ∑ j : Fin d, 8 ^ 2 * (v.ofLp j) ^ 2 := by
      have hrewrite : ∑ k : Fin d,
          (if hk1 : 1 ≤ k.val then 8 ^ 2 * (v.ofLp ⟨k.val - 1, by omega⟩) ^ 2 else 0) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ 1 ≤ k.val),
            8 ^ 2 * (v.ofLp ⟨k.val - 1, by omega⟩) ^ 2 := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> rfl
      rw [hrewrite]
      refine Finset.sum_le_sum_of_injOn (fun k : Fin d ↦ ⟨k.val - 1, by omega⟩)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
          have hval : k₁.val - 1 = k₂.val - 1 := congrArg Fin.val heq
          exact Fin.ext (by omega))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ by positivity)
    have hsum2 : ∑ k : Fin d,
        (if hk2 : k.val + 1 < d then 8 ^ 2 * (v.ofLp ⟨k.val + 1, hk2⟩) ^ 2 else 0) ≤
        ∑ j : Fin d, 8 ^ 2 * (v.ofLp j) ^ 2 := by
      have hrewrite : ∑ k : Fin d,
          (if hk2 : k.val + 1 < d then 8 ^ 2 * (v.ofLp ⟨k.val + 1, hk2⟩) ^ 2 else 0) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.val + 1 < d),
            8 ^ 2 * (v.ofLp (if hk : k.val + 1 < d then ⟨k.val + 1, hk⟩ else k)) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hk
        · simp [hk]
        · rfl
      rw [hrewrite]
      refine Finset.sum_le_sum_of_injOn
        (fun k : Fin d ↦ if hk : k.val + 1 < d then ⟨k.val + 1, hk⟩ else k)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
          simp only [hk₁, hk₂, ↓reduceDIte] at heq
          have hval : k₁.val + 1 = k₂.val + 1 := congrArg Fin.val heq
          exact Fin.ext (by omega))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ by positivity)
    calc ∑ k : Fin d, ‖(zeroChainBaseHessian T x v).ofLp k‖ ^ 2
        ≤ ∑ k : Fin d, 3 * (53 ^ 2 * (v.ofLp k) ^ 2 +
            (if hk1 : 1 ≤ k.val then 8 ^ 2 * (v.ofLp ⟨k.val - 1, by omega⟩) ^ 2 else 0) +
            (if hk2 : k.val + 1 < d then 8 ^ 2 * (v.ofLp ⟨k.val + 1, hk2⟩) ^ 2 else 0)) :=
          Finset.sum_le_sum fun k _ ↦ hrow k
      _ = 3 * (∑ k : Fin d, 53 ^ 2 * (v.ofLp k) ^ 2 +
            ∑ k : Fin d,
              (if hk1 : 1 ≤ k.val then 8 ^ 2 * (v.ofLp ⟨k.val - 1, by omega⟩) ^ 2 else 0) +
            ∑ k : Fin d,
              (if hk2 : k.val + 1 < d then 8 ^ 2 * (v.ofLp ⟨k.val + 1, hk2⟩) ^ 2 else 0)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ 3 * (∑ k : Fin d, 53 ^ 2 * (v.ofLp k) ^ 2 +
            ∑ k : Fin d, 8 ^ 2 * (v.ofLp k) ^ 2 + ∑ k : Fin d, 8 ^ 2 * (v.ofLp k) ^ 2) := by gcongr
      _ = 3 * (53 ^ 2 + 8 ^ 2 + 8 ^ 2) * ∑ k : Fin d, (v.ofLp k) ^ 2 := by
          simp only [← Finset.mul_sum]; ring
      _ ≤ 95 ^ 2 * ∑ k : Fin d, ‖v.ofLp k‖ ^ 2 := by
          simp only [Real.norm_eq_abs, sq_abs]
          have hnn : 0 ≤ ∑ k : Fin d, (v.ofLp k) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          nlinarith
      _ = 95 ^ 2 * ∑ k : Fin d, ‖v.ofLp k‖ ^ 2 := rfl
  nlinarith [norm_nonneg (zeroChainBaseHessian T x v), norm_nonneg v]

private lemma hasFDerivAt_piLp {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    HasFDerivAt f f' x ↔
      ∀ k : Fin d, HasFDerivAt (fun y ↦ (f y).ofLp k)
        ((ContinuousLinearMap.proj k).comp
          ((EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap.comp f')) x := by
  rw [← (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearEquiv.comp_hasFDerivAt_iff]
  change HasFDerivAt (fun y k ↦ (f y).ofLp k)
    (ContinuousLinearMap.pi fun k ↦ (ContinuousLinearMap.proj k).comp
      ((EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap.comp f')) x ↔ _
  exact hasFDerivAt_pi

private lemma hasFDerivAt_gradient_zeroChainBase {d : ℕ} (T : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (gradient (zeroChainBase T)) (zeroChainBaseHessian T x) x := by
  have hgrad_eq : gradient (zeroChainBase (d := d) T) = zeroChainBaseGrad T :=
    funext fun y ↦ gradient_zeroChainBase_eq T y
  rw [hgrad_eq, hasFDerivAt_piLp]
  intro k
  by_cases h : 0 < T ∧ T ≤ d
  · have hcoord_fun : (fun y : EuclideanSpace ℝ (Fin d) ↦ (zeroChainBaseGrad T y).ofLp k) =
        fun y : EuclideanSpace ℝ (Fin d) ↦
          -((if k.val = 0 then deriv phiChain (y.ofLp ⟨0, Nat.lt_of_lt_of_le h.1 h.2⟩) else 0) +
            (if h1 : 1 ≤ k.val ∧ k.val < T then
              psiChain (-y.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (-y.ofLp k) +
                psiChain (y.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (y.ofLp k) else 0) +
            (if h2 : k.val < T - 1 then
              deriv psiChain (-y.ofLp k) * phiChain (-y.ofLp ⟨k.val + 1, by omega⟩) +
                deriv psiChain (y.ofLp k) * phiChain (y.ofLp ⟨k.val + 1, by omega⟩) else 0)) := by
      ext y; simp [zeroChainBaseGrad_apply, zeroChainBaseGradCoord_def, h]
    rw [hcoord_fun]
    have hd0 : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦
          if k.val = 0 then deriv phiChain (y.ofLp ⟨0, Nat.lt_of_lt_of_le h.1 h.2⟩) else 0)
        (innerSL ℝ ((if k.val = 0 then
          deriv (deriv phiChain) (x.ofLp ⟨0, Nat.lt_of_lt_of_le h.1 h.2⟩) else 0) •
          EuclideanSpace.single k 1)) x := by
      by_cases hk0 : k.val = 0
      · have hkeq : (⟨0, Nat.lt_of_lt_of_le h.1 h.2⟩ : Fin d) = k := Fin.ext hk0.symm
        simp only [hk0, ↓reduceIte, hkeq]
        exact hasFDerivAt_comp_coord k x
          ((hasDerivAt_deriv_phiChain _).congr_deriv (hasDerivAt_deriv_phiChain _).deriv.symm)
      · simp only [hk0, ↓reduceIte, zero_smul, map_zero]; exact hasFDerivAt_const (0 : ℝ) x
    have hd1 : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦
          if h1 : 1 ≤ k.val ∧ k.val < T then
            psiChain (-y.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (-y.ofLp k) +
              psiChain (y.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (y.ofLp k) else 0)
        (innerSL ℝ
          ((if h1 : 1 ≤ k.val ∧ k.val < T then
              -(psiChain (-x.ofLp ⟨k.val - 1, by omega⟩) * deriv (deriv phiChain) (-x.ofLp k)) +
                psiChain (x.ofLp ⟨k.val - 1, by omega⟩) * deriv (deriv phiChain) (x.ofLp k)
            else 0) • EuclideanSpace.single k 1 +
           (if hk1 : 1 ≤ k.val then
              (if h1 : 1 ≤ k.val ∧ k.val < T then
                -deriv psiChain (-x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (-x.ofLp k) +
                  deriv psiChain (x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (x.ofLp k)
              else 0) • EuclideanSpace.single ⟨k.val - 1, by omega⟩ 1 else 0))) x := by
      by_cases h1 : 1 ≤ k.val ∧ k.val < T
      · have hk1 : 1 ≤ k.val := h1.1
        simp only [dite_eq_left h1, dite_eq_left hk1]
        have hp1 := hasFDerivAt_comp_neg_coord ⟨k.val - 1, by omega⟩ x
          ((hasDerivAt_psiChain _).congr_deriv (deriv_psiChain_eq _).symm)
        have hp2 := hasFDerivAt_comp_neg_coord k x
          ((hasDerivAt_deriv_phiChain _).congr_deriv (hasDerivAt_deriv_phiChain _).deriv.symm)
        have hp3 := hasFDerivAt_comp_coord ⟨k.val - 1, by omega⟩ x
          ((hasDerivAt_psiChain _).congr_deriv (deriv_psiChain_eq _).symm)
        have hp4 := hasFDerivAt_comp_coord k x
          ((hasDerivAt_deriv_phiChain _).congr_deriv (hasDerivAt_deriv_phiChain _).deriv.symm)
        convert (hp1.mul hp2).add (hp3.mul hp4) using 1
        ext v; simp; ring
      · simp only [h1, ↓reduceDIte]
        have hz : (0 : ℝ) • EuclideanSpace.single k (1 : ℝ) +
            (if hk1 : 1 ≤ k.val then
              (0 : ℝ) • EuclideanSpace.single ⟨k.val - 1, by omega⟩ (1 : ℝ) else 0) = 0 := by
          split_ifs <;> simp
        rw [hz, map_zero]; exact hasFDerivAt_const (0 : ℝ) x
    have hd2 : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦
          if h2 : k.val < T - 1 then
            deriv psiChain (-y.ofLp k) * phiChain (-y.ofLp ⟨k.val + 1, by omega⟩) +
              deriv psiChain (y.ofLp k) * phiChain (y.ofLp ⟨k.val + 1, by omega⟩) else 0)
        (innerSL ℝ
          ((if h2 : k.val < T - 1 then
              -(deriv (deriv psiChain) (-x.ofLp k) * phiChain (-x.ofLp ⟨k.val + 1, by omega⟩)) +
                deriv (deriv psiChain) (x.ofLp k) * phiChain (x.ofLp ⟨k.val + 1, by omega⟩)
            else 0) • EuclideanSpace.single k 1 +
           (if hk2 : k.val + 1 < d then
              (if h2 : k.val < T - 1 then
                deriv psiChain (-x.ofLp k) * (-deriv phiChain (-x.ofLp ⟨k.val + 1, by omega⟩)) +
                  deriv psiChain (x.ofLp k) * deriv phiChain (x.ofLp ⟨k.val + 1, by omega⟩)
              else 0) • EuclideanSpace.single ⟨k.val + 1, hk2⟩ 1 else 0))) x := by
      by_cases h2 : k.val < T - 1
      · have hk2 : k.val + 1 < d := by omega
        simp only [h2, hk2, ↓reduceDIte]
        have hp1 := hasFDerivAt_comp_neg_coord k x
          ((hasDerivAt_deriv_psiChain _).congr_deriv (hasDerivAt_deriv_psiChain _).deriv.symm)
        have hp2 := hasFDerivAt_comp_neg_coord ⟨k.val + 1, by omega⟩ x
          ((hasDerivAt_phiChain _).congr_deriv (deriv_phiChain_eq _).symm)
        have hp3 := hasFDerivAt_comp_coord k x
          ((hasDerivAt_deriv_psiChain _).congr_deriv (hasDerivAt_deriv_psiChain _).deriv.symm)
        have hp4 := hasFDerivAt_comp_coord ⟨k.val + 1, by omega⟩ x
          ((hasDerivAt_phiChain _).congr_deriv (deriv_phiChain_eq _).symm)
        convert (hp1.mul hp2).add (hp3.mul hp4) using 1
        ext v; simp; ring
      · simp only [h2, ↓reduceDIte]
        have hz : (0 : ℝ) • EuclideanSpace.single k (1 : ℝ) +
            (if hk2 : k.val + 1 < d then
              (0 : ℝ) • EuclideanSpace.single ⟨k.val + 1, hk2⟩ (1 : ℝ) else 0) = 0 := by
          split_ifs <;> simp
        rw [hz, map_zero]; exact hasFDerivAt_const (0 : ℝ) x
    convert ((hd0.add hd1).add hd2).neg using 1
    ext v
    have hrhs : ((ContinuousLinearMap.proj k).comp
        ((EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap.comp
          (zeroChainBaseHessian T x))) v =
        zeroChainBaseHessDiag T x k * v.ofLp k +
          (if hk1 : 1 ≤ k.val then
            zeroChainBaseHessPrev T x k * v.ofLp ⟨k.val - 1, by omega⟩ else 0) +
          (if hk2 : k.val + 1 < d then
            zeroChainBaseHessNext T x k * v.ofLp ⟨k.val + 1, hk2⟩ else 0) := rfl
    have hprev_eq : zeroChainBaseHessPrev T x k =
        if h1 : 1 ≤ k.val ∧ k.val < T then
          -(-deriv psiChain (-x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (-x.ofLp k) +
            deriv psiChain (x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (x.ofLp k))
        else 0 := by
      unfold zeroChainBaseHessPrev
      by_cases h1 : 1 ≤ k.val ∧ k.val < T <;> simp [h, h1]
    have hnext_eq : zeroChainBaseHessNext T x k =
        if h2 : k.val < T - 1 then
          -(deriv psiChain (-x.ofLp k) * (-deriv phiChain (-x.ofLp ⟨k.val + 1, by omega⟩)) +
            deriv psiChain (x.ofLp k) * deriv phiChain (x.ofLp ⟨k.val + 1, by omega⟩))
        else 0 := by
      unfold zeroChainBaseHessNext
      by_cases h2 : k.val < T - 1 <;> simp [h, h2]
    have hinner_prev :
        ⟪(if hk1 : 1 ≤ k.val then
            (if h1 : 1 ≤ k.val ∧ k.val < T then
              -deriv psiChain (-x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (-x.ofLp k) +
                deriv psiChain (x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (x.ofLp k)
            else 0) • EuclideanSpace.single ⟨k.val - 1, by omega⟩ (1 : ℝ)
          else 0), v⟫_ℝ =
        if hk1 : 1 ≤ k.val then
          (if h1 : 1 ≤ k.val ∧ k.val < T then
            -deriv psiChain (-x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (-x.ofLp k) +
              deriv psiChain (x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (x.ofLp k)
          else 0) * v.ofLp ⟨k.val - 1, by omega⟩
        else 0 := by
      split_ifs <;> simp [inner_smul_left, EuclideanSpace.inner_single_left]
    have hinner_next :
        ⟪(if hk2 : k.val + 1 < d then
            (if h2 : k.val < T - 1 then
              deriv psiChain (-x.ofLp k) * (-deriv phiChain (-x.ofLp ⟨k.val + 1, by omega⟩)) +
                deriv psiChain (x.ofLp k) * deriv phiChain (x.ofLp ⟨k.val + 1, by omega⟩)
            else 0) • EuclideanSpace.single ⟨k.val + 1, hk2⟩ (1 : ℝ)
          else 0), v⟫_ℝ =
        if hk2 : k.val + 1 < d then
          (if h2 : k.val < T - 1 then
            deriv psiChain (-x.ofLp k) * (-deriv phiChain (-x.ofLp ⟨k.val + 1, by omega⟩)) +
              deriv psiChain (x.ofLp k) * deriv phiChain (x.ofLp ⟨k.val + 1, by omega⟩)
          else 0) * v.ofLp ⟨k.val + 1, hk2⟩
        else 0 := by
      split_ifs <;> simp [inner_smul_left, EuclideanSpace.inner_single_left]
    rw [hrhs, hprev_eq, hnext_eq]
    simp only [neg_apply, add_apply, innerSL_apply_apply, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, EuclideanSpace.inner_single_left, one_mul,
      zeroChainBaseHessDiag, h, true_and, ↓reduceDIte, hinner_prev, hinner_next]
    split_ifs <;> ring
  · have hcoord_fun : (fun y : EuclideanSpace ℝ (Fin d) ↦ (zeroChainBaseGrad T y).ofLp k) =
        fun _ ↦ (0 : ℝ) := by
      ext y; simp [zeroChainBaseGrad_apply, zeroChainBaseGradCoord_def, h]
    rw [hcoord_fun]
    convert hasFDerivAt_const (0 : ℝ) x using 1
    ext v
    have hrhs : ((ContinuousLinearMap.proj k).comp
        ((EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap.comp
          (zeroChainBaseHessian T x))) v =
        zeroChainBaseHessDiag T x k * v.ofLp k +
          (if hk1 : 1 ≤ k.val then
            zeroChainBaseHessPrev T x k * v.ofLp ⟨k.val - 1, by omega⟩ else 0) +
          (if hk2 : k.val + 1 < d then
            zeroChainBaseHessNext T x k * v.ofLp ⟨k.val + 1, hk2⟩ else 0) := rfl
    have h1' : ¬(0 < T ∧ T ≤ d ∧ 1 ≤ k.val ∧ k.val < T) := fun h' ↦ h ⟨h'.1, h'.2.1⟩
    have h2' : ¬(0 < T ∧ T ≤ d ∧ k.val < T - 1) := fun h' ↦ h ⟨h'.1, h'.2.1⟩
    rw [hrhs]
    simp [zeroChainBaseHessDiag, zeroChainBaseHessPrev, zeroChainBaseHessNext, h, h1', h2']

theorem norm_fderiv_gradient_zeroChainBase_le {d : ℕ} (T : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (gradient (zeroChainBase T)) x‖ ≤ 95 := by
  rw [(hasFDerivAt_gradient_zeroChainBase T x).fderiv]
  exact norm_zeroChainBaseHessian_le T x

end ZeroChainBaseBounds

/-! ### 2. Radially Truncated Zero-Chain (`zeroChainTruncated`) -/

section ZeroChainTruncated

/-- Cutkosky–Mehta–Orabona radial truncation of `zeroChainBase T`, equal to
`zeroChainBase T x` for `‖x‖ ≤ 2 * Real.sqrt T` and vanishing for `‖x‖ ≥ 3 * Real.sqrt T`. -/
def zeroChainTruncated {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if T = 0 then 0 else zeroChainBase T x * stepQuintic (9 - ‖x‖ ^ 2 / (T : ℝ))

theorem zeroChainTruncated_eq_base_of_norm_le {d : ℕ} (T : ℕ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ ≤ 2 * Real.sqrt T) :
    zeroChainTruncated T x = zeroChainBase T x := by
  unfold zeroChainTruncated
  split_ifs with hT
  · subst hT; simp
  · have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    have hsq : ‖x‖ ^ 2 ≤ 4 * (T : ℝ) := by
      calc ‖x‖ ^ 2 ≤ (2 * Real.sqrt T) ^ 2 :=
            sq_le_sq.mpr
              (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact hx)
        _ = 4 * (T : ℝ) := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]; ring
    rw [stepQuintic_of_one_le (by linarith [(div_le_iff₀ hTpos).mpr hsq]), mul_one]

theorem zeroChainTruncated_eq_zero_of_norm_ge {d : ℕ} (T : ℕ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : 3 * Real.sqrt T ≤ ‖x‖) :
    zeroChainTruncated T x = 0 := by
  unfold zeroChainTruncated
  split_ifs with hT
  · rfl
  · have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    have hsq : 9 * (T : ℝ) ≤ ‖x‖ ^ 2 := by
      calc 9 * (T : ℝ) = (3 * Real.sqrt T) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]; ring
        _ ≤ ‖x‖ ^ 2 :=
            sq_le_sq.mpr
              (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]; exact hx)
    rw [stepQuintic_of_nonpos (by linarith [(le_div_iff₀ hTpos).mpr hsq]), mul_zero]

theorem zeroChainTruncated_sub_le {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    zeroChainTruncated (d := d) T 0 - zeroChainTruncated T x ≤ (T : ℝ) := by
  rw [zeroChainTruncated_eq_base_of_norm_le (d := d) T (by simp only [norm_zero]; positivity),
    zeroChainBase_zero_at_origin (d := d) T]
  have h0_le : (if 0 < T ∧ T ≤ d then -(1 / 2 : ℝ) else 0) ≤ 0 := by split_ifs <;> norm_num
  have hx_bound : |zeroChainTruncated T x| ≤ (T : ℝ) := by
    unfold zeroChainTruncated
    split_ifs with hT
    · simp
    · rw [abs_mul, abs_of_nonneg (stepQuintic_nonneg _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (stepQuintic_le_one _)).trans
        (abs_zeroChainBase_le T x)
  linarith [(abs_le.mp hx_bound).1]

private def radialCutoff {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  stepQuintic (9 - ‖x‖ ^ 2 / (T : ℝ))

private def radialCutoffGrad {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (-(2 / (T : ℝ) * deriv stepQuintic (9 - ‖x‖ ^ 2 / (T : ℝ)))) • x

private lemma hasFDerivAt_norm_sq_euc {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (innerSL ℝ ((2 : ℝ) • x)) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / 2) (innerSL ℝ x) x :=
    TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x
  convert h1.const_mul (2 : ℝ) using 1
  · ext y; ring
  · ext y; simp

private lemma hasFDerivAt_radialArg {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 9 - ‖y‖ ^ 2 / (T : ℝ))
      (innerSL ℝ ((-(2 / (T : ℝ))) • x)) x := by
  have hdiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / (T : ℝ))
      ((T : ℝ)⁻¹ • innerSL ℝ ((2 : ℝ) • x)) x := by
    simpa [div_eq_inv_mul, mul_comm] using (hasFDerivAt_norm_sq_euc x).const_mul ((T : ℝ)⁻¹)
  convert (hasFDerivAt_const (9 : ℝ) x).sub hdiv using 1
  ext v; simp [sub_eq_add_neg]; ring

private lemma hasFDerivAt_radialCutoff {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (radialCutoff T) (innerSL ℝ (radialCutoffGrad T x)) x := by
  have hs := hasDerivAt_stepQuintic (9 - ‖x‖ ^ 2 / (T : ℝ))
  rw [← hs.deriv] at hs
  convert hs.comp_hasFDerivAt x (hasFDerivAt_radialArg T x) using 1
  · ext v; rfl
  · ext v; simp [radialCutoffGrad]; ring

private def zeroChainTruncatedGrad {d : ℕ} (T : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if T = 0 then 0 else
    radialCutoff T x • gradient (zeroChainBase T) x +
      zeroChainBase T x • radialCutoffGrad T x

private lemma hasFDerivAt_zeroChainTruncated {d : ℕ} (T : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (zeroChainTruncated T) (innerSL ℝ (zeroChainTruncatedGrad T x)) x := by
  by_cases hT : T = 0
  · have hfun : zeroChainTruncated (d := d) T = fun _ ↦ (0 : ℝ) := by
      ext y; simp [zeroChainTruncated, hT]
    rw [hfun]; simp only [zeroChainTruncatedGrad, hT, ↓reduceIte, map_zero]
    exact hasFDerivAt_const (0 : ℝ) x
  · have hfun : zeroChainTruncated (d := d) T = fun y ↦ zeroChainBase T y * radialCutoff T y := by
      ext y; simp [zeroChainTruncated, radialCutoff, hT]
    rw [hfun]
    have hb := hasFDerivAt_zeroChainBase T x
    rw [← gradient_zeroChainBase_eq T x] at hb
    convert hb.mul (hasFDerivAt_radialCutoff T x) using 1
    ext v; simp [zeroChainTruncatedGrad, hT]; ring

private lemma gradient_zeroChainTruncated_eq_priv {d : ℕ} (T : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (zeroChainTruncated T) x = zeroChainTruncatedGrad T x :=
  gradient_eq_of_hasFDerivAt (hasFDerivAt_zeroChainTruncated T x)

theorem differentiable_zeroChainTruncated {d : ℕ} (T : ℕ) :
    Differentiable ℝ (zeroChainTruncated (d := d) T) :=
  fun x ↦ (hasFDerivAt_zeroChainTruncated T x).differentiableAt

theorem contDiff_zeroChainTruncated {d : ℕ} (T : ℕ) :
    ContDiff ℝ 2 (zeroChainTruncated (d := d) T) := by
  by_cases hT : T = 0
  · have hfun : zeroChainTruncated (d := d) T = fun _ ↦ (0 : ℝ) := by
      ext y; simp [zeroChainTruncated, hT]
    rw [hfun]; exact contDiff_const
  · have hfun : zeroChainTruncated (d := d) T = fun y ↦ zeroChainBase T y * radialCutoff T y := by
      ext y; simp [zeroChainTruncated, radialCutoff, hT]
    rw [hfun]
    have hnorm : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) := by
      have hsq : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) = fun y ↦ ⟪y, y⟫_ℝ := by
        ext y; exact (real_inner_self_eq_norm_sq y).symm
      rw [hsq]; exact contDiff_id.inner ℝ contDiff_id
    exact (contDiff_zeroChainBase T).mul
      (contDiff_stepQuintic.comp (contDiff_const.sub (hnorm.div_const (T : ℝ))))

theorem gradient_zeroChainTruncated_eq_base_of_norm_lt {d : ℕ} (T : ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < 2 * Real.sqrt T) :
    gradient (zeroChainTruncated T) x = gradient (zeroChainBase T) x := by
  by_cases hT : T = 0
  · subst hT
    simp only [gradient_zeroChainTruncated_eq_priv, zeroChainTruncatedGrad, ↓reduceIte,
      gradient_zeroChainBase_eq]
    ext k; simp
  · have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    have hsq : ‖x‖ ^ 2 < 4 * (T : ℝ) := by
      calc ‖x‖ ^ 2 < (2 * Real.sqrt T) ^ 2 :=
            sq_lt_sq.mpr
              (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact hx)
        _ = 4 * (T : ℝ) := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]; ring
    have hdiv : ‖x‖ ^ 2 / (T : ℝ) < 4 := (div_lt_iff₀ hTpos).mpr hsq
    simp only [gradient_zeroChainTruncated_eq_priv, zeroChainTruncatedGrad, hT, ↓reduceIte]
    have hcut1 : radialCutoff T x = 1 := stepQuintic_of_one_le (by linarith)
    have hd0 : deriv stepQuintic (9 - ‖x‖ ^ 2 / (T : ℝ)) = 0 :=
      deriv_stepQuintic_of_one_le (by linarith)
    simp [hcut1, radialCutoffGrad, hd0]

theorem norm_gradient_zeroChainTruncated_le {d : ℕ} (T : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (zeroChainTruncated T) x‖ ≤ 22 * Real.sqrt T := by
  rw [gradient_zeroChainTruncated_eq_priv, zeroChainTruncatedGrad]
  split_ifs with hT
  · simp
  · have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    by_cases hrad : 3 * Real.sqrt T ≤ ‖x‖
    · have hsq : 9 * (T : ℝ) ≤ ‖x‖ ^ 2 := by
        calc 9 * (T : ℝ) = (3 * Real.sqrt T) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]; ring
          _ ≤ ‖x‖ ^ 2 :=
              sq_le_sq.mpr
                (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]; exact hrad)
      have hdiv : 9 ≤ ‖x‖ ^ 2 / (T : ℝ) := (le_div_iff₀ hTpos).mpr hsq
      have hcut0 : radialCutoff T x = 0 := stepQuintic_of_nonpos (by linarith)
      have hd0 : deriv stepQuintic (9 - ‖x‖ ^ 2 / (T : ℝ)) = 0 :=
        deriv_stepQuintic_of_nonpos (by linarith)
      simp only [hcut0, zero_smul, radialCutoffGrad, hd0, mul_zero, neg_zero, smul_zero, add_zero,
        norm_zero]
      positivity
    · push Not at hrad
      have ht1 : ‖radialCutoff T x • gradient (zeroChainBase T) x‖ ≤ 10 * Real.sqrt T := by
        dsimp [radialCutoff]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (stepQuintic_nonneg _)]
        calc stepQuintic (9 - ‖x‖ ^ 2 / (T : ℝ)) * ‖gradient (zeroChainBase T) x‖
            ≤ 1 * (10 * Real.sqrt T) :=
              mul_le_mul (stepQuintic_le_one _) (norm_gradient_zeroChainBase_le T x)
                (norm_nonneg _) zero_le_one
          _ = 10 * Real.sqrt T := one_mul _
      have ht2 : ‖zeroChainBase T x • radialCutoffGrad T x‖ ≤ 12 * Real.sqrt T := by
        rw [norm_smul, Real.norm_eq_abs, radialCutoffGrad, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (mul_nonneg (by positivity) (deriv_stepQuintic_nonneg _))]
        have hstep_nn : 0 ≤ 2 / (T : ℝ) * deriv stepQuintic (9 - ‖x‖ ^ 2 / (T : ℝ)) * ‖x‖ :=
          mul_nonneg (mul_nonneg (by positivity) (deriv_stepQuintic_nonneg _)) (norm_nonneg _)
        calc |zeroChainBase T x| * (2 / (T : ℝ) * deriv stepQuintic (9 - ‖x‖ ^ 2 / (T : ℝ)) * ‖x‖)
            ≤ (T : ℝ) * (2 / (T : ℝ) * (15 / 8) * (3 * Real.sqrt T)) := by
              refine mul_le_mul (abs_zeroChainBase_le T x) ?_ hstep_nn (Nat.cast_nonneg T)
              exact mul_le_mul (mul_le_mul_of_nonneg_left (deriv_stepQuintic_le _) (by positivity))
                hrad.le (norm_nonneg _) (by positivity)
          _ = (45 / 4) * Real.sqrt T := by field_simp [hTpos.ne']; ring
          _ ≤ 12 * Real.sqrt T := by nlinarith [Real.sqrt_nonneg T]
      exact (norm_add_le _ _).trans (by linarith)

private def zeroChainTruncatedHessian {d : ℕ} (T : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  if T = 0 then 0 else
    radialCutoff T x • zeroChainBaseHessian T x +
      (innerSL ℝ (radialCutoffGrad T x)).smulRight (gradient (zeroChainBase T) x) +
      (innerSL ℝ (gradient (zeroChainBase T) x)).smulRight (radialCutoffGrad T x) +
      zeroChainBase T x •
        ((innerSL ℝ
            (((4 / (T : ℝ) ^ 2) *
              deriv (deriv stepQuintic) (9 - ‖x‖ ^ 2 / (T : ℝ))) • x)).smulRight x +
          (-(2 / (T : ℝ) * deriv stepQuintic (9 - ‖x‖ ^ 2 / (T : ℝ)))) •
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))

private lemma hasFDerivAt_gradient_zeroChainTruncated {d : ℕ} (T : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (gradient (zeroChainTruncated T)) (zeroChainTruncatedHessian T x) x := by
  have hgrad_eq : gradient (zeroChainTruncated (d := d) T) = zeroChainTruncatedGrad T :=
    funext fun y ↦ gradient_zeroChainTruncated_eq_priv T y
  rw [hgrad_eq]
  by_cases hT : T = 0
  · have hfun : zeroChainTruncatedGrad (d := d) T = fun _ ↦ 0 := by
      ext y; simp [zeroChainTruncatedGrad, hT]
    rw [hfun]; simp only [zeroChainTruncatedHessian, hT, ↓reduceIte]
    exact hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin d)) x
  · have hfun : zeroChainTruncatedGrad (d := d) T = fun y ↦
        radialCutoff T y • gradient (zeroChainBase T) y +
          zeroChainBase T y • radialCutoffGrad T y := by
      ext y; simp [zeroChainTruncatedGrad, hT]
    rw [hfun]
    have h1 := (hasFDerivAt_radialCutoff T x).smul (hasFDerivAt_gradient_zeroChainBase T x)
    have hb := hasFDerivAt_zeroChainBase T x
    rw [← gradient_zeroChainBase_eq T x] at hb
    have hd_step : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦
          -(2 / (T : ℝ) * deriv stepQuintic (9 - ‖y‖ ^ 2 / (T : ℝ))))
        (innerSL ℝ
          (((4 / (T : ℝ) ^ 2) *
            deriv (deriv stepQuintic) (9 - ‖x‖ ^ 2 / (T : ℝ))) • x)) x := by
      have hd_s := hasDerivAt_deriv_stepQuintic (9 - ‖x‖ ^ 2 / (T : ℝ))
      have hcomp :=
        ((hd_s.comp_hasFDerivAt x (hasFDerivAt_radialArg T x)).const_mul (2 / (T : ℝ))).neg
      convert hcomp using 1
      · rfl
      · ext v; simp; ring
    have hrg : HasFDerivAt (radialCutoffGrad (d := d) T)
        ((innerSL ℝ
            (((4 / (T : ℝ) ^ 2) *
              deriv (deriv stepQuintic) (9 - ‖x‖ ^ 2 / (T : ℝ))) • x)).smulRight x +
          (-(2 / (T : ℝ) * deriv stepQuintic (9 - ‖x‖ ^ 2 / (T : ℝ)))) •
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x := by
      convert hd_step.smul (hasFDerivAt_id x) using 1
      · ext v; rfl
      · ext v; simp [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]; abel_nf
    convert h1.add (hb.smul hrg) using 1
    ext v
    simp only [zeroChainTruncatedHessian, hT, ↓reduceIte, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply]
    abel_nf

private lemma norm_zeroChainTruncatedHessian_le {d : ℕ} (T : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖zeroChainTruncatedHessian T x‖ ≤ 435 := by
  unfold zeroChainTruncatedHessian
  split_ifs with hT
  · simp
  · have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    by_cases hrad : 3 * Real.sqrt T ≤ ‖x‖
    · have hsq : 9 * (T : ℝ) ≤ ‖x‖ ^ 2 := by
        calc 9 * (T : ℝ) = (3 * Real.sqrt T) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]; ring
          _ ≤ ‖x‖ ^ 2 :=
              sq_le_sq.mpr
                (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]; exact hrad)
      have hdiv : 9 ≤ ‖x‖ ^ 2 / (T : ℝ) := (le_div_iff₀ hTpos).mpr hsq
      have hcut0 : radialCutoff T x = 0 := stepQuintic_of_nonpos (by linarith)
      have hd1 : deriv stepQuintic (9 - ‖x‖ ^ 2 / (T : ℝ)) = 0 :=
        deriv_stepQuintic_of_nonpos (by linarith)
      have hd2 : deriv (deriv stepQuintic) (9 - ‖x‖ ^ 2 / (T : ℝ)) = 0 :=
        deriv_deriv_stepQuintic_of_nonpos (by linarith)
      have hrg0 : radialCutoffGrad T x = 0 := by simp [radialCutoffGrad, hd1]
      simp only [hcut0, hrg0, hd1, hd2, mul_zero, neg_zero, zero_smul, map_zero,
        ContinuousLinearMap.zero_smulRight, smul_zero, add_zero]
      norm_num
    · push Not at hrad
      have hx2 : ‖x‖ ^ 2 ≤ 9 * (T : ℝ) := by
        calc ‖x‖ ^ 2 ≤ (3 * Real.sqrt T) ^ 2 :=
              sq_le_sq.mpr (by
                rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact hrad.le)
          _ = 9 * (T : ℝ) := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]; ring
      have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
      have hrg_norm : ‖radialCutoffGrad T x‖ ≤ (45 / 4) / Real.sqrt T := by
        rw [radialCutoffGrad, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (mul_nonneg (by positivity) (deriv_stepQuintic_nonneg _))]
        calc 2 / (T : ℝ) * deriv stepQuintic (9 - ‖x‖ ^ 2 / (T : ℝ)) * ‖x‖
            ≤ 2 / (T : ℝ) * (15 / 8) * (3 * Real.sqrt T) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (deriv_stepQuintic_le _) (by positivity))
                hrad.le (norm_nonneg _) (by positivity)
          _ = (45 / 4) * (Real.sqrt T / (T : ℝ)) := by ring
          _ = (45 / 4) * (Real.sqrt T / Real.sqrt T ^ 2) := by
              congr 2; exact (Real.sq_sqrt hTpos.le).symm
          _ = (45 / 4) / Real.sqrt T := by field_simp [hsqrt_pos.ne']
      have hn1 : ‖radialCutoff T x • zeroChainBaseHessian T x‖ ≤ 95 := by
        dsimp [radialCutoff]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (stepQuintic_nonneg _)]
        exact (mul_le_mul (stepQuintic_le_one _) (norm_zeroChainBaseHessian_le T x)
          (norm_nonneg _) zero_le_one).trans (by norm_num)
      have hprod : ‖radialCutoffGrad T x‖ * ‖gradient (zeroChainBase T) x‖ ≤ (45 / 4) * 5 := by
        calc ‖radialCutoffGrad T x‖ * ‖gradient (zeroChainBase T) x‖
            ≤ ((45 / 4) / Real.sqrt T) * (5 * Real.sqrt T) :=
              mul_le_mul hrg_norm (norm_gradient_zeroChainBase_le_five T x)
                (norm_nonneg _) (by positivity)
          _ = (45 / 4) * 5 := by field_simp [hsqrt_pos.ne']
      have hn2 :
          ‖(innerSL ℝ (radialCutoffGrad T x)).smulRight (gradient (zeroChainBase T) x)‖ ≤
            (45 / 4) * 5 := by
        rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]; exact hprod
      have hn3 :
          ‖(innerSL ℝ (gradient (zeroChainBase T) x)).smulRight (radialCutoffGrad T x)‖ ≤
            (45 / 4) * 5 := by
        rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]; exact hprod
      have hn4a : ‖(innerSL ℝ
          (((4 / (T : ℝ) ^ 2) *
            deriv (deriv stepQuintic) (9 - ‖x‖ ^ 2 / (T : ℝ))) • x)).smulRight x‖ ≤
          216 / (T : ℝ) := by
        rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, norm_smul,
          Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / (T : ℝ) ^ 2)]
        calc 4 / (T : ℝ) ^ 2 * |deriv (deriv stepQuintic) (9 - ‖x‖ ^ 2 / (T : ℝ))| * ‖x‖ * ‖x‖
            = 4 / (T : ℝ) ^ 2 *
                |deriv (deriv stepQuintic) (9 - ‖x‖ ^ 2 / (T : ℝ))| * ‖x‖ ^ 2 := by ring
          _ ≤ 4 / (T : ℝ) ^ 2 * 6 * (9 * (T : ℝ)) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left (abs_deriv_deriv_stepQuintic_le _) (by positivity))
                hx2 (sq_nonneg _) (by positivity)
          _ = 216 / (T : ℝ) := by field_simp [hTpos.ne']; norm_num
      have hn4b : ‖(-(2 / (T : ℝ) * deriv stepQuintic (9 - ‖x‖ ^ 2 / (T : ℝ)))) •
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ (15 / 4) / (T : ℝ) := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (mul_nonneg (by positivity) (deriv_stepQuintic_nonneg _))]
        calc 2 / (T : ℝ) * deriv stepQuintic (9 - ‖x‖ ^ 2 / (T : ℝ)) *
              ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖
            ≤ 2 / (T : ℝ) * (15 / 8) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (deriv_stepQuintic_le _) (by positivity))
                ContinuousLinearMap.norm_id_le (norm_nonneg _) (by positivity)
          _ = (15 / 4) / (T : ℝ) := by ring
      have hn4 : ‖zeroChainBase T x •
          ((innerSL ℝ
              (((4 / (T : ℝ) ^ 2) *
                deriv (deriv stepQuintic) (9 - ‖x‖ ^ 2 / (T : ℝ))) • x)).smulRight x +
            (-(2 / (T : ℝ) * deriv stepQuintic (9 - ‖x‖ ^ 2 / (T : ℝ)))) •
              ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))‖ ≤ 220 := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |zeroChainBase T x| * ‖_‖
            ≤ (T : ℝ) * (216 / (T : ℝ) + (15 / 4) / (T : ℝ)) :=
              mul_le_mul (abs_zeroChainBase_le T x)
                ((norm_add_le _ _).trans (add_le_add hn4a hn4b))
                (norm_nonneg _) (Nat.cast_nonneg T)
          _ = 216 + 15 / 4 := by field_simp [hTpos.ne']
          _ ≤ 220 := by norm_num
      exact norm_add₄_le.trans
        ((add_le_add (add_le_add (add_le_add hn1 hn2) hn3) hn4).trans (by norm_num))

theorem hasLipschitzGrad_zeroChainTruncated {d : ℕ} (T : ℕ) :
    TauCeti.HasLipschitzGrad 435 (zeroChainTruncated (d := d) T)
      (gradient (zeroChainTruncated (d := d) T)) := by
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_zeroChainTruncated_eq_priv]; exact hasFDerivAt_zeroChainTruncated T x
  · have hbound := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := gradient (zeroChainTruncated (d := d) T))
      (fun z _ ↦ (hasFDerivAt_gradient_zeroChainTruncated T z).differentiableAt)
      (fun z _ ↦ by
        rw [(hasFDerivAt_gradient_zeroChainTruncated T z).fderiv]
        exact norm_zeroChainTruncatedHessian_le T z)
      convex_univ (mem_univ y) (mem_univ x)
    simpa [dist_eq_norm, norm_sub_rev] using hbound

end ZeroChainTruncated

/-! ### 3. Rescaled and Rotated Hard Objectives (`hardObjective`, `untruncatedHardObjective`) -/

section HardObjective

/-- Rescaled and orthogonally rotated truncated hard objective
`(H * lam ^ 2) * zeroChainTruncated T (U⁻¹ x / lam)`. -/
def hardObjective {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (T : ℕ) (lam H : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (H * lam ^ 2) * zeroChainTruncated T
    ((lam⁻¹) • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x)

theorem hardObjective_def {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (T : ℕ) (lam H : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hardObjective U T lam H x =
      (H * lam ^ 2) * zeroChainTruncated T
        ((lam⁻¹) • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x) := by
  unfold hardObjective; rfl

theorem hasFDerivAt_hardObjective {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (T : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (H : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (hardObjective U T lam H)
      (innerSL ℝ ((H * lam) •
        Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
          (gradient (zeroChainTruncated T)
            ((lam⁻¹) • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x)))) x := by
  let R := Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
  have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (lam⁻¹) • R.symm z)
      ((lam⁻¹) • R.symm.toContinuousLinearEquiv.toContinuousLinearMap) x :=
    ((R.symm.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt).const_smul (lam⁻¹)
  have hf := (hasFDerivAt_zeroChainTruncated T ((lam⁻¹) • R.symm x)).comp x hlin
  rw [← gradient_zeroChainTruncated_eq_priv] at hf
  convert hf.const_mul (H * lam ^ 2) using 1
  · ext v; rfl
  · ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul, R]
    have hadj : ⟪R (gradient (zeroChainTruncated T) (lam⁻¹ • R.symm x)), v⟫_ℝ =
        ⟪gradient (zeroChainTruncated T) (lam⁻¹ • R.symm x), R.symm v⟫_ℝ := by
      rw [← R.inner_map_map _ (R.symm v), LinearIsometryEquiv.apply_symm_apply]
    rw [hadj, inner_smul_right]; dsimp only [R]; field_simp [hlam]

theorem gradient_hardObjective_eq {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (T : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (H : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (hardObjective U T lam H) x =
      (H * lam) • Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
        (gradient (zeroChainTruncated T)
          ((lam⁻¹) • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x)) :=
  gradient_eq_of_hasFDerivAt (hasFDerivAt_hardObjective U T hlam H x)

theorem differentiable_hardObjective {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (T : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (H : ℝ) :
    Differentiable ℝ (hardObjective U T lam H) :=
  fun x ↦ (hasFDerivAt_hardObjective U T hlam H x).differentiableAt

theorem hasLipschitzGrad_hardObjective {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (T : ℕ) {lam H : ℝ} (hlam : 0 < lam) (hH : 0 ≤ H) :
    TauCeti.HasLipschitzGrad (435 * H) (hardObjective U T lam H)
      (gradient (hardObjective U T lam H)) := by
  refine ⟨by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_hardObjective_eq U T hlam.ne' H x]
    exact hasFDerivAt_hardObjective U T hlam.ne' H x
  · rw [gradient_hardObjective_eq U T hlam.ne' H x, gradient_hardObjective_eq U T hlam.ne' H y,
      ← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hH hlam.le), LinearIsometryEquiv.norm_map]
    have hlip := (hasLipschitzGrad_zeroChainTruncated (d := d) T).lipschitz
      ((lam⁻¹) • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x)
      ((lam⁻¹) • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm y)
    rw [← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlam,
      LinearIsometryEquiv.norm_map] at hlip
    calc H * lam * ‖gradient (zeroChainTruncated T)
          (lam⁻¹ • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x) -
          gradient (zeroChainTruncated T)
          (lam⁻¹ • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm y)‖
        ≤ H * lam * (435 * (lam⁻¹ * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left hlip (mul_nonneg hH hlam.le)
      _ = 435 * H * ‖x - y‖ := by field_simp [hlam.ne']

theorem isLipschitzObjective_hardObjective {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (T : ℕ) {lam H : ℝ} (hlam : 0 < lam) (hH : 0 ≤ H) :
    IsLipschitzObjective (22 * H * lam * Real.sqrt T) (hardObjective U T lam H) := by
  rw [isLipschitzObjective_iff_norm_gradient_le (differentiable_hardObjective U T hlam.ne' H)]
  refine ⟨by positivity, fun x ↦ ?_⟩
  rw [gradient_hardObjective_eq U T hlam.ne' H x, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hH hlam.le), LinearIsometryEquiv.norm_map]
  calc H * lam * ‖gradient (zeroChainTruncated T)
        (lam⁻¹ • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x)‖
      ≤ H * lam * (22 * Real.sqrt T) :=
        mul_le_mul_of_nonneg_left (norm_gradient_zeroChainTruncated_le T _)
          (mul_nonneg hH hlam.le)
    _ = 22 * H * lam * Real.sqrt T := by ring

theorem hasBoundedSuboptimality_hardObjective {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (T : ℕ) {lam H : ℝ} (hlam : 0 < lam) (hH : 0 ≤ H) :
    HasBoundedSuboptimality (hardObjective U T lam H) 0 (H * lam ^ 2 * (T : ℝ)) := by
  rw [hasBoundedSuboptimality_def]
  intro x
  rw [hardObjective_def, hardObjective_def, map_zero, smul_zero, ← mul_sub, sq]
  exact mul_le_mul_of_nonneg_left (zeroChainTruncated_sub_le T _)
    (mul_nonneg hH (mul_nonneg hlam.le hlam.le))

private lemma ortho_symm_ofLp_eq_inner {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    ((Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x).ofLp k =
      ⟪x, Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
        (EuclideanSpace.single k (1 : ℝ))⟫_ℝ := by
  let R := Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
  calc (R.symm x).ofLp k
      = ⟪R.symm x, EuclideanSpace.single k (1 : ℝ)⟫_ℝ := by
        simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
    _ = ⟪R (R.symm x), R (EuclideanSpace.single k (1 : ℝ))⟫_ℝ := (R.inner_map_map _ _).symm
    _ = ⟪x, R (EuclideanSpace.single k (1 : ℝ))⟫_ℝ := by rw [LinearIsometryEquiv.apply_symm_apply]

private lemma scaled_ex_half_of_inner_le {d T : ℕ} (hTd : T ≤ d)
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin d)}
    (hex : ∃ i : ℕ, ∃ hi : i < T,
      |⟪x, Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
        (EuclideanSpace.single ⟨i, Nat.lt_of_lt_of_le hi hTd⟩ (1 : ℝ))⟫_ℝ| ≤ lam / 2) :
    ∃ i : ℕ, ∃ hi : i < T,
      |((lam⁻¹ • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x).ofLp
        ⟨i, Nat.lt_of_lt_of_le hi hTd⟩)| ≤ 1 / 2 := by
  rcases hex with ⟨i, hi, hle⟩
  refine ⟨i, hi, ?_⟩
  change |lam⁻¹ * ((Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x).ofLp
    ⟨i, Nat.lt_of_lt_of_le hi hTd⟩| ≤ 1 / 2
  rw [ortho_symm_ofLp_eq_inner, abs_mul, abs_inv, abs_of_pos hlam]
  calc lam⁻¹ * |⟪x, _⟫_ℝ| ≤ lam⁻¹ * (lam / 2) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hlam.le)
    _ = 1 / 2 := by field_simp [hlam.ne']

theorem norm_gradient_hardObjective_ge {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    {T : ℕ} (hTd : T ≤ d) {lam H : ℝ} (hlam : 0 < lam) (hH : 0 ≤ H)
    {x : EuclideanSpace ℝ (Fin d)} (hx_norm : ‖x‖ < 2 * lam * Real.sqrt T)
    (hex : ∃ i : ℕ, ∃ hi : i < T,
      |⟪x, Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
        (EuclideanSpace.single ⟨i, Nat.lt_of_lt_of_le hi hTd⟩ (1 : ℝ))⟫_ℝ| ≤ lam / 2) :
    ((1 : ℝ) / 24) * H * lam ≤ ‖gradient (hardObjective U T lam H) x‖ := by
  let y : EuclideanSpace ℝ (Fin d) :=
    (lam⁻¹) • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x
  have hy_norm : ‖y‖ < 2 * Real.sqrt T := by
    dsimp [y]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlam, LinearIsometryEquiv.norm_map]
    calc lam⁻¹ * ‖x‖ < lam⁻¹ * (2 * lam * Real.sqrt T) :=
          mul_lt_mul_of_pos_left hx_norm (inv_pos.mpr hlam)
      _ = 2 * Real.sqrt T := by field_simp [hlam.ne']
  have hy_ex := scaled_ex_half_of_inner_le hTd U hlam hex
  rw [gradient_hardObjective_eq U T hlam.ne' H x, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hH hlam.le), LinearIsometryEquiv.norm_map]
  change (1 / 24) * H * lam ≤ H * lam * ‖gradient (zeroChainTruncated T) y‖
  rw [gradient_zeroChainTruncated_eq_base_of_norm_lt T hy_norm]
  calc (1 / 24) * H * lam = H * lam * (1 / 24) := by ring
    _ ≤ H * lam * ‖gradient (zeroChainBase T) y‖ :=
        mul_le_mul_of_nonneg_left (norm_gradient_zeroChainBase_ge hTd hy_ex)
          (mul_nonneg hH hlam.le)

/-- Rescaled and orthogonally rotated untruncated hard objective
`(H * lam ^ 2) * zeroChainBase T (U⁻¹ x / lam)`. -/
def untruncatedHardObjective {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (T : ℕ) (lam H : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (H * lam ^ 2) * zeroChainBase T
    ((lam⁻¹) • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x)

theorem untruncatedHardObjective_def {d : ℕ} (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (T : ℕ) (lam H : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    untruncatedHardObjective U T lam H x =
      (H * lam ^ 2) * zeroChainBase T
        ((lam⁻¹) • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x) := by
  unfold untruncatedHardObjective; rfl

theorem hasFDerivAt_untruncatedHardObjective {d : ℕ}
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (T : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (H : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (untruncatedHardObjective U T lam H)
      (innerSL ℝ ((H * lam) •
        Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
          (gradient (zeroChainBase T)
            ((lam⁻¹) • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x)))) x := by
  let R := Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
  have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (lam⁻¹) • R.symm z)
      ((lam⁻¹) • R.symm.toContinuousLinearEquiv.toContinuousLinearMap) x :=
    ((R.symm.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt).const_smul (lam⁻¹)
  have hf := (hasFDerivAt_zeroChainBase T ((lam⁻¹) • R.symm x)).comp x hlin
  rw [← gradient_zeroChainBase_eq] at hf
  convert hf.const_mul (H * lam ^ 2) using 1
  · ext v; rfl
  · ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul, R]
    have hadj : ⟪R (gradient (zeroChainBase T) (lam⁻¹ • R.symm x)), v⟫_ℝ =
        ⟪gradient (zeroChainBase T) (lam⁻¹ • R.symm x), R.symm v⟫_ℝ := by
      rw [← R.inner_map_map _ (R.symm v), LinearIsometryEquiv.apply_symm_apply]
    rw [hadj, inner_smul_right]; dsimp only [R]; field_simp [hlam]

theorem gradient_untruncatedHardObjective_eq {d : ℕ}
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (T : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (H : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (untruncatedHardObjective U T lam H) x =
      (H * lam) • Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
        (gradient (zeroChainBase T)
          ((lam⁻¹) • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x)) :=
  gradient_eq_of_hasFDerivAt (hasFDerivAt_untruncatedHardObjective U T hlam H x)

theorem differentiable_untruncatedHardObjective {d : ℕ}
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (T : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (H : ℝ) :
    Differentiable ℝ (untruncatedHardObjective U T lam H) :=
  fun x ↦ (hasFDerivAt_untruncatedHardObjective U T hlam H x).differentiableAt

theorem hasLipschitzGrad_untruncatedHardObjective {d : ℕ}
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (T : ℕ) {lam H : ℝ} (hlam : 0 < lam) (hH : 0 ≤ H) :
    TauCeti.HasLipschitzGrad (95 * H) (untruncatedHardObjective U T lam H)
      (gradient (untruncatedHardObjective U T lam H)) := by
  refine ⟨by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_untruncatedHardObjective_eq U T hlam.ne' H x]
    exact hasFDerivAt_untruncatedHardObjective U T hlam.ne' H x
  · rw [gradient_untruncatedHardObjective_eq U T hlam.ne' H x,
      gradient_untruncatedHardObjective_eq U T hlam.ne' H y,
      ← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hH hlam.le), LinearIsometryEquiv.norm_map]
    have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := gradient (zeroChainBase (d := d) T))
      (fun z _ ↦ (hasFDerivAt_gradient_zeroChainBase T z).differentiableAt)
      (fun z _ ↦ norm_fderiv_gradient_zeroChainBase_le T z)
      convex_univ
      (mem_univ ((lam⁻¹) • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm y))
      (mem_univ ((lam⁻¹) • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x))
    rw [← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlam,
      LinearIsometryEquiv.norm_map] at hlip
    calc H * lam * ‖gradient (zeroChainBase T)
          (lam⁻¹ • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x) -
          gradient (zeroChainBase T)
          (lam⁻¹ • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm y)‖
        ≤ H * lam * (95 * (lam⁻¹ * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left hlip (mul_nonneg hH hlam.le)
      _ = 95 * H * ‖x - y‖ := by field_simp [hlam.ne']

theorem isLipschitzObjective_untruncatedHardObjective {d : ℕ}
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (T : ℕ) {lam H : ℝ} (hlam : 0 < lam) (hH : 0 ≤ H) :
    IsLipschitzObjective (10 * H * lam * Real.sqrt T) (untruncatedHardObjective U T lam H) := by
  rw [isLipschitzObjective_iff_norm_gradient_le
    (differentiable_untruncatedHardObjective U T hlam.ne' H)]
  refine ⟨by positivity, fun x ↦ ?_⟩
  rw [gradient_untruncatedHardObjective_eq U T hlam.ne' H x, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hH hlam.le), LinearIsometryEquiv.norm_map]
  calc H * lam * ‖gradient (zeroChainBase T)
        (lam⁻¹ • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x)‖
      ≤ H * lam * (10 * Real.sqrt T) :=
        mul_le_mul_of_nonneg_left (norm_gradient_zeroChainBase_le T _)
          (mul_nonneg hH hlam.le)
    _ = 10 * H * lam * Real.sqrt T := by ring

theorem hasBoundedSuboptimality_untruncatedHardObjective {d : ℕ}
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (T : ℕ) {lam H : ℝ} (hlam : 0 < lam) (hH : 0 ≤ H) :
    HasBoundedSuboptimality (untruncatedHardObjective U T lam H) 0 (H * lam ^ 2 * (T : ℝ)) := by
  rw [hasBoundedSuboptimality_def]
  intro x
  rw [untruncatedHardObjective_def, untruncatedHardObjective_def, map_zero, smul_zero,
    ← mul_sub, sq]
  have hsub : zeroChainBase (d := d) T 0 -
      zeroChainBase T
        ((lam⁻¹) • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x) ≤ (T : ℝ) := by
    rw [zeroChainBase_zero_at_origin]
    have h0_le : (if 0 < T ∧ T ≤ d then -(1 / 2 : ℝ) else 0) ≤ 0 := by split_ifs <;> norm_num
    linarith [(abs_le.mp (abs_zeroChainBase_le T
      ((lam⁻¹) • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x))).1]
  exact mul_le_mul_of_nonneg_left hsub (mul_nonneg hH (mul_nonneg hlam.le hlam.le))

theorem abs_inner_gradient_untruncatedHardObjective_single_le {d : ℕ}
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (T : ℕ) {lam H : ℝ} (hlam : 0 < lam) (hH : 0 ≤ H)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    |⟪gradient (untruncatedHardObjective U T lam H) x,
      Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
        (EuclideanSpace.single k (1 : ℝ))⟫_ℝ| ≤ 10 * H * lam := by
  simp only [gradient_untruncatedHardObjective_eq U T hlam.ne' H x, inner_smul_left,
    LinearIsometryEquiv.inner_map_map,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, gradient_zeroChainBase_eq,
    zeroChainBaseGrad_apply, abs_mul, abs_of_nonneg (mul_nonneg hH hlam.le)]
  calc H * lam * |zeroChainBaseGradCoord T
        (lam⁻¹ • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x) k|
      ≤ H * lam * 10 :=
        mul_le_mul_of_nonneg_left (abs_zeroChainBaseGradCoord_le T _ k)
          (mul_nonneg hH hlam.le)
    _ = 10 * H * lam := by ring

theorem inner_gradient_untruncatedHardObjective_single_eq_zero_of_ge {d : ℕ}
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (T : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (H : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {k : Fin d} (hk : T ≤ k.val) :
    ⟪gradient (untruncatedHardObjective U T lam H) x,
      Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
        (EuclideanSpace.single k (1 : ℝ))⟫_ℝ = 0 := by
  simp only [gradient_untruncatedHardObjective_eq U T hlam H x, inner_smul_left,
    LinearIsometryEquiv.inner_map_map,
    EuclideanSpace.inner_single_right, conj_trivial, gradient_zeroChainBase_eq,
    zeroChainBaseGrad_apply, zeroChainBaseGradCoord_eq_zero_of_ge T _ hk, mul_zero]

theorem inner_gradient_untruncatedHardObjective_single_eq_zero {d : ℕ}
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    {T m : ℕ} (hm : m < T) (lam H : ℝ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ k : Fin d, m ≤ k.val →
      ⟪x, Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
        (EuclideanSpace.single k (1 : ℝ))⟫_ℝ = 0)
    (j : Fin d) (hj : m < j.val) :
    ⟪gradient (untruncatedHardObjective U T lam H) x,
      Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
        (EuclideanSpace.single j (1 : ℝ))⟫_ℝ = 0 := by
  by_cases hlam : lam = 0
  · subst hlam
    have hfun : untruncatedHardObjective U T 0 H = fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ) := by
      ext z; simp [untruncatedHardObjective_def]
    have hg0 : gradient (untruncatedHardObjective U T 0 H) x = 0 := by
      rw [hfun]
      exact gradient_eq_of_hasFDerivAt (by simpa using hasFDerivAt_const (0 : ℝ) x)
    simp [hg0]
  · rw [gradient_untruncatedHardObjective_eq U T hlam H x, inner_smul_left,
      RCLike.conj_to_real, LinearIsometryEquiv.inner_map_map]
    have hy : ∀ k : Fin d, m ≤ k.val →
        ((lam⁻¹) • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x).ofLp k = 0 := by
      intro k hk
      change lam⁻¹ *
        ((Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x).ofLp k = 0
      rw [ortho_symm_ofLp_eq_inner, hx k hk, mul_zero]
    rw [inner_gradient_zeroChainBase_single_eq_zero hm hy j hj, mul_zero]

theorem norm_gradient_untruncatedHardObjective_ge {d : ℕ}
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    {T : ℕ} (hTd : T ≤ d) {lam H : ℝ} (hlam : 0 < lam) (hH : 0 ≤ H)
    {x : EuclideanSpace ℝ (Fin d)}
    (hex : ∃ i : ℕ, ∃ hi : i < T,
      |⟪x, Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
        (EuclideanSpace.single ⟨i, Nat.lt_of_lt_of_le hi hTd⟩ (1 : ℝ))⟫_ℝ| ≤ lam / 2) :
    ((1 : ℝ) / 24) * H * lam ≤ ‖gradient (untruncatedHardObjective U T lam H) x‖ := by
  let y : EuclideanSpace ℝ (Fin d) :=
    (lam⁻¹) • (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U).symm x
  have hy_ex := scaled_ex_half_of_inner_le hTd U hlam hex
  rw [gradient_untruncatedHardObjective_eq U T hlam.ne' H x, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hH hlam.le), LinearIsometryEquiv.norm_map]
  change (1 / 24) * H * lam ≤ H * lam * ‖gradient (zeroChainBase T) y‖
  calc (1 / 24) * H * lam = H * lam * (1 / 24) := by ring
    _ ≤ H * lam * ‖gradient (zeroChainBase T) y‖ :=
        mul_le_mul_of_nonneg_left (norm_gradient_zeroChainBase_ge hTd hy_ex)
          (mul_nonneg hH hlam.le)

end HardObjective

end Papers.arxiv_2405_09742

end

end
