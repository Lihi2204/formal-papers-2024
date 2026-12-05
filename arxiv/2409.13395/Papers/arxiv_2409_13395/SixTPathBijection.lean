module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Bodart, "A virtually nilpotent
   group whose Green series is not D-finite", arXiv:2409.13395,
   https://arxiv.org/abs/2409.13395v1, DOI: https://doi.org/10.1142/S0218196726500074. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13395.Diophantine
public import Papers.arxiv_2409_13395.LowTSkeletonSeries

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bijection Between Non-Consecutive Six-`t` Walks and Lattice-Rectangle Configurations

This module formalizes Section 3.3(2) of Corentin Bodart, *A virtually nilpotent group whose
Green series is not D-finite* (`arXiv:2409.13395`), proving that at length `2 * ell + 6`, the
number of reduced closed walks over `bodartMultiset = {x, x⁻¹} + 8 • {t}` with six non-consecutive
`t`-letters equals `8 ^ 6 * sec35Weight ell`:

1. **Sign-orientation classification of non-consecutive six-`t` skeletons**: partitions
   `nonConsecSixSkeletons (2 * ell + 6)` into three disjoint subsets according to whether `a 1` and
   `a 5` have the same sign (`typeOneSkeletons`, Figure 2 Type 1) or opposite signs with
   `|a 5| < |a 1|` (`typeTwoASkeletons`, Figure 2 Type 2a) or `|a 1| < |a 5|`
   (`typeTwoBSkeletons`, Figure 2 Type 2b), with `typeTwoASkeletons` and `typeTwoBSkeletons`
   exchanged by sequence reversal.
2. **Exact cardinality in terms of `diophantineSet` (`S_k`)**: bijects `typeOneSkeletons` and
   `typeTwoASkeletons` onto four orientations (`Bool × Bool`), Diophantine quadruples
   `p ∈ diophantineSet k` (`k ≤ ell`), and horizontal starting-point offsets, obtaining
   `(nonConsecSixSkeletons (2 * ell + 6)).card = sec35Weight ell` and
   `PowerSeries.coeff (2 * ell + 6) nonConsecSixWalkSeries = (8 ^ 6 * sec35Weight ell : ℤ)`.

## Main declarations

* `Papers.arxiv_2409_13395.card_nonConsecSixSkeletons_two_mul_add_six`:
  `(nonConsecSixSkeletons (2 * ell + 6)).card = sec35Weight ell`.
* `Papers.arxiv_2409_13395.coeff_nonConsecSixWalkSeries_two_mul_add_six`:
  `PowerSeries.coeff (2 * ell + 6) nonConsecSixWalkSeries = (8 ^ 6 * sec35Weight ell : ℤ)`.

## Source correspondence

* `Source_files/sec3_proof.tex` (`\label{sec:main_proof}`):
  * Section 3.3(2), lines 64–159 and Figure 2 (`\label{fig:orientations}`): enumeration of
    `R_2` walks of length `2ℓ + 6` via two path types, four orientations, and starting-point
    counts on `S_ℓ` and `S_k` (`k < ℓ`).
-/

@[expose] public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2409_13395

/-! ### 1. Signed Magnitude Helpers and `D_8` Coordinate Sum Symmetry -/

section SignHelpers

private def sgnBool (z : ℤ) : Bool :=
  decide (0 < z)

private def sgnMul (s : Bool) (n : ℕ) : ℤ :=
  if s then (n : ℤ) else -(n : ℤ)

private lemma sgnMul_sgnBool {z : ℤ} (_hz : z ≠ 0) :
    sgnMul (sgnBool z) z.natAbs = z := by
  unfold sgnBool sgnMul
  split_ifs with h
  · simp only [decide_eq_true_eq] at h; omega
  · simp only [decide_eq_true_eq, not_lt] at h; omega

private lemma sgnBool_sgnMul (s : Bool) {n : ℕ} (hn : n ≠ 0) :
    sgnBool (sgnMul s n) = s := by
  cases s <;> simp only [sgnBool, sgnMul, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
    decide_eq_false_iff_not] <;> omega

@[simp]
private lemma natAbs_sgnMul (s : Bool) (n : ℕ) :
    (sgnMul s n).natAbs = n := by
  cases s <;> simp [sgnMul]

private lemma sgnMul_not (s : Bool) (n : ℕ) :
    sgnMul (!s) n = -sgnMul s n := by
  cases s <;> simp [sgnMul]

private lemma sgnMul_mul_sgnMul (s₁ s₂ : Bool) (n₁ n₂ : ℕ) :
    sgnMul s₁ n₁ * sgnMul s₂ n₂ = sgnMul (s₁ == s₂) (n₁ * n₂) := by
  cases s₁ <;> cases s₂ <;> simp [sgnMul]

private lemma sgnMul_inj (s : Bool) {n₁ n₂ : ℕ} (h : sgnMul s n₁ = sgnMul s n₂) :
    n₁ = n₂ := by
  have := congrArg Int.natAbs h
  simpa using this

private lemma sum_diophantineSet_second_eq_first (n : ℕ) :
    ∑ p ∈ diophantineSet n, p.2.1 = ∑ p ∈ diophantineSet n, p.1 := by
  refine Finset.sum_bij (fun p _ ↦ (p.2.1, p.1, p.2.2.2, p.2.2.1)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_diophantineSet_iff] at hp ⊢
    exact ⟨hp.2.1, hp.1, hp.2.2.2.1, hp.2.2.1, by dsimp only; linarith [hp.2.2.2.2.1],
      by dsimp only; linarith [hp.2.2.2.2.2, mul_comm p.1 p.2.1, mul_comm p.2.2.1 p.2.2.2]⟩
  · intro p₁ _ p₂ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext heq.2.1 (Prod.ext heq.1 (Prod.ext heq.2.2.2 heq.2.2.1))
  · intro q hq
    rw [mem_diophantineSet_iff] at hq
    refine ⟨(q.2.1, q.1, q.2.2.2, q.2.2.1), mem_diophantineSet_iff.mpr
      ⟨hq.2.1, hq.1, hq.2.2.2.1, hq.2.2.1, by dsimp only; linarith [hq.2.2.2.2.1],
        by dsimp only; linarith [hq.2.2.2.2.2, mul_comm q.1 q.2.1, mul_comm q.2.2.1 q.2.2.2]⟩, rfl⟩
  · intro _ _; rfl

private lemma sum_diophantineSet_fourth_eq_third (n : ℕ) :
    ∑ p ∈ diophantineSet n, p.2.2.2 = ∑ p ∈ diophantineSet n, p.2.2.1 := by
  refine Finset.sum_bij (fun p _ ↦ (p.2.1, p.1, p.2.2.2, p.2.2.1)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_diophantineSet_iff] at hp ⊢
    exact ⟨hp.2.1, hp.1, hp.2.2.2.1, hp.2.2.1, by dsimp only; linarith [hp.2.2.2.2.1],
      by dsimp only; linarith [hp.2.2.2.2.2, mul_comm p.1 p.2.1, mul_comm p.2.2.1 p.2.2.2]⟩
  · intro p₁ _ p₂ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext heq.2.1 (Prod.ext heq.1 (Prod.ext heq.2.2.2 heq.2.2.1))
  · intro q hq
    rw [mem_diophantineSet_iff] at hq
    refine ⟨(q.2.1, q.1, q.2.2.2, q.2.2.1), mem_diophantineSet_iff.mpr
      ⟨hq.2.1, hq.1, hq.2.2.2.1, hq.2.2.1, by dsimp only; linarith [hq.2.2.2.2.1],
        by dsimp only; linarith [hq.2.2.2.2.2, mul_comm q.1 q.2.1, mul_comm q.2.2.1 q.2.2.2]⟩, rfl⟩
  · intro _ _; rfl

private lemma sum_diophantineSet_third_eq_first (n : ℕ) :
    ∑ p ∈ diophantineSet n, p.2.2.1 = ∑ p ∈ diophantineSet n, p.1 := by
  refine Finset.sum_bij (fun p _ ↦ (p.2.2.1, p.2.2.2, p.1, p.2.1)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_diophantineSet_iff] at hp ⊢
    exact ⟨hp.2.2.1, hp.2.2.2.1, hp.1, hp.2.1, by dsimp only; linarith [hp.2.2.2.2.1],
      by dsimp only; linarith [hp.2.2.2.2.2]⟩
  · intro p₁ _ p₂ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext heq.2.2.1 (Prod.ext heq.2.2.2 (Prod.ext heq.1 heq.2.1))
  · intro q hq
    rw [mem_diophantineSet_iff] at hq
    refine ⟨(q.2.2.1, q.2.2.2, q.1, q.2.1), mem_diophantineSet_iff.mpr
      ⟨hq.2.2.1, hq.2.2.2.1, hq.1, hq.2.1, by dsimp only; linarith [hq.2.2.2.2.1],
        by dsimp only; linarith [hq.2.2.2.2.2]⟩, rfl⟩
  · intro _ _; rfl

end SignHelpers

/-! ### 2. Three-Way Decomposition and Bijection onto Diophantine Rectangles -/

section SixTBijection

private noncomputable def typeOneSkeletons (ell : ℕ) : Finset (Fin 7 → ℤ) :=
  (nonConsecSixSkeletons (2 * ell + 6)).filter fun a ↦ sgnBool (a 1) = sgnBool (a 5)

private noncomputable def typeTwoASkeletons (ell : ℕ) : Finset (Fin 7 → ℤ) :=
  (nonConsecSixSkeletons (2 * ell + 6)).filter fun a ↦
    sgnBool (a 1) ≠ sgnBool (a 5) ∧ (a 5).natAbs < (a 1).natAbs

private noncomputable def typeTwoBSkeletons (ell : ℕ) : Finset (Fin 7 → ℤ) :=
  (nonConsecSixSkeletons (2 * ell + 6)).filter fun a ↦
    sgnBool (a 1) ≠ sgnBool (a 5) ∧ (a 1).natAbs < (a 5).natAbs

private lemma card_nonConsecSixSkeletons_split (ell : ℕ) :
    (nonConsecSixSkeletons (2 * ell + 6)).card =
      (typeOneSkeletons ell).card + (typeTwoASkeletons ell).card +
        (typeTwoBSkeletons ell).card := by
  classical
  have h1 := (Finset.card_filter_add_card_filter_not
    (s := nonConsecSixSkeletons (2 * ell + 6))
    (fun a ↦ sgnBool (a 1) = sgnBool (a 5))).symm
  have h2 := (Finset.card_filter_add_card_filter_not
    (s := (nonConsecSixSkeletons (2 * ell + 6)).filter
      (fun a ↦ ¬ sgnBool (a 1) = sgnBool (a 5)))
    (fun a ↦ (a 5).natAbs < (a 1).natAbs)).symm
  have hfilter1 : ((nonConsecSixSkeletons (2 * ell + 6)).filter
      (fun a ↦ ¬ sgnBool (a 1) = sgnBool (a 5))).filter (fun a ↦ (a 5).natAbs < (a 1).natAbs) =
      typeTwoASkeletons ell := by
    ext a
    simp only [typeTwoASkeletons, Finset.mem_filter, and_assoc]
  have hfilter2 : ((nonConsecSixSkeletons (2 * ell + 6)).filter
      (fun a ↦ ¬ sgnBool (a 1) = sgnBool (a 5))).filter (fun a ↦ ¬ (a 5).natAbs < (a 1).natAbs) =
      typeTwoBSkeletons ell := by
    ext a
    simp only [typeTwoBSkeletons, Finset.mem_filter, and_assoc, and_congr_right_iff]
    intro ha hsgn
    have ha_mem := mem_nonConsecSixSkeletons.mp ha
    have hne_abs : (a 1).natAbs ≠ (a 5).natAbs := by
      intro habs
      have h15 : a 1 + a 5 = 0 := by
        rw [← sgnMul_sgnBool ha_mem.2.2.2.2.1, ← sgnMul_sgnBool ha_mem.2.2.2.2.2.2.2.2, habs]
        cases h1b : sgnBool (a 1) <;> cases h5b : sgnBool (a 5) <;> simp_all [sgnMul]
      exact ha_mem.2.2.2.2.2.2.1 (by omega)
    omega
  rw [hfilter1, hfilter2] at h2
  change (nonConsecSixSkeletons (2 * ell + 6)).card = (typeOneSkeletons ell).card + _ at h1
  omega

private lemma card_typeTwoBSkeletons_eq_typeTwoASkeletons (ell : ℕ) :
    (typeTwoBSkeletons ell).card = (typeTwoASkeletons ell).card := by
  let rev7 : (Fin 7 → ℤ) → (Fin 7 → ℤ) := fun a ↦ ![a 6, a 5, a 4, a 3, a 2, a 1, a 0]
  have hrev_mem : ∀ a ∈ typeTwoBSkeletons ell, rev7 a ∈ typeTwoASkeletons ell := by
    intro a ha
    rw [typeTwoBSkeletons, Finset.mem_filter, mem_nonConsecSixSkeletons, Fin.sum_univ_seven] at ha
    rw [typeTwoASkeletons, Finset.mem_filter, mem_nonConsecSixSkeletons, Fin.sum_univ_seven]
    change (6 + ((a 6).natAbs + (a 5).natAbs + (a 4).natAbs + (a 3).natAbs +
        (a 2).natAbs + (a 1).natAbs + (a 0).natAbs) = 2 * ell + 6 ∧
      a 6 + a 4 + a 2 + a 0 = 0 ∧ a 5 + a 3 + a 1 = 0 ∧ a 5 * a 4 = a 2 * a 1 ∧
      a 5 ≠ 0 ∧ a 4 ≠ 0 ∧ a 3 ≠ 0 ∧ a 2 ≠ 0 ∧ a 1 ≠ 0) ∧
      sgnBool (a 5) ≠ sgnBool (a 1) ∧ (a 1).natAbs < (a 5).natAbs
    exact ⟨⟨by omega, by omega, by omega, by linear_combination -ha.1.2.2.2.1,
      ha.1.2.2.2.2.2.2.2.2, ha.1.2.2.2.2.2.2.2.1, ha.1.2.2.2.2.2.2.1,
      ha.1.2.2.2.2.2.1, ha.1.2.2.2.2.1⟩, ha.2.1.symm, ha.2.2⟩
  refine Finset.card_bij (fun a _ ↦ rev7 a) hrev_mem ?_ ?_
  · intro a₁ _ a₂ _ heq
    funext i; fin_cases i
    · exact congrFun heq 6
    · exact congrFun heq 5
    · exact congrFun heq 4
    · exact congrFun heq 3
    · exact congrFun heq 2
    · exact congrFun heq 1
    · exact congrFun heq 0
  · intro b hb
    refine ⟨rev7 b, ?_, ?_⟩
    · rw [typeTwoASkeletons, Finset.mem_filter, mem_nonConsecSixSkeletons, Fin.sum_univ_seven] at hb
      rw [typeTwoBSkeletons, Finset.mem_filter, mem_nonConsecSixSkeletons, Fin.sum_univ_seven]
      change (6 + ((b 6).natAbs + (b 5).natAbs + (b 4).natAbs + (b 3).natAbs +
          (b 2).natAbs + (b 1).natAbs + (b 0).natAbs) = 2 * ell + 6 ∧
        b 6 + b 4 + b 2 + b 0 = 0 ∧ b 5 + b 3 + b 1 = 0 ∧ b 5 * b 4 = b 2 * b 1 ∧
        b 5 ≠ 0 ∧ b 4 ≠ 0 ∧ b 3 ≠ 0 ∧ b 2 ≠ 0 ∧ b 1 ≠ 0) ∧
        sgnBool (b 5) ≠ sgnBool (b 1) ∧ (b 5).natAbs < (b 1).natAbs
      exact ⟨⟨by omega, by omega, by omega, by linear_combination -hb.1.2.2.2.1,
        hb.1.2.2.2.2.2.2.2.2, hb.1.2.2.2.2.2.2.2.1, hb.1.2.2.2.2.2.2.1,
        hb.1.2.2.2.2.2.1, hb.1.2.2.2.2.1⟩, hb.2.1.symm, hb.2.2⟩
    · funext i; fin_cases i <;> rfl

/-- Canonical geometric parameter type for Type 1 six-`t` walks (`(s₁, s₂)` orientation, plus
either `p ∈ S_ell` with horizontal start `r < B + D + 1`, or `k < ell`, `p ∈ S_k`, and tail
direction `dir : Bool`). -/
private abbrev TypeOneParam (ell : ℕ) :=
  (Bool × Bool) ×
    ((Σ p : { p : ℕ × ℕ × ℕ × ℕ // p ∈ diophantineSet ell }, Fin (p.1.2.1 + p.1.2.2.2 + 1)) ⊕
     (Σ k : Fin ell, { p : ℕ × ℕ × ℕ × ℕ // p ∈ diophantineSet k.1 } × Bool))

private def decodeTypeOne (ell : ℕ) (param : TypeOneParam ell) : Fin 7 → ℤ :=
  let s₁ := param.1.1
  let s₂ := param.1.2
  match param.2 with
  | Sum.inl ⟨⟨(A, B, C, D), _⟩, r⟩ =>
    ![sgnMul (!s₂) r.1, sgnMul s₁ A, sgnMul s₂ B, sgnMul (!s₁) (A + C),
      sgnMul s₂ D, sgnMul s₁ C, sgnMul (!s₂) (B + D - r.1)]
  | Sum.inr ⟨k, ⟨(A, B, C, D), _⟩, true⟩ =>
    ![sgnMul s₂ (ell - k.1), sgnMul s₁ A, sgnMul s₂ B, sgnMul (!s₁) (A + C),
      sgnMul s₂ D, sgnMul s₁ C, sgnMul (!s₂) (B + D + (ell - k.1))]
  | Sum.inr ⟨k, ⟨(A, B, C, D), _⟩, false⟩ =>
    ![sgnMul (!s₂) (B + D + (ell - k.1)), sgnMul s₁ A, sgnMul s₂ B, sgnMul (!s₁) (A + C),
      sgnMul s₂ D, sgnMul s₁ C, sgnMul s₂ (ell - k.1)]

private lemma decodeTypeOne_mem (ell : ℕ) (param : TypeOneParam ell) :
    decodeTypeOne ell param ∈ typeOneSkeletons ell := by
  rcases param with ⟨⟨s₁, s₂⟩, ⟨⟨⟨A, B, C, D⟩, hp⟩, r⟩ | ⟨k, ⟨⟨A, B, C, D⟩, hp⟩, dir⟩⟩
  · rw [mem_diophantineSet_iff] at hp; dsimp only at hp
    rw [typeOneSkeletons, Finset.mem_filter, mem_nonConsecSixSkeletons, Fin.sum_univ_seven]
    change (6 + ((sgnMul (!s₂) r.1).natAbs + (sgnMul s₁ A).natAbs + (sgnMul s₂ B).natAbs +
        (sgnMul (!s₁) (A + C)).natAbs + (sgnMul s₂ D).natAbs + (sgnMul s₁ C).natAbs +
        (sgnMul (!s₂) (B + D - r.1)).natAbs) = 2 * ell + 6 ∧
      sgnMul (!s₂) r.1 + sgnMul s₂ B + sgnMul s₂ D + sgnMul (!s₂) (B + D - r.1) = 0 ∧
      sgnMul s₁ A + sgnMul (!s₁) (A + C) + sgnMul s₁ C = 0 ∧
      sgnMul s₁ A * sgnMul s₂ B = sgnMul s₂ D * sgnMul s₁ C ∧
      sgnMul s₁ A ≠ 0 ∧ sgnMul s₂ B ≠ 0 ∧ sgnMul (!s₁) (A + C) ≠ 0 ∧
      sgnMul s₂ D ≠ 0 ∧ sgnMul s₁ C ≠ 0) ∧
      sgnBool (sgnMul s₁ A) = sgnBool (sgnMul s₁ C)
    simp only [natAbs_sgnMul]
    have hr : r.1 < B + D + 1 := r.isLt
    have h06 : sgnMul (!s₂) r.1 + sgnMul (!s₂) (B + D - r.1) = sgnMul (!s₂) (B + D) := by
      cases s₂ <;>
        simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, sgnMul, ↓reduceIte] <;>
        omega
    have h24 : sgnMul s₂ B + sgnMul s₂ D = sgnMul s₂ (B + D) := by
      cases s₂ <;> simp only [sgnMul, ↓reduceIte] <;> push_cast <;> ring
    have h15 : sgnMul s₁ A + sgnMul s₁ C = sgnMul s₁ (A + C) := by
      cases s₁ <;> simp only [sgnMul, ↓reduceIte] <;> push_cast <;> ring
    have hhyp : sgnMul s₁ A * sgnMul s₂ B = sgnMul s₂ D * sgnMul s₁ C := by
      rw [sgnMul_mul_sgnMul, sgnMul_mul_sgnMul, Bool.beq_comm, hp.2.2.2.2.2, mul_comm C D]
    refine ⟨⟨by omega, by linear_combination h06 + h24 + sgnMul_not s₂ (B + D), ?_, hhyp,
        fun h ↦ by
          have := congrArg Int.natAbs h; simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega,
        fun h ↦ by
          have := congrArg Int.natAbs h; simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega,
        fun h ↦ by
          have := congrArg Int.natAbs h; simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega,
        fun h ↦ by
          have := congrArg Int.natAbs h; simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega,
        fun h ↦ by
          have := congrArg Int.natAbs h; simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega⟩,
      ?_⟩
    · rw [add_right_comm, h15, sgnMul_not, add_neg_cancel]
    · rw [sgnBool_sgnMul s₁ (by omega), sgnBool_sgnMul s₁ (by omega)]
  · rw [mem_diophantineSet_iff] at hp; dsimp only at hp
    rw [typeOneSkeletons, Finset.mem_filter, mem_nonConsecSixSkeletons, Fin.sum_univ_seven]
    have hk : k.1 < ell := k.isLt
    cases dir
    · change (6 + ((sgnMul (!s₂) (B + D + (ell - k.1))).natAbs + (sgnMul s₁ A).natAbs +
          (sgnMul s₂ B).natAbs + (sgnMul (!s₁) (A + C)).natAbs + (sgnMul s₂ D).natAbs +
          (sgnMul s₁ C).natAbs + (sgnMul s₂ (ell - k.1)).natAbs) = 2 * ell + 6 ∧
        sgnMul (!s₂) (B + D + (ell - k.1)) + sgnMul s₂ B + sgnMul s₂ D +
          sgnMul s₂ (ell - k.1) = 0 ∧
        sgnMul s₁ A + sgnMul (!s₁) (A + C) + sgnMul s₁ C = 0 ∧
        sgnMul s₁ A * sgnMul s₂ B = sgnMul s₂ D * sgnMul s₁ C ∧
        sgnMul s₁ A ≠ 0 ∧ sgnMul s₂ B ≠ 0 ∧ sgnMul (!s₁) (A + C) ≠ 0 ∧
        sgnMul s₂ D ≠ 0 ∧ sgnMul s₁ C ≠ 0) ∧
        sgnBool (sgnMul s₁ A) = sgnBool (sgnMul s₁ C)
      simp only [natAbs_sgnMul]
      have h06 : sgnMul (!s₂) (B + D + (ell - k.1)) + sgnMul s₂ (ell - k.1) =
          sgnMul (!s₂) (B + D) := by
        cases s₂ <;> simp only [Bool.not_true, Bool.not_false, sgnMul, ↓reduceIte] <;> push_cast <;>
          ring
      have h24 : sgnMul s₂ B + sgnMul s₂ D = sgnMul s₂ (B + D) := by
        cases s₂ <;> simp only [sgnMul, ↓reduceIte] <;> push_cast <;> ring
      have h15 : sgnMul s₁ A + sgnMul s₁ C = sgnMul s₁ (A + C) := by
        cases s₁ <;> simp only [sgnMul, ↓reduceIte] <;> push_cast <;> ring
      have hhyp : sgnMul s₁ A * sgnMul s₂ B = sgnMul s₂ D * sgnMul s₁ C := by
        rw [sgnMul_mul_sgnMul, sgnMul_mul_sgnMul, Bool.beq_comm, hp.2.2.2.2.2, mul_comm C D]
      refine ⟨⟨by omega, by linear_combination h06 + h24 + sgnMul_not s₂ (B + D), ?_, hhyp,
          fun h ↦ by
            have := congrArg Int.natAbs h
            simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega,
          fun h ↦ by
            have := congrArg Int.natAbs h
            simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega,
          fun h ↦ by
            have := congrArg Int.natAbs h
            simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega,
          fun h ↦ by
            have := congrArg Int.natAbs h
            simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega,
          fun h ↦ by
            have := congrArg Int.natAbs h
            simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega⟩,
        ?_⟩
      · rw [add_right_comm, h15, sgnMul_not, add_neg_cancel]
      · rw [sgnBool_sgnMul s₁ (by omega), sgnBool_sgnMul s₁ (by omega)]
    · change (6 + ((sgnMul s₂ (ell - k.1)).natAbs + (sgnMul s₁ A).natAbs +
          (sgnMul s₂ B).natAbs + (sgnMul (!s₁) (A + C)).natAbs + (sgnMul s₂ D).natAbs +
          (sgnMul s₁ C).natAbs +
          (sgnMul (!s₂) (B + D + (ell - k.1))).natAbs) = 2 * ell + 6 ∧
        sgnMul s₂ (ell - k.1) + sgnMul s₂ B + sgnMul s₂ D +
          sgnMul (!s₂) (B + D + (ell - k.1)) = 0 ∧
        sgnMul s₁ A + sgnMul (!s₁) (A + C) + sgnMul s₁ C = 0 ∧
        sgnMul s₁ A * sgnMul s₂ B = sgnMul s₂ D * sgnMul s₁ C ∧
        sgnMul s₁ A ≠ 0 ∧ sgnMul s₂ B ≠ 0 ∧ sgnMul (!s₁) (A + C) ≠ 0 ∧
        sgnMul s₂ D ≠ 0 ∧ sgnMul s₁ C ≠ 0) ∧
        sgnBool (sgnMul s₁ A) = sgnBool (sgnMul s₁ C)
      simp only [natAbs_sgnMul]
      have h06 : sgnMul s₂ (ell - k.1) + sgnMul (!s₂) (B + D + (ell - k.1)) =
          sgnMul (!s₂) (B + D) := by
        cases s₂ <;> simp only [Bool.not_true, Bool.not_false, sgnMul, ↓reduceIte] <;> push_cast <;>
          ring
      have h24 : sgnMul s₂ B + sgnMul s₂ D = sgnMul s₂ (B + D) := by
        cases s₂ <;> simp only [sgnMul, ↓reduceIte] <;> push_cast <;> ring
      have h15 : sgnMul s₁ A + sgnMul s₁ C = sgnMul s₁ (A + C) := by
        cases s₁ <;> simp only [sgnMul, ↓reduceIte] <;> push_cast <;> ring
      have hhyp : sgnMul s₁ A * sgnMul s₂ B = sgnMul s₂ D * sgnMul s₁ C := by
        rw [sgnMul_mul_sgnMul, sgnMul_mul_sgnMul, Bool.beq_comm, hp.2.2.2.2.2, mul_comm C D]
      refine ⟨⟨by omega, by linear_combination h06 + h24 + sgnMul_not s₂ (B + D), ?_, hhyp,
          fun h ↦ by
            have := congrArg Int.natAbs h
            simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega,
          fun h ↦ by
            have := congrArg Int.natAbs h
            simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega,
          fun h ↦ by
            have := congrArg Int.natAbs h
            simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega,
          fun h ↦ by
            have := congrArg Int.natAbs h
            simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega,
          fun h ↦ by
            have := congrArg Int.natAbs h
            simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega⟩,
        ?_⟩
      · rw [add_right_comm, h15, sgnMul_not, add_neg_cancel]
      · rw [sgnBool_sgnMul s₁ (by omega), sgnBool_sgnMul s₁ (by omega)]

private lemma decodeTypeOne_injective (ell : ℕ) :
    Function.Injective (decodeTypeOne ell) := by
  intro p₁ p₂ heq
  rcases p₁ with ⟨⟨s₁, s₂⟩, ⟨⟨⟨A₁, B₁, C₁, D₁⟩, hp₁⟩, r₁⟩ | ⟨k₁, ⟨⟨A₁, B₁, C₁, D₁⟩, hp₁⟩, d₁⟩⟩ <;>
    rcases p₂ with ⟨⟨t₁, t₂⟩, ⟨⟨⟨A₂, B₂, C₂, D₂⟩, hp₂⟩, r₂⟩ | ⟨k₂, ⟨⟨A₂, B₂, C₂, D₂⟩, hp₂⟩, d₂⟩⟩
  · rw [mem_diophantineSet_iff] at hp₁ hp₂; dsimp only at hp₁ hp₂
    have h1 := congrFun heq 1
    have h2 := congrFun heq 2
    have h4 := congrFun heq 4
    have h5 := congrFun heq 5
    have h0 := congrFun heq 0
    change sgnMul s₁ A₁ = sgnMul t₁ A₂ at h1
    change sgnMul s₂ B₁ = sgnMul t₂ B₂ at h2
    change sgnMul s₂ D₁ = sgnMul t₂ D₂ at h4
    change sgnMul s₁ C₁ = sgnMul t₁ C₂ at h5
    change sgnMul (!s₂) r₁.1 = sgnMul (!t₂) r₂.1 at h0
    have hs₁ : s₁ = t₁ := by
      have := congrArg sgnBool h1
      rwa [sgnBool_sgnMul s₁ (by omega), sgnBool_sgnMul t₁ (by omega)] at this
    have hs₂ : s₂ = t₂ := by
      have := congrArg sgnBool h2
      rwa [sgnBool_sgnMul s₂ (by omega), sgnBool_sgnMul t₂ (by omega)] at this
    subst hs₁; subst hs₂
    have hA : A₁ = A₂ := sgnMul_inj s₁ h1
    have hB : B₁ = B₂ := sgnMul_inj s₂ h2
    have hC : C₁ = C₂ := sgnMul_inj s₁ h5
    have hD : D₁ = D₂ := sgnMul_inj s₂ h4
    subst hA; subst hB; subst hC; subst hD
    have hr : r₁ = r₂ := Fin.ext (sgnMul_inj (!s₂) h0)
    subst hr; rfl
  · rw [mem_diophantineSet_iff] at hp₁ hp₂; dsimp only at hp₁ hp₂
    have h1 := congrFun heq 1
    have h2 := congrFun heq 2
    have h4 := congrFun heq 4
    have h0 := congrFun heq 0
    have h6 := congrFun heq 6
    cases d₂
    · change sgnMul s₁ A₁ = sgnMul t₁ A₂ at h1
      change sgnMul s₂ B₁ = sgnMul t₂ B₂ at h2
      change sgnMul s₂ D₁ = sgnMul t₂ D₂ at h4
      change sgnMul (!s₂) r₁.1 = sgnMul (!t₂) (B₂ + D₂ + (ell - k₂.1)) at h0
      have hs₁ : s₁ = t₁ := by
        have := congrArg sgnBool h1
        rwa [sgnBool_sgnMul s₁ (by omega), sgnBool_sgnMul t₁ (by omega)] at this
      have hs₂ : s₂ = t₂ := by
        have := congrArg sgnBool h2
        rwa [sgnBool_sgnMul s₂ (by omega), sgnBool_sgnMul t₂ (by omega)] at this
      subst hs₁; subst hs₂
      have hB : B₁ = B₂ := sgnMul_inj s₂ h2
      have hD : D₁ = D₂ := sgnMul_inj s₂ h4
      have h0' := sgnMul_inj (!s₂) h0
      have hr₁ : r₁.1 < B₁ + D₁ + 1 := r₁.isLt
      have hk₂ : k₂.1 < ell := k₂.isLt
      omega
    · change sgnMul s₁ A₁ = sgnMul t₁ A₂ at h1
      change sgnMul s₂ B₁ = sgnMul t₂ B₂ at h2
      change sgnMul s₂ D₁ = sgnMul t₂ D₂ at h4
      change sgnMul (!s₂) (B₁ + D₁ - r₁.1) = sgnMul (!t₂) (B₂ + D₂ + (ell - k₂.1)) at h6
      have hs₁ : s₁ = t₁ := by
        have := congrArg sgnBool h1
        rwa [sgnBool_sgnMul s₁ (by omega), sgnBool_sgnMul t₁ (by omega)] at this
      have hs₂ : s₂ = t₂ := by
        have := congrArg sgnBool h2
        rwa [sgnBool_sgnMul s₂ (by omega), sgnBool_sgnMul t₂ (by omega)] at this
      subst hs₁; subst hs₂
      have hB : B₁ = B₂ := sgnMul_inj s₂ h2
      have hD : D₁ = D₂ := sgnMul_inj s₂ h4
      have h6' := sgnMul_inj (!s₂) h6
      have hr₁ : r₁.1 < B₁ + D₁ + 1 := r₁.isLt
      have hk₂ : k₂.1 < ell := k₂.isLt
      omega
  · rw [mem_diophantineSet_iff] at hp₁ hp₂; dsimp only at hp₁ hp₂
    have h1 := congrFun heq 1
    have h2 := congrFun heq 2
    have h4 := congrFun heq 4
    have h0 := congrFun heq 0
    have h6 := congrFun heq 6
    cases d₁
    · change sgnMul s₁ A₁ = sgnMul t₁ A₂ at h1
      change sgnMul s₂ B₁ = sgnMul t₂ B₂ at h2
      change sgnMul s₂ D₁ = sgnMul t₂ D₂ at h4
      change sgnMul (!s₂) (B₁ + D₁ + (ell - k₁.1)) = sgnMul (!t₂) r₂.1 at h0
      have hs₁ : s₁ = t₁ := by
        have := congrArg sgnBool h1
        rwa [sgnBool_sgnMul s₁ (by omega), sgnBool_sgnMul t₁ (by omega)] at this
      have hs₂ : s₂ = t₂ := by
        have := congrArg sgnBool h2
        rwa [sgnBool_sgnMul s₂ (by omega), sgnBool_sgnMul t₂ (by omega)] at this
      subst hs₁; subst hs₂
      have hB : B₁ = B₂ := sgnMul_inj s₂ h2
      have hD : D₁ = D₂ := sgnMul_inj s₂ h4
      have h0' := sgnMul_inj (!s₂) h0
      have hr₂ : r₂.1 < B₂ + D₂ + 1 := r₂.isLt
      have hk₁ : k₁.1 < ell := k₁.isLt
      omega
    · change sgnMul s₁ A₁ = sgnMul t₁ A₂ at h1
      change sgnMul s₂ B₁ = sgnMul t₂ B₂ at h2
      change sgnMul s₂ D₁ = sgnMul t₂ D₂ at h4
      change sgnMul (!s₂) (B₁ + D₁ + (ell - k₁.1)) = sgnMul (!t₂) (B₂ + D₂ - r₂.1) at h6
      have hs₁ : s₁ = t₁ := by
        have := congrArg sgnBool h1
        rwa [sgnBool_sgnMul s₁ (by omega), sgnBool_sgnMul t₁ (by omega)] at this
      have hs₂ : s₂ = t₂ := by
        have := congrArg sgnBool h2
        rwa [sgnBool_sgnMul s₂ (by omega), sgnBool_sgnMul t₂ (by omega)] at this
      subst hs₁; subst hs₂
      have hB : B₁ = B₂ := sgnMul_inj s₂ h2
      have hD : D₁ = D₂ := sgnMul_inj s₂ h4
      have h6' := sgnMul_inj (!s₂) h6
      have hr₂ : r₂.1 < B₂ + D₂ + 1 := r₂.isLt
      have hk₁ : k₁.1 < ell := k₁.isLt
      omega
  · rw [mem_diophantineSet_iff] at hp₁ hp₂; dsimp only at hp₁ hp₂
    have h1 := congrFun heq 1
    have h2 := congrFun heq 2
    have h4 := congrFun heq 4
    have h5 := congrFun heq 5
    have h0 := congrFun heq 0
    have h6 := congrFun heq 6
    cases d₁ <;> cases d₂
    · change sgnMul s₁ A₁ = sgnMul t₁ A₂ at h1
      change sgnMul s₂ B₁ = sgnMul t₂ B₂ at h2
      change sgnMul s₂ D₁ = sgnMul t₂ D₂ at h4
      change sgnMul s₁ C₁ = sgnMul t₁ C₂ at h5
      change sgnMul s₂ (ell - k₁.1) = sgnMul t₂ (ell - k₂.1) at h6
      have hs₁ : s₁ = t₁ := by
        have := congrArg sgnBool h1
        rwa [sgnBool_sgnMul s₁ (by omega), sgnBool_sgnMul t₁ (by omega)] at this
      have hs₂ : s₂ = t₂ := by
        have := congrArg sgnBool h2
        rwa [sgnBool_sgnMul s₂ (by omega), sgnBool_sgnMul t₂ (by omega)] at this
      subst hs₁; subst hs₂
      have hA : A₁ = A₂ := sgnMul_inj s₁ h1
      have hB : B₁ = B₂ := sgnMul_inj s₂ h2
      have hC : C₁ = C₂ := sgnMul_inj s₁ h5
      have hD : D₁ = D₂ := sgnMul_inj s₂ h4
      have h6' := sgnMul_inj s₂ h6
      have hk : k₁ = k₂ := Fin.ext (by omega)
      subst hA; subst hB; subst hC; subst hD; subst hk; rfl
    · change sgnMul s₁ A₁ = sgnMul t₁ A₂ at h1
      change sgnMul s₂ B₁ = sgnMul t₂ B₂ at h2
      change sgnMul (!s₂) (B₁ + D₁ + (ell - k₁.1)) = sgnMul t₂ (ell - k₂.1) at h0
      have hs₁ : s₁ = t₁ := by
        have := congrArg sgnBool h1
        rwa [sgnBool_sgnMul s₁ (by omega), sgnBool_sgnMul t₁ (by omega)] at this
      have hs₂ : s₂ = t₂ := by
        have := congrArg sgnBool h2
        rwa [sgnBool_sgnMul s₂ (by omega), sgnBool_sgnMul t₂ (by omega)] at this
      subst hs₁; subst hs₂
      have h0s := congrArg sgnBool h0
      rw [sgnBool_sgnMul (!s₂) (by omega), sgnBool_sgnMul s₂ (by omega)] at h0s
      cases s₂ <;> simp at h0s
    · change sgnMul s₁ A₁ = sgnMul t₁ A₂ at h1
      change sgnMul s₂ B₁ = sgnMul t₂ B₂ at h2
      change sgnMul s₂ (ell - k₁.1) = sgnMul (!t₂) (B₂ + D₂ + (ell - k₂.1)) at h0
      have hs₁ : s₁ = t₁ := by
        have := congrArg sgnBool h1
        rwa [sgnBool_sgnMul s₁ (by omega), sgnBool_sgnMul t₁ (by omega)] at this
      have hs₂ : s₂ = t₂ := by
        have := congrArg sgnBool h2
        rwa [sgnBool_sgnMul s₂ (by omega), sgnBool_sgnMul t₂ (by omega)] at this
      subst hs₁; subst hs₂
      have h0s := congrArg sgnBool h0
      rw [sgnBool_sgnMul s₂ (by omega), sgnBool_sgnMul (!s₂) (by omega)] at h0s
      cases s₂ <;> simp at h0s
    · change sgnMul s₁ A₁ = sgnMul t₁ A₂ at h1
      change sgnMul s₂ B₁ = sgnMul t₂ B₂ at h2
      change sgnMul s₂ D₁ = sgnMul t₂ D₂ at h4
      change sgnMul s₁ C₁ = sgnMul t₁ C₂ at h5
      change sgnMul s₂ (ell - k₁.1) = sgnMul t₂ (ell - k₂.1) at h0
      have hs₁ : s₁ = t₁ := by
        have := congrArg sgnBool h1
        rwa [sgnBool_sgnMul s₁ (by omega), sgnBool_sgnMul t₁ (by omega)] at this
      have hs₂ : s₂ = t₂ := by
        have := congrArg sgnBool h2
        rwa [sgnBool_sgnMul s₂ (by omega), sgnBool_sgnMul t₂ (by omega)] at this
      subst hs₁; subst hs₂
      have hA : A₁ = A₂ := sgnMul_inj s₁ h1
      have hB : B₁ = B₂ := sgnMul_inj s₂ h2
      have hC : C₁ = C₂ := sgnMul_inj s₁ h5
      have hD : D₁ = D₂ := sgnMul_inj s₂ h4
      have h0' := sgnMul_inj s₂ h0
      have hk : k₁ = k₂ := Fin.ext (by omega)
      subst hA; subst hB; subst hC; subst hD; subst hk; rfl

private lemma funext_seven {f g : Fin 7 → ℤ}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3)
    (h4 : f 4 = g 4) (h5 : f 5 = g 5) (h6 : f 6 = g 6) : f = g := by
  funext i
  fin_cases i <;> assumption

private lemma boundary_offsets_lo {u : ℤ} {B d : ℕ}
    (hsum : u.natAbs + ((B : ℤ) - u).natAbs = B + 2 * d) (hu : u < 0) :
    (d : ℤ) = -u ∧ (B : ℤ) + (d : ℤ) = (B : ℤ) - u := by
  omega

private lemma boundary_offsets_hi {u : ℤ} {B d : ℕ}
    (hsum : u.natAbs + ((B : ℤ) - u).natAbs = B + 2 * d) (hu : (B : ℤ) < u) :
    (B : ℤ) + (d : ℤ) = u ∧ (d : ℤ) = u - (B : ℤ) := by
  omega

private lemma boundary_offsets_mid {u : ℤ} {B d : ℕ}
    (hsum : u.natAbs + ((B : ℤ) - u).natAbs = B + 2 * d) (hlo : ¬ u < 0) (hhi : ¬ (B : ℤ) < u) :
    d = 0 ∧ u.toNat < B + 1 ∧ (u.toNat : ℤ) = u ∧ ((B - u.toNat : ℕ) : ℤ) = (B : ℤ) - u := by
  omega

private lemma decodeTypeOne_surjective (ell : ℕ) :
    ∀ a ∈ typeOneSkeletons ell, ∃ param : TypeOneParam ell, decodeTypeOne ell param = a := by
  intro a ha
  rw [typeOneSkeletons, Finset.mem_filter, mem_nonConsecSixSkeletons, Fin.sum_univ_seven] at ha
  obtain ⟨⟨hlen, hx, hy, hhyp, ha1, ha2, ha3, ha4, ha5⟩, hs15⟩ := ha
  generalize hs₁ : sgnBool (a 1) = s₁
  generalize hs₂ : sgnBool (a 2) = s₂
  generalize hA_def : (a 1).natAbs = A
  generalize hB_def : (a 2).natAbs = B
  generalize hC_def : (a 5).natAbs = C
  generalize hD_def : (a 4).natAbs = D
  have hA_pos : 0 < A := by omega
  have hB_pos : 0 < B := by omega
  have hC_pos : 0 < C := by omega
  have hD_pos : 0 < D := by omega
  have ha1_eq : a 1 = sgnMul s₁ A := by
    rw [← hA_def, ← hs₁]; exact (sgnMul_sgnBool ha1).symm
  have ha2_eq : a 2 = sgnMul s₂ B := by
    rw [← hB_def, ← hs₂]; exact (sgnMul_sgnBool ha2).symm
  have ha5_eq : a 5 = sgnMul s₁ C := by
    rw [← hC_def, ← hs₁, hs15]; exact (sgnMul_sgnBool ha5).symm
  have hs24 : sgnBool (a 4) = s₂ := by
    have ha4_orig : sgnMul (sgnBool (a 4)) D = a 4 := by
      rw [← hD_def]; exact sgnMul_sgnBool ha4
    have hprod_eq : sgnMul (s₁ == s₂) (A * B) = sgnMul (sgnBool (a 4) == s₁) (D * C) := by
      rw [← sgnMul_mul_sgnMul, ← sgnMul_mul_sgnMul, ← ha1_eq, ← ha2_eq, ha4_orig, ← ha5_eq, hhyp]
    have hsgn := congrArg sgnBool hprod_eq
    rw [sgnBool_sgnMul _ (by positivity), sgnBool_sgnMul _ (by positivity)] at hsgn
    cases h1b : s₁ <;> cases h2b : s₂ <;> cases h4b : sgnBool (a 4) <;> simp_all
  have ha4_eq : a 4 = sgnMul s₂ D := by
    rw [← hD_def, ← hs24]; exact (sgnMul_sgnBool ha4).symm
  have habcd : A * B = C * D := by
    have := congrArg Int.natAbs hhyp
    simpa [Int.natAbs_mul, hA_def, hB_def, hC_def, hD_def, mul_comm] using this
  have ha3_eq : a 3 = sgnMul (!s₁) (A + C) := by
    have : a 3 = -(a 1 + a 5) := by omega
    rw [this, ha1_eq, ha5_eq]
    cases s₁ <;>
      simp only [Bool.not_true, Bool.not_false, sgnMul, ↓reduceIte] <;> push_cast <;> ring
  have ha3_abs : (a 3).natAbs = A + C := by
    rw [ha3_eq, natAbs_sgnMul]
  have ha06_sum : a 0 + a 6 = sgnMul (!s₂) (B + D) := by
    have : a 0 + a 6 = -(a 2 + a 4) := by omega
    rw [this, ha2_eq, ha4_eq]
    cases s₂ <;>
      simp only [Bool.not_true, Bool.not_false, sgnMul, ↓reduceIte] <;> push_cast <;> ring
  generalize hu_def : (if !s₂ then a 0 else -a 0) = u
  have ha0_u : a 0 = if !s₂ then u else -u := by
    rw [← hu_def]; cases s₂ <;> simp
  have ha6_u : a 6 = if !s₂ then (B : ℤ) + D - u else u - ((B : ℤ) + D) := by
    have : a 6 = sgnMul (!s₂) (B + D) - a 0 := by omega
    rw [this, ha0_u]
    cases s₂ <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, sgnMul, ↓reduceIte] <;>
      push_cast <;> ring
  have hu_abs : (a 0).natAbs + (a 6).natAbs = u.natAbs + ((B + D : ℕ) - u).natAbs := by
    rw [ha0_u, ha6_u]
    push_cast
    cases s₂
    · simp only [Bool.not_false, ↓reduceIte]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg]
      rw [← Int.natAbs_neg (u - ((B : ℤ) + D)), neg_sub]
  generalize hk_def : A + B + C + D = k
  have hk_mem : (A, B, C, D) ∈ diophantineSet k :=
    mem_diophantineSet_iff.mpr ⟨hA_pos, hB_pos, hC_pos, hD_pos, hk_def, habcd⟩
  have hsum_bd : u.natAbs + ((B + D : ℕ) - u).natAbs = (B + D) + 2 * (ell - k) := by
    omega
  by_cases hu_lo : u < 0
  · obtain ⟨h0_val, h6_val⟩ := boundary_offsets_lo hsum_bd hu_lo
    have hk_lt : k < ell := by omega
    refine ⟨⟨(s₁, s₂), Sum.inr ⟨⟨k, hk_lt⟩, ⟨(A, B, C, D), hk_mem⟩, true⟩⟩,
      funext_seven ?_ ha1_eq.symm ha2_eq.symm ha3_eq.symm ha4_eq.symm ha5_eq.symm ?_⟩
    · change sgnMul s₂ (ell - k) = a 0; rw [ha0_u]
      cases s₂ <;>
        simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, sgnMul, ↓reduceIte] <;>
        linarith
    · change sgnMul (!s₂) (B + D + (ell - k)) = a 6; rw [ha6_u]
      cases s₂ <;>
        simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, sgnMul, ↓reduceIte] <;>
        push_cast <;> linarith
  · by_cases hu_hi : ((B + D : ℕ) : ℤ) < u
    · obtain ⟨h0_val, h6_val⟩ := boundary_offsets_hi hsum_bd hu_hi
      have hk_lt : k < ell := by omega
      refine ⟨⟨(s₁, s₂), Sum.inr ⟨⟨k, hk_lt⟩, ⟨(A, B, C, D), hk_mem⟩, false⟩⟩,
        funext_seven ?_ ha1_eq.symm ha2_eq.symm ha3_eq.symm ha4_eq.symm ha5_eq.symm ?_⟩
      · change sgnMul (!s₂) (B + D + (ell - k)) = a 0; rw [ha0_u]
        cases s₂ <;>
          simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, sgnMul, ↓reduceIte] <;>
          push_cast at h0_val ⊢ <;> linarith
      · change sgnMul s₂ (ell - k) = a 6; rw [ha6_u]
        cases s₂ <;>
          simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, sgnMul, ↓reduceIte] <;>
          push_cast at h6_val ⊢ <;> linarith
    · obtain ⟨hd0, hu_toNat, hu_eq, hsub_eq⟩ := boundary_offsets_mid hsum_bd hu_lo hu_hi
      have hk_eq : k = ell := by omega
      have hk_mem_ell : (A, B, C, D) ∈ diophantineSet ell :=
        mem_diophantineSet_iff.mpr ⟨hA_pos, hB_pos, hC_pos, hD_pos, hk_def.trans hk_eq, habcd⟩
      refine ⟨⟨(s₁, s₂), Sum.inl ⟨⟨(A, B, C, D), hk_mem_ell⟩, ⟨u.toNat, hu_toNat⟩⟩⟩,
        funext_seven ?_ ha1_eq.symm ha2_eq.symm ha3_eq.symm ha4_eq.symm ha5_eq.symm ?_⟩
      · change sgnMul (!s₂) u.toNat = a 0; rw [ha0_u]
        cases s₂ <;>
          simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, sgnMul, ↓reduceIte] <;>
          linarith
      · change sgnMul (!s₂) (B + D - u.toNat) = a 6; rw [ha6_u]; push_cast at hsub_eq ⊢
        cases s₂ <;>
          simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, sgnMul, ↓reduceIte] <;>
          linarith

private lemma card_typeOneSkeletons (ell : ℕ) :
    (typeOneSkeletons ell).card =
      4 * (∑ p ∈ diophantineSet ell, (p.2.1 + p.2.2.2 + 1)) +
        8 * ∑ k ∈ Finset.range ell, (diophantineSet k).card := by
  classical
  have hbij := Fintype.card_of_bijective
    (f := fun param : TypeOneParam ell ↦
      (⟨decodeTypeOne ell param, decodeTypeOne_mem ell param⟩ : typeOneSkeletons ell))
    ⟨fun _ _ h ↦ decodeTypeOne_injective ell (congrArg Subtype.val h),
      fun ⟨a, ha⟩ ↦ let ⟨p, hp⟩ := decodeTypeOne_surjective ell a ha; ⟨p, Subtype.ext hp⟩⟩
  rw [Fintype.card_coe] at hbij
  rw [← hbij, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_sum,
    Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool]
  rw [Finset.sum_coe_sort (diophantineSet ell) (fun p ↦ p.2.1 + p.2.2.2 + 1),
    Fin.sum_univ_eq_sum_range (fun k ↦ (diophantineSet k).card * 2) ell, ← Finset.sum_mul]
  ring

/-- Canonical geometric parameter type for Type 2a six-`t` walks (`(s₁, s₂)` orientation, plus
either `p ∈ S_ell` with horizontal start `r < B + 1`, or `k < ell`, `p ∈ S_k`, and tail
direction `dir : Bool`). -/
private abbrev TypeTwoAParam (ell : ℕ) :=
  (Bool × Bool) ×
    ((Σ p : { p : ℕ × ℕ × ℕ × ℕ // p ∈ diophantineSet ell }, Fin (p.1.2.1 + 1)) ⊕
     (Σ k : Fin ell, { p : ℕ × ℕ × ℕ × ℕ // p ∈ diophantineSet k.1 } × Bool))

private def decodeTypeTwoA (ell : ℕ) (param : TypeTwoAParam ell) : Fin 7 → ℤ :=
  let s₁ := param.1.1
  let s₂ := param.1.2
  match param.2 with
  | Sum.inl ⟨⟨(A, B, C, D), _⟩, r⟩ =>
    ![sgnMul s₂ r.1, sgnMul s₁ (A + C), sgnMul s₂ D, sgnMul (!s₁) C,
      sgnMul (!s₂) (B + D), sgnMul (!s₁) A, sgnMul s₂ (B - r.1)]
  | Sum.inr ⟨k, ⟨(A, B, C, D), _⟩, true⟩ =>
    ![sgnMul (!s₂) (ell - k.1), sgnMul s₁ (A + C), sgnMul s₂ D, sgnMul (!s₁) C,
      sgnMul (!s₂) (B + D), sgnMul (!s₁) A, sgnMul s₂ (B + (ell - k.1))]
  | Sum.inr ⟨k, ⟨(A, B, C, D), _⟩, false⟩ =>
    ![sgnMul s₂ (B + (ell - k.1)), sgnMul s₁ (A + C), sgnMul s₂ D, sgnMul (!s₁) C,
      sgnMul (!s₂) (B + D), sgnMul (!s₁) A, sgnMul (!s₂) (ell - k.1)]

private lemma decodeTypeTwoA_mem (ell : ℕ) (param : TypeTwoAParam ell) :
    decodeTypeTwoA ell param ∈ typeTwoASkeletons ell := by
  rcases param with ⟨⟨s₁, s₂⟩, ⟨⟨⟨A, B, C, D⟩, hp⟩, r⟩ | ⟨k, ⟨⟨A, B, C, D⟩, hp⟩, dir⟩⟩
  · rw [mem_diophantineSet_iff] at hp; dsimp only at hp
    rw [typeTwoASkeletons, Finset.mem_filter, mem_nonConsecSixSkeletons, Fin.sum_univ_seven]
    change (6 + ((sgnMul s₂ r.1).natAbs + (sgnMul s₁ (A + C)).natAbs + (sgnMul s₂ D).natAbs +
        (sgnMul (!s₁) C).natAbs + (sgnMul (!s₂) (B + D)).natAbs + (sgnMul (!s₁) A).natAbs +
        (sgnMul s₂ (B - r.1)).natAbs) = 2 * ell + 6 ∧
      sgnMul s₂ r.1 + sgnMul s₂ D + sgnMul (!s₂) (B + D) + sgnMul s₂ (B - r.1) = 0 ∧
      sgnMul s₁ (A + C) + sgnMul (!s₁) C + sgnMul (!s₁) A = 0 ∧
      sgnMul s₁ (A + C) * sgnMul s₂ D = sgnMul (!s₂) (B + D) * sgnMul (!s₁) A ∧
      sgnMul s₁ (A + C) ≠ 0 ∧ sgnMul s₂ D ≠ 0 ∧ sgnMul (!s₁) C ≠ 0 ∧
      sgnMul (!s₂) (B + D) ≠ 0 ∧ sgnMul (!s₁) A ≠ 0) ∧
      sgnBool (sgnMul s₁ (A + C)) ≠ sgnBool (sgnMul (!s₁) A) ∧
      (sgnMul (!s₁) A).natAbs < (sgnMul s₁ (A + C)).natAbs
    simp only [natAbs_sgnMul]
    have hr : r.1 < B + 1 := r.isLt
    have h06 : sgnMul s₂ r.1 + sgnMul s₂ (B - r.1) = sgnMul s₂ B := by
      cases s₂ <;> simp only [Bool.false_eq_true, sgnMul, ↓reduceIte] <;> omega
    have h24 : sgnMul s₂ D + sgnMul (!s₂) (B + D) = -sgnMul s₂ B := by
      cases s₂ <;> simp only [Bool.not_true, Bool.not_false, sgnMul, ↓reduceIte] <;> push_cast <;>
        ring
    have h135 : sgnMul s₁ (A + C) + sgnMul (!s₁) C + sgnMul (!s₁) A = 0 := by
      cases s₁ <;> simp only [Bool.not_true, Bool.not_false, sgnMul, ↓reduceIte] <;> push_cast <;>
        ring
    have hhyp : sgnMul s₁ (A + C) * sgnMul s₂ D = sgnMul (!s₂) (B + D) * sgnMul (!s₁) A := by
      cases s₁ <;> cases s₂ <;>
        simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, sgnMul, ↓reduceIte] <;>
        push_cast
      all_goals
        have hmul : ((A : ℤ) + C) * D = (B + D) * A := by
          have : (A : ℤ) * B = C * D := by exact_mod_cast hp.2.2.2.2.2
          linear_combination -this
        first | linear_combination hmul | linear_combination -hmul
    refine ⟨⟨by omega, by linear_combination h06 + h24, h135, hhyp,
        fun h ↦ by
          have := congrArg Int.natAbs h; simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega,
        fun h ↦ by
          have := congrArg Int.natAbs h; simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega,
        fun h ↦ by
          have := congrArg Int.natAbs h; simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega,
        fun h ↦ by
          have := congrArg Int.natAbs h; simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega,
        fun h ↦ by
          have := congrArg Int.natAbs h; simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega⟩,
      ?_, ?_⟩
    · rw [sgnBool_sgnMul s₁ (by omega), sgnBool_sgnMul (!s₁) (by omega)]
      cases s₁ <;> simp
    · omega
  · rw [mem_diophantineSet_iff] at hp; dsimp only at hp
    rw [typeTwoASkeletons, Finset.mem_filter, mem_nonConsecSixSkeletons, Fin.sum_univ_seven]
    have hk : k.1 < ell := k.isLt
    cases dir
    · change (6 + ((sgnMul s₂ (B + (ell - k.1))).natAbs + (sgnMul s₁ (A + C)).natAbs +
          (sgnMul s₂ D).natAbs + (sgnMul (!s₁) C).natAbs + (sgnMul (!s₂) (B + D)).natAbs +
          (sgnMul (!s₁) A).natAbs + (sgnMul (!s₂) (ell - k.1)).natAbs) = 2 * ell + 6 ∧
        sgnMul s₂ (B + (ell - k.1)) + sgnMul s₂ D + sgnMul (!s₂) (B + D) +
          sgnMul (!s₂) (ell - k.1) = 0 ∧
        sgnMul s₁ (A + C) + sgnMul (!s₁) C + sgnMul (!s₁) A = 0 ∧
        sgnMul s₁ (A + C) * sgnMul s₂ D = sgnMul (!s₂) (B + D) * sgnMul (!s₁) A ∧
        sgnMul s₁ (A + C) ≠ 0 ∧ sgnMul s₂ D ≠ 0 ∧ sgnMul (!s₁) C ≠ 0 ∧
        sgnMul (!s₂) (B + D) ≠ 0 ∧ sgnMul (!s₁) A ≠ 0) ∧
        sgnBool (sgnMul s₁ (A + C)) ≠ sgnBool (sgnMul (!s₁) A) ∧
        (sgnMul (!s₁) A).natAbs < (sgnMul s₁ (A + C)).natAbs
      simp only [natAbs_sgnMul]
      have h06 : sgnMul s₂ (B + (ell - k.1)) + sgnMul (!s₂) (ell - k.1) = sgnMul s₂ B := by
        cases s₂ <;> simp only [Bool.not_true, Bool.not_false, sgnMul, ↓reduceIte] <;> push_cast <;>
          ring
      have h24 : sgnMul s₂ D + sgnMul (!s₂) (B + D) = -sgnMul s₂ B := by
        cases s₂ <;> simp only [Bool.not_true, Bool.not_false, sgnMul, ↓reduceIte] <;> push_cast <;>
          ring
      have h135 : sgnMul s₁ (A + C) + sgnMul (!s₁) C + sgnMul (!s₁) A = 0 := by
        cases s₁ <;> simp only [Bool.not_true, Bool.not_false, sgnMul, ↓reduceIte] <;> push_cast <;>
          ring
      have hhyp : sgnMul s₁ (A + C) * sgnMul s₂ D = sgnMul (!s₂) (B + D) * sgnMul (!s₁) A := by
        cases s₁ <;> cases s₂ <;>
          simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, sgnMul, ↓reduceIte] <;>
          push_cast
        all_goals
          have hmul : ((A : ℤ) + C) * D = (B + D) * A := by
            have : (A : ℤ) * B = C * D := by exact_mod_cast hp.2.2.2.2.2
            linear_combination -this
          first | linear_combination hmul | linear_combination -hmul
      refine ⟨⟨by omega, by linear_combination h06 + h24, h135, hhyp,
          fun h ↦ by
            have := congrArg Int.natAbs h
            simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega,
          fun h ↦ by
            have := congrArg Int.natAbs h
            simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega,
          fun h ↦ by
            have := congrArg Int.natAbs h
            simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega,
          fun h ↦ by
            have := congrArg Int.natAbs h
            simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega,
          fun h ↦ by
            have := congrArg Int.natAbs h
            simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega⟩,
        ?_, ?_⟩
      · rw [sgnBool_sgnMul s₁ (by omega), sgnBool_sgnMul (!s₁) (by omega)]
        cases s₁ <;> simp
      · omega
    · change (6 + ((sgnMul (!s₂) (ell - k.1)).natAbs + (sgnMul s₁ (A + C)).natAbs +
          (sgnMul s₂ D).natAbs + (sgnMul (!s₁) C).natAbs + (sgnMul (!s₂) (B + D)).natAbs +
          (sgnMul (!s₁) A).natAbs +
          (sgnMul s₂ (B + (ell - k.1))).natAbs) = 2 * ell + 6 ∧
        sgnMul (!s₂) (ell - k.1) + sgnMul s₂ D + sgnMul (!s₂) (B + D) +
          sgnMul s₂ (B + (ell - k.1)) = 0 ∧
        sgnMul s₁ (A + C) + sgnMul (!s₁) C + sgnMul (!s₁) A = 0 ∧
        sgnMul s₁ (A + C) * sgnMul s₂ D = sgnMul (!s₂) (B + D) * sgnMul (!s₁) A ∧
        sgnMul s₁ (A + C) ≠ 0 ∧ sgnMul s₂ D ≠ 0 ∧ sgnMul (!s₁) C ≠ 0 ∧
        sgnMul (!s₂) (B + D) ≠ 0 ∧ sgnMul (!s₁) A ≠ 0) ∧
        sgnBool (sgnMul s₁ (A + C)) ≠ sgnBool (sgnMul (!s₁) A) ∧
        (sgnMul (!s₁) A).natAbs < (sgnMul s₁ (A + C)).natAbs
      simp only [natAbs_sgnMul]
      have h06 : sgnMul (!s₂) (ell - k.1) + sgnMul s₂ (B + (ell - k.1)) = sgnMul s₂ B := by
        cases s₂ <;> simp only [Bool.not_true, Bool.not_false, sgnMul, ↓reduceIte] <;> push_cast <;>
          ring
      have h24 : sgnMul s₂ D + sgnMul (!s₂) (B + D) = -sgnMul s₂ B := by
        cases s₂ <;> simp only [Bool.not_true, Bool.not_false, sgnMul, ↓reduceIte] <;> push_cast <;>
          ring
      have h135 : sgnMul s₁ (A + C) + sgnMul (!s₁) C + sgnMul (!s₁) A = 0 := by
        cases s₁ <;> simp only [Bool.not_true, Bool.not_false, sgnMul, ↓reduceIte] <;> push_cast <;>
          ring
      have hhyp : sgnMul s₁ (A + C) * sgnMul s₂ D = sgnMul (!s₂) (B + D) * sgnMul (!s₁) A := by
        cases s₁ <;> cases s₂ <;>
          simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, sgnMul, ↓reduceIte] <;>
          push_cast
        all_goals
          have hmul : ((A : ℤ) + C) * D = (B + D) * A := by
            have : (A : ℤ) * B = C * D := by exact_mod_cast hp.2.2.2.2.2
            linear_combination -this
          first | linear_combination hmul | linear_combination -hmul
      refine ⟨⟨by omega, by linear_combination h06 + h24, h135, hhyp,
          fun h ↦ by
            have := congrArg Int.natAbs h
            simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega,
          fun h ↦ by
            have := congrArg Int.natAbs h
            simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega,
          fun h ↦ by
            have := congrArg Int.natAbs h
            simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega,
          fun h ↦ by
            have := congrArg Int.natAbs h
            simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega,
          fun h ↦ by
            have := congrArg Int.natAbs h
            simp only [natAbs_sgnMul, Int.natAbs_zero] at this; omega⟩,
        ?_, ?_⟩
      · rw [sgnBool_sgnMul s₁ (by omega), sgnBool_sgnMul (!s₁) (by omega)]
        cases s₁ <;> simp
      · omega

private lemma decodeTypeTwoA_injective (ell : ℕ) :
    Function.Injective (decodeTypeTwoA ell) := by
  intro p₁ p₂ heq
  rcases p₁ with ⟨⟨s₁, s₂⟩, ⟨⟨⟨A₁, B₁, C₁, D₁⟩, hp₁⟩, r₁⟩ | ⟨k₁, ⟨⟨A₁, B₁, C₁, D₁⟩, hp₁⟩, d₁⟩⟩ <;>
    rcases p₂ with ⟨⟨t₁, t₂⟩, ⟨⟨⟨A₂, B₂, C₂, D₂⟩, hp₂⟩, r₂⟩ | ⟨k₂, ⟨⟨A₂, B₂, C₂, D₂⟩, hp₂⟩, d₂⟩⟩
  · rw [mem_diophantineSet_iff] at hp₁ hp₂; dsimp only at hp₁ hp₂
    have h1 := congrFun heq 1
    have h2 := congrFun heq 2
    have h3 := congrFun heq 3
    have h4 := congrFun heq 4
    have h5 := congrFun heq 5
    have h0 := congrFun heq 0
    change sgnMul s₁ (A₁ + C₁) = sgnMul t₁ (A₂ + C₂) at h1
    change sgnMul s₂ D₁ = sgnMul t₂ D₂ at h2
    change sgnMul (!s₁) C₁ = sgnMul (!t₁) C₂ at h3
    change sgnMul (!s₂) (B₁ + D₁) = sgnMul (!t₂) (B₂ + D₂) at h4
    change sgnMul (!s₁) A₁ = sgnMul (!t₁) A₂ at h5
    change sgnMul s₂ r₁.1 = sgnMul t₂ r₂.1 at h0
    have hs₁ : s₁ = t₁ := by
      have := congrArg sgnBool h1
      rwa [sgnBool_sgnMul s₁ (by omega), sgnBool_sgnMul t₁ (by omega)] at this
    have hs₂ : s₂ = t₂ := by
      have := congrArg sgnBool h2
      rwa [sgnBool_sgnMul s₂ (by omega), sgnBool_sgnMul t₂ (by omega)] at this
    subst hs₁; subst hs₂
    have hA : A₁ = A₂ := sgnMul_inj (!s₁) h5
    have hC : C₁ = C₂ := sgnMul_inj (!s₁) h3
    have hD : D₁ = D₂ := sgnMul_inj s₂ h2
    have hBD : B₁ + D₁ = B₂ + D₂ := sgnMul_inj (!s₂) h4
    have hB : B₁ = B₂ := by omega
    subst hA; subst hB; subst hC; subst hD
    have hr : r₁ = r₂ := Fin.ext (sgnMul_inj s₂ h0)
    subst hr; rfl
  · rw [mem_diophantineSet_iff] at hp₁ hp₂; dsimp only at hp₁ hp₂
    have h1 := congrFun heq 1
    have h2 := congrFun heq 2
    have h4 := congrFun heq 4
    have h0 := congrFun heq 0
    have h6 := congrFun heq 6
    cases d₂
    · change sgnMul s₁ (A₁ + C₁) = sgnMul t₁ (A₂ + C₂) at h1
      change sgnMul s₂ D₁ = sgnMul t₂ D₂ at h2
      change sgnMul (!s₂) (B₁ + D₁) = sgnMul (!t₂) (B₂ + D₂) at h4
      change sgnMul s₂ r₁.1 = sgnMul t₂ (B₂ + (ell - k₂.1)) at h0
      have hs₁ : s₁ = t₁ := by
        have := congrArg sgnBool h1
        rwa [sgnBool_sgnMul s₁ (by omega), sgnBool_sgnMul t₁ (by omega)] at this
      have hs₂ : s₂ = t₂ := by
        have := congrArg sgnBool h2
        rwa [sgnBool_sgnMul s₂ (by omega), sgnBool_sgnMul t₂ (by omega)] at this
      subst hs₁; subst hs₂
      have hD : D₁ = D₂ := sgnMul_inj s₂ h2
      have hBD : B₁ + D₁ = B₂ + D₂ := sgnMul_inj (!s₂) h4
      have h0' := sgnMul_inj s₂ h0
      have hr₁ : r₁.1 < B₁ + 1 := r₁.isLt
      have hk₂ : k₂.1 < ell := k₂.isLt
      omega
    · change sgnMul s₁ (A₁ + C₁) = sgnMul t₁ (A₂ + C₂) at h1
      change sgnMul s₂ D₁ = sgnMul t₂ D₂ at h2
      change sgnMul (!s₂) (B₁ + D₁) = sgnMul (!t₂) (B₂ + D₂) at h4
      change sgnMul s₂ (B₁ - r₁.1) = sgnMul t₂ (B₂ + (ell - k₂.1)) at h6
      have hs₁ : s₁ = t₁ := by
        have := congrArg sgnBool h1
        rwa [sgnBool_sgnMul s₁ (by omega), sgnBool_sgnMul t₁ (by omega)] at this
      have hs₂ : s₂ = t₂ := by
        have := congrArg sgnBool h2
        rwa [sgnBool_sgnMul s₂ (by omega), sgnBool_sgnMul t₂ (by omega)] at this
      subst hs₁; subst hs₂
      have hD : D₁ = D₂ := sgnMul_inj s₂ h2
      have hBD : B₁ + D₁ = B₂ + D₂ := sgnMul_inj (!s₂) h4
      have h6' := sgnMul_inj s₂ h6
      have hr₁ : r₁.1 < B₁ + 1 := r₁.isLt
      have hk₂ : k₂.1 < ell := k₂.isLt
      omega
  · rw [mem_diophantineSet_iff] at hp₁ hp₂; dsimp only at hp₁ hp₂
    have h1 := congrFun heq 1
    have h2 := congrFun heq 2
    have h4 := congrFun heq 4
    have h0 := congrFun heq 0
    have h6 := congrFun heq 6
    cases d₁
    · change sgnMul s₁ (A₁ + C₁) = sgnMul t₁ (A₂ + C₂) at h1
      change sgnMul s₂ D₁ = sgnMul t₂ D₂ at h2
      change sgnMul (!s₂) (B₁ + D₁) = sgnMul (!t₂) (B₂ + D₂) at h4
      change sgnMul s₂ (B₁ + (ell - k₁.1)) = sgnMul t₂ r₂.1 at h0
      have hs₁ : s₁ = t₁ := by
        have := congrArg sgnBool h1
        rwa [sgnBool_sgnMul s₁ (by omega), sgnBool_sgnMul t₁ (by omega)] at this
      have hs₂ : s₂ = t₂ := by
        have := congrArg sgnBool h2
        rwa [sgnBool_sgnMul s₂ (by omega), sgnBool_sgnMul t₂ (by omega)] at this
      subst hs₁; subst hs₂
      have hD : D₁ = D₂ := sgnMul_inj s₂ h2
      have hBD : B₁ + D₁ = B₂ + D₂ := sgnMul_inj (!s₂) h4
      have h0' := sgnMul_inj s₂ h0
      have hr₂ : r₂.1 < B₂ + 1 := r₂.isLt
      have hk₁ : k₁.1 < ell := k₁.isLt
      omega
    · change sgnMul s₁ (A₁ + C₁) = sgnMul t₁ (A₂ + C₂) at h1
      change sgnMul s₂ D₁ = sgnMul t₂ D₂ at h2
      change sgnMul (!s₂) (B₁ + D₁) = sgnMul (!t₂) (B₂ + D₂) at h4
      change sgnMul s₂ (B₁ + (ell - k₁.1)) = sgnMul t₂ (B₂ - r₂.1) at h6
      have hs₁ : s₁ = t₁ := by
        have := congrArg sgnBool h1
        rwa [sgnBool_sgnMul s₁ (by omega), sgnBool_sgnMul t₁ (by omega)] at this
      have hs₂ : s₂ = t₂ := by
        have := congrArg sgnBool h2
        rwa [sgnBool_sgnMul s₂ (by omega), sgnBool_sgnMul t₂ (by omega)] at this
      subst hs₁; subst hs₂
      have hD : D₁ = D₂ := sgnMul_inj s₂ h2
      have hBD : B₁ + D₁ = B₂ + D₂ := sgnMul_inj (!s₂) h4
      have h6' := sgnMul_inj s₂ h6
      have hr₂ : r₂.1 < B₂ + 1 := r₂.isLt
      have hk₁ : k₁.1 < ell := k₁.isLt
      omega
  · rw [mem_diophantineSet_iff] at hp₁ hp₂; dsimp only at hp₁ hp₂
    have h1 := congrFun heq 1
    have h2 := congrFun heq 2
    have h3 := congrFun heq 3
    have h4 := congrFun heq 4
    have h5 := congrFun heq 5
    have h0 := congrFun heq 0
    have h6 := congrFun heq 6
    cases d₁ <;> cases d₂
    · change sgnMul s₁ (A₁ + C₁) = sgnMul t₁ (A₂ + C₂) at h1
      change sgnMul s₂ D₁ = sgnMul t₂ D₂ at h2
      change sgnMul (!s₁) C₁ = sgnMul (!t₁) C₂ at h3
      change sgnMul (!s₂) (B₁ + D₁) = sgnMul (!t₂) (B₂ + D₂) at h4
      change sgnMul (!s₁) A₁ = sgnMul (!t₁) A₂ at h5
      change sgnMul (!s₂) (ell - k₁.1) = sgnMul (!t₂) (ell - k₂.1) at h6
      have hs₁ : s₁ = t₁ := by
        have := congrArg sgnBool h1
        rwa [sgnBool_sgnMul s₁ (by omega), sgnBool_sgnMul t₁ (by omega)] at this
      have hs₂ : s₂ = t₂ := by
        have := congrArg sgnBool h2
        rwa [sgnBool_sgnMul s₂ (by omega), sgnBool_sgnMul t₂ (by omega)] at this
      subst hs₁; subst hs₂
      have hA : A₁ = A₂ := sgnMul_inj (!s₁) h5
      have hC : C₁ = C₂ := sgnMul_inj (!s₁) h3
      have hD : D₁ = D₂ := sgnMul_inj s₂ h2
      have hBD : B₁ + D₁ = B₂ + D₂ := sgnMul_inj (!s₂) h4
      have hB : B₁ = B₂ := by omega
      have h6' := sgnMul_inj (!s₂) h6
      have hk : k₁ = k₂ := Fin.ext (by omega)
      subst hA; subst hB; subst hC; subst hD; subst hk; rfl
    · change sgnMul s₁ (A₁ + C₁) = sgnMul t₁ (A₂ + C₂) at h1
      change sgnMul s₂ D₁ = sgnMul t₂ D₂ at h2
      change sgnMul s₂ (B₁ + (ell - k₁.1)) = sgnMul (!t₂) (ell - k₂.1) at h0
      have hs₁ : s₁ = t₁ := by
        have := congrArg sgnBool h1
        rwa [sgnBool_sgnMul s₁ (by omega), sgnBool_sgnMul t₁ (by omega)] at this
      have hs₂ : s₂ = t₂ := by
        have := congrArg sgnBool h2
        rwa [sgnBool_sgnMul s₂ (by omega), sgnBool_sgnMul t₂ (by omega)] at this
      subst hs₁; subst hs₂
      have h0s := congrArg sgnBool h0
      rw [sgnBool_sgnMul s₂ (by omega), sgnBool_sgnMul (!s₂) (by omega)] at h0s
      cases s₂ <;> simp at h0s
    · change sgnMul s₁ (A₁ + C₁) = sgnMul t₁ (A₂ + C₂) at h1
      change sgnMul s₂ D₁ = sgnMul t₂ D₂ at h2
      change sgnMul (!s₂) (ell - k₁.1) = sgnMul t₂ (B₂ + (ell - k₂.1)) at h0
      have hs₁ : s₁ = t₁ := by
        have := congrArg sgnBool h1
        rwa [sgnBool_sgnMul s₁ (by omega), sgnBool_sgnMul t₁ (by omega)] at this
      have hs₂ : s₂ = t₂ := by
        have := congrArg sgnBool h2
        rwa [sgnBool_sgnMul s₂ (by omega), sgnBool_sgnMul t₂ (by omega)] at this
      subst hs₁; subst hs₂
      have h0s := congrArg sgnBool h0
      rw [sgnBool_sgnMul (!s₂) (by omega), sgnBool_sgnMul s₂ (by omega)] at h0s
      cases s₂ <;> simp at h0s
    · change sgnMul s₁ (A₁ + C₁) = sgnMul t₁ (A₂ + C₂) at h1
      change sgnMul s₂ D₁ = sgnMul t₂ D₂ at h2
      change sgnMul (!s₁) C₁ = sgnMul (!t₁) C₂ at h3
      change sgnMul (!s₂) (B₁ + D₁) = sgnMul (!t₂) (B₂ + D₂) at h4
      change sgnMul (!s₁) A₁ = sgnMul (!t₁) A₂ at h5
      change sgnMul (!s₂) (ell - k₁.1) = sgnMul (!t₂) (ell - k₂.1) at h0
      have hs₁ : s₁ = t₁ := by
        have := congrArg sgnBool h1
        rwa [sgnBool_sgnMul s₁ (by omega), sgnBool_sgnMul t₁ (by omega)] at this
      have hs₂ : s₂ = t₂ := by
        have := congrArg sgnBool h2
        rwa [sgnBool_sgnMul s₂ (by omega), sgnBool_sgnMul t₂ (by omega)] at this
      subst hs₁; subst hs₂
      have hA : A₁ = A₂ := sgnMul_inj (!s₁) h5
      have hC : C₁ = C₂ := sgnMul_inj (!s₁) h3
      have hD : D₁ = D₂ := sgnMul_inj s₂ h2
      have hBD : B₁ + D₁ = B₂ + D₂ := sgnMul_inj (!s₂) h4
      have hB : B₁ = B₂ := by omega
      have h0' := sgnMul_inj (!s₂) h0
      have hk : k₁ = k₂ := Fin.ext (by omega)
      subst hA; subst hB; subst hC; subst hD; subst hk; rfl

private lemma decodeTypeTwoA_surjective (ell : ℕ) :
    ∀ a ∈ typeTwoASkeletons ell, ∃ param : TypeTwoAParam ell, decodeTypeTwoA ell param = a := by
  intro a ha
  rw [typeTwoASkeletons, Finset.mem_filter, mem_nonConsecSixSkeletons, Fin.sum_univ_seven] at ha
  obtain ⟨⟨hlen, hx, hy, hhyp, ha1, ha2, ha3, ha4, ha5⟩, hs15, h5lt1⟩ := ha
  generalize hs₁ : sgnBool (a 1) = s₁
  generalize hs₂ : sgnBool (a 2) = s₂
  have hs5 : sgnBool (a 5) = !s₁ := by
    cases h1b : s₁ <;> cases h5b : sgnBool (a 5) <;> simp_all
  have hs4 : sgnBool (a 4) = !s₂ := by
    have hprod_eq :
        sgnMul (s₁ == s₂) ((a 1).natAbs * (a 2).natAbs) =
          sgnMul (sgnBool (a 4) == !s₁) ((a 4).natAbs * (a 5).natAbs) := by
      rw [← sgnMul_mul_sgnMul, ← sgnMul_mul_sgnMul, ← hs5, ← hs₁, ← hs₂,
        sgnMul_sgnBool ha1, sgnMul_sgnBool ha2, sgnMul_sgnBool ha4, sgnMul_sgnBool ha5, hhyp]
    have hsgn := congrArg sgnBool hprod_eq
    rw [sgnBool_sgnMul _ (by positivity), sgnBool_sgnMul _ (by positivity)] at hsgn
    cases h1b : s₁ <;> cases h2b : s₂ <;> cases h4b : sgnBool (a 4) <;> simp_all
  have h1245_abs : (a 1).natAbs * (a 2).natAbs = (a 4).natAbs * (a 5).natAbs := by
    have := congrArg Int.natAbs hhyp
    simpa [Int.natAbs_mul] using this
  have h2lt4 : (a 2).natAbs < (a 4).natAbs := by
    by_contra hge
    push Not at hge
    have hlt := Nat.mul_lt_mul_of_lt_of_le' h5lt1 hge (by positivity)
    linarith [Nat.mul_comm (a 4).natAbs (a 5).natAbs]
  generalize hA_def : (a 5).natAbs = A
  generalize hD_def : (a 2).natAbs = D
  generalize hC_def : (a 3).natAbs = C
  generalize hB_def : (a 4).natAbs - D = B
  have hA_pos : 0 < A := by omega
  have hB_pos : 0 < B := by omega
  have hC_pos : 0 < C := by omega
  have hD_pos : 0 < D := by omega
  have h4_eq_BD : (a 4).natAbs = B + D := by omega
  have ha1_eq : a 1 = sgnMul s₁ (A + C) := by
    have ha1_orig : a 1 = sgnMul s₁ (a 1).natAbs := by rw [← hs₁]; exact (sgnMul_sgnBool ha1).symm
    have ha5_orig : a 5 = sgnMul (!s₁) A := by
      rw [← hA_def, ← hs5]; exact (sgnMul_sgnBool ha5).symm
    have ha3_val : a 3 = -(a 1 + a 5) := by omega
    have hC_eq : C = (a 1).natAbs - A := by
      rw [← hC_def, ha3_val, ha1_orig, ha5_orig]
      cases s₁ <;>
        simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, sgnMul, ↓reduceIte] <;>
        omega
    have hAC : A + C = (a 1).natAbs := by omega
    rw [hAC]; exact ha1_orig
  have ha2_eq : a 2 = sgnMul s₂ D := by
    rw [← hD_def, ← hs₂]; exact (sgnMul_sgnBool ha2).symm
  have ha5_eq : a 5 = sgnMul (!s₁) A := by
    rw [← hA_def, ← hs5]; exact (sgnMul_sgnBool ha5).symm
  have ha3_eq : a 3 = sgnMul (!s₁) C := by
    have : a 3 = -(a 1 + a 5) := by omega
    rw [this, ha1_eq, ha5_eq]
    cases s₁ <;>
      simp only [Bool.not_true, Bool.not_false, sgnMul, ↓reduceIte] <;> push_cast <;> ring
  have ha4_eq : a 4 = sgnMul (!s₂) (B + D) := by
    rw [← h4_eq_BD, ← hs4]; exact (sgnMul_sgnBool ha4).symm
  have habcd : A * B = C * D := by
    have h1' : (A + C) * D = (B + D) * A := by
      have : (a 1).natAbs = A + C := by rw [ha1_eq, natAbs_sgnMul]
      nlinarith
    linarith
  have ha06_sum : a 0 + a 6 = sgnMul s₂ B := by
    have : a 0 + a 6 = -(a 2 + a 4) := by omega
    rw [this, ha2_eq, ha4_eq]
    cases s₂ <;>
      simp only [Bool.not_true, Bool.not_false, sgnMul, ↓reduceIte] <;> push_cast <;> ring
  generalize hu_def : (if s₂ then a 0 else -a 0) = u
  have ha0_u : a 0 = if s₂ then u else -u := by
    rw [← hu_def]; cases s₂ <;> simp
  have ha6_u : a 6 = if s₂ then (B : ℤ) - u else u - (B : ℤ) := by
    have : a 6 = sgnMul s₂ B - a 0 := by omega
    rw [this, ha0_u]
    cases s₂ <;> simp only [Bool.false_eq_true, sgnMul, ↓reduceIte]; ring
  have hu_abs : (a 0).natAbs + (a 6).natAbs = u.natAbs + ((B : ℤ) - u).natAbs := by
    rw [ha0_u, ha6_u]
    cases s₂
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg]
      rw [← Int.natAbs_neg (u - (B : ℤ)), neg_sub]
    · simp only [↓reduceIte]
  have ha1_abs : (a 1).natAbs = A + C := by rw [ha1_eq, natAbs_sgnMul]
  generalize hk_def : A + B + C + D = k
  have hk_mem : (A, B, C, D) ∈ diophantineSet k :=
    mem_diophantineSet_iff.mpr ⟨hA_pos, hB_pos, hC_pos, hD_pos, hk_def, habcd⟩
  have hsum_b : u.natAbs + ((B : ℤ) - u).natAbs = B + 2 * (ell - k) := by
    omega
  by_cases hu_lo : u < 0
  · obtain ⟨h0_val, h6_val⟩ := boundary_offsets_lo hsum_b hu_lo
    have hk_lt : k < ell := by omega
    refine ⟨⟨(s₁, s₂), Sum.inr ⟨⟨k, hk_lt⟩, ⟨(A, B, C, D), hk_mem⟩, true⟩⟩,
      funext_seven ?_ ha1_eq.symm ha2_eq.symm ha3_eq.symm ha4_eq.symm ha5_eq.symm ?_⟩
    · change sgnMul (!s₂) (ell - k) = a 0; rw [ha0_u]
      cases s₂ <;>
        simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, sgnMul, ↓reduceIte] <;>
        linarith
    · change sgnMul s₂ (B + (ell - k)) = a 6; rw [ha6_u]
      cases s₂ <;> simp only [Bool.false_eq_true, sgnMul, ↓reduceIte] <;> push_cast <;> linarith
  · by_cases hu_hi : (B : ℤ) < u
    · obtain ⟨h0_val, h6_val⟩ := boundary_offsets_hi hsum_b hu_hi
      have hk_lt : k < ell := by omega
      refine ⟨⟨(s₁, s₂), Sum.inr ⟨⟨k, hk_lt⟩, ⟨(A, B, C, D), hk_mem⟩, false⟩⟩,
        funext_seven ?_ ha1_eq.symm ha2_eq.symm ha3_eq.symm ha4_eq.symm ha5_eq.symm ?_⟩
      · change sgnMul s₂ (B + (ell - k)) = a 0; rw [ha0_u]
        cases s₂ <;> simp only [Bool.false_eq_true, sgnMul, ↓reduceIte] <;> push_cast <;> linarith
      · change sgnMul (!s₂) (ell - k) = a 6; rw [ha6_u]
        cases s₂ <;>
          simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, sgnMul, ↓reduceIte] <;>
          linarith
    · obtain ⟨hd0, hu_toNat, hu_eq, hsub_eq⟩ := boundary_offsets_mid hsum_b hu_lo hu_hi
      have hk_eq : k = ell := by omega
      have hk_mem_ell : (A, B, C, D) ∈ diophantineSet ell :=
        mem_diophantineSet_iff.mpr ⟨hA_pos, hB_pos, hC_pos, hD_pos, hk_def.trans hk_eq, habcd⟩
      refine ⟨⟨(s₁, s₂), Sum.inl ⟨⟨(A, B, C, D), hk_mem_ell⟩, ⟨u.toNat, hu_toNat⟩⟩⟩,
        funext_seven ?_ ha1_eq.symm ha2_eq.symm ha3_eq.symm ha4_eq.symm ha5_eq.symm ?_⟩
      · change sgnMul s₂ u.toNat = a 0; rw [ha0_u]
        cases s₂ <;> simp only [Bool.false_eq_true, sgnMul, ↓reduceIte] <;> linarith
      · change sgnMul s₂ (B - u.toNat) = a 6; rw [ha6_u]
        cases s₂ <;> simp only [Bool.false_eq_true, sgnMul, ↓reduceIte] <;> linarith

private lemma card_typeTwoASkeletons (ell : ℕ) :
    (typeTwoASkeletons ell).card =
      4 * (∑ p ∈ diophantineSet ell, (p.2.1 + 1)) +
        8 * ∑ k ∈ Finset.range ell, (diophantineSet k).card := by
  classical
  have hbij := Fintype.card_of_bijective
    (f := fun param : TypeTwoAParam ell ↦
      (⟨decodeTypeTwoA ell param, decodeTypeTwoA_mem ell param⟩ : typeTwoASkeletons ell))
    ⟨fun _ _ h ↦ decodeTypeTwoA_injective ell (congrArg Subtype.val h),
      fun ⟨a, ha⟩ ↦ let ⟨p, hp⟩ := decodeTypeTwoA_surjective ell a ha; ⟨p, Subtype.ext hp⟩⟩
  rw [Fintype.card_coe] at hbij
  rw [← hbij, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_sum,
    Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool]
  rw [Finset.sum_coe_sort (diophantineSet ell) (fun p ↦ p.2.1 + 1),
    Fin.sum_univ_eq_sum_range (fun k ↦ (diophantineSet k).card * 2) ell, ← Finset.sum_mul]
  ring

/-- **Section 3.3(2) enumeration theorem**: at walk length `2 * ell + 6`, the number of reduced
six-`t` skeletons without consecutive `t`-letters equals `sec35Weight ell`. -/
theorem card_nonConsecSixSkeletons_two_mul_add_six (ell : ℕ) :
    (nonConsecSixSkeletons (2 * ell + 6)).card = sec35Weight ell := by
  rw [card_nonConsecSixSkeletons_split, card_typeTwoBSkeletons_eq_typeTwoASkeletons,
    card_typeOneSkeletons, card_typeTwoASkeletons, sec35Weight_def]
  have hsum_ell :
      4 * (∑ p ∈ diophantineSet ell, (p.2.1 + p.2.2.2 + 1)) +
        4 * (∑ p ∈ diophantineSet ell, (p.2.1 + 1)) +
        4 * (∑ p ∈ diophantineSet ell, (p.2.1 + 1)) =
      ∑ p ∈ diophantineSet ell, 4 * (2 * (p.1 + p.2.2.1) + 3) := by
    have hb := sum_diophantineSet_second_eq_first ell
    have hd := sum_diophantineSet_fourth_eq_third ell
    have hc := sum_diophantineSet_third_eq_first ell
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
    rw [hb, hd, hc]
    ring
  have hsum_k :
      8 * (∑ k ∈ Finset.range ell, (diophantineSet k).card) +
        8 * (∑ k ∈ Finset.range ell, (diophantineSet k).card) +
        8 * (∑ k ∈ Finset.range ell, (diophantineSet k).card) =
      ∑ k ∈ Finset.range ell, 4 * 6 * (diophantineSet k).card := by
    rw [← Finset.mul_sum]
    ring
  omega

/-- Coefficient formula for `nonConsecSixWalkSeries` at degree `2 * ell + 6`. -/
theorem coeff_nonConsecSixWalkSeries_two_mul_add_six (ell : ℕ) :
    PowerSeries.coeff (2 * ell + 6) nonConsecSixWalkSeries =
      (8 ^ 6 * sec35Weight ell : ℤ) := by
  rw [coeff_nonConsecSixWalkSeries, card_nonConsecSixSkeletons_two_mul_add_six]
  push_cast
  ring

end SixTBijection

end Papers.arxiv_2409_13395
