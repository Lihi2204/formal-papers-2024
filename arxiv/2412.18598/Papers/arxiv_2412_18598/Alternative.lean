module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Kravitz, "Relative sizes of iterated
   sumsets", arXiv:2412.18598, https://arxiv.org/abs/2412.18598, DOI:
   https://doi.org/10.1016/j.jnt.2025.01.007. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18598.Basic
public import Papers.arxiv_2412_18598.ScaleEstimate

import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Alternative Construction in the Integers

Formalization of Section 4.3 (`prop:main-construction`, `thm:old`) of Noah Kravitz,
*Relative sizes of iterated sumsets* (`arXiv:2412.18598`), together with Lean counterexamples
for two minor proof-step slips in Sections 2.2 and 4.2.

## Main declarations

* `altGamma`, `altAlpha`, `prop_main_construction`, `thm_old`: multiscale integer construction
  realizing arbitrary sequences of permutations at rapidly growing sumset orders `h_1 < ⋯ < h_R`.
* `erratum_putting_pieces_increasing_mu`, `erratum_lem_sumset_at_scales_h_div_d`: compiling
  counterexamples for the two proof-step slips in Sections 2.2 and 4.2.

## Source correspondence

* Section 4.3 (`prop:main-construction`, `thm:old`): `prop_main_construction`, `thm_old`.

## Formalization Notes

* Section 2.2, `prop:putting-together-the-pieces`: `erratum_putting_pieces_increasing_mu` shows
  that the `j > h` factor need not be constant across `k`, and choosing increasing `μ₁ < μ₂`
  inverts the order at `h = 1`.
* Section 4.2, `lem:sumset-at-scales`: `erratum_lem_sumset_at_scales_h_div_d` shows that using
  `h' = ⌊h / d⌋` instead of `⌊h / (d + 1)⌋` violates `(d + 1) * h' ≤ h` and the inclusion
  `∑ i, h' • A_i ⊆ h • A`.
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2412_18598

/-! ### Section 4.3: Main construction and alternative theorem -/

section MainConstruction

/-- Gap-width parameter `γ r = (10 * max n 1) ^ (10 * (r + 1))` depending only on `n` and `R`. -/
def altGamma (n R : ℕ) (r : Fin R) : ℕ :=
  (10 * max n 1) ^ (10 * ((r : ℕ) + 1))

/-- Multiscale sequence `α k m` indexed by `m : Fin (2 ^ R - 1 + 1)` for `k : Fin n`. -/
def altAlpha {n R : ℕ} (σ : Fin R → Equiv.Perm (Fin n)) (k : Fin n)
    (m : Fin (2 ^ R - 1 + 1)) : ℕ :=
  ∑ s : Fin R,
    if Nat.testBit (m : ℕ) (s : ℕ) then
      ((σ s k : ℕ) + 1) * (altGamma n R s / (10 * max n 1))
    else 0

private lemma two_pow_sub_one_add_one (R : ℕ) : 2 ^ R - 1 + 1 = 2 ^ R :=
  Nat.sub_add_cancel Nat.one_le_two_pow

private lemma altBase_ge_ten (n : ℕ) : 10 ≤ 10 * max n 1 := by
  have := le_max_right n 1; omega

private lemma altGamma_pos (n R : ℕ) (r : Fin R) : 1 ≤ altGamma n R r :=
  Nat.one_le_pow _ _ (by have := altBase_ge_ten n; omega)

private lemma altGamma_strictMono (n R : ℕ) : StrictMono (altGamma n R) := fun _ _ hr ↦
  Nat.pow_lt_pow_right (by have := altBase_ge_ten n; omega) (by omega)

private lemma altWeight_bounds {n R : ℕ} (σ : Fin R → Equiv.Perm (Fin n)) (k : Fin n) (s : Fin R) :
    let N := 10 * max n 1
    let w := ((σ s k : ℕ) + 1) * (altGamma n R s / N)
    N ^ (10 * (s : ℕ) + 9) ≤ w ∧ w ≤ N ^ (10 * (s : ℕ) + 10) / 10 := by
  intro N w
  have hN : 10 ≤ N := altBase_ge_ten n
  have hdiv : altGamma n R s / N = N ^ (10 * (s : ℕ) + 9) := by
    dsimp [altGamma, N]
    rw [show 10 * ((s : ℕ) + 1) = (10 * (s : ℕ) + 9) + 1 by omega, pow_succ]
    exact Nat.mul_div_left _ (by omega)
  have hσ_lo : 1 ≤ (σ s k : ℕ) + 1 := Nat.succ_pos _
  have hσ_hi : (σ s k : ℕ) + 1 ≤ max n 1 := by
    have := (σ s k).isLt; have := le_max_left n 1; omega
  dsimp [w]
  rw [hdiv]
  refine ⟨Nat.le_mul_of_pos_left _ hσ_lo, (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
  calc (((σ s k : ℕ) + 1) * N ^ (10 * (s : ℕ) + 9)) * 10
      = (((σ s k : ℕ) + 1) * 10) * N ^ (10 * (s : ℕ) + 9) := by ring
    _ ≤ (max n 1 * 10) * N ^ (10 * (s : ℕ) + 9) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hσ_hi)
    _ = N ^ (10 * (s : ℕ) + 10) := by
        rw [show 10 * (s : ℕ) + 10 = (10 * (s : ℕ) + 9) + 1 by omega, pow_succ]
        dsimp [N]; ring

private lemma sum_altWeight_lt {n : ℕ} (t : ℕ) :
    let N := 10 * max n 1
    ∑ s ∈ Finset.range t, N ^ (10 * s + 10) < N ^ (10 * t + 1) := by
  intro N
  have hN : 10 ≤ N := altBase_ge_ten n
  induction t with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, pow_one]; omega
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have hpow_le : N ^ (10 * t + 1) ≤ N ^ (10 * t + 10) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : ∑ s ∈ Finset.range t, N ^ (10 * s + 10) + N ^ (10 * t + 10) <
        2 * N ^ (10 * t + 10) := by omega
    have h2 : 2 * N ^ (10 * t + 10) ≤ N * N ^ (10 * t + 10) :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : N * N ^ (10 * t + 10) = N ^ (10 * (t + 1) + 1) := by
      rw [show 10 * (t + 1) + 1 = 10 * t + 10 + 1 by omega, pow_succ']
      ring
    omega

private lemma sum_altWeight_filter_lt {n R : ℕ} (σ : Fin R → Equiv.Perm (Fin n)) (k : Fin n)
    (s₀ : Fin R) :
    let N := 10 * max n 1
    let w : Fin R → ℕ := fun s ↦ ((σ s k : ℕ) + 1) * (altGamma n R s / N)
    ∑ s ∈ Finset.univ.filter (· < s₀), w s < N ^ (10 * (s₀ : ℕ) + 1) := by
  intro N w
  have h1 : ∑ s ∈ Finset.univ.filter (· < s₀), w s ≤
      ∑ s ∈ Finset.univ.filter (· < s₀), N ^ (10 * (s : ℕ) + 10) :=
    Finset.sum_le_sum fun s _ ↦ (altWeight_bounds σ k s).2.trans (Nat.div_le_self _ _)
  have h2 : ∑ s ∈ Finset.univ.filter (· < s₀), N ^ (10 * (s : ℕ) + 10) ≤
      ∑ t ∈ Finset.range (s₀ : ℕ), N ^ (10 * t + 10) := by
    rw [← Finset.sum_image (f := fun t ↦ N ^ (10 * t + 10)) (g := Fin.val)
      (fun a _ b _ h ↦ Fin.ext h)]
    refine Finset.sum_le_sum_of_subset fun t ht ↦ ?_
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
  exact lt_of_le_of_lt (h1.trans h2) (sum_altWeight_lt (s₀ : ℕ))

private lemma exists_msb_diff_lt {R m₁ m₂ : ℕ} (hm₁ : m₁ < 2 ^ R) (hm₂ : m₂ < 2 ^ R)
    (hlt : m₁ < m₂) :
    ∃ s₀ : Fin R, Nat.testBit m₁ s₀ = false ∧ Nat.testBit m₂ s₀ = true ∧
      ∀ s : Fin R, s₀ < s → Nat.testBit m₁ s = Nat.testBit m₂ s := by
  let S : Finset (Fin R) :=
    Finset.univ.filter (fun s : Fin R ↦ Nat.testBit m₁ s ≠ Nat.testBit m₂ s)
  have hSne : S.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hEmpty
    have heq_bits : ∀ i : ℕ, Nat.testBit m₁ i = Nat.testBit m₂ i := fun i ↦ by
      by_cases hi : i < R
      · have hnot := hEmpty ⟨i, hi⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        exact hnot
      · have hi' : R ≤ i := Nat.le_of_not_lt hi
        have hm₁' : m₁ < 2 ^ i := lt_of_lt_of_le hm₁ (Nat.pow_le_pow_right (by norm_num) hi')
        have hm₂' : m₂ < 2 ^ i := lt_of_lt_of_le hm₂ (Nat.pow_le_pow_right (by norm_num) hi')
        rw [Nat.testBit_eq_false_of_lt hm₁', Nat.testBit_eq_false_of_lt hm₂']
    exact absurd (Nat.eq_of_testBit_eq heq_bits) (ne_of_lt hlt)
  let s₀ := S.max' hSne
  have hs₀_mem : Nat.testBit m₁ s₀ ≠ Nat.testBit m₂ s₀ :=
    (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hhi : ∀ s : Fin R, s₀ < s → Nat.testBit m₁ s = Nat.testBit m₂ s := fun s hs ↦ by
    by_contra hne
    exact absurd (Finset.le_max' S s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
      (not_le_of_gt hs)
  have hhi_nat : ∀ i : ℕ, (s₀ : ℕ) < i → Nat.testBit m₂ i = Nat.testBit m₁ i := fun i hi ↦ by
    by_cases hiR : i < R
    · exact (hhi ⟨i, hiR⟩ hi).symm
    · have hi' : R ≤ i := Nat.le_of_not_lt hiR
      have hm₂' : m₂ < 2 ^ i := lt_of_lt_of_le hm₂ (Nat.pow_le_pow_right (by norm_num) hi')
      have hm₁' : m₁ < 2 ^ i := lt_of_lt_of_le hm₁ (Nat.pow_le_pow_right (by norm_num) hi')
      rw [Nat.testBit_eq_false_of_lt hm₂', Nat.testBit_eq_false_of_lt hm₁']
  cases hb1 : Nat.testBit m₁ s₀ <;> cases hb2 : Nat.testBit m₂ s₀
  · exact absurd (hb1.trans hb2.symm) hs₀_mem
  · exact ⟨s₀, hb1, hb2, hhi⟩
  · exact absurd (Nat.lt_of_testBit s₀ hb2 hb1 hhi_nat) (not_lt_of_gt hlt)
  · exact absurd (hb1.trans hb2.symm) hs₀_mem

private lemma split_sum_fin {R : ℕ} (f : Fin R → ℕ) (s₀ : Fin R) :
    ∑ s : Fin R, f s =
      (∑ s ∈ Finset.univ.filter (· < s₀), f s) + f s₀ +
        (∑ s ∈ Finset.univ.filter (s₀ < ·), f s) := by
  have hpart : (Finset.univ : Finset (Fin R)) =
      Finset.univ.filter (· < s₀) ∪ ({s₀} ∪ Finset.univ.filter (s₀ < ·)) := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
      true_and, true_iff]
    rcases lt_trichotomy s s₀ with h | rfl | h
    · exact Or.inl h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  have hd1 : Disjoint (Finset.univ.filter (· < s₀)) ({s₀} ∪ Finset.univ.filter (s₀ < ·)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton] at hs1 hs2
    rcases hs2 with rfl | hs2 <;> omega
  have hd2 : Disjoint ({s₀} : Finset (Fin R)) (Finset.univ.filter (s₀ < ·)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
    subst hs1; omega
  conv_lhs => rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
  ring

private lemma altAlpha_zero {n R : ℕ} (σ : Fin R → Equiv.Perm (Fin n)) (k : Fin n) :
    altAlpha σ k 0 = 0 := by
  simp [altAlpha, Nat.zero_testBit]

private lemma altAlpha_strictMono {n R : ℕ} (σ : Fin R → Equiv.Perm (Fin n)) (k : Fin n) :
    StrictMono (altAlpha σ k) := by
  intro m₁ m₂ hm
  have hm₁_lt : (m₁ : ℕ) < 2 ^ R := by simpa [two_pow_sub_one_add_one] using m₁.isLt
  have hm₂_lt : (m₂ : ℕ) < 2 ^ R := by simpa [two_pow_sub_one_add_one] using m₂.isLt
  obtain ⟨s₀, hb1, hb2, hhi⟩ := exists_msb_diff_lt hm₁_lt hm₂_lt hm
  let N := 10 * max n 1
  let w : Fin R → ℕ := fun s ↦ ((σ s k : ℕ) + 1) * (altGamma n R s / N)
  have hN : 10 ≤ N := altBase_ge_ten n
  change ∑ s : Fin R, (if Nat.testBit m₁ s then w s else 0) <
    ∑ s : Fin R, (if Nat.testBit m₂ s then w s else 0)
  rw [split_sum_fin _ s₀, split_sum_fin _ s₀, hb1, hb2]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  have hhi_eq :
      (∑ s ∈ Finset.univ.filter (s₀ < ·), if Nat.testBit m₁ s then w s else 0) =
        ∑ s ∈ Finset.univ.filter (s₀ < ·), if Nat.testBit m₂ s then w s else 0 :=
    Finset.sum_congr rfl fun s hs ↦ by rw [hhi s (Finset.mem_filter.mp hs).2]
  have hlow_lt :
      (∑ s ∈ Finset.univ.filter (· < s₀), if Nat.testBit m₁ s then w s else 0) < w s₀ := by
    have h1 : (∑ s ∈ Finset.univ.filter (· < s₀), if Nat.testBit m₁ s then w s else 0) ≤
        ∑ s ∈ Finset.univ.filter (· < s₀), w s :=
      Finset.sum_le_sum fun s _ ↦ by split_ifs <;> omega
    have h2 : ∑ s ∈ Finset.univ.filter (· < s₀), w s < N ^ (10 * (s₀ : ℕ) + 1) :=
      sum_altWeight_filter_lt σ k s₀
    have h3 : N ^ (10 * (s₀ : ℕ) + 1) ≤ N ^ (10 * (s₀ : ℕ) + 9) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : N ^ (10 * (s₀ : ℕ) + 9) ≤ w s₀ := (altWeight_bounds σ k s₀).1
    omega
  rw [hhi_eq]
  omega

private lemma altAlpha_small_diff {n R : ℕ} (σ : Fin R → Equiv.Perm (Fin n)) (k : Fin n)
    (r : Fin R) (i j : Fin (2 ^ R - 1 + 1))
    (hagree : ∀ s : Fin R, r < s → Nat.testBit i s = Nat.testBit j s) :
    Int.natAbs ((altAlpha σ k i : ℤ) - altAlpha σ k j) ≤ altGamma n R r - 1 := by
  let N := 10 * max n 1
  let w : Fin R → ℕ := fun s ↦ ((σ s k : ℕ) + 1) * (altGamma n R s / N)
  have hN : 10 ≤ N := altBase_ge_ten n
  have hdiff_eq : (altAlpha σ k i : ℤ) - altAlpha σ k j =
      ((∑ s ∈ Finset.univ.filter (· ≤ r), if Nat.testBit i s then w s else 0 : ℕ) : ℤ) -
        ((∑ s ∈ Finset.univ.filter (· ≤ r), if Nat.testBit j s then w s else 0 : ℕ) : ℤ) := by
    have hsplit_r : ∀ m : Fin (2 ^ R - 1 + 1),
        altAlpha σ k m =
          (∑ s ∈ Finset.univ.filter (· ≤ r), if Nat.testBit m s then w s else 0) +
          (∑ s ∈ Finset.univ.filter (r < ·), if Nat.testBit m s then w s else 0) := by
      intro m
      dsimp [altAlpha, w]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ r)]
      congr 2
      ext s
      simp [not_le]
    have htail :
        (∑ s ∈ Finset.univ.filter (r < ·), if Nat.testBit i s then w s else 0) =
          ∑ s ∈ Finset.univ.filter (r < ·), if Nat.testBit j s then w s else 0 :=
      Finset.sum_congr rfl fun s hs ↦ by rw [hagree s (Finset.mem_filter.mp hs).2]
    rw [hsplit_r i, hsplit_r j, htail]
    push_cast; ring
  have hsum_bound : ∑ s ∈ Finset.univ.filter (· ≤ r), w s ≤ altGamma n R r - 1 := by
    have hpart : Finset.univ.filter (· ≤ r) = insert r (Finset.univ.filter (· < r)) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]; omega
    rw [hpart, Finset.sum_insert (by simp)]
    have hwr : w r ≤ altGamma n R r / 10 := by
      have h1 := (altWeight_bounds σ k r).2
      dsimp only [w, altGamma, N] at h1 ⊢
      exact h1
    have hlt : ∑ s ∈ Finset.univ.filter (· < r), w s < N ^ (10 * (r : ℕ) + 1) :=
      sum_altWeight_filter_lt σ k r
    have hpow_le : 10 * N ^ (10 * (r : ℕ) + 1) ≤ altGamma n R r := by
      dsimp [altGamma, N]
      calc 10 * N ^ (10 * (r : ℕ) + 1)
          ≤ N * N ^ (10 * (r : ℕ) + 1) := Nat.mul_le_mul_right _ hN
        _ = N ^ (10 * (r : ℕ) + 2) := by rw [← pow_succ']
        _ ≤ N ^ (10 * ((r : ℕ) + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt_div : ∑ s ∈ Finset.univ.filter (· < r), w s ≤ altGamma n R r / 10 :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hγ_big : 10 ≤ altGamma n R r := by
      calc 10 ≤ N := hN
        _ = N ^ 1 := (pow_one N).symm
        _ ≤ N ^ (10 * ((r : ℕ) + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hi_le : (∑ s ∈ Finset.univ.filter (· ≤ r), if Nat.testBit i s then w s else 0) ≤
      altGamma n R r - 1 :=
    (Finset.sum_le_sum fun s _ ↦ by split_ifs <;> omega).trans hsum_bound
  have hj_le : (∑ s ∈ Finset.univ.filter (· ≤ r), if Nat.testBit j s then w s else 0) ≤
      altGamma n R r - 1 :=
    (Finset.sum_le_sum fun s _ ↦ by split_ifs <;> omega).trans hsum_bound
  rw [hdiff_eq]
  omega

private lemma altAlpha_large_diff {n R : ℕ} (σ : Fin R → Equiv.Perm (Fin n)) (k : Fin n)
    (r : Fin R) (i j : Fin (2 ^ R - 1 + 1))
    (hdiff : ∃ s : Fin R, r < s ∧ Nat.testBit i s ≠ Nat.testBit j s) :
    altGamma n R r + 2 ≤ Int.natAbs ((altAlpha σ k i : ℤ) - altAlpha σ k j) := by
  let S := Finset.univ.filter (fun s : Fin R ↦ r < s ∧ Nat.testBit i s ≠ Nat.testBit j s)
  have hSne : S.Nonempty := by
    obtain ⟨s, hs⟩ := hdiff
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
  let s₀ := S.max' hSne
  have hs₀_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
  have hrs₀ : r < s₀ := hs₀_mem.2.1
  have hne_s₀ : Nat.testBit i s₀ ≠ Nat.testBit j s₀ := hs₀_mem.2.2
  have hhi : ∀ s : Fin R, s₀ < s → Nat.testBit i s = Nat.testBit j s := fun s hs ↦ by
    by_contra hne
    have hmem : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs₀.trans hs, hne⟩
    exact absurd (Finset.le_max' S s hmem) (not_le_of_gt hs)
  let N := 10 * max n 1
  let w : Fin R → ℕ := fun s ↦ ((σ s k : ℕ) + 1) * (altGamma n R s / N)
  have hN : 10 ≤ N := altBase_ge_ten n
  have hbound_ordered : ∀ a b : Fin (2 ^ R - 1 + 1),
      Nat.testBit a s₀ = false → Nat.testBit b s₀ = true →
      (∀ s : Fin R, s₀ < s → Nat.testBit a s = Nat.testBit b s) →
      altGamma n R r + 2 ≤ altAlpha σ k b - altAlpha σ k a := by
    intro a b ha0 hb0 hab_hi
    change altGamma n R r + 2 ≤
      (∑ s : Fin R, if Nat.testBit b s then w s else 0) -
        ∑ s : Fin R, if Nat.testBit a s then w s else 0
    rw [split_sum_fin _ s₀, split_sum_fin _ s₀, ha0, hb0]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    have hhi_eq :
        (∑ s ∈ Finset.univ.filter (s₀ < ·), if Nat.testBit a s then w s else 0) =
          ∑ s ∈ Finset.univ.filter (s₀ < ·), if Nat.testBit b s then w s else 0 :=
      Finset.sum_congr rfl fun s hs ↦ by rw [hab_hi s (Finset.mem_filter.mp hs).2]
    have hlow_a : (∑ s ∈ Finset.univ.filter (· < s₀), if Nat.testBit a s then w s else 0) <
        N ^ (10 * (s₀ : ℕ) + 1) :=
      lt_of_le_of_lt (Finset.sum_le_sum fun s _ ↦ by
        split_ifs
        · exact le_rfl
        · exact Nat.zero_le _)
        (sum_altWeight_filter_lt σ k s₀)
    have hws₀ : N ^ (10 * (s₀ : ℕ) + 9) ≤ w s₀ := (altWeight_bounds σ k s₀).1
    have hN8 : 3 * N ^ (10 * (s₀ : ℕ) + 1) ≤ N ^ (10 * (s₀ : ℕ) + 9) := by
      calc 3 * N ^ (10 * (s₀ : ℕ) + 1)
          ≤ N ^ 8 * N ^ (10 * (s₀ : ℕ) + 1) :=
            Nat.mul_le_mul_right _ (by
              have h10_8 : 3 ≤ 10 ^ 8 := by norm_num
              exact h10_8.trans (Nat.pow_le_pow_left hN 8))
        _ = N ^ (10 * (s₀ : ℕ) + 9) := by rw [← pow_add]; congr 1; omega
    have hγ_le : altGamma n R r ≤ N ^ (10 * (s₀ : ℕ) + 1) := by
      dsimp [altGamma, N]
      exact Nat.pow_le_pow_right (by omega) (by have : (r : ℕ) < (s₀ : ℕ) := hrs₀; omega)
    have hγ_big : 2 ≤ altGamma n R r := by
      calc 2 ≤ N := by omega
        _ = N ^ 1 := (pow_one N).symm
        _ ≤ altGamma n R r := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hhi_eq]
    omega
  cases hai : Nat.testBit i s₀ <;> cases haj : Nat.testBit j s₀
  · exact absurd (hai.trans haj.symm) hne_s₀
  · have h := hbound_ordered i j hai haj hhi
    omega
  · have h := hbound_ordered j i haj hai (fun s hs ↦ (hhi s hs).symm)
    omega
  · exact absurd (hai.trans haj.symm) hne_s₀

private lemma clumpSetoid_altAlpha_iff {n R : ℕ} (σ : Fin R → Equiv.Perm (Fin n)) (k : Fin n)
    (r : Fin R) (i j : Fin (2 ^ R - 1 + 1)) :
    (clumpSetoid (altAlpha σ k) (altGamma n R r)).r i j ↔
      ∀ s : Fin R, r < s → Nat.testBit i s = Nat.testBit j s := by
  constructor
  · intro hij
    induction hij with
    | rel a b hab =>
      rw [clumpRel_def] at hab
      by_contra hnot
      push Not at hnot
      have hbig := altAlpha_large_diff σ k r a b hnot
      have hpos := altGamma_pos n R r
      omega
    | refl _ => intro _ _; rfl
    | symm _ _ _ ih => intro s hs; exact (ih s hs).symm
    | trans _ _ _ _ _ ih1 ih2 => intro s hs; exact (ih1 s hs).trans (ih2 s hs)
  · intro hagree
    exact Relation.EqvGen.rel _ _ (altAlpha_small_diff σ k r i j hagree)

private def fromBits {R : ℕ} (b : Fin R → Bool) : ℕ :=
  ∑ s : Fin R, if b s then 2 ^ (s : ℕ) else 0

private lemma fromBits_lt {R : ℕ} (b : Fin R → Bool) : fromBits b < 2 ^ R := by
  induction R with
  | zero => simp [fromBits]
  | succ R ih =>
    dsimp [fromBits]
    rw [Fin.sum_univ_succ]
    have hrec : (∑ i : Fin R, if b i.succ then 2 ^ (i.succ : ℕ) else 0) =
        2 * fromBits (b ∘ Fin.succ) := by
      dsimp [fromBits]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [pow_succ']
    rw [hrec]
    have h1 := ih (b ∘ Fin.succ)
    simp only [Fin.val_zero, pow_zero]
    split_ifs <;> rw [pow_succ'] <;> omega

private lemma testBit_fromBits {R : ℕ} (b : Fin R → Bool) (s : Fin R) :
    Nat.testBit (fromBits b) (s : ℕ) = b s := by
  induction R with
  | zero => exact Fin.elim0 s
  | succ R ih =>
    have hrec : fromBits b = Nat.bit (b 0) (fromBits (b ∘ Fin.succ)) := by
      dsimp [fromBits]
      rw [Fin.sum_univ_succ]
      have htail : (∑ i : Fin R, if b i.succ then 2 ^ (i.succ : ℕ) else 0) =
          2 * fromBits (b ∘ Fin.succ) := by
        dsimp [fromBits]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [pow_succ']
      simp only [Fin.val_zero, pow_zero]
      rw [htail]
      dsimp [fromBits]
      cases hb0 : b 0 <;> simp [Nat.bit_val]
      ring
    rw [hrec]
    cases s using Fin.cases with
    | zero => simp
    | succ s' =>
      change Nat.testBit (Nat.bit (b 0) (fromBits (b ∘ Fin.succ))) ((s' : ℕ) + 1) = b s'.succ
      rw [Nat.testBit_bit_succ]
      exact ih (b ∘ Fin.succ) s'

private def bitTailSetoid (R : ℕ) (r : Fin R) : Setoid (Fin (2 ^ R - 1 + 1)) where
  r i j := ∀ s : Fin R, r < s → Nat.testBit i s = Nat.testBit j s
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h s hs ↦ (h s hs).symm,
    fun h1 h2 s hs ↦ (h1 s hs).trans (h2 s hs)⟩

private instance (R : ℕ) (r : Fin R) : DecidableRel (bitTailSetoid R r).r :=
  fun _ _ ↦ Fintype.decidableForallFintype

private lemma clumpExponent_altAlpha_eq {n R : ℕ} (σ : Fin R → Equiv.Perm (Fin n)) (k : Fin n)
    (r : Fin R) :
    let N := 10 * max n 1
    let w : Fin R → ℕ := fun s ↦ ((σ s k : ℕ) + 1) * (altGamma n R s / N)
    clumpExponent (altAlpha σ k) (altGamma n R r) =
      Fintype.card (Quotient (bitTailSetoid R r)) *
        ((∑ s ∈ Finset.univ.filter (· ≤ r), w s) + altGamma n R r + 1) := by
  intro N w
  have heqv : ∀ C : Quotient (clumpSetoid (altAlpha σ k) (altGamma n R r)),
      clumpMax (altAlpha σ k) (altGamma n R r) C -
        clumpMin (altAlpha σ k) (altGamma n R r) C =
      ∑ s ∈ Finset.univ.filter (· ≤ r), w s := by
    intro C
    refine Quotient.inductionOn C fun i₀ ↦ ?_
    let loBits : Fin R → Bool := fun s ↦ if r < s then Nat.testBit i₀ s else false
    let hiBits : Fin R → Bool := fun s ↦ if r < s then Nat.testBit i₀ s else true
    have hlt_lo : fromBits loBits < 2 ^ R - 1 + 1 := by
      rw [two_pow_sub_one_add_one]; exact fromBits_lt loBits
    have hlt_hi : fromBits hiBits < 2 ^ R - 1 + 1 := by
      rw [two_pow_sub_one_add_one]; exact fromBits_lt hiBits
    let i_lo : Fin (2 ^ R - 1 + 1) := ⟨fromBits loBits, hlt_lo⟩
    let i_hi : Fin (2 ^ R - 1 + 1) := ⟨fromBits hiBits, hlt_hi⟩
    have hlo_mem : i_lo ∈ clumpFiber (altAlpha σ k) (altGamma n R r) ⟦i₀⟧ := by
      rw [mem_clumpFiber_iff]
      refine Quotient.sound ((clumpSetoid_altAlpha_iff σ k r i_lo i₀).mpr ?_)
      intro s hs
      change Nat.testBit (fromBits loBits) s = Nat.testBit i₀ s
      rw [testBit_fromBits]
      simp [loBits, hs]
    have hhi_mem : i_hi ∈ clumpFiber (altAlpha σ k) (altGamma n R r) ⟦i₀⟧ := by
      rw [mem_clumpFiber_iff]
      refine Quotient.sound ((clumpSetoid_altAlpha_iff σ k r i_hi i₀).mpr ?_)
      intro s hs
      change Nat.testBit (fromBits hiBits) s = Nat.testBit i₀ s
      rw [testBit_fromBits]
      simp [hiBits, hs]
    have hmin_eq : clumpMin (altAlpha σ k) (altGamma n R r) ⟦i₀⟧ = altAlpha σ k i_lo := by
      refine le_antisymm ?_ ?_
      · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hlo_mem)
      · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
        have hj_rel := (clumpSetoid_altAlpha_iff σ k r j i₀).mp
          (Quotient.exact (Finset.mem_filter.mp hj).2)
        refine Finset.sum_le_sum fun s _ ↦ ?_
        change (if Nat.testBit (fromBits loBits) s then w s else 0) ≤
          if Nat.testBit j s then w s else 0
        rw [testBit_fromBits]
        by_cases hrs : r < s
        · simp [loBits, hrs, hj_rel s hrs]
        · simp [loBits, hrs]
    have hmax_eq : clumpMax (altAlpha σ k) (altGamma n R r) ⟦i₀⟧ = altAlpha σ k i_hi := by
      refine le_antisymm ?_ ?_
      · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
        have hj_rel := (clumpSetoid_altAlpha_iff σ k r j i₀).mp
          (Quotient.exact (Finset.mem_filter.mp hj).2)
        refine Finset.sum_le_sum fun s _ ↦ ?_
        change (if Nat.testBit j s then w s else 0) ≤
          if Nat.testBit (fromBits hiBits) s then w s else 0
        rw [testBit_fromBits]
        by_cases hrs : r < s
        · simp [hiBits, hrs, hj_rel s hrs]
        · simp [hiBits, hrs]; split_ifs <;> omega
      · exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hhi_mem)
    rw [hmin_eq, hmax_eq]
    have hsplit : ∀ b : Fin R → Bool, ∀ m : Fin (2 ^ R - 1 + 1),
        (∀ s : Fin R, Nat.testBit m s = b s) →
        altAlpha σ k m =
          (∑ s ∈ Finset.univ.filter (· ≤ r), if b s then w s else 0) +
          (∑ s ∈ Finset.univ.filter (r < ·), if b s then w s else 0) := by
      intro b m hm
      dsimp [altAlpha, w]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ r)]
      congr 1
      · refine Finset.sum_congr rfl fun s _ ↦ by rw [hm s]
      · refine Finset.sum_congr (by ext s; simp [not_le]) fun s _ ↦ by rw [hm s]
    have hlo_eq := hsplit loBits i_lo (fun s ↦ testBit_fromBits loBits s)
    have hhi_eq := hsplit hiBits i_hi (fun s ↦ testBit_fromBits hiBits s)
    have hlow_zero : ∑ s ∈ Finset.univ.filter (· ≤ r), (if loBits s then w s else 0) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        have hnot : ¬ r < s := not_lt_of_ge (Finset.mem_filter.mp hs).2
        simp [loBits, hnot]
    have hhigh_full : ∑ s ∈ Finset.univ.filter (· ≤ r), (if hiBits s then w s else 0) =
        ∑ s ∈ Finset.univ.filter (· ≤ r), w s :=
      Finset.sum_congr rfl fun s hs ↦ by
        have hnot : ¬ r < s := not_lt_of_ge (Finset.mem_filter.mp hs).2
        simp [hiBits, hnot]
    have htail_eq :
        ∑ s ∈ Finset.univ.filter (r < ·), (if loBits s then w s else 0) =
          ∑ s ∈ Finset.univ.filter (r < ·), (if hiBits s then w s else 0) :=
      Finset.sum_congr rfl fun s hs ↦ by
        have hrs := (Finset.mem_filter.mp hs).2
        simp [loBits, hiBits, hrs]
    rw [hhi_eq, hlo_eq, hlow_zero, hhigh_full, htail_eq, zero_add]
    omega
  rw [clumpExponent_def]
  have hsum_const : ∑ C : Quotient (clumpSetoid (altAlpha σ k) (altGamma n R r)),
      (clumpMax (altAlpha σ k) (altGamma n R r) C -
        clumpMin (altAlpha σ k) (altGamma n R r) C + altGamma n R r + 1) =
      Fintype.card (Quotient (clumpSetoid (altAlpha σ k) (altGamma n R r))) *
        ((∑ s ∈ Finset.univ.filter (· ≤ r), w s) + altGamma n R r + 1) := by
    calc ∑ C : Quotient (clumpSetoid (altAlpha σ k) (altGamma n R r)),
          (clumpMax (altAlpha σ k) (altGamma n R r) C -
            clumpMin (altAlpha σ k) (altGamma n R r) C + altGamma n R r + 1)
        = ∑ _C : Quotient (clumpSetoid (altAlpha σ k) (altGamma n R r)),
            ((∑ s ∈ Finset.univ.filter (· ≤ r), w s) + altGamma n R r + 1) :=
          Finset.sum_congr rfl fun C _ ↦ by rw [heqv C]
      _ = Fintype.card (Quotient (clumpSetoid (altAlpha σ k) (altGamma n R r))) *
            ((∑ s ∈ Finset.univ.filter (· ≤ r), w s) + altGamma n R r + 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hsum_const]
  congr 1
  refine Fintype.card_congr ?_
  exact Quotient.congr (Equiv.refl _) (fun a b ↦ clumpSetoid_altAlpha_iff σ k r a b)

/-- Main construction (`prop:main-construction`): `altGamma n R` depends only on `n, R`, and
for any `σ : Fin R → Equiv.Perm (Fin n)` the sequences `altAlpha σ k` satisfy `α k 0 = 0`,
`StrictMono (α k)`, the pairwise gap condition for every `γ r`, and
`HasSameRelOrder (fun k ↦ clumpExponent (altAlpha σ k) (altGamma n R r)) (σ r)`. -/
theorem prop_main_construction (n R : ℕ) (σ : Fin R → Equiv.Perm (Fin n)) :
    StrictMono (altGamma n R) ∧
    (∀ r : Fin R, 1 ≤ altGamma n R r) ∧
    (∀ k : Fin n, altAlpha σ k 0 = 0 ∧ StrictMono (altAlpha σ k)) ∧
    (∀ (r : Fin R) (k : Fin n) (i j : Fin (2 ^ R - 1 + 1)),
      Int.natAbs ((altAlpha σ k i : ℤ) - altAlpha σ k j) ≤ altGamma n R r - 1 ∨
        altGamma n R r + 2 ≤ Int.natAbs ((altAlpha σ k i : ℤ) - altAlpha σ k j)) ∧
    (∀ r : Fin R,
      HasSameRelOrder (fun k ↦ clumpExponent (altAlpha σ k) (altGamma n R r)) (σ r)) := by
  refine ⟨altGamma_strictMono n R, altGamma_pos n R,
    fun k ↦ ⟨altAlpha_zero σ k, altAlpha_strictMono σ k⟩, ?_, ?_⟩
  · intro r k i j
    by_cases hagree : ∀ s : Fin R, r < s → Nat.testBit i s = Nat.testBit j s
    · exact Or.inl (altAlpha_small_diff σ k r i j hagree)
    · push Not at hagree
      exact Or.inr (altAlpha_large_diff σ k r i j hagree)
  · intro r
    rw [HasSameRelOrder.perm_iff_lt]
    intro k₁ k₂
    let N := 10 * max n 1
    let w : Fin n → Fin R → ℕ := fun k s ↦ ((σ s k : ℕ) + 1) * (altGamma n R s / N)
    rw [clumpExponent_altAlpha_eq σ k₁ r, clumpExponent_altAlpha_eq σ k₂ r]
    have hcard_pos : 0 < Fintype.card (Quotient (bitTailSetoid R r)) := Fintype.card_pos
    have hpart_r : ∀ k : Fin n,
        ∑ s ∈ Finset.univ.filter (· ≤ r), w k s =
          (∑ s ∈ Finset.univ.filter (· < r), w k s) + w k r := by
      intro k
      have hset : Finset.univ.filter (· ≤ r) = insert r (Finset.univ.filter (· < r)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp), add_comm]
    have hsum_lt_of_lt : ∀ a b : Fin n, σ r a < σ r b →
        ∑ s ∈ Finset.univ.filter (· ≤ r), w a s <
          ∑ s ∈ Finset.univ.filter (· ≤ r), w b s := by
      intro a b hab
      rw [hpart_r a, hpart_r b]
      have hdiv : altGamma n R r / N = N ^ (10 * (r : ℕ) + 9) := by
        dsimp [altGamma, N]
        rw [show 10 * ((r : ℕ) + 1) = (10 * (r : ℕ) + 9) + 1 by omega, pow_succ]
        exact Nat.mul_div_left _ (by have := altBase_ge_ten n; omega)
      have hdiff_w : w a r + N ^ (10 * (r : ℕ) + 9) ≤ w b r := by
        dsimp [w]
        rw [hdiv]
        have hlt_val : (σ r a : ℕ) + 1 ≤ (σ r b : ℕ) := by exact Fin.lt_def.mp hab
        calc ((σ r a : ℕ) + 1) * N ^ (10 * (r : ℕ) + 9) + N ^ (10 * (r : ℕ) + 9)
            = ((σ r a : ℕ) + 2) * N ^ (10 * (r : ℕ) + 9) := by ring
          _ ≤ ((σ r b : ℕ) + 1) * N ^ (10 * (r : ℕ) + 9) :=
              Nat.mul_le_mul_right _ (by omega)
      have hlow_a : ∑ s ∈ Finset.univ.filter (· < r), w a s < N ^ (10 * (r : ℕ) + 1) :=
        sum_altWeight_filter_lt σ a r
      have hpow_le : N ^ (10 * (r : ℕ) + 1) ≤ N ^ (10 * (r : ℕ) + 9) :=
        Nat.pow_le_pow_right (by have := altBase_ge_ten n; omega) (by omega)
      omega
    constructor
    · intro hlt
      rcases lt_trichotomy (σ r k₁) (σ r k₂) with h | h | h
      · exact h
      · have hk : k₁ = k₂ := (σ r).injective h
        subst hk; exact absurd hlt (lt_irrefl _)
      · have hrev := hsum_lt_of_lt k₂ k₁ h
        dsimp only [w, N] at hrev
        have hlt' := Nat.lt_of_mul_lt_mul_left hlt
        dsimp only at hlt'
        omega
    · intro hlt
      have hsum := hsum_lt_of_lt k₁ k₂ hlt
      dsimp only [w, N] at hsum
      refine Nat.mul_lt_mul_of_pos_left ?_ hcard_pos
      dsimp only
      omega

/-- Alternative theorem in the integers (`thm:old`): for every `n, R : ℕ`, there exists a
strictly increasing sequence `h : Fin R → ℕ` (with `1 ≤ h r`, independent of the permutations)
such that for every `σ : Fin R → Equiv.Perm (Fin n)`, there exist nonempty finsets
`A : Fin n → Finset ℤ` whose `h r`-fold iterated sumset cardinalities realize the relative
order of `σ r` for every `r : Fin R`. -/
theorem thm_old (n R : ℕ) :
    ∃ h : Fin R → ℕ, StrictMono h ∧ (∀ r : Fin R, 1 ≤ h r) ∧
      ∀ σ : Fin R → Equiv.Perm (Fin n),
        ∃ A : Fin n → Finset ℤ, (∀ k, (A k).Nonempty) ∧
          ∀ r : Fin R, HasSameRelOrder (fun k ↦ #(h r • A k)) (σ r) := by
  let d := 2 ^ R - 1
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hscales⟩ := lem_sumset_at_scales_pow d
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (c₂ / c₁)
  let M : ℕ := max (2 * (d + 1)) (M₀ + 1)
  have hM_ge : 2 * (d + 1) ≤ M := le_max_left _ _
  have hM_gt1 : 1 < M := by omega
  have hM_pos_real : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hc_ratio : c₂ < c₁ * (M : ℝ) := by
    have hM_gt : c₂ / c₁ < (M : ℝ) :=
      lt_of_lt_of_le hM₀ (by exact_mod_cast le_trans (Nat.le_succ M₀) (le_max_right _ _))
    rw [mul_comm]
    exact (div_lt_iff₀ hc₁).mp hM_gt
  refine ⟨fun r ↦ M ^ altGamma n R r, ?_, ?_, ?_⟩
  · intro r₁ r₂ hr
    exact Nat.pow_lt_pow_right hM_gt1 (altGamma_strictMono n R hr)
  · intro r
    exact Nat.one_le_pow _ _ (by omega)
  · intro σ
    obtain ⟨_, hγ_pos, hα_prop, hα_gap, hord⟩ := prop_main_construction n R σ
    let A : Fin n → Finset ℤ :=
      fun k ↦ Finset.univ.biUnion
        (fun i ↦ (Finset.Icc 0 (M : ℤ)).image ((M : ℤ) ^ altAlpha σ k i * ·))
    refine ⟨A, fun k ↦ ⟨0, Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg M⟩, by ring⟩⟩⟩, ?_⟩
    intro r
    rw [HasSameRelOrder.perm_iff_lt]
    intro k₁ k₂
    have hfwd : ∀ a b : Fin n, σ r a < σ r b →
        #(M ^ altGamma n R r • A a) < #(M ^ altGamma n R r • A b) := by
      intro a b hab
      have hba := hscales (altAlpha σ a) (hα_prop a).1 (hα_prop a).2 (altGamma n R r)
        (hγ_pos r) (hα_gap r a) M hM_ge
      have hbb := hscales (altAlpha σ b) (hα_prop b).1 (hα_prop b).2 (altGamma n R r)
        (hγ_pos r) (hα_gap r b) M hM_ge
      have hE_lt : clumpExponent (altAlpha σ a) (altGamma n R r) + 1 ≤
          clumpExponent (altAlpha σ b) (altGamma n R r) := ((hord r).lt_iff a b).mpr hab
      have hpow_le : (M : ℝ) ^ (clumpExponent (altAlpha σ a) (altGamma n R r) + 1) ≤
          (M : ℝ) ^ clumpExponent (altAlpha σ b) (altGamma n R r) :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ M)) hE_lt
      have hreal_lt : (#(M ^ altGamma n R r • A a) : ℝ) < (#(M ^ altGamma n R r • A b) : ℝ) := by
        calc (#(M ^ altGamma n R r • A a) : ℝ)
            ≤ c₂ * (M : ℝ) ^ clumpExponent (altAlpha σ a) (altGamma n R r) := hba.2
          _ < (c₁ * (M : ℝ)) * (M : ℝ) ^ clumpExponent (altAlpha σ a) (altGamma n R r) :=
              mul_lt_mul_of_pos_right hc_ratio (pow_pos hM_pos_real _)
          _ = c₁ * (M : ℝ) ^ (clumpExponent (altAlpha σ a) (altGamma n R r) + 1) := by
              rw [pow_succ']; ring
          _ ≤ c₁ * (M : ℝ) ^ clumpExponent (altAlpha σ b) (altGamma n R r) :=
              mul_le_mul_of_nonneg_left hpow_le hc₁.le
          _ ≤ (#(M ^ altGamma n R r • A b) : ℝ) := hbb.1
      exact_mod_cast hreal_lt
    constructor
    · intro hlt
      rcases lt_trichotomy (σ r k₁) (σ r k₂) with h | h | h
      · exact h
      · have hk : k₁ = k₂ := (σ r).injective h; subst hk; exact absurd hlt (lt_irrefl _)
      · exact absurd hlt (not_lt_of_gt (hfwd k₂ k₁ h))
    · exact hfwd k₁ k₂

end MainConstruction

/-! ### Proof-step errata counterexamples -/

section ErrataCounterexamples

/-- Counterexample for the proof-step slip in Section 2.2 (`prop:putting-together-the-pieces`,
lines 179–181): with `H = 2`, `n = 2`, `G = ℤ`, the building blocks
`B 0 0 = {0, 1, 3, 4}`, `B 0 1 = {0, 1, 2, 3, 4}` and
`B 1 0 = {0, 1, 4, 5}`, `B 1 1 = {0, 1, 2, 3, 4, 5}` satisfy all hypotheses of
`prop:putting-together-the-pieces`, yet for `σ 0 = id` and `σ 1 = Equiv.swap 0 1`,
the `j > h` factor at `h = 1` (`j = 1`) is not constant across `k`, and for every `μ₀ < μ₁`
the Cartesian product sets `A_k` have `#(1 • A 1) < #(1 • A 0)`, inverting `σ 0`. -/
theorem erratum_putting_pieces_increasing_mu :
    let B : Fin 2 → Fin 2 → Finset ℤ :=
      ![![{0, 1, 3, 4}, {0, 1, 2, 3, 4}], ![{0, 1, 4, 5}, {0, 1, 2, 3, 4, 5}]]
    let σ : Fin 2 → Equiv.Perm (Fin 2) := ![Equiv.refl (Fin 2), Equiv.swap 0 1]
    (∀ j : Fin 2, #((j.val + 1) • B j 0) < #((j.val + 1) • B j 1)) ∧
    (∀ j : Fin 2, ∀ h' : ℕ, j.val + 1 < h' → #(h' • B j 0) = #(h' • B j 1)) ∧
    (#(1 • B 1 (σ 1 0)) ≠ #(1 • B 1 (σ 1 1))) ∧
    (∀ μ₀ μ₁ : ℕ, μ₀ < μ₁ →
      let A : Fin 2 → Finset (Fin (μ₀ + μ₁) → ℤ) := fun k ↦
        Fintype.piFinset (fun i : Fin (μ₀ + μ₁) ↦ if (i : ℕ) < μ₀ then B 0 (σ 0 k) else B 1 (σ 1 k))
      #(1 • A 1) < #(1 • A 0) ∧ ¬ HasSameRelOrder (fun k ↦ #(1 • A k)) (σ 0)) := by
  intro B σ
  have hB0_ge2 : ∀ h' : ℕ, 2 ≤ h' → h' • B 0 0 = Finset.Icc 0 (4 * (h' : ℤ)) := by
    intro h' hh'
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hh'
    clear hh'
    induction t with
    | zero => decide
    | succ t ih =>
      rw [← Nat.add_assoc, succ_nsmul, ih]
      have h1 : (Finset.Icc 0 (4 * ((2 + t : ℕ) : ℤ)) + B 0 0) =
          Finset.Icc 0 (4 * ((2 + t + 1 : ℕ) : ℤ)) := by
        ext z
        simp only [Finset.mem_add, Finset.mem_Icc]
        constructor
        · rintro ⟨a, ⟨ha0, ha1⟩, b, hb, rfl⟩
          have hb_range : b = 0 ∨ b = 1 ∨ b = 3 ∨ b = 4 := by
            simpa [B] using hb
          rcases hb_range with rfl | rfl | rfl | rfl <;> constructor <;> push_cast <;> omega
        · rintro ⟨hz0, hz1⟩
          by_cases hz_top : z ≤ 4 * ((2 + t : ℕ) : ℤ)
          · refine ⟨z, ⟨hz0, hz_top⟩, 0, by simp [B], by omega⟩
          · refine ⟨z - 4, ⟨by omega, by push_cast at hz1; omega⟩, 4, by simp [B], by omega⟩
      exact h1
  have hB01_ge1 : ∀ h' : ℕ, 1 ≤ h' → h' • B 0 1 = Finset.Icc 0 (4 * (h' : ℤ)) := by
    intro h' _
    have hset : B 0 1 = Finset.Icc 0 4 := by decide
    rw [hset, nsmul_Icc_int (by norm_num)]
    congr 1; ring
  have hB1_ge3 : ∀ h' : ℕ, 3 ≤ h' → h' • B 1 0 = Finset.Icc 0 (5 * (h' : ℤ)) := by
    intro h' hh'
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hh'
    clear hh'
    induction t with
    | zero => decide
    | succ t ih =>
      rw [← Nat.add_assoc, succ_nsmul, ih]
      ext z
      simp only [Finset.mem_add, Finset.mem_Icc]
      constructor
      · rintro ⟨a, ⟨ha0, ha1⟩, b, hb, rfl⟩
        have hb_range : b = 0 ∨ b = 1 ∨ b = 4 ∨ b = 5 := by
          simpa [B] using hb
        rcases hb_range with rfl | rfl | rfl | rfl <;> constructor <;> push_cast <;> omega
      · rintro ⟨hz0, hz1⟩
        by_cases hz_top : z ≤ 5 * ((3 + t : ℕ) : ℤ)
        · refine ⟨z, ⟨hz0, hz_top⟩, 0, by simp [B], by omega⟩
        · refine ⟨z - 5, ⟨by omega, by push_cast at hz1; omega⟩, 5, by simp [B], by omega⟩
  have hB11_ge1 : ∀ h' : ℕ, 1 ≤ h' → h' • B 1 1 = Finset.Icc 0 (5 * (h' : ℤ)) := by
    intro h' _
    have hset : B 1 1 = Finset.Icc 0 5 := by decide
    rw [hset, nsmul_Icc_int (by norm_num)]
    congr 1; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> decide
  · intro j h' hh'
    fin_cases j
    · dsimp; rw [hB0_ge2 h' hh', hB01_ge1 h' (by omega)]
    · dsimp; rw [hB1_ge3 h' hh', hB11_ge1 h' (by omega)]
  · decide
  · intro μ₀ μ₁ hμ A
    have hcard : ∀ k : Fin 2,
        #(1 • A k) = (#(B 0 (σ 0 k))) ^ μ₀ * (#(B 1 (σ 1 k))) ^ μ₁ := by
      intro k
      dsimp [A]
      rw [card_nsmul_piFinset]
      simp only [one_nsmul]
      have hsplit : (∏ i : Fin (μ₀ + μ₁),
            #(if (i : ℕ) < μ₀ then B 0 (σ 0 k) else B 1 (σ 1 k))) =
          (∏ i ∈ Finset.univ.filter (fun i : Fin (μ₀ + μ₁) ↦ (i : ℕ) < μ₀),
            #(B 0 (σ 0 k))) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin (μ₀ + μ₁) ↦ ¬ (i : ℕ) < μ₀),
            #(B 1 (σ 1 k))) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun i : Fin (μ₀ + μ₁) ↦ (i : ℕ) < μ₀)]
        congr 1
        · refine Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
        · refine Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      rw [hsplit, Finset.prod_const, Finset.prod_const]
      have hc1 : #(Finset.univ.filter (fun i : Fin (μ₀ + μ₁) ↦ (i : ℕ) < μ₀)) = μ₀ := by
        have himg : Finset.univ.filter (fun i : Fin (μ₀ + μ₁) ↦ (i : ℕ) < μ₀) =
            Finset.univ.image (Fin.castAdd μ₁) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff,
            Fin.val_castAdd]
          constructor
          · intro hi; exact ⟨⟨(i : ℕ), hi⟩, rfl⟩
          · rintro ⟨j, hj⟩; rw [← hj]; exact j.isLt
        rw [himg, Finset.card_image_of_injective _ (Fin.castAdd_injective μ₀ μ₁),
          Finset.card_univ, Fintype.card_fin]
      have hc2 : #(Finset.univ.filter (fun i : Fin (μ₀ + μ₁) ↦ ¬ (i : ℕ) < μ₀)) = μ₁ := by
        have hc_add := Finset.card_filter_add_card_filter_not
          (s := Finset.univ) (p := fun i : Fin (μ₀ + μ₁) ↦ (i : ℕ) < μ₀)
        rw [Finset.card_univ, Fintype.card_fin, hc1] at hc_add
        omega
      rw [hc1, hc2]
    have hb00 : #(B 0 (σ 0 0)) = 4 := by clear μ₀ μ₁ hμ A hcard; decide
    have hb10 : #(B 1 (σ 1 0)) = 6 := by clear μ₀ μ₁ hμ A hcard; decide
    have hb01 : #(B 0 (σ 0 1)) = 5 := by clear μ₀ μ₁ hμ A hcard; decide
    have hb11 : #(B 1 (σ 1 1)) = 4 := by clear μ₀ μ₁ hμ A hcard; decide
    have hc0 : #(1 • A 0) = 4 ^ μ₀ * 6 ^ μ₁ := by rw [hcard 0, hb00, hb10]
    have hc1 : #(1 • A 1) = 5 ^ μ₀ * 4 ^ μ₁ := by rw [hcard 1, hb01, hb11]
    have hlt_pow : 5 ^ μ₀ * 4 ^ μ₁ < 4 ^ μ₀ * 6 ^ μ₁ := by
      have hdiff : 1 ≤ μ₁ - μ₀ := by omega
      have hdecomp : μ₁ = μ₀ + (μ₁ - μ₀) := by omega
      rw [hdecomp, pow_add, pow_add, ← mul_assoc, ← mul_assoc]
      have hleft : 5 ^ μ₀ * 4 ^ μ₀ ≤ 4 ^ μ₀ * 6 ^ μ₀ := by
        rw [← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left (by norm_num) μ₀
      have hright : 4 ^ (μ₁ - μ₀) < 6 ^ (μ₁ - μ₀) :=
        Nat.pow_lt_pow_left (by norm_num) (by omega)
      calc 5 ^ μ₀ * 4 ^ μ₀ * 4 ^ (μ₁ - μ₀)
          ≤ (4 ^ μ₀ * 6 ^ μ₀) * 4 ^ (μ₁ - μ₀) := Nat.mul_le_mul_right _ hleft
        _ < (4 ^ μ₀ * 6 ^ μ₀) * 6 ^ (μ₁ - μ₀) := Nat.mul_lt_mul_of_pos_left hright (by positivity)
    have hltA : #(1 • A 1) < #(1 • A 0) := by rw [hc0, hc1]; exact hlt_pow
    refine ⟨hltA, fun hord ↦ ?_⟩
    have h1 := (hord.lt_iff 0 1).mpr (by decide : σ 0 0 < σ 0 1)
    omega

private lemma erratum_lem_sumset_at_scales_not_sub (h h' : ℕ) (hh : h = 16) (hh' : h' = 16) :
    let α : Fin 2 → ℕ := ![0, 1]
    let A : Finset ℤ :=
      Finset.univ.biUnion (fun i ↦ (Finset.Icc 0 (4 : ℤ)).image ((4 : ℤ) ^ α i * ·))
    ¬ (∑ i : Fin 2, h' • ((Finset.Icc 0 (4 : ℤ)).image ((4 : ℤ) ^ α i * ·)) ⊆ h • A) := by
  intro α A hsub
  have hA_le : ∀ x ∈ A, x ≤ (16 : ℤ) := by
    intro x hx
    dsimp only [A] at hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨i, _, hi⟩ := hx
    rw [Finset.mem_image] at hi
    obtain ⟨t, ht, rfl⟩ := hi
    rw [Finset.mem_Icc] at ht
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, α, Matrix.cons_val_zero, pow_zero, one_mul]
      omega
    · simp only [Fin.mk_one, Fin.isValue, α, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        pow_one]
      omega
  have hpow_le : ∀ k : ℕ, ∀ y ∈ k • A, y ≤ (k : ℤ) * 16 := by
    intro k
    induction k with
    | zero =>
      intro y hy
      rw [zero_nsmul, Finset.mem_zero] at hy
      subst hy; norm_num
    | succ k ih =>
      intro y hy
      rw [succ_nsmul, Finset.mem_add] at hy
      obtain ⟨y₁, hy₁, a, ha, rfl⟩ := hy
      have := ih y₁ hy₁
      have := hA_le a ha
      push_cast; linarith
  have hmem_lhs : (320 : ℤ) ∈
      ∑ i : Fin 2, h' • ((Finset.Icc 0 (4 : ℤ)).image ((4 : ℤ) ^ α i * ·)) := by
    rw [Fin.sum_univ_two, Finset.mem_add]
    refine ⟨64, ?_, 256, ?_, by norm_num⟩
    · have h0 : (Finset.Icc 0 (4 : ℤ)).image ((4 : ℤ) ^ α 0 * ·) =
          (Finset.Icc 0 (4 : ℤ)).image (AddMonoidHom.mulLeft ((4 : ℤ) ^ 0)) := by
        ext x; simp [α]
      rw [h0, nsmul_image_addMonoidHom, nsmul_Icc_int (by norm_num)]
      exact Finset.mem_image.mpr
        ⟨(64 : ℤ), Finset.mem_Icc.mpr ⟨by norm_num, by omega⟩, by norm_num⟩
    · have h1 : (Finset.Icc 0 (4 : ℤ)).image ((4 : ℤ) ^ α 1 * ·) =
          (Finset.Icc 0 (4 : ℤ)).image (AddMonoidHom.mulLeft ((4 : ℤ) ^ 1)) := by
        ext x; simp [α]
      rw [h1, nsmul_image_addMonoidHom, nsmul_Icc_int (by norm_num)]
      exact Finset.mem_image.mpr
        ⟨(64 : ℤ), Finset.mem_Icc.mpr ⟨by norm_num, by omega⟩, by norm_num⟩
  have hbad : (320 : ℤ) ≤ (h : ℤ) * 16 := hpow_le h 320 (hsub hmem_lhs)
  omega

/-- Counterexample for the proof-step slip in Section 4.2 (`lem:sumset-at-scales`, line 369):
with `d = 1`, `α = ![0, 1]`, `γ = 2`, `M = 4 ≥ 2 * (d + 1)`, and `h = M ^ γ = 16`, all
hypotheses of `lem:sumset-at-scales` hold, yet setting `h' := h / d = 16` gives
`(d + 1) * h' = 32 > h` and `320 ∈ ∑ i : Fin 2, h' • (M ^ α i • [0, M])` while
`320 ∉ h • A` (since `max (h • A) = 256`). -/
theorem erratum_lem_sumset_at_scales_h_div_d :
    let d : ℕ := 1
    let α : Fin (d + 1) → ℕ := ![0, 1]
    let γ : ℕ := 2
    let M : ℕ := 4
    let A : Finset ℤ :=
      Finset.univ.biUnion (fun i ↦ (Finset.Icc 0 (M : ℤ)).image ((M : ℤ) ^ α i * ·))
    let h : ℕ := M ^ γ
    let h' : ℕ := h / d
    (α 0 = 0 ∧ StrictMono α ∧ 1 ≤ γ ∧ 2 * (d + 1) ≤ M) ∧
    (∀ i j : Fin (d + 1),
      Int.natAbs ((α i : ℤ) - α j) ≤ γ - 1 ∨ γ + 2 ≤ Int.natAbs ((α i : ℤ) - α j)) ∧
    h < (d + 1) * h' ∧
    ¬ (∑ i : Fin (d + 1), h' • ((Finset.Icc 0 (M : ℤ)).image ((M : ℤ) ^ α i * ·)) ⊆ h • A) := by
  intro d α γ M A h h'
  refine ⟨⟨rfl, ?_, by omega, by omega⟩, ?_, by decide, ?_⟩
  · intro i j hij
    dsimp only [d] at i j
    fin_cases i <;> fin_cases j <;> simp_all [α]
  · intro i j
    dsimp only [d] at i j
    fin_cases i <;> fin_cases j <;> left <;> decide
  · exact erratum_lem_sumset_at_scales_not_sub h h' (by decide) (by decide)

end ErrataCounterexamples

end Papers.arxiv_2412_18598

end
