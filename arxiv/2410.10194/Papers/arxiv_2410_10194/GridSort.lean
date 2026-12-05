module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouédyn Baspin, Dominic Williamson, "Wire
   Codes", arXiv:2410.10194, https://arxiv.org/abs/2410.10194, DOI:
   https://doi.org/10.22331/q-2026-04-24-2083. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Odd-Even Transposition Sort and Multi-Dimensional Coordinate-Phase Factorization

This module provides the two combinatorial engines needed for our self-contained proof of
Thompson's $D$-dimensional grid routing lemma (**Lemma `lem:Ddimrouting`**, `main.tex`:618–620):

1. **Odd-even transposition sort** (`exists_oddEven_decomp`): every permutation `f : Perm (Fin m)`
   factors into `m` parallel adjacent-swap rounds `roundPerm m t (act t)` where round `t` swaps
   disjoint adjacent pairs `(i, i + 1)` with `i % 2 = t % 2`.
2. **Bipartite regular multigraph 1-factorization** (`exists_edgeColoring_regular`) via Hall's
   Marriage Theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`), yielding the
   **$2d - 1$ coordinate-phase factorization** (`exists_coordPhase_decomp`): every permutation of
   the $d$-dimensional cube `Fin d → Fin m` (`d ≥ 1`) factors into `2 * d - 1` permutations along a
   fixed canonical axis sequence `phaseAxis d`, each acting independently on 1D lines.

## Main definitions

* `Papers.arxiv_2410_10194.ParityRound`, `Papers.arxiv_2410_10194.roundPerm`: parallel
  adjacent-swap involution of parity `t % 2` on `Fin m`.
* `Papers.arxiv_2410_10194.IsCoordPhase`, `Papers.arxiv_2410_10194.phaseAxis`: 1D
  coordinate-line permutations and canonical `2 * d - 1` axis schedule.

## Main results

* `Papers.arxiv_2410_10194.exists_oddEven_decomp`: odd-even transposition sort in `m` rounds.
* `Papers.arxiv_2410_10194.exists_coordPhase_decomp`: `2 * d - 1` coordinate-phase decomposition
  of any permutation of `Fin d → Fin m`.
-/

public section

noncomputable section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2410_10194

/-! ### 1. Odd-even transposition sort on `Fin m` in `m` parallel rounds -/

/-- A parallel adjacent-swap round of parity `t % 2` on `Fin m`: `act i = true` indicates that
the adjacent pair `(i, i + 1)` is swapped. -/
structure ParityRound (m t : ℕ) where
  /-- Indicator for active left endpoints `i` of swapped pairs `(i, i + 1)`. -/
  act : Fin m → Bool
  /-- Every active left endpoint has parity `t % 2` and `i + 1 < m`. -/
  valid : ∀ i : Fin m, act i = true → i.val % 2 = t % 2 ∧ i.val + 1 < m

/-- Helper function underlying `roundPerm`. -/
private def roundPermFun {m t : ℕ} (R : ParityRound m t) (x : Fin m) : Fin m :=
  if h1 : R.act x = true then
    ⟨x.val + 1, (R.valid x h1).2⟩
  else if h2 : 0 < x.val ∧ R.act ⟨x.val - 1, by omega⟩ = true then
    ⟨x.val - 1, by omega⟩
  else
    x

private lemma roundPermFun_involutive {m t : ℕ} (R : ParityRound m t) (x : Fin m) :
    roundPermFun R (roundPermFun R x) = x := by
  dsimp only [roundPermFun]
  by_cases h1 : R.act x = true
  · rw [dite_eq_left_of_eq_true (eq_true h1)]
    have hv := R.valid x h1
    have hnot : ¬ (R.act ⟨x.val + 1, hv.2⟩ = true) := by
      intro hnext
      have hv2 := R.valid ⟨x.val + 1, hv.2⟩ hnext
      dsimp only at hv2; omega
    have hprev : 0 < x.val + 1 ∧ R.act ⟨x.val + 1 - 1, by omega⟩ = true := by
      refine ⟨by omega, ?_⟩
      have heq : (⟨x.val + 1 - 1, by omega⟩ : Fin m) = x := Fin.ext (by dsimp only; omega)
      rw [heq]; exact h1
    rw [dite_eq_right_of_eq_false (eq_false hnot), dite_eq_left_of_eq_true (eq_true hprev)]
    exact Fin.ext (by dsimp only; omega)
  · rw [dite_eq_right_of_eq_false (eq_false h1)]
    by_cases h2 : 0 < x.val ∧ R.act ⟨x.val - 1, by omega⟩ = true
    · rw [dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true h2.2)]
      exact Fin.ext (by dsimp only; omega)
    · rw [dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false h1),
        dite_eq_right_of_eq_false (eq_false h2)]

/-- The involutive permutation of `Fin m` realized by a `ParityRound m t`. -/
def roundPerm {m t : ℕ} (R : ParityRound m t) : Equiv.Perm (Fin m) where
  toFun := roundPermFun R
  invFun := roundPermFun R
  left_inv := roundPermFun_involutive R
  right_inv := roundPermFun_involutive R

theorem roundPerm_inv {m t : ℕ} (R : ParityRound m t) :
    (roundPerm R)⁻¹ = roundPerm R := by rfl

theorem roundPerm_apply_of_act {m t : ℕ} (R : ParityRound m t) {x : Fin m} (hx : R.act x = true) :
    roundPerm R x = ⟨x.val + 1, (R.valid x hx).2⟩ := by
  change roundPermFun R x = _
  dsimp only [roundPermFun]; rw [dite_eq_left_of_eq_true (eq_true hx)]

theorem roundPerm_apply_of_pred_act {m t : ℕ} (R : ParityRound m t) {x : Fin m}
    (hpos : 0 < x.val) (hprev : R.act ⟨x.val - 1, by omega⟩ = true) :
    roundPerm R x = ⟨x.val - 1, by omega⟩ := by
  have hnot : ¬ (R.act x = true) := by
    intro hx
    have h1 := (R.valid x hx).1
    have h2 := (R.valid ⟨x.val - 1, by omega⟩ hprev).1
    dsimp only at h2; omega
  change roundPermFun R x = _
  dsimp only [roundPermFun]
  rw [dite_eq_right_of_eq_false (eq_false hnot), dite_eq_left_of_eq_true (eq_true ⟨hpos, hprev⟩)]

theorem roundPerm_apply_fixed {m t : ℕ} (R : ParityRound m t) {x : Fin m} (h1 : R.act x ≠ true)
    (h2 : ¬ (0 < x.val ∧ R.act ⟨x.val - 1, by omega⟩ = true)) :
    roundPerm R x = x := by
  change roundPermFun R x = _
  dsimp only [roundPermFun]
  rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]

/-- One greedy odd-even transposition round on a `Fin m`-valued array `a`: swaps every pair
`(i, i + 1)` with `i % 2 = t % 2` that is out of order (`a (i + 1) < a i`). -/
private def greedyRound {m : ℕ} (t : ℕ) (a : Fin m → Fin m) : ParityRound m t where
  act i :=
    if h : i.val % 2 = t % 2 ∧ i.val + 1 < m then
      decide (a ⟨i.val + 1, h.2⟩ < a i)
    else false
  valid i hi := by
    by_cases h : i.val % 2 = t % 2 ∧ i.val + 1 < m
    · exact h
    · simp [h] at hi

/-- Greedy odd-even step on a 0-1 array `b : Fin m → Bool` (`false < true`). -/
private def boolStep {m : ℕ} (t : ℕ) (b : Fin m → Bool) : Fin m → Bool :=
  fun i ↦
    if h1 : i.val % 2 = t % 2 ∧ i.val + 1 < m then
      b i && b ⟨i.val + 1, h1.2⟩
    else if h2 : 0 < i.val ∧ (i.val - 1) % 2 = t % 2 then
      b ⟨i.val - 1, by omega⟩ || b i
    else b i

/-- Exact prefix-zero count `cnt b k = #{i < k | b i = false}` for a 0-1 array `b`. -/
private def zeroPrefix {m : ℕ} (b : Fin m → Bool) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ i.val < k ∧ b i = false).card

private lemma eq_false_of_zeroPrefix_ge {m : ℕ} (b : Fin m → Bool) {c : ℕ} (hc : c ≤ m)
    (hge : c ≤ zeroPrefix b c) {k : Fin m} (hk : k.val < c) : b k = false := by
  have hcard_lt : (Finset.univ.filter fun i : Fin m ↦ i.val < c).card = c := by
    have hbij : (Finset.univ.filter fun i : Fin m ↦ i.val < c).card = (Finset.range c).card := by
      refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro _ _ _ _ h; exact Fin.ext h
      · intro x hx
        have hxc := Finset.mem_range.mp hx
        exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have heq : (Finset.univ.filter fun i : Fin m ↦ i.val < c ∧ b i = false) =
      Finset.univ.filter fun i : Fin m ↦ i.val < c := by
    refine Finset.eq_of_subset_of_card_le (fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩) ?_
    rw [hcard_lt]
    exact hge
  have hmem : k ∈ Finset.univ.filter fun i : Fin m ↦ i.val < c :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
  rw [← heq] at hmem
  exact (Finset.mem_filter.mp hmem).2.2

private lemma eq_true_of_zeroPrefix_eq {m : ℕ} (b : Fin m → Bool) {c : ℕ}
    (hge : c ≤ zeroPrefix b c) (htot : zeroPrefix b m = c) {k : Fin m} (hk : c ≤ k.val) :
    b k = true := by
  have heq : (Finset.univ.filter fun i : Fin m ↦ i.val < c ∧ b i = false) =
      Finset.univ.filter fun i : Fin m ↦ i.val < m ∧ b i = false := by
    refine Finset.eq_of_subset_of_card_le (fun i hi ↦ ?_) ?_
    · obtain ⟨_, _, hbf⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt, hbf⟩
    · change zeroPrefix b m ≤ zeroPrefix b c
      rw [htot]; exact hge
  cases hbk : b k with
  | true => rfl
  | false =>
    have hmem : k ∈ Finset.univ.filter fun i : Fin m ↦ i.val < m ∧ b i = false :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt, hbk⟩
    rw [← heq] at hmem
    have hlt := (Finset.mem_filter.mp hmem).2.1
    omega

private lemma zeroPrefix_succ {m : ℕ} (b : Fin m → Bool) {k : ℕ} (hk : k < m) :
    zeroPrefix b (k + 1) = zeroPrefix b k + (if b ⟨k, hk⟩ = false then 1 else 0) := by
  simp only [zeroPrefix]
  by_cases hbk : b ⟨k, hk⟩ = false
  · simp only [hbk, ↓reduceIte]
    have heq : (Finset.univ.filter fun i : Fin m ↦ i.val < k + 1 ∧ b i = false) =
        insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin m ↦ i.val < k ∧ b i = false) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hlt, hbi⟩
        by_cases hik : i.val = k
        · left; exact Fin.ext hik
        · right; exact ⟨by omega, hbi⟩
      · rintro (rfl | ⟨hlt, hbi⟩)
        · exact ⟨Nat.lt_succ_self k, hbk⟩
        · exact ⟨by omega, hbi⟩
    have hnot : (⟨k, hk⟩ : Fin m) ∉ Finset.univ.filter fun i : Fin m ↦ i.val < k ∧ b i = false := by
      simp
    rw [heq, Finset.card_insert_of_notMem hnot]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hbk h).elim), add_zero]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hbi⟩
      have hne : i.val ≠ k := fun heq ↦ hbk (by convert hbi using 2; exact Fin.ext heq.symm)
      exact ⟨by omega, hbi⟩
    · rintro ⟨hlt, hbi⟩; exact ⟨by omega, hbi⟩

private lemma zeroPrefix_step_of_same_parity {m : ℕ} (t : ℕ) (b : Fin m → Bool) {k : ℕ}
    (hk : k ≤ m) (hpar : k = 0 ∨ k = m ∨ k % 2 = t % 2) :
    zeroPrefix (boolStep t b) k = zeroPrefix b k := by
  -- Prove by pairing `{2j, 2j + 1}` inside `[0, k)`.
  suffices h : ∀ j : ℕ, j ≤ k → (j = 0 ∨ j = m ∨ j % 2 = t % 2) →
      zeroPrefix (boolStep t b) j = zeroPrefix b j from h k le_rfl hpar
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjk hjpar
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp [zeroPrefix]
    · by_cases hj1 : j = 1
      · subst hj1
        have hm : 0 < m := by omega
        rw [zeroPrefix_succ _ hm, zeroPrefix_succ _ hm]
        simp only [zeroPrefix, Nat.not_lt_zero, false_and, Finset.filter_false, Finset.card_empty,
          zero_add]
        have hfix : boolStep t b ⟨0, hm⟩ = b ⟨0, hm⟩ := by
          rcases hjpar with h0 | hm1 | h1par
          · omega
          · simp [boolStep, hm1]
          · have hnot : ¬ (0 % 2 = t % 2 ∧ 0 + 1 < m) := by omega
            simp [boolStep, hnot]
        rw [hfix]
      · -- `j ≥ 2`: check whether `(j - 2, j - 1)` is paired in step `t`.
        have hlt1 : j - 1 < m := by omega
        have hlt2 : j - 2 < m := by omega
        by_cases hp : (j - 2) % 2 = t % 2
        · -- Pair `(j - 2, j - 1)` is compared inside `[0, j)`, preserving total zero count!
          have hjm2_par : j - 2 = 0 ∨ j - 2 = m ∨ (j - 2) % 2 = t % 2 := Or.inr (Or.inr hp)
          have hih := ih (j - 2) (by omega) (by omega) hjm2_par
          have hstep1 : zeroPrefix (boolStep t b) j =
              zeroPrefix (boolStep t b) (j - 2) +
                (if boolStep t b ⟨j - 2, hlt2⟩ = false then 1 else 0) +
                (if boolStep t b ⟨j - 1, hlt1⟩ = false then 1 else 0) := by
            have s1 := zeroPrefix_succ (boolStep t b) hlt1
            have s2 := zeroPrefix_succ (boolStep t b) hlt2
            have e1 : j - 1 + 1 = j := by omega
            have e2 : j - 2 + 1 = j - 1 := by omega
            rw [e1] at s1; rw [e2] at s2; rw [s1, s2]
          have hstep2 : zeroPrefix b j =
              zeroPrefix b (j - 2) +
                (if b ⟨j - 2, hlt2⟩ = false then 1 else 0) +
                (if b ⟨j - 1, hlt1⟩ = false then 1 else 0) := by
            have s1 := zeroPrefix_succ b hlt1
            have s2 := zeroPrefix_succ b hlt2
            have e1 : j - 1 + 1 = j := by omega
            have e2 : j - 2 + 1 = j - 1 := by omega
            rw [e1] at s1; rw [e2] at s2; rw [s1, s2]
          rw [hstep1, hstep2, hih]
          have h1 : boolStep t b ⟨j - 2, hlt2⟩ = (b ⟨j - 2, hlt2⟩ && b ⟨j - 1, hlt1⟩) := by
            have hc : (j - 2) % 2 = t % 2 ∧ (j - 2) + 1 < m := ⟨hp, by omega⟩
            simp only [boolStep, hc, and_self, ↓reduceDIte]
            congr 2; ext; dsimp only; omega
          have h2 : boolStep t b ⟨j - 1, hlt1⟩ = (b ⟨j - 2, hlt2⟩ || b ⟨j - 1, hlt1⟩) := by
            have hc1 : ¬ ((j - 1) % 2 = t % 2 ∧ (j - 1) + 1 < m) := by omega
            have hc2 : 0 < j - 1 ∧ (j - 1 - 1) % 2 = t % 2 := ⟨by omega, by omega⟩
            simp only [boolStep, hc1, ↓reduceDIte, hc2, and_self]
            have heq : (⟨j - 1 - 1, by omega⟩ : Fin m) = ⟨j - 2, hlt2⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [heq]
          rw [h1, h2]
          cases b ⟨j - 2, hlt2⟩ <;> cases b ⟨j - 1, hlt1⟩ <;> simp
        · -- `(j - 1)` is unpaired (`j = m` and `(m - 1)` has no right neighbor).
          have hjm1_par : (j - 1) % 2 = t % 2 := by omega
          have hjm : j = m := by rcases hjpar with h0 | hm | hpar <;> omega
          have hfix : boolStep t b ⟨j - 1, hlt1⟩ = b ⟨j - 1, hlt1⟩ := by
            have hc1 : ¬ ((j - 1) % 2 = t % 2 ∧ (j - 1) + 1 < m) := by omega
            have hc2 : ¬ (0 < j - 1 ∧ (j - 1 - 1) % 2 = t % 2) := by omega
            dsimp only [boolStep]
            rw [dite_eq_right_of_eq_false (eq_false hc1),
              dite_eq_right_of_eq_false (eq_false hc2)]
          have hih := ih (j - 1) (by omega) (by omega) (Or.inr (Or.inr hjm1_par))
          have hj_eq : j = (j - 1) + 1 := by omega
          conv_lhs => rw [hj_eq]
          conv_rhs => rw [hj_eq]
          rw [zeroPrefix_succ _ hlt1, zeroPrefix_succ _ hlt1, hih, hfix]

private lemma zeroPrefix_step_of_opp_parity {m : ℕ} (t : ℕ) (b : Fin m → Bool) {k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k < m) (hpar : k % 2 ≠ t % 2) :
    zeroPrefix (boolStep t b) k =
      max (zeroPrefix b k) (min (zeroPrefix b (k - 1) + 1) (zeroPrefix b (k + 1))) := by
  have hkm1_par : (k - 1) % 2 = t % 2 := by omega
  have hbase : zeroPrefix (boolStep t b) (k - 1) = zeroPrefix b (k - 1) :=
    zeroPrefix_step_of_same_parity t b (by omega) (Or.inr (Or.inr hkm1_par))
  have hk_eq : k = (k - 1) + 1 := by omega
  have hlt1 : k - 1 < m := by omega
  have hlhs : zeroPrefix (boolStep t b) k =
      zeroPrefix b (k - 1) + (if boolStep t b ⟨k - 1, hlt1⟩ = false then 1 else 0) := by
    conv_lhs => rw [hk_eq]
    rw [zeroPrefix_succ _ hlt1, hbase]
  have hbk :
      zeroPrefix b k = zeroPrefix b (k - 1) + (if b ⟨k - 1, hlt1⟩ = false then 1 else 0) := by
    conv_lhs => rw [hk_eq]
    rw [zeroPrefix_succ _ hlt1]
  have hbk1 : zeroPrefix b (k + 1) = zeroPrefix b k + (if b ⟨k, hkm⟩ = false then 1 else 0) :=
    zeroPrefix_succ _ hkm
  have hstep : boolStep t b ⟨k - 1, hlt1⟩ = (b ⟨k - 1, hlt1⟩ && b ⟨k, hkm⟩) := by
    have hc : (k - 1) % 2 = t % 2 ∧ (k - 1) + 1 < m := ⟨hkm1_par, by omega⟩
    simp only [boolStep, hc, and_self, ↓reduceDIte]
    congr 2; ext; dsimp only; omega
  rw [hlhs, hstep, hbk1, hbk]
  cases b ⟨k - 1, hlt1⟩ <;> cases b ⟨k, hkm⟩ <;> simp

private lemma zeroPrefix_boolStep_iter {m : ℕ} (b₀ : Fin m → Bool) :
    let z := zeroPrefix b₀ m
    let sEven : ℤ := 2 * (((m : ℤ) - (z : ℤ)) / 2)
    let iter : ℕ → (Fin m → Bool) := Nat.rec b₀ (fun t cur ↦ boolStep t cur)
    ∀ t k : ℕ, k ≤ m →
      min (k : ℤ) (min (z : ℤ) (((k : ℤ) + (t : ℤ) - sEven) / 2)) ≤
        (zeroPrefix (iter t) k : ℤ) := by
  intro z sEven iter t
  have hse_even : sEven % 2 = 0 := by dsimp [sEven]; omega
  have hse_bounds : (m : ℤ) - (z : ℤ) - 1 ≤ sEven ∧ sEven ≤ (m : ℤ) - (z : ℤ) := by
    dsimp [sEven]; omega
  have hz_inv : ∀ t : ℕ, zeroPrefix (iter t) m = z := by
    intro t'
    induction t' with
    | zero => rfl
    | succ t' ih =>
      exact (zeroPrefix_step_of_same_parity t' (iter t') le_rfl (Or.inr (Or.inl rfl))).trans ih
  induction t with
  | zero =>
    intro k hk
    have hcomp : z ≤ zeroPrefix b₀ k + (m - k) := by
      dsimp only [z, zeroPrefix]
      have hsub : (Finset.univ.filter fun i : Fin m ↦ i.val < m ∧ b₀ i = false) ⊆
          (Finset.univ.filter fun i : Fin m ↦ i.val < k ∧ b₀ i = false) ∪
          (Finset.univ.filter fun i : Fin m ↦ k ≤ i.val) := by
        intro i hi
        have hb := (Finset.mem_filter.mp hi).2.2
        by_cases hlt : i.val < k
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hb⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      have hcard_ge : (Finset.univ.filter fun i : Fin m ↦ k ≤ i.val).card ≤ m - k := by
        have hbij : (Finset.univ.filter fun i : Fin m ↦ k ≤ i.val).card =
            (Finset.Ico k m).card := by
          refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
          · intro _ _ _ _ h; exact Fin.ext h
          · intro x hx
            obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hx
            exact ⟨⟨x, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
        rw [hbij, Nat.card_Ico]
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    have h0 : 0 ≤ (zeroPrefix b₀ k : ℤ) := Int.natCast_nonneg _
    have h1 : (k : ℤ) + (z : ℤ) - (m : ℤ) ≤ (zeroPrefix b₀ k : ℤ) := by omega
    have h2 : ((k : ℤ) + 0 - sEven) / 2 ≤ max 0 ((k : ℤ) + (z : ℤ) - (m : ℤ)) := by omega
    change min (k : ℤ) (min (z : ℤ) (((k : ℤ) + (0 : ℤ) - sEven) / 2)) ≤ (zeroPrefix b₀ k : ℤ)
    omega
  | succ t ih =>
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have : min (0 : ℤ) (min (z : ℤ) (((0 : ℤ) + ((t + 1 : ℕ) : ℤ) - sEven) / 2)) ≤ 0 :=
        min_le_left _ _
      omega
    · by_cases hkm : k = m
      · rw [hkm, hz_inv (t + 1)]
        exact (min_le_right _ _).trans (min_le_left _ _)
      · have hklt : k < m := by omega
        by_cases hpar : k % 2 = t % 2
        · have heq := zeroPrefix_step_of_same_parity t (iter t) hk (Or.inr (Or.inr hpar))
          change (zeroPrefix (boolStep t (iter t)) k : ℤ) ≥ _
          rw [heq]
          have hih := ih k hk
          have hdiv : (((k : ℤ) + ((t + 1 : ℕ) : ℤ) - sEven) / 2) =
              (((k : ℤ) + (t : ℤ) - sEven) / 2) := by omega
          rw [hdiv]; exact hih
        · have heq := zeroPrefix_step_of_opp_parity t (iter t) hkpos hklt hpar
          change min (k : ℤ) (min (z : ℤ) (((k : ℤ) + ((t + 1 : ℕ) : ℤ) - sEven) / 2)) ≤
            (zeroPrefix (boolStep t (iter t)) k : ℤ)
          rw [heq]
          have hihL := ih (k - 1) (by omega)
          have hihR := ih (k + 1) (by omega)
          have hdivL : (((((k - 1 : ℕ) : ℤ)) + (t : ℤ) - sEven) / 2) + 1 =
              (((k : ℤ) + ((t + 1 : ℕ) : ℤ) - sEven) / 2) := by omega
          have hdivR : (((((k + 1 : ℕ) : ℤ)) + (t : ℤ) - sEven) / 2) =
              (((k : ℤ) + ((t + 1 : ℕ) : ℤ) - sEven) / 2) := by omega
          have hL : min (k : ℤ) (min (z : ℤ) (((k : ℤ) + ((t + 1 : ℕ) : ℤ) - sEven) / 2)) ≤
              (zeroPrefix (iter t) (k - 1) + 1 : ℕ) := by omega
          have hR : min (k : ℤ) (min (z : ℤ) (((k : ℤ) + ((t + 1 : ℕ) : ℤ) - sEven) / 2)) ≤
              (zeroPrefix (iter t) (k + 1) : ℕ) := by omega
          omega

/-- Applying a monotone threshold `decide (c ≤ ·)` commutes with a greedy odd-even step. -/
private lemma boolStep_decide_le {m : ℕ} (t : ℕ) (a : Fin m → Fin m) (c : Fin m) :
    (fun i ↦ decide (c ≤ a (roundPerm (greedyRound t a) i))) =
      boolStep t (fun i ↦ decide (c ≤ a i)) := by
  funext i
  by_cases h1 : i.val % 2 = t % 2 ∧ i.val + 1 < m
  · simp only [boolStep, h1, and_self, ↓reduceDIte]
    by_cases hlt : a ⟨i.val + 1, h1.2⟩ < a i
    · have hact : (greedyRound t a).act i = true := by simp [greedyRound, h1, hlt]
      rw [roundPerm_apply_of_act _ hact]
      by_cases hc1 : c ≤ a ⟨i.val + 1, h1.2⟩
      · have hc2 : c ≤ a i := le_trans hc1 (le_of_lt hlt)
        simp [hc1, hc2]
      · simp [hc1]
    · have hnot1 : (greedyRound t a).act i ≠ true := by simp [greedyRound, h1, hlt]
      have hnot2 : ¬ (0 < i.val ∧ (greedyRound t a).act ⟨i.val - 1, by omega⟩ = true) := by
        rintro ⟨hpos, hprev⟩
        have hv := ((greedyRound t a).valid ⟨i.val - 1, by omega⟩ hprev).1
        dsimp only at hv; omega
      rw [roundPerm_apply_fixed _ hnot1 hnot2]
      push Not at hlt
      by_cases hc1 : c ≤ a i
      · have hc2 : c ≤ a ⟨i.val + 1, h1.2⟩ := le_trans hc1 hlt
        simp [hc1, hc2]
      · simp [hc1]
  · by_cases h2 : 0 < i.val ∧ (i.val - 1) % 2 = t % 2
    · simp only [boolStep, h1, ↓reduceDIte, h2, and_self]
      have hlt_prev : i.val - 1 + 1 < m := by omega
      have h_eq : (⟨i.val - 1 + 1, hlt_prev⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
      by_cases hlt : a i < a ⟨i.val - 1, by omega⟩
      · have hprev : (greedyRound t a).act ⟨i.val - 1, by omega⟩ = true := by
          simp [greedyRound, h2.2, hlt_prev, h_eq, hlt]
        rw [roundPerm_apply_of_pred_act _ h2.1 hprev]
        by_cases hc1 : c ≤ a ⟨i.val - 1, by omega⟩
        · simp [hc1]
        · have hc2 : ¬ (c ≤ a i) := fun h ↦ hc1 (le_trans h (le_of_lt hlt))
          simp [hc1, hc2]
      · have hnot1 : (greedyRound t a).act i ≠ true := by simp [greedyRound, h1]
        have hnot2 : ¬ (0 < i.val ∧ (greedyRound t a).act ⟨i.val - 1, by omega⟩ = true) := by
          rintro ⟨_, hprev⟩
          simp [greedyRound, h2.2, hlt_prev, h_eq, hlt] at hprev
        rw [roundPerm_apply_fixed _ hnot1 hnot2]
        push Not at hlt
        by_cases hc1 : c ≤ a i
        · simp [hc1]
        · have hc2 : ¬ (c ≤ a ⟨i.val - 1, by omega⟩) := fun h ↦ hc1 (le_trans h hlt)
          simp [hc1, hc2]
    · simp only [boolStep, h1, ↓reduceDIte, h2]
      have hnot1 : (greedyRound t a).act i ≠ true := by simp [greedyRound, h1]
      have hnot2 : ¬ (0 < i.val ∧ (greedyRound t a).act ⟨i.val - 1, by omega⟩ = true) := by
        rintro ⟨hpos, hprev⟩
        have hv := ((greedyRound t a).valid ⟨i.val - 1, by omega⟩ hprev).1
        dsimp only at hv; exact h2 ⟨hpos, hv⟩
      rw [roundPerm_apply_fixed _ hnot1 hnot2]

/-- **Odd-even transposition sort theorem**: every permutation `f : Equiv.Perm (Fin m)` factors
into `m` parallel adjacent-swap rounds `R : ∀ t : Fin m, ParityRound m t.val`, applied in order
`t = 0, 1, …, m - 1` (`Fin.foldl` composition). -/
theorem exists_oddEven_decomp (m : ℕ) (f : Equiv.Perm (Fin m)) :
    ∃ R : ∀ t : Fin m, ParityRound m t.val,
      (List.ofFn fun t : Fin m ↦ roundPerm (R t)).foldl (fun acc p ↦ p * acc) 1 = f := by
  -- Define `state t` starting at `state 0 = f`, `state (t + 1) = state t * r_t`.
  let state : ℕ → Equiv.Perm (Fin m) :=
    Nat.rec f (fun t cur ↦ cur * roundPerm (greedyRound t cur))
  let R : ∀ t : Fin m, ParityRound m t.val := fun t ↦ greedyRound t.val (state t.val)
  -- Track `state t * (r_{t-1} * ... * r_0) = f`.
  have hprod_inv : ∀ t : ℕ, (ht : t ≤ m) →
      state t *
        ((List.ofFn fun i : Fin t ↦ roundPerm (R ⟨i.val, by omega⟩)).foldl
          (fun acc p ↦ p * acc) 1) = f := by
    intro t
    induction t with
    | zero => intro _; simp [state]
    | succ t ih =>
      intro ht
      have hlist :
          (List.ofFn fun i : Fin (t + 1) ↦ roundPerm (R ⟨i.val, by omega⟩)) =
          (List.ofFn fun i : Fin t ↦ roundPerm (R ⟨i.val, by omega⟩)) ++
            [roundPerm (R ⟨t, by omega⟩)] := by
        apply List.ext_getElem
        · simp
        · intro k hk1 hk2
          simp only [List.length_ofFn] at hk1
          simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
          by_cases hkt : k < t
          · simp [hkt]
          · have hke : k = t := by omega
            subst hke; simp
      rw [hlist, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (state t * roundPerm (R ⟨t, by omega⟩)) *
          (roundPerm (R ⟨t, by omega⟩) * _) = f
      rw [mul_assoc, ← mul_assoc (roundPerm (R ⟨t, by omega⟩)),
        show roundPerm (R ⟨t, by omega⟩) * roundPerm (R ⟨t, by omega⟩) = 1 from by
          have h1 : (roundPerm (R ⟨t, by omega⟩))⁻¹ * roundPerm (R ⟨t, by omega⟩) = 1 :=
            inv_mul_cancel _
          rwa [roundPerm_inv] at h1,
        one_mul]
      exact ih (by omega)
  -- Show `state m = 1` using the 0-1 principle (`zeroPrefix_boolStep_iter`).
  have hstate_m : state m = 1 := by
    -- First show `state m` is monotone (`∀ i j, i < j → state m i < state m j`).
    have hmono : ∀ i j : Fin m, i < j → state m i < state m j := by
      intro i j hij
      by_contra hge
      push Not at hge
      let c : Fin m := state m i
      -- Track `b t k := decide (c ≤ state t k)`.
      let b₀ : Fin m → Bool := fun k ↦ decide (c ≤ f k)
      let iter : ℕ → (Fin m → Bool) := Nat.rec b₀ (fun t cur ↦ boolStep t cur)
      have hiter_eq : ∀ t : ℕ, iter t = fun k ↦ decide (c ≤ state t k) := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih =>
          change boolStep t (iter t) =
            fun k ↦ decide (c ≤ (state t * roundPerm (greedyRound t (state t))) k)
          rw [ih]
          exact (boolStep_decide_le t (state t) c).symm
      -- Count total zeros `z` of `b₀`: since `f` is a bijection, `z = c.val`.
      have hz_eq : zeroPrefix b₀ m = c.val := by
        simp only [zeroPrefix, b₀]
        have hbij :
            (Finset.univ.filter fun k : Fin m ↦ k.val < m ∧ decide (c ≤ f k) = false).card =
            (Finset.univ.filter fun y : Fin m ↦ y.val < c.val).card := by
          refine Finset.card_bij (fun k _ ↦ f k) ?_ ?_ ?_
          · intro k hk
            have hdec := (Finset.mem_filter.mp hk).2.2
            simp only [decide_eq_false_iff_not, not_le] at hdec
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdec⟩
          · intro _ _ _ _ h; exact f.injective h
          · intro y hy
            have hyc := (Finset.mem_filter.mp hy).2
            refine ⟨f.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (f.symm y).isLt, ?_⟩,
              f.apply_symm_apply y⟩
            rw [f.apply_symm_apply, decide_eq_false_iff_not, not_le]
            exact hyc
        rw [hbij]
        have hbij2 : (Finset.univ.filter fun y : Fin m ↦ y.val < c.val).card =
            (Finset.range c.val).card := by
          refine Finset.card_bij (fun y _ ↦ y.val) ?_ ?_ ?_
          · intro y hy; exact Finset.mem_range.mpr (Finset.mem_filter.mp hy).2
          · intro _ _ _ _ h; exact Fin.ext h
          · intro x hx
            have hxc := Finset.mem_range.mp hx
            exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc⟩, rfl⟩
        rw [hbij2, Finset.card_range]
      -- At `t = m`, `zeroPrefix (iter m) z ≥ z`, so every `k < z` has `iter m k = false` and
      -- every `k ≥ z` has `iter m k = true`!
      have hbound : min (zeroPrefix b₀ m : ℤ)
          (min (zeroPrefix b₀ m : ℤ)
            (((zeroPrefix b₀ m : ℤ) + (m : ℤ) -
              2 * (((m : ℤ) - (zeroPrefix b₀ m : ℤ)) / 2)) / 2)) ≤
          (zeroPrefix (iter m) (zeroPrefix b₀ m) : ℤ) :=
        zeroPrefix_boolStep_iter b₀ m (zeroPrefix b₀ m) (by
          rw [hz_eq]; exact Nat.le_of_lt c.isLt)
      have hz_le : zeroPrefix b₀ m ≤ zeroPrefix (iter m) (zeroPrefix b₀ m) := by
        have h1 : ((zeroPrefix b₀ m : ℤ) + (m : ℤ) -
            2 * (((m : ℤ) - (zeroPrefix b₀ m : ℤ)) / 2)) / 2 ≥ (zeroPrefix b₀ m : ℤ) := by omega
        omega
      -- Every `k < c.val` has `state m k < c`, and since `z = c.val` is the total number of zeros
      -- of `iter m`, NO `k ≥ c.val` can have `state m k < c`!
      have htot_m : zeroPrefix (iter m) m = c.val := by
        have hz_inv : ∀ t : ℕ, zeroPrefix (iter t) m = zeroPrefix b₀ m := by
          intro t'
          induction t' with
          | zero => rfl
          | succ t' ih' =>
            exact (zeroPrefix_step_of_same_parity t' (iter t') le_rfl
              (Or.inr (Or.inl rfl))).trans ih'
        rw [hz_inv m, hz_eq]
      rw [hz_eq] at hz_le
      -- Now: `iter m i = true` (since `state m i = c ≥ c`), so `c.val ≤ i.val`!
      have hi_ge : c.val ≤ i.val := by
        by_contra hlt
        push Not at hlt
        have hbf := eq_false_of_zeroPrefix_ge (iter m) (Nat.le_of_lt c.isLt) hz_le hlt
        rw [hiter_eq m] at hbf
        simp [c] at hbf
      -- And `state m j < c` gives `iter m j = false`, so `j.val < c.val`, contradicting `i < j`!
      have hj_lt_c : state m j < c :=
        lt_of_le_of_ne hge (fun h ↦ (ne_of_gt hij) ((state m).injective h))
      have hj_false : iter m j = false := by
        rw [hiter_eq m, decide_eq_false_iff_not, not_le]
        exact hj_lt_c
      have hj_lt : j.val < c.val := by
        by_contra hge'
        push Not at hge'
        have hbt := eq_true_of_zeroPrefix_eq (iter m) hz_le htot_m hge'
        rw [hj_false] at hbt
        exact Bool.false_ne_true hbt
      have : i.val < j.val := hij
      omega
    -- Any strictly monotone `Fin m → Fin m` is `id`!
    ext x
    have hge_all : ∀ k : ℕ, (hk : k < m) → k ≤ (state m ⟨k, hk⟩).val := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 : state m ⟨k, by omega⟩ < state m ⟨k + 1, hk⟩ := hmono _ _ (by simp [Fin.lt_def])
        exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)
    have hle_all : ∀ d : ℕ, ∀ k : ℕ, (hk : k < m) → m - 1 - k = d →
        (state m ⟨k, hk⟩).val ≤ k := by
      intro d
      induction d with
      | zero =>
        intro k hk hd
        have : (state m ⟨k, hk⟩).val < m := (state m ⟨k, hk⟩).isLt
        omega
      | succ d ih =>
        intro k hk hd
        have h1 := ih (k + 1) (by omega) (by omega)
        have h2 : state m ⟨k, hk⟩ < state m ⟨k + 1, by omega⟩ := hmono _ _ (by simp [Fin.lt_def])
        have : (state m ⟨k, hk⟩).val < (state m ⟨k + 1, by omega⟩).val := h2
        omega
    have h1 := hge_all x.val x.isLt
    have h2 := hle_all (m - 1 - x.val) x.val x.isLt rfl
    simp only [Fin.eta] at h1 h2
    simp only [Equiv.Perm.one_apply]
    omega
  refine ⟨R, ?_⟩
  have h := hprod_inv m le_rfl
  rw [hstate_m, one_mul] at h
  exact h

/-! ### 2. Hall 1-factorization of regular bipartite multigraphs -/

/-- Every `k`-regular bipartite multigraph `(S, src, dst)` on a finite vertex set `A` admits a
proper `k`-edge-coloring `col : E → Fin k` (no two distinct edges in `S` sharing `src` or `dst`
receive the same color). -/
theorem exists_edgeColoring_regular {A E : Type*} [Finite A] [DecidableEq A]
    (src dst : E → A) :
    ∀ (k : ℕ) (S : Finset E),
      (∀ a : A, (S.filter fun e ↦ src e = a).card = k) →
      (∀ a' : A, (S.filter fun e ↦ dst e = a').card = k) →
      ∃ col : E → ℕ,
        (∀ e ∈ S, col e < k) ∧
        (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → src e₁ = src e₂ → col e₁ ≠ col e₂) ∧
        (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → dst e₁ = dst e₂ → col e₁ ≠ col e₂) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  intro k
  induction k with
  | zero =>
    intro S hsrc _
    have hS : S = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun e he ↦ ?_
      have hpos : 0 < (S.filter fun e' ↦ src e' = src e).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
      rw [hsrc (src e)] at hpos; omega
    subst hS
    exact ⟨fun _ ↦ 0, fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | succ k ih =>
    intro S hsrc hdst
    let t : A → Finset A := fun a ↦ (S.filter fun e ↦ src e = a).image dst
    have hHall : ∀ U : Finset A, U.card ≤ (U.biUnion t).card := by
      intro U
      let EU : Finset E := S.filter fun e ↦ src e ∈ U
      have hcard_left : EU.card = (k + 1) * U.card := by
        have hpart : EU = U.biUnion fun a ↦ S.filter fun e ↦ src e = a := by
          ext e; simp [EU, and_comm, and_left_comm]
        rw [hpart, Finset.card_biUnion]
        · simp [hsrc, mul_comm]
        · intro a₁ _ a₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro e h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hsub_right : EU ⊆ (U.biUnion t).biUnion fun a' ↦ S.filter fun e ↦ dst e = a' := by
        intro e he
        obtain ⟨heS, hsrcU⟩ := Finset.mem_filter.mp he
        refine Finset.mem_biUnion.mpr ⟨dst e, ?_, Finset.mem_filter.mpr ⟨heS, rfl⟩⟩
        exact Finset.mem_biUnion.mpr ⟨src e, hsrcU,
          Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, rfl⟩, rfl⟩⟩
      have hcard_right : EU.card ≤ (k + 1) * (U.biUnion t).card := by
        calc EU.card
          _ ≤ ((U.biUnion t).biUnion fun a' ↦ S.filter fun e ↦ dst e = a').card :=
              Finset.card_le_card hsub_right
          _ ≤ ∑ a' ∈ U.biUnion t, (S.filter fun e ↦ dst e = a').card := Finset.card_biUnion_le
          _ = ∑ _a' ∈ U.biUnion t, (k + 1) := Finset.sum_congr rfl fun a' _ ↦ hdst a'
          _ = (k + 1) * (U.biUnion t).card := by simp [mul_comm]
      have hmul : (k + 1) * U.card ≤ (k + 1) * (U.biUnion t).card := hcard_left ▸ hcard_right
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)
    obtain ⟨g, hg_inj, hg_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
    have hg_surj : Function.Surjective g := Finite.surjective_of_injective hg_inj
    have hex_edge : ∀ a : A, ∃ e ∈ S, src e = a ∧ dst e = g a := by
      intro a
      obtain ⟨e, he, hdst_e⟩ := Finset.mem_image.mp (hg_mem a)
      obtain ⟨heS, hsrc_e⟩ := Finset.mem_filter.mp he
      exact ⟨e, heS, hsrc_e, hdst_e⟩
    let f : A → E := fun a ↦ (hex_edge a).choose
    have hf_spec : ∀ a : A, f a ∈ S ∧ src (f a) = a ∧ dst (f a) = g a :=
      fun a ↦ (hex_edge a).choose_spec
    have hf_inj : Function.Injective f := fun a₁ a₂ h ↦ by
      have h1 := (hf_spec a₁).2.1
      have h2 := (hf_spec a₂).2.1
      rw [h] at h1; exact h1.symm.trans h2
    let M : Finset E := Finset.univ.image f
    have hM_sub : M ⊆ S := by
      intro e he
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
      exact (hf_spec a).1
    have hsrc_rem : ∀ a : A, ((S \ M).filter fun e ↦ src e = a).card = k := by
      intro a
      have heq : (S \ M).filter (fun e ↦ src e = a) =
          (S.filter fun e ↦ src e = a).erase (f a) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, M, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨heS, hnot⟩, hsrce⟩
          exact ⟨fun h ↦ hnot ⟨a, h.symm⟩, heS, hsrce⟩
        · rintro ⟨hne, heS, hsrce⟩
          refine ⟨⟨heS, ?_⟩, hsrce⟩
          rintro ⟨a', rfl⟩
          have ha' : a' = a := (hf_spec a').2.1.symm.trans hsrce
          subst ha'; exact hne rfl
      rw [heq, Finset.card_erase_of_mem
        (Finset.mem_filter.mpr ⟨(hf_spec a).1, (hf_spec a).2.1⟩), hsrc a]
      omega
    have hdst_rem : ∀ a' : A, ((S \ M).filter fun e ↦ dst e = a').card = k := by
      intro a'
      obtain ⟨a, ha⟩ := hg_surj a'
      have heq : (S \ M).filter (fun e ↦ dst e = a') =
          (S.filter fun e ↦ dst e = a').erase (f a) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, M, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨heS, hnot⟩, hdste⟩
          exact ⟨fun h ↦ hnot ⟨a, h.symm⟩, heS, hdste⟩
        · rintro ⟨hne, heS, hdste⟩
          refine ⟨⟨heS, ?_⟩, hdste⟩
          rintro ⟨a₂, rfl⟩
          have hg_eq : g a₂ = g a := (hf_spec a₂).2.2.symm.trans (hdste.trans ha.symm)
          have ha₂ : a₂ = a := hg_inj hg_eq
          subst ha₂; exact hne rfl
      rw [heq, Finset.card_erase_of_mem
        (Finset.mem_filter.mpr ⟨(hf_spec a).1, (hf_spec a).2.2.trans ha⟩), hdst a']
      omega
    obtain ⟨col_rem, hcol_lt, hcol_src, hcol_dst⟩ := ih (S \ M) hsrc_rem hdst_rem
    refine ⟨fun e ↦ if e ∈ M then k else col_rem e, ?_, ?_, ?_⟩
    · intro e he
      by_cases hm : e ∈ M
      · simp [hm]
      · simp only [hm, ↓reduceIte]
        exact Nat.lt_succ_of_lt (hcol_lt e (Finset.mem_sdiff.mpr ⟨he, hm⟩))
    · intro e₁ he₁ e₂ he₂ hne hsrceq
      by_cases h1 : e₁ ∈ M <;> by_cases h2 : e₂ ∈ M
      · exfalso
        obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp h2
        have ha : a₁ = a₂ := (hf_spec a₁).2.1.symm.trans (hsrceq.trans (hf_spec a₂).2.1)
        subst ha; exact hne rfl
      · simp only [h1, h2, ↓reduceIte]
        have := hcol_lt e₂ (Finset.mem_sdiff.mpr ⟨he₂, h2⟩); omega
      · simp only [h1, h2, ↓reduceIte]
        have := hcol_lt e₁ (Finset.mem_sdiff.mpr ⟨he₁, h1⟩); omega
      · simp only [h1, h2, ↓reduceIte]
        exact hcol_src e₁ (Finset.mem_sdiff.mpr ⟨he₁, h1⟩) e₂ (Finset.mem_sdiff.mpr ⟨he₂, h2⟩)
          hne hsrceq
    · intro e₁ he₁ e₂ he₂ hne hdsteq
      by_cases h1 : e₁ ∈ M <;> by_cases h2 : e₂ ∈ M
      · exfalso
        obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp h2
        have hg_eq : g a₁ = g a₂ := (hf_spec a₁).2.2.symm.trans (hdsteq.trans (hf_spec a₂).2.2)
        have ha : a₁ = a₂ := hg_inj hg_eq
        subst ha; exact hne rfl
      · simp only [h1, h2, ↓reduceIte]
        have := hcol_lt e₂ (Finset.mem_sdiff.mpr ⟨he₂, h2⟩); omega
      · simp only [h1, h2, ↓reduceIte]
        have := hcol_lt e₁ (Finset.mem_sdiff.mpr ⟨he₁, h1⟩); omega
      · simp only [h1, h2, ↓reduceIte]
        exact hcol_dst e₁ (Finset.mem_sdiff.mpr ⟨he₁, h1⟩) e₂ (Finset.mem_sdiff.mpr ⟨he₂, h2⟩)
          hne hdsteq

/-! ### 3. `2 * d - 1` coordinate-phase decomposition of `Perm (Fin d → Fin m)` -/

/-- A permutation `φ` of `Fin d → Fin m` is a 1D coordinate phase along axis `k : Fin d` if it
fixes every coordinate `j ≠ k`. -/
def IsCoordPhase (d m : ℕ) (k : Fin d) (φ : Equiv.Perm (Fin d → Fin m)) : Prop :=
  ∀ x : Fin d → Fin m, ∀ j : Fin d, j ≠ k → φ x j = x j

theorem isCoordPhase_iff {d m : ℕ} {k : Fin d} {φ : Equiv.Perm (Fin d → Fin m)} :
    IsCoordPhase d m k φ ↔ ∀ x : Fin d → Fin m, ∀ j : Fin d, j ≠ k → φ x j = x j := by rfl

/-- Canonical `2 * d - 1`-element schedule of coordinate axes for `d ≥ 1`. -/
def phaseAxis : (d : ℕ) → 1 ≤ d → List (Fin d)
  | 0, h => by omega
  | 1, _ => [0]
  | d + 2, _ =>
    [Fin.last (d + 1)] ++ (phaseAxis (d + 1) (by omega)).map Fin.castSucc ++ [Fin.last (d + 1)]

theorem length_phaseAxis : ∀ (d : ℕ) (hd : 1 ≤ d), (phaseAxis d hd).length = 2 * d - 1
  | 0, h => by omega
  | 1, _ => rfl
  | d + 2, _ => by
    simp only [phaseAxis, List.length_append, List.length_singleton, List.length_map,
      length_phaseAxis (d + 1) (by omega)]
    omega

/-- **Coordinate-phase factorization theorem**: for every `d ≥ 1`, `m : ℕ`, and permutation
`π : Equiv.Perm (Fin d → Fin m)`, there exist `2 * d - 1` 1D coordinate-phase permutations along
the canonical schedule `phaseAxis d hd` whose composition equals `π`. -/
theorem exists_coordPhase_decomp :
    ∀ (d : ℕ) (hd : 1 ≤ d) (m : ℕ) (π : Equiv.Perm (Fin d → Fin m)),
      ∃ phases : Fin (2 * d - 1) → Equiv.Perm (Fin d → Fin m),
        (∀ idx : Fin (2 * d - 1),
          IsCoordPhase d m ((phaseAxis d hd).get (idx.cast (length_phaseAxis d hd).symm))
            (phases idx)) ∧
        (List.ofFn phases).foldl (fun acc p ↦ p * acc) 1 = π := by
  intro d
  induction d with
  | zero => intro hd; omega
  | succ d ih =>
    cases d with
    | zero =>
      intro _ m π
      refine ⟨fun _ ↦ π, ?_, ?_⟩
      · intro idx
        rw [isCoordPhase_iff]
        intro x j hj
        have h0 : (phaseAxis 1 (by omega)).get
            (idx.cast (length_phaseAxis 1 (by omega)).symm) = 0 := Fin.eq_zero _
        have hj0 : j = 0 := Fin.eq_zero j
        exact (hj (hj0.trans h0.symm)).elim
      · simp
    | succ d' =>
      intro _ m π
      -- Abbreviation: `d₁ = d' + 1 ≥ 1`, total dimension `d₁ + 1`.
      let d₁ := d' + 1
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · -- `m = 0`: `Fin (d₁ + 1) → Fin 0` is empty, so `π = 1`!
        refine ⟨fun _ ↦ 1, ?_, ?_⟩
        · intro _ ; rw [isCoordPhase_iff]; intro x; exact Fin.elim0 (x 0)
        · have hfold : ∀ l : List (Equiv.Perm (Fin (d₁ + 1) → Fin 0)),
              (∀ p ∈ l, p = 1) → l.foldl (fun acc p ↦ p * acc) 1 = 1 := by
            intro l hl
            induction l with
            | nil => rfl
            | cons a t iht =>
              have ha : a = 1 := hl a List.mem_cons_self
              rw [List.foldl_cons, ha, mul_one]
              exact iht (fun p hp ↦ hl p (List.mem_cons_of_mem a hp))
          rw [hfold _ (fun p hp ↦ by
            obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hp; rfl)]
          ext x; exact Fin.elim0 (x 0)
      · -- `m ≥ 1`: apply `exists_edgeColoring_regular` to split `π = τ₃ * τ₂ * τ₁`!
        let A := Fin d₁ → Fin m
        let splitE : (Fin (d₁ + 1) → Fin m) ≃ A × Fin m :=
          ((Fin.snocEquiv (fun _ : Fin (d₁ + 1) ↦ Fin m)).symm).trans (Equiv.prodComm _ _)
        let σ : Equiv.Perm (A × Fin m) := splitE.symm.trans (π.trans splitE)
        have hsrc : ∀ a : A,
            ((Finset.univ : Finset (A × Fin m)).filter fun e ↦ e.1 = a).card = m := by
          intro a
          have hbij : ((Finset.univ : Finset (A × Fin m)).filter fun e ↦ e.1 = a).card =
              (Finset.univ : Finset (Fin m)).card := by
            refine Finset.card_bij (fun e _ ↦ e.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
            · intro e₁ h1 e₂ h2 h
              exact Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) h
            · intro b _; exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          rw [hbij, Finset.card_univ, Fintype.card_fin]
        have hdst : ∀ a' : A,
            ((Finset.univ : Finset (A × Fin m)).filter fun e ↦ (σ e).1 = a').card = m := by
          intro a'
          have hbij : ((Finset.univ : Finset (A × Fin m)).filter fun e ↦ (σ e).1 = a').card =
              (Finset.univ : Finset (Fin m)).card := by
            refine Finset.card_bij (fun e _ ↦ (σ e).2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
            · intro e₁ h1 e₂ h2 h
              exact σ.injective (Prod.ext
                ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) h)
            · intro b' _
              exact ⟨σ.symm (a', b'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp⟩
          rw [hbij, Finset.card_univ, Fintype.card_fin]
        obtain ⟨colNat, hcol_lt, hcol_src, hcol_dst⟩ :=
          exists_edgeColoring_regular (fun e : A × Fin m ↦ e.1) (fun e ↦ (σ e).1) m
            Finset.univ hsrc hdst
        let col : A × Fin m → Fin m := fun e ↦ ⟨colNat e, hcol_lt e (Finset.mem_univ e)⟩
        -- Build `τ₁ : Perm (A × Fin m)` fixing `A`.
        have hτ1_inj : Function.Injective (fun e : A × Fin m ↦ (e.1, col e)) := by
          intro e₁ e₂ h
          obtain ⟨ha, hc⟩ := Prod.mk.inj h
          by_contra hne
          exact hcol_src e₁ (Finset.mem_univ _) e₂ (Finset.mem_univ _) hne ha (congrArg Fin.val hc)
        let τ₁ : Equiv.Perm (A × Fin m) :=
          Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hτ1_inj)
        -- Build `τ₂ : Perm (A × Fin m)` fixing `Fin m`, i.e., `r ↦ π_r : Perm A`.
        have hτ2_slice_inj : ∀ r : Fin m,
            Function.Injective (fun a : A ↦ (σ (τ₁.symm (a, r))).1) := by
          intro r a₁ a₂ ha
          by_contra hne
          have he_ne : τ₁.symm (a₁, r) ≠ τ₁.symm (a₂, r) :=
            fun h ↦ hne (Prod.mk.inj (τ₁.symm.injective h)).1
          have hcol1 : col (τ₁.symm (a₁, r)) = r := by
            have := τ₁.apply_symm_apply (a₁, r)
            exact (Prod.mk.inj this).2
          have hcol2 : col (τ₁.symm (a₂, r)) = r := by
            have := τ₁.apply_symm_apply (a₂, r)
            exact (Prod.mk.inj this).2
          exact hcol_dst _ (Finset.mem_univ _) _ (Finset.mem_univ _) he_ne ha
            (congrArg Fin.val (hcol1.trans hcol2.symm))
        let slicePerm : Fin m → Equiv.Perm A :=
          fun r ↦ Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hτ2_slice_inj r))
        let τ₂ : Equiv.Perm (A × Fin m) :=
          { toFun := fun p ↦ (slicePerm p.2 p.1, p.2)
            invFun := fun p ↦ ((slicePerm p.2).symm p.1, p.2)
            left_inv := fun ⟨a, r⟩ ↦ by simp
            right_inv := fun ⟨a, r⟩ ↦ by simp }
        let τ₃ : Equiv.Perm (A × Fin m) := σ * (τ₂ * τ₁)⁻¹
        have hτ1_fix : ∀ p : A × Fin m, (τ₁ p).1 = p.1 := fun _ ↦ rfl
        have hτ3_fix : ∀ p : A × Fin m, (τ₃ p).1 = p.1 := by
          intro p
          let q := (τ₂ * τ₁).symm p
          have hp : p = τ₂ (τ₁ q) := ((τ₂ * τ₁).apply_symm_apply p).symm
          rw [hp]
          change (σ ((τ₂ * τ₁)⁻¹ (τ₂ (τ₁ q)))).1 = (τ₂ (τ₁ q)).1
          have hinv : (τ₂ * τ₁)⁻¹ (τ₂ (τ₁ q)) = q := (τ₂ * τ₁).symm_apply_apply q
          rw [hinv]
          change (σ q).1 = (σ (τ₁.symm (τ₁ q))).1
          rw [Equiv.symm_apply_apply]
        -- Apply IH to each `slicePerm r : Perm A` (`r : Fin m`)!
        have hslice_ih : ∀ r : Fin m,
            ∃ ps : Fin (2 * d₁ - 1) → Equiv.Perm A,
              (∀ idx : Fin (2 * d₁ - 1),
                IsCoordPhase d₁ m ((phaseAxis d₁ (by omega)).get
                  (idx.cast (length_phaseAxis d₁ (by omega)).symm)) (ps idx)) ∧
              (List.ofFn ps).foldl (fun acc p ↦ p * acc) 1 = slicePerm r :=
          fun r ↦ ih (by omega) m (slicePerm r)
        let slicePhases : Fin m → Fin (2 * d₁ - 1) → Equiv.Perm A :=
          fun r ↦ (hslice_ih r).choose
        have hslice_spec : ∀ r : Fin m,
            (∀ idx : Fin (2 * d₁ - 1),
              IsCoordPhase d₁ m ((phaseAxis d₁ (by omega)).get
                (idx.cast (length_phaseAxis d₁ (by omega)).symm)) (slicePhases r idx)) ∧
            (List.ofFn (slicePhases r)).foldl (fun acc p ↦ p * acc) 1 = slicePerm r :=
          fun r ↦ (hslice_ih r).choose_spec
        -- Lift `τ₁`, each middle slice-phase, and `τ₃` back to `Fin (d₁ + 1) → Fin m` via `splitE`.
        let lift (ψ : Equiv.Perm (A × Fin m)) : Equiv.Perm (Fin (d₁ + 1) → Fin m) :=
          splitE.trans (ψ.trans splitE.symm)
        let midLift (idx : Fin (2 * d₁ - 1)) : Equiv.Perm (A × Fin m) :=
          { toFun := fun p ↦ (slicePhases p.2 idx p.1, p.2)
            invFun := fun p ↦ ((slicePhases p.2 idx).symm p.1, p.2)
            left_inv := fun ⟨a, r⟩ ↦ by simp
            right_inv := fun ⟨a, r⟩ ↦ by simp }
        let phases : Fin (2 * (d₁ + 1) - 1) → Equiv.Perm (Fin (d₁ + 1) → Fin m) :=
          fun idx ↦
            if h0 : idx.val = 0 then lift τ₁
            else if hlast : idx.val = 2 * d₁ then lift τ₃
            else lift (midLift ⟨idx.val - 1, by omega⟩)
        refine ⟨phases, ?_, ?_⟩
        · -- Every phase acts along its designated axis in `phaseAxis (d₁ + 1)`.
          intro idx
          rw [isCoordPhase_iff]
          intro x j hj
          have hget : (phaseAxis (d₁ + 1) (by omega)).get
                (idx.cast (length_phaseAxis (d₁ + 1) (by omega)).symm) =
              if h0 : idx.val = 0 then Fin.last d₁
              else if hlast : idx.val = 2 * d₁ then Fin.last d₁
              else ((phaseAxis d₁ (by omega)).get
                (⟨idx.val - 1, by rw [length_phaseAxis d₁ (by omega)]; omega⟩)).castSucc := by
            have hpa : phaseAxis (d₁ + 1) (by omega) =
                [Fin.last d₁] ++ (phaseAxis d₁ (by omega)).map Fin.castSucc ++ [Fin.last d₁] := rfl
            simp only [List.get_eq_getElem, Fin.val_cast, hpa]
            by_cases h0 : idx.val = 0
            · simp [h0]
            · by_cases hlast : idx.val = 2 * d₁
              · simp only [hlast, ↓reduceDIte]
                have hlen : ([Fin.last d₁] ++ (phaseAxis d₁ (by omega)).map Fin.castSucc).length =
                    2 * d₁ := by
                  simp [length_phaseAxis d₁ (by omega)]; omega
                rw [List.getElem_append_right (by omega)]
                simp
              · simp only [h0, hlast, ↓reduceDIte]
                have hlen : ([Fin.last d₁] ++ (phaseAxis d₁ (by omega)).map Fin.castSucc).length =
                    2 * d₁ := by
                  simp [length_phaseAxis d₁ (by omega)]; omega
                rw [List.getElem_append_left (by omega)]
                rw [List.getElem_append_right (by simp; omega)]
                simp
          rw [hget] at hj
          dsimp only [phases]
          have hsnoc_eq : ∀ (p : A × Fin m) (j : Fin (d₁ + 1)),
              splitE.symm p j = Fin.snoc (α := fun _ ↦ Fin m) p.1 p.2 j := fun _ _ ↦ rfl
          by_cases h0 : idx.val = 0
          · simp only [h0, ↓reduceDIte] at hj ⊢
            obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
            change splitE.symm (τ₁ (splitE x)) j'.castSucc = x j'.castSucc
            rw [hsnoc_eq, Fin.snoc_castSucc, hτ1_fix]; rfl
          · by_cases hlast : idx.val = 2 * d₁
            · simp only [hlast, ↓reduceDIte] at hj
              simp only [hlast, ↓reduceDIte]
              obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
              change splitE.symm (τ₃ (splitE x)) j'.castSucc = x j'.castSucc
              rw [hsnoc_eq, Fin.snoc_castSucc, hτ3_fix]; rfl
            · simp only [h0, hlast, ↓reduceDIte] at hj ⊢
              revert hj
              refine Fin.lastCases (fun _ ↦ ?_) (fun j' hj ↦ ?_) j
              · let midIdx : Fin (2 * d₁ - 1) := ⟨idx.val - 1, by omega⟩
                change splitE.symm (slicePhases (splitE x).2 midIdx (splitE x).1, (splitE x).2)
                  (Fin.last d₁) = x (Fin.last d₁)
                rw [hsnoc_eq, Fin.snoc_last]; rfl
              · let midIdx : Fin (2 * d₁ - 1) := ⟨idx.val - 1, by omega⟩
                change splitE.symm (slicePhases (splitE x).2 midIdx (splitE x).1, (splitE x).2)
                  j'.castSucc = x j'.castSucc
                rw [hsnoc_eq, Fin.snoc_castSucc]
                have hj' : j' ≠ (phaseAxis d₁ (by omega)).get
                    (midIdx.cast (length_phaseAxis d₁ (by omega)).symm) :=
                  fun h ↦ hj (congrArg Fin.castSucc h)
                exact (hslice_spec (splitE x).2).1 midIdx (splitE x).1 j' hj'
        · -- Fold of `phases` equals `lift (τ₃ * τ₂ * τ₁) = lift σ = π`!
          have hlist : List.ofFn phases =
              [lift τ₁] ++ (List.ofFn fun i : Fin (2 * d₁ - 1) ↦ lift (midLift i)) ++
                [lift τ₃] := by
            apply List.ext_getElem
            · simp [d₁]
            · intro k hk1 hk2
              simp only [List.length_ofFn] at hk1
              simp only [List.getElem_ofFn, phases]
              by_cases h0 : k = 0
              · subst h0; simp
              · by_cases hlast : k = 2 * d₁
                · subst hlast
                  have hlen : ([lift τ₁] ++
                      (List.ofFn fun i : Fin (2 * d₁ - 1) ↦ lift (midLift i))).length = 2 * d₁ := by
                    simp; omega
                  rw [List.getElem_append_right (by omega)]
                  simp [h0]
                · have hlen : ([lift τ₁] ++
                      (List.ofFn fun i : Fin (2 * d₁ - 1) ↦ lift (midLift i))).length = 2 * d₁ := by
                    simp; omega
                  rw [List.getElem_append_left (by omega)]
                  rw [List.getElem_append_right (by simp; omega)]
                  simp only [h0, hlast, ↓reduceDIte, List.length_singleton, List.getElem_ofFn]
          have hlift_hom : ∀ ψ₁ ψ₂ : Equiv.Perm (A × Fin m),
              lift (ψ₁ * ψ₂) = lift ψ₁ * lift ψ₂ := by
            intro ψ₁ ψ₂; ext x; simp [lift]
          have hlift_fold : ∀ (l : List (Equiv.Perm (A × Fin m))) (init : Equiv.Perm (A × Fin m)),
              (l.map lift).foldl (fun acc p ↦ p * acc) (lift init) =
                lift (l.foldl (fun acc p ↦ p * acc) init) := by
            intro l
            induction l with
            | nil => intro _; rfl
            | cons a t iht =>
              intro init
              rw [List.map_cons, List.foldl_cons, List.foldl_cons, ← hlift_hom, iht]
          have hmid_fold : (List.ofFn midLift).foldl (fun acc p ↦ p * acc) 1 = τ₂ := by
            have hact : ∀ (l : List (Fin (2 * d₁ - 1))) (a : A) (r : Fin m),
                ((l.map midLift).foldl (fun acc p ↦ p * acc)
                  (1 : Equiv.Perm (A × Fin m))) (a, r) =
                  (((l.map (slicePhases r)).foldl (fun acc p ↦ p * acc)
                    (1 : Equiv.Perm A)) a, r) := by
              intro l
              induction l using List.reverseRecOn with
              | nil => intro a r; rfl
              | append_singleton l' i ihl =>
                intro a r
                rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
                  List.foldl_nil, List.map_append, List.map_singleton, List.foldl_append,
                  List.foldl_cons, List.foldl_nil]
                simp only [Equiv.Perm.mul_apply, ihl a r, midLift, Equiv.coe_fn_mk]
            apply Equiv.ext
            rintro ⟨a, r⟩
            have h := hact (List.finRange (2 * d₁ - 1)) a r
            rw [show (List.finRange (2 * d₁ - 1)).map midLift = List.ofFn midLift from
              (List.ofFn_eq_map).symm] at h
            rw [show (List.finRange (2 * d₁ - 1)).map (slicePhases r) =
              List.ofFn (slicePhases r) from (List.ofFn_eq_map).symm] at h
            rw [(hslice_spec r).2] at h
            exact h
          rw [hlist, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.foldl_cons, List.foldl_nil, mul_one,
            show (List.ofFn fun i : Fin (2 * d₁ - 1) ↦ lift (midLift i)) =
              (List.ofFn midLift).map lift by rw [List.map_ofFn]; rfl,
            hlift_fold, ← hlift_hom]
          -- Note: `(List.ofFn midLift).foldl (fun acc p ↦ p * acc) τ₁ = τ₂ * τ₁`.
          have hfold_init : ∀ (l : List (Equiv.Perm (A × Fin m))) (init : Equiv.Perm (A × Fin m)),
              l.foldl (fun acc p ↦ p * acc) init = (l.foldl (fun acc p ↦ p * acc) 1) * init := by
            intro l
            induction l using List.reverseRecOn with
            | nil => intro init; simp
            | append_singleton l' x ihl =>
              intro init
              rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
                List.foldl_append, List.foldl_cons, List.foldl_nil, ihl, mul_assoc]
          rw [hfold_init, hmid_fold]
          have hτ3_mul : τ₃ * (τ₂ * τ₁) = σ := inv_mul_cancel_right σ (τ₂ * τ₁)
          rw [hτ3_mul]
          ext x
          simp [lift, σ]

end Papers.arxiv_2410_10194

end
