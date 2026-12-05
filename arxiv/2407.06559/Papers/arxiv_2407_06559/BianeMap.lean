module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan D. Farley, Murali K. Srinivasan,
   "Subspaces, subsets, and Motzkin paths", arXiv:2407.06559, https://arxiv.org/abs/2407.06559,
   DOI: https://doi.org/10.1016/j.ejc.2025.104173. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06559.Involutions
public import Papers.arxiv_2407_06559.MotzkinWeight

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Biane's Map from Involutions to Motzkin Paths

This module formalizes Biane's map from involutions to Motzkin paths and the combinatorial proof of
the Motzkin-path `q`-binomial expansion (Theorem 1.1) from Sections 1–2 of Jonathan D. Farley and
Murali K. Srinivasan, *"Subspaces, subsets, and Motzkin paths"* (`arXiv:2407.06559`):

1. **Biane's map**: `motzkinPathOfSteps`, `allLevelPath`, `bianeStep`, `bianeHeight`, `bianePath`,
   the down-step identity `downCount_bianePath` (`|ℬ(δ)| = |δ|`), and the `[0,5][2,4] ↦ UHUHDD`
   benchmark (`exampleInv6`, `uhuhddPath`, `bianePath_exampleInv6`).
2. **Fiber enumeration and `q`-weight identity**: Lemma 2.5 (`sum_bianePath_pow_invWeight`), showing
   `∑_{δ ∈ ℐ(n), ℬ(δ) = P} q^{w(δ)} = w(P, q)` over any commutative semiring, and its `q = 1`
   specialization Lemma 2.4 (`card_bianePath_eq_prod_down_height`).
3. **Motzkin-path expansions (Theorem 1.1)**: `qBinom_eq_sum_motzkinPath` and
   `galoisNumber_eq_sum_motzkinPath` over an arbitrary commutative ring.

## Main declarations

- `motzkinPathOfSteps`, `motzkinPathOfSteps_step`, `motzkinPathOfSteps_height`, `allLevelPath`.
- `bianeStep`, `bianeHeight`, `bianePath`, `downCount_bianePath`, `exampleInv6`, `uhuhddPath`,
  `bianePath_exampleInv6`.
- `sum_bianePath_pow_invWeight`, `card_bianePath_eq_prod_down_height`,
  `qBinom_eq_sum_motzkinPath`, `galoisNumber_eq_sum_motzkinPath`.

## Source correspondence

- `bp.tex`, Section 1 (Theorem 1.1 / `\label{fs}` / `\label{qbi}`).
- `bp.tex`, Section 2 (Biane's map `\label{invmp}`, Example
  `[1,6][3,5] ↦ UHUHDD`, Lemma 2.4, Lemma 2.5 / `\label{qa}`, and proof of Theorem 1.1).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_06559

open scoped Finset

/-! ### Biane's map from involutions to Motzkin paths -/

section BianeMap

/-- Construct a `Combinatorics.MotzkinPath p j l` from a valid step profile and height profile. -/
def motzkinPathOfSteps : ∀ {p j l : ℕ} (steps : Fin p → Combinatorics.MotzkinStep)
    (h : Fin (p + 1) → ℕ), h 0 = j → h (Fin.last p) = l →
    (∀ i : Fin p, (steps i).nextHeight? (h i.castSucc) = some (h i.succ)) →
    Combinatorics.MotzkinPath p j l
  | 0, j, _, _, _h, h0, hlast, _ => (h0.symm.trans hlast) ▸ .nil j
  | _ + 1, _j, _, steps, h, h0, hlast, hnext =>
    .cons (steps 0) (h0 ▸ hnext 0)
      (motzkinPathOfSteps (fun i ↦ steps i.succ) (fun i ↦ h i.succ) rfl hlast
        fun i ↦ hnext i.succ)

/-- The `i`-th step of `motzkinPathOfSteps steps h h0 hlast hnext` is `steps i`. -/
theorem motzkinPathOfSteps_step {p j l : ℕ} (steps : Fin p → Combinatorics.MotzkinStep)
    (h : Fin (p + 1) → ℕ) (h0 : h 0 = j) (hlast : h (Fin.last p) = l)
    (hnext : ∀ i : Fin p, (steps i).nextHeight? (h i.castSucc) = some (h i.succ))
    (i : Fin p) : (motzkinPathOfSteps steps h h0 hlast hnext).step i = steps i := by
  induction p generalizing j with
  | zero => exact i.elim0
  | succ p ih =>
    refine Fin.cases ?_ ?_ i
    · rw [motzkinPathOfSteps, Combinatorics.MotzkinPath.step_cons_zero]
    · intro i'
      rw [motzkinPathOfSteps, Combinatorics.MotzkinPath.step_cons_succ]
      exact ih (fun x ↦ steps x.succ) (fun x ↦ h x.succ) rfl hlast (fun x ↦ hnext x.succ) i'

/-- The height of `motzkinPathOfSteps steps h h0 hlast hnext` at vertex `s` is `h s`. -/
theorem motzkinPathOfSteps_height {p j l : ℕ} (steps : Fin p → Combinatorics.MotzkinStep)
    (h : Fin (p + 1) → ℕ) (h0 : h 0 = j) (hlast : h (Fin.last p) = l)
    (hnext : ∀ i : Fin p, (steps i).nextHeight? (h i.castSucc) = some (h i.succ))
    (s : Fin (p + 1)) : (motzkinPathOfSteps steps h h0 hlast hnext).height s = h s := by
  induction p generalizing j with
  | zero =>
    obtain rfl : j = l := h0.symm.trans hlast
    rw [Fin.eq_zero s, motzkinPathOfSteps]; simpa using h0.symm
  | succ p ih =>
    refine Fin.cases ?_ ?_ s
    · simpa [motzkinPathOfSteps] using h0.symm
    · intro s'
      rw [motzkinPathOfSteps, Combinatorics.MotzkinPath.height_cons_succ]
      exact ih (fun x ↦ steps x.succ) (fun x ↦ h x.succ) rfl hlast (fun x ↦ hnext x.succ) s'

/-- Canonical all-level closed Motzkin path of length `n`. -/
def allLevelPath : (n : ℕ) → MotzkinPath n
  | 0 => .nil 0
  | m + 1 => .cons .level rfl (allLevelPath m)

/-- Biane's step at position `t : Fin n` for a permutation `δ : Equiv.Perm (Fin n)`:
`.up` if `t < δ t`, `.down` if `δ t < t`, and `.level` if `δ t = t`. -/
def bianeStep {n : ℕ} (δ : Equiv.Perm (Fin n)) (t : Fin n) : Combinatorics.MotzkinStep :=
  if t < δ t then .up else if δ t < t then .down else .level

/-- Definitional formula for `bianeStep`. -/
theorem bianeStep_def {n : ℕ} (δ : Equiv.Perm (Fin n)) (t : Fin n) :
    bianeStep δ t = if t < δ t then .up else if δ t < t then .down else .level := by
  unfold bianeStep; rfl

/-- `bianeStep δ t = .up` if and only if `t < δ t`. -/
theorem bianeStep_eq_up_iff {n : ℕ} (δ : Equiv.Perm (Fin n)) (t : Fin n) :
    bianeStep δ t = .up ↔ t < δ t := by rw [bianeStep_def]; split_ifs with h1 h2 <;> simp [h1]

/-- `bianeStep δ t = .down` if and only if `δ t < t`. -/
theorem bianeStep_eq_down_iff {n : ℕ} (δ : Equiv.Perm (Fin n)) (t : Fin n) :
    bianeStep δ t = .down ↔ δ t < t := by
  rw [bianeStep_def]; split_ifs with h1 h2 <;> simp [*, asymm]

/-- `bianeStep δ t = .level` if and only if `δ t = t`. -/
theorem bianeStep_eq_level_iff {n : ℕ} (δ : Equiv.Perm (Fin n)) (t : Fin n) :
    bianeStep δ t = .level ↔ δ t = t := by
  rw [bianeStep_def]; split_ifs with h1 h2
  · simp [(ne_of_lt h1).symm]
  · simp [(ne_of_gt h2).symm]
  · simp [le_antisymm (not_lt.mp h1) (not_lt.mp h2)]

/-- Number of 2-cycles `[i, j]` of `δ` straddling cut `s : Fin (n + 1)` (`i < s ≤ j`). -/
def bianeHeight {n : ℕ} (δ : Equiv.Perm (Fin n)) (s : Fin (n + 1)) : ℕ :=
  #(Finset.univ.filter fun i : Fin n ↦ i.val < s.val ∧ s.val ≤ (δ i).val)

/-- Definitional formula for `bianeHeight`. -/
theorem bianeHeight_def {n : ℕ} (δ : Equiv.Perm (Fin n)) (s : Fin (n + 1)) :
    bianeHeight δ s =
      #(Finset.univ.filter fun i : Fin n ↦ i.val < s.val ∧ s.val ≤ (δ i).val) := by
  unfold bianeHeight; rfl

/-- At cut `0`, `bianeHeight δ 0 = 0`. -/
theorem bianeHeight_zero {n : ℕ} (δ : Equiv.Perm (Fin n)) : bianeHeight δ 0 = 0 := by
  simp [bianeHeight]

/-- At the right endpoint `Fin.last n`, `bianeHeight δ (Fin.last n) = 0`. -/
theorem bianeHeight_last {n : ℕ} (δ : Equiv.Perm (Fin n)) :
    bianeHeight δ (Fin.last n) = 0 := by
  rw [bianeHeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ ⟨_, h⟩; simp only [Fin.val_last] at h
  exact absurd (Fin.isLt (δ i)) (not_lt.mpr h)

/-- Step transition of `bianeHeight` along `bianeStep` for an involution `δ ∈ involutionSet n`. -/
theorem bianeHeight_next {n : ℕ} {δ : Equiv.Perm (Fin n)} (hδ : δ ∈ involutionSet n)
    (t : Fin n) :
    (bianeStep δ t).nextHeight? (bianeHeight δ t.castSucc) = some (bianeHeight δ t.succ) := by
  let S0 := Finset.univ.filter fun i : Fin n ↦ i.val < t.val ∧ t.val ≤ (δ i).val
  let S1 := Finset.univ.filter fun i : Fin n ↦ i.val < t.val + 1 ∧ t.val + 1 ≤ (δ i).val
  change (bianeStep δ t).nextHeight? #S0 = some #S1
  rcases lt_trichotomy t (δ t) with hlt | heq | hgt
  · rw [(bianeStep_eq_up_iff δ t).mpr hlt, Combinatorics.MotzkinStep.nextHeight?_up]; congr 1
    have hS1 : S1 = insert t S0 := by
      ext i; simp only [S1, S0, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hi1, hi2⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi1) with h_eq | h_lt
        · left; exact Fin.ext h_eq
        · right; exact ⟨h_lt, Nat.le_of_succ_le hi2⟩
      · rintro (hit | ⟨hi1, hi2⟩)
        · rw [hit]; exact ⟨Nat.lt_succ_self _, by have : t.val < (δ t).val := hlt; omega⟩
        · refine ⟨Nat.lt_succ_of_lt hi1, ?_⟩
          have hne : δ i ≠ t := fun h ↦ by
            have h1 := (apply_eq_iff_of_mem_involutionSet hδ _ _).mp h
            have hlt' : t < δ t := hlt; rw [h1] at hlt'
            have : t.val < i.val := hlt'; omega
          have : (δ i).val ≠ t.val := fun h ↦ hne (Fin.ext h); omega
    rw [hS1, Finset.card_insert_of_notMem (by simp [S0])]
  · rw [(bianeStep_eq_level_iff δ t).mpr heq.symm, Combinatorics.MotzkinStep.nextHeight?_level]
    congr 1
    have hS : S0 = S1 := by
      ext i; simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
      · intro ⟨hi1, hi2⟩
        have hne : δ i ≠ t := fun h ↦ by
          have := δ.injective (h.trans heq); subst this; exact lt_irrefl _ hi1
        have : (δ i).val ≠ t.val := fun h ↦ hne (Fin.ext h)
        exact ⟨Nat.lt_succ_of_lt hi1, by omega⟩
      · intro ⟨hi1, hi2⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi1) with h_eq | h_lt
        · have : i = t := Fin.ext h_eq; rw [this, ← heq] at hi2; omega
        · exact ⟨h_lt, Nat.le_of_succ_le hi2⟩
    rw [hS]
  · rw [(bianeStep_eq_down_iff δ t).mpr hgt]
    have hS0 : S0 = insert (δ t) S1 := by
      ext i; simp only [S0, S1, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hi1, hi2⟩
        rcases eq_or_ne (δ i) t with h_eq | hne
        · left; exact ((apply_eq_iff_of_mem_involutionSet hδ _ _).mp h_eq).symm
        · right; have : (δ i).val ≠ t.val := fun h ↦ hne (Fin.ext h)
          exact ⟨Nat.lt_succ_of_lt hi1, by omega⟩
      · rintro (rfl | ⟨hi1, hi2⟩)
        · exact ⟨hgt, by rw [mem_involutionSet_iff.mp hδ t]⟩
        · refine ⟨?_, Nat.le_of_succ_le hi2⟩
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi1) with h_eq | h_lt
          · have hit : i = t := Fin.ext h_eq; rw [hit] at hi2
            have : (δ t).val < t.val := hgt; omega
          · exact h_lt
    have hnot : δ t ∉ S1 := by
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, mem_involutionSet_iff.mp hδ t]
      intro h; omega
    rw [hS0, Finset.card_insert_of_notMem hnot, Combinatorics.MotzkinStep.nextHeight?_down_succ]

/-- Biane's map `ℬ : ℐ(n) → MotzkinPath n`. -/
def bianePath {n : ℕ} (δ : Equiv.Perm (Fin n)) : MotzkinPath n :=
  if hδ : δ ∈ involutionSet n then
    motzkinPathOfSteps (bianeStep δ) (bianeHeight δ) (bianeHeight_zero δ) (bianeHeight_last δ)
      (bianeHeight_next hδ)
  else allLevelPath n

/-- On an involution `δ ∈ involutionSet n`, the `t`-th step of `bianePath δ` is `bianeStep δ t`. -/
theorem bianePath_step {n : ℕ} {δ : Equiv.Perm (Fin n)} (hδ : δ ∈ involutionSet n)
    (t : Fin n) : (bianePath δ).step t = bianeStep δ t := by
  rw [bianePath, dite_eq_left hδ, motzkinPathOfSteps_step]

/-- On an involution `δ ∈ involutionSet n`, the height of `bianePath δ` at `s` is
`bianeHeight δ s`. -/
theorem bianePath_height {n : ℕ} {δ : Equiv.Perm (Fin n)} (hδ : δ ∈ involutionSet n)
    (s : Fin (n + 1)) : (bianePath δ).height s = bianeHeight δ s := by
  rw [bianePath, dite_eq_left hδ, motzkinPathOfSteps_height]

/-- The number of down steps of `bianePath δ` equals the number of 2-cycles `invNumCycles δ`. -/
theorem downCount_bianePath {n : ℕ} {δ : Equiv.Perm (Fin n)} (hδ : δ ∈ involutionSet n) :
    downCount (bianePath δ) = invNumCycles δ := by
  rw [downCount_def, invNumCycles_def]
  refine Finset.card_bij (fun t _ ↦ (δ t, t)) ?_ (fun _ _ _ _ h ↦ congrArg Prod.snd h) ?_
  · intro t ht; rw [Finset.mem_filter] at ht
    rw [bianePath_step hδ, bianeStep_eq_down_iff] at ht
    exact mem_twoCycleFinset_iff.mpr ⟨ht.2, mem_involutionSet_iff.mp hδ t⟩
  · rintro ⟨i, j⟩ hij; rw [mem_twoCycleFinset_iff] at hij
    have hji := (apply_eq_iff_of_mem_involutionSet hδ i j).mp hij.2
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [bianePath_step hδ, bianeStep_eq_down_iff, hji]; exact hij.1⟩, by rw [hji]⟩

/-- Benchmark involution `[1,6][3,5] ∈ ℐ(6)` (0-indexed `[0,5][2,4]`). -/
def exampleInv6 : Equiv.Perm (Fin 6) := Equiv.swap 0 5 * Equiv.swap 2 4

/-- The Motzkin path `UHUHDD ∈ ℳ(6)`. -/
def uhuhddPath : MotzkinPath 6 :=
  .cons .up (Combinatorics.MotzkinStep.nextHeight?_up 0) <|
  .cons .level (Combinatorics.MotzkinStep.nextHeight?_level 1) <|
  .cons .up (Combinatorics.MotzkinStep.nextHeight?_up 1) <|
  .cons .level (Combinatorics.MotzkinStep.nextHeight?_level 2) <|
  .cons .down (Combinatorics.MotzkinStep.nextHeight?_down_succ 1) <|
  .cons .down (Combinatorics.MotzkinStep.nextHeight?_down_succ 0) (.nil 0)

/-- `exampleInv6` is an involution on `Fin 6`. -/
theorem exampleInv6_mem : exampleInv6 ∈ involutionSet 6 := by rw [mem_involutionSet_iff]; decide

/-- Biane's map sends `exampleInv6` to `uhuhddPath`. -/
theorem bianePath_exampleInv6 : bianePath exampleInv6 = uhuhddPath := by
  apply Combinatorics.MotzkinPath.step_injective
  ext t; rw [bianePath_step exampleInv6_mem]; fin_cases t <;> decide

end BianeMap

/-! ### Fiber `q`-weight, fiber cardinality, and Motzkin-path `q`-binomial expansion -/

section MotzkinWeightFiber

private lemma height_eq_of_forall_lt_step_eq_up {n : ℕ} (P : MotzkinPath n) (k : ℕ)
    (hk : k ≤ n) (hup : ∀ s : Fin n, s.val < k → P.step s = .up) :
    P.height ⟨k, Nat.lt_succ_of_le hk⟩ = k := by
  induction k with
  | zero => exact Combinatorics.MotzkinPath.height_zero P
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk) (fun s hs ↦ hup s (Nat.lt_succ_of_lt hs))
    have hnext := P.nextHeight?_height_castSucc ⟨k, hk⟩
    rw [hup ⟨k, hk⟩ (Nat.lt_succ_self k), Combinatorics.MotzkinStep.nextHeight?_up] at hnext
    have hcs : P.height (⟨k, hk⟩ : Fin n).castSucc = k := hprev
    rw [hcs] at hnext
    exact (Option.some.inj hnext).symm

private lemma exists_step_ne_up {n : ℕ} (hn : 0 < n) (P : MotzkinPath n) :
    ∃ t : Fin n, P.step t ≠ .up := by
  by_contra h; push Not at h
  have hlast := height_eq_of_forall_lt_step_eq_up P n le_rfl (fun s _ ↦ h s)
  change P.height (Fin.last n) = n at hlast
  rw [Combinatorics.MotzkinPath.height_last] at hlast; omega

private def levelReducePath {m : ℕ} (P : MotzkinPath (m + 1)) (t : Fin (m + 1))
    (ht_step : P.step t = .level) : MotzkinPath m :=
  let ht_succ_h : P.height t.succ = P.height t.castSucc := by
    have hn1 := P.nextHeight?_height_castSucc t
    rw [ht_step, Combinatorics.MotzkinStep.nextHeight?_level] at hn1
    exact (Option.some.inj hn1).symm
  let steps' : Fin m → Combinatorics.MotzkinStep := fun s ↦ P.step (t.succAbove s)
  let heights' : Fin (m + 1) → ℕ := fun s ↦
    if s.val ≤ t.val then P.height ⟨s.val, by have := s.isLt; omega⟩
    else P.height ⟨s.val + 1, by have := s.isLt; omega⟩
  motzkinPathOfSteps steps' heights' (by simp [heights', Combinatorics.MotzkinPath.height_zero])
    (by
      simp only [heights', Fin.val_last]; split_ifs with hle
      · have hteq : t = Fin.last m := by
          apply Fin.ext; simp only [Fin.val_last]; have := t.isLt; omega
        rw [show (⟨m, by omega⟩ : Fin (m + 2)) = t.castSucc from Fin.ext (by simp [hteq]),
          ← ht_succ_h, show t.succ = Fin.last (m + 1) from Fin.ext (by simp [hteq]),
          Combinatorics.MotzkinPath.height_last]
      · exact Combinatorics.MotzkinPath.height_last P)
    (fun s ↦ by
      have hs_lt := s.isLt; have ht_lt := t.isLt
      dsimp only [steps', heights']; simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs with h1 h2 h3
      · rw [Fin.succAbove_of_castSucc_lt _ _ (show s.castSucc < t from by
          change s.val < t.val; omega)]
        exact P.nextHeight?_height_castSucc s.castSucc
      · have hs_eq : s.val = t.val := by omega
        rw [Fin.succAbove_of_le_castSucc _ _ (show t ≤ s.castSucc from by
            change t.val ≤ s.val; omega),
          show (⟨s.val, by omega⟩ : Fin (m + 2)) = t.castSucc from Fin.ext hs_eq, ← ht_succ_h,
          show t.succ = s.succ.castSucc from Fin.ext (by simp [hs_eq])]
        exact P.nextHeight?_height_castSucc s.succ
      · omega
      · rw [Fin.succAbove_of_le_castSucc _ _ (show t ≤ s.castSucc from by
          change t.val ≤ s.val; omega)]
        exact P.nextHeight?_height_castSucc s.succ)

private lemma levelReducePath_step {m : ℕ} (P : MotzkinPath (m + 1)) (t : Fin (m + 1))
    (ht_step : P.step t = .level) (s : Fin m) :
    (levelReducePath P t ht_step).step s = P.step (t.succAbove s) := by
  rw [levelReducePath, motzkinPathOfSteps_step]

private lemma levelReducePath_weight {R : Type*} [CommSemiring R] (q : R) {m : ℕ}
    (P : MotzkinPath (m + 1)) (t : Fin (m + 1)) (ht_step : P.step t = .level)
    (ht_height : P.height t.castSucc = t.val) :
    motzkinWeight q P = q ^ t.val * motzkinWeight q (levelReducePath P t ht_step) := by
  have ht_succ_h : P.height t.succ = P.height t.castSucc := by
    have hn1 := P.nextHeight?_height_castSucc t
    rw [ht_step, Combinatorics.MotzkinStep.nextHeight?_level] at hn1
    exact (Option.some.inj hn1).symm
  rw [motzkinWeight_eq_prod, motzkinWeight_eq_prod, Fin.prod_univ_succAbove _ t]; congr 1
  · rw [ht_step, ht_height, motzkinStepWeight_level]
  · refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [levelReducePath, motzkinPathOfSteps_step, motzkinPathOfSteps_height]
    simp only [Fin.val_castSucc]
    have hs_lt := s.isLt; have ht_lt := t.isLt
    by_cases hs : s.castSucc < t
    · rw [Fin.succAbove_of_castSucc_lt _ _ hs]
      split_ifs with h <;> [rfl; exact absurd (show s.val ≤ t.val from hs.le) h]
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hs)]
      split_ifs with h
      · have hs_eq : s.val = t.val := by have : t.val ≤ s.val := not_lt.mp hs; omega
        rw [show (⟨s.val, by omega⟩ : Fin (m + 2)) = t.castSucc from Fin.ext hs_eq,
          ← ht_succ_h, show t.succ = s.succ.castSucc from Fin.ext (by simp [hs_eq])]
      · rfl

private lemma sum_bianePath_level_case {R : Type*} [CommSemiring R] (q : R) {m : ℕ}
    (P : MotzkinPath (m + 1)) (t : Fin (m + 1)) (ht_up : ∀ s : Fin (m + 1), s < t → P.step s = .up)
    (ht_step : P.step t = .level) (ht_height : P.height t.castSucc = t.val)
    (ihP : ∀ P' : MotzkinPath m,
      ∑ δ' ∈ (involutionSet m).filter (fun δ' ↦ bianePath δ' = P'), q ^ invWeight δ' =
        motzkinWeight q P') :
    ∑ δ ∈ (involutionSet (m + 1)).filter (fun δ ↦ bianePath δ = P), q ^ invWeight δ =
      motzkinWeight q P := by
  let P' := levelReducePath P t ht_step
  rw [levelReducePath_weight q P t ht_step ht_height, ← ihP P', Finset.mul_sum]
  refine Finset.sum_bij' (fun δ _ ↦ restrictFixed t δ) (fun δ' _ ↦ insertFixed t δ') ?_ ?_ ?_ ?_ ?_
  · intro δ hδ; rw [Finset.mem_filter] at hδ
    have hδt : δ t = t := by
      rw [← bianeStep_eq_level_iff, ← bianePath_step hδ.1 t, hδ.2, ht_step]
    have hδ_eq := insertFixed_restrictFixed hδt
    have hδ' := (insertFixed_mem_involutionSet_iff t _).mp (hδ_eq ▸ hδ.1)
    refine Finset.mem_filter.mpr ⟨hδ', Combinatorics.MotzkinPath.step_injective (funext fun s ↦ ?_)⟩
    rw [bianePath_step hδ', levelReducePath_step]
    rw [← hδ.2, bianePath_step hδ.1 (t.succAbove s), bianeStep_def, bianeStep_def]
    have hs_eq : δ (t.succAbove s) = t.succAbove (restrictFixed t δ s) := by
      conv_lhs => rw [← hδ_eq, insertFixed_apply_succAbove]
    rw [hs_eq]; simp only [(Fin.strictMono_succAbove t).lt_iff_lt]
  · intro δ' hδ'; rw [Finset.mem_filter] at hδ'
    have hδ := (insertFixed_mem_involutionSet_iff t δ').mpr hδ'.1
    refine Finset.mem_filter.mpr ⟨hδ, Combinatorics.MotzkinPath.step_injective (funext fun x ↦ ?_)⟩
    rw [bianePath_step hδ]; rcases eq_or_ne x t with hxt | hx
    · rw [hxt, (bianeStep_eq_level_iff _ _).mpr (insertFixed_apply_self t δ'), ht_step]
    · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hx
      have hstep' : bianeStep δ' s = P.step (t.succAbove s) := by
        rw [← bianePath_step hδ'.1 s, hδ'.2, levelReducePath_step]
      rw [← hstep', bianeStep_def, bianeStep_def, insertFixed_apply_succAbove]
      simp only [(Fin.strictMono_succAbove t).lt_iff_lt]
  · intro δ hδ; rw [Finset.mem_filter] at hδ
    exact insertFixed_restrictFixed (by
      rw [← bianeStep_eq_level_iff, ← bianePath_step hδ.1 t, hδ.2, ht_step])
  · intro δ' _; exact restrictFixed_insertFixed t δ'
  · intro δ hδ; rw [Finset.mem_filter] at hδ
    have hδt : δ t = t := by
      rw [← bianeStep_eq_level_iff, ← bianePath_step hδ.1 t, hδ.2, ht_step]
    set δ' := restrictFixed t δ; have hδ_eq := insertFixed_restrictFixed hδt
    have hδ' := (insertFixed_mem_involutionSet_iff t δ').mp (hδ_eq ▸ hδ.1)
    have hcount :
        #((twoCycleFinset δ').filter fun p ↦ t.succAbove p.1 < t ∧ t < t.succAbove p.2) =
          t.val := by
      rw [← Fintype.card_fin t.val, ← Finset.card_univ]
      refine Finset.card_bij
        (fun p hp ↦ (⟨p.1.val, by
          have hlt := (Finset.mem_filter.mp hp).2.1
          by_contra hle; rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hle)] at hlt
          exact absurd (lt_trans Fin.castSucc_lt_succ hlt) (not_lt.mpr (not_lt.mp hle))⟩ :
          Fin t.val))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ hp₁ _ hp₂ heq ↦ twoCycleFinset_fst_inj δ'
          (Finset.mem_filter.mp hp₁).1 (Finset.mem_filter.mp hp₂).1
          (Fin.ext (congrArg (Fin.val : Fin t.val → ℕ) heq)))
        ?_
      intro j _; have hjlt := j.isLt; have htlt := t.isLt
      have hj : (⟨j.val, by omega⟩ : Fin m).castSucc < t := j.isLt
      let a : Fin m := ⟨j.val, by omega⟩
      have ha_cast : t.succAbove a = ⟨j.val, by omega⟩ := Fin.succAbove_of_castSucc_lt _ _ hj
      have ha_lt : a < δ' a := by
        have hlt_a : t.succAbove a < t := by rw [ha_cast]; exact hj
        have := bianePath_step hδ.1 (t.succAbove a)
        rw [hδ.2, ht_up _ hlt_a, eq_comm, bianeStep_eq_up_iff, ← hδ_eq,
          insertFixed_apply_succAbove] at this
        exact (Fin.strictMono_succAbove t).lt_iff_lt.mp this
      have ht_lt_b : t < t.succAbove (δ' a) := by
        rcases lt_or_gt_of_ne (Fin.succAbove_ne t (δ' a)) with hlt | hgt
        · have hup_b := ht_up (t.succAbove (δ' a)) hlt
          rw [← hδ.2, bianePath_step hδ.1, bianeStep_eq_up_iff, ← hδ_eq,
            insertFixed_apply_succAbove, mem_involutionSet_iff.mp hδ' a] at hup_b
          exact absurd (lt_trans ((Fin.strictMono_succAbove t) ha_lt) hup_b) (lt_irrefl _)
        · exact hgt
      exact ⟨(a, δ' a), Finset.mem_filter.mpr
        ⟨mem_twoCycleFinset_iff.mpr ⟨ha_lt, rfl⟩, ha_cast ▸ hj, ht_lt_b⟩, Fin.ext rfl⟩
    conv_lhs => rw [← hδ_eq, invWeight_insertFixed, hcount, add_comm (invWeight δ'), pow_add]

private lemma pos_of_down {n : ℕ} {P : MotzkinPath n} {t : Fin n}
    (ht_step : P.step t = .down) (ht_height : P.height t.castSucc = t.val) : 0 < t.val := by
  have hn1 := P.nextHeight?_height_castSucc t; rw [ht_step, ht_height] at hn1
  cases htv : t.val with | zero => simp [htv] at hn1 | succ _ => omega

private lemma height_succ_of_down {n : ℕ} {P : MotzkinPath n} {t : Fin n}
    (ht_step : P.step t = .down) (ht_height : P.height t.castSucc = t.val) :
    P.height t.succ = t.val - 1 := by
  have hn1 := P.nextHeight?_height_castSucc t; rw [ht_step, ht_height] at hn1
  cases htv : t.val with
  | zero => simp [htv] at hn1
  | succ t' =>
    rw [htv, Combinatorics.MotzkinStep.nextHeight?_down_succ] at hn1
    simpa using (Option.some.inj hn1).symm

private def downReducePath {m : ℕ} (P : MotzkinPath (m + 2)) (t : Fin (m + 2))
    (ht_step : P.step t = .down) (ht_height : P.height t.castSucc = t.val) : MotzkinPath m :=
  let ht_pos : 0 < t.val := pos_of_down ht_step ht_height
  let ht_succ_h := height_succ_of_down ht_step ht_height
  let steps' : Fin m → Combinatorics.MotzkinStep := fun s ↦
    if s.val < t.val - 1 then .up else P.step ⟨s.val + 2, by have := s.isLt; omega⟩
  let heights' : Fin (m + 1) → ℕ := fun s ↦
    if s.val ≤ t.val - 1 then s.val else P.height ⟨s.val + 2, by have := s.isLt; omega⟩
  motzkinPathOfSteps steps' heights' (by simp [heights'])
    (by
      have ht_lt := t.isLt
      simp only [heights', Fin.val_last]; split_ifs with hle
      · have hteq : t.val = m + 1 := by omega
        have htsucc : t.succ = Fin.last (m + 2) := Fin.ext (by simp [hteq])
        have hzero := ht_succ_h.symm.trans (htsucc ▸ Combinatorics.MotzkinPath.height_last P)
        omega
      · exact Combinatorics.MotzkinPath.height_last P)
    (fun s ↦ by
      have hs_lt := s.isLt; have ht_lt := t.isLt
      dsimp only [steps', heights']; simp only [Fin.val_castSucc, Fin.val_succ]
      rcases lt_trichotomy s.val (t.val - 1) with hlt | heq | hgt
      · have h1 : s.val ≤ t.val - 1 := hlt.le; have h2 : s.val + 1 ≤ t.val - 1 := hlt
        simp [hlt, h1, h2]
      · simp only [not_lt.mpr heq.ge, ↓reduceIte, heq.le, show ¬ s.val + 1 ≤ t.val - 1 by omega]
        have hcs : (⟨s.val + 2, by omega⟩ : Fin (m + 2)).castSucc = t.succ :=
          Fin.ext (by simp [heq]; omega)
        have hsucc : (⟨s.val + 2, by omega⟩ : Fin (m + 2)).succ = ⟨s.val + 1 + 2, by omega⟩ :=
          Fin.ext rfl
        have hn := P.nextHeight?_height_castSucc ⟨s.val + 2, by omega⟩
        rwa [hcs, ht_succ_h, ← heq, hsucc] at hn
      · simp only [not_lt.mpr hgt.le, ↓reduceIte, not_le.mpr hgt,
          show ¬ s.val + 1 ≤ t.val - 1 by omega]
        exact P.nextHeight?_height_castSucc ⟨s.val + 2, by omega⟩)

private lemma downReducePath_step {m : ℕ} (P : MotzkinPath (m + 2)) (t : Fin (m + 2))
    (ht_step : P.step t = .down) (ht_height : P.height t.castSucc = t.val) (s : Fin m) :
    (downReducePath P t ht_step ht_height).step s =
      if s.val < t.val - 1 then .up else P.step ⟨s.val + 2, by have := s.isLt; omega⟩ := by
  rw [downReducePath, motzkinPathOfSteps_step]

private lemma downReducePath_weight {R : Type*} [CommSemiring R] (q : R) {m : ℕ}
    (P : MotzkinPath (m + 2)) (t : Fin (m + 2))
    (ht_up : ∀ s : Fin (m + 2), s < t → P.step s = .up)
    (ht_step : P.step t = .down) (ht_height : P.height t.castSucc = t.val) :
    motzkinWeight q P =
      motzkinStepWeight q t.val .down * motzkinWeight q (downReducePath P t ht_step ht_height) := by
  have ht_pos := pos_of_down ht_step ht_height
  have ht_succ_h := height_succ_of_down ht_step ht_height
  have ht_lt := t.isLt; let P' := downReducePath P t ht_step ht_height
  rw [motzkinWeight_eq_prod, motzkinWeight_eq_prod]
  have hP_split :
      (∏ s : Fin (m + 2), motzkinStepWeight q (P.height s.castSucc) (P.step s)) =
      motzkinStepWeight q t.val .down *
        ∏ s ∈ Finset.univ.filter (fun s : Fin (m + 2) ↦ t.val < s.val),
          motzkinStepWeight q (P.height s.castSucc) (P.step s) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s : Fin (m + 2) ↦ s = t),
      Finset.filter_eq', ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ t) h),
      Finset.prod_singleton, ht_step, ht_height]; congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter fun s : Fin (m + 2) ↦ s ≠ t)
      (fun s : Fin (m + 2) ↦ t.val < s.val)]
    have hpre : ∏ s ∈ (Finset.univ.filter fun s : Fin (m + 2) ↦ s ≠ t).filter
          (fun s : Fin (m + 2) ↦ ¬ t.val < s.val),
          motzkinStepWeight q (P.height s.castSucc) (P.step s) = 1 :=
      Finset.prod_eq_one fun s hs ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        rw [ht_up s (lt_of_le_of_ne (not_lt.mp hs.2) hs.1), motzkinStepWeight_up]
    have hfilt : (Finset.univ.filter fun s : Fin (m + 2) ↦ s ≠ t).filter
        (fun s : Fin (m + 2) ↦ t.val < s.val) =
        Finset.univ.filter (fun s : Fin (m + 2) ↦ t.val < s.val) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ by subst heq; exact lt_irrefl _ h, h⟩⟩
    rw [hpre, mul_one, hfilt]
  have hP'_split :
      (∏ s : Fin m, motzkinStepWeight q (P'.height s.castSucc) (P'.step s)) =
      ∏ s ∈ Finset.univ.filter (fun s : Fin m ↦ t.val - 1 ≤ s.val),
        motzkinStepWeight q (P'.height s.castSucc) (P'.step s) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s : Fin m ↦ t.val - 1 ≤ s.val)]
    have hpre : ∏ s ∈ Finset.univ.filter (fun s : Fin m ↦ ¬ t.val - 1 ≤ s.val),
          motzkinStepWeight q (P'.height s.castSucc) (P'.step s) = 1 :=
      Finset.prod_eq_one fun s hs ↦ by
        rw [Finset.mem_filter] at hs
        rw [show P'.step s = .up by
          rw [downReducePath_step]; exact ite_eq_left (not_le.mp hs.2), motzkinStepWeight_up]
    rw [hpre, mul_one]
  rw [hP_split, hP'_split]; congr 1
  refine Finset.prod_bij
    (fun s hs ↦ ⟨s.val - 2, by rw [Finset.mem_filter] at hs; have := s.isLt; omega⟩)
    (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Finset.mem_filter] at hs; dsimp only; omega⟩)
    (fun s₁ h1 s₂ h2 heq ↦ Fin.ext (by
      rw [Finset.mem_filter] at h1 h2
      have := congrArg Fin.val heq; dsimp only at this; omega))
    (fun a ha ↦ have ha' : t.val - 1 ≤ a.val := (Finset.mem_filter.mp ha).2
      ⟨⟨a.val + 2, by have := a.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩)
    ?_
  intro s hs; rw [Finset.mem_filter] at hs; have hs_lt := s.isLt
  dsimp only [P']; rw [downReducePath_step, downReducePath, motzkinPathOfSteps_height]
  dsimp only; simp only [Fin.val_castSucc]
  have hge : t.val - 1 ≤ s.val - 2 := by omega
  rcases eq_or_lt_of_le hge with hteq | hgt
  · simp only [not_lt.mpr hge, ↓reduceIte, hteq.ge]
    rw [show s.castSucc = t.succ from Fin.ext (by simp; omega), ht_succ_h,
      show (⟨s.val - 2 + 2, by omega⟩ : Fin (m + 2)) = s from Fin.ext (by simp; omega), ← hteq]
  · simp only [not_lt.mpr hge, ↓reduceIte, not_le.mpr hgt]
    rw [show (⟨s.val - 2 + 2, by omega⟩ : Fin (m + 3)) = s.castSucc from Fin.ext (by simp; omega),
      show (⟨s.val - 2 + 2, by omega⟩ : Fin (m + 2)) = s from Fin.ext (by simp; omega)]

private lemma emb2_eq_cast_of_ge {m : ℕ} {t : Fin (m + 2)} {j' : Fin (m + 1)}
    (hj : j'.val < t.val) {a : Fin m} (ha : t.val - 1 ≤ a.val) :
    t.succAbove (j'.succAbove a) = ⟨a.val + 2, by have := a.isLt; omega⟩ := by
  have h1 : j'.succAbove a = a.succ :=
    Fin.succAbove_of_le_castSucc _ _ (show j' ≤ a.castSucc from by change j'.val ≤ a.val; omega)
  have h2 : t ≤ a.succ.castSucc := by change t.val ≤ a.val + 1; omega
  rw [h1, Fin.succAbove_of_le_castSucc _ _ h2]; rfl

private lemma emb2_lt_of_lt {m : ℕ} {t : Fin (m + 2)} {j' : Fin (m + 1)} {a : Fin m}
    (ha : a.val < t.val - 1) : t.succAbove (j'.succAbove a) < t := by
  by_cases ha' : a.castSucc < j'
  · rw [Fin.succAbove_of_castSucc_lt _ _ ha', Fin.succAbove_of_castSucc_lt _ _
      (show a.castSucc.castSucc < t from by change a.val < t.val; omega)]
    change a.val < t.val; omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp ha'), Fin.succAbove_of_castSucc_lt _ _
      (show a.succ.castSucc < t from by change a.val + 1 < t.val; omega)]
    change a.val + 1 < t.val; omega

private lemma sum_bianePath_down_case {R : Type*} [CommSemiring R] (q : R) {m : ℕ}
    (P : MotzkinPath (m + 2)) (t : Fin (m + 2)) (ht_pos : 0 < t.val)
    (ht_up : ∀ s : Fin (m + 2), s < t → P.step s = .up)
    (ht_step : P.step t = .down) (ht_height : P.height t.castSucc = t.val)
    (ihP : ∀ P' : MotzkinPath m,
      ∑ δ' ∈ (involutionSet m).filter (fun δ' ↦ bianePath δ' = P'), q ^ invWeight δ' =
        motzkinWeight q P') :
    ∑ δ ∈ (involutionSet (m + 2)).filter (fun δ ↦ bianePath δ = P), q ^ invWeight δ =
      motzkinWeight q P := by
  have ht_lt : t.val < m + 2 := t.isLt
  let P' := downReducePath P t ht_step ht_height
  have hstep_down : motzkinStepWeight q t.val .down =
      ∑ j : Fin t.val, q ^ (t.val - 1 + j.val) := by
    obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero ht_pos.ne'
    rw [ht', motzkinStepWeight_down_succ, Nat.succ_sub_one, ← Fin.sum_univ_eq_sum_range]
  rw [downReducePath_weight q P t ht_up ht_step ht_height, ← ihP P', hstep_down, Finset.sum_mul]
  simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
  refine Finset.sum_bij'
    (fun δ hδ ↦
      let hdt : δ t < t := (bianeStep_eq_down_iff δ t).mp
        ((bianePath_step (Finset.mem_filter.mp hδ).1 t).symm.trans
          ((Finset.mem_filter.mp hδ).2 ▸ ht_step))
      (⟨(δ t).val, hdt⟩, restrictPair ⟨(δ t).val, Nat.lt_trans hdt ht_lt⟩ t hdt δ))
    (fun p _ ↦ insertPair ⟨p.1.val, Nat.lt_trans p.1.isLt ht_lt⟩ t
      (show (⟨p.1.val, Nat.lt_trans p.1.isLt ht_lt⟩ : Fin (m + 2)) < t from p.1.isLt) p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro δ hδ; rw [Finset.mem_filter] at hδ
    have hdt : δ t < t := by rw [← bianeStep_eq_down_iff, ← bianePath_step hδ.1 t, hδ.2, ht_step]
    set j : Fin (m + 2) := δ t; have hjt : j < t := hdt
    have hdj : δ j = t := (apply_eq_iff_of_mem_involutionSet hδ.1 t j).mp rfl
    have hδ_eq := insertPair_restrictPair hjt rfl hdj
    have hδ' := (insertPair_mem_involutionSet_iff hjt _).mp (hδ_eq ▸ hδ.1)
    rw [Finset.mem_product]; refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨hδ', Combinatorics.MotzkinPath.step_injective (funext fun a ↦ ?_)⟩⟩
    rw [bianePath_step hδ', downReducePath_step]
    set j' : Fin (m + 1) := ⟨j.val, Nat.lt_of_lt_of_le hjt (Nat.le_of_lt_succ t.isLt)⟩
    set x : Fin (m + 2) := t.succAbove (j'.succAbove a)
    have hdx : δ x = t.succAbove (j'.succAbove (restrictPair j t hjt δ a)) := by
      conv_lhs => rw [← hδ_eq, insertPair_apply_emb hjt]
    rw [bianeStep_def]
    simp only [← (Fin.strictMono_succAbove j').lt_iff_lt,
      ← (Fin.strictMono_succAbove t).lt_iff_lt, ← hdx]
    rw [← bianeStep_def, ← bianePath_step hδ.1 x, hδ.2]
    split_ifs with ha
    · exact ht_up x (emb2_lt_of_lt ha)
    · dsimp only [x]
      rw [emb2_eq_cast_of_ge (j' := j') (by change j.val < t.val; exact hjt) (not_lt.mp ha)]
  · rintro ⟨j₀, δ'⟩ hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hp
    set j : Fin (m + 2) := ⟨j₀.val, Nat.lt_trans j₀.isLt ht_lt⟩; have hjt : j < t := j₀.isLt
    have hδ := (insertPair_mem_involutionSet_iff hjt δ').mpr hp.1
    refine Finset.mem_filter.mpr ⟨hδ, Combinatorics.MotzkinPath.step_injective (funext fun x ↦ ?_)⟩
    rw [bianePath_step hδ]; rcases eq_or_ne x t with rfl | hxt
    · rw [(bianeStep_eq_down_iff _ _).mpr (by rw [insertPair_apply_v hjt]; exact hjt), ht_step]
    · rcases eq_or_ne x j with rfl | hxj
      · rw [(bianeStep_eq_up_iff _ _).mpr (by rw [insertPair_apply_u hjt]; exact hjt), ht_up j hjt]
      · obtain ⟨x', hx'⟩ := Fin.exists_succAbove_eq hxt
        set j' : Fin (m + 1) := ⟨j.val, Nat.lt_of_lt_of_le hjt (Nat.le_of_lt_succ t.isLt)⟩
        have hx'j : x' ≠ j' := fun h ↦ hxj (by
          rw [← hx', h, Fin.succAbove_of_castSucc_lt _ _ hjt]; rfl)
        obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hx'j
        rw [show x = t.succAbove (j'.succAbove a) from by rw [ha, hx'], bianeStep_def,
          insertPair_apply_emb hjt]
        simp only [j', (Fin.strictMono_succAbove t).lt_iff_lt,
          (Fin.strictMono_succAbove _).lt_iff_lt]
        rw [← bianeStep_def, ← bianePath_step hp.1 a, hp.2, downReducePath_step]
        split_ifs with ha'
        · exact (ht_up _ (emb2_lt_of_lt ha')).symm
        · rw [emb2_eq_cast_of_ge (j' := j') (by change j.val < t.val; exact hjt) (not_lt.mp ha')]
  · intro δ hδ; rw [Finset.mem_filter] at hδ
    have hdt : δ t < t := by rw [← bianeStep_eq_down_iff, ← bianePath_step hδ.1 t, hδ.2, ht_step]
    exact insertPair_restrictPair hdt rfl (mem_involutionSet_iff.mp hδ.1 t)
  · rintro ⟨j₀, δ'⟩ _; have hjt : (⟨j₀.val, Nat.lt_trans j₀.isLt ht_lt⟩ : Fin (m + 2)) < t :=
      j₀.isLt
    set j : Fin (m + 2) := ⟨j₀.val, Nat.lt_trans j₀.isLt ht_lt⟩
    refine Prod.ext ?_ ?_
    · dsimp only; exact Fin.ext (congrArg (Fin.val : Fin (m + 2) → ℕ) (insertPair_apply_v hjt δ'))
    · dsimp only; apply insertPair_injective hjt
      rw [restrictPair_congr _ hjt
        (Fin.ext (congrArg (Fin.val : Fin (m + 2) → ℕ) (insertPair_apply_v hjt δ')))]
      exact insertPair_restrictPair hjt (insertPair_apply_v hjt δ') (insertPair_apply_u hjt δ')
  · intro δ hδ; rw [Finset.mem_filter] at hδ
    have hdt : δ t < t := by rw [← bianeStep_eq_down_iff, ← bianePath_step hδ.1 t, hδ.2, ht_step]
    set j : Fin (m + 2) := δ t; have hjt : j < t := hdt
    have hdj : δ j = t := mem_involutionSet_iff.mp hδ.1 t
    set δ' := restrictPair j t hjt δ; have hδ_eq := insertPair_restrictPair hjt rfl hdj
    set τ := insertFixed t
      (insertFixed ⟨j.val, Nat.lt_of_lt_of_le hjt (Nat.le_of_lt_succ t.isLt)⟩ δ')
    have hnested : #((twoCycleFinset τ).filter fun p ↦ p.1 < j ∧ t < p.2) = j.val := by
      rw [← Fintype.card_fin j.val, ← Finset.card_univ]
      refine Finset.card_bij (fun p hp ↦ (⟨p.1.val,
          (Finset.mem_filter.mp hp).2.1⟩ : Fin j.val))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ hp₁ _ hp₂ heq ↦ twoCycleFinset_fst_inj τ
          (Finset.mem_filter.mp hp₁).1 (Finset.mem_filter.mp hp₂).1
          (Fin.ext (congrArg (Fin.val : Fin j.val → ℕ) heq)))
        ?_
      intro i _; have hi_lt_j : (⟨i.val, Nat.lt_trans i.isLt (lt_trans hjt ht_lt)⟩ :
          Fin (m + 2)) < j := i.isLt
      let x : Fin (m + 2) := ⟨i.val, Nat.lt_trans i.isLt (lt_trans hjt ht_lt)⟩
      have hx_lt_j : x < j := hi_lt_j
      have hx_lt_t : x < t := lt_trans hx_lt_j hjt
      have hx_lt_dx : x < δ x := by
        rw [← bianeStep_eq_up_iff, ← bianePath_step hδ.1 x, hδ.2, ht_up x hx_lt_t]
      have hdx_ne_t : δ x ≠ t := fun h ↦ by
        have hxj : x = j := δ.injective (h.trans hdj.symm)
        rw [hxj] at hx_lt_j; exact lt_irrefl _ hx_lt_j
      have hτx : τ x = δ x := by
        rw [← hδ_eq, insertPair_apply_of_ne hjt δ' (Fin.ne_of_lt hi_lt_j) (Fin.ne_of_lt hx_lt_t)]
      have ht_lt_dx : t < δ x := by
        rcases lt_or_gt_of_ne hdx_ne_t with hlt | hgt
        · have hup_dx := ht_up (δ x) hlt
          rw [← hδ.2, bianePath_step hδ.1, bianeStep_eq_up_iff,
            mem_involutionSet_iff.mp hδ.1 x] at hup_dx
          exact absurd (lt_trans hx_lt_dx hup_dx) (lt_irrefl _)
        · exact hgt
      exact ⟨(x, δ x), Finset.mem_filter.mpr
        ⟨mem_twoCycleFinset_iff.mpr ⟨hx_lt_dx, hτx⟩, hi_lt_j, ht_lt_dx⟩, Fin.ext rfl⟩
    conv_lhs => rw [← hδ_eq, invWeight_insertPair hjt δ', hnested]
    dsimp only; rw [restrictPair_congr _ hjt (Fin.ext rfl)]
    have hexp : invWeight δ' + arcSpan j t + 2 * j.val = (t.val - 1 + j.val) + invWeight δ' := by
      rw [arcSpan_def]; have : j.val < t.val := hjt; omega
    rw [hexp, pow_add, add_comm]

/-- For every `P : MotzkinPath n` and commutative semiring `R`, the `q`-weight sum over the Biane
fiber `bianePath ⁻¹(P)` equals `motzkinWeight q P`. -/
theorem sum_bianePath_pow_invWeight {R : Type*} [CommSemiring R] (q : R) :
    ∀ {n : ℕ} (P : MotzkinPath n),
      ∑ δ ∈ (involutionSet n).filter (fun δ ↦ bianePath δ = P), q ^ invWeight δ =
        motzkinWeight q P := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P; rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hP : ∀ δ : Equiv.Perm (Fin 0), bianePath δ = P := fun δ ↦
        Combinatorics.MotzkinPath.step_injective (funext fun i ↦ i.elim0)
      have hset : (involutionSet 0).filter (fun δ ↦ bianePath δ = P) = {1} := by
        ext δ; simp [Subsingleton.elim δ 1, hP]
      rw [hset, Finset.sum_singleton, invWeight_one, pow_zero, motzkinWeight_zero]
    · obtain ⟨t₀, ht₀⟩ := exists_step_ne_up hn P
      let S := Finset.univ.filter fun s : Fin n ↦ P.step s ≠ .up
      have hS : S.Nonempty := ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀⟩⟩
      let t := S.min' hS
      have ht_ne : P.step t ≠ .up := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
      have ht_up : ∀ s : Fin n, s < t → P.step s = .up := fun s hst ↦ by
        by_contra hne
        exact absurd hst
          (not_lt.mpr (Finset.min'_le S s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)))
      have ht_height : P.height t.castSucc = t.val :=
        height_eq_of_forall_lt_step_eq_up P t.val t.isLt.le (fun s hs ↦ ht_up s hs)
      cases ht_step : P.step t with
      | up => exact absurd ht_step ht_ne
      | level =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        exact sum_bianePath_level_case q P t ht_up ht_step ht_height (ih m (by omega))
      | down =>
        have ht_pos : 0 < t.val := pos_of_down ht_step ht_height
        obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by have := t.isLt; omega⟩
        subst hm
        exact sum_bianePath_down_case q P t ht_pos ht_up ht_step ht_height (ih m (by omega))

/-- The cardinality of the Biane fiber `bianePath ⁻¹(P)` equals the product of the starting heights
of down steps in `P`. -/
theorem card_bianePath_eq_prod_down_height {n : ℕ} (P : MotzkinPath n) :
    #((involutionSet n).filter fun δ ↦ bianePath δ = P) =
      ∏ t ∈ Finset.univ.filter (fun t : Fin n ↦ P.step t = .down), P.height t.castSucc := by
  have h := sum_bianePath_pow_invWeight (1 : ℕ) P
  simp only [one_pow, Finset.sum_const, smul_eq_mul, mul_one] at h
  exact h.trans (motzkinWeight_one_eq_prod_down_height P)

/-- Motzkin-path expansion of the Gaussian `q`-binomial coefficient over an arbitrary commutative
ring `R`. -/
theorem qBinom_eq_sum_motzkinPath {R : Type*} [CommRing R] (q : R) (n k : ℕ) :
    qBinom q n k =
      ∑ P : MotzkinPath n, (q - 1) ^ downCount P * motzkinWeight q P *
        (if downCount P ≤ k then ((n - 2 * downCount P).choose (k - downCount P) : R) else 0) := by
  rw [qBinom_eq_sum_involution q n k,
    ← Finset.sum_fiberwise_of_maps_to (g := bianePath)
      (t := (Finset.univ : Finset (MotzkinPath n))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hterm :
      (∑ δ ∈ (involutionSet n).filter (fun δ ↦ bianePath δ = P),
        (q - 1) ^ invNumCycles δ * q ^ invWeight δ *
          (if invNumCycles δ ≤ k then
            ((n - 2 * invNumCycles δ).choose (k - invNumCycles δ) : R) else 0)) =
      (q - 1) ^ downCount P *
        (∑ δ ∈ (involutionSet n).filter (fun δ ↦ bianePath δ = P), q ^ invWeight δ) *
        (if downCount P ≤ k then
          ((n - 2 * downCount P).choose (k - downCount P) : R) else 0) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun δ hδ ↦ ?_
    rw [Finset.mem_filter] at hδ; rw [← downCount_bianePath hδ.1, hδ.2]
  rw [hterm, sum_bianePath_pow_invWeight q P]

/-- Motzkin-path expansion of the Galois number `G_q(n)` over an arbitrary commutative ring `R`. -/
theorem galoisNumber_eq_sum_motzkinPath {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    galoisNumber q n =
      ∑ P : MotzkinPath n,
        (q - 1) ^ downCount P * motzkinWeight q P * (2 : R) ^ (n - 2 * downCount P) := by
  rw [galoisNumber_eq_sum_involution q n,
    ← Finset.sum_fiberwise_of_maps_to (g := bianePath)
      (t := (Finset.univ : Finset (MotzkinPath n))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hterm :
      (∑ δ ∈ (involutionSet n).filter (fun δ ↦ bianePath δ = P),
        (q - 1) ^ invNumCycles δ * q ^ invWeight δ * (2 : R) ^ (n - 2 * invNumCycles δ)) =
      (q - 1) ^ downCount P *
        (∑ δ ∈ (involutionSet n).filter (fun δ ↦ bianePath δ = P), q ^ invWeight δ) *
        (2 : R) ^ (n - 2 * downCount P) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun δ hδ ↦ ?_
    rw [Finset.mem_filter] at hδ; rw [← downCount_bianePath hδ.1, hδ.2]
  rw [hterm, sum_bianePath_pow_invWeight q P]

end MotzkinWeightFiber

end Papers.arxiv_2407_06559
