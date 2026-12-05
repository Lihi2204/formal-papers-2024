module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Wästlund, "Billiards, Checkers, and
   Quadratic Reciprocity", arXiv:2401.17135, https://arxiv.org/abs/2401.17135. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17135.BilliardCells
public import Papers.arxiv_2401_17135.DominoParity

import Mathlib.Tactic.Ring

/-!
# Invertibility of Parity Checkers via Arithmetic Billiards and Domino-Tiling Parity

This module formalizes the complete characterization of invertibility of Parity Checkers on an
$(m - 1) \times (n - 1)$ checkerboard, together with its domino-tiling parity corollary and
concrete board witnesses, from Johan Wästlund's paper *Billiards, Checkers, and Quadratic
Reciprocity* (`arXiv:2401.17135v1`) under standard Lean axioms:

1. **Coprime unique solvability**: when $\gcd(m, n) = 1$, splitting the $m \times n$ arithmetic
   billiard path at the unique bounce time `bounceTime` at $(2k, 0)$ yields a strand-consistent
   two-coloring `splitColoring` whose two-colored crossings solve the bottom-row single-pebble
   puzzle `singleBottomPebble m n k`. Light chasing and equal dark/light square counts then imply
   that `pebbleMap m n` is bijective and every puzzle has a unique solution.
2. **Non-coprime nontrivial kernel**: when $\gcd(m, n) > 1$, coloring unit squares by membership
   in the billiard trajectory (`pathColoring`) yields a strand-consistent coloring whose induced
   checker configuration solves the empty puzzle `0` nontrivially (with a checker at $(0, 0)$
   because unit square $(1, 0)$ is never traversed), so no puzzle has a unique solution.
3. **Domino-tiling parity corollary**: combining `bijective_pebbleMap_iff_coprime` with the
   modulo-$2$ Kasteleyn determinant bridge `odd_card_dominoTilings_iff_pebbleMap_bijective` shows
   that an $(m - 1) \times (n - 1)$ rectangle has an odd number of domino tilings if and only if
   $\gcd(m, n) = 1$.

## Main declarations

* `Papers.arxiv_2401_17135.bounceTime`, `Papers.arxiv_2401_17135.bounceTime_mem_Ioo`,
  `Papers.arxiv_2401_17135.billiardPos_bounceTime`,
  `Papers.arxiv_2401_17135.bounceTime_unique`: unique bounce time in `(0, Nat.lcm m n)` at an
  even base point `(2 * k, 0)` when `Nat.Coprime m n`.
* `Papers.arxiv_2401_17135.splitColoring`,
  `Papers.arxiv_2401_17135.isStrandConsistent_splitColoring`,
  `Papers.arxiv_2401_17135.pebbleMap_checkerOfColoring_splitColoring`,
  `Papers.arxiv_2401_17135.isPuzzleSolution_splitColoring`: two-coloring of the coprime billiard
  path split at `(2 * k, 0)` solving `singleBottomPebble m n k`.
* `Papers.arxiv_2401_17135.bijective_pebbleMap_of_coprime`,
  `Papers.arxiv_2401_17135.existsUnique_isPuzzleSolution_of_coprime`: coprime invertibility of
  `pebbleMap m n` and unique solvability of every pebble puzzle.
* `Papers.arxiv_2401_17135.pathColoring`,
  `Papers.arxiv_2401_17135.isStrandConsistent_pathColoring`,
  `Papers.arxiv_2401_17135.pebbleMap_checkerOfColoring_pathColoring`,
  `Papers.arxiv_2401_17135.not_stepCell_one_zero_of_not_coprime`,
  `Papers.arxiv_2401_17135.exists_nontrivial_empty_puzzle_solution_of_not_coprime`,
  `Papers.arxiv_2401_17135.not_existsUnique_isPuzzleSolution_of_not_coprime`,
  `Papers.arxiv_2401_17135.not_bijective_pebbleMap_of_not_coprime`: non-coprime nontrivial
  solutions to the empty puzzle and non-uniqueness for all puzzles.
* `Papers.arxiv_2401_17135.bijective_pebbleMap_iff_coprime`,
  `Papers.arxiv_2401_17135.existsUnique_isPuzzleSolution_iff_coprime`,
  `Papers.arxiv_2401_17135.odd_card_dominoTilings_iff_coprime`: full coprimality equivalences
  for `pebbleMap` invertibility and oddness of rectangular domino-tiling counts.
* `Papers.arxiv_2401_17135.checkerFiveSeven`, `Papers.arxiv_2401_17135.checkerSixNine`:
  concrete checker witnesses on the $4 \times 6$ coprime board and $5 \times 8$ non-coprime board.

## Source correspondence

* `main.tex` (`arXiv:2401.17135v1`): Section 1 ($4 \times 6$ board example), Section 5,
  Proposition 9, Proposition 10, and the unnumbered Remark on Kasteleyn determinants and
  domino-tiling parity.
-/

public section

namespace Papers.arxiv_2401_17135

private lemma pathPredColoring_stepCell {m n t : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ht : t < Nat.lcm m n) (P : ℕ → Prop) [DecidablePred P] :
    pathPredColoring hm hn P (stepCell hm hn t) = if P t then 1 else 0 := by
  rw [pathPredColoring_apply]
  refine if_congr ⟨?_, fun hPt ↦ ⟨t, ht, hPt, rfl⟩⟩ rfl rfl
  rintro ⟨t', ht', hPt', hcell⟩
  have heq : t' = t :=
    injOn_stepCell hm hn (Finset.mem_range.mpr ht') (Finset.mem_range.mpr ht) hcell
  exact heq ▸ hPt'

/-! ### 1. Coprime Single-Pebble Two-Coloring and Unique Solvability -/

/-- Unique billiard time in `(0, Nat.lcm m n)` at which the `m × n` trajectory bounces at the even
base point `(2 * k, 0)` when `m` and `n` are coprime (`1 ≤ k`, `2 * k < n`). -/
noncomputable def bounceTime {m n k : ℕ} (hcop : Nat.Coprime m n) (hk : 1 ≤ k)
    (hkn : 2 * k < n) : ℕ :=
  Classical.choose
    (exists_bottom_bounce_of_coprime hcop (by omega : 0 < 2 * k) hkn ⟨k, by omega⟩)

/-- `bounceTime` lies strictly between `0` and `Nat.lcm m n`. -/
lemma bounceTime_mem_Ioo {m n k : ℕ} (hcop : Nat.Coprime m n) (hk : 1 ≤ k) (hkn : 2 * k < n) :
    bounceTime hcop hk hkn ∈ Finset.Ioo 0 (Nat.lcm m n) :=
  (Classical.choose_spec
    (exists_bottom_bounce_of_coprime hcop (by omega : 0 < 2 * k) hkn ⟨k, by omega⟩)).1.1

/-- At `bounceTime`, the `m × n` billiard sits at `(2 * k, 0)`. -/
lemma billiardPos_bounceTime {m n k : ℕ} (hcop : Nat.Coprime m n) (hk : 1 ≤ k)
    (hkn : 2 * k < n) :
    billiardPos m n (bounceTime hcop hk hkn) = (2 * k, 0) :=
  (Classical.choose_spec
    (exists_bottom_bounce_of_coprime hcop (by omega : 0 < 2 * k) hkn ⟨k, by omega⟩)).1.2

/-- Any time `t ∈ Finset.Ioo 0 (Nat.lcm m n)` visiting `(2 * k, 0)` equals `bounceTime`. -/
lemma bounceTime_unique {m n k t : ℕ} (hcop : Nat.Coprime m n) (hk : 1 ≤ k) (hkn : 2 * k < n)
    (ht : t ∈ Finset.Ioo 0 (Nat.lcm m n)) (hpos : billiardPos m n t = (2 * k, 0)) :
    t = bounceTime hcop hk hkn :=
  (Classical.choose_spec
    (exists_bottom_bounce_of_coprime hcop (by omega : 0 < 2 * k) hkn ⟨k, by omega⟩)).2
    t ⟨ht, hpos⟩

/-- Two-coloring of the unit squares of the `m × n` billiard rectangle assigning `1` to squares
traversed before `bounceTime hcop hk hkn` and `0` thereafter. -/
noncomputable def splitColoring {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (hk : 1 ≤ k) (hkn : 2 * k < n) : Fin m × Fin n → ZMod 2 :=
  pathPredColoring hm hn (fun t ↦ t < bounceTime hcop hk hkn)

/-- Definitional unfolding of `splitColoring` in terms of `pathPredColoring`. -/
lemma splitColoring_def {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (hk : 1 ≤ k) (hkn : 2 * k < n) :
    splitColoring hm hn hcop hk hkn =
      pathPredColoring hm hn (fun t ↦ t < bounceTime hcop hk hkn) := by rfl

/-- Evaluation of `splitColoring` at a unit square `cell`. -/
@[simp, grind =]
lemma splitColoring_apply {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (hk : 1 ≤ k) (hkn : 2 * k < n) (cell : Fin m × Fin n) :
    splitColoring hm hn hcop hk hkn cell =
      if ∃ t < Nat.lcm m n, t < bounceTime hcop hk hkn ∧ stepCell hm hn t = cell then 1
      else 0 := by
  rw [splitColoring_def, pathPredColoring_apply]

/-- `splitColoring` is strand-consistent across every interior dark-square lattice crossing. -/
theorem isStrandConsistent_splitColoring {m n k : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) (hk : 1 ≤ k) (hkn : 2 * k < n) :
    IsStrandConsistent m n (splitColoring hm hn hcop hk hkn) := by
  rw [splitColoring_def]
  refine isStrandConsistent_pathPredColoring hm hn (fun t ↦ t < bounceTime hcop hk hkn) ?_
  intro s hs x y _ _ hy0 _ hpos
  rw [Finset.mem_Ioo] at hs
  have hne : s ≠ bounceTime hcop hk hkn := by
    intro heq
    rw [heq, billiardPos_bounceTime hcop hk hkn] at hpos
    have hy : 0 = y := congrArg Prod.snd hpos
    omega
  omega

/-- Placing checkers at the two-colored crossings of `splitColoring` solves the single-pebble
bottom-row puzzle `singleBottomPebble m n k`. -/
theorem pebbleMap_checkerOfColoring_splitColoring {m n k : ℕ} (hm : 1 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) (hk : 1 ≤ k) (hkn : 2 * k < n) :
    pebbleMap m n (checkerOfColoring (splitColoring (by omega : 0 < m) hn hcop hk hkn)) =
      singleBottomPebble m n k := by
  have hm0 : 0 < m := by omega
  set t₀ := bounceTime hcop hk hkn
  have ht₀_mem : t₀ ∈ Finset.Ioo 0 (Nat.lcm m n) := bounceTime_mem_Ioo hcop hk hkn
  rw [Finset.mem_Ioo] at ht₀_mem
  have ht₀_pos : billiardPos m n t₀ = (2 * k, 0) := billiardPos_bounceTime hcop hk hkn
  ext u
  rw [pebbleMap_checkerOfColoring _ (isStrandConsistent_splitColoring hm0 hn hcop hk hkn) u,
    singleBottomPebble_apply]
  have hrlt : (u.1.1 : ℕ) < m - 1 := u.1.1.isLt
  have hclt : (u.1.2 : ℕ) < n - 1 := u.1.2.isLt
  have hpar := u.add_mod_two
  have htop :
      (if (u.1.1 : ℕ) + 2 = m then
        splitColoring hm0 hn hcop hk hkn (⟨m - 1, by omega⟩, ⟨u.1.2, by omega⟩) +
          splitColoring hm0 hn hcop hk hkn (⟨m - 1, by omega⟩, ⟨(u.1.2 : ℕ) + 1, by omega⟩)
      else 0) = 0 := by
    split_ifs with h
    · rw [splitColoring_def]
      refine pathPredColoring_top_jump_eq_zero hm0 hn (by omega) (by omega)
        (fun t ↦ t < t₀) fun s hs hpos ↦ ?_
      rw [Finset.mem_Ioo] at hs
      have hne : s ≠ t₀ := by
        intro heq
        rw [heq, ht₀_pos] at hpos
        have hm_zero : 0 = m := congrArg Prod.snd hpos
        omega
      omega
    · rfl
  have hleft :
      (if (u.1.2 : ℕ) = 0 then
        splitColoring hm0 hn hcop hk hkn (⟨u.1.1, by omega⟩, ⟨0, hn⟩) +
          splitColoring hm0 hn hcop hk hkn (⟨(u.1.1 : ℕ) + 1, by omega⟩, ⟨0, hn⟩)
      else 0) = 0 := by
    split_ifs with h
    · rw [splitColoring_def]
      refine pathPredColoring_left_jump_eq_zero hm0 hn (by omega) (by omega)
        (fun t ↦ t < t₀) fun s hs hpos ↦ ?_
      rw [Finset.mem_Ioo] at hs
      have hne : s ≠ t₀ := by
        intro heq
        rw [heq, ht₀_pos] at hpos
        have hk_zero : 2 * k = 0 := congrArg Prod.fst hpos
        omega
      omega
    · rfl
  have hright :
      (if (u.1.2 : ℕ) + 2 = n then
        splitColoring hm0 hn hcop hk hkn (⟨u.1.1, by omega⟩, ⟨n - 1, by omega⟩) +
          splitColoring hm0 hn hcop hk hkn (⟨(u.1.1 : ℕ) + 1, by omega⟩, ⟨n - 1, by omega⟩)
      else 0) = 0 := by
    split_ifs with h
    · rw [splitColoring_def]
      refine pathPredColoring_right_jump_eq_zero hm0 hn (by omega) (by omega)
        (fun t ↦ t < t₀) fun s hs hpos ↦ ?_
      rw [Finset.mem_Ioo] at hs
      have hne : s ≠ t₀ := by
        intro heq
        rw [heq, ht₀_pos] at hpos
        have hn_eq : 2 * k = n := congrArg Prod.fst hpos
        omega
      omega
    · rfl
  rw [htop, hleft, hright, add_zero, add_zero, add_zero]
  by_cases hr0 : (u.1.1 : ℕ) = 0
  · by_cases hc_eq : (u.1.2 : ℕ) = 2 * k - 1
    · simp only [hr0, hc_eq, and_self, ↓reduceIte, splitColoring_def]
      set c := 2 * k - 1
      have hc1 : c + 1 = 2 * k := by omega
      have hpos_c : billiardPos m n t₀ = (c + 1, 0) := by rw [hc1]; exact ht₀_pos
      obtain ⟨hstep_pred, hstep_cur⟩ := stepCell_at_bottom hm0 hn ht₀_mem.1 (by omega) hpos_c
      have hpred_val :=
        pathPredColoring_stepCell hm0 hn (t := t₀ - 1) (by omega) (fun t ↦ t < t₀)
      have hcur_val :=
        pathPredColoring_stepCell hm0 hn (t := t₀) ht₀_mem.2 (fun t ↦ t < t₀)
      have hlt_pred : t₀ - 1 < t₀ := by omega
      have hnlt_cur : ¬ t₀ < t₀ := lt_irrefl t₀
      simp only [hlt_pred, hnlt_cur, ↓reduceIte] at hpred_val hcur_val
      by_cases hdir : billiardDir n t₀ = 1
      · simp only [hdir, ↓reduceIte] at hstep_pred hstep_cur
        rw [← hstep_pred, ← hstep_cur, hpred_val, hcur_val, add_zero]
      · simp only [hdir, ↓reduceIte] at hstep_pred hstep_cur
        rw [← hstep_cur, ← hstep_pred, hcur_val, hpred_val, zero_add]
    · simp only [hr0, hc_eq, and_false, ↓reduceIte, splitColoring_def]
      refine pathPredColoring_bottom_jump_eq_zero hm0 hn (by omega) (by omega)
        (fun t ↦ t < t₀) fun s hs hpos ↦ ?_
      rw [Finset.mem_Ioo] at hs
      have hne : s ≠ t₀ := by
        intro heq
        rw [heq, ht₀_pos] at hpos
        have hx : 2 * k = (u.1.2 : ℕ) + 1 := congrArg Prod.fst hpos
        omega
      omega
  · simp [hr0]

/-- `checkerOfColoring (splitColoring ...)` is a valid puzzle solution for
`singleBottomPebble m n k`. -/
theorem isPuzzleSolution_splitColoring {m n k : ℕ} (hm : 1 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) (hk : 1 ≤ k) (hkn : 2 * k < n) :
    IsPuzzleSolution m n (singleBottomPebble m n k)
      (checkerOfColoring (splitColoring (by omega : 0 < m) hn hcop hk hkn)) :=
  pebbleMap_checkerOfColoring_splitColoring hm hn hcop hk hkn

/-- When `m` and `n` are positive and coprime, `pebbleMap m n` is bijective on the
`(m - 1) × (n - 1)` checkerboard. -/
theorem bijective_pebbleMap_of_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) :
    Function.Bijective (pebbleMap m n) := by
  rw [pebbleMap_bijective_iff_surjective (even_sub_one_of_coprime hcop)]
  rcases eq_or_lt_of_le (show 1 ≤ m by omega) with rfl | hm1
  · intro p
    refine ⟨0, ?_⟩
    ext u
    exact Fin.elim0 u.1.1
  · refine pebbleMap_surjective_of_singleBottomPebble m n fun k hk hkn ↦ ?_
    exact ⟨checkerOfColoring (splitColoring hm hn hcop hk hkn),
      pebbleMap_checkerOfColoring_splitColoring hm1 hn hcop hk hkn⟩

/-- For positive coprime integers `m` and `n`, every pebble puzzle on an `(m - 1) × (n - 1)`
checkerboard has a unique solution. -/
theorem existsUnique_isPuzzleSolution_of_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) (p : PebblePuzzle m n) :
    ∃! c : CheckerConfig m n, IsPuzzleSolution m n p c := by
  simpa only [isPuzzleSolution_iff] using (bijective_pebbleMap_of_coprime hm hn hcop).existsUnique p

/-! ### 2. Non-Coprime Path Coloring and Nontrivial Empty-Puzzle Solutions -/

/-- Coloring of `Fin m × Fin n` assigning `1` to unit squares traversed by the billiard path
before the first corner hit at `Nat.lcm m n`, and `0` to untraversed unit squares. -/
def pathColoring {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : Fin m × Fin n → ZMod 2 :=
  pathPredColoring hm hn (fun _ ↦ True)

/-- Definitional unfolding of `pathColoring` in terms of `pathPredColoring`. -/
lemma pathColoring_def {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    pathColoring hm hn = pathPredColoring hm hn (fun _ ↦ True) := by rfl

/-- Evaluation of `pathColoring` at a unit square `cell`. -/
@[simp, grind =]
lemma pathColoring_apply {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (cell : Fin m × Fin n) :
    pathColoring hm hn cell =
      if ∃ t < Nat.lcm m n, stepCell hm hn t = cell then 1 else 0 := by
  simp [pathColoring_def]

/-- `pathColoring` is strand-consistent across every interior dark-square lattice crossing. -/
theorem isStrandConsistent_pathColoring {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    IsStrandConsistent m n (pathColoring hm hn) := by
  rw [pathColoring_def]
  exact isStrandConsistent_pathPredColoring hm hn (fun _ ↦ True) (by intros; rfl)

/-- Placing checkers at the two-colored crossings of `pathColoring` yields a solution to the
empty pebble puzzle `0`. -/
theorem pebbleMap_checkerOfColoring_pathColoring {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    pebbleMap m n (checkerOfColoring (pathColoring hm hn)) = 0 := by
  ext u
  rw [Pi.zero_apply, pebbleMap_checkerOfColoring _ (isStrandConsistent_pathColoring hm hn) u]
  have hpar := u.add_mod_two
  have hclt : (u.1.2 : ℕ) < n - 1 := u.1.2.isLt
  have hrlt : (u.1.1 : ℕ) < m - 1 := u.1.1.isLt
  have hbot :
      (if (u.1.1 : ℕ) = 0 then
        pathColoring hm hn (⟨0, hm⟩, ⟨u.1.2, by omega⟩) +
          pathColoring hm hn (⟨0, hm⟩, ⟨(u.1.2 : ℕ) + 1, by omega⟩)
      else 0) = 0 := by
    split_ifs with h
    · rw [pathColoring_def]
      exact pathPredColoring_bottom_jump_eq_zero hm hn (by omega) (by omega)
        (fun _ ↦ True) (by intros; rfl)
    · rfl
  have htop :
      (if (u.1.1 : ℕ) + 2 = m then
        pathColoring hm hn (⟨m - 1, by omega⟩, ⟨u.1.2, by omega⟩) +
          pathColoring hm hn (⟨m - 1, by omega⟩, ⟨(u.1.2 : ℕ) + 1, by omega⟩)
      else 0) = 0 := by
    split_ifs with h
    · rw [pathColoring_def]
      exact pathPredColoring_top_jump_eq_zero hm hn (by omega) (by omega)
        (fun _ ↦ True) (by intros; rfl)
    · rfl
  have hleft :
      (if (u.1.2 : ℕ) = 0 then
        pathColoring hm hn (⟨u.1.1, by omega⟩, ⟨0, hn⟩) +
          pathColoring hm hn (⟨(u.1.1 : ℕ) + 1, by omega⟩, ⟨0, hn⟩)
      else 0) = 0 := by
    split_ifs with h
    · rw [pathColoring_def]
      exact pathPredColoring_left_jump_eq_zero hm hn (by omega) (by omega)
        (fun _ ↦ True) (by intros; rfl)
    · rfl
  have hright :
      (if (u.1.2 : ℕ) + 2 = n then
        pathColoring hm hn (⟨u.1.1, by omega⟩, ⟨n - 1, by omega⟩) +
          pathColoring hm hn (⟨(u.1.1 : ℕ) + 1, by omega⟩, ⟨n - 1, by omega⟩)
      else 0) = 0 := by
    split_ifs with h
    · rw [pathColoring_def]
      exact pathPredColoring_right_jump_eq_zero hm hn (by omega) (by omega)
        (fun _ ↦ True) (by intros; rfl)
    · rfl
  rw [hbot, htop, hleft, hright]
  simp

/-- When `m` and `n` share a common factor (`¬ Nat.Coprime m n`), the billiard trajectory never
traverses unit square `(1, 0)`. -/
lemma not_stepCell_one_zero_of_not_coprime {m n : ℕ} (hm : 1 < m) (hn : 0 < n)
    (hncop : ¬ Nat.Coprime m n) (t : ℕ) :
    stepCell (by omega : 0 < m) hn t ≠ (⟨1, hm⟩, ⟨0, hn⟩) := by
  have hm0 : 0 < m := by omega
  intro hcell
  set g := Nat.gcd m n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n hm0
  have hg_ne_one : g ≠ 1 := hncop
  have hg2 : 2 ≤ g := by omega
  obtain ⟨p, hp⟩ := Nat.gcd_dvd_left m n
  obtain ⟨q, hq⟩ := Nat.gcd_dvd_right m n
  have hp_pos : 1 ≤ p := by
    rcases eq_or_lt_of_le (Nat.zero_le p) with rfl | hpos
    · simp at hp; omega
    · omega
  have hq_pos : 1 ≤ q := by
    rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hpos
    · simp at hq; omega
    · omega
  have h2gm : 2 * g ∣ 2 * m := ⟨p, by rw [hp]; ring⟩
  have h2gn : 2 * g ∣ 2 * n := ⟨q, by rw [hq]; ring⟩
  have hrm : min (billiardCoord m t) (billiardCoord m (t + 1)) = 1 := by
    simpa [stepCell_fst_val] using congrArg (fun x ↦ (x.1 : ℕ)) hcell
  have hcn : min (billiardCoord n t) (billiardCoord n (t + 1)) = 0 := by
    simpa [stepCell_snd_val] using congrArg (fun x ↦ (x.2 : ℕ)) hcell
  have hpar := stepCell_add_mod_two hm0 hn t
  rw [hcell] at hpar
  simp only [Nat.add_zero] at hpar
  have hmod_m := mod_two_mul_eq_of_min_dir (a := t) hm0
  have hmod_n := mod_two_mul_eq_of_min_dir (a := t) hn
  rw [hrm] at hmod_m
  rw [hcn] at hmod_n
  have ht_m : t % (2 * g) = t % (2 * m) % (2 * g) := (Nat.mod_mod_of_dvd t h2gm).symm
  have ht_n : t % (2 * g) = t % (2 * n) % (2 * g) := (Nat.mod_mod_of_dvd t h2gn).symm
  rcases billiardDir_eq_one_or_neg_one m t with hdm | hdm <;>
    rcases billiardDir_eq_one_or_neg_one n t with hdn | hdn
  · simp [hdm, hdn] at hpar
  · have hdn_ne : billiardDir n t ≠ 1 := by omega
    simp only [hdm, hdn_ne, ↓reduceIte, Nat.sub_zero] at hmod_m hmod_n
    rw [hmod_m, Nat.mod_eq_of_lt (show 1 < 2 * g by omega)] at ht_m
    have hsplit_n : 2 * n - 1 = (2 * g - 1) + (q - 1) * (2 * g) := by
      have hn_ge : 2 ≤ n := by nlinarith
      zify [show 1 ≤ 2 * n by omega, show 1 ≤ 2 * g by omega, hq_pos]
      rw [hq]
      push_cast
      ring
    rw [hmod_n, hsplit_n, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (show 2 * g - 1 < 2 * g by omega)] at ht_n
    omega
  · have hdm_ne : billiardDir m t ≠ 1 := by omega
    simp only [hdm_ne, hdn, ↓reduceIte] at hmod_m hmod_n
    rw [hmod_n, Nat.zero_mod] at ht_n
    have hsplit_m : 2 * m - 1 - 1 = (2 * g - 2) + (p - 1) * (2 * g) := by
      zify [show 2 ≤ 2 * m by omega, show 2 ≤ 2 * g by omega, hp_pos]
      have hsub : ((2 * m - 1 - 1 : ℕ) : ℤ) = (2 * m : ℕ) - 2 := by omega
      rw [hsub, Nat.cast_mul, hp]
      push_cast
      ring
    rw [hmod_m, hsplit_m, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (show 2 * g - 2 < 2 * g by omega)] at ht_m
    omega
  · simp [hdm, hdn] at hpar

/-- When positive integers `m` and `n` have a common factor (`¬ Nat.Coprime m n`), the empty pebble
puzzle on the `(m - 1) × (n - 1)` checkerboard admits a nontrivial solution. -/
theorem exists_nontrivial_empty_puzzle_solution_of_not_coprime {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) (hncop : ¬ Nat.Coprime m n) :
    ∃ c : CheckerConfig m n, c ≠ 0 ∧ IsPuzzleSolution m n 0 c := by
  have hg_pos : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
  have hg_ne_one : Nat.gcd m n ≠ 1 := hncop
  have hm_ge : 2 ≤ m :=
    le_trans (by omega : 2 ≤ Nat.gcd m n) (Nat.le_of_dvd hm (Nat.gcd_dvd_left m n))
  have hn_ge : 2 ≤ n :=
    le_trans (by omega : 2 ≤ Nat.gcd m n) (Nat.le_of_dvd hn (Nat.gcd_dvd_right m n))
  refine ⟨checkerOfColoring (pathColoring hm hn), ?_,
    pebbleMap_checkerOfColoring_pathColoring hm hn⟩
  intro hzero
  let d₀ : DarkSquare m n := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), rfl⟩
  have hd₀ : checkerOfColoring (pathColoring hm hn) d₀ = 0 := congrFun hzero d₀
  rw [checkerOfColoring_apply] at hd₀
  have hcell0 : stepCell hm hn 0 = (⟨0, hm⟩, ⟨0, hn⟩) := by
    ext <;> simp
  have hlcm_pos : 0 < Nat.lcm m n := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hm.ne' hn.ne')
  have hcol0 : pathColoring hm hn (⟨0, hm⟩, ⟨0, hn⟩) = 1 := by
    rw [pathColoring_apply, ite_eq_left_iff.mpr]
    intro hne
    exact False.elim (hne ⟨0, hlcm_pos, hcell0⟩)
  have hcol1 : pathColoring hm hn (⟨1, by omega⟩, ⟨0, hn⟩) = 0 := by
    rw [pathColoring_apply, ite_eq_right_iff.mpr]
    rintro ⟨t, _, ht⟩
    exact False.elim (not_stepCell_one_zero_of_not_coprime (by omega) hn hncop t ht)
  have hf0 : (⟨d₀.1.1, by have := d₀.1.1.isLt; omega⟩ : Fin m) = ⟨0, hm⟩ := rfl
  have hf1 : (⟨(d₀.1.1 : ℕ) + 1, by have := d₀.1.1.isLt; omega⟩ : Fin m) = ⟨1, by omega⟩ := rfl
  have hc0 : (⟨d₀.1.2, by have := d₀.1.2.isLt; omega⟩ : Fin n) = ⟨0, hn⟩ := rfl
  rw [hf0, hf1, hc0, hcol0, hcol1, add_zero] at hd₀
  exact one_ne_zero hd₀

/-- When positive integers `m` and `n` have a common factor (`¬ Nat.Coprime m n`), no pebble puzzle
on the `(m - 1) × (n - 1)` checkerboard has a unique solution. -/
theorem not_existsUnique_isPuzzleSolution_of_not_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hncop : ¬ Nat.Coprime m n) (p : PebblePuzzle m n) :
    ¬ ∃! c : CheckerConfig m n, IsPuzzleSolution m n p c := by
  rintro ⟨c₁, hc₁, huniq⟩
  obtain ⟨c₀, hc₀_ne, hc₀⟩ := exists_nontrivial_empty_puzzle_solution_of_not_coprime hm hn hncop
  have hsum : IsPuzzleSolution m n p (c₁ + c₀) := by
    rw [isPuzzleSolution_iff, map_add, hc₁, hc₀, add_zero]
  have heq : c₁ + c₀ = c₁ := huniq (c₁ + c₀) hsum
  exact hc₀_ne (add_eq_left.mp heq)

/-- When positive integers `m` and `n` have a common factor (`¬ Nat.Coprime m n`), `pebbleMap m n`
is not bijective. -/
theorem not_bijective_pebbleMap_of_not_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hncop : ¬ Nat.Coprime m n) :
    ¬ Function.Bijective (pebbleMap m n) := by
  intro hbij
  exact not_existsUnique_isPuzzleSolution_of_not_coprime hm hn hncop 0
    (by simpa only [isPuzzleSolution_iff] using hbij.existsUnique 0)

/-! ### 3. Coprimality Equivalence and Domino-Tiling Parity Corollary -/

/-- For positive integers `m` and `n`, the Parity Checkers linear map `pebbleMap m n` on the
`(m - 1) × (n - 1)` checkerboard is bijective if and only if `Nat.Coprime m n`. -/
theorem bijective_pebbleMap_iff_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Function.Bijective (pebbleMap m n) ↔ Nat.Coprime m n := by
  refine ⟨fun hbij ↦ ?_, bijective_pebbleMap_of_coprime hm hn⟩
  by_contra hncop
  exact not_bijective_pebbleMap_of_not_coprime hm hn hncop hbij

/-- For positive integers `m` and `n`, every pebble puzzle on the `(m - 1) × (n - 1)` checkerboard
has a unique solution if and only if `Nat.Coprime m n`. -/
theorem existsUnique_isPuzzleSolution_iff_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (∀ p : PebblePuzzle m n, ∃! c : CheckerConfig m n, IsPuzzleSolution m n p c) ↔
      Nat.Coprime m n := by
  refine ⟨fun hall ↦ ?_, fun hcop p ↦ existsUnique_isPuzzleSolution_of_coprime hm hn hcop p⟩
  by_contra hncop
  exact not_existsUnique_isPuzzleSolution_of_not_coprime hm hn hncop 0 (hall 0)

/-- **Domino-Tiling Parity Corollary**: for positive integers `m` and `n`, the number of domino
tilings of an `(m - 1) × (n - 1)` rectangle is odd if and only if `Nat.Coprime m n`. -/
theorem odd_card_dominoTilings_iff_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Odd (Finpartition.dominoTilings (Combinatorics.Grid.rectBoard (m - 1) (n - 1))).card ↔
      Nat.Coprime m n :=
  (odd_card_dominoTilings_iff_pebbleMap_bijective m n).trans
    (bijective_pebbleMap_iff_coprime hm hn)

/-! ### 4. Concrete Checkerboard Witnesses -/

/-- Explicit $7$-checker solution on the $4 \times 6$ checkerboard (`m = 5`, `n = 7`) solving the
bottom-row puzzle `bottomRowPuzzle 5 7`. -/
def checkerFiveSeven : CheckerConfig 5 7 :=
  fun d ↦
    if ((d.1.1 : ℕ), (d.1.2 : ℕ)) ∈
        ({(2, 0), (1, 1), (3, 1), (2, 2), (0, 4), (2, 4), (3, 5)} : Finset (ℕ × ℕ)) then
      1
    else 0

/-- Definitional unfolding of `checkerFiveSeven`. -/
lemma checkerFiveSeven_def :
    checkerFiveSeven = fun d : DarkSquare 5 7 ↦
      if ((d.1.1 : ℕ), (d.1.2 : ℕ)) ∈
          ({(2, 0), (1, 1), (3, 1), (2, 2), (0, 4), (2, 4), (3, 5)} : Finset (ℕ × ℕ)) then
        1
      else 0 := by rfl

/-- Evaluation of `checkerFiveSeven` at a dark square. -/
@[simp, grind =]
lemma checkerFiveSeven_apply (d : DarkSquare 5 7) :
    checkerFiveSeven d =
      if ((d.1.1 : ℕ), (d.1.2 : ℕ)) ∈
          ({(2, 0), (1, 1), (3, 1), (2, 2), (0, 4), (2, 4), (3, 5)} : Finset (ℕ × ℕ)) then
        1
      else 0 := by rfl

/-- `checkerFiveSeven` solves `bottomRowPuzzle 5 7` on the $4 \times 6$ checkerboard. -/
theorem isPuzzleSolution_checkerFiveSeven :
    IsPuzzleSolution 5 7 (bottomRowPuzzle 5 7) checkerFiveSeven := by
  rw [isPuzzleSolution_iff]
  decide

/-- `checkerFiveSeven` is the unique checker configuration solving `bottomRowPuzzle 5 7`. -/
theorem isPuzzleSolution_five_seven_iff (c : CheckerConfig 5 7) :
    IsPuzzleSolution 5 7 (bottomRowPuzzle 5 7) c ↔ c = checkerFiveSeven := by
  refine ⟨fun hc ↦ ?_, fun h ↦ h ▸ isPuzzleSolution_checkerFiveSeven⟩
  exact (existsUnique_isPuzzleSolution_of_coprime (by decide : 0 < 5) (by decide : 0 < 7)
    (by decide) (bottomRowPuzzle 5 7)).unique hc isPuzzleSolution_checkerFiveSeven

/-- `checkerFiveSeven` places exactly $7$ checkers on the $4 \times 6$ checkerboard. -/
theorem checkerCount_checkerFiveSeven : checkerCount checkerFiveSeven = 7 := by
  decide

/-- Explicit $12$-checker nontrivial solution on the non-coprime $5 \times 8$ checkerboard
(`m = 6`, `n = 9`) solving the empty pebble puzzle `0`. -/
def checkerSixNine : CheckerConfig 6 9 :=
  fun d ↦
    if ((d.1.1 : ℕ), (d.1.2 : ℕ)) ∈
        ({(0, 0), (1, 1), (3, 3), (4, 4), (4, 6), (3, 7), (1, 7), (0, 6), (0, 4), (1, 3),
          (3, 1), (4, 0)} : Finset (ℕ × ℕ)) then
      1
    else 0

/-- Definitional unfolding of `checkerSixNine`. -/
lemma checkerSixNine_def :
    checkerSixNine = fun d : DarkSquare 6 9 ↦
      if ((d.1.1 : ℕ), (d.1.2 : ℕ)) ∈
          ({(0, 0), (1, 1), (3, 3), (4, 4), (4, 6), (3, 7), (1, 7), (0, 6), (0, 4), (1, 3),
            (3, 1), (4, 0)} : Finset (ℕ × ℕ)) then
        1
      else 0 := by rfl

/-- Evaluation of `checkerSixNine` at a dark square. -/
@[simp, grind =]
lemma checkerSixNine_apply (d : DarkSquare 6 9) :
    checkerSixNine d =
      if ((d.1.1 : ℕ), (d.1.2 : ℕ)) ∈
          ({(0, 0), (1, 1), (3, 3), (4, 4), (4, 6), (3, 7), (1, 7), (0, 6), (0, 4), (1, 3),
            (3, 1), (4, 0)} : Finset (ℕ × ℕ)) then
        1
      else 0 := by rfl

/-- `checkerSixNine` agrees with the billiard-path two-coloring configuration
`checkerOfColoring (pathColoring ...)` on the $5 \times 8$ checkerboard. -/
theorem checkerOfColoring_pathColoring_six_nine :
    checkerOfColoring (pathColoring (by decide : 0 < 6) (by decide : 0 < 9)) = checkerSixNine := by
  ext d
  simp only [checkerOfColoring_apply, pathColoring_apply, stepCell_def, checkerSixNine_apply]
  revert d
  decide

/-- `checkerSixNine` solves the empty pebble puzzle `0` on the $5 \times 8$ checkerboard. -/
theorem isPuzzleSolution_checkerSixNine : IsPuzzleSolution 6 9 0 checkerSixNine := by
  rw [isPuzzleSolution_iff]
  decide

/-- `checkerSixNine` places exactly $12$ checkers on the $5 \times 8$ checkerboard. -/
theorem checkerCount_checkerSixNine : checkerCount checkerSixNine = 12 := by
  decide

/-- `checkerSixNine` is nonzero. -/
theorem checkerSixNine_ne_zero : checkerSixNine ≠ 0 := by
  decide

end Papers.arxiv_2401_17135
