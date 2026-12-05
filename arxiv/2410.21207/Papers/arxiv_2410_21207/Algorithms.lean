module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Owais Aijaz, Syed Muhammad Ali,
and Yousuf Uyghur, "Analysis of Different Algorithmic Design Techniques for Seam
Carving", arXiv:2410.21207 (v1), https://arxiv.org/abs/2410.21207v1. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv-2410.21207/README.md. -/

public import Papers.arxiv_2410_21207.GridSeam

import Mathlib.Algebra.BigOperators.Fin

/-!
# Algorithmic Design Paradigms for Seam Carving: Optimality, Parallelism, and Suboptimality

This module formalizes prefix sub-seams and optimal substructure, overlapping subproblems,
cumulative dynamic programming cost and backtracking tables with unconditional global optimality,
column-wise recursive brute-force seam enumeration, intra-row independent GPU parallel dynamic
programming and its sequential equivalence, and bottom-up row-local greedy seam selection together
with a concrete $3 \times 3$ real image counterexample refuting greedy optimality independently of
tie-breaking, from Owais Aijaz, Syed Muhammad Ali, and Yousuf Uyghur, *Analysis of Different
Algorithmic Design Techniques for Seam Carving* (`arXiv:2410.21207v1`).

## Main declarations

- **Prefix sub-seams and optimal substructure (`Matrix`)**:
  - `Matrix.prefixRows`, `Matrix.IsVerticalSeam.comp_castSucc`,
    `Matrix.IsVerticalSeam.snoc_of_mem_adjCols`, `Matrix.verticalSeamEnergy_prefixRows_snoc`,
    `Matrix.verticalSeamEnergy_snoc_lt_of_lt`, `Matrix.optimal_substructure_prefix`.
- **Overlapping subproblems (`SeamCarving`)**:
  - `SeamCarving.adjCols_inter_succ_nonempty`, `SeamCarving.two_le_card_adjCols_inter_succ`,
    `SeamCarving.mem_adjCols_three_neighbors`.
- **Dynamic programming (`Matrix`)**:
  - `Matrix.dpCostTable`, `Matrix.dpCostTable_zero`, `Matrix.dpCostTable_succ`,
    `Matrix.dpCostTable_succ_of_interior`, `Matrix.dpBacktrack`, `Matrix.dpBacktrack_mem_adjCols`,
    `Matrix.dpCostTable_succ_eq_add_dpBacktrack`, `Matrix.dpCostTable_le_prefix_verticalSeamEnergy`,
    `Matrix.dpPrefixSeam`, `Matrix.isVerticalSeam_dpPrefixSeam`,
    `Matrix.verticalSeamEnergy_dpPrefixSeam`, `Matrix.dpVerticalSeam`,
    `Matrix.isVerticalSeam_dpVerticalSeam`, `Matrix.verticalSeamEnergy_dpVerticalSeam`,
    `Matrix.isMinVerticalSeam_dpVerticalSeam`, `Matrix.dpCarveVerticalSeams`.
- **Brute-force seam enumeration (`SeamCarving`, `Matrix`)**:
  - `SeamCarving.verticalSeamsEndingAt`, `SeamCarving.mem_verticalSeamsEndingAt_iff`,
    `SeamCarving.card_verticalSeamsEndingAt_le`, `SeamCarving.allVerticalSeamsRec`,
    `SeamCarving.mem_allVerticalSeamsRec_iff`, `SeamCarving.card_allVerticalSeamsRec_succ_le`,
    `Matrix.bruteVerticalSeam`, `Matrix.isMinVerticalSeam_bruteVerticalSeam`,
    `Matrix.verticalSeamEnergy_bruteVerticalSeam_eq_dpVerticalSeam`.
- **Parallel GPU dynamic programming (`SeamCarving`, `Matrix`)**:
  - `SeamCarving.parallelRowStep`, `SeamCarving.parallelBacktrackStep`,
    `SeamCarving.parallelRowStep_congr_adjCols`, `SeamCarving.seqRowFill`,
    `SeamCarving.seqRowFill_eq_parallelRowStep`, `Matrix.gpuCostTable`,
    `Matrix.gpuCostTable_eq_dpCostTable`.
- **Greedy seam carving and suboptimality (`Matrix`, `SeamCarving`)**:
  - `Matrix.greedyVerticalSeam`, `Matrix.IsGreedyVerticalSeam`,
    `Matrix.IsGreedyVerticalSeam.twoRow_energy_of_interior`,
    `Matrix.isVerticalSeam_greedyVerticalSeam`, `Matrix.isGreedyVerticalSeam_greedyVerticalSeam`,
    `Matrix.dpVerticalSeam_energy_le_greedyVerticalSeam_energy`,
    `SeamCarving.greedySuboptimalImage`,
    `SeamCarving.eq_const_two_of_isGreedy_suboptimalImage`,
    `SeamCarving.not_isMinVerticalSeam_of_isGreedy_suboptimalImage`,
    `SeamCarving.not_isMinVerticalSeam_greedyVerticalSeam_suboptimalImage`.

## Source correspondence

- `arXiv:2410.21207v1`, Section 3.2 (Seam Identification, `sample-sigplan.tex`, lines 282–302) &
  Section 4.3 (DP Seam Carving, Algorithm 3, lines 452–497): `Matrix.dpCostTable`,
  `Matrix.dpCostTable_succ_of_interior`, `Matrix.dpBacktrack`,
  `Matrix.dpCostTable_succ_eq_add_dpBacktrack`, `Matrix.dpPrefixSeam`, `Matrix.dpVerticalSeam`,
  `Matrix.isMinVerticalSeam_dpVerticalSeam`, `Matrix.dpCarveVerticalSeams`.
- `arXiv:2410.21207v1`, Section 4.1 (BruteForce Seam Carving, Algorithm 1, `sample-sigplan.tex`,
  lines 317–359): `SeamCarving.verticalSeamsEndingAt`, `SeamCarving.allVerticalSeamsRec`,
  `SeamCarving.card_verticalSeamsEndingAt_le`, `SeamCarving.card_allVerticalSeamsRec_succ_le`,
  `Matrix.bruteVerticalSeam`, `Matrix.isMinVerticalSeam_bruteVerticalSeam`,
  `Matrix.verticalSeamEnergy_bruteVerticalSeam_eq_dpVerticalSeam`.
- `arXiv:2410.21207v1`, Section 4.2 (Greedy Seam Carving, Algorithm 2, `sample-sigplan.tex`,
  lines 396–448): `Matrix.greedyVerticalSeam`, `Matrix.IsGreedyVerticalSeam`,
  `Matrix.IsGreedyVerticalSeam.twoRow_energy_of_interior`,
  `Matrix.isGreedyVerticalSeam_greedyVerticalSeam`, `SeamCarving.greedySuboptimalImage`,
  `SeamCarving.not_isMinVerticalSeam_of_isGreedy_suboptimalImage`,
  `SeamCarving.not_isMinVerticalSeam_greedyVerticalSeam_suboptimalImage`.
- `arXiv:2410.21207v1`, Section 4.3.1 (Overlapping Subproblems, `sample-sigplan.tex`,
  lines 455–456): `SeamCarving.two_le_card_adjCols_inter_succ`,
  `SeamCarving.mem_adjCols_three_neighbors`.
- `arXiv:2410.21207v1`, Section 4.3.2 (Optimal Substructure, `sample-sigplan.tex`, lines 457–464):
  `Matrix.prefixRows`, `Matrix.verticalSeamEnergy_snoc_lt_of_lt`,
  `Matrix.optimal_substructure_prefix`.
- `arXiv:2410.21207v1`, Section 4.4 (Parallel Seam Carving, Algorithm 4, `sample-sigplan.tex`,
  lines 508–541): `SeamCarving.parallelRowStep`, `SeamCarving.parallelBacktrackStep`,
  `SeamCarving.parallelRowStep_congr_adjCols`, `SeamCarving.seqRowFill`,
  `SeamCarving.seqRowFill_eq_parallelRowStep`, `Matrix.gpuCostTable`,
  `Matrix.gpuCostTable_eq_dpCostTable`.
-/

@[expose] public section

namespace Papers.arxiv_2410_21207

namespace Matrix

open scoped BigOperators

/-! ### 1. Prefix Sub-Seams and Optimal Substructure -/

section PrefixRows

variable {n m : ℕ} {R : Type*} (E : Matrix (Fin n) (Fin m) R)

/-- Top `k × m` submatrix consisting of the first `k` rows (`k ≤ n`) of an `n × m` matrix `E`. -/
def prefixRows (k : ℕ) (hk : k ≤ n) : Matrix (Fin k) (Fin m) R :=
  Matrix.of fun i j ↦ E ⟨i.1, i.2.trans_le hk⟩ j

/-- Definitional unfolding of `Matrix.prefixRows`. -/
theorem prefixRows_def (k : ℕ) (hk : k ≤ n) :
    prefixRows E k hk = Matrix.of fun i j ↦ E ⟨i.1, i.2.trans_le hk⟩ j := rfl

@[simp, grind =]
theorem prefixRows_apply (k : ℕ) (hk : k ≤ n) (i : Fin k) (j : Fin m) :
    prefixRows E k hk i j = E ⟨i.1, i.2.trans_le hk⟩ j := rfl

@[simp]
theorem prefixRows_full : prefixRows E n le_rfl = E := by ext; rfl

end PrefixRows

section PrefixSeams

/-- Restricting a vertical seam `s : Fin (k + 1) → Fin m` to its top `k` rows via `Fin.castSucc`
yields a vertical seam. -/
theorem IsVerticalSeam.comp_castSucc {k m : ℕ} {s : Fin (k + 1) → Fin m}
    (hs : IsVerticalSeam s) : IsVerticalSeam (s ∘ Fin.castSucc) := by
  rw [isVerticalSeam_iff] at hs ⊢
  exact fun i hi ↦ hs ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (Nat.lt_succ_of_lt hi)

/-- In any vertical seam `s : Fin (k + 2) → Fin m`, the final entry `s (Fin.last (k + 1))` lies in
the adjacent-column neighborhood of the preceding entry `(s ∘ Fin.castSucc) (Fin.last k)`. -/
theorem IsVerticalSeam.last_mem_adjCols_comp_castSucc {k m : ℕ} {s : Fin (k + 2) → Fin m}
    (hs : IsVerticalSeam s) :
    s (Fin.last (k + 1)) ∈ Fin.adjCols ((s ∘ Fin.castSucc) (Fin.last k)) :=
  isVerticalSeam_iff_mem_adjCols.mp hs ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩
    (Nat.lt_succ_self (k + 1))

/-- Extending a vertical seam `s : Fin (k + 1) → Fin m` by a column `j ∈ Fin.adjCols (s
(Fin.last k))`
via `Fin.snoc` produces a vertical seam on `k + 2` rows. -/
theorem IsVerticalSeam.snoc_of_mem_adjCols {k m : ℕ} {s : Fin (k + 1) → Fin m}
    (hs : IsVerticalSeam s) {j : Fin m} (hj : j ∈ Fin.adjCols (s (Fin.last k))) :
    IsVerticalSeam (Fin.snoc s j) := by
  rw [isVerticalSeam_iff_mem_adjCols]
  intro i hi
  by_cases hik : i.1 < k
  · have hi0 : (Fin.snoc s j : Fin (k + 2) → Fin m) i = s ⟨i.1, Nat.lt_succ_of_lt hik⟩ :=
      (congrArg (Fin.snoc s j : Fin (k + 2) → Fin m)
        (Fin.ext rfl : i = (⟨i.1, Nat.lt_succ_of_lt hik⟩ : Fin (k + 1)).castSucc)).trans
        (by simp only [Fin.snoc_castSucc])
    have hi1 : (Fin.snoc s j : Fin (k + 2) → Fin m) ⟨i.1 + 1, hi⟩ =
        s ⟨i.1 + 1, Nat.succ_lt_succ hik⟩ :=
      (congrArg (Fin.snoc s j : Fin (k + 2) → Fin m)
        (Fin.ext rfl : (⟨i.1 + 1, hi⟩ : Fin (k + 2)) =
          (⟨i.1 + 1, Nat.succ_lt_succ hik⟩ : Fin (k + 1)).castSucc)).trans
        (by simp only [Fin.snoc_castSucc])
    rw [hi0, hi1]
    exact isVerticalSeam_iff_mem_adjCols.mp hs ⟨i.1, Nat.lt_succ_of_lt hik⟩ (Nat.succ_lt_succ hik)
  · have hik_eq : i.1 = k := by omega
    have hi0 : (Fin.snoc s j : Fin (k + 2) → Fin m) i = s (Fin.last k) :=
      (congrArg (Fin.snoc s j : Fin (k + 2) → Fin m)
        (Fin.ext hik_eq : i = (Fin.last k).castSucc)).trans (by simp only [Fin.snoc_castSucc])
    have hi1 : (Fin.snoc s j : Fin (k + 2) → Fin m) ⟨i.1 + 1, hi⟩ = j :=
      (congrArg (Fin.snoc s j : Fin (k + 2) → Fin m) (Fin.ext (congrArg (· + 1) hik_eq) :
        (⟨i.1 + 1, hi⟩ : Fin (k + 2)) = Fin.last (k + 1))).trans (by simp only [Fin.snoc_last])
    rw [hi0, hi1]
    exact hj

/-- Cumulative energy of `s : Fin (k + 1) → Fin m` on the top `k + 1` rows decomposes into the
energy of its `k`-row prefix `s ∘ Fin.castSucc` plus the energy at `(k, s (Fin.last k))`. -/
theorem verticalSeamEnergy_prefixRows_succ {n m k : ℕ} {R : Type*} [AddCommMonoid R]
    (E : Matrix (Fin n) (Fin m) R) (hk : k + 1 ≤ n) (s : Fin (k + 1) → Fin m) :
    verticalSeamEnergy (prefixRows E (k + 1) hk) s =
      verticalSeamEnergy (prefixRows E k (Nat.le_of_succ_le hk)) (s ∘ Fin.castSucc) +
        E ⟨k, hk⟩ (s (Fin.last k)) := by
  rw [verticalSeamEnergy_def, verticalSeamEnergy_def, Fin.sum_univ_castSucc]
  rfl

/-- Cumulative energy of `Fin.snoc s j` on the top `k + 1` rows equals the `k`-row prefix energy
of `s` plus `E ⟨k, hk⟩ j`. -/
theorem verticalSeamEnergy_prefixRows_snoc {n m k : ℕ} {R : Type*} [AddCommMonoid R]
    (E : Matrix (Fin n) (Fin m) R) (hk : k + 1 ≤ n) (s : Fin k → Fin m) (j : Fin m) :
    verticalSeamEnergy (prefixRows E (k + 1) hk) (Fin.snoc s j) =
      verticalSeamEnergy (prefixRows E k (Nat.le_of_succ_le hk)) s + E ⟨k, hk⟩ j := by
  rw [verticalSeamEnergy_prefixRows_succ, Fin.snoc_last]
  have hcomp : Fin.snoc s j ∘ Fin.castSucc = s := by
    ext i
    simp only [Function.comp_apply, Fin.snoc_castSucc]
  rw [hcomp]

/-- Strict sub-seam improvement: if `s : Fin (k + 2) → Fin m` ends at column `j` and a vertical
sub-seam `s' : Fin (k + 1) → Fin m` adjacent to `j` has strictly smaller `(k + 1)`-row energy than
`s ∘ Fin.castSucc`, then `Fin.snoc s' j` is a vertical seam ending at `j` with strictly smaller
`(k + 2)`-row energy than `s`. -/
theorem verticalSeamEnergy_snoc_lt_of_lt {n m k : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    (E : Matrix (Fin n) (Fin m) R) (hk : k + 2 ≤ n)
    {s : Fin (k + 2) → Fin m} {j : Fin m} (hsj : s (Fin.last (k + 1)) = j)
    {s' : Fin (k + 1) → Fin m} (hs' : IsVerticalSeam s')
    (hj : j ∈ Fin.adjCols (s' (Fin.last k)))
    (hlt : verticalSeamEnergy (prefixRows E (k + 1) (Nat.le_of_succ_le hk)) s' <
      verticalSeamEnergy (prefixRows E (k + 1) (Nat.le_of_succ_le hk)) (s ∘ Fin.castSucc)) :
    IsVerticalSeam (Fin.snoc s' j) ∧
      (Fin.snoc s' j : Fin (k + 2) → Fin m) (Fin.last (k + 1)) = j ∧
      verticalSeamEnergy (prefixRows E (k + 2) hk) (Fin.snoc s' j) <
        verticalSeamEnergy (prefixRows E (k + 2) hk) s := by
  refine ⟨hs'.snoc_of_mem_adjCols hj, by simp only [Fin.snoc_last], ?_⟩
  rw [verticalSeamEnergy_prefixRows_snoc, verticalSeamEnergy_prefixRows_succ E hk s, hsj]
  exact add_lt_add_left hlt (E ⟨k + 1, hk⟩ j)

/-- Optimal substructure for prefix vertical seams: if `s : Fin (k + 2) → Fin m` is a vertical
seam ending at `j` that minimizes `(k + 2)`-row cumulative energy among all vertical seams ending
at `j`, then its prefix `s ∘ Fin.castSucc` is a vertical seam ending in `Fin.adjCols j` that
minimizes
`(k + 1)`-row cumulative energy among all vertical seams ending in `Fin.adjCols j`. -/
theorem optimal_substructure_prefix {n m k : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    (E : Matrix (Fin n) (Fin m) R) (hk : k + 2 ≤ n)
    {s : Fin (k + 2) → Fin m} (hs : IsVerticalSeam s)
    {j : Fin m} (hsj : s (Fin.last (k + 1)) = j)
    (hmin : ∀ s'' : Fin (k + 2) → Fin m, IsVerticalSeam s'' → s'' (Fin.last (k + 1)) = j →
      verticalSeamEnergy (prefixRows E (k + 2) hk) s ≤
        verticalSeamEnergy (prefixRows E (k + 2) hk) s'') :
    IsVerticalSeam (s ∘ Fin.castSucc) ∧
      (s ∘ Fin.castSucc) (Fin.last k) ∈ Fin.adjCols j ∧
      ∀ s' : Fin (k + 1) → Fin m, IsVerticalSeam s' → s' (Fin.last k) ∈ Fin.adjCols j →
        verticalSeamEnergy (prefixRows E (k + 1) (Nat.le_of_succ_le hk)) (s ∘ Fin.castSucc) ≤
          verticalSeamEnergy (prefixRows E (k + 1) (Nat.le_of_succ_le hk)) s' := by
  have hmem : (s ∘ Fin.castSucc) (Fin.last k) ∈ Fin.adjCols j := by
    rw [Fin.mem_adjCols_comm, ← hsj]
    exact hs.last_mem_adjCols_comp_castSucc
  refine ⟨hs.comp_castSucc, hmem, fun s' hs' hj' ↦ le_of_not_gt fun hlt ↦ ?_⟩
  obtain ⟨hsnoc_seam, hsnoc_last, hsnoc_lt⟩ :=
    verticalSeamEnergy_snoc_lt_of_lt E hk hsj hs' (Fin.mem_adjCols_comm.mp hj') hlt
  exact not_le_of_gt hsnoc_lt (hmin (Fin.snoc s' j) hsnoc_seam hsnoc_last)

end PrefixSeams

end Matrix

/-! ### 2. Overlapping Subproblems -/

namespace SeamCarving

/-- Any two consecutive columns `j` and `j + 1` share both `j` and `j + 1` in their adjacent-column
neighborhoods. -/
theorem mem_adjCols_inter_succ {m : ℕ} (j : Fin m) (hj : j.1 + 1 < m) :
    j ∈ Fin.adjCols j ∩ Fin.adjCols (⟨j.1 + 1, hj⟩ : Fin m) ∧
      (⟨j.1 + 1, hj⟩ : Fin m) ∈ Fin.adjCols j ∩ Fin.adjCols (⟨j.1 + 1, hj⟩ : Fin m) := by
  have hj_succ : (⟨j.1 + 1, hj⟩ : Fin m) ∈ Fin.adjCols j := by
    rw [Fin.mem_adjCols, abs_le]
    simp only [Nat.cast_add, Nat.cast_one]
    omega
  exact ⟨Finset.mem_inter.mpr ⟨Fin.self_mem_adjCols j, Fin.mem_adjCols_comm.mp hj_succ⟩,
    Finset.mem_inter.mpr ⟨hj_succ, Fin.self_mem_adjCols _⟩⟩

/-- Consecutive columns `j` and `j + 1` have nonempty overlapping adjacent-column neighborhoods. -/
theorem adjCols_inter_succ_nonempty {m : ℕ} (j : Fin m) (hj : j.1 + 1 < m) :
    (Fin.adjCols j ∩ Fin.adjCols (⟨j.1 + 1, hj⟩ : Fin m)).Nonempty :=
  ⟨j, (mem_adjCols_inter_succ j hj).1⟩

/-- Consecutive columns `j` and `j + 1` share at least two previous-row subproblems in
`Fin.adjCols j ∩ Fin.adjCols (j + 1)`. -/
theorem two_le_card_adjCols_inter_succ {m : ℕ} (j : Fin m) (hj : j.1 + 1 < m) :
    2 ≤ (Fin.adjCols j ∩ Fin.adjCols (⟨j.1 + 1, hj⟩ : Fin m)).card := by
  obtain ⟨hmem1, hmem2⟩ := mem_adjCols_inter_succ j hj
  have hne : j ≠ (⟨j.1 + 1, hj⟩ : Fin m) := fun heq ↦ by
    have hval : j.1 = j.1 + 1 := congrArg Fin.val heq
    omega
  have hsub : ({j, ⟨j.1 + 1, hj⟩} : Finset (Fin m)) ⊆
      Fin.adjCols j ∩ Fin.adjCols (⟨j.1 + 1, hj⟩ : Fin m) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  exact (Finset.card_pair hne).symm.le.trans (Finset.card_le_card hsub)

/-- Every interior column `j` (`0 < j` and `j + 1 < m`) belongs simultaneously to the adjacent
neighborhoods of the three distinct columns `j - 1`, `j`, and `j + 1`, so subproblem `(i - 1, j)`
is reused by three subproblems in row `i`. -/
theorem mem_adjCols_three_neighbors {m : ℕ} (j : Fin m) (hj0 : 0 < j.1) (hjm : j.1 + 1 < m) :
    j ∈ Fin.adjCols (⟨j.1 - 1, by omega⟩ : Fin m) ∧
      j ∈ Fin.adjCols j ∧
      j ∈ Fin.adjCols (⟨j.1 + 1, hjm⟩ : Fin m) := by
  refine ⟨?_, Fin.self_mem_adjCols j, ?_⟩
  · rw [Fin.mem_adjCols, abs_le]; simp only; omega
  · rw [Fin.mem_adjCols, abs_le]; simp only [Nat.cast_add, Nat.cast_one]; omega

end SeamCarving

/-! ### 3. Dynamic Programming Cost Table, Backtracking, and Global Optimality -/

namespace Matrix

open scoped BigOperators

section DPCostAndBacktrack

variable {n m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R] (E : Matrix (Fin n) (Fin m) R)

/-- Row-wise top-down cumulative cost recurrence for an `n × m` energy matrix `E`. -/
def dpCostRow : ∀ (r : ℕ), r < n → Fin m → R
  | 0, hr, j => E ⟨0, hr⟩ j
  | r + 1, hr, j =>
      E ⟨r + 1, hr⟩ j +
        (Fin.adjCols j).inf' (Fin.adjCols_nonempty j) (dpCostRow r (Nat.lt_of_succ_lt hr))

/-- Dynamic programming minimum-cost table `M` for an `n × m` energy matrix `E`, defined top-down
from row `0` by adding `E i j` to the minimum previous-row cost across `Fin.adjCols j`. -/
def dpCostTable : Matrix (Fin n) (Fin m) R :=
  Matrix.of fun i j ↦ dpCostRow E i.1 i.2 j

/-- Base case of `Matrix.dpCostTable` at row `0`. -/
@[simp, grind =]
theorem dpCostTable_zero (hn : 0 < n) (j : Fin m) : dpCostTable E ⟨0, hn⟩ j = E ⟨0, hn⟩ j := rfl

/-- Top-down row recurrence of `Matrix.dpCostTable` at row `r + 1`. -/
@[simp, grind =]
theorem dpCostTable_succ {r : ℕ} (hr : r + 1 < n) (j : Fin m) :
    dpCostTable E ⟨r + 1, hr⟩ j =
      E ⟨r + 1, hr⟩ j +
        (Fin.adjCols j).inf' (Fin.adjCols_nonempty j) (dpCostTable E ⟨r, Nat.lt_of_succ_lt hr⟩) :=
  rfl

/-- Pointwise recurrence equation for `Matrix.dpCostTable` at an arbitrary row `i : Fin n`. -/
theorem dpCostTable_def (i : Fin n) (j : Fin m) :
    dpCostTable E i j =
      if hi : 0 < i.1 then
        E i j + (Fin.adjCols j).inf' (Fin.adjCols_nonempty j) (dpCostTable E ⟨i.1 - 1, by omega⟩)
      else E i j := by
  rcases i with ⟨_ | r, hr⟩
  · simp only [lt_self_iff_false, ↓reduceDIte, dpCostTable_zero]
  · simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel, dpCostTable_succ]

/-- For an interior column (`0 < j` and `j + 1 < m`), the DP recurrence reduces to the explicit
three-neighbor minimum over columns `j - 1`, `j`, and `j + 1` in row `r`. -/
theorem dpCostTable_succ_of_interior {r : ℕ} (hr : r + 1 < n) {j : Fin m}
    (hj0 : 0 < j.1) (hjm : j.1 + 1 < m) :
    dpCostTable E ⟨r + 1, hr⟩ j =
      E ⟨r + 1, hr⟩ j +
        min (dpCostTable E ⟨r, Nat.lt_of_succ_lt hr⟩ ⟨j.1 - 1, by omega⟩)
          (min (dpCostTable E ⟨r, Nat.lt_of_succ_lt hr⟩ j)
            (dpCostTable E ⟨r, Nat.lt_of_succ_lt hr⟩ ⟨j.1 + 1, hjm⟩)) := by
  rw [dpCostTable_succ, Fin.inf'_adjCols_eq_of_interior j hj0 hjm]

/-- Dynamic programming backtracking table `B`, storing at `(i, j)` for `0 < i` the canonical
leftmost column in `Fin.adjCols j` minimizing `dpCostTable E` on row `i - 1`, and `j` at row `0`. -/
noncomputable def dpBacktrack : Matrix (Fin n) (Fin m) (Fin m) :=
  Matrix.of fun i j ↦
    if hi : 0 < i.1 then
      Finset.minArgmin (Fin.adjCols j) (Fin.adjCols_nonempty j)
        (dpCostTable E ⟨i.1 - 1, by omega⟩)
    else j

/-- Definitional unfolding of `Matrix.dpBacktrack`. -/
theorem dpBacktrack_def :
    dpBacktrack E = Matrix.of fun i j ↦
      if hi : 0 < i.1 then
        Finset.minArgmin (Fin.adjCols j) (Fin.adjCols_nonempty j)
          (dpCostTable E ⟨i.1 - 1, by omega⟩)
      else j := rfl

/-- Entrywise evaluation of `Matrix.dpBacktrack`. -/
theorem dpBacktrack_apply (i : Fin n) (j : Fin m) :
    dpBacktrack E i j =
      if hi : 0 < i.1 then
        Finset.minArgmin (Fin.adjCols j) (Fin.adjCols_nonempty j)
          (dpCostTable E ⟨i.1 - 1, by omega⟩)
      else j := rfl

@[simp, grind =]
theorem dpBacktrack_zero (hn : 0 < n) (j : Fin m) : dpBacktrack E ⟨0, hn⟩ j = j := by
  simp only [dpBacktrack_apply, lt_self_iff_false, ↓reduceDIte]

@[simp, grind =]
theorem dpBacktrack_succ {r : ℕ} (hr : r + 1 < n) (j : Fin m) :
    dpBacktrack E ⟨r + 1, hr⟩ j =
      Finset.minArgmin (Fin.adjCols j) (Fin.adjCols_nonempty j)
        (dpCostTable E ⟨r, Nat.lt_of_succ_lt hr⟩) := by
  simp only [dpBacktrack_apply, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]

/-- Every entry `dpBacktrack E i j` lies in the adjacent-column neighborhood `Fin.adjCols j`. -/
theorem dpBacktrack_mem_adjCols (i : Fin n) (j : Fin m) : dpBacktrack E i j ∈ Fin.adjCols j := by
  rw [dpBacktrack_apply]
  split_ifs
  · exact Finset.minArgmin_mem _ _ _
  · exact Fin.self_mem_adjCols j

/-- Evaluating `dpCostTable E` at row `r + 1` equals `E ⟨r + 1, hr⟩ j` plus the previous-row cost
at the backtracked column `dpBacktrack E ⟨r + 1, hr⟩ j`. -/
theorem dpCostTable_succ_eq_add_dpBacktrack {r : ℕ} (hr : r + 1 < n) (j : Fin m) :
    dpCostTable E ⟨r + 1, hr⟩ j =
      E ⟨r + 1, hr⟩ j +
        dpCostTable E ⟨r, Nat.lt_of_succ_lt hr⟩ (dpBacktrack E ⟨r + 1, hr⟩ j) := by
  rw [dpBacktrack_succ,
    Finset.apply_minArgmin (Fin.adjCols j) (Fin.adjCols_nonempty j)
      (dpCostTable E ⟨r, Nat.lt_of_succ_lt hr⟩),
    dpCostTable_succ]

/-- Recursive construction of the backtracked prefix seam on `r + 1` rows (`r < n`) ending at
column `j`. -/
noncomputable def dpPrefixSeamRow : ∀ (r : ℕ), r < n → Fin m → Fin (r + 1) → Fin m
  | 0, _, j => fun _ ↦ j
  | r + 1, hr, j =>
      Fin.snoc (dpPrefixSeamRow r (Nat.lt_of_succ_lt hr) (dpBacktrack E ⟨r + 1, hr⟩ j)) j

/-- Prefix vertical seam on the top `i.1 + 1` rows of `E` ending at column `j`, reconstructed by
following `dpBacktrack E` upward from `(i, j)` to row `0`. -/
noncomputable def dpPrefixSeam (i : Fin n) (j : Fin m) : Fin (i.1 + 1) → Fin m :=
  dpPrefixSeamRow E i.1 i.2 j

@[simp, grind =]
theorem dpPrefixSeam_zero (hn : 0 < n) (j : Fin m) : dpPrefixSeam E ⟨0, hn⟩ j = fun _ ↦ j := rfl

@[simp, grind =]
theorem dpPrefixSeam_succ {r : ℕ} (hr : r + 1 < n) (j : Fin m) :
    dpPrefixSeam E ⟨r + 1, hr⟩ j =
      Fin.snoc (dpPrefixSeam E ⟨r, Nat.lt_of_succ_lt hr⟩ (dpBacktrack E ⟨r + 1, hr⟩ j)) j := rfl

@[simp, grind =]
theorem dpPrefixSeam_last (i : Fin n) (j : Fin m) : dpPrefixSeam E i j (Fin.last i.1) = j := by
  rcases i with ⟨_ | r, hr⟩
  · rfl
  · rw [dpPrefixSeam_succ, Fin.snoc_last]

/-- Every backtracked prefix path `dpPrefixSeam E i j` is a valid vertical seam. -/
theorem isVerticalSeam_dpPrefixSeam (i : Fin n) (j : Fin m) :
    IsVerticalSeam (dpPrefixSeam E i j) := by
  rcases i with ⟨r, hr⟩
  induction r generalizing j with
  | zero => exact isVerticalSeam_one _
  | succ r ih =>
    rw [dpPrefixSeam_succ]
    refine (ih (dpBacktrack E ⟨r + 1, hr⟩ j) (Nat.lt_of_succ_lt hr)).snoc_of_mem_adjCols ?_
    rw [dpPrefixSeam_last, Fin.mem_adjCols_comm]
    exact dpBacktrack_mem_adjCols E ⟨r + 1, hr⟩ j

/-- The cumulative energy of `dpPrefixSeam E i j` on the top `i.1 + 1` rows of `E` equals
`dpCostTable E i j`. -/
@[simp, grind =]
theorem verticalSeamEnergy_dpPrefixSeam (i : Fin n) (j : Fin m) :
    verticalSeamEnergy (prefixRows E (i.1 + 1) i.2) (dpPrefixSeam E i j) =
      dpCostTable E i j := by
  rcases i with ⟨r, hr⟩
  induction r generalizing j with
  | zero =>
    rw [dpPrefixSeam_zero, dpCostTable_zero, verticalSeamEnergy_def, Fin.sum_univ_one]
    rfl
  | succ r ih =>
    rw [dpPrefixSeam_succ, verticalSeamEnergy_prefixRows_snoc,
      ih (dpBacktrack E ⟨r + 1, hr⟩ j) (Nat.lt_of_succ_lt hr), add_comm,
      dpCostTable_succ_eq_add_dpBacktrack]

end DPCostAndBacktrack

section DPFullSeam

/-- Lower-bound invariant of `Matrix.dpCostTable`: for every row `i : Fin n` and every vertical
seam `s : Fin (i.1 + 1) → Fin m`, `dpCostTable E i (s (Fin.last i.1))` is at most the cumulative
energy of `s` on the top `i.1 + 1` rows of `E`. -/
theorem dpCostTable_le_prefix_verticalSeamEnergy {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (E : Matrix (Fin n) (Fin m) R) (i : Fin n) {s : Fin (i.1 + 1) → Fin m}
    (hs : IsVerticalSeam s) :
    dpCostTable E i (s (Fin.last i.1)) ≤ verticalSeamEnergy (prefixRows E (i.1 + 1) i.2) s := by
  rcases i with ⟨r, hr⟩
  induction r with
  | zero =>
    rw [dpCostTable_zero, verticalSeamEnergy_def, Fin.sum_univ_one]
    rfl
  | succ r ih =>
    have hmem : (s ∘ Fin.castSucc) (Fin.last r) ∈ Fin.adjCols (s (Fin.last (r + 1))) :=
      Fin.mem_adjCols_comm.mp hs.last_mem_adjCols_comp_castSucc
    have hinf :
        (Fin.adjCols (s (Fin.last (r + 1)))).inf'
            (Fin.adjCols_nonempty (s (Fin.last (r + 1))))
            (dpCostTable E ⟨r, Nat.lt_of_succ_lt hr⟩) ≤
          dpCostTable E ⟨r, Nat.lt_of_succ_lt hr⟩ ((s ∘ Fin.castSucc) (Fin.last r)) :=
      Finset.inf'_le _ hmem
    have hstep : dpCostTable E ⟨r, Nat.lt_of_succ_lt hr⟩ ((s ∘ Fin.castSucc) (Fin.last r)) ≤
        verticalSeamEnergy (prefixRows E (r + 1) (Nat.le_of_succ_le hr)) (s ∘ Fin.castSucc) :=
      ih (Nat.lt_of_succ_lt hr) hs.comp_castSucc
    rw [dpCostTable_succ, verticalSeamEnergy_prefixRows_succ, add_comm]
    exact add_le_add_left (hinf.trans hstep) (E ⟨r + 1, hr⟩ (s (Fin.last (r + 1))))

section DPExtraction

variable {m : ℕ} {R : Type*} [NeZero m] [AddCommMonoid R] [LinearOrder R]

/-- Dynamic programming vertical seam on an `n × m` energy matrix `E` (`[NeZero m]`), obtained by
selecting the leftmost minimizer of the bottom row of `dpCostTable E` and backtracking to row `0`
when `0 < n` (and `Fin.elim0` when `n = 0`). -/
noncomputable def dpVerticalSeam {n : ℕ} : Matrix (Fin n) (Fin m) R → Fin n → Fin m :=
  match n with
  | 0 => fun _ ↦ Fin.elim0
  | r + 1 => fun E ↦
      dpPrefixSeam E (Fin.last r)
        (Finset.minArgmin Finset.univ Finset.univ_nonempty (dpCostTable E (Fin.last r)))

@[simp]
theorem dpVerticalSeam_zero (E : Matrix (Fin 0) (Fin m) R) : dpVerticalSeam E = Fin.elim0 := rfl

/-- On a `(r + 1) × m` grid, `Matrix.dpVerticalSeam` backtracks from the leftmost bottom-row
minimizer of `dpCostTable E`. -/
theorem dpVerticalSeam_succ {r : ℕ} (E : Matrix (Fin (r + 1)) (Fin m) R) :
    dpVerticalSeam E =
      dpPrefixSeam E (Fin.last r)
        (Finset.minArgmin Finset.univ Finset.univ_nonempty (dpCostTable E (Fin.last r))) := rfl

/-- Explicit characterization of `Matrix.dpVerticalSeam` at arbitrary height `n`. -/
theorem dpVerticalSeam_def {n : ℕ} (E : Matrix (Fin n) (Fin m) R) (i : Fin n) :
    dpVerticalSeam E i =
      dpPrefixSeam E ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.2) zero_lt_one⟩
        (Finset.minArgmin Finset.univ Finset.univ_nonempty
          (dpCostTable E ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.2) zero_lt_one⟩))
        ⟨i.1, by dsimp only; have := i.2; omega⟩ := by
  rcases n with _ | r
  · exact i.elim0
  · rfl

/-- The seam extracted by dynamic programming is always a valid vertical seam. -/
theorem isVerticalSeam_dpVerticalSeam {n : ℕ} (E : Matrix (Fin n) (Fin m) R) :
    IsVerticalSeam (dpVerticalSeam E) := by
  rcases n with _ | r
  · exact isVerticalSeam_zero _
  · exact isVerticalSeam_dpPrefixSeam _ _ _

/-- For `0 < n`, the cumulative energy of `dpVerticalSeam E` equals the minimum entry of the
bottom row of `dpCostTable E`. -/
theorem verticalSeamEnergy_dpVerticalSeam {n : ℕ} (E : Matrix (Fin n) (Fin m) R) (hn : 0 < n) :
    verticalSeamEnergy E (dpVerticalSeam E) =
      Finset.univ.inf' Finset.univ_nonempty
        (dpCostTable E ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := by
  rcases n with _ | r
  · omega
  · have hlast : (⟨(r + 1) - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin (r + 1)) = Fin.last r := rfl
    rw [hlast, dpVerticalSeam_succ, ← prefixRows_full E]
    exact (verticalSeamEnergy_dpPrefixSeam E (Fin.last r) _).trans
      (Finset.apply_minArgmin _ _ (dpCostTable E (Fin.last r)))

end DPExtraction

/-- Global optimality of dynamic programming seam carving: `dpVerticalSeam E` is a minimum-energy
vertical seam of `E`. -/
theorem isMinVerticalSeam_dpVerticalSeam {n m : ℕ} {R : Type*}
    [NeZero m] [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (E : Matrix (Fin n) (Fin m) R) :
    IsMinVerticalSeam E (dpVerticalSeam E) := by
  rw [isMinVerticalSeam_iff]
  refine ⟨isVerticalSeam_dpVerticalSeam E, fun s' hs' ↦ ?_⟩
  rcases n with _ | r
  · rw [verticalSeamEnergy_def, verticalSeamEnergy_def]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, le_refl]
  · rw [verticalSeamEnergy_dpVerticalSeam E (Nat.zero_lt_succ r)]
    have hlast : (⟨(r + 1) - 1, Nat.sub_lt (Nat.zero_lt_succ r) zero_lt_one⟩ : Fin (r + 1)) =
        Fin.last r := rfl
    rw [hlast, ← prefixRows_full E]
    exact (Finset.inf'_le _ (Finset.mem_univ _)).trans
      (dpCostTable_le_prefix_verticalSeamEnergy E (Fin.last r) hs')

section DPCarve

variable {n m : ℕ} {V : Type*} [SeminormedAddCommGroup V]

/-- Iteratively removes `k` vertical seams from an `n × (m + k)` image `I` by recomputing the
discrete `e1` dual-gradient energy map and extracting `Matrix.dpVerticalSeam` at each step. -/
noncomputable def dpCarveVerticalSeams (k : ℕ) (I : Matrix (Fin n) (Fin (m + k)) V) :
    Matrix (Fin n) (Fin m) V :=
  carveVerticalSeams k I fun _ I' ↦ dpVerticalSeam (l1GradientEnergy I')

/-- Definitional unfolding of `Matrix.dpCarveVerticalSeams`. -/
theorem dpCarveVerticalSeams_def (k : ℕ) (I : Matrix (Fin n) (Fin (m + k)) V) :
    dpCarveVerticalSeams k I =
      carveVerticalSeams k I fun _ I' ↦ dpVerticalSeam (l1GradientEnergy I') := rfl

@[simp, grind =]
theorem dpCarveVerticalSeams_zero (I : Matrix (Fin n) (Fin m) V) :
    dpCarveVerticalSeams 0 I = I := rfl

@[simp, grind =]
theorem dpCarveVerticalSeams_succ (k : ℕ) (I : Matrix (Fin n) (Fin (m + (k + 1))) V) :
    dpCarveVerticalSeams (k + 1) I =
      dpCarveVerticalSeams k (removeVerticalSeam I (dpVerticalSeam (l1GradientEnergy I))) := rfl

end DPCarve

end DPFullSeam

end Matrix

/-! ### 4. Brute-Force Seam Enumeration and Equivalence with Dynamic Programming -/

namespace SeamCarving

/-- Recursive enumeration of all vertical seams on `(r + 1) × m` grids ending at column `c` in the
bottom row `Fin.last r`. -/
def verticalSeamsEndingAt : ∀ (r : ℕ) {m : ℕ}, Fin m → Finset (Fin (r + 1) → Fin m)
  | 0, _, c => {fun _ ↦ c}
  | r + 1, _, c =>
      (Fin.adjCols c).biUnion fun b ↦ (verticalSeamsEndingAt r b).image fun s ↦ Fin.snoc s c

@[simp, grind =]
theorem verticalSeamsEndingAt_zero {m : ℕ} (c : Fin m) :
    verticalSeamsEndingAt 0 c = {fun _ ↦ c} := rfl

@[simp, grind =]
theorem verticalSeamsEndingAt_succ (r : ℕ) {m : ℕ} (c : Fin m) :
    verticalSeamsEndingAt (r + 1) c =
      (Fin.adjCols c).biUnion fun b ↦ (verticalSeamsEndingAt r b).image fun s ↦ Fin.snoc s c := rfl

/-- `verticalSeamsEndingAt r c` contains precisely the vertical seams on `r + 1` rows whose bottom
entry at `Fin.last r` equals `c`. -/
@[simp, grind =]
theorem mem_verticalSeamsEndingAt_iff {r m : ℕ} {c : Fin m} {s : Fin (r + 1) → Fin m} :
    s ∈ verticalSeamsEndingAt r c ↔ Matrix.IsVerticalSeam s ∧ s (Fin.last r) = c := by
  induction r generalizing c with
  | zero =>
    simp only [verticalSeamsEndingAt_zero, Finset.mem_singleton, Matrix.isVerticalSeam_one,
      true_and]
    refine ⟨fun h ↦ by rw [h], fun h ↦ funext fun i ↦ ?_⟩
    rw [Fin.eq_zero i, ← h]
    rfl
  | succ r ih =>
    simp only [verticalSeamsEndingAt_succ, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨b, hb, s', hs', rfl⟩
      obtain ⟨hs'_seam, hs'_last⟩ := ih.mp hs'
      have hc : c ∈ Fin.adjCols (s' (Fin.last r)) := by
        rw [hs'_last, Fin.mem_adjCols_comm]; exact hb
      exact ⟨hs'_seam.snoc_of_mem_adjCols hc, by simp only [Fin.snoc_last]⟩
    · rintro ⟨hs, hlast⟩
      refine ⟨(s ∘ Fin.castSucc) (Fin.last r), ?_, s ∘ Fin.castSucc,
        ih.mpr ⟨hs.comp_castSucc, rfl⟩, hlast ▸ Fin.snoc_init_self s⟩
      rw [Fin.mem_adjCols_comm, ← hlast]
      exact hs.last_mem_adjCols_comp_castSucc

/-- At most `3 ^ r` vertical seams on an `(r + 1) × m` grid end at any fixed column `c`. -/
theorem card_verticalSeamsEndingAt_le {m : ℕ} (r : ℕ) (c : Fin m) :
    (verticalSeamsEndingAt r c).card ≤ 3 ^ r := by
  induction r generalizing c with
  | zero => simp
  | succ r ih =>
    rw [verticalSeamsEndingAt_succ]
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun b _ ↦ Finset.card_image_le).trans
      ((Finset.sum_le_sum fun b _ ↦ ih b).trans ?_))
    rw [Finset.sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_right (3 ^ r) (Fin.card_adjCols_le_three c)).trans_eq (by ring)

/-- Recursive column-wise enumeration of all vertical seams on an `n × m` grid across all ending
columns. -/
def allVerticalSeamsRec : ∀ (n m : ℕ), Finset (Fin n → Fin m)
  | 0, _ => {Fin.elim0}
  | r + 1, m => Finset.univ.biUnion fun c : Fin m ↦ verticalSeamsEndingAt r c

@[simp, grind =]
theorem allVerticalSeamsRec_zero (m : ℕ) : allVerticalSeamsRec 0 m = {Fin.elim0} := rfl

@[simp, grind =]
theorem allVerticalSeamsRec_succ (r m : ℕ) :
    allVerticalSeamsRec (r + 1) m =
      Finset.univ.biUnion fun c : Fin m ↦ verticalSeamsEndingAt r c := rfl

/-- `allVerticalSeamsRec n m` contains precisely the valid vertical seams `Fin n → Fin m`. -/
@[simp, grind =]
theorem mem_allVerticalSeamsRec_iff {n m : ℕ} {s : Fin n → Fin m} :
    s ∈ allVerticalSeamsRec n m ↔ Matrix.IsVerticalSeam s := by
  rcases n with _ | r
  · simp only [allVerticalSeamsRec_zero, Finset.mem_singleton, Matrix.isVerticalSeam_zero, iff_true]
    exact funext fun i ↦ i.elim0
  · simp only [allVerticalSeamsRec_succ, Finset.mem_biUnion, Finset.mem_univ, true_and,
      mem_verticalSeamsEndingAt_iff]
    exact ⟨fun ⟨_, hs, _⟩ ↦ hs, fun hs ↦ ⟨s (Fin.last r), hs, rfl⟩⟩

/-- An `(r + 1) × m` grid admits at most `m * 3 ^ r` vertical seams. -/
theorem card_allVerticalSeamsRec_succ_le (r m : ℕ) :
    (allVerticalSeamsRec (r + 1) m).card ≤ m * 3 ^ r := by
  rw [allVerticalSeamsRec_succ]
  refine Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum fun c _ ↦ card_verticalSeamsEndingAt_le r c).trans ?_)
  simp

/-- Whenever `0 < m` (`[NeZero m]`), `allVerticalSeamsRec n m` is nonempty. -/
theorem allVerticalSeamsRec_nonempty (n m : ℕ) [NeZero m] :
    (allVerticalSeamsRec n m).Nonempty :=
  ⟨fun _ ↦ 0, mem_allVerticalSeamsRec_iff.mpr (Matrix.isVerticalSeam_const 0)⟩

end SeamCarving

namespace Matrix

section BruteForce

/-- Brute-force vertical seam selector minimizing `verticalSeamEnergy E` across the recursively
enumerated seam set `SeamCarving.allVerticalSeamsRec n m`. -/
noncomputable def bruteVerticalSeam {n m : ℕ} {R : Type*}
    [NeZero m] [AddCommMonoid R] [LinearOrder R] (E : Matrix (Fin n) (Fin m) R) : Fin n → Fin m :=
  ((SeamCarving.allVerticalSeamsRec n m).exists_min_image (verticalSeamEnergy E)
    (SeamCarving.allVerticalSeamsRec_nonempty n m)).choose

/-- Definitional unfolding of `Matrix.bruteVerticalSeam`. -/
theorem bruteVerticalSeam_def {n m : ℕ} {R : Type*}
    [NeZero m] [AddCommMonoid R] [LinearOrder R] (E : Matrix (Fin n) (Fin m) R) :
    bruteVerticalSeam E =
      ((SeamCarving.allVerticalSeamsRec n m).exists_min_image (verticalSeamEnergy E)
        (SeamCarving.allVerticalSeamsRec_nonempty n m)).choose := rfl

/-- `bruteVerticalSeam E` is a minimum-energy vertical seam of `E`. -/
theorem isMinVerticalSeam_bruteVerticalSeam {n m : ℕ} {R : Type*}
    [NeZero m] [AddCommMonoid R] [LinearOrder R] (E : Matrix (Fin n) (Fin m) R) :
    IsMinVerticalSeam E (bruteVerticalSeam E) := by
  obtain ⟨hmem, hmin⟩ :=
    ((SeamCarving.allVerticalSeamsRec n m).exists_min_image (verticalSeamEnergy E)
      (SeamCarving.allVerticalSeamsRec_nonempty n m)).choose_spec
  rw [isMinVerticalSeam_iff]
  exact ⟨SeamCarving.mem_allVerticalSeamsRec_iff.mp hmem,
    fun s' hs' ↦ hmin s' (SeamCarving.mem_allVerticalSeamsRec_iff.mpr hs')⟩

/-- Brute-force enumeration and dynamic programming attain the exact same minimum cumulative
vertical seam energy. -/
theorem verticalSeamEnergy_bruteVerticalSeam_eq_dpVerticalSeam {n m : ℕ} {R : Type*}
    [NeZero m] [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (E : Matrix (Fin n) (Fin m) R) :
    verticalSeamEnergy E (bruteVerticalSeam E) = verticalSeamEnergy E (dpVerticalSeam E) :=
  (isMinVerticalSeam_bruteVerticalSeam E).verticalSeamEnergy_eq (isMinVerticalSeam_dpVerticalSeam E)

end BruteForce

end Matrix

/-! ### 5. Parallel (GPU) Row-Independent Dynamic Programming -/

namespace SeamCarving

section ParallelBacktrack

variable {m : ℕ} {R : Type*} [LinearOrder R]

/-- Simultaneous parallel computation of an `m`-column backtracking row from previous-row
cumulative costs `prev`. -/
noncomputable def parallelBacktrackStep (prev : Fin m → R) : Fin m → Fin m :=
  fun j ↦ Finset.minArgmin (Fin.adjCols j) (Fin.adjCols_nonempty j) prev

/-- Definitional unfolding of `SeamCarving.parallelBacktrackStep`. -/
theorem parallelBacktrackStep_def (prev : Fin m → R) :
    parallelBacktrackStep prev =
      fun j ↦ Finset.minArgmin (Fin.adjCols j) (Fin.adjCols_nonempty j) prev := rfl

@[simp, grind =]
theorem parallelBacktrackStep_apply (prev : Fin m → R) (j : Fin m) :
    parallelBacktrackStep prev j =
      Finset.minArgmin (Fin.adjCols j) (Fin.adjCols_nonempty j) prev := rfl

end ParallelBacktrack

section ParallelRow

variable {m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]

/-- Simultaneous parallel update of an `m`-column cost row from current-row energies `eRow` and
previous-row cumulative costs `prev`. -/
def parallelRowStep (eRow prev : Fin m → R) : Fin m → R :=
  fun j ↦ eRow j + (Fin.adjCols j).inf' (Fin.adjCols_nonempty j) prev

/-- Definitional unfolding of `SeamCarving.parallelRowStep`. -/
theorem parallelRowStep_def (eRow prev : Fin m → R) :
    parallelRowStep eRow prev =
      fun j ↦ eRow j + (Fin.adjCols j).inf' (Fin.adjCols_nonempty j) prev := rfl

@[simp, grind =]
theorem parallelRowStep_apply (eRow prev : Fin m → R) (j : Fin m) :
    parallelRowStep eRow prev j = eRow j + (Fin.adjCols j).inf' (Fin.adjCols_nonempty j) prev :=
  rfl

/-- Each parallel backtracking entry `parallelBacktrackStep prev j` connects `j` to
`parallelRowStep` via `eRow j + prev (parallelBacktrackStep prev j)`. -/
theorem parallelRowStep_eq_add_parallelBacktrackStep (eRow prev : Fin m → R) (j : Fin m) :
    parallelRowStep eRow prev j = eRow j + prev (parallelBacktrackStep prev j) := by
  rw [parallelRowStep_apply, parallelBacktrackStep_apply,
    Finset.apply_minArgmin (Fin.adjCols j) (Fin.adjCols_nonempty j) prev]

/-- Three-neighbor locality and intra-row independence: `parallelRowStep eRow prev j` depends on
`prev` exclusively through `Fin.adjCols j` and is completely independent of all other columns in the
current row. -/
theorem parallelRowStep_congr_adjCols (eRow : Fin m → R) {prev₁ prev₂ : Fin m → R} {j : Fin m}
    (h : ∀ k ∈ Fin.adjCols j, prev₁ k = prev₂ k) :
    parallelRowStep eRow prev₁ j = parallelRowStep eRow prev₂ j := by
  rw [parallelRowStep_apply, parallelRowStep_apply]
  congr 1
  exact le_antisymm
    (Finset.le_inf' _ _ fun k hk ↦ (Finset.inf'_le _ hk).trans_eq (h k hk))
    (Finset.le_inf' _ _ fun k hk ↦ (Finset.inf'_le _ hk).trans_eq (h k hk).symm)

/-- Sequential left-to-right column loop updating a mutable row buffer initialized to `init` across
columns `0, …, m - 1` via `Fin.foldl`. -/
def seqRowFill (eRow prev init : Fin m → R) : Fin m → R :=
  Fin.foldl m
    (fun buf j ↦
      Function.update buf j (eRow j + (Fin.adjCols j).inf' (Fin.adjCols_nonempty j) prev))
    init

/-- Definitional unfolding of `SeamCarving.seqRowFill`. -/
theorem seqRowFill_def (eRow prev init : Fin m → R) :
    seqRowFill eRow prev init =
      Fin.foldl m
        (fun buf j ↦
          Function.update buf j (eRow j + (Fin.adjCols j).inf' (Fin.adjCols_nonempty j) prev))
        init := rfl

private lemma foldl_update_prefix_apply {m : ℕ} {α : Type*} (val init : Fin m → α) :
    ∀ (k : ℕ) (hk : k ≤ m) (j : Fin m), j.1 < k →
      Fin.foldl k
        (fun buf (i : Fin k) ↦
          Function.update buf ⟨i.1, i.2.trans_le hk⟩ (val ⟨i.1, i.2.trans_le hk⟩))
        init j = val j
  | 0, _, _, hj => by omega
  | k + 1, hk, j, hj => by
    rw [Fin.foldl_succ_last]
    simp only [Fin.val_last, Fin.val_castSucc]
    by_cases hjk : j = ⟨k, hk⟩
    · subst hjk; exact Function.update_self _ _ _
    · rw [Function.update_of_ne hjk]
      have hlt : j.1 < k := by
        have hne : j.1 ≠ k := fun hv ↦ hjk (Fin.ext hv)
        omega
      exact foldl_update_prefix_apply val init k (Nat.le_of_succ_le hk) j hlt

/-- Sequential vs. parallel row equivalence: for every initial buffer `init : Fin m → R`,
sequentially filling the row left-to-right produces the exact same row vector as the simultaneous
parallel map `parallelRowStep eRow prev`. -/
theorem seqRowFill_eq_parallelRowStep (eRow prev init : Fin m → R) :
    seqRowFill eRow prev init = parallelRowStep eRow prev :=
  funext fun j ↦ foldl_update_prefix_apply (parallelRowStep eRow prev) init m le_rfl j j.2

end ParallelRow

end SeamCarving

namespace Matrix

section ParallelDP

variable {n m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R] (E : Matrix (Fin n) (Fin m) R)

/-- Row-wise GPU-parallelized cumulative cost recurrence iterating `SeamCarving.parallelRowStep`. -/
def gpuCostRow : ∀ (r : ℕ), r < n → Fin m → R
  | 0, hr => E ⟨0, hr⟩
  | r + 1, hr =>
      SeamCarving.parallelRowStep (E ⟨r + 1, hr⟩) (gpuCostRow r (Nat.lt_of_succ_lt hr))

/-- Cumulative cost table produced by iterating `SeamCarving.parallelRowStep` row-by-row from top
to bottom. -/
def gpuCostTable : Matrix (Fin n) (Fin m) R :=
  Matrix.of fun i j ↦ gpuCostRow E i.1 i.2 j

@[simp, grind =]
theorem gpuCostTable_zero (hn : 0 < n) (j : Fin m) : gpuCostTable E ⟨0, hn⟩ j = E ⟨0, hn⟩ j := rfl

@[simp, grind =]
theorem gpuCostTable_succ {r : ℕ} (hr : r + 1 < n) (j : Fin m) :
    gpuCostTable E ⟨r + 1, hr⟩ j =
      SeamCarving.parallelRowStep (E ⟨r + 1, hr⟩)
        (gpuCostTable E ⟨r, Nat.lt_of_succ_lt hr⟩) j := rfl

/-- The GPU parallel row-iteration cost table is identically equal to the sequential dynamic
programming cost table `dpCostTable E`. -/
@[simp, grind =]
theorem gpuCostTable_eq_dpCostTable : gpuCostTable E = dpCostTable E := by
  ext ⟨r, hr⟩ j
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    rw [gpuCostTable_succ, SeamCarving.parallelRowStep_apply, dpCostTable_succ]
    have hrow : gpuCostTable E ⟨r, Nat.lt_of_succ_lt hr⟩ =
        dpCostTable E ⟨r, Nat.lt_of_succ_lt hr⟩ :=
      funext fun k ↦ ih (Nat.lt_of_succ_lt hr) k
    rw [hrow]

end ParallelDP

end Matrix

/-! ### 6. Greedy Seam Carving and Concrete `3 × 3` Image Suboptimality Counterexample -/

namespace Matrix

section GreedyPredicate

variable {n m : ℕ} {R : Type*} [LinearOrder R]

/-- Tie-breaking-agnostic predicate characterizing any vertical seam produced by the bottom-up
row-local greedy strategy on `E`: `s` is a vertical seam whose bottom pixel minimizes `E` on row
`n - 1` and whose pixel in each row `i` (`i + 1 < n`) minimizes `E i` over `Fin.adjCols (s (i +
1))`. -/
def IsGreedyVerticalSeam (E : Matrix (Fin n) (Fin m) R) (s : Fin n → Fin m) : Prop :=
  IsVerticalSeam s ∧
    (∀ hn : 0 < n,
      let iLast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      E iLast (s iLast) = Finset.univ.inf' ⟨s iLast, Finset.mem_univ _⟩ (E iLast)) ∧
    ∀ (i : Fin n) (hi : i.1 + 1 < n),
      E i (s i) =
        (Fin.adjCols (s ⟨i.1 + 1, hi⟩)).inf' (Fin.adjCols_nonempty (s ⟨i.1 + 1, hi⟩)) (E i)

/-- Definitional unfolding of `Matrix.IsGreedyVerticalSeam`. -/
theorem isGreedyVerticalSeam_def (E : Matrix (Fin n) (Fin m) R) (s : Fin n → Fin m) :
    IsGreedyVerticalSeam E s =
      (IsVerticalSeam s ∧
        (∀ hn : 0 < n,
          let iLast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
          E iLast (s iLast) = Finset.univ.inf' ⟨s iLast, Finset.mem_univ _⟩ (E iLast)) ∧
        ∀ (i : Fin n) (hi : i.1 + 1 < n),
          E i (s i) =
            (Fin.adjCols (s ⟨i.1 + 1, hi⟩)).inf'
              (Fin.adjCols_nonempty (s ⟨i.1 + 1, hi⟩)) (E i)) := rfl

@[simp, grind =]
theorem isGreedyVerticalSeam_iff {E : Matrix (Fin n) (Fin m) R} {s : Fin n → Fin m} :
    IsGreedyVerticalSeam E s ↔
      IsVerticalSeam s ∧
        (∀ hn : 0 < n,
          let iLast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
          E iLast (s iLast) = Finset.univ.inf' ⟨s iLast, Finset.mem_univ _⟩ (E iLast)) ∧
        ∀ (i : Fin n) (hi : i.1 + 1 < n),
          E i (s i) =
            (Fin.adjCols (s ⟨i.1 + 1, hi⟩)).inf'
              (Fin.adjCols_nonempty (s ⟨i.1 + 1, hi⟩)) (E i) := Iff.rfl

end GreedyPredicate

section GreedySelector

variable {n m : ℕ} {R : Type*} [NeZero m] [LinearOrder R] (E : Matrix (Fin n) (Fin m) R)

/-- Bottom-up greedy column trace indexed by the number `d` of upward steps from row `n - 1`. -/
noncomputable def greedyStepUp : ∀ (d : ℕ), d < n → Fin m
  | 0, hd =>
      Finset.minArgmin Finset.univ Finset.univ_nonempty (E ⟨n - 1, Nat.sub_lt hd zero_lt_one⟩)
  | d + 1, hd =>
      let prev := greedyStepUp d (Nat.lt_of_succ_lt hd)
      Finset.minArgmin (Fin.adjCols prev) (Fin.adjCols_nonempty prev)
        (E ⟨n - 1 - (d + 1), by omega⟩)

private lemma greedyStepUp_congr {d₁ d₂ : ℕ} (h : d₁ = d₂) (hd₁ : d₁ < n) (hd₂ : d₂ < n) :
    greedyStepUp E d₁ hd₁ = greedyStepUp E d₂ hd₂ := by subst h; rfl

/-- Greedy vertical seam on an `n × m` energy matrix `E` (`[NeZero m]`), selecting the leftmost
minimum-energy pixel on the bottom row `n - 1` and stepping upward from row `i + 1` to row `i` via
`minArgmin` of `E i` on `Fin.adjCols (s (i + 1))`. -/
noncomputable def greedyVerticalSeam : Fin n → Fin m :=
  fun i ↦ greedyStepUp E (n - 1 - i.1) (by omega)

/-- Bottom-row initialization of `Matrix.greedyVerticalSeam`: at row `n - 1`, it selects the
leftmost global minimizer of `E ⟨n - 1, _⟩`. -/
theorem greedyVerticalSeam_last (hn : 0 < n) :
    greedyVerticalSeam E ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
      Finset.minArgmin Finset.univ Finset.univ_nonempty (E ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := by
  change greedyStepUp E (n - 1 - (n - 1)) _ = _
  rw [greedyStepUp_congr E (Nat.sub_self (n - 1)) _ hn]
  rfl

/-- Row-to-row greedy step of `Matrix.greedyVerticalSeam`: for every row `i` with `i + 1 < n`,
`greedyVerticalSeam E i` selects the leftmost minimizer of `E i` across the adjacent columns of
`greedyVerticalSeam E ⟨i + 1, hi⟩`. -/
theorem greedyVerticalSeam_step (i : Fin n) (hi : i.1 + 1 < n) :
    greedyVerticalSeam E i =
      Finset.minArgmin (Fin.adjCols (greedyVerticalSeam E ⟨i.1 + 1, hi⟩))
        (Fin.adjCols_nonempty (greedyVerticalSeam E ⟨i.1 + 1, hi⟩)) (E i) := by
  have hd_eq : n - 1 - i.1 = (n - 1 - (i.1 + 1)) + 1 := by omega
  have hrow_eq : (⟨n - 1 - ((n - 1 - (i.1 + 1)) + 1), by omega⟩ : Fin n) = i := by
    ext; simp only; omega
  change greedyStepUp E (n - 1 - i.1) _ = _
  rw [greedyStepUp_congr E hd_eq _ (by omega)]
  dsimp only [greedyStepUp]
  rw [hrow_eq]
  rfl

/-- `greedyVerticalSeam E` is always a valid vertical seam. -/
theorem isVerticalSeam_greedyVerticalSeam : IsVerticalSeam (greedyVerticalSeam E) := by
  rw [isVerticalSeam_iff_mem_adjCols]
  intro i hi
  rw [Fin.mem_adjCols_comm, greedyVerticalSeam_step E i hi]
  exact Finset.minArgmin_mem _ _ _

/-- `greedyVerticalSeam E` satisfies `Matrix.IsGreedyVerticalSeam`. -/
theorem isGreedyVerticalSeam_greedyVerticalSeam :
    IsGreedyVerticalSeam E (greedyVerticalSeam E) := by
  rw [isGreedyVerticalSeam_iff]
  refine ⟨isVerticalSeam_greedyVerticalSeam E, fun hn ↦ ?_, fun i hi ↦ ?_⟩
  · dsimp only
    rw [greedyVerticalSeam_last E hn]
    exact Finset.apply_minArgmin _ _ (E ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
  · rw [greedyVerticalSeam_step E i hi]
    exact Finset.apply_minArgmin _ _ (E i)

end GreedySelector

/-- Dynamic programming always achieves cumulative seam energy less than or equal to the greedy
vertical seam. -/
theorem dpVerticalSeam_energy_le_greedyVerticalSeam_energy {n m : ℕ} {R : Type*}
    [NeZero m] [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    (E : Matrix (Fin n) (Fin m) R) :
    verticalSeamEnergy E (dpVerticalSeam E) ≤ verticalSeamEnergy E (greedyVerticalSeam E) :=
  (isMinVerticalSeam_dpVerticalSeam E).2 (greedyVerticalSeam E)
    (isVerticalSeam_greedyVerticalSeam E)

/-- For any greedy vertical seam `s` whose column `j = s ⟨i + 1, hi⟩` at row `i + 1` is interior
(`0 < j` and `j + 1 < m`), the two-row local energy sum `E ⟨i + 1, hi⟩ j + E i (s i)` equals
`E ⟨i + 1, hi⟩ j` plus the three-way minimum of `E i` across `j - 1`, `j`, and `j + 1`. -/
theorem IsGreedyVerticalSeam.twoRow_energy_of_interior {n m : ℕ} {R : Type*}
    [AddCommMonoid R] [LinearOrder R] {E : Matrix (Fin n) (Fin m) R} {s : Fin n → Fin m}
    (hs : IsGreedyVerticalSeam E s) (i : Fin n) (hi : i.1 + 1 < n)
    (hj0 : 0 < (s ⟨i.1 + 1, hi⟩).1) (hjm : (s ⟨i.1 + 1, hi⟩).1 + 1 < m) :
    E ⟨i.1 + 1, hi⟩ (s ⟨i.1 + 1, hi⟩) + E i (s i) =
      E ⟨i.1 + 1, hi⟩ (s ⟨i.1 + 1, hi⟩) +
        min (E i ⟨(s ⟨i.1 + 1, hi⟩).1 - 1, by omega⟩)
          (min (E i (s ⟨i.1 + 1, hi⟩)) (E i ⟨(s ⟨i.1 + 1, hi⟩).1 + 1, hjm⟩)) := by
  rw [(isGreedyVerticalSeam_iff.mp hs).2.2 i hi,
    Fin.inf'_adjCols_eq_of_interior (s ⟨i.1 + 1, hi⟩) hj0 hjm (E i)]

end Matrix

namespace SeamCarving

/-- Concrete `3 × 3` real image with rows `(0, 0, 100)`, `(0, 0, 4)`, and `(0, 2, 4)` witnessing
that bottom-up row-local greedy seam selection is strictly suboptimal under the discrete `e1`
dual-gradient energy map regardless of tie-breaking. -/
def greedySuboptimalImage : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 2 => 100
    | 1, 2 => 4
    | 2, 1 => 2
    | 2, 2 => 4
    | _, _ => 0

/-- Definitional unfolding of `SeamCarving.greedySuboptimalImage`. -/
theorem greedySuboptimalImage_def :
    greedySuboptimalImage = Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 2 => 100
      | 1, 2 => 4
      | 2, 1 => 2
      | 2, 2 => 4
      | _, _ => 0 := rfl

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨_ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma col_eq_two_of_mem_adjCols_two {f : Fin 3 → ℝ} {c : Fin 3}
    (hmem : c ∈ Fin.adjCols (2 : Fin 3)) (hle : f c ≤ f 2) (hgt : f 2 < f 1) : c = 2 := by
  rcases fin3_cases c with rfl | rfl | rfl
  · rw [Fin.mem_adjCols] at hmem; norm_num at hmem
  · linarith
  · rfl

private lemma l1GradientEnergy_greedySuboptimalImage_values :
    Matrix.l1GradientEnergy greedySuboptimalImage 0 0 = 0 ∧
      Matrix.l1GradientEnergy greedySuboptimalImage 0 1 = 100 ∧
      Matrix.l1GradientEnergy greedySuboptimalImage 0 2 = 96 ∧
      Matrix.l1GradientEnergy greedySuboptimalImage 1 0 = 0 ∧
      Matrix.l1GradientEnergy greedySuboptimalImage 1 1 = 6 ∧
      Matrix.l1GradientEnergy greedySuboptimalImage 1 2 = 0 ∧
      Matrix.l1GradientEnergy greedySuboptimalImage 2 0 = 2 ∧
      Matrix.l1GradientEnergy greedySuboptimalImage 2 1 = 2 ∧
      Matrix.l1GradientEnergy greedySuboptimalImage 2 2 = 0 := by
  have hclamp0 : Fin.clampSucc (0 : Fin 3) = 1 := Fin.clampSucc_of_lt 0 (by decide)
  have hclamp1 : Fin.clampSucc (1 : Fin 3) = 2 := Fin.clampSucc_of_lt 1 (by decide)
  have hclamp2 : Fin.clampSucc (2 : Fin 3) = 2 := Fin.clampSucc_eq_self_of_le 2 (by decide)
  simp only [Matrix.l1GradientEnergy_apply, hclamp0, hclamp1, hclamp2, greedySuboptimalImage_def,
    Matrix.of_apply, Real.norm_eq_abs]
  norm_num

/-- Every greedy vertical seam `s` of `Matrix.l1GradientEnergy greedySuboptimalImage` (under any
tie-breaking rule) is forced into the rightmost constant path `fun _ ↦ 2`. -/
theorem eq_const_two_of_isGreedy_suboptimalImage {s : Fin 3 → Fin 3}
    (hs : Matrix.IsGreedyVerticalSeam (Matrix.l1GradientEnergy greedySuboptimalImage) s) :
    s = fun _ ↦ 2 := by
  obtain ⟨_, h01, h02, _, h11, h12, h20, h21, h22⟩ :=
    l1GradientEnergy_greedySuboptimalImage_values
  obtain ⟨hseam, hbot, hstep⟩ := Matrix.isGreedyVerticalSeam_iff.mp hs
  have hs2_le : Matrix.l1GradientEnergy greedySuboptimalImage 2 (s 2) ≤
      Matrix.l1GradientEnergy greedySuboptimalImage 2 2 := by
    have hb := hbot (by decide)
    dsimp only at hb
    have hidx : (⟨3 - 1, Nat.sub_lt (by decide) zero_lt_one⟩ : Fin 3) = 2 := rfl
    rw [hidx] at hb
    exact hb.trans_le (Finset.inf'_le _ (Finset.mem_univ 2))
  have hs2 : s 2 = 2 := by
    rcases fin3_cases (s 2) with h | h | h
    · rw [h] at hs2_le; linarith
    · rw [h] at hs2_le; linarith
    · exact h
  have h2_mem2 : (2 : Fin 3) ∈ Fin.adjCols (2 : Fin 3) := Fin.self_mem_adjCols 2
  have hs1 : s 1 = 2 := by
    have h12_mem := Matrix.isVerticalSeam_iff_mem_adjCols.mp hseam 1 (by decide)
    have hst := hstep 1 (by decide)
    have hidx : (⟨(1 : Fin 3).1 + 1, by decide⟩ : Fin 3) = 2 := rfl
    rw [hidx, hs2, Fin.mem_adjCols_comm] at h12_mem
    rw [hidx, hs2] at hst
    exact col_eq_two_of_mem_adjCols_two h12_mem (hst.trans_le (Finset.inf'_le _ h2_mem2))
      (by linarith)
  have hs0 : s 0 = 2 := by
    have h01_mem := Matrix.isVerticalSeam_iff_mem_adjCols.mp hseam 0 (by decide)
    have hst := hstep 0 (by decide)
    have hidx : (⟨(0 : Fin 3).1 + 1, by decide⟩ : Fin 3) = 1 := rfl
    rw [hidx, hs1, Fin.mem_adjCols_comm] at h01_mem
    rw [hidx, hs1] at hst
    exact col_eq_two_of_mem_adjCols_two h01_mem (hst.trans_le (Finset.inf'_le _ h2_mem2))
      (by linarith)
  funext i
  rcases fin3_cases i with rfl | rfl | rfl
  · exact hs0
  · exact hs1
  · exact hs2

/-- Every greedy vertical seam `s` of `Matrix.l1GradientEnergy greedySuboptimalImage` has cumulative
energy `96`. -/
theorem verticalSeamEnergy_of_isGreedy_suboptimalImage {s : Fin 3 → Fin 3}
    (hs : Matrix.IsGreedyVerticalSeam (Matrix.l1GradientEnergy greedySuboptimalImage) s) :
    Matrix.verticalSeamEnergy (Matrix.l1GradientEnergy greedySuboptimalImage) s = 96 := by
  obtain ⟨_, _, h02, _, _, h12, _, _, h22⟩ := l1GradientEnergy_greedySuboptimalImage_values
  rw [eq_const_two_of_isGreedy_suboptimalImage hs, Matrix.verticalSeamEnergy_def,
    Fin.sum_univ_three, h02, h12, h22]
  norm_num

/-- The leftmost constant vertical seam `fun _ ↦ 0` has cumulative energy `2` on
`Matrix.l1GradientEnergy greedySuboptimalImage`. -/
theorem verticalSeamEnergy_const_zero_suboptimalImage :
    Matrix.verticalSeamEnergy (Matrix.l1GradientEnergy greedySuboptimalImage) (fun _ ↦ 0) = 2 := by
  obtain ⟨h00, _, _, h10, _, _, h20, _, _⟩ := l1GradientEnergy_greedySuboptimalImage_values
  rw [Matrix.verticalSeamEnergy_def, Fin.sum_univ_three, h00, h10, h20]
  norm_num

/-- On `Matrix.l1GradientEnergy greedySuboptimalImage`, the optimal DP vertical seam has cumulative
energy at most `2`, strictly below `96`. -/
theorem dpVerticalSeam_energy_le_two_suboptimalImage :
    Matrix.verticalSeamEnergy (Matrix.l1GradientEnergy greedySuboptimalImage)
      (Matrix.dpVerticalSeam (Matrix.l1GradientEnergy greedySuboptimalImage)) ≤ 2 :=
  ((Matrix.isMinVerticalSeam_dpVerticalSeam _).2 (fun _ ↦ 0)
    (Matrix.isVerticalSeam_const 0)).trans_eq verticalSeamEnergy_const_zero_suboptimalImage

/-- No greedy vertical seam of `Matrix.l1GradientEnergy greedySuboptimalImage` (under any
tie-breaking choice) is a minimum-energy vertical seam. -/
theorem not_isMinVerticalSeam_of_isGreedy_suboptimalImage (s : Fin 3 → Fin 3)
    (hs : Matrix.IsGreedyVerticalSeam (Matrix.l1GradientEnergy greedySuboptimalImage) s) :
    ¬ Matrix.IsMinVerticalSeam (Matrix.l1GradientEnergy greedySuboptimalImage) s := by
  intro hmin
  have hle := hmin.2 (fun _ ↦ 0) (Matrix.isVerticalSeam_const 0)
  rw [verticalSeamEnergy_of_isGreedy_suboptimalImage hs,
    verticalSeamEnergy_const_zero_suboptimalImage] at hle
  norm_num at hle

/-- `Matrix.greedyVerticalSeam (Matrix.l1GradientEnergy greedySuboptimalImage)` is strictly
suboptimal. -/
theorem not_isMinVerticalSeam_greedyVerticalSeam_suboptimalImage :
    ¬ Matrix.IsMinVerticalSeam (Matrix.l1GradientEnergy greedySuboptimalImage)
        (Matrix.greedyVerticalSeam (Matrix.l1GradientEnergy greedySuboptimalImage)) :=
  not_isMinVerticalSeam_of_isGreedy_suboptimalImage _
    (Matrix.isGreedyVerticalSeam_greedyVerticalSeam _)

end SeamCarving

end Papers.arxiv_2410_21207
