module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Cashman, Steven J. Miller, Jenna
   Shuffleton, Daeyoung Son, "Black Hole Zeckendorf Games", arXiv:2409.10981,
   https://arxiv.org/abs/2409.10981. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ImpartialGame.ZeckendorfGame
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# The $F_m$ Black Hole Zeckendorf Decomposition Game: Boards, Moves, Playability, and Confluence

This module formalizes the board carriers, decomposition rules, monovariants, finite playability,
and terminal Zeckendorf confluence of the $F_m$ Black Hole Zeckendorf game from Section 2 and the
$F_1$ impossibility remark of Section 3 of Cashman, Miller, Shuffleton, and Son, *Black Hole
Zeckendorf Games* (`arXiv:2409.10981`), built on `Digraph` and
`PaperLib.Combinatorics.ImpartialGame.ZeckendorfGame`:

1. **Board embeddings, truncations, and Fibonacci weights**:
   `toFinsupp`, `truncateFinsupp`, `colPiece`, and `boardWeight` on the `(m - 1)`-column board
   carrier `Fin (m - 1) → ℕ`, where column `i` represents the paper's $F_{i+1}$ column of weight
   `Nat.fib (i.1 + 2)` and column `m - 1` is the black hole of weight `Nat.fib (m + 1)`.
2. **$F_m$ Black Hole Zeckendorf decomposition game**:
   `BlackHoleMove`, `blackHoleDigraph`, equivalence with truncated `Digraph.ZeckendorfMove` steps,
   and concrete move characterizations for $m = 1, 2, 3, 4$ (Figure 2).
3. **Monovariants, finite playability, and confluence**:
   non-increasing `boardWeight` monovariant, invariance modulo `Nat.fib (m + 1)`, well-foundedness,
   out-local finiteness, confluence of every terminal board to
   `Digraph.zeckendorfBoard (boardWeight m s₀ % Nat.fib (m + 1))`, and explicit enumerations of all
   terminal configurations for $m = 2, 3, 4$.

## Main declarations

* `Papers.arxiv_2409_10981.toFinsupp`, `Papers.arxiv_2409_10981.truncateFinsupp`,
  `Papers.arxiv_2409_10981.colPiece`, `Papers.arxiv_2409_10981.boardWeight`
* `Papers.arxiv_2409_10981.BlackHoleMove`, `Papers.arxiv_2409_10981.blackHoleDigraph`,
  `Papers.arxiv_2409_10981.blackHoleMove_iff`,
  `Papers.arxiv_2409_10981.blackHoleMove_iff_zeckendorfMove`,
  `Papers.arxiv_2409_10981.blackHoleMove_two_iff`,
  `Papers.arxiv_2409_10981.blackHoleMove_three_iff`,
  `Papers.arxiv_2409_10981.blackHoleMove_four_iff`
* `Papers.arxiv_2409_10981.blackHoleDigraph_wellFounded_flip`,
  `Papers.arxiv_2409_10981.blackHoleDigraph_isOutLocallyFinite`,
  `Papers.arxiv_2409_10981.blackHoleDigraph_terminal_eq_zeckendorfBoard`,
  `Papers.arxiv_2409_10981.f2_isSink_iff`, `Papers.arxiv_2409_10981.f3_isSink_iff`,
  `Papers.arxiv_2409_10981.f4_isSink_iff`

## Source correspondence

* `BlackHoleZeck8.27.25.tex`:
  * Section 2 decomposition rules (lines 135–145), monovariant remark (line 154), terminal outcome
    lists (line 155), and Figure 2 (`\label{fig:exgame}`, lines 164–184) — `BlackHoleMove`,
    `blackHoleDigraph`, `blackHoleMove_four_iff`, `boardWeight_le_of_adj`,
    `blackHoleDigraph_wellFounded_flip`, `blackHoleDigraph_terminal_eq_zeckendorfBoard`,
    `f2_isSink_iff`, `f3_isSink_iff`, `f4_isSink_iff`
  * Section 3 $F_1$ impossibility (line 190) — `blackHoleMove_one_false`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_10981

open Function Relation

/-! ### Board embeddings, black-hole truncation, and Fibonacci weights -/

private lemma finsupp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ℕ →₀ ℕ) (k : ℕ) :
    (∑ x ∈ s, f x) k = ∑ x ∈ s, f x k := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

/-- Additive embedding of an `(m - 1)`-column Black Hole Zeckendorf board `s : Fin (m - 1) → ℕ`
into the finitely supported infinite board `ℕ →₀ ℕ`. -/
noncomputable def toFinsupp (m : ℕ) : (Fin (m - 1) → ℕ) →+ (ℕ →₀ ℕ) where
  toFun s := ∑ i : Fin (m - 1), Finsupp.single i.1 (s i)
  map_zero' := by simp
  map_add' s₁ s₂ := by simp [Finsupp.single_add, Finset.sum_add_distrib]

/-- Definitional unfolding of `toFinsupp`. -/
theorem toFinsupp_def (m : ℕ) (s : Fin (m - 1) → ℕ) :
    toFinsupp m s = ∑ i : Fin (m - 1), Finsupp.single i.1 (s i) := rfl

/-- Evaluating `toFinsupp m s` at an active column index `i < m - 1` returns `s ⟨i, hi⟩`. -/
@[simp, grind =] theorem toFinsupp_apply_lt {m : ℕ} (s : Fin (m - 1) → ℕ) {i : ℕ}
    (hi : i < m - 1) : toFinsupp m s i = s ⟨i, hi⟩ := by
  rw [toFinsupp_def, finsupp_sum_apply]
  rw [Finset.sum_eq_single ⟨i, hi⟩]
  · simp
  · intro j _ hne
    have hval : j.1 ≠ i := fun h ↦ hne (Fin.ext h)
    simp [hval]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Evaluating `toFinsupp m s` at `(i : Fin (m - 1)).1` returns `s i`. -/
@[grind =] theorem toFinsupp_apply_fin {m : ℕ} (s : Fin (m - 1) → ℕ) (i : Fin (m - 1)) :
    toFinsupp m s i.1 = s i :=
  toFinsupp_apply_lt s i.2

/-- Evaluating `toFinsupp m s` at or beyond the black-hole column `m - 1` returns `0`. -/
@[simp, grind =] theorem toFinsupp_apply_ge {m : ℕ} (s : Fin (m - 1) → ℕ) {i : ℕ}
    (hi : m - 1 ≤ i) : toFinsupp m s i = 0 := by
  rw [toFinsupp_def, finsupp_sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : j.1 ≠ i := by omega
  simp [hne]

/-- Black-hole projection truncating an infinite board `b : ℕ →₀ ℕ` to the active columns
`Fin (m - 1)` and discarding all tokens at indices `≥ m - 1`. -/
def truncateFinsupp (m : ℕ) : (ℕ →₀ ℕ) →+ (Fin (m - 1) → ℕ) where
  toFun b i := b i.1
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Pointwise evaluation of `truncateFinsupp`. -/
@[simp, grind =] theorem truncateFinsupp_apply (m : ℕ) (b : ℕ →₀ ℕ) (i : Fin (m - 1)) :
    truncateFinsupp m b i = b i.1 := rfl

/-- `truncateFinsupp m` is a left inverse to `toFinsupp m`. -/
@[simp] theorem truncateFinsupp_toFinsupp (m : ℕ) (s : Fin (m - 1) → ℕ) :
    truncateFinsupp m (toFinsupp m s) = s := by
  ext i; simp

/-- `toFinsupp m` is injective. -/
theorem toFinsupp_injective (m : ℕ) : Injective (toFinsupp m) :=
  LeftInverse.injective (truncateFinsupp_toFinsupp m)

/-- A single token placed at column `j`, which remains on the `(m - 1)`-column board if
`j < m - 1` and vanishes into the $F_m$ black hole if `m - 1 ≤ j`. -/
def colPiece (m j : ℕ) : Fin (m - 1) → ℕ :=
  fun i ↦ if i.1 = j then 1 else 0

/-- Pointwise evaluation of `colPiece`. -/
@[simp, grind =] theorem colPiece_apply (m j : ℕ) (i : Fin (m - 1)) :
    colPiece m j i = if i.1 = j then 1 else 0 := rfl

/-- `colPiece m j` coincides with truncating `Finsupp.single j 1` at the $F_m$ black hole. -/
theorem truncateFinsupp_single_one (m j : ℕ) :
    truncateFinsupp m (Finsupp.single j 1) = colPiece m j := by
  ext i; simp [Finsupp.single_apply, eq_comm]

/-- More generally, truncating `Finsupp.single j c` yields `c • colPiece m j`. -/
@[simp] theorem truncateFinsupp_single (m j c : ℕ) :
    truncateFinsupp m (Finsupp.single j c) = c • colPiece m j := by
  ext i; simp [Finsupp.single_apply, eq_comm]

/-- A piece placed at or beyond the black-hole column `m - 1` vanishes on the board. -/
@[simp] theorem colPiece_of_le {m j : ℕ} (hj : m - 1 ≤ j) : colPiece m j = 0 := by
  ext i; have : i.1 ≠ j := by omega
  simp [this]

/-- Embedding `colPiece m j` for an active column `j < m - 1` recovers `Finsupp.single j 1`. -/
@[simp] theorem toFinsupp_colPiece_of_lt {m j : ℕ} (hj : j < m - 1) :
    toFinsupp m (colPiece m j) = Finsupp.single j 1 := by
  ext k
  by_cases hk : k < m - 1
  · simp [hk, Finsupp.single_apply, eq_comm]
  · rw [toFinsupp_apply_ge _ (i := k) (by omega), Finsupp.single_eq_of_ne (by omega)]

/-- The Fibonacci weight `∑_{i < m - 1} s(i) F_{i + 2}` of an `(m - 1)`-column board `s`. -/
def boardWeight (m : ℕ) (s : Fin (m - 1) → ℕ) : ℕ :=
  ∑ i : Fin (m - 1), s i * Nat.fib (i.1 + 2)

/-- Definitional unfolding of `boardWeight`. -/
theorem boardWeight_def (m : ℕ) (s : Fin (m - 1) → ℕ) :
    boardWeight m s = ∑ i : Fin (m - 1), s i * Nat.fib (i.1 + 2) := rfl

/-- The empty board has Fibonacci weight `0`. -/
@[simp, grind =] theorem boardWeight_zero (m : ℕ) : boardWeight m 0 = 0 := by
  simp [boardWeight_def]

/-- `boardWeight m` agrees with `Digraph.zeckendorfWeight` via `toFinsupp m`. -/
@[simp] theorem zeckendorfWeight_toFinsupp (m : ℕ) (s : Fin (m - 1) → ℕ) :
    Digraph.zeckendorfWeight (toFinsupp m s) = boardWeight m s := by
  let f : (ℕ →₀ ℕ) →+ ℕ :=
    { toFun := Digraph.zeckendorfWeight
      map_zero' := Digraph.zeckendorfWeight_zero
      map_add' := Digraph.zeckendorfWeight_add }
  have hmap : f (∑ i : Fin (m - 1), Finsupp.single i.1 (s i)) =
      ∑ i : Fin (m - 1), s i * Nat.fib (i.1 + 2) := by
    rw [map_sum]; simp [f]
  rw [toFinsupp_def, ← boardWeight_def] at *
  exact hmap

/-- `boardWeight m` is additive with respect to board addition. -/
@[simp] theorem boardWeight_add (m : ℕ) (s₁ s₂ : Fin (m - 1) → ℕ) :
    boardWeight m (s₁ + s₂) = boardWeight m s₁ + boardWeight m s₂ := by
  rw [← zeckendorfWeight_toFinsupp, map_add, Digraph.zeckendorfWeight_add,
    zeckendorfWeight_toFinsupp, zeckendorfWeight_toFinsupp]

/-- Weight of `colPiece m j` for an active column `j < m - 1`. -/
@[simp] theorem boardWeight_colPiece_of_lt {m j : ℕ} (hj : j < m - 1) :
    boardWeight m (colPiece m j) = Nat.fib (j + 2) := by
  rw [← zeckendorfWeight_toFinsupp, toFinsupp_colPiece_of_lt hj, Digraph.zeckendorfWeight_single,
    one_mul]

/-- Weight of a 1-column $F_2$ board `![a]`. -/
@[simp] theorem boardWeight_two (a : ℕ) : boardWeight 2 ![a] = a := by
  simp [boardWeight_def]

/-- Weight of a 2-column $F_3$ board `![a, b]`. -/
@[simp] theorem boardWeight_three (a b : ℕ) : boardWeight 3 ![a, b] = a + 2 * b := by
  rw [boardWeight_def, Fin.sum_univ_two]
  have hf2 : Nat.fib 2 = 1 := rfl
  have hf3 : Nat.fib 3 = 2 := rfl
  simp [hf2, hf3]; omega

/-- Weight of a 3-column $F_4$ board `![a, b, c]`. -/
@[simp] theorem boardWeight_four (a b c : ℕ) : boardWeight 4 ![a, b, c] = a + 2 * b + 3 * c := by
  rw [boardWeight_def, Fin.sum_univ_three]
  have hf2 : Nat.fib 2 = 1 := rfl
  have hf3 : Nat.fib 3 = 2 := rfl
  have hf4 : Nat.fib 4 = 3 := rfl
  simp [hf2, hf3, hf4]; omega

/-! ### The $F_m$ Black Hole Zeckendorf decomposition game -/

/-- Legal decomposition moves of the $F_m$ Black Hole Zeckendorf game on `(m - 1)` active columns,
where any output token reaching index `m - 1` ($F_m$) is removed via `colPiece`. -/
inductive BlackHoleMove (m : ℕ) : (Fin (m - 1) → ℕ) → (Fin (m - 1) → ℕ) → Prop
  /-- Merge two unit pieces in column `0` ($F_1$) into one piece in column `1` ($F_2$). -/
  | merge (r : Fin (m - 1) → ℕ) (h0 : 0 < m - 1) :
      BlackHoleMove m (r + 2 • colPiece m 0) (r + colPiece m 1)
  /-- Add one piece in column `i` and one in column `i + 1` into column `i + 2`. -/
  | add (r : Fin (m - 1) → ℕ) (i : ℕ) (hi : i + 1 < m - 1) :
      BlackHoleMove m (r + (colPiece m i + colPiece m (i + 1))) (r + colPiece m (i + 2))
  /-- Split two pieces in column `1` ($F_2$) into columns `0` ($F_1$) and `2` ($F_3$). -/
  | splitOne (r : Fin (m - 1) → ℕ) (h1 : 1 < m - 1) :
      BlackHoleMove m (r + 2 • colPiece m 1) (r + (colPiece m 0 + colPiece m 2))
  /-- Split two pieces in column `k + 2` ($F_{k+3}$) into columns `k` and `k + 3`. -/
  | splitSucc (r : Fin (m - 1) → ℕ) (k : ℕ) (hk : k + 2 < m - 1) :
      BlackHoleMove m (r + 2 • colPiece m (k + 2)) (r + (colPiece m k + colPiece m (k + 3)))

/-- Explicit four-family existential characterization of `BlackHoleMove m`. -/
theorem blackHoleMove_iff {m : ℕ} {s s' : Fin (m - 1) → ℕ} :
    BlackHoleMove m s s' ↔
      (∃ (r : Fin (m - 1) → ℕ), 0 < m - 1 ∧
        s = r + 2 • colPiece m 0 ∧ s' = r + colPiece m 1) ∨
      (∃ (r : Fin (m - 1) → ℕ) (i : ℕ), i + 1 < m - 1 ∧
        s = r + (colPiece m i + colPiece m (i + 1)) ∧ s' = r + colPiece m (i + 2)) ∨
      (∃ (r : Fin (m - 1) → ℕ), 1 < m - 1 ∧
        s = r + 2 • colPiece m 1 ∧ s' = r + (colPiece m 0 + colPiece m 2)) ∨
      (∃ (r : Fin (m - 1) → ℕ) (k : ℕ), k + 2 < m - 1 ∧
        s = r + 2 • colPiece m (k + 2) ∧ s' = r + (colPiece m k + colPiece m (k + 3))) := by
  constructor
  · intro h
    cases h with
    | merge r h0 => exact .inl ⟨r, h0, rfl, rfl⟩
    | add r i hi => exact .inr (.inl ⟨r, i, hi, rfl, rfl⟩)
    | splitOne r h1 => exact .inr (.inr (.inl ⟨r, h1, rfl, rfl⟩))
    | splitSucc r k hk => exact .inr (.inr (.inr ⟨r, k, hk, rfl, rfl⟩))
  · rintro (⟨r, h0, rfl, rfl⟩ | ⟨r, i, hi, rfl, rfl⟩ | ⟨r, h1, rfl, rfl⟩ | ⟨r, k, hk, rfl, rfl⟩)
    · exact .merge r h0
    · exact .add r i hi
    · exact .splitOne r h1
    · exact .splitSucc r k hk

/-- Impartial normal-play game digraph of the $F_m$ Black Hole Zeckendorf decomposition game. -/
def blackHoleDigraph (m : ℕ) : Digraph (Fin (m - 1) → ℕ) where
  Adj := BlackHoleMove m

/-- Definitional unfolding of `blackHoleDigraph`. -/
theorem blackHoleDigraph_def (m : ℕ) : blackHoleDigraph m = ⟨BlackHoleMove m⟩ := rfl

/-- Adjacency in `blackHoleDigraph m` is `BlackHoleMove m`. -/
@[simp, grind =] theorem blackHoleDigraph_adj (m : ℕ) (s s' : Fin (m - 1) → ℕ) :
    (blackHoleDigraph m).Adj s s' ↔ BlackHoleMove m s s' := .rfl

/-- Exact bridge between `BlackHoleMove m` and `Digraph.ZeckendorfMove` followed by black-hole
truncation at index `m - 1`. -/
theorem blackHoleMove_iff_zeckendorfMove {m : ℕ} {s s' : Fin (m - 1) → ℕ} :
    BlackHoleMove m s s' ↔
      ∃ b' : ℕ →₀ ℕ, Digraph.ZeckendorfMove (toFinsupp m s) b' ∧ s' = truncateFinsupp m b' := by
  constructor
  · intro h
    cases h with
    | merge r h0 =>
      refine ⟨toFinsupp m r + Finsupp.single 1 1, ?_, by simp⟩
      have h2 : toFinsupp m (r + 2 • colPiece m 0) = toFinsupp m r + Finsupp.single 0 2 := by
        rw [map_add, map_nsmul, toFinsupp_colPiece_of_lt h0]
        ext k; simp [Finsupp.single_apply]
      rw [h2]; exact .merge _
    | add r i hi =>
      refine ⟨toFinsupp m r + Finsupp.single (i + 2) 1, ?_, by simp⟩
      have h2 : toFinsupp m (r + (colPiece m i + colPiece m (i + 1))) =
          toFinsupp m r + (Finsupp.single i 1 + Finsupp.single (i + 1) 1) := by
        rw [map_add, map_add, toFinsupp_colPiece_of_lt (by omega), toFinsupp_colPiece_of_lt hi]
      rw [h2]; exact .add _ i
    | splitOne r h1 =>
      refine ⟨toFinsupp m r + (Finsupp.single 0 1 + Finsupp.single 2 1), ?_, by simp⟩
      have h2 : toFinsupp m (r + 2 • colPiece m 1) = toFinsupp m r + Finsupp.single 1 2 := by
        rw [map_add, map_nsmul, toFinsupp_colPiece_of_lt h1]
        ext k; simp [Finsupp.single_apply]
      rw [h2]; exact .splitOne _
    | splitSucc r k hk =>
      refine ⟨toFinsupp m r + (Finsupp.single k 1 + Finsupp.single (k + 3) 1), ?_, by simp⟩
      have h2 : toFinsupp m (r + 2 • colPiece m (k + 2)) =
          toFinsupp m r + Finsupp.single (k + 2) 2 := by
        rw [map_add, map_nsmul, toFinsupp_colPiece_of_lt hk]
        ext j; simp [Finsupp.single_apply]
      rw [h2]; exact .splitSucc _ k
  · rintro ⟨b', hb', rfl⟩
    rw [Digraph.zeckendorfMove_iff] at hb'
    rcases hb' with ⟨r, hr, rfl⟩ | ⟨r, i, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, k, hr, rfl⟩
    · have h0 : 0 < m - 1 := by
        by_contra hle
        have := congr_arg (fun f : ℕ →₀ ℕ ↦ f 0) hr
        rw [toFinsupp_apply_ge s (i := 0) (by omega)] at this
        simp at this
      have hs : s = truncateFinsupp m r + 2 • colPiece m 0 := by
        have := congr_arg (truncateFinsupp m) hr; simpa using this
      rw [hs, map_add, truncateFinsupp_single_one]
      exact .merge (truncateFinsupp m r) h0
    · have hi : i + 1 < m - 1 := by
        by_contra hle
        have := congr_arg (fun f : ℕ →₀ ℕ ↦ f (i + 1)) hr
        rw [toFinsupp_apply_ge s (i := i + 1) (by omega)] at this
        simp at this
      have hs : s = truncateFinsupp m r + (colPiece m i + colPiece m (i + 1)) := by
        have := congr_arg (truncateFinsupp m) hr; simpa [map_add] using this
      rw [hs, map_add, truncateFinsupp_single_one]
      exact .add (truncateFinsupp m r) i hi
    · have h1 : 1 < m - 1 := by
        by_contra hle
        have := congr_arg (fun f : ℕ →₀ ℕ ↦ f 1) hr
        rw [toFinsupp_apply_ge s (i := 1) (by omega)] at this
        simp at this
      have hs : s = truncateFinsupp m r + 2 • colPiece m 1 := by
        have := congr_arg (truncateFinsupp m) hr; simpa using this
      rw [hs, map_add, map_add, truncateFinsupp_single_one, truncateFinsupp_single_one]
      exact .splitOne (truncateFinsupp m r) h1
    · have hk : k + 2 < m - 1 := by
        by_contra hle
        have := congr_arg (fun f : ℕ →₀ ℕ ↦ f (k + 2)) hr
        rw [toFinsupp_apply_ge s (i := k + 2) (by omega)] at this
        simp at this
      have hs : s = truncateFinsupp m r + 2 • colPiece m (k + 2) := by
        have := congr_arg (truncateFinsupp m) hr; simpa using this
      rw [hs, map_add, map_add, truncateFinsupp_single_one, truncateFinsupp_single_one]
      exact .splitSucc (truncateFinsupp m r) k hk

/-- Section 3 (line 190): No decomposition move exists when the black hole is on $F_1$ (`m = 1`). -/
@[simp] theorem blackHoleMove_one_false (s s' : Fin 0 → ℕ) : ¬ BlackHoleMove 1 s s' := by
  rw [blackHoleMove_iff]
  rintro (⟨_, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, h, -⟩ | ⟨_, _, h, -⟩) <;> omega

/-- Explicit move characterization for the $F_2$ Black Hole Zeckendorf game (`m = 2`). -/
theorem blackHoleMove_two_iff {a : ℕ} {s' : Fin 1 → ℕ} :
    BlackHoleMove 2 ![a] s' ↔ 2 ≤ a ∧ s' = ![a - 2] := by
  rw [blackHoleMove_iff]
  constructor
  · rintro (⟨r, _, hs, rfl⟩ | ⟨_, _, hi, -⟩ | ⟨_, h1, -⟩ | ⟨_, _, hk, -⟩)
    · have h0 := congr_fun hs 0
      simp only [Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, colPiece_apply, Fin.val_zero,
        ↓reduceIte, smul_eq_mul, mul_one] at h0
      refine ⟨by omega, funext fun j ↦ ?_⟩
      fin_cases j; simp; omega
    · omega
    · omega
    · omega
  · rintro ⟨ha, rfl⟩
    refine .inl ⟨![a - 2], by decide, ?_, ?_⟩
    · ext j; fin_cases j; simp; omega
    · ext j; fin_cases j; simp

/-- Explicit 3-move characterization (`M`, `A_1`, `S_2`) for the $F_3$ Black Hole Zeckendorf game
(`m = 3`). -/
theorem blackHoleMove_three_iff {a b : ℕ} {s' : Fin 2 → ℕ} :
    BlackHoleMove 3 ![a, b] s' ↔
      (2 ≤ a ∧ s' = ![a - 2, b + 1]) ∨
      (1 ≤ a ∧ 1 ≤ b ∧ s' = ![a - 1, b - 1]) ∨
      (2 ≤ b ∧ s' = ![a + 1, b - 2]) := by
  rw [blackHoleMove_iff]
  constructor
  · rintro (⟨r, _, hs, rfl⟩ | ⟨r, i, hi, hs, rfl⟩ | ⟨r, _, hs, rfl⟩ | ⟨_, _, hk, -⟩)
    · have h0 := congr_fun hs 0; have h1 := congr_fun hs 1; simp at h0 h1
      refine .inl ⟨by omega, funext fun j ↦ ?_⟩; fin_cases j <;> simp <;> omega
    · have hi0 : i = 0 := by omega
      subst hi0
      have h0 := congr_fun hs 0; have h1 := congr_fun hs 1; simp at h0 h1
      refine .inr (.inl ⟨by omega, by omega, funext fun j ↦ ?_⟩); fin_cases j <;> simp <;> omega
    · have h0 := congr_fun hs 0; have h1 := congr_fun hs 1; simp at h0 h1
      refine .inr (.inr ⟨by omega, funext fun j ↦ ?_⟩); fin_cases j <;> simp <;> omega
    · omega
  · rintro (⟨ha, rfl⟩ | ⟨ha, hb, rfl⟩ | ⟨hb, rfl⟩)
    · refine .inl ⟨![a - 2, b], by decide, ?_, by ext j; fin_cases j <;> simp⟩
      ext j; fin_cases j <;> simp; omega
    · refine .inr (.inl ⟨![a - 1, b - 1], 0, by decide, ?_, by ext j; fin_cases j <;> simp⟩)
      ext j; fin_cases j <;> simp <;> omega
    · refine .inr (.inr (.inl ⟨![a, b - 2], by decide, ?_, by ext j; fin_cases j <;> simp⟩))
      ext j; fin_cases j <;> simp; omega

/-- Explicit 5-move characterization (`M`, `A_1`, `A_2`, `S_2`, `S_3` of Figure 2) for the $F_4$
Black Hole Zeckendorf game (`m = 4`). -/
theorem blackHoleMove_four_iff {a b c : ℕ} {s' : Fin 3 → ℕ} :
    BlackHoleMove 4 ![a, b, c] s' ↔
      (2 ≤ a ∧ s' = ![a - 2, b + 1, c]) ∨
      (1 ≤ a ∧ 1 ≤ b ∧ s' = ![a - 1, b - 1, c + 1]) ∨
      (1 ≤ b ∧ 1 ≤ c ∧ s' = ![a, b - 1, c - 1]) ∨
      (2 ≤ b ∧ s' = ![a + 1, b - 2, c + 1]) ∨
      (2 ≤ c ∧ s' = ![a + 1, b, c - 2]) := by
  rw [blackHoleMove_iff]
  constructor
  · rintro (⟨r, _, hs, rfl⟩ | ⟨r, i, hi, hs, rfl⟩ | ⟨r, _, hs, rfl⟩ | ⟨r, k, hk, hs, rfl⟩)
    · have h0 := congr_fun hs 0; have h1 := congr_fun hs 1; have h2 := congr_fun hs 2
      simp at h0 h1 h2
      refine .inl ⟨by omega, funext fun j ↦ ?_⟩; fin_cases j <;> simp <;> omega
    · have h0 := congr_fun hs 0; have h1 := congr_fun hs 1; have h2 := congr_fun hs 2
      rcases i with _ | _ | i
      · simp at h0 h1 h2
        refine .inr (.inl ⟨by omega, by omega, funext fun j ↦ ?_⟩); fin_cases j <;> simp <;> omega
      · simp at h0 h1 h2
        refine .inr (.inr (.inl ⟨by omega, by omega, funext fun j ↦ ?_⟩))
        fin_cases j <;> simp <;> omega
      · omega
    · have h0 := congr_fun hs 0; have h1 := congr_fun hs 1; have h2 := congr_fun hs 2
      simp at h0 h1 h2
      refine .inr (.inr (.inr (.inl ⟨by omega, funext fun j ↦ ?_⟩))); fin_cases j <;> simp <;> omega
    · have hk0 : k = 0 := by omega
      subst hk0
      have h0 := congr_fun hs 0; have h1 := congr_fun hs 1; have h2 := congr_fun hs 2
      simp at h0 h1 h2
      refine .inr (.inr (.inr (.inr ⟨by omega, funext fun j ↦ ?_⟩))); fin_cases j <;> simp <;> omega
  · rintro (⟨ha, rfl⟩ | ⟨ha, hb, rfl⟩ | ⟨hb, hc, rfl⟩ | ⟨hb, rfl⟩ | ⟨hc, rfl⟩)
    · refine .inl ⟨![a - 2, b, c], by decide, ?_, by ext j; fin_cases j <;> simp⟩
      ext j; fin_cases j <;> simp; omega
    · refine .inr (.inl ⟨![a - 1, b - 1, c], 0, by decide, ?_, by ext j; fin_cases j <;> simp⟩)
      ext j; fin_cases j <;> simp <;> omega
    · refine .inr (.inl ⟨![a, b - 1, c - 1], 1, by decide, ?_, by ext j; fin_cases j <;> simp⟩)
      ext j; fin_cases j <;> simp <;> omega
    · refine .inr (.inr (.inl ⟨![a, b - 2, c], by decide, ?_, by ext j; fin_cases j <;> simp⟩))
      ext j; fin_cases j <;> simp; omega
    · refine .inr (.inr (.inr ⟨![a, b, c - 2], 0, by decide, ?_, by ext j; fin_cases j <;> simp⟩))
      ext j; fin_cases j <;> simp; omega

/-! ### Weight monovariant, finite playability, and confluence of `blackHoleDigraph` -/

private lemma r_eq_zero_of_add {m : ℕ} {s : Fin (m - 1) → ℕ} {r d : ℕ →₀ ℕ}
    (hr : toFinsupp m s = r + d) {j : ℕ} (hj : m - 1 ≤ j) : r j = 0 ∧ d j = 0 := by
  have h0 := congr_arg (fun f : ℕ →₀ ℕ ↦ f j) hr
  rw [toFinsupp_apply_ge s (i := j) hj, Finsupp.add_apply] at h0
  omega

private lemma zeckendorfMove_from_toFinsupp_decomp {m : ℕ} {s : Fin (m - 1) → ℕ} {b' : ℕ →₀ ℕ}
    (hm : 1 ≤ m) (h : Digraph.ZeckendorfMove (toFinsupp m s) b') :
    b' = toFinsupp m (truncateFinsupp m b') + Finsupp.single (m - 1) (b' (m - 1)) ∧
      b' (m - 1) ≤ 1 := by
  have hvanish : ∀ j : ℕ, m ≤ j → b' j = 0 := by
    intro j hj
    rw [Digraph.zeckendorfMove_iff] at h
    rcases h with ⟨r, hr, rfl⟩ | ⟨r, i, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, k, hr, rfl⟩
    · have hm0 : 0 < m - 1 := by
        by_contra hle; exact absurd (r_eq_zero_of_add hr (j := 0) (by omega)).2 (by simp)
      rw [Finsupp.add_apply, (r_eq_zero_of_add hr (by omega)).1,
        Finsupp.single_eq_of_ne (by omega)]; rfl
    · have hi : i + 1 < m - 1 := by
        by_contra hle
        have hd := (r_eq_zero_of_add hr (j := i + 1) (by omega)).2
        simp at hd
      rw [Finsupp.add_apply, (r_eq_zero_of_add hr (by omega)).1,
        Finsupp.single_eq_of_ne (by omega)]; rfl
    · have hm1 : 1 < m - 1 := by
        by_contra hle; exact absurd (r_eq_zero_of_add hr (j := 1) (by omega)).2 (by simp)
      rw [Finsupp.add_apply, Finsupp.add_apply, (r_eq_zero_of_add hr (by omega)).1,
        Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega)]; rfl
    · have hk : k + 2 < m - 1 := by
        by_contra hle; exact absurd (r_eq_zero_of_add hr (j := k + 2) (by omega)).2 (by simp)
      rw [Finsupp.add_apply, Finsupp.add_apply, (r_eq_zero_of_add hr (by omega)).1,
        Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega)]; rfl
  have hle1 : b' (m - 1) ≤ 1 := by
    rw [Digraph.zeckendorfMove_iff] at h
    rcases h with ⟨r, hr, rfl⟩ | ⟨r, i, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, k, hr, rfl⟩ <;>
      { rw [Finsupp.add_apply, (r_eq_zero_of_add hr le_rfl).1, zero_add]
        simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega }
  refine ⟨Finsupp.ext fun j ↦ ?_, hle1⟩
  by_cases hj : j < m - 1
  · rw [Finsupp.add_apply, toFinsupp_apply_lt _ hj, truncateFinsupp_apply,
      Finsupp.single_eq_of_ne (by omega), add_zero]
  · by_cases hjm : j = m - 1
    · subst hjm; simp
    · rw [hvanish j (by omega), Finsupp.add_apply, toFinsupp_apply_ge _ (i := j) (by omega),
        Finsupp.single_eq_of_ne (by omega), zero_add]

/-- Dichotomy for any move `s → s'` in `blackHoleDigraph m`: either no piece enters the black hole
(so `toFinsupp m s → toFinsupp m s'` in `Digraph.zeckendorfDigraph` and weight is preserved), or
one piece enters the $F_m$ black hole and reduces `boardWeight` by `Nat.fib (m + 1)`. -/
theorem blackHoleMove_dichotomy {m : ℕ} {s s' : Fin (m - 1) → ℕ} (h : BlackHoleMove m s s') :
    (Digraph.ZeckendorfMove (toFinsupp m s) (toFinsupp m s') ∧ boardWeight m s' = boardWeight m s) ∨
      boardWeight m s = boardWeight m s' + Nat.fib (m + 1) := by
  have hm : 1 ≤ m := by cases h <;> omega
  obtain ⟨b', hb', rfl⟩ := blackHoleMove_iff_zeckendorfMove.mp h
  obtain ⟨hdecomp, hle1⟩ := zeckendorfMove_from_toFinsupp_decomp hm hb'
  have hw := Digraph.zeckendorfWeight_eq_of_adj hb'
  rw [zeckendorfWeight_toFinsupp] at hw
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · left
    have hb'eq : b' = toFinsupp m (truncateFinsupp m b') := by simpa [h0] using hdecomp
    refine ⟨hb'eq ▸ hb', ?_⟩
    calc
      boardWeight m (truncateFinsupp m b') =
          Digraph.zeckendorfWeight (toFinsupp m (truncateFinsupp m b')) :=
        (zeckendorfWeight_toFinsupp m _).symm
      _ = Digraph.zeckendorfWeight b' := by rw [← hb'eq]
      _ = boardWeight m s := hw
  · right
    have hfib : m - 1 + 2 = m + 1 := by omega
    calc
      boardWeight m s = Digraph.zeckendorfWeight b' := hw.symm
      _ = Digraph.zeckendorfWeight (toFinsupp m (truncateFinsupp m b')) +
            Digraph.zeckendorfWeight (Finsupp.single (m - 1) 1) := by
          conv_lhs => rw [hdecomp, h1]
          exact Digraph.zeckendorfWeight_add _ _
      _ = boardWeight m (truncateFinsupp m b') + Nat.fib (m + 1) := by
          rw [zeckendorfWeight_toFinsupp, Digraph.zeckendorfWeight_single, one_mul, hfib]

/-- `boardWeight m` is a non-increasing monovariant along moves of `blackHoleDigraph m`. -/
theorem boardWeight_le_of_adj {m : ℕ} {s s' : Fin (m - 1) → ℕ}
    (h : (blackHoleDigraph m).Adj s s') : boardWeight m s' ≤ boardWeight m s := by
  rcases blackHoleMove_dichotomy h with ⟨_, heq⟩ | hdrop <;> omega

/-- Every move in `blackHoleDigraph m` preserves `boardWeight m` modulo `Nat.fib (m + 1)`. -/
theorem boardWeight_mod_eq_of_adj {m : ℕ} {s s' : Fin (m - 1) → ℕ}
    (h : (blackHoleDigraph m).Adj s s') :
    boardWeight m s' % Nat.fib (m + 1) = boardWeight m s % Nat.fib (m + 1) := by
  rcases blackHoleMove_dichotomy h with ⟨_, heq⟩ | hdrop
  · rw [heq]
  · rw [hdrop, Nat.add_mod_right]

/-- Multi-step directed paths in `blackHoleDigraph m` preserve `boardWeight m` modulo
`Nat.fib (m + 1)`. -/
theorem boardWeight_mod_eq_of_reflTransGen {m : ℕ} {s s' : Fin (m - 1) → ℕ}
    (h : ReflTransGen (blackHoleDigraph m).Adj s s') :
    boardWeight m s' % Nat.fib (m + 1) = boardWeight m s % Nat.fib (m + 1) := by
  induction h with
  | refl => rfl
  | tail _ hadj ih => exact (boardWeight_mod_eq_of_adj hadj).trans ih

/-- Natural-number potential decreasing strictly along every move in `blackHoleDigraph m`. -/
noncomputable def blackHolePotential (m : ℕ) (s : Fin (m - 1) → ℕ) : ℕ :=
  boardWeight m s * (boardWeight m s ^ 2 + 1) +
    (boardWeight m s ^ 2 - Digraph.zeckendorfQuadMoment (toFinsupp m s))

private lemma blackHolePotential_lt_of_adj {m : ℕ} {s s' : Fin (m - 1) → ℕ}
    (h : (blackHoleDigraph m).Adj s s') :
    blackHolePotential m s' < blackHolePotential m s := by
  dsimp only [blackHolePotential]
  rcases blackHoleMove_dichotomy h with ⟨hz, hw⟩ | hdrop
  · have hlt := Digraph.zeckendorfDigraph_potential_lt_of_adj hz
    simp only [zeckendorfWeight_toFinsupp, hw] at hlt
    rw [hw]; omega
  · have hpos : 1 ≤ Nat.fib (m + 1) := Nat.fib_pos.mpr (by omega)
    set w' := boardWeight m s'
    set w := boardWeight m s
    have hww' : w' + 1 ≤ w := by omega
    have hsub : w' ^ 2 - Digraph.zeckendorfQuadMoment (toFinsupp m s') ≤ w' ^ 2 := Nat.sub_le _ _
    have hcube : w' * (w' ^ 2 + 1) + w' ^ 2 < (w' + 1) * ((w' + 1) ^ 2 + 1) := by
      have hexp : (w' + 1) * ((w' + 1) ^ 2 + 1) = w' * (w' ^ 2 + 1) + w' ^ 2 +
          (2 * w' ^ 2 + 3 * w' + 2) := by ring
      omega
    have hmono : (w' + 1) * ((w' + 1) ^ 2 + 1) ≤ w * (w ^ 2 + 1) :=
      Nat.mul_le_mul hww' (Nat.add_le_add_right (Nat.pow_le_pow_left hww' 2) 1)
    calc
      w' * (w' ^ 2 + 1) + (w' ^ 2 - Digraph.zeckendorfQuadMoment (toFinsupp m s'))
        ≤ w' * (w' ^ 2 + 1) + w' ^ 2 := Nat.add_le_add_left hsub _
      _ < (w' + 1) * ((w' + 1) ^ 2 + 1) := hcube
      _ ≤ w * (w ^ 2 + 1) := hmono
      _ ≤ w * (w ^ 2 + 1) + (w ^ 2 - Digraph.zeckendorfQuadMoment (toFinsupp m s)) :=
        Nat.le_add_right _ _

/-- The reverse move relation of `blackHoleDigraph m` is well-founded for every `m : ℕ`. -/
theorem blackHoleDigraph_wellFounded_flip (m : ℕ) :
    WellFounded (flip (blackHoleDigraph m).Adj) :=
  Digraph.wellFounded_flip_of_measure blackHolePotential_lt_of_adj

/-- `blackHoleDigraph m` is out-locally finite for every `m : ℕ`. -/
theorem blackHoleDigraph_isOutLocallyFinite (m : ℕ) :
    (blackHoleDigraph m).IsOutLocallyFinite := by
  intro s
  have hfin := Digraph.zeckendorfDigraph_isOutLocallyFinite (toFinsupp m s)
  refine (hfin.image (truncateFinsupp m)).subset fun s' hs' ↦ ?_
  obtain ⟨b', hb', rfl⟩ := blackHoleMove_iff_zeckendorfMove.mp hs'
  exact ⟨b', hb', rfl⟩

/-- A board `s` is a sink in `blackHoleDigraph m` if and only if `toFinsupp m s` is a sink in
`Digraph.zeckendorfDigraph`. -/
theorem blackHoleDigraph_isSink_iff {m : ℕ} {s : Fin (m - 1) → ℕ} :
    (blackHoleDigraph m).IsSink s ↔ Digraph.zeckendorfDigraph.IsSink (toFinsupp m s) := by
  simp only [Digraph.isSink_iff, blackHoleDigraph_adj, blackHoleMove_iff_zeckendorfMove,
    Digraph.zeckendorfDigraph_adj]
  exact ⟨fun h b' hb' ↦ h (truncateFinsupp m b') ⟨b', hb', rfl⟩,
    fun h _ ⟨b', hb', _⟩ ↦ h b' hb'⟩

private lemma nonadjacent_fin_weight_lt_fib :
    ∀ (k : ℕ) (s : Fin k → ℕ), (∀ i : Fin k, s i ≤ 1) →
      (∀ (i : ℕ) (h1 : i + 1 < k), s ⟨i, by omega⟩ = 1 → s ⟨i + 1, h1⟩ = 0) →
      (∑ i : Fin k, s i * Nat.fib (i.1 + 2)) < Nat.fib (k + 2)
  | 0, _, _, _ => by simp
  | 1, s, h1, _ => by
    rw [Fin.sum_univ_one]
    have := h1 0
    have hf2 : Nat.fib 2 = 1 := rfl
    have hf3 : Nat.fib 3 = 2 := rfl
    simp only [Fin.val_zero, zero_add, hf2, mul_one, hf3]; omega
  | k + 2, s, h1, h2 => by
    rw [Fin.sum_univ_castSucc]
    have hslast := h1 (Fin.last (k + 1))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hslast with h0 | h1'
    · have ih := nonadjacent_fin_weight_lt_fib (k + 1) (s ∘ Fin.castSucc)
        (fun i ↦ h1 i.castSucc) (fun i hi hsi ↦ h2 i (by omega) hsi)
      have hfib : Nat.fib (k + 3) ≤ Nat.fib (k + 4) := Nat.fib_mono (by omega)
      simp only [Function.comp_apply, Fin.val_castSucc, Fin.val_last, h0, zero_mul, add_zero]
        at ih ⊢
      exact lt_of_lt_of_le ih hfib
    · rw [Fin.sum_univ_castSucc]
      have hprev : s ⟨k, by omega⟩ = 0 := by
        by_contra hne
        have hk1 : s ⟨k, by omega⟩ = 1 := by have := h1 ⟨k, by omega⟩; omega
        have hzero := h2 k (by omega) hk1
        have hlast : (⟨k + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := rfl
        rw [hlast, h1'] at hzero
        exact Nat.one_ne_zero hzero
      have ih := nonadjacent_fin_weight_lt_fib k (fun i : Fin k ↦ s ⟨i.1, by omega⟩)
        (fun i ↦ h1 ⟨i.1, by omega⟩) (fun i hi hsi ↦ h2 i (by omega) hsi)
      have hfib : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
      have hcast : (Fin.castSucc (Fin.last k) : Fin (k + 2)) = ⟨k, by omega⟩ := rfl
      simp only [Fin.val_castSucc, Fin.val_last, hcast, hprev, zero_mul, add_zero, h1', one_mul]
      exact Nat.lt_of_lt_of_eq (Nat.add_lt_add_right ih _) hfib.symm

/-- Every sink of `blackHoleDigraph m` (`1 ≤ m`) has Fibonacci weight strictly less than the
black-hole weight `Nat.fib (m + 1)`. -/
theorem boardWeight_lt_fib_of_isSink {m : ℕ} (hm : 1 ≤ m) {s : Fin (m - 1) → ℕ}
    (hs : (blackHoleDigraph m).IsSink s) : boardWeight m s < Nat.fib (m + 1) := by
  obtain ⟨h1, h2⟩ :=
    Digraph.zeckendorfDigraph_isSink_iff.mp (blackHoleDigraph_isSink_iff.mp hs)
  have hlt := nonadjacent_fin_weight_lt_fib (m - 1) s
    (fun i ↦ by simpa using h1 i.1)
    (fun i hi hsi ↦ by
      have := h2 i (by simpa [toFinsupp_apply_lt s (by omega : i < m - 1)] using hsi)
      simpa [toFinsupp_apply_lt s hi] using this)
  simpa [boardWeight_def, show m - 1 + 2 = m + 1 by omega] using hlt

/-- **Confluence of the $F_m$ Black Hole Zeckendorf decomposition game.** For `1 ≤ m`, every sink
`s` reachable from `s₀` represents the canonical Zeckendorf decomposition of
`boardWeight m s₀ % Nat.fib (m + 1)`. -/
theorem blackHoleDigraph_terminal_eq_zeckendorfBoard {m : ℕ} (hm : 1 ≤ m)
    {s₀ s : Fin (m - 1) → ℕ} (hreach : ReflTransGen (blackHoleDigraph m).Adj s₀ s)
    (hsink : (blackHoleDigraph m).IsSink s) :
    toFinsupp m s = Digraph.zeckendorfBoard (boardWeight m s₀ % Nat.fib (m + 1)) := by
  have hmod := boardWeight_mod_eq_of_reflTransGen hreach
  have hlt := boardWeight_lt_fib_of_isSink hm hsink
  have hw : boardWeight m s = boardWeight m s₀ % Nat.fib (m + 1) := by
    rw [← Nat.mod_eq_of_lt hlt, hmod]
  rw [Digraph.zeckendorfDigraph_isSink_iff_eq_zeckendorfBoard.mp
      (blackHoleDigraph_isSink_iff.mp hsink), zeckendorfWeight_toFinsupp, hw]

/-- Section 2 (line 155): Terminal boards of the $F_2$ Black Hole game are `![0]` and `![1]`. -/
theorem f2_isSink_iff {s : Fin 1 → ℕ} :
    (blackHoleDigraph 2).IsSink s ↔ s = ![0] ∨ s = ![1] := by
  have heq : s = ![s 0] := by ext i; fin_cases i; rfl
  constructor
  · intro hs
    rw [heq, Digraph.isSink_iff] at hs
    have hlt : s 0 < 2 := by
      by_contra hge
      exact hs ![s 0 - 2] (blackHoleMove_two_iff.mpr ⟨by omega, rfl⟩)
    rcases Nat.lt_succ_iff.mp hlt with hle1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · exact .inl (heq.trans (by rw [h0]))
    · exact .inr (heq.trans (by rw [h1]))
  · rintro (rfl | rfl) <;> rw [Digraph.isSink_iff] <;>
      intro s' hs' <;> obtain ⟨hge, -⟩ := blackHoleMove_two_iff.mp hs' <;> omega

/-- Section 2 (line 155): Terminal boards of the $F_3$ Black Hole game are `![0, 0]`, `![1, 0]`,
and `![0, 1]`. -/
theorem f3_isSink_iff {s : Fin 2 → ℕ} :
    (blackHoleDigraph 3).IsSink s ↔ s = ![0, 0] ∨ s = ![1, 0] ∨ s = ![0, 1] := by
  have heq : s = ![s 0, s 1] := by ext i; fin_cases i <;> rfl
  constructor
  · intro hs
    rw [heq, Digraph.isSink_iff] at hs
    have ha : s 0 ≤ 1 := by
      by_contra hgt; exact hs _ (blackHoleMove_three_iff.mpr (.inl ⟨by omega, rfl⟩))
    have hb : s 1 ≤ 1 := by
      by_contra hgt; exact hs _ (blackHoleMove_three_iff.mpr (.inr (.inr ⟨by omega, rfl⟩)))
    have hab : ¬ (1 ≤ s 0 ∧ 1 ≤ s 1) := fun ⟨h1, h2⟩ ↦
      hs _ (blackHoleMove_three_iff.mpr (.inr (.inl ⟨h1, h2, rfl⟩)))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with ha0 | ha1 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with hb0 | hb1
    · exact .inl (heq.trans (by rw [ha0, hb0]))
    · exact .inr (.inr (heq.trans (by rw [ha0, hb1])))
    · exact .inr (.inl (heq.trans (by rw [ha1, hb0])))
    · exact (hab ⟨by omega, by omega⟩).elim
  · rintro (rfl | rfl | rfl) <;> rw [Digraph.isSink_iff] <;> intro s' hs' <;>
      rcases blackHoleMove_three_iff.mp hs' with ⟨_, -⟩ | ⟨_, _, -⟩ | ⟨_, -⟩ <;> omega

/-- Section 2 (line 155): Terminal boards of the $F_4$ Black Hole game are `![0, 0, 0]`,
`![1, 0, 0]`, `![0, 1, 0]`, `![0, 0, 1]`, and `![1, 0, 1]`. -/
theorem f4_isSink_iff {s : Fin 3 → ℕ} :
    (blackHoleDigraph 4).IsSink s ↔
      s = ![0, 0, 0] ∨ s = ![1, 0, 0] ∨ s = ![0, 1, 0] ∨ s = ![0, 0, 1] ∨ s = ![1, 0, 1] := by
  have heq : s = ![s 0, s 1, s 2] := by ext i; fin_cases i <;> rfl
  constructor
  · intro hs
    rw [heq, Digraph.isSink_iff] at hs
    have ha : s 0 ≤ 1 := by
      by_contra hgt; exact hs _ (blackHoleMove_four_iff.mpr (.inl ⟨by omega, rfl⟩))
    have hb : s 1 ≤ 1 := by
      by_contra hgt
      exact hs _ (blackHoleMove_four_iff.mpr (.inr (.inr (.inr (.inl ⟨by omega, rfl⟩)))))
    have hc : s 2 ≤ 1 := by
      by_contra hgt
      exact hs _ (blackHoleMove_four_iff.mpr (.inr (.inr (.inr (.inr ⟨by omega, rfl⟩)))))
    have hab : ¬ (1 ≤ s 0 ∧ 1 ≤ s 1) := fun ⟨h1, h2⟩ ↦
      hs _ (blackHoleMove_four_iff.mpr (.inr (.inl ⟨h1, h2, rfl⟩)))
    have hbc : ¬ (1 ≤ s 1 ∧ 1 ≤ s 2) := fun ⟨h1, h2⟩ ↦
      hs _ (blackHoleMove_four_iff.mpr (.inr (.inr (.inl ⟨h1, h2, rfl⟩))))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with ha0 | ha1 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with hb0 | hb1 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with hc0 | hc1
    · exact .inl (heq.trans (by rw [ha0, hb0, hc0]))
    · exact .inr (.inr (.inr (.inl (heq.trans (by rw [ha0, hb0, hc1])))))
    · exact .inr (.inr (.inl (heq.trans (by rw [ha0, hb1, hc0]))))
    · exact (hbc ⟨by omega, by omega⟩).elim
    · exact .inr (.inl (heq.trans (by rw [ha1, hb0, hc0])))
    · exact .inr (.inr (.inr (.inr (heq.trans (by rw [ha1, hb0, hc1])))))
    · exact (hab ⟨by omega, by omega⟩).elim
    · exact (hab ⟨by omega, by omega⟩).elim
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> rw [Digraph.isSink_iff] <;> intro s' hs' <;>
      rcases blackHoleMove_four_iff.mp hs' with
        ⟨_, -⟩ | ⟨_, _, -⟩ | ⟨_, _, -⟩ | ⟨_, -⟩ | ⟨_, -⟩ <;> omega

end Papers.arxiv_2409_10981
