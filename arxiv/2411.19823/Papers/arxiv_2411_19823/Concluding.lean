module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eion Mulrenin, Cosmin Pohoata, Dmitrii
   Zakharov, "Color avoidance for monotone paths", arXiv:2411.19823,
   https://arxiv.org/abs/2411.19823. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19823.Defs
public import PaperLib.Analysis.SpecialFunctions.BinaryTower

/-!
# Concluding Remarks, Open Question, and Clique Conjecture

This module formalizes Section 6 of arXiv:2411.19823
(*Color Avoidance for Monotone Paths*, Eion Mulrenin, Cosmin Pohoata, and Dmitrii Zakharov):

1. `ColorAvoidingLowerBoundQuestion`: the open question asking whether for all integers
   $r > s > r / 2$, there exists $c = c(r, s) > 0$ such that for every $k \ge 4$ and all
   sufficiently large $n$, $A_k(n; r, s) \ge T_{k-3}(n^c)$ (represented via `Real.iterExpTwo`).
2. `ThreeUniformColorAvoidingCliqueConjecture`: the open conjecture that the $3$-uniform
   color-avoiding clique Ramsey number satisfies $R_3(n; 3, 2) \le 2^{n^c}$ for some $c > 0$.
3. Unconditional finiteness and non-vacuity sanity checks for `colorAvoidingRamsey` and
   `colorAvoidingCliqueRamsey`, including exact evaluations $R_3(n; 3, 2) = n$ for $n \le 2$
   and verification that the conjectured bound holds unconditionally for $n \le 2$.

Both open problems are represented purely as `Prop` definitions under standard Lean axioms,
with zero conjecture axioms or megatheorems.

## Main declarations

- `Papers.arxiv_2411_19823.ColorAvoidingLowerBoundQuestion`
- `Papers.arxiv_2411_19823.colorAvoidingLowerBoundQuestion_def`
- `Papers.arxiv_2411_19823.colorAvoidingLowerBoundQuestion_iff`
- `Papers.arxiv_2411_19823.ThreeUniformColorAvoidingCliqueConjecture`
- `Papers.arxiv_2411_19823.threeUniformColorAvoidingCliqueConjecture_def`
- `Papers.arxiv_2411_19823.threeUniformColorAvoidingCliqueConjecture_iff`
- `Papers.arxiv_2411_19823.exists_isColorAvoidingCliqueRamsey`
- `Papers.arxiv_2411_19823.isColorAvoidingCliqueRamsey_colorAvoidingCliqueRamsey`
- `Papers.arxiv_2411_19823.le_colorAvoidingCliqueRamsey`
- `Papers.arxiv_2411_19823.colorAvoidingCliqueRamsey_le_of_lt_k`
- `Papers.arxiv_2411_19823.colorAvoidingCliqueRamsey_eq_self_of_lt_k`
- `Papers.arxiv_2411_19823.colorAvoidingCliqueRamsey_three_le_two`
- `Papers.arxiv_2411_19823.threeUniformColorAvoidingCliqueConjecture_le_two`
- `Papers.arxiv_2411_19823.le_colorAvoidingRamsey`
- `Papers.arxiv_2411_19823.colorAvoidingLowerBoundQuestion_tower_pos`

## Source correspondence

- `pohoata_2025.tex` (`arXiv:2411.19823`, Section
  `\label{conclusion}`, lines 662–700):
  - Lines 668–674 (Open Question): `ColorAvoidingLowerBoundQuestion`.
  - Lines 690–697 (Open Conjecture): `ThreeUniformColorAvoidingCliqueConjecture`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_19823

open Finset

/-! ### 1. Open Question and Conjecture Statements -/

/-- Open lower-bound question for color-avoiding monotone-path Ramsey numbers: for all integers
`r > s > r / 2`, does there exist `c = c(r, s) > 0` such that for all `k ≥ 4` and all
sufficiently large `n`, $A_k(n; r, s) \ge T_{k-3}(n^c)$? -/
def ColorAvoidingLowerBoundQuestion : Prop :=
  ∀ (r s : ℕ), s < r → r < 2 * s →
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ), 4 ≤ k → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      Real.iterExpTwo (k - 3) ((n : ℝ) ^ c) ≤ (colorAvoidingRamsey k n r s : ℝ)

/-- Definitional unfolding of `ColorAvoidingLowerBoundQuestion`. -/
theorem colorAvoidingLowerBoundQuestion_def :
    ColorAvoidingLowerBoundQuestion =
      (∀ (r s : ℕ), s < r → r < 2 * s →
        ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ), 4 ≤ k → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
          Real.iterExpTwo (k - 3) ((n : ℝ) ^ c) ≤ (colorAvoidingRamsey k n r s : ℝ)) := by
  rfl

/-- Logical equivalence unfolding `ColorAvoidingLowerBoundQuestion`. -/
theorem colorAvoidingLowerBoundQuestion_iff :
    ColorAvoidingLowerBoundQuestion ↔
      ∀ (r s : ℕ), s < r → r < 2 * s →
        ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ), 4 ≤ k → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
          Real.iterExpTwo (k - 3) ((n : ℝ) ^ c) ≤ (colorAvoidingRamsey k n r s : ℝ) :=
  Iff.rfl

/-- Open conjecture for `3`-uniform color-avoiding clique Ramsey numbers: there exists `c > 0`
such that $R_3(n; 3, 2) \le 2^{n^c}$ for all `n : ℕ`. -/
def ThreeUniformColorAvoidingCliqueConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, (colorAvoidingCliqueRamsey 3 n 3 2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ c)

/-- Definitional unfolding of `ThreeUniformColorAvoidingCliqueConjecture`. -/
theorem threeUniformColorAvoidingCliqueConjecture_def :
    ThreeUniformColorAvoidingCliqueConjecture =
      (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
        (colorAvoidingCliqueRamsey 3 n 3 2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ c)) := by
  rfl

/-- Logical equivalence unfolding `ThreeUniformColorAvoidingCliqueConjecture`. -/
theorem threeUniformColorAvoidingCliqueConjecture_iff :
    ThreeUniformColorAvoidingCliqueConjecture ↔
      ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
        (colorAvoidingCliqueRamsey 3 n 3 2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ c) :=
  Iff.rfl

/-! ### 2. Non-Vacuity, Finiteness, and Small-Parameter Sanity Checks -/

/-- Finiteness of `colorAvoidingCliqueRamsey` whenever `1 ≤ s`: every `r`-coloring of
`k`-subsets of a sufficiently large `Fin N` contains a `K_n^{(k)}` using at most `s` colors
(in fact a monochromatic `K_n^{(k)}`). -/
theorem exists_isColorAvoidingCliqueRamsey {k n r s : ℕ} (hs : 1 ≤ s) :
    ∃ N : ℕ, ∀ Δ : {e : Finset (Fin N) // e.card = k} → Fin r,
      HasColorAvoidingClique k n s N Δ := by
  obtain ⟨N, hN⟩ := Finset.exists_isHypergraphRamsey k (fun _ : Fin r ↦ n)
  refine ⟨N, fun Δ ↦ ?_⟩
  obtain ⟨c, A, hAcard, hAmono⟩ := Finset.isHypergraphRamsey_iff.mp hN Δ
  rw [hasColorAvoidingClique_iff]
  refine ⟨A, {c}, hAcard, by simpa using hs, fun e he ↦ ?_⟩
  rw [Finset.mem_singleton]
  exact Finset.isUniformMono_iff.mp hAmono e.1 e.2 he

/-- Attainment of `colorAvoidingCliqueRamsey k n r s` whenever `1 ≤ s`. -/
theorem isColorAvoidingCliqueRamsey_colorAvoidingCliqueRamsey {k n r s : ℕ} (hs : 1 ≤ s) :
    ∀ Δ : {e : Finset (Fin (colorAvoidingCliqueRamsey k n r s)) // e.card = k} → Fin r,
      HasColorAvoidingClique k n s (colorAvoidingCliqueRamsey k n r s) Δ := by
  rw [colorAvoidingCliqueRamsey_def]
  have hne : ({N : ℕ | ∀ Δ : {e : Finset (Fin N) // e.card = k} → Fin r,
      HasColorAvoidingClique k n s N Δ}).Nonempty :=
    exists_isColorAvoidingCliqueRamsey hs
  exact Nat.sInf_mem hne

/-- Trivial vertex lower bound `n ≤ colorAvoidingCliqueRamsey k n r s` for `1 ≤ r` and
`1 ≤ s`. -/
theorem le_colorAvoidingCliqueRamsey {k n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    n ≤ colorAvoidingCliqueRamsey k n r s := by
  let Δ : {e : Finset (Fin (colorAvoidingCliqueRamsey k n r s)) // e.card = k} → Fin r :=
    fun _ ↦ ⟨0, hr⟩
  obtain ⟨A, -, hAcard, -, -⟩ :=
    hasColorAvoidingClique_iff.mp (isColorAvoidingCliqueRamsey_colorAvoidingCliqueRamsey hs Δ)
  have hle := Finset.card_le_univ A
  simpa [hAcard] using hle

/-- Upper bound `colorAvoidingCliqueRamsey k n r s ≤ n` when `n < k`, since an `n`-element
vertex set contains no `k`-edges. -/
theorem colorAvoidingCliqueRamsey_le_of_lt_k {k n r s : ℕ} (hnk : n < k) :
    colorAvoidingCliqueRamsey k n r s ≤ n := by
  rw [colorAvoidingCliqueRamsey_def]
  apply Nat.sInf_le
  intro Δ
  rw [hasColorAvoidingClique_iff]
  refine ⟨Finset.univ, ∅, by simp, by simp, fun e he ↦ ?_⟩
  have hle : e.1.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card he
  rw [e.2, Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- Exact value `colorAvoidingCliqueRamsey k n r s = n` for `1 ≤ r`, `1 ≤ s`, and `n < k`. -/
theorem colorAvoidingCliqueRamsey_eq_self_of_lt_k {k n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hnk : n < k) : colorAvoidingCliqueRamsey k n r s = n :=
  le_antisymm (colorAvoidingCliqueRamsey_le_of_lt_k hnk) (le_colorAvoidingCliqueRamsey hr hs)

/-- Small-case evaluations of $R_3(n; 3, 2)$ for `n ≤ 2` (`R_3(0; 3, 2) = 0`,
`R_3(1; 3, 2) = 1`, `R_3(2; 3, 2) = 2`). -/
theorem colorAvoidingCliqueRamsey_three_le_two {n : ℕ} (hn : n ≤ 2) :
    colorAvoidingCliqueRamsey 3 n 3 2 = n :=
  colorAvoidingCliqueRamsey_eq_self_of_lt_k (by decide) (by decide) (by omega)

/-- Unconditional verification that the bound $R_3(n; 3, 2) \le 2^{n^c}$ in
`ThreeUniformColorAvoidingCliqueConjecture` holds for all `c > 0` and `n ≤ 2`. -/
theorem threeUniformColorAvoidingCliqueConjecture_le_two {c : ℝ} (hc : 0 < c) {n : ℕ}
    (hn : n ≤ 2) :
    (colorAvoidingCliqueRamsey 3 n 3 2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ c) := by
  rw [colorAvoidingCliqueRamsey_three_le_two hn]
  match n with
  | 0 =>
    norm_num
    exact Real.rpow_nonneg zero_le_two _
  | 1 =>
    simp only [Nat.cast_one, Real.one_rpow, Real.rpow_one]
    norm_num
  | 2 =>
    have hexp : (1 : ℝ) ≤ (2 : ℝ) ^ c := Real.one_le_rpow one_le_two hc.le
    calc
      ((2 : ℕ) : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ c) := Real.rpow_le_rpow_of_exponent_le one_le_two hexp

/-- Trivial vertex lower bound `n + k - 1 ≤ colorAvoidingRamsey k n r s` for `1 ≤ r` and
`1 ≤ s`. -/
theorem le_colorAvoidingRamsey {k n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    n + k - 1 ≤ colorAvoidingRamsey k n r s := by
  let Δ : {e : Finset (Fin (colorAvoidingRamsey k n r s)) // e.card = k} → Fin r :=
    fun _ ↦ ⟨0, hr⟩
  obtain ⟨v, -, -, -⟩ := hasColorAvoidingTightPath_iff.mp
    (isColorAvoidingRamsey_iff.mp (isColorAvoidingRamsey_colorAvoidingRamsey hs) Δ)
  have hcard := Fintype.card_le_of_injective v v.injective
  simpa using hcard

/-- Non-degeneracy of the tower expression in `ColorAvoidingLowerBoundQuestion`: for `4 ≤ k`,
`Real.iterExpTwo (k - 3) ((n : ℝ) ^ c)` is strictly positive for all `c : ℝ` and `n : ℕ`. -/
theorem colorAvoidingLowerBoundQuestion_tower_pos {k n : ℕ} (hk : 4 ≤ k) (c : ℝ) :
    0 < Real.iterExpTwo (k - 3) ((n : ℝ) ^ c) :=
  Real.iterExpTwo_pos (Or.inl (by omega))

end Papers.arxiv_2411_19823
