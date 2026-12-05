module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Nilsson, "The Pattern Complexity of
   the Squiral Tiling", arXiv:2409.09847, https://arxiv.org/abs/2409.09847v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09847.TileTrie

/-!
# Small Supertile Plateaus and Exact Initial Pattern Counts

This module establishes the finite-supertile stabilization plateaus ($P(T_1, 1 \times 1)$,
$P(T_2, 1 \times 2)$, $P(T_2, 2 \times 2)$, $P(T_3, 4 \times 4)$, $P(T_4, 3 \times 3)$) and the
exact initial pattern counts $|P(T, 1 \times 1)| = 2$, $|P(T, 1 \times 2)| = 4$,
$|P(T, 2 \times 2)| = 14$, $|P(T, 2 \times 3)| = 36$, $|P(T, 3 \times 3)| = 70$,
$|P(T, 3 \times 4)| = 96$, and $|P(T, 4 \times 4)| = 126$ from Example `ex:patterncount` and
Table `table:initialvalues` of Johan Nilsson, *The Pattern Complexity of the Squiral Tiling*
(`arXiv:2409.09847v1`), in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_09847.finitePatterns_squiralSupertile_one_one_eq`,
  `Papers.arxiv_2409_09847.ncard_squiralPatterns_one_one`,
  `Papers.arxiv_2409_09847.finitePatterns_squiralSupertile_two_one_two_eq`,
  `Papers.arxiv_2409_09847.ncard_squiralPatterns_one_two`,
  `Papers.arxiv_2409_09847.finitePatterns_squiralSupertile_two_two_eq`,
  `Papers.arxiv_2409_09847.ncard_finitePatterns_squiralSupertile_two_two`,
  `Papers.arxiv_2409_09847.ncard_squiralPatterns_two_two`,
  `Papers.arxiv_2409_09847.finitePatterns_squiralSupertile_three_four_eq`,
  `Papers.arxiv_2409_09847.ncard_squiralPatterns_four_four`,
  `Papers.arxiv_2409_09847.squiralPatterns_eq_finitePatterns_three_of_le_four`,
  `Papers.arxiv_2409_09847.finitePatterns_squiralSupertile_four_three_eq`,
  `Papers.arxiv_2409_09847.ncard_squiralPatterns_two_three`,
  `Papers.arxiv_2409_09847.ncard_squiralPatterns_three_three`,
  `Papers.arxiv_2409_09847.ncard_squiralPatterns_three_four`.

## Source correspondence

- `squiral.tex`:
  - Section 2: `finitePatterns_squiralSupertile_two_two_eq`,
    `ncard_finitePatterns_squiralSupertile_two_two`, `ncard_squiralPatterns_two_two`,
    `finitePatterns_squiralSupertile_three_four_eq`, `ncard_squiralPatterns_four_four`,
    `finitePatterns_squiralSupertile_four_three_eq`.
  - Section 3 (`\label{table:initialvalues}` for $1 \le n \le 4$): `ncard_squiralPatterns_one_one`,
    `ncard_squiralPatterns_one_two`, `ncard_squiralPatterns_two_three`,
    `ncard_squiralPatterns_three_three`, `ncard_squiralPatterns_three_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_09847

/-- Plateau of $1 \times 1$ patterns at $T_1$: $P(T_1, 1 \times 1) = P(T_2, 1 \times 1)$. -/
theorem finitePatterns_squiralSupertile_one_one_eq :
    finitePatterns (squiralSupertile 1) 1 1 = finitePatterns (squiralSupertile 2) 1 1 :=
  finitePatterns_eq_of_trie_eq (by omega) (by omega) (by decide) (by decide)

/-- Stabilization $P(T, 1 \times 1) = P(T_1, 1 \times 1)$. -/
theorem squiralPatterns_one_one_eq :
    squiralPatterns 1 1 = finitePatterns (squiralSupertile 1) 1 1 :=
  (finitePatterns_squiralSupertile_eq_squiralPatterns (n := 1) (m := 1)
    (by omega) (by omega) finitePatterns_squiralSupertile_one_one_eq).symm

/-- $|P(T, 1 \times 1)| = 2$. -/
theorem ncard_squiralPatterns_one_one : (squiralPatterns 1 1).ncard = 2 := by
  rw [squiralPatterns_one_one_eq, ncard_finitePatterns_eq_trie_card (by omega) (by omega)]
  decide

/-- Plateau of $1 \times 2$ patterns at $T_2$: $P(T_2, 1 \times 2) = P(T_3, 1 \times 2)$. -/
theorem finitePatterns_squiralSupertile_two_one_two_eq :
    finitePatterns (squiralSupertile 2) 1 2 = finitePatterns (squiralSupertile 3) 1 2 :=
  finitePatterns_eq_of_trie_eq (by omega) (by omega) (by decide) (by decide)

/-- Stabilization $P(T, 1 \times 2) = P(T_2, 1 \times 2)$. -/
theorem squiralPatterns_one_two_eq :
    squiralPatterns 1 2 = finitePatterns (squiralSupertile 2) 1 2 :=
  (finitePatterns_squiralSupertile_rect_eq_squiralPatterns (n := 2) (m := 1) (q := 2)
    (by omega) (by omega) (by omega) (by omega) finitePatterns_squiralSupertile_two_one_two_eq).symm

/-- $|P(T, 1 \times 2)| = 4$. -/
theorem ncard_squiralPatterns_one_two : (squiralPatterns 1 2).ncard = 4 := by
  rw [squiralPatterns_one_two_eq, ncard_finitePatterns_eq_trie_card (by omega) (by omega)]
  decide

/-- Plateau of $2 \times 2$ patterns at $T_2$: $P(T_2, 2 \times 2) = P(T_3, 2 \times 2)$. -/
theorem finitePatterns_squiralSupertile_two_two_eq :
    finitePatterns (squiralSupertile 2) 2 2 = finitePatterns (squiralSupertile 3) 2 2 :=
  finitePatterns_eq_of_trie_eq (by omega) (by omega) (by decide) (by decide)

/-- $|P(T_2, 2 \times 2)| = 14$. -/
theorem ncard_finitePatterns_squiralSupertile_two_two :
    (finitePatterns (squiralSupertile 2) 2 2).ncard = 14 := by
  rw [ncard_finitePatterns_eq_trie_card (by omega) (by omega)]
  decide

/-- Stabilization $P(T, 2 \times 2) = P(T_2, 2 \times 2)$. -/
theorem squiralPatterns_two_two_eq :
    squiralPatterns 2 2 = finitePatterns (squiralSupertile 2) 2 2 :=
  (finitePatterns_squiralSupertile_eq_squiralPatterns (n := 2) (m := 2)
    (by omega) (by omega) finitePatterns_squiralSupertile_two_two_eq).symm

/-- $|P(T, 2 \times 2)| = 14$. -/
theorem ncard_squiralPatterns_two_two : (squiralPatterns 2 2).ncard = 14 := by
  rw [squiralPatterns_two_two_eq]
  exact ncard_finitePatterns_squiralSupertile_two_two

private theorem mem_finitePatterns_substMatrix_of_two_two {M N m n : ℕ}
    (S : Matrix (Fin M) (Fin N) (Fin 2)) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hm : m ≤ 4) (hn : n ≤ 4) {A : Matrix (Fin m) (Fin n) (Fin 2)}
    (hA : A ∈ finitePatterns (substMatrix S) m n) :
    ∃ b ∈ finitePatterns S 2 2, A ∈ finitePatterns (substMatrix b) m n := by
  rw [mem_finitePatterns] at hA
  obtain ⟨R, C, hR, hC, rfl⟩ := hA
  let r₀ := min (R / 3) (M - 2)
  let c₀ := min (C / 3) (N - 2)
  have hr₀ : r₀ + 2 ≤ M := by simp only [r₀]; omega
  have hc₀ : c₀ + 2 ≤ N := by simp only [c₀]; omega
  have hR_ge : 3 * r₀ ≤ R := by
    have : r₀ ≤ R / 3 := min_le_left _ _
    omega
  have hC_ge : 3 * c₀ ≤ C := by
    have : c₀ ≤ C / 3 := min_le_left _ _
    omega
  have hR_le : (R - 3 * r₀) + m ≤ 3 * 2 := by
    rcases le_total (R / 3) (M - 2) with h | h
    · have : r₀ = R / 3 := min_eq_left h
      rw [this]
      omega
    · have : r₀ = M - 2 := min_eq_right h
      rw [this]
      omega
  have hC_le : (C - 3 * c₀) + n ≤ 3 * 2 := by
    rcases le_total (C / 3) (N - 2) with h | h
    · have : c₀ = C / 3 := min_eq_left h
      rw [this]
      omega
    · have : c₀ = N - 2 := min_eq_right h
      rw [this]
      omega
  refine ⟨submatrixAt S r₀ c₀ 2 2 hr₀ hc₀, mem_finitePatterns.mpr ⟨r₀, c₀, hr₀, hc₀, rfl⟩,
    mem_finitePatterns.mpr ⟨R - 3 * r₀, C - 3 * c₀, hR_le, hC_le, Matrix.ext fun u v ↦ ?_⟩⟩
  simp only [submatrixAt_apply, substMatrix_apply]
  have hr_div : r₀ + (R - 3 * r₀ + u.1) / 3 = (R + u.1) / 3 := by omega
  have hc_div : c₀ + (C - 3 * c₀ + v.1) / 3 = (C + v.1) / 3 := by omega
  have hr_mod : (R - 3 * r₀ + u.1) % 3 = (R + u.1) % 3 := by omega
  have hc_mod : (C - 3 * c₀ + v.1) % 3 = (C + v.1) % 3 := by omega
  congr 1
  · congr 1
    · exact Fin.ext hr_div
    · exact Fin.ext hc_div
  · exact Fin.ext hr_mod
  · exact Fin.ext hc_mod

/-- Plateau of $4 \times 4$ patterns at $T_3$:
$P(T_3, 4 \times 4) = P(T_4, 4 \times 4) = P(T, 4 \times 4)$, proved directly from the
$2 \times 2$ plateau $P(T_2, 2 \times 2) = P(T_3, 2 \times 2)$. -/
theorem finitePatterns_squiralSupertile_three_four_eq :
    finitePatterns (squiralSupertile 3) 4 4 = finitePatterns (squiralSupertile 4) 4 4 := by
  apply Set.Subset.antisymm
  · exact finitePatterns_squiralSupertile_mono 3 4 4
  · intro A hA
    have hA' : A ∈ finitePatterns (substMatrix (squiralSupertile 3)) 4 4 := by
      rw [mem_finitePatterns] at hA ⊢
      obtain ⟨r, c, hr, hc, rfl⟩ := hA
      exact ⟨r, c, by omega, by omega, Matrix.ext fun u v ↦ by
        simp only [submatrixAt_apply, squiralSupertile_succ_apply, substMatrix_apply]⟩
    obtain ⟨b, hb, hAb⟩ := mem_finitePatterns_substMatrix_of_two_two
      (squiralSupertile 3) (by omega) (by omega) (by omega) (by omega) hA'
    rw [← finitePatterns_squiralSupertile_two_two_eq, mem_finitePatterns] at hb
    obtain ⟨r₀, c₀, hr₀, hc₀, rfl⟩ := hb
    rw [mem_finitePatterns] at hAb
    obtain ⟨r₁, c₁, hr₁, hc₁, rfl⟩ := hAb
    refine mem_finitePatterns.mpr
      ⟨3 * r₀ + r₁, 3 * c₀ + c₁, by omega, by omega, Matrix.ext fun u v ↦ ?_⟩
    simp only [submatrixAt_apply]
    change squiralSupertile 3 ⟨3 * r₀ + r₁ + u.1, _⟩ ⟨3 * c₀ + c₁ + v.1, _⟩ =
      substMatrix (submatrixAt (squiralSupertile 2) r₀ c₀ 2 2 hr₀ hc₀)
        ⟨r₁ + u.1, by have := u.2; omega⟩ ⟨c₁ + v.1, by have := v.2; omega⟩
    rw [squiralSupertile_succ_apply, substMatrix_apply, substMatrix_apply, submatrixAt_apply]
    have h1 : (3 * r₀ + r₁ + u.1) / 3 = r₀ + (r₁ + u.1) / 3 := by omega
    have h2 : (3 * c₀ + c₁ + v.1) / 3 = c₀ + (c₁ + v.1) / 3 := by omega
    have h3 : (3 * r₀ + r₁ + u.1) % 3 = (r₁ + u.1) % 3 := by omega
    have h4 : (3 * c₀ + c₁ + v.1) % 3 = (c₁ + v.1) % 3 := by omega
    congr 1
    · congr 1
      · exact Fin.ext h1
      · exact Fin.ext h2
    · exact Fin.ext h3
    · exact Fin.ext h4

/-- Stabilization $P(T, 4 \times 4) = P(T_3, 4 \times 4)$. -/
theorem squiralPatterns_four_four_eq :
    squiralPatterns 4 4 = finitePatterns (squiralSupertile 3) 4 4 :=
  (finitePatterns_squiralSupertile_eq_squiralPatterns (n := 3) (m := 4)
    (by omega) (by omega) finitePatterns_squiralSupertile_three_four_eq).symm

/-- $|P(T, 4 \times 4)| = 126$. -/
theorem ncard_squiralPatterns_four_four : (squiralPatterns 4 4).ncard = 126 := by
  rw [squiralPatterns_four_four_eq, ncard_finitePatterns_eq_trie_card (by omega) (by omega)]
  decide

/-- Because $T_3$ contains all $4 \times 4$ patterns of $T$, every $m \times n$ pattern with
$m \le 4$ and $n \le 4$ already occurs in $T_3$. -/
theorem squiralPatterns_eq_finitePatterns_three_of_le_four {m n : ℕ}
    (hm : m ≤ 4) (hn : n ≤ 4) :
    squiralPatterns m n = finitePatterns (squiralSupertile 3) m n := by
  apply Set.Subset.antisymm
  · intro X hX
    rw [mem_squiralPatterns] at hX
    obtain ⟨r₀, c₀, rfl⟩ := hX
    let Y : Matrix (Fin 4) (Fin 4) (Fin 2) :=
      Matrix.of fun u v ↦ squiralTiling (r₀ + u.1, c₀ + v.1)
    have hY : Y ∈ squiralPatterns 4 4 := mem_squiralPatterns.mpr ⟨r₀, c₀, rfl⟩
    rw [squiralPatterns_four_four_eq] at hY
    have hXY : Matrix.of (fun i j ↦ squiralTiling (r₀ + i.1, c₀ + j.1)) ∈
        finitePatterns Y m n := by
      refine mem_finitePatterns.mpr ⟨0, 0, by omega, by omega, Matrix.ext fun u v ↦ ?_⟩
      simp [Y]
    exact finitePatterns_trans hY hXY
  · intro A hA
    rw [squiralPatterns_eq_iUnion]
    exact Set.mem_iUnion.mpr ⟨3, hA⟩

/-- Consequence $P(T_4, 3 \times 3) = P(T, 3 \times 3)$. -/
theorem finitePatterns_squiralSupertile_four_three_eq :
    finitePatterns (squiralSupertile 4) 3 3 = squiralPatterns 3 3 := by
  have h3 : squiralPatterns 3 3 = finitePatterns (squiralSupertile 3) 3 3 :=
    squiralPatterns_eq_finitePatterns_three_of_le_four (by omega) (by omega)
  apply Set.Subset.antisymm
  · intro A hA
    rw [squiralPatterns_eq_iUnion]
    exact Set.mem_iUnion.mpr ⟨4, hA⟩
  · rw [h3]
    exact finitePatterns_squiralSupertile_mono 3 3 3

/-- $|P(T, 2 \times 3)| = 36$. -/
theorem ncard_squiralPatterns_two_three : (squiralPatterns 2 3).ncard = 36 := by
  rw [squiralPatterns_eq_finitePatterns_three_of_le_four (by omega) (by omega),
    ncard_finitePatterns_eq_trie_card (by omega) (by omega)]
  decide

/-- $|P(T, 3 \times 3)| = 70$. -/
theorem ncard_squiralPatterns_three_three : (squiralPatterns 3 3).ncard = 70 := by
  rw [squiralPatterns_eq_finitePatterns_three_of_le_four (by omega) (by omega),
    ncard_finitePatterns_eq_trie_card (by omega) (by omega)]
  decide

/-- $|P(T, 3 \times 4)| = 96$. -/
theorem ncard_squiralPatterns_three_four : (squiralPatterns 3 4).ncard = 96 := by
  rw [squiralPatterns_eq_finitePatterns_three_of_le_four (by omega) (by omega),
    ncard_finitePatterns_eq_trie_card (by omega) (by omega)]
  decide

end Papers.arxiv_2409_09847
