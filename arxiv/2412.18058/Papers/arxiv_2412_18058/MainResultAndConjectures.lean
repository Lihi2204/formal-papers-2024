module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martha Du Preez, William Q. Erickson,
   Jonathan Feigert, Markus Hunziker, Jonathan Meddaugh, Mitchell Minyard, Mark R. Sepanski,
   Kyle Rosengartner, "Robinson-Schensted shapes arising from cycle decompositions",
   arXiv:2412.18058 (v1), https://arxiv.org/abs/2412.18058. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18058.TheoremTwoOneAndSchutz
public import Papers.arxiv_2412_18058.ColoringsThreeColumns
public import Papers.arxiv_2412_18058.ColoringsTrickyLeft
public import Papers.arxiv_2412_18058.ColoringsLongTails
public import Papers.arxiv_2412_18058.ColoringsTwoColumnsColoring
public import Papers.arxiv_2412_18058.ColoringsHooks
public import Papers.arxiv_2412_18058.ColoringsAlphaTwo

/-!
# Main Classification Theorem, Counterexamples, Witnesses, and Section 6 Conjectures

Formalizes the introductory example, the sharp repaired Theorem 1.1, literal source-discrepancy
counterexamples, non-degenerate joint
witness theorems, and the four open conjectures of Section 6 of
`arXiv:2412.18058v1` under standard Lean axioms inside `namespace Papers.arxiv_2412_18058`.

## Main declarations

- `Papers.arxiv_2412_18058.example_intro_rskShape`: introductory RSK shape example
  `\label{example intro}` (`main.tex:137-141`).
- `Papers.arxiv_2412_18058.thm_main_result_odd`,
  `Papers.arxiv_2412_18058.thm_main_result_even`,
  `Papers.arxiv_2412_18058.thm_main_result`: full two-cycle classification Theorem 1.1
  (`\label{thm:main result}`, `main.tex:170-193`), together with explicit complement and
  subset-containment corollaries for each of the six non-trivial table rows.
- `Papers.arxiv_2412_18058.thm_main_result_literal_counterexample_n2`,
  `Papers.arxiv_2412_18058.thm_main_result_literal_counterexample_n4`,
  `Papers.arxiv_2412_18058.hooks_literal_dvd_four_counterexample`: counterexamples for the
  literal table statements at $n = 2, 4$ and the literal $n \mid 4$ typo at `main.tex:1328`.
- `Papers.arxiv_2412_18058.thm_main_result_witness_odd`,
  `Papers.arxiv_2412_18058.thm_main_result_witness_even`: non-degenerate joint witnesses.
- `Papers.arxiv_2412_18058.ConjectureDistinctCycleType`,
  `Papers.arxiv_2412_18058.ConjectureStrictAlphaColoring`,
  `Papers.arxiv_2412_18058.conjectureStrictAlphaColoring_one_part`,
  `Papers.arxiv_2412_18058.IsHorizontalStrip`,
  `Papers.arxiv_2412_18058.ConjectureAlmostPieri`,
  `Papers.arxiv_2412_18058.ConjectureAlmostPieriColoring`: Section 6 open conjectures.

## Source correspondence

- `\label{example intro}` (`main.tex:137-141`): `example_intro_rskShape`.
- `\label{thm:main result}` (`main.tex:170-193`): `thm_main_result_odd`, `thm_main_result_even`,
  `thm_main_result`.
- `\label{conj: distinct ct}` (`main.tex:1732-1740`): `ConjectureDistinctCycleType`.
- `\label{conj:coloring}` (`main.tex:1746-1750`): `ConjectureStrictAlphaColoring`,
  `conjectureStrictAlphaColoring_one_part`.
- `\label{conj: almost pieri}` (`main.tex:1813-1829`): `IsHorizontalStrip`,
  `ConjectureAlmostPieri`.
- `\label{conj:alpha-coloring}` (`main.tex:1831-1836`): `ConjectureAlmostPieriColoring`.

## Formalization notes

1. In Theorem 1.1 (`main.tex:173, 185-187`), the literal table applies to all $n \ge 1$ with
   $\alpha = (\alpha_1, \alpha_2)$. For $n = 2$ and $\alpha = (1, 1)$, however,
   $\mathcal{B}_{(1,1)} = \{(2)\}$ so $(1, 1) \notin \mathcal{B}_{(1,1)}$ and
   $\mathcal{B}_{(1,1)} \setminus \mathcal{S}_{(1,1)} = \emptyset$, while $n - 2 = 0$ prevents
   $(n - 2, 1, 1)$ from being a positive partition (`thm_main_result_literal_counterexample_n2`).
   For $n = 4$ and $\alpha = (2, 2)$, $(3, 1) \notin \mathcal{B}_{(2,2)}$ so
   $\mathcal{B}_{(2,2)} \setminus \mathcal{S}_{(2,2)} = \{(2, 1, 1)\}$ rather than
   $\{(2, 1, 1), (3, 1)\}$ (`thm_main_result_literal_counterexample_n4`). Both
   `thm_main_result_even` and `thm_main_result` state the sharp repaired domain conditions
   (`n = 2`, `4 ≤ n` for row 1, `n = 4` vs. `8 ≤ n` for `4 ∣ n`, and `6 ≤ n` for `¬ (4 ∣ n)`).
2. At `main.tex:1328`, Construction 4.14 prints $n \mid 4$ instead of $4 \mid n$ (cf.
   `main.tex:186, 1420, 1596`); `hooks_literal_dvd_four_counterexample` records the $n = 8$
   counterexample $(3, 1^5) \in \mathcal{B}_{(4,4)} \setminus \mathcal{S}_{(4,4)}$.
-/

public section

namespace Papers.arxiv_2412_18058

open TauCeti

/-! ### 1. Introductory example -/

/-- Introductory example (`\label{example intro}`, `main.tex:137-141`): the permutation
`σ = (3,5,4,7)(1,2,6)` (written in 0-indexed `Fin 7` with one-line word `[1, 5, 4, 6, 3, 0, 2]`)
lies in `conjClass (partitionOfList [4, 3] ...)` and has RSK shape `(3, 2, 1, 1)`. -/
theorem example_intro_rskShape :
    let σ : Equiv.Perm (Fin 7) :=
      ([2, 4, 3, 6] : List (Fin 7)).formPerm * ([0, 1, 5] : List (Fin 7)).formPerm
    List.ofFn σ = [(1 : Fin 7), 5, 4, 6, 3, 0, 2] ∧
      σ ∈ conjClass (partitionOfList [4, 3] (by decide) (by decide)) ∧
      rskShape σ = partitionOfList [3, 2, 1, 1] (by decide) (by decide) := by
  let σ : Equiv.Perm (Fin 7) :=
    ([2, 4, 3, 6] : List (Fin 7)).formPerm * ([0, 1, 5] : List (Fin 7)).formPerm
  have hofFn : List.ofFn σ = [(1 : Fin 7), 5, 4, 6, 3, 0, 2] := by decide
  have hct : σ ∈ conjClass (partitionOfList [4, 3] (by decide) (by decide)) := by
    let m : Fin 7 → Fin 2 := fun i ↦ if i.val = 0 ∨ i.val = 1 ∨ i.val = 5 then 1 else 0
    have hstep : ∀ x : Fin 7, m (σ x) = m x := by decide
    have hstepInv : ∀ x : Fin 7, m (σ⁻¹ x) = m x := by decide
    have hm : ∀ x y : Fin 7, σ.SameCycle x y ↔ m x = m y := fun x y ↦ by
      refine ⟨?_, fun hxy ↦ ?_⟩
      · rintro ⟨z, rfl⟩
        induction z using Int.induction_on generalizing x with
        | zero => rfl
        | succ k ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ← ih, hstep]
        | pred k ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, ← ih, hstepInv]
      · have hex : ∃ k : Fin 4, (σ ^ k.val) x = y := by
          revert x y hxy; decide
        obtain ⟨k, hk⟩ := hex
        exact ⟨(k.val : ℤ), by simpa using hk⟩
    have hcard : ∀ c : Fin 2,
        (Finset.univ.filter fun x : Fin 7 ↦ m x = c).card = if c = 0 then 4 else 3 := by
      intro c; fin_cases c <;> decide
    have hset : ((Finset.univ.image m).val.map
        fun c ↦ (Finset.univ.filter fun x : Fin 7 ↦ m x = c).card) =
        (([4, 3] : List ℕ) : Multiset ℕ) := by
      have himg : Finset.univ.image m = ({0, 1} : Finset (Fin 2)) := by
        ext c; fin_cases c <;> decide
      rw [himg,
        show ({0, 1} : Finset (Fin 2)).val = (([0, 1] : List (Fin 2)) : Multiset (Fin 2)) by decide,
        Multiset.map_coe, List.map_cons, List.map_singleton, hcard 0, hcard 1]
      rfl
    rw [mem_conjClass_iff, Equiv.Perm.fullCycleType_eq_map_card_filter σ m hm,
      parts_partitionOfList]
    convert hset
  have hsh : rskShape σ = partitionOfList [3, 2, 1, 1] (by decide) (by decide) := by
    have h1 : robinsonSchensted [(1 : Fin 7)] = ([[(1 : Fin 7)]], [0]) := by
      rw [← List.nil_append [(1 : Fin 7)], robinsonSchensted_append_singleton,
        robinsonSchensted_nil, rowInsert_nil, rowInsertIndex_nil]
      rfl
    have h2 : robinsonSchensted [(1 : Fin 7), 5] = ([[(1 : Fin 7), 5]], [0, 0]) := by
      rw [show ([(1 : Fin 7), 5] : List (Fin 7)) = [1] ++ [5] from rfl,
        robinsonSchensted_append_singleton, h1,
        rowInsert_of_forall_le (by decide), rowInsertIndex_of_forall_le (by decide),
        appendToRow_zero_cons]
      rfl
    have h3 : robinsonSchensted [(1 : Fin 7), 5, 4] = ([[(1 : Fin 7), 4], [5]], [0, 0, 1]) := by
      have hb : rowBump (4 : Fin 7) [1, 5] = ([1, 4], some 5) := by
        rw [rowBump_cons_of_le [5] (by decide), rowBump_cons_of_lt [] (by decide)]
      rw [show ([(1 : Fin 7), 5, 4] : List (Fin 7)) = [1, 5] ++ [4] from rfl,
        robinsonSchensted_append_singleton, h2,
        rowInsert_cons_of_eq_some [] (by rw [hb]),
        rowInsertIndex_cons_of_eq_some [] (by rw [hb]), hb, rowInsert_nil, rowInsertIndex_nil]
      rfl
    have h4 : robinsonSchensted [(1 : Fin 7), 5, 4, 6] =
        ([[(1 : Fin 7), 4, 6], [5]], [0, 0, 1, 0]) := by
      rw [show ([(1 : Fin 7), 5, 4, 6] : List (Fin 7)) = [1, 5, 4] ++ [6] from rfl,
        robinsonSchensted_append_singleton, h3,
        rowInsert_of_forall_le (by decide), rowInsertIndex_of_forall_le (by decide),
        appendToRow_zero_cons]
      rfl
    have h5 : robinsonSchensted [(1 : Fin 7), 5, 4, 6, 3] =
        ([[(1 : Fin 7), 3, 6], [4], [5]], [0, 0, 1, 0, 2]) := by
      have hb1 : rowBump (3 : Fin 7) [1, 4, 6] = ([1, 3, 6], some 4) := by
        rw [rowBump_cons_of_le [4, 6] (by decide), rowBump_cons_of_lt [6] (by decide)]
      have hb2 : rowBump (4 : Fin 7) [5] = ([4], some 5) := by
        rw [rowBump_cons_of_lt [] (by decide)]
      rw [show ([(1 : Fin 7), 5, 4, 6, 3] : List (Fin 7)) = [1, 5, 4, 6] ++ [3] from rfl,
        robinsonSchensted_append_singleton, h4,
        rowInsert_cons_of_eq_some [[5]] (by rw [hb1]),
        rowInsertIndex_cons_of_eq_some [[5]] (by rw [hb1]), hb1,
        rowInsert_cons_of_eq_some [] (by rw [hb2]),
        rowInsertIndex_cons_of_eq_some [] (by rw [hb2]), hb2, rowInsert_nil, rowInsertIndex_nil]
      rfl
    have h6 : robinsonSchensted [(1 : Fin 7), 5, 4, 6, 3, 0] =
        ([[(0 : Fin 7), 3, 6], [1], [4], [5]], [0, 0, 1, 0, 2, 3]) := by
      have hb1 : rowBump (0 : Fin 7) [1, 3, 6] = ([0, 3, 6], some 1) := by
        rw [rowBump_cons_of_lt [3, 6] (by decide)]
      have hb2 : rowBump (1 : Fin 7) [4] = ([1], some 4) := by
        rw [rowBump_cons_of_lt [] (by decide)]
      have hb3 : rowBump (4 : Fin 7) [5] = ([4], some 5) := by
        rw [rowBump_cons_of_lt [] (by decide)]
      rw [show ([(1 : Fin 7), 5, 4, 6, 3, 0] : List (Fin 7)) = [1, 5, 4, 6, 3] ++ [0] from rfl,
        robinsonSchensted_append_singleton, h5,
        rowInsert_cons_of_eq_some [[4], [5]] (by rw [hb1]),
        rowInsertIndex_cons_of_eq_some [[4], [5]] (by rw [hb1]), hb1,
        rowInsert_cons_of_eq_some [[5]] (by rw [hb2]),
        rowInsertIndex_cons_of_eq_some [[5]] (by rw [hb2]), hb2,
        rowInsert_cons_of_eq_some [] (by rw [hb3]),
        rowInsertIndex_cons_of_eq_some [] (by rw [hb3]), hb3, rowInsert_nil, rowInsertIndex_nil]
      rfl
    have h7 : robinsonSchensted [(1 : Fin 7), 5, 4, 6, 3, 0, 2] =
        ([[(0 : Fin 7), 2, 6], [1, 3], [4], [5]], [0, 0, 1, 0, 2, 3, 1]) := by
      have hb1 : rowBump (2 : Fin 7) [0, 3, 6] = ([0, 2, 6], some 3) := by
        rw [rowBump_cons_of_le [3, 6] (by decide), rowBump_cons_of_lt [6] (by decide)]
      rw [show ([(1 : Fin 7), 5, 4, 6, 3, 0, 2] : List (Fin 7)) =
          [1, 5, 4, 6, 3, 0] ++ [2] from rfl,
        robinsonSchensted_append_singleton, h6,
        rowInsert_cons_of_eq_some [[1], [4], [5]] (by rw [hb1]),
        rowInsertIndex_cons_of_eq_some [[1], [4], [5]] (by rw [hb1]), hb1,
        rowInsert_of_forall_le (by decide), rowInsertIndex_of_forall_le (by decide),
        appendToRow_zero_cons]
      rfl
    have hrl : (YoungDiagram.ofPartition (rskShape σ)).rowLens = [3, 2, 1, 1] := by
      rw [rskShape_apply, Equiv.Perm.rowLens_ofPartition_rsk_apply, hofFn, h7]
      rfl
    exact YoungDiagram.ofPartition_injective (YoungDiagram.equivListRowLens.injective (Subtype.ext
      (hrl.trans (rowLens_ofPartition_partitionOfList [3, 2, 1, 1] _ _ (by decide)).symm)))
  exact ⟨hofFn, hct, hsh⟩

/-! ### 2. Private two-part classification helpers -/

private theorem exists_sort_two_parts {n : ℕ} {α : n.Partition} (hα : α.parts.card = 2) :
    ∃ a₁ a₂ : ℕ, α.parts.sort (· ≥ ·) = [a₁, a₂] ∧
      α.parts = (([a₁, a₂] : List ℕ) : Multiset ℕ) ∧ a₂ ≤ a₁ ∧ a₁ + a₂ = n ∧
      0 < a₁ ∧ 0 < a₂ := by
  have hlen : (α.parts.sort (· ≥ ·)).length = 2 := by rw [Multiset.length_sort, hα]
  obtain ⟨a₁, a₂, hs⟩ := List.length_eq_two.mp hlen
  have hparts : α.parts = (([a₁, a₂] : List ℕ) : Multiset ℕ) := by
    rw [← α.parts.sort_eq (· ≥ ·), hs]
  have hpw := α.parts.pairwise_sort (· ≥ ·)
  rw [hs] at hpw
  have hle : a₂ ≤ a₁ := by simpa using hpw
  have hsum : a₁ + a₂ = n := by have := α.parts_sum; rw [hparts] at this; simpa using this
  refine ⟨a₁, a₂, hs, hparts, hle, hsum,
    α.parts_pos (by rw [hparts]; simp), α.parts_pos (by rw [hparts]; simp)⟩

private theorem sort_parts_two_eq {n : ℕ} {α : n.Partition} {x y : ℕ} (hxy : y ≤ x)
    (hp : α.parts = (([x, y] : List ℕ) : Multiset ℕ)) :
    α.parts.sort (· ≥ ·) = [x, y] := by
  rw [hp]
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁)
    ((↑([x, y] : List ℕ) : Multiset ℕ).pairwise_sort (· ≥ ·))
    (by simp [hxy]) (Multiset.coe_eq_coe.mp ((↑([x, y] : List ℕ) : Multiset ℕ).sort_eq _))

private theorem sum_colLen_eq_card (μ : YoungDiagram) :
    ∑ j ∈ Finset.range (μ.rowLen 0), μ.colLen j = μ.card := by
  have hlen : (List.range (μ.rowLen 0)).map μ.colLen = μ.transpose.rowLens := by
    rw [YoungDiagram.rowLens, YoungDiagram.colLen_transpose]
    exact List.map_congr_left fun j _ ↦ (YoungDiagram.rowLen_transpose μ j).symm
  have hs : ((List.range (μ.rowLen 0)).map μ.colLen).sum = μ.card := by
    rw [hlen, YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_transpose]
  rw [← hs]
  induction μ.rowLen 0 with
  | zero => simp
  | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem parts_eq_of_rowLens {n : ℕ} {lam : n.Partition} {l : List ℕ}
    (h : (YoungDiagram.ofPartition lam).rowLens = l) : lam.parts = (l : Multiset ℕ) := by
  rw [← lam.parts.sort_eq (· ≥ ·), ← YoungDiagram.rowLens_ofPartition_eq_sort_parts, h]

private theorem hook_colLen_three_parts {n : ℕ} {lam : n.Partition} (hn : 4 ≤ n)
    (hrow₁ : (YoungDiagram.ofPartition lam).rowLen 1 = 1)
    (hcol0 : (YoungDiagram.ofPartition lam).colLen 0 = 3) :
    lam.parts = (([n - 2, 1, 1] : List ℕ) : Multiset ℕ) := by
  set μ := YoungDiagram.ofPartition lam
  have h12 : μ.rowLen 2 = 1 := by
    have hge : 1 ≤ μ.rowLen 2 :=
      YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : 2 < μ.colLen 0))
    have hle : μ.rowLen 2 ≤ μ.rowLen 1 := μ.rowLen_anti 1 2 (by omega)
    omega
  have hcard : μ.card = μ.rowLen 0 + μ.rowLen 1 + μ.rowLen 2 := by
    rw [YoungDiagram.card_eq_sum_range_rowLen μ le_rfl, hcol0, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
  have hr0 : μ.rowLen 0 = n - 2 := by
    rw [YoungDiagram.card_ofPartition] at hcard; omega
  refine parts_eq_of_rowLens (List.ext_getElem (by rw [YoungDiagram.length_rowLens, hcol0]; rfl)
    fun i hi _ ↦ ?_)
  have hi3 : i < 3 := by rw [YoungDiagram.length_rowLens, hcol0] at hi; exact hi
  have hget := (List.getD_eq_getElem _ 0 hi).symm.trans (YoungDiagram.getD_rowLens μ i)
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    [exact hget.trans hr0; exact hget.trans hrow₁; exact hget.trans h12]

private theorem hook_rowLen_three_parts {n : ℕ} {lam : n.Partition} (hn : 4 ≤ n)
    (hrow₁ : (YoungDiagram.ofPartition lam).rowLen 1 = 1)
    (hrow₀ : (YoungDiagram.ofPartition lam).rowLen 0 = 3) :
    lam.parts = ((3 :: List.replicate (n - 3) 1 : List ℕ) : Multiset ℕ) := by
  set μ := YoungDiagram.ofPartition lam
  have hc1 : μ.colLen 1 = 1 := by
    have h1 : 0 < μ.colLen 1 :=
      YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
    have h2 : ¬ (1 < μ.colLen 1) := fun h ↦ by
      have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h); omega
    omega
  have hc2 : μ.colLen 2 = 1 := by
    have h1 : 0 < μ.colLen 2 :=
      YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
    have h2 : ¬ (1 < μ.colLen 2) := fun h ↦ by
      have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h); omega
    omega
  have hcard : μ.card = μ.colLen 0 + μ.colLen 1 + μ.colLen 2 := by
    rw [← sum_colLen_eq_card μ, hrow₀, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
  have hc0 : μ.colLen 0 = n - 2 := by
    rw [YoungDiagram.card_ofPartition] at hcard; omega
  refine parts_eq_of_rowLens (List.ext_getElem
    (by rw [YoungDiagram.length_rowLens, hc0]; simp; omega) fun i hi _ ↦ ?_)
  have hin : i < n - 2 := by rw [YoungDiagram.length_rowLens, hc0] at hi; exact hi
  have hget := (List.getD_eq_getElem _ 0 hi).symm.trans (YoungDiagram.getD_rowLens μ i)
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · exact hget.trans hrow₀
  · have hge : 1 ≤ μ.rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
    have hle : μ.rowLen i ≤ μ.rowLen 1 := μ.rowLen_anti 1 i hipos
    rw [hget, show μ.rowLen i = 1 by omega]
    cases i with
    | zero => omega
    | succ k => simp [List.getElem_replicate]

private theorem twoCol_eight_colLen1_four_parts {lam : (8 : ℕ).Partition}
    (hrow₀ : (YoungDiagram.ofPartition lam).rowLen 0 = 2)
    (hcol₁ : (YoungDiagram.ofPartition lam).colLen 1 = 4) :
    lam.parts = (([2, 2, 2, 2] : List ℕ) : Multiset ℕ) := by
  set μ := YoungDiagram.ofPartition lam
  have hcard : μ.card = μ.colLen 0 + μ.colLen 1 := by
    rw [← sum_colLen_eq_card μ, hrow₀, Finset.sum_range_succ, Finset.sum_range_one]
  have hcol0 : μ.colLen 0 = 4 := by rw [YoungDiagram.card_ofPartition] at hcard; omega
  refine parts_eq_of_rowLens (List.ext_getElem (by rw [YoungDiagram.length_rowLens, hcol0]; rfl)
    fun i hi _ ↦ ?_)
  have hi4 : i < 4 := by rw [YoungDiagram.length_rowLens, hcol0] at hi; exact hi
  have hget := (List.getD_eq_getElem _ 0 hi).symm.trans (YoungDiagram.getD_rowLens μ i)
  have hge : 2 ≤ μ.rowLen i :=
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
  have hle : μ.rowLen i ≤ μ.rowLen 0 := μ.rowLen_anti 0 i (Nat.zero_le i)
  rw [hget, show μ.rowLen i = 2 by omega]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl

private theorem ge_three_geom_bounds {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : 3 ≤ a₂) :
    2 ≤ (YoungDiagram.ofPartition lam).rowLen 0 ∧
      2 ≤ (YoungDiagram.ofPartition lam).colLen 0 ∧
      1 ≤ (YoungDiagram.ofPartition lam).rowLen 1 := by
  obtain ⟨a₁', a₂', hs, hparts, hle, hsum, _, _⟩ := exists_sort_two_parts
    (by have := congrArg List.length hα; simpa using this)
  rw [hα] at hs
  simp only [List.cons.injEq, and_true] at hs
  obtain ⟨rfl, rfl⟩ := hs
  have hn6 : 6 ≤ n := by omega
  have hnot1 : (1 : ℕ) ∉ α.parts := by rw [hparts]; simp; omega
  have hnot2 : (2 : ℕ) ∉ α.parts := by rw [hparts]; simp; omega
  have hbd := mem_boundingBox_iff.mp hBox
  rw [boundingRowBound_apply, boundingColBound_apply,
    show α.parts.card = 2 by rw [hparts]; rfl, Multiset.count_eq_zero.mpr hnot1,
    Multiset.count_eq_zero.mpr hnot2] at hbd
  simp only [hnot1, ↓reduceIte, add_zero] at hbd
  set μ := YoungDiagram.ofPartition lam
  have hcard : μ.card = n := YoungDiagram.card_ofPartition lam
  have hr2 : 2 ≤ μ.rowLen 0 := by
    by_contra hlt
    have := μ.card_eq_colLen_of_rowLen_le_one (by omega)
    omega
  have hc2 : 2 ≤ μ.colLen 0 := by
    by_contra hlt
    have := μ.card_eq_rowLen_of_colLen_le_one (by omega)
    omega
  have hr1 : 1 ≤ μ.rowLen 1 :=
    YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : 1 < μ.colLen 0))
  exact ⟨hr2, hc2, hr1⟩

private theorem mem_attainableShapes_of_ge_three {n a₁ a₂ : ℕ} {α lam : n.Partition}
    (hα : α.parts.sort (· ≥ ·) = [a₁, a₂]) (hBox : lam ∈ boundingBox α) (ha₂ : 3 ≤ a₂)
    (hne_row : ¬ (a₁ = a₂ ∧ lam.parts = (([n - 2, 1, 1] : List ℕ) : Multiset ℕ)))
    (hne_col : ¬ (4 ∣ n ∧ a₁ = a₂ ∧
      lam.parts = ((3 :: List.replicate (n - 3) 1 : List ℕ) : Multiset ℕ)))
    (hne53 : ¬ (a₁ = 5 ∧ a₂ = 3 ∧
      lam.parts = (([2, 2, 2, 2] : List ℕ) : Multiset ℕ))) :
    lam ∈ attainableShapes α := by
  obtain ⟨a₁', a₂', hs, _, hle, hsum, _, _⟩ := exists_sort_two_parts
    (by have := congrArg List.length hα; simpa using this)
  rw [hα] at hs
  simp only [List.cons.injEq, and_true] at hs
  obtain ⟨rfl, rfl⟩ := hs
  have hn6 : 6 ≤ n := by omega
  set μ := YoungDiagram.ofPartition lam
  by_cases h33 : a₂ = 3 ∧ μ.colLen 0 = 3
  · refine mem_attainableShapes_of_alpha2_colambda1_3 hα hBox h33.1 h33.2 fun h411 ↦ ?_
    have hn6_eq : n = 6 := by have := lam.parts_sum; rw [h411] at this; simpa using this.symm
    exact hne_row ⟨by omega, by simpa [hn6_eq] using h411⟩
  · obtain ⟨hr2, hc2, hr1⟩ := ge_three_geom_bounds hα hBox ha₂
    by_cases hrow0_2 : μ.rowLen 0 = 2
    · refine mem_attainableShapes_of_two_columns hα hBox ha₂ hrow0_2 h33 ?_
      rintro ⟨rfl, rfl, hcol1⟩
      have hn8 : n = 8 := by omega
      subst hn8
      exact hne53 ⟨rfl, rfl, twoCol_eight_colLen1_four_parts hrow0_2 hcol1⟩
    · have hr3 : 3 ≤ μ.rowLen 0 := Nat.lt_of_le_of_ne hr2 (Ne.symm hrow0_2)
      by_cases hrow1_1 : μ.rowLen 1 = 1
      · refine mem_attainableShapes_of_hook hα hBox ha₂ hrow1_1 h33 ?_ ?_
        · rintro ⟨rfl, hcol0⟩
          exact hne_row ⟨rfl, hook_colLen_three_parts (by omega) hrow1_1 hcol0⟩
        · rintro ⟨hdvd, rfl, hrow0⟩
          exact hne_col ⟨hdvd, rfl, hook_rowLen_three_parts (by omega) hrow1_1 hrow0⟩
      · have hr1_2 : 2 ≤ μ.rowLen 1 := Nat.lt_of_le_of_ne hr1 (Ne.symm hrow1_1)
        by_cases hle_col0 : a₂ ≤ μ.colLen 0
        · exact mem_attainableShapes_of_tricky_left hα hBox ha₂ hr3 hr1_2 hle_col0 h33
        · have hlt_col0 : μ.colLen 0 < a₂ := Nat.lt_of_not_le hle_col0
          by_cases hhi : a₂ < n - μ.rowLen 0 + μ.rowLen 1
          · exact mem_attainableShapes_of_nice hα hBox ha₂ hr3 hr1_2 hlt_col0 hhi
          · exact mem_attainableShapes_of_long_tails hα hBox ha₂ hr3 hr1_2
              (Nat.le_of_not_lt hhi)

/-! ### 3. Bounding-box memberships and non-trivial table row corollaries -/

/-- For even `n ≥ 4`, `(n/2, n/2)` belongs to `boundingBox α` when `α = (n - 1, 1)`. -/
theorem half_pair_mem_boundingBox_hook {n : ℕ} (heven : Even n) (hn : 4 ≤ n)
    {α : n.Partition} (hα : α.parts = (([n - 1, 1] : List ℕ) : Multiset ℕ)) :
    partitionOfList [n / 2, n / 2]
        (List.forall_mem_cons.mpr ⟨by omega, List.forall_mem_singleton.mpr (by omega)⟩)
        (by obtain ⟨m, rfl⟩ := heven; simp; omega) ∈ boundingBox α := by
  have h1mem : (1 : ℕ) ∈ α.parts := by rw [hα]; simp
  have hcnt1 : α.parts.count 1 = 1 := by
    rw [hα, Multiset.coe_count, List.count_cons, List.count_singleton]
    simp [show n - 1 ≠ 1 by omega]
  have hcnt2 : α.parts.count 2 = 0 := by
    rw [hα, Multiset.coe_count, List.count_eq_zero]
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  rw [mem_boundingBox_iff, boundingRowBound_apply, boundingColBound_apply,
    show α.parts.card = 2 by rw [hα]; rfl, hcnt1, hcnt2]
  simp only [h1mem, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · rw [YoungDiagram.colLen_zero_ofPartition, parts_partitionOfList]
    simp; omega
  · rw [YoungDiagram.rowLen_ofPartition,
      sort_parts_partitionOfList [n / 2, n / 2] _ _ (by simp)]
    simp; omega

/-- Helper converting `boundingBox α \ attainableShapes α = E` into
`attainableShapes α = boundingBox α \ E`. -/
theorem attainableShapes_eq_boundingBox_sdiff_of_sdiff_eq {n : ℕ} {α : n.Partition}
    {E : Set n.Partition} (hsdiff : boundingBox α \ attainableShapes α = E) :
    attainableShapes α = boundingBox α \ E := by
  ext lam
  have hsub := attainableShapes_subset_boundingBox α
  have hmem := Set.ext_iff.mp hsdiff lam
  simp only [Set.mem_sdiff] at hmem ⊢
  exact ⟨fun h ↦ ⟨hsub h, fun hE ↦ (hmem.mpr hE).2 h⟩,
    fun ⟨hB, hnE⟩ ↦ by_contra fun hna ↦ hnE (hmem.mp ⟨hB, hna⟩)⟩

/-- Table row 1 (even `n ≥ 4`, `α = (n - 1, 1)`):
`boundingBox α \ attainableShapes α = {(n/2, n/2)}`. -/
theorem boundingBox_sdiff_attainableShapes_hook_even {n : ℕ} (heven : Even n) (hn : 4 ≤ n)
    {α : n.Partition} (hα : α.parts = (([n - 1, 1] : List ℕ) : Multiset ℕ)) :
    boundingBox α \ attainableShapes α =
      {partitionOfList [n / 2, n / 2]
        (List.forall_mem_cons.mpr ⟨by omega, List.forall_mem_singleton.mpr (by omega)⟩)
        (by obtain ⟨m, rfl⟩ := heven; simp; omega)} := by
  have hsort : α.parts.sort (· ≥ ·) = [n - 1, 1] := sort_parts_two_eq (by omega) hα
  ext lam
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hBox, hna⟩ ↦ ?_, ?_⟩
  · by_contra hne
    have hpne : lam.parts ≠ (([n / 2, n / 2] : List ℕ) : Multiset ℕ) := fun hp ↦
      hne (_root_.Nat.Partition.ext (hp.trans (parts_partitionOfList _ _ _).symm))
    exact hna (mem_attainableShapes_of_alpha_one hsort hBox rfl hpne)
  · rintro rfl
    exact ⟨half_pair_mem_boundingBox_hook heven hn hα,
      unattainable_one_fixed_balanced heven.two_dvd hα (parts_partitionOfList _ _ _)⟩

/-- Table row 1 (even `n ≥ 4`, `α = (n - 1, 1)`):
`attainableShapes α = boundingBox α \ {(n/2, n/2)}`. -/
theorem attainableShapes_eq_boundingBox_sdiff_hook_even {n : ℕ} (heven : Even n) (hn : 4 ≤ n)
    {α : n.Partition} (hα : α.parts = (([n - 1, 1] : List ℕ) : Multiset ℕ)) :
    attainableShapes α =
      boundingBox α \
        {partitionOfList [n / 2, n / 2]
          (List.forall_mem_cons.mpr ⟨by omega, List.forall_mem_singleton.mpr (by omega)⟩)
          (by obtain ⟨m, rfl⟩ := heven; simp; omega)} :=
  attainableShapes_eq_boundingBox_sdiff_of_sdiff_eq
    (boundingBox_sdiff_attainableShapes_hook_even heven hn hα)

/-- Table row (n = 4, `α = (2, 2)`): `(2, 1, 1) ∈ boundingBox α` and
`boundingBox α \ attainableShapes α = {(2, 1, 1)}`. -/
theorem boundingBox_sdiff_attainableShapes_two_two {n : ℕ} (hn4 : n = 4)
    {α : n.Partition} (hα : α.parts = (([2, 2] : List ℕ) : Multiset ℕ)) :
    boundingBox α \ attainableShapes α =
      {partitionOfList [2, 1, 1] (by decide) (by simp [hn4])} := by
  subst hn4
  have hsort : α.parts.sort (· ≥ ·) = [2, 2] := sort_parts_two_eq le_rfl hα
  have hmemBox : partitionOfList [2, 1, 1] (by decide) (by decide) ∈ boundingBox α := by
    have h1n : (1 : ℕ) ∉ α.parts := by rw [hα]; decide
    have hc1 : α.parts.count 1 = 0 := Multiset.count_eq_zero.mpr h1n
    have hc2 : α.parts.count 2 = 2 := by rw [hα]; decide
    rw [mem_boundingBox_iff, boundingRowBound_apply, boundingColBound_apply,
      show α.parts.card = 2 by rw [hα]; rfl, hc1, hc2]
    simp only [h1n, ↓reduceIte, add_zero]
    refine ⟨?_, ?_⟩
    · rw [YoungDiagram.colLen_zero_ofPartition, parts_partitionOfList]; decide
    · rw [YoungDiagram.rowLen_ofPartition, sort_parts_partitionOfList [2, 1, 1] _ _ (by decide)]
      decide
  ext lam
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hBox, hna⟩ ↦ ?_, ?_⟩
  · by_contra hne
    have hne211 : lam.parts ≠ (([2, 1, 1] : List ℕ) : Multiset ℕ) := fun hp ↦
      hne (_root_.Nat.Partition.ext (hp.trans (parts_partitionOfList _ _ _).symm))
    have hne222 : lam.parts ≠ (([2, 2, 2] : List ℕ) : Multiset ℕ) := fun hp ↦ by
      have := lam.parts_sum; rw [hp] at this; simp at this
    exact hna (mem_attainableShapes_of_alpha_two hsort hBox rfl hne211 hne222)
  · rintro rfl
    exact ⟨hmemBox, unattainable_equal_almost_hook_row (by decide) hα (by simp)⟩

/-- Table row (`n = 4`, `α = (2, 2)`):
`attainableShapes α = boundingBox α \ {(2, 1, 1)}`. -/
theorem attainableShapes_eq_boundingBox_sdiff_two_two {n : ℕ} (hn4 : n = 4)
    {α : n.Partition} (hα : α.parts = (([2, 2] : List ℕ) : Multiset ℕ)) :
    attainableShapes α =
      boundingBox α \ {partitionOfList [2, 1, 1] (by decide) (by simp [hn4])} :=
  attainableShapes_eq_boundingBox_sdiff_of_sdiff_eq
    (boundingBox_sdiff_attainableShapes_two_two hn4 hα)

private theorem equal_parts_ge_three_bounds {n : ℕ} (hn6 : 6 ≤ n) (heven : Even n)
    {α : n.Partition} (hα : α.parts = (([n / 2, n / 2] : List ℕ) : Multiset ℕ)) :
    boundingRowBound α = n - 2 ∧ boundingColBound α = n - 2 ∧
      α.parts.sort (· ≥ ·) = [n / 2, n / 2] := by
  have hm3 : 3 ≤ n / 2 := by obtain ⟨m, rfl⟩ := heven; omega
  have h1n : (1 : ℕ) ∉ α.parts := by rw [hα]; simp; omega
  have h2n : (2 : ℕ) ∉ α.parts := by rw [hα]; simp; omega
  refine ⟨?_, ?_, sort_parts_two_eq le_rfl hα⟩
  · rw [boundingRowBound_apply, show α.parts.card = 2 by rw [hα]; rfl,
      Multiset.count_eq_zero.mpr h2n]
    simp [h1n]
  · rw [boundingColBound_apply, show α.parts.card = 2 by rw [hα]; rfl,
      Multiset.count_eq_zero.mpr h1n]
    omega

/-- For even `n ≥ 6` and `α = (n/2, n/2)`, `(n - 2, 1, 1) ∈ boundingBox α`. -/
theorem equal_almost_hook_row_mem_boundingBox {n : ℕ} (heven : Even n) (hn : 6 ≤ n)
    {α : n.Partition} (hα : α.parts = (([n / 2, n / 2] : List ℕ) : Multiset ℕ)) :
    partitionOfList [n - 2, 1, 1]
        (List.forall_mem_cons.mpr ⟨by omega,
          List.forall_mem_cons.mpr ⟨Nat.one_pos, List.forall_mem_singleton.mpr Nat.one_pos⟩⟩)
        (by simp; omega) ∈ boundingBox α := by
  obtain ⟨hR, hC, _⟩ := equal_parts_ge_three_bounds hn heven hα
  rw [mem_boundingBox_iff, hR, hC, YoungDiagram.colLen_zero_ofPartition, parts_partitionOfList,
    YoungDiagram.rowLen_ofPartition, sort_parts_partitionOfList [n - 2, 1, 1] _ _ (by simp; omega)]
  simp; omega

/-- For `n ≥ 8` with `4 ∣ n` and `α = (n/2, n/2)`, `(3, 1^(n-3)) ∈ boundingBox α`. -/
theorem equal_almost_hook_col_mem_boundingBox {n : ℕ} (hdvd : 4 ∣ n) (hn : 8 ≤ n)
    {α : n.Partition} (hα : α.parts = (([n / 2, n / 2] : List ℕ) : Multiset ℕ)) :
    partitionOfList (3 :: List.replicate (n - 3) 1)
        (List.forall_mem_cons.mpr ⟨by decide, fun x hx ↦ by
          rw [(List.mem_replicate.mp hx).2]; exact Nat.one_pos⟩)
        (by simp; omega) ∈ boundingBox α := by
  have heven : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide) hdvd)
  obtain ⟨hR, hC, _⟩ := equal_parts_ge_three_bounds (by omega) heven hα
  have hsort : (3 :: List.replicate (n - 3) 1).Pairwise (· ≥ ·) :=
    List.pairwise_cons.mpr ⟨fun x hx ↦ by rw [(List.mem_replicate.mp hx).2]; decide,
      List.pairwise_replicate.mpr (.inr le_rfl)⟩
  rw [mem_boundingBox_iff, hR, hC, YoungDiagram.colLen_zero_ofPartition, parts_partitionOfList,
    YoungDiagram.rowLen_ofPartition, sort_parts_partitionOfList _ _ _ hsort]
  simp; omega

/-- Table row (`8 ≤ n`, `4 ∣ n`, `α = (n/2, n/2)`):
`boundingBox α \ attainableShapes α = {(n - 2, 1, 1), (3, 1^(n - 3))}`. -/
theorem boundingBox_sdiff_attainableShapes_equal_dvd_four {n : ℕ} (hn : 8 ≤ n) (hdvd : 4 ∣ n)
    {α : n.Partition} (hα : α.parts = (([n / 2, n / 2] : List ℕ) : Multiset ℕ)) :
    boundingBox α \ attainableShapes α =
      {partitionOfList [n - 2, 1, 1]
          (List.forall_mem_cons.mpr ⟨by omega,
            List.forall_mem_cons.mpr ⟨Nat.one_pos, List.forall_mem_singleton.mpr Nat.one_pos⟩⟩)
          (by simp; omega),
        partitionOfList (3 :: List.replicate (n - 3) 1)
          (List.forall_mem_cons.mpr ⟨by decide, fun x hx ↦ by
            rw [(List.mem_replicate.mp hx).2]; exact Nat.one_pos⟩)
          (by simp; omega)} := by
  have heven : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide) hdvd)
  have hsort := (equal_parts_ge_three_bounds (by omega) heven hα).2.2
  have ha₂ : 3 ≤ n / 2 := by obtain ⟨l, rfl⟩ := hdvd; omega
  ext lam
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hBox, hna⟩ ↦ ?_, ?_⟩
  · by_contra hne
    rw [not_or] at hne
    have hne_r : lam.parts ≠ (([n - 2, 1, 1] : List ℕ) : Multiset ℕ) := fun hp ↦
      hne.1 (_root_.Nat.Partition.ext (hp.trans (parts_partitionOfList _ _ _).symm))
    have hne_c : lam.parts ≠ ((3 :: List.replicate (n - 3) 1 : List ℕ) : Multiset ℕ) := fun hp ↦
      hne.2 (_root_.Nat.Partition.ext (hp.trans (parts_partitionOfList _ _ _).symm))
    exact hna (mem_attainableShapes_of_ge_three hsort hBox ha₂ (fun h ↦ hne_r h.2)
      (fun h ↦ hne_c h.2.2) (fun h ↦ by omega))
  · rintro (rfl | rfl)
    · exact ⟨equal_almost_hook_row_mem_boundingBox heven (by omega) hα,
        unattainable_equal_almost_hook_row heven.two_dvd hα (parts_partitionOfList _ _ _)⟩
    · exact ⟨equal_almost_hook_col_mem_boundingBox hdvd hn hα,
        unattainable_equal_almost_hook_col hdvd hα (parts_partitionOfList _ _ _)⟩

/-- Table row (`8 ≤ n`, `4 ∣ n`, `α = (n/2, n/2)`):
`attainableShapes α = boundingBox α \ {(n - 2, 1, 1), (3, 1^(n - 3))}`. -/
theorem attainableShapes_eq_boundingBox_sdiff_equal_dvd_four {n : ℕ} (hn : 8 ≤ n) (hdvd : 4 ∣ n)
    {α : n.Partition} (hα : α.parts = (([n / 2, n / 2] : List ℕ) : Multiset ℕ)) :
    attainableShapes α =
      boundingBox α \
        {partitionOfList [n - 2, 1, 1]
            (List.forall_mem_cons.mpr ⟨by omega,
              List.forall_mem_cons.mpr ⟨Nat.one_pos, List.forall_mem_singleton.mpr Nat.one_pos⟩⟩)
            (by simp; omega),
          partitionOfList (3 :: List.replicate (n - 3) 1)
            (List.forall_mem_cons.mpr ⟨by decide, fun x hx ↦ by
              rw [(List.mem_replicate.mp hx).2]; exact Nat.one_pos⟩)
            (by simp; omega)} :=
  attainableShapes_eq_boundingBox_sdiff_of_sdiff_eq
    (boundingBox_sdiff_attainableShapes_equal_dvd_four hn hdvd hα)

/-- Table row (`6 ≤ n`, `Even n`, `¬ (4 ∣ n)`, `α = (n/2, n/2)`):
`boundingBox α \ attainableShapes α = {(n - 2, 1, 1)}`. -/
theorem boundingBox_sdiff_attainableShapes_equal_not_dvd_four {n : ℕ} (heven : Even n)
    (hn : 6 ≤ n) (hndvd : ¬ (4 ∣ n)) {α : n.Partition}
    (hα : α.parts = (([n / 2, n / 2] : List ℕ) : Multiset ℕ)) :
    boundingBox α \ attainableShapes α =
      {partitionOfList [n - 2, 1, 1]
        (List.forall_mem_cons.mpr ⟨by omega,
          List.forall_mem_cons.mpr ⟨Nat.one_pos, List.forall_mem_singleton.mpr Nat.one_pos⟩⟩)
        (by simp; omega)} := by
  have hsort := (equal_parts_ge_three_bounds hn heven hα).2.2
  have ha₂ : 3 ≤ n / 2 := by obtain ⟨m, rfl⟩ := heven; omega
  ext lam
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hBox, hna⟩ ↦ ?_, ?_⟩
  · by_contra hne
    have hne_r : lam.parts ≠ (([n - 2, 1, 1] : List ℕ) : Multiset ℕ) := fun hp ↦
      hne (_root_.Nat.Partition.ext (hp.trans (parts_partitionOfList _ _ _).symm))
    exact hna (mem_attainableShapes_of_ge_three hsort hBox ha₂ (fun h ↦ hne_r h.2)
      (fun h ↦ hndvd h.1) (fun h ↦ by omega))
  · rintro rfl
    exact ⟨equal_almost_hook_row_mem_boundingBox heven hn hα,
      unattainable_equal_almost_hook_row heven.two_dvd hα (parts_partitionOfList _ _ _)⟩

/-- Table row (`6 ≤ n`, `Even n`, `¬ (4 ∣ n)`, `α = (n/2, n/2)`):
`attainableShapes α = boundingBox α \ {(n - 2, 1, 1)}`. -/
theorem attainableShapes_eq_boundingBox_sdiff_equal_not_dvd_four {n : ℕ} (heven : Even n)
    (hn : 6 ≤ n) (hndvd : ¬ (4 ∣ n)) {α : n.Partition}
    (hα : α.parts = (([n / 2, n / 2] : List ℕ) : Multiset ℕ)) :
    attainableShapes α =
      boundingBox α \
        {partitionOfList [n - 2, 1, 1]
          (List.forall_mem_cons.mpr ⟨by omega,
            List.forall_mem_cons.mpr ⟨Nat.one_pos, List.forall_mem_singleton.mpr Nat.one_pos⟩⟩)
          (by simp; omega)} :=
  attainableShapes_eq_boundingBox_sdiff_of_sdiff_eq
    (boundingBox_sdiff_attainableShapes_equal_not_dvd_four heven hn hndvd hα)

/-- Table row (`n = 6`, `α = (4, 2)`):
`boundingBox α \ attainableShapes α = {(2, 2, 2)}`. -/
theorem boundingBox_sdiff_attainableShapes_four_two {n : ℕ} (hn6 : n = 6)
    {α : n.Partition} (hα : α.parts = (([4, 2] : List ℕ) : Multiset ℕ)) :
    boundingBox α \ attainableShapes α =
      {partitionOfList [2, 2, 2] (by decide) (by simp [hn6])} := by
  subst hn6
  have hsort : α.parts.sort (· ≥ ·) = [4, 2] := sort_parts_two_eq (by decide) hα
  have hmemBox : partitionOfList [2, 2, 2] (by decide) (by decide) ∈ boundingBox α := by
    have h1n : (1 : ℕ) ∉ α.parts := by rw [hα]; decide
    have hc1 : α.parts.count 1 = 0 := Multiset.count_eq_zero.mpr h1n
    have hc2 : α.parts.count 2 = 1 := by rw [hα]; decide
    rw [mem_boundingBox_iff, boundingRowBound_apply, boundingColBound_apply,
      show α.parts.card = 2 by rw [hα]; rfl, hc1, hc2]
    simp only [h1n, ↓reduceIte, add_zero]
    refine ⟨?_, ?_⟩
    · rw [YoungDiagram.colLen_zero_ofPartition, parts_partitionOfList]; decide
    · rw [YoungDiagram.rowLen_ofPartition, sort_parts_partitionOfList [2, 2, 2] _ _ (by decide)]
      decide
  ext lam
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hBox, hna⟩ ↦ ?_, ?_⟩
  · by_contra hne
    have hne222 : lam.parts ≠ (([2, 2, 2] : List ℕ) : Multiset ℕ) := fun hp ↦
      hne (_root_.Nat.Partition.ext (hp.trans (parts_partitionOfList _ _ _).symm))
    have hne211 : lam.parts ≠ (([2, 1, 1] : List ℕ) : Multiset ℕ) := fun hp ↦ by
      have := lam.parts_sum; rw [hp] at this; simp at this
    exact hna (mem_attainableShapes_of_alpha_two hsort hBox rfl hne211 hne222)
  · rintro rfl
    exact ⟨hmemBox, unattainable_four_two_two_two_two hα (by simp)⟩

/-- Table row (`n = 6`, `α = (4, 2)`):
`attainableShapes α = boundingBox α \ {(2, 2, 2)}`. -/
theorem attainableShapes_eq_boundingBox_sdiff_four_two {n : ℕ} (hn6 : n = 6)
    {α : n.Partition} (hα : α.parts = (([4, 2] : List ℕ) : Multiset ℕ)) :
    attainableShapes α =
      boundingBox α \ {partitionOfList [2, 2, 2] (by decide) (by simp [hn6])} :=
  attainableShapes_eq_boundingBox_sdiff_of_sdiff_eq
    (boundingBox_sdiff_attainableShapes_four_two hn6 hα)

/-- Table row (`n = 8`, `α = (5, 3)`):
`boundingBox α \ attainableShapes α = {(2, 2, 2, 2)}`. -/
theorem boundingBox_sdiff_attainableShapes_five_three {n : ℕ} (hn8 : n = 8)
    {α : n.Partition} (hα : α.parts = (([5, 3] : List ℕ) : Multiset ℕ)) :
    boundingBox α \ attainableShapes α =
      {partitionOfList [2, 2, 2, 2] (by decide) (by simp [hn8])} := by
  subst hn8
  have hsort : α.parts.sort (· ≥ ·) = [5, 3] := sort_parts_two_eq (by decide) hα
  have hmemBox : partitionOfList [2, 2, 2, 2] (by decide) (by decide) ∈ boundingBox α := by
    have h1n : (1 : ℕ) ∉ α.parts := by rw [hα]; decide
    have h2n : (2 : ℕ) ∉ α.parts := by rw [hα]; decide
    have hc1 : α.parts.count 1 = 0 := Multiset.count_eq_zero.mpr h1n
    have hc2 : α.parts.count 2 = 0 := Multiset.count_eq_zero.mpr h2n
    rw [mem_boundingBox_iff, boundingRowBound_apply, boundingColBound_apply,
      show α.parts.card = 2 by rw [hα]; rfl, hc1, hc2]
    simp only [h1n, ↓reduceIte, add_zero]
    refine ⟨?_, ?_⟩
    · rw [YoungDiagram.colLen_zero_ofPartition, parts_partitionOfList]; decide
    · rw [YoungDiagram.rowLen_ofPartition,
        sort_parts_partitionOfList [2, 2, 2, 2] _ _ (by decide)]
      decide
  ext lam
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hBox, hna⟩ ↦ ?_, ?_⟩
  · by_contra hne
    have hne2222 : lam.parts ≠ (([2, 2, 2, 2] : List ℕ) : Multiset ℕ) := fun hp ↦
      hne (_root_.Nat.Partition.ext (hp.trans (parts_partitionOfList _ _ _).symm))
    exact hna (mem_attainableShapes_of_ge_three hsort hBox (by decide)
      (fun h ↦ absurd h.1 (by decide)) (fun h ↦ absurd h.2.1 (by decide)) (fun h ↦ hne2222 h.2.2))
  · rintro rfl
    exact ⟨hmemBox, unattainable_five_three_two_two_two_two hα (by simp)⟩

/-- Table row (`n = 8`, `α = (5, 3)`):
`attainableShapes α = boundingBox α \ {(2, 2, 2, 2)}`. -/
theorem attainableShapes_eq_boundingBox_sdiff_five_three {n : ℕ} (hn8 : n = 8)
    {α : n.Partition} (hα : α.parts = (([5, 3] : List ℕ) : Multiset ℕ)) :
    attainableShapes α =
      boundingBox α \ {partitionOfList [2, 2, 2, 2] (by decide) (by simp [hn8])} :=
  attainableShapes_eq_boundingBox_sdiff_of_sdiff_eq
    (boundingBox_sdiff_attainableShapes_five_three hn8 hα)

/-! ### 4. Main classification theorem -/

private theorem ne_half_parts_of_odd {n : ℕ} (hodd : Odd n) (lam : n.Partition) :
    lam.parts ≠ (([n / 2, n / 2] : List ℕ) : Multiset ℕ) := by
  intro h
  have hsum := lam.parts_sum
  rw [h] at hsum
  simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero] at hsum
  obtain ⟨k, rfl⟩ := hodd
  omega

/-- Theorem 1.1(1) (`\label{thm:main result}`, odd `n`): if `n` is odd and `α ⊢ n` has two parts,
then `attainableShapes α = boundingBox α`. -/
theorem thm_main_result_odd {n : ℕ} (hodd : Odd n) {α : n.Partition} (hα : α.parts.card = 2) :
    attainableShapes α = boundingBox α := by
  obtain ⟨a₁, a₂, hsort, hparts, hle, hsum, _, ha₂pos⟩ := exists_sort_two_parts hα
  refine Set.Subset.antisymm (attainableShapes_subset_boundingBox α) fun lam hBox ↦ ?_
  rcases (by omega : a₂ = 1 ∨ a₂ = 2 ∨ 3 ≤ a₂) with rfl | rfl | ha3
  · exact mem_attainableShapes_of_alpha_one hsort hBox rfl (ne_half_parts_of_odd hodd lam)
  · refine mem_attainableShapes_of_alpha_two hsort hBox rfl (fun hp ↦ ?_) (fun hp ↦ ?_)
    · have hs := lam.parts_sum; rw [hp] at hs; simp only [Multiset.sum_coe, List.sum_cons,
        List.sum_nil, add_zero] at hs; exact absurd (hs ▸ hodd) (by decide)
    · have hs := lam.parts_sum; rw [hp] at hs; simp only [Multiset.sum_coe, List.sum_cons,
        List.sum_nil, add_zero] at hs; exact absurd (hs ▸ hodd) (by decide)
  · refine mem_attainableShapes_of_ge_three hsort hBox ha3 ?_ ?_ ?_
    · rintro ⟨rfl, _⟩; obtain ⟨k, hk⟩ := hodd; omega
    · rintro ⟨_, rfl, _⟩; obtain ⟨k, hk⟩ := hodd; omega
    · rintro ⟨rfl, rfl, _⟩; exact absurd (show n = 8 by omega ▸ hodd) (by decide)

/-- Theorem 1.1(2) (`\label{thm:main result}`, even `n`): complete sharp classification of
`attainableShapes α` and `boundingBox α \ attainableShapes α` for every even `n` and two-part
partition `α ⊢ n`. -/
theorem thm_main_result_even {n : ℕ} (heven : Even n) {α : n.Partition} (hα : α.parts.card = 2) :
    (n = 2 → attainableShapes α = boundingBox α) ∧
    (∀ hn4 : 4 ≤ n, α.parts = (([n - 1, 1] : List ℕ) : Multiset ℕ) →
      boundingBox α \ attainableShapes α =
        {partitionOfList [n / 2, n / 2]
          (List.forall_mem_cons.mpr ⟨by omega, List.forall_mem_singleton.mpr (by omega)⟩)
          (by obtain ⟨m, rfl⟩ := heven; simp; omega)}) ∧
    (∀ hn4 : n = 4, α.parts = (([2, 2] : List ℕ) : Multiset ℕ) →
      boundingBox α \ attainableShapes α =
        {partitionOfList [2, 1, 1] (by decide) (by simp [hn4])}) ∧
    (∀ hn8 : 8 ≤ n, 4 ∣ n → α.parts = (([n / 2, n / 2] : List ℕ) : Multiset ℕ) →
      boundingBox α \ attainableShapes α =
        {partitionOfList [n - 2, 1, 1]
            (List.forall_mem_cons.mpr ⟨by omega,
              List.forall_mem_cons.mpr ⟨Nat.one_pos, List.forall_mem_singleton.mpr Nat.one_pos⟩⟩)
            (by simp; omega),
          partitionOfList (3 :: List.replicate (n - 3) 1)
            (List.forall_mem_cons.mpr ⟨by decide, fun x hx ↦ by
              rw [(List.mem_replicate.mp hx).2]; exact Nat.one_pos⟩)
            (by simp; omega)}) ∧
    (∀ hn6 : 6 ≤ n, ¬ (4 ∣ n) → α.parts = (([n / 2, n / 2] : List ℕ) : Multiset ℕ) →
      boundingBox α \ attainableShapes α =
        {partitionOfList [n - 2, 1, 1]
          (List.forall_mem_cons.mpr ⟨by omega,
            List.forall_mem_cons.mpr ⟨Nat.one_pos, List.forall_mem_singleton.mpr Nat.one_pos⟩⟩)
          (by simp; omega)}) ∧
    (∀ hn6 : n = 6, α.parts = (([4, 2] : List ℕ) : Multiset ℕ) →
      boundingBox α \ attainableShapes α =
        {partitionOfList [2, 2, 2] (by decide) (by simp [hn6])}) ∧
    (∀ hn8 : n = 8, α.parts = (([5, 3] : List ℕ) : Multiset ℕ) →
      boundingBox α \ attainableShapes α =
        {partitionOfList [2, 2, 2, 2] (by decide) (by simp [hn8])}) ∧
    (α.parts ≠ (([n - 1, 1] : List ℕ) : Multiset ℕ) →
      α.parts ≠ (([n / 2, n / 2] : List ℕ) : Multiset ℕ) →
      (n = 6 → α.parts ≠ (([4, 2] : List ℕ) : Multiset ℕ)) →
      (n = 8 → α.parts ≠ (([5, 3] : List ℕ) : Multiset ℕ)) →
      attainableShapes α = boundingBox α) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    obtain ⟨a₁, a₂, hsort, hparts, hle, hsum, _, ha₂pos⟩ := exists_sort_two_parts hα
    obtain ⟨rfl, rfl⟩ : a₁ = 1 ∧ a₂ = 1 := by omega
    refine Set.Subset.antisymm (attainableShapes_subset_boundingBox α) fun lam hBox ↦ ?_
    have hbd := (mem_boundingBox_iff.mp hBox).1
    rw [boundingRowBound_apply, show α.parts.card = 2 by rw [hα], hparts] at hbd
    have hc_le : (YoungDiagram.ofPartition lam).colLen 0 ≤ 1 := by
      simpa using hbd
    have hne : lam.parts ≠ (([2 / 2, 2 / 2] : List ℕ) : Multiset ℕ) := fun hp ↦ by
      rw [YoungDiagram.colLen_zero_ofPartition, hp] at hc_le; simp at hc_le
    exact mem_attainableShapes_of_alpha_one hsort hBox rfl hne
  · exact fun hn4 hp ↦ boundingBox_sdiff_attainableShapes_hook_even heven hn4 hp
  · exact fun hn4 hp ↦ boundingBox_sdiff_attainableShapes_two_two hn4 hp
  · exact fun hn8 hdvd hp ↦ boundingBox_sdiff_attainableShapes_equal_dvd_four hn8 hdvd hp
  · exact fun hn6 hndvd hp ↦
      boundingBox_sdiff_attainableShapes_equal_not_dvd_four heven hn6 hndvd hp
  · exact fun hn6 hp ↦ boundingBox_sdiff_attainableShapes_four_two hn6 hp
  · exact fun hn8 hp ↦ boundingBox_sdiff_attainableShapes_five_three hn8 hp
  · intro hne_hook hne_eq hne_42 hne_53
    obtain ⟨a₁, a₂, hsort, hparts, hle, hsum, _, ha₂pos⟩ := exists_sort_two_parts hα
    refine Set.Subset.antisymm (attainableShapes_subset_boundingBox α) fun lam hBox ↦ ?_
    rcases (by omega : a₂ = 1 ∨ a₂ = 2 ∨ 3 ≤ a₂) with rfl | rfl | ha3
    · exact absurd (by simpa [show a₁ = n - 1 by omega] using hparts) hne_hook
    · refine mem_attainableShapes_of_alpha_two hsort hBox rfl (fun hp ↦ ?_) (fun hp ↦ ?_)
      · have hn4 : n = 4 := by have := lam.parts_sum; rw [hp] at this; simpa using this.symm
        subst hn4
        exact hne_eq (by simpa [show a₁ = 2 by omega] using hparts)
      · have hn6 : n = 6 := by have := lam.parts_sum; rw [hp] at this; simpa using this.symm
        subst hn6
        exact hne_42 rfl (by simpa [show a₁ = 4 by omega] using hparts)
    · refine mem_attainableShapes_of_ge_three hsort hBox ha3 ?_ ?_ ?_
      · rintro ⟨rfl, _⟩
        exact hne_eq (by rw [hparts, show a₁ = n / 2 by omega])
      · rintro ⟨_, rfl, _⟩
        exact hne_eq (by rw [hparts, show a₁ = n / 2 by omega])
      · rintro ⟨rfl, rfl, _⟩
        exact hne_53 (by omega) (by simpa using hparts)

/-- Full Theorem 1.1 (`\label{thm:main result}`, `main.tex:170-193`) combining odd and even `n`. -/
theorem thm_main_result {n : ℕ} {α : n.Partition} (hα : α.parts.card = 2) :
    (Odd n → attainableShapes α = boundingBox α) ∧
    (∀ heven : Even n,
      (n = 2 → attainableShapes α = boundingBox α) ∧
      (∀ hn4 : 4 ≤ n, α.parts = (([n - 1, 1] : List ℕ) : Multiset ℕ) →
        boundingBox α \ attainableShapes α =
          {partitionOfList [n / 2, n / 2]
            (List.forall_mem_cons.mpr ⟨by omega, List.forall_mem_singleton.mpr (by omega)⟩)
            (by obtain ⟨m, rfl⟩ := heven; simp; omega)}) ∧
      (∀ hn4 : n = 4, α.parts = (([2, 2] : List ℕ) : Multiset ℕ) →
        boundingBox α \ attainableShapes α =
          {partitionOfList [2, 1, 1] (by decide) (by simp [hn4])}) ∧
      (∀ hn8 : 8 ≤ n, 4 ∣ n → α.parts = (([n / 2, n / 2] : List ℕ) : Multiset ℕ) →
        boundingBox α \ attainableShapes α =
          {partitionOfList [n - 2, 1, 1]
              (List.forall_mem_cons.mpr ⟨by omega,
                List.forall_mem_cons.mpr ⟨Nat.one_pos, List.forall_mem_singleton.mpr Nat.one_pos⟩⟩)
              (by simp; omega),
            partitionOfList (3 :: List.replicate (n - 3) 1)
              (List.forall_mem_cons.mpr ⟨by decide, fun x hx ↦ by
                rw [(List.mem_replicate.mp hx).2]; exact Nat.one_pos⟩)
              (by simp; omega)}) ∧
      (∀ hn6 : 6 ≤ n, ¬ (4 ∣ n) → α.parts = (([n / 2, n / 2] : List ℕ) : Multiset ℕ) →
        boundingBox α \ attainableShapes α =
          {partitionOfList [n - 2, 1, 1]
            (List.forall_mem_cons.mpr ⟨by omega,
              List.forall_mem_cons.mpr ⟨Nat.one_pos, List.forall_mem_singleton.mpr Nat.one_pos⟩⟩)
            (by simp; omega)}) ∧
      (∀ hn6 : n = 6, α.parts = (([4, 2] : List ℕ) : Multiset ℕ) →
        boundingBox α \ attainableShapes α =
          {partitionOfList [2, 2, 2] (by decide) (by simp [hn6])}) ∧
      (∀ hn8 : n = 8, α.parts = (([5, 3] : List ℕ) : Multiset ℕ) →
        boundingBox α \ attainableShapes α =
          {partitionOfList [2, 2, 2, 2] (by decide) (by simp [hn8])}) ∧
      (α.parts ≠ (([n - 1, 1] : List ℕ) : Multiset ℕ) →
        α.parts ≠ (([n / 2, n / 2] : List ℕ) : Multiset ℕ) →
        (n = 6 → α.parts ≠ (([4, 2] : List ℕ) : Multiset ℕ)) →
        (n = 8 → α.parts ≠ (([5, 3] : List ℕ) : Multiset ℕ)) →
        attainableShapes α = boundingBox α)) :=
  ⟨fun hodd ↦ thm_main_result_odd hodd hα, fun heven ↦ thm_main_result_even heven hα⟩

/-! ### 5. Counterexamples for literal source discrepancies -/

/-- Counterexample for the literal Theorem 1.1 table at `n = 2`, `α = (1, 1)`:
`α` matches both `(n - 1, 1)` and `(n/2, n/2)` with `¬ (4 ∣ 2)`, yet `α ∉ boundingBox α`,
`boundingBox α \ attainableShapes α = ∅ ≠ {α}`, and `2 - 2 = 0` so no partition has parts
`[2 - 2, 1, 1]`. -/
theorem thm_main_result_literal_counterexample_n2 :
    let α : (2 : ℕ).Partition := partitionOfList [1, 1] (by decide) (by decide)
    α.parts = (([2 - 1, 1] : List ℕ) : Multiset ℕ) ∧
      α.parts = (([2 / 2, 2 / 2] : List ℕ) : Multiset ℕ) ∧
      ¬ (4 ∣ 2) ∧
      α ∉ boundingBox α ∧
      boundingBox α \ attainableShapes α = ∅ ∧
      boundingBox α \ attainableShapes α ≠ {α} ∧
      2 - 2 = 0 ∧
      ∀ lam : (2 : ℕ).Partition, lam.parts ≠ (([2 - 2, 1, 1] : List ℕ) : Multiset ℕ) := by
  let α : (2 : ℕ).Partition := partitionOfList [1, 1] (by decide) (by decide)
  have hαp : α.parts = (([1, 1] : List ℕ) : Multiset ℕ) := parts_partitionOfList _ _ _
  have hcard2 : α.parts.card = 2 := by rw [hαp]; rfl
  have hnot : α ∉ boundingBox α := by
    intro hBox
    have hbd := (mem_boundingBox_iff.mp hBox).1
    rw [boundingRowBound_apply, hcard2, hαp, YoungDiagram.colLen_zero_ofPartition, hαp] at hbd
    simp at hbd
  have hsdiff : boundingBox α \ attainableShapes α = ∅ := by
    rw [(thm_main_result_even (by decide) hcard2).1 rfl, Set.sdiff_self]
  have hne : boundingBox α \ attainableShapes α ≠ {α} := by
    rw [hsdiff]; exact Ne.symm (Set.singleton_ne_empty α)
  refine ⟨hαp, hαp, by decide, hnot, hsdiff, hne, rfl, fun lam hp ↦ ?_⟩
  have h0 := lam.parts_pos (show 0 ∈ lam.parts by rw [hp]; simp)
  omega

/-- Counterexample for the literal Theorem 1.1 table at `n = 4`, `α = (2, 2)`:
`4 ∣ 4` and `α = (4/2, 4/2)`, yet `(3, 1) ∉ boundingBox α` and
`boundingBox α \ attainableShapes α = {(2, 1, 1)} ≠ {(2, 1, 1), (3, 1)}`. -/
theorem thm_main_result_literal_counterexample_n4 :
    let α : (4 : ℕ).Partition := partitionOfList [2, 2] (by decide) (by decide)
    let lam₂₁₁ : (4 : ℕ).Partition := partitionOfList [2, 1, 1] (by decide) (by decide)
    let lam₃₁ : (4 : ℕ).Partition := partitionOfList [3, 1] (by decide) (by decide)
    4 ∣ 4 ∧
      α.parts = (([4 / 2, 4 / 2] : List ℕ) : Multiset ℕ) ∧
      lam₃₁.parts = ((3 :: List.replicate (4 - 3) 1 : List ℕ) : Multiset ℕ) ∧
      lam₃₁ ∉ boundingBox α ∧
      boundingBox α \ attainableShapes α = {lam₂₁₁} ∧
      boundingBox α \ attainableShapes α ≠ {lam₂₁₁, lam₃₁} := by
  let α : (4 : ℕ).Partition := partitionOfList [2, 2] (by decide) (by decide)
  let lam₂₁₁ : (4 : ℕ).Partition := partitionOfList [2, 1, 1] (by decide) (by decide)
  let lam₃₁ : (4 : ℕ).Partition := partitionOfList [3, 1] (by decide) (by decide)
  have hαp : α.parts = (([2, 2] : List ℕ) : Multiset ℕ) := parts_partitionOfList _ _ _
  have h31p : lam₃₁.parts = (([3, 1] : List ℕ) : Multiset ℕ) := parts_partitionOfList _ _ _
  have hsort : α.parts.sort (· ≥ ·) = [2, 2] := sort_parts_two_eq le_rfl hαp
  have hnot : lam₃₁ ∉ boundingBox α :=
    not_three_one_mem_boundingBox_of_alpha_two hsort rfl h31p
  have hsdiff : boundingBox α \ attainableShapes α = {lam₂₁₁} :=
    boundingBox_sdiff_attainableShapes_two_two rfl hαp
  have hne : boundingBox α \ attainableShapes α ≠ {lam₂₁₁, lam₃₁} := by
    intro h
    rw [hsdiff] at h
    have hmem : lam₃₁ ∈ ({lam₂₁₁} : Set (4 : ℕ).Partition) := h ▸ by simp
    rw [Set.mem_singleton_iff] at hmem
    have hparts := congrArg Nat.Partition.parts hmem
    rw [h31p, parts_partitionOfList] at hparts
    exact absurd hparts (by decide)
  exact ⟨by decide, hαp, h31p, hnot, hsdiff, hne⟩

/-- Counterexample refuting the literal `n ∣ 4` typo in Construction 4.14 (`main.tex:1328`):
for `n = 8`, `α = (4, 4)`, and `lam = (3, 1^5)`, `¬ (8 ∣ 4)` holds, yet `4 ∣ 8`,
`lam ∈ boundingBox α`, and `lam ∉ attainableShapes α`. -/
theorem hooks_literal_dvd_four_counterexample :
    let α : (8 : ℕ).Partition := partitionOfList [4, 4] (by decide) (by decide)
    let lam : (8 : ℕ).Partition := partitionOfList [3, 1, 1, 1, 1, 1] (by decide) (by decide)
    ¬ (8 ∣ 4) ∧ 4 ∣ 8 ∧ lam ∈ boundingBox α ∧ lam ∉ attainableShapes α := by
  let α : (8 : ℕ).Partition := partitionOfList [4, 4] (by decide) (by decide)
  let lam : (8 : ℕ).Partition := partitionOfList [3, 1, 1, 1, 1, 1] (by decide) (by decide)
  have hαp : α.parts = (([8 / 2, 8 / 2] : List ℕ) : Multiset ℕ) := parts_partitionOfList _ _ _
  have hlamp : lam.parts = ((3 :: List.replicate (8 - 3) 1 : List ℕ) : Multiset ℕ) :=
    parts_partitionOfList _ _ _
  have hBox : lam ∈ boundingBox α := by
    change partitionOfList (3 :: List.replicate (8 - 3) 1) _ _ ∈ boundingBox α
    exact equal_almost_hook_col_mem_boundingBox (by decide) le_rfl hαp
  have hna : lam ∉ attainableShapes α :=
    unattainable_equal_almost_hook_col (by decide) hαp hlamp
  exact ⟨by decide, by decide, hBox, hna⟩

/-! ### 6. Non-degenerate joint witness theorems -/

/-- Non-degenerate odd witness for Theorem 1.1: for `n = 7` and `α = (4, 3)`, `(3, 2, 2)` belongs
to `boundingBox α` and hence to `attainableShapes α`. -/
theorem thm_main_result_witness_odd :
    let α : (7 : ℕ).Partition := partitionOfList [4, 3] (by decide) (by decide)
    let lam : (7 : ℕ).Partition := partitionOfList [3, 2, 2] (by decide) (by decide)
    Odd 7 ∧ α.parts.card = 2 ∧ lam ∈ boundingBox α ∧ lam ∈ attainableShapes α := by
  let α : (7 : ℕ).Partition := partitionOfList [4, 3] (by decide) (by decide)
  let lam : (7 : ℕ).Partition := partitionOfList [3, 2, 2] (by decide) (by decide)
  have hαp : α.parts = (([4, 3] : List ℕ) : Multiset ℕ) := parts_partitionOfList _ _ _
  have hcard : α.parts.card = 2 := by rw [hαp]; rfl
  have hBox : lam ∈ boundingBox α := by
    have h1n : (1 : ℕ) ∉ α.parts := by rw [hαp]; decide
    have h2n : (2 : ℕ) ∉ α.parts := by rw [hαp]; decide
    rw [mem_boundingBox_iff, boundingRowBound_apply, boundingColBound_apply,
      hcard, Multiset.count_eq_zero.mpr h1n, Multiset.count_eq_zero.mpr h2n]
    simp only [h1n, ↓reduceIte, add_zero]
    refine ⟨?_, ?_⟩
    · rw [YoungDiagram.colLen_zero_ofPartition, parts_partitionOfList]; decide
    · rw [YoungDiagram.rowLen_ofPartition, sort_parts_partitionOfList [3, 2, 2] _ _ (by decide)]
      decide
  have hS : lam ∈ attainableShapes α := by
    rw [thm_main_result_odd (by decide) hcard]; exact hBox
  exact ⟨by decide, hcard, hBox, hS⟩

/-- Non-degenerate even witness for Theorem 1.1: for `n = 8` and `α = (6, 2)`,
`(4, 2, 2) ∈ attainableShapes α`; and for `α' = (5, 3)`,
`boundingBox α' \ attainableShapes α' = {(2, 2, 2, 2)}` while `(3, 3, 2) ∈ attainableShapes α'`. -/
theorem thm_main_result_witness_even :
    let α : (8 : ℕ).Partition := partitionOfList [6, 2] (by decide) (by decide)
    let lam : (8 : ℕ).Partition := partitionOfList [4, 2, 2] (by decide) (by decide)
    let α' : (8 : ℕ).Partition := partitionOfList [5, 3] (by decide) (by decide)
    let lam₂ : (8 : ℕ).Partition := partitionOfList [2, 2, 2, 2] (by decide) (by decide)
    let lam₃ : (8 : ℕ).Partition := partitionOfList [3, 3, 2] (by decide) (by decide)
    lam ∈ attainableShapes α ∧
      boundingBox α' \ attainableShapes α' = {lam₂} ∧
      lam₃ ∈ attainableShapes α' := by
  let α : (8 : ℕ).Partition := partitionOfList [6, 2] (by decide) (by decide)
  let lam : (8 : ℕ).Partition := partitionOfList [4, 2, 2] (by decide) (by decide)
  let α' : (8 : ℕ).Partition := partitionOfList [5, 3] (by decide) (by decide)
  let lam₂ : (8 : ℕ).Partition := partitionOfList [2, 2, 2, 2] (by decide) (by decide)
  let lam₃ : (8 : ℕ).Partition := partitionOfList [3, 3, 2] (by decide) (by decide)
  have hαp : α.parts = (([6, 2] : List ℕ) : Multiset ℕ) := parts_partitionOfList _ _ _
  have hcard : α.parts.card = 2 := by rw [hαp]; rfl
  have hαp' : α'.parts = (([5, 3] : List ℕ) : Multiset ℕ) := parts_partitionOfList _ _ _
  have hcard' : α'.parts.card = 2 := by rw [hαp']; rfl
  have hBox : lam ∈ boundingBox α := by
    have h1n : (1 : ℕ) ∉ α.parts := by rw [hαp]; decide
    have hc1 : α.parts.count 1 = 0 := Multiset.count_eq_zero.mpr h1n
    have hc2 : α.parts.count 2 = 1 := by rw [hαp]; decide
    rw [mem_boundingBox_iff, boundingRowBound_apply, boundingColBound_apply, hcard, hc1, hc2]
    simp only [h1n, ↓reduceIte, add_zero]
    refine ⟨?_, ?_⟩
    · rw [YoungDiagram.colLen_zero_ofPartition, parts_partitionOfList]; decide
    · rw [YoungDiagram.rowLen_ofPartition, sort_parts_partitionOfList [4, 2, 2] _ _ (by decide)]
      decide
  have hS : lam ∈ attainableShapes α := by
    have heq := (thm_main_result_even (by decide) hcard).2.2.2.2.2.2.2
      (by rw [hαp]; decide) (by rw [hαp]; decide) (fun _ ↦ by rw [hαp]; decide)
      (fun _ ↦ by rw [hαp]; decide)
    rw [heq]; exact hBox
  have hsdiff' : boundingBox α' \ attainableShapes α' = {lam₂} :=
    boundingBox_sdiff_attainableShapes_five_three rfl hαp'
  have hBox₃ : lam₃ ∈ boundingBox α' := by
    have h1n : (1 : ℕ) ∉ α'.parts := by rw [hαp']; decide
    have h2n : (2 : ℕ) ∉ α'.parts := by rw [hαp']; decide
    rw [mem_boundingBox_iff, boundingRowBound_apply, boundingColBound_apply,
      hcard', Multiset.count_eq_zero.mpr h1n, Multiset.count_eq_zero.mpr h2n]
    simp only [h1n, ↓reduceIte, add_zero]
    refine ⟨?_, ?_⟩
    · rw [YoungDiagram.colLen_zero_ofPartition, parts_partitionOfList]; decide
    · rw [YoungDiagram.rowLen_ofPartition, sort_parts_partitionOfList [3, 3, 2] _ _ (by decide)]
      decide
  have hS₃ : lam₃ ∈ attainableShapes α' := by
    rw [attainableShapes_eq_boundingBox_sdiff_of_sdiff_eq hsdiff']
    refine ⟨hBox₃, fun hmem ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hmem
    have hp := congrArg Nat.Partition.parts hmem
    rw [parts_partitionOfList, parts_partitionOfList] at hp
    exact absurd hp (by decide)
  exact ⟨hS, hsdiff', hS₃⟩

/-! ### 7. Section 6 open conjectures -/

private theorem two_le_half_of_three_le_card_even {n : ℕ} {α : n.Partition}
    (hr : 3 ≤ α.parts.card) (heven : Even n) : 2 ≤ n / 2 := by
  have hn3 : 3 ≤ n := by
    have hle := Multiset.card_nsmul_le_sum (s := α.parts) (a := 1) fun x hx ↦ α.parts_pos hx
    rw [smul_eq_mul, mul_one, α.parts_sum] at hle
    exact hr.trans hle
  obtain ⟨m, rfl⟩ := heven
  omega

/-- Conjecture 6.1 (`\label{conj: distinct ct}`, `main.tex:1732-1740`):
for every strict partition `α = (α₁, ..., α_r) ⊢ n` (`r ≥ 3`),
(1) if `α_r > 1` then `S_α = B_α`;
(2) if `α_r = 1` and `n` is odd then `S_α = B_α`;
(3) if `α_r = 1` and `n` is even then `B_α \ S_α = {(n/2, n/2)}`. -/
def ConjectureDistinctCycleType : Prop :=
  ∀ {n : ℕ} {α : n.Partition},
    α.parts.Nodup → ∀ hr : 3 ≤ α.parts.card,
      ((1 : ℕ) ∉ α.parts → attainableShapes α = boundingBox α) ∧
      (Odd n → (1 : ℕ) ∈ α.parts → attainableShapes α = boundingBox α) ∧
      (∀ heven : Even n, (1 : ℕ) ∈ α.parts →
        boundingBox α \ attainableShapes α =
          {partitionOfList [n / 2, n / 2]
            (List.forall_mem_cons.mpr ⟨by
              have := two_le_half_of_three_le_card_even hr heven; omega,
              List.forall_mem_singleton.mpr (by
                have := two_le_half_of_three_le_card_even hr heven; omega)⟩)
            (by obtain ⟨m, rfl⟩ := heven; simp; omega)})

/-- Defining equivalence for `ConjectureDistinctCycleType`. -/
@[simp]
theorem conjectureDistinctCycleType_def :
    ConjectureDistinctCycleType ↔
      ∀ {n : ℕ} {α : n.Partition},
        α.parts.Nodup → ∀ hr : 3 ≤ α.parts.card,
          ((1 : ℕ) ∉ α.parts → attainableShapes α = boundingBox α) ∧
          (Odd n → (1 : ℕ) ∈ α.parts → attainableShapes α = boundingBox α) ∧
          (∀ heven : Even n, (1 : ℕ) ∈ α.parts →
            boundingBox α \ attainableShapes α =
              {partitionOfList [n / 2, n / 2]
                (List.forall_mem_cons.mpr ⟨by
                  have := two_le_half_of_three_le_card_even hr heven; omega,
                  List.forall_mem_singleton.mpr (by
                    have := two_le_half_of_three_le_card_even hr heven; omega)⟩)
                (by obtain ⟨m, rfl⟩ := heven; simp; omega)}) :=
  Iff.rfl

/-- Conjecture 6.2 (`\label{conj:coloring}`, `main.tex:1746-1750`):
for every strict partition `α = (α₁, ..., α_r) ⊢ n` with `r ≥ 1` and every `λ ∈ S_α`, there exists
an admissible `Q ∈ SYT(λ)` such that `Q^↑` admits an `α`-coloring. -/
def ConjectureStrictAlphaColoring : Prop :=
  ∀ {n : ℕ} {α : n.Partition},
    α.parts.Nodup → 1 ≤ α.parts.card →
      ∀ lam ∈ attainableShapes α,
        ∃ Q : StandardYoungTableau (YoungDiagram.ofPartition lam),
          IsAdmissible Q ∧ Nonempty (AlphaColoring α lam Q)

/-- Defining equivalence for `ConjectureStrictAlphaColoring`. -/
@[simp]
theorem conjectureStrictAlphaColoring_def :
    ConjectureStrictAlphaColoring ↔
      ∀ {n : ℕ} {α : n.Partition},
        α.parts.Nodup → 1 ≤ α.parts.card →
          ∀ lam ∈ attainableShapes α,
            ∃ Q : StandardYoungTableau (YoungDiagram.ofPartition lam),
              IsAdmissible Q ∧ Nonempty (AlphaColoring α lam Q) :=
  Iff.rfl

/-- The `r = 1` case of Conjecture 6.2: when `α` has one part, every
`lam ∈ attainableShapes α` admits an `α`-coloring of `T_λ^↑` via `canonicalCycle`. -/
theorem conjectureStrictAlphaColoring_one_part {n : ℕ} {α : n.Partition}
    (hcard : α.parts.card = 1) {lam : n.Partition} (hlam : lam ∈ attainableShapes α) :
    ∃ Q : StandardYoungTableau (YoungDiagram.ofPartition lam),
      IsAdmissible Q ∧ Nonempty (AlphaColoring α lam Q) := by
  obtain ⟨m, hm⟩ := Multiset.card_eq_one.mp hcard
  have hmn : m = n := by have hs := α.parts_sum; rw [hm, Multiset.sum_singleton] at hs; exact hs
  subst hmn
  have hn : 0 < m := α.parts_pos (by rw [hm]; simp)
  have hα_ind : α = _root_.Nat.Partition.indiscrete m :=
    _root_.Nat.Partition.ext (by rw [hm, _root_.Nat.Partition.indiscrete_parts hn.ne'])
  subst hα_ind
  have hBox : lam ∈ boundingBox (_root_.Nat.Partition.indiscrete m) :=
    attainableShapes_subset_boundingBox _ hlam
  let μ := YoungDiagram.ofPartition lam
  let Q := StandardYoungTableau.colSuperstandard μ
  have hsort : (_root_.Nat.Partition.indiscrete m).parts.sort (· ≥ ·) = [m] := by
    rw [_root_.Nat.Partition.indiscrete_parts hn.ne', Multiset.sort_singleton]
  let col : ↥μ.cells → Fin (_root_.Nat.Partition.indiscrete m).parts.card :=
    fun _ ↦ ⟨0, by rw [hcard]; exact Nat.one_pos⟩
  have hfib : ∀ i, colorFiber μ col i = Finset.univ := fun i ↦ by
    ext u; simp only [mem_colorFiber, Finset.mem_univ, iff_true]
    exact Fin.ext
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq i.isLt hcard))).symm
  have hpermuted : (canonicalCycleTableau hn hBox).toTableau =
      colorPermutedTableau Q.toTableau col := by
    ext c
    rw [toTableau_canonicalCycleTableau, relabelOfCard_canonicalCycle_apply,
      colorPermutedTableau_apply, hfib (col c)]
  refine ⟨Q, isAdmissible_colSuperstandard μ, ⟨{
    mem_boundingBox := hBox
    color := col
    card_colorFiber := fun i ↦ by
      have hi0 : i.val = 0 :=
        Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq i.isLt hcard))
      rw [hfib i, Finset.card_univ, Fintype.card_coe,
        show μ.cells.card = m from YoungDiagram.card_ofPartition lam]
      simp only [hi0, hsort, List.getElem_cons_zero]
    permutedSYT := canonicalCycleTableau hn hBox
    toTableau_permutedSYT := hpermuted }⟩⟩

/-- `IsHorizontalStrip k mu lam` holds when `lam : (n + k).Partition` is obtained from
`mu : n.Partition` by adding `k` boxes with no two in the same column. -/
def IsHorizontalStrip (k : ℕ) {n : ℕ} (mu : n.Partition) (lam : (n + k).Partition) : Prop :=
  YoungDiagram.ofPartition mu ≤ YoungDiagram.ofPartition lam ∧
    ∀ j : ℕ, (YoungDiagram.ofPartition lam).colLen j ≤
      (YoungDiagram.ofPartition mu).colLen j + 1

/-- Unfolding equivalence for `IsHorizontalStrip`. -/
@[simp]
theorem isHorizontalStrip_iff (k : ℕ) {n : ℕ} (mu : n.Partition) (lam : (n + k).Partition) :
    IsHorizontalStrip k mu lam ↔
      YoungDiagram.ofPartition mu ≤ YoungDiagram.ofPartition lam ∧
        ∀ j : ℕ, (YoungDiagram.ofPartition lam).colLen j ≤
          (YoungDiagram.ofPartition mu).colLen j + 1 :=
  Iff.rfl

/-- Conjecture 6.5 (`\label{conj: almost pieri}`, `main.tex:1813-1829`):
for `α = (α₁, ..., α_r) ⊢ n` with `r ≥ 1`, `α_r > 1`, positive `k`, and
`α_tilde = (α₁, ..., α_r, 1^k)`, `S_{α_tilde}` consists of all `λ ∈ B_{α_tilde}` obtained from some
`μ ∈ S_α` by adding `k` boxes with no two in the same column, such that if `λ'_1 = 2` then all `k`
boxes are added to the first row. -/
def ConjectureAlmostPieri : Prop :=
  ∀ {n k : ℕ} {α : n.Partition} {α_tilde : (n + k).Partition},
    1 ≤ α.parts.card → (∀ x ∈ α.parts, 1 < x) → 1 ≤ k →
      α_tilde.parts = α.parts + Multiset.replicate k 1 →
      attainableShapes α_tilde =
        {lam ∈ boundingBox α_tilde |
          ∃ mu ∈ attainableShapes α, IsHorizontalStrip k mu lam ∧
            ((YoungDiagram.ofPartition lam).colLen 0 = 2 →
              ∀ i j : ℕ, (i, j) ∈ YoungDiagram.ofPartition lam →
                (i, j) ∉ YoungDiagram.ofPartition mu → i = 0)}

/-- Defining equivalence for `ConjectureAlmostPieri`. -/
@[simp]
theorem conjectureAlmostPieri_def :
    ConjectureAlmostPieri ↔
      ∀ {n k : ℕ} {α : n.Partition} {α_tilde : (n + k).Partition},
        1 ≤ α.parts.card → (∀ x ∈ α.parts, 1 < x) → 1 ≤ k →
          α_tilde.parts = α.parts + Multiset.replicate k 1 →
          attainableShapes α_tilde =
            {lam ∈ boundingBox α_tilde |
              ∃ mu ∈ attainableShapes α, IsHorizontalStrip k mu lam ∧
                ((YoungDiagram.ofPartition lam).colLen 0 = 2 →
                  ∀ i j : ℕ, (i, j) ∈ YoungDiagram.ofPartition lam →
                    (i, j) ∉ YoungDiagram.ofPartition mu → i = 0)} :=
  Iff.rfl

/-- Conjecture 6.6 (`\label{conj:alpha-coloring}`, `main.tex:1831-1836`):
with `α` and `α_tilde` as in Conjecture 6.5, if `Q ∈ SYT(μ)` is admissible and `Q^↑` admits an
`α`-coloring, and `λ` is obtained from `μ` as in Conjecture 6.5, then there exists an admissible
`Q_tilde ∈ SYT(λ)` such that `Q_tilde^↑` admits an `α_tilde`-coloring. -/
def ConjectureAlmostPieriColoring : Prop :=
  ∀ {n k : ℕ} {α : n.Partition} {α_tilde : (n + k).Partition},
    1 ≤ α.parts.card → (∀ x ∈ α.parts, 1 < x) → 1 ≤ k →
      α_tilde.parts = α.parts + Multiset.replicate k 1 →
      ∀ {mu : n.Partition} (Q : StandardYoungTableau (YoungDiagram.ofPartition mu)),
        IsAdmissible Q → Nonempty (AlphaColoring α mu Q) →
        ∀ {lam : (n + k).Partition},
          lam ∈ boundingBox α_tilde →
          IsHorizontalStrip k mu lam →
          ((YoungDiagram.ofPartition lam).colLen 0 = 2 →
            ∀ i j : ℕ, (i, j) ∈ YoungDiagram.ofPartition lam →
              (i, j) ∉ YoungDiagram.ofPartition mu → i = 0) →
          ∃ Q_tilde : StandardYoungTableau (YoungDiagram.ofPartition lam),
            IsAdmissible Q_tilde ∧ Nonempty (AlphaColoring α_tilde lam Q_tilde)

/-- Defining equivalence for `ConjectureAlmostPieriColoring`. -/
@[simp]
theorem conjectureAlmostPieriColoring_def :
    ConjectureAlmostPieriColoring ↔
      ∀ {n k : ℕ} {α : n.Partition} {α_tilde : (n + k).Partition},
        1 ≤ α.parts.card → (∀ x ∈ α.parts, 1 < x) → 1 ≤ k →
          α_tilde.parts = α.parts + Multiset.replicate k 1 →
          ∀ {mu : n.Partition} (Q : StandardYoungTableau (YoungDiagram.ofPartition mu)),
            IsAdmissible Q → Nonempty (AlphaColoring α mu Q) →
            ∀ {lam : (n + k).Partition},
              lam ∈ boundingBox α_tilde →
              IsHorizontalStrip k mu lam →
              ((YoungDiagram.ofPartition lam).colLen 0 = 2 →
                ∀ i j : ℕ, (i, j) ∈ YoungDiagram.ofPartition lam →
                  (i, j) ∉ YoungDiagram.ofPartition mu → i = 0) →
              ∃ Q_tilde : StandardYoungTableau (YoungDiagram.ofPartition lam),
                IsAdmissible Q_tilde ∧ Nonempty (AlphaColoring α_tilde lam Q_tilde) :=
  Iff.rfl

end Papers.arxiv_2412_18058
