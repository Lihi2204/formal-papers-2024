module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Huang, Yi Zhang, "On a $d$-degree
   Erd\H{o}s-Ko-Rado Theorem", arXiv:2407.14091 (v1), https://arxiv.org/abs/2407.14091v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Combinatorics.SetFamily.JohnsonIncidence

/-!
# Concrete Threshold, Non-Uniqueness, and Chvátal Witnesses for $d$-Degree EKR

This file formalizes the three explicit finite-set witnesses from Sections 1 and 4 of
`arXiv:2407.14091v1`:

1. **Threshold sharpness at $(n, k, d) = (6, 3, 2)$**: the unique $2$-$(6, 3, 2)$-design
   `designSixThreeTwo` on `Fin 6` has 10 triples, is $3$-uniform and intersecting, and has
   minimum $2$-degree $2 > \binom{6 - 3}{3 - 3} = 1$, showing that $n \ge 2k + 1$ cannot be
   relaxed to $n = 2k$ for $d = 2$.
2. **Non-uniqueness at $(n, k, d) = (7, 3, 2)$**: the Fano-plane family `fanoSevenThreeTwo` on
   `Fin 7` has 7 triples, is $3$-uniform, intersecting, and not a $1$-star, yet attains
   equality $\delta_2 = 1 = \binom{7 - 3}{3 - 3}$.
3. **Failure of Chvátal's inequality for $d \ge 1$**: for every odd $n = 2m + 1$ ($m \ge 1$) and
   every $1 \le d \le 2m$, the intersecting family $\mathcal{F} = \binom{[n]}{\ge m + 1}$ inside the
   hereditary family $\mathcal{G} = 2^{[n]}$ satisfies
   $\delta_d(\mathcal{F}) > \delta_d(\mathcal{G}_i)$ for all $i \in [n]$.

## Main declarations

- `Papers.arxiv_2407_14091.designSixThreeTwo`, `Papers.arxiv_2407_14091.designSixThreeTwo_def`:
  explicit $2$-$(6, 3, 2)$-design on `Fin 6`.
- `Papers.arxiv_2407_14091.designSixThreeTwo_counterexample`: sharpness witness at
  $(n, k, d) = (6, 3, 2)$.
- `Papers.arxiv_2407_14091.fanoSevenThreeTwo`, `Papers.arxiv_2407_14091.fanoSevenThreeTwo_def`:
  explicit Fano-plane family on `Fin 7`.
- `Papers.arxiv_2407_14091.fanoSevenThreeTwo_tight_non_star`: non-uniqueness tight witness at
  $(n, k, d) = (7, 3, 2)$.
- `Papers.arxiv_2407_14091.chvatal_dDegree_counterexample`: counterexample to the $d$-degree
  analogue of Chvátal's conjecture on $\mathrm{Fin}(2m + 1)$ for $m \ge 1$ and $1 \le d \le 2m$.

## Source correspondence

Anchored to `arXiv:2407.14091v1`:

- Section 1, $(6, 3, 2)$ sharpness remark (line 133): `Papers.arxiv_2407_14091.designSixThreeTwo`,
  `Papers.arxiv_2407_14091.designSixThreeTwo_counterexample`.
- Section 4, $(7, 3, 2)$ Fano-plane non-uniqueness remark (line 288):
  `Papers.arxiv_2407_14091.fanoSevenThreeTwo`,
  `Papers.arxiv_2407_14091.fanoSevenThreeTwo_tight_non_star`.
- Section 4, Chvátal $d \ge 1$ counterexample remark (line 299):
  `Papers.arxiv_2407_14091.chvatal_dDegree_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2407_14091

open Finset

/-! ### 1. Section 1 threshold-sharpness witness `(n, k, d) = (6, 3, 2)` -/

/-- Explicit $2$-$(6, 3, 2)$-design on `Fin 6` obtained from the source blocks
`{6,1,2}`, `{6,1,3}`, `{6,2,4}`, `{6,3,5}`, `{6,4,5}`, `{1,2,5}`, `{1,3,4}`, `{1,4,5}`,
`{2,3,4}`, `{2,3,5}` via `i ↦ i - 1`. -/
def designSixThreeTwo : Finset (Finset (Fin 6)) :=
  { {5, 0, 1}, {5, 0, 2}, {5, 1, 3}, {5, 2, 4}, {5, 3, 4},
    {0, 1, 4}, {0, 2, 3}, {0, 3, 4}, {1, 2, 3}, {1, 2, 4} }

/-- Definitional unfolding of `designSixThreeTwo`. -/
theorem designSixThreeTwo_def :
    designSixThreeTwo =
      { {5, 0, 1}, {5, 0, 2}, {5, 1, 3}, {5, 2, 4}, {5, 3, 4},
        {0, 1, 4}, {0, 2, 3}, {0, 3, 4}, {1, 2, 3}, {1, 2, 4} } := rfl

private def designSixThreeTwoBlock : Fin 10 → Finset (Fin 6)
  | 0 => {5, 0, 1}
  | 1 => {5, 0, 2}
  | 2 => {5, 1, 3}
  | 3 => {5, 2, 4}
  | 4 => {5, 3, 4}
  | 5 => {0, 1, 4}
  | 6 => {0, 2, 3}
  | 7 => {0, 3, 4}
  | 8 => {1, 2, 3}
  | 9 => {1, 2, 4}

/-- Threshold-sharpness witness at `(n, k, d) = (6, 3, 2)`: `designSixThreeTwo` is a $3$-uniform
intersecting family of size `10` on `Fin 6` with minimum $2$-degree `2`, strictly exceeding
`C(6 - 2 - 1, 3 - 2 - 1) = 1`. -/
theorem designSixThreeTwo_counterexample :
    Nontrivial (Fin 6) ∧
      (designSixThreeTwo : Set (Finset (Fin 6))).Sized 3 ∧
      (designSixThreeTwo : Set (Finset (Fin 6))).Intersecting ∧
      #designSixThreeTwo = 10 ∧
      designSixThreeTwo.minDegreeAt 2 = 2 ∧
      (Fintype.card (Fin 6) - 2 - 1).choose (3 - 2 - 1) <
        designSixThreeTwo.minDegreeAt 2 := by
  have hsized_aux : ∀ A ∈ designSixThreeTwo, #A = 3 := by decide
  have hsized : (designSixThreeTwo : Set (Finset (Fin 6))).Sized 3 :=
    fun _ hA ↦ hsized_aux _ (mem_coe.mp hA)
  have hblk : ∀ A ∈ designSixThreeTwo, ∃ i : Fin 10, A = designSixThreeTwoBlock i := by decide
  have hint_idx : ∀ i j : Fin 10,
      ∃ x : Fin 6, x ∈ designSixThreeTwoBlock i ∧ x ∈ designSixThreeTwoBlock j := by
    decide
  have hint : (designSixThreeTwo : Set (Finset (Fin 6))).Intersecting := by
    intro A hA B hB
    obtain ⟨i, rfl⟩ := hblk A (mem_coe.mp hA)
    obtain ⟨j, rfl⟩ := hblk B (mem_coe.mp hB)
    exact not_disjoint_iff.mpr (hint_idx i j)
  have hdeg : ∀ S : Finset (Fin 6), #S = 2 → #(designSixThreeTwo.starAt S) = 2 := by
    intro S hS
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
  have hmin : designSixThreeTwo.minDegreeAt 2 = 2 := by
    refine le_antisymm ?_ ?_
    · exact (Finset.minDegreeAt_le_card_starAt designSixThreeTwo
        (X := ({0, 1} : Finset (Fin 6))) (by decide)).trans_eq (by decide)
    · rw [Finset.le_minDegreeAt_iff (by simp)]
      intro S hS
      exact (hdeg S hS).ge
  refine ⟨inferInstance, hsized, hint, by decide, hmin, ?_⟩
  rw [hmin, Fintype.card_fin]
  decide

/-! ### 2. Section 4 non-uniqueness tight witness `(n, k, d) = (7, 3, 2)` -/

/-- Explicit Fano-plane family on `Fin 7` whose lines are `{i, i + 1, i + 3}` for `i : Fin 7`. -/
def fanoSevenThreeTwo : Finset (Finset (Fin 7)) :=
  (Finset.univ : Finset (Fin 7)).image (fun i ↦ {i, i + 1, i + 3})

/-- Definitional unfolding of `fanoSevenThreeTwo`. -/
theorem fanoSevenThreeTwo_def :
    fanoSevenThreeTwo =
      (Finset.univ : Finset (Fin 7)).image (fun i ↦ {i, i + 1, i + 3}) := rfl

/-- Non-uniqueness tight witness at `(n, k, d) = (7, 3, 2)`: `fanoSevenThreeTwo` is a
$3$-uniform intersecting family of size `7` on `Fin 7` that is not a $1$-star, yet attains
`minDegreeAt 2 = 1 = C(7 - 2 - 1, 3 - 2 - 1)`. -/
theorem fanoSevenThreeTwo_tight_non_star :
    Nontrivial (Fin 7) ∧
      (fanoSevenThreeTwo : Set (Finset (Fin 7))).Sized 3 ∧
      (fanoSevenThreeTwo : Set (Finset (Fin 7))).Intersecting ∧
      #fanoSevenThreeTwo = 7 ∧
      fanoSevenThreeTwo.minDegreeAt 2 = 1 ∧
      fanoSevenThreeTwo.minDegreeAt 2 =
        (Fintype.card (Fin 7) - 2 - 1).choose (3 - 2 - 1) ∧
      ¬ (fanoSevenThreeTwo : Set (Finset (Fin 7))).IsStarFamily := by
  have hsized : (fanoSevenThreeTwo : Set (Finset (Fin 7))).Sized 3 := by
    intro A hA
    simp only [mem_coe, fanoSevenThreeTwo_def, mem_image, mem_univ, true_and] at hA
    obtain ⟨i, rfl⟩ := hA
    fin_cases i <;> decide
  have hint : (fanoSevenThreeTwo : Set (Finset (Fin 7))).Intersecting := by
    intro A hA B hB
    simp only [mem_coe, fanoSevenThreeTwo_def, mem_image, mem_univ, true_and] at hA hB
    obtain ⟨i, rfl⟩ := hA
    obtain ⟨j, rfl⟩ := hB
    fin_cases i <;> fin_cases j <;> decide
  have hdeg : ∀ S : Finset (Fin 7), #S = 2 → #(fanoSevenThreeTwo.starAt S) = 1 := by
    intro S hS
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
  have hmin : fanoSevenThreeTwo.minDegreeAt 2 = 1 := by
    refine le_antisymm ?_ ?_
    · exact (Finset.minDegreeAt_le_card_starAt fanoSevenThreeTwo
        (X := ({0, 1} : Finset (Fin 7))) (by decide)).trans_eq (by decide)
    · rw [Finset.le_minDegreeAt_iff (by simp)]
      intro S hS
      exact (hdeg S hS).ge
  have hmiss : ∀ x₀ : Fin 7, ∃ A ∈ fanoSevenThreeTwo, x₀ ∉ A := by
    intro x₀
    fin_cases x₀ <;> decide
  have hnot_star : ¬ (fanoSevenThreeTwo : Set (Finset (Fin 7))).IsStarFamily := by
    rintro ⟨x₀, hx₀⟩
    obtain ⟨A, hA, hnot⟩ := hmiss x₀
    exact hnot (hx₀ hA)
  refine ⟨inferInstance, hsized, hint, by decide, hmin, ?_, hnot_star⟩
  rw [hmin, Fintype.card_fin]
  decide

/-! ### 3. Section 4 Chvátal `d ≥ 1` counterexample on odd ground sets -/

/-- Counterexample to the $d$-degree generalization of Chvátal's conjecture: for `m ≥ 1` and
`1 ≤ d ≤ 2 * m`, on `Fin (2 * m + 1)`, the full power set `𝒢` is hereditary (`IsLowerSet`),
`ℱ = {A | m + 1 ≤ #A}` is an intersecting subfamily of `𝒢`, and every $1$-star `𝒢_i`
satisfies `𝒢_i.minDegreeAt d < ℱ.minDegreeAt d`. -/
theorem chvatal_dDegree_counterexample {m d : ℕ} (hm : 1 ≤ m) (hd1 : 1 ≤ d)
    (hdm : d ≤ 2 * m) :
    let 𝒢 : Finset (Finset (Fin (2 * m + 1))) :=
      (Finset.univ : Finset (Fin (2 * m + 1))).powerset
    let ℱ : Finset (Finset (Fin (2 * m + 1))) := 𝒢.filter (fun A ↦ m + 1 ≤ #A)
    IsLowerSet (𝒢 : Set (Finset (Fin (2 * m + 1)))) ∧
      ℱ ⊆ 𝒢 ∧
      (ℱ : Set (Finset (Fin (2 * m + 1)))).Intersecting ∧
      ∀ i : Fin (2 * m + 1), (𝒢.filter (i ∈ ·)).minDegreeAt d < ℱ.minDegreeAt d := by
  intro 𝒢 ℱ
  refine ⟨?_, Finset.filter_subset _ _, ?_, fun i ↦ ?_⟩
  · intro A B hBA hA
    simp [𝒢]
  · intro A hA B hB hdisj
    rw [mem_coe, mem_filter] at hA hB
    have hunion : #(A ∪ B) = #A + #B := card_union_of_disjoint hdisj
    have hle : #(A ∪ B) ≤ 2 * m + 1 := by
      simpa using card_le_univ (A ∪ B)
    omega
  · have hgi_le : (𝒢.filter (i ∈ ·)).minDegreeAt d ≤ 2 ^ (2 * m - d) := by
      have herase : d ≤ #(univ.erase i) := by
        rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
        omega
      obtain ⟨S, hSU, hScard⟩ := exists_subset_card_eq herase
      have hiS : i ∉ S := fun hi ↦ (mem_erase.mp (hSU hi)).1 rfl
      have hcard_star : #((𝒢.filter (i ∈ ·)).starAt S) = 2 ^ (2 * m - d) := by
        have hbij : #((𝒢.filter (i ∈ ·)).starAt S) =
            #((univ \ insert i S).powerset) := by
          refine card_nbij' (fun A ↦ A \ insert i S) (fun T ↦ T ∪ insert i S)
            ?_ ?_ ?_ ?_
          · intro A hA
            rw [mem_coe, mem_powerset]
            exact sdiff_subset_sdiff (subset_univ A) Subset.rfl
          · intro T hT
            rw [mem_coe, mem_powerset, subset_sdiff] at hT
            rw [mem_coe, mem_starAt, mem_filter]
            refine ⟨⟨mem_powerset.mpr (subset_univ _),
              mem_union_right _ (mem_insert_self i S)⟩,
              (subset_insert i S).trans subset_union_right⟩
          · intro A hA
            rw [mem_coe, mem_starAt, mem_filter] at hA
            have hins : insert i S ⊆ A := insert_subset_iff.mpr ⟨hA.1.2, hA.2⟩
            exact sdiff_union_of_subset hins
          · intro T hT
            rw [mem_coe, mem_powerset, subset_sdiff] at hT
            exact union_sdiff_cancel_right hT.2
        rw [hbij, card_powerset, card_sdiff, inter_eq_left.mpr (subset_univ _),
          card_univ, Fintype.card_fin, card_insert_of_notMem hiS, hScard]
        congr 1
        omega
      exact (minDegreeAt_le_card_starAt _ hScard).trans_eq hcard_star
    have hlt_f : 2 ^ (2 * m - d) < ℱ.minDegreeAt d := by
      rw [← Nat.add_one_le_iff, le_minDegreeAt_iff (by simp; omega)]
      intro S hScard
      rw [Nat.add_one_le_iff]
      let U : Finset (Fin (2 * m + 1)) := univ \ S
      let Aplus : Finset (Finset (Fin (2 * m + 1))) :=
        U.powerset.filter (fun T ↦ m + 1 ≤ d + #T)
      let Aminus : Finset (Finset (Fin (2 * m + 1))) :=
        U.powerset.filter (fun T ↦ d + #T < m + 1)
      have hUcard : #U = 2 * m + 1 - d := by
        rw [card_sdiff, inter_eq_left.mpr (subset_univ S), card_univ, Fintype.card_fin, hScard]
      have hstar_eq : #(ℱ.starAt S) = #Aplus := by
        refine card_nbij' (fun A ↦ A \ S) (fun T ↦ T ∪ S) ?_ ?_ ?_ ?_
        · intro A hA
          rw [mem_coe, mem_starAt, mem_filter] at hA
          rw [mem_coe, mem_filter, mem_powerset]
          refine ⟨sdiff_subset_sdiff (subset_univ A) Subset.rfl, ?_⟩
          have hcardA : #(A \ S) + #S = #A := by
            rw [← card_union_of_disjoint sdiff_disjoint, sdiff_union_of_subset hA.2]
          dsimp only
          omega
        · intro T hT
          rw [mem_coe, mem_filter, mem_powerset] at hT
          have hdisj : Disjoint T S := (subset_sdiff.mp hT.1).2
          rw [mem_coe, mem_starAt, mem_filter]
          refine ⟨⟨mem_powerset.mpr (subset_univ _), ?_⟩, subset_union_right⟩
          rw [card_union_of_disjoint hdisj, hScard]
          omega
        · intro A hA
          rw [mem_coe, mem_starAt] at hA
          exact sdiff_union_of_subset hA.2
        · intro T hT
          rw [mem_coe, mem_filter, mem_powerset, subset_sdiff] at hT
          exact union_sdiff_cancel_right hT.1.2
      have hsum : #Aplus + #Aminus = 2 * 2 ^ (2 * m - d) := by
        have hpart := card_filter_add_card_filter_not (s := U.powerset)
          (fun T ↦ m + 1 ≤ d + #T)
        have hnot : U.powerset.filter (fun T ↦ ¬ m + 1 ≤ d + #T) = Aminus := by
          ext T
          simp [Aminus]
        rw [hnot, card_powerset, hUcard] at hpart
        have hpow : 2 ^ (2 * m + 1 - d) = 2 * 2 ^ (2 * m - d) := by
          rw [show 2 * m + 1 - d = (2 * m - d) + 1 by omega, pow_succ']
        rw [hpow] at hpart
        exact hpart
      have hlt_card : #Aminus < #Aplus := by
        by_cases hdm_small : d ≤ m
        · have himage_sub : Aminus.image (fun T ↦ U \ T) ⊆ Aplus := by
            intro T' hT'
            obtain ⟨T, hT, rfl⟩ := mem_image.mp hT'
            rw [mem_filter, mem_powerset] at hT
            rw [mem_filter, mem_powerset]
            have hcard_sdiff : #(U \ T) = #U - #T := by
              rw [card_sdiff, inter_eq_left.mpr hT.1]
            exact ⟨sdiff_subset, by omega⟩
          have himage_card : #(Aminus.image (fun T ↦ U \ T)) = #Aminus := by
            refine card_image_of_injOn fun T₁ hT₁ T₂ hT₂ heq ↦ ?_
            rw [mem_coe, mem_filter, mem_powerset] at hT₁ hT₂
            have h1 := congrArg (fun X ↦ U \ X) heq
            rwa [Finset.sdiff_sdiff_eq_self hT₁.1, Finset.sdiff_sdiff_eq_self hT₂.1] at h1
          obtain ⟨T₀, hT₀U, hT₀card⟩ := exists_subset_card_eq (by omega : m ≤ #U)
          have hT₀_mem : T₀ ∈ Aplus :=
            mem_filter.mpr ⟨mem_powerset.mpr hT₀U, by omega⟩
          have hT₀_not : T₀ ∉ Aminus.image (fun T ↦ U \ T) := by
            intro hmem
            obtain ⟨T, hT, hTeq⟩ := mem_image.mp hmem
            rw [mem_filter, mem_powerset] at hT
            have hcard_T : #T = #U - #T₀ := by
              rw [← Finset.sdiff_sdiff_eq_self hT.1, hTeq, card_sdiff, inter_eq_left.mpr hT₀U]
            omega
          rw [← himage_card]
          exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨himage_sub, fun heq ↦ hT₀_not (heq ▸ hT₀_mem)⟩)
        · have hminus_empty : Aminus = ∅ := by
            rw [filter_eq_empty_iff]
            intro T _
            omega
          have hplus_nonempty : Aplus.Nonempty :=
            ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset U), by omega⟩⟩
          rw [hminus_empty, card_empty]
          exact card_pos.mpr hplus_nonempty
      rw [hstar_eq]
      omega
    exact hgi_le.trans_lt hlt_f

end Papers.arxiv_2407_14091
