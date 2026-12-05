module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2406_10825.Engines

/-!
# Optimal Few-Weight Affine Solomon–Stiffler Codes (`arXiv:2406.10825`, Section 3)

Formalizes Section 3 of Hao Chen, *Griesmer and Optimal Linear Codes from the Affine
Solomon–Stiffler Construction* (`main.tex`, lines 283–375):
exact weight distributions, nonzero weight counts, and minimum Hamming distances for
`subspaceComplementCode` when `∑ j, finrank F (S j) = k`, Theorems 3–5, Corollary 3, Examples 5–8,
and disproofs of all Section 3 errata.

## Main declarations

* `Papers.arxiv_2406_10825.weightDistribution_subspaceComplementCode_of_sum_finrank_eq`,
  `Papers.arxiv_2406_10825.nonzeroWeightCount_subspaceComplementCode_of_sum_finrank_eq`,
  `Papers.arxiv_2406_10825.hammingMinDist_subspaceComplementCode_of_sum_finrank_eq`,
  `Papers.arxiv_2406_10825.nonzeroWeightCount_eq_of_weightList`,
  `Papers.arxiv_2406_10825.hammingMinDist_eq_of_weightList`.
* `Papers.arxiv_2406_10825.theorem_three_m_one_counterexample`,
  `Papers.arxiv_2406_10825.theorem_three_weightDistribution`,
  `Papers.arxiv_2406_10825.theorem_three_repaired`,
  `Papers.arxiv_2406_10825.example_five`,
  `Papers.arxiv_2406_10825.corollary_three`,
  `Papers.arxiv_2406_10825.example_six`.
* `Papers.arxiv_2406_10825.theorem_four_not_optimal_four_two`,
  `Papers.arxiv_2406_10825.theorem_four_defect_ne_two_binary`,
  `Papers.arxiv_2406_10825.example_seven_weight_counterexample`,
  `Papers.arxiv_2406_10825.theorem_four_weightDistribution`,
  `Papers.arxiv_2406_10825.theorem_four_repaired`,
  `Papers.arxiv_2406_10825.example_seven`.
* `Papers.arxiv_2406_10825.theorem_five_not_optimal_three_one`,
  `Papers.arxiv_2406_10825.theorem_five_not_optimal_three_two`,
  `Papers.arxiv_2406_10825.example_eight_weight_counterexample`,
  `Papers.arxiv_2406_10825.theorem_five_part1_repaired`,
  `Papers.arxiv_2406_10825.theorem_five_part2`,
  `Papers.arxiv_2406_10825.example_eight`.

## Source correspondence

Formalizes Section 3 (`main.tex:283–375`): Theorems 3–5, Corollary 3, Examples 5–8.

## Formalization Notes

* **Theorem 3 (`main.tex:292`)**: omits `m ≥ 2`; disproved at `q = 3, m = 1` via `[4, 2, 3]_3`.
* **Corollary 3 proof (`main.tex:324`)**: claims defect `1` from Theorem 1; Theorem 2(1) gives `0`.
* **Theorem 4 & Example 7 (`main.tex:331–348`)**: optimality fails at `q = 4, m = 2`
  (`[4050, 6, 3037]_4` exists; holds for `3 ≤ m` or `q ≤ 3`); binary defect is `1`, not `2`;
  table counts should be `3*(q^m - 1)^2` and `(q^m - 1)^3` (`A_88 = 64 ≠ 40`, `A_92 = 48 ≠ 72` at
  `q = 5, m = 1`).
* **Theorem 5 & Example 8 (`main.tex:353–369`)**: for `q = 3`, optimality fails at `m = 1`
  (`[68, 4, 45]_3`) and `m = 2` (`[2144, 7, 1429]_3`), holds for `3 ≤ m` (and all `1 ≤ m` at
  `q = 2`); table counts should be `(q^m - 1)^2`, `2*(q^m - 1)*(q^(m+1) - 1)`, and
  `(q^m - 1)^2*(q^(m+1) - 1)` (`A_56 = 63 ≠ 91`, `A_58 = 42 ≠ 8`, `A_60 = 16 ≠ 22` at `q=2, m=2`).
-/

public section
open Finset Function TauCeti CodingTheory
namespace Papers.arxiv_2406_10825
section WeightHelpers
/-- Closed-form weight distribution of `subspaceComplementCode S` for every `w : ℕ` when `S` is a
direct-sum family (`iSupIndep S`) whose dimensions sum to `k`. -/
theorem weightDistribution_subspaceComplementCode_of_sum_finrank_eq {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {k h : ℕ} (hk : 1 ≤ k) {S : Fin h → Submodule F (Fin k → F)}
    (hiSup : iSupIndep S) (hdim : ∀ i : Fin h, 1 ≤ Module.finrank F (S i))
    (hsum : ∑ j : Fin h, Module.finrank F (S j) = k)
    (hcond2 : ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ k - Fintype.card F ^ (k - 1)) (w : ℕ) :
    (subspaceComplementCode S : Set (SubspaceComplementCoord S → F)).weightDistribution w =
      if w = 0 then 1 else ∑ J ∈ ((Finset.univ : Finset (Finset (Fin h))).erase ∅).filter (fun J ↦
          (Fintype.card F - 1) * (Fintype.card F ^ (k - 1) -
            ∑ j ∈ J, Fintype.card F ^ (Module.finrank F (S j) - 1)) = w),
          ∏ j ∈ J, (Fintype.card F ^ Module.finrank F (S j) - 1) := by
  classical
  by_cases hw0 : w = 0
  · subst hw0; simp [(subspaceComplementCode S).zero_mem]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw0]
    have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    obtain ⟨hpow_lt, _⟩ := (sum_pow_sub_one_lt_of_cond2 hq hcond2).2.2 hdim
    have hwd := weightDistribution_subspaceComplementCode_of_iSupIndep hk hiSup hdim hcond2
      (Nat.pos_of_ne_zero hw0)
    rw [hsum, Nat.sub_self, pow_zero, one_mul] at hwd
    let wt : Finset (Fin h) → ℕ := fun J ↦ (Fintype.card F - 1) *
      (Fintype.card F ^ (k - 1) - ∑ j ∈ J, Fintype.card F ^ (Module.finrank F (S j) - 1))
    have hwt_empty : wt ∅ = (Fintype.card F - 1) * Fintype.card F ^ (k - 1) := by simp [wt]
    have hwt_lt : ∀ J ≠ ∅, wt J < (Fintype.card F - 1) * Fintype.card F ^ (k - 1) := fun J hJ ↦ by
      obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hJ
      have hpos := lt_of_lt_of_le (Nat.one_le_pow _ _ Fintype.card_pos) (Finset.single_le_sum
        (f := fun j ↦ Fintype.card F ^ (Module.finrank F (S j) - 1)) (fun _ _ ↦ Nat.zero_le _) hj₀)
      have hle : ∑ j ∈ J, Fintype.card F ^ (Module.finrank F (S j) - 1) ≤
          Fintype.card F ^ (k - 1) :=
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans hpow_lt.le
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    by_cases hmax : w = (Fintype.card F - 1) * Fintype.card F ^ (k - 1)
    · have hflt1 : (Finset.univ : Finset (Finset (Fin h))).filter (fun J ↦ wt J = w) = {∅} := by
        ext J; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hJ ↦ by_contra fun hne ↦ absurd (hwt_lt J hne) (by omega),
          fun h ↦ h ▸ hwt_empty.trans hmax.symm⟩
      have hflt2 : ((Finset.univ : Finset (Finset (Fin h))).erase ∅).filter (fun J ↦ wt J = w) =
          ∅ := by
        ext J; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.notMem_empty, iff_false, not_and]
        exact fun hne _ ↦ absurd (hwt_lt J hne) (by omega)
      have hwd' : (subspaceComplementCode S :
            Set (SubspaceComplementCoord S → F)).weightDistribution w + 1 =
          ∑ J ∈ (Finset.univ : Finset (Finset (Fin h))).filter (fun J ↦ wt J = w),
            ∏ j ∈ J, (Fintype.card F ^ Module.finrank F (S j) - 1) := by simpa [wt, hmax] using hwd
      rw [hflt1, Finset.sum_singleton, Finset.prod_empty] at hwd'
      change _ = ∑ J ∈ ((Finset.univ : Finset (Finset (Fin h))).erase ∅).filter
        (fun J ↦ wt J = w), ∏ j ∈ J, (Fintype.card F ^ Module.finrank F (S j) - 1)
      rw [hflt2, Finset.sum_empty]; omega
    · have hflt_eq : (Finset.univ : Finset (Finset (Fin h))).filter (fun J ↦ wt J = w) =
          ((Finset.univ : Finset (Finset (Fin h))).erase ∅).filter (fun J ↦ wt J = w) := by
        ext J; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        exact ⟨fun hJ ↦ ⟨fun he ↦ hmax (by rw [he, hwt_empty] at hJ; exact hJ.symm), hJ⟩, And.right⟩
      have hwd' : (subspaceComplementCode S :
            Set (SubspaceComplementCoord S → F)).weightDistribution w =
          ∑ J ∈ (Finset.univ : Finset (Finset (Fin h))).filter (fun J ↦ wt J = w),
            ∏ j ∈ J, (Fintype.card F ^ Module.finrank F (S j) - 1) := by simpa [wt, hmax] using hwd
      rwa [hflt_eq] at hwd'
private lemma mem_nonzeroWeights_subspaceComplementCode_iff {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {k h : ℕ} (hk : 1 ≤ k) {S : Fin h → Submodule F (Fin k → F)}
    (hiSup : iSupIndep S) (hdim : ∀ i : Fin h, 1 ≤ Module.finrank F (S i))
    (hsum : ∑ j : Fin h, Module.finrank F (S j) = k)
    (hcond2 : ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ k - Fintype.card F ^ (k - 1)) (w : ℕ) : (0 < w ∧ (subspaceComplementCode S :
        Set (SubspaceComplementCoord S → F)).weightDistribution w ≠ 0) ↔
      w ∈ ((Finset.univ : Finset (Finset (Fin h))).erase ∅).image (fun J ↦
        (Fintype.card F - 1) * (Fintype.card F ^ (k - 1) -
          ∑ j ∈ J, Fintype.card F ^ (Module.finrank F (S j) - 1))) := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨hpow_lt, _⟩ := (sum_pow_sub_one_lt_of_cond2 hq hcond2).2.2 hdim
  let wt : Finset (Fin h) → ℕ := fun J ↦ (Fintype.card F - 1) *
    (Fintype.card F ^ (k - 1) - ∑ j ∈ J, Fintype.card F ^ (Module.finrank F (S j) - 1))
  rw [weightDistribution_subspaceComplementCode_of_sum_finrank_eq hk hiSup hdim hsum hcond2 w,
    Finset.mem_image]
  constructor
  · rintro ⟨hwpos, hne⟩; split_ifs at hne with h0
    · exact absurd h0 hwpos.ne'
    · by_contra hnot; refine hne (Finset.sum_eq_zero fun J hJ ↦ ?_)
      rw [Finset.mem_filter] at hJ; exact absurd ⟨J, hJ.1, hJ.2⟩ hnot
  · rintro ⟨J, hJ, rfl⟩
    have hwt_pos : 0 < wt J := Nat.mul_pos (by omega) (Nat.sub_pos_of_lt
      ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans_lt hpow_lt))
    split_ifs with h0
    · exact absurd h0 hwt_pos.ne'
    · refine ⟨hwt_pos, ?_⟩
      have hprod_pos : 0 < ∏ j ∈ J, (Fintype.card F ^ Module.finrank F (S j) - 1) :=
        Finset.prod_pos fun j _ ↦ by
          have := hq.trans (Nat.le_self_pow (Nat.ne_of_gt (hdim j)) _); omega
      have hmem : J ∈ ((Finset.univ : Finset (Finset (Fin h))).erase ∅).filter
          (fun J' ↦ wt J' = wt J) := Finset.mem_filter.mpr ⟨hJ, rfl⟩
      exact (lt_of_lt_of_le hprod_pos (Finset.single_le_sum (f := fun J' : Finset (Fin h) ↦
        ∏ j ∈ J', (Fintype.card F ^ Module.finrank F (S j) - 1))
        (fun _ _ ↦ Nat.zero_le _) hmem)).ne'

/-- Exact `nonzeroWeightCount` for `subspaceComplementCode S` when `∑ j, finrank F (S j) = k`. -/
theorem nonzeroWeightCount_subspaceComplementCode_of_sum_finrank_eq {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {k h : ℕ} (hk : 1 ≤ k) {S : Fin h → Submodule F (Fin k → F)}
    (hiSup : iSupIndep S) (hdim : ∀ i : Fin h, 1 ≤ Module.finrank F (S i))
    (hsum : ∑ j : Fin h, Module.finrank F (S j) = k)
    (hcond2 : ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ k - Fintype.card F ^ (k - 1)) :
    nonzeroWeightCount (subspaceComplementCode S) =
      (((Finset.univ : Finset (Finset (Fin h))).erase ∅).image fun J ↦
        (Fintype.card F - 1) * (Fintype.card F ^ (k - 1) -
          ∑ j ∈ J, Fintype.card F ^ (Module.finrank F (S j) - 1))).card :=
  nonzeroWeightCount_eq_card_finset (subspaceComplementCode S) _
    (mem_nonzeroWeights_subspaceComplementCode_iff hk hiSup hdim hsum hcond2)
/-- Exact minimum Hamming distance of `subspaceComplementCode S` when `1 ≤ h` and
`∑ j, finrank F (S j) = k`. -/
theorem hammingMinDist_subspaceComplementCode_of_sum_finrank_eq {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h)
    {S : Fin h → Submodule F (Fin k → F)} (hiSup : iSupIndep S)
    (hdim : ∀ i : Fin h, 1 ≤ Module.finrank F (S i))
    (hsum : ∑ j : Fin h, Module.finrank F (S j) = k)
    (hcond2 : ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ k - Fintype.card F ^ (k - 1)) :
    (subspaceComplementCode S : Set (SubspaceComplementCoord S → F)).hammingMinDist =
      (Fintype.card F - 1) * (Fintype.card F ^ (k - 1) -
        ∑ j : Fin h, Fintype.card F ^ (Module.finrank F (S j) - 1)) := by
  classical
  let C := subspaceComplementCode S
  rw [← Submodule.coe_toAddSubgroup, Set.hammingMinDist_eq_sInf_weightDistribution
    (E := C.toAddSubgroup) (Set.toFinite _)]; simp only [Submodule.coe_toAddSubgroup]
  let wt : Finset (Fin h) → ℕ := fun J ↦ (Fintype.card F - 1) *
    (Fintype.card F ^ (k - 1) - ∑ j ∈ J, Fintype.card F ^ (Module.finrank F (S j) - 1))
  rw [show {w : ℕ | 0 < w ∧ (C : Set (SubspaceComplementCoord S → F)).weightDistribution w ≠ 0} =
      ((((Finset.univ : Finset (Finset (Fin h))).erase ∅).image wt : Finset ℕ) : Set ℕ) from
    Set.ext (mem_nonzeroWeights_subspaceComplementCode_iff hk hiSup hdim hsum hcond2)]
  have huniv_ne : (Finset.univ : Finset (Fin h)) ≠ ∅ := fun h0 ↦ by
    have hmem : (⟨0, hh⟩ : Fin h) ∈ (Finset.univ : Finset (Fin h)) := Finset.mem_univ _
    rw [h0] at hmem; exact Finset.notMem_empty _ hmem
  exact IsLeast.csInf_eq ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨Finset.univ,
    Finset.mem_erase.mpr ⟨huniv_ne, Finset.mem_univ _⟩, rfl⟩), fun x hx ↦ by
      obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _) _)⟩
private lemma sum_map_ite_eq_foldr {x : ℕ} : ∀ L : List (ℕ × ℕ), (L.map Prod.fst).Nodup →
      (L.map fun p ↦ if x = p.1 then p.2 else 0).sum =
        L.foldr (fun p r ↦ if x = p.1 then p.2 else r) 0
  | [], _ => rfl
  | (w, a) :: rest, hnd => by
    rw [List.map_cons, List.sum_cons, List.foldr_cons]; by_cases hxw : x = w
    · subst hxw; have hnot := (List.nodup_cons.mp hnd).1
      have hzero : (rest.map fun p ↦ if x = p.1 then p.2 else 0).sum = 0 :=
        List.sum_eq_zero fun y hy ↦ by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
          simp [show x ≠ p.1 from fun he ↦ hnot (List.mem_map.mpr ⟨p, hp, he.symm⟩)]
      simp [hzero]
    · simp [hxw, sum_map_ite_eq_foldr rest (List.nodup_cons.mp hnd).2]
private lemma mem_nonzeroWeights_list_iff {F ι : Type*} [Semiring F] [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} {L : List (ℕ × ℕ)} (hpos : ∀ p ∈ L, 0 < p.1 ∧ 0 < p.2)
    (hnodup : (L.map Prod.fst).Nodup) (hdist : ∀ x : ℕ, (C : Set (ι → F)).weightDistribution x =
      if x = 0 then 1 else L.foldr (fun p r ↦ if x = p.1 then p.2 else r) 0) (x : ℕ) :
    (0 < x ∧ (C : Set (ι → F)).weightDistribution x ≠ 0) ↔ x ∈ (L.map Prod.fst).toFinset := by
  rw [hdist x, ← sum_map_ite_eq_foldr L hnodup, List.mem_toFinset, List.mem_map]; constructor
  · rintro ⟨hxpos, hne⟩; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxpos.ne'] at hne
    by_contra hnot; push Not at hnot; refine hne (List.sum_eq_zero fun y hy ↦ ?_)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy; simp [show x ≠ p.1 from fun h ↦ hnot p hp h.symm]
  · rintro ⟨p, hp, rfl⟩; have hp1 := (hpos p hp).1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp1.ne']
    exact ⟨hp1, (lt_of_lt_of_le (hpos p hp).2 (List.le_sum_of_mem
      (List.mem_map.mpr ⟨p, hp, by simp⟩))).ne'⟩

/-- If `C`'s weight distribution is `1` at `0` and given at positive weights by a duplicate-free
list `L : List (ℕ × ℕ)`, then `nonzeroWeightCount C = L.length`. -/
theorem nonzeroWeightCount_eq_of_weightList {F ι : Type*} [Semiring F] [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} {L : List (ℕ × ℕ)} (hpos : ∀ p ∈ L, 0 < p.1 ∧ 0 < p.2)
    (hnodup : (L.map Prod.fst).Nodup) (hdist : ∀ x : ℕ, (C : Set (ι → F)).weightDistribution x =
      if x = 0 then 1 else L.foldr (fun p r ↦ if x = p.1 then p.2 else r) 0) :
    nonzeroWeightCount C = L.length := by
  rw [nonzeroWeightCount_eq_card_finset C (L.map Prod.fst).toFinset
    (mem_nonzeroWeights_list_iff hpos hnodup hdist), List.toFinset_card_of_nodup hnodup,
    List.length_map]

/-- If `C`'s weight distribution is `1` at `0` and given at positive weights by a duplicate-free
list `L : List (ℕ × ℕ)` with minimum weight `w₀`, then `(C : Set _).hammingMinDist = w₀`. -/
theorem hammingMinDist_eq_of_weightList {F ι : Type*} [Ring F] [Finite F] [Fintype ι]
    [DecidableEq F] {C : LinearCode F ι} {L : List (ℕ × ℕ)} {w₀ a₀ : ℕ}
    (hpos : ∀ p ∈ L, 0 < p.1 ∧ 0 < p.2) (hnodup : (L.map Prod.fst).Nodup)
    (hmem : (w₀, a₀) ∈ L) (hle : ∀ p ∈ L, w₀ ≤ p.1)
    (hdist : ∀ x : ℕ, (C : Set (ι → F)).weightDistribution x =
      if x = 0 then 1 else L.foldr (fun p r ↦ if x = p.1 then p.2 else r) 0) :
    (C : Set (ι → F)).hammingMinDist = w₀ := by
  rw [← Submodule.coe_toAddSubgroup, Set.hammingMinDist_eq_sInf_weightDistribution
    (E := C.toAddSubgroup) (Set.toFinite _)]; simp only [Submodule.coe_toAddSubgroup]
  rw [show {x : ℕ | 0 < x ∧ (C : Set (ι → F)).weightDistribution x ≠ 0} =
      ((L.map Prod.fst).toFinset : Set ℕ) from Set.ext (mem_nonzeroWeights_list_iff hpos hnodup
        hdist)]
  exact IsLeast.csInf_eq ⟨Finset.mem_coe.mpr (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨(w₀, a₀), hmem, rfl⟩)), fun x hx ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hx))
    exact hle p hp⟩
end WeightHelpers
section ArithmeticAndSumHelpers
private lemma ite_eq_comm_left (a b x : ℕ) : (if a = x then b else 0) = if x = a then b else 0 := by
  by_cases h : x = a
  · simp [h]
  · have h' : a ≠ x := fun e ↦ h e.symm; simp [h, h']
private lemma add_ite_two {x w a : ℕ} :
    (if x = w then a else 0) + (if x = w then a else 0) = if x = w then 2 * a else 0 := by
  by_cases h : x = w <;> simp [h, two_mul]
private lemma add_ite_three {x w a : ℕ} :
    (if x = w then a else 0) + (if x = w then a else 0) + (if x = w then a else 0) =
      if x = w then 3 * a else 0 := by by_cases h : x = w <;> simp [h]; ring
private lemma div_sub_one_mul_pow_sub_one {q h m : ℕ} (hq : h ≤ q) (hh : 1 ≤ h) (hm : 1 ≤ m) :
    ((q - 1) * (h * q ^ (m - 1))) / q ^ m = h - 1 := by
  have hqm : q ^ m = q * q ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
  have hnum : (q - 1) * (h * q ^ (m - 1)) = (q - h) * q ^ (m - 1) + (h - 1) * q ^ m := by
    zify [hq, hh, show 1 ≤ q by omega]; rw [show (q : ℤ) ^ m = q * q ^ (m - 1) from by
      exact_mod_cast hqm]; ring
  have hrem : (q - h) * q ^ (m - 1) < q ^ m := by
    rw [hqm]; exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
  rw [hnum, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hrem, zero_add]
private lemma sub_one_mul_qarySimplexLength_sub {q k h : ℕ} (hq : 1 ≤ q) (u : Fin h → ℕ) :
    (q - 1) * qarySimplexLength q k - (q - 1) * ∑ i : Fin h, qarySimplexLength q (u i) =
      q ^ k - 1 - ∑ i : Fin h, (q ^ u i - 1) := by
  have hk := sub_one_mul_qarySimplexLength_add_one hq k
  have hsum : (q - 1) * ∑ i : Fin h, qarySimplexLength q (u i) = ∑ i : Fin h, (q ^ u i - 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := sub_one_mul_qarySimplexLength_add_one hq (u i); omega
  rw [hsum]; omega
private lemma griesmerDefect_sub_one_eq_sum_Ico {q k h : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    {u : Fin h → ℕ} (hu1 : ∀ i, 1 ≤ u i) (huk : ∀ i, u i ≤ k)
    (hle : ∑ i, q ^ (u i - 1) ≤ q ^ (k - 1)) :
    griesmerDefect q k ((q - 1) * (q ^ (k - 1) - ∑ i, q ^ (u i - 1)))
        (q ^ k - 1 - ∑ i, (q ^ u i - 1)) = ∑ j ∈ Finset.Ico 1 k,
        ((q - 1) * ∑ i ∈ Finset.univ.filter (fun i ↦ u i ≤ j), q ^ (u i - 1)) / q ^ j := by
  have hdef := griesmerDefect_ss_add (e := q - 1) hq hk hu1 huk hle
  rw [sub_one_mul_qarySimplexLength_sub (by omega) u] at hdef
  rw [griesmerDefect_def, ← hdef, Nat.add_sub_cancel_left]
private lemma griesmerDefect_const_m_eq_div {q h m : ℕ} (hq : 2 ≤ q) (hh : 2 ≤ h) (hm : 1 ≤ m)
    (hle_pow : h * q ^ (m - 1) ≤ q ^ (h * m - 1))
    (hlt_sq : (q - 1) * (h * q ^ (m - 1)) < q ^ (m + 1)) :
    griesmerDefect q (h * m) ((q - 1) * (q ^ (h * m - 1) - h * q ^ (m - 1)))
        (q ^ (h * m) - 1 - h * (q ^ m - 1)) = ((q - 1) * (h * q ^ (m - 1))) / q ^ m := by
  let u : Fin h → ℕ := fun _ ↦ m
  have hsu1 : ∑ i : Fin h, q ^ (u i - 1) = h * q ^ (m - 1) := by simp [u]
  have hsu : ∑ i : Fin h, (q ^ u i - 1) = h * (q ^ m - 1) := by simp [u]
  have hg := griesmerDefect_sub_one_eq_sum_Ico hq (Nat.mul_pos (by omega) hm) (fun _ ↦ hm)
    (fun _ ↦ Nat.le_mul_of_pos_left m (by omega)) (hsu1 ▸ hle_pow)
  rw [hsu1, hsu] at hg; rw [hg, ← Finset.add_sum_erase _ _ (Finset.mem_Ico.mpr ⟨hm,
    lt_of_lt_of_le (by omega : m < 2 * m) (Nat.mul_le_mul_right m hh)⟩)]
  have hrest : ∑ j ∈ (Finset.Ico 1 (h * m)).erase m,
      ((q - 1) * ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ u i ≤ j), q ^ (u i - 1)) / q ^ j =
      0 := Finset.sum_eq_zero fun j hj ↦ by
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with hlt | hgt
    · rw [Finset.filter_eq_empty_iff.mpr fun _ _ ↦ by dsimp [u]; omega, Finset.sum_empty,
        mul_zero, Nat.zero_div]
    · rw [Finset.filter_eq_self.mpr fun _ _ ↦ by dsimp [u]; omega, hsu1]
      exact Nat.div_eq_of_lt (hlt_sq.trans_le (Nat.pow_le_pow_right (by omega) hgt))
  rw [Finset.filter_eq_self.mpr fun _ _ ↦ le_rfl, hsu1, hrest, add_zero]
private lemma weightDist_fin_two_of_iSupIndep {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k u₀ u₁ : ℕ} (hu0 : 1 ≤ u₀) (hu1 : 1 ≤ u₁) (hsum : u₀ + u₁ = k)
    {S : Fin 2 → Submodule F (Fin k → F)} (hiSup : iSupIndep S)
    (hdim0 : Module.finrank F (S 0) = u₀) (hdim1 : Module.finrank F (S 1) = u₁)
    (hcond2 : (Fintype.card F ^ u₀ - 1) + (Fintype.card F ^ u₁ - 1) <
      Fintype.card F ^ k - Fintype.card F ^ (k - 1)) (x : ℕ) (hx0 : x ≠ 0) :
    (subspaceComplementCode S : Set (SubspaceComplementCoord S → F)).weightDistribution x =
      (if x = (Fintype.card F - 1) * (Fintype.card F ^ (k - 1) - Fintype.card F ^ (u₀ - 1)) then
        Fintype.card F ^ u₀ - 1 else 0) +
      (if x = (Fintype.card F - 1) * (Fintype.card F ^ (k - 1) - Fintype.card F ^ (u₁ - 1)) then
        Fintype.card F ^ u₁ - 1 else 0) + (if x = (Fintype.card F - 1) * (Fintype.card F ^ (k - 1) -
          (Fintype.card F ^ (u₀ - 1) + Fintype.card F ^ (u₁ - 1))) then
        (Fintype.card F ^ u₀ - 1) * (Fintype.card F ^ u₁ - 1) else 0) := by
  have hU : (Finset.univ : Finset (Finset (Fin 2))).erase ∅ = {{0}, {1}, {0, 1}} := by decide
  rw [weightDistribution_subspaceComplementCode_of_sum_finrank_eq (by omega) hiSup
    (Fin.forall_fin_two.mpr ⟨hdim0 ▸ hu0, hdim1 ▸ hu1⟩)
    (by rw [Fin.sum_univ_two, hdim0, hdim1, hsum])
    (by rw [Fin.sum_univ_two, hdim0, hdim1]; exact hcond2) x,
    ite_eq_right_iff.mpr fun h ↦ absurd h hx0, Finset.sum_filter, hU,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Finset.sum_singleton, Finset.prod_singleton,
    Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1),
    hdim0, hdim1]
  simp_rw [ite_eq_comm_left _ _ x, ← add_assoc]
private lemma weightDist_fin_three_of_iSupIndep {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k u₀ u₁ u₂ : ℕ} (hu0 : 1 ≤ u₀) (hu1 : 1 ≤ u₁) (hu2 : 1 ≤ u₂) (hsum : u₀ + u₁ + u₂ = k)
    {S : Fin 3 → Submodule F (Fin k → F)} (hiSup : iSupIndep S)
    (hdim0 : Module.finrank F (S 0) = u₀) (hdim1 : Module.finrank F (S 1) = u₁)
    (hdim2 : Module.finrank F (S 2) = u₂)
    (hcond2 : (Fintype.card F ^ u₀ - 1) + (Fintype.card F ^ u₁ - 1) + (Fintype.card F ^ u₂ - 1) <
      Fintype.card F ^ k - Fintype.card F ^ (k - 1)) (x : ℕ) (hx0 : x ≠ 0) :
    (subspaceComplementCode S : Set (SubspaceComplementCoord S → F)).weightDistribution x =
      (if x = (Fintype.card F - 1) * (Fintype.card F ^ (k - 1) - Fintype.card F ^ (u₀ - 1)) then
        Fintype.card F ^ u₀ - 1 else 0) +
      (if x = (Fintype.card F - 1) * (Fintype.card F ^ (k - 1) - Fintype.card F ^ (u₁ - 1)) then
        Fintype.card F ^ u₁ - 1 else 0) +
      (if x = (Fintype.card F - 1) * (Fintype.card F ^ (k - 1) - Fintype.card F ^ (u₂ - 1)) then
        Fintype.card F ^ u₂ - 1 else 0) + (if x = (Fintype.card F - 1) * (Fintype.card F ^ (k - 1) -
          (Fintype.card F ^ (u₀ - 1) + Fintype.card F ^ (u₁ - 1))) then
        (Fintype.card F ^ u₀ - 1) * (Fintype.card F ^ u₁ - 1) else 0) +
      (if x = (Fintype.card F - 1) * (Fintype.card F ^ (k - 1) -
          (Fintype.card F ^ (u₀ - 1) + Fintype.card F ^ (u₂ - 1))) then
        (Fintype.card F ^ u₀ - 1) * (Fintype.card F ^ u₂ - 1) else 0) +
      (if x = (Fintype.card F - 1) * (Fintype.card F ^ (k - 1) -
          (Fintype.card F ^ (u₁ - 1) + Fintype.card F ^ (u₂ - 1))) then
        (Fintype.card F ^ u₁ - 1) * (Fintype.card F ^ u₂ - 1) else 0) +
      (if x = (Fintype.card F - 1) * (Fintype.card F ^ (k - 1) - (Fintype.card F ^ (u₀ - 1) +
          Fintype.card F ^ (u₁ - 1) + Fintype.card F ^ (u₂ - 1))) then
        (Fintype.card F ^ u₀ - 1) * (Fintype.card F ^ u₁ - 1) *
          (Fintype.card F ^ u₂ - 1) else 0) := by
  have hsum7 : ∀ f : Finset (Fin 3) → ℕ,
      ∑ J ∈ (Finset.univ : Finset (Finset (Fin 3))).erase ∅, f J =
        f {0} + f {1} + f {2} + f {0, 1} + f {0, 2} + f {1, 2} + f {0, 1, 2} := fun f ↦ by
    have hU : (Finset.univ : Finset (Finset (Fin 3))).erase ∅ =
        {{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
    rw [hU, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  have hs012 : ∑ j ∈ ({0, 1, 2} : Finset (Fin 3)), Fintype.card F ^ (Module.finrank F (S j) - 1) =
      Fintype.card F ^ (u₀ - 1) + Fintype.card F ^ (u₁ - 1) + Fintype.card F ^ (u₂ - 1) := by
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), hdim0, hdim1, hdim2, add_assoc]
  have hp012 : ∏ j ∈ ({0, 1, 2} : Finset (Fin 3)), (Fintype.card F ^ Module.finrank F (S j) - 1) =
      (Fintype.card F ^ u₀ - 1) * (Fintype.card F ^ u₁ - 1) * (Fintype.card F ^ u₂ - 1) := by
    rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide),
      hdim0, hdim1, hdim2, mul_assoc]
  rw [weightDistribution_subspaceComplementCode_of_sum_finrank_eq (by omega) hiSup
    (fun i ↦ by fin_cases i <;> [exact hdim0 ▸ hu0; exact hdim1 ▸ hu1; exact hdim2 ▸ hu2])
    (by rw [Fin.sum_univ_three, hdim0, hdim1, hdim2, hsum])
    (by rw [Fin.sum_univ_three, hdim0, hdim1, hdim2]; exact hcond2) x,
    ite_eq_right_iff.mpr fun h ↦ absurd h hx0, Finset.sum_filter, hsum7, hs012, hp012]
  simp only [Finset.sum_singleton, Finset.prod_singleton,
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1), Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2), hdim0, hdim1, hdim2]
  simp_rw [ite_eq_comm_left _ _ x]
private lemma stats_list {F ι : Type*} [Field F] [Finite F] [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} (L : List (ℕ × ℕ)) (hL : L ≠ []) (hpos : ∀ p ∈ L, 0 < p.1 ∧ 0 < p.2)
    (hnd : (L.map Prod.fst).Nodup) (hle : ∀ p ∈ L, (L.head hL).1 ≤ p.1)
    (hsum : ∀ x : ℕ, x ≠ 0 → (C : Set (ι → F)).weightDistribution x =
      (L.map fun p ↦ if x = p.1 then p.2 else 0).sum) :
    nonzeroWeightCount C = L.length ∧ (C : Set (ι → F)).hammingMinDist = (L.head hL).1 ∧
      ∀ x : ℕ, (C : Set (ι → F)).weightDistribution x =
        if x = 0 then 1 else L.foldr (fun p r ↦ if x = p.1 then p.2 else r) 0 := by
  have hwd : ∀ x : ℕ, (C : Set (ι → F)).weightDistribution x =
      if x = 0 then 1 else L.foldr (fun p r ↦ if x = p.1 then p.2 else r) 0 := fun x ↦ by
    by_cases hx0 : x = 0
    · subst hx0; simp [C.zero_mem]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx0, hsum x hx0, sum_map_ite_eq_foldr L hnd]
  exact ⟨nonzeroWeightCount_eq_of_weightList hpos hnd hwd,
    hammingMinDist_eq_of_weightList hpos hnd (List.head_mem hL) hle hwd, hwd⟩
private lemma stats_two {F ι : Type*} [Field F] [Finite F] [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} {w₀ w₁ a₀ a₁ : ℕ} (hsum : ∀ x ≠ 0, (C : Set (ι → F)).weightDistribution x =
      (if x = w₀ then a₀ else 0) + (if x = w₁ then a₁ else 0))
    (hw0 : 0 < w₀) (h01 : w₀ < w₁) (ha0 : 0 < a₀) (ha1 : 0 < a₁) :
    nonzeroWeightCount C = 2 ∧ (C : Set (ι → F)).hammingMinDist = w₀ ∧
      ∀ x : ℕ, (C : Set (ι → F)).weightDistribution x =
        if x = 0 then 1 else if x = w₀ then a₀ else if x = w₁ then a₁ else 0 :=
  stats_list [(w₀, a₀), (w₁, a₁)] (by simp) (fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> [exact ⟨hw0, ha0⟩; exact ⟨hw0.trans h01, ha1⟩])
    (by simp [h01.ne]) (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false, List.head_cons] at hp ⊢
      rcases hp with rfl | rfl <;> omega) (fun x hx ↦ by simpa [add_zero] using hsum x hx)
private lemma stats_three {F ι : Type*} [Field F] [Finite F] [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} {w₀ w₁ w₂ a₀ a₁ a₂ : ℕ}
    (hsum : ∀ x ≠ 0, (C : Set (ι → F)).weightDistribution x =
      (if x = w₀ then a₀ else 0) + (if x = w₁ then a₁ else 0) + (if x = w₂ then a₂ else 0))
    (hw0 : 0 < w₀) (h01 : w₀ < w₁) (h12 : w₁ < w₂) (ha0 : 0 < a₀) (ha1 : 0 < a₁) (ha2 : 0 < a₂) :
    nonzeroWeightCount C = 3 ∧ (C : Set (ι → F)).hammingMinDist = w₀ ∧
      ∀ x : ℕ, (C : Set (ι → F)).weightDistribution x =
        if x = 0 then 1 else if x = w₀ then a₀ else if x = w₁ then a₁ else
          if x = w₂ then a₂ else 0 :=
  stats_list [(w₀, a₀), (w₁, a₁), (w₂, a₂)] (by simp) (fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      [exact ⟨hw0, ha0⟩; exact ⟨hw0.trans h01, ha1⟩; exact ⟨hw0.trans (h01.trans h12), ha2⟩])
    (by simp [h01.ne, h12.ne, (h01.trans h12).ne]) (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false, List.head_cons] at hp ⊢
      rcases hp with rfl | rfl | rfl <;> omega) (fun x hx ↦ by simpa [add_assoc] using hsum x hx)
private lemma stats_four {F ι : Type*} [Field F] [Finite F] [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} {w₀ w₁ w₂ w₃ a₀ a₁ a₂ a₃ : ℕ}
    (hsum : ∀ x ≠ 0, (C : Set (ι → F)).weightDistribution x =
      (if x = w₀ then a₀ else 0) + (if x = w₁ then a₁ else 0) + (if x = w₂ then a₂ else 0) +
        (if x = w₃ then a₃ else 0)) (hw0 : 0 < w₀) (h01 : w₀ < w₁) (h12 : w₁ < w₂) (h23 : w₂ < w₃)
    (ha0 : 0 < a₀) (ha1 : 0 < a₁) (ha2 : 0 < a₂) (ha3 : 0 < a₃) :
    nonzeroWeightCount C = 4 ∧ (C : Set (ι → F)).hammingMinDist = w₀ ∧
      ∀ x : ℕ, (C : Set (ι → F)).weightDistribution x =
        if x = 0 then 1 else if x = w₀ then a₀ else if x = w₁ then a₁ else
          if x = w₂ then a₂ else if x = w₃ then a₃ else 0 :=
  stats_list [(w₀, a₀), (w₁, a₁), (w₂, a₂), (w₃, a₃)] (by simp) (fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> [exact ⟨hw0, ha0⟩; exact ⟨hw0.trans h01, ha1⟩;
      exact ⟨hw0.trans (h01.trans h12), ha2⟩; exact ⟨hw0.trans (h01.trans (h12.trans h23)), ha3⟩])
    (by simp [h01.ne, h12.ne, h23.ne, (h01.trans h12).ne, (h12.trans h23).ne,
      ((h01.trans h12).trans h23).ne]) (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false, List.head_cons] at hp ⊢
      rcases hp with rfl | rfl | rfl | rfl <;> omega)
    (fun x hx ↦ by simpa [add_assoc] using hsum x hx)
private lemma stats_five_swap {F ι : Type*} [Field F] [Finite F] [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} {w₀ w₁ w₂ w₃ w₄ a₀ a₁ a₂ a₃ a₄ : ℕ}
    (hsum : ∀ x ≠ 0, (C : Set (ι → F)).weightDistribution x =
      (if x = w₀ then a₀ else 0) + (if x = w₁ then a₁ else 0) + (if x = w₂ then a₂ else 0) +
        (if x = w₃ then a₃ else 0) + (if x = w₄ then a₄ else 0))
    (hw0 : 0 < w₀) (h01 : w₀ < w₁) (h13 : w₁ < w₃) (h32 : w₃ < w₂) (h24 : w₂ < w₄)
    (ha0 : 0 < a₀) (ha1 : 0 < a₁) (ha2 : 0 < a₂) (ha3 : 0 < a₃) (ha4 : 0 < a₄) :
    nonzeroWeightCount C = 5 ∧ (C : Set (ι → F)).hammingMinDist = w₀ ∧
      ∀ x : ℕ, (C : Set (ι → F)).weightDistribution x =
        if x = 0 then 1 else if x = w₀ then a₀ else if x = w₁ then a₁ else
          if x = w₂ then a₂ else if x = w₃ then a₃ else if x = w₄ then a₄ else 0 :=
  stats_list [(w₀, a₀), (w₁, a₁), (w₂, a₂), (w₃, a₃), (w₄, a₄)] (by simp) (fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> [exact ⟨hw0, ha0⟩; exact ⟨hw0.trans h01, ha1⟩;
      exact ⟨hw0.trans (h01.trans (h13.trans h32)), ha2⟩; exact ⟨hw0.trans (h01.trans h13), ha3⟩;
      exact ⟨hw0.trans (h01.trans (h13.trans (h32.trans h24))), ha4⟩])
    (by simp [h01.ne, h13.ne, h32.ne.symm, h24.ne, (h01.trans h13).ne, (h13.trans h32).ne,
      (h32.trans h24).ne, ((h01.trans h13).trans h32).ne, ((h13.trans h32).trans h24).ne,
      (((h01.trans h13).trans h32).trans h24).ne])
    (fun p hp ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false, List.head_cons] at hp ⊢
                   rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega)
    (fun x hx ↦ by simpa [add_assoc] using hsum x hx)
end ArithmeticAndSumHelpers
/-! ### Theorem 3 and Example 5 -/
section TheoremThree
/-- Disproof of the missing `m ≥ 2` hypothesis in Theorem 3 at `q = 3, m = 1`: `[4, 2, 3]_3` exists,
so `[4, 2, 2]_3` is not optimal. -/
theorem theorem_three_m_one_counterexample : ¬ IsOptimalCodeParams (ZMod 3) 4 2 2 := by
  intro hopt; rw [isOptimalCodeParams_iff] at hopt
  exact hopt.2 (hasLinearCodeParams_fin_two_of_le (by decide) (by decide) (by simp))
private lemma thm3_cond2 {q m : ℕ} (hq : 3 ≤ q) (hm : 1 ≤ m) :
    (q ^ m - 1) + (q ^ m - 1) < q ^ (2 * m) - q ^ (2 * m - 1) := by
  have h1 := Nat.pow_le_pow_right (by omega : 0 < q) (by omega : m ≤ 2 * m - 1)
  have h2 := Nat.one_le_pow m q (by omega)
  have hsub : q ^ (2 * m) - q ^ (2 * m - 1) = (q - 1) * q ^ (2 * m - 1) := by
    rw [show q ^ (2 * m) = q * q ^ (2 * m - 1) by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)], Nat.sub_one_mul]
  have hmul := Nat.mul_le_mul (by omega : 2 ≤ q - 1) h1; omega
private lemma thm3_arith {q m : ℕ} (hq : 3 ≤ q) (hm : 1 ≤ m) :
    3 ≤ q ^ m ∧ 2 * q ^ m ≤ q ^ (2 * m) ∧ 1 ≤ q ^ (m - 1) ∧ 3 * q ^ (m - 1) ≤ q ^ (2 * m - 1) ∧
      griesmerDefect q (2 * m) ((q - 1) * (q ^ (2 * m - 1) - 2 * q ^ (m - 1)))
        (q ^ (2 * m) - 2 * q ^ m + 1) = 1 := by
  have hqm := hq.trans (Nat.le_self_pow (by omega : m ≠ 0) q)
  have hq2m : 2 * q ^ m ≤ q ^ (2 * m) := by
    have : q ^ (2 * m) = q ^ m * q ^ m := by rw [← pow_add, two_mul]
    nlinarith
  have hqm1_pos := Nat.one_le_pow (m - 1) q (by omega)
  have hqm_eq : q ^ m = q * q ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
  have hq2m1 : 3 * q ^ (m - 1) ≤ q ^ (2 * m - 1) := by
    have h1 := Nat.pow_le_pow_right (by omega : 0 < q) (by omega : m ≤ 2 * m - 1)
    have h2 : 3 * q ^ (m - 1) ≤ q * q ^ (m - 1) := Nat.mul_le_mul_right _ hq; omega
  have hlt_sq : (q - 1) * (2 * q ^ (m - 1)) < q ^ (m + 1) := by
    have hqq : 2 * (q - 1) < q * q := by zify [show 1 ≤ q by omega]; nlinarith
    rw [pow_succ', hqm_eq, show (q - 1) * (2 * q ^ (m - 1)) = 2 * (q - 1) * q ^ (m - 1) by ring,
      show q * (q * q ^ (m - 1)) = q * q * q ^ (m - 1) by ring]
    exact Nat.mul_lt_mul_of_pos_right hqq hqm1_pos
  have hg := griesmerDefect_const_m_eq_div (by omega) (by decide : 2 ≤ 2) hm (by omega) hlt_sq
  rw [show q ^ (2 * m) - 1 - 2 * (q ^ m - 1) = q ^ (2 * m) - 2 * q ^ m + 1 by omega] at hg
  exact ⟨hqm, hq2m, hqm1_pos, hq2m1,
    hg.trans (div_sub_one_mul_pow_sub_one (by omega) (by decide) hm)⟩

/-- Weight-distribution and defect version of Theorem 3 for all `1 ≤ m` and `3 ≤ q`. -/
theorem theorem_three_weightDistribution {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hq : 3 ≤ Fintype.card F) (hm : 1 ≤ m) : ∃ S : Fin 2 → Submodule F (Fin (2 * m) → F),
      iSupIndep S ∧ (∀ i : Fin 2, Module.finrank F (S i) = m) ∧
      Fintype.card (SubspaceComplementCoord S) =
        Fintype.card F ^ (2 * m) - 2 * Fintype.card F ^ m + 1 ∧
      Module.finrank F (subspaceComplementCode S) = 2 * m ∧
      (subspaceComplementCode S : Set (SubspaceComplementCoord S → F)).hammingMinDist =
        (Fintype.card F - 1) * (Fintype.card F ^ (2 * m - 1) - 2 * Fintype.card F ^ (m - 1)) ∧
      HasLinearCodeParams F (Fintype.card F ^ (2 * m) - 2 * Fintype.card F ^ m + 1) (2 * m)
        ((Fintype.card F - 1) * (Fintype.card F ^ (2 * m - 1) - 2 * Fintype.card F ^ (m - 1))) ∧
      griesmerDefect (Fintype.card F) (2 * m)
        ((Fintype.card F - 1) * (Fintype.card F ^ (2 * m - 1) - 2 * Fintype.card F ^ (m - 1)))
        (Fintype.card F ^ (2 * m) - 2 * Fintype.card F ^ m + 1) = 1 ∧
      nonzeroWeightCount (subspaceComplementCode S) = 2 ∧ ∀ w : ℕ, (subspaceComplementCode S :
          Set (SubspaceComplementCoord S → F)).weightDistribution w = if w = 0 then 1
        else if w = (Fintype.card F - 1) *
            (Fintype.card F ^ (2 * m - 1) - 2 * Fintype.card F ^ (m - 1)) then
          (Fintype.card F ^ m - 1) ^ 2 else if w = (Fintype.card F - 1) *
            (Fintype.card F ^ (2 * m - 1) - Fintype.card F ^ (m - 1)) then
          2 * (Fintype.card F ^ m - 1) else 0 := by
  obtain ⟨S, hiSup, hdimS⟩ := exists_iSupIndep_subspaces (F := F) (k := 2 * m)
    (u := fun _ : Fin 2 ↦ m) (by simp [two_mul])
  obtain ⟨hqm, hq2m, hqm1_pos, hq2m1_ge, hdef⟩ := thm3_arith hq hm
  have hcond2 : ∑ i : Fin 2, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ (2 * m) - Fintype.card F ^ (2 * m - 1) := by
    rw [Fin.sum_univ_two, hdimS, hdimS]; exact thm3_cond2 hq hm
  have hpar := subspaceComplementCode_params (by omega : 1 ≤ 2 * m) hiSup.pairwiseDisjoint
    (fun i ↦ by rw [hdimS i]; exact hm) hcond2
  rw [show Fintype.card F ^ (2 * m) - 1 - ∑ i : Fin 2,
      (Fintype.card F ^ Module.finrank F (S i) - 1) =
      Fintype.card F ^ (2 * m) - 2 * Fintype.card F ^ m + 1 by
      rw [Fin.sum_univ_two, hdimS, hdimS]; omega,
    show (Fintype.card F - 1) * (Fintype.card F ^ (2 * m - 1) -
      ∑ i : Fin 2, Fintype.card F ^ (Module.finrank F (S i) - 1)) = (Fintype.card F - 1) *
        (Fintype.card F ^ (2 * m - 1) - 2 * Fintype.card F ^ (m - 1)) by
      rw [Fin.sum_univ_two, hdimS, hdimS, ← two_mul]] at hpar
  obtain ⟨hcnt, hmin, hwd⟩ := stats_two (fun x hx0 ↦ by
    rw [weightDist_fin_two_of_iSupIndep hm hm (by omega) hiSup (hdimS 0) (hdimS 1)
      (thm3_cond2 hq hm) x hx0,
      show Fintype.card F ^ (m - 1) + Fintype.card F ^ (m - 1) =
        2 * Fintype.card F ^ (m - 1) by omega, sq, add_ite_two, add_comm])
    (Nat.mul_pos (by omega) (by omega)) (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
    (pow_pos (by omega) 2) (Nat.mul_pos (by decide) (by omega))
  exact ⟨S, hiSup, hdimS, hpar.1, hpar.2.1, hmin, hpar.2.2.2.2, hdef, hcnt, hwd⟩

/-- **Repaired Theorem 3**: for `3 ≤ q` and `2 ≤ m`, constructs an optimal two-weight
`[q^(2m) - 2*q^m + 1, 2m, (q - 1) * (q^(2m - 1) - 2 * q^(m - 1))]_q` code of Griesmer defect `1`
with exact weight distribution. -/
theorem theorem_three_repaired {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hq : 3 ≤ Fintype.card F) (hm : 2 ≤ m) : ∃ S : Fin 2 → Submodule F (Fin (2 * m) → F),
      iSupIndep S ∧ (∀ i : Fin 2, Module.finrank F (S i) = m) ∧
      Fintype.card (SubspaceComplementCoord S) =
        Fintype.card F ^ (2 * m) - 2 * Fintype.card F ^ m + 1 ∧
      Module.finrank F (subspaceComplementCode S) = 2 * m ∧
      (subspaceComplementCode S : Set (SubspaceComplementCoord S → F)).hammingMinDist =
        (Fintype.card F - 1) * (Fintype.card F ^ (2 * m - 1) - 2 * Fintype.card F ^ (m - 1)) ∧
      IsOptimalCodeParams F (Fintype.card F ^ (2 * m) - 2 * Fintype.card F ^ m + 1) (2 * m)
        ((Fintype.card F - 1) * (Fintype.card F ^ (2 * m - 1) - 2 * Fintype.card F ^ (m - 1))) ∧
      griesmerDefect (Fintype.card F) (2 * m)
        ((Fintype.card F - 1) * (Fintype.card F ^ (2 * m - 1) - 2 * Fintype.card F ^ (m - 1)))
        (Fintype.card F ^ (2 * m) - 2 * Fintype.card F ^ m + 1) = 1 ∧
      nonzeroWeightCount (subspaceComplementCode S) = 2 ∧ ∀ w : ℕ, (subspaceComplementCode S :
          Set (SubspaceComplementCoord S → F)).weightDistribution w = if w = 0 then 1
        else if w = (Fintype.card F - 1) *
            (Fintype.card F ^ (2 * m - 1) - 2 * Fintype.card F ^ (m - 1)) then
          (Fintype.card F ^ m - 1) ^ 2 else if w = (Fintype.card F - 1) *
            (Fintype.card F ^ (2 * m - 1) - Fintype.card F ^ (m - 1)) then
          2 * (Fintype.card F ^ m - 1) else 0 := by
  obtain ⟨S, hiSup, hdimS, hcard, hfin, hmin, hpar, hdef, hcnt, hwd⟩ :=
    theorem_three_weightDistribution (F := F) hq (by omega : 1 ≤ m)
  have hdvd : Fintype.card F ^ (m - 1) ∣ (Fintype.card F - 1) *
      (Fintype.card F ^ (2 * m - 1) - 2 * Fintype.card F ^ (m - 1)) :=
    dvd_mul_of_dvd_right (Nat.dvd_sub (pow_dvd_pow _ (by omega)) (dvd_mul_of_dvd_right dvd_rfl _)) _
  exact ⟨S, hiSup, hdimS, hcard, hfin, hmin, isOptimalCodeParams_of_griesmerDefect_lt_of_pow_dvd
    (by omega : 1 ≤ m) (by omega : m ≤ 2 * m) hdvd hpar (by omega), hdef, hcnt, hwd⟩

/-- **Example 5**: `q = 3, m = 2` yields an optimal two-weight `[64, 4, 42]_3` code of Griesmer
defect `1` with `A_42 = 64` and `A_48 = 16`. -/
theorem example_five : ∃ S : Fin 2 → Submodule (ZMod 3) (Fin 4 → ZMod 3),
      iSupIndep S ∧ (∀ i : Fin 2, Module.finrank (ZMod 3) (S i) = 2) ∧
      Fintype.card (SubspaceComplementCoord S) = 64 ∧
      Module.finrank (ZMod 3) (subspaceComplementCode S) = 4 ∧
      (subspaceComplementCode S : Set (SubspaceComplementCoord S → ZMod 3)).hammingMinDist = 42 ∧
      IsOptimalCodeParams (ZMod 3) 64 4 42 ∧ griesmerDefect 3 4 42 64 = 1 ∧
      nonzeroWeightCount (subspaceComplementCode S) = 2 ∧ ∀ w : ℕ, (subspaceComplementCode S :
          Set (SubspaceComplementCoord S → ZMod 3)).weightDistribution w =
        if w = 0 then 1 else if w = 42 then 64 else if w = 48 then 16 else 0 := by
  obtain ⟨S, hiSup, hdimS, hcard, hfin, hmin, hopt, hdef, hcnt, hwd⟩ :=
    theorem_three_repaired (F := ZMod 3) (m := 2) (by decide) (by decide)
  have hq : Fintype.card (ZMod 3) = 3 := ZMod.card 3; rw [hq] at hcard hmin hopt hdef
  rw [show 3 ^ (2 * 2) - 2 * 3 ^ 2 + 1 = 64 by norm_num] at hcard hopt hdef
  rw [show (3 - 1) * (3 ^ (2 * 2 - 1) - 2 * 3 ^ (2 - 1)) = 42 by norm_num] at hmin hopt hdef
  refine ⟨S, hiSup, hdimS, hcard, hfin, hmin, hopt, hdef, hcnt, fun w ↦ ?_⟩
  have hw := hwd w; rw [hq] at hw; norm_num at hw; exact hw
end TheoremThree
/-! ### Corollary 3 and Example 6 -/
section CorollaryThree
private lemma cor3_cond2 {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) :
    (q ^ m - 1) + (q ^ (m + 1) - 1) < q ^ (2 * m + 1) - q ^ (2 * m) := by
  have hsub : q ^ (2 * m + 1) - q ^ (2 * m) = (q - 1) * q ^ (2 * m) := by
    rw [pow_succ', Nat.sub_one_mul]
  have h1 := Nat.pow_le_pow_right (by omega : 0 < q) (by omega : m + 2 ≤ 2 * m)
  have h2 : 2 * q ^ (m + 1) ≤ q ^ (m + 2) := by
    rw [pow_succ' q (m + 1)]; exact Nat.mul_le_mul_right _ hq
  have h3 := Nat.pow_lt_pow_right (by omega : 1 < q) (by omega : m < m + 1)
  have h4 := Nat.one_le_pow m q (by omega)
  have h5 := Nat.le_mul_of_pos_left (q ^ (2 * m)) (by omega : 0 < q - 1); omega
private lemma cor3_arith {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) :
    2 ≤ q ^ m ∧ 2 ≤ q ^ (m + 1) ∧ q ^ (m + 1) + q ^ m ≤ q ^ (2 * m + 1) ∧
      q ^ m + q ^ (m - 1) < q ^ (2 * m) ∧ 1 ≤ q ^ (m - 1) ∧ q ^ (m - 1) < q ^ m ∧
      griesmerDefect q (2 * m + 1) ((q - 1) * (q ^ (2 * m) - q ^ m - q ^ (m - 1)))
        (q ^ (2 * m + 1) - q ^ (m + 1) - q ^ m + 1) = 0 ∧
      q ^ (2 * m + 1) - q ^ (m + 1) - q ^ m + 1 =
        griesmerBound q (2 * m + 1) ((q - 1) * (q ^ (2 * m) - q ^ m - q ^ (m - 1))) ∧
      (q ^ m - 1) * (q ^ (m + 1) - 1) = q ^ (2 * m + 1) - q ^ (m + 1) - q ^ m + 1 := by
  let u : Fin 2 → ℕ := ![m, m + 1]; have hqm2 := hq.trans (Nat.le_self_pow (by omega : m ≠ 0) q)
  have hqm1_2 := hq.trans (Nat.le_self_pow (by omega : m + 1 ≠ 0) q)
  have hqm1_pos := Nat.one_le_pow (m - 1) q (by omega)
  have hqm1_lt := Nat.pow_lt_pow_right (by omega : 1 < q) (by omega : m - 1 < m)
  have hqm_lt1 := Nat.pow_lt_pow_right (by omega : 1 < q) (by omega : m < m + 1)
  have hq2m_ge1 := Nat.pow_le_pow_right (by omega : 0 < q) (by omega : m + 1 ≤ 2 * m + 1)
  have hq2m_ge : q ^ (m + 1) + q ^ m ≤ q ^ (2 * m + 1) := by
    have h1 := Nat.pow_le_pow_right (by omega : 0 < q) (by omega : m + 2 ≤ 2 * m + 1)
    have h2 : 2 * q ^ (m + 1) ≤ q ^ (m + 2) := by
      rw [pow_succ' q (m + 1)]; exact Nat.mul_le_mul_right _ hq
    omega
  have hqm_2m : q ^ m + q ^ (m - 1) < q ^ (2 * m) := by
    have h1 := Nat.pow_le_pow_right (by omega : 0 < q) (by omega : m + 1 ≤ 2 * m)
    have h2 : 2 * q ^ m ≤ q ^ (m + 1) := by rw [pow_succ' q m]; exact Nat.mul_le_mul_right _ hq
    omega
  have hpow_le : ∑ i : Fin 2, q ^ (u i - 1) ≤ q ^ (2 * m) := by
    rw [Fin.sum_univ_two]; dsimp [u]; omega
  have hsu1 : ∑ i : Fin 2, q ^ (u i - 1) = q ^ (m - 1) + q ^ m := by
    rw [Fin.sum_univ_two]; dsimp [u]
  have hn_u : q ^ (2 * m + 1) - 1 - ∑ i : Fin 2, (q ^ u i - 1) =
      q ^ (2 * m + 1) - q ^ (m + 1) - q ^ m + 1 := by rw [Fin.sum_univ_two]; dsimp [u]; omega
  have hd_u : (q - 1) * (q ^ (2 * m) - ∑ i : Fin 2, q ^ (u i - 1)) =
      (q - 1) * (q ^ (2 * m) - q ^ m - q ^ (m - 1)) := by rw [hsu1]; congr 1; omega
  have hstrict : StrictMono u := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [u]
  have hu1 : ∀ i, 1 ≤ u i := Fin.forall_fin_two.mpr ⟨by dsimp [u]; omega, by dsimp [u]; omega⟩
  have huk : ∀ i, u i ≤ 2 * m + 1 :=
    Fin.forall_fin_two.mpr ⟨by dsimp [u]; omega, by dsimp [u]; omega⟩
  have hdef0 := griesmerDefect_ss_eq_zero_of_strictMono (e := q - 1) hq (by omega : 1 ≤ 2 * m + 1)
    le_rfl hstrict hu1 huk (by simpa only [Nat.add_sub_cancel] using hpow_le)
  have hadd := griesmerDefect_ss_add (e := q - 1) hq (by omega : 1 ≤ 2 * m + 1) hu1 huk
    (by simpa only [Nat.add_sub_cancel] using hpow_le)
  rw [sub_one_mul_qarySimplexLength_sub (by omega) u, Nat.add_sub_cancel, hn_u, hd_u] at hdef0 hadd
  have hgb : q ^ (2 * m + 1) - q ^ (m + 1) - q ^ m + 1 =
      griesmerBound q (2 * m + 1) ((q - 1) * (q ^ (2 * m) - q ^ m - q ^ (m - 1))) := by
    rw [griesmerDefect_def] at hdef0; omega
  have hprod : (q ^ m - 1) * (q ^ (m + 1) - 1) = q ^ (2 * m + 1) - q ^ (m + 1) - q ^ m + 1 := by
    zify [show 1 ≤ q ^ m by omega, show 1 ≤ q ^ (m + 1) by omega, hq2m_ge1,
      show q ^ m ≤ q ^ (2 * m + 1) - q ^ (m + 1) by omega]
    have hpow : (q ^ m : ℤ) * q ^ (m + 1) = q ^ (2 * m + 1) := by
      exact_mod_cast (by rw [← pow_add]; congr 1; omega : q ^ m * q ^ (m + 1) = q ^ (2 * m + 1))
    calc ((q ^ m : ℤ) - 1) * (q ^ (m + 1) - 1)
        = (q ^ m : ℤ) * q ^ (m + 1) - q ^ (m + 1) - q ^ m + 1 := by ring
      _ = q ^ (2 * m + 1) - q ^ (m + 1) - q ^ m + 1 := by rw [hpow]
  exact ⟨hqm2, hqm1_2, hq2m_ge, hqm_2m, hqm1_pos, hqm1_lt, hdef0, hgb, hprod⟩

/-- **Corollary 3**: for any finite field `F` and `2 ≤ m`, constructs a Griesmer (defect `0`)
optimal three-weight `[q^(2m+1) - q^(m+1) - q^m + 1, 2m + 1, (q-1)*(q^(2m) - q^m - q^(m-1))]_q`
code with exact weight distribution. -/
theorem corollary_three {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ} (hm : 2 ≤ m) :
    ∃ S : Fin 2 → Submodule F (Fin (2 * m + 1) → F),
      iSupIndep S ∧ Module.finrank F (S 0) = m ∧ Module.finrank F (S 1) = m + 1 ∧
      Fintype.card (SubspaceComplementCoord S) =
        Fintype.card F ^ (2 * m + 1) - Fintype.card F ^ (m + 1) - Fintype.card F ^ m + 1 ∧
      Module.finrank F (subspaceComplementCode S) = 2 * m + 1 ∧
      (subspaceComplementCode S : Set (SubspaceComplementCoord S → F)).hammingMinDist =
        (Fintype.card F - 1) *
          (Fintype.card F ^ (2 * m) - Fintype.card F ^ m - Fintype.card F ^ (m - 1)) ∧
      IsOptimalCodeParams F
        (Fintype.card F ^ (2 * m + 1) - Fintype.card F ^ (m + 1) - Fintype.card F ^ m + 1)
        (2 * m + 1) ((Fintype.card F - 1) *
          (Fintype.card F ^ (2 * m) - Fintype.card F ^ m - Fintype.card F ^ (m - 1))) ∧
      griesmerDefect (Fintype.card F) (2 * m + 1) ((Fintype.card F - 1) *
          (Fintype.card F ^ (2 * m) - Fintype.card F ^ m - Fintype.card F ^ (m - 1)))
        (Fintype.card F ^ (2 * m + 1) - Fintype.card F ^ (m + 1) - Fintype.card F ^ m + 1) = 0 ∧
      nonzeroWeightCount (subspaceComplementCode S) = 3 ∧ ∀ w : ℕ, (subspaceComplementCode S :
          Set (SubspaceComplementCoord S → F)).weightDistribution w = if w = 0 then 1
        else if w = (Fintype.card F - 1) *
            (Fintype.card F ^ (2 * m) - Fintype.card F ^ m - Fintype.card F ^ (m - 1)) then
          Fintype.card F ^ (2 * m + 1) - Fintype.card F ^ (m + 1) - Fintype.card F ^ m + 1
        else if w = (Fintype.card F - 1) * (Fintype.card F ^ (2 * m) - Fintype.card F ^ m) then
          Fintype.card F ^ (m + 1) - 1 else if w = (Fintype.card F - 1) *
            (Fintype.card F ^ (2 * m) - Fintype.card F ^ (m - 1)) then Fintype.card F ^ m - 1
        else 0 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card; let u : Fin 2 → ℕ := ![m, m + 1]
  obtain ⟨S, hiSup, hdimS⟩ := exists_iSupIndep_subspaces (F := F) (k := 2 * m + 1) (u := u)
    (by simp [u, Fin.sum_univ_two]; omega)
  have hdim0 : Module.finrank F (S 0) = m := hdimS 0
  have hdim1 : Module.finrank F (S 1) = m + 1 := hdimS 1
  obtain ⟨hqm2, hqm1_2, hq2m_ge, hqm_2m, hqm1_pos, hqm1_lt, hdef0, hgb, hprod⟩ := cor3_arith hq hm
  have hcond2 : ∑ i : Fin 2, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ (2 * m + 1) - Fintype.card F ^ (2 * m + 1 - 1) := by
    rw [Fin.sum_univ_two, hdim0, hdim1, Nat.add_sub_cancel]; exact cor3_cond2 hq hm
  have hpar := subspaceComplementCode_params (by omega : 1 ≤ 2 * m + 1) hiSup.pairwiseDisjoint
    (Fin.forall_fin_two.mpr ⟨by omega, by omega⟩) hcond2
  rw [show Fintype.card F ^ (2 * m + 1) - 1 - ∑ i : Fin 2,
      (Fintype.card F ^ Module.finrank F (S i) - 1) =
      Fintype.card F ^ (2 * m + 1) - Fintype.card F ^ (m + 1) - Fintype.card F ^ m + 1 by
      rw [Fin.sum_univ_two, hdim0, hdim1]; omega,
    show (Fintype.card F - 1) * (Fintype.card F ^ (2 * m + 1 - 1) -
      ∑ i : Fin 2, Fintype.card F ^ (Module.finrank F (S i) - 1)) = (Fintype.card F - 1) *
        (Fintype.card F ^ (2 * m) - Fintype.card F ^ m - Fintype.card F ^ (m - 1)) by
      rw [Fin.sum_univ_two, hdim0, hdim1, Nat.add_sub_cancel, Nat.add_sub_cancel]; congr 1; omega]
    at hpar
  have hopt : IsOptimalCodeParams F
      (Fintype.card F ^ (2 * m + 1) - Fintype.card F ^ (m + 1) - Fintype.card F ^ m + 1)
      (2 * m + 1) ((Fintype.card F - 1) *
        (Fintype.card F ^ (2 * m) - Fintype.card F ^ m - Fintype.card F ^ (m - 1))) := by
    rw [hgb] at hpar ⊢; exact isOptimalCodeParams_of_griesmer (by omega) hpar.2.2.2.2
  have hsum : ∀ x ≠ 0, (subspaceComplementCode S :
      Set (SubspaceComplementCoord S → F)).weightDistribution x =
        (if x = (Fintype.card F - 1) *
            (Fintype.card F ^ (2 * m) - Fintype.card F ^ m - Fintype.card F ^ (m - 1)) then
          Fintype.card F ^ (2 * m + 1) - Fintype.card F ^ (m + 1) - Fintype.card F ^ m + 1
        else 0) +
        (if x = (Fintype.card F - 1) * (Fintype.card F ^ (2 * m) - Fintype.card F ^ m) then
          Fintype.card F ^ (m + 1) - 1 else 0) +
        (if x = (Fintype.card F - 1) * (Fintype.card F ^ (2 * m) - Fintype.card F ^ (m - 1)) then
          Fintype.card F ^ m - 1 else 0) := fun x hx0 ↦ by
    rw [weightDist_fin_two_of_iSupIndep (by omega) (by omega) (by omega) hiSup hdim0 hdim1
      (cor3_cond2 hq hm) x hx0]
    simp only [Nat.add_sub_cancel]
    rw [hprod, show Fintype.card F ^ (2 * m) - (Fintype.card F ^ (m - 1) + Fintype.card F ^ m) =
      Fintype.card F ^ (2 * m) - Fintype.card F ^ m - Fintype.card F ^ (m - 1) by omega]; ring
  obtain ⟨hcnt, hmin, hwd⟩ := stats_three hsum (Nat.mul_pos (by omega) (by omega))
    (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
    (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)) (by omega) (by omega) (by omega)
  exact ⟨S, hiSup, hdim0, hdim1, hpar.1, hpar.2.1, hmin, hopt, hdef0, hcnt, hwd⟩

/-- **Example 6**: `q = 3, m = 2` yields a Griesmer optimal three-weight `[208, 5, 138]_3` code
with `A_138 = 208`, `A_144 = 26`, and `A_156 = 8`. -/
theorem example_six : ∃ S : Fin 2 → Submodule (ZMod 3) (Fin 5 → ZMod 3),
      iSupIndep S ∧ Module.finrank (ZMod 3) (S 0) = 2 ∧ Module.finrank (ZMod 3) (S 1) = 3 ∧
      Fintype.card (SubspaceComplementCoord S) = 208 ∧
      Module.finrank (ZMod 3) (subspaceComplementCode S) = 5 ∧
      (subspaceComplementCode S : Set (SubspaceComplementCoord S → ZMod 3)).hammingMinDist = 138 ∧
      IsOptimalCodeParams (ZMod 3) 208 5 138 ∧ griesmerDefect 3 5 138 208 = 0 ∧
      nonzeroWeightCount (subspaceComplementCode S) = 3 ∧ ∀ w : ℕ, (subspaceComplementCode S :
          Set (SubspaceComplementCoord S → ZMod 3)).weightDistribution w =
        if w = 0 then 1 else if w = 138 then 208 else if w = 144 then 26
        else if w = 156 then 8 else 0 := by
  obtain ⟨S, hiSup, hdim0, hdim1, hcard, hfin, hmin, hopt, hdef, hcnt, hwd⟩ :=
    corollary_three (F := ZMod 3) (m := 2) (by decide)
  have hq : Fintype.card (ZMod 3) = 3 := ZMod.card 3; rw [hq] at hcard hmin hopt hdef
  rw [show 3 ^ (2 * 2 + 1) - 3 ^ (2 + 1) - 3 ^ 2 + 1 = 208 by norm_num] at hcard hopt hdef
  rw [show (3 - 1) * (3 ^ (2 * 2) - 3 ^ 2 - 3 ^ (2 - 1)) = 138 by norm_num] at hmin hopt hdef
  refine ⟨S, hiSup, hdim0, hdim1, hcard, hfin, hmin, hopt, hdef, hcnt, fun w ↦ ?_⟩
  have hw := hwd w; rw [hq] at hw; norm_num at hw; exact hw
end CorollaryThree
/-! ### Theorem 4 and Example 7 -/
section TheoremFour
local instance instFactPrimeFiveFewWeight : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Disproof of Theorem 4 optimality at `q = 4, m = 2` on `GaloisField 2 2`: `[4050, 6, 3037]_4`
exists, so `[4050, 6, 3036]_4` is not optimal. -/
theorem theorem_four_not_optimal_four_two :
    ∃ _dec : DecidableEq (GaloisField 2 2),
      ¬ IsOptimalCodeParams (GaloisField 2 2) 4050 6 3036 := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num
  refine ⟨inferInstance, fun hopt ↦ ?_⟩
  rw [isOptimalCodeParams_iff] at hopt
  let u' : Fin 2 → ℕ := ![3, 1]; let c : Fin 2 → ℕ := ![2, 3]
  obtain ⟨S, hiSup, hdimS⟩ := exists_iSupIndep_subspaces (F := GaloisField 2 2) (k := 6)
    (u := u') (by simp [u', Fin.sum_univ_two])
  have hpos : ∑ j : Fin 2, c j * Fintype.card (GaloisField 2 2) ^
      (Module.finrank (GaloisField 2 2) (S j) - 1) <
      3 * Fintype.card (GaloisField 2 2) ^ (6 - 1) := by
    simp_rw [hdimS, hcard, Fin.sum_univ_two]; dsimp [u', c]; norm_num
  have hpar := hasLinearCodeParams_projective_sub_disjoint (F := GaloisField 2 2) (k := 6)
    (h := 2) (by decide) 3 hiSup.pairwiseDisjoint c (Fin.forall_fin_two.mpr ⟨by decide, by decide⟩)
    (Fin.forall_fin_two.mpr ⟨by rw [hdimS 0]; decide, by rw [hdimS 1]; decide⟩) hpos
  have hs6 : qarySimplexLength 4 6 = 1365 := by
    simp only [qarySimplexLength_def]; norm_num [Finset.sum_range_succ]
  have hs3 : qarySimplexLength 4 3 = 21 := by
    simp only [qarySimplexLength_def]; norm_num [Finset.sum_range_succ]
  rw [show 3 * qarySimplexLength (Fintype.card (GaloisField 2 2)) 6 - ∑ j : Fin 2, c j *
      qarySimplexLength (Fintype.card (GaloisField 2 2)) (Module.finrank (GaloisField 2 2) (S j)) =
      4050 by simp_rw [hdimS, hcard, Fin.sum_univ_two]; dsimp [u', c]; rw [hs6, hs3,
        qarySimplexLength_one]; norm_num,
    show 3 * Fintype.card (GaloisField 2 2) ^ (6 - 1) - ∑ j : Fin 2, c j *
      Fintype.card (GaloisField 2 2) ^ (Module.finrank (GaloisField 2 2) (S j) - 1) = 3037 by
      simp_rw [hdimS, hcard, Fin.sum_univ_two]; dsimp [u', c]] at hpar
  exact hopt.2 hpar

/-- Disproof of Theorem 4's binary Griesmer defect claim (`m = 2` over `ZMod 2`):
`griesmerDefect 2 6 26 54 = 1 ≠ 2`. -/
theorem theorem_four_defect_ne_two_binary : griesmerDefect (Fintype.card (ZMod 2)) 6 26 54 = 1 ∧
      griesmerDefect (Fintype.card (ZMod 2)) 6 26 54 ≠ 2 := by
  rw [ZMod.card, griesmerDefect_def, griesmerBound_def]; norm_num [Finset.sum_range_succ]
private lemma thm4_cond2 {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    (q ^ m - 1) + (q ^ m - 1) + (q ^ m - 1) < q ^ (3 * m) - q ^ (3 * m - 1) := by
  rcases eq_or_ne m 1 with rfl | hm2
  · rcases eq_or_ne q 2 with rfl | hq2
    · norm_num
    · have hq3 : 3 ≤ q := by omega
      have hsub : q ^ 3 - q ^ 2 = (q - 1) * q ^ 2 := by
        rw [show q ^ 3 = q * q ^ 2 by ring, Nat.sub_one_mul]
      have h3 : 3 * (q - 1) < (q - 1) * q ^ 2 := by zify [show 1 ≤ q by omega]; nlinarith
      simp only [mul_one, pow_one] at h3 ⊢; rw [show 3 - 1 = 2 by decide, hsub]; omega
  · have hsub : q ^ (3 * m) - q ^ (3 * m - 1) = (q - 1) * q ^ (3 * m - 1) := by
      rw [show q ^ (3 * m) = q * q ^ (3 * m - 1) by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 3 * m)], Nat.sub_one_mul]
    have h2 : 4 * q ^ m ≤ (q - 1) * q ^ (3 * m - 1) := by
      rcases eq_or_ne q 2 with rfl | hne
      · have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : m + 2 ≤ 3 * m - 1)
        rw [show m + 2 = 2 + m by omega, pow_add] at hle; norm_num at hle; linarith
      · have hq3 : 3 ≤ q := by omega
        have h1 := Nat.pow_le_pow_right (by omega : 0 < q) (by omega : m + 1 ≤ 3 * m - 1)
        rw [pow_succ'] at h1; have h4 : 4 ≤ (q - 1) * q := by zify [show 1 ≤ q by omega]; nlinarith
        exact ((Nat.mul_le_mul_right (q ^ m) h4).trans_eq (mul_assoc _ _ _)).trans
          (Nat.mul_le_mul_left (q - 1) h1)
    have hqm1 := Nat.one_le_pow m q (by omega); omega
private lemma thm4_arith {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    2 ≤ q ^ m ∧ 3 * q ^ m ≤ q ^ (3 * m) ∧ 1 ≤ q ^ (m - 1) ∧ 4 * q ^ (m - 1) ≤ q ^ (3 * m - 1) ∧
      griesmerDefect q (3 * m) ((q - 1) * (q ^ (3 * m - 1) - 3 * q ^ (m - 1)))
        (q ^ (3 * m) - 3 * q ^ m + 2) = if q = 2 then 1 else 2 := by
  have hqm2 := hq.trans (Nat.le_self_pow (by omega : m ≠ 0) q)
  have hq3m : 3 * q ^ m ≤ q ^ (3 * m) := by
    have h1 : q ^ (3 * m) = q ^ (2 * m) * q ^ m := by rw [← pow_add]; congr 1; omega
    have h2 : 4 ≤ q ^ (2 * m) := (by norm_num : 4 = 2 ^ 2).symm ▸
      (Nat.pow_le_pow_left hq 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
    nlinarith
  have hqm_eq : q ^ m = q * q ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
  have hqm1_pos := Nat.one_le_pow (m - 1) q (by omega)
  have hq3m1_ge : 4 * q ^ (m - 1) ≤ q ^ (3 * m - 1) := by
    have h1 := Nat.pow_le_pow_right (by omega : 0 < q) (by omega : m + 1 ≤ 3 * m - 1)
    have h2 : q ^ (m + 1) = q ^ 2 * q ^ (m - 1) := by rw [← pow_add]; congr 1; omega
    nlinarith [show 4 ≤ q ^ 2 by nlinarith]
  have hlt_sq : (q - 1) * (3 * q ^ (m - 1)) < q ^ (m + 1) := by
    rcases eq_or_ne q 2 with rfl | hq2
    · have hpos2 := Nat.one_le_pow (m - 1) 2 (by decide)
      rw [pow_succ', hqm_eq, show (2 : ℕ) - 1 = 1 from rfl, one_mul]; omega
    · have hqq : 3 * (q - 1) < q * q := by zify [show 1 ≤ q by omega]; nlinarith
      rw [pow_succ', hqm_eq, show (q - 1) * (3 * q ^ (m - 1)) = 3 * (q - 1) * q ^ (m - 1) by ring,
        show q * (q * q ^ (m - 1)) = q * q * q ^ (m - 1) by ring]
      exact Nat.mul_lt_mul_of_pos_right hqq hqm1_pos
  have hg := griesmerDefect_const_m_eq_div hq (by decide : 2 ≤ 3) hm (by omega) hlt_sq
  rw [show q ^ (3 * m) - 1 - 3 * (q ^ m - 1) = q ^ (3 * m) - 3 * q ^ m + 2 by omega] at hg
  refine ⟨hqm2, hq3m, hqm1_pos, hq3m1_ge, ?_⟩; rw [hg]; rcases eq_or_ne q 2 with rfl | hq2
  · simp only [↓reduceIte, show (2 : ℕ) - 1 = 1 from rfl, one_mul,
      show 3 * 2 ^ (m - 1) = 2 ^ (m - 1) + 2 * 2 ^ (m - 1) by ring, ← hqm_eq]
    rw [Nat.add_div_right _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)), zero_add]
  · simp only [hq2, ↓reduceIte]; exact div_sub_one_mul_pow_sub_one (by omega) (by decide) hm
private lemma thm4_wd_of_subspaces {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) {S : Fin 3 → Submodule F (Fin (3 * m) → F)} (hiSup : iSupIndep S)
    (hdimS : ∀ i : Fin 3, Module.finrank F (S i) = m) (x : ℕ) (hx0 : x ≠ 0) :
    (subspaceComplementCode S : Set (SubspaceComplementCoord S → F)).weightDistribution x =
      (if x = (Fintype.card F - 1) *
          (Fintype.card F ^ (3 * m - 1) - 3 * Fintype.card F ^ (m - 1)) then
        (Fintype.card F ^ m - 1) ^ 3 else 0) + (if x = (Fintype.card F - 1) *
          (Fintype.card F ^ (3 * m - 1) - 2 * Fintype.card F ^ (m - 1)) then
        3 * (Fintype.card F ^ m - 1) ^ 2 else 0) + (if x = (Fintype.card F - 1) *
          (Fintype.card F ^ (3 * m - 1) - Fintype.card F ^ (m - 1)) then
        3 * (Fintype.card F ^ m - 1) else 0) := by
  rw [weightDist_fin_three_of_iSupIndep hm hm hm (by omega) hiSup (hdimS 0) (hdimS 1) (hdimS 2)
    (thm4_cond2 Fintype.one_lt_card hm) x hx0,
    show Fintype.card F ^ (m - 1) + Fintype.card F ^ (m - 1) =
      2 * Fintype.card F ^ (m - 1) by omega,
    show 2 * Fintype.card F ^ (m - 1) + Fintype.card F ^ (m - 1) =
      3 * Fintype.card F ^ (m - 1) by omega,
    show ∀ a b c : ℕ, a + a + a + b + b + b + c = c + (b + b + b) + (a + a + a) from
      fun _ _ _ ↦ by ring, add_ite_three, add_ite_three,
    show (Fintype.card F ^ m - 1) * (Fintype.card F ^ m - 1) =
      (Fintype.card F ^ m - 1) ^ 2 from (sq _).symm,
    show (Fintype.card F ^ m - 1) ^ 2 * (Fintype.card F ^ m - 1) =
      (Fintype.card F ^ m - 1) ^ 3 by ring]

/-- Disproof of the weight distribution table in Theorem 4 and Example 7 at `q = 5, m = 1`:
for any direct-sum triple of lines in `Fin 3 → ZMod 5`, `A_88 = 64 ≠ 40` and `A_92 = 48 ≠ 72`. -/
theorem example_seven_weight_counterexample (S : Fin 3 → Submodule (ZMod 5) (Fin 3 → ZMod 5))
    (hiSup : iSupIndep S) (hdimS : ∀ i : Fin 3, Module.finrank (ZMod 5) (S i) = 1) :
    (subspaceComplementCode S :
        Set (SubspaceComplementCoord S → ZMod 5)).weightDistribution 88 = 64 ∧
      (subspaceComplementCode S :
          Set (SubspaceComplementCoord S → ZMod 5)).weightDistribution 88 ≠ 40 ∧
      (subspaceComplementCode S :
          Set (SubspaceComplementCoord S → ZMod 5)).weightDistribution 92 = 48 ∧
      (subspaceComplementCode S :
          Set (SubspaceComplementCoord S → ZMod 5)).weightDistribution 92 ≠ 72 ∧
      (5 ^ (3 * 1) - 3 * 5 ^ (2 * 1) - 3 * 5 ^ 1 + 5 = 40) ∧ (3 * (5 ^ (2 * 1) - 1) = 72) := by
  have h88 := thm4_wd_of_subspaces (m := 1) (by decide) hiSup hdimS 88 (by decide)
  have h92 := thm4_wd_of_subspaces (m := 1) (by decide) hiSup hdimS 92 (by decide)
  norm_num [ZMod.card] at h88 h92; exact ⟨h88, by omega, h92, by omega, by norm_num, by norm_num⟩

/-- Weight-distribution and defect version of Theorem 4 for all `1 ≤ m`. -/
theorem theorem_four_weightDistribution {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) : ∃ S : Fin 3 → Submodule F (Fin (3 * m) → F),
      iSupIndep S ∧ (∀ i : Fin 3, Module.finrank F (S i) = m) ∧
      Fintype.card (SubspaceComplementCoord S) =
        Fintype.card F ^ (3 * m) - 3 * Fintype.card F ^ m + 2 ∧
      Module.finrank F (subspaceComplementCode S) = 3 * m ∧
      (subspaceComplementCode S : Set (SubspaceComplementCoord S → F)).hammingMinDist =
        (Fintype.card F - 1) * (Fintype.card F ^ (3 * m - 1) - 3 * Fintype.card F ^ (m - 1)) ∧
      HasLinearCodeParams F (Fintype.card F ^ (3 * m) - 3 * Fintype.card F ^ m + 2) (3 * m)
        ((Fintype.card F - 1) * (Fintype.card F ^ (3 * m - 1) - 3 * Fintype.card F ^ (m - 1))) ∧
      griesmerDefect (Fintype.card F) (3 * m)
        ((Fintype.card F - 1) * (Fintype.card F ^ (3 * m - 1) - 3 * Fintype.card F ^ (m - 1)))
        (Fintype.card F ^ (3 * m) - 3 * Fintype.card F ^ m + 2) =
        (if Fintype.card F = 2 then 1 else 2) ∧ nonzeroWeightCount (subspaceComplementCode S) = 3 ∧
      ∀ w : ℕ, (subspaceComplementCode S :
          Set (SubspaceComplementCoord S → F)).weightDistribution w = if w = 0 then 1
        else if w = (Fintype.card F - 1) *
            (Fintype.card F ^ (3 * m - 1) - 3 * Fintype.card F ^ (m - 1)) then
          (Fintype.card F ^ m - 1) ^ 3 else if w = (Fintype.card F - 1) *
            (Fintype.card F ^ (3 * m - 1) - 2 * Fintype.card F ^ (m - 1)) then
          3 * (Fintype.card F ^ m - 1) ^ 2 else if w = (Fintype.card F - 1) *
            (Fintype.card F ^ (3 * m - 1) - Fintype.card F ^ (m - 1)) then
          3 * (Fintype.card F ^ m - 1) else 0 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨S, hiSup, hdimS⟩ := exists_iSupIndep_subspaces (F := F) (k := 3 * m)
    (u := fun _ : Fin 3 ↦ m) (by rw [Fin.sum_univ_three]; omega)
  obtain ⟨hqm2, hq3m, hqm1_pos, hq3m1_ge, hdef⟩ := thm4_arith hq hm
  have hcond2 : ∑ i : Fin 3, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ (3 * m) - Fintype.card F ^ (3 * m - 1) := by
    rw [Fin.sum_univ_three, hdimS, hdimS, hdimS]; exact thm4_cond2 hq hm
  have hpar := subspaceComplementCode_params (by omega : 1 ≤ 3 * m) hiSup.pairwiseDisjoint
    (fun i ↦ by rw [hdimS i]; exact hm) hcond2
  rw [show Fintype.card F ^ (3 * m) - 1 - ∑ i : Fin 3,
      (Fintype.card F ^ Module.finrank F (S i) - 1) =
      Fintype.card F ^ (3 * m) - 3 * Fintype.card F ^ m + 2 by
      rw [Fin.sum_univ_three, hdimS, hdimS, hdimS]; omega,
    show (Fintype.card F - 1) * (Fintype.card F ^ (3 * m - 1) -
      ∑ i : Fin 3, Fintype.card F ^ (Module.finrank F (S i) - 1)) = (Fintype.card F - 1) *
        (Fintype.card F ^ (3 * m - 1) - 3 * Fintype.card F ^ (m - 1)) by
      rw [Fin.sum_univ_three, hdimS, hdimS, hdimS,
        show ∀ a : ℕ, a + a + a = 3 * a from fun _ ↦ by ring]] at hpar
  obtain ⟨hcnt, hmin, hwd⟩ := stats_three (thm4_wd_of_subspaces hm hiSup hdimS)
    (Nat.mul_pos (by omega) (by omega)) (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
    (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)) (pow_pos (by omega) 3)
    (Nat.mul_pos (by decide) (pow_pos (by omega) 2)) (Nat.mul_pos (by decide) (by omega))
  exact ⟨S, hiSup, hdimS, hpar.1, hpar.2.1, hmin, hpar.2.2.2.2, hdef, hcnt, hwd⟩

/-- **Repaired Theorem 4**: for `2 ≤ m`, constructs a three-weight
`[q^(3m) - 3*q^m + 2, 3m, (q - 1) * (q^(3m - 1) - 3 * q^(m - 1))]_q` code of Griesmer defect
`if q = 2 then 1 else 2`, optimal whenever `3 ≤ m` or `q ≤ 3`, with exact weight distribution. -/
theorem theorem_four_repaired {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 2 ≤ m) : ∃ S : Fin 3 → Submodule F (Fin (3 * m) → F),
      iSupIndep S ∧ (∀ i : Fin 3, Module.finrank F (S i) = m) ∧
      Fintype.card (SubspaceComplementCoord S) =
        Fintype.card F ^ (3 * m) - 3 * Fintype.card F ^ m + 2 ∧
      Module.finrank F (subspaceComplementCode S) = 3 * m ∧
      (subspaceComplementCode S : Set (SubspaceComplementCoord S → F)).hammingMinDist =
        (Fintype.card F - 1) * (Fintype.card F ^ (3 * m - 1) - 3 * Fintype.card F ^ (m - 1)) ∧
      ((3 ≤ m ∨ Fintype.card F ≤ 3) → IsOptimalCodeParams F
        (Fintype.card F ^ (3 * m) - 3 * Fintype.card F ^ m + 2) (3 * m)
        ((Fintype.card F - 1) * (Fintype.card F ^ (3 * m - 1) - 3 * Fintype.card F ^ (m - 1)))) ∧
      griesmerDefect (Fintype.card F) (3 * m)
        ((Fintype.card F - 1) * (Fintype.card F ^ (3 * m - 1) - 3 * Fintype.card F ^ (m - 1)))
        (Fintype.card F ^ (3 * m) - 3 * Fintype.card F ^ m + 2) =
        (if Fintype.card F = 2 then 1 else 2) ∧ nonzeroWeightCount (subspaceComplementCode S) = 3 ∧
      ∀ w : ℕ, (subspaceComplementCode S :
          Set (SubspaceComplementCoord S → F)).weightDistribution w = if w = 0 then 1
        else if w = (Fintype.card F - 1) *
            (Fintype.card F ^ (3 * m - 1) - 3 * Fintype.card F ^ (m - 1)) then
          (Fintype.card F ^ m - 1) ^ 3 else if w = (Fintype.card F - 1) *
            (Fintype.card F ^ (3 * m - 1) - 2 * Fintype.card F ^ (m - 1)) then
          3 * (Fintype.card F ^ m - 1) ^ 2 else if w = (Fintype.card F - 1) *
            (Fintype.card F ^ (3 * m - 1) - Fintype.card F ^ (m - 1)) then
          3 * (Fintype.card F ^ m - 1) else 0 := by
  obtain ⟨S, hiSup, hdimS, hcard, hfin, hmin, hpar, hdef, hcnt, hwd⟩ :=
    theorem_four_weightDistribution (F := F) (by omega : 1 ≤ m)
  have hopt : (3 ≤ m ∨ Fintype.card F ≤ 3) → IsOptimalCodeParams F
      (Fintype.card F ^ (3 * m) - 3 * Fintype.card F ^ m + 2) (3 * m)
      ((Fintype.card F - 1) * (Fintype.card F ^ (3 * m - 1) - 3 * Fintype.card F ^ (m - 1))) := by
    intro hcond; have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hdvd_m : Fintype.card F ^ (m - 1) ∣
        (Fintype.card F - 1) * (Fintype.card F ^ (3 * m - 1) - 3 * Fintype.card F ^ (m - 1)) :=
      dvd_mul_of_dvd_right (Nat.dvd_sub (pow_dvd_pow _ (by omega))
        (dvd_mul_of_dvd_right dvd_rfl _)) _
    rcases hcond with hm3 | hq3
    · exact isOptimalCodeParams_of_griesmerDefect_lt_of_pow_dvd (by omega : 1 ≤ m)
        (by omega : m ≤ 3 * m) hdvd_m hpar (by rw [hdef]; split_ifs <;> omega)
    · rcases (by omega : Fintype.card F = 2 ∨ Fintype.card F = 3) with hq2 | hq3'
      · exact isOptimalCodeParams_of_griesmerDefect_lt_of_pow_dvd (by omega : 1 ≤ m)
          (by omega : m ≤ 3 * m) hdvd_m hpar (by rw [hdef, hq2]; simp; omega)
      · have hdvd_m1 : Fintype.card F ^ ((m + 1) - 1) ∣ (Fintype.card F - 1) *
            (Fintype.card F ^ (3 * m - 1) - 3 * Fintype.card F ^ (m - 1)) := by
          rw [Nat.add_sub_cancel]; refine dvd_mul_of_dvd_right (Nat.dvd_sub (pow_dvd_pow _
            (by omega)) ?_) _
          rw [hq3', ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
        exact isOptimalCodeParams_of_griesmerDefect_lt_of_pow_dvd (by omega : 1 ≤ m + 1)
          (by omega : m + 1 ≤ 3 * m) hdvd_m1 hpar
          (by rw [hdef, hq3']; simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]; omega)
  exact ⟨S, hiSup, hdimS, hcard, hfin, hmin, hopt, hdef, hcnt, hwd⟩
private lemma two_planes_fin_three (F : Type*) [Field F] :
    ∃ S : Fin 2 → Submodule F (Fin 3 → F), ∀ j : Fin 2, Module.finrank F (S j) = 2 := by
  let P0 : Submodule F (Fin 3 → F) :=
    Submodule.pi Set.univ fun t : Fin 3 ↦ if t.1 < 2 then (⊤ : Submodule F F) else ⊥
  let e : (Fin 2 → F) ≃ₗ[F] ↥P0 :=
    { toFun := fun x ↦ ⟨fun t ↦ if ht : t.1 < 2 then x ⟨t.1, ht⟩ else 0,
        Submodule.mem_pi.mpr fun t _ ↦ by by_cases ht : t.1 < 2 <;> simp [ht]⟩
      invFun := fun y t ↦ y.1 ⟨t.1, by have := t.2; omega⟩
      map_add' := fun x y ↦ Subtype.ext <| funext fun t ↦ by
        dsimp only [Pi.add_apply, Submodule.coe_add]
        by_cases ht : t.1 < 2 <;> simp only [ht, ↓reduceDIte, add_zero]
      map_smul' := fun c x ↦ Subtype.ext <| funext fun t ↦ by
        dsimp only [Pi.smul_apply, SetLike.val_smul, RingHom.id_apply]
        by_cases ht : t.1 < 2 <;> simp only [ht, ↓reduceDIte, smul_zero]
      left_inv := fun x ↦ funext fun t ↦ by simp [t.2]
      right_inv := fun y ↦ Subtype.ext <| funext fun t ↦ by
        by_cases ht : t.1 < 2
        · simp only [ht, ↓reduceDIte]
        · simp only [ht, ↓reduceDIte]
          have hm := Submodule.mem_pi.mp y.2 t (Set.mem_univ t)
          simp only [ht, ↓reduceIte, Submodule.mem_bot] at hm; exact hm.symm }
  exact ⟨fun _ ↦ P0, fun _ ↦ by rw [← LinearEquiv.finrank_eq e, Module.finrank_fin_fun]⟩

/-- **Example 7**: `q = 5, m = 1` yields a near-optimal three-weight `[112, 3, 88]_5` code with
corrected weights `A_88 = 64`, `A_92 = 48`, and `A_96 = 12` (since `[112, 3, 90]_5` exists and no
`[112, 3, 91]_5` exists). -/
theorem example_seven : ∃ S : Fin 3 → Submodule (ZMod 5) (Fin 3 → ZMod 5),
      iSupIndep S ∧ (∀ i : Fin 3, Module.finrank (ZMod 5) (S i) = 1) ∧
      Fintype.card (SubspaceComplementCoord S) = 112 ∧
      Module.finrank (ZMod 5) (subspaceComplementCode S) = 3 ∧
      (subspaceComplementCode S : Set (SubspaceComplementCoord S → ZMod 5)).hammingMinDist = 88 ∧
      IsNearOptimalCodeParams (ZMod 5) 112 3 88 ∧
      nonzeroWeightCount (subspaceComplementCode S) = 3 ∧ ∀ w : ℕ, (subspaceComplementCode S :
          Set (SubspaceComplementCoord S → ZMod 5)).weightDistribution w =
        if w = 0 then 1 else if w = 88 then 64 else if w = 92 then 48
        else if w = 96 then 12 else 0 := by
  classical
  obtain ⟨S, hiSup, hdimS, hcard, hfin, hmin, hpar88, _, hcnt, hwd⟩ :=
    theorem_four_weightDistribution (F := ZMod 5) (m := 1) (by decide)
  have hq5 : Fintype.card (ZMod 5) = 5 := ZMod.card 5; rw [hq5] at hcard hpar88 hmin
  rw [show 5 ^ (3 * 1) - 3 * 5 ^ 1 + 2 = 112 by norm_num] at hcard hpar88
  rw [show (5 - 1) * (5 ^ (3 * 1 - 1) - 3 * 5 ^ (1 - 1)) = 88 by norm_num] at hpar88 hmin
  obtain ⟨P, hPdim⟩ := two_planes_fin_three (ZMod 5); let c : Fin 2 → ℕ := ![1, 1]
  have hcover : ∀ Q : Projectivization (ZMod 5) (Fin 3 → ZMod 5),
      (∑ j : Fin 2, if Q.submodule ≤ P j then c j else 0) ≤ 4 := fun Q ↦ by
    rw [Fin.sum_univ_two]; dsimp [c]
    by_cases h0 : Q.submodule ≤ P 0 <;> by_cases h1 : Q.submodule ≤ P 1 <;> simp [h0, h1]
  have hpos : ∑ j : Fin 2, c j * Fintype.card (ZMod 5) ^ (Module.finrank (ZMod 5) (P j) - 1) <
      4 * Fintype.card (ZMod 5) ^ (3 - 1) := by
    simp_rw [hPdim, hq5, Fin.sum_univ_two]; dsimp [c]; norm_num
  have hpar90 := (hasLinearCodeParams_projective_sub (F := ZMod 5) (k := 3) (h := 2) (by decide)
    4 c (fun j ↦ by rw [hPdim j]; decide) hcover hpos).choose_spec.2.2.2
  rw [show 4 * qarySimplexLength (Fintype.card (ZMod 5)) 3 - ∑ j : Fin 2, c j *
      qarySimplexLength (Fintype.card (ZMod 5)) (Module.finrank (ZMod 5) (P j)) = 112 by
      simp_rw [hPdim, hq5, Fin.sum_univ_two, qarySimplexLength_def]
      dsimp [c]; norm_num [Finset.sum_range_succ],
    show 4 * Fintype.card (ZMod 5) ^ (3 - 1) - ∑ j : Fin 2, c j *
      Fintype.card (ZMod 5) ^ (Module.finrank (ZMod 5) (P j) - 1) = 90 by
      simp_rw [hPdim, hq5, Fin.sum_univ_two]; dsimp [c]] at hpar90
  have hno91 : ¬ HasLinearCodeParams (ZMod 5) 112 3 91 := by
    refine not_hasLinearCodeParams_of_lt_griesmerBound (F := ZMod 5) (by decide) ?_
    rw [hq5, griesmerBound_def]; norm_num [Finset.sum_range_succ]
  refine ⟨S, hiSup, hdimS, hcard, hfin, hmin, ⟨hpar88, hpar90, hno91⟩, hcnt, fun w ↦ ?_⟩
  have hw := hwd w; rw [hq5] at hw; norm_num at hw; exact hw
end TheoremFour
/-! ### Theorem 5 and Example 8 -/
section TheoremFive
/-- Disproof of Theorem 5(1) optimality at `q = 3, m = 1`: `[68, 4, 45]_3` exists (from `3`
disjoint planes in `Fin 4 → ZMod 3`), so `[68, 4, 44]_3` is not optimal. -/
theorem theorem_five_not_optimal_three_one : ¬ IsOptimalCodeParams (ZMod 3) 68 4 44 := by
  intro hopt; rw [isOptimalCodeParams_iff] at hopt
  obtain ⟨S, hdisj, hdimP, _, _⟩ :=
    exists_pairwise_disjoint_planes_and_two_lines_fin_four (F := ZMod 3) (r := 3) (by decide)
  let S3 : Fin 3 → Submodule (ZMod 3) (Fin 4 → ZMod 3) := fun i ↦ S ⟨i.1, by omega⟩
  have hdisj3 : Pairwise (fun i j ↦ Disjoint (S3 i) (S3 j)) := fun i j hij ↦
    hdisj (fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h)))
  have hdim3 : ∀ i : Fin 3, Module.finrank (ZMod 3) (S3 i) = 2 := fun i ↦ hdimP i
  let c : Fin 3 → ℕ := ![1, 1, 1]
  have hpos : ∑ j : Fin 3, c j * Fintype.card (ZMod 3) ^ (Module.finrank (ZMod 3) (S3 j) - 1) <
      2 * Fintype.card (ZMod 3) ^ (4 - 1) := by
    simp_rw [hdim3, ZMod.card, Fin.sum_univ_three]; dsimp [c]; norm_num
  have hpar := hasLinearCodeParams_projective_sub_disjoint (F := ZMod 3) (k := 4) (h := 3)
    (by decide) 2 hdisj3 c (fun j ↦ by fin_cases j <;> decide)
    (fun j ↦ by rw [hdim3 j]; decide) hpos
  rw [show 2 * qarySimplexLength (Fintype.card (ZMod 3)) 4 - ∑ j : Fin 3, c j *
      qarySimplexLength (Fintype.card (ZMod 3)) (Module.finrank (ZMod 3) (S3 j)) = 68 by
      simp_rw [hdim3, ZMod.card, Fin.sum_univ_three, qarySimplexLength_def]
      dsimp [c]; norm_num [Finset.sum_range_succ],
    show 2 * Fintype.card (ZMod 3) ^ (4 - 1) - ∑ j : Fin 3, c j *
      Fintype.card (ZMod 3) ^ (Module.finrank (ZMod 3) (S3 j) - 1) = 45 by
      simp_rw [hdim3, ZMod.card, Fin.sum_univ_three]; dsimp [c]] at hpar
  exact hopt.2 hpar

/-- Disproof of Theorem 5(1) optimality at `q = 3, m = 2`: `[2144, 7, 1429]_3` exists, so
`[2144, 7, 1428]_3` is not optimal. -/
theorem theorem_five_not_optimal_three_two : ¬ IsOptimalCodeParams (ZMod 3) 2144 7 1428 := by
  intro hopt; rw [isOptimalCodeParams_iff] at hopt
  let u' : Fin 2 → ℕ := ![4, 1]; let c : Fin 2 → ℕ := ![1, 2]
  obtain ⟨S, hiSup, hdimS⟩ := exists_iSupIndep_subspaces (F := ZMod 3) (k := 7) (u := u')
    (by simp [u', Fin.sum_univ_two])
  have hpos : ∑ j : Fin 2, c j * Fintype.card (ZMod 3) ^ (Module.finrank (ZMod 3) (S j) - 1) <
      2 * Fintype.card (ZMod 3) ^ (7 - 1) := by
    simp_rw [hdimS, ZMod.card, Fin.sum_univ_two]; dsimp [u', c]; norm_num
  have hpar := hasLinearCodeParams_projective_sub_disjoint (F := ZMod 3) (k := 7) (h := 2)
    (by decide) 2 hiSup.pairwiseDisjoint c (Fin.forall_fin_two.mpr ⟨by decide, by decide⟩)
    (Fin.forall_fin_two.mpr ⟨by rw [hdimS 0]; decide, by rw [hdimS 1]; decide⟩) hpos
  rw [show 2 * qarySimplexLength (Fintype.card (ZMod 3)) 7 - ∑ j : Fin 2, c j *
      qarySimplexLength (Fintype.card (ZMod 3)) (Module.finrank (ZMod 3) (S j)) = 2144 by
      simp_rw [hdimS, ZMod.card, Fin.sum_univ_two, qarySimplexLength_def]
      dsimp [u', c]; norm_num [Finset.sum_range_succ],
    show 2 * Fintype.card (ZMod 3) ^ (7 - 1) - ∑ j : Fin 2, c j *
      Fintype.card (ZMod 3) ^ (Module.finrank (ZMod 3) (S j) - 1) = 1429 by
      simp_rw [hdimS, ZMod.card, Fin.sum_univ_two]; dsimp [u', c]] at hpar
  exact hopt.2 hpar
private lemma thm5_cond2 {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    (q ^ m - 1) + (q ^ m - 1) + (q ^ (m + 1) - 1) < q ^ (3 * m + 1) - q ^ (3 * m) := by
  have hsub : q ^ (3 * m + 1) - q ^ (3 * m) = (q - 1) * q ^ (3 * m) := by
    rw [pow_succ', Nat.sub_one_mul]
  have hqm1 := Nat.one_le_pow m q (by omega); have hqm1_1 := Nat.one_le_pow (m + 1) q (by omega)
  rcases eq_or_ne m 1 with rfl | hm2
  · rcases eq_or_ne q 2 with rfl | hq2
    · norm_num
    · have hq3 : 3 ≤ q := by omega
      have h1 : q ^ 3 = q * q ^ 2 := by ring
      have h2 : 2 ≤ (q - 1) * q := by zify [show 1 ≤ q by omega]; nlinarith
      have h3 : 2 * q ^ 2 ≤ (q - 1) * q ^ 3 := by
        rw [h1, ← mul_assoc]; exact Nat.mul_le_mul_right (q ^ 2) h2
      have h4 : 2 * q + q ^ 2 ≤ 2 * q ^ 2 := by nlinarith
      simp only [pow_one, mul_one] at *; rw [show 1 + 1 = 2 by decide] at *; omega
  · have hle1 := Nat.pow_le_pow_right (by omega : 0 < q) (by omega : m + 2 ≤ 3 * m)
    have hle2 : 2 * q ^ (m + 1) ≤ q ^ (m + 2) := by
      rw [pow_succ' q (m + 1)]; exact Nat.mul_le_mul_right _ hq
    have hle3 : 2 * q ^ m ≤ q ^ (m + 1) := by rw [pow_succ' q m]; exact Nat.mul_le_mul_right _ hq
    have hle4 : q ^ (m + 2) ≤ (q - 1) * q ^ (3 * m) :=
      hle1.trans (Nat.le_mul_of_pos_left _ (by omega)); omega
private lemma thm5_defect {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    griesmerDefect q (3 * m + 1) ((q - 1) * (q ^ (3 * m) - 2 * q ^ (m - 1) - q ^ m))
        (q ^ (3 * m + 1) - 2 * q ^ m - q ^ (m + 1) + 2) = 2 := by
  let u : Fin 3 → ℕ := ![m, m, m + 1]
  have hqm : q ^ m = q * q ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
  have hqm_z : (q : ℤ) ^ m = q * q ^ (m - 1) := by exact_mod_cast hqm
  have hqm1_eq : q ^ (m + 1) = q * q ^ m := by rw [pow_succ']
  have hqm1_z : (q : ℤ) ^ (m + 1) = q * q ^ m := by exact_mod_cast hqm1_eq
  have hsu1 : ∑ i : Fin 3, q ^ (u i - 1) = 2 * q ^ (m - 1) + q ^ m := by
    rw [Fin.sum_univ_three]; dsimp [u]; omega
  have hle : ∑ i : Fin 3, q ^ (u i - 1) ≤ q ^ (3 * m) := by
    rw [hsu1]; have := Nat.pow_le_pow_right (by omega : 0 < q) (by omega : m - 1 ≤ m)
    have h1 := Nat.pow_le_pow_right (by omega : 0 < q) (by omega : m + 2 ≤ 3 * m)
    have h2 : 4 * q ^ m ≤ q ^ (m + 2) := by
      rw [show m + 2 = 2 + m by omega, pow_add]; exact Nat.mul_le_mul_right _ (by nlinarith)
    omega
  have hqm1 := Nat.one_le_pow m q (by omega); have hqm1_1 := Nat.one_le_pow (m + 1) q (by omega)
  have hq3m1_1 := Nat.one_le_pow (3 * m + 1) q (by omega)
  have hq3m_ge : 2 * q ^ m + q ^ (m + 1) ≤ q ^ (3 * m + 1) := by
    have h1 : 2 * q ^ m ≤ q ^ (m + 1) := by rw [pow_succ' q m]; exact Nat.mul_le_mul_right _ hq
    have h2 : 2 * q ^ (m + 1) ≤ q ^ (m + 2) := by
      rw [pow_succ' q (m + 1)]; exact Nat.mul_le_mul_right _ hq
    have h3 := Nat.pow_le_pow_right (by omega : 0 < q) (by omega : m + 2 ≤ 3 * m + 1); omega
  have hsu : ∑ i : Fin 3, (q ^ u i - 1) = 2 * (q ^ m - 1) + (q ^ (m + 1) - 1) := by
    rw [Fin.sum_univ_three]; dsimp [u]; omega
  have hn_eq : q ^ (3 * m + 1) - 1 - ∑ i : Fin 3, (q ^ u i - 1) =
      q ^ (3 * m + 1) - 2 * q ^ m - q ^ (m + 1) + 2 := by
    rw [hsu]; zify [hqm1, hqm1_1, hq3m1_1, hq3m_ge, show 2 * q ^ m ≤ q ^ (3 * m + 1) from by omega,
      show q ^ (m + 1) ≤ q ^ (3 * m + 1) - 2 * q ^ m from by omega,
      show 2 * (q ^ m - 1) + (q ^ (m + 1) - 1) ≤ q ^ (3 * m + 1) - 1 from by omega]; ring
  have hg := griesmerDefect_sub_one_eq_sum_Ico hq (by omega : 1 ≤ 3 * m + 1)
    (fun i ↦ by fin_cases i <;> dsimp [u] <;> omega)
    (fun i ↦ by fin_cases i <;> dsimp [u] <;> omega) hle
  rw [hn_eq, show (q - 1) * (q ^ (3 * m + 1 - 1) - ∑ i : Fin 3, q ^ (u i - 1)) =
    (q - 1) * (q ^ (3 * m) - 2 * q ^ (m - 1) - q ^ m) by
    rw [Nat.add_sub_cancel, hsu1]; congr 1; omega] at hg
  have hm_mem : m ∈ Finset.Ico 1 (3 * m + 1) := Finset.mem_Ico.mpr ⟨hm, by omega⟩
  have hm1_mem : m + 1 ∈ (Finset.Ico 1 (3 * m + 1)).erase m :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
  rw [hg, ← Finset.add_sum_erase _ _ hm_mem, ← Finset.add_sum_erase _ _ hm1_mem]
  have hm_term : ((q - 1) * ∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ u i ≤ m),
      q ^ (u i - 1)) / q ^ m = 1 := by
    rw [show (Finset.univ.filter fun i : Fin 3 ↦ u i ≤ m) = {0, 1} by
      ext i; fin_cases i <;> simp [u], Finset.sum_pair (by decide)]
    dsimp [u]; rw [← two_mul]; exact div_sub_one_mul_pow_sub_one hq (by decide) hm
  have hrem_lt : (q - 2) * q ^ (m - 1) < q ^ (m + 1) := by
    rw [hqm1_eq, hqm]
    exact (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))).trans_le
      (Nat.le_mul_of_pos_left _ (by omega))
  have hm1_term : ((q - 1) * ∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ u i ≤ m + 1),
      q ^ (u i - 1)) / q ^ (m + 1) = 1 := by
    rw [Finset.filter_eq_self.mpr fun i _ ↦ by fin_cases i <;> dsimp [u] <;> omega, hsu1,
      show (q - 1) * (2 * q ^ (m - 1) + q ^ m) = (q - 2) * q ^ (m - 1) + 1 * q ^ (m + 1) by
        zify [show 1 ≤ q by omega, hq]; rw [hqm1_z, hqm_z]; ring,
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hrem_lt, zero_add]
  have hrest : ∑ j ∈ ((Finset.Ico 1 (3 * m + 1)).erase m).erase (m + 1),
      ((q - 1) * ∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ u i ≤ j), q ^ (u i - 1)) / q ^ j =
      0 := Finset.sum_eq_zero fun j hj ↦ by
    have hj1 := Finset.ne_of_mem_erase hj
    have hj0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
    rcases lt_or_gt_of_ne hj0 with hlt | hgt
    · rw [Finset.filter_eq_empty_iff.mpr fun i _ ↦ by fin_cases i <;> dsimp [u] <;> omega,
        Finset.sum_empty, mul_zero, Nat.zero_div]
    · rw [Finset.filter_eq_self.mpr fun i _ ↦ by fin_cases i <;> dsimp [u] <;> omega, hsu1]
      apply Nat.div_eq_of_lt
      have hlt_m2 : (q - 1) * (2 * q ^ (m - 1) + q ^ m) < q ^ (m + 2) := by
        have hnum : (q - 1) * (2 * q ^ (m - 1) + q ^ m) = q ^ (m + 1) + (q - 2) * q ^ (m - 1) := by
          zify [show 1 ≤ q by omega, hq]; rw [hqm1_z, hqm_z]; ring
        have h2m1 : 2 * q ^ (m + 1) ≤ q ^ (m + 2) := by
          rw [pow_succ' q (m + 1)]; exact Nat.mul_le_mul_right _ hq
        omega
      exact hlt_m2.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  rw [hm_term, hm1_term, hrest, add_zero]
private lemma thm5_wd_of_subspaces {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) {S : Fin 3 → Submodule F (Fin (3 * m + 1) → F)} (hiSup : iSupIndep S)
    (hdim0 : Module.finrank F (S 0) = m) (hdim1 : Module.finrank F (S 1) = m)
    (hdim2 : Module.finrank F (S 2) = m + 1) (x : ℕ) (hx0 : x ≠ 0) :
    (subspaceComplementCode S : Set (SubspaceComplementCoord S → F)).weightDistribution x =
      (if x = (Fintype.card F - 1) *
          (Fintype.card F ^ (3 * m) - 2 * Fintype.card F ^ (m - 1) - Fintype.card F ^ m) then
        (Fintype.card F ^ m - 1) ^ 2 * (Fintype.card F ^ (m + 1) - 1) else 0) +
      (if x = (Fintype.card F - 1) *
          (Fintype.card F ^ (3 * m) - Fintype.card F ^ (m - 1) - Fintype.card F ^ m) then
        2 * (Fintype.card F ^ m - 1) * (Fintype.card F ^ (m + 1) - 1) else 0) +
      (if x = (Fintype.card F - 1) * (Fintype.card F ^ (3 * m) - 2 * Fintype.card F ^ (m - 1)) then
        (Fintype.card F ^ m - 1) ^ 2 else 0) +
      (if x = (Fintype.card F - 1) * (Fintype.card F ^ (3 * m) - Fintype.card F ^ m) then
        Fintype.card F ^ (m + 1) - 1 else 0) +
      (if x = (Fintype.card F - 1) * (Fintype.card F ^ (3 * m) - Fintype.card F ^ (m - 1)) then
        2 * (Fintype.card F ^ m - 1) else 0) := by
  rw [weightDist_fin_three_of_iSupIndep hm hm (by omega) (by omega) hiSup hdim0 hdim1 hdim2
    (thm5_cond2 Fintype.one_lt_card hm) x hx0]
  simp only [Nat.add_sub_cancel]
  rw [show Fintype.card F ^ (m - 1) + Fintype.card F ^ (m - 1) =
      2 * Fintype.card F ^ (m - 1) by omega,
    show Fintype.card F ^ (3 * m) - (Fintype.card F ^ (m - 1) + Fintype.card F ^ m) =
      Fintype.card F ^ (3 * m) - Fintype.card F ^ (m - 1) - Fintype.card F ^ m by omega,
    show Fintype.card F ^ (3 * m) - (2 * Fintype.card F ^ (m - 1) + Fintype.card F ^ m) =
      Fintype.card F ^ (3 * m) - 2 * Fintype.card F ^ (m - 1) - Fintype.card F ^ m by omega,
    show ∀ a b c d e : ℕ, a + a + b + c + d + d + e = e + (d + d) + c + b + (a + a) from
      fun _ _ _ _ _ ↦ by ring, add_ite_two, add_ite_two,
    show (Fintype.card F ^ m - 1) * (Fintype.card F ^ m - 1) =
      (Fintype.card F ^ m - 1) ^ 2 from (sq _).symm,
    show 2 * ((Fintype.card F ^ m - 1) * (Fintype.card F ^ (m + 1) - 1)) =
      2 * (Fintype.card F ^ m - 1) * (Fintype.card F ^ (m + 1) - 1) by ring,
    show (Fintype.card F ^ m - 1) ^ 2 * (Fintype.card F ^ (m + 1) - 1) =
      (Fintype.card F ^ m - 1) * (Fintype.card F ^ m - 1) * (Fintype.card F ^ (m + 1) - 1) by ring]

/-- Disproof of the weight distribution table in Theorem 5 and Example 8 at `q = 2, m = 2`:
for any direct-sum triple of dimensions `(2, 2, 3)` in `Fin 7 → ZMod 2`,
`A_56 = 63 ≠ 91`, `A_58 = 42 ≠ 8`, and `A_60 = 16 ≠ 22`. -/
theorem example_eight_weight_counterexample
    (S : Fin 3 → Submodule (ZMod 2) (Fin 7 → ZMod 2)) (hiSup : iSupIndep S)
    (hdim0 : Module.finrank (ZMod 2) (S 0) = 2) (hdim1 : Module.finrank (ZMod 2) (S 1) = 2)
    (hdim2 : Module.finrank (ZMod 2) (S 2) = 3) : (subspaceComplementCode S :
        Set (SubspaceComplementCoord S → ZMod 2)).weightDistribution 56 = 63 ∧
      (subspaceComplementCode S :
          Set (SubspaceComplementCoord S → ZMod 2)).weightDistribution 56 ≠ 91 ∧
      (subspaceComplementCode S :
          Set (SubspaceComplementCoord S → ZMod 2)).weightDistribution 58 = 42 ∧
      (subspaceComplementCode S :
          Set (SubspaceComplementCoord S → ZMod 2)).weightDistribution 58 ≠ 8 ∧
      (subspaceComplementCode S :
          Set (SubspaceComplementCoord S → ZMod 2)).weightDistribution 60 = 16 ∧
      (subspaceComplementCode S :
          Set (SubspaceComplementCoord S → ZMod 2)).weightDistribution 60 ≠ 22 := by
  have h56 := thm5_wd_of_subspaces (m := 2) (by decide) hiSup hdim0 hdim1 hdim2 56 (by decide)
  have h58 := thm5_wd_of_subspaces (m := 2) (by decide) hiSup hdim0 hdim1 hdim2 58 (by decide)
  have h60 := thm5_wd_of_subspaces (m := 2) (by decide) hiSup hdim0 hdim1 hdim2 60 (by decide)
  norm_num [ZMod.card] at h56 h58 h60; exact ⟨h56, by omega, h58, by omega, h60, by omega⟩
private lemma thm5_base {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ} (hm : 1 ≤ m) :
    ∃ S : Fin 3 → Submodule F (Fin (3 * m + 1) → F),
      iSupIndep S ∧ Module.finrank F (S 0) = m ∧ Module.finrank F (S 1) = m ∧
        Module.finrank F (S 2) = m + 1 ∧ Fintype.card (SubspaceComplementCoord S) =
        Fintype.card F ^ (3 * m + 1) - 2 * Fintype.card F ^ m - Fintype.card F ^ (m + 1) + 2 ∧
      Module.finrank F (subspaceComplementCode S) = 3 * m + 1 ∧ HasLinearCodeParams F
        (Fintype.card F ^ (3 * m + 1) - 2 * Fintype.card F ^ m - Fintype.card F ^ (m + 1) + 2)
        (3 * m + 1) ((Fintype.card F - 1) *
          (Fintype.card F ^ (3 * m) - 2 * Fintype.card F ^ (m - 1) - Fintype.card F ^ m)) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card; let u : Fin 3 → ℕ := ![m, m, m + 1]
  obtain ⟨S, hiSup, hdimS⟩ := exists_iSupIndep_subspaces (F := F) (k := 3 * m + 1) (u := u)
    (by simp [u, Fin.sum_univ_three]; omega)
  have hdim0 : Module.finrank F (S 0) = m := hdimS 0
  have hdim1 : Module.finrank F (S 1) = m := hdimS 1
  have hdim2 : Module.finrank F (S 2) = m + 1 := hdimS 2
  have hcond2 : ∑ i : Fin 3, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ (3 * m + 1) - Fintype.card F ^ (3 * m + 1 - 1) := by
    rw [Fin.sum_univ_three, hdim0, hdim1, hdim2, Nat.add_sub_cancel]; exact thm5_cond2 hq hm
  have hpar := subspaceComplementCode_params (by omega : 1 ≤ 3 * m + 1) hiSup.pairwiseDisjoint
    (fun i ↦ by fin_cases i <;> simp [hdim0, hdim1, hdim2] <;> omega) hcond2
  have hqm1 := Nat.one_le_pow m (Fintype.card F) (by omega)
  have hqm1_1 := Nat.one_le_pow (m + 1) (Fintype.card F) (by omega)
  have hq3m_ge : 2 * Fintype.card F ^ m + Fintype.card F ^ (m + 1) ≤
      Fintype.card F ^ (3 * m + 1) := by
    have h1 : 2 * Fintype.card F ^ m ≤ Fintype.card F ^ (m + 1) := by
      rw [pow_succ' (Fintype.card F) m]; exact Nat.mul_le_mul_right _ hq
    have h2 : 2 * Fintype.card F ^ (m + 1) ≤ Fintype.card F ^ (m + 2) := by
      rw [pow_succ' (Fintype.card F) (m + 1)]; exact Nat.mul_le_mul_right _ hq
    have h3 := Nat.pow_le_pow_right (by omega : 0 < Fintype.card F) (by omega : m + 2 ≤ 3 * m + 1)
    omega
  rw [show Fintype.card F ^ (3 * m + 1) - 1 - ∑ i : Fin 3,
      (Fintype.card F ^ Module.finrank F (S i) - 1) =
      Fintype.card F ^ (3 * m + 1) - 2 * Fintype.card F ^ m - Fintype.card F ^ (m + 1) + 2 by
      rw [Fin.sum_univ_three, hdim0, hdim1, hdim2]; omega,
    show (Fintype.card F - 1) * (Fintype.card F ^ (3 * m + 1 - 1) -
      ∑ i : Fin 3, Fintype.card F ^ (Module.finrank F (S i) - 1)) = (Fintype.card F - 1) *
        (Fintype.card F ^ (3 * m) - 2 * Fintype.card F ^ (m - 1) - Fintype.card F ^ m) by
      rw [Fin.sum_univ_three, hdim0, hdim1, hdim2, Nat.add_sub_cancel, Nat.add_sub_cancel]
      congr 1; omega] at hpar
  exact ⟨S, hiSup, hdim0, hdim1, hdim2, hpar.1, hpar.2.1, hpar.2.2.2.2⟩
private lemma thm5_part1_arith {q m : ℕ} (hq : 3 ≤ q) (hm : 1 ≤ m) :
    3 ≤ q ^ m ∧ 3 ≤ q ^ (m + 1) ∧ 1 ≤ q ^ (m - 1) ∧ 2 * q ^ (m - 1) < q ^ m ∧
      2 * q ^ (m - 1) + q ^ m < q ^ (3 * m) := by
  have hqm1_pos := Nat.one_le_pow (m - 1) q (by omega)
  have hqm_eq : q ^ m = q * q ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
  have hqm_gt : 2 * q ^ (m - 1) < q ^ m := by
    rw [hqm_eq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hqm1_pos
  have h1 := Nat.pow_le_pow_right (by omega : 0 < q) (by omega : m + 2 ≤ 3 * m)
  have h2 : 3 * q ^ (m + 1) ≤ q ^ (m + 2) := by
    rw [pow_succ' q (m + 1)]; exact Nat.mul_le_mul_right _ hq
  have h3 : 3 * q ^ m ≤ q ^ (m + 1) := by rw [pow_succ' q m]; exact Nat.mul_le_mul_right _ hq
  exact ⟨hq.trans (Nat.le_self_pow (by omega) _), hq.trans (Nat.le_self_pow (by omega) _),
    hqm1_pos, hqm_gt, by omega⟩

/-- **Repaired Theorem 5(1)**: for `3 ≤ q` and `1 ≤ m`, constructs a five-weight
`[q^(3m+1) - 2*q^m - q^(m+1) + 2, 3m + 1, (q-1)*(q^(3m) - 2*q^(m-1) - q^m)]_q` code of Griesmer
defect `2` (optimal when `3 ≤ m`) with corrected exact five-weight distribution. -/
theorem theorem_five_part1_repaired {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hq : 3 ≤ Fintype.card F) (hm : 1 ≤ m) :
    ∃ S : Fin 3 → Submodule F (Fin (3 * m + 1) → F),
      iSupIndep S ∧ Module.finrank F (S 0) = m ∧ Module.finrank F (S 1) = m ∧
        Module.finrank F (S 2) = m + 1 ∧ Fintype.card (SubspaceComplementCoord S) =
        Fintype.card F ^ (3 * m + 1) - 2 * Fintype.card F ^ m - Fintype.card F ^ (m + 1) + 2 ∧
      Module.finrank F (subspaceComplementCode S) = 3 * m + 1 ∧
      (subspaceComplementCode S : Set (SubspaceComplementCoord S → F)).hammingMinDist =
        (Fintype.card F - 1) *
          (Fintype.card F ^ (3 * m) - 2 * Fintype.card F ^ (m - 1) - Fintype.card F ^ m) ∧
      HasLinearCodeParams F
        (Fintype.card F ^ (3 * m + 1) - 2 * Fintype.card F ^ m - Fintype.card F ^ (m + 1) + 2)
        (3 * m + 1) ((Fintype.card F - 1) *
          (Fintype.card F ^ (3 * m) - 2 * Fintype.card F ^ (m - 1) - Fintype.card F ^ m)) ∧
      griesmerDefect (Fintype.card F) (3 * m + 1) ((Fintype.card F - 1) *
          (Fintype.card F ^ (3 * m) - 2 * Fintype.card F ^ (m - 1) - Fintype.card F ^ m))
        (Fintype.card F ^ (3 * m + 1) - 2 * Fintype.card F ^ m - Fintype.card F ^ (m + 1) + 2) = 2 ∧
      (3 ≤ m → IsOptimalCodeParams F
        (Fintype.card F ^ (3 * m + 1) - 2 * Fintype.card F ^ m - Fintype.card F ^ (m + 1) + 2)
        (3 * m + 1) ((Fintype.card F - 1) *
          (Fintype.card F ^ (3 * m) - 2 * Fintype.card F ^ (m - 1) - Fintype.card F ^ m))) ∧
      nonzeroWeightCount (subspaceComplementCode S) = 5 ∧ ∀ w : ℕ, (subspaceComplementCode S :
          Set (SubspaceComplementCoord S → F)).weightDistribution w = if w = 0 then 1
        else if w = (Fintype.card F - 1) *
            (Fintype.card F ^ (3 * m) - 2 * Fintype.card F ^ (m - 1) - Fintype.card F ^ m) then
          (Fintype.card F ^ m - 1) ^ 2 * (Fintype.card F ^ (m + 1) - 1)
        else if w = (Fintype.card F - 1) *
            (Fintype.card F ^ (3 * m) - Fintype.card F ^ (m - 1) - Fintype.card F ^ m) then
          2 * (Fintype.card F ^ m - 1) * (Fintype.card F ^ (m + 1) - 1)
        else if w = (Fintype.card F - 1) *
            (Fintype.card F ^ (3 * m) - 2 * Fintype.card F ^ (m - 1)) then
          (Fintype.card F ^ m - 1) ^ 2
        else if w = (Fintype.card F - 1) * (Fintype.card F ^ (3 * m) - Fintype.card F ^ m) then
          Fintype.card F ^ (m + 1) - 1 else if w = (Fintype.card F - 1) *
            (Fintype.card F ^ (3 * m) - Fintype.card F ^ (m - 1)) then 2 * (Fintype.card F ^ m - 1)
        else 0 := by
  obtain ⟨S, hiSup, hdim0, hdim1, hdim2, hcard, hfin, hpar⟩ := thm5_base (F := F) hm
  obtain ⟨hqm3, hqm1_3, hqm1_pos, hqm_gt, hq3m_lt⟩ := thm5_part1_arith hq hm
  have hdef := thm5_defect (q := Fintype.card F) (by omega) hm
  obtain ⟨hcnt, hmin, hwd⟩ := stats_five_swap (thm5_wd_of_subspaces hm hiSup hdim0 hdim1 hdim2)
    (Nat.mul_pos (by omega) (by omega)) (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
    (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
    (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
    (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
    (Nat.mul_pos (pow_pos (by omega) 2) (by omega))
    (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega))
    (pow_pos (by omega) 2) (by omega) (Nat.mul_pos (by decide) (by omega))
  have hopt : 3 ≤ m → IsOptimalCodeParams F (Fintype.card F ^ (3 * m + 1) - 2 * Fintype.card F ^ m -
      Fintype.card F ^ (m + 1) + 2) (3 * m + 1) ((Fintype.card F - 1) *
        (Fintype.card F ^ (3 * m) - 2 * Fintype.card F ^ (m - 1) - Fintype.card F ^ m)) :=
    fun hm3 ↦ by
      have hdvd : Fintype.card F ^ (m - 1) ∣ (Fintype.card F - 1) *
          (Fintype.card F ^ (3 * m) - 2 * Fintype.card F ^ (m - 1) - Fintype.card F ^ m) :=
        dvd_mul_of_dvd_right (Nat.dvd_sub (Nat.dvd_sub (pow_dvd_pow _ (by omega))
          (dvd_mul_of_dvd_right dvd_rfl _)) (pow_dvd_pow _ (by omega))) _
      exact isOptimalCodeParams_of_griesmerDefect_lt_of_pow_dvd hm (by omega : m ≤ 3 * m + 1)
        hdvd hpar (by rw [hdef]; omega)
  exact ⟨S, hiSup, hdim0, hdim1, hdim2, hcard, hfin, hmin, hpar, hdef, hopt, hcnt, hwd⟩

/-- **Theorem 5(2)**: for `q = 2` and `1 ≤ m`, constructs an optimal four-weight
`[2^(3m+1) - 2^(m+2) + 2, 3m + 1, 2^(3m) - 2^(m+1)]_2` code of Griesmer defect `2` with
exact four-weight distribution. -/
theorem theorem_five_part2 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hq : Fintype.card F = 2) (hm : 1 ≤ m) :
    ∃ S : Fin 3 → Submodule F (Fin (3 * m + 1) → F),
      iSupIndep S ∧ Module.finrank F (S 0) = m ∧ Module.finrank F (S 1) = m ∧
        Module.finrank F (S 2) = m + 1 ∧
      Fintype.card (SubspaceComplementCoord S) = 2 ^ (3 * m + 1) - 2 ^ (m + 2) + 2 ∧
      Module.finrank F (subspaceComplementCode S) = 3 * m + 1 ∧
      (subspaceComplementCode S : Set (SubspaceComplementCoord S → F)).hammingMinDist =
        2 ^ (3 * m) - 2 ^ (m + 1) ∧
      IsOptimalCodeParams F (2 ^ (3 * m + 1) - 2 ^ (m + 2) + 2) (3 * m + 1)
        (2 ^ (3 * m) - 2 ^ (m + 1)) ∧ griesmerDefect 2 (3 * m + 1) (2 ^ (3 * m) - 2 ^ (m + 1))
        (2 ^ (3 * m + 1) - 2 ^ (m + 2) + 2) = 2 ∧
      nonzeroWeightCount (subspaceComplementCode S) = 4 ∧ ∀ w : ℕ, (subspaceComplementCode S :
          Set (SubspaceComplementCoord S → F)).weightDistribution w = if w = 0 then 1
        else if w = 2 ^ (3 * m) - 2 ^ (m + 1) then (2 ^ m - 1) ^ 2 * (2 ^ (m + 1) - 1)
        else if w = 2 ^ (3 * m) - 2 ^ m - 2 ^ (m - 1) then 2 * (2 ^ m - 1) * (2 ^ (m + 1) - 1)
        else if w = 2 ^ (3 * m) - 2 ^ m then 2 ^ (2 * m)
        else if w = 2 ^ (3 * m) - 2 ^ (m - 1) then 2 * (2 ^ m - 1) else 0 := by
  obtain ⟨S, hiSup, hdim0, hdim1, hdim2, hcard, hfin, hpar⟩ := thm5_base (F := F) hm
  have hm_pow : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
  have hm1_pow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
  have hm2_pow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ']
  rw [show Fintype.card F ^ (3 * m + 1) - 2 * Fintype.card F ^ m - Fintype.card F ^ (m + 1) + 2 =
      2 ^ (3 * m + 1) - 2 ^ (m + 2) + 2 by rw [hq]; omega] at hcard hpar
  rw [show (Fintype.card F - 1) * (Fintype.card F ^ (3 * m) - 2 * Fintype.card F ^ (m - 1) -
      Fintype.card F ^ m) = 2 ^ (3 * m) - 2 ^ (m + 1) by
      rw [hq, show (2 : ℕ) - 1 = 1 from rfl, one_mul]; omega] at hpar
  have hdef : griesmerDefect 2 (3 * m + 1) (2 ^ (3 * m) - 2 ^ (m + 1))
      (2 ^ (3 * m + 1) - 2 ^ (m + 2) + 2) = 2 := by
    have hd := thm5_defect (q := 2) (by decide) hm
    rwa [show (2 - 1) * (2 ^ (3 * m) - 2 * 2 ^ (m - 1) - 2 ^ m) =
        2 ^ (3 * m) - 2 ^ (m + 1) by omega,
      show 2 ^ (3 * m + 1) - 2 * 2 ^ m - 2 ^ (m + 1) + 2 =
        2 ^ (3 * m + 1) - 2 ^ (m + 2) + 2 by omega] at hd
  have hdvd : Fintype.card F ^ ((m + 2) - 1) ∣ 2 ^ (3 * m) - 2 ^ (m + 1) := by
    rw [hq, show (m + 2) - 1 = m + 1 by omega]; exact Nat.dvd_sub (pow_dvd_pow 2 (by omega)) dvd_rfl
  have hopt : IsOptimalCodeParams F (2 ^ (3 * m + 1) - 2 ^ (m + 2) + 2) (3 * m + 1)
      (2 ^ (3 * m) - 2 ^ (m + 1)) :=
    isOptimalCodeParams_of_griesmerDefect_lt_of_pow_dvd (by omega : 1 ≤ m + 2)
      (by omega : m + 2 ≤ 3 * m + 1) hdvd hpar (by rw [hq, hdef]; omega)
  have hm1_pos := Nat.one_le_pow (m - 1) 2 (by omega)
  have h3m_ge := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : m + 1 < 3 * m)
  have hsum_3m : 2 ^ m + 2 ^ (m - 1) < 2 ^ (3 * m) :=
    (by omega : 2 ^ m + 2 ^ (m - 1) < 2 ^ (m + 1)).trans h3m_ge
  have hmid_cnt : (2 ^ m - 1) ^ 2 + (2 ^ (m + 1) - 1) = 2 ^ (2 * m) := by
    zify [Nat.one_le_pow m 2 (by omega), Nat.one_le_pow (m + 1) 2 (by omega)]
    have hpow2 : ((2 : ℤ) ^ m) ^ 2 = 2 ^ (2 * m) := by
      exact_mod_cast (by rw [← pow_mul, mul_comm m 2] : (2 ^ m) ^ 2 = 2 ^ (2 * m))
    rw [show (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m from by exact_mod_cast hm1_pow]; linarith
  have h2m := Nat.le_self_pow (by omega : m ≠ 0) 2
  have h2m1 := Nat.le_self_pow (by omega : m + 1 ≠ 0) 2
  have hsum : ∀ w ≠ 0, (subspaceComplementCode S :
      Set (SubspaceComplementCoord S → F)).weightDistribution w =
        (if w = 2 ^ (3 * m) - 2 ^ (m + 1) then (2 ^ m - 1) ^ 2 * (2 ^ (m + 1) - 1) else 0) +
        (if w = 2 ^ (3 * m) - 2 ^ m - 2 ^ (m - 1) then 2 * (2 ^ m - 1) * (2 ^ (m + 1) - 1) else 0) +
        (if w = 2 ^ (3 * m) - 2 ^ m then 2 ^ (2 * m) else 0) +
        (if w = 2 ^ (3 * m) - 2 ^ (m - 1) then 2 * (2 ^ m - 1) else 0) := fun w hw0 ↦ by
    rw [thm5_wd_of_subspaces hm hiSup hdim0 hdim1 hdim2 w hw0]
    simp only [hq, show (2 : ℕ) - 1 = 1 from rfl, one_mul]
    rw [show 2 ^ (3 * m) - 2 * 2 ^ (m - 1) - 2 ^ m = 2 ^ (3 * m) - 2 ^ (m + 1) by omega,
      show 2 ^ (3 * m) - 2 ^ (m - 1) - 2 ^ m = 2 ^ (3 * m) - 2 ^ m - 2 ^ (m - 1) by omega,
      show 2 ^ (3 * m) - 2 * 2 ^ (m - 1) = 2 ^ (3 * m) - 2 ^ m by omega]
    have hc2 : (if w = 2 ^ (3 * m) - 2 ^ m then (2 ^ m - 1) ^ 2 else 0) +
        (if w = 2 ^ (3 * m) - 2 ^ m then 2 ^ (m + 1) - 1 else 0) =
        if w = 2 ^ (3 * m) - 2 ^ m then 2 ^ (2 * m) else 0 := by
      by_cases h : w = 2 ^ (3 * m) - 2 ^ m <;> simp [h, hmid_cnt]
    rw [add_assoc _ (if w = 2 ^ (3 * m) - 2 ^ m then (2 ^ m - 1) ^ 2 else 0), hc2]
  obtain ⟨hcnt, hmin, hwd⟩ := stats_four hsum (Nat.sub_pos_of_lt h3m_ge) (by omega) (by omega)
    (by omega) (Nat.mul_pos (pow_pos (by omega) 2) (by omega))
    (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega))
    (Nat.pow_pos (by omega)) (Nat.mul_pos (by decide) (by omega))
  exact ⟨S, hiSup, hdim0, hdim1, hdim2, hcard, hfin, hmin, hopt, hdef, hcnt, hwd⟩

/-- **Example 8**: `q = 2, m = 2` yields an optimal binary four-weight `[114, 7, 56]_2` code of
Griesmer defect `2` with corrected weights `A_56 = 63`, `A_58 = 42`, `A_60 = 16`, and `A_62 = 6`. -/
theorem example_eight : ∃ S : Fin 3 → Submodule (ZMod 2) (Fin 7 → ZMod 2),
      iSupIndep S ∧ Module.finrank (ZMod 2) (S 0) = 2 ∧ Module.finrank (ZMod 2) (S 1) = 2 ∧
        Module.finrank (ZMod 2) (S 2) = 3 ∧ Fintype.card (SubspaceComplementCoord S) = 114 ∧
      Module.finrank (ZMod 2) (subspaceComplementCode S) = 7 ∧
      (subspaceComplementCode S : Set (SubspaceComplementCoord S → ZMod 2)).hammingMinDist = 56 ∧
      IsOptimalCodeParams (ZMod 2) 114 7 56 ∧ griesmerDefect 2 7 56 114 = 2 ∧
      nonzeroWeightCount (subspaceComplementCode S) = 4 ∧ ∀ w : ℕ, (subspaceComplementCode S :
          Set (SubspaceComplementCoord S → ZMod 2)).weightDistribution w =
        if w = 0 then 1 else if w = 56 then 63 else if w = 58 then 42
        else if w = 60 then 16 else if w = 62 then 6 else 0 := by
  obtain ⟨S, hiSup, hdim0, hdim1, hdim2, hcard, hfin, hmin, hopt, hdef, hcnt, hwd⟩ :=
    theorem_five_part2 (F := ZMod 2) (m := 2) (by decide) (by decide)
  rw [show 2 ^ (3 * 2 + 1) - 2 ^ (2 + 2) + 2 = 114 by norm_num] at hcard hopt hdef
  rw [show 2 ^ (3 * 2) - 2 ^ (2 + 1) = 56 by norm_num] at hmin hopt hdef
  refine ⟨S, hiSup, hdim0, hdim1, hdim2, hcard, hfin, hmin, hopt, hdef, hcnt, fun w ↦ ?_⟩
  have hw := hwd w; norm_num at hw; exact hw
end TheoremFive
end Papers.arxiv_2406_10825
