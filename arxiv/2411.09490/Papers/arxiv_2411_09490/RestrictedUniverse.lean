module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjiang Wu, Lihua Feng, Yongtao Li,
   "Proof of Frankl's conjecture on cross-intersecting families", arXiv:2411.09490,
   https://arxiv.org/abs/2411.09490, DOI: https://doi.org/10.1016/j.jcta.2025.106062. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.FranklCrossIntersecting

/-!
# Restricted-Universe Cross-Intersecting Families and Frankl's Clique Conjecture

This module formalizes the restricted-universe `t`-intersecting cross-intersecting sum theorem and
the complete proof of Frankl's conjecture on `(t + 1)`-intersecting cross-intersecting uniform
families containing an initial-segment clique from Yongjiang Wu, Lihua Feng, and Yongtao Li,
*Proof of Frankl's conjecture on cross-intersecting families*
(`main.tex`, Sections 1–3):

1. **Restricted-universe uniform family (`Papers.arxiv_2411_09490.restrictedCrossFamily`)**:
   for `M : Finset α`, `restrictedCrossFamily M k r` consists of all `k`-element subsets `B` of `α`
   satisfying `r ≤ #(B ∩ M)`. We establish its membership, monotonicity, trace-projection formulas
   on `Fin (n + 1)`, coordinate-shift invariance over `finInitialSegment n m`, exact Vandermonde
   complement-sum cardinality identity, and an explicit equivalence bridge mapping any
   `M : Finset α` onto `finInitialSegment (Fintype.card α) #M`.
2. **Restricted-universe `t`-intersecting cross-intersecting sum theorem**:
   for `s + 1 ≤ k`, `2 * k + t ≤ n`, and `k + t + s < m`, any cross-intersecting pair of families
   `ℱ ⊆ restrictedCrossFamily (finInitialSegment n m) (k + t) (t + s + 1)` and
   `𝒢 ⊆ restrictedCrossFamily (finInitialSegment n m) k (s + 1)` with `ℱ` `t`-intersecting satisfies
   `#ℱ + #𝒢 ≤ n.choose k - ∑ i ∈ range (s + 1), m.choose i * (n - m).choose (k - i)`, together with
   its general version over any finite type `α` and subset `M : Finset α` with `k + t + s < #M`.
3. **Prefix-intersection lower bounds, Frankl's clique conjecture, and the `s = 0` corollary**:
   if `#M = k + t + s`, `M.powersetCard (k + t) ⊆ ℱ`, `ℱ` is `(t + 1)`-intersecting, and `ℱ, 𝒢` are
   cross-intersecting, then every `F ∈ ℱ` satisfies `t + s + 1 ≤ #(F ∩ M)` and every `G ∈ 𝒢`
   satisfies `s + 1 ≤ #(G ∩ M)`. Combined with simultaneous left-compression and the restricted
   universe sum theorem on last-coordinate traces, this yields Frankl's conjecture on `Fin n`, on
   general `[Fintype α] [DecidableEq α]`, and in `[DecidableEq α]`-free `Set α` form, as well as
   Frankl's nonempty `(t + 1)`-intersecting sum bound `#ℱ + #𝒢 ≤ (Fintype.card α).choose k -
   (Fintype.card α - k - t).choose k + 1` via `s = 0`.
4. **Extremal attainment and `[Nontrivial]` sharpness witnesses**:
   exact attainment by `ℱ₀ = M.powersetCard (k + t)` and `𝒢₀ = restrictedCrossFamily M k (s + 1)`
   for all valid parameters, concrete `[Nontrivial]` membership/non-membership witnesses for
   `restrictedCrossFamily` on `Fin 5`, and a `[Nontrivial]` counterexample on `Fin 6` showing that
   the `s = 1` bound fails when the clique containment hypothesis is omitted.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2411_09490`:

- `restrictedCrossFamily`, `restrictedCrossFamily_def`, `mem_restrictedCrossFamily`,
  `restrictedCrossFamily_zero`, `sized_restrictedCrossFamily`,
  `restrictedCrossFamily_subset_powersetCard_univ`, `restrictedCrossFamily_mono_left`,
  `restrictedCrossFamily_anti_right`, `restrictedCrossFamily_self_eq_powersetCard`,
  `restrictedCrossFamily_univ_of_le`,
  `coordShift_subset_restrictedCrossFamily_finInitialSegment`,
  `finTraceNotMemLast_restrictedCrossFamily`, `finTraceMemLast_restrictedCrossFamily`,
  `card_restrictedCrossFamily_finInitialSegment_succ`: restricted-universe family API,
  coordinate-shift invariance, and last-coordinate trace identities.
- `card_restrictedCrossFamily_add_sum_eq`, `sum_choose_mul_choose_compl_le`,
  `card_restrictedCrossFamily_succ`, `card_restrictedCrossFamily_finInitialSegment`,
  `card_restrictedCrossFamily_finInitialSegment_eq_choose`: Vandermonde complement-sum
  cardinality identities for `restrictedCrossFamily`.
- `exists_equiv_fin_map_eq_finInitialSegment`, `sized_map_finsetCongr_iff`,
  `isTIntersecting_map_finsetCongr_iff`, `intersecting_map_finsetCongr_iff`,
  `crossIntersecting_map_finsetCongr_iff`, `powersetCard_map_eq_map_finsetCongr`,
  `powersetCard_subset_map_finsetCongr_iff`, `map_finsetCongr_restrictedCrossFamily`,
  `map_finsetCongr_subset_restrictedCrossFamily_iff`: initial-segment bijection bridge and
  equivalence-transfer lemmas.
- `card_add_card_le_choose_of_powersetCard_subset_crossIntersecting`,
  `card_add_card_le_choose_of_powersetCard_subset_isTIntersecting`,
  `card_add_card_le_restrictedCrossFamily_of_isTIntersecting_fin`,
  `card_add_card_le_choose_sub_sum_of_isTIntersecting_fin`,
  `card_add_card_le_choose_sub_sum_of_isTIntersecting`: restricted-universe `t`-intersecting
  cross-intersecting sum bounds.
- `le_card_inter_of_isTIntersecting_succ_powersetCard_subset`,
  `le_card_inter_of_crossIntersecting_powersetCard_subset`,
  `le_card_inter_finInitialSegment_of_powersetCard_subset`: clique-forced intersection lower
  bounds.
- `card_add_card_le_of_isTIntersecting_succ_powersetCard_subset_fin`,
  `card_add_card_le_of_isTIntersecting_succ_powersetCard_subset`,
  `card_add_card_le_of_isTIntersecting_succ_powersetCard_subset_coe`: resolution of Frankl's
  conjecture on cross-intersecting families with an initial-segment clique.
- `card_add_card_le_choose_sub_add_one_of_isTIntersecting_succ`,
  `card_add_card_le_choose_sub_add_one_of_isTIntersecting_succ_fin`: Frankl's nonempty
  `(t + 1)`-intersecting cross-intersecting sum bound (`s = 0`).
- `extremal_powersetCard_restrictedCrossFamily`,
  `extremal_powersetCard_restrictedCrossFamily_fin`,
  `exists_isTIntersecting_succ_powersetCard_subset_eq`,
  `exists_mem_and_notMem_restrictedCrossFamily_fin_five`,
  `exists_counterexample_without_powersetCard_subset_fin_six`: extremal attainment and
  `[Nontrivial]` sharpness witnesses.

## Source correspondence

From `main.tex` (`arXiv:2411.09490`):

- `\label{F16}` (Part (i)): imported from `PaperLib` as
  `Finset.card_add_card_le_choose_of_sized_isTIntersecting_crossIntersecting_fin`,
  `Finset.card_add_card_le_choose_of_sized_isTIntersecting_crossIntersecting`, and
  `Finset.card_add_card_le_choose_of_sized_isTIntersecting_of_crossIntersecting_coe`.
- `\label{F16}` (Part (ii)):
  `Papers.arxiv_2411_09490.card_add_card_le_choose_sub_add_one_of_isTIntersecting_succ`,
  `Papers.arxiv_2411_09490.card_add_card_le_choose_sub_add_one_of_isTIntersecting_succ_fin`.
- `\label{co1}` (and Proof in `\label{se3}`, lines 333–385):
  `Papers.arxiv_2411_09490.card_add_card_le_of_isTIntersecting_succ_powersetCard_subset_fin`,
  `Papers.arxiv_2411_09490.card_add_card_le_of_isTIntersecting_succ_powersetCard_subset`,
  `Papers.arxiv_2411_09490.card_add_card_le_of_isTIntersecting_succ_powersetCard_subset_coe`.
- Extremal families `(ℱ₀, 𝒢₀)` (lines 165–167):
  `Papers.arxiv_2411_09490.restrictedCrossFamily`,
  `Papers.arxiv_2411_09490.extremal_powersetCard_restrictedCrossFamily`,
  `Papers.arxiv_2411_09490.extremal_powersetCard_restrictedCrossFamily_fin`,
  `Papers.arxiv_2411_09490.exists_isTIntersecting_succ_powersetCard_subset_eq`.
- `\label{S3}`: imported from `PaperLib` as `Set.CrossIntersecting.coordShift` and
  `Set.IsTIntersecting.coordShift`.
- `\label{S4}`: imported from `PaperLib` as
  `Finset.crossIntersecting_finTraceMemLast_of_isLeftCompressed`,
  `Finset.isTIntersecting_finTraceMemLast_of_isLeftCompressed`, and
  `Finset.isTIntersecting_finTraceMemLast_of_sized_add`.
- `\label{main2}`:
  `Papers.arxiv_2411_09490.card_add_card_le_restrictedCrossFamily_of_isTIntersecting_fin`,
  `Papers.arxiv_2411_09490.card_add_card_le_choose_sub_sum_of_isTIntersecting_fin`,
  `Papers.arxiv_2411_09490.card_add_card_le_choose_sub_sum_of_isTIntersecting`.
- `\label{le1}`:
  `Papers.arxiv_2411_09490.le_card_inter_of_isTIntersecting_succ_powersetCard_subset`,
  `Papers.arxiv_2411_09490.le_card_inter_of_crossIntersecting_powersetCard_subset`,
  `Papers.arxiv_2411_09490.le_card_inter_finInitialSegment_of_powersetCard_subset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_09490

open Finset

/-! ### 1. Restricted-universe family `restrictedCrossFamily` and equivalence bridge -/

section RestrictedCrossFamily

/-- The `k`-uniform restricted-universe family of subsets `B : Finset α` satisfying `#B = k` and
`r ≤ #(B ∩ M)`. -/
def restrictedCrossFamily {α : Type*} [Fintype α] [DecidableEq α] (M : Finset α) (k r : ℕ) :
    Finset (Finset α) :=
  ((univ : Finset α).powersetCard k).filter fun B ↦ r ≤ #(B ∩ M)

/-- Definitional unfolding of `restrictedCrossFamily`. -/
theorem restrictedCrossFamily_def {α : Type*} [Fintype α] [DecidableEq α] (M : Finset α)
    (k r : ℕ) :
    restrictedCrossFamily M k r =
      ((univ : Finset α).powersetCard k).filter fun B ↦ r ≤ #(B ∩ M) := by rfl

@[simp, grind =] theorem mem_restrictedCrossFamily {α : Type*} [Fintype α] [DecidableEq α]
    {M B : Finset α} {k r : ℕ} :
    B ∈ restrictedCrossFamily M k r ↔ #B = k ∧ r ≤ #(B ∩ M) := by
  simp [restrictedCrossFamily_def, subset_univ]

@[simp] theorem restrictedCrossFamily_zero {α : Type*} [Fintype α] [DecidableEq α]
    (M : Finset α) (k : ℕ) :
    restrictedCrossFamily M k 0 = (univ : Finset α).powersetCard k := by ext B; simp [subset_univ]

/-- Every `restrictedCrossFamily M k r` is `k`-uniform (`Set.Sized k`). -/
theorem sized_restrictedCrossFamily {α : Type*} [Fintype α] [DecidableEq α] (M : Finset α)
    (k r : ℕ) : (restrictedCrossFamily M k r : Set (Finset α)).Sized k :=
  fun _B hB ↦ (mem_restrictedCrossFamily.mp hB).1

/-- `restrictedCrossFamily M k r` is contained in `(univ : Finset α).powersetCard k`. -/
theorem restrictedCrossFamily_subset_powersetCard_univ {α : Type*} [Fintype α] [DecidableEq α]
    (M : Finset α) (k r : ℕ) :
    restrictedCrossFamily M k r ⊆ (univ : Finset α).powersetCard k := filter_subset _ _

/-- Covariant monotonicity of `restrictedCrossFamily` in the restricting set `M`. -/
theorem restrictedCrossFamily_mono_left {α : Type*} [Fintype α] [DecidableEq α]
    {M₁ M₂ : Finset α} (h : M₁ ⊆ M₂) (k r : ℕ) :
    restrictedCrossFamily M₁ k r ⊆ restrictedCrossFamily M₂ k r := fun _B hB ↦
  let ⟨hk, hr⟩ := mem_restrictedCrossFamily.mp hB
  mem_restrictedCrossFamily.mpr ⟨hk, hr.trans (card_le_card (inter_subset_inter_left h))⟩

/-- Antitonicity of `restrictedCrossFamily` in the intersection threshold `r`. -/
theorem restrictedCrossFamily_anti_right {α : Type*} [Fintype α] [DecidableEq α]
    {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (M : Finset α) (k : ℕ) :
    restrictedCrossFamily M k r₂ ⊆ restrictedCrossFamily M k r₁ := fun _B hB ↦
  let ⟨hk, hr⟩ := mem_restrictedCrossFamily.mp hB
  mem_restrictedCrossFamily.mpr ⟨hk, h.trans hr⟩

@[simp] theorem restrictedCrossFamily_self_eq_powersetCard {α : Type*} [Fintype α] [DecidableEq α]
    (M : Finset α) (r : ℕ) : restrictedCrossFamily M r r = M.powersetCard r := by
  ext B; simp only [mem_restrictedCrossFamily, mem_powersetCard]
  refine ⟨fun ⟨hBr, hr⟩ ↦ ⟨?_, hBr⟩, fun ⟨hBM, hBr⟩ ↦ ⟨hBr, by rw [inter_eq_left.mpr hBM, hBr]⟩⟩
  exact (eq_of_subset_of_card_le inter_subset_left (hBr ▸ hr)) ▸ inter_subset_right

@[simp] theorem restrictedCrossFamily_univ_of_le {α : Type*} [Fintype α] [DecidableEq α]
    {k r : ℕ} (hrk : r ≤ k) :
    restrictedCrossFamily (univ : Finset α) k r = (univ : Finset α).powersetCard k := by
  ext B; simp only [mem_restrictedCrossFamily, mem_powersetCard, subset_univ, true_and, inter_univ]
  exact ⟨fun h ↦ h.1, fun hk ↦ ⟨hk, hk ▸ hrk⟩⟩

/-- Elementary left-shifting (`i < j` in `Fin n`) preserves containment in
`restrictedCrossFamily (finInitialSegment n m) k r`. -/
theorem coordShift_subset_restrictedCrossFamily_finInitialSegment {n m k r : ℕ} {i j : Fin n}
    (hij : i < j) {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ ⊆ restrictedCrossFamily (finInitialSegment n m) k r) :
    coordShift i j ℱ ⊆ restrictedCrossFamily (finInitialSegment n m) k r := by
  have hsz : (ℱ : Set (Finset (Fin n))).Sized k :=
    fun A hA ↦ (mem_restrictedCrossFamily.mp (hℱ hA)).1
  have hinter : ∀ A ∈ ℱ, r ≤ #(A ∩ finInitialSegment n m) :=
    fun A hA ↦ (mem_restrictedCrossFamily.mp (hℱ hA)).2
  exact fun A hA ↦ mem_restrictedCrossFamily.mpr
    ⟨hsz.coordShift hA, le_card_inter_finInitialSegment_of_mem_coordShift hij hinter A hA⟩

@[simp] theorem finTraceNotMemLast_restrictedCrossFamily {n m k r : ℕ} (hm : m ≤ n) :
    finTraceNotMemLast (restrictedCrossFamily (finInitialSegment (n + 1) m) k r) =
      restrictedCrossFamily (finInitialSegment n m) k r := by
  ext B
  rw [mem_finTraceNotMemLast, mem_restrictedCrossFamily, mem_restrictedCrossFamily, card_map,
    ← map_castSuccEmb_finInitialSegment hm, ← map_inter, card_map]

@[simp] theorem finTraceMemLast_restrictedCrossFamily {n m k r : ℕ} (hm : m ≤ n) (hk : 1 ≤ k) :
    finTraceMemLast (restrictedCrossFamily (finInitialSegment (n + 1) m) k r) =
      restrictedCrossFamily (finInitialSegment n m) (k - 1) r := by
  ext B
  have hlast_not : Fin.last n ∉ finInitialSegment (n + 1) m := by
    rw [mem_finInitialSegment, Fin.val_last]; omega
  rw [mem_finTraceMemLast, mem_restrictedCrossFamily, mem_restrictedCrossFamily,
    card_insert_of_notMem (by simp : Fin.last n ∉ B.map Fin.castSuccEmb), card_map,
    insert_inter_of_notMem hlast_not, ← map_castSuccEmb_finInitialSegment hm, ← map_inter,
    card_map]
  exact and_congr_left' (by omega)

/-- Last-coordinate cardinality recurrence for
`restrictedCrossFamily (finInitialSegment (n + 1) m) k r` when `m ≤ n` and `1 ≤ k`. -/
theorem card_restrictedCrossFamily_finInitialSegment_succ {n m k r : ℕ} (hm : m ≤ n) (hk : 1 ≤ k) :
    #(restrictedCrossFamily (finInitialSegment (n + 1) m) k r) =
      #(restrictedCrossFamily (finInitialSegment n m) k r) +
        #(restrictedCrossFamily (finInitialSegment n m) (k - 1) r) := by
  have h := card_eq_card_finTraceNotMemLast_add_card_finTraceMemLast
    (restrictedCrossFamily (finInitialSegment (n + 1) m) k r)
  rwa [finTraceNotMemLast_restrictedCrossFamily hm,
    finTraceMemLast_restrictedCrossFamily hm hk] at h

private lemma card_filter_powersetCard_card_inter_eq {α : Type*} [Fintype α] [DecidableEq α]
    (M : Finset α) {k i : ℕ} (hik : i ≤ k) :
    #(((univ : Finset α).powersetCard k).filter fun B ↦ #(B ∩ M) = i) =
      (#M).choose i * (Fintype.card α - #M).choose (k - i) := by
  have hbij :
      #(((univ : Finset α).powersetCard k).filter fun B ↦ #(B ∩ M) = i) =
        #(M.powersetCard i ×ˢ Mᶜ.powersetCard (k - i)) := by
    have hinterL : ∀ {U V : Finset α}, U ⊆ M → V ⊆ Mᶜ → (U ∪ V) ∩ M = U := fun hU hV ↦ by
      ext x; simp only [mem_inter, mem_union]
      exact ⟨fun ⟨hx, hxM⟩ ↦ hx.elim id fun hx2 ↦ (mem_compl.mp (hV hx2) hxM).elim,
        fun hx1 ↦ ⟨Or.inl hx1, hU hx1⟩⟩
    refine card_nbij' (fun B ↦ (B ∩ M, B ∩ Mᶜ)) (fun p ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro B hB
      obtain ⟨⟨-, hBk⟩, hBi⟩ := by rwa [mem_coe, mem_filter, mem_powersetCard] at hB
      have hd : Disjoint (B ∩ M) (B ∩ Mᶜ) := disjoint_compl_right.inf_left' B |>.inf_right' B
      have hu : (B ∩ M) ∪ (B ∩ Mᶜ) = B := by ext x; simp
      have hsum := card_union_of_disjoint hd
      have hc : #(B ∩ Mᶜ) = k - i := by rw [hu, hBk, hBi] at hsum; omega
      exact mem_coe.mpr (mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hBi⟩,
        mem_powersetCard.mpr ⟨inter_subset_right, hc⟩⟩)
    · intro p hp
      obtain ⟨⟨hU, hUi⟩, ⟨hV, hVk⟩⟩ := by
        rwa [mem_coe, mem_product, mem_powersetCard, mem_powersetCard] at hp
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩)
      · rw [card_union_of_disjoint (disjoint_compl_right.mono hU hV), hUi, hVk]; omega
      · rw [hinterL hU hV, hUi]
    · intro B _; dsimp only; ext x; simp
    · intro p hp
      obtain ⟨⟨hU, -⟩, ⟨hV, -⟩⟩ := by
        rwa [mem_coe, mem_product, mem_powersetCard, mem_powersetCard] at hp
      dsimp only; ext1
      · exact hinterL hU hV
      · ext x; simp only [mem_inter, mem_union]
        exact ⟨fun ⟨hx, hxMc⟩ ↦ hx.elim (fun hx1 ↦ (mem_compl.mp hxMc (hU hx1)).elim) id,
          fun hx2 ↦ ⟨Or.inr hx2, hV hx2⟩⟩
  rw [hbij, card_product, card_powersetCard, card_powersetCard, card_compl]

/-- Exact complement-sum partition of `(univ : Finset α).powersetCard k` into
`restrictedCrossFamily M k (s + 1)` and subsets meeting `M` in at most `s` elements. -/
theorem card_restrictedCrossFamily_add_sum_eq {α : Type*} [Fintype α] [DecidableEq α]
    (M : Finset α) {k s : ℕ} (hsk : s < k) :
    #(restrictedCrossFamily M k (s + 1)) +
        ∑ i ∈ range (s + 1), (#M).choose i * (Fintype.card α - #M).choose (k - i) =
      (Fintype.card α).choose k := by
  have hpart := card_filter_add_card_filter_not (s := (univ : Finset α).powersetCard k)
    (fun B ↦ s + 1 ≤ #(B ∩ M))
  rw [← restrictedCrossFamily_def, card_powersetCard, card_univ] at hpart
  have hbi : (((univ : Finset α).powersetCard k).filter fun B ↦ ¬ s + 1 ≤ #(B ∩ M)) =
      (range (s + 1)).biUnion
        fun i ↦ ((univ : Finset α).powersetCard k).filter fun B ↦ #(B ∩ M) = i := by
    ext B; simp only [mem_filter, mem_biUnion, mem_range, not_le]
    exact ⟨fun ⟨hB, hlt⟩ ↦ ⟨#(B ∩ M), hlt, hB, rfl⟩, fun ⟨i, hi, hB, hBi⟩ ↦ ⟨hB, hBi ▸ hi⟩⟩
  have hdisj : ((range (s + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun i ↦ ((univ : Finset α).powersetCard k).filter fun B ↦ #(B ∩ M) = i) :=
    fun _ _ _ _ hij ↦ disjoint_left.mpr fun _ hBi hBj ↦
      hij ((mem_filter.mp hBi).2.symm.trans (mem_filter.mp hBj).2)
  rw [hbi, card_biUnion hdisj] at hpart; rw [← hpart]; congr 1
  refine sum_congr rfl fun i hi ↦ (card_filter_powersetCard_card_inter_eq M ?_).symm
  have := mem_range.mp hi; omega

/-- Truncated Vandermonde upper bound for a finite subset `M : Finset α` when `s < k`. -/
theorem sum_choose_mul_choose_compl_le {α : Type*} [Fintype α] (M : Finset α)
    {k s : ℕ} (hsk : s < k) :
    ∑ i ∈ range (s + 1), (#M).choose i * (Fintype.card α - #M).choose (k - i) ≤
      (Fintype.card α).choose k := by
  classical
  exact Nat.le.intro (Nat.add_comm _ _ ▸ card_restrictedCrossFamily_add_sum_eq M hsk)

/-- Exact cardinality formula for `restrictedCrossFamily M k (s + 1)` when `s < k`. -/
theorem card_restrictedCrossFamily_succ {α : Type*} [Fintype α] [DecidableEq α] (M : Finset α)
    {k s : ℕ} (hsk : s < k) :
    #(restrictedCrossFamily M k (s + 1)) =
      (Fintype.card α).choose k -
        ∑ i ∈ range (s + 1), (#M).choose i * (Fintype.card α - #M).choose (k - i) :=
  Nat.eq_sub_of_add_eq (card_restrictedCrossFamily_add_sum_eq M hsk)

/-- Exact cardinality formula for `restrictedCrossFamily (finInitialSegment n m) k (s + 1)` when
`s < k`, valid unconditionally for all `m : ℕ` (both `m ≤ n` and `n < m`). -/
theorem card_restrictedCrossFamily_finInitialSegment {n m k s : ℕ} (hsk : s < k) :
    #(restrictedCrossFamily (finInitialSegment n m) k (s + 1)) =
      n.choose k - ∑ i ∈ range (s + 1), m.choose i * (n - m).choose (k - i) := by
  by_cases hmn : m ≤ n
  · simpa [Fintype.card_fin, card_finInitialSegment_of_le hmn] using
      card_restrictedCrossFamily_succ (finInitialSegment n m) hsk
  · have hnm : n ≤ m := by omega
    rw [finInitialSegment_eq_univ hnm, restrictedCrossFamily_univ_of_le hsk,
      card_powersetCard, card_univ, Fintype.card_fin, sum_eq_zero fun i hi ↦ ?_, Nat.sub_zero]
    have hi' := mem_range.mp hi
    rw [Nat.sub_eq_zero_of_le hnm, Nat.choose_eq_zero_of_lt (by omega : 0 < k - i), mul_zero]

/-- When `s < k` and `n - m < k - s`, every `k`-subset of `Fin n` meets `finInitialSegment n m` in
at least `s + 1` elements, so `#(restrictedCrossFamily (finInitialSegment n m) k (s + 1))` equals
`n.choose k`. -/
theorem card_restrictedCrossFamily_finInitialSegment_eq_choose {n m k s : ℕ}
    (hsk : s < k) (hnm : n - m < k - s) :
    #(restrictedCrossFamily (finInitialSegment n m) k (s + 1)) = n.choose k := by
  rw [card_restrictedCrossFamily_finInitialSegment hsk, sum_eq_zero fun i hi ↦ ?_, Nat.sub_zero]
  have hi' := mem_range.mp hi
  rw [Nat.choose_eq_zero_of_lt (by omega : n - m < k - i), mul_zero]

end RestrictedCrossFamily

section InitialSegmentEquivBridge

/-- Mapping a set family along `e.finsetCongr` preserves and reflects `Set.Sized k`. -/
theorem sized_map_finsetCongr_iff {α β : Type*} (e : α ≃ β) {ℱ : Finset (Finset α)} {k : ℕ} :
    ((ℱ.map e.finsetCongr.toEmbedding : Finset (Finset β)) : Set (Finset β)).Sized k ↔
      (ℱ : Set (Finset α)).Sized k := by
  refine ⟨fun h A hA ↦ ?_, fun h B hB ↦ ?_⟩
  · simpa [Equiv.finsetCongr_apply] using h (mem_map_of_mem e.finsetCongr.toEmbedding hA)
  · obtain ⟨A, hA, rfl⟩ := mem_map.mp hB; simpa [Equiv.finsetCongr_apply] using h hA

/-- Mapping a set family along `e.finsetCongr` preserves and reflects `Set.IsTIntersecting t`. -/
theorem isTIntersecting_map_finsetCongr_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {ℱ : Finset (Finset α)} {t : ℕ} :
    ((ℱ.map e.finsetCongr.toEmbedding : Finset (Finset β)) : Set (Finset β)).IsTIntersecting t ↔
      (ℱ : Set (Finset α)).IsTIntersecting t := by
  refine ⟨fun h A hA B hB ↦ ?_, fun h A' hA' B' hB' ↦ ?_⟩
  · simpa [Equiv.finsetCongr_apply, ← map_inter] using
      h (mem_map_of_mem e.finsetCongr.toEmbedding hA) (mem_map_of_mem e.finsetCongr.toEmbedding hB)
  · obtain ⟨A, hA, rfl⟩ := mem_map.mp hA'; obtain ⟨B, hB, rfl⟩ := mem_map.mp hB'
    simpa [Equiv.finsetCongr_apply, ← map_inter] using h hA hB

/-- Mapping a set family along `e.finsetCongr` preserves and reflects `Set.Intersecting`. -/
theorem intersecting_map_finsetCongr_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {ℱ : Finset (Finset α)} :
    ((ℱ.map e.finsetCongr.toEmbedding : Finset (Finset β)) : Set (Finset β)).Intersecting ↔
      (ℱ : Set (Finset α)).Intersecting := by
  rw [← Set.isTIntersecting_one_iff, ← Set.isTIntersecting_one_iff,
    isTIntersecting_map_finsetCongr_iff]

/-- Mapping two families along `e.finsetCongr` preserves and reflects `Set.CrossIntersecting`. -/
theorem crossIntersecting_map_finsetCongr_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {ℱ 𝒢 : Finset (Finset α)} :
    Set.CrossIntersecting ((ℱ.map e.finsetCongr.toEmbedding : Finset (Finset β)) : Set (Finset β))
        ((𝒢.map e.finsetCongr.toEmbedding : Finset (Finset β)) : Set (Finset β)) ↔
      Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α)) := by
  refine ⟨fun h A hA B hB hdisj ↦ h (mem_map_of_mem e.finsetCongr.toEmbedding hA)
    (mem_map_of_mem e.finsetCongr.toEmbedding hB) (by simpa [Equiv.finsetCongr_apply] using hdisj),
    fun h A' hA' B' hB' hdisj ↦ ?_⟩
  obtain ⟨A, hA, rfl⟩ := mem_map.mp hA'; obtain ⟨B, hB, rfl⟩ := mem_map.mp hB'
  simp only [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, disjoint_map] at hdisj
  exact h hA hB hdisj

/-- `powersetCard` commutes with mapping along an equivalence `e : α ≃ β`. -/
theorem powersetCard_map_eq_map_finsetCongr {α β : Type*} (e : α ≃ β) (M : Finset α) (r : ℕ) :
    (M.map e.toEmbedding).powersetCard r = (M.powersetCard r).map e.finsetCongr.toEmbedding := by
  ext B; simp only [mem_powersetCard, mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
  refine ⟨fun ⟨hBM, hBr⟩ ↦ ⟨B.map e.symm.toEmbedding, ⟨fun x hx ↦ ?_, by rw [card_map, hBr]⟩,
    by ext y; simp⟩, ?_⟩
  · obtain ⟨y, hyB, rfl⟩ := mem_map.mp hx; obtain ⟨z, hzM, hzy⟩ := mem_map.mp (hBM hyB)
    simpa [← hzy] using hzM
  · rintro ⟨A, ⟨hAM, hAr⟩, rfl⟩; exact ⟨map_subset_map.mpr hAM, by rw [card_map, hAr]⟩

/-- Clique-containment invariance under `e.finsetCongr`. -/
theorem powersetCard_subset_map_finsetCongr_iff {α β : Type*} (e : α ≃ β) {M : Finset α} {r : ℕ}
    {ℱ : Finset (Finset α)} :
    (M.map e.toEmbedding).powersetCard r ⊆ ℱ.map e.finsetCongr.toEmbedding ↔
      M.powersetCard r ⊆ ℱ := by rw [powersetCard_map_eq_map_finsetCongr, map_subset_map]

/-- `restrictedCrossFamily` commutes with mapping along an equivalence `e : α ≃ β`. -/
theorem map_finsetCongr_restrictedCrossFamily {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (M : Finset α) (k r : ℕ) :
    (restrictedCrossFamily M k r).map e.finsetCongr.toEmbedding =
      restrictedCrossFamily (M.map e.toEmbedding) k r := by
  ext B; simp only [mem_map, mem_restrictedCrossFamily, Equiv.coe_toEmbedding,
    Equiv.finsetCongr_apply]
  refine ⟨by rintro ⟨A, ⟨hAk, hAr⟩, rfl⟩; rw [card_map, ← map_inter, card_map]; exact ⟨hAk, hAr⟩,
    fun ⟨hBk, hBr⟩ ↦ ⟨B.map e.symm.toEmbedding, ⟨by rw [card_map, hBk], ?_⟩, by ext y; simp⟩⟩
  have heq : (B.map e.symm.toEmbedding ∩ M).map e.toEmbedding = B ∩ M.map e.toEmbedding := by
    rw [map_inter]; congr 1; ext y; simp
  rwa [← card_map e.toEmbedding, heq]

/-- Containment in `restrictedCrossFamily` is preserved and reflected under `e.finsetCongr`. -/
theorem map_finsetCongr_subset_restrictedCrossFamily_iff {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) {M : Finset α} {k r : ℕ} {ℱ : Finset (Finset α)} :
    ℱ.map e.finsetCongr.toEmbedding ⊆ restrictedCrossFamily (M.map e.toEmbedding) k r ↔
      ℱ ⊆ restrictedCrossFamily M k r := by
  rw [← map_finsetCongr_restrictedCrossFamily, map_subset_map]

/-- For any finite type `α` and finite subset `M : Finset α`, there exists a bijection
`e : α ≃ Fin (Fintype.card α)` mapping `M` onto `finInitialSegment (Fintype.card α) #M`. -/
theorem exists_equiv_fin_map_eq_finInitialSegment {α : Type*} [Fintype α] (M : Finset α) :
    ∃ e : α ≃ Fin (Fintype.card α),
      M.map e.toEmbedding = finInitialSegment (Fintype.card α) #M := by
  classical
  let splitEquiv : α ≃ M ⊕ (Mᶜ : Finset α) :=
    { toFun := fun x ↦ if hx : x ∈ M then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, mem_compl.mpr hx⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun x ↦ by by_cases hx : x ∈ M <;> simp [hx]
      right_inv := fun
        | Sum.inl ⟨x, hx⟩ => by simp [hx]
        | Sum.inr ⟨x, hx⟩ => by simp [mem_compl.mp hx] }
  let sumFin : Fin #M ⊕ Fin #Mᶜ ≃ Fin (#M + #Mᶜ) :=
    { toFun := Sum.elim (Fin.castAdd #Mᶜ) (Fin.natAdd #M)
      invFun := fun i ↦
        if hi : i.val < #M then Sum.inl ⟨i.val, hi⟩ else Sum.inr ⟨i.val - #M, by omega⟩
      left_inv := fun
        | Sum.inl i => by simp [i.isLt]
        | Sum.inr j => by simp [show ¬ (#M + j.val < #M) by omega]
      right_inv := fun i ↦ by
        by_cases hi : i.val < #M
        · simp [hi]
        · simp only [hi, ↓reduceDIte, Sum.elim_inr, Fin.ext_iff, Fin.val_natAdd]; omega }
  have hsum : #M + #Mᶜ = Fintype.card α := by rw [card_compl, Nat.add_sub_of_le M.card_le_univ]
  let eM : M ≃ Fin #M := Fintype.equivFinOfCardEq (Fintype.card_coe M)
  let eMc : (Mᶜ : Finset α) ≃ Fin #Mᶜ := Fintype.equivFinOfCardEq (Fintype.card_coe Mᶜ)
  let e : α ≃ Fin (Fintype.card α) :=
    ((splitEquiv.trans (eM.sumCongr eMc)).trans sumFin).trans (finCongr hsum)
  have hval : ∀ x : α, (e x).val < #M ↔ x ∈ M := fun x ↦ by
    by_cases hx : x ∈ M <;> dsimp [e, splitEquiv, sumFin]
    · rw [dite_eq_left hx]; exact iff_of_true (eM ⟨x, hx⟩).isLt hx
    · rw [dite_eq_right hx]; exact iff_of_false (Nat.not_lt.mpr (Nat.le_add_right _ _)) hx
  refine ⟨e, ?_⟩
  ext y; simp only [mem_map, Equiv.coe_toEmbedding, mem_finInitialSegment]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (hval x).mpr hx,
    fun hy ↦ ⟨e.symm y, (hval (e.symm y)).mp (by simpa using hy), e.apply_symm_apply y⟩⟩

end InitialSegmentEquivBridge

/-! ### 2. Restricted-universe `t`-intersecting cross-intersecting sum bound -/

section RestrictedUniverseSumBound

private lemma map_subtype_of_subset {α : Type*} [DecidableEq α] {M A : Finset α} (hAM : A ⊆ M) :
    (A.subtype (· ∈ M)).map (Function.Embedding.subtype _) = A := by
  ext x; simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨by rintro ⟨y, -, hy, rfl⟩; exact hy, fun hx ↦ ⟨x, hAM hx, hx, rfl⟩⟩

private lemma injOn_and_sized_subtype {α : Type*} [DecidableEq α] {M : Finset α} {r : ℕ}
    {𝒜 : Finset (Finset α)} (h𝒜 : 𝒜 ⊆ M.powersetCard r) :
    Set.InjOn (fun A : Finset α ↦ A.subtype (· ∈ M)) (𝒜 : Set (Finset α)) ∧
      ((𝒜.image (fun A ↦ A.subtype (· ∈ M)) : Finset (Finset M)) : Set (Finset M)).Sized r := by
  refine ⟨fun A₁ hA₁ A₂ hA₂ heq ↦ ?_, fun A' hA' ↦ ?_⟩
  · dsimp only at heq
    rw [← map_subtype_of_subset (mem_powersetCard.mp (h𝒜 hA₁)).1,
      ← map_subtype_of_subset (mem_powersetCard.mp (h𝒜 hA₂)).1, heq]
  · obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
    rw [← card_map (Function.Embedding.subtype _),
      map_subtype_of_subset (mem_powersetCard.mp (h𝒜 hA)).1, (mem_powersetCard.mp (h𝒜 hA)).2]

private lemma crossIntersecting_image_subtype {α : Type*} [DecidableEq α] {M : Finset α} {k : ℕ}
    {ℱ 𝒢 : Finset (Finset α)} (hℱ : ℱ ⊆ M.powersetCard k)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    Set.CrossIntersecting
      ((ℱ.image (fun A ↦ A.subtype (· ∈ M)) : Finset (Finset M)) : Set (Finset M))
      ((𝒢.image (fun A ↦ A.subtype (· ∈ M)) : Finset (Finset M)) : Set (Finset M)) :=
  fun A' hA' B' hB' hdisj ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'; obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
    refine hcross hA hB (disjoint_left.mpr fun x hxA hxB ↦ ?_)
    have hxM : x ∈ M := (mem_powersetCard.mp (hℱ hA)).1 hxA
    exact disjoint_left.mp hdisj (mem_subtype.mpr hxA : (⟨x, hxM⟩ : M) ∈ _) (mem_subtype.mpr hxB)

/-- Unequal-uniformity cross-intersecting sum bound for subfamilies supported inside a finite
subset `M : Finset α` satisfying `ℓ ≤ k` and `k + ℓ ≤ #M`. -/
theorem card_add_card_le_choose_of_powersetCard_subset_crossIntersecting {α : Type*} [DecidableEq α]
    {M : Finset α} {k ℓ : ℕ} (hℓk : ℓ ≤ k) (hsum : k + ℓ ≤ #M) {ℱ 𝒢 : Finset (Finset α)}
    (hℱ : ℱ ⊆ M.powersetCard k) (h𝒢 : 𝒢 ⊆ M.powersetCard ℓ)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    #ℱ + #𝒢 ≤ (#M).choose k := by
  have hℱs := injOn_and_sized_subtype hℱ; have h𝒢s := injOn_and_sized_subtype h𝒢
  have hbound := card_add_card_le_choose_of_sized_crossIntersecting hℓk
    (by simpa [Fintype.card_coe] using hsum) hℱs.2 h𝒢s.2 (crossIntersecting_image_subtype hℱ hcross)
  rwa [Fintype.card_coe, card_image_of_injOn hℱs.1, card_image_of_injOn h𝒢s.1] at hbound

/-- `t`-intersecting cross-intersecting sum bound for subfamilies supported inside a finite subset
`M : Finset α` satisfying `1 ≤ k` and `2 * k + t ≤ #M`. -/
theorem card_add_card_le_choose_of_powersetCard_subset_isTIntersecting {α : Type*} [DecidableEq α]
    {M : Finset α} {k t : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + t ≤ #M) {ℱ 𝒢 : Finset (Finset α)}
    (hℱ : ℱ ⊆ M.powersetCard (k + t)) (h𝒢 : 𝒢 ⊆ M.powersetCard k)
    (htint : (ℱ : Set (Finset α)).IsTIntersecting t)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    #ℱ + #𝒢 ≤ (#M).choose k := by
  have hℱs := injOn_and_sized_subtype hℱ; have h𝒢s := injOn_and_sized_subtype h𝒢
  have htint' : ((ℱ.image (fun A ↦ A.subtype (· ∈ M)) : Finset (Finset M)) :
      Set (Finset M)).IsTIntersecting t := fun A₁' hA₁' A₂' hA₂' ↦ by
    obtain ⟨A₁, hA₁, rfl⟩ := mem_image.mp hA₁'; obtain ⟨A₂, hA₂, rfl⟩ := mem_image.mp hA₂'
    have hinter : A₁.subtype (· ∈ M) ∩ A₂.subtype (· ∈ M) = (A₁ ∩ A₂).subtype (· ∈ M) := by
      ext x; simp
    have hsub : A₁ ∩ A₂ ⊆ M := inter_subset_left.trans (mem_powersetCard.mp (hℱ hA₁)).1
    rw [hinter, ← card_map (Function.Embedding.subtype _), map_subtype_of_subset hsub]
    exact htint hA₁ hA₂
  have hbound := card_add_card_le_choose_of_sized_isTIntersecting_crossIntersecting hk
    (by simpa [Fintype.card_coe] using h2k) hℱs.2 h𝒢s.2 htint'
    (crossIntersecting_image_subtype hℱ hcross)
  rwa [Fintype.card_coe, card_image_of_injOn hℱs.1, card_image_of_injOn h𝒢s.1] at hbound

/-- Restricted-universe `t`-intersecting cross-intersecting sum bound on `Fin n` in terms of
`#(restrictedCrossFamily (finInitialSegment n m) k (s + 1))`. -/
theorem card_add_card_le_restrictedCrossFamily_of_isTIntersecting_fin :
    ∀ {n m k t s : ℕ}, s + 1 ≤ k → 2 * k + t ≤ n → k + t + s < m →
      ∀ {ℱ 𝒢 : Finset (Finset (Fin n))},
        ℱ ⊆ restrictedCrossFamily (finInitialSegment n m) (k + t) (t + s + 1) →
        𝒢 ⊆ restrictedCrossFamily (finInitialSegment n m) k (s + 1) →
        (ℱ : Set (Finset (Fin n))).IsTIntersecting t →
        Set.CrossIntersecting (ℱ : Set (Finset (Fin n))) (𝒢 : Set (Finset (Fin n))) →
        #ℱ + #𝒢 ≤ #(restrictedCrossFamily (finInitialSegment n m) k (s + 1)) := by
  intro n
  induction n with
  | zero => intro m k t s hsk h2k; omega
  | succ n' ih =>
    intro m k t s hsk h2k hm ℱ 𝒢 hℱ h𝒢 htint hcross
    by_cases hmn : m ≤ n'
    · let P : Finset (Finset (Fin (n' + 1))) → Finset (Finset (Fin (n' + 1))) → Prop := fun 𝒜 ℬ ↦
        𝒜 ⊆ restrictedCrossFamily (finInitialSegment (n' + 1) m) (k + t) (t + s + 1) ∧
        ℬ ⊆ restrictedCrossFamily (finInitialSegment (n' + 1) m) k (s + 1) ∧
        (𝒜 : Set (Finset (Fin (n' + 1)))).IsTIntersecting t ∧
        Set.CrossIntersecting (𝒜 : Set (Finset (Fin (n' + 1)))) (ℬ : Set (Finset (Fin (n' + 1))))
      obtain ⟨ℱ', 𝒢', hlcF, -, hcardF, hcardG, hℱ', h𝒢', htint', hcross'⟩ :=
        exists_pair_isLeftCompressed_of_invariant (P := P) ⟨hℱ, h𝒢, htint, hcross⟩
          fun 𝒜 ℬ i j hij ⟨h1, h2, h3, h4⟩ ↦
            ⟨coordShift_subset_restrictedCrossFamily_finInitialSegment hij h1,
              coordShift_subset_restrictedCrossFamily_finInitialSegment hij h2,
              h3.coordShift hij.ne, h4.coordShift hij.ne⟩
      rw [← hcardF, ← hcardG]
      have hℱ'_sz : (ℱ' : Set (Finset (Fin (n' + 1)))).Sized (k + t) :=
        fun A hA ↦ (mem_restrictedCrossFamily.mp (hℱ' hA)).1
      have h𝒢'_sz : (𝒢' : Set (Finset (Fin (n' + 1)))).Sized k :=
        fun B hB ↦ (mem_restrictedCrossFamily.mp (h𝒢' hB)).1
      rcases eq_or_lt_of_le h2k with hbase | hgt
      · rw [card_restrictedCrossFamily_finInitialSegment_eq_choose hsk (by omega)]
        exact card_add_card_le_choose_of_sized_isTIntersecting_crossIntersecting_fin
          (by omega : 1 ≤ k) h2k hℱ'_sz h𝒢'_sz htint' hcross'
      · rcases eq_or_lt_of_le hsk with hks | hk_gt
        · subst k; rw [restrictedCrossFamily_self_eq_powersetCard, card_powersetCard]
          exact card_add_card_le_choose_of_powersetCard_subset_isTIntersecting (by omega)
            (by rw [card_finInitialSegment_of_le (by omega)]; omega)
            (by simpa [show t + s + 1 = s + 1 + t by omega] using hℱ') (by simpa using h𝒢')
            htint' hcross'
        · have ih0 := ih hsk (by omega : 2 * k + t ≤ n') hm
            (by simpa [finTraceNotMemLast_restrictedCrossFamily hmn] using
              finTraceNotMemLast_mono hℱ')
            (by simpa [finTraceNotMemLast_restrictedCrossFamily hmn] using
              finTraceNotMemLast_mono h𝒢')
            (isTIntersecting_finTraceNotMemLast htint')
            (crossIntersecting_finTraceNotMemLast hcross')
          have hℱ1 : finTraceMemLast ℱ' ⊆
              restrictedCrossFamily (finInitialSegment n' m) ((k - 1) + t) (t + s + 1) := by
            have hm1 := finTraceMemLast_mono hℱ'
            rwa [finTraceMemLast_restrictedCrossFamily hmn (by omega),
              show k + t - 1 = (k - 1) + t by omega] at hm1
          have h𝒢1 : finTraceMemLast 𝒢' ⊆
              restrictedCrossFamily (finInitialSegment n' m) (k - 1) (s + 1) := by
            simpa [finTraceMemLast_restrictedCrossFamily hmn (by omega : 1 ≤ k)] using
              finTraceMemLast_mono h𝒢'
          have ih1 := ih (by omega : s + 1 ≤ k - 1) (by omega : 2 * (k - 1) + t ≤ n')
            (by omega : (k - 1) + t + s < m) hℱ1 h𝒢1
            (isTIntersecting_finTraceMemLast_of_sized_add le_rfl hgt hlcF hℱ'_sz htint')
            (crossIntersecting_finTraceMemLast_of_isLeftCompressed (by omega) hlcF
              hℱ'_sz h𝒢'_sz hcross')
          rw [card_restrictedCrossFamily_finInitialSegment_succ hmn (by omega)]
          exact card_add_card_le_of_finTrace_le ih0 ih1
    · rw [finInitialSegment_eq_univ (by omega), restrictedCrossFamily_univ_of_le hsk,
        card_powersetCard, card_univ, Fintype.card_fin]
      exact card_add_card_le_choose_of_sized_isTIntersecting_crossIntersecting_fin (by omega) h2k
        (fun A hA ↦ (mem_restrictedCrossFamily.mp (hℱ hA)).1)
        (fun B hB ↦ (mem_restrictedCrossFamily.mp (h𝒢 hB)).1) htint hcross

/-- **Restricted-universe `t`-intersecting cross-intersecting sum theorem** on `Fin n`: for
`s + 1 ≤ k`, `2 * k + t ≤ n`, and `k + t + s < m`, if `ℱ` is `(k + t)`-uniform and
`t`-intersecting, `𝒢` is `k`-uniform, `ℱ` and `𝒢` are cross-intersecting, every `A ∈ ℱ` satisfies
`t + s + 1 ≤ #(A ∩ finInitialSegment n m)`, and every `B ∈ 𝒢` satisfies
`s + 1 ≤ #(B ∩ finInitialSegment n m)`, then
`#ℱ + #𝒢 ≤ n.choose k - ∑ i ∈ range (s + 1), m.choose i * (n - m).choose (k - i)`. -/
theorem card_add_card_le_choose_sub_sum_of_isTIntersecting_fin {n m k t s : ℕ}
    (hsk : s + 1 ≤ k) (h2k : 2 * k + t ≤ n) (hm : k + t + s < m)
    {ℱ 𝒢 : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).Sized (k + t))
    (h𝒢 : (𝒢 : Set (Finset (Fin n))).Sized k)
    (hℱI : ∀ A ∈ ℱ, t + s + 1 ≤ #(A ∩ finInitialSegment n m))
    (h𝒢I : ∀ B ∈ 𝒢, s + 1 ≤ #(B ∩ finInitialSegment n m))
    (htint : (ℱ : Set (Finset (Fin n))).IsTIntersecting t)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset (Fin n))) (𝒢 : Set (Finset (Fin n)))) :
    #ℱ + #𝒢 ≤ n.choose k - ∑ i ∈ range (s + 1), m.choose i * (n - m).choose (k - i) := by
  rw [← card_restrictedCrossFamily_finInitialSegment hsk]
  exact card_add_card_le_restrictedCrossFamily_of_isTIntersecting_fin hsk h2k hm
    (fun A hA ↦ mem_restrictedCrossFamily.mpr ⟨hℱ hA, hℱI A hA⟩)
    (fun B hB ↦ mem_restrictedCrossFamily.mpr ⟨h𝒢 hB, h𝒢I B hB⟩) htint hcross

/-- **Restricted-universe `t`-intersecting cross-intersecting sum theorem** on any finite type `α`:
for `s + 1 ≤ k`, `2 * k + t ≤ Fintype.card α`, and `M : Finset α` with `k + t + s < #M`, if `ℱ` is
`(k + t)`-uniform and `t`-intersecting, `𝒢` is `k`-uniform, `ℱ` and `𝒢` are cross-intersecting,
every `A ∈ ℱ` satisfies `t + s + 1 ≤ #(A ∩ M)`, and every `B ∈ 𝒢` satisfies `s + 1 ≤ #(B ∩ M)`,
then `#ℱ + #𝒢 ≤ (Fintype.card α).choose k -
∑ i ∈ range (s + 1), (#M).choose i * (Fintype.card α - #M).choose (k - i)`. -/
theorem card_add_card_le_choose_sub_sum_of_isTIntersecting {α : Type*} [Fintype α] [DecidableEq α]
    {k t s : ℕ} (hsk : s + 1 ≤ k) (h2k : 2 * k + t ≤ Fintype.card α) {M : Finset α}
    (hm : k + t + s < #M) {ℱ 𝒢 : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized (k + t)) (h𝒢 : (𝒢 : Set (Finset α)).Sized k)
    (hℱM : ∀ A ∈ ℱ, t + s + 1 ≤ #(A ∩ M)) (h𝒢M : ∀ B ∈ 𝒢, s + 1 ≤ #(B ∩ M))
    (htint : (ℱ : Set (Finset α)).IsTIntersecting t)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    #ℱ + #𝒢 ≤ (Fintype.card α).choose k -
      ∑ i ∈ range (s + 1), (#M).choose i * (Fintype.card α - #M).choose (k - i) := by
  obtain ⟨e, he⟩ := exists_equiv_fin_map_eq_finInitialSegment M
  have hℱ_sub : ℱ.map e.finsetCongr.toEmbedding ⊆
      restrictedCrossFamily (finInitialSegment (Fintype.card α) #M) (k + t) (t + s + 1) := by
    rw [← he, map_finsetCongr_subset_restrictedCrossFamily_iff]
    exact fun A hA ↦ mem_restrictedCrossFamily.mpr ⟨hℱ hA, hℱM A hA⟩
  have h𝒢_sub : 𝒢.map e.finsetCongr.toEmbedding ⊆
      restrictedCrossFamily (finInitialSegment (Fintype.card α) #M) k (s + 1) := by
    rw [← he, map_finsetCongr_subset_restrictedCrossFamily_iff]
    exact fun B hB ↦ mem_restrictedCrossFamily.mpr ⟨h𝒢 hB, h𝒢M B hB⟩
  have hbound := card_add_card_le_restrictedCrossFamily_of_isTIntersecting_fin hsk h2k hm
    hℱ_sub h𝒢_sub ((isTIntersecting_map_finsetCongr_iff e).mpr htint)
    ((crossIntersecting_map_finsetCongr_iff e).mpr hcross)
  rwa [card_map, card_map, card_restrictedCrossFamily_finInitialSegment hsk] at hbound

end RestrictedUniverseSumBound

/-! ### 3. Prefix-intersection bounds, Frankl's clique conjecture, and the `s = 0` corollary -/

section PrefixIntersectionAndConjecture

/-- If `#M = k + t + s`, `M.powersetCard (k + t) ⊆ ℱ`, and `ℱ` is `(t + 1)`-intersecting, then
every member `F ∈ ℱ` intersects `M` in at least `t + s + 1` elements. -/
theorem le_card_inter_of_isTIntersecting_succ_powersetCard_subset {α : Type*} [DecidableEq α]
    {k t s : ℕ} {M : Finset α} (hM : #M = k + t + s) {ℱ : Finset (Finset α)}
    (hsub : M.powersetCard (k + t) ⊆ ℱ) (htint : (ℱ : Set (Finset α)).IsTIntersecting (t + 1)) :
    ∀ F ∈ ℱ, t + s + 1 ≤ #(F ∩ M) := by
  intro F hF; by_contra! hlt
  obtain ⟨A₀, hA₀M, hA₀card⟩ := exists_subset_card_eq (by omega : k + t ≤ #M)
  have hFA₀ : t + 1 ≤ #(F ∩ M) :=
    (htint hF (hsub (mem_powersetCard.mpr ⟨hA₀M, hA₀card⟩))).trans
      (card_le_card (inter_subset_inter_left hA₀M))
  obtain ⟨T, hTFM, hTcard⟩ := exists_subset_card_eq (by omega : t ≤ #(F ∩ M))
  have hMF_card : k ≤ #(M \ F) := by
    have hdiff : M \ F = M \ (F ∩ M) := by ext x; simp
    rw [hdiff, card_sdiff_of_subset inter_subset_right]; omega
  obtain ⟨K, hKMF, hKcard⟩ := exists_subset_card_eq hMF_card
  have hdisjKT : Disjoint K T :=
    disjoint_left.mpr fun x hxK hxT ↦ (mem_sdiff.mp (hKMF hxK)).2 (mem_inter.mp (hTFM hxT)).1
  have hKT_mem : K ∪ T ∈ ℱ := hsub (mem_powersetCard.mpr
    ⟨union_subset (hKMF.trans sdiff_subset) (hTFM.trans inter_subset_right),
      by rw [card_union_of_disjoint hdisjKT, hKcard, hTcard]⟩)
  have hinterKT : (K ∪ T) ∩ F = T := by
    ext x; simp only [mem_inter, mem_union]
    exact ⟨fun ⟨hxKT, hxF⟩ ↦ hxKT.elim (fun hxK ↦ ((mem_sdiff.mp (hKMF hxK)).2 hxF).elim) id,
      fun hxT ↦ ⟨Or.inr hxT, (mem_inter.mp (hTFM hxT)).1⟩⟩
  have hbad := htint hKT_mem hF; rw [hinterKT, hTcard] at hbad; omega

/-- If `#M = r + s`, `M.powersetCard r ⊆ ℱ`, and `ℱ, 𝒢` are cross-intersecting, then every member
`G ∈ 𝒢` intersects `M` in at least `s + 1` elements. -/
theorem le_card_inter_of_crossIntersecting_powersetCard_subset {α : Type*} [DecidableEq α]
    {r s : ℕ} {M : Finset α} (hM : #M = r + s) {ℱ 𝒢 : Finset (Finset α)}
    (hsub : M.powersetCard r ⊆ ℱ)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    ∀ G ∈ 𝒢, s + 1 ≤ #(G ∩ M) := by
  intro G hG; by_contra! hlt
  have hMG_card : r ≤ #(M \ G) := by
    have hdiff : M \ G = M \ (G ∩ M) := by ext x; simp
    rw [hdiff, card_sdiff_of_subset inter_subset_right]; omega
  obtain ⟨F₁, hF₁MG, hF₁card⟩ := exists_subset_card_eq hMG_card
  exact hcross (hsub (mem_powersetCard.mpr ⟨hF₁MG.trans sdiff_subset, hF₁card⟩)) hG
    (disjoint_left.mpr fun x hxF hxG ↦ (mem_sdiff.mp (hF₁MG hxF)).2 hxG)

/-- Initial-segment intersection lower bounds on `Fin n` when `k + t + s ≤ n`,
`(finInitialSegment n (k + t + s)).powersetCard (k + t) ⊆ ℱ`, `ℱ` is `(t + 1)`-intersecting, and
`ℱ, 𝒢` are cross-intersecting. -/
theorem le_card_inter_finInitialSegment_of_powersetCard_subset {n k t s : ℕ}
    (hkn : k + t + s ≤ n) {ℱ 𝒢 : Finset (Finset (Fin n))}
    (hsub : (finInitialSegment n (k + t + s)).powersetCard (k + t) ⊆ ℱ)
    (htint : (ℱ : Set (Finset (Fin n))).IsTIntersecting (t + 1))
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset (Fin n))) (𝒢 : Set (Finset (Fin n)))) :
    (∀ F ∈ ℱ, t + s + 1 ≤ #(F ∩ finInitialSegment n (k + t + s))) ∧
      (∀ G ∈ 𝒢, s + 1 ≤ #(G ∩ finInitialSegment n (k + t + s))) :=
  have hI : #(finInitialSegment n (k + t + s)) = k + t + s := card_finInitialSegment_of_le hkn
  ⟨le_card_inter_of_isTIntersecting_succ_powersetCard_subset hI hsub htint,
    le_card_inter_of_crossIntersecting_powersetCard_subset hI hsub hcross⟩

/-- **Frankl's clique cross-intersecting conjecture** on `Fin n`: for `s + 1 ≤ k` and
`2 * k + t ≤ n`, if `ℱ` is `(k + t)`-uniform and `(t + 1)`-intersecting, `𝒢` is `k`-uniform, `ℱ`
and `𝒢` are cross-intersecting, and `(finInitialSegment n (k + t + s)).powersetCard (k + t) ⊆ ℱ`,
then `#ℱ + #𝒢 ≤ (k + t + s).choose (k + t) + n.choose k -
∑ i ∈ range (s + 1), (k + t + s).choose i * (n - k - t - s).choose (k - i)`. -/
theorem card_add_card_le_of_isTIntersecting_succ_powersetCard_subset_fin :
    ∀ {n k t s : ℕ}, s + 1 ≤ k → 2 * k + t ≤ n →
      ∀ {ℱ 𝒢 : Finset (Finset (Fin n))},
        (ℱ : Set (Finset (Fin n))).Sized (k + t) → (𝒢 : Set (Finset (Fin n))).Sized k →
        (ℱ : Set (Finset (Fin n))).IsTIntersecting (t + 1) →
        Set.CrossIntersecting (ℱ : Set (Finset (Fin n))) (𝒢 : Set (Finset (Fin n))) →
        (finInitialSegment n (k + t + s)).powersetCard (k + t) ⊆ ℱ →
        #ℱ + #𝒢 ≤ (k + t + s).choose (k + t) + n.choose k -
          ∑ i ∈ range (s + 1), (k + t + s).choose i * (n - k - t - s).choose (k - i) := by
  intro n; induction n with
  | zero => intro k t s hsk h2k; omega
  | succ n' ih =>
    intro k t s hsk h2k ℱ 𝒢 hℱ h𝒢 htint hcross hsub
    have hmn' : k + t + s ≤ n' := by omega
    let Q : Finset (Finset (Fin (n' + 1))) → Finset (Finset (Fin (n' + 1))) → Prop := fun 𝒜 ℬ ↦
      (𝒜 : Set (Finset (Fin (n' + 1)))).Sized (k + t) ∧ (ℬ : Set (Finset (Fin (n' + 1)))).Sized k ∧
      (𝒜 : Set (Finset (Fin (n' + 1)))).IsTIntersecting (t + 1) ∧
      Set.CrossIntersecting (𝒜 : Set (Finset (Fin (n' + 1)))) (ℬ : Set (Finset (Fin (n' + 1)))) ∧
      (finInitialSegment (n' + 1) (k + t + s)).powersetCard (k + t) ⊆ 𝒜
    obtain ⟨ℱ', 𝒢', hlcF, -, hcardF, hcardG, hℱ', h𝒢', htint', hcross', hsub'⟩ :=
      exists_pair_isLeftCompressed_of_invariant (P := Q) ⟨hℱ, h𝒢, htint, hcross, hsub⟩
        fun 𝒜 ℬ i j hij ⟨h1, h2, h3, h4, h5⟩ ↦
          ⟨h1.coordShift, h2.coordShift, h3.coordShift hij.ne, h4.coordShift hij.ne,
            powersetCard_finInitialSegment_subset_coordShift hij h5⟩
    rw [← hcardF, ← hcardG]
    obtain ⟨hℱ'I, h𝒢'I⟩ := le_card_inter_finInitialSegment_of_powersetCard_subset
      (by omega : k + t + s ≤ n' + 1) hsub' htint' hcross'
    have hℱ'R : ℱ' ⊆
        restrictedCrossFamily (finInitialSegment (n' + 1) (k + t + s)) (k + t) (t + s + 1) :=
      fun A hA ↦ mem_restrictedCrossFamily.mpr ⟨hℱ' hA, hℱ'I A hA⟩
    have h𝒢'R : 𝒢' ⊆ restrictedCrossFamily (finInitialSegment (n' + 1) (k + t + s)) k (s + 1) :=
      fun B hB ↦ mem_restrictedCrossFamily.mpr ⟨h𝒢' hB, h𝒢'I B hB⟩
    have hcard_R : ∀ {d : ℕ}, k + t + s ≤ d →
        #(restrictedCrossFamily (finInitialSegment d (k + t + s)) k (s + 1)) +
          ∑ i ∈ range (s + 1), (k + t + s).choose i * (d - k - t - s).choose (k - i) =
            d.choose k := fun {d} hd ↦ by
      simpa [Fintype.card_fin, card_finInitialSegment_of_le hd,
        show d - (k + t + s) = d - k - t - s by omega] using
        card_restrictedCrossFamily_add_sum_eq (finInitialSegment d (k + t + s)) hsk
    rcases eq_or_lt_of_le h2k with hbase | hgt
    · have hsum_eq :
          ∑ i ∈ range (s + 1), (k + t + s).choose i * (n' + 1 - k - t - s).choose (k - i) =
            (k + t + s).choose (k + t) := by
        rw [sum_range_succ]
        have hzero :
            ∑ i ∈ range s, (k + t + s).choose i * (n' + 1 - k - t - s).choose (k - i) = 0 :=
          sum_eq_zero fun i hi ↦ by
            have hi' := mem_range.mp hi
            rw [Nat.choose_eq_zero_of_lt (by omega : n' + 1 - k - t - s < k - i), mul_zero]
        rw [hzero, zero_add, show n' + 1 - k - t - s = k - s by omega, Nat.choose_self, mul_one,
          ← Nat.choose_symm (by omega : k + t ≤ k + t + s)]
        congr 1; omega
      rw [hsum_eq, Nat.add_sub_cancel_left]
      exact card_add_card_le_choose_of_sized_isTIntersecting_crossIntersecting_fin (by omega) h2k
        hℱ' h𝒢' (htint'.anti_left (Nat.le_succ t)) hcross'
    · rcases eq_or_lt_of_le hsk with hks | hk_gt
      · have hℱ'_sub : ℱ' ⊆ (finInitialSegment (n' + 1) (k + t + s)).powersetCard (k + t) := by
          rw [← restrictedCrossFamily_self_eq_powersetCard]
          exact fun A hA ↦ mem_restrictedCrossFamily.mpr ⟨hℱ' hA, by have := hℱ'I A hA; omega⟩
        have hℱ'_eq : #ℱ' = (k + t + s).choose (k + t) := by
          rw [Subset.antisymm hℱ'_sub hsub', card_powersetCard,
            card_finInitialSegment_of_le (by omega)]
        have h𝒢'_le := card_le_card h𝒢'R; have htot := hcard_R (by omega : k + t + s ≤ n' + 1)
        omega
      · have ih0 := ih hsk (by omega : 2 * k + t ≤ n')
          (sized_finTraceNotMemLast hℱ') (sized_finTraceNotMemLast h𝒢')
          (isTIntersecting_finTraceNotMemLast htint') (crossIntersecting_finTraceNotMemLast hcross')
          (powersetCard_finInitialSegment_subset_finTraceNotMemLast hmn' hsub')
        have hℱ1 : finTraceMemLast ℱ' ⊆
            restrictedCrossFamily (finInitialSegment n' (k + t + s)) ((k - 1) + t) (t + s + 1) := by
          have hm1 := finTraceMemLast_mono hℱ'R
          rwa [finTraceMemLast_restrictedCrossFamily hmn' (by omega),
            show k + t - 1 = (k - 1) + t by omega] at hm1
        have h𝒢1 : finTraceMemLast 𝒢' ⊆
            restrictedCrossFamily (finInitialSegment n' (k + t + s)) (k - 1) (s + 1) := by
          have hm2 := finTraceMemLast_mono h𝒢'R
          rwa [finTraceMemLast_restrictedCrossFamily hmn' (by omega)] at hm2
        have ih1 := card_add_card_le_restrictedCrossFamily_of_isTIntersecting_fin
          (by omega : s + 1 ≤ k - 1) (by omega : 2 * (k - 1) + t ≤ n')
          (by omega : (k - 1) + t + s < k + t + s) hℱ1 h𝒢1
          (isTIntersecting_finTraceMemLast_of_sized_add le_rfl hgt hlcF hℱ'
            (htint'.anti_left (Nat.le_succ t)))
          (crossIntersecting_finTraceMemLast_of_isLeftCompressed (by omega) hlcF hℱ' h𝒢' hcross')
        have htot := card_add_card_le_of_finTrace_le ih0 ih1
        have hsplitR := card_restrictedCrossFamily_finInitialSegment_succ (r := s + 1) hmn'
          (by omega : 1 ≤ k)
        have hR0 := hcard_R hmn'; have hR_tot := hcard_R (by omega : k + t + s ≤ n' + 1)
        omega

/-- **Frankl's clique cross-intersecting conjecture** on any finite ground type `α`: for
`s + 1 ≤ k`, `2 * k + t ≤ Fintype.card α`, and `M : Finset α` with `#M = k + t + s`, if `ℱ` is
`(k + t)`-uniform and `(t + 1)`-intersecting, `𝒢` is `k`-uniform, `ℱ` and `𝒢` are
cross-intersecting, and `M.powersetCard (k + t) ⊆ ℱ`, then
`#ℱ + #𝒢 ≤ (k + t + s).choose (k + t) + (Fintype.card α).choose k -
∑ i ∈ range (s + 1), (k + t + s).choose i * (Fintype.card α - (k + t + s)).choose (k - i)`. -/
theorem card_add_card_le_of_isTIntersecting_succ_powersetCard_subset {α : Type*}
    [Fintype α] [DecidableEq α] {k t s : ℕ} (hsk : s + 1 ≤ k)
    (h2k : 2 * k + t ≤ Fintype.card α) {M : Finset α} (hM : #M = k + t + s)
    {ℱ 𝒢 : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized (k + t))
    (h𝒢 : (𝒢 : Set (Finset α)).Sized k) (htint : (ℱ : Set (Finset α)).IsTIntersecting (t + 1))
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α)))
    (hsub : M.powersetCard (k + t) ⊆ ℱ) :
    #ℱ + #𝒢 ≤ (k + t + s).choose (k + t) + (Fintype.card α).choose k -
      ∑ i ∈ range (s + 1), (k + t + s).choose i *
        (Fintype.card α - (k + t + s)).choose (k - i) := by
  obtain ⟨e, he⟩ := exists_equiv_fin_map_eq_finInitialSegment M
  have hsub' : (finInitialSegment (Fintype.card α) (k + t + s)).powersetCard (k + t) ⊆
      ℱ.map e.finsetCongr.toEmbedding := by
    rwa [← hM, ← he, powersetCard_subset_map_finsetCongr_iff]
  have hbound := card_add_card_le_of_isTIntersecting_succ_powersetCard_subset_fin hsk h2k
    ((sized_map_finsetCongr_iff e).mpr hℱ) ((sized_map_finsetCongr_iff e).mpr h𝒢)
    ((isTIntersecting_map_finsetCongr_iff e).mpr htint)
    ((crossIntersecting_map_finsetCongr_iff e).mpr hcross) hsub'
  rwa [card_map, card_map,
    show Fintype.card α - k - t - s = Fintype.card α - (k + t + s) by omega] at hbound

/-- `[DecidableEq α]`-free formulation of
`card_add_card_le_of_isTIntersecting_succ_powersetCard_subset` in terms of `Set.ncard` and coerced
`Set α` families. -/
theorem card_add_card_le_of_isTIntersecting_succ_powersetCard_subset_coe {α : Type*} [Fintype α]
    {k t s : ℕ} (hsk : s + 1 ≤ k) (h2k : 2 * k + t ≤ Fintype.card α) {S : Set α}
    (hS : S.ncard = k + t + s) {ℱ 𝒢 : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized (k + t)) (h𝒢 : (𝒢 : Set (Finset α)).Sized k)
    (htint : ∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → t + 1 ≤ Set.ncard ((A : Set α) ∩ (B : Set α)))
    (hcross : Set.CrossIntersecting (((↑) : Finset α → Set α) '' (ℱ : Set (Finset α)))
      (((↑) : Finset α → Set α) '' (𝒢 : Set (Finset α))))
    (hsub : ∀ A : Finset α, (A : Set α) ⊆ S → #A = k + t → A ∈ ℱ) :
    #ℱ + #𝒢 ≤ (k + t + s).choose (k + t) + (Fintype.card α).choose k -
      ∑ i ∈ range (s + 1), (k + t + s).choose i *
        (Fintype.card α - (k + t + s)).choose (k - i) := by
  classical
  let M : Finset α := S.toFinset
  have hM : #M = k + t + s := by rw [← Set.ncard_coe_finset, Set.coe_toFinset, hS]
  have hsubM : M.powersetCard (k + t) ⊆ ℱ := fun A hA ↦
    let ⟨hAM, hAk⟩ := mem_powersetCard.mp hA
    hsub A (by simpa [M] using Finset.coe_subset.mpr hAM) hAk
  refine card_add_card_le_of_isTIntersecting_succ_powersetCard_subset hsk h2k hM hℱ h𝒢
    (fun A hA B hB ↦ ?_) (crossIntersecting_image_coe.mp hcross) hsubM
  have h := htint hA hB; rwa [← coe_inter, Set.ncard_coe_finset] at h

/-- **Frankl's nonempty `(t + 1)`-intersecting cross-intersecting sum theorem**: on a finite ground
type `α`, for `1 ≤ k` and `2 * k + t ≤ Fintype.card α`, if `ℱ` is nonempty, `(k + t)`-uniform, and
`(t + 1)`-intersecting, `𝒢` is `k`-uniform, and `ℱ` and `𝒢` are cross-intersecting, then
`#ℱ + #𝒢 ≤ (Fintype.card α).choose k - (Fintype.card α - k - t).choose k + 1`. -/
theorem card_add_card_le_choose_sub_add_one_of_isTIntersecting_succ {α : Type*}
    [Fintype α] [DecidableEq α] {k t : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + t ≤ Fintype.card α)
    {ℱ 𝒢 : Finset (Finset α)} (hne : ℱ.Nonempty)
    (hℱ : (ℱ : Set (Finset α)).Sized (k + t)) (h𝒢 : (𝒢 : Set (Finset α)).Sized k)
    (htint : (ℱ : Set (Finset α)).IsTIntersecting (t + 1))
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    #ℱ + #𝒢 ≤ (Fintype.card α).choose k - (Fintype.card α - k - t).choose k + 1 := by
  obtain ⟨F₀, hF₀⟩ := hne
  have hsub : F₀.powersetCard (k + t) ⊆ ℱ := fun A hA ↦
    let ⟨hAF₀, hAk⟩ := mem_powersetCard.mp hA
    eq_of_subset_of_card_le hAF₀ (by rw [hℱ hF₀, hAk]) ▸ hF₀
  have hbound := card_add_card_le_of_isTIntersecting_succ_powersetCard_subset (s := 0) hk h2k
    (by simpa using hℱ hF₀) hℱ h𝒢 htint hcross hsub
  rw [Nat.zero_add, sum_range_one] at hbound
  simp only [Nat.add_zero, Nat.choose_self, Nat.choose_zero_right, Nat.sub_zero, one_mul] at hbound
  have hle : (Fintype.card α - (k + t)).choose k ≤ (Fintype.card α).choose k :=
    Nat.choose_le_choose k (Nat.sub_le _ _)
  rw [show Fintype.card α - k - t = Fintype.card α - (k + t) by omega]; omega

/-- Specialization of `card_add_card_le_choose_sub_add_one_of_isTIntersecting_succ` to `Fin n`. -/
theorem card_add_card_le_choose_sub_add_one_of_isTIntersecting_succ_fin {n k t : ℕ}
    (hk : 1 ≤ k) (h2k : 2 * k + t ≤ n) {ℱ 𝒢 : Finset (Finset (Fin n))} (hne : ℱ.Nonempty)
    (hℱ : (ℱ : Set (Finset (Fin n))).Sized (k + t)) (h𝒢 : (𝒢 : Set (Finset (Fin n))).Sized k)
    (htint : (ℱ : Set (Finset (Fin n))).IsTIntersecting (t + 1))
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset (Fin n))) (𝒢 : Set (Finset (Fin n)))) :
    #ℱ + #𝒢 ≤ n.choose k - (n - k - t).choose k + 1 := by
  simpa [Fintype.card_fin] using card_add_card_le_choose_sub_add_one_of_isTIntersecting_succ hk
    (by simpa using h2k) hne hℱ h𝒢 htint hcross

end PrefixIntersectionAndConjecture

/-! ### 4. Extremal attainment and `[Nontrivial]` sharpness witnesses -/

section AttainmentAndSharpness

/-- **Extremal attainment** over any finite type `α`: given `s + 1 ≤ k` and `M : Finset α` with
`#M = k + t + s`, the pair `ℱ₀ = M.powersetCard (k + t)` and
`𝒢₀ = restrictedCrossFamily M k (s + 1)` is `(k + t)`-uniform and `k`-uniform,
`(t + 1)`-intersecting on `ℱ₀`, cross-intersecting, contains `M.powersetCard (k + t)`, and attains
the exact upper bound `(k + t + s).choose (k + t) + (Fintype.card α).choose k -
∑ i ∈ range (s + 1), (k + t + s).choose i * (Fintype.card α - (k + t + s)).choose (k - i)`. -/
theorem extremal_powersetCard_restrictedCrossFamily {α : Type*} [Fintype α] [DecidableEq α]
    {k t s : ℕ} (hsk : s + 1 ≤ k) {M : Finset α} (hM : #M = k + t + s) :
    let ℱ₀ := M.powersetCard (k + t)
    let 𝒢₀ := restrictedCrossFamily M k (s + 1)
    (ℱ₀ : Set (Finset α)).Sized (k + t) ∧ (𝒢₀ : Set (Finset α)).Sized k ∧
      (ℱ₀ : Set (Finset α)).IsTIntersecting (t + 1) ∧
      Set.CrossIntersecting (ℱ₀ : Set (Finset α)) (𝒢₀ : Set (Finset α)) ∧
      M.powersetCard (k + t) ⊆ ℱ₀ ∧
      #ℱ₀ + #𝒢₀ = (k + t + s).choose (k + t) + (Fintype.card α).choose k -
        ∑ i ∈ range (s + 1), (k + t + s).choose i *
          (Fintype.card α - (k + t + s)).choose (k - i) := by
  dsimp only
  refine ⟨Set.sized_powersetCard M (k + t), sized_restrictedCrossFamily M k (s + 1),
    fun A hA B hB ↦ ?_, fun F hF G hG hdisj ↦ ?_, Subset.rfl, ?_⟩
  · obtain ⟨hAM, hAk⟩ := mem_powersetCard.mp hA; obtain ⟨hBM, hBk⟩ := mem_powersetCard.mp hB
    have hu : #(A ∪ B) ≤ k + t + s := (card_le_card (union_subset hAM hBM)).trans_eq hM
    have hcu := card_union_add_card_inter A B; rw [hAk, hBk] at hcu; omega
  · obtain ⟨hFM, hFk⟩ := mem_powersetCard.mp hF
    have hGM := (mem_restrictedCrossFamily.mp hG).2
    have hu : #(F ∪ (G ∩ M)) ≤ k + t + s :=
      (card_le_card (union_subset hFM inter_subset_right)).trans_eq hM
    rw [card_union_of_disjoint (hdisj.mono_right inter_subset_left), hFk] at hu; omega
  · rw [card_powersetCard, card_restrictedCrossFamily_succ M hsk, hM]
    have hle := sum_choose_mul_choose_compl_le M hsk; rw [hM] at hle; omega

/-- **Extremal attainment** on `Fin n`: for `s + 1 ≤ k` and `2 * k + t ≤ n`, taking
`ℱ₀ = (finInitialSegment n (k + t + s)).powersetCard (k + t)` and
`𝒢₀ = restrictedCrossFamily (finInitialSegment n (k + t + s)) k (s + 1)` attains the exact upper
bound of `card_add_card_le_of_isTIntersecting_succ_powersetCard_subset_fin`. -/
theorem extremal_powersetCard_restrictedCrossFamily_fin {n k t s : ℕ} (hsk : s + 1 ≤ k)
    (h2k : 2 * k + t ≤ n) :
    let M := finInitialSegment n (k + t + s)
    let ℱ₀ := M.powersetCard (k + t)
    let 𝒢₀ := restrictedCrossFamily M k (s + 1)
    (ℱ₀ : Set (Finset (Fin n))).Sized (k + t) ∧ (𝒢₀ : Set (Finset (Fin n))).Sized k ∧
      (ℱ₀ : Set (Finset (Fin n))).IsTIntersecting (t + 1) ∧
      Set.CrossIntersecting (ℱ₀ : Set (Finset (Fin n))) (𝒢₀ : Set (Finset (Fin n))) ∧
      M.powersetCard (k + t) ⊆ ℱ₀ ∧
      #ℱ₀ + #𝒢₀ = (k + t + s).choose (k + t) + n.choose k -
        ∑ i ∈ range (s + 1), (k + t + s).choose i * (n - k - t - s).choose (k - i) := by
  have hM : #(finInitialSegment n (k + t + s)) = k + t + s :=
    card_finInitialSegment_of_le (by omega)
  simpa [Fintype.card_fin, show n - (k + t + s) = n - k - t - s by omega] using
    extremal_powersetCard_restrictedCrossFamily hsk hM

/-- Existential extremal attainment over any finite ground type `α` satisfying `s + 1 ≤ k` and
`2 * k + t ≤ Fintype.card α`. -/
theorem exists_isTIntersecting_succ_powersetCard_subset_eq {α : Type*} [Fintype α] [DecidableEq α]
    {k t s : ℕ} (hsk : s + 1 ≤ k) (h2k : 2 * k + t ≤ Fintype.card α) :
    ∃ (M : Finset α) (ℱ₀ 𝒢₀ : Finset (Finset α)),
      #M = k + t + s ∧ (ℱ₀ : Set (Finset α)).Sized (k + t) ∧ (𝒢₀ : Set (Finset α)).Sized k ∧
      (ℱ₀ : Set (Finset α)).IsTIntersecting (t + 1) ∧
      Set.CrossIntersecting (ℱ₀ : Set (Finset α)) (𝒢₀ : Set (Finset α)) ∧
      M.powersetCard (k + t) ⊆ ℱ₀ ∧
      #ℱ₀ + #𝒢₀ = (k + t + s).choose (k + t) + (Fintype.card α).choose k -
        ∑ i ∈ range (s + 1), (k + t + s).choose i *
          (Fintype.card α - (k + t + s)).choose (k - i) := by
  obtain ⟨M, -, hM⟩ := exists_subset_card_eq (s := (univ : Finset α))
    (by rw [card_univ]; omega : k + t + s ≤ #(univ : Finset α))
  exact ⟨M, M.powersetCard (k + t), restrictedCrossFamily M k (s + 1), hM,
    extremal_powersetCard_restrictedCrossFamily hsk hM⟩

/-- Concrete `[Nontrivial]` positive and negative membership witnesses for
`restrictedCrossFamily` on `Fin 5`. -/
theorem exists_mem_and_notMem_restrictedCrossFamily_fin_five :
    Nontrivial (Fin 5) ∧
      ({0, 3} : Finset (Fin 5)) ∈ restrictedCrossFamily (finInitialSegment 5 3) 2 1 ∧
      ({3, 4} : Finset (Fin 5)) ∉ restrictedCrossFamily (finInitialSegment 5 3) 2 1 := by
  refine ⟨inferInstance, ?_, ?_⟩ <;> rw [mem_restrictedCrossFamily] <;> decide

/-- `[Nontrivial]` hypothesis-sharpness counterexample on `Fin 6` (`s = 1`, `t = 0`, `k = 2`,
`n = 6`): `ℱ = {{0, 1}}` and `𝒢 = {G ∈ univ.powersetCard 2 | ¬ Disjoint G {0, 1}}` satisfy
`Sized (2 + 0)`, `Sized 2`, `IsTIntersecting (0 + 1)`, and `CrossIntersecting`, yet omitting the
clique hypothesis `(finInitialSegment 6 3).powersetCard 2 ⊆ ℱ` allows `#ℱ + #𝒢 = 10 > 6`. -/
theorem exists_counterexample_without_powersetCard_subset_fin_six :
    let ℱ : Finset (Finset (Fin 6)) := {{0, 1}}
    let 𝒢 : Finset (Finset (Fin 6)) :=
      ((univ : Finset (Fin 6)).powersetCard 2).filter fun G ↦ ¬ Disjoint G {0, 1}
    Nontrivial (Fin 6) ∧
      (ℱ : Set (Finset (Fin 6))).Sized (2 + 0) ∧ (𝒢 : Set (Finset (Fin 6))).Sized 2 ∧
      (ℱ : Set (Finset (Fin 6))).IsTIntersecting (0 + 1) ∧
      Set.CrossIntersecting (ℱ : Set (Finset (Fin 6))) (𝒢 : Set (Finset (Fin 6))) ∧
      ¬ ((finInitialSegment 6 3).powersetCard 2 ⊆ ℱ) ∧
      (2 + 0 + 1).choose (2 + 0) + (6 : ℕ).choose 2 -
          ∑ i ∈ range (1 + 1), (2 + 0 + 1).choose i * (6 - 2 - 0 - 1).choose (2 - i) <
        #ℱ + #𝒢 := by
  dsimp only
  refine ⟨inferInstance, ?_, fun G hG ↦ (mem_powersetCard.mp (mem_filter.mp hG).1).2,
    ?_, ?_, ?_, by decide⟩
  · intro F hF; rw [mem_coe, mem_singleton] at hF; subst F; decide
  · intro A hA B hB; rw [mem_coe, mem_singleton] at hA hB; subst A; subst B; decide
  · intro F hF G hG; rw [mem_coe, mem_singleton] at hF; subst F
    exact fun hd ↦ (mem_filter.mp hG).2 hd.symm
  · exact fun hsub ↦ absurd (hsub (by decide : ({0, 2} : Finset (Fin 6)) ∈ _)) (by decide)

end AttainmentAndSharpness

end Papers.arxiv_2411_09490

end
