module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Yi-Heng Liu, "On the Structure and
   Generators of the $n$th-order Chromatic Algebra", arXiv:2401.06095 (v1),
   https://arxiv.org/abs/2401.06095. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06095.Diagram
public import Papers.arxiv_2401_06095.Riordan

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Max

/-!
# Partition Block Combinatorics, Covering Relations, and Inductive Surgeries

This module formalizes the boundary-partition combinatorics and surgical decompositions for the
multiplicative generating set of Ethan Yi-Heng Liu, *On the Structure and Generators of the
$n$th-order Chromatic Algebra* (`arXiv:2401.06095v1`), under standard Lean axioms.

## Main declarations

* `generatorCentralBlock`, `generatorPartition`, `generatorPartition_injective`,
  `card_upperTriangle_fin`: singleton-free noncrossing partitions for the generators $e_{i,j}^n$,
  injectivity in `(i, j)`, and cardinality $\binom{n}{2}$.
* `shiftMid`, `prependStrandsPartition`, `prependStrandsPartition_injective`,
  `prependStrandsPartition_generatorPartition`: prepending $k$ outer vertical strands on the left.
* `IsBottomIsolatedBlock`, `IsTopIsolatedBlock`, `IsCrossingBlock`, `isolatedBlockCount`,
  `IsAllCrossing`: top/bottom/crossing block trichotomy and isolated-block count.
* `TopBlockCovers`, `BottomBlockCovers`, `BlockCovers`, `exists_uncovered_isolated_block`,
  `eq_image_topPt_Icc_of_uncovered_top`, `eq_image_bottomPt_Icc_of_uncovered_bottom`: covering
  relation on isolated blocks and consecutive-interval structure of uncovered blocks.
* `mergeBlocks`, `mergeIntervalBlock`, `isolatedBlockCount_mergeBlocks_lt`,
  `exists_merge_of_uncovered_top`, `exists_merge_of_uncovered_bottom`: merging adjacent blocks.
* `eq_generatorPartition_of_card_parts_eq_one`, `topPt_zero_mem_part_bottomPt_zero`,
  `exists_leftmost_allCrossing_intervals`, `allCrossing_decomp_eq`,
  `allCrossing_decomp_bottom_lt_top`, `allCrossing_decomp_top_lt_bottom`: leftmost-block
  decomposition and strand-replacement surgeries for all-crossing partitions.

## Source correspondence

* `arXiv:2401.06095v1`, Section 5 (`sec:generating-set`), Definitions 5.1, 5.4, and 5.5,
  Lemmas 5.7, 5.8, and 5.9, and Remark 5.10.
-/

public section

namespace Papers.arxiv_2401_06095

private theorem mem_sup_id {α : Type*} [DecidableEq α] {S : Finset (Finset α)} {B : Finset α}
    {x : α} (hB : B ∈ S) (hx : x ∈ B) : x ∈ S.sup id :=
  Finset.subset_def.mp (Finset.le_sup (f := id) hB) hx

private def mkSFNC {m : ℕ} (parts : Finset (Finset (Fin m)))
    (hdisj : ∀ A ∈ parts, ∀ B ∈ parts, ∀ x ∈ A, x ∈ B → A = B)
    (hcov : ∀ x : Fin m, ∃ B ∈ parts, x ∈ B)
    (hcard : ∀ B ∈ parts, 2 ≤ B.card)
    (hnc : ∀ A ∈ parts, ∀ B ∈ parts, ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ A, ∀ d ∈ B,
      a < b → b < c → c < d → A = B) : SingletonFreeNoncrossingPartition m :=
  ⟨⟨{ parts := parts
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hne ↦
        Finset.disjoint_left.mpr fun x hxA hxB ↦ hne (hdisj A hA B hB x hxA hxB)
      sup_parts := le_antisymm (Finset.subset_univ _) fun x _ ↦
        let ⟨B, hB, hx⟩ := hcov x; mem_sup_id hB hx
      bot_notMem := fun h ↦ by have := hcard ∅ h; simp at this },
    Finpartition.isNoncrossing_iff.mpr hnc⟩,
   isSingletonFree_iff.mpr fun B hB ↦ by have := hcard B hB; omega⟩

/-! ### 1. Boundary Intervals, Order Congruence, Generators, and Prepending Strands -/

/-- Equivalence between `SingletonFreeNoncrossingPartition`s along `m₁ = m₂`. -/
def SingletonFreeNoncrossingPartition.congr {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    SingletonFreeNoncrossingPartition m₁ ≃ SingletonFreeNoncrossingPartition m₂ :=
  Equiv.cast (congrArg SingletonFreeNoncrossingPartition h)

@[simp] theorem SingletonFreeNoncrossingPartition.parts_congr {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (π : SingletonFreeNoncrossingPartition m₁) :
    (π.congr h).1.1.parts = π.1.1.parts.image (fun B ↦ B.image (finCongr h)) := by
  subst h; simp [SingletonFreeNoncrossingPartition.congr]

theorem SingletonFreeNoncrossingPartition.card_parts_congr {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (π : SingletonFreeNoncrossingPartition m₁) :
    (π.congr h).1.1.parts.card = π.1.1.parts.card := by subst h; rfl

/-- Image of `Finset.Icc i j` under `bottomPt n` as `Finset.Icc (bottomPt n i) (bottomPt n j)`. -/
theorem image_bottomPt_Icc (n : ℕ) (i j : Fin n) :
    (Finset.Icc i j).image (bottomPt n) = Finset.Icc (bottomPt n i) (bottomPt n j) := by
  ext x; simp only [Finset.mem_image, Finset.mem_Icc, Fin.le_def, bottomPt_val]
  exact ⟨fun ⟨s, hs, hx⟩ ↦ by rw [← hx, bottomPt_val]; exact hs, fun ⟨h1, h2⟩ ↦
    ⟨⟨x.val, lt_of_le_of_lt h2 j.isLt⟩, ⟨h1, h2⟩, by ext; simp⟩⟩

/-- The image of `Finset.Icc i j` under `topPt n` is `Finset.Icc (topPt n j) (topPt n i)`. -/
theorem image_topPt_Icc (n : ℕ) (i j : Fin n) :
    (Finset.Icc i j).image (topPt n) = Finset.Icc (topPt n j) (topPt n i) := by
  ext x; simp only [Finset.mem_image, Finset.mem_Icc, Fin.le_def, topPt_val]
  refine ⟨fun ⟨s, ⟨h1, h2⟩, hx⟩ ↦ by rw [← hx, topPt_val]; omega, fun ⟨h1, h2⟩ ↦ ?_⟩
  exact ⟨⟨2 * n - 1 - x.val, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, by ext; simp; omega⟩

private def boundaryCol (n : ℕ) (x : Fin (2 * n)) : Fin n :=
  if hx : x.val < n then ⟨x.val, hx⟩ else ⟨2 * n - 1 - x.val, by omega⟩

private theorem boundaryCol_bottomPt (n : ℕ) (k : Fin n) : boundaryCol n (bottomPt n k) = k := by
  dsimp [boundaryCol]; split_ifs with hk
  · ext; simp
  · exact absurd (bottomPt_lt n k) hk

private theorem boundaryCol_topPt (n : ℕ) (k : Fin n) : boundaryCol n (topPt n k) = k := by
  dsimp [boundaryCol]; split_ifs with hk
  · exact absurd hk (not_lt.mpr (le_topPt n k))
  · ext; simp; omega

private theorem eq_bottomPt_or_topPt_boundaryCol (n : ℕ) (x : Fin (2 * n)) :
    x = bottomPt n (boundaryCol n x) ∨ x = topPt n (boundaryCol n x) := by
  by_cases hx : x.val < n
  · exact Or.inl (by ext; simp [boundaryCol, hx])
  · exact Or.inr (by ext; simp [boundaryCol, hx]; omega)

private theorem lt_boundaryCol_iff (n : ℕ) (k : Fin n) (x : Fin (2 * n)) :
    k < boundaryCol n x ↔ bottomPt n k < x ∧ x < topPt n k := by
  by_cases hx : x.val < n <;>
    (simp only [boundaryCol, hx, ↓reduceDIte, Fin.lt_def, bottomPt_val, topPt_val]; omega)

private theorem boundaryCol_lt_iff (n : ℕ) (k : Fin n) (x : Fin (2 * n)) :
    boundaryCol n x < k ↔ x < bottomPt n k ∨ topPt n k < x := by
  by_cases hx : x.val < n <;>
    (simp only [boundaryCol, hx, ↓reduceDIte, Fin.lt_def, bottomPt_val, topPt_val]; omega)

private theorem eq_of_mem_strand_of_lt {n : ℕ} {k : Fin n} {u v : Fin (2 * n)}
    (hu : u ∈ ({bottomPt n k, topPt n k} : Finset (Fin (2 * n))))
    (hv : v ∈ ({bottomPt n k, topPt n k} : Finset (Fin (2 * n)))) (huv : u < v) :
    u = bottomPt n k ∧ v = topPt n k := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd huv (lt_irrefl _)
  · exact ⟨rfl, rfl⟩
  · exfalso; have := bottomPt_lt n k; have := le_topPt n k
    have : (topPt n k).val < (bottomPt n k).val := huv; omega
  · exact absurd huv (lt_irrefl _)

private theorem boundaryCol_of_mem_strand {n : ℕ} {k : Fin n} {x : Fin (2 * n)}
    (hx : x ∈ ({bottomPt n k, topPt n k} : Finset (Fin (2 * n)))) : boundaryCol n x = k := by
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact boundaryCol_bottomPt n k
  · rw [Finset.mem_singleton.mp hx]; exact boundaryCol_topPt n k

/-- Central merged block of the generator partition on `Finset.Icc i j`. -/
def generatorCentralBlock (n : ℕ) (i j : Fin n) : Finset (Fin (2 * n)) :=
  (Finset.Icc i j).image (bottomPt n) ∪ (Finset.Icc i j).image (topPt n)

theorem generatorCentralBlock_def (n : ℕ) (i j : Fin n) :
    generatorCentralBlock n i j =
      (Finset.Icc i j).image (bottomPt n) ∪ (Finset.Icc i j).image (topPt n) := by rfl

private theorem mem_generatorCentralBlock_iff_col (n : ℕ) (i j : Fin n) (x : Fin (2 * n)) :
    x ∈ generatorCentralBlock n i j ↔ boundaryCol n x ∈ Finset.Icc i j := by
  rw [generatorCentralBlock_def, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  refine ⟨fun h ↦ h.elim (fun ⟨s, hs, hx⟩ ↦ hx ▸ by simpa [boundaryCol_bottomPt] using hs)
    (fun ⟨s, hs, hx⟩ ↦ hx ▸ by simpa [boundaryCol_topPt] using hs), fun hcol ↦ ?_⟩
  exact (eq_bottomPt_or_topPt_boundaryCol n x).imp
    (fun hx ↦ ⟨boundaryCol n x, hcol, hx.symm⟩) (fun hx ↦ ⟨boundaryCol n x, hcol, hx.symm⟩)

@[simp] theorem bottomPt_mem_generatorCentralBlock_iff (n : ℕ) (i j s : Fin n) :
    bottomPt n s ∈ generatorCentralBlock n i j ↔ s ∈ Finset.Icc i j := by
  rw [mem_generatorCentralBlock_iff_col, boundaryCol_bottomPt]

@[simp] theorem topPt_mem_generatorCentralBlock_iff (n : ℕ) (i j s : Fin n) :
    topPt n s ∈ generatorCentralBlock n i j ↔ s ∈ Finset.Icc i j := by
  rw [mem_generatorCentralBlock_iff_col, boundaryCol_topPt]

/-- Cardinality of `generatorCentralBlock n i j` when `i ≤ j`. -/
theorem card_generatorCentralBlock {n : ℕ} {i j : Fin n} (hij : i ≤ j) :
    (generatorCentralBlock n i j).card = 2 * (j.val - i.val + 1) := by
  rw [generatorCentralBlock_def, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (bottomPt_injective n),
    Finset.card_image_of_injective _ (topPt_injective n)]
  · have hc : (Finset.Icc i j).card = j.val + 1 - i.val := by simp
    have hle : i.val ≤ j.val := hij; omega
  · refine Finset.disjoint_left.mpr fun _ h1 h2 ↦ ?_
    obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨s₂, _, heq⟩ := Finset.mem_image.mp h2
    exact bottomPt_ne_topPt n s₁ s₂ heq.symm

/-- For `i < j`, `generatorCentralBlock n i j` has cardinality at least `4`. -/
theorem four_le_card_generatorCentralBlock {n : ℕ} {i j : Fin n} (hij : i < j) :
    4 ≤ (generatorCentralBlock n i j).card := by
  rw [card_generatorCentralBlock hij.le]; have : i.val < j.val := hij; omega

/-- Singleton-free noncrossing partition for the generator connecting all bottom and top points in
`Finset.Icc i j` (`i < j`) into one block and pairing every other column vertically. -/
def generatorPartition (n : ℕ) (i j : Fin n) (hij : i < j) :
    SingletonFreeNoncrossingPartition (2 * n) :=
  mkSFNC (insert (generatorCentralBlock n i j)
      (((Finset.univ : Finset (Fin n)).filter (· ∉ Finset.Icc i j)).image
        fun k ↦ ({bottomPt n k, topPt n k} : Finset (Fin (2 * n)))))
    (fun B₁ hB₁ B₂ hB₂ x hx₁ hx₂ ↦ by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hB₁ hB₂
      rcases hB₁ with rfl | ⟨k₁, hk₁, rfl⟩ <;> rcases hB₂ with rfl | ⟨k₂, hk₂, rfl⟩
      · rfl
      · exact (hk₂ (boundaryCol_of_mem_strand hx₂ ▸
          (mem_generatorCentralBlock_iff_col n i j x).mp hx₁)).elim
      · exact (hk₁ (boundaryCol_of_mem_strand hx₁ ▸
          (mem_generatorCentralBlock_iff_col n i j x).mp hx₂)).elim
      · rw [(boundaryCol_of_mem_strand hx₁).symm.trans (boundaryCol_of_mem_strand hx₂)])
    (fun x ↦ by
      by_cases hcol : boundaryCol n x ∈ Finset.Icc i j
      · exact ⟨_, Finset.mem_insert_self _ _, (mem_generatorCentralBlock_iff_col n i j x).mpr hcol⟩
      · refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨boundaryCol n x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol⟩, rfl⟩), ?_⟩
        exact (eq_bottomPt_or_topPt_boundaryCol n x).elim
          (fun hx ↦ Finset.mem_insert.mpr (Or.inl hx))
          (fun hx ↦ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hx))))
    (fun B hB ↦ by
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact le_trans (by decide) (four_le_card_generatorCentralBlock hij)
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hB
        rw [Finset.card_pair (bottomPt_ne_topPt n k k)])
    (fun B₁ hB₁ B₂ hB₂ a ha b hb c hc d hd hab hbc hcd ↦ by
      by_contra hne
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hB₁ hB₂
      rcases hB₁ with rfl | ⟨k₁, hk₁, rfl⟩
      · rcases hB₂ with rfl | ⟨k₂, hk₂, rfl⟩
        · exact hne rfl
        · obtain ⟨hb', hd'⟩ := eq_of_mem_strand_of_lt hb hd (hbc.trans hcd)
          rw [hb'] at hab hbc; rw [hd'] at hcd
          have haI := Finset.mem_Icc.mp ((mem_generatorCentralBlock_iff_col n i j a).mp ha)
          have hcI := Finset.mem_Icc.mp ((mem_generatorCentralBlock_iff_col n i j c).mp hc)
          exact hk₂ (Finset.mem_Icc.mpr
            ⟨haI.1.trans ((boundaryCol_lt_iff n k₂ a).mpr (Or.inl hab)).le,
             ((lt_boundaryCol_iff n k₂ c).mpr ⟨hbc, hcd⟩).le.trans hcI.2⟩)
      · obtain ⟨ha', hc'⟩ := eq_of_mem_strand_of_lt ha hc (hab.trans hbc)
        rw [ha'] at hab; rw [hc'] at hbc hcd
        have hb' := (lt_boundaryCol_iff n k₁ b).mpr ⟨hab, hbc⟩
        have hd' := (boundaryCol_lt_iff n k₁ d).mpr (Or.inr hcd)
        rcases hB₂ with rfl | ⟨k₂, _, rfl⟩
        · have hbI := Finset.mem_Icc.mp ((mem_generatorCentralBlock_iff_col n i j b).mp hb)
          have hdI := Finset.mem_Icc.mp ((mem_generatorCentralBlock_iff_col n i j d).mp hd)
          exact hk₁ (Finset.mem_Icc.mpr ⟨hdI.1.trans hd'.le, hb'.le.trans hbI.2⟩)
        · rw [boundaryCol_of_mem_strand hb] at hb'; rw [boundaryCol_of_mem_strand hd] at hd'
          exact lt_asymm hb' hd')

@[simp] theorem parts_generatorPartition (n : ℕ) (i j : Fin n) (hij : i < j) :
    (generatorPartition n i j hij).1.1.parts =
      insert (generatorCentralBlock n i j)
        (((Finset.univ : Finset (Fin n)).filter (· ∉ Finset.Icc i j)).image
          fun k ↦ ({bottomPt n k, topPt n k} : Finset (Fin (2 * n)))) := by rfl

/-- Injectivity of `generatorPartition n` in both endpoint indices `(i, j)`. -/
theorem generatorPartition_injective {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n}
    (h₁ : i₁ < j₁) (h₂ : i₂ < j₂) :
    generatorPartition n i₁ j₁ h₁ = generatorPartition n i₂ j₂ h₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨hi, hj⟩ ↦ by subst hi; subst hj; rfl⟩
  have hmem : generatorCentralBlock n i₁ j₁ ∈ (generatorPartition n i₂ j₂ h₂).1.1.parts := by
    rw [← heq, parts_generatorPartition]; exact Finset.mem_insert_self _ _
  rw [parts_generatorPartition, Finset.mem_insert, Finset.mem_image] at hmem
  have hcentral : generatorCentralBlock n i₁ j₁ = generatorCentralBlock n i₂ j₂ :=
    hmem.resolve_right fun ⟨k, _, h⟩ ↦ by
      have h4 := four_le_card_generatorCentralBlock h₁
      rw [← h, Finset.card_pair (bottomPt_ne_topPt n k k)] at h4; omega
  have hIcc (s : Fin n) : s ∈ Finset.Icc i₁ j₁ ↔ s ∈ Finset.Icc i₂ j₂ := by
    rw [← bottomPt_mem_generatorCentralBlock_iff n i₁ j₁ s, hcentral,
      bottomPt_mem_generatorCentralBlock_iff]
  have hi₁ := Finset.mem_Icc.mp ((hIcc i₁).mp (Finset.left_mem_Icc.mpr h₁.le))
  have hj₁ := Finset.mem_Icc.mp ((hIcc j₁).mp (Finset.right_mem_Icc.mpr h₁.le))
  have hi₂ := Finset.mem_Icc.mp ((hIcc i₂).mpr (Finset.left_mem_Icc.mpr h₂.le))
  have hj₂ := Finset.mem_Icc.mp ((hIcc j₂).mpr (Finset.right_mem_Icc.mpr h₂.le))
  exact ⟨le_antisymm hi₂.1 hi₁.1, le_antisymm hj₁.2 hj₂.2⟩

/-- Cardinality `n.choose 2` of strictly ordered pairs `{p : Fin n × Fin n // p.1 < p.2}`. -/
theorem card_upperTriangle_fin (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n.choose 2 := by
  rw [Fintype.card_subtype]
  have hbij : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) =
      (Finset.univ : Finset (Fin n)).biUnion (fun j ↦ (Finset.Iio j).image (·, j)) := by
    ext ⟨i, j⟩; simp [Finset.mem_biUnion, Finset.mem_image]
  rw [hbij, Finset.card_biUnion]
  · rw [show (∑ j : Fin n, ((Finset.Iio j).image (·, j)).card) = ∑ j : Fin n, j.val from
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Fin.card_Iio],
      Fin.sum_univ_eq_sum_range (fun k ↦ k) n, Finset.sum_range_id, Nat.choose_two_right]
  · intro j₁ _ j₂ _ hne; refine Finset.disjoint_left.mpr fun _ h1 h2 ↦ hne ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
    exact (Prod.mk.inj heq).2.symm

/-- Order-preserving middle shift `Fin (2 * m) → Fin (2 * (k + m))` sending `x` to `k + x`. -/
def shiftMid (k m : ℕ) (x : Fin (2 * m)) : Fin (2 * (k + m)) := ⟨k + x.val, by omega⟩

@[simp] theorem shiftMid_val (k m : ℕ) (x : Fin (2 * m)) :
    (shiftMid k m x).val = k + x.val := by rfl

theorem shiftMid_strictMono (k m : ℕ) : StrictMono (shiftMid k m) := fun _ _ h ↦ by
  change k + _ < k + _; have : _ < _ := h; omega

theorem shiftMid_injective (k m : ℕ) : Function.Injective (shiftMid k m) :=
  (shiftMid_strictMono k m).injective

@[simp] theorem shiftMid_bottomPt (k m : ℕ) (s : Fin m) :
    shiftMid k m (bottomPt m s) = bottomPt (k + m) ⟨k + s.val, by omega⟩ := by ext; simp

@[simp] theorem shiftMid_topPt (k m : ℕ) (s : Fin m) :
    shiftMid k m (topPt m s) = topPt (k + m) ⟨k + s.val, by omega⟩ := by ext; simp; omega

/-- Prepend `k` nested outer vertical strands on the left of `π`. -/
def prependStrandsPartition (k m : ℕ) (π : SingletonFreeNoncrossingPartition (2 * m)) :
    SingletonFreeNoncrossingPartition (2 * (k + m)) :=
  let outer (r : Fin k) : Finset (Fin (2 * (k + m))) :=
    {bottomPt (k + m) ⟨r.val, by omega⟩, topPt (k + m) ⟨r.val, by omega⟩}
  mkSFNC (π.1.1.parts.image (fun B ↦ B.image (shiftMid k m)) ∪
      (Finset.univ : Finset (Fin k)).image outer)
    (fun X hX Y hY z hzX hzY ↦ by
      have hout {r : Fin k} (hz : z ∈ outer r) :
          (z.val < k ∨ k + 2 * m ≤ z.val) ∧ boundaryCol (k + m) z = ⟨r.val, by omega⟩ :=
        ⟨(Finset.mem_insert.mp hz).elim (fun h ↦ Or.inl (by simp [h]))
          (fun h ↦ Or.inr (by rw [Finset.mem_singleton.mp h]; simp; omega)),
         boundaryCol_of_mem_strand hz⟩
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hX hY
      rcases hX with ⟨B₁, hB₁, rfl⟩ | ⟨r₁, rfl⟩ <;> rcases hY with ⟨B₂, hB₂, rfl⟩ | ⟨r₂, rfl⟩
      · obtain ⟨x₁, hx₁, hzx₁⟩ := Finset.mem_image.mp hzX
        obtain ⟨x₂, hx₂, hzx₂⟩ := Finset.mem_image.mp hzY
        obtain rfl := shiftMid_injective k m (hzx₁.trans hzx₂.symm)
        exact congrArg (Finset.image (shiftMid k m))
          (π.1.1.disjoint.elim hB₁ hB₂ (Finset.not_disjoint_iff.mpr ⟨x₁, hx₁, hx₂⟩))
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hzX; obtain ⟨h, -⟩ := hout hzY; simp at h; omega
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hzY; obtain ⟨h, -⟩ := hout hzX; simp at h; omega
      · congr 1; exact Fin.ext (Fin.mk.inj ((hout hzX).2.symm.trans (hout hzY).2)))
    (fun z ↦ by
      by_cases hz : k ≤ z.val ∧ z.val < k + 2 * m
      · let x : Fin (2 * m) := ⟨z.val - k, by omega⟩
        exact ⟨_, Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨π.1.1.part x, π.1.1.part_mem.mpr (Finset.mem_univ x), rfl⟩),
          Finset.mem_image.mpr ⟨x, π.1.1.mem_part_self.mpr (Finset.mem_univ x),
            by ext; simp [x]; omega⟩⟩
      · let r : Fin k := ⟨(boundaryCol (k + m) z).val, by
          by_cases hlt : z.val < k + m <;> (simp [boundaryCol, hlt]; omega)⟩
        refine ⟨outer r,
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩), ?_⟩
        exact (eq_bottomPt_or_topPt_boundaryCol (k + m) z).elim
          (fun h ↦ Finset.mem_insert.mpr (Or.inl h))
          (fun h ↦ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))))
    (fun X hX ↦ by
      simp only [Finset.mem_union, Finset.mem_image] at hX
      rcases hX with ⟨B, hB, rfl⟩ | ⟨r, _, rfl⟩
      · rw [Finset.card_image_of_injective _ (shiftMid_injective k m)]; exact π.two_le_card hB
      · rw [Finset.card_pair (bottomPt_ne_topPt (k + m) _ _)])
    (fun X hX Y hY a ha b hb c hc d hd hab hbc hcd ↦ by
      by_contra hne
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hX hY
      rcases hX with ⟨B₁, hB₁, rfl⟩ | ⟨r₁, rfl⟩
      · rcases hY with ⟨B₂, hB₂, rfl⟩ | ⟨r₂, rfl⟩
        · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
          obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
          obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd
          have sm := shiftMid_strictMono k m
          exact hne (congrArg (Finset.image (shiftMid k m)) (Finpartition.isNoncrossing_iff.mp π.1.2
            B₁ hB₁ B₂ hB₂ a' ha' b' hb' c' hc' d' hd'
            (sm.lt_iff_lt.mp hab) (sm.lt_iff_lt.mp hbc) (sm.lt_iff_lt.mp hcd)))
        · obtain ⟨hb', _⟩ := eq_of_mem_strand_of_lt hb hd (hbc.trans hcd)
          obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp ha
          rw [hb', Fin.lt_def] at hab; simp at hab; omega
      · obtain ⟨ha', hc'⟩ := eq_of_mem_strand_of_lt ha hc (hab.trans hbc)
        rcases hY with ⟨B₂, _, rfl⟩ | ⟨r₂, rfl⟩
        · obtain ⟨d', _, rfl⟩ := Finset.mem_image.mp hd
          rw [hc', Fin.lt_def] at hcd; simp at hcd; omega
        · obtain ⟨hb', hd'⟩ := eq_of_mem_strand_of_lt hb hd (hbc.trans hcd)
          rw [ha', hb', Fin.lt_def] at hab; rw [hc', hd', Fin.lt_def] at hcd
          simp at hab hcd; omega)

@[simp] theorem parts_prependStrandsPartition (k m : ℕ)
    (π : SingletonFreeNoncrossingPartition (2 * m)) :
    (prependStrandsPartition k m π).1.1.parts =
      π.1.1.parts.image (fun B ↦ B.image (shiftMid k m)) ∪
        (Finset.univ : Finset (Fin k)).image
          (fun r ↦ ({bottomPt (k + m) ⟨r.val, by omega⟩,
            topPt (k + m) ⟨r.val, by omega⟩} : Finset (Fin (2 * (k + m))))) := by rfl

theorem part_prependStrandsPartition_shiftMid (k m : ℕ)
    (π : SingletonFreeNoncrossingPartition (2 * m)) (x : Fin (2 * m)) :
    (prependStrandsPartition k m π).1.1.part (shiftMid k m x) =
      (π.1.1.part x).image (shiftMid k m) := by
  refine (prependStrandsPartition k m π).1.1.part_eq_of_mem ?_
    (Finset.mem_image_of_mem _ (π.1.1.mem_part_self.mpr (Finset.mem_univ x)))
  rw [parts_prependStrandsPartition]
  exact Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨π.1.1.part x, π.1.1.part_mem.mpr (Finset.mem_univ x), rfl⟩)

/-- Prepending `k` vertical strands is injective on `SingletonFreeNoncrossingPartition (2 * m)`. -/
theorem prependStrandsPartition_injective (k m : ℕ) :
    Function.Injective (prependStrandsPartition k m) := fun π₁ π₂ heq ↦ by
  apply SingletonFreeNoncrossingPartition.ext; refine Finpartition.ext_of_part fun x _ ↦ ?_
  have h : (prependStrandsPartition k m π₁).1.1.part (shiftMid k m x) =
      (prependStrandsPartition k m π₂).1.1.part (shiftMid k m x) := by rw [heq]
  rw [part_prependStrandsPartition_shiftMid, part_prependStrandsPartition_shiftMid] at h
  exact Finset.image_injective (shiftMid_injective k m) h

/-- Prepending `k` strands to `generatorPartition m i j` yields the `(k + i, k + j)` generator. -/
theorem prependStrandsPartition_generatorPartition (k m : ℕ) (i j : Fin m) (hij : i < j) :
    prependStrandsPartition k m (generatorPartition m i j hij) =
      generatorPartition (k + m) ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩
        (by rw [Fin.lt_def]; dsimp only; have : i.val < j.val := hij; omega) := by
  apply SingletonFreeNoncrossingPartition.ext; apply Finpartition.ext
  rw [parts_prependStrandsPartition, parts_generatorPartition, parts_generatorPartition,
    Finset.image_insert]
  have hIcc (t : Fin (k + m)) :
      (∃ s ∈ Finset.Icc i j, (⟨k + s.val, by omega⟩ : Fin (k + m)) = t) ↔
        t ∈ Finset.Icc (⟨k + i.val, by omega⟩ : Fin (k + m)) ⟨k + j.val, by omega⟩ := by
    simp only [Finset.mem_Icc, Fin.le_def]
    exact ⟨fun ⟨s, ⟨h1, h2⟩, hst⟩ ↦ by rw [← hst]; exact ⟨by dsimp; omega, by dsimp; omega⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨t.val - k, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩,
        by ext; simp; omega⟩⟩
  have himg (f : ∀ n, Fin n → Fin (2 * n))
      (hf : ∀ s : Fin m, shiftMid k m (f m s) = f (k + m) ⟨k + s.val, by omega⟩) :
      ((Finset.Icc i j).image (f m)).image (shiftMid k m) =
        (Finset.Icc (⟨k + i.val, by omega⟩ : Fin (k + m)) ⟨k + j.val, by omega⟩).image
          (f (k + m)) := by
    ext z; simp only [Finset.image_image, Finset.mem_image, Function.comp_apply]
    exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨⟨k + s.val, by omega⟩, (hIcc _).mp ⟨s, hs, rfl⟩, (hf s).symm.trans h⟩,
      fun ⟨t, ht, h⟩ ↦ let ⟨s, hs, hst⟩ := (hIcc t).mpr ht; ⟨s, hs, (hf s).trans (hst ▸ h)⟩⟩
  have hcentral : (generatorCentralBlock m i j).image (shiftMid k m) =
      generatorCentralBlock (k + m) ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩ := by
    rw [generatorCentralBlock_def, Finset.image_union, himg bottomPt (shiftMid_bottomPt k m),
      himg topPt (shiftMid_topPt k m), ← generatorCentralBlock_def]
  rw [hcentral, Finset.insert_union]; congr 1; ext X
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_Icc, Fin.le_def]
  refine ⟨?_, fun ⟨t, ht, hX⟩ ↦ ?_⟩
  · rintro (⟨_, ⟨s, hs, rfl⟩, rfl⟩ | ⟨r, rfl⟩)
    · exact ⟨⟨k + s.val, by omega⟩,
        fun ⟨h1, h2⟩ ↦ hs ⟨by dsimp at h1; omega, by dsimp at h2; omega⟩,
        by simp [Finset.image_insert, shiftMid_bottomPt, shiftMid_topPt]⟩
    · exact ⟨⟨r.val, by omega⟩, fun ⟨h1, _⟩ ↦ by dsimp at h1; omega, rfl⟩
  · subst hX; by_cases hlt : t.val < k
    · exact Or.inr ⟨⟨t.val, hlt⟩, rfl⟩
    · let s : Fin m := ⟨t.val - k, by omega⟩
      have hst : (⟨k + s.val, by omega⟩ : Fin (k + m)) = t := by ext; simp [s]; omega
      exact Or.inl ⟨{bottomPt m s, topPt m s},
        ⟨s, fun ⟨h1, h2⟩ ↦ ht ⟨by dsimp [s] at h1; omega, by dsimp [s] at h2; omega⟩, rfl⟩,
        by simp [Finset.image_insert, shiftMid_bottomPt, shiftMid_topPt, hst]⟩

/-! ### 2. Top-Isolated, Bottom-Isolated, and Crossing Blocks -/

/-- A block of `Fin (2 * n)` is *bottom-isolated* if it is nonempty and has only bottom points. -/
def IsBottomIsolatedBlock (n : ℕ) (B : Finset (Fin (2 * n))) : Prop :=
  B.Nonempty ∧ ∀ x ∈ B, x.val < n

@[simp] theorem isBottomIsolatedBlock_iff {n : ℕ} {B : Finset (Fin (2 * n))} :
    IsBottomIsolatedBlock n B ↔ B.Nonempty ∧ ∀ x ∈ B, x.val < n := by rfl

/-- Decidability of `IsBottomIsolatedBlock`. -/
instance instDecidablePredIsBottomIsolatedBlock (n : ℕ) :
    DecidablePred (IsBottomIsolatedBlock n) := fun _ ↦
  decidable_of_iff _ isBottomIsolatedBlock_iff.symm

/-- A block of `Fin (2 * n)` is *top-isolated* if it is nonempty and has only top points. -/
def IsTopIsolatedBlock (n : ℕ) (B : Finset (Fin (2 * n))) : Prop :=
  B.Nonempty ∧ ∀ x ∈ B, n ≤ x.val

@[simp] theorem isTopIsolatedBlock_iff {n : ℕ} {B : Finset (Fin (2 * n))} :
    IsTopIsolatedBlock n B ↔ B.Nonempty ∧ ∀ x ∈ B, n ≤ x.val := by rfl

/-- Decidability of `IsTopIsolatedBlock`. -/
instance instDecidablePredIsTopIsolatedBlock (n : ℕ) :
    DecidablePred (IsTopIsolatedBlock n) := fun _ ↦ decidable_of_iff _ isTopIsolatedBlock_iff.symm

/-- A block of `Fin (2 * n)` is *crossing* if it contains both bottom and top boundary points. -/
def IsCrossingBlock (n : ℕ) (B : Finset (Fin (2 * n))) : Prop :=
  (∃ x ∈ B, x.val < n) ∧ (∃ y ∈ B, n ≤ y.val)

@[simp] theorem isCrossingBlock_iff {n : ℕ} {B : Finset (Fin (2 * n))} :
    IsCrossingBlock n B ↔ (∃ x ∈ B, x.val < n) ∧ (∃ y ∈ B, n ≤ y.val) := by rfl

/-- Decidability of `IsCrossingBlock`. -/
instance instDecidablePredIsCrossingBlock (n : ℕ) :
    DecidablePred (IsCrossingBlock n) := fun _ ↦ decidable_of_iff _ isCrossingBlock_iff.symm

theorem IsBottomIsolatedBlock.not_isTopIsolatedBlock {n : ℕ} {B : Finset (Fin (2 * n))}
    (h : IsBottomIsolatedBlock n B) : ¬ IsTopIsolatedBlock n B := by
  rintro ⟨_, htop⟩; obtain ⟨⟨x, hx⟩, hbot⟩ := h; have := hbot x hx; have := htop x hx; omega

theorem IsBottomIsolatedBlock.not_isCrossingBlock {n : ℕ} {B : Finset (Fin (2 * n))}
    (h : IsBottomIsolatedBlock n B) : ¬ IsCrossingBlock n B := by
  rintro ⟨_, ⟨y, hy, htop⟩⟩; have := h.2 y hy; omega

theorem IsTopIsolatedBlock.not_isCrossingBlock {n : ℕ} {B : Finset (Fin (2 * n))}
    (h : IsTopIsolatedBlock n B) : ¬ IsCrossingBlock n B := by
  rintro ⟨⟨x, hx, hbot⟩, _⟩; have := h.2 x hx; omega

/-- Every nonempty subset of `Fin (2 * n)` is bottom-isolated, top-isolated, or crossing. -/
theorem block_trichotomy_of_nonempty {n : ℕ} {B : Finset (Fin (2 * n))} (hB : B.Nonempty) :
    IsBottomIsolatedBlock n B ∨ IsTopIsolatedBlock n B ∨ IsCrossingBlock n B := by
  by_cases hbot : ∃ x ∈ B, x.val < n
  · by_cases htop : ∃ y ∈ B, n ≤ y.val
    · exact Or.inr (Or.inr ⟨hbot, htop⟩)
    · push Not at htop; exact Or.inl ⟨hB, htop⟩
  · push Not at hbot; exact Or.inr (Or.inl ⟨hB, hbot⟩)

/-- Every block `B ∈ π.1.1.parts` is bottom-isolated, top-isolated, or crossing. -/
theorem mem_parts_trichotomy {n : ℕ} (π : SingletonFreeNoncrossingPartition (2 * n))
    {B : Finset (Fin (2 * n))} (hB : B ∈ π.1.1.parts) :
    IsBottomIsolatedBlock n B ∨ IsTopIsolatedBlock n B ∨ IsCrossingBlock n B :=
  block_trichotomy_of_nonempty (π.1.1.nonempty_of_mem_parts hB)

theorem not_isolated_iff_isCrossingBlock {n : ℕ} {B : Finset (Fin (2 * n))} (hB : B.Nonempty) :
    ¬ (IsBottomIsolatedBlock n B ∨ IsTopIsolatedBlock n B) ↔ IsCrossingBlock n B :=
  ⟨fun h ↦ (block_trichotomy_of_nonempty hB).elim (fun hb ↦ (h (Or.inl hb)).elim)
    (fun h' ↦ h'.elim (fun ht ↦ (h (Or.inr ht)).elim) id),
   fun hc h ↦ h.elim (·.not_isCrossingBlock hc) (·.not_isCrossingBlock hc)⟩

/-- Combined number of bottom-isolated and top-isolated blocks in `π`. -/
def isolatedBlockCount {n : ℕ} (π : SingletonFreeNoncrossingPartition (2 * n)) : ℕ :=
  (π.1.1.parts.filter fun B ↦ IsBottomIsolatedBlock n B ∨ IsTopIsolatedBlock n B).card

theorem isolatedBlockCount_def {n : ℕ} (π : SingletonFreeNoncrossingPartition (2 * n)) :
    isolatedBlockCount π =
      (π.1.1.parts.filter fun B ↦ IsBottomIsolatedBlock n B ∨ IsTopIsolatedBlock n B).card := by
  rfl

/-- Predicate that `π` has no isolated blocks (every block is crossing). -/
def IsAllCrossing {n : ℕ} (π : SingletonFreeNoncrossingPartition (2 * n)) : Prop :=
  isolatedBlockCount π = 0

theorem isAllCrossing_def {n : ℕ} (π : SingletonFreeNoncrossingPartition (2 * n)) :
    IsAllCrossing π ↔ isolatedBlockCount π = 0 := by rfl

/-- Decidability of `IsAllCrossing`. -/
instance instDecidablePredIsAllCrossing {n : ℕ} : DecidablePred (IsAllCrossing (n := n)) :=
  fun π ↦ decidable_of_iff _ (isAllCrossing_def π).symm

@[simp] theorem isAllCrossing_iff {n : ℕ} {π : SingletonFreeNoncrossingPartition (2 * n)} :
    IsAllCrossing π ↔ ∀ B ∈ π.1.1.parts, IsCrossingBlock n B := by
  rw [isAllCrossing_def, isolatedBlockCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact forall₂_congr fun B hB ↦ not_isolated_iff_isCrossingBlock (π.1.1.nonempty_of_mem_parts hB)

/-- Every generator partition has only crossing blocks. -/
theorem isAllCrossing_generatorPartition (n : ℕ) (i j : Fin n) (hij : i < j) :
    IsAllCrossing (generatorPartition n i j hij) := by
  rw [isAllCrossing_iff, parts_generatorPartition]; intro B hB
  rcases Finset.mem_insert.mp hB with rfl | hB
  · exact ⟨⟨bottomPt n i, (bottomPt_mem_generatorCentralBlock_iff n i j i).mpr
        (Finset.left_mem_Icc.mpr hij.le), bottomPt_lt n i⟩,
      ⟨topPt n i, (topPt_mem_generatorCentralBlock_iff n i j i).mpr
        (Finset.left_mem_Icc.mpr hij.le), le_topPt n i⟩⟩
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hB
    exact ⟨⟨bottomPt n k, by simp, bottomPt_lt n k⟩, ⟨topPt n k, by simp, le_topPt n k⟩⟩

theorem isAllCrossing_prependStrandsPartition_iff (k m : ℕ)
    (π : SingletonFreeNoncrossingPartition (2 * m)) :
    IsAllCrossing (prependStrandsPartition k m π) ↔ IsAllCrossing π := by
  simp only [isAllCrossing_iff, parts_prependStrandsPartition, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and]
  refine ⟨fun h B hB ↦ ?_, fun h X hX ↦ ?_⟩
  · obtain ⟨⟨x, hx, hxlt⟩, ⟨y, hy, hyle⟩⟩ := h _ (Or.inl ⟨B, hB, rfl⟩)
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx; obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    simp only [shiftMid_val] at hxlt hyle; exact ⟨⟨x', hx', by omega⟩, ⟨y', hy', by omega⟩⟩
  · rcases hX with ⟨B, hB, rfl⟩ | ⟨r, rfl⟩
    · obtain ⟨⟨x, hx, hxlt⟩, ⟨y, hy, hyle⟩⟩ := h B hB
      exact ⟨⟨shiftMid k m x, Finset.mem_image_of_mem _ hx, by simp; omega⟩,
        ⟨shiftMid k m y, Finset.mem_image_of_mem _ hy, by simp; omega⟩⟩
    · exact ⟨⟨bottomPt (k + m) ⟨r.val, by omega⟩, by simp, bottomPt_lt (k + m) _⟩,
        ⟨topPt (k + m) ⟨r.val, by omega⟩, by simp, le_topPt (k + m) _⟩⟩

/-! ### 3. Covering Relation on Isolated Blocks and Consecutive-Interval Theorem -/

/-- A top-isolated block `A` covers a distinct top-isolated block `B` if two points of `A`
strictly surround every point of `B`. -/
def TopBlockCovers (n : ℕ) (A B : Finset (Fin (2 * n))) : Prop :=
  IsTopIsolatedBlock n A ∧ IsTopIsolatedBlock n B ∧ A ≠ B ∧
    ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∀ b ∈ B, a₁ < b ∧ b < a₂

@[simp] theorem topBlockCovers_iff {n : ℕ} {A B : Finset (Fin (2 * n))} :
    TopBlockCovers n A B ↔ IsTopIsolatedBlock n A ∧ IsTopIsolatedBlock n B ∧ A ≠ B ∧
      ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∀ b ∈ B, a₁ < b ∧ b < a₂ := by rfl

/-- Decidability of `TopBlockCovers`. -/
instance instDecidableRelTopBlockCovers (n : ℕ) : DecidableRel (TopBlockCovers n) := fun _ _ ↦
  decidable_of_iff _ topBlockCovers_iff.symm

/-- A bottom-isolated block `A` covers a distinct bottom-isolated block `B` if two points of `A`
strictly surround every point of `B`. -/
def BottomBlockCovers (n : ℕ) (A B : Finset (Fin (2 * n))) : Prop :=
  IsBottomIsolatedBlock n A ∧ IsBottomIsolatedBlock n B ∧ A ≠ B ∧
    ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∀ b ∈ B, a₁ < b ∧ b < a₂

@[simp] theorem bottomBlockCovers_iff {n : ℕ} {A B : Finset (Fin (2 * n))} :
    BottomBlockCovers n A B ↔ IsBottomIsolatedBlock n A ∧ IsBottomIsolatedBlock n B ∧ A ≠ B ∧
      ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∀ b ∈ B, a₁ < b ∧ b < a₂ := by rfl

/-- Decidability of `BottomBlockCovers`. -/
instance instDecidableRelBottomBlockCovers (n : ℕ) : DecidableRel (BottomBlockCovers n) :=
  fun _ _ ↦ decidable_of_iff _ bottomBlockCovers_iff.symm

/-- Combined covering relation on isolated blocks (`TopBlockCovers` or `BottomBlockCovers`). -/
def BlockCovers (n : ℕ) (A B : Finset (Fin (2 * n))) : Prop :=
  TopBlockCovers n A B ∨ BottomBlockCovers n A B

@[simp] theorem blockCovers_iff {n : ℕ} {A B : Finset (Fin (2 * n))} :
    BlockCovers n A B ↔ TopBlockCovers n A B ∨ BottomBlockCovers n A B := by rfl

/-- Decidability of `BlockCovers`. -/
instance instDecidableRelBlockCovers (n : ℕ) : DecidableRel (BlockCovers n) := fun _ _ ↦
  decidable_of_iff _ blockCovers_iff.symm

/-- Whenever `BlockCovers n A B`, the index span of `B` is strictly smaller than that of `A`. -/
theorem span_lt_of_blockCovers {n : ℕ} {A B : Finset (Fin (2 * n))} (h : BlockCovers n A B) :
    ∃ (hA : A.Nonempty) (hB : B.Nonempty),
      (B.max' hB).val - (B.min' hB).val < (A.max' hA).val - (A.min' hA).val := by
  have haux (hA : A.Nonempty) (hB : B.Nonempty)
      (hex : ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∀ b ∈ B, a₁ < b ∧ b < a₂) :
      (B.max' hB).val - (B.min' hB).val < (A.max' hA).val - (A.min' hA).val := by
    obtain ⟨a₁, ha₁, a₂, ha₂, hbtwn⟩ := hex
    have := Finset.min'_le A a₁ ha₁; have := Finset.le_max' A a₂ ha₂
    have : a₁.val < (B.min' hB).val := (hbtwn _ (Finset.min'_mem B hB)).1
    have : (B.max' hB).val < a₂.val := (hbtwn _ (Finset.max'_mem B hB)).2
    have := Finset.min'_le B _ (Finset.max'_mem B hB); omega
  exact h.elim (fun ⟨hA, hB, _, hex⟩ ↦ ⟨hA.1, hB.1, haux hA.1 hB.1 hex⟩)
    (fun ⟨hA, hB, _, hex⟩ ↦ ⟨hA.1, hB.1, haux hA.1 hB.1 hex⟩)

/-- `BlockCovers n` is irreflexive. -/
theorem not_blockCovers_self (n : ℕ) (A : Finset (Fin (2 * n))) : ¬ BlockCovers n A A := fun h ↦ by
  obtain ⟨_, _, hlt⟩ := span_lt_of_blockCovers h; omega

/-- Every partition with `0 < isolatedBlockCount π` contains an isolated block `L` that does not
cover any block of `π`. -/
theorem exists_uncovered_isolated_block {n : ℕ} {π : SingletonFreeNoncrossingPartition (2 * n)}
    (hpos : 0 < isolatedBlockCount π) :
    ∃ L ∈ π.1.1.parts, (IsTopIsolatedBlock n L ∨ IsBottomIsolatedBlock n L) ∧
      ∀ B ∈ π.1.1.parts, ¬ BlockCovers n L B := by
  let S := π.1.1.parts.filter fun B ↦ IsBottomIsolatedBlock n B ∨ IsTopIsolatedBlock n B
  let span (B : Finset (Fin (2 * n))) : ℕ :=
    if h : B.Nonempty then (B.max' h).val - (B.min' h).val else 0
  obtain ⟨L, hLS, hmin⟩ := S.exists_min_image span (Finset.card_pos.mp hpos)
  obtain ⟨hLp, hLiso⟩ := Finset.mem_filter.mp hLS
  refine ⟨L, hLp, hLiso.symm, fun B hBp hcov ↦ ?_⟩
  obtain ⟨hLne, hBne, hlt⟩ := span_lt_of_blockCovers hcov
  have hle := hmin B (Finset.mem_filter.mpr ⟨hBp,
    hcov.elim (fun h ↦ Or.inr h.2.1) (fun h ↦ Or.inl h.2.1)⟩)
  simp only [span, hLne, hBne, ↓reduceDIte] at hle; omega

private theorem eq_Icc_min_max_of_no_btwn {m : ℕ} (π : SingletonFreeNoncrossingPartition m)
    {L : Finset (Fin m)} (hL : L ∈ π.1.1.parts) (hne : L.Nonempty)
    (hno : ∀ B ∈ π.1.1.parts, B ≠ L → ¬ ∀ b ∈ B, L.min' hne < b ∧ b < L.max' hne) :
    L.min' hne < L.max' hne ∧ L = Finset.Icc (L.min' hne) (L.max' hne) := by
  refine ⟨lt_of_le_of_ne (Finset.min'_le L _ (Finset.max'_mem L hne)) fun heq ↦ ?_,
    le_antisymm (fun x hx ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le L x hx, Finset.le_max' L x hx⟩)
      fun z hz ↦ ?_⟩
  · have hcard := Finset.card_le_card (s := L) (t := {L.min' hne}) fun x hx ↦
      Finset.mem_singleton.mpr (le_antisymm ((Finset.le_max' L x hx).trans heq.symm.le)
        (Finset.min'_le L x hx))
    have := π.two_le_card hL; rw [Finset.card_singleton] at hcard; omega
  · by_contra hzL; rw [Finset.mem_Icc] at hz
    have hminL := Finset.min'_mem L hne; have hmaxL := Finset.max'_mem L hne
    have huz : L.min' hne < z := lt_of_le_of_ne hz.1 fun h ↦ hzL (h ▸ hminL)
    have hzv : z < L.max' hne := lt_of_le_of_ne hz.2 fun h ↦ hzL (h ▸ hmaxL)
    have hBp : π.1.1.part z ∈ π.1.1.parts := π.1.1.part_mem.mpr (Finset.mem_univ z)
    have hzB : z ∈ π.1.1.part z := π.1.1.mem_part_self.mpr (Finset.mem_univ z)
    have hBL : π.1.1.part z ≠ L := fun h ↦ hzL (h ▸ hzB)
    refine hno _ hBp hBL fun b hb ↦ ?_
    have hbL : b ∉ L := fun h ↦
      hBL (π.1.1.disjoint.elim hBp hL (Finset.not_disjoint_iff.mpr ⟨b, hb, h⟩))
    exact ⟨lt_of_not_ge fun hle ↦ hBL (Finpartition.isNoncrossing_iff.mp π.1.2 _ hBp L hL
        b hb _ hminL z hzB _ hmaxL (lt_of_le_of_ne hle fun h ↦ hbL (h ▸ hminL)) huz hzv),
      lt_of_not_ge fun hge ↦ hBL (Finpartition.isNoncrossing_iff.mp π.1.2 L hL _ hBp
        _ hminL z hzB _ hmaxL b hb huz hzv (lt_of_le_of_ne hge fun h ↦ hbL (h ▸ hmaxL))).symm⟩

/-- Every top-isolated block `L ∈ π.1.1.parts` that covers no top-isolated block is a consecutive
top interval `(Finset.Icc i j).image (topPt n)` for some `i < j`. -/
theorem eq_image_topPt_Icc_of_uncovered_top {n : ℕ}
    {π : SingletonFreeNoncrossingPartition (2 * n)} {L : Finset (Fin (2 * n))}
    (hLp : L ∈ π.1.1.parts) (hLtop : IsTopIsolatedBlock n L)
    (huncov : ∀ B ∈ π.1.1.parts, ¬ TopBlockCovers n L B) :
    ∃ i j : Fin n, i < j ∧ L = (Finset.Icc i j).image (topPt n) := by
  let hne := π.1.1.nonempty_of_mem_parts hLp
  let u := L.min' hne; let v := L.max' hne
  have hun : n ≤ u.val := hLtop.2 u (Finset.min'_mem L hne)
  obtain ⟨hlt, hLIcc⟩ := eq_Icc_min_max_of_no_btwn π hLp hne fun B hBp hBL hb ↦ huncov B hBp
    ⟨hLtop, ⟨π.1.1.nonempty_of_mem_parts hBp, fun b hbm ↦ by
      have : u.val < b.val := (hb b hbm).1; omega⟩, hBL.symm,
     u, Finset.min'_mem L hne, v, Finset.max'_mem L hne, hb⟩
  have huv : u.val < v.val := hlt
  refine ⟨⟨2 * n - 1 - v.val, by omega⟩, ⟨2 * n - 1 - u.val, by omega⟩,
    by rw [Fin.lt_def]; dsimp; omega,
    hLIcc.trans ((image_topPt_Icc n _ _).trans (by congr 1 <;> (ext; simp [u, v]; omega))).symm⟩

/-- Every bottom-isolated block `L ∈ π.1.1.parts` that covers no bottom-isolated block is a
consecutive bottom interval `(Finset.Icc i j).image (bottomPt n)` for some `i < j`. -/
theorem eq_image_bottomPt_Icc_of_uncovered_bottom {n : ℕ}
    {π : SingletonFreeNoncrossingPartition (2 * n)} {L : Finset (Fin (2 * n))}
    (hLp : L ∈ π.1.1.parts) (hLbot : IsBottomIsolatedBlock n L)
    (huncov : ∀ B ∈ π.1.1.parts, ¬ BottomBlockCovers n L B) :
    ∃ i j : Fin n, i < j ∧ L = (Finset.Icc i j).image (bottomPt n) := by
  let hne := π.1.1.nonempty_of_mem_parts hLp
  let u := L.min' hne; let v := L.max' hne
  have hvn : v.val < n := hLbot.2 v (Finset.max'_mem L hne)
  obtain ⟨hlt, hLIcc⟩ := eq_Icc_min_max_of_no_btwn π hLp hne fun B hBp hBL hb ↦ huncov B hBp
    ⟨hLbot, ⟨π.1.1.nonempty_of_mem_parts hBp, fun b hbm ↦ by
      have : b.val < v.val := (hb b hbm).2; omega⟩, hBL.symm,
     u, Finset.min'_mem L hne, v, Finset.max'_mem L hne, hb⟩
  have huv : u.val < v.val := hlt
  exact ⟨⟨u.val, lt_trans huv hvn⟩, ⟨v.val, hvn⟩, huv,
    hLIcc.trans ((image_bottomPt_Icc n _ _).trans (by congr 1 <;> (ext; simp [u, v]))).symm⟩

/-! ### 4. Merging Adjacent Blocks and Strict Isolated-Block Reduction -/

private theorem not_cross_union {m : ℕ} {P : Finpartition (Finset.univ : Finset (Fin m))}
    (hP : P.IsNoncrossing) {A B D : Finset (Fin m)} (hA : A ∈ P.parts) (hB : B ∈ P.parts)
    (hD : D ∈ P.parts) (hDA : D ≠ A) (hDB : D ≠ B) {p q x₁ x₂ y₁ y₂ : Fin m}
    (hp : p ∈ A) (hq : q ∈ B) (hx₁ : x₁ ∈ A) (hx₂ : x₂ ∈ B) (hy₁ : y₁ ∈ D) (hy₂ : y₂ ∈ D)
    (hsep : ∀ z ∈ D, z < p ∧ z < q ∨ p < z ∧ q < z)
    (h1 : x₁ < y₁) (h2 : y₁ < x₂) (h3 : y₂ < x₁ ∨ x₂ < y₂) : False := by
  have nc := Finpartition.isNoncrossing_iff.mp hP
  rcases hsep y₁ hy₁ with ⟨hy₁p, -⟩ | ⟨-, hqy₁⟩ <;> rcases h3 with h3 | h3
  · exact hDA (nc D hD A hA y₂ hy₂ x₁ hx₁ y₁ hy₁ p hp h3 h1 hy₁p)
  · exact (hsep y₂ hy₂).elim
      (fun ⟨_, hy₂q⟩ ↦ hDB (nc D hD B hB y₁ hy₁ x₂ hx₂ y₂ hy₂ q hq h2 h3 hy₂q))
      (fun ⟨hpy₂, _⟩ ↦ hDA (nc A hA D hD x₁ hx₁ y₁ hy₁ p hp y₂ hy₂ h1 hy₁p hpy₂).symm)
  · exact (hsep y₂ hy₂).elim
      (fun ⟨_, hy₂q⟩ ↦ hDB (nc D hD B hB y₂ hy₂ q hq y₁ hy₁ x₂ hx₂ hy₂q hqy₁ h2))
      (fun ⟨hpy₂, _⟩ ↦ hDA (nc A hA D hD p hp y₂ hy₂ x₁ hx₁ y₁ hy₁ hpy₂ h3 h1).symm)
  · exact hDB (nc B hB D hD q hq y₁ hy₁ x₂ hx₂ y₂ hy₂ hqy₁ h2 h3).symm

/-- Merge two blocks `L` and `M` of `π` containing consecutive boundary points. -/
def mergeBlocks {m : ℕ} (π : SingletonFreeNoncrossingPartition m) {L M : Finset (Fin m)}
    (hL : L ∈ π.1.1.parts) (hM : M ∈ π.1.1.parts)
    (hadj : ∃ u ∈ L, ∃ v ∈ M, u.val + 1 = v.val ∨ v.val + 1 = u.val) :
    SingletonFreeNoncrossingPartition m :=
  mkSFNC (insert (L ∪ M) ((π.1.1.parts.erase L).erase M))
    (fun X hX Y hY z hzX hzY ↦ by
      simp only [Finset.mem_insert, Finset.mem_erase] at hX hY
      rcases hX with rfl | ⟨hXM, hXL, hXp⟩ <;> rcases hY with rfl | ⟨hYM, hYL, hYp⟩
      · rfl
      · exfalso; rcases Finset.mem_union.mp hzX with hz | hz
        · exact hYL (π.1.1.disjoint.elim hYp hL (Finset.not_disjoint_iff.mpr ⟨z, hzY, hz⟩))
        · exact hYM (π.1.1.disjoint.elim hYp hM (Finset.not_disjoint_iff.mpr ⟨z, hzY, hz⟩))
      · exfalso; rcases Finset.mem_union.mp hzY with hz | hz
        · exact hXL (π.1.1.disjoint.elim hXp hL (Finset.not_disjoint_iff.mpr ⟨z, hzX, hz⟩))
        · exact hXM (π.1.1.disjoint.elim hXp hM (Finset.not_disjoint_iff.mpr ⟨z, hzX, hz⟩))
      · exact π.1.1.disjoint.elim hXp hYp (Finset.not_disjoint_iff.mpr ⟨z, hzX, hzY⟩))
    (fun z ↦ by
      by_cases hzL : π.1.1.part z = L
      · exact ⟨L ∪ M, Finset.mem_insert_self _ _,
          Finset.mem_union_left _ (hzL ▸ π.1.1.mem_part_self.mpr (Finset.mem_univ z))⟩
      · by_cases hzM : π.1.1.part z = M
        · exact ⟨L ∪ M, Finset.mem_insert_self _ _,
            Finset.mem_union_right _ (hzM ▸ π.1.1.mem_part_self.mpr (Finset.mem_univ z))⟩
        · exact ⟨π.1.1.part z, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨hzM, Finset.mem_erase.mpr ⟨hzL, π.1.1.part_mem.mpr (Finset.mem_univ z)⟩⟩),
            π.1.1.mem_part_self.mpr (Finset.mem_univ z)⟩)
    (fun X hX ↦ by
      rcases Finset.mem_insert.mp hX with rfl | hX
      · exact le_trans (π.two_le_card hL) (Finset.card_le_card Finset.subset_union_left)
      · exact π.two_le_card (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hX)))
    (fun X hX Y hY a ha b hb c hc d hd hab hbc hcd ↦ by
      obtain ⟨u, huL, v, hvM, huv⟩ := hadj
      have hkill {D : Finset (Fin m)} (hDp : D ∈ π.1.1.parts) (hDL : D ≠ L) (hDM : D ≠ M)
          {x₁ x₂ y₁ y₂ : Fin m} (hx₁ : x₁ ∈ L ∪ M) (hx₂ : x₂ ∈ L ∪ M) (hy₁ : y₁ ∈ D) (hy₂ : y₂ ∈ D)
          (h1 : x₁ < y₁) (h2 : y₁ < x₂) (h3 : y₂ < x₁ ∨ x₂ < y₂) : False := by
        have hs (z : Fin m) (hzD : z ∈ D) : z < u ∧ z < v ∨ u < z ∧ v < z := by
          have : z.val ≠ u.val := fun h ↦ hDL (π.1.1.disjoint.elim hDp hL
            (Finset.not_disjoint_iff.mpr ⟨z, hzD, Fin.ext h ▸ huL⟩))
          have : z.val ≠ v.val := fun h ↦ hDM (π.1.1.disjoint.elim hDp hM
            (Finset.not_disjoint_iff.mpr ⟨z, hzD, Fin.ext h ▸ hvM⟩))
          simp only [Fin.lt_def]; omega
        rcases Finset.mem_union.mp hx₁ with ha' | ha' <;>
          rcases Finset.mem_union.mp hx₂ with hc' | hc'
        · exact not_cross_union π.1.2 hL hL hDp hDL hDL huL huL ha' hc' hy₁ hy₂
            (fun z hz ↦ (hs z hz).imp (fun h ↦ ⟨h.1, h.1⟩) (fun h ↦ ⟨h.1, h.1⟩)) h1 h2 h3
        · exact not_cross_union π.1.2 hL hM hDp hDL hDM huL hvM ha' hc' hy₁ hy₂ hs h1 h2 h3
        · exact not_cross_union π.1.2 hM hL hDp hDM hDL hvM huL ha' hc' hy₁ hy₂
            (fun z hz ↦ (hs z hz).imp And.symm And.symm) h1 h2 h3
        · exact not_cross_union π.1.2 hM hM hDp hDM hDM hvM hvM ha' hc' hy₁ hy₂
            (fun z hz ↦ (hs z hz).imp (fun h ↦ ⟨h.2, h.2⟩) (fun h ↦ ⟨h.2, h.2⟩)) h1 h2 h3
      simp only [Finset.mem_insert, Finset.mem_erase] at hX hY
      rcases hX with rfl | ⟨hXM, hXL, hXp⟩ <;> rcases hY with rfl | ⟨hYM, hYL, hYp⟩
      · rfl
      · exact (hkill hYp hYL hYM ha hc hb hd hab hbc (Or.inr hcd)).elim
      · exact (hkill hXp hXL hXM hb hd hc ha hbc hcd (Or.inl hab)).elim
      · exact Finpartition.isNoncrossing_iff.mp π.1.2 X hXp Y hYp a ha b hb c hc d hd hab hbc hcd)

@[simp] theorem parts_mergeBlocks {m : ℕ} (π : SingletonFreeNoncrossingPartition m)
    {L M : Finset (Fin m)} (hL : L ∈ π.1.1.parts) (hM : M ∈ π.1.1.parts)
    (hadj : ∃ u ∈ L, ∃ v ∈ M, u.val + 1 = v.val ∨ v.val + 1 = u.val) :
    (mergeBlocks π hL hM hadj).1.1.parts =
      insert (L ∪ M) ((π.1.1.parts.erase L).erase M) := by rfl

private theorem union_notMem_erase_erase {m : ℕ} (π : SingletonFreeNoncrossingPartition m)
    {L M : Finset (Fin m)} (hL : L ∈ π.1.1.parts) :
    L ∪ M ∉ (π.1.1.parts.erase L).erase M := fun h ↦ by
  obtain ⟨hneL, hp⟩ := Finset.mem_erase.mp (Finset.mem_erase.mp h).2
  obtain ⟨x, hxL⟩ := π.1.1.nonempty_of_mem_parts hL
  exact hneL (π.1.1.disjoint.elim hp hL
    (Finset.not_disjoint_iff.mpr ⟨x, Finset.mem_union_left _ hxL, hxL⟩))

/-- Merging two distinct adjacent blocks decreases the total block count by `1`. -/
theorem card_parts_mergeBlocks {m : ℕ} (π : SingletonFreeNoncrossingPartition m)
    {L M : Finset (Fin m)} (hL : L ∈ π.1.1.parts) (hM : M ∈ π.1.1.parts) (hLM : L ≠ M)
    (hadj : ∃ u ∈ L, ∃ v ∈ M, u.val + 1 = v.val ∨ v.val + 1 = u.val) :
    (mergeBlocks π hL hM hadj).1.1.parts.card + 1 = π.1.1.parts.card := by
  rw [parts_mergeBlocks, Finset.card_insert_of_notMem (union_notMem_erase_erase π hL),
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hLM.symm, hM⟩), Finset.card_erase_of_mem hL]
  have h2 : 2 ≤ π.1.1.parts.card := by
    rw [← Finset.card_pair hLM]; refine Finset.card_le_card fun X hX ↦ ?_
    exact (Finset.mem_insert.mp hX).elim (· ▸ hL) (fun h ↦ Finset.mem_singleton.mp h ▸ hM)
  omega

/-- Merging two blocks of an `IsAllCrossing` partition preserves `IsAllCrossing`. -/
theorem isAllCrossing_mergeBlocks {n : ℕ} {π : SingletonFreeNoncrossingPartition (2 * n)}
    (hall : IsAllCrossing π) {L M : Finset (Fin (2 * n))} (hL : L ∈ π.1.1.parts)
    (hM : M ∈ π.1.1.parts)
    (hadj : ∃ u ∈ L, ∃ v ∈ M, u.val + 1 = v.val ∨ v.val + 1 = u.val) :
    IsAllCrossing (mergeBlocks π hL hM hadj) := by
  rw [isAllCrossing_iff, parts_mergeBlocks]; intro X hX
  rcases Finset.mem_insert.mp hX with rfl | hX
  · obtain ⟨⟨x, hx, hxlt⟩, ⟨y, hy, hyle⟩⟩ := isAllCrossing_iff.mp hall L hL
    exact ⟨⟨x, Finset.mem_union_left _ hx, hxlt⟩, ⟨y, Finset.mem_union_left _ hy, hyle⟩⟩
  · exact isAllCrossing_iff.mp hall X (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hX))

/-- Merging an isolated block `L` with any adjacent block `M ≠ L` strictly decreases
`isolatedBlockCount`. -/
theorem isolatedBlockCount_mergeBlocks_lt {n : ℕ} (π : SingletonFreeNoncrossingPartition (2 * n))
    {L M : Finset (Fin (2 * n))} (hL : L ∈ π.1.1.parts) (hM : M ∈ π.1.1.parts) (hLM : L ≠ M)
    (hadj : ∃ u ∈ L, ∃ v ∈ M, u.val + 1 = v.val ∨ v.val + 1 = u.val)
    (hLiso : IsBottomIsolatedBlock n L ∨ IsTopIsolatedBlock n L) :
    isolatedBlockCount (mergeBlocks π hL hM hadj) < isolatedBlockCount π := by
  let P (B : Finset (Fin (2 * n))) : Prop := IsBottomIsolatedBlock n B ∨ IsTopIsolatedBlock n B
  let rest := (π.1.1.parts.erase L).erase M
  have hparts : π.1.1.parts = insert L (insert M rest) := by
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hLM.symm, hM⟩), Finset.insert_erase hL]
  have hMnot : M ∉ rest := Finset.notMem_erase M _
  have hUnot : L ∪ M ∉ rest := union_notMem_erase_erase π hL
  have hrhs : (π.1.1.parts.filter P).card = 1 + ((insert M rest).filter P).card := by
    rw [hparts, Finset.filter_insert, ite_eq_left_iff.mpr fun h ↦ (h hLiso).elim,
      Finset.card_insert_of_notMem (fun h ↦ by
        have := Finset.mem_of_mem_filter _ h; simp [rest, hLM] at this), add_comm]
  change ((insert (L ∪ M) rest).filter P).card < (π.1.1.parts.filter P).card
  rw [hrhs, Finset.filter_insert, Finset.filter_insert]
  by_cases hMiso : P M
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hMiso).elim,
      Finset.card_insert_of_notMem (fun h ↦ hMnot (Finset.mem_of_mem_filter _ h))]
    split_ifs
    · rw [Finset.card_insert_of_notMem (fun h ↦ hUnot (Finset.mem_of_mem_filter _ h))]; omega
    · omega
  · have hUnotP : ¬ P (L ∪ M) := by
      obtain ⟨⟨x, hx, hxlt⟩, ⟨y, hy, hyle⟩⟩ :=
        (not_isolated_iff_isCrossingBlock (π.1.1.nonempty_of_mem_parts hM)).mp hMiso
      exact (not_isolated_iff_isCrossingBlock ((π.1.1.nonempty_of_mem_parts hL).mono
        Finset.subset_union_left)).mpr
        ⟨⟨x, Finset.mem_union_right _ hx, hxlt⟩, ⟨y, Finset.mem_union_right _ hy, hyle⟩⟩
    rw [ite_eq_right_iff.mpr fun h ↦ (hMiso h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hUnotP h).elim]; omega

/-- Merge a contiguous interval block `L = Finset.Icc a b` (`a ≤ b`) with `π.1.1.part z` for an
immediately adjacent boundary element `z`. -/
def mergeIntervalBlock {m : ℕ} (π : SingletonFreeNoncrossingPartition m) {L : Finset (Fin m)}
    (hL : L ∈ π.1.1.parts) {a b z : Fin m} (hab : a ≤ b) (hLIcc : L = Finset.Icc a b)
    (hz : z.val + 1 = a.val ∨ b.val + 1 = z.val) : SingletonFreeNoncrossingPartition m :=
  mergeBlocks π hL (π.1.1.part_mem.mpr (Finset.mem_univ z))
    (hz.elim (fun hza ↦ ⟨a, hLIcc ▸ Finset.left_mem_Icc.mpr hab, z,
        π.1.1.mem_part_self.mpr (Finset.mem_univ z), Or.inr hza⟩)
      (fun hbz ↦ ⟨b, hLIcc ▸ Finset.right_mem_Icc.mpr hab, z,
        π.1.1.mem_part_self.mpr (Finset.mem_univ z), Or.inl hbz⟩))

@[simp] theorem parts_mergeIntervalBlock {m : ℕ} (π : SingletonFreeNoncrossingPartition m)
    {L : Finset (Fin m)} (hL : L ∈ π.1.1.parts) {a b z : Fin m} (hab : a ≤ b)
    (hLIcc : L = Finset.Icc a b) (hz : z.val + 1 = a.val ∨ b.val + 1 = z.val) :
    (mergeIntervalBlock π hL hab hLIcc hz).1.1.parts =
      insert (L ∪ π.1.1.part z) ((π.1.1.parts.erase L).erase (π.1.1.part z)) := by rfl

/-- Merging an uncovered top-isolated interval `L = (Finset.Icc i j).image (topPt n)` (`i < j`)
with its clockwise neighbor strictly decreases `isolatedBlockCount`. -/
theorem exists_merge_of_uncovered_top {n : ℕ} (π : SingletonFreeNoncrossingPartition (2 * n))
    {L : Finset (Fin (2 * n))} (hL : L ∈ π.1.1.parts) {i j : Fin n} (hij : i < j)
    (hLimg : L = (Finset.Icc i j).image (topPt n)) :
    ∃ M ∈ π.1.1.parts, M ≠ L ∧ ∃ π' : SingletonFreeNoncrossingPartition (2 * n),
      π'.1.1.parts = insert (L ∪ M) ((π.1.1.parts.erase L).erase M) ∧
        isolatedBlockCount π' < isolatedBlockCount π := by
  have hilt : i.val < j.val := hij
  let z : Fin (2 * n) := ⟨(topPt n j).val - 1, by simp; omega⟩
  have hLIcc : L = Finset.Icc (topPt n j) (topPt n i) := hLimg.trans (image_topPt_Icc n i j)
  have hML : π.1.1.part z ≠ L := fun h ↦ by
    have hzL : z ∈ L := h ▸ π.1.1.mem_part_self.mpr (Finset.mem_univ z)
    rw [hLIcc, Finset.mem_Icc, Fin.le_def] at hzL; simp [z] at hzL; omega
  have hLtop : IsTopIsolatedBlock n L := ⟨⟨topPt n i, hLimg ▸ Finset.mem_image_of_mem _
    (Finset.left_mem_Icc.mpr hij.le)⟩, fun x hx ↦ by
      rw [hLimg] at hx; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx; exact le_topPt n s⟩
  exact ⟨π.1.1.part z, π.1.1.part_mem.mpr (Finset.mem_univ z), hML,
    mergeIntervalBlock π hL (topPt_strictAnti n hij).le hLIcc (Or.inl (by simp [z]; omega)), rfl,
    isolatedBlockCount_mergeBlocks_lt π hL _ hML.symm _ (Or.inr hLtop)⟩

/-- Merging an uncovered bottom-isolated interval `L = (Finset.Icc i j).image (bottomPt n)`
(`i < j`) with its counterclockwise neighbor strictly decreases `isolatedBlockCount`. -/
theorem exists_merge_of_uncovered_bottom {n : ℕ} (π : SingletonFreeNoncrossingPartition (2 * n))
    {L : Finset (Fin (2 * n))} (hL : L ∈ π.1.1.parts) {i j : Fin n} (hij : i < j)
    (hLimg : L = (Finset.Icc i j).image (bottomPt n)) :
    ∃ M ∈ π.1.1.parts, M ≠ L ∧ ∃ π' : SingletonFreeNoncrossingPartition (2 * n),
      π'.1.1.parts = insert (L ∪ M) ((π.1.1.parts.erase L).erase M) ∧
        isolatedBlockCount π' < isolatedBlockCount π := by
  have hilt : i.val < j.val := hij
  let z : Fin (2 * n) := ⟨(bottomPt n j).val + 1, by simp; omega⟩
  have hLIcc : L = Finset.Icc (bottomPt n i) (bottomPt n j) :=
    hLimg.trans (image_bottomPt_Icc n i j)
  have hML : π.1.1.part z ≠ L := fun h ↦ by
    have hzL : z ∈ L := h ▸ π.1.1.mem_part_self.mpr (Finset.mem_univ z)
    rw [hLIcc, Finset.mem_Icc, Fin.le_def, Fin.le_def] at hzL; simp [z] at hzL
  have hLbot : IsBottomIsolatedBlock n L := ⟨⟨bottomPt n i, hLimg ▸ Finset.mem_image_of_mem _
    (Finset.left_mem_Icc.mpr hij.le)⟩, fun x hx ↦ by
      rw [hLimg] at hx; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx; exact bottomPt_lt n s⟩
  exact ⟨π.1.1.part z, π.1.1.part_mem.mpr (Finset.mem_univ z), hML,
    mergeIntervalBlock π hL (bottomPt_strictMono n hij).le hLIcc (Or.inr rfl), rfl,
    isolatedBlockCount_mergeBlocks_lt π hL _ hML.symm _ (Or.inl hLbot)⟩

/-! ### 5. All-Crossing Leftmost Block Decomposition -/

/-- When `2 ≤ n` and `π` has only one block, `π = generatorPartition n 0 (n - 1)`. -/
theorem eq_generatorPartition_of_card_parts_eq_one {n : ℕ} (h2 : 2 ≤ n)
    (π : SingletonFreeNoncrossingPartition (2 * n)) (hcard : π.1.1.parts.card = 1) :
    π = generatorPartition n ⟨0, by omega⟩ ⟨n - 1, by omega⟩
      (by rw [Fin.lt_def]; dsimp only; omega) := by
  apply SingletonFreeNoncrossingPartition.ext; apply Finpartition.ext
  have hne : (Finset.univ : Finset (Fin (2 * n))) ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [(Finpartition.card_parts_eq_one_iff hne).mp hcard, Finpartition.parts_top hne,
    parts_generatorPartition]
  have hIcc : Finset.Icc (⟨0, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ = Finset.univ := by
    ext k; simp only [Finset.mem_Icc, Fin.le_def, Finset.mem_univ, iff_true]; omega
  have hcentral : generatorCentralBlock n ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = Finset.univ := by
    ext x; rw [mem_generatorCentralBlock_iff_col, hIcc]; simp
  simp [hIcc, hcentral]

private theorem mem_leftmostUnion_iff {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) (z : Fin (2 * n)) :
    z ∈ (Finset.univ.filter (fun i : Fin n ↦ i.val < b)).image (bottomPt n) ∪
        (Finset.univ.filter (fun i : Fin n ↦ i.val < a)).image (topPt n) ↔
      z.val < b ∨ 2 * n - a ≤ z.val := by
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  refine ⟨fun h ↦ h.elim
    (fun ⟨i, hi, hz⟩ ↦ Or.inl (by rw [← hz]; simp [(Finset.mem_filter.mp hi).2]))
    (fun ⟨i, hi, hz⟩ ↦ Or.inr (by have := (Finset.mem_filter.mp hi).2; rw [← hz]; simp; omega)), ?_⟩
  exact fun h ↦ h.elim
    (fun h ↦ Or.inl ⟨⟨z.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, by ext; simp⟩)
    (fun h ↦ Or.inr ⟨⟨2 * n - 1 - z.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by ext; simp; omega⟩)

/-- In any all-crossing partition of order `n ≥ 1`, `topPt n 0` lies in the block of
`bottomPt n 0`. -/
theorem topPt_zero_mem_part_bottomPt_zero {n : ℕ} (hn : 1 ≤ n)
    {π : SingletonFreeNoncrossingPartition (2 * n)} (hall : IsAllCrossing π) :
    topPt n ⟨0, hn⟩ ∈ π.1.1.part (bottomPt n ⟨0, hn⟩) := by
  let b0 := bottomPt n ⟨0, hn⟩; let t0 := topPt n ⟨0, hn⟩
  by_contra hnot
  have hLp : π.1.1.part b0 ∈ π.1.1.parts := π.1.1.part_mem.mpr (Finset.mem_univ _)
  have hRp : π.1.1.part t0 ∈ π.1.1.parts := π.1.1.part_mem.mpr (Finset.mem_univ _)
  have hLR : π.1.1.part b0 ≠ π.1.1.part t0 := fun h ↦
    hnot (h ▸ π.1.1.mem_part_self.mpr (Finset.mem_univ _))
  obtain ⟨_, ⟨y, hy, hyn⟩⟩ := isAllCrossing_iff.mp hall _ hLp
  obtain ⟨⟨x, hx, hxn⟩, _⟩ := isAllCrossing_iff.mp hall _ hRp
  have hxb : b0 < x := by
    rw [Fin.lt_def]; simp only [b0, bottomPt_val]
    exact Nat.pos_of_ne_zero fun h0 ↦ hLR (π.1.1.disjoint.elim hLp hRp
      (Finset.not_disjoint_iff.mpr ⟨x, (show x = b0 by ext; simp [b0, h0]) ▸
        π.1.1.mem_part_self.mpr (Finset.mem_univ _), hx⟩))
  have hyt : y < t0 := lt_of_le_of_ne (by rw [Fin.le_def]; simp [t0]; omega)
    fun heq ↦ hnot (show t0 ∈ π.1.1.part b0 from heq ▸ hy)
  exact hLR (Finpartition.isNoncrossing_iff.mp π.1.2 _ hLp _ hRp
    b0 (π.1.1.mem_part_self.mpr (Finset.mem_univ _)) x hx y hy
    t0 (π.1.1.mem_part_self.mpr (Finset.mem_univ _)) hxb (by rw [Fin.lt_def]; omega) hyt)

/-- In an all-crossing partition `π` with `2 ≤ n` and `2 ≤ π.1.1.parts.card`, the leftmost block
`L := π.1.1.part (bottomPt n 0)` is the union of the first `b` bottom points and first `a` top
points (`1 ≤ a < n`, `1 ≤ b < n`), and `M := π.1.1.part (bottomPt n b)` satisfies `M ≠ L` and
`topPt n a ∈ M`. -/
theorem exists_leftmost_allCrossing_intervals {n : ℕ} (h2 : 2 ≤ n)
    {π : SingletonFreeNoncrossingPartition (2 * n)} (hall : IsAllCrossing π)
    (hparts : 2 ≤ π.1.1.parts.card) :
    let L := π.1.1.part (bottomPt n ⟨0, by omega⟩)
    ∃ (a b : ℕ) (ha : a < n) (hb : b < n), 1 ≤ a ∧ 1 ≤ b ∧
      L = (Finset.univ.filter (fun i : Fin n ↦ i.val < b)).image (bottomPt n) ∪
        (Finset.univ.filter (fun i : Fin n ↦ i.val < a)).image (topPt n) ∧
      π.1.1.part (bottomPt n ⟨b, hb⟩) ≠ L ∧
      topPt n ⟨a, ha⟩ ∈ π.1.1.part (bottomPt n ⟨b, hb⟩) := by
  intro L
  let b0 := bottomPt n ⟨0, by omega⟩; let t0 := topPt n ⟨0, by omega⟩
  have hb0L : b0 ∈ L := π.1.1.mem_part_self.mpr (Finset.mem_univ _)
  have ht0L : t0 ∈ L := topPt_zero_mem_part_bottomPt_zero (by omega) hall
  have hLp : L ∈ π.1.1.parts := π.1.1.part_mem.mpr (Finset.mem_univ _)
  let Lbot := L.filter (fun x ↦ x.val < n); let Ltop := L.filter (fun x ↦ n ≤ x.val)
  have hLbot_ne : Lbot.Nonempty := ⟨b0, Finset.mem_filter.mpr ⟨hb0L, bottomPt_lt n _⟩⟩
  have hLtop_ne : Ltop.Nonempty := ⟨t0, Finset.mem_filter.mpr ⟨ht0L, le_topPt n _⟩⟩
  let xmax := Lbot.max' hLbot_ne; let ymin := Ltop.min' hLtop_ne
  have hxmaxL := Finset.mem_filter.mp (Finset.max'_mem Lbot hLbot_ne)
  have hyminL := Finset.mem_filter.mp (Finset.min'_mem Ltop hLtop_ne)
  have hbot_conv (z : Fin (2 * n)) (hz : z.val ≤ xmax.val) : z ∈ L := by
    by_contra hzL
    have hzx : z < xmax := lt_of_le_of_ne (Fin.le_def.mpr hz) fun h ↦ hzL (h ▸ hxmaxL.1)
    have hBp : π.1.1.part z ∈ π.1.1.parts := π.1.1.part_mem.mpr (Finset.mem_univ z)
    have hBL : π.1.1.part z ≠ L := fun h ↦ hzL (h ▸ π.1.1.mem_part_self.mpr (Finset.mem_univ z))
    obtain ⟨_, ⟨w, hw, hwn⟩⟩ := isAllCrossing_iff.mp hall _ hBp
    have hwt : w < t0 := lt_of_le_of_ne (by rw [Fin.le_def]; simp [t0]; omega)
      fun h ↦ hBL (π.1.1.disjoint.elim hBp hLp (Finset.not_disjoint_iff.mpr ⟨w, hw, h ▸ ht0L⟩))
    exact hBL (Finpartition.isNoncrossing_iff.mp π.1.2 _ hBp L hLp
      z (π.1.1.mem_part_self.mpr (Finset.mem_univ z)) xmax hxmaxL.1 w hw t0 ht0L
      hzx (by rw [Fin.lt_def]; omega) hwt)
  have htop_conv (z : Fin (2 * n)) (hz : ymin.val ≤ z.val) : z ∈ L := by
    by_contra hzL
    have hyz : ymin < z := lt_of_le_of_ne (Fin.le_def.mpr hz) fun h ↦ hzL (h.symm ▸ hyminL.1)
    have hBp : π.1.1.part z ∈ π.1.1.parts := π.1.1.part_mem.mpr (Finset.mem_univ z)
    have hBL : π.1.1.part z ≠ L := fun h ↦ hzL (h ▸ π.1.1.mem_part_self.mpr (Finset.mem_univ z))
    obtain ⟨⟨w, hw, hwn⟩, _⟩ := isAllCrossing_iff.mp hall _ hBp
    have hbw : b0 < w := lt_of_le_of_ne (by rw [Fin.le_def]; simp [b0])
      fun h ↦ hBL (π.1.1.disjoint.elim hBp hLp (Finset.not_disjoint_iff.mpr ⟨w, hw, h.symm ▸ hb0L⟩))
    exact hBL (Finpartition.isNoncrossing_iff.mp π.1.2 L hLp _ hBp
      b0 hb0L w hw ymin hyminL.1 z (π.1.1.mem_part_self.mpr (Finset.mem_univ z))
      hbw (by rw [Fin.lt_def]; omega) hyz).symm
  obtain ⟨D₀, hD₀p, hD₀L⟩ : ∃ D ∈ π.1.1.parts, D ≠ L := by
    by_contra hallL; push Not at hallL
    have hle := Finset.card_le_card (fun D hD ↦ Finset.mem_singleton.mpr (hallL D hD))
    rw [Finset.card_singleton] at hle; omega
  obtain ⟨⟨xd, hxd, hxdn⟩, ⟨yd, hyd, hydn⟩⟩ := isAllCrossing_iff.mp hall D₀ hD₀p
  have : xmax.val < xd.val := lt_of_not_ge fun hle ↦
    hD₀L (π.1.1.disjoint.elim hD₀p hLp (Finset.not_disjoint_iff.mpr ⟨xd, hxd, hbot_conv xd hle⟩))
  have : yd.val < ymin.val := lt_of_not_ge fun hle ↦
    hD₀L (π.1.1.disjoint.elim hD₀p hLp (Finset.not_disjoint_iff.mpr ⟨yd, hyd, htop_conv yd hle⟩))
  let b : ℕ := xmax.val + 1; let a : ℕ := 2 * n - ymin.val
  have hb : b < n := by omega
  have ha : a < n := by omega
  have hLeq (z : Fin (2 * n)) : z ∈ L ↔ z.val < b ∨ 2 * n - a ≤ z.val :=
    ⟨fun hz ↦ by
      by_cases hlt : z.val < n
      · have hle := Fin.le_def.mp (Finset.le_max' Lbot z (Finset.mem_filter.mpr ⟨hz, hlt⟩))
        exact Or.inl (by omega)
      · have hge :=
          Fin.le_def.mp (Finset.min'_le Ltop z (Finset.mem_filter.mpr ⟨hz, not_lt.mp hlt⟩))
        exact Or.inr (by omega),
     fun h ↦ h.elim (fun h ↦ hbot_conv z (by omega)) (fun h ↦ htop_conv z (by omega))⟩
  let u₀ := bottomPt n ⟨b, hb⟩; let v₀ := topPt n ⟨a, ha⟩
  have hu₀L : u₀ ∉ L := by rw [hLeq]; simp [u₀]; omega
  have hv₀L : v₀ ∉ L := by rw [hLeq]; simp [v₀]; omega
  have hMp : π.1.1.part u₀ ∈ π.1.1.parts := π.1.1.part_mem.mpr (Finset.mem_univ _)
  have hML : π.1.1.part u₀ ≠ L := fun h ↦ hu₀L (h ▸ π.1.1.mem_part_self.mpr (Finset.mem_univ _))
  refine ⟨a, b, ha, hb, by omega, by omega,
    by ext z; rw [hLeq, mem_leftmostUnion_iff ha.le hb.le], hML, ?_⟩
  by_contra hv₀M
  have hVp : π.1.1.part v₀ ∈ π.1.1.parts := π.1.1.part_mem.mpr (Finset.mem_univ _)
  have hVL : π.1.1.part v₀ ≠ L := fun h ↦ hv₀L (h ▸ π.1.1.mem_part_self.mpr (Finset.mem_univ _))
  have hMV : π.1.1.part u₀ ≠ π.1.1.part v₀ := fun h ↦
    hv₀M (h ▸ π.1.1.mem_part_self.mpr (Finset.mem_univ _))
  obtain ⟨_, ⟨ym, hym, hymn⟩⟩ := isAllCrossing_iff.mp hall _ hMp
  obtain ⟨⟨xv, hxv, hxvn⟩, _⟩ := isAllCrossing_iff.mp hall _ hVp
  have : ¬ (ym.val < b ∨ 2 * n - a ≤ ym.val) := fun h ↦
    hML (π.1.1.disjoint.elim hMp hLp (Finset.not_disjoint_iff.mpr ⟨ym, hym, (hLeq ym).mpr h⟩))
  have : ¬ (xv.val < b ∨ 2 * n - a ≤ xv.val) := fun h ↦
    hVL (π.1.1.disjoint.elim hVp hLp (Finset.not_disjoint_iff.mpr ⟨xv, hxv, (hLeq xv).mpr h⟩))
  have hux : u₀ < xv := lt_of_le_of_ne (by rw [Fin.le_def]; simp [u₀]; omega) fun h ↦
    hMV (π.1.1.disjoint.elim hMp hVp
      (Finset.not_disjoint_iff.mpr ⟨xv, h ▸ π.1.1.mem_part_self.mpr (Finset.mem_univ _), hxv⟩))
  have hyv : ym < v₀ := lt_of_le_of_ne (by rw [Fin.le_def]; simp [v₀]; omega)
    fun h ↦ hv₀M (show v₀ ∈ π.1.1.part u₀ from h ▸ hym)
  exact hMV (Finpartition.isNoncrossing_iff.mp π.1.2 _ hMp _ hVp
    u₀ (π.1.1.mem_part_self.mpr (Finset.mem_univ _)) xv hxv ym hym
    v₀ (π.1.1.mem_part_self.mpr (Finset.mem_univ _)) hux (by rw [Fin.lt_def]; omega) hyv)

private def midEmb {n c : ℕ} (hc : c ≤ n) (x : Fin (2 * (n - c))) : Fin (2 * n) :=
  ⟨c + x.val, by omega⟩

private theorem midEmb_strictMono {n c : ℕ} (hc : c ≤ n) : StrictMono (midEmb hc) := fun _ _ h ↦ by
  change c + _ < c + _; have : _ < _ := h; omega

private theorem midEmb_eq_finCongr_shiftMid {n c : ℕ} (hc : c ≤ n)
    (h : 2 * (c + (n - c)) = 2 * n) (x : Fin (2 * (n - c))) :
    finCongr h (shiftMid c (n - c) x) = midEmb hc x := by ext; simp [midEmb]

private theorem exists_mid_prepend {n c : ℕ} (hc : c ≤ n) (h : 2 * (c + (n - c)) = 2 * n)
    (S : Finset (Finset (Fin (2 * n))))
    (hsub : ∀ B ∈ S, 2 ≤ B.card ∧ ∀ z ∈ B, c ≤ z.val ∧ z.val < 2 * n - c)
    (hdisj : ∀ A ∈ S, ∀ B ∈ S, ∀ z ∈ A, z ∈ B → A = B)
    (hcov : ∀ z : Fin (2 * n), c ≤ z.val ∧ z.val < 2 * n - c → ∃ B ∈ S, z ∈ B)
    (hnc : ∀ B₁ ∈ S, ∀ B₂ ∈ S, ∀ a ∈ B₁, ∀ b ∈ B₂, ∀ c' ∈ B₁, ∀ d ∈ B₂,
      a < b → b < c' → c' < d → B₁ = B₂)
    (hcross : ∀ B ∈ S, IsCrossingBlock n B) :
    ∃ π_right : SingletonFreeNoncrossingPartition (2 * (n - c)),
      IsAllCrossing π_right ∧
      ((prependStrandsPartition c (n - c) π_right).congr h).1.1.parts =
        S ∪ ((Finset.univ : Finset (Fin n)).filter (fun r ↦ r.val < c)).image
          (fun r ↦ ({bottomPt n r, topPt n r} : Finset (Fin (2 * n)))) := by
  let pre (B : Finset (Fin (2 * n))) : Finset (Fin (2 * (n - c))) :=
    Finset.univ.filter (fun x ↦ midEmb hc x ∈ B)
  have himg {B} (hBS : B ∈ S) : (pre B).image (midEmb hc) = B := by
    ext z; simp only [pre, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, hx, hzx⟩ ↦ hzx ▸ hx, fun hz ↦ ?_⟩
    obtain ⟨h1, h2⟩ := (hsub B hBS).2 z hz
    exact ⟨⟨z.val - c, by omega⟩, by convert hz; ext; simp [midEmb]; omega,
      by ext; simp [midEmb]; omega⟩
  let π_right : SingletonFreeNoncrossingPartition (2 * (n - c)) :=
    mkSFNC (S.image pre)
      (fun X hX Y hY x hxX hxY ↦ by
        obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hX
        obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hY
        exact congrArg pre (hdisj B₁ hB₁ B₂ hB₂ _ (Finset.mem_filter.mp hxX).2
          (Finset.mem_filter.mp hxY).2))
      (fun x ↦ by
        obtain ⟨B, hBS, hxB⟩ := hcov (midEmb hc x) ⟨by simp [midEmb], by simp [midEmb]; omega⟩
        exact ⟨pre B, Finset.mem_image.mpr ⟨B, hBS, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxB⟩⟩)
      (fun X hX ↦ by
        obtain ⟨B, hBS, rfl⟩ := Finset.mem_image.mp hX
        have hcard : B.card = (pre B).card := by
          conv_lhs => rw [← himg hBS]
          exact Finset.card_image_of_injective _ (midEmb_strictMono hc).injective
        have := (hsub B hBS).1; omega)
      (fun X hX Y hY a ha b hb c' hc' d hd h1 h2 h3 ↦ by
        obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hX
        obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hY
        have sm := midEmb_strictMono hc
        exact congrArg pre (hnc B₁ hB₁ B₂ hB₂ _ (Finset.mem_filter.mp ha).2
          _ (Finset.mem_filter.mp hb).2 _ (Finset.mem_filter.mp hc').2
          _ (Finset.mem_filter.mp hd).2 (sm h1) (sm h2) (sm h3)))
  have hparts_eq : ((prependStrandsPartition c (n - c) π_right).congr h).1.1.parts =
      S ∪ ((Finset.univ : Finset (Fin n)).filter (fun r ↦ r.val < c)).image
        (fun r ↦ ({bottomPt n r, topPt n r} : Finset (Fin (2 * n)))) := by
    rw [SingletonFreeNoncrossingPartition.parts_congr, parts_prependStrandsPartition,
      Finset.image_union]; congr 1
    · change ((S.image pre).image _).image _ = S
      rw [Finset.image_image, Finset.image_image]
      have hrt {B} (hBS : B ∈ S) :
          Finset.image (finCongr h) (Finset.image (shiftMid c (n - c)) (pre B)) = B := by
        rw [Finset.image_image]
        exact (Finset.image_congr fun x _ ↦ midEmb_eq_finCongr_shiftMid hc h x).trans (himg hBS)
      ext B; simp only [Finset.mem_image, Function.comp_apply]
      exact ⟨fun ⟨B', hB'S, heq⟩ ↦ (hrt hB'S ▸ heq) ▸ hB'S, fun hBS ↦ ⟨B, hBS, hrt hBS⟩⟩
    · rw [Finset.image_image]; ext X
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply, Finset.image_insert, Finset.image_singleton]
      have hbot (r : Fin c) : finCongr h (bottomPt (c + (n - c)) ⟨r.val, by omega⟩) =
          bottomPt n ⟨r.val, by omega⟩ := by ext; simp
      have htop (r : Fin c) : finCongr h (topPt (c + (n - c)) ⟨r.val, by omega⟩) =
          topPt n ⟨r.val, by omega⟩ := by ext; simp; omega
      exact ⟨fun ⟨r, hr⟩ ↦ ⟨⟨r.val, by omega⟩, r.isLt, by rw [← hr, hbot r, htop r]⟩,
        fun ⟨r, hr, hX⟩ ↦ ⟨⟨r.val, hr⟩, by rw [← hX, hbot ⟨r.val, hr⟩, htop ⟨r.val, hr⟩]⟩⟩
  refine ⟨π_right, ?_, hparts_eq⟩
  rw [← isAllCrossing_prependStrandsPartition_iff c (n - c), isAllCrossing_iff]; intro B hB
  have hB' : B.image (finCongr h) ∈
      ((prependStrandsPartition c (n - c) π_right).congr h).1.1.parts := by
    rw [SingletonFreeNoncrossingPartition.parts_congr]; exact Finset.mem_image_of_mem _ hB
  rw [hparts_eq, Finset.mem_union, Finset.mem_image] at hB'
  obtain ⟨⟨x, hx, hxlt⟩, ⟨y, hy, hyle⟩⟩ : IsCrossingBlock n (B.image (finCongr h)) :=
    hB'.elim (hcross _) fun ⟨r, _, hB'⟩ ↦ hB' ▸
      ⟨⟨bottomPt n r, by simp, bottomPt_lt n r⟩, ⟨topPt n r, by simp, le_topPt n r⟩⟩
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx; obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
  simp only [finCongr_apply, Fin.val_cast] at hxlt hyle
  exact ⟨⟨x', hx', by omega⟩, ⟨y', hy', by omega⟩⟩

private theorem exists_mid_prepend_insert_extra {n a b c : ℕ} (hc : c ≤ n) (hcb : c ≤ b)
    (hca : c ≤ a) (hcongr : 2 * (c + (n - c)) = 2 * n)
    {π : SingletonFreeNoncrossingPartition (2 * n)} (hall : IsAllCrossing π)
    {L M extra : Finset (Fin (2 * n))} (hLp : L ∈ π.1.1.parts) (hMp : M ∈ π.1.1.parts)
    (hML : M ≠ L) (hLmem : ∀ z : Fin (2 * n), z ∈ L ↔ z.val < b ∨ 2 * n - a ≤ z.val)
    (hextra_sub : ∀ z ∈ extra, ¬ (b ≤ z.val ∧ z.val < 2 * n - a) ∧ c ≤ z.val ∧ z.val < 2 * n - c)
    (hmid_cov : ∀ z : Fin (2 * n), c ≤ z.val ∧ z.val < 2 * n - c →
      (b ≤ z.val ∧ z.val < 2 * n - a) ∨ z ∈ extra)
    {p : Fin (2 * n)} (hpM : p ∈ M)
    (hsep : ∀ D ∈ π.1.1.parts, D ≠ L → D ≠ M → ∀ y ∈ D, ∀ e ∈ extra,
      y < p ∧ p < e ∨ e < p ∧ p < y) :
    ∃ π_right : SingletonFreeNoncrossingPartition (2 * (n - c)),
      IsAllCrossing π_right ∧
      ((prependStrandsPartition c (n - c) π_right).congr hcongr).1.1.parts =
        insert (M ∪ extra) ((π.1.1.parts.erase L).erase M) ∪
          ((Finset.univ : Finset (Fin n)).filter (fun r ↦ r.val < c)).image
            (fun r ↦ ({bottomPt n r, topPt n r} : Finset (Fin (2 * n)))) := by
  have hnotL {B} (hBp : B ∈ π.1.1.parts) (hBL : B ≠ L) (z : Fin (2 * n)) (hz : z ∈ B) :
      b ≤ z.val ∧ z.val < 2 * n - a := by
    have hzL : z ∉ L := fun h ↦
      hBL (π.1.1.disjoint.elim hBp hLp (Finset.not_disjoint_iff.mpr ⟨z, hz, h⟩))
    rw [hLmem] at hzL; omega
  have hrep {x} (hx : x ∈ M ∪ extra) : ∃ x' ∈ M, ∀ {D}, D ∈ π.1.1.parts → D ≠ L → D ≠ M →
      ∀ y ∈ D, (x < y → x' < y) ∧ (y < x → y < x') :=
    (Finset.mem_union.mp hx).elim (fun hxM ↦ ⟨x, hxM, fun _ _ _ _ _ ↦ ⟨id, id⟩⟩) fun hxE ↦
      ⟨p, hpM, fun hDp hDL hDM y hy ↦ (hsep _ hDp hDL hDM y hy x hxE).elim
        (fun ⟨hyp, hpx⟩ ↦ ⟨fun hxy ↦ (lt_asymm hxy (hyp.trans hpx)).elim, fun _ ↦ hyp⟩)
        (fun ⟨hxp, hpy⟩ ↦ ⟨fun _ ↦ hpy, fun hyx ↦ (lt_asymm hyx (hxp.trans hpy)).elim⟩)⟩
  refine exists_mid_prepend hc hcongr (insert (M ∪ extra) ((π.1.1.parts.erase L).erase M))
    (fun B hB ↦ ?_) (fun X hX Y hY z hzX hzY ↦ ?_) (fun z hz ↦ ?_)
    (fun B₁ hB₁ B₂ hB₂ x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ h1 h2 h3 ↦ ?_) (fun B hB ↦ ?_)
  · rcases Finset.mem_insert.mp hB with rfl | hB
    · refine ⟨le_trans (π.two_le_card hMp) (Finset.card_le_card Finset.subset_union_left),
        fun z hz ↦ (Finset.mem_union.mp hz).elim (fun hzM ↦ ?_) (fun hzE ↦ (hextra_sub z hzE).2)⟩
      obtain ⟨h1, h2⟩ := hnotL hMp hML z hzM; omega
    · obtain ⟨hBL, hBp⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_erase hB)
      exact ⟨π.two_le_card hBp, fun z hz ↦ by obtain ⟨h1, h2⟩ := hnotL hBp hBL z hz; omega⟩
  · simp only [Finset.mem_insert, Finset.mem_erase] at hX hY
    rcases hX with rfl | ⟨hXM, hXL, hXp⟩ <;> rcases hY with rfl | ⟨hYM, hYL, hYp⟩
    · rfl
    · exact ((Finset.mem_union.mp hzX).elim
        (fun hzM ↦ hYM (π.1.1.disjoint.elim hYp hMp (Finset.not_disjoint_iff.mpr ⟨z, hzY, hzM⟩)))
        (fun hzE ↦ (hextra_sub z hzE).1 (hnotL hYp hYL z hzY))).elim
    · exact ((Finset.mem_union.mp hzY).elim
        (fun hzM ↦ hXM (π.1.1.disjoint.elim hXp hMp (Finset.not_disjoint_iff.mpr ⟨z, hzX, hzM⟩)))
        (fun hzE ↦ (hextra_sub z hzE).1 (hnotL hXp hXL z hzX))).elim
    · exact π.1.1.disjoint.elim hXp hYp (Finset.not_disjoint_iff.mpr ⟨z, hzX, hzY⟩)
  · rcases hmid_cov z hz with hmid | hzE
    · by_cases hzM : π.1.1.part z = M
      · exact ⟨M ∪ extra, Finset.mem_insert_self _ _,
          Finset.mem_union_left _ (hzM ▸ π.1.1.mem_part_self.mpr (Finset.mem_univ z))⟩
      · have hzL : π.1.1.part z ≠ L := fun h ↦ by
          have := h ▸ π.1.1.mem_part_self.mpr (Finset.mem_univ z); rw [hLmem] at this; omega
        exact ⟨π.1.1.part z, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨hzM, Finset.mem_erase.mpr ⟨hzL, π.1.1.part_mem.mpr (Finset.mem_univ z)⟩⟩),
          π.1.1.mem_part_self.mpr (Finset.mem_univ z)⟩
    · exact ⟨M ∪ extra, Finset.mem_insert_self _ _, Finset.mem_union_right _ hzE⟩
  · simp only [Finset.mem_insert, Finset.mem_erase] at hB₁ hB₂
    rcases hB₁ with rfl | ⟨h₁M, h₁L, h₁p⟩ <;> rcases hB₂ with rfl | ⟨h₂M, h₂L, h₂p⟩
    · rfl
    · obtain ⟨x₁', hx₁', h₁'⟩ := hrep hx₁; obtain ⟨x₂', hx₂', h₂'⟩ := hrep hx₂
      exact (h₂M (Finpartition.isNoncrossing_iff.mp π.1.2 M hMp B₂ h₂p x₁' hx₁' y₁ hy₁ x₂' hx₂'
        y₂ hy₂ ((h₁' h₂p h₂L h₂M y₁ hy₁).1 h1) ((h₂' h₂p h₂L h₂M y₁ hy₁).2 h2)
        ((h₂' h₂p h₂L h₂M y₂ hy₂).1 h3)).symm).elim
    · obtain ⟨y₁', hy₁', h₁'⟩ := hrep hy₁; obtain ⟨y₂', hy₂', h₂'⟩ := hrep hy₂
      exact (h₁M (Finpartition.isNoncrossing_iff.mp π.1.2 B₁ h₁p M hMp x₁ hx₁ y₁' hy₁' x₂ hx₂
        y₂' hy₂' ((h₁' h₁p h₁L h₁M x₁ hx₁).2 h1) ((h₁' h₁p h₁L h₁M x₂ hx₂).1 h2)
        ((h₂' h₁p h₁L h₁M x₂ hx₂).2 h3))).elim
    · exact Finpartition.isNoncrossing_iff.mp π.1.2 B₁ h₁p B₂ h₂p x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂
        h1 h2 h3
  · rcases Finset.mem_insert.mp hB with rfl | hB
    · obtain ⟨⟨x, hx, hxlt⟩, ⟨y, hy, hyle⟩⟩ := isAllCrossing_iff.mp hall M hMp
      exact ⟨⟨x, Finset.mem_union_left _ hx, hxlt⟩, ⟨y, Finset.mem_union_left _ hy, hyle⟩⟩
    · exact isAllCrossing_iff.mp hall B (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hB))

/-- **All-crossing leftmost block decomposition, Case `a = b`**: replacing `L` by `a` vertical
strands yields `(prependStrandsPartition a (n - a) π_right).congr _`, and when `a = 1`, `π`
itself equals `(prependStrandsPartition 1 (n - 1) π_right).congr _`. -/
theorem allCrossing_decomp_eq {n a : ℕ} (han : a < n) (hcongr : 2 * (a + (n - a)) = 2 * n)
    {π : SingletonFreeNoncrossingPartition (2 * n)} (hall : IsAllCrossing π)
    (hL : π.1.1.part (bottomPt n ⟨0, by omega⟩) =
      (Finset.univ.filter (fun i : Fin n ↦ i.val < a)).image (bottomPt n) ∪
        (Finset.univ.filter (fun i : Fin n ↦ i.val < a)).image (topPt n)) :
    let L := π.1.1.part (bottomPt n ⟨0, by omega⟩)
    ∃ π_right : SingletonFreeNoncrossingPartition (2 * (n - a)),
      IsAllCrossing π_right ∧
      ((prependStrandsPartition a (n - a) π_right).congr hcongr).1.1.parts =
        π.1.1.parts.erase L ∪
          ((Finset.univ : Finset (Fin n)).filter (fun r ↦ r.val < a)).image
            (fun r ↦ ({bottomPt n r, topPt n r} : Finset (Fin (2 * n)))) ∧
      (a = 1 → π = (prependStrandsPartition a (n - a) π_right).congr hcongr) := by
  intro L
  have hLp : L ∈ π.1.1.parts := π.1.1.part_mem.mpr (Finset.mem_univ _)
  have hLmem (z : Fin (2 * n)) : z ∈ L ↔ z.val < a ∨ 2 * n - a ≤ z.val := by
    rw [show L = _ from hL, mem_leftmostUnion_iff han.le han.le]
  obtain ⟨π_right, hall_r, hparts_eq⟩ := exists_mid_prepend han.le hcongr (π.1.1.parts.erase L)
    (fun B hB ↦ ⟨π.two_le_card (Finset.mem_of_mem_erase hB), fun z hz ↦ by
      have hzL : z ∉ L := fun h ↦ (Finset.mem_erase.mp hB).1 (π.1.1.disjoint.elim
        (Finset.mem_of_mem_erase hB) hLp (Finset.not_disjoint_iff.mpr ⟨z, hz, h⟩))
      rw [hLmem] at hzL; omega⟩)
    (fun A hA B hB z hzA hzB ↦ π.1.1.disjoint.elim (Finset.mem_of_mem_erase hA)
      (Finset.mem_of_mem_erase hB) (Finset.not_disjoint_iff.mpr ⟨z, hzA, hzB⟩))
    (fun z hz ↦ ⟨π.1.1.part z, Finset.mem_erase.mpr ⟨fun h ↦ by
      have hzL := h ▸ π.1.1.mem_part_self.mpr (Finset.mem_univ z); rw [hLmem] at hzL; omega,
      π.1.1.part_mem.mpr (Finset.mem_univ z)⟩, π.1.1.mem_part_self.mpr (Finset.mem_univ z)⟩)
    (fun B₁ hB₁ B₂ hB₂ ↦ Finpartition.isNoncrossing_iff.mp π.1.2
      B₁ (Finset.mem_of_mem_erase hB₁) B₂ (Finset.mem_of_mem_erase hB₂))
    (fun B hB ↦ isAllCrossing_iff.mp hall B (Finset.mem_of_mem_erase hB))
  refine ⟨π_right, hall_r, hparts_eq, fun ha_one ↦ ?_⟩
  apply SingletonFreeNoncrossingPartition.ext; apply Finpartition.ext
  have hfilt : (Finset.univ : Finset (Fin n)).filter (fun r ↦ r.val < a) = {⟨0, by omega⟩} := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]; omega
  have hL1 : L = {bottomPt n ⟨0, by omega⟩, topPt n ⟨0, by omega⟩} := by
    rw [show L = _ from hL, hfilt]; simp
  rw [hparts_eq, hfilt, Finset.image_singleton, ← hL1, Finset.union_singleton,
    Finset.insert_erase hLp]

/-- **All-crossing leftmost block decomposition, Case `b < a`**: merging `L` and `M` yields an
`IsAllCrossing` partition `π'` with one fewer block, and replacing `L` by `b` vertical strands
while moving `{topPt n k | b ≤ k < a}` into `M` yields
`(prependStrandsPartition b (n - b) π_right).congr _`. -/
theorem allCrossing_decomp_bottom_lt_top {n a b : ℕ} (hb1 : 1 ≤ b) (hba : b < a) (han : a < n)
    (hcongr : 2 * (b + (n - b)) = 2 * n)
    {π : SingletonFreeNoncrossingPartition (2 * n)} (hall : IsAllCrossing π)
    (hL : π.1.1.part (bottomPt n ⟨0, by omega⟩) =
      (Finset.univ.filter (fun i : Fin n ↦ i.val < b)).image (bottomPt n) ∪
        (Finset.univ.filter (fun i : Fin n ↦ i.val < a)).image (topPt n))
    (hML : π.1.1.part (bottomPt n ⟨b, by omega⟩) ≠ π.1.1.part (bottomPt n ⟨0, by omega⟩))
    (htopM : topPt n ⟨a, han⟩ ∈ π.1.1.part (bottomPt n ⟨b, by omega⟩)) :
    let L := π.1.1.part (bottomPt n ⟨0, by omega⟩)
    let M := π.1.1.part (bottomPt n ⟨b, by omega⟩)
    let extraTop := (Finset.univ.filter (fun k : Fin n ↦ b ≤ k.val ∧ k.val < a)).image (topPt n)
    (∃ π' : SingletonFreeNoncrossingPartition (2 * n),
      IsAllCrossing π' ∧
      π'.1.1.parts = insert (L ∪ M) ((π.1.1.parts.erase L).erase M) ∧
      π'.1.1.parts.card + 1 = π.1.1.parts.card) ∧
    (∃ π_right : SingletonFreeNoncrossingPartition (2 * (n - b)),
      IsAllCrossing π_right ∧
      ((prependStrandsPartition b (n - b) π_right).congr hcongr).1.1.parts =
        insert (M ∪ extraTop) ((π.1.1.parts.erase L).erase M) ∪
          ((Finset.univ : Finset (Fin n)).filter (fun r ↦ r.val < b)).image
            (fun r ↦ ({bottomPt n r, topPt n r} : Finset (Fin (2 * n))))) := by
  intro L M extraTop
  have hLp : L ∈ π.1.1.parts := π.1.1.part_mem.mpr (Finset.mem_univ _)
  have hMp : M ∈ π.1.1.parts := π.1.1.part_mem.mpr (Finset.mem_univ _)
  have hLmem (z : Fin (2 * n)) : z ∈ L ↔ z.val < b ∨ 2 * n - a ≤ z.val := by
    rw [show L = _ from hL, mem_leftmostUnion_iff han.le (hba.trans han).le]
  have hadj : ∃ u ∈ L, ∃ v ∈ M, u.val + 1 = v.val ∨ v.val + 1 = u.val :=
    ⟨bottomPt n ⟨b - 1, by omega⟩, (hLmem _).mpr (Or.inl (by simp; omega)),
     bottomPt n ⟨b, by omega⟩, π.1.1.mem_part_self.mpr (Finset.mem_univ _), Or.inl (by simp; omega)⟩
  have hextra (z : Fin (2 * n)) : z ∈ extraTop ↔ 2 * n - a ≤ z.val ∧ z.val < 2 * n - b := by
    simp only [extraTop, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k, _, hz⟩ ↦ by rw [← hz]; simp; omega, fun _ ↦
      ⟨⟨2 * n - 1 - z.val, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, by ext; simp; omega⟩⟩
  refine ⟨⟨mergeBlocks π hLp hMp hadj, isAllCrossing_mergeBlocks hall hLp hMp hadj, rfl,
    card_parts_mergeBlocks π hLp hMp hML.symm hadj⟩,
    exists_mid_prepend_insert_extra (hba.trans han).le le_rfl hba.le hcongr hall hLp hMp hML hLmem
      (fun z hz ↦ by obtain ⟨_, _⟩ := (hextra z).mp hz; exact ⟨by omega, by omega, by omega⟩)
      (fun z hz ↦ by by_cases h : z.val < 2 * n - a
                     · exact Or.inl ⟨hz.1, h⟩
                     · exact Or.inr ((hextra z).mpr ⟨by omega, hz.2⟩))
      htopM fun D hDp hDL hDM y hy e he ↦ Or.inl ⟨lt_of_le_of_ne (by
        have hyL : y ∉ L := fun h ↦
          hDL (π.1.1.disjoint.elim hDp hLp (Finset.not_disjoint_iff.mpr ⟨y, hy, h⟩))
        rw [hLmem] at hyL; rw [Fin.le_def]; simp; omega) fun h ↦
          hDM (π.1.1.disjoint.elim hDp hMp (Finset.not_disjoint_iff.mpr ⟨y, hy, h ▸ htopM⟩)),
        by obtain ⟨_, _⟩ := (hextra e).mp he; rw [Fin.lt_def]; simp; omega⟩⟩

/-- **All-crossing leftmost block decomposition, Case `a < b`**: merging `L` and `M` yields an
`IsAllCrossing` partition `π'` with one fewer block, and replacing `L` by `a` vertical strands
while moving `{bottomPt n k | a ≤ k < b}` into `M` yields
`(prependStrandsPartition a (n - a) π_right).congr _`. -/
theorem allCrossing_decomp_top_lt_bottom {n a b : ℕ} (hab : a < b) (hbn : b < n)
    (hcongr : 2 * (a + (n - a)) = 2 * n)
    {π : SingletonFreeNoncrossingPartition (2 * n)} (hall : IsAllCrossing π)
    (hL : π.1.1.part (bottomPt n ⟨0, by omega⟩) =
      (Finset.univ.filter (fun i : Fin n ↦ i.val < b)).image (bottomPt n) ∪
        (Finset.univ.filter (fun i : Fin n ↦ i.val < a)).image (topPt n))
    (hML : π.1.1.part (bottomPt n ⟨b, hbn⟩) ≠ π.1.1.part (bottomPt n ⟨0, by omega⟩)) :
    let L := π.1.1.part (bottomPt n ⟨0, by omega⟩)
    let M := π.1.1.part (bottomPt n ⟨b, hbn⟩)
    let extraBot := (Finset.univ.filter (fun k : Fin n ↦ a ≤ k.val ∧ k.val < b)).image (bottomPt n)
    (∃ π' : SingletonFreeNoncrossingPartition (2 * n),
      IsAllCrossing π' ∧
      π'.1.1.parts = insert (L ∪ M) ((π.1.1.parts.erase L).erase M) ∧
      π'.1.1.parts.card + 1 = π.1.1.parts.card) ∧
    (∃ π_right : SingletonFreeNoncrossingPartition (2 * (n - a)),
      IsAllCrossing π_right ∧
      ((prependStrandsPartition a (n - a) π_right).congr hcongr).1.1.parts =
        insert (M ∪ extraBot) ((π.1.1.parts.erase L).erase M) ∪
          ((Finset.univ : Finset (Fin n)).filter (fun r ↦ r.val < a)).image
            (fun r ↦ ({bottomPt n r, topPt n r} : Finset (Fin (2 * n))))) := by
  intro L M extraBot
  have hLp : L ∈ π.1.1.parts := π.1.1.part_mem.mpr (Finset.mem_univ _)
  have hMp : M ∈ π.1.1.parts := π.1.1.part_mem.mpr (Finset.mem_univ _)
  have hu₀M : bottomPt n ⟨b, hbn⟩ ∈ M := π.1.1.mem_part_self.mpr (Finset.mem_univ _)
  have hLmem (z : Fin (2 * n)) : z ∈ L ↔ z.val < b ∨ 2 * n - a ≤ z.val := by
    rw [show L = _ from hL, mem_leftmostUnion_iff (hab.trans hbn).le hbn.le]
  have hadj : ∃ u ∈ L, ∃ v ∈ M, u.val + 1 = v.val ∨ v.val + 1 = u.val :=
    ⟨bottomPt n ⟨b - 1, by omega⟩, (hLmem _).mpr (Or.inl (by simp; omega)),
     bottomPt n ⟨b, hbn⟩, hu₀M, Or.inl (by simp; omega)⟩
  have hextra (z : Fin (2 * n)) : z ∈ extraBot ↔ a ≤ z.val ∧ z.val < b := by
    simp only [extraBot, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k, hk, hz⟩ ↦ by rw [← hz]; simpa using hk,
      fun ⟨h1, h2⟩ ↦ ⟨⟨z.val, lt_trans h2 hbn⟩, ⟨h1, h2⟩, by ext; simp⟩⟩
  refine ⟨⟨mergeBlocks π hLp hMp hadj, isAllCrossing_mergeBlocks hall hLp hMp hadj, rfl,
    card_parts_mergeBlocks π hLp hMp hML.symm hadj⟩,
    exists_mid_prepend_insert_extra (hab.trans hbn).le hab.le le_rfl hcongr hall hLp hMp hML hLmem
      (fun z hz ↦ by obtain ⟨_, _⟩ := (hextra z).mp hz; exact ⟨by omega, by omega, by omega⟩)
      (fun z hz ↦ by by_cases h : b ≤ z.val
                     · exact Or.inl ⟨h, hz.2⟩
                     · exact Or.inr ((hextra z).mpr ⟨hz.1, by omega⟩))
      hu₀M fun D hDp hDL hDM y hy e he ↦ Or.inr ⟨by
        obtain ⟨_, _⟩ := (hextra e).mp he; rw [Fin.lt_def]; simp; omega,
        lt_of_le_of_ne (by
          have hyL : y ∉ L := fun h ↦
            hDL (π.1.1.disjoint.elim hDp hLp (Finset.not_disjoint_iff.mpr ⟨y, hy, h⟩))
          rw [hLmem] at hyL; rw [Fin.le_def]; simp; omega) fun h ↦
          hDM (π.1.1.disjoint.elim hDp hMp (Finset.not_disjoint_iff.mpr ⟨y, hy, h.symm ▸ hu₀M⟩))⟩⟩

end Papers.arxiv_2401_06095
