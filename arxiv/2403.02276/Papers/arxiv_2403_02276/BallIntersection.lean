module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pat Devlin, Leo Douhovnikoff, "Diametric
   problem for permutations with the Ulam metric (optimal anticodes)", arXiv:2403.02276,
   https://arxiv.org/abs/2403.02276, DOI: https://doi.org/10.1016/j.jcta.2024.106002. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2403_02276.Basic

import PaperLib.Combinatorics.SimpleGraph.VertexCoverCount

/-!
# Deletion Ball Intersections and Near-Optimal Ulam Anticode Bounds

This module formalizes Theorems 1 and 2 of Devlin and Douhovnikoff on the intersection of two
deletion balls and the resulting near-optimal upper bound on $f_k(n)$:

1. **Relative rank and merge reconstruction** (`rankIn`,
   `del_eq_of_del_eq_of_image_rankIn_eq`): given `γ.del A`, `γ.del B`, and the ranks of `A \ B`
   within `(A \ B) ∪ (B \ A)`, the deleted permutation `γ.del (A ∩ B)` is uniquely determined.
2. **Combinatorial ball-intersection estimate** (`card_delBallInter_le_sum`):
   combining `SimpleGraph.card_vertexCoversOfCard_le` on `SimpleGraph.orderDisagreementGraph α β`
   with the merge-interleaving fiber bound yields `#(delBallInter α β k) ≤ ∑ j ≤ k,`
   `2 ^ k * (n - k).choose j * (k + j).choose j * k.choose j * (2 * j).choose j *`
   `n^{\underline{k - j}}`.
3. **Ball-intersection bound — Theorem 2** (`card_delBallInter_le_of_delDist_eq`,
   `card_delBallInter_le_factorial_div_of_delDist_eq`): there exists a universal constant `C ≥ 0`
   such that whenever `α.delDist β = k`,
   `#(delBallInter α β k) ≤ 2 ^ (k + C * k ^ (2 / 3)) * n^{\underline{k}}`.
4. **Main anticode bound — Theorem 1** (`maxDelAnticodeCard_bounds`,
   `maxDelAnticodeCard_bounds_div_factorial`): for all `k ≤ n`,
   `n^{\underline{k}} ≤ f_k(n) ≤ n^{\underline{k}} * 2 ^ (k + C * k ^ (2 / 3))`.
5. **Concrete `[Nontrivial]` witnesses** on `Equiv.Perm (Fin 3)` (`Section Witnesses`).

## Main declarations

- `rankIn`, `rankIn_def`, `rankIn_lt_card`, `rankIn_lt_rankIn_iff`, `injOn_rankIn`,
  `image_rankIn_eq_range`, `del_eq_of_del_eq_of_image_rankIn_eq`.
- `card_delBallInter_le_sum`.
- `card_delBallInter_le_of_delDist_eq`, `card_delBallInter_le_factorial_div_of_delDist_eq`.
- `maxDelAnticodeCard_bounds`, `maxDelAnticodeCard_bounds_div_factorial`.
- `rankIn_cycle3_witness`, `card_delBallInter_cycle3_one`.

## Source correspondence

Corresponds to `main.tex`, Section 1 (lines 104–118) and
Section 4 (lines 246–301):
- `\label{theorem:ball-intersection}` (`main.tex:113-118`, Section 4 `main.tex:246-301`) ↔
  `rankIn`, `del_eq_of_del_eq_of_image_rankIn_eq`, `card_delBallInter_le_sum`,
  `card_delBallInter_le_of_delDist_eq`, `card_delBallInter_le_factorial_div_of_delDist_eq`.
- `\label{theorem:main-bound}` (`main.tex:104-109`) ↔
  `maxDelAnticodeCard_bounds`, `maxDelAnticodeCard_bounds_div_factorial`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_02276

open Equiv.Perm

section RelativeRankAndMerge

/-- Zero-based relative position of symbol `x` among elements of `D` in the one-line order of
`γ : Equiv.Perm (Fin n)`, defined as the count of `z ∈ D` preceding `x` in `γ`. -/
def rankIn {n : ℕ} (D : Finset (Fin n)) (γ : Equiv.Perm (Fin n)) (x : Fin n) : ℕ :=
  (D.filter fun z ↦ γ.symm z < γ.symm x).card

/-- Definitional unfolding of `rankIn`. -/
lemma rankIn_def {n : ℕ} (D : Finset (Fin n)) (γ : Equiv.Perm (Fin n)) (x : Fin n) :
    rankIn D γ x = (D.filter fun z ↦ γ.symm z < γ.symm x).card := rfl

/-- For `x ∈ D`, `rankIn D γ x` is strictly smaller than `D.card`. -/
theorem rankIn_lt_card {n : ℕ} {D : Finset (Fin n)} (γ : Equiv.Perm (Fin n)) {x : Fin n}
    (hx : x ∈ D) : rankIn D γ x < D.card := by
  rw [rankIn_def]
  refine Finset.card_lt_card ⟨Finset.filter_subset _ D, fun hsub ↦ ?_⟩
  have hmem := Finset.mem_filter.mp (hsub hx)
  exact lt_irrefl _ hmem.2

/-- Relative rank on `D` strictly preserves the one-line position order of `γ`. -/
@[simp, grind =] theorem rankIn_lt_rankIn_iff {n : ℕ} {D : Finset (Fin n)}
    {γ : Equiv.Perm (Fin n)} {x y : Fin n} (hx : x ∈ D) (hy : y ∈ D) :
    rankIn D γ x < rankIn D γ y ↔ γ.symm x < γ.symm y := by
  have hmono : ∀ {a b : Fin n}, a ∈ D → γ.symm a < γ.symm b → rankIn D γ a < rankIn D γ b := by
    intro a b ha hab
    rw [rankIn_def, rankIn_def]
    refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
    · rcases Finset.mem_filter.mp hz with ⟨hzD, hza⟩
      exact Finset.mem_filter.mpr ⟨hzD, hza.trans hab⟩
    · have ha_mem : a ∈ D.filter fun z ↦ γ.symm z < γ.symm b := Finset.mem_filter.mpr ⟨ha, hab⟩
      have ha_self := Finset.mem_filter.mp (hsub ha_mem)
      exact lt_irrefl _ ha_self.2
  refine ⟨fun hlt ↦ ?_, hmono hx⟩
  rcases lt_trichotomy (γ.symm x) (γ.symm y) with hxy | heq | hyx
  · exact hxy
  · have hxy' : x = y := γ.symm.injective heq
    exact absurd (hxy' ▸ hlt) (lt_irrefl _)
  · exact absurd (lt_trans hlt (hmono hy hyx)) (lt_irrefl _)

/-- `rankIn D γ` is injective on `D`. -/
theorem injOn_rankIn {n : ℕ} (D : Finset (Fin n)) (γ : Equiv.Perm (Fin n)) :
    Set.InjOn (rankIn D γ) (D : Set (Fin n)) := by
  intro x hx y hy heq
  rcases lt_trichotomy (γ.symm x) (γ.symm y) with hxy | hxy | hyx
  · exact absurd heq (ne_of_lt ((rankIn_lt_rankIn_iff hx hy).mpr hxy))
  · exact γ.symm.injective hxy
  · exact absurd heq.symm (ne_of_lt ((rankIn_lt_rankIn_iff hy hx).mpr hyx))

/-- The image of `D` under `rankIn D γ` is `Finset.range D.card`. -/
@[simp, grind =] theorem image_rankIn_eq_range {n : ℕ} (D : Finset (Fin n))
    (γ : Equiv.Perm (Fin n)) : D.image (rankIn D γ) = Finset.range D.card := by
  refine Finset.eq_of_subset_of_card_le (fun r hr ↦ ?_) ?_
  · rcases Finset.mem_image.mp hr with ⟨x, hxD, rfl⟩
    exact Finset.mem_range.mpr (rankIn_lt_card γ hxD)
  · rw [Finset.card_range, Finset.card_image_of_injOn (injOn_rankIn D γ)]

private lemma eq_of_card_filter_lt_eq {R : Finset ℕ} {a b : ℕ} (ha : a ∈ R) (hb : b ∈ R)
    (hcard : (R.filter fun r ↦ r < a).card = (R.filter fun r ↦ r < b).card) : a = b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hlt : (R.filter fun r ↦ r < a).card < (R.filter fun r ↦ r < b).card := by
      refine Finset.card_lt_card ⟨fun r hr ↦ ?_, fun hsub ↦ ?_⟩
      · rcases Finset.mem_filter.mp hr with ⟨hrR, hra⟩
        exact Finset.mem_filter.mpr ⟨hrR, hra.trans hab⟩
      · have ha_mem : a ∈ R.filter fun r ↦ r < b := Finset.mem_filter.mpr ⟨ha, hab⟩
        exact lt_irrefl a (Finset.mem_filter.mp (hsub ha_mem)).2
    exact absurd hcard (ne_of_lt hlt)
  · rfl
  · have hlt : (R.filter fun r ↦ r < b).card < (R.filter fun r ↦ r < a).card := by
      refine Finset.card_lt_card ⟨fun r hr ↦ ?_, fun hsub ↦ ?_⟩
      · rcases Finset.mem_filter.mp hr with ⟨hrR, hrb⟩
        exact Finset.mem_filter.mpr ⟨hrR, hrb.trans hba⟩
      · have hb_mem : b ∈ R.filter fun r ↦ r < a := Finset.mem_filter.mpr ⟨hb, hba⟩
        exact lt_irrefl b (Finset.mem_filter.mp (hsub hb_mem)).2
    exact absurd hcard.symm (ne_of_lt hlt)

private lemma rankIn_eq_of_image_rankIn_eq {n : ℕ} {D S : Finset (Fin n)} (hSD : S ⊆ D)
    {γ₁ γ₂ : Equiv.Perm (Fin n)}
    (himg : S.image (rankIn D γ₁) = S.image (rankIn D γ₂))
    (hord : ∀ x y : Fin n, x ∈ S → y ∈ S → (γ₁.symm x < γ₁.symm y ↔ γ₂.symm x < γ₂.symm y)) :
    ∀ x ∈ S, rankIn D γ₁ x = rankIn D γ₂ x := by
  intro x hxS
  let R := S.image (rankIn D γ₁)
  have hinj₁ : Set.InjOn (rankIn D γ₁) (S : Set (Fin n)) :=
    (injOn_rankIn D γ₁).mono (by simpa using hSD)
  have hinj₂ : Set.InjOn (rankIn D γ₂) (S : Set (Fin n)) :=
    (injOn_rankIn D γ₂).mono (by simpa using hSD)
  have hfilter_eq : (S.filter fun z ↦ rankIn D γ₁ z < rankIn D γ₁ x) =
      (S.filter fun z ↦ rankIn D γ₂ z < rankIn D γ₂ x) := by
    ext z
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hzS, hlt⟩
      refine ⟨hzS, (rankIn_lt_rankIn_iff (hSD hzS) (hSD hxS)).mpr ?_⟩
      exact (hord z x hzS hxS).mp ((rankIn_lt_rankIn_iff (hSD hzS) (hSD hxS)).mp hlt)
    · rintro ⟨hzS, hlt⟩
      refine ⟨hzS, (rankIn_lt_rankIn_iff (hSD hzS) (hSD hxS)).mpr ?_⟩
      exact (hord z x hzS hxS).mpr ((rankIn_lt_rankIn_iff (hSD hzS) (hSD hxS)).mp hlt)
  have himg₁ : (S.filter fun z ↦ rankIn D γ₁ z < rankIn D γ₁ x).image (rankIn D γ₁) =
      R.filter fun r ↦ r < rankIn D γ₁ x := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, R]
    constructor
    · rintro ⟨z, ⟨hzS, hlt⟩, rfl⟩
      exact ⟨⟨z, hzS, rfl⟩, hlt⟩
    · rintro ⟨⟨z, hzS, rfl⟩, hlt⟩
      exact ⟨z, ⟨hzS, hlt⟩, rfl⟩
  have himg₂ : (S.filter fun z ↦ rankIn D γ₂ z < rankIn D γ₂ x).image (rankIn D γ₂) =
      R.filter fun r ↦ r < rankIn D γ₂ x := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, R, himg]
    constructor
    · rintro ⟨z, ⟨hzS, hlt⟩, rfl⟩
      exact ⟨⟨z, hzS, rfl⟩, hlt⟩
    · rintro ⟨⟨z, hzS, rfl⟩, hlt⟩
      exact ⟨z, ⟨hzS, hlt⟩, rfl⟩
  have hcard₁ : (R.filter fun r ↦ r < rankIn D γ₁ x).card =
      (S.filter fun z ↦ rankIn D γ₁ z < rankIn D γ₁ x).card := by
    rw [← himg₁]
    exact Finset.card_image_of_injOn (hinj₁.mono (by intro z hz; exact (Finset.mem_filter.mp hz).1))
  have hcard₂ : (R.filter fun r ↦ r < rankIn D γ₂ x).card =
      (S.filter fun z ↦ rankIn D γ₂ z < rankIn D γ₂ x).card := by
    rw [← himg₂]
    exact Finset.card_image_of_injOn (hinj₂.mono (by intro z hz; exact (Finset.mem_filter.mp hz).1))
  have hcard_eq : (R.filter fun r ↦ r < rankIn D γ₁ x).card =
      (R.filter fun r ↦ r < rankIn D γ₂ x).card := by
    rw [hcard₁, hcard₂, hfilter_eq]
  have hxR₁ : rankIn D γ₁ x ∈ R := Finset.mem_image_of_mem _ hxS
  have hxR₂ : rankIn D γ₂ x ∈ R := by
    dsimp only [R]
    rw [himg]
    exact Finset.mem_image_of_mem _ hxS
  exact eq_of_card_filter_lt_eq hxR₁ hxR₂ hcard_eq

/-- **Merge-interleaving reconstruction**: if `γ₁` and `γ₂` agree after deleting `A`, agree after
deleting `B`, and place `A \ B` in the same set of relative rank positions inside
`(A \ B) ∪ (B \ A)`, then `γ₁.del (A ∩ B) = γ₂.del (A ∩ B)`. -/
theorem del_eq_of_del_eq_of_image_rankIn_eq {n : ℕ} {γ₁ γ₂ : Equiv.Perm (Fin n)}
    {A B : Finset (Fin n)}
    (hA : γ₁.del A = γ₂.del A) (hB : γ₁.del B = γ₂.del B)
    (hR : (A \ B).image (rankIn ((A \ B) ∪ (B \ A)) γ₁) =
      (A \ B).image (rankIn ((A \ B) ∪ (B \ A)) γ₂)) :
    γ₁.del (A ∩ B) = γ₂.del (A ∩ B) := by
  let S₁ : Finset (Fin n) := A \ B
  let S₂ : Finset (Fin n) := B \ A
  let D : Finset (Fin n) := S₁ ∪ S₂
  have hdisj_S : _root_.Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
    (Finset.mem_sdiff.mp hx₁).2 (Finset.mem_sdiff.mp hx₂).1
  have himg_sdiff : ∀ γ : Equiv.Perm (Fin n),
      S₂.image (rankIn D γ) = Finset.range D.card \ S₁.image (rankIn D γ) := by
    intro γ
    have hunion : S₁.image (rankIn D γ) ∪ S₂.image (rankIn D γ) = Finset.range D.card := by
      rw [← Finset.image_union, image_rankIn_eq_range]
    have hdisj_img : _root_.Disjoint (S₁.image (rankIn D γ)) (S₂.image (rankIn D γ)) := by
      rw [Finset.disjoint_left]
      rintro r hr₁ hr₂
      rcases Finset.mem_image.mp hr₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hr₂ with ⟨x₂, hx₂, heq⟩
      have hx₁₂ : x₁ = x₂ :=
        injOn_rankIn D γ (Finset.mem_union_left S₂ hx₁) (Finset.mem_union_right S₁ hx₂) heq.symm
      exact Finset.disjoint_left.mp hdisj_S hx₁ (hx₁₂ ▸ hx₂)
    ext r
    simp only [Finset.mem_sdiff]
    constructor
    · intro hr₂
      refine ⟨Finset.ext_iff.mp hunion r |>.mp (Finset.mem_union_right _ hr₂), ?_⟩
      exact Finset.disjoint_right.mp hdisj_img hr₂
    · rintro ⟨hrD, hr₁⟩
      exact ((Finset.mem_union.mp ((Finset.ext_iff.mp hunion r).mpr hrD)).resolve_left hr₁)
  have hR₂ : S₂.image (rankIn D γ₁) = S₂.image (rankIn D γ₂) := by
    rw [himg_sdiff γ₁, himg_sdiff γ₂, show S₁.image (rankIn D γ₁) = S₁.image (rankIn D γ₂) from hR]
  have hordA := del_eq_iff_forall_lt.mp hA
  have hordB := del_eq_iff_forall_lt.mp hB
  have hr₁ : ∀ x ∈ S₁, rankIn D γ₁ x = rankIn D γ₂ x :=
    rankIn_eq_of_image_rankIn_eq Finset.subset_union_left hR fun x y hx hy ↦
      hordB x y (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).2
  have hr₂ : ∀ x ∈ S₂, rankIn D γ₁ x = rankIn D γ₂ x :=
    rankIn_eq_of_image_rankIn_eq Finset.subset_union_right hR₂ fun x y hx hy ↦
      hordA x y (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).2
  have hrD : ∀ x ∈ D, rankIn D γ₁ x = rankIn D γ₂ x := fun x hxD ↦ by
    rcases Finset.mem_union.mp hxD with hx₁ | hx₂
    · exact hr₁ x hx₁
    · exact hr₂ x hx₂
  rw [del_eq_iff_forall_lt]
  intro x y hxI hyI
  by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
  · have hxB : x ∉ B := fun h ↦ hxI (Finset.mem_inter.mpr ⟨hxA, h⟩)
    have hyB : y ∉ B := fun h ↦ hyI (Finset.mem_inter.mpr ⟨hyA, h⟩)
    exact hordB x y hxB hyB
  · have hxB : x ∉ B := fun h ↦ hxI (Finset.mem_inter.mpr ⟨hxA, h⟩)
    by_cases hyB : y ∈ B
    · have hxD : x ∈ D := Finset.mem_union_left S₂ (Finset.mem_sdiff.mpr ⟨hxA, hxB⟩)
      have hyD : y ∈ D := Finset.mem_union_right S₁ (Finset.mem_sdiff.mpr ⟨hyB, hyA⟩)
      rw [← rankIn_lt_rankIn_iff hxD hyD, hrD x hxD, hrD y hyD, rankIn_lt_rankIn_iff hxD hyD]
    · exact hordB x y hxB hyB
  · have hyB : y ∉ B := fun h ↦ hyI (Finset.mem_inter.mpr ⟨hyA, h⟩)
    by_cases hxB : x ∈ B
    · have hxD : x ∈ D := Finset.mem_union_right S₁ (Finset.mem_sdiff.mpr ⟨hxB, hxA⟩)
      have hyD : y ∈ D := Finset.mem_union_left S₂ (Finset.mem_sdiff.mpr ⟨hyA, hyB⟩)
      rw [← rankIn_lt_rankIn_iff hxD hyD, hrD x hxD, hrD y hyD, rankIn_lt_rankIn_iff hxD hyD]
    · exact hordB x y hxB hyB
  · exact hordA x y hxA hyA

end RelativeRankAndMerge

section BallIntersectionCombinatorial

private lemma card_le_choose_mul_descFactorial_of_forall_del_eq {n j : ℕ}
    {α β : Equiv.Perm (Fin n)} {A B : Finset (Fin n)} {F : Finset (Equiv.Perm (Fin n))}
    (hAB : (A \ B).card = j) (hBA : (B \ A).card = j)
    (hα : ∀ γ ∈ F, α.del A = γ.del A) (hβ : ∀ γ ∈ F, β.del B = γ.del B) :
    F.card ≤ (2 * j).choose j * Nat.descFactorial n (A ∩ B).card := by
  classical
  let D : Finset (Fin n) := (A \ B) ∪ (B \ A)
  let rOf : Equiv.Perm (Fin n) → Finset ℕ := fun γ ↦ (A \ B).image (rankIn D γ)
  have hdisj : _root_.Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      (Finset.mem_sdiff.mp hx₂).2 (Finset.mem_sdiff.mp hx₁).1
  have hDcard : D.card = 2 * j := by
    rw [Finset.card_union_of_disjoint hdisj, hAB, hBA]
    omega
  have hr_maps : ∀ γ ∈ F, rOf γ ∈ (Finset.range (2 * j)).powersetCard j := by
    intro γ _
    rw [Finset.mem_powersetCard]
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
      rw [Finset.mem_range, ← hDcard]
      exact rankIn_lt_card γ (Finset.mem_union_left _ hx)
    · rw [Finset.card_image_of_injOn
        ((injOn_rankIn D γ).mono (Finset.coe_subset.mpr Finset.subset_union_left)), hAB]
  rw [Finset.card_eq_sum_card_fiberwise hr_maps]
  have hR_bound : ∀ R ∈ (Finset.range (2 * j)).powersetCard j,
      (F.filter fun γ ↦ rOf γ = R).card ≤ Nat.descFactorial n (A ∩ B).card := by
    intro R _
    let FR := F.filter fun γ ↦ rOf γ = R
    rcases FR.eq_empty_or_nonempty with hEmpty | ⟨γ₀, hγ₀⟩
    · dsimp only [FR] at hEmpty
      rw [hEmpty, Finset.card_empty]
      exact Nat.zero_le _
    · rcases Finset.mem_filter.mp hγ₀ with ⟨hγ₀F, hrγ₀⟩
      have hsub_cyl : FR ⊆ delCylinder γ₀ (A ∩ B) := by
        intro γ hγFR
        rcases Finset.mem_filter.mp hγFR with ⟨hγF, hrγ⟩
        have hdelA : γ.del A = γ₀.del A := (hα γ hγF).symm.trans (hα γ₀ hγ₀F)
        have hdelB : γ.del B = γ₀.del B := (hβ γ hγF).symm.trans (hβ γ₀ hγ₀F)
        exact mem_delCylinder.mpr
          (del_eq_of_del_eq_of_image_rankIn_eq hdelA hdelB (hrγ.trans hrγ₀.symm))
      calc FR.card ≤ (delCylinder γ₀ (A ∩ B)).card := Finset.card_le_card hsub_cyl
        _ = Nat.descFactorial n (A ∩ B).card := card_delCylinder γ₀ (A ∩ B)
  calc (∑ R ∈ (Finset.range (2 * j)).powersetCard j, (F.filter fun γ ↦ rOf γ = R).card)
      ≤ ∑ _R ∈ (Finset.range (2 * j)).powersetCard j, Nat.descFactorial n (A ∩ B).card :=
        Finset.sum_le_sum hR_bound
    _ = (2 * j).choose j * Nat.descFactorial n (A ∩ B).card := by simp

private lemma card_fiber_union_le {n k j : ℕ} (hjk : j ≤ k)
    {α β : Equiv.Perm (Fin n)} {aOf bOf : Equiv.Perm (Fin n) → Finset (Fin n)}
    {F : Finset (Equiv.Perm (Fin n))} {U : Finset (Fin n)} (hUcard : U.card = k + j)
    (ha : ∀ γ ∈ F, (aOf γ).card = k ∧ α.del (aOf γ) = γ.del (aOf γ))
    (hb : ∀ γ ∈ F, (bOf γ).card = k ∧ β.del (bOf γ) = γ.del (bOf γ))
    (hu : ∀ γ ∈ F, aOf γ ∪ bOf γ = U) :
    F.card ≤ (k + j).choose j * k.choose j * (2 * j).choose j * Nat.descFactorial n (k - j) := by
  classical
  have ha_maps : ∀ γ ∈ F, aOf γ ∈ U.powersetCard k := fun γ hγ ↦
    Finset.mem_powersetCard.mpr ⟨hu γ hγ ▸ Finset.subset_union_left, (ha γ hγ).1⟩
  rw [Finset.card_eq_sum_card_fiberwise ha_maps]
  have hA_bound : ∀ A ∈ U.powersetCard k,
      (F.filter fun γ ↦ aOf γ = A).card ≤
        k.choose j * (2 * j).choose j * Nat.descFactorial n (k - j) := by
    intro A hA
    rcases Finset.mem_powersetCard.mp hA with ⟨hAU, hAcard⟩
    let FA := F.filter fun γ ↦ aOf γ = A
    have hi_maps : ∀ γ ∈ FA, aOf γ ∩ bOf γ ∈ A.powersetCard (k - j) := by
      intro γ hγA
      rcases Finset.mem_filter.mp hγA with ⟨hγF, haγ⟩
      rw [Finset.mem_powersetCard]
      refine ⟨haγ ▸ Finset.inter_subset_left, ?_⟩
      have hinc := Finset.card_union_add_card_inter (aOf γ) (bOf γ)
      rw [hu γ hγF, hUcard, (ha γ hγF).1, (hb γ hγF).1] at hinc
      omega
    rw [Finset.card_eq_sum_card_fiberwise hi_maps]
    have hI_bound : ∀ I ∈ A.powersetCard (k - j),
        (FA.filter fun γ ↦ aOf γ ∩ bOf γ = I).card ≤
          (2 * j).choose j * Nat.descFactorial n (k - j) := by
      intro I hI
      rcases Finset.mem_powersetCard.mp hI with ⟨hIA, hIcard⟩
      let FAI := FA.filter fun γ ↦ aOf γ ∩ bOf γ = I
      let B : Finset (Fin n) := (U \ A) ∪ I
      have hAB_sdiff : A \ B = A \ I := by
        ext x
        simp only [B, Finset.mem_sdiff, Finset.mem_union]
        tauto
      have hBA_sdiff : B \ A = U \ A := by
        ext x
        simp only [B, Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨h, hxA⟩ ↦ h.elim (fun ⟨hxU, _⟩ ↦ ⟨hxU, hxA⟩)
          (fun hxI ↦ absurd (hIA hxI) hxA), fun ⟨hxU, hxA⟩ ↦ ⟨Or.inl ⟨hxU, hxA⟩, hxA⟩⟩
      have hAI_inter : A ∩ B = I := by
        ext x
        simp only [B, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        exact ⟨fun ⟨hxA, hxB⟩ ↦ hxB.elim (fun ⟨_, h⟩ ↦ absurd hxA h) id,
          fun hxI ↦ ⟨hIA hxI, Or.inr hxI⟩⟩
      have hAB_card : (A \ B).card = j := by
        rw [hAB_sdiff, Finset.card_sdiff_of_subset hIA, hAcard, hIcard]
        omega
      have hBA_card : (B \ A).card = j := by
        rw [hBA_sdiff, Finset.card_sdiff_of_subset hAU, hUcard, hAcard]
        omega
      have hb_eq : ∀ γ ∈ FAI, bOf γ = B := by
        intro γ hγI
        rcases Finset.mem_filter.mp hγI with ⟨hγA, hiγ⟩
        rcases Finset.mem_filter.mp hγA with ⟨hγF, haγ⟩
        have huγ := hu γ hγF
        ext x
        simp only [B, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · intro hxb
          by_cases hxA : x ∈ A
          · exact Or.inr (hiγ ▸ Finset.mem_inter.mpr ⟨haγ ▸ hxA, hxb⟩)
          · exact Or.inl ⟨huγ ▸ Finset.mem_union_right _ hxb, hxA⟩
        · rintro (⟨hxU, hxA⟩ | hxI)
          · rw [← huγ] at hxU
            rw [← haγ] at hxA
            exact (Finset.mem_union.mp hxU).resolve_left hxA
          · rw [← hiγ] at hxI
            exact (Finset.mem_inter.mp hxI).2
      have hle := card_le_choose_mul_descFactorial_of_forall_del_eq
        (α := α) (β := β) (F := FAI) hAB_card hBA_card
        (fun γ hγI ↦ by
          rcases Finset.mem_filter.mp (Finset.mem_filter.mp hγI).1 with ⟨hγF, haγ⟩
          exact haγ ▸ (ha γ hγF).2)
        (fun γ hγI ↦ by
          have hγF := (Finset.mem_filter.mp (Finset.mem_filter.mp hγI).1).1
          exact hb_eq γ hγI ▸ (hb γ hγF).2)
      rwa [hAI_inter, hIcard] at hle
    calc (∑ I ∈ A.powersetCard (k - j), (FA.filter fun γ ↦ aOf γ ∩ bOf γ = I).card)
        ≤ ∑ _I ∈ A.powersetCard (k - j),
            (2 * j).choose j * Nat.descFactorial n (k - j) := Finset.sum_le_sum hI_bound
      _ = k.choose (k - j) * ((2 * j).choose j * Nat.descFactorial n (k - j)) := by
          simp [hAcard]
      _ = k.choose j * (2 * j).choose j * Nat.descFactorial n (k - j) := by
          rw [Nat.choose_symm hjk, Nat.mul_assoc]
  calc (∑ A ∈ U.powersetCard k, (F.filter fun γ ↦ aOf γ = A).card)
      ≤ ∑ _A ∈ U.powersetCard k,
          k.choose j * (2 * j).choose j * Nat.descFactorial n (k - j) :=
        Finset.sum_le_sum hA_bound
    _ = (k + j).choose k * (k.choose j * (2 * j).choose j * Nat.descFactorial n (k - j)) := by
        simp [hUcard]
    _ = (k + j).choose j * k.choose j * (2 * j).choose j * Nat.descFactorial n (k - j) := by
        rw [show (k + j).choose k = (k + j).choose j from by
          rw [← Nat.choose_symm (by omega : k ≤ k + j), Nat.add_sub_cancel_left]]
        ring

/-- **Combinatorial ball-intersection counting bound**: whenever `α.delDist β = k`, the size of
the ball intersection `delBallInter α β k` is at most the `j ≤ k` merge-interleaving sum
involving `SimpleGraph.vertexCoversOfCard` bounds on `SimpleGraph.orderDisagreementGraph α β`. -/
theorem card_delBallInter_le_sum {n k : ℕ} {α β : Equiv.Perm (Fin n)} (hdist : α.delDist β = k) :
    (delBallInter α β k).card ≤
      ∑ j ∈ Finset.range (k + 1),
        2 ^ k * (n - k).choose j * (k + j).choose j * k.choose j * (2 * j).choose j *
          Nat.descFactorial n (k - j) := by
  classical
  have hkn : k ≤ n := hdist ▸ (delDist_le_sub_one α β).trans (Nat.sub_le n 1)
  let G := SimpleGraph.orderDisagreementGraph α β
  have hGτ : G.vertexCoverNumNat = k := by
    have hcoe : (G.vertexCoverNumNat : ℕ∞) = (k : ℕ∞) := by
      rw [SimpleGraph.coe_vertexCoverNumNat G, ← delDist_eq_vertexCoverNum_orderDisagreementGraph,
        hdist]
    exact_mod_cast hcoe
  let S : Finset (Equiv.Perm (Fin n)) := delBallInter α β k
  have hab_spec : ∀ γ ∈ S, ∃ A B : Finset (Fin n),
      A.card = k ∧ α.del A = γ.del A ∧ B.card = k ∧ β.del B = γ.del B := by
    intro γ hγ
    obtain ⟨hγα, hγβ⟩ := mem_delBallInter.mp hγ
    obtain ⟨A, hAcard, hAeq⟩ := (delDist_le_iff_exists_card_eq hkn).mp hγα
    obtain ⟨B, hBcard, hBeq⟩ := (delDist_le_iff_exists_card_eq hkn).mp hγβ
    exact ⟨A, B, hAcard, hAeq, hBcard, hBeq⟩
  let aOf : Equiv.Perm (Fin n) → Finset (Fin n) := fun γ ↦
    if hγ : γ ∈ S then (hab_spec γ hγ).choose else ∅
  let bOf : Equiv.Perm (Fin n) → Finset (Fin n) := fun γ ↦
    if hγ : γ ∈ S then (hab_spec γ hγ).choose_spec.choose else ∅
  have haOf_spec : ∀ {γ : Equiv.Perm (Fin n)}, γ ∈ S →
      (aOf γ).card = k ∧ α.del (aOf γ) = γ.del (aOf γ) := by
    intro γ hγ
    have hspec := (hab_spec γ hγ).choose_spec.choose_spec
    dsimp only [aOf]
    rw [dite_eq_left hγ]
    exact ⟨hspec.1, hspec.2.1⟩
  have hbOf_spec : ∀ {γ : Equiv.Perm (Fin n)}, γ ∈ S →
      (bOf γ).card = k ∧ β.del (bOf γ) = γ.del (bOf γ) := by
    intro γ hγ
    have hspec := (hab_spec γ hγ).choose_spec.choose_spec
    dsimp only [bOf]
    rw [dite_eq_left hγ]
    exact ⟨hspec.2.2.1, hspec.2.2.2⟩
  let uOf : Equiv.Perm (Fin n) → Finset (Fin n) := fun γ ↦ aOf γ ∪ bOf γ
  let jOf : Equiv.Perm (Fin n) → ℕ := fun γ ↦ (uOf γ).card - k
  have huOf_card_bounds : ∀ {γ : Equiv.Perm (Fin n)}, γ ∈ S →
      k ≤ (uOf γ).card ∧ (uOf γ).card ≤ 2 * k := by
    intro γ hγ
    have hAcard := (haOf_spec hγ).1
    have hBcard := (hbOf_spec hγ).1
    refine ⟨hAcard ▸ Finset.card_le_card Finset.subset_union_left, ?_⟩
    calc (uOf γ).card ≤ (aOf γ).card + (bOf γ).card := Finset.card_union_le _ _
      _ = 2 * k := by rw [hAcard, hBcard]; omega
  have hj_maps : ∀ γ ∈ S, jOf γ ∈ Finset.range (k + 1) := by
    intro γ hγ
    have ⟨hk_le, hu_le⟩ := huOf_card_bounds hγ
    rw [Finset.mem_range]
    dsimp only [jOf]
    omega
  change S.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hj_maps]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  let S₁ := S.filter fun γ ↦ jOf γ = j
  have hu_maps : ∀ γ ∈ S₁, uOf γ ∈ G.vertexCoversOfCard (k + j) := by
    intro γ hγ₁
    rcases Finset.mem_filter.mp hγ₁ with ⟨hγS, hjγ⟩
    have ⟨hk_le, _⟩ := huOf_card_bounds hγS
    have hUeq : α.del (uOf γ) = β.del (uOf γ) :=
      (del_eq_of_subset Finset.subset_union_left (haOf_spec hγS).2).trans
        (del_eq_of_subset Finset.subset_union_right (hbOf_spec hγS).2).symm
    rw [SimpleGraph.mem_vertexCoversOfCard]
    refine ⟨del_eq_iff_isVertexCover_orderDisagreementGraph.mp hUeq, ?_⟩
    dsimp only [jOf] at hjγ
    omega
  rw [Finset.card_eq_sum_card_fiberwise hu_maps]
  have hU_bound : ∀ U ∈ G.vertexCoversOfCard (k + j),
      (S₁.filter fun γ ↦ uOf γ = U).card ≤
        (k + j).choose j * k.choose j * (2 * j).choose j * Nat.descFactorial n (k - j) := by
    intro U hU
    exact card_fiber_union_le hjk (SimpleGraph.mem_vertexCoversOfCard.mp hU).2
      (fun γ hγ ↦ haOf_spec (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
      (fun γ hγ ↦ hbOf_spec (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
      (fun γ hγ ↦ (Finset.mem_filter.mp hγ).2)
  have hGcard : (G.vertexCoversOfCard (k + j)).card ≤ 2 ^ k * (n - k).choose j := by
    simpa [G, hGτ, Fintype.card_fin] using
      G.card_vertexCoversOfCard_le (m := k + j) (by omega)
  calc (∑ U ∈ G.vertexCoversOfCard (k + j), (S₁.filter fun γ ↦ uOf γ = U).card)
      ≤ ∑ _U ∈ G.vertexCoversOfCard (k + j),
          (k + j).choose j * k.choose j * (2 * j).choose j * Nat.descFactorial n (k - j) :=
        Finset.sum_le_sum hU_bound
    _ = (G.vertexCoversOfCard (k + j)).card *
          ((k + j).choose j * k.choose j * (2 * j).choose j * Nat.descFactorial n (k - j)) := by
        simp
    _ ≤ (2 ^ k * (n - k).choose j) *
          ((k + j).choose j * k.choose j * (2 * j).choose j * Nat.descFactorial n (k - j)) :=
        Nat.mul_le_mul_right _ hGcard
    _ = 2 ^ k * (n - k).choose j * (k + j).choose j * k.choose j * (2 * j).choose j *
          Nat.descFactorial n (k - j) := by ring

end BallIntersectionCombinatorial

section AnalyticBoundAndMainTheorems

private lemma choose_mul_descFactorial_sub_mul_factorial_le {n k j : ℕ} (hjk : j ≤ k) :
    (n - k).choose j * Nat.descFactorial n (k - j) * j.factorial ≤ Nat.descFactorial n k := by
  have h1 : (n - k).choose j * j.factorial = Nat.descFactorial (n - k) j := by
    rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
  have h2 : Nat.descFactorial (n - k) j ≤ Nat.descFactorial (n - (k - j)) j :=
    Nat.descFactorial_le j (by omega)
  have h3 := Nat.descFactorial_mul_descFactorial (n := n) (Nat.sub_le k j)
  rw [show k - (k - j) = j by omega] at h3
  calc (n - k).choose j * Nat.descFactorial n (k - j) * j.factorial
      = Nat.descFactorial (n - k) j * Nat.descFactorial n (k - j) := by
          rw [← h1]; ring
    _ ≤ Nat.descFactorial (n - (k - j)) j * Nat.descFactorial n (k - j) :=
        Nat.mul_le_mul_right _ h2
    _ = Nat.descFactorial n k := h3

private lemma descFactorial_le_descFactorial_of_le {n τ k : ℕ} (hτk : τ ≤ k) (hkn : k ≤ n) :
    Nat.descFactorial n τ ≤ Nat.descFactorial n k := by
  have hmul := Nat.descFactorial_mul_descFactorial (n := n) hτk
  have hpos : 0 < (n - τ).descFactorial (k - τ) := Nat.descFactorial_pos.mpr (by omega)
  calc Nat.descFactorial n τ = 1 * Nat.descFactorial n τ := (one_mul _).symm
    _ ≤ (n - τ).descFactorial (k - τ) * Nat.descFactorial n τ :=
        Nat.mul_le_mul_right _ hpos
    _ = Nat.descFactorial n k := hmul

private lemma pow_self_le_factorial_mul_exp_pow (m : ℕ) :
    (m : ℝ) ^ m ≤ (m.factorial : ℝ) * (Real.exp 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hexp_step : (m + 1 : ℝ) ^ m ≤ (m : ℝ) ^ m * Real.exp 1 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp only [Nat.cast_zero, zero_add, pow_zero, one_mul]
        exact Real.one_le_exp zero_le_one
      · have hm_pos' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
        have hm_ne : (m : ℝ) ≠ 0 := hm_pos'.ne'
        have hadd : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
          simpa [add_comm] using Real.add_one_le_exp (1 / (m : ℝ))
        have hpow : (1 + 1 / (m : ℝ)) ^ m ≤ (Real.exp (1 / (m : ℝ))) ^ m :=
          pow_le_pow_left₀ (by positivity) hadd m
        rw [← Real.exp_nat_mul, mul_one_div_cancel hm_ne] at hpow
        calc (m + 1 : ℝ) ^ m = ((1 + 1 / (m : ℝ)) * (m : ℝ)) ^ m := by
              congr 1; field_simp [hm_ne]
          _ = (1 + 1 / (m : ℝ)) ^ m * (m : ℝ) ^ m := mul_pow _ _ _
          _ ≤ Real.exp 1 * (m : ℝ) ^ m := mul_le_mul_of_nonneg_right hpow (by positivity)
          _ = (m : ℝ) ^ m * Real.exp 1 := mul_comm _ _
    have hm1_nonneg : (0 : ℝ) ≤ (m + 1 : ℝ) := by positivity
    calc ((m + 1 : ℕ) : ℝ) ^ (m + 1)
        = (m + 1 : ℝ) * (m + 1 : ℝ) ^ m := by push_cast; rw [pow_succ']
      _ ≤ (m + 1 : ℝ) * ((m : ℝ) ^ m * Real.exp 1) :=
          mul_le_mul_of_nonneg_left hexp_step hm1_nonneg
      _ ≤ (m + 1 : ℝ) * ((m.factorial : ℝ) * (Real.exp 1) ^ m * Real.exp 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ih (Real.exp_pos 1).le) hm1_nonneg
      _ = ((m + 1).factorial : ℝ) * (Real.exp 1) ^ (m + 1) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
          ring

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  simpa using Real.log_lt_log (by norm_num) h2_lt_e

private noncomputable def ballInterConst : ℝ :=
  (3 * (8 * (Real.exp 1) ^ 3) ^ ((1 : ℝ) / 3) + 5 / 2) / Real.log 2

private lemma ballInterConst_nonneg : 0 ≤ ballInterConst := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 ≤ (8 * (Real.exp 1) ^ 3) ^ ((1 : ℝ) / 3) := by positivity
  unfold ballInterConst
  positivity

private lemma ballInter_term_le {k j : ℕ} (hk1 : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    (((k + j).choose j * k.choose j * (2 * j).choose j : ℕ) : ℝ) / (j.factorial : ℝ) ≤
      Real.exp (3 * (8 * (Real.exp 1) ^ 3) ^ ((1 : ℝ) / 3) * (k : ℝ) ^ ((2 : ℝ) / 3)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
  have hjf_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have h1 : (((k + j).choose j : ℕ) : ℝ) ≤ (2 * (k : ℝ)) ^ j / (j.factorial : ℝ) := by
    have hch : (k + j).choose j ≤ (2 * k).choose j := Nat.choose_le_choose j (by omega)
    have hpow : (((2 * k).choose j : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) ^ j / (j.factorial : ℝ) :=
      Nat.choose_le_pow_div j (2 * k)
    have hch_r : (((k + j).choose j : ℕ) : ℝ) ≤ (((2 * k).choose j : ℕ) : ℝ) := by
      exact_mod_cast hch
    refine hch_r.trans ?_
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hpow
  have h2 : ((k.choose j : ℕ) : ℝ) ≤ (k : ℝ) ^ j / (j.factorial : ℝ) :=
    Nat.choose_le_pow_div j k
  have h3 : (((2 * j).choose j : ℕ) : ℝ) ≤ (4 : ℝ) ^ j := by
    have hnat : (2 * j).choose j ≤ 4 ^ j := by
      simpa [pow_mul, show 2 ^ 2 = 4 by norm_num] using Nat.choose_le_two_pow (2 * j) j
    exact_mod_cast hnat
  have hprod : (((k + j).choose j * k.choose j * (2 * j).choose j : ℕ) : ℝ) / (j.factorial : ℝ) ≤
      (8 * (k : ℝ) ^ 2) ^ j / (j.factorial : ℝ) ^ 3 := by
    have hmul₁₂ :
        (((k + j).choose j : ℕ) : ℝ) * ((k.choose j : ℕ) : ℝ) ≤
          ((2 * (k : ℝ)) ^ j / (j.factorial : ℝ)) * ((k : ℝ) ^ j / (j.factorial : ℝ)) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have hmul₁₂₃ :
        (((k + j).choose j : ℕ) : ℝ) * ((k.choose j : ℕ) : ℝ) * (((2 * j).choose j : ℕ) : ℝ) ≤
          ((2 * (k : ℝ)) ^ j / (j.factorial : ℝ)) * ((k : ℝ) ^ j / (j.factorial : ℝ)) *
            (4 : ℝ) ^ j :=
      mul_le_mul hmul₁₂ h3 (by positivity) (by positivity)
    have hdiv := div_le_div_of_nonneg_right hmul₁₂₃ hjf_pos.le
    push_cast
    refine hdiv.trans_eq ?_
    have halg : (8 * (k : ℝ) ^ 2) ^ j = (2 * (k : ℝ)) ^ j * (k : ℝ) ^ j * (4 : ℝ) ^ j := by
      calc (8 * (k : ℝ) ^ 2) ^ j = ((2 * (k : ℝ)) * (k : ℝ) * 4) ^ j := by ring_nf
        _ = (2 * (k : ℝ)) ^ j * (k : ℝ) ^ j * (4 : ℝ) ^ j := by
            rw [mul_pow, mul_pow]
    rw [halg]
    field_simp [hjf_pos.ne']
  have hstir := pow_self_le_factorial_mul_exp_pow j
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hstir_cube : ((j : ℝ) ^ 3) ^ j ≤ (j.factorial : ℝ) ^ 3 * ((Real.exp 1) ^ 3) ^ j := by
    have h1j : ((j : ℝ) ^ j) ^ 3 ≤ ((j.factorial : ℝ) * (Real.exp 1) ^ j) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hstir 3
    calc ((j : ℝ) ^ 3) ^ j = ((j : ℝ) ^ j) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ ((j.factorial : ℝ) * (Real.exp 1) ^ j) ^ 3 := h1j
      _ = (j.factorial : ℝ) ^ 3 * ((Real.exp 1) ^ 3) ^ j := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j 3]
  let A₀ : ℝ := 8 * (Real.exp 1) ^ 3
  let M : ℝ := A₀ ^ ((1 : ℝ) / 3) * (k : ℝ) ^ ((2 : ℝ) / 3)
  have hA₀_pos : 0 < A₀ := by dsimp [A₀]; positivity
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hj3_pos : (0 : ℝ) < ((j : ℝ) ^ 3) ^ j := by positivity
  have hjf3_pos : (0 : ℝ) < (j.factorial : ℝ) ^ 3 := by positivity
  have hstir_bound :
      (8 * (k : ℝ) ^ 2) ^ j / (j.factorial : ℝ) ^ 3 ≤
        (A₀ * (k : ℝ) ^ 2 / (j : ℝ) ^ 3) ^ j := by
    rw [div_pow, div_le_div_iff₀ hjf3_pos hj3_pos]
    calc (8 * (k : ℝ) ^ 2) ^ j * ((j : ℝ) ^ 3) ^ j
        ≤ (8 * (k : ℝ) ^ 2) ^ j * ((j.factorial : ℝ) ^ 3 * ((Real.exp 1) ^ 3) ^ j) :=
          mul_le_mul_of_nonneg_left hstir_cube (by positivity)
      _ = ((8 * (k : ℝ) ^ 2) * (Real.exp 1) ^ 3) ^ j * (j.factorial : ℝ) ^ 3 := by
          rw [mul_pow]; ring
      _ = (A₀ * (k : ℝ) ^ 2) ^ j * (j.factorial : ℝ) ^ 3 := by
          congr 2; dsimp [A₀]; ring
  have hM_cube : (M / (j : ℝ)) ^ (3 * j) = (A₀ * (k : ℝ) ^ 2 / (j : ℝ) ^ 3) ^ j := by
    have hM3 : M ^ (3 : ℕ) = A₀ * (k : ℝ) ^ 2 := by
      dsimp [M]
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hA₀_pos.le,
        ← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
      norm_num
    rw [pow_mul, div_pow, hM3]
  have hrpow_bound : (M / (j : ℝ)) ^ (3 * j) ≤ Real.exp (3 * M) := by
    have hMj_pos : 0 < M / (j : ℝ) := div_pos hM_pos hj_pos
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hMj_pos]
    refine Real.exp_le_exp.mpr ?_
    have hlog_le : Real.log (M / (j : ℝ)) ≤ M / (j : ℝ) :=
      (Real.log_le_sub_one_of_pos hMj_pos).trans (by linarith)
    calc Real.log (M / (j : ℝ)) * ((3 * j : ℕ) : ℝ)
        ≤ (M / (j : ℝ)) * ((3 * j : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hlog_le (by positivity)
      _ = 3 * M := by push_cast; field_simp [hj_pos.ne']
  have hrpow_bound' : (M / (j : ℝ)) ^ (3 * j) ≤
      Real.exp (3 * (8 * (Real.exp 1) ^ 3) ^ ((1 : ℝ) / 3) * (k : ℝ) ^ ((2 : ℝ) / 3)) := by
    simpa [M, A₀, mul_assoc] using hrpow_bound
  exact hprod.trans (hstir_bound.trans (hM_cube ▸ hrpow_bound'))

private lemma ballInter_sum_real_le {n k : ℕ} (hk1 : 1 ≤ k) :
    ∑ j ∈ Finset.range (k + 1),
        (((n - k).choose j * (k + j).choose j * k.choose j * (2 * j).choose j *
          Nat.descFactorial n (k - j) : ℕ) : ℝ) ≤
      (Nat.descFactorial n k : ℝ) * (2 : ℝ) ^ (ballInterConst * (k : ℝ) ^ ((2 : ℝ) / 3)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  let A₀ : ℝ := 8 * (Real.exp 1) ^ 3
  have hA₀_pos : 0 < A₀ := by positivity
  let term : ℕ → ℝ := fun j ↦
    (((k + j).choose j * k.choose j * (2 * j).choose j : ℕ) : ℝ) / (j.factorial : ℝ)
  have hterm_step : ∀ j ∈ Finset.range (k + 1),
      (((n - k).choose j * (k + j).choose j * k.choose j * (2 * j).choose j *
        Nat.descFactorial n (k - j) : ℕ) : ℝ) ≤
        (Nat.descFactorial n k : ℝ) * term j := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnat := choose_mul_descFactorial_sub_mul_factorial_le (n := n) hjk
    have hjf_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    have hdiv : (((n - k).choose j * Nat.descFactorial n (k - j) : ℕ) : ℝ) ≤
        (Nat.descFactorial n k : ℝ) / (j.factorial : ℝ) := by
      rw [le_div_iff₀ hjf_pos]
      exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_right hdiv
      (by positivity : (0 : ℝ) ≤ (((k + j).choose j * k.choose j * (2 * j).choose j : ℕ) : ℝ))
    refine le_of_eq_of_le ?_ (hmul.trans_eq ?_)
    · push_cast; ring
    · simp only [term]; ring
  have hsum1 :
      ∑ j ∈ Finset.range (k + 1),
          (((n - k).choose j * (k + j).choose j * k.choose j * (2 * j).choose j *
            Nat.descFactorial n (k - j) : ℕ) : ℝ) ≤
        (Nat.descFactorial n k : ℝ) * ∑ j ∈ Finset.range (k + 1), term j := by
    calc _ ≤ ∑ j ∈ Finset.range (k + 1), (Nat.descFactorial n k : ℝ) * term j :=
          Finset.sum_le_sum hterm_step
      _ = (Nat.descFactorial n k : ℝ) * ∑ j ∈ Finset.range (k + 1), term j :=
          (Finset.mul_sum _ _ _).symm
  let M : ℝ := A₀ ^ ((1 : ℝ) / 3) * (k : ℝ) ^ ((2 : ℝ) / 3)
  have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
  have hterm_unif : ∀ j ∈ Finset.range (k + 1), term j ≤ Real.exp (3 * M) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · have ht0 : term 0 = 1 := by simp [term]
      rw [ht0]
      exact Real.one_le_exp (by positivity)
    · simpa only [term, M, A₀, mul_assoc] using ballInter_term_le hk1 hj1 hjk
  have hsum2 : ∑ j ∈ Finset.range (k + 1), term j ≤ (k + 1 : ℝ) * Real.exp (3 * M) := by
    calc ∑ j ∈ Finset.range (k + 1), term j
        ≤ ∑ _j ∈ Finset.range (k + 1), Real.exp (3 * M) := Finset.sum_le_sum hterm_unif
      _ = (k + 1 : ℝ) * Real.exp (3 * M) := by simp
  have hk23_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ ((2 : ℝ) / 3) :=
    Real.one_le_rpow (by exact_mod_cast hk1) (by norm_num)
  have hk_add_le : (k + 1 : ℝ) ≤ Real.exp ((5 / 2 : ℝ) * (k : ℝ) ^ ((2 : ℝ) / 3)) := by
    have hk1_le : (k + 1 : ℝ) ≤ 2 * (k : ℝ) := by
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
    have hk_log : Real.log (k : ℝ) ≤ (3 / 2 : ℝ) * (k : ℝ) ^ ((2 : ℝ) / 3) := by
      have hpow : (k : ℝ) = ((k : ℝ) ^ ((2 : ℝ) / 3)) ^ ((3 / 2 : ℝ)) := by
        rw [← Real.rpow_mul hk_pos.le]
        norm_num
      conv_lhs => rw [hpow]
      rw [Real.log_rpow (by positivity)]
      have hsub := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (k : ℝ) ^ ((2 : ℝ) / 3))
      nlinarith
    have hlog_bound : Real.log (k + 1 : ℝ) ≤ (5 / 2 : ℝ) * (k : ℝ) ^ ((2 : ℝ) / 3) := by
      calc Real.log (k + 1 : ℝ) ≤ Real.log (2 * (k : ℝ)) := Real.log_le_log (by positivity) hk1_le
        _ = Real.log 2 + Real.log (k : ℝ) := Real.log_mul (by norm_num) hk_pos.ne'
        _ ≤ 1 + (3 / 2 : ℝ) * (k : ℝ) ^ ((2 : ℝ) / 3) :=
            add_le_add log_two_lt_one.le hk_log
        _ ≤ (5 / 2 : ℝ) * (k : ℝ) ^ ((2 : ℝ) / 3) := by linarith
    calc (k + 1 : ℝ) = Real.exp (Real.log (k + 1 : ℝ)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((5 / 2 : ℝ) * (k : ℝ) ^ ((2 : ℝ) / 3)) := Real.exp_le_exp.mpr hlog_bound
  have hrhs_eq :
      Real.exp ((5 / 2 : ℝ) * (k : ℝ) ^ ((2 : ℝ) / 3)) * Real.exp (3 * M) =
        (2 : ℝ) ^ (ballInterConst * (k : ℝ) ^ ((2 : ℝ) / 3)) := by
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [← Real.exp_add, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    dsimp [ballInterConst, A₀, M]
    field_simp [hlog2_ne]
    ring
  have hsum3 : (k + 1 : ℝ) * Real.exp (3 * M) ≤
      (2 : ℝ) ^ (ballInterConst * (k : ℝ) ^ ((2 : ℝ) / 3)) :=
    (mul_le_mul_of_nonneg_right hk_add_le (Real.exp_pos _).le).trans_eq hrhs_eq
  exact hsum1.trans (mul_le_mul_of_nonneg_left (hsum2.trans hsum3) (by positivity))

/-- **Ball-intersection upper bound**: there exists a universal constant `C ≥ 0`
such that whenever `α, β : Equiv.Perm (Fin n)` have Ulam deletion distance `α.delDist β = k`,
`#(delBallInter α β k) ≤ 2 ^ (k + C * k ^ (2 / 3)) * Nat.descFactorial n k`. -/
theorem card_delBallInter_le_of_delDist_eq :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n k : ℕ} {α β : Equiv.Perm (Fin n)}, α.delDist β = k →
      ((delBallInter α β k).card : ℝ) ≤
        (2 : ℝ) ^ ((k : ℝ) + C * (k : ℝ) ^ ((2 : ℝ) / 3)) * (Nat.descFactorial n k : ℝ) := by
  refine ⟨ballInterConst, ballInterConst_nonneg, fun {n k} {α β} hdist ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hsub : delBallInter α β 0 ⊆ delBall α 0 := fun γ hγ ↦
      mem_delBall.mpr (mem_delBallInter.mp hγ).1
    have hcard : (delBallInter α β 0).card ≤ 1 := by
      calc (delBallInter α β 0).card ≤ (delBall α 0).card := Finset.card_le_card hsub
        _ = 1 := by simp [delBall_zero]
    have hcard_r : ((delBallInter α β 0).card : ℝ) ≤ 1 := by exact_mod_cast hcard
    simpa [Real.zero_rpow (by norm_num : ((2 : ℝ) / 3) ≠ 0)] using hcard_r
  · have hcomb := card_delBallInter_le_sum hdist
    have hcomb_r : ((delBallInter α β k).card : ℝ) ≤
        (2 ^ k : ℝ) * ∑ j ∈ Finset.range (k + 1),
          (((n - k).choose j * (k + j).choose j * k.choose j * (2 * j).choose j *
            Nat.descFactorial n (k - j) : ℕ) : ℝ) := by
      have hcast : ((delBallInter α β k).card : ℝ) ≤
          ((∑ j ∈ Finset.range (k + 1),
            2 ^ k * (n - k).choose j * (k + j).choose j * k.choose j * (2 * j).choose j *
              Nat.descFactorial n (k - j) : ℕ) : ℝ) := by
        exact_mod_cast hcomb
      refine hcast.trans_eq ?_
      rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast
      ring
    have hsum := ballInter_sum_real_le (n := n) hk1
    calc ((delBallInter α β k).card : ℝ)
        ≤ (2 ^ k : ℝ) * ((Nat.descFactorial n k : ℝ) *
            (2 : ℝ) ^ (ballInterConst * (k : ℝ) ^ ((2 : ℝ) / 3))) :=
          hcomb_r.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (ballInterConst * (k : ℝ) ^ ((2 : ℝ) / 3))) *
            (Nat.descFactorial n k : ℝ) := by
          rw [Real.rpow_natCast]; ring
      _ = (2 : ℝ) ^ ((k : ℝ) + ballInterConst * (k : ℝ) ^ ((2 : ℝ) / 3)) *
            (Nat.descFactorial n k : ℝ) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]

/-- Factorial-quotient form of `card_delBallInter_le_of_delDist_eq`:
whenever `α.delDist β = k`,
`#(delBallInter α β k) ≤ 2 ^ (k + C * k ^ (2 / 3)) * (n! / (n - k)!)`. -/
theorem card_delBallInter_le_factorial_div_of_delDist_eq :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n k : ℕ} {α β : Equiv.Perm (Fin n)}, α.delDist β = k →
      ((delBallInter α β k).card : ℝ) ≤
        (2 : ℝ) ^ ((k : ℝ) + C * (k : ℝ) ^ ((2 : ℝ) / 3)) *
          ((n.factorial : ℝ) / ((n - k).factorial : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := card_delBallInter_le_of_delDist_eq
  refine ⟨C, hC, fun {n k} {α β} hdist ↦ ?_⟩
  have hkn : k ≤ n := hdist ▸ (delDist_le_sub_one α β).trans (Nat.sub_le n 1)
  have hfac_eq : (Nat.descFactorial n k : ℝ) = (n.factorial : ℝ) / ((n - k).factorial : ℝ) := by
    have hpos : (0 : ℝ) < ((n - k).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (n - k))
    rw [eq_div_iff hpos.ne']
    exact_mod_cast (show Nat.descFactorial n k * (n - k).factorial = n.factorial by
      rw [mul_comm, Nat.factorial_mul_descFactorial hkn])
  simpa only [hfac_eq] using hbound hdist

/-- **Near-optimal anticode bound**: there exists a universal constant `C ≥ 0`
such that for all `k ≤ n`,
`Nat.descFactorial n k ≤ maxDelAnticodeCard n k ≤`
`Nat.descFactorial n k * 2 ^ (k + C * k ^ (2 / 3))`. -/
theorem maxDelAnticodeCard_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n k : ℕ}, k ≤ n →
      (Nat.descFactorial n k : ℝ) ≤ (maxDelAnticodeCard n k : ℝ) ∧
        (maxDelAnticodeCard n k : ℝ) ≤
          (Nat.descFactorial n k : ℝ) * (2 : ℝ) ^ ((k : ℝ) + C * (k : ℝ) ^ ((2 : ℝ) / 3)) := by
  obtain ⟨C, hC, hball⟩ := card_delBallInter_le_of_delDist_eq
  refine ⟨C, hC, fun {n k} hkn ↦ ⟨by exact_mod_cast descFactorial_le_maxDelAnticodeCard hkn, ?_⟩⟩
  obtain ⟨F, hF_anti, hF_card⟩ := exists_isDelAnticode_card_eq_maxDelAnticodeCard n k
  rw [← hF_card]
  rcases F.eq_empty_or_nonempty with rfl | hF_ne
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  · let τ := delDiam F
    obtain ⟨α, hαF, β, hβF, hτ_eq⟩ := exists_mem_delDist_eq_delDiam hF_ne
    have hτk : τ ≤ k := delDiam_le_iff.mpr hF_anti
    have hF_anti_τ : IsDelAnticode n τ F := delDiam_le_iff.mp le_rfl
    have hF_sub : F ⊆ delBallInter α β τ :=
      subset_delBallInter_of_isDelAnticode hF_anti_τ hαF hβF
    have hcard_ball : (F.card : ℝ) ≤ ((delBallInter α β τ).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hF_sub
    have hb_τ := hball hτ_eq
    have hdesc_le : (Nat.descFactorial n τ : ℝ) ≤ (Nat.descFactorial n k : ℝ) := by
      exact_mod_cast descFactorial_le_descFactorial_of_le hτk hkn
    have hexp_le :
        (2 : ℝ) ^ ((τ : ℝ) + C * (τ : ℝ) ^ ((2 : ℝ) / 3)) ≤
          (2 : ℝ) ^ ((k : ℝ) + C * (k : ℝ) ^ ((2 : ℝ) / 3)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hτk_r : (τ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hτk
      have hrpow_mono : (τ : ℝ) ^ ((2 : ℝ) / 3) ≤ (k : ℝ) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) hτk_r (by norm_num)
      nlinarith
    calc (F.card : ℝ) ≤ ((delBallInter α β τ).card : ℝ) := hcard_ball
      _ ≤ (2 : ℝ) ^ ((τ : ℝ) + C * (τ : ℝ) ^ ((2 : ℝ) / 3)) * (Nat.descFactorial n τ : ℝ) := hb_τ
      _ ≤ (2 : ℝ) ^ ((k : ℝ) + C * (k : ℝ) ^ ((2 : ℝ) / 3)) * (Nat.descFactorial n k : ℝ) :=
          mul_le_mul hexp_le hdesc_le (by positivity) (by positivity)
      _ = (Nat.descFactorial n k : ℝ) * (2 : ℝ) ^ ((k : ℝ) + C * (k : ℝ) ^ ((2 : ℝ) / 3)) :=
          mul_comm _ _

/-- Factorial-quotient form of `maxDelAnticodeCard_bounds`:
for all `k ≤ n`,
`n! / (n - k)! ≤ maxDelAnticodeCard n k ≤ (n! / (n - k)!) * 2 ^ (k + C * k ^ (2 / 3))`. -/
theorem maxDelAnticodeCard_bounds_div_factorial :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n k : ℕ}, k ≤ n →
      (n.factorial : ℝ) / ((n - k).factorial : ℝ) ≤ (maxDelAnticodeCard n k : ℝ) ∧
        (maxDelAnticodeCard n k : ℝ) ≤
          ((n.factorial : ℝ) / ((n - k).factorial : ℝ)) *
            (2 : ℝ) ^ ((k : ℝ) + C * (k : ℝ) ^ ((2 : ℝ) / 3)) := by
  obtain ⟨C, hC, hbounds⟩ := maxDelAnticodeCard_bounds
  refine ⟨C, hC, fun {n k} hkn ↦ ?_⟩
  have hfac_eq : (Nat.descFactorial n k : ℝ) = (n.factorial : ℝ) / ((n - k).factorial : ℝ) := by
    have hpos : (0 : ℝ) < ((n - k).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (n - k))
    rw [eq_div_iff hpos.ne']
    exact_mod_cast (show Nat.descFactorial n k * (n - k).factorial = n.factorial by
      rw [mul_comm, Nat.factorial_mul_descFactorial hkn])
  simpa only [hfac_eq] using hbounds hkn

end AnalyticBoundAndMainTheorems

section Witnesses

/-- Concrete `[Nontrivial]` witness on `Equiv.Perm (Fin 3)` for `rankIn`:
under `γ = c[0, 1, 2]` on `D = {0, 2}`, element `2` has rank `0` and element `0` has rank `1`,
and the rank image equals `Finset.range 2`. -/
theorem rankIn_cycle3_witness :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      rankIn ({0, 2} : Finset (Fin 3)) (c[0, 1, 2] : Equiv.Perm (Fin 3)) 2 = 0 ∧
      rankIn ({0, 2} : Finset (Fin 3)) (c[0, 1, 2] : Equiv.Perm (Fin 3)) 0 = 1 ∧
      ({0, 2} : Finset (Fin 3)).image (rankIn {0, 2} (c[0, 1, 2] : Equiv.Perm (Fin 3))) =
        Finset.range 2 := by
  refine ⟨inferInstance, by decide, by decide, ?_⟩
  simpa using image_rankIn_eq_range ({0, 2} : Finset (Fin 3)) (c[0, 1, 2] : Equiv.Perm (Fin 3))

/-- Concrete `[Nontrivial]` ball-intersection witness on `Equiv.Perm (Fin 3)`:
`(c[0, 1, 2] : Equiv.Perm (Fin 3)).delDist 1 = 1` satisfies the distance hypothesis of
`card_delBallInter_le_of_delDist_eq`, `altPerm3Anticode` embeds in
`delBallInter c[0, 1, 2] 1 1` (giving cardinality at least `3`), and `Fin.revPerm` lies outside
the intersection (giving cardinality strictly less than `6`). -/
theorem card_delBallInter_cycle3_one :
    (c[0, 1, 2] : Equiv.Perm (Fin 3)).delDist 1 = 1 ∧
      altPerm3Anticode ⊆ delBallInter (c[0, 1, 2] : Equiv.Perm (Fin 3)) 1 1 ∧
      (Fin.revPerm : Equiv.Perm (Fin 3)) ∉ delBallInter (c[0, 1, 2] : Equiv.Perm (Fin 3)) 1 1 ∧
      3 ≤ (delBallInter (c[0, 1, 2] : Equiv.Perm (Fin 3)) 1 1).card ∧
      (delBallInter (c[0, 1, 2] : Equiv.Perm (Fin 3)) 1 1).card < 6 := by
  have hdist : (c[0, 1, 2] : Equiv.Perm (Fin 3)).delDist 1 = 1 := delDist_cycle3_one.1
  have hanti := not_exists_delCylinder_eq_altPerm3Anticode
  have hc_mem : (c[0, 1, 2] : Equiv.Perm (Fin 3)) ∈ altPerm3Anticode := by simp
  have h1_mem : (1 : Equiv.Perm (Fin 3)) ∈ altPerm3Anticode := by simp
  have hsub : altPerm3Anticode ⊆ delBallInter (c[0, 1, 2] : Equiv.Perm (Fin 3)) 1 1 :=
    subset_delBallInter_of_isDelAnticode hanti.1 hc_mem h1_mem
  have hrev_not : (Fin.revPerm : Equiv.Perm (Fin 3)) ∉
      delBallInter (c[0, 1, 2] : Equiv.Perm (Fin 3)) 1 1 := by
    intro hmem
    have hle := (mem_delBallInter.mp hmem).2
    rw [delDist_comm, delDist_revPerm_one_fin3] at hle
    omega
  have hge3 : 3 ≤ (delBallInter (c[0, 1, 2] : Equiv.Perm (Fin 3)) 1 1).card := by
    simpa [hanti.2.1] using Finset.card_le_card hsub
  have hlt6 : (delBallInter (c[0, 1, 2] : Equiv.Perm (Fin 3)) 1 1).card < 6 := by
    have hss : delBallInter (c[0, 1, 2] : Equiv.Perm (Fin 3)) 1 1 ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦
        hrev_not (heq.symm ▸ Finset.mem_univ _)⟩
    simpa [Fintype.card_perm, Nat.factorial] using Finset.card_lt_card hss
  exact ⟨hdist, hsub, hrev_not, hge3, hlt6⟩

end Witnesses

end Papers.arxiv_2403_02276
