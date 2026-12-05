module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, Nazife Erkurşun-Özcan,
   Svetlana Gorokhova, "d-Operators in Banach Lattices", arXiv:2401.08792,
   https://arxiv.org/abs/2401.08792. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuity
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2401_08792.Characterizations
public import Papers.arxiv_2401_08792.EnvelopingNorm

import PaperLib.Analysis.Normed.BanachLattice.BandProjection
import Mathlib.Analysis.Normed.Lp.lpSpace
import Papers.arxiv_2401_08792.GrothendieckLemma
import Papers.arxiv_2401_08792.KreinTheorem
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Proposition 3, Closedness, Enveloping Completeness, and KB-Space Duality

Formalization of Sections 2.3 and 3–4 (`\label{d-W-elem-1}`, and almost
variants) of Emelyanov, Erkurşun-Özcan, and Gorokhova, *d-Operators in Banach Lattices*
(`arXiv:2401.08792`), under standard Lean axioms:

1. **Proposition 3**: `isDWeaklyCompact_tfae`, the 4-way equivalence for
   d-weakly compact operators via Krein's theorem and the Eberlein–Šmulian theorem.
2. **Operator submodules, norm closedness, and enveloping Banach spaces (Theorems 1 & 4,
   Corollaries 1 & 2, and almost variants)**: vector space structures, operator-norm closedness
   (`isClosed_setOf_isDCompact`, `isClosed_setOf_isDWeaklyCompact`, `isClosed_setOf_isDLimited`,
   `isClosed_setOf_isDAndrews`, `isClosed_setOf_isDAlmostLimited`,
   `isClosed_setOf_isDAlmostAndrews`), and completeness of the regular spans under their
   enveloping norms.
3. **KB-space duality and domination (Theorems 2 & 3)**:
   weak nullity of disjoint sequences in relatively weakly compact sets (Aliprantis–Burkinshaw
   Theorem 4.34(a)), Meyer–Nieberg's characterization of KB-space duals (Theorem 2.4.14), the
   characterization `isKBSpace_strongDual_tfae` of when every bounded operator is d-weakly compact,
   and domination for d-compact and d-weakly compact operators when `OrderedDual E` is a KB-space.

## Main declarations

- `Papers.arxiv_2401_08792.isDWeaklyCompact_tfae`
- `Papers.arxiv_2401_08792.dCompactSubmodule`,
  `Papers.arxiv_2401_08792.dWeaklyCompactSubmodule`,
  `Papers.arxiv_2401_08792.dLimitedSubmodule`,
  `Papers.arxiv_2401_08792.dAlmostLimitedSubmodule`,
  `Papers.arxiv_2401_08792.dAndrewsSubmodule`,
  `Papers.arxiv_2401_08792.dAlmostAndrewsSubmodule`
- `Papers.arxiv_2401_08792.isClosed_setOf_isDCompact`,
  `Papers.arxiv_2401_08792.isClosed_setOf_isDWeaklyCompact`,
  `Papers.arxiv_2401_08792.isClosed_setOf_isDLimited`,
  `Papers.arxiv_2401_08792.isClosed_setOf_isDAndrews`,
  `Papers.arxiv_2401_08792.isClosed_setOf_isDAlmostLimited`,
  `Papers.arxiv_2401_08792.isClosed_setOf_isDAlmostAndrews`
- `Papers.arxiv_2401_08792.completeSpace_envelopingSpace_dCompactSubmodule`,
  `Papers.arxiv_2401_08792.completeSpace_envelopingSpace_dWeaklyCompactSubmodule`,
  `Papers.arxiv_2401_08792.completeSpace_envelopingSpace_dLimitedSubmodule`,
  `Papers.arxiv_2401_08792.completeSpace_envelopingSpace_dAndrewsSubmodule`,
  `Papers.arxiv_2401_08792.completeSpace_envelopingSpace_dAlmostLimitedSubmodule`,
  `Papers.arxiv_2401_08792.completeSpace_envelopingSpace_dAlmostAndrewsSubmodule`
- `Papers.arxiv_2401_08792.tendsto_toWeakSpace_zero_of_isDisjointSeq_of_isKBSpace_strongDual`,
  `Papers.arxiv_2401_08792.tendsto_toWeakSpace_zero_of_isDisjointSeq_of_isCompact_weakClosure`
- `Papers.arxiv_2401_08792.isKBSpace_strongDual_of_forall_isDisjointSeq_tendsto_weak`
- `Papers.arxiv_2401_08792.isKBSpace_strongDual_tfae`
- `Papers.arxiv_2401_08792.IsDCompact.of_nonneg_le_of_isKBSpace_strongDual`,
  `Papers.arxiv_2401_08792.IsDWeaklyCompact.of_isKBSpace_strongDual`

## Source correspondence (`main.tex`, Sections 2.3, 3, and 4)

- Section 2.3, Proposition 3: `isDWeaklyCompact_tfae`
- Section 3.1, Theorem 1: `isClosed_setOf_isDCompact`,
  `isClosed_setOf_isDWeaklyCompact`
- Section 3.1, Corollary 1: `completeSpace_envelopingSpace_dCompactSubmodule`,
  `completeSpace_envelopingSpace_dWeaklyCompactSubmodule`
- Section 3.2, Theorem 2: `isKBSpace_strongDual_tfae`
- Section 3.3, Theorem 3:
  `IsDCompact.of_nonneg_le_of_isKBSpace_strongDual`,
  `IsDWeaklyCompact.of_isKBSpace_strongDual`
- Section 4.1 & 4.3, Theorem 4 & Corollary 2:
  `isClosed_setOf_isDLimited`, `isClosed_setOf_isDAndrews`,
  `isClosed_setOf_isDAlmostLimited`, `isClosed_setOf_isDAlmostAndrews`, and enveloping
  completeness corollaries

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Pointwise ENNReal BigOperators

namespace Papers.arxiv_2401_08792

/-! ### Section 1: Proposition 3 -/

section Proposition3

private lemma isDisjointBounded_of_pairwiseDisjoint_nonneg_norm_one {E : Type*}
    [SeminormedAddCommGroup E] [Lattice E] {D : Set E} (hD : IsPairwiseDisjoint D)
    (hnorm : ∀ x ∈ D, 0 ≤ x ∧ ‖x‖ = 1) : IsDisjointBounded D :=
  isDisjointBounded_iff.mpr ⟨hD, isBounded_iff_forall_norm_le.mpr ⟨1, fun x hx ↦ (hnorm x hx).2.le⟩⟩

private lemma normalize_part_props_w {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    {D₀ : Set E} (hD₀ : IsPairwiseDisjoint D₀) (hnonneg : ∀ z ∈ D₀, 0 ≤ z)
    (hne0 : ∀ z ∈ D₀, z ≠ 0) :
    IsPairwiseDisjoint ((fun z : E ↦ ‖z‖⁻¹ • z) '' D₀) ∧
      ∀ w ∈ (fun z : E ↦ ‖z‖⁻¹ • z) '' D₀, 0 ≤ w ∧ ‖w‖ = 1 := by
  refine ⟨?_, ?_⟩
  · rw [isPairwiseDisjoint_iff] at hD₀ ⊢
    rintro _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩ hne
    exact VectorLattice.disjoint_smul_left _ (VectorLattice.disjoint_smul_right _
      (hD₀ hz₁ hz₂ fun h ↦ hne (congrArg (fun z : E ↦ ‖z‖⁻¹ • z) h)))
  · rintro _ ⟨z, hz, rfl⟩
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr (hne0 z hz)
    refine ⟨smul_nonneg (inv_nonneg.mpr hpos.le) (hnonneg z hz), ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

private lemma isCompact_closure_toWeakSpace_of_hull_reduction {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : E →L[ℝ] Y)
    (hpos : ∀ N : Set E, IsPairwiseDisjoint N → (∀ x ∈ N, 0 ≤ x ∧ ‖x‖ = 1) →
      IsCompact (_root_.closure (toWeakSpace ℝ Y '' (T '' N))))
    {D : Set E} (hD : IsDisjointBounded D) :
    IsCompact (_root_.closure (toWeakSpace ℝ Y '' (T '' D))) := by
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hD.isBounded
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  let D' : Set E := (fun x ↦ R⁻¹ • x) '' D
  have hD'_disj : IsPairwiseDisjoint D' := by
    rw [isPairwiseDisjoint_iff]
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hne
    exact VectorLattice.disjoint_smul_left R⁻¹ (VectorLattice.disjoint_smul_right R⁻¹
      ((isPairwiseDisjoint_iff.mp hD.isPairwiseDisjoint) hx hy fun h ↦ hne (congrArg _ h)))
  have hD'_norm : ∀ x ∈ D', ‖x‖ ≤ 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact (mul_le_mul_of_nonneg_left ((hR₀ x hx).trans (le_max_left R₀ 1))
      (inv_nonneg.mpr hR.le)).trans_eq (inv_mul_cancel₀ hR.ne')
  let D₁ : Set E := {z : E | ∃ x ∈ D', z = x⁺ ∧ x⁺ ≠ 0}
  let D₂ : Set E := {z : E | ∃ x ∈ D', z = x⁻ ∧ x⁻ ≠ 0}
  let N₁ : Set E := (fun z : E ↦ ‖z‖⁻¹ • z) '' D₁
  let N₂ : Set E := (fun z : E ↦ ‖z‖⁻¹ • z) '' D₂
  obtain ⟨hN₁_disj, hN₁_norm⟩ := normalize_part_props_w (D₀ := D₁)
    (hD'_disj.posPart_image.subset (by rintro _ ⟨x, hx, rfl, _⟩; exact ⟨x, hx, rfl⟩))
    (by rintro _ ⟨x, _, rfl, _⟩; exact posPart_nonneg x)
    (by rintro _ ⟨x, _, rfl, h⟩; exact h)
  obtain ⟨hN₂_disj, hN₂_norm⟩ := normalize_part_props_w (D₀ := D₂)
    (hD'_disj.negPart_image.subset (by rintro _ ⟨x, hx, rfl, _⟩; exact ⟨x, hx, rfl⟩))
    (by rintro _ ⟨x, _, rfl, _⟩; exact negPart_nonneg x)
    (by rintro _ ⟨x, _, rfl, h⟩; exact h)
  let K₁ : Set Y := _root_.closure (convexHull ℝ (T '' N₁ ∪ -(T '' N₁)))
  let K₂ : Set Y := _root_.closure (convexHull ℝ (T '' N₂ ∪ -(T '' N₂)))
  have hsmul_mem_symm : ∀ (S : Set Y) (t : ℝ) {w : Y}, |t| ≤ 1 → w ∈ S →
      t • w ∈ _root_.closure (convexHull ℝ (S ∪ -S)) := by
    intro S t w ht hw
    rw [abs_le] at ht
    refine subset_closure ?_
    have hcomb := convex_convexHull ℝ (S ∪ -S) (subset_convexHull ℝ _ (Or.inl hw))
      (subset_convexHull ℝ _ (Or.inr (Set.neg_mem_neg.mpr hw)))
      (by linarith : 0 ≤ (1 + t) / 2) (by linarith : 0 ≤ (1 - t) / 2) (by ring)
    have heq : ((1 + t) / 2) • w + ((1 - t) / 2) • (-w) = t • w := by
      rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]; congr 1; ring
    rwa [heq] at hcomb
  have hD'_sub : T '' D' ⊆ (K₁ ∪ {0}) + (K₂ ∪ {0}) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : ‖x‖ ≤ 1 := hD'_norm x hx
    have hxp : T x⁺ ∈ K₁ ∪ {0} := by
      by_cases hp0 : x⁺ = 0
      · exact Or.inr (by simp [hp0])
      · left
        have hnorm_le : |‖x⁺‖| ≤ 1 := by
          rw [abs_of_nonneg (norm_nonneg _)]
          exact ((norm_le_norm_of_nonneg_of_le (posPart_nonneg x)
            (sup_le (le_abs_self x) (abs_nonneg x))).trans_eq (norm_abs_eq_norm x)).trans hx1
        have hmem := hsmul_mem_symm (T '' N₁) ‖x⁺‖ hnorm_le
          (mem_image_of_mem T ⟨x⁺, ⟨x, hx, rfl, hp0⟩, rfl⟩)
        rwa [← map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp0), one_smul] at hmem
    have hxm : -T x⁻ ∈ K₂ ∪ {0} := by
      by_cases hm0 : x⁻ = 0
      · exact Or.inr (by simp [hm0])
      · left
        have hnorm_le : |-‖x⁻‖| ≤ 1 := by
          rw [abs_neg, abs_of_nonneg (norm_nonneg _)]
          exact ((norm_le_norm_of_nonneg_of_le (negPart_nonneg x)
            (sup_le (neg_le_abs x) (abs_nonneg x))).trans_eq (norm_abs_eq_norm x)).trans hx1
        have hmem := hsmul_mem_symm (T '' N₂) (-‖x⁻‖) hnorm_le
          (mem_image_of_mem T ⟨x⁻, ⟨x, hx, rfl, hm0⟩, rfl⟩)
        rwa [neg_smul, ← map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hm0),
          one_smul] at hmem
    refine ⟨T x⁺, hxp, -T x⁻, hxm, ?_⟩
    dsimp only; rw [← sub_eq_add_neg, ← map_sub, posPart_sub_negPart]
  have h0_comp : IsCompact (_root_.closure (toWeakSpace ℝ Y '' ({0} : Set Y))) := by simp
  have hK1 : IsCompact (_root_.closure (toWeakSpace ℝ Y '' (K₁ ∪ {0}))) :=
    isCompact_closure_toWeakSpace_union
      (isCompact_closure_toWeakSpace_convexHull_symm (hpos N₁ hN₁_disj hN₁_norm)) h0_comp
  have hK2 : IsCompact (_root_.closure (toWeakSpace ℝ Y '' (K₂ ∪ {0}))) :=
    isCompact_closure_toWeakSpace_union
      (isCompact_closure_toWeakSpace_convexHull_symm (hpos N₂ hN₂_disj hN₂_norm)) h0_comp
  have hTD_sub : T '' D ⊆ R • (T '' D') := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨T (R⁻¹ • x), mem_image_of_mem T ⟨x, hx, rfl⟩, ?_⟩
    dsimp only; rw [map_smul, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  exact isCompact_closure_toWeakSpace_subset hTD_sub
    (isCompact_closure_toWeakSpace_smul
      (isCompact_closure_toWeakSpace_subset hD'_sub (isCompact_closure_toWeakSpace_add hK1 hK2)) R)

/-- **Proposition 3**: Sequential and countable characterizations of
d-weakly compact operators `T : E →L[ℝ] Y` from a normed Riesz space into a Banach space. -/
theorem isDWeaklyCompact_tfae {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : E →L[ℝ] Y) :
    List.TFAE [
      IsDWeaklyCompact T,
      ∀ D : Set E, IsPairwiseDisjoint D → (∀ x ∈ D, 0 ≤ x ∧ ‖x‖ = 1) →
        IsCompact (_root_.closure (toWeakSpace ℝ Y '' (T '' D))),
      IsSigmaDWeaklyCompact T,
      ∀ D : Set E, IsPairwiseDisjoint D → D.Countable → (∀ x ∈ D, 0 ≤ x ∧ ‖x‖ = 1) →
        IsCompact (_root_.closure (toWeakSpace ℝ Y '' (T '' D)))
    ] := by
  tfae_have 1 → 2 := fun hT D hD hnorm ↦
    isDWeaklyCompact_iff.mp hT D (isDisjointBounded_of_pairwiseDisjoint_nonneg_norm_one hD hnorm)
  tfae_have 1 → 3 := fun hT ↦ hT.isSigmaDWeaklyCompact
  tfae_have 3 → 4 := fun hT D hD hc hnorm ↦
    isSigmaDWeaklyCompact_iff.mp hT D
      (isDisjointBounded_of_pairwiseDisjoint_nonneg_norm_one hD hnorm) hc
  tfae_have 2 → 1 := fun h2 ↦
    isDWeaklyCompact_iff.mpr fun D hD ↦ isCompact_closure_toWeakSpace_of_hull_reduction T h2 hD
  tfae_have 4 → 2 := by
    intro h4 D hD hnorm
    refine TauCeti.isCompact_closure_toWeakSpace_iff.mpr fun u hu ↦ ?_
    choose x hxD hxu using hu
    have hcomp : IsCompact (_root_.closure (toWeakSpace ℝ Y '' (T '' Set.range x))) :=
      h4 (Set.range x) (hD.subset (range_subset_iff.mpr hxD)) (countable_range x)
        (by rintro _ ⟨n, rfl⟩; exact hnorm (x n) (hxD n))
    exact TauCeti.isCompact_closure_toWeakSpace_iff.mp hcomp u fun n ↦
      hxu n ▸ mem_image_of_mem T (mem_range_self n)
  tfae_finish

end Proposition3

/-! ### Section 2: Operator Submodules, Norm Closedness, and Enveloping Completeness -/

section SubmodulesAndClosedness

private def dOperatorSubmodule {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Q : (E →L[ℝ] Y) → Prop) (P : Set Y → Prop)
    (hiff : ∀ T : E →L[ℝ] Y, Q T ↔ ∀ D : Set E, IsDisjointBounded D → P (T '' D))
    (hzero : P ({0} : Set Y)) (hadd : ∀ {A B : Set Y}, P A → P B → P (A + B))
    (hsmul : ∀ (c : ℝ) {A : Set Y}, P A → P (c • A))
    (hsub : ∀ {A B : Set Y}, A ⊆ B → P B → P A) : Submodule ℝ (E →L[ℝ] Y) where
  carrier := {T : E →L[ℝ] Y | Q T}
  zero_mem' := (hiff 0).mpr fun _ _ ↦ hsub (by rintro _ ⟨_, _, rfl⟩; simp) hzero
  add_mem' {S T} hS hT := (hiff (S + T)).mpr fun D hD ↦
    hsub (by rintro _ ⟨x, hx, rfl⟩; exact ⟨S x, ⟨x, hx, rfl⟩, T x, ⟨x, hx, rfl⟩, rfl⟩)
      (hadd ((hiff S).mp hS D hD) ((hiff T).mp hT D hD))
  smul_mem' c {T} hT := (hiff (c • T)).mpr fun D hD ↦
    hsub (by rintro _ ⟨x, hx, rfl⟩; exact ⟨T x, ⟨x, hx, rfl⟩, rfl⟩)
      (hsmul c ((hiff T).mp hT D hD))

private lemma exists_approx_of_tendsto_clm {E Y : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : ℕ → E →L[ℝ] Y} {u : E →L[ℝ] Y} (hT : Tendsto T atTop (𝓝 u))
    {D : Set E} (hDbdd : Bornology.IsBounded D) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, u '' D ⊆ (T n) '' D + ε • Metric.closedBall 0 1 := by
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hDbdd
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hT (ε / R) (div_pos hε hR)
  refine ⟨n, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hdist : ‖u x - T n x‖ ≤ ε := by
    have hnorm : ‖u - T n‖ < ε / R := by simpa only [dist_eq_norm, norm_sub_rev] using hn n le_rfl
    calc ‖u x - T n x‖ = ‖(u - T n) x‖ := rfl
      _ ≤ ‖u - T n‖ * ‖x‖ := (u - T n).le_opNorm x
      _ ≤ (ε / R) * R := mul_le_mul hnorm.le ((hR₀ x hx).trans (le_max_left R₀ 1))
          (norm_nonneg x) (div_pos hε hR).le
      _ = ε := div_mul_cancel₀ ε hR.ne'
  refine ⟨T n x, mem_image_of_mem (T n) hx, ε • (ε⁻¹ • (u x - T n x)),
    ⟨ε⁻¹ • (u x - T n x), ?_, rfl⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hε)]
    exact (mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hε.le)).trans_eq (inv_mul_cancel₀ hε.ne')
  · dsimp only; rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul, add_sub_cancel]

private lemma isClosed_setOf_dOperator {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Q : (E →L[ℝ] Y) → Prop) (P : Set Y → Prop)
    (hiff : ∀ T : E →L[ℝ] Y, Q T ↔ ∀ D : Set E, IsDisjointBounded D → P (T '' D))
    (hgroth : ∀ {A : Set Y},
      (∀ ε > (0 : ℝ), ∃ Aε : Set Y, P Aε ∧ A ⊆ Aε + ε • Metric.closedBall 0 1) → P A) :
    IsClosed {T : E →L[ℝ] Y | Q T} := by
  refine isSeqClosed_iff_isClosed.mp fun T u hT hu ↦ (hiff u).mpr fun D hD ↦ hgroth fun ε hε ↦ ?_
  obtain ⟨n, hsub⟩ := exists_approx_of_tendsto_clm hu (IsDisjointBounded.isBounded hD) hε
  exact ⟨T n '' D, (hiff (T n)).mp (hT n) D hD, hsub⟩

/-- The linear subspace `d-K(E, Y)` of d-compact continuous linear operators. -/
def dCompactSubmodule (E Y : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Submodule ℝ (E →L[ℝ] Y) :=
  dOperatorSubmodule IsDCompact (fun A : Set Y ↦ IsCompact (_root_.closure A))
    (fun _ ↦ isDCompact_iff) (by simp)
    (fun {A B} hA hB ↦ by
      have hsum : IsCompact (_root_.closure A + _root_.closure B) := by
        have himg : (fun p : Y × Y ↦ p.1 + p.2) '' (_root_.closure A ×ˢ _root_.closure B) =
            _root_.closure A + _root_.closure B := by ext z; simp [Set.mem_add]
        rw [← himg]; exact (hA.prod hB).image continuous_add
      exact hsum.of_isClosed_subset isClosed_closure
        (closure_minimal (add_subset_add subset_closure subset_closure) hsum.isClosed))
    (fun c {A} hA ↦ by
      have hsmul : IsCompact ((fun y : Y ↦ c • y) '' _root_.closure A) :=
        hA.image (continuous_const_smul c)
      exact hsmul.of_isClosed_subset isClosed_closure (closure_minimal
        (by rintro _ ⟨y, hy, rfl⟩; exact ⟨y, subset_closure hy, rfl⟩) hsmul.isClosed))
    (fun hsub hB ↦ hB.of_isClosed_subset isClosed_closure (closure_mono hsub))

@[simp, grind =]
lemma mem_dCompactSubmodule_iff {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : E →L[ℝ] Y) :
    T ∈ dCompactSubmodule E Y ↔ IsDCompact T := Iff.rfl

/-- The linear subspace `d-W(E, Y)` of d-weakly compact continuous linear operators. -/
def dWeaklyCompactSubmodule (E Y : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Submodule ℝ (E →L[ℝ] Y) :=
  dOperatorSubmodule IsDWeaklyCompact
    (fun A : Set Y ↦ IsCompact (_root_.closure (toWeakSpace ℝ Y '' A)))
    (fun _ ↦ isDWeaklyCompact_iff) (by simp)
    (fun hA hB ↦ isCompact_closure_toWeakSpace_add hA hB)
    (fun c {_} hA ↦ isCompact_closure_toWeakSpace_smul hA c)
    (fun hsub hB ↦ isCompact_closure_toWeakSpace_subset hsub hB)

@[simp, grind =]
lemma mem_dWeaklyCompactSubmodule_iff {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : E →L[ℝ] Y) :
    T ∈ dWeaklyCompactSubmodule E Y ↔ IsDWeaklyCompact T := Iff.rfl

/-- The linear subspace `d-Lim(E, Y)` of d-limited continuous linear operators. -/
def dLimitedSubmodule (E Y : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Submodule ℝ (E →L[ℝ] Y) :=
  dOperatorSubmodule IsDLimited IsLimitedSet (fun _ ↦ isDLimited_iff)
    (isLimitedSet_singleton 0) (fun hA hB ↦ hA.add hB) (fun c {_} hA ↦ hA.smul c)
    (fun hsub hB ↦ hB.subset hsub)

@[simp, grind =]
lemma mem_dLimitedSubmodule_iff {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : E →L[ℝ] Y) :
    T ∈ dLimitedSubmodule E Y ↔ IsDLimited T := Iff.rfl

/-- The linear subspace `d-aLim(E, F)` of d-almost limited continuous linear operators. -/
def dAlmostLimitedSubmodule (E F : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] : Submodule ℝ (E →L[ℝ] F) :=
  dOperatorSubmodule IsDAlmostLimited IsAlmostLimitedSet (fun _ ↦ isDAlmostLimited_iff)
    (isAlmostLimitedSet_singleton 0) (fun hA hB ↦ hA.add hB) (fun c {_} hA ↦ hA.smul c)
    (fun hsub hB ↦ hB.subset hsub)

@[simp, grind =]
lemma mem_dAlmostLimitedSubmodule_iff {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] (T : E →L[ℝ] F) :
    T ∈ dAlmostLimitedSubmodule E F ↔ IsDAlmostLimited T := Iff.rfl

/-- The linear subspace `d-And(E, Y)` of d-Andrews continuous linear operators. -/
def dAndrewsSubmodule (E Y : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Submodule ℝ (E →L[ℝ] Y) :=
  dOperatorSubmodule IsDAndrews IsDunfordPettisSet (fun _ ↦ isDAndrews_iff)
    (isDunfordPettisSet_singleton 0) (fun hA hB ↦ hA.add hB) (fun c {_} hA ↦ hA.smul c)
    (fun hsub hB ↦ hB.subset hsub)

@[simp, grind =]
lemma mem_dAndrewsSubmodule_iff {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : E →L[ℝ] Y) :
    T ∈ dAndrewsSubmodule E Y ↔ IsDAndrews T := Iff.rfl

/-- The linear subspace `d-aAnd(E, F)` of d-almost Andrews continuous linear operators. -/
def dAlmostAndrewsSubmodule (E F : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] : Submodule ℝ (E →L[ℝ] F) :=
  dOperatorSubmodule IsDAlmostAndrews IsAlmostDunfordPettisSet (fun _ ↦ isDAlmostAndrews_iff)
    (isAlmostDunfordPettisSet_singleton 0) (fun hA hB ↦ hA.add hB) (fun c {_} hA ↦ hA.smul c)
    (fun hsub hB ↦ hB.subset hsub)

@[simp, grind =]
lemma mem_dAlmostAndrewsSubmodule_iff {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] (T : E →L[ℝ] F) :
    T ∈ dAlmostAndrewsSubmodule E F ↔ IsDAlmostAndrews T := Iff.rfl

/-- **Theorem 1(i)**: The space of d-compact operators is closed in the
operator norm topology. -/
theorem isClosed_setOf_isDCompact {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] :
    IsClosed {T : E →L[ℝ] Y | IsDCompact T} :=
  isClosed_setOf_dOperator _ _ (fun _ ↦ isDCompact_iff) grothendieck_isCompact_closure

/-- **Theorem 1(ii)**: The space of d-weakly compact operators is closed in
the operator norm topology. -/
theorem isClosed_setOf_isDWeaklyCompact {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] :
    IsClosed {T : E →L[ℝ] Y | IsDWeaklyCompact T} :=
  isClosed_setOf_dOperator _ _ (fun _ ↦ isDWeaklyCompact_iff)
    grothendieck_isCompact_closure_toWeakSpace

/-- **Corollary 1(i)**: The linear span of positive d-compact operators is a
Banach space under its enveloping norm. -/
theorem completeSpace_envelopingSpace_dCompactSubmodule {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] :
    CompleteSpace (EnvelopingSpace (dCompactSubmodule E F)) :=
  instCompleteSpaceEnvelopingSpace (dCompactSubmodule E F) isClosed_setOf_isDCompact

/-- **Corollary 1(ii)**: The linear span of positive d-weakly compact operators
is a Banach space under its enveloping norm. -/
theorem completeSpace_envelopingSpace_dWeaklyCompactSubmodule {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] :
    CompleteSpace (EnvelopingSpace (dWeaklyCompactSubmodule E F)) :=
  instCompleteSpaceEnvelopingSpace (dWeaklyCompactSubmodule E F) isClosed_setOf_isDWeaklyCompact

/-- **Theorem 4(i)**: The space of d-limited operators is closed in the
operator norm topology. -/
theorem isClosed_setOf_isDLimited {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] :
    IsClosed {T : E →L[ℝ] Y | IsDLimited T} :=
  isClosed_setOf_dOperator _ _ (fun _ ↦ isDLimited_iff) grothendieck_isLimitedSet

/-- **Theorem 4(ii)**: The space of d-Andrews operators is closed in the
operator norm topology. -/
theorem isClosed_setOf_isDAndrews {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    IsClosed {T : E →L[ℝ] Y | IsDAndrews T} :=
  isClosed_setOf_dOperator _ _ (fun _ ↦ isDAndrews_iff) grothendieck_isDunfordPettisSet

/-- **Theorem 4, almost limited version**: The space of d-almost limited
operators is closed in the operator norm topology. -/
theorem isClosed_setOf_isDAlmostLimited {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [Lattice F]
    [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] :
    IsClosed {T : E →L[ℝ] F | IsDAlmostLimited T} :=
  isClosed_setOf_dOperator _ _ (fun _ ↦ isDAlmostLimited_iff) grothendieck_isAlmostLimitedSet

/-- **Theorem 4, almost Andrews version**: The space of d-almost Andrews
operators is closed in the operator norm topology. -/
theorem isClosed_setOf_isDAlmostAndrews {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] :
    IsClosed {T : E →L[ℝ] F | IsDAlmostAndrews T} :=
  isClosed_setOf_dOperator _ _ (fun _ ↦ isDAlmostAndrews_iff) grothendieck_isAlmostDunfordPettisSet

/-- **Corollary 2(i)**: The linear span of positive d-limited operators is a
Banach space under its enveloping norm. -/
theorem completeSpace_envelopingSpace_dLimitedSubmodule {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] :
    CompleteSpace (EnvelopingSpace (dLimitedSubmodule E F)) :=
  instCompleteSpaceEnvelopingSpace (dLimitedSubmodule E F) isClosed_setOf_isDLimited

/-- **Corollary 2(ii)**: The linear span of positive d-Andrews operators is a
Banach space under its enveloping norm. -/
theorem completeSpace_envelopingSpace_dAndrewsSubmodule {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] :
    CompleteSpace (EnvelopingSpace (dAndrewsSubmodule E F)) :=
  instCompleteSpaceEnvelopingSpace (dAndrewsSubmodule E F) isClosed_setOf_isDAndrews

/-- **Corollary 2, almost limited version**: The linear span of positive
d-almost limited operators is a Banach space under its enveloping norm. -/
theorem completeSpace_envelopingSpace_dAlmostLimitedSubmodule {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] :
    CompleteSpace (EnvelopingSpace (dAlmostLimitedSubmodule E F)) :=
  instCompleteSpaceEnvelopingSpace (dAlmostLimitedSubmodule E F) isClosed_setOf_isDAlmostLimited

/-- **Corollary 2, almost Andrews version**: The linear span of positive
d-almost Andrews operators is a Banach space under its enveloping norm. -/
theorem completeSpace_envelopingSpace_dAlmostAndrewsSubmodule {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] :
    CompleteSpace (EnvelopingSpace (dAlmostAndrewsSubmodule E F)) :=
  instCompleteSpaceEnvelopingSpace (dAlmostAndrewsSubmodule E F) isClosed_setOf_isDAlmostAndrews

end SubmodulesAndClosedness

/-! ### Section 3: KB-Space Duality and Domination -/

section KBSpaceDuality

section CarrierFunctionals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

omit [PosSMulMono ℝ E] in
private lemma bddAbove_carrierSet (ψ : StrongDual ℝ E) {v w : E} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    BddAbove (Set.range fun N : ℕ ↦ ψ (v ⊓ N • w)) := by
  refine ⟨‖ψ‖ * ‖v‖, ?_⟩
  rintro _ ⟨N, rfl⟩
  have h0 : 0 ≤ v ⊓ N • w := le_inf hv (nsmul_nonneg hw N)
  exact (Real.le_norm_self _).trans ((ψ.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_le_norm_of_nonneg_of_le h0 inf_le_left) (norm_nonneg ψ)))

private noncomputable def carrierCone (ψ : StrongDual ℝ E) (w v : E) : ℝ :=
  sSup (Set.range fun N : ℕ ↦ ψ (v ⊓ N • w))

omit [PosSMulMono ℝ E] in
private lemma carrierCone_nonneg (ψ : StrongDual ℝ E) {w v : E} (hw : 0 ≤ w) (hv : 0 ≤ v) :
    0 ≤ carrierCone ψ w v := by
  have h0 : ψ (v ⊓ (0 : ℕ) • w) = 0 := by rw [zero_nsmul, inf_of_le_right hv, map_zero]
  exact h0 ▸ le_csSup (bddAbove_carrierSet ψ hv hw) ⟨0, rfl⟩

omit [PosSMulMono ℝ E] [HasSolidNorm E] in
private lemma carrierCone_le {ψ : StrongDual ℝ E} (hψ : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ ψ x)
    {v : E} (w : E) : carrierCone ψ w v ≤ ψ v := by
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨N, rfl⟩
  have hsub := hψ (sub_nonneg.mpr (inf_le_left (a := v) (b := N • w)))
  rw [map_sub] at hsub; linarith

omit [PosSMulMono ℝ E] in
private lemma carrierCone_add {ψ : StrongDual ℝ E} (hψ : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ ψ x)
    {w u v : E} (hw : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    carrierCone ψ w (u + v) = carrierCone ψ w u + carrierCone ψ w v := by
  have hmono : Monotone ψ := fun a b hab ↦ by
    rw [← sub_nonneg] at hab ⊢; simpa only [map_sub] using hψ hab
  refine le_antisymm ?_ ?_
  · refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨N, rfl⟩
    have hle := hmono (BanachLattice.add_inf_le_add_inf hu hv (nsmul_nonneg hw N))
    rw [map_add] at hle
    exact hle.trans (add_le_add (le_csSup (bddAbove_carrierSet ψ hu hw) ⟨N, rfl⟩)
      (le_csSup (bddAbove_carrierSet ψ hv hw) ⟨N, rfl⟩))
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨N₁, rfl⟩, hN₁⟩ := exists_lt_of_lt_csSup (range_nonempty _)
      (sub_lt_self (carrierCone ψ w u) (half_pos hε))
    obtain ⟨_, ⟨N₂, rfl⟩, hN₂⟩ := exists_lt_of_lt_csSup (range_nonempty _)
      (sub_lt_self (carrierCone ψ w v) (half_pos hε))
    have hsum_le : u ⊓ N₁ • w + v ⊓ N₂ • w ≤ (u + v) ⊓ (N₁ + N₂) • w :=
      le_inf (add_le_add inf_le_left inf_le_left)
        ((add_le_add inf_le_right inf_le_right).trans_eq (add_nsmul w N₁ N₂).symm)
    have hle : ψ (u ⊓ N₁ • w) + ψ (v ⊓ N₂ • w) ≤ carrierCone ψ w (u + v) :=
      (map_add ψ _ _ ▸ hmono hsum_le).trans
        (le_csSup (bddAbove_carrierSet ψ (add_nonneg hu hv) hw) ⟨N₁ + N₂, rfl⟩)
    linarith

private lemma carrierCone_smul {ψ : StrongDual ℝ E} (hψ : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ ψ x)
    {w v : E} (hw : 0 ≤ w) (hv : 0 ≤ v) {c : ℝ} (hc : 0 ≤ c) :
    carrierCone ψ w (c • v) = c * carrierCone ψ w v := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp only [zero_smul, zero_mul, carrierCone]
    have hset : (Set.range fun N : ℕ ↦ ψ ((0 : E) ⊓ N • w)) = {0} := by
      ext r; simp only [mem_range, mem_singleton_iff]
      exact ⟨fun ⟨N, hN⟩ ↦ by rw [← hN, inf_of_le_left (nsmul_nonneg hw N), map_zero],
        fun hr ↦ ⟨0, by simp [hr]⟩⟩
    rw [hset, csSup_singleton]
  · have hmono : Monotone ψ := fun a b hab ↦ by
      rw [← sub_nonneg] at hab ⊢; simpa only [map_sub] using hψ hab
    refine le_antisymm ?_ ?_
    · refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨N, rfl⟩
      obtain ⟨M, hM⟩ := exists_nat_ge ((N : ℝ) / c)
      have hNM : N • w ≤ c • (M • w) := by
        rw [← Nat.cast_smul_eq_nsmul ℝ N w, ← Nat.cast_smul_eq_nsmul ℝ M w, smul_smul]
        exact smul_le_smul_of_nonneg_right ((div_le_iff₀' hcpos).mp hM) hw
      have hinf : (c • v) ⊓ (c • (M • w)) = c • (v ⊓ M • w) :=
        ((OrderIso.smulRight (β := E) hcpos).map_inf v (M • w)).symm
      exact ((hmono (inf_le_inf_left (c • v) hNM)).trans_eq
        (by rw [hinf, map_smul, smul_eq_mul])).trans
        (mul_le_mul_of_nonneg_left (le_csSup (bddAbove_carrierSet ψ hv hw) ⟨M, rfl⟩) hcpos.le)
    · rw [← le_div_iff₀' hcpos]
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨N, rfl⟩
      rw [le_div_iff₀' hcpos]
      obtain ⟨M, hM⟩ := exists_nat_ge (c * (N : ℝ))
      have hNM : c • (N • w) ≤ M • w := by
        rw [← Nat.cast_smul_eq_nsmul ℝ N w, ← Nat.cast_smul_eq_nsmul ℝ M w, smul_smul]
        exact smul_le_smul_of_nonneg_right hM hw
      have hinf : (c • v) ⊓ (c • (N • w)) = c • (v ⊓ N • w) :=
        ((OrderIso.smulRight (β := E) hcpos).map_inf v (N • w)).symm
      have hle : c * ψ (v ⊓ N • w) ≤ ψ ((c • v) ⊓ M • w) := by
        rw [← smul_eq_mul, ← map_smul, ← hinf]
        exact hmono (inf_le_inf_left (c • v) hNM)
      exact hle.trans (le_csSup (bddAbove_carrierSet ψ (smul_nonneg hcpos.le hv) hw) ⟨M, rfl⟩)

private noncomputable def carrierFunctional {ψ : StrongDual ℝ E}
    (hψ : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ ψ x) {w : E} (hw : 0 ≤ w) : StrongDual ℝ E :=
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ carrierCone ψ w x⁺ - carrierCone ψ w x⁻
      map_add' := fun x y ↦ by
        have h : (x + y)⁺ + (x⁻ + y⁻) = (x⁺ + y⁺) + (x + y)⁻ :=
          sub_eq_sub_iff_add_eq_add.mp <| by
            rw [posPart_sub_negPart]
            conv_lhs => rw [← posPart_sub_negPart x, ← posPart_sub_negPart y]
            abel
        have hσ := congrArg (carrierCone ψ w) h
        rw [carrierCone_add hψ hw (posPart_nonneg _)
              (add_nonneg (negPart_nonneg x) (negPart_nonneg y)),
            carrierCone_add hψ hw (negPart_nonneg x) (negPart_nonneg y),
            carrierCone_add hψ hw (add_nonneg (posPart_nonneg x) (posPart_nonneg y))
              (negPart_nonneg _),
            carrierCone_add hψ hw (posPart_nonneg x) (posPart_nonneg y)] at hσ
        linarith
      map_smul' := fun c x ↦ by
        have hpos {a : ℝ} (ha : 0 ≤ a) (z : E) : (a • z)⁺ = a • z⁺ := by
          rcases ha.eq_or_lt with rfl | hapos
          · simp
          · simpa only [posPart_def, OrderIso.smulRight_apply, smul_zero] using
              ((OrderIso.smulRight (β := E) hapos).map_sup z 0).symm
        have hneg {a : ℝ} (ha : 0 ≤ a) (z : E) : (a • z)⁻ = a • z⁻ := by
          rw [← posPart_neg, ← smul_neg, hpos ha, posPart_neg]
        simp only [RingHom.id_apply, smul_eq_mul]
        rcases le_total 0 c with hc | hc
        · rw [hpos hc, hneg hc, carrierCone_smul hψ hw (posPart_nonneg x) hc,
            carrierCone_smul hψ hw (negPart_nonneg x) hc, mul_sub]
        · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
          rw [show c • x = (-c) • (-x) by simp, hpos hnc, hneg hnc, posPart_neg, negPart_neg,
            carrierCone_smul hψ hw (negPart_nonneg x) hnc,
            carrierCone_smul hψ hw (posPart_nonneg x) hnc]
          ring }
  L.mkContinuous ‖ψ‖ fun x ↦ by
    have hp := carrierCone_nonneg ψ hw (posPart_nonneg x)
    have hn := carrierCone_nonneg ψ hw (negPart_nonneg x)
    change ‖carrierCone ψ w x⁺ - carrierCone ψ w x⁻‖ ≤ ‖ψ‖ * ‖x‖
    rw [Real.norm_eq_abs]
    have habs : |carrierCone ψ w x⁺ - carrierCone ψ w x⁻| ≤ carrierCone ψ w |x| := by
      rw [← posPart_add_negPart x,
        carrierCone_add hψ hw (posPart_nonneg x) (negPart_nonneg x), abs_le]
      exact ⟨by linarith, by linarith⟩
    exact habs.trans <| (carrierCone_le hψ w).trans <|
      (Real.le_norm_self _).trans ((ψ.le_opNorm |x|).trans_eq (by rw [norm_abs_eq_norm]))

private lemma carrierFunctional_apply_of_nonneg {ψ : StrongDual ℝ E}
    (hψ : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ ψ x) {w v : E} (hw : 0 ≤ w) (hv : 0 ≤ v) :
    carrierFunctional hψ hw v = carrierCone ψ w v := by
  change carrierCone ψ w v⁺ - carrierCone ψ w v⁻ = carrierCone ψ w v
  rw [posPart_eq_self.mpr hv, negPart_eq_zero.mpr hv]
  have h0 : carrierCone ψ w 0 = 0 :=
    le_antisymm ((carrierCone_le hψ w).trans_eq (map_zero ψ)) (carrierCone_nonneg ψ hw le_rfl)
  rw [h0, sub_zero]

private lemma carrierFunctional_nonneg {ψ : StrongDual ℝ E}
    (hψ : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ ψ x) {w : E} (hw : 0 ≤ w) ⦃v : E⦄ (hv : 0 ≤ v) :
    0 ≤ carrierFunctional hψ hw v := by
  rw [carrierFunctional_apply_of_nonneg hψ hw hv]; exact carrierCone_nonneg ψ hw hv

private lemma carrierFunctional_le {ψ : StrongDual ℝ E}
    (hψ : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ ψ x) {w : E} (hw : 0 ≤ w) ⦃v : E⦄ (hv : 0 ≤ v) :
    carrierFunctional hψ hw v ≤ ψ v := by
  rw [carrierFunctional_apply_of_nonneg hψ hw hv]; exact carrierCone_le hψ w

private lemma carrierFunctional_apply_self {ψ : StrongDual ℝ E}
    (hψ : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ ψ x) {w : E} (hw : 0 ≤ w) :
    carrierFunctional hψ hw w = ψ w := by
  refine le_antisymm (carrierFunctional_le hψ hw hw) ?_
  rw [carrierFunctional_apply_of_nonneg hψ hw hw]
  have h1 : ψ w = ψ (w ⊓ (1 : ℕ) • w) := by rw [one_nsmul, inf_idem]
  rw [h1]; exact le_csSup (bddAbove_carrierSet ψ hw hw) ⟨1, rfl⟩

private lemma carrierFunctional_apply_eq_zero_of_disjoint {ψ : StrongDual ℝ E}
    (hψ : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ ψ x) {w z : E} (hw : 0 ≤ w)
    (hdisj : VectorLattice.Disjoint z w) :
    carrierFunctional hψ hw z = 0 := by
  have hpos_disj : z⁺ ⊓ w = 0 := (VectorLattice.disjoint_iff_of_nonneg (posPart_nonneg z) hw).mp
    (VectorLattice.disjoint_of_abs_le_left
      (by rw [abs_of_nonneg (posPart_nonneg z)]; exact sup_le (le_abs_self z) (abs_nonneg z)) hdisj)
  have hneg_disj : z⁻ ⊓ w = 0 := (VectorLattice.disjoint_iff_of_nonneg (negPart_nonneg z) hw).mp
    (VectorLattice.disjoint_of_abs_le_left
      (by rw [abs_of_nonneg (negPart_nonneg z)]; exact sup_le (neg_le_abs z) (abs_nonneg z)) hdisj)
  have hzero_of {u : E} (hu : 0 ≤ u) (hud : u ⊓ w = 0) : carrierCone ψ w u = 0 := by
    refine le_antisymm (csSup_le (range_nonempty _) ?_) (carrierCone_nonneg ψ hw hu)
    rintro _ ⟨N, rfl⟩; change ψ (u ⊓ N • w) ≤ 0
    rw [BanachLattice.inf_nsmul_eq_zero hu hw hud N, map_zero]
  change carrierCone ψ w z⁺ - carrierCone ψ w z⁻ = 0
  rw [hzero_of (posPart_nonneg z) hpos_disj, hzero_of (negPart_nonneg z) hneg_disj, sub_zero]

private lemma disjoint_carrierFunctional {ψ : StrongDual ℝ E}
    (hψ : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ ψ x) {w₁ w₂ : E} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hdisj : VectorLattice.Disjoint w₁ w₂) :
    VectorLattice.Disjoint (OrderedDual.toOrderedDual (carrierFunctional hψ hw₁))
      (OrderedDual.toOrderedDual (carrierFunctional hψ hw₂)) := by
  let φ₁ : OrderedDual E := OrderedDual.toOrderedDual (carrierFunctional hψ hw₁)
  let φ₂ : OrderedDual E := OrderedDual.toOrderedDual (carrierFunctional hψ hw₂)
  have hφ₁ : 0 ≤ φ₁ := OrderedDual.nonneg_iff.mpr fun v hv ↦ carrierFunctional_nonneg hψ hw₁ hv
  have hφ₂ : 0 ≤ φ₂ := OrderedDual.nonneg_iff.mpr fun v hv ↦ carrierFunctional_nonneg hψ hw₂ hv
  rw [VectorLattice.disjoint_iff_of_nonneg hφ₁ hφ₂]
  refine OrderedDual.ext fun x ↦ ?_
  have hnonneg_eq : ∀ v : E, 0 ≤ v → OrderedDual.ofOrderedDual (φ₁ ⊓ φ₂) v = 0 := by
    intro v hv
    refine le_antisymm ?_ (OrderedDual.nonneg_iff.mp (le_inf hφ₁ hφ₂) v hv)
    have hN : ∀ N : ℕ, ψ (v ⊓ N • w₂) ≤ carrierCone ψ w₂ v -
        OrderedDual.ofOrderedDual (φ₁ ⊓ φ₂) v := by
      intro N
      let a : E := v ⊓ N • w₂
      have ha0 : 0 ≤ a := le_inf hv (nsmul_nonneg hw₂ N)
      have h1 : OrderedDual.ofOrderedDual (φ₁ ⊓ φ₂) a ≤ 0 := by
        calc OrderedDual.ofOrderedDual (φ₁ ⊓ φ₂) a ≤ carrierFunctional hψ hw₁ a :=
              (inf_le_left (a := φ₁) (b := φ₂)) a ha0
          _ ≤ carrierFunctional hψ hw₁ (N • w₂) := by
              have hd := carrierFunctional_nonneg hψ hw₁
                (sub_nonneg.mpr (inf_le_right : a ≤ N • w₂))
              rw [map_sub] at hd; linarith
          _ = (N : ℝ) * carrierFunctional hψ hw₁ w₂ := by
              rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul, smul_eq_mul]
          _ = 0 := by
              rw [carrierFunctional_apply_eq_zero_of_disjoint hψ hw₁ hdisj.symm, mul_zero]
      have h2 : OrderedDual.ofOrderedDual (φ₁ ⊓ φ₂) (v - a) ≤
          carrierFunctional hψ hw₂ (v - a) :=
        (inf_le_right (a := φ₁) (b := φ₂)) (v - a) (sub_nonneg.mpr inf_le_left)
      have h3 : ψ a ≤ carrierCone ψ w₂ a := by
        have ha_eq : ψ a = ψ (a ⊓ N • w₂) := by
          rw [inf_of_le_left (inf_le_right : a ≤ N • w₂)]
        rw [ha_eq]; exact le_csSup (bddAbove_carrierSet ψ ha0 hw₂) ⟨N, rfl⟩
      rw [map_sub (OrderedDual.ofOrderedDual (φ₁ ⊓ φ₂)) v a,
        map_sub (carrierFunctional hψ hw₂) v a,
        carrierFunctional_apply_of_nonneg hψ hw₂ hv,
        carrierFunctional_apply_of_nonneg hψ hw₂ ha0] at h2
      linarith
    have hsup : carrierCone ψ w₂ v ≤
        carrierCone ψ w₂ v - OrderedDual.ofOrderedDual (φ₁ ⊓ φ₂) v :=
      csSup_le (range_nonempty _) (by rintro _ ⟨N, rfl⟩; exact hN N)
    linarith
  have hzero : OrderedDual.ofOrderedDual (0 : OrderedDual E) x = 0 := rfl
  rw [hzero, ← posPart_sub_negPart x, map_sub,
    hnonneg_eq x⁺ (posPart_nonneg x), hnonneg_eq x⁻ (negPart_nonneg x), sub_zero]

private lemma sum_carrierFunctional_le {ψ : StrongDual ℝ E}
    (hψ : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ ψ x) {w : ℕ → E}
    (hw : ∀ k, 0 ≤ w k) (hdisj : IsDisjointSeq w) (s : Finset ℕ) :
    ∑ k ∈ s, OrderedDual.toOrderedDual (carrierFunctional hψ (hw k)) ≤
      OrderedDual.toOrderedDual ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact OrderedDual.nonneg_iff.mpr fun _ hx ↦ hψ hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    let A : OrderedDual E := OrderedDual.toOrderedDual (carrierFunctional hψ (hw a))
    let B : OrderedDual E := ∑ k ∈ s, OrderedDual.toOrderedDual (carrierFunctional hψ (hw k))
    have hA0 : 0 ≤ A := OrderedDual.nonneg_iff.mpr fun _ hx ↦ carrierFunctional_nonneg hψ (hw a) hx
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun k _ ↦
      OrderedDual.nonneg_iff.mpr fun _ hx ↦ carrierFunctional_nonneg hψ (hw k) hx
    have hAB_disj : VectorLattice.Disjoint A B := by
      clear ih hB0
      induction s using Finset.induction_on with
      | empty => exact VectorLattice.disjoint_zero_right A
      | insert b t hb iht =>
        dsimp only [B]
        rw [Finset.sum_insert hb]
        exact VectorLattice.disjoint_add_right
          (disjoint_carrierFunctional hψ (hw a) (hw b)
            ((isDisjointSeq_iff.mp hdisj) (fun h ↦ ha (h ▸ Finset.mem_insert_self b t))))
          (iht fun h ↦ ha (Finset.mem_insert_of_mem h))
    rw [VectorLattice.add_eq_sup_of_disjoint_of_nonneg hA0 hB0 hAB_disj]
    exact sup_le (fun _ hx ↦ carrierFunctional_le hψ (hw a) hx) ih

private lemma abs_apply_le_ofOrderedDual_abs (f : StrongDual ℝ E) (x : E) :
    |f x| ≤ OrderedDual.ofOrderedDual |OrderedDual.toOrderedDual f| |x| := by
  let φ := OrderedDual.toOrderedDual f
  have hbound : ∀ z : E, f z ≤ OrderedDual.ofOrderedDual |φ| |z| := fun z ↦ by
    have h1 : OrderedDual.ofOrderedDual φ z⁺ ≤ OrderedDual.ofOrderedDual |φ| z⁺ :=
      (le_abs_self φ) z⁺ (posPart_nonneg z)
    have h2 : -(OrderedDual.ofOrderedDual φ z⁻) ≤ OrderedDual.ofOrderedDual |φ| z⁻ := by
      simpa only [map_neg, neg_apply] using (neg_le_abs φ) z⁻ (negPart_nonneg z)
    have h3 : f z = OrderedDual.ofOrderedDual φ z⁺ - OrderedDual.ofOrderedDual φ z⁻ := by
      change OrderedDual.ofOrderedDual φ z = _; rw [← map_sub, posPart_sub_negPart]
    have h4 : OrderedDual.ofOrderedDual |φ| |z| =
        OrderedDual.ofOrderedDual |φ| z⁺ + OrderedDual.ofOrderedDual |φ| z⁻ := by
      rw [← map_add, posPart_add_negPart]
    linarith
  rw [abs_le]
  refine ⟨?_, hbound x⟩
  have hn := hbound (-x); rw [map_neg, abs_neg] at hn; linarith

omit [PosSMulMono ℝ E] [HasSolidNorm E] in
private lemma abs_apply_le_of_nonneg {φ : StrongDual ℝ E}
    (hφ : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ φ x) (x : E) : |φ x| ≤ φ |x| := by
  have h1 : φ x ≤ φ |x| := by
    have hd := hφ (sub_nonneg.mpr (le_abs_self x)); rw [map_sub] at hd; linarith
  have h2 : -φ x ≤ φ |x| := by
    have hd := hφ (sub_nonneg.mpr (neg_le_abs x)); rw [map_sub, map_neg] at hd; linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

end CarrierFunctionals

section WeakNullAndMeyerNieberg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

variable (E) in
/-- If `OrderedDual E` is a KB-space, then every disjoint bounded sequence in `E` is weakly
null (Meyer-Nieberg, Theorem 2.4.14, `(ii) → (i)`). -/
theorem tendsto_toWeakSpace_zero_of_isDisjointSeq_of_isKBSpace_strongDual
    [IsKBSpace (OrderedDual E)] {x : ℕ → E} (hdisj : IsDisjointSeq x)
    (hbdd : Bornology.IsBounded (Set.range x)) :
    Filter.Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) Filter.atTop (nhds 0) := by
  have h0 : (0 : WeakSpace ℝ E) = toWeakSpace ℝ E 0 := (map_zero _).symm
  rw [h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f; rw [map_zero]
  let ψ : StrongDual ℝ E := OrderedDual.ofOrderedDual |OrderedDual.toOrderedDual f|
  have hψ : ∀ ⦃z : E⦄, 0 ≤ z → 0 ≤ ψ z := fun z hz ↦ OrderedDual.nonneg_iff.mp (abs_nonneg _) z hz
  suffices hpos : Tendsto (fun n ↦ ψ |x n|) atTop (𝓝 0) by
    refine squeeze_zero_norm (fun n ↦ ?_) hpos
    rw [Real.norm_eq_abs]; exact abs_apply_le_ofOrderedDual_abs f (x n)
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hstep : ∀ N : ℕ, ∃ n ≥ N, ε ≤ ψ |x n| := fun N ↦ by
    obtain ⟨n, hn, hge⟩ := hfreq N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hψ (abs_nonneg _))] at hge
    exact ⟨n, hn, hge⟩
  let σ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0))
    fun _ prev ↦ Classical.choose (hstep (prev + 1))
  have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hstep (σ k + 1))).1
  have hσ_ge : ∀ k : ℕ, ε ≤ ψ |x (σ k)| := fun k ↦ by
    cases k with
    | zero => exact (Classical.choose_spec (hstep 0)).2
    | succ k => exact (Classical.choose_spec (hstep (σ k + 1))).2
  let w : ℕ → E := fun k ↦ |x (σ k)|
  have hw0 : ∀ k, 0 ≤ w k := fun k ↦ abs_nonneg _
  have hw_disj : IsDisjointSeq w := hdisj.abs.subseq hσ_mono
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let M : ℝ := max M₀ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hw_norm : ∀ k, ‖w k‖ ≤ M := fun k ↦ by
    dsimp [w]; rw [norm_abs_eq_norm]; exact (hM₀ _ (mem_range_self _)).trans (le_max_left M₀ 1)
  let S : ℕ → OrderedDual E := fun m ↦
    ∑ k ∈ Finset.range (m + 1), OrderedDual.toOrderedDual (carrierFunctional hψ (hw0 k))
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun m ↦ OrderedDual.le_iff.mpr fun z hz ↦ by
    conv_rhs => dsimp only [S]; rw [Finset.sum_range_succ, map_add, add_apply]
    exact le_add_of_nonneg_right (carrierFunctional_nonneg hψ (hw0 (m + 1)) hz)
  have hS_nonneg : ∀ m, 0 ≤ S m := fun m ↦ Finset.sum_nonneg fun k _ ↦
    OrderedDual.nonneg_iff.mpr fun _ hz ↦ carrierFunctional_nonneg hψ (hw0 k) hz
  have hS_bdd : Bornology.IsBounded (Set.range S) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨‖OrderedDual.toOrderedDual ψ‖, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact norm_le_norm_of_nonneg_of_le (hS_nonneg m)
      (sum_carrierFunctional_le hψ hw0 hw_disj (Finset.range (m + 1)))
  obtain ⟨L, hL⟩ := tendsto_of_monotone_norm_bdd_of_isKBSpace hS_mono hS_bdd
  have hdiff : Tendsto (fun m ↦ ‖S (m + 1) - S m‖) atTop (𝓝 0) := by
    simpa [sub_self] using ((hL.comp (tendsto_add_atTop_nat 1)).sub hL).norm
  have hterm_norm : ∀ m, ‖S (m + 1) - S m‖ = ‖carrierFunctional hψ (hw0 (m + 1))‖ := fun m ↦ by
    dsimp only [S]; rw [Finset.sum_range_succ, add_sub_cancel_left, OrderedDual.norm_toOrderedDual]
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hdiff (ε / (2 * M)) (by positivity)
  have hm' := hm m le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hterm_norm] at hm'
  have hε_le : ε ≤ ‖carrierFunctional hψ (hw0 (m + 1))‖ * M := by
    calc ε ≤ ψ (w (m + 1)) := hσ_ge (m + 1)
      _ = carrierFunctional hψ (hw0 (m + 1)) (w (m + 1)) :=
          (carrierFunctional_apply_self hψ (hw0 (m + 1))).symm
      _ ≤ ‖carrierFunctional hψ (hw0 (m + 1))‖ * ‖w (m + 1)‖ :=
          (Real.le_norm_self _).trans ((carrierFunctional hψ (hw0 (m + 1))).le_opNorm _)
      _ ≤ ‖carrierFunctional hψ (hw0 (m + 1))‖ * M :=
          mul_le_mul_of_nonneg_left (hw_norm (m + 1)) (norm_nonneg _)
  have hlt : ‖carrierFunctional hψ (hw0 (m + 1))‖ * M < ε := by
    calc ‖carrierFunctional hψ (hw0 (m + 1))‖ * M < (ε / (2 * M)) * M :=
          mul_lt_mul_of_pos_right hm' hM
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  linarith

private noncomputable def carrierSeqCLM {ψ : StrongDual ℝ E}
    (hψ : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ ψ x) {w : ℕ → E}
    (hw : ∀ k, 0 ≤ w k) (hdisj : IsDisjointSeq w) :
    E →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
  let φ : ℕ → StrongDual ℝ E := fun k ↦ carrierFunctional hψ (hw k)
  have hsum : ∀ z : E, Summable (fun k ↦ ‖φ k z‖) ∧ ∑' k, ‖φ k z‖ ≤ ‖ψ‖ * ‖z‖ := by
    intro z
    have hfin : ∀ s : Finset ℕ, ∑ k ∈ s, ‖φ k z‖ ≤ ‖ψ‖ * ‖z‖ := fun s ↦ by
      calc ∑ k ∈ s, ‖φ k z‖ ≤ ∑ k ∈ s, φ k |z| :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [Real.norm_eq_abs]
              exact abs_apply_le_of_nonneg (carrierFunctional_nonneg hψ (hw k)) z
        _ = OrderedDual.ofOrderedDual (∑ k ∈ s, OrderedDual.toOrderedDual (φ k)) |z| := by
            simp [OrderedDual.ofOrderedDual_toOrderedDual]
        _ ≤ ψ |z| := sum_carrierFunctional_le hψ hw hdisj s |z| (abs_nonneg z)
        _ ≤ ‖ψ‖ * ‖|z|‖ := (Real.le_norm_self _).trans (ψ.le_opNorm |z|)
        _ = ‖ψ‖ * ‖z‖ := by rw [norm_abs_eq_norm]
    have hs := summable_of_sum_range_le (fun _ ↦ norm_nonneg _) fun n ↦ hfin (Finset.range n)
    exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩
  LinearMap.mkContinuous
    { toFun := fun z ↦ ⟨fun k ↦ φ k z, memℓp_gen (p := 1) (by simpa using (hsum z).1)⟩
      map_add' := fun z₁ z₂ ↦ by ext k; exact map_add (φ k) z₁ z₂
      map_smul' := fun c z ↦ by ext k; exact map_smul (φ k) c z }
    ‖ψ‖ fun z ↦ by
      have hnorm : ‖(⟨fun k ↦ φ k z, memℓp_gen (p := 1) (by simpa using (hsum z).1)⟩ :
          lp (fun _ : ℕ ↦ ℝ) 1)‖ = ∑' k, ‖φ k z‖ := by
        simpa using lp.norm_rpow_eq_tsum (p := 1) (by norm_num)
          ⟨fun k ↦ φ k z, memℓp_gen (p := 1) (by simpa using (hsum z).1)⟩
      change ‖(⟨fun k ↦ φ k z, _⟩ : lp (fun _ : ℕ ↦ ℝ) 1)‖ ≤ ‖ψ‖ * ‖z‖
      rw [hnorm]; exact (hsum z).2

/-- **Aliprantis–Burkinshaw Theorem 4.34(a)**: in a normed Riesz space `E`, every disjoint sequence
contained in a relatively weakly compact subset of `E` is weakly null. -/
theorem tendsto_toWeakSpace_zero_of_isDisjointSeq_of_isCompact_weakClosure
    {W : Set E} (hW : IsCompact (closure (toWeakSpace ℝ E '' W)))
    {x : ℕ → E} (hxW : ∀ n, x n ∈ W) (hdisj : IsDisjointSeq x) :
    Filter.Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) Filter.atTop (nhds 0) := by
  have h0 : (0 : WeakSpace ℝ E) = toWeakSpace ℝ E 0 := (map_zero _).symm
  rw [h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f; rw [map_zero]
  let ψ : StrongDual ℝ E := OrderedDual.ofOrderedDual |OrderedDual.toOrderedDual f|
  have hψ : ∀ ⦃z : E⦄, 0 ≤ z → 0 ≤ ψ z := fun z hz ↦ OrderedDual.nonneg_iff.mp (abs_nonneg _) z hz
  suffices hpos : Tendsto (fun n ↦ ψ |x n|) atTop (𝓝 0) by
    refine squeeze_zero_norm (fun n ↦ ?_) hpos
    rw [Real.norm_eq_abs]; exact abs_apply_le_ofOrderedDual_abs f (x n)
  have hpart : ∀ (u : ℕ → E) (hu0 : ∀ k, 0 ≤ u k), IsDisjointSeq u →
      (∀ k n, k ≠ n → VectorLattice.Disjoint (x n) (u k)) →
      (∀ k, carrierFunctional hψ (hu0 k) (x k) = carrierFunctional hψ (hu0 k) (u k) ∨
        carrierFunctional hψ (hu0 k) (x k) = -carrierFunctional hψ (hu0 k) (u k)) →
      Tendsto (fun k ↦ ψ (u k)) atTop (𝓝 0) := by
    intro u hu0 hudisj hcross hdiag
    let Φ : E →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 := carrierSeqCLM hψ hu0 hudisj
    have hΦ_tendsto : Tendsto (fun n ↦ Φ (x n)) atTop (𝓝 0) := by
      refine tendsto_of_subseq_tendsto fun σ hσ ↦ ?_
      have hW_img : IsCompact ((WeakSpace.map Φ) '' closure (toWeakSpace ℝ E '' W)) :=
        hW.image (WeakSpace.map Φ).continuous
      have hsub_cl : closure (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) '' (Φ '' W)) ⊆
          (WeakSpace.map Φ) '' closure (toWeakSpace ℝ E '' W) :=
        closure_minimal (by rintro _ ⟨_, ⟨z, hzW, rfl⟩, rfl⟩
                            exact ⟨toWeakSpace ℝ E z, subset_closure ⟨z, hzW, rfl⟩, rfl⟩)
          hW_img.isClosed
      obtain ⟨y, η, hη, hy⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
        (hW_img.of_isClosed_subset isClosed_closure hsub_cl) (fun k ↦ ⟨x (σ k), hxW (σ k), rfl⟩)
      have hy0 : y = 0 := by
        ext m
        have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hy)
          (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 m)
        have hev0 : ∀ᶠ k in atTop, lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 m (Φ (x (σ (η k)))) = 0 := by
          filter_upwards [(hσ.comp hη.tendsto_atTop).eventually_gt_atTop m] with k hk
          exact carrierFunctional_apply_eq_zero_of_disjoint hψ (hu0 m)
            (hcross m (σ (η k)) (Nat.ne_of_lt hk))
        exact tendsto_nhds_unique heval (tendsto_nhds_of_eventually_eq hev0)
      rw [hy0] at hy; exact ⟨η, lp.tendsto_of_tendsto_toWeakSpace_one hy⟩
    refine squeeze_zero (fun k ↦ hψ (hu0 k)) (fun k ↦ ?_)
      (by simpa only [norm_zero] using hΦ_tendsto.norm)
    have hself : ψ (u k) = |Φ (x k) k| := by
      rw [← carrierFunctional_apply_self hψ (hu0 k)]
      change carrierFunctional hψ (hu0 k) (u k) = |carrierFunctional hψ (hu0 k) (x k)|
      rcases hdiag k with h | h <;> rw [h] <;>
        simp [abs_of_nonneg (carrierFunctional_nonneg hψ (hu0 k) (hu0 k))]
    rw [hself]; exact lp.norm_apply_le_norm one_ne_zero (Φ (x k)) k
  have hposPart : Tendsto (fun k ↦ ψ (x k)⁺) atTop (𝓝 0) :=
    hpart (fun k ↦ (x k)⁺) (fun k ↦ posPart_nonneg (x k)) hdisj.posPart
      (fun k n hkn ↦ VectorLattice.disjoint_of_abs_le_right
        (by rw [abs_of_nonneg (posPart_nonneg _)]; exact sup_le (le_abs_self _) (abs_nonneg _))
        ((isDisjointSeq_iff.mp hdisj) hkn.symm))
      (fun k ↦ Or.inl <| by
        have hsum : x k + (x k)⁻ = (x k)⁺ := (sub_eq_iff_eq_add.mp (posPart_sub_negPart (x k))).symm
        have hz : carrierFunctional hψ (posPart_nonneg (x k)) (x k)⁻ = 0 :=
          carrierFunctional_apply_eq_zero_of_disjoint hψ (posPart_nonneg (x k))
            (VectorLattice.disjoint_posPart_negPart (x k)).symm
        have hmap := congrArg (carrierFunctional hψ (posPart_nonneg (x k))) hsum
        rw [map_add] at hmap
        exact (add_zero _).symm.trans ((congrArg (_ + ·) hz).symm.trans hmap))
  have hnegPart : Tendsto (fun k ↦ ψ (x k)⁻) atTop (𝓝 0) :=
    hpart (fun k ↦ (x k)⁻) (fun k ↦ negPart_nonneg (x k)) hdisj.negPart
      (fun k n hkn ↦ VectorLattice.disjoint_of_abs_le_right
        (by rw [abs_of_nonneg (negPart_nonneg _)]; exact sup_le (neg_le_abs _) (abs_nonneg _))
        ((isDisjointSeq_iff.mp hdisj) hkn.symm))
      (fun k ↦ Or.inr <| by
        have hsum : x k + (x k)⁻ = (x k)⁺ := (sub_eq_iff_eq_add.mp (posPart_sub_negPart (x k))).symm
        have hz : carrierFunctional hψ (negPart_nonneg (x k)) (x k)⁺ = 0 :=
          carrierFunctional_apply_eq_zero_of_disjoint hψ (negPart_nonneg (x k))
            (VectorLattice.disjoint_posPart_negPart (x k))
        have hmap := congrArg (carrierFunctional hψ (negPart_nonneg (x k))) hsum
        rw [map_add] at hmap
        exact eq_neg_of_add_eq_zero_left (hmap.trans hz))
  have habs_eq : (fun n ↦ ψ |x n|) = fun n ↦ ψ (x n)⁺ + ψ (x n)⁻ := by
    ext n; rw [← posPart_add_negPart (x n), map_add]
  rw [habs_eq]; simpa only [add_zero] using hposPart.add hnegPart

omit [HasSolidNorm E] in
private lemma disjoint_posPart_sub_of_one_le_mul {a b : E} (ha : 0 ≤ a)
    {C η : ℝ} (hη : 0 < η) (hCη : 1 ≤ C * η) :
    VectorLattice.Disjoint (a - η • b)⁺ (b - C • a)⁺ := by
  let p := (a - η • b)⁺
  let q := (b - C • a)⁺
  have hpq : 0 ≤ p ⊓ q := le_inf (posPart_nonneg _) (posPart_nonneg _)
  have hηq : η • (p ⊓ q) ≤ (a - η • b)⁻ := by
    have hpos_smul : η • (b - C • a)⁺ = (η • (b - C • a))⁺ := by
      simpa only [posPart_def, OrderIso.smulRight_apply, smul_zero] using
        ((OrderIso.smulRight (β := E) hη).map_sup (b - C • a) 0)
    have hsub_le : η • (b - C • a) ≤ η • b - a := by
      rw [smul_sub, smul_smul]
      refine sub_le_sub_left ?_ (η • b)
      calc a = (1 : ℝ) • a := (one_smul ℝ a).symm
        _ ≤ (η * C) • a := smul_le_smul_of_nonneg_right (mul_comm C η ▸ hCη) ha
    calc η • (p ⊓ q) ≤ η • (b - C • a)⁺ := smul_le_smul_of_nonneg_left inf_le_right hη.le
      _ = (η • (b - C • a))⁺ := hpos_smul
      _ ≤ (η • b - a)⁺ := sup_le_sup_right hsub_le 0
      _ = (a - η • b)⁻ := by rw [← neg_sub, ← posPart_neg]
  let r : ℝ := min 1 η
  have hr : 0 < r := lt_min zero_lt_one hη
  have hr_le : r • (p ⊓ q) ≤ (a - η • b)⁺ ⊓ (a - η • b)⁻ :=
    le_inf ((smul_le_smul_of_nonneg_right (min_le_left 1 η) hpq).trans_eq (one_smul ℝ _) |>.trans
      inf_le_left) ((smul_le_smul_of_nonneg_right (min_le_right 1 η) hpq).trans hηq)
  rw [(VectorLattice.disjoint_iff_of_nonneg (posPart_nonneg _) (negPart_nonneg _)).mp
    (VectorLattice.disjoint_posPart_negPart _)] at hr_le
  have hpq0 : p ⊓ q = 0 := le_antisymm
    (by simpa [hr.ne'] using smul_le_smul_of_nonneg_left hr_le (inv_nonneg.mpr hr.le)) hpq
  exact (VectorLattice.disjoint_iff_of_nonneg (posPart_nonneg _) (posPart_nonneg _)).mpr hpq0

/-- **Meyer-Nieberg Theorem 2.4.14 (`(i) → (ii)`)**: if every disjoint bounded sequence in a
Banach lattice `E` is weakly null, then `OrderedDual E` is a KB-space. -/
theorem isKBSpace_strongDual_of_forall_isDisjointSeq_tendsto_weak [CompleteSpace E]
    (h : ∀ x : ℕ → E, IsDisjointSeq x → Bornology.IsBounded (Set.range x) →
      Filter.Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) Filter.atTop (nhds 0)) :
    IsKBSpace (OrderedDual E) := by
  refine isKBSpace_of_forall_monotone_norm_bdd fun φ hφ_mono hφ0 hφ_bdd ↦ CompleteSpace.complete ?_
  by_contra hnc
  change ¬ CauchySeq φ at hnc
  rw [Metric.cauchySeq_iff] at hnc; push Not at hnc
  obtain ⟨ε₀, hε₀, hjump⟩ := hnc
  have hstep : ∀ m : ℕ, ∃ k > m, ε₀ ≤ ‖φ k - φ m‖ := fun m ↦ by
    obtain ⟨p, hp, q, hq, hpq⟩ := hjump (m + 1)
    rw [dist_eq_norm] at hpq
    rcases le_total p q with hle | hle
    · refine ⟨q, by omega, ?_⟩
      rw [norm_sub_rev] at hpq
      exact hpq.trans (norm_le_norm_of_nonneg_of_le (sub_nonneg.mpr (hφ_mono hle))
        (sub_le_sub_left (hφ_mono (by omega : m ≤ p)) (φ q)))
    · refine ⟨p, by omega, hpq.trans (norm_le_norm_of_nonneg_of_le (sub_nonneg.mpr (hφ_mono hle))
        (sub_le_sub_left (hφ_mono (by omega : m ≤ q)) (φ p)))⟩
  let idx : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ Classical.choose (hstep prev)
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun k ↦
    (Classical.choose_spec (hstep (idx k))).1
  let δ : ℕ → OrderedDual E := fun k ↦ φ (idx (k + 1)) - φ (idx k)
  have hδ0 : ∀ k, 0 ≤ δ k := fun k ↦ sub_nonneg.mpr (hφ_mono (hidx_mono.monotone (Nat.le_succ k)))
  have hδ_norm : ∀ k, ε₀ ≤ ‖δ k‖ := fun k ↦ (Classical.choose_spec (hstep (idx k))).2
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hφ_bdd
  let M : ℝ := max M₀ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hφ_norm : ∀ n, ‖φ n‖ ≤ M := fun n ↦ (hM₀ _ (mem_range_self n)).trans (le_max_left M₀ 1)
  have hδ_sum_le : ∀ (N : ℕ) {u : E}, 0 ≤ u →
      ∑ k ∈ Finset.range N, OrderedDual.ofOrderedDual (δ k) u ≤ M * ‖u‖ := by
    intro N u hu
    have htel : ∑ k ∈ Finset.range N, δ k = φ (idx N) - φ (idx 0) := by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; dsimp [δ]; abel
    have hle1 : ∑ k ∈ Finset.range N, OrderedDual.ofOrderedDual (δ k) u =
        OrderedDual.ofOrderedDual (φ (idx N) - φ (idx 0)) u := by rw [← htel]; simp
    have hle2 : OrderedDual.ofOrderedDual (φ (idx N) - φ (idx 0)) u ≤
        OrderedDual.ofOrderedDual (φ (idx N)) u := by
      rw [map_sub, sub_apply]; linarith [OrderedDual.nonneg_iff.mp (hφ0 (idx 0)) u hu]
    exact hle1.trans_le (hle2.trans <| (Real.le_norm_self _).trans <|
      ((OrderedDual.ofOrderedDual (φ (idx N))).le_opNorm u).trans <|
        mul_le_mul_of_nonneg_right (hφ_norm (idx N)) (norm_nonneg u))
  have hδ_tendsto_zero : ∀ u : E, 0 ≤ u →
      Tendsto (fun k ↦ OrderedDual.ofOrderedDual (δ k) u) atTop (𝓝 0) := fun u hu ↦
    (summable_of_sum_range_le (fun k ↦ OrderedDual.nonneg_iff.mp (hδ0 k) u hu)
      fun N ↦ hδ_sum_le N hu).tendsto_atTop_zero
  let ε : ℝ := ε₀ / 2
  have hε : 0 < ε := half_pos hε₀
  have hex_w : ∀ k : ℕ, ∃ z : E, 0 ≤ z ∧ ‖z‖ ≤ 1 ∧ ε < OrderedDual.ofOrderedDual (δ k) z := by
    intro k
    have hlt : ε < ‖OrderedDual.ofOrderedDual (δ k)‖ := (half_lt_self hε₀).trans_le (hδ_norm k)
    by_contra hno; push Not at hno
    refine hlt.not_ge (ContinuousLinearMap.opNorm_le_bound _ hε.le fun y ↦ ?_)
    by_cases hy0 : ‖y‖ = 0
    · rw [hy0, mul_zero]; rw [norm_eq_zero.mp hy0, map_zero, norm_zero]
    · have hypos : 0 < ‖y‖ := (norm_nonneg y).lt_of_ne' hy0
      let z : E := ‖y‖⁻¹ • |y|
      have hznorm : ‖z‖ ≤ 1 := by
        dsimp [z]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hypos),
          norm_abs_eq_norm, inv_mul_cancel₀ hy0]
      have hval := hno z (smul_nonneg (inv_nonneg.mpr hypos.le) (abs_nonneg y)) hznorm
      dsimp [z] at hval; rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hypos, Real.norm_eq_abs] at *
      exact (abs_apply_le_of_nonneg (fun _ hx ↦ OrderedDual.nonneg_iff.mp (hδ0 k) _ hx) y).trans
        (hval.trans_eq (mul_comm _ _))
  choose w hw0 hw_norm hw_gt using hex_w
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (4 * M / ε)
  have hK₀_bound : M * (2 : ℝ)⁻¹ ^ K₀ < ε / 4 := by
    have hgt : 4 * M / ε < (2 : ℝ) ^ K₀ := hK₀.trans (by exact_mod_cast Nat.lt_two_pow_self)
    rw [div_lt_iff₀ hε] at hgt
    rw [inv_pow, ← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) four_pos]; linarith
  have hmem_foldr : ∀ (l : List ℕ) (a : ℕ), a ∈ l → a ≤ l.foldr max 0 := by
    intro l; induction l with
    | nil => simp
    | cons b t ihList =>
      intro a ha; rcases List.mem_cons.mp ha with rfl | hat
      · exact le_max_left _ _
      · exact (ihList a hat).trans (le_max_right _ _)
  let stepList : (l : List ℕ) → {m : ℕ // (∀ a ∈ l, a < m) ∧
      OrderedDual.ofOrderedDual (δ m) ((2 : ℝ) ^ (K₀ + l.length) • (l.map w).sum) < ε / 4} :=
    fun l ↦ by
      let Al : E := (2 : ℝ) ^ (K₀ + l.length) • (l.map w).sum
      have hAl0 : 0 ≤ Al := smul_nonneg (by positivity)
        (List.sum_nonneg fun z hz ↦ by
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz; exact hw0 a)
      have hev : ∀ᶠ m in atTop, (∀ a ∈ l, a < m) ∧ OrderedDual.ofOrderedDual (δ m) Al < ε / 4 :=
        (eventually_atTop.mpr ⟨l.foldr max 0 + 1, fun m hm a ha ↦
          Nat.lt_of_le_of_lt (hmem_foldr l a ha) (Nat.lt_of_succ_le hm)⟩).and
          ((hδ_tendsto_zero Al hAl0).eventually (gt_mem_nhds (by positivity)))
      exact ⟨Classical.choose hev.exists, Classical.choose_spec hev.exists⟩
  let L : ℕ → List ℕ := Nat.rec [] fun _ l ↦ l ++ [(stepList l).1]
  let n : ℕ → ℕ := fun k ↦ (stepList (L k)).1
  have hL_len : ∀ k, (L k).length = k := fun k ↦ by
    induction k with | zero => rfl | succ k ih => simp [L, ih]
  have hL_sum : ∀ k, ((L k).map w).sum = ∑ j ∈ Finset.range k, w (n j) := fun k ↦ by
    induction k with
    | zero => simp [L]
    | succ k ih => simp [L, n, Finset.sum_range_succ, ih]
  let u : ℕ → E := fun k ↦ w (n k)
  let A : ℕ → E := fun k ↦ (2 : ℝ) ^ (K₀ + k) • ∑ j ∈ Finset.range k, u j
  let B : ℕ → E := fun k ↦ ∑' r : ℕ, (2 : ℝ)⁻¹ ^ (K₀ + k + 1 + r) • u (k + 1 + r)
  have hB_summable : ∀ k : ℕ,
      Summable (fun r : ℕ ↦ (2 : ℝ)⁻¹ ^ (K₀ + k + 1 + r) • u (k + 1 + r)) := fun k ↦ by
    refine Summable.of_norm_bounded (summable_geometric_two.mul_left ((2 : ℝ)⁻¹ ^ (K₀ + k + 1)))
      fun r ↦ ?_
    calc ‖(2 : ℝ)⁻¹ ^ (K₀ + k + 1 + r) • u (k + 1 + r)‖
        = (2 : ℝ)⁻¹ ^ (K₀ + k + 1) * ((1 / 2 : ℝ) ^ r * ‖u (k + 1 + r)‖) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_add, mul_assoc,
              one_div]
      _ ≤ (2 : ℝ)⁻¹ ^ (K₀ + k + 1) * ((1 / 2 : ℝ) ^ r * 1) := by gcongr; exact hw_norm _
      _ = (2 : ℝ)⁻¹ ^ (K₀ + k + 1) * (1 / 2 : ℝ) ^ r := by ring
  have hB0 : ∀ k, 0 ≤ B k := fun k ↦ tsum_nonneg fun r ↦ smul_nonneg (by positivity) (hw0 _)
  have hB_norm : ∀ k, ‖B k‖ ≤ (2 : ℝ)⁻¹ ^ K₀ := fun k ↦ by
    have hgeom : HasSum (fun r : ℕ ↦ (2 : ℝ)⁻¹ ^ (K₀ + k + 1 + r))
        ((2 : ℝ)⁻¹ ^ (K₀ + k + 1) * 2) := by
      have hg : HasSum (fun r : ℕ ↦ (1 / 2 : ℝ) ^ r) 2 := by
        convert hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        norm_num
      simpa only [one_div, pow_add] using hg.mul_left ((2 : ℝ)⁻¹ ^ (K₀ + k + 1))
    refine (tsum_of_norm_bounded hgeom fun r ↦ ?_).trans ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (hw_norm _) (by positivity)).trans_eq (mul_one _)
    · rw [pow_succ, mul_assoc]; norm_num
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_right K₀ k)
  let x : ℕ → E := fun k ↦ (u k - A k - B k)⁺
  have hx0 : ∀ k, 0 ≤ x k := fun k ↦ posPart_nonneg _
  have hx_le_u : ∀ k, x k ≤ u k := fun k ↦ by
    have hAB0 : (0 : E) ≤ A k + B k :=
      add_nonneg (smul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hw0 _)) (hB0 k)
    exact sup_le ((sub_le_self (u k) hAB0).trans' (by rw [sub_sub])) (hw0 _)
  have hx_bdd : Bornology.IsBounded (Set.range x) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by
      rintro _ ⟨k, rfl⟩; exact (norm_le_norm_of_nonneg_of_le (hx0 k) (hx_le_u k)).trans (hw_norm _)⟩
  have hx_disj : IsDisjointSeq x := by
    suffices hlt : ∀ k m, k < m → VectorLattice.Disjoint (x k) (x m) from
      isDisjointSeq_iff.mpr fun k m hkm ↦
        (lt_or_gt_of_ne hkm).elim (hlt k m) fun h ↦ (hlt m k h).symm
    intro k m hkm
    let C : ℝ := (2 : ℝ) ^ (K₀ + m)
    let η : ℝ := (2 : ℝ)⁻¹ ^ (K₀ + m)
    have hCη : 1 ≤ C * η := by
      dsimp [C, η]; rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    have hxk_le : |x k| ≤ |(u k - η • u m)⁺| := by
      rw [abs_of_nonneg (hx0 k), abs_of_nonneg (posPart_nonneg _)]
      refine sup_le_sup_right ?_ 0
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hkm
      have hterm : η • u m ≤ B k := by
        have hle := (hB_summable k).le_tsum r (fun j _ ↦ smul_nonneg (by positivity) (hw0 _))
        have hidx : K₀ + k + 1 + r = K₀ + m := by omega
        have hidx2 : k + 1 + r = m := by omega
        simpa only [hidx, hidx2, η] using hle
      have hA0 : 0 ≤ A k := smul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hw0 _)
      exact (sub_le_sub (sub_le_sub_left hA0 (u k)) hterm).trans_eq (by rw [sub_zero])
    have hxm_le : |x m| ≤ |(u m - C • u k)⁺| := by
      rw [abs_of_nonneg (hx0 m), abs_of_nonneg (posPart_nonneg _)]
      refine sup_le_sup_right ?_ 0
      have hterm : C • u k ≤ A m := smul_le_smul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ hw0 _) (Finset.mem_range.mpr hkm)) (by positivity)
      exact (sub_le_sub (sub_le_sub_left hterm (u m)) (hB0 m)).trans_eq (by rw [sub_zero])
    exact VectorLattice.disjoint_of_abs_le_left hxk_le
      (VectorLattice.disjoint_of_abs_le_right hxm_le
        (disjoint_posPart_sub_of_one_le_mul (hw0 _) (by positivity) hCη))
  have hx_weak : Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) atTop (𝓝 0) := h x hx_disj hx_bdd
  let ψ_sup : StrongDual ℝ E := StrongDual.directedSup
    (S := Set.range fun m ↦ OrderedDual.ofOrderedDual (φ m)) (range_nonempty _)
    (by rintro _ ⟨m, rfl⟩ _ hz; exact OrderedDual.nonneg_iff.mp (hφ0 m) _ hz)
    (by rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩
        exact ⟨OrderedDual.ofOrderedDual (φ (max m₁ m₂)), ⟨max m₁ m₂, rfl⟩,
          fun _ hz ↦ hφ_mono (le_max_left m₁ m₂) _ hz,
          fun _ hz ↦ hφ_mono (le_max_right m₁ m₂) _ hz⟩)
    (by obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hφ_bdd
        exact isBounded_iff_forall_norm_le.mpr ⟨R, by rintro _ ⟨m, rfl⟩; exact hR _ ⟨m, rfl⟩⟩)
  have hψ_eval : Tendsto (fun k ↦ ψ_sup (x k)) atTop (𝓝 0) := by
    have h0 : (0 : WeakSpace ℝ E) = toWeakSpace ℝ E 0 := (map_zero _).symm
    rw [h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hx_weak
    simpa using hx_weak ψ_sup
  have hlow : ∀ k : ℕ, ε / 2 ≤ ψ_sup (x k) := by
    intro k
    have hδ_le_sup : OrderedDual.ofOrderedDual (δ (n k)) (x k) ≤ ψ_sup (x k) := by
      have h1 : OrderedDual.ofOrderedDual (δ (n k)) (x k) ≤
          OrderedDual.ofOrderedDual (φ (idx (n k + 1))) (x k) := by
        dsimp [δ]; rw [map_sub, sub_apply]
        linarith [OrderedDual.nonneg_iff.mp (hφ0 (idx (n k))) (x k) (hx0 k)]
      refine h1.trans ?_
      rw [StrongDual.directedSup_apply_of_nonneg _ _ _ _ (hx0 k)]
      exact le_csSup ⟨max M 0 * ‖x k‖, by
        rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
        exact (Real.le_norm_self _).trans ((_ : StrongDual ℝ E).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right ((hφ_norm m).trans (le_max_left M 0)) (norm_nonneg _)))⟩
        ⟨_, ⟨idx (n k + 1), rfl⟩, rfl⟩
    have hAk_lt : OrderedDual.ofOrderedDual (δ (n k)) (A k) < ε / 4 := by
      have hspec := (stepList (L k)).2.2
      simpa only [hL_len k, hL_sum k] using hspec
    have hBk_lt : OrderedDual.ofOrderedDual (δ (n k)) (B k) < ε / 4 := by
      calc OrderedDual.ofOrderedDual (δ (n k)) (B k)
          ≤ ‖OrderedDual.ofOrderedDual (δ (n k))‖ * ‖B k‖ :=
            (Real.le_norm_self _).trans ((OrderedDual.ofOrderedDual (δ (n k))).le_opNorm _)
        _ ≤ M * (2 : ℝ)⁻¹ ^ K₀ := by
            refine mul_le_mul ?_ (hB_norm k) (norm_nonneg _) hM.le
            calc ‖OrderedDual.ofOrderedDual (δ (n k))‖ = ‖δ (n k)‖ := rfl
              _ ≤ ‖φ (idx (n k + 1))‖ :=
                  norm_le_norm_of_nonneg_of_le (hδ0 (n k)) (sub_le_self _ (hφ0 (idx (n k))))
              _ ≤ M := hφ_norm _
        _ < ε / 4 := hK₀_bound
    have hlin : OrderedDual.ofOrderedDual (δ (n k)) (u k) -
        OrderedDual.ofOrderedDual (δ (n k)) (A k) -
        OrderedDual.ofOrderedDual (δ (n k)) (B k) ≤
        OrderedDual.ofOrderedDual (δ (n k)) (x k) := by
      have hd := OrderedDual.nonneg_iff.mp (hδ0 (n k)) _
        (sub_nonneg.mpr (le_sup_left : u k - A k - B k ≤ x k))
      rw [map_sub (OrderedDual.ofOrderedDual (δ (n k))),
        map_sub (OrderedDual.ofOrderedDual (δ (n k))),
        map_sub (OrderedDual.ofOrderedDual (δ (n k)))] at hd
      change 0 ≤ OrderedDual.ofOrderedDual (δ (n k)) (x k) - _ at hd
      linarith
    have hu_gt := hw_gt (n k)
    linarith
  have hge : ε / 2 ≤ 0 := ge_of_tendsto' hψ_eval hlow
  linarith

private lemma isDWeaklyCompact_of_isKBSpace_orderedDual {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [IsKBSpace (OrderedDual E)] (T : E →L[ℝ] Y) : IsDWeaklyCompact T := by
  refine isDWeaklyCompact_iff.mpr fun D hD ↦ ?_
  refine TauCeti.isCompact_closure_toWeakSpace_iff.mpr fun y hy ↦ ?_
  choose x hxD hxy using hy
  by_cases hfin : (Set.range x).Finite
  · obtain ⟨a, φ, hφ, hφa⟩ := exists_strictMono_const_of_finite_range hfin
    exact ⟨T a, φ, hφ, tendsto_const_nhds.congr fun k ↦ by rw [← hxy (φ k), hφa k]⟩
  · obtain ⟨φ, hφ, hinj⟩ := exists_strictMono_injective_of_infinite_range hfin
    have hx_weak := tendsto_toWeakSpace_zero_of_isDisjointSeq_of_isKBSpace_strongDual E
      (isDisjointSeq_of_mem_of_injective hD.isPairwiseDisjoint (fun k ↦ hxD (φ k)) hinj)
      (hD.isBounded.subset (by rintro _ ⟨k, rfl⟩; exact hxD (φ k)))
    have hT_weak : Tendsto (fun k ↦ toWeakSpace ℝ Y (T (x (φ k)))) atTop
        (𝓝 (toWeakSpace ℝ Y 0)) := by
      rw [← map_zero T]
      exact ((WeakSpace.map T).continuous.tendsto 0).comp hx_weak
    refine ⟨0, φ, hφ, hT_weak.congr fun k ↦ by rw [hxy (φ k)]⟩

end WeakNullAndMeyerNieberg

universe u

/-- **Theorem 3(ii) (`\label{KB-d-K-W-domin}`, strengthened via Theorem 2)**: If `OrderedDual E`
is a KB-space, then every continuous linear operator `S : E →L[ℝ] Y` into a Banach space is
d-weakly compact (in particular, this holds whenever `0 ≤ S ≤ T` with `T` d-weakly compact). -/
theorem IsDWeaklyCompact.of_isKBSpace_strongDual (E : Type*) {Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [IsKBSpace (OrderedDual E)]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : E →L[ℝ] Y) : IsDWeaklyCompact S :=
  isDWeaklyCompact_of_isKBSpace_orderedDual S

/-- **Theorem 2**: For a Banach lattice `E`, every bounded linear operator from
`E` into any Banach space `Y` is d-weakly compact if and only if every bounded linear operator on
`E` is d-weakly compact, if and only if `OrderedDual E` is a KB-space. -/
theorem isKBSpace_strongDual_tfae (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] :
    List.TFAE [
      ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        (T : E →L[ℝ] Y), IsDWeaklyCompact T,
      ∀ T : E →L[ℝ] E, IsDWeaklyCompact T,
      IsKBSpace (OrderedDual E)
    ] := by
  tfae_have 1 → 2 := fun h T ↦ h E T
  tfae_have 2 → 3 := by
    intro h
    refine isKBSpace_strongDual_of_forall_isDisjointSeq_tendsto_weak fun x hdisj hbdd ↦ ?_
    have hcomp : IsCompact
        (_root_.closure (toWeakSpace ℝ E '' (ContinuousLinearMap.id ℝ E '' Set.range x))) :=
      (isDWeaklyCompact_iff.mp (h (ContinuousLinearMap.id ℝ E)))
        (Set.range x) (isDisjointBounded_iff.mpr ⟨hdisj.range, hbdd⟩)
    exact tendsto_toWeakSpace_zero_of_isDisjointSeq_of_isCompact_weakClosure
      (by simpa only [ContinuousLinearMap.coe_id', Set.image_id] using hcomp)
      mem_range_self hdisj
  tfae_have 3 → 1 := fun hKB Y _ _ _ T ↦ IsDWeaklyCompact.of_isKBSpace_strongDual E T
  tfae_finish

/-- **Theorem 3(i)**: If `OrderedDual E` is a KB-space, `0 ≤ S ≤ T`
with `T : E →L[ℝ] F` d-compact, then `S` is d-compact. -/
theorem IsDCompact.of_nonneg_le_of_isKBSpace_strongDual (E : Type*) {F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [IsKBSpace (OrderedDual E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [Lattice F]
    [IsOrderedAddMonoid F] [HasSolidNorm F]
    {S T : E →L[ℝ] F} (hS : IsPositiveOperator S) (hST : OperatorLe S T)
    (hT : IsDCompact T) : IsDCompact S := by
  refine ((isDCompact_tfae S).out 4 1).mp fun D hD _ hnorm ↦ ?_
  refine IsSeqCompact.isCompact fun u hu ↦ ?_
  have hex : ∀ n : ℕ, ∃ x : E, x ∈ D ∧ dist (u n) (S x) < (1 : ℝ) / (n + 1) := fun n ↦
    let ⟨_, ⟨x, hx, rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp (hu n) ((1 : ℝ) / (n + 1)) (by positivity)
    ⟨x, hx, hdist⟩
  choose x hxD hxdist using hex
  suffices hsubseq : ∃ (z : F) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ S (x (φ k))) atTop (𝓝 z) by
    obtain ⟨z, φ, hφ, hlim⟩ := hsubseq
    have hz_mem : z ∈ _root_.closure (S '' D) := isClosed_closure.mem_of_tendsto hlim
      (Eventually.of_forall fun k ↦ subset_closure (mem_image_of_mem S (hxD (φ k))))
    refine ⟨z, hz_mem, φ, hφ, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero] at hlim ⊢
    change Tendsto (fun k ↦ dist (u (φ k)) z) atTop (nhds 0)
    refine squeeze_zero (g := fun k ↦ (1 : ℝ) / (φ k + 1) + dist (S (x (φ k))) z)
      (fun _ ↦ dist_nonneg)
      (fun k ↦ (dist_triangle (u (φ k)) (S (x (φ k))) z).trans
        (add_le_add_left (hxdist (φ k)).le _)) ?_
    simpa only [Function.comp_apply, zero_add] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).add hlim
  by_cases hfin : (Set.range x).Finite
  · obtain ⟨a, φ, hφ, hφa⟩ := exists_strictMono_const_of_finite_range hfin
    refine ⟨S a, φ, hφ, tendsto_const_nhds.congr fun k ↦ by rw [hφa k]⟩
  · obtain ⟨ψ, hψ, hinj⟩ := exists_strictMono_injective_of_infinite_range hfin
    let x' : ℕ → E := x ∘ ψ
    have hx'_disj : IsDisjointSeq x' :=
      isDisjointSeq_of_mem_of_injective hD (fun k ↦ hxD (ψ k)) hinj
    have hx'_bdd : Bornology.IsBounded (Set.range x') :=
      isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨k, rfl⟩; exact (hnorm _ (hxD (ψ k))).2.le⟩
    have hx'_weak :=
      tendsto_toWeakSpace_zero_of_isDisjointSeq_of_isKBSpace_strongDual E hx'_disj hx'_bdd
    have hT_weak : Tendsto (fun k ↦ toWeakSpace ℝ F (T (x' k))) atTop
        (𝓝 (toWeakSpace ℝ F 0)) := by
      rw [← map_zero T]
      exact ((WeakSpace.map T).continuous.tendsto 0).comp hx'_weak
    have hT_comp : IsCompact (_root_.closure (T '' Set.range x')) :=
      (isDCompact_iff.mp hT) (Set.range x') (isDisjointBounded_iff.mpr ⟨hx'_disj.range, hx'_bdd⟩)
    obtain ⟨w, _, η, hη, hw⟩ :=
      hT_comp.isSeqCompact fun k ↦ subset_closure (mem_image_of_mem T (mem_range_self k))
    have hw_weak : Tendsto (fun j ↦ toWeakSpace ℝ F (T (x' (η j)))) atTop
        (𝓝 (toWeakSpace ℝ F w)) :=
      ((toWeakSpaceCLM ℝ F).continuous.tendsto w).comp hw
    have hw0 : w = 0 := (toWeakSpace ℝ F).injective
      (tendsto_nhds_unique hw_weak (hT_weak.comp hη.tendsto_atTop))
    rw [hw0] at hw
    have hT_norm : Tendsto (fun j ↦ ‖T (x' (η j))‖) atTop (𝓝 0) := by
      have hn := hw.norm
      simpa only [Function.comp_def, norm_zero] using hn
    refine ⟨0, ψ ∘ η, hψ.comp hη, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hT_norm
    have hxj0 : 0 ≤ x' (η j) := (hnorm _ (hxD (ψ (η j)))).1
    exact norm_le_norm_of_nonneg_of_le ((isPositiveOperator_iff S).mp hS hxj0)
      ((operatorLe_iff S T).mp hST hxj0)

end KBSpaceDuality

end Papers.arxiv_2401_08792

end
