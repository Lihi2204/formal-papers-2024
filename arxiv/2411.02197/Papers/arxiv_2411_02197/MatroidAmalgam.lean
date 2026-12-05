module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Boglárka Gehér, András
   Imolay, László Lovász, Balázs Maga, Tamás Schwarcz, "Matroid products via submodular
   coupling", arXiv:2411.02197, https://arxiv.org/abs/2411.02197, DOI:
   https://doi.org/10.19086/aic.2026.11. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.FinsetUnion
public import Papers.arxiv_2411_02197.Defs
public import Papers.arxiv_2411_02197.SubmodularCoupling

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card

/-!
# Matroid Couplings, Direct-Sum Copy Matroids, and Proper Amalgams

This module formalizes free and proper matroid amalgams, horizontal and vertical direct-sum copy
matroids, the general amalgam-plus-loops coupling criterion, and the explicit proper-amalgam
coupling matroid `matroidCoupling` from Section 3.3.1 of Kristóf Bérczi, Boglárka Gehér, András
Imolay, László Lovász, Balázs Maga, and Tamás Schwarcz, *Matroid Products via Submodular Coupling*
(`arXiv:2411.02197v3`), under standard Lean axioms. Base-rectangle multiplicativity,
fiber-restriction isomorphisms, and universal rank-$r$ projection powers on $[n]^{N_{r,n}}$ are
formalized in `Papers.«arxiv-2411.02197».MatroidIsoCount`.

## Main declarations

* `amalgamRank_submod_of_isModularMatroid`, `isMatroidRankOn_amalgamRank_of_submod`,
  `isFreeAmalgam_of_amalgamRank_submod`: submodularity and free-amalgam properties of
  `Matroid.amalgamRank`.
* `rowCopyMatroid`, `colCopyMatroid`, `rowCopyMatroid_restrict_prod`,
  `colCopyMatroid_restrict_prod`, `rowCol_restrict_inter_eq`, `rowCol_isModular_inter`,
  `isMatroidCoupling_of_amalgam_and_loops`: direct-sum copy matroids on $M_1.E \times B_2$ and
  $B_1 \times M_2.E$ and the general amalgam-plus-loops coupling theorem.
* `matroidCoupling`, `matroidCoupling_isLoop_of_mem_sdiff`,
  `matroidCoupling_restrict_eq_properAmalgam`, `matroidCoupling_restrict_isAmalgam`,
  `isMatroidCoupling_matroidCoupling`, `matroidCoupling_rk_eq_sInf`: explicit coupling matroid on
  $M_1.E \times M_2.E$ associated with bases $B_1, B_2$, proper-amalgam recovery, and
  superset-infimum rank formula.

## Source correspondence

In `coupling_aic.tex` (`arXiv:2411.02197v3`, Section 3.3.1, `\label{sec:local}`):
* Proposition 3.11 (`\label{prop:amalgam}`):
  `amalgamRank_submod_of_isModularMatroid`, `isMatroidRankOn_amalgamRank_of_submod`,
  `isFreeAmalgam_of_amalgamRank_submod`.
* Theorem 3.12 (`\label{thm:coupalgam}`): `rowCopyMatroid`, `colCopyMatroid`,
  `rowCopyMatroid_restrict_prod`, `colCopyMatroid_restrict_prod`, `rowCol_restrict_inter_eq`,
  `rowCol_isModular_inter`, `matroidCoupling_isLoop_of_mem_sdiff`,
  `matroidCoupling_restrict_eq_properAmalgam`, `matroidCoupling_restrict_isAmalgam`,
  `isMatroidCoupling_of_amalgam_and_loops`.
* Corollary 3.7 (`\label{cor:matroid}`): `matroidCoupling`,
  `isMatroidCoupling_matroidCoupling`, `matroidCoupling_rk_eq_sInf` (with rectangle
  multiplicativity, fiber isomorphisms, and existence corollaries in `MatroidIsoCount`).
-/

public section

namespace Papers.arxiv_2411_02197

open Set Function Matroid

/-! ### 1. Submodularity of `amalgamRank` and Free Amalgams -/

section FreeAmalgamProps
variable {α : Type*} {N₁ N₂ : Matroid α}

/-- If the common restriction $N_1 \upharpoonright (N_1.E \cap N_2.E)$ of two finite-rank matroids
$N_1$ and $N_2$ agreeing on $N_1.E \cap N_2.E$ is modular, then `Matroid.amalgamRank N₁ N₂` is
submodular on $N_1.E \cup N_2.E$. -/
theorem amalgamRank_submod_of_isModularMatroid [N₁.RankFinite] [N₂.RankFinite]
    (hagree : N₁ ↾ (N₁.E ∩ N₂.E) = N₂ ↾ (N₁.E ∩ N₂.E))
    (hmod : (N₁ ↾ (N₁.E ∩ N₂.E)).IsModularMatroid)
    {X Y : Set α} (hX : X ⊆ N₁.E ∪ N₂.E) (hY : Y ⊆ N₁.E ∪ N₂.E) :
    amalgamRank N₁ N₂ (X ∩ Y) + amalgamRank N₁ N₂ (X ∪ Y) ≤
      amalgamRank N₁ N₂ X + amalgamRank N₁ N₂ Y :=
  (isMatroidRankOn_amalgamRank hagree hmod).submod hX hY

/-- Without assuming modularity of $N_1 \upharpoonright (N_1.E \cap N_2.E)$, if
`Matroid.amalgamRank N₁ N₂` is submodular on $N_1.E \cup N_2.E$, then `amalgamRank N₁ N₂`
satisfies the finite matroid rank axioms `IsMatroidRankOn (N₁.E ∪ N₂.E)`. -/
theorem isMatroidRankOn_amalgamRank_of_submod [N₁.RankFinite] [N₂.RankFinite]
    (hagree : N₁ ↾ (N₁.E ∩ N₂.E) = N₂ ↾ (N₁.E ∩ N₂.E))
    (hsub : ∀ X ⊆ N₁.E ∪ N₂.E, ∀ Y ⊆ N₁.E ∪ N₂.E,
      amalgamRank N₁ N₂ (X ∩ Y) + amalgamRank N₁ N₂ (X ∪ Y) ≤
        amalgamRank N₁ N₂ X + amalgamRank N₁ N₂ Y) :
    IsMatroidRankOn (N₁.E ∪ N₂.E) (amalgamRank N₁ N₂) := by
  refine ⟨Nat.eq_zero_of_le_zero ((amalgamRank_le_xi (by simp) (empty_subset _)).trans_eq
    (amalgamXi_empty N₁ N₂)), ?_, hsub⟩
  intro X hXE e heE
  refine ⟨amalgamRank_mono N₁ N₂ (subset_insert e X), ?_⟩
  obtain ⟨Y, hXY, hYE, hYeq⟩ := exists_amalgamRank_eq_xi N₁ N₂ X
  rw [inter_eq_self_of_subset_left hXE] at hXY
  have hle := amalgamRank_le_xi (M₁ := N₁) (M₂ := N₂) (X := insert e X) (Y := insert e Y)
    (inter_subset_left.trans (insert_subset_insert hXY)) (insert_subset heE hYE)
  have hins := amalgamXi_insert_le hagree Y e
  omega

/-- Without assuming modularity of $N_1 \upharpoonright (N_1.E \cap N_2.E)$, whenever
`Matroid.amalgamRank N₁ N₂` is submodular on $N_1.E \cup N_2.E$, the induced matroid on
$N_1.E \cup N_2.E$ is a free amalgam of $N_1$ and $N_2$. -/
theorem isFreeAmalgam_of_amalgamRank_submod [N₁.Finite] [N₂.Finite]
    (hagree : N₁ ↾ (N₁.E ∩ N₂.E) = N₂ ↾ (N₁.E ∩ N₂.E))
    (hsub : ∀ X ⊆ N₁.E ∪ N₂.E, ∀ Y ⊆ N₁.E ∪ N₂.E,
      amalgamRank N₁ N₂ (X ∩ Y) + amalgamRank N₁ N₂ (X ∪ Y) ≤
        amalgamRank N₁ N₂ X + amalgamRank N₁ N₂ Y) :
    IsFreeAmalgam
      (ofSubmodularRank (N₁.ground_finite.union N₂.ground_finite) (amalgamRank N₁ N₂)
        (isMatroidRankOn_amalgamRank_of_submod hagree hsub))
      N₁ N₂ := by
  have hrk := isMatroidRankOn_amalgamRank_of_submod hagree hsub
  set N := ofSubmodularRank (N₁.ground_finite.union N₂.ground_finite) (amalgamRank N₁ N₂) hrk
  have hind_of_rk : ∀ {M : Matroid α} {I : Set α},
      I.Finite → I ⊆ M.E → M.rk I = I.ncard → M.Indep I := fun {M I} hIfin hIE heq ↦ by
    obtain ⟨B, hB⟩ := M.exists_isBasis I
    exact (eq_of_subset_of_ncard_le hB.subset (by rw [← hB.rk_eq_ncard, heq]) hIfin) ▸ hB.indep
  have hres₁ : N ↾ N₁.E = N₁ := by
    refine ext_indep rfl fun I hIE ↦ ?_
    rw [restrict_ground_eq] at hIE
    rw [restrict_indep_iff, and_iff_left hIE, ofSubmodularRank_indep_iff,
      and_iff_right (hIE.trans subset_union_left), amalgamRank_of_subset_left hagree hIE]
    exact ⟨hind_of_rk (N₁.set_finite I hIE) hIE, Indep.rk_eq_ncard⟩
  have hres₂ : N ↾ N₂.E = N₂ := by
    refine ext_indep rfl fun I hIE ↦ ?_
    rw [restrict_ground_eq] at hIE
    rw [restrict_indep_iff, and_iff_left hIE, ofSubmodularRank_indep_iff,
      and_iff_right (hIE.trans subset_union_right), amalgamRank_of_subset_right hagree hIE]
    exact ⟨hind_of_rk (N₂.set_finite I hIE) hIE, Indep.rk_eq_ncard⟩
  rw [isFreeAmalgam_iff]
  refine ⟨⟨rfl, hres₁, hres₂⟩, fun N' hN' I hI ↦ ?_⟩
  have _ : N'.Finite := hN'.finite
  have hIE : I ⊆ N₁.E ∪ N₂.E := hN'.ground_eq ▸ hI.subset_ground
  obtain ⟨Y, hIY, _, hYeq⟩ := exists_amalgamRank_eq_xi N₁ N₂ I
  rw [inter_eq_self_of_subset_left hIE] at hIY
  have hle : I.ncard ≤ amalgamRank N₁ N₂ I := by
    rw [hYeq, ← hI.rk_eq_ncard]
    exact (N'.rk_mono hIY).trans (hN'.rk_le_xi Y)
  exact ofSubmodularRank_indep_iff.mpr ⟨hIE, le_antisymm
    (hrk.le_ncard hIE ((N₁.ground_finite.union N₂.ground_finite).subset hIE)) hle⟩

end FreeAmalgamProps

/-! ### 2. Row/Column Copy Matroids and Amalgam-Plus-Loops Couplings -/

section CopyMatroidsAndCoupalgam
variable {S₁ S₂ : Type*}

private def rowFiberEmbed (e₂ : S₂) : S₁ ↪ S₁ × S₂ :=
  ⟨fun x ↦ (x, e₂), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩

private def colFiberEmbed (e₁ : S₁) : S₂ ↪ S₁ × S₂ :=
  ⟨fun y ↦ (e₁, y), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩

@[simp] private lemma rowFiberEmbed_apply (e₂ : S₂) (x : S₁) :
    rowFiberEmbed e₂ x = (x, e₂) := by rfl

@[simp] private lemma colFiberEmbed_apply (e₁ : S₁) (y : S₂) :
    colFiberEmbed e₁ y = (e₁, y) := by rfl

private lemma rowFiber_ground (M₁ : Matroid S₁) (e₂ : S₂) :
    (M₁.mapEmbedding (rowFiberEmbed e₂)).E = M₁.E ×ˢ {e₂} := by
  ext ⟨x, y⟩
  simp only [mapEmbedding_ground_eq, mem_image, rowFiberEmbed_apply, Prod.mk.injEq,
    mem_prod, mem_singleton_iff]
  exact ⟨fun ⟨a, ha, hx, hy⟩ ↦ ⟨hx ▸ ha, hy.symm⟩, fun ⟨hx, hy⟩ ↦ ⟨x, hx, rfl, hy.symm⟩⟩

private lemma colFiber_ground (e₁ : S₁) (M₂ : Matroid S₂) :
    (M₂.mapEmbedding (colFiberEmbed e₁)).E = {e₁} ×ˢ M₂.E := by
  ext ⟨x, y⟩
  simp only [mapEmbedding_ground_eq, mem_image, colFiberEmbed_apply, Prod.mk.injEq,
    mem_prod, mem_singleton_iff]
  exact ⟨fun ⟨b, hb, hx, hy⟩ ↦ ⟨hx.symm, hy ▸ hb⟩, fun ⟨hx, hy⟩ ↦ ⟨y, hy, hx.symm, rfl⟩⟩

private lemma rowFiber_pairwiseDisjoint (M₁ : Matroid S₁) (B₂ : Set S₂) :
    Pairwise (Disjoint on fun e₂ : ↥B₂ ↦ (M₁.mapEmbedding (rowFiberEmbed e₂.1)).E) := by
  intro u v huv
  rw [Function.onFun, rowFiber_ground, rowFiber_ground]
  refine disjoint_left.mpr fun ⟨x, y⟩ h₁ h₂ ↦ huv (Subtype.ext ?_)
  exact (mem_singleton_iff.mp h₁.2).symm.trans (mem_singleton_iff.mp h₂.2)

private lemma colFiber_pairwiseDisjoint (B₁ : Set S₁) (M₂ : Matroid S₂) :
    Pairwise (Disjoint on fun e₁ : ↥B₁ ↦ (M₂.mapEmbedding (colFiberEmbed e₁.1)).E) := by
  intro u v huv
  rw [Function.onFun, colFiber_ground, colFiber_ground]
  refine disjoint_left.mpr fun ⟨x, y⟩ h₁ h₂ ↦ huv (Subtype.ext ?_)
  exact (mem_singleton_iff.mp h₁.1).symm.trans (mem_singleton_iff.mp h₂.1)

/-- The direct sum $\bigoplus_{e_2 \in B_2} M_1$ on ground set $M_1.E \times B_2$, formed via
`Matroid.disjointSigma` of embedded horizontal copies $M_1 \times \{e_2\}$. -/
noncomputable def rowCopyMatroid (M₁ : Matroid S₁) (B₂ : Set S₂) : Matroid (S₁ × S₂) :=
  Matroid.disjointSigma (fun e₂ : ↥B₂ ↦ M₁.mapEmbedding (rowFiberEmbed e₂.1))
    (rowFiber_pairwiseDisjoint M₁ B₂)

/-- The direct sum $\bigoplus_{e_1 \in B_1} M_2$ on ground set $B_1 \times M_2.E$, formed via
`Matroid.disjointSigma` of embedded vertical copies $\{e_1\} \times M_2$. -/
noncomputable def colCopyMatroid (B₁ : Set S₁) (M₂ : Matroid S₂) : Matroid (S₁ × S₂) :=
  Matroid.disjointSigma (fun e₁ : ↥B₁ ↦ M₂.mapEmbedding (colFiberEmbed e₁.1))
    (colFiber_pairwiseDisjoint B₁ M₂)

@[simp] lemma rowCopyMatroid_ground (M₁ : Matroid S₁) (B₂ : Set S₂) :
    (rowCopyMatroid M₁ B₂).E = M₁.E ×ˢ B₂ := by
  ext ⟨x, y⟩
  simp only [rowCopyMatroid, disjointSigma_ground_eq, mem_iUnion, rowFiber_ground,
    mem_prod, mem_singleton_iff, Subtype.exists]
  exact ⟨fun ⟨e₂, he₂, hx, hy⟩ ↦ ⟨hx, hy ▸ he₂⟩, fun ⟨hx, hy⟩ ↦ ⟨y, hy, hx, rfl⟩⟩

@[simp] lemma colCopyMatroid_ground (B₁ : Set S₁) (M₂ : Matroid S₂) :
    (colCopyMatroid B₁ M₂).E = B₁ ×ˢ M₂.E := by
  ext ⟨x, y⟩
  simp only [colCopyMatroid, disjointSigma_ground_eq, mem_iUnion, colFiber_ground,
    mem_prod, mem_singleton_iff, Subtype.exists]
  exact ⟨fun ⟨e₁, he₁, hx, hy⟩ ↦ ⟨hx ▸ he₁, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨x, hx, rfl, hy⟩⟩

/-- When `M₁` and `B₂` are finite, `rowCopyMatroid M₁ B₂` is a finite matroid. -/
instance instFiniteRowCopyMatroid (M₁ : Matroid S₁) [M₁.Finite] (B₂ : Set S₂) [Finite B₂] :
    (rowCopyMatroid M₁ B₂).Finite :=
  ⟨by rw [rowCopyMatroid_ground]; exact M₁.ground_finite.prod (toFinite B₂)⟩

/-- When `B₁` and `M₂` are finite, `colCopyMatroid B₁ M₂` is a finite matroid. -/
instance instFiniteColCopyMatroid (B₁ : Set S₁) [Finite B₁] (M₂ : Matroid S₂) [M₂.Finite] :
    (colCopyMatroid B₁ M₂).Finite :=
  ⟨by rw [colCopyMatroid_ground]; exact (toFinite B₁).prod M₂.ground_finite⟩

lemma rowCopyMatroid_finite (M₁ : Matroid S₁) [M₁.Finite] {B₂ : Set S₂} (hB₂ : B₂.Finite) :
    (rowCopyMatroid M₁ B₂).Finite :=
  ⟨by rw [rowCopyMatroid_ground]; exact M₁.ground_finite.prod hB₂⟩

lemma colCopyMatroid_finite {B₁ : Set S₁} (hB₁ : B₁.Finite) (M₂ : Matroid S₂) [M₂.Finite] :
    (colCopyMatroid B₁ M₂).Finite :=
  ⟨by rw [colCopyMatroid_ground]; exact hB₁.prod M₂.ground_finite⟩

@[simp] lemma rowCopyMatroid_indep_iff {M₁ : Matroid S₁} {B₂ : Set S₂} {I : Set (S₁ × S₂)} :
    (rowCopyMatroid M₁ B₂).Indep I ↔
      I ⊆ M₁.E ×ˢ B₂ ∧ ∀ e₂ ∈ B₂, M₁.Indep (ySlice I e₂) := by
  have hunion : (⋃ e₂ : ↥B₂, (M₁.mapEmbedding (rowFiberEmbed e₂.1)).E) = M₁.E ×ˢ B₂ := by
    rw [← disjointSigma_ground_eq (h := rowFiber_pairwiseDisjoint M₁ B₂)]
    exact rowCopyMatroid_ground M₁ B₂
  rw [rowCopyMatroid, disjointSigma_indep_iff, hunion]
  have hpre : ∀ e₂, I ⊆ M₁.E ×ˢ B₂ →
      rowFiberEmbed e₂ ⁻¹' (I ∩ (M₁.E ×ˢ {e₂})) = ySlice I e₂ := fun e₂ hsub ↦ by
    ext x
    simp only [mem_preimage, rowFiberEmbed_apply, mem_inter_iff, mem_prod, mem_singleton_iff,
      and_true, mem_ySlice_iff]
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, (hsub hx).1⟩⟩
  refine ⟨fun ⟨h, hsub⟩ ↦ ⟨hsub, fun e₂ he₂ ↦ ?_⟩, fun ⟨hsub, h⟩ ↦ ⟨fun ⟨e₂, he₂⟩ ↦ ?_, hsub⟩⟩
  · have hi := (mapEmbedding_indep_iff.mp (rowFiber_ground M₁ e₂ ▸ h ⟨e₂, he₂⟩)).1
    rwa [hpre e₂ hsub] at hi
  · rw [rowFiber_ground, mapEmbedding_indep_iff, hpre e₂ hsub]
    exact ⟨h e₂ he₂, fun ⟨x, _⟩ ⟨_, _, rfl⟩ ↦ ⟨x, rfl⟩⟩

private lemma colCopyMatroid_eq_mapEquiv_swap (B₁ : Set S₁) (M₂ : Matroid S₂) :
    colCopyMatroid B₁ M₂ = (rowCopyMatroid M₂ B₁).mapEquiv (Equiv.prodComm S₂ S₁) := by
  refine ext_indep (by ext ⟨x, y⟩; simp) fun I _ ↦ ?_
  rw [mapEquiv_indep_iff, rowCopyMatroid_indep_iff]
  have hunion : (⋃ e₁ : ↥B₁, (M₂.mapEmbedding (colFiberEmbed e₁.1)).E) = B₁ ×ˢ M₂.E := by
    rw [← disjointSigma_ground_eq (h := colFiber_pairwiseDisjoint B₁ M₂)]
    exact colCopyMatroid_ground B₁ M₂
  rw [colCopyMatroid, disjointSigma_indep_iff, hunion]
  have hsub_iff : (Equiv.prodComm S₂ S₁).symm '' I ⊆ M₂.E ×ˢ B₁ ↔ I ⊆ B₁ ×ˢ M₂.E := by
    refine ⟨fun h ⟨x, y⟩ hp ↦ ?_, ?_⟩
    · have h' := h (mem_image_of_mem _ hp)
      exact ⟨h'.2, h'.1⟩
    · rintro h _ ⟨⟨x, y⟩, hp, rfl⟩
      exact ⟨(h hp).2, (h hp).1⟩
  have hslice : ∀ e₁, ySlice ((Equiv.prodComm S₂ S₁).symm '' I) e₁ = xSlice I e₁ := fun e₁ ↦ by
    ext y; simp
  rw [hsub_iff]
  simp_rw [hslice]
  have hpre : ∀ e₁, I ⊆ B₁ ×ˢ M₂.E →
      colFiberEmbed e₁ ⁻¹' (I ∩ ({e₁} ×ˢ M₂.E)) = xSlice I e₁ := fun e₁ hsub ↦ by
    ext y
    simp only [mem_preimage, colFiberEmbed_apply, mem_inter_iff, mem_prod, mem_singleton_iff,
      true_and, mem_xSlice_iff]
    exact ⟨fun hy ↦ hy.1, fun hy ↦ ⟨hy, (hsub hy).2⟩⟩
  refine ⟨fun ⟨h, hsub⟩ ↦ ⟨hsub, fun e₁ he₁ ↦ ?_⟩, fun ⟨hsub, h⟩ ↦ ⟨fun ⟨e₁, he₁⟩ ↦ ?_, hsub⟩⟩
  · have hi := (mapEmbedding_indep_iff.mp (colFiber_ground e₁ M₂ ▸ h ⟨e₁, he₁⟩)).1
    rwa [hpre e₁ hsub] at hi
  · rw [colFiber_ground, mapEmbedding_indep_iff, hpre e₁ hsub]
    exact ⟨h e₁ he₁, fun ⟨_, y⟩ ⟨_, rfl, _⟩ ↦ ⟨y, rfl⟩⟩

@[simp] lemma colCopyMatroid_indep_iff {B₁ : Set S₁} {M₂ : Matroid S₂} {I : Set (S₁ × S₂)} :
    (colCopyMatroid B₁ M₂).Indep I ↔
      I ⊆ B₁ ×ˢ M₂.E ∧ ∀ e₁ ∈ B₁, M₂.Indep (xSlice I e₁) := by
  rw [colCopyMatroid_eq_mapEquiv_swap, mapEquiv_indep_iff, rowCopyMatroid_indep_iff]
  have hsub : (Equiv.prodComm S₂ S₁).symm '' I ⊆ M₂.E ×ˢ B₁ ↔ I ⊆ B₁ ×ˢ M₂.E := by
    refine ⟨fun h ⟨x, y⟩ hp ↦ ?_, ?_⟩
    · have h' := h (mem_image_of_mem _ hp)
      exact ⟨h'.2, h'.1⟩
    · rintro h _ ⟨⟨x, y⟩, hp, rfl⟩
      exact ⟨(h hp).2, (h hp).1⟩
  have hslice : ∀ e₁, ySlice ((Equiv.prodComm S₂ S₁).symm '' I) e₁ = xSlice I e₁ := fun e₁ ↦ by
    ext y; simp
  simp_rw [hsub, hslice]

/-- If $B_1$ is independent in $M_1$, restricting `rowCopyMatroid M₁ B₂` to $B_1 \times B_2$
recovers `Matroid.freeOn (B₁ ×ˢ B₂)`. -/
theorem rowCopyMatroid_restrict_prod {M₁ : Matroid S₁} {B₁ : Set S₁} (hB₁ : M₁.Indep B₁)
    (B₂ : Set S₂) :
    (rowCopyMatroid M₁ B₂) ↾ (B₁ ×ˢ B₂) = freeOn (B₁ ×ˢ B₂) := by
  refine ext_indep rfl fun I hI ↦ ?_
  rw [restrict_ground_eq] at hI
  rw [restrict_indep_iff, freeOn_indep_iff, and_iff_left hI, iff_true_right hI,
    rowCopyMatroid_indep_iff]
  exact ⟨hI.trans (prod_mono_left hB₁.subset_ground),
    fun e₂ _ ↦ hB₁.subset fun x hx ↦ (hI (mem_ySlice_iff.mp hx)).1⟩

/-- If $B_2$ is independent in $M_2$, restricting `colCopyMatroid B₁ M₂` to $B_1 \times B_2$
recovers `Matroid.freeOn (B₁ ×ˢ B₂)`. -/
theorem colCopyMatroid_restrict_prod (B₁ : Set S₁) {M₂ : Matroid S₂} {B₂ : Set S₂}
    (hB₂ : M₂.Indep B₂) :
    (colCopyMatroid B₁ M₂) ↾ (B₁ ×ˢ B₂) = freeOn (B₁ ×ˢ B₂) := by
  refine ext_indep rfl fun I hI ↦ ?_
  rw [restrict_ground_eq] at hI
  rw [restrict_indep_iff, freeOn_indep_iff, and_iff_left hI, iff_true_right hI,
    colCopyMatroid_indep_iff]
  exact ⟨hI.trans (prod_mono_right hB₂.subset_ground),
    fun e₁ _ ↦ hB₂.subset fun y hy ↦ (hI (mem_xSlice_iff.mp hy)).2⟩

private lemma mapEquiv_rk_symm {α β : Type*} (M : Matroid α) (e : α ≃ β) (X : Set β) :
    (M.mapEquiv e).rk X = M.rk (e.symm '' X) := by
  suffices h : (M.mapEquiv e).eRk X = M.eRk (e.symm '' X) by rw [rk_def, rk_def, h]
  refine le_antisymm (eRk_le_iff.mpr fun I hIX hI ↦ ?_) (eRk_le_iff.mpr fun I hIX hI ↦ ?_)
  · rw [mapEquiv_indep_iff] at hI
    rw [← e.symm.injective.encard_image I]
    exact hI.encard_le_eRk_of_subset (image_mono hIX)
  · have hI' : (M.mapEquiv e).Indep (e '' I) := by
      simpa [mapEquiv_indep_iff, Equiv.symm_image_image] using hI
    have hsub : e '' I ⊆ X := by simpa [Equiv.image_symm_image] using image_mono (f := e) hIX
    rw [← e.injective.encard_image I]
    exact hI'.encard_le_eRk_of_subset hsub

/-- Subset rank in `rowCopyMatroid M₁ B₂` equals the sum of horizontal slice ranks in $M_1$ over
$B_2$. -/
theorem rowCopyMatroid_rk_eq {M₁ : Matroid S₁} [M₁.Finite] {B₂ : Set S₂} (hB₂ : B₂.Finite)
    (Z : Set (S₁ × S₂)) :
    (rowCopyMatroid M₁ B₂).rk Z = ∑ e₂ ∈ hB₂.toFinset, M₁.rk (ySlice Z e₂) := by
  classical
  let _ : Fintype ↥B₂ := hB₂.fintype
  have hrk_i : ∀ u : ↥B₂, (M₁.mapEmbedding (rowFiberEmbed u.1)).rk Z =
      M₁.rk (ySlice Z u.1) := fun ⟨e₂, _⟩ ↦ by
    obtain ⟨I, hI⟩ := M₁.exists_isBasis (ySlice Z e₂ ∩ M₁.E)
    have hB : (M₁.mapEmbedding (rowFiberEmbed e₂)).IsBasis (I ×ˢ {e₂})
        (Z ∩ (M₁.mapEmbedding (rowFiberEmbed e₂)).E) := by
      rw [rowFiber_ground, mapEmbedding_isBasis_iff]
      have hpreI : rowFiberEmbed e₂ ⁻¹' (I ×ˢ {e₂}) = I := by ext x; simp [rowFiberEmbed_apply]
      have hpreZ : rowFiberEmbed e₂ ⁻¹' (Z ∩ (M₁.E ×ˢ {e₂})) = ySlice Z e₂ ∩ M₁.E := by
        ext x; simp [rowFiberEmbed_apply]
      refine ⟨by rwa [hpreI, hpreZ], ?_, fun ⟨x, _⟩ ⟨_, _, rfl⟩ ↦ ⟨x, rfl⟩⟩
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      dsimp only at hx hy
      rw [mem_singleton_iff.mp hy]
      exact ⟨mem_ySlice_iff.mp (hI.subset hx).1, hI.indep.subset_ground hx, rfl⟩
    rw [← (M₁.mapEmbedding (rowFiberEmbed e₂)).rk_inter_ground Z, hB.rk_eq_ncard,
      ← M₁.rk_inter_ground (ySlice Z e₂), hI.rk_eq_ncard, ncard_prod, ncard_singleton, mul_one]
  have hfin_i : ∀ u : ↥B₂, (M₁.mapEmbedding (rowFiberEmbed u.1)).IsRkFinite Z := fun u ↦ by
    have _ : (M₁.mapEmbedding (rowFiberEmbed u.1)).Finite :=
      ⟨by rw [rowFiber_ground]; exact M₁.ground_finite.prod (finite_singleton u.1)⟩
    exact (M₁.mapEmbedding (rowFiberEmbed u.1)).isRkFinite_set Z
  rw [rowCopyMatroid, disjointSigma_rk _ _ hfin_i]
  simp_rw [hrk_i]
  rw [← Finset.sum_attach (s := hB₂.toFinset)]
  exact Finset.sum_bij (fun (u : ↥B₂) _ ↦ ⟨u.1, hB₂.mem_toFinset.mpr u.2⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : {y // y ∈ hB₂.toFinset} ↦ z.1) h))
    (fun ⟨y, hy⟩ _ ↦ ⟨⟨y, hB₂.mem_toFinset.mp hy⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Subset rank in `colCopyMatroid B₁ M₂` equals the sum of vertical slice ranks in $M_2$ over
$B_1$. -/
theorem colCopyMatroid_rk_eq {B₁ : Set S₁} (hB₁ : B₁.Finite) {M₂ : Matroid S₂} [M₂.Finite]
    (Z : Set (S₁ × S₂)) :
    (colCopyMatroid B₁ M₂).rk Z = ∑ e₁ ∈ hB₁.toFinset, M₂.rk (xSlice Z e₁) := by
  rw [colCopyMatroid_eq_mapEquiv_swap, mapEquiv_rk_symm, rowCopyMatroid_rk_eq hB₁]
  refine Finset.sum_congr rfl fun e₁ _ ↦ congrArg M₂.rk ?_
  ext y; simp

private lemma coupling_left_marginal {M₁ : Matroid S₁} {M₂ : Matroid S₂}
    [M₁.Finite] [M₂.Finite] {B₁ : Set S₁} {B₂ : Set S₂}
    (hB₁ : M₁.IsBase B₁) (hB₂ : M₂.IsBase B₂) {M : Matroid (S₁ × S₂)}
    (hME : M.E = M₁.E ×ˢ M₂.E)
    (hloops : ∀ p ∈ (M₁.E \ B₁) ×ˢ (M₂.E \ B₂), M.IsLoop p)
    (hres_row : M ↾ (M₁.E ×ˢ B₂) = rowCopyMatroid M₁ B₂)
    (hres_col : M ↾ (B₁ ×ˢ M₂.E) = colCopyMatroid B₁ M₂)
    {Y₁ : Set S₁} (hY₁ : Y₁ ⊆ M₁.E) :
    M.rk (Y₁ ×ˢ M₂.E) = M₁.rk Y₁ * M₂.rk M₂.E := by
  have _ : M.Finite := ⟨hME ▸ M₁.ground_finite.prod M₂.ground_finite⟩
  obtain ⟨I₁, hI₁, hBY_sub⟩ := (hB₁.indep.inter_right Y₁).subset_isBasis_of_subset
    inter_subset_right hY₁
  have hI₁_subE : I₁ ⊆ M₁.E := hI₁.indep.subset_ground
  have hIB_sub : I₁ ×ˢ B₂ ⊆ M₁.E ×ˢ B₂ := prod_mono_left hI₁_subE
  have hIB_ind_row : (rowCopyMatroid M₁ B₂).Indep (I₁ ×ˢ B₂) :=
    rowCopyMatroid_indep_iff.mpr ⟨hIB_sub, fun e₂ he₂ ↦ by
      rw [ySlice_prod_of_mem he₂]; exact hI₁.indep⟩
  have hIB_ind : M.Indep (I₁ ×ˢ B₂) := by
    have h' : (M ↾ (M₁.E ×ˢ B₂)).Indep (I₁ ×ˢ B₂) := by rwa [hres_row]
    exact (restrict_indep_iff.mp h').1
  have hcard_IB : (I₁ ×ˢ B₂).ncard = M₁.rk Y₁ * M₂.rk M₂.E := by
    rw [ncard_prod, ← hI₁.rk_eq_ncard, hB₂.ncard_eq_rank, rk_ground]
  have hge : M₁.rk Y₁ * M₂.rk M₂.E ≤ M.rk (Y₁ ×ˢ M₂.E) := by
    rw [← hcard_IB, ← hIB_ind.rk_eq_ncard]
    exact M.rk_mono (prod_mono hI₁.subset hB₂.subset_ground)
  have hcl_Y₁B₂ : Y₁ ×ˢ B₂ ⊆ M.closure (I₁ ×ˢ B₂) := by
    intro p hp
    have hbasis_row : (rowCopyMatroid M₁ B₂).IsBasis (I₁ ×ˢ B₂) (Y₁ ×ˢ B₂) := by
      rw [rowCopyMatroid, disjointSigma_isBasis_iff]
      refine ⟨fun ⟨e₂, he₂⟩ ↦ ?_, prod_mono_left hI₁.subset, ?_⟩
      · rw [rowFiber_ground, mapEmbedding_isBasis_iff]
        have hp1 : rowFiberEmbed e₂ ⁻¹' ((I₁ ×ˢ B₂) ∩ (M₁.E ×ˢ {e₂})) = I₁ := by
          ext x; simp only [mem_preimage, rowFiberEmbed_apply, mem_inter_iff, mem_prod,
            mem_singleton_iff, he₂, and_true]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hI₁_subE h⟩⟩
        have hp2 : rowFiberEmbed e₂ ⁻¹' ((Y₁ ×ˢ B₂) ∩ (M₁.E ×ˢ {e₂})) = Y₁ := by
          ext x; simp only [mem_preimage, rowFiberEmbed_apply, mem_inter_iff, mem_prod,
            mem_singleton_iff, he₂, and_true]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hY₁ h⟩⟩
        exact ⟨by rwa [hp1, hp2], inter_subset_inter_left _ (prod_mono_left hI₁.subset),
          fun ⟨x, _⟩ ⟨_, _, rfl⟩ ↦ ⟨x, rfl⟩⟩
      · rw [← disjointSigma_ground_eq (h := rowFiber_pairwiseDisjoint M₁ B₂)]
        exact (prod_mono_left hY₁).trans (rowCopyMatroid_ground M₁ B₂).symm.subset
    have hp_row := hbasis_row.subset_closure hp
    rw [← hres_row, M.restrict_closure_eq hIB_sub
      (hME ▸ prod_mono Subset.rfl hB₂.subset_ground)] at hp_row
    exact hp_row.1
  have hcl_BY₁S₂ : (B₁ ∩ Y₁) ×ˢ M₂.E ⊆ M.closure (I₁ ×ˢ B₂) := by
    intro p hp
    have hsub_col : (B₁ ∩ Y₁) ×ˢ B₂ ⊆ B₁ ×ˢ M₂.E :=
      prod_mono inter_subset_left hB₂.subset_ground
    have hbasis_col : (colCopyMatroid B₁ M₂).IsBasis ((B₁ ∩ Y₁) ×ˢ B₂)
        ((B₁ ∩ Y₁) ×ˢ M₂.E) := by
      rw [colCopyMatroid, disjointSigma_isBasis_iff]
      refine ⟨fun ⟨e₁, he₁⟩ ↦ ?_, prod_mono_right hB₂.subset_ground, ?_⟩
      · rw [colFiber_ground, mapEmbedding_isBasis_iff]
        by_cases he₁Y : e₁ ∈ Y₁
        · have hp1 : colFiberEmbed e₁ ⁻¹' (((B₁ ∩ Y₁) ×ˢ B₂) ∩ ({e₁} ×ˢ M₂.E)) = B₂ := by
            ext y; simp only [mem_preimage, colFiberEmbed_apply, mem_inter_iff, mem_prod,
              mem_singleton_iff, he₁, he₁Y, true_and]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hB₂.subset_ground h⟩⟩
          have hp2 : colFiberEmbed e₁ ⁻¹' (((B₁ ∩ Y₁) ×ˢ M₂.E) ∩ ({e₁} ×ˢ M₂.E)) = M₂.E := by
            ext y; simp [colFiberEmbed_apply, he₁, he₁Y]
          exact ⟨by rw [hp1, hp2]; exact hB₂.isBasis_ground,
            inter_subset_inter_left _ (prod_mono_right hB₂.subset_ground),
            fun ⟨_, y⟩ ⟨_, rfl, _⟩ ↦ ⟨y, rfl⟩⟩
        · have hp1 : colFiberEmbed e₁ ⁻¹' (((B₁ ∩ Y₁) ×ˢ B₂) ∩ ({e₁} ×ˢ M₂.E)) = ∅ := by
            ext y; simp [colFiberEmbed_apply, he₁Y]
          have hp2 : colFiberEmbed e₁ ⁻¹' (((B₁ ∩ Y₁) ×ˢ M₂.E) ∩ ({e₁} ×ˢ M₂.E)) = ∅ := by
            ext y; simp [colFiberEmbed_apply, he₁Y]
          exact ⟨by rw [hp1, hp2]; exact M₂.empty_indep.isBasis_self,
            inter_subset_inter_left _ (prod_mono_right hB₂.subset_ground),
            fun ⟨_, y⟩ ⟨_, rfl, _⟩ ↦ ⟨y, rfl⟩⟩
      · rw [← disjointSigma_ground_eq (h := colFiber_pairwiseDisjoint B₁ M₂)]
        exact (prod_mono_left inter_subset_left).trans (colCopyMatroid_ground B₁ M₂).symm.subset
    have hp_col := hbasis_col.subset_closure hp
    rw [← hres_col, M.restrict_closure_eq hsub_col
      (hME ▸ prod_mono hB₁.subset_ground Subset.rfl)] at hp_col
    exact M.closure_subset_closure (prod_mono_left hBY_sub) hp_col.1
  have hspan : Y₁ ×ˢ M₂.E ⊆ M.closure (I₁ ×ˢ B₂) := by
    rintro ⟨x, y⟩ ⟨hxY, hyE⟩
    by_cases hyB : y ∈ B₂
    · exact hcl_Y₁B₂ ⟨hxY, hyB⟩
    · by_cases hxB : x ∈ B₁
      · exact hcl_BY₁S₂ ⟨⟨hxB, hxY⟩, hyE⟩
      · exact (hloops (x, y) ⟨⟨hY₁ hxY, hxB⟩, ⟨hyE, hyB⟩⟩).mem_closure (I₁ ×ˢ B₂)
  exact le_antisymm ((M.rk_mono hspan).trans_eq
    ((M.rk_closure_eq _).trans (hIB_ind.rk_eq_ncard.trans hcard_IB))) hge

/-- Amalgam-plus-loops coupling criterion: if $B_1$ is a base of $M_1$, $B_2$ is a base of $M_2$,
$M$ has ground set $M_1.E \times M_2.E$, every element of $(M_1.E \setminus B_1) \times
(M_2.E \setminus B_2)$ is a loop in $M$, and $M \upharpoonright ((M_1.E \times B_2) \cup
(B_1 \times M_2.E))$ is an amalgam of `rowCopyMatroid M₁ B₂` and `colCopyMatroid B₁ M₂`, then $M$
is a coupling of $M_1$ and $M_2$. -/
theorem isMatroidCoupling_of_amalgam_and_loops {M₁ : Matroid S₁} {M₂ : Matroid S₂}
    [M₁.Finite] [M₂.Finite] {B₁ : Set S₁} {B₂ : Set S₂}
    (hB₁ : M₁.IsBase B₁) (hB₂ : M₂.IsBase B₂) {M : Matroid (S₁ × S₂)}
    (hME : M.E = M₁.E ×ˢ M₂.E)
    (hloops : ∀ p ∈ (M₁.E \ B₁) ×ˢ (M₂.E \ B₂), M.IsLoop p)
    (hamalg : (M ↾ ((M₁.E ×ˢ B₂) ∪ (B₁ ×ˢ M₂.E))).IsAmalgam
      (rowCopyMatroid M₁ B₂) (colCopyMatroid B₁ M₂)) :
    IsMatroidCoupling M M₁ M₂ := by
  let T : Set (S₁ × S₂) := (M₁.E ×ˢ B₂) ∪ (B₁ ×ˢ M₂.E)
  have hres_row : M ↾ (M₁.E ×ˢ B₂) = rowCopyMatroid M₁ B₂ := by
    rw [← hamalg.restrict_left, rowCopyMatroid_ground, restrict_restrict_eq M subset_union_left]
  have hres_col : M ↾ (B₁ ×ˢ M₂.E) = colCopyMatroid B₁ M₂ := by
    rw [← hamalg.restrict_right, colCopyMatroid_ground, restrict_restrict_eq M subset_union_right]
  rw [isMatroidCoupling_iff]
  refine ⟨hME, fun Y₁ hY₁ ↦ coupling_left_marginal hB₁ hB₂ hME hloops hres_row hres_col hY₁,
    fun Y₂ hY₂ ↦ ?_⟩
  let sw := Equiv.prodComm S₁ S₂
  let M' := M.mapEquiv sw
  have hM'E : M'.E = M₂.E ×ˢ M₁.E := by
    ext ⟨y, x⟩; simp [M', sw, hME]
  have hloops' : ∀ q ∈ (M₂.E \ B₂) ×ˢ (M₁.E \ B₁), M'.IsLoop q := fun ⟨y, x⟩ hq ↦ by
    have hpE : (y, x) ∈ M'.E := by rw [hM'E]; exact ⟨hq.1.1, hq.2.1⟩
    by_contra hnl
    have hind := indep_singleton.mpr ((not_isLoop_iff hpE).mp hnl)
    rw [mapEquiv_indep_iff] at hind
    have himg : sw.symm '' {(y, x)} = {(x, y)} := by simp [sw]
    rw [himg, indep_singleton] at hind
    exact hind.not_isLoop (hloops (x, y) ⟨hq.2, hq.1⟩)
  have hres_row' : M' ↾ (M₂.E ×ˢ B₁) = rowCopyMatroid M₂ B₁ := by
    refine ext_indep (by simp) fun I hI ↦ ?_
    rw [restrict_ground_eq] at hI
    rw [restrict_indep_iff, mapEquiv_indep_iff, rowCopyMatroid_indep_iff]
    have hsub : sw.symm '' I ⊆ B₁ ×ˢ M₂.E := by
      rintro _ ⟨⟨y, x⟩, hp, rfl⟩
      have := hI hp; exact ⟨this.2, this.1⟩
    have hcol : M.Indep (sw.symm '' I) ↔ (colCopyMatroid B₁ M₂).Indep (sw.symm '' I) := by
      rw [← hres_col, restrict_indep_iff, and_iff_left hsub]
    rw [hcol, colCopyMatroid_indep_iff]
    have hslice : ∀ e₁, xSlice (sw.symm '' I) e₁ = ySlice I e₁ := fun e₁ ↦ by
      ext y; simp [sw]
    simp_rw [hslice]
    exact ⟨fun ⟨⟨_, h⟩, hI'⟩ ↦ ⟨hI', h⟩, fun ⟨hI', h⟩ ↦ ⟨⟨hsub, h⟩, hI'⟩⟩
  have hres_col' : M' ↾ (B₂ ×ˢ M₁.E) = colCopyMatroid B₂ M₁ := by
    refine ext_indep (by simp) fun I hI ↦ ?_
    rw [restrict_ground_eq] at hI
    rw [restrict_indep_iff, mapEquiv_indep_iff, colCopyMatroid_indep_iff]
    have hsub : sw.symm '' I ⊆ M₁.E ×ˢ B₂ := by
      rintro _ ⟨⟨y, x⟩, hp, rfl⟩
      have := hI hp; exact ⟨this.2, this.1⟩
    have hrow : M.Indep (sw.symm '' I) ↔ (rowCopyMatroid M₁ B₂).Indep (sw.symm '' I) := by
      rw [← hres_row, restrict_indep_iff, and_iff_left hsub]
    rw [hrow, rowCopyMatroid_indep_iff]
    have hslice : ∀ e₂, ySlice (sw.symm '' I) e₂ = xSlice I e₂ := fun e₂ ↦ by
      ext x; simp [sw]
    simp_rw [hslice]
    exact ⟨fun ⟨⟨_, h⟩, hI'⟩ ↦ ⟨hI', h⟩, fun ⟨hI', h⟩ ↦ ⟨⟨hsub, h⟩, hI'⟩⟩
  have hmarg := coupling_left_marginal hB₂ hB₁ hM'E hloops' hres_row' hres_col' hY₂
  have himg : sw.symm '' (Y₂ ×ˢ M₁.E) = M₁.E ×ˢ Y₂ := by
    ext ⟨x, y⟩; simp [sw]
  rw [← himg, ← mapEquiv_rk_symm M sw, hmarg, mul_comm]

end CopyMatroidsAndCoupalgam

/-! ### 3. Matroid Couplings, Base Rectangles, and Fiber Isomorphisms -/

section MatroidCouplingConstruction
variable {S₁ S₂ : Type*}

private lemma rowCol_inter_eq {M₁ : Matroid S₁} {M₂ : Matroid S₂} {B₁ : Set S₁} {B₂ : Set S₂}
    (hB₁ : B₁ ⊆ M₁.E) (hB₂ : B₂ ⊆ M₂.E) :
    (rowCopyMatroid M₁ B₂).E ∩ (colCopyMatroid B₁ M₂).E = B₁ ×ˢ B₂ := by
  ext ⟨x, y⟩
  simp only [rowCopyMatroid_ground, colCopyMatroid_ground, mem_inter_iff, mem_prod]
  exact ⟨fun ⟨⟨_, hy⟩, ⟨hx, _⟩⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨⟨hB₁ hx, hy⟩, ⟨hx, hB₂ hy⟩⟩⟩

/-- When $B_1$ is independent in $M_1$ and $B_2$ is independent in $M_2$, `rowCopyMatroid M₁ B₂`
and `colCopyMatroid B₁ M₂` agree on their common ground set $B_1 \times B_2$. -/
theorem rowCol_restrict_inter_eq {M₁ : Matroid S₁} {M₂ : Matroid S₂}
    {B₁ : Set S₁} {B₂ : Set S₂} (hB₁ : M₁.Indep B₁) (hB₂ : M₂.Indep B₂) :
    (rowCopyMatroid M₁ B₂) ↾ ((rowCopyMatroid M₁ B₂).E ∩ (colCopyMatroid B₁ M₂).E) =
      (colCopyMatroid B₁ M₂) ↾ ((rowCopyMatroid M₁ B₂).E ∩ (colCopyMatroid B₁ M₂).E) := by
  rw [rowCol_inter_eq hB₁.subset_ground hB₂.subset_ground,
    rowCopyMatroid_restrict_prod hB₁ B₂, colCopyMatroid_restrict_prod B₁ hB₂]

/-- When $B_1$ is independent in $M_1$ and $B_2$ is independent in $M_2$, the common restriction
of `rowCopyMatroid M₁ B₂` and `colCopyMatroid B₁ M₂` is a modular matroid. -/
theorem rowCol_isModular_inter {M₁ : Matroid S₁} {M₂ : Matroid S₂}
    {B₁ : Set S₁} {B₂ : Set S₂} (hB₁ : M₁.Indep B₁) (hB₂ : M₂.Indep B₂) :
    ((rowCopyMatroid M₁ B₂) ↾
      ((rowCopyMatroid M₁ B₂).E ∩ (colCopyMatroid B₁ M₂).E)).IsModularMatroid := by
  rw [rowCol_inter_eq hB₁.subset_ground hB₂.subset_ground, rowCopyMatroid_restrict_prod hB₁ B₂]
  exact isModularMatroid_freeOn (B₁ ×ˢ B₂)

/-- The explicit coupling matroid on ground set $M_1.E \times M_2.E$ associated with bases
$B_1$ of $M_1$ and $B_2$ of $M_2$, obtained from the proper amalgam of `rowCopyMatroid M₁ B₂` and
`colCopyMatroid B₁ M₂` by adjoining $(M_1.E \setminus B_1) \times (M_2.E \setminus B_2)$ as
loops. -/
noncomputable def matroidCoupling (M₁ : Matroid S₁) (M₂ : Matroid S₂) [M₁.Finite] [M₂.Finite]
    {B₁ : Set S₁} {B₂ : Set S₂} (hB₁ : M₁.IsBase B₁) (hB₂ : M₂.IsBase B₂) : Matroid (S₁ × S₂) :=
  let _ : (rowCopyMatroid M₁ B₂).Finite := rowCopyMatroid_finite M₁ hB₂.finite
  let _ : (colCopyMatroid B₁ M₂).Finite := colCopyMatroid_finite hB₁.finite M₂
  (properAmalgam (rowCopyMatroid M₁ B₂) (colCopyMatroid B₁ M₂)
    (rowCol_restrict_inter_eq hB₁.indep hB₂.indep)
    (rowCol_isModular_inter hB₁.indep hB₂.indep)).disjointSum
    (loopyOn ((M₁.E \ B₁) ×ˢ (M₂.E \ B₂)))
    (by
      rw [properAmalgam_E, rowCopyMatroid_ground, colCopyMatroid_ground, loopyOn_ground]
      exact disjoint_left.mpr fun ⟨x, y⟩ h₁ ⟨⟨_, hxB⟩, ⟨_, hyB⟩⟩ ↦
        h₁.elim (fun h ↦ hyB h.2) (fun h ↦ hxB h.1))

@[simp] lemma matroidCoupling_ground (M₁ : Matroid S₁) (M₂ : Matroid S₂) [M₁.Finite] [M₂.Finite]
    {B₁ : Set S₁} {B₂ : Set S₂} (hB₁ : M₁.IsBase B₁) (hB₂ : M₂.IsBase B₂) :
    (matroidCoupling M₁ M₂ hB₁ hB₂).E = M₁.E ×ˢ M₂.E := by
  ext ⟨x, y⟩
  simp only [matroidCoupling, disjointSum_ground_eq, properAmalgam_E, rowCopyMatroid_ground,
    colCopyMatroid_ground, loopyOn_ground, mem_union, mem_prod, mem_sdiff]
  refine ⟨?_, fun ⟨hxE, hyE⟩ ↦ ?_⟩
  · rintro ((⟨hx, hy⟩ | ⟨hx, hy⟩) | ⟨⟨hx, _⟩, ⟨hy, _⟩⟩)
    · exact ⟨hx, hB₂.subset_ground hy⟩
    · exact ⟨hB₁.subset_ground hx, hy⟩
    · exact ⟨hx, hy⟩
  · by_cases hyB : y ∈ B₂
    · exact Or.inl (Or.inl ⟨hxE, hyB⟩)
    · by_cases hxB : x ∈ B₁
      · exact Or.inl (Or.inr ⟨hxB, hyE⟩)
      · exact Or.inr ⟨⟨hxE, hxB⟩, ⟨hyE, hyB⟩⟩

/-- The coupling matroid `matroidCoupling M₁ M₂ hB₁ hB₂` of two finite matroids is finite. -/
instance instFiniteMatroidCoupling (M₁ : Matroid S₁) (M₂ : Matroid S₂) [M₁.Finite] [M₂.Finite]
    {B₁ : Set S₁} {B₂ : Set S₂} (hB₁ : M₁.IsBase B₁) (hB₂ : M₂.IsBase B₂) :
    (matroidCoupling M₁ M₂ hB₁ hB₂).Finite :=
  ⟨by rw [matroidCoupling_ground]; exact M₁.ground_finite.prod M₂.ground_finite⟩

/-- Every element outside $(M_1.E \times B_2) \cup (B_1 \times M_2.E)$ in $M_1.E \times M_2.E$ is
a loop of `matroidCoupling M₁ M₂ hB₁ hB₂`. -/
theorem matroidCoupling_isLoop_of_mem_sdiff (M₁ : Matroid S₁) (M₂ : Matroid S₂)
    [M₁.Finite] [M₂.Finite] {B₁ : Set S₁} {B₂ : Set S₂}
    (hB₁ : M₁.IsBase B₁) (hB₂ : M₂.IsBase B₂) {p : S₁ × S₂}
    (hp : p ∈ (M₁.E \ B₁) ×ˢ (M₂.E \ B₂)) :
    (matroidCoupling M₁ M₂ hB₁ hB₂).IsLoop p := by
  have hpE : p ∈ (matroidCoupling M₁ M₂ hB₁ hB₂).E := by
    rw [matroidCoupling_ground]
    exact ⟨hp.1.1, hp.2.1⟩
  by_contra hnl
  have hind := indep_singleton.mpr ((not_isLoop_iff hpE).mp hnl)
  rw [matroidCoupling, disjointSum_indep_iff] at hind
  obtain ⟨_, hloopy, _⟩ := hind
  rw [loopyOn_ground, inter_eq_self_of_subset_left (singleton_subset_iff.mpr hp),
    loopyOn_indep_iff] at hloopy
  exact singleton_ne_empty p hloopy

/-- Restricting `matroidCoupling M₁ M₂ hB₁ hB₂` to $(M_1.E \times B_2) \cup (B_1 \times M_2.E)$
recovers the proper amalgam of `rowCopyMatroid M₁ B₂` and `colCopyMatroid B₁ M₂`. -/
theorem matroidCoupling_restrict_eq_properAmalgam (M₁ : Matroid S₁) (M₂ : Matroid S₂)
    [M₁.Finite] [M₂.Finite] {B₁ : Set S₁} {B₂ : Set S₂}
    (hB₁ : M₁.IsBase B₁) (hB₂ : M₂.IsBase B₂) :
    (matroidCoupling M₁ M₂ hB₁ hB₂) ↾ ((M₁.E ×ˢ B₂) ∪ (B₁ ×ˢ M₂.E)) =
      @properAmalgam _ (rowCopyMatroid M₁ B₂) (colCopyMatroid B₁ M₂)
        (rowCopyMatroid_finite M₁ hB₂.finite) (colCopyMatroid_finite hB₁.finite M₂)
        (rowCol_restrict_inter_eq hB₁.indep hB₂.indep)
        (rowCol_isModular_inter hB₁.indep hB₂.indep) := by
  let _ : (rowCopyMatroid M₁ B₂).Finite := rowCopyMatroid_finite M₁ hB₂.finite
  let _ : (colCopyMatroid B₁ M₂).Finite := colCopyMatroid_finite hB₁.finite M₂
  set P := properAmalgam (rowCopyMatroid M₁ B₂) (colCopyMatroid B₁ M₂)
    (rowCol_restrict_inter_eq hB₁.indep hB₂.indep)
    (rowCol_isModular_inter hB₁.indep hB₂.indep)
  have hPE : P.E = (M₁.E ×ˢ B₂) ∪ (B₁ ×ˢ M₂.E) := by
    rw [properAmalgam_E, rowCopyMatroid_ground, colCopyMatroid_ground]
  have hdj : Disjoint P.E ((loopyOn ((M₁.E \ B₁) ×ˢ (M₂.E \ B₂))).E) := by
    rw [hPE, loopyOn_ground]
    exact disjoint_left.mpr fun ⟨x, y⟩ h₁ ⟨⟨_, hxB⟩, ⟨_, hyB⟩⟩ ↦
      h₁.elim (fun h ↦ hyB h.2) (fun h ↦ hxB h.1)
  have hamalg := disjointSum_isAmalgam P (loopyOn ((M₁.E \ B₁) ×ˢ (M₂.E \ B₂))) hdj
  change (P.disjointSum (loopyOn ((M₁.E \ B₁) ×ˢ (M₂.E \ B₂))) hdj) ↾
    ((M₁.E ×ˢ B₂) ∪ (B₁ ×ˢ M₂.E)) = P
  rw [← hPE]
  exact hamalg.restrict_left

/-- Restricting `matroidCoupling M₁ M₂ hB₁ hB₂` to $(M_1.E \times B_2) \cup (B_1 \times M_2.E)$
yields an amalgam of `rowCopyMatroid M₁ B₂` and `colCopyMatroid B₁ M₂`. -/
theorem matroidCoupling_restrict_isAmalgam (M₁ : Matroid S₁) (M₂ : Matroid S₂)
    [M₁.Finite] [M₂.Finite] {B₁ : Set S₁} {B₂ : Set S₂}
    (hB₁ : M₁.IsBase B₁) (hB₂ : M₂.IsBase B₂) :
    ((matroidCoupling M₁ M₂ hB₁ hB₂) ↾ ((M₁.E ×ˢ B₂) ∪ (B₁ ×ˢ M₂.E))).IsAmalgam
      (rowCopyMatroid M₁ B₂) (colCopyMatroid B₁ M₂) := by
  let _ : (rowCopyMatroid M₁ B₂).Finite := rowCopyMatroid_finite M₁ hB₂.finite
  let _ : (colCopyMatroid B₁ M₂).Finite := colCopyMatroid_finite hB₁.finite M₂
  rw [matroidCoupling_restrict_eq_properAmalgam M₁ M₂ hB₁ hB₂]
  exact isAmalgam_properAmalgam _ _ _ _

/-- `matroidCoupling M₁ M₂ hB₁ hB₂` is a matroid coupling of $M_1$ and $M_2$. -/
theorem isMatroidCoupling_matroidCoupling (M₁ : Matroid S₁) (M₂ : Matroid S₂)
    [M₁.Finite] [M₂.Finite] {B₁ : Set S₁} {B₂ : Set S₂}
    (hB₁ : M₁.IsBase B₁) (hB₂ : M₂.IsBase B₂) :
    IsMatroidCoupling (matroidCoupling M₁ M₂ hB₁ hB₂) M₁ M₂ :=
  isMatroidCoupling_of_amalgam_and_loops hB₁ hB₂ (matroidCoupling_ground M₁ M₂ hB₁ hB₂)
    (fun _ hp ↦ matroidCoupling_isLoop_of_mem_sdiff M₁ M₂ hB₁ hB₂ hp)
    (matroidCoupling_restrict_isAmalgam M₁ M₂ hB₁ hB₂)

private lemma amalgamXi_rowCol_eq {M₁ : Matroid S₁} {M₂ : Matroid S₂} [M₁.Finite] [M₂.Finite]
    {B₁ : Set S₁} {B₂ : Set S₂} (hB₁ : M₁.IsBase B₁) (hB₂ : M₂.IsBase B₂)
    (W : Set (S₁ × S₂)) :
    amalgamXi (rowCopyMatroid M₁ B₂) (colCopyMatroid B₁ M₂) W =
      (∑ e₁ ∈ hB₁.finite.toFinset, M₂.rk (xSlice W e₁)) +
        (∑ e₂ ∈ hB₂.finite.toFinset, M₁.rk (ySlice W e₂)) -
        (W ∩ (B₁ ×ˢ B₂)).ncard := by
  have hr₁ : (rowCopyMatroid M₁ B₂).rk (W ∩ (rowCopyMatroid M₁ B₂).E) =
      ∑ e₂ ∈ hB₂.finite.toFinset, M₁.rk (ySlice W e₂) := by
    rw [rk_inter_ground, rowCopyMatroid_rk_eq hB₂.finite W]
  have hr₂ : (colCopyMatroid B₁ M₂).rk (W ∩ (colCopyMatroid B₁ M₂).E) =
      ∑ e₁ ∈ hB₁.finite.toFinset, M₂.rk (xSlice W e₁) := by
    rw [rk_inter_ground, colCopyMatroid_rk_eq hB₁.finite W]
  have hinter : (rowCopyMatroid M₁ B₂).E ∩ (colCopyMatroid B₁ M₂).E = B₁ ×ˢ B₂ :=
    rowCol_inter_eq hB₁.subset_ground hB₂.subset_ground
  have hrT : (rowCopyMatroid M₁ B₂).rk
      (W ∩ ((rowCopyMatroid M₁ B₂).E ∩ (colCopyMatroid B₁ M₂).E)) =
      (W ∩ (B₁ ×ˢ B₂)).ncard := by
    rw [hinter, ← restrict_rk_eq (rowCopyMatroid M₁ B₂) inter_subset_right,
      rowCopyMatroid_restrict_prod hB₁.indep B₂,
      (freeOn_indep inter_subset_right).rk_eq_ncard]
  rw [amalgamXi_def, hr₁, hr₂, hrT, add_comm]

/-- Explicit superset-infimum rank formula for `matroidCoupling M₁ M₂ hB₁ hB₂` on subsets
$Z \subseteq M_1.E \times M_2.E$:
$r(Z) = \min_{Z \subseteq W \subseteq M_1.E \times M_2.E} \bigl(\sum_{e_1 \in B_1}
r_2(\pi_2(W_{e_1})) + \sum_{e_2 \in B_2} r_1(\pi_1(W^{e_2})) -
|W \cap (B_1 \times B_2)|\bigr)$. -/
theorem matroidCoupling_rk_eq_sInf (M₁ : Matroid S₁) (M₂ : Matroid S₂) [M₁.Finite] [M₂.Finite]
    {B₁ : Set S₁} {B₂ : Set S₂} (hB₁ : M₁.IsBase B₁) (hB₂ : M₂.IsBase B₂)
    {Z : Set (S₁ × S₂)} (hZ : Z ⊆ M₁.E ×ˢ M₂.E) :
    (matroidCoupling M₁ M₂ hB₁ hB₂).rk Z =
      sInf ((fun W ↦
        (∑ e₁ ∈ hB₁.finite.toFinset, M₂.rk (xSlice W e₁)) +
          (∑ e₂ ∈ hB₂.finite.toFinset, M₁.rk (ySlice W e₂)) -
          (W ∩ (B₁ ×ˢ B₂)).ncard) '' {W | Z ⊆ W ∧ W ⊆ M₁.E ×ˢ M₂.E}) := by
  let _ : (rowCopyMatroid M₁ B₂).Finite := rowCopyMatroid_finite M₁ hB₂.finite
  let _ : (colCopyMatroid B₁ M₂).Finite := colCopyMatroid_finite hB₁.finite M₂
  set P := properAmalgam (rowCopyMatroid M₁ B₂) (colCopyMatroid B₁ M₂)
    (rowCol_restrict_inter_eq hB₁.indep hB₂.indep)
    (rowCol_isModular_inter hB₁.indep hB₂.indep)
  set L := (M₁.E \ B₁) ×ˢ (M₂.E \ B₂)
  have _ : (loopyOn L).Finite := ⟨(M₁.ground_finite.sdiff.prod M₂.ground_finite.sdiff)⟩
  have hPE : P.E = (M₁.E ×ˢ B₂) ∪ (B₁ ×ˢ M₂.E) := by
    rw [properAmalgam_E, rowCopyMatroid_ground, colCopyMatroid_ground]
  have hdj : Disjoint P.E (loopyOn L).E := by
    rw [hPE, loopyOn_ground]
    exact disjoint_left.mpr fun ⟨x, y⟩ h₁ ⟨⟨_, hxB⟩, ⟨_, hyB⟩⟩ ↦
      h₁.elim (fun h ↦ hyB h.2) (fun h ↦ hxB h.1)
  have hrk_loopy : (loopyOn L).rk Z = 0 := by
    obtain ⟨J, hJ⟩ := (loopyOn L).exists_isBasis' Z
    rw [hJ.rk_eq_ncard, loopyOn_indep_iff.mp hJ.indep, ncard_empty]
  have hrk_eq_P : (matroidCoupling M₁ M₂ hB₁ hB₂).rk Z =
      amalgamRank (rowCopyMatroid M₁ B₂) (colCopyMatroid B₁ M₂) Z := by
    change (P.disjointSum (loopyOn L) hdj).rk Z = _
    rw [disjointSum_rk hdj (P.isRkFinite_set Z) ((loopyOn L).isRkFinite_set Z),
      hrk_loopy, add_zero, properAmalgam_rk_eq]
  rw [hrk_eq_P]
  let f : Set (S₁ × S₂) → ℕ := fun W ↦
    (∑ e₁ ∈ hB₁.finite.toFinset, M₂.rk (xSlice W e₁)) +
      (∑ e₂ ∈ hB₂.finite.toFinset, M₁.rk (ySlice W e₂)) -
      (W ∩ (B₁ ×ˢ B₂)).ncard
  have hf_xi : ∀ W, f W = amalgamXi (rowCopyMatroid M₁ B₂) (colCopyMatroid B₁ M₂) W :=
    fun W ↦ (amalgamXi_rowCol_eq hB₁ hB₂ W).symm
  have hf_inter : ∀ W, f (W ∩ P.E) = f W := fun W ↦ by
    rw [hf_xi, hf_xi, hPE, ← rowCopyMatroid_ground M₁ B₂, ← colCopyMatroid_ground B₁ M₂,
      amalgamXi_inter_union]
  obtain ⟨W₀, hZW₀, hW₀E, hW₀eq⟩ :=
    exists_amalgamRank_eq_xi (rowCopyMatroid M₁ B₂) (colCopyMatroid B₁ M₂) Z
  have hPe_sub : P.E ⊆ M₁.E ×ˢ M₂.E := by
    rw [hPE]
    exact union_subset (prod_mono_right hB₂.subset_ground) (prod_mono_left hB₁.subset_ground)
  have hW₀P : W₀ ⊆ P.E := by rwa [properAmalgam_E]
  have hZ_union_sub : Z ∪ W₀ ⊆ M₁.E ×ˢ M₂.E :=
    union_subset hZ (hW₀P.trans hPe_sub)
  have hZ_union_inter : (Z ∪ W₀) ∩ P.E = W₀ := by
    have hZP : Z ∩ P.E ⊆ W₀ := by rwa [properAmalgam_E]
    rw [union_inter_distrib_right, inter_eq_self_of_subset_left hW₀P, union_eq_right.mpr hZP]
  refine le_antisymm ?_ ?_
  · obtain ⟨W, ⟨hZW, _⟩, hWeq⟩ :=
      Nat.sInf_mem (⟨f Z, Z, ⟨Subset.rfl, hZ⟩, rfl⟩ :
        (f '' {W | Z ⊆ W ∧ W ⊆ M₁.E ×ˢ M₂.E}).Nonempty)
    rw [← hWeq, ← hf_inter W, hf_xi]
    exact amalgamRank_le_xi
      (by rw [← properAmalgam_E]; exact inter_subset_inter_left P.E hZW)
      (by rw [← properAmalgam_E]; exact inter_subset_right)
  · have hle : sInf (f '' {W | Z ⊆ W ∧ W ⊆ M₁.E ×ˢ M₂.E}) ≤ f (Z ∪ W₀) :=
      Nat.sInf_le ⟨Z ∪ W₀, ⟨subset_union_left, hZ_union_sub⟩, rfl⟩
    have heq : f (Z ∪ W₀) = amalgamRank (rowCopyMatroid M₁ B₂) (colCopyMatroid B₁ M₂) Z := by
      rw [← hf_inter (Z ∪ W₀), hZ_union_inter, hf_xi W₀, hW₀eq]
    exact heq ▸ hle

end MatroidCouplingConstruction

end Papers.arxiv_2411_02197
