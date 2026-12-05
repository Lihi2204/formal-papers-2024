module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "Improved approximation ratio
   for covering pliable set families", arXiv:2404.00683, https://arxiv.org/abs/2404.00683.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Multigraph
public import TauCeti.Data.Finset.Laminar

import Mathlib.Tactic.Tauto

/-!
# Pliable and γ-pliable set families: definitions and basic lemmas

This module formalizes the foundational definitions and basic structural lemmas from
Sections 1 and 2 of Zeev Nutov, *"Improved approximation ratio for covering pliable set
families"* (`arXiv:2404.00683`).

Graphs are modeled as finite multigraphs `ends : E → Sym2 V` reusing
`Cslib.Multigraph.edgeCut`, while crossing and laminarity reuse `Finset.Crosses` and
`Finset.NestedOrDisjoint` from `TauCeti.Data.Finset.Laminar`.

## Main definitions

* `Papers.arxiv_2404_00683.cutEdges`, `Papers.arxiv_2404_00683.cutDeg`: the cut
  $\delta_J(S)$ and cut degree $d_J(S)$ of an edge set $J$ on a vertex set $S$.
* `Papers.arxiv_2404_00683.IsCover`, `Papers.arxiv_2404_00683.IsMinimalCover`:
  edge covers and inclusion-minimal edge covers of a set family $\mathcal{F}$.
* `Papers.arxiv_2404_00683.residualFamily`: the residual family $\mathcal{F}^I$.
* `Papers.arxiv_2404_00683.cores`, `Papers.arxiv_2404_00683.coreUnion`: inclusion-minimal
  members $\mathcal{C}_{\mathcal{F}}$ and their union $U = \bigcup_{C \in \mathcal{C}} C$.
* `Papers.arxiv_2404_00683.IsPliable`, `Papers.arxiv_2404_00683.HasPropertyGamma`,
  `Papers.arxiv_2404_00683.IsGammaPliable`: Definition 1 (`main.tex:154-163`).
* `Papers.arxiv_2404_00683.IsUncrossable`, `Papers.arxiv_2404_00683.IsSemiUncrossable`,
  `Papers.arxiv_2404_00683.IsSymmetric`: related set-family classes from Section 1.
* `Papers.arxiv_2404_00683.IsLaminar`, `Papers.arxiv_2404_00683.IsWitnessSet`,
  `Papers.arxiv_2404_00683.IsWitnessFamily`: witness sets and laminar witness families.

## Main results

* `Papers.arxiv_2404_00683.IsPliable.residual` and
  `Papers.arxiv_2404_00683.IsGammaPliable.residual`: Lemma `l:res` (`main.tex:281-283`).
* `Papers.arxiv_2404_00683.IsPliable.core_subset_or_disjoint_or_diff_union` and
  `Papers.arxiv_2404_00683.IsPliable.pairwiseDisjoint_cores`: Lemma `l:CS` (`main.tex:287-291`).
* `Papers.arxiv_2404_00683.IsUncrossable.isSemiUncrossable` and
  `Papers.arxiv_2404_00683.IsSemiUncrossable.isGammaPliable`: Section 1 hierarchy
  (`main.tex:234-236`).
-/

public section

namespace Papers.arxiv_2404_00683

open Finset

section EdgeCutBasics

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- An edge `e` with endpoints `s(u, v)` lies in `edgeCut ends S` iff `u` and `v` lie on opposite
sides of `S`. -/
theorem mem_edgeCut_of_ends_eq {ends : E → Sym2 V} {S : Finset V} {e : E} {u v : V}
    (he : ends e = s(u, v)) :
    e ∈ Cslib.Multigraph.edgeCut ends S ↔ (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) := by
  rw [Cslib.Multigraph.mem_edgeCut]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    rw [he, Sym2.eq_iff] at hab
    simp only [mem_compl] at hb
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
  · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
    · exact ⟨u, hu, v, mem_compl.mpr hv, he⟩
    · exact ⟨v, hv, u, mem_compl.mpr hu, he.trans Sym2.eq_swap⟩

/-- The empty vertex set has empty edge cut. -/
@[simp]
theorem edgeCut_empty (ends : E → Sym2 V) :
    Cslib.Multigraph.edgeCut ends (∅ : Finset V) = ∅ := by
  ext e
  simp [Cslib.Multigraph.mem_edgeCut]

/-- The full vertex set has empty edge cut. -/
@[simp]
theorem edgeCut_univ (ends : E → Sym2 V) :
    Cslib.Multigraph.edgeCut ends (Finset.univ : Finset V) = ∅ := by
  ext e
  simp [Cslib.Multigraph.mem_edgeCut]

/-- An edge covering `A ∩ B` covers `A` or `B`. -/
theorem mem_edgeCut_or_of_inter {ends : E → Sym2 V} {A B : Finset V} {e : E}
    (he : e ∈ Cslib.Multigraph.edgeCut ends (A ∩ B)) :
    e ∈ Cslib.Multigraph.edgeCut ends A ∨ e ∈ Cslib.Multigraph.edgeCut ends B := by
  obtain ⟨u, v, huv⟩ : ∃ u v, ends e = s(u, v) := by
    obtain ⟨u, v⟩ := ends e
    exact ⟨u, v, rfl⟩
  simp only [mem_edgeCut_of_ends_eq huv, mem_inter] at he ⊢
  tauto

/-- An edge covering `A ∪ B` covers `A` or `B`. -/
theorem mem_edgeCut_or_of_union {ends : E → Sym2 V} {A B : Finset V} {e : E}
    (he : e ∈ Cslib.Multigraph.edgeCut ends (A ∪ B)) :
    e ∈ Cslib.Multigraph.edgeCut ends A ∨ e ∈ Cslib.Multigraph.edgeCut ends B := by
  obtain ⟨u, v, huv⟩ : ∃ u v, ends e = s(u, v) := by
    obtain ⟨u, v⟩ := ends e
    exact ⟨u, v, rfl⟩
  simp only [mem_edgeCut_of_ends_eq huv, mem_union] at he ⊢
  tauto

/-- An edge covering `A \ B` covers `A` or `B`. -/
theorem mem_edgeCut_or_of_sdiff {ends : E → Sym2 V} {A B : Finset V} {e : E}
    (he : e ∈ Cslib.Multigraph.edgeCut ends (A \ B)) :
    e ∈ Cslib.Multigraph.edgeCut ends A ∨ e ∈ Cslib.Multigraph.edgeCut ends B := by
  obtain ⟨u, v, huv⟩ : ∃ u v, ends e = s(u, v) := by
    obtain ⟨u, v⟩ := ends e
    exact ⟨u, v, rfl⟩
  simp only [mem_edgeCut_of_ends_eq huv, mem_sdiff] at he ⊢
  tauto

end EdgeCutBasics

section CutBasics

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The set $\delta_J(S)$ of edges in `J` with one endpoint in `S` and the other in `Sᶜ`. -/
def cutEdges (ends : E → Sym2 V) (J : Finset E) (S : Finset V) : Finset E :=
  J ∩ Cslib.Multigraph.edgeCut ends S

/-- The number $d_J(S) = |\delta_J(S)|$ of edges in `J` crossing `S`. -/
def cutDeg (ends : E → Sym2 V) (J : Finset E) (S : Finset V) : ℕ :=
  (cutEdges ends J S).card

/-- `cutDeg` is the cardinality of `cutEdges`. -/
theorem cutDeg_eq_card (ends : E → Sym2 V) (J : Finset E) (S : Finset V) :
    cutDeg ends J S = (cutEdges ends J S).card := by rfl

/-- `cutEdges` is the intersection of `J` with `Cslib.Multigraph.edgeCut ends S`. -/
theorem cutEdges_eq_inter (ends : E → Sym2 V) (J : Finset E) (S : Finset V) :
    cutEdges ends J S = J ∩ Cslib.Multigraph.edgeCut ends S := by rfl

/-- Membership characterization for `cutEdges`. -/
theorem mem_cutEdges {ends : E → Sym2 V} {J : Finset E} {S : Finset V} {e : E} :
    e ∈ cutEdges ends J S ↔ e ∈ J ∧ e ∈ Cslib.Multigraph.edgeCut ends S := by
  simp [cutEdges]

/-- Explicit endpoint characterization of membership in `cutEdges`. -/
theorem mem_cutEdges_iff_exists {ends : E → Sym2 V} {J : Finset E} {S : Finset V} {e : E} :
    e ∈ cutEdges ends J S ↔ e ∈ J ∧ ∃ u ∈ S, ∃ v ∉ S, ends e = s(u, v) := by
  simp [cutEdges, Cslib.Multigraph.mem_edgeCut]

/-- Taking complements does not change `cutEdges`. -/
@[simp]
theorem cutEdges_compl (ends : E → Sym2 V) (J : Finset E) (S : Finset V) :
    cutEdges ends J Sᶜ = cutEdges ends J S := by
  simp [cutEdges, Cslib.Multigraph.edgeCut_compl]

/-- Taking complements does not change `cutDeg`. -/
@[simp]
theorem cutDeg_compl (ends : E → Sym2 V) (J : Finset E) (S : Finset V) :
    cutDeg ends J Sᶜ = cutDeg ends J S := by
  simp [cutDeg]

/-- No edge covers the empty vertex set. -/
@[simp]
theorem cutEdges_empty_right (ends : E → Sym2 V) (J : Finset E) :
    cutEdges ends J ∅ = ∅ := by
  simp [cutEdges]

/-- No edge covers the full vertex set. -/
@[simp]
theorem cutEdges_univ_right (ends : E → Sym2 V) (J : Finset E) :
    cutEdges ends J Finset.univ = ∅ := by
  simp [cutEdges]

/-- The empty edge set has empty cut on every vertex set. -/
@[simp]
theorem cutEdges_empty_left (ends : E → Sym2 V) (S : Finset V) :
    cutEdges ends ∅ S = ∅ := by
  simp [cutEdges]

/-- Cut edges on the full edge set coincide with `Cslib.Multigraph.edgeCut`. -/
@[simp]
theorem cutEdges_univ_left (ends : E → Sym2 V) (S : Finset V) :
    cutEdges ends Finset.univ S = Cslib.Multigraph.edgeCut ends S := by
  simp [cutEdges]

/-- Cut degree of the empty vertex set is zero. -/
@[simp]
theorem cutDeg_empty_right (ends : E → Sym2 V) (J : Finset E) :
    cutDeg ends J ∅ = 0 := by
  simp [cutDeg]

/-- Cut degree of the full vertex set is zero. -/
@[simp]
theorem cutDeg_univ_right (ends : E → Sym2 V) (J : Finset E) :
    cutDeg ends J Finset.univ = 0 := by
  simp [cutDeg]

/-- Cut degree of the empty edge set is zero. -/
@[simp]
theorem cutDeg_empty_left (ends : E → Sym2 V) (S : Finset V) :
    cutDeg ends ∅ S = 0 := by
  simp [cutDeg]

/-- `cutEdges` is monotone in the edge set. -/
@[gcongr]
theorem cutEdges_mono {ends : E → Sym2 V} {J₁ J₂ : Finset E} (hJ : J₁ ⊆ J₂) (S : Finset V) :
    cutEdges ends J₁ S ⊆ cutEdges ends J₂ S :=
  inter_subset_inter_right hJ

/-- `cutDeg` is monotone in the edge set. -/
@[gcongr]
theorem cutDeg_mono {ends : E → Sym2 V} {J₁ J₂ : Finset E} (hJ : J₁ ⊆ J₂) (S : Finset V) :
    cutDeg ends J₁ S ≤ cutDeg ends J₂ S :=
  card_le_card (cutEdges_mono hJ S)

/-- `cutEdges` distributes over union of edge sets. -/
theorem cutEdges_union_left (ends : E → Sym2 V) (J₁ J₂ : Finset E) (S : Finset V) :
    cutEdges ends (J₁ ∪ J₂) S = cutEdges ends J₁ S ∪ cutEdges ends J₂ S :=
  union_inter_distrib_right J₁ J₂ _

/-- `cutEdges` distributes over set difference of edge sets. -/
theorem cutEdges_sdiff_left (ends : E → Sym2 V) (J₁ J₂ : Finset E) (S : Finset V) :
    cutEdges ends (J₁ \ J₂) S = cutEdges ends J₁ S \ J₂ := by
  ext e
  simp only [mem_cutEdges, mem_sdiff]
  tauto

/-- `cutEdges` commutes with erasing an edge. -/
theorem cutEdges_erase_left (ends : E → Sym2 V) (J : Finset E) (e : E) (S : Finset V) :
    cutEdges ends (J.erase e) S = (cutEdges ends J S).erase e := by
  ext f
  simp only [mem_cutEdges, mem_erase]
  tauto

/-- `cutDeg` vanishes iff `cutEdges` is empty. -/
theorem cutDeg_eq_zero_iff {ends : E → Sym2 V} {J : Finset E} {S : Finset V} :
    cutDeg ends J S = 0 ↔ cutEdges ends J S = ∅ :=
  card_eq_zero

/-- `1 ≤ cutDeg` iff `cutEdges` is nonempty. -/
theorem one_le_cutDeg_iff {ends : E → Sym2 V} {J : Finset E} {S : Finset V} :
    1 ≤ cutDeg ends J S ↔ (cutEdges ends J S).Nonempty := by
  rw [cutDeg, Finset.one_le_card]

/-- `cutDeg` on a union vanishes iff it vanishes on both parts. -/
theorem cutDeg_union_eq_zero_iff {ends : E → Sym2 V} {J₁ J₂ : Finset E} {S : Finset V} :
    cutDeg ends (J₁ ∪ J₂) S = 0 ↔ cutDeg ends J₁ S = 0 ∧ cutDeg ends J₂ S = 0 := by
  simp [cutDeg_eq_zero_iff, cutEdges_union_left]

/-- If `d_I(A) = 0` and `d_I(B) = 0`, then `d_I(A ∩ B) = 0`. -/
theorem cutDeg_inter_eq_zero {ends : E → Sym2 V} {I : Finset E} {A B : Finset V}
    (hA : cutDeg ends I A = 0) (hB : cutDeg ends I B = 0) :
    cutDeg ends I (A ∩ B) = 0 := by
  rw [cutDeg_eq_zero_iff, eq_empty_iff_forall_notMem] at hA hB ⊢
  intro e he
  rw [mem_cutEdges] at he
  rcases mem_edgeCut_or_of_inter he.2 with h | h
  · exact hA e (mem_cutEdges.mpr ⟨he.1, h⟩)
  · exact hB e (mem_cutEdges.mpr ⟨he.1, h⟩)

/-- If `d_I(A) = 0` and `d_I(B) = 0`, then `d_I(A ∪ B) = 0`. -/
theorem cutDeg_union_eq_zero {ends : E → Sym2 V} {I : Finset E} {A B : Finset V}
    (hA : cutDeg ends I A = 0) (hB : cutDeg ends I B = 0) :
    cutDeg ends I (A ∪ B) = 0 := by
  rw [cutDeg_eq_zero_iff, eq_empty_iff_forall_notMem] at hA hB ⊢
  intro e he
  rw [mem_cutEdges] at he
  rcases mem_edgeCut_or_of_union he.2 with h | h
  · exact hA e (mem_cutEdges.mpr ⟨he.1, h⟩)
  · exact hB e (mem_cutEdges.mpr ⟨he.1, h⟩)

/-- If `d_I(A) = 0` and `d_I(B) = 0`, then `d_I(A \ B) = 0`. -/
theorem cutDeg_sdiff_eq_zero {ends : E → Sym2 V} {I : Finset E} {A B : Finset V}
    (hA : cutDeg ends I A = 0) (hB : cutDeg ends I B = 0) :
    cutDeg ends I (A \ B) = 0 := by
  rw [cutDeg_eq_zero_iff, eq_empty_iff_forall_notMem] at hA hB ⊢
  intro e he
  rw [mem_cutEdges] at he
  rcases mem_edgeCut_or_of_sdiff he.2 with h | h
  · exact hA e (mem_cutEdges.mpr ⟨he.1, h⟩)
  · exact hB e (mem_cutEdges.mpr ⟨he.1, h⟩)

end CutBasics

section PureSetFamilies

variable {V : Type*} [DecidableEq V]

/-- The family $\mathcal{C}_{\mathcal{F}}$ of inclusion-minimal members (`F`-cores) of `F`. -/
def cores (F : Finset (Finset V)) : Finset (Finset V) :=
  F.filter fun C ↦ ∀ S ∈ F, S ⊆ C → S = C

/-- The union $U = \bigcup_{C \in \mathcal{C}_{\mathcal{F}}} C$ of all `F`-cores. -/
def coreUnion (F : Finset (Finset V)) : Finset V :=
  (cores F).biUnion id

/-- A set family `F` is uncrossable if for any $A, B \in \mathcal{F}$, either both
$A \cap B, A \cup B \in \mathcal{F}$ or both $A \setminus B, B \setminus A \in \mathcal{F}$. -/
def IsUncrossable (F : Finset (Finset V)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, (A ∩ B ∈ F ∧ A ∪ B ∈ F) ∨ (A \ B ∈ F ∧ B \ A ∈ F)

/-- A set family `F` is semi-uncrossable if for any $A, B \in \mathcal{F}$, either
$A \cap B \in \mathcal{F}$ together with one of $A \cup B, A \setminus B, B \setminus A$,
or both $A \setminus B, B \setminus A \in \mathcal{F}$. -/
def IsSemiUncrossable (F : Finset (Finset V)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F,
    (A ∩ B ∈ F ∧ (A ∪ B ∈ F ∨ A \ B ∈ F ∨ B \ A ∈ F)) ∨ (A \ B ∈ F ∧ B \ A ∈ F)

/-- Definition 1 (`main.tex:154-156`): a set family `F` is pliable if for any
$A, B \in \mathcal{F}$, at least two of $A \cap B, A \cup B, A \setminus B, B \setminus A$
belong to `F`. -/
def IsPliable (F : Finset (Finset V)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F,
    (A ∩ B ∈ F ∧ A ∪ B ∈ F) ∨
    (A ∩ B ∈ F ∧ A \ B ∈ F) ∨
    (A ∩ B ∈ F ∧ B \ A ∈ F) ∨
    (A ∪ B ∈ F ∧ A \ B ∈ F) ∨
    (A ∪ B ∈ F ∧ B \ A ∈ F) ∨
    (A \ B ∈ F ∧ B \ A ∈ F)

/-- A set family `L` is laminar if every two sets in `L` are nested or disjoint. -/
def IsLaminar (L : Finset (Finset V)) : Prop :=
  ∀ A ∈ L, ∀ B ∈ L, Finset.NestedOrDisjoint A B

/-- Membership in `cores F`. -/
theorem mem_cores {F : Finset (Finset V)} {C : Finset V} :
    C ∈ cores F ↔ C ∈ F ∧ ∀ S ∈ F, S ⊆ C → S = C := by
  simp [cores]

/-- Every core of `F` belongs to `F`. -/
theorem cores_subset (F : Finset (Finset V)) : cores F ⊆ F :=
  filter_subset _ F

/-- Membership in `coreUnion F`. -/
theorem mem_coreUnion {F : Finset (Finset V)} {v : V} :
    v ∈ coreUnion F ↔ ∃ C ∈ cores F, v ∈ C := by
  simp [coreUnion]

/-- Every member of `F` contains a core of `F`. -/
theorem exists_core_subset {F : Finset (Finset V)} {S : Finset V} (hS : S ∈ F) :
    ∃ C ∈ cores F, C ⊆ S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hmin : ∀ T ∈ F, T ⊆ S → T = S
    · exact ⟨S, mem_cores.mpr ⟨hS, hmin⟩, Subset.rfl⟩
    · push Not at hmin
      obtain ⟨T, hTF, hTS, hTne⟩ := hmin
      have hlt : T.card < n := hn ▸ card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTS, hTne⟩)
      obtain ⟨C, hC, hCT⟩ := ih T.card hlt hTF rfl
      exact ⟨C, hC, hCT.trans hTS⟩

/-- `cores F` is nonempty iff `F` is nonempty. -/
theorem cores_nonempty_iff {F : Finset (Finset V)} :
    (cores F).Nonempty ↔ F.Nonempty := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, cores_subset F hC⟩
  · rintro ⟨S, hS⟩
    obtain ⟨C, hC, -⟩ := exists_core_subset hS
    exact ⟨C, hC⟩

/-- `cores F = ∅` iff `F = ∅`. -/
theorem cores_eq_empty_iff {F : Finset (Finset V)} :
    cores F = ∅ ↔ F = ∅ := by
  rw [← not_nonempty_iff_eq_empty, ← not_nonempty_iff_eq_empty, cores_nonempty_iff]

/-- Characterization of `IsPliable`. -/
theorem isPliable_iff {F : Finset (Finset V)} :
    IsPliable F ↔ ∀ A ∈ F, ∀ B ∈ F,
      (A ∩ B ∈ F ∧ A ∪ B ∈ F) ∨ (A ∩ B ∈ F ∧ A \ B ∈ F) ∨
      (A ∩ B ∈ F ∧ B \ A ∈ F) ∨ (A ∪ B ∈ F ∧ A \ B ∈ F) ∨
      (A ∪ B ∈ F ∧ B \ A ∈ F) ∨ (A \ B ∈ F ∧ B \ A ∈ F) := Iff.rfl

/-- Applying pliability to two members of `F`. -/
theorem IsPliable.apply {F : Finset (Finset V)} (hF : IsPliable F) {A B : Finset V}
    (hA : A ∈ F) (hB : B ∈ F) :
    (A ∩ B ∈ F ∧ A ∪ B ∈ F) ∨ (A ∩ B ∈ F ∧ A \ B ∈ F) ∨
    (A ∩ B ∈ F ∧ B \ A ∈ F) ∨ (A ∪ B ∈ F ∧ A \ B ∈ F) ∨
    (A ∪ B ∈ F ∧ B \ A ∈ F) ∨ (A \ B ∈ F ∧ B \ A ∈ F) :=
  hF A hA B hB

/-- Characterization of `IsUncrossable`. -/
theorem isUncrossable_iff {F : Finset (Finset V)} :
    IsUncrossable F ↔ ∀ A ∈ F, ∀ B ∈ F,
      (A ∩ B ∈ F ∧ A ∪ B ∈ F) ∨ (A \ B ∈ F ∧ B \ A ∈ F) := Iff.rfl

/-- Characterization of `IsSemiUncrossable`. -/
theorem isSemiUncrossable_iff {F : Finset (Finset V)} :
    IsSemiUncrossable F ↔ ∀ A ∈ F, ∀ B ∈ F,
      (A ∩ B ∈ F ∧ (A ∪ B ∈ F ∨ A \ B ∈ F ∨ B \ A ∈ F)) ∨ (A \ B ∈ F ∧ B \ A ∈ F) := Iff.rfl

omit [DecidableEq V] in
/-- Characterization of `IsLaminar`. -/
theorem isLaminar_iff {L : Finset (Finset V)} :
    IsLaminar L ↔ ∀ A ∈ L, ∀ B ∈ L, Finset.NestedOrDisjoint A B := Iff.rfl

omit [DecidableEq V] in
/-- Any two sets in a laminar family are nested or disjoint. -/
theorem IsLaminar.nestedOrDisjoint {L : Finset (Finset V)} (hL : IsLaminar L)
    {A B : Finset V} (hA : A ∈ L) (hB : B ∈ L) : Finset.NestedOrDisjoint A B :=
  hL A hA B hB

omit [DecidableEq V] in
/-- The empty family is laminar. -/
theorem isLaminar_empty : IsLaminar (∅ : Finset (Finset V)) :=
  fun _ h ↦ absurd h (notMem_empty _)

end PureSetFamilies

section SetFamilyDefs

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- An edge set `J` covers a set family `F` if `d_J(S) ≥ 1` for every `S ∈ F`. -/
def IsCover (ends : E → Sym2 V) (F : Finset (Finset V)) (J : Finset E) : Prop :=
  ∀ S ∈ F, 1 ≤ cutDeg ends J S

/-- `IsCover` is decidable on finite graphs and families. -/
instance instDecidableIsCover (ends : E → Sym2 V) (F : Finset (Finset V)) (J : Finset E) :
    Decidable (IsCover ends F J) :=
  inferInstanceAs (Decidable (∀ S ∈ F, 1 ≤ cutDeg ends J S))

/-- An edge set `I` is an inclusion-minimal cover of `F` if `I` covers `F` and deleting any
single edge of `I` leaves some set in `F` uncovered. -/
def IsMinimalCover (ends : E → Sym2 V) (F : Finset (Finset V)) (I : Finset E) : Prop :=
  IsCover ends F I ∧ ∀ e ∈ I, ¬IsCover ends F (I.erase e)

/-- The residual family $\mathcal{F}^I = \{S \in \mathcal{F} : d_I(S) = 0\}$ of sets in `F`
uncovered by `I`. -/
def residualFamily (ends : E → Sym2 V) (F : Finset (Finset V)) (I : Finset E) :
    Finset (Finset V) :=
  F.filter fun S ↦ cutDeg ends I S = 0

/-- A set family `F` is symmetric if $V \setminus S \in \mathcal{F}$ whenever
$S \in \mathcal{F}$. -/
def IsSymmetric (F : Finset (Finset V)) : Prop :=
  ∀ S ∈ F, Sᶜ ∈ F

/-- Definition 1 (`main.tex:159-162`): Property $(\gamma)$ for a set family `F` with respect to
the graph `ends`. For any edge set `I`, any $S_1 \subsetneq S_2$ in $\mathcal{F}^I$, and any
core $C \in \mathcal{C}_{\mathcal{F}^I}$ crossing both $S_1$ and $S_2$, the set
$S_2 \setminus (S_1 \cup C)$ is either empty or belongs to $\mathcal{F}^I$. -/
def HasPropertyGamma (ends : E → Sym2 V) (F : Finset (Finset V)) : Prop :=
  ∀ I : Finset E, ∀ S₁ ∈ residualFamily ends F I, ∀ S₂ ∈ residualFamily ends F I,
    S₁ ⊂ S₂ → ∀ C ∈ cores (residualFamily ends F I),
      Finset.Crosses C S₁ → Finset.Crosses C S₂ →
      S₂ \ (S₁ ∪ C) = ∅ ∨ S₂ \ (S₁ ∪ C) ∈ residualFamily ends F I

/-- Definition 1 (`main.tex:157-163`): a set family `F` is $\gamma$-pliable if it is pliable and
satisfies Property $(\gamma)$. -/
def IsGammaPliable (ends : E → Sym2 V) (F : Finset (Finset V)) : Prop :=
  IsPliable F ∧ HasPropertyGamma ends F

/-- A set `S` is a witness set for an edge `e ∈ I` if `e` is the unique edge of `I`
covering `S`. -/
def IsWitnessSet (ends : E → Sym2 V) (I : Finset E) (e : E) (S : Finset V) : Prop :=
  cutEdges ends I S = {e}

/-- A subfamily `L ⊆ F` is a witness family for `I` if `|L| = |I|` and every edge `e ∈ I`
has a witness set in `L`. -/
def IsWitnessFamily (ends : E → Sym2 V) (F : Finset (Finset V)) (I : Finset E)
    (L : Finset (Finset V)) : Prop :=
  L ⊆ F ∧ L.card = I.card ∧ ∀ e ∈ I, ∃ S ∈ L, IsWitnessSet ends I e S

/-- Membership in `residualFamily`. -/
theorem mem_residualFamily {ends : E → Sym2 V} {F : Finset (Finset V)} {I : Finset E}
    {S : Finset V} :
    S ∈ residualFamily ends F I ↔ S ∈ F ∧ cutDeg ends I S = 0 := by
  simp [residualFamily]

/-- `residualFamily` with the empty edge set is `F` itself. -/
@[simp]
theorem residualFamily_empty (ends : E → Sym2 V) (F : Finset (Finset V)) :
    residualFamily ends F ∅ = F := by
  ext S
  simp [mem_residualFamily]

/-- Taking the residual family twice equals taking the residual family with the union. -/
theorem residualFamily_residualFamily (ends : E → Sym2 V) (F : Finset (Finset V))
    (I₁ I₂ : Finset E) :
    residualFamily ends (residualFamily ends F I₁) I₂ = residualFamily ends F (I₁ ∪ I₂) := by
  ext S
  simp only [mem_residualFamily, cutDeg_union_eq_zero_iff]
  tauto

/-- `J` covers `F` iff `residualFamily ends F J` is empty. -/
theorem isCover_iff_residualFamily_eq_empty {ends : E → Sym2 V} {F : Finset (Finset V)}
    {J : Finset E} :
    IsCover ends F J ↔ residualFamily ends F J = ∅ := by
  rw [IsCover, eq_empty_iff_forall_notMem]
  constructor
  · intro h S hS
    rw [mem_residualFamily] at hS
    have := h S hS.1
    omega
  · intro h S hS
    by_contra hlt
    have h0 : cutDeg ends J S = 0 := by omega
    exact h S (mem_residualFamily.mpr ⟨hS, h0⟩)

/-- A superset of a cover is still a cover. -/
theorem IsCover.mono {ends : E → Sym2 V} {F : Finset (Finset V)} {J₁ J₂ : Finset E}
    (h₁ : IsCover ends F J₁) (hsub : J₁ ⊆ J₂) : IsCover ends F J₂ :=
  fun S hS ↦ (h₁ S hS).trans (cutDeg_mono hsub S)

/-- If `F` has a cover, then `∅ ∉ F`. -/
theorem IsCover.notMem_empty {ends : E → Sym2 V} {F : Finset (Finset V)} {J : Finset E}
    (hJ : IsCover ends F J) : (∅ : Finset V) ∉ F := by
  intro h
  have := hJ ∅ h
  simp at this

/-- If `F` has a cover, then `Finset.univ ∉ F`. -/
theorem IsCover.notMem_univ {ends : E → Sym2 V} {F : Finset (Finset V)} {J : Finset E}
    (hJ : IsCover ends F J) : (Finset.univ : Finset V) ∉ F := by
  intro h
  have := hJ Finset.univ h
  simp at this

/-- Characterization of `IsCover`. -/
theorem isCover_iff {ends : E → Sym2 V} {F : Finset (Finset V)} {J : Finset E} :
    IsCover ends F J ↔ ∀ S ∈ F, 1 ≤ cutDeg ends J S := Iff.rfl

/-- Applying `IsCover` to a member of `F`. -/
theorem IsCover.one_le_cutDeg {ends : E → Sym2 V} {F : Finset (Finset V)} {J : Finset E}
    (hJ : IsCover ends F J) {S : Finset V} (hS : S ∈ F) : 1 ≤ cutDeg ends J S :=
  hJ S hS

/-- Characterization of `IsMinimalCover`. -/
theorem isMinimalCover_iff {ends : E → Sym2 V} {F : Finset (Finset V)} {I : Finset E} :
    IsMinimalCover ends F I ↔ IsCover ends F I ∧ ∀ e ∈ I, ¬IsCover ends F (I.erase e) := Iff.rfl

/-- Every inclusion-minimal cover is a cover. -/
theorem IsMinimalCover.isCover {ends : E → Sym2 V} {F : Finset (Finset V)} {I : Finset E}
    (hI : IsMinimalCover ends F I) : IsCover ends F I := hI.1

/-- Deleting any edge from an inclusion-minimal cover destroys the cover property. -/
theorem IsMinimalCover.not_isCover_erase {ends : E → Sym2 V} {F : Finset (Finset V)} {I : Finset E}
    (hI : IsMinimalCover ends F I) {e : E} (he : e ∈ I) : ¬IsCover ends F (I.erase e) := hI.2 e he

/-- Characterization of `IsSymmetric`. -/
theorem isSymmetric_iff {F : Finset (Finset V)} :
    IsSymmetric F ↔ ∀ S ∈ F, Sᶜ ∈ F := Iff.rfl

/-- Applying `IsSymmetric` to a member of `F`. -/
theorem IsSymmetric.compl_mem {F : Finset (Finset V)} (hF : IsSymmetric F)
    {S : Finset V} (hS : S ∈ F) : Sᶜ ∈ F := hF S hS

/-- Characterization of `HasPropertyGamma`. -/
theorem hasPropertyGamma_iff {ends : E → Sym2 V} {F : Finset (Finset V)} :
    HasPropertyGamma ends F ↔
      ∀ I : Finset E, ∀ S₁ ∈ residualFamily ends F I, ∀ S₂ ∈ residualFamily ends F I,
        S₁ ⊂ S₂ → ∀ C ∈ cores (residualFamily ends F I),
          Finset.Crosses C S₁ → Finset.Crosses C S₂ →
          S₂ \ (S₁ ∪ C) = ∅ ∨ S₂ \ (S₁ ∪ C) ∈ residualFamily ends F I := Iff.rfl

/-- Applying `HasPropertyGamma` to the family `F` itself (`I = ∅`). -/
theorem HasPropertyGamma.apply_self {ends : E → Sym2 V} {F : Finset (Finset V)}
    (hγ : HasPropertyGamma ends F) {S₁ S₂ C : Finset V}
    (hS₁ : S₁ ∈ F) (hS₂ : S₂ ∈ F) (hsub : S₁ ⊂ S₂) (hC : C ∈ cores F)
    (hcr₁ : Finset.Crosses C S₁) (hcr₂ : Finset.Crosses C S₂) :
    S₂ \ (S₁ ∪ C) = ∅ ∨ S₂ \ (S₁ ∪ C) ∈ F := by
  have h := hγ ∅ S₁ (by simpa using hS₁) S₂ (by simpa using hS₂) hsub C (by simpa using hC)
    hcr₁ hcr₂
  simpa using h

/-- Characterization of `IsGammaPliable`. -/
theorem isGammaPliable_iff {ends : E → Sym2 V} {F : Finset (Finset V)} :
    IsGammaPliable ends F ↔ IsPliable F ∧ HasPropertyGamma ends F := Iff.rfl

/-- Extracting `HasPropertyGamma` from `IsGammaPliable`. -/
theorem IsGammaPliable.hasPropertyGamma {ends : E → Sym2 V} {F : Finset (Finset V)}
    (hF : IsGammaPliable ends F) : HasPropertyGamma ends F := hF.2

/-- Characterization of `IsWitnessSet`. -/
theorem isWitnessSet_iff {ends : E → Sym2 V} {I : Finset E} {e : E} {S : Finset V} :
    IsWitnessSet ends I e S ↔ cutEdges ends I S = {e} := Iff.rfl

/-- The cut of a witness set for `e` in `I` equals `{e}`. -/
theorem IsWitnessSet.cutEdges_eq {ends : E → Sym2 V} {I : Finset E} {e : E} {S : Finset V}
    (h : IsWitnessSet ends I e S) : cutEdges ends I S = {e} := h

/-- The witnessed edge belongs to `cutEdges ends I S`. -/
theorem IsWitnessSet.mem_cutEdges {ends : E → Sym2 V} {I : Finset E} {e : E} {S : Finset V}
    (h : IsWitnessSet ends I e S) : e ∈ cutEdges ends I S :=
  h.cutEdges_eq ▸ mem_singleton_self e

/-- Any edge in `cutEdges ends I S` for a witness set of `e` equals `e`. -/
theorem IsWitnessSet.eq_of_mem_cutEdges {ends : E → Sym2 V} {I : Finset E} {e g : E}
    {S : Finset V} (h : IsWitnessSet ends I e S) (hg : g ∈ cutEdges ends I S) : g = e := by
  rw [h.cutEdges_eq, mem_singleton] at hg
  exact hg

/-- Characterization of `IsWitnessFamily`. -/
theorem isWitnessFamily_iff {ends : E → Sym2 V} {F : Finset (Finset V)} {I : Finset E}
    {L : Finset (Finset V)} :
    IsWitnessFamily ends F I L ↔
      L ⊆ F ∧ L.card = I.card ∧ ∀ e ∈ I, ∃ S ∈ L, IsWitnessSet ends I e S := Iff.rfl

/-- A witness family is a subfamily of `F`. -/
theorem IsWitnessFamily.subset {ends : E → Sym2 V} {F : Finset (Finset V)} {I : Finset E}
    {L : Finset (Finset V)} (hL : IsWitnessFamily ends F I L) : L ⊆ F := hL.1

/-- A witness family for `I` has the same cardinality as `I`. -/
theorem IsWitnessFamily.card_eq {ends : E → Sym2 V} {F : Finset (Finset V)} {I : Finset E}
    {L : Finset (Finset V)} (hL : IsWitnessFamily ends F I L) : L.card = I.card := hL.2.1

/-- Every edge of `I` has a witness set in a witness family `L`. -/
theorem IsWitnessFamily.exists_witness {ends : E → Sym2 V} {F : Finset (Finset V)} {I : Finset E}
    {L : Finset (Finset V)} (hL : IsWitnessFamily ends F I L) {e : E} (he : e ∈ I) :
    ∃ S ∈ L, IsWitnessSet ends I e S := hL.2.2 e he

/-- Every edge of an inclusion-minimal cover `I` has a witness set in `F`. -/
theorem IsMinimalCover.exists_witnessSet {ends : E → Sym2 V} {F : Finset (Finset V)}
    {I : Finset E} (hI : IsMinimalCover ends F I) {e : E} (he : e ∈ I) :
    ∃ S ∈ F, IsWitnessSet ends I e S := by
  have hnc : ¬IsCover ends F (I.erase e) := hI.2 e he
  rw [IsCover] at hnc
  push Not at hnc
  obtain ⟨S, hSF, hlt⟩ := hnc
  have h0 : cutEdges ends (I.erase e) S = ∅ := cutDeg_eq_zero_iff.mp (by omega)
  have hne : (cutEdges ends I S).Nonempty := one_le_cutDeg_iff.mp (hI.1 S hSF)
  refine ⟨S, hSF, ?_⟩
  rw [IsWitnessSet]
  ext f
  simp only [mem_singleton]
  constructor
  · intro hf
    by_contra hfe
    have hf' : f ∈ cutEdges ends (I.erase e) S := by
      rw [cutEdges_erase_left]
      exact mem_erase.mpr ⟨hfe, hf⟩
    rw [h0] at hf'
    exact notMem_empty f hf'
  · intro hfe
    rw [hfe]
    obtain ⟨g, hg⟩ := hne
    by_cases hge : g = e
    · exact hge ▸ hg
    · exfalso
      have hg' : g ∈ cutEdges ends (I.erase e) S := by
        rw [cutEdges_erase_left]
        exact mem_erase.mpr ⟨hge, hg⟩
      rw [h0] at hg'
      exact notMem_empty g hg'

/-- A witness set uniquely determines its edge. -/
theorem IsWitnessSet.unique_edge {ends : E → Sym2 V} {I : Finset E} {e₁ e₂ : E} {S : Finset V}
    (h₁ : IsWitnessSet ends I e₁ S) (h₂ : IsWitnessSet ends I e₂ S) : e₁ = e₂ := by
  rw [IsWitnessSet] at h₁ h₂
  exact singleton_injective (h₁.symm.trans h₂)

/-- Every set in a witness family `L` for `I` is a witness set for a unique edge in `I`. -/
theorem IsWitnessFamily.existsUnique_edge {ends : E → Sym2 V} {F : Finset (Finset V)}
    {I : Finset E} {L : Finset (Finset V)} (hL : IsWitnessFamily ends F I L)
    {S : Finset V} (hS : S ∈ L) :
    ∃! e, e ∈ I ∧ IsWitnessSet ends I e S := by
  classical
  choose wit hwit using hL.2.2
  have hinj : Set.InjOn (fun e : {e // e ∈ I} ↦ wit e.1 e.2) Set.univ := by
    intro a _ b _ hab
    dsimp only at hab
    have h1 := (hwit a.1 a.2).2
    have h2 := (hwit b.1 b.2).2
    rw [hab] at h1
    exact Subtype.ext (h1.unique_edge h2)
  let f : {e // e ∈ I} → {T // T ∈ L} := fun e ↦ ⟨wit e.1 e.2, (hwit e.1 e.2).1⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    exact hinj (Set.mem_univ a) (Set.mem_univ b) (congrArg Subtype.val hab)
  have hcard : Fintype.card {e // e ∈ I} = Fintype.card {T // T ∈ L} := by
    simp [Fintype.card_coe, hL.2.1]
  obtain ⟨⟨e, he⟩, hfe⟩ :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩).2 ⟨S, hS⟩
  have hSw : IsWitnessSet ends I e S := by
    have hval : wit e he = S := congrArg Subtype.val hfe
    rw [← hval]
    exact (hwit e he).2
  exact ⟨e, ⟨he, hSw⟩, fun e' ⟨_, hSw'⟩ ↦ hSw'.unique_edge hSw⟩

/-- In a witness family, distinct sets cannot be witness sets for the same edge. -/
theorem IsWitnessFamily.eq_of_isWitnessSet {ends : E → Sym2 V} {F : Finset (Finset V)}
    {I : Finset E} {L : Finset (Finset V)} (hL : IsWitnessFamily ends F I L)
    {e : E} {S₁ S₂ : Finset V} (h₁L : S₁ ∈ L) (h₂L : S₂ ∈ L)
    (h₁ : IsWitnessSet ends I e S₁) (h₂ : IsWitnessSet ends I e S₂) : S₁ = S₂ := by
  classical
  -- Each S ∈ L maps to its unique edge in I; this map is surjective (by hL.2.2) between
  -- equal-cardinality finite types, hence injective.
  let g : {T // T ∈ L} → {x // x ∈ I} := fun T ↦
    ⟨Classical.choose (hL.existsUnique_edge T.2),
      (Classical.choose_spec (hL.existsUnique_edge T.2)).1.1⟩
  have hg_wit : ∀ T : {T // T ∈ L}, IsWitnessSet ends I (g T).1 T.1 := fun T ↦
    (Classical.choose_spec (hL.existsUnique_edge T.2)).1.2
  have hg_surj : Function.Surjective g := by
    rintro ⟨x, hx⟩
    obtain ⟨S, hSL, hSx⟩ := hL.2.2 x hx
    refine ⟨⟨S, hSL⟩, Subtype.ext ?_⟩
    exact (hg_wit ⟨S, hSL⟩).unique_edge hSx
  have hcard : Fintype.card {T // T ∈ L} = Fintype.card {x // x ∈ I} := by
    simp [Fintype.card_coe, hL.2.1]
  have hg_inj : Function.Injective g :=
    ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg_surj, hcard⟩).1
  have h1eq : (g ⟨S₁, h₁L⟩).1 = e := (hg_wit ⟨S₁, h₁L⟩).unique_edge h₁
  have h2eq : (g ⟨S₂, h₂L⟩).1 = e := (hg_wit ⟨S₂, h₂L⟩).unique_edge h₂
  exact congrArg Subtype.val (hg_inj (Subtype.ext (h1eq.trans h2eq.symm)))

/-- If `F` is symmetric and nonempty with `∅ ∉ F`, then `F` has at least two distinct cores. -/
theorem IsSymmetric.two_le_card_cores {F : Finset (Finset V)} (hsym : IsSymmetric F)
    (hne : F.Nonempty) (hempty : (∅ : Finset V) ∉ F) :
    2 ≤ (cores F).card := by
  obtain ⟨C₁, hC₁⟩ := cores_nonempty_iff.mpr hne
  have hC₁F : C₁ ∈ F := cores_subset F hC₁
  have hC₁compl : C₁ᶜ ∈ F := hsym C₁ hC₁F
  obtain ⟨C₂, hC₂, hC₂sub⟩ := exists_core_subset hC₁compl
  have hne12 : C₁ ≠ C₂ := by
    rintro rfl
    have hsub : C₁ ⊆ C₁ᶜ := hC₂sub
    have hC₁empty : C₁ = ∅ := by
      ext v
      simp only [notMem_empty, iff_false]
      intro hv
      exact (mem_compl.mp (hsub hv)) hv
    exact hempty (hC₁empty ▸ hC₁F)
  have hsub2 : ({C₁, C₂} : Finset (Finset V)) ⊆ cores F := by
    intro X hX
    simp only [mem_insert, mem_singleton] at hX
    rcases hX with rfl | rfl <;> assumption
  calc
    2 = ({C₁, C₂} : Finset (Finset V)).card := (card_pair hne12).symm
    _ ≤ (cores F).card := card_le_card hsub2

end SetFamilyDefs

section BasicLemmas

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Lemma `l:res` (`main.tex:281-283`, pliable case): if `F` is pliable, then the residual
family $\mathcal{F}^I$ is pliable for any edge set `I`. -/
theorem IsPliable.residual {ends : E → Sym2 V} {F : Finset (Finset V)} (hF : IsPliable F)
    (I : Finset E) : IsPliable (residualFamily ends F I) := by
  intro A hA B hB
  rw [mem_residualFamily] at hA hB
  have h_inter := cutDeg_inter_eq_zero hA.2 hB.2
  have h_union := cutDeg_union_eq_zero hA.2 hB.2
  have h_ab := cutDeg_sdiff_eq_zero hA.2 hB.2
  have h_ba := cutDeg_sdiff_eq_zero hB.2 hA.2
  rcases hF A hA.1 B hB.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨mem_residualFamily.mpr ⟨h1, h_inter⟩, mem_residualFamily.mpr ⟨h2, h_union⟩⟩
  · exact Or.inr (Or.inl ⟨mem_residualFamily.mpr ⟨h1, h_inter⟩, mem_residualFamily.mpr ⟨h2, h_ab⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨mem_residualFamily.mpr ⟨h1, h_inter⟩,
      mem_residualFamily.mpr ⟨h2, h_ba⟩⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨mem_residualFamily.mpr ⟨h1, h_union⟩,
      mem_residualFamily.mpr ⟨h2, h_ab⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨mem_residualFamily.mpr ⟨h1, h_union⟩,
      mem_residualFamily.mpr ⟨h2, h_ba⟩⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨mem_residualFamily.mpr ⟨h1, h_ab⟩,
      mem_residualFamily.mpr ⟨h2, h_ba⟩⟩))))

/-- Property $(\gamma)$ is preserved under taking residual families. -/
theorem HasPropertyGamma.residual {ends : E → Sym2 V} {F : Finset (Finset V)}
    (hγ : HasPropertyGamma ends F) (I : Finset E) :
    HasPropertyGamma ends (residualFamily ends F I) := by
  intro I' S₁ hS₁ S₂ hS₂ hsub C hC hcr₁ hcr₂
  rw [residualFamily_residualFamily] at hS₁ hS₂ hC ⊢
  exact hγ (I ∪ I') S₁ hS₁ S₂ hS₂ hsub C hC hcr₁ hcr₂

/-- Lemma `l:res` (`main.tex:281-283`, $\gamma$-pliable case): if `F` is $\gamma$-pliable,
then the residual family $\mathcal{F}^I$ is $\gamma$-pliable for any edge set `I`. -/
theorem IsGammaPliable.residual {ends : E → Sym2 V} {F : Finset (Finset V)}
    (hF : IsGammaPliable ends F) (I : Finset E) :
    IsGammaPliable ends (residualFamily ends F I) :=
  ⟨hF.1.residual I, hF.2.residual I⟩

/-- Taking a residual family preserves symmetry. -/
theorem IsSymmetric.residual {ends : E → Sym2 V} {F : Finset (Finset V)} (hF : IsSymmetric F)
    (I : Finset E) : IsSymmetric (residualFamily ends F I) := by
  intro S hS
  rw [mem_residualFamily] at hS ⊢
  exact ⟨hF S hS.1, by rw [cutDeg_compl]; exact hS.2⟩

/-- Taking a residual family preserves semi-uncrossability. -/
theorem IsSemiUncrossable.residual {ends : E → Sym2 V} {F : Finset (Finset V)}
    (hF : IsSemiUncrossable F) (I : Finset E) :
    IsSemiUncrossable (residualFamily ends F I) := by
  intro A hA B hB
  rw [mem_residualFamily] at hA hB
  have h_inter := cutDeg_inter_eq_zero hA.2 hB.2
  have h_union := cutDeg_union_eq_zero hA.2 hB.2
  have h_ab := cutDeg_sdiff_eq_zero hA.2 hB.2
  have h_ba := cutDeg_sdiff_eq_zero hB.2 hA.2
  rcases hF A hA.1 B hB.1 with ⟨h1, h2 | h2 | h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨mem_residualFamily.mpr ⟨h1, h_inter⟩,
      Or.inl (mem_residualFamily.mpr ⟨h2, h_union⟩)⟩
  · exact Or.inl ⟨mem_residualFamily.mpr ⟨h1, h_inter⟩,
      Or.inr (Or.inl (mem_residualFamily.mpr ⟨h2, h_ab⟩))⟩
  · exact Or.inl ⟨mem_residualFamily.mpr ⟨h1, h_inter⟩,
      Or.inr (Or.inr (mem_residualFamily.mpr ⟨h2, h_ba⟩))⟩
  · exact Or.inr ⟨mem_residualFamily.mpr ⟨h1, h_ab⟩, mem_residualFamily.mpr ⟨h2, h_ba⟩⟩

end BasicLemmas

section PureSetFamilyLemmas

variable {V : Type*} [DecidableEq V]

/-- Lemma `l:CS` (`main.tex:287-291`, first part): for a pliable family `F`, any
$A \in \mathcal{F}$, and any core $C \in \mathcal{C}_{\mathcal{F}}$, either $C \subseteq A$,
or $C$ and $A$ are disjoint, or both $A \setminus C$ and $A \cup C$ belong to `F`. -/
theorem IsPliable.core_subset_or_disjoint_or_diff_union {F : Finset (Finset V)} (hF : IsPliable F)
    {A C : Finset V} (hA : A ∈ F) (hC : C ∈ cores F) :
    C ⊆ A ∨ Disjoint C A ∨ (A \ C ∈ F ∧ A ∪ C ∈ F) := by
  rw [mem_cores] at hC
  by_cases hsub : C ⊆ A
  · exact Or.inl hsub
  by_cases hdisj : Disjoint C A
  · exact Or.inr (Or.inl hdisj)
  right
  right
  have hnot_inter : C ∩ A ∉ F := by
    intro hmem
    have heq : C ∩ A = C := hC.2 (C ∩ A) hmem inter_subset_left
    exact hsub (heq ▸ inter_subset_right)
  have hnot_sdiff : C \ A ∉ F := by
    intro hmem
    have heq : C \ A = C := hC.2 (C \ A) hmem sdiff_subset
    have hdisj' : Disjoint C A := by
      rw [← heq]
      exact sdiff_disjoint
    exact hdisj hdisj'
  rcases hF C hC.1 A hA with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact absurd h1 hnot_inter
  · exact absurd h1 hnot_inter
  · exact absurd h1 hnot_inter
  · exact absurd h2 hnot_sdiff
  · exact ⟨h2, union_comm C A ▸ h1⟩
  · exact absurd h1 hnot_sdiff

/-- Lemma `l:CS` (`main.tex:290`, consequence): the cores of a pliable set family are pairwise
disjoint. -/
theorem IsPliable.pairwiseDisjoint_cores {F : Finset (Finset V)} (hF : IsPliable F) :
    (cores F : Set (Finset V)).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  simp only [mem_coe] at hC₁ hC₂
  rcases hF.core_subset_or_disjoint_or_diff_union (cores_subset F hC₂) hC₁ with
    hsub | hdisj | ⟨hdiff, _⟩
  · exact absurd ((mem_cores.mp hC₂).2 C₁ (cores_subset F hC₁) hsub) hne
  · exact hdisj
  · have heq : C₂ \ C₁ = C₂ := (mem_cores.mp hC₂).2 (C₂ \ C₁) hdiff sdiff_subset
    have hdisj : Disjoint C₂ C₁ := heq ▸ sdiff_disjoint
    exact hdisj.symm

/-- Every uncrossable set family is semi-uncrossable (`main.tex:234-236`). -/
theorem IsUncrossable.isSemiUncrossable {F : Finset (Finset V)} (hF : IsUncrossable F) :
    IsSemiUncrossable F := by
  intro A hA B hB
  rcases hF A hA B hB with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, Or.inl h2⟩
  · exact Or.inr ⟨h1, h2⟩

/-- Every semi-uncrossable set family is pliable (`main.tex:234-236`). -/
theorem IsSemiUncrossable.isPliable {F : Finset (Finset V)} (hF : IsSemiUncrossable F) :
    IsPliable F := by
  intro A hA B hB
  rcases hF A hA B hB with ⟨h1, h2 | h2 | h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))

end PureSetFamilyLemmas

section GammaHierarchy

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Every semi-uncrossable set family is $\gamma$-pliable (`main.tex:234-236`). -/
theorem IsSemiUncrossable.isGammaPliable {ends : E → Sym2 V} {F : Finset (Finset V)}
    (hF : IsSemiUncrossable F) : IsGammaPliable ends F := by
  refine ⟨hF.isPliable, fun I S₁ hS₁ S₂ _ _ C hC hcr₁ _ ↦ ?_⟩
  exfalso
  have hres : IsSemiUncrossable (residualFamily ends F I) := hF.residual I
  rw [mem_cores] at hC
  rw [Finset.crosses_iff] at hcr₁
  have hnot_inter : C ∩ S₁ ∉ residualFamily ends F I := by
    intro hmem
    have heq : C ∩ S₁ = C := hC.2 (C ∩ S₁) hmem inter_subset_left
    obtain ⟨v, hv⟩ := hcr₁.2.1
    rw [mem_sdiff] at hv
    have hv' : v ∈ C ∩ S₁ := heq.symm ▸ hv.1
    exact hv.2 (mem_inter.mp hv').2
  have hnot_sdiff : C \ S₁ ∉ residualFamily ends F I := by
    intro hmem
    have heq : C \ S₁ = C := hC.2 (C \ S₁) hmem sdiff_subset
    obtain ⟨v, hv⟩ := hcr₁.1
    rw [mem_inter] at hv
    have hv' : v ∈ C \ S₁ := heq.symm ▸ hv.1
    exact (mem_sdiff.mp hv').2 hv.2
  rcases hres C hC.1 S₁ hS₁ with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hnot_inter h1
  · exact hnot_sdiff h1

/-- Every $\gamma$-pliable set family is pliable. -/
theorem IsGammaPliable.isPliable {ends : E → Sym2 V} {F : Finset (Finset V)}
    (hF : IsGammaPliable ends F) : IsPliable F := hF.1

end GammaHierarchy

end Papers.arxiv_2404_00683
