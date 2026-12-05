module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Elaroussi, Lhouari Nourine, Simon
   Vilmin, "Half-space separation in monophonic convexity", arXiv:2404.17564 (v1),
   https://arxiv.org/abs/2404.17564v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17564.Basic

import PaperLib.Combinatorics.GraphConvexity.ChordalPaths
import PaperLib.Combinatorics.GraphConvexity.MonophonicStructure
import Mathlib.Tactic.FinCases

/-!
# Saturation Operator and Minimal Forbidden Sets for Monophonic Half-Space Separation

This module formalizes the shadow-overlap remark (`content.tex` §2 lines 96–100) and the
saturation theory (`content.tex` §3.2 lines 238–359) of Mohammed Elaroussi, Lhouari Nourine, and
Simon Vilmin, *"Half-space separation in monophonic convexity"* (`arXiv:2404.17564v1`), on
canonical `SimpleGraph` carriers under standard Lean axioms:

1. **Shadow overlap (`content.tex` §2)**:
   - `monophonicShadow_eq_univ_of_not_disjoint`: if `(A ∩ B).Nonempty`, then
     `G.monophonicShadow A B = Set.univ`.
2. **Forbidden sets and MFS (`content.tex` §3.2)**:
   - `IsForbidden`, `mfs`, symmetry, non-singleton lower bound (`2 ≤ X.ncard`), Carathéodory
     upper bound (`X.Finite ∧ X.ncard ≤ 4`), descent to minimal forbidden sets
     (`isForbidden_iff_exists_mfs_subset`), and half-space splitting (`mfs_disjoint_halfSpace`).
3. **Pre-saturation `σ(A, B)` (`content.tex` §3.2)**:
   - `preSaturation`, convexity, monotonicity/inclusion, overlap collapse, half-space invariance,
     and `lem_pre_saturation` (proved in full generality without requiring `G.Connected`,
     `IsLinked G A B`, or convexity of `A` and `B`).
4. **Saturation `S(A, B)` and `IsSaturated` (`content.tex` §3.2)**:
   - `saturationSeq`, `saturation`, `IsSaturated`, finite termination in `Fintype.card V` steps,
     `isSaturated_saturation`, `lem_saturation`, and `saturation_eq_univ_of_seq_not_disjoint`.
5. **Non-vacuity and concrete `Fin` witnesses (`content.tex` Figs. 2–5)**:
   - `k2JoinIndepThree` (`Fin 5`) witness where `{0}` and `{1}` are disjoint, linked,
     monophonically convex, and saturated, yet not monophonic half-space separable.
   - `fiveVertexGem` (`Fin 5`) witness where pre-saturation strictly grows `A ⊂ preSaturation`.

## Main declarations

- `Papers.arxiv_2404_17564.monophonicShadow_eq_univ_of_not_disjoint`
- `Papers.arxiv_2404_17564.IsForbidden`
- `Papers.arxiv_2404_17564.mfs`
- `Papers.arxiv_2404_17564.isForbidden_iff_exists_mfs_subset`
- `Papers.arxiv_2404_17564.mfs_ncard_le_four`
- `Papers.arxiv_2404_17564.mfs_disjoint_halfSpace`
- `Papers.arxiv_2404_17564.preSaturation`
- `Papers.arxiv_2404_17564.lem_pre_saturation`
- `Papers.arxiv_2404_17564.saturationSeq`
- `Papers.arxiv_2404_17564.saturation`
- `Papers.arxiv_2404_17564.IsSaturated`
- `Papers.arxiv_2404_17564.saturationSeq_stabilizes_card`
- `Papers.arxiv_2404_17564.isSaturated_saturation`
- `Papers.arxiv_2404_17564.lem_saturation`
- `Papers.arxiv_2404_17564.saturation_eq_univ_of_seq_not_disjoint`

## Source correspondence

Corresponds to `content.tex` (§2 lines 96–100, §3.2 lines
238–359):
- Remark (`content.tex` lines 96–100): `monophonicShadow_eq_univ_of_not_disjoint`.
- Forbidden sets & `\mfs(A, B)` (`content.tex` lines 250–262): `IsForbidden`, `mfs`.
- Pre-saturation & `\label{lem:pre-saturation}` (`content.tex` lines 279–310):
  `preSaturation`, `lem_pre_saturation`.
- Saturation, `IsSaturated`, and Remark (`content.tex` lines 338–358):
  `saturationSeq`, `saturation`, `IsSaturated`, `saturationSeq_stabilizes_card`,
  `isSaturated_saturation`, `lem_saturation`, `saturation_eq_univ_of_seq_not_disjoint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_17564

/-! ### 1. Shadow Overlap Remark -/

section ShadowOverlap

/-- When `A` and `B` intersect, the monophonic shadow `G.monophonicShadow A B` equals `Set.univ`
(`content.tex` lines 96–100). -/
theorem monophonicShadow_eq_univ_of_not_disjoint {V : Type*} (G : SimpleGraph V)
    {A B : Set V} (h : (A ∩ B).Nonempty) :
    G.monophonicShadow A B = Set.univ :=
  Set.convexityShadow_eq_univ_of_inter_nonempty h

end ShadowOverlap

/-! ### 2. Forbidden Sets and Minimal Forbidden Sets (`MFS`) -/

section ForbiddenSets

/-- A vertex subset `X : Set V` is a *forbidden set* of `A` and `B` with respect to `G` if
`X ⊆ (A ∪ B)ᶜ` and `G.monophonicHull X` intersects both `A` and `B`. -/
def IsForbidden {V : Type*} (G : SimpleGraph V) (A B X : Set V) : Prop :=
  X ⊆ (A ∪ B)ᶜ ∧ (G.monophonicHull X ∩ A).Nonempty ∧ (G.monophonicHull X ∩ B).Nonempty

/-- Definitional equality for `IsForbidden`. -/
lemma isForbidden_def {V : Type*} (G : SimpleGraph V) (A B X : Set V) :
    IsForbidden G A B X =
      (X ⊆ (A ∪ B)ᶜ ∧ (G.monophonicHull X ∩ A).Nonempty ∧ (G.monophonicHull X ∩ B).Nonempty) := by
  rfl

/-- Characterization of `IsForbidden`. -/
@[simp]
theorem isForbidden_iff {V : Type*} {G : SimpleGraph V} {A B X : Set V} :
    IsForbidden G A B X ↔
      X ⊆ (A ∪ B)ᶜ ∧ (G.monophonicHull X ∩ A).Nonempty ∧ (G.monophonicHull X ∩ B).Nonempty := by
  rfl

/-- Monotonicity of `IsForbidden` among subsets of `(A ∪ B)ᶜ`. -/
theorem IsForbidden.mono {V : Type*} {G : SimpleGraph V} {A B X Y : Set V}
    (hX : IsForbidden G A B X) (hXY : X ⊆ Y) (hY : Y ⊆ (A ∪ B)ᶜ) :
    IsForbidden G A B Y :=
  ⟨hY,
    hX.2.1.mono (Set.inter_subset_inter_left A (G.monophonicHull_mono hXY)),
    hX.2.2.mono (Set.inter_subset_inter_left B (G.monophonicHull_mono hXY))⟩

/-- Symmetry of `IsForbidden` in `A` and `B`. -/
theorem IsForbidden.symm {V : Type*} {G : SimpleGraph V} {A B X : Set V}
    (hX : IsForbidden G A B X) : IsForbidden G B A X :=
  ⟨by rw [Set.union_comm]; exact hX.1, hX.2.2, hX.2.1⟩

/-- Commutativity of `IsForbidden` in `A` and `B`. -/
theorem isForbidden_comm {V : Type*} (G : SimpleGraph V) (A B X : Set V) :
    IsForbidden G A B X ↔ IsForbidden G B A X :=
  ⟨IsForbidden.symm, IsForbidden.symm⟩

/-- Every forbidden set is nonempty. -/
theorem IsForbidden.nonempty {V : Type*} {G : SimpleGraph V} {A B X : Set V}
    (hX : IsForbidden G A B X) : X.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  subst hne
  obtain ⟨a, ha, -⟩ := hX.2.1
  rw [G.monophonicHull_empty] at ha
  exact ha

/-- Every forbidden set contains at least two distinct vertices (`|X| ≥ 2`). -/
theorem IsForbidden.exists_pair_subset {V : Type*} {G : SimpleGraph V} {A B X : Set V}
    (hX : IsForbidden G A B X) : ∃ u ∈ X, ∃ v ∈ X, u ≠ v := by
  obtain ⟨u, hu⟩ := hX.nonempty
  by_contra! hall
  have hsub : X ⊆ {u} := fun w hw ↦ Set.mem_singleton_iff.mpr (hall w hw u hu)
  have hhull : G.monophonicHull X ⊆ {u} :=
    G.monophonicHull_min hsub (G.isMonophonicConvex_singleton u)
  obtain ⟨a, haX, haA⟩ := hX.2.1
  have hau : a = u := Set.mem_singleton_iff.mp (hhull haX)
  subst hau
  exact hX.1 hu (Or.inl haA)

/-- Every finite forbidden set has cardinality at least `2` (`content.tex` line 252). -/
theorem IsForbidden.two_le_ncard {V : Type*} {G : SimpleGraph V} {A B X : Set V}
    (hX : IsForbidden G A B X) (hXfin : X.Finite) : 2 ≤ X.ncard := by
  obtain ⟨u, _, v, _, huv⟩ := hX.exists_pair_subset
  have hsub : ({u, v} : Set V) ⊆ X := fun z hz ↦ by
    rcases hz with rfl | rfl <;> assumption
  have hpair : ({u, v} : Set V).ncard = 2 := Set.ncard_pair huv
  rw [← hpair]
  exact Set.ncard_le_ncard hsub hXfin

/-- Every forbidden set satisfies `2 ≤ X.encard` in `ℕ∞`. -/
theorem IsForbidden.two_le_encard {V : Type*} {G : SimpleGraph V} {A B X : Set V}
    (hX : IsForbidden G A B X) : 2 ≤ X.encard := by
  obtain ⟨u, _, v, _, huv⟩ := hX.exists_pair_subset
  have hsub : ({u, v} : Set V) ⊆ X := fun z hz ↦ by
    rcases hz with rfl | rfl <;> assumption
  have hpair : ({u, v} : Set V).encard = 2 := Set.encard_pair huv
  rw [← hpair]
  exact Set.encard_le_encard hsub

/-- The family `mfs G A B` of inclusion-wise minimal forbidden sets of `A` and `B` in `G`. -/
def mfs {V : Type*} (G : SimpleGraph V) (A B : Set V) : Set (Set V) :=
  {X : Set V | Minimal (IsForbidden G A B) X}

/-- Definitional equality for `mfs`. -/
lemma mfs_def {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    mfs G A B = {X : Set V | Minimal (IsForbidden G A B) X} := by
  rfl

/-- Membership characterization for `mfs`. -/
@[simp]
theorem mem_mfs_iff {V : Type*} {G : SimpleGraph V} {A B X : Set V} :
    X ∈ mfs G A B ↔
      IsForbidden G A B X ∧ ∀ Y, IsForbidden G A B Y → Y ⊆ X → X ⊆ Y := by
  rfl

/-- Symmetry of `mfs` in `A` and `B`. -/
theorem mfs_symm {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    mfs G A B = mfs G B A := by
  ext X
  simp only [mem_mfs_iff, isForbidden_comm G A B]

/-- Every member of `mfs G A B` is a forbidden set. -/
theorem IsForbidden.of_mem_mfs {V : Type*} {G : SimpleGraph V} {A B X : Set V}
    (hX : X ∈ mfs G A B) : IsForbidden G A B X :=
  hX.1

private lemma exists_finset_isForbidden_card_le_four {V : Type*} {G : SimpleGraph V}
    {A B X : Set V} (hX : IsForbidden G A B X) :
    ∃ s : Finset V, (s : Set V) ⊆ X ∧ s.card ≤ 4 ∧ IsForbidden G A B (s : Set V) := by
  classical
  have hcara := (Set.hasCaratheodoryBound_iff_finset (C := G.monophonicConvexity)).mp
    G.hasCaratheodoryBound_monophonicConvexity_two
  obtain ⟨a, haX, haA⟩ := hX.2.1
  obtain ⟨b, hbX, hbB⟩ := hX.2.2
  obtain ⟨s₁, hs₁X, hs₁c, has₁⟩ := hcara X a haX
  obtain ⟨s₂, hs₂X, hs₂c, hbs₂⟩ := hcara X b hbX
  have hsub : ((s₁ ∪ s₂ : Finset V) : Set V) ⊆ X := by
    rw [Finset.coe_union]
    exact Set.union_subset hs₁X hs₂X
  refine ⟨s₁ ∪ s₂, hsub, (Finset.card_union_le s₁ s₂).trans (by omega), ?_⟩
  refine (isForbidden_iff).mpr ⟨hsub.trans hX.1, ?_, ?_⟩
  · refine ⟨a, G.monophonicHull_mono ?_ has₁, haA⟩
    rw [Finset.coe_union]
    exact Set.subset_union_left
  · refine ⟨b, G.monophonicHull_mono ?_ hbs₂, hbB⟩
    rw [Finset.coe_union]
    exact Set.subset_union_right

private lemma exists_minimal_finset_isForbidden {V : Type*} {G : SimpleGraph V} {A B : Set V} :
    ∀ n : ℕ, ∀ s : Finset V, s.card = n → IsForbidden G A B (s : Set V) →
      ∃ t : Finset V, (t : Set V) ⊆ s ∧ (t : Set V) ∈ mfs G A B := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hscard hs
    by_cases hmin : ∀ t : Finset V, t ⊂ s → ¬ IsForbidden G A B (t : Set V)
    · refine ⟨s, Set.Subset.rfl, mem_mfs_iff.mpr ⟨hs, fun Y hY hYs ↦ ?_⟩⟩
      obtain ⟨r, hrY, -, hrF⟩ := exists_finset_isForbidden_card_le_four hY
      have hrs : r ⊆ s := Finset.coe_subset.mp (hrY.trans hYs)
      rcases hrs.ssubset_or_eq with hss | rfl
      · exact (hmin r hss hrF).elim
      · exact hrY
    · push Not at hmin
      obtain ⟨t, hts, htF⟩ := hmin
      obtain ⟨u, hut, hu⟩ := ih t.card (hscard ▸ Finset.card_lt_card hts) t rfl htF
      exact ⟨u, hut.trans (Finset.coe_subset.mpr hts.subset), hu⟩

/-- Every minimal forbidden set is finite (`content.tex` lines 373–378). -/
theorem mfs_finite {V : Type*} {G : SimpleGraph V} {A B X : Set V}
    (hX : X ∈ mfs G A B) : X.Finite := by
  obtain ⟨s, hsX, -, hsF⟩ := exists_finset_isForbidden_card_le_four hX.1
  exact s.finite_toSet.subset ((mem_mfs_iff.mp hX).2 s hsF hsX)

/-- By Duchet's Carathéodory bound `2` for monophonic convexity, every minimal forbidden set has
cardinality at most `4` (`content.tex` lines 373–378). -/
theorem mfs_ncard_le_four {V : Type*} {G : SimpleGraph V} {A B X : Set V}
    (hX : X ∈ mfs G A B) : X.ncard ≤ 4 := by
  obtain ⟨s, hsX, hscard, hsF⟩ := exists_finset_isForbidden_card_le_four hX.1
  have hXs : X ⊆ (s : Set V) := (mem_mfs_iff.mp hX).2 s hsF hsX
  have heq : X = (s : Set V) := Set.Subset.antisymm hXs hsX
  rw [heq, Set.ncard_coe_finset]
  exact hscard

/-- Every minimal forbidden set has cardinality at least `2`. -/
theorem mfs_two_le_ncard {V : Type*} {G : SimpleGraph V} {A B X : Set V}
    (hX : X ∈ mfs G A B) : 2 ≤ X.ncard :=
  hX.1.two_le_ncard (mfs_finite hX)

/-- Every forbidden set contains a minimal forbidden set. -/
theorem IsForbidden.exists_mfs_subset {V : Type*} {G : SimpleGraph V} {A B X : Set V}
    (hX : IsForbidden G A B X) : ∃ Y ∈ mfs G A B, Y ⊆ X := by
  obtain ⟨s, hsX, -, hsF⟩ := exists_finset_isForbidden_card_le_four hX
  obtain ⟨t, hts, ht⟩ := exists_minimal_finset_isForbidden s.card s rfl hsF
  exact ⟨(t : Set V), ht, hts.trans hsX⟩

/-- For `X ⊆ (A ∪ B)ᶜ`, `X` is forbidden for `A` and `B` if and only if `X` contains a minimal
forbidden set `Y ∈ mfs G A B` (`content.tex` lines 251–255). -/
theorem isForbidden_iff_exists_mfs_subset {V : Type*} {G : SimpleGraph V} {A B X : Set V}
    (hX : X ⊆ (A ∪ B)ᶜ) :
    IsForbidden G A B X ↔ ∃ Y ∈ mfs G A B, Y ⊆ X := by
  refine ⟨IsForbidden.exists_mfs_subset, ?_⟩
  rintro ⟨Y, hY, hYX⟩
  exact hY.1.mono hYX hX

/-- Unconditional characterization of `IsForbidden G A B X` via `mfs G A B`. -/
theorem isForbidden_iff_subset_compl_and_exists_mfs {V : Type*} {G : SimpleGraph V}
    {A B X : Set V} :
    IsForbidden G A B X ↔ X ⊆ (A ∪ B)ᶜ ∧ ∃ Y ∈ mfs G A B, Y ⊆ X :=
  ⟨fun h ↦ ⟨h.1, h.exists_mfs_subset⟩, fun ⟨hsub, _, hY, hYX⟩ ↦ hY.1.mono hYX hsub⟩

/-- Any monophonic half-space `H` separating `A ⊆ H` and `B ⊆ Hᶜ` must split every forbidden set
`X` across both `H` and `Hᶜ`. -/
theorem IsForbidden.disjoint_halfSpace {V : Type*} {G : SimpleGraph V} {A B X H : Set V}
    (hH : G.IsMonophonicHalfSpace H) (hAH : A ⊆ H) (hBH : B ⊆ Hᶜ)
    (hX : IsForbidden G A B X) :
    (X ∩ H).Nonempty ∧ (X ∩ Hᶜ).Nonempty := by
  constructor
  · by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hXHc : X ⊆ Hᶜ := fun x hx ↦ fun hxH ↦
      Set.notMem_empty x (hne ▸ ⟨hx, hxH⟩)
    have hhull : G.monophonicHull X ⊆ Hᶜ := G.monophonicHull_min hXHc hH.2
    obtain ⟨a, haX, haA⟩ := hX.2.1
    exact hhull haX (hAH haA)
  · by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hXH : X ⊆ H := fun x hx ↦ by
      by_contra hxH
      exact Set.notMem_empty x (hne ▸ ⟨hx, hxH⟩)
    have hhull : G.monophonicHull X ⊆ H := G.monophonicHull_min hXH hH.1
    obtain ⟨b, hbX, hbB⟩ := hX.2.2
    exact hBH hbB (hhull hbX)

/-- Any monophonic half-space `H` separating `A ⊆ H` and `B ⊆ Hᶜ` meets both `H` and `Hᶜ` inside
every minimal forbidden set `X ∈ mfs G A B` (`content.tex` lines 253, 300–302). -/
theorem mfs_disjoint_halfSpace {V : Type*} {G : SimpleGraph V} {A B X H : Set V}
    (hH : G.IsMonophonicHalfSpace H) (hAH : A ⊆ H) (hBH : B ⊆ Hᶜ)
    (hX : X ∈ mfs G A B) :
    (X ∩ H).Nonempty ∧ (X ∩ Hᶜ).Nonempty :=
  hX.1.disjoint_halfSpace hH hAH hBH

/-- Any monophonic half-space `H` separating `A ⊆ H` and `B ⊆ Hᶜ` splits every minimal forbidden
set `X ∈ mfs G A B` so that `¬ X ⊆ H` and `¬ X ⊆ Hᶜ`. -/
theorem mfs_not_subset_halfSpace {V : Type*} {G : SimpleGraph V} {A B X H : Set V}
    (hH : G.IsMonophonicHalfSpace H) (hAH : A ⊆ H) (hBH : B ⊆ Hᶜ)
    (hX : X ∈ mfs G A B) :
    ¬ X ⊆ H ∧ ¬ X ⊆ Hᶜ := by
  obtain ⟨⟨y, hyX, hyH⟩, ⟨x, hxX, hxHc⟩⟩ := mfs_disjoint_halfSpace hH hAH hBH hX
  exact ⟨fun hsub ↦ hxHc (hsub hxX), fun hsub ↦ hsub hyX hyH⟩

end ForbiddenSets

/-! ### 3. Pre-Saturation `σ(A, B)` -/

section PreSaturation

/-- The *pre-saturation* `preSaturation G A B` (`σ(A, B)`) of `A` with respect to `B` in `G`
(`content.tex` line 281): the monophonic hull of `G.monophonicShadow A B` together with the
intersection `⋂ x ∈ X, G.monophonicHull (insert x A)` over all minimal forbidden sets
`X ∈ mfs G A B`. -/
def preSaturation {V : Type*} (G : SimpleGraph V) (A B : Set V) : Set V :=
  G.monophonicHull
    (G.monophonicShadow A B ∪ ⋃ X ∈ mfs G A B, ⋂ x ∈ X, G.monophonicHull (insert x A))

/-- Definitional equality for `preSaturation`. -/
lemma preSaturation_def {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    preSaturation G A B =
      G.monophonicHull
        (G.monophonicShadow A B ∪ ⋃ X ∈ mfs G A B, ⋂ x ∈ X, G.monophonicHull (insert x A)) := by
  rfl

/-- Membership characterization for `preSaturation`. -/
theorem mem_preSaturation_iff {V : Type*} {G : SimpleGraph V} {A B : Set V} {v : V} :
    v ∈ preSaturation G A B ↔
      v ∈ G.monophonicHull
        (G.monophonicShadow A B ∪
          ⋃ X ∈ mfs G A B, ⋂ x ∈ X, G.monophonicHull (insert x A)) := by
  rfl

/-- `G.monophonicShadow A B` is contained in `preSaturation G A B`. -/
theorem monophonicShadow_subset_preSaturation {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    G.monophonicShadow A B ⊆ preSaturation G A B :=
  Set.Subset.trans Set.subset_union_left (G.subset_monophonicHull _)

/-- Every set `A` is contained in `preSaturation G A B`. -/
theorem subset_preSaturation {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    A ⊆ preSaturation G A B :=
  (Set.subset_convexityShadow G.monophonicConvexity A B).trans
    (monophonicShadow_subset_preSaturation G A B)

/-- For every minimal forbidden set `X ∈ mfs G A B`, the intersection
`⋂ x ∈ X, G.monophonicHull (insert x A)` lies in `preSaturation G A B`. -/
theorem biInter_mfs_subset_preSaturation {V : Type*} (G : SimpleGraph V) (A B : Set V)
    {X : Set V} (hX : X ∈ mfs G A B) :
    (⋂ x ∈ X, G.monophonicHull (insert x A)) ⊆ preSaturation G A B := by
  rw [preSaturation_def]
  exact (Set.subset_biUnion_of_mem (u := fun Y ↦ ⋂ x ∈ Y, G.monophonicHull (insert x A)) hX).trans
    (Set.subset_union_right.trans (G.subset_monophonicHull _))

/-- `preSaturation G A B` is monophonically convex in `G`. -/
theorem isMonophonicConvex_preSaturation {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    G.IsMonophonicConvex (preSaturation G A B) :=
  G.isMonophonicConvex_monophonicHull _

/-- When `A` and `B` intersect, `preSaturation G A B = Set.univ` (`content.tex` line 284). -/
theorem preSaturation_eq_univ_of_not_disjoint {V : Type*} (G : SimpleGraph V) {A B : Set V}
    (h : (A ∩ B).Nonempty) : preSaturation G A B = Set.univ := by
  refine Set.Subset.antisymm (Set.subset_univ _) ?_
  rw [← monophonicShadow_eq_univ_of_not_disjoint G h]
  exact monophonicShadow_subset_preSaturation G A B

/-- Any monophonic half-space `H` separating `A ⊆ H` and `B ⊆ Hᶜ` contains `preSaturation G A B`
(`content.tex` lines 297–307). -/
theorem preSaturation_subset_of_halfSpace {V : Type*} {G : SimpleGraph V} {A B H : Set V}
    (hH : G.IsMonophonicHalfSpace H) (hAH : A ⊆ H) (hBH : B ⊆ Hᶜ) :
    preSaturation G A B ⊆ H := by
  refine G.monophonicHull_min (Set.union_subset ?_ ?_) hH.1
  · exact G.monophonicShadow_subset_of_halfSpace hH hAH hBH
  · refine Set.iUnion₂_subset fun X hX ↦ ?_
    obtain ⟨⟨x, hxX, hxH⟩, -⟩ := mfs_disjoint_halfSpace hH hAH hBH hX
    refine Set.iInter₂_subset_of_subset x hxX ?_
    exact G.monophonicHull_min (Set.insert_subset hxH hAH) hH.1

/-- **Pre-saturation invariance** (`content.tex`): `A` and `B` are
monophonic half-space separable in `G` if and only if `preSaturation G A B` and
`preSaturation G B A` are monophonic half-space separable in `G`. Proved in full generality
without requiring `G.Connected`, `IsLinked G A B`, or convexity of `A` and `B`. -/
theorem lem_pre_saturation {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    G.AreMonophonicHalfSpaceSeparable A B ↔
      G.AreMonophonicHalfSpaceSeparable (preSaturation G A B) (preSaturation G B A) := by
  constructor
  · intro hsep
    rw [SimpleGraph.areMonophonicHalfSpaceSeparable_iff] at hsep ⊢
    obtain ⟨H, hH1, hH2, hAH, hBH⟩ := hsep
    have hH : G.IsMonophonicHalfSpace H :=
      (SimpleGraph.isMonophonicHalfSpace_iff G).mpr ⟨hH1, hH2⟩
    refine ⟨H, hH1, hH2,
      preSaturation_subset_of_halfSpace hH hAH hBH,
      preSaturation_subset_of_halfSpace hH.compl hBH ?_⟩
    simpa only [compl_compl] using hAH
  · intro hsep
    exact hsep.mono (subset_preSaturation G A B) (subset_preSaturation G B A)

end PreSaturation

/-! ### 4. Saturation `S(A, B)` and `IsSaturated` -/

section Saturation

private def preSatPair {V : Type*} (G : SimpleGraph V) (p : Set V × Set V) : Set V × Set V :=
  (preSaturation G p.1 p.2, preSaturation G p.2 p.1)

/-- The iterative pre-saturation sequence `k ↦ (A_k, B_k)` (`content.tex` line 345), starting
with `(A, B)` and advancing via `p ↦ (preSaturation G p.1 p.2, preSaturation G p.2 p.1)`. -/
def saturationSeq {V : Type*} (G : SimpleGraph V) (A B : Set V) : ℕ → Set V × Set V :=
  fun k ↦ (preSatPair G)^[k] (A, B)

/-- Definitional equality for `saturationSeq`. -/
lemma saturationSeq_def {V : Type*} (G : SimpleGraph V) (A B : Set V) (k : ℕ) :
    saturationSeq G A B k =
      (fun p : Set V × Set V ↦ (preSaturation G p.1 p.2, preSaturation G p.2 p.1))^[k]
        (A, B) := by
  rfl

/-- Base step of `saturationSeq`: `saturationSeq G A B 0 = (A, B)`. -/
@[simp]
theorem saturationSeq_zero {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    saturationSeq G A B 0 = (A, B) := by
  rfl

/-- Inductive step of `saturationSeq`: `saturationSeq G A B (k + 1)` applies `preSaturation` to
both components of `saturationSeq G A B k`. -/
@[simp]
theorem saturationSeq_succ {V : Type*} (G : SimpleGraph V) (A B : Set V) (k : ℕ) :
    saturationSeq G A B (k + 1) =
      (preSaturation G (saturationSeq G A B k).1 (saturationSeq G A B k).2,
        preSaturation G (saturationSeq G A B k).2 (saturationSeq G A B k).1) := by
  rw [saturationSeq_def, Function.iterate_succ_apply']
  rfl

/-- Swapping `A` and `B` swaps the two components of `saturationSeq`. -/
theorem saturationSeq_swap {V : Type*} (G : SimpleGraph V) (A B : Set V) (k : ℕ) :
    saturationSeq G B A k = ((saturationSeq G A B k).2, (saturationSeq G A B k).1) := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Stepwise inclusion in the first component of `saturationSeq`. -/
theorem saturationSeq_step_mono_left {V : Type*} (G : SimpleGraph V) (A B : Set V) (k : ℕ) :
    (saturationSeq G A B k).1 ⊆ (saturationSeq G A B (k + 1)).1 := by
  rw [saturationSeq_succ]
  exact subset_preSaturation G _ _

/-- Stepwise inclusion in the second component of `saturationSeq`. -/
theorem saturationSeq_step_mono_right {V : Type*} (G : SimpleGraph V) (A B : Set V) (k : ℕ) :
    (saturationSeq G A B k).2 ⊆ (saturationSeq G A B (k + 1)).2 := by
  rw [saturationSeq_succ]
  exact subset_preSaturation G _ _

/-- Monotonicity of `saturationSeq` in both components. -/
theorem saturationSeq_mono {V : Type*} (G : SimpleGraph V) (A B : Set V) {i j : ℕ}
    (hij : i ≤ j) :
    (saturationSeq G A B i).1 ⊆ (saturationSeq G A B j).1 ∧
      (saturationSeq G A B i).2 ⊆ (saturationSeq G A B j).2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d with
  | zero => exact ⟨Set.Subset.rfl, Set.Subset.rfl⟩
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact ⟨ih.1.trans (saturationSeq_step_mono_left G A B (i + d)),
      ih.2.trans (saturationSeq_step_mono_right G A B (i + d))⟩

/-- `A` and `B` are contained in the corresponding components of `saturationSeq G A B k`. -/
theorem subset_saturationSeq {V : Type*} (G : SimpleGraph V) (A B : Set V) (k : ℕ) :
    A ⊆ (saturationSeq G A B k).1 ∧ B ⊆ (saturationSeq G A B k).2 := by
  simpa using saturationSeq_mono G A B (Nat.zero_le k)

/-- Every successor step `(saturationSeq G A B (k + 1)).1` and `.2` is monophonically convex. -/
theorem isMonophonicConvex_saturationSeq_succ {V : Type*} (G : SimpleGraph V) (A B : Set V)
    (k : ℕ) :
    G.IsMonophonicConvex (saturationSeq G A B (k + 1)).1 ∧
      G.IsMonophonicConvex (saturationSeq G A B (k + 1)).2 := by
  rw [saturationSeq_succ]
  exact ⟨isMonophonicConvex_preSaturation G _ _, isMonophonicConvex_preSaturation G _ _⟩

/-- The *saturation* `saturation G A B` (`S(A, B)`) of `A` with respect to `B` in `G`
(`content.tex` line 342): the union
`⋃ i : ℕ, preSaturation G (saturationSeq G A B i).1 (saturationSeq G A B i).2`. -/
def saturation {V : Type*} (G : SimpleGraph V) (A B : Set V) : Set V :=
  ⋃ i : ℕ, preSaturation G (saturationSeq G A B i).1 (saturationSeq G A B i).2

/-- Definitional equality for `saturation`. -/
lemma saturation_def {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    saturation G A B =
      ⋃ i : ℕ, preSaturation G (saturationSeq G A B i).1 (saturationSeq G A B i).2 := by
  rfl

/-- Membership characterization for `saturation`. -/
theorem mem_saturation_iff {V : Type*} {G : SimpleGraph V} {A B : Set V} {v : V} :
    v ∈ saturation G A B ↔
      ∃ i : ℕ, v ∈ preSaturation G (saturationSeq G A B i).1 (saturationSeq G A B i).2 := by
  rw [saturation_def, Set.mem_iUnion]

/-- `saturation G A B` equals `⋃ i : ℕ, (saturationSeq G A B i).1`. -/
theorem saturation_eq_iUnion_seq {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    saturation G A B = ⋃ i : ℕ, (saturationSeq G A B i).1 := by
  ext v
  rw [mem_saturation_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i + 1, ?_⟩
    rw [saturationSeq_succ]
    exact hi
  · rintro ⟨i, hi⟩
    exact ⟨i, subset_preSaturation G _ _ hi⟩

/-- `A` is contained in `saturation G A B`. -/
theorem subset_saturation {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    A ⊆ saturation G A B := by
  rw [saturation_eq_iUnion_seq]
  exact Set.subset_iUnion_of_subset 0 (by simp)

/-- Every iterate `(saturationSeq G A B i).1` is contained in `saturation G A B`. -/
theorem saturationSeq_fst_subset_saturation {V : Type*} (G : SimpleGraph V) (A B : Set V)
    (i : ℕ) : (saturationSeq G A B i).1 ⊆ saturation G A B := by
  rw [saturation_eq_iUnion_seq]
  exact Set.subset_iUnion (fun k ↦ (saturationSeq G A B k).1) i

/-- Every iterate `(saturationSeq G A B i).2` is contained in `saturation G B A`. -/
theorem saturationSeq_snd_subset_saturation_swap {V : Type*} (G : SimpleGraph V) (A B : Set V)
    (i : ℕ) : (saturationSeq G A B i).2 ⊆ saturation G B A := by
  have h := saturationSeq_fst_subset_saturation G B A i
  rwa [saturationSeq_swap] at h

/-- `saturation G A B` is monophonically convex in `G`. -/
theorem isMonophonicConvex_saturation {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    G.IsMonophonicConvex (saturation G A B) := by
  rw [← G.mem_monophonicConvexity_iff]
  let f : ℕ → Set V := fun i ↦ preSaturation G (saturationSeq G A B i).1 (saturationSeq G A B i).2
  have hsat : saturation G A B = ⋃₀ Set.range f := by
    rw [saturation_def, Set.sUnion_range]
  rw [hsat]
  refine (G.isConvexityFamily_monophonicConvexity).sUnion_chain_mem
    ⟨f 0, 0, rfl⟩ ?_ ?_
  · rintro _ ⟨i, rfl⟩
    rw [G.mem_monophonicConvexity_iff]
    exact isMonophonicConvex_preSaturation G _ _
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    have hf : ∀ k : ℕ, f k = (saturationSeq G A B (k + 1)).1 := fun k ↦ by
      simp [f, saturationSeq_succ]
    rw [hf i, hf j]
    rcases le_total i j with hij | hji
    · exact Or.inl (saturationSeq_mono G A B (Nat.add_le_add_right hij 1)).1
    · exact Or.inr (saturationSeq_mono G A B (Nat.add_le_add_right hji 1)).1

/-- Two sets `A` and `B` are *saturated* with respect to `G` if `saturation G A B = A` and
`saturation G B A = B` (`content.tex` line 346). -/
def IsSaturated {V : Type*} (G : SimpleGraph V) (A B : Set V) : Prop :=
  saturation G A B = A ∧ saturation G B A = B

/-- Definitional equality for `IsSaturated`. -/
lemma isSaturated_def {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    IsSaturated G A B = (saturation G A B = A ∧ saturation G B A = B) := by
  rfl

/-- Characterization of `IsSaturated`. -/
@[simp]
theorem isSaturated_iff {V : Type*} {G : SimpleGraph V} {A B : Set V} :
    IsSaturated G A B ↔ saturation G A B = A ∧ saturation G B A = B := by
  rfl

private lemma saturationSeq_eq_self_of_preSaturation_eq {V : Type*} (G : SimpleGraph V)
    {A B : Set V} (hA : preSaturation G A B = A) (hB : preSaturation G B A = B) (k : ℕ) :
    saturationSeq G A B k = (A, B) := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih, hA, hB]

/-- `IsSaturated G A B` is equivalent to being a fixed point of `preSaturation`:
`preSaturation G A B = A ∧ preSaturation G B A = B`. -/
theorem isSaturated_iff_preSaturation_eq {V : Type*} {G : SimpleGraph V} {A B : Set V} :
    IsSaturated G A B ↔ preSaturation G A B = A ∧ preSaturation G B A = B := by
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨Set.Subset.antisymm ?_ (subset_preSaturation G A B),
      Set.Subset.antisymm ?_ (subset_preSaturation G B A)⟩
    · calc
        preSaturation G A B = (saturationSeq G A B 1).1 := by simp
        _ ⊆ saturation G A B := saturationSeq_fst_subset_saturation G A B 1
        _ = A := hA
    · calc
        preSaturation G B A = (saturationSeq G B A 1).1 := by simp
        _ ⊆ saturation G B A := saturationSeq_fst_subset_saturation G B A 1
        _ = B := hB
  · rintro ⟨hA, hB⟩
    refine ⟨Set.Subset.antisymm ?_ (subset_saturation G A B),
      Set.Subset.antisymm ?_ (subset_saturation G B A)⟩
    · rw [saturation_def]
      refine Set.iUnion_subset fun i ↦ ?_
      rw [saturationSeq_eq_self_of_preSaturation_eq G hA hB i, hA]
    · rw [saturation_def]
      refine Set.iUnion_subset fun i ↦ ?_
      rw [saturationSeq_eq_self_of_preSaturation_eq G hB hA i, hB]

/-- Symmetry of `IsSaturated`. -/
theorem IsSaturated.symm {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (h : IsSaturated G A B) : IsSaturated G B A :=
  ⟨h.2, h.1⟩

/-- Commutativity of `IsSaturated`. -/
theorem isSaturated_comm {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    IsSaturated G A B ↔ IsSaturated G B A :=
  ⟨IsSaturated.symm, IsSaturated.symm⟩

/-- The left set of a saturated pair is monophonically convex. -/
theorem IsSaturated.isMonophonicConvex_left {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (h : IsSaturated G A B) : G.IsMonophonicConvex A := by
  rw [← h.1]
  exact isMonophonicConvex_saturation G A B

/-- The right set of a saturated pair is monophonically convex. -/
theorem IsSaturated.isMonophonicConvex_right {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (h : IsSaturated G A B) : G.IsMonophonicConvex B :=
  h.symm.isMonophonicConvex_left

/-- For a saturated pair `(A, B)`, `G.monophonicShadow A B ⊆ A`. -/
theorem IsSaturated.monophonicShadow_subset_left {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (h : IsSaturated G A B) : G.monophonicShadow A B ⊆ A := by
  have hpre := (isSaturated_iff_preSaturation_eq.mp h).1
  exact (monophonicShadow_subset_preSaturation G A B).trans hpre.le

/-- For a saturated pair `(A, B)`, `G.monophonicShadow B A ⊆ B`. -/
theorem IsSaturated.monophonicShadow_subset_right {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (h : IsSaturated G A B) : G.monophonicShadow B A ⊆ B :=
  h.symm.monophonicShadow_subset_left

/-- For a saturated pair `(A, B)`, the union over `X ∈ mfs G A B` of
`⋂ x ∈ X, G.monophonicHull (insert x A)` is contained in `A`. -/
theorem IsSaturated.biUnion_mfs_subset {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (h : IsSaturated G A B) :
    (⋃ X ∈ mfs G A B, ⋂ x ∈ X, G.monophonicHull (insert x A)) ⊆ A := by
  have hpre := (isSaturated_iff_preSaturation_eq.mp h).1
  have h1 : (⋃ X ∈ mfs G A B, ⋂ x ∈ X, G.monophonicHull (insert x A)) ⊆ preSaturation G A B :=
    Set.iUnion₂_subset fun X hX ↦ biInter_mfs_subset_preSaturation G A B hX
  exact h1.trans hpre.le

/-- For a saturated pair `(A, B)` and each `X ∈ mfs G A B`,
`⋂ x ∈ X, G.monophonicHull (insert x A)` is contained in `A`. -/
theorem IsSaturated.biInter_mfs_subset_left {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (h : IsSaturated G A B) {X : Set V} (hX : X ∈ mfs G A B) :
    (⋂ x ∈ X, G.monophonicHull (insert x A)) ⊆ A :=
  (Set.subset_biUnion_of_mem (u := fun Y ↦ ⋂ x ∈ Y, G.monophonicHull (insert x A)) hX).trans
    h.biUnion_mfs_subset

/-- For a saturated pair `(A, B)` and each `X ∈ mfs G B A`,
`⋂ x ∈ X, G.monophonicHull (insert x B)` is contained in `B`. -/
theorem IsSaturated.biInter_mfs_subset_right {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (h : IsSaturated G A B) {X : Set V} (hX : X ∈ mfs G B A) :
    (⋂ x ∈ X, G.monophonicHull (insert x B)) ⊆ B :=
  h.symm.biInter_mfs_subset_left hX

private lemma preSaturation_empty_left {V : Type*} (G : SimpleGraph V) (B : Set V) :
    preSaturation G ∅ B = ∅ := by
  have hsh : G.monophonicShadow ∅ B = ∅ := by
    ext v
    simp
  have hmfs : mfs G ∅ B = ∅ := by
    ext X
    simp only [mem_mfs_iff, isForbidden_iff, Set.empty_union, Set.inter_empty,
      Set.not_nonempty_empty, false_and, and_false, Set.mem_empty_iff_false]
  rw [preSaturation_def, hsh, hmfs]
  simp [G.monophonicHull_empty]

private lemma preSaturation_empty_right {V : Type*} (G : SimpleGraph V) (A : Set V) :
    preSaturation G A ∅ = G.monophonicHull A := by
  have hsh : G.monophonicShadow A ∅ = A := by
    ext v
    rw [SimpleGraph.mem_monophonicShadow_iff]
    have hins : insert v (∅ : Set V) = {v} := by simp
    rw [hins, G.monophonicHull_eq_self (G.isMonophonicConvex_singleton v)]
    simp
  have hmfs : mfs G A ∅ = ∅ := by
    ext X
    simp only [mem_mfs_iff, isForbidden_iff, Set.union_empty, Set.inter_empty,
      Set.not_nonempty_empty, and_false, false_and, Set.mem_empty_iff_false]
  rw [preSaturation_def, hsh, hmfs]
  simp

private lemma saturationSeq_eq_of_step_eq {V : Type*} (G : SimpleGraph V) (A B : Set V)
    {k : ℕ} (hk : saturationSeq G A B (k + 1) = saturationSeq G A B k) (m : ℕ) :
    saturationSeq G A B (k + m) = saturationSeq G A B k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc]
    have hstep : saturationSeq G A B (k + m + 1) = preSatPair G (saturationSeq G A B (k + m)) :=
      Function.iterate_succ_apply' (preSatPair G) (k + m) (A, B)
    have hstepk : saturationSeq G A B (k + 1) = preSatPair G (saturationSeq G A B k) :=
      Function.iterate_succ_apply' (preSatPair G) k (A, B)
    rw [hstep, ih, ← hstepk]
    exact hk

private lemma saturationSeq_step_eq_of_ge {V : Type*} (G : SimpleGraph V) (A B : Set V)
    {k m : ℕ} (hk : saturationSeq G A B (k + 1) = saturationSeq G A B k) (hkm : k ≤ m) :
    saturationSeq G A B (m + 1) = saturationSeq G A B m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  have h1 := saturationSeq_eq_of_step_eq G A B hk (d + 1)
  have h2 := saturationSeq_eq_of_step_eq G A B hk d
  rw [← Nat.add_assoc] at h1
  exact h1.trans h2.symm

private lemma saturationSeq_univ_fixed {V : Type*} (G : SimpleGraph V) (A B : Set V)
    {k : ℕ} (hk : ((saturationSeq G A B k).1 ∩ (saturationSeq G A B k).2).Nonempty) :
    saturationSeq G A B (k + 1) = (Set.univ, Set.univ) ∧
      saturationSeq G A B (k + 2) = saturationSeq G A B (k + 1) := by
  have h1 : saturationSeq G A B (k + 1) = (Set.univ, Set.univ) := by
    rw [saturationSeq_succ]
    refine Prod.ext (preSaturation_eq_univ_of_not_disjoint G hk) ?_
    rw [Set.inter_comm] at hk
    exact preSaturation_eq_univ_of_not_disjoint G hk
  refine ⟨h1, ?_⟩
  rw [saturationSeq_succ, h1]
  dsimp only
  have huniv : preSaturation G (Set.univ : Set V) Set.univ = Set.univ :=
    Set.Subset.antisymm (Set.subset_univ _) (subset_preSaturation G Set.univ Set.univ)
  exact Prod.ext huniv huniv

private lemma saturationSeq_card_step_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    {A B : Set V} (hA : A.Nonempty) (hB : B.Nonempty) (hdisj : Disjoint A B) :
    ∃ i ≤ Fintype.card V - 2,
      saturationSeq G A B (i + 1) = saturationSeq G A B i ∨
        ¬ Disjoint (saturationSeq G A B (i + 1)).1 (saturationSeq G A B (i + 1)).2 := by
  classical
  let s : ℕ → Finset V := fun i ↦
    Finset.univ.filter fun v ↦ v ∈ (saturationSeq G A B i).1 ∪ (saturationSeq G A B i).2
  have hs0 : 2 ≤ (s 0).card := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    have hab : a ≠ b := fun h ↦ Set.disjoint_left.mp hdisj ha (h ▸ hb)
    have hsub : ({a, b} : Finset V) ⊆ s 0 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [s, Finset.mem_filter, Finset.mem_univ, saturationSeq_zero, Set.mem_union,
        true_and]
      rcases hx with rfl | rfl
      · exact Or.inl ha
      · exact Or.inr hb
    calc
      2 = ({a, b} : Finset V).card := (Finset.card_pair hab).symm
      _ ≤ (s 0).card := Finset.card_le_card hsub
  by_contra! hall
  have hgrow : ∀ k ≤ Fintype.card V - 1, 2 + k ≤ (s k).card := by
    intro k hk
    induction k with
    | zero => simpa using hs0
    | succ k ih =>
      have hk1 : k ≤ Fintype.card V - 2 := by omega
      have hne := (hall k hk1).1
      have hd := (hall k hk1).2
      have ihk := ih (by omega)
      have hsub : s k ⊆ s (k + 1) := by
        intro v hv
        simp only [s, Finset.mem_filter, Finset.mem_univ, Set.mem_union, true_and] at hv ⊢
        rcases hv with hv1 | hv2
        · exact Or.inl (saturationSeq_step_mono_left G A B k hv1)
        · exact Or.inr (saturationSeq_step_mono_right G A B k hv2)
      have hssub : s k ⊂ s (k + 1) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hsub, fun heq ↦ hne ?_⟩
        have hU : (saturationSeq G A B (k + 1)).1 ∪ (saturationSeq G A B (k + 1)).2 =
            (saturationSeq G A B k).1 ∪ (saturationSeq G A B k).2 := by
          ext v
          have := Finset.ext_iff.mp heq v
          simpa [s] using this.symm
        have hfst : (saturationSeq G A B (k + 1)).1 = (saturationSeq G A B k).1 := by
          refine Set.Subset.antisymm (fun v hv ↦ ?_) (saturationSeq_step_mono_left G A B k)
          have hmem : v ∈ (saturationSeq G A B k).1 ∪ (saturationSeq G A B k).2 :=
            hU ▸ Or.inl hv
          rcases hmem with hv1 | hv2
          · exact hv1
          · exact False.elim (Set.disjoint_left.mp hd hv
              (saturationSeq_step_mono_right G A B k hv2))
        have hsnd : (saturationSeq G A B (k + 1)).2 = (saturationSeq G A B k).2 := by
          refine Set.Subset.antisymm (fun v hv ↦ ?_) (saturationSeq_step_mono_right G A B k)
          have hmem : v ∈ (saturationSeq G A B k).1 ∪ (saturationSeq G A B k).2 :=
            hU ▸ Or.inr hv
          rcases hmem with hv1 | hv2
          · exact False.elim (Set.disjoint_left.mp hd
              (saturationSeq_step_mono_left G A B k hv1) hv)
          · exact hv2
        exact Prod.ext hfst hsnd
      have hlt : (s k).card < (s (k + 1)).card := Finset.card_lt_card hssub
      omega
  have h2le : 2 ≤ Fintype.card V := by
    calc
      2 ≤ (s 0).card := hs0
      _ ≤ Fintype.card V := Finset.card_le_univ _
  have hbig := hgrow (Fintype.card V - 1) (le_refl _)
  have hle : (s (Fintype.card V - 1)).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

private lemma saturationSeq_succ_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    (A B : Set V) :
    saturationSeq G A B (Fintype.card V + 1) = saturationSeq G A B (Fintype.card V) := by
  by_cases hV0 : IsEmpty V
  · rw [saturationSeq_succ]
    refine Prod.ext ?_ ?_ <;> ext x <;> exact (IsEmpty.false x).elim
  rw [not_isEmpty_iff] at hV0
  have hcard1 : 1 ≤ Fintype.card V := Fintype.card_pos
  by_cases hAe : A = ∅
  · subst hAe
    have h1 : saturationSeq G ∅ B 1 = (∅, G.monophonicHull B) := by
      simp [preSaturation_empty_left, preSaturation_empty_right]
    have h2 : saturationSeq G ∅ B 2 = saturationSeq G ∅ B 1 := by
      rw [saturationSeq_succ, h1]
      dsimp only
      rw [preSaturation_empty_left, preSaturation_empty_right, G.monophonicHull_idem]
    exact saturationSeq_step_eq_of_ge G ∅ B h2 hcard1
  by_cases hBe : B = ∅
  · subst hBe
    have h1 : saturationSeq G A ∅ 1 = (G.monophonicHull A, ∅) := by
      simp [preSaturation_empty_left, preSaturation_empty_right]
    have h2 : saturationSeq G A ∅ 2 = saturationSeq G A ∅ 1 := by
      rw [saturationSeq_succ, h1]
      dsimp only
      rw [preSaturation_empty_left, preSaturation_empty_right, G.monophonicHull_idem]
    exact saturationSeq_step_eq_of_ge G A ∅ h2 hcard1
  have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hAe
  have hBne : B.Nonempty := Set.nonempty_iff_ne_empty.mpr hBe
  by_cases hdisj : Disjoint A B
  · obtain ⟨i, hi, hstep | hnd⟩ := saturationSeq_card_step_bound G hAne hBne hdisj
    · exact saturationSeq_step_eq_of_ge G A B hstep (by omega)
    · rw [Set.not_disjoint_iff_nonempty_inter] at hnd
      have hfix := (saturationSeq_univ_fixed G A B hnd).2
      have h2le : 2 ≤ Fintype.card V := by
        obtain ⟨a, ha⟩ := hAne
        obtain ⟨b, hb⟩ := hBne
        have hab : a ≠ b := fun h ↦ Set.disjoint_left.mp hdisj ha (h ▸ hb)
        exact Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
      exact saturationSeq_step_eq_of_ge G A B hfix (by omega)
  · rw [Set.not_disjoint_iff_nonempty_inter] at hdisj
    have hfix := (saturationSeq_univ_fixed G A B (k := 0) (by simpa using hdisj)).2
    exact saturationSeq_step_eq_of_ge G A B hfix hcard1

/-- On a finite vertex type `V`, `saturationSeq G A B` stabilizes in at most `Fintype.card V`
steps (`content.tex` line 347). -/
theorem saturationSeq_stabilizes_card {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Set V) :
    saturation G A B = (saturationSeq G A B (Fintype.card V)).1 ∧
      saturation G B A = (saturationSeq G A B (Fintype.card V)).2 := by
  have hstab : ∀ i : ℕ, (saturationSeq G A B i).1 ⊆ (saturationSeq G A B (Fintype.card V)).1 ∧
      (saturationSeq G A B i).2 ⊆ (saturationSeq G A B (Fintype.card V)).2 := by
    intro i
    rcases le_total i (Fintype.card V) with hle | hge
    · exact saturationSeq_mono G A B hle
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [saturationSeq_eq_of_step_eq G A B (saturationSeq_succ_card G A B) d]
      exact ⟨Set.Subset.rfl, Set.Subset.rfl⟩
  refine ⟨Set.Subset.antisymm ?_ (saturationSeq_fst_subset_saturation G A B (Fintype.card V)),
    Set.Subset.antisymm ?_ (saturationSeq_snd_subset_saturation_swap G A B (Fintype.card V))⟩
  · rw [saturation_eq_iUnion_seq]
    exact Set.iUnion_subset fun i ↦ (hstab i).1
  · rw [saturation_eq_iUnion_seq]
    exact Set.iUnion_subset fun i ↦ by rw [saturationSeq_swap]; exact (hstab i).2

/-- On any finite graph, `(saturation G A B, saturation G B A)` is saturated
(`content.tex` line 346–347). -/
theorem isSaturated_saturation {V : Type*} [Finite V] (G : SimpleGraph V) (A B : Set V) :
    IsSaturated G (saturation G A B) (saturation G B A) := by
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨hL, hR⟩ := saturationSeq_stabilizes_card G A B
  have hstep := saturationSeq_succ_card G A B
  rw [saturationSeq_succ] at hstep
  have hpre1 : preSaturation G (saturation G A B) (saturation G B A) = saturation G A B := by
    rw [hL, hR]
    exact congrArg Prod.fst hstep
  have hpre2 : preSaturation G (saturation G B A) (saturation G A B) = saturation G B A := by
    rw [hL, hR]
    exact congrArg Prod.snd hstep
  exact isSaturated_iff_preSaturation_eq.mpr ⟨hpre1, hpre2⟩

/-- **Saturation invariance** (`content.tex`): `A` and `B` are
monophonic half-space separable in `G` if and only if `saturation G A B` and `saturation G B A`
are monophonic half-space separable in `G`. Proved in full generality without requiring
`[Finite V]`, `G.Connected`, `IsLinked G A B`, or convexity of `A` and `B`. -/
theorem lem_saturation {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    G.AreMonophonicHalfSpaceSeparable A B ↔
      G.AreMonophonicHalfSpaceSeparable (saturation G A B) (saturation G B A) := by
  constructor
  · intro hsep
    rw [SimpleGraph.areMonophonicHalfSpaceSeparable_iff] at hsep ⊢
    obtain ⟨H, hH1, hH2, hAH, hBH⟩ := hsep
    have hH : G.IsMonophonicHalfSpace H :=
      (SimpleGraph.isMonophonicHalfSpace_iff G).mpr ⟨hH1, hH2⟩
    have hseq : ∀ i : ℕ,
        (saturationSeq G A B i).1 ⊆ H ∧ (saturationSeq G A B i).2 ⊆ Hᶜ := by
      intro i
      induction i with
      | zero => exact ⟨hAH, hBH⟩
      | succ i ih =>
        rw [saturationSeq_succ]
        refine ⟨preSaturation_subset_of_halfSpace hH ih.1 ih.2,
          preSaturation_subset_of_halfSpace hH.compl ih.2 ?_⟩
        simpa only [compl_compl] using ih.1
    refine ⟨H, hH1, hH2, ?_, ?_⟩
    · rw [saturation_eq_iUnion_seq]
      exact Set.iUnion_subset fun i ↦ (hseq i).1
    · rw [saturation_eq_iUnion_seq]
      exact Set.iUnion_subset fun i ↦ by rw [saturationSeq_swap]; exact (hseq i).2
  · intro hsep
    exact hsep.mono (subset_saturation G A B) (subset_saturation G B A)

/-- Remark (`content.tex` lines 355–358): if `A_i` and `B_i` intersect at some step `i`, then
`saturation G A B = Set.univ`, `saturation G B A = Set.univ`, and `A` and `B` are not monophonic
half-space separable in `G`. -/
theorem saturation_eq_univ_of_seq_not_disjoint {V : Type*} (G : SimpleGraph V) {A B : Set V}
    {i : ℕ} (h : ((saturationSeq G A B i).1 ∩ (saturationSeq G A B i).2).Nonempty) :
    saturation G A B = Set.univ ∧
      saturation G B A = Set.univ ∧
      ¬ G.AreMonophonicHalfSpaceSeparable A B := by
  have h1 : saturation G A B = Set.univ := by
    refine Set.Subset.antisymm (Set.subset_univ _) ?_
    rw [← preSaturation_eq_univ_of_not_disjoint G h]
    have hsub := saturationSeq_fst_subset_saturation G A B (i + 1)
    rw [saturationSeq_succ] at hsub
    exact hsub
  have h2 : saturation G B A = Set.univ := by
    refine Set.Subset.antisymm (Set.subset_univ _) ?_
    rw [Set.inter_comm] at h
    rw [← preSaturation_eq_univ_of_not_disjoint G h]
    have hsub := saturationSeq_snd_subset_saturation_swap G A B (i + 1)
    rw [saturationSeq_succ] at hsub
    exact hsub
  refine ⟨h1, h2, fun hsep ↦ ?_⟩
  have hsat := (lem_saturation G A B).mp hsep
  rw [h1, h2] at hsat
  obtain ⟨v, -, -⟩ := h
  exact Set.disjoint_left.mp hsat.disjoint (Set.mem_univ v) (Set.mem_univ v)

end Saturation

/-! ### 5. Non-Vacuity and Concrete `Fin` Saturation Witnesses -/

section SaturationWitnesses

/-- The 5-vertex join graph $K_2 + \overline{K_3}$ on `Fin 5` (`0 ~ 1`, `{0, 1} × {2, 3, 4}`,
mirroring `content.tex` Figure 5 right). -/
def k2JoinIndepThree : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun i j : Fin 5 ↦ i.1 < 2 ∨ j.1 < 2

/-- Definitional equality for `k2JoinIndepThree`. -/
lemma k2JoinIndepThree_def :
    k2JoinIndepThree = SimpleGraph.fromRel fun i j : Fin 5 ↦ i.1 < 2 ∨ j.1 < 2 := by
  rfl

/-- Adjacency characterization for `k2JoinIndepThree`. -/
@[simp]
theorem k2JoinIndepThree_adj_iff (i j : Fin 5) :
    k2JoinIndepThree.Adj i j ↔ i ≠ j ∧ (i.1 < 2 ∨ j.1 < 2) := by
  rw [k2JoinIndepThree_def, SimpleGraph.fromRel_adj]
  omega

private lemma k2JoinIndepThree_isClique_insert_singleton {u a : Fin 5} (ha : a.1 < 2)
    (hua : u ≠ a) : k2JoinIndepThree.IsClique (insert u ({a} : Set (Fin 5))) := by
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact False.elim (hxy (hx.trans hy.symm))
  · rw [hx, hy]
    exact (k2JoinIndepThree_adj_iff u a).mpr ⟨hua, Or.inr ha⟩
  · rw [hx, hy]
    exact (k2JoinIndepThree_adj_iff a u).mpr ⟨Ne.symm hua, Or.inl ha⟩
  · exact False.elim (hxy (hx.trans hy.symm))

private lemma preSaturation_k2JoinIndepThree_singleton {a b : Fin 5} (ha : a.1 < 2)
    (hb : b.1 < 2) (hab : a ≠ b) :
    preSaturation k2JoinIndepThree ({a} : Set (Fin 5)) {b} = {a} := by
  refine Set.Subset.antisymm ?_ (subset_preSaturation k2JoinIndepThree {a} {b})
  refine k2JoinIndepThree.monophonicHull_min (Set.union_subset ?_ ?_)
    (k2JoinIndepThree.isMonophonicConvex_singleton a)
  · intro v hv
    rw [SimpleGraph.mem_monophonicShadow_iff] at hv
    obtain ⟨w, hw, hwa⟩ := hv
    rw [Set.mem_singleton_iff] at hwa
    rw [hwa] at hw
    by_cases hvb : v = b
    · rw [hvb] at hw
      have hins : insert b ({b} : Set (Fin 5)) = {b} := by simp
      rw [hins, k2JoinIndepThree.monophonicHull_eq_self
        (k2JoinIndepThree.isMonophonicConvex_singleton b), Set.mem_singleton_iff] at hw
      exact False.elim (hab hw)
    · have hcli := k2JoinIndepThree_isClique_insert_singleton hb hvb
      rw [k2JoinIndepThree.monophonicHull_eq_self hcli.isMonophonicConvex] at hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | hab'
      · exact Set.mem_singleton a
      · exact False.elim (hab hab')
  · refine Set.iUnion₂_subset fun X hX ↦ ?_
    obtain ⟨u, huX, v, hvX, huv⟩ := hX.1.exists_pair_subset
    have hua : u ≠ a := fun h ↦ hX.1.1 huX (Or.inl (h ▸ Set.mem_singleton a))
    have hva : v ≠ a := fun h ↦ hX.1.1 hvX (Or.inl (h ▸ Set.mem_singleton a))
    have hcli_u := k2JoinIndepThree_isClique_insert_singleton ha hua
    have hcli_v := k2JoinIndepThree_isClique_insert_singleton ha hva
    intro z hz
    simp only [Set.mem_iInter] at hz
    have hzu := hz u huX
    have hzv := hz v hvX
    rw [k2JoinIndepThree.monophonicHull_eq_self hcli_u.isMonophonicConvex] at hzu
    rw [k2JoinIndepThree.monophonicHull_eq_self hcli_v.isMonophonicConvex] at hzv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzu hzv
    rcases hzu with hzu | hza
    · rcases hzv with hzv | hza
      · exact False.elim (huv (hzu.symm.trans hzv))
      · exact hza
    · exact hza

/-- Non-sufficiency witness on $K_2 + \overline{K_3}$ (`content.tex` Figure 5 right): `{0}` and
`{1}` are disjoint, linked, monophonically convex, and saturated in `k2JoinIndepThree`, yet not
monophonic half-space separable. -/
theorem k2JoinIndepThree_saturated_not_separable :
    Disjoint ({0} : Set (Fin 5)) {1} ∧
      IsLinked k2JoinIndepThree ({0} : Set (Fin 5)) {1} ∧
      k2JoinIndepThree.IsMonophonicConvex ({0} : Set (Fin 5)) ∧
      k2JoinIndepThree.IsMonophonicConvex ({1} : Set (Fin 5)) ∧
      IsSaturated k2JoinIndepThree ({0} : Set (Fin 5)) {1} ∧
      ¬ k2JoinIndepThree.AreMonophonicHalfSpaceSeparable ({0} : Set (Fin 5)) {1} := by
  refine ⟨by simp, isLinked_iff.mpr ⟨0, rfl, 1, rfl, by simp⟩,
    k2JoinIndepThree.isMonophonicConvex_singleton 0,
    k2JoinIndepThree.isMonophonicConvex_singleton 1, ?_, ?_⟩
  · refine isSaturated_iff_preSaturation_eq.mpr ⟨?_, ?_⟩
    · exact preSaturation_k2JoinIndepThree_singleton (by decide) (by decide) (by decide)
    · exact preSaturation_k2JoinIndepThree_singleton (by decide) (by decide) (by decide)
  · rw [SimpleGraph.areMonophonicHalfSpaceSeparable_iff]
    rintro ⟨H, hH, hHc, hA, hB⟩
    have h0H : (0 : Fin 5) ∈ H := hA (Set.mem_singleton 0)
    have h1Hc : (1 : Fin 5) ∈ Hᶜ := hB (Set.mem_singleton 1)
    have hind : ∀ {a b m : Fin 5}, 2 ≤ a.1 → 2 ≤ b.1 → a ≠ b → m.1 < 2 →
        m ∈ k2JoinIndepThree.monophonicInterval a b := fun {a b m} ha hb hab hm ↦ by
      have ham : k2JoinIndepThree.Adj a m :=
        (k2JoinIndepThree_adj_iff a m).mpr ⟨by omega, Or.inr hm⟩
      have hmb : k2JoinIndepThree.Adj m b :=
        (k2JoinIndepThree_adj_iff m b).mpr ⟨by omega, Or.inl hm⟩
      have hnab : ¬ k2JoinIndepThree.Adj a b := fun h ↦ by
        have := ((k2JoinIndepThree_adj_iff a b).mp h).2
        omega
      have hp : (SimpleGraph.Walk.cons ham (SimpleGraph.Walk.cons hmb .nil)).IsInducedPath :=
        (SimpleGraph.Walk.isInducedPath_cons_cons_nil_iff ham hmb).mpr ⟨hab, hnab⟩
      exact SimpleGraph.mem_monophonicInterval_iff.mpr ⟨_, hp, by simp⟩
    have hnotH : ∀ {a b : Fin 5}, 2 ≤ a.1 → 2 ≤ b.1 → a ≠ b → ¬ (a ∈ H ∧ b ∈ H) :=
      fun ha hb hab ⟨haH, hbH⟩ ↦ h1Hc (hH haH hbH (hind ha hb hab (by decide)))
    have hnotHc : ∀ {a b : Fin 5}, 2 ≤ a.1 → 2 ≤ b.1 → a ≠ b → ¬ (a ∈ Hᶜ ∧ b ∈ Hᶜ) :=
      fun ha hb hab ⟨haH, hbH⟩ ↦ (hHc haH hbH (hind ha hb hab (by decide))) h0H
    by_cases h2 : (2 : Fin 5) ∈ H <;> by_cases h3 : (3 : Fin 5) ∈ H <;>
      by_cases h4 : (4 : Fin 5) ∈ H
    · exact hnotH (by decide) (by decide) (by decide) ⟨h2, h3⟩
    · exact hnotH (by decide) (by decide) (by decide) ⟨h2, h3⟩
    · exact hnotH (by decide) (by decide) (by decide) ⟨h2, h4⟩
    · exact hnotHc (by decide) (by decide) (by decide) ⟨h3, h4⟩
    · exact hnotH (by decide) (by decide) (by decide) ⟨h3, h4⟩
    · exact hnotHc (by decide) (by decide) (by decide) ⟨h2, h4⟩
    · exact hnotHc (by decide) (by decide) (by decide) ⟨h2, h3⟩
    · exact hnotHc (by decide) (by decide) (by decide) ⟨h2, h3⟩

/-- Strict pre-saturation growth witness on `SimpleGraph.fiveVertexGem` (`Fin 5`): for the
disjoint, linked, monophonically convex sets `A = {1}` and `B = {0}`, shadow-closing forces `2`
into `preSaturation`, so `{1} ⊂ preSaturation SimpleGraph.fiveVertexGem {1} {0}` strictly and
`¬ IsSaturated SimpleGraph.fiveVertexGem {1} {0}`. -/
theorem fiveVertexGem_preSaturation_strict_growth :
    Disjoint ({1} : Set (Fin 5)) {0} ∧
      IsLinked SimpleGraph.fiveVertexGem ({1} : Set (Fin 5)) {0} ∧
      SimpleGraph.fiveVertexGem.IsMonophonicConvex ({1} : Set (Fin 5)) ∧
      SimpleGraph.fiveVertexGem.IsMonophonicConvex ({0} : Set (Fin 5)) ∧
      ({1} : Set (Fin 5)) ⊂ preSaturation SimpleGraph.fiveVertexGem {1} {0} ∧
      ¬ IsSaturated SimpleGraph.fiveVertexGem {1} {0} := by
  have h10 : SimpleGraph.fiveVertexGem.Adj 1 0 := SimpleGraph.fiveVertexGem_adj.mpr (by decide)
  have h21 : SimpleGraph.fiveVertexGem.Adj 2 1 := SimpleGraph.fiveVertexGem_adj.mpr (by decide)
  have hn20 : ¬ SimpleGraph.fiveVertexGem.Adj 2 0 := by
    rw [SimpleGraph.fiveVertexGem_adj]
    decide
  let p : SimpleGraph.fiveVertexGem.Walk 2 0 :=
    SimpleGraph.Walk.cons h21 (SimpleGraph.Walk.cons h10 .nil)
  have hp : p.IsInducedPath :=
    (SimpleGraph.Walk.isInducedPath_cons_cons_nil_iff h21 h10).mpr ⟨by decide, hn20⟩
  have h1hull : (1 : Fin 5) ∈ SimpleGraph.fiveVertexGem.monophonicHull (insert (2 : Fin 5) {0}) :=
    SimpleGraph.fiveVertexGem.monophonicStep_subset_monophonicHull _
      (SimpleGraph.mem_monophonicStep_iff.mpr
        ⟨2, Set.mem_insert 2 {0}, 0, Set.mem_insert_of_mem 2 rfl,
          SimpleGraph.mem_monophonicInterval_iff.mpr ⟨p, hp, by simp [p]⟩⟩)
  have h2pre : (2 : Fin 5) ∈ preSaturation SimpleGraph.fiveVertexGem ({1} : Set (Fin 5)) {0} :=
    monophonicShadow_subset_preSaturation _ _ _
      ((SimpleGraph.mem_monophonicShadow_iff SimpleGraph.fiveVertexGem).mpr ⟨1, h1hull, rfl⟩)
  have hssub : ({1} : Set (Fin 5)) ⊂ preSaturation SimpleGraph.fiveVertexGem {1} {0} :=
    ⟨subset_preSaturation SimpleGraph.fiveVertexGem {1} {0}, fun hsub ↦ by
      have h21eq : (2 : Fin 5) = 1 := Set.mem_singleton_iff.mp (hsub h2pre)
      exact absurd h21eq (by decide)⟩
  refine ⟨by simp, isLinked_iff.mpr ⟨1, rfl, 0, rfl, h10⟩,
    SimpleGraph.fiveVertexGem.isMonophonicConvex_singleton 1,
    SimpleGraph.fiveVertexGem.isMonophonicConvex_singleton 0, hssub, fun hsat ↦ ?_⟩
  have hpre := (isSaturated_iff_preSaturation_eq.mp hsat).1
  have h2mem : (2 : Fin 5) ∈ ({1} : Set (Fin 5)) := hpre ▸ h2pre
  exact absurd (Set.mem_singleton_iff.mp h2mem) (by decide)

end SaturationWitnesses

end Papers.arxiv_2404_17564
