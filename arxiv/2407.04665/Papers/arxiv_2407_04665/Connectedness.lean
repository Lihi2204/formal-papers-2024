module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Lower spaces of
   multiplicative lattices", arXiv:2407.04665v1, https://arxiv.org/abs/2407.04665v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_04665.Defs
public import Mathlib.Topology.Connected.Basic

import Mathlib.Data.Fintype.Order
import Papers.arxiv_2407_04665.SeparationSpectral

/-!
# Strong Disconnectedness, Connectedness, and Density in Lower Spaces

This module formalizes Proposition 0.19, Theorem 0.20, Corollary 0.21, and
Proposition 0.23 of Amartya Goswami, *Lower spaces of multiplicative lattices*
(`arXiv:2407.04665v1`):

- **Strong disconnectedness & Proposition 0.19
  (`MulLattice.IsStronglyDisconnectedBy`,
  `MulLattice.LowerSpace.exists_nontrivial_isIdempotent_of_stronglyDisconnected`)**: if a closed
  subbasis strongly disconnects a space then the space is disconnected; if `L` is a max-bounded
  multiplicative lattice with `jacRadical L = ⊥`, `maximalSet L ⊆ S`, and the closed subbasis
  `subbasicClosedSet S` strongly disconnects `LowerSpace L S`, then `L` possesses a nontrivial
  idempotent element (`x ≠ ⊥`, `x ≠ ⊤`, `x * x = x`).
- **Theorem 0.20 & Corollary 0.21 (`MulLattice.LowerSpace.connectedSpace_of_bot_mem`,
  `MulLattice.LowerSpace.connectedSpace_properSet`)**: if `⊥ ∈ S` then `LowerSpace L S` is
  connected; in particular, `LowerSpace L (properSet L)` is connected whenever `Nontrivial L`.
- **Proposition 0.23 (`MulLattice.LowerSpace.denseRange_primeSet_stronglyIrredSet_iff`,
  `MulLattice.LowerSpace.denseRange_maximalSet_stronglyIrredSet_iff`)**: `primeSet L` is dense in
  `LowerSpace L (stronglyIrredSet L)` if and only if `pRadical L = sRadical L`, and `maximalSet L`
  is dense in `LowerSpace L (stronglyIrredSet L)` if and only if `jacRadical L = sRadical L`
  (correcting the swapped radicals between clauses (1) and (2) in the source statement, with a
  counterexample on `Fin 3`).

## Main declarations

- `MulLattice.IsStronglyDisconnectedBy`,
  `MulLattice.not_connectedSpace_of_isStronglyDisconnectedBy`,
  `MulLattice.isStronglyDisconnectedBy_isClosed_iff_not_connectedSpace`
- `MulLattice.LowerSpace.subbasicClosedSet`,
  `MulLattice.LowerSpace.exists_nontrivial_isIdempotent_of_stronglyDisconnected`,
  `MulLattice.LowerSpace.exists_nontrivial_isIdempotent_of_stronglyDisconnected_of_isCompact_top`,
  `MulLattice.LowerSpace.exists_stronglyDisconnectedBy_subbasicClosedSet`
- `MulLattice.LowerSpace.connectedSpace_of_bot_mem`,
  `MulLattice.LowerSpace.connectedSpace_properSet`
- `MulLattice.LowerSpace.closure_preimage_stronglyIrredSet`,
  `MulLattice.LowerSpace.denseRange_inclusion_stronglyIrredSet_iff`,
  `MulLattice.LowerSpace.denseRange_primeSet_stronglyIrredSet_iff`,
  `MulLattice.LowerSpace.denseRange_maximalSet_stronglyIrredSet_iff`,
  `MulLattice.LowerSpace.not_prop222_swapped_on_fin3`

## Source correspondence

- `arXiv:2407.04665v1`, Section 2:
  - Strong disconnectedness & Proposition 0.19: `IsStronglyDisconnectedBy`,
    `exists_nontrivial_isIdempotent_of_stronglyDisconnected`,
    `exists_stronglyDisconnectedBy_subbasicClosedSet`
  - Theorem 0.20 & Corollary 0.21: `connectedSpace_of_bot_mem`,
    `connectedSpace_properSet`
  - Proposition 0.23: `denseRange_primeSet_stronglyIrredSet_iff`,
    `denseRange_maximalSet_stronglyIrredSet_iff`, `not_prop222_swapped_on_fin3`
-/

public section

namespace Papers.arxiv_2407_04665

open Set Topology TopologicalSpace

namespace MulLattice

section StrongDisconnectedness

/-- A family `S` of subsets of `X` *strongly disconnects* `X` if there exist two nonempty members
`A, B ∈ S` covering `X` with `A ∩ B = ∅`. -/
@[expose] def IsStronglyDisconnectedBy {X : Type*} (S : Set (Set X)) : Prop :=
  ∃ A ∈ S, ∃ B ∈ S, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = univ ∧ A ∩ B = ∅

theorem isStronglyDisconnectedBy_iff {X : Type*} (S : Set (Set X)) :
    IsStronglyDisconnectedBy S ↔
      ∃ A ∈ S, ∃ B ∈ S, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = univ ∧ A ∩ B = ∅ :=
  Iff.rfl

/-- If a closed subbasis `S` strongly disconnects `X`, then `X` is not connected. -/
theorem not_connectedSpace_of_isStronglyDisconnectedBy {X : Type*} [TopologicalSpace X]
    {S : Set (Set X)} (hS : ∀ A ∈ S, IsClosed A) (hdisc : IsStronglyDisconnectedBy S) :
    ¬ ConnectedSpace X := by
  intro hconn
  obtain ⟨A, hAS, B, hBS, hAne, hBne, hAB, hdisj⟩ := hdisc
  have hBcompl : B = Aᶜ := by
    ext x
    constructor
    · intro hxB hxA
      have : x ∈ A ∩ B := ⟨hxA, hxB⟩
      rw [hdisj] at this
      exact this
    · intro hxA
      have hx : x ∈ A ∪ B := hAB ▸ mem_univ x
      rcases hx with hxA' | hxB
      · exact absurd hxA' hxA
      · exact hxB
  have hclopen : IsClopen A := ⟨hS A hAS, by
    have hBop : IsOpen Bᶜ := (hS B hBS).isOpen_compl
    rw [hBcompl, compl_compl] at hBop
    exact hBop⟩
  rcases isClopen_iff.mp hclopen with rfl | rfl
  · simp at hAne
  · rw [compl_univ] at hBcompl
    rw [hBcompl] at hBne
    simp at hBne

/-- A nonempty topological space is disconnected if and only if the family of all closed subsets
strongly disconnects it. -/
theorem isStronglyDisconnectedBy_isClosed_iff_not_connectedSpace {X : Type*} [TopologicalSpace X]
    [Nonempty X] :
    IsStronglyDisconnectedBy {A : Set X | IsClosed A} ↔ ¬ ConnectedSpace X := by
  refine ⟨not_connectedSpace_of_isStronglyDisconnectedBy fun _ h ↦ h, fun hnot ↦ ?_⟩
  rw [connectedSpace_iff_clopen] at hnot
  push Not at hnot
  obtain ⟨A, hAcl, hAne, hAuniv⟩ := hnot inferInstance
  refine ⟨A, hAcl.1, Aᶜ, hAcl.2.isClosed_compl, hAne,
    nonempty_compl.mpr hAuniv, union_compl_self A, inter_compl_self A⟩

end StrongDisconnectedness

namespace LowerSpace

section IdempotentsAndConnectedness

variable {L : Type*} [CompleteLattice L]

/-- The canonical subbasic closed family `{hull S x | x : L}` of `LowerSpace L S`. -/
@[expose] def subbasicClosedSet (S : Set L) : Set (Set (LowerSpace L S)) :=
  range (hull S)

@[grind =]
theorem mem_subbasicClosedSet_iff {S : Set L} {C : Set (LowerSpace L S)} :
    C ∈ subbasicClosedSet S ↔ ∃ x : L, hull S x = C :=
  Iff.rfl

/-- Proposition 0.19: if `L` is a max-bounded multiplicative lattice with
`jacRadical L = ⊥`, `maximalSet L ⊆ S`, and `subbasicClosedSet S` strongly disconnects
`LowerSpace L S`, then `L` has a nontrivial idempotent element (`x ≠ ⊥`, `x ≠ ⊤`, `x * x = x`). -/
theorem exists_nontrivial_isIdempotent_of_stronglyDisconnected
    [CommMonoid L] [IsQuantale L] [MultiplicativeLattice.IsIntegral L]
    (hmax : IsMaxBounded L) (hjac : jacRadical L = ⊥) {S : Set L}
    (hsub : maximalSet L ⊆ S)
    (hdisc : IsStronglyDisconnectedBy (subbasicClosedSet S)) :
    ∃ x : L, x ≠ ⊥ ∧ x ≠ ⊤ ∧ IsIdempotent L x := by
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hxne, hyne, hunion, hinter⟩ := hdisc
  have hx_ne_top : x ≠ ⊤ := by
    rintro rfl
    obtain ⟨a, ha⟩ := hxne
    obtain ⟨b, hb⟩ := hyne
    have ha_top : WithLower.ofLower a.1 = ⊤ := top_unique (mem_hull_iff.mp ha)
    have ha_y : a ∈ hull S y := by
      rw [mem_hull_iff, ha_top]
      exact le_top
    have : a ∈ hull S ⊤ ∩ hull S y := ⟨ha, ha_y⟩
    rw [hinter] at this
    exact this
  have hy_ne_top : y ≠ ⊤ := by
    rintro rfl
    obtain ⟨a, ha⟩ := hxne
    obtain ⟨b, hb⟩ := hyne
    have hb_top : WithLower.ofLower b.1 = ⊤ := top_unique (mem_hull_iff.mp hb)
    have hb_x : b ∈ hull S x := by
      rw [mem_hull_iff, hb_top]
      exact le_top
    have : b ∈ hull S x ∩ hull S ⊤ := ⟨hb_x, hb⟩
    rw [hinter] at this
    exact this
  have hsup_empty : hull S (x ⊔ y) = ∅ := by
    ext ⟨s, hs⟩
    simp only [mem_hull_iff, sup_le_iff, mem_empty_iff_false, iff_false]
    rintro ⟨hxs, hys⟩
    have : (⟨s, hs⟩ : LowerSpace L S) ∈ hull S x ∩ hull S y := ⟨hxs, hys⟩
    rw [hinter] at this
    exact this
  have hsup_top : x ⊔ y = ⊤ := by
    by_contra hnot
    obtain ⟨m, hmMax, hle⟩ := hmax (x ⊔ y) hnot
    have hm_mem : (⟨WithLower.toLower m, hsub hmMax⟩ : LowerSpace L S) ∈ hull S (x ⊔ y) := hle
    rw [hsup_empty] at hm_mem
    exact hm_mem
  have hx_ne_bot : x ≠ ⊥ := by
    rintro rfl
    rw [bot_sup_eq] at hsup_top
    exact hy_ne_top hsup_top
  have hmul_le_max : ∀ m ∈ maximalSet L, x * y ≤ m := by
    intro m hmMax
    have hm_mem : (⟨WithLower.toLower m, hsub hmMax⟩ : LowerSpace L S) ∈ hull S x ∪ hull S y := by
      rw [hunion]
      exact mem_univ _
    rcases hm_mem with hxm | hym
    · exact (mul_le_inf x y).trans (inf_le_left.trans hxm)
    · exact (mul_le_inf x y).trans (inf_le_right.trans hym)
  have hmul_bot : x * y = ⊥ := by
    apply eq_bot_iff.mpr
    rw [← hjac, jacRadical_def]
    exact le_sInf hmul_le_max
  refine ⟨x, hx_ne_bot, hx_ne_top, ?_⟩
  rw [isIdempotent_iff, ← sup_bot_eq (x * x), ← hmul_bot, ← Quantale.mul_sup_distrib,
    hsup_top, mul_top]

/-- Proposition 0.19 when `⊤` is compact in `L`. -/
theorem exists_nontrivial_isIdempotent_of_stronglyDisconnected_of_isCompact_top
    [CommMonoid L] [IsQuantale L] [MultiplicativeLattice.IsIntegral L]
    (htop : IsCompactElement (⊤ : L)) (hjac : jacRadical L = ⊥) {S : Set L}
    (hsub : maximalSet L ⊆ S)
    (hdisc : IsStronglyDisconnectedBy (subbasicClosedSet S)) :
    ∃ x : L, x ≠ ⊥ ∧ x ≠ ⊤ ∧ IsIdempotent L x :=
  exists_nontrivial_isIdempotent_of_stronglyDisconnected
    (isMaxBounded_of_isCompactElement_top htop) hjac hsub hdisc

/-- Joint-hypothesis non-vacuity witness for Proposition 0.19: on `Set (Fin 2)` with
`S = maximalSet (Set (Fin 2)) = {{0}, {1}}`, `jacRadical = ⊥`, `subbasicClosedSet S` strongly
disconnects `LowerSpace (Set (Fin 2)) S`, and `Set (Fin 2)` has a nontrivial idempotent. -/
theorem exists_stronglyDisconnectedBy_subbasicClosedSet :
    ∃ (L : Type) (_ : CompleteLattice L) (_ : CommMonoid L) (_ : IsQuantale L)
      (_ : MultiplicativeLattice.IsIntegral L) (S : Set L),
      Nontrivial L ∧ IsCompactlyGenerated L ∧ IsCompactElement (⊤ : L) ∧
        IsMaxBounded L ∧ jacRadical L = ⊥ ∧ maximalSet L ⊆ S ∧
        IsStronglyDisconnectedBy (subbasicClosedSet S) ∧
        (∃ x : L, x ≠ ⊥ ∧ x ≠ ⊤ ∧ IsIdempotent L x) := by
  let _ : CommMonoid (Set (Fin 2)) := setCommMonoid (Fin 2)
  have hquant : IsQuantale (Set (Fin 2)) := isQuantale_set (Fin 2)
  have hint : MultiplicativeLattice.IsIntegral (Set (Fin 2)) := isIntegral_set (Fin 2)
  have hnt : Nontrivial (Set (Fin 2)) :=
    ⟨⟨∅, univ, fun h ↦ by
      have : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := h.symm ▸ mem_univ 0
      simp at this⟩⟩
  have htop : IsCompactElement (⊤ : Set (Fin 2)) := by
    rw [isCompactElement_iff_exists_le_sSup_of_le_sSup]
    intro s hs
    refine ⟨s.toFinite.toFinset, fun _ hx ↦ s.toFinite.mem_toFinset.mp (Finset.mem_coe.mp hx), ?_⟩
    rw [Finset.sup_id_eq_sSup, s.toFinite.coe_toFinset]
    exact hs
  have hmax : IsMaxBounded (Set (Fin 2)) := isMaxBounded_of_isCompactElement_top htop
  have hm0 : ({(0 : Fin 2)} : Set (Fin 2)) ∈ maximalSet (Set (Fin 2)) := by
    refine ⟨fun h ↦ by
      have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h.symm ▸ mem_univ 1
      simp at this,
      fun n hmn hnt ↦ subset_antisymm hmn fun a ha ↦ ?_⟩
    fin_cases a
    · exact mem_singleton 0
    · exfalso
      apply hnt
      apply eq_top_iff.mpr
      intro b _
      fin_cases b
      · exact hmn (mem_singleton 0)
      · exact ha
  have hm1 : ({(1 : Fin 2)} : Set (Fin 2)) ∈ maximalSet (Set (Fin 2)) := by
    refine ⟨fun h ↦ by
      have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := h.symm ▸ mem_univ 0
      simp at this,
      fun n hmn hnt ↦ subset_antisymm hmn fun a ha ↦ ?_⟩
    fin_cases a
    · exfalso
      apply hnt
      apply eq_top_iff.mpr
      intro b _
      fin_cases b
      · exact ha
      · exact hmn (mem_singleton 1)
    · exact mem_singleton 1
  have hjac : jacRadical (Set (Fin 2)) = ⊥ := by
    rw [jacRadical_def]
    apply le_antisymm _ bot_le
    intro a ha
    have ha0 : a ∈ ({0} : Set (Fin 2)) := ha {0} hm0
    have ha1 : a ∈ ({1} : Set (Fin 2)) := ha {1} hm1
    fin_cases a
    · exact absurd ha1 (by simp)
    · exact absurd ha0 (by simp)
  let S := maximalSet (Set (Fin 2))
  have hdisc : IsStronglyDisconnectedBy (subbasicClosedSet S) := by
    refine ⟨hull S {0}, ⟨{0}, rfl⟩, hull S {1}, ⟨{1}, rfl⟩, ?_, ?_, ?_, ?_⟩
    · exact ⟨⟨WithLower.toLower {0}, hm0⟩, mem_hull_iff.mpr Subset.rfl⟩
    · exact ⟨⟨WithLower.toLower {1}, hm1⟩, mem_hull_iff.mpr Subset.rfl⟩
    · ext ⟨m, hm⟩
      simp only [mem_union, mem_hull_iff, mem_univ, iff_true]
      by_cases h0 : (0 : Fin 2) ∈ WithLower.ofLower m
      · exact Or.inl (singleton_subset_iff.mpr h0)
      · by_cases h1 : (1 : Fin 2) ∈ WithLower.ofLower m
        · exact Or.inr (singleton_subset_iff.mpr h1)
        · exfalso
          have hm_bot : WithLower.ofLower m = ⊥ := by
            ext b; fin_cases b <;> simp [h0, h1]
          have hm_top : ({0} : Set (Fin 2)) ≠ ⊤ := hm0.1
          have := hm.2 {0} (hm_bot ▸ empty_subset _) hm_top
          exact absurd (this ▸ mem_singleton 0) h0
    · ext ⟨m, hm⟩
      simp only [mem_inter_iff, mem_hull_iff, mem_empty_iff_false, iff_false, not_and]
      intro h0 h1
      apply hm.1
      apply eq_top_iff.mpr
      intro b _
      fin_cases b
      · exact h0 (mem_singleton 0)
      · exact h1 (mem_singleton 1)
  exact ⟨Set (Fin 2), inferInstance, setCommMonoid (Fin 2), hquant, hint, S,
    hnt, inferInstance, htop, hmax, hjac, Subset.rfl, hdisc,
    exists_nontrivial_isIdempotent_of_stronglyDisconnected hmax hjac Subset.rfl hdisc⟩

/-- Theorem 0.20: if `⊥ ∈ S`, then `LowerSpace L S` is connected. -/
theorem connectedSpace_of_bot_mem {S : Set L} (hbot : ⊥ ∈ S) :
    ConnectedSpace (LowerSpace L S) := by
  have hirr : IsIrreducible (univ : Set (LowerSpace L S)) := by
    have heq : (univ : Set (LowerSpace L S)) = hull S ⊥ := by
      ext ⟨s, _⟩
      simp
    rw [heq]
    exact isIrreducible_hull_of_mem hbot
  obtain ⟨x₀, _⟩ := hirr.nonempty
  exact {
    toNonempty := ⟨x₀⟩
    isPreconnected_univ := fun U V hU hV _ hUn hVn ↦ by
      simpa using hirr.isPreirreducible U V hU hV (by simpa using hUn) (by simpa using hVn)
  }

end IdempotentsAndConnectedness

section ProperConnectedness

/-- Corollary 0.21: for any nontrivial complete lattice `L`, `LowerSpace L (properSet L)` is
connected. -/
theorem connectedSpace_properSet (L : Type*) [CompleteLattice L] [Nontrivial L] :
    ConnectedSpace (LowerSpace L (properSet L)) :=
  connectedSpace_of_bot_mem (mem_properSet_iff.mpr bot_ne_top)

end ProperConnectedness

section StronglyIrredDensity

variable {L : Type*} [CompleteLattice L]

private lemma exists_mem_finset_le_of_infPrime {s : L}
    (hs : InfPrime s) {F : Finset (WithLower L)} (hFne : F.Nonempty)
    (hle : F.inf WithLower.ofLower ≤ s) :
    ∃ b ∈ F, WithLower.ofLower b ≤ s := by
  classical
  induction F using Finset.induction_on with
  | empty => simp at hFne
  | insert a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | htne
    · refine ⟨a, Finset.mem_insert_self a ∅, ?_⟩
      simpa using hle
    · rw [Finset.inf_insert] at hle
      rcases hs.inf_le.mp hle with ha | ht
      · exact ⟨a, Finset.mem_insert_self a t, ha⟩
      · obtain ⟨b, hbt, hbs⟩ := ih htne ht
        exact ⟨b, Finset.mem_insert_of_mem hbt, hbs⟩

/-- In `LowerSpace L (stronglyIrredSet L)`, the closure of the preimage of any subset
`A ⊆ stronglyIrredSet L` equals `hull (stronglyIrredSet L) (sInf A)`. -/
theorem closure_preimage_stronglyIrredSet {A : Set L} (hA : A ⊆ stronglyIrredSet L) :
    closure {x : LowerSpace L (stronglyIrredSet L) | WithLower.ofLower x.1 ∈ A} =
      hull (stronglyIrredSet L) (sInf A) := by
  let X := LowerSpace L (stronglyIrredSet L)
  let E : Set X := {x : X | WithLower.ofLower x.1 ∈ A}
  refine Subset.antisymm
    ((isClosed_hull (stronglyIrredSet L) (sInf A)).closure_subset_iff.mpr fun x hxE ↦
      sInf_le (s := A) hxE) ?_
  have hbasis : IsTopologicalBasis (IsLower.lowerBasis (WithLower L)) :=
    IsLower.isTopologicalBasis
  have hbasis' : IsTopologicalBasis
      ((Subtype.val ⁻¹' ·) '' IsLower.lowerBasis (WithLower L)) :=
    isTopologicalBasis_subtype hbasis
      (fun y : WithLower L ↦ WithLower.ofLower y ∈ stronglyIrredSet L)
  obtain ⟨ℬ, hℬsub, hopen_eq⟩ := hbasis'.open_eq_sUnion (isClosed_closure (s := E)).isOpen_compl
  have hcl_eq : closure E = ⋂ B ∈ ℬ, Bᶜ := by
    rw [← compl_compl (closure E), hopen_eq, compl_sUnion, sInter_image]
  rw [hcl_eq]
  refine subset_iInter₂ fun B hB ↦ ?_
  obtain ⟨U, ⟨F, hFfin, rfl⟩, rfl⟩ := hℬsub hB
  let F' : Finset (WithLower L) := hFfin.toFinset
  have hF'eq : (F' : Set (WithLower L)) = F := hFfin.coe_toFinset
  rcases F'.eq_empty_or_nonempty with hF'empty | hF'ne
  · have hFempty : F = ∅ := by rw [← hF'eq, hF'empty, Finset.coe_empty]
    have hunivB : (univ : Set X) ∈ ℬ := by
      simpa [hFempty] using hB
    have hcl_empty : closure E = ∅ := by
      ext x
      simp only [mem_empty_iff_false, iff_false]
      have hx : x ∈ (closure E)ᶜ := hopen_eq ▸ subset_sUnion_of_mem hunivB (mem_univ x)
      exact hx
    have hAempty : A = ∅ := by
      ext a
      refine ⟨fun haA ↦ ?_, False.elim⟩
      have haE : (⟨WithLower.toLower a, hA haA⟩ : X) ∈ E := haA
      have hacl : (⟨WithLower.toLower a, hA haA⟩ : X) ∈ closure E := subset_closure haE
      rw [hcl_empty] at hacl
      exact hacl
    intro z hz
    rw [mem_hull_iff, hAempty, sInf_empty] at hz
    have htop : WithLower.ofLower z.1 = ⊤ := top_unique hz
    exact False.elim (z.2.1 (htop ▸ isMax_top))
  · have hinf_le : F'.inf WithLower.ofLower ≤ sInf A := by
      refine le_sInf fun a haA ↦ ?_
      by_contra hnot
      have hnot_mem : ∀ b ∈ F', ¬ WithLower.ofLower b ≤ a := fun b hbF hba ↦
        hnot ((Finset.inf_le hbF).trans hba)
      have haE : (⟨WithLower.toLower a, hA haA⟩ : X) ∈ E := haA
      have hacl : (⟨WithLower.toLower a, hA haA⟩ : X) ∈ closure E := subset_closure haE
      rw [hcl_eq] at hacl
      have haB : (⟨WithLower.toLower a, hA haA⟩ : X) ∈
          (Subtype.val ⁻¹' (upperClosure F : Set (WithLower L))ᶜ)ᶜ :=
        mem_iInter₂.mp hacl _ hB
      simp only [mem_compl_iff, mem_preimage, SetLike.mem_coe, not_not, mem_upperClosure] at haB
      obtain ⟨b, hbF, hba⟩ := haB
      exact hnot_mem b (hFfin.mem_toFinset.mpr hbF) hba
    intro z hz
    have hzle : F'.inf WithLower.ofLower ≤ WithLower.ofLower z.1 :=
      hinf_le.trans (mem_hull_iff.mp hz)
    obtain ⟨b, hbF, hbz⟩ := exists_mem_finset_le_of_infPrime z.2 hF'ne hzle
    simp only [mem_compl_iff, mem_preimage, SetLike.mem_coe, not_not, mem_upperClosure]
    exact ⟨b, hFfin.mem_toFinset.mp hbF, hbz⟩

/-- A subspace `A ⊆ stronglyIrredSet L` is dense in `LowerSpace L (stronglyIrredSet L)` if and
only if `sInf A = sRadical L`. -/
theorem denseRange_inclusion_stronglyIrredSet_iff {A : Set L}
    (hA : A ⊆ stronglyIrredSet L) :
    DenseRange (fun x : LowerSpace L A ↦
      (⟨x.1, hA x.2⟩ : LowerSpace L (stronglyIrredSet L))) ↔
      sInf A = sRadical L := by
  have hrange : range (fun x : LowerSpace L A ↦
      (⟨x.1, hA x.2⟩ : LowerSpace L (stronglyIrredSet L))) =
      {x : LowerSpace L (stronglyIrredSet L) | WithLower.ofLower x.1 ∈ A} := by
    ext x
    simp only [mem_range, mem_ofPred_eq]
    exact ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hxA ↦ ⟨⟨x.1, hxA⟩, rfl⟩⟩
  rw [DenseRange, Dense, hrange, closure_preimage_stronglyIrredSet hA]
  constructor
  · intro huniv
    rw [sRadical_def]
    refine le_antisymm (le_sInf fun s hs ↦ ?_) (sInf_le_sInf hA)
    have hmem : (⟨WithLower.toLower s, hs⟩ : LowerSpace L (stronglyIrredSet L)) ∈
        hull (stronglyIrredSet L) (sInf A) :=
      huniv _
    exact hmem
  · intro heq ⟨s, hs⟩
    rw [mem_hull_iff, heq, sRadical_def]
    exact sInf_le hs

/-- Proposition 0.23(1) (repaired): `LowerSpace L (primeSet L)` is dense in
`LowerSpace L (stronglyIrredSet L)` if and only if `pRadical L = sRadical L`. -/
theorem denseRange_primeSet_stronglyIrredSet_iff
    [CommMonoid L] [IsQuantale L] [MultiplicativeLattice.IsIntegral L] :
    DenseRange (fun x : LowerSpace L (primeSet L) ↦
      (⟨x.1, primeSet_subset_stronglyIrredSet x.2⟩ : LowerSpace L (stronglyIrredSet L))) ↔
      pRadical L = sRadical L := by
  rw [pRadical_def]
  exact denseRange_inclusion_stronglyIrredSet_iff primeSet_subset_stronglyIrredSet

/-- Proposition 0.23(2) (repaired): `LowerSpace L (maximalSet L)` is dense in
`LowerSpace L (stronglyIrredSet L)` if and only if `jacRadical L = sRadical L`. -/
theorem denseRange_maximalSet_stronglyIrredSet_iff
    [CommMonoid L] [IsQuantale L] [MultiplicativeLattice.IsIntegral L] :
    DenseRange (fun x : LowerSpace L (maximalSet L) ↦
      (⟨x.1, maximalSet_subset_stronglyIrredSet x.2⟩ : LowerSpace L (stronglyIrredSet L))) ↔
      jacRadical L = sRadical L := by
  rw [jacRadical_def]
  exact denseRange_inclusion_stronglyIrredSet_iff maximalSet_subset_stronglyIrredSet

@[instance_reducible]
private def fin3CommMonoid : CommMonoid (Fin 3) where
  mul a b := min a b
  mul_assoc a b c := min_assoc a b c
  one := 2
  one_mul a := min_eq_right (Fin.le_last a)
  mul_one a := min_eq_left (Fin.le_last a)
  mul_comm a b := min_comm a b
  npow n a := Nat.rec 2 (fun _ acc ↦ min acc a) n
  npow_zero _ := rfl
  npow_succ _ _ := rfl

private theorem isQuantale_fin3 :
    @IsQuantale (Fin 3) fin3CommMonoid.toSemigroup inferInstance := by
  refine @IsQuantale.mk (Fin 3) fin3CommMonoid.toSemigroup inferInstance
    (fun a A ↦ ?_) (fun A b ↦ ?_)
  · apply le_antisymm
    · rcases A.eq_empty_or_nonempty with rfl | hne
      · simp only [sSup_empty, mem_empty_iff_false, not_false_eq_true, iSup_neg, iSup_bot]
        fin_cases a <;> rfl
      · obtain ⟨b, hbA, hbmax⟩ := exists_max_image A id A.toFinite hne
        have hsSup : sSup A = b :=
          le_antisymm (sSup_le fun c hc ↦ hbmax c hc) (le_sSup hbA)
        rw [hsSup]
        exact le_iSup₂ (f := fun b _ ↦ fin3CommMonoid.mul a b) b hbA
    · refine iSup₂_le fun b hb ↦ ?_
      exact min_le_min_left a (le_sSup hb)
  · apply le_antisymm
    · rcases A.eq_empty_or_nonempty with rfl | hne
      · simp only [sSup_empty, mem_empty_iff_false, not_false_eq_true, iSup_neg, iSup_bot]
        fin_cases b <;> rfl
      · obtain ⟨a, haA, hamax⟩ := exists_max_image A id A.toFinite hne
        have hsSup : sSup A = a :=
          le_antisymm (sSup_le fun c hc ↦ hamax c hc) (le_sSup haA)
        rw [hsSup]
        exact le_iSup₂ (f := fun a _ ↦ fin3CommMonoid.mul a b) a haA
    · refine iSup₂_le fun a ha ↦ ?_
      exact min_le_min_right b (le_sSup ha)

/-- Counterexample on `Fin 3` (a compactly generated multiplicative lattice with `⊤` compact)
showing that the swapped radicals in printed Proposition 0.23 fail in both clauses:
`Spec(Fin 3)` is dense in `Irr^+(Fin 3)` while `Jac(Fin 3) = 1 ≠ 0 = sRadical(Fin 3)`, and
`Max(Fin 3)` is not dense in `Irr^+(Fin 3)` while `pRadical(Fin 3) = 0 = sRadical(Fin 3)`. -/
theorem not_prop222_swapped_on_fin3 :
    ∃ (L : Type) (_ : CompleteLattice L) (_ : CommMonoid L) (_ : IsQuantale L)
      (_ : MultiplicativeLattice.IsIntegral L),
      IsCompactlyGenerated L ∧ IsCompactElement (⊤ : L) ∧
      (DenseRange (fun x : LowerSpace L (primeSet L) ↦
        (⟨x.1, primeSet_subset_stronglyIrredSet x.2⟩ : LowerSpace L (stronglyIrredSet L))) ∧
        jacRadical L ≠ sRadical L) ∧
      (¬ DenseRange (fun x : LowerSpace L (maximalSet L) ↦
        (⟨x.1, maximalSet_subset_stronglyIrredSet x.2⟩ : LowerSpace L (stronglyIrredSet L))) ∧
        pRadical L = sRadical L) := by
  let _ : CommMonoid (Fin 3) := fin3CommMonoid
  have hquant : @IsQuantale (Fin 3) fin3CommMonoid.toSemigroup inferInstance := isQuantale_fin3
  have hint : @MultiplicativeLattice.IsIntegral (Fin 3) fin3CommMonoid.toOne _ := ⟨rfl⟩
  have htop : IsCompactElement (⊤ : Fin 3) := by
    rw [isCompactElement_iff_exists_le_sSup_of_le_sSup]
    intro A hA
    refine ⟨A.toFinite.toFinset, fun _ hx ↦ A.toFinite.mem_toFinset.mp (Finset.mem_coe.mp hx), ?_⟩
    rw [Finset.sup_id_eq_sSup, A.toFinite.coe_toFinset]
    exact hA
  have hp_eq_s : primeSet (Fin 3) = stronglyIrredSet (Fin 3) := by
    ext x
    fin_cases x
    · simp only [mem_primeSet_iff, mem_stronglyIrredSet_iff, ne_eq]
      refine ⟨fun _ ↦ ⟨fun h ↦ absurd (h (le_top (a := (0 : Fin 3)))) (by decide),
          fun a b hab ↦ ?_⟩, fun _ ↦ ⟨by decide, fun a b hab ↦ ?_⟩⟩
      · fin_cases a <;> fin_cases b <;> simp at hab ⊢
      · change min a b ≤ 0 at hab
        fin_cases a <;> fin_cases b <;>
          first
          | exact Or.inl (by decide)
          | exact Or.inr (by decide)
          | exact absurd hab (by decide)
    · simp only [mem_primeSet_iff, mem_stronglyIrredSet_iff, ne_eq]
      refine ⟨fun _ ↦ ⟨fun h ↦ absurd (h (le_top (a := (1 : Fin 3)))) (by decide),
          fun a b hab ↦ ?_⟩, fun _ ↦ ⟨by decide, fun a b hab ↦ ?_⟩⟩
      · fin_cases a <;> fin_cases b <;> simp at hab ⊢
      · change min a b ≤ 1 at hab
        fin_cases a <;> fin_cases b <;>
          first
          | exact Or.inl (by decide)
          | exact Or.inr (by decide)
          | exact absurd hab (by decide)
    · simp only [mem_primeSet_iff, mem_stronglyIrredSet_iff, ne_eq]
      refine ⟨fun h ↦ absurd rfl h.1, fun h ↦ absurd (h.1 (fun _ _ ↦ Fin.le_last _)) id⟩
  have hp_rad : pRadical (Fin 3) = sRadical (Fin 3) := by
    rw [pRadical_def, sRadical_def, hp_eq_s]
  have hmax_eq : maximalSet (Fin 3) = {(1 : Fin 3)} := by
    ext x
    fin_cases x
    · simp only [mem_maximalSet_iff, mem_singleton_iff]
      refine ⟨fun ⟨_, h⟩ ↦ absurd (h 1 (by decide) (by decide)) (by decide),
        fun h ↦ absurd h (by decide)⟩
    · simp only [mem_maximalSet_iff, mem_singleton_iff]
      refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨by decide, fun n hmn hnt ↦ ?_⟩⟩
      fin_cases n
      · exact absurd hmn (by decide)
      · rfl
      · exact absurd rfl hnt
    · simp only [mem_maximalSet_iff, mem_singleton_iff]
      refine ⟨fun ⟨h, _⟩ ↦ absurd rfl h, fun h ↦ absurd h (by decide)⟩
  have hjac_ne_srad : jacRadical (Fin 3) ≠ sRadical (Fin 3) := by
    have hjac1 : jacRadical (Fin 3) = 1 := by
      rw [jacRadical_def, hmax_eq, sInf_singleton]
    have hsrad0 : sRadical (Fin 3) = 0 := by
      rw [sRadical_def, ← hp_eq_s]
      apply le_antisymm _ bot_le
      refine sInf_le ⟨by decide, fun a b hab ↦ ?_⟩
      change min a b ≤ 0 at hab
      fin_cases a <;> fin_cases b <;>
        first
        | exact Or.inl (by decide)
        | exact Or.inr (by decide)
        | exact absurd hab (by decide)
    rw [hjac1, hsrad0]
    decide
  refine ⟨Fin 3, inferInstance, fin3CommMonoid, hquant, hint,
    IsCompactlyGenerated.of_wellFoundedGT, htop, ?_, ?_⟩
  · refine ⟨denseRange_primeSet_stronglyIrredSet_iff.mpr hp_rad, hjac_ne_srad⟩
  · refine ⟨fun hdense ↦ hjac_ne_srad
      (denseRange_maximalSet_stronglyIrredSet_iff.mp hdense), hp_rad⟩

end StronglyIrredDensity

end LowerSpace

end MulLattice

end Papers.arxiv_2407_04665
