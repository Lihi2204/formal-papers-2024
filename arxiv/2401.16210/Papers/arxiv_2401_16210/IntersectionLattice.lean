module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antoine Amarilli, Mikaël Monet, Dan Suciu, "The Non-Cancelling Intersections Conjecture",
arXiv:2401.16210, https://arxiv.org/abs/2401.16210. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Measure.Real

import PaperLib.Combinatorics.Enumerative.IncidenceAlgebra
import PaperLib.Order.MobiusInversion.Inversion
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Intersection Lattices, Möbius Inversion, and Non-Cancelling Intersections

This module formalizes the preliminaries on finite set families, intersection lattices, minimal
containing elements, Möbius inversion, measure inclusion–exclusion, non-trivial and non-cancelling
intersections, and Boolean superset Möbius inversion from arXiv:2401.16210.

## Main declarations

- `Papers.arxiv_2401_16210.IsNonTrivialFamily`: non-trivial finite set families (nonempty and
  containing no member
  equal to the union of the family).
- `Papers.arxiv_2401_16210.familyInter`, `Papers.arxiv_2401_16210.intersectionLatticeCarrier`,
  `Papers.arxiv_2401_16210.IntersectionLattice`: the
  intersection lattice $\mathbb{L}_{\mathcal{F}}$ of a finite set family $\mathcal{F}$, equipped
  with `OrderTop`, `OrderBot`, `BoundedOrder`, `SemilatticeInf`, `Lattice`, and
  `LocallyFiniteOrder` instances.
- `Papers.arxiv_2401_16210.principalDownsetFamily`,
  `Papers.arxiv_2401_16210.isNonTrivialFamily_principalDownsetFamily_iff`,
  `Papers.arxiv_2401_16210.orderIsoPrincipalDownsetIntersectionLattice`,
  `Papers.arxiv_2401_16210.exists_intersectionLattice_orderIso_iff`,
  `Papers.arxiv_2401_16210.not_exists_intersectionLattice_orderIso_of_linearOrder`,
`Papers.arxiv_2401_16210.not_exists_intersectionLattice_orderIso_fin3`: sharp characterization of
  finite lattices
  isomorphic to intersection lattices of non-trivial set families, together with a counterexample
  showing that finite chains fail the unqualified claim.
- `Papers.arxiv_2401_16210.minContaining`, `Papers.arxiv_2401_16210.minFiber`,
  `Papers.arxiv_2401_16210.union_minFiber_eq`,
`Papers.arxiv_2401_16210.pairwiseDisjoint_minFiber`,
  `Papers.arxiv_2401_16210.minFiber_top_eq_empty`: minimal containing intersection
  $\min_L(x)$ and disjoint fiber decomposition of every lattice element.
- `Papers.arxiv_2401_16210.posetMu`, `Papers.arxiv_2401_16210.posetMu_orderIso_map`,
  `Papers.arxiv_2401_16210.moebius_inversion_finite_real`: classical
  integer-valued Möbius function on locally finite partial orders and real-valued Möbius inversion.
- `Papers.arxiv_2401_16210.nonTopElems`,
  `Papers.arxiv_2401_16210.measureReal_sUnion_eq_neg_sum_mu`,
`Papers.arxiv_2401_16210.measureReal_univ_eq_neg_sum_mu_top`: inclusion–exclusion formula for
  finite measures via
  the Möbius function of an intersection lattice.
- `Papers.arxiv_2401_16210.nti`, `Papers.arxiv_2401_16210.nci`: finite sets of non-trivial
  intersections $\mathrm{NTI}(L)$ and
  non-cancelling non-trivial intersections $\mathrm{NCI}(L)$.
- `Papers.arxiv_2401_16210.boolean_superset_moebius_inversion_real`: real-valued superset Möbius
  inversion on the
  Boolean lattice of a finite set.

## Source correspondence

Source file: `preliminaries.tex` (`arXiv:2401.16210`).

- `\label{def:nontrivial}`: `Papers.arxiv_2401_16210.IsNonTrivialFamily`,
  `Papers.arxiv_2401_16210.isNonTrivialFamily_iff`,
`Papers.arxiv_2401_16210.IsNonTrivialFamily.ssubset_sUnion`,
  `Papers.arxiv_2401_16210.IsNonTrivialFamily.sInter_ssubset_sUnion`.
- `\label{def:intersection-lattice}`: `Papers.arxiv_2401_16210.familyInter`,
  `Papers.arxiv_2401_16210.intersectionLatticeCarrier`,
`Papers.arxiv_2401_16210.IntersectionLattice`,
  `Papers.arxiv_2401_16210.instOrderTopIntersectionLattice`,
`Papers.arxiv_2401_16210.instOrderBotIntersectionLattice`,
  `Papers.arxiv_2401_16210.instBoundedOrderIntersectionLattice`,
`Papers.arxiv_2401_16210.instSemilatticeInfIntersectionLattice`,
  `Papers.arxiv_2401_16210.instLatticeIntersectionLattice`,
  `Papers.arxiv_2401_16210.instLocallyFiniteOrderIntersectionLattice`,
  `Papers.arxiv_2401_16210.IntersectionLattice.bot_ne_top_of_isNonTrivial`,
  `Papers.arxiv_2401_16210.IntersectionLattice.exists_sup_eq_top_of_isNonTrivial`.
- `\label{rmk:lattices-are-intersection}` (repaired characterization and counterexample):
`Papers.arxiv_2401_16210.principalDownsetFamily`,
  `Papers.arxiv_2401_16210.sUnion_principalDownsetFamily`,
  `Papers.arxiv_2401_16210.isNonTrivialFamily_principalDownsetFamily_iff`,
  `Papers.arxiv_2401_16210.orderIsoPrincipalDownsetIntersectionLattice`,
  `Papers.arxiv_2401_16210.exists_sup_eq_top_of_orderIso_intersectionLattice`,
  `Papers.arxiv_2401_16210.exists_intersectionLattice_orderIso_iff`,
  `Papers.arxiv_2401_16210.not_exists_intersectionLattice_orderIso_of_linearOrder`,
  `Papers.arxiv_2401_16210.not_exists_intersectionLattice_orderIso_fin3`,
  `Papers.arxiv_2401_16210.not_isNonTrivialFamily_principalDownsetFamily_fin3`.
- `\label{fact:union-min}`: `Papers.arxiv_2401_16210.minContaining`,
  `Papers.arxiv_2401_16210.minContaining_le_iff`,
`Papers.arxiv_2401_16210.minContaining_ne_top`, `Papers.arxiv_2401_16210.minFiber`,
  `Papers.arxiv_2401_16210.union_minFiber_eq`,
`Papers.arxiv_2401_16210.biUnion_Iic_minFiber_eq`,
  `Papers.arxiv_2401_16210.pairwiseDisjoint_minFiber`,
  `Papers.arxiv_2401_16210.minFiber_top_eq_empty`.
- `\label{def:mobius}`: `Papers.arxiv_2401_16210.posetMu`,
  `Papers.arxiv_2401_16210.posetMu_eq_mu`, `Papers.arxiv_2401_16210.posetMu_self`,
`Papers.arxiv_2401_16210.posetMu_eq_neg_sum_Ioc_of_ne`,
  `Papers.arxiv_2401_16210.posetMu_eq_neg_sum_Ico_of_ne`,
  `Papers.arxiv_2401_16210.posetMu_toDual`, `Papers.arxiv_2401_16210.posetMu_orderIso_map`.
- `\label{prp:mob-inversion}`: `Papers.arxiv_2401_16210.moebius_inversion_finite_real`.
- `\label{prp:incl-excl-mob}`: `Papers.arxiv_2401_16210.nonTopElems`,
  `Papers.arxiv_2401_16210.measureReal_sUnion_eq_neg_sum_mu`,
  `Papers.arxiv_2401_16210.measureReal_univ_eq_neg_sum_mu_top`.
- `\label{def:nti-nci}`: `Papers.arxiv_2401_16210.nti`, `Papers.arxiv_2401_16210.nci`,
  `Papers.arxiv_2401_16210.mem_nti_iff`, `Papers.arxiv_2401_16210.mem_nci_iff`,
`Papers.arxiv_2401_16210.nci_subset_nti`, `Papers.arxiv_2401_16210.sUnion_notMem_nti`,
  `Papers.arxiv_2401_16210.sUnion_notMem_nci`,
  `Papers.arxiv_2401_16210.mem_nti_of_mem_of_isNonTrivial`.
- `\label{prp:inv_bool}`: `Papers.arxiv_2401_16210.boolean_superset_moebius_inversion_real`.

## Formalization Notes

In `preliminaries.tex`, the claim that every finite
lattice $L$ is isomorphic to the intersection lattice of a non-trivial set family requires the
additional hypothesis that $\hat{1}_L$ is not join-irreducible, i.e.,
$\exists a, b \in L,\; a \neq \hat{1}_L \land b \neq \hat{1}_L \land a \vee b = \hat{1}_L$
(for instance, any finite chain such as `Fin 3` fails this condition and has trivial principal
downset family). Under this exact hypothesis, the principal downset construction succeeds and
characterizes intersection lattices of non-trivial set families
(`Papers.arxiv_2401_16210.exists_intersectionLattice_orderIso_iff`).
-/

namespace Papers.arxiv_2401_16210

public section

/-! ### 1. Non-trivial set families -/

section NonTrivialFamily

variable {α : Type*} {F : Finset (Set α)}

/-- A finite set family $\mathcal{F}$ is *non-trivial* if it is nonempty and no member
$X \in \mathcal{F}$ equals the union $\bigcup \mathcal{F}$. -/
def IsNonTrivialFamily (F : Finset (Set α)) : Prop :=
  F.Nonempty ∧ ∀ X ∈ F, X ≠ ⋃₀ (F : Set (Set α))

/-- Unfolding characterization of `Papers.arxiv_2401_16210.IsNonTrivialFamily`. -/
theorem isNonTrivialFamily_iff :
    IsNonTrivialFamily F ↔ F.Nonempty ∧ ∀ X ∈ F, X ≠ ⋃₀ (F : Set (Set α)) :=
  Iff.rfl

/-- A non-trivial set family is nonempty. -/
theorem IsNonTrivialFamily.nonempty (hF : IsNonTrivialFamily F) : F.Nonempty :=
  hF.1

/-- No member of a non-trivial set family equals the union of the family. -/
theorem IsNonTrivialFamily.ne_sUnion (hF : IsNonTrivialFamily F) {X : Set α} (hX : X ∈ F) :
    X ≠ ⋃₀ (F : Set (Set α)) :=
  hF.2 X hX

/-- Every member of a non-trivial set family is a strict subset of its union. -/
theorem IsNonTrivialFamily.ssubset_sUnion (hF : IsNonTrivialFamily F) {X : Set α} (hX : X ∈ F) :
    X ⊂ ⋃₀ (F : Set (Set α)) :=
  ssubset_iff_subset_ne.2 ⟨Set.subset_sUnion_of_mem hX, hF.2 X hX⟩

/-- The intersection of a non-trivial set family is a strict subset of its union. -/
theorem IsNonTrivialFamily.sInter_ssubset_sUnion (hF : IsNonTrivialFamily F) :
    ⋂₀ (F : Set (Set α)) ⊂ ⋃₀ (F : Set (Set α)) := by
  obtain ⟨X, hX⟩ := hF.1
  exact ssubset_of_subset_of_ssubset (Set.sInter_subset_of_mem hX) (hF.ssubset_sUnion hX)

end NonTrivialFamily

/-! ### 2. Intersection lattice of a finite set family -/

section FamilyInter

variable {α : Type*} {F T T₁ T₂ : Finset (Set α)}

/-- For a subfamily $\mathcal{T}$ of a finite set family $\mathcal{F}$, the intersection
$S_{\mathcal{T}} = \bigcap \mathcal{T}$ when $\mathcal{T}$ is nonempty, and
$S_{\emptyset} = \bigcup \mathcal{F}$ when $\mathcal{T} = \emptyset$. -/
noncomputable def familyInter (F T : Finset (Set α)) : Set α :=
  if T = ∅ then ⋃₀ (F : Set (Set α)) else ⋂₀ (T : Set (Set α))

/-- Definitional unfolding of `Papers.arxiv_2401_16210.familyInter`. -/
theorem familyInter_def (F T : Finset (Set α)) :
    familyInter F T = if T = ∅ then ⋃₀ (F : Set (Set α)) else ⋂₀ (T : Set (Set α)) := by
  rw [familyInter]

/-- Evaluating `Papers.arxiv_2401_16210.familyInter` on the empty subfamily yields $\bigcup
\mathcal{F}$. -/
@[simp, grind =]
theorem familyInter_empty (F : Finset (Set α)) :
    familyInter F ∅ = ⋃₀ (F : Set (Set α)) :=
  ite_eq_left rfl

/-- Evaluating `Papers.arxiv_2401_16210.familyInter` on a nonempty subfamily yields its
intersection. -/
theorem familyInter_of_nonempty (F : Finset (Set α)) (hT : T.Nonempty) :
    familyInter F T = ⋂₀ (T : Set (Set α)) :=
  ite_eq_right hT.ne_empty

/-- Evaluating `Papers.arxiv_2401_16210.familyInter` on a singleton subfamily `{X}` yields `X`. -/
@[simp, grind =]
theorem familyInter_singleton (F : Finset (Set α)) (X : Set α) :
    familyInter F {X} = X := by
  rw [familyInter_of_nonempty F (Finset.singleton_nonempty X), Finset.coe_singleton,
    Set.sInter_singleton]

/-- Every subfamily intersection $S_{\mathcal{T}}$ for $\mathcal{T} \subseteq \mathcal{F}$ is a
subset of $\bigcup \mathcal{F}$. -/
theorem familyInter_subset_sUnion (hT : T ⊆ F) :
    familyInter F T ⊆ ⋃₀ (F : Set (Set α)) := by
  by_cases h : T = ∅
  · rw [h, familyInter_empty]
  · obtain ⟨X, hX⟩ := Finset.nonempty_iff_ne_empty.2 h
    rw [familyInter_of_nonempty F ⟨X, hX⟩]
    exact (Set.sInter_subset_of_mem hX).trans (Set.subset_sUnion_of_mem (hT hX))

/-- `Papers.arxiv_2401_16210.familyInter F` is antitone on subfamilies of `F`. -/
theorem familyInter_anti (h₁₂ : T₁ ⊆ T₂) (h₂ : T₂ ⊆ F) :
    familyInter F T₂ ⊆ familyInter F T₁ := by
  by_cases h₁ : T₁ = ∅
  · rw [h₁, familyInter_empty]
    exact familyInter_subset_sUnion h₂
  · have hT₁ : T₁.Nonempty := Finset.nonempty_iff_ne_empty.2 h₁
    have hT₂ : T₂.Nonempty := hT₁.mono h₁₂
    rw [familyInter_of_nonempty F hT₁, familyInter_of_nonempty F hT₂]
    exact Set.sInter_subset_sInter (Finset.coe_subset.2 h₁₂)

/-- The full-family intersection $S_{\mathcal{F}}$ is contained in $S_{\mathcal{T}}$ for every
$\mathcal{T} \subseteq \mathcal{F}$. -/
theorem familyInter_self_subset_familyInter (hT : T ⊆ F) :
    familyInter F F ⊆ familyInter F T :=
  familyInter_anti hT Finset.Subset.rfl

/-- For a nonempty family $\mathcal{F}$, $\bigcap \mathcal{F} \subseteq S_{\mathcal{T}}$ for every
$\mathcal{T} \subseteq \mathcal{F}$. -/
theorem sInter_subset_familyInter (hF : F.Nonempty) (hT : T ⊆ F) :
    ⋂₀ (F : Set (Set α)) ⊆ familyInter F T := by
  rw [← familyInter_of_nonempty F hF]
  exact familyInter_self_subset_familyInter hT

/-- For subfamilies $\mathcal{T}_1, \mathcal{T}_2 \subseteq \mathcal{F}$,
$S_{\mathcal{T}_1 \cup \mathcal{T}_2} = S_{\mathcal{T}_1} \cap S_{\mathcal{T}_2}$. -/
theorem familyInter_union [DecidableEq (Set α)] (h₁ : T₁ ⊆ F) (h₂ : T₂ ⊆ F) :
    familyInter F (T₁ ∪ T₂) = familyInter F T₁ ∩ familyInter F T₂ := by
  by_cases hT₁ : T₁ = ∅
  · subst hT₁
    rw [Finset.empty_union, familyInter_empty,
      Set.inter_eq_right.2 (familyInter_subset_sUnion h₂)]
  · by_cases hT₂ : T₂ = ∅
    · subst hT₂
      rw [Finset.union_empty, familyInter_empty,
        Set.inter_eq_left.2 (familyInter_subset_sUnion h₁)]
    · have hne₁ : T₁.Nonempty := Finset.nonempty_iff_ne_empty.2 hT₁
      have hne₂ : T₂.Nonempty := Finset.nonempty_iff_ne_empty.2 hT₂
      rw [familyInter_of_nonempty F (hne₁.mono Finset.subset_union_left),
        familyInter_of_nonempty F hne₁, familyInter_of_nonempty F hne₂,
        Finset.coe_union, Set.sInter_union]

end FamilyInter

section IntersectionLatticeDef

variable {α : Type*} {F : Finset (Set α)}

/-- The finite carrier $\{S_{\mathcal{T}} \mid \mathcal{T} \subseteq \mathcal{F}\}$ of the
intersection lattice $\mathbb{L}_{\mathcal{F}}$. -/
noncomputable def intersectionLatticeCarrier (F : Finset (Set α)) : Finset (Set α) :=
  let : DecidableEq (Set α) := Classical.decEq _
  F.powerset.image (familyInter F)

/-- Membership characterization for `Papers.arxiv_2401_16210.intersectionLatticeCarrier`. -/
theorem mem_intersectionLatticeCarrier {U : Set α} :
    U ∈ intersectionLatticeCarrier F ↔ ∃ T ⊆ F, familyInter F T = U := by
  classical
  simp [intersectionLatticeCarrier]

/-- The union $\bigcup \mathcal{F}$ belongs to `Papers.arxiv_2401_16210.intersectionLatticeCarrier
F`. -/
@[simp]
theorem sUnion_mem_intersectionLatticeCarrier (F : Finset (Set α)) :
    ⋃₀ (F : Set (Set α)) ∈ intersectionLatticeCarrier F :=
  mem_intersectionLatticeCarrier.2 ⟨∅, Finset.empty_subset F, familyInter_empty F⟩

/-- Every subfamily intersection $S_{\mathcal{T}}$ ($\mathcal{T} \subseteq \mathcal{F}$) belongs
to `Papers.arxiv_2401_16210.intersectionLatticeCarrier F`. -/
theorem familyInter_mem_intersectionLatticeCarrier {T : Finset (Set α)} (hT : T ⊆ F) :
    familyInter F T ∈ intersectionLatticeCarrier F :=
  mem_intersectionLatticeCarrier.2 ⟨T, hT, rfl⟩

/-- Every member of $\mathcal{F}$ belongs to `Papers.arxiv_2401_16210.intersectionLatticeCarrier
F`. -/
theorem mem_intersectionLatticeCarrier_of_mem {X : Set α} (hX : X ∈ F) :
    X ∈ intersectionLatticeCarrier F :=
  mem_intersectionLatticeCarrier.2 ⟨{X}, Finset.singleton_subset_iff.2 hX,
    familyInter_singleton F X⟩

/-- The carrier of the intersection lattice is closed under binary intersection. -/
theorem inter_mem_intersectionLatticeCarrier {U V : Set α}
    (hU : U ∈ intersectionLatticeCarrier F) (hV : V ∈ intersectionLatticeCarrier F) :
    U ∩ V ∈ intersectionLatticeCarrier F := by
  classical
  obtain ⟨T₁, hT₁, rfl⟩ := mem_intersectionLatticeCarrier.1 hU
  obtain ⟨T₂, hT₂, rfl⟩ := mem_intersectionLatticeCarrier.1 hV
  exact mem_intersectionLatticeCarrier.2 ⟨T₁ ∪ T₂, Finset.union_subset hT₁ hT₂,
    familyInter_union hT₁ hT₂⟩

/-- Every element of `Papers.arxiv_2401_16210.intersectionLatticeCarrier F` is a subset of
$\bigcup \mathcal{F}$. -/
theorem subset_sUnion_of_mem_intersectionLatticeCarrier {U : Set α}
    (hU : U ∈ intersectionLatticeCarrier F) :
    U ⊆ ⋃₀ (F : Set (Set α)) := by
  obtain ⟨T, hT, rfl⟩ := mem_intersectionLatticeCarrier.1 hU
  exact familyInter_subset_sUnion hT

/-- The full-family intersection $S_{\mathcal{F}}$ is contained in every element of
`Papers.arxiv_2401_16210.intersectionLatticeCarrier F`. -/
theorem familyInter_self_subset_of_mem_intersectionLatticeCarrier {U : Set α}
    (hU : U ∈ intersectionLatticeCarrier F) :
    familyInter F F ⊆ U := by
  obtain ⟨T, hT, rfl⟩ := mem_intersectionLatticeCarrier.1 hU
  exact familyInter_self_subset_familyInter hT

/-- The intersection lattice $\mathbb{L}_{\mathcal{F}}$ of a finite set family $\mathcal{F}$,
ordered by set inclusion. -/
abbrev IntersectionLattice (F : Finset (Set α)) :=
  {U : Set α // U ∈ intersectionLatticeCarrier F}

/-- The top element of `Papers.arxiv_2401_16210.IntersectionLattice F` is $\bigcup \mathcal{F}$.
-/
noncomputable instance instOrderTopIntersectionLattice (F : Finset (Set α)) :
    OrderTop (IntersectionLattice F) where
  top := ⟨⋃₀ (F : Set (Set α)), sUnion_mem_intersectionLatticeCarrier F⟩
  le_top U := subset_sUnion_of_mem_intersectionLatticeCarrier U.2

/-- The bottom element of `Papers.arxiv_2401_16210.IntersectionLattice F` is $S_{\mathcal{F}}$. -/
noncomputable instance instOrderBotIntersectionLattice (F : Finset (Set α)) :
    OrderBot (IntersectionLattice F) where
  bot := ⟨familyInter F F, familyInter_mem_intersectionLatticeCarrier Finset.Subset.rfl⟩
  bot_le U := familyInter_self_subset_of_mem_intersectionLatticeCarrier U.2

/-- `Papers.arxiv_2401_16210.IntersectionLattice F` is a bounded order with $\bot =
S_{\mathcal{F}}$ and
$\top = \bigcup \mathcal{F}$. -/
noncomputable instance instBoundedOrderIntersectionLattice (F : Finset (Set α)) :
    BoundedOrder (IntersectionLattice F) where
  __ := instOrderTopIntersectionLattice F
  __ := instOrderBotIntersectionLattice F

/-- `Papers.arxiv_2401_16210.IntersectionLattice F` is a meet semilattice whose meet is set
intersection. -/
noncomputable instance instSemilatticeInfIntersectionLattice (F : Finset (Set α)) :
    SemilatticeInf (IntersectionLattice F) where
  __ := Subtype.partialOrder (· ∈ intersectionLatticeCarrier F)
  inf U V := ⟨U.1 ∩ V.1, inter_mem_intersectionLatticeCarrier U.2 V.2⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Set.subset_inter h₁ h₂

/-- `Papers.arxiv_2401_16210.IntersectionLattice F` is a lattice, with join `U ⊔ V` given by the
finite meet of all
common upper bounds of `U` and `V`. -/
noncomputable instance instLatticeIntersectionLattice (F : Finset (Set α)) :
    Lattice (IntersectionLattice F) where
  __ := instSemilatticeInfIntersectionLattice F
  sup U V :=
    let : DecidablePred fun W : IntersectionLattice F ↦ U ≤ W ∧ V ≤ W := Classical.decPred _
    (Finset.univ.filter fun W : IntersectionLattice F ↦ U ≤ W ∧ V ≤ W).inf'
      ⟨⊤, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_top, le_top⟩⟩ id
  le_sup_left U V := by
    let : DecidablePred fun W : IntersectionLattice F ↦ U ≤ W ∧ V ≤ W := Classical.decPred _
    exact Finset.le_inf' _ _ fun W hW ↦ (Finset.mem_filter.1 hW).2.1
  le_sup_right U V := by
    let : DecidablePred fun W : IntersectionLattice F ↦ U ≤ W ∧ V ≤ W := Classical.decPred _
    exact Finset.le_inf' _ _ fun W hW ↦ (Finset.mem_filter.1 hW).2.2
  sup_le U V W hUW hVW := by
    let : DecidablePred fun X : IntersectionLattice F ↦ U ≤ X ∧ V ≤ X := Classical.decPred _
    exact Finset.inf'_le id (Finset.mem_filter.2 ⟨Finset.mem_univ W, hUW, hVW⟩)

/-- `Papers.arxiv_2401_16210.IntersectionLattice F` is a locally finite order (being finite). -/
noncomputable instance instLocallyFiniteOrderIntersectionLattice (F : Finset (Set α)) :
    LocallyFiniteOrder (IntersectionLattice F) :=
  let : DecidableLE (IntersectionLattice F) := Classical.decRel _
  let : DecidableLT (IntersectionLattice F) := Classical.decRel _
  Fintype.toLocallyFiniteOrder

/-- Underlying set of the top element of `Papers.arxiv_2401_16210.IntersectionLattice F`. -/
@[simp]
theorem IntersectionLattice.top_val (F : Finset (Set α)) :
    ((⊤ : IntersectionLattice F) : Set α) = ⋃₀ (F : Set (Set α)) :=
  rfl

/-- Underlying set of the bottom element of `Papers.arxiv_2401_16210.IntersectionLattice F`. -/
@[simp]
theorem IntersectionLattice.bot_val (F : Finset (Set α)) :
    ((⊥ : IntersectionLattice F) : Set α) = familyInter F F :=
  rfl

/-- For a nonempty family $\mathcal{F}$, the bottom element of
`Papers.arxiv_2401_16210.IntersectionLattice F` has
underlying set $\bigcap \mathcal{F}$. -/
theorem IntersectionLattice.bot_val_of_nonempty (hF : F.Nonempty) :
    ((⊥ : IntersectionLattice F) : Set α) = ⋂₀ (F : Set (Set α)) :=
  familyInter_of_nonempty F hF

/-- Underlying set of the meet of two elements of `Papers.arxiv_2401_16210.IntersectionLattice F`.
-/
@[simp, grind =]
theorem IntersectionLattice.inf_val (U V : IntersectionLattice F) :
    ((U ⊓ V : IntersectionLattice F) : Set α) = U.1 ∩ V.1 :=
  rfl

/-- In the intersection lattice of a non-trivial set family, $\bot \neq \top$. -/
theorem IntersectionLattice.bot_ne_top_of_isNonTrivial (hF : IsNonTrivialFamily F) :
    (⊥ : IntersectionLattice F) ≠ ⊤ := by
  intro h
  have hval := congrArg Subtype.val h
  rw [IntersectionLattice.bot_val_of_nonempty hF.1, IntersectionLattice.top_val] at hval
  exact hF.sInter_ssubset_sUnion.ne hval

private theorem sup'_ne_top_of_join_irreducible {L : Type*} [SemilatticeSup L] [OrderTop L]
    (hji : ∀ a b : L, a ≠ ⊤ → b ≠ ⊤ → a ⊔ b ≠ ⊤) {s : Finset L} (hs : s.Nonempty)
    (hmem : ∀ x ∈ s, x ≠ ⊤) : s.sup' hs id ≠ ⊤ := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hmem a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    rw [Finset.sup'_cons]
    exact hji a (t.sup' ht id) (hmem a (Finset.mem_cons_self a t))
      (ih fun x hx ↦ hmem x (Finset.mem_cons_of_mem hx))

/-- In the intersection lattice of any non-trivial set family, the top element is the join of two
strictly smaller elements. -/
theorem IntersectionLattice.exists_sup_eq_top_of_isNonTrivial (hF : IsNonTrivialFamily F) :
    ∃ a b : IntersectionLattice F, a ≠ ⊤ ∧ b ≠ ⊤ ∧ a ⊔ b = ⊤ := by
  classical
  by_contra h
  push Not at h
  let s : Finset (IntersectionLattice F) := Finset.univ.erase (⊤ : IntersectionLattice F)
  have hs : s.Nonempty :=
    ⟨⊥, Finset.mem_erase.2 ⟨IntersectionLattice.bot_ne_top_of_isNonTrivial hF, Finset.mem_univ _⟩⟩
  let m : IntersectionLattice F := s.sup' hs id
  have hm_ne : m ≠ ⊤ :=
    sup'_ne_top_of_join_irreducible h hs fun U hU ↦ (Finset.mem_erase.1 hU).1
  have hsub : ⋃₀ (F : Set (Set α)) ⊆ m.1 := by
    refine Set.sUnion_subset fun X hX ↦ ?_
    let UX : IntersectionLattice F := ⟨X, mem_intersectionLatticeCarrier_of_mem hX⟩
    have hUX_ne : UX ≠ ⊤ := fun heq ↦ hF.2 X hX (congrArg Subtype.val heq)
    exact Finset.le_sup' id (Finset.mem_erase.2 ⟨hUX_ne, Finset.mem_univ UX⟩)
  exact hm_ne (Subtype.ext (Set.Subset.antisymm (le_top : m ≤ ⊤) hsub))

end IntersectionLatticeDef

/-! ### 3. Characterization of finite intersection lattices -/

section PrincipalDownsetCharacterization

/-- The family of all principal downsets $\downarrow_L(u)$ for $u \in L \setminus \{\top\}$. -/
noncomputable def principalDownsetFamily {L : Type*} [PartialOrder L] [OrderTop L] [Fintype L] :
    Finset (Set L) :=
  let : DecidableEq L := Classical.decEq _
  let : DecidableEq (Set L) := Classical.decEq _
  (Finset.univ.erase (⊤ : L)).image fun u ↦ Set.Iic u

/-- Membership characterization for `Papers.arxiv_2401_16210.principalDownsetFamily`. -/
theorem mem_principalDownsetFamily {L : Type*} [PartialOrder L] [OrderTop L] [Fintype L]
    {X : Set L} :
    X ∈ principalDownsetFamily (L := L) ↔ ∃ u : L, u ≠ ⊤ ∧ Set.Iic u = X := by
  classical
  simp [principalDownsetFamily]

/-- The union of `Papers.arxiv_2401_16210.principalDownsetFamily` is the complement of $\{\top\}$.
-/
theorem sUnion_principalDownsetFamily {L : Type*} [PartialOrder L] [OrderTop L] [Fintype L] :
    ⋃₀ (principalDownsetFamily (L := L) : Set (Set L)) = {x : L | x ≠ ⊤} := by
  ext x
  simp only [Set.mem_sUnion, Finset.mem_coe, mem_principalDownsetFamily, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, hxu⟩ rfl
    exact hu (top_unique hxu)
  · intro hx
    exact ⟨Set.Iic x, ⟨x, hx, rfl⟩, le_rfl⟩

/-- `Papers.arxiv_2401_16210.principalDownsetFamily` is non-trivial if and only if $\top$ is the
join of two
strictly smaller elements of `L`. -/
theorem isNonTrivialFamily_principalDownsetFamily_iff {L : Type*} [SemilatticeSup L] [OrderTop L]
    [Fintype L] :
    IsNonTrivialFamily (principalDownsetFamily (L := L)) ↔
      ∃ a b : L, a ≠ ⊤ ∧ b ≠ ⊤ ∧ a ⊔ b = ⊤ := by
  classical
  constructor
  · intro hF
    by_contra h
    push Not at h
    obtain ⟨X, hX⟩ := hF.1
    obtain ⟨u₀, hu₀, _⟩ := mem_principalDownsetFamily.1 hX
    let s : Finset L := Finset.univ.erase (⊤ : L)
    have hs : s.Nonempty := ⟨u₀, Finset.mem_erase.2 ⟨hu₀, Finset.mem_univ _⟩⟩
    let m : L := s.sup' hs id
    have hm_ne : m ≠ ⊤ :=
      sup'_ne_top_of_join_irreducible h hs fun x hx ↦ (Finset.mem_erase.1 hx).1
    have hIic_mem : Set.Iic m ∈ principalDownsetFamily (L := L) :=
      mem_principalDownsetFamily.2 ⟨m, hm_ne, rfl⟩
    have hIic_eq : Set.Iic m = ⋃₀ (principalDownsetFamily (L := L) : Set (Set L)) := by
      rw [sUnion_principalDownsetFamily]
      ext x
      simp only [Set.mem_Iic, Set.mem_ofPred_eq]
      exact ⟨fun hxm hxtop ↦ hm_ne (top_unique (hxtop ▸ hxm)),
        fun hx ↦ Finset.le_sup' id (Finset.mem_erase.2 ⟨hx, Finset.mem_univ x⟩)⟩
    exact hF.2 (Set.Iic m) hIic_mem hIic_eq
  · rintro ⟨a, b, ha, hb, hab⟩
    refine ⟨⟨Set.Iic a, mem_principalDownsetFamily.2 ⟨a, ha, rfl⟩⟩, fun X hX hXeq ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := mem_principalDownsetFamily.1 hX
    rw [sUnion_principalDownsetFamily] at hXeq
    have hau : a ≤ u := by
      have : a ∈ Set.Iic u := hXeq.symm ▸ ha
      exact this
    have hbu : b ≤ u := by
      have : b ∈ Set.Iic u := hXeq.symm ▸ hb
      exact this
    exact hu (top_unique (hab ▸ sup_le hau hbu))

private noncomputable def principalDownsetMap {L : Type*} [PartialOrder L] [OrderTop L]
    [Fintype L] (u : L) : IntersectionLattice (principalDownsetFamily (L := L)) :=
  let : DecidableEq L := Classical.decEq _
  if hu : u = ⊤ then ⊤
  else ⟨Set.Iic u, mem_intersectionLatticeCarrier_of_mem
    (mem_principalDownsetFamily.2 ⟨u, hu, rfl⟩)⟩

private theorem principalDownsetMap_le_iff {L : Type*} [SemilatticeSup L] [OrderTop L] [Fintype L]
    (h : ∃ a b : L, a ≠ ⊤ ∧ b ≠ ⊤ ∧ a ⊔ b = ⊤) (u v : L) :
    principalDownsetMap u ≤ principalDownsetMap v ↔ u ≤ v := by
  classical
  dsimp only [principalDownsetMap]
  split_ifs with hu hv hv
  · simp [hu, hv]
  · simp only [hu, top_le_iff, hv, iff_false]
    intro heq
    obtain ⟨a, b, ha, hb, hab⟩ := h
    have hsub : {x : L | x ≠ ⊤} ⊆ Set.Iic v := by
      rw [← sUnion_principalDownsetFamily, ← IntersectionLattice.top_val, ← heq]
    exact hv (top_unique (hab ▸ sup_le (hsub ha) (hsub hb)))
  · simp [hv]
  · exact Set.Iic_subset_Iic

private theorem principalDownsetMap_surjective {L : Type*} [Lattice L] [OrderTop L] [Fintype L] :
    Function.Surjective (principalDownsetMap (L := L)) := by
  classical
  intro U
  obtain ⟨T, hTF, hTU⟩ := mem_intersectionLatticeCarrier.1 U.2
  by_cases hT : T = ∅
  · refine ⟨⊤, Subtype.ext ?_⟩
    rw [← hTU, hT, familyInter_empty]
    simp [principalDownsetMap]
  · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.2 hT
    let S : Finset L := Finset.univ.filter fun u : L ↦ u ≠ ⊤ ∧ Set.Iic u ∈ T
    have hSne : S.Nonempty := by
      obtain ⟨X, hXT⟩ := hTne
      obtain ⟨u, hu, rfl⟩ := mem_principalDownsetFamily.1 (hTF hXT)
      exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hu, hXT⟩⟩
    let v : L := S.inf' hSne id
    have hv_ne : v ≠ ⊤ := by
      obtain ⟨u, huS⟩ := hSne
      have hvu : v ≤ u := Finset.inf'_le id huS
      intro hvtop
      exact (Finset.mem_filter.1 huS).2.1 (top_unique (hvtop ▸ hvu))
    refine ⟨v, Subtype.ext ?_⟩
    rw [← hTU, familyInter_of_nonempty _ hTne]
    simp only [principalDownsetMap, dite_eq_right hv_ne]
    ext x
    simp only [Set.mem_Iic, Set.mem_sInter, Finset.mem_coe]
    constructor
    · intro hxv X hXT
      obtain ⟨u, hu, rfl⟩ := mem_principalDownsetFamily.1 (hTF hXT)
      exact hxv.trans (Finset.inf'_le id (Finset.mem_filter.2 ⟨Finset.mem_univ u, hu, hXT⟩))
    · intro hx
      exact Finset.le_inf' hSne id fun u huS ↦ hx (Set.Iic u) (Finset.mem_filter.1 huS).2.2

/-- When $\top$ is the join of two strictly smaller elements of a finite lattice `L`, sending
$\top \mapsto \top$ and $u \neq \top \mapsto \downarrow_L(u)$ defines an order isomorphism from
`L` onto the intersection lattice of `Papers.arxiv_2401_16210.principalDownsetFamily`. -/
noncomputable def orderIsoPrincipalDownsetIntersectionLattice {L : Type*} [Lattice L]
    [OrderTop L] [Fintype L] (h : ∃ a b : L, a ≠ ⊤ ∧ b ≠ ⊤ ∧ a ⊔ b = ⊤) :
    L ≃o IntersectionLattice (principalDownsetFamily (L := L)) :=
  have hbij : Function.Bijective (principalDownsetMap (L := L)) :=
    ⟨fun _ _ heq ↦
      le_antisymm ((principalDownsetMap_le_iff h _ _).1 heq.le)
        ((principalDownsetMap_le_iff h _ _).1 heq.ge),
      principalDownsetMap_surjective⟩
  { toEquiv := Equiv.ofBijective principalDownsetMap hbij
    map_rel_iff' := principalDownsetMap_le_iff h _ _ }

/-- `Papers.arxiv_2401_16210.orderIsoPrincipalDownsetIntersectionLattice` maps $\top$ to $\top$.
-/
theorem orderIsoPrincipalDownsetIntersectionLattice_top {L : Type*} [Lattice L] [OrderTop L]
    [Fintype L] (h : ∃ a b : L, a ≠ ⊤ ∧ b ≠ ⊤ ∧ a ⊔ b = ⊤) :
    orderIsoPrincipalDownsetIntersectionLattice h ⊤ = ⊤ := by
  classical
  change principalDownsetMap (L := L) ⊤ = ⊤
  simp [principalDownsetMap]

/-- On any non-top element $u \neq \top$,
`Papers.arxiv_2401_16210.orderIsoPrincipalDownsetIntersectionLattice`
evaluates to the principal downset `Set.Iic u`. -/
theorem orderIsoPrincipalDownsetIntersectionLattice_apply_of_ne_top {L : Type*} [Lattice L]
    [OrderTop L] [Fintype L] (h : ∃ a b : L, a ≠ ⊤ ∧ b ≠ ⊤ ∧ a ⊔ b = ⊤) {u : L} (hu : u ≠ ⊤) :
    ((orderIsoPrincipalDownsetIntersectionLattice h u :
      IntersectionLattice (principalDownsetFamily (L := L))) : Set L) = Set.Iic u := by
  classical
  change (principalDownsetMap (L := L) u : Set L) = Set.Iic u
  simp [principalDownsetMap, hu]

/-- Explicit underlying-set formula for
`Papers.arxiv_2401_16210.orderIsoPrincipalDownsetIntersectionLattice`. -/
theorem orderIsoPrincipalDownsetIntersectionLattice_apply_val {L : Type*} [Lattice L]
    [OrderTop L] [Fintype L] [DecidableEq L]
    (h : ∃ a b : L, a ≠ ⊤ ∧ b ≠ ⊤ ∧ a ⊔ b = ⊤) (u : L) :
    ((orderIsoPrincipalDownsetIntersectionLattice h u :
      IntersectionLattice (principalDownsetFamily (L := L))) : Set L) =
      if u = ⊤ then {x : L | x ≠ ⊤} else Set.Iic u := by
  split_ifs with hu
  · subst hu
    rw [orderIsoPrincipalDownsetIntersectionLattice_top, IntersectionLattice.top_val,
      sUnion_principalDownsetFamily]
  · exact orderIsoPrincipalDownsetIntersectionLattice_apply_of_ne_top h hu

/-- The inverse of `Papers.arxiv_2401_16210.orderIsoPrincipalDownsetIntersectionLattice` maps
$\top$ to $\top$. -/
theorem orderIsoPrincipalDownsetIntersectionLattice_symm_top {L : Type*} [Lattice L] [OrderTop L]
    [Fintype L] (h : ∃ a b : L, a ≠ ⊤ ∧ b ≠ ⊤ ∧ a ⊔ b = ⊤) :
    (orderIsoPrincipalDownsetIntersectionLattice h).symm ⊤ = ⊤ := by
  rw [OrderIso.symm_apply_eq, orderIsoPrincipalDownsetIntersectionLattice_top]

/-- The inverse of `Papers.arxiv_2401_16210.orderIsoPrincipalDownsetIntersectionLattice` recovers
`u` from
`Set.Iic u` for every `u ≠ ⊤`. -/
theorem orderIsoPrincipalDownsetIntersectionLattice_symm_Iic {L : Type*} [Lattice L] [OrderTop L]
    [Fintype L] (h : ∃ a b : L, a ≠ ⊤ ∧ b ≠ ⊤ ∧ a ⊔ b = ⊤) {u : L} (hu : u ≠ ⊤)
    (hmem : Set.Iic u ∈ intersectionLatticeCarrier (principalDownsetFamily (L := L))) :
    (orderIsoPrincipalDownsetIntersectionLattice h).symm ⟨Set.Iic u, hmem⟩ = u := by
  rw [OrderIso.symm_apply_eq]
  exact Subtype.ext (orderIsoPrincipalDownsetIntersectionLattice_apply_of_ne_top h hu).symm

/-- Every join-semilattice with top isomorphic to the intersection lattice of a non-trivial set
family has two non-top elements whose join is $\top$. -/
theorem exists_sup_eq_top_of_orderIso_intersectionLattice {L : Type*} [SemilatticeSup L]
    [OrderTop L] {α : Type*} {F : Finset (Set α)} (hF : IsNonTrivialFamily F)
    (e : L ≃o IntersectionLattice F) :
    ∃ a b : L, a ≠ ⊤ ∧ b ≠ ⊤ ∧ a ⊔ b = ⊤ := by
  obtain ⟨a, b, ha, hb, hab⟩ := IntersectionLattice.exists_sup_eq_top_of_isNonTrivial hF
  refine ⟨e.symm a, e.symm b, ?_, ?_, ?_⟩
  · intro h
    exact ha (by simpa [h] using (e.apply_symm_apply a).symm)
  · intro h
    exact hb (by simpa [h] using (e.apply_symm_apply b).symm)
  · rw [← map_sup, hab, map_top]

universe u in
/-- **Sharp characterization of finite intersection lattices**: a finite lattice `L` is order
isomorphic to the intersection lattice of a non-trivial set family if and only if $\top$ is the
join of two strictly smaller elements of `L`. -/
theorem exists_intersectionLattice_orderIso_iff {L : Type u} [Lattice L] [OrderTop L] [Finite L] :
    (∃ (α : Type u) (F : Finset (Set α)),
      IsNonTrivialFamily F ∧ Nonempty (L ≃o IntersectionLattice F)) ↔
      ∃ a b : L, a ≠ ⊤ ∧ b ≠ ⊤ ∧ a ⊔ b = ⊤ := by
  let : Fintype L := Fintype.ofFinite L
  constructor
  · rintro ⟨_, _, hF, ⟨e⟩⟩
    exact exists_sup_eq_top_of_orderIso_intersectionLattice hF e
  · intro h
    exact ⟨L, principalDownsetFamily (L := L),
      isNonTrivialFamily_principalDownsetFamily_iff.2 h,
      ⟨orderIsoPrincipalDownsetIntersectionLattice h⟩⟩

/-- No linear order with a top element (in particular, no finite chain) is order isomorphic to the
intersection lattice of a non-trivial set family. -/
theorem not_exists_intersectionLattice_orderIso_of_linearOrder {L : Type*} [LinearOrder L]
    [OrderTop L] {α : Type*} :
    ¬ ∃ F : Finset (Set α), IsNonTrivialFamily F ∧ Nonempty (L ≃o IntersectionLattice F) := by
  rintro ⟨F, hF, ⟨e⟩⟩
  obtain ⟨a, b, ha, hb, hab⟩ := exists_sup_eq_top_of_orderIso_intersectionLattice hF e
  rcases le_total a b with hle | hle
  · exact hb ((sup_eq_right.2 hle).symm.trans hab)
  · exact ha ((sup_eq_left.2 hle).symm.trans hab)

/-- Concrete counterexample to the unqualified intersection-lattice representation claim: the
three-element chain `Fin 3` is not order isomorphic to the intersection lattice of any non-trivial
set family. -/
theorem not_exists_intersectionLattice_orderIso_fin3 {α : Type*} :
    ¬ ∃ F : Finset (Set α), IsNonTrivialFamily F ∧ Nonempty (Fin 3 ≃o IntersectionLattice F) :=
  not_exists_intersectionLattice_orderIso_of_linearOrder

/-- The principal downset family of the three-element chain `Fin 3` is trivial (its union belongs
to the family). -/
theorem not_isNonTrivialFamily_principalDownsetFamily_fin3 :
    ¬ IsNonTrivialFamily (principalDownsetFamily (L := Fin 3)) := by
  rw [isNonTrivialFamily_principalDownsetFamily_iff]
  rintro ⟨a, b, ha, hb, hab⟩
  rcases le_total a b with hle | hle
  · exact hb ((sup_eq_right.2 hle).symm.trans hab)
  · exact ha ((sup_eq_left.2 hle).symm.trans hab)

end PrincipalDownsetCharacterization

/-! ### 4. Minimal containing element and disjoint fiber decomposition -/

section MinContaining

variable {α : Type*} {F : Finset (Set α)}

/-- The minimal element $\min_L(x) = S_{\{X \in \mathcal{F} \mid x \in X\}}$ of the intersection
lattice $\mathbb{L}_{\mathcal{F}}$ containing $x$. -/
noncomputable def minContaining (F : Finset (Set α)) (x : α) :
    IntersectionLattice F :=
  let : DecidablePred fun X : Set α ↦ x ∈ X := Classical.decPred _
  ⟨familyInter F (F.filter fun X ↦ x ∈ X),
    familyInter_mem_intersectionLatticeCarrier (Finset.filter_subset _ F)⟩

/-- Underlying set of `Papers.arxiv_2401_16210.minContaining F x`. -/
theorem minContaining_val (F : Finset (Set α)) (x : α) [DecidablePred fun X : Set α ↦ x ∈ X] :
    (minContaining F x : Set α) = familyInter F (F.filter fun X ↦ x ∈ X) := by
  classical
  dsimp only [minContaining]
  congr 1
  ext X
  simp

/-- Every point $x \in \bigcup \mathcal{F}$ belongs to `Papers.arxiv_2401_16210.minContaining F
x`. -/
theorem mem_minContaining {x : α} (hx : x ∈ ⋃₀ (F : Set (Set α))) :
    x ∈ (minContaining F x).1 := by
  classical
  obtain ⟨X, hXF, hxX⟩ := Set.mem_sUnion.1 hx
  have hne : (F.filter fun Y : Set α ↦ x ∈ Y).Nonempty :=
    ⟨X, Finset.mem_filter.2 ⟨hXF, hxX⟩⟩
  rw [minContaining_val F x, familyInter_of_nonempty F hne]
  intro Y hY
  exact (Finset.mem_filter.1 (Finset.mem_coe.1 hY)).2

/-- For $x \in \bigcup \mathcal{F}$, the lattice elements containing $x$ form the principal upset
generated by `Papers.arxiv_2401_16210.minContaining F x`. -/
theorem minContaining_le_iff {x : α} (hx : x ∈ ⋃₀ (F : Set (Set α))) (U : IntersectionLattice F) :
    minContaining F x ≤ U ↔ x ∈ U.1 := by
  classical
  constructor
  · intro hle
    exact hle (mem_minContaining hx)
  · intro hxU
    obtain ⟨T, hTF, hTU⟩ := mem_intersectionLatticeCarrier.1 U.2
    change (minContaining F x).1 ⊆ U.1
    rw [minContaining_val F x, ← hTU]
    by_cases hT : T = ∅
    · rw [hT, familyInter_empty]
      exact familyInter_subset_sUnion (Finset.filter_subset _ F)
    · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.2 hT
      have hsub : T ⊆ F.filter fun X : Set α ↦ x ∈ X := by
        intro X hXT
        refine Finset.mem_filter.2 ⟨hTF hXT, ?_⟩
        rw [← hTU, familyInter_of_nonempty F hTne] at hxU
        exact hxU X hXT
      exact familyInter_anti hsub (Finset.filter_subset _ F)

/-- For a non-trivial set family $\mathcal{F}$ and $x \in \bigcup \mathcal{F}$,
$\min_{\mathbb{L}_{\mathcal{F}}}(x) \neq \top$. -/
theorem minContaining_ne_top (hF : IsNonTrivialFamily F) {x : α}
    (hx : x ∈ ⋃₀ (F : Set (Set α))) : minContaining F x ≠ ⊤ := by
  obtain ⟨X, hXF, hxX⟩ := Set.mem_sUnion.1 hx
  let UX : IntersectionLattice F := ⟨X, mem_intersectionLatticeCarrier_of_mem hXF⟩
  have hle : minContaining F x ≤ UX := (minContaining_le_iff hx UX).2 hxX
  intro htop
  rw [htop, top_le_iff] at hle
  exact hF.2 X hXF (congrArg Subtype.val hle)

/-- The fiber $\{x \in \bigcup \mathcal{F} \mid \min_{\mathbb{L}_{\mathcal{F}}}(x) = U\}$ of
points whose minimal containing element in $\mathbb{L}_{\mathcal{F}}$ is `U`. -/
def minFiber (F : Finset (Set α)) (U : IntersectionLattice F) : Set α :=
  {x ∈ ⋃₀ (F : Set (Set α)) | minContaining F x = U}

/-- Membership characterization for `Papers.arxiv_2401_16210.minFiber`. -/
@[simp, grind =]
theorem mem_minFiber {U : IntersectionLattice F} {x : α} :
    x ∈ minFiber F U ↔ x ∈ ⋃₀ (F : Set (Set α)) ∧ minContaining F x = U :=
  Iff.rfl

/-- Every fiber `Papers.arxiv_2401_16210.minFiber F U` is contained in `U.1`. -/
theorem minFiber_subset_val (U : IntersectionLattice F) : minFiber F U ⊆ U.1 :=
  fun _ hx ↦ (minContaining_le_iff hx.1 U).1 hx.2.le

/-- Every fiber `Papers.arxiv_2401_16210.minFiber F U` is contained in $\bigcup \mathcal{F}$. -/
theorem minFiber_subset_sUnion (U : IntersectionLattice F) :
    minFiber F U ⊆ ⋃₀ (F : Set (Set α)) :=
  fun _ hx ↦ hx.1

/-- Every element $U \in \mathbb{L}_{\mathcal{F}}$ is the union of the fibers
`Papers.arxiv_2401_16210.minFiber F U'` over all $U' \le U$. -/
theorem union_minFiber_eq (U : IntersectionLattice F) :
    U.1 = ⋃ U' ∈ {V : IntersectionLattice F | V ≤ U}, minFiber F U' := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_minFiber]
  constructor
  · intro hxU
    have hx : x ∈ ⋃₀ (F : Set (Set α)) := (le_top : U ≤ ⊤) hxU
    exact ⟨minContaining F x, (minContaining_le_iff hx U).2 hxU, hx, rfl⟩
  · rintro ⟨U', hU'U, hx, hmin⟩
    exact (minContaining_le_iff hx U).1 (hmin.le.trans hU'U)

/-- Finset-indexed form of `Papers.arxiv_2401_16210.union_minFiber_eq`:
$U = \bigcup_{U' \in \mathrm{Iic}\, U} \mathrm{minFiber}(F, U')$. -/
theorem biUnion_Iic_minFiber_eq (U : IntersectionLattice F) :
    U.1 = ⋃ U' ∈ Finset.Iic U, minFiber F U' := by
  simpa only [Finset.mem_Iic, Set.mem_ofPred_eq] using union_minFiber_eq U

/-- The fibers `Papers.arxiv_2401_16210.minFiber F U` for distinct $U \in
\mathbb{L}_{\mathcal{F}}$ are pairwise
disjoint. -/
theorem pairwiseDisjoint_minFiber (F : Finset (Set α)) :
    Set.PairwiseDisjoint (Set.univ : Set (IntersectionLattice F)) (minFiber F) := by
  intro U₁ _ U₂ _ hne
  exact Set.disjoint_left.2 fun _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)

/-- For a non-trivial set family $\mathcal{F}$, the top fiber `Papers.arxiv_2401_16210.minFiber F
⊤` is empty. -/
theorem minFiber_top_eq_empty (hF : IsNonTrivialFamily F) :
    minFiber F ⊤ = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ hx ↦ minContaining_ne_top hF hx.1 hx.2

end MinContaining

/-! ### 5. Möbius function wrapper and real-valued Möbius inversion -/

section PosetMu

variable {P : Type*} [PartialOrder P] [LocallyFiniteOrder P]

/-- Classical integer-valued Möbius function $\mu_P(x, y) \in \mathbb{Z}$ on a locally finite
partial order, packaged without requiring a computable `DecidableEq` instance. -/
noncomputable def posetMu (x y : P) : ℤ :=
  let : DecidableEq P := Classical.decEq _
  IncidenceAlgebra.mu ℤ x y

/-- `Papers.arxiv_2401_16210.posetMu` agrees with `IncidenceAlgebra.mu ℤ` for any `DecidableEq`
instance. -/
theorem posetMu_eq_mu [DecidableEq P] (x y : P) :
    posetMu x y = IncidenceAlgebra.mu ℤ x y := by
  dsimp only [posetMu]
  rw [Subsingleton.elim (Classical.decEq P) ‹DecidableEq P›]

/-- On the diagonal, $\mu_P(x, x) = 1$. -/
@[simp, grind =]
theorem posetMu_self (x : P) : posetMu x x = 1 := by
  classical
  rw [posetMu_eq_mu, IncidenceAlgebra.mu_self]

/-- Off the order relation, $\mu_P(x, y) = 0$ whenever $x \not\le y$. -/
theorem posetMu_eq_zero_of_not_le {x y : P} (h : ¬ x ≤ y) : posetMu x y = 0 := by
  classical
  rw [posetMu_eq_mu]
  exact IncidenceAlgebra.apply_eq_zero_of_not_le h _

/-- Top-down recurrence for $\mu_P$: for $x \neq y$,
$\mu_P(x, y) = -\sum_{x < z \le y} \mu_P(z, y)$. -/
theorem posetMu_eq_neg_sum_Ioc_of_ne {x y : P} (h : x ≠ y) :
    posetMu x y = - ∑ z ∈ Finset.Ioc x y, posetMu z y := by
  classical
  simp_rw [posetMu_eq_mu]
  exact IncidenceAlgebra.mu_eq_neg_sum_Ioc_of_ne h

/-- Bottom-up recurrence for $\mu_P$: for $x \neq y$,
$\mu_P(x, y) = -\sum_{x \le z < y} \mu_P(x, z)$. -/
theorem posetMu_eq_neg_sum_Ico_of_ne {x y : P} (h : x ≠ y) :
    posetMu x y = - ∑ z ∈ Finset.Ico x y, posetMu x z := by
  classical
  simp_rw [posetMu_eq_mu]
  exact IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne h

/-- Order-duality symmetry $\mu_{P^{\mathrm{op}}}(x, y) = \mu_P(y, x)$. -/
@[simp]
theorem posetMu_toDual (x y : P) :
    posetMu (OrderDual.toDual x) (OrderDual.toDual y) = posetMu y x := by
  classical
  rw [posetMu_eq_mu, posetMu_eq_mu, IncidenceAlgebra.mu_toDual]

/-- **Möbius inversion formula (real-valued)**: on any locally finite partial order with locally
finite principal lower sets, $g(x) = \sum_{y \le x} f(y)$ holds for all $x$ if and only if
$f(x) = \sum_{y \le x} \mu_P(y, x) g(y)$ holds for all $x$. -/
theorem moebius_inversion_finite_real [LocallyFiniteOrderBot P] (f g : P → ℝ) :
    (∀ x : P, g x = ∑ y ∈ Finset.Iic x, f y) ↔
      (∀ x : P, f x = ∑ y ∈ Finset.Iic x, (posetMu y x : ℝ) * g y) := by
  classical
  simpa only [posetMu_eq_mu, zsmul_eq_mul] using
    (IncidenceAlgebra.moebius_inversion_bot_iff (α := P) (M := ℝ) (f := f) (g := g))

end PosetMu

/-- Order isomorphisms preserve `Papers.arxiv_2401_16210.posetMu`. -/
@[simp]
theorem posetMu_orderIso_map {P Q : Type*} [PartialOrder P] [LocallyFiniteOrder P]
    [PartialOrder Q] [LocallyFiniteOrder Q] (e : P ≃o Q) (x y : P) :
    posetMu (e x) (e y) = posetMu x y := by
  classical
  rw [posetMu_eq_mu, posetMu_eq_mu, e.mu_map]

/-! ### 6. Non-top elements and inclusion–exclusion via the Möbius function -/

section InclusionExclusion

variable {α : Type*} {F : Finset (Set α)}

/-- The finite set of all non-top elements of `Papers.arxiv_2401_16210.IntersectionLattice F`. -/
noncomputable def nonTopElems (F : Finset (Set α)) :
    Finset (IntersectionLattice F) :=
  let : DecidableEq (IntersectionLattice F) := Classical.decEq _
  Finset.univ.erase (⊤ : IntersectionLattice F)

/-- Membership characterization for `Papers.arxiv_2401_16210.nonTopElems`. -/
@[simp, grind =]
theorem mem_nonTopElems {U : IntersectionLattice F} :
    U ∈ nonTopElems F ↔ U ≠ ⊤ := by
  classical
  simp [nonTopElems]

/-- The top element does not belong to `Papers.arxiv_2401_16210.nonTopElems F`. -/
theorem top_notMem_nonTopElems (F : Finset (Set α)) :
    (⊤ : IntersectionLattice F) ∉ nonTopElems F := by
  simp

/-- **Möbius inclusion–exclusion for measures on the ambient set**: for a non-trivial finite set
family $\mathcal{F}$ and a measure $\xi$ on $2^{\alpha}$ with $\xi(\bigcup \mathcal{F}) < \infty$,
$\xi(\bigcup \mathcal{F}) = -\sum_{U \in \mathbb{L}_{\mathcal{F}} \setminus \{\top\}}
\mu_{\mathbb{L}_{\mathcal{F}}}(U, \top)\,\xi(U)$. -/
theorem measureReal_sUnion_eq_neg_sum_mu (hF : IsNonTrivialFamily F)
    (ξ : @MeasureTheory.Measure α ⊤) (hfin : ξ (⋃₀ (F : Set (Set α))) ≠ ⊤) :
    ξ.real (⋃₀ (F : Set (Set α))) =
      - ∑ U ∈ nonTopElems F, (posetMu U ⊤ : ℝ) * ξ.real U.1 := by
  classical
  let : MeasurableSpace α := ⊤
  let f : IntersectionLattice F → ℝ := fun U ↦ ξ.real (minFiber F U)
  let g : IntersectionLattice F → ℝ := fun U ↦ ξ.real U.1
  have hfg : ∀ U : IntersectionLattice F, g U = ∑ U' ∈ Finset.Iic U, f U' := by
    intro U
    change ξ.real U.1 = ∑ U' ∈ Finset.Iic U, ξ.real (minFiber F U')
    rw [biUnion_Iic_minFiber_eq U]
    exact MeasureTheory.measureReal_biUnion_finset
      ((pairwiseDisjoint_minFiber F).subset (Set.subset_univ _))
      (fun _ _ ↦ trivial)
      (fun U' _ ↦ MeasureTheory.measure_ne_top_of_subset (minFiber_subset_sUnion U') hfin)
  have hinv := (moebius_inversion_finite_real f g).1 hfg ⊤
  have hf_top : f ⊤ = 0 := by
    change ξ.real (minFiber F ⊤) = 0
    rw [minFiber_top_eq_empty hF, MeasureTheory.measureReal_empty]
  have hIic : Finset.Iic (⊤ : IntersectionLattice F) = insert ⊤ (nonTopElems F) := by
    ext U
    simp [em]
  rw [hf_top, hIic, Finset.sum_insert (top_notMem_nonTopElems F), posetMu_self, Int.cast_one,
    one_mul] at hinv
  change 0 = ξ.real (⋃₀ (F : Set (Set α))) +
    ∑ U ∈ nonTopElems F, (posetMu U ⊤ : ℝ) * ξ.real U.1 at hinv
  exact eq_neg_of_add_eq_zero_left hinv.symm

/-- **Möbius inclusion–exclusion for finite measures on $2^{\hat{1}}$**: for a non-trivial finite
set family $\mathcal{F}$ and a finite measure $\xi$ on $2^{\bigcup \mathcal{F}}$,
$\xi(\hat{1}) = -\sum_{U \in \mathbb{L}_{\mathcal{F}} \setminus \{\top\}}
\mu_{\mathbb{L}_{\mathcal{F}}}(U, \top)\,\xi(U)$. -/
theorem measureReal_univ_eq_neg_sum_mu_top (hF : IsNonTrivialFamily F)
    (ξ : @MeasureTheory.Measure ↥(⋃₀ (F : Set (Set α))) ⊤)
    [MeasureTheory.IsFiniteMeasure ξ] :
    ξ.real Set.univ =
      - ∑ U ∈ nonTopElems F,
          (posetMu U ⊤ : ℝ) * ξ.real {x : ↥(⋃₀ (F : Set (Set α))) | x.1 ∈ U.1} := by
  let : MeasurableSpace ↥(⋃₀ (F : Set (Set α))) := ⊤
  let : MeasurableSpace α := ⊤
  have hmeas : Measurable (Subtype.val : ↥(⋃₀ (F : Set (Set α))) → α) := fun _ _ ↦ trivial
  let ν : @MeasureTheory.Measure α ⊤ := ξ.map Subtype.val
  have hpre_sUnion : Subtype.val ⁻¹' (⋃₀ (F : Set (Set α))) =
      (Set.univ : Set ↥(⋃₀ (F : Set (Set α)))) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact x.2
  have hfin : ν (⋃₀ (F : Set (Set α))) ≠ ⊤ := by
    dsimp only [ν]
    rw [MeasureTheory.Measure.map_apply hmeas trivial, hpre_sUnion]
    exact MeasureTheory.measure_ne_top ξ Set.univ
  have hmain := measureReal_sUnion_eq_neg_sum_mu hF ν hfin
  have hleft : ν.real (⋃₀ (F : Set (Set α))) = ξ.real Set.univ := by
    dsimp only [ν]
    rw [MeasureTheory.map_measureReal_apply hmeas trivial, hpre_sUnion]
  rw [hleft] at hmain
  rw [hmain]
  congr 1
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  dsimp only [ν]
  rw [MeasureTheory.map_measureReal_apply hmeas trivial]
  rfl

end InclusionExclusion

/-! ### 7. Non-trivial and non-cancelling intersections -/

section NtiNci

variable {α : Type*} {F : Finset (Set α)}

/-- The finite set $\mathrm{NTI}(\mathbb{L}_{\mathcal{F}}) = \{U \in \mathbb{L}_{\mathcal{F}} \mid
U \neq \hat{1}\}$ of non-trivial intersections of $\mathcal{F}$. -/
noncomputable def nti (F : Finset (Set α)) : Finset (Set α) :=
  (nonTopElems F).map ⟨Subtype.val, Subtype.val_injective⟩

/-- The finite set $\mathrm{NCI}(\mathbb{L}_{\mathcal{F}}) = \{U \in \mathbb{L}_{\mathcal{F}} \mid
U \neq \hat{1} \land \mu_{\mathbb{L}_{\mathcal{F}}}(U, \hat{1}) \neq 0\}$ of non-cancelling,
non-trivial intersections of $\mathcal{F}$. -/
noncomputable def nci (F : Finset (Set α)) : Finset (Set α) :=
  ((nonTopElems F).filter fun U ↦ posetMu U ⊤ ≠ 0).map ⟨Subtype.val, Subtype.val_injective⟩

/-- Membership characterization for `Papers.arxiv_2401_16210.nti`. -/
@[simp, grind =]
theorem mem_nti_iff {U : Set α} :
    U ∈ nti F ↔ U ∈ intersectionLatticeCarrier F ∧ U ≠ ⋃₀ (F : Set (Set α)) := by
  simp only [nti, Finset.mem_map, mem_nonTopElems, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨V, hV, rfl⟩
    exact ⟨V.2, fun h ↦ hV (Subtype.ext h)⟩
  · rintro ⟨hU, hne⟩
    exact ⟨⟨U, hU⟩, fun h ↦ hne (congrArg Subtype.val h), rfl⟩

/-- Membership characterization for `Papers.arxiv_2401_16210.nci`. -/
@[simp, grind =]
theorem mem_nci_iff {U : Set α} :
    U ∈ nci F ↔
      ∃ hU : U ∈ intersectionLatticeCarrier F,
        U ≠ ⋃₀ (F : Set (Set α)) ∧ posetMu (⟨U, hU⟩ : IntersectionLattice F) ⊤ ≠ 0 := by
  simp only [nci, Finset.mem_map, Finset.mem_filter, mem_nonTopElems,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨V, ⟨hV, hmu⟩, rfl⟩
    exact ⟨V.2, fun h ↦ hV (Subtype.ext h), hmu⟩
  · rintro ⟨hU, hne, hmu⟩
    exact ⟨⟨U, hU⟩, ⟨fun h ↦ hne (congrArg Subtype.val h), hmu⟩, rfl⟩

/-- Subtype-level membership characterization for `Papers.arxiv_2401_16210.nti`. -/
theorem coe_mem_nti_iff {U : IntersectionLattice F} : U.1 ∈ nti F ↔ U ≠ ⊤ := by
  rw [mem_nti_iff, and_iff_right U.2]
  exact ⟨fun h heq ↦ h (congrArg Subtype.val heq), fun h heq ↦ h (Subtype.ext heq)⟩

/-- Subtype-level membership characterization for `Papers.arxiv_2401_16210.nci`. -/
theorem coe_mem_nci_iff {U : IntersectionLattice F} :
    U.1 ∈ nci F ↔ U ≠ ⊤ ∧ posetMu U ⊤ ≠ 0 := by
  rw [mem_nci_iff]
  constructor
  · rintro ⟨_, hne, hmu⟩
    exact ⟨fun heq ↦ hne (congrArg Subtype.val heq), hmu⟩
  · rintro ⟨hne, hmu⟩
    exact ⟨U.2, fun heq ↦ hne (Subtype.ext heq), hmu⟩

/-- Every non-cancelling intersection is a non-trivial intersection:
$\mathrm{NCI}(\mathbb{L}_{\mathcal{F}}) \subseteq \mathrm{NTI}(\mathbb{L}_{\mathcal{F}})$. -/
theorem nci_subset_nti (F : Finset (Set α)) : nci F ⊆ nti F := by
  intro U hU
  obtain ⟨hmem, hne, _⟩ := mem_nci_iff.1 hU
  exact mem_nti_iff.2 ⟨hmem, hne⟩

/-- The union $\bigcup \mathcal{F}$ does not belong to `Papers.arxiv_2401_16210.nti F`. -/
theorem sUnion_notMem_nti (F : Finset (Set α)) :
    ⋃₀ (F : Set (Set α)) ∉ nti F := by
  simp

/-- The union $\bigcup \mathcal{F}$ does not belong to `Papers.arxiv_2401_16210.nci F`. -/
theorem sUnion_notMem_nci (F : Finset (Set α)) :
    ⋃₀ (F : Set (Set α)) ∉ nci F :=
  fun h ↦ sUnion_notMem_nti F (nci_subset_nti F h)

/-- Every member of a non-trivial set family belongs to `Papers.arxiv_2401_16210.nti F`. -/
theorem mem_nti_of_mem_of_isNonTrivial (hF : IsNonTrivialFamily F) {X : Set α} (hX : X ∈ F) :
    X ∈ nti F :=
  mem_nti_iff.2 ⟨mem_intersectionLatticeCarrier_of_mem hX, hF.2 X hX⟩

end NtiNci

/-! ### 8. Boolean-lattice superset Möbius inversion -/

section BooleanInversion

/-- **Boolean superset Möbius inversion (real-valued)**: for any finite type `S` and functions
$f, g : \mathrm{Finset}\, S \to \mathbb{R}$,
$g(X) = \sum_{X \subseteq X'} f(X')$ holds for all $X$ if and only if
$f(X) = \sum_{X \subseteq X'} (-1)^{|X'| - |X|} g(X')$ holds for all $X$. -/
theorem boolean_superset_moebius_inversion_real {S : Type*} [Fintype S] [DecidableEq S]
    (f g : Finset S → ℝ) :
    (∀ X : Finset S, g X = ∑ X' ∈ Finset.Ici X, f X') ↔
      (∀ X : Finset S, f X = ∑ X' ∈ Finset.Ici X, (-1 : ℝ) ^ (X'.card - X.card) * g X') := by
  have h := Finset.superset_moebius_inversion_iff (Finset.univ : Finset S) f g
  have hlhs : (∀ s ⊆ (Finset.univ : Finset S), g s = ∑ t ∈ Finset.Icc s Finset.univ, f t) ↔
      (∀ X : Finset S, g X = ∑ X' ∈ Finset.Ici X, f X') := by
    simp [Finset.Ici_eq_Icc, Finset.subset_univ]
  have hrhs : (∀ s ⊆ (Finset.univ : Finset S),
        f s = ∑ t ∈ Finset.Icc s Finset.univ, (-1 : ℤ) ^ (t.card - s.card) • g t) ↔
      (∀ X : Finset S, f X = ∑ X' ∈ Finset.Ici X, (-1 : ℝ) ^ (X'.card - X.card) * g X') := by
    simp [Finset.Ici_eq_Icc, Finset.subset_univ, zsmul_eq_mul]
  exact hlhs.symm.trans (h.trans hrhs)

end BooleanInversion

end

end Papers.arxiv_2401_16210
