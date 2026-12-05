module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antoine Amarilli, Mikaël Monet, Dan Suciu, "The Non-Cancelling Intersections Conjecture",
arXiv:2401.16210, https://arxiv.org/abs/2401.16210. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Real
public import Papers.arxiv_2401_16210.DotAlgebra
public import Papers.arxiv_2401_16210.IntersectionLattice

import PaperLib.Combinatorics.Enumerative.IncidenceAlgebra
import PaperLib.Order.MobiusInversion.Inversion

/-!
# Union Lattices, Non-Cancelling Unions, and Equivalence of $\mathrm{NCI}$ and $\mathrm{NCU}$

This module formalizes the Non-Cancelling Intersections ($\mathrm{NCI}$) conjecture, co-trivial
and non-co-trivial set families, union lattices $\mathbb{U}_{\mathcal{F}}$, the union-form
inclusion–exclusion formula, the Non-Cancelling Unions ($\mathrm{NCU}$) conjecture, set-family
duality $\mathrm{dual}_{\mathcal{F}}$ and order-reversing isomorphism
$\mathbb{L}_{\mathcal{F}} \simeq (\mathbb{U}_{\mathrm{dual}_{\mathcal{F}}(\mathcal{F})})^op$,
and the full equivalence between the $\mathrm{NCI}$ and $\mathrm{NCU}$ conjectures from
`conj.tex` (`arXiv:2401.16210`).

## Main declarations

- `Papers.arxiv_2401_16210.NonCancellingIntersectionsConjecture`: the $\mathrm{NCI}$ conjecture
  (`conj:general`).
- `Papers.arxiv_2401_16210.IsCoNonTrivialFamily`, `Papers.arxiv_2401_16210.familyUnion`,
  `Papers.arxiv_2401_16210.unionLatticeCarrier`,
  `Papers.arxiv_2401_16210.UnionLattice`: non-co-trivial finite set families and the union lattice
  $\mathbb{U}_{\mathcal{F}}$ equipped with `OrderTop`, `OrderBot`, `BoundedOrder`,
  `SemilatticeSup`, `Lattice`, and `LocallyFiniteOrder` instances.
- `Papers.arxiv_2401_16210.nonBotElems`,
  `Papers.arxiv_2401_16210.measureReal_sInter_eq_neg_sum_mu`,
`Papers.arxiv_2401_16210.measureReal_sInter_eq_neg_sum_mu_top`: union-form Möbius
  inclusion–exclusion formula.
- `Papers.arxiv_2401_16210.ncu`, `Papers.arxiv_2401_16210.NonCancellingUnionsConjecture`:
  non-cancelling unions
  $\mathrm{NCU}(L)$ and the $\mathrm{NCU}$ conjecture (`conj:ncu`).
- `Papers.arxiv_2401_16210.familyDual`, `Papers.arxiv_2401_16210.orderIsoUnionLatticeDual`,
  `Papers.arxiv_2401_16210.unionLatticeOrderIsoDual`:
  set-family complementation duality (`def:dual`, `fact:compl`).
- `Papers.arxiv_2401_16210.nonCancellingIntersectionsConjecture_iff_nonCancellingUnionsConjecture`
  : full equivalence $\mathrm{NCI} \leftrightarrow \mathrm{NCU}$ proved via a fresh-element lifting
  construction avoiding the base-case gap of the appendix sketch.

## Source correspondence

Source file: `conj.tex` (`arXiv:2401.16210`):

- `\label{conj:general}`: `Papers.arxiv_2401_16210.NonCancellingIntersectionsConjecture`.
- Section 3 ("Dual version: non-cancelling unions conjecture"):
  `Papers.arxiv_2401_16210.IsCoNonTrivialFamily`,
`Papers.arxiv_2401_16210.familyUnion`, `Papers.arxiv_2401_16210.unionLatticeCarrier`,
  `Papers.arxiv_2401_16210.UnionLattice`,
`Papers.arxiv_2401_16210.UnionLattice.bot_ne_top_of_isCoNonTrivial`,
  `Papers.arxiv_2401_16210.nonBotElems`,
`Papers.arxiv_2401_16210.measureReal_sInter_eq_neg_sum_mu`,
  `Papers.arxiv_2401_16210.measureReal_sInter_eq_neg_sum_mu_top`,
  `Papers.arxiv_2401_16210.ncu`, `Papers.arxiv_2401_16210.NonCancellingUnionsConjecture`.
- `\label{def:dual}`: `Papers.arxiv_2401_16210.familyDual`,
  `Papers.arxiv_2401_16210.isCoNonTrivialFamily_familyDual_iff`,
  `Papers.arxiv_2401_16210.isNonTrivialFamily_familyDual_iff`.
- `\label{fact:compl}`: `Papers.arxiv_2401_16210.orderIsoUnionLatticeDual`,
  `Papers.arxiv_2401_16210.unionLatticeOrderIsoDual`.
- Appendix A:
`Papers.arxiv_2401_16210.nonCancellingIntersectionsConjecture_iff_nonCancellingUnionsConjecture`.

## Formalization Notes

In `conj.tex` Appendix A (`\label{apx:conj}`, proof sketch of equivalence between
`\label{conj:general}` and `\label{conj:ncu}`), defining
$L' = \mathbb{U}_{\mathrm{dual}_{\mathcal{F}}(\mathcal{F})}$ yields $\hat{0}_{L'} = \emptyset$,
so $\hat{0}_{L'} \in \bullet(\mathrm{NCU}(L'))$ holds trivially and the claimed inductive
invariant $\mathrm{dual}_{\mathcal{F}}(R) \in \bullet(\mathrm{NCI}(L))$ for all
$R \in \bullet(\mathrm{NCU}(L'))$ presupposes $\hat{1}_L \in \bullet(\mathrm{NCI}(L))$ at its
base case $R = \emptyset$. Symmetrically, in the reverse direction for
$L = \mathbb{U}_{\mathcal{F}}$, $\mathrm{dual}_{\mathcal{F}}(\emptyset) = \hat{1}_L$ need not
belong to $\bullet(\mathrm{NCU}(L))$. The equivalence itself holds and is proved cleanly via a
fresh-element lifting construction (`Option α`).
-/

namespace Papers.arxiv_2401_16210

public section

/-! ### 1. The Non-Cancelling Intersections ($\mathrm{NCI}$) Conjecture -/

section NCIConjecture

universe u in
/-- **The Non-Cancelling Intersections ($\mathrm{NCI}$) Conjecture (Formulation I)**: for every
non-trivial finite set family $\mathcal{F}$, the union $\hat{1}_{\mathbb{L}_{\mathcal{F}}} =
\bigcup \mathcal{F}$ belongs to the partial dot-algebra generated by the non-cancelling
intersections $\mathrm{NCI}(\mathbb{L}_{\mathcal{F}})$. -/
def NonCancellingIntersectionsConjecture : Prop :=
  ∀ {α : Type u} {F : Finset (Set α)},
    IsNonTrivialFamily F → MemDotAlgebra (nci F : Set (Set α)) (⋃₀ (F : Set (Set α)))

universe u in
theorem nonCancellingIntersectionsConjecture_def :
    NonCancellingIntersectionsConjecture.{u} ↔
      ∀ {α : Type u} {F : Finset (Set α)},
        IsNonTrivialFamily F → MemDotAlgebra (nci F : Set (Set α)) (⋃₀ (F : Set (Set α))) :=
  Iff.rfl

end NCIConjecture

/-! ### 2. Non-co-trivial families and union lattices -/

section CoNonTrivialFamily

variable {α : Type*} {F : Finset (Set α)}

/-- A finite set family $\mathcal{F}$ is *non-co-trivial* if it is nonempty and no member
$X \in \mathcal{F}$ equals the intersection $\bigcap \mathcal{F}$. -/
def IsCoNonTrivialFamily (F : Finset (Set α)) : Prop :=
  F.Nonempty ∧ ∀ X ∈ F, X ≠ ⋂₀ (F : Set (Set α))

theorem isCoNonTrivialFamily_iff :
    IsCoNonTrivialFamily F ↔ F.Nonempty ∧ ∀ X ∈ F, X ≠ ⋂₀ (F : Set (Set α)) :=
  Iff.rfl

theorem IsCoNonTrivialFamily.nonempty (hF : IsCoNonTrivialFamily F) : F.Nonempty :=
  hF.1

theorem IsCoNonTrivialFamily.ne_sInter (hF : IsCoNonTrivialFamily F) {X : Set α} (hX : X ∈ F) :
    X ≠ ⋂₀ (F : Set (Set α)) :=
  hF.2 X hX

theorem IsCoNonTrivialFamily.sInter_ssubset (hF : IsCoNonTrivialFamily F) {X : Set α}
    (hX : X ∈ F) : ⋂₀ (F : Set (Set α)) ⊂ X :=
  ssubset_iff_subset_ne.2 ⟨Set.sInter_subset_of_mem hX, (hF.2 X hX).symm⟩

theorem IsCoNonTrivialFamily.sInter_ssubset_sUnion (hF : IsCoNonTrivialFamily F) :
    ⋂₀ (F : Set (Set α)) ⊂ ⋃₀ (F : Set (Set α)) := by
  obtain ⟨X, hX⟩ := hF.1
  exact ssubset_of_ssubset_of_subset (hF.sInter_ssubset hX) (Set.subset_sUnion_of_mem hX)

end CoNonTrivialFamily

section FamilyUnion

variable {α : Type*} {F T T₁ T₂ : Finset (Set α)}

/-- For a subfamily $\mathcal{T}$ of a finite set family $\mathcal{F}$, the union
$R_{\mathcal{T}} = \bigcup \mathcal{T}$ when $\mathcal{T}$ is nonempty, and
$R_{\emptyset} = \bigcap \mathcal{F}$ when $\mathcal{T} = \emptyset$. -/
noncomputable def familyUnion (F T : Finset (Set α)) : Set α :=
  if T = ∅ then ⋂₀ (F : Set (Set α)) else ⋃₀ (T : Set (Set α))

theorem familyUnion_def (F T : Finset (Set α)) :
    familyUnion F T = if T = ∅ then ⋂₀ (F : Set (Set α)) else ⋃₀ (T : Set (Set α)) := by
  rw [familyUnion]

@[simp, grind =]
theorem familyUnion_empty (F : Finset (Set α)) :
    familyUnion F ∅ = ⋂₀ (F : Set (Set α)) :=
  ite_eq_left rfl

theorem familyUnion_of_nonempty (F : Finset (Set α)) (hT : T.Nonempty) :
    familyUnion F T = ⋃₀ (T : Set (Set α)) :=
  ite_eq_right hT.ne_empty

@[simp, grind =]
theorem familyUnion_singleton (F : Finset (Set α)) (X : Set α) :
    familyUnion F {X} = X := by
  rw [familyUnion_of_nonempty F (Finset.singleton_nonempty X), Finset.coe_singleton,
    Set.sUnion_singleton]

theorem sInter_subset_familyUnion (hT : T ⊆ F) :
    ⋂₀ (F : Set (Set α)) ⊆ familyUnion F T := by
  by_cases h : T = ∅
  · rw [h, familyUnion_empty]
  · obtain ⟨X, hX⟩ := Finset.nonempty_iff_ne_empty.2 h
    rw [familyUnion_of_nonempty F ⟨X, hX⟩]
    exact (Set.sInter_subset_of_mem (hT hX)).trans (Set.subset_sUnion_of_mem hX)

theorem familyUnion_mono (h₁₂ : T₁ ⊆ T₂) (h₂ : T₂ ⊆ F) :
    familyUnion F T₁ ⊆ familyUnion F T₂ := by
  by_cases h₁ : T₁ = ∅
  · rw [h₁, familyUnion_empty]
    exact sInter_subset_familyUnion h₂
  · have hT₁ : T₁.Nonempty := Finset.nonempty_iff_ne_empty.2 h₁
    have hT₂ : T₂.Nonempty := hT₁.mono h₁₂
    rw [familyUnion_of_nonempty F hT₁, familyUnion_of_nonempty F hT₂]
    exact Set.sUnion_subset_sUnion (Finset.coe_subset.2 h₁₂)

theorem familyUnion_subset_familyUnion_self (hT : T ⊆ F) :
    familyUnion F T ⊆ familyUnion F F :=
  familyUnion_mono hT Finset.Subset.rfl

theorem familyUnion_subset_sUnion (hF : F.Nonempty) (hT : T ⊆ F) :
    familyUnion F T ⊆ ⋃₀ (F : Set (Set α)) := by
  rw [← familyUnion_of_nonempty F hF]
  exact familyUnion_subset_familyUnion_self hT

theorem familyUnion_union [DecidableEq (Set α)] (h₁ : T₁ ⊆ F) (h₂ : T₂ ⊆ F) :
    familyUnion F (T₁ ∪ T₂) = familyUnion F T₁ ∪ familyUnion F T₂ := by
  by_cases hT₁ : T₁ = ∅
  · subst hT₁
    rw [Finset.empty_union, familyUnion_empty,
      Set.union_eq_right.2 (sInter_subset_familyUnion h₂)]
  · by_cases hT₂ : T₂ = ∅
    · subst hT₂
      rw [Finset.union_empty, familyUnion_empty,
        Set.union_eq_left.2 (sInter_subset_familyUnion h₁)]
    · have hne₁ : T₁.Nonempty := Finset.nonempty_iff_ne_empty.2 hT₁
      have hne₂ : T₂.Nonempty := Finset.nonempty_iff_ne_empty.2 hT₂
      rw [familyUnion_of_nonempty F (hne₁.mono Finset.subset_union_left),
        familyUnion_of_nonempty F hne₁, familyUnion_of_nonempty F hne₂,
        Finset.coe_union, Set.sUnion_union]

end FamilyUnion

section UnionLatticeDef

variable {α : Type*} {F : Finset (Set α)}

/-- The finite carrier $\{R_{\mathcal{T}} \mid \mathcal{T} \subseteq \mathcal{F}\}$ of the
union lattice $\mathbb{U}_{\mathcal{F}}$. -/
noncomputable def unionLatticeCarrier (F : Finset (Set α)) : Finset (Set α) :=
  let : DecidableEq (Set α) := Classical.decEq _
  F.powerset.image (familyUnion F)

theorem mem_unionLatticeCarrier {U : Set α} :
    U ∈ unionLatticeCarrier F ↔ ∃ T ⊆ F, familyUnion F T = U := by
  classical
  simp [unionLatticeCarrier]

@[simp]
theorem sInter_mem_unionLatticeCarrier (F : Finset (Set α)) :
    ⋂₀ (F : Set (Set α)) ∈ unionLatticeCarrier F :=
  mem_unionLatticeCarrier.2 ⟨∅, Finset.empty_subset F, familyUnion_empty F⟩

theorem familyUnion_mem_unionLatticeCarrier {T : Finset (Set α)} (hT : T ⊆ F) :
    familyUnion F T ∈ unionLatticeCarrier F :=
  mem_unionLatticeCarrier.2 ⟨T, hT, rfl⟩

theorem mem_unionLatticeCarrier_of_mem {X : Set α} (hX : X ∈ F) :
    X ∈ unionLatticeCarrier F :=
  mem_unionLatticeCarrier.2 ⟨{X}, Finset.singleton_subset_iff.2 hX, familyUnion_singleton F X⟩

theorem union_mem_unionLatticeCarrier {U V : Set α}
    (hU : U ∈ unionLatticeCarrier F) (hV : V ∈ unionLatticeCarrier F) :
    U ∪ V ∈ unionLatticeCarrier F := by
  classical
  obtain ⟨T₁, hT₁, rfl⟩ := mem_unionLatticeCarrier.1 hU
  obtain ⟨T₂, hT₂, rfl⟩ := mem_unionLatticeCarrier.1 hV
  exact mem_unionLatticeCarrier.2 ⟨T₁ ∪ T₂, Finset.union_subset hT₁ hT₂, familyUnion_union hT₁ hT₂⟩

theorem sInter_subset_of_mem_unionLatticeCarrier {U : Set α} (hU : U ∈ unionLatticeCarrier F) :
    ⋂₀ (F : Set (Set α)) ⊆ U := by
  obtain ⟨T, hT, rfl⟩ := mem_unionLatticeCarrier.1 hU
  exact sInter_subset_familyUnion hT

theorem subset_familyUnion_self_of_mem_unionLatticeCarrier {U : Set α}
    (hU : U ∈ unionLatticeCarrier F) : U ⊆ familyUnion F F := by
  obtain ⟨T, hT, rfl⟩ := mem_unionLatticeCarrier.1 hU
  exact familyUnion_subset_familyUnion_self hT

theorem subset_sUnion_of_mem_unionLatticeCarrier (hF : F.Nonempty) {U : Set α}
    (hU : U ∈ unionLatticeCarrier F) : U ⊆ ⋃₀ (F : Set (Set α)) := by
  rw [← familyUnion_of_nonempty F hF]
  exact subset_familyUnion_self_of_mem_unionLatticeCarrier hU

/-- The union lattice $\mathbb{U}_{\mathcal{F}}$ of a finite set family $\mathcal{F}$,
ordered by set inclusion. -/
abbrev UnionLattice (F : Finset (Set α)) :=
  {U : Set α // U ∈ unionLatticeCarrier F}

/-- The top element of `Papers.arxiv_2401_16210.UnionLattice F` is $R_{\mathcal{F}}$. -/
noncomputable instance instOrderTopUnionLattice (F : Finset (Set α)) :
    OrderTop (UnionLattice F) where
  top := ⟨familyUnion F F, familyUnion_mem_unionLatticeCarrier Finset.Subset.rfl⟩
  le_top U := subset_familyUnion_self_of_mem_unionLatticeCarrier U.2

/-- The bottom element of `Papers.arxiv_2401_16210.UnionLattice F` is $\bigcap \mathcal{F}$. -/
noncomputable instance instOrderBotUnionLattice (F : Finset (Set α)) :
    OrderBot (UnionLattice F) where
  bot := ⟨⋂₀ (F : Set (Set α)), sInter_mem_unionLatticeCarrier F⟩
  bot_le U := sInter_subset_of_mem_unionLatticeCarrier U.2

/-- `Papers.arxiv_2401_16210.UnionLattice F` is a bounded order. -/
noncomputable instance instBoundedOrderUnionLattice (F : Finset (Set α)) :
    BoundedOrder (UnionLattice F) where
  __ := instOrderTopUnionLattice F
  __ := instOrderBotUnionLattice F

/-- `Papers.arxiv_2401_16210.UnionLattice F` is a join semilattice whose join is set union. -/
noncomputable instance instSemilatticeSupUnionLattice (F : Finset (Set α)) :
    SemilatticeSup (UnionLattice F) where
  __ := Subtype.partialOrder (· ∈ unionLatticeCarrier F)
  sup U V := ⟨U.1 ∪ V.1, union_mem_unionLatticeCarrier U.2 V.2⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ h₁ h₂ := Set.union_subset h₁ h₂

/-- `Papers.arxiv_2401_16210.UnionLattice F` is a lattice, with meet `U ⊓ V` given by the finite
join of all
common lower bounds of `U` and `V`. -/
noncomputable instance instLatticeUnionLattice (F : Finset (Set α)) :
    Lattice (UnionLattice F) where
  __ := instSemilatticeSupUnionLattice F
  inf U V :=
    let : DecidablePred fun W : UnionLattice F ↦ W ≤ U ∧ W ≤ V := Classical.decPred _
    (Finset.univ.filter fun W : UnionLattice F ↦ W ≤ U ∧ W ≤ V).sup'
      ⟨⊥, Finset.mem_filter.2 ⟨Finset.mem_univ _, bot_le, bot_le⟩⟩ id
  inf_le_left U V := by
    let : DecidablePred fun W : UnionLattice F ↦ W ≤ U ∧ W ≤ V := Classical.decPred _
    exact Finset.sup'_le _ _ fun W hW ↦ (Finset.mem_filter.1 hW).2.1
  inf_le_right U V := by
    let : DecidablePred fun W : UnionLattice F ↦ W ≤ U ∧ W ≤ V := Classical.decPred _
    exact Finset.sup'_le _ _ fun W hW ↦ (Finset.mem_filter.1 hW).2.2
  le_inf W U V hWU hWV := by
    let : DecidablePred fun X : UnionLattice F ↦ X ≤ U ∧ X ≤ V := Classical.decPred _
    exact Finset.le_sup' id (Finset.mem_filter.2 ⟨Finset.mem_univ W, hWU, hWV⟩)

/-- `Papers.arxiv_2401_16210.UnionLattice F` is a locally finite order (being finite). -/
noncomputable instance instLocallyFiniteOrderUnionLattice (F : Finset (Set α)) :
    LocallyFiniteOrder (UnionLattice F) :=
  let : DecidableLE (UnionLattice F) := Classical.decRel _
  let : DecidableLT (UnionLattice F) := Classical.decRel _
  Fintype.toLocallyFiniteOrder

@[simp]
theorem UnionLattice.bot_val (F : Finset (Set α)) :
    ((⊥ : UnionLattice F) : Set α) = ⋂₀ (F : Set (Set α)) :=
  rfl

@[simp]
theorem UnionLattice.top_val (F : Finset (Set α)) :
    ((⊤ : UnionLattice F) : Set α) = familyUnion F F :=
  rfl

theorem UnionLattice.top_val_of_nonempty (hF : F.Nonempty) :
    ((⊤ : UnionLattice F) : Set α) = ⋃₀ (F : Set (Set α)) :=
  familyUnion_of_nonempty F hF

@[simp, grind =]
theorem UnionLattice.sup_val (U V : UnionLattice F) :
    ((U ⊔ V : UnionLattice F) : Set α) = U.1 ∪ V.1 :=
  rfl

theorem UnionLattice.bot_ne_top_of_isCoNonTrivial (hF : IsCoNonTrivialFamily F) :
    (⊥ : UnionLattice F) ≠ ⊤ := by
  intro h
  have hval := congrArg Subtype.val h
  rw [UnionLattice.bot_val, UnionLattice.top_val_of_nonempty hF.1] at hval
  exact hF.sInter_ssubset_sUnion.ne hval

end UnionLatticeDef

/-! ### 3. Union inclusion–exclusion, $\mathrm{NCU}(L)$, and the $\mathrm{NCU}$ Conjecture -/

section UnionInclusionExclusion

variable {α : Type*} {F : Finset (Set α)}

/-- The greatest element of `Papers.arxiv_2401_16210.UnionLattice F` avoiding `x`, namely
$R_{\{X \in \mathcal{F} \mid x \notin X\}}$. -/
noncomputable def maxAvoiding (F : Finset (Set α)) (x : α) : UnionLattice F :=
  let : DecidablePred fun X : Set α ↦ x ∉ X := Classical.decPred _
  ⟨familyUnion F (F.filter fun X ↦ x ∉ X),
    familyUnion_mem_unionLatticeCarrier (Finset.filter_subset _ F)⟩

theorem maxAvoiding_val (F : Finset (Set α)) (x : α) [DecidablePred fun X : Set α ↦ x ∉ X] :
    (maxAvoiding F x : Set α) = familyUnion F (F.filter fun X ↦ x ∉ X) := by
  classical
  dsimp only [maxAvoiding]
  congr 1
  ext X
  simp

theorem notMem_maxAvoiding {x : α} (hx : x ∉ ⋂₀ (F : Set (Set α))) :
    x ∉ (maxAvoiding F x).1 := by
  classical
  rw [Set.mem_sInter] at hx
  push Not at hx
  obtain ⟨X, hXF, hxX⟩ := hx
  have hne : (F.filter fun Y : Set α ↦ x ∉ Y).Nonempty :=
    ⟨X, Finset.mem_filter.2 ⟨hXF, hxX⟩⟩
  rw [maxAvoiding_val F x, familyUnion_of_nonempty F hne, Set.mem_sUnion]
  rintro ⟨Y, hY, hxY⟩
  exact (Finset.mem_filter.1 (Finset.mem_coe.1 hY)).2 hxY

theorem le_maxAvoiding_iff {x : α} (hx : x ∉ ⋂₀ (F : Set (Set α))) (U : UnionLattice F) :
    U ≤ maxAvoiding F x ↔ x ∉ U.1 := by
  classical
  constructor
  · intro hle hxU
    exact notMem_maxAvoiding hx (hle hxU)
  · intro hxU
    obtain ⟨T, hTF, hTU⟩ := mem_unionLatticeCarrier.1 U.2
    change U.1 ⊆ (maxAvoiding F x).1
    rw [maxAvoiding_val F x, ← hTU]
    by_cases hT : T = ∅
    · rw [hT, familyUnion_empty]
      exact sInter_subset_familyUnion (Finset.filter_subset _ F)
    · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.2 hT
      have hsub : T ⊆ F.filter fun X : Set α ↦ x ∉ X := by
        intro X hXT
        refine Finset.mem_filter.2 ⟨hTF hXT, fun hxX ↦ hxU ?_⟩
        rw [← hTU, familyUnion_of_nonempty F hTne]
        exact Set.subset_sUnion_of_mem hXT hxX
      exact familyUnion_mono hsub (Finset.filter_subset _ F)

theorem maxAvoiding_ne_bot (hF : IsCoNonTrivialFamily F) {x : α}
    (hx : x ∉ ⋂₀ (F : Set (Set α))) : maxAvoiding F x ≠ ⊥ := by
  have hx' := hx
  rw [Set.mem_sInter] at hx'
  push Not at hx'
  obtain ⟨X, hXF, hxX⟩ := hx'
  let UX : UnionLattice F := ⟨X, mem_unionLatticeCarrier_of_mem hXF⟩
  have hle : UX ≤ maxAvoiding F x := (le_maxAvoiding_iff hx UX).2 hxX
  intro hbot
  rw [hbot, le_bot_iff] at hle
  exact hF.2 X hXF (congrArg Subtype.val hle)

/-- The fiber $\{x \in \bigcup \mathcal{F} \setminus \bigcap \mathcal{F} \mid
\mathrm{maxAvoiding}(F, x) = U\}$ of elements missing `U` and no strictly larger element of
$\mathbb{U}_{\mathcal{F}}$. -/
def maxAvoidingFiber (F : Finset (Set α)) (U : UnionLattice F) : Set α :=
  {x ∈ ⋃₀ (F : Set (Set α)) \ ⋂₀ (F : Set (Set α)) | maxAvoiding F x = U}

@[simp, grind =]
theorem mem_maxAvoidingFiber {U : UnionLattice F} {x : α} :
    x ∈ maxAvoidingFiber F U ↔
      x ∈ ⋃₀ (F : Set (Set α)) \ ⋂₀ (F : Set (Set α)) ∧ maxAvoiding F x = U :=
  Iff.rfl

theorem maxAvoidingFiber_subset_sUnion (U : UnionLattice F) :
    maxAvoidingFiber F U ⊆ ⋃₀ (F : Set (Set α)) :=
  fun _ hx ↦ hx.1.1

theorem pairwiseDisjoint_maxAvoidingFiber (F : Finset (Set α)) :
    Set.PairwiseDisjoint (Set.univ : Set (UnionLattice F)) (maxAvoidingFiber F) := by
  intro U₁ _ U₂ _ hne
  exact Set.disjoint_left.2 fun _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)

theorem maxAvoidingFiber_bot_eq_empty (hF : IsCoNonTrivialFamily F) :
    maxAvoidingFiber F ⊥ = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ hx ↦ maxAvoiding_ne_bot hF hx.1.2 hx.2

theorem biUnion_Ici_maxAvoidingFiber_eq (U : UnionLattice F) :
    ⋃₀ (F : Set (Set α)) \ U.1 = ⋃ U' ∈ Finset.Ici U, maxAvoidingFiber F U' := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_Ici, mem_maxAvoidingFiber]
  constructor
  · rintro ⟨hxUnion, hxNotU⟩
    have hxNotInter : x ∉ ⋂₀ (F : Set (Set α)) :=
      fun hxI ↦ hxNotU (sInter_subset_of_mem_unionLatticeCarrier U.2 hxI)
    exact ⟨maxAvoiding F x, (le_maxAvoiding_iff hxNotInter U).2 hxNotU, ⟨hxUnion, hxNotInter⟩, rfl⟩
  · rintro ⟨U', hUU', ⟨hxUnion, hxNotInter⟩, hmax⟩
    exact ⟨hxUnion, (le_maxAvoiding_iff hxNotInter U).1 (hUU'.trans hmax.symm.le)⟩

/-- The finite set of all non-bottom elements of `Papers.arxiv_2401_16210.UnionLattice F`. -/
noncomputable def nonBotElems (F : Finset (Set α)) : Finset (UnionLattice F) :=
  let : DecidableEq (UnionLattice F) := Classical.decEq _
  Finset.univ.erase (⊥ : UnionLattice F)

@[simp, grind =]
theorem mem_nonBotElems {U : UnionLattice F} : U ∈ nonBotElems F ↔ U ≠ ⊥ := by
  classical
  simp [nonBotElems]

theorem bot_notMem_nonBotElems (F : Finset (Set α)) : (⊥ : UnionLattice F) ∉ nonBotElems F := by
  simp

/-- **Union-form Möbius inclusion–exclusion for measures on the ambient set**: for a
non-co-trivial finite set family $\mathcal{F}$ and a measure $\xi$ on $2^{\alpha}$ with
$\xi(\bigcup \mathcal{F}) < \infty$,
$\xi(\bigcap \mathcal{F}) = -\sum_{U \in \mathbb{U}_{\mathcal{F}} \setminus \{\bot\}}
\mu_{\mathbb{U}_{\mathcal{F}}}(\bot, U)\,\xi(U)$. -/
theorem measureReal_sInter_eq_neg_sum_mu (hF : IsCoNonTrivialFamily F)
    (ξ : @MeasureTheory.Measure α ⊤) (hfin : ξ (⋃₀ (F : Set (Set α))) ≠ ⊤) :
    ξ.real (⋂₀ (F : Set (Set α))) =
      - ∑ U ∈ nonBotElems F, (posetMu ⊥ U : ℝ) * ξ.real U.1 := by
  classical
  let : MeasurableSpace α := ⊤
  let f : UnionLattice F → ℝ := fun U ↦ ξ.real (maxAvoidingFiber F U)
  let g : UnionLattice F → ℝ := fun U ↦ ξ.real (⋃₀ (F : Set (Set α)) \ U.1)
  have hfg : ∀ U : UnionLattice F, g U = ∑ U' ∈ Finset.Ici U, f U' := by
    intro U
    change ξ.real (⋃₀ (F : Set (Set α)) \ U.1) = ∑ U' ∈ Finset.Ici U, ξ.real (maxAvoidingFiber F U')
    rw [biUnion_Ici_maxAvoidingFiber_eq U]
    exact MeasureTheory.measureReal_biUnion_finset
      ((pairwiseDisjoint_maxAvoidingFiber F).subset (Set.subset_univ _))
      (fun _ _ ↦ trivial)
      (fun U' _ ↦ MeasureTheory.measure_ne_top_of_subset (maxAvoidingFiber_subset_sUnion U') hfin)
  have hinv := IncidenceAlgebra.moebius_inversion_top_iff (α := UnionLattice F) (M := ℝ)
    (f := f) (g := g)
  have hinv_bot := hinv.1 hfg ⊥
  have hf_bot : f ⊥ = 0 := by
    change ξ.real (maxAvoidingFiber F ⊥) = 0
    rw [maxAvoidingFiber_bot_eq_empty hF, MeasureTheory.measureReal_empty]
  have hIci : Finset.Ici (⊥ : UnionLattice F) = insert ⊥ (nonBotElems F) := by
    ext U
    simp [em]
  have hg_eq : ∀ U : UnionLattice F, g U = ξ.real (⋃₀ (F : Set (Set α))) - ξ.real U.1 := by
    intro U
    dsimp only [g]
    exact MeasureTheory.measureReal_sdiff (subset_sUnion_of_mem_unionLatticeCarrier hF.1 U.2)
      trivial hfin
  have hsum_mu : ∑ U ∈ Finset.Ici (⊥ : UnionLattice F), posetMu ⊥ U = 0 := by
    have h := IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ) (⊥ : UnionLattice F) ⊤
    have hIcc : Finset.Icc (⊥ : UnionLattice F) ⊤ = Finset.Ici (⊥ : UnionLattice F) := by
      ext U
      simp
    have hbot_ne : (⊥ : UnionLattice F) ≠ ⊤ := UnionLattice.bot_ne_top_of_isCoNonTrivial hF
    rw [hIcc, ite_eq_right hbot_ne] at h
    simp_rw [posetMu_eq_mu]
    exact h
  rw [hf_bot] at hinv_bot
  simp_rw [← posetMu_eq_mu, zsmul_eq_mul] at hinv_bot
  have hsum_expand :
      ∑ U ∈ Finset.Ici (⊥ : UnionLattice F), (posetMu ⊥ U : ℝ) * g U =
        (∑ U ∈ Finset.Ici (⊥ : UnionLattice F), (posetMu ⊥ U : ℝ)) *
            ξ.real (⋃₀ (F : Set (Set α))) -
          ∑ U ∈ Finset.Ici (⊥ : UnionLattice F), (posetMu ⊥ U : ℝ) * ξ.real U.1 := by
    simp_rw [hg_eq, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have hsum_mu_real : ∑ U ∈ Finset.Ici (⊥ : UnionLattice F), (posetMu ⊥ U : ℝ) = 0 := by
    exact_mod_cast hsum_mu
  rw [hsum_expand, hsum_mu_real, zero_mul, zero_sub] at hinv_bot
  rw [hIci, Finset.sum_insert (bot_notMem_nonBotElems F), posetMu_self, Int.cast_one, one_mul,
    UnionLattice.bot_val] at hinv_bot
  linarith

/-- **Union-form Möbius inclusion–exclusion for finite measures on $2^{\hat{1}}$**: for a
non-co-trivial finite set family $\mathcal{F}$ and a finite measure $\xi$ on
$2^{\bigcup \mathcal{F}}$,
$\xi(\bigcap \mathcal{F}) = -\sum_{U \in \mathbb{U}_{\mathcal{F}} \setminus \{\bot\}}
\mu_{\mathbb{U}_{\mathcal{F}}}(\bot, U)\,\xi(U)$. -/
theorem measureReal_sInter_eq_neg_sum_mu_top (hF : IsCoNonTrivialFamily F)
    (ξ : @MeasureTheory.Measure ↥(⋃₀ (F : Set (Set α))) ⊤)
    [MeasureTheory.IsFiniteMeasure ξ] :
    ξ.real {x : ↥(⋃₀ (F : Set (Set α))) | x.1 ∈ ⋂₀ (F : Set (Set α))} =
      - ∑ U ∈ nonBotElems F,
          (posetMu ⊥ U : ℝ) * ξ.real {x : ↥(⋃₀ (F : Set (Set α))) | x.1 ∈ U.1} := by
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
  have hmain := measureReal_sInter_eq_neg_sum_mu hF ν hfin
  have hleft : ν.real (⋂₀ (F : Set (Set α))) =
      ξ.real {x : ↥(⋃₀ (F : Set (Set α))) | x.1 ∈ ⋂₀ (F : Set (Set α))} := by
    dsimp only [ν]
    rw [MeasureTheory.map_measureReal_apply hmeas trivial]
    rfl
  rw [hleft] at hmain
  rw [hmain]
  congr 1
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  dsimp only [ν]
  rw [MeasureTheory.map_measureReal_apply hmeas trivial]
  rfl

/-- The finite set $\mathrm{NCU}(\mathbb{U}_{\mathcal{F}}) = \{U \in \mathbb{U}_{\mathcal{F}} \mid
U \neq \hat{0} \land \mu_{\mathbb{U}_{\mathcal{F}}}(\hat{0}, U) \neq 0\}$ of non-cancelling
unions of $\mathcal{F}$. -/
noncomputable def ncu (F : Finset (Set α)) : Finset (Set α) :=
  ((nonBotElems F).filter fun U ↦ posetMu ⊥ U ≠ 0).map ⟨Subtype.val, Subtype.val_injective⟩

@[simp, grind =]
theorem mem_ncu_iff {U : Set α} :
    U ∈ ncu F ↔
      ∃ hU : U ∈ unionLatticeCarrier F,
        U ≠ ⋂₀ (F : Set (Set α)) ∧ posetMu ⊥ (⟨U, hU⟩ : UnionLattice F) ≠ 0 := by
  simp only [ncu, Finset.mem_map, Finset.mem_filter, mem_nonBotElems, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨V, ⟨hV, hmu⟩, rfl⟩
    exact ⟨V.2, fun h ↦ hV (Subtype.ext h), hmu⟩
  · rintro ⟨hU, hne, hmu⟩
    exact ⟨⟨U, hU⟩, ⟨fun h ↦ hne (congrArg Subtype.val h), hmu⟩, rfl⟩

theorem coe_mem_ncu_iff {U : UnionLattice F} :
    U.1 ∈ ncu F ↔ U ≠ ⊥ ∧ posetMu ⊥ U ≠ 0 := by
  rw [mem_ncu_iff]
  constructor
  · rintro ⟨_, hne, hmu⟩
    exact ⟨fun heq ↦ hne (congrArg Subtype.val heq), hmu⟩
  · rintro ⟨hne, hmu⟩
    exact ⟨U.2, fun heq ↦ hne (Subtype.ext heq), hmu⟩

theorem sInter_notMem_ncu (F : Finset (Set α)) : ⋂₀ (F : Set (Set α)) ∉ ncu F := by
  simp

universe u in
/-- **The Non-Cancelling Unions ($\mathrm{NCU}$) Conjecture**: for every non-co-trivial finite set
family $\mathcal{F}$, the intersection $\hat{0}_{\mathbb{U}_{\mathcal{F}}} = \bigcap \mathcal{F}$
belongs to the partial dot-algebra generated by $\mathrm{NCU}(\mathbb{U}_{\mathcal{F}})$. -/
def NonCancellingUnionsConjecture : Prop :=
  ∀ {α : Type u} {F : Finset (Set α)},
    IsCoNonTrivialFamily F → MemDotAlgebra (ncu F : Set (Set α)) (⋂₀ (F : Set (Set α)))

universe u in
theorem nonCancellingUnionsConjecture_def :
    NonCancellingUnionsConjecture.{u} ↔
      ∀ {α : Type u} {F : Finset (Set α)},
        IsCoNonTrivialFamily F → MemDotAlgebra (ncu F : Set (Set α)) (⋂₀ (F : Set (Set α))) :=
  Iff.rfl

end UnionInclusionExclusion

/-! ### 4. Set-family duality and `fact:compl` -/

section FamilyDual

variable {α : Type*} {F : Finset (Set α)}

/-- Complement-dual family $\mathrm{dual}_{\mathcal{F}}(\mathcal{F}) =
\{(\bigcup \mathcal{F}) \setminus X \mid X \in \mathcal{F}\}$. -/
noncomputable def familyDual (F : Finset (Set α)) : Finset (Set α) :=
  let : DecidableEq (Set α) := Classical.decEq _
  F.image fun X ↦ ⋃₀ (F : Set (Set α)) \ X

theorem mem_familyDual {Y : Set α} :
    Y ∈ familyDual F ↔ ∃ X ∈ F, ⋃₀ (F : Set (Set α)) \ X = Y := by
  classical
  simp [familyDual]

theorem sUnion_familyDual :
    ⋃₀ (familyDual F : Set (Set α)) = ⋃₀ (F : Set (Set α)) \ ⋂₀ (F : Set (Set α)) := by
  ext x
  simp only [Set.mem_sUnion, Finset.mem_coe, mem_familyDual, Set.mem_sdiff, Set.mem_sInter]
  constructor
  · rintro ⟨Y, ⟨X, hXF, rfl⟩, hxU, hxX⟩
    exact ⟨hxU, fun hAll ↦ hxX (hAll X hXF)⟩
  · rintro ⟨hxU, hNotAll⟩
    push Not at hNotAll
    obtain ⟨X, hXF, hxX⟩ := hNotAll
    exact ⟨⋃₀ (F : Set (Set α)) \ X, ⟨X, hXF, rfl⟩, hxU, hxX⟩

theorem sInter_familyDual (hF : F.Nonempty) :
    ⋂₀ (familyDual F : Set (Set α)) = ∅ := by
  ext x
  simp only [Set.mem_sInter, Finset.mem_coe, mem_familyDual, Set.mem_empty_iff_false, iff_false]
  intro hAll
  obtain ⟨X₀, hX₀⟩ := hF
  have hxU := (hAll (⋃₀ (F : Set (Set α)) \ X₀) ⟨X₀, hX₀, rfl⟩).1
  obtain ⟨X, hXF, hxX⟩ := Set.mem_sUnion.1 hxU
  exact (hAll (⋃₀ (F : Set (Set α)) \ X) ⟨X, hXF, rfl⟩).2 hxX

theorem isCoNonTrivialFamily_familyDual_iff :
    IsCoNonTrivialFamily (familyDual F) ↔ IsNonTrivialFamily F := by
  constructor
  · intro hdual
    have hFne : F.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h
      have hne : (familyDual (∅ : Finset (Set α))).Nonempty := hdual.1
      simp [familyDual] at hne
    refine isNonTrivialFamily_iff.2 ⟨hFne, fun X hXF hXeq ↦ ?_⟩
    have hmem : ∅ ∈ familyDual F :=
      mem_familyDual.2 ⟨X, hXF, by rw [hXeq, Set.sdiff_self]⟩
    exact hdual.2 ∅ hmem (sInter_familyDual hFne).symm
  · intro hF
    refine ⟨hF.nonempty.image _, fun Y hY hYeq ↦ ?_⟩
    obtain ⟨X, hXF, rfl⟩ := mem_familyDual.1 hY
    rw [sInter_familyDual hF.nonempty, Set.sdiff_eq_empty] at hYeq
    exact hF.ne_sUnion hXF (Set.Subset.antisymm (Set.subset_sUnion_of_mem hXF) hYeq)

theorem isNonTrivialFamily_familyDual_iff :
    IsNonTrivialFamily (familyDual F) ↔ IsCoNonTrivialFamily F := by
  constructor
  · intro hdual
    have hFne : F.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h
      have hne : (familyDual (∅ : Finset (Set α))).Nonempty := hdual.nonempty
      simp [familyDual] at hne
    refine ⟨hFne, fun X hXF hXeq ↦ ?_⟩
    have hmem : ⋃₀ (F : Set (Set α)) \ ⋂₀ (F : Set (Set α)) ∈ familyDual F :=
      mem_familyDual.2 ⟨X, hXF, by rw [hXeq]⟩
    exact hdual.ne_sUnion hmem (sUnion_familyDual (F := F)).symm
  · intro hF
    refine isNonTrivialFamily_iff.2 ⟨hF.1.image _, fun Y hY hYeq ↦ ?_⟩
    obtain ⟨X, hXF, rfl⟩ := mem_familyDual.1 hY
    rw [sUnion_familyDual] at hYeq
    have hEq : X = ⋂₀ (F : Set (Set α)) := by
      ext x
      constructor
      · intro hxX
        by_contra hxI
        have hxU : x ∈ ⋃₀ (F : Set (Set α)) := Set.subset_sUnion_of_mem hXF hxX
        have hmem : x ∈ ⋃₀ (F : Set (Set α)) \ ⋂₀ (F : Set (Set α)) := ⟨hxU, hxI⟩
        rw [← hYeq] at hmem
        exact hmem.2 hxX
      · exact fun hxI ↦ Set.sInter_subset_of_mem hXF hxI
    exact hF.2 X hXF hEq

private lemma sdiff_familyInter_eq_familyUnion [DecidableEq (Set α)] (hF : F.Nonempty)
    {T : Finset (Set α)} (hT : T ⊆ F) :
    ⋃₀ (F : Set (Set α)) \ familyInter F T =
      familyUnion (familyDual F) (T.image fun X ↦ ⋃₀ (F : Set (Set α)) \ X) := by
  by_cases hTe : T = ∅
  · subst hTe
    rw [familyInter_empty, Set.sdiff_self, Finset.image_empty, familyUnion_empty,
      sInter_familyDual hF]
  · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.2 hTe
    rw [familyInter_of_nonempty F hTne, familyUnion_of_nonempty (familyDual F) (hTne.image _)]
    ext x
    simp only [Set.mem_sdiff, Set.mem_sInter, Finset.mem_coe, Set.mem_sUnion, Finset.mem_image]
    constructor
    · rintro ⟨hxU, hNotAll⟩
      push Not at hNotAll
      obtain ⟨X, hXT, hxX⟩ := hNotAll
      exact ⟨⋃₀ (F : Set (Set α)) \ X, ⟨X, hXT, rfl⟩, hxU, hxX⟩
    · rintro ⟨Y, ⟨X, hXT, rfl⟩, hxU, hxX⟩
      exact ⟨hxU, fun hAll ↦ hxX (hAll X hXT)⟩

private lemma sdiff_familyUnion_eq_familyInter [DecidableEq (Set α)]
    {T : Finset (Set α)} (hT : T ⊆ F) :
    ⋃₀ (F : Set (Set α)) \ familyUnion F T =
      familyInter (familyDual F) (T.image fun X ↦ ⋃₀ (F : Set (Set α)) \ X) := by
  by_cases hTe : T = ∅
  · subst hTe
    rw [familyUnion_empty, Finset.image_empty, familyInter_empty, sUnion_familyDual]
  · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.2 hTe
    rw [familyUnion_of_nonempty F hTne, familyInter_of_nonempty (familyDual F) (hTne.image _)]
    ext x
    simp only [Set.mem_sdiff, Set.mem_sUnion, Finset.mem_coe, Set.mem_sInter, Finset.mem_image]
    constructor
    · rintro ⟨hxU, hNotAny⟩ Y ⟨X, hXT, rfl⟩
      exact ⟨hxU, fun hxX ↦ hNotAny ⟨X, hXT, hxX⟩⟩
    · rintro hAll
      obtain ⟨X₀, hX₀⟩ := hTne
      have hxU := (hAll (⋃₀ (F : Set (Set α)) \ X₀) ⟨X₀, hX₀, rfl⟩).1
      exact ⟨hxU, fun ⟨X, hXT, hxX⟩ ↦ (hAll (⋃₀ (F : Set (Set α)) \ X) ⟨X, hXT, rfl⟩).2 hxX⟩

private lemma familyUnion_mem_sdiff_image_intersectionLattice (hF : F.Nonempty)
    {V : Set α} (hV : V ∈ unionLatticeCarrier (familyDual F)) :
    ⋃₀ (F : Set (Set α)) \ V ∈ intersectionLatticeCarrier F := by
  let : DecidableEq (Set α) := Classical.decEq _
  obtain ⟨T', hT'sub, rfl⟩ := mem_unionLatticeCarrier.1 hV
  dsimp only [familyDual] at hT'sub
  obtain ⟨T, hTF, rfl⟩ := Finset.subset_image_iff.1 hT'sub
  rw [← sdiff_familyInter_eq_familyUnion hF hTF,
    Set.sdiff_sdiff_cancel_left (familyInter_subset_sUnion hTF)]
  exact familyInter_mem_intersectionLatticeCarrier hTF

private lemma familyInter_mem_sdiff_image_unionLattice (hF : F.Nonempty)
    {U : Set α} (hU : U ∈ intersectionLatticeCarrier (familyDual F)) :
    ⋃₀ (F : Set (Set α)) \ U ∈ unionLatticeCarrier F := by
  let : DecidableEq (Set α) := Classical.decEq _
  obtain ⟨T', hT'sub, rfl⟩ := mem_intersectionLatticeCarrier.1 hU
  dsimp only [familyDual] at hT'sub
  obtain ⟨T, hTF, rfl⟩ := Finset.subset_image_iff.1 hT'sub
  rw [← sdiff_familyUnion_eq_familyInter hTF,
    Set.sdiff_sdiff_cancel_left (familyUnion_subset_sUnion hF hTF)]
  exact familyUnion_mem_unionLatticeCarrier hTF

/-- For any nonempty finite set family $\mathcal{F}$, complementation inside $\bigcup \mathcal{F}$
defines an order isomorphism $\mathbb{L}_{\mathcal{F}} \simeq
(\mathbb{U}_{\mathrm{dual}_{\mathcal{F}}(\mathcal{F})})^{\mathrm{op}}$. -/
noncomputable def orderIsoUnionLatticeDual (hF : F.Nonempty) :
    IntersectionLattice F ≃o (UnionLattice (familyDual F))ᵒᵈ where
  toFun U :=
    OrderDual.toDual
      ⟨⋃₀ (F : Set (Set α)) \ U.1, by
        classical
        obtain ⟨T, hTF, hTU⟩ := mem_intersectionLatticeCarrier.1 U.2
        rw [← hTU, sdiff_familyInter_eq_familyUnion hF hTF]
        exact familyUnion_mem_unionLatticeCarrier (Finset.image_subset_iff.2 fun X hX ↦
          mem_familyDual.2 ⟨X, hTF hX, rfl⟩)⟩
  invFun V :=
    ⟨⋃₀ (F : Set (Set α)) \ (OrderDual.ofDual V).1,
      familyUnion_mem_sdiff_image_intersectionLattice hF (OrderDual.ofDual V).2⟩
  left_inv U := by
    apply Subtype.ext
    dsimp only [OrderDual.ofDual_toDual]
    exact Set.sdiff_sdiff_cancel_left (subset_sUnion_of_mem_intersectionLatticeCarrier U.2)
  right_inv V := by
    apply OrderDual.ofDual.injective
    apply Subtype.ext
    dsimp only [OrderDual.ofDual_toDual]
    have hVsub : (OrderDual.ofDual V).1 ⊆ ⋃₀ (F : Set (Set α)) := by
      have h1 : (OrderDual.ofDual V).1 ⊆ ⋃₀ (familyDual F : Set (Set α)) :=
        subset_sUnion_of_mem_unionLatticeCarrier (hF.image _) (OrderDual.ofDual V).2
      rw [sUnion_familyDual] at h1
      exact h1.trans Set.sdiff_subset
    exact Set.sdiff_sdiff_cancel_left hVsub
  map_rel_iff' {U₁ U₂} := by
    change ⋃₀ (F : Set (Set α)) \ U₂.1 ⊆ ⋃₀ (F : Set (Set α)) \ U₁.1 ↔ U₁.1 ⊆ U₂.1
    have h₁ := subset_sUnion_of_mem_intersectionLatticeCarrier U₁.2
    have h₂ := subset_sUnion_of_mem_intersectionLatticeCarrier U₂.2
    constructor
    · intro h x hx₁
      by_contra hx₂
      exact (h ⟨h₁ hx₁, hx₂⟩).2 hx₁
    · intro h x ⟨hxU, hx₂⟩
      exact ⟨hxU, fun hx₁ ↦ hx₂ (h hx₁)⟩

@[simp]
theorem orderIsoUnionLatticeDual_apply (hF : F.Nonempty) (U : IntersectionLattice F) :
    ((OrderDual.ofDual (orderIsoUnionLatticeDual hF U) : UnionLattice (familyDual F)) : Set α) =
      ⋃₀ (F : Set (Set α)) \ U.1 := by
  rw [orderIsoUnionLatticeDual]
  rfl

/-- Dual version of `Papers.arxiv_2401_16210.orderIsoUnionLatticeDual`: for any nonempty finite
set family
$\mathcal{F}$, complementation inside $\bigcup \mathcal{F}$ defines an order isomorphism
$\mathbb{U}_{\mathcal{F}} \simeq
(\mathbb{L}_{\mathrm{dual}_{\mathcal{F}}(\mathcal{F})})^{\mathrm{op}}$. -/
noncomputable def unionLatticeOrderIsoDual (hF : F.Nonempty) :
    UnionLattice F ≃o (IntersectionLattice (familyDual F))ᵒᵈ where
  toFun U :=
    OrderDual.toDual
      ⟨⋃₀ (F : Set (Set α)) \ U.1, by
        classical
        obtain ⟨T, hTF, hTU⟩ := mem_unionLatticeCarrier.1 U.2
        rw [← hTU, sdiff_familyUnion_eq_familyInter hTF]
        exact familyInter_mem_intersectionLatticeCarrier (Finset.image_subset_iff.2 fun X hX ↦
          mem_familyDual.2 ⟨X, hTF hX, rfl⟩)⟩
  invFun V :=
    ⟨⋃₀ (F : Set (Set α)) \ (OrderDual.ofDual V).1,
      familyInter_mem_sdiff_image_unionLattice hF (OrderDual.ofDual V).2⟩
  left_inv U := by
    apply Subtype.ext
    dsimp only [OrderDual.ofDual_toDual]
    exact Set.sdiff_sdiff_cancel_left (subset_sUnion_of_mem_unionLatticeCarrier hF U.2)
  right_inv V := by
    apply OrderDual.ofDual.injective
    apply Subtype.ext
    dsimp only [OrderDual.ofDual_toDual]
    have hVsub : (OrderDual.ofDual V).1 ⊆ ⋃₀ (F : Set (Set α)) := by
      have h1 : (OrderDual.ofDual V).1 ⊆ ⋃₀ (familyDual F : Set (Set α)) :=
        subset_sUnion_of_mem_intersectionLatticeCarrier (OrderDual.ofDual V).2
      rw [sUnion_familyDual] at h1
      exact h1.trans Set.sdiff_subset
    exact Set.sdiff_sdiff_cancel_left hVsub
  map_rel_iff' {U₁ U₂} := by
    change ⋃₀ (F : Set (Set α)) \ U₂.1 ⊆ ⋃₀ (F : Set (Set α)) \ U₁.1 ↔ U₁.1 ⊆ U₂.1
    have h₁ := subset_sUnion_of_mem_unionLatticeCarrier hF U₁.2
    have h₂ := subset_sUnion_of_mem_unionLatticeCarrier hF U₂.2
    constructor
    · intro h x hx₁
      by_contra hx₂
      exact (h ⟨h₁ hx₁, hx₂⟩).2 hx₁
    · intro h x ⟨hxU, hx₂⟩
      exact ⟨hxU, fun hx₁ ↦ hx₂ (h hx₁)⟩

@[simp]
theorem unionLatticeOrderIsoDual_apply (hF : F.Nonempty) (U : UnionLattice F) :
    ((OrderDual.ofDual (unionLatticeOrderIsoDual hF U) :
      IntersectionLattice (familyDual F)) : Set α) = ⋃₀ (F : Set (Set α)) \ U.1 := by
  rw [unionLatticeOrderIsoDual]
  rfl

end FamilyDual

/-! ### 5. Equivalence of the $\mathrm{NCI}$ and $\mathrm{NCU}$ Conjectures -/

section NCIEquivNCU

private noncomputable def liftedDualFamily {α : Type*} (F : Finset (Set α)) :
    Finset (Set (Option α)) :=
  let : DecidableEq (Set (Option α)) := Classical.decEq _
  F.image fun X ↦ insert none (Option.some '' (⋃₀ (F : Set (Set α)) \ X))

private lemma mem_liftedDualFamily {α : Type*} {F : Finset (Set α)} {Y : Set (Option α)} :
    Y ∈ liftedDualFamily F ↔
      ∃ X ∈ F, insert none (Option.some '' (⋃₀ (F : Set (Set α)) \ X)) = Y := by
  classical
  simp [liftedDualFamily]

private lemma sInter_liftedDualFamily {α : Type*} {F : Finset (Set α)} (hF : F.Nonempty) :
    ⋂₀ (liftedDualFamily F : Set (Set (Option α))) = {none} := by
  ext z
  simp only [Set.mem_sInter, Finset.mem_coe, mem_liftedDualFamily, Set.mem_singleton_iff]
  constructor
  · intro hz
    cases z with
    | none => rfl
    | some a =>
        exfalso
        obtain ⟨X₀, hX₀⟩ := hF
        have hmem0 := hz _ ⟨X₀, hX₀, rfl⟩
        rcases hmem0 with hnone | ⟨a', ha', ha_eq⟩
        · cases hnone
        · have ha'eq : a' = a := Option.some.inj ha_eq
          subst ha'eq
          obtain ⟨X, hXF, haX⟩ := Set.mem_sUnion.1 ha'.1
          have hmemX := hz _ ⟨X, hXF, rfl⟩
          rcases hmemX with hnone | ⟨b, hb, hb_eq⟩
          · cases hnone
          · exact hb.2 ((Option.some.inj hb_eq) ▸ haX)
  · rintro rfl Y ⟨X, _, rfl⟩
    exact Or.inl rfl

private lemma sUnion_liftedDualFamily {α : Type*} {F : Finset (Set α)} (hF : F.Nonempty) :
    ⋃₀ (liftedDualFamily F : Set (Set (Option α))) =
      insert none (Option.some '' (⋃₀ (F : Set (Set α)) \ ⋂₀ (F : Set (Set α)))) := by
  ext z
  simp only [Set.mem_sUnion, Finset.mem_coe, mem_liftedDualFamily, Set.mem_insert_iff,
    Set.mem_image, Set.mem_sdiff, Set.mem_sInter]
  constructor
  · rintro ⟨Y, ⟨X, hXF, rfl⟩, hzy⟩
    rcases hzy with rfl | ⟨a, ⟨haU, haX⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨a, ⟨haU, fun hAll ↦ haX (hAll X hXF)⟩, rfl⟩
  · rintro (rfl | ⟨a, ⟨haU, hNotAll⟩, rfl⟩)
    · obtain ⟨X₀, hX₀⟩ := hF
      exact ⟨_, ⟨X₀, hX₀, rfl⟩, Or.inl rfl⟩
    · push Not at hNotAll
      obtain ⟨X, hXF, haX⟩ := hNotAll
      exact ⟨_, ⟨X, hXF, rfl⟩, Or.inr ⟨a, ⟨haU, haX⟩, rfl⟩⟩

private lemma isCoNonTrivial_liftedDualFamily {α : Type*} {F : Finset (Set α)}
    (hF : IsNonTrivialFamily F) : IsCoNonTrivialFamily (liftedDualFamily F) := by
  refine ⟨hF.nonempty.image _, fun Y hY hYeq ↦ ?_⟩
  obtain ⟨X, hXF, rfl⟩ := mem_liftedDualFamily.1 hY
  rw [sInter_liftedDualFamily hF.nonempty] at hYeq
  have hsub : ⋃₀ (F : Set (Set α)) \ X = ∅ := by
    ext a
    simp only [Set.mem_empty_iff_false, iff_false]
    intro ha
    have hmem : (Option.some a : Option α) ∈
        insert none (Option.some '' (⋃₀ (F : Set (Set α)) \ X)) :=
      Or.inr ⟨a, ha, rfl⟩
    rw [hYeq] at hmem
    cases hmem
  rw [Set.sdiff_eq_empty] at hsub
  exact hF.ne_sUnion hXF (Set.Subset.antisymm (Set.subset_sUnion_of_mem hXF) hsub)

private lemma isNonTrivial_liftedDualFamily {α : Type*} {F : Finset (Set α)}
    (hF : IsCoNonTrivialFamily F) : IsNonTrivialFamily (liftedDualFamily F) := by
  refine isNonTrivialFamily_iff.2 ⟨hF.1.image _, fun Y hY hYeq ↦ ?_⟩
  obtain ⟨X, hXF, rfl⟩ := mem_liftedDualFamily.1 hY
  rw [sUnion_liftedDualFamily hF.1] at hYeq
  have hEq : X = ⋂₀ (F : Set (Set α)) := by
    ext a
    constructor
    · intro haX
      by_contra haI
      have haU : a ∈ ⋃₀ (F : Set (Set α)) := Set.subset_sUnion_of_mem hXF haX
      have hmem : (Option.some a : Option α) ∈
          insert none (Option.some '' (⋃₀ (F : Set (Set α)) \ ⋂₀ (F : Set (Set α)))) :=
        Or.inr ⟨a, ⟨haU, haI⟩, rfl⟩
      rw [← hYeq] at hmem
      rcases hmem with hnone | ⟨b, hb, hb_eq⟩
      · cases hnone
      · exact hb.2 ((Option.some.inj hb_eq) ▸ haX)
    · exact fun haI ↦ Set.sInter_subset_of_mem hXF haI
  exact hF.2 X hXF hEq

private lemma insert_none_some_liftedDual_subset_iff {α : Type*} {A B : Set α} :
    insert (none : Option α) (Option.some '' A) ⊆ insert none (Option.some '' B) ↔ A ⊆ B := by
  constructor
  · intro h a ha
    have hmem : (Option.some a : Option α) ∈ insert none (Option.some '' B) :=
      h (Or.inr ⟨a, ha, rfl⟩)
    simpa using hmem
  · intro h z hz
    rcases hz with rfl | ⟨a, ha, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨a, h ha, rfl⟩

private lemma liftedDual_sdiff_familyInter {α : Type*} [DecidableEq (Set (Option α))]
    {F : Finset (Set α)} (hF : F.Nonempty) {T : Finset (Set α)} (hT : T ⊆ F) :
    insert (none : Option α) (Option.some '' (⋃₀ (F : Set (Set α)) \ familyInter F T)) =
      familyUnion (liftedDualFamily F)
        (T.image fun X ↦ insert none (Option.some '' (⋃₀ (F : Set (Set α)) \ X))) := by
  by_cases hTe : T = ∅
  · subst hTe
    rw [familyInter_empty, Set.sdiff_self, Set.image_empty, Finset.image_empty, familyUnion_empty,
      sInter_liftedDualFamily hF]
    simp
  · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.2 hTe
    rw [familyInter_of_nonempty F hTne, familyUnion_of_nonempty (liftedDualFamily F) (hTne.image _)]
    ext z
    simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff, Set.mem_sInter,
      Finset.mem_coe, Set.mem_sUnion, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨a, ⟨haU, hNotAll⟩, rfl⟩)
      · obtain ⟨X₀, hX₀⟩ := hTne
        exact ⟨_, ⟨X₀, hX₀, rfl⟩, Or.inl rfl⟩
      · push Not at hNotAll
        obtain ⟨X, hXT, haX⟩ := hNotAll
        exact ⟨_, ⟨X, hXT, rfl⟩, Or.inr ⟨a, ⟨haU, haX⟩, rfl⟩⟩
    · rintro ⟨Y, ⟨X, hXT, rfl⟩, hzy⟩
      rcases hzy with rfl | ⟨a, ⟨haU, haX⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a, ⟨haU, fun hAll ↦ haX (hAll X hXT)⟩, rfl⟩

private lemma liftedDual_sdiff_familyUnion {α : Type*} [DecidableEq (Set (Option α))]
    {F : Finset (Set α)} (hF : F.Nonempty) {T : Finset (Set α)} (hT : T ⊆ F) :
    insert (none : Option α) (Option.some '' (⋃₀ (F : Set (Set α)) \ familyUnion F T)) =
      familyInter (liftedDualFamily F)
        (T.image fun X ↦ insert none (Option.some '' (⋃₀ (F : Set (Set α)) \ X))) := by
  by_cases hTe : T = ∅
  · subst hTe
    rw [familyUnion_empty, Finset.image_empty, familyInter_empty, sUnion_liftedDualFamily hF]
  · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.2 hTe
    rw [familyUnion_of_nonempty F hTne, familyInter_of_nonempty (liftedDualFamily F) (hTne.image _)]
    ext z
    simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff, Set.mem_sUnion,
      Finset.mem_coe, Set.mem_sInter, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨a, ⟨haU, hNotAny⟩, rfl⟩) Y ⟨X, hXT, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a, ⟨haU, fun haX ↦ hNotAny ⟨X, hXT, haX⟩⟩, rfl⟩
    · intro hAll
      cases z with
      | none => exact Or.inl rfl
      | some a =>
          obtain ⟨X₀, hX₀⟩ := hTne
          have hmem0 := hAll _ ⟨X₀, hX₀, rfl⟩
          rcases hmem0 with hnone | ⟨a', ha', ha_eq⟩
          · cases hnone
          · have haU : a ∈ ⋃₀ (F : Set (Set α)) := (Option.some.inj ha_eq) ▸ ha'.1
            refine Or.inr ⟨a, ⟨haU, fun ⟨X, hXT, haX⟩ ↦ ?_⟩, rfl⟩
            rcases hAll _ ⟨X, hXT, rfl⟩ with hnone | ⟨b, hb, hb_eq⟩
            · cases hnone
            · exact hb.2 ((Option.some.inj hb_eq) ▸ haX)

private lemma unionLatticeCarrier_liftedDual_eq {α : Type*} {F : Finset (Set α)}
    (hF : F.Nonempty) {V : Set (Option α)} (hV : V ∈ unionLatticeCarrier (liftedDualFamily F)) :
    ∃ U ∈ intersectionLatticeCarrier F,
      insert none (Option.some '' (⋃₀ (F : Set (Set α)) \ U)) = V := by
  let : DecidableEq (Set (Option α)) := Classical.decEq _
  obtain ⟨T', hT'sub, rfl⟩ := mem_unionLatticeCarrier.1 hV
  dsimp only [liftedDualFamily] at hT'sub
  obtain ⟨T, hTF, rfl⟩ := Finset.subset_image_iff.1 hT'sub
  exact ⟨familyInter F T, familyInter_mem_intersectionLatticeCarrier hTF,
    liftedDual_sdiff_familyInter hF hTF⟩

private lemma intersectionLatticeCarrier_liftedDual_eq {α : Type*} {F : Finset (Set α)}
    (hF : F.Nonempty) {U : Set (Option α)}
    (hU : U ∈ intersectionLatticeCarrier (liftedDualFamily F)) :
    ∃ V ∈ unionLatticeCarrier F,
      insert none (Option.some '' (⋃₀ (F : Set (Set α)) \ V)) = U := by
  let : DecidableEq (Set (Option α)) := Classical.decEq _
  obtain ⟨T', hT'sub, rfl⟩ := mem_intersectionLatticeCarrier.1 hU
  dsimp only [liftedDualFamily] at hT'sub
  obtain ⟨T, hTF, rfl⟩ := Finset.subset_image_iff.1 hT'sub
  exact ⟨familyUnion F T, familyUnion_mem_unionLatticeCarrier hTF,
    liftedDual_sdiff_familyUnion hF hTF⟩

private noncomputable def intersectionLatticeOrderIsoLiftedUnionDual {α : Type*}
    {F : Finset (Set α)} (hF : F.Nonempty) :
    IntersectionLattice F ≃o (UnionLattice (liftedDualFamily F))ᵒᵈ :=
  let toFun : IntersectionLattice F → (UnionLattice (liftedDualFamily F))ᵒᵈ := fun U ↦
    OrderDual.toDual
      ⟨insert none (Option.some '' (⋃₀ (F : Set (Set α)) \ U.1)), by
        classical
        obtain ⟨T, hTF, hTU⟩ := mem_intersectionLatticeCarrier.1 U.2
        rw [← hTU, liftedDual_sdiff_familyInter hF hTF]
        exact familyUnion_mem_unionLatticeCarrier (Finset.image_subset_iff.2 fun X hX ↦
          mem_liftedDualFamily.2 ⟨X, hTF hX, rfl⟩)⟩
  have hsurj : Function.Surjective toFun := by
    intro V
    obtain ⟨U, hU, hUV⟩ := unionLatticeCarrier_liftedDual_eq hF (OrderDual.ofDual V).2
    refine ⟨⟨U, hU⟩, OrderDual.ofDual.injective (Subtype.ext hUV)⟩
  have hrel : ∀ U₁ U₂ : IntersectionLattice F, toFun U₁ ≤ toFun U₂ ↔ U₁ ≤ U₂ := by
    intro U₁ U₂
    change insert none (Option.some '' (⋃₀ (F : Set (Set α)) \ U₂.1)) ⊆
        insert none (Option.some '' (⋃₀ (F : Set (Set α)) \ U₁.1)) ↔ U₁.1 ⊆ U₂.1
    rw [insert_none_some_liftedDual_subset_iff]
    have h₁ := subset_sUnion_of_mem_intersectionLatticeCarrier U₁.2
    have h₂ := subset_sUnion_of_mem_intersectionLatticeCarrier U₂.2
    constructor
    · intro h x hx₁
      by_contra hx₂
      exact (h ⟨h₁ hx₁, hx₂⟩).2 hx₁
    · intro h x ⟨hxU, hx₂⟩
      exact ⟨hxU, fun hx₁ ↦ hx₂ (h hx₁)⟩
  { toEquiv := Equiv.ofBijective toFun
      ⟨fun _ _ heq ↦ le_antisymm ((hrel _ _).1 heq.le) ((hrel _ _).1 heq.ge), hsurj⟩
    map_rel_iff' := hrel _ _ }

private noncomputable def unionLatticeOrderIsoLiftedIntersectionDual {α : Type*}
    {F : Finset (Set α)} (hF : F.Nonempty) :
    UnionLattice F ≃o (IntersectionLattice (liftedDualFamily F))ᵒᵈ :=
  let toFun : UnionLattice F → (IntersectionLattice (liftedDualFamily F))ᵒᵈ := fun U ↦
    OrderDual.toDual
      ⟨insert none (Option.some '' (⋃₀ (F : Set (Set α)) \ U.1)), by
        classical
        obtain ⟨T, hTF, hTU⟩ := mem_unionLatticeCarrier.1 U.2
        rw [← hTU, liftedDual_sdiff_familyUnion hF hTF]
        exact familyInter_mem_intersectionLatticeCarrier (Finset.image_subset_iff.2 fun X hX ↦
          mem_liftedDualFamily.2 ⟨X, hTF hX, rfl⟩)⟩
  have hsurj : Function.Surjective toFun := by
    intro V
    obtain ⟨U, hU, hUV⟩ := intersectionLatticeCarrier_liftedDual_eq hF (OrderDual.ofDual V).2
    refine ⟨⟨U, hU⟩, OrderDual.ofDual.injective (Subtype.ext hUV)⟩
  have hrel : ∀ U₁ U₂ : UnionLattice F, toFun U₁ ≤ toFun U₂ ↔ U₁ ≤ U₂ := by
    intro U₁ U₂
    change insert none (Option.some '' (⋃₀ (F : Set (Set α)) \ U₂.1)) ⊆
        insert none (Option.some '' (⋃₀ (F : Set (Set α)) \ U₁.1)) ↔ U₁.1 ⊆ U₂.1
    rw [insert_none_some_liftedDual_subset_iff]
    have h₁ := subset_sUnion_of_mem_unionLatticeCarrier hF U₁.2
    have h₂ := subset_sUnion_of_mem_unionLatticeCarrier hF U₂.2
    constructor
    · intro h x hx₁
      by_contra hx₂
      exact (h ⟨h₁ hx₁, hx₂⟩).2 hx₁
    · intro h x ⟨hxU, hx₂⟩
      exact ⟨hxU, fun hx₁ ↦ hx₂ (h hx₁)⟩
  { toEquiv := Equiv.ofBijective toFun
      ⟨fun _ _ heq ↦ le_antisymm ((hrel _ _).1 heq.le) ((hrel _ _).1 heq.ge), hsurj⟩
    map_rel_iff' := hrel _ _ }

private noncomputable def unliftDualSet {α : Type*} (A : Set α) (R : Set (Option α)) : Set α :=
  let : Decidable (none ∈ R) := Classical.propDecidable _
  if none ∈ R then A \ {x : α | Option.some x ∈ R} else {x : α | Option.some x ∈ R}

private lemma unliftDualSet_empty {α : Type*} (A : Set α) :
    unliftDualSet A ∅ = ∅ := by
  classical
  simp [unliftDualSet]

private lemma unliftDualSet_insert_none_sdiff {α : Type*} {A U : Set α} (hUA : U ⊆ A) :
    unliftDualSet A (insert none (Option.some '' (A \ U))) = U := by
  classical
  have hmem : (none : Option α) ∈ insert none (Option.some '' (A \ U)) := Or.inl rfl
  simp only [unliftDualSet, ite_eq_left hmem]
  ext x
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image]
  constructor
  · rintro ⟨hxA, hnot⟩
    by_contra hxU
    exact hnot (Or.inr ⟨x, ⟨hxA, hxU⟩, rfl⟩)
  · intro hxU
    refine ⟨hUA hxU, ?_⟩
    rintro (hnone | ⟨y, ⟨_, hyU⟩, hyx⟩)
    · cases hnone
    · exact hyU ((Option.some.inj hyx) ▸ hxU)

private lemma memDotAlgebra_unliftDualSet {α : Type*} {A : Set α} {G : Set (Set (Option α))}
    {H : Set (Set α)} (hGsub : ∀ Y ∈ G, Y ⊆ insert none (Option.some '' A))
    (hGH : ∀ Y ∈ G, MemDotAlgebra H (unliftDualSet A Y))
    {R : Set (Option α)} (hR : MemDotAlgebra G R) :
    MemDotAlgebra H (unliftDualSet A R) := by
  classical
  have hRsub : ∀ {S : Set (Option α)}, MemDotAlgebra G S → ∀ x : α, Option.some x ∈ S → x ∈ A := by
    intro S hS x hxS
    have hxU := hS.subset_sUnion hxS
    rw [Set.mem_sUnion] at hxU
    obtain ⟨Y, hYG, hxY⟩ := hxU
    rcases hGsub Y hYG hxY with hnone | ⟨y, hyA, hyx⟩
    · cases hnone
    · exact (Option.some.inj hyx) ▸ hyA
  induction hR with
  | empty =>
      rw [unliftDualSet_empty]
      exact .empty
  | mem hY => exact hGH _ hY
  | @disjUnion R₁ R₂ h₁ h₂ hdisj ih₁ ih₂ =>
      by_cases h1 : (none : Option α) ∈ R₁ <;> by_cases h2 : (none : Option α) ∈ R₂
      · exfalso
        exact Set.disjoint_left.mp hdisj h1 h2
      · have hnone : (none : Option α) ∈ R₁ ∪ R₂ := Or.inl h1
        have heq : unliftDualSet A (R₁ ∪ R₂) = unliftDualSet A R₁ \ unliftDualSet A R₂ := by
          simp only [unliftDualSet, ite_eq_left hnone, ite_eq_left h1, ite_eq_right h2]
          ext x
          simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_union, not_or]
          tauto
        have hsub : unliftDualSet A R₂ ⊆ unliftDualSet A R₁ := by
          simp only [unliftDualSet, ite_eq_right h2, ite_eq_left h1]
          intro x hx
          refine ⟨hRsub h₂ x hx, fun hx1 ↦ ?_⟩
          exact Set.disjoint_left.mp hdisj hx1 hx
        rw [heq]
        exact .sdiff ih₁ ih₂ hsub
      · have hnone : (none : Option α) ∈ R₁ ∪ R₂ := Or.inr h2
        have heq : unliftDualSet A (R₁ ∪ R₂) = unliftDualSet A R₂ \ unliftDualSet A R₁ := by
          simp only [unliftDualSet, ite_eq_left hnone, ite_eq_right h1, ite_eq_left h2]
          ext x
          simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_union, not_or]
          tauto
        have hsub : unliftDualSet A R₁ ⊆ unliftDualSet A R₂ := by
          simp only [unliftDualSet, ite_eq_right h1, ite_eq_left h2]
          intro x hx
          refine ⟨hRsub h₁ x hx, fun hx2 ↦ ?_⟩
          exact Set.disjoint_left.mp hdisj hx hx2
        rw [heq]
        exact .sdiff ih₂ ih₁ hsub
      · have hnone : (none : Option α) ∉ R₁ ∪ R₂ := by simp [h1, h2]
        have heq : unliftDualSet A (R₁ ∪ R₂) = unliftDualSet A R₁ ∪ unliftDualSet A R₂ := by
          simp only [unliftDualSet, ite_eq_right hnone, ite_eq_right h1, ite_eq_right h2]
          ext x
          simp
        have hd : Disjoint (unliftDualSet A R₁) (unliftDualSet A R₂) := by
          simp only [unliftDualSet, ite_eq_right h1, ite_eq_right h2, Set.disjoint_left,
            Set.mem_ofPred_eq]
          intro x hx1 hx2
          exact Set.disjoint_left.mp hdisj hx1 hx2
        rw [heq]
        exact .disjUnion ih₁ ih₂ hd
  | @sdiff R₁ R₂ h₁ h₂ hsub ih₁ ih₂ =>
      by_cases h1 : (none : Option α) ∈ R₁ <;> by_cases h2 : (none : Option α) ∈ R₂
      · have hnone : (none : Option α) ∉ R₁ \ R₂ := fun h ↦ h.2 h2
        have heq : unliftDualSet A (R₁ \ R₂) = unliftDualSet A R₂ \ unliftDualSet A R₁ := by
          simp only [unliftDualSet, ite_eq_right hnone, ite_eq_left h1, ite_eq_left h2]
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_and, not_not]
          exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨⟨hRsub h₁ x hx1, hx2⟩, fun _ ↦ hx1⟩,
            fun ⟨⟨hxA, hx2⟩, hImp⟩ ↦ ⟨hImp hxA, hx2⟩⟩
        have hsub' : unliftDualSet A R₁ ⊆ unliftDualSet A R₂ := by
          simp only [unliftDualSet, ite_eq_left h1, ite_eq_left h2]
          intro x ⟨hxA, hx1⟩
          exact ⟨hxA, fun hx2 ↦ hx1 (hsub hx2)⟩
        rw [heq]
        exact .sdiff ih₂ ih₁ hsub'
      · have hnone : (none : Option α) ∈ R₁ \ R₂ := ⟨h1, h2⟩
        have heq : unliftDualSet A (R₁ \ R₂) = unliftDualSet A R₁ ∪ unliftDualSet A R₂ := by
          simp only [unliftDualSet, ite_eq_left hnone, ite_eq_left h1, ite_eq_right h2]
          ext x
          simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_union]
          constructor
          · rintro ⟨hxA, hnot⟩
            by_cases hx2 : Option.some x ∈ R₂
            · exact Or.inr hx2
            · exact Or.inl ⟨hxA, fun hx1 ↦ hnot ⟨hx1, hx2⟩⟩
          · rintro (⟨hxA, hx1⟩ | hx2)
            · exact ⟨hxA, fun h ↦ hx1 h.1⟩
            · exact ⟨hRsub h₂ x hx2, fun h ↦ h.2 hx2⟩
        have hd : Disjoint (unliftDualSet A R₁) (unliftDualSet A R₂) := by
          simp only [unliftDualSet, ite_eq_left h1, ite_eq_right h2, Set.disjoint_left,
            Set.mem_sdiff, Set.mem_ofPred_eq]
          intro x ⟨_, hx1⟩ hx2
          exact hx1 (hsub hx2)
        rw [heq]
        exact .disjUnion ih₁ ih₂ hd
      · exfalso
        exact h1 (hsub h2)
      · have hnone : (none : Option α) ∉ R₁ \ R₂ := fun h ↦ h1 h.1
        have heq : unliftDualSet A (R₁ \ R₂) = unliftDualSet A R₁ \ unliftDualSet A R₂ := by
          simp only [unliftDualSet, ite_eq_right hnone, ite_eq_right h1, ite_eq_right h2]
          ext x
          simp
        have hsub' : unliftDualSet A R₂ ⊆ unliftDualSet A R₁ := by
          simp only [unliftDualSet, ite_eq_right h1, ite_eq_right h2]
          intro x hx2
          exact hsub hx2
        rw [heq]
        exact .sdiff ih₁ ih₂ hsub'

universe u in
/-- **Equivalence of the $\mathrm{NCI}$ and $\mathrm{NCU}$ Conjectures**: the Non-Cancelling
Intersections Conjecture holds if and only if the Non-Cancelling Unions Conjecture holds. -/
theorem nonCancellingIntersectionsConjecture_iff_nonCancellingUnionsConjecture :
    NonCancellingIntersectionsConjecture.{u} ↔ NonCancellingUnionsConjecture.{u} := by
  constructor
  · intro hNCI α F hF
    let G := liftedDualFamily F
    have hG : IsNonTrivialFamily G := isNonTrivial_liftedDualFamily hF
    have hmemG : MemDotAlgebra (nci G : Set (Set (Option α))) (⋃₀ (G : Set (Set (Option α)))) :=
      hNCI hG
    let e := unionLatticeOrderIsoLiftedIntersectionDual hF.1
    have hGsub : ∀ Y ∈ (nci G : Set (Set (Option α))),
        Y ⊆ insert none (Option.some '' ⋃₀ (F : Set (Set α))) := by
      intro Y hY
      obtain ⟨hYmem, _, _⟩ := mem_nci_iff.1 (Finset.mem_coe.1 hY)
      intro z hz
      have hzU := subset_sUnion_of_mem_intersectionLatticeCarrier hYmem hz
      rw [sUnion_liftedDualFamily hF.1] at hzU
      rcases hzU with rfl | ⟨a, ha, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a, ha.1, rfl⟩
    have hGH : ∀ Y ∈ (nci G : Set (Set (Option α))),
        MemDotAlgebra (ncu F : Set (Set α)) (unliftDualSet (⋃₀ (F : Set (Set α))) Y) := by
      intro Y hY
      obtain ⟨hYmem, hYne, hYmu⟩ := mem_nci_iff.1 (Finset.mem_coe.1 hY)
      let YL : IntersectionLattice G := ⟨Y, hYmem⟩
      let U : UnionLattice F := e.symm (OrderDual.toDual YL)
      have heU : e U = OrderDual.toDual YL := e.apply_symm_apply _
      have hYeq : insert none (Option.some '' (⋃₀ (F : Set (Set α)) \ U.1)) = Y :=
        congrArg (fun x : (IntersectionLattice G)ᵒᵈ ↦
          ((OrderDual.ofDual x : IntersectionLattice G) : Set (Option α))) heU
      have hU_ne_bot : U ≠ ⊥ := by
        intro hbot
        apply hYne
        rw [← hYeq, hbot, UnionLattice.bot_val, sUnion_liftedDualFamily hF.1]
      have hmuU : posetMu ⊥ U ≠ 0 := by
        have hmap := posetMu_orderIso_map e ⊥ U
        have hebot : e ⊥ = OrderDual.toDual (⊤ : IntersectionLattice G) := e.map_bot
        rw [hebot, heU, posetMu_toDual] at hmap
        change posetMu YL (⊤ : IntersectionLattice G) = posetMu ⊥ U at hmap
        rw [← hmap]
        exact hYmu
      have hUncu : U.1 ∈ ncu F := coe_mem_ncu_iff.2 ⟨hU_ne_bot, hmuU⟩
      rw [← hYeq,
        unliftDualSet_insert_none_sdiff (subset_sUnion_of_mem_unionLatticeCarrier hF.1 U.2)]
      exact .mem hUncu
    have hunlift := memDotAlgebra_unliftDualSet hGsub hGH hmemG
    have hsUnion_eq : unliftDualSet (⋃₀ (F : Set (Set α))) (⋃₀ (G : Set (Set (Option α)))) =
        ⋂₀ (F : Set (Set α)) := by
      rw [sUnion_liftedDualFamily hF.1, unliftDualSet_insert_none_sdiff]
      obtain ⟨X₀, hX₀⟩ := hF.1
      exact fun x hx ↦ Set.subset_sUnion_of_mem hX₀ (Set.sInter_subset_of_mem hX₀ hx)
    rwa [hsUnion_eq] at hunlift
  · intro hNCU α F hF
    let G := liftedDualFamily F
    have hG : IsCoNonTrivialFamily G := isCoNonTrivial_liftedDualFamily hF
    have hmemG : MemDotAlgebra (ncu G : Set (Set (Option α))) (⋂₀ (G : Set (Set (Option α)))) :=
      hNCU hG
    let e := intersectionLatticeOrderIsoLiftedUnionDual hF.nonempty
    have hGsub : ∀ Y ∈ (ncu G : Set (Set (Option α))),
        Y ⊆ insert none (Option.some '' ⋃₀ (F : Set (Set α))) := by
      intro Y hY
      obtain ⟨hYmem, _, _⟩ := mem_ncu_iff.1 (Finset.mem_coe.1 hY)
      intro z hz
      have hGne : G.Nonempty := hF.nonempty.image _
      have hzU := subset_sUnion_of_mem_unionLatticeCarrier hGne hYmem hz
      rw [sUnion_liftedDualFamily hF.nonempty] at hzU
      rcases hzU with rfl | ⟨a, ha, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a, ha.1, rfl⟩
    have hGH : ∀ Y ∈ (ncu G : Set (Set (Option α))),
        MemDotAlgebra (nci F : Set (Set α)) (unliftDualSet (⋃₀ (F : Set (Set α))) Y) := by
      intro Y hY
      obtain ⟨hYmem, hYne, hYmu⟩ := mem_ncu_iff.1 (Finset.mem_coe.1 hY)
      let YL : UnionLattice G := ⟨Y, hYmem⟩
      let U : IntersectionLattice F := e.symm (OrderDual.toDual YL)
      have heU : e U = OrderDual.toDual YL := e.apply_symm_apply _
      have hYeq : insert none (Option.some '' (⋃₀ (F : Set (Set α)) \ U.1)) = Y :=
        congrArg (fun x : (UnionLattice G)ᵒᵈ ↦
          ((OrderDual.ofDual x : UnionLattice G) : Set (Option α))) heU
      have hU_ne_top : U ≠ ⊤ := by
        intro htop
        apply hYne
        rw [← hYeq, htop, IntersectionLattice.top_val, Set.sdiff_self, Set.image_empty]
        have hsing : insert (none : Option α) (∅ : Set (Option α)) = {none} := by simp
        rw [hsing, ← sInter_liftedDualFamily hF.nonempty]
      have hmuU : posetMu U ⊤ ≠ 0 := by
        have hmap := posetMu_orderIso_map e U ⊤
        have hetop : e ⊤ = OrderDual.toDual (⊥ : UnionLattice G) := e.map_top
        rw [hetop, heU, posetMu_toDual] at hmap
        change posetMu (⊥ : UnionLattice G) YL = posetMu U ⊤ at hmap
        rw [← hmap]
        exact hYmu
      have hUnci : U.1 ∈ nci F := coe_mem_nci_iff.2 ⟨hU_ne_top, hmuU⟩
      rw [← hYeq,
        unliftDualSet_insert_none_sdiff (subset_sUnion_of_mem_intersectionLatticeCarrier U.2)]
      exact .mem hUnci
    have hunlift := memDotAlgebra_unliftDualSet hGsub hGH hmemG
    have hsInter_eq : unliftDualSet (⋃₀ (F : Set (Set α))) (⋂₀ (G : Set (Set (Option α)))) =
        ⋃₀ (F : Set (Set α)) := by
      rw [sInter_liftedDualFamily hF.nonempty]
      classical
      have hmem : (none : Option α) ∈ ({none} : Set (Option α)) := rfl
      simp only [unliftDualSet, ite_eq_left hmem]
      ext x
      simp
    rwa [hsInter_eq] at hunlift

end NCIEquivNCU

end

end Papers.arxiv_2401_16210
