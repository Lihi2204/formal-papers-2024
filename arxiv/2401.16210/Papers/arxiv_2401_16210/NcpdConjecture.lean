module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antoine Amarilli, Mikaël Monet, Dan Suciu, "The Non-Cancelling Intersections Conjecture",
arXiv:2401.16210, https://arxiv.org/abs/2401.16210. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Order.UpperLower.Basic
public import Papers.arxiv_2401_16210.AdjacentPairs
public import Papers.arxiv_2401_16210.DotAlgebra
public import Papers.arxiv_2401_16210.IntersectionLattice
public import Papers.arxiv_2401_16210.TightLattice
public import Papers.arxiv_2401_16210.UnionLattice

import PaperLib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Tactic.Ring

/-!
# Alternative Formulation: Non-Cancelling Principal Downsets ($\mathrm{NCPD}$)

This module formalizes the generalized Möbius function $\hat{\mu}_{\mathbb{B}_S, \mathcal{C}}$,
non-cancelling principal downsets $\mathrm{NCPD}_{\mathbb{B}_S}(\mathcal{C})$, the $\mathrm{NCPD}$
conjecture (`conj:ncpd`), the embedding lemma (`lem:embeds`), the equivalence between the
$\mathrm{NCI}$ and $\mathrm{NCPD}$ conjectures, linearity of $\hat{\mu}$, reachability from
principal downsets (`lem:allreach`), multiplicity rigidity (`prp:ncpdfull`), and the Möbius–Euler
identity $\hat{\mu}_{\mathbb{B}_S, \mathcal{C}}(X) = (-1)^{|X|}\,\eul(\mathcal{C} \cap
\uparrow X)$ (`prp:mob-eul`) from `alt.tex` (`arXiv:2401.16210`).

## Main declarations

- `Papers.arxiv_2401_16210.muHat`, `Papers.arxiv_2401_16210.ncpdFinset`,
  `Papers.arxiv_2401_16210.ncpd`, `Papers.arxiv_2401_16210.pd`: generalized Möbius function on
  finite Boolean lattices, non-cancelling principal downsets, and all principal downsets.
- `Papers.arxiv_2401_16210.NonCancellingPrincipalDownsetsConjecture`: the $\mathrm{NCPD}$
  conjecture (`conj:ncpd`).
- `Papers.arxiv_2401_16210.finsetDownset`,
  `Papers.arxiv_2401_16210.ncpd_finsetDownset_eq_nci_principalDownset`,
`Papers.arxiv_2401_16210.nonCancellingIntersectionsConjecture_iff_ncpd`: embedding lemma
  (`lem:embeds`) and full
  equivalence $\mathrm{NCI} \leftrightarrow \mathrm{NCPD}$.
- `Papers.arxiv_2401_16210.muHat_union_of_disjoint`,
  `Papers.arxiv_2401_16210.muHat_sdiff_of_subset`: linearity of $\hat{\mu}$
  (`fact:gen-mob-linear`).
- `Papers.arxiv_2401_16210.memDotAlgebra_finsetDownset_pd`: reachability of any configuration from
  principal
  downsets below its downset closure (`lem:allreach`).
- `Papers.arxiv_2401_16210.DotTree.mult_eq_muHat_of_isValid_pd`: leaf multiplicity equals
  $\hat{\mu}$
  (`prp:ncpdfull`).
- `Papers.arxiv_2401_16210.muHat_eq_neg_one_pow_mul_eulerChar`: Möbius–Euler identity
  (`prp:mob-eul`).

## Source correspondence

Source file: `alt.tex` (`arXiv:2401.16210`):

- `\label{def:muhat}`: `Papers.arxiv_2401_16210.muHat`, `Papers.arxiv_2401_16210.muHat_def`,
  `Papers.arxiv_2401_16210.muHat_univ`.
- `\label{def:nonzeros}`: `Papers.arxiv_2401_16210.ncpdFinset`, `Papers.arxiv_2401_16210.ncpd`,
  `Papers.arxiv_2401_16210.mem_ncpd_iff`.
- `\label{conj:ncpd}`: `Papers.arxiv_2401_16210.NonCancellingPrincipalDownsetsConjecture`.
- `\label{lem:embeds}`: `Papers.arxiv_2401_16210.finsetDownset`,
  `Papers.arxiv_2401_16210.ncpd_finsetDownset_eq_nci_principalDownset`.
- Equivalence $\mathrm{NCI} \leftrightarrow \mathrm{NCPD}$:
  `Papers.arxiv_2401_16210.nonCancellingIntersectionsConjecture_iff_ncpd`.
- `\label{fact:gen-mob-linear}`: `Papers.arxiv_2401_16210.muHat_union_of_disjoint`,
  `Papers.arxiv_2401_16210.muHat_sdiff_of_subset`.
- `\label{lem:allreach}`: `Papers.arxiv_2401_16210.memDotAlgebra_finsetDownset_pd`.
- `\label{prp:ncpdfull}`: `Papers.arxiv_2401_16210.DotTree.mult_eq_muHat_of_isValid_pd`.
- `\label{prp:mob-eul}`: `Papers.arxiv_2401_16210.muHat_eq_neg_one_pow_mul_eulerChar`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2401_16210

public section

/-! ### 1. Generalized Möbius function $\hat{\mu}$ and $\mathrm{NCPD}$ -/

section MuHatAndNcpd

private noncomputable def muHatWithDec {S : Type*} [Fintype S] [DecidableEq S]
    (C : Finset (Finset S)) : Finset S → ℤ :=
  WellFounded.fix (measure fun X : Finset S ↦ (Finset.Ioi X).card).wf fun X rec ↦
    (if X ∈ C then (1 : ℤ) else 0) -
      ∑ X' ∈ (Finset.Ioi X).attach,
        rec X'.1 (Finset.card_lt_card (Finset.Ioi_ssubset_Ioi (Finset.mem_Ioi.1 X'.2)))

/-- Generalized Möbius function $\hat{\mu}_{\mathbb{B}_S, \mathcal{C}} : \mathbb{B}_S \to
\mathbb{Z}$ associated to a configuration $\mathcal{C}$ of a finite Boolean lattice. -/
noncomputable def muHat {S : Type*} [Fintype S] (C : Finset (Finset S)) : Finset S → ℤ :=
  let : DecidableEq S := Classical.decEq _
  muHatWithDec C

private lemma muHat_eq_muHatWithDec {S : Type*} [Fintype S] [DecidableEq S]
    (C : Finset (Finset S)) (X : Finset S) : muHat C X = muHatWithDec C X := by
  dsimp only [muHat]
  rw [Subsingleton.elim (Classical.decEq S) ‹DecidableEq S›]

theorem muHat_def {S : Type*} [Fintype S] [DecidableEq S] (C : Finset (Finset S))
    (X : Finset S) :
    muHat C X =
      (if X ∈ C then (1 : ℤ) else 0) - ∑ X' ∈ Finset.Ioi X, muHat C X' := by
  rw [muHat_eq_muHatWithDec]
  conv_lhs =>
    dsimp only [muHatWithDec]
    rw [WellFounded.fix_eq]
  congr 1
  simp_rw [muHat_eq_muHatWithDec]
  exact Finset.sum_attach (Finset.Ioi X) fun X' ↦ muHatWithDec C X'

@[simp]
theorem muHat_univ {S : Type*} [Fintype S] [DecidableEq S] (C : Finset (Finset S)) :
    muHat C Finset.univ = if Finset.univ ∈ C then (1 : ℤ) else 0 := by
  rw [muHat_def]
  have hIoi : Finset.Ioi (Finset.univ : Finset S) = ∅ := by
    ext X
    simp
  rw [hIoi, Finset.sum_empty, sub_zero]

private lemma muHat_induct {S : Type*} [Fintype S] [DecidableEq S] {P : Finset S → Prop}
    (hstep : ∀ X : Finset S, (∀ X' ∈ Finset.Ioi X, P X') → P X) (X : Finset S) : P X := by
  induction hn : (Finset.Ioi X).card using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    refine hstep X fun X' hX' ↦ ?_
    have hlt : (Finset.Ioi X').card < n := by
      rw [← hn]
      exact Finset.card_lt_card (Finset.Ioi_ssubset_Ioi (Finset.mem_Ioi.1 hX'))
    exact ih _ hlt X' rfl

@[simp]
theorem muHat_empty {S : Type*} [Fintype S] (X : Finset S) :
    muHat (∅ : Finset (Finset S)) X = 0 := by
  let : DecidableEq S := Classical.decEq _
  refine muHat_induct (P := fun X ↦ muHat (∅ : Finset (Finset S)) X = 0) (fun X ih ↦ ?_) X
  rw [muHat_def]
  simp [Finset.sum_eq_zero ih]

theorem muHat_eq_zero_of_notMem_isLowerSet {S : Type*} [Fintype S] {I : Finset (Finset S)}
    (hI : IsLowerSet (I : Set (Finset S))) {X : Finset S} (hXI : X ∉ I) :
    muHat I X = 0 := by
  let : DecidableEq S := Classical.decEq _
  classical
  refine muHat_induct (P := fun X ↦ X ∉ I → muHat I X = 0) (fun X ih hX ↦ ?_) X hXI
  rw [muHat_def, ite_eq_right hX, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun X' hX' ↦ ih X' hX' fun hX'I ↦ ?_
  exact hX (hI (Finset.mem_Ioi.1 hX').le hX'I)

theorem muHat_singleton_Iic {S : Type*} [Fintype S] [DecidableEq S] (Y X : Finset S) :
    muHat (Finset.Iic Y) X = if X = Y then 1 else 0 := by
  refine muHat_induct (P := fun X ↦ muHat (Finset.Iic Y) X = if X = Y then 1 else 0)
    (fun X ih ↦ ?_) X
  rw [muHat_def]
  have hsum : ∑ X' ∈ Finset.Ioi X, muHat (Finset.Iic Y) X' =
      ∑ X' ∈ Finset.Ioi X, if X' = Y then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl ih
  rw [hsum, Finset.sum_ite_eq']
  simp only [Finset.mem_Ioi, Finset.mem_Iic]
  by_cases hXY : X = Y
  · subst hXY
    simp
  · rw [ite_eq_right hXY]
    by_cases hle : X ≤ Y
    · have hlt : X < Y := lt_of_le_of_ne hle hXY
      simp [hle, hlt]
    · have hnlt : ¬ X < Y := fun h ↦ hle h.le
      simp [hle, hnlt]

/-- Finset of non-cancelling principal downsets $\mathrm{NCPD}_{\mathbb{B}_S}(\mathcal{C})$. -/
noncomputable def ncpdFinset {S : Type*} [Fintype S] (C : Finset (Finset S)) :
    Finset (Finset (Finset S)) :=
  let : DecidableEq S := Classical.decEq _
  let : DecidableEq (Finset S) := Classical.decEq _
  (Finset.univ.filter fun X : Finset S ↦ muHat C X ≠ 0).image Finset.Iic

/-- Set family of non-cancelling principal downsets $\mathrm{NCPD}_{\mathbb{B}_S}(\mathcal{C})$
viewed as subsets of `Finset S`. -/
noncomputable def ncpd {S : Type*} [Fintype S] (C : Finset (Finset S)) : Set (Set (Finset S)) :=
  {U : Set (Finset S) | ∃ X : Finset S, muHat C X ≠ 0 ∧ Set.Iic X = U}

@[simp, grind =]
theorem mem_ncpd_iff {S : Type*} [Fintype S] {C : Finset (Finset S)} {U : Set (Finset S)} :
    U ∈ ncpd C ↔ ∃ X : Finset S, muHat C X ≠ 0 ∧ Set.Iic X = U :=
  Iff.rfl

theorem mem_ncpd_of_muHat_ne_zero {S : Type*} [Fintype S] {C : Finset (Finset S)}
    {X : Finset S} (hX : muHat C X ≠ 0) : Set.Iic X ∈ ncpd C :=
  ⟨X, hX, rfl⟩

/-- The set of all principal downsets $\mathrm{PD}(\mathbb{B}_S) = \{\downarrow_{\mathbb{B}_S}(X)
\mid X \in \mathbb{B}_S\}$. -/
def pd (S : Type*) : Set (Set (Finset S)) :=
  Set.range Set.Iic

@[simp, grind =]
theorem mem_pd_iff {S : Type*} {U : Set (Finset S)} :
    U ∈ pd S ↔ ∃ X : Finset S, Set.Iic X = U :=
  Iff.rfl

theorem ncpd_subset_pd {S : Type*} [Fintype S] (C : Finset (Finset S)) :
    ncpd C ⊆ pd S :=
  fun _ ⟨X, _, hX⟩ ↦ ⟨X, hX⟩

universe u in
/-- **The $\mathrm{NCPD}$ Conjecture**: for every finite type `S` and every downset `I` of
`Finset S`, `I` belongs to the partial dot-algebra generated by $\mathrm{NCPD}_{\mathbb{B}_S}(I)$.
-/
def NonCancellingPrincipalDownsetsConjecture : Prop :=
  ∀ {S : Type u} [Fintype S] {I : Finset (Finset S)},
    IsLowerSet (I : Set (Finset S)) → MemDotAlgebra (ncpd I) (I : Set (Finset S))

universe u in
theorem nonCancellingPrincipalDownsetsConjecture_def :
    NonCancellingPrincipalDownsetsConjecture.{u} ↔
      ∀ {S : Type u} [Fintype S] {I : Finset (Finset S)},
        IsLowerSet (I : Set (Finset S)) → MemDotAlgebra (ncpd I) (I : Set (Finset S)) :=
  Iff.rfl

end MuHatAndNcpd

/-! ### 2. Embedding lemma (`lem:embeds`) and equivalence -/

section EmbeddingAndEquiv

/-- The downset $\downarrow_{\mathbb{B}_S}(\mathcal{F})$ generated by a finite family
`F : Finset (Finset S)`. -/
noncomputable def finsetDownset {S : Type*} [Fintype S] (F : Finset (Finset S)) :
    Finset (Finset S) :=
  let : DecidableEq S := Classical.decEq _
  let : DecidableEq (Finset S) := Classical.decEq _
  Finset.univ.filter fun Y : Finset S ↦ ∃ X ∈ F, Y ⊆ X

@[simp, grind =]
theorem mem_finsetDownset {S : Type*} [Fintype S] {F : Finset (Finset S)} {Y : Finset S} :
    Y ∈ finsetDownset F ↔ ∃ X ∈ F, Y ⊆ X := by
  classical
  simp [finsetDownset]

theorem isLowerSet_finsetDownset {S : Type*} [Fintype S] (F : Finset (Finset S)) :
    IsLowerSet (finsetDownset F : Set (Finset S)) := by
  intro Y Z hZY hY
  rw [Finset.mem_coe, mem_finsetDownset] at hY ⊢
  obtain ⟨X, hXF, hYX⟩ := hY
  exact ⟨X, hXF, hZY.trans hYX⟩

theorem finsetDownset_eq_self_of_isLowerSet {S : Type*} [Fintype S] {I : Finset (Finset S)}
    (hI : IsLowerSet (I : Set (Finset S))) : finsetDownset I = I := by
  ext Y
  rw [mem_finsetDownset]
  exact ⟨fun ⟨X, hXI, hYX⟩ ↦ hI hYX hXI, fun hYI ↦ ⟨Y, hYI, Finset.Subset.rfl⟩⟩

private noncomputable def principalImageFamily {S : Type*} (F : Finset (Finset S)) :
    Finset (Set (Finset S)) :=
  let : DecidableEq (Set (Finset S)) := Classical.decEq _
  F.image fun X ↦ Set.Iic X

private lemma mem_principalImageFamily {S : Type*} {F : Finset (Finset S)}
    {U : Set (Finset S)} :
    U ∈ principalImageFamily F ↔ ∃ X ∈ F, Set.Iic X = U := by
  classical
  simp [principalImageFamily]

private lemma sUnion_principalImageFamily {S : Type*} [Fintype S] (F : Finset (Finset S)) :
    ⋃₀ (principalImageFamily F : Set (Set (Finset S))) =
      (finsetDownset F : Set (Finset S)) := by
  ext Y
  simp only [Set.mem_sUnion, Finset.mem_coe, mem_principalImageFamily, mem_finsetDownset]
  constructor
  · rintro ⟨_, ⟨X, hXF, rfl⟩, hYX⟩
    exact ⟨X, hXF, hYX⟩
  · rintro ⟨X, hXF, hYX⟩
    exact ⟨Set.Iic X, ⟨X, hXF, rfl⟩, hYX⟩

private lemma isNonTrivial_principalImageFamily {S : Type*} {F : Finset (Finset S)}
    (hFne : F.Nonempty) (hFtop : ∀ X ∈ F, ∃ Y ∈ F, ¬ Y ⊆ X) :
    IsNonTrivialFamily (principalImageFamily F) := by
  refine isNonTrivialFamily_iff.2 ⟨hFne.image _, fun U hU heq ↦ ?_⟩
  obtain ⟨X, hXF, rfl⟩ := mem_principalImageFamily.1 hU
  obtain ⟨Y, hYF, hnot⟩ := hFtop X hXF
  have hmem : Y ∈ ⋃₀ (principalImageFamily F : Set (Set (Finset S))) :=
    Set.mem_sUnion.2 ⟨Set.Iic Y, Finset.mem_coe.2 (mem_principalImageFamily.2 ⟨Y, hYF, rfl⟩),
      Set.mem_Iic.2 le_rfl⟩
  rw [← heq] at hmem
  exact hnot hmem

private lemma familyInter_principalImageFamily {S : Type*} [DecidableEq S]
    [DecidableEq (Set (Finset S))] {F T : Finset (Finset S)} (hT : T.Nonempty) :
    familyInter (principalImageFamily F) (T.image Set.Iic) =
      Set.Iic (T.inf' hT id) := by
  rw [familyInter_of_nonempty _ (hT.image _)]
  ext Z
  simp only [Set.mem_sInter, Finset.mem_coe, Finset.mem_image, Set.mem_Iic,
    Finset.le_inf'_iff, id_eq]
  constructor
  · intro h X hXT
    exact h (Set.Iic X) ⟨X, hXT, rfl⟩
  · rintro h _ ⟨X, hXT, rfl⟩
    exact h X hXT

private lemma mem_intersectionLatticeCarrier_principalImage {S : Type*} [DecidableEq S]
    {F : Finset (Finset S)} {U : Set (Finset S)} :
    U ∈ intersectionLatticeCarrier (principalImageFamily F) ↔
      U = ⋃₀ (principalImageFamily F : Set (Set (Finset S))) ∨
        ∃ T ⊆ F, ∃ hT : T.Nonempty, U = Set.Iic (T.inf' hT id) := by
  let : DecidableEq (Set (Finset S)) := Classical.decEq _
  rw [mem_intersectionLatticeCarrier]
  constructor
  · rintro ⟨T', hT'sub, rfl⟩
    dsimp only [principalImageFamily] at hT'sub
    obtain ⟨T, hTF, rfl⟩ := Finset.subset_image_iff.1 hT'sub
    by_cases hTe : T = ∅
    · subst hTe
      rw [Finset.image_empty, familyInter_empty]
      exact Or.inl rfl
    · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.2 hTe
      exact Or.inr ⟨T, hTF, hTne, familyInter_principalImageFamily hTne⟩
  · rintro (rfl | ⟨T, hTF, hTne, rfl⟩)
    · exact ⟨∅, Finset.empty_subset _, familyInter_empty _⟩
    · refine ⟨T.image Set.Iic, Finset.image_subset_iff.2 fun X hX ↦
        mem_principalImageFamily.2 ⟨X, hTF hX, rfl⟩, familyInter_principalImageFamily hTne⟩

private noncomputable def principalCenter {S : Type*} [Fintype S] (U : Set (Finset S)) :
    Finset S :=
  let : DecidablePred (· ∈ U) := Classical.decPred _
  let : DecidableEq S := Classical.decEq _
  (Finset.univ.filter (· ∈ U)).sup id

private lemma principalCenter_Iic {S : Type*} [Fintype S] (X : Finset S) :
    principalCenter (Set.Iic X) = X := by
  let : DecidableEq S := Classical.decEq _
  dsimp only [principalCenter]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun Z hZ ↦ ?_
    exact Set.mem_Iic.1 ((@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ Z).1 hZ).2
  · have hmem : X ∈ @Finset.filter (Finset S) (· ∈ (Set.Iic X : Set (Finset S)))
        (Classical.decPred _) Finset.univ :=
      (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ X).2
        ⟨Finset.mem_univ X, Set.mem_Iic.2 le_rfl⟩
    exact Finset.le_sup (f := id) hmem

private lemma setIic_eq_iff {S : Type*} {X Y : Finset S} :
    (Set.Iic X : Set (Finset S)) = Set.Iic Y ↔ X = Y := by
  constructor
  · intro heq
    have h1 : X ∈ (Set.Iic Y : Set (Finset S)) := heq ▸ Set.mem_Iic.2 le_rfl
    have h2 : Y ∈ (Set.Iic X : Set (Finset S)) := heq.symm ▸ Set.mem_Iic.2 le_rfl
    exact le_antisymm h1 h2
  · rintro rfl; rfl

/-- **Embedding lemma (`lem:embeds`)**: for a finite type `S` and a non-trivial family
`F : Finset (Finset S)` (no member contains all other members), the non-cancelling principal
downsets of `finsetDownset F` equal the non-cancelling intersections of the principal-downset
intersection lattice `{Set.Iic X | X ∈ F}`. -/
theorem ncpd_finsetDownset_eq_nci_principalDownset {S : Type*} [Fintype S]
    {F : Finset (Finset S)} (hFne : F.Nonempty) (hFtop : ∀ X ∈ F, ∃ Y ∈ F, ¬ Y ⊆ X) :
    ncpd (finsetDownset F) =
      (nci (F.image fun X : Finset S ↦ (Set.Iic X : Set (Finset S))) :
        Set (Set (Finset S))) := by
  let : DecidableEq S := Classical.decEq _
  classical
  let F' := principalImageFamily F
  have hF'eq : (F.image fun X : Finset S ↦ (Set.Iic X : Set (Finset S))) = F' := by
    dsimp only [F', principalImageFamily]
    congr 1
  rw [hF'eq]
  have hF' : IsNonTrivialFamily F' := isNonTrivial_principalImageFamily hFne hFtop
  let I := finsetDownset F
  have hIlower : IsLowerSet (I : Set (Finset S)) := isLowerSet_finsetDownset F
  have hIic_mem : ∀ {T : Finset (Finset S)}, T ⊆ F → (hT : T.Nonempty) →
      Set.Iic (T.inf' hT id) ∈ intersectionLatticeCarrier F' := by
    intro T hTF hT
    exact mem_intersectionLatticeCarrier_principalImage.2 (Or.inr ⟨T, hTF, hT, rfl⟩)
  have hIic_ne_top : ∀ {T : Finset (Finset S)}, T ⊆ F → (hT : T.Nonempty) →
      Set.Iic (T.inf' hT id) ≠ ⋃₀ (F' : Set (Set (Finset S))) := by
    intro T hTF hT heq
    obtain ⟨X₀, hX₀⟩ := hT
    obtain ⟨Y, hYF, hnot⟩ := hFtop X₀ (hTF hX₀)
    have hYmem : Y ∈ ⋃₀ (F' : Set (Set (Finset S))) := by
      rw [sUnion_principalImageFamily]
      exact Finset.mem_coe.2 (mem_finsetDownset.2 ⟨Y, hYF, Finset.Subset.rfl⟩)
    rw [← heq] at hYmem
    exact hnot ((Set.mem_Iic.1 hYmem).trans (Finset.inf'_le id hX₀))
  have hXY_eq_self : ∀ {T : Finset (Finset S)} (hTF : T ⊆ F) (hT : T.Nonempty),
      let Y := T.inf' hT id
      ∃ hTY : (F.filter (Y ⊆ ·)).Nonempty, Y = (F.filter (Y ⊆ ·)).inf' hTY id := by
    intro T hTF hT Y
    have hT' := hT
    obtain ⟨X₀, hX₀⟩ := hT'
    have hTY : (F.filter (Y ⊆ ·)).Nonempty :=
      ⟨X₀, Finset.mem_filter.2 ⟨hTF hX₀, Finset.inf'_le id hX₀⟩⟩
    refine ⟨hTY, le_antisymm ?_ ?_⟩
    · exact Finset.le_inf' hTY id fun X hX ↦ (Finset.mem_filter.1 hX).2
    · exact Finset.le_inf' hT id fun X hXT ↦
        Finset.inf'_le id (Finset.mem_filter.2 ⟨hTF hXT, Finset.inf'_le id hXT⟩)
  have hmu_formula : ∀ Y : Finset S,
      if hY : Y ∈ I then
        let TY := F.filter (Y ⊆ ·)
        have hTYne : TY.Nonempty := by
          obtain ⟨X, hXF, hYX⟩ := mem_finsetDownset.1 hY
          exact ⟨X, Finset.mem_filter.2 ⟨hXF, hYX⟩⟩
        let XY := TY.inf' hTYne id
        if hYeq : Y = XY then
          muHat I Y =
            -posetMu (⟨Set.Iic XY, hIic_mem (Finset.filter_subset _ F) hTYne⟩ :
              IntersectionLattice F') ⊤
        else muHat I Y = 0
      else muHat I Y = 0 := by
    refine muHat_induct (P := fun Y ↦ _) (fun Y ih ↦ ?_)
    by_cases hY : Y ∈ I
    · rw [dite_eq_left hY]
      let TY := F.filter (Y ⊆ ·)
      have hTYne : TY.Nonempty := by
        obtain ⟨X, hXF, hYX⟩ := mem_finsetDownset.1 hY
        exact ⟨X, Finset.mem_filter.2 ⟨hXF, hYX⟩⟩
      let XY := TY.inf' hTYne id
      have hYleXY : Y ≤ XY := Finset.le_inf' hTYne id fun X hX ↦ (Finset.mem_filter.1 hX).2
      by_cases hYeq : Y = XY
      · rw [dite_eq_left hYeq]
        rw [muHat_def, ite_eq_left hY]
        let YL : IntersectionLattice F' :=
          ⟨Set.Iic XY, hIic_mem (Finset.filter_subset _ F) hTYne⟩
        let pPred : Finset S → Prop :=
          fun Z ↦ ∃ hTZ : (F.filter (Z ⊆ ·)).Nonempty, Z = (F.filter (Z ⊆ ·)).inf' hTZ id
        have hsum_zero : ∀ Y' ∈ Finset.Ioi Y, ¬ pPred Y' → muHat I Y' = 0 := by
          intro Y' hY' hnot
          have hih := ih Y' hY'
          by_cases hY'I : Y' ∈ I
          · rw [dite_eq_left hY'I] at hih
            obtain ⟨X, hXF, hYX⟩ := mem_finsetDownset.1 hY'I
            have hne : (F.filter (Y' ⊆ ·)).Nonempty := ⟨X, Finset.mem_filter.2 ⟨hXF, hYX⟩⟩
            rw [dite_eq_right (fun heq ↦ hnot ⟨hne, heq⟩)] at hih
            exact hih
          · rw [dite_eq_right hY'I] at hih
            exact hih
        have hsum_nbij :
            ∑ Y' ∈ (Finset.Ioi Y).filter pPred, muHat I Y' =
              ∑ U ∈ Finset.Ioo YL ⊤, (-posetMu U ⊤) := by
          refine Finset.sum_nbij'
            (fun Y' ↦
              if hmem : ∃ h : Y' ∈ Finset.Ioi Y ∧ pPred Y', True then
                ⟨Set.Iic Y', by
                  have hIic := hIic_mem (Finset.filter_subset _ F) hmem.1.2.1
                  rwa [← hmem.1.2.2] at hIic⟩
              else ⊤)
            (fun U ↦ principalCenter U.1) ?_ ?_ ?_ ?_ ?_
          · intro Y' hY'
            rw [Finset.mem_filter] at hY'
            have hcond : ∃ _ : Y' ∈ Finset.Ioi Y ∧ pPred Y', True := ⟨hY', trivial⟩
            rw [dite_eq_left hcond, Finset.mem_Ioo]
            refine ⟨?_, ?_⟩
            · change Set.Iic XY ⊂ Set.Iic Y'
              rw [← hYeq]
              refine ssubset_iff_subset_ne.2
                ⟨Set.Iic_subset_Iic.2 (Finset.mem_Ioi.1 hY'.1).le, fun heq ↦ ?_⟩
              exact (Finset.mem_Ioi.1 hY'.1).ne (setIic_eq_iff.1 heq)
            · refine lt_of_le_of_ne le_top fun htop ↦ ?_
              have hval := congrArg Subtype.val htop
              rw [IntersectionLattice.top_val] at hval
              change Set.Iic Y' = ⋃₀ (F' : Set (Set (Finset S))) at hval
              rw [hY'.2.2] at hval
              exact hIic_ne_top (Finset.filter_subset _ F) hY'.2.1 hval
          · intro U hU
            rw [Finset.mem_Ioo] at hU
            rw [Finset.mem_filter, Finset.mem_Ioi]
            rcases mem_intersectionLatticeCarrier_principalImage.1 U.2 with
              htop | ⟨T, hTF, hTne, hUeq⟩
            · exfalso
              exact hU.2.ne (Subtype.ext htop)
            · have hcenter : principalCenter U.1 = T.inf' hTne id := by
                rw [hUeq, principalCenter_Iic]
              rw [hcenter]
              refine ⟨?_, hXY_eq_self hTF hTne⟩
              have hlt : YL < U := hU.1
              have hle : Set.Iic XY ⊆ Set.Iic (T.inf' hTne id) := by
                have hle' : YL.1 ⊆ U.1 := hlt.le
                rw [hUeq] at hle'
                exact hle'
              have hYle : Y ≤ T.inf' hTne id := by
                rw [hYeq]
                exact Set.mem_Iic.1 (hle (Set.mem_Iic.2 le_rfl))
              refine lt_of_le_of_ne hYle fun heq ↦ hlt.ne (Subtype.ext ?_)
              change Set.Iic XY = U.1
              rw [hUeq, ← heq, ← hYeq]
          · intro Y' hY'
            rw [Finset.mem_filter] at hY'
            have hcond : ∃ _ : Y' ∈ Finset.Ioi Y ∧ pPred Y', True := ⟨hY', trivial⟩
            rw [dite_eq_left hcond]
            exact principalCenter_Iic Y'
          · intro U hU
            rw [Finset.mem_Ioo] at hU
            rcases mem_intersectionLatticeCarrier_principalImage.1 U.2 with
              htop | ⟨T, hTF, hTne, hUeq⟩
            · exfalso
              exact hU.2.ne (Subtype.ext htop)
            · have hcenter : principalCenter U.1 = T.inf' hTne id := by
                rw [hUeq, principalCenter_Iic]
              have hmemI : T.inf' hTne id ∈ Finset.Ioi Y ∧ pPred (T.inf' hTne id) := by
                refine ⟨Finset.mem_Ioi.2 ?_, hXY_eq_self hTF hTne⟩
                have hle : YL.1 ⊆ U.1 := hU.1.le
                rw [hUeq] at hle
                have hYle : Y ≤ T.inf' hTne id := by
                  rw [hYeq]
                  exact Set.mem_Iic.1 (hle (Set.mem_Iic.2 le_rfl))
                refine lt_of_le_of_ne hYle fun heq ↦ hU.1.ne (Subtype.ext ?_)
                change Set.Iic XY = U.1
                rw [hUeq, ← heq, ← hYeq]
              have hcond : ∃ _ : principalCenter U.1 ∈ Finset.Ioi Y ∧ pPred (principalCenter U.1),
                  True := ⟨by rwa [hcenter], trivial⟩
              rw [dite_eq_left hcond]
              apply Subtype.ext
              change Set.Iic (principalCenter U.1) = U.1
              rw [hcenter, ← hUeq]
          · intro Y' hY'
            rw [Finset.mem_filter] at hY'
            have hcond : ∃ _ : Y' ∈ Finset.Ioi Y ∧ pPred Y', True := ⟨hY', trivial⟩
            rw [dite_eq_left hcond]
            have hih := ih Y' hY'.1
            have hY'I : Y' ∈ I := by
              obtain ⟨X, hXF⟩ := hY'.2.1
              exact mem_finsetDownset.2
                ⟨X, (Finset.mem_filter.1 hXF).1, (Finset.mem_filter.1 hXF).2⟩
            rw [dite_eq_left hY'I] at hih
            have hY'eq : Y' = (F.filter (Y' ⊆ ·)).inf' _ id := hY'.2.2
            rw [dite_eq_left hY'eq] at hih
            rw [hih]
            congr 2
            apply Subtype.ext
            exact congrArg Set.Iic hY'eq.symm
        rw [← Finset.sum_filter_of_ne (p := pPred)
            (fun Y' hY' hmu ↦ by_contra fun hnot ↦ hmu (hsum_zero Y' hY' hnot)),
          hsum_nbij, Finset.sum_neg_distrib, sub_neg_eq_add]
        have hYLne' : YL ≠ ⊤ := fun heq ↦
          hIic_ne_top (Finset.filter_subset _ F) hTYne (congrArg Subtype.val heq)
        rw [posetMu_eq_neg_sum_Ioc_of_ne hYLne']
        have hIoc : Finset.Ioc YL ⊤ = insert ⊤ (Finset.Ioo YL ⊤) := by
          ext W
          simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]
          constructor
          · rintro ⟨hYW, _⟩
            rcases eq_or_lt_of_le (le_top : W ≤ ⊤) with rfl | hW
            · exact Or.inl rfl
            · exact Or.inr ⟨hYW, hW⟩
          · rintro (rfl | ⟨hYW, hW⟩)
            · exact ⟨lt_of_le_of_ne le_top hYLne', le_rfl⟩
            · exact ⟨hYW, hW.le⟩
        have htop_not : (⊤ : IntersectionLattice F') ∉ Finset.Ioo YL ⊤ := by simp
        rw [hIoc, Finset.sum_insert htop_not, posetMu_self]
        ring
      · rw [dite_eq_right hYeq]
        rw [muHat_def, ite_eq_left hY]
        have hYltXY : Y < XY := lt_of_le_of_ne hYleXY hYeq
        have hXY_in_I : XY ∈ I := by
          obtain ⟨X, hXF⟩ := hTYne
          exact mem_finsetDownset.2 ⟨X, (Finset.mem_filter.1 hXF).1, Finset.inf'_le id hXF⟩
        have hsplit : ∑ Y' ∈ Finset.Ioi Y, muHat I Y' =
            muHat I XY + ∑ Y' ∈ Finset.Ioi XY, muHat I Y' := by
          have hsub : Finset.Ici XY ⊆ Finset.Ioi Y :=
            fun Z hZ ↦ Finset.mem_Ioi.2 (lt_of_lt_of_le hYltXY (Finset.mem_Ici.1 hZ))
          rw [← Finset.sum_subset hsub]
          · have hIci : Finset.Ici XY = insert XY (Finset.Ioi XY) := by
              ext Z
              simp only [Finset.mem_Ici, Finset.mem_insert, Finset.mem_Ioi]
              exact le_iff_eq_or_lt.trans (by simp [eq_comm])
            have hnot : XY ∉ Finset.Ioi XY := by simp
            rw [hIci, Finset.sum_insert hnot]
          · intro Y' hY' hnot
            by_cases hY'I : Y' ∈ I
            · have hih := ih Y' hY'
              rw [dite_eq_left hY'I] at hih
              obtain ⟨X, hXF, hYX⟩ := mem_finsetDownset.1 hY'I
              have hTY'ne : (F.filter (Y' ⊆ ·)).Nonempty :=
                ⟨X, Finset.mem_filter.2 ⟨hXF, hYX⟩⟩
              by_cases hY'eq : Y' = (F.filter (Y' ⊆ ·)).inf' hTY'ne id
              · exfalso
                apply hnot
                rw [Finset.mem_Ici]
                have hY'gt : Y < Y' := Finset.mem_Ioi.1 hY'
                have hsubF : F.filter (Y' ⊆ ·) ⊆ TY :=
                  fun X hX ↦ Finset.mem_filter.2
                    ⟨(Finset.mem_filter.1 hX).1, hY'gt.le.trans (Finset.mem_filter.1 hX).2⟩
                rw [hY'eq]
                exact Finset.le_inf' hTY'ne id fun X hX ↦ Finset.inf'_le id (hsubF hX)
              · rw [dite_eq_right hY'eq] at hih
                exact hih
            · exact muHat_eq_zero_of_notMem_isLowerSet hIlower hY'I
        rw [hsplit]
        have hXY_def := muHat_def I XY
        rw [ite_eq_left hXY_in_I] at hXY_def
        linarith
    · rw [dite_eq_right hY]
      exact muHat_eq_zero_of_notMem_isLowerSet hIlower hY
  ext U
  rw [mem_ncpd_iff, Finset.mem_coe, mem_nci_iff]
  constructor
  · rintro ⟨Y, hmu, rfl⟩
    have hY := hmu_formula Y
    by_cases hYI : Y ∈ I
    · rw [dite_eq_left hYI] at hY
      obtain ⟨X, hXF, hYX⟩ := mem_finsetDownset.1 hYI
      have hTY : (F.filter (Y ⊆ ·)).Nonempty := ⟨X, Finset.mem_filter.2 ⟨hXF, hYX⟩⟩
      by_cases hYeq : Y = (F.filter (Y ⊆ ·)).inf' hTY id
      · rw [dite_eq_left hYeq] at hY
        have hcar := hIic_mem (Finset.filter_subset _ F) hTY
        rw [← hYeq] at hcar
        refine ⟨hcar, ?_, ?_⟩
        · have hne := hIic_ne_top (Finset.filter_subset _ F) hTY
          rwa [← hYeq] at hne
        · intro hzero
          apply hmu
          rw [hY]
          have heq : (⟨Set.Iic Y, hcar⟩ : IntersectionLattice F') =
              ⟨Set.Iic ((F.filter (Y ⊆ ·)).inf' hTY id), hIic_mem (Finset.filter_subset _ F) hTY⟩ :=
            Subtype.ext (congrArg Set.Iic hYeq)
          rw [← heq, hzero, neg_zero]
      · rw [dite_eq_right hYeq] at hY
        exact absurd hY hmu
    · rw [dite_eq_right hYI] at hY
      exact absurd hY hmu
  · rintro ⟨hUcar, hUne, hUmu⟩
    rcases mem_intersectionLatticeCarrier_principalImage.1 hUcar with htop | ⟨T, hTF, hTne, rfl⟩
    · exact absurd htop hUne
    · refine ⟨T.inf' hTne id, ?_, rfl⟩
      have hYI : T.inf' hTne id ∈ I := by
        obtain ⟨X₀, hX₀⟩ := hTne
        exact mem_finsetDownset.2 ⟨X₀, hTF hX₀, Finset.inf'_le id hX₀⟩
      have hY := hmu_formula (T.inf' hTne id)
      rw [dite_eq_left hYI] at hY
      obtain ⟨hTY, hYeq⟩ := hXY_eq_self hTF hTne
      rw [dite_eq_left hYeq] at hY
      rw [hY]
      intro hzero
      apply hUmu
      have heq : (⟨Set.Iic (T.inf' hTne id), hUcar⟩ : IntersectionLattice F') =
          ⟨Set.Iic ((F.filter (T.inf' hTne id ⊆ ·)).inf' hTY id),
            hIic_mem (Finset.filter_subset _ F) hTY⟩ :=
        Subtype.ext (congrArg Set.Iic hYeq)
      rw [heq]
      linarith

universe u in
/-- **Equivalence of $\mathrm{NCI}$ and $\mathrm{NCPD}$**: the Non-Cancelling Intersections
Conjecture holds if and only if the Non-Cancelling Principal Downsets Conjecture holds. -/
theorem nonCancellingIntersectionsConjecture_iff_ncpd :
    NonCancellingIntersectionsConjecture.{u} ↔ NonCancellingPrincipalDownsetsConjecture.{u} := by
  rw [nonCancellingIntersectionsConjecture_iff_tight,
    tightNonCancellingIntersectionsConjecture_def, nonCancellingPrincipalDownsetsConjecture_def]
  constructor
  · intro hTight S _ I hI
    classical
    by_cases hIe : I = ∅
    · subst hIe
      rw [Finset.coe_empty]
      exact .empty
    · by_cases hprin : ∃ X : Finset S, (I : Set (Finset S)) = Set.Iic X
      · obtain ⟨X, hX⟩ := hprin
        have hX' : (I : Set (Finset S)) = (Finset.Iic X : Finset (Finset S)) := by
          rw [Finset.coe_Iic]
          exact hX
        have hIX : I = Finset.Iic X := Finset.coe_inj.1 hX'
        have hmu : muHat I X = 1 := by
          rw [hIX, muHat_singleton_Iic, ite_eq_left rfl]
        rw [hX]
        exact .mem (mem_ncpd_of_muHat_ne_zero (by rw [hmu]; exact one_ne_zero))
      · have hIne : I.Nonempty := Finset.nonempty_iff_ne_empty.2 hIe
        have hItop : ∀ X ∈ I, ∃ Y ∈ I, ¬ Y ⊆ X := by
          intro X hXI
          by_contra hAll
          push Not at hAll
          apply hprin
          refine ⟨X, ?_⟩
          ext Y
          simp only [Finset.mem_coe, Set.mem_Iic]
          exact ⟨fun hYI ↦ hAll Y hYI, fun hYX ↦ hI hYX hXI⟩
        let F' := I.image fun X : Finset S ↦ (Set.Iic X : Set (Finset S))
        have hF' : IsNonTrivialFamily F' := isNonTrivial_principalImageFamily hIne hItop
        have hTightNCI : NonCancellingIntersectionsConjecture.{u} :=
          nonCancellingIntersectionsConjecture_iff_tight.2
            (tightNonCancellingIntersectionsConjecture_def.2 hTight)
        have hmem := (nonCancellingIntersectionsConjecture_def.1 hTightNCI) hF'
        have hncpd := ncpd_finsetDownset_eq_nci_principalDownset hIne hItop
        rw [finsetDownset_eq_self_of_isLowerSet hI] at hncpd
        have hsUnion : ⋃₀ (F' : Set (Set (Finset S))) = (I : Set (Finset S)) := by
          change ⋃₀ (principalImageFamily I : Set (Set (Finset S))) = _
          rw [sUnion_principalImageFamily, finsetDownset_eq_self_of_isLowerSet hI]
        rw [hsUnion, ← hncpd] at hmem
        exact hmem
  · intro hNCPD α F hF hT
    classical
    have hfinS : (⋃₀ (F : Set (Set α))).Finite := hT.finite_sUnion hF
    let S := ↥(⋃₀ (F : Set (Set α)))
    let : Fintype S := hfinS.fintype
    let : DecidableEq S := Classical.decEq _
    let : DecidableEq (Set (Finset S)) := Classical.decEq _
    let emb : Set α → Finset S := fun X ↦ Finset.univ.filter fun s : S ↦ s.1 ∈ X
    let F_S : Finset (Finset S) := F.image emb
    have memb_sub : ∀ {X Y : Set α}, X ⊆ ⋃₀ (F : Set (Set α)) →
        (emb X ⊆ emb Y ↔ X ⊆ Y) := by
      intro X Y hXsub
      constructor
      · intro h x hx
        have hxS : x ∈ ⋃₀ (F : Set (Set α)) := hXsub hx
        have hmem : (⟨x, hxS⟩ : S) ∈ emb Y := h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)
        exact (Finset.mem_filter.1 hmem).2
      · intro h s hs
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h (Finset.mem_filter.1 hs).2⟩
    have hFS_ne : F_S.Nonempty := hF.nonempty.image emb
    have hFS_top : ∀ X ∈ F_S, ∃ Y ∈ F_S, ¬ Y ⊆ X := by
      intro X hX
      rw [Finset.mem_image] at hX
      rcases hX with ⟨A, hAF, rfl⟩
      have hne : A ≠ ⋃₀ (F : Set (Set α)) := hF.ne_sUnion hAF
      have hss : A ⊂ ⋃₀ (F : Set (Set α)) := hF.ssubset_sUnion hAF
      obtain ⟨x, hxU, hxA⟩ := Set.ssubset_iff_subset_ne.1 hss |>.1 |> fun _ ↦
        Set.not_subset.1 (fun hsub ↦ hne (Set.Subset.antisymm (Set.subset_sUnion_of_mem hAF) hsub))
      obtain ⟨B, hBF, hxB⟩ := Set.mem_sUnion.1 hxU
      refine ⟨emb B, Finset.mem_image_of_mem emb hBF, fun hsub ↦ ?_⟩
      have hmem : (⟨x, hxU⟩ : S) ∈ emb A := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxB⟩)
      exact hxA (Finset.mem_filter.1 hmem).2
    let I := finsetDownset F_S
    have hI : IsLowerSet (I : Set (Finset S)) := isLowerSet_finsetDownset F_S
    have hmemI : MemDotAlgebra (ncpd I) (I : Set (Finset S)) := hNCPD hI
    let F' := principalImageFamily F_S
    have hF' : IsNonTrivialFamily F' := isNonTrivial_principalImageFamily hFS_ne hFS_top
    have hncpd := ncpd_finsetDownset_eq_nci_principalDownset hFS_ne hFS_top
    have hsUnion' : ⋃₀ (F' : Set (Set (Finset S))) = (I : Set (Finset S)) :=
      sUnion_principalImageFamily F_S
    rw [hncpd, ← hsUnion'] at hmemI
    have hfull' : IsFull F' := by
      rw [isFull_def]
      intro U' hU'
      rcases mem_intersectionLatticeCarrier_principalImage.1 U'.2 with htop | ⟨T_S, hTF, hTne, hUeq⟩
      · exact absurd (Subtype.ext htop) hU'
      · let X := T_S.inf' hTne id
        have hxU : X ∈ ⋃₀ (F' : Set (Set (Finset S))) := by
          rw [hsUnion', Finset.mem_coe, mem_finsetDownset]
          obtain ⟨A₀, hA₀⟩ := hTne
          exact ⟨A₀, hTF hA₀, Finset.inf'_le id hA₀⟩
        refine ⟨X, mem_minFiber.2 ⟨hxU, le_antisymm ?_ ?_⟩⟩
        · rw [minContaining_le_iff hxU U', hUeq]
          exact Set.mem_Iic.2 le_rfl
        · have hmin_ne : minContaining F' X ≠ ⊤ := minContaining_ne_top hF' hxU
          rcases mem_intersectionLatticeCarrier_principalImage.1 (minContaining F' X).2 with
            htop | ⟨T₂, hT₂F, hT₂ne, hT₂eq⟩
          · exact absurd (Subtype.ext htop) hmin_ne
          · have hmem_min : X ∈ (minContaining F' X).1 := mem_minContaining hxU
            rw [hT₂eq, Set.mem_Iic] at hmem_min
            change U'.1 ⊆ (minContaining F' X).1
            rw [hUeq, hT₂eq]
            exact Set.Iic_subset_Iic.2 hmem_min
    have hIic_mem' : ∀ {T : Finset (Finset S)}, T ⊆ F_S → (hT : T.Nonempty) →
        Set.Iic (T.inf' hT id) ∈ intersectionLatticeCarrier F' :=
      fun hT hTne ↦ mem_intersectionLatticeCarrier_principalImage.2 (Or.inr ⟨_, hT, hTne, rfl⟩)
    have hIic_ne_top' : ∀ {T : Finset (Finset S)}, T ⊆ F_S → (hT : T.Nonempty) →
        Set.Iic (T.inf' hT id) ≠ ⋃₀ (F' : Set (Set (Finset S))) := by
      intro T hTF hTne heq
      obtain ⟨X₀, hX₀⟩ := hTne
      obtain ⟨Y, hYF, hnot⟩ := hFS_top X₀ (hTF hX₀)
      have hYmem : Y ∈ ⋃₀ (F' : Set (Set (Finset S))) := by
        rw [hsUnion']
        exact Finset.mem_coe.2 (mem_finsetDownset.2 ⟨Y, hYF, Finset.Subset.rfl⟩)
      rw [← heq] at hYmem
      exact hnot ((Set.mem_Iic.1 hYmem).trans (Finset.inf'_le id hX₀))
    have himg_eq : ∀ {T : Finset (Set α)} (hT : T ⊆ F) (hTne : T.Nonempty),
        emb (⋂₀ (T : Set (Set α))) = (T.image emb).inf' (hTne.image emb) id := by
      intro T _ hTne
      ext s
      simp only [emb, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sInter, Finset.mem_coe,
        Finset.mem_inf' (hTne.image emb), Finset.mem_image, id_eq]
      constructor
      · rintro h _ ⟨A, hAT, rfl⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h A hAT⟩
      · intro h A hAT
        exact (Finset.mem_filter.1 (h (emb A) ⟨A, hAT, rfl⟩)).2
    have hiso : Nonempty (IntersectionLattice F ≃o IntersectionLattice F') := by
      let toFun : IntersectionLattice F → IntersectionLattice F' := fun U ↦
        if hU : U = ⊤ then ⊤
        else ⟨Set.Iic (emb U.1), by
          obtain ⟨T, hTF, hTU⟩ := mem_intersectionLatticeCarrier.1 U.2
          have hTne : T.Nonempty := by
            by_contra hTe
            rw [Finset.not_nonempty_iff_eq_empty] at hTe
            subst hTe
            apply hU
            apply Subtype.ext
            rw [← hTU, familyInter_empty, IntersectionLattice.top_val]
          rw [← hTU, familyInter_of_nonempty F hTne, himg_eq hTF hTne]
          exact hIic_mem'
            (Finset.image_subset_iff.2 fun A hA ↦ Finset.mem_image_of_mem emb (hTF hA))
            (hTne.image emb)⟩
      have hrel : ∀ U₁ U₂ : IntersectionLattice F, toFun U₁ ≤ toFun U₂ ↔ U₁ ≤ U₂ := by
        intro U₁ U₂
        dsimp only [toFun]
        split_ifs with h1 h2 h2
        · simp [h1, h2]
        · simp only [h1, top_le_iff, h2, iff_false]
          intro heq
          obtain ⟨T₂, hT₂F, hT₂⟩ := mem_intersectionLatticeCarrier.1 U₂.2
          have hT₂ne : T₂.Nonempty := by
            by_contra hTe
            rw [Finset.not_nonempty_iff_eq_empty] at hTe
            subst hTe
            exact h2 (Subtype.ext (hT₂.symm.trans (familyInter_empty F)))
          have heq_val : Set.Iic (emb U₂.1) = ⋃₀ (F' : Set (Set (Finset S))) := by
            have hv := congrArg Subtype.val heq
            simpa only [IntersectionLattice.top_val] using hv
          rw [← hT₂, familyInter_of_nonempty F hT₂ne, himg_eq hT₂F hT₂ne] at heq_val
          exact hIic_ne_top'
            (Finset.image_subset_iff.2 fun A hA ↦ Finset.mem_image_of_mem emb (hT₂F hA))
            (hT₂ne.image emb) heq_val
        · simp [h2]
        · change Set.Iic (emb U₁.1) ⊆ Set.Iic (emb U₂.1) ↔ U₁.1 ⊆ U₂.1
          rw [Set.Iic_subset_Iic]
          exact memb_sub (subset_sUnion_of_mem_intersectionLatticeCarrier U₁.2)
      have hsurj : Function.Surjective toFun := by
        intro U'
        rcases mem_intersectionLatticeCarrier_principalImage.1 U'.2 with
          htop | ⟨T_S, hTF, hTne, hUeq⟩
        · refine ⟨⊤, Subtype.ext ?_⟩
          dsimp only [toFun]
          rw [dite_eq_left rfl, IntersectionLattice.top_val, htop]
        · have hTF_img : T_S ⊆ F.image emb := hTF
          obtain ⟨T, hTF', rfl⟩ := Finset.subset_image_iff.1 hTF_img
          have hTne' : T.Nonempty := by
            obtain ⟨X₀, hX₀⟩ := hTne
            obtain ⟨A₀, hA₀, _⟩ := Finset.mem_image.1 hX₀
            exact ⟨A₀, hA₀⟩
          let U : IntersectionLattice F :=
            ⟨familyInter F T, familyInter_mem_intersectionLatticeCarrier hTF'⟩
          have hUne : U ≠ ⊤ := by
            intro hUtop
            have hembU : emb U.1 = Finset.univ := by
              have hu := congrArg Subtype.val hUtop
              rw [IntersectionLattice.top_val] at hu
              ext s
              simp [emb, hu]
            obtain ⟨X₀, hX₀⟩ := hTne
            obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_image.1 hX₀
            have hUsub : U.1 ⊆ A₀ := by
              change familyInter F T ⊆ A₀
              rw [familyInter_of_nonempty F hTne']
              exact Set.sInter_subset_of_mem hA₀
            have heq_univ : emb A₀ = Finset.univ := by
              ext s
              simp only [Finset.mem_univ, iff_true]
              have hs_mem : s ∈ emb U.1 := hembU ▸ Finset.mem_univ s
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hUsub (Finset.mem_filter.1 hs_mem).2⟩
            obtain ⟨Y, hYF, hnotY⟩ := hFS_top (emb A₀) (Finset.mem_image_of_mem emb (hTF' hA₀))
            exact hnotY (heq_univ ▸ Finset.subset_univ Y)
          refine ⟨U, Subtype.ext ?_⟩
          dsimp only [toFun]
          rw [dite_eq_right hUne, hUeq]
          change Set.Iic (emb (familyInter F T)) = _
          rw [familyInter_of_nonempty F hTne', himg_eq hTF' hTne']
      exact ⟨{
        toEquiv := Equiv.ofBijective toFun
          ⟨fun _ _ heq ↦ le_antisymm ((hrel _ _).1 heq.le) ((hrel _ _).1 heq.ge), hsurj⟩
        map_rel_iff' := hrel _ _
      }⟩
    obtain ⟨e⟩ := hiso
    exact memDotAlgebra_nci_of_orderIso_of_isFull hF hfull' e hmemI

end EmbeddingAndEquiv

/-! ### 3. Useful facts (`fact:gen-mob-linear`, `lem:allreach`, `prp:ncpdfull`, `prp:mob-eul`) -/

section UsefulFacts

/-- **Fact `fact:gen-mob-linear` (disjoint union)**: $\hat{\mu}_{\mathbb{B}_S, \mathcal{C}_1
\cupdot \mathcal{C}_2} = \hat{\mu}_{\mathbb{B}_S, \mathcal{C}_1} +
\hat{\mu}_{\mathbb{B}_S, \mathcal{C}_2}$. -/
theorem muHat_union_of_disjoint {S : Type*} [Fintype S] [DecidableEq S]
    {C₁ C₂ : Finset (Finset S)} (hdisj : Disjoint C₁ C₂) (X : Finset S) :
    muHat (C₁ ∪ C₂) X = muHat C₁ X + muHat C₂ X := by
  refine muHat_induct (P := fun X ↦ muHat (C₁ ∪ C₂) X = muHat C₁ X + muHat C₂ X)
    (fun X ih ↦ ?_) X
  rw [muHat_def, muHat_def C₁, muHat_def C₂]
  have hsum : ∑ X' ∈ Finset.Ioi X, muHat (C₁ ∪ C₂) X' =
      ∑ X' ∈ Finset.Ioi X, (muHat C₁ X' + muHat C₂ X') :=
    Finset.sum_congr rfl ih
  rw [hsum, Finset.sum_add_distrib]
  simp only [Finset.mem_union]
  by_cases h1 : X ∈ C₁ <;> by_cases h2 : X ∈ C₂
  · exfalso
    exact Finset.disjoint_left.mp hdisj h1 h2
  · simp [h1, h2]; ring
  · simp [h1, h2]; ring
  · simp [h1, h2]; ring

/-- **Fact `fact:gen-mob-linear` (subset complement)**: $\hat{\mu}_{\mathbb{B}_S, \mathcal{C}_1
\setminus \mathcal{C}_2} = \hat{\mu}_{\mathbb{B}_S, \mathcal{C}_1} -
\hat{\mu}_{\mathbb{B}_S, \mathcal{C}_2}$ when $\mathcal{C}_2 \subseteq \mathcal{C}_1$. -/
theorem muHat_sdiff_of_subset {S : Type*} [Fintype S] [DecidableEq S]
    {C₁ C₂ : Finset (Finset S)} (hsub : C₂ ⊆ C₁) (X : Finset S) :
    muHat (C₁ \ C₂) X = muHat C₁ X - muHat C₂ X := by
  have hunion := muHat_union_of_disjoint (Finset.sdiff_disjoint (s := C₂) (t := C₁)) X
  rw [Finset.sdiff_union_of_subset hsub] at hunion
  omega

/-- **Lemma `lem:allreach`**: every configuration $\mathcal{C}$ of $\mathbb{B}_S$ belongs to the
partial dot-algebra generated by $\{\downarrow_{\mathbb{B}_S}(X) \mid X \in
\downarrow_{\mathbb{B}_S}(\mathcal{C})\}$. -/
theorem memDotAlgebra_finsetDownset_pd {S : Type*} [Fintype S] (C : Finset (Finset S)) :
    MemDotAlgebra {U : Set (Finset S) | ∃ X ∈ finsetDownset C, Set.Iic X = U}
      (C : Set (Finset S)) := by
  classical
  have haux : ∀ (n : ℕ) (C : Finset (Finset S)), (finsetDownset C).card ≤ n →
      MemDotAlgebra {U : Set (Finset S) | ∃ X ∈ finsetDownset C, Set.Iic X = U}
        (C : Set (Finset S)) := by
    intro n
    induction n with
    | zero =>
        intro C hcard
        have hD0 : finsetDownset C = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
        have hC0 : C = ∅ := by
          ext X
          simp only [Finset.notMem_empty, iff_false]
          intro hXC
          have hmem : X ∈ finsetDownset C := mem_finsetDownset.2 ⟨X, hXC, Finset.Subset.rfl⟩
          rw [hD0] at hmem
          exact Finset.notMem_empty X hmem
        subst hC0
        rw [Finset.coe_empty]
        exact .empty
    | succ n ih =>
        intro C hcard
        by_cases hCe : C = ∅
        · subst hCe
          rw [Finset.coe_empty]
          exact .empty
        · have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.2 hCe
          obtain ⟨X, hXC, hXmax⟩ := C.exists_max_image Finset.card hCne
          let C' := C.erase X
          let C₁ : Finset (Finset S) := (Finset.Iic X).erase X
          have hD'sub : finsetDownset C' ⊆ finsetDownset C := by
            intro Y hY
            rw [mem_finsetDownset] at hY ⊢
            obtain ⟨Z, hZC', hYZ⟩ := hY
            exact ⟨Z, Finset.erase_subset _ _ hZC', hYZ⟩
          have hX_not_D' : X ∉ finsetDownset C' := by
            intro hmem
            rw [mem_finsetDownset] at hmem
            obtain ⟨Z, hZC', hXZ⟩ := hmem
            have hZne : Z ≠ X := (Finset.mem_erase.1 hZC').1
            have hZC : Z ∈ C := Finset.erase_subset _ _ hZC'
            have hlt : X.card < Z.card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hXZ, hZne.symm⟩)
            exact absurd (hXmax Z hZC) (not_le_of_gt hlt)
          have hD'ss : finsetDownset C' ⊂ finsetDownset C :=
            Finset.ssubset_iff_subset_ne.2 ⟨hD'sub, fun heq ↦
              hX_not_D' (heq ▸ mem_finsetDownset.2 ⟨X, hXC, Finset.Subset.rfl⟩)⟩
          have hD'card : (finsetDownset C').card ≤ n := by
            have := Finset.card_lt_card hD'ss
            omega
          have hC₁sub : finsetDownset C₁ ⊆ finsetDownset C := by
            intro Y hY
            rw [mem_finsetDownset] at hY ⊢
            obtain ⟨Z, hZC₁, hYZ⟩ := hY
            have hZX : Z ⊆ X := Finset.mem_Iic.1 (Finset.erase_subset _ _ hZC₁)
            exact ⟨X, hXC, hYZ.trans hZX⟩
          have hX_not_D₁ : X ∉ finsetDownset C₁ := by
            intro hmem
            rw [mem_finsetDownset] at hmem
            obtain ⟨Z, hZC₁, hXZ⟩ := hmem
            have hZX : Z ⊆ X := Finset.mem_Iic.1 (Finset.erase_subset _ _ hZC₁)
            have hZne : Z ≠ X := (Finset.mem_erase.1 hZC₁).1
            exact hZne (Finset.Subset.antisymm hZX hXZ)
          have hD₁ss : finsetDownset C₁ ⊂ finsetDownset C :=
            Finset.ssubset_iff_subset_ne.2 ⟨hC₁sub, fun heq ↦
              hX_not_D₁ (heq ▸ mem_finsetDownset.2 ⟨X, hXC, Finset.Subset.rfl⟩)⟩
          have hD₁card : (finsetDownset C₁).card ≤ n := by
            have := Finset.card_lt_card hD₁ss
            omega
          have hmono' : {U : Set (Finset S) | ∃ Z ∈ finsetDownset C', Set.Iic Z = U} ⊆
              {U : Set (Finset S) | ∃ Z ∈ finsetDownset C, Set.Iic Z = U} := by
            rintro _ ⟨Z, hZ, rfl⟩
            exact ⟨Z, hD'sub hZ, rfl⟩
          have hmono₁ : {U : Set (Finset S) | ∃ Z ∈ finsetDownset C₁, Set.Iic Z = U} ⊆
              {U : Set (Finset S) | ∃ Z ∈ finsetDownset C, Set.Iic Z = U} := by
            rintro _ ⟨Z, hZ, rfl⟩
            exact ⟨Z, hC₁sub hZ, rfl⟩
          have hC'mem := (ih C' hD'card).mono hmono'
          have hC₁mem := (ih C₁ hD₁card).mono hmono₁
          have hIicX_mem : MemDotAlgebra
              {U : Set (Finset S) | ∃ Z ∈ finsetDownset C, Set.Iic Z = U} (Set.Iic X) :=
            .mem ⟨X, mem_finsetDownset.2 ⟨X, hXC, Finset.Subset.rfl⟩, rfl⟩
          have hC₁subIic : (C₁ : Set (Finset S)) ⊆ Set.Iic X := by
            intro Z hZ
            exact Finset.mem_Iic.1 (Finset.erase_subset _ _ (Finset.mem_coe.1 hZ))
          have hsdiff_mem : MemDotAlgebra
              {U : Set (Finset S) | ∃ Z ∈ finsetDownset C, Set.Iic Z = U}
              (Set.Iic X \ (C₁ : Set (Finset S))) :=
            .sdiff hIicX_mem hC₁mem hC₁subIic
          have hdisj : Disjoint (C' : Set (Finset S)) (Set.Iic X \ (C₁ : Set (Finset S))) := by
            rw [Set.disjoint_left]
            intro Z hZC' hZdiff
            have hZX : Z = X := by
              by_contra hne
              exact hZdiff.2
                (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, Finset.mem_Iic.2 hZdiff.1⟩))
            subst hZX
            exact (Finset.mem_erase.1 (Finset.mem_coe.1 hZC')).1 rfl
          have hunion : (C' : Set (Finset S)) ∪ (Set.Iic X \ (C₁ : Set (Finset S))) =
              (C : Set (Finset S)) := by
            ext Z
            simp only [Set.mem_union, Finset.mem_coe, Set.mem_sdiff, Set.mem_Iic, C', C₁,
              Finset.mem_erase, Finset.mem_Iic]
            constructor
            · rintro (⟨_, hZC⟩ | ⟨hZX, hnot⟩)
              · exact hZC
              · have hEq : Z = X := by
                  by_contra hne
                  exact hnot ⟨hne, hZX⟩
                exact hEq ▸ hXC
            · intro hZC
              by_cases hZX : Z = X
              · subst hZX
                exact Or.inr ⟨le_rfl, fun h ↦ h.1 rfl⟩
              · exact Or.inl ⟨hZX, hZC⟩
          rw [← hunion]
          exact .disjUnion hC'mem hsdiff_mem hdisj
  exact haux (finsetDownset C).card C le_rfl

private noncomputable def evalFinset {S : Type*} [Fintype S] (T : DotTree (Finset S)) :
    Finset (Finset S) :=
  let : DecidablePred (· ∈ T.eval) := Classical.decPred _
  Finset.univ.filter (· ∈ T.eval)

private lemma mem_evalFinset {S : Type*} [Fintype S] {T : DotTree (Finset S)} {X : Finset S} :
    X ∈ evalFinset T ↔ X ∈ T.eval := by
  classical
  simp [evalFinset]

private lemma DotTree.mult_eq_muHat_aux {S : Type*} [Fintype S]
    (T : DotTree (Finset S)) (hT : T.IsValid (pd S)) (X : Finset S) :
    T.mult (Set.Iic X) = muHat (evalFinset T) X := by
  let : DecidableEq S := Classical.decEq _
  classical
  match T with
  | .empty =>
      rw [DotTree.mult_empty]
      have hne : (∅ : Set (Finset S)) ≠ Set.Iic X := by
        intro h
        have : X ∈ (∅ : Set (Finset S)) := h ▸ Set.mem_Iic.2 le_rfl
        exact this
      rw [ite_eq_right hne]
      have heq : evalFinset (.empty : DotTree (Finset S)) = ∅ := by
        ext Y
        simp [mem_evalFinset]
      rw [heq, muHat_empty]
  | .leaf U =>
      rw [DotTree.mult_leaf]
      obtain ⟨Y, rfl⟩ := (DotTree.isValid_leaf (pd S) U).1 hT
      have heq : evalFinset (.leaf (Set.Iic Y)) = Finset.Iic Y := by
        ext Z
        simp [mem_evalFinset]
      rw [heq, muHat_singleton_Iic]
      by_cases hXY : X = Y
      · subst hXY; simp
      · have hne : (Set.Iic Y : Set (Finset S)) ≠ Set.Iic X := fun h ↦ hXY (setIic_eq_iff.1 h).symm
        rw [ite_eq_right hne, ite_eq_right hXY]
  | .disjUnion cs =>
      rw [DotTree.isValid_disjUnion] at hT
      rw [DotTree.mult_disjUnion]
      rcases hT with ⟨hcs, hpair⟩
      have hih : ∀ t ∈ cs, t.mult (Set.Iic X) = muHat (evalFinset t) X :=
        fun t ht ↦ DotTree.mult_eq_muHat_aux t (hcs t ht) X
      have hfold : ∀ (l : List (DotTree (Finset S))),
          (∀ t ∈ l, t.IsValid (pd S)) →
          (l.map DotTree.eval).Pairwise Disjoint →
          (∀ t ∈ l, t.mult (Set.Iic X) = muHat (evalFinset t) X) →
          (l.map (fun t ↦ t.mult (Set.Iic X))).sum = muHat (evalFinset (.disjUnion l)) X := by
        intro l hl hp htl
        induction l with
        | nil =>
            simp only [List.map_nil, List.sum_nil]
            have heq : evalFinset (.disjUnion ([] : List (DotTree (Finset S)))) = ∅ := by
              ext Y
              simp [mem_evalFinset]
            rw [heq, muHat_empty]
        | cons t ts ih =>
            rw [List.map_cons, List.pairwise_cons] at hp
            rw [List.map_cons, List.sum_cons]
            have hdisj_sets : Disjoint t.eval ((ts.map DotTree.eval).foldr (· ∪ ·) ∅) := by
              rw [Set.disjoint_left]
              intro x hxt hxfold
              have hex : ∃ s ∈ ts, x ∈ s.eval := by
                clear hl htl ih hp
                induction ts with
                | nil => cases hxfold
                | cons r rs ihr =>
                    rcases hxfold with hxr | hxrs
                    · exact ⟨r, List.mem_cons_self, hxr⟩
                    · obtain ⟨s, hs, hxs⟩ := ihr hxrs
                      exact ⟨s, List.mem_cons_of_mem r hs, hxs⟩
              obtain ⟨s, hs, hxs⟩ := hex
              exact Set.disjoint_left.mp (hp.1 s.eval (List.mem_map_of_mem hs)) hxt hxs
            have hdisj_fin : Disjoint (evalFinset t) (evalFinset (.disjUnion ts)) := by
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              rw [mem_evalFinset] at hx1 hx2
              rw [DotTree.eval_disjUnion] at hx2
              exact Set.disjoint_left.mp hdisj_sets hx1 hx2
            have hunion : evalFinset (.disjUnion (t :: ts)) =
                evalFinset t ∪ evalFinset (.disjUnion ts) := by
              ext x
              simp only [mem_evalFinset, Finset.mem_union, DotTree.eval_disjUnion,
                List.map_cons, List.foldr_cons, Set.mem_union]
            rw [hunion, muHat_union_of_disjoint hdisj_fin X,
              htl t List.mem_cons_self,
              ih (fun r hr ↦ hl r (List.mem_cons_of_mem t hr)) hp.2
                (fun r hr ↦ htl r (List.mem_cons_of_mem t hr))]
      exact hfold cs hcs hpair hih
  | .sdiff l r =>
      rw [DotTree.isValid_sdiff] at hT
      rw [DotTree.mult_sdiff]
      have hsub_fin : evalFinset r ⊆ evalFinset l := by
        intro x hx
        rw [mem_evalFinset] at hx ⊢
        exact hT.2.2 hx
      have hsdiff_fin : evalFinset (.sdiff l r) = evalFinset l \ evalFinset r := by
        ext x
        simp only [mem_evalFinset, Finset.mem_sdiff, DotTree.eval_sdiff, Set.mem_sdiff]
      rw [hsdiff_fin, muHat_sdiff_of_subset hsub_fin X,
        DotTree.mult_eq_muHat_aux l hT.1 X,
        DotTree.mult_eq_muHat_aux r hT.2.1 X]

/-- **Proposition `prp:ncpdfull`**: for every finite type `S`, configuration `C` of `Finset S`,
and valid witnessing tree `T` over $\mathrm{PD}(\mathbb{B}_S)$ evaluating to `C`, the multiplicity
of $\downarrow_{\mathbb{B}_S}(X)$ in `T` equals $\hat{\mu}_{\mathbb{B}_S, C}(X)$ for all
$X \in \mathbb{B}_S$. -/
theorem DotTree.mult_eq_muHat_of_isValid_pd {S : Type*} [Fintype S] {C : Finset (Finset S)}
    {T : DotTree (Finset S)} (hT : T.IsValid (pd S)) (heval : T.eval = (C : Set (Finset S)))
    (X : Finset S) :
    T.mult (Set.Iic X) = muHat C X := by
  have h := DotTree.mult_eq_muHat_aux T hT X
  have hfilt : evalFinset T = C := by
    ext Y
    simp [mem_evalFinset, heval]
  rwa [hfilt] at h

/-- **Proposition `prp:mob-eul`**: for every finite type `S` and configuration
$\mathcal{C} \subseteq \mathbb{B}_S$,
$\hat{\mu}_{\mathbb{B}_S, \mathcal{C}}(X) = (-1)^{|X|}\,\eul(\mathcal{C} \cap \uparrow X)$. -/
theorem muHat_eq_neg_one_pow_mul_eulerChar {S : Type*} [Fintype S] [DecidableEq S]
    (C : Finset (Finset S)) (X : Finset S) :
    muHat C X = (-1 : ℤ) ^ X.card * eulerChar (C.filter (X ⊆ ·)) := by
  let f : Finset S → ℤ := muHat C
  let g : Finset S → ℤ := fun Y ↦ if Y ∈ C then 1 else 0
  have hfg : ∀ Y ⊆ (Finset.univ : Finset S), g Y = ∑ Y' ∈ Finset.Icc Y Finset.univ, f Y' := by
    intro Y _
    have hIcc : Finset.Icc Y (Finset.univ : Finset S) = insert Y (Finset.Ioi Y) := by
      ext Z
      simp only [Finset.mem_Icc, Finset.subset_univ, and_true, Finset.mem_insert, Finset.mem_Ioi]
      exact le_iff_eq_or_lt.trans (by simp [eq_comm])
    have hnot : Y ∉ Finset.Ioi Y := by simp
    have hmu := muHat_def C Y
    rw [hIcc, Finset.sum_insert hnot]
    dsimp only [f, g]
    linarith
  have hinv := (Finset.superset_moebius_inversion_iff (Finset.univ : Finset S) f g).1 hfg
    X (Finset.subset_univ X)
  dsimp only [f, g] at hinv
  rw [hinv, eulerChar_def, Finset.mul_sum]
  have hIcc_eq : Finset.Icc X (Finset.univ : Finset S) = Finset.Ici X := by
    ext Z; simp [Finset.subset_univ]
  rw [hIcc_eq]
  have hsum_filter :
      ∑ X' ∈ Finset.Ici X, (-1 : ℤ) ^ (X'.card - X.card) • (if X' ∈ C then (1 : ℤ) else 0) =
        ∑ X' ∈ C.filter (X ⊆ ·), (-1 : ℤ) ^ X.card * (-1 : ℤ) ^ X'.card := by
    have hsub : C.filter (X ⊆ ·) ⊆ Finset.Ici X := fun Y hY ↦
      Finset.mem_Ici.2 (Finset.mem_filter.1 hY).2
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun Y hY ↦ ?_
      obtain ⟨hYC, hXY⟩ := Finset.mem_filter.1 hY
      rw [ite_eq_left hYC, zsmul_eq_mul, mul_one]
      have hcard : X.card ≤ Y.card := Finset.card_le_card hXY
      have hpow : (-1 : ℤ) ^ Y.card = (-1 : ℤ) ^ X.card * (-1 : ℤ) ^ (Y.card - X.card) := by
        rw [← pow_add, Nat.add_sub_of_le hcard]
      rw [hpow, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    · intro Y _ hnot
      have hnotC : Y ∉ C := fun hYC ↦ by
        apply hnot
        exact Finset.mem_filter.2 ⟨hYC, Finset.mem_Ici.1 ‹_›⟩
      simp [hnotC]
  exact hsum_filter

end UsefulFacts

end

end Papers.arxiv_2401_16210
