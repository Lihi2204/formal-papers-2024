module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilge İzci, Murad Özkoç, "On $a$-locally
   closed sets", arXiv:2408.03169, https://arxiv.org/abs/2408.03169. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Tactic.TFAE
public import Papers.arxiv_2408_03169.Defs

/-!
# Submaximality, Separation, and Products of $a$-Locally Closed Sets

This module formalizes the final group of results in Section 3 of Bilge İzci and Murad Özkoç,
"On $a$-locally Closed Sets" (`arXiv:2408.03169`), concerning $a$-submaximal topological spaces,
coincidence of submaximality notions in regular $e$-spaces, unions of $a$-separated $a$-locally
closed sets, and finite products of $a$-open, $a$-closed, and $a$-locally closed sets.

## Main declarations

- `Papers.arxiv_2408_03169.isASubmaximal_iff_forall_isALocallyClosed`:
  characterization of $a$-submaximal spaces as those in which every subset is $a$-locally closed.
- `Papers.arxiv_2408_03169.isSubmaximal_tfae_of_regularSpace_of_isESpace`,
  `Papers.arxiv_2408_03169.isSubmaximal_iff_isASubmaximal_of_regularSpace_of_isESpace`,
  `Papers.arxiv_2408_03169.isASubmaximal_iff_isESubmaximal_of_regularSpace_of_isESpace`,
  `Papers.arxiv_2408_03169.isSubmaximal_iff_isESubmaximal_of_regularSpace_of_isESpace`:
  equivalence of submaximality, $a$-submaximality, and $e$-submaximality in regular $e$-spaces.
- `Papers.arxiv_2408_03169.IsALocallyClosed.union_of_isASeparated`:
  the union of two $a$-separated $a$-locally closed subsets is $a$-locally closed.
- `Papers.arxiv_2408_03169.isAOpen_prod`,
  `Papers.arxiv_2408_03169.isAClosed_prod`:
  binary products of $a$-open (respectively $a$-closed) sets are $a$-open (respectively
  $a$-closed).
- `Papers.arxiv_2408_03169.IsALocallyClosed.prod`:
  the binary product of two $a$-locally closed sets is $a$-locally closed.

## Source correspondence

- Source preprint: `arXiv:2408.03169`, `main.tex`
- Section 3, Theorem 3.25 (`main.tex`, lines 553–581):
  `isASubmaximal_iff_forall_isALocallyClosed`.
- Section 3, Remark 3.27 (`main.tex`, lines 587–648):
  `isSubmaximal_tfae_of_regularSpace_of_isESpace`,
  `isSubmaximal_iff_isASubmaximal_of_regularSpace_of_isESpace`,
  `isASubmaximal_iff_isESubmaximal_of_regularSpace_of_isESpace`,
  `isSubmaximal_iff_isESubmaximal_of_regularSpace_of_isESpace`.
- Section 3, Theorem 3.29 (`main.tex`, lines 654–679):
  `IsALocallyClosed.union_of_isASeparated`.
- Section 3, Lemma 3.30 (`\label{bilge}`, `main.tex`, lines 682–719):
  `isAOpen_prod`, `isAClosed_prod`.
- Section 3, Theorem 3.31 (`main.tex`, lines 721–736):
  `IsALocallyClosed.prod`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_03169

open Set TopologicalSpace

section ASubmaximal

variable {X : Type*} [TopologicalSpace X]

private lemma isALocallyClosed_iff_exists_isAOpen_inter_aClosure {A : Set X} :
    IsALocallyClosed A ↔ ∃ P : Set X, IsAOpen P ∧ A = P ∩ aClosure A := by
  refine ⟨?_, ?_⟩
  · rintro ⟨P, Q, hP, hQ, rfl⟩
    refine ⟨P, hP, Subset.antisymm ?_ ?_⟩
    · exact subset_inter inter_subset_left subset_aClosure
    · exact inter_subset_inter_right P (aClosure_minimal inter_subset_right hQ)
  · rintro ⟨P, hP, hA⟩
    exact ⟨P, aClosure A, hP, isAClosed_aClosure, hA⟩

private lemma isALocallyClosed_iff_union_compl_aClosure_isAOpen {A : Set X} :
    IsALocallyClosed A ↔ IsAOpen (A ∪ (aClosure A)ᶜ) := by
  refine ⟨?_, ?_⟩
  · intro hA
    obtain ⟨P, hP, hAP⟩ := isALocallyClosed_iff_exists_isAOpen_inter_aClosure.mp hA
    have hcompl : (A ∪ (aClosure A)ᶜ)ᶜ = Pᶜ ∩ aClosure A := by
      rw [compl_union, compl_compl]
      nth_rw 1 [hAP]
      rw [compl_inter, union_inter_distrib_right, compl_inter_self, union_empty]
    have hPc : IsAClosed Pᶜ := by
      rw [isAClosed_iff, compl_compl]
      exact hP
    rw [← isAClosed_compl_iff, hcompl]
    exact hPc.inter isAClosed_aClosure
  · intro hopen
    refine ⟨A ∪ (aClosure A)ᶜ, aClosure A, hopen, isAClosed_aClosure, ?_⟩
    rw [union_inter_distrib_right, compl_inter_self, union_empty,
      inter_eq_left.mpr subset_aClosure]

private lemma isADense_union_compl_aClosure (A : Set X) :
    IsADense (A ∪ (aClosure A)ᶜ) := by
  rw [isADense_iff, eq_univ_iff_forall]
  intro x
  by_cases hx : x ∈ aClosure A
  · exact aClosure_mono subset_union_left hx
  · exact subset_aClosure (Or.inr hx)

/-- **Theorem 3.25** (`main.tex`, lines 553–581):
a topological space $X$ is $a$-submaximal if and only if every subset $A \subseteq X$ is
$a$-locally closed ($aLC(X) = 2^X$). -/
theorem isASubmaximal_iff_forall_isALocallyClosed :
    IsASubmaximal X ↔ ∀ A : Set X, IsALocallyClosed A := by
  refine ⟨fun hsub A ↦ ?_, fun hall A hA ↦ ?_⟩
  · have hopen : IsAOpen (A ∪ (aClosure A)ᶜ) :=
      hsub (A ∪ (aClosure A)ᶜ) (isADense_union_compl_aClosure A)
    exact isALocallyClosed_iff_union_compl_aClosure_isAOpen.mpr hopen
  · have hopen : IsAOpen (A ∪ (aClosure A)ᶜ) :=
      isALocallyClosed_iff_union_compl_aClosure_isAOpen.mp (hall A)
    rw [isADense_iff] at hA
    simpa only [hA, compl_univ, union_empty] using hopen

end ASubmaximal

section RegularESpaceSubmaximal

variable {X : Type*} [TopologicalSpace X]

private lemma isDeltaOpen_of_isOpen_of_regularSpace [RegularSpace X] {U : Set X}
    (hU : IsOpen U) : IsDeltaOpen U := by
  intro x hxU
  obtain ⟨V, ⟨hxV, hVopen⟩, hVU⟩ := (hasBasis_opens_closure x).mem_iff.mp (hU.mem_nhds hxU)
  refine ⟨interior (closure V), isRegularOpen_interior_closure V, ?_, ?_⟩
  · exact hVopen.subset_interior_closure hxV
  · exact interior_subset.trans hVU

private lemma isDeltaClosed_of_isClosed_of_regularSpace [RegularSpace X] {F : Set X}
    (hF : IsClosed F) : IsDeltaClosed F :=
  isDeltaClosed_iff.mpr (isDeltaOpen_of_isOpen_of_regularSpace hF.isOpen_compl)

private lemma aClosure_subset_closure_of_regularSpace [RegularSpace X] (A : Set X) :
    aClosure A ⊆ closure A :=
  aClosure_minimal subset_closure
    (isDeltaClosed_of_isClosed_of_regularSpace isClosed_closure).isAClosed

private lemma isSubmaximal_imp_isASubmaximal_of_regularSpace [RegularSpace X]
    (hsub : IsSubmaximal X) : IsASubmaximal X := by
  intro A hA
  have hdense : Dense A := by
    rw [dense_iff_closure_eq, eq_univ_iff_forall]
    intro x
    exact aClosure_subset_closure_of_regularSpace A ((isADense_iff.mp hA).symm ▸ mem_univ x)
  exact (isDeltaOpen_of_isOpen_of_regularSpace (hsub A hdense)).isAOpen

private lemma isASubmaximal_imp_isESubmaximal (hasub : IsASubmaximal X) :
    IsESubmaximal X := by
  intro A hA
  have hAdense : IsADense A := by
    rw [isADense_iff, eq_univ_iff_forall]
    intro x
    exact eClosure_subset_aClosure ((isEDense_iff.mp hA).symm ▸ mem_univ x)
  exact (hasub A hAdense).isEOpen

private lemma eClosure_eq_closure_of_isESpace (hE : IsESpace X) (A : Set X) :
    eClosure A = closure A := by
  refine Subset.antisymm ?_ ?_
  · exact eClosure_minimal subset_closure isClosed_closure.isEClosed
  · have hclosed : IsClosed (eClosure A) := by
      rw [← isOpen_compl_iff, ← hE (eClosure A)ᶜ, ← isEClosed_iff]
      exact isEClosed_eClosure
    exact closure_minimal subset_eClosure hclosed

private lemma isESubmaximal_imp_isSubmaximal_of_isESpace (hE : IsESpace X)
    (hesub : IsESubmaximal X) : IsSubmaximal X := by
  intro A hA
  have hEdense : IsEDense A := by
    rw [isEDense_iff, eClosure_eq_closure_of_isESpace hE, hA.closure_eq]
  exact (hE A).mp (hesub A hEdense)

/-- **Remark 3.27** (`main.tex`, lines 587–648):
in a regular $e$-space $(X, \tau)$, the properties of being submaximal, $a$-submaximal, and
$e$-submaximal are pairwise equivalent. -/
theorem isSubmaximal_tfae_of_regularSpace_of_isESpace [RegularSpace X] (hE : IsESpace X) :
    List.TFAE [IsSubmaximal X, IsASubmaximal X, IsESubmaximal X] := by
  tfae_have 1 → 2 := isSubmaximal_imp_isASubmaximal_of_regularSpace
  tfae_have 2 → 3 := isASubmaximal_imp_isESubmaximal
  tfae_have 3 → 1 := isESubmaximal_imp_isSubmaximal_of_isESpace hE
  tfae_finish

/-- **Remark 3.27** (`main.tex`, lines 587–648):
in a regular $e$-space $X$, $X$ is submaximal if and only if $X$ is $a$-submaximal. -/
theorem isSubmaximal_iff_isASubmaximal_of_regularSpace_of_isESpace
    [RegularSpace X] (hE : IsESpace X) :
    IsSubmaximal X ↔ IsASubmaximal X :=
  (isSubmaximal_tfae_of_regularSpace_of_isESpace hE).out 1 2

/-- **Remark 3.27** (`main.tex`, lines 587–648):
in a regular $e$-space $X$, $X$ is $a$-submaximal if and only if $X$ is $e$-submaximal. -/
theorem isASubmaximal_iff_isESubmaximal_of_regularSpace_of_isESpace
    [RegularSpace X] (hE : IsESpace X) :
    IsASubmaximal X ↔ IsESubmaximal X :=
  (isSubmaximal_tfae_of_regularSpace_of_isESpace hE).out 2 3

/-- **Remark 3.27** (`main.tex`, lines 587–648):
in a regular $e$-space $X$, $X$ is submaximal if and only if $X$ is $e$-submaximal. -/
theorem isSubmaximal_iff_isESubmaximal_of_regularSpace_of_isESpace
    [RegularSpace X] (hE : IsESpace X) :
    IsSubmaximal X ↔ IsESubmaximal X :=
  (isSubmaximal_tfae_of_regularSpace_of_isESpace hE).out 1 3

end RegularESpaceSubmaximal

section ASeparatedUnion

variable {X : Type*} [TopologicalSpace X]

/-- **Theorem 3.29** (`main.tex`, lines 654–679):
if $A, B \subseteq X$ are $a$-locally closed subsets that are $a$-separated
($A \cap a\text{-}\mathrm{cl}(B) = \emptyset$ and $B \cap a\text{-}\mathrm{cl}(A) = \emptyset$),
then $A \cup B$ is $a$-locally closed. -/
theorem IsALocallyClosed.union_of_isASeparated {A B : Set X}
    (hA : IsALocallyClosed A) (hB : IsALocallyClosed B) (hsep : IsASeparated A B) :
    IsALocallyClosed (A ∪ B) := by
  obtain ⟨P, hP, hAP⟩ := isALocallyClosed_iff_exists_isAOpen_inter_aClosure.mp hA
  obtain ⟨Q, hQ, hBQ⟩ := isALocallyClosed_iff_exists_isAOpen_inter_aClosure.mp hB
  let U : Set X := P ∩ (aClosure B)ᶜ
  let V : Set X := Q ∩ (aClosure A)ᶜ
  have hU : IsAOpen U := hP.inter (isAClosed_iff.mp isAClosed_aClosure)
  have hV : IsAOpen V := hQ.inter (isAClosed_iff.mp isAClosed_aClosure)
  have hUA : U ∩ aClosure A = A := by
    refine Subset.antisymm ?_ ?_
    · exact (inter_subset_inter_left (aClosure A) inter_subset_left).trans hAP.symm.subset
    · refine subset_inter (subset_inter ?_ ?_) subset_aClosure
      · rw [hAP]
        exact inter_subset_left
      · exact disjoint_left.mp hsep.1
  have hUB : U ∩ aClosure B = ∅ := by
    simp only [U, inter_assoc, compl_inter_self, inter_empty]
  have hVA : V ∩ aClosure A = ∅ := by
    simp only [V, inter_assoc, compl_inter_self, inter_empty]
  have hVB : V ∩ aClosure B = B := by
    refine Subset.antisymm ?_ ?_
    · exact (inter_subset_inter_left (aClosure B) inter_subset_left).trans hBQ.symm.subset
    · refine subset_inter (subset_inter ?_ ?_) subset_aClosure
      · rw [hBQ]
        exact inter_subset_left
      · exact disjoint_left.mp hsep.2
  refine ⟨U ∪ V, aClosure (A ∪ B), hU.union hV, isAClosed_aClosure, ?_⟩
  rw [aClosure_union, union_inter_distrib_right, inter_union_distrib_left,
    inter_union_distrib_left, hUA, hUB, hVA, hVB, union_empty, empty_union]

end ASeparatedUnion

section Products

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Lemma 3.30(a)** (`\label{bilge}`, `main.tex`, lines 682–704):
if $A \subseteq X$ is $a$-open and $B \subseteq Y$ is $a$-open, then $A \times B$ is $a$-open in
$X \times Y$. -/
theorem isAOpen_prod {A : Set X} {B : Set Y} (hA : IsAOpen A) (hB : IsAOpen B) :
    IsAOpen (A ×ˢ B) :=
  hA.prod hB

/-- **Lemma 3.30(b)** (`\label{bilge}`, `main.tex`, lines 682–719):
if $A \subseteq X$ is $a$-closed and $B \subseteq Y$ is $a$-closed, then $A \times B$ is $a$-closed
in $X \times Y$. -/
theorem isAClosed_prod {A : Set X} {B : Set Y} (hA : IsAClosed A) (hB : IsAClosed B) :
    IsAClosed (A ×ˢ B) :=
  hA.prod hB

/-- **Theorem 3.31** (`main.tex`, lines 721–736):
if $A \subseteq X$ is $a$-locally closed and $B \subseteq Y$ is $a$-locally closed, then
$A \times B$ is $a$-locally closed in $X \times Y$. -/
theorem IsALocallyClosed.prod {A : Set X} {B : Set Y}
    (hA : IsALocallyClosed A) (hB : IsALocallyClosed B) :
    IsALocallyClosed (A ×ˢ B) := by
  obtain ⟨U₁, V₁, hU₁, hV₁, rfl⟩ := hA
  obtain ⟨U₂, V₂, hU₂, hV₂, rfl⟩ := hB
  exact ⟨U₁ ×ˢ U₂, V₁ ×ˢ V₂, isAOpen_prod hU₁ hU₂, isAClosed_prod hV₁ hV₂, prod_inter_prod.symm⟩

end Products

end Papers.arxiv_2408_03169
