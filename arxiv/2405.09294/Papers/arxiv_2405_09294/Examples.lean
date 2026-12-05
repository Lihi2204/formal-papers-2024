module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. S. Ayhan, "Strong Forms of Weakly
   e-continuous Functions", arXiv:2405.09294, https://arxiv.org/abs/2405.09294. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09294.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Counterexamples and Real-Line Non-Vacuity Witnesses

This module formalizes the finite topological counterexamples of Sections 3 and 4
(`sample-BSPM.tex:147-157, 613-615`) of B. S. Ayhan, *Strong Forms of Weakly $e$-continuous
Functions* (`arXiv:2405.09294v1`), together with non-degenerate intended-domain witnesses on the
Euclidean real line $\mathbb{R}$.

## Main Results

- **Example 3.1** (`sample-BSPM.tex:147-149`): `example31DomainTopology`,
  `example31CodomainTopology`, `example31Fun`, `example31CorrectedFun`,
  `example31_isERegular_one_two_three`,
  `example31_literal_isWeaklyERContinuous_and_isStronglyThetaEContinuous`, and
  `example31_isWeaklyERContinuous_and_not_isStronglyThetaEContinuous`.
- **Example 3.2** (`sample-BSPM.tex:151-153`): `example32Fun` and
  `example32_isWeaklyERContinuous_and_not_isERContinuous`.
- **Example 3.3** (`sample-BSPM.tex:155-157`): `example33DomainTopology`,
  `example33CodomainTopology`, `example33Fun`, and
  `example33_isEContinuous_isWeaklyEContinuous_not_isERContinuous`.
- **Example 4.1** (`sample-BSPM.tex:613-615`): `example41Topology`, `example41_isClopen_iff`,
  and `example41_isERT2Space_and_not_isClopenT2Space`.
- **Euclidean Real-Line Witnesses**: `isERegular_Icc_real`, `not_isClopen_Icc_real`,
  `isWeaklyERContinuous_id_real`, `isStronglyThetaEContinuous_id_real`, `hasERGraph_id_real`,
  `isERT2Space_real`, `isERT1Space_real`.
-/

public section

namespace Papers.arxiv_2405_09294

open Set TopologicalSpace

/-! ### General Private Helpers for Finite Topologies -/

private lemma isRegularOpen_of_isOpen_isClosed {X : Type*} [TopologicalSpace X]
    {R F : Set X} (hR : IsOpen R) (hF : IsClosed F) (hRF : R ⊆ F)
    (hmax : ∀ W : Set X, IsOpen W → W ⊆ F → W ⊆ R) : IsRegularOpen R := by
  rw [isRegularOpen_iff_isOpen_and_interior_closure_subset]
  exact ⟨hR, hmax (interior (closure R)) isOpen_interior
    (interior_subset.trans (closure_minimal hRF hF))⟩

private lemma subset_closure_of_forall_isOpen {X : Type*} [TopologicalSpace X]
    {A R : Set X} (h : ∀ x ∈ A, ∀ W : Set X, IsOpen W → x ∈ W → ∃ r ∈ R, r ∈ W) :
    A ⊆ closure R := by
  intro x hxA; rw [mem_closure_iff]; intro W hW hxW
  obtain ⟨r, hrR, hrW⟩ := h x hxA W hW hxW; exact ⟨r, hrW, hrR⟩

private lemma isEOpen_of_isRegularOpen_subset_of_subset_closure {X : Type*} [TopologicalSpace X]
    {R A : Set X} (hR : IsRegularOpen R) (hRA : R ⊆ A) (hAcl : A ⊆ closure R) : IsEOpen A := by
  rw [isEOpen_iff]
  exact hAcl.trans ((closure_mono (deltaInterior_maximal hRA hR.isDeltaOpen)).trans
    subset_union_left)

private lemma not_isEOpen_of_subset_isDeltaClosed {X : Type*} [TopologicalSpace X]
    {A F : Set X} {x : X} (hx : x ∈ A) (hAF : A ⊆ F) (hF : IsDeltaClosed F)
    (hint : ∀ W : Set X, IsOpen W → W ⊆ F → W = ∅) : ¬ IsEOpen A := by
  intro hA
  have h1 : deltaInterior A = ∅ :=
    hint (deltaInterior A) isOpen_deltaInterior (deltaInterior_subset.trans hAF)
  have h2 : interior (deltaClosure A) = ∅ :=
    hint (interior (deltaClosure A)) isOpen_interior
      (interior_subset.trans (deltaClosure_minimal hAF hF))
  have hx' := isEOpen_iff.mp hA hx; rw [h1, closure_empty, h2, union_empty] at hx'; exact hx'

/-! ### Examples 3.1 and 3.2 (`sample-BSPM.tex:147-153`) -/

private def example31DomainOpenPred (U : Set (Fin 5)) : Prop :=
  ((1 : Fin 5) ∈ U → ∀ x : Fin 5, x ∈ U) ∧ ((4 : Fin 5) ∈ U → ∀ x : Fin 5, x ∈ U) ∧
  ((3 : Fin 5) ∈ U → (2 : Fin 5) ∈ U)

private lemma example31Domain_open_iff (U : Set (Fin 5)) :
    (U = ∅ ∨ U = {0} ∨ U = {2} ∨ U = {0, 2} ∨ U = {2, 3} ∨ U = {0, 2, 3} ∨ U = Set.univ) ↔
      example31DomainOpenPred U := by
  refine ⟨by rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [example31DomainOpenPred],
    fun ⟨h1, h4, h3⟩ ↦ ?_⟩
  by_cases h1U : (1 : Fin 5) ∈ U
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ext x; simp [h1 h1U x]))))))
  · by_cases h4U : (4 : Fin 5) ∈ U
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ext x; simp [h4 h4U x]))))))
    · by_cases h0U : (0 : Fin 5) ∈ U <;> by_cases h2U : (2 : Fin 5) ∈ U <;>
        by_cases h3U : (3 : Fin 5) ∈ U
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (by ext x; fin_cases x <;> simp [*]))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [*]))))
      · exact False.elim (h2U (h3 h3U))
      · exact Or.inr (Or.inl (by ext x; fin_cases x <;> simp [*]))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [*])))))
      · exact Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [*])))
      · exact False.elim (h2U (h3 h3U))
      · exact Or.inl (by ext x; fin_cases x <;> simp [*])

/-- Domain topology $\tau = \{\emptyset, \{a\}, \{c\}, \{a, c\}, \{c, d\}, \{a, c, d\}, X\}$ on
$X = \mathrm{Fin}\ 5$ (`sample-BSPM.tex:148, 152`). -/
@[instance_reducible]
def example31DomainTopology : TopologicalSpace (Fin 5) where
  IsOpen U :=
    U = ∅ ∨ U = {0} ∨ U = {2} ∨ U = {0, 2} ∨ U = {2, 3} ∨ U = {0, 2, 3} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  isOpen_inter s t hs ht := by
    rw [example31Domain_open_iff] at hs ht ⊢
    exact ⟨fun h x ↦ ⟨hs.1 h.1 x, ht.1 h.2 x⟩, fun h x ↦ ⟨hs.2.1 h.1 x, ht.2.1 h.2 x⟩,
      fun h ↦ ⟨hs.2.2 h.1, ht.2.2 h.2⟩⟩
  isOpen_sUnion S hS := by
    rw [example31Domain_open_iff]
    exact ⟨fun ⟨t, htS, h1t⟩ x ↦
        mem_sUnion.mpr ⟨t, htS, ((example31Domain_open_iff t).mp (hS t htS)).1 h1t x⟩,
      fun ⟨t, htS, h4t⟩ x ↦
        mem_sUnion.mpr ⟨t, htS, ((example31Domain_open_iff t).mp (hS t htS)).2.1 h4t x⟩,
      fun ⟨t, htS, h3t⟩ ↦
        mem_sUnion.mpr ⟨t, htS, ((example31Domain_open_iff t).mp (hS t htS)).2.2 h3t⟩⟩

private def example31CodomainOpenPred (U : Set (Fin 5)) : Prop :=
  ((0 : Fin 5) ∈ U → ∀ x : Fin 5, x ∈ U) ∧ ((4 : Fin 5) ∈ U → ∀ x : Fin 5, x ∈ U) ∧
  ((1 : Fin 5) ∈ U → (2 : Fin 5) ∈ U ∧ (3 : Fin 5) ∈ U) ∧
  ((2 : Fin 5) ∈ U → (1 : Fin 5) ∈ U ∧ (3 : Fin 5) ∈ U) ∧
  ((3 : Fin 5) ∈ U → (1 : Fin 5) ∈ U ∧ (2 : Fin 5) ∈ U)

private lemma example31Codomain_open_iff (U : Set (Fin 5)) :
    (U = ∅ ∨ U = Set.univ ∨ U = {1, 2, 3}) ↔ example31CodomainOpenPred U := by
  refine ⟨by rintro (rfl | rfl | rfl) <;> simp [example31CodomainOpenPred],
    fun ⟨h0, h4, h1, h2, h3⟩ ↦ ?_⟩
  by_cases h0U : (0 : Fin 5) ∈ U
  · exact Or.inr (Or.inl (by ext x; simp [h0 h0U x]))
  · by_cases h4U : (4 : Fin 5) ∈ U
    · exact Or.inr (Or.inl (by ext x; simp [h4 h4U x]))
    · by_cases h1U : (1 : Fin 5) ∈ U
      · have h2U : (2 : Fin 5) ∈ U := (h1 h1U).1; have h3U : (3 : Fin 5) ∈ U := (h1 h1U).2
        exact Or.inr (Or.inr (by ext x; fin_cases x <;> simp [*]))
      · have h2U : (2 : Fin 5) ∉ U := fun h ↦ h1U (h2 h).1
        have h3U : (3 : Fin 5) ∉ U := fun h ↦ h1U (h3 h).1
        exact Or.inl (by ext x; fin_cases x <;> simp [*])

/-- Codomain topology $\sigma = \{\emptyset, X, \{b, c, d\}\}$ on $X = \mathrm{Fin}\ 5$
(`sample-BSPM.tex:148, 152`). -/
@[instance_reducible]
def example31CodomainTopology : TopologicalSpace (Fin 5) where
  IsOpen U := U = ∅ ∨ U = Set.univ ∨ U = {1, 2, 3}
  isOpen_univ := Or.inr (Or.inl rfl)
  isOpen_inter s t hs ht := by
    rw [example31Codomain_open_iff] at hs ht ⊢
    exact ⟨fun h x ↦ ⟨hs.1 h.1 x, ht.1 h.2 x⟩, fun h x ↦ ⟨hs.2.1 h.1 x, ht.2.1 h.2 x⟩,
      fun h ↦ ⟨⟨(hs.2.2.1 h.1).1, (ht.2.2.1 h.2).1⟩, ⟨(hs.2.2.1 h.1).2, (ht.2.2.1 h.2).2⟩⟩,
      fun h ↦ ⟨⟨(hs.2.2.2.1 h.1).1, (ht.2.2.2.1 h.2).1⟩,
        ⟨(hs.2.2.2.1 h.1).2, (ht.2.2.2.1 h.2).2⟩⟩,
      fun h ↦ ⟨⟨(hs.2.2.2.2 h.1).1, (ht.2.2.2.2 h.2).1⟩,
        ⟨(hs.2.2.2.2 h.1).2, (ht.2.2.2.2 h.2).2⟩⟩⟩
  isOpen_sUnion S hS := by
    rw [example31Codomain_open_iff]
    refine ⟨fun ⟨t, htS, h0t⟩ x ↦
        mem_sUnion.mpr ⟨t, htS, ((example31Codomain_open_iff t).mp (hS t htS)).1 h0t x⟩,
      fun ⟨t, htS, h4t⟩ x ↦
        mem_sUnion.mpr ⟨t, htS, ((example31Codomain_open_iff t).mp (hS t htS)).2.1 h4t x⟩,
      fun ⟨t, htS, h1t⟩ ↦ ?_, fun ⟨t, htS, h2t⟩ ↦ ?_, fun ⟨t, htS, h3t⟩ ↦ ?_⟩
    · have ht := ((example31Codomain_open_iff t).mp (hS t htS)).2.2.1 h1t
      exact ⟨mem_sUnion.mpr ⟨t, htS, ht.1⟩, mem_sUnion.mpr ⟨t, htS, ht.2⟩⟩
    · have ht := ((example31Codomain_open_iff t).mp (hS t htS)).2.2.2.1 h2t
      exact ⟨mem_sUnion.mpr ⟨t, htS, ht.1⟩, mem_sUnion.mpr ⟨t, htS, ht.2⟩⟩
    · have ht := ((example31Codomain_open_iff t).mp (hS t htS)).2.2.2.2 h3t
      exact ⟨mem_sUnion.mpr ⟨t, htS, ht.1⟩, mem_sUnion.mpr ⟨t, htS, ht.2⟩⟩

/-- Literal function $f = \{(a, e), (b, b), (c, c), (d, d), (e, a)\}$ of Example 3.1
(`sample-BSPM.tex:148`). -/
def example31Fun : Fin 5 → Fin 5 | 0 => 4 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 0

/-- Repaired function $f = \{(a, e), (b, b), (c, a), (d, d), (e, c)\}$ for Example 3.1,
transposing the values at $c = 2$ and $e = 4$ so that no $e$-open neighborhood of $b = 1$ has its
$e$-closure mapped into $\{b, c, d\} = \{1, 2, 3\}$. -/
def example31CorrectedFun : Fin 5 → Fin 5 | 0 => 4 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 2

/-- Function $f = \{(a, b), (b, a), (c, c), (d, d), (e, e)\}$ of Example 3.2
(`sample-BSPM.tex:152`). -/
def example32Fun : Fin 5 → Fin 5 | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 4

private lemma example31Codomain_closure_eq_univ {V : Set (Fin 5)}
    (hV : @IsOpen (Fin 5) example31CodomainTopology V) (hne : V.Nonempty) :
    @closure (Fin 5) example31CodomainTopology V = Set.univ := by
  let _ : TopologicalSpace (Fin 5) := example31CodomainTopology
  refine eq_univ_of_forall fun y ↦ mem_closure_iff.mpr fun W hW hyW ↦ ?_
  rcases hV with rfl | rfl | rfl
  · exact False.elim (not_nonempty_empty hne)
  · exact ⟨y, hyW, mem_univ y⟩
  · rcases hW with rfl | rfl | rfl
    · exact False.elim hyW
    · exact ⟨1, mem_univ 1, by simp⟩
    · exact ⟨1, by simp, by simp⟩

private lemma isWeaklyERContinuous_to_example31Codomain (τ : TopologicalSpace (Fin 5))
    (f : Fin 5 → Fin 5) :
    @IsWeaklyERContinuous (Fin 5) (Fin 5) τ example31CodomainTopology f := by
  rw [@isWeaklyERContinuous_iff (Fin 5) (Fin 5) τ example31CodomainTopology f]; intro x
  rw [@isWeaklyERContinuousAt_iff (Fin 5) (Fin 5) τ example31CodomainTopology f x]
  intro V hV hfxV; refine ⟨Set.univ, @isERegular_univ (Fin 5) τ, mem_univ x, ?_⟩
  rw [example31Codomain_closure_eq_univ hV ⟨f x, hfxV⟩]; exact subset_univ _

private lemma example31Domain_isRegularOpen_zero :
    @IsRegularOpen (Fin 5) example31DomainTopology ({0} : Set (Fin 5)) := by
  let _ : TopologicalSpace (Fin 5) := example31DomainTopology
  have hclosed : IsClosed ({0, 1, 4} : Set (Fin 5)) := by
    rw [← isOpen_compl_iff]
    have hcompl : ({0, 1, 4} : Set (Fin 5))ᶜ = {2, 3} := by ext x; fin_cases x <;> decide
    exact hcompl ▸ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  refine isRegularOpen_of_isOpen_isClosed (Or.inr (Or.inl rfl)) hclosed
    (by intro x hx; simp_all) fun W hW hWF ↦ ?_
  rcases hW with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact empty_subset _
  · exact Subset.rfl
  all_goals exfalso; have h2 := hWF (by simp : (2 : Fin 5) ∈ _); revert h2; decide

private lemma example31Domain_isRegularOpen_two_three :
    @IsRegularOpen (Fin 5) example31DomainTopology ({2, 3} : Set (Fin 5)) := by
  let _ : TopologicalSpace (Fin 5) := example31DomainTopology
  have hclosed : IsClosed ({1, 2, 3, 4} : Set (Fin 5)) := by
    rw [← isOpen_compl_iff]
    have hcompl : ({1, 2, 3, 4} : Set (Fin 5))ᶜ = {0} := by ext x; fin_cases x <;> decide
    exact hcompl ▸ Or.inr (Or.inl rfl)
  refine isRegularOpen_of_isOpen_isClosed (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hclosed
    (by intro x hx; fin_cases x <;> revert hx <;> decide) fun W hW hWF ↦ ?_
  rcases hW with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact empty_subset _
  · exfalso; have h0 := hWF (by simp : (0 : Fin 5) ∈ _); revert h0; decide
  · intro x hx; simp_all
  · exfalso; have h0 := hWF (by simp : (0 : Fin 5) ∈ _); revert h0; decide
  · exact Subset.rfl
  all_goals exfalso; have h0 := hWF (by simp : (0 : Fin 5) ∈ _); revert h0; decide

/-- In `example31DomainTopology`, the subset $\{b, c, d\} = \{1, 2, 3\}$ is $e$-regular. -/
theorem example31_isERegular_one_two_three :
    @IsERegular (Fin 5) example31DomainTopology ({1, 2, 3} : Set (Fin 5)) := by
  let _ : TopologicalSpace (Fin 5) := example31DomainTopology
  have hEOpen : IsEOpen ({1, 2, 3} : Set (Fin 5)) := by
    refine isEOpen_of_isRegularOpen_subset_of_subset_closure
      example31Domain_isRegularOpen_two_three
      (by intro x hx; fin_cases x <;> revert hx <;> decide)
      (subset_closure_of_forall_isOpen fun x hx W hW hxW ↦ ⟨2, by simp, ?_⟩)
    rcases hW with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      fin_cases x <;> revert hx hxW <;> decide
  have hEOpenCompl : IsEOpen ({0, 4} : Set (Fin 5)) := by
    refine isEOpen_of_isRegularOpen_subset_of_subset_closure
      example31Domain_isRegularOpen_zero
      (by intro x hx; fin_cases x <;> revert hx <;> decide)
      (subset_closure_of_forall_isOpen fun x hx W hW hxW ↦ ⟨0, by simp, ?_⟩)
    rcases hW with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      fin_cases x <;> revert hx hxW <;> decide
  have hcompl : ({1, 2, 3} : Set (Fin 5))ᶜ = {0, 4} := by ext x; fin_cases x <;> decide
  exact isERegular_iff.mpr ⟨hEOpen, isEClosed_iff.mpr (hcompl ▸ hEOpenCompl)⟩

/-- Counterexample to the literal negative claim of **Example 3.1** (`sample-BSPM.tex:147-149`):
because $\{b, c, d\} = \{1, 2, 3\}$ is $e$-regular in `example31DomainTopology`, the literal map
`example31Fun` is both weakly $eR$-continuous and strongly $\theta$-$e$-continuous. -/
theorem example31_literal_isWeaklyERContinuous_and_isStronglyThetaEContinuous :
    @IsWeaklyERContinuous (Fin 5) (Fin 5) example31DomainTopology example31CodomainTopology
      example31Fun ∧
    @IsStronglyThetaEContinuous (Fin 5) (Fin 5) example31DomainTopology example31CodomainTopology
      example31Fun := by
  refine ⟨isWeaklyERContinuous_to_example31Codomain example31DomainTopology example31Fun, ?_⟩
  rw [@isStronglyThetaEContinuous_iff (Fin 5) (Fin 5) example31DomainTopology
    example31CodomainTopology example31Fun]
  let _ : TopologicalSpace (Fin 5) := example31DomainTopology
  intro x V hV hfxV
  rcases hV with rfl | rfl | rfl
  · exact False.elim hfxV
  · exact ⟨Set.univ, isEOpen_univ, mem_univ x, subset_univ _⟩
  · have hx : x ∈ ({1, 2, 3} : Set (Fin 5)) := by
      fin_cases x <;> revert hfxV <;> simp [example31Fun]
    refine ⟨{1, 2, 3}, example31_isERegular_one_two_three.isEOpen, hx, ?_⟩
    rw [example31_isERegular_one_two_three.eClosure_eq]
    rintro _ ⟨y, hy, rfl⟩
    fin_cases y <;> revert hy <;> simp [example31Fun]

private lemma example31Domain_mem_zero_or_two_of_isEOpen {U : Set (Fin 5)}
    (hU : @IsEOpen (Fin 5) example31DomainTopology U) (h1 : (1 : Fin 5) ∈ U) :
    (0 : Fin 5) ∈ U ∨ (2 : Fin 5) ∈ U := by
  let _ : TopologicalSpace (Fin 5) := example31DomainTopology
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h0, h2⟩
  have hintU : ∀ W : Set (Fin 5), IsOpen W → W ⊆ U → W = ∅ := by
    intro W hW hWU
    rcases hW with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact False.elim (h0 (hWU (by simp)))
    · exact False.elim (h2 (hWU (by simp)))
    · exact False.elim (h0 (hWU (by simp)))
    · exact False.elim (h2 (hWU (by simp)))
    all_goals exact False.elim (h0 (hWU (by simp)))
  have hdeltaInt : deltaInterior U = ∅ :=
    hintU (deltaInterior U) isOpen_deltaInterior deltaInterior_subset
  have hF : IsDeltaClosed ({0}ᶜ : Set (Fin 5)) :=
    isDeltaClosed_iff.mpr (by simpa using example31Domain_isRegularOpen_zero.isDeltaOpen)
  have hUF : U ⊆ ({0}ᶜ : Set (Fin 5)) := fun x hx h0x ↦ h0 (by simpa using h0x ▸ hx)
  have hdcl : deltaClosure U ⊆ ({0}ᶜ : Set (Fin 5)) := deltaClosure_minimal hUF hF
  have h0_not_int : (0 : Fin 5) ∉ interior (deltaClosure U) := fun h ↦
    hdcl (interior_subset h) (by simp)
  have h1_not_int : (1 : Fin 5) ∉ interior (deltaClosure U) := by
    intro h
    have hint_open : IsOpen (interior (deltaClosure U)) := isOpen_interior
    exact h0_not_int (((example31Domain_open_iff (interior (deltaClosure U))).mp hint_open).1 h 0)
  have h1_mem := isEOpen_iff.mp hU h1
  rw [hdeltaInt, closure_empty, empty_union] at h1_mem
  exact h1_not_int h1_mem

/-- **Example 3.1** (repaired, `sample-BSPM.tex:147-149`):
On `(Fin 5, example31DomainTopology)` and `(Fin 5, example31CodomainTopology)`,
`example31CorrectedFun` is weakly $eR$-continuous but not strongly $\theta$-$e$-continuous. -/
theorem example31_isWeaklyERContinuous_and_not_isStronglyThetaEContinuous :
    @IsWeaklyERContinuous (Fin 5) (Fin 5) example31DomainTopology example31CodomainTopology
      example31CorrectedFun ∧
    ¬ @IsStronglyThetaEContinuous (Fin 5) (Fin 5) example31DomainTopology example31CodomainTopology
      example31CorrectedFun := by
  refine ⟨isWeaklyERContinuous_to_example31Codomain example31DomainTopology example31CorrectedFun,
    ?_⟩
  rw [@isStronglyThetaEContinuous_iff (Fin 5) (Fin 5) example31DomainTopology
    example31CodomainTopology example31CorrectedFun]
  let _ : TopologicalSpace (Fin 5) := example31DomainTopology
  intro hstrong
  obtain ⟨U, hU, h1U, hsub⟩ := hstrong 1 {1, 2, 3} (Or.inr (Or.inr rfl))
    (by simp [example31CorrectedFun])
  rcases example31Domain_mem_zero_or_two_of_isEOpen hU h1U with h0U | h2U
  · have h0 : example31CorrectedFun 0 ∈ ({1, 2, 3} : Set (Fin 5)) :=
      hsub ⟨0, subset_eClosure h0U, rfl⟩
    revert h0; simp [example31CorrectedFun]
  · have h2 : example31CorrectedFun 2 ∈ ({1, 2, 3} : Set (Fin 5)) :=
      hsub ⟨2, subset_eClosure h2U, rfl⟩
    revert h2; simp [example31CorrectedFun]

/-- **Example 3.2** (`sample-BSPM.tex:151-153`):
`example32Fun` is weakly $eR$-continuous from `(Fin 5, example31DomainTopology)` to
`(Fin 5, example31CodomainTopology)` but is not $eR$-continuous. -/
theorem example32_isWeaklyERContinuous_and_not_isERContinuous :
    @IsWeaklyERContinuous (Fin 5) (Fin 5) example31DomainTopology example31CodomainTopology
      example32Fun ∧
    ¬ @IsERContinuous (Fin 5) (Fin 5) example31DomainTopology example31CodomainTopology
      example32Fun := by
  refine ⟨isWeaklyERContinuous_to_example31Codomain example31DomainTopology example32Fun, ?_⟩
  rw [@isERContinuous_iff (Fin 5) (Fin 5) example31DomainTopology example31CodomainTopology
    example32Fun]
  let _ : TopologicalSpace (Fin 5) := example31DomainTopology
  intro hER
  have hreg : IsERegular (example32Fun ⁻¹' ({1, 2, 3} : Set (Fin 5))) :=
    hER {1, 2, 3} (Or.inr (Or.inr rfl))
  have hpre : (example32Fun ⁻¹' ({1, 2, 3} : Set (Fin 5)))ᶜ = {1, 4} := by
    ext x; fin_cases x <;> simp [example32Fun]
  have hF_compl : ({1, 4} : Set (Fin 5))ᶜ = {0} ∪ {2, 3} := by ext x; fin_cases x <;> decide
  have hF_delta : IsDeltaClosed ({1, 4} : Set (Fin 5)) := by
    rw [isDeltaClosed_iff, hF_compl]
    exact example31Domain_isRegularOpen_zero.isDeltaOpen.union
      example31Domain_isRegularOpen_two_three.isDeltaOpen
  refine not_isEOpen_of_subset_isDeltaClosed (x := (1 : Fin 5)) (by simp) Subset.rfl hF_delta
    (fun W hW hWF ↦ ?_) (hpre ▸ isEClosed_iff.mp hreg.isEClosed)
  rcases hW with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exfalso; have h0 := hWF (by simp : (0 : Fin 5) ∈ _); revert h0; decide
  · exfalso; have h2 := hWF (by simp : (2 : Fin 5) ∈ _); revert h2; decide
  · exfalso; have h0 := hWF (by simp : (0 : Fin 5) ∈ _); revert h0; decide
  · exfalso; have h2 := hWF (by simp : (2 : Fin 5) ∈ _); revert h2; decide
  all_goals exfalso; have h0 := hWF (by simp : (0 : Fin 5) ∈ _); revert h0; decide

/-! ### Example 3.3 (`sample-BSPM.tex:155-157`) -/

private def example33DomainOpenPred (U : Set (Fin 4)) : Prop :=
  ((3 : Fin 4) ∈ U → ∀ x : Fin 4, x ∈ U) ∧ ((2 : Fin 4) ∈ U → (0 : Fin 4) ∈ U ∧ (1 : Fin 4) ∈ U)

private lemma example33Domain_open_iff (U : Set (Fin 4)) :
    (U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {0, 1, 2} ∨ U = Set.univ) ↔
      example33DomainOpenPred U := by
  refine ⟨by rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [example33DomainOpenPred],
    fun ⟨h3, h2⟩ ↦ ?_⟩
  by_cases h3U : (3 : Fin 4) ∈ U
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ext x; simp [h3 h3U x])))))
  · by_cases h2U : (2 : Fin 4) ∈ U
    · have h0U : (0 : Fin 4) ∈ U := (h2 h2U).1; have h1U : (1 : Fin 4) ∈ U := (h2 h2U).2
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [*])))))
    · by_cases h0U : (0 : Fin 4) ∈ U <;> by_cases h1U : (1 : Fin 4) ∈ U
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [*]))))
      · exact Or.inr (Or.inl (by ext x; fin_cases x <;> simp [*]))
      · exact Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [*])))
      · exact Or.inl (by ext x; fin_cases x <;> simp [*])

/-- Domain topology $\tau = \{\emptyset, \{a\}, \{b\}, \{a, b\}, \{a, b, c\}, X\}$ on
$X = \mathrm{Fin}\ 4$ (`sample-BSPM.tex:156`). -/
@[instance_reducible]
def example33DomainTopology : TopologicalSpace (Fin 4) where
  IsOpen U := U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {0, 1, 2} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  isOpen_inter s t hs ht := by
    rw [example33Domain_open_iff] at hs ht ⊢
    exact ⟨fun h x ↦ ⟨hs.1 h.1 x, ht.1 h.2 x⟩,
      fun h ↦ ⟨⟨(hs.2 h.1).1, (ht.2 h.2).1⟩, ⟨(hs.2 h.1).2, (ht.2 h.2).2⟩⟩⟩
  isOpen_sUnion S hS := by
    rw [example33Domain_open_iff]
    refine ⟨fun ⟨t, htS, h3t⟩ x ↦
        mem_sUnion.mpr ⟨t, htS, ((example33Domain_open_iff t).mp (hS t htS)).1 h3t x⟩,
      fun ⟨t, htS, h2t⟩ ↦ ?_⟩
    have ht := ((example33Domain_open_iff t).mp (hS t htS)).2 h2t
    exact ⟨mem_sUnion.mpr ⟨t, htS, ht.1⟩, mem_sUnion.mpr ⟨t, htS, ht.2⟩⟩

private def example33CodomainOpenPred (U : Set (Fin 4)) : Prop :=
  ((3 : Fin 4) ∈ U → ∀ x : Fin 4, x ∈ U) ∧
  ((1 : Fin 4) ∈ U → (2 : Fin 4) ∈ U) ∧ ((2 : Fin 4) ∈ U → (1 : Fin 4) ∈ U)

private lemma example33Codomain_open_iff (U : Set (Fin 4)) :
    (U = ∅ ∨ U = Set.univ ∨ U = {0} ∨ U = {1, 2} ∨ U = {0, 1, 2}) ↔
      example33CodomainOpenPred U := by
  refine ⟨by rintro (rfl | rfl | rfl | rfl | rfl) <;> simp [example33CodomainOpenPred],
    fun ⟨h3, h12, h21⟩ ↦ ?_⟩
  by_cases h3U : (3 : Fin 4) ∈ U
  · exact Or.inr (Or.inl (by ext x; simp [h3 h3U x]))
  · by_cases h0U : (0 : Fin 4) ∈ U <;> by_cases h1U : (1 : Fin 4) ∈ U
    · have h2U : (2 : Fin 4) ∈ U := h12 h1U
      exact Or.inr (Or.inr (Or.inr (Or.inr (by ext x; fin_cases x <;> simp [*]))))
    · have h2U : (2 : Fin 4) ∉ U := fun h ↦ h1U (h21 h)
      exact Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [*])))
    · have h2U : (2 : Fin 4) ∈ U := h12 h1U
      exact Or.inr (Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [*]))))
    · have h2U : (2 : Fin 4) ∉ U := fun h ↦ h1U (h21 h)
      exact Or.inl (by ext x; fin_cases x <;> simp [*])

/-- Codomain topology $\sigma = \{\emptyset, X, \{a\}, \{b, c\}, \{a, b, c\}\}$ on
$X = \mathrm{Fin}\ 4$ (`sample-BSPM.tex:156`). -/
@[instance_reducible]
def example33CodomainTopology : TopologicalSpace (Fin 4) where
  IsOpen U := U = ∅ ∨ U = Set.univ ∨ U = {0} ∨ U = {1, 2} ∨ U = {0, 1, 2}
  isOpen_univ := Or.inr (Or.inl rfl)
  isOpen_inter s t hs ht := by
    rw [example33Codomain_open_iff] at hs ht ⊢
    exact ⟨fun h x ↦ ⟨hs.1 h.1 x, ht.1 h.2 x⟩,
      fun h ↦ ⟨hs.2.1 h.1, ht.2.1 h.2⟩, fun h ↦ ⟨hs.2.2 h.1, ht.2.2 h.2⟩⟩
  isOpen_sUnion S hS := by
    rw [example33Codomain_open_iff]
    exact ⟨fun ⟨t, htS, h3t⟩ x ↦
        mem_sUnion.mpr ⟨t, htS, ((example33Codomain_open_iff t).mp (hS t htS)).1 h3t x⟩,
      fun ⟨t, htS, h1t⟩ ↦
        mem_sUnion.mpr ⟨t, htS, ((example33Codomain_open_iff t).mp (hS t htS)).2.1 h1t⟩,
      fun ⟨t, htS, h2t⟩ ↦
        mem_sUnion.mpr ⟨t, htS, ((example33Codomain_open_iff t).mp (hS t htS)).2.2 h2t⟩⟩

/-- Function $f = \{(a, a), (b, c), (c, b), (d, d)\}$ of Example 3.3 (`sample-BSPM.tex:156`). -/
def example33Fun : Fin 4 → Fin 4
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3

private lemma example33Domain_isRegularOpen_zero :
    @IsRegularOpen (Fin 4) example33DomainTopology ({0} : Set (Fin 4)) := by
  let _ : TopologicalSpace (Fin 4) := example33DomainTopology
  have hclosed : IsClosed ({0, 2, 3} : Set (Fin 4)) := by
    rw [← isOpen_compl_iff]
    have hcompl : ({0, 2, 3} : Set (Fin 4))ᶜ = {1} := by ext x; fin_cases x <;> decide
    exact hcompl ▸ Or.inr (Or.inr (Or.inl rfl))
  refine isRegularOpen_of_isOpen_isClosed (Or.inr (Or.inl rfl)) hclosed
    (by intro x hx; simp_all) fun W hW hWF ↦ ?_
  rcases hW with rfl | rfl | rfl | rfl | rfl | rfl
  · exact empty_subset _
  · exact Subset.rfl
  all_goals exfalso; have h1 := hWF (by simp : (1 : Fin 4) ∈ _); revert h1; decide

private lemma example33Domain_isRegularOpen_one :
    @IsRegularOpen (Fin 4) example33DomainTopology ({1} : Set (Fin 4)) := by
  let _ : TopologicalSpace (Fin 4) := example33DomainTopology
  have hclosed : IsClosed ({1, 2, 3} : Set (Fin 4)) := by
    rw [← isOpen_compl_iff]
    have hcompl : ({1, 2, 3} : Set (Fin 4))ᶜ = {0} := by ext x; fin_cases x <;> decide
    exact hcompl ▸ Or.inr (Or.inl rfl)
  refine isRegularOpen_of_isOpen_isClosed (Or.inr (Or.inr (Or.inl rfl))) hclosed
    (by intro x hx; simp_all) fun W hW hWF ↦ ?_
  rcases hW with rfl | rfl | rfl | rfl | rfl | rfl
  · exact empty_subset _
  · exfalso; have h0 := hWF (by simp : (0 : Fin 4) ∈ _); revert h0; decide
  · exact Subset.rfl
  all_goals exfalso; have h0 := hWF (by simp : (0 : Fin 4) ∈ _); revert h0; decide

/-- **Example 3.3** (`sample-BSPM.tex:155-157`):
`example33Fun` is both $e$-continuous and weakly $e$-continuous from
`(Fin 4, example33DomainTopology)` to `(Fin 4, example33CodomainTopology)`, but is not
$eR$-continuous. -/
theorem example33_isEContinuous_isWeaklyEContinuous_not_isERContinuous :
    @IsEContinuous (Fin 4) (Fin 4) example33DomainTopology example33CodomainTopology
      example33Fun ∧
    @IsWeaklyEContinuous (Fin 4) (Fin 4) example33DomainTopology example33CodomainTopology
      example33Fun ∧
    ¬ @IsERContinuous (Fin 4) (Fin 4) example33DomainTopology example33CodomainTopology
      example33Fun := by
  let _ : TopologicalSpace (Fin 4) := example33DomainTopology
  have hECont :
      @IsEContinuous (Fin 4) (Fin 4) example33DomainTopology example33CodomainTopology
        example33Fun := by
    rw [@isEContinuous_iff (Fin 4) (Fin 4) example33DomainTopology example33CodomainTopology
      example33Fun]
    intro V hV
    rcases hV with rfl | rfl | rfl | rfl | rfl
    · exact isEOpen_empty
    · exact isEOpen_univ
    · have hpre : example33Fun ⁻¹' ({0} : Set (Fin 4)) = {0} := by
        ext x; fin_cases x <;> simp [example33Fun]
      rw [hpre]; exact IsOpen.isEOpen (Or.inr (Or.inl rfl))
    · have hpre : example33Fun ⁻¹' ({1, 2} : Set (Fin 4)) = {1, 2} := by
        ext x; fin_cases x <;> simp [example33Fun]
      rw [hpre]
      refine isEOpen_of_isRegularOpen_subset_of_subset_closure
        example33Domain_isRegularOpen_one (by intro x hx; simp_all)
        (subset_closure_of_forall_isOpen fun x hx W hW hxW ↦ ⟨1, by simp, ?_⟩)
      rcases hW with rfl | rfl | rfl | rfl | rfl | rfl <;>
        fin_cases x <;> revert hx hxW <;> decide
    · have hpre : example33Fun ⁻¹' ({0, 1, 2} : Set (Fin 4)) = {0, 1, 2} := by
        ext x; fin_cases x <;> simp [example33Fun]
      rw [hpre]; exact IsOpen.isEOpen (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hWeakECont :
      @IsWeaklyEContinuous (Fin 4) (Fin 4) example33DomainTopology example33CodomainTopology
        example33Fun := by
    rw [@isWeaklyEContinuous_iff (Fin 4) (Fin 4) example33DomainTopology example33CodomainTopology
      example33Fun]
    intro x V hV hfxV
    refine ⟨example33Fun ⁻¹' V,
      (@isEContinuous_iff (Fin 4) (Fin 4) example33DomainTopology example33CodomainTopology
        example33Fun).mp hECont V hV,
      hfxV, (image_preimage_subset example33Fun V).trans
        (@subset_closure (Fin 4) example33CodomainTopology V)⟩
  refine ⟨hECont, hWeakECont, ?_⟩
  rw [@isERContinuous_iff (Fin 4) (Fin 4) example33DomainTopology example33CodomainTopology
    example33Fun]
  intro hER
  have hreg : IsERegular (example33Fun ⁻¹' ({0, 1, 2} : Set (Fin 4))) :=
    hER {0, 1, 2} (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hpre : (example33Fun ⁻¹' ({0, 1, 2} : Set (Fin 4)))ᶜ = {3} := by
    ext x; fin_cases x <;> simp [example33Fun]
  have hF_compl : ({2, 3} : Set (Fin 4))ᶜ = {0} ∪ {1} := by ext x; fin_cases x <;> decide
  have hF_delta : IsDeltaClosed ({2, 3} : Set (Fin 4)) := by
    rw [isDeltaClosed_iff, hF_compl]
    exact example33Domain_isRegularOpen_zero.isDeltaOpen.union
      example33Domain_isRegularOpen_one.isDeltaOpen
  refine not_isEOpen_of_subset_isDeltaClosed (x := (3 : Fin 4)) (by simp)
    (by intro x hx; simp_all) hF_delta (fun W hW hWF ↦ ?_)
    (hpre ▸ isEClosed_iff.mp hreg.isEClosed)
  rcases hW with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exfalso; have h0 := hWF (by simp : (0 : Fin 4) ∈ _); revert h0; decide
  · exfalso; have h1 := hWF (by simp : (1 : Fin 4) ∈ _); revert h1; decide
  all_goals exfalso; have h0 := hWF (by simp : (0 : Fin 4) ∈ _); revert h0; decide

/-! ### Example 4.1 (`sample-BSPM.tex:613-615`) -/

private def example41OpenPred (U : Set (Fin 4)) : Prop :=
  ((2 : Fin 4) ∈ U → (0 : Fin 4) ∈ U ∧ (1 : Fin 4) ∈ U) ∧
  ((3 : Fin 4) ∈ U → (0 : Fin 4) ∈ U ∧ (1 : Fin 4) ∈ U)

private lemma example41_open_iff (U : Set (Fin 4)) :
    (U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = Set.univ) ↔
      example41OpenPred U := by
  refine ⟨by rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [example41OpenPred],
    fun ⟨h2, h3⟩ ↦ ?_⟩
  by_cases h2U : (2 : Fin 4) ∈ U <;> by_cases h3U : (3 : Fin 4) ∈ U
  · have h0U : (0 : Fin 4) ∈ U := (h2 h2U).1; have h1U : (1 : Fin 4) ∈ U := (h2 h2U).2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ext x; fin_cases x <;> simp [*]))))))
  · have h0U : (0 : Fin 4) ∈ U := (h2 h2U).1; have h1U : (1 : Fin 4) ∈ U := (h2 h2U).2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [*])))))
  · have h0U : (0 : Fin 4) ∈ U := (h3 h3U).1; have h1U : (1 : Fin 4) ∈ U := (h3 h3U).2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [*]))))))
  · by_cases h0U : (0 : Fin 4) ∈ U <;> by_cases h1U : (1 : Fin 4) ∈ U
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [*]))))
    · exact Or.inr (Or.inl (by ext x; fin_cases x <;> simp [*]))
    · exact Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [*])))
    · exact Or.inl (by ext x; fin_cases x <;> simp [*])

/-- Topology $\tau = \{\emptyset, \{a\}, \{b\}, \{a, b\}, \{a, b, c\}, \{a, b, d\}, X\}$ on
$X = \mathrm{Fin}\ 4$ of Example 4.1 (`sample-BSPM.tex:614`). -/
@[instance_reducible]
def example41Topology : TopologicalSpace (Fin 4) where
  IsOpen U :=
    U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  isOpen_inter s t hs ht := by
    rw [example41_open_iff] at hs ht ⊢
    exact ⟨fun h ↦ ⟨⟨(hs.1 h.1).1, (ht.1 h.2).1⟩, ⟨(hs.1 h.1).2, (ht.1 h.2).2⟩⟩,
      fun h ↦ ⟨⟨(hs.2 h.1).1, (ht.2 h.2).1⟩, ⟨(hs.2 h.1).2, (ht.2 h.2).2⟩⟩⟩
  isOpen_sUnion S hS := by
    rw [example41_open_iff]
    refine ⟨fun ⟨t, htS, h2t⟩ ↦ ?_, fun ⟨t, htS, h3t⟩ ↦ ?_⟩
    · have ht := ((example41_open_iff t).mp (hS t htS)).1 h2t
      exact ⟨mem_sUnion.mpr ⟨t, htS, ht.1⟩, mem_sUnion.mpr ⟨t, htS, ht.2⟩⟩
    · have ht := ((example41_open_iff t).mp (hS t htS)).2 h3t
      exact ⟨mem_sUnion.mpr ⟨t, htS, ht.1⟩, mem_sUnion.mpr ⟨t, htS, ht.2⟩⟩

/-- **Example 4.1** (`sample-BSPM.tex:614`):
In `(Fin 4, example41Topology)`, the only clopen sets are $\emptyset$ and `Set.univ`
($CO(X) = \{\emptyset, X\}$). -/
theorem example41_isClopen_iff (U : Set (Fin 4)) :
    @IsClopen (Fin 4) example41Topology U ↔ U = ∅ ∨ U = Set.univ := by
  let _ : TopologicalSpace (Fin 4) := example41Topology
  refine ⟨fun ⟨hclosed, hopen⟩ ↦ ?_, by rintro (rfl | rfl); exacts [isClopen_empty, isClopen_univ]⟩
  have hcompl : IsOpen Uᶜ := isOpen_compl_iff.mpr hclosed
  rcases hopen with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact False.elim ((((example41_open_iff {0}ᶜ).mp hcompl).1 (by simp)).1 (by simp))
  · exact False.elim ((((example41_open_iff {1}ᶜ).mp hcompl).1 (by simp)).2 (by simp))
  · exact False.elim ((((example41_open_iff {0, 1}ᶜ).mp hcompl).1 (by simp)).1 (by simp))
  · exact False.elim ((((example41_open_iff {0, 1, 2}ᶜ).mp hcompl).2 (by simp)).1 (by simp))
  · exact False.elim ((((example41_open_iff {0, 1, 3}ᶜ).mp hcompl).1 (by simp)).1 (by simp))
  · exact Or.inr rfl

private lemma example41_isRegularOpen_zero :
    @IsRegularOpen (Fin 4) example41Topology ({0} : Set (Fin 4)) := by
  let _ : TopologicalSpace (Fin 4) := example41Topology
  have hclosed : IsClosed ({0, 2, 3} : Set (Fin 4)) := by
    rw [← isOpen_compl_iff]
    have hcompl : ({0, 2, 3} : Set (Fin 4))ᶜ = {1} := by ext x; fin_cases x <;> decide
    exact hcompl ▸ Or.inr (Or.inr (Or.inl rfl))
  refine isRegularOpen_of_isOpen_isClosed (Or.inr (Or.inl rfl)) hclosed
    (by intro x hx; simp_all) fun W hW hWF ↦ ?_
  rcases hW with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact empty_subset _
  · exact Subset.rfl
  all_goals exfalso; have h1 := hWF (by simp : (1 : Fin 4) ∈ _); revert h1; decide

private lemma example41_isRegularOpen_one :
    @IsRegularOpen (Fin 4) example41Topology ({1} : Set (Fin 4)) := by
  let _ : TopologicalSpace (Fin 4) := example41Topology
  have hclosed : IsClosed ({1, 2, 3} : Set (Fin 4)) := by
    rw [← isOpen_compl_iff]
    have hcompl : ({1, 2, 3} : Set (Fin 4))ᶜ = {0} := by ext x; fin_cases x <;> decide
    exact hcompl ▸ Or.inr (Or.inl rfl)
  refine isRegularOpen_of_isOpen_isClosed (Or.inr (Or.inr (Or.inl rfl))) hclosed
    (by intro x hx; simp_all) fun W hW hWF ↦ ?_
  rcases hW with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact empty_subset _
  · exfalso; have h0 := hWF (by simp : (0 : Fin 4) ∈ _); revert h0; decide
  · exact Subset.rfl
  all_goals exfalso; have h0 := hWF (by simp : (0 : Fin 4) ∈ _); revert h0; decide

private lemma example41_isEOpen_of_zero {A : Set (Fin 4)}
    (h0 : (0 : Fin 4) ∈ A) (h1 : (1 : Fin 4) ∉ A) :
    @IsEOpen (Fin 4) example41Topology A := by
  let _ : TopologicalSpace (Fin 4) := example41Topology
  refine isEOpen_of_isRegularOpen_subset_of_subset_closure example41_isRegularOpen_zero
    (singleton_subset_iff.mpr h0)
    (subset_closure_of_forall_isOpen fun x hx W hW hxW ↦ ⟨0, by simp, ?_⟩)
  have hx1 : x ≠ 1 := fun h ↦ h1 (h ▸ hx)
  rcases hW with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases x <;> revert hx1 hxW <;> decide

private lemma example41_isEOpen_of_one {A : Set (Fin 4)}
    (h1 : (1 : Fin 4) ∈ A) (h0 : (0 : Fin 4) ∉ A) :
    @IsEOpen (Fin 4) example41Topology A := by
  let _ : TopologicalSpace (Fin 4) := example41Topology
  refine isEOpen_of_isRegularOpen_subset_of_subset_closure example41_isRegularOpen_one
    (singleton_subset_iff.mpr h1)
    (subset_closure_of_forall_isOpen fun x hx W hW hxW ↦ ⟨1, by simp, ?_⟩)
  have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
  rcases hW with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases x <;> revert hx0 hxW <;> decide

private lemma example41_isERegular_of_zero_not_one {A : Set (Fin 4)}
    (h0 : (0 : Fin 4) ∈ A) (h1 : (1 : Fin 4) ∉ A) :
    @IsERegular (Fin 4) example41Topology A := by
  let _ : TopologicalSpace (Fin 4) := example41Topology
  exact isERegular_iff.mpr ⟨example41_isEOpen_of_zero h0 h1,
    isEClosed_iff.mpr (example41_isEOpen_of_one h1 (by simp [h0]))⟩

/-- **Example 4.1** (`sample-BSPM.tex:613-615`):
`(Fin 4, example41Topology)` is an $eR$-$T_2$ space, but is not a clopen $T_2$ space. -/
theorem example41_isERT2Space_and_not_isClopenT2Space :
    @IsERT2Space (Fin 4) example41Topology ∧ ¬ @IsClopenT2Space (Fin 4) example41Topology := by
  let _ : TopologicalSpace (Fin 4) := example41Topology
  have hAC : IsERegular ({0, 2} : Set (Fin 4)) :=
    example41_isERegular_of_zero_not_one (by simp) (by decide)
  have hAD : IsERegular ({0, 3} : Set (Fin 4)) :=
    example41_isERegular_of_zero_not_one (by simp) (by decide)
  refine ⟨isERT2Space_iff.mpr fun x y hxy ↦ ?_, ?_⟩
  · by_cases hxyAC : (x ∈ ({0, 2} : Set (Fin 4))) ≠ (y ∈ ({0, 2} : Set (Fin 4)))
    · by_cases hx : x ∈ ({0, 2} : Set (Fin 4))
      · exact ⟨{0, 2}, {0, 2}ᶜ, hAC, hAC.compl, hx, fun hy ↦ hxyAC (by simp [hx, hy]),
          disjoint_compl_right⟩
      · exact ⟨{0, 2}ᶜ, {0, 2}, hAC.compl, hAC, hx,
          by_contra fun hy ↦ hxyAC (by simp [hx, hy]), disjoint_compl_left⟩
    · by_cases hx : x ∈ ({0, 3} : Set (Fin 4))
      · refine ⟨{0, 3}, {0, 3}ᶜ, hAD, hAD.compl, hx, ?_, disjoint_compl_right⟩
        fin_cases x <;> fin_cases y <;> revert hxy hxyAC hx <;> decide
      · refine ⟨{0, 3}ᶜ, {0, 3}, hAD.compl, hAD, hx, ?_, disjoint_compl_left⟩
        fin_cases x <;> fin_cases y <;> revert hxy hxyAC hx <;> decide
  · rw [isClopenT2Space_iff]
    intro hclopenT2
    obtain ⟨U, V, hU, hV, h0U, h1V, hdisj⟩ := hclopenT2 (by decide : (0 : Fin 4) ≠ 1)
    rcases (example41_isClopen_iff U).mp hU with rfl | rfl
    · exact h0U
    · rcases (example41_isClopen_iff V).mp hV with rfl | rfl
      · exact h1V
      · exact Set.disjoint_left.mp hdisj (mem_univ (0 : Fin 4)) (mem_univ (0 : Fin 4))

/-! ### Non-Degenerate Intended-Domain Witnesses on $\mathbb{R}$ -/

/-- Every non-degenerate closed bounded interval $[a, b] \subseteq \mathbb{R}$ ($a < b$) is
$e$-regular in the standard Euclidean topology on $\mathbb{R}$. -/
theorem isERegular_Icc_real {a b : ℝ} (hab : a < b) :
    IsERegular (Set.Icc a b) := by
  refine isERegular_iff.mpr ⟨?_, isClosed_Icc.isEClosed⟩
  refine isEOpen_of_isRegularOpen_subset_of_subset_closure (isRegularOpen_Ioo hab)
    Set.Ioo_subset_Icc_self ?_
  rw [closure_Ioo hab.ne]

/-- Every non-degenerate closed bounded interval $[a, b] \subseteq \mathbb{R}$ ($a < b$) is not
clopen in $\mathbb{R}$, witnessing that $e$-regular sets strictly generalize clopen sets on
$\mathbb{R}$. -/
theorem not_isClopen_Icc_real {a b : ℝ} (hab : a < b) :
    ¬ IsClopen (Set.Icc a b) := by
  intro h
  have hint : interior (Set.Icc a b) = Set.Icc a b := h.2.interior_eq
  rw [interior_Icc] at hint
  have ha : a ∈ Set.Ioo a b := hint.symm ▸ ⟨le_rfl, hab.le⟩
  exact lt_irrefl a ha.1

private lemma eClosure_subset_closure {X : Type*} [TopologicalSpace X] (V : Set X) :
    eClosure V ⊆ closure V :=
  eClosure_minimal subset_closure isClosed_closure.isEClosed

/-- The identity map $\mathrm{id} : \mathbb{R} \to \mathbb{R}$ is weakly $eR$-continuous. -/
theorem isWeaklyERContinuous_id_real :
    IsWeaklyERContinuous (id : ℝ → ℝ) := by
  rw [isWeaklyERContinuous_iff]
  intro x
  rw [isWeaklyERContinuousAt_iff]
  intro V hV hxV
  refine ⟨eClosure V, isERegular_eClosure hV.isEOpen, subset_eClosure hxV, ?_⟩
  simpa using eClosure_subset_closure V

/-- The identity map $\mathrm{id} : \mathbb{R} \to \mathbb{R}$ is strongly
$\theta$-$e$-continuous. -/
theorem isStronglyThetaEContinuous_id_real :
    IsStronglyThetaEContinuous (id : ℝ → ℝ) := by
  rw [isStronglyThetaEContinuous_iff]
  intro x V hV hxV
  obtain ⟨F, hF_nhds, hF_closed, hFV⟩ := exists_mem_nhds_isClosed_subset (hV.mem_nhds hxV)
  refine ⟨interior F, isOpen_interior.isEOpen, mem_interior_iff_mem_nhds.mpr hF_nhds, ?_⟩
  have hcl : closure (interior F) ⊆ V :=
    ((closure_mono interior_subset).trans hF_closed.closure_eq.subset).trans hFV
  simpa using (eClosure_subset_closure (interior F)).trans hcl

/-- The identity map $\mathrm{id} : \mathbb{R} \to \mathbb{R}$ has an $er$-graph. -/
theorem hasERGraph_id_real :
    HasERGraph (id : ℝ → ℝ) := by
  rw [hasERGraph_iff]
  intro x y hxy
  have hne : x ≠ y := fun h ↦ hxy (by simp [h])
  obtain ⟨U₀, hxU₀, hU₀, V, hyV, hV, hdisj⟩ := exists_open_nhds_disjoint_closure hne
  refine ⟨eClosure U₀, V, isERegular_eClosure hU₀.isEOpen, subset_eClosure hxU₀, hV, hyV, ?_⟩
  rw [eq_empty_iff_forall_notMem]
  rintro ⟨z, w⟩ ⟨⟨hzU, hwV⟩, hgraph⟩
  have hzw : w = z := by simpa using hgraph
  subst hzw
  exact Set.disjoint_left.mp hdisj (eClosure_subset_closure U₀ hzU) hwV

/-- The Euclidean real line $\mathbb{R}$ is an $eR$-$T_2$ space. -/
theorem isERT2Space_real :
    IsERT2Space ℝ := by
  rw [isERT2Space_iff]
  intro x y hxy
  obtain ⟨U₀, hxU₀, hU₀, V₀, hyV₀, hV₀, hdisj⟩ := exists_open_nhds_disjoint_closure hxy
  refine ⟨eClosure U₀, eClosure V₀, isERegular_eClosure hU₀.isEOpen,
    isERegular_eClosure hV₀.isEOpen, subset_eClosure hxU₀, subset_eClosure hyV₀, ?_⟩
  exact hdisj.mono (eClosure_subset_closure U₀) (eClosure_subset_closure V₀)

/-- The Euclidean real line $\mathbb{R}$ is an $eR$-$T_1$ space. -/
theorem isERT1Space_real :
    IsERT1Space ℝ := by
  rw [isERT1Space_iff]
  intro x y hxy
  obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := isERT2Space_iff.mp isERT2Space_real hxy
  exact ⟨U, V, hU, hV, hxU, hyV,
    fun hyU ↦ Set.disjoint_left.mp hdisj hyU hyV,
    fun hxV ↦ Set.disjoint_left.mp hdisj hxU hxV⟩

end Papers.arxiv_2405_09294
