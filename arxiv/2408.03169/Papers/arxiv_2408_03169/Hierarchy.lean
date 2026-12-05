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

public import Papers.arxiv_2408_03169.Defs

/-!
# Hierarchy of $a$-Locally Closed Sets and Finite Counterexamples

This module formalizes the inclusion hierarchy connecting $a$-locally closed sets with $a$-open,
$a$-closed, locally closed, $\alpha$-locally closed, feebly locally closed, $b$-locally closed,
and $e$-locally closed sets, together with finite four-point topological spaces on `Fin 4`
witnessing the strictness of these inclusions and illustrating $a$-spaces, following Bilge İzci
and Murad Özkoç, "On $a$-locally Closed Sets" (`arXiv:2408.03169`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_03169.isALocallyClosed_of_isAOpen`,
  `Papers.arxiv_2408_03169.isALocallyClosed_of_isAClosed`:
  every $a$-open set and every $a$-closed set is $a$-locally closed.
- `Papers.arxiv_2408_03169.IsALocallyClosed.isELocallyClosed`:
  every $a$-locally closed set is $e$-locally closed.
- `Papers.arxiv_2408_03169.isFeeblyOpen_of_isAOpen`,
  `Papers.arxiv_2408_03169.isFeeblyClosed_of_isAClosed`:
  every $a$-open (resp. $a$-closed) set is feebly open (resp. feebly closed).
- `Papers.arxiv_2408_03169.IsALocallyClosed.isFeeblyLocallyClosed`,
  `Papers.arxiv_2408_03169.IsALocallyClosed.isAlphaLocallyClosed`:
  every $a$-locally closed set is both feebly locally closed and $\alpha$-locally closed.
- `Papers.arxiv_2408_03169.isFeeblyLocallyClosed_of_isLocallyClosed`,
  `Papers.arxiv_2408_03169.isAlphaLocallyClosed_of_isLocallyClosed`,
  `Papers.arxiv_2408_03169.IsFeeblyLocallyClosed.isBLocallyClosed`,
  `Papers.arxiv_2408_03169.IsFeeblyLocallyClosed.isELocallyClosed`,
  `Papers.arxiv_2408_03169.IsAlphaLocallyClosed.isBLocallyClosed`,
  `Papers.arxiv_2408_03169.IsAlphaLocallyClosed.isELocallyClosed`:
  the remaining implication arrows in the locally closed hierarchy diagram.
- `Papers.arxiv_2408_03169.fin4Example1Topology`,
  `Papers.arxiv_2408_03169.fin4Example2Topology`,
  `Papers.arxiv_2408_03169.fin4Example3Topology`,
  `Papers.arxiv_2408_03169.fin4ASpaceTopology`:
  explicit four-point topologies on `Fin 4` separating $a$-locally closed sets from locally
  closed, $\alpha$-locally closed, feebly locally closed, and $e$-locally closed sets, showing
  that disjointness from an $a$-closed set does not imply $a$-locally closedness, and exhibiting
  a non-trivial $a$-space.

## Source correspondence

- Source preprint: `arXiv:2408.03169`, `main.tex`
- Section 3, Theorem 3.2 (`main.tex`, lines 150–154):
  `isALocallyClosed_of_isAOpen`, `isALocallyClosed_of_isAClosed`.
- Section 3, Theorem 3.3 (`main.tex`, lines 169–171):
  `IsALocallyClosed.isELocallyClosed`.
- Section 3, Lemma 3.4 (`\label{lemma2}`, `main.tex`, lines 183–188):
  `isFeeblyOpen_of_isAOpen`, `isFeeblyClosed_of_isAClosed`.
- Section 3, Theorem 3.5 (`main.tex`, lines 203–209):
  `IsALocallyClosed.isFeeblyLocallyClosed`, `IsALocallyClosed.isAlphaLocallyClosed`.
- Section 3, Remark 3.6 (`main.tex`, lines 240–250):
  `isFeeblyLocallyClosed_of_isLocallyClosed`, `isAlphaLocallyClosed_of_isLocallyClosed`,
  `IsFeeblyLocallyClosed.isBLocallyClosed`, `IsFeeblyLocallyClosed.isELocallyClosed`,
  `IsAlphaLocallyClosed.isBLocallyClosed`, `IsAlphaLocallyClosed.isELocallyClosed`.
- Section 3, Example 3.7 (`main.tex`, lines 263–265) and Example 3.16 (`main.tex`, lines 388–391):
  `fin4Example1Topology` and the counterexample properties of `{0}` and `{1}`.
- Section 3, Example 3.8 (`main.tex`, lines 267–269):
  `fin4Example2Topology` and the counterexample property of `{0}`.
- Section 3, Example 3.9 (`main.tex`, lines 271–273):
  `fin4Example3Topology` and the counterexample property of `{2}`.
- Section 3, Example 3.20 (`main.tex`, lines 443–445):
  `fin4ASpaceTopology` and `isASpace_fin4ASpace`.

## Formalization Notes

- In Section 3 (`main.tex`, line 208), part (b) of Theorem 3.5 prints
  "$aLC(X)\subseteq \alpha C(X)$", omitting the "L" in "$\alpha LC(X)$"; the proof at line 232
  ("$\Rightarrow A\in \alpha LC(X)$") and the implication diagram in Remark 3.6 at line 247 confirm
  the intended inclusion $aLC(X)\subseteq \alpha LC(X)$, formalized here as
  `IsALocallyClosed.isAlphaLocallyClosed`.
-/

public section

namespace Papers.arxiv_2408_03169

open Set TopologicalSpace

section Hierarchy

variable {X : Type*} [TopologicalSpace X]

/-- Every $a$-open subset of a topological space is $a$-locally closed. -/
theorem isALocallyClosed_of_isAOpen {s : Set X} (hs : IsAOpen s) : IsALocallyClosed s :=
  ⟨s, Set.univ, hs, isAClosed_univ, (Set.inter_univ s).symm⟩

/-- Every $a$-closed subset of a topological space is $a$-locally closed. -/
theorem isALocallyClosed_of_isAClosed {s : Set X} (hs : IsAClosed s) : IsALocallyClosed s :=
  ⟨Set.univ, s, isAOpen_univ, hs, (Set.univ_inter s).symm⟩

/-- Every $a$-locally closed subset of a topological space is $e$-locally closed. -/
theorem IsALocallyClosed.isELocallyClosed {s : Set X} (hs : IsALocallyClosed s) :
    IsELocallyClosed s := by
  obtain ⟨U, V, hU, hV, rfl⟩ := hs
  exact ⟨U, V, hU.isEOpen, hV.isEClosed, rfl⟩

/-- Every $a$-open subset of a topological space is feebly open. -/
theorem isFeeblyOpen_of_isAOpen {s : Set X} (hs : IsAOpen s) : IsFeeblyOpen s :=
  hs.isFeeblyOpen

/-- Every $a$-closed subset of a topological space is feebly closed. -/
theorem isFeeblyClosed_of_isAClosed {s : Set X} (hs : IsAClosed s) : IsFeeblyClosed s :=
  isFeeblyClosed_iff.mpr (isFeeblyOpen_of_isAOpen (isAClosed_iff.mp hs))

/-- Every $a$-locally closed subset of a topological space is feebly locally closed. -/
theorem IsALocallyClosed.isFeeblyLocallyClosed {s : Set X} (hs : IsALocallyClosed s) :
    IsFeeblyLocallyClosed s := by
  obtain ⟨U, V, hU, hV, rfl⟩ := hs
  exact ⟨U, V, isFeeblyOpen_of_isAOpen hU, isFeeblyClosed_of_isAClosed hV, rfl⟩

/-- Every $a$-locally closed subset of a topological space is $\alpha$-locally closed. -/
theorem IsALocallyClosed.isAlphaLocallyClosed {s : Set X} (hs : IsALocallyClosed s) :
    IsAlphaLocallyClosed s := by
  obtain ⟨U, V, hU, hV, rfl⟩ := hs
  exact ⟨U, V, hU.isAlphaOpen, hV.isAlphaClosed, rfl⟩

/-- Every locally closed subset of a topological space is feebly locally closed. -/
theorem isFeeblyLocallyClosed_of_isLocallyClosed {s : Set X} (hs : IsLocallyClosed s) :
    IsFeeblyLocallyClosed s := by
  obtain ⟨U, V, hU, hV, rfl⟩ := hs
  exact ⟨U, V, hU.isFeeblyOpen, hV.isFeeblyClosed, rfl⟩

/-- Every locally closed subset of a topological space is $\alpha$-locally closed. -/
theorem isAlphaLocallyClosed_of_isLocallyClosed {s : Set X} (hs : IsLocallyClosed s) :
    IsAlphaLocallyClosed s := by
  obtain ⟨U, V, hU, hV, rfl⟩ := hs
  exact ⟨U, V, hU.isAlphaOpen, hV.isAlphaClosed, rfl⟩

/-- Every feebly locally closed subset of a topological space is $b$-locally closed. -/
theorem IsFeeblyLocallyClosed.isBLocallyClosed {s : Set X} (hs : IsFeeblyLocallyClosed s) :
    IsBLocallyClosed s := by
  obtain ⟨U, V, hU, hV, rfl⟩ := hs
  exact ⟨U, V, hU.isBOpen, hV.isBClosed, rfl⟩

/-- Every feebly locally closed subset of a topological space is $e$-locally closed. -/
theorem IsFeeblyLocallyClosed.isELocallyClosed {s : Set X} (hs : IsFeeblyLocallyClosed s) :
    IsELocallyClosed s := by
  obtain ⟨U, V, hU, hV, rfl⟩ := hs
  exact ⟨U, V, hU.isEOpen, hV.isEClosed, rfl⟩

/-- Every $\alpha$-locally closed subset of a topological space is $b$-locally closed. -/
theorem IsAlphaLocallyClosed.isBLocallyClosed {s : Set X} (hs : IsAlphaLocallyClosed s) :
    IsBLocallyClosed s := by
  obtain ⟨U, V, hU, hV, rfl⟩ := hs
  exact ⟨U, V, hU.isBOpen, hV.isBClosed, rfl⟩

/-- Every $\alpha$-locally closed subset of a topological space is $e$-locally closed. -/
theorem IsAlphaLocallyClosed.isELocallyClosed {s : Set X} (hs : IsAlphaLocallyClosed s) :
    IsELocallyClosed s := by
  obtain ⟨U, V, hU, hV, rfl⟩ := hs
  exact ⟨U, V, hU.isEOpen, hV.isEClosed, rfl⟩

end Hierarchy

section FiniteExamples

private lemma fin4Example1_mem_iff {U : Set (Fin 4)} :
    (U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {0, 2, 3} ∨ U = Set.univ) ↔
      (((2 : Fin 4) ∈ U ↔ (3 : Fin 4) ∈ U) ∧ ((2 : Fin 4) ∈ U → (0 : Fin 4) ∈ U)) := by
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  · rintro ⟨h23, h20⟩
    by_cases h2 : (2 : Fin 4) ∈ U
    · have h3 := h23.mp h2; have h0 := h20 h2
      by_cases h1 : (1 : Fin 4) ∈ U
      · right; right; right; right; right; ext x; fin_cases x <;> simp [h0, h1, h2, h3]
      · right; right; right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    · have h3 : (3 : Fin 4) ∉ U := fun h ↦ h2 (h23.mpr h)
      by_cases h0 : (0 : Fin 4) ∈ U
      · by_cases h1 : (1 : Fin 4) ∈ U
        · right; right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2, h3]
        · right; left; ext x; fin_cases x <;> simp [h0, h1, h2, h3]
      · by_cases h1 : (1 : Fin 4) ∈ U
        · right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2, h3]
        · left; ext x; fin_cases x <;> simp [h0, h1, h2, h3]

/-- The four-point topology on `Fin 4` whose open subsets are
`∅`, `{0}`, `{1}`, `{0, 1}`, `{0, 2, 3}`, and `Set.univ`. -/
@[expose, instance_reducible]
def fin4Example1Topology : TopologicalSpace (Fin 4) where
  IsOpen U := U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {0, 2, 3} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  isOpen_inter U V hU hV := by
    rw [fin4Example1_mem_iff] at hU hV ⊢
    exact ⟨⟨fun h ↦ ⟨hU.1.mp h.1, hV.1.mp h.2⟩, fun h ↦ ⟨hU.1.mpr h.1, hV.1.mpr h.2⟩⟩,
      fun h ↦ ⟨hU.2 h.1, hV.2 h.2⟩⟩
  isOpen_sUnion S hS := by
    rw [fin4Example1_mem_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨U, hUS, h2U⟩; exact ⟨U, hUS, (fin4Example1_mem_iff.mp (hS U hUS)).1.mp h2U⟩
    · rintro ⟨U, hUS, h3U⟩; exact ⟨U, hUS, (fin4Example1_mem_iff.mp (hS U hUS)).1.mpr h3U⟩
    · rintro ⟨U, hUS, h2U⟩; exact ⟨U, hUS, (fin4Example1_mem_iff.mp (hS U hUS)).2 h2U⟩

/-- Explicit equational unfolding of `IsOpen` for `fin4Example1Topology`. -/
lemma fin4Example1Topology_def (U : Set (Fin 4)) :
    fin4Example1Topology.IsOpen U =
      (U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {0, 2, 3} ∨ U = Set.univ) :=
  rfl

/-- Characterization of open sets in `fin4Example1Topology`. -/
@[simp]
lemma isOpen_fin4Example1Topology_iff {U : Set (Fin 4)} :
    @IsOpen (Fin 4) fin4Example1Topology U ↔
      U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {0, 2, 3} ∨ U = Set.univ :=
  Iff.rfl

private lemma isOpen_singleton_zero_fin4Example1 :
    IsOpen ({WithTopology.toTopology fin4Example1Topology 0} :
      Set (WithTopology (Fin 4) fin4Example1Topology)) := by
  rw [WithTopology.isOpen_iff, isOpen_fin4Example1Topology_iff]
  refine Or.inr (Or.inl ?_)
  ext x; simp

private lemma isOpen_singleton_one_fin4Example1 :
    IsOpen ({WithTopology.toTopology fin4Example1Topology 1} :
      Set (WithTopology (Fin 4) fin4Example1Topology)) := by
  rw [WithTopology.isOpen_iff, isOpen_fin4Example1Topology_iff]
  refine Or.inr (Or.inr (Or.inl ?_))
  ext x; simp

private lemma isOpen_zero_two_three_fin4Example1 :
    IsOpen ({WithTopology.toTopology fin4Example1Topology 0,
      WithTopology.toTopology fin4Example1Topology 2,
      WithTopology.toTopology fin4Example1Topology 3} :
      Set (WithTopology (Fin 4) fin4Example1Topology)) := by
  rw [WithTopology.isOpen_iff, isOpen_fin4Example1Topology_iff]
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
  ext x; simp

private lemma two_mem_of_isRegularOpen_of_zero_mem_fin4Example1
    {R : Set (WithTopology (Fin 4) fin4Example1Topology)}
    (hR : IsRegularOpen R) (h0R : WithTopology.toTopology fin4Example1Topology 0 ∈ R) :
    WithTopology.toTopology fin4Example1Topology 2 ∈ R := by
  let a0 := WithTopology.toTopology fin4Example1Topology 0
  let a1 := WithTopology.toTopology fin4Example1Topology 1
  let a2 := WithTopology.toTopology fin4Example1Topology 2
  let a3 := WithTopology.toTopology fin4Example1Topology 3
  have hcl_sub : {a0, a2, a3} ⊆ closure R := by
    have hR_open := hR.isOpen
    rw [WithTopology.isOpen_iff, isOpen_fin4Example1Topology_iff] at hR_open
    have h0pre : (0 : Fin 4) ∈ WithTopology.toTopology fin4Example1Topology ⁻¹' R := h0R
    rcases hR_open with h | h | h | h | h | h
    · rw [h] at h0pre; exact False.elim h0pre
    · rintro y hy
      rw [mem_closure_iff]
      intro U hU hyU
      rw [WithTopology.isOpen_iff, isOpen_fin4Example1Topology_iff] at hU
      have hypre : y.ofTopology ∈ WithTopology.toTopology fin4Example1Topology ⁻¹' U := by
        simpa using hyU
      rcases hy with rfl | rfl | rfl
      · exact ⟨a0, hyU, h0R⟩
      · have h2pre : (2 : Fin 4) ∈ WithTopology.toTopology fin4Example1Topology ⁻¹' U := hypre
        rcases hU with hU | hU | hU | hU | hU | hU <;> rw [hU] at h2pre <;> simp at h2pre
        all_goals exact ⟨a0, show (0 : Fin 4) ∈ WithTopology.toTopology _ ⁻¹' U by simp [hU], h0R⟩
      · have h3pre : (3 : Fin 4) ∈ WithTopology.toTopology fin4Example1Topology ⁻¹' U := hypre
        rcases hU with hU | hU | hU | hU | hU | hU <;> rw [hU] at h3pre <;> simp at h3pre
        all_goals exact ⟨a0, show (0 : Fin 4) ∈ WithTopology.toTopology _ ⁻¹' U by simp [hU], h0R⟩
    · rw [h] at h0pre; simp at h0pre
    · have h1R : a1 ∈ R := show (1 : Fin 4) ∈ WithTopology.toTopology _ ⁻¹' R by simp [h]
      have hcl_univ : closure R = Set.univ := by
        rw [eq_univ_iff_forall]
        intro y
        rw [mem_closure_iff]
        intro U hU hyU
        rw [WithTopology.isOpen_iff, isOpen_fin4Example1Topology_iff] at hU
        have hypre : y.ofTopology ∈ WithTopology.toTopology fin4Example1Topology ⁻¹' U := by
          simpa using hyU
        rcases hU with hU | hU | hU | hU | hU | hU
        · rw [hU] at hypre; exact False.elim hypre
        · exact ⟨a0, show (0 : Fin 4) ∈ WithTopology.toTopology _ ⁻¹' U by simp [hU], h0R⟩
        · exact ⟨a1, show (1 : Fin 4) ∈ WithTopology.toTopology _ ⁻¹' U by simp [hU], h1R⟩
        all_goals exact ⟨a0, show (0 : Fin 4) ∈ WithTopology.toTopology _ ⁻¹' U by simp [hU], h0R⟩
      rw [hcl_univ]; exact subset_univ _
    all_goals
      have hsub : {a0, a2, a3} ⊆ R := by
        rintro y (rfl | rfl | rfl)
        · exact h0R
        · change (2 : Fin 4) ∈ WithTopology.toTopology fin4Example1Topology ⁻¹' R; simp [h]
        · change (3 : Fin 4) ∈ WithTopology.toTopology fin4Example1Topology ⁻¹' R; simp [h]
      exact hsub.trans subset_closure
  have hint_sub : {a0, a2, a3} ⊆ interior (closure R) :=
    interior_maximal hcl_sub isOpen_zero_two_three_fin4Example1
  rw [hR.interior_closure] at hint_sub
  exact hint_sub (Or.inr (Or.inl rfl))

/-- On `WithTopology (Fin 4) fin4Example1Topology`, `{0}` is feebly locally closed. -/
theorem isFeeblyLocallyClosed_singleton_zero_fin4Example1 :
    IsFeeblyLocallyClosed ({WithTopology.toTopology fin4Example1Topology 0} :
      Set (WithTopology (Fin 4) fin4Example1Topology)) :=
  isFeeblyLocallyClosed_of_isLocallyClosed isOpen_singleton_zero_fin4Example1.isLocallyClosed

/-- On `WithTopology (Fin 4) fin4Example1Topology`, `{0}` is $e$-locally closed. -/
theorem isELocallyClosed_singleton_zero_fin4Example1 :
    IsELocallyClosed ({WithTopology.toTopology fin4Example1Topology 0} :
      Set (WithTopology (Fin 4) fin4Example1Topology)) :=
  isFeeblyLocallyClosed_singleton_zero_fin4Example1.isELocallyClosed

/-- On `WithTopology (Fin 4) fin4Example1Topology`, `{0}` is $\alpha$-locally closed. -/
theorem isAlphaLocallyClosed_singleton_zero_fin4Example1 :
    IsAlphaLocallyClosed ({WithTopology.toTopology fin4Example1Topology 0} :
      Set (WithTopology (Fin 4) fin4Example1Topology)) :=
  isAlphaLocallyClosed_of_isLocallyClosed isOpen_singleton_zero_fin4Example1.isLocallyClosed

/-- On `WithTopology (Fin 4) fin4Example1Topology`, `{0}` is not $a$-locally closed. -/
theorem not_isALocallyClosed_singleton_zero_fin4Example1 :
    ¬ IsALocallyClosed ({WithTopology.toTopology fin4Example1Topology 0} :
      Set (WithTopology (Fin 4) fin4Example1Topology)) := by
  rintro ⟨U, V, hU, hV, hUV⟩
  let a0 := WithTopology.toTopology fin4Example1Topology 0
  let a2 := WithTopology.toTopology fin4Example1Topology 2
  have h0UV : a0 ∈ U ∩ V := hUV ▸ rfl
  have h0cl : a0 ∈ closure (deltaInterior U) := interior_subset (isAOpen_iff.mp hU h0UV.1)
  obtain ⟨y, hy0, hydU⟩ :=
    mem_closure_iff.mp h0cl {a0} isOpen_singleton_zero_fin4Example1 rfl
  rw [mem_singleton_iff] at hy0
  subst hy0
  obtain ⟨R, hR, h0R, hRU⟩ := mem_deltaInterior_iff_exists_isRegularOpen.mp hydU
  have h2U : a2 ∈ U := hRU (two_mem_of_isRegularOpen_of_zero_mem_fin4Example1 hR h0R)
  have h2nV : a2 ∉ V := by
    intro h2V
    have h2UV : a2 ∈ ({a0} : Set (WithTopology (Fin 4) fin4Example1Topology)) :=
      hUV ▸ ⟨h2U, h2V⟩
    simp [a0, a2] at h2UV
  have h2cl : a2 ∈ closure (deltaInterior Vᶜ) :=
    interior_subset (isAOpen_iff.mp (isAClosed_iff.mp hV) h2nV)
  obtain ⟨z, hz023, hzdVc⟩ :=
    mem_closure_iff.mp h2cl _ isOpen_zero_two_three_fin4Example1 (Or.inr (Or.inl rfl))
  obtain ⟨R', hR', hzR', hR'Vc⟩ := mem_deltaInterior_iff_exists_isRegularOpen.mp hzdVc
  have h0R' : a0 ∈ R' := by
    have hR'open := hR'.isOpen
    rw [WithTopology.isOpen_iff, isOpen_fin4Example1Topology_iff] at hR'open
    have hzpre : z.ofTopology ∈ WithTopology.toTopology fin4Example1Topology ⁻¹' R' := by
      simpa using hzR'
    rcases hz023 with rfl | rfl | rfl
    · exact hzR'
    · have h2pre : (2 : Fin 4) ∈ WithTopology.toTopology fin4Example1Topology ⁻¹' R' := hzpre
      rcases hR'open with h | h | h | h | h | h <;> rw [h] at h2pre <;> simp at h2pre
      all_goals exact show (0 : Fin 4) ∈ WithTopology.toTopology _ ⁻¹' R' by simp [h]
    · have h3pre : (3 : Fin 4) ∈ WithTopology.toTopology fin4Example1Topology ⁻¹' R' := hzpre
      rcases hR'open with h | h | h | h | h | h <;> rw [h] at h3pre <;> simp at h3pre
      all_goals exact show (0 : Fin 4) ∈ WithTopology.toTopology _ ⁻¹' R' by simp [h]
  exact hR'Vc h0R' h0UV.2

/-- On `WithTopology (Fin 4) fin4Example1Topology`, `{1}` is $a$-closed. -/
theorem isAClosed_singleton_one_fin4Example1 :
    IsAClosed ({WithTopology.toTopology fin4Example1Topology 1} :
      Set (WithTopology (Fin 4) fin4Example1Topology)) := by
  let a0 := WithTopology.toTopology fin4Example1Topology 0
  let a1 := WithTopology.toTopology fin4Example1Topology 1
  let a2 := WithTopology.toTopology fin4Example1Topology 2
  let a3 := WithTopology.toTopology fin4Example1Topology 3
  have hcompl : ({a1} : Set (WithTopology (Fin 4) fin4Example1Topology))ᶜ = {a0, a2, a3} := by
    ext x
    obtain ⟨i, rfl⟩ := WithTopology.toTopology_surjective fin4Example1Topology x
    fin_cases i <;> simp [a0, a1, a2, a3]
  rw [isAClosed_iff, hcompl]
  have hclopen : IsClopen ({a0, a2, a3} : Set (WithTopology (Fin 4) fin4Example1Topology)) := by
    refine ⟨?_, isOpen_zero_two_three_fin4Example1⟩
    rw [← isOpen_compl_iff, ← hcompl, compl_compl]
    exact isOpen_singleton_one_fin4Example1
  have hreg : IsRegularOpen ({a0, a2, a3} : Set (WithTopology (Fin 4) fin4Example1Topology)) := by
    rw [isRegularOpen_iff, hclopen.isClosed.closure_eq, hclopen.isOpen.interior_eq]
  exact hreg.isDeltaOpen.isAOpen

/-- On `WithTopology (Fin 4) fin4Example1Topology`, `{1}` is $a$-closed and disjoint from `{0}`,
yet `{0}` is not $a$-locally closed. -/
theorem exists_isAClosed_disjoint_not_isALocallyClosed_fin4Example1 :
    IsAClosed ({WithTopology.toTopology fin4Example1Topology 1} :
      Set (WithTopology (Fin 4) fin4Example1Topology)) ∧
    Disjoint ({WithTopology.toTopology fin4Example1Topology 0} :
      Set (WithTopology (Fin 4) fin4Example1Topology))
      {WithTopology.toTopology fin4Example1Topology 1} ∧
    ¬ IsALocallyClosed ({WithTopology.toTopology fin4Example1Topology 0} :
      Set (WithTopology (Fin 4) fin4Example1Topology)) :=
  ⟨isAClosed_singleton_one_fin4Example1, by simp, not_isALocallyClosed_singleton_zero_fin4Example1⟩

private lemma fin4Example2_mem_iff {U : Set (Fin 4)} :
    (U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {0, 2} ∨
      U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = Set.univ) ↔
      (((2 : Fin 4) ∈ U → (0 : Fin 4) ∈ U) ∧
        ((3 : Fin 4) ∈ U → (0 : Fin 4) ∈ U ∧ (1 : Fin 4) ∈ U)) := by
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  · rintro ⟨h20, h301⟩
    by_cases h3 : (3 : Fin 4) ∈ U
    · have h0 := (h301 h3).1; have h1 := (h301 h3).2
      by_cases h2 : (2 : Fin 4) ∈ U
      · right; right; right; right; right; right; right
        ext x; fin_cases x <;> simp [h0, h1, h2, h3]
      · right; right; right; right; right; right; left
        ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    · by_cases h2 : (2 : Fin 4) ∈ U
      · have h0 := h20 h2
        by_cases h1 : (1 : Fin 4) ∈ U
        · right; right; right; right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2, h3]
        · right; right; right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2, h3]
      · by_cases h0 : (0 : Fin 4) ∈ U
        · by_cases h1 : (1 : Fin 4) ∈ U
          · right; right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2, h3]
          · right; left; ext x; fin_cases x <;> simp [h0, h1, h2, h3]
        · by_cases h1 : (1 : Fin 4) ∈ U
          · right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2, h3]
          · left; ext x; fin_cases x <;> simp [h0, h1, h2, h3]

/-- The four-point topology on `Fin 4` whose open subsets are `∅`, `{0}`, `{1}`, `{0, 1}`,
`{0, 2}`, `{0, 1, 2}`, `{0, 1, 3}`, and `Set.univ`. -/
@[expose, instance_reducible]
def fin4Example2Topology : TopologicalSpace (Fin 4) where
  IsOpen U := U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {0, 2} ∨
    U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  isOpen_inter U V hU hV := by
    rw [fin4Example2_mem_iff] at hU hV ⊢
    exact ⟨fun h ↦ ⟨hU.1 h.1, hV.1 h.2⟩,
      fun h ↦ ⟨⟨(hU.2 h.1).1, (hV.2 h.2).1⟩, ⟨(hU.2 h.1).2, (hV.2 h.2).2⟩⟩⟩
  isOpen_sUnion S hS := by
    rw [fin4Example2_mem_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨U, hUS, h2U⟩; exact ⟨U, hUS, (fin4Example2_mem_iff.mp (hS U hUS)).1 h2U⟩
    · rintro ⟨U, hUS, h3U⟩
      have h := (fin4Example2_mem_iff.mp (hS U hUS)).2 h3U
      exact ⟨⟨U, hUS, h.1⟩, ⟨U, hUS, h.2⟩⟩

/-- Explicit equational unfolding of `IsOpen` for `fin4Example2Topology`. -/
lemma fin4Example2Topology_def (U : Set (Fin 4)) :
    fin4Example2Topology.IsOpen U =
      (U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {0, 2} ∨
        U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = Set.univ) :=
  rfl

/-- Characterization of open sets in `fin4Example2Topology`. -/
@[simp]
lemma isOpen_fin4Example2Topology_iff {U : Set (Fin 4)} :
    @IsOpen (Fin 4) fin4Example2Topology U ↔
      U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {0, 2} ∨
        U = {0, 1, 2} ∨ U = {0, 1, 3} ∨ U = Set.univ :=
  Iff.rfl

private lemma isOpen_singleton_zero_fin4Example2 :
    IsOpen ({WithTopology.toTopology fin4Example2Topology 0} :
      Set (WithTopology (Fin 4) fin4Example2Topology)) := by
  rw [WithTopology.isOpen_iff, isOpen_fin4Example2Topology_iff]
  refine Or.inr (Or.inl ?_)
  ext x; simp

private lemma isOpen_zero_two_fin4Example2 :
    IsOpen ({WithTopology.toTopology fin4Example2Topology 0,
      WithTopology.toTopology fin4Example2Topology 2} :
      Set (WithTopology (Fin 4) fin4Example2Topology)) := by
  rw [WithTopology.isOpen_iff, isOpen_fin4Example2Topology_iff]
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
  ext x; simp

private lemma two_mem_of_isRegularOpen_of_zero_mem_fin4Example2
    {R : Set (WithTopology (Fin 4) fin4Example2Topology)}
    (hR : IsRegularOpen R) (h0R : WithTopology.toTopology fin4Example2Topology 0 ∈ R) :
    WithTopology.toTopology fin4Example2Topology 2 ∈ R := by
  by_contra h2nR
  let a0 := WithTopology.toTopology fin4Example2Topology 0
  let a1 := WithTopology.toTopology fin4Example2Topology 1
  let a2 := WithTopology.toTopology fin4Example2Topology 2
  by_cases h1R : a1 ∈ R
  · have hcl_univ : closure R = Set.univ := by
      rw [eq_univ_iff_forall]
      intro y
      rw [mem_closure_iff]
      intro U hU hyU
      rw [WithTopology.isOpen_iff, isOpen_fin4Example2Topology_iff] at hU
      have hypre : y.ofTopology ∈ WithTopology.toTopology fin4Example2Topology ⁻¹' U := by
        simpa using hyU
      rcases hU with hU | hU | hU | hU | hU | hU | hU | hU
      · rw [hU] at hypre; exact False.elim hypre
      · exact ⟨a0, show (0 : Fin 4) ∈ WithTopology.toTopology _ ⁻¹' U by simp [hU], h0R⟩
      · exact ⟨a1, show (1 : Fin 4) ∈ WithTopology.toTopology _ ⁻¹' U by simp [hU], h1R⟩
      all_goals exact ⟨a0, show (0 : Fin 4) ∈ WithTopology.toTopology _ ⁻¹' U by simp [hU], h0R⟩
    have hRuniv : R = Set.univ := by rw [← hR.interior_closure, hcl_univ, interior_univ]
    exact h2nR (hRuniv ▸ Set.mem_univ a2)
  · have h2cl : a2 ∈ closure R := by
      rw [mem_closure_iff]
      intro U hU h2U
      rw [WithTopology.isOpen_iff, isOpen_fin4Example2Topology_iff] at hU
      have h2pre : (2 : Fin 4) ∈ WithTopology.toTopology fin4Example2Topology ⁻¹' U := h2U
      rcases hU with hU | hU | hU | hU | hU | hU | hU | hU <;> rw [hU] at h2pre <;> simp at h2pre
      all_goals exact ⟨a0, show (0 : Fin 4) ∈ WithTopology.toTopology _ ⁻¹' U by simp [hU], h0R⟩
    have h02cl : {a0, a2} ⊆ closure R := by
      rintro y (rfl | rfl)
      · exact subset_closure h0R
      · exact h2cl
    have hint_sub : {a0, a2} ⊆ interior (closure R) :=
      interior_maximal h02cl isOpen_zero_two_fin4Example2
    rw [hR.interior_closure] at hint_sub
    exact h2nR (hint_sub (Or.inr rfl))

/-- On `WithTopology (Fin 4) fin4Example2Topology`, `{0}` is locally closed. -/
theorem isLocallyClosed_singleton_zero_fin4Example2 :
    IsLocallyClosed ({WithTopology.toTopology fin4Example2Topology 0} :
      Set (WithTopology (Fin 4) fin4Example2Topology)) :=
  isOpen_singleton_zero_fin4Example2.isLocallyClosed

/-- On `WithTopology (Fin 4) fin4Example2Topology`, `{0}` is not $a$-locally closed. -/
theorem not_isALocallyClosed_singleton_zero_fin4Example2 :
    ¬ IsALocallyClosed ({WithTopology.toTopology fin4Example2Topology 0} :
      Set (WithTopology (Fin 4) fin4Example2Topology)) := by
  rintro ⟨U, V, hU, hV, hUV⟩
  let a0 := WithTopology.toTopology fin4Example2Topology 0
  let a2 := WithTopology.toTopology fin4Example2Topology 2
  have h0UV : a0 ∈ U ∩ V := hUV ▸ rfl
  have h0cl : a0 ∈ closure (deltaInterior U) := interior_subset (isAOpen_iff.mp hU h0UV.1)
  obtain ⟨y, hy0, hydU⟩ :=
    mem_closure_iff.mp h0cl {a0} isOpen_singleton_zero_fin4Example2 rfl
  rw [mem_singleton_iff] at hy0
  subst hy0
  obtain ⟨R, hR, h0R, hRU⟩ := mem_deltaInterior_iff_exists_isRegularOpen.mp hydU
  have h2U : a2 ∈ U := hRU (two_mem_of_isRegularOpen_of_zero_mem_fin4Example2 hR h0R)
  have h2nV : a2 ∉ V := by
    intro h2V
    have h2UV : a2 ∈ ({a0} : Set (WithTopology (Fin 4) fin4Example2Topology)) :=
      hUV ▸ ⟨h2U, h2V⟩
    simp [a0, a2] at h2UV
  have h2cl : a2 ∈ closure (deltaInterior Vᶜ) :=
    interior_subset (isAOpen_iff.mp (isAClosed_iff.mp hV) h2nV)
  obtain ⟨z, hz02, hzdVc⟩ :=
    mem_closure_iff.mp h2cl _ isOpen_zero_two_fin4Example2 (Or.inr rfl)
  obtain ⟨R', hR', hzR', hR'Vc⟩ := mem_deltaInterior_iff_exists_isRegularOpen.mp hzdVc
  have h0R' : a0 ∈ R' := by
    have hR'open := hR'.isOpen
    rw [WithTopology.isOpen_iff, isOpen_fin4Example2Topology_iff] at hR'open
    have hzpre : z.ofTopology ∈ WithTopology.toTopology fin4Example2Topology ⁻¹' R' := by
      simpa using hzR'
    rcases hz02 with rfl | rfl
    · exact hzR'
    · have h2pre : (2 : Fin 4) ∈ WithTopology.toTopology fin4Example2Topology ⁻¹' R' := hzpre
      rcases hR'open with h | h | h | h | h | h | h | h <;> rw [h] at h2pre <;> simp at h2pre
      all_goals exact show (0 : Fin 4) ∈ WithTopology.toTopology _ ⁻¹' R' by simp [h]
  exact hR'Vc h0R' h0UV.2

private lemma fin4Example3_mem_iff {U : Set (Fin 4)} :
    (U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = Set.univ) ↔
      (((2 : Fin 4) ∈ U → (0 : Fin 4) ∈ U ∧ (1 : Fin 4) ∈ U ∧ (3 : Fin 4) ∈ U) ∧
        ((3 : Fin 4) ∈ U → (2 : Fin 4) ∈ U)) := by
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
  · rintro ⟨h2, h32⟩
    by_cases h2U : (2 : Fin 4) ∈ U
    · obtain ⟨h0U, h1U, h3U⟩ := h2 h2U
      right; right; right; right; ext x; fin_cases x <;> simp [h0U, h1U, h2U, h3U]
    · have h3U : (3 : Fin 4) ∉ U := fun h ↦ h2U (h32 h)
      by_cases h0U : (0 : Fin 4) ∈ U
      · by_cases h1U : (1 : Fin 4) ∈ U
        · right; right; right; left; ext x; fin_cases x <;> simp [h0U, h1U, h2U, h3U]
        · right; left; ext x; fin_cases x <;> simp [h0U, h1U, h2U, h3U]
      · by_cases h1U : (1 : Fin 4) ∈ U
        · right; right; left; ext x; fin_cases x <;> simp [h0U, h1U, h2U, h3U]
        · left; ext x; fin_cases x <;> simp [h0U, h1U, h2U, h3U]

/-- The four-point topology on `Fin 4` whose open subsets are
`∅`, `{0}`, `{1}`, `{0, 1}`, and `Set.univ`. -/
@[expose, instance_reducible]
def fin4Example3Topology : TopologicalSpace (Fin 4) where
  IsOpen U := U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  isOpen_inter U V hU hV := by
    rw [fin4Example3_mem_iff] at hU hV ⊢
    exact ⟨fun h ↦ ⟨⟨(hU.1 h.1).1, (hV.1 h.2).1⟩, ⟨(hU.1 h.1).2.1, (hV.1 h.2).2.1⟩,
        ⟨(hU.1 h.1).2.2, (hV.1 h.2).2.2⟩⟩,
      fun h ↦ ⟨hU.2 h.1, hV.2 h.2⟩⟩
  isOpen_sUnion S hS := by
    rw [fin4Example3_mem_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨U, hUS, h2U⟩
      have h := (fin4Example3_mem_iff.mp (hS U hUS)).1 h2U
      exact ⟨⟨U, hUS, h.1⟩, ⟨U, hUS, h.2.1⟩, ⟨U, hUS, h.2.2⟩⟩
    · rintro ⟨U, hUS, h3U⟩
      exact ⟨U, hUS, (fin4Example3_mem_iff.mp (hS U hUS)).2 h3U⟩

/-- Explicit equational unfolding of `IsOpen` for `fin4Example3Topology`. -/
lemma fin4Example3Topology_def (U : Set (Fin 4)) :
    fin4Example3Topology.IsOpen U =
      (U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = Set.univ) :=
  rfl

/-- Characterization of open sets in `fin4Example3Topology`. -/
@[simp]
lemma isOpen_fin4Example3Topology_iff {U : Set (Fin 4)} :
    @IsOpen (Fin 4) fin4Example3Topology U ↔
      U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = Set.univ :=
  Iff.rfl

private lemma isOpen_singleton_zero_fin4Example3 :
    IsOpen ({WithTopology.toTopology fin4Example3Topology 0} :
      Set (WithTopology (Fin 4) fin4Example3Topology)) := by
  rw [WithTopology.isOpen_iff, isOpen_fin4Example3Topology_iff]
  refine Or.inr (Or.inl ?_)
  ext x; simp

private lemma isOpen_singleton_one_fin4Example3 :
    IsOpen ({WithTopology.toTopology fin4Example3Topology 1} :
      Set (WithTopology (Fin 4) fin4Example3Topology)) := by
  rw [WithTopology.isOpen_iff, isOpen_fin4Example3Topology_iff]
  refine Or.inr (Or.inr (Or.inl ?_))
  ext x; simp

private lemma isRegularOpen_singleton_zero_fin4Example3 :
    IsRegularOpen ({WithTopology.toTopology fin4Example3Topology 0} :
      Set (WithTopology (Fin 4) fin4Example3Topology)) := by
  let a0 := WithTopology.toTopology fin4Example3Topology 0
  let a1 := WithTopology.toTopology fin4Example3Topology 1
  rw [isRegularOpen_iff]
  refine Subset.antisymm (fun x hx ↦ ?_) isOpen_singleton_zero_fin4Example3.subset_interior_closure
  have hcl_sub : closure ({a0} : Set (WithTopology (Fin 4) fin4Example3Topology)) ⊆ {a1}ᶜ :=
    closure_minimal (by simp [a0, a1]) isOpen_singleton_one_fin4Example3.isClosed_compl
  have hx' : x ∈ interior ({a1}ᶜ : Set (WithTopology (Fin 4) fin4Example3Topology)) :=
    interior_mono hcl_sub hx
  have hopen := isOpen_interior (s := ({a1}ᶜ : Set (WithTopology (Fin 4) fin4Example3Topology)))
  rw [WithTopology.isOpen_iff, isOpen_fin4Example3Topology_iff] at hopen
  have hxpre : x.ofTopology ∈ WithTopology.toTopology fin4Example3Topology ⁻¹'
      interior ({a1}ᶜ : Set (WithTopology (Fin 4) fin4Example3Topology)) := by
    simpa using hx'
  have h1n : (1 : Fin 4) ∉ WithTopology.toTopology fin4Example3Topology ⁻¹'
      interior ({a1}ᶜ : Set (WithTopology (Fin 4) fin4Example3Topology)) := fun h1 ↦
    interior_subset h1 (rfl : a1 ∈ {a1})
  rcases hopen with h | h | h | h | h <;> rw [h] at hxpre h1n
  · exact False.elim hxpre
  · rw [mem_singleton_iff] at hxpre
    simpa [a0] using congrArg (WithTopology.toTopology fin4Example3Topology) hxpre
  · exact False.elim (h1n rfl)
  · exact False.elim (h1n (Or.inr rfl))
  · exact False.elim (h1n trivial)

private lemma isRegularOpen_singleton_one_fin4Example3 :
    IsRegularOpen ({WithTopology.toTopology fin4Example3Topology 1} :
      Set (WithTopology (Fin 4) fin4Example3Topology)) := by
  let a0 := WithTopology.toTopology fin4Example3Topology 0
  let a1 := WithTopology.toTopology fin4Example3Topology 1
  rw [isRegularOpen_iff]
  refine Subset.antisymm (fun x hx ↦ ?_) isOpen_singleton_one_fin4Example3.subset_interior_closure
  have hcl_sub : closure ({a1} : Set (WithTopology (Fin 4) fin4Example3Topology)) ⊆ {a0}ᶜ :=
    closure_minimal (by simp [a0, a1]) isOpen_singleton_zero_fin4Example3.isClosed_compl
  have hx' : x ∈ interior ({a0}ᶜ : Set (WithTopology (Fin 4) fin4Example3Topology)) :=
    interior_mono hcl_sub hx
  have hopen := isOpen_interior (s := ({a0}ᶜ : Set (WithTopology (Fin 4) fin4Example3Topology)))
  rw [WithTopology.isOpen_iff, isOpen_fin4Example3Topology_iff] at hopen
  have hxpre : x.ofTopology ∈ WithTopology.toTopology fin4Example3Topology ⁻¹'
      interior ({a0}ᶜ : Set (WithTopology (Fin 4) fin4Example3Topology)) := by
    simpa using hx'
  have h0n : (0 : Fin 4) ∉ WithTopology.toTopology fin4Example3Topology ⁻¹'
      interior ({a0}ᶜ : Set (WithTopology (Fin 4) fin4Example3Topology)) := fun h0 ↦
    interior_subset h0 (rfl : a0 ∈ {a0})
  rcases hopen with h | h | h | h | h <;> rw [h] at hxpre h0n
  · exact False.elim hxpre
  · exact False.elim (h0n rfl)
  · rw [mem_singleton_iff] at hxpre
    simpa [a1] using congrArg (WithTopology.toTopology fin4Example3Topology) hxpre
  · exact False.elim (h0n (Or.inl rfl))
  · exact False.elim (h0n trivial)

/-- On `WithTopology (Fin 4) fin4Example3Topology`, `{2}` is $a$-locally closed. -/
theorem isALocallyClosed_singleton_two_fin4Example3 :
    IsALocallyClosed ({WithTopology.toTopology fin4Example3Topology 2} :
      Set (WithTopology (Fin 4) fin4Example3Topology)) := by
  let a0 := WithTopology.toTopology fin4Example3Topology 0
  let a1 := WithTopology.toTopology fin4Example3Topology 1
  let a2 := WithTopology.toTopology fin4Example3Topology 2
  have hdelta : IsDeltaOpen ({a0, a1} : Set (WithTopology (Fin 4) fin4Example3Topology)) := by
    rw [insert_eq]
    exact isRegularOpen_singleton_zero_fin4Example3.isDeltaOpen.union
      isRegularOpen_singleton_one_fin4Example3.isDeltaOpen
  have hcl : closure ({a0, a1} : Set (WithTopology (Fin 4) fin4Example3Topology)) = Set.univ := by
    rw [eq_univ_iff_forall]
    intro y
    rw [mem_closure_iff]
    intro U hU hyU
    rw [WithTopology.isOpen_iff, isOpen_fin4Example3Topology_iff] at hU
    have hypre : y.ofTopology ∈ WithTopology.toTopology fin4Example3Topology ⁻¹' U := by
      simpa using hyU
    rcases hU with hU | hU | hU | hU | hU
    · rw [hU] at hypre; exact False.elim hypre
    · exact ⟨a0, show (0 : Fin 4) ∈ WithTopology.toTopology _ ⁻¹' U by simp [hU], Or.inl rfl⟩
    · exact ⟨a1, show (1 : Fin 4) ∈ WithTopology.toTopology _ ⁻¹' U by simp [hU], Or.inr rfl⟩
    all_goals
      exact ⟨a0, show (0 : Fin 4) ∈ WithTopology.toTopology _ ⁻¹' U by simp [hU], Or.inl rfl⟩
  have hsub : ({a0, a1} : Set (WithTopology (Fin 4) fin4Example3Topology)) ⊆ {a2}ᶜ := by
    rintro y (rfl | rfl) <;> simp [a0, a1, a2]
  have hclosed2 : IsAClosed ({a2} : Set (WithTopology (Fin 4) fin4Example3Topology)) := by
    rw [isAClosed_iff, isAOpen_iff]
    have h1 : Set.univ ⊆ interior (closure (deltaInterior ({a2}ᶜ :
        Set (WithTopology (Fin 4) fin4Example3Topology)))) := by
      calc Set.univ = interior (closure ({a0, a1} :
            Set (WithTopology (Fin 4) fin4Example3Topology))) := by
            rw [hcl, interior_univ]
        _ ⊆ interior (closure (deltaInterior ({a2}ᶜ :
            Set (WithTopology (Fin 4) fin4Example3Topology)))) :=
            interior_mono (closure_mono (deltaInterior_maximal hsub hdelta))
    exact (subset_univ _).trans h1
  exact isALocallyClosed_of_isAClosed hclosed2

/-- On `WithTopology (Fin 4) fin4Example3Topology`, `{2}` is not locally closed. -/
theorem not_isLocallyClosed_singleton_two_fin4Example3 :
    ¬ IsLocallyClosed ({WithTopology.toTopology fin4Example3Topology 2} :
      Set (WithTopology (Fin 4) fin4Example3Topology)) := by
  rintro ⟨U, V, hU, hV, hUV⟩
  let a2 := WithTopology.toTopology fin4Example3Topology 2
  have h2UV : a2 ∈ U ∩ V := hUV ▸ rfl
  have hU_univ : U = Set.univ := by
    have hU' := hU
    rw [WithTopology.isOpen_iff, isOpen_fin4Example3Topology_iff] at hU'
    have h2pre : (2 : Fin 4) ∈ WithTopology.toTopology fin4Example3Topology ⁻¹' U := h2UV.1
    rcases hU' with h | h | h | h | h <;> rw [h] at h2pre <;> simp at h2pre
    ext x
    simp only [mem_univ, iff_true]
    change x.ofTopology ∈ WithTopology.toTopology fin4Example3Topology ⁻¹' U
    rw [h]; trivial
  have hV_eq : V = {a2} := by rw [hUV, hU_univ, Set.univ_inter]
  have hVc_open : IsOpen (Vᶜ : Set (WithTopology (Fin 4) fin4Example3Topology)) := hV.isOpen_compl
  rw [hV_eq, WithTopology.isOpen_iff, isOpen_fin4Example3Topology_iff] at hVc_open
  have h3pre : (3 : Fin 4) ∈ WithTopology.toTopology fin4Example3Topology ⁻¹' ({a2}ᶜ) := by
    simp [a2]
  rcases hVc_open with h | h | h | h | h <;> rw [h] at h3pre <;> simp at h3pre
  have h2pre : (2 : Fin 4) ∈ WithTopology.toTopology fin4Example3Topology ⁻¹' ({a2}ᶜ) := by
    rw [h]; trivial
  simp [a2] at h2pre

private lemma fin4ASpace_mem_iff {U : Set (Fin 4)} :
    (U = ∅ ∨ U = {0} ∨ U = {1, 2, 3} ∨ U = Set.univ) ↔
      (((1 : Fin 4) ∈ U ↔ (2 : Fin 4) ∈ U) ∧ ((2 : Fin 4) ∈ U ↔ (3 : Fin 4) ∈ U)) := by
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;> simp
  · rintro ⟨h12, h23⟩
    by_cases h1 : (1 : Fin 4) ∈ U
    · have h2 := h12.mp h1; have h3 := h23.mp h2
      by_cases h0 : (0 : Fin 4) ∈ U
      · right; right; right; ext x; fin_cases x <;> simp [h0, h1, h2, h3]
      · right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    · have h2 : (2 : Fin 4) ∉ U := fun h ↦ h1 (h12.mpr h)
      have h3 : (3 : Fin 4) ∉ U := fun h ↦ h2 (h23.mpr h)
      by_cases h0 : (0 : Fin 4) ∈ U
      · right; left; ext x; fin_cases x <;> simp [h0, h1, h2, h3]
      · left; ext x; fin_cases x <;> simp [h0, h1, h2, h3]

/-- The four-point topology on `Fin 4` whose open subsets are
`∅`, `{0}`, `{1, 2, 3}`, and `Set.univ`. -/
@[expose, instance_reducible]
def fin4ASpaceTopology : TopologicalSpace (Fin 4) where
  IsOpen U := U = ∅ ∨ U = {0} ∨ U = {1, 2, 3} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr (Or.inr rfl))
  isOpen_inter U V hU hV := by
    rw [fin4ASpace_mem_iff] at hU hV ⊢
    exact ⟨⟨fun h ↦ ⟨hU.1.mp h.1, hV.1.mp h.2⟩, fun h ↦ ⟨hU.1.mpr h.1, hV.1.mpr h.2⟩⟩,
      ⟨fun h ↦ ⟨hU.2.mp h.1, hV.2.mp h.2⟩, fun h ↦ ⟨hU.2.mpr h.1, hV.2.mpr h.2⟩⟩⟩
  isOpen_sUnion S hS := by
    rw [fin4ASpace_mem_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨U, hUS, h1U⟩; exact ⟨U, hUS, (fin4ASpace_mem_iff.mp (hS U hUS)).1.mp h1U⟩
    · rintro ⟨U, hUS, h2U⟩; exact ⟨U, hUS, (fin4ASpace_mem_iff.mp (hS U hUS)).1.mpr h2U⟩
    · rintro ⟨U, hUS, h2U⟩; exact ⟨U, hUS, (fin4ASpace_mem_iff.mp (hS U hUS)).2.mp h2U⟩
    · rintro ⟨U, hUS, h3U⟩; exact ⟨U, hUS, (fin4ASpace_mem_iff.mp (hS U hUS)).2.mpr h3U⟩

/-- Explicit equational unfolding of `IsOpen` for `fin4ASpaceTopology`. -/
lemma fin4ASpaceTopology_def (U : Set (Fin 4)) :
    fin4ASpaceTopology.IsOpen U = (U = ∅ ∨ U = {0} ∨ U = {1, 2, 3} ∨ U = Set.univ) :=
  rfl

/-- Characterization of open sets in `fin4ASpaceTopology`. -/
@[simp]
lemma isOpen_fin4ASpaceTopology_iff {U : Set (Fin 4)} :
    @IsOpen (Fin 4) fin4ASpaceTopology U ↔ U = ∅ ∨ U = {0} ∨ U = {1, 2, 3} ∨ U = Set.univ :=
  Iff.rfl

private lemma isClopen_of_isOpen_fin4ASpace
    {U : Set (WithTopology (Fin 4) fin4ASpaceTopology)} (hU : IsOpen U) : IsClopen U := by
  refine ⟨?_, hU⟩
  rw [← isOpen_compl_iff]
  have hU' := hU
  rw [WithTopology.isOpen_iff, isOpen_fin4ASpaceTopology_iff] at hU' ⊢
  rcases hU' with h | h | h | h
  · right; right; right; ext i; simp [h]
  · right; right; left
    ext i
    simp only [mem_preimage, mem_compl_iff]
    have hi : i ∈ WithTopology.toTopology fin4ASpaceTopology ⁻¹' U ↔ i = 0 := by rw [h]; rfl
    rw [← mem_preimage, hi]; fin_cases i <;> simp
  · right; left
    ext i
    simp only [mem_preimage, mem_compl_iff]
    have hi : i ∈ WithTopology.toTopology fin4ASpaceTopology ⁻¹' U ↔
        i ∈ ({1, 2, 3} : Set (Fin 4)) := by
      rw [h]
    rw [← mem_preimage, hi]; fin_cases i <;> simp
  · left; ext i; simp [h]

/-- The four-point space `WithTopology (Fin 4) fin4ASpaceTopology` is an $a$-space
($\tau = \tau^a$). -/
theorem isASpace_fin4ASpace :
    IsASpace (WithTopology (Fin 4) fin4ASpaceTopology) := by
  intro U
  constructor
  · intro hU
    have hclopen := isClopen_of_isOpen_fin4ASpace (isOpen_deltaInterior (A := U))
    have hreg : interior (closure (deltaInterior U)) = deltaInterior U := by
      rw [hclopen.isClosed.closure_eq, hclopen.isOpen.interior_eq]
    have hsub : U ⊆ deltaInterior U := hreg ▸ isAOpen_iff.mp hU
    rw [Subset.antisymm hsub deltaInterior_subset]
    exact isOpen_deltaInterior
  · intro hU
    have hclopen := isClopen_of_isOpen_fin4ASpace hU
    have hreg : IsRegularOpen U := by
      rw [isRegularOpen_iff, hclopen.isClosed.closure_eq, hclopen.isOpen.interior_eq]
    exact hreg.isDeltaOpen.isAOpen

end FiniteExamples

end Papers.arxiv_2408_03169
