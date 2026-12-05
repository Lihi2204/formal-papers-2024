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

public import Papers.arxiv_2404_00683.Defs

import Mathlib.Tactic.Tauto

/-!
# Laminar witness families for pliable set families

This module formalizes Lemma `l:witness` (`main.tex:381-384`) of Zeev Nutov,
*"Improved approximation ratio for covering pliable set families"* (`arXiv:2404.00683`),
originally due to Bansal, Cheriyan, Grout, and Ibrahimpur (ICALP 2023): every inclusion-minimal
edge cover `I` of a pliable set family `F` admits a laminar witness family `L ⊆ F`.

## Implementation notes

The proof builds a laminar witness family incrementally over subsets $I_0 \subseteq I$, adding
one witness set $B$ at a time and reducing the number of sets in the current laminar family
$\mathcal{L}_0$ that overlap $B$. When uncrossing $B$ (witnessing edge $f = u_f v_f$) against
$\mathcal{L}_0$, we first uncross against an inclusion-minimal overlapping set avoiding
$\{u_f, v_f\}$ (where replacing $A \in \mathcal{L}_0$ shrinks $A$ to $A \cap B$ or
$A \setminus B$, preserving laminarity), and once all remaining overlapping sets contain
$\{u_f, v_f\}$ we uncross against the inclusion-maximal one (where replacing $A$ by $A \cup B$
or $B \setminus A$ again preserves laminarity).

## Main definitions

* `Papers.arxiv_2404_00683.Overlaps`: two finite sets overlap iff they are neither nested nor
  disjoint.

## Main results

* `Papers.arxiv_2404_00683.IsPliable.exists_laminar_witnessFamily`: Lemma `l:witness`
  (`main.tex:381-384`).
-/

public section

namespace Papers.arxiv_2404_00683

open Finset

section OverlapBasics

variable {V : Type*} [DecidableEq V]

/-- Two finite sets overlap if they are neither nested nor disjoint (`main.tex:407-408`). -/
def Overlaps (A B : Finset V) : Prop :=
  ¬Finset.NestedOrDisjoint A B

/-- Two sets overlap iff `A ∩ B`, `A \ B`, and `B \ A` are all nonempty. -/
theorem overlaps_iff {A B : Finset V} :
    Overlaps A B ↔ (A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty := by
  simp only [Overlaps, Finset.nestedOrDisjoint_def, Finset.Nonempty, mem_inter, mem_sdiff,
    subset_iff, disjoint_left]
  push Not
  tauto

omit [DecidableEq V] in
/-- Overlapping is symmetric. -/
theorem overlaps_comm {A B : Finset V} : Overlaps A B ↔ Overlaps B A := by
  simp [Overlaps, Finset.nestedOrDisjoint_comm]

omit [DecidableEq V] in
/-- A set does not overlap itself. -/
theorem not_overlaps_self (A : Finset V) : ¬Overlaps A A := by
  simp [Overlaps, Finset.NestedOrDisjoint.of_subset Subset.rfl]

/-- `A ∩ B` does not overlap `B`. -/
private theorem not_overlaps_inter_right (A B : Finset V) : ¬Overlaps (A ∩ B) B := by
  simp [Overlaps, Finset.NestedOrDisjoint.of_subset inter_subset_right]

/-- `A ∪ B` does not overlap `B`. -/
private theorem not_overlaps_union_right (A B : Finset V) : ¬Overlaps (A ∪ B) B := by
  simp [Overlaps, Finset.NestedOrDisjoint.of_superset subset_union_right]

/-- `A \ B` does not overlap `B`. -/
private theorem not_overlaps_sdiff_right (A B : Finset V) : ¬Overlaps (A \ B) B := by
  simp [Overlaps, Finset.NestedOrDisjoint.of_disjoint sdiff_disjoint]

/-- `B \ A` does not overlap `B`. -/
private theorem not_overlaps_sdiff_left_self (A B : Finset V) : ¬Overlaps (B \ A) B := by
  simp [Overlaps, Finset.NestedOrDisjoint.of_subset sdiff_subset]

/-- If `A` and `B` overlap and `S` overlaps neither `A` nor `B`, then `A ∩ B` does not
overlap `S`. -/
private theorem not_overlaps_inter_of_not_overlaps {A B S : Finset V}
    (hAS : ¬Overlaps A S) (hBS : ¬Overlaps B S) : ¬Overlaps (A ∩ B) S := by
  simp only [Overlaps, not_not] at hAS hBS ⊢
  exact hAS.inter hBS

/-- If `A` and `B` overlap and `S` overlaps neither `A` nor `B`, then `A ∪ B` does not
overlap `S`. -/
private theorem not_overlaps_union_of_not_overlaps {A B S : Finset V}
    (hAB : Overlaps A B) (hAS : ¬Overlaps A S) (hBS : ¬Overlaps B S) :
    ¬Overlaps (A ∪ B) S := by
  simp only [Overlaps, not_not] at hAS hBS ⊢
  exact hAS.union (overlaps_iff.mp hAB).1 hBS

/-- If `A` and `B` overlap and `S` overlaps neither `A` nor `B`, then `A \ B` does not
overlap `S`. -/
private theorem not_overlaps_sdiff_of_not_overlaps {A B S : Finset V}
    (hAB : Overlaps A B) (hAS : ¬Overlaps A S) (hBS : ¬Overlaps B S) :
    ¬Overlaps (A \ B) S := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ := overlaps_iff.mp hAB
  simp only [mem_inter, mem_sdiff] at hx hy hz
  simp only [Overlaps, not_not, Finset.nestedOrDisjoint_def, subset_iff, disjoint_left,
    mem_sdiff] at hAS hBS ⊢
  grind

/-- Combined set-theoretic uncrossing: if `A` and `B` overlap and `S` overlaps neither `A` nor `B`,
then none of `A ∩ B`, `A ∪ B`, `A \ B`, `B \ A` overlaps `S`. -/
private theorem not_overlaps_of_mem_four {A B S X : Finset V} (hAB : Overlaps A B)
    (hAS : ¬Overlaps A S) (hBS : ¬Overlaps B S)
    (hX : X = A ∩ B ∨ X = A ∪ B ∨ X = A \ B ∨ X = B \ A) : ¬Overlaps X S := by
  rcases hX with rfl | rfl | rfl | rfl
  · exact not_overlaps_inter_of_not_overlaps hAS hBS
  · exact not_overlaps_union_of_not_overlaps hAB hAS hBS
  · exact not_overlaps_sdiff_of_not_overlaps hAB hAS hBS
  · exact not_overlaps_sdiff_of_not_overlaps (overlaps_comm.mp hAB) hBS hAS

/-- None of `A ∩ B`, `A ∪ B`, `A \ B`, `B \ A` overlaps `B`. -/
private theorem not_overlaps_right_of_mem_four {A B X : Finset V}
    (hX : X = A ∩ B ∨ X = A ∪ B ∨ X = A \ B ∨ X = B \ A) : ¬Overlaps X B := by
  rcases hX with rfl | rfl | rfl | rfl
  · exact not_overlaps_inter_right A B
  · exact not_overlaps_union_right A B
  · exact not_overlaps_sdiff_right A B
  · exact not_overlaps_sdiff_left_self A B

end OverlapBasics

section WitnessUncrossing

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- No edge in `I` other than `e` and `f` covers any of the four Boolean combinations of witness
sets for `e` and `f`. -/
private theorem mem_cutEdges_four_eq_or {ends : E → Sym2 V} {I : Finset E} {e f g : E}
    {A B X : Finset V} (he : IsWitnessSet ends I e A) (hf : IsWitnessSet ends I f B)
    (hX : X = A ∩ B ∨ X = A ∪ B ∨ X = A \ B ∨ X = B \ A) (hg : g ∈ cutEdges ends I X) :
    g = e ∨ g = f := by
  rw [mem_cutEdges] at hg
  have hAB : g ∈ Cslib.Multigraph.edgeCut ends A ∨ g ∈ Cslib.Multigraph.edgeCut ends B := by
    rcases hX with rfl | rfl | rfl | rfl
    · exact mem_edgeCut_or_of_inter hg.2
    · exact mem_edgeCut_or_of_union hg.2
    · exact mem_edgeCut_or_of_sdiff hg.2
    · exact (mem_edgeCut_or_of_sdiff hg.2).symm
  rcases hAB with hA | hB
  · exact Or.inl (he.eq_of_mem_cutEdges (mem_cutEdges.mpr ⟨hg.1, hA⟩))
  · exact Or.inr (hf.eq_of_mem_cutEdges (mem_cutEdges.mpr ⟨hg.1, hB⟩))

/-- Helper: if `e` and `f` are witness edges for `A` and `B`, and `X` is one of the four
Boolean combinations, then `cutEdges ends I X = {e}` whenever `e` covers `X` and `f` does not. -/
private theorem isWitnessSet_of_four_left {ends : E → Sym2 V} {I : Finset E} {e f : E}
    {A B X : Finset V} (he : IsWitnessSet ends I e A) (hf : IsWitnessSet ends I f B)
    (hX : X = A ∩ B ∨ X = A ∪ B ∨ X = A \ B ∨ X = B \ A)
    (heX : e ∈ Cslib.Multigraph.edgeCut ends X) (hfX : f ∉ Cslib.Multigraph.edgeCut ends X) :
    IsWitnessSet ends I e X := by
  have heI : e ∈ I := (mem_cutEdges.mp he.mem_cutEdges).1
  rw [isWitnessSet_iff]
  ext g
  simp only [mem_singleton]
  constructor
  · intro hg
    rcases mem_cutEdges_four_eq_or he hf hX hg with rfl | rfl
    · rfl
    · exact absurd (mem_cutEdges.mp hg).2 hfX
  · rintro rfl
    exact mem_cutEdges.mpr ⟨heI, heX⟩

/-- Helper: if neither `e` nor `f` covers a Boolean combination `X` of witness sets `A, B`,
then `X ∉ F` whenever `I` covers `F`. -/
private theorem notMem_of_four_uncovered {ends : E → Sym2 V} {F : Finset (Finset V)}
    {I : Finset E} {e f : E} {A B X : Finset V} (hcov : IsCover ends F I)
    (he : IsWitnessSet ends I e A) (hf : IsWitnessSet ends I f B)
    (hX : X = A ∩ B ∨ X = A ∪ B ∨ X = A \ B ∨ X = B \ A)
    (heX : e ∉ Cslib.Multigraph.edgeCut ends X) (hfX : f ∉ Cslib.Multigraph.edgeCut ends X) :
    X ∉ F := by
  intro hXF
  obtain ⟨g, hg⟩ := one_le_cutDeg_iff.mp (hcov.one_le_cutDeg hXF)
  rcases mem_cutEdges_four_eq_or he hf hX hg with rfl | rfl
  · exact heX (mem_cutEdges.mp hg).2
  · exact hfX (mem_cutEdges.mp hg).2

/-- Uncrossing two witness sets `A` (for `e`) and `B` (for `f ≠ e`) when both endpoints of `f`
lie outside `A` (Cases (a) and (d) of `main.tex:386-400`): either `f` gets a witness among the
four Boolean combinations, or `e` gets a witness strictly contained in `A` (`A ∩ B` or `A \ B`). -/
private theorem uncross_witness_out {ends : E → Sym2 V} {F : Finset (Finset V)} {I : Finset E}
    {e f : E} {A B : Finset V} {uf vf : V} (hcov : IsCover ends F I) (hF : IsPliable F)
    (hA : A ∈ F) (hB : B ∈ F) (he : IsWitnessSet ends I e A) (hf : IsWitnessSet ends I f B)
    (hne : e ≠ f) (huf : uf ∈ B) (hvf : vf ∉ B) (hef : ends f = s(uf, vf))
    (hufA : uf ∉ A) (hvfA : vf ∉ A) :
    (∃ B', (B' = A ∩ B ∨ B' = A ∪ B ∨ B' = A \ B ∨ B' = B \ A) ∧
      B' ∈ F ∧ IsWitnessSet ends I f B') ∨
    (∃ A', (A' = A ∩ B ∨ A' = A \ B) ∧ A' ∈ F ∧ IsWitnessSet ends I e A') := by
  obtain ⟨heI, ue, hueA, ve, hveA, hee⟩ := mem_cutEdges_iff_exists.mp he.mem_cutEdges
  have heNotB : e ∉ Cslib.Multigraph.edgeCut ends B := by
    intro h
    exact hne (hf.eq_of_mem_cutEdges (mem_cutEdges.mpr ⟨heI, h⟩))
  rw [mem_edgeCut_of_ends_eq hee] at heNotB
  have hf_inter : f ∉ Cslib.Multigraph.edgeCut ends (A ∩ B) := by
    rw [mem_edgeCut_of_ends_eq hef]; simp [hufA, hvfA]
  have hf_union : f ∈ Cslib.Multigraph.edgeCut ends (A ∪ B) := by
    rw [mem_edgeCut_of_ends_eq hef]; simp [huf, hvf, hvfA]
  have hf_ab : f ∉ Cslib.Multigraph.edgeCut ends (A \ B) := by
    rw [mem_edgeCut_of_ends_eq hef]; simp [hufA, hvfA]
  have hf_ba : f ∈ Cslib.Multigraph.edgeCut ends (B \ A) := by
    rw [mem_edgeCut_of_ends_eq hef]; simp [huf, hvf, hufA]
  by_cases hueB : ue ∈ B
  · -- Case (a): both endpoints of `e` lie in `B`
    have hveB : ve ∈ B := by tauto
    have he_inter : e ∈ Cslib.Multigraph.edgeCut ends (A ∩ B) := by
      rw [mem_edgeCut_of_ends_eq hee]; simp [hueA, hueB, hveA]
    have he_union : e ∉ Cslib.Multigraph.edgeCut ends (A ∪ B) := by
      rw [mem_edgeCut_of_ends_eq hee]; simp [hueB, hveB]
    have he_ab : e ∉ Cslib.Multigraph.edgeCut ends (A \ B) := by
      rw [mem_edgeCut_of_ends_eq hee]; simp [hueB, hveB]
    have hnot_ab : A \ B ∉ F :=
      notMem_of_four_uncovered hcov he hf (Or.inr (Or.inr (Or.inl rfl))) he_ab hf_ab
    have h_or : A ∩ B ∈ F ∨ A ∪ B ∈ F := by
      rcases hF.apply hA hB with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr h
      · exact absurd h hnot_ab
    rcases h_or with h_in | h_un
    · exact Or.inr ⟨A ∩ B, Or.inl rfl, h_in,
        isWitnessSet_of_four_left he hf (Or.inl rfl) he_inter hf_inter⟩
    · exact Or.inl ⟨A ∪ B, Or.inr (Or.inl rfl), h_un,
        isWitnessSet_of_four_left hf he (by rw [union_comm]; exact Or.inr (Or.inl rfl))
          hf_union he_union⟩
  · -- Case (d): both endpoints of `e` lie outside `B`
    have hveB : ve ∉ B := by tauto
    have he_inter : e ∉ Cslib.Multigraph.edgeCut ends (A ∩ B) := by
      rw [mem_edgeCut_of_ends_eq hee]; simp [hueB, hveB]
    have he_ab : e ∈ Cslib.Multigraph.edgeCut ends (A \ B) := by
      rw [mem_edgeCut_of_ends_eq hee]; simp [hueA, hueB, hveA]
    have he_ba : e ∉ Cslib.Multigraph.edgeCut ends (B \ A) := by
      rw [mem_edgeCut_of_ends_eq hee]; simp [hueB, hveB]
    have hnot_inter : A ∩ B ∉ F :=
      notMem_of_four_uncovered hcov he hf (Or.inl rfl) he_inter hf_inter
    have h_or : A \ B ∈ F ∨ B \ A ∈ F := by
      rcases hF.apply hA hB with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd h hnot_inter
      · exact absurd h hnot_inter
      · exact absurd h hnot_inter
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl h
    rcases h_or with h_ab | h_ba
    · exact Or.inr ⟨A \ B, Or.inr rfl, h_ab,
        isWitnessSet_of_four_left he hf (Or.inr (Or.inr (Or.inl rfl))) he_ab hf_ab⟩
    · exact Or.inl ⟨B \ A, Or.inr (Or.inr (Or.inr rfl)), h_ba,
        isWitnessSet_of_four_left hf he (Or.inr (Or.inr (Or.inl rfl))) hf_ba he_ba⟩

/-- Uncrossing two witness sets `A` (for `e`) and `B` (for `f ≠ e`) when both endpoints of `f`
lie inside `A` (Cases (b) and (c) of `main.tex:386-400`): either `f` gets a witness among the
four Boolean combinations, or `e` gets `A ∪ B` or `B \ A`. -/
private theorem uncross_witness_in {ends : E → Sym2 V} {F : Finset (Finset V)} {I : Finset E}
    {e f : E} {A B : Finset V} {uf vf : V} (hcov : IsCover ends F I) (hF : IsPliable F)
    (hA : A ∈ F) (hB : B ∈ F) (he : IsWitnessSet ends I e A) (hf : IsWitnessSet ends I f B)
    (hne : e ≠ f) (huf : uf ∈ B) (hvf : vf ∉ B) (hef : ends f = s(uf, vf))
    (hufA : uf ∈ A) (hvfA : vf ∈ A) :
    (∃ B', (B' = A ∩ B ∨ B' = A ∪ B ∨ B' = A \ B ∨ B' = B \ A) ∧
      B' ∈ F ∧ IsWitnessSet ends I f B') ∨
    (∃ A', (A' = A ∪ B ∨ A' = B \ A) ∧ A' ∈ F ∧ IsWitnessSet ends I e A') := by
  obtain ⟨heI, ue, hueA, ve, hveA, hee⟩ := mem_cutEdges_iff_exists.mp he.mem_cutEdges
  have heNotB : e ∉ Cslib.Multigraph.edgeCut ends B := by
    intro h
    exact hne (hf.eq_of_mem_cutEdges (mem_cutEdges.mpr ⟨heI, h⟩))
  rw [mem_edgeCut_of_ends_eq hee] at heNotB
  have hf_inter : f ∈ Cslib.Multigraph.edgeCut ends (A ∩ B) := by
    rw [mem_edgeCut_of_ends_eq hef]; simp [huf, hvf, hufA]
  have hf_union : f ∉ Cslib.Multigraph.edgeCut ends (A ∪ B) := by
    rw [mem_edgeCut_of_ends_eq hef]; simp [hufA, hvfA]
  have hf_ab : f ∈ Cslib.Multigraph.edgeCut ends (A \ B) := by
    rw [mem_edgeCut_of_ends_eq hef]; simp [huf, hvf, hvfA]
  have hf_ba : f ∉ Cslib.Multigraph.edgeCut ends (B \ A) := by
    rw [mem_edgeCut_of_ends_eq hef]; simp [hufA, hvfA]
  by_cases hueB : ue ∈ B
  · -- Case (c): both endpoints of `e` lie in `B`
    have hveB : ve ∈ B := by tauto
    have he_union : e ∉ Cslib.Multigraph.edgeCut ends (A ∪ B) := by
      rw [mem_edgeCut_of_ends_eq hee]; simp [hueB, hveB]
    have he_ab : e ∉ Cslib.Multigraph.edgeCut ends (A \ B) := by
      rw [mem_edgeCut_of_ends_eq hee]; simp [hueB, hveB]
    have he_ba : e ∈ Cslib.Multigraph.edgeCut ends (B \ A) := by
      rw [mem_edgeCut_of_ends_eq hee]; simp [hueA, hveA, hveB]
    have hnot_union : A ∪ B ∉ F :=
      notMem_of_four_uncovered hcov he hf (Or.inr (Or.inl rfl)) he_union hf_union
    have h_or : A \ B ∈ F ∨ B \ A ∈ F := by
      rcases hF.apply hA hB with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h hnot_union
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hnot_union
      · exact absurd h hnot_union
      · exact Or.inl h
    rcases h_or with h_ab | h_ba
    · exact Or.inl ⟨A \ B, Or.inr (Or.inr (Or.inl rfl)), h_ab,
        isWitnessSet_of_four_left hf he (Or.inr (Or.inr (Or.inr rfl))) hf_ab he_ab⟩
    · exact Or.inr ⟨B \ A, Or.inr rfl, h_ba,
        isWitnessSet_of_four_left he hf (Or.inr (Or.inr (Or.inr rfl))) he_ba hf_ba⟩
  · -- Case (b): both endpoints of `e` lie outside `B`
    have hveB : ve ∉ B := by tauto
    have he_inter : e ∉ Cslib.Multigraph.edgeCut ends (A ∩ B) := by
      rw [mem_edgeCut_of_ends_eq hee]; simp [hueB, hveB]
    have he_union : e ∈ Cslib.Multigraph.edgeCut ends (A ∪ B) := by
      rw [mem_edgeCut_of_ends_eq hee]; simp [hueA, hveA, hveB]
    have he_ba : e ∉ Cslib.Multigraph.edgeCut ends (B \ A) := by
      rw [mem_edgeCut_of_ends_eq hee]; simp [hueB, hveB]
    have hnot_ba : B \ A ∉ F :=
      notMem_of_four_uncovered hcov he hf (Or.inr (Or.inr (Or.inr rfl))) he_ba hf_ba
    have h_or : A ∩ B ∈ F ∨ A ∪ B ∈ F := by
      rcases hF.apply hA hB with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr h
      · exact absurd h hnot_ba
    rcases h_or with h_in | h_un
    · exact Or.inl ⟨A ∩ B, Or.inl rfl, h_in,
        isWitnessSet_of_four_left hf he (by rw [inter_comm]; exact Or.inl rfl)
          hf_inter he_inter⟩
    · exact Or.inr ⟨A ∪ B, Or.inl rfl, h_un,
        isWitnessSet_of_four_left he hf (Or.inr (Or.inl rfl)) he_union hf_union⟩

/-- A partial witness family for a subset `I₀ ⊆ I`: `L ⊆ F`, `|L| = |I₀|`, and every `e ∈ I₀`
has a witness set (with respect to the full cover `I`) in `L`. -/
private def IsPartialWitnessFamily (ends : E → Sym2 V) (F : Finset (Finset V))
    (I I₀ : Finset E) (L : Finset (Finset V)) : Prop :=
  L ⊆ F ∧ L.card = I₀.card ∧ ∀ e ∈ I₀, ∃ S ∈ L, IsWitnessSet ends I e S

/-- Every set in a partial witness family for `I₀` witnesses a unique edge in `I₀`. -/
private theorem isPartialWitnessFamily_existsUnique_edge {ends : E → Sym2 V}
    {F : Finset (Finset V)} {I I₀ : Finset E} {L : Finset (Finset V)}
    (hL : IsPartialWitnessFamily ends F I I₀ L) {S : Finset V} (hS : S ∈ L) :
    ∃! e, e ∈ I₀ ∧ IsWitnessSet ends I e S := by
  classical
  choose wit hwit using hL.2.2
  let f : {e // e ∈ I₀} → {T // T ∈ L} := fun e ↦ ⟨wit e.1 e.2, (hwit e.1 e.2).1⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hval : wit a.1 a.2 = wit b.1 b.2 := congrArg Subtype.val hab
    have h1 := (hwit a.1 a.2).2
    have h2 := (hwit b.1 b.2).2
    rw [hval] at h1
    exact Subtype.ext (h1.unique_edge h2)
  have hcard : Fintype.card {e // e ∈ I₀} = Fintype.card {T // T ∈ L} := by
    simp [Fintype.card_coe, hL.2.1]
  obtain ⟨⟨e, he⟩, hfe⟩ :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩).2 ⟨S, hS⟩
  have hSw : IsWitnessSet ends I e S := by
    have hval : wit e he = S := congrArg Subtype.val hfe
    rw [← hval]
    exact (hwit e he).2
  exact ⟨e, ⟨he, hSw⟩, fun e' ⟨_, hSw'⟩ ↦ hSw'.unique_edge hSw⟩

/-- Replacing one set `A ∈ L₀` (witnessing `e`) by another witness `A' ∈ F` for `e` yields
another partial witness family for `I₀`. -/
private theorem isPartialWitnessFamily_replace {ends : E → Sym2 V} {F : Finset (Finset V)}
    {I I₀ : Finset E} {L₀ : Finset (Finset V)} {A A' : Finset V} {e : E}
    (hL₀ : IsPartialWitnessFamily ends F I I₀ L₀) (hA : A ∈ L₀)
    (heA : IsWitnessSet ends I e A) (hA'F : A' ∈ F) (heA' : IsWitnessSet ends I e A') :
    IsPartialWitnessFamily ends F I I₀ (insert A' (L₀.erase A)) := by
  have hnotmem : A' ∉ L₀.erase A := by
    intro hmem
    rw [mem_erase] at hmem
    obtain ⟨e', ⟨he'I₀, hS'⟩, _⟩ := isPartialWitnessFamily_existsUnique_edge hL₀ hmem.2
    have heq : e' = e := hS'.unique_edge heA'
    subst heq
    -- Both A and A' are in L₀ and witness e; show distinct sets in L₀ cannot witness same edge
    classical
    let g : {T // T ∈ L₀} → {x // x ∈ I₀} := fun T ↦
      ⟨Classical.choose (isPartialWitnessFamily_existsUnique_edge hL₀ T.2),
        (Classical.choose_spec (isPartialWitnessFamily_existsUnique_edge hL₀ T.2)).1.1⟩
    have hg_wit : ∀ T : {T // T ∈ L₀}, IsWitnessSet ends I (g T).1 T.1 := fun T ↦
      (Classical.choose_spec (isPartialWitnessFamily_existsUnique_edge hL₀ T.2)).1.2
    have hg_surj : Function.Surjective g := by
      rintro ⟨x, hx⟩
      obtain ⟨S, hSL, hSx⟩ := hL₀.2.2 x hx
      refine ⟨⟨S, hSL⟩, Subtype.ext ?_⟩
      exact (hg_wit ⟨S, hSL⟩).unique_edge hSx
    have hcard : Fintype.card {T // T ∈ L₀} = Fintype.card {x // x ∈ I₀} := by
      simp [Fintype.card_coe, hL₀.2.1]
    have hg_inj : Function.Injective g :=
      ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg_surj, hcard⟩).1
    have h1 : (g ⟨A', hmem.2⟩).1 = e' := (hg_wit ⟨A', hmem.2⟩).unique_edge heA'
    have h2 : (g ⟨A, hA⟩).1 = e' := (hg_wit ⟨A, hA⟩).unique_edge heA
    exact hmem.1 (congrArg Subtype.val (hg_inj (Subtype.ext (h1.trans h2.symm))))
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    rw [mem_insert, mem_erase] at hS
    rcases hS with rfl | ⟨_, hSL⟩
    · exact hA'F
    · exact hL₀.1 hSL
  · rw [card_insert_of_notMem hnotmem, card_erase_of_mem hA, hL₀.2.1]
    have hpos : 0 < I₀.card := hL₀.2.1 ▸ card_pos.mpr ⟨A, hA⟩
    omega
  · intro x hx
    by_cases hxe : x = e
    · subst hxe
      exact ⟨A', mem_insert_self _ _, heA'⟩
    · obtain ⟨S, hSL, hSx⟩ := hL₀.2.2 x hx
      have hSA : S ≠ A := by
        rintro rfl
        exact hxe (hSx.unique_edge heA)
      exact ⟨S, mem_insert_of_mem (mem_erase.mpr ⟨hSA, hSL⟩), hSx⟩

/-- Adding a witness set `B` for `f ∈ I \ I₀` to a laminar partial witness family `L₀` for `I₀`
produces a laminar partial witness family for `insert f I₀`. -/
private theorem extend_laminar_partial_witness {ends : E → Sym2 V} {F : Finset (Finset V)}
    {I I₀ : Finset E} (hcov : IsCover ends F I) (hF : IsPliable F)
    {f : E} (hfI : f ∈ I) (hfnot : f ∉ I₀) {L₀ : Finset (Finset V)}
    (hL₀ : IsPartialWitnessFamily ends F I I₀ L₀) (hlam : IsLaminar L₀)
    {B : Finset V} (hBF : B ∈ F) (hBf : IsWitnessSet ends I f B) :
    ∃ L, IsPartialWitnessFamily ends F I (insert f I₀) L ∧ IsLaminar L := by
  classical
  induction hn : (L₀.filter fun S ↦ Overlaps S B).card
      using Nat.strong_induction_on generalizing L₀ B with
  | ind n ih =>
    let X : Finset (Finset V) := L₀.filter fun S ↦ Overlaps S B
    by_cases hXempty : X = ∅
    · -- No set in `L₀` overlaps `B`: simply insert `B` into `L₀`
      have hBnotmem : B ∉ L₀ := by
        intro hBL
        obtain ⟨e, ⟨heI₀, heB⟩, _⟩ := isPartialWitnessFamily_existsUnique_edge hL₀ hBL
        exact hfnot (heB.unique_edge hBf ▸ heI₀)
      refine ⟨insert B L₀, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro S hS
        rw [mem_insert] at hS
        rcases hS with rfl | hSL
        · exact hBF
        · exact hL₀.1 hSL
      · rw [card_insert_of_notMem hBnotmem, card_insert_of_notMem hfnot, hL₀.2.1]
      · intro e he
        rw [mem_insert] at he
        rcases he with rfl | heI₀
        · exact ⟨B, mem_insert_self _ _, hBf⟩
        · obtain ⟨S, hSL, hSe⟩ := hL₀.2.2 e heI₀
          exact ⟨S, mem_insert_of_mem hSL, hSe⟩
      · rw [isLaminar_iff]
        intro S₁ hS₁ S₂ hS₂
        have hno : ∀ S ∈ L₀, Finset.NestedOrDisjoint S B := by
          intro S hSL
          by_contra hnot
          have hSX : S ∈ X := mem_filter.mpr ⟨hSL, hnot⟩
          rw [hXempty] at hSX
          exact notMem_empty S hSX
        rw [mem_insert] at hS₁ hS₂
        rcases hS₁ with rfl | h₁ <;> rcases hS₂ with rfl | h₂
        · exact Finset.NestedOrDisjoint.of_subset Subset.rfl
        · exact (hno S₂ h₂).symm
        · exact hno S₁ h₁
        · exact hlam.nestedOrDisjoint h₁ h₂
    · -- `X` is nonempty: extract endpoints `uf ∈ B, vf ∉ B` of `f`
      have hXne : X.Nonempty := nonempty_iff_ne_empty.mpr hXempty
      obtain ⟨_, uf, huf, vf, hvf, hef⟩ := mem_cutEdges_iff_exists.mp hBf.mem_cutEdges
      -- Every `S ∈ L₀` witnesses some `e ∈ I₀` (so `e ≠ f`), hence `uf, vf` are either both in `S`
      -- or both outside `S`.
      have hsame_side : ∀ S ∈ L₀, (uf ∉ S ∧ vf ∉ S) ∨ (uf ∈ S ∧ vf ∈ S) := by
        intro S hSL
        obtain ⟨e, ⟨heI₀, heS⟩, _⟩ := isPartialWitnessFamily_existsUnique_edge hL₀ hSL
        have hne : e ≠ f := fun h ↦ hfnot (h ▸ heI₀)
        have hfNotS : f ∉ Cslib.Multigraph.edgeCut ends S := by
          intro h
          exact hne (heS.eq_of_mem_cutEdges (mem_cutEdges.mpr ⟨hfI, h⟩)).symm
        rw [mem_edgeCut_of_ends_eq hef] at hfNotS
        tauto
      -- Split on whether any overlapping set avoids `{uf, vf}`
      let Xout : Finset (Finset V) := X.filter fun S ↦ uf ∉ S ∧ vf ∉ S
      by_cases hOut : Xout.Nonempty
      · -- Case 1: choose `A ∈ Xout` of minimum cardinality
        obtain ⟨A, hAout, hAmin⟩ := exists_min_image Xout Finset.card hOut
        have hAX : A ∈ X := (mem_filter.mp hAout).1
        have hAL : A ∈ L₀ := (mem_filter.mp hAX).1
        have hAov : Overlaps A B := (mem_filter.mp hAX).2
        have hAuv : uf ∉ A ∧ vf ∉ A := (mem_filter.mp hAout).2
        obtain ⟨eA, ⟨heAI₀, heA⟩, _⟩ := isPartialWitnessFamily_existsUnique_edge hL₀ hAL
        have hne : eA ≠ f := fun h ↦ hfnot (h ▸ heAI₀)
        rcases uncross_witness_out hcov hF (hL₀.1 hAL) hBF heA hBf hne huf hvf hef hAuv.1 hAuv.2
          with ⟨B', hB'4, hB'F, hB'f⟩ | ⟨A', hA'2, hA'F, hA'e⟩
        · -- Subcase 1a: replace `B` by `B'`
          have hsub : (L₀.filter fun S ↦ Overlaps S B') ⊂ X := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, ?_⟩
            · intro S hS
              rw [mem_filter] at hS
              refine mem_filter.mpr ⟨hS.1, ?_⟩
              by_contra hnot
              have hnotAS : ¬Overlaps A S := not_not.mpr (hlam.nestedOrDisjoint hAL hS.1)
              have hnotBS : ¬Overlaps B S := fun h ↦ hnot (overlaps_comm.mp h)
              exact absurd (overlaps_comm.mp hS.2)
                (not_overlaps_of_mem_four hAov hnotAS hnotBS hB'4)
            · intro heq
              have hAmem : A ∈ L₀.filter fun S ↦ Overlaps S B' := heq.symm ▸ hAX
              have hAB' : Overlaps A B' := (mem_filter.mp hAmem).2
              have hB'A : Overlaps B' A := overlaps_comm.mp hAB'
              have hB'4' : B' = B ∩ A ∨ B' = B ∪ A ∨ B' = B \ A ∨ B' = A \ B := by
                rcases hB'4 with rfl | rfl | rfl | rfl
                · exact Or.inl (inter_comm A B)
                · exact Or.inr (Or.inl (union_comm A B))
                · exact Or.inr (Or.inr (Or.inr rfl))
                · exact Or.inr (Or.inr (Or.inl rfl))
              exact not_overlaps_right_of_mem_four hB'4' hB'A
          have hlt : (L₀.filter fun S ↦ Overlaps S B').card < n := hn ▸ card_lt_card hsub
          exact ih _ hlt hL₀ hlam hB'F hB'f rfl
        · -- Subcase 1b: replace `A` by `A' ∈ {A ∩ B, A \ B}` in `L₀`
          have hA'4 : A' = A ∩ B ∨ A' = A ∪ B ∨ A' = A \ B ∨ A' = B \ A := by
            rcases hA'2 with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
          have hA'sub : A' ⊆ A := by
            rcases hA'2 with rfl | rfl
            · exact inter_subset_left
            · exact sdiff_subset
          let L₀' := insert A' (L₀.erase A)
          have hL₀' : IsPartialWitnessFamily ends F I I₀ L₀' :=
            isPartialWitnessFamily_replace hL₀ hAL heA hA'F hA'e
          have hlam' : IsLaminar L₀' := by
            rw [isLaminar_iff]
            intro S₁ hS₁ S₂ hS₂
            have hA'S : ∀ S ∈ L₀.erase A, Finset.NestedOrDisjoint A' S := by
              intro S hS
              rw [mem_erase] at hS
              rcases Finset.nestedOrDisjoint_def.mp (hlam.nestedOrDisjoint hAL hS.2) with
                hAS | hSA | hdisj
              · exact Finset.NestedOrDisjoint.of_subset (hA'sub.trans hAS)
              · -- `S ⊂ A`: if `Overlaps S B` then `S ∈ Xout` with `S.card < A.card`, impossible
                have hnotSB : ¬Overlaps S B := by
                  intro hSB
                  have hSX : S ∈ X := mem_filter.mpr ⟨hS.2, hSB⟩
                  have hSout : S ∈ Xout := mem_filter.mpr ⟨hSX,
                    ⟨fun hu ↦ hAuv.1 (hSA hu), fun hv ↦ hAuv.2 (hSA hv)⟩⟩
                  have hle := hAmin S hSout
                  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSA, hS.1⟩)
                  omega
                have hnotAS : ¬Overlaps A S := not_not.mpr (hlam.nestedOrDisjoint hAL hS.2)
                have hnotBS : ¬Overlaps B S := fun h ↦ hnotSB (overlaps_comm.mp h)
                exact not_not.mp (not_overlaps_of_mem_four hAov hnotAS hnotBS hA'4)
              · exact Finset.NestedOrDisjoint.of_disjoint (hdisj.mono_left hA'sub)
            rw [mem_insert] at hS₁ hS₂
            rcases hS₁ with rfl | h₁ <;> rcases hS₂ with rfl | h₂
            · exact Finset.NestedOrDisjoint.of_subset Subset.rfl
            · exact hA'S S₂ h₂
            · exact (hA'S S₁ h₁).symm
            · exact hlam.nestedOrDisjoint (mem_erase.mp h₁).2 (mem_erase.mp h₂).2
          have hsub : (L₀'.filter fun S ↦ Overlaps S B) ⊂ X := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, ?_⟩
            · intro S hS
              rw [mem_filter] at hS
              rw [mem_insert, mem_erase] at hS
              rcases hS.1 with rfl | ⟨_, hSL⟩
              · exact absurd hS.2 (not_overlaps_right_of_mem_four hA'4)
              · exact mem_filter.mpr ⟨hSL, hS.2⟩
            · intro heq
              have hAmem : A ∈ L₀'.filter fun S ↦ Overlaps S B := heq.symm ▸ hAX
              rw [mem_filter, mem_insert, mem_erase] at hAmem
              rcases hAmem.1 with hAA' | ⟨hAne, _⟩
              · exact not_overlaps_right_of_mem_four hA'4 (hAA' ▸ hAov)
              · exact hAne rfl
          have hlt : (L₀'.filter fun S ↦ Overlaps S B).card < n := hn ▸ card_lt_card hsub
          exact ih _ hlt hL₀' hlam' hBF hBf rfl
      · -- Case 2: `Xout = ∅`, so every `S ∈ X` contains both `uf` and `vf`.
        -- Choose `A ∈ X` of maximum cardinality.
        have hXin : ∀ S ∈ X, uf ∈ S ∧ vf ∈ S := by
          intro S hSX
          have hSL : S ∈ L₀ := (mem_filter.mp hSX).1
          rcases hsame_side S hSL with hout | hin
          · exact absurd ⟨S, mem_filter.mpr ⟨hSX, hout⟩⟩ hOut
          · exact hin
        obtain ⟨A, hAX, hAmax⟩ := exists_max_image X Finset.card hXne
        have hAL : A ∈ L₀ := (mem_filter.mp hAX).1
        have hAov : Overlaps A B := (mem_filter.mp hAX).2
        have hAuv : uf ∈ A ∧ vf ∈ A := hXin A hAX
        obtain ⟨eA, ⟨heAI₀, heA⟩, _⟩ := isPartialWitnessFamily_existsUnique_edge hL₀ hAL
        have hne : eA ≠ f := fun h ↦ hfnot (h ▸ heAI₀)
        rcases uncross_witness_in hcov hF (hL₀.1 hAL) hBF heA hBf hne huf hvf hef hAuv.1 hAuv.2
          with ⟨B', hB'4, hB'F, hB'f⟩ | ⟨A', hA'2, hA'F, hA'e⟩
        · -- Subcase 2a: replace `B` by `B'`
          have hsub : (L₀.filter fun S ↦ Overlaps S B') ⊂ X := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, ?_⟩
            · intro S hS
              rw [mem_filter] at hS
              refine mem_filter.mpr ⟨hS.1, ?_⟩
              by_contra hnot
              have hnotAS : ¬Overlaps A S := not_not.mpr (hlam.nestedOrDisjoint hAL hS.1)
              have hnotBS : ¬Overlaps B S := fun h ↦ hnot (overlaps_comm.mp h)
              exact absurd (overlaps_comm.mp hS.2)
                (not_overlaps_of_mem_four hAov hnotAS hnotBS hB'4)
            · intro heq
              have hAmem : A ∈ L₀.filter fun S ↦ Overlaps S B' := heq.symm ▸ hAX
              have hAB' : Overlaps A B' := (mem_filter.mp hAmem).2
              have hB'A : Overlaps B' A := overlaps_comm.mp hAB'
              have hB'4' : B' = B ∩ A ∨ B' = B ∪ A ∨ B' = B \ A ∨ B' = A \ B := by
                rcases hB'4 with rfl | rfl | rfl | rfl
                · exact Or.inl (inter_comm A B)
                · exact Or.inr (Or.inl (union_comm A B))
                · exact Or.inr (Or.inr (Or.inr rfl))
                · exact Or.inr (Or.inr (Or.inl rfl))
              exact not_overlaps_right_of_mem_four hB'4' hB'A
          have hlt : (L₀.filter fun S ↦ Overlaps S B').card < n := hn ▸ card_lt_card hsub
          exact ih _ hlt hL₀ hlam hB'F hB'f rfl
        · -- Subcase 2b: replace `A` by `A' ∈ {A ∪ B, B \ A}` in `L₀`
          have hA'4 : A' = A ∩ B ∨ A' = A ∪ B ∨ A' = A \ B ∨ A' = B \ A := by
            rcases hA'2 with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr rfl))
          let L₀' := insert A' (L₀.erase A)
          have hL₀' : IsPartialWitnessFamily ends F I I₀ L₀' :=
            isPartialWitnessFamily_replace hL₀ hAL heA hA'F hA'e
          have hlam' : IsLaminar L₀' := by
            rw [isLaminar_iff]
            intro S₁ hS₁ S₂ hS₂
            have hA'S : ∀ S ∈ L₀.erase A, Finset.NestedOrDisjoint A' S := by
              intro S hS
              rw [mem_erase] at hS
              rcases Finset.nestedOrDisjoint_def.mp (hlam.nestedOrDisjoint hAL hS.2) with
                hAS | hSA | hdisj
              · -- `A ⊂ S`: by maximality of `A` in `X`, `¬Overlaps S B`
                have hnotSB : ¬Overlaps S B := by
                  intro hSB
                  have hSX : S ∈ X := mem_filter.mpr ⟨hS.2, hSB⟩
                  have hle := hAmax S hSX
                  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAS, hS.1.symm⟩)
                  omega
                have hnotAS : ¬Overlaps A S := not_not.mpr (hlam.nestedOrDisjoint hAL hS.2)
                have hnotBS : ¬Overlaps B S := fun h ↦ hnotSB (overlaps_comm.mp h)
                exact not_not.mp (not_overlaps_of_mem_four hAov hnotAS hnotBS hA'4)
              · -- `S ⊆ A`: nested in `A ∪ B`, disjoint from `B \ A`
                rcases hA'2 with rfl | rfl
                · exact Finset.NestedOrDisjoint.of_superset (hSA.trans subset_union_left)
                · exact Finset.NestedOrDisjoint.of_disjoint
                    (sdiff_disjoint.mono_right hSA)
              · -- `Disjoint A S`: `uf ∈ A` implies `uf ∉ S`, so `S ∉ X`, hence `¬Overlaps S B`
                have hnotSB : ¬Overlaps S B := by
                  intro hSB
                  have hSX : S ∈ X := mem_filter.mpr ⟨hS.2, hSB⟩
                  exact disjoint_left.mp hdisj hAuv.1 (hXin S hSX).1
                have hnotAS : ¬Overlaps A S := not_not.mpr (hlam.nestedOrDisjoint hAL hS.2)
                have hnotBS : ¬Overlaps B S := fun h ↦ hnotSB (overlaps_comm.mp h)
                exact not_not.mp (not_overlaps_of_mem_four hAov hnotAS hnotBS hA'4)
            rw [mem_insert] at hS₁ hS₂
            rcases hS₁ with rfl | h₁ <;> rcases hS₂ with rfl | h₂
            · exact Finset.NestedOrDisjoint.of_subset Subset.rfl
            · exact hA'S S₂ h₂
            · exact (hA'S S₁ h₁).symm
            · exact hlam.nestedOrDisjoint (mem_erase.mp h₁).2 (mem_erase.mp h₂).2
          have hsub : (L₀'.filter fun S ↦ Overlaps S B) ⊂ X := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, ?_⟩
            · intro S hS
              rw [mem_filter] at hS
              rw [mem_insert, mem_erase] at hS
              rcases hS.1 with rfl | ⟨_, hSL⟩
              · exact absurd hS.2 (not_overlaps_right_of_mem_four hA'4)
              · exact mem_filter.mpr ⟨hSL, hS.2⟩
            · intro heq
              have hAmem : A ∈ L₀'.filter fun S ↦ Overlaps S B := heq.symm ▸ hAX
              rw [mem_filter, mem_insert, mem_erase] at hAmem
              rcases hAmem.1 with hAA' | ⟨hAne, _⟩
              · exact not_overlaps_right_of_mem_four hA'4 (hAA' ▸ hAov)
              · exact hAne rfl
          have hlt : (L₀'.filter fun S ↦ Overlaps S B).card < n := hn ▸ card_lt_card hsub
          exact ih _ hlt hL₀' hlam' hBF hBf rfl

/-- Lemma `l:witness` (`main.tex:381-384`, originally [BCGI]): every inclusion-minimal edge cover
`I` of a pliable set family `F` admits a laminar witness family `L ⊆ F`. -/
theorem IsPliable.exists_laminar_witnessFamily {ends : E → Sym2 V} {F : Finset (Finset V)}
    {I : Finset E} (hF : IsPliable F) (hI : IsMinimalCover ends F I) :
    ∃ L : Finset (Finset V), IsWitnessFamily ends F I L ∧ IsLaminar L := by
  have hpart : ∀ I₀ : Finset E, I₀ ⊆ I →
      ∃ L : Finset (Finset V), IsPartialWitnessFamily ends F I I₀ L ∧ IsLaminar L := by
    intro I₀
    induction I₀ using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨∅, ⟨empty_subset F, rfl, fun _ h ↦ absurd h (notMem_empty _)⟩, isLaminar_empty⟩
    | @insert f I₀ hfnot ih =>
      intro hsub
      have hfI : f ∈ I := hsub (mem_insert_self f I₀)
      have hI₀sub : I₀ ⊆ I := (subset_insert f I₀).trans hsub
      obtain ⟨L₀, hL₀, hlam₀⟩ := ih hI₀sub
      obtain ⟨B, hBF, hBf⟩ := hI.exists_witnessSet hfI
      exact extend_laminar_partial_witness hI.isCover hF hfI hfnot hL₀ hlam₀ hBF hBf
  obtain ⟨L, hL, hlam⟩ := hpart I Subset.rfl
  exact ⟨L, isWitnessFamily_iff.mpr hL, hlam⟩

end WitnessUncrossing

end Papers.arxiv_2404_00683
