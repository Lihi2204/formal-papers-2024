module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fernando Casas Torres, "Completely
   Reachable Almost Group Automata", arXiv:2409.19172, https://arxiv.org/abs/2409.19172.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19172.Defs

import Mathlib.Data.Set.Card

/-!
# Necessary Condition for Complete Reachability

Formalizes Section 3 (*A necessary condition*) of `arXiv:2409.19172` (*Completely Reachable Almost
Group Automata* by David Fernando Casas Torres):

- **Proposition 1**: If an almost-permutation automaton
  (in particular, a standardized almost-group automaton) is completely reachable, then the
  generated permutation group `G` is transitive and no non-trivial block of imprimitivity
  containing `e = excl(a)` is invariant under `a`.
- **Corollary 1**: If a block of imprimitivity containing `e = excl(a)` is invariant under `a`,
  then its complement is not reachable.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2409_19172

namespace AlmostPermAutomaton

variable {Q : Type*} {α₀ : Type*} [Finite Q] (A : AlmostPermAutomaton Q α₀)

/-- If `e ∈ B` and `B` is `a`-invariant, then `a` maps `Bᶜ` onto `Bᶜ`, and the only subset
mapping onto `Bᶜ` under `a` is `Bᶜ` itself. -/
theorem defectLetter_image_compl_eq {B : Set Q} (he : A.exclState ∈ B)
    (hinv : IsLetterInvariant A.toFLTS none B) :
    A.defectLetter '' Bᶜ = Bᶜ := by
  rw [A.isLetterInvariant_none_iff] at hinv
  have hsub : Bᶜ ⊆ A.defectLetter '' Bᶜ := by
    intro q hq
    have hne : q ≠ A.exclState := fun h ↦ hq (h ▸ he)
    obtain ⟨p, rfl⟩ := (A.mem_range_defectLetter_iff q).mpr hne
    refine ⟨p, ?_, rfl⟩
    intro hpB
    exact hq (hinv ⟨p, hpB, rfl⟩)
  exact (Set.eq_of_subset_of_ncard_le hsub (Set.ncard_image_le (Set.toFinite Bᶜ))
    (Set.toFinite _)).symm

/-- If `B` is `a`-invariant, then any `S ⊆ Q` with `a '' S = Bᶜ` satisfies `S = Bᶜ`. -/
theorem eq_compl_of_defectLetter_image_eq_compl {B S : Set Q}
    (hinv : IsLetterInvariant A.toFLTS none B) (hS : A.defectLetter '' S = Bᶜ) :
    S = Bᶜ := by
  rw [A.isLetterInvariant_none_iff] at hinv
  have hsub : S ⊆ Bᶜ := by
    intro s hs hpB
    have hmem : A.defectLetter s ∈ Bᶜ := hS ▸ ⟨s, hs, rfl⟩
    exact hmem (hinv ⟨s, hpB, rfl⟩)
  have hcard : Bᶜ.ncard ≤ S.ncard := by
    rw [← hS]
    exact Set.ncard_image_le (Set.toFinite S)
  exact Set.eq_of_subset_of_ncard_le hsub hcard (Set.toFinite _)

/-- **Corollary 1** (`main.tex:220-222`): if `B` is a block of imprimitivity of `G` containing
`e = excl(a)` that is invariant under `a`, then `Bᶜ` (and in fact every `(g • B)ᶜ` for `g ∈ G`)
is not reachable. -/
theorem not_isReachable_compl_of_isBlock_invariant {B : Set Q} (he : A.exclState ∈ B)
    (hB : MulAction.IsBlock A.permGroup B) (hinv : IsLetterInvariant A.toFLTS none B) :
    ¬ IsReachable A.toFLTS Bᶜ := by
  have hmain : ∀ (w : List (Option α₀)) (g : A.permGroup),
      setAct A.toFLTS Set.univ w ≠ (g • B)ᶜ := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro g h
      rw [setAct_nil] at h
      have he_mem : g • A.exclState ∈ g • B := Set.smul_mem_smul_set he
      have : g • A.exclState ∈ (g • B)ᶜ := h ▸ Set.mem_univ _
      exact this he_mem
    | append_singleton w x ih =>
      intro g h
      rw [setAct_concat] at h
      cases x with
      | some b =>
        let σ : A.permGroup := ⟨A.permLetter b, A.permLetter_mem_permGroup b⟩
        have hstep : (fun q ↦ A.toFLTS.tr q (some b)) '' setAct A.toFLTS Set.univ w =
            σ • setAct A.toFLTS Set.univ w := by
          ext q
          simp only [Set.mem_image, Set.mem_smul_set, toFLTS_tr_some]
          rfl
        rw [hstep] at h
        have hw : setAct A.toFLTS Set.univ w = ((σ⁻¹ * g) • B)ᶜ := by
          have h1 : σ⁻¹ • (σ • setAct A.toFLTS Set.univ w) = σ⁻¹ • (g • B)ᶜ :=
            congrArg (σ⁻¹ • ·) h
          rw [inv_smul_smul] at h1
          rw [h1]
          ext x
          simp only [Set.mem_smul_set_iff_inv_smul_mem, inv_inv, Set.mem_compl_iff, mul_smul]
        exact ih (σ⁻¹ * g) hw
      | none =>
        have hnone : (fun q ↦ A.toFLTS.tr q none) = A.defectLetter :=
          funext A.toFLTS_tr_none
        rw [hnone] at h
        have he_not : A.exclState ∉ (g • B)ᶜ := by
          rw [← h]
          rintro ⟨q, _, hq⟩
          exact A.exclState_notMem_range ⟨q, hq⟩
        have he_in : A.exclState ∈ g • B := by
          simpa using he_not
        have hgB : g • B = B := hB.smul_eq_of_nonempty ⟨A.exclState, he_in, he⟩
        rw [hgB] at h
        have hw : setAct A.toFLTS Set.univ w = ((1 : A.permGroup) • B)ᶜ := by
          rw [one_smul]
          exact A.eq_compl_of_defectLetter_image_eq_compl hinv h
        exact ih 1 hw
  rw [isReachable_iff]
  rintro ⟨w, hw⟩
  exact hmain w 1 (by simpa using hw)

/-- First half of **Proposition 1**: if an
almost-permutation automaton is completely reachable, then `G = ⟨α₀⟩` acts transitively on `Q`. -/
theorem isAlmostGroup_of_isCompletelyReachable (hCR : IsCompletelyReachable A.toFLTS) :
    A.IsAlmostGroup := by
  rw [isCompletelyReachable_iff] at hCR
  have hreach_e : ∀ q : Q, ∃ g : A.permGroup, g • A.exclState = q := by
    intro q
    have hne : ({q}ᶜ : Set Q).Nonempty := by
      have := A.nontrivial_state
      obtain ⟨r, hr⟩ := exists_ne q
      exact ⟨r, hr⟩
    obtain ⟨w, hw⟩ := (isReachable_iff _ _).mp (hCR {q}ᶜ hne)
    have hexcl : exclSet A.toFLTS w = {q} := by
      rw [← compl_compl (exclSet A.toFLTS w), compl_exclSet, hw, compl_compl]
    rcases word_cases_last_defectLetter w with ⟨s, rfl⟩ | ⟨u, s, rfl⟩
    · exfalso
      have hsurj : Function.Surjective (wordAct A.toFLTS (s.map some)) := by
        have heq : wordAct A.toFLTS (s.map some) = A.permOfWord s := funext (A.permOfWord_apply s)
        rw [heq]
        exact (A.permOfWord s).surjective
      have hempty : exclSet A.toFLTS (s.map some) = ∅ := by
        rw [exclSet_eq_compl_range, Set.range_eq_univ.mpr hsurj, Set.compl_univ]
      rw [hempty] at hexcl
      exact Set.singleton_ne_empty q hexcl.symm
    · have hbij : Function.Bijective (wordAct A.toFLTS (s.map some)) := by
        have heq : wordAct A.toFLTS (s.map some) = A.permOfWord s := funext (A.permOfWord_apply s)
        rw [heq]
        exact (A.permOfWord s).bijective
      rw [exclSet_append_of_bijective A.toFLTS (u ++ [none]) (s.map some) hbij] at hexcl
      have hmem : wordAct A.toFLTS (s.map some) A.exclState ∈ ({q} : Set Q) := by
        rw [← hexcl]
        exact ⟨A.exclState, A.exclSet_concat_defectLetter_mem u, rfl⟩
      rw [Set.mem_singleton_iff, A.permOfWord_apply] at hmem
      exact ⟨⟨A.permOfWord s, A.permOfWord_mem_permGroup s⟩, hmem⟩
  rw [A.isAlmostGroup_iff]
  refine ⟨fun p q ↦ ?_⟩
  obtain ⟨gp, hgp⟩ := hreach_e p
  obtain ⟨gq, hgq⟩ := hreach_e q
  refine ⟨gq * gp⁻¹, ?_⟩
  rw [mul_smul, ← hgp, inv_smul_smul, hgq]

/-- **Proposition 1** (`\label{Comp-Reach implies a-invariance}`, `main.tex:196-200`): if an
almost-permutation automaton (in particular, a standardized almost-group automaton) is completely
reachable, then `G = ⟨α₀⟩` is transitive and no non-trivial block of imprimitivity containing
`e = excl(a)` is invariant under `a`. -/
theorem isAlmostGroup_and_not_invariant_of_isCompletelyReachable
    (hCR : IsCompletelyReachable A.toFLTS) :
    A.IsAlmostGroup ∧
      ∀ B : Set Q, IsNonTrivialBlock A.permGroup B → A.exclState ∈ B →
        ¬ IsLetterInvariant A.toFLTS none B := by
  refine ⟨A.isAlmostGroup_of_isCompletelyReachable hCR, fun B hB he hinv ↦ ?_⟩
  exact A.not_isReachable_compl_of_isBlock_invariant he (isNonTrivialBlock_iff.mp hB).2.1 hinv
    ((isCompletelyReachable_iff _).mp hCR Bᶜ hB.compl_nonempty)

end AlmostPermAutomaton

end Papers.arxiv_2409_19172
