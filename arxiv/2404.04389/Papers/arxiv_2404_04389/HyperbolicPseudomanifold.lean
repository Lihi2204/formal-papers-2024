module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MurphyKate Montee,
   "Finding Fibonacci in the Hyperbolic Plane", arXiv:2404.04389 (v1),
   https://arxiv.org/abs/2404.04389v1. Original paper copyright (c) 2024 MurphyKate Montee,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2404_04389.HyperbolicTriangleIncidences

import Mathlib.Data.Set.Card

/-!
# Edge Incidence, Closed Weak Pseudomanifold, and Strong Pseudomanifold `X7`

This module proves that every edge of `X7` belongs to exactly `2` triangles, establishing that `X7`
is a closed weak `2`-pseudomanifold (`X7_isClosedWeakPseudomanifold`) and a strongly connected
`2`-pseudomanifold (`X7_isPseudomanifold`) with infinitely many triangles (`X7_triangles_infinite`).

## Main declarations

- `Papers.arxiv_2404_04389.X7_edge_incidentFacets_encard`,
  `Papers.arxiv_2404_04389.X7_edge_incidentFacets_ncard`: every $1$-simplex (`IsRidge 2 ρ`) of
  `X7` belongs to exactly `2` triangles.
- `Papers.arxiv_2404_04389.X7_isClosedWeakPseudomanifold`: `X7` is a closed weak
  $2$-pseudomanifold.
- `Papers.arxiv_2404_04389.X7_isPseudomanifold`: `X7` is a (strong) $2$-pseudomanifold via an
  explicit radial gallery to `centerTri 0`.
- `Papers.arxiv_2404_04389.X7_triangles_infinite`: `X7` has infinitely many triangles.

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.04389v1`), Sections 1 and 3
(lines 67–75, 174–185).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_04389

open Finset Set

private lemma tri_mem_center (i : Fin (shellLen 0)) :
    centerTri i ∈ triangles X7 :=
  mem_triangles_X7_iff.mpr (mem_x7Triangles_iff.mpr (Or.inl ⟨i, rfl⟩))

private lemma tri_mem_bridge (k : ℕ) (i : Fin (shellLen k)) :
    bridgeTri k i ∈ triangles X7 :=
  mem_triangles_X7_iff.mpr (mem_x7Triangles_iff.mpr (Or.inr (Or.inl ⟨k, i, rfl⟩)))

private lemma tri_mem_fan1 (k : ℕ) (i : Fin (shellLen k)) :
    fanTri1 k i ∈ triangles X7 :=
  mem_triangles_X7_iff.mpr (mem_x7Triangles_iff.mpr (Or.inr (Or.inr (Or.inl ⟨k, i, rfl⟩))))

private lemma tri_mem_fan2 (k : ℕ) (i : Fin (shellLen k)) :
    fanTri2 k i ∈ triangles X7 :=
  mem_triangles_X7_iff.mpr (mem_x7Triangles_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, i, rfl⟩)))))

private lemma tri_mem_fan3 (k : ℕ) (i : Fin (shellLen k)) (hb : shellColor k i = true) :
    fanTri3 k i hb ∈ triangles X7 :=
  mem_triangles_X7_iff.mpr (mem_x7Triangles_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, i, hb, rfl⟩)))))

private lemma incidentFacets_X7_pair {e T₁ T₂ : Finset X7Vertex}
    (h1 : T₁ ∈ triangles X7) (he1 : e ⊆ T₁) (h2 : T₂ ∈ triangles X7) (he2 : e ⊆ T₂)
    (hall : ∀ T ∈ triangles X7, e ⊆ T → T = T₁ ∨ T = T₂) :
    X7.toPreAbstractSimplicialComplex.incidentFacets 2 e = {T₁, T₂} := by
  ext T
  simp only [PreAbstractSimplicialComplex.mem_incidentFacets_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨hTX, heT, hTc⟩ ↦ hall T ⟨hTX, hTc⟩ heT,
    fun h ↦ h.elim (fun h' ↦ h' ▸ ⟨h1.1, he1, h1.2⟩) (fun h' ↦ h' ▸ ⟨h2.1, he2, h2.2⟩)⟩

/-! ### 1. Exact Edge Incidence (`2` Triangles per Edge) -/

/-- Every edge (`1`-simplex) of `X7` lies in exactly `2` triangles (`encard = 2`). -/
theorem X7_edge_incidentFacets_encard ⦃ρ : Finset X7Vertex⦄
    (hρ : X7.toPreAbstractSimplicialComplex.IsRidge 2 ρ) :
    (X7.toPreAbstractSimplicialComplex.incidentFacets 2 ρ).encard = 2 := by
  rw [PreAbstractSimplicialComplex.isRidge_iff] at hρ
  obtain ⟨_, ⟨v, rfl⟩ | ⟨T₀, hT₀, hρT₀⟩⟩ := hρ.1
  · have := hρ.2; simp at this
  · have hρ2 := hρ.2
    have hr_center : ∀ i : Fin (shellLen 0),
        ρ = {.center, .shell 0 i} →
        (X7.toPreAbstractSimplicialComplex.incidentFacets 2 ρ).encard = 2 := fun i he ↦ by
      rw [he, incidentFacets_X7_pair (tri_mem_center i)
        (by rw [centerTri_def]; simp)
        (tri_mem_center (i - 1))
        (by rw [centerTri_def, sub_add_cancel]; simp)
        (fun T hT hsub ↦ by
          have hc := hsub (Finset.mem_insert_self _ _)
          have hs := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          rcases mem_x7Triangles_iff.mp (mem_triangles_X7_iff.mp hT) with
              ⟨j, rfl⟩ | ⟨m, j, rfl⟩ | ⟨m, j, rfl⟩ | ⟨m, j, rfl⟩ | ⟨m, j, _, rfl⟩
          · rw [centerTri_def] at hs
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with h1 | h1 | h1
            · cases h1
            · left; congr 1; exact (eq_of_heq (X7Vertex.shell.inj h1).2).symm
            · right; congr 1; exact eq_sub_of_add_eq (eq_of_heq (X7Vertex.shell.inj h1).2).symm
          · have := mem_bridgeTri_radius hc; simp at this
          · have := mem_fanTri1_radius hc; simp at this
          · have := mem_fanTri2_radius hc; simp at this
          · have := mem_fanTri3_radius hc; simp at this),
        Set.encard_pair (fun h ↦ fin_ne_sub_one_of_two_le (by decide) i (centerTri_inj h))]
    have hr_ring0 : ∀ i : Fin (shellLen 0),
        ρ = {.shell 0 i, .shell 0 (i + 1)} →
        (X7.toPreAbstractSimplicialComplex.incidentFacets 2 ρ).encard = 2 := fun i he ↦ by
      rw [he, incidentFacets_X7_pair (tri_mem_center i)
        (by rw [centerTri_def]; simp)
        (tri_mem_bridge 0 i)
        (by rw [bridgeTri_def]; simp)
        (fun T hT hsub ↦ by
          have hs1 := hsub (Finset.mem_insert_self _ _)
          have hs2 := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          rcases mem_x7Triangles_iff.mp (mem_triangles_X7_iff.mp hT) with
              ⟨j, rfl⟩ | ⟨m, j, rfl⟩ | ⟨m, j, rfl⟩ | ⟨m, j, rfl⟩ | ⟨m, j, _, rfl⟩
          · rw [centerTri_def] at hs1 hs2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs1 hs2
            left; refine congrArg centerTri (eq_of_mem_pair_succ (by decide) ?_ ?_).symm
            · rcases hs1 with h | h | h
              · cases h
              · exact (eq_of_heq (X7Vertex.shell.inj h).2) ▸ Finset.mem_insert_self _ _
              · exact (eq_of_heq (X7Vertex.shell.inj h).2) ▸
                  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            · rcases hs2 with h | h | h
              · cases h
              · exact (eq_of_heq (X7Vertex.shell.inj h).2) ▸ Finset.mem_insert_self _ _
              · exact (eq_of_heq (X7Vertex.shell.inj h).2) ▸
                  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · rcases shell_level_mem_bridgeTri hs1 with ⟨rfl, h1⟩ | ⟨_, _⟩ <;>
                rcases shell_level_mem_bridgeTri hs2 with ⟨_, h2⟩ | ⟨_, _⟩
            · refine Or.inr (congrArg (bridgeTri 0)
                (eq_of_mem_pair_succ (n := shellLen 0) (by decide) ?_ ?_).symm)
              · rcases h1 with h | h
                · exact (eq_of_heq h) ▸ Finset.mem_insert_self _ _
                · exact (eq_of_heq h) ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              · rcases h2 with h | h
                · exact (eq_of_heq h) ▸ Finset.mem_insert_self _ _
                · exact (eq_of_heq h) ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            · omega
            · omega
            · omega
          · rcases shell_level_mem_fanTri1 hs1 with ⟨rfl, h1⟩ | ⟨_, _⟩ <;>
                rcases shell_level_mem_fanTri1 hs2 with ⟨_, h2⟩ | ⟨_, _⟩
            · exact absurd (eq_of_heq (h1.trans h2.symm))
                (fin_ne_add_one_of_two_le (by decide) i)
            · omega
            · omega
            · omega
          · rcases shell_level_mem_fanTri2 hs1 with ⟨rfl, h1⟩ | ⟨_, _⟩ <;>
                rcases shell_level_mem_fanTri2 hs2 with ⟨_, h2⟩ | ⟨_, _⟩
            · exact absurd (eq_of_heq (h1.trans h2.symm))
                (fin_ne_add_one_of_two_le (by decide) i)
            · omega
            · omega
            · omega
          · rcases shell_level_mem_fanTri3 hs1 with ⟨rfl, h1⟩ | ⟨_, _⟩ <;>
                rcases shell_level_mem_fanTri3 hs2 with ⟨_, h2⟩ | ⟨_, _⟩
            · exact absurd (eq_of_heq (h1.trans h2.symm))
                (fin_ne_add_one_of_two_le (by decide) i)
            · omega
            · omega
            · omega),
        Set.encard_pair (fun h ↦ by
          have := mem_bridgeTri_radius (h ▸ (by rw [centerTri_def]; simp :
            X7Vertex.center ∈ centerTri i))
          simp at this)]
    have hr_ringS : ∀ (k : ℕ) (j : Fin (shellLen (k + 1))),
        ρ = {.shell (k + 1) j, .shell (k + 1) (j + 1)} →
        (X7.toPreAbstractSimplicialComplex.incidentFacets 2 ρ).encard = 2 := fun k j he ↦ by
      rw [he, incidentFacets_X7_pair (x7RingInnerTri_mem_triangles k j)
        (pair_subset_x7RingInnerTri k j) (tri_mem_bridge (k + 1) j)
        (by rw [bridgeTri_def]; simp)
        (fun T hT hsub ↦ mem_triangles_X7_of_shell_succ_edge hT hsub),
        Set.encard_pair (x7RingInnerTri_ne_bridgeTri k j (k + 1) j)]
    have hr_rad : ∀ (k : ℕ) (i : Fin (shellLen k)) (c : Fin (shellLen (k + 1))),
        ρ = {.shell k i, .shell (k + 1) c} →
        (∃ T₁ T₂, T₁ ∈ triangles X7 ∧ T₂ ∈ triangles X7 ∧ T₁ ≠ T₂ ∧
          {.shell k i, .shell (k + 1) c} ⊆ T₁ ∧ {.shell k i, .shell (k + 1) c} ⊆ T₂ ∧
          ∀ T ∈ triangles X7, {.shell k i, .shell (k + 1) c} ⊆ T → T = T₁ ∨ T = T₂) →
        (X7.toPreAbstractSimplicialComplex.incidentFacets 2 ρ).encard = 2 :=
      fun _ _ _ he ⟨_, _, h1, h2, hne, hs1, hs2, hall⟩ ↦ by
        rw [he, incidentFacets_X7_pair h1 hs1 h2 hs2 hall, Set.encard_pair hne]
    rcases mem_x7Triangles_iff.mp hT₀ with
        ⟨i, rfl⟩ | ⟨k, i, rfl⟩ | ⟨k, i, rfl⟩ | ⟨k, i, rfl⟩ | ⟨k, i, hb, rfl⟩
    · rw [centerTri_def] at hρT₀
      rcases subset_triple_card_two hρT₀ hρ2 with rfl | rfl | rfl
      · exact hr_center i rfl
      · exact hr_center (i + 1) rfl
      · exact hr_ring0 i rfl
    · rw [bridgeTri_def] at hρT₀
      rcases subset_triple_card_two hρT₀ hρ2 with rfl | rfl | rfl
      · cases k with
        | zero => exact hr_ring0 i rfl
        | succ k => exact hr_ringS k i rfl
      · rcases Bool.dichotomy (shellColor k i) with hb | hb
        · refine hr_rad k i (rightBridge k i) rfl ⟨bridgeTri k i, fanTri2 k i,
            tri_mem_bridge k i, tri_mem_fan2 k i, fanTri2_ne_bridgeTri.symm,
            (by rw [bridgeTri_def]; simp),
            (by have hr : rightBridge k i =
                  ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩ := by
                  ext; dsimp; rw [rightBridge_val, hb, stepLen_false]; omega
                rw [hr, fanTri2_def]; simp),
            fun T hT hs ↦ ?_⟩
          have h1 := hs (Finset.mem_insert_self _ _)
          have h2 := hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          rcases mem_triangles_X7_of_radial_edge hT h1 h2 with
              ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, ⟨_, ht⟩ | ⟨hbt, _⟩⟩ | ⟨hbt, _, _⟩
          · exfalso; exact fin_ne_sub_one_of_two_le (by have := seven_le_shellLen k; omega) i
              (rightBridge_injective k (hc.trans (leftBridge_def k i)))
          · exfalso; have := shellColor_rightBridge_eq_false k i
            rw [hc, shellColor_childStart_eq_true] at this; cases this
          · exact ht.symm
          · rw [hbt] at hb; cases hb
          · rw [hbt] at hb; cases hb
        · refine hr_rad k i (rightBridge k i) rfl ⟨bridgeTri k i, fanTri3 k i hb,
            tri_mem_bridge k i, tri_mem_fan3 k i hb, fanTri3_ne_bridgeTri.symm,
            (by rw [bridgeTri_def]; simp),
            (by have hr : rightBridge k i =
                  ⟨childStart k i.1 + 2, childStart_add_two_lt_shellLen k i hb⟩ := by
                  ext; dsimp; rw [rightBridge_val, hb, stepLen_true]; omega
                rw [hr, fanTri3_def]; simp),
            fun T hT hs ↦ ?_⟩
          have h1 := hs (Finset.mem_insert_self _ _)
          have h2 := hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          rcases mem_triangles_X7_of_radial_edge hT h1 h2 with
              ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, _, ht⟩
          · exfalso; exact fin_ne_sub_one_of_two_le (by have := seven_le_shellLen k; omega) i
              (rightBridge_injective k (hc.trans (leftBridge_def k i)))
          · exfalso; have := shellColor_rightBridge_eq_false k i
            rw [hc, shellColor_childStart_eq_true] at this; cases this
          · exfalso; have hv := congrArg Fin.val hc
            rw [rightBridge_val, hb, stepLen_true] at hv; dsimp at hv; omega
          · exact ht.symm
      · refine hr_rad k (i + 1) (rightBridge k i) rfl ⟨_, _, tri_mem_bridge k i,
          tri_mem_fan1 k (i + 1), fanTri1_ne_bridgeTri.symm,
          (by rw [bridgeTri_def]; simp),
          (by have hl : leftBridge k (i + 1) = rightBridge k i := by
                rw [leftBridge_def, add_sub_cancel_right]
              rw [← hl, fanTri1_def]; simp),
          fun T hT hs ↦ ?_⟩
        have h1 := hs (Finset.mem_insert_self _ _)
        have h2 := hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hl : rightBridge k i = leftBridge k (i + 1) := by
          rw [leftBridge_def, add_sub_cancel_right]
        rcases mem_triangles_X7_of_radial_edge hT h1 h2 with
            ⟨_, ht⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hbt, hc, _⟩
        · rwa [add_sub_cancel_right] at ht
        · exfalso; have := shellColor_rightBridge_eq_false k i
          rw [hc, shellColor_childStart_eq_true] at this; cases this
        · exfalso
          rcases Bool.dichotomy (shellColor k (i + 1)) with hcol | hcol
          · have hri : rightBridge k i = rightBridge k (i + 1) := by
              rw [hc]; ext; dsimp; rw [rightBridge_val, hcol, stepLen_false]; omega
            exact fin_ne_add_one_of_two_le (by have := seven_le_shellLen k; omega) i
              (rightBridge_injective k hri)
          · have := shellColor_rightBridge_eq_false k i
            rw [hc, shellColor_childStart_add_one_eq_true k (i + 1) hcol] at this; cases this
        · exfalso
          have hri : rightBridge k i = rightBridge k (i + 1) := by
            rw [hc]; ext; dsimp; rw [rightBridge_val, hbt, stepLen_true]; omega
          exact fin_ne_add_one_of_two_le (by have := seven_le_shellLen k; omega) i
            (rightBridge_injective k hri)
    · rw [fanTri1_def] at hρT₀
      rcases subset_triple_card_two hρT₀ hρ2 with rfl | rfl | rfl
      · refine hr_rad k i (leftBridge k i) rfl ⟨_, _, tri_mem_bridge k (i - 1),
          tri_mem_fan1 k i, fanTri1_ne_bridgeTri.symm,
          (by rw [bridgeTri_def, sub_add_cancel, ← leftBridge_def]; simp),
          (by rw [fanTri1_def]; simp), fun T hT hs ↦ ?_⟩
        have h1 := hs (Finset.mem_insert_self _ _)
        have h2 := hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rcases mem_triangles_X7_of_radial_edge hT h1 h2 with
            ⟨_, ht⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hbt, hc, _⟩
        · exact ht
        · exfalso; have := shellColor_leftBridge_eq_false k i
          rw [hc, shellColor_childStart_eq_true] at this; cases this
        · exfalso
          rcases Bool.dichotomy (shellColor k i) with hcol | hcol
          · have hri : rightBridge k (i - 1) = rightBridge k i := by
              rw [← leftBridge_def, hc]; ext; dsimp; rw [rightBridge_val, hcol, stepLen_false]
              omega
            exact fin_ne_sub_one_of_two_le (by have := seven_le_shellLen k; omega) i
              (rightBridge_injective k hri).symm
          · have := shellColor_leftBridge_eq_false k i
            rw [hc, shellColor_childStart_add_one_eq_true k i hcol] at this; cases this
        · exfalso
          have hri : rightBridge k (i - 1) = rightBridge k i := by
            rw [← leftBridge_def, hc]; ext; dsimp; rw [rightBridge_val, hbt, stepLen_true]; omega
          exact fin_ne_sub_one_of_two_le (by have := seven_le_shellLen k; omega) i
            (rightBridge_injective k hri).symm
      · refine hr_rad k i ⟨childStart k i.1, childStart_lt_shellLen k i⟩ rfl
          ⟨_, _, tri_mem_fan1 k i, tri_mem_fan2 k i, fanTri1_ne_fanTri2,
          (by rw [fanTri1_def]; simp),
          (by rw [fanTri2_def]; simp), fun T hT hs ↦ ?_⟩
        have h1 := hs (Finset.mem_insert_self _ _)
        have h2 := hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rcases mem_triangles_X7_of_radial_edge hT h1 h2 with
            ⟨hc, _⟩ | ⟨_, ht⟩ | ⟨hc, _⟩ | ⟨_, hc, _⟩
        · exfalso; have := shellColor_leftBridge_eq_false k i
          rw [← hc, shellColor_childStart_eq_true] at this; cases this
        · exact ht
        · exfalso; have hv := congrArg Fin.val hc; dsimp at hv; omega
        · exfalso; have hv := congrArg Fin.val hc; dsimp at hv; omega
      · set a := leftBridge k i
        have ha1 : (⟨childStart k i.1, childStart_lt_shellLen k i⟩ : Fin (shellLen (k + 1))) =
            a + 1 := by
          dsimp [a]; rw [leftBridge_eq_childStart_sub_one, sub_add_cancel]
        exact hr_ringS k a (by rw [ha1])
    · rw [fanTri2_def] at hρT₀
      rcases subset_triple_card_two hρT₀ hρ2 with rfl | rfl | rfl
      · refine hr_rad k i ⟨childStart k i.1, childStart_lt_shellLen k i⟩ rfl
          ⟨_, _, tri_mem_fan1 k i, tri_mem_fan2 k i, fanTri1_ne_fanTri2,
          (by rw [fanTri1_def]; simp),
          (by rw [fanTri2_def]; simp), fun T hT hs ↦ ?_⟩
        have h1 := hs (Finset.mem_insert_self _ _)
        have h2 := hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rcases mem_triangles_X7_of_radial_edge hT h1 h2 with
            ⟨hc, _⟩ | ⟨_, ht⟩ | ⟨hc, _⟩ | ⟨_, hc, _⟩
        · exfalso; have := shellColor_leftBridge_eq_false k i
          rw [← hc, shellColor_childStart_eq_true] at this; cases this
        · exact ht
        · exfalso; have hv := congrArg Fin.val hc; dsimp at hv; omega
        · exfalso; have hv := congrArg Fin.val hc; dsimp at hv; omega
      · rcases Bool.dichotomy (shellColor k i) with hb | hb
        · refine hr_rad k i ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩ rfl
            ⟨fanTri2 k i, bridgeTri k i, tri_mem_fan2 k i, tri_mem_bridge k i,
            fanTri2_ne_bridgeTri, (by rw [fanTri2_def]; simp),
            (by have hr : rightBridge k i =
                  ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩ := by
                  ext; dsimp; rw [rightBridge_val, hb, stepLen_false]; omega
                rw [← hr, bridgeTri_def]; simp),
            fun T hT hs ↦ ?_⟩
          have h1 := hs (Finset.mem_insert_self _ _)
          have h2 := hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          rcases mem_triangles_X7_of_radial_edge hT h1 h2 with
              ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, ⟨_, ht⟩ | ⟨hbt, _⟩⟩ | ⟨_, hc, _⟩
          · exfalso
            have hri : rightBridge k (i - 1) = rightBridge k i := by
              rw [← leftBridge_def, ← hc]; ext; dsimp
              rw [rightBridge_val, hb, stepLen_false]; omega
            exact fin_ne_sub_one_of_two_le (by have := seven_le_shellLen k; omega) i
              (rightBridge_injective k hri).symm
          · exfalso; have hv := congrArg Fin.val hc; dsimp at hv; omega
          · exact ht
          · rw [hbt] at hb; cases hb
          · exfalso; have hv := congrArg Fin.val hc; dsimp at hv; omega
        · refine hr_rad k i ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩ rfl
            ⟨fanTri2 k i, fanTri3 k i hb, tri_mem_fan2 k i, tri_mem_fan3 k i hb,
            fanTri2_ne_fanTri3, (by rw [fanTri2_def]; simp), (by rw [fanTri3_def]; simp),
            fun T hT hs ↦ ?_⟩
          have h1 := hs (Finset.mem_insert_self _ _)
          have h2 := hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          rcases mem_triangles_X7_of_radial_edge hT h1 h2 with
              ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, ⟨hbf, _⟩ | ⟨_, ht⟩⟩ | ⟨_, hc, _⟩
          · exfalso; have := shellColor_leftBridge_eq_false k i
            rw [← hc, shellColor_childStart_add_one_eq_true k i hb] at this; cases this
          · exfalso; have hv := congrArg Fin.val hc; dsimp at hv; omega
          · rw [hbf] at hb; cases hb
          · exact ht
          · exfalso; have hv := congrArg Fin.val hc; dsimp at hv; omega
      · set a : Fin (shellLen (k + 1)) := ⟨childStart k i.1, childStart_lt_shellLen k i⟩
        have ha1 : (⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩ :
            Fin (shellLen (k + 1))) = a + 1 :=
          (fin_mk_add_one_eq (childStart_add_one_lt_shellLen k i)).symm
        exact hr_ringS k a (by rw [ha1])
    · rw [fanTri3_def] at hρT₀
      rcases subset_triple_card_two hρT₀ hρ2 with rfl | rfl | rfl
      · refine hr_rad k i ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩ rfl
          ⟨_, _, tri_mem_fan2 k i, tri_mem_fan3 k i hb, fanTri2_ne_fanTri3,
          (by rw [fanTri2_def]; simp),
          (by rw [fanTri3_def]; simp), fun T hT hs ↦ ?_⟩
        have h1 := hs (Finset.mem_insert_self _ _)
        have h2 := hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rcases mem_triangles_X7_of_radial_edge hT h1 h2 with
            ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, ⟨hbf, _⟩ | ⟨_, ht⟩⟩ | ⟨_, hc, _⟩
        · exfalso; have := shellColor_leftBridge_eq_false k i
          rw [← hc, shellColor_childStart_add_one_eq_true k i hb] at this; cases this
        · exfalso; have hv := congrArg Fin.val hc; dsimp at hv; omega
        · rw [hbf] at hb; cases hb
        · exact ht
        · exfalso; have hv := congrArg Fin.val hc; dsimp at hv; omega
      · refine hr_rad k i ⟨childStart k i.1 + 2, childStart_add_two_lt_shellLen k i hb⟩ rfl
          ⟨_, _, tri_mem_fan3 k i hb, tri_mem_bridge k i, fanTri3_ne_bridgeTri,
          (by rw [fanTri3_def]; simp),
          (by have hr : rightBridge k i =
                ⟨childStart k i.1 + 2, childStart_add_two_lt_shellLen k i hb⟩ := by
                ext; dsimp; rw [rightBridge_val, hb, stepLen_true]; omega
              rw [← hr, bridgeTri_def]; simp),
          fun T hT hs ↦ ?_⟩
        have h1 := hs (Finset.mem_insert_self _ _)
        have h2 := hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rcases mem_triangles_X7_of_radial_edge hT h1 h2 with
            ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, hc, ht⟩
        · exfalso
          have hri : rightBridge k i = rightBridge k (i - 1) := by
            rw [← leftBridge_def, ← hc]; ext; dsimp; rw [rightBridge_val, hb, stepLen_true]; omega
          exact fin_ne_sub_one_of_two_le (by have := seven_le_shellLen k; omega) i
            (rightBridge_injective k hri)
        · exfalso; have hv := congrArg Fin.val hc; dsimp at hv; omega
        · exfalso; have hv := congrArg Fin.val hc; dsimp at hv; omega
        · exact ht
      · set a : Fin (shellLen (k + 1)) := ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩
        have ha1 : (⟨childStart k i.1 + 2, childStart_add_two_lt_shellLen k i hb⟩ :
            Fin (shellLen (k + 1))) = a + 1 :=
          (fin_mk_add_one_eq (childStart_add_two_lt_shellLen k i hb)).symm
        exact hr_ringS k a (by rw [ha1])

/-- Every edge (`1`-simplex) of `X7` lies in `2` triangles (`ncard = 2`). -/
theorem X7_edge_incidentFacets_ncard ⦃ρ : Finset X7Vertex⦄
    (hρ : X7.toPreAbstractSimplicialComplex.IsRidge 2 ρ) :
    (X7.toPreAbstractSimplicialComplex.incidentFacets 2 ρ).ncard = 2 := by
  rw [Set.ncard_def, X7_edge_incidentFacets_encard hρ]; rfl

/-! ### 2. Closed Weak Pseudomanifold and Strong Pseudomanifold `X7` -/

private lemma X7_isPure : X7.toPreAbstractSimplicialComplex.IsPure 2 := by
  rw [PreAbstractSimplicialComplex.isPure_iff]
  intro σ hσ
  obtain ⟨_, ⟨v, rfl⟩ | ⟨T, hT, hsub⟩⟩ := hσ
  · rcases v with _ | ⟨k, i⟩
    · have ht := tri_mem_center 0
      exact ⟨centerTri 0, ht.1, by rw [centerTri_def]; simp, ht.2⟩
    · have ht := tri_mem_bridge k i
      exact ⟨bridgeTri k i, ht.1, by rw [bridgeTri_def]; simp, ht.2⟩
  · have ht := mem_triangles_X7_iff.mpr hT
    exact ⟨T, ht.1, hsub, ht.2⟩

/-- `X7` is a closed weak $2$-pseudomanifold. -/
theorem X7_isClosedWeakPseudomanifold : X7.IsClosedWeakPseudomanifold 2 := by
  rw [AbstractSimplicialComplex.isClosedWeakPseudomanifold_iff,
    AbstractSimplicialComplex.isWeakPseudomanifold_iff,
    PreAbstractSimplicialComplex.isWeakPseudomanifold_iff,
    AbstractSimplicialComplex.pseudomanifoldBoundary_def,
    PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff]
  refine ⟨⟨X7_isPure, fun ρ hρ ↦ le_of_eq (X7_edge_incidentFacets_encard hρ)⟩, fun ρ hρ ↦ ?_⟩
  rw [PreAbstractSimplicialComplex.isBoundaryRidge_iff] at hρ
  have h2 := X7_edge_incidentFacets_encard hρ.1
  rw [h2] at hρ
  exact absurd hρ.2 (by decide)

private abbrev X7Facet :=
  {σ : Finset X7Vertex // σ ∈ X7.toPreAbstractSimplicialComplex ∧ σ.card = 3}

private def mkX7Facet {T : Finset X7Vertex} (hT : T ∈ triangles X7) : X7Facet :=
  ⟨T, hT.1, hT.2⟩

private lemma gallery_step {T₁ T₂ : Finset X7Vertex}
    (h1 : T₁ ∈ triangles X7) (h2 : T₂ ∈ triangles X7) {e : Finset X7Vertex}
    (hne : T₁ ≠ T₂) (he1 : e ⊆ T₁) (he2 : e ⊆ T₂) (hec : e.card = 2) :
    Relation.ReflTransGen
      (fun τ₁ τ₂ : X7Facet ↦ PreAbstractSimplicialComplex.RidgeAdjacent 2 τ₁.1 τ₂.1)
      (mkX7Facet h1) (mkX7Facet h2) := by
  refine Relation.ReflTransGen.single ?_
  rw [PreAbstractSimplicialComplex.ridgeAdjacent_iff_card_inter]
  dsimp only [mkX7Facet]
  refine ⟨hne, le_antisymm ?_ (hec ▸ Finset.card_le_card (Finset.subset_inter he1 he2))⟩
  have hsub : T₁ ∩ T₂ ⊂ T₁ := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.inter_subset_left, fun heq ↦ hne (Finset.eq_of_subset_of_card_le
      (heq ▸ Finset.inter_subset_right) (by rw [h1.2, h2.2]))⟩
  have hlt := Finset.card_lt_card hsub
  rw [h1.2] at hlt; omega

private lemma centerTri_gallery (n : ℕ) (hn : n < shellLen 0) :
    Relation.ReflTransGen
      (fun τ₁ τ₂ : X7Facet ↦ PreAbstractSimplicialComplex.RidgeAdjacent 2 τ₁.1 τ₂.1)
      (mkX7Facet (tri_mem_center ⟨n, hn⟩)) (mkX7Facet (tri_mem_center 0)) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    let a : Fin (shellLen 0) := ⟨n, by omega⟩
    have ha1 : a + 1 = ⟨n + 1, hn⟩ := by
      ext
      change (n + 1 % 7) % 7 = n + 1
      have hn7 : n + 1 < 7 := by rw [shellLen_zero] at hn; exact hn
      omega
    have hstep : Relation.ReflTransGen
        (fun τ₁ τ₂ : X7Facet ↦ PreAbstractSimplicialComplex.RidgeAdjacent 2 τ₁.1 τ₂.1)
        (mkX7Facet (tri_mem_center ⟨n + 1, hn⟩)) (mkX7Facet (tri_mem_center a)) := by
      refine gallery_step _ _ (fun h ↦ fin_ne_add_one_of_two_le (by decide) a
        (centerTri_inj (by rw [ha1]; exact h.symm)))
        (e := {.center, .shell 0 ⟨n + 1, hn⟩}) ?_ ?_ (Finset.card_pair (by simp))
      · rw [centerTri_def]; simp
      · rw [← ha1, centerTri_def]; simp
    exact hstep.trans (ih (by omega))

private lemma fanTri1_to_bridge (k : ℕ) (i : Fin (shellLen k)) :
    Relation.ReflTransGen
      (fun τ₁ τ₂ : X7Facet ↦ PreAbstractSimplicialComplex.RidgeAdjacent 2 τ₁.1 τ₂.1)
      (mkX7Facet (tri_mem_fan1 k i)) (mkX7Facet (tri_mem_bridge k (i - 1))) := by
  refine gallery_step _ _ fanTri1_ne_bridgeTri
    (e := {.shell k i, .shell (k + 1) (leftBridge k i)}) ?_ ?_ (Finset.card_pair (by simp))
  · rw [fanTri1_def]; simp
  · rw [bridgeTri_def, sub_add_cancel, leftBridge_def]; simp

private lemma fanTri2_to_fanTri1 (k : ℕ) (i : Fin (shellLen k)) :
    Relation.ReflTransGen
      (fun τ₁ τ₂ : X7Facet ↦ PreAbstractSimplicialComplex.RidgeAdjacent 2 τ₁.1 τ₂.1)
      (mkX7Facet (tri_mem_fan2 k i)) (mkX7Facet (tri_mem_fan1 k i)) := by
  refine gallery_step _ _ fanTri1_ne_fanTri2.symm
    (e := {.shell k i, .shell (k + 1) ⟨childStart k i.1, childStart_lt_shellLen k i⟩})
    ?_ ?_ (Finset.card_pair (by simp))
  · rw [fanTri2_def]; simp
  · rw [fanTri1_def]; simp

private lemma fanTri3_to_fanTri2 (k : ℕ) (i : Fin (shellLen k))
    (hb : shellColor k i = true) :
    Relation.ReflTransGen
      (fun τ₁ τ₂ : X7Facet ↦ PreAbstractSimplicialComplex.RidgeAdjacent 2 τ₁.1 τ₂.1)
      (mkX7Facet (tri_mem_fan3 k i hb)) (mkX7Facet (tri_mem_fan2 k i)) := by
  refine gallery_step _ _ fanTri2_ne_fanTri3.symm
    (e := {.shell k i, .shell (k + 1) ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩})
    ?_ ?_ (Finset.card_pair (by simp))
  · rw [fanTri3_def]; simp
  · rw [fanTri2_def]; simp

private lemma bridgeTri_to_center (k : ℕ) (i : Fin (shellLen k)) :
    Relation.ReflTransGen
      (fun τ₁ τ₂ : X7Facet ↦ PreAbstractSimplicialComplex.RidgeAdjacent 2 τ₁.1 τ₂.1)
      (mkX7Facet (tri_mem_bridge k i)) (mkX7Facet (tri_mem_center 0)) := by
  induction k with
  | zero =>
    have hstep : Relation.ReflTransGen
        (fun τ₁ τ₂ : X7Facet ↦ PreAbstractSimplicialComplex.RidgeAdjacent 2 τ₁.1 τ₂.1)
        (mkX7Facet (tri_mem_bridge 0 i)) (mkX7Facet (tri_mem_center i)) := by
      refine gallery_step _ _ (fun h ↦ by
          have := mem_bridgeTri_radius (h.symm ▸ (by rw [centerTri_def]; simp :
            X7Vertex.center ∈ centerTri i))
          simp at this)
        (e := {.shell 0 i, .shell 0 (i + 1)}) ?_ ?_
        (Finset.card_pair (shell_ne_of_ne (fin_ne_add_one_of_two_le (by decide) i)))
      · rw [bridgeTri_def]; simp
      · rw [centerTri_def]; simp
    exact hstep.trans (centerTri_gallery i.1 i.2)
  | succ k ih =>
    have hstep : Relation.ReflTransGen
        (fun τ₁ τ₂ : X7Facet ↦ PreAbstractSimplicialComplex.RidgeAdjacent 2 τ₁.1 τ₂.1)
        (mkX7Facet (tri_mem_bridge (k + 1) i))
        (mkX7Facet (x7RingInnerTri_mem_triangles k i)) :=
      gallery_step _ _ (x7RingInnerTri_ne_bridgeTri k i (k + 1) i).symm
        (e := {.shell (k + 1) i, .shell (k + 1) (i + 1)})
        (by rw [bridgeTri_def]; simp)
        (pair_subset_x7RingInnerTri k i)
        (Finset.card_pair (shell_ne_of_ne
          (fin_ne_add_one_of_two_le (by have := fourteen_le_shellLen_succ k; omega) i)))
    have hr : Relation.ReflTransGen
        (fun τ₁ τ₂ : X7Facet ↦ PreAbstractSimplicialComplex.RidgeAdjacent 2 τ₁.1 τ₂.1)
        (mkX7Facet (x7RingInnerTri_mem_triangles k i)) (mkX7Facet (tri_mem_center 0)) := by
      rcases x7RingInnerTri_eq_cases k i with heq | heq | ⟨hb, heq⟩
      · have hmk : mkX7Facet (x7RingInnerTri_mem_triangles k i) =
            mkX7Facet (tri_mem_fan1 k (shellParent k i + 1)) := Subtype.ext heq
        rw [hmk]; exact (fanTri1_to_bridge k _).trans (ih _)
      · have hmk : mkX7Facet (x7RingInnerTri_mem_triangles k i) =
            mkX7Facet (tri_mem_fan2 k (shellParent k i)) := Subtype.ext heq
        rw [hmk]; exact ((fanTri2_to_fanTri1 k _).trans (fanTri1_to_bridge k _)).trans (ih _)
      · have hmk : mkX7Facet (x7RingInnerTri_mem_triangles k i) =
            mkX7Facet (tri_mem_fan3 k (shellParent k i) hb) := Subtype.ext heq
        rw [hmk]
        exact (((fanTri3_to_fanTri2 k _ hb).trans (fanTri2_to_fanTri1 k _)).trans
          (fanTri1_to_bridge k _)).trans (ih _)
    exact hstep.trans hr

private lemma facet_to_center (σ : X7Facet) :
    Relation.ReflTransGen
      (fun τ₁ τ₂ : X7Facet ↦ PreAbstractSimplicialComplex.RidgeAdjacent 2 τ₁.1 τ₂.1)
      σ (mkX7Facet (tri_mem_center 0)) := by
  obtain ⟨T, hTX, hTc⟩ := σ
  have hT : T ∈ triangles X7 := ⟨hTX, hTc⟩
  rcases mem_x7Triangles_iff.mp (mem_triangles_X7_iff.mp hT) with
      ⟨i, rfl⟩ | ⟨k, i, rfl⟩ | ⟨k, i, rfl⟩ | ⟨k, i, rfl⟩ | ⟨k, i, hb, rfl⟩
  · exact centerTri_gallery i.1 i.2
  · exact bridgeTri_to_center k i
  · exact (fanTri1_to_bridge k i).trans (bridgeTri_to_center k (i - 1))
  · exact ((fanTri2_to_fanTri1 k i).trans (fanTri1_to_bridge k i)).trans
      (bridgeTri_to_center k (i - 1))
  · exact (((fanTri3_to_fanTri2 k i hb).trans (fanTri2_to_fanTri1 k i)).trans
      (fanTri1_to_bridge k i)).trans (bridgeTri_to_center k (i - 1))

private lemma gallery_symm {a b : X7Facet}
    (h : Relation.ReflTransGen
      (fun τ₁ τ₂ : X7Facet ↦ PreAbstractSimplicialComplex.RidgeAdjacent 2 τ₁.1 τ₂.1) a b) :
    Relation.ReflTransGen
      (fun τ₁ τ₂ : X7Facet ↦ PreAbstractSimplicialComplex.RidgeAdjacent 2 τ₁.1 τ₂.1) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.trans
      (r := fun τ₁ τ₂ : X7Facet ↦ PreAbstractSimplicialComplex.RidgeAdjacent 2 τ₁.1 τ₂.1)
      (Relation.ReflTransGen.single hstep.symm) ih

/-- `X7` is a (strong) $2$-pseudomanifold. -/
theorem X7_isPseudomanifold : X7.IsPseudomanifold 2 := by
  rw [AbstractSimplicialComplex.isPseudomanifold_iff,
    PreAbstractSimplicialComplex.isPseudomanifold_iff]
  refine ⟨AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp
    (AbstractSimplicialComplex.isClosedWeakPseudomanifold_iff.mp
      X7_isClosedWeakPseudomanifold).1, fun σ₁ σ₂ ↦ ?_⟩
  exact (facet_to_center σ₁).trans (gallery_symm (facet_to_center σ₂))

/-- `X7` contains infinitely many triangles. -/
theorem X7_triangles_infinite : (triangles X7).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ bridgeTri k 0)
    (fun _ _ h ↦ (bridgeTri_inj h).1)
    (fun k ↦ tri_mem_bridge k 0)

end Papers.arxiv_2404_04389
