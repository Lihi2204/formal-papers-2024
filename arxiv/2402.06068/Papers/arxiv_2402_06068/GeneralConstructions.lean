module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diane Castonguay, Elisângela S. Dias,
   Fernanda N. Mesquita, Julliano R. Nascimento, "Computing a 3-role assignment is
   polynomial-time solvable on complementary prisms", arXiv:2402.06068 (v1),
   https://arxiv.org/abs/2402.06068v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06068.Defs
public import PaperLib.Combinatorics.Caterpillar.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# General Constructions of Three-Role Assignments on Complementary Prisms

Establishes sufficient structural conditions under which the complementary prism
`complementaryPrism G` of a simple graph `G` admits an explicit `roleGraph3₂`- or `roleGraph3₄`-role
assignment under standard Lean axioms:

* `hasRoleAssignment_clique_union_star` and `hasRoleAssignment_completeGraph_sum_starGraph`:
  disjoint union of a nonempty clique and a nontrivial star admits a `roleGraph3₂`-role assignment.
* `hasRoleAssignment_of_maximal_clique`: a maximal clique `C` whose vertices each have an external
  neighbor and whose complement has neither isolated nor universal vertices inside `Cᶜ` yields a
  `roleGraph3₄`-role assignment.
* `hasRoleAssignment_of_leaf_independent_neighborhood`: a leaf `f` adjacent to `d` with
  `G.neighborSet d` independent and containing a non-leaf `a` such that `V ≠ N_G[a] ∪ {f}` yields a
  `roleGraph3₄`-role assignment.
* `hasRoleAssignment_of_nested_independent_neighborhood`, together with the concrete 7-vertex
  witness `nestedNeighborhoodWitnessGraph`,
  `not_cliqueFree_three_and_nested_hypotheses_nestedNeighborhoodWitnessGraph`, and explicit
  `roleGraph3₄`-role assignment `isRoleAssignment_nestedNeighborhoodWitnessGraph_roleGraph3₄`
  (`hasRoleAssignment_nestedNeighborhoodWitnessGraph_roleGraph3₄`): non-adjacent non-isolated
  vertices `a₀, b₀` with `G.neighborSet a₀` independent, `G.neighborSet b₀ ⊂ G.neighborSet a₀`,
  and `V ≠ N_G[a₀] ∪ {b₀}` yield a `roleGraph3₄`-role assignment via a minimum-degree witness
  choice.
* `hasRoleAssignment_of_triangleFree_cover_six` and `hasRoleAssignment_of_triangleFree_six`:
  triangle-free graphs on at least `6` vertices with two non-adjacent vertices sharing a common
  neighbor, having an asymmetric neighbor, and not exhausting `V` by `N_G[a] ∪ {b}` admit a
  `roleGraph3₄`-role assignment.

## Source correspondence

Corresponds to `prisma_polinimial-dmtcs.tex` (`arXiv:2402.06068v1`,
Section 4 "General results", Lemmas 4.1, 4.2, 4.3, 4.4, Figure 4 (`Lema_5_21.eps`), Lemma 4.5,
and Lemma 4.6).
-/

public section

namespace Papers.arxiv_2402_06068

open SimpleGraph

/-! ### Role-Graph Verification Helpers -/

section Helpers

private lemma complementaryPrism_adj_swap {V : Type*} (G : SimpleGraph V) (v : V ⊕ V) :
    (complementaryPrism G).Adj v v.swap := by
  cases v <;> simp

private lemma roleGraph3₂_adj_iff_simple (x y : Fin 3) :
    roleGraph3₂.Adj x y ↔ (x = 0 → y = 1) ∧ (y = 0 → x = 1) ∧ ¬ (x = 1 ∧ y = 1) := by
  rw [roleGraph3₂_adj]
  revert x y; decide

private lemma roleGraph3₄_adj_iff_simple (x y : Fin 3) :
    roleGraph3₄.Adj x y ↔ (x = 0 → y = 1) ∧ (y = 0 → x = 1) := by
  rw [roleGraph3₄_adj]
  revert x y; decide

/-- Neighbor-witness criterion for `IsRoleAssignment (complementaryPrism G) roleGraph3₂ p`. -/
private lemma isRoleAssignment_roleGraph3₂_of_witnesses {V : Type*} {G : SimpleGraph V}
    {p : V ⊕ V → Fin 3} (hex0 : ∃ v, p v = 0)
    (h0 : ∀ u v, (complementaryPrism G).Adj u v → p u = 0 → p v = 1)
    (h1_indep : ∀ u v, (complementaryPrism G).Adj u v → p u = 1 → p v ≠ 1)
    (h1 : ∀ v, p v = 1 →
      (∃ u, (complementaryPrism G).Adj v u ∧ p u = 0) ∧
      (∃ u, (complementaryPrism G).Adj v u ∧ p u = 2))
    (h2 : ∀ v, p v = 2 →
      (∃ u, (complementaryPrism G).Adj v u ∧ p u = 1) ∧
      (∃ u, (complementaryPrism G).Adj v u ∧ p u = 2)) :
    IsRoleAssignment (complementaryPrism G) roleGraph3₂ p := by
  obtain ⟨v₀, hv₀⟩ := hex0
  have hv₁ : p v₀.swap = 1 := h0 v₀ v₀.swap (complementaryPrism_adj_swap G v₀) hv₀
  obtain ⟨v₂, _, hv₂⟩ := (h1 v₀.swap hv₁).2
  refine isRoleAssignment_iff_forall.mpr ⟨fun w ↦ ?_, fun u v huv ↦ ?_, fun v w hr ↦ ?_⟩
  · fin_cases w; exacts [⟨v₀, hv₀⟩, ⟨v₀.swap, hv₁⟩, ⟨v₂, hv₂⟩]
  · rw [roleGraph3₂_adj_iff_simple]
    exact ⟨h0 u v huv, h0 v u huv.symm, fun ⟨hu, hv⟩ ↦ h1_indep u v huv hu hv⟩
  · obtain ⟨r, hr_eq⟩ : ∃ r, p v = r := ⟨p v, rfl⟩
    rw [hr_eq] at hr
    fin_cases r <;> fin_cases w
    · simp [roleGraph3₂_adj] at hr
    · exact ⟨v.swap, complementaryPrism_adj_swap G v,
        h0 v v.swap (complementaryPrism_adj_swap G v) hr_eq⟩
    · simp [roleGraph3₂_adj] at hr
    · exact (h1 v hr_eq).1
    · simp [roleGraph3₂_adj] at hr
    · exact (h1 v hr_eq).2
    · simp [roleGraph3₂_adj] at hr
    · exact (h2 v hr_eq).1
    · exact (h2 v hr_eq).2

/-- Neighbor-witness criterion for `IsRoleAssignment (complementaryPrism G) roleGraph3₄ p`. -/
private lemma isRoleAssignment_roleGraph3₄_of_witnesses {V : Type*} {G : SimpleGraph V}
    {p : V ⊕ V → Fin 3} (hex0 : ∃ v, p v = 0)
    (h0 : ∀ u v, (complementaryPrism G).Adj u v → p u = 0 → p v = 1)
    (h1 : ∀ v, p v = 1 →
      (∃ u, (complementaryPrism G).Adj v u ∧ p u = 0) ∧
      (∃ u, (complementaryPrism G).Adj v u ∧ p u = 1) ∧
      (∃ u, (complementaryPrism G).Adj v u ∧ p u = 2))
    (h2 : ∀ v, p v = 2 →
      (∃ u, (complementaryPrism G).Adj v u ∧ p u = 1) ∧
      (∃ u, (complementaryPrism G).Adj v u ∧ p u = 2)) :
    IsRoleAssignment (complementaryPrism G) roleGraph3₄ p := by
  obtain ⟨v₀, hv₀⟩ := hex0
  have hv₁ : p v₀.swap = 1 := h0 v₀ v₀.swap (complementaryPrism_adj_swap G v₀) hv₀
  obtain ⟨v₂, _, hv₂⟩ := (h1 v₀.swap hv₁).2.2
  refine isRoleAssignment_iff_forall.mpr ⟨fun w ↦ ?_, fun u v huv ↦ ?_, fun v w hr ↦ ?_⟩
  · fin_cases w; exacts [⟨v₀, hv₀⟩, ⟨v₀.swap, hv₁⟩, ⟨v₂, hv₂⟩]
  · rw [roleGraph3₄_adj_iff_simple]
    exact ⟨h0 u v huv, h0 v u huv.symm⟩
  · obtain ⟨r, hr_eq⟩ : ∃ r, p v = r := ⟨p v, rfl⟩
    rw [hr_eq] at hr
    fin_cases r <;> fin_cases w
    · simp [roleGraph3₄_adj] at hr
    · exact ⟨v.swap, complementaryPrism_adj_swap G v,
        h0 v v.swap (complementaryPrism_adj_swap G v) hr_eq⟩
    · simp [roleGraph3₄_adj] at hr
    · exact (h1 v hr_eq).1
    · exact (h1 v hr_eq).2.1
    · exact (h1 v hr_eq).2.2
    · simp [roleGraph3₄_adj] at hr
    · exact (h2 v hr_eq).1
    · exact (h2 v hr_eq).2

private lemma exists_adj_ne_of_not_isIsolated_of_not_isLeaf {V : Type*} {G : SimpleGraph V}
    {x : V} (hiso : ¬ G.IsIsolated x) (hleaf : ¬ G.IsLeaf x) (z : V) :
    ∃ y : V, G.Adj x y ∧ y ≠ z := by
  obtain ⟨y₁, hy₁⟩ := exists_adj_iff_not_isIsolated.mpr hiso
  by_cases hy₁z : y₁ = z
  · subst y₁
    by_contra hnone
    push Not at hnone
    exact hleaf ⟨z, hy₁, hnone⟩
  · exact ⟨y₁, hy₁, hy₁z⟩

private lemma not_adj_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (htri : G.CliqueFree 3) {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z) :
    ¬ G.Adj y z := by
  classical
  exact fun hyz ↦ htri {x, y, z} (G.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)

/-- Shared three-way `roleGraph3₄`-assignment template underlying the leaf, nested-neighborhood,
and triangle-free constructions: on `G`, `G_0 ∪ I` receives role `0`, `{a} ∪ B` receives role `1`,
and the rest role `2`; on `Gᶜ`, `{a}` receives role `0`, `(N_G[a])ᶜ` receives role `1`, and
`N_G(a)` receives role `2`. -/
private lemma hasRoleAssignment_of_template3₄ {V : Type*} (G : SimpleGraph V)
    {I B : Set V} {a b₀ u_a v_a w : V}
    (hb₀I : b₀ ∈ I) (hv_aB : v_a ∈ B) (hav_a : G.Adj a v_a)
    (hau_a : G.Adj a u_a) (hu_aI : u_a ∉ I) (hu_aB : u_a ∉ B)
    (hwa : w ≠ a) (hnaw : ¬ G.Adj a w) (hwb₀ : w ≠ b₀) (hnb₀w : ¬ G.Adj b₀ w)
    (hB_disj : ∀ x ∈ B, ¬ G.IsIsolated x ∧ x ∉ I)
    (hI_to_B : ∀ x ∈ I, ∀ y, G.Adj x y → y ∈ B)
    (hI_not_adj_a : ∀ x ∈ I, x ≠ a ∧ ¬ G.Adj a x)
    (hI_not_adj_b₀ : ∀ x ∈ I, x ≠ b₀ → ¬ G.Adj x b₀)
    (hI_not_adj_u_a : ∀ x ∈ I, ¬ G.Adj x u_a)
    (hB_from_I : ∀ x ∈ B, ∃ z ∈ I, G.Adj x z)
    (hB_step : ∀ x ∈ B, ¬ G.Adj a x →
      (∃ y, G.Adj x y ∧ y ∉ I ∧ y ≠ a ∧ y ∉ B) ∧
      (∃ z, G.Adj a z ∧ x ≠ z ∧ ¬ G.Adj x z))
    (hB_compl_a : ∀ x ∈ B, G.Adj a x → ∃ z, G.Adj a z ∧ x ≠ z ∧ ¬ G.Adj x z)
    (hout_step : ∀ x, ¬ G.IsIsolated x → x ∉ I → x ≠ a → x ∉ B → ¬ G.Adj a x →
      ∃ y, G.Adj x y ∧ y ∉ I ∧ y ≠ a ∧ y ∉ B) :
    HasRoleAssignment (complementaryPrism G) roleGraph3₄ := by
  classical
  have ha_niso : ¬ G.IsIsolated a := fun h ↦ h v_a hav_a
  have haI : a ∉ I := fun h ↦ (hI_not_adj_a a h).1 rfl
  have hu_a_niso : ¬ G.IsIsolated u_a := fun h ↦ h a hau_a.symm
  have hu_a_ne_a : u_a ≠ a := G.ne_of_adj hau_a.symm
  let pL : V → Fin 3 := fun x ↦
    if G.IsIsolated x ∨ x ∈ I then 0 else if x = a ∨ x ∈ B then 1 else 2
  let pR : V → Fin 3 := fun x ↦ if x = a then 0 else if ¬ G.Adj a x then 1 else 2
  let p : V ⊕ V → Fin 3 := Sum.elim pL pR
  have hpL0 : ∀ x, pL x = 0 ↔ G.IsIsolated x ∨ x ∈ I := fun x ↦ by
    by_cases h1 : G.IsIsolated x ∨ x ∈ I <;> by_cases h2 : x = a ∨ x ∈ B <;> simp [pL, h1, h2]
  have hpL1 : ∀ x, pL x = 1 ↔ ¬ (G.IsIsolated x ∨ x ∈ I) ∧ (x = a ∨ x ∈ B) := fun x ↦ by
    by_cases h1 : G.IsIsolated x ∨ x ∈ I <;> by_cases h2 : x = a ∨ x ∈ B <;> simp [pL, h1, h2]
  have hpL2 : ∀ x, pL x = 2 ↔ ¬ (G.IsIsolated x ∨ x ∈ I) ∧ ¬ (x = a ∨ x ∈ B) := fun x ↦ by
    by_cases h1 : G.IsIsolated x ∨ x ∈ I <;> by_cases h2 : x = a ∨ x ∈ B <;> simp [pL, h1, h2]
  have hpR0 : ∀ x, pR x = 0 ↔ x = a := fun x ↦ by
    by_cases h1 : x = a <;> by_cases h2 : G.Adj a x <;> simp [pR, h1, h2]
  have hpR1 : ∀ x, pR x = 1 ↔ x ≠ a ∧ ¬ G.Adj a x := fun x ↦ by
    by_cases h1 : x = a <;> by_cases h2 : G.Adj a x <;> simp [pR, h1, h2]
  have hpR2 : ∀ x, pR x = 2 ↔ G.Adj a x := fun x ↦ by
    by_cases h1 : x = a
    · subst x; simp [pR]
    · by_cases h2 : G.Adj a x <;> simp [pR, h1, h2]
  have hpL_a : pL a = 1 := (hpL1 a).mpr ⟨not_or.mpr ⟨ha_niso, haI⟩, Or.inl rfl⟩
  have hpL_B : ∀ x ∈ B, pL x = 1 := fun x hx ↦
    (hpL1 x).mpr ⟨not_or.mpr (hB_disj x hx), Or.inr hx⟩
  have hpR_b₀ : pR b₀ = 1 := (hpR1 b₀).mpr (hI_not_adj_a b₀ hb₀I)
  have hpR_u_a : pR u_a = 2 := (hpR2 u_a).mpr hau_a
  refine ⟨p, isRoleAssignment_roleGraph3₄_of_witnesses ⟨.inr a, (hpR0 a).mpr rfl⟩ ?_ ?_ ?_⟩
  · rintro (x | x) (y | y) huv hu
    · rcases (hpL0 x).mp hu with hiso | hxI
      · exact absurd huv (hiso y)
      · exact hpL_B y (hI_to_B x hxI y huv)
    · obtain rfl : x = y := huv
      rcases (hpL0 x).mp hu with hiso | hxI
      · exact (hpR1 x).mpr ⟨fun h ↦ ha_niso (h ▸ hiso), fun h ↦ hiso a h.symm⟩
      · exact (hpR1 x).mpr (hI_not_adj_a x hxI)
    · obtain rfl : x = y := huv
      have hxa : x = a := (hpR0 x).mp hu
      subst x; exact hpL_a
    · have hxa : x = a := (hpR0 x).mp hu
      subst x
      simp only [complementaryPrism_adj_inr_inr, compl_adj] at huv
      exact (hpR1 y).mpr ⟨huv.1.symm, huv.2⟩
  · rintro (x | x) hv
    · obtain ⟨_, hx_aB⟩ := (hpL1 x).mp hv
      by_cases hxa : x = a
      · subst x
        exact ⟨⟨.inr a, rfl, (hpR0 a).mpr rfl⟩, ⟨.inl v_a, hav_a, hpL_B v_a hv_aB⟩,
          ⟨.inl u_a, hau_a, (hpL2 u_a).mpr ⟨not_or.mpr ⟨hu_a_niso, hu_aI⟩,
            not_or.mpr ⟨hu_a_ne_a, hu_aB⟩⟩⟩⟩
      · have hxB : x ∈ B := hx_aB.resolve_left hxa
        obtain ⟨z, hzI, hxz⟩ := hB_from_I x hxB
        refine ⟨⟨.inl z, hxz, (hpL0 z).mpr (Or.inr hzI)⟩, ?_⟩
        by_cases hax : G.Adj a x
        · exact ⟨⟨.inl a, hax.symm, hpL_a⟩, ⟨.inr x, rfl, (hpR2 x).mpr hax⟩⟩
        · obtain ⟨y, hxy, hyI, hya, hyB⟩ := (hB_step x hxB hax).1
          exact ⟨⟨.inr x, rfl, (hpR1 x).mpr ⟨hxa, hax⟩⟩,
            ⟨.inl y, hxy, (hpL2 y).mpr ⟨not_or.mpr ⟨fun h ↦ h x hxy.symm, hyI⟩,
              not_or.mpr ⟨hya, hyB⟩⟩⟩⟩
    · obtain ⟨hxa, hnax⟩ := (hpR1 x).mp hv
      refine ⟨⟨.inr a, ⟨hxa, fun h ↦ hnax h.symm⟩, (hpR0 a).mpr rfl⟩, ?_⟩
      by_cases hxb₀ : x = b₀
      · subst x
        exact ⟨⟨.inr w, ⟨hwb₀.symm, hnb₀w⟩, (hpR1 w).mpr ⟨hwa, hnaw⟩⟩,
          ⟨.inr u_a, ⟨fun h ↦ hu_aI (h ▸ hb₀I), hI_not_adj_u_a b₀ hb₀I⟩, hpR_u_a⟩⟩
      · by_cases hx0I : G.IsIsolated x ∨ x ∈ I
        · rcases hx0I with hiso | hxI
          · exact ⟨⟨.inr b₀, ⟨hxb₀, hiso b₀⟩, hpR_b₀⟩,
              ⟨.inr u_a, ⟨fun h ↦ hu_a_niso (h ▸ hiso), hiso u_a⟩, hpR_u_a⟩⟩
          · exact ⟨⟨.inr b₀, ⟨hxb₀, hI_not_adj_b₀ x hxI hxb₀⟩, hpR_b₀⟩,
              ⟨.inr u_a, ⟨fun h ↦ hu_aI (h ▸ hxI), hI_not_adj_u_a x hxI⟩, hpR_u_a⟩⟩
        · by_cases hxB : x ∈ B
          · obtain ⟨z, haz, hxz_ne, hnxz⟩ := (hB_step x hxB hnax).2
            exact ⟨⟨.inl x, rfl, hpL_B x hxB⟩, ⟨.inr z, ⟨hxz_ne, hnxz⟩, (hpR2 z).mpr haz⟩⟩
          · exact ⟨⟨.inr b₀, ⟨hxb₀, fun h ↦ hxB (hI_to_B b₀ hb₀I x h.symm)⟩, hpR_b₀⟩,
              ⟨.inl x, rfl, (hpL2 x).mpr ⟨hx0I, not_or.mpr ⟨hxa, hxB⟩⟩⟩⟩
  · rintro (x | x) hv
    · obtain ⟨hx0I, hx_aB⟩ := (hpL2 x).mp hv
      obtain ⟨hniso, hxI⟩ := not_or.mp hx0I
      obtain ⟨hxa, hxB⟩ := not_or.mp hx_aB
      by_cases hax : G.Adj a x
      · exact ⟨⟨.inl a, hax.symm, hpL_a⟩, ⟨.inr x, rfl, (hpR2 x).mpr hax⟩⟩
      · obtain ⟨y, hxy, hyI, hya, hyB⟩ := hout_step x hniso hxI hxa hxB hax
        exact ⟨⟨.inr x, rfl, (hpR1 x).mpr ⟨hxa, hax⟩⟩,
          ⟨.inl y, hxy, (hpL2 y).mpr ⟨not_or.mpr ⟨fun h ↦ h x hxy.symm, hyI⟩,
            not_or.mpr ⟨hya, hyB⟩⟩⟩⟩
    · have hax : G.Adj a x := (hpR2 x).mp hv
      have hxa : x ≠ a := G.ne_of_adj hax.symm
      by_cases hxB : x ∈ B
      · obtain ⟨z, haz, hxz_ne, hnxz⟩ := hB_compl_a x hxB hax
        exact ⟨⟨.inl x, rfl, hpL_B x hxB⟩, ⟨.inr z, ⟨hxz_ne, hnxz⟩, (hpR2 z).mpr haz⟩⟩
      · have hxb₀ : x ≠ b₀ := fun h ↦ (hI_not_adj_a b₀ hb₀I).2 (h ▸ hax)
        have hnxb₀ : ¬ G.Adj x b₀ := fun h ↦ hxB (hI_to_B b₀ hb₀I x h.symm)
        have hx_niso : ¬ G.IsIsolated x := fun h ↦ h a hax.symm
        have hxI : x ∉ I := fun hxI ↦ (hI_not_adj_a x hxI).2 hax
        exact ⟨⟨.inr b₀, ⟨hxb₀, hnxb₀⟩, hpR_b₀⟩,
          ⟨.inl x, rfl, (hpL2 x).mpr ⟨not_or.mpr ⟨hx_niso, hxI⟩, not_or.mpr ⟨hxa, hxB⟩⟩⟩⟩

end Helpers

/-! ### Clique Union Star (`roleGraph3₂`) -/

section CliqueUnionStar

/-- If `G : SimpleGraph V` decomposes into a nonempty clique `K` and a disjoint star `{u₀} ∪ L`
with `L` nonempty and no edges between `K` and `{u₀} ∪ L`, then `complementaryPrism G` admits a
`roleGraph3₂`-role assignment. -/
theorem hasRoleAssignment_clique_union_star {V : Type*} (G : SimpleGraph V)
    {K L : Set V} {u₀ : V} (hK : K.Nonempty) (hL : L.Nonempty)
    (hK_clique : G.IsClique K) (hu₀K : u₀ ∉ K) (hKL : Disjoint K L)
    (hcov : ∀ x : V, x ∈ K ∨ x = u₀ ∨ x ∈ L)
    (hstar : ∀ x ∈ L, ∀ y : V, G.Adj x y ↔ y = u₀)
    (hno_u₀ : ∀ x ∈ K, ¬ G.Adj u₀ x) :
    HasRoleAssignment (complementaryPrism G) roleGraph3₂ := by
  classical
  obtain ⟨k₀, hk₀⟩ := hK
  obtain ⟨u₁, hu₁⟩ := hL
  have hstar_u₀ : ∀ x ∈ L, G.Adj u₀ x := fun x hx ↦ ((hstar x hx u₀).mpr rfl).symm
  have hno_cross : ∀ x ∈ K, ∀ y ∈ L, ¬ G.Adj x y := fun x hx y hy hxy ↦
    hu₀K (((hstar y hy x).mp hxy.symm) ▸ hx)
  have hu₀L : u₀ ∉ L := fun h ↦ G.loopless.irrefl u₀ (hstar_u₀ u₀ h)
  have hu₀_niso : ¬ G.IsIsolated u₀ := fun h ↦ h u₁ (hstar_u₀ u₁ hu₁)
  have hL_niso : ∀ x ∈ L, ¬ G.IsIsolated x := fun x hx h ↦ h u₀ (hstar_u₀ x hx).symm
  have hadj_u₀_iff : ∀ x : V, G.Adj u₀ x ↔ x ∈ L := by
    intro x
    refine ⟨fun hadj ↦ ?_, fun hx ↦ hstar_u₀ x hx⟩
    rcases hcov x with hxK | hxu₀ | hxL
    · exact absurd hadj (hno_u₀ x hxK)
    · subst x; exact absurd hadj (G.loopless.irrefl u₀)
    · exact hxL
  have hadj_K_mem : ∀ x ∈ K, ∀ y : V, G.Adj x y → y ∈ K := by
    intro x hx y hxy
    rcases hcov y with hyK | hyu₀ | hyL
    · exact hyK
    · subst y; exact absurd hxy.symm (hno_u₀ x hx)
    · exact absurd hxy (hno_cross x hx y hyL)
  let pL : V → Fin 3 := fun x ↦ if G.IsIsolated x then 0 else if x = u₀ then 1 else 2
  let pR : V → Fin 3 := fun x ↦ if x = u₀ then 0 else if ¬ G.Adj u₀ x then 1 else 2
  let p : V ⊕ V → Fin 3 := Sum.elim pL pR
  have hpL0 : ∀ x, pL x = 0 ↔ G.IsIsolated x := fun x ↦ by
    by_cases h1 : G.IsIsolated x <;> by_cases h2 : x = u₀ <;> simp [pL, h1, h2]
  have hpL1 : ∀ x, pL x = 1 ↔ x = u₀ := fun x ↦ by
    by_cases h2 : x = u₀
    · subst x; simp [pL, hu₀_niso]
    · by_cases h1 : G.IsIsolated x <;> simp [pL, h1, h2]
  have hpL2 : ∀ x, pL x = 2 ↔ ¬ G.IsIsolated x ∧ x ≠ u₀ := fun x ↦ by
    by_cases h2 : x = u₀
    · subst x; simp [pL, hu₀_niso]
    · by_cases h1 : G.IsIsolated x <;> simp [pL, h1, h2]
  have hpR0 : ∀ x, pR x = 0 ↔ x = u₀ := fun x ↦ by
    by_cases h1 : x = u₀ <;> by_cases h2 : G.Adj u₀ x <;> simp [pR, h1, h2]
  have hpR1 : ∀ x, pR x = 1 ↔ x ∈ K := fun x ↦ by
    rcases hcov x with hxK | hxu₀ | hxL
    · have hne : x ≠ u₀ := fun h ↦ hu₀K (h ▸ hxK)
      have hna : ¬ G.Adj u₀ x := (hadj_u₀_iff x).not.mpr (Set.disjoint_left.mp hKL hxK)
      simp [pR, hxK, hne, hna]
    · subst x; simp [pR, hu₀K]
    · have hne : x ≠ u₀ := fun h ↦ hu₀L (h ▸ hxL)
      have hnk : x ∉ K := Set.disjoint_right.mp hKL hxL
      simp [pR, hne, hstar_u₀ x hxL, hnk]
  have hpR2 : ∀ x, pR x = 2 ↔ x ∈ L := fun x ↦ by
    rcases hcov x with hxK | hxu₀ | hxL
    · have hne : x ≠ u₀ := fun h ↦ hu₀K (h ▸ hxK)
      have hnl : x ∉ L := Set.disjoint_left.mp hKL hxK
      simp [pR, hnl, hne, (hadj_u₀_iff x).not.mpr hnl]
    · subst x; simp [pR, hu₀L]
    · have hne : x ≠ u₀ := fun h ↦ hu₀L (h ▸ hxL)
      simp [pR, hxL, hne, hstar_u₀ x hxL]
  have hpL_L : ∀ x ∈ L, pL x = 2 := fun x hx ↦
    (hpL2 x).mpr ⟨hL_niso x hx, fun h ↦ hu₀L (h ▸ hx)⟩
  refine ⟨p, isRoleAssignment_roleGraph3₂_of_witnesses ⟨.inr u₀, (hpR0 u₀).mpr rfl⟩ ?_ ?_ ?_ ?_⟩
  · rintro (x | x) (y | y) huv hu
    · exact absurd huv (((hpL0 x).mp hu) y)
    · obtain rfl : x = y := huv
      have hiso : G.IsIsolated x := (hpL0 x).mp hu
      rcases hcov x with hxK | hxu₀ | hxL
      · exact (hpR1 x).mpr hxK
      · subst x; exact absurd hiso hu₀_niso
      · exact absurd hiso (hL_niso x hxL)
    · obtain rfl : x = y := huv
      exact (hpL1 x).mpr ((hpR0 x).mp hu)
    · have hxu₀ : x = u₀ := (hpR0 x).mp hu
      subst x
      simp only [complementaryPrism_adj_inr_inr, compl_adj] at huv
      rcases hcov y with hyK | hyu₀ | hyL
      · exact (hpR1 y).mpr hyK
      · exact absurd hyu₀.symm huv.1
      · exact absurd (hstar_u₀ y hyL) huv.2
  · rintro (x | x) (y | y) huv hu hv
    · have hxu₀ : x = u₀ := (hpL1 x).mp hu
      have hyu₀ : y = u₀ := (hpL1 y).mp hv
      subst x; subst y
      exact G.loopless.irrefl u₀ huv
    · obtain rfl : x = y := huv
      have hxu₀ : x = u₀ := (hpL1 x).mp hu
      subst x; exact hu₀K ((hpR1 u₀).mp hv)
    · obtain rfl : x = y := huv
      have hxu₀ : x = u₀ := (hpL1 x).mp hv
      subst x; exact hu₀K ((hpR1 u₀).mp hu)
    · simp only [complementaryPrism_adj_inr_inr, compl_adj] at huv
      exact huv.2 (hK_clique ((hpR1 x).mp hu) ((hpR1 y).mp hv) huv.1)
  · rintro (x | x) hv
    · have hxu₀ : x = u₀ := (hpL1 x).mp hv
      subst x
      exact ⟨⟨.inr u₀, rfl, (hpR0 u₀).mpr rfl⟩, ⟨.inl u₁, hstar_u₀ u₁ hu₁, hpL_L u₁ hu₁⟩⟩
    · have hxK : x ∈ K := (hpR1 x).mp hv
      have hxu₀ : x ≠ u₀ := fun h ↦ hu₀K (h ▸ hxK)
      refine ⟨⟨.inr u₀, ⟨hxu₀, fun h ↦ hno_u₀ x hxK h.symm⟩, (hpR0 u₀).mpr rfl⟩,
        ⟨.inr u₁, ⟨fun h ↦ Set.disjoint_left.mp hKL hxK (h ▸ hu₁),
          hno_cross x hxK u₁ hu₁⟩, (hpR2 u₁).mpr hu₁⟩⟩
  · rintro (x | x) hv
    · obtain ⟨hniso, hxu₀⟩ := (hpL2 x).mp hv
      rcases hcov x with hxK | hxu₀' | hxL
      · obtain ⟨y, hxy⟩ := exists_adj_iff_not_isIsolated.mpr hniso
        have hyK : y ∈ K := hadj_K_mem x hxK y hxy
        exact ⟨⟨.inr x, rfl, (hpR1 x).mpr hxK⟩,
          ⟨.inl y, hxy, (hpL2 y).mpr ⟨fun h ↦ h x hxy.symm, fun h ↦ hu₀K (h ▸ hyK)⟩⟩⟩
      · exact absurd hxu₀' hxu₀
      · exact ⟨⟨.inl u₀, (hstar_u₀ x hxL).symm, (hpL1 u₀).mpr rfl⟩,
          ⟨.inr x, rfl, (hpR2 x).mpr hxL⟩⟩
    · have hxL : x ∈ L := (hpR2 x).mp hv
      exact ⟨⟨.inr k₀, ⟨fun h ↦ Set.disjoint_left.mp hKL hk₀ (h ▸ hxL),
        fun h ↦ hno_cross k₀ hk₀ x hxL h.symm⟩, (hpR1 k₀).mpr hk₀⟩,
        ⟨.inl x, rfl, hpL_L x hxL⟩⟩

/-- Disjoint sum `completeGraph α ⊕g starGraph r` on nonempty `α` and nontrivial `β` admits a
`roleGraph3₂`-role assignment on its complementary prism. -/
theorem hasRoleAssignment_completeGraph_sum_starGraph {α β : Type*} [Nonempty α] [Nontrivial β]
    (r : β) :
    HasRoleAssignment (complementaryPrism (completeGraph α ⊕g starGraph r)) roleGraph3₂ := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨b₀, hb₀⟩ := exists_ne r
  refine hasRoleAssignment_clique_union_star (completeGraph α ⊕g starGraph r)
    (K := Sum.inl '' Set.univ) (L := Sum.inr '' {r}ᶜ) (u₀ := .inr r)
    ⟨.inl a₀, a₀, trivial, rfl⟩ ⟨.inr b₀, b₀, hb₀, rfl⟩ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne
    exact sum_adj_inl.mpr (Sum.inl_injective.ne_iff.mp hne)
  · rintro ⟨_, -, h⟩; cases h
  · rw [Set.disjoint_left]
    rintro _ ⟨_, -, rfl⟩ ⟨_, -, h⟩; cases h
  · rintro (x | y)
    · exact Or.inl ⟨x, trivial, rfl⟩
    · by_cases hy : y = r
      · exact Or.inr (Or.inl (hy ▸ rfl))
      · exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩ (y | z)
    · simp
    · simp only [sum_adj_inr, starGraph_adj, Sum.inr.injEq]
      exact ⟨fun h ↦ h.2.resolve_left hx, fun h ↦ ⟨h ▸ hx, Or.inr h⟩⟩
  · rintro _ ⟨x, -, rfl⟩ hadj
    simp at hadj

end CliqueUnionStar

/-! ### Maximal Clique Conditions (`roleGraph3₄`) -/

section MaximalClique

/-- If `C` is a maximal clique of `G : SimpleGraph V` (`[Nonempty V]`) such that every vertex in
`C` has a neighbor outside `C`, and every vertex outside `C` has both a non-neighbor and a neighbor
outside `C`, then `complementaryPrism G` admits a `roleGraph3₄`-role assignment. -/
theorem hasRoleAssignment_of_maximal_clique {V : Type*} [Nonempty V] (G : SimpleGraph V)
    {C : Set V} (hC : G.IsClique C) (hmax : ∀ x ∉ C, ∃ y ∈ C, ¬ G.Adj x y)
    (h1 : ∀ x ∈ C, ∃ y ∉ C, G.Adj x y)
    (h2 : ∀ x ∉ C, ∃ y ∉ C, x ≠ y ∧ ¬ G.Adj x y)
    (h3 : ∀ x ∉ C, ∃ y ∉ C, G.Adj x y) :
    HasRoleAssignment (complementaryPrism G) roleGraph3₄ := by
  classical
  have hC_ne : C.Nonempty := by
    by_contra hC_empty
    rw [Set.not_nonempty_iff_eq_empty] at hC_empty
    obtain ⟨y, hy, _⟩ := hmax (Classical.arbitrary V) (by simp [hC_empty])
    exact Set.notMem_empty y (hC_empty ▸ hy)
  obtain ⟨c₀, hc₀⟩ := hC_ne
  let pL : V → Fin 3 := fun x ↦ if x ∈ C then 1 else 2
  let pR : V → Fin 3 := fun x ↦ if x ∈ C then 0 else 1
  let p : V ⊕ V → Fin 3 := Sum.elim pL pR
  have hpL0 : ∀ x, pL x ≠ 0 := fun x ↦ by by_cases hx : x ∈ C <;> simp [pL, hx]
  have hpL1 : ∀ x, pL x = 1 ↔ x ∈ C := fun x ↦ by by_cases hx : x ∈ C <;> simp [pL, hx]
  have hpL2 : ∀ x, pL x = 2 ↔ x ∉ C := fun x ↦ by by_cases hx : x ∈ C <;> simp [pL, hx]
  have hpR0 : ∀ x, pR x = 0 ↔ x ∈ C := fun x ↦ by by_cases hx : x ∈ C <;> simp [pR, hx]
  have hpR1 : ∀ x, pR x = 1 ↔ x ∉ C := fun x ↦ by by_cases hx : x ∈ C <;> simp [pR, hx]
  have hpR2 : ∀ x, pR x ≠ 2 := fun x ↦ by by_cases hx : x ∈ C <;> simp [pR, hx]
  refine ⟨p, isRoleAssignment_roleGraph3₄_of_witnesses ⟨.inr c₀, (hpR0 c₀).mpr hc₀⟩ ?_ ?_ ?_⟩
  · rintro (x | x) (y | y) huv hu
    · exact absurd hu (hpL0 x)
    · exact absurd hu (hpL0 x)
    · obtain rfl : x = y := huv
      exact (hpL1 x).mpr ((hpR0 x).mp hu)
    · simp only [complementaryPrism_adj_inr_inr, compl_adj] at huv
      exact (hpR1 y).mpr fun hyC ↦ huv.2 (hC ((hpR0 x).mp hu) hyC huv.1)
  · rintro (x | x) hv
    · have hxC : x ∈ C := (hpL1 x).mp hv
      obtain ⟨y, hyC, hxy⟩ := h1 x hxC
      obtain ⟨z, hzC, hnyz⟩ := hmax y hyC
      have hxz_ne : x ≠ z := fun h ↦ hnyz (h ▸ hxy.symm)
      exact ⟨⟨.inr x, rfl, (hpR0 x).mpr hxC⟩,
        ⟨.inl z, hC hxC hzC hxz_ne, (hpL1 z).mpr hzC⟩,
        ⟨.inl y, hxy, (hpL2 y).mpr hyC⟩⟩
    · have hxC : x ∉ C := (hpR1 x).mp hv
      obtain ⟨y, hyC, hnxy⟩ := hmax x hxC
      obtain ⟨z, hzC, hxz_ne, hnxz⟩ := h2 x hxC
      have hxy_ne : x ≠ y := fun h ↦ hxC (h ▸ hyC)
      exact ⟨⟨.inr y, ⟨hxy_ne, hnxy⟩, (hpR0 y).mpr hyC⟩,
        ⟨.inr z, ⟨hxz_ne, hnxz⟩, (hpR1 z).mpr hzC⟩,
        ⟨.inl x, rfl, (hpL2 x).mpr hxC⟩⟩
  · rintro (x | x) hv
    · have hxC : x ∉ C := (hpL2 x).mp hv
      obtain ⟨y, hyC, hxy⟩ := h3 x hxC
      exact ⟨⟨.inr x, rfl, (hpR1 x).mpr hxC⟩, ⟨.inl y, hxy, (hpL2 y).mpr hyC⟩⟩
    · exact absurd hv (hpR2 x)

end MaximalClique

/-! ### Leaf with Independent Support Neighborhood (`roleGraph3₄`) -/

section LeafIndependentNeighborhood

/-- If `f` is a leaf of `G` adjacent to `d` whose neighborhood `G.neighborSet d` is independent
and contains a non-leaf vertex `a` such that some vertex lies outside `N_G[a] ∪ {f}`, then
`complementaryPrism G` admits a `roleGraph3₄`-role assignment. -/
theorem hasRoleAssignment_of_leaf_independent_neighborhood {V : Type*} (G : SimpleGraph V)
    {f d a : V} (hf : G.IsLeaf f) (hfd : G.Adj f d)
    (hd_indep : G.IsIndepSet (G.neighborSet d))
    (ha : a ∈ G.neighborSet d) (ha_nonleaf : ¬ G.IsLeaf a)
    (hw : ∃ w : V, w ≠ a ∧ ¬ G.Adj a w ∧ w ≠ f) :
    HasRoleAssignment (complementaryPrism G) roleGraph3₄ := by
  have had : G.Adj a d := ha.symm
  have hdf : G.Adj d f := hfd.symm
  have ha_niso : ¬ G.IsIsolated a := fun h ↦ h d had
  obtain ⟨u, hau, hud⟩ := exists_adj_ne_of_not_isIsolated_of_not_isLeaf ha_niso ha_nonleaf d
  obtain ⟨w, hwa, hnaw, hwf⟩ := hw
  have had_ne : a ≠ d := G.ne_of_adj had
  have hndu : ¬ G.Adj d u := fun hdu ↦ hd_indep ha hdu (G.ne_of_adj hau) hau
  have hf_adj_iff : ∀ y : V, G.Adj f y ↔ y = d :=
    fun y ↦ ⟨fun hfy ↦ hf.eq_of_adj hfy hfd, fun hy ↦ hy ▸ hfd⟩
  let I : Set V := {x | G.IsLeaf x ∧ G.Adj d x}
  have hI_adj_iff : ∀ x ∈ I, ∀ y : V, G.Adj x y ↔ y = d :=
    fun x hx y ↦ ⟨fun hxy ↦ hx.1.eq_of_adj hxy hx.2.symm, fun hy ↦ hy ▸ hx.2.symm⟩
  have hwd : w ≠ d := fun h ↦ hnaw (h ▸ had)
  refine hasRoleAssignment_of_template3₄ G (I := I) (B := {d})
    (a := a) (b₀ := f) (u_a := u) (v_a := d) (w := w)
    ⟨hf, hdf⟩ rfl had hau (fun h ↦ hndu h.2) hud
    hwa hnaw hwf ((hf_adj_iff w).not.mpr hwd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x (hx : x = d); subst x
    exact ⟨fun h ↦ h f hdf, fun h ↦ G.loopless.irrefl d h.2⟩
  · exact fun x hx y hxy ↦ (hI_adj_iff x hx y).mp hxy
  · exact fun x hx ↦
      ⟨fun h ↦ ha_nonleaf (h ▸ hx.1), fun hax ↦ had_ne ((hI_adj_iff x hx a).mp hax.symm)⟩
  · exact fun x hx _ hxf ↦ G.loopless.irrefl d (((hI_adj_iff x hx f).mp hxf) ▸ hdf)
  · exact fun x hx ↦ (hI_adj_iff x hx u).not.mpr hud
  · intro x (hx : x = d); subst x; exact ⟨f, ⟨hf, hdf⟩, hdf⟩
  · intro x (hx : x = d) hnax; subst x; exact absurd had hnax
  · intro x (hx : x = d) _; subst x; exact ⟨u, hau, hud.symm, hndu⟩
  · intro x hniso hxI _ hxB hax
    have hxd : x ≠ d := hxB
    have hex_y : ∃ y, G.Adj x y ∧ y ≠ a ∧ y ≠ d := by
      by_contra hnone
      push Not at hnone
      have hall_d : ∀ y, G.Adj x y → y = d := fun y hxy ↦
        hnone y hxy fun hya ↦ hax (hya ▸ hxy.symm)
      obtain ⟨y₀, hy₀⟩ := exists_adj_iff_not_isIsolated.mpr hniso
      have hxd_adj : G.Adj x d := hall_d y₀ hy₀ ▸ hy₀
      exact hxI ⟨⟨d, hxd_adj, hall_d⟩, hxd_adj.symm⟩
    obtain ⟨y, hxy, hya, hyd⟩ := hex_y
    exact ⟨y, hxy, fun hyI ↦ hxd ((hI_adj_iff y hyI x).mp hxy.symm), hya, hyd⟩

end LeafIndependentNeighborhood

/-! ### Nested Independent Neighborhoods (`roleGraph3₄`) -/

section NestedIndependentNeighborhood

/-- For a finite graph `G`, if `a₀` and `b₀` are non-adjacent non-isolated vertices such that
`G.neighborSet a₀` is independent, `G.neighborSet b₀` is a proper subset of `G.neighborSet a₀`,
and `V ≠ N_G[a₀] ∪ {b₀}`, then `complementaryPrism G` admits a `roleGraph3₄`-role assignment. -/
theorem hasRoleAssignment_of_nested_independent_neighborhood {V : Type*} [Finite V]
    (G : SimpleGraph V) {a₀ b₀ : V} (ha₀ : ¬ G.IsIsolated a₀) (hb₀ : ¬ G.IsIsolated b₀)
    (hnab₀ : ¬ G.Adj a₀ b₀) (ha₀_indep : G.IsIndepSet (G.neighborSet a₀))
    (hsub₀ : G.neighborSet b₀ ⊆ G.neighborSet a₀)
    (hne₀ : G.neighborSet b₀ ≠ G.neighborSet a₀)
    (hw₀ : ∃ w : V, w ≠ a₀ ∧ ¬ G.Adj a₀ w ∧ w ≠ b₀) :
    HasRoleAssignment (complementaryPrism G) roleGraph3₄ := by
  classical
  let P : V → Prop := fun b ↦ ¬ G.IsIsolated b ∧ ∃ a : V,
    ¬ G.IsIsolated a ∧ ¬ G.Adj a b ∧ G.IsIndepSet (G.neighborSet a) ∧
    G.neighborSet b ⊆ G.neighborSet a ∧ G.neighborSet b ≠ G.neighborSet a ∧
    ∃ w : V, w ≠ a ∧ ¬ G.Adj a w ∧ w ≠ b
  have hex : ∃ k : ℕ, ∃ b : V, P b ∧ (G.neighborSet b).ncard = k :=
    ⟨(G.neighborSet b₀).ncard, b₀, ⟨hb₀, a₀, ha₀, hnab₀, ha₀_indep, hsub₀, hne₀, hw₀⟩, rfl⟩
  obtain ⟨b, ⟨hb, a, ha, hnab, hindep, hsub, hne, w, hwa, hnaw, hwb⟩, hcard_b⟩ :=
    Nat.find_spec hex
  have hmin : ∀ x : V, P x → (G.neighborSet b).ncard ≤ (G.neighborSet x).ncard := fun x hx ↦ by
    rw [hcard_b]; exact Nat.find_min' hex ⟨x, hx, rfl⟩
  have hab_ne : a ≠ b := fun h ↦ hne (h ▸ rfl)
  obtain ⟨v, hbv⟩ := exists_adj_iff_not_isIsolated.mpr hb
  have hav : G.Adj a v := hsub hbv
  have hdiff_ne : (G.neighborSet a \ G.neighborSet b).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hne (Set.Subset.antisymm hsub hemp)
  obtain ⟨u, hau, hnbu⟩ := hdiff_ne
  have huv_ne : u ≠ v := fun h ↦ hnbu (h ▸ hbv)
  let I : Set V := {x | G.neighborSet x = G.neighborSet b}
  have haI : a ∉ I := fun h ↦ hne h.symm
  have hI_not_adj_a : ∀ x ∈ I, x ≠ a ∧ ¬ G.Adj a x := fun x hx ↦ by
    have hxv : G.Adj x v := show v ∈ G.neighborSet x from hx.symm ▸ hbv
    exact ⟨fun h ↦ haI (h ▸ hx), fun hax ↦ hindep hax hav (G.ne_of_adj hxv) hxv⟩
  have hI_disj_nb : ∀ x ∈ G.neighborSet b, ¬ G.IsIsolated x ∧ x ∉ I := fun x hx ↦ by
    refine ⟨fun h ↦ h b hx.symm, fun hxI ↦ G.loopless.irrefl x ?_⟩
    exact show x ∈ G.neighborSet x from hxI.symm ▸ hx
  refine hasRoleAssignment_of_template3₄ G (I := I) (B := G.neighborSet b)
    (a := a) (b₀ := b) (u_a := u) (v_a := v) (w := w)
    rfl hbv hav hau (fun h ↦ (hI_not_adj_a u h).2 hau) hnbu
    hwa hnaw hwb (fun h ↦ hnaw (hsub h)) hI_disj_nb ?_ hI_not_adj_a ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun x hx y hxy ↦ hx ▸ hxy
  · exact fun x hx _ hxb ↦ (hI_disj_nb b (hx ▸ hxb)).2 rfl
  · exact fun x hx hxu ↦ hnbu (hx ▸ hxu)
  · exact fun x hx ↦ ⟨b, rfl, hx.symm⟩
  · exact fun x hx hnax ↦ absurd (hsub hx) hnax
  · intro x _ hax
    by_cases hxu : x = u
    · subst x; exact ⟨v, hav, huv_ne, hindep hau hav huv_ne⟩
    · exact ⟨u, hau, hxu, hindep hax hau hxu⟩
  · intro x hniso hxI hxa hnbx hax
    have hnsub : ¬ G.neighborSet x ⊆ G.neighborSet b := by
      intro hsub_xb
      have hPx : P x := ⟨hniso, b, hb, hnbx, hindep.mono hsub, hsub_xb, hxI,
        a, hab_ne, fun h ↦ hnab h.symm, hxa.symm⟩
      have hlt : (G.neighborSet x).ncard < (G.neighborSet b).ncard :=
        Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨hsub_xb, hxI⟩)
      have hle := hmin x hPx
      omega
    obtain ⟨y, hxy, hy_nb⟩ := Set.not_subset.mp hnsub
    exact ⟨y, hxy, fun hyI ↦ hnbx (hyI ▸ hxy.symm), fun h ↦ hax (h ▸ hxy.symm), hy_nb⟩

/-- Seven-vertex non-bipartite graph `G` on `Fin 7` (`0 = a`, `1 = u`, `2 = v`, `3 = b`, `4 = b'`,
`5 = w`, `6 = w'`) with edges `{0, 1}, {0, 2}, {2, 3}, {2, 4}, {2, 5}, {2, 6}, {5, 6}`, so
`G.neighborSet 0 = {1, 2}` is independent, `G.neighborSet 3 = {2}` is a proper subset of
`G.neighborSet 0`, and `{2, 5, 6}` forms a triangle. -/
@[expose] def nestedNeighborhoodWitnessGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    (match u, v with
      | 0, 1 | 1, 0 | 0, 2 | 2, 0 => true
      | 2, 3 | 3, 2 | 2, 4 | 4, 2 => true
      | 2, 5 | 5, 2 | 2, 6 | 6, 2 | 5, 6 | 6, 5 => true
      | _, _ => false) = true
  symm := ⟨by intro u v; revert u v; decide⟩
  loopless := ⟨by intro v; revert v; decide⟩

lemma nestedNeighborhoodWitnessGraph_def (u v : Fin 7) :
    nestedNeighborhoodWitnessGraph.Adj u v =
      ((match u, v with
        | 0, 1 | 1, 0 | 0, 2 | 2, 0 => true
        | 2, 3 | 3, 2 | 2, 4 | 4, 2 => true
        | 2, 5 | 5, 2 | 2, 6 | 6, 2 | 5, 6 | 6, 5 => true
        | _, _ => false) = true) := rfl

@[simp, grind =]
lemma nestedNeighborhoodWitnessGraph_adj (u v : Fin 7) :
    nestedNeighborhoodWitnessGraph.Adj u v ↔
      (match u, v with
        | 0, 1 | 1, 0 | 0, 2 | 2, 0 => true
        | 2, 3 | 3, 2 | 2, 4 | 4, 2 => true
        | 2, 5 | 5, 2 | 2, 6 | 6, 2 | 5, 6 | 6, 5 => true
        | _, _ => false) = true := Iff.rfl

/-- `nestedNeighborhoodWitnessGraph` contains the 3-clique `{2, 5, 6}` and satisfies the nested
independent-neighborhood hypotheses for `(a₀, b₀) = (0, 3)`. -/
theorem not_cliqueFree_three_and_nested_hypotheses_nestedNeighborhoodWitnessGraph :
    ¬ nestedNeighborhoodWitnessGraph.CliqueFree 3 ∧
      ¬ nestedNeighborhoodWitnessGraph.IsIsolated 0 ∧
      ¬ nestedNeighborhoodWitnessGraph.IsIsolated 3 ∧
      ¬ nestedNeighborhoodWitnessGraph.Adj 0 3 ∧
      nestedNeighborhoodWitnessGraph.IsIndepSet (nestedNeighborhoodWitnessGraph.neighborSet 0) ∧
      nestedNeighborhoodWitnessGraph.neighborSet 3 ⊆
        nestedNeighborhoodWitnessGraph.neighborSet 0 ∧
      nestedNeighborhoodWitnessGraph.neighborSet 3 ≠
        nestedNeighborhoodWitnessGraph.neighborSet 0 ∧
      ∃ w : Fin 7, w ≠ 0 ∧ ¬ nestedNeighborhoodWitnessGraph.Adj 0 w ∧ w ≠ 3 := by
  refine ⟨fun hcf ↦ hcf {2, 5, 6} (nestedNeighborhoodWitnessGraph.is3Clique_triple_iff.mpr
      ⟨rfl, rfl, rfl⟩),
    fun h ↦ h 1 rfl, fun h ↦ h 2 rfl, ?_, ?_, ?_, ?_, ⟨5, by decide, ?_, by decide⟩⟩
  · simp [nestedNeighborhoodWitnessGraph_adj]
  · intro x hx y hy hxy
    simp only [mem_neighborSet, nestedNeighborhoodWitnessGraph_adj] at hx hy ⊢
    revert x y hx hy hxy; decide
  · intro x hx
    simp only [mem_neighborSet, nestedNeighborhoodWitnessGraph_adj] at hx ⊢
    revert x hx; decide
  · intro heq
    have h1 : (1 : Fin 7) ∈ nestedNeighborhoodWitnessGraph.neighborSet 0 := rfl
    rw [← heq] at h1
    simp [nestedNeighborhoodWitnessGraph_adj] at h1
  · simp [nestedNeighborhoodWitnessGraph_adj]

/-- Explicit `roleGraph3₄` role map on `complementaryPrism nestedNeighborhoodWitnessGraph`:
on `G`, `{3, 4} ↦ 0`, `{0, 2} ↦ 1`, `{1, 5, 6} ↦ 2`; on `Gᶜ`, `{0} ↦ 0`, `{3, 4, 5, 6} ↦ 1`,
`{1, 2} ↦ 2`. -/
@[expose] def nestedNeighborhoodWitnessRoleMap : Fin 7 ⊕ Fin 7 → Fin 3
  | .inl 3 | .inl 4 | .inr 0 => 0
  | .inl 0 | .inl 2 | .inr 3 | .inr 4 | .inr 5 | .inr 6 => 1
  | .inl 1 | .inl 5 | .inl 6 | .inr 1 | .inr 2 => 2

lemma nestedNeighborhoodWitnessRoleMap_def (x : Fin 7 ⊕ Fin 7) :
    nestedNeighborhoodWitnessRoleMap x =
      match x with
      | .inl 3 | .inl 4 | .inr 0 => 0
      | .inl 0 | .inl 2 | .inr 3 | .inr 4 | .inr 5 | .inr 6 => 1
      | .inl 1 | .inl 5 | .inl 6 | .inr 1 | .inr 2 => 2 := rfl

/-- `nestedNeighborhoodWitnessRoleMap` is a `roleGraph3₄`-role assignment on the complementary
prism of `nestedNeighborhoodWitnessGraph`. -/
theorem isRoleAssignment_nestedNeighborhoodWitnessGraph_roleGraph3₄ :
    IsRoleAssignment (complementaryPrism nestedNeighborhoodWitnessGraph) roleGraph3₄
      nestedNeighborhoodWitnessRoleMap := by
  refine isRoleAssignment_iff_forall.mpr ⟨?_, ?_, ?_⟩
  · decide
  · intro u v
    rcases u with u | u <;> rcases v with v | v
    · simp only [complementaryPrism_adj_inl_inl, roleGraph3₄_adj,
        nestedNeighborhoodWitnessGraph_adj, ne_eq]
      revert u v; decide
    · simp only [complementaryPrism_adj_inl_inr, roleGraph3₄_adj, ne_eq]
      revert u v; decide
    · simp only [complementaryPrism_adj_inr_inl, roleGraph3₄_adj, ne_eq]
      revert u v; decide
    · simp only [complementaryPrism_adj_inr_inr, roleGraph3₄_adj,
        nestedNeighborhoodWitnessGraph_adj, compl_adj, ne_eq]
      revert u v; decide
  · intro v w
    rcases v with v | v
    · have hL : ∀ (v : Fin 7) (w : Fin 3),
          roleGraph3₄.Adj (nestedNeighborhoodWitnessRoleMap (.inl v)) w →
            (∃ u : Fin 7, nestedNeighborhoodWitnessGraph.Adj v u ∧
              nestedNeighborhoodWitnessRoleMap (.inl u) = w) ∨
            (∃ u : Fin 7, v = u ∧ nestedNeighborhoodWitnessRoleMap (.inr u) = w) := by
        simp only [roleGraph3₄_adj, nestedNeighborhoodWitnessGraph_adj, ne_eq]; decide
      intro h; rcases hL v w h with ⟨u, hu1, hu2⟩ | ⟨u, hu1, hu2⟩
      · exact ⟨.inl u, hu1, hu2⟩
      · exact ⟨.inr u, hu1, hu2⟩
    · have hR : ∀ (v : Fin 7) (w : Fin 3),
          roleGraph3₄.Adj (nestedNeighborhoodWitnessRoleMap (.inr v)) w →
            (∃ u : Fin 7, v = u ∧ nestedNeighborhoodWitnessRoleMap (.inl u) = w) ∨
            (∃ u : Fin 7, nestedNeighborhoodWitnessGraphᶜ.Adj v u ∧
              nestedNeighborhoodWitnessRoleMap (.inr u) = w) := by
        simp only [roleGraph3₄_adj, nestedNeighborhoodWitnessGraph_adj, compl_adj, ne_eq]; decide
      intro h; rcases hR v w h with ⟨u, hu1, hu2⟩ | ⟨u, hu1, hu2⟩
      · exact ⟨.inl u, hu1, hu2⟩
      · exact ⟨.inr u, hu1, hu2⟩

/-- Explicit `roleGraph3₄`-role assignment on the complementary prism of
`nestedNeighborhoodWitnessGraph`. -/
theorem hasRoleAssignment_nestedNeighborhoodWitnessGraph_roleGraph3₄ :
    HasRoleAssignment (complementaryPrism nestedNeighborhoodWitnessGraph) roleGraph3₄ :=
  ⟨nestedNeighborhoodWitnessRoleMap, isRoleAssignment_nestedNeighborhoodWitnessGraph_roleGraph3₄⟩

end NestedIndependentNeighborhood

/-! ### Triangle-Free Graphs of Order at Least Six (`roleGraph3₄`) -/

section TriangleFreeSix

private lemma triangleFree_cover_leaf_side {V : Type*} (G : SimpleGraph V) (htri : G.CliqueFree 3)
    {a b f : V} (hab_ne : a ≠ b) (hinter : (G.neighborSet a ∩ G.neighborSet b).Nonempty)
    (hdiff_ba : (G.neighborSet b \ G.neighborSet a).Nonempty)
    (hf : G.IsLeaf f) (haf : G.Adj a f) :
    HasRoleAssignment (complementaryPrism G) roleGraph3₄ := by
  obtain ⟨u, hau, hbu⟩ := hinter
  obtain ⟨vb, hbvb, hnavb⟩ := hdiff_ba
  have hu_nonleaf : ¬ G.IsLeaf u := fun hu_leaf ↦ hab_ne (hu_leaf.eq_of_adj hau.symm hbu.symm)
  exact hasRoleAssignment_of_leaf_independent_neighborhood G hf haf.symm
    (G.isIndepSet_neighborSet_of_triangleFree htri a) hau hu_nonleaf
    ⟨vb, fun h ↦ hnavb (h ▸ hau), not_adj_of_cliqueFree_three htri hbu hbvb,
      fun h ↦ hnavb (h ▸ haf)⟩

private lemma triangleFree_cover_leafless_side {V : Type*} [Finite V] (G : SimpleGraph V)
    (htri : G.CliqueFree 3) {a b : V} (hnab : ¬ G.Adj a b)
    (hinter : (G.neighborSet a ∩ G.neighborSet b).Nonempty)
    (hdiff_ab : (G.neighborSet a \ G.neighborSet b).Nonempty)
    (hcov : ∀ x : V, x = a ∨ G.Adj a x ∨ x = b ∨ G.Adj b x)
    (hnoleaf : ∀ x : V, ¬ G.IsLeaf x)
    (hcard_b : 3 ≤ (G.neighborSet b).ncard) :
    HasRoleAssignment (complementaryPrism G) roleGraph3₄ := by
  classical
  have : Nonempty V := ⟨a⟩
  obtain ⟨u, hau, hbu⟩ := hinter
  obtain ⟨va, hava, hnbva⟩ := hdiff_ab
  have hniso : ∀ x : V, ¬ G.IsIsolated x := fun x h ↦ by
    rcases hcov x with rfl | hax | rfl | hbx
    · exact h u hau
    · exact h a hax.symm
    · exact h u hbu
    · exact h b hbx.symm
  let C : Set V := {a, u}
  have hva_notC : va ∉ C := fun hx ↦ hx.elim (G.ne_of_adj hava.symm) fun h ↦ hnbva (h ▸ hbu)
  have hb_notC : b ∉ C := fun hx ↦ hx.elim (fun h ↦ hnbva (h ▸ hava)) (G.ne_of_adj hbu)
  refine hasRoleAssignment_of_maximal_clique G (C := C)
    (G.isClique_pair.mpr fun _ ↦ hau) ?_ ?_ ?_ ?_
  · intro x _
    by_cases hxa : G.Adj x a
    · exact ⟨u, Or.inr rfl, not_adj_of_cliqueFree_three htri hxa.symm hau⟩
    · exact ⟨a, Or.inl rfl, hxa⟩
  · rintro x (rfl | rfl)
    · exact ⟨va, hva_notC, hava⟩
    · exact ⟨b, hb_notC, hbu.symm⟩
  · intro x hxC
    have hxa_ne : x ≠ a := fun h ↦ hxC (Or.inl h)
    by_cases hxb_eq : x = b
    · subst x
      exact ⟨va, hva_notC, fun h ↦ hnab (h ▸ hava), hnbva⟩
    · by_cases hax : G.Adj a x
      · by_cases hbx : G.Adj b x
        · exact ⟨va, hva_notC, fun h ↦ hnbva (h ▸ hbx),
            not_adj_of_cliqueFree_three htri hax hava⟩
        · exact ⟨b, hb_notC, hxb_eq, fun h ↦ hbx h.symm⟩
      · have hbx : G.Adj b x := ((hcov x).resolve_left hxa_ne).elim
          (fun h ↦ absurd h hax) fun h ↦ h.resolve_left hxb_eq
        have hpair_le : ({x, u} : Set V).ncard ≤ 2 :=
          (Set.ncard_insert_le x {u}).trans (by simp)
        have hdiff_ne : (G.neighborSet b \ {x, u}).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
          have hle := Set.ncard_le_ncard hemp
          omega
        obtain ⟨y, hby, hy_not⟩ := hdiff_ne
        have hyx : y ≠ x := fun h ↦ hy_not (Or.inl h)
        have hyu : y ≠ u := fun h ↦ hy_not (Or.inr h)
        have hya : y ≠ a := fun h ↦ hnab (h ▸ hby).symm
        exact ⟨y, fun hx ↦ hx.elim hya hyu, hyx.symm, not_adj_of_cliqueFree_three htri hbx hby⟩
  · intro x _
    by_cases hxa : G.Adj x a
    · have hnxu : ¬ G.Adj x u := not_adj_of_cliqueFree_three htri hxa.symm hau
      obtain ⟨y, hxy, hya⟩ := exists_adj_ne_of_not_isIsolated_of_not_isLeaf (hniso x) (hnoleaf x) a
      exact ⟨y, fun hx ↦ hx.elim hya fun h ↦ hnxu (h ▸ hxy), hxy⟩
    · obtain ⟨y, hxy, hyu⟩ := exists_adj_ne_of_not_isIsolated_of_not_isLeaf (hniso x) (hnoleaf x) u
      exact ⟨y, fun hx ↦ hx.elim (fun h ↦ hxa (h ▸ hxy)) hyu, hxy⟩

/-- For a finite triangle-free graph `G` on at least `6` vertices, if `a` and `b` are non-adjacent
vertices such that `N_G(a) ∩ N_G(b)`, `N_G(a) \ N_G(b)`, and `N_G(b) \ N_G(a)` are all nonempty
and `V = N_G[a] ∪ N_G[b]`, then `complementaryPrism G` admits a `roleGraph3₄`-role assignment. -/
theorem hasRoleAssignment_of_triangleFree_cover_six {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hcard : 6 ≤ Fintype.card V) (htri : G.CliqueFree 3)
    {a b : V} (hnab : ¬ G.Adj a b)
    (hinter : (G.neighborSet a ∩ G.neighborSet b).Nonempty)
    (hdiff_ab : (G.neighborSet a \ G.neighborSet b).Nonempty)
    (hdiff_ba : (G.neighborSet b \ G.neighborSet a).Nonempty)
    (hcov : ∀ x : V, x = a ∨ G.Adj a x ∨ x = b ∨ G.Adj b x) :
    HasRoleAssignment (complementaryPrism G) roleGraph3₄ := by
  classical
  let ⟨u, hau, hbu⟩ := hinter
  let ⟨va, hava, hnbva⟩ := hdiff_ab
  let ⟨vb, hbvb, hnavb⟩ := hdiff_ba
  have hab_ne : a ≠ b := fun h ↦ hnbva (h ▸ hava)
  have ha_nonleaf : ¬ G.IsLeaf a := fun ha_leaf ↦
    (fun h : u = va ↦ hnbva (h ▸ hbu)) (ha_leaf.eq_of_adj hau hava)
  have hb_nonleaf : ¬ G.IsLeaf b := fun hb_leaf ↦
    (fun h : u = vb ↦ hnavb (h ▸ hau)) (hb_leaf.eq_of_adj hbu hbvb)
  by_cases hleaf : ∃ f : V, G.IsLeaf f
  · obtain ⟨f, hf⟩ := hleaf
    rcases hcov f with hfa | haf | hfb | hbf
    · exact absurd (hfa ▸ hf) ha_nonleaf
    · exact triangleFree_cover_leaf_side G htri hab_ne hinter hdiff_ba hf haf
    · exact absurd (hfb ▸ hf) hb_nonleaf
    · exact triangleFree_cover_leaf_side G htri hab_ne.symm
        (Set.inter_comm (G.neighborSet b) (G.neighborSet a) ▸ hinter) hdiff_ab hf hbf
  · push Not at hleaf
    have hcard_3 : 3 ≤ (G.neighborSet a).ncard ∨ 3 ≤ (G.neighborSet b).ncard := by
      by_contra hlt
      push Not at hlt
      have huniv_sub : (Set.univ : Set V) ⊆ {a, b} ∪ (G.neighborSet a ∪ G.neighborSet b) := by
        intro x _
        rcases hcov x with h | h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
      have huniv_card : (Set.univ : Set V).ncard = Fintype.card V := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      have hle1 : Fintype.card V ≤ ({a, b} ∪ (G.neighborSet a ∪ G.neighborSet b)).ncard :=
        huniv_card ▸ Set.ncard_le_ncard huniv_sub
      have hle2 : ({a, b} ∪ (G.neighborSet a ∪ G.neighborSet b)).ncard ≤
          ({a, b} : Set V).ncard + (G.neighborSet a ∪ G.neighborSet b).ncard :=
        Set.ncard_union_le _ _
      have hpair : ({a, b} : Set V).ncard ≤ 2 := (Set.ncard_insert_le a {b}).trans (by simp)
      have hsub_u : ({u} : Set V) ⊆ G.neighborSet a ∩ G.neighborSet b :=
        Set.singleton_subset_iff.mpr ⟨hau, hbu⟩
      have hinter_pos : 1 ≤ (G.neighborSet a ∩ G.neighborSet b).ncard := by
        simpa using Set.ncard_le_ncard hsub_u
      have hunion_eq := Set.ncard_union_add_ncard_inter (G.neighborSet a) (G.neighborSet b)
      omega
    rcases hcard_3 with hca | hcb
    · refine triangleFree_cover_leafless_side G htri (fun h ↦ hnab h.symm)
        (Set.inter_comm (G.neighborSet b) (G.neighborSet a) ▸ hinter) hdiff_ba ?_ hleaf hca
      intro x; have := hcov x; tauto
    · exact triangleFree_cover_leafless_side G htri hnab hinter hdiff_ab hcov hleaf hcb

/-- For a finite triangle-free graph `G` on at least `6` vertices, if `a` and `b` are non-adjacent
vertices such that `N_G(a) ∩ N_G(b)` and `N_G(a) \ N_G(b)` are nonempty and `V ≠ N_G[a] ∪ {b}`,
then `complementaryPrism G` admits a `roleGraph3₄`-role assignment. -/
theorem hasRoleAssignment_of_triangleFree_six {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hcard : 6 ≤ Fintype.card V) (htri : G.CliqueFree 3)
    {a b : V} (hnab : ¬ G.Adj a b)
    (hinter : (G.neighborSet a ∩ G.neighborSet b).Nonempty)
    (hdiff_ab : (G.neighborSet a \ G.neighborSet b).Nonempty)
    (hw₀ : ∃ w : V, w ≠ a ∧ ¬ G.Adj a w ∧ w ≠ b) :
    HasRoleAssignment (complementaryPrism G) roleGraph3₄ := by
  classical
  by_cases h44 : ∃ a' b' : V, ¬ G.IsIsolated a' ∧ ¬ G.IsIsolated b' ∧ ¬ G.Adj a' b' ∧
      G.IsIndepSet (G.neighborSet a') ∧ G.neighborSet b' ⊆ G.neighborSet a' ∧
      G.neighborSet b' ≠ G.neighborSet a' ∧ ∃ w : V, w ≠ a' ∧ ¬ G.Adj a' w ∧ w ≠ b'
  · obtain ⟨a', b', ha', hb', hnab', hindep', hsub', hne', hw'⟩ := h44
    exact hasRoleAssignment_of_nested_independent_neighborhood G ha' hb' hnab' hindep' hsub'
      hne' hw'
  let ⟨u, hau, hbu⟩ := hinter
  let ⟨v, hav, hnbv⟩ := hdiff_ab
  have ha_niso : ¬ G.IsIsolated a := fun h ↦ h u hau
  have hb_niso : ¬ G.IsIsolated b := fun h ↦ h u hbu
  have hab_ne : a ≠ b := fun h ↦ hnbv (h ▸ hav)
  have hdiff_ba : (G.neighborSet b \ G.neighborSet a).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hne_ba : G.neighborSet b ≠ G.neighborSet a := fun h ↦ hnbv (h ▸ hav)
    exact h44 ⟨a, b, ha_niso, hb_niso, hnab, G.isIndepSet_neighborSet_of_triangleFree htri a,
      hemp, hne_ba, hw₀⟩
  by_cases hcov : ∀ x : V, x = a ∨ G.Adj a x ∨ x = b ∨ G.Adj b x
  · exact hasRoleAssignment_of_triangleFree_cover_six G hcard htri hnab hinter hdiff_ab hdiff_ba
      hcov
  push Not at hcov
  obtain ⟨w, hwa, hnaw, hwb, hnbw⟩ := hcov
  have hu_niso : ¬ G.IsIsolated u := fun h ↦ h a hau.symm
  let I : Set V := {x | G.neighborSet x = G.neighborSet b}
  have haI : a ∉ I := fun h ↦ hnbv (h ▸ hav)
  have hI_not_adj_a : ∀ x ∈ I, x ≠ a ∧ ¬ G.Adj a x := fun x hx ↦ by
    have hxu : G.Adj x u := show u ∈ G.neighborSet x from hx.symm ▸ hbu
    exact ⟨fun h ↦ haI (h ▸ hx),
      fun hax ↦ not_adj_of_cliqueFree_three htri hau.symm hxu.symm hax⟩
  have hI_disj_nb : ∀ x ∈ G.neighborSet b, ¬ G.IsIsolated x ∧ x ∉ I := fun x hx ↦ by
    refine ⟨fun h ↦ h b hx.symm, fun hxI ↦ G.loopless.irrefl x ?_⟩
    exact show x ∈ G.neighborSet x from hxI.symm ▸ hx
  refine hasRoleAssignment_of_template3₄ G (I := I) (B := G.neighborSet b)
    (a := a) (b₀ := b) (u_a := v) (v_a := u) (w := w)
    rfl hbu hau hav (fun h ↦ (hI_not_adj_a v h).2 hav) hnbv
    hwa hnaw hwb hnbw hI_disj_nb ?_ hI_not_adj_a ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun x hx y hxy ↦ hx ▸ hxy
  · exact fun x hx _ hxb ↦ (hI_disj_nb b (hx ▸ hxb)).2 rfl
  · exact fun x hx hxv ↦ hnbv (hx ▸ hxv)
  · exact fun x hx ↦ ⟨b, rfl, hx.symm⟩
  · intro x hxb hnax
    refine ⟨?_, ⟨u, hau, fun h ↦ hnax (h ▸ hau), not_adj_of_cliqueFree_three htri hxb hbu⟩⟩
    have hnsub_xu : ¬ G.neighborSet x ⊆ G.neighborSet u := by
      intro hsub_xu
      have hx_niso : ¬ G.IsIsolated x := (hI_disj_nb x hxb).1
      have hnux : ¬ G.Adj u x := not_adj_of_cliqueFree_three htri hbu hxb
      have hne_xu : G.neighborSet x ≠ G.neighborSet u := fun h ↦ by
        have hxa_mem : a ∈ G.neighborSet x := h.symm ▸ (show a ∈ G.neighborSet u from hau.symm)
        exact hnax hxa_mem.symm
      have hvu : v ≠ u := fun h ↦ hnbv (h ▸ hbu)
      have hnuv : ¬ G.Adj u v := not_adj_of_cliqueFree_three htri hau hav
      have hvx : v ≠ x := fun h ↦ hnbv (h ▸ hxb)
      exact h44 ⟨u, x, hu_niso, hx_niso, hnux,
        G.isIndepSet_neighborSet_of_triangleFree htri u, hsub_xu, hne_xu, v, hvu, hnuv, hvx⟩
    obtain ⟨y, hxy, hnyu⟩ := Set.not_subset.mp hnsub_xu
    refine ⟨y, hxy, fun hyI ↦ ?_, fun h ↦ hnyu (h ▸ hau.symm),
      fun hby ↦ not_adj_of_cliqueFree_three htri hxb hby hxy⟩
    have hyu_mem : u ∈ G.neighborSet y := hyI.symm ▸ hbu
    exact hnyu hyu_mem.symm
  · exact fun x hxb hax ↦
      ⟨v, hav, fun h ↦ hnbv (h ▸ hxb), not_adj_of_cliqueFree_three htri hax hav⟩
  · intro x hniso hxI hxa hnbx hax
    have hnsub_xb : ¬ G.neighborSet x ⊆ G.neighborSet b := by
      intro hsub_xb
      exact h44 ⟨b, x, hb_niso, hniso, hnbx,
        G.isIndepSet_neighborSet_of_triangleFree htri b, hsub_xb, hxI,
        a, hab_ne, fun h ↦ hnab h.symm, hxa.symm⟩
    obtain ⟨y, hxy, hy_nb⟩ := Set.not_subset.mp hnsub_xb
    exact ⟨y, hxy, fun hyI ↦ hnbx (hyI ▸ hxy.symm), fun h ↦ hax (h ▸ hxy.symm), hy_nb⟩

end TriangleFreeSix

end Papers.arxiv_2402_06068
