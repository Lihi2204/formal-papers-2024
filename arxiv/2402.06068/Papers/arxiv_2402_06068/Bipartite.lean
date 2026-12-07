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

public import Papers.arxiv_2402_06068.NoAssignment
public import Papers.arxiv_2402_06068.GeneralConstructions
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FinCases

/-!
# Three-Role Assignments on Complementary Prisms of Bipartite Graphs

Formalizes the complete characterization of complementary prisms of finite bipartite graphs that
admit a `3`-role assignment under standard Lean axioms:

* `hasRoleAssignment_connected_bipartite_side_two`: every connected bipartite graph whose smaller
  bipartition part has extended cardinality `2` (and larger part at least `2`) admits a
  `roleGraph3₂`-role assignment on its complementary prism.
* `hasKRoleAssignment_three_of_bipartite_not_completeBipartite`: if a finite bipartite graph has a
  nontrivial connected component not isomorphic to any `K_{n,m}` (`n, m ≥ 1`), then its
  complementary prism admits a `3`-role assignment.
* `hasKRoleAssignment_three_bipartite_with_isolated_iff`: characterization of `3`-role
  assignability for complementary prisms of finite bipartite graphs with isolated vertices.
* `hasKRoleAssignment_three_of_component_completeBipartite_ge_two`: a finite bipartite graph
  without isolated vertices having a connected component isomorphic to `K_{n,m}` with `n, m ≥ 2`
  admits a `3`-role assignment on its complementary prism.
* `hasRoleAssignment_starGraph` and `hasRoleAssignment_of_isStarGraph`: the complementary prism of
  `K_{1,m}` with `m ≥ 2` admits a `roleGraph3₂`-role assignment.
* `IsForbiddenBipartitePrismGraph`, `hasKRoleAssignment_three_bipartite_iff`, and
  `not_hasKRoleAssignment_three_of_card_le_one`: full characterization of `3`-role assignability
  for complementary prisms of finite bipartite graphs.

## Source correspondence

Corresponds to `prisma_polinimial-dmtcs.tex` (`arXiv:2402.06068v1`,
Section 5, Lemmas 5.1, 5.4, 5.5, and Theorems 5.2, 5.3, 5.6).
-/

public section

namespace Papers.arxiv_2402_06068

open SimpleGraph

/-! ### 1. Role-Assignment Witness and Graph-Sum Helpers -/

section Helpers

private lemma complementaryPrism_adj_swap {V : Type*} (G : SimpleGraph V) (v : V ⊕ V) :
    (complementaryPrism G).Adj v v.swap := by
  cases v <;> simp

private lemma roleGraph3₂_adj_iff_simple (x y : Fin 3) :
    roleGraph3₂.Adj x y ↔ (x = 0 → y = 1) ∧ (y = 0 → x = 1) ∧ ¬ (x = 1 ∧ y = 1) := by
  rw [roleGraph3₂_adj]
  revert x y; decide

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

private lemma hasRoleAssignment_of_completeGraph_sum_completeBipartiteOne {V : Type*}
    {G : SimpleGraph V} {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (e : G ≃g completeGraph (Fin k) ⊕g completeBipartiteGraph (Fin 1) (Fin m)) :
    HasRoleAssignment (complementaryPrism G) roleGraph3₂ := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Fin (m + 1)) := ⟨0, ⟨1, by omega⟩, by simp⟩
  let iso := e.trans (Iso.sumCongr Iso.refl (completeBipartiteFinOneIsoStar m))
  exact (hasRoleAssignment_iff_of_iso (complementaryPrismIsoOfIso iso) roleGraph3₂).mpr
    (hasRoleAssignment_completeGraph_sum_starGraph (α := Fin k) (0 : Fin (m + 1)))

private lemma hasRoleAssignment_of_isIsolatedPlusStar {V : Type*} {G : SimpleGraph V}
    (h : IsIsolatedPlusStar G) :
    HasRoleAssignment (complementaryPrism G) roleGraph3₂ :=
  let ⟨_, hm, ⟨e⟩⟩ := h
  hasRoleAssignment_of_completeGraph_sum_completeBipartiteOne le_rfl hm e

private lemma hasRoleAssignment_copiesK2_two :
    HasRoleAssignment (complementaryPrism (copiesK2 2)) roleGraph3₂ := by
  let eqv : Fin 2 × Fin 2 ≃ Fin 2 ⊕ Fin 2 :=
    { toFun := fun (i, b) ↦ if i = 0 then .inl b else .inr b
      invFun := Sum.elim (fun b ↦ (0, b)) (fun b ↦ (1, b))
      left_inv := fun (i, b) ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }
  let iso : copiesK2 2 ≃g completeGraph (Fin 2) ⊕g starGraph (0 : Fin 2) :=
    { toEquiv := eqv
      map_rel_iff' := fun {x y} ↦ by
        rcases x with ⟨i, b⟩; rcases y with ⟨j, c⟩
        fin_cases i <;> fin_cases j <;> fin_cases b <;> fin_cases c <;>
          simp [eqv, copiesK2_adj, starGraph_adj] }
  exact (hasRoleAssignment_iff_of_iso (complementaryPrismIsoOfIso iso) roleGraph3₂).mpr
    (hasRoleAssignment_completeGraph_sum_starGraph (α := Fin 2) (0 : Fin 2))

private lemma fin2_eq_one_of_ne_zero {x : Fin 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl h
  · rfl

private lemma fin2_eq_zero_of_ne_one {x : Fin 2} (h : x ≠ 1) : x = 0 := by
  fin_cases x
  · rfl
  · exact absurd rfl h

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma coloring_fin_two_bipartiteWith {V : Type*} {G : SimpleGraph V}
    (col : G.Coloring (Fin 2)) :
    G.IsBipartiteWith {v | col v = 0} {v | col v = 1} where
  disjoint := Set.disjoint_left.mpr fun _ h0 h1 ↦ absurd (h0.symm.trans h1) (by decide)
  mem_of_adj {u v} huv := by
    have hne := col.valid huv
    rcases fin2_cases (col u) with hu0 | hu1
    · exact Or.inl ⟨hu0, fin2_eq_one_of_ne_zero fun hv0 ↦ hne (hu0.trans hv0.symm)⟩
    · exact Or.inr ⟨hu1, fin2_eq_zero_of_ne_one fun hv1 ↦ hne (hu1.trans hv1.symm)⟩

private lemma isBipartite_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) : G.CliqueFree 3 :=
  Colorable.cliqueFree hbip (by decide)

end Helpers

/-! ### 2. Connected Bipartite Graphs With Smaller Side of Size Two -/

section ConnectedBipartiteSideTwo

/-- For a connected bipartite graph `G` with bipartition `(A, B)` satisfying `B.encard = 2` and
`2 ≤ A.encard`, the complementary prism `complementaryPrism G` admits a `roleGraph3₂`-role
assignment. -/
theorem hasRoleAssignment_connected_bipartite_side_two {V : Type*}
    (G : SimpleGraph V) (hconn : G.Connected) {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (hB : B.encard = 2) (hA : 2 ≤ A.encard) :
    HasRoleAssignment (complementaryPrism G) roleGraph3₂ := by
  classical
  obtain ⟨a, b, hab, hB_eq⟩ := Set.encard_eq_two.mp hB
  have haB : a ∈ B := hB_eq ▸ Set.mem_insert a {b}
  have hbB : b ∈ B := hB_eq ▸ Set.mem_insert_of_mem a rfl
  have : Nontrivial V := ⟨a, b, hab⟩
  have hcov : ∀ x : V, (x ∈ A ∧ ∃ y ∈ B, G.Adj x y) ∨ (x ∈ B ∧ ∃ y ∈ A, G.Adj x y) := fun x ↦ by
    obtain ⟨y, hxy⟩ := exists_adj_iff_not_isIsolated.mpr (hconn.preconnected.not_isIsolated x)
    rcases hbip.mem_of_adj hxy with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
    · exact Or.inl ⟨hxA, y, hyB, hxy⟩
    · exact Or.inr ⟨hxB, y, hyA, hxy⟩
  have hex_u : ∃ u ∈ A, G.Adj a u ∧ G.Adj b u := by
    obtain ⟨p, hp⟩ := hconn.preconnected.exists_isPath a b
    cases p with
    | nil => exact absurd rfl hab
    | @cons _ u _ hau p₁ =>
      have huA : u ∈ A := hbip.mem_of_mem_adj' haB hau.symm
      have hub : u ≠ b := fun h ↦ Set.disjoint_left.mp hbip.disjoint huA (h ▸ hbB)
      cases p₁ with
      | nil => exact absurd rfl hub
      | @cons _ z _ huz p₂ =>
        have hzB : z ∈ B := hbip.mem_of_mem_adj huA huz
        have ha_not : a ∉ (Walk.cons huz p₂).support := (Walk.cons_isPath_iff hau _).mp hp |>.2
        have hz_mem : z ∈ (Walk.cons huz p₂).support :=
          List.mem_cons_of_mem u p₂.start_mem_support
        have hza : z ≠ a := fun h ↦ ha_not (h ▸ hz_mem)
        have hzb : z = b := by
          have hz_ab : z = a ∨ z = b := by simpa [hB_eq] using hzB
          exact hz_ab.resolve_left hza
        exact ⟨u, huA, hau, hzb ▸ huz.symm⟩
  obtain ⟨u, huA, hau, hbu⟩ := hex_u
  have huB : u ∉ B := Set.disjoint_left.mp hbip.disjoint huA
  obtain ⟨a', ha'A, ha'u⟩ :=
    Set.exists_ne_of_one_lt_encard (lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) hA) u
  have hA_indep : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := fun x hx y hy hxy ↦
    Set.disjoint_left.mp hbip.disjoint hy (hbip.mem_of_mem_adj hx hxy)
  have hB_indep : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := fun x hx y hy hxy ↦
    Set.disjoint_left.mp hbip.disjoint (hbip.mem_of_mem_adj' hx hxy.symm) hy
  let pL : V → Fin 3 := fun x ↦ if x = u then 0 else if x ∈ B then 1 else 2
  let pR : V → Fin 3 := fun x ↦ if x = u then 1 else 2
  let p : V ⊕ V → Fin 3 := Sum.elim pL pR
  have hpL0 : ∀ x, pL x = 0 ↔ x = u := fun x ↦ by
    by_cases h1 : x = u <;> by_cases h2 : x ∈ B <;> simp [pL, h1, h2]
  have hpL1 : ∀ x, pL x = 1 ↔ x ∈ B := fun x ↦ by
    by_cases h1 : x = u
    · subst x; simp [pL, huB]
    · by_cases h2 : x ∈ B <;> simp [pL, h1, h2]
  have hpL2 : ∀ x, pL x = 2 ↔ x ∈ A ∧ x ≠ u := fun x ↦ by
    rcases hcov x with ⟨hxA, _⟩ | ⟨hxB, _⟩
    · have hxB : x ∉ B := Set.disjoint_left.mp hbip.disjoint hxA
      by_cases h1 : x = u <;> simp [pL, h1, hxA, hxB]
    · have hxA : x ∉ A := Set.disjoint_right.mp hbip.disjoint hxB
      have h1 : x ≠ u := fun h ↦ huB (h ▸ hxB)
      simp [pL, h1, hxA, hxB]
  have hpR0 : ∀ x, pR x ≠ 0 := fun x ↦ by by_cases h1 : x = u <;> simp [pR, h1]
  have hpR1 : ∀ x, pR x = 1 ↔ x = u := fun x ↦ by by_cases h1 : x = u <;> simp [pR, h1]
  have hpR2 : ∀ x, pR x = 2 ↔ x ≠ u := fun x ↦ by by_cases h1 : x = u <;> simp [pR, h1]
  refine ⟨p, isRoleAssignment_roleGraph3₂_of_witnesses ⟨.inl u, (hpL0 u).mpr rfl⟩ ?_ ?_ ?_ ?_⟩
  · rintro (x | x) (y | y) huv hu
    · have hxu : x = u := (hpL0 x).mp hu
      subst x
      exact (hpL1 y).mpr (hbip.mem_of_mem_adj huA huv)
    · obtain rfl : x = y := huv
      exact (hpR1 x).mpr ((hpL0 x).mp hu)
    · exact absurd hu (hpR0 x)
    · exact absurd hu (hpR0 x)
  · rintro (x | x) (y | y) huv hu hv
    · exact hB_indep x ((hpL1 x).mp hu) y ((hpL1 y).mp hv) huv
    · obtain rfl : x = y := huv
      exact huB (((hpR1 x).mp hv) ▸ (hpL1 x).mp hu)
    · obtain rfl : x = y := huv
      exact huB (((hpR1 x).mp hu) ▸ (hpL1 x).mp hv)
    · simp only [complementaryPrism_adj_inr_inr, compl_adj] at huv
      exact huv.1 (((hpR1 x).mp hu).trans ((hpR1 y).mp hv).symm)
  · rintro (x | x) hv
    · have hxB : x ∈ B := (hpL1 x).mp hv
      have hxu_adj : G.Adj x u := by
        have hx_ab : x = a ∨ x = b := by simpa [hB_eq] using hxB
        rcases hx_ab with rfl | rfl <;> assumption
      have hxu_ne : x ≠ u := fun h ↦ huB (h ▸ hxB)
      exact ⟨⟨.inl u, hxu_adj, (hpL0 u).mpr rfl⟩, ⟨.inr x, rfl, (hpR2 x).mpr hxu_ne⟩⟩
    · have hxu : x = u := (hpR1 x).mp hv
      subst x
      exact ⟨⟨.inl u, rfl, (hpL0 u).mpr rfl⟩,
        ⟨.inr a', ⟨ha'u.symm, hA_indep u huA a' ha'A⟩, (hpR2 a').mpr ha'u⟩⟩
  · rintro (x | x) hv
    · obtain ⟨hxA, hxu⟩ := (hpL2 x).mp hv
      rcases hcov x with ⟨_, y, hyB, hxy⟩ | ⟨hxB, _⟩
      · exact ⟨⟨.inl y, hxy, (hpL1 y).mpr hyB⟩, ⟨.inr x, rfl, (hpR2 x).mpr hxu⟩⟩
      · exact absurd hxB (Set.disjoint_left.mp hbip.disjoint hxA)
    · have hxu : x ≠ u := (hpR2 x).mp hv
      rcases hcov x with ⟨hxA, _⟩ | ⟨hxB, _⟩
      · exact ⟨⟨.inr u, ⟨hxu, hA_indep x hxA u huA⟩, (hpR1 u).mpr rfl⟩,
          ⟨.inl x, rfl, (hpL2 x).mpr ⟨hxA, hxu⟩⟩⟩
      · obtain ⟨y, hyB, hyx⟩ : ∃ y ∈ B, y ≠ x := by
          by_cases hxa : x = a
          · exact ⟨b, hbB, hxa ▸ hab.symm⟩
          · exact ⟨a, haB, Ne.symm hxa⟩
        have hyu : y ≠ u := fun h ↦ huB (h ▸ hyB)
        exact ⟨⟨.inl x, rfl, (hpL1 x).mpr hxB⟩,
          ⟨.inr y, ⟨hyx.symm, hB_indep x hxB y hyB⟩, (hpR2 y).mpr hyu⟩⟩

private lemma hasRoleAssignment_connected_bipartite_side_two_ncard {V : Type*} [Finite V]
    (G : SimpleGraph V) (hconn : G.Connected) {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (hB : B.ncard = 2) (hA : 2 ≤ A.ncard) :
    HasRoleAssignment (complementaryPrism G) roleGraph3₂ :=
  hasRoleAssignment_connected_bipartite_side_two G hconn hbip
    (B.toFinite.cast_ncard_eq.symm.trans (by simp [hB]))
    (A.toFinite.cast_ncard_eq ▸ (by exact_mod_cast hA))

end ConnectedBipartiteSideTwo

/-! ### 3. Bipartite Graphs With a Non-Complete-Bipartite Component -/

section NonCompleteBipartiteComponent

private lemma isCompleteBipartiteGraph_of_coloring_complete {W : Type*} [Finite W]
    {H : SimpleGraph W} (col : H.Coloring (Fin 2))
    (h0 : {w : W | col w = 0}.Nonempty) (h1 : {w : W | col w = 1}.Nonempty)
    (hall : ∀ x y : W, col x = 0 → col y = 1 → H.Adj x y) :
    IsCompleteBipartiteGraph H := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let A : Set W := {w | col w = 0}
  let B : Set W := {w | col w = 1}
  let eA : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let eB : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  let eqv : W ≃ Fin (Fintype.card A) ⊕ Fin (Fintype.card B) :=
    { toFun := fun w ↦ if hw : col w = 0 then .inl (eA ⟨w, hw⟩)
        else .inr (eB ⟨w, fin2_eq_one_of_ne_zero hw⟩)
      invFun := Sum.elim (fun i ↦ (eA.symm i).1) (fun j ↦ (eB.symm j).1)
      left_inv := fun w ↦ by
        by_cases hw : col w = 0 <;> simp [hw]
      right_inv := by
        rintro (i | j)
        · have hi : col (eA.symm i).1 = 0 := (eA.symm i).2
          simp [hi]
        · have hj : col (eB.symm j).1 = 1 := (eB.symm j).2
          have hj0 : col (eB.symm j).1 ≠ 0 := by rw [hj]; decide
          simp [hj0] }
  obtain ⟨w₀, hw₀⟩ := h0
  obtain ⟨w₁, hw₁⟩ := h1
  have hn : 1 ≤ Fintype.card A := Fintype.card_pos_iff.mpr ⟨⟨w₀, hw₀⟩⟩
  have hm : 1 ≤ Fintype.card B := Fintype.card_pos_iff.mpr ⟨⟨w₁, hw₁⟩⟩
  refine ⟨Fintype.card A, Fintype.card B, hn, hm, ⟨⟨eqv, fun {x y} ↦ ?_⟩⟩⟩
  by_cases hx : col x = 0 <;> by_cases hy : col y = 0
  · have hnadj : ¬ H.Adj x y := fun hadj ↦ col.valid hadj (hx.trans hy.symm)
    simp [eqv, hx, hy, hnadj]
  · simp [eqv, hx, hy, hall x y hx (fin2_eq_one_of_ne_zero hy)]
  · simp [eqv, hx, hy, (hall y x hy (fin2_eq_one_of_ne_zero hx)).symm]
  · have hnadj : ¬ H.Adj x y := fun hadj ↦ col.valid hadj
      ((fin2_eq_one_of_ne_zero hx).trans (fin2_eq_one_of_ne_zero hy).symm)
    simp [eqv, hx, hy, hnadj]

private lemma walk_even_iff_color_eq {V : Type*} {G : SimpleGraph V}
    (col : G.Coloring (Fin 2)) {u v : V} (p : G.Walk u v) :
    Even p.length ↔ col u = col v := by
  induction p with
  | nil => simp
  | @cons x y z hxy q ih =>
    rw [Walk.length_cons, Nat.even_add_one, ih]
    have hne := col.valid hxy
    rcases fin2_cases (col x) with hx | hx <;>
      rcases fin2_cases (col y) with hy | hy <;>
      rcases fin2_cases (col z) with hz | hz <;>
      simp_all

/-- If a finite bipartite graph `G` has a nontrivial connected component not isomorphic to any
complete bipartite graph `K_{n,m}` (`n, m ≥ 1`), then `complementaryPrism G` admits a `3`-role
assignment. -/
theorem hasKRoleAssignment_three_of_bipartite_not_completeBipartite {V : Type*} [Finite V]
    (G : SimpleGraph V) (hbip : G.IsBipartite)
    (hnot : ¬ EveryNontrivialComponentCompleteBipartite G) :
    HasKRoleAssignment (complementaryPrism G) 3 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [everyNontrivialComponentCompleteBipartite_iff] at hnot
  push Not at hnot
  obtain ⟨C, hntC, hnotK⟩ := hnot
  have htri : G.CliqueFree 3 := isBipartite_cliqueFree_three hbip
  obtain ⟨col⟩ := hbip
  let colC : C.toSimpleGraph.Coloring (Fin 2) :=
    ⟨fun x ↦ col x.1, fun {x y} hxy ↦ col.valid hxy⟩
  obtain ⟨c₁, c₂, hc12⟩ := hntC
  obtain ⟨d₁, hd₁⟩ := Reachable.nonempty_neighborSet_left
    (Subtype.coe_ne_coe.mpr hc12) (C.reachable_of_mem_supp c₁.2 c₂.2)
  have hd₁C : d₁ ∈ C := C.mem_supp_of_adj_mem_supp c₁.2 hd₁
  have hcol_01 : {x : C | colC x = 0}.Nonempty ∧ {x : C | colC x = 1}.Nonempty := by
    have hne := col.valid hd₁
    rcases fin2_cases (col c₁.1) with hc0 | hc1
    · exact ⟨⟨c₁, hc0⟩, ⟨⟨d₁, hd₁C⟩, fin2_eq_one_of_ne_zero fun hd0 ↦ hne (hc0.trans hd0.symm)⟩⟩
    · exact ⟨⟨⟨d₁, hd₁C⟩, fin2_eq_zero_of_ne_one fun hd1 ↦ hne (hc1.trans hd1.symm)⟩, ⟨c₁, hc1⟩⟩
  have hex_nonadj : ∃ x y : C, col x.1 = 0 ∧ col y.1 = 1 ∧ ¬ G.Adj x.1 y.1 := by
    by_contra hnone; push Not at hnone
    exact hnotK (isCompleteBipartiteGraph_of_coloring_complete colC hcol_01.1 hcol_01.2
      fun x y hx hy ↦ hnone x y hx hy)
  obtain ⟨⟨a₀, ha₀C⟩, ⟨b₀, hb₀C⟩, ha₀_col, hb₀_col, hnab₀⟩ := hex_nonadj
  have hreach₀ : G.Reachable a₀ b₀ := C.reachable_of_mem_supp ha₀C hb₀C
  obtain ⟨p, hp_len⟩ := hreach₀.exists_walk_length_eq_dist
  have hp_not_even : ¬ Even p.length := by
    rw [walk_even_iff_color_eq col p, ha₀_col, hb₀_col]; decide
  have hp_ne_one : p.length ≠ 1 := fun h1 ↦
    hnab₀ (SimpleGraph.dist_eq_one_iff_adj.mp (hp_len.symm.trans h1))
  have hp_ge3 : 3 ≤ p.length := by
    rcases Nat.even_or_odd' p.length with ⟨k, hk | hk⟩
    · exact absurd ⟨k, by omega⟩ hp_not_even
    · omega
  obtain ⟨u₁, u₂, u₃, h01, h12, h23, p', hp_eq⟩ :
      ∃ u₁ u₂ u₃ : V, ∃ (h01 : G.Adj a₀ u₁) (h12 : G.Adj u₁ u₂) (h23 : G.Adj u₂ u₃)
        (p' : G.Walk u₃ b₀), p = Walk.cons h01 (Walk.cons h12 (Walk.cons h23 p')) := by
    cases p with
    | nil => simp at hp_ge3
    | @cons _ u₁ _ h01 p₁ =>
      cases p₁ with
      | nil => simp at hp_ge3
      | @cons _ u₂ _ h12 p₂ =>
        cases p₂ with
        | nil => simp at hp_ge3
        | @cons _ u₃ _ h23 p' => exact ⟨u₁, u₂, u₃, h01, h12, h23, p', rfl⟩
  have hdist_eq : G.dist a₀ b₀ = p'.length + 3 := by
    simpa [hp_eq, Walk.length_cons, Nat.add_assoc] using hp_len.symm
  have hu₁_col : col u₁ = 1 :=
    fin2_eq_one_of_ne_zero fun h0 ↦ col.valid h01 (ha₀_col.trans h0.symm)
  have hu₂_col : col u₂ = 0 :=
    fin2_eq_zero_of_ne_one fun h1 ↦ col.valid h12 (hu₁_col.trans h1.symm)
  have hu₃_col : col u₃ = 1 :=
    fin2_eq_one_of_ne_zero fun h0 ↦ col.valid h23 (hu₂_col.trans h0.symm)
  have ha₀_ne_u₂ : a₀ ≠ u₂ := fun h ↦ by
    have hle : G.dist a₀ b₀ ≤ (Walk.cons (h ▸ h23) p').length := G.dist_le _
    rw [hdist_eq, Walk.length_cons] at hle
    omega
  have hna₀_u₃ : ¬ G.Adj a₀ u₃ := fun hadj ↦ by
    have hle : G.dist a₀ b₀ ≤ (Walk.cons hadj p').length := G.dist_le _
    rw [hdist_eq, Walk.length_cons] at hle
    omega
  have hu₁_ne_u₃ : u₁ ≠ u₃ := fun h ↦ hna₀_u₃ (h ▸ h01)
  have hna₀_u₂ : ¬ G.Adj a₀ u₂ := fun hadj ↦ col.valid hadj (ha₀_col.trans hu₂_col.symm)
  let A₀ : Set V := {v | col v = 0}
  let B₀ : Set V := {v | col v = 1}
  have hbip_AB : G.IsBipartiteWith A₀ B₀ := coloring_fin_two_bipartiteWith col
  have hA₀_ge2 : 2 ≤ A₀.ncard := by
    have hsub : ({a₀, u₂} : Set V) ⊆ A₀ := fun x hx ↦ by
      rcases hx with rfl | rfl <;> assumption
    simpa [Set.ncard_pair ha₀_ne_u₂] using Set.ncard_le_ncard hsub
  have hB₀_ge2 : 2 ≤ B₀.ncard := by
    have hsub : ({u₁, u₃} : Set V) ⊆ B₀ := fun x hx ↦ by
      rcases hx with rfl | rfl <;> assumption
    simpa [Set.ncard_pair hu₁_ne_u₃] using Set.ncard_le_ncard hsub
  by_cases hw : ∃ w : V, w ≠ u₂ ∧ ¬ G.Adj u₂ w ∧ w ≠ a₀
  · by_cases hcard6 : 6 ≤ Fintype.card V
    · exact ⟨roleGraph3₄, hasRoleAssignment_of_triangleFree_six G hcard6 htri
        (fun h ↦ hna₀_u₂ h.symm) ⟨u₁, h12.symm, h01⟩ ⟨u₃, h23, hna₀_u₃⟩ hw⟩
    · obtain ⟨w, hwu₂, hnu₂w, hwa₀⟩ := hw
      have hwu₁ : w ≠ u₁ := fun h ↦ hnu₂w (h ▸ h12.symm)
      have hwu₃ : w ≠ u₃ := fun h ↦ hnu₂w (h ▸ h23)
      have ha₀u₁ : a₀ ≠ u₁ := G.ne_of_adj h01
      have ha₀u₃ : a₀ ≠ u₃ := fun h ↦ absurd (ha₀_col.symm.trans (h ▸ hu₃_col)) (by decide)
      have hu₁u₂ : u₁ ≠ u₂ := G.ne_of_adj h12
      have hu₂u₃ : u₂ ≠ u₃ := G.ne_of_adj h23
      let S5 : Finset V := {a₀, u₁, u₂, u₃, w}
      have hS5_card : S5.card = 5 := by
        simp [S5, ha₀u₁, ha₀_ne_u₂, ha₀u₃, hwa₀.symm, hu₁u₂, hu₁_ne_u₃, hwu₁.symm,
          hu₂u₃, hwu₂.symm, hwu₃.symm]
      have hle5 : 5 ≤ Fintype.card V := hS5_card ▸ Finset.card_le_univ S5
      have hcard5 : Fintype.card V = 5 := by omega
      have hS5_univ : S5 = Finset.univ :=
        Finset.eq_univ_of_card S5 (hS5_card.trans hcard5.symm)
      have hmem5 : ∀ x : V, x = a₀ ∨ x = u₁ ∨ x = u₂ ∨ x = u₃ ∨ x = w := fun x ↦ by
        have hx : x ∈ S5 := hS5_univ ▸ Finset.mem_univ x
        simpa [S5] using hx
      by_cases hconn : G.Connected
      · have hAB_univ : A₀ ∪ B₀ = Set.univ := Set.ext fun x ↦ by
          simp only [Set.mem_union, Set.mem_univ, iff_true, A₀, B₀, Set.mem_ofPred_eq]
          exact fin2_cases (col x)
        have hsum : A₀.ncard + B₀.ncard = 5 := by
          have h1 := Set.ncard_union_eq hbip_AB.disjoint
          rw [hAB_univ, Set.ncard_univ, Nat.card_eq_fintype_card, hcard5] at h1
          exact h1.symm
        rcases (by omega : B₀.ncard = 2 ∨ A₀.ncard = 2) with hB2 | hA2
        · exact ⟨roleGraph3₂,
            hasRoleAssignment_connected_bipartite_side_two_ncard G hconn hbip_AB hB2 hA₀_ge2⟩
        · exact ⟨roleGraph3₂,
            hasRoleAssignment_connected_bipartite_side_two_ncard G hconn hbip_AB.symm hA2 hB₀_ge2⟩
      · have hr_four : ∀ z : V, z ≠ w → G.Reachable a₀ z := fun z hzw ↦ by
          rcases hmem5 z with hz | hz | hz | hz | hz <;> subst z
          · exact Reachable.rfl
          · exact h01.reachable
          · exact h01.reachable.trans h12.reachable
          · exact h01.reachable.trans (h12.reachable.trans h23.reachable)
          · exact absurd rfl hzw
        have hw_not_reach : ¬ G.Reachable a₀ w := fun hrw ↦ hconn <|
          SimpleGraph.connected_iff _ |>.mpr ⟨fun x y ↦ by
            have hr : ∀ z : V, G.Reachable a₀ z := fun z ↦
              if h : z = w then h ▸ hrw else hr_four z h
            exact (hr x).symm.trans (hr y), ⟨a₀⟩⟩
        have hw_iso : G.IsIsolated w := fun z hzw ↦
          if h : z = w then G.loopless.irrefl w (h ▸ hzw)
          else hw_not_reach ((hr_four z h).trans hzw.symm.reachable)
        have hu₃_leaf : G.IsLeaf u₃ := ⟨u₂, h23.symm, fun z hu₃z ↦ by
          rcases hmem5 z with hz | hz | hz | hz | hz <;> subst z
          · exact absurd hu₃z.symm hna₀_u₃
          · exact absurd (col.valid hu₃z) (by simp [hu₃_col, hu₁_col])
          · rfl
          · exact absurd hu₃z (G.loopless.irrefl u₃)
          · exact absurd hu₃z.symm (hw_iso u₃)⟩
        have hu₁_nonleaf : ¬ G.IsLeaf u₁ := fun hl ↦
          ha₀_ne_u₂ (hl.eq_of_adj h01.symm h12)
        exact ⟨roleGraph3₄, hasRoleAssignment_of_leaf_independent_neighborhood G hu₃_leaf
          h23.symm (G.isIndepSet_neighborSet_of_triangleFree htri u₂) h12.symm hu₁_nonleaf
          ⟨w, hwu₁, fun h ↦ hw_iso u₁ h.symm, hwu₃⟩⟩
  · push Not at hw
    have hA₀_eq : A₀ = {a₀, u₂} := Set.Subset.antisymm
      (fun x hxA ↦ by
        by_cases hxu₂ : x = u₂
        · exact Or.inr hxu₂
        · by_cases hxa₀ : x = a₀
          · exact Or.inl hxa₀
          · exact absurd (hw x hxu₂ (fun hadj ↦ col.valid hadj (hu₂_col.trans hxA.symm))) hxa₀)
      (fun x hx ↦ by rcases hx with rfl | rfl <;> assumption)
    have hconn : G.Connected := SimpleGraph.connected_iff _ |>.mpr ⟨fun x y ↦ by
      have hr : ∀ z : V, G.Reachable u₂ z := fun z ↦ by
        by_cases hzu₂ : z = u₂
        · subst hzu₂; exact Reachable.rfl
        · by_cases hza₀ : z = a₀
          · subst hza₀; exact h12.symm.reachable.trans h01.symm.reachable
          · by_cases hadj : G.Adj u₂ z
            · exact hadj.reachable
            · exact absurd (hw z hzu₂ hadj) hza₀
      exact (hr x).symm.trans (hr y), ⟨u₂⟩⟩
    have hA₀_two : A₀.ncard = 2 := by rw [hA₀_eq, Set.ncard_pair ha₀_ne_u₂]
    exact ⟨roleGraph3₂,
      hasRoleAssignment_connected_bipartite_side_two_ncard G hconn hbip_AB.symm hA₀_two hB₀_ge2⟩

end NonCompleteBipartiteComponent

/-! ### 4. Bipartite Graphs With Isolated Vertices -/

section BipartiteWithIsolated

/-- For a finite bipartite graph `G` with at least one isolated vertex, `complementaryPrism G`
admits a `3`-role assignment if and only if either some nontrivial connected component of `G` is
not complete bipartite or `G` is isomorphic to `K₁ ⊕g K_{1,m}` (`m ≥ 1`). -/
theorem hasKRoleAssignment_three_bipartite_with_isolated_iff {V : Type*} [Finite V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (hiso : ∃ a : V, G.IsIsolated a) :
    HasKRoleAssignment (complementaryPrism G) 3 ↔
      ¬ EveryNontrivialComponentCompleteBipartite G ∨ IsIsolatedPlusStar G := by
  classical
  constructor
  · intro h3
    by_contra hnot
    push Not at hnot
    exact not_hasKRoleAssignment_three_of_isolated_completeBipartite hbip hiso hnot.2 hnot.1 h3
  · rintro (hnot | hstar)
    · exact hasKRoleAssignment_three_of_bipartite_not_completeBipartite G hbip hnot
    · exact ⟨roleGraph3₂, hasRoleAssignment_of_isIsolatedPlusStar hstar⟩

end BipartiteWithIsolated

/-! ### 5. Complete Bipartite Components With Both Sides at Least Two -/

section ComponentCompleteBipartiteGeTwo

/-- If `G` is a bipartite graph without isolated vertices that has a connected component
isomorphic to `K_{n,m}` with `n, m ≥ 2`, then `complementaryPrism G` admits a `3`-role assignment.
-/
theorem hasKRoleAssignment_three_of_component_completeBipartite_ge_two {V : Type*}
    (G : SimpleGraph V) (hbip : G.IsBipartite) (hnoiso : ∀ v : V, ¬ G.IsIsolated v)
    (hcomp : ∃ C : G.ConnectedComponent, ∃ n m : ℕ, 2 ≤ n ∧ 2 ≤ m ∧
      Nonempty (C.toSimpleGraph ≃g completeBipartiteGraph (Fin n) (Fin m))) :
    HasKRoleAssignment (complementaryPrism G) 3 := by
  classical
  obtain ⟨C, n, m, hn, hm, ⟨e⟩⟩ := hcomp
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let j₀ : Fin m := ⟨0, by omega⟩
  let j₁ : Fin m := ⟨1, by omega⟩
  let u := (e.symm (.inl i₀)).1
  let u' := (e.symm (.inl i₁)).1
  let v := (e.symm (.inr j₀)).1
  let v' := (e.symm (.inr j₁)).1
  have huC : u ∈ C := (e.symm (.inl i₀)).2
  have hu'C : u' ∈ C := (e.symm (.inl i₁)).2
  have hvC : v ∈ C := (e.symm (.inr j₀)).2
  have hadj_C : ∀ x y : C, G.Adj x.1 y.1 ↔
      (completeBipartiteGraph (Fin n) (Fin m)).Adj (e x) (e y) :=
    fun x y ↦ e.map_adj_iff.symm
  have huv : G.Adj u v := by
    simpa [u, v] using (hadj_C (e.symm (.inl i₀)) (e.symm (.inr j₀))).mpr (by simp)
  have huv' : G.Adj u v' := by
    simpa [u, v'] using (hadj_C (e.symm (.inl i₀)) (e.symm (.inr j₁))).mpr (by simp)
  have hu'v : G.Adj u' v := by
    simpa [u', v] using (hadj_C (e.symm (.inl i₁)) (e.symm (.inr j₀))).mpr (by simp)
  have hv'_not_uv : v' ∉ ({u, v} : Set V) := by
    rintro (h | h)
    · exact absurd (e.symm.injective (Subtype.ext h)) (by simp)
    · exact absurd (e.symm.injective (Subtype.ext h)) (by simp [j₀, j₁])
  have hu'_not_uv : u' ∉ ({u, v} : Set V) := by
    rintro (h | h)
    · exact absurd (e.symm.injective (Subtype.ext h)) (by simp [i₀, i₁])
    · exact absurd (e.symm.injective (Subtype.ext h)) (by simp)
  by_cases hconn_two : G.Connected ∧ (n = 2 ∨ m = 2)
  · obtain ⟨hconn, hnm2⟩ := hconn_two
    have hC_eq : C = G.connectedComponentMk u :=
      ConnectedComponent.eq_of_common_vertex huC ConnectedComponent.connectedComponentMk_mem
    have hallC : ∀ x : V, x ∈ C := fun x ↦ by
      have hx_mk : x ∈ G.connectedComponentMk x := ConnectedComponent.connectedComponentMk_mem
      rwa [hC_eq, ConnectedComponent.sound (hconn.preconnected u x)]
    let eC : G ≃g C.toSimpleGraph :=
      ⟨⟨fun x ↦ ⟨x, hallC x⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩, Iff.rfl⟩
    let eG : G ≃g completeBipartiteGraph (Fin n) (Fin m) := eC.trans e
    have hK_conn : (completeBipartiteGraph (Fin n) (Fin m)).Connected :=
      eG.connected_iff.mp hconn
    have hbipK := IsBipartiteWith.completeBipartiteGraph (Fin n) (Fin m)
    have hcardL : (Set.range (Sum.inl : Fin n → Fin n ⊕ Fin m)).ncard = n := by
      simpa using Set.ncard_range_of_injective (Sum.inl_injective (α := Fin n) (β := Fin m))
    have hcardR : (Set.range (Sum.inr : Fin m → Fin n ⊕ Fin m)).ncard = m := by
      simpa using Set.ncard_range_of_injective (Sum.inr_injective (α := Fin n) (β := Fin m))
    refine ⟨roleGraph3₂, (hasRoleAssignment_iff_of_iso (complementaryPrismIsoOfIso eG) _).mpr ?_⟩
    rcases hnm2 with rfl | rfl
    · exact hasRoleAssignment_connected_bipartite_side_two_ncard _ hK_conn hbipK.symm hcardL
        (by omega)
    · exact hasRoleAssignment_connected_bipartite_side_two_ncard _ hK_conn hbipK hcardR
        (by omega)
  · have : Nonempty V := ⟨u⟩
    have htri : G.CliqueFree 3 := isBipartite_cliqueFree_three hbip
    refine ⟨roleGraph3₄, hasRoleAssignment_of_maximal_clique G (C := {u, v})
      (G.isClique_pair.mpr fun _ ↦ huv) ?_ ?_ ?_ ?_⟩
    · intro x _
      by_cases hxu : G.Adj x u
      · exact ⟨v, Or.inr rfl, fun hxv ↦ htri {x, u, v}
          (G.is3Clique_triple_iff.mpr ⟨hxu, hxv, huv⟩)⟩
      · exact ⟨u, Or.inl rfl, hxu⟩
    · rintro x (rfl | rfl)
      · exact ⟨v', hv'_not_uv, huv'⟩
      · exact ⟨u', hu'_not_uv, hu'v.symm⟩
    · intro x _
      by_cases hxC : x ∈ C
      · by_cases hconn : G.Connected
        · have h3 : 3 ≤ n ∧ 3 ≤ m := by
            by_contra hnot3; exact hconn_two ⟨hconn, by omega⟩
          let pick {k : ℕ} (hk : 3 ≤ k) (a : Fin k) :
              {b : Fin k // b ≠ a ∧ b ≠ ⟨0, by omega⟩} :=
            if h1 : (⟨1, by omega⟩ : Fin k) = a
            then ⟨⟨2, by omega⟩, by simp [← h1], by simp⟩
            else ⟨⟨1, by omega⟩, h1, by simp⟩
          rcases ex : e ⟨x, hxC⟩ with i | j
          · obtain ⟨i_star, hi_ne_x, hi_ne_0⟩ := pick h3.1 i
            let y := (e.symm (.inl i_star)).1
            refine ⟨y, ?_, fun h ↦ hi_ne_x ?_, fun hadj ↦ ?_⟩
            · rintro (h | h)
              · exact hi_ne_0 (by simpa using e.symm.injective (Subtype.ext h))
              · exact absurd (e.symm.injective (Subtype.ext h)) (by simp)
            · have := congrArg e (Subtype.ext h : (⟨x, hxC⟩ : C) = e.symm (.inl i_star))
              simp [ex] at this; exact this.symm
            · have := (hadj_C ⟨x, hxC⟩ (e.symm (.inl i_star))).mp hadj
              simp [ex] at this
          · obtain ⟨j_star, hj_ne_x, hj_ne_0⟩ := pick h3.2 j
            let y := (e.symm (.inr j_star)).1
            refine ⟨y, ?_, fun h ↦ hj_ne_x ?_, fun hadj ↦ ?_⟩
            · rintro (h | h)
              · exact absurd (e.symm.injective (Subtype.ext h)) (by simp)
              · exact hj_ne_0 (by simpa using e.symm.injective (Subtype.ext h))
            · have := congrArg e (Subtype.ext h : (⟨x, hxC⟩ : C) = e.symm (.inr j_star))
              simp [ex] at this; exact this.symm
            · have := (hadj_C ⟨x, hxC⟩ (e.symm (.inr j_star))).mp hadj
              simp [ex] at this
        · have hex_out : ∃ y : V, y ∉ C := by
            by_contra hall; push Not at hall
            exact hconn (SimpleGraph.connected_iff _ |>.mpr
              ⟨fun a b ↦ C.reachable_of_mem_supp (hall a) (hall b), ⟨u⟩⟩)
          obtain ⟨y, hyC⟩ := hex_out
          have hy_not_uv : y ∉ ({u, v} : Set V) := by
            rintro (rfl | rfl); exacts [hyC huC, hyC hvC]
          exact ⟨y, hy_not_uv, fun h ↦ hyC (h ▸ hxC),
            fun hadj ↦ hyC (C.mem_supp_of_adj_mem_supp hxC hadj)⟩
      · exact ⟨u', hu'_not_uv, fun h ↦ hxC (h ▸ hu'C),
          fun hadj ↦ hxC (C.mem_supp_of_adj_mem_supp hu'C hadj.symm)⟩
    · intro x _
      by_cases hxC : x ∈ C
      · rcases ex : e ⟨x, hxC⟩ with i | j
        · refine ⟨v', hv'_not_uv, ?_⟩
          exact (hadj_C ⟨x, hxC⟩ (e.symm (.inr j₁))).mpr (by simp [ex])
        · refine ⟨u', hu'_not_uv, ?_⟩
          exact (hadj_C ⟨x, hxC⟩ (e.symm (.inl i₁))).mpr (by simp [ex])
      · obtain ⟨y, hxy⟩ := exists_adj_iff_not_isIsolated.mpr (hnoiso x)
        have hy_not_uv : y ∉ ({u, v} : Set V) := by
          rintro (rfl | rfl)
          · exact hxC (C.mem_supp_of_adj_mem_supp huC hxy.symm)
          · exact hxC (C.mem_supp_of_adj_mem_supp hvC hxy.symm)
        exact ⟨y, hy_not_uv, hxy⟩

end ComponentCompleteBipartiteGeTwo

/-! ### 6. Complementary Prisms of Star Graphs -/

section StarGraphRoleAssignment

/-- The complementary prism of `starGraph r` on a finite vertex type of cardinality at least `3`
admits a `roleGraph3₂`-role assignment. -/
theorem hasRoleAssignment_starGraph {V : Type*} [Fintype V] (r : V)
    (hcard : 3 ≤ Fintype.card V) :
    HasRoleAssignment (complementaryPrism (starGraph r)) roleGraph3₂ := by
  classical
  have hcard_erase : 1 < (Finset.univ.erase r).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]; omega
  obtain ⟨u₁, hu₁_mem, u₂, hu₂_mem, hu12⟩ := Finset.one_lt_card.mp hcard_erase
  have hu₁r : u₁ ≠ r := (Finset.mem_erase.mp hu₁_mem).1
  have hu₂r : u₂ ≠ r := (Finset.mem_erase.mp hu₂_mem).1
  let pL : V → Fin 3 := fun x ↦ if x = u₁ then 0 else if x = r then 1 else 2
  let pR : V → Fin 3 := fun x ↦ if x = r then 0 else if x = u₁ then 1 else 2
  let p : V ⊕ V → Fin 3 := Sum.elim pL pR
  have hpL0 : ∀ x, pL x = 0 ↔ x = u₁ := fun x ↦ by
    by_cases h1 : x = u₁ <;> by_cases h2 : x = r <;> simp [pL, h1, h2]
  have hpL1 : ∀ x, pL x = 1 ↔ x = r := fun x ↦ by
    by_cases h1 : x = u₁ <;> by_cases h2 : x = r <;> simp_all [pL]
  have hpL2 : ∀ x, pL x = 2 ↔ x ≠ u₁ ∧ x ≠ r := fun x ↦ by
    by_cases h1 : x = u₁ <;> by_cases h2 : x = r <;> simp_all [pL]
  have hpR0 : ∀ x, pR x = 0 ↔ x = r := fun x ↦ by
    by_cases h1 : x = r <;> by_cases h2 : x = u₁ <;> simp [pR, h1, h2]
  have hpR1 : ∀ x, pR x = 1 ↔ x = u₁ := fun x ↦ by
    by_cases h1 : x = r <;> by_cases h2 : x = u₁ <;> simp_all [pR]
  have hpR2 : ∀ x, pR x = 2 ↔ x ≠ r ∧ x ≠ u₁ := fun x ↦ by
    by_cases h1 : x = r <;> by_cases h2 : x = u₁ <;> simp_all [pR]
  refine ⟨p, isRoleAssignment_roleGraph3₂_of_witnesses ⟨.inl u₁, (hpL0 u₁).mpr rfl⟩ ?_ ?_ ?_ ?_⟩
  · rintro (x | x) (y | y) huv hu
    · have hxu₁ : x = u₁ := (hpL0 x).mp hu
      subst x
      rw [complementaryPrism_adj_inl_inl, starGraph_adj] at huv
      exact (hpL1 y).mpr (huv.2.resolve_left hu₁r)
    · obtain rfl : x = y := huv
      exact (hpR1 x).mpr ((hpL0 x).mp hu)
    · obtain rfl : x = y := huv
      exact (hpL1 x).mpr ((hpR0 x).mp hu)
    · have hxr : x = r := (hpR0 x).mp hu
      subst x
      simp [starGraph_adj] at huv
  · rintro (x | x) (y | y) huv hu hv
    · have hxr : x = r := (hpL1 x).mp hu
      have hyr : y = r := (hpL1 y).mp hv
      subst x; subst y
      exact (starGraph r).loopless.irrefl r huv
    · obtain rfl : x = y := huv
      exact hu₁r (((hpR1 x).mp hv).symm.trans ((hpL1 x).mp hu))
    · obtain rfl : x = y := huv
      exact hu₁r (((hpR1 x).mp hu).symm.trans ((hpL1 x).mp hv))
    · simp only [complementaryPrism_adj_inr_inr, compl_adj] at huv
      exact huv.1 (((hpR1 x).mp hu).trans ((hpR1 y).mp hv).symm)
  · rintro (x | x) hv
    · have hxr : x = r := (hpL1 x).mp hv
      subst x
      exact ⟨⟨.inl u₁, starGraph_adj.mpr ⟨hu₁r.symm, Or.inl rfl⟩, (hpL0 u₁).mpr rfl⟩,
        ⟨.inl u₂, starGraph_adj.mpr ⟨hu₂r.symm, Or.inl rfl⟩,
          (hpL2 u₂).mpr ⟨hu12.symm, hu₂r⟩⟩⟩
    · have hxu₁ : x = u₁ := (hpR1 x).mp hv
      subst x
      exact ⟨⟨.inl u₁, rfl, (hpL0 u₁).mpr rfl⟩,
        ⟨.inr u₂, ⟨hu12, by simp [starGraph_adj, hu₁r, hu₂r]⟩,
          (hpR2 u₂).mpr ⟨hu₂r, hu12.symm⟩⟩⟩
  · rintro (x | x) hv
    · obtain ⟨hxu₁, hxr⟩ := (hpL2 x).mp hv
      exact ⟨⟨.inl r, starGraph_adj.mpr ⟨hxr, Or.inr rfl⟩, (hpL1 r).mpr rfl⟩,
        ⟨.inr x, rfl, (hpR2 x).mpr ⟨hxr, hxu₁⟩⟩⟩
    · obtain ⟨hxr, hxu₁⟩ := (hpR2 x).mp hv
      exact ⟨⟨.inr u₁, ⟨hxu₁, by simp [starGraph_adj, hxr, hu₁r]⟩, (hpR1 u₁).mpr rfl⟩,
        ⟨.inl x, rfl, (hpL2 x).mpr ⟨hxu₁, hxr⟩⟩⟩

/-- Any graph satisfying `IsStarGraph G` on at least `3` vertices (`K_{1,m}` with `m ≥ 2`) admits
a `roleGraph3₂`-role assignment on its complementary prism. -/
theorem hasRoleAssignment_of_isStarGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hstar : IsStarGraph G) (hcard : 3 ≤ Fintype.card V) :
    HasRoleAssignment (complementaryPrism G) roleGraph3₂ := by
  obtain ⟨_, r, rfl⟩ := isStarGraph_iff_exists_eq_starGraph.mp hstar
  exact hasRoleAssignment_starGraph r hcard

end StarGraphRoleAssignment

/-! ### 7. Characterization of Bipartite Complementary Prisms -/

section BipartiteCharacterization

/-- The five forbidden graph families characterizing when the complementary prism of a finite
bipartite graph on at least `2` vertices fails to admit a `3`-role assignment:
1. `K₂` (`Fintype.card V = 2 ∧ G = ⊤`) or `\overline{K_n}` with `n ≥ 2`
   (`2 ≤ Fintype.card V ∧ G = ⊥`);
2. `G` has isolated vertices, every nontrivial connected component is `K_{n,m}` (`n, m ≥ 1`), and
   `G` is not isomorphic to `K₁ ⊕g K_{1,m}` (`m ≥ 1`);
3. `K_2^t` (`copiesK2 t`) with `t ≥ 4`;
4. `G` has no isolated vertices, every connected component is a star `K_{1,m_i}` (`m_i ≥ 1`), at
   least one vertex has degree at least `2`, and `G` has at least `3` connected components;
5. `K_{1,m₁} ⊕g K_{1,m₂}` with `m₁, m₂ ≥ 2` (`IsTwoStarsGeTwo G`). -/
@[expose] def IsForbiddenBipartitePrismGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ((Fintype.card V = 2 ∧ G = ⊤) ∨ (2 ≤ Fintype.card V ∧ G = ⊥)) ∨
  ((∃ a : V, G.IsIsolated a) ∧ EveryNontrivialComponentCompleteBipartite G ∧
    ¬ IsIsolatedPlusStar G) ∨
  (∃ t : ℕ, 4 ≤ t ∧ Nonempty (G ≃g copiesK2 t)) ∨
  ((∀ v : V, ¬ G.IsIsolated v) ∧ EveryComponentStar G ∧
    (∃ u : V, 2 ≤ (G.neighborSet u).ncard) ∧
    (∃ C₁ C₂ C₃ : G.ConnectedComponent, C₁ ≠ C₂ ∧ C₁ ≠ C₃ ∧ C₂ ≠ C₃)) ∨
  IsTwoStarsGeTwo G

theorem isForbiddenBipartitePrismGraph_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsForbiddenBipartitePrismGraph G =
      (((Fintype.card V = 2 ∧ G = ⊤) ∨ (2 ≤ Fintype.card V ∧ G = ⊥)) ∨
      ((∃ a : V, G.IsIsolated a) ∧ EveryNontrivialComponentCompleteBipartite G ∧
        ¬ IsIsolatedPlusStar G) ∨
      (∃ t : ℕ, 4 ≤ t ∧ Nonempty (G ≃g copiesK2 t)) ∨
      ((∀ v : V, ¬ G.IsIsolated v) ∧ EveryComponentStar G ∧
        (∃ u : V, 2 ≤ (G.neighborSet u).ncard) ∧
        (∃ C₁ C₂ C₃ : G.ConnectedComponent, C₁ ≠ C₂ ∧ C₁ ≠ C₃ ∧ C₂ ≠ C₃)) ∨
      IsTwoStarsGeTwo G) := rfl

@[simp, grind =]
theorem isForbiddenBipartitePrismGraph_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    IsForbiddenBipartitePrismGraph G ↔
      ((Fintype.card V = 2 ∧ G = ⊤) ∨ (2 ≤ Fintype.card V ∧ G = ⊥)) ∨
      ((∃ a : V, G.IsIsolated a) ∧ EveryNontrivialComponentCompleteBipartite G ∧
        ¬ IsIsolatedPlusStar G) ∨
      (∃ t : ℕ, 4 ≤ t ∧ Nonempty (G ≃g copiesK2 t)) ∨
      ((∀ v : V, ¬ G.IsIsolated v) ∧ EveryComponentStar G ∧
        (∃ u : V, 2 ≤ (G.neighborSet u).ncard) ∧
        (∃ C₁ C₂ C₃ : G.ConnectedComponent, C₁ ≠ C₂ ∧ C₁ ≠ C₃ ∧ C₂ ≠ C₃)) ∨
      IsTwoStarsGeTwo G := Iff.rfl

/-- Bridge between `(G.neighborSet u).ncard` and `G.degree u` on a finite vertex type. -/
theorem ncard_neighborSet_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : (G.neighborSet u).ncard = G.degree u := by
  have h1 : (G.neighborSet u).ncard = ((G.neighborFinset u : Finset V) : Set V).ncard :=
    congrArg Set.ncard (by ext; simp)
  rw [h1, Set.ncard_coe_finset, card_neighborFinset_eq_degree]

/-- Equivalence of `IsForbiddenBipartitePrismGraph G` with `G.degree u` in clause 4 when
`[DecidableRel G.Adj]` is available. -/
theorem isForbiddenBipartitePrismGraph_iff_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    IsForbiddenBipartitePrismGraph G ↔
      ((Fintype.card V = 2 ∧ G = ⊤) ∨ (2 ≤ Fintype.card V ∧ G = ⊥)) ∨
      ((∃ a : V, G.IsIsolated a) ∧ EveryNontrivialComponentCompleteBipartite G ∧
        ¬ IsIsolatedPlusStar G) ∨
      (∃ t : ℕ, 4 ≤ t ∧ Nonempty (G ≃g copiesK2 t)) ∨
      ((∀ v : V, ¬ G.IsIsolated v) ∧ EveryComponentStar G ∧
        (∃ u : V, 2 ≤ G.degree u) ∧
        (∃ C₁ C₂ C₃ : G.ConnectedComponent, C₁ ≠ C₂ ∧ C₁ ≠ C₃ ∧ C₂ ≠ C₃)) ∨
      IsTwoStarsGeTwo G := by
  simp only [isForbiddenBipartitePrismGraph_iff, ncard_neighborSet_eq_degree G]

/-- When `Fintype.card V ≤ 1`, `complementaryPrism G` has at most `2` vertices and therefore admits
no surjective `3`-role assignment. -/
theorem not_hasKRoleAssignment_three_of_card_le_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h : Fintype.card V ≤ 1) :
    ¬ HasKRoleAssignment (complementaryPrism G) 3 := by
  rintro ⟨_, p, hp⟩
  have hle := Fintype.card_le_of_surjective p (isRoleAssignment_iff.mp hp).1
  simp only [Fintype.card_fin, Fintype.card_sum] at hle
  omega

private def sumCommIso {α β : Type*} (G₁ : SimpleGraph α) (G₂ : SimpleGraph β) :
    G₁ ⊕g G₂ ≃g G₂ ⊕g G₁ :=
  ⟨Equiv.sumComm α β, fun {a b} ↦ by rcases a with x | x <;> rcases b with y | y <;> simp⟩

private lemma leftComponent_sum {α β : Type*} {G₁ : SimpleGraph α} (G₂ : SimpleGraph β)
    (h₁ : G₁.Connected) :
    ∃ D₁ : (G₁ ⊕g G₂).ConnectedComponent,
      (∀ z, z ∈ D₁ ↔ ∃ x, z = .inl x) ∧ Nonempty (D₁.toSimpleGraph ≃g G₁) := by
  obtain ⟨a₀⟩ := h₁.nonempty
  let D₁ : (G₁ ⊕g G₂).ConnectedComponent := (G₁ ⊕g G₂).connectedComponentMk (.inl a₀)
  have hmem : ∀ z, z ∈ D₁ ↔ ∃ x, z = .inl x := fun z ↦
    ⟨fun hz ↦ by
      obtain ⟨w⟩ := D₁.reachable_of_mem_supp ConnectedComponent.connectedComponentMk_mem hz
      have hleft : ∀ {u v} (p : (G₁ ⊕g G₂).Walk u v), (∃ x, u = .inl x) → ∃ y, v = .inl y := by
        intro u v p; induction p with
        | nil => exact id
        | @cons a b _ hab _ ih =>
          rintro ⟨x, rfl⟩; rcases b with y | y
          · exact ih ⟨y, rfl⟩
          · exact absurd hab (not_adj_sum_inl_inr x y)
      exact hleft w ⟨a₀, rfl⟩,
    fun ⟨x, hx⟩ ↦ by
      subst hx
      obtain ⟨p⟩ := h₁.preconnected a₀ x
      have hinl : ∀ {u v} (q : G₁.Walk u v), (.inl u : α ⊕ β) ∈ D₁ → (.inl v : α ⊕ β) ∈ D₁ := by
        intro u v q; induction q with
        | nil => exact id
        | @cons a b _ hab _ ih =>
          intro ha; exact ih (D₁.mem_supp_of_adj_mem_supp ha (sum_adj_inl.mpr hab))
      exact hinl p ConnectedComponent.connectedComponentMk_mem⟩
  let eqv : D₁ ≃ α :=
    { toFun := fun z ↦ match z with
        | ⟨.inl x, _⟩ => x
        | ⟨.inr _, hz⟩ => False.elim (by obtain ⟨_, h⟩ := (hmem _).mp hz; cases h)
      invFun := fun x ↦ ⟨.inl x, (hmem (.inl x)).mpr ⟨x, rfl⟩⟩
      left_inv := fun ⟨z, hz⟩ ↦ by
        rcases z with x | y
        · rfl
        · obtain ⟨_, h⟩ := (hmem _).mp hz; cases h
      right_inv := fun _ ↦ rfl }
  refine ⟨D₁, hmem, ⟨⟨eqv, fun {a b} ↦ ?_⟩⟩⟩
  rcases a with ⟨xa | ya, ha⟩
  · rcases b with ⟨xb | yb, hb⟩
    · exact (sum_adj_inl (G := G₁) (H := G₂)).symm
    · obtain ⟨_, h⟩ := (hmem _).mp hb; cases h
  · obtain ⟨_, h⟩ := (hmem _).mp ha; cases h

private lemma connected_completeBipartite_fin_one {m : ℕ} :
    (completeBipartiteGraph (Fin 1) (Fin m)).Connected :=
  SimpleGraph.connected_iff _ |>.mpr ⟨fun x y ↦ by
    have hr : ∀ z : Fin 1 ⊕ Fin m, (completeBipartiteGraph (Fin 1) (Fin m)).Reachable (.inl 0) z :=
      fun z ↦ match z with
        | .inl a => Subsingleton.elim 0 a ▸ Reachable.rfl
        | .inr j => Adj.reachable (by simp)
    exact (hr x).symm.trans (hr y), ⟨.inl 0⟩⟩

private lemma connectedComponents_sum {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) :
    ∃ D₁ D₂ : (G₁ ⊕g G₂).ConnectedComponent, D₁ ≠ D₂ ∧
      (∀ D, D = D₁ ∨ D = D₂) ∧
      Nonempty (D₁.toSimpleGraph ≃g G₁) ∧ Nonempty (D₂.toSimpleGraph ≃g G₂) := by
  obtain ⟨D₁, hmem₁, ⟨e₁⟩⟩ := leftComponent_sum G₂ h₁
  obtain ⟨D₂', hmem₂', ⟨e₂'⟩⟩ := leftComponent_sum G₁ h₂
  let σ := sumCommIso G₂ G₁
  let D₂ := σ.connectedComponentEquiv D₂'
  have hmem₂ : ∀ z, z ∈ D₂ ↔ ∃ y, z = .inr y := fun z ↦ by
    have hiff : z ∈ D₂ ↔ σ.symm z ∈ D₂' :=
      ⟨fun hz ↦ by
        obtain ⟨x, hx⟩ := (ConnectedComponent.isoEquivSupp σ D₂').surjective ⟨z, hz⟩
        have hzx : σ x.1 = z := by
          simpa [ConnectedComponent.isoEquivSupp] using congrArg Subtype.val hx
        rw [← hzx, σ.symm_apply_apply]; exact x.2,
       fun hz ↦ by
        let y := ConnectedComponent.isoEquivSupp σ D₂' ⟨σ.symm z, hz⟩
        have hyz : y.1 = z := by simp [y, ConnectedComponent.isoEquivSupp]
        exact hyz ▸ y.2⟩
    rw [hiff, hmem₂']
    rcases z with x | y <;> simp [σ, sumCommIso]
  obtain ⟨a₀⟩ := h₁.nonempty
  have hD12 : D₁ ≠ D₂ := fun heq ↦ by
    obtain ⟨_, h⟩ := (hmem₂ (.inl a₀)).mp (heq ▸ (hmem₁ (.inl a₀)).mpr ⟨a₀, rfl⟩); cases h
  have hall : ∀ D : (G₁ ⊕g G₂).ConnectedComponent, D = D₁ ∨ D = D₂ := fun D ↦ by
    obtain ⟨x | y, rfl⟩ := D.exists_rep
    · exact Or.inl (ConnectedComponent.eq_of_common_vertex
        ConnectedComponent.connectedComponentMk_mem ((hmem₁ _).mpr ⟨x, rfl⟩))
    · exact Or.inr (ConnectedComponent.eq_of_common_vertex
        ConnectedComponent.connectedComponentMk_mem ((hmem₂ _).mpr ⟨y, rfl⟩))
  exact ⟨D₁, D₂, hD12, hall, ⟨e₁⟩, ⟨(isoConnectedComponentToSimpleGraph σ D₂').symm.trans e₂'⟩⟩

private lemma not_isK2PlusStar_of_three_components {V : Type*} {G : SimpleGraph V}
    (h3 : ∃ C₁ C₂ C₃ : G.ConnectedComponent, C₁ ≠ C₂ ∧ C₁ ≠ C₃ ∧ C₂ ≠ C₃) :
    ¬ IsK2PlusStar G := by
  rintro ⟨m, _, ⟨e⟩⟩
  obtain ⟨C₁, C₂, C₃, h12, h13, h23⟩ := h3
  have hconnK2 : (completeGraph (Fin 2)).Connected :=
    SimpleGraph.connected_iff _ |>.mpr ⟨fun _ _ ↦ reachable_top, ⟨0⟩⟩
  obtain ⟨D₁, D₂, _, hallD, _, _⟩ :=
    connectedComponents_sum hconnK2 (connected_completeBipartite_fin_one (m := m))
  let φ := e.connectedComponentEquiv
  rcases hallD (φ C₁) with h1 | h1 <;> rcases hallD (φ C₂) with h2 | h2 <;>
    rcases hallD (φ C₃) with h3' | h3'
  all_goals first
    | exact h12 (φ.injective (h1.trans h2.symm))
    | exact h13 (φ.injective (h1.trans h3'.symm))
    | exact h23 (φ.injective (h2.trans h3'.symm))

private lemma sum_two_stars_not_hasKRoleAssignment {V : Type*} {G : SimpleGraph V}
    (h : IsTwoStarsGeTwo G) :
    ¬ HasKRoleAssignment (complementaryPrism G) 3 := by
  classical
  obtain ⟨m₁, m₂, hm₁, hm₂, ⟨e⟩⟩ := h
  rw [hasKRoleAssignment_iff_of_iso (complementaryPrismIsoOfIso e) 3]
  let H := completeBipartiteGraph (Fin 1) (Fin m₁) ⊕g completeBipartiteGraph (Fin 1) (Fin m₂)
  change ¬ HasKRoleAssignment (complementaryPrism H) 3
  have hnoiso : ∀ v, ¬ H.IsIsolated v := by
    rintro ((a | j) | (a | j)) hv
    · exact hv (.inl (.inr ⟨0, by omega⟩)) (sum_adj_inl.mpr (by simp))
    · exact hv (.inl (.inl 0)) (sum_adj_inl.mpr (by simp))
    · exact hv (.inr (.inr ⟨0, by omega⟩)) (sum_adj_inr.mpr (by simp))
    · exact hv (.inr (.inl 0)) (sum_adj_inr.mpr (by simp))
  obtain ⟨D₁, D₂, hD12, hallD, ⟨e₁⟩, ⟨e₂⟩⟩ := connectedComponents_sum
    (connected_completeBipartite_fin_one (m := m₁))
    (connected_completeBipartite_fin_one (m := m₂))
  have hstars : EveryComponentStar H := fun D ↦ by
    rcases hallD D with rfl | rfl
    · exact ⟨m₁, by omega, ⟨e₁⟩⟩
    · exact ⟨m₂, by omega, ⟨e₂⟩⟩
  have hge2_ncard : 2 ≤ (H.neighborSet (.inl (.inl 0))).ncard := by
    let a₁ : (Fin 1 ⊕ Fin m₁) ⊕ (Fin 1 ⊕ Fin m₂) := .inl (.inr ⟨0, by omega⟩)
    let a₂ : (Fin 1 ⊕ Fin m₁) ⊕ (Fin 1 ⊕ Fin m₂) := .inl (.inr ⟨1, by omega⟩)
    have ha₁ : H.Adj (.inl (.inl 0)) a₁ := sum_adj_inl.mpr (by simp)
    have ha₂ : H.Adj (.inl (.inl 0)) a₂ := sum_adj_inl.mpr (by simp)
    have hsub : ({a₁, a₂} : Set _) ⊆ H.neighborSet (.inl (.inl 0)) := fun z hz ↦ by
      rcases hz with rfl | rfl; exacts [ha₁, ha₂]
    simpa [Set.ncard_pair (by simp [a₁, a₂] : a₁ ≠ a₂)] using Set.ncard_le_ncard hsub
  rw [ncard_neighborSet_eq_degree] at hge2_ncard
  have hnot_k2 : ¬ IsK2PlusStar H := by
    rintro ⟨m, _, ⟨f⟩⟩
    have huniq : ∀ x y z : Fin 2 ⊕ (Fin 1 ⊕ Fin m), y ≠ z →
        (completeGraph (Fin 2) ⊕g completeBipartiteGraph (Fin 1) (Fin m)).Adj x y →
        (completeGraph (Fin 2) ⊕g completeBipartiteGraph (Fin 1) (Fin m)).Adj x z →
        x = .inr (.inl 0) := by
      rintro (i | (a | j)) y z hyz hxy hxz
      · rcases y with iy | _ <;> rcases z with iz | _
        · simp only [sum_adj_inl, completeGraph_eq_top, top_adj] at hxy hxz
          fin_cases i <;> fin_cases iy <;> fin_cases iz <;> simp_all
        all_goals first
          | exact absurd hxy (not_adj_sum_inl_inr _ _)
          | exact absurd hxz (not_adj_sum_inl_inr _ _)
      · exact congrArg (Sum.inr ∘ Sum.inl) (Subsingleton.elim a 0)
      · rcases y with _ | (ay | _) <;> rcases z with _ | (az | _)
        any_goals exact absurd hxy.symm (not_adj_sum_inl_inr _ _)
        any_goals exact absurd hxz.symm (not_adj_sum_inl_inr _ _)
        · exact absurd (congrArg (Sum.inr ∘ Sum.inl) (Subsingleton.elim ay az)) hyz
        · simp at hxz
        · simp at hxy
        · simp at hxy
    let c₁ : (Fin 1 ⊕ Fin m₁) ⊕ (Fin 1 ⊕ Fin m₂) := .inl (.inl 0)
    let c₂ : (Fin 1 ⊕ Fin m₁) ⊕ (Fin 1 ⊕ Fin m₂) := .inr (.inl 0)
    have hc1 : f c₁ = .inr (.inl 0) := huniq (f c₁)
      (f (.inl (.inr ⟨0, by omega⟩))) (f (.inl (.inr ⟨1, by omega⟩)))
      (f.injective.ne (by simp))
      (f.map_adj_iff.mpr (sum_adj_inl.mpr (by simp)))
      (f.map_adj_iff.mpr (sum_adj_inl.mpr (by simp)))
    have hc2 : f c₂ = .inr (.inl 0) := huniq (f c₂)
      (f (.inr (.inr ⟨0, by omega⟩))) (f (.inr (.inr ⟨1, by omega⟩)))
      (f.injective.ne (by simp))
      (f.map_adj_iff.mpr (sum_adj_inr.mpr (by simp)))
      (f.map_adj_iff.mpr (sum_adj_inr.mpr (by simp)))
    exact absurd (f.injective (hc1.trans hc2.symm)) (by simp [c₁, c₂])
  exact not_hasKRoleAssignment_three_of_stars_ge_two hnoiso hstars ⟨_, hge2_ncard⟩
    ⟨D₁, D₂, hD12⟩ hnot_k2

private noncomputable def isoCopiesK2OfStarMaxDegOne {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.ConnectedComponent]
    (hstars : EveryComponentStar G) (hdeg1 : ∀ v : V, (G.neighborSet v).ncard ≤ 1) :
    G ≃g copiesK2 (Fintype.card G.ConnectedComponent) := by
  classical
  let t := Fintype.card G.ConnectedComponent
  let eC : G.ConnectedComponent ≃ Fin t := Fintype.equivFin G.ConnectedComponent
  have hC_two : ∀ C : G.ConnectedComponent,
      Nonempty (C.toSimpleGraph ≃g completeGraph (Fin 2)) := fun C ↦ by
    obtain ⟨m, hm, ⟨e⟩⟩ := hstars C
    have hm1 : m = 1 := by
      by_contra hne1
      let u := (e.symm (.inl 0)).1
      let v₁ := (e.symm (.inr ⟨0, by omega⟩)).1
      let v₂ := (e.symm (.inr ⟨1, by omega⟩)).1
      have huv₁ : G.Adj u v₁ := e.symm.map_adj_iff.mpr (by simp)
      have huv₂ : G.Adj u v₂ := e.symm.map_adj_iff.mpr (by simp)
      have hv12 : v₁ ≠ v₂ := fun h ↦ by
        have := e.symm.injective (Subtype.ext h); simp at this
      have hsub : ({v₁, v₂} : Set V) ⊆ G.neighborSet u := fun z hz ↦ by
        rcases hz with rfl | rfl <;> assumption
      have hle : 2 ≤ (G.neighborSet u).ncard := by
        simpa [Set.ncard_pair hv12] using Set.ncard_le_ncard hsub
      have := hdeg1 u; omega
    subst hm1
    exact ⟨e.trans ((completeBipartiteFinOneIsoStar 1).trans
      ⟨Equiv.refl (Fin 2), fun {a b} ↦ by revert a b; decide⟩)⟩
  let eSub : ∀ C : G.ConnectedComponent, C.toSimpleGraph ≃g completeGraph (Fin 2) :=
    fun C ↦ (hC_two C).some
  let eqv : V ≃ Fin t × Fin 2 :=
    G.verticesEquivSigmaConnectedComponent.trans
      ((Equiv.sigmaCongrRight fun C ↦ (eSub C).toEquiv).trans
        (Equiv.sigmaEquivProd G.ConnectedComponent (Fin 2) |>.trans
          (Equiv.prodCongr eC (Equiv.refl (Fin 2)))))
  have hrel : ∀ (C₁ C₂ : G.ConnectedComponent) (a : C₁) (b : C₂),
      (C₁ = C₂ ∧ eSub C₁ a ≠ eSub C₂ b) ↔ G.Adj a.1 b.1 := by
    intro C₁ C₂ a b
    constructor
    · rintro ⟨rfl, hne2⟩
      have hab_ne : a ≠ b := fun h ↦ hne2 (congrArg (eSub C₁) h)
      have hadj_top : (completeGraph (Fin 2)).Adj (eSub C₁ a) (eSub C₁ b) :=
        (eSub C₁).injective.ne hab_ne
      exact (eSub C₁).map_adj_iff.mp hadj_top
    · intro hab
      have hC_eq : C₁ = C₂ := ConnectedComponent.eq_of_common_vertex
        (C₁.mem_supp_of_adj_mem_supp a.2 hab) b.2
      subst hC_eq
      exact ⟨rfl, (eSub C₁).injective.ne fun h ↦ G.ne_of_adj hab (congrArg Subtype.val h)⟩
  refine ⟨eqv, fun {x y} ↦ ?_⟩
  have heqv : ∀ z : V, eqv z =
      (eC (G.connectedComponentMk z), eSub (G.connectedComponentMk z)
        ⟨z, ConnectedComponent.connectedComponentMk_mem⟩) := fun _ ↦ rfl
  rw [heqv x, heqv y, copiesK2_adj, eC.injective.eq_iff]
  exact hrel _ _ _ _

/-- For a finite bipartite graph `G` on at least `2` vertices, its complementary prism
`complementaryPrism G` admits a `3`-role assignment if and only if `G` is not one of the five
forbidden graph families in `IsForbiddenBipartitePrismGraph G`. -/
theorem hasKRoleAssignment_three_bipartite_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (hcard : 2 ≤ Fintype.card V) :
    HasKRoleAssignment (complementaryPrism G) 3 ↔ ¬ IsForbiddenBipartitePrismGraph G := by
  classical
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  constructor
  · rintro h3 (⟨⟨_, rfl⟩ | ⟨hcard2, rfl⟩⟩ | ⟨hiso, hcomp, hnex⟩ | ⟨t, ht, ⟨e⟩⟩ |
        ⟨hnoiso, hstars, ⟨u, hu⟩, C₁, C₂, C₃, h12, h13, h23⟩ | htwo_stars)
    · exact not_hasKRoleAssignment_three_complete hcard h3
    · exact not_hasKRoleAssignment_three_bot hcard2 h3
    · exact not_hasKRoleAssignment_three_of_isolated_completeBipartite hbip hiso hnex hcomp h3
    · exact not_hasKRoleAssignment_three_copiesK2 ht
        ((hasKRoleAssignment_iff_of_iso (complementaryPrismIsoOfIso e) 3).mp h3)
    · rw [ncard_neighborSet_eq_degree] at hu
      exact not_hasKRoleAssignment_three_of_stars_ge_two hnoiso hstars ⟨u, hu⟩ ⟨C₁, C₂, h12⟩
        (not_isK2PlusStar_of_three_components ⟨C₁, C₂, C₃, h12, h13, h23⟩) h3
    · exact sum_two_stars_not_hasKRoleAssignment htwo_stars h3
  · intro hnforb
    by_cases hiso : ∃ a : V, G.IsIsolated a
    · refine (hasKRoleAssignment_three_bipartite_with_isolated_iff G hbip hiso).mpr ?_
      by_cases hcomp : EveryNontrivialComponentCompleteBipartite G
      · refine Or.inr ?_
        by_contra hnis
        exact hnforb (Or.inr (Or.inl ⟨hiso, hcomp, hnis⟩))
      · exact Or.inl hcomp
    · have hnoiso : ∀ v : V, ¬ G.IsIsolated v := by push Not at hiso; exact hiso
      by_cases hcomp_all : EveryNontrivialComponentCompleteBipartite G
      · by_cases hcomp_ge2 : ∃ C : G.ConnectedComponent, ∃ n m : ℕ, 2 ≤ n ∧ 2 ≤ m ∧
            Nonempty (C.toSimpleGraph ≃g completeBipartiteGraph (Fin n) (Fin m))
        · exact hasKRoleAssignment_three_of_component_completeBipartite_ge_two
            G hbip hnoiso hcomp_ge2
        · have hstars : EveryComponentStar G := fun C ↦ by
            obtain ⟨x, hx⟩ := C.nonempty_supp
            obtain ⟨y, hxy⟩ := exists_adj_iff_not_isIsolated.mpr (hnoiso x)
            have hy : y ∈ C := C.mem_supp_of_adj_mem_supp hx hxy
            have hnt : Nontrivial C :=
              ⟨⟨x, hx⟩, ⟨y, hy⟩, fun h ↦ G.ne_of_adj hxy (congrArg Subtype.val h)⟩
            obtain ⟨n, m, hn1, hm1, ⟨e⟩⟩ := hcomp_all C hnt
            have hn_or_m : n = 1 ∨ m = 1 := by
              by_contra hboth; exact hcomp_ge2 ⟨C, n, m, by omega, by omega, ⟨e⟩⟩
            rcases hn_or_m with rfl | rfl
            · exact ⟨m, hm1, ⟨e⟩⟩
            · refine ⟨n, hn1, ⟨e.trans ⟨Equiv.sumComm (Fin n) (Fin 1), fun {a b} ↦ ?_⟩⟩⟩
              rcases a with i | j <;> rcases b with i' | j' <;> simp [and_comm]
          by_cases hge2 : ∃ u : V, 2 ≤ (G.neighborSet u).ncard
          · obtain ⟨u₀, hu₀⟩ := hge2
            have hne_comp : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk u₀⟩
            generalize ht_eq : Fintype.card G.ConnectedComponent = t
            have ht_pos : 1 ≤ t := ht_eq ▸ Fintype.card_pos
            by_cases ht3 : 3 ≤ t
            · let eqC : Fin t ≃ G.ConnectedComponent :=
                (Fintype.equivFinOfCardEq ht_eq).symm
              let C₁ := eqC ⟨0, by omega⟩
              let C₂ := eqC ⟨1, by omega⟩
              let C₃ := eqC ⟨2, by omega⟩
              exact absurd (Or.inr (Or.inr (Or.inr (Or.inl ⟨hnoiso, hstars, ⟨u₀, hu₀⟩,
                C₁, C₂, C₃, eqC.injective.ne (by simp), eqC.injective.ne (by simp),
                eqC.injective.ne (by simp)⟩)))) hnforb
            · rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
              · let C₀ := G.connectedComponentMk u₀
                have hallC₀ : ∀ C : G.ConnectedComponent, C = C₀ := fun C ↦
                  (Fintype.card_le_one_iff_subsingleton.mp (by omega)).elim C C₀
                have hiso_C₀ : G ≃g C₀.toSimpleGraph :=
                  { toEquiv :=
                      { toFun := fun v ↦ ⟨v, hallC₀ (G.connectedComponentMk v) ▸
                          ConnectedComponent.connectedComponentMk_mem⟩
                        invFun := Subtype.val
                        left_inv := fun _ ↦ rfl
                        right_inv := fun ⟨_, _⟩ ↦ rfl }
                    map_rel_iff' := Iff.rfl }
                have hstarG : IsStarGraph G :=
                  (isStarGraph_iff_of_iso hiso_C₀).mpr (hstars C₀)
                have hcard3 : 3 ≤ Fintype.card V := by
                  have hle : (insert u₀ (G.neighborSet u₀)).ncard ≤ (Set.univ : Set V).ncard :=
                    Set.ncard_le_ncard (Set.subset_univ _)
                  rw [Set.ncard_insert_of_notMem G.notMem_neighborSet_self,
                    Set.ncard_univ, Nat.card_eq_fintype_card] at hle
                  omega
                exact ⟨roleGraph3₂, hasRoleAssignment_of_isStarGraph hstarG hcard3⟩
              · let eqC : Fin 2 ≃ G.ConnectedComponent :=
                  (Fintype.equivFinOfCardEq ht_eq).symm
                let C₁ := eqC 0
                let C₂ := eqC 1
                have h12 : C₁ ≠ C₂ := eqC.injective.ne (by decide)
                have hall12 : ∀ C : G.ConnectedComponent, C = C₁ ∨ C = C₂ := fun C ↦ by
                  rcases fin2_cases (eqC.symm C) with h0 | h1
                  · exact Or.inl (by simpa [C₁] using congrArg eqC h0)
                  · exact Or.inr (by simpa [C₂] using congrArg eqC h1)
                let iso12 := isoSumOfTwoComponents h12 hall12
                obtain ⟨m₁, hm₁, ⟨e₁⟩⟩ := hstars C₁
                obtain ⟨m₂, hm₂, ⟨e₂⟩⟩ := hstars C₂
                by_cases hboth2 : 2 ≤ m₁ ∧ 2 ≤ m₂
                · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr
                    ⟨m₁, m₂, hboth2.1, hboth2.2, ⟨iso12.trans (Iso.sumCongr e₁ e₂)⟩⟩)))) hnforb
                · have hiso_k2 : completeBipartiteGraph (Fin 1) (Fin 1) ≃g completeGraph (Fin 2) :=
                    (completeBipartiteFinOneIsoStar 1).trans
                      ⟨Equiv.refl (Fin 2), fun {a b} ↦ by revert a b; decide⟩
                  rcases (by omega : m₁ = 1 ∨ m₂ = 1) with rfl | rfl
                  · exact ⟨roleGraph3₂, hasRoleAssignment_of_completeGraph_sum_completeBipartiteOne
                      (by decide) hm₂ (iso12.trans (Iso.sumCongr (e₁.trans hiso_k2) e₂))⟩
                  · exact ⟨roleGraph3₂, hasRoleAssignment_of_completeGraph_sum_completeBipartiteOne
                      (by decide) hm₁ ((iso12.trans (sumCommIso _ _)).trans
                        (Iso.sumCongr (e₂.trans hiso_k2) e₁))⟩
          · have hdeg1 : ∀ v : V, (G.neighborSet v).ncard ≤ 1 := by
              push Not at hge2; exact fun v ↦ Nat.lt_succ_iff.mp (hge2 v)
            have e_k2₀ : G ≃g copiesK2 (Fintype.card G.ConnectedComponent) :=
              isoCopiesK2OfStarMaxDegOne hstars hdeg1
            generalize ht_eq : Fintype.card G.ConnectedComponent = t at e_k2₀
            have hcard_eq : Fintype.card V = t * 2 := by
              simpa [Fintype.card_prod] using Fintype.card_congr e_k2₀.toEquiv
            by_cases ht4 : 4 ≤ t
            · exact absurd (Or.inr (Or.inr (Or.inl ⟨t, ht4, ⟨e_k2₀⟩⟩))) hnforb
            · rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl
              · have hcard2 : Fintype.card V = 2 := by omega
                have htop : G = ⊤ := by
                  ext x y
                  refine ⟨fun h ↦ G.ne_of_adj h, fun hxy ↦ ?_⟩
                  have h1 : (e_k2₀ x).1 = (e_k2₀ y).1 := Subsingleton.elim _ _
                  have h2 : (e_k2₀ x).2 ≠ (e_k2₀ y).2 := fun h2 ↦
                    hxy (e_k2₀.injective (Prod.ext h1 h2))
                  exact e_k2₀.map_adj_iff.mp ⟨h1, h2⟩
                exact absurd (Or.inl (Or.inl ⟨hcard2, htop⟩)) hnforb
              · exact ⟨roleGraph3₂, (hasRoleAssignment_iff_of_iso
                  (complementaryPrismIsoOfIso e_k2₀) roleGraph3₂).mpr
                  hasRoleAssignment_copiesK2_two⟩
              · exact ⟨roleGraph3₇, (hasRoleAssignment_iff_of_iso
                  (complementaryPrismIsoOfIso e_k2₀) roleGraph3₇).mpr
                  hasRoleAssignment_k2_three_roleGraph3₇⟩
      · exact hasKRoleAssignment_three_of_bipartite_not_completeBipartite G hbip hcomp_all

end BipartiteCharacterization

end Papers.arxiv_2402_06068
