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

public import Papers.arxiv_2402_06068.NonBipartiteLeaf

import Mathlib.Tactic.FinCases

/-!
# Three-Role Assignments for Non-Bipartite Graphs with Non-Bipartite Complements

Completes the analysis of complementary prisms of non-bipartite graphs under standard Lean axioms
by proving the leafless triangle-domination criterion (`roleGraph3₄`-role assignment) and the
general theorem that `complementaryPrism G` admits a 3-role assignment whenever neither `G` nor
its complement `Gᶜ` is bipartite.

## Main declarations

* `hasRoleAssignment_of_leafless_triangle_domination`: if `G` has no universal vertex, `Gᶜ` has no
  leaves, `{a, b, c}` is a 3-clique of `G`, and distinct `f, d` with `f ≠ a` and `¬ G.Adj a f`
  satisfy domination of `(N_G[a] ∩ N_G[b])ᶜ` by `d` together with
  `((G.neighborSet a ∪ G.neighborSet f) ∩ G.neighborSet d).Nonempty`, then `complementaryPrism G`
  admits a `roleGraph3₄`-role assignment.
* `hasKRoleAssignment_three_of_not_isBipartite_and_not_compl_isBipartite`: for any finite simple
  graph `G` such that neither `G` nor `Gᶜ` is bipartite, `complementaryPrism G` admits a 3-role
  assignment.

## Source correspondence

Corresponds to `prisma_polinimial-dmtcs.tex` (`arXiv:2402.06068v1`,
Section , lines 836–881: Lemma
 and Theorem
).
-/

@[expose] public section

namespace Papers.arxiv_2402_06068

open SimpleGraph

/-! ### 1. Role-Graph Verification and Structural Helpers -/

private lemma complementaryPrism_adj_swap {V : Type*} (G : SimpleGraph V) (v : V ⊕ V) :
    (complementaryPrism G).Adj v v.swap := by
  cases v <;> simp

private lemma roleGraph3₄_adj_iff_simple (x y : Fin 3) :
    roleGraph3₄.Adj x y ↔ (x = 0 → y = 1) ∧ (y = 0 → x = 1) := by
  rw [roleGraph3₄_adj]
  revert x y; decide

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

private lemma not_isolated_and_clique_of_compl_triangle {V : Type*} {G : SimpleGraph V}
    {a b c : V} (hab : Gᶜ.Adj a b) (hac : Gᶜ.Adj a c) (hbc : Gᶜ.Adj b c) :
    ¬ ∃ d : V, G.IsIsolated d ∧ ∀ x y : V, x ≠ d → y ≠ d → x ≠ y → G.Adj x y := by
  rintro ⟨d, _, hd⟩
  by_cases ha : a = d
  · exact hbc.2 (hd b c (ha ▸ hab.1.symm) (ha ▸ hac.1.symm) hbc.1)
  · by_cases hb : b = d
    · exact hac.2 (hd a c ha (hb ▸ hbc.1.symm) hac.1)
    · exact hab.2 (hd a b ha hb hab.1)

/-! ### 2. Leafless Triangle-Domination Construction -/

/-- If `G` has no universal vertex, `Gᶜ` has no leaves, `{a, b, c}` is a 3-clique of `G`, and
vertices `f, d` with `f ≠ a`, `f ≠ d`, and `¬ G.Adj a f` satisfy that `d` is adjacent to every
vertex `y ≠ d` outside `N_G[a] ∩ N_G[b]` (which in particular rules out isolated vertices and
forces `f ≠ b` and `d ≠ a`) and `(N_G(a) ∪ N_G(f)) ∩ N_G(d)` is nonempty, then
`complementaryPrism G` admits a `roleGraph3₄`-role assignment. -/
theorem hasRoleAssignment_of_leafless_triangle_domination {V : Type*} (G : SimpleGraph V)
    (hnouniv : ∀ v : V, ¬ G.IsUniversal v) (hcnoleaf : ∀ v : V, ¬ Gᶜ.IsLeaf v)
    {a b c f d : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hfa : f ≠ a) (hfd : f ≠ d)
    (h1 : ∀ y : V, y ∉ insert a (G.neighborSet a) ∩ insert b (G.neighborSet b) → y ≠ d → G.Adj d y)
    (h2 : ¬ G.Adj a f)
    (h3 : ((G.neighborSet a ∪ G.neighborSet f) ∩ G.neighborSet d).Nonempty) :
    HasRoleAssignment (complementaryPrism G) roleGraph3₄ := by
  classical
  let Nab : Set V := insert a (G.neighborSet a) ∩ insert b (G.neighborSet b)
  have hf_not_Nab : f ∉ Nab := fun hf ↦ hf.1.elim hfa h2
  have hdf : G.Adj d f := h1 f hf_not_Nab hfd
  have hfd_adj : G.Adj f d := hdf.symm
  obtain ⟨u, hu_af, hdu⟩ := h3
  have hP_disj : ∀ x : V, x = a ∨ x = f → ¬ (G.Adj a x ∨ G.Adj f x) := by
    rintro x (hxa | hxf) (hax | hfx) <;> subst x
    · exact G.loopless.irrefl a hax
    · exact h2 hfx.symm
    · exact h2 hax
    · exact G.loopless.irrefl f hfx
  let pL (x : V) : Fin 3 :=
    if x = a ∨ x = f then 0 else if G.Adj a x ∨ G.Adj f x then 1 else 2
  let pR (x : V) : Fin 3 := if x = a ∨ x = f then 1 else 2
  let p : V ⊕ V → Fin 3 := Sum.elim pL pR
  have hpL0 (x : V) : pL x = 0 ↔ x = a ∨ x = f := by
    by_cases h0 : x = a ∨ x = f <;> by_cases h1' : G.Adj a x ∨ G.Adj f x <;> simp [pL, h0, h1']
  have hpL1 (x : V) : pL x = 1 ↔ G.Adj a x ∨ G.Adj f x := by
    by_cases h1' : G.Adj a x ∨ G.Adj f x
    · have h0 : ¬ (x = a ∨ x = f) := fun h0 ↦ hP_disj x h0 h1'
      simp [pL, h0, h1']
    · by_cases h0 : x = a ∨ x = f <;> simp [pL, h0, h1']
  have hpL2 (x : V) : pL x = 2 ↔ ¬ (x = a ∨ x = f) ∧ ¬ (G.Adj a x ∨ G.Adj f x) := by
    by_cases h0 : x = a ∨ x = f <;> by_cases h1' : G.Adj a x ∨ G.Adj f x <;> simp [pL, h0, h1']
  have hpR0 (x : V) : pR x ≠ 0 := by
    by_cases h0 : x = a ∨ x = f <;> simp [pR, h0]
  have hpR1 (x : V) : pR x = 1 ↔ x = a ∨ x = f := by
    by_cases h0 : x = a ∨ x = f <;> simp [pR, h0]
  have hpR2 (x : V) : pR x = 2 ↔ ¬ (x = a ∨ x = f) := by
    by_cases h0 : x = a ∨ x = f <;> simp [pR, h0]
  have hpL_a : pL a = 0 := (hpL0 a).mpr (Or.inl rfl)
  have hpL_f : pL f = 0 := (hpL0 f).mpr (Or.inr rfl)
  have hpL_b : pL b = 1 := (hpL1 b).mpr (Or.inl hab)
  have hpL_c : pL c = 1 := (hpL1 c).mpr (Or.inl hac)
  have hpL_d : pL d = 1 := (hpL1 d).mpr (Or.inr hfd_adj)
  have hpL_u : pL u = 1 := (hpL1 u).mpr hu_af
  have hcaf : Gᶜ.Adj a f := ⟨hfa.symm, h2⟩
  refine ⟨p, isRoleAssignment_roleGraph3₄_of_witnesses ⟨.inl a, hpL_a⟩ ?_ ?_ ?_⟩
  · rintro (x | x) (y | y) huv hu
    · rcases (hpL0 x).mp hu with hxa | hxf <;> subst x
      · exact (hpL1 y).mpr (Or.inl huv)
      · exact (hpL1 y).mpr (Or.inr huv)
    · obtain rfl : x = y := huv
      exact (hpR1 x).mpr ((hpL0 x).mp hu)
    · exact absurd hu (hpR0 x)
    · exact absurd hu (hpR0 x)
  · rintro (x | x) hv
    · have hx_af : G.Adj a x ∨ G.Adj f x := (hpL1 x).mp hv
      have hx_not_af : ¬ (x = a ∨ x = f) := fun h0 ↦ hP_disj x h0 hx_af
      have hw0 : ∃ z, (complementaryPrism G).Adj (.inl x) z ∧ p z = 0 := by
        rcases hx_af with hax | hfx
        · exact ⟨.inl a, hax.symm, hpL_a⟩
        · exact ⟨.inl f, hfx.symm, hpL_f⟩
      have hw1 : ∃ z, (complementaryPrism G).Adj (.inl x) z ∧ p z = 1 := by
        by_cases hxb : x = b
        · subst x; exact ⟨.inl c, hbc, hpL_c⟩
        · by_cases hxd : x = d
          · subst x; exact ⟨.inl u, hdu, hpL_u⟩
          · by_cases hbx : G.Adj b x
            · exact ⟨.inl b, hbx.symm, hpL_b⟩
            · have hx_not_Nab : x ∉ Nab := fun hxN ↦ hbx (hxN.2.resolve_left hxb)
              exact ⟨.inl d, (h1 x hx_not_Nab hxd).symm, hpL_d⟩
      exact ⟨hw0, hw1, ⟨.inr x, rfl, (hpR2 x).mpr hx_not_af⟩⟩
    · rcases (hpR1 x).mp hv with hxa | hxf <;> subst x
      · obtain ⟨y, hay, hyf⟩ := exists_adj_ne_of_not_isIsolated_of_not_isLeaf
          (fun h ↦ h f hcaf) (hcnoleaf a) f
        exact ⟨⟨.inl a, rfl, hpL_a⟩,
          ⟨.inr f, hcaf, (hpR1 f).mpr (Or.inr rfl)⟩,
          ⟨.inr y, hay, (hpR2 y).mpr (not_or.mpr ⟨hay.1.symm, hyf⟩)⟩⟩
      · obtain ⟨y, hfy, hya⟩ := exists_adj_ne_of_not_isIsolated_of_not_isLeaf
          (fun h ↦ h a hcaf.symm) (hcnoleaf f) a
        exact ⟨⟨.inl f, rfl, hpL_f⟩,
          ⟨.inr a, hcaf.symm, (hpR1 a).mpr (Or.inl rfl)⟩,
          ⟨.inr y, hfy, (hpR2 y).mpr (not_or.mpr ⟨hya, hfy.1.symm⟩)⟩⟩
  · rintro (x | x) hv
    · obtain ⟨hx_not_af, hnx_af⟩ := (hpL2 x).mp hv
      obtain ⟨hxa, _⟩ := not_or.mp hx_not_af
      obtain ⟨hnax, hnfx⟩ := not_or.mp hnx_af
      have hx_not_Nab : x ∉ Nab := fun hxN ↦ hnax (hxN.1.resolve_left hxa)
      have hxd : x ≠ d := fun h ↦ hnfx (h ▸ hfd_adj)
      exact ⟨⟨.inl d, (h1 x hx_not_Nab hxd).symm, hpL_d⟩,
        ⟨.inr x, rfl, (hpR2 x).mpr hx_not_af⟩⟩
    · have hx_not_af : ¬ (x = a ∨ x = f) := (hpR2 x).mp hv
      obtain ⟨hxa, _⟩ := not_or.mp hx_not_af
      by_cases hx_af : G.Adj a x ∨ G.Adj f x
      · have hciso_x : ¬ Gᶜ.IsIsolated x := fun h ↦
          hnouniv x (isIsolated_compl_iff_isUniversal.mp h)
        rcases hx_af with hax | hfx
        · obtain ⟨y, hxy, hyf⟩ := exists_adj_ne_of_not_isIsolated_of_not_isLeaf
            hciso_x (hcnoleaf x) f
          have hya : y ≠ a := fun h ↦ hxy.2 (h ▸ hax.symm)
          exact ⟨⟨.inl x, rfl, (hpL1 x).mpr (Or.inl hax)⟩,
            ⟨.inr y, hxy, (hpR2 y).mpr (not_or.mpr ⟨hya, hyf⟩)⟩⟩
        · obtain ⟨y, hxy, hya⟩ := exists_adj_ne_of_not_isIsolated_of_not_isLeaf
            hciso_x (hcnoleaf x) a
          have hyf : y ≠ f := fun h ↦ hxy.2 (h ▸ hfx.symm)
          exact ⟨⟨.inl x, rfl, (hpL1 x).mpr (Or.inr hfx)⟩,
            ⟨.inr y, hxy, (hpR2 y).mpr (not_or.mpr ⟨hya, hyf⟩)⟩⟩
      · obtain ⟨hnax, _⟩ := not_or.mp hx_af
        exact ⟨⟨.inr a, ⟨hxa, fun h ↦ hnax h.symm⟩, (hpR1 a).mpr (Or.inl rfl)⟩,
          ⟨.inl x, rfl, (hpL2 x).mpr ⟨hx_not_af, hx_af⟩⟩⟩

/-! ### 3. General Non-Bipartite Graphs with Non-Bipartite Complements -/

/-- If neither `H` nor `Hᶜ` has isolated vertices or leaves, and `{a, d}` is an edge of `H` whose
endpoints have disjoint open neighborhoods and whose closed neighborhoods cover `V`, then `{a, d}`
satisfies all conditions of `hasRoleAssignment_of_maximal_clique` in `H`. -/
private lemma hasRoleAssignment_of_leafless_disjoint_dominating_edge {V : Type*} (H : SimpleGraph V)
    (hnoiso : ∀ v : V, ¬ H.IsIsolated v) (hnoleaf : ∀ v : V, ¬ H.IsLeaf v)
    (hcnoiso : ∀ v : V, ¬ Hᶜ.IsIsolated v) (hcnoleaf : ∀ v : V, ¬ Hᶜ.IsLeaf v)
    {a d : V} (had : H.Adj a d)
    (hdisj : ∀ z : V, ¬ (H.Adj a z ∧ H.Adj d z))
    (hcov : ∀ z : V, z = a ∨ H.Adj a z ∨ z = d ∨ H.Adj d z) :
    HasRoleAssignment (complementaryPrism H) roleGraph3₄ := by
  have : Nonempty V := ⟨a⟩
  let C : Set V := {a, d}
  refine hasRoleAssignment_of_maximal_clique H (C := C)
    (H.isClique_pair.mpr fun _ ↦ had) ?_ ?_ ?_ ?_
  · intro x _
    by_cases hxa : H.Adj x a
    · exact ⟨d, Or.inr rfl, fun hxd ↦ hdisj x ⟨hxa.symm, hxd.symm⟩⟩
    · exact ⟨a, Or.inl rfl, hxa⟩
  · rintro x (hxa | hxd) <;> subst x
    · obtain ⟨y, hay, hyd⟩ := exists_adj_ne_of_not_isIsolated_of_not_isLeaf (hnoiso a) (hnoleaf a) d
      exact ⟨y, fun hyC ↦ hyC.elim (H.ne_of_adj hay).symm hyd, hay⟩
    · obtain ⟨y, hdy, hya⟩ := exists_adj_ne_of_not_isIsolated_of_not_isLeaf (hnoiso d) (hnoleaf d) a
      exact ⟨y, fun hyC ↦ hyC.elim hya (H.ne_of_adj hdy).symm, hdy⟩
  · intro x hxC
    have hxa_ne : x ≠ a := fun h ↦ hxC (Or.inl h)
    have hxd_ne : x ≠ d := fun h ↦ hxC (Or.inr h)
    have hax_or_dx : H.Adj a x ∨ H.Adj d x := by
      rcases hcov x with h | h | h | h
      · exact absurd h hxa_ne
      · exact Or.inl h
      · exact absurd h hxd_ne
      · exact Or.inr h
    rcases hax_or_dx with hax | hdx
    · obtain ⟨y, hcxy, hyd⟩ := exists_adj_ne_of_not_isIsolated_of_not_isLeaf
        (hcnoiso x) (hcnoleaf x) d
      have hya : y ≠ a := fun h ↦ hcxy.2 (h ▸ hax.symm)
      exact ⟨y, fun hyC ↦ hyC.elim hya hyd, hcxy.1, hcxy.2⟩
    · obtain ⟨y, hcxy, hya⟩ := exists_adj_ne_of_not_isIsolated_of_not_isLeaf
        (hcnoiso x) (hcnoleaf x) a
      have hyd : y ≠ d := fun h ↦ hcxy.2 (h ▸ hdx.symm)
      exact ⟨y, fun hyC ↦ hyC.elim hya hyd, hcxy.1, hcxy.2⟩
  · intro x _
    by_cases hxa : H.Adj x a
    · obtain ⟨y, hxy, hya⟩ := exists_adj_ne_of_not_isIsolated_of_not_isLeaf (hnoiso x) (hnoleaf x) a
      have hyd : y ≠ d := fun h ↦ hdisj x ⟨hxa.symm, (h ▸ hxy).symm⟩
      exact ⟨y, fun hyC ↦ hyC.elim hya hyd, hxy⟩
    · obtain ⟨y, hxy, hyd⟩ := exists_adj_ne_of_not_isIsolated_of_not_isLeaf (hnoiso x) (hnoleaf x) d
      have hya : y ≠ a := fun h ↦ hxa (h ▸ hxy)
      exact ⟨y, fun hyC ↦ hyC.elim hya hyd, hxy⟩

/-- Every finite graph `G` such that neither `G` nor its complement `Gᶜ` is bipartite admits a
3-role assignment on its complementary prism `complementaryPrism G`. -/
theorem hasKRoleAssignment_three_of_not_isBipartite_and_not_compl_isBipartite
    {V : Type*} [Finite V] (G : SimpleGraph V)
    (hnb : ¬ G.IsBipartite) (hcnb : ¬ Gᶜ.IsBipartite) :
    HasKRoleAssignment (complementaryPrism G) 3 := by
  classical
  by_cases hcf : G.CliqueFree 3
  · exact hasKRoleAssignment_three_of_not_isBipartite_cliqueFree G hnb hcf
  by_cases hccf : Gᶜ.CliqueFree 3
  · exact (hasKRoleAssignment_compl_prism_iff G 3).mp
      (hasKRoleAssignment_three_of_not_isBipartite_cliqueFree Gᶜ hcnb hccf)
  by_cases hleaf : ∃ f : V, G.IsLeaf f
  · exact hasKRoleAssignment_three_of_not_isBipartite_with_leaf G hnb hcnb hleaf
  by_cases hcleaf : ∃ f : V, Gᶜ.IsLeaf f
  · exact (hasKRoleAssignment_compl_prism_iff G 3).mp
      (hasKRoleAssignment_three_of_not_isBipartite_with_leaf Gᶜ hcnb
        (by simpa only [compl_compl] using hnb) hcleaf)
  push Not at hleaf hcleaf
  obtain ⟨s₁, hs₁⟩ := not_forall.mp hcf
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := G.is3Clique_iff.mp (not_not.mp hs₁)
  obtain ⟨s₂, hs₂⟩ := not_forall.mp hccf
  obtain ⟨p₀, q₀, r₀, hpq₀, hpr₀, hqr₀, -⟩ := Gᶜ.is3Clique_iff.mp (not_not.mp hs₂)
  by_cases hiso : ∃ d₀ : V, G.IsIsolated d₀
  · exact ⟨roleGraph3₄, hasRoleAssignment_of_isolated_and_triangle G hiso
      (not_isolated_and_clique_of_compl_triangle hpq₀ hpr₀ hqr₀) hcf⟩
  by_cases hciso : ∃ d₀ : V, Gᶜ.IsIsolated d₀
  · exact ⟨roleGraph3₄, (hasRoleAssignment_compl_prism_iff G roleGraph3₄).mp
      (hasRoleAssignment_of_isolated_and_triangle Gᶜ hciso
        (not_isolated_and_clique_of_compl_triangle
          ⟨G.ne_of_adj hab, fun h ↦ h.2 hab⟩
          ⟨G.ne_of_adj hac, fun h ↦ h.2 hac⟩
          ⟨G.ne_of_adj hbc, fun h ↦ h.2 hbc⟩) hccf)⟩
  push Not at hiso hciso
  have hnouniv : ∀ v : V, ¬ G.IsUniversal v :=
    fun v hv ↦ hciso v (isIsolated_compl_iff_isUniversal.mpr hv)
  let Nab : Set V := insert a (G.neighborSet a) ∩ insert b (G.neighborSet b)
  by_cases h62 : ∀ x : V, x ≠ a → x ≠ b → ∃ y : V, y ∉ Nab ∧ y ≠ x ∧ ¬ G.Adj x y
  · exact ⟨roleGraph3₄, hasRoleAssignment_of_triangle_no_leaf_neighbors G hab hac hbc
      (fun z _ ↦ hleaf z) (fun z _ ↦ hleaf z) h62⟩
  push Not at h62
  obtain ⟨d, hda, _, hd_dom⟩ := h62
  obtain ⟨f, hcaf, hfd⟩ := exists_adj_ne_of_not_isIsolated_of_not_isLeaf (hciso a) (hcleaf a) d
  by_cases h3 : ((G.neighborSet a ∪ G.neighborSet f) ∩ G.neighborSet d).Nonempty
  · exact ⟨roleGraph3₄, hasRoleAssignment_of_leafless_triangle_domination G hnouniv hcleaf
      hab hac hbc hcaf.1.symm hfd hd_dom hcaf.2 h3⟩
  have hdisj_ad : ∀ z : V, ¬ (G.Adj a z ∧ G.Adj d z) :=
    fun z ⟨haz, hdz⟩ ↦ h3 ⟨z, Or.inl haz, hdz⟩
  have hcov_ad : ∀ z : V, z = a ∨ G.Adj a z ∨ z = d ∨ G.Adj d z := fun z ↦
    if hza : z = a then Or.inl hza
    else if haz : G.Adj a z then Or.inr (Or.inl haz)
    else if hzd : z = d then Or.inr (Or.inr (Or.inl hzd))
    else Or.inr (Or.inr (Or.inr (hd_dom z (fun hzN ↦ haz (hzN.1.resolve_left hza)) hzd)))
  by_cases had : G.Adj a d
  · exact ⟨roleGraph3₄, hasRoleAssignment_of_leafless_disjoint_dominating_edge G
      hiso hleaf hciso hcleaf had hdisj_ad hcov_ad⟩
  · refine ⟨roleGraph3₄, (hasRoleAssignment_compl_prism_iff G roleGraph3₄).mp
      (hasRoleAssignment_of_leafless_disjoint_dominating_edge Gᶜ
        hciso hcleaf (by simpa only [compl_compl] using hiso)
        (by simpa only [compl_compl] using hleaf) ⟨hda.symm, had⟩ ?_ ?_)⟩
    · rintro z ⟨hcaz, hcdz⟩
      rcases hcov_ad z with rfl | haz | rfl | hdz
      · exact hcaz.1 rfl
      · exact hcaz.2 haz
      · exact hcdz.1 rfl
      · exact hcdz.2 hdz
    · intro z
      by_cases hza : z = a
      · exact Or.inl hza
      · by_cases hzd : z = d
        · exact Or.inr (Or.inr (Or.inl hzd))
        · by_cases haz : G.Adj a z
          · exact Or.inr (Or.inr (Or.inr ⟨Ne.symm hzd, fun hdz ↦ hdisj_ad z ⟨haz, hdz⟩⟩))
          · exact Or.inr (Or.inl ⟨Ne.symm hza, haz⟩)

/-! ### 4. Intended-Domain Non-Vacuity Verification -/

private def leaflessWitnessAdj : Fin 7 → Fin 7 → Bool
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 => true
  | 3, 4 | 4, 3 | 3, 5 | 5, 3 | 4, 5 | 5, 4 => true
  | 1, 6 | 6, 1 | 3, 6 | 6, 3 => true
  | _, _ => false

private def leaflessWitnessGraph : SimpleGraph (Fin 7) where
  Adj u v := leaflessWitnessAdj u v = true
  symm := ⟨by intro u v; revert u v; decide⟩
  loopless := ⟨by intro v; revert v; decide⟩

private lemma leaflessWitnessGraph_adj (u v : Fin 7) :
    leaflessWitnessGraph.Adj u v ↔ leaflessWitnessAdj u v = true := Iff.rfl

private lemma not_isBipartite_of_adj_triple {V : Type*} {H : SimpleGraph V} {x y z : V}
    (hxy : H.Adj x y) (hxz : H.Adj x z) (hyz : H.Adj y z) : ¬ H.IsBipartite := by
  rintro ⟨c⟩
  have haux : ∀ i j k : Fin 2, i ≠ j → i ≠ k → j ≠ k → False := by decide
  exact haux (c x) (c y) (c z) (c.valid hxy) (c.valid hxz) (c.valid hyz)

/-- Concrete 7-vertex leafless graph jointly inhabiting all hypotheses of both
`hasRoleAssignment_of_leafless_triangle_domination` (including absence of isolated vertices and
leaves in `G`) and `hasKRoleAssignment_three_of_not_isBipartite_and_not_compl_isBipartite`. -/
private theorem leaflessWitnessGraph_joint_satisfiability :
    (¬ leaflessWitnessGraph.IsBipartite) ∧
    (¬ leaflessWitnessGraphᶜ.IsBipartite) ∧
    (∀ v : Fin 7, ¬ leaflessWitnessGraph.IsUniversal v) ∧
    (∀ v : Fin 7, ¬ leaflessWitnessGraph.IsIsolated v) ∧
    (∀ v : Fin 7, ¬ leaflessWitnessGraph.IsLeaf v) ∧
    (∀ v : Fin 7, ¬ leaflessWitnessGraphᶜ.IsLeaf v) ∧
    HasRoleAssignment (complementaryPrism leaflessWitnessGraph) roleGraph3₄ ∧
    HasKRoleAssignment (complementaryPrism leaflessWitnessGraph) 3 := by
  have hnb : ¬ leaflessWitnessGraph.IsBipartite :=
    not_isBipartite_of_adj_triple (x := 0) (y := 1) (z := 2) rfl rfl rfl
  have hcnb : ¬ leaflessWitnessGraphᶜ.IsBipartite :=
    not_isBipartite_of_adj_triple (x := 0) (y := 4) (z := 6)
      ⟨by decide, by simp [leaflessWitnessGraph_adj, leaflessWitnessAdj]⟩
      ⟨by decide, by simp [leaflessWitnessGraph_adj, leaflessWitnessAdj]⟩
      ⟨by decide, by simp [leaflessWitnessGraph_adj, leaflessWitnessAdj]⟩
  have hnouniv : ∀ v : Fin 7, ¬ leaflessWitnessGraph.IsUniversal v := by
    simp only [IsUniversal, leaflessWitnessGraph_adj]; decide
  have hnoiso : ∀ v : Fin 7, ¬ leaflessWitnessGraph.IsIsolated v := by
    simp only [IsIsolated, leaflessWitnessGraph_adj]; decide
  have htwo : ∀ v : Fin 7, ∃ y z : Fin 7, y ≠ z ∧
      leaflessWitnessAdj v y = true ∧ leaflessWitnessAdj v z = true := by decide
  have hnoleaf : ∀ v : Fin 7, ¬ leaflessWitnessGraph.IsLeaf v := fun v hv ↦ by
    obtain ⟨y, z, hyz, hvy, hvz⟩ := htwo v
    exact hyz (hv.eq_of_adj hvy hvz)
  have hctwo : ∀ v : Fin 7, ∃ y z : Fin 7, y ≠ z ∧
      (v ≠ y ∧ leaflessWitnessAdj v y = false) ∧
      (v ≠ z ∧ leaflessWitnessAdj v z = false) := by decide
  have hcnoleaf : ∀ v : Fin 7, ¬ leaflessWitnessGraphᶜ.IsLeaf v := fun v hv ↦ by
    obtain ⟨y, z, hyz, ⟨hvy, hvy0⟩, ⟨hvz, hvz0⟩⟩ := hctwo v
    exact hyz (hv.eq_of_adj
      ⟨hvy, by simp [leaflessWitnessGraph_adj, hvy0]⟩
      ⟨hvz, by simp [leaflessWitnessGraph_adj, hvz0]⟩)
  have h1 : ∀ y : Fin 7,
      y ∉ insert (0 : Fin 7) (leaflessWitnessGraph.neighborSet 0) ∩
          insert (1 : Fin 7) (leaflessWitnessGraph.neighborSet 1) →
      y ≠ 3 → leaflessWitnessGraph.Adj 3 y := by
    intro y hy hy3
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, mem_neighborSet,
      leaflessWitnessGraph_adj] at hy ⊢
    revert y hy hy3; decide
  have h3 : ((leaflessWitnessGraph.neighborSet 0 ∪ leaflessWitnessGraph.neighborSet 4) ∩
      leaflessWitnessGraph.neighborSet 3).Nonempty :=
    ⟨5, Or.inr rfl, rfl⟩
  exact ⟨hnb, hcnb, hnouniv, hnoiso, hnoleaf, hcnoleaf,
    hasRoleAssignment_of_leafless_triangle_domination leaflessWitnessGraph hnouniv hcnoleaf
      (a := 0) (b := 1) (c := 2) (f := 4) (d := 3)
      rfl rfl rfl (by decide) (by decide) h1
      (by simp [leaflessWitnessGraph_adj, leaflessWitnessAdj]) h3,
    hasKRoleAssignment_three_of_not_isBipartite_and_not_compl_isBipartite
      leaflessWitnessGraph hnb hcnb⟩

end Papers.arxiv_2402_06068
