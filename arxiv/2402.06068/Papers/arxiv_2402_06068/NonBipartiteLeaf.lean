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
public import Papers.arxiv_2402_06068.GeneralConstructions
public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.FinCases

/-!
# Three-Role Assignments for Non-Bipartite Graphs with Triangle-Freeness or Leaves

Establishes 3-role assignability of `complementaryPrism G` for finite non-bipartite graphs `G`
that are either triangle-free or possess a leaf while having a non-bipartite complement, under
standard Lean axioms (`hasKRoleAssignment_three_of_not_isBipartite_cliqueFree`,
`hasRoleAssignment_of_triangle_no_leaf_neighbors`,
`hasRoleAssignment_of_triangle_two_leaf_neighbors`, `hasRoleAssignment_of_isolated_and_triangle`,
`hasRoleAssignment_of_unique_leaf_triangle_case1`,
`hasRoleAssignment_of_unique_leaf_triangle_case2`,
`hasRoleAssignment_of_leaf_degree_two_support`, and
`hasKRoleAssignment_three_of_not_isBipartite_with_leaf`).

## Source correspondence

Corresponds to `prisma_polinimial-dmtcs.tex` (`arXiv:2402.06068v1`,
Section 6: Theorem 6.1, Lemmas 6.2, 6.3, 6.4, 6.5, 6.6, 6.7, and Theorem 6.8).
-/

public section

namespace Papers.arxiv_2402_06068

open SimpleGraph

/-! ### 1. Role-Graph Verification and Structural Helpers -/

private lemma complementaryPrism_adj_swap {V : Type*} (G : SimpleGraph V) (v : V ⊕ V) :
    (complementaryPrism G).Adj v v.swap := by cases v <;> simp

private lemma roleGraph3₄_adj_iff_simple (x y : Fin 3) :
    roleGraph3₄.Adj x y ↔ (x = 0 → y = 1) ∧ (y = 0 → x = 1) := by
  rw [roleGraph3₄_adj]; revert x y; decide

/-- Predicate-partition criterion for `HasRoleAssignment (complementaryPrism G) roleGraph3₄`. -/
private lemma hasRoleAssignment_roleGraph3₄_of_predicates {V : Type*} (G : SimpleGraph V)
    (P₀ P₁ Q₀ Q₁ : V → Prop)
    (hP_disj : ∀ x, P₀ x → ¬ P₁ x) (hQ_disj : ∀ x, Q₀ x → ¬ Q₁ x)
    (hex0 : (∃ x, P₀ x) ∨ (∃ x, Q₀ x))
    (h0_LL : ∀ x y, P₀ x → G.Adj x y → P₁ y) (h0_LR : ∀ x, P₀ x → Q₁ x)
    (h0_RL : ∀ x, Q₀ x → P₁ x) (h0_RR : ∀ x y, Q₀ x → x ≠ y → ¬ G.Adj x y → Q₁ y)
    (h1_L : ∀ x, P₁ x → (Q₀ x ∨ ∃ y, G.Adj x y ∧ P₀ y) ∧ (Q₁ x ∨ ∃ y, G.Adj x y ∧ P₁ y) ∧
      ((¬ Q₀ x ∧ ¬ Q₁ x) ∨ ∃ y, G.Adj x y ∧ ¬ P₀ y ∧ ¬ P₁ y))
    (h1_R : ∀ x, Q₁ x → (P₀ x ∨ ∃ y, x ≠ y ∧ ¬ G.Adj x y ∧ Q₀ y) ∧
      (P₁ x ∨ ∃ y, x ≠ y ∧ ¬ G.Adj x y ∧ Q₁ y) ∧
      ((¬ P₀ x ∧ ¬ P₁ x) ∨ ∃ y, x ≠ y ∧ ¬ G.Adj x y ∧ ¬ Q₀ y ∧ ¬ Q₁ y))
    (h2_L : ∀ x, ¬ P₀ x → ¬ P₁ x → (Q₁ x ∨ ∃ y, G.Adj x y ∧ P₁ y) ∧
      ((¬ Q₀ x ∧ ¬ Q₁ x) ∨ ∃ y, G.Adj x y ∧ ¬ P₀ y ∧ ¬ P₁ y))
    (h2_R : ∀ x, ¬ Q₀ x → ¬ Q₁ x → (P₁ x ∨ ∃ y, x ≠ y ∧ ¬ G.Adj x y ∧ Q₁ y) ∧
      ((¬ P₀ x ∧ ¬ P₁ x) ∨ ∃ y, x ≠ y ∧ ¬ G.Adj x y ∧ ¬ Q₀ y ∧ ¬ Q₁ y)) :
    HasRoleAssignment (complementaryPrism G) roleGraph3₄ := by
  classical
  let pL (x : V) : Fin 3 := if P₀ x then 0 else if P₁ x then 1 else 2
  let pR (x : V) : Fin 3 := if Q₀ x then 0 else if Q₁ x then 1 else 2
  let p : V ⊕ V → Fin 3 := Sum.elim pL pR
  have hpL0 (x) : pL x = 0 ↔ P₀ x := by
    by_cases h0 : P₀ x <;> by_cases h1 : P₁ x <;> simp [pL, h0, h1]
  have hpL1 (x) : pL x = 1 ↔ P₁ x := by
    by_cases h1 : P₁ x
    · simp [pL, h1, show ¬ P₀ x from fun h0 ↦ hP_disj x h0 h1]
    · by_cases h0 : P₀ x <;> simp [pL, h0, h1]
  have hpL2 (x) : pL x = 2 ↔ ¬ P₀ x ∧ ¬ P₁ x := by
    by_cases h0 : P₀ x <;> by_cases h1 : P₁ x <;> simp [pL, h0, h1]
  have hpR0 (x) : pR x = 0 ↔ Q₀ x := by
    by_cases h0 : Q₀ x <;> by_cases h1 : Q₁ x <;> simp [pR, h0, h1]
  have hpR1 (x) : pR x = 1 ↔ Q₁ x := by
    by_cases h1 : Q₁ x
    · simp [pR, h1, show ¬ Q₀ x from fun h0 ↦ hQ_disj x h0 h1]
    · by_cases h0 : Q₀ x <;> simp [pR, h0, h1]
  have hpR2 (x) : pR x = 2 ↔ ¬ Q₀ x ∧ ¬ Q₁ x := by
    by_cases h0 : Q₀ x <;> by_cases h1 : Q₁ x <;> simp [pR, h0, h1]
  have hwL {x : V} {r : Fin 3} {Pr : V → Prop} {Qr : Prop} (hL : ∀ z, Pr z → pL z = r)
      (hR : Qr → pR x = r) (h : Qr ∨ ∃ y, G.Adj x y ∧ Pr y) :
      ∃ u, (complementaryPrism G).Adj (.inl x) u ∧ p u = r :=
    h.elim (fun hq ↦ ⟨.inr x, rfl, hR hq⟩) fun ⟨y, hxy, hp⟩ ↦ ⟨.inl y, hxy, hL y hp⟩
  have hwR {x : V} {r : Fin 3} {Pr : Prop} {Qr : V → Prop} (hL : Pr → pL x = r)
      (hR : ∀ z, Qr z → pR z = r) (h : Pr ∨ ∃ y, x ≠ y ∧ ¬ G.Adj x y ∧ Qr y) :
      ∃ u, (complementaryPrism G).Adj (.inr x) u ∧ p u = r :=
    h.elim (fun hp ↦ ⟨.inl x, rfl, hL hp⟩) fun ⟨y, hne, hna, hq⟩ ↦ ⟨.inr y, ⟨hne, hna⟩, hR y hq⟩
  have h0 : ∀ u v, (complementaryPrism G).Adj u v → p u = 0 → p v = 1 := by
    rintro (x | x) (y | y) huv hu
    · exact (hpL1 y).mpr (h0_LL x y ((hpL0 x).mp hu) huv)
    · obtain rfl : x = y := huv; exact (hpR1 x).mpr (h0_LR x ((hpL0 x).mp hu))
    · obtain rfl : x = y := huv; exact (hpL1 x).mpr (h0_RL x ((hpR0 x).mp hu))
    · exact (hpR1 y).mpr (h0_RR x y ((hpR0 x).mp hu) huv.1 huv.2)
  have h1 : ∀ v, p v = 1 → (∃ u, (complementaryPrism G).Adj v u ∧ p u = 0) ∧
      (∃ u, (complementaryPrism G).Adj v u ∧ p u = 1) ∧
      (∃ u, (complementaryPrism G).Adj v u ∧ p u = 2) := by
    rintro (x | x) hv
    · obtain ⟨w0, w1, w2⟩ := h1_L x ((hpL1 x).mp hv)
      exact ⟨hwL (fun z ↦ (hpL0 z).mpr) (hpR0 x).mpr w0,
        hwL (fun z ↦ (hpL1 z).mpr) (hpR1 x).mpr w1, hwL (fun z ↦ (hpL2 z).mpr) (hpR2 x).mpr w2⟩
    · obtain ⟨w0, w1, w2⟩ := h1_R x ((hpR1 x).mp hv)
      exact ⟨hwR (hpL0 x).mpr (fun z ↦ (hpR0 z).mpr) w0,
        hwR (hpL1 x).mpr (fun z ↦ (hpR1 z).mpr) w1, hwR (hpL2 x).mpr (fun z ↦ (hpR2 z).mpr) w2⟩
  have h2 : ∀ v, p v = 2 → (∃ u, (complementaryPrism G).Adj v u ∧ p u = 1) ∧
      (∃ u, (complementaryPrism G).Adj v u ∧ p u = 2) := by
    rintro (x | x) hv
    · obtain ⟨w1, w2⟩ := h2_L x ((hpL2 x).mp hv).1 ((hpL2 x).mp hv).2
      exact ⟨hwL (fun z ↦ (hpL1 z).mpr) (hpR1 x).mpr w1,
        hwL (fun z ↦ (hpL2 z).mpr) (hpR2 x).mpr w2⟩
    · obtain ⟨w1, w2⟩ := h2_R x ((hpR2 x).mp hv).1 ((hpR2 x).mp hv).2
      exact ⟨hwR (hpL1 x).mpr (fun z ↦ (hpR1 z).mpr) w1,
        hwR (hpL2 x).mpr (fun z ↦ (hpR2 z).mpr) w2⟩
  obtain ⟨v₀, hv₀⟩ : ∃ v, p v = 0 :=
    hex0.elim (fun ⟨x, hx⟩ ↦ ⟨.inl x, (hpL0 x).mpr hx⟩) fun ⟨x, hx⟩ ↦ ⟨.inr x, (hpR0 x).mpr hx⟩
  have hv₁ : p v₀.swap = 1 := h0 v₀ v₀.swap (complementaryPrism_adj_swap G v₀) hv₀
  obtain ⟨v₂, _, hv₂⟩ := (h1 v₀.swap hv₁).2.2
  refine ⟨p, isRoleAssignment_iff_forall.mpr ⟨fun w ↦ ?_, fun u v huv ↦ ?_, fun v w hr ↦ ?_⟩⟩
  · fin_cases w; exacts [⟨v₀, hv₀⟩, ⟨v₀.swap, hv₁⟩, ⟨v₂, hv₂⟩]
  · exact (roleGraph3₄_adj_iff_simple _ _).mpr ⟨h0 u v huv, h0 v u huv.symm⟩
  · obtain ⟨r, hr_eq⟩ : ∃ r, p v = r := ⟨p v, rfl⟩
    rw [hr_eq] at hr; fin_cases r <;> fin_cases w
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
  · subst y₁; by_contra hnone; push Not at hnone; exact hleaf ⟨z, hy₁, hnone⟩
  · exact ⟨y₁, hy₁, hy₁z⟩

private lemma not_isLeaf_of_adj_two {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : y ≠ z) : ¬ G.IsLeaf x :=
  fun hx ↦ hyz (hx.eq_of_adj hxy hxz)

private lemma mem_inter_closedNeighbor_iff_of_adj {V : Type*} {G : SimpleGraph V} {a b x : V}
    (hab : G.Adj a b) :
    x ∈ insert a (G.neighborSet a) ∩ insert b (G.neighborSet b) ↔
      x = a ∨ x = b ∨ (G.Adj a x ∧ G.Adj b x) :=
  ⟨by rintro ⟨h | h, g | g⟩; exacts [Or.inl h, Or.inl h, Or.inr (Or.inl g), Or.inr (Or.inr ⟨h, g⟩)],
   by rintro (rfl | rfl | ⟨h, g⟩)
      exacts [⟨Or.inl rfl, Or.inr hab.symm⟩, ⟨Or.inr hab, Or.inl rfl⟩, ⟨Or.inr h, Or.inr g⟩]⟩

private lemma not_isLeaf_of_mem_inter_closedNeighbor {V : Type*} {G : SimpleGraph V}
    {a b c z : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hz : z ∈ insert a (G.neighborSet a) ∩ insert b (G.neighborSet b)) : ¬ G.IsLeaf z := by
  rcases (mem_inter_closedNeighbor_iff_of_adj hab).mp hz with hza | hzb | ⟨haz, hbz⟩
  · exact not_isLeaf_of_adj_two hab hac (G.ne_of_adj hbc) ∘ (hza ▸ ·)
  · exact not_isLeaf_of_adj_two hab.symm hbc (G.ne_of_adj hac) ∘ (hzb ▸ ·)
  · exact not_isLeaf_of_adj_two haz.symm hbz.symm (G.ne_of_adj hab)

private lemma adj_of_mem_inter_of_not_adj {V : Type*} {G : SimpleGraph V} {a b u v : V}
    (hab : G.Adj a b) (hu : u ∈ insert a (G.neighborSet a) ∩ insert b (G.neighborSet b))
    (hv : v ∈ insert a (G.neighborSet a) ∩ insert b (G.neighborSet b))
    (huv_ne : u ≠ v) (hnuv : ¬ G.Adj u v) : G.Adj a u ∧ G.Adj b u := by
  have hv' := (mem_inter_closedNeighbor_iff_of_adj hab).mp hv
  have hua : u ≠ a := fun h ↦ by
    subst u; exact hv'.elim (huv_ne ∘ Eq.symm) fun g ↦ g.elim (hnuv ∘ (· ▸ hab)) (hnuv ∘ And.left)
  have hub : u ≠ b := fun h ↦ by
    subst u
    exact hv'.elim (hnuv ∘ (· ▸ hab.symm)) fun g ↦ g.elim (huv_ne ∘ Eq.symm) (hnuv ∘ And.right)
  exact ((mem_inter_closedNeighbor_iff_of_adj hab).mp hu).resolve_left hua |>.resolve_left hub

private lemma not_isolated_and_clique_of_compl_triangle {V : Type*} {G : SimpleGraph V}
    {a b c : V} (hab : Gᶜ.Adj a b) (hac : Gᶜ.Adj a c) (hbc : Gᶜ.Adj b c) :
    ¬ ∃ d : V, G.IsIsolated d ∧ ∀ x y : V, x ≠ d → y ≠ d → x ≠ y → G.Adj x y := by
  rintro ⟨d, _, hd⟩
  by_cases ha : a = d
  · exact hbc.2 (hd b c (ha ▸ hab.1.symm) (ha ▸ hac.1.symm) hbc.1)
  · by_cases hb : b = d
    · exact hac.2 (hd a c ha (hb ▸ hbc.1.symm) hac.1)
    · exact hab.2 (hd a b ha hb hab.1)

private lemma eq_of_mem_union_leafNeighbors_of_not_two_le {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v x y : V}
    (hlt : ¬ 2 ≤ (G.leafNeighbors u ∪ G.leafNeighbors v).ncard)
    (hx : x ∈ G.leafNeighbors u ∪ G.leafNeighbors v)
    (hy : y ∈ G.leafNeighbors u ∪ G.leafNeighbors v) : x = y := by
  by_contra hne
  have hsub := Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
  exact hlt (Set.ncard_pair hne ▸ Set.ncard_le_ncard hsub (Set.toFinite _))

private def walkFromGetVert {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) (i : ℕ) :
    ∀ (d : ℕ), i + d ≤ w.length → G.Walk (w.getVert i) (w.getVert (i + d))
  | 0, _ => .nil
  | d + 1, hd => (walkFromGetVert w i d (Nat.le_of_succ_le hd)).append
      (.cons (w.adj_getVert_succ (Nat.lt_of_succ_le hd)) .nil)

private lemma length_walkFromGetVert {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (i d : ℕ) (hd : i + d ≤ w.length) :
    (walkFromGetVert w i d hd).length = d := by
  induction d with | zero => rfl | succ d ih => simp [walkFromGetVert, ih]

/-! ### 2. Non-Bipartite Triangle-Free Graphs -/

/-- Every finite non-bipartite triangle-free graph `G` admits a 3-role assignment on its
complementary prism `complementaryPrism G`. -/
theorem hasKRoleAssignment_three_of_not_isBipartite_cliqueFree {V : Type*} [Finite V]
    (G : SimpleGraph V) (hnb : ¬ G.IsBipartite) (hcf : G.CliqueFree 3) :
    HasKRoleAssignment (complementaryPrism G) 3 := by
  classical
  let _ := Fintype.ofFinite V
  have h5e : (5 : ℕ∞) ≤ G.eoddGirth := G.cliqueFree_three_iff_five_le_eoddGirth.mp hcf
  rw [← G.natCast_oddGirth_eq_eoddGirth hnb] at h5e
  have h5g : 5 ≤ G.oddGirth := ENat.natCast_le_natCast.mp h5e
  have hgle : G.oddGirth ≤ Fintype.card V := G.oddGirth_le_card hnb
  obtain ⟨u₀, w, hw, ⟨k, hk⟩, hlen⟩ := G.exists_oddGirth_eq_length hnb
  have h5w : 5 ≤ w.length := hlen ▸ h5g
  by_cases hcard6 : 6 ≤ Fintype.card V
  · let s := w.length
    let a := w.getVert 0; let u₁ := w.getVert 1; let b := w.getVert 2
    let u₃ := w.getVert 3; let uLast := w.getVert (s - 1)
    have hau₁ : G.Adj a u₁ := w.adj_getVert_succ (by omega)
    have hu₁b : G.Adj u₁ b := w.adj_getVert_succ (by omega)
    have hbu₃ : G.Adj b u₃ := w.adj_getVert_succ (by omega)
    have huLast_a : G.Adj uLast a := by
      have hadj := w.adj_getVert_succ (show s - 1 < w.length by omega)
      have hend : w.getVert (s - 1 + 1) = a := by
        rw [show s - 1 + 1 = w.length by omega, w.getVert_length]; exact w.getVert_zero.symm
      exact hend ▸ hadj
    have hnab : ¬ G.Adj a b := fun hab ↦
      hcf {a, u₁, b} (G.is3Clique_triple_iff.mpr ⟨hau₁, hab, hu₁b⟩)
    have hnb_uLast : ¬ G.Adj b uLast := fun hbu ↦ by
      let c : G.Walk b b := ((walkFromGetVert w 2 (s - 3) (by omega)).copy rfl
        (congrArg w.getVert (by omega))).append (.cons hbu.symm .nil)
      have hclen : c.length = s - 2 := by
        simp only [c, Walk.length_append, Walk.length_copy, length_walkFromGetVert,
          Walk.length_cons, Walk.length_nil]; omega
      have := c.oddGirth_le_length_of_odd ⟨k - 1, by omega⟩; omega
    have hu₃_ne_a : u₃ ≠ a := fun heq ↦ by
      let c : G.Walk a a := (walkFromGetVert w 0 3 (by omega)).copy rfl heq
      have hclen : c.length = 3 := by simp [c, length_walkFromGetVert]
      have := c.oddGirth_le_length_of_odd ⟨1, by omega⟩; omega
    have hnau₃ : ¬ G.Adj a u₃ := fun hau₃ ↦ by
      have hend : w.getVert (3 + (s - 3)) = a := by
        rw [show 3 + (s - 3) = w.length by omega, w.getVert_length]; exact w.getVert_zero.symm
      let c : G.Walk a a := .cons hau₃ ((walkFromGetVert w 3 (s - 3) (by omega)).copy rfl hend)
      have hclen : c.length = s - 2 := by
        simp only [c, Walk.length_cons, Walk.length_copy, length_walkFromGetVert]; omega
      have := c.oddGirth_le_length_of_odd ⟨k - 1, by omega⟩; omega
    exact ⟨roleGraph3₄, hasRoleAssignment_of_triangleFree_six G hcard6 hcf hnab
      ⟨u₁, hau₁, hu₁b.symm⟩ ⟨uLast, huLast_a.symm, hnb_uLast⟩
      ⟨u₃, hu₃_ne_a, hnau₃, (G.ne_of_adj hbu₃).symm⟩⟩
  · have hcard5 : Fintype.card V = 5 := by omega
    obtain ⟨f⟩ := (cycleGraph_isContained_iff (by decide : 2 < 5)).mpr ⟨u₀, w, hw, by omega⟩
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp [hcard5]⟩
    have hc5_common : ∀ i j : Fin 5, i ≠ j → ¬ (cycleGraph 5).Adj i j →
        ∃ m : Fin 5, (cycleGraph 5).Adj i m ∧ (cycleGraph 5).Adj j m := by decide
    let e : cycleGraph 5 ≃g G :=
      { toEquiv := Equiv.ofBijective f hf_bij
        map_rel_iff' := fun {i j} ↦ ⟨fun hadj ↦ by
          by_contra hnadj
          obtain ⟨m, him, hjm⟩ := hc5_common i j (fun h ↦ G.ne_of_adj hadj (congrArg f h)) hnadj
          exact hcf {f i, f j, f m}
            (G.is3Clique_triple_iff.mpr ⟨hadj, f.toHom.map_rel him, f.toHom.map_rel hjm⟩),
          fun hadj ↦ f.toHom.map_rel hadj⟩ }
    exact ⟨roleGraph3₂,
      (hasRoleAssignment_iff_of_iso (complementaryPrismIsoOfIso e) roleGraph3₂).mp
        hasRoleAssignment_c5_roleGraph3₂⟩

/-! ### 3. Triangle Conditions and Leaf-Count Lemmas -/

private lemma hasRoleAssignment_of_triangle_leaf_set {V : Type*} (G : SimpleGraph V)
    {a b c : V} {F : Set V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hF_leaf : ∀ z ∈ F, G.IsLeaf z) (hF_adj : ∀ z ∈ F, ∀ y : V, G.Adj z y → y = a ∨ y = b)
    (hna : ∀ z : V, G.Adj a z → G.IsLeaf z → z ∈ F)
    (hnb : ∀ z : V, G.Adj b z → G.IsLeaf z → z ∈ F)
    (hnonadj : ∀ x : V, x ≠ a → x ≠ b →
      ∃ y : V, y ∉ insert a (G.neighborSet a) ∩ insert b (G.neighborSet b) ∧
        y ≠ x ∧ ¬ G.Adj x y) :
    HasRoleAssignment (complementaryPrism G) roleGraph3₄ := by
  classical
  let Nab : Set V := insert a (G.neighborSet a) ∩ insert b (G.neighborSet b)
  have hc_niso : ¬ G.IsIsolated c := fun h ↦ h a hac.symm
  have hca_ne : c ≠ a := (G.ne_of_adj hac).symm
  have hcb_ne : c ≠ b := (G.ne_of_adj hbc).symm
  have ha_Nab : a ∈ Nab := ⟨Or.inl rfl, Or.inr hab.symm⟩
  have hb_Nab : b ∈ Nab := ⟨Or.inr hab, Or.inl rfl⟩
  have hc_Nab : c ∈ Nab := ⟨Or.inr hac, Or.inr hbc⟩
  have hF_not_Nab : ∀ z ∈ F, z ∉ Nab := fun z hz hzNab ↦
    not_isLeaf_of_mem_inter_closedNeighbor hab hac hbc hzNab (hF_leaf z hz)
  have hiso_not_Nab : ∀ x : V, G.IsIsolated x → x ∉ Nab := fun x hiso hxNab ↦ by
    rcases (mem_inter_closedNeighbor_iff_of_adj hab).mp hxNab with hxa | hxb | ⟨hax, _⟩
    · exact (hxa ▸ hiso) b hab
    · exact (hxb ▸ hiso) a hab.symm
    · exact hiso a hax.symm
  have hc2L : ¬ (G.IsIsolated c ∨ c ∈ F) ∧ ¬ (c = a ∨ c = b) :=
    ⟨not_or.mpr ⟨hc_niso, fun h ↦ hF_not_Nab c h hc_Nab⟩, not_or.mpr ⟨hca_ne, hcb_ne⟩⟩
  refine hasRoleAssignment_roleGraph3₄_of_predicates G
    (fun x ↦ G.IsIsolated x ∨ x ∈ F) (fun x ↦ x = a ∨ x = b)
    (fun x ↦ x = a ∨ x = b) (fun x ↦ x ∉ Nab)
    (fun x h0 h1 ↦ h0.elim (hiso_not_Nab x · (h1.elim (· ▸ ha_Nab) (· ▸ hb_Nab)))
      (hF_not_Nab x · (h1.elim (· ▸ ha_Nab) (· ▸ hb_Nab))))
    (fun _ h0 h1 ↦ h1 (h0.elim (· ▸ ha_Nab) (· ▸ hb_Nab))) (Or.inr ⟨a, Or.inl rfl⟩)
    (fun x y h0 hxy ↦ h0.elim (fun hi ↦ absurd hxy (hi y)) (hF_adj x · y hxy))
    (fun x h0 ↦ h0.elim (hiso_not_Nab x) (hF_not_Nab x)) (fun _ h ↦ h)
    (fun x y h0 hne hnxy hy ↦ by
      rcases h0 with hxa | hxb <;> subst x
      · exact hnxy (hy.1.resolve_left hne.symm)
      · exact hnxy (hy.2.resolve_left hne.symm)) ?_ ?_ ?_ ?_
  · rintro x (hxa | hxb) <;> subst x
    · exact ⟨Or.inl (Or.inl rfl), Or.inr ⟨b, hab, Or.inr rfl⟩, Or.inr ⟨c, hac, hc2L⟩⟩
    · exact ⟨Or.inl (Or.inr rfl), Or.inr ⟨a, hab.symm, Or.inl rfl⟩, Or.inr ⟨c, hbc, hc2L⟩⟩
  · intro x hxNab
    have hxa : x ≠ a := fun h ↦ hxNab (h ▸ ha_Nab)
    have hxb : x ≠ b := fun h ↦ hxNab (h ▸ hb_Nab)
    have w0 : (G.IsIsolated x ∨ x ∈ F) ∨ ∃ y, x ≠ y ∧ ¬ G.Adj x y ∧ (y = a ∨ y = b) :=
      if hax : G.Adj a x then
        Or.inr ⟨b, hxb, fun h ↦ hxNab ⟨Or.inr hax, Or.inr h.symm⟩, Or.inr rfl⟩
      else Or.inr ⟨a, hxa, fun h ↦ hax h.symm, Or.inl rfl⟩
    obtain ⟨y, hyNab, hyx, hnxy⟩ := hnonadj x hxa hxb
    refine ⟨w0, Or.inr ⟨y, hyx.symm, hnxy, hyNab⟩, ?_⟩
    by_cases hx0 : G.IsIsolated x ∨ x ∈ F
    · exact Or.inr ⟨c,
        hx0.elim (fun hi h ↦ hc_niso (h ▸ hi)) fun hxF h ↦ hF_not_Nab c (h ▸ hxF) hc_Nab,
        hx0.elim (· c) fun hxF hxc ↦ (hF_adj x hxF c hxc).elim hca_ne hcb_ne,
        not_or.mpr ⟨hca_ne, hcb_ne⟩, not_not.mpr hc_Nab⟩
    · exact Or.inl ⟨hx0, not_or.mpr ⟨hxa, hxb⟩⟩
  · intro x hx0 hnot_ab
    obtain ⟨hniso, hxF⟩ := not_or.mp hx0
    obtain ⟨hxa, hxb⟩ := not_or.mp hnot_ab
    by_cases hxNab : x ∈ Nab
    · have hax := ((mem_inter_closedNeighbor_iff_of_adj hab).mp hxNab).resolve_left hxa
        |>.resolve_left hxb |>.1
      exact ⟨Or.inr ⟨a, hax.symm, Or.inl rfl⟩, Or.inl ⟨hnot_ab, not_not.mpr hxNab⟩⟩
    · have hex_y : ∃ y : V, G.Adj x y ∧ y ≠ a ∧ y ≠ b := by
        by_cases hax : G.Adj a x
        · obtain ⟨y, hxy, hya⟩ := exists_adj_ne_of_not_isIsolated_of_not_isLeaf hniso
            (fun hl ↦ hxF (hna x hax hl)) a
          exact ⟨y, hxy, hya, fun hyb ↦ hxNab ⟨Or.inr hax, Or.inr (hyb ▸ hxy.symm)⟩⟩
        · by_cases hbx : G.Adj b x
          · obtain ⟨y, hxy, hyb⟩ := exists_adj_ne_of_not_isIsolated_of_not_isLeaf hniso
              (fun hl ↦ hxF (hnb x hbx hl)) b
            exact ⟨y, hxy, fun hya ↦ hax (hya ▸ hxy.symm), hyb⟩
          · obtain ⟨y, hxy⟩ := exists_adj_iff_not_isIsolated.mpr hniso
            exact ⟨y, hxy, fun hya ↦ hax (hya ▸ hxy.symm), fun hyb ↦ hbx (hyb ▸ hxy.symm)⟩
      obtain ⟨y, hxy, hya, hyb⟩ := hex_y
      exact ⟨Or.inl hxNab, Or.inr ⟨y, hxy, not_or.mpr ⟨fun h ↦ h x hxy.symm,
        fun hyF ↦ (hF_adj y hyF x hxy.symm).elim hxa hxb⟩, not_or.mpr ⟨hya, hyb⟩⟩⟩
  · intro x hnot_ab hxNab_nn
    obtain ⟨hxa, hxb⟩ := not_or.mp hnot_ab
    have hxNab : x ∈ Nab := not_not.mp hxNab_nn
    obtain ⟨y, hyNab, hyx, hnxy⟩ := hnonadj x hxa hxb
    exact ⟨Or.inr ⟨y, hyx.symm, hnxy, hyNab⟩,
      Or.inl ⟨not_or.mpr ⟨fun hi ↦ hiso_not_Nab x hi hxNab, fun hF ↦ hF_not_Nab x hF hxNab⟩,
        hnot_ab⟩⟩

/-- If `{a, b, c}` is a 3-clique of `G` such that neither `a` nor `b` has leaf neighbors, and
every vertex `x ∉ {a, b}` has a non-neighbor `y ≠ x` outside `N_G[a] ∩ N_G[b]`, then
`complementaryPrism G` admits a `roleGraph3₄`-role assignment. -/
theorem hasRoleAssignment_of_triangle_no_leaf_neighbors {V : Type*} (G : SimpleGraph V)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hna : ∀ z : V, G.Adj a z → ¬ G.IsLeaf z) (hnb : ∀ z : V, G.Adj b z → ¬ G.IsLeaf z)
    (hnonadj : ∀ x : V, x ≠ a → x ≠ b →
      ∃ y : V, y ∉ insert a (G.neighborSet a) ∩ insert b (G.neighborSet b) ∧
        y ≠ x ∧ ¬ G.Adj x y) :
    HasRoleAssignment (complementaryPrism G) roleGraph3₄ :=
  hasRoleAssignment_of_triangle_leaf_set G (F := ∅) hab hac hbc (by simp) (by simp)
    (fun z haz hzl ↦ absurd hzl (hna z haz)) (fun z hbz hzl ↦ absurd hzl (hnb z hbz)) hnonadj

private lemma hasRoleAssignment_of_triangle_pair_two_leaf_neighbors {V : Type*} (G : SimpleGraph V)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hleaves : 2 ≤ (G.leafNeighbors a ∪ G.leafNeighbors b).ncard) :
    HasRoleAssignment (complementaryPrism G) roleGraph3₄ := by
  let F : Set V := G.leafNeighbors a ∪ G.leafNeighbors b
  have hF_nt : F.Nontrivial := by
    by_contra hnt
    rcases (Set.not_nontrivial_iff.mp hnt).eq_empty_or_singleton with h0 | ⟨z, hz⟩ <;>
      simp [F, *] at hleaves
  obtain ⟨f₁, hf₁, f₂, hf₂, hf₁₂⟩ := hF_nt
  have hF_leaf : ∀ z ∈ F, G.IsLeaf z := by rintro z (hz | hz) <;> exact hz.2
  have hF_adj : ∀ z ∈ F, ∀ y : V, G.Adj z y → y = a ∨ y = b := by
    rintro z (⟨haz, hzl⟩ | ⟨hbz, hzl⟩) y hzy
    · exact Or.inl (hzl.eq_of_adj hzy haz.symm)
    · exact Or.inr (hzl.eq_of_adj hzy hbz.symm)
  refine hasRoleAssignment_of_triangle_leaf_set G (F := F) hab hac hbc hF_leaf hF_adj
    (fun _ haz hzl ↦ Or.inl ⟨haz, hzl⟩) (fun _ hbz hzl ↦ Or.inr ⟨hbz, hzl⟩) fun x hxa hxb ↦ ?_
  by_cases hxf₁ : x = f₁
  · subst x
    exact ⟨f₂, fun h ↦ not_isLeaf_of_mem_inter_closedNeighbor hab hac hbc h (hF_leaf f₂ hf₂),
      hf₁₂.symm, fun h ↦ (hF_adj f₂ hf₂ f₁ h.symm).elim hxa hxb⟩
  · exact ⟨f₁, fun h ↦ not_isLeaf_of_mem_inter_closedNeighbor hab hac hbc h (hF_leaf f₁ hf₁),
      Ne.symm hxf₁, fun h ↦ (hF_adj f₁ hf₁ x h.symm).elim hxa hxb⟩

/-- If `{a, b, c}` is a 3-clique of a finite graph `G` with at least two leaf neighbors in total
(`2 ≤ (G.leafNeighbors a ∪ G.leafNeighbors b ∪ G.leafNeighbors c).ncard`), then
`complementaryPrism G` admits a `roleGraph3₄`-role assignment. -/
theorem hasRoleAssignment_of_triangle_two_leaf_neighbors {V : Type*} [Finite V] (G : SimpleGraph V)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hleaves : 2 ≤ (G.leafNeighbors a ∪ G.leafNeighbors b ∪ G.leafNeighbors c).ncard) :
    HasRoleAssignment (complementaryPrism G) roleGraph3₄ := by
  let F : Set V := G.leafNeighbors a ∪ G.leafNeighbors b ∪ G.leafNeighbors c
  have hF_nt : F.Nontrivial := by
    by_contra hnt
    rcases (Set.not_nontrivial_iff.mp hnt).eq_empty_or_singleton with h0 | ⟨z, hz⟩ <;>
      simp [F, *] at hleaves
  obtain ⟨f₁, hf₁, f₂, hf₂, hf₁₂⟩ := hF_nt
  have hpair {u v : V} (h₁ : f₁ ∈ G.leafNeighbors u ∪ G.leafNeighbors v)
      (h₂ : f₂ ∈ G.leafNeighbors u ∪ G.leafNeighbors v) :
      2 ≤ (G.leafNeighbors u ∪ G.leafNeighbors v).ncard := by
    have hsub : ({f₁, f₂} : Set V) ⊆ G.leafNeighbors u ∪ G.leafNeighbors v := fun x hx ↦ by
      rcases hx with rfl | rfl <;> assumption
    simpa [Set.ncard_pair hf₁₂] using Set.ncard_le_ncard hsub
  rcases hf₁ with (hf₁a | hf₁b) | hf₁c <;> rcases hf₂ with (hf₂a | hf₂b) | hf₂c
  · exact hasRoleAssignment_of_triangle_pair_two_leaf_neighbors G hab hac hbc
      (hpair (Or.inl hf₁a) (Or.inl hf₂a))
  · exact hasRoleAssignment_of_triangle_pair_two_leaf_neighbors G hab hac hbc
      (hpair (Or.inl hf₁a) (Or.inr hf₂b))
  · exact hasRoleAssignment_of_triangle_pair_two_leaf_neighbors G hac hab hbc.symm
      (hpair (Or.inl hf₁a) (Or.inr hf₂c))
  · exact hasRoleAssignment_of_triangle_pair_two_leaf_neighbors G hab hac hbc
      (hpair (Or.inr hf₁b) (Or.inl hf₂a))
  · exact hasRoleAssignment_of_triangle_pair_two_leaf_neighbors G hab hac hbc
      (hpair (Or.inr hf₁b) (Or.inr hf₂b))
  · exact hasRoleAssignment_of_triangle_pair_two_leaf_neighbors G hbc hab.symm hac.symm
      (hpair (Or.inl hf₁b) (Or.inr hf₂c))
  · exact hasRoleAssignment_of_triangle_pair_two_leaf_neighbors G hac hab hbc.symm
      (hpair (Or.inr hf₁c) (Or.inl hf₂a))
  · exact hasRoleAssignment_of_triangle_pair_two_leaf_neighbors G hbc hab.symm hac.symm
      (hpair (Or.inr hf₁c) (Or.inl hf₂b))
  · exact hasRoleAssignment_of_triangle_pair_two_leaf_neighbors G hac hab hbc.symm
      (hpair (Or.inr hf₁c) (Or.inr hf₂c))

private lemma triangle_no_leaf_neighbors_or_roleGraph3₄ {V : Type*} [Finite V] (G : SimpleGraph V)
    {a₀ b₀ c₀ : V} (hab₀ : G.Adj a₀ b₀) (hac₀ : G.Adj a₀ c₀) (hbc₀ : G.Adj b₀ c₀) :
    HasRoleAssignment (complementaryPrism G) roleGraph3₄ ∨
      ∃ a b c : V, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
        (∀ z : V, G.Adj a z → ¬ G.IsLeaf z) ∧ (∀ z : V, G.Adj b z → ¬ G.IsLeaf z) := by
  by_cases h12 : 2 ≤ (G.leafNeighbors a₀ ∪ G.leafNeighbors b₀).ncard
  · exact Or.inl (hasRoleAssignment_of_triangle_pair_two_leaf_neighbors G hab₀ hac₀ hbc₀ h12)
  by_cases h23 : 2 ≤ (G.leafNeighbors b₀ ∪ G.leafNeighbors c₀).ncard
  · exact Or.inl
      (hasRoleAssignment_of_triangle_pair_two_leaf_neighbors G hbc₀ hab₀.symm hac₀.symm h23)
  by_cases h31 : 2 ≤ (G.leafNeighbors c₀ ∪ G.leafNeighbors a₀).ncard
  · exact Or.inl
      (hasRoleAssignment_of_triangle_pair_two_leaf_neighbors G hac₀.symm hbc₀.symm hab₀ h31)
  have hdisj : ∀ {u v : V}, u ≠ v → ¬ 2 ≤ (G.leafNeighbors u ∪ G.leafNeighbors v).ncard →
      ∀ f : V, G.Adj u f → G.IsLeaf f → ∀ z : V, G.Adj v z → ¬ G.IsLeaf z :=
    fun huv hlt f huf hfl z hvz hzl ↦ huv (hfl.eq_of_adj huf.symm
      ((eq_of_mem_union_leafNeighbors_of_not_two_le hlt (Or.inl ⟨huf, hfl⟩)
        (Or.inr ⟨hvz, hzl⟩)) ▸ hvz.symm))
  by_cases ha_sup : ∃ f : V, G.Adj a₀ f ∧ G.IsLeaf f
  · obtain ⟨f, haf, hfl⟩ := ha_sup
    exact Or.inr ⟨b₀, c₀, a₀, hbc₀, hab₀.symm, hac₀.symm,
      hdisj (G.ne_of_adj hab₀) h12 f haf hfl,
      hdisj (G.ne_of_adj hac₀) (Set.union_comm _ _ ▸ h31) f haf hfl⟩
  · push Not at ha_sup
    by_cases hb_sup : ∃ f : V, G.Adj b₀ f ∧ G.IsLeaf f
    · obtain ⟨f, hbf, hfl⟩ := hb_sup
      exact Or.inr ⟨a₀, c₀, b₀, hac₀, hab₀, hbc₀.symm, ha_sup,
        hdisj (G.ne_of_adj hbc₀) h23 f hbf hfl⟩
    · push Not at hb_sup; exact Or.inr ⟨a₀, b₀, c₀, hab₀, hac₀, hbc₀, ha_sup, hb_sup⟩

/-- If a finite graph `G` has an isolated vertex, contains a 3-clique, and is not of the form
`K₁ ∪ K_{n-1}`, then `complementaryPrism G` admits a `roleGraph3₄`-role assignment. -/
theorem hasRoleAssignment_of_isolated_and_triangle {V : Type*} [Finite V] (G : SimpleGraph V)
    (hiso : ∃ d : V, G.IsIsolated d)
    (hnot_k1_clique : ¬ ∃ d : V, G.IsIsolated d ∧ ∀ x y : V, x ≠ d → y ≠ d → x ≠ y → G.Adj x y)
    (htri : ¬ G.CliqueFree 3) :
    HasRoleAssignment (complementaryPrism G) roleGraph3₄ := by
  classical
  obtain ⟨d, hd⟩ := hiso
  obtain ⟨s, hs⟩ := not_forall.mp htri
  obtain ⟨a₀, b₀, c₀, hab₀, hac₀, hbc₀, -⟩ := G.is3Clique_iff.mp (not_not.mp hs)
  rcases triangle_no_leaf_neighbors_or_roleGraph3₄ G hab₀ hac₀ hbc₀ with
    hdone | ⟨a, b, c, hab, hac, hbc, hna, hnb⟩
  · exact hdone
  let Nab : Set V := insert a (G.neighborSet a) ∩ insert b (G.neighborSet b)
  have hd_ne_a : d ≠ a := fun h ↦ hd b (h ▸ hab)
  have hd_not_Nab : d ∉ Nab := fun h ↦ hd_ne_a (h.1.resolve_right fun had ↦ hd a had.symm)
  by_cases hex_other : ∃ y : V, y ∉ Nab ∧ y ≠ d
  · obtain ⟨y₀, hy₀_Nab, hy₀_d⟩ := hex_other
    refine hasRoleAssignment_of_triangle_no_leaf_neighbors G hab hac hbc hna hnb fun x _ _ ↦ ?_
    by_cases hxd : x = d
    · subst x; exact ⟨y₀, hy₀_Nab, hy₀_d, hd y₀⟩
    · exact ⟨d, hd_not_Nab, Ne.symm hxd, fun h ↦ hd x h.symm⟩
  · have hcov : ∀ y : V, y = d ∨ y ∈ Nab := fun y ↦
      by_contra fun hnot ↦ by push Not at hnot; exact hex_other ⟨y, hnot.2, hnot.1⟩
    have hnoleaf : ∀ z : V, ¬ G.IsLeaf z := fun z hzl ↦ (hcov z).elim
      (fun hzd ↦ by obtain ⟨w, hzw, -⟩ := hzl; exact hd w (hzd ▸ hzw))
      fun hzNab ↦ not_isLeaf_of_mem_inter_closedNeighbor hab hac hbc hzNab hzl
    have hnot_all : ¬ ∀ x y : V, x ≠ d → y ≠ d → x ≠ y → G.Adj x y :=
      fun hall ↦ hnot_k1_clique ⟨d, hd, hall⟩
    push Not at hnot_all
    obtain ⟨u, v, hud, hvd, huv_ne, hnuv⟩ := hnot_all
    obtain ⟨hau, hbu⟩ := adj_of_mem_inter_of_not_adj hab
      ((hcov u).resolve_left hud) ((hcov v).resolve_left hvd) huv_ne hnuv
    refine hasRoleAssignment_of_triangle_no_leaf_neighbors G hau.symm hbu.symm hab
      (fun z _ ↦ hnoleaf z) (fun z _ ↦ hnoleaf z) fun x _ _ ↦ ?_
    by_cases hxd : x = d
    · subst x; exact ⟨v, fun hv_ua ↦ hnuv (hv_ua.1.resolve_left huv_ne.symm), hvd, hd v⟩
    · exact ⟨d, fun hd_ua ↦ hd_ne_a (hd_ua.2.resolve_right fun had ↦ hd a had.symm),
        Ne.symm hxd, fun h ↦ hd x h.symm⟩

/-! ### 4. Graphs with a Unique Leaf or Degree-Two Leaf Support -/

/-- First unique-leaf triangle case: if `G` is a finite graph with a unique leaf `f` (whose sole
neighbor is `c`), a 3-clique `{a, b, c}`, a vertex `u ∉ N_G[a] ∪ {f}`, and `c` adjacent to every
vertex outside `N_G[a] ∩ N_G[b]` (which in particular rules out isolated vertices), then
`complementaryPrism G` admits a `roleGraph3₄`-role assignment. -/
theorem hasRoleAssignment_of_unique_leaf_triangle_case1 {V : Type*} [Finite V]
    (G : SimpleGraph V) {f a b c : V} (hf_uniq : G.leafSet = {f})
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) (hfc : G.neighborSet f = {c})
    (hu : ∃ u : V, u ≠ a ∧ ¬ G.Adj a u ∧ u ≠ f)
    (hc_dom : ∀ y : V, y ∉ insert a (G.neighborSet a) ∩ insert b (G.neighborSet b) → G.Adj c y) :
    HasRoleAssignment (complementaryPrism G) roleGraph3₄ := by
  classical
  have hf : G.IsLeaf f := by rw [← mem_leafSet_iff, hf_uniq]; rfl
  have hf_adj_iff (y : V) : G.Adj f y ↔ y = c := by
    rw [← mem_neighborSet, hfc, Set.mem_singleton_iff]
  have hfc_adj : G.Adj f c := (hf_adj_iff c).mpr rfl
  have hfa : f ≠ a := fun h ↦ not_isLeaf_of_adj_two hab hac (G.ne_of_adj hbc) (h ▸ hf)
  have hfc_ne : f ≠ c := fun h ↦ not_isLeaf_of_adj_two hac.symm hbc.symm (G.ne_of_adj hab) (h ▸ hf)
  have hnaf : ¬ G.Adj a f := fun haf ↦ G.ne_of_adj hac ((hf_adj_iff a).mp haf.symm)
  obtain ⟨u, hua, hnau, huf⟩ := hu
  have hnfu : ¬ G.Adj f u := (hf_adj_iff u).not.mpr fun h ↦ hnau (h ▸ hac)
  by_cases hc_univ : G.IsUniversal c
  · rw [← hasRoleAssignment_compl_prism_iff]
    exact hasRoleAssignment_of_isolated_and_triangle Gᶜ
      ⟨c, isIsolated_compl_iff_isUniversal.mpr hc_univ⟩
      (not_isolated_and_clique_of_compl_triangle ⟨G.ne_of_adj hab, fun h ↦ h.2 hab⟩
        ⟨G.ne_of_adj hac, fun h ↦ h.2 hac⟩ ⟨G.ne_of_adj hbc, fun h ↦ h.2 hbc⟩)
      fun hcf ↦ hcf {a, u, f} (Gᶜ.is3Clique_triple_iff.mpr
        ⟨⟨hua.symm, hnau⟩, ⟨hfa.symm, hnaf⟩, ⟨huf, fun huf_adj ↦ hnfu huf_adj.symm⟩⟩)
  · let C : Set V := {x : V | x ≠ f ∧ ∀ y : V, y ≠ x → (G.Adj x y ↔ y ≠ f)}
    have hfC : f ∉ C := fun h ↦ h.1 rfl
    have haC : a ∉ C := fun h ↦ hnau ((h.2 u hua).mpr huf)
    have huC : u ∉ C := fun h ↦ hnau ((h.2 a hua.symm).mpr hfa.symm).symm
    have hcC : c ∉ C := fun h ↦ ((h.2 f hfc_ne).mp hfc_adj.symm) rfl
    have hC_sub_Na : ∀ x ∈ C, G.Adj a x := fun x hx ↦
      ((hx.2 a (fun h ↦ haC (h ▸ hx))).mpr hfa.symm).symm
    refine hasRoleAssignment_roleGraph3₄_of_predicates G
      (fun x ↦ x = a ∨ x = f) (fun x ↦ G.Adj a x) (fun x ↦ x ∈ C) (fun x ↦ x = a ∨ x = f)
      (fun _ h0 h1 ↦ h0.elim (G.ne_of_adj h1.symm) fun hxf ↦ hnaf (hxf ▸ h1))
      (fun _ hxC h1 ↦ h1.elim (haC ∘ (· ▸ hxC)) (hfC ∘ (· ▸ hxC))) (Or.inl ⟨a, Or.inl rfl⟩)
      (fun _ y h0 hxy ↦ h0.elim (· ▸ hxy) fun hxf ↦ ((hf_adj_iff y).mp (hxf ▸ hxy)).symm ▸ hac)
      (fun _ h ↦ h) hC_sub_Na
      (fun x y hxC hne hna ↦ Or.inr (by_contra fun hyf ↦ hna ((hxC.2 y hne.symm).mpr hyf)))
      ?_ ?_ ?_ ?_
    · intro x hax
      refine ⟨Or.inr ⟨a, hax.symm, Or.inl rfl⟩, ?_⟩
      by_cases hxC : x ∈ C
      · exact ⟨Or.inr ⟨c, (hxC.2 c (fun h ↦ hcC (h ▸ hxC))).mpr hfc_ne.symm, hac⟩,
          Or.inr ⟨u, (hxC.2 u (fun h ↦ huC (h ▸ hxC))).mpr huf, not_or.mpr ⟨hua, huf⟩, hnau⟩⟩
      · refine ⟨?_, Or.inl ⟨hxC, not_or.mpr ⟨G.ne_of_adj hax.symm, fun h ↦ hnaf (h ▸ hax)⟩⟩⟩
        by_cases hxb : x = b
        · subst x; exact Or.inr ⟨c, hbc, hac⟩
        · exact if hbx : G.Adj b x then Or.inr ⟨b, hbx.symm, hab⟩
            else Or.inr ⟨c, (hc_dom x fun hxNab ↦ hbx (hxNab.2.resolve_left hxb)).symm, hac⟩
    · rintro x (hxa | hxf) <;> subst x
      · exact ⟨Or.inl (Or.inl rfl), Or.inr ⟨f, hfa.symm, hnaf, Or.inr rfl⟩,
          Or.inr ⟨u, hua.symm, hnau, huC, not_or.mpr ⟨hua, huf⟩⟩⟩
      · exact ⟨Or.inl (Or.inr rfl), Or.inr ⟨a, hfa, fun h ↦ hnaf h.symm, Or.inl rfl⟩,
          Or.inr ⟨u, huf.symm, hnfu, huC, not_or.mpr ⟨hua, huf⟩⟩⟩
    · intro x hnot_af hnax
      exact ⟨Or.inr ⟨c, (hc_dom x fun h ↦ hnax (h.1.resolve_left (not_or.mp hnot_af).1)).symm,
          hac⟩, Or.inl ⟨fun h ↦ hnax (hC_sub_Na x h), hnot_af⟩⟩
    · intro x hxC hnot_af
      obtain ⟨hxa, hxf⟩ := not_or.mp hnot_af
      by_cases hax : G.Adj a x
      · have hex_y : ∃ y : V, y ≠ x ∧ y ≠ f ∧ ¬ G.Adj x y := by
          by_cases hxc : x = c
          · subst x; simp only [IsUniversal, not_forall] at hc_univ
            obtain ⟨y, hcy, hncy⟩ := hc_univ
            exact ⟨y, hcy.symm, fun hyf ↦ hncy (hyf ▸ hfc_adj.symm), hncy⟩
          · by_contra hnone; push Not at hnone
            exact hxC ⟨hxf, fun y hyx ↦
              ⟨fun hxy hyf ↦ hxc ((hf_adj_iff x).mp (hyf ▸ hxy.symm)), hnone y hyx⟩⟩
        obtain ⟨y, hyx, hyf, hnxy⟩ := hex_y
        exact ⟨Or.inl hax, Or.inr ⟨y, hyx.symm, hnxy, fun h ↦ hnxy ((h.2 x hyx.symm).mpr hxf).symm,
          not_or.mpr ⟨fun h ↦ hnxy (h ▸ hax.symm), hyf⟩⟩⟩
      · exact ⟨Or.inr ⟨a, hxa, fun h ↦ hax h.symm, Or.inl rfl⟩, Or.inl ⟨hnot_af, hax⟩⟩

/-- Second unique-leaf triangle case: if `G` has a unique leaf `f` with sole neighbor `d`, a
3-clique `{a, b, d}` such that `V = (N_G[a] ∩ N_G[b]) ∪ {f}` (which in particular rules out
isolated vertices), and `d` is not universal, then `complementaryPrism G` admits a
`roleGraph3₄`-role assignment. -/
theorem hasRoleAssignment_of_unique_leaf_triangle_case2 {V : Type*} (G : SimpleGraph V)
    {f a b d : V} (hf_uniq : G.leafSet = {f}) (hab : G.Adj a b) (had : G.Adj a d) (hbd : G.Adj b d)
    (hcov : ∀ x : V, x = f ∨ x ∈ insert a (G.neighborSet a) ∩ insert b (G.neighborSet b))
    (hfd : G.neighborSet f = {d}) (hnd : ¬ G.IsUniversal d) :
    HasRoleAssignment (complementaryPrism G) roleGraph3₄ := by
  classical
  have hf : G.IsLeaf f := by rw [← mem_leafSet_iff, hf_uniq]; rfl
  have hf_adj_iff (y : V) : G.Adj f y ↔ y = d := by
    rw [← mem_neighborSet, hfd, Set.mem_singleton_iff]
  have hfd_adj : G.Adj f d := (hf_adj_iff d).mpr rfl
  have hfa : f ≠ a := fun h ↦ not_isLeaf_of_adj_two hab had (G.ne_of_adj hbd) (h ▸ hf)
  have hfb : f ≠ b := fun h ↦ not_isLeaf_of_adj_two hab.symm hbd (G.ne_of_adj had) (h ▸ hf)
  have hfd_ne : f ≠ d := fun h ↦ not_isLeaf_of_adj_two had.symm hbd.symm (G.ne_of_adj hab) (h ▸ hf)
  have hba : b ≠ a := (G.ne_of_adj hab).symm
  have hbd_ne : b ≠ d := G.ne_of_adj hbd
  simp only [IsUniversal, not_forall] at hnd
  obtain ⟨w, hdw, hndw⟩ := hnd
  refine hasRoleAssignment_roleGraph3₄_of_predicates G
    (fun x ↦ x = f) (fun x ↦ x = a ∨ x = d)
    (fun x ↦ x = a ∨ x = d) (fun x ↦ ¬ (x = a ∨ x = d) ∧ (x = f ∨ ¬ G.Adj d x))
    (fun _ h0 h1 ↦ h1.elim (hfa ∘ h0.symm.trans) (hfd_ne ∘ h0.symm.trans)) (fun _ h0 h1 ↦ h1.1 h0)
    (Or.inl ⟨f, rfl⟩) (fun _ y hxf hxy ↦ Or.inr ((hf_adj_iff y).mp (hxf ▸ hxy)))
    (fun _ hxf ↦ ⟨hxf ▸ not_or.mpr ⟨hfa, hfd_ne⟩, Or.inl hxf⟩) (fun _ h ↦ h)
    (fun x y h0 hne hna ↦ by
      rcases h0 with rfl | rfl
      · exact (hcov y).elim (fun hyf ↦ ⟨hyf ▸ not_or.mpr ⟨hfa, hfd_ne⟩, Or.inl hyf⟩)
          fun hyNab ↦ absurd (hyNab.1.resolve_left hne.symm) hna
      · exact ⟨not_or.mpr ⟨fun hya ↦ hna (hya ▸ had.symm), hne.symm⟩, Or.inr hna⟩)
    ?_ ?_ ?_ ?_
  · rintro x (hxa | hxd) <;> subst x
    · exact ⟨Or.inl (Or.inl rfl), Or.inr ⟨d, had, Or.inr rfl⟩,
        Or.inr ⟨b, hab, hfb.symm, not_or.mpr ⟨hba, hbd_ne⟩⟩⟩
    · exact ⟨Or.inl (Or.inr rfl), Or.inr ⟨a, had.symm, Or.inl rfl⟩,
        Or.inr ⟨b, hbd.symm, hfb.symm, not_or.mpr ⟨hba, hbd_ne⟩⟩⟩
  · rintro x ⟨hnot_ad, hxf | hndx⟩
    · subst x
      exact ⟨Or.inl rfl,
        Or.inr ⟨w, fun h ↦ hndw (h.symm ▸ hfd_adj.symm), (hf_adj_iff w).not.mpr hdw.symm,
          not_or.mpr ⟨fun h ↦ hndw (h ▸ had.symm), hdw.symm⟩, Or.inr hndw⟩,
        Or.inr ⟨b, hfb, (hf_adj_iff b).not.mpr hbd_ne, not_or.mpr ⟨hba, hbd_ne⟩,
          fun hb1 ↦ hb1.2.elim hfb.symm fun h ↦ h hbd.symm⟩⟩
    · have hxd := (not_or.mp hnot_ad).2
      have hxf : x ≠ f := fun h ↦ hndx (h ▸ hfd_adj.symm)
      exact ⟨Or.inr ⟨d, hxd, fun h ↦ hndx h.symm, Or.inr rfl⟩,
        Or.inr ⟨f, hxf, fun h ↦ hxd ((hf_adj_iff x).mp h.symm),
          not_or.mpr ⟨hfa, hfd_ne⟩, Or.inl rfl⟩, Or.inl ⟨hxf, hnot_ad⟩⟩
  · intro x hxf hnot_ad
    by_cases hdx : G.Adj d x
    · exact ⟨Or.inr ⟨d, hdx.symm, Or.inr rfl⟩, Or.inl ⟨hnot_ad, fun h ↦ h.2.elim hxf (· hdx)⟩⟩
    · have hbx : G.Adj b x :=
        ((mem_inter_closedNeighbor_iff_of_adj hab).mp ((hcov x).resolve_left hxf)).resolve_left
          (not_or.mp hnot_ad).1 |>.resolve_left (fun h ↦ hdx (h ▸ hbd.symm)) |>.2
      exact ⟨Or.inl ⟨hnot_ad, Or.inr hdx⟩,
        Or.inr ⟨b, hbx.symm, hfb.symm, not_or.mpr ⟨hba, hbd_ne⟩⟩⟩
  · intro x hnot_ad hnot_q1
    have hxf : x ≠ f := fun h ↦ hnot_q1 ⟨hnot_ad, Or.inl h⟩
    exact ⟨Or.inr ⟨f, hxf, fun h ↦ (not_or.mp hnot_ad).2 ((hf_adj_iff x).mp h.symm),
        not_or.mpr ⟨hfa, hfd_ne⟩, Or.inl rfl⟩, Or.inl ⟨hxf, hnot_ad⟩⟩

/-- Degree-two leaf-support case: if `{a, b, c}` is a 3-clique of `G`, `f` is a leaf with
`G.neighborSet f = {d}`, `G.neighborSet d = {a, f}`, and `V = N_G[a] ∪ {f}`, then
`complementaryPrism G` admits a `roleGraph3₄`-role assignment. -/
theorem hasRoleAssignment_of_leaf_degree_two_support {V : Type*} (G : SimpleGraph V)
    {a b c d f : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hf : G.IsLeaf f) (hfn : G.neighborSet f = {d}) (hdn : G.neighborSet d = {a, f})
    (hcov : ∀ x : V, x = a ∨ G.Adj a x ∨ x = f) :
    HasRoleAssignment (complementaryPrism G) roleGraph3₄ := by
  have hf_adj_iff (y : V) : G.Adj f y ↔ y = d := by
    rw [← mem_neighborSet, hfn, Set.mem_singleton_iff]
  have hd_adj_iff (y : V) : G.Adj d y ↔ y = a ∨ y = f := by
    rw [← mem_neighborSet, hdn, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hfd : G.Adj f d := (hf_adj_iff d).mpr rfl
  have had : G.Adj a d := ((hd_adj_iff a).mpr (Or.inl rfl)).symm
  have hfa : f ≠ a := fun h ↦ not_isLeaf_of_adj_two hab hac (G.ne_of_adj hbc) (h ▸ hf)
  have hfb : f ≠ b := fun h ↦ not_isLeaf_of_adj_two hab.symm hbc (G.ne_of_adj hac) (h ▸ hf)
  have hfc : f ≠ c := fun h ↦ not_isLeaf_of_adj_two hac.symm hbc.symm (G.ne_of_adj hab) (h ▸ hf)
  have hca : c ≠ a := (G.ne_of_adj hac).symm
  have hda : d ≠ a := G.ne_of_adj had.symm
  have hdf : d ≠ f := (G.ne_of_adj hfd).symm
  have hndb : ¬ G.Adj d b := (hd_adj_iff b).not.mpr (not_or.mpr ⟨(G.ne_of_adj hab).symm, hfb.symm⟩)
  have hndc : ¬ G.Adj d c := (hd_adj_iff c).not.mpr (not_or.mpr ⟨hca, hfc.symm⟩)
  have hdc : d ≠ c := fun h ↦ hndb (h ▸ hbc.symm)
  have hncf : ¬ G.Adj c f := fun h ↦ hdc.symm ((hf_adj_iff c).mp h.symm)
  have hnaf : ¬ G.Adj a f := fun h ↦ hda.symm ((hf_adj_iff a).mp h.symm)
  refine hasRoleAssignment_roleGraph3₄_of_predicates G
    (fun x ↦ x = c) (fun x ↦ G.Adj c x) (fun x ↦ x = a) (fun x ↦ x = c ∨ x = f)
    (fun _ hxc hcx ↦ G.ne_of_adj hcx hxc.symm)
    (fun _ hxa hcf ↦ hcf.elim (fun hxc ↦ hca (hxc.symm.trans hxa))
      fun hxf ↦ hfa (hxf.symm.trans hxa))
    (Or.inl ⟨c, rfl⟩) (fun _ _ hxc hxy ↦ hxc ▸ hxy) (fun _ hxc ↦ Or.inl hxc)
    (fun _ hxa ↦ hxa ▸ hac.symm)
    (fun _ y hxa hne hna ↦ Or.inr (((hcov y).resolve_left (hxa ▸ hne.symm)).resolve_left
      (hxa ▸ hna))) ?_ ?_ ?_ ?_
  · intro x hcx
    refine ⟨Or.inr ⟨c, hcx.symm, rfl⟩, ?_⟩
    by_cases hxa : x = a
    · subst x; exact ⟨Or.inr ⟨b, hab, hbc.symm⟩, Or.inr ⟨d, had, hdc, fun hcd ↦ hndc hcd.symm⟩⟩
    · have hxf : x ≠ f := fun h ↦ hncf (h ▸ hcx)
      exact ⟨Or.inr ⟨a, (((hcov x).resolve_left hxa).resolve_right hxf).symm, hac.symm⟩,
        Or.inl ⟨hxa, not_or.mpr ⟨G.ne_of_adj hcx.symm, hxf⟩⟩⟩
  · rintro x (hxc | hxf) <;> subst x
    · exact ⟨Or.inl rfl, Or.inr ⟨f, hfc.symm, hncf, Or.inr rfl⟩,
        Or.inr ⟨d, hdc.symm, fun hcd ↦ hndc hcd.symm, hda, not_or.mpr ⟨hdc, hdf⟩⟩⟩
    · exact ⟨Or.inr ⟨a, hfa, fun h ↦ hnaf h.symm, rfl⟩,
        Or.inr ⟨c, hfc, fun h ↦ hncf h.symm, Or.inl rfl⟩, Or.inl ⟨hfc, hncf⟩⟩
  · intro x hxc hncx
    have hxa : x ≠ a := fun h ↦ hncx (h ▸ hac.symm)
    by_cases hxf : x = f
    · subst x; exact ⟨Or.inl (Or.inr rfl), Or.inr ⟨d, hfd, hdc, fun hcd ↦ hndc hcd.symm⟩⟩
    · exact ⟨Or.inr ⟨a, (((hcov x).resolve_left hxa).resolve_right hxf).symm, hac.symm⟩,
        Or.inl ⟨hxa, not_or.mpr ⟨hxc, hxf⟩⟩⟩
  · intro x hxa hnot_cf
    obtain ⟨hxc, hxf⟩ := not_or.mp hnot_cf
    by_cases hcx : G.Adj c x
    · exact ⟨Or.inl hcx, Or.inr ⟨d, fun h ↦ hndc (h ▸ hcx).symm,
        fun h ↦ ((hd_adj_iff x).mp h.symm).elim hxa hxf, hda, not_or.mpr ⟨hdc, hdf⟩⟩⟩
    · exact ⟨Or.inr ⟨c, hxc, fun h ↦ hcx h.symm, Or.inl rfl⟩, Or.inl ⟨hxc, hcx⟩⟩

/-! ### 5. Non-Bipartite Graphs with Leaves and Non-Bipartite Complement -/

private lemma support_dominates_outside_inter {V : Type*} {G : SimpleGraph V}
    {a b c f d : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hf : G.IsLeaf f) (hfd : G.Adj f d)
    (hnot62 : ¬ ∀ x : V, x ≠ a → x ≠ b →
      ∃ y : V, y ∉ insert a (G.neighborSet a) ∩ insert b (G.neighborSet b) ∧
        y ≠ x ∧ ¬ G.Adj x y) :
    ∀ y : V, y ∉ insert a (G.neighborSet a) ∩ insert b (G.neighborSet b) → y ≠ d → G.Adj d y := by
  classical
  push Not at hnot62; obtain ⟨x₀, _, _, hx₀_dom⟩ := hnot62
  have hf_not := fun h ↦ not_isLeaf_of_mem_inter_closedNeighbor hab hac hbc h hf
  intro y hy hyd
  by_cases hfx₀ : f = x₀
  · subst x₀
    exact if hyf : y = f then hyf ▸ hfd.symm else absurd (hf.eq_of_adj (hx₀_dom y hy hyf) hfd) hyd
  · have hx₀d : x₀ = d := hf.eq_of_adj (hx₀_dom f hf_not hfx₀).symm hfd
    exact hx₀d ▸ hx₀_dom y hy (hx₀d.symm ▸ hyd)

private lemma hasRoleAssignment_of_leaf_support_in_triangle {V : Type*} [Finite V]
    (G : SimpleGraph V) (hnuniv : ∀ x : V, ¬ G.IsUniversal x) {f d a' b' : V}
    (hf : G.IsLeaf f) (hfd : G.Adj f d)
    (ha'b' : G.Adj a' b') (ha'd : G.Adj a' d) (hb'd : G.Adj b' d) :
    HasRoleAssignment (complementaryPrism G) roleGraph3₄ := by
  classical
  by_cases h2a : 2 ≤ (G.leafNeighbors a' ∪ G.leafNeighbors d).ncard
  · exact hasRoleAssignment_of_triangle_pair_two_leaf_neighbors G ha'd ha'b' hb'd.symm h2a
  by_cases h2b : 2 ≤ (G.leafNeighbors b' ∪ G.leafNeighbors d).ncard
  · exact hasRoleAssignment_of_triangle_pair_two_leaf_neighbors G hb'd ha'b'.symm ha'd.symm h2b
  have hna' : ∀ z : V, G.Adj a' z → ¬ G.IsLeaf z := fun z ha'z hzl ↦
    G.ne_of_adj ha'd (hf.eq_of_adj ((eq_of_mem_union_leafNeighbors_of_not_two_le h2a
      (Or.inl ⟨ha'z, hzl⟩) (Or.inr ⟨hfd.symm, hf⟩)) ▸ ha'z.symm) hfd)
  have hnb' : ∀ z : V, G.Adj b' z → ¬ G.IsLeaf z := fun z hb'z hzl ↦
    G.ne_of_adj hb'd (hf.eq_of_adj ((eq_of_mem_union_leafNeighbors_of_not_two_le h2b
      (Or.inl ⟨hb'z, hzl⟩) (Or.inr ⟨hfd.symm, hf⟩)) ▸ hb'z.symm) hfd)
  let Nab' : Set V := insert a' (G.neighborSet a') ∩ insert b' (G.neighborSet b')
  by_cases h62 : ∀ x : V, x ≠ a' → x ≠ b' → ∃ y : V, y ∉ Nab' ∧ y ≠ x ∧ ¬ G.Adj x y
  · exact hasRoleAssignment_of_triangle_no_leaf_neighbors G ha'b' ha'd hb'd hna' hnb' h62
  have hd_dom : ∀ y : V, y ∉ Nab' → G.Adj d y := fun y hy ↦
    support_dominates_outside_inter ha'b' ha'd hb'd hf hfd h62 y hy
      (fun h ↦ hy (h ▸ ⟨Or.inr ha'd, Or.inr hb'd⟩))
  have hf_uniq : G.leafSet = {f} := Set.Subset.antisymm
    (fun z hzl ↦ eq_of_mem_union_leafNeighbors_of_not_two_le h2a
      (Or.inr ⟨hd_dom z fun h ↦ not_isLeaf_of_mem_inter_closedNeighbor ha'b' ha'd hb'd h hzl,
        hzl⟩) (Or.inr ⟨hfd.symm, hf⟩)) (Set.singleton_subset_iff.mpr hf)
  have hfn : G.neighborSet f = {d} :=
    Set.ext fun y ↦ ⟨fun hfy ↦ hf.eq_of_adj hfy hfd, fun hy ↦ hy ▸ hfd⟩
  by_cases hu_a' : ∃ u : V, u ≠ a' ∧ ¬ G.Adj a' u ∧ u ≠ f
  · exact hasRoleAssignment_of_unique_leaf_triangle_case1 G hf_uniq ha'b' ha'd hb'd hfn hu_a'
      hd_dom
  by_cases hu_b' : ∃ u : V, u ≠ b' ∧ ¬ G.Adj b' u ∧ u ≠ f
  · exact hasRoleAssignment_of_unique_leaf_triangle_case1 G hf_uniq ha'b'.symm hb'd ha'd hfn
      hu_b' fun y hy ↦ hd_dom y fun hy' ↦ hy ⟨hy'.2, hy'.1⟩
  push Not at hu_a' hu_b'
  refine hasRoleAssignment_of_unique_leaf_triangle_case2 G hf_uniq ha'b' ha'd hb'd (fun x ↦ ?_)
    hfn (hnuniv d)
  exact if hxf : x = f then Or.inl hxf else Or.inr
    ⟨if hxa' : x = a' then Or.inl hxa' else Or.inr (by_contra fun h ↦ hxf (hu_a' x hxa' h)),
     if hxb' : x = b' then Or.inl hxb' else Or.inr (by_contra fun h ↦ hxf (hu_b' x hxb' h))⟩

/-- Every finite non-bipartite graph `G` with at least one leaf whose complement `Gᶜ` is also
non-bipartite admits a 3-role assignment on its complementary prism `complementaryPrism G`. -/
theorem hasKRoleAssignment_three_of_not_isBipartite_with_leaf {V : Type*} [Finite V]
    (G : SimpleGraph V) (hnb : ¬ G.IsBipartite) (hcnb : ¬ Gᶜ.IsBipartite)
    (hleaf : ∃ f : V, G.IsLeaf f) :
    HasKRoleAssignment (complementaryPrism G) 3 := by
  classical
  by_cases hcf : G.CliqueFree 3
  · exact hasKRoleAssignment_three_of_not_isBipartite_cliqueFree G hnb hcf
  by_cases hccf : Gᶜ.CliqueFree 3
  · exact (hasKRoleAssignment_compl_prism_iff G 3).mp
      (hasKRoleAssignment_three_of_not_isBipartite_cliqueFree Gᶜ hcnb hccf)
  obtain ⟨s₁, hs₁⟩ := not_forall.mp hcf
  obtain ⟨a₀, b₀, c₀, hab₀, hac₀, hbc₀, -⟩ := G.is3Clique_iff.mp (not_not.mp hs₁)
  obtain ⟨s₂, hs₂⟩ := not_forall.mp hccf
  obtain ⟨p₀, q₀, r₀, hpq₀, hpr₀, hqr₀, -⟩ := Gᶜ.is3Clique_iff.mp (not_not.mp hs₂)
  by_cases hiso : ∃ d' : V, G.IsIsolated d'
  · exact ⟨roleGraph3₄, hasRoleAssignment_of_isolated_and_triangle G hiso
      (not_isolated_and_clique_of_compl_triangle hpq₀ hpr₀ hqr₀) hcf⟩
  by_cases huniv : ∃ d' : V, G.IsUniversal d'
  · obtain ⟨d', hd'⟩ := huniv
    exact ⟨roleGraph3₄, (hasRoleAssignment_compl_prism_iff G roleGraph3₄).mp
      (hasRoleAssignment_of_isolated_and_triangle Gᶜ
        ⟨d', isIsolated_compl_iff_isUniversal.mpr hd'⟩
        (not_isolated_and_clique_of_compl_triangle
          ⟨G.ne_of_adj hab₀, fun h ↦ h.2 hab₀⟩ ⟨G.ne_of_adj hac₀, fun h ↦ h.2 hac₀⟩
          ⟨G.ne_of_adj hbc₀, fun h ↦ h.2 hbc₀⟩) hccf)⟩
  push Not at huniv
  rcases triangle_no_leaf_neighbors_or_roleGraph3₄ G hab₀ hac₀ hbc₀ with
    hdone | ⟨a, b, c, hab, hac, hbc, hna, hnb_leaf⟩
  · exact ⟨roleGraph3₄, hdone⟩
  let Nab : Set V := insert a (G.neighborSet a) ∩ insert b (G.neighborSet b)
  by_cases h62 : ∀ x : V, x ≠ a → x ≠ b → ∃ y : V, y ∉ Nab ∧ y ≠ x ∧ ¬ G.Adj x y
  · exact ⟨roleGraph3₄,
      hasRoleAssignment_of_triangle_no_leaf_neighbors G hab hac hbc hna hnb_leaf h62⟩
  obtain ⟨f, hf⟩ := hleaf
  have ⟨d, hfd, _⟩ := hf
  have hfn : G.neighborSet f = {d} :=
    Set.ext fun y ↦ ⟨fun hfy ↦ hf.eq_of_adj hfy hfd, fun hy ↦ hy ▸ hfd⟩
  have hd_dom := support_dominates_outside_inter hab hac hbc hf hfd h62
  by_cases hd_tri : ∃ u v : V, G.Adj u v ∧ G.Adj u d ∧ G.Adj v d
  · obtain ⟨u, v, huv, hud, hvd⟩ := hd_tri
    exact ⟨roleGraph3₄, hasRoleAssignment_of_leaf_support_in_triangle G huniv hf hfd huv hud hvd⟩
  have hd_indep : G.IsIndepSet (G.neighborSet d) :=
    fun u hu v hv _ huv ↦ hd_tri ⟨u, v, huv, hu.symm, hv.symm⟩
  by_cases hex_nonleaf : ∃ u ∈ G.neighborSet d, ¬ G.IsLeaf u
  · obtain ⟨u, hu_d, hu_nl⟩ := hex_nonleaf
    by_cases hw : ∃ w : V, w ≠ u ∧ ¬ G.Adj u w ∧ w ≠ f
    · exact ⟨roleGraph3₄,
        hasRoleAssignment_of_leaf_independent_neighborhood G hf hfd hd_indep hu_d hu_nl hw⟩
    push Not at hw
    have hu_cov : ∀ x : V, x = u ∨ G.Adj u x ∨ x = f := fun x ↦
      if hxu : x = u then Or.inl hxu
      else if hux : G.Adj u x then Or.inr (Or.inl hux) else Or.inr (Or.inr (hw x hxu hux))
    have hdn : G.neighborSet d = {u, f} := Set.ext fun z ↦
      ⟨fun hdz ↦ (hu_cov z).elim Or.inl fun h ↦
        h.elim (fun huz ↦ absurd huz (hd_indep hu_d hdz (G.ne_of_adj huz))) Or.inr,
        fun h ↦ h.elim (· ▸ hu_d) (· ▸ hfd.symm)⟩
    have ha_nf : a ≠ f := fun h ↦ not_isLeaf_of_adj_two hab hac (G.ne_of_adj hbc) (h ▸ hf)
    have hb_nf : b ≠ f := fun h ↦ not_isLeaf_of_adj_two hab.symm hbc (G.ne_of_adj hac) (h ▸ hf)
    have hex_tri_u : ∃ b' c' : V, G.Adj u b' ∧ G.Adj u c' ∧ G.Adj b' c' :=
      if hua : u = a then ⟨b, c, hua ▸ hab, hua ▸ hac, hbc⟩
      else if hub : u = b then ⟨a, c, hub ▸ hab.symm, hub ▸ hbc, hac⟩
      else ⟨a, b, ((hu_cov a).resolve_left (Ne.symm hua)).resolve_right ha_nf,
        ((hu_cov b).resolve_left (Ne.symm hub)).resolve_right hb_nf, hab⟩
    obtain ⟨b', c', hub', huc', hb'c'⟩ := hex_tri_u
    exact ⟨roleGraph3₄,
      hasRoleAssignment_of_leaf_degree_two_support G hub' huc' hb'c' hf hfn hdn hu_cov⟩
  · push Not at hex_nonleaf
    let K : Set V := Nab; let L : Set V := G.neighborSet d
    have hK_nl : ∀ z ∈ K, ¬ G.IsLeaf z :=
      fun _ hz ↦ not_isLeaf_of_mem_inter_closedNeighbor hab hac hbc hz
    have hno_d : ∀ z ∈ K, ¬ G.Adj d z := fun z hz hdz ↦ hK_nl z hz (hex_nonleaf z hdz)
    have hdK : d ∉ K := fun hd_in ↦ by
      rcases (mem_inter_closedNeighbor_iff_of_adj hab).mp hd_in with hda | hdb | ⟨had, _⟩
      · exact hna f (hda ▸ hfd.symm) hf
      · exact hnb_leaf f (hdb ▸ hfd.symm) hf
      · exact hno_d a ⟨Or.inl rfl, Or.inr hab.symm⟩ had.symm
    have hKL : Disjoint K L := Set.disjoint_left.mpr fun z hzK hzL ↦ hno_d z hzK hzL
    have hcov_KL : ∀ x : V, x ∈ K ∨ x = d ∨ x ∈ L := fun x ↦
      if hxK : x ∈ K then Or.inl hxK
      else if hxd : x = d then Or.inr (Or.inl hxd) else Or.inr (Or.inr (hd_dom x hxK hxd))
    have hstar : ∀ x ∈ L, ∀ y : V, G.Adj x y ↔ y = d := fun x hxL y ↦
      ⟨fun hxy ↦ (hex_nonleaf x hxL).eq_of_adj hxy hxL.symm, fun hy ↦ hy ▸ hxL.symm⟩
    by_cases hK_clique : G.IsClique K
    · exact ⟨roleGraph3₂, hasRoleAssignment_clique_union_star G (K := K) (L := L) (u₀ := d)
        ⟨a, Or.inl rfl, Or.inr hab.symm⟩ ⟨f, hfd.symm⟩ hK_clique hdK hKL hcov_KL hstar hno_d⟩
    · simp only [IsClique, Set.Pairwise, not_forall] at hK_clique
      obtain ⟨u, huK, v, hvK, huv_ne, hnuv⟩ := hK_clique
      obtain ⟨hau, hbu⟩ := adj_of_mem_inter_of_not_adj hab huK hvK huv_ne hnuv
      have hnu_leaf : ∀ z : V, G.Adj u z → ¬ G.IsLeaf z := fun z huz ↦
        (hcov_KL z).elim (hK_nl z) fun h ↦ h.elim (fun hzd ↦ absurd (hzd ▸ huz.symm) (hno_d u huK))
          fun hzL ↦ absurd ((hstar z hzL u).mp huz.symm) fun hud ↦ hdK (hud ▸ huK)
      refine ⟨roleGraph3₄, hasRoleAssignment_of_triangle_no_leaf_neighbors G hau hab hbu.symm
        hna hnu_leaf fun x _ _ ↦ ?_⟩
      rcases hcov_KL x with hxK | hxdL
      · exact ⟨d, fun hd_au ↦ hno_d a ⟨Or.inl rfl, Or.inr hab.symm⟩
          (hd_au.1.resolve_left fun h ↦ hdK (h ▸ ⟨Or.inl rfl, Or.inr hab.symm⟩)).symm,
          fun h ↦ hdK (h ▸ hxK), fun hxd ↦ hno_d x hxK hxd.symm⟩
      · exact ⟨v, fun hv_au ↦ hnuv (hv_au.2.resolve_left huv_ne.symm),
          hxdL.elim (fun h hdv ↦ hdK ((hdv ▸ h) ▸ hvK))
            fun hxL hxv ↦ Set.disjoint_left.mp hKL hvK (hxv ▸ hxL),
          hxdL.elim (fun h ↦ h ▸ hno_d v hvK)
            fun hxL ↦ (hstar x hxL v).not.mpr fun hvd ↦ hdK (hvd ▸ hvK)⟩

end Papers.arxiv_2402_06068
