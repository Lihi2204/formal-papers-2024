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
public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.KarpReduction.Basic

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Decision Complexity for 3-Role Assignments on Complementary Prisms

Formalizes the first-order forbidden-graph characterization predicate `isForbiddenPrismGraph`
capturing Conditions 1–5 of the structural characterization theorem and proves deterministic
polynomial-time decidability (`Computability.InP`) of both the forbidden graph class and the
3-role assignable complementary-prism graph class over the canonical adjacency-matrix encoding
`SimpleGraph.encodeFinGraph` under standard Lean axioms.

## Main declarations

* `centersGe2`, `k2Verts`, `isForbiddenPrismGraph`: explicit first-order characterization of
  finite simple graphs satisfying Conditions 1–5 of the complementary-prism obstruction list,
  together with structural and isomorphism-invariance lemmas (`isBipartite_of_adj_four_iff`,
  `isForbiddenPrismGraph_iff_of_iso`, `not_hasKRoleAssignment_three_prism_of_card_lt_two`).
* `isForbiddenPrismGraphBool`, `isForbiddenPrismGraphBool_eq_true_iff`: explicit Boolean
  decision procedure on `SimpleGraph.FinGraph` via vertex degrees and neighborhood checks.
* `complFinGraph`, `computableInPolyTime_complFinGraph`: $O(n^2)$ adjacency-matrix complement
  computation in `Computability.ComputableInPolyTime`.
* `inP_forbiddenPrismFinGraphLanguage`, `inP_threeRolePrismClassFinGraphLanguage`,
  `inP_cardGeTwo_threeRolePrismClassFinGraphLanguage`: polynomial-time membership in
  `Computability.InP` under `SimpleGraph.encodeFinGraph`.
* `k2FinGraph`, `c5FinGraph`: concrete non-vacuity witnesses separating the forbidden and
  3-role assignable classes (`not_hasKRoleAssignment_three_prism_k2FinGraph`,
  `hasKRoleAssignment_three_prism_c5FinGraph`).

## Source correspondence

Corresponds to `prisma_polinimial-dmtcs.tex` (`arXiv:2402.06068v1`,
Section 7, Conditions 1–5 of Theorem 7.1, and Theorem 7.2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_06068

open SimpleGraph Computability

/-! ### 1. First-Order Forbidden-Prism Graph Predicate and Structural Properties -/

section ForbiddenPredicate

/-- Number of vertices of degree at least `2` in a finite simple graph `G`, counting centers of
stars $K_{1,m}$ ($m \ge 2$) when every component of `G` is a star. -/
@[expose] noncomputable def centersGe2 {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  let _ := Classical.decRel G.Adj
  Finset.univ.filter (fun u : V ↦ 2 ≤ G.degree u) |>.card

theorem centersGe2_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    centersGe2 G =
      (let _ := Classical.decRel G.Adj
       (Finset.univ.filter (fun u : V ↦ 2 ≤ G.degree u)).card) := rfl

/-- Number of degree-`1` vertices adjacent to another degree-`1` vertex in `G`, equal to twice
the number of $K_2$ connected components of `G`. -/
@[expose] noncomputable def k2Verts {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  let _ := Classical.decRel G.Adj
  Finset.univ.filter (fun u : V ↦ G.degree u = 1 ∧ ∃ v : V, G.Adj u v ∧ G.degree v = 1) |>.card

theorem k2Verts_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    k2Verts G =
      (let _ := Classical.decRel G.Adj
       (Finset.univ.filter
         (fun u : V ↦ G.degree u = 1 ∧ ∃ v : V, G.Adj u v ∧ G.degree v = 1)).card) := rfl

/-- Explicit first-order predicate capturing Conditions 1–5 of the forbidden graph list for
3-role assignments on complementary prisms:
1. Complete graphs $K_n$ with $n \ge 2$;
2. Bipartite graphs with isolated vertices whose non-trivial connected components are complete
   bipartite graphs $K_{a,b}$ ($a, b \ge 1$), excluding $K_1 \cup K_{1,m}$ ($m \ge 1$);
3. Disjoint unions $K_2^t$ with $t \ge 4$;
4. Disjoint unions $\bigcup_{i=1}^t K_{1,m_i}$ with $t \ge 3$, $m_1 \ge 2$, and $m_i \ge 1$;
5. Disjoint unions $K_{1,m_1} \cup K_{1,m_2}$ with $m_1, m_2 \ge 2$. -/
@[expose] def isForbiddenPrismGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  let _ := Classical.decRel G.Adj
  2 ≤ Fintype.card V ∧
    ((∀ u v : V, u ≠ v → G.Adj u v) ∨
      (G.IsBipartite ∧
        (∀ u v x y : V, G.Adj u v → G.Adj x v → (G.Adj x y ↔ G.Adj u y)) ∧
        (∃ u : V, G.degree u = 0) ∧
        ¬ (3 ≤ Fintype.card V ∧ ∃ u : V, 1 ≤ G.degree u ∧ G.degree u + 2 = Fintype.card V)) ∨
      ((∀ u : V, 1 ≤ G.degree u) ∧
        (∀ u v : V, G.Adj u v → G.degree u = 1 ∨ G.degree v = 1) ∧
        ((8 ≤ Fintype.card V ∧ centersGe2 G = 0) ∨
          (6 ≤ 2 * centersGe2 G + k2Verts G ∧ 1 ≤ centersGe2 G) ∨
          (centersGe2 G = 2 ∧ k2Verts G = 0))))

theorem isForbiddenPrismGraph_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    isForbiddenPrismGraph G =
      (let _ := Classical.decRel G.Adj
       2 ≤ Fintype.card V ∧
        ((∀ u v : V, u ≠ v → G.Adj u v) ∨
          (G.IsBipartite ∧
            (∀ u v x y : V, G.Adj u v → G.Adj x v → (G.Adj x y ↔ G.Adj u y)) ∧
            (∃ u : V, G.degree u = 0) ∧
            ¬ (3 ≤ Fintype.card V ∧
              ∃ u : V, 1 ≤ G.degree u ∧ G.degree u + 2 = Fintype.card V)) ∨
          ((∀ u : V, 1 ≤ G.degree u) ∧
            (∀ u v : V, G.Adj u v → G.degree u = 1 ∨ G.degree v = 1) ∧
            ((8 ≤ Fintype.card V ∧ centersGe2 G = 0) ∨
              (6 ≤ 2 * centersGe2 G + k2Verts G ∧ 1 ≤ centersGe2 G) ∨
              (centersGe2 G = 2 ∧ k2Verts G = 0))))) := rfl

@[simp, grind =]
theorem isForbiddenPrismGraph_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    isForbiddenPrismGraph G ↔
      (let _ := Classical.decRel G.Adj
       2 ≤ Fintype.card V ∧
        ((∀ u v : V, u ≠ v → G.Adj u v) ∨
          (G.IsBipartite ∧
            (∀ u v x y : V, G.Adj u v → G.Adj x v → (G.Adj x y ↔ G.Adj u y)) ∧
            (∃ u : V, G.degree u = 0) ∧
            ¬ (3 ≤ Fintype.card V ∧
              ∃ u : V, 1 ≤ G.degree u ∧ G.degree u + 2 = Fintype.card V)) ∨
          ((∀ u : V, 1 ≤ G.degree u) ∧
            (∀ u v : V, G.Adj u v → G.degree u = 1 ∨ G.degree v = 1) ∧
            ((8 ≤ Fintype.card V ∧ centersGe2 G = 0) ∨
              (6 ≤ 2 * centersGe2 G + k2Verts G ∧ 1 ≤ centersGe2 G) ∨
              (centersGe2 G = 2 ∧ k2Verts G = 0))))) := Iff.rfl

/-- Every simple graph satisfying the twin-neighborhood implication
`∀ u v x y, G.Adj u v → G.Adj x v → (G.Adj x y ↔ G.Adj u y)` is automatically bipartite. -/
theorem isBipartite_of_adj_four_iff {V : Type*} (G : SimpleGraph V)
    (h : ∀ u v x y : V, G.Adj u v → G.Adj x v → (G.Adj x y ↔ G.Adj u y)) :
    G.IsBipartite := by
  classical
  have hwalk : ∀ {a b : V}, G.Walk a b → ∀ {v : V}, G.Adj b v →
      (∀ y : V, G.Adj a y ↔ G.Adj b y) ∨ (∀ y : V, G.Adj a y ↔ G.Adj v y) := by
    intro a b w; induction w with
    | nil => intro _ _; exact Or.inl fun _ ↦ Iff.rfl
    | @cons a z b haz _ ih =>
      intro v hbv; rcases ih hbv with hz | hz
      · exact Or.inr fun y ↦ (h a b v y ((hz a).mp haz.symm).symm hbv.symm).symm
      · exact Or.inl fun y ↦ (h a v b y ((hz a).mp haz.symm).symm hbv).symm
  let rep : G.ConnectedComponent → V := fun c ↦ c.exists_rep.choose
  let S : Set V := {u : V | ∀ y : V, G.Adj u y ↔ G.Adj (rep (G.connectedComponentMk u)) y}
  refine IsBipartiteWith.isBipartite (s := S) (t := Sᶜ) ⟨disjoint_compl_right, fun u v huv ↦ ?_⟩
  have hc : G.connectedComponentMk u = G.connectedComponentMk v :=
    ConnectedComponent.eq.mpr huv.reachable
  have hr : G.Reachable (rep (G.connectedComponentMk u)) u :=
    ConnectedComponent.eq.mp (G.connectedComponentMk u).exists_rep.choose_spec
  rcases hwalk hr.some huv with hru | hrv
  · refine Or.inl ⟨fun y ↦ (hru y).symm, fun hv ↦ ?_⟩
    have hv' : ∀ y : V, G.Adj v y ↔ G.Adj (rep (G.connectedComponentMk u)) y := by
      simpa [S, hc] using hv
    exact G.loopless.irrefl v ((hv' v).mpr ((hru v).mpr huv))
  · refine Or.inr ⟨fun hu ↦ G.loopless.irrefl u ((hu u).mpr ((hrv u).mpr huv.symm)), ?_⟩
    change ∀ y : V, G.Adj v y ↔ G.Adj (rep (G.connectedComponentMk v)) y
    rw [← hc]; exact fun y ↦ (hrv y).symm

private lemma degree_map_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u : V) :
    (let _ := Classical.decRel H.Adj; H.degree (e u)) =
      (let _ := Classical.decRel G.Adj; G.degree u) := by
  classical
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun x _ ↦ e x) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_).symm
  · exact fun x hx ↦ (SimpleGraph.mem_neighborFinset H (e u) (e x)).mpr
      (e.map_adj_iff.mpr ((SimpleGraph.mem_neighborFinset G u x).mp hx))
  · exact fun y hy ↦ ⟨e.symm y, (SimpleGraph.mem_neighborFinset G u (e.symm y)).mpr
      (e.map_adj_iff.mp (by simpa using (SimpleGraph.mem_neighborFinset H (e u) y).mp hy)),
      e.apply_symm_apply y⟩

/-- Graph isomorphism invariance of `centersGe2`. -/
theorem centersGe2_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    centersGe2 H = centersGe2 G := by
  classical
  rw [centersGe2_def, centersGe2_def]; dsimp only
  refine (Finset.card_bij (fun x _ ↦ e x) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_).symm
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hdeg := degree_map_iso e x; dsimp only at hdeg; omega
  · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply y⟩
    have hdeg := degree_map_iso e (e.symm y); dsimp only at hdeg
    rw [e.apply_symm_apply] at hdeg; omega

/-- Graph isomorphism invariance of `k2Verts`. -/
theorem k2Verts_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    k2Verts H = k2Verts G := by
  classical
  rw [k2Verts_def, k2Verts_def]; dsimp only
  refine (Finset.card_bij (fun x _ ↦ e x) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_).symm
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with ⟨hx1, v, huv, hv1⟩
    have hdx := degree_map_iso e x; have hdv := degree_map_iso e v; dsimp only at hdx hdv
    exact ⟨by omega, e v, e.map_adj_iff.mpr huv, by omega⟩
  · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨hy1, w, hyw, hw1⟩
    refine ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply y⟩
    have hdy := degree_map_iso e (e.symm y); have hdw := degree_map_iso e (e.symm w)
    dsimp only at hdy hdw; rw [e.apply_symm_apply] at hdy hdw
    exact ⟨by omega, e.symm w, e.symm.map_adj_iff.mpr hyw, by omega⟩

/-- Graph isomorphism invariance of `isForbiddenPrismGraph`. -/
theorem isForbiddenPrismGraph_iff_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    isForbiddenPrismGraph G ↔ isForbiddenPrismGraph H := by
  let _ := Classical.decRel G.Adj; let _ := Classical.decRel H.Adj
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have hdeg_symm : ∀ w : W, H.degree w = G.degree (e.symm w) := fun w ↦ by
    have hd := degree_map_iso e (e.symm w); dsimp only at hd; rwa [e.apply_symm_apply] at hd
  have hdeg_apply : ∀ u : V, H.degree (e u) = G.degree u := fun u ↦ degree_map_iso e u
  have hcomp : (∀ u v : V, u ≠ v → G.Adj u v) ↔ (∀ u v : W, u ≠ v → H.Adj u v) :=
    ⟨fun h u v huv ↦ e.symm.map_adj_iff.mp (h _ _ (e.symm.injective.ne huv)),
      fun h u v huv ↦ e.map_adj_iff.mp (h _ _ (e.injective.ne huv))⟩
  have hbip : G.IsBipartite ↔ H.IsBipartite :=
    ⟨fun ⟨c⟩ ↦ ⟨c.comp ⟨e.symm, fun h ↦ e.symm.map_adj_iff.mpr h⟩⟩,
      fun ⟨c⟩ ↦ ⟨c.comp ⟨e, fun h ↦ e.map_adj_iff.mpr h⟩⟩⟩
  have htwin : (∀ u v x y : V, G.Adj u v → G.Adj x v → (G.Adj x y ↔ G.Adj u y)) ↔
      (∀ u v x y : W, H.Adj u v → H.Adj x v → (H.Adj x y ↔ H.Adj u y)) :=
    ⟨fun h u v x y huv hxv ↦ by
      simpa [e.symm.map_adj_iff] using h (e.symm u) (e.symm v) (e.symm x) (e.symm y)
        (e.symm.map_adj_iff.mpr huv) (e.symm.map_adj_iff.mpr hxv),
      fun h u v x y huv hxv ↦ by
      simpa [e.map_adj_iff] using h (e u) (e v) (e x) (e y)
        (e.map_adj_iff.mpr huv) (e.map_adj_iff.mpr hxv)⟩
  have hiso0 : (∃ u : V, G.degree u = 0) ↔ (∃ u : W, H.degree u = 0) :=
    ⟨fun ⟨u, hu⟩ ↦ ⟨e u, by rw [hdeg_apply]; exact hu⟩,
      fun ⟨w, hw⟩ ↦ ⟨e.symm w, by rw [← hdeg_symm]; exact hw⟩⟩
  have hexcl : (∃ u : V, 1 ≤ G.degree u ∧ G.degree u + 2 = Fintype.card V) ↔
      (∃ u : W, 1 ≤ H.degree u ∧ H.degree u + 2 = Fintype.card W) :=
    ⟨fun ⟨u, h1, h2⟩ ↦ ⟨e u, by rw [hdeg_apply]; exact h1, by rw [hdeg_apply, ← hcard]; exact h2⟩,
      fun ⟨w, h1, h2⟩ ↦ ⟨e.symm w, by rw [← hdeg_symm]; exact h1,
        by rw [← hdeg_symm, hcard]; exact h2⟩⟩
  have hnoiso : (∀ u : V, 1 ≤ G.degree u) ↔ (∀ u : W, 1 ≤ H.degree u) :=
    ⟨fun h w ↦ by rw [hdeg_symm]; exact h _, fun h u ↦ by rw [← hdeg_apply]; exact h _⟩
  have hstar : (∀ u v : V, G.Adj u v → G.degree u = 1 ∨ G.degree v = 1) ↔
      (∀ u v : W, H.Adj u v → H.degree u = 1 ∨ H.degree v = 1) :=
    ⟨fun h u v huv ↦ by
      rw [hdeg_symm u, hdeg_symm v]; exact h _ _ (e.symm.map_adj_iff.mpr huv),
      fun h u v huv ↦ by
      rw [← hdeg_apply u, ← hdeg_apply v]; exact h _ _ (e.map_adj_iff.mpr huv)⟩
  rw [isForbiddenPrismGraph_iff, isForbiddenPrismGraph_iff]; dsimp only
  rw [hexcl, hcard, hcomp, hbip, htwin, hiso0, hnoiso, hstar,
    centersGe2_of_iso e, k2Verts_of_iso e]

/-- If `Fintype.card V < 2`, then `complementaryPrism G` has at most `2` vertices and therefore
cannot admit a surjective 3-role assignment. -/
theorem not_hasKRoleAssignment_three_prism_of_card_lt_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h : Fintype.card V < 2) :
    ¬ HasKRoleAssignment (complementaryPrism G) 3 := by
  rintro ⟨_, p, hp⟩
  have hle : Fintype.card (Fin 3) ≤ Fintype.card (V ⊕ V) := Fintype.card_le_of_surjective p hp.1
  simp only [Fintype.card_fin, Fintype.card_sum] at hle; omega

end ForbiddenPredicate

/-! ### 2. Explicit Boolean Decision Procedure on `SimpleGraph.FinGraph` -/

section BoolDecider

private lemma count_range_eq_card_filter (m : ℕ) (P : ℕ → Bool) :
    ((List.range m).filter P).length =
      ((Finset.univ : Finset (Fin m)).filter fun i ↦ P i.1 = true).card := by
  classical
  have hfr : ((List.finRange m).filter fun i ↦ P i.1).length =
      ((Finset.univ : Finset (Fin m)).filter fun i ↦ P i.1 = true).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]; congr 1; ext i; simp
  have hmap : (List.finRange m).map Fin.val = List.range m :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfr, ← hmap, List.filter_map, List.length_map]; rfl

private lemma encodeFinGraph_getD_eq (I : SimpleGraph.FinGraph) (u v : Fin I.1) :
    (SimpleGraph.encodeFinGraph I).getD (u.1 * I.1 + v.1) false =
      (let _ := Classical.decRel I.2.Adj; decide (I.2.Adj u v)) := by
  classical
  rw [SimpleGraph.encodeFinGraph_def]
  let f : Fin I.1 → List Bool := fun a ↦
    (List.finRange I.1).map fun b ↦ (let _ := Classical.decRel I.2.Adj; decide (I.2.Adj a b))
  have hrow : ∀ (xs : List (Fin I.1)) (idx : ℕ) (hidx : idx < xs.length),
      (xs.flatMap f).getD (idx * I.1 + v.1) false =
        (let _ := Classical.decRel I.2.Adj; decide (I.2.Adj (xs[idx]'hidx) v)) := by
    intro xs; induction xs with
    | nil => intro _ h; cases h
    | cons a tl ih =>
      intro idx hidx; have hlenf : (f a).length = I.1 := by simp [f]
      cases idx with
      | zero =>
        simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlenf]; exact v.2),
          ← List.getD_eq_getElem?_getD, List.getD_eq_getElem _ _ (by rw [hlenf]; exact v.2)]
        simp [f]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by rw [hlenf, Nat.succ_mul]; omega)]
        simp only [hlenf, show (k + 1) * I.1 + v.1 - I.1 = k * I.1 + v.1 by
          rw [Nat.succ_mul]; omega, ← List.getD_eq_getElem?_getD]
        exact ih k (by simpa using hidx)
  simpa [f] using hrow (List.finRange I.1) u.1 (by simp)

/-- Bounds-checked adjacency-matrix bit lookup at `(u, v)` on `SimpleGraph.encodeFinGraph I`. -/
noncomputable def adjBit (I : SimpleGraph.FinGraph) (u v : ℕ) : Bool :=
  if decide (u < I.1) && decide (v < I.1) then
    (SimpleGraph.encodeFinGraph I).getD (u * I.1 + v) false
  else false

private lemma adjBit_eq_decide_of_lt (I : SimpleGraph.FinGraph) {u v : ℕ}
    (hu : u < I.1) (hv : v < I.1) :
    adjBit I u v = (let _ := Classical.decRel I.2.Adj; decide (I.2.Adj ⟨u, hu⟩ ⟨v, hv⟩)) := by
  have hcond : (decide (u < I.1) && decide (v < I.1)) = true := by simp [hu, hv]
  rw [adjBit, ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
  exact encodeFinGraph_getD_eq I ⟨u, hu⟩ ⟨v, hv⟩

private lemma adjBit_eq_decide (I : SimpleGraph.FinGraph) (u v : Fin I.1) :
    adjBit I u.1 v.1 = (let _ := Classical.decRel I.2.Adj; decide (I.2.Adj u v)) :=
  adjBit_eq_decide_of_lt I u.2 v.2

/-- Vertex degree computed by counting neighbors in `List.range I.1`. -/
noncomputable def degNat (I : SimpleGraph.FinGraph) (u : ℕ) : ℕ :=
  ((List.range I.1).filter fun v ↦ adjBit I u v).length

private lemma degNat_eq_degree (I : SimpleGraph.FinGraph) (u : Fin I.1) :
    degNat I u.1 = (let _ := Classical.decRel I.2.Adj; I.2.degree u) := by
  classical
  rw [degNat, count_range_eq_card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext v; rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter, adjBit_eq_decide I u v]
  simp

private lemma degNat_eq_degree_of_lt (I : SimpleGraph.FinGraph) {u : ℕ} (hu : u < I.1) :
    degNat I u = (let _ := Classical.decRel I.2.Adj; I.2.degree ⟨u, hu⟩) :=
  degNat_eq_degree I ⟨u, hu⟩

/-- Boolean check for Condition 1: every pair of distinct vertices is adjacent ($K_n$). -/
noncomputable def cond1Bool (I : SimpleGraph.FinGraph) : Bool :=
  (List.range I.1).all fun u ↦ (List.range I.1).all fun v ↦ decide (u = v) || adjBit I u v

/-- Boolean check for twin neighborhoods `G.Adj u v → G.Adj x v → (G.Adj x y ↔ G.Adj u y)`. -/
noncomputable def twinAdjBool (I : SimpleGraph.FinGraph) : Bool :=
  (List.range I.1).all fun u ↦ (List.range I.1).all fun v ↦
    (List.range I.1).all fun x ↦ (List.range I.1).all fun y ↦
      !(adjBit I u v && adjBit I x v) || (adjBit I x y == adjBit I u y)

/-- Boolean check for Condition 2: disjoint union of complete bipartite graphs with at least one
isolated vertex, excluding $K_1 \cup K_{1,m}$ ($m \ge 1$). -/
noncomputable def cond2Bool (I : SimpleGraph.FinGraph) : Bool :=
  twinAdjBool I &&
    ((List.range I.1).any fun u ↦ decide (degNat I u = 0)) &&
    !(decide (3 ≤ I.1) &&
      (List.range I.1).any fun u ↦ decide (1 ≤ degNat I u) && decide (degNat I u + 2 = I.1))

/-- Count of vertices of degree at least `2` on `I : SimpleGraph.FinGraph`. -/
noncomputable def centersGe2Nat (I : SimpleGraph.FinGraph) : ℕ :=
  ((List.range I.1).filter fun u ↦ decide (2 ≤ degNat I u)).length

/-- Count of degree-`1` vertices adjacent to a degree-`1` vertex on `I : SimpleGraph.FinGraph`. -/
noncomputable def k2VertsNat (I : SimpleGraph.FinGraph) : ℕ :=
  ((List.range I.1).filter fun u ↦
    decide (degNat I u = 1) &&
      (List.range I.1).any fun v ↦ adjBit I u v && decide (degNat I v = 1)).length

private lemma centersGe2Nat_eq (I : SimpleGraph.FinGraph) :
    centersGe2Nat I = centersGe2 I.2 := by
  classical
  rw [centersGe2Nat, count_range_eq_card_filter, centersGe2_def]; dsimp only
  congr 1; ext u; simp [degNat_eq_degree]

private lemma k2VertsNat_eq (I : SimpleGraph.FinGraph) :
    k2VertsNat I = k2Verts I.2 := by
  classical
  rw [k2VertsNat, count_range_eq_card_filter, k2Verts_def]; dsimp only; congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.mem_range, degNat_eq_degree]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨v, hv, hadj, hdeg⟩
    rw [adjBit_eq_decide_of_lt I u.2 hv] at hadj; rw [degNat_eq_degree_of_lt I hv] at hdeg
    exact ⟨⟨v, hv⟩, by simpa using hadj, hdeg⟩
  · rintro ⟨v, hadj, hdeg⟩
    exact ⟨v.1, v.2, by rw [adjBit_eq_decide_of_lt I u.2 v.2]; simpa using hadj,
      by rw [degNat_eq_degree_of_lt I v.2]; exact hdeg⟩

/-- Boolean check for Conditions 3–5: disjoint union of stars $K_{1,m}$ ($m \ge 1$) matching
$K_2^t$ ($t \ge 4$), $\bigcup_{i=1}^t K_{1,m_i}$ ($t \ge 3, m_1 \ge 2$), or
$K_{1,m_1} \cup K_{1,m_2}$ ($m_1, m_2 \ge 2$). -/
noncomputable def cond345Bool (I : SimpleGraph.FinGraph) : Bool :=
  ((List.range I.1).all fun u ↦ decide (1 ≤ degNat I u)) &&
    ((List.range I.1).all fun u ↦ (List.range I.1).all fun v ↦
      !(adjBit I u v) || (decide (degNat I u = 1) || decide (degNat I v = 1))) &&
    ((decide (8 ≤ I.1) && decide (centersGe2Nat I = 0)) ||
      (decide (6 ≤ 2 * centersGe2Nat I + k2VertsNat I) && decide (1 ≤ centersGe2Nat I)) ||
      (decide (centersGe2Nat I = 2) && decide (k2VertsNat I = 0)))

/-- Polynomial-time Boolean decision procedure testing `isForbiddenPrismGraph I.2` on a finite
simple graph `I : SimpleGraph.FinGraph`. -/
noncomputable def isForbiddenPrismGraphBool (I : SimpleGraph.FinGraph) : Bool :=
  decide (2 ≤ I.1) && (cond1Bool I || cond2Bool I || cond345Bool I)

private lemma cond1Bool_eq_true_iff (I : SimpleGraph.FinGraph) :
    cond1Bool I = true ↔ ∀ u v : Fin I.1, u ≠ v → I.2.Adj u v := by
  simp only [cond1Bool, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨fun h u v huv ↦ ?_, fun h u hu v hv ↦ ?_⟩
  · rcases h u.1 u.2 v.1 v.2 with heq | hadj
    · exact absurd (Fin.ext heq) huv
    · rw [adjBit_eq_decide_of_lt I u.2 v.2] at hadj; simpa using hadj
  · by_cases huv : u = v
    · exact Or.inl huv
    · refine Or.inr ?_; rw [adjBit_eq_decide_of_lt I hu hv]
      simpa using h ⟨u, hu⟩ ⟨v, hv⟩ (fun h' ↦ huv (congrArg Fin.val h'))

private lemma twinAdjBool_eq_true_iff (I : SimpleGraph.FinGraph) :
    twinAdjBool I = true ↔
      ∀ u v x y : Fin I.1, I.2.Adj u v → I.2.Adj x v → (I.2.Adj x y ↔ I.2.Adj u y) := by
  simp only [twinAdjBool, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_iff_eq]
  refine ⟨fun h u v x y huv hxv ↦ ?_, fun h u hu v hv x hx y hy ↦ ?_⟩
  · rcases h u.1 u.2 v.1 v.2 x.1 x.2 y.1 y.2 with (hnuv | hnxv) | heq
    · rw [adjBit_eq_decide_of_lt I u.2 v.2] at hnuv; simp [huv] at hnuv
    · rw [adjBit_eq_decide_of_lt I x.2 v.2] at hnxv; simp [hxv] at hnxv
    · rw [adjBit_eq_decide_of_lt I x.2 y.2, adjBit_eq_decide_of_lt I u.2 y.2] at heq
      simpa using heq
  · rw [adjBit_eq_decide_of_lt I hu hv, adjBit_eq_decide_of_lt I hx hv,
      adjBit_eq_decide_of_lt I hx hy, adjBit_eq_decide_of_lt I hu hy]
    by_cases huv : I.2.Adj ⟨u, hu⟩ ⟨v, hv⟩
    · by_cases hxv : I.2.Adj ⟨x, hx⟩ ⟨v, hv⟩
      · exact Or.inr (by simpa using h ⟨u, hu⟩ ⟨v, hv⟩ ⟨x, hx⟩ ⟨y, hy⟩ huv hxv)
      · exact Or.inl (Or.inr (by simp [hxv]))
    · exact Or.inl (Or.inl (by simp [huv]))

private lemma cond2Bool_eq_true_iff (I : SimpleGraph.FinGraph) :
    cond2Bool I = true ↔
      (let _ := Classical.decRel I.2.Adj
       I.2.IsBipartite ∧
        (∀ u v x y : Fin I.1, I.2.Adj u v → I.2.Adj x v → (I.2.Adj x y ↔ I.2.Adj u y)) ∧
        (∃ u : Fin I.1, I.2.degree u = 0) ∧
        ¬ (3 ≤ Fintype.card (Fin I.1) ∧
          ∃ u : Fin I.1, 1 ≤ I.2.degree u ∧ I.2.degree u + 2 = Fintype.card (Fin I.1))) := by
  let _ := Classical.decRel I.2.Adj; dsimp only
  simp only [cond2Bool, Bool.and_assoc, Bool.and_eq_true, Bool.not_eq_true',
    twinAdjBool_eq_true_iff, List.any_eq_true, List.mem_range, decide_eq_true_eq, Fintype.card_fin]
  have hiso : (∃ x, x < I.1 ∧ degNat I x = 0) ↔ ∃ u : Fin I.1, I.2.degree u = 0 :=
    ⟨fun ⟨x, hx, h0⟩ ↦ ⟨⟨x, hx⟩, by rwa [degNat_eq_degree_of_lt I hx] at h0⟩,
      fun ⟨u, h0⟩ ↦ ⟨u.1, u.2, by rwa [degNat_eq_degree_of_lt I u.2]⟩⟩
  have hexcl :
      ((decide (3 ≤ I.1) &&
        (List.range I.1).any fun u ↦ decide (1 ≤ degNat I u) && decide (degNat I u + 2 = I.1)) =
        false) ↔
      ¬ (3 ≤ I.1 ∧ ∃ u : Fin I.1, 1 ≤ I.2.degree u ∧ I.2.degree u + 2 = I.1) := by
    rw [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
    refine not_congr (and_congr_right fun _ ↦ ⟨?_, ?_⟩)
    · rintro ⟨x, hx, h⟩; rw [List.mem_range] at hx
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, degNat_eq_degree_of_lt I hx] at h
      exact ⟨⟨x, hx⟩, h.1, h.2⟩
    · rintro ⟨u, h1, h2⟩
      exact ⟨u.1, List.mem_range.mpr u.2, by rw [degNat_eq_degree_of_lt I u.2]; simp [h1, h2]⟩
  rw [hiso, hexcl]
  exact ⟨fun ⟨htwin, hiso', hexcl'⟩ ↦ ⟨isBipartite_of_adj_four_iff I.2 htwin, htwin, hiso', hexcl'⟩,
    fun ⟨_, htwin, hiso', hexcl'⟩ ↦ ⟨htwin, hiso', hexcl'⟩⟩

private lemma cond345Bool_eq_true_iff (I : SimpleGraph.FinGraph) :
    cond345Bool I = true ↔
      (let _ := Classical.decRel I.2.Adj
       (∀ u : Fin I.1, 1 ≤ I.2.degree u) ∧
        (∀ u v : Fin I.1, I.2.Adj u v → I.2.degree u = 1 ∨ I.2.degree v = 1) ∧
        ((8 ≤ Fintype.card (Fin I.1) ∧ centersGe2 I.2 = 0) ∨
          (6 ≤ 2 * centersGe2 I.2 + k2Verts I.2 ∧ 1 ≤ centersGe2 I.2) ∨
          (centersGe2 I.2 = 2 ∧ k2Verts I.2 = 0))) := by
  let _ := Classical.decRel I.2.Adj; dsimp only
  simp only [cond345Bool, Bool.and_assoc, Bool.and_eq_true, Bool.or_assoc, Bool.or_eq_true,
    Bool.not_eq_true', List.all_eq_true, List.mem_range, decide_eq_true_eq, Fintype.card_fin,
    centersGe2Nat_eq, k2VertsNat_eq]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · exact ⟨fun h u ↦ by have hu := h u.1 u.2; rwa [degNat_eq_degree_of_lt I u.2] at hu,
      fun h u hu ↦ by rw [degNat_eq_degree_of_lt I hu]; exact h ⟨u, hu⟩⟩
  · refine ⟨fun h u v huv ↦ ?_, fun h u hu v hv ↦ ?_⟩
    · rcases h u.1 u.2 v.1 v.2 with hnot | hdeg
      · rw [adjBit_eq_decide_of_lt I u.2 v.2] at hnot; simp [huv] at hnot
      · rwa [degNat_eq_degree_of_lt I u.2, degNat_eq_degree_of_lt I v.2] at hdeg
    · rw [adjBit_eq_decide_of_lt I hu hv, degNat_eq_degree_of_lt I hu, degNat_eq_degree_of_lt I hv]
      exact if huv : I.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ then Or.inr (h _ _ huv) else Or.inl (by simp [huv])

/-- Exact equivalence between the Boolean procedure `isForbiddenPrismGraphBool` and the
first-order forbidden-graph characterization `isForbiddenPrismGraph`. -/
theorem isForbiddenPrismGraphBool_eq_true_iff (I : SimpleGraph.FinGraph) :
    isForbiddenPrismGraphBool I = true ↔ isForbiddenPrismGraph I.2 := by
  rw [isForbiddenPrismGraphBool, isForbiddenPrismGraph_iff]; dsimp only
  simp only [Bool.and_eq_true, Bool.or_assoc, Bool.or_eq_true, decide_eq_true_eq,
    cond1Bool_eq_true_iff, cond2Bool_eq_true_iff, cond345Bool_eq_true_iff, Fintype.card_fin]

end BoolDecider

/-! ### 3. Polynomial-Time Computability and `Computability.InP` Membership -/

section PolyTime

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma of_encode_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g) (heq : ∀ x, eb (f x) = g x) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩
private lemma computableInPolyTime_finGraph_bits :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
private lemma computableInPolyTime_finGraph_n :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun I ↦ I.1) :=
  (((computableInPolyTime_length SimpleGraph.encodeFinGraph).of_eq fun I ↦
    SimpleGraph.length_encodeFinGraph I).comp computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]; exact Nat.sqrt_eq I.1
private lemma computableInPolyTime_adjBit_of {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {gI : α → SimpleGraph.FinGraph} {gu gv : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph gI)
    (hu : ComputableInPolyTime ea unaryUnit gu) (hv : ComputableInPolyTime ea unaryUnit gv) :
    ComputableInPolyTime ea encodeBool (fun a ↦ adjBit (gI a) (gu a) (gv a)) := by
  have hn := hI.comp computableInPolyTime_finGraph_n
  have hget := ((hI.comp computableInPolyTime_finGraph_bits).prodMk
    (padd (pmul hu hn) hv)).comp computableInPolyTime_list_getD
  exact (ComputableInPolyTime.ite ((plt hu hn).and (plt hv hn)) hget (pconst false)).of_eq
    fun _ ↦ rfl
private lemma computableInPolyTime_degNat_of {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {gI : α → SimpleGraph.FinGraph} {gu : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph gI)
    (hu : ComputableInPolyTime ea unaryUnit gu) :
    ComputableInPolyTime ea unaryUnit (fun a ↦ degNat (gI a) (gu a)) :=
  ((hI.comp computableInPolyTime_finGraph_n).count_lt
    (computableInPolyTime_adjBit_of (pfst.comp hI) (pfst.comp hu) psnd)).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_cond1Bool :
    ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool cond1Bool := by
  let E1 := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  let E2 := encodeProdList E1 unaryUnit
  exact (computableInPolyTime_finGraph_n.forall_lt
    ((pfst.comp computableInPolyTime_finGraph_n).forall_lt
      ((peq (ea := E2) (pfst.comp psnd) psnd).or
        (computableInPolyTime_adjBit_of (pfst.comp pfst) (pfst.comp psnd) psnd)))).of_eq
    fun _ ↦ rfl

private lemma computableInPolyTime_twinAdjBool :
    ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool twinAdjBool := by
  let E0 := SimpleGraph.encodeFinGraph; let E1 := encodeProdList E0 unaryUnit
  let E2 := encodeProdList E1 unaryUnit; let E3 := encodeProdList E2 unaryUnit
  let E4 := encodeProdList E3 unaryUnit
  have hI4 : ComputableInPolyTime E4 E0 (fun p ↦ p.1.1.1.1) :=
    pfst.comp (pfst.comp (pfst.comp pfst))
  have hu4 : ComputableInPolyTime E4 unaryUnit (fun p ↦ p.1.1.1.2) :=
    pfst.comp (pfst.comp (pfst.comp psnd))
  have hv4 : ComputableInPolyTime E4 unaryUnit (fun p ↦ p.1.1.2) := pfst.comp (pfst.comp psnd)
  have hx4 : ComputableInPolyTime E4 unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
  have hy4 : ComputableInPolyTime E4 unaryUnit (fun p ↦ p.2) := psnd
  have hbody := ((computableInPolyTime_adjBit_of hI4 hu4 hv4).and
    (computableInPolyTime_adjBit_of hI4 hx4 hv4)).not.or
    ((computableInPolyTime_adjBit_of hI4 hx4 hy4).beq_bool
      (computableInPolyTime_adjBit_of hI4 hu4 hy4))
  have hn3 : ComputableInPolyTime E3 unaryUnit (fun p ↦ p.1.1.1.1) :=
    (pfst.comp (pfst.comp pfst)).comp computableInPolyTime_finGraph_n
  have hn2 : ComputableInPolyTime E2 unaryUnit (fun p ↦ p.1.1.1) :=
    (pfst.comp pfst).comp computableInPolyTime_finGraph_n
  have hn1 : ComputableInPolyTime E1 unaryUnit (fun p ↦ p.1.1) :=
    pfst.comp computableInPolyTime_finGraph_n
  exact (computableInPolyTime_finGraph_n.forall_lt
    (hn1.forall_lt (hn2.forall_lt (hn3.forall_lt hbody)))).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_cond2Bool :
    ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool cond2Bool := by
  let E1 := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  have hn0 := computableInPolyTime_finGraph_n
  have hdeg1 := computableInPolyTime_degNat_of (ea := E1) pfst psnd
  have hexcl := (ple (pconst 3) hn0).and
    (hn0.exists_lt ((ple (pconst 1) hdeg1).and (peq (padd hdeg1 (pconst 2)) (pfst.comp hn0))))
  exact ((computableInPolyTime_twinAdjBool.and (hn0.exists_lt (peq hdeg1 (pconst 0)))).and
    hexcl.not).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_centersGe2Nat :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit centersGe2Nat :=
  (computableInPolyTime_finGraph_n.count_lt
    (ple (pconst 2) (computableInPolyTime_degNat_of
      (ea := encodeProdList SimpleGraph.encodeFinGraph unaryUnit) pfst psnd))).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_k2VertsNat :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit k2VertsNat := by
  let E0 := SimpleGraph.encodeFinGraph; let E1 := encodeProdList E0 unaryUnit
  let E2 := encodeProdList E1 unaryUnit
  have hI2 : ComputableInPolyTime E2 E0 (fun p ↦ p.1.1) := pfst.comp pfst
  have hex := (pfst.comp computableInPolyTime_finGraph_n).exists_lt
    ((computableInPolyTime_adjBit_of hI2 (pfst.comp psnd) psnd).and
      (peq (computableInPolyTime_degNat_of hI2 psnd) (pconst 1)))
  exact (computableInPolyTime_finGraph_n.count_lt
    ((peq (computableInPolyTime_degNat_of (ea := E1) pfst psnd) (pconst 1)).and hex)).of_eq
    fun _ ↦ rfl

private lemma computableInPolyTime_cond345Bool :
    ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool cond345Bool := by
  let E0 := SimpleGraph.encodeFinGraph; let E1 := encodeProdList E0 unaryUnit
  let E2 := encodeProdList E1 unaryUnit
  have hn0 := computableInPolyTime_finGraph_n
  have hnoIso := hn0.forall_lt
    (ple (pconst 1) (computableInPolyTime_degNat_of (ea := E1) pfst psnd))
  have hI2 : ComputableInPolyTime E2 E0 (fun p ↦ p.1.1) := pfst.comp pfst
  have hu2 : ComputableInPolyTime E2 unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
  have hv2 : ComputableInPolyTime E2 unaryUnit (fun p ↦ p.2) := psnd
  have hstar := hn0.forall_lt ((pfst.comp hn0).forall_lt
    ((computableInPolyTime_adjBit_of hI2 hu2 hv2).not.or
      ((peq (computableInPolyTime_degNat_of hI2 hu2) (pconst 1)).or
        (peq (computableInPolyTime_degNat_of hI2 hv2) (pconst 1)))))
  have hc := computableInPolyTime_centersGe2Nat; have hk := computableInPolyTime_k2VertsNat
  have hcases := (((ple (pconst 8) hn0).and (peq hc (pconst 0))).or
    ((ple (pconst 6) (padd (pmul (pconst 2) hc) hk)).and (ple (pconst 1) hc))).or
    ((peq hc (pconst 2)).and (peq hk (pconst 0)))
  exact ((hnoIso.and hstar).and hcases).of_eq fun _ ↦ rfl

/-- The forbidden-graph Boolean decider `isForbiddenPrismGraphBool` is computable in
deterministic polynomial time over `SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_isForbiddenPrismGraphBool :
    ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool isForbiddenPrismGraphBool :=
  ((ple (pconst 2) computableInPolyTime_finGraph_n).and
    ((computableInPolyTime_cond1Bool.or computableInPolyTime_cond2Bool).or
      computableInPolyTime_cond345Bool)).of_eq fun _ ↦ rfl

/-- Graph complement operation on `SimpleGraph.FinGraph`, sending `⟨n, G⟩` to `⟨n, Gᶜ⟩`. -/
@[expose] def complFinGraph (I : SimpleGraph.FinGraph) : SimpleGraph.FinGraph := ⟨I.1, I.2ᶜ⟩

theorem complFinGraph_def (I : SimpleGraph.FinGraph) : complFinGraph I = ⟨I.1, I.2ᶜ⟩ := rfl

@[simp, grind =]
theorem complFinGraph_fst (I : SimpleGraph.FinGraph) : (complFinGraph I).1 = I.1 := rfl

@[simp, grind =]
theorem complFinGraph_snd (I : SimpleGraph.FinGraph) : (complFinGraph I).2 = I.2ᶜ := rfl

private lemma finRange_map_eq_range_map {m : ℕ} {β : Type*} (g : ℕ → β) :
    (List.finRange m).map (fun i : Fin m ↦ g i.1) = (List.range m).map g := by
  have hmap : (List.finRange m).map Fin.val = List.range m :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hmap, List.map_map]; rfl

private lemma finRange_flatMap_eq_range_flatMap {m : ℕ} {β : Type*} (g : ℕ → List β) :
    (List.finRange m).flatMap (fun i : Fin m ↦ g i.1) = (List.range m).flatMap g := by
  have hmap : (List.finRange m).map Fin.val = List.range m :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hmap, List.flatMap_map]

/-- Computing the adjacency matrix of the complement graph `complFinGraph I = ⟨I.1, I.2ᶜ⟩`
runs in deterministic polynomial time over `SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_complFinGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph complFinGraph := by
  let E0 := SimpleGraph.encodeFinGraph
  let E1 := encodeProdList E0 unaryUnit
  let E2 := encodeProdList E1 unaryUnit
  have hI2 : ComputableInPolyTime E2 E0 (fun p ↦ p.1.1) := pfst.comp pfst
  have hu2 : ComputableInPolyTime E2 unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
  have hv2 : ComputableInPolyTime E2 unaryUnit (fun p ↦ p.2) := psnd
  have hbit := (peq hu2 hv2).not.and (computableInPolyTime_adjBit_of hI2 hu2 hv2).not
  have hrow := (pfst.comp computableInPolyTime_finGraph_n).build_bool_list hbit
  have hmat := computableInPolyTime_finGraph_n.build_flatMap_bool hrow
  refine of_encode_eq hmat fun I ↦ ?_
  classical
  rw [complFinGraph_def, SimpleGraph.encodeFinGraph_def]; dsimp only [Function.comp_apply]
  have hcongr :
      ((List.finRange I.1).flatMap fun i ↦
        (List.finRange I.1).map fun j ↦
          (let _ := Classical.decRel I.2ᶜ.Adj; decide (I.2ᶜ.Adj i j))) =
      ((List.finRange I.1).flatMap fun i ↦
        (List.range I.1).map fun j ↦ (!(decide (i.1 = j)) && !(adjBit I i.1 j))) := by
    congr 1; funext i; rw [← finRange_map_eq_range_map]; congr 1; funext j
    rw [adjBit_eq_decide I i j]; simp [SimpleGraph.compl_adj, Fin.ext_iff]
  rw [hcongr]
  exact finRange_flatMap_eq_range_flatMap
    (fun n ↦ (List.range I.1).map fun j ↦ (!(decide (n = j)) && !(adjBit I n j)))

/-- Deciding whether a finite simple graph belongs to the forbidden complementary-prism class
`{I : SimpleGraph.FinGraph | isForbiddenPrismGraph I.2}` lies in `Computability.InP`. -/
theorem inP_forbiddenPrismFinGraphLanguage :
    Computability.InP SimpleGraph.encodeFinGraph
      {I : SimpleGraph.FinGraph | isForbiddenPrismGraph I.2} := by
  have hP := InP.of_bool_computableInPolyTime isForbiddenPrismGraphBool
    computableInPolyTime_isForbiddenPrismGraphBool
  convert hP using 1; ext I; exact (isForbiddenPrismGraphBool_eq_true_iff I).symm

/-- Deciding whether the complement `I.2ᶜ` belongs to `isForbiddenPrismGraph` lies in
`Computability.InP` by polynomial-time Karp reduction along `complFinGraph`. -/
theorem inP_complForbiddenPrismFinGraphLanguage :
    Computability.InP SimpleGraph.encodeFinGraph
      {I : SimpleGraph.FinGraph | isForbiddenPrismGraph I.2ᶜ} :=
  InP.of_manyOneReducible
    (polyTimeManyOneReducible_iff.mpr ⟨complFinGraph, computableInPolyTime_complFinGraph,
      fun _ ↦ Iff.rfl⟩)
    inP_forbiddenPrismFinGraphLanguage

/-- Deciding whether neither `G` nor `Gᶜ` satisfies `isForbiddenPrismGraph` lies in
`Computability.InP`. -/
theorem inP_threeRolePrismClassFinGraphLanguage :
    Computability.InP SimpleGraph.encodeFinGraph
      {I : SimpleGraph.FinGraph | ¬ isForbiddenPrismGraph I.2 ∧ ¬ isForbiddenPrismGraph I.2ᶜ} := by
  have hcompl :=
    (inP_forbiddenPrismFinGraphLanguage.union inP_complForbiddenPrismFinGraphLanguage).compl
  convert hcompl using 1; ext I; simp [not_or]

/-- Deciding `2 ≤ I.1` over `SimpleGraph.encodeFinGraph` lies in `Computability.InP`. -/
theorem inP_cardGeTwoFinGraphLanguage :
    Computability.InP SimpleGraph.encodeFinGraph {I : SimpleGraph.FinGraph | 2 ≤ I.1} := by
  have hP := InP.of_bool_computableInPolyTime (fun I : SimpleGraph.FinGraph ↦ decide (2 ≤ I.1))
    (ple (pconst 2) computableInPolyTime_finGraph_n)
  convert hP using 1; ext I; simp

/-- Deciding `2 ≤ I.1 ∧ ¬ isForbiddenPrismGraph I.2 ∧ ¬ isForbiddenPrismGraph I.2ᶜ` over
`SimpleGraph.encodeFinGraph` lies in `Computability.InP`. -/
theorem inP_cardGeTwo_threeRolePrismClassFinGraphLanguage :
    Computability.InP SimpleGraph.encodeFinGraph
      {I : SimpleGraph.FinGraph |
        2 ≤ I.1 ∧ ¬ isForbiddenPrismGraph I.2 ∧ ¬ isForbiddenPrismGraph I.2ᶜ} :=
  inP_cardGeTwoFinGraphLanguage.inter inP_threeRolePrismClassFinGraphLanguage

end PolyTime

/-! ### 4. Concrete Non-Vacuity Witnesses (`k2FinGraph` and `c5FinGraph`) -/

section Witnesses

/-- Concrete forbidden finite-graph witness $K_2 = \langle 2, \top \rangle$. -/
@[expose] def k2FinGraph : SimpleGraph.FinGraph := ⟨2, ⊤⟩

theorem k2FinGraph_def : k2FinGraph = ⟨2, ⊤⟩ := rfl

/-- Concrete positive finite-graph witness $C_5 = \langle 5, \mathrm{cycleGraph}\; 5 \rangle$. -/
@[expose] def c5FinGraph : SimpleGraph.FinGraph := ⟨5, SimpleGraph.cycleGraph 5⟩

theorem c5FinGraph_def : c5FinGraph = ⟨5, SimpleGraph.cycleGraph 5⟩ := rfl

/-- The complete graph $K_2$ (`k2FinGraph.2`) satisfies Condition 1 of `isForbiddenPrismGraph`. -/
theorem isForbiddenPrismGraph_k2FinGraph : isForbiddenPrismGraph k2FinGraph.2 := by
  rw [k2FinGraph_def, isForbiddenPrismGraph_iff]
  exact ⟨by simp, Or.inl fun _ _ huv ↦ huv⟩

/-- `k2FinGraph` belongs to the forbidden-prism language. -/
theorem k2FinGraph_mem_forbiddenPrismFinGraphLanguage :
    k2FinGraph ∈ {I : SimpleGraph.FinGraph | isForbiddenPrismGraph I.2} :=
  isForbiddenPrismGraph_k2FinGraph

/-- `k2FinGraph` does not belong to the positive 3-role prism language. -/
theorem k2FinGraph_not_mem_threeRolePrismClassFinGraphLanguage :
    k2FinGraph ∉
      {I : SimpleGraph.FinGraph | ¬ isForbiddenPrismGraph I.2 ∧ ¬ isForbiddenPrismGraph I.2ᶜ} :=
  fun h ↦ h.1 isForbiddenPrismGraph_k2FinGraph

/-- For any nonempty vertex type `V`, the complementary prism of the complete graph `⊤` admits
no 3-role assignment. -/
theorem not_hasKRoleAssignment_three_prism_top {V : Type*} [Nonempty V] :
    ¬ HasKRoleAssignment (complementaryPrism (⊤ : SimpleGraph V)) 3 := by
  rw [hasKRoleAssignment_three_prism_iff_canonical]
  have hno : ∀ {R : LoopedGraph (Fin 3)}, R.Adj 1 0 → R.Adj 1 2 →
      ¬ HasRoleAssignment (complementaryPrism (⊤ : SimpleGraph V)) R := by
    rintro R h10 h12 ⟨p, hp⟩
    rw [isRoleAssignment_iff_forall] at hp
    rcases hp with ⟨_, hfwd, hback⟩
    have hp_inl : ∀ x : V, p (.inl x) = 1 := by
      intro x
      have huniq : ∀ w : Fin 3, R.Adj (p (.inr x)) w ↔ w = p (.inl x) := fun w ↦ by
        refine ⟨fun hr ↦ ?_, fun h ↦ h ▸ hfwd (.inr x) (.inl x) (by simp)⟩
        obtain ⟨u, hadj, rfl⟩ := hback (.inr x) w hr
        rcases u with u | u <;> simp at hadj; exact congrArg (p ∘ Sum.inl) hadj.symm
      have hne1 : p (.inr x) ≠ 1 := fun h1 ↦ by
        have h0 := (huniq 0).mp (h1 ▸ h10)
        have h2 := (huniq 2).mp (h1 ▸ h12)
        have h02 : (0 : Fin 3) = 2 := h0.trans h2.symm
        exact absurd h02 (by decide)
      have hadj1 : R.Adj (p (.inr x)) 1 := by
        rcases (show ∀ r : Fin 3, r ≠ 1 → r = 0 ∨ r = 2 by decide) (p (.inr x)) hne1 with h0 | h2
        · exact h0 ▸ R.adj_symm h10
        · exact h2 ▸ R.adj_symm h12
      exact ((huniq 1).mp hadj1).symm
    let x₀ : V := Classical.arbitrary V
    obtain ⟨u, hu_adj, hu_p⟩ := hback (.inl x₀) 0 (hp_inl x₀ ▸ h10)
    obtain ⟨v, hv_adj, hv_p⟩ := hback (.inl x₀) 2 (hp_inl x₀ ▸ h12)
    have hpr0 : p (.inr x₀) = 0 := by
      rcases u with y | y
      · exact absurd (hu_p.symm.trans (hp_inl y)) (by decide)
      · have hy : x₀ = y := by simpa using hu_adj
        exact hy ▸ hu_p
    have hpr2 : p (.inr x₀) = 2 := by
      rcases v with y | y
      · exact absurd (hv_p.symm.trans (hp_inl y)) (by decide)
      · have hy : x₀ = y := by simpa using hv_adj
        exact hy ▸ hv_p
    exact absurd (hpr0.symm.trans hpr2) (by decide)
  have hcan : ∀ {R : LoopedGraph (Fin 3)},
      (R = roleGraph3₁ ∨ R = roleGraph3₂ ∨ R = roleGraph3₃ ∨ R = roleGraph3₄ ∨
        R = roleGraph3₅ ∨ R = roleGraph3₆ ∨ R = roleGraph3₇ ∨ R = roleGraph3₈ ∨
        R = roleGraph3₉ ∨ R = roleGraph3₁₀) →
      ¬ HasRoleAssignment (complementaryPrism (⊤ : SimpleGraph V)) R := fun hR ↦
    hno (canonical_role_adj_center hR).1 (canonical_role_adj_center hR).2.1
  rintro (h | h | h | h | h | h | h | h | h | h)
  exacts [hcan (by tauto) h, hcan (by tauto) h, hcan (by tauto) h, hcan (by tauto) h,
    hcan (by tauto) h, hcan (by tauto) h, hcan (by tauto) h, hcan (by tauto) h,
    hcan (by tauto) h, hcan (by tauto) h]

/-- The complementary prism of $K_2$ (`k2FinGraph.2`) admits no 3-role assignment. -/
theorem not_hasKRoleAssignment_three_prism_k2FinGraph :
    ¬ HasKRoleAssignment (complementaryPrism k2FinGraph.2) 3 := by
  rw [k2FinGraph_def]
  exact not_hasKRoleAssignment_three_prism_top

private lemma not_isForbiddenPrismGraph_of_minDeg_two_and_nonadj {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u₀ v₀ a b : V} (hne : u₀ ≠ v₀) (hnonadj : ¬ G.Adj u₀ v₀)
    (hab : G.Adj a b) (hdeg2 : ∀ u : V, ∃ x y : V, x ≠ y ∧ G.Adj u x ∧ G.Adj u y) :
    ¬ isForbiddenPrismGraph G := by
  classical
  have hge2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by
    obtain ⟨x, y, hxy, hux, huy⟩ := hdeg2 u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset u := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]; rcases hz with rfl | rfl <;> assumption
    exact Finset.card_pair hxy ▸ Finset.card_le_card hsub
  rw [isForbiddenPrismGraph_iff]; dsimp only
  rintro ⟨_, h1 | ⟨_, _, ⟨u, hu0⟩, _⟩ | ⟨_, hstar, _⟩⟩
  · exact hnonadj (h1 u₀ v₀ hne)
  · have := hge2 u; omega
  · have := hge2 a; have := hge2 b; rcases hstar a b hab with hdeg | hdeg <;> omega

/-- The 5-cycle $C_5$ (`c5FinGraph.2`) does not satisfy `isForbiddenPrismGraph`. -/
theorem not_isForbiddenPrismGraph_c5FinGraph : ¬ isForbiddenPrismGraph c5FinGraph.2 := by
  rw [c5FinGraph_def]; dsimp only
  refine not_isForbiddenPrismGraph_of_minDeg_two_and_nonadj
    (u₀ := 0) (v₀ := 2) (a := 0) (b := 1) (by decide) ?_ ?_ fun u ↦
      ⟨u + 1, u - 1, by revert u; decide,
        by simp only [cycleGraph_adj]; revert u; decide,
        by simp only [cycleGraph_adj]; revert u; decide⟩
  · simp only [cycleGraph_adj]; decide
  · simp only [cycleGraph_adj]; decide

/-- The complement $\overline{C_5}$ (`c5FinGraph.2ᶜ`) does not satisfy `isForbiddenPrismGraph`. -/
theorem not_isForbiddenPrismGraph_compl_c5FinGraph : ¬ isForbiddenPrismGraph c5FinGraph.2ᶜ := by
  rw [c5FinGraph_def]; dsimp only
  refine not_isForbiddenPrismGraph_of_minDeg_two_and_nonadj
    (u₀ := 0) (v₀ := 1) (a := 0) (b := 2) (by decide) ?_ ?_ fun u ↦
      ⟨u + 2, u + 3, by revert u; decide,
        by simp only [SimpleGraph.compl_adj, cycleGraph_adj, ne_eq]; revert u; decide,
        by simp only [SimpleGraph.compl_adj, cycleGraph_adj, ne_eq]; revert u; decide⟩
  · simp only [SimpleGraph.compl_adj, cycleGraph_adj, ne_eq]; decide
  · simp only [SimpleGraph.compl_adj, cycleGraph_adj, ne_eq]; decide

/-- `c5FinGraph` does not belong to the forbidden-prism language. -/
theorem c5FinGraph_not_mem_forbiddenPrismFinGraphLanguage :
    c5FinGraph ∉ {I : SimpleGraph.FinGraph | isForbiddenPrismGraph I.2} :=
  not_isForbiddenPrismGraph_c5FinGraph

/-- `c5FinGraph` belongs to the positive 3-role prism language. -/
theorem c5FinGraph_mem_threeRolePrismClassFinGraphLanguage :
    c5FinGraph ∈
      {I : SimpleGraph.FinGraph | ¬ isForbiddenPrismGraph I.2 ∧ ¬ isForbiddenPrismGraph I.2ᶜ} :=
  ⟨not_isForbiddenPrismGraph_c5FinGraph, not_isForbiddenPrismGraph_compl_c5FinGraph⟩

/-- The complementary prism of $C_5$ (`c5FinGraph.2`) admits a 3-role assignment (witnessed by
`roleGraph3₂`). -/
theorem hasKRoleAssignment_three_prism_c5FinGraph :
    HasKRoleAssignment (complementaryPrism c5FinGraph.2) 3 :=
  ⟨roleGraph3₂, hasRoleAssignment_c5_roleGraph3₂⟩

/-- Joint non-vacuity of the forbidden and positive complementary-prism graph classes, together
with their exact 3-role assignment ground truth on $K_2$ and $C_5$. -/
theorem exists_forbidden_and_threeRolePrism_witnesses :
    ∃ I₁ I₂ : SimpleGraph.FinGraph,
      I₁ ∈ {I : SimpleGraph.FinGraph | isForbiddenPrismGraph I.2} ∧
      I₂ ∈ {I : SimpleGraph.FinGraph |
        ¬ isForbiddenPrismGraph I.2 ∧ ¬ isForbiddenPrismGraph I.2ᶜ} ∧
      ¬ HasKRoleAssignment (complementaryPrism I₁.2) 3 ∧
      HasKRoleAssignment (complementaryPrism I₂.2) 3 :=
  ⟨k2FinGraph, c5FinGraph, k2FinGraph_mem_forbiddenPrismFinGraphLanguage,
    c5FinGraph_mem_threeRolePrismClassFinGraphLanguage,
    not_hasKRoleAssignment_three_prism_k2FinGraph,
    hasKRoleAssignment_three_prism_c5FinGraph⟩

end Witnesses

end Papers.arxiv_2402_06068
