module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Caputi, Carlo Collari, Sabino Di
   Trani, "Multipath matroids, digraph colourings, and the Tutte polynomial", arXiv:2409.14528,
   https://arxiv.org/abs/2409.14528, DOI: https://doi.org/10.1016/j.disc.2026.115320. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Combinatorics.Matroid.TuttePolynomial
public import PaperLib.Combinatorics.StructuralDecomposition.RegularMatroid

import PaperLib.Combinatorics.Matroid.TutteEval
import PaperLib.Combinatorics.SignedMatroid.MatroidLemmas
import PaperLib.Combinatorics.StructuralDecomposition.TutteExcludedMinor

/-!
# Section 2: Uniform Matroids, Tutte Polynomial, Graphic Matroids, and Welsh's Criterion

This module formalizes Section 2 (*Basics on Matroids*) and Welsh's binary matroid criterion
(cited in Section 4.2) of Luigi Caputi, Carlo Collari, and Sabino Di Trani, *Multipath matroids,
digraph colourings, and the Tutte polynomial* (`arXiv:2409.14528v1`,
*Discrete Mathematics*, 2026):
- Uniform matroids (`ex_uniformMatroid_indep`, `ex_uniformMatroid_rk`, `ex_uniformMatroid_rank`);
- Direct-sum multiplicativity and deletion–contraction recurrences for the Tutte polynomial
  (`prop_disjointSum_tuttePoly`, `prop_sum_tuttePoly`, `thm_tuttePoly_of_isLoop`,
  `thm_tuttePoly_of_isColoop`, `thm_tuttePoly_of_not_isLoop_not_isColoop`,
  `thm_tuttePoly_recurrences`);
- Graphic matroids of trees, regularity (`graphicMatroid_isRegular`), chromatic polynomial
  evaluation (`thm_tuttePoly_colourings`), and Welsh's binary matroid criterion
  (`isBinary_iff_forall_isCircuit_symmDiff`).

All declarations live strictly inside `namespace Papers.«arxiv-2409.14528»`.
-/

public section

namespace Papers.arxiv_2409_14528

open Set Matroid
open scoped Graph Matroid

/-! ### 1. Uniform Matroids and Direct Sums (`ex:uniform matroid`, `prop:DSTutte`) -/

/-- Example `ex:uniform matroid`: independent sets of the uniform matroid `unif k n` are subsets
of `Fin n` of cardinality at most `k`. -/
theorem ex_uniformMatroid_indep {k n : ℕ} (I : Set (Fin n)) :
    (unif k n).Indep I ↔ I.ncard ≤ k := by
  rw [Matroid.unif_indep_iff, ← (Set.toFinite I).cast_ncard_eq, Nat.cast_le]

/-- Example `ex:uniform matroid`: the rank of `A ⊆ Fin n` in `unif k n` is `min A.ncard k`. -/
theorem ex_uniformMatroid_rk {k n : ℕ} (A : Set (Fin n)) :
    (unif k n).rk A = min A.ncard k :=
  Matroid.unif_rk_eq k n A

/-- Example `ex:uniform matroid`: for `k ≤ n`, the ambient rank of `unif k n` is `k`. -/
theorem ex_uniformMatroid_rank {k n : ℕ} (hk : k ≤ n) :
    (unif k n).rank = k := by
  rw [Matroid.unif_rank_eq, min_eq_right hk]

/-- Equation `prop:DSTutte` (disjoint ground-set form): the Tutte polynomial is multiplicative
under `Matroid.disjointSum`. -/
theorem prop_disjointSum_tuttePoly {α : Type*} (M N : Matroid α) [M.Finite] [N.Finite]
    (h : Disjoint M.E N.E) :
    (M.disjointSum N h).tuttePoly = M.tuttePoly * N.tuttePoly :=
  Matroid.disjointSum_tuttePoly h

/-- Equation `prop:DSTutte` (coproduct form): the Tutte polynomial is multiplicative under
`Matroid.sum`. -/
theorem prop_sum_tuttePoly {α β : Type*} (M : Matroid α) (N : Matroid β)
    [M.Finite] [N.Finite] :
    (M.sum N).tuttePoly = M.tuttePoly * N.tuttePoly :=
  Matroid.sum_tuttePoly M N

/-- Theorem `thm:Tutteprop` (loop case): if `e` is a loop of `M`, then
`T_M(x, y) = y * T_{M \ e}(x, y)`. -/
theorem thm_tuttePoly_of_isLoop {α : Type*} {M : Matroid α} [M.Finite] {e : α}
    (he : M.IsLoop e) :
    M.tuttePoly = MvPolynomial.X 1 * (M ＼ {e}).tuttePoly :=
  he.tuttePoly_eq

/-- Theorem `thm:Tutteprop` (coloop case): if `e` is a coloop of `M`, then
`T_M(x, y) = x * T_{M / e}(x, y)`. -/
theorem thm_tuttePoly_of_isColoop {α : Type*} {M : Matroid α} [M.Finite] {e : α}
    (he : M.IsColoop e) :
    M.tuttePoly = MvPolynomial.X 0 * (M ／ {e}).tuttePoly :=
  he.tuttePoly_eq

/-- Theorem `thm:Tutteprop` (ordinary element case): if `e ∈ M.E` is neither a loop nor a coloop,
then `T_M(x, y) = T_{M \ e}(x, y) + T_{M / e}(x, y)`. -/
theorem thm_tuttePoly_of_not_isLoop_not_isColoop {α : Type*} {M : Matroid α} [M.Finite] {e : α}
    (he : e ∈ M.E) (hl : ¬ M.IsLoop e) (hc : ¬ M.IsColoop e) :
    M.tuttePoly = (M ＼ {e}).tuttePoly + (M ／ {e}).tuttePoly :=
  M.tuttePoly_eq_add_of_not_isLoop_of_not_isColoop he hl hc

/-- Theorem `thm:Tutteprop` (bundled): loop, coloop, and deletion-contraction recurrences for the
Tutte polynomial of a finite matroid. -/
theorem thm_tuttePoly_recurrences {α : Type*} (M : Matroid α) [M.Finite] (e : α) :
    (M.IsLoop e → M.tuttePoly = MvPolynomial.X 1 * (M ＼ {e}).tuttePoly) ∧
    (M.IsColoop e → M.tuttePoly = MvPolynomial.X 0 * (M ／ {e}).tuttePoly) ∧
    (e ∈ M.E → ¬ M.IsLoop e → ¬ M.IsColoop e →
      M.tuttePoly = (M ＼ {e}).tuttePoly + (M ／ {e}).tuttePoly) :=
  ⟨fun h ↦ h.tuttePoly_eq, fun h ↦ h.tuttePoly_eq,
   fun he hl hc ↦ M.tuttePoly_eq_add_of_not_isLoop_of_not_isColoop he hl hc⟩

/-! ### 2. Graphic Matroids of Trees (`es:matrees`) and Regularity -/

/-- Example `es:matrees`: the cycle matroid of a finite tree on `n + 1` vertices is isomorphic to
the uniform matroid `unif n n`. -/
theorem ex_tree_graphicMatroid_iso_unif {α β : Type*} (T : Graph α β) [Finite V(T)]
    (hT : T.IsTree) {n : ℕ} (hV : V(T).ncard = n + 1) :
    T.cycleMatroid.IsIso (unif n n) := by
  have hE : E(T).ncard = n := by
    have hcard := hT.ncard_vertexSet_eq_ncard_edgeSet_add_one
    omega
  have hEq : T.cycleMatroid = unifOn E(T) n := by
    refine Matroid.ext_indep (by simp [Graph.cycleMatroid_ground]) fun I hI ↦ ?_
    rw [Graph.cycleMatroid_ground] at hI
    rw [Graph.cycleMatroid_indep_iff, Matroid.unifOn_indep_iff, and_iff_right hI,
      and_iff_right hI]
    refine ⟨fun _ ↦ ?_, fun _ ↦ hT.isForest.anti Graph.restrict_le⟩
    have hIfin : I.Finite := hT.finite_edgeSet.subset hI
    rw [← hIfin.cast_ncard_eq, Nat.cast_le, ← hE]
    exact Set.ncard_le_ncard hI hT.finite_edgeSet
  rw [hEq]
  have hiso := Matroid.unifOn_isIso_unif hT.finite_edgeSet n
  rwa [hE] at hiso

/-- Example `es:matrees` (second claim): any two finite trees with the same number of vertices
have isomorphic cycle matroids. -/
theorem ex_trees_eq_vertexCard_cycleMatroid_isIso {α₁ β₁ α₂ β₂ : Type*}
    (T₁ : Graph α₁ β₁) (T₂ : Graph α₂ β₂) [Finite V(T₁)] [Finite V(T₂)]
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (hV : V(T₁).ncard = V(T₂).ncard) :
    T₁.cycleMatroid.IsIso T₂.cycleMatroid := by
  have hpos : 0 < V(T₁).ncard := (Set.ncard_pos (Set.toFinite V(T₁))).mpr hT₁.nonempty
  set n := V(T₁).ncard - 1
  have h1 : V(T₁).ncard = n + 1 := by omega
  have h2 : V(T₂).ncard = n + 1 := by omega
  exact (ex_tree_graphicMatroid_iso_unif T₁ hT₁ h1).trans
    (ex_tree_graphicMatroid_iso_unif T₂ hT₂ h2).symm

/-- Every finite multigraph has a regular graphic matroid (Section 2, L301). -/
theorem graphicMatroid_isRegular {α β : Type*} (G : Graph α β) [Finite E(G)] :
    G.cycleMatroid.IsRegular :=
  Matroid.cycleMatroid_isRegular G

/-! ### 3. Proper Graph Colourings and Chromatic Evaluation of the Tutte Polynomial -/

/-- A proper vertex `k`-colouring of an undirected multigraph `G : Graph α β` is a map
`V(G) → Fin k` sending the endpoints of every edge of `G` to distinct colours. -/
structure GraphProperColoring {α β : Type*} (G : Graph α β) (k : ℕ) where
  /-- Colour assignment on the vertex set `V(G)`. -/
  toFun : V(G) → Fin k
  /-- Adjacent vertices (along any edge of `G`) receive distinct colours. -/
  ne_of_isLink : ∀ {e : β} {u v : α} (h : G.IsLink e u v),
    toFun ⟨u, h.left_mem⟩ ≠ toFun ⟨v, h.right_mem⟩

namespace GraphProperColoring

/-- Extensionality for `GraphProperColoring`. -/
@[ext]
theorem ext {α β : Type*} {G : Graph α β} {k : ℕ} {c₁ c₂ : GraphProperColoring G k}
    (h : c₁.toFun = c₂.toFun) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [mk.injEq]; exact h

instance instFinite {α β : Type*} (G : Graph α β) [Finite V(G)] (k : ℕ) :
    Finite (GraphProperColoring G k) :=
  Finite.of_injective GraphProperColoring.toFun fun _ _ h ↦ ext h

end GraphProperColoring

/-- The chromatic function `χ_G(k)`: number of proper vertex `k`-colourings of `G`. -/
noncomputable def graphColoringCount {α β : Type*} (G : Graph α β) (k : ℕ) : ℕ :=
  Nat.card (GraphProperColoring G k)

/-- Unfolded definition of `graphColoringCount`. -/
theorem graphColoringCount_def {α β : Type*} (G : Graph α β) (k : ℕ) :
    graphColoringCount G k = Nat.card (GraphProperColoring G k) := by
  dsimp only [graphColoringCount]

/-- On an edgeless multigraph `G`, every map `V(G) → Fin k` is a proper colouring, so
`graphColoringCount G k = k ^ V(G).ncard`. -/
theorem graphColoringCount_of_edgeSet_eq_empty {α β : Type*} (G : Graph α β) [Finite V(G)]
    (hE : E(G) = ∅) (k : ℕ) :
    graphColoringCount G k = k ^ V(G).ncard := by
  let e : GraphProperColoring G k ≃ (V(G) → Fin k) :=
    { toFun := GraphProperColoring.toFun
      invFun := fun f ↦
        { toFun := f
          ne_of_isLink := fun {e _ _} h ↦
            absurd (hE ▸ h.edge_mem) (Set.notMem_empty e) }
      left_inv := fun _ ↦ GraphProperColoring.ext rfl
      right_inv := fun _ ↦ rfl }
  rw [graphColoringCount_def, Nat.card_congr e, Nat.card_fun, Nat.card_fin,
    Nat.card_coe_set_eq]

/-- A multigraph containing a loop has no proper `k`-colourings. -/
theorem graphColoringCount_eq_zero_of_isLoopAt {α β : Type*} {G : Graph α β} {e : β} {x : α}
    (h : G.IsLoopAt e x) (k : ℕ) :
    graphColoringCount G k = 0 := by
  have : IsEmpty (GraphProperColoring G k) := ⟨fun c ↦ c.ne_of_isLink h rfl⟩
  rw [graphColoringCount_def, Nat.card_of_isEmpty]

/-- A nonempty multigraph has no proper `0`-colourings. -/
theorem graphColoringCount_zero_of_nonempty {α β : Type*} {G : Graph α β} (hV : V(G).Nonempty) :
    graphColoringCount G 0 = 0 := by
  obtain ⟨v, hv⟩ := hV
  have : IsEmpty (GraphProperColoring G 0) := ⟨fun c ↦ Fin.elim0 (c.toFun ⟨v, hv⟩)⟩
  rw [graphColoringCount_def, Nat.card_of_isEmpty]

private lemma isLink_endpoints_eq {α β : Type*} {G : Graph α β} {e : β} {x y u v : α}
    (h₁ : G.IsLink e x y) (h₂ : G.IsLink e u v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have h1 := G.eq_or_eq_of_isLink_of_isLink h₁ h₂
  have h2 := G.eq_or_eq_of_isLink_of_isLink h₁.symm h₂
  have h3 := G.eq_or_eq_of_isLink_of_isLink h₂.symm h₁
  have h4 := G.eq_or_eq_of_isLink_of_isLink h₂ h₁
  grind

/-- If `f ≠ e` is parallel to `e` in `G`, deleting `e` does not change the number of proper
`k`-colourings. -/
theorem graphColoringCount_deleteEdges_eq_of_parallel {α β : Type*} {G : Graph α β}
    {e f : β} {u v : α} (hne : f ≠ e) (he : G.IsLink e u v) (hf : G.IsLink f u v) (k : ℕ) :
    graphColoringCount (G.deleteEdges {e}) k = graphColoringCount G k := by
  let eqv : GraphProperColoring (G.deleteEdges {e}) k ≃ GraphProperColoring G k :=
    { toFun := fun c ↦
        { toFun := fun x ↦ c.toFun ⟨x.1, by simp [x.2]⟩
          ne_of_isLink := fun {a x y} ha ↦ by
            by_cases hae : a = e
            · subst hae
              have hfx : (G.deleteEdges {a}).IsLink f u v := by
                rw [Graph.deleteEdges_isLink]; exact ⟨hf, hne⟩
              have hneuv := c.ne_of_isLink hfx
              rcases isLink_endpoints_eq ha he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hneuv
              · exact hneuv.symm
            · exact c.ne_of_isLink (by rw [Graph.deleteEdges_isLink]; exact ⟨ha, hae⟩) }
      invFun := fun c ↦
        { toFun := fun x ↦
            c.toFun ⟨x.1, (Set.ext_iff.mp (Graph.vertexSet_deleteEdges G {e}) x.1).mp x.2⟩
          ne_of_isLink := fun ha ↦ c.ne_of_isLink ha.1 }
      left_inv := fun _ ↦ GraphProperColoring.ext rfl
      right_inv := fun _ ↦ GraphProperColoring.ext rfl }
  rw [graphColoringCount_def, graphColoringCount_def, Nat.card_congr eqv]

private lemma contractEdges_reachable_iff' {α β : Type*} (G : Graph α β) (C : Set β)
    {x y : α} (hx : x ∈ V(G)) :
    (G.contractEdges C).Reachable (G.contractProj C x) (G.contractProj C y) ↔
      G.Reachable x y := by
  constructor
  · intro hr
    obtain ⟨-, ⟨q⟩⟩ := Graph.reachable_def.mp hr
    have hlift : ∀ {a b} (w : (G.contractEdges C).Walk a b) {x₀ y₀ : α},
        x₀ ∈ V(G) → G.contractProj C x₀ = a → G.contractProj C y₀ = b →
          G.Reachable x₀ y₀ := by
      intro a b w
      induction w with
      | nil =>
        intro x₀ y₀ hx₀ ha hb
        exact ((G.contractProj_eq_iff_reachable_restrict hx₀).mp (ha.trans hb.symm)).mono
          Graph.restrict_le
      | @cons a m b f hf q' ih =>
        intro x₀ y₀ hx₀ ha hb
        rw [Graph.contractEdges_isLink] at hf
        obtain ⟨x₁, y₁, hx₁y₁, -, hx₁a, hy₁m⟩ := hf
        have h01 : G.Reachable x₀ x₁ :=
          ((G.contractProj_eq_iff_reachable_restrict hx₀).mp (ha.trans hx₁a.symm)).mono
            Graph.restrict_le
        exact h01.trans (hx₁y₁.reachable.trans (ih hx₁y₁.right_mem hy₁m hb))
    exact hlift q hx rfl rfl
  · intro hr
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr
    clear hr
    induction p with
    | nil =>
      exact Graph.Reachable.refl (by simp [Set.mem_image_of_mem _ hx])
    | @cons a b c f hf p' ih =>
      by_cases hfC : f ∈ C
      · have heq : G.contractProj C a = G.contractProj C b :=
          (G.contractProj_eq_iff_reachable_restrict hf.left_mem).mpr
            (Graph.IsLink.reachable (e := f) ⟨hfC, hf⟩)
        rw [heq]
        exact ih hf.right_mem
      · have hstep :
            (G.contractEdges C).Reachable (G.contractProj C a) (G.contractProj C b) :=
          Graph.IsLink.reachable (e := f)
            ((G.contractEdges_isLink C f _ _).mpr ⟨a, b, hf, hfC, rfl, rfl⟩)
        exact hstep.trans (ih hf.right_mem)

private lemma componentCount_contractEdges {α β : Type*} (G : Graph α β) (C : Set β) :
    (G.contractEdges C).componentCount = G.componentCount := by
  rw [Graph.componentCount_eq_natCard_toSimpleGraph,
    Graph.componentCount_eq_natCard_toSimpleGraph]
  let φ : G.toSimpleGraph.ConnectedComponent →
      (G.contractEdges C).toSimpleGraph.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift
      (fun v ↦ (G.contractEdges C).toSimpleGraph.connectedComponentMk
        ⟨G.contractProj C v.1, by simp [Set.mem_image_of_mem _ v.2]⟩)
      fun v w p _ ↦ Graph.toSimpleGraph_connectedComponentMk_eq_iff.mpr
        ((contractEdges_reachable_iff' G C v.2).mpr
          (Graph.toSimpleGraph_reachable_iff.mp p.reachable))
  refine (Nat.card_congr (Equiv.ofBijective φ ⟨fun A B hAB ↦ ?_, fun D ↦ ?_⟩)).symm
  · induction A using SimpleGraph.ConnectedComponent.ind with | h v =>
    induction B using SimpleGraph.ConnectedComponent.ind with | h w =>
    rw [Graph.toSimpleGraph_connectedComponentMk_eq_iff]
    exact (contractEdges_reachable_iff' G C v.2).mp
      (Graph.toSimpleGraph_connectedComponentMk_eq_iff.mp hAB)
  · induction D using SimpleGraph.ConnectedComponent.ind with | h z =>
    obtain ⟨v, hv, hzv⟩ := (Set.ext_iff.mp (Graph.vertexSet_contractEdges G C) z.1).mp z.2
    refine ⟨G.toSimpleGraph.connectedComponentMk ⟨v, hv⟩, ?_⟩
    exact Graph.toSimpleGraph_connectedComponentMk_eq_iff.mpr
      (by dsimp only; rw [hzv]; exact Graph.Reachable.refl z.2)

private lemma reachable_restrict_singleton_elim {α β : Type*} {G : Graph α β} {e : β}
    {u v x y : α} (he : G.IsLink e u v) (hr : (G.restrict {e}).Reachable x y) :
    x = y ∨ ((x = u ∨ x = v) ∧ (y = u ∨ y = v)) := by
  obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp hr
  clear hr
  induction w with
  | nil => exact Or.inl rfl
  | @cons a b c f hf w' ih =>
    have ih' := ih hf.right_mem
    rcases isLink_endpoints_eq (hf.1 ▸ hf.2) he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨Or.inl rfl, ih'.elim (fun h ↦ h ▸ Or.inr rfl) And.right⟩
    · exact Or.inr ⟨Or.inr rfl, ih'.elim (fun h ↦ h ▸ Or.inl rfl) And.right⟩

private lemma color_eq_of_contractProj_eq {α β : Type*} {G : Graph α β} {e : β} {u v x y : α}
    (huv : G.IsLink e u v) {k : ℕ} (c : GraphProperColoring (G.deleteEdges {e}) k)
    (hcol : c.toFun ⟨u, by simp [huv.left_mem]⟩ =
      c.toFun ⟨v, by simp [huv.right_mem]⟩)
    (hx : x ∈ V(G)) (hy : y ∈ V(G)) (hp : G.contractProj {e} x = G.contractProj {e} y) :
    c.toFun ⟨x, by simp [hx]⟩ = c.toFun ⟨y, by simp [hy]⟩ := by
  have hr := (G.contractProj_eq_iff_reachable_restrict hx).mp hp
  rcases reachable_restrict_singleton_elim huv hr with rfl | ⟨rfl | rfl, rfl | rfl⟩ <;>
    first | rfl | exact hcol | exact hcol.symm

/-- Deletion–contraction bijection for proper `k`-colourings along any edge `e ∈ E(G)`. -/
theorem graphColoringCount_deleteEdges_eq_add_contractEdges {α β : Type*} (G : Graph α β)
    [Finite V(G)] {e : β} (he : e ∈ E(G)) (k : ℕ) :
    graphColoringCount (G.deleteEdges {e}) k =
      graphColoringCount G k + graphColoringCount (G.contractEdges {e}) k := by
  classical
  obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet he
  let liftFun (c : GraphProperColoring (G.deleteEdges {e}) k) (z : V(G.contractEdges {e})) :
      Fin k :=
    let hz : ∃ x ∈ V(G), G.contractProj {e} x = z.1 :=
      (Set.ext_iff.mp (Graph.vertexSet_contractEdges G {e}) z.1).mp z.2
    c.toFun ⟨hz.choose, by simp [hz.choose_spec.1]⟩
  have h_lift (c : GraphProperColoring (G.deleteEdges {e}) k)
      (hcol : c.toFun ⟨u, by simp [huv.left_mem]⟩ =
        c.toFun ⟨v, by simp [huv.right_mem]⟩)
      (x : α) (hx : x ∈ V(G)) (hz : G.contractProj {e} x ∈ V(G.contractEdges {e})) :
      liftFun c ⟨G.contractProj {e} x, hz⟩ = c.toFun ⟨x, by simp [hx]⟩ := by
    have hEx : ∃ y ∈ V(G), G.contractProj {e} y = G.contractProj {e} x :=
      (Set.ext_iff.mp (Graph.vertexSet_contractEdges G {e}) _).mp hz
    exact color_eq_of_contractProj_eq huv c hcol hEx.choose_spec.1 hx hEx.choose_spec.2
  let cToContract (c : GraphProperColoring (G.deleteEdges {e}) k)
      (hcol : c.toFun ⟨u, by simp [huv.left_mem]⟩ =
        c.toFun ⟨v, by simp [huv.right_mem]⟩) :
      GraphProperColoring (G.contractEdges {e}) k :=
    { toFun := liftFun c
      ne_of_isLink := fun {f a b} hfab ↦ by
        rw [Graph.contractEdges_isLink] at hfab
        obtain ⟨x, y, hxy, hfe, hxa, hyb⟩ := hfab
        have hdel : (G.deleteEdges {e}).IsLink f x y := by
          rw [Graph.deleteEdges_isLink]; exact ⟨hxy, hfe⟩
        have ha : (⟨a, hfab.left_mem⟩ : V(G.contractEdges {e})) =
            ⟨G.contractProj {e} x, hxa ▸ hfab.left_mem⟩ := Subtype.ext hxa.symm
        have hb : (⟨b, hfab.right_mem⟩ : V(G.contractEdges {e})) =
            ⟨G.contractProj {e} y, hyb ▸ hfab.right_mem⟩ := Subtype.ext hyb.symm
        rw [ha, hb, h_lift c hcol x hxy.left_mem, h_lift c hcol y hxy.right_mem]
        exact c.ne_of_isLink hdel }
  let equivSum : GraphProperColoring (G.deleteEdges {e}) k ≃
      GraphProperColoring G k ⊕ GraphProperColoring (G.contractEdges {e}) k :=
    { toFun := fun c ↦
        if hcol : c.toFun ⟨u, by simp [huv.left_mem]⟩ =
            c.toFun ⟨v, by simp [huv.right_mem]⟩ then
          Sum.inr (cToContract c hcol)
        else
          Sum.inl
            { toFun := fun x ↦ c.toFun ⟨x.1, by simp [x.2]⟩
              ne_of_isLink := fun {f x y} hfxy ↦ by
                by_cases hfe : f = e
                · subst hfe
                  rcases isLink_endpoints_eq hfxy huv with
                    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hcol
                  · exact Ne.symm hcol
                · exact c.ne_of_isLink (by rw [Graph.deleteEdges_isLink]; exact ⟨hfxy, hfe⟩) }
      invFun := fun s ↦ match s with
        | Sum.inl c =>
          { toFun := fun x ↦
              c.toFun ⟨x.1, (Set.ext_iff.mp (Graph.vertexSet_deleteEdges G {e}) x.1).mp x.2⟩
            ne_of_isLink := fun hfxy ↦ c.ne_of_isLink hfxy.1 }
        | Sum.inr c' =>
          { toFun := fun x ↦
              c'.toFun ⟨G.contractProj {e} x.1, by
                rw [Graph.vertexSet_contractEdges]
                exact Set.mem_image_of_mem _
                  ((Set.ext_iff.mp (Graph.vertexSet_deleteEdges G {e}) x.1).mp x.2)⟩
            ne_of_isLink := fun {f x y} hfxy ↦ by
              rw [Graph.deleteEdges_isLink] at hfxy
              exact c'.ne_of_isLink
                ((G.contractEdges_isLink {e} f _ _).mpr ⟨x, y, hfxy.1, hfxy.2, rfl, rfl⟩) }
      left_inv := fun c ↦ by
        by_cases hcol : c.toFun ⟨u, by simp [huv.left_mem]⟩ =
            c.toFun ⟨v, by simp [huv.right_mem]⟩
        · simp only [dite_eq_left, hcol]
          apply GraphProperColoring.ext
          funext x
          exact h_lift c hcol x.1 (by simpa using x.2) _
        · simp only [hcol, ↓reduceDIte]
      right_inv := fun s ↦ match s with
        | Sum.inl c => by
          have hne : c.toFun ⟨u, huv.left_mem⟩ ≠ c.toFun ⟨v, huv.right_mem⟩ :=
            c.ne_of_isLink huv
          simp only [hne, ↓reduceDIte]
        | Sum.inr c' => by
          have hproj : G.contractProj {e} u = G.contractProj {e} v :=
            (G.contractProj_eq_iff_reachable_restrict huv.left_mem).mpr
              (Graph.IsLink.reachable (e := e) ⟨rfl, huv⟩)
          have heqc : c'.toFun ⟨G.contractProj {e} u, by
                rw [Graph.vertexSet_contractEdges]
                exact Set.mem_image_of_mem _ huv.left_mem⟩ =
              c'.toFun ⟨G.contractProj {e} v, by
                rw [Graph.vertexSet_contractEdges]
                exact Set.mem_image_of_mem _ huv.right_mem⟩ :=
            congrArg c'.toFun (Subtype.ext hproj)
          simp only [dite_eq_left, heqc]
          apply congrArg Sum.inr
          apply GraphProperColoring.ext
          funext z
          obtain ⟨x, hx, hxz⟩ := (Set.ext_iff.mp (Graph.vertexSet_contractEdges G {e}) z.1).mp z.2
          have hzsub : z = ⟨G.contractProj {e} x, by
              rw [Graph.vertexSet_contractEdges]; exact Set.mem_image_of_mem _ hx⟩ :=
            Subtype.ext hxz.symm
          rw [hzsub]
          dsimp only [cToContract]
          exact h_lift _ heqc x hx _ }
  have : Finite (GraphProperColoring G k) := inferInstance
  have : Finite (GraphProperColoring (G.contractEdges {e}) k) := by
    have : Finite V(G.contractEdges {e}) := by
      rw [Graph.vertexSet_contractEdges]
      exact ((Set.toFinite V(G)).image (G.contractProj {e})).to_subtype
    infer_instance
  rw [graphColoringCount_def, graphColoringCount_def, graphColoringCount_def,
    Nat.card_congr equivSum, Nat.card_sum]

private theorem tuttePoly_colourings_aux :
    ∀ (n : ℕ) {α β : Type*} (G : Graph α β) [Finite V(G)] [Finite E(G)],
      G.Loopless → E(G).ncard = n → ∀ (k : ℕ),
        (k : ℤ) ^ G.componentCount *
          MvPolynomial.eval ![1 - (k : ℤ), 0] G.cycleMatroid.tuttePoly =
        (-1 : ℤ) ^ G.cycleMatroid.rank * (graphColoringCount G k : ℤ) := by
  intro n
  induction n with
  | zero =>
    intro α β G _ _ _ hn k
    have hE0 : E(G) = ∅ := (Set.ncard_eq_zero (Set.toFinite E(G))).mp hn
    have hcomp : G.componentCount = V(G).ncard := by
      conv_lhs => rw [Graph.edgeSet_eq_empty.mp hE0]
      exact Graph.componentCount_noEdge V(G)
    have hM0 : G.cycleMatroid = emptyOn β :=
      Matroid.ground_eq_empty_iff.mp (by rw [Graph.cycleMatroid_ground, hE0])
    have hr0 : G.cycleMatroid.rank = 0 := by
      rw [hM0, ← Matroid.rk_ground, Matroid.emptyOn_ground, Matroid.rk_empty]
    have hT1 : G.cycleMatroid.tuttePoly = 1 := by rw [hM0, Matroid.emptyOn_tuttePoly]
    have hcol := graphColoringCount_of_edgeSet_eq_empty G hE0 k
    rw [hcomp, hT1, map_one, mul_one, hr0, pow_zero, one_mul, hcol, Nat.cast_pow]
  | succ n ih =>
    intro α β G hV hE hloop hn k
    obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (by omega : E(G).ncard ≠ 0)
    obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet he
    let G' := G.deleteEdges {e}
    let H := G.contractEdges {e}
    have hV' : Finite V(G') := by rw [Graph.vertexSet_deleteEdges]; exact hV
    have hE' : Finite E(G') :=
      ((Set.toFinite E(G)).subset Graph.deleteEdges_le.edgeSet_mono).to_subtype
    have hloop' : G'.Loopless :=
      ⟨fun f x hf ↦ hloop.not_isLoopAt f x hf.1⟩
    have hcard' : E(G').ncard = n := by
      have hstep := Set.ncard_sdiff_singleton_add_one he (Set.toFinite E(G))
      rw [show E(G') = E(G) \ {e} from Graph.edgeSet_deleteEdges G {e}]; omega
    have hM' : G'.cycleMatroid = G.cycleMatroid ＼ {e} := Graph.cycleMatroid_deleteEdges G {e}
    have hMH : H.cycleMatroid = G.cycleMatroid ／ {e} := Graph.cycleMatroid_contractEdges G {e}
    have hnotloop : ¬ G.cycleMatroid.IsLoop e := by
      rw [Graph.cycleMatroid_isLoop_iff_exists_isLoopAt]
      rintro ⟨x, hx⟩; exact hloop.not_isLoopAt e x hx
    have hnonloop : G.cycleMatroid.IsNonloop e :=
      Matroid.isNonloop_of_not_isLoop (by rw [Graph.cycleMatroid_ground]; exact he) hnotloop
    have hrank_H : H.cycleMatroid.rank + 1 = G.cycleMatroid.rank := by
      rw [hMH]; exact hnonloop.contractElem_rank_add_one_eq
    have hcomp_H : H.componentCount = G.componentCount := componentCount_contractEdges G {e}
    have hrank_sum : G'.cycleMatroid.rank + G'.componentCount =
        G.cycleMatroid.rank + G.componentCount := by
      have h1 := @Graph.cycleMatroid_rank_add_componentCount _ _ G' hV'
      rw [Graph.vertexSet_deleteEdges] at h1
      exact h1.trans G.cycleMatroid_rank_add_componentCount.symm
    by_cases hpar : ∃ f : β, f ≠ e ∧ G.IsLink f u v
    · obtain ⟨f, hfe, hfu⟩ := hpar
      have hnotbr : ¬ G.IsBridge e := huv.not_isBridge_of_isLink_of_ne hfu hfe
      have hnotcol : ¬ G.cycleMatroid.IsColoop e := by rwa [Graph.cycleMatroid_isColoop_iff]
      have hcomp' : G'.componentCount = G.componentCount :=
        Graph.componentCount_deleteEdges_of_not_isBridge hnotbr
      have hrank' : G'.cycleMatroid.rank = G.cycleMatroid.rank := by omega
      have hfloop : H.IsLoopAt f (G.contractProj {e} u) := by
        rw [← Graph.isLink_self_iff, Graph.contractEdges_isLink]
        have hproj : G.contractProj {e} u = G.contractProj {e} v :=
          (G.contractProj_eq_iff_reachable_restrict huv.left_mem).mpr
            (Graph.IsLink.reachable (e := e) ⟨rfl, huv⟩)
        exact ⟨u, v, hfu, hfe, rfl, hproj.symm⟩
      have hmfloop : H.cycleMatroid.IsLoop f :=
        Graph.cycleMatroid_isLoop_iff_exists_isLoopAt.mpr ⟨_, hfloop⟩
      have : Finite E(H) := by
        rw [Graph.edgeSet_contractEdges]; exact (Set.toFinite E(G)).sdiff.to_subtype
      have : H.cycleMatroid.Finite := Graph.instFiniteCycleMatroid H
      have heval_H : MvPolynomial.eval ![1 - (k : ℤ), 0] H.cycleMatroid.tuttePoly = 0 := by
        rw [hmfloop.tuttePoly_eq, map_mul, MvPolynomial.eval_X]; simp
      have hT : MvPolynomial.eval ![1 - (k : ℤ), 0] G.cycleMatroid.tuttePoly =
          MvPolynomial.eval ![1 - (k : ℤ), 0] G'.cycleMatroid.tuttePoly := by
        rw [G.cycleMatroid.tuttePoly_eq_add_of_not_isLoop_of_not_isColoop
            (by rw [Graph.cycleMatroid_ground]; exact he) hnotloop hnotcol,
          ← hM', ← hMH, map_add, heval_H, add_zero]
      have hcol_eq : graphColoringCount G' k = graphColoringCount G k :=
        graphColoringCount_deleteEdges_eq_of_parallel hfe huv hfu k
      have ih' := @ih _ _ G' hV' hE' hloop' hcard' k
      rw [← hT, hcomp', hrank', hcol_eq] at ih'
      exact ih'
    · have hVH : Finite V(H) := by
        rw [Graph.vertexSet_contractEdges]
        exact ((Set.toFinite V(G)).image (G.contractProj {e})).to_subtype
      have hEH : Finite E(H) := by
        rw [Graph.edgeSet_contractEdges]; exact (Set.toFinite E(G)).sdiff.to_subtype
      have hloop_H : H.Loopless := by
        refine ⟨fun f a ha ↦ ?_⟩
        rw [← Graph.isLink_self_iff, Graph.contractEdges_isLink] at ha
        obtain ⟨x, y, hxy, hfe, hxa, hya⟩ := ha
        have hne_xy : x ≠ y := fun h ↦ hloop.not_isLoopAt f x (h ▸ hxy)
        have hreach :=
          (G.contractProj_eq_iff_reachable_restrict hxy.left_mem).mp (hxa.trans hya.symm)
        rcases reachable_restrict_singleton_elim huv hreach with
          rfl | ⟨rfl | rfl, rfl | rfl⟩
        · exact hne_xy rfl
        · exact hne_xy rfl
        · exact hpar ⟨f, hfe, hxy⟩
        · exact hpar ⟨f, hfe, hxy.symm⟩
        · exact hne_xy rfl
      have hcard_H : E(H).ncard = n := by
        have hstep := Set.ncard_sdiff_singleton_add_one he (Set.toFinite E(G))
        rw [show E(H) = E(G) \ {e} from Graph.edgeSet_contractEdges G {e}]; omega
      have hcol_dc : (graphColoringCount G' k : ℤ) =
          (graphColoringCount G k : ℤ) + (graphColoringCount H k : ℤ) := by
        exact_mod_cast graphColoringCount_deleteEdges_eq_add_contractEdges G he k
      have ih' := @ih _ _ G' hV' hE' hloop' hcard' k
      have ihH := @ih _ _ H hVH hEH hloop_H hcard_H k
      have hpow_G : (-1 : ℤ) ^ G.cycleMatroid.rank = - ((-1 : ℤ) ^ H.cycleMatroid.rank) := by
        rw [← hrank_H, pow_succ]; ring
      by_cases hbr : G.IsBridge e
      · have hcoloop : G.cycleMatroid.IsColoop e := Graph.cycleMatroid_isColoop_iff.mpr hbr
        have hcomp' : G'.componentCount = G.componentCount + 1 := hbr.componentCount_deleteEdges
        have hGH : G'.cycleMatroid = H.cycleMatroid := by
          rw [hM', hMH, Matroid.contract_eq_delete_of_subset_coloops
            (Set.singleton_subset_iff.mpr hcoloop)]
        have hT : MvPolynomial.eval ![1 - (k : ℤ), 0] G.cycleMatroid.tuttePoly =
            (1 - (k : ℤ)) * MvPolynomial.eval ![1 - (k : ℤ), 0] H.cycleMatroid.tuttePoly := by
          rw [hcoloop.tuttePoly_eq, ← hMH, map_mul, MvPolynomial.eval_X]; rfl
        have hrank_eq : G'.cycleMatroid.rank = H.cycleMatroid.rank := by omega
        calc (k : ℤ) ^ G.componentCount *
              MvPolynomial.eval ![1 - (k : ℤ), 0] G.cycleMatroid.tuttePoly
            = (k : ℤ) ^ H.componentCount *
                MvPolynomial.eval ![1 - (k : ℤ), 0] H.cycleMatroid.tuttePoly -
              (k : ℤ) ^ G'.componentCount *
                MvPolynomial.eval ![1 - (k : ℤ), 0] G'.cycleMatroid.tuttePoly := by
                rw [hT, hcomp_H, hcomp', hGH, pow_succ]; ring
          _ = (-1 : ℤ) ^ H.cycleMatroid.rank * (graphColoringCount H k : ℤ) -
              (-1 : ℤ) ^ G'.cycleMatroid.rank * (graphColoringCount G' k : ℤ) := by rw [ihH, ih']
          _ = (-1 : ℤ) ^ G.cycleMatroid.rank * (graphColoringCount G k : ℤ) := by
                rw [hrank_eq, hpow_G, hcol_dc]; ring
      · have hnotcol : ¬ G.cycleMatroid.IsColoop e := by rwa [Graph.cycleMatroid_isColoop_iff]
        have hcomp' : G'.componentCount = G.componentCount :=
          Graph.componentCount_deleteEdges_of_not_isBridge hbr
        have hrank' : G'.cycleMatroid.rank = G.cycleMatroid.rank := by omega
        have hT : MvPolynomial.eval ![1 - (k : ℤ), 0] G.cycleMatroid.tuttePoly =
            MvPolynomial.eval ![1 - (k : ℤ), 0] G'.cycleMatroid.tuttePoly +
              MvPolynomial.eval ![1 - (k : ℤ), 0] H.cycleMatroid.tuttePoly := by
          rw [G.cycleMatroid.tuttePoly_eq_add_of_not_isLoop_of_not_isColoop
              (by rw [Graph.cycleMatroid_ground]; exact he) hnotloop hnotcol,
            ← hM', ← hMH, map_add]
        calc (k : ℤ) ^ G.componentCount *
              MvPolynomial.eval ![1 - (k : ℤ), 0] G.cycleMatroid.tuttePoly
            = (k : ℤ) ^ G'.componentCount *
                MvPolynomial.eval ![1 - (k : ℤ), 0] G'.cycleMatroid.tuttePoly +
              (k : ℤ) ^ H.componentCount *
                MvPolynomial.eval ![1 - (k : ℤ), 0] H.cycleMatroid.tuttePoly := by
                rw [hT, hcomp', hcomp_H]; ring
          _ = (-1 : ℤ) ^ G'.cycleMatroid.rank * (graphColoringCount G' k : ℤ) +
              (-1 : ℤ) ^ H.cycleMatroid.rank * (graphColoringCount H k : ℤ) := by rw [ih', ihH]
          _ = (-1 : ℤ) ^ G.cycleMatroid.rank * (graphColoringCount G k : ℤ) := by
                rw [hrank', hpow_G, hcol_dc]; ring

/-- Theorem `thm:Tuttecolourings`: for any finite loopless multigraph `G` and `k : ℕ`,
`k^{p_0(G)} T_{M(G)}(1 - k, 0) = (-1)^{r(M(G))} χ_G(k)`. -/
theorem thm_tuttePoly_colourings {α β : Type*} (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (hloop : G.Loopless) (k : ℕ) :
    (k : ℤ) ^ G.componentCount * MvPolynomial.eval ![1 - (k : ℤ), 0] G.cycleMatroid.tuttePoly =
      (-1 : ℤ) ^ G.cycleMatroid.rank * (graphColoringCount G k : ℤ) :=
  tuttePoly_colourings_aux E(G).ncard G hloop rfl k

/-! ### 4. Welsh's Circuit Symmetric-Difference Criterion for Binary Matroids -/

private def CircuitSymmDiff {α : Type*} (M : Matroid α) : Prop :=
  ∀ C₁ C₂ : Set α, M.IsCircuit C₁ → M.IsCircuit C₂ → C₁ ≠ C₂ →
    ∃ C, M.IsCircuit C ∧ C ⊆ symmDiff C₁ C₂

private lemma CircuitSymmDiff.iso {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) (hM : CircuitSymmDiff M) : CircuitSymmDiff N := by
  intro D₁ D₂ hD₁ hD₂ hne
  let C₁ := e.symm.image D₁
  let C₂ := e.symm.image D₂
  have hC₁ : M.IsCircuit C₁ := (e.symm.isCircuit_image_iff hD₁.subset_ground).mpr hD₁
  have hC₂ : M.IsCircuit C₂ := (e.symm.isCircuit_image_iff hD₂.subset_ground).mpr hD₂
  have hCne : C₁ ≠ C₂ := fun hEq ↦ hne <| by
    rw [← e.image_symm_image hD₁.subset_ground, ← e.image_symm_image hD₂.subset_ground]
    exact congrArg e.image hEq
  obtain ⟨C, hC, hCsub⟩ := hM C₁ C₂ hC₁ hC₂ hCne
  refine ⟨e.image C, (e.isCircuit_image_iff hC.subset_ground).mpr hC, ?_⟩
  calc e.image C ⊆ e.image (symmDiff C₁ C₂) := e.image_mono hCsub
    _ = e.image C₁ \ e.image C₂ ∪ (e.image C₂ \ e.image C₁) := by
      rw [symmDiff_def, e.image_union, e.image_sdiff, e.image_sdiff]
    _ = symmDiff D₁ D₂ := by
      rw [e.image_symm_image hD₁.subset_ground, e.image_symm_image hD₂.subset_ground,
        ← symmDiff_def]

private lemma CircuitSymmDiff.delete {α : Type*} {M : Matroid α}
    (hM : CircuitSymmDiff M) (D : Set α) : CircuitSymmDiff (M ＼ D) := by
  intro C₁ C₂ hC₁ hC₂ hne
  rw [Matroid.delete_isCircuit_iff] at hC₁ hC₂
  obtain ⟨C, hC, hCsub⟩ := hM C₁ C₂ hC₁.1 hC₂.1 hne
  refine ⟨C, Matroid.delete_isCircuit_iff.mpr ⟨hC, Set.disjoint_left.mpr fun x hxC hxD ↦ ?_⟩,
    hCsub⟩
  rcases Set.mem_symmDiff.mp (hCsub hxC) with ⟨hx₁, _⟩ | ⟨hx₂, _⟩
  · exact Set.disjoint_left.mp hC₁.2 hx₁ hxD
  · exact Set.disjoint_left.mp hC₂.2 hx₂ hxD

private lemma CircuitSymmDiff.contract_singleton {α : Type*} {M : Matroid α}
    (hM : CircuitSymmDiff M) (e : α) : CircuitSymmDiff (M ／ {e}) := by
  intro C₁ C₂ hC₁ hC₂ hne
  obtain ⟨C₁', hC₁', rfl⟩ := hC₁.exists_isCircuit_sdiff_eq_of_contract
  obtain ⟨C₂', hC₂', rfl⟩ := hC₂.exists_isCircuit_sdiff_eq_of_contract
  obtain ⟨C₀, hC₀, hC₀sub⟩ := hM C₁' C₂' hC₁' hC₂' (fun h ↦ hne (congrArg (· \ {e}) h))
  have hne_sdiff : (C₀ \ {e}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hC₀_eq : C₀ = {e} := Set.Subset.antisymm hemp (Set.singleton_subset_iff.mpr (by
      obtain ⟨x, hx⟩ := hC₀.nonempty
      exact (Set.mem_singleton_iff.mp (hemp hx)) ▸ hx))
    rcases Set.mem_symmDiff.mp (hC₀sub (hC₀_eq ▸ Set.mem_singleton e)) with ⟨he₁, _⟩ | ⟨he₂, _⟩
    · have heq := hC₀.eq_of_subset_isCircuit hC₁' (hC₀_eq ▸ Set.singleton_subset_iff.mpr he₁)
      exact hC₁.nonempty.ne_empty (by rw [← heq, hC₀_eq, Set.sdiff_self])
    · have heq := hC₀.eq_of_subset_isCircuit hC₂' (hC₀_eq ▸ Set.singleton_subset_iff.mpr he₂)
      exact hC₂.nonempty.ne_empty (by rw [← heq, hC₀_eq, Set.sdiff_self])
  obtain ⟨C, hCC₀, hC⟩ := hC₀.exists_subset_contract_isCircuit hne_sdiff
  refine ⟨C, hC, hCC₀.trans fun x ⟨hx₀, hxe⟩ ↦ ?_⟩
  rw [Set.mem_symmDiff]
  rcases Set.mem_symmDiff.mp (hC₀sub hx₀) with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · exact Or.inl ⟨⟨h1, hxe⟩, fun h ↦ h2 h.1⟩
  · exact Or.inr ⟨⟨h2, hxe⟩, fun h ↦ h1 h.1⟩

private lemma CircuitSymmDiff.contract {α : Type*} {M : Matroid α} [M.Finite]
    (hM : CircuitSymmDiff M) (C : Set α) : CircuitSymmDiff (M ／ C) := by
  classical
  rw [← M.contract_inter_ground_eq C]
  have hfin : (C ∩ M.E).Finite := M.ground_finite.inter_of_right C
  rw [← hfin.coe_toFinset]
  induction hfin.toFinset using Finset.induction_on with
  | empty => simpa using hM
  | @insert e S _ ih =>
    rw [Finset.coe_insert, Set.insert_eq, Set.union_comm, ← Matroid.contract_contract]
    exact ih.contract_singleton e

private lemma CircuitSymmDiff.minor {α : Type*} {M N : Matroid α} [M.Finite]
    (hNM : N ≤m M) (hM : CircuitSymmDiff M) : CircuitSymmDiff N := by
  obtain ⟨C, D, -, -, -, rfl⟩ := hNM.exists_eq_contract_delete_disjoint
  exact (hM.contract C).delete D

private lemma not_circuitSymmDiff_unif_two_four : ¬ CircuitSymmDiff (unif 2 4) := by
  intro h
  let C₁ : Set (Fin 4) := {0, 1, 2}
  let C₂ : Set (Fin 4) := {0, 2, 3}
  have hC₁ : (unif 2 4).IsCircuit C₁ := by
    rw [Matroid.unif_isCircuit_iff, Set.encard_insert_of_notMem (by decide),
      Set.encard_pair (by decide)]
    rfl
  have hC₂ : (unif 2 4).IsCircuit C₂ := by
    rw [Matroid.unif_isCircuit_iff, Set.encard_insert_of_notMem (by decide),
      Set.encard_pair (by decide)]
    rfl
  have hne : C₁ ≠ C₂ := fun hEq ↦ by
    have : (1 : Fin 4) ∈ C₂ := hEq ▸ by simp [C₁]
    simp [C₂] at this
  obtain ⟨C, hC, hCsub⟩ := h C₁ C₂ hC₁ hC₂ hne
  have hsub13 : symmDiff C₁ C₂ ⊆ ({1, 3} : Set (Fin 4)) := by
    intro x hx; fin_cases x <;> simp_all [C₁, C₂, Set.mem_symmDiff]
  have hle2 : C.encard ≤ (2 : ℕ∞) :=
    (Set.encard_le_encard hCsub).trans
      ((Set.encard_le_encard hsub13).trans (Set.encard_pair (by decide)).le)
  rw [Matroid.unif_isCircuit_iff.mp hC] at hle2
  exact absurd hle2 (by decide)

/-- Welsh's binary matroid criterion (cited in Section 4.2, L1122): a finite matroid `M` is
binary iff the symmetric difference of any two distinct circuits of `M` contains a circuit. -/
theorem isBinary_iff_forall_isCircuit_symmDiff {α : Type*} {M : Matroid α} [M.Finite] :
    M.IsBinary ↔
      ∀ C₁ C₂ : Set α, M.IsCircuit C₁ → M.IsCircuit C₂ → C₁ ≠ C₂ →
        ∃ C, M.IsCircuit C ∧ C ⊆ symmDiff C₁ C₂ := by
  refine ⟨fun hbin C₁ C₂ hC₁ hC₂ hne ↦ ?_,
    fun h ↦ Matroid.isBinary_of_not_hasIsoMinor_unif_two_four fun hminor ↦ ?_⟩
  · obtain ⟨𝒜, -, h𝒜C, -, h𝒜U⟩ := hbin.exists_disjoint_isCircuit_union_eq_symmDiff hC₁ hC₂
    obtain ⟨C, hC𝒜, -⟩ := (Set.nonempty_sUnion).mp
      (h𝒜U.symm ▸ Set.nonempty_iff_ne_empty.mpr (symmDiff_eq_empty.not.mpr hne))
    exact ⟨C, h𝒜C C hC𝒜, (Set.subset_sUnion_of_mem hC𝒜).trans h𝒜U.le⟩
  · obtain ⟨M', hM'le, ⟨e⟩⟩ := hminor
    exact not_circuitSymmDiff_unif_two_four ((CircuitSymmDiff.minor hM'le h).iso e)

end Papers.arxiv_2409_14528
