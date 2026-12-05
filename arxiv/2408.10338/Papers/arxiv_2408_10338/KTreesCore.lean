module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Samir Datta, Salman Faris, Asif
   Khan, "Revisiting Tree Canonization using polynomials", arXiv:2408.10338,
   https://arxiv.org/abs/2408.10338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.KTree.Defs
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Structural Theory of Canonical `k`-Tree Decompositions and `(k + 1)`-Colourings (§4.2)

This module formalizes the structural graph-theoretic core of Section 4.2 (`main.tex:566-688`):

* **Case-1 Source Note Witness (`kTreeCliqueTree_isEmpty_of_card_eq_k`)**: for `G = K_k`, the clique
  family `M` of `main.tex:575-577` is empty (no `(k + 1)`-cliques and no `k`-cliques with
  `kCliqueDegree ≥ 2`), so the tree decomposition and unique-centre claims of Lemma 9 require
  `k + 1 ≤ Nat.card V` (while `K_k` is the unique `k`-vertex `k`-tree by
  `IsInductiveKTree.eq_top_of_card_eq`).
* **Lemma 9 (`ADKK12`, `main.tex:584-588`)**: for every `k`-tree `G` with `k + 1 ≤ Nat.card V`,
  `kTreeCliqueTree G k` is a tree (`kTreeCliqueTree_isTree`), gives a width-`k` tree decomposition
  of `G` (`kTreeCliqueTree_isTreeDecomposition`), and has a unique centre minimizing eccentricity
  (`kTreeCliqueTree_existsUnique_center`).
* **Lemma 10 (`main.tex:647-676`)**: every proper `(k + 1)`-colouring of the unique centre `R` of
  `𝒯` extends uniquely to a proper `(k + 1)`-colouring `kTreeExtendColor` of `G`
  (`kTreeExtendColor_isProper`, `kTreeExtendColor_unique`, `kTreeExtendColor_iso_invariant`).
* **Complete Invariant for Theorem 4 (`kTree_iso_iff_exists_coloring_treeIso`)**: two `k`-trees
  with `k + 1 ≤ Nat.card V` are isomorphic iff there exist proper `(k + 1)`-colourings of their
  unique centres yielding rooted label-preserving isomorphic trees `𝒯_{col}`.
-/

public section

namespace Papers.arxiv_2408_10338

open SimpleGraph Set

/-! ### Part 1: The Canonical Clique-Incidence Graph `𝒯` and the `K_k` Case-1 Witness -/

/-- Node set `M` of the canonical clique-incidence tree `𝒯` (`main.tex:575-577`): all
`(k + 1)`-cliques of `G`, together with all `k`-cliques contained in at least two `(k + 1)`-cliques
(`2 ≤ G.kCliqueDegree S`). -/
@[expose]
def KTreeNode {V : Type*} (G : SimpleGraph V) (k : ℕ) : Type _ :=
  {S : Set V // G.IsClique S ∧ S.Finite ∧
    (S.ncard = k + 1 ∨ (S.ncard = k ∧ 2 ≤ G.kCliqueDegree S))}

/-- The canonical clique-incidence graph `𝒯` on `KTreeNode G k` (`main.tex:577-580`): two nodes
are adjacent iff one is a `k`-clique contained in the other `(k + 1)`-clique. -/
@[expose]
def kTreeCliqueTree {V : Type*} (G : SimpleGraph V) (k : ℕ) : SimpleGraph (KTreeNode G k) where
  Adj M₁ M₂ :=
    (M₁.1.ncard = k ∧ M₂.1.ncard = k + 1 ∧ M₁.1 ⊆ M₂.1) ∨
    (M₂.1.ncard = k ∧ M₁.1.ncard = k + 1 ∧ M₂.1 ⊆ M₁.1)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun M h => by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega⟩

/-- Adjacency characterization in `kTreeCliqueTree G k`. -/
theorem kTreeCliqueTree_adj {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (M₁ M₂ : KTreeNode G k) :
    (kTreeCliqueTree G k).Adj M₁ M₂ ↔
      (M₁.1.ncard = k ∧ M₂.1.ncard = k + 1 ∧ M₁.1 ⊆ M₂.1) ∨
      (M₂.1.ncard = k ∧ M₁.1.ncard = k + 1 ∧ M₂.1 ⊆ M₁.1) := by
  rfl

/-- **Case-1 Source Note Witness (Lemma 9, `main.tex:567, 575-588`)**:
For `G = K_k` (`1 ≤ k`), `G` is a `k`-tree (`IsInductiveKTree.top`), yet `KTreeNode G k` is empty
(so `𝒯` has no vertices, is not a tree, and has no centre). -/
theorem kTreeCliqueTree_isEmpty_of_card_eq_k {k : ℕ} (hk : 1 ≤ k) :
    (⊤ : SimpleGraph (Fin k)).IsInductiveKTree k ∧
      IsEmpty (KTreeNode (⊤ : SimpleGraph (Fin k)) k) := by
  refine ⟨isKTree_top hk (by simp), ⟨fun ⟨S, _, hfin, hcase⟩ => ?_⟩⟩
  have hle : S.ncard ≤ k := by
    have h1 := Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite _)
    simpa [Set.ncard_univ] using h1
  rcases hcase with h1 | ⟨hkS, hdeg⟩
  · omega
  · have huniv : S = Set.univ :=
      Set.eq_of_subset_of_ncard_le (Set.subset_univ S) (by simp [Set.ncard_univ,
        hkS]) (Set.toFinite _)
    have hdeg0 : (⊤ : SimpleGraph (Fin k)).kCliqueDegree S = 0 := by
      rw [kCliqueDegree_def, Nat.card_eq_zero]
      left
      exact ⟨fun ⟨v, hv, _⟩ => hv (huniv ▸ Set.mem_univ v)⟩
    omega

/-- Any graph isomorphism `φ : G₁ ≃g G₂` induces a canonical isomorphism of clique-incidence trees
`kTreeCliqueTree G₁ k ≃g kTreeCliqueTree G₂ k`. -/
def kTreeCliqueTreeIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (k : ℕ) (φ : G₁ ≃g G₂) : kTreeCliqueTree G₁ k ≃g kTreeCliqueTree G₂ k where
  toEquiv :=
    { toFun := fun ⟨S, hcl, hfin, hcase⟩ =>
        ⟨φ '' S,
         by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
            exact φ.map_rel_iff.mpr (hcl ha hb (φ.injective.ne_iff.mp hab)),
         hfin.image _,
         by rw [Set.ncard_image_of_injective S φ.injective, ← φ.kCliqueDegree_congr S]
            exact hcase⟩
      invFun := fun ⟨S, hcl, hfin, hcase⟩ =>
        ⟨φ.symm '' S,
         by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
            exact φ.symm.map_rel_iff.mpr (hcl ha hb (φ.symm.injective.ne_iff.mp hab)),
         hfin.image _,
         by rw [Set.ncard_image_of_injective S φ.symm.injective, ← φ.symm.kCliqueDegree_congr S]
            exact hcase⟩
      left_inv := fun ⟨S, _⟩ => Subtype.ext (by ext x; simp)
      right_inv := fun ⟨S, _⟩ => Subtype.ext (by ext x; simp) }
  map_rel_iff' := by
    rintro ⟨S₁, _⟩ ⟨S₂, _⟩
    simp only [kTreeCliqueTree, Equiv.coe_fn_mk, Set.ncard_image_of_injective _ φ.injective,
      Set.image_subset_image_iff φ.injective]

/-- The underlying clique of `kTreeCliqueTreeIso k φ M` is the image `φ '' M.1`. -/
theorem kTreeCliqueTreeIso_apply_val {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (k : ℕ) (φ : G₁ ≃g G₂) (M : KTreeNode G₁ k) :
    (kTreeCliqueTreeIso k φ M).1 = φ '' M.1 := by
  rfl

/-! ### Part 2: General Tree Centre Uniqueness for Even-Diameter / Bipartite Leaf-Aligned Trees -/

/-- Eccentricity of a vertex `u` in a finite connected graph `T`: `max_w T.dist u w`. -/
@[expose]
noncomputable def graphEccentricity {I : Type*} [Fintype I] (T : SimpleGraph I) (u : I) : ℕ :=
  Finset.univ.sup (fun w => T.dist u w)

/-- Formula for `graphEccentricity T u`. -/
theorem graphEccentricity_eq_sup {I : Type*} [Fintype I] (T : SimpleGraph I) (u : I) :
    graphEccentricity T u = Finset.univ.sup (fun w => T.dist u w) := by
  rfl

/-- A vertex `u` is a *centre* of a finite graph `T` if it minimizes `graphEccentricity T`. -/
@[expose]
def IsGraphCenter {I : Type*} [Fintype I] (T : SimpleGraph I) (u : I) : Prop :=
  ∀ w : I, graphEccentricity T u ≤ graphEccentricity T w

theorem graphEccentricity_iso_congr {I J : Type*} [Fintype I] [Fintype J]
    {T₁ : SimpleGraph I} {T₂ : SimpleGraph J} (e : T₁ ≃g T₂) (u : I) :
    graphEccentricity T₂ (e u) = graphEccentricity T₁ u := by
  unfold graphEccentricity
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun w _ => ?_
    have h1 : T₂.dist (e u) w = T₁.dist u (e.symm w) := by
      rw [← e.dist_eq u (e.symm w), e.apply_symm_apply]
    rw [h1]; exact Finset.le_sup (f := fun x => T₁.dist u x) (Finset.mem_univ _)
  · refine Finset.sup_le fun w _ => ?_
    rw [← e.dist_eq u w]
    exact Finset.le_sup (f := fun x => T₂.dist (e u) x) (Finset.mem_univ (e w))

theorem isGraphCenter_iso_iff {I J : Type*} [Fintype I] [Fintype J]
    {T₁ : SimpleGraph I} {T₂ : SimpleGraph J} (e : T₁ ≃g T₂) (u : I) :
    IsGraphCenter T₂ (e u) ↔ IsGraphCenter T₁ u := by
  simp only [IsGraphCenter, graphEccentricity_iso_congr]
  constructor
  · intro h w; have := h (e w); rwa [graphEccentricity_iso_congr e] at this
  · intro h w; have := h (e.symm w)
    rw [← graphEccentricity_iso_congr e (e.symm w), e.apply_symm_apply] at this
    exact this

private theorem dist_eq_of_mem_uniquePath {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {a b c : I} (hc : c ∈ (hT.uniquePath a b).support) :
    T.dist a c + T.dist c b = T.dist a b :=
  hT.dist_add_dist_eq_of_mem_uniquePath_support hc

private theorem dist_uniquePath_getVert {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    (a b : I) : ∀ i ≤ (hT.uniquePath a b).length,
    T.dist a ((hT.uniquePath a b).getVert i) = i := by
  classical
  have hwalk : ∀ {x y : I} (p : T.Walk x y), p.IsPath →
      ∀ i ≤ p.length, T.dist x (p.getVert i) = i := by
    intro x y p hp i hi
    induction p generalizing i with
    | nil =>
      obtain rfl : i = 0 := by simpa using hi
      simp
    | @cons u v w huv q ih =>
      cases i with
      | zero => simp
      | succ i =>
        simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.length_cons] at hi ⊢
        have hq_path : q.IsPath := hp.of_cons
        have hmem_uv : v ∈ (hT.uniquePath u (q.getVert i)).support := by
          have hmem_q : q.getVert i ∈ q.support := q.getVert_mem_support i
          have hp_take :
              (SimpleGraph.Walk.cons huv (q.takeUntil (q.getVert i) hmem_q)).IsPath := by
            rw [SimpleGraph.Walk.cons_isPath_iff]
            refine ⟨hq_path.takeUntil hmem_q, fun hu => ?_⟩
            have hu_not : u ∉ q.support := ((SimpleGraph.Walk.cons_isPath_iff huv q).mp hp).2
            exact hu_not (SimpleGraph.Walk.support_takeUntil_subset_support q hmem_q hu)
          rw [← hT.uniquePath_eq_of_isPath hp_take]
          exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
        have hsum := hT.dist_add_dist_eq_of_mem_uniquePath_support hmem_uv
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr huv, ih hq_path i (by omega)] at hsum
        omega
  exact hwalk (hT.uniquePath a b) (hT.uniquePath_isPath a b)

private theorem dist_uniquePath_getVert_getVert {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    (a b : I) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ (hT.uniquePath a b).length) :
    T.dist ((hT.uniquePath a b).getVert i) ((hT.uniquePath a b).getVert j) = j - i := by
  set p := hT.uniquePath a b
  set u := p.getVert i
  set v := p.getVert j
  have hv_mem : v ∈ p.support := p.getVert_mem_support j
  have hsplit := hT.uniquePath_append_of_mem_support hv_mem
  have hlen_av : (hT.uniquePath a v).length = j := by
    rw [hT.uniquePath_length_eq_dist, dist_uniquePath_getVert hT a b j hj]
  have hu_eq : (hT.uniquePath a v).getVert i = u := by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rw [← hlen_av, SimpleGraph.Walk.getVert_length]
    · have h1 := SimpleGraph.Walk.getVert_append (hT.uniquePath a v) (hT.uniquePath v b) i
      rw [hsplit] at h1
      simp only [hlen_av, hlt, ↓reduceIte] at h1
      exact h1.symm
  have hu_mem : u ∈ (hT.uniquePath a v).support :=
    hu_eq ▸ (hT.uniquePath a v).getVert_mem_support i
  have hsum := hT.dist_add_dist_eq_of_mem_uniquePath_support hu_mem
  rw [dist_uniquePath_getVert hT a b i (hij.trans hj), dist_uniquePath_getVert hT a b j hj] at hsum
  omega

/-- In any tree, for any vertices `a, b, x`, the vertex `m` of `uniquePath a b` closest to `x`
satisfies `T.dist x a = T.dist x m + T.dist m a` and `T.dist x b = T.dist x m + T.dist m b`. -/
private theorem exists_proj_on_uniquePath {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    (a b x : I) :
    ∃ m ∈ (hT.uniquePath a b).support,
      T.dist x a = T.dist x m + T.dist m a ∧ T.dist x b = T.dist x m + T.dist m b := by
  classical
  let p := hT.uniquePath x a
  have ha_mem : a ∈ (hT.uniquePath a b).support := SimpleGraph.Walk.start_mem_support _
  have hex : ∃ i ≤ p.length, p.getVert i ∈ (hT.uniquePath a b).support :=
    ⟨p.length, le_rfl, by rw [p.getVert_length]; exact ha_mem⟩
  let i₀ := Nat.find hex
  have hi₀_spec : i₀ ≤ p.length ∧ p.getVert i₀ ∈ (hT.uniquePath a b).support := Nat.find_spec hex
  let m := p.getVert i₀
  have hm_ab : m ∈ (hT.uniquePath a b).support := hi₀_spec.2
  have hm_xa : m ∈ p.support := p.getVert_mem_support i₀
  have hxa : T.dist x m + T.dist m a = T.dist x a := dist_eq_of_mem_uniquePath hT hm_xa
  have hxm_disj : ∀ z ∈ (hT.uniquePath x m).support, z ≠ m → z ∉ (hT.uniquePath m b).support := by
    intro z hzm hzne hzmb
    have hzx : z ∈ p.support := by
      have h1 := dist_eq_of_mem_uniquePath hT hzm
      have h2 := dist_eq_of_mem_uniquePath hT hm_xa
      have htri := hT.connected.dist_triangle (u := z) (v := m) (w := a)
      have htri2 := hT.connected.dist_triangle (u := x) (v := z) (w := a)
      have hza : T.dist x z + T.dist z a = T.dist x a := by omega
      exact (hT.isAncestor_def _ _ _).mp ((hT.isAncestor_iff_dist_add_dist_eq).mpr hza)
    obtain ⟨j, hjget, hjle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hzx
    have hdist_xm : T.dist x m = i₀ := dist_uniquePath_getVert hT x a i₀ hi₀_spec.1
    have hdist_xz : T.dist x z = j := by
      rw [← hjget]; exact dist_uniquePath_getVert hT x a j hjle
    have hdzm_pos : 0 < T.dist z m :=
      Nat.pos_of_ne_zero fun h0 => hzne (hT.connected.dist_eq_zero_iff.mp h0)
    have h1 := dist_eq_of_mem_uniquePath hT hzm
    have hjlt : j < i₀ := by omega
    have hz_ab : z ∈ (hT.uniquePath a b).support := by
      have hmb := dist_eq_of_mem_uniquePath hT hzmb
      have hmab := dist_eq_of_mem_uniquePath hT hm_ab
      have htri := hT.connected.dist_triangle (u := a) (v := m) (w := z)
      have htri2 := hT.connected.dist_triangle (u := a) (v := z) (w := b)
      have hzab : T.dist a z + T.dist z b = T.dist a b := by omega
      exact (hT.isAncestor_def _ _ _).mp ((hT.isAncestor_iff_dist_add_dist_eq).mpr hzab)
    exact Nat.find_min hex hjlt ⟨hjle, hjget ▸ hz_ab⟩
  have hxb : T.dist x m + T.dist m b = T.dist x b := by
    have hpath : (hT.uniquePath x m).append (hT.uniquePath m b) = hT.uniquePath x b := by
      apply hT.uniquePath_eq_of_isPath
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
      refine ⟨(hT.uniquePath_isPath x m).support_nodup,
        ((hT.uniquePath_isPath m b).support_nodup.tail), fun z hz w hw hzw => ?_⟩
      subst hzw
      have hw_mem : z ∈ (hT.uniquePath m b).support := List.mem_of_mem_tail hw
      have hzne : z ≠ m := fun heq => by
        subst heq
        cases hsup : (hT.uniquePath m b).support with
        | nil => exact SimpleGraph.Walk.support_ne_nil _ hsup
        | cons hd tl =>
          have hhd : hd = m := by
            have := SimpleGraph.Walk.head_support (hT.uniquePath m b)
            simp only [hsup, List.head_cons] at this; exact this
          rw [hsup, hhd] at hw
          have hnd := (hT.uniquePath_isPath m b).support_nodup
          rw [hsup, hhd, List.nodup_cons] at hnd
          exact hnd.1 hw
      exact hxm_disj z hz hzne hw_mem
    have hm_xb : m ∈ (hT.uniquePath x b).support := by
      rw [← hpath, SimpleGraph.Walk.support_append]
      exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)
    exact dist_eq_of_mem_uniquePath hT hm_xb
  exact ⟨m, hm_ab, hxa.symm, hxb.symm⟩

/-- In a finite tree where every leaf lies on one side of a 2-coloring `side : I → Bool`
(i.e. `T.Adj u v → side u ≠ side v` and every `u` with `side u = false` has degree `≥ 2`),
there is a **unique** centre minimizing eccentricity. -/
theorem existsUnique_isGraphCenter_of_bipartite_leaves {I : Type*} [Fintype I] [Nonempty I]
    {T : SimpleGraph I} [DecidableRel T.Adj] (hT : T.IsTree) (side : I → Bool)
    (hbip : ∀ u v, T.Adj u v → side u ≠ side v)
    (hnonleaf : ∀ u, side u = false → 2 ≤ T.degree u) :
    ∃! r : I, IsGraphCenter T r := by
  classical
  have hne : (Finset.univ ×ˢ Finset.univ : Finset (I × I)).Nonempty :=
    Finset.Nonempty.product Finset.univ_nonempty Finset.univ_nonempty
  obtain ⟨⟨a, b⟩, -, hmax⟩ :=
    Finset.exists_max_image (Finset.univ ×ˢ Finset.univ) (fun p : I × I => T.dist p.1 p.2) hne
  set D := T.dist a b
  have hdist_parity : ∀ u v, T.dist u v % 2 = 0 ↔ side u = side v := by
    intro u v
    have hwalk : ∀ (p : T.Walk u v), p.length % 2 = 0 ↔ side u = side v := by
      intro p
      induction p with
      | nil => simp
      | @cons x y z hxy q ih =>
        have hne_s := hbip x y hxy
        simp only [SimpleGraph.Walk.length_cons]
        cases hx : side x <;> cases hy : side y <;> cases hz : side z <;>
          simp_all <;> omega
    rw [← hT.uniquePath_length_eq_dist u v]
    exact hwalk (hT.uniquePath u v)
  have hD_even : D % 2 = 0 := by
    rcases Nat.eq_zero_or_pos D with h0 | hpos
    · simp [h0]
    · have hside_end : ∀ x y : I, T.dist x y = D → side x = true := by
        intro x y hxy
        by_contra hsf
        have hsf' : side x = false := Bool.eq_false_iff.mpr hsf
        have hdeg := hnonleaf x hsf'
        have hp_pos : 0 < (hT.uniquePath x y).length := by
          rw [hT.uniquePath_length_eq_dist]; omega
        let nxt := (hT.uniquePath x y).getVert 1
        have hsub : ((T.neighborFinset x).erase nxt).Nonempty := by
          have hcard : 1 ≤ ((T.neighborFinset x).erase nxt).card := by
            have h1 := Finset.pred_card_le_card_erase (s := T.neighborFinset x) (a := nxt)
            rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
            omega
          exact Finset.card_pos.mp hcard
        obtain ⟨z, hz⟩ := hsub
        have hzx : T.Adj z x :=
          ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hz).2).symm
        have hzne : z ≠ nxt := (Finset.mem_erase.mp hz).1
        have hz_not : z ∉ (hT.uniquePath x y).support := by
          intro hz_mem
          obtain ⟨i, hget, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz_mem
          have hdi : T.dist x z = i := by
            rw [← hget]; exact dist_uniquePath_getVert hT x y i hi
          have hd1 : T.dist x z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hzx.symm
          have hi1 : i = 1 := by omega
          subst hi1
          exact hzne hget.symm
        have hpath_zy : (SimpleGraph.Walk.cons hzx (hT.uniquePath x y)).IsPath :=
          SimpleGraph.Walk.IsPath.cons (hT.uniquePath_isPath x y) hz_not
        have hdist_zy : T.dist z y = D + 1 := by
          rw [← hT.uniquePath_length_eq_dist z y,
            ← hT.uniquePath_eq_of_isPath hpath_zy,
            SimpleGraph.Walk.length_cons, hT.uniquePath_length_eq_dist, hxy]
        have hle := hmax (z, y) (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
        dsimp only at hle; omega
      have hsa := hside_end a b rfl
      have hsb := hside_end b a (SimpleGraph.dist_comm (u := b) (v := a))
      exact (hdist_parity a b).mpr (hsa.trans hsb.symm)
  set r := (hT.uniquePath a b).getVert (D / 2)
  have hlen_ab : (hT.uniquePath a b).length = D := hT.uniquePath_length_eq_dist a b
  have hra : T.dist a r = D / 2 := dist_uniquePath_getVert hT a b (D / 2) (by omega)
  have hrb : T.dist r b = D / 2 := by
    have h := dist_eq_of_mem_uniquePath hT ((hT.uniquePath a b).getVert_mem_support (D / 2))
    change T.dist a r + T.dist r b = D at h; omega
  have hecc_r : graphEccentricity T r ≤ D / 2 := by
    refine Finset.sup_le fun x _ => ?_
    obtain ⟨m, hm_ab, hxa, hxb⟩ := exists_proj_on_uniquePath hT a b x
    have hm_sum := dist_eq_of_mem_uniquePath hT hm_ab
    rw [SimpleGraph.dist_comm (u := a) (v := m)] at hm_sum
    have hxm_le_a : T.dist x m + T.dist m a ≤ D := by
      have h1 := hmax (x, a) (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      dsimp only at h1; omega
    have hxm_le_b : T.dist x m + T.dist m b ≤ D := by
      have h1 := hmax (x, b) (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      dsimp only at h1; omega
    have hmr_le : T.dist m r ≤ max (T.dist m a) (T.dist m b) - D / 2 := by
      obtain ⟨i, hget, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hm_ab
      have hma : T.dist a m = i := by rw [← hget]; exact dist_uniquePath_getVert hT a b i hi
      rw [SimpleGraph.dist_comm (u := a) (v := m)] at hma
      rcases le_total i (D / 2) with hle | hge
      · have hmr := dist_uniquePath_getVert_getVert hT a b hle (by omega)
        change T.dist ((hT.uniquePath a b).getVert i) r = D / 2 - i at hmr
        rw [hget] at hmr
        omega
      · have hrm := dist_uniquePath_getVert_getVert hT a b hge hi
        change T.dist r ((hT.uniquePath a b).getVert i) = i - D / 2 at hrm
        rw [hget, SimpleGraph.dist_comm (u := r) (v := m)] at hrm
        omega
    have htri := hT.connected.dist_triangle (u := x) (v := m) (w := r)
    rw [SimpleGraph.dist_comm (u := r) (v := x)]
    omega
  refine ⟨r, fun w => ?_, fun w hw => ?_⟩
  · have htri := hT.connected.dist_triangle (u := a) (v := w) (w := b)
    rw [SimpleGraph.dist_comm (u := a) (v := w)] at htri
    have hwa : T.dist w a ≤ graphEccentricity T w := Finset.le_sup (Finset.mem_univ a)
    have hwb : T.dist w b ≤ graphEccentricity T w := Finset.le_sup (Finset.mem_univ b)
    omega
  · have hwecc : graphEccentricity T w ≤ D / 2 := (hw r).trans hecc_r
    have hwa : T.dist w a ≤ D / 2 := (Finset.le_sup (Finset.mem_univ a)).trans hwecc
    have hwb : T.dist w b ≤ D / 2 := (Finset.le_sup (Finset.mem_univ b)).trans hwecc
    have htri := hT.connected.dist_triangle (u := a) (v := w) (w := b)
    rw [SimpleGraph.dist_comm (u := a) (v := w)] at htri
    have hsum : T.dist a w + T.dist w b = D := by
      rw [SimpleGraph.dist_comm (u := a) (v := w)]; omega
    have hw_ab : w ∈ (hT.uniquePath a b).support :=
      (hT.isAncestor_def _ _ _).mp ((hT.isAncestor_iff_dist_add_dist_eq).mpr hsum)
    have hwa_eq : T.dist a w = D / 2 := by rw [SimpleGraph.dist_comm (u := a) (v := w)]; omega
    obtain ⟨i, hget, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw_ab
    have hdi : T.dist a w = i := by
      rw [← hget]; exact dist_uniquePath_getVert hT a b i hi
    have hi_eq : i = D / 2 := by omega
    rw [← hget, hi_eq]

/-! ### Part 3: Lemma 9 — Canonical Width-`k` Tree Decomposition with Unique Centre -/

/-- Attaching a degree-1 leaf `x₀` to a vertex `p ≠ x₀` of a tree produces a tree. -/
private theorem isTree_of_addLeaf {I : Type*} {T : SimpleGraph I} (x₀ p : I) (hne : p ≠ x₀)
    (hadj : ∀ y, T.Adj x₀ y ↔ y = p) (hsub : (T.induce ({x₀}ᶜ : Set I)).IsTree) :
    T.IsTree := by
  have hp_mem : p ∈ ({x₀}ᶜ : Set I) := hne
  have _ : Nonempty I := ⟨x₀⟩
  have hconn : T.Connected := by
    refine ⟨fun u v => ?_⟩
    have hreach : ∀ z : I, T.Reachable p z := fun z => by
      by_cases hz : z = x₀
      · subst hz; exact ((hadj p).mpr rfl).symm.reachable
      · exact (hsub.connected ⟨p, hp_mem⟩ ⟨z, hz⟩).map (SimpleGraph.Embedding.induce _).toHom
    exact (hreach u).symm.trans (hreach v)
  refine ⟨hconn, fun u c hc => ?_⟩
  by_cases hx : x₀ ∈ c.support
  · obtain ⟨i, hget, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    have hlen3 : 3 ≤ c.length := hc.three_le_length
    have htwo_adj : ∃ y₁ y₂ : I, y₁ ≠ y₂ ∧ T.Adj x₀ y₁ ∧ T.Adj x₀ y₂ := by
      by_cases hi0 : i = 0
      · subst hi0; rw [SimpleGraph.Walk.getVert_zero] at hget; subst hget
        refine ⟨c.getVert 1, c.getVert (c.length - 1), ?_, ?_, ?_⟩
        · intro heq; exact absurd (hc.getVert_injOn' (by simp; omega) (by simp) heq) (by omega)
        · simpa using c.adj_getVert_succ (i := 0) (by omega)
        · exact (c.adj_penultimate hc.not_nil).symm
      · by_cases hil : i = c.length
        · subst hil; rw [SimpleGraph.Walk.getVert_length] at hget; subst hget
          refine ⟨c.getVert 1, c.getVert (c.length - 1), ?_, ?_, ?_⟩
          · intro heq; exact absurd (hc.getVert_injOn' (by simp; omega) (by simp) heq) (by omega)
          · simpa using c.adj_getVert_succ (i := 0) (by omega)
          · exact (c.adj_penultimate hc.not_nil).symm
        · refine ⟨c.getVert (i - 1), c.getVert (i + 1), ?_, ?_, ?_⟩
          · intro heq
            by_cases hip : i + 1 = c.length
            · rw [hip, c.getVert_length] at heq
              exact absurd
                (hc.getVert_injOn' (by simp; omega) (by simp) (heq.trans c.getVert_zero.symm))
                (by omega)
            · exact absurd (hc.getVert_injOn' (by simp; omega) (by simp; omega) heq) (by omega)
          · have h1 := c.adj_getVert_succ (i := i - 1) (by omega)
            rw [Nat.sub_add_cancel (by omega), hget] at h1; exact h1.symm
          · have h1 := c.adj_getVert_succ (i := i) (by omega); rwa [hget] at h1
    obtain ⟨y₁, y₂, hne12, ha1, ha2⟩ := htwo_adj
    exact hne12 (((hadj y₁).mp ha1).trans ((hadj y₂).mp ha2).symm)
  · have hmem : ∀ z ∈ c.support, z ∈ ({x₀}ᶜ : Set I) := fun z hz hzx => hx (hzx ▸ hz)
    let cS := c.induce ({x₀}ᶜ : Set I) hmem
    have hmap : cS.map (SimpleGraph.Embedding.induce ({x₀}ᶜ : Set I)).toHom = c :=
      SimpleGraph.Walk.map_induce c hmem
    exact hsub.isAcyclic cS (SimpleGraph.Walk.IsCycle.of_map (by rwa [hmap]))

/-- Every `k`-clique node in `kTreeCliqueTree G k` has degree at least `2`. -/
theorem two_le_degree_of_kClique {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsInductiveKTree k) [Fintype (KTreeNode G k)]
    [DecidableRel (kTreeCliqueTree G k).Adj] (M : KTreeNode G k) (hkM : M.1.ncard = k) :
    2 ≤ (kTreeCliqueTree G k).degree M := by
  classical
  have hdeg : 2 ≤ G.kCliqueDegree M.1 := by
    rcases M.2.2.2 with h1 | ⟨_, h2⟩
    · omega
    · exact h2
  have _ : Finite V := hG.finite
  rw [SimpleGraph.kCliqueDegree_def] at hdeg
  have hnt : Nontrivial {v : V // v ∉ M.1 ∧ G.IsClique (insert v M.1)} :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨w₁, hw₁_not, hw₁_cl⟩, ⟨w₂, hw₂_not, hw₂_cl⟩, hne⟩ := hnt
  have hwne : w₁ ≠ w₂ := fun h => hne (Subtype.ext h)
  let N₁ : KTreeNode G k :=
    ⟨insert w₁ M.1, hw₁_cl, M.2.2.1.insert w₁,
      Or.inl (by rw [Set.ncard_insert_of_notMem hw₁_not M.2.2.1, hkM])⟩
  let N₂ : KTreeNode G k :=
    ⟨insert w₂ M.1, hw₂_cl, M.2.2.1.insert w₂,
      Or.inl (by rw [Set.ncard_insert_of_notMem hw₂_not M.2.2.1, hkM])⟩
  have hNne : N₁ ≠ N₂ := fun heq => by
    have hset : insert w₁ M.1 = insert w₂ M.1 := congrArg Subtype.val heq
    have hw₁_in : w₁ ∈ insert w₂ M.1 := hset ▸ Set.mem_insert w₁ M.1
    rcases Set.mem_insert_iff.mp hw₁_in with h | h
    · exact hwne h
    · exact hw₁_not h
  have hN1_card : N₁.1.ncard = k + 1 := by
    rw [Set.ncard_insert_of_notMem hw₁_not M.2.2.1, hkM]
  have hN2_card : N₂.1.ncard = k + 1 := by
    rw [Set.ncard_insert_of_notMem hw₂_not M.2.2.1, hkM]
  have ha1 : (kTreeCliqueTree G k).Adj M N₁ :=
    Or.inl ⟨hkM, hN1_card, Set.subset_insert w₁ M.1⟩
  have ha2 : (kTreeCliqueTree G k).Adj M N₂ :=
    Or.inl ⟨hkM, hN2_card, Set.subset_insert w₂ M.1⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : ({N₁, N₂} : Finset (KTreeNode G k)) ⊆ (kTreeCliqueTree G k).neighborFinset M := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl <;> assumption
  have hpair : ({N₁, N₂} : Finset (KTreeNode G k)).card = 2 := Finset.card_pair hNne
  exact hpair ▸ Finset.card_le_card hsub

/-- **Lemma 9 (`ADKK12`, `main.tex:584-588`)**: for every `k`-tree `G` with `k + 1 ≤ Nat.card V`,
`(kTreeCliqueTree G k, Subtype.val)` is a tree decomposition of `G` of width at most `k`. -/
theorem kTreeCliqueTree_isTreeDecomposition {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsInductiveKTree k) (hcard : k + 1 ≤ Nat.card V) :
    G.IsTreeDecompositionOfWidthLe (kTreeCliqueTree G k) Subtype.val k := by
  induction hG with
  | top hk hVcard => omega
  | @addVertex V G v C hC hCfin hCcard hnb hG' ih =>
    have _ : Finite ↥({v}ᶜ : Set V) := hG'.finite
    have _ : Finite V :=
      (IsInductiveKTree.addVertex v C hC hCfin hCcard hnb hG').finite
    have hV_split : Nat.card ↥({v}ᶜ : Set V) + 1 = Nat.card V := by
      rw [Nat.card_coe_set_eq,
        ← Set.ncard_insert_of_notMem (Set.notMem_compl_iff.mpr rfl) (Set.toFinite _)]
      have huniv : insert v ({v}ᶜ : Set V) = Set.univ := by ext x; simp [em]
      rw [huniv, Set.ncard_univ]
    have hvC : v ∉ C := by rw [← hnb]; exact G.loopless.irrefl v
    have hKv_cl : G.IsClique (insert v C) :=
      hC.insert fun x hx _ => (SimpleGraph.mem_neighborSet _ _ _).mp (hnb.symm ▸ hx)
    have hKv_card : (insert v C).ncard = k + 1 := by
      rw [Set.ncard_insert_of_notMem hvC hCfin, hCcard]
    let Kv : KTreeNode G k := ⟨insert v C, hKv_cl, hCfin.insert v, Or.inl hKv_card⟩
    have hcl_v_eq : ∀ S : Set V, G.IsClique S → S.ncard = k + 1 → v ∈ S → S = insert v C := by
      intro S hS hSc hvS
      have hsub : S \ {v} ⊆ C := fun x hx => by
        rw [← hnb, SimpleGraph.mem_neighborSet]
        exact hS hvS hx.1 (Ne.symm hx.2)
      have hdiff_c : (S \ {v}).ncard = k := by
        have := Set.ncard_sdiff_singleton_add_one hvS (Set.toFinite S); omega
      have hdiff_eq : S \ {v} = C := Set.eq_of_subset_of_ncard_le hsub (by omega) hCfin
      rw [← hdiff_eq, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hvS]
    have hk_not_mem_v : ∀ S : Set V, G.IsClique S → S.ncard = k → 2 ≤ G.kCliqueDegree S →
      v ∉ S := by
      intro S hS hSc hdeg hvS
      rw [SimpleGraph.kCliqueDegree_def] at hdeg
      have hnt : Nontrivial {w : V // w ∉ S ∧ G.IsClique (insert w S)} :=
        Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨⟨w₁, hw₁n, hw₁c⟩, ⟨w₂, hw₂n, hw₂c⟩, hne⟩ := hnt
      have heq1 : insert w₁ S = insert v C := hcl_v_eq _ hw₁c
        (by rw [Set.ncard_insert_of_notMem hw₁n (Set.toFinite S), hSc])
        (Set.mem_insert_of_mem _ hvS)
      have heq2 : insert w₂ S = insert v C := hcl_v_eq _ hw₂c
        (by rw [Set.ncard_insert_of_notMem hw₂n (Set.toFinite S), hSc])
        (Set.mem_insert_of_mem _ hvS)
      have hw₁_in : w₁ ∈ insert w₂ S := (heq1.trans heq2.symm) ▸ Set.mem_insert w₁ S
      rcases Set.mem_insert_iff.mp hw₁_in with rfl | hmem
      · exact hne rfl
      · exact hw₁n hmem
    -- Base case: `Nat.card V = k + 1`, so `G = ⊤` and `KTreeNode G k = {Kv}`!
    by_cases hbase : Nat.card ↥({v}ᶜ : Set V) = k
    · have hKv_univ : Kv.1 = Set.univ :=
        Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
          (by rw [Set.ncard_univ]; change Nat.card V ≤ (insert v C).ncard; omega) (Set.toFinite _)
      have huniq : ∀ M : KTreeNode G k, M = Kv := fun M => by
        apply Subtype.ext
        rcases M.2.2.2 with h1 | ⟨hkM, hdeg⟩
        · exact (Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
            (by rw [Set.ncard_univ]; omega) (Set.toFinite _)).trans hKv_univ.symm
        · exfalso
          rw [SimpleGraph.kCliqueDegree_def] at hdeg
          have hnt : Nontrivial {w : V // w ∉ M.1 ∧ G.IsClique (insert w M.1)} :=
            Finite.one_lt_card_iff_nontrivial.mp (by omega)
          obtain ⟨⟨w₁, hw₁n, _⟩, ⟨w₂, hw₂n, _⟩, hne⟩ := hnt
          have hsub : ({w₁, w₂} : Set V) ⊆ M.1ᶜ := fun x hx => by
            rcases hx with rfl | rfl <;> assumption
          have hcompl : (M.1ᶜ).ncard = 1 := by
            have := Set.ncard_add_ncard_compl M.1; omega
          have hpair : ({w₁, w₂} : Set V).ncard = 2 :=
            Set.ncard_pair (fun h => hne (Subtype.ext h))
          have h2le := Set.ncard_le_ncard hsub (Set.toFinite _)
          omega
      let _ : Unique (KTreeNode G k) := ⟨⟨Kv⟩, huniq⟩
      refine ⟨⟨⟨⟨fun a b => by rw [huniq a, huniq b]⟩, fun u c hc => ?_⟩, ?_, ?_, ?_⟩,
        fun M => ⟨M.2.2.1, by rcases M.2.2.2 with h1 | ⟨h2, _⟩ <;> omega⟩⟩
      · have hne := (kTreeCliqueTree G k).ne_of_adj
          (c.adj_getVert_succ (i := 0) (by have := hc.three_le_length; omega))
        exact hne ((huniq _).trans (huniq _).symm)
      · ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        refine ⟨Kv, ?_⟩
        have hx : x ∈ (Set.univ : Set V) := Set.mem_univ x
        rwa [← hKv_univ] at hx
      · intro a b _
        have ha : a ∈ (Set.univ : Set V) := Set.mem_univ a
        have hb : b ∈ (Set.univ : Set V) := Set.mem_univ b
        rw [← hKv_univ] at ha hb
        exact ⟨Kv, ha, hb⟩
      · intro x ⟨a, _⟩ ⟨b, _⟩
        have hab : (⟨a, ‹_›⟩ : {t : KTreeNode G k | x ∈ t.1}) = ⟨b, ‹_›⟩ :=
          Subtype.ext ((huniq a).trans (huniq b).symm)
        rw [hab]
    · -- Inductive step: `k + 1 ≤ Nat.card ↥({v}ᶜ : Set V)`!
      have hcard' : k + 1 ≤ Nat.card ↥({v}ᶜ : Set V) := by
        have := hG'.le_card; omega
      obtain ⟨hTD', hWidth'⟩ := ih hcard'
      let G' := G.induce ({v}ᶜ : Set V)
      let C' : Set ↥({v}ᶜ : Set V) := Subtype.val ⁻¹' C
      have hC_sub : C ⊆ ({v}ᶜ : Set V) := fun x hx hxv => hvC (hxv ▸ hx)
      have hC'_img : Subtype.val '' C' = C :=
        Set.image_preimage_eq_of_subset fun x hx => ⟨⟨x, hC_sub hx⟩, rfl⟩
      have hC'_cl : G'.IsClique C' := fun a ha b hb hab =>
        hC ha hb (Subtype.val_injective.ne_iff.mpr hab)
      have hC'_card : C'.ncard = k := by
        have := congrArg Set.ncard hC'_img
        rwa [Set.ncard_image_of_injective _ Subtype.val_injective, hCcard] at this
      -- Compare `G.kCliqueDegree S` vs `G'.kCliqueDegree S'` for `v ∉ S`:
      have hdeg_eq_of_ne : ∀ S' : Set ↥({v}ᶜ : Set V),
          G'.IsClique S' → S'.ncard = k → Subtype.val '' S' ≠ C →
          G.kCliqueDegree (Subtype.val '' S') = G'.kCliqueDegree S' := by
        intro S' hS' hS'c hneC
        simp only [SimpleGraph.kCliqueDegree_def]
        refine Nat.card_congr
          { toFun := fun ⟨w, hwn, hwcl⟩ =>
              have hwv : w ≠ v := fun heq => by
                subst heq
                have hsubC : Subtype.val '' S' ⊆ C := by
                  rintro _ ⟨x, hx, rfl⟩
                  rw [← hnb, SimpleGraph.mem_neighborSet]
                  exact hwcl (Set.mem_insert _ _) (Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩)
                    (Ne.symm x.2)
                exact hneC (Set.eq_of_subset_of_ncard_le hsubC
                  (by rw [Set.ncard_image_of_injective _ Subtype.val_injective, hS'c,
                    hCcard]) hCfin)
              ⟨⟨w, hwv⟩, fun h => hwn ⟨⟨w, hwv⟩, h, rfl⟩, fun a ha b hb hab =>
                hwcl (ha.elim (fun h => h ▸ Set.mem_insert _ _)
                        (fun h => Set.mem_insert_of_mem _ ⟨a, h, rfl⟩))
                     (hb.elim (fun h => h ▸ Set.mem_insert _ _)
                        (fun h => Set.mem_insert_of_mem _ ⟨b, h, rfl⟩))
                     (Subtype.val_injective.ne_iff.mpr hab)⟩
            invFun := fun ⟨w, hwn, hwcl⟩ =>
              ⟨w.1, by rintro ⟨x, hx, hxw⟩; exact hwn (Subtype.ext hxw ▸ hx),
                fun a ha b hb hab => by
                rcases ha with rfl | ⟨x, hx, rfl⟩ <;> rcases hb with rfl | ⟨y, hy, rfl⟩
                · exact absurd rfl hab
                · exact hwcl (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hy)
                    (fun h => hab (congrArg Subtype.val h))
                · exact hwcl (Set.mem_insert_of_mem _ hx) (Set.mem_insert _ _)
                    (fun h => hab (congrArg Subtype.val h))
                · exact hwcl (Set.mem_insert_of_mem _ hx) (Set.mem_insert_of_mem _ hy)
                    (fun h => hab (congrArg Subtype.val h))⟩
            left_inv := fun ⟨w, _⟩ => Subtype.ext rfl
            right_inv := fun ⟨w, _⟩ => Subtype.ext (Subtype.ext rfl) }
      have hdeg_C_eq : G.kCliqueDegree C = G'.kCliqueDegree C' + 1 := by
        classical
        let _ : Fintype {w : ↥({v}ᶜ : Set V) // w ∉ C' ∧ G'.IsClique (insert w C')} :=
          Fintype.ofFinite _
        simp only [SimpleGraph.kCliqueDegree_def]
        have h1 : Nat.card {w : V // w ∉ C ∧ G.IsClique (insert w C)} =
            Nat.card (Option {w : ↥({v}ᶜ : Set V) // w ∉ C' ∧ G'.IsClique (insert w C')}) := by
          refine Nat.card_congr
            { toFun := fun ⟨w, hwn, hwcl⟩ =>
                if hwv : w = v then none
                else some ⟨⟨w, hwv⟩, fun h => hwn h, fun a ha b hb hab =>
                  hwcl (ha.elim (fun h => h ▸ Set.mem_insert _ _)
                          (fun h => Set.mem_insert_of_mem _ h))
                       (hb.elim (fun h => h ▸ Set.mem_insert _ _)
                          (fun h => Set.mem_insert_of_mem _ h))
                       (Subtype.val_injective.ne_iff.mpr hab)⟩
              invFun := fun o =>
                match o with
                | none => ⟨v, hvC, hKv_cl⟩
                | some ⟨w, hwn, hwcl⟩ =>
                  ⟨w.1, fun h => hwn h, fun a ha b hb hab => by
                    rcases ha with rfl | ha <;> rcases hb with rfl | hb
                    · exact absurd rfl hab
                    · exact hwcl (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (show ⟨b,
                      hC_sub hb⟩ ∈ C' from hb))
                        (fun h => hab (congrArg Subtype.val h))
                    · exact hwcl (Set.mem_insert_of_mem _ (show ⟨a,
                      hC_sub ha⟩ ∈ C' from ha)) (Set.mem_insert _ _)
                        (fun h => hab (congrArg Subtype.val h))
                    · exact hC ha hb hab⟩
              left_inv := fun ⟨w, hwn, hwcl⟩ => by
                by_cases hwv : w = v
                · subst hwv; simp
                · simp [hwv]
              right_inv := fun o => by
                cases o with
                | none => simp
                | some w =>
                  have hwne : w.1.1 ≠ v := w.1.2
                  simp [hwne] }
        rw [h1, Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
      -- `C'` lies in at least one `(k+1)`-clique of `G'`, so `1 ≤ G'.kCliqueDegree C'`!
      have hC'_pos : 1 ≤ G'.kCliqueDegree C' := by
        obtain ⟨M₀, hM₀_sub⟩ := hTD'.exists_subset_bag_of_isClique (Set.toFinite C') hC'_cl
        rcases M₀.2.2.2 with h1 | ⟨hkM₀, hdegM₀⟩
        · have hne_sub : (M₀.1 \ C').Nonempty := by
            have hdiff : (M₀.1 \ C').ncard = 1 := by
              have := Set.ncard_sdiff_add_ncard_of_subset hM₀_sub M₀.2.2.1; omega
            exact Set.nonempty_of_ncard_ne_zero (by omega)
          obtain ⟨w, hwM, hwC⟩ := hne_sub
          rw [SimpleGraph.kCliqueDegree_def]
          have hpos : 0 < Nat.card {x : ↥({v}ᶜ : Set V) // x ∉ C' ∧ G'.IsClique (insert x C')} :=
            Nat.card_pos_iff.mpr ⟨⟨⟨w, hwC, M₀.2.1.subset (Set.insert_subset hwM hM₀_sub)⟩⟩,
              inferInstance⟩
          omega
        · have heq : C' = M₀.1 := Set.eq_of_subset_of_ncard_le hM₀_sub (by omega) M₀.2.2.1
          dsimp only [G'] at *; rw [heq]; omega
      -- Therefore `C` is ALWAYS a node in `KTreeNode G k`!
      let CNode : KTreeNode G k := ⟨C, hC, hCfin, Or.inr ⟨hCcard, by omega⟩⟩
      -- Embedding `embed : KTreeNode G' k → KTreeNode G k`
      let embed : KTreeNode G' k → KTreeNode G k := fun M' =>
        ⟨Subtype.val '' M'.1,
          by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
             exact M'.2.1 ha hb (Subtype.val_injective.ne_iff.mp hab),
          M'.2.2.1.image _,
          by rw [Set.ncard_image_of_injective _ Subtype.val_injective]
             rcases M'.2.2.2 with h1 | ⟨h2, hdeg⟩
             · exact Or.inl h1
             · right; refine ⟨h2, ?_⟩
               by_cases hCeq : Subtype.val '' M'.1 = C
               · rw [hCeq]; omega
               · rw [hdeg_eq_of_ne M'.1 M'.2.1 h2 hCeq]; exact hdeg⟩
      have hembed_inj : Function.Injective embed := fun a b hab => by
        apply Subtype.ext
        have hset : Subtype.val '' a.1 = Subtype.val '' b.1 := congrArg Subtype.val hab
        exact Set.image_injective.mpr Subtype.val_injective hset
      have hembed_adj : ∀ a b : KTreeNode G' k,
          (kTreeCliqueTree G k).Adj (embed a) (embed b) ↔ (kTreeCliqueTree G' k).Adj a b := by
        intro a b
        simp only [kTreeCliqueTree, embed, Set.ncard_image_of_injective _ Subtype.val_injective,
          Set.image_subset_image_iff Subtype.val_injective]
      have hembed_ne_Kv : ∀ M' : KTreeNode G' k, embed M' ≠ Kv := fun M' heq => by
        have hv_in : v ∈ Subtype.val '' M'.1 := by
          change v ∈ (embed M').1; rw [heq]; exact Set.mem_insert v C
        rcases hv_in with ⟨x, _, hxv⟩
        exact x.2 hxv
      -- Every neighbor of `Kv` in `kTreeCliqueTree G k` is `CNode`!
      have hKv_adj : ∀ M : KTreeNode G k, (kTreeCliqueTree G k).Adj Kv M ↔ M = CNode := by
        intro M
        constructor
        · intro hadj
          rcases hadj with ⟨h1, _, _⟩ | ⟨hM_card, _, hM_sub⟩
          · dsimp only [Kv] at h1; omega
          · have hv_not : v ∉ M.1 := hk_not_mem_v M.1 M.2.1 hM_card (by
              rcases M.2.2.2 with h1 | ⟨_, h2⟩
              · omega
              · exact h2)
            have hsubC : M.1 ⊆ C := fun x hx => by
              rcases Set.mem_insert_iff.mp (hM_sub hx) with rfl | h
              · exact absurd hx hv_not
              · exact h
            exact Subtype.ext
              (Set.eq_of_subset_of_ncard_le hsubC (by dsimp only [CNode]; omega) hCfin)
        · rintro rfl
          exact Or.inr ⟨hCcard, hKv_card, Set.subset_insert v C⟩
      have hCNode_ne_Kv : CNode ≠ Kv := fun heq => hvC (by
        change v ∈ CNode.1; rw [heq]; exact Set.mem_insert v C)
      -- Every node `M ≠ Kv` either equals `CNode` or is `embed M'`!
      have hsurj : ∀ M : KTreeNode G k, M ≠ Kv →
        M = CNode ∨ ∃ M' : KTreeNode G' k, embed M' = M := by
        intro M hneKv
        have hv_not : v ∉ M.1 := by
          rcases M.2.2.2 with h1 | ⟨h2, hdeg⟩
          · intro hvM; exact hneKv (Subtype.ext (hcl_v_eq M.1 M.2.1 h1 hvM))
          · exact hk_not_mem_v M.1 M.2.1 h2 hdeg
        by_cases hMC : M.1 = C
        · left; exact Subtype.ext hMC
        · right
          let S' : Set ↥({v}ᶜ : Set V) := Subtype.val ⁻¹' M.1
          have hsub_compl : M.1 ⊆ ({v}ᶜ : Set V) := fun x hx hxv => hv_not (hxv ▸ hx)
          have hS'_img : Subtype.val '' S' = M.1 :=
            Set.image_preimage_eq_of_subset fun x hx => ⟨⟨x, hsub_compl hx⟩, rfl⟩
          have hS'_cl : G'.IsClique S' := fun a ha b hb hab =>
            M.2.1 ha hb (Subtype.val_injective.ne_iff.mpr hab)
          have hS'_card : S'.ncard = M.1.ncard := by
            have := congrArg Set.ncard hS'_img
            rwa [Set.ncard_image_of_injective _ Subtype.val_injective] at this
          refine ⟨⟨S', hS'_cl, Set.toFinite S', ?_⟩, Subtype.ext hS'_img⟩
          rcases M.2.2.2 with h1 | ⟨h2, hdeg⟩
          · exact Or.inl (hS'_card.trans h1)
          · right
            refine ⟨hS'_card.trans h2, ?_⟩
            have hdeg' := hdeg_eq_of_ne S' hS'_cl (hS'_card.trans h2) (hS'_img.symm ▸ hMC)
            rw [hS'_img] at hdeg'
            omega
      -- Helper to prove treehood & tree decomposition cleanly in both Subcase A and Subcase B!
      have hTree : (kTreeCliqueTree G k).IsTree := by
        refine isTree_of_addLeaf Kv CNode hCNode_ne_Kv hKv_adj ?_
        by_cases hCdeg2 : 2 ≤ G'.kCliqueDegree C'
        · -- Subcase A: `CNode = embed ⟨C', ...⟩`, so `{Kv}ᶜ ≃g kTreeCliqueTree G' k`!
          let CNode' : KTreeNode G' k := ⟨C', hC'_cl, Set.toFinite C', Or.inr ⟨hC'_card, hCdeg2⟩⟩
          have hCNode_eq : embed CNode' = CNode := Subtype.ext hC'_img
          have hbij : Function.Bijective (fun M' : KTreeNode G' k =>
              (⟨embed M', hembed_ne_Kv M'⟩ : ↥({Kv}ᶜ : Set (KTreeNode G k)))) := by
            refine ⟨fun a b h => hembed_inj (congrArg Subtype.val h), fun ⟨M, hM⟩ => ?_⟩
            rcases hsurj M hM with rfl | ⟨M', rfl⟩
            · exact ⟨CNode', Subtype.ext hCNode_eq⟩
            · exact ⟨M', rfl⟩
          let e : kTreeCliqueTree G' k ≃g (kTreeCliqueTree G k).induce ({Kv}ᶜ : Set (KTreeNode G k))
            :=
            { toEquiv := Equiv.ofBijective _ hbij
              map_rel_iff' := fun {a b} => hembed_adj a b }
          exact e.isTree_iff.mp hTD'.isTree
        · -- Subcase B: `G'.kCliqueDegree C' = 1`, so `CNode` is a leaf of `{Kv}ᶜ` attached to
          -- the unique `(k+1)`-clique `M₀'` of `G'` containing `C'`!
          have hCdeg1 : G'.kCliqueDegree C' = 1 := by omega
          rw [SimpleGraph.kCliqueDegree_def] at hCdeg1
          obtain ⟨⟨w₀, hw₀_not, hw₀_cl⟩⟩ := (Nat.card_eq_one_iff_unique.mp hCdeg1).2
          have hw₀_uniq : ∀ y : {v : ↥({v}ᶜ : Set V) // v ∉ C' ∧ G'.IsClique (insert v C')},
              y = ⟨w₀, hw₀_not, hw₀_cl⟩ :=
                fun y => (Nat.card_eq_one_iff_unique.mp hCdeg1).1.elim y _
          have hM₀_card : (insert w₀ C').ncard = k + 1 := by
            rw [Set.ncard_insert_of_notMem hw₀_not (Set.toFinite C'), hC'_card]
          let M₀' : KTreeNode G' k := ⟨insert w₀ C', hw₀_cl, Set.toFinite _, Or.inl hM₀_card⟩
          let CSub : ↥({Kv}ᶜ : Set (KTreeNode G k)) := ⟨CNode, hCNode_ne_Kv⟩
          let M₀Sub : ↥({Kv}ᶜ : Set (KTreeNode G k)) := ⟨embed M₀', hembed_ne_Kv M₀'⟩
          have hM₀_ne_C : M₀Sub ≠ CSub := fun h => by
            have h1 := congrArg Set.ncard (show Subtype.val '' M₀'.1 = C from congrArg (·.1.1) h)
            rw [Set.ncard_image_of_injective _ Subtype.val_injective, hM₀_card, hCcard] at h1; omega
          have hCSub_adj : ∀ y : ↥({Kv}ᶜ : Set (KTreeNode G k)),
              ((kTreeCliqueTree G k).induce ({Kv}ᶜ : Set (KTreeNode G k))).Adj CSub y ↔
                y = M₀Sub := by
            rintro ⟨M, hM⟩
            refine ⟨fun hadj => ?_, fun hy => ?_⟩
            · change (kTreeCliqueTree G k).Adj CNode M at hadj
              rcases hadj with ⟨_, hM_card, hC_sub_M⟩ | ⟨_, hC_k1, _⟩
              · rcases hsurj M hM with rfl | ⟨M', rfl⟩
                · dsimp only [CNode] at hM_card; omega
                · have hM'_card : M'.1.ncard = k + 1 := by
                    change (Subtype.val '' M'.1).ncard = k + 1 at hM_card
                    rwa [Set.ncard_image_of_injective _ Subtype.val_injective] at hM_card
                  have hC'_sub_M' : C' ⊆ M'.1 := fun x hx => by
                    rcases hC_sub_M hx with ⟨z, hz, hzx⟩; exact (Subtype.ext hzx) ▸ hz
                  have hne_diff : (M'.1 \ C').Nonempty := by
                    have := Set.ncard_sdiff_add_ncard_of_subset hC'_sub_M' M'.2.2.1
                    exact Set.nonempty_of_ncard_ne_zero (by omega)
                  obtain ⟨w, hwM', hwC'⟩ := hne_diff
                  have hw_eq : w = w₀ := congrArg Subtype.val
                    (hw₀_uniq ⟨w, hwC', M'.2.1.subset (Set.insert_subset hwM' hC'_sub_M')⟩)
                  subst hw_eq
                  have hM'_eq : M'.1 = insert w C' :=
                    (Set.eq_of_subset_of_ncard_le (Set.insert_subset hwM' hC'_sub_M')
                      (by omega) M'.2.2.1).symm
                  exact Subtype.ext (Subtype.ext (by dsimp only [embed, M₀']; rw [hM'_eq]))
              · dsimp only [CNode] at hC_k1; omega
            · rw [hy]; refine Or.inl ⟨hCcard, ?_, ?_⟩
              · change (Subtype.val '' M₀'.1).ncard = k + 1
                rw [Set.ncard_image_of_injective _ Subtype.val_injective]; exact hM₀_card
              · change C ⊆ Subtype.val '' M₀'.1
                rw [← hC'_img]; exact Set.image_mono (Set.subset_insert w₀ C')
          refine isTree_of_addLeaf CSub M₀Sub hM₀_ne_C hCSub_adj ?_
          -- `{CSub}ᶜ` inside `{Kv}ᶜ` is isomorphic to `kTreeCliqueTree G' k`!
          have hembed_ne_C : ∀ M' : KTreeNode G' k, embed M' ≠ CNode := fun M' heq => by
            have hset : Subtype.val '' M'.1 = C := congrArg Subtype.val heq
            have hM'_eq : M'.1 = C' := by
              apply Set.image_injective.mpr Subtype.val_injective
              exact hset.trans hC'_img.symm
            rcases M'.2.2.2 with h1 | ⟨_, h2⟩
            · rw [hM'_eq, hC'_card] at h1; omega
            · rw [hM'_eq] at h2; omega
          have hbij : Function.Bijective (fun M' : KTreeNode G' k =>
              (⟨⟨embed M', hembed_ne_Kv M'⟩, fun h => hembed_ne_C M' (congrArg Subtype.val h)⟩ :
                ↥({CSub}ᶜ : Set ↥({Kv}ᶜ : Set (KTreeNode G k))))) := by
            refine ⟨fun a b h => hembed_inj (congrArg (fun z => z.1.1) h), fun ⟨⟨M, hMKv⟩,
              hMC⟩ => ?_⟩
            rcases hsurj M hMKv with rfl | ⟨M', rfl⟩
            · exact absurd rfl hMC
            · exact ⟨M', rfl⟩
          let e : kTreeCliqueTree G' k ≃g
              ((kTreeCliqueTree G k).induce ({Kv}ᶜ : Set (KTreeNode G k))).induce
                ({CSub}ᶜ : Set ↥({Kv}ᶜ : Set (KTreeNode G k))) :=
            { toEquiv := Equiv.ofBijective _ hbij
              map_rel_iff' := fun {a b} => hembed_adj a b }
          exact e.isTree_iff.mp hTD'.isTree
      -- Now verify the tree decomposition axioms + width ≤ k!
      refine ⟨⟨hTree, ?_, ?_, ?_⟩,
        fun M => ⟨M.2.2.1, by rcases M.2.2.2 with h1 | ⟨h2, _⟩ <;> omega⟩⟩
      · -- Vertex cover
        ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        by_cases hxv : x = v
        · exact ⟨Kv, hxv ▸ Set.mem_insert v C⟩
        · obtain ⟨M', hM'⟩ := hTD'.exists_mem_of_vertex ⟨x, hxv⟩
          exact ⟨embed M', ⟨⟨x, hxv⟩, hM', rfl⟩⟩
      · -- Edge cover
        intro a b hab
        by_cases hav : a = v
        · subst hav
          exact ⟨Kv, Set.mem_insert a C,
            Set.mem_insert_of_mem a (hnb ▸ (SimpleGraph.mem_neighborSet _ _ _).mpr hab)⟩
        · by_cases hbv : b = v
          · subst hbv
            exact ⟨Kv,
              Set.mem_insert_of_mem b (hnb ▸ (SimpleGraph.mem_neighborSet _ _ _).mpr hab.symm),
              Set.mem_insert b C⟩
          · obtain ⟨M', ha', hb'⟩ := hTD'.exists_bag_of_adj (u := ⟨a, hav⟩) (v := ⟨b, hbv⟩) hab
            exact ⟨embed M', ⟨⟨a, hav⟩, ha', rfl⟩, ⟨⟨b, hbv⟩, hb', rfl⟩⟩
      · -- Preconnected fibers
        intro x ⟨M₁, hx₁⟩ ⟨M₂, hx₂⟩
        by_cases hxv : x = v
        · subst hxv
          have h1 : M₁ = Kv := by
            rcases M₁.2.2.2 with h | ⟨hk1, hd1⟩
            · exact Subtype.ext (hcl_v_eq M₁.1 M₁.2.1 h hx₁)
            · exact absurd hx₁ (hk_not_mem_v M₁.1 M₁.2.1 hk1 hd1)
          have h2 : M₂ = Kv := by
            rcases M₂.2.2.2 with h | ⟨hk2, hd2⟩
            · exact Subtype.ext (hcl_v_eq M₂.1 M₂.2.1 h hx₂)
            · exact absurd hx₂ (hk_not_mem_v M₂.1 M₂.2.1 hk2 hd2)
          have heq : (⟨M₁, hx₁⟩ : {t : KTreeNode G k | x ∈ t.1}) = ⟨M₂, hx₂⟩ :=
            Subtype.ext (h1.trans h2.symm)
          rw [heq]
        · -- `x ≠ v`: connect any `M` containing `x` to some `embed M'` containing `x`!
          have hto_embed : ∀ (M : KTreeNode G k) (hxM : x ∈ M.1),
              ∃ (M' : KTreeNode G' k) (hx' : (⟨x, hxv⟩ : ↥({v}ᶜ : Set V)) ∈ M'.1),
                ((kTreeCliqueTree G k).induce {t : KTreeNode G k | x ∈ t.1}).Reachable
                  ⟨M, hxM⟩ ⟨embed M', ⟨⟨x, hxv⟩, hx', rfl⟩⟩ := by
            intro M hxM
            by_cases hMKv : M = Kv
            · subst hMKv
              have hxC : x ∈ C := (Set.mem_insert_iff.mp hxM).resolve_left hxv
              obtain ⟨M₀, hM₀_sub⟩ := hTD'.exists_subset_bag_of_isClique (Set.toFinite C') hC'_cl
              have hxM₀ : (⟨x, hxv⟩ : ↥({v}ᶜ : Set V)) ∈ M₀.1 :=
                hM₀_sub (show ⟨x, hxv⟩ ∈ C' from hxC)
              rcases M₀.2.2.2 with h1 | ⟨hkM₀, _⟩
              · have ha1 : ((kTreeCliqueTree G k).induce {t : KTreeNode G k | x ∈ t.1}).Adj
                    ⟨Kv, hxM⟩ ⟨CNode, hxC⟩ := (hKv_adj CNode).mpr rfl
                have ha2 : ((kTreeCliqueTree G k).induce {t : KTreeNode G k | x ∈ t.1}).Adj
                    ⟨CNode, hxC⟩ ⟨embed M₀, ⟨⟨x, hxv⟩, hxM₀, rfl⟩⟩ :=
                  Or.inl ⟨hCcard,
                    by change (Subtype.val '' M₀.1).ncard = k + 1
                       rw [Set.ncard_image_of_injective _ Subtype.val_injective]; exact h1,
                    by change C ⊆ Subtype.val '' M₀.1
                       rw [← hC'_img]; exact Set.image_mono hM₀_sub⟩
                exact ⟨M₀, hxM₀, ha1.reachable.trans ha2.reachable⟩
              · have heq : C' = M₀.1 := Set.eq_of_subset_of_ncard_le hM₀_sub (by omega) M₀.2.2.1
                have hCNode_eq : embed M₀ = CNode := Subtype.ext (show (embed M₀).1 = CNode.1 by
                  dsimp only [embed, CNode]; rw [← heq, hC'_img])
                have ha1 : ((kTreeCliqueTree G k).induce {t : KTreeNode G k | x ∈ t.1}).Adj
                    ⟨Kv, hxM⟩ ⟨embed M₀, ⟨⟨x, hxv⟩, hxM₀, rfl⟩⟩ := (hKv_adj _).mpr hCNode_eq
                exact ⟨M₀, hxM₀, ha1.reachable⟩
            · rcases hsurj M hMKv with rfl | ⟨M', rfl⟩
              · obtain ⟨M₀, hM₀_sub⟩ := hTD'.exists_subset_bag_of_isClique (Set.toFinite C') hC'_cl
                have hxM₀ : (⟨x, hxv⟩ : ↥({v}ᶜ : Set V)) ∈ M₀.1 :=
                  hM₀_sub (show ⟨x, hxv⟩ ∈ C' from hxM)
                rcases M₀.2.2.2 with h1 | ⟨hkM₀, _⟩
                · have ha2 : ((kTreeCliqueTree G k).induce {t : KTreeNode G k | x ∈ t.1}).Adj
                      ⟨CNode, hxM⟩ ⟨embed M₀, ⟨⟨x, hxv⟩, hxM₀, rfl⟩⟩ :=
                    Or.inl ⟨hCcard,
                      by change (Subtype.val '' M₀.1).ncard = k + 1
                         rw [Set.ncard_image_of_injective _ Subtype.val_injective]; exact h1,
                      by change C ⊆ Subtype.val '' M₀.1
                         rw [← hC'_img]; exact Set.image_mono hM₀_sub⟩
                  exact ⟨M₀, hxM₀, ha2.reachable⟩
                · have heq : C' = M₀.1 := Set.eq_of_subset_of_ncard_le hM₀_sub (by omega) M₀.2.2.1
                  have hCNode_eq : embed M₀ = CNode := Subtype.ext (show (embed M₀).1 = CNode.1 by
                    dsimp only [embed, CNode]; rw [← heq, hC'_img])
                  have hsame : (⟨CNode, hxM⟩ : {t : KTreeNode G k | x ∈ t.1}) =
                      ⟨embed M₀, ⟨⟨x, hxv⟩, hxM₀, rfl⟩⟩ := Subtype.ext hCNode_eq.symm
                  exact ⟨M₀, hxM₀, hsame ▸ SimpleGraph.Reachable.refl _⟩
              · rcases hxM with ⟨y, hy, hyx⟩
                have hy' : y = ⟨x, hxv⟩ := Subtype.ext hyx
                subst hy'
                exact ⟨M', hy, SimpleGraph.Reachable.refl _⟩
          obtain ⟨M₁', hx₁', hr₁⟩ := hto_embed M₁ hx₁
          obtain ⟨M₂', hx₂', hr₂⟩ := hto_embed M₂ hx₂
          let φ : (kTreeCliqueTree G' k).induce {t : KTreeNode G' k | (⟨x,
            hxv⟩ : ↥({v}ᶜ : Set V)) ∈ t.1} →g
              (kTreeCliqueTree G k).induce {t : KTreeNode G k | x ∈ t.1} :=
            { toFun := fun z => ⟨embed z.1, ⟨⟨x, hxv⟩, z.2, rfl⟩⟩
              map_rel' := fun hadj => (hembed_adj _ _).mpr hadj }
          have hr_mid := (hTD'.preconnected_fiber ⟨x, hxv⟩ ⟨M₁', hx₁'⟩ ⟨M₂', hx₂'⟩).map φ
          exact hr₁.trans (hr_mid.trans hr₂.symm)

/-- **Lemma 9 (treehood)**: for every `k`-tree `G` with `k + 1 ≤ Nat.card V`,
`kTreeCliqueTree G k` is a tree. -/
theorem kTreeCliqueTree_isTree {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsInductiveKTree k) (hcard : k + 1 ≤ Nat.card V) :
    (kTreeCliqueTree G k).IsTree :=
  (kTreeCliqueTree_isTreeDecomposition hG hcard).1.isTree

/-- **Lemma 9 (unique centre, `main.tex:584-588`)**: for every `k`-tree `G` with
`k + 1 ≤ Nat.card V`, `kTreeCliqueTree G k` has a unique centre minimizing eccentricity. -/
theorem kTreeCliqueTree_existsUnique_center {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsInductiveKTree k) (hcard : k + 1 ≤ Nat.card V)
    [Fintype (KTreeNode G k)] :
    ∃! R : KTreeNode G k, IsGraphCenter (kTreeCliqueTree G k) R := by
  classical
  have hT := kTreeCliqueTree_isTree hG hcard
  have _ : Nonempty (KTreeNode G k) := hT.connected.nonempty
  refine existsUnique_isGraphCenter_of_bipartite_leaves hT
    (fun M => decide (M.1.ncard = k + 1)) ?_ ?_
  · intro M₁ M₂ hadj
    rcases hadj with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · simp [show M₁.1.ncard ≠ k + 1 by omega, h2]
    · simp [h2, show M₂.1.ncard ≠ k + 1 by omega]
  · intro M hsf
    have hne : M.1.ncard ≠ k + 1 := by simpa using hsf
    have hkM : M.1.ncard = k := by
      rcases M.2.2.2 with h1 | ⟨h2, _⟩
      · exact absurd h1 hne
      · exact h2
    exact two_le_degree_of_kClique hG M hkM

/-! ### Part 4: Lemma 10 — Unique `(k +
  1)`-Colouring Extension and Complete Invariant for Theorem 4 -/

/-- Every `k`-tree is `(k + 1)`-colourable. -/
theorem exists_coloring_of_isInductiveKTree {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsInductiveKTree k) :
    Nonempty (G.Coloring (Fin (k + 1))) := by
  induction hG with
  | @top U hk hfin hcard =>
    classical
    let _ : Fintype U := Fintype.ofFinite U
    have hfc : Fintype.card U = k := by rwa [← Nat.card_eq_fintype_card]
    let e : U ≃ Fin k := Fintype.equivFinOfCardEq hfc
    exact ⟨SimpleGraph.Coloring.mk (fun u => (e u).castSucc) fun {a b} hab => by
      intro heq
      exact hab.ne (e.injective (Fin.castSucc_injective k heq))⟩
  | @addVertex V G v C hC hCfin hCcard hnb hG' ih =>
    classical
    obtain ⟨χ'⟩ := ih
    have _ : Finite ↥({v}ᶜ : Set V) := hG'.finite
    let C' : Finset ↥({v}ᶜ : Set V) := (Set.toFinite (Subtype.val ⁻¹' C)).toFinset
    have hC'_card : C'.card ≤ k := by
      have hvC : v ∉ C := by rw [← hnb]; exact G.loopless.irrefl v
      have hsub : C ⊆ ({v}ᶜ : Set V) := fun x hx hxv => hvC (hxv ▸ hx)
      have himg : Subtype.val '' (Subtype.val ⁻¹' C : Set ↥({v}ᶜ : Set V)) = C :=
        Set.image_preimage_eq_of_subset fun x hx => ⟨⟨x, hsub hx⟩, rfl⟩
      have hnc : (Subtype.val ⁻¹' C : Set ↥({v}ᶜ : Set V)).ncard = k := by
        have := congrArg Set.ncard himg
        rwa [Set.ncard_image_of_injective _ Subtype.val_injective, hCcard] at this
      rw [← Set.ncard_coe_finset C']
      have hcoe : (C' : Set ↥({v}ᶜ : Set V)) = Subtype.val ⁻¹' C := Set.Finite.coe_toFinset _
      rw [hcoe, hnc]
    have hlt : (C'.image χ').card < (Finset.univ : Finset (Fin (k + 1))).card := by
      calc (C'.image χ').card ≤ C'.card := Finset.card_image_le
        _ ≤ k := hC'_card
        _ < k + 1 := Nat.lt_succ_self k
        _ = (Finset.univ : Finset (Fin (k + 1))).card := by simp
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨SimpleGraph.Coloring.mk
      (fun u => if hu : u = v then c₀ else χ' ⟨u, hu⟩) fun {a b} hab => ?_⟩
    by_cases hav : a = v
    · subst hav
      have hbv : b ≠ a := hab.ne'
      simp only [↓reduceDIte, hbv]
      intro heq
      have hbC : (⟨b, hbv⟩ : ↥({a}ᶜ : Set V)) ∈ C' := by
        simp [C', ← hnb, SimpleGraph.mem_neighborSet, hab]
      exact hc₀ (Finset.mem_image.mpr ⟨⟨b, hbv⟩, hbC, heq.symm⟩)
    · by_cases hbv : b = v
      · subst hbv
        simp only [hav, ↓reduceDIte]
        intro heq
        have haC : (⟨a, hav⟩ : ↥({b}ᶜ : Set V)) ∈ C' := by
          simp [C', ← hnb, SimpleGraph.mem_neighborSet, hab.symm]
        exact hc₀ (Finset.mem_image.mpr ⟨⟨a, hav⟩, haC, heq⟩)
      · simp only [hav, hbv, ↓reduceDIte]
        exact χ'.valid hab

/-- Extending a partial injection on a finite type to a permutation of `Fin n`. -/
private theorem exists_perm_comp_eq {α : Type*} [Finite α] {n : ℕ}
    {f g : α → Fin n} (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ σ : Equiv.Perm (Fin n), ∀ x, σ (f x) = g x := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let s : Finset (Fin n) := Finset.univ.image f
  let t : Finset (Fin n) := Finset.univ.image g
  have hst : s.card = t.card := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_image_of_injective _ hg]
  have hcompl : (Finset.univ \ s).card = (Finset.univ \ t).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), hst]
  let eOut : {c : Fin n // c ∉ s} ≃ {c : Fin n // c ∉ t} :=
    Fintype.equivOfCardEq (by
      have hs : Fintype.card {c : Fin n // c ∉ s} = (Finset.univ \ s).card := by
        rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun c => by simp)
      have ht : Fintype.card {c : Fin n // c ∉ t} = (Finset.univ \ t).card := by
        rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun c => by simp)
      rw [hs, ht, hcompl])
  let eF : α ≃ {c : Fin n // c ∈ s} :=
    Equiv.ofBijective (fun x : α => ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩)
      ⟨fun _ _ h => hf (congrArg Subtype.val h), fun ⟨_, hc⟩ => by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc; exact ⟨x, rfl⟩⟩
  let eG : α ≃ {c : Fin n // c ∈ t} :=
    Equiv.ofBijective (fun x : α => ⟨g x, Finset.mem_image_of_mem g (Finset.mem_univ x)⟩)
      ⟨fun _ _ h => hg (congrArg Subtype.val h), fun ⟨_, hc⟩ => by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc; exact ⟨x, rfl⟩⟩
  let eIn := eF.symm.trans eG
  refine ⟨⟨fun c => if hc : c ∈ s then (eIn ⟨c, hc⟩).1 else (eOut ⟨c, hc⟩).1,
    fun c => if hc : c ∈ t then (eIn.symm ⟨c, hc⟩).1 else (eOut.symm ⟨c, hc⟩).1,
    fun c => by by_cases hc : c ∈ s <;> simp [hc, (eIn _).2, (eOut _).2],
    fun c => by by_cases hc : c ∈ t <;> simp [hc, (eIn.symm _).2, (eOut.symm _).2]⟩, fun x => ?_⟩
  have hx : f x ∈ s := Finset.mem_image_of_mem f (Finset.mem_univ x)
  change (if hc : f x ∈ s then (eIn ⟨f x, hc⟩).1 else _) = g x
  simp only [hx, ↓reduceDIte, eIn, Equiv.trans_apply]
  change (eG (eF.symm (eF x))).1 = g x; rw [eF.symm_apply_apply]; rfl

/-- Every proper `(k + 1)`-colouring of a clique `S` is injective on `S`. -/
theorem coloring_injOn_of_isClique {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (χ : G.Coloring (Fin (k + 1))) {S : Set V} (hS : G.IsClique S) :
    Set.InjOn χ S := fun _ ha _ hb heq => by
  by_contra hne
  exact χ.valid (hS ha hb hne) heq

/-- **Lemma 10 (`main.tex:647-676`)**: for any `k`-tree `G` with `k + 1 ≤ Nat.card V`, any node
`R : KTreeNode G k` (either a `k`-clique or a `(k + 1)`-clique, in particular the unique centre),
and any injective `(k + 1)`-colouring `π : R.1 → Fin (k + 1)`, there is a **unique** proper
`(k + 1)`-colouring `χ` of `G` extending `π`. -/
theorem existsUnique_coloring_extending {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsInductiveKTree k) (hcard : k + 1 ≤ Nat.card V)
    (R : KTreeNode G k) (π : R.1 → Fin (k + 1)) (hπ : Function.Injective π) :
    ∃! χ : G.Coloring (Fin (k + 1)), ∀ x : R.1, χ x.1 = π x := by
  classical
  have hTD := (kTreeCliqueTree_isTreeDecomposition hG hcard).1
  have hT := hTD.isTree
  obtain ⟨χ₀⟩ := exists_coloring_of_isInductiveKTree hG
  let _ : Fintype R.1 := R.2.2.1.fintype
  have hχ₀_inj : Function.Injective (fun x : R.1 => χ₀ x.1) := fun a b h =>
    Subtype.ext (coloring_injOn_of_isClique χ₀ R.2.1 a.2 b.2 h)
  obtain ⟨σ, hσ⟩ := exists_perm_comp_eq hχ₀_inj hπ
  let χ : G.Coloring (Fin (k + 1)) :=
    SimpleGraph.Coloring.mk (fun v => σ (χ₀ v)) fun {a b} hab h =>
      χ₀.valid hab (σ.injective h)
  refine ⟨χ, fun x => hσ x, fun χ' hχ' => ?_⟩
  -- Uniqueness: prove by induction on `d = (kTreeCliqueTree G k).dist R M` that `χ'` and `χ`
  -- agree on every vertex in `M.1`!
  have hbag_eq : ∀ d (M : KTreeNode G k), (kTreeCliqueTree G k).dist R M = d →
      ∀ v ∈ M.1, χ' v = χ v := by
    intro d
    induction d with
    | zero =>
      intro M hd v hv
      have hMR : M = R := (hT.connected.dist_eq_zero_iff.mp hd).symm
      subst hMR
      exact (hχ' ⟨v, hv⟩).trans (hσ ⟨v, hv⟩).symm
    | succ d ih =>
      intro M hd v hv
      have hne : M ≠ R := fun heq => by subst heq; simp at hd
      let P := hT.treeParent R M
      have hch : hT.IsChild R P M := hT.isChild_treeParent hne
      have hdP : (kTreeCliqueTree G k).dist R P = d := by
        have := (hT.isChild_iff_adj_and_dist_eq.mp hch).2; omega
      have hP_eq : ∀ u ∈ P.1, χ' u = χ u := ih P hdP
      rcases hch.adj with ⟨hPk, hMk1, hPM⟩ | ⟨hMk, hPk1, hMP⟩
      · -- `P` is a `k`-clique contained in the `(k + 1)`-clique `M`!
        by_cases hvP : v ∈ P.1
        · exact hP_eq v hvP
        · -- `χ'` and `χ` are both bijections `M.1 → Fin (k + 1)` agreeing on `P.1`, hence at `v`!
          let _ : Fintype M.1 := M.2.2.1.fintype
          have hM_fcard : Fintype.card M.1 = k + 1 := by
            rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hMk1
          have hbij : Function.Bijective (fun x : M.1 => χ x.1) :=
            (Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun a b h => Subtype.ext (coloring_injOn_of_isClique χ M.2.1 a.2 b.2 h),
               by rw [hM_fcard, Fintype.card_fin]⟩
          obtain ⟨⟨u, huM⟩, hu_eq⟩ := hbij.2 (χ' v)
          by_cases huP : u ∈ P.1
          · exfalso
            have hsame : χ' u = χ' v := (hP_eq u huP).trans hu_eq
            have huv : u = v := coloring_injOn_of_isClique χ' M.2.1 (hPM huP) hv hsame
            exact hvP (huv ▸ huP)
          · have hdiff1 : (M.1 \ P.1).ncard = 1 := by
              have := Set.ncard_sdiff_add_ncard_of_subset hPM M.2.2.1; omega
            have huv : u = v := by
              obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hdiff1
              have h1 : u ∈ ({z} : Set V) := hz ▸ ⟨huM, huP⟩
              have h2 : v ∈ ({z} : Set V) := hz ▸ ⟨hv, hvP⟩
              exact h1.trans h2.symm
            dsimp only at hu_eq; rw [← hu_eq, huv]
      · exact hP_eq v (hMP hv)
  exact DFunLike.ext _ _ fun v => by
    obtain ⟨M, hvM⟩ := hTD.exists_mem_of_vertex v
    exact hbag_eq _ M rfl v hvM

private theorem missingColor_nonempty {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (χ : G.Coloring (Fin (k + 1))) {S : Set V} (hfin : S.Finite) (hcard : S.ncard = k) :
    (Finset.univ \ hfin.toFinset.image χ).Nonempty := by
  classical
  have hlt : (hfin.toFinset.image χ).card < (Finset.univ : Finset (Fin (k + 1))).card := by
    calc (hfin.toFinset.image χ).card ≤ hfin.toFinset.card := Finset.card_image_le
      _ = k := by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hcard]
      _ < k + 1 := Nat.lt_succ_self k
      _ = (Finset.univ : Finset (Fin (k + 1))).card := by simp
  obtain ⟨c, hc1, hc2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨c, Finset.mem_sdiff.mpr ⟨hc1, hc2⟩⟩

/-- The unique colour in `Fin (k + 1)` missing from a proper `(k + 1)`-colouring `χ` on a
`k`-clique `S`. -/
noncomputable def missingColor {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (χ : G.Coloring (Fin (k + 1))) {S : Set V} (_hS : G.IsClique S) (hfin : S.Finite)
    (hcard : S.ncard = k) : Fin (k + 1) :=
  (missingColor_nonempty χ hfin hcard).choose

theorem missingColor_notMem {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (χ : G.Coloring (Fin (k + 1))) {S : Set V} (hS : G.IsClique S) (hfin : S.Finite)
    (hcard : S.ncard = k) :
    ∀ v ∈ S, χ v ≠ missingColor χ hS hfin hcard := fun v hv heq => by
  classical
  have hmem := Finset.mem_sdiff.mp (missingColor_nonempty χ hfin hcard).choose_spec
  exact hmem.2 (Finset.mem_image.mpr ⟨v, hfin.mem_toFinset.mpr hv, heq⟩)

theorem missingColor_eq_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (χ : G.Coloring (Fin (k + 1))) {S : Set V} (hS : G.IsClique S) (hfin : S.Finite)
    (hcard : S.ncard = k) (c : Fin (k + 1)) :
    c = missingColor χ hS hfin hcard ↔ ∀ v ∈ S, χ v ≠ c := by
  classical
  constructor
  · rintro rfl; exact missingColor_notMem χ hS hfin hcard
  · intro hc
    have himg : (hfin.toFinset.image χ).card = k := by
      rw [Finset.card_image_of_injOn (fun a ha b hb =>
        coloring_injOn_of_isClique χ hS (hfin.mem_toFinset.mp ha) (hfin.mem_toFinset.mp hb))]
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hcard]
    have hsdiff : (Finset.univ \ hfin.toFinset.image χ).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        himg]
      omega
    obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hsdiff
    have h1 : c ∈ ({c₀} : Finset (Fin (k + 1))) := hc₀ ▸ Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ c, fun h => by
        obtain ⟨v, hv, hvc⟩ := Finset.mem_image.mp h
        exact hc v (hfin.mem_toFinset.mp hv) hvc⟩
    have h2 : missingColor χ hS hfin hcard ∈ ({c₀} : Finset (Fin (k + 1))) := hc₀ ▸
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
        obtain ⟨v, hv, hvc⟩ := Finset.mem_image.mp h
        exact missingColor_notMem χ hS hfin hcard v (hfin.mem_toFinset.mp hv) hvc⟩
    exact (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm

/-- Canonical node label on `kTreeCliqueTree G k` induced by a proper `(k + 1)`-colouring `χ`
(`main.tex:666-672`): `(k + 1)`-cliques receive label `k + 1` (encoding `k + 2`), and each
`k`-clique receives the unique missing colour `∈ {0, ..., k}` (encoding `{1, ..., k + 1}`). -/
@[expose]
noncomputable def kTreeNodeLabel {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (χ : G.Coloring (Fin (k + 1))) (M : KTreeNode G k) : ℕ :=
  if h : M.1.ncard = k then (missingColor χ M.2.1 M.2.2.1 h).val else k + 1

/-- Formula for `kTreeNodeLabel χ M`. -/
theorem kTreeNodeLabel_eq {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (χ : G.Coloring (Fin (k + 1))) (M : KTreeNode G k) :
    kTreeNodeLabel χ M =
      if h : M.1.ncard = k then (missingColor χ M.2.1 M.2.2.1 h).val else k + 1 := by
  rfl

/-- Every `(k + 1)`-clique contains a unique vertex of each colour `c : Fin (k + 1)`. -/
theorem existsUnique_mem_of_color {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (χ : G.Coloring (Fin (k + 1))) {M : KTreeNode G k} (hM : M.1.ncard = k + 1)
    (c : Fin (k + 1)) :
    ∃! v : V, v ∈ M.1 ∧ χ v = c := by
  let _ : Fintype M.1 := M.2.2.1.fintype
  have hM_fcard : Fintype.card M.1 = k + 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hM
  have hbij : Function.Bijective (fun x : M.1 => χ x.1) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h => Subtype.ext (coloring_injOn_of_isClique χ M.2.1 a.2 b.2 h),
       by rw [hM_fcard, Fintype.card_fin]⟩
  obtain ⟨⟨v, hv⟩, hvc⟩ := hbij.2 c
  exact ⟨v, ⟨hv, hvc⟩, fun w ⟨hw, hwc⟩ =>
    coloring_injOn_of_isClique χ M.2.1 hw hv (hwc.trans hvc.symm)⟩

/-- In a `k`-tree with `k + 1 ≤ Nat.card V`, two `(k + 1)`-cliques `M₁, M₂` contain the SAME
vertex of colour `c` if and only if no `k`-clique on the unique tree path between `M₁` and `M₂`
has `kTreeNodeLabel χ P = c.val`. -/
theorem same_color_vertex_iff_path_label_ne {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsInductiveKTree k) (hcard : k + 1 ≤ Nat.card V)
    (χ : G.Coloring (Fin (k + 1))) {M₁ M₂ : KTreeNode G k}
    (hM₁ : M₁.1.ncard = k + 1) (hM₂ : M₂.1.ncard = k + 1)
    {v₁ v₂ : V} (hv₁ : v₁ ∈ M₁.1) (hv₂ : v₂ ∈ M₂.1) (hc₁ : χ v₁ = χ v₂) :
    v₁ = v₂ ↔ ∀ P ∈ ((kTreeCliqueTree_isTree hG hcard).uniquePath M₁ M₂).support,
      kTreeNodeLabel χ P ≠ (χ v₁).val := by
  have hTD := (kTreeCliqueTree_isTreeDecomposition hG hcard).1
  have hT := hTD.isTree
  constructor
  · rintro rfl P hP
    have hvP : v₁ ∈ P.1 :=
      (hT.preconnected_induce_iff_forall_isPath_subset.mp (hTD.preconnected_fiber v₁))
        hv₁ hv₂ (hT.uniquePath_isPath M₁ M₂) hP
    unfold kTreeNodeLabel
    split_ifs with hkP
    · intro heq
      have hce : χ v₁ = missingColor χ P.2.1 P.2.2.1 hkP := Fin.ext heq.symm
      exact missingColor_notMem χ P.2.1 P.2.2.1 hkP v₁ hvP hce
    · exact Nat.ne_of_gt (χ v₁).isLt
  · intro hpath
    -- Induct on `d = (hT.uniquePath M₁ M₂).length`!
    have hind : ∀ d (A B : KTreeNode G k) (hA : A.1.ncard = k + 1) (hB : B.1.ncard = k + 1)
        (a b : V) (ha : a ∈ A.1) (hb : b ∈ B.1) (hab : χ a = χ b),
        (hT.uniquePath A B).length = d →
        (∀ P ∈ (hT.uniquePath A B).support, kTreeNodeLabel χ P ≠ (χ a).val) →
        a = b := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro A B hA hB a b ha hb hab hlen hpl
        rcases Nat.eq_zero_or_pos d with rfl | hpos
        · have hAB : A = B :=
            hT.connected.dist_eq_zero_iff.mp (by rw [← hT.uniquePath_length_eq_dist, hlen])
          subst hAB
          exact coloring_injOn_of_isClique χ A.2.1 ha hb hab
        · cases hp : hT.uniquePath A B with
          | nil => rw [hp] at hlen; simp at hlen; omega
          | @cons _ P _ hAP q =>
            have hPk : P.1.ncard = k ∧ P.1 ⊆ A.1 := by
              rcases hAP with ⟨h1, _, _⟩ | ⟨h1, _, hsub⟩
              · omega
              · exact ⟨h1, hsub⟩
            cases hq : q with
            | nil => omega
            | @cons _ A' _ hPA' r =>
              have hA'k1 : A'.1.ncard = k + 1 ∧ P.1 ⊆ A'.1 := by
                rcases hPA' with ⟨_, h2, hsub⟩ | ⟨_, h2, _⟩
                · exact ⟨h2, hsub⟩
                · omega
              have hP_ne : kTreeNodeLabel χ P ≠ (χ a).val := hpl P (by
                rw [hp, SimpleGraph.Walk.support_cons]
                exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
              have hmc_ne : missingColor χ P.2.1 P.2.2.1 hPk.1 ≠ χ a := fun heq =>
                hP_ne (by unfold kTreeNodeLabel; simp [hPk.1, heq])
              have hw_ex : ∃ w ∈ P.1, χ w = χ a := by
                by_contra hno; push Not at hno
                exact hmc_ne ((missingColor_eq_iff χ P.2.1 P.2.2.1 hPk.1 (χ a)).mpr hno).symm
              obtain ⟨w, hwP, hwc⟩ := hw_ex
              have haw : a = w := coloring_injOn_of_isClique χ A.2.1 ha (hPk.2 hwP) hwc.symm
              subst haw
              have hr_eq : r = hT.uniquePath A' B :=
                hT.uniquePath_eq_of_isPath (hq ▸ (hp ▸ hT.uniquePath_isPath A B).of_cons).of_cons
              have hr_len : (hT.uniquePath A' B).length = d - 2 := by
                rw [← hr_eq]
                rw [hp, hq, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons] at hlen
                omega
              refine ih (d - 2) (by omega) A' B hA'k1.1 hB a b (hA'k1.2 hwP) hb hab hr_len
                fun Q hQ => hpl Q (by
                  rw [hp, hq, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons]
                  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hr_eq ▸ hQ)))
    exact hind _ M₁ M₂ hM₁ hM₂ v₁ v₂ hv₁ hv₂ hc₁ rfl hpath

private theorem kTreeNodeLabel_eq_succ_iff {W : Type*} {H : SimpleGraph W} {k : ℕ}
    (χ : H.Coloring (Fin (k + 1))) (M : KTreeNode H k) :
    kTreeNodeLabel χ M = k + 1 ↔ M.1.ncard = k + 1 := by
  unfold kTreeNodeLabel; split_ifs with hkM
  · have hlt := (missingColor χ M.2.1 M.2.2.1 hkM).isLt; constructor <;> intro h <;> omega
  · rcases M.2.2.2 with h | ⟨h, _⟩
    · simp [h]
    · exact absurd h hkM

private theorem exists_kPlusOne_node_mem {W : Type*} {H : SimpleGraph W} {k : ℕ}
    (hH : H.IsInductiveKTree k) (hTD : H.IsTreeDecomposition (kTreeCliqueTree H k) Subtype.val)
    (v : W) : ∃ M : KTreeNode H k, M.1.ncard = k + 1 ∧ v ∈ M.1 := by
  obtain ⟨M, hvM⟩ := hTD.exists_mem_of_vertex v
  rcases M.2.2.2 with h1 | ⟨hkM, hdeg⟩
  · exact ⟨M, h1, hvM⟩
  · have _ : Finite W := hH.finite
    rw [SimpleGraph.kCliqueDegree_def] at hdeg
    have hpos : 0 < Nat.card {w : W // w ∉ M.1 ∧ H.IsClique (insert w M.1)} := by omega
    obtain ⟨⟨w, hwn, hwcl⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    exact ⟨⟨insert w M.1, hwcl, M.2.2.1.insert w,
      Or.inl (by rw [Set.ncard_insert_of_notMem hwn M.2.2.1, hkM])⟩,
      by rw [Set.ncard_insert_of_notMem hwn M.2.2.1, hkM], Set.mem_insert_of_mem w hvM⟩

/-- **Complete Invariant for Theorem 4 (`main.tex:666-688`)**: two `k`-trees `G₁, G₂` with at least
`k + 1` vertices are isomorphic if and only if there exist proper `(k + 1)`-colourings `χ₁, χ₂`
and an isomorphism `ψ : kTreeCliqueTree G₁ k ≃g kTreeCliqueTree G₂ k` preserving
`kTreeNodeLabel` (and automatically mapping the unique centre to the unique centre). -/
theorem kTree_iso_iff_exists_coloring_treeIso {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {k : ℕ}
    (hG₁ : G₁.IsInductiveKTree k) (hG₂ : G₂.IsInductiveKTree k)
    (hcard₁ : k + 1 ≤ Nat.card V₁) (hcard₂ : k + 1 ≤ Nat.card V₂) :
    Nonempty (G₁ ≃g G₂) ↔
      ∃ (χ₁ : G₁.Coloring (Fin (k + 1))) (χ₂ : G₂.Coloring (Fin (k + 1)))
        (ψ : kTreeCliqueTree G₁ k ≃g kTreeCliqueTree G₂ k),
        ∀ M : KTreeNode G₁ k, kTreeNodeLabel χ₂ (ψ M) = kTreeNodeLabel χ₁ M := by
  classical
  constructor
  · rintro ⟨φ⟩
    obtain ⟨χ₂⟩ := exists_coloring_of_isInductiveKTree hG₂
    let χ₁ : G₁.Coloring (Fin (k + 1)) :=
      SimpleGraph.Coloring.mk (fun v => χ₂ (φ v)) fun hab => χ₂.valid (φ.map_rel_iff.mpr hab)
    refine ⟨χ₁, χ₂, kTreeCliqueTreeIso k φ, fun M => ?_⟩
    unfold kTreeNodeLabel
    have hcard_eq : (kTreeCliqueTreeIso k φ M).1.ncard = M.1.ncard :=
      Set.ncard_image_of_injective M.1 φ.injective
    by_cases hkM : M.1.ncard = k
    · simp only [hkM, hcard_eq.trans hkM, ↓reduceDIte]
      congr 1; symm; rw [missingColor_eq_iff]
      rintro _ ⟨v, hv, rfl⟩; exact missingColor_notMem χ₁ M.2.1 M.2.2.1 hkM v hv
    · simp only [hkM, hcard_eq.symm ▸ hkM, ↓reduceDIte]
  · rintro ⟨χ₁, χ₂, ψ, hlab⟩
    have hTD₁ := (kTreeCliqueTree_isTreeDecomposition hG₁ hcard₁).1
    have hTD₂ := (kTreeCliqueTree_isTreeDecomposition hG₂ hcard₂).1
    have hT₁ := hTD₁.isTree
    have hT₂ := hTD₂.isTree
    have hcard_pres : ∀ M : KTreeNode G₁ k, (ψ M).1.ncard = k + 1 ↔ M.1.ncard = k + 1 := fun M => by
      rw [← kTreeNodeLabel_eq_succ_iff χ₂ (ψ M), hlab M, kTreeNodeLabel_eq_succ_iff χ₁ M]
    have hex_bag₁ := exists_kPlusOne_node_mem hG₁ hTD₁
    have hex_bag₂ := exists_kPlusOne_node_mem hG₂ hTD₂
    -- Define `toFun : V₁ → V₂` and `invFun : V₂ → V₁` via unique colour-matching in
    -- `(k+1)`-cliques!
    let toFun (v : V₁) : V₂ :=
      let M := (hex_bag₁ v).choose
      let hM := (hcard_pres M).mpr (hex_bag₁ v).choose_spec.1
      (existsUnique_mem_of_color χ₂ hM (χ₁ v)).choose
    have htoFun_spec : ∀ (v : V₁) (M : KTreeNode G₁ k) (hM : M.1.ncard = k + 1), v ∈ M.1 →
        toFun v ∈ (ψ M).1 ∧ χ₂ (toFun v) = χ₁ v := by
      intro v M hM hvM
      let M₀ := (hex_bag₁ v).choose
      have hM₀ : M₀.1.ncard = k + 1 := (hex_bag₁ v).choose_spec.1
      have hvM₀ : v ∈ M₀.1 := (hex_bag₁ v).choose_spec.2
      have hψM₀ : (ψ M₀).1.ncard = k + 1 := (hcard_pres M₀).mpr hM₀
      have hψM : (ψ M).1.ncard = k + 1 := (hcard_pres M).mpr hM
      have h0 := (existsUnique_mem_of_color χ₂ hψM₀ (χ₁ v)).choose_spec.1
      obtain ⟨w, ⟨hwM, hwc⟩, _⟩ := existsUnique_mem_of_color χ₂ hψM (χ₁ v)
      have hsame : toFun v = w := by
        rw [same_color_vertex_iff_path_label_ne hG₂ hcard₂ χ₂ hψM₀ hψM h0.1 hwM
          (h0.2.trans hwc.symm)]
        intro Q hQ
        have hpath_map : (hT₁.uniquePath M₀ M).map ψ.toHom = hT₂.uniquePath (ψ M₀) (ψ M) :=
          hT₂.uniquePath_eq_of_isPath ((hT₁.uniquePath_isPath M₀ M).map ψ.injective)
        rw [← hpath_map, SimpleGraph.Walk.support_map, List.mem_map] at hQ
        obtain ⟨P, hP, rfl⟩ := hQ
        change kTreeNodeLabel χ₂ (ψ P) ≠ (χ₂ (toFun v)).val
        rw [hlab P, h0.2]
        exact (same_color_vertex_iff_path_label_ne hG₁ hcard₁ χ₁ hM₀ hM hvM₀ hvM rfl).mp rfl P hP
      exact hsame ▸ ⟨hwM, hwc⟩
    let invFun (w : V₂) : V₁ :=
      let M := (hex_bag₂ w).choose
      let hM : (ψ.symm M).1.ncard = k + 1 := by
        have := hcard_pres (ψ.symm M); rw [ψ.apply_symm_apply] at this
        exact this.mp (hex_bag₂ w).choose_spec.1
      (existsUnique_mem_of_color χ₁ hM (χ₂ w)).choose
    have hinvFun_spec : ∀ (w : V₂) (M : KTreeNode G₂ k) (hM : M.1.ncard = k + 1), w ∈ M.1 →
        invFun w ∈ (ψ.symm M).1 ∧ χ₁ (invFun w) = χ₂ w := by
      intro w M hM hwM
      let M₀ := (hex_bag₂ w).choose
      have hM₀ := (hex_bag₂ w).choose_spec.1; have hwM₀ := (hex_bag₂ w).choose_spec.2
      have hψM₀ : (ψ.symm M₀).1.ncard = k + 1 := by
        have := hcard_pres (ψ.symm M₀); rw [ψ.apply_symm_apply] at this; exact this.mp hM₀
      have hψM : (ψ.symm M).1.ncard = k + 1 := by
        have := hcard_pres (ψ.symm M); rw [ψ.apply_symm_apply] at this; exact this.mp hM
      have h0 := (existsUnique_mem_of_color χ₁ hψM₀ (χ₂ w)).choose_spec.1
      obtain ⟨v, ⟨hvM, hvc⟩, _⟩ := existsUnique_mem_of_color χ₁ hψM (χ₂ w)
      have hsame : invFun w = v := by
        rw [same_color_vertex_iff_path_label_ne hG₁ hcard₁ χ₁ hψM₀ hψM h0.1 hvM
          (h0.2.trans hvc.symm)]
        intro P hP
        have hpath_map :
            (hT₂.uniquePath M₀ M).map ψ.symm.toHom = hT₁.uniquePath (ψ.symm M₀) (ψ.symm M) :=
          hT₁.uniquePath_eq_of_isPath ((hT₂.uniquePath_isPath M₀ M).map ψ.symm.injective)
        rw [← hpath_map, SimpleGraph.Walk.support_map, List.mem_map] at hP
        obtain ⟨Q, hQ, rfl⟩ := hP
        have hlab_symm : kTreeNodeLabel χ₁ (ψ.symm Q) = kTreeNodeLabel χ₂ Q := by
          have := hlab (ψ.symm Q); rw [ψ.apply_symm_apply] at this; exact this.symm
        change kTreeNodeLabel χ₁ (ψ.symm Q) ≠ (χ₁ (invFun w)).val
        rw [hlab_symm, h0.2]
        exact (same_color_vertex_iff_path_label_ne hG₂ hcard₂ χ₂ hM₀ hM hwM₀ hwM rfl).mp rfl Q hQ
      exact hsame ▸ ⟨hvM, hvc⟩
    have hleft : Function.LeftInverse invFun toFun := fun v => by
      obtain ⟨M, hM, hvM⟩ := hex_bag₁ v; have h1 := htoFun_spec v M hM hvM
      have h2 := hinvFun_spec (toFun v) (ψ M) ((hcard_pres M).mpr hM) h1.1
      rw [ψ.symm_apply_apply] at h2
      exact coloring_injOn_of_isClique χ₁ M.2.1 h2.1 hvM (h2.2.trans h1.2)
    have hright : Function.RightInverse invFun toFun := fun w => by
      obtain ⟨M, hM, hwM⟩ := hex_bag₂ w; have h1 := hinvFun_spec w M hM hwM
      have hM' : (ψ.symm M).1.ncard = k + 1 := by
        have := hcard_pres (ψ.symm M); rw [ψ.apply_symm_apply] at this; exact this.mp hM
      have h2 := htoFun_spec (invFun w) (ψ.symm M) hM' h1.1; rw [ψ.apply_symm_apply] at h2
      exact coloring_injOn_of_isClique χ₂ M.2.1 h2.1 hwM (h2.2.trans h1.2)
    refine ⟨{ toEquiv := ⟨toFun, invFun, hleft, hright⟩, map_rel_iff' := fun {a b} => ?_ }⟩
    constructor
    · intro hadj; obtain ⟨S, hScl, hSfin, hSc, haS, hbS⟩ := hG₂.exists_clique_of_adj hcard₂ hadj
      let M : KTreeNode G₂ k := ⟨S, hScl, hSfin, Or.inl hSc⟩
      have h1 := hinvFun_spec (toFun a) M hSc haS; rw [hleft a] at h1
      have h2 := hinvFun_spec (toFun b) M hSc hbS; rw [hleft b] at h2
      exact (ψ.symm M).2.1 h1.1 h2.1 (fun h => hadj.ne (congrArg toFun h))
    · intro hadj; obtain ⟨S, hScl, hSfin, hSc, haS, hbS⟩ := hG₁.exists_clique_of_adj hcard₁ hadj
      let M : KTreeNode G₁ k := ⟨S, hScl, hSfin, Or.inl hSc⟩
      exact (ψ M).2.1 (htoFun_spec a M hSc haS).1 (htoFun_spec b M hSc hbS).1
        (fun h => hadj.ne (hleft.injective h))

end Papers.arxiv_2408_10338
