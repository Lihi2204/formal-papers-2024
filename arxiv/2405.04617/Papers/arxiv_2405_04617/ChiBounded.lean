module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tara Abrishami, Marcin Briański, Jadwiga
   Czyżewska, Rose McCarty, Martin Milanič, Paweł Rzążewski, Bartosz Walczak, "Excluding a
   Clique or a Biclique in Graphs of Bounded Induced Matching Treewidth", arXiv:2405.04617,
   https://arxiv.org/abs/2405.04617, DOI: https://doi.org/10.1137/24m1659960. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2405_04617.Preliminaries
public import Papers.arxiv_2405_04617.RamseyLemmas

import PaperLib.Combinatorics.HereditaryGraph.ChiBounded
import PaperLib.Combinatorics.SimpleGraph.SubtreeHull
import PaperLib.Combinatorics.StructuralDecomposition.TreeMedian
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# $\chi$-Boundedness of Graph Classes of Bounded Induced Matching Treewidth

This module formalizes under standard Lean axioms the layering bound, edge-seeded breadth-first
search layerings, tree decomposition fringe separation, quantitative Ramsey $\chi$-bounding
recurrence, and $\chi$-boundedness of classes of bounded induced matching treewidth from
`arXiv:2405.04617`:

1. **Graph layerings and parity product coloring**: `IsLayering`, `colorable_two_mul_of_isLayering`,
   `chromaticNumber_le_two_mul_iSup_of_isLayering`, and
   `chromaticNumber_le_two_mul_sup_of_isLayering` over arbitrary vertex types.
2. **Edge-seeded breadth-first search layerings**: `edgeBfsPrefix` and `edgeBfsLayer` seeded at an
   adjacent pair $\{u_0, v_0\}$, prefix decomposition, pairwise disjointness, prefix connectedness,
   adjacent-layer distance $\le 1$, absence of edges between $L_0 \cup \cdots \cup L_{i-2}$ and
   $L_i$, and exhaustion on finite connected graphs.
3. **Quantitative $\chi$-bounding recurrence and tree-decomposition claims**: `treeMuChiBound`,
   `treeMu_induce_sharedLayer_le` ($\mathrm{tree}\text{-}\mu(G[A]) \le \mu - 1$),
   `exists_closest_separator_of_disjoint_preconnected`, `exists_bag_superset_minimalDominating`,
   and `ncard_minimalDominating_lt` ($|D| < R(\omega + 1, \omega + 1, \mu + 1)$).
4. **Main quantitative bound, $\chi$-boundedness theorem, and intended-domain witnesses**:
   `colorable_treeMuChiBound`, `chromaticNumber_le_treeMuChiBound`,
   `chromaticNumber_le_treeMuChiBound_self`, `isChiBoundedClass_of_hasBoundedTreeMuClass`,
   `treeMuLeClass`, and concrete witnesses for `treeMuLeClass 1` via $K_{t,t}$ ($t \ge 1$) and
   $C_5$.

## Main declarations

* Layerings: `IsLayering`, `colorable_two_mul_of_isLayering`,
  `chromaticNumber_le_two_mul_iSup_of_isLayering`, `chromaticNumber_le_two_mul_sup_of_isLayering`.
* Edge-seeded BFS: `edgeBfsPrefix`, `edgeBfsLayer`, `iUnion_le_edgeBfsLayer_eq_edgeBfsPrefix`,
  `pairwise_disjoint_edgeBfsLayer`, `connected_induce_edgeBfsPrefix`,
  `adj_edgeBfsLayer_abs_sub_le_one`, `not_adj_edgeBfsPrefix_edgeBfsLayer`,
  `edgeBfsLayer_subset_openNeighborhood_pred`, `edgeBfsPrefix_natCard_eq_univ`,
  `isLayering_edgeBfsLayer`.
* $\chi$-bounding recurrence and claims: `treeMuChiBound`, `treeMuChiBound_eq_of_ge`,
  `one_le_treeMuChiBound`, `treeMuChiBound_mono`, `treeMu_induce_sharedLayer_le`,
  `exists_closest_separator_of_disjoint_preconnected`, `exists_bag_superset_minimalDominating`,
  `ncard_minimalDominating_lt`.
* Main theorems and witnesses: `colorable_treeMuChiBound`, `chromaticNumber_le_treeMuChiBound`,
  `chromaticNumber_le_treeMuChiBound_self`, `isChiBoundedClass_of_hasBoundedTreeMuClass`,
  `treeMuLeClass`, `isChiBoundedClass_treeMuLeClass`,
  `not_hasBoundedTreeAlphaClass_treeMuLeClass_one`, `treeMu_cycleGraph_five`,
  `treeMuLeClass_one_witness`.

## Source correspondence

Corresponds to `arXiv:2405.04617`:
* `chibdd.tex` lines 1–23 — `IsLayering`,
  `colorable_two_mul_of_isLayering`, `chromaticNumber_le_two_mul_iSup_of_isLayering`,
  `chromaticNumber_le_two_mul_sup_of_isLayering`.
* `chibdd.tex` lines 40–67 — `edgeBfsPrefix`, `edgeBfsLayer`, `isLayering_edgeBfsLayer`,
  `treeMu_induce_sharedLayer_le`.
* `chibdd.tex` lines 69–106 —
  `exists_closest_separator_of_disjoint_preconnected`, `exists_bag_superset_minimalDominating`,
  `ncard_minimalDominating_lt`.
* `chibdd.tex` lines 28–119 & `intro.tex` lines 65–68 — `treeMuChiBound`,
  `colorable_treeMuChiBound`, `chromaticNumber_le_treeMuChiBound`,
  `isChiBoundedClass_of_hasBoundedTreeMuClass`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_04617

open Function
open scoped SimpleGraph

universe u

/-! ### 1. Graph Layerings and Parity Product Coloring -/

section Layerings

/-- A *layering* of a simple graph `G` of length `t + 1` is a partition `L : Fin (t + 1) → Set V`
of `V` into pairwise disjoint sets covering `Set.univ` such that adjacent vertices lie in layers
whose indices differ by at most `1`. -/
def IsLayering {V : Type*} (G : SimpleGraph V) {t : ℕ} (L : Fin (t + 1) → Set V) : Prop :=
  ((⋃ i : Fin (t + 1), L i) = Set.univ ∧ Pairwise (Disjoint on L)) ∧
    ∀ ⦃u v : V⦄ ⦃i j : Fin (t + 1)⦄, G.Adj u v → u ∈ L i → v ∈ L j →
      |(i.1 : ℤ) - (j.1 : ℤ)| ≤ 1
/-- Definitional expansion of `IsLayering`. -/
lemma isLayering_def {V : Type*} (G : SimpleGraph V) {t : ℕ} (L : Fin (t + 1) → Set V) :
    IsLayering G L =
      (((⋃ i : Fin (t + 1), L i) = Set.univ ∧ Pairwise (Disjoint on L)) ∧
        ∀ ⦃u v : V⦄ ⦃i j : Fin (t + 1)⦄, G.Adj u v → u ∈ L i → v ∈ L j →
          |(i.1 : ℤ) - (j.1 : ℤ)| ≤ 1) := rfl
/-- Logical characterization of `IsLayering`. -/
@[simp, grind =]
lemma isLayering_iff {V : Type*} {G : SimpleGraph V} {t : ℕ} {L : Fin (t + 1) → Set V} :
    IsLayering G L ↔
      ((⋃ i : Fin (t + 1), L i) = Set.univ ∧ Pairwise (Disjoint on L)) ∧
        ∀ ⦃u v : V⦄ ⦃i j : Fin (t + 1)⦄, G.Adj u v → u ∈ L i → v ∈ L j →
          |(i.1 : ℤ) - (j.1 : ℤ)| ≤ 1 := Iff.rfl
/-- The layers of a layering cover `Set.univ`. -/
lemma IsLayering.iUnion_eq_univ {V : Type*} {G : SimpleGraph V} {t : ℕ}
    {L : Fin (t + 1) → Set V} (hL : IsLayering G L) :
    (⋃ i : Fin (t + 1), L i) = Set.univ := hL.1.1
/-- Distinct layers of a layering are disjoint. -/
lemma IsLayering.pairwise_disjoint {V : Type*} {G : SimpleGraph V} {t : ℕ}
    {L : Fin (t + 1) → Set V} (hL : IsLayering G L) :
    Pairwise (Disjoint on L) := hL.1.2
/-- Every vertex belongs to at least one layer of a layering. -/
lemma IsLayering.exists_mem {V : Type*} {G : SimpleGraph V} {t : ℕ}
    {L : Fin (t + 1) → Set V} (hL : IsLayering G L) (v : V) :
    ∃ i : Fin (t + 1), v ∈ L i :=
  Set.mem_iUnion.mp (hL.iUnion_eq_univ.symm ▸ Set.mem_univ v)
/-- Adjacent vertices in a layering belong to layers whose indices differ by at most `1`. -/
lemma IsLayering.abs_sub_le_one {V : Type*} {G : SimpleGraph V} {t : ℕ}
    {L : Fin (t + 1) → Set V} (hL : IsLayering G L) {u v : V} {i j : Fin (t + 1)}
    (hadj : G.Adj u v) (hu : u ∈ L i) (hv : v ∈ L j) :
    |(i.1 : ℤ) - (j.1 : ℤ)| ≤ 1 := hL.2 hadj hu hv

/-- If `L` is a layering of `G` and every induced layer `G.induce (L i)` is `k`-colorable, then
`G` is `(2 * k)`-colorable via the parity-indexed product coloring `v ↦ (φ_i(v), i mod 2)`. -/
theorem colorable_two_mul_of_isLayering {V : Type*} {G : SimpleGraph V} {t k : ℕ}
    {L : Fin (t + 1) → Set V} (hL : IsLayering G L)
    (hcol : ∀ i : Fin (t + 1), (G.induce (L i)).Colorable k) :
    G.Colorable (2 * k) := by
  classical
  let φ : ∀ i : Fin (t + 1), (G.induce (L i)).Coloring (Fin k) := fun i ↦ (hcol i).some
  let idx : V → Fin (t + 1) := fun v ↦ Classical.choose (hL.exists_mem v)
  have hidx : ∀ v : V, v ∈ L (idx v) := fun v ↦ Classical.choose_spec (hL.exists_mem v)
  let C : G.Coloring (Fin k × Fin 2) :=
    SimpleGraph.Coloring.mk
      (fun v ↦ (φ (idx v) ⟨v, hidx v⟩, ⟨(idx v).1 % 2, Nat.mod_lt _ (by decide)⟩))
      (fun {u v} hadj heq ↦ by
        have hsame : ∀ (i j : Fin (t + 1)) (hu : u ∈ L i) (hv : v ∈ L j),
            i = j → φ i ⟨u, hu⟩ = φ j ⟨v, hv⟩ → False := by
          rintro i _ hu hv rfl hfst
          have hadj' : (G.induce (L i)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
          exact (φ i).valid hadj' hfst
        by_cases hij : idx u = idx v
        · exact hsame (idx u) (idx v) (hidx u) (hidx v) hij (congrArg Prod.fst heq)
        · have habs := abs_le.mp (hL.abs_sub_le_one hadj (hidx u) (hidx v))
          have hne : (idx u).1 ≠ (idx v).1 := Fin.val_ne_of_ne hij
          have hmod : (idx u).1 % 2 = (idx v).1 % 2 :=
            congrArg (fun p : Fin k × Fin 2 ↦ p.2.1) heq
          omega)
  have hcard : Fintype.card (Fin k × Fin 2) = 2 * k := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
  exact hcard ▸ C.colorable

/-- **Folklore Layering Chromatic Bound (`Finset.sup` form)**: for every layering `L` of `G`,
$\chi(G) \le 2 \max_{0 \le i \le t} \chi(G[L_i])$. -/
theorem chromaticNumber_le_two_mul_sup_of_isLayering {V : Type*} {G : SimpleGraph V} {t : ℕ}
    {L : Fin (t + 1) → Set V} (hL : IsLayering G L) :
    G.chromaticNumber ≤
      2 * Finset.univ.sup fun i : Fin (t + 1) ↦ (G.induce (L i)).chromaticNumber := by
  set M : ℕ∞ := Finset.univ.sup fun i : Fin (t + 1) ↦ (G.induce (L i)).chromaticNumber
  by_cases hM : M = ⊤
  · rw [hM, ENat.mul_top (by decide : (2 : ℕ∞) ≠ 0)]; exact le_top
  · let k : ℕ := M.toNat
    have hk : (k : ℕ∞) = M := ENat.natCast_toNat hM
    have hcol : ∀ i : Fin (t + 1), (G.induce (L i)).Colorable k := fun i ↦ by
      rw [← SimpleGraph.chromaticNumber_le_iff_colorable, hk]
      exact Finset.le_sup (f := fun j : Fin (t + 1) ↦ (G.induce (L j)).chromaticNumber)
        (Finset.mem_univ i)
    have hG : G.chromaticNumber ≤ ((2 * k : ℕ) : ℕ∞) :=
      (colorable_two_mul_of_isLayering hL hcol).chromaticNumber_le
    rwa [Nat.cast_mul, Nat.cast_ofNat, hk] at hG

/-- **Folklore Layering Chromatic Bound (`iSup` form)**: for every layering `L` of `G`,
$\chi(G) \le 2 \sup_{i} \chi(G[L_i])$. -/
theorem chromaticNumber_le_two_mul_iSup_of_isLayering {V : Type*} {G : SimpleGraph V} {t : ℕ}
    {L : Fin (t + 1) → Set V} (hL : IsLayering G L) :
    G.chromaticNumber ≤ 2 * ⨆ i : Fin (t + 1), (G.induce (L i)).chromaticNumber :=
  (chromaticNumber_le_two_mul_sup_of_isLayering hL).trans <|
    mul_le_mul_right (Finset.sup_le fun i _ ↦
      le_iSup (fun j : Fin (t + 1) ↦ (G.induce (L j)).chromaticNumber) i) 2

end Layerings

/-! ### 2. Edge-Seeded Breadth-First Search Layering -/

section EdgeBfsLayering

/-- Cumulative prefix $L_0 \cup \cdots \cup L_i$ of the breadth-first search layering of `G`
seeded at the vertex pair `{u₀, v₀}`. -/
def edgeBfsPrefix {V : Type*} (G : SimpleGraph V) (u₀ v₀ : V) : ℕ → Set V
  | 0 => {u₀, v₀}
  | i + 1 => edgeBfsPrefix G u₀ v₀ i ∪ openNeighborhood G (edgeBfsPrefix G u₀ v₀ i)
/-- Zero-th prefix of an edge-seeded BFS layering. -/
@[simp] lemma edgeBfsPrefix_zero {V : Type*} (G : SimpleGraph V) (u₀ v₀ : V) :
    edgeBfsPrefix G u₀ v₀ 0 = {u₀, v₀} := rfl
/-- Successor step of `edgeBfsPrefix`. -/
@[simp] lemma edgeBfsPrefix_succ {V : Type*} (G : SimpleGraph V) (u₀ v₀ : V) (i : ℕ) :
    edgeBfsPrefix G u₀ v₀ (i + 1) =
      edgeBfsPrefix G u₀ v₀ i ∪ openNeighborhood G (edgeBfsPrefix G u₀ v₀ i) := rfl

/-- Individual layer $L_i$ of the breadth-first search layering of `G` seeded at `{u₀, v₀}`,
with $L_0 = \{u_0, v_0\}$ and $L_{i+1} = N_G(L_0 \cup \cdots \cup L_i)$. -/
def edgeBfsLayer {V : Type*} (G : SimpleGraph V) (u₀ v₀ : V) : ℕ → Set V
  | 0 => {u₀, v₀}
  | i + 1 => openNeighborhood G (edgeBfsPrefix G u₀ v₀ i)
/-- Zero-th layer of an edge-seeded BFS layering. -/
@[simp] lemma edgeBfsLayer_zero {V : Type*} (G : SimpleGraph V) (u₀ v₀ : V) :
    edgeBfsLayer G u₀ v₀ 0 = {u₀, v₀} := rfl
/-- Successor layer of an edge-seeded BFS layering. -/
@[simp] lemma edgeBfsLayer_succ {V : Type*} (G : SimpleGraph V) (u₀ v₀ : V) (i : ℕ) :
    edgeBfsLayer G u₀ v₀ (i + 1) = openNeighborhood G (edgeBfsPrefix G u₀ v₀ i) := rfl

/-- Monotonicity of `edgeBfsPrefix` in the step index. -/
lemma edgeBfsPrefix_mono {V : Type*} (G : SimpleGraph V) (u₀ v₀ : V) :
    Monotone (edgeBfsPrefix G u₀ v₀) :=
  monotone_nat_of_le_succ fun _ ↦ Set.subset_union_left
/-- The seed pair `{u₀, v₀}` is contained in every prefix `edgeBfsPrefix G u₀ v₀ i`. -/
lemma pair_subset_edgeBfsPrefix {V : Type*} (G : SimpleGraph V) (u₀ v₀ : V) (i : ℕ) :
    ({u₀, v₀} : Set V) ⊆ edgeBfsPrefix G u₀ v₀ i :=
  edgeBfsPrefix_zero G u₀ v₀ ▸ edgeBfsPrefix_mono G u₀ v₀ (Nat.zero_le i)
/-- Every BFS layer `edgeBfsLayer G u₀ v₀ i` is contained in `edgeBfsPrefix G u₀ v₀ i`. -/
lemma edgeBfsLayer_subset_edgeBfsPrefix {V : Type*} (G : SimpleGraph V) (u₀ v₀ : V) (i : ℕ) :
    edgeBfsLayer G u₀ v₀ i ⊆ edgeBfsPrefix G u₀ v₀ i := by
  cases i <;> [exact Set.Subset.rfl; exact Set.subset_union_right]
/-- Layer `i + 1` is disjoint from `edgeBfsPrefix G u₀ v₀ i`. -/
lemma disjoint_edgeBfsLayer_succ_edgeBfsPrefix {V : Type*} (G : SimpleGraph V) (u₀ v₀ : V)
    (i : ℕ) : Disjoint (edgeBfsLayer G u₀ v₀ (i + 1)) (edgeBfsPrefix G u₀ v₀ i) :=
  disjoint_openNeighborhood_self G (edgeBfsPrefix G u₀ v₀ i)
/-- Any neighbor of a vertex in `edgeBfsPrefix G u₀ v₀ i` lies in
`edgeBfsPrefix G u₀ v₀ (i + 1)`. -/
lemma mem_edgeBfsPrefix_succ_of_adj {V : Type*} {G : SimpleGraph V} {u₀ v₀ u v : V} {i : ℕ}
    (hu : u ∈ edgeBfsPrefix G u₀ v₀ i) (hadj : G.Adj u v) :
    v ∈ edgeBfsPrefix G u₀ v₀ (i + 1) := by
  by_cases hv : v ∈ edgeBfsPrefix G u₀ v₀ i
  · exact Or.inl hv
  · exact Or.inr (mem_openNeighborhood_iff.mpr ⟨hv, u, hu, hadj⟩)

/-- The union of `edgeBfsLayer G u₀ v₀ j` over `j ≤ i` equals `edgeBfsPrefix G u₀ v₀ i`. -/
theorem iUnion_le_edgeBfsLayer_eq_edgeBfsPrefix {V : Type*} (G : SimpleGraph V) (u₀ v₀ : V)
    (i : ℕ) : (⋃ j ≤ i, edgeBfsLayer G u₀ v₀ j) = edgeBfsPrefix G u₀ v₀ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    refine Set.Subset.antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)
    · obtain ⟨j, hj, hvj⟩ := Set.mem_iUnion₂.mp hv
      rcases Nat.of_le_succ hj with hle | rfl
      · exact Or.inl (ih ▸ Set.mem_iUnion₂.mpr ⟨j, hle, hvj⟩)
      · exact Or.inr hvj
    · rcases hv with hv_pre | hv_open
      · obtain ⟨j, hj, hvj⟩ := Set.mem_iUnion₂.mp (ih.symm ▸ hv_pre)
        exact Set.mem_iUnion₂.mpr ⟨j, Nat.le_succ_of_le hj, hvj⟩
      · exact Set.mem_iUnion₂.mpr ⟨i + 1, le_rfl, hv_open⟩

/-- The layers `edgeBfsLayer G u₀ v₀` are pairwise disjoint. -/
theorem pairwise_disjoint_edgeBfsLayer {V : Type*} (G : SimpleGraph V) (u₀ v₀ : V) :
    Pairwise (Disjoint on edgeBfsLayer G u₀ v₀) := by
  have hlt : ∀ {i j : ℕ}, i < j → Disjoint (edgeBfsLayer G u₀ v₀ i) (edgeBfsLayer G u₀ v₀ j) := by
    intro i j hij
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact (disjoint_edgeBfsLayer_succ_edgeBfsPrefix G u₀ v₀ k).symm.mono_left
      ((edgeBfsLayer_subset_edgeBfsPrefix G u₀ v₀ i).trans
        (edgeBfsPrefix_mono G u₀ v₀ (by omega)))
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h <;> [exact hlt h; exact (hlt h).symm]

/-- When `G.Adj u₀ v₀`, every vertex in `edgeBfsPrefix G u₀ v₀ i` has a neighbor inside
`edgeBfsPrefix G u₀ v₀ i`. -/
theorem exists_adj_mem_edgeBfsPrefix {V : Type*} {G : SimpleGraph V} {u₀ v₀ : V}
    (h₀ : G.Adj u₀ v₀) {i : ℕ} {v : V} (hv : v ∈ edgeBfsPrefix G u₀ v₀ i) :
    ∃ u ∈ edgeBfsPrefix G u₀ v₀ i, G.Adj u v := by
  induction i with
  | zero => rcases hv with rfl | rfl <;> [exact ⟨v₀, Or.inr rfl, h₀.symm⟩;
      exact ⟨u₀, Or.inl rfl, h₀⟩]
  | succ i ih =>
    rcases hv with hv_pre | hv_open
    · obtain ⟨u, hu, hadj⟩ := ih hv_pre; exact ⟨u, Or.inl hu, hadj⟩
    · obtain ⟨_, u, hu, hadj⟩ := mem_openNeighborhood_iff.mp hv_open
      exact ⟨u, Or.inl hu, hadj⟩

/-- When `G.Adj u₀ v₀`, every prefix `edgeBfsPrefix G u₀ v₀ i` induces a connected subgraph of
`G`. -/
theorem connected_induce_edgeBfsPrefix {V : Type*} {G : SimpleGraph V} {u₀ v₀ : V}
    (h₀ : G.Adj u₀ v₀) (i : ℕ) : (G.induce (edgeBfsPrefix G u₀ v₀ i)).Connected := by
  have hreach : ∀ (j : ℕ) (w : edgeBfsPrefix G u₀ v₀ j),
      (G.induce (edgeBfsPrefix G u₀ v₀ j)).Reachable
        ⟨u₀, pair_subset_edgeBfsPrefix G u₀ v₀ j (Or.inl rfl)⟩ w := by
    intro j
    induction j with
    | zero => rintro ⟨w, rfl | rfl⟩ <;> [exact SimpleGraph.Reachable.refl _;
        exact SimpleGraph.Adj.reachable h₀]
    | succ j ih =>
      let ι : G.induce (edgeBfsPrefix G u₀ v₀ j) →g
          G.induce (edgeBfsPrefix G u₀ v₀ (j + 1)) := ⟨fun x ↦ ⟨x.1, Or.inl x.2⟩, id⟩
      rintro ⟨w, hw_pre | hw_open⟩
      · exact (ih ⟨w, hw_pre⟩).map ι
      · obtain ⟨_, u, hu, hadj⟩ := mem_openNeighborhood_iff.mp hw_open
        exact ((ih ⟨u, hu⟩).map ι).trans (SimpleGraph.Adj.reachable hadj)
  exact (SimpleGraph.connected_iff _).mpr
    ⟨fun a b ↦ (hreach i a).symm.trans (hreach i b),
      ⟨⟨u₀, pair_subset_edgeBfsPrefix G u₀ v₀ i (Or.inl rfl)⟩⟩⟩

/-- Any edge of `G` between `edgeBfsLayer G u₀ v₀ i` and `edgeBfsLayer G u₀ v₀ j` satisfies
`|(i : ℤ) - (j : ℤ)| ≤ 1`. -/
theorem adj_edgeBfsLayer_abs_sub_le_one {V : Type*} {G : SimpleGraph V} {u₀ v₀ u v : V}
    {i j : ℕ} (hadj : G.Adj u v) (hu : u ∈ edgeBfsLayer G u₀ v₀ i)
    (hv : v ∈ edgeBfsLayer G u₀ v₀ j) : |(i : ℤ) - (j : ℤ)| ≤ 1 := by
  have hno_gap : ∀ {a b : ℕ} {x y : V}, G.Adj x y →
      x ∈ edgeBfsLayer G u₀ v₀ a → y ∈ edgeBfsLayer G u₀ v₀ b → ¬ (a + 2 ≤ b) := by
    intro a b x y hxy hx hy hab
    obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
    have hy_pre : y ∈ edgeBfsPrefix G u₀ v₀ k :=
      edgeBfsPrefix_mono G u₀ v₀ (by omega : a + 1 ≤ k)
        (mem_edgeBfsPrefix_succ_of_adj (edgeBfsLayer_subset_edgeBfsPrefix G u₀ v₀ a hx) hxy)
    exact Set.disjoint_left.mp (disjoint_edgeBfsLayer_succ_edgeBfsPrefix G u₀ v₀ k) hy hy_pre
  have h1 := hno_gap hadj hu hv
  have h2 := hno_gap hadj.symm hv hu
  rw [abs_le]; omega

/-- For `2 ≤ i`, no edge of `G` joins `edgeBfsPrefix G u₀ v₀ (i - 2)` and
`edgeBfsLayer G u₀ v₀ i`. -/
theorem not_adj_edgeBfsPrefix_edgeBfsLayer {V : Type*} {G : SimpleGraph V} {u₀ v₀ u v : V}
    {i : ℕ} (hi : 2 ≤ i) (hu : u ∈ edgeBfsPrefix G u₀ v₀ (i - 2))
    (hv : v ∈ edgeBfsLayer G u₀ v₀ i) : ¬ G.Adj u v := by
  intro hadj
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  exact Set.disjoint_left.mp (disjoint_edgeBfsLayer_succ_edgeBfsPrefix G u₀ v₀ (k + 1)) hv
    (mem_edgeBfsPrefix_succ_of_adj hu hadj)

/-- For `1 ≤ i`, every vertex in `edgeBfsLayer G u₀ v₀ i` lies in the open neighborhood of the
preceding layer `edgeBfsLayer G u₀ v₀ (i - 1)`. -/
theorem edgeBfsLayer_subset_openNeighborhood_pred {V : Type*} (G : SimpleGraph V) (u₀ v₀ : V)
    {i : ℕ} (hi : 1 ≤ i) :
    edgeBfsLayer G u₀ v₀ i ⊆ openNeighborhood G (edgeBfsLayer G u₀ v₀ (i - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  cases m with
  | zero => exact Set.Subset.rfl
  | succ k =>
    intro v hv
    obtain ⟨hv_not_pre, u, hu_pre, hadj⟩ := mem_openNeighborhood_iff.mp hv
    have hv_not_layer : v ∉ edgeBfsLayer G u₀ v₀ (k + 1) :=
      fun h ↦ hv_not_pre (edgeBfsLayer_subset_edgeBfsPrefix G u₀ v₀ (k + 1) h)
    rcases hu_pre with hu_old | hu_prev
    · exact False.elim (hv_not_pre (mem_edgeBfsPrefix_succ_of_adj hu_old hadj))
    · exact mem_openNeighborhood_iff.mpr ⟨hv_not_layer, u, hu_prev, hadj⟩

private lemma mem_edgeBfsPrefix_add_length_of_walk {V : Type*} {G : SimpleGraph V} {u₀ v₀ : V} :
    ∀ {u v : V} {k : ℕ}, u ∈ edgeBfsPrefix G u₀ v₀ k → ∀ (p : G.Walk u v),
      v ∈ edgeBfsPrefix G u₀ v₀ (k + p.length)
  | _, _, _, hu, .nil => by simpa using hu
  | _, _, _, hu, .cons hadj q => by
    have hq := mem_edgeBfsPrefix_add_length_of_walk (mem_edgeBfsPrefix_succ_of_adj hu hadj) q
    simpa [SimpleGraph.Walk.length_cons, Nat.add_assoc, Nat.add_comm 1] using hq

/-- On a finite connected graph `G`, the prefix `edgeBfsPrefix G u₀ v₀ (Nat.card V)` exhausts
`Set.univ`. -/
theorem edgeBfsPrefix_natCard_eq_univ {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (u₀ v₀ : V) : edgeBfsPrefix G u₀ v₀ (Nat.card V) = Set.univ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine Set.eq_univ_of_forall fun v ↦ ?_
  obtain ⟨p, hp⟩ := (hconn u₀ v).some.toPath
  have hmem : v ∈ edgeBfsPrefix G u₀ v₀ p.length := by
    simpa using mem_edgeBfsPrefix_add_length_of_walk (k := 0) (Or.inl rfl) p
  have hnodup := hp.support_nodup.length_le_card
  rw [SimpleGraph.Walk.length_support, ← Nat.card_eq_fintype_card] at hnodup
  exact edgeBfsPrefix_mono G u₀ v₀ (by omega) hmem

/-- On a finite connected graph `G`, `fun i : Fin (Nat.card V + 1) ↦ edgeBfsLayer G u₀ v₀ i.1`
is a layering of `G`. -/
theorem isLayering_edgeBfsLayer {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (u₀ v₀ : V) :
    IsLayering G (fun i : Fin (Nat.card V + 1) ↦ edgeBfsLayer G u₀ v₀ i.1) := by
  refine ⟨⟨?_, fun _ _ hij ↦ pairwise_disjoint_edgeBfsLayer G u₀ v₀ (Fin.val_ne_of_ne hij)⟩,
    fun _ _ _ _ hadj hu hv ↦ adj_edgeBfsLayer_abs_sub_le_one hadj hu hv⟩
  rw [← edgeBfsPrefix_natCard_eq_univ hconn u₀ v₀,
    ← iUnion_le_edgeBfsLayer_eq_edgeBfsPrefix G u₀ v₀ (Nat.card V)]
  ext v; simp only [Set.mem_iUnion, Fin.exists_iff, Nat.lt_succ_iff]

end EdgeBfsLayering

/-! ### 3. Quantitative $\chi$-Bounding Function, Shared-Bag Layer, and Dominating Set Claim -/

section QuantitativeBoundAndClaims

/-- Explicit quantitative $\chi$-bounding function `f(μ, ω)` for finite graphs `G` satisfying
`treeMu G ≤ μ` and `G.cliqueNum ≤ ω`. -/
noncomputable def treeMuChiBound : ℕ → ℕ → ℕ
  | 0 => fun _ ↦ 1
  | μ' + 1 => Nat.rec 1 fun ω' acc ↦
      match ω' with
      | 0 => 1
      | ω'' + 1 =>
          2 * (treeMuChiBound μ' (ω'' + 2) +
            (SimpleGraph.multicolorCliqueRamsey ![ω'' + 3, ω'' + 3, μ' + 2] - 1) * acc)
/-- Base equation `treeMuChiBound 0 ω = 1`. -/
@[simp] lemma treeMuChiBound_zero_left (ω : ℕ) : treeMuChiBound 0 ω = 1 := rfl
/-- Base equation `treeMuChiBound μ 0 = 1`. -/
@[simp] lemma treeMuChiBound_zero_right (μ : ℕ) : treeMuChiBound μ 0 = 1 := by cases μ <;> rfl
/-- Base equation `treeMuChiBound μ 1 = 1`. -/
@[simp] lemma treeMuChiBound_one_right (μ : ℕ) : treeMuChiBound μ 1 = 1 := by cases μ <;> rfl
/-- Structural step equation of `treeMuChiBound` at `(μ' + 1, ω'' + 2)`. -/
lemma treeMuChiBound_succ_add_two (μ' ω'' : ℕ) :
    treeMuChiBound (μ' + 1) (ω'' + 2) =
      2 * (treeMuChiBound μ' (ω'' + 2) +
        (SimpleGraph.multicolorCliqueRamsey ![ω'' + 3, ω'' + 3, μ' + 2] - 1) *
          treeMuChiBound (μ' + 1) (ω'' + 1)) := rfl

/-- Recurrence equation for `treeMuChiBound μ ω` whenever `1 ≤ μ` and `2 ≤ ω`. -/
theorem treeMuChiBound_eq_of_ge {μ ω : ℕ} (hμ : 1 ≤ μ) (hω : 2 ≤ ω) :
    treeMuChiBound μ ω =
      2 * (treeMuChiBound (μ - 1) ω +
        (SimpleGraph.multicolorCliqueRamsey ![ω + 1, ω + 1, μ + 1] - 1) *
          treeMuChiBound μ (ω - 1)) := by
  obtain ⟨μ', rfl⟩ : ∃ μ', μ = μ' + 1 := ⟨μ - 1, by omega⟩
  obtain ⟨ω'', rfl⟩ : ∃ ω'', ω = ω'' + 2 := ⟨ω - 2, by omega⟩
  simp only [Nat.add_sub_cancel]; rfl

/-- Strict positivity `1 ≤ treeMuChiBound μ ω` for all `μ, ω : ℕ`. -/
theorem one_le_treeMuChiBound (μ ω : ℕ) : 1 ≤ treeMuChiBound μ ω := by
  induction μ generalizing ω with
  | zero => simp
  | succ μ' ih =>
    rcases ω with _ | _ | ω'' <;> [simp; simp;
      (rw [treeMuChiBound_succ_add_two]; have := ih (ω'' + 2); omega)]

/-- Joint monotonicity of `treeMuChiBound` in both arguments `μ` and `ω`. -/
theorem treeMuChiBound_mono {μ₁ μ₂ ω₁ ω₂ : ℕ} (hμ : μ₁ ≤ μ₂) (hω : ω₁ ≤ ω₂) :
    treeMuChiBound μ₁ ω₁ ≤ treeMuChiBound μ₂ ω₂ := by
  suffices ∀ s, ∀ {a₁ a₂ b₁ b₂ : ℕ}, a₂ + b₂ = s → a₁ ≤ a₂ → b₁ ≤ b₂ →
      treeMuChiBound a₁ b₁ ≤ treeMuChiBound a₂ b₂ from this (μ₂ + ω₂) rfl hμ hω
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a₁ a₂ b₁ b₂ hs ha hb
    rcases Nat.eq_zero_or_pos a₁ with rfl | ha₁
    · simpa using one_le_treeMuChiBound a₂ b₂
    · rcases le_or_gt b₁ 1 with hb₁ | hb₁
      · have hb_val : treeMuChiBound a₁ b₁ = 1 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb₁ with rfl | rfl <;> simp
        rw [hb_val]; exact one_le_treeMuChiBound a₂ b₂
      · have ha₁' : 1 ≤ a₁ := ha₁
        have hb₁' : 2 ≤ b₁ := hb₁
        rw [treeMuChiBound_eq_of_ge ha₁' hb₁',
          treeMuChiBound_eq_of_ge (ha₁'.trans ha) (hb₁'.trans hb)]
        have hleft := ih ((a₂ - 1) + b₂) (by omega) rfl (by omega : a₁ - 1 ≤ a₂ - 1) hb
        have hright := ih (a₂ + (b₂ - 1)) (by omega) rfl ha (by omega : b₁ - 1 ≤ b₂ - 1)
        have hR : SimpleGraph.multicolorCliqueRamsey ![b₁ + 1, b₁ + 1, a₁ + 1] ≤
            SimpleGraph.multicolorCliqueRamsey ![b₂ + 1, b₂ + 1, a₂ + 1] :=
          SimpleGraph.multicolorCliqueRamsey_mono fun c ↦ by fin_cases c <;> simp <;> omega
        exact Nat.mul_le_mul_left 2
          (Nat.add_le_add hleft (Nat.mul_le_mul (Nat.sub_le_sub_right hR 1) hright))

/-- Monotonicity of `treeMuChiBound` in `μ` for fixed `ω`. -/
lemma treeMuChiBound_mono_left (ω : ℕ) : Monotone (fun μ ↦ treeMuChiBound μ ω) :=
  fun _ _ hμ ↦ treeMuChiBound_mono hμ le_rfl
/-- Monotonicity of `treeMuChiBound` in `ω` for fixed `μ`. -/
lemma treeMuChiBound_mono_right (μ : ℕ) : Monotone (treeMuChiBound μ) :=
  fun _ _ hω ↦ treeMuChiBound_mono le_rfl hω

/-- **Shared-bag layer claim**: given a tree decomposition `(T, β)` of `G` with
`decompMatchingWidth G β ≤ μ` (`1 ≤ μ`) and `2 ≤ i`, the set `A` of vertices in
`edgeBfsLayer G u₀ v₀ i` whose bag-fibers meet `bagFiber β (edgeBfsPrefix G u₀ v₀ (i - 2))`
satisfies `treeMu (G.induce A) ≤ μ - 1`. -/
theorem treeMu_induce_sharedLayer_le {V I : Type*} [Finite V] {G : SimpleGraph V}
    {T : SimpleGraph I} {β : I → Set V} (hTD : G.IsTreeDecomposition T β) {u₀ v₀ : V}
    (h₀ : G.Adj u₀ v₀) {i μ : ℕ} (hi : 2 ≤ i) (hμ : 1 ≤ μ)
    (hw : decompMatchingWidth G β ≤ μ) :
    treeMu (G.induce {v ∈ edgeBfsLayer G u₀ v₀ i |
      ∃ x ∈ SimpleGraph.bagFiber β (edgeBfsPrefix G u₀ v₀ (i - 2)), v ∈ β x}) ≤ μ - 1 := by
  set L' : Set V := edgeBfsPrefix G u₀ v₀ (i - 2)
  set T'_verts : Set I := SimpleGraph.bagFiber β L'
  set A : Set V := {v ∈ edgeBfsLayer G u₀ v₀ i | ∃ x ∈ T'_verts, v ∈ β x}
  have hT'_conn : (T.induce T'_verts).Connected :=
    hTD.connected_bagFiber (connected_induce_edgeBfsPrefix h₀ (i - 2))
  have hT' : (T.induce T'_verts).IsTree := ⟨hT'_conn, hTD.isTree.isAcyclic.induce T'_verts⟩
  let β' : T'_verts → Set A := fun x ↦ {v : A | v.1 ∈ β x.1}
  have hTD' : (G.induce A).IsTreeDecomposition (T.induce T'_verts) β' := by
    rw [SimpleGraph.isTreeDecomposition_iff]
    refine ⟨hT', ?_, ?_, ?_⟩
    · ext ⟨v, hv⟩
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Subtype.exists, β', Set.mem_ofPred_eq]
      obtain ⟨x, hxT', hxv⟩ := hv.2; exact ⟨x, hxT', hxv⟩
    · intro u v hadj
      let F : Fin 3 → Set I := ![{x : I | u.1 ∈ β x}, {x : I | v.1 ∈ β x}, T'_verts]
      have hpre : ∀ k : Fin 3, (T.induce (F k)).Preconnected := fun k ↦ by
        fin_cases k
        exacts [hTD.preconnected_fiber u.1, hTD.preconnected_fiber v.1, hT'_conn.preconnected]
      have hinter : ∀ a b : Fin 3, (F a ∩ F b).Nonempty := fun a b ↦ by
        obtain ⟨xu, hxuT', hxu⟩ := u.2.2; obtain ⟨xv, hxvT', hxv⟩ := v.2.2
        obtain ⟨xuv, hxuv_u, hxuv_v⟩ := hTD.exists_bag_of_adj hadj
        fin_cases a <;> fin_cases b
        exacts [⟨xu, hxu, hxu⟩, ⟨xuv, hxuv_u, hxuv_v⟩, ⟨xu, hxu, hxuT'⟩,
          ⟨xuv, hxuv_v, hxuv_u⟩, ⟨xv, hxv, hxv⟩, ⟨xv, hxv, hxvT'⟩,
          ⟨xu, hxuT', hxu⟩, ⟨xv, hxvT', hxv⟩, ⟨xu, hxuT', hxuT'⟩]
      obtain ⟨x, hx⟩ := hTD.isTree.iInter_nonempty_of_preconnected hpre hinter
      exact ⟨⟨x, Set.mem_iInter.mp hx 2⟩, Set.mem_iInter.mp hx 0, Set.mem_iInter.mp hx 1⟩
    · intro v
      rw [hT'.preconnected_induce_iff_forall_isPath_subset]
      intro r t hr ht p hp s hs
      let ι : T.induce T'_verts →g T := ⟨Subtype.val, id⟩
      have hpeq : p.map ι = hTD.isTree.uniquePath r.1 t.1 :=
        hTD.isTree.uniquePath_eq_of_isPath (hp.map Subtype.coe_injective)
      have hsT : s.1 ∈ (hTD.isTree.uniquePath r.1 t.1).support := by
        rw [← hpeq, SimpleGraph.Walk.support_map]; exact List.mem_map_of_mem hs
      exact hTD.mem_bag_of_mem_uniquePath hr ht hsT
  refine (treeMu_le_decompMatchingWidth hTD').trans (decompMatchingWidth_le_iff.mpr fun x ↦ ?_)
  rw [touchingMatchingNum_le_iff]
  intro M hM ht
  by_contra! hgt
  obtain ⟨v, hvβ, hvL'⟩ := SimpleGraph.mem_bagFiber_iff.mp x.2
  obtain ⟨u, huL', hadj_uv⟩ := exists_adj_mem_edgeBfsPrefix h₀ hvL'
  let ιA : G.induce A ↪g G := SimpleGraph.Embedding.induce A
  let MG : Set (Sym2 V) := Sym2.map ιA '' M
  have hMG : G.IsInducedMatching MG := hM.of_embedding ιA
  have hMG_card : MG.ncard = M.ncard :=
    Set.ncard_image_of_injective M (Sym2.map.injective ιA.injective)
  have hMG_touches : Touches MG (β x.1) := ht.image_map_of_preimage
  have hMG_mem_layer : ∀ e ∈ MG, ∀ w ∈ e, w ∈ edgeBfsLayer G u₀ v₀ i := by
    rintro _ ⟨_, _, rfl⟩ _ hw
    obtain ⟨a, _, rfl⟩ := Sym2.mem_map.mp hw; exact a.2.1
  have hdisj_L' : Disjoint L' (edgeBfsLayer G u₀ v₀ i) := by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
    exact (disjoint_edgeBfsLayer_succ_edgeBfsPrefix G u₀ v₀ (k + 1)).symm.mono_left
      (edgeBfsPrefix_mono G u₀ v₀ (by omega))
  have huv_notMem : s(u, v) ∉ MG := fun hmem ↦
    Set.disjoint_left.mp hdisj_L' huL' (hMG_mem_layer s(u, v) hmem u (Sym2.mem_mk_left u v))
  let M' : Set (Sym2 V) := insert s(u, v) MG
  have hM'_card : M'.ncard = M.ncard + 1 := by
    rw [Set.ncard_insert_of_notMem huv_notMem (Set.toFinite MG), hMG_card]
  have hM'_ind : G.IsInducedMatching M' := by
    rw [SimpleGraph.isInducedMatching_iff]
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne w₁ hw₁ w₂ hw₂ ↦ ?_⟩
    · rcases Set.mem_insert_iff.mp he with rfl | heG
      exacts [hadj_uv, hMG.subset_edgeSet heG]
    · rcases Set.mem_insert_iff.mp he₁ with rfl | he₁G <;>
        rcases Set.mem_insert_iff.mp he₂ with rfl | he₂G
      · exact False.elim (hne rfl)
      · have hw₁_L' : w₁ ∈ L' := by rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> assumption
        have hw₂_Li : w₂ ∈ edgeBfsLayer G u₀ v₀ i := hMG_mem_layer e₂ he₂G w₂ hw₂
        exact ⟨fun heq ↦ Set.disjoint_left.mp hdisj_L' hw₁_L' (heq ▸ hw₂_Li),
          not_adj_edgeBfsPrefix_edgeBfsLayer hi hw₁_L' hw₂_Li⟩
      · have hw₁_Li : w₁ ∈ edgeBfsLayer G u₀ v₀ i := hMG_mem_layer e₁ he₁G w₁ hw₁
        have hw₂_L' : w₂ ∈ L' := by rcases Sym2.mem_iff.mp hw₂ with rfl | rfl <;> assumption
        exact ⟨fun heq ↦ Set.disjoint_left.mp hdisj_L' hw₂_L' (heq.symm ▸ hw₁_Li),
          fun hadj ↦ not_adj_edgeBfsPrefix_edgeBfsLayer hi hw₂_L' hw₁_Li hadj.symm⟩
      · exact (SimpleGraph.isInducedMatching_iff.mp hMG).2 he₁G he₂G hne hw₁ hw₂
  have hM'_touches : Touches M' (β x.1) := touches_iff.mpr fun e he ↦ by
    rcases Set.mem_insert_iff.mp he with rfl | heG
    exacts [⟨v, hvβ, Sym2.mem_mk_right u v⟩, touches_iff.mp hMG_touches e heG]
  have hle := (ncard_le_decompMatchingWidth_of_touches hM'_ind x.1 hM'_touches).trans hw
  omega

/-- **Closest-node separator lemma in trees**: if `F₁` and `F₂` are nonempty disjoint path-closed
subsets of a tree `T`, then choosing `(x, y) ∈ F₁ × F₂` minimizing `T.dist x y` yields a node
`x ∈ F₁` that lies on `hT.uniquePath x' y'` for every `x' ∈ F₁` and `y' ∈ F₂`. -/
theorem exists_closest_separator_of_disjoint_preconnected {I : Type*} {T : SimpleGraph I}
    (hT : T.IsTree) {F₁ F₂ : Set I} (hF₁ : F₁.Nonempty) (hF₂ : F₂.Nonempty)
    (hdisj : Disjoint F₁ F₂) (hpre₁ : (T.induce F₁).Preconnected)
    (hpre₂ : (T.induce F₂).Preconnected) :
    ∃ x ∈ F₁, ∀ x' ∈ F₁, ∀ y' ∈ F₂, x ∈ (hT.uniquePath x' y').support := by
  obtain ⟨a₀, ha₀⟩ := hF₁; obtain ⟨b₀, hb₀⟩ := hF₂
  obtain ⟨x, hx, y, hy, hmin_eq⟩ := Nat.sInf_mem
    (s := {d : ℕ | ∃ a ∈ F₁, ∃ b ∈ F₂, T.dist a b = d}) ⟨T.dist a₀ b₀, a₀, ha₀, b₀, hb₀, rfl⟩
  have hmin : ∀ a ∈ F₁, ∀ b ∈ F₂, T.dist x y ≤ T.dist a b :=
    fun a ha b hb ↦ hmin_eq ▸ Nat.sInf_le ⟨a, ha, b, hb, rfl⟩
  refine ⟨x, hx, fun x' hx' y' hy' ↦ ?_⟩
  set m := hT.median x' x y
  have hm_F₁ : m ∈ F₁ :=
    (hT.preconnected_induce_iff_forall_isPath_subset.mp hpre₁) hx' hx
      (hT.uniquePath_isPath x' x) (hT.median_mem_uniquePath_left x' x y)
  have hadd : T.dist x m + T.dist m y = T.dist x y :=
    hT.dist_add_dist_eq_of_mem_uniquePath_support (hT.median_mem_uniquePath_mid x' x y)
  have hle := hmin m hm_F₁ y hy
  have hxm : x = m := hT.connected.dist_eq_zero_iff.mp (by omega)
  have hx_path : x ∈ (hT.pathSubgraph x' y).verts :=
    (hT.mem_verts_pathSubgraph_iff).mpr (hxm ▸ hT.median_mem_uniquePath_right x' x y)
  rcases hT.verts_pathSubgraph_subset_union x' y' y hx_path with hx_x'y' | hx_y'y
  · exact (hT.mem_verts_pathSubgraph_iff).mp hx_x'y'
  · have hx_F₂ : x ∈ F₂ :=
      (hT.preconnected_induce_iff_forall_isPath_subset.mp hpre₂) hy' hy
        (hT.uniquePath_isPath y' y) ((hT.mem_verts_pathSubgraph_iff).mp hx_y'y)
    exact False.elim (Set.disjoint_left.mp hdisj hx hx_F₂)

private lemma exists_private_neighbor_of_minimal {V : Type*} {G : SimpleGraph V} {u₀ v₀ : V}
    {i : ℕ} {C D : Set V}
    (hD : Minimal (fun X : Set V ↦ X ⊆ edgeBfsLayer G u₀ v₀ (i - 1) ∧ C ⊆ openNeighborhood G X) D)
    {d : V} (hd : d ∈ D) :
    ∃ v ∈ C, G.Adj d v ∧ ∀ d' ∈ D, G.Adj d' v → d' = d := by
  have hnot_sub : ¬ C ⊆ openNeighborhood G (D \ {d}) := fun hcov ↦
    ((hD.le_of_le ⟨Set.sdiff_subset.trans hD.prop.1, hcov⟩ Set.sdiff_subset) hd).2 rfl
  obtain ⟨v, hvC, hv_not⟩ := Set.not_subset.mp hnot_sub
  obtain ⟨hv_notD, d₀, hd₀D, hadj₀⟩ := mem_openNeighborhood_iff.mp (hD.prop.2 hvC)
  have hd_only : ∀ d' ∈ D, G.Adj d' v → d' = d := fun d' hd' hadj' ↦ by
    by_contra hne
    exact hv_not (mem_openNeighborhood_iff.mpr ⟨fun h ↦ hv_notD h.1, d', ⟨hd', hne⟩, hadj'⟩)
  exact ⟨v, hvC, (hd_only d₀ hd₀D hadj₀) ▸ hadj₀, hd_only⟩

/-- **Single-bag containment for minimal dominating subsets**: for `2 ≤ i`, any connected
subgraph `C` inside the fringe layer `edgeBfsLayer G u₀ v₀ i \ A` and any inclusion-minimal
`D ⊆ edgeBfsLayer G u₀ v₀ (i - 1)` satisfying `C ⊆ openNeighborhood G D`, there exists a tree node
`x : I` whose bag `β x` contains `D`. -/
theorem exists_bag_superset_minimalDominating {V I : Type*} {G : SimpleGraph V}
    {T : SimpleGraph I} {β : I → Set V} (hTD : G.IsTreeDecomposition T β) {u₀ v₀ : V}
    (h₀ : G.Adj u₀ v₀) {i : ℕ} (hi : 2 ≤ i) {C D : Set V}
    (hC_sub : C ⊆ edgeBfsLayer G u₀ v₀ i \
      {v ∈ edgeBfsLayer G u₀ v₀ i |
        ∃ x ∈ SimpleGraph.bagFiber β (edgeBfsPrefix G u₀ v₀ (i - 2)), v ∈ β x})
    (hC_conn : (G.induce C).Connected)
    (hD : Minimal (fun X : Set V ↦ X ⊆ edgeBfsLayer G u₀ v₀ (i - 1) ∧ C ⊆ openNeighborhood G X) D) :
    ∃ x : I, D ⊆ β x := by
  set L' : Set V := edgeBfsPrefix G u₀ v₀ (i - 2)
  set F₁ : Set I := SimpleGraph.bagFiber β L'
  set F₂ : Set I := SimpleGraph.bagFiber β C
  have hF₁_conn : (T.induce F₁).Connected :=
    hTD.connected_bagFiber (connected_induce_edgeBfsPrefix h₀ (i - 2))
  have hF₂_conn : (T.induce F₂).Connected := hTD.connected_bagFiber hC_conn
  have hF₁_ne : F₁.Nonempty :=
    hTD.bagFiber_nonempty ⟨u₀, pair_subset_edgeBfsPrefix G u₀ v₀ (i - 2) (Or.inl rfl)⟩
  have hF₂_ne : F₂.Nonempty :=
    hTD.bagFiber_nonempty (let ⟨⟨c₀, hc₀⟩⟩ := hC_conn.nonempty; ⟨c₀, hc₀⟩)
  have hdisj : Disjoint F₁ F₂ := Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
    obtain ⟨c, hcβ, hcC⟩ := SimpleGraph.mem_bagFiber_iff.mp hz₂
    exact (hC_sub hcC).2 ⟨(hC_sub hcC).1, z, hz₁, hcβ⟩
  obtain ⟨x, -, hsep⟩ := exists_closest_separator_of_disjoint_preconnected hTD.isTree hF₁_ne hF₂_ne
    hdisj hF₁_conn.preconnected hF₂_conn.preconnected
  refine ⟨x, fun d hd ↦ ?_⟩
  have hd_prev : d ∈ edgeBfsLayer G u₀ v₀ ((i - 2) + 1) := by
    have := hD.prop.1 hd; rwa [show i - 1 = (i - 2) + 1 by omega] at this
  obtain ⟨_, w, hwL', hadj_wd⟩ := mem_openNeighborhood_iff.mp hd_prev
  obtain ⟨x', hwx', hdx'⟩ := hTD.exists_bag_of_adj hadj_wd
  obtain ⟨v, hvC, hadj_dv, -⟩ := exists_private_neighbor_of_minimal hD hd
  obtain ⟨y', hdy', hvy'⟩ := hTD.exists_bag_of_adj hadj_dv
  exact hTD.mem_bag_of_mem_uniquePath hdx' hdy'
    (hsep x' (SimpleGraph.mem_bagFiber_iff.mpr ⟨w, hwx', hwL'⟩)
      y' (SimpleGraph.mem_bagFiber_iff.mpr ⟨v, hvy', hvC⟩))

/-- **Ramsey upper bound on minimal dominating subsets**: under `G.cliqueNum ≤ ω` and
`decompMatchingWidth G β ≤ μ`, every inclusion-minimal subset `D ⊆ edgeBfsLayer G u₀ v₀ (i - 1)`
with `C ⊆ openNeighborhood G D` for a connected `C ⊆ edgeBfsLayer G u₀ v₀ i \ A` (`2 ≤ i`)
satisfies `D.ncard < SimpleGraph.multicolorCliqueRamsey ![ω + 1, ω + 1, μ + 1]`. -/
theorem ncard_minimalDominating_lt {V I : Type*} [Finite V] {G : SimpleGraph V}
    {T : SimpleGraph I} {β : I → Set V} (hTD : G.IsTreeDecomposition T β) {u₀ v₀ : V}
    (h₀ : G.Adj u₀ v₀) {i ω μ : ℕ} (hi : 2 ≤ i) (hω : G.cliqueNum ≤ ω)
    (hw : decompMatchingWidth G β ≤ μ) {C D : Set V}
    (hC_sub : C ⊆ edgeBfsLayer G u₀ v₀ i \
      {v ∈ edgeBfsLayer G u₀ v₀ i |
        ∃ x ∈ SimpleGraph.bagFiber β (edgeBfsPrefix G u₀ v₀ (i - 2)), v ∈ β x})
    (hC_conn : (G.induce C).Connected)
    (hD : Minimal (fun X : Set V ↦ X ⊆ edgeBfsLayer G u₀ v₀ (i - 1) ∧ C ⊆ openNeighborhood G X) D) :
    D.ncard < SimpleGraph.multicolorCliqueRamsey ![ω + 1, ω + 1, μ + 1] := by
  classical
  set R : ℕ := SimpleGraph.multicolorCliqueRamsey ![ω + 1, ω + 1, μ + 1]
  by_contra! hge
  obtain ⟨x, hDx⟩ := exists_bag_superset_minimalDominating hTD h₀ hi hC_sub hC_conn hD
  have hpriv_ex : ∀ d : D, ∃ v ∈ C, G.Adj d.1 v ∧ ∀ d' ∈ D, G.Adj d' v → d' = d.1 :=
    fun d ↦ exists_private_neighbor_of_minimal hD d.2
  let vd : D → V := fun d ↦ Classical.choose (hpriv_ex d)
  have hvd_C : ∀ d : D, vd d ∈ C := fun d ↦ (Classical.choose_spec (hpriv_ex d)).1
  have hvd_adj : ∀ d : D, G.Adj d.1 (vd d) := fun d ↦ (Classical.choose_spec (hpriv_ex d)).2.1
  have hvd_priv : ∀ (d : D), ∀ d' ∈ D, G.Adj d' (vd d) → d' = d.1 :=
    fun d ↦ (Classical.choose_spec (hpriv_ex d)).2.2
  let _ : Fintype D := Fintype.ofFinite D
  have hcard_le : Fintype.card (Fin R) ≤ Fintype.card D := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hge
  obtain ⟨embD⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  let dfn : Fin R → V := fun p ↦ (embD p).1
  let vfn : Fin R → V := fun p ↦ vd (embD p)
  have hdf_D : ∀ p : Fin R, dfn p ∈ D := fun p ↦ (embD p).2
  have hdf_inj : Function.Injective dfn := Subtype.coe_injective.comp embD.injective
  have hdv_adj_iff : ∀ p q : Fin R, G.Adj (dfn p) (vfn q) ↔ p = q := fun p q ↦
    ⟨fun hadj ↦ hdf_inj (hvd_priv (embD q) (dfn p) (hdf_D p) hadj),
      fun hpq ↦ hpq ▸ hvd_adj (embD p)⟩
  have hvf_inj : Function.Injective vfn := fun p q heq ↦
    (hdv_adj_iff p q).mp (heq ▸ hvd_adj (embD p))
  have hdv_ne : ∀ p q : Fin R, dfn p ≠ vfn q := fun p q heq ↦
    Set.disjoint_left.mp (pairwise_disjoint_edgeBfsLayer G u₀ v₀ (by omega : i - 1 ≠ i))
      (hD.prop.1 (hdf_D p)) (heq ▸ (hC_sub (hvd_C (embD q))).1)
  let col : Fin R → Fin R → Fin 3 := fun p q ↦
    if G.Adj (dfn p) (dfn q) then 0 else if G.Adj (vfn p) (vfn q) then 1 else 2
  have col_symm : ∀ p q : Fin R, col q p = col p q := fun p q ↦ by
    dsimp only [col]; rw [G.adj_comm (dfn q) (dfn p), G.adj_comm (vfn q) (vfn p)]
  let C_col : SimpleGraph.TopEdgeLabeling (Fin R) (Fin 3) :=
    SimpleGraph.EdgeLabeling.mk (fun p q _ ↦ col p q) (fun p q _ ↦ col_symm p q)
  obtain ⟨c, hc⟩ := SimpleGraph.isEdgeRamsey_iff.mp
    (SimpleGraph.isEdgeRamsey_top_multicolorCliqueRamsey ![ω + 1, ω + 1, μ + 1]) C_col
  let k : ℕ := ![ω + 1, ω + 1, μ + 1] c
  let S : Finset (Fin R) := Finset.univ.map hc.some.toEmbedding
  have hS_ncl : (C_col.labelGraph c).IsNClique k S := by
    simpa [S] using SimpleGraph.isNClique_map_copy_top hc.some
  have hS_cl : (C_col.labelGraph c).IsClique (S : Set (Fin R)) := hS_ncl.isClique
  have hS_card : S.card = k := hS_ncl.card_eq
  have hS_col : ∀ {p q : Fin R}, p ∈ S → q ∈ S → p ≠ q → col p q = c :=
    fun {p q} hp hq hpq ↦ ((SimpleGraph.TopEdgeLabeling.labelGraph_adj p q).mp (hS_cl hp hq hpq)).2
  fin_cases c
  · let K : Finset V := S.map ⟨dfn, hdf_inj⟩
    have hK_cl : G.IsClique (K : Set V) := by
      intro a ha b hb hab
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp ha; obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hb
      have hc0 := hS_col hp hq (fun h ↦ hab (congrArg dfn h))
      dsimp only [col] at hc0
      by_cases hadj : G.Adj (dfn p) (dfn q)
      · exact hadj
      · simp only [hadj, ↓reduceIte] at hc0; split_ifs at hc0 <;> exact nomatch hc0
    have hle := hK_cl.card_le_cliqueNum.trans hω
    have hcardK : K.card = ω + 1 := (Finset.card_map _).trans hS_card
    omega
  · let K : Finset V := S.map ⟨vfn, hvf_inj⟩
    have hK_cl : G.IsClique (K : Set V) := by
      intro a ha b hb hab
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp ha; obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hb
      have hc1 := hS_col hp hq (fun h ↦ hab (congrArg vfn h))
      dsimp only [col] at hc1
      by_cases hadj0 : G.Adj (dfn p) (dfn q)
      · simp [hadj0] at hc1
      · simp only [hadj0, ↓reduceIte] at hc1
        split_ifs at hc1 with hadj1
        exacts [hadj1, nomatch hc1]
    have hle := hK_cl.card_le_cliqueNum.trans hω
    have hcardK : K.card = ω + 1 := (Finset.card_map _).trans hS_card
    omega
  · let edgeOf : Fin R → Sym2 V := fun p ↦ s(dfn p, vfn p)
    have hedge_inj : Function.Injective edgeOf := fun p q heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      exacts [hdf_inj h1, False.elim (hdv_ne p q h1)]
    let M : Set (Sym2 V) := edgeOf '' (S : Set (Fin R))
    have hM_card : M.ncard = μ + 1 := by
      rw [Set.ncard_image_of_injective _ hedge_inj, Set.ncard_coe_finset, hS_card]; rfl
    have hM_ind : G.IsInducedMatching M := by
      rw [SimpleGraph.isInducedMatching_iff]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨p, -, rfl⟩; exact (hdv_adj_iff p p).mpr rfl
      · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne u hu v hv
        have hpq : p ≠ q := fun h ↦ hne (congrArg edgeOf h)
        have hc2 := hS_col hp hq hpq
        dsimp only [col] at hc2
        have hnadj_d : ¬ G.Adj (dfn p) (dfn q) := fun h ↦ by simp [h] at hc2
        have hnadj_v : ¬ G.Adj (vfn p) (vfn q) := fun h ↦ by simp [hnadj_d, h] at hc2
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact ⟨hdf_inj.ne hpq, hnadj_d⟩
        · exact ⟨hdv_ne p q, fun h ↦ hpq ((hdv_adj_iff p q).mp h)⟩
        · exact ⟨(hdv_ne q p).symm, fun h ↦ hpq.symm ((hdv_adj_iff q p).mp h.symm)⟩
        · exact ⟨hvf_inj.ne hpq, hnadj_v⟩
    have hM_touches : Touches M (β x) := by
      rw [touches_iff]
      rintro _ ⟨p, -, rfl⟩
      exact ⟨dfn p, hDx (hdf_D p), Sym2.mem_mk_left _ _⟩
    have hle := (ncard_le_decompMatchingWidth_of_touches hM_ind x hM_touches).trans hw
    omega

private lemma exists_minimal_dominating_prevLayer {V : Type*} [Finite V] {G : SimpleGraph V}
    {u₀ v₀ : V} {i : ℕ} (hi : 1 ≤ i) {C : Set V} (hC : C ⊆ edgeBfsLayer G u₀ v₀ i) :
    ∃ D : Set V,
      Minimal (fun X : Set V ↦ X ⊆ edgeBfsLayer G u₀ v₀ (i - 1) ∧ C ⊆ openNeighborhood G X) D := by
  let P : Set V → Prop := fun X ↦ X ⊆ edgeBfsLayer G u₀ v₀ (i - 1) ∧ C ⊆ openNeighborhood G X
  have hP₀ : P (edgeBfsLayer G u₀ v₀ (i - 1)) :=
    ⟨Set.Subset.rfl, hC.trans (edgeBfsLayer_subset_openNeighborhood_pred G u₀ v₀ hi)⟩
  obtain ⟨D, hPD, hmin_eq⟩ := Nat.sInf_mem (s := {k : ℕ | ∃ X : Set V, P X ∧ X.ncard = k})
    ⟨(edgeBfsLayer G u₀ v₀ (i - 1)).ncard, edgeBfsLayer G u₀ v₀ (i - 1), hP₀, rfl⟩
  refine ⟨D, hPD, fun X hPX hXD ↦ ?_⟩
  exact (Set.eq_of_subset_of_ncard_le hXD (hmin_eq ▸ Nat.sInf_le ⟨X, hPX, rfl⟩)
    (Set.toFinite D)).symm.subset

end QuantitativeBoundAndClaims

/-! ### 4. Main Quantitative Bound, $\chi$-Boundedness Theorem, and Witnesses -/

section MainTheoremAndWitnesses

private lemma cliqueNum_le_of_embedding {V W : Type*} [Finite V] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : H ↪g G) : H.cliqueNum ≤ G.cliqueNum := by
  classical
  obtain ⟨s, hs⟩ := H.exists_isNClique_cliqueNum
  let t : Finset V := s.map f.toEmbedding
  have ht_cl : G.IsClique (t : Set V) := fun a ha b hb hab ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
    exact f.map_rel_iff.mpr (hs.isClique hx hy (fun h ↦ hab (congrArg f h)))
  simpa [t, hs.card_eq] using ht_cl.card_le_cliqueNum

private lemma cliqueNum_induce_neighborSet_le {V : Type*} [Finite V] {G : SimpleGraph V} {ω : ℕ}
    (hω : G.cliqueNum ≤ ω) (v : V) : (G.induce (G.neighborSet v)).cliqueNum ≤ ω - 1 := by
  classical
  obtain ⟨s, hs⟩ := (G.induce (G.neighborSet v)).exists_isNClique_cliqueNum
  let subEmb : G.neighborSet v ↪ V := ⟨Subtype.val, Subtype.coe_injective⟩
  let t : Finset V := insert v (s.map subEmb)
  have hv_notMem : v ∉ s.map subEmb := fun hmem ↦ by
    obtain ⟨⟨w, hw⟩, -, heq⟩ := Finset.mem_map.mp hmem
    change w = v at heq; subst heq; exact G.loopless.irrefl w hw
  have ht_cl : G.IsClique (t : Set V) := fun a ha b hb hab ↦ by
    simp only [t, Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff, Set.mem_image] at ha hb
    rcases ha with rfl | ⟨x, hx, rfl⟩ <;> rcases hb with rfl | ⟨y, hy, rfl⟩
    exacts [False.elim (hab rfl), y.2, x.2.symm,
      hs.isClique hx hy (fun h ↦ hab (congrArg Subtype.val h))]
  have hcard : t.card = (G.induce (G.neighborSet v)).cliqueNum + 1 := by
    rw [Finset.card_insert_of_notMem hv_notMem, Finset.card_map, hs.card_eq]
  have hle := ht_cl.card_le_cliqueNum.trans hω
  omega

private lemma colorable_one_of_eq_bot {V : Type*} {G : SimpleGraph V} (hbot : G = ⊥) :
    G.Colorable 1 :=
  hbot ▸ ⟨SimpleGraph.Coloring.mk (fun _ ↦ (0 : Fin 1)) fun {_ _} h ↦ False.elim h⟩

private lemma eq_bot_of_cliqueNum_le_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hω : G.cliqueNum ≤ 1) : G = ⊥ := by
  classical
  refine SimpleGraph.eq_bot_iff_forall_not_adj.mpr fun u v hadj ↦ ?_
  let s : Finset V := {u, v}
  have hs_cl : G.IsClique (s : Set V) := fun a ha b hb hab ↦ by
    simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [False.elim (hab rfl), hadj, hadj.symm, False.elim (hab rfl)]
  have hle := hs_cl.card_le_cliqueNum.trans hω
  rw [Finset.card_pair (G.ne_of_adj hadj)] at hle; omega

/-- **Quantitative Colorability Bound for Bounded Induced Matching Treewidth**: every finite
simple graph `G` with `treeMu G ≤ μ` and `G.cliqueNum ≤ ω` is `treeMuChiBound μ ω`-colorable. -/
theorem colorable_treeMuChiBound {V : Type u} [Finite V] (G : SimpleGraph V) {μ ω : ℕ}
    (hμ : treeMu G ≤ μ) (hω : G.cliqueNum ≤ ω) :
    G.Colorable (treeMuChiBound μ ω) := by
  suffices ∀ s, ∀ {W : Type u} [Finite W] (H : SimpleGraph W) {a b : ℕ},
      a + b = s → treeMu H ≤ a → H.cliqueNum ≤ b → H.Colorable (treeMuChiBound a b) from
    this (μ + ω) G rfl hμ hω
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro W _ H μ ω hs hμ hω
    rcases Nat.eq_zero_or_pos μ with rfl | hμ_pos
    · rw [treeMuChiBound_zero_left]
      exact colorable_one_of_eq_bot (treeMu_eq_zero_iff.mp (Nat.le_zero.mp hμ))
    · rcases le_or_gt ω 1 with hω_le | hω_ge
      · have hval : treeMuChiBound μ ω = 1 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hω_le with rfl | rfl <;> simp
        rw [hval]; exact colorable_one_of_eq_bot (eq_bot_of_cliqueNum_le_one (hω.trans hω_le))
      · rw [SimpleGraph.colorable_iff_forall_connectedComponent]
        intro c
        let emb_c : c.toSimpleGraph ↪g H :=
          ⟨⟨Subtype.val, Subtype.coe_injective⟩, fun {x y} ↦ c.toSimpleGraph_adj x.2 y.2⟩
        let Gc := c.toSimpleGraph
        have hGc_conn : Gc.Connected := c.connected_toSimpleGraph
        have hGc_μ : treeMu Gc ≤ μ := (treeMu_le_of_embedding emb_c).trans hμ
        have hGc_ω : Gc.cliqueNum ≤ ω := (cliqueNum_le_of_embedding emb_c).trans hω
        by_cases hGc_bot : Gc = ⊥
        · exact (colorable_one_of_eq_bot hGc_bot).mono (one_le_treeMuChiBound μ ω)
        · obtain ⟨u₀, v₀, h₀⟩ := Gc.ne_bot_iff_exists_adj.mp hGc_bot
          obtain ⟨n, T, β, hTD, hw_eq⟩ := exists_fin_isTreeDecomposition_treeMu Gc
          have hw : decompMatchingWidth Gc β ≤ μ := hw_eq.trans_le hGc_μ
          have hcol_nbhd : ∀ w : c,
              (Gc.induce (Gc.neighborSet w)).Colorable (treeMuChiBound μ (ω - 1)) := fun w ↦
            ih (μ + (ω - 1)) (by omega) (Gc.induce (Gc.neighborSet w)) rfl
              ((treeMu_induce_le Gc (Gc.neighborSet w)).trans hGc_μ)
              (cliqueNum_induce_neighborSet_le hGc_ω w)
          set R : ℕ := SimpleGraph.multicolorCliqueRamsey ![ω + 1, ω + 1, μ + 1]
          set K : ℕ := treeMuChiBound (μ - 1) ω + (R - 1) * treeMuChiBound μ (ω - 1)
          have hR6 : 6 ≤ R :=
            six_le_multicolorCliqueRamsey_three_three_two (by omega) (by omega) (by omega)
          have hω_ge' : 2 ≤ ω := hω_ge
          rw [treeMuChiBound_eq_of_ge hμ_pos hω_ge']
          refine colorable_two_mul_of_isLayering (isLayering_edgeBfsLayer hGc_conn u₀ v₀) fun idx ↦
            ?_
          rcases idx with ⟨_ | _ | m, _⟩
          · change (Gc.induce {u₀, v₀}).Colorable K
            have hcard_pair : Nat.card ({u₀, v₀} : Set c) ≤ 2 := by
              rw [Nat.card_coe_set_eq]; exact (Set.ncard_insert_le u₀ {v₀}).trans (by simp)
            have h1 := one_le_treeMuChiBound (μ - 1) ω
            have h2 := one_le_treeMuChiBound μ (ω - 1)
            have h2K : 2 ≤ K := by
              have := Nat.mul_le_mul (by omega : 5 ≤ R - 1) h2; omega
            exact (SimpleGraph.colorable_induce_of_natCard_le hcard_pair).mono h2K
          · change (Gc.induce (openNeighborhood Gc {u₀, v₀})).Colorable K
            have hsub : openNeighborhood Gc {u₀, v₀} ⊆ Gc.neighborSet u₀ ∪ Gc.neighborSet v₀ := by
              intro w hw
              obtain ⟨_, z, hz, hadj⟩ := mem_openNeighborhood_iff.mp hw
              rcases hz with rfl | rfl <;> [exact Or.inl hadj; exact Or.inr hadj]
            have hle_K : treeMuChiBound μ (ω - 1) + treeMuChiBound μ (ω - 1) ≤ K := by
              have := Nat.mul_le_mul_right (treeMuChiBound μ (ω - 1)) (by omega : 2 ≤ R - 1)
              omega
            exact (SimpleGraph.colorable_induce_of_subset_union hsub (hcol_nbhd u₀)
              (hcol_nbhd v₀)).mono hle_K
          · set i : ℕ := m + 2
            have hi : 2 ≤ i := by omega
            change (Gc.induce (edgeBfsLayer Gc u₀ v₀ i)).Colorable K
            set A : Set c := {v ∈ edgeBfsLayer Gc u₀ v₀ i |
              ∃ x ∈ SimpleGraph.bagFiber β (edgeBfsPrefix Gc u₀ v₀ (i - 2)), v ∈ β x}
            set B : Set c := edgeBfsLayer Gc u₀ v₀ i \ A
            have hcol_A : (Gc.induce A).Colorable (treeMuChiBound (μ - 1) ω) :=
              ih ((μ - 1) + ω) (by omega) (Gc.induce A) rfl
                (treeMu_induce_sharedLayer_le hTD h₀ hi hμ_pos hw)
                ((Gc.cliqueNum_induce_le A).trans hGc_ω)
            have hcol_B : (Gc.induce B).Colorable ((R - 1) * treeMuChiBound μ (ω - 1)) := by
              rw [SimpleGraph.colorable_iff_forall_connectedComponent]
              intro cB
              let C : Set c := {w : c | ∃ hwB : w ∈ B, (⟨w, hwB⟩ : B) ∈ cB.supp}
              have hC_sub : C ⊆ B := fun _ ⟨hwB, _⟩ ↦ hwB
              let isoC : cB.toSimpleGraph ≃g Gc.induce C :=
                { toFun := fun z ↦ ⟨z.1.1, z.1.2, z.2⟩
                  invFun := fun w ↦ ⟨⟨w.1, w.2.1⟩, w.2.2⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl
                  map_rel_iff' := fun {z₁ z₂} ↦ (cB.toSimpleGraph_adj z₁.2 z₂.2).symm }
              have hC_conn : (Gc.induce C).Connected :=
                isoC.connected_iff.mp cB.connected_toSimpleGraph
              obtain ⟨D, hD⟩ := exists_minimal_dominating_prevLayer (by omega : 1 ≤ i)
                (hC_sub.trans Set.sdiff_subset)
              have hD_lt : D.ncard < R :=
                ncard_minimalDominating_lt hTD h₀ hi hGc_ω hw hC_sub hC_conn hD
              classical
              let Df : Finset c := (Set.toFinite D).toFinset
              have hDf_coe : (Df : Set c) = D := Set.Finite.coe_toFinset _
              have hDf_card : Df.card ≤ R - 1 := by
                have heq : Df.card = D.ncard := by rw [← Set.ncard_coe_finset, hDf_coe]
                omega
              have hC_union : C ⊆ ⋃ d ∈ Df, Gc.neighborSet d := fun w hwC ↦ by
                have hw_nb := openNeighborhood_subset_biUnion_neighborSet Gc D (hD.prop.2 hwC)
                rwa [← hDf_coe] at hw_nb
              have hC_col : (Gc.induce C).Colorable (∑ _d ∈ Df, treeMuChiBound μ (ω - 1)) :=
                SimpleGraph.colorable_induce_of_subset_biUnion hC_union fun d _ ↦ hcol_nbhd d
              have hsum_le : (∑ _d ∈ Df, treeMuChiBound μ (ω - 1)) ≤
                  (R - 1) * treeMuChiBound μ (ω - 1) := by
                rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hDf_card
              exact (hC_col.mono hsum_le).of_hom isoC.toHom
            have hLi_sub : edgeBfsLayer Gc u₀ v₀ i ⊆ A ∪ B := fun w hw ↦ by
              by_cases hwA : w ∈ A <;> [exact Or.inl hwA; exact Or.inr ⟨hw, hwA⟩]
            exact SimpleGraph.colorable_induce_of_subset_union hLi_sub hcol_A hcol_B

/-- **Quantitative Chromatic Bound for Bounded Induced Matching Treewidth**: every finite simple
graph `G` with `treeMu G ≤ μ` and `G.cliqueNum ≤ ω` satisfies
`G.chromaticNumber ≤ treeMuChiBound μ ω`. -/
theorem chromaticNumber_le_treeMuChiBound {V : Type*} [Finite V] (G : SimpleGraph V) {μ ω : ℕ}
    (hμ : treeMu G ≤ μ) (hω : G.cliqueNum ≤ ω) :
    G.chromaticNumber ≤ (treeMuChiBound μ ω : ℕ∞) :=
  (colorable_treeMuChiBound G hμ hω).chromaticNumber_le

/-- Every finite simple graph `G` satisfies
`G.chromaticNumber ≤ treeMuChiBound (treeMu G) G.cliqueNum`. -/
theorem chromaticNumber_le_treeMuChiBound_self {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber ≤ (treeMuChiBound (treeMu G) G.cliqueNum : ℕ∞) :=
  chromaticNumber_le_treeMuChiBound G le_rfl le_rfl

/-- **$\chi$-Boundedness of Classes of Bounded Induced Matching Treewidth**: every graph class `𝒢`
with bounded induced matching treewidth (`HasBoundedTreeMuClass 𝒢`) is $\chi$-bounded
(`IsChiBoundedClass 𝒢`). -/
theorem isChiBoundedClass_of_hasBoundedTreeMuClass {𝒢 : SimpleGraph.GraphClass}
    (h𝒢 : HasBoundedTreeMuClass 𝒢) : IsChiBoundedClass 𝒢 := by
  rw [hasBoundedTreeMuClass_iff] at h𝒢
  obtain ⟨μ, hμ⟩ := h𝒢
  exact isChiBoundedClass_iff.mpr
    ⟨treeMuChiBound μ, fun _ _ G hG ↦ chromaticNumber_le_treeMuChiBound G (hμ G hG) le_rfl⟩

/-! ### 5. Intended-Domain Non-Vacuity Witnesses (`treeMuLeClass 1`, $K_{t,t}$, and $C_5$) -/

/-- The hereditary graph class of all graphs whose finite induced subgraphs have induced matching
treewidth at most `μ`. -/
def treeMuLeClass (μ : ℕ) : SimpleGraph.GraphClass :=
  fun ⦃V⦄ G ↦ ∀ (s : Set V) [Finite s], treeMu (G.induce s) ≤ μ
/-- Definitional expansion of `treeMuLeClass`. -/
lemma treeMuLeClass_def (μ : ℕ) :
    treeMuLeClass μ = fun ⦃V⦄ G ↦ ∀ (s : Set V) [Finite s], treeMu (G.induce s) ≤ μ := rfl
/-- On any finite vertex type `V`, `treeMuLeClass μ G` holds if and only if `treeMu G ≤ μ`. -/
@[simp, grind =]
theorem treeMuLeClass_iff_of_finite {V : Type} [Finite V] {G : SimpleGraph V} {μ : ℕ} :
    treeMuLeClass μ G ↔ treeMu G ≤ μ :=
  ⟨fun h ↦ (treeMu_congr G.induceUnivIso).symm.trans_le (h Set.univ),
    fun h s _ ↦ (treeMu_induce_le G s).trans h⟩

/-- For every `μ : ℕ`, `treeMuLeClass μ` is a hereditary graph class. -/
theorem isHereditaryGraphClass_treeMuLeClass (μ : ℕ) :
    SimpleGraph.IsHereditaryGraphClass (treeMuLeClass μ) := by
  rw [SimpleGraph.isHereditaryGraphClass_def, SimpleGraph.isGraphClass_def]
  refine ⟨fun V W G H e hG s _ ↦ ?_, fun V G s hG t _ ↦ ?_⟩
  · have hmem : ∀ y : s, e.symm y.1 ∈ e ⁻¹' s := fun y ↦ by
      change e (e.symm y.1) ∈ s; rw [e.apply_symm_apply]; exact y.2
    have : Finite (e ⁻¹' s) := Finite.of_equiv s
      { toFun := fun y ↦ ⟨e.symm y.1, hmem y⟩, invFun := fun x ↦ ⟨e x.1, x.2⟩
        left_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
        right_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1) }
    let iso : G.induce (e ⁻¹' s) ≃g H.induce s :=
      { toFun := fun x ↦ ⟨e x.1, x.2⟩, invFun := fun y ↦ ⟨e.symm y.1, hmem y⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
        map_rel_iff' := e.map_rel_iff' }
    exact (treeMu_congr iso).symm.trans_le (hG (e ⁻¹' s))
  · have : Finite (Subtype.val '' t) := Set.toFinite _
    let iso : (G.induce s).induce t ≃g G.induce (Subtype.val '' t) :=
      { toFun := fun x ↦ ⟨x.1.1, x.1, x.2, rfl⟩
        invFun := fun y ↦ ⟨y.2.choose, y.2.choose_spec.1⟩
        left_inv := fun x ↦ Subtype.ext (Subtype.ext (⟨x.1.1, x.1, x.2, rfl⟩ :
          Subtype.val '' t).2.choose_spec.2)
        right_inv := fun y ↦ Subtype.ext y.2.choose_spec.2
        map_rel_iff' := fun {x₁ x₂} ↦ Iff.rfl }
    exact (treeMu_congr iso).trans_le (hG (Subtype.val '' t))

/-- For every `μ : ℕ`, `treeMuLeClass μ` has bounded induced matching treewidth. -/
theorem hasBoundedTreeMuClass_treeMuLeClass (μ : ℕ) :
    HasBoundedTreeMuClass (treeMuLeClass μ) :=
  hasBoundedTreeMuClass_iff.mpr ⟨μ, fun _ _ _ hG ↦ treeMuLeClass_iff_of_finite.mp hG⟩

/-- For every `μ : ℕ`, `treeMuLeClass μ` is $\chi$-bounded. -/
theorem isChiBoundedClass_treeMuLeClass (μ : ℕ) :
    IsChiBoundedClass (treeMuLeClass μ) :=
  isChiBoundedClass_of_hasBoundedTreeMuClass (hasBoundedTreeMuClass_treeMuLeClass μ)

/-- Every balanced complete bipartite graph `completeBipartiteGraph (Fin t) (Fin t)` belongs to
`treeMuLeClass 1`. -/
theorem mem_treeMuLeClass_one_completeBipartiteGraph (t : ℕ) :
    treeMuLeClass 1 (completeBipartiteGraph (Fin t) (Fin t)) := by
  rw [treeMuLeClass_iff_of_finite]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have : IsEmpty (Fin 0 ⊕ Fin 0) := inferInstance
    exact (treeMu_le_natCard _).trans (by simp)
  · exact (treeMu_completeBipartiteGraph ht).le

/-- Every vertex of `completeBipartiteGraph (Fin t) (Fin t)` has exactly `t` neighbors, witnessing
unbounded minimum degree inside `treeMuLeClass 1`. -/
theorem ncard_neighborSet_completeBipartiteGraph (t : ℕ) (v : Fin t ⊕ Fin t) :
    ((completeBipartiteGraph (Fin t) (Fin t)).neighborSet v).ncard = t := by
  rcases v with i | j
  · have hset : (completeBipartiteGraph (Fin t) (Fin t)).neighborSet (Sum.inl i) =
        Set.range Sum.inr := by ext x; rcases x with a | b <;> simp [completeBipartiteGraph]
    rw [hset, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
  · have hset : (completeBipartiteGraph (Fin t) (Fin t)).neighborSet (Sum.inr j) =
        Set.range Sum.inl := by ext x; rcases x with a | b <;> simp [completeBipartiteGraph]
    rw [hset, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]

/-- The class `treeMuLeClass 1` does NOT have bounded tree-independence number (`treeAlpha`),
because it contains `completeBipartiteGraph (Fin t) (Fin t)` with `treeAlpha = t` for all `t`. -/
theorem not_hasBoundedTreeAlphaClass_treeMuLeClass_one :
    ¬ HasBoundedTreeAlphaClass (treeMuLeClass 1) := by
  rw [hasBoundedTreeAlphaClass_iff]
  rintro ⟨k, hk⟩
  have hle := hk (completeBipartiteGraph (Fin (k + 1)) (Fin (k + 1)))
    (mem_treeMuLeClass_one_completeBipartiteGraph (k + 1))
  rw [treeAlpha_completeBipartiteGraph] at hle; omega

/-- Exact clique number of the 5-cycle: `(SimpleGraph.cycleGraph 5).cliqueNum = 2`. -/
theorem cliqueNum_cycleGraph_five : (SimpleGraph.cycleGraph 5).cliqueNum = 2 := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := (SimpleGraph.cycleGraph 5).exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    by_contra! hgt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (hs.isClique ha hb hab) with h1 | h1
      <;> rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (hs.isClique hb hc hbc)
        with h2 | h2
      <;> rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (hs.isClique ha hc hac)
        with h3 | h3
      <;> fin_omega
  · let s : Finset (Fin 5) := {0, 1}
    have hs_cl : (SimpleGraph.cycleGraph 5).IsClique (s : Set (Fin 5)) := by
      have h01 : (SimpleGraph.cycleGraph 5).Adj 0 1 := TauCeti.cycleGraph_adj_add_one (by decide) 0
      intro a ha b hb hab
      simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [False.elim (hab rfl), h01, h01.symm, False.elim (hab rfl)]
    simpa [s] using hs_cl.card_le_cliqueNum

private lemma chromaticNumber_cycleGraph_five :
    (SimpleGraph.cycleGraph 5).chromaticNumber = 3 :=
  SimpleGraph.chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)

/-- The 5-cycle `SimpleGraph.cycleGraph 5` is not bipartite. -/
theorem not_isBipartite_cycleGraph_five : ¬ (SimpleGraph.cycleGraph 5).IsBipartite := fun hbip ↦ by
  have hle : (SimpleGraph.cycleGraph 5).chromaticNumber ≤ 2 := hbip.chromaticNumber_le
  rw [chromaticNumber_cycleGraph_five] at hle; norm_cast at hle

/-- Exact induced matching treewidth of the 5-cycle: `treeMu (SimpleGraph.cycleGraph 5) = 1`. -/
theorem treeMu_cycleGraph_five : treeMu (SimpleGraph.cycleGraph 5) = 1 := by
  let C5 := SimpleGraph.cycleGraph 5
  change treeMu C5 = 1
  refine le_antisymm ?_ ?_
  · refine (treeMu_le_decompMatchingWidth C5.isTreeDecomposition_trivial).trans
      (decompMatchingWidth_le_iff.mpr fun _ ↦ touchingMatchingNum_le_iff.mpr fun M hM _ ↦ ?_)
    by_contra! hgt
    let _ : Fintype M := Fintype.ofFinite M
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.one_lt_card_iff] at hgt
    obtain ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩, hne_sub⟩ := hgt
    have hne : e₁ ≠ e₂ := fun h ↦ hne_sub (Subtype.ext h)
    have hpair : C5.IsInducedMatching {e₁, e₂} := hM.mono_subset fun x hx ↦ by
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      exacts [he₁, (Set.mem_singleton_iff.mp hx') ▸ he₂]
    obtain ⟨a, b, c, d, _, hac_ne, had_ne, hbc_ne, hbd_ne, _, hab, hcd, hac, had, hbc, hbd⟩ :=
      C5.exists_isInducedMatching_card_two_iff.mp ⟨e₁, e₂, hne, hpair⟩
    have hpred : ∀ x : Fin 5, C5.Adj x (x - 1) := fun x ↦ by
      have h := (TauCeti.cycleGraph_adj_add_one (by decide) (x - 1)).symm
      rwa [sub_add_cancel] at h
    have ha_nb : C5.Adj a (a + 1) ∧ C5.Adj a (a - 1) :=
      ⟨TauCeti.cycleGraph_adj_add_one (by decide) a, hpred a⟩
    have hb_nb : C5.Adj b (b + 1) ∧ C5.Adj b (b - 1) :=
      ⟨TauCeti.cycleGraph_adj_add_one (by decide) b, hpred b⟩
    have h04 : C5.Adj 0 4 := (TauCeti.cycleGraph_adj_add_one (by decide) (4 : Fin 5)).symm
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hab with rfl | rfl <;>
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcd with rfl | rfl
    · fin_cases a <;> fin_cases c <;> simp_all
    · fin_cases a <;> fin_cases d <;> simp_all
    · fin_cases b <;> fin_cases c <;> simp_all
    · fin_cases b <;> fin_cases d <;> simp_all
  · have hne_bot : C5 ≠ ⊥ := fun hbot ↦ by
      have h01 : C5.Adj 0 1 := TauCeti.cycleGraph_adj_add_one (by decide) 0
      rw [hbot] at h01; exact h01
    exact Nat.one_le_iff_ne_zero.mpr (mt treeMu_eq_zero_iff.mp hne_bot)

/-- Joint intended-domain non-vacuity witness for `isChiBoundedClass_of_hasBoundedTreeMuClass`:
the hereditary class `treeMuLeClass 1` has bounded `treeMu`, is $\chi$-bounded, fails to have
bounded `treeAlpha`, contains `completeBipartiteGraph (Fin t) (Fin t)` (of unbounded `treeAlpha`
and unbounded vertex degree `t`) for every `t ≥ 1`, and contains the non-bipartite 5-cycle
`SimpleGraph.cycleGraph 5` with `chromaticNumber = 3` and `cliqueNum = 2`. -/
theorem treeMuLeClass_one_witness :
    SimpleGraph.IsHereditaryGraphClass (treeMuLeClass 1) ∧
      HasBoundedTreeMuClass (treeMuLeClass 1) ∧
      IsChiBoundedClass (treeMuLeClass 1) ∧
      ¬ HasBoundedTreeAlphaClass (treeMuLeClass 1) ∧
      (∀ t : ℕ, 1 ≤ t →
        treeMuLeClass 1 (completeBipartiteGraph (Fin t) (Fin t)) ∧
        treeAlpha (completeBipartiteGraph (Fin t) (Fin t)) = t ∧
        ∀ v : Fin t ⊕ Fin t,
          ((completeBipartiteGraph (Fin t) (Fin t)).neighborSet v).ncard = t) ∧
      treeMuLeClass 1 (SimpleGraph.cycleGraph 5) ∧
      ¬ (SimpleGraph.cycleGraph 5).IsBipartite ∧
      (SimpleGraph.cycleGraph 5).chromaticNumber = 3 ∧
      (SimpleGraph.cycleGraph 5).cliqueNum = 2 :=
  ⟨isHereditaryGraphClass_treeMuLeClass 1, hasBoundedTreeMuClass_treeMuLeClass 1,
    isChiBoundedClass_treeMuLeClass 1, not_hasBoundedTreeAlphaClass_treeMuLeClass_one,
    fun t _ ↦ ⟨mem_treeMuLeClass_one_completeBipartiteGraph t,
      treeAlpha_completeBipartiteGraph t, ncard_neighborSet_completeBipartiteGraph t⟩,
    treeMuLeClass_iff_of_finite.mpr treeMu_cycleGraph_five.le, not_isBipartite_cycleGraph_five,
    chromaticNumber_cycleGraph_five, cliqueNum_cycleGraph_five⟩

end MainTheoremAndWitnesses

end Papers.arxiv_2405_04617
