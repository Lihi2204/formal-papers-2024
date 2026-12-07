module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateja Grašič, Chris Mouron, Andrej
   Taranenko, "The strong vertex span of trees", arXiv:2412.03266 (v2),
   https://arxiv.org/abs/2412.03266v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.VertexSpan.Basic
public import PaperLib.Combinatorics.VertexSpan.BridgeMetric
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Multiset.Sort
public import TauCeti.Combinatorics.SimpleGraph.BranchComponents

import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Weak Homomorphisms, Deleted Components, Switching Walks, and Triod Size of Trees

Foundational definitions and structural lemmas for the strong vertex span of trees from Grašič,
Mouron, and Taranenko (`arXiv:2412.03266v2`), Sections 1 and 2, under standard Lean axioms.

## Main declarations

- **Weak homomorphisms & path graphs**: `IsWeakHom`, `IsSurjectiveWeakHom`,
  `isTraversalPair_strongProd_iff`, `pairDistMin_le_toNat_radius`, `IsPathGraph`,
  `isPathGraph_iff_forall_ncard_neighborSet_le_two`, `isPathGraph_iff_forall_degree_le_two`,
  `strongVertexSpan_eq_sSup_pathGraph_weakHom`, `strongVertexSpan_eq_sSup_isPathGraph_weakHom`,
  `exists_pathGraph_surjectiveWeakHom_eq_strongVertexSpan`, `pairDistMin_le_strongVertexSpan`.
- **Deleted components, borders, closures & reaches**: `DeletedComponent`, `deletedCompOf`,
  `DeletedComponent.verts`, `DeletedComponent.border`, `DeletedComponent.closure`,
  `DeletedComponent.reach`, `treeNeighborEquivDeletedComponent`, `DeletedComponent.borderVertex`.
- **Switching walks & path-crossing**: `SwitchesWithComponents`, `SwitchesWithAt`,
  `exists_switchesWithAt_not_symm`, `pairDistMin_le_min_reach_of_switchesWithComponents`,
  `exists_switchesWithComponents_of_path_crossing`, `switchesWithAt_of_path_crossing`,
  `not_switchesWithAt_pathGraph_five_counterexample`.
- **Sorted component reaches & triod size**: `sortedCompReaches`, `nthCompReach`,
  `triodSizeVertex`, `triodSize`, `le_nthCompReach_iff`, `le_triodSizeVertex_iff_exists_three`,
  `triodSize_eq_zero_iff_isPathGraph`, `Iso.triodSizeVertex_eq`, `Iso.triodSize_eq`.

## Source correspondence

- Section 1, weak homomorphisms, radius bound, and `\label{def:strongSpans}`: `IsWeakHom`,
  `IsSurjectiveWeakHom`, `pairDistMin_le_toNat_radius`, `IsPathGraph`,
  `strongVertexSpan_eq_sSup_pathGraph_weakHom`, `strongVertexSpan_eq_sSup_isPathGraph_weakHom`,
  `exists_pathGraph_surjectiveWeakHom_eq_strongVertexSpan`.
- Section 1, components $C(v)$ of $G - \{v\}$, $\mathrm{bor}(C(v))$, $\overline{C(v)}$, and
  $\mathfrak{R}(C(v))$: `DeletedComponent`, `deletedCompOf`, `DeletedComponent.verts`,
  `DeletedComponent.border`, `DeletedComponent.closure`, `DeletedComponent.reach`.
- Section 2, asymmetry remark, and `\label{switch}`:
  `SwitchesWithComponents`, `SwitchesWithAt`, `exists_switchesWithAt_not_symm`,
  `pairDistMin_le_min_reach_of_switchesWithComponents`,
  `exists_switchesWithComponents_of_path_crossing`, `switchesWithAt_of_path_crossing`.
- Section 2, `\label{def:triod-max-eta}`: `sortedCompReaches`, `nthCompReach`, `triodSizeVertex`,
  `triodSize`, `le_nthCompReach_iff`, `le_triodSizeVertex_iff_exists_three`,
  `triodSize_eq_zero_iff_isPathGraph`.

## Formalization Notes

- In `arXiv:2412.03266v2`, Lemma 2.4, the proof sets $v = B(j)$ and lets
  $C_\alpha(v)$ be the component of $T - \{v\}$ containing $A(i)$, which requires $B(j) \neq A(i)$.
  On `SimpleGraph.pathGraph 5` with $n = 3$, $A(t) = t + 2$, $B(t) = t$, $i = 0$, and $j = 2$, all
  other hypotheses hold while $B(2) = 2 = A(0)$ has degree $2$ so `SwitchesWithAt` fails
  (`not_switchesWithAt_pathGraph_five_counterexample`). Adding `B j ≠ A i` yields the sharp
  statement (`switchesWithAt_of_path_crossing`).
-/

@[expose] public section

namespace Papers.arxiv_2412_03266

open scoped SimpleGraph

/-! ### 1. Weak Homomorphisms, Path Graphs, and Strong Vertex Span -/

section WeakHomAndPaths

universe u
variable {U W V : Type*}

/-- A weak homomorphism maps adjacent vertices of `G` to adjacent or equal vertices of `H`. -/
def IsWeakHom (G : SimpleGraph W) (H : SimpleGraph V) (f : W → V) : Prop :=
  ∀ ⦃u v : W⦄, G.Adj u v → H.AdjOrEq (f u) (f v)

theorem isWeakHom_def (G : SimpleGraph W) (H : SimpleGraph V) (f : W → V) :
    IsWeakHom G H f = (∀ ⦃u v : W⦄, G.Adj u v → H.AdjOrEq (f u) (f v)) := rfl
@[simp, grind =] theorem isWeakHom_iff {G : SimpleGraph W} {H : SimpleGraph V} {f : W → V} :
    IsWeakHom G H f ↔ ∀ ⦃u v : W⦄, G.Adj u v → H.AdjOrEq (f u) (f v) := Iff.rfl
/-- The identity map is a weak homomorphism on any graph. -/
theorem isWeakHom_id (G : SimpleGraph V) : IsWeakHom G G id :=
  fun _ _ h ↦ SimpleGraph.adjOrEq_iff.mpr (Or.inl h)
/-- Every constant map is a weak homomorphism. -/
theorem isWeakHom_const (G : SimpleGraph W) (H : SimpleGraph V) (c : V) :
    IsWeakHom G H (fun _ ↦ c) := fun _ _ _ ↦ SimpleGraph.adjOrEq_refl H c
/-- Every graph homomorphism is a weak homomorphism. -/
theorem IsWeakHom.of_hom {G : SimpleGraph W} {H : SimpleGraph V} (φ : G →g H) : IsWeakHom G H φ :=
  fun _ _ h ↦ SimpleGraph.adjOrEq_iff.mpr (Or.inl (φ.map_rel h))

/-- Weak homomorphisms compose. -/
theorem IsWeakHom.comp {K : SimpleGraph U} {G : SimpleGraph W} {H : SimpleGraph V}
    {g : W → V} {f : U → W} (hg : IsWeakHom G H g) (hf : IsWeakHom K G f) :
    IsWeakHom K H (g ∘ f) := fun _ _ huv ↦ by
  rcases SimpleGraph.adjOrEq_iff.mp (hf huv) with hadj | heq
  · exact hg hadj
  · exact SimpleGraph.adjOrEq_iff.mpr (Or.inr (congrArg g heq))

/-- Adjacent vertices map under a weak homomorphism to vertices at distance at most `1`. -/
theorem IsWeakHom.dist_le_one_of_adj {G : SimpleGraph W} {H : SimpleGraph V} {f : W → V}
    (hf : IsWeakHom G H f) {u v : W} (huv : G.Adj u v) : H.dist (f u) (f v) ≤ 1 := by
  rcases SimpleGraph.adjOrEq_iff.mp (hf huv) with hadj | heq
  · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
  · simp [heq]

/-- Weak homomorphisms preserve reachability. -/
theorem IsWeakHom.reachable_of_reachable {G : SimpleGraph W} {H : SimpleGraph V} {f : W → V}
    (hf : IsWeakHom G H f) {u v : W} (hr : G.Reachable u v) : H.Reachable (f u) (f v) := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact .rfl
  | cons hab _ ih =>
    rcases SimpleGraph.adjOrEq_iff.mp (hf hab) with hadj | heq
    · exact hadj.reachable.trans ih
    · exact heq ▸ ih

/-- A surjective weak homomorphism from `G` to `H`. -/
def IsSurjectiveWeakHom (G : SimpleGraph W) (H : SimpleGraph V) (f : W → V) : Prop :=
  IsWeakHom G H f ∧ Function.Surjective f

theorem isSurjectiveWeakHom_def (G : SimpleGraph W) (H : SimpleGraph V) (f : W → V) :
    IsSurjectiveWeakHom G H f = (IsWeakHom G H f ∧ Function.Surjective f) := rfl
@[simp, grind =] theorem isSurjectiveWeakHom_iff {G : SimpleGraph W} {H : SimpleGraph V}
    {f : W → V} : IsSurjectiveWeakHom G H f ↔ IsWeakHom G H f ∧ Function.Surjective f := Iff.rfl
theorem IsSurjectiveWeakHom.isWeakHom {G : SimpleGraph W} {H : SimpleGraph V} {f : W → V}
    (h : IsSurjectiveWeakHom G H f) : IsWeakHom G H f := h.1
theorem IsSurjectiveWeakHom.surjective {G : SimpleGraph W} {H : SimpleGraph V} {f : W → V}
    (h : IsSurjectiveWeakHom G H f) : Function.Surjective f := h.2
/-- Surjective weak homomorphisms compose. -/
theorem IsSurjectiveWeakHom.comp {K : SimpleGraph U} {G : SimpleGraph W} {H : SimpleGraph V}
    {g : W → V} {f : U → W} (hg : IsSurjectiveWeakHom G H g) (hf : IsSurjectiveWeakHom K G f) :
    IsSurjectiveWeakHom K H (g ∘ f) := ⟨hg.1.comp hf.1, hg.2.comp hf.2⟩

/-- The codomain of a surjective weak homomorphism from a connected graph is connected. -/
theorem IsSurjectiveWeakHom.connected {G : SimpleGraph W} {H : SimpleGraph V} {f : W → V}
    (hf : IsSurjectiveWeakHom G H f) (hG : G.Connected) : H.Connected := by
  obtain ⟨w₀⟩ := hG.nonempty; have : Nonempty V := ⟨f w₀⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨u, rfl⟩ := hf.surjective x; obtain ⟨v, rfl⟩ := hf.surjective y
  exact hf.isWeakHom.reachable_of_reachable (hG u v)

/-- Traversal pairs for `H ⊠ H` on `G` are connected-domain pairs of surjective weak
homomorphisms. -/
theorem isTraversalPair_strongProd_iff {G : SimpleGraph W} {H : SimpleGraph V} {f g : W → V} :
    SimpleGraph.IsTraversalPair (H ⊠ H) G f g ↔
      G.Connected ∧ IsSurjectiveWeakHom G H f ∧ IsSurjectiveWeakHom G H g := by
  simp only [SimpleGraph.isTraversalPair_iff, SimpleGraph.strongProd_adjOrEq_iff,
    isSurjectiveWeakHom_iff, isWeakHom_iff]
  exact ⟨fun ⟨hG, hf, hg, hadj⟩ ↦ ⟨hG, ⟨fun _ _ h ↦ (hadj h).1, hf⟩, ⟨fun _ _ h ↦ (hadj h).2, hg⟩⟩,
    fun ⟨hG, ⟨hfw, hf⟩, ⟨hgw, hg⟩⟩ ↦ ⟨hG, hf, hg, fun _ _ h ↦ ⟨hfw h, hgw h⟩⟩⟩

/-- Surjective weak homomorphisms from a connected graph into a finite graph `H` have minimum
pairwise distance at most `H.radius.toNat`. -/
theorem pairDistMin_le_toNat_radius [Finite V] {G : SimpleGraph W} {H : SimpleGraph V}
    {f g : W → V} (hG : G.Connected) (hf : IsSurjectiveWeakHom G H f)
    (hg : IsSurjectiveWeakHom G H g) : H.pairDistMin f g ≤ H.radius.toNat := by
  have hH : H.Connected := hf.connected hG
  have hpair := isTraversalPair_strongProd_iff.mpr ⟨hG, hf, hg⟩
  have hle : H.pairDistMin f g ≤ H.strongVertexSpan := by
    rw [SimpleGraph.strongVertexSpan_def, SimpleGraph.traversalVertexSpan_def]
    exact le_csSup (H.traversalSpanSet_bddAbove hH (H ⊠ H))
      (hpair.pairDistMin_mem_traversalSpanSet H)
  exact hle.trans hH.strongVertexSpan_le_toNat_radius

/-- A graph `P` is a path graph if it is isomorphic to `SimpleGraph.pathGraph n` for `n ≥ 1`. -/
def IsPathGraph {W : Type*} (P : SimpleGraph W) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ Nonempty (P ≃g SimpleGraph.pathGraph n)

theorem isPathGraph_def {W : Type*} (P : SimpleGraph W) :
    IsPathGraph P = (∃ n : ℕ, 1 ≤ n ∧ Nonempty (P ≃g SimpleGraph.pathGraph n)) := rfl
@[simp, grind =] theorem isPathGraph_iff {W : Type*} {P : SimpleGraph W} :
    IsPathGraph P ↔ ∃ n : ℕ, 1 ≤ n ∧ Nonempty (P ≃g SimpleGraph.pathGraph n) := Iff.rfl
/-- For `1 ≤ n`, `SimpleGraph.pathGraph n` is a path graph. -/
theorem isPathGraph_pathGraph {n : ℕ} (hn : 1 ≤ n) : IsPathGraph (SimpleGraph.pathGraph n) :=
  ⟨n, hn, ⟨SimpleGraph.Iso.refl⟩⟩
/-- Graph isomorphisms preserve `IsPathGraph`. -/
theorem IsPathGraph.congr {P : SimpleGraph W} {Q : SimpleGraph U} (e : P ≃g Q) :
    IsPathGraph P ↔ IsPathGraph Q :=
  ⟨fun ⟨n, hn, ⟨f⟩⟩ ↦ ⟨n, hn, ⟨e.symm.trans f⟩⟩, fun ⟨n, hn, ⟨f⟩⟩ ↦ ⟨n, hn, ⟨e.trans f⟩⟩⟩

/-- Every path graph is connected. -/
theorem IsPathGraph.connected {P : SimpleGraph W} (hP : IsPathGraph P) : P.Connected := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hP
  have hconn := SimpleGraph.connected_pathGraph.mpr (by omega : n ≠ 0)
  have : Nonempty W := ⟨e.symm ⟨0, by omega⟩⟩
  exact ⟨fun u v ↦ by obtain ⟨w⟩ := hconn (e u) (e v); simpa using (w.map e.symm.toHom).reachable⟩

private theorem ncard_neighborSet_pathGraph_le_two {n : ℕ} (i : Fin n) :
    ((SimpleGraph.pathGraph n).neighborSet i).ncard ≤ 2 := by
  classical
  let s : Finset (Fin n) :=
    (if h : i.1 + 1 < n then {⟨i.1 + 1, h⟩} else ∅) ∪
      (if 0 < i.1 then {⟨i.1 - 1, by omega⟩} else ∅)
  have hsub : (SimpleGraph.pathGraph n).neighborSet i ⊆ (s : Set (Fin n)) := fun j hj ↦ by
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj] at hj
    simp only [s, Finset.coe_union, Set.mem_union]
    rcases hj with h1 | h2
    · left; split_ifs with hi
      · exact Finset.mem_singleton.mpr (Fin.ext h1.symm)
      · omega
    · right; split_ifs with hi
      · exact Finset.mem_singleton.mpr (Fin.ext (by simp; omega))
      · omega
  have hcard : s.card ≤ 2 := (Finset.card_union_le _ _).trans (by
    have h1 : (if h : i.1 + 1 < n then ({⟨i.1 + 1, h⟩} : Finset (Fin n)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have h2 : (if 0 < i.1 then ({⟨i.1 - 1, by omega⟩} : Finset (Fin n)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    omega)
  exact (Set.ncard_le_ncard hsub s.finite_toSet).trans (by simpa using hcard)

/-- A finite tree is a path graph if and only if every vertex has at most `2` neighbors. -/
theorem isPathGraph_iff_forall_ncard_neighborSet_le_two [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) : IsPathGraph T ↔ ∀ v : V, (T.neighborSet v).ncard ≤ 2 := by
  constructor
  · rintro ⟨n, -, ⟨e⟩⟩ v
    have himg : e '' T.neighborSet v = (SimpleGraph.pathGraph n).neighborSet (e v) := by
      ext j; simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
      exact ⟨by rintro ⟨u, hu, rfl⟩; exact e.map_rel_iff.mpr hu,
        fun hj ↦ ⟨e.symm j, e.map_rel_iff.mp (by simpa using hj), e.apply_symm_apply j⟩⟩
    rw [← Set.ncard_image_of_injective _ e.injective, himg]
    exact ncard_neighborSet_pathGraph_le_two (e v)
  · intro hdeg
    classical
    let _ : Fintype V := Fintype.ofFinite V
    have : Nonempty V := hT.connected.nonempty
    exact ⟨Fintype.card V, Fintype.card_pos, hT.nonempty_iso_pathGraph_of_degree_le_two fun v ↦ by
      rw [← SimpleGraph.ncard_neighborSet]; exact hdeg v⟩

/-- Degree-based characterization of path trees on a `Fintype` vertex carrier. -/
theorem isPathGraph_iff_forall_degree_le_two [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) : IsPathGraph T ↔ ∀ v : V, T.degree v ≤ 2 := by
  simp only [isPathGraph_iff_forall_ncard_neighborSet_le_two hT, SimpleGraph.ncard_neighborSet]

/-- Every finite tree that is not a path graph has a vertex with at least `3` neighbors. -/
theorem exists_three_le_ncard_neighborSet_of_not_isPathGraph [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hnp : ¬ IsPathGraph T) : ∃ v : V, 3 ≤ (T.neighborSet v).ncard := by
  rw [isPathGraph_iff_forall_ncard_neighborSet_le_two hT] at hnp; push Not at hnp; exact hnp

/-- Surjective weak homomorphisms from a path graph into a finite connected graph `H` achieve
minimum distance at most `H.strongVertexSpan`. -/
theorem pairDistMin_le_strongVertexSpan [Finite V] {H : SimpleGraph V} {P : SimpleGraph W}
    {f g : W → V} (hH : H.Connected) (hP : IsPathGraph P) (hf : IsSurjectiveWeakHom P H f)
    (hg : IsSurjectiveWeakHom P H g) : H.pairDistMin f g ≤ H.strongVertexSpan := by
  have hpair := isTraversalPair_strongProd_iff.mpr ⟨hP.connected, hf, hg⟩
  rw [SimpleGraph.strongVertexSpan_def, SimpleGraph.traversalVertexSpan_def]
  exact le_csSup (H.traversalSpanSet_bddAbove hH (H ⊠ H)) (hpair.pairDistMin_mem_traversalSpanSet H)

/-- Every finite connected graph attains its strong vertex span on surjective weak homomorphisms
from `SimpleGraph.pathGraph n` for some `n ≥ 1`. -/
theorem exists_pathGraph_surjectiveWeakHom_eq_strongVertexSpan [Finite V] {H : SimpleGraph V}
    (hH : H.Connected) :
    ∃ (n : ℕ) (f g : Fin n → V),
      1 ≤ n ∧ IsSurjectiveWeakHom (SimpleGraph.pathGraph n) H f ∧
        IsSurjectiveWeakHom (SimpleGraph.pathGraph n) H g ∧
        H.pairDistMin f g = H.strongVertexSpan := by
  obtain ⟨K, hK_conn, hK_span, hK_eq⟩ := H.exists_connected_subgraph_strongProd_eq hH
  obtain ⟨n, f, g, hstrict, hmin⟩ := hK_conn.exists_isStrictTraversalPair (G := H) hK_span
  obtain ⟨hn_conn, hf, hg⟩ := isTraversalPair_strongProd_iff.mp hstrict.isTraversalPair
  exact ⟨n, f, g, Nat.one_le_iff_ne_zero.mpr (SimpleGraph.connected_pathGraph.mp hn_conn),
    hf, hg, hmin.trans hK_eq⟩

/-- Supremum characterization of `SimpleGraph.strongVertexSpan` over `SimpleGraph.pathGraph n`. -/
theorem strongVertexSpan_eq_sSup_pathGraph_weakHom [Finite V] {H : SimpleGraph V}
    (hH : H.Connected) :
    H.strongVertexSpan =
      sSup {d : ℕ | ∃ (n : ℕ) (f g : Fin n → V),
        1 ≤ n ∧ IsSurjectiveWeakHom (SimpleGraph.pathGraph n) H f ∧
          IsSurjectiveWeakHom (SimpleGraph.pathGraph n) H g ∧ H.pairDistMin f g = d} := by
  let S : Set ℕ := {d : ℕ | ∃ (n : ℕ) (f g : Fin n → V),
    1 ≤ n ∧ IsSurjectiveWeakHom (SimpleGraph.pathGraph n) H f ∧
      IsSurjectiveWeakHom (SimpleGraph.pathGraph n) H g ∧ H.pairDistMin f g = d}
  have hub : ∀ d ∈ S, d ≤ H.strongVertexSpan := by
    rintro _ ⟨n, f, g, hn, hf, hg, rfl⟩
    exact pairDistMin_le_strongVertexSpan hH (isPathGraph_pathGraph hn) hf hg
  obtain ⟨n₀, f₀, g₀, hn₀, hf₀, hg₀, heq₀⟩ :=
    exists_pathGraph_surjectiveWeakHom_eq_strongVertexSpan hH
  have hmem₀ : H.strongVertexSpan ∈ S := ⟨n₀, f₀, g₀, hn₀, hf₀, hg₀, heq₀⟩
  exact le_antisymm (le_csSup ⟨H.strongVertexSpan, hub⟩ hmem₀) (csSup_le ⟨_, hmem₀⟩ hub)

/-- Supremum characterization of `SimpleGraph.strongVertexSpan` over path graphs `IsPathGraph P`. -/
theorem strongVertexSpan_eq_sSup_isPathGraph_weakHom {V : Type u} [Finite V] {H : SimpleGraph V}
    (hH : H.Connected) :
    H.strongVertexSpan =
      sSup {d : ℕ | ∃ (W : Type u) (P : SimpleGraph W) (f g : W → V),
        IsPathGraph P ∧ IsSurjectiveWeakHom P H f ∧ IsSurjectiveWeakHom P H g ∧
          H.pairDistMin f g = d} := by
  let S : Set ℕ := {d : ℕ | ∃ (W : Type u) (P : SimpleGraph W) (f g : W → V),
    IsPathGraph P ∧ IsSurjectiveWeakHom P H f ∧ IsSurjectiveWeakHom P H g ∧
      H.pairDistMin f g = d}
  have hub : ∀ d ∈ S, d ≤ H.strongVertexSpan := by
    rintro _ ⟨W, P, f, g, hP, hf, hg, rfl⟩; exact pairDistMin_le_strongVertexSpan hH hP hf hg
  obtain ⟨n₀, f₀, g₀, hn₀, hf₀, hg₀, heq₀⟩ :=
    exists_pathGraph_surjectiveWeakHom_eq_strongVertexSpan hH
  let P₀ : SimpleGraph (ULift.{u} (Fin n₀)) := (SimpleGraph.pathGraph n₀).comap ULift.down
  let e₀ : P₀ ≃g SimpleGraph.pathGraph n₀ := ⟨Equiv.ulift, Iff.rfl⟩
  have he₀_hom : IsSurjectiveWeakHom P₀ (SimpleGraph.pathGraph n₀) e₀ :=
    ⟨IsWeakHom.of_hom e₀.toHom, e₀.surjective⟩
  have hmin₀ : H.pairDistMin (f₀ ∘ e₀) (g₀ ∘ e₀) = H.pairDistMin f₀ g₀ := by
    rw [SimpleGraph.pairDistMin_def, SimpleGraph.pairDistMin_def]; congr 1; ext d
    simp only [Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨e₀ w, hw⟩, fun ⟨i, hi⟩ ↦ ⟨e₀.symm i, by simpa using hi⟩⟩
  have hmem₀ : H.strongVertexSpan ∈ S :=
    ⟨ULift.{u} (Fin n₀), P₀, f₀ ∘ e₀, g₀ ∘ e₀, ⟨n₀, hn₀, ⟨e₀⟩⟩,
      hf₀.comp he₀_hom, hg₀.comp he₀_hom, hmin₀.trans heq₀⟩
  exact le_antisymm (le_csSup ⟨H.strongVertexSpan, hub⟩ hmem₀) (csSup_le ⟨_, hmem₀⟩ hub)

end WeakHomAndPaths

/-! ### 2. Deleted Components $C(v)$ of $G - \{v\}$, Border, Closure, and Reach -/

section DeletedComponents

variable {V : Type*}

/-- A component $C(v)$ of $G - \{v\}$, modeled as a connected component of `G.induce ({v}ᶜ)`. -/
abbrev DeletedComponent (G : SimpleGraph V) (v : V) :=
  (G.induce ({v}ᶜ : Set V)).ConnectedComponent

/-- The component of $G - \{v\}$ containing a vertex `u ≠ v`. -/
def deletedCompOf {G : SimpleGraph V} {v u : V} (hu : u ≠ v) : DeletedComponent G v :=
  (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨u, hu⟩

theorem deletedCompOf_def {G : SimpleGraph V} {v u : V} (hu : u ≠ v) :
    deletedCompOf (G := G) hu = (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨u, hu⟩ := rfl
/-- Equality of `deletedCompOf` components is reachability in `G.induce ({v}ᶜ)`. -/
theorem deletedCompOf_eq_iff {G : SimpleGraph V} {v u w : V} (hu : u ≠ v) (hw : w ≠ v) :
    deletedCompOf (G := G) hu = deletedCompOf (G := G) hw ↔
      (G.induce ({v}ᶜ : Set V)).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := SimpleGraph.ConnectedComponent.eq

/-- The ambient vertex set $V(C(v)) \subseteq V$ of a component `C` of $G - \{v\}$. -/
def DeletedComponent.verts {G : SimpleGraph V} {v : V} (C : DeletedComponent G v) : Set V :=
  Subtype.val '' C.supp

/-- The border $\mathrm{bor}(C(v))$ of `C`: vertices of `C` adjacent to `v` in `G`. -/
def DeletedComponent.border {G : SimpleGraph V} {v : V} (C : DeletedComponent G v) : Set V :=
  {u ∈ C.verts | G.Adj v u}

/-- The closure $\overline{C(v)}$ of `C`: the subgraph of `G` induced by `insert v C.verts`. -/
def DeletedComponent.closure {G : SimpleGraph V} {v : V} (C : DeletedComponent G v) :
    SimpleGraph ↥(insert v C.verts) := G.induce (insert v C.verts)

/-- The reach $\mathfrak{R}(C(v))$ of `C`: the `ℕ`-valued eccentricity of `v` in `C.closure`. -/
noncomputable def DeletedComponent.reach {G : SimpleGraph V} {v : V}
    (C : DeletedComponent G v) : ℕ :=
  (C.closure.eccent ⟨v, Set.mem_insert v C.verts⟩).toNat

section BasicDeletedComponentAPI

variable {G : SimpleGraph V} {v : V}

theorem DeletedComponent.verts_def (C : DeletedComponent G v) :
    C.verts = Subtype.val '' C.supp := rfl
@[simp, grind =] theorem DeletedComponent.mem_verts_iff {C : DeletedComponent G v} {u : V} :
    u ∈ C.verts ↔ ∃ hu : u ≠ v, deletedCompOf (G := G) hu = C := by
  simp only [DeletedComponent.verts, Set.mem_image, Subtype.exists, Set.mem_compl_iff,
    Set.mem_singleton_iff, SimpleGraph.ConnectedComponent.mem_supp_iff, deletedCompOf]
  exact ⟨by rintro ⟨a, ha, hC, rfl⟩; exact ⟨ha, hC⟩, fun ⟨hu, hC⟩ ↦ ⟨u, hu, hC, rfl⟩⟩
/-- Every vertex `u ≠ v` lies in the vertex set of `deletedCompOf hu`. -/
theorem self_mem_verts_deletedCompOf {u : V} (hu : u ≠ v) :
    u ∈ (deletedCompOf (G := G) hu).verts := DeletedComponent.mem_verts_iff.mpr ⟨hu, rfl⟩
/-- If `u ∈ C.verts`, then `deletedCompOf` at `u` recovers `C`. -/
theorem DeletedComponent.deletedCompOf_eq_of_mem_verts {C : DeletedComponent G v} {u : V}
    (hu : u ∈ C.verts) (hne : u ≠ v) : deletedCompOf (G := G) hne = C := by
  obtain ⟨_, rfl⟩ := C.mem_verts_iff.mp hu; rfl
/-- The deleted vertex `v` does not belong to `C.verts`. -/
theorem DeletedComponent.notMem_verts_self (C : DeletedComponent G v) : v ∉ C.verts :=
  fun hv ↦ (C.mem_verts_iff.mp hv).1 rfl
theorem DeletedComponent.ne_of_mem_verts {C : DeletedComponent G v} {u : V} (hu : u ∈ C.verts) :
    u ≠ v := (C.mem_verts_iff.mp hu).1
theorem DeletedComponent.verts_nonempty (C : DeletedComponent G v) : C.verts.Nonempty :=
  C.nonempty_supp.image Subtype.val

/-- Distinct deleted components have disjoint vertex sets. -/
theorem DeletedComponent.disjoint_verts_of_ne {C₁ C₂ : DeletedComponent G v} (hne : C₁ ≠ C₂) :
    Disjoint C₁.verts C₂.verts := Set.disjoint_left.mpr fun _ h1 h2 ↦ hne <| by
  obtain ⟨_, rfl⟩ := C₁.mem_verts_iff.mp h1; obtain ⟨_, rfl⟩ := C₂.mem_verts_iff.mp h2; rfl

/-- Two deleted components sharing a vertex are equal. -/
theorem DeletedComponent.eq_of_mem_verts_of_mem_verts {C₁ C₂ : DeletedComponent G v} {u : V}
    (h1 : u ∈ C₁.verts) (h2 : u ∈ C₂.verts) : C₁ = C₂ := by
  by_contra hne; exact Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne hne) h1 h2

/-- Any neighbor `w ≠ v` of `u ∈ C.verts` belongs to `C.verts`. -/
theorem DeletedComponent.mem_verts_of_adj {C : DeletedComponent G v} {u w : V}
    (hu : u ∈ C.verts) (hw : w ≠ v) (hadj : G.Adj u w) : w ∈ C.verts := by
  obtain ⟨hu', rfl⟩ := C.mem_verts_iff.mp hu
  exact DeletedComponent.mem_verts_iff.mpr ⟨hw, SimpleGraph.ConnectedComponent.eq.mpr
    (SimpleGraph.Adj.reachable (G := G.induce ({v}ᶜ : Set V)) hadj.symm)⟩

/-- `C.verts` is closed under `G.AdjOrEq` away from `v`. -/
theorem DeletedComponent.mem_verts_of_adjOrEq {C : DeletedComponent G v} {u w : V}
    (hu : u ∈ C.verts) (hw : w ≠ v) (hadj : G.AdjOrEq u w) : w ∈ C.verts := by
  rcases SimpleGraph.adjOrEq_iff.mp hadj with h | rfl
  · exact C.mem_verts_of_adj hu hw h
  · exact hu

theorem DeletedComponent.border_def (C : DeletedComponent G v) :
    C.border = {u ∈ C.verts | G.Adj v u} := rfl
@[simp, grind =] theorem DeletedComponent.mem_border_iff {C : DeletedComponent G v} {u : V} :
    u ∈ C.border ↔ u ∈ C.verts ∧ G.Adj v u := Iff.rfl
theorem DeletedComponent.border_subset_verts (C : DeletedComponent G v) : C.border ⊆ C.verts :=
  fun _ h ↦ h.1

/-- Any `G.AdjOrEq` step from `u ∈ C.verts` to `w ∉ C.verts` lands at `v` from `C.border`. -/
theorem DeletedComponent.eq_center_and_mem_border_of_adjOrEq_of_notMem
    {C : DeletedComponent G v} {u w : V} (hu : u ∈ C.verts) (hw : w ∉ C.verts)
    (hadj : G.AdjOrEq u w) : w = v ∧ u ∈ C.border := by
  have hweq : w = v := by by_contra hwne; exact hw (C.mem_verts_of_adjOrEq hu hwne hadj)
  subst hweq
  rcases SimpleGraph.adjOrEq_iff.mp hadj with h | h
  · exact ⟨rfl, hu, h.symm⟩
  · exact absurd h (C.ne_of_mem_verts hu)

theorem DeletedComponent.closure_def (C : DeletedComponent G v) :
    C.closure = G.induce (insert v C.verts) := rfl
@[simp, grind =] theorem DeletedComponent.closure_adj (C : DeletedComponent G v)
    {x y : ↥(insert v C.verts)} : C.closure.Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl
theorem DeletedComponent.reach_def (C : DeletedComponent G v) :
    C.reach = (C.closure.eccent ⟨v, Set.mem_insert v C.verts⟩).toNat := rfl

private theorem mem_insert_verts_of_isPath_to_center {C : DeletedComponent G v} {x y : V}
    (q : G.Walk x y) (hy : y = v) (hx : x ∈ insert v C.verts) (hq : q.IsPath) {z : V}
    (hz : z ∈ q.support) : z ∈ insert v C.verts := by
  induction q with
  | nil => exact (List.mem_singleton.mp hz) ▸ hx
  | @cons a b c hadj q' ih =>
    obtain ⟨hq', ha_not⟩ := (SimpleGraph.Walk.cons_isPath_iff hadj q').mp hq
    rcases Set.mem_insert_iff.mp hx with hav | haC
    · exact absurd ((hav.trans hy.symm) ▸ q'.end_mem_support) ha_not
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact hx
      · have hb : b ∈ insert v C.verts := by
          by_cases hbv : b = v
          · exact Set.mem_insert_iff.mpr (Or.inl hbv)
          · exact Set.mem_insert_of_mem v (C.mem_verts_of_adj haC hbv hadj)
        exact ih hy hb hq' hz'

/-- Every simple path in `G` from `v` to `u ∈ insert v C.verts` stays inside `insert v C.verts`. -/
theorem DeletedComponent.mem_insert_verts_of_isPath_from_center (C : DeletedComponent G v)
    {u : V} (hu : u ∈ insert v C.verts) {p : G.Walk v u} (hp : p.IsPath) {z : V}
    (hz : z ∈ p.support) : z ∈ insert v C.verts :=
  mem_insert_verts_of_isPath_to_center p.reverse rfl hu hp.reverse (by simpa using hz)

/-- Extended distances from `v` inside `C.closure` equal ambient extended distances in `G`. -/
theorem DeletedComponent.edist_closure_center (C : DeletedComponent G v) {u : V}
    (hu : u ∈ insert v C.verts) :
    C.closure.edist ⟨v, Set.mem_insert v C.verts⟩ ⟨u, hu⟩ = G.edist v u := by
  refine le_antisymm ?_
    ((SimpleGraph.Embedding.induce (G := G) (insert v C.verts)).toHom.edist_le
      ⟨v, Set.mem_insert v C.verts⟩ ⟨u, hu⟩)
  by_cases hr : G.Reachable v u
  · obtain ⟨p, hp, hlen⟩ := hr.exists_path_of_dist
    have hsupp : ∀ z ∈ p.support, z ∈ insert v C.verts :=
      fun z hz ↦ C.mem_insert_verts_of_isPath_from_center hu hp hz
    let p' : C.closure.Walk ⟨v, Set.mem_insert v C.verts⟩ ⟨u, hu⟩ :=
      p.induce (insert v C.verts) hsupp
    have hp'_len : p'.length = p.length := by
      have hmap := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.map_induce p hsupp)
      rwa [SimpleGraph.Walk.length_map] at hmap
    calc C.closure.edist ⟨v, Set.mem_insert v C.verts⟩ ⟨u, hu⟩ ≤ p'.length := p'.edist_le
      _ = G.edist v u := by rw [hp'_len, hlen, hr.coe_dist_eq_edist]
  · have htop : G.edist v u = ⊤ := by
      by_contra hne; exact hr (SimpleGraph.edist_ne_top_iff_reachable.mp hne)
    simp [htop]

/-- Natural-number distances from `v` inside `C.closure` equal ambient distances in `G`. -/
theorem DeletedComponent.dist_closure_center (C : DeletedComponent G v) {u : V}
    (hu : u ∈ insert v C.verts) :
    C.closure.dist ⟨v, Set.mem_insert v C.verts⟩ ⟨u, hu⟩ = G.dist v u :=
  congrArg ENat.toNat (C.edist_closure_center hu)

/-- If `G` is connected, the closure `C.closure` of every deleted component is connected. -/
theorem DeletedComponent.connected_closure (hG : G.Connected) (C : DeletedComponent G v) :
    C.closure.Connected where
  preconnected x y := by
    have hreach : ∀ z : ↥(insert v C.verts), C.closure.Reachable ⟨v, Set.mem_insert v C.verts⟩ z :=
      fun ⟨u, hu⟩ ↦ SimpleGraph.edist_ne_top_iff_reachable.mp
        ((C.edist_closure_center hu).trans_ne (hG.edist_ne_top v u))
    exact (hreach x).symm.trans (hreach y)
  nonempty := ⟨⟨v, Set.mem_insert v C.verts⟩⟩

/-- On a finite connected graph, `C.reach = sSup ((G.dist v) '' insert v C.verts)`. -/
theorem DeletedComponent.reach_eq_sSup [Finite V] (hG : G.Connected) (C : DeletedComponent G v) :
    C.reach = sSup ((G.dist v) '' insert v C.verts) := by
  rw [DeletedComponent.reach_def,
    (C.connected_closure hG).toNat_eccent_eq_sSup_range_dist ⟨v, Set.mem_insert v C.verts⟩]
  congr 1; ext d; simp only [Set.mem_range, Subtype.exists, Set.mem_image]
  exact ⟨fun ⟨u, hu, hd⟩ ↦ ⟨u, hu, (C.dist_closure_center hu).symm.trans hd⟩,
    fun ⟨u, hu, hd⟩ ↦ ⟨u, hu, (C.dist_closure_center hu).trans hd⟩⟩

/-- For any `u ∈ insert v C.verts` in a finite connected graph, `G.dist v u ≤ C.reach`. -/
theorem DeletedComponent.dist_le_reach [Finite V] (hG : G.Connected) (C : DeletedComponent G v)
    {u : V} (hu : u ∈ insert v C.verts) : G.dist v u ≤ C.reach := by
  rw [DeletedComponent.reach_def, ← C.dist_closure_center hu]
  exact (C.connected_closure hG).dist_le_toNat_eccent ⟨v, Set.mem_insert v C.verts⟩ ⟨u, hu⟩

/-- For any `u ∈ C.verts` in a finite connected graph, `G.dist v u ≤ C.reach`. -/
theorem DeletedComponent.dist_le_reach_of_mem_verts [Finite V] (hG : G.Connected)
    (C : DeletedComponent G v) {u : V} (hu : u ∈ C.verts) : G.dist v u ≤ C.reach :=
  C.dist_le_reach hG (Set.mem_insert_of_mem v hu)

/-- Symmetric distance version: `G.dist u v ≤ C.reach` for `u ∈ C.verts`. -/
theorem DeletedComponent.dist_center_le_reach_of_mem_verts [Finite V] (hG : G.Connected)
    (C : DeletedComponent G v) {u : V} (hu : u ∈ C.verts) : G.dist u v ≤ C.reach := by
  rw [SimpleGraph.dist_comm]; exact C.dist_le_reach_of_mem_verts hG hu

/-- Every deleted component of a finite connected graph has reach at least `1`. -/
theorem DeletedComponent.one_le_reach [Finite V] (hG : G.Connected) (C : DeletedComponent G v) :
    1 ≤ C.reach := by
  obtain ⟨u, hu⟩ := C.verts_nonempty
  exact ((hG v u).pos_dist_of_ne (C.ne_of_mem_verts hu).symm).trans_le
    (C.dist_le_reach_of_mem_verts hG hu)

/-- Every deleted component of a finite connected graph contains a vertex attaining `C.reach`. -/
theorem DeletedComponent.exists_mem_verts_dist_eq_reach [Finite V] (hG : G.Connected)
    (C : DeletedComponent G v) : ∃ u ∈ C.verts, G.dist v u = C.reach := by
  obtain ⟨⟨u, hu⟩, hdist⟩ :=
    (C.connected_closure hG).exists_dist_eq_toNat_eccent ⟨v, Set.mem_insert v C.verts⟩
  rw [C.dist_closure_center hu, ← DeletedComponent.reach_def] at hdist
  rcases Set.mem_insert_iff.mp hu with rfl | huC
  · have h1 := C.one_le_reach hG; simp only [SimpleGraph.dist_self] at hdist; omega
  · exact ⟨u, huC, hdist⟩

end BasicDeletedComponentAPI

section PathWalkContinuity

variable {G : SimpleGraph V} {v : V} {n : ℕ} {f : Fin n → V}

private theorem adjOrEq_succ_of_isWeakHom (hf : IsWeakHom (SimpleGraph.pathGraph n) G f)
    (t : Fin n) (ht : t.1 + 1 < n) : G.AdjOrEq (f t) (f ⟨t.1 + 1, ht⟩) :=
  hf (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))

/-- Forward discrete continuity on `[i, j]` away from `v`. -/
theorem IsWeakHom.mem_verts_of_forall_ne_left (hf : IsWeakHom (SimpleGraph.pathGraph n) G f)
    {C : DeletedComponent G v} {i j : Fin n} (hi : f i ∈ C.verts)
    (hne : ∀ t : Fin n, i ≤ t → t ≤ j → f t ≠ v) :
    ∀ t : Fin n, i ≤ t → t ≤ j → f t ∈ C.verts := by
  suffices ∀ m (hm : m < n), i.1 ≤ m → m ≤ j.1 → f ⟨m, hm⟩ ∈ C.verts from
    fun t hit htj ↦ this t.1 t.2 hit htj
  intro m; induction m with
  | zero => intro hm him _; exact (Fin.ext (by simp; omega) : (⟨0, hm⟩ : Fin n) = i) ▸ hi
  | succ m ih =>
    intro hm him hmj
    rcases eq_or_lt_of_le him with heq | hlt
    · exact (Fin.ext heq.symm : (⟨m + 1, hm⟩ : Fin n) = i) ▸ hi
    · have hm_lt : m < n := by omega
      exact C.mem_verts_of_adjOrEq (ih hm_lt (by omega) (by omega))
        (hne ⟨m + 1, hm⟩ him hmj) (adjOrEq_succ_of_isWeakHom hf ⟨m, hm_lt⟩ hm)

/-- Backward discrete continuity on `[i, j]` away from `v`. -/
theorem IsWeakHom.mem_verts_of_forall_ne_right (hf : IsWeakHom (SimpleGraph.pathGraph n) G f)
    {C : DeletedComponent G v} {i j : Fin n} (hj : f j ∈ C.verts)
    (hne : ∀ t : Fin n, i ≤ t → t ≤ j → f t ≠ v) :
    ∀ t : Fin n, i ≤ t → t ≤ j → f t ∈ C.verts := by
  suffices ∀ k m (hm : m < n), m + k = j.1 → i.1 ≤ m → f ⟨m, hm⟩ ∈ C.verts from
    fun t hit htj ↦ this (j.1 - t.1) t.1 t.2 (by have : t.1 ≤ j.1 := htj; omega) hit
  intro k; induction k with
  | zero => intro m hm hmj _; exact (Fin.ext (by omega) : (⟨m, hm⟩ : Fin n) = j) ▸ hj
  | succ k ih =>
    intro m hm hmk him
    have hm1 : m + 1 < n := by omega
    exact C.mem_verts_of_adjOrEq (ih (m + 1) hm1 (by omega) (by omega))
      (hne ⟨m, hm⟩ him (by change m ≤ j.1; omega))
      (SimpleGraph.adjOrEq_symm (adjOrEq_succ_of_isWeakHom hf ⟨m, hm⟩ hm1))

/-- Discrete continuity on `[i, j]`: if `f i ∈ C.verts ∨ f j ∈ C.verts` and `f` avoids `v`, then
`f t ∈ C.verts` on `[i, j]`. -/
theorem IsWeakHom.mem_verts_of_forall_ne (hf : IsWeakHom (SimpleGraph.pathGraph n) G f)
    {C : DeletedComponent G v} {i j : Fin n} (hmem : f i ∈ C.verts ∨ f j ∈ C.verts)
    (hne : ∀ t : Fin n, i ≤ t → t ≤ j → f t ≠ v) :
    ∀ t : Fin n, i ≤ t → t ≤ j → f t ∈ C.verts :=
  hmem.elim (fun hi ↦ hf.mem_verts_of_forall_ne_left hi hne)
    (fun hj ↦ hf.mem_verts_of_forall_ne_right hj hne)

/-- Strict-upper forward continuity on `[i, j)`. -/
theorem IsWeakHom.mem_verts_of_forall_lt_ne_left (hf : IsWeakHom (SimpleGraph.pathGraph n) G f)
    {C : DeletedComponent G v} {i j : Fin n} (hi : f i ∈ C.verts)
    (hne : ∀ t : Fin n, i ≤ t → t < j → f t ≠ v) :
    ∀ t : Fin n, i ≤ t → t < j → f t ∈ C.verts :=
  fun t hit htj ↦ hf.mem_verts_of_forall_ne_left (j := t) hi
    (fun s his hst ↦ hne s his (lt_of_le_of_lt hst htj)) t hit le_rfl

/-- Strict-upper backward continuity from `j - 1` on `[i, j)`. -/
theorem IsWeakHom.mem_verts_of_forall_lt_ne_pred (hf : IsWeakHom (SimpleGraph.pathGraph n) G f)
    {C : DeletedComponent G v} {i j : Fin n} (hij : i < j)
    (hj : f ⟨j.1 - 1, by omega⟩ ∈ C.verts) (hne : ∀ t : Fin n, i ≤ t → t < j → f t ≠ v) :
    ∀ t : Fin n, i ≤ t → t < j → f t ∈ C.verts := by
  have hmem := hf.mem_verts_of_forall_ne_right (i := i) (j := ⟨j.1 - 1, by omega⟩) hj
    (fun s his hsj' ↦ hne s his (by change s.1 < j.1; have : s.1 ≤ j.1 - 1 := hsj'; omega))
  exact fun t hit htj ↦ hmem t hit (by change t.1 ≤ j.1 - 1; have : t.1 < j.1 := htj; omega)

/-- Moving from `C₁.verts` at `i` to `C₂.verts` at `j` (`i < j`, `C₁ ≠ C₂`) hits `v` on `(i, j)`. -/
theorem IsWeakHom.exists_eq_of_mem_verts_ne (hf : IsWeakHom (SimpleGraph.pathGraph n) G f)
    {C₁ C₂ : DeletedComponent G v} {i j : Fin n} (hij : i < j) (hi : f i ∈ C₁.verts)
    (hj : f j ∈ C₂.verts) (hne : C₁ ≠ C₂) : ∃ t : Fin n, i < t ∧ t < j ∧ f t = v := by
  by_contra hno; push Not at hno
  have hall : ∀ t : Fin n, i ≤ t → t ≤ j → f t ≠ v := fun t hit htj ↦ by
    rcases eq_or_lt_of_le hit with rfl | hlt1
    · exact C₁.ne_of_mem_verts hi
    · rcases eq_or_lt_of_le htj with rfl | hlt2
      · exact C₂.ne_of_mem_verts hj
      · exact hno t hlt1 hlt2
  exact hne (DeletedComponent.eq_of_mem_verts_of_mem_verts
    (hf.mem_verts_of_forall_ne_left hi hall j (le_of_lt hij) le_rfl) hj)

/-- Last-exit index from `C.verts` on `[i, j]` (`f i ∈ C.verts`, `f j ∉ C.verts`). -/
theorem IsWeakHom.exists_last_mem_verts (hf : IsWeakHom (SimpleGraph.pathGraph n) G f)
    {C : DeletedComponent G v} {i j : Fin n} (hij : i < j) (hi : f i ∈ C.verts)
    (hj : f j ∉ C.verts) :
    ∃ t : Fin n, i ≤ t ∧ t < j ∧ f t ∈ C.border ∧
      (∃ ht : t.1 + 1 < n, f ⟨t.1 + 1, ht⟩ = v) ∧
      ∀ s : Fin n, t < s → s ≤ j → f s ∉ C.verts := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun t ↦ i ≤ t ∧ t ≤ j ∧ f t ∈ C.verts
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl, le_of_lt hij, hi⟩
  let t : Fin n := S.max' ⟨i, hiS⟩
  obtain ⟨-, hit, htj, htC⟩ := Finset.mem_filter.mp (S.max'_mem ⟨i, hiS⟩)
  have htC' : f t ∈ C.verts := htC
  have htj_lt : t < j := lt_of_le_of_ne htj fun heq ↦ hj (heq ▸ htC')
  have hafter : ∀ s : Fin n, t < s → s ≤ j → f s ∉ C.verts := fun s hts hsj hsC ↦
    not_le_of_gt hts (Finset.le_max' S s
      (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hit.trans (le_of_lt hts), hsj, hsC⟩))
  have ht1 : t.1 + 1 < n := by omega
  have ht'_not : f ⟨t.1 + 1, ht1⟩ ∉ C.verts := hafter ⟨t.1 + 1, ht1⟩
    (by change t.1 < t.1 + 1; omega) (by change t.1 + 1 ≤ j.1; have : t.1 < j.1 := htj_lt; omega)
  obtain ⟨ht'_eq, ht_bor⟩ := C.eq_center_and_mem_border_of_adjOrEq_of_notMem htC' ht'_not
    (adjOrEq_succ_of_isWeakHom hf t ht1)
  exact ⟨t, hit, htj_lt, ht_bor, ⟨ht1, ht'_eq⟩, hafter⟩

/-- Last-entry index at `v` before `C.verts` on `[i, j]` (`f i ∉ C.verts`, `f j ∈ C.verts`). -/
theorem IsWeakHom.exists_last_eq_center_before_verts (hf : IsWeakHom (SimpleGraph.pathGraph n) G f)
    {C : DeletedComponent G v} {i j : Fin n} (hij : i < j) (hi : f i ∉ C.verts)
    (hj : f j ∈ C.verts) :
    ∃ t : Fin n, i ≤ t ∧ t < j ∧ f t = v ∧ ∀ s : Fin n, t < s → s ≤ j → f s ∈ C.verts := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun t ↦ i ≤ t ∧ t ≤ j ∧ f t ∉ C.verts
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl, le_of_lt hij, hi⟩
  let t : Fin n := S.max' ⟨i, hiS⟩
  obtain ⟨-, hit, htj, htnot⟩ := Finset.mem_filter.mp (S.max'_mem ⟨i, hiS⟩)
  have htnot' : f t ∉ C.verts := htnot
  have htj_lt : t < j := lt_of_le_of_ne htj fun heq ↦ htnot' (heq.symm ▸ hj)
  have hafter : ∀ s : Fin n, t < s → s ≤ j → f s ∈ C.verts := fun s hts hsj ↦ by
    by_contra hsnot
    exact not_le_of_gt hts (Finset.le_max' S s
      (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hit.trans (le_of_lt hts), hsj, hsnot⟩))
  have ht1 : t.1 + 1 < n := by omega
  have ht'_mem : f ⟨t.1 + 1, ht1⟩ ∈ C.verts := hafter ⟨t.1 + 1, ht1⟩
    (by change t.1 < t.1 + 1; omega) (by change t.1 + 1 ≤ j.1; have : t.1 < j.1 := htj_lt; omega)
  obtain ⟨ht_eq, -⟩ := C.eq_center_and_mem_border_of_adjOrEq_of_notMem ht'_mem htnot'
    (SimpleGraph.adjOrEq_symm (adjOrEq_succ_of_isWeakHom hf t ht1))
  exact ⟨t, hit, htj_lt, ht_eq, hafter⟩

/-- Specialization of `exists_last_eq_center_before_verts` when `f i = v`. -/
theorem IsWeakHom.exists_last_eq_center_before_verts_of_eq
    (hf : IsWeakHom (SimpleGraph.pathGraph n) G f) {C : DeletedComponent G v} {i j : Fin n}
    (hij : i < j) (hi : f i = v) (hj : f j ∈ C.verts) :
    ∃ t : Fin n, i ≤ t ∧ t < j ∧ f t = v ∧ ∀ s : Fin n, t < s → s ≤ j → f s ∈ C.verts :=
  hf.exists_last_eq_center_before_verts hij (hi ▸ C.notMem_verts_self) hj

end PathWalkContinuity

section TreeComponents

variable {T : SimpleGraph V} {v : V}

/-- Bijection between `T.neighborSet v` and `DeletedComponent T v` in a tree `T`. -/
noncomputable def treeNeighborEquivDeletedComponent (hT : T.IsTree) (v : V) :
    ↥(T.neighborSet v) ≃ DeletedComponent T v :=
  TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT v

theorem treeNeighborEquivDeletedComponent_def (hT : T.IsTree) (v : V) :
    treeNeighborEquivDeletedComponent hT v =
      TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT v := rfl
@[simp, grind =] theorem treeNeighborEquivDeletedComponent_apply (hT : T.IsTree) (v : V)
    (x : ↥(T.neighborSet v)) :
    treeNeighborEquivDeletedComponent hT v x =
      deletedCompOf (G := T) (T.ne_of_adj ((T.mem_neighborSet v x.1).mp x.2)).symm :=
  TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply hT v x

/-- The unique neighbor of `v` belonging to a deleted component `C` of a tree `T`. -/
noncomputable def DeletedComponent.borderVertex (hT : T.IsTree) (C : DeletedComponent T v) : V :=
  ((treeNeighborEquivDeletedComponent hT v).symm C).1

theorem DeletedComponent.borderVertex_def (hT : T.IsTree) (C : DeletedComponent T v) :
    C.borderVertex hT = ((treeNeighborEquivDeletedComponent hT v).symm C).1 := rfl
theorem DeletedComponent.adj_borderVertex (hT : T.IsTree) (C : DeletedComponent T v) :
    T.Adj v (C.borderVertex hT) :=
  (T.mem_neighborSet v _).mp ((treeNeighborEquivDeletedComponent hT v).symm C).2

/-- `C.borderVertex hT` belongs to `C.verts`. -/
theorem DeletedComponent.borderVertex_mem_verts (hT : T.IsTree) (C : DeletedComponent T v) :
    C.borderVertex hT ∈ C.verts := by
  let x := (treeNeighborEquivDeletedComponent hT v).symm C
  have hx : x.1 ∈ C.verts := by
    refine C.mem_verts_iff.mpr ⟨(T.ne_of_adj ((T.mem_neighborSet v x.1).mp x.2)).symm, ?_⟩
    rw [← treeNeighborEquivDeletedComponent_apply hT v x]
    exact (treeNeighborEquivDeletedComponent hT v).apply_symm_apply C
  exact hx

/-- `C.borderVertex hT` belongs to `C.border`. -/
theorem DeletedComponent.borderVertex_mem_border (hT : T.IsTree) (C : DeletedComponent T v) :
    C.borderVertex hT ∈ C.border := ⟨C.borderVertex_mem_verts hT, C.adj_borderVertex hT⟩

/-- In a tree, the border of every deleted component `C` is `{C.borderVertex hT}`. -/
theorem DeletedComponent.border_eq_singleton (hT : T.IsTree) (C : DeletedComponent T v) :
    C.border = {C.borderVertex hT} := by
  ext u; simp only [DeletedComponent.mem_border_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨huC, hu_adj⟩ ↦ ?_, fun h ↦ h ▸ C.borderVertex_mem_border hT⟩
  have heq : treeNeighborEquivDeletedComponent hT v ⟨u, (T.mem_neighborSet v u).mpr hu_adj⟩ = C :=
    by
    rw [treeNeighborEquivDeletedComponent_apply]
    exact C.deletedCompOf_eq_of_mem_verts huC (T.ne_of_adj hu_adj).symm
  have hsymm := (treeNeighborEquivDeletedComponent hT v).symm_apply_eq.mpr heq.symm
  exact congrArg Subtype.val hsymm.symm

/-- In a tree, `C.verts` is a bridge cut for `(C.borderVertex hT, v)`. -/
theorem DeletedComponent.isBridgeCut_verts (hT : T.IsTree) (C : DeletedComponent T v) :
    T.IsBridgeCut C.verts (C.borderVertex hT) v := by
  refine (SimpleGraph.isBridgeCut_def T C.verts (C.borderVertex hT) v).mpr
    ⟨(C.adj_borderVertex hT).symm, C.borderVertex_mem_verts hT, C.notMem_verts_self,
      fun u w hadj hu hw ↦ ?_⟩
  have hadj' : T.AdjOrEq u w := SimpleGraph.adjOrEq_iff.mpr (Or.inl hadj)
  obtain ⟨rfl, hubor⟩ := C.eq_center_and_mem_border_of_adjOrEq_of_notMem hu hw hadj'
  rw [C.border_eq_singleton hT, Set.mem_singleton_iff] at hubor; exact ⟨hubor, rfl⟩

/-- In a tree, `s(v, C.borderVertex hT)` is a bridge of `T`. -/
theorem DeletedComponent.isBridge_v_borderVertex (hT : T.IsTree) (C : DeletedComponent T v) :
    T.IsBridge s(v, C.borderVertex hT) := (C.isBridgeCut_verts hT).compl.isBridge

/-- In a tree, `C.verts = T.bridgeReachSet (C.borderVertex hT) v`. -/
theorem DeletedComponent.verts_eq_bridgeReachSet (hT : T.IsTree) (C : DeletedComponent T v) :
    C.verts = T.bridgeReachSet (C.borderVertex hT) v :=
  ((C.isBridgeCut_verts hT).bridgeReachSet_eq hT.connected).symm

private theorem mem_support_of_isBridgeCut {G : SimpleGraph V} {S : Set V} {a b x y : V}
    (hcut : G.IsBridgeCut S a b) (w : G.Walk x y) (hx : x ∈ S) (hy : y ∉ S) :
    a ∈ w.support ∧ b ∈ w.support := by
  induction w with
  | nil => exact (hy hx).elim
  | @cons u z _ hadj w' ih =>
    by_cases hz : z ∈ S
    · obtain ⟨ha, hb⟩ := ih hz hy; exact ⟨List.mem_cons_of_mem u ha, List.mem_cons_of_mem u hb⟩
    · obtain ⟨rfl, rfl⟩ := (SimpleGraph.isBridgeCut_def G S a b |>.mp hcut).2.2.2 hadj hx hz
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem u w'.start_mem_support⟩

/-- For `x ∈ C.verts` and `y ∉ C.verts` in a tree `T`, `C.borderVertex hT` lies on `x ↝ y`. -/
theorem DeletedComponent.borderVertex_mem_uniquePath_support_of_notMem (hT : T.IsTree)
    (C : DeletedComponent T v) {x y : V} (hx : x ∈ C.verts) (hy : y ∉ C.verts) :
    C.borderVertex hT ∈ (hT.uniquePath x y).support :=
  (mem_support_of_isBridgeCut (C.isBridgeCut_verts hT) (hT.uniquePath x y) hx hy).1

/-- For `x ∈ C.verts` and `y ∉ C.verts` in a tree `T`, `v` lies on `hT.uniquePath x y`. -/
theorem DeletedComponent.mem_uniquePath_support_of_mem_verts_of_notMem (hT : T.IsTree)
    (C : DeletedComponent T v) {x y : V} (hx : x ∈ C.verts) (hy : y ∉ C.verts) :
    v ∈ (hT.uniquePath x y).support :=
  (mem_support_of_isBridgeCut (C.isBridgeCut_verts hT) (hT.uniquePath x y) hx hy).2

/-- Every vertex on `hT.uniquePath x y` between `x, y ∈ C.verts` stays in `C.verts`. -/
theorem DeletedComponent.mem_verts_of_mem_uniquePath_support (hT : T.IsTree)
    (C : DeletedComponent T v) {x y z : V} (hx : x ∈ C.verts) (hy : y ∈ C.verts)
    (hz : z ∈ (hT.uniquePath x y).support) : z ∈ C.verts := by
  have hbr : T.IsBridge s(C.borderVertex hT, v) := (C.isBridgeCut_verts hT).isBridge
  rw [C.verts_eq_bridgeReachSet hT] at hx hy ⊢
  exact hbr.mem_bridgeReachSet_of_mem_support_of_isPath (hT.uniquePath_isPath x y) hx hy hz

/-- For `x, y ≠ v` in a tree `T`, `v ∈ (hT.uniquePath x y).support` iff `x` and `y` lie in distinct
deleted components of `T - {v}`. -/
theorem mem_uniquePath_support_iff_deletedCompOf_ne (hT : T.IsTree) {x y : V} (hx : x ≠ v)
    (hy : y ≠ v) :
    v ∈ (hT.uniquePath x y).support ↔ deletedCompOf (G := T) hx ≠ deletedCompOf (G := T) hy := by
  refine ⟨fun hv heq ↦ ?_, fun hne ↦ ?_⟩
  · exact (deletedCompOf (G := T) hx).notMem_verts_self
      ((deletedCompOf (G := T) hx).mem_verts_of_mem_uniquePath_support hT
        (self_mem_verts_deletedCompOf hx) (heq ▸ self_mem_verts_deletedCompOf hy) hv)
  · exact (deletedCompOf (G := T) hx).mem_uniquePath_support_of_mem_verts_of_notMem hT
      (self_mem_verts_deletedCompOf hx) fun hyC ↦
        hne (DeletedComponent.eq_of_mem_verts_of_mem_verts hyC (self_mem_verts_deletedCompOf hy))

/-- If `x ∈ C.verts` and `y ∉ C.verts` in a tree `T`, distances add across `v`. -/
theorem DeletedComponent.dist_eq_add_of_mem_verts_of_notMem (hT : T.IsTree)
    (C : DeletedComponent T v) {x y : V} (hx : x ∈ C.verts) (hy : y ∉ C.verts) :
    T.dist x y = T.dist x v + T.dist v y :=
  (hT.dist_add_dist_eq_of_mem_uniquePath_support
    (C.mem_uniquePath_support_of_mem_verts_of_notMem hT hx hy)).symm

/-- Base-shift nesting (away from `C`): for `w ∈ C.verts` and `C' ≠ C`, `insert v C'.verts` lies in
the component of `T - {w}` containing `v`. -/
theorem DeletedComponent.verts_subset_of_ne (hT : T.IsTree) {C C' : DeletedComponent T v}
    (hC' : C' ≠ C) {w : V} (hw : w ∈ C.verts) :
    insert v C'.verts ⊆ (deletedCompOf (G := T) (C.ne_of_mem_verts hw).symm).verts := by
  intro u hu
  rcases Set.mem_insert_iff.mp hu with rfl | huC'
  · exact self_mem_verts_deletedCompOf (C.ne_of_mem_verts hw).symm
  · have huw : u ≠ w := fun heq ↦
      Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne hC') huC' (heq ▸ hw)
    refine DeletedComponent.mem_verts_iff.mpr ⟨huw, ?_⟩
    by_contra hcomp_ne
    have hw_supp := (mem_uniquePath_support_iff_deletedCompOf_ne (v := w) hT huw
      (C.ne_of_mem_verts hw).symm).mpr hcomp_ne
    rw [← hT.uniquePath_reverse v u, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw_supp
    rcases Set.mem_insert_iff.mp (C'.mem_insert_verts_of_isPath_from_center
      (Set.mem_insert_of_mem v huC') (hT.uniquePath_isPath v u) hw_supp) with hwv | hwC'
    · exact C.ne_of_mem_verts hw hwv
    · exact Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne hC') hwC' hw

/-- Base-shift reach growth: for `w ∈ C.verts` and `C' ≠ C`, `C'.reach + T.dist v w` is at most
the reach of the component of `T - {w}` containing `v`. -/
theorem DeletedComponent.reach_add_dist_le_of_ne [Finite V] (hT : T.IsTree)
    {C C' : DeletedComponent T v} (hC' : C' ≠ C) {w : V} (hw : w ∈ C.verts) :
    C'.reach + T.dist v w ≤ (deletedCompOf (G := T) (C.ne_of_mem_verts hw).symm).reach := by
  obtain ⟨u, huC', hdist⟩ := C'.exists_mem_verts_dist_eq_reach hT.connected
  have hu_notC := Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne hC') huC'
  have hwu : T.dist w u = C'.reach + T.dist v w := by
    rw [C.dist_eq_add_of_mem_verts_of_notMem hT hw hu_notC,
      SimpleGraph.dist_comm (u := w) (v := v), hdist, add_comm]
  exact hwu ▸
    (deletedCompOf (G := T) (C.ne_of_mem_verts hw).symm).dist_le_reach_of_mem_verts hT.connected
      (C.verts_subset_of_ne hT hC' hw (Set.mem_insert_of_mem v huC'))

/-- Strict base-shift reach growth for `w ∈ C.verts` and `C' ≠ C` in a finite tree. -/
theorem DeletedComponent.reach_lt_of_ne [Finite V] (hT : T.IsTree) {C C' : DeletedComponent T v}
    (hC' : C' ≠ C) {w : V} (hw : w ∈ C.verts) :
    C'.reach < (deletedCompOf (G := T) (C.ne_of_mem_verts hw).symm).reach := by
  have hpos := (hT.connected v w).pos_dist_of_ne (C.ne_of_mem_verts hw).symm
  have hle := C.reach_add_dist_le_of_ne hT hC' hw; omega

/-- Base-shift nesting (inside `C`): for `w ∈ C.verts`, every deleted component `C''` of `T - {w}`
distinct from the component containing `v` satisfies `C''.verts ⊆ C.verts`. -/
theorem DeletedComponent.verts_subset_of_ne_parentComp (hT : T.IsTree) (C : DeletedComponent T v)
    {w : V} (hw : w ∈ C.verts) {C'' : DeletedComponent T w}
    (hC'' : C'' ≠ deletedCompOf (G := T) (C.ne_of_mem_verts hw).symm) :
    C''.verts ⊆ C.verts := by
  intro u hu
  have hv_not : v ∉ C''.verts := fun hvC'' ↦ hC'' (DeletedComponent.eq_of_mem_verts_of_mem_verts
    hvC'' (self_mem_verts_deletedCompOf (C.ne_of_mem_verts hw).symm))
  have hw_path := C''.mem_uniquePath_support_of_mem_verts_of_notMem hT hu hv_not
  by_contra hu_notC
  have hv_path := C.mem_uniquePath_support_of_mem_verts_of_notMem hT hw hu_notC
  have hd1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hw_path
  have hd2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hv_path
  have hcomm1 : T.dist u w = T.dist w u := SimpleGraph.dist_comm
  have hcomm2 : T.dist u v = T.dist v u := SimpleGraph.dist_comm
  have hpos := (hT.connected w v).pos_dist_of_ne (C.ne_of_mem_verts hw); omega

/-- Additive distance decomposition for vertices in child components `C'' ≠ C_v` at `w`. -/
theorem DeletedComponent.dist_eq_add_of_ne_parentComp (hT : T.IsTree) (C : DeletedComponent T v)
    {w : V} (hw : w ∈ C.verts) {C'' : DeletedComponent T w}
    (hC'' : C'' ≠ deletedCompOf (G := T) (C.ne_of_mem_verts hw).symm) {u : V}
    (hu : u ∈ C''.verts) : T.dist u v = T.dist u w + T.dist w v :=
  C''.dist_eq_add_of_mem_verts_of_notMem hT hu fun hvC'' ↦
    hC'' (DeletedComponent.eq_of_mem_verts_of_mem_verts hvC''
      (self_mem_verts_deletedCompOf (C.ne_of_mem_verts hw).symm))

/-- Reach bound `C''.reach + T.dist w v ≤ C.reach` for child components `C'' ≠ C_v` at `w`. -/
theorem DeletedComponent.reach_add_dist_le_parent_reach [Finite V] (hT : T.IsTree)
    (C : DeletedComponent T v) {w : V} (hw : w ∈ C.verts) {C'' : DeletedComponent T w}
    (hC'' : C'' ≠ deletedCompOf (G := T) (C.ne_of_mem_verts hw).symm) :
    C''.reach + T.dist w v ≤ C.reach := by
  obtain ⟨u, huC'', hdist⟩ := C''.exists_mem_verts_dist_eq_reach hT.connected
  have hadd := C.dist_eq_add_of_ne_parentComp hT hw hC'' huC''
  have hcomm1 : T.dist u v = T.dist v u := SimpleGraph.dist_comm
  have hcomm2 : T.dist u w = T.dist w u := SimpleGraph.dist_comm
  have hle := C.dist_le_reach_of_mem_verts hT.connected
    (C.verts_subset_of_ne_parentComp hT hw hC'' huC'')
  omega

end TreeComponents

end DeletedComponents

/-! ### 3. Switching Walks, Safety-Distance Bound, and Path-Crossing Criterion -/

section Switching

variable {V : Type*}

/-- `B` switches with `A` at `v` witnessed by distinct components `Cα`, `Cβ`, `Cγ` of `G - {v}`. -/
def SwitchesWithComponents {n : ℕ} (G : SimpleGraph V) (A B : Fin n → V) (v : V)
    (Cα Cβ Cγ : DeletedComponent G v) : Prop :=
  Cα ≠ Cβ ∧ Cα ≠ Cγ ∧ Cβ ≠ Cγ ∧
    ∃ i j : Fin n, i < j ∧ A i ∈ Cα.verts ∧ B i ∈ Cβ.verts ∧
      A j ∈ Cγ.verts ∧ B j = v ∧ ∀ t : Fin n, i ≤ t → t < j → B t ≠ v

theorem switchesWithComponents_def {n : ℕ} (G : SimpleGraph V) (A B : Fin n → V) (v : V)
    (Cα Cβ Cγ : DeletedComponent G v) :
    SwitchesWithComponents G A B v Cα Cβ Cγ =
      (Cα ≠ Cβ ∧ Cα ≠ Cγ ∧ Cβ ≠ Cγ ∧
        ∃ i j : Fin n, i < j ∧ A i ∈ Cα.verts ∧ B i ∈ Cβ.verts ∧
          A j ∈ Cγ.verts ∧ B j = v ∧ ∀ t : Fin n, i ≤ t → t < j → B t ≠ v) := rfl
@[simp, grind =] theorem switchesWithComponents_iff {n : ℕ} {G : SimpleGraph V} {A B : Fin n → V}
    {v : V} {Cα Cβ Cγ : DeletedComponent G v} :
    SwitchesWithComponents G A B v Cα Cβ Cγ ↔
      Cα ≠ Cβ ∧ Cα ≠ Cγ ∧ Cβ ≠ Cγ ∧
        ∃ i j : Fin n, i < j ∧ A i ∈ Cα.verts ∧ B i ∈ Cβ.verts ∧
          A j ∈ Cγ.verts ∧ B j = v ∧ ∀ t : Fin n, i ≤ t → t < j → B t ≠ v := Iff.rfl

/-- `B` switches with `A` at `v` for some three distinct deleted components of `G - {v}`. -/
def SwitchesWithAt {n : ℕ} (G : SimpleGraph V) (A B : Fin n → V) (v : V) : Prop :=
  ∃ Cα Cβ Cγ : DeletedComponent G v, SwitchesWithComponents G A B v Cα Cβ Cγ

theorem switchesWithAt_def {n : ℕ} (G : SimpleGraph V) (A B : Fin n → V) (v : V) :
    SwitchesWithAt G A B v =
      (∃ Cα Cβ Cγ : DeletedComponent G v, SwitchesWithComponents G A B v Cα Cβ Cγ) := rfl
@[simp, grind =] theorem switchesWithAt_iff {n : ℕ} {G : SimpleGraph V} {A B : Fin n → V} {v : V} :
    SwitchesWithAt G A B v ↔
      ∃ Cα Cβ Cγ : DeletedComponent G v, SwitchesWithComponents G A B v Cα Cβ Cγ := Iff.rfl
theorem SwitchesWithComponents.switchesWithAt {n : ℕ} {G : SimpleGraph V} {A B : Fin n → V}
    {v : V} {Cα Cβ Cγ : DeletedComponent G v}
    (h : SwitchesWithComponents G A B v Cα Cβ Cγ) : SwitchesWithAt G A B v := ⟨Cα, Cβ, Cγ, h⟩

/-- Unpack `SwitchesWithComponents` with `B t ∈ Cβ.verts` for all `i ≤ t < j`. -/
theorem SwitchesWithComponents.exists_indices_mem_verts {n : ℕ} {G : SimpleGraph V}
    {A B : Fin n → V} {v : V} {Cα Cβ Cγ : DeletedComponent G v}
    (hB : IsWeakHom (SimpleGraph.pathGraph n) G B)
    (hsw : SwitchesWithComponents G A B v Cα Cβ Cγ) :
    ∃ i j : Fin n, i < j ∧ A i ∈ Cα.verts ∧ B i ∈ Cβ.verts ∧ A j ∈ Cγ.verts ∧ B j = v ∧
      ∀ t : Fin n, i ≤ t → t < j → B t ∈ Cβ.verts := by
  obtain ⟨-, -, -, i, j, hij, hAi, hBi, hAj, hBj, hBne⟩ := hsw
  exact ⟨i, j, hij, hAi, hBi, hAj, hBj, hB.mem_verts_of_forall_lt_ne_left hBi hBne⟩

/-- Asymmetry of `SwitchesWithAt` on `SimpleGraph.starGraph (0 : Fin 4)`. -/
theorem exists_switchesWithAt_not_symm :
    ∃ (n : ℕ) (A B : Fin n → Fin 4),
      IsWeakHom (SimpleGraph.pathGraph n) (SimpleGraph.starGraph (0 : Fin 4)) A ∧
      IsWeakHom (SimpleGraph.pathGraph n) (SimpleGraph.starGraph (0 : Fin 4)) B ∧
      SwitchesWithAt (SimpleGraph.starGraph (0 : Fin 4)) A B 0 ∧
      ¬ SwitchesWithAt (SimpleGraph.starGraph (0 : Fin 4)) B A 0 := by
  let S := SimpleGraph.starGraph (0 : Fin 4)
  have hTS : S.IsTree := SimpleGraph.isTree_starGraph (0 : Fin 4)
  let A : Fin 3 → Fin 4 := ![1, 0, 3]
  let B : Fin 3 → Fin 4 := ![2, 2, 0]
  have hA : IsWeakHom (SimpleGraph.pathGraph 3) S A := fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;>
      simp_all [A, S, SimpleGraph.pathGraph_adj, SimpleGraph.adjOrEq_iff]
  have hB : IsWeakHom (SimpleGraph.pathGraph 3) S B := fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;>
      simp_all [B, S, SimpleGraph.pathGraph_adj, SimpleGraph.adjOrEq_iff]
  have hcomp_ne : ∀ {x y : Fin 4} (hx : x ≠ 0) (hy : y ≠ 0), x ≠ y →
      deletedCompOf (G := S) hx ≠ deletedCompOf (G := S) hy := fun hx hy hxy heq ↦ by
    let eqv := treeNeighborEquivDeletedComponent hTS 0
    have h1 : eqv ⟨_, (S.mem_neighborSet 0 _).mpr (SimpleGraph.starGraph_center_adj hx.symm)⟩ =
        eqv ⟨_, (S.mem_neighborSet 0 _).mpr (SimpleGraph.starGraph_center_adj hy.symm)⟩ := by
      simpa [eqv] using heq
    exact hxy (congrArg Subtype.val (eqv.injective h1))
  have hswAB : SwitchesWithAt S A B 0 :=
    ⟨deletedCompOf (by decide : (1 : Fin 4) ≠ 0), deletedCompOf (by decide : (2 : Fin 4) ≠ 0),
      deletedCompOf (by decide : (3 : Fin 4) ≠ 0), hcomp_ne _ _ (by decide),
      hcomp_ne _ _ (by decide), hcomp_ne _ _ (by decide), 0, 2, by decide,
      self_mem_verts_deletedCompOf _, self_mem_verts_deletedCompOf _,
      self_mem_verts_deletedCompOf _, rfl, fun t _ _ ↦ by fin_cases t <;> simp_all [B]⟩
  have hnotBA : ¬ SwitchesWithAt S B A 0 := by
    rintro ⟨Cα, _, Cγ, -, hαγ, -, i, j, hij, hBi, -, hBj, hAj, -⟩
    have hj : j = 1 := by fin_cases j <;> simp_all [A]
    subst hj
    have hi : i = 0 := by fin_cases i <;> simp_all
    subst hi; exact hαγ (DeletedComponent.eq_of_mem_verts_of_mem_verts hBi hBj)
  exact ⟨3, A, B, hA, hB, hswAB, hnotBA⟩

/-- Safety-distance upper bound at a switch: `G.pairDistMin A B ≤ min Cβ.reach Cγ.reach`. -/
theorem pairDistMin_le_min_reach_of_switchesWithComponents [Finite V] {G : SimpleGraph V}
    {n : ℕ} {A B : Fin n → V} {v : V} {Cα Cβ Cγ : DeletedComponent G v} (hG : G.Connected)
    (hA : IsWeakHom (SimpleGraph.pathGraph n) G A) (hB : IsWeakHom (SimpleGraph.pathGraph n) G B)
    (hsw : SwitchesWithComponents G A B v Cα Cβ Cγ) :
    G.pairDistMin A B ≤ min Cβ.reach Cγ.reach := by
  obtain ⟨-, hαγ, -, i, j, hij, hAi, hBi, hAj, hBj, hBne⟩ := hsw
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨t, hit, htj, hAt⟩ := hA.exists_eq_of_mem_verts_ne hij hAi hAj hαγ
  have hBt : B t ∈ Cβ.verts := hB.mem_verts_of_forall_lt_ne_left hBi hBne t (le_of_lt hit) htj
  exact le_min
    ((G.pairDistMin_le A B t).trans (hAt ▸ Cβ.dist_le_reach_of_mem_verts hG hBt))
    ((G.pairDistMin_le A B j).trans (hBj ▸ Cγ.dist_center_le_reach_of_mem_verts hG hAj))

/-- Component-and-index refinement of the tree path-crossing switch criterion (`B j ≠ A i`). -/
theorem exists_switchesWithComponents_of_path_crossing {T : SimpleGraph V} (hT : T.IsTree)
    {n : ℕ} {A B : Fin n → V} (hA : IsWeakHom (SimpleGraph.pathGraph n) T A)
    (hB : IsWeakHom (SimpleGraph.pathGraph n) T B) (hdist : ∀ t : Fin n, 2 ≤ T.dist (A t) (B t))
    {i j : Fin n} (hij : i < j) (hne : B j ≠ A i)
    (h1 : ∀ t : Fin n, i ≤ t → t < j → B t ∉ (hT.uniquePath (A i) (A t)).support)
    (h2 : B j ∈ (hT.uniquePath (A i) (A j)).support) :
    ∃ (hAj : A j ≠ B j) (Cβ : DeletedComponent T (B j)) (t₀ : Fin n),
      let Cα : DeletedComponent T (B j) := deletedCompOf hne.symm
      let Cγ : DeletedComponent T (B j) := deletedCompOf hAj
      i ≤ t₀ ∧ t₀ < j ∧ B ⟨j.1 - 1, by omega⟩ ∈ Cβ.verts ∧
      A t₀ ∈ Cα.verts ∧ B t₀ ∈ Cβ.verts ∧ A j ∈ Cγ.verts ∧
      (∀ t : Fin n, t₀ ≤ t → t < j → B t ≠ B j) ∧
      SwitchesWithComponents T A B (B j) Cα Cβ Cγ := by
  have hAj : A j ≠ B j := fun heq ↦ by
    have hd := hdist j; rw [heq, SimpleGraph.dist_self] at hd; omega
  let Cα : DeletedComponent T (B j) := deletedCompOf hne.symm
  let Cγ : DeletedComponent T (B j) := deletedCompOf hAj
  have hAi_mem : A i ∈ Cα.verts := self_mem_verts_deletedCompOf hne.symm
  have hAj_mem : A j ∈ Cγ.verts := self_mem_verts_deletedCompOf hAj
  have hαγ : Cα ≠ Cγ := (mem_uniquePath_support_iff_deletedCompOf_ne hT hne.symm hAj).mp h2
  let j' : Fin n := ⟨j.1 - 1, by omega⟩
  have hij' : i ≤ j' := by change i.1 ≤ j.1 - 1; have : i.1 < j.1 := hij; omega
  have hj'j : j' < j := by change j.1 - 1 < j.1; have : i.1 < j.1 := hij; omega
  have hadj_j' : (SimpleGraph.pathGraph n).Adj j' j :=
    SimpleGraph.pathGraph_adj.mpr (Or.inl (by simp [j']; omega))
  have hAj'_ne : A j' ≠ B j := fun heq ↦ by
    have hd1 := hA.dist_le_one_of_adj hadj_j'; rw [heq, SimpleGraph.dist_comm] at hd1
    have hd2 := hdist j; omega
  have hAj'_mem : A j' ∈ Cγ.verts :=
    Cγ.mem_verts_of_adjOrEq hAj_mem hAj'_ne (SimpleGraph.adjOrEq_symm (hA hadj_j'))
  have hAj'_notα : A j' ∉ Cα.verts :=
    Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne hαγ).symm hAj'_mem
  have hv_in_j' := Cα.mem_uniquePath_support_of_mem_verts_of_notMem hT hAi_mem hAj'_notα
  have hBj'_ne : B j' ≠ B j := fun heq ↦ h1 j' hij' hj'j (heq ▸ hv_in_j')
  let Cβ : DeletedComponent T (B j) := deletedCompOf hBj'_ne
  have hBj'_mem : B j' ∈ Cβ.verts := self_mem_verts_deletedCompOf hBj'_ne
  have hBj'_adj : T.Adj (B j) (B j') :=
    (SimpleGraph.adjOrEq_iff.mp (hB hadj_j')).elim SimpleGraph.Adj.symm fun h ↦ (hBj'_ne h).elim
  have hBj'_eq_bor : B j' = Cβ.borderVertex hT := by
    have hmem : B j' ∈ Cβ.border := ⟨hBj'_mem, hBj'_adj⟩
    rwa [Cβ.border_eq_singleton hT, Set.mem_singleton_iff] at hmem
  have hαβ : Cα ≠ Cβ := fun heq ↦ by
    have hbor : Cβ.borderVertex hT ∈ (hT.uniquePath (A i) (A j')).support :=
      heq ▸ Cα.borderVertex_mem_uniquePath_support_of_notMem hT hAi_mem hAj'_notα
    exact h1 j' hij' hj'j (hBj'_eq_bor.symm ▸ hbor)
  have hβγ : Cβ ≠ Cγ := fun heq ↦ by
    have hAi_notγ := Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne hαγ) hAi_mem
    have hbor : Cβ.borderVertex hT ∈ (hT.uniquePath (A j') (A i)).support :=
      heq.symm ▸ Cγ.borderVertex_mem_uniquePath_support_of_notMem hT hAj'_mem hAi_notγ
    rw [← hT.uniquePath_reverse (A i) (A j'), SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hbor
    exact h1 j' hij' hj'j (hBj'_eq_bor.symm ▸ hbor)
  have hAj_notα := Set.disjoint_left.mp (DeletedComponent.disjoint_verts_of_ne hαγ).symm hAj_mem
  obtain ⟨t₀, hit₀, ht₀j, ht₀_bor, -, hafter⟩ := hA.exists_last_mem_verts hij hAi_mem hAj_notα
  have hBt_ne : ∀ t : Fin n, t₀ ≤ t → t < j → B t ≠ B j := fun t ht₀t htj heq ↦ by
    rcases eq_or_lt_of_le ht₀t with rfl | hlt
    · have hd1 : T.dist (A t₀) (B j) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr ht₀_bor.2.symm
      have hd2 := hdist t₀; rw [heq, hd1] at hd2; omega
    · exact h1 t (hit₀.trans (le_of_lt hlt)) htj (heq ▸
        Cα.mem_uniquePath_support_of_mem_verts_of_notMem hT hAi_mem (hafter t hlt (le_of_lt htj)))
  have hBt₀_mem := hB.mem_verts_of_forall_lt_ne_pred ht₀j hBj'_mem hBt_ne t₀ le_rfl ht₀j
  exact ⟨hAj, Cβ, t₀, hit₀, ht₀j, hBj'_mem, ht₀_bor.1, hBt₀_mem, hAj_mem, hBt_ne,
    hαβ, hαγ, hβγ, t₀, j, ht₀j, ht₀_bor.1, hBt₀_mem, hAj_mem, rfl, hBt_ne⟩

/-- Path-crossing criterion for switching on a tree (repaired with `B j ≠ A i`). -/
theorem switchesWithAt_of_path_crossing {T : SimpleGraph V} (hT : T.IsTree)
    {n : ℕ} {A B : Fin n → V} (hA : IsWeakHom (SimpleGraph.pathGraph n) T A)
    (hB : IsWeakHom (SimpleGraph.pathGraph n) T B) (hdist : ∀ t : Fin n, 2 ≤ T.dist (A t) (B t))
    {i j : Fin n} (hij : i < j) (hne : B j ≠ A i)
    (h1 : ∀ t : Fin n, i ≤ t → t < j → B t ∉ (hT.uniquePath (A i) (A t)).support)
    (h2 : B j ∈ (hT.uniquePath (A i) (A j)).support) :
    SwitchesWithAt T A B (B j) := by
  obtain ⟨_, _, _, -, -, -, -, -, -, -, hsw⟩ :=
    exists_switchesWithComponents_of_path_crossing hT hA hB hdist hij hne h1 h2
  exact hsw.switchesWithAt

/-- Counterexample on `SimpleGraph.pathGraph 5` showing `B j ≠ A i` is essential in
`switchesWithAt_of_path_crossing`. -/
theorem not_switchesWithAt_pathGraph_five_counterexample :
    ∃ (hT : (SimpleGraph.pathGraph 5).IsTree) (A B : Fin 3 → Fin 5),
      IsWeakHom (SimpleGraph.pathGraph 3) (SimpleGraph.pathGraph 5) A ∧
      IsWeakHom (SimpleGraph.pathGraph 3) (SimpleGraph.pathGraph 5) B ∧
      (∀ t : Fin 3, 2 ≤ (SimpleGraph.pathGraph 5).dist (A t) (B t)) ∧
      (0 : Fin 3) < 2 ∧
      (∀ t : Fin 3, 0 ≤ t → t < 2 → B t ∉ (hT.uniquePath (A 0) (A t)).support) ∧
      B 2 ∈ (hT.uniquePath (A 0) (A 2)).support ∧
      ¬ SwitchesWithAt (SimpleGraph.pathGraph 5) A B (B 2) := by
  have hT : (SimpleGraph.pathGraph 5).IsTree := SimpleGraph.isTree_pathGraph_add_one 4
  let A : Fin 3 → Fin 5 := ![2, 3, 4]
  let B : Fin 3 → Fin 5 := ![0, 1, 2]
  have hA : IsWeakHom (SimpleGraph.pathGraph 3) (SimpleGraph.pathGraph 5) A := fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;>
      simp_all [A, SimpleGraph.pathGraph_adj, SimpleGraph.adjOrEq_iff]
  have hB : IsWeakHom (SimpleGraph.pathGraph 3) (SimpleGraph.pathGraph 5) B := fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;>
      simp_all [B, SimpleGraph.pathGraph_adj, SimpleGraph.adjOrEq_iff]
  have hdist : ∀ t : Fin 3, 2 ≤ (SimpleGraph.pathGraph 5).dist (A t) (B t) := fun t ↦ by
    rw [SimpleGraph.dist_pathGraph_eq_natDist]; fin_cases t <;> simp [A, B, Nat.dist]
  have h23 : (SimpleGraph.pathGraph 5).Adj 2 3 := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  have h34 : (SimpleGraph.pathGraph 5).Adj 3 4 := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  have hp01 : hT.uniquePath (2 : Fin 5) 3 = SimpleGraph.Walk.cons h23 .nil :=
    (hT.uniquePath_eq_of_isPath (SimpleGraph.Walk.IsPath.mk' (by simp))).symm
  have hp02 : hT.uniquePath (2 : Fin 5) 4 =
      SimpleGraph.Walk.cons h23 (SimpleGraph.Walk.cons h34 .nil) :=
    (hT.uniquePath_eq_of_isPath (SimpleGraph.Walk.IsPath.mk' (by simp))).symm
  have h1 : ∀ t : Fin 3, 0 ≤ t → t < 2 → B t ∉ (hT.uniquePath (A 0) (A t)).support := by
    intro t _ hlt; fin_cases t
    · simp [A, B]
    · simp [A, B, hp01]
    · simp at hlt
  have hnot : ¬ SwitchesWithAt (SimpleGraph.pathGraph 5) A B (B 2) := by
    rintro ⟨Cα, Cβ, Cγ, hαβ, hαγ, hβγ, -⟩
    let e := (treeNeighborEquivDeletedComponent hT (B 2)).symm
    let _ : Fintype ↥((SimpleGraph.pathGraph 5).neighborSet (B 2)) := Fintype.ofFinite _
    have hcard3 : 3 ≤ ((SimpleGraph.pathGraph 5).neighborSet (B 2)).ncard := by
      classical
      let S3 : Finset ↥((SimpleGraph.pathGraph 5).neighborSet (B 2)) := {e Cα, e Cβ, e Cγ}
      have hcard : S3.card = 3 := Finset.card_eq_three.mpr
        ⟨e Cα, e Cβ, e Cγ, e.injective.ne hαβ, e.injective.ne hαγ, e.injective.ne hβγ, rfl⟩
      have hle_univ := Finset.card_le_univ S3
      rw [← Set.fintypeCard_eq_ncard]; omega
    have hle2 := ncard_neighborSet_pathGraph_le_two (n := 5) (B 2); omega
  exact ⟨hT, A, B, hA, hB, hdist, by decide, h1, by simp [A, B, hp02], hnot⟩

end Switching

/-! ### 4. Sorted Component Reaches and Triod Size -/

section TriodSize

variable {V W : Type*}

/-- Non-increasing sorted list of `DeletedComponent.reach` over `DeletedComponent G v`. -/
noncomputable def sortedCompReaches (G : SimpleGraph V) (v : V) : List ℕ :=
  @dite (List ℕ) (Finite (DeletedComponent G v)) (Classical.dec _)
    (fun h ↦ (((@Fintype.ofFinite _ h).elems.val.map DeletedComponent.reach).sort).reverse)
    (fun _ ↦ [])

theorem sortedCompReaches_def (G : SimpleGraph V) (v : V) :
    sortedCompReaches G v =
      @dite (List ℕ) (Finite (DeletedComponent G v)) (Classical.dec _)
        (fun h ↦ (((@Fintype.ofFinite _ h).elems.val.map DeletedComponent.reach).sort).reverse)
        (fun _ ↦ []) := rfl

private theorem sortedCompReaches_of_finite (G : SimpleGraph V) (v : V)
    (h : Finite (DeletedComponent G v)) :
    sortedCompReaches G v =
      (((@Fintype.ofFinite _ h).elems.val.map DeletedComponent.reach).sort).reverse := by
  rw [sortedCompReaches_def]
  cases Classical.dec (Finite (DeletedComponent G v)) with
  | isTrue _ => rfl
  | isFalse hn => exact (hn h).elim

private theorem sortedCompReaches_of_not_finite (G : SimpleGraph V) (v : V)
    (h : ¬ Finite (DeletedComponent G v)) : sortedCompReaches G v = [] := by
  rw [sortedCompReaches_def]
  exact (@dite_eq_right_iff _ (Finite (DeletedComponent G v)) (Classical.dec _) _ _).mpr
    fun hy ↦ (h hy).elim

/-- The `k`-th largest component reach $\mathfrak{R}(C_k(v))$ (`1`-indexed, defaulting to `0`). -/
noncomputable def nthCompReach (G : SimpleGraph V) (v : V) (k : ℕ) : ℕ :=
  (sortedCompReaches G v).getD (k - 1) 0

theorem nthCompReach_def (G : SimpleGraph V) (v : V) (k : ℕ) :
    nthCompReach G v k = (sortedCompReaches G v).getD (k - 1) 0 := rfl

/-- The triod size $\eta(v)$ of vertex `v` in `T`. -/
noncomputable def triodSizeVertex (T : SimpleGraph V) (v : V) : ℕ :=
  if 3 ≤ (T.neighborSet v).ncard then nthCompReach T v 3 else 0

theorem triodSizeVertex_def (T : SimpleGraph V) (v : V) :
    triodSizeVertex T v = if 3 ≤ (T.neighborSet v).ncard then nthCompReach T v 3 else 0 := rfl

/-- The triod size $\mathfrak{H}(T)$ of a graph `T`. -/
noncomputable def triodSize (T : SimpleGraph V) : ℕ :=
  sSup (Set.range (triodSizeVertex T))

theorem triodSize_def (T : SimpleGraph V) :
    triodSize T = sSup (Set.range (triodSizeVertex T)) := rfl

/-- Multiset characterization of `sortedCompReaches G v` on finite deleted-component types. -/
theorem coe_sortedCompReaches (G : SimpleGraph V) (v : V) [Fintype (DeletedComponent G v)] :
    ((sortedCompReaches G v : List ℕ) : Multiset ℕ) =
      (Finset.univ : Finset (DeletedComponent G v)).val.map DeletedComponent.reach := by
  have hfin : Finite (DeletedComponent G v) := inferInstance
  have helems : (@Fintype.ofFinite (DeletedComponent G v) hfin).elems =
      (Finset.univ : Finset (DeletedComponent G v)) :=
    congrArg (@Fintype.elems (DeletedComponent G v)) (Subsingleton.elim _ _)
  rw [sortedCompReaches_of_finite G v hfin, Multiset.coe_reverse, Multiset.sort_eq, helems]

/-- `sortedCompReaches G v` is sorted in non-increasing order (`· ≥ ·`). -/
theorem sortedCompReaches_pairwise_ge (G : SimpleGraph V) (v : V) :
    (sortedCompReaches G v).Pairwise (· ≥ ·) := by
  by_cases h : Finite (DeletedComponent G v)
  · rw [sortedCompReaches_of_finite G v h]
    exact List.pairwise_reverse.mpr (Multiset.pairwise_sort _ (· ≤ ·))
  · rw [sortedCompReaches_of_not_finite G v h]
    simp

/-- In any tree `T`, `(sortedCompReaches T v).length = (T.neighborSet v).ncard`. -/
theorem length_sortedCompReaches {T : SimpleGraph V} (hT : T.IsTree) (v : V) :
    (sortedCompReaches T v).length = (T.neighborSet v).ncard := by
  let e := treeNeighborEquivDeletedComponent hT v
  by_cases h : Finite (DeletedComponent T v)
  · classical
    let _ : Fintype (DeletedComponent T v) := Fintype.ofFinite _
    have hcard : (sortedCompReaches T v).length = Fintype.card (DeletedComponent T v) := by
      rw [← Multiset.coe_card, coe_sortedCompReaches T v]
      simp
    rw [hcard, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq, Nat.card_congr e.symm]
  · have hinf : (T.neighborSet v).Infinite := fun hfin ↦ by
      have : Finite ↥(T.neighborSet v) := hfin.to_subtype; exact h (Finite.of_equiv _ e)
    rw [sortedCompReaches_of_not_finite T v h, hinf.ncard, List.length_nil]

private theorem list_getD_zero_of_length_le {L : List ℕ} {i : ℕ} (hi : L.length ≤ i) :
    L.getD i 0 = 0 := by
  induction L generalizing i with
  | nil => simp
  | cons a L' ih =>
    cases i with
    | zero => simp at hi
    | succ j => rw [List.getD_cons_succ]; exact ih (by simp at hi; omega)

/-- In any tree `T`, `triodSizeVertex T v = nthCompReach T v 3`. -/
theorem triodSizeVertex_eq_nthCompReach_three {T : SimpleGraph V} (hT : T.IsTree) (v : V) :
    triodSizeVertex T v = nthCompReach T v 3 := by
  rw [triodSizeVertex_def]; split_ifs with h3
  · rfl
  · rw [← length_sortedCompReaches hT v] at h3
    rw [nthCompReach_def]
    exact (list_getD_zero_of_length_le (by omega)).symm

/-- Degree-based expression for `triodSizeVertex` on a `Fintype` vertex carrier. -/
theorem triodSizeVertex_eq_of_degree [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (v : V) : triodSizeVertex T v = if 3 ≤ T.degree v then nthCompReach T v 3 else 0 := by
  rw [triodSizeVertex_def, SimpleGraph.ncard_neighborSet]

private theorem le_getD_iff_le_countP {L : List ℕ} (hL : L.Pairwise (· ≥ ·)) {k d : ℕ}
    (hk : 1 ≤ k) (hd : 1 ≤ d) :
    d ≤ L.getD (k - 1) 0 ↔ k ≤ L.countP (fun x ↦ decide (d ≤ x)) := by
  induction L generalizing k with
  | nil => simp only [List.getD_nil, List.countP_nil]; omega
  | cons a L' ih =>
    obtain ⟨ha, hL'⟩ := List.pairwise_cons.mp hL
    have hzero : ¬ d ≤ a → L'.countP (fun x ↦ decide (d ≤ x)) = 0 := fun hnot ↦
      List.countP_eq_zero.mpr fun b hb ↦ by simp only [decide_eq_true_eq]; have := ha b hb; omega
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp only [Nat.sub_self, List.getD_cons_zero, List.countP_cons]
      by_cases hda : d ≤ a <;> simp [hda, hzero]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hget : (a :: L').getD (m + 1 - 1) 0 = L'.getD (m - 1) 0 := by
        rw [show m + 1 - 1 = (m - 1) + 1 by omega, List.getD_cons_succ]
      rw [hget, ih hL' (by omega), List.countP_cons]
      by_cases hda : d ≤ a
      · simp [hda]
      · simp only [decide_eq_true_eq, hda, ↓reduceIte, add_zero, hzero hda]; omega

/-- Monotonicity of `nthCompReach` in the index `k ≥ 1`. -/
theorem nthCompReach_anti {G : SimpleGraph V} {v : V} {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    nthCompReach G v j ≤ nthCompReach G v i := by
  rcases Nat.eq_zero_or_pos (nthCompReach G v j) with h0 | hpos
  · omega
  · rw [nthCompReach_def] at hpos ⊢
    exact (le_getD_iff_le_countP (sortedCompReaches_pairwise_ge G v) hi hpos).mpr
      (hij.trans ((le_getD_iff_le_countP (sortedCompReaches_pairwise_ge G v)
        (hi.trans hij) hpos).mp le_rfl))

/-- Order-statistic characterization of `nthCompReach` for `1 ≤ k` and `1 ≤ d`. -/
theorem le_nthCompReach_iff [Finite V] {G : SimpleGraph V} {v : V} {k d : ℕ} (hk : 1 ≤ k)
    (hd : 1 ≤ d) :
    d ≤ nthCompReach G v k ↔
      ∃ S : Finset (DeletedComponent G v), S.card = k ∧ ∀ C ∈ S, d ≤ C.reach := by
  classical
  let _ : Fintype ↥({v}ᶜ : Set V) := Fintype.ofFinite _
  let _ : Fintype (DeletedComponent G v) := Fintype.ofFinite _
  rw [nthCompReach_def, le_getD_iff_le_countP (sortedCompReaches_pairwise_ge G v) hk hd]
  have hcnt : (sortedCompReaches G v).countP (fun x ↦ decide (d ≤ x)) =
      (Finset.univ.filter fun C : DeletedComponent G v ↦ d ≤ C.reach).card := by
    rw [← Multiset.coe_countP, coe_sortedCompReaches G v, Multiset.countP_map, Finset.card_def,
      Finset.filter_val]
  rw [hcnt]
  exact ⟨fun hle ↦ let ⟨S, hsub, hc⟩ := Finset.exists_subset_card_eq hle
    ⟨S, hc, fun C hC ↦ (Finset.mem_filter.mp (hsub hC)).2⟩,
    fun ⟨S, hcard, hS⟩ ↦ hcard ▸ Finset.card_le_card fun C hC ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ C, hS C hC⟩⟩

/-- Every deleted component `C` on a finite graph satisfies `C.reach ≤ nthCompReach G v 1`. -/
theorem DeletedComponent.reach_le_nthCompReach_one [Finite V] {G : SimpleGraph V} {v : V}
    (C : DeletedComponent G v) : C.reach ≤ nthCompReach G v 1 := by
  rcases Nat.eq_zero_or_pos C.reach with h0 | hpos
  · omega
  · exact (le_nthCompReach_iff le_rfl hpos).mpr ⟨{C}, Finset.card_singleton C, by simp⟩

/-- Two-component characterization of `nthCompReach G v 2` on a finite graph. -/
theorem le_nthCompReach_two_iff [Finite V] {G : SimpleGraph V} {v : V} {d : ℕ} :
    d ≤ nthCompReach G v 2 ↔
      d = 0 ∨ ∃ C₁ C₂ : DeletedComponent G v, C₁ ≠ C₂ ∧ d ≤ C₁.reach ∧ d ≤ C₂.reach := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [le_nthCompReach_iff (by decide : 1 ≤ 2) hd]; classical
    simp only [Nat.pos_iff_ne_zero.mp hd, false_or]
    refine ⟨fun ⟨S, hc, hS⟩ ↦ ?_, fun ⟨C₁, C₂, hne, h1, h2⟩ ↦ ⟨{C₁, C₂}, Finset.card_pair hne, ?_⟩⟩
    · obtain ⟨C₁, C₂, hne, rfl⟩ := Finset.card_eq_two.mp hc
      exact ⟨C₁, C₂, hne, hS C₁ (by simp), hS C₂ (by simp)⟩
    · intro C hC; rcases Finset.mem_insert.mp hC with rfl | hC2
      · exact h1
      · exact (Finset.mem_singleton.mp hC2) ▸ h2

/-- Three-component characterization of `triodSizeVertex T v` on a finite tree `T`. -/
theorem le_triodSizeVertex_iff_exists_three [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {v : V} {d : ℕ} :
    d ≤ triodSizeVertex T v ↔
      d = 0 ∨ ∃ C₁ C₂ C₃ : DeletedComponent T v,
        C₁ ≠ C₂ ∧ C₁ ≠ C₃ ∧ C₂ ≠ C₃ ∧ d ≤ C₁.reach ∧ d ≤ C₂.reach ∧ d ≤ C₃.reach := by
  rw [triodSizeVertex_eq_nthCompReach_three hT v]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [le_nthCompReach_iff (by decide : 1 ≤ 3) hd]; classical
    simp only [Nat.pos_iff_ne_zero.mp hd, false_or]
    refine ⟨fun ⟨S, hc, hS⟩ ↦ ?_, fun ⟨C₁, C₂, C₃, h12, h13, h23, h1, h2, h3⟩ ↦ ?_⟩
    · obtain ⟨C₁, C₂, C₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hc
      exact ⟨C₁, C₂, C₃, h12, h13, h23, hS C₁ (by simp), hS C₂ (by simp), hS C₃ (by simp)⟩
    · refine ⟨{C₁, C₂, C₃}, Finset.card_eq_three.mpr ⟨C₁, C₂, C₃, h12, h13, h23, rfl⟩,
        fun C hC ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl <;> assumption

/-- Direct lower bound on `triodSizeVertex T v` from three distinct deleted components. -/
theorem le_triodSizeVertex_of_ne [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {v : V}
    {C₁ C₂ C₃ : DeletedComponent T v} (h12 : C₁ ≠ C₂) (h13 : C₁ ≠ C₃) (h23 : C₂ ≠ C₃) {d : ℕ}
    (h1 : d ≤ C₁.reach) (h2 : d ≤ C₂.reach) (h3 : d ≤ C₃.reach) : d ≤ triodSizeVertex T v :=
  (le_triodSizeVertex_iff_exists_three hT).mpr (Or.inr ⟨C₁, C₂, C₃, h12, h13, h23, h1, h2, h3⟩)

/-- Every vertex `v` of a finite graph `T` satisfies `triodSizeVertex T v ≤ triodSize T`. -/
theorem triodSizeVertex_le_triodSize [Finite V] (T : SimpleGraph V) (v : V) :
    triodSizeVertex T v ≤ triodSize T :=
  le_csSup (Set.finite_range (triodSizeVertex T)).bddAbove ⟨v, rfl⟩

/-- Direct lower bound on `triodSize T` from three distinct deleted components at `v`. -/
theorem le_triodSize_of_ne [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {v : V}
    {C₁ C₂ C₃ : DeletedComponent T v} (h12 : C₁ ≠ C₂) (h13 : C₁ ≠ C₃) (h23 : C₂ ≠ C₃) {d : ℕ}
    (h1 : d ≤ C₁.reach) (h2 : d ≤ C₂.reach) (h3 : d ≤ C₃.reach) : d ≤ triodSize T :=
  (le_triodSizeVertex_of_ne hT h12 h13 h23 h1 h2 h3).trans (triodSizeVertex_le_triodSize T v)

/-- Every finite nonempty graph attains its `triodSize` at some vertex. -/
theorem exists_triodSizeVertex_eq_triodSize [Finite V] [Nonempty V] (T : SimpleGraph V) :
    ∃ v : V, triodSizeVertex T v = triodSize T :=
  Nat.sSup_mem (Set.range_nonempty _) (Set.finite_range (triodSizeVertex T)).bddAbove

/-- Upper-bound characterization of `triodSize` on a finite nonempty graph. -/
theorem triodSize_le_iff [Finite V] [Nonempty V] {T : SimpleGraph V} {d : ℕ} :
    triodSize T ≤ d ↔ ∀ v : V, triodSizeVertex T v ≤ d :=
  ⟨fun h v ↦ (triodSizeVertex_le_triodSize T v).trans h,
    fun h ↦ csSup_le (Set.range_nonempty _) (by rintro _ ⟨v, rfl⟩; exact h v)⟩

/-- A finite tree has `triodSize T = 0` if and only if it is a path graph. -/
theorem triodSize_eq_zero_iff_isPathGraph [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    triodSize T = 0 ↔ IsPathGraph T := by
  have : Nonempty V := hT.connected.nonempty
  refine ⟨fun h0 ↦ ?_, fun hP ↦ ?_⟩
  · by_contra hnp
    obtain ⟨v, hv3⟩ := exists_three_le_ncard_neighborSet_of_not_isPathGraph hT hnp
    classical
    let _ : Fintype ↥(T.neighborSet v) := Fintype.ofFinite _
    have hcard : 3 ≤ (Finset.univ : Finset ↥(T.neighborSet v)).card := by
      rwa [Finset.card_univ, Set.fintypeCard_eq_ncard]
    obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq hcard
    obtain ⟨x₁, x₂, x₃, h12, h13, h23, -⟩ := Finset.card_eq_three.mp hScard
    let e := treeNeighborEquivDeletedComponent hT v
    have h1 := le_triodSize_of_ne hT (e.injective.ne h12) (e.injective.ne h13) (e.injective.ne h23)
      ((e x₁).one_le_reach hT.connected) ((e x₂).one_le_reach hT.connected)
      ((e x₃).one_le_reach hT.connected)
    omega
  · have hdeg := (isPathGraph_iff_forall_ncard_neighborSet_le_two hT).mp hP
    refine Nat.eq_zero_of_le_zero (triodSize_le_iff.mpr fun v ↦ ?_)
    have hv := hdeg v
    rw [triodSizeVertex_def]; split_ifs
    · omega
    · exact le_rfl

/-- Every finite tree that is not a path graph has `1 ≤ triodSize T`. -/
theorem one_le_triodSize_of_not_isPathGraph [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (hnp : ¬ IsPathGraph T) : 1 ≤ triodSize T :=
  Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hnp ((triodSize_eq_zero_iff_isPathGraph hT).mp h0)

private def isoInduceCompl {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    G.induce ({v}ᶜ : Set V) ≃g H.induce ({e v}ᶜ : Set W) where
  toEquiv :=
    { toFun := fun x ↦ ⟨e x.1, fun h ↦ x.2 (e.injective h)⟩
      invFun := fun y ↦ ⟨e.symm y.1, fun h ↦ y.2 (by simpa using congrArg e h)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  map_rel_iff' := e.map_rel_iff

private def isoDeletedComponentEquiv {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) : DeletedComponent G v ≃ DeletedComponent H (e v) :=
  (isoInduceCompl e v).connectedComponentEquiv

private theorem isoDeletedComponentEquiv_verts {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) (C : DeletedComponent G v) :
    (isoDeletedComponentEquiv e v C).verts = e '' C.verts := by
  induction C using SimpleGraph.ConnectedComponent.ind with | h x =>
  ext y; simp only [DeletedComponent.mem_verts_iff, Set.mem_image]
  constructor
  · rintro ⟨hy, hC⟩
    refine ⟨e.symm y, ⟨fun h ↦ hy (by simpa using congrArg e h), ?_⟩, e.apply_symm_apply y⟩
    apply (isoDeletedComponentEquiv e v).injective
    simpa [isoDeletedComponentEquiv, isoInduceCompl, deletedCompOf] using hC
  · rintro ⟨u, ⟨hu, hC⟩, rfl⟩
    refine ⟨fun h ↦ hu (e.injective h), ?_⟩
    simpa [isoDeletedComponentEquiv, isoInduceCompl, deletedCompOf] using
      congrArg (isoDeletedComponentEquiv e v) hC

private theorem isoDeletedComponentEquiv_reach {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) (C : DeletedComponent G v) :
    (isoDeletedComponentEquiv e v C).reach = C.reach := by
  let C' := isoDeletedComponentEquiv e v C
  have himg : insert (e v) C'.verts = e '' insert v C.verts := by
    rw [Set.image_insert_eq, isoDeletedComponentEquiv_verts]
  let eClosure : C.closure ≃g C'.closure :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨e x.1, himg.symm ▸ Set.mem_image_of_mem e x.2⟩
          invFun := fun y ↦ ⟨e.symm y.1, by
            have hy : y.1 ∈ e '' insert v C.verts := himg ▸ y.2
            obtain ⟨z, hz, hzeq⟩ := hy
            exact (e.symm_apply_eq.mpr hzeq.symm) ▸ hz⟩
          left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
      map_rel_iff' := e.map_rel_iff }
  exact congrArg ENat.toNat (eClosure.eccent_eq ⟨v, Set.mem_insert v C.verts⟩)

/-- Graph isomorphisms preserve `sortedCompReaches`. -/
theorem Iso.sortedCompReaches_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    sortedCompReaches H (e v) = sortedCompReaches G v := by
  let ec := isoDeletedComponentEquiv e v
  by_cases h : Finite (DeletedComponent G v)
  · classical
    let _ : Fintype (DeletedComponent G v) := Fintype.ofFinite _
    have hH : Finite (DeletedComponent H (e v)) := Finite.of_equiv _ ec
    let _ : Fintype (DeletedComponent H (e v)) := Fintype.ofFinite _
    have hmset : (Finset.univ : Finset (DeletedComponent H (e v))).val.map DeletedComponent.reach =
        (Finset.univ : Finset (DeletedComponent G v)).val.map DeletedComponent.reach := by
      have huniv : (Finset.univ : Finset (DeletedComponent H (e v))).val =
          (Finset.univ : Finset (DeletedComponent G v)).val.map ec :=
        congrArg Finset.val (Finset.map_univ_equiv ec).symm
      rw [huniv, Multiset.map_map]; congr 1; ext C; exact isoDeletedComponentEquiv_reach e v C
    have hperm : (sortedCompReaches H (e v)).Perm (sortedCompReaches G v) :=
      Multiset.coe_eq_coe.mp (by rw [coe_sortedCompReaches H (e v), hmset,
        ← coe_sortedCompReaches G v])
    exact hperm.eq_of_pairwise' (sortedCompReaches_pairwise_ge H (e v))
      (sortedCompReaches_pairwise_ge G v)
  · have hH : ¬ Finite (DeletedComponent H (e v)) := fun hfin ↦ h (Finite.of_equiv _ ec.symm)
    rw [sortedCompReaches_of_not_finite H (e v) hH, sortedCompReaches_of_not_finite G v h]

/-- Graph isomorphisms preserve `nthCompReach`. -/
theorem Iso.nthCompReach_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V)
    (k : ℕ) : nthCompReach H (e v) k = nthCompReach G v k := by
  rw [nthCompReach_def, nthCompReach_def, Iso.sortedCompReaches_eq e v]

/-- Graph isomorphisms preserve `triodSizeVertex`. -/
theorem Iso.triodSizeVertex_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    triodSizeVertex H (e v) = triodSizeVertex G v := by
  have himg : e '' G.neighborSet v = H.neighborSet (e v) := by
    ext y; simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
    exact ⟨by rintro ⟨u, hu, rfl⟩; exact e.map_rel_iff.mpr hu,
      fun hy ↦ ⟨e.symm y, e.map_rel_iff.mp (by simpa using hy), e.apply_symm_apply y⟩⟩
  rw [triodSizeVertex_def, triodSizeVertex_def, ← himg,
    Set.ncard_image_of_injective _ e.injective, Iso.nthCompReach_eq e v 3]

/-- Graph isomorphisms preserve `triodSize`. -/
theorem Iso.triodSize_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    triodSize H = triodSize G := by
  rw [triodSize_def, triodSize_def]; congr 1; ext d; simp only [Set.mem_range]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨e.symm w, by rw [← Iso.triodSizeVertex_eq e (e.symm w),
      e.apply_symm_apply, hw]⟩,
    fun ⟨v, hv⟩ ↦ ⟨e v, (Iso.triodSizeVertex_eq e v).trans hv⟩⟩

end TriodSize

end Papers.arxiv_2412_03266
