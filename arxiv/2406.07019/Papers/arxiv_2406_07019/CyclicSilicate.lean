module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Prabhu, T. Jenifer Janany, "Edge Metric
   Dimension of Silicate Networks", arXiv:2406.07019 (v1), https://arxiv.org/abs/2406.07019.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07019.SilicateGeneratorCriterion
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

/-!
# Edge Metric Dimension of Cyclic Silicate Networks

Formalizes cyclic silicate networks `CC_n = edgeTetrahedronNetwork (cycleGraph n)` from
Prabhu--Janany (`arXiv:2406.07019v1`), proving vertex/edge counts, connectedness, tetrahedron
types, exact edge metric dimension for even `n ≥ 4` and repaired odd `n ≥ 5`, explicit basis
witnesses, and the exact `CC_3 = 7` counterexample analysis under standard Lean axioms.

## Main declarations

* `cyclicSilicateGraph`, `cycleEdge`, `edgeSet_cycleGraph_equiv`, `cycleTetrahedron`.
* `card_cycleGraph_edgeSet`, `card_cyclicSilicateGraph_verts`, `card_cyclicSilicateGraph_edgeSet`,
  `cyclicSilicateGraph_connected`.
* `cliqueFree_cycleGraph_three`, `no_isolated_edge_cycleGraph`,
  `isTypeIITetrahedron_cycleTetrahedron`.
* `edgeMetricDim_cyclicSilicateGraph_even`: `(cyclicSilicateGraph n).edgeMetricDim = 3 * n / 2`
  (`Even n`, `4 ≤ n`).
* `edgeMetricDim_cyclicSilicateGraph_odd`:
  `(cyclicSilicateGraph n).edgeMetricDim = 3 * (n + 1) / 2 - 1` (`Odd n`, `5 ≤ n`).
* `edgeMetricDim_cyclicSilicateGraph_three`, `cyclicSilicateGraph_three_counterexample_lemma2`,
  `cyclicSilicateGraph_three_ne_paper_formula`: `edgeMetricDim (CC_3) = 7` and `n = 3`
  counterexample.

## Source correspondence

* `silicate_arxiv.tex` (`arXiv:2406.07019v1`):
  * Section 2 (label `cc`): `cyclicSilicateGraph`, `card_cyclicSilicateGraph_verts`,
    `card_cyclicSilicateGraph_edgeSet`.
  * Section 3 (even `CC_n` theorem, lines 214--224): `edgeMetricDim_cyclicSilicateGraph_even`.
  * Section 3 (odd `CC_n` theorem, lines 225--234, repaired to `5 ≤ n`):
    `edgeMetricDim_cyclicSilicateGraph_odd`. For `n = 3`, `cycleGraph 3 = K_3` is a triangle, so
    every private degree-3 vertex has edge distance `1` to all three base-triangle edges of
    `CC_3`; consequently the 5-vertex cubic set `cyclicBasisSet 3` satisfies all three conditions
    of Lemma 2 (label `ubd`) yet fails to resolve `CC_3`
    (`cyclicSilicateGraph_three_counterexample_lemma2`), and `dim_E(CC_3) = 7 ≠ 5`
    (`edgeMetricDim_cyclicSilicateGraph_three`, `cyclicSilicateGraph_three_ne_paper_formula`). For
    all odd `n ≥ 5`, `cycleGraph n` is triangle-free and `dim_E(CC_n) = 3 * (n + 1) / 2 - 1` holds
    (`edgeMetricDim_cyclicSilicateGraph_odd`). See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2406_07019

open SimpleGraph

public section

/-! ### 1. Cyclic Silicate Networks, Edges, and Basic Invariants -/

section BasicNetwork

/-- The cyclic silicate network `CC_n`, replacing every edge of `cycleGraph n` by `K_4`. -/
def cyclicSilicateGraph (n : ℕ) : SimpleGraph (EdgeTetrahedronVertex (cycleGraph n)) :=
  edgeTetrahedronNetwork (cycleGraph n)

theorem cyclicSilicateGraph_def (n : ℕ) :
    cyclicSilicateGraph n = edgeTetrahedronNetwork (cycleGraph n) := by rfl

@[simp, grind =] theorem cyclicSilicateGraph_adj (n : ℕ)
    (x y : EdgeTetrahedronVertex (cycleGraph n)) :
    (cyclicSilicateGraph n).Adj x y ↔ (edgeTetrahedronNetwork (cycleGraph n)).Adj x y := Iff.rfl

/-- Explicit `DecidableRel` instance for `(cyclicSilicateGraph n).Adj`. -/
instance instDecidableRelCyclicSilicateGraphAdj (n : ℕ) :
    DecidableRel (cyclicSilicateGraph n).Adj :=
  fun x y ↦ decidable_of_iff' _ (cyclicSilicateGraph_adj n x y)

/-- Explicit `LocallyFinite` instance for `cyclicSilicateGraph n`. -/
noncomputable instance instLocallyFiniteCyclicSilicateGraph (n : ℕ) :
    (cyclicSilicateGraph n).LocallyFinite :=
  fun _ ↦ Fintype.ofFinite _

/-- Degree equivalence between `cyclicSilicateGraph n` and `edgeTetrahedronNetwork (cycleGraph n)`.
-/
theorem degree_cyclicSilicateGraph (n : ℕ) (v : EdgeTetrahedronVertex (cycleGraph n)) :
    (cyclicSilicateGraph n).degree v = (edgeTetrahedronNetwork (cycleGraph n)).degree v := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr
    { toFun := fun ⟨w, hw⟩ ↦ ⟨w, (cyclicSilicateGraph_adj n v w).mp hw⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨w, (cyclicSilicateGraph_adj n v w).mpr hw⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Cubic-vertex equivalence between `cyclicSilicateGraph n` and
`edgeTetrahedronNetwork (cycleGraph n)`. -/
theorem isCubicVertex_cyclicSilicateGraph_iff (n : ℕ)
    (v : EdgeTetrahedronVertex (cycleGraph n)) :
    IsCubicVertex (cyclicSilicateGraph n) v ↔
      IsCubicVertex (edgeTetrahedronNetwork (cycleGraph n)) v := by
  rw [isCubicVertex_iff, isCubicVertex_iff, degree_cyclicSilicateGraph]

/-- Cubic-set equality between `cyclicSilicateGraph n` and
`edgeTetrahedronNetwork (cycleGraph n)`. -/
theorem cubicSet_cyclicSilicateGraph (n : ℕ) (S : Set (EdgeTetrahedronVertex (cycleGraph n))) :
    cubicSet (cyclicSilicateGraph n) S = cubicSet (edgeTetrahedronNetwork (cycleGraph n)) S := by
  ext x; rw [mem_cubicSet, mem_cubicSet, isCubicVertex_cyclicSilicateGraph_iff]

/-- Twin-tetrahedron equivalence between `cyclicSilicateGraph n` and
`edgeTetrahedronNetwork (cycleGraph n)`. -/
theorem isTwinTetrahedron_cyclicSilicateGraph_iff (n : ℕ)
    (T₁ T₂ : Finset (EdgeTetrahedronVertex (cycleGraph n)))
    (v₀ : EdgeTetrahedronVertex (cycleGraph n)) :
    IsTwinTetrahedron (cyclicSilicateGraph n) T₁ T₂ v₀ ↔
      IsTwinTetrahedron (edgeTetrahedronNetwork (cycleGraph n)) T₁ T₂ v₀ := by
  rw [isTwinTetrahedron_def, isTwinTetrahedron_def, cyclicSilicateGraph_def]

/-- Type I tetrahedron equivalence between `cyclicSilicateGraph n` and
`edgeTetrahedronNetwork (cycleGraph n)`. -/
theorem isTypeITetrahedron_cyclicSilicateGraph_iff (n : ℕ)
    (T : Finset (EdgeTetrahedronVertex (cycleGraph n))) :
    IsTypeITetrahedron (cyclicSilicateGraph n) T ↔
      IsTypeITetrahedron (edgeTetrahedronNetwork (cycleGraph n)) T := by
  have hcl : IsTetrahedron (cyclicSilicateGraph n) T ↔
      IsTetrahedron (edgeTetrahedronNetwork (cycleGraph n)) T := by
    rw [isTetrahedron_def, isTetrahedron_def, cyclicSilicateGraph_def]
  rw [isTypeITetrahedron_def, isTypeITetrahedron_def, cubicSet_cyclicSilicateGraph, hcl]

/-- Type II tetrahedron equivalence between `cyclicSilicateGraph n` and
`edgeTetrahedronNetwork (cycleGraph n)`. -/
theorem isTypeIITetrahedron_cyclicSilicateGraph_iff (n : ℕ)
    (T : Finset (EdgeTetrahedronVertex (cycleGraph n))) :
    IsTypeIITetrahedron (cyclicSilicateGraph n) T ↔
      IsTypeIITetrahedron (edgeTetrahedronNetwork (cycleGraph n)) T := by
  have hcl : IsTetrahedron (cyclicSilicateGraph n) T ↔
      IsTetrahedron (edgeTetrahedronNetwork (cycleGraph n)) T := by
    rw [isTetrahedron_def, isTetrahedron_def, cyclicSilicateGraph_def]
  rw [isTypeIITetrahedron_def, isTypeIITetrahedron_def, cubicSet_cyclicSilicateGraph, hcl]

/-- The cycle edge `s(i, i + 1)` in `cycleGraph n` for `3 ≤ n`. -/
def cycleEdge (n : ℕ) (hn : 3 ≤ n) (i : Fin n) : (cycleGraph n).edgeSet :=
  have : NeZero n := ⟨by omega⟩
  ⟨s(i, i + 1), TauCeti.cycleGraph_adj_add_one hn i⟩

@[simp, grind =] theorem cycleEdge_coe (n : ℕ) [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (cycleEdge n hn i).1 = s(i, i + 1) := by rfl

/-- Endpoint membership in `cycleEdge n hn i`. -/
theorem mem_cycleEdge_iff (n : ℕ) [NeZero n] (hn : 3 ≤ n) (i v : Fin n) :
    v ∈ (cycleEdge n hn i).1 ↔ v = i ∨ v = i + 1 := by
  rw [cycleEdge_coe, Sym2.mem_iff]

private lemma fin_add_one_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) : i + 1 ≠ i := by
  intro h
  have h1 : (1 : Fin n) = 0 := add_left_cancel (a := i) (by simpa using h)
  have hv := congrArg Fin.val h1
  change 1 % n = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma fin_add_one_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) (u : Fin n) :
    (u + 1).1 = if u.1 + 1 < n then u.1 + 1 else 0 := by
  rw [Fin.val_add]
  have h1 : ((1 : Fin n) : ℕ) = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : u.1 + 1 = n := by omega
    rw [this, Nat.mod_self]

private lemma fin_add_one_add_one_ne_self {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (i + 1) + 1 ≠ i := by
  intro h
  have hi := i.isLt
  have hv := congrArg Fin.val h
  rw [fin_add_one_val (by omega), fin_add_one_val (by omega)] at hv
  split_ifs at hv <;> omega

/-- For `3 ≤ n`, the cycle-edge indexing `cycleEdge n hn` is injective. -/
theorem cycleEdge_injective (n : ℕ) (hn : 3 ≤ n) : Function.Injective (cycleEdge n hn) := by
  have : NeZero n := ⟨by omega⟩
  intro i j h
  have hs : s(i, i + 1) = s(j, j + 1) := by
    simpa only [cycleEdge_coe] using congrArg Subtype.val h
  rcases Sym2.eq_iff.mp hs with ⟨hij, _⟩ | ⟨hi, hj⟩
  · exact hij
  · exact absurd (hi ▸ hj) (fin_add_one_add_one_ne_self hn j)

/-- For `3 ≤ n`, the cycle-edge indexing `cycleEdge n hn` is surjective. -/
theorem cycleEdge_surjective (n : ℕ) (hn : 3 ≤ n) : Function.Surjective (cycleEdge n hn) := by
  have : NeZero n := ⟨by omega⟩
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj he with h | h
    · dsimp at h
      exact ⟨u, Subtype.ext (by dsimp; rw [cycleEdge_coe, h])⟩
    · dsimp at h
      exact ⟨v, Subtype.ext (by dsimp; rw [cycleEdge_coe, h, Sym2.eq_swap])⟩

/-- Equivalence between the edge set of `cycleGraph n` (`3 ≤ n`) and `Fin n`. -/
noncomputable def edgeSet_cycleGraph_equiv {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).edgeSet ≃ Fin n :=
  (Equiv.ofBijective (cycleEdge n hn) ⟨cycleEdge_injective n hn, cycleEdge_surjective n hn⟩).symm

@[simp, grind =] theorem edgeSet_cycleGraph_equiv_symm_apply {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (edgeSet_cycleGraph_equiv hn).symm i = cycleEdge n hn i := by rfl

@[simp, grind =] theorem edgeSet_cycleGraph_equiv_apply_cycleEdge {n : ℕ} (hn : 3 ≤ n)
    (i : Fin n) : edgeSet_cycleGraph_equiv hn (cycleEdge n hn i) = i :=
  (Equiv.ofBijective (cycleEdge n hn)
    ⟨cycleEdge_injective n hn, cycleEdge_surjective n hn⟩).left_inv i

/-- The tetrahedron `K_4` in `CC_n` replacing the `i`-th cycle edge `s(i, i + 1)`. -/
noncomputable def cycleTetrahedron (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    Finset (EdgeTetrahedronVertex (cycleGraph n)) :=
  tetrahedronFinset (cycleGraph n) (cycleEdge n hn i)

theorem cycleTetrahedron_def (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    cycleTetrahedron n hn i = tetrahedronFinset (cycleGraph n) (cycleEdge n hn i) := by rfl

/-- Membership characterization for `cycleTetrahedron n hn i`. -/
theorem mem_cycleTetrahedron {n : ℕ} [NeZero n] (hn : 3 ≤ n) {i : Fin n}
    {x : EdgeTetrahedronVertex (cycleGraph n)} :
    x ∈ cycleTetrahedron n hn i ↔
      (∃ u : Fin n, x = .inl u ∧ (u = i ∨ u = i + 1)) ∨
        (∃ j : Fin 2, x = .inr (cycleEdge n hn i, j)) := by
  rw [cycleTetrahedron_def, mem_tetrahedronFinset]; simp only [mem_cycleEdge_iff]

/-- The cycle graph `cycleGraph n` (`3 ≤ n`) has `n` edges. -/
theorem card_cycleGraph_edgeSet {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card (cycleGraph n).edgeSet = n := by
  rw [Fintype.card_congr (edgeSet_cycleGraph_equiv hn), Fintype.card_fin]

/-- The cyclic silicate network `CC_n` (`3 ≤ n`) has `3 * n` vertices. -/
theorem card_cyclicSilicateGraph_verts (n : ℕ) (hn : 3 ≤ n) :
    Fintype.card (EdgeTetrahedronVertex (cycleGraph n)) = 3 * n := by
  rw [card_edgeTetrahedronVertex, Fintype.card_fin, card_cycleGraph_edgeSet hn]; omega

/-- The cyclic silicate network `CC_n` (`3 ≤ n`) has `6 * n` edges. -/
theorem card_cyclicSilicateGraph_edgeSet {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card (cyclicSilicateGraph n).edgeSet = 6 * n := by
  have eqv : (cyclicSilicateGraph n).edgeSet ≃ (edgeTetrahedronNetwork (cycleGraph n)).edgeSet :=
    { toFun := fun ⟨e, he⟩ ↦ ⟨e, (cyclicSilicateGraph_def n ▸ he)⟩
      invFun := fun ⟨e, he⟩ ↦ ⟨e, (cyclicSilicateGraph_def n ▸ he)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr eqv, card_edgeTetrahedronNetwork_edgeSet, card_cycleGraph_edgeSet hn]

/-- The cyclic silicate network `CC_n` is connected for all `1 ≤ n`. -/
theorem cyclicSilicateGraph_connected (n : ℕ) (hn : 1 ≤ n) :
    (cyclicSilicateGraph n).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [cyclicSilicateGraph_def]
  exact edgeTetrahedronNetwork_connected_of_connected (cycleGraph (m + 1))
    connected_cycleGraph_add_one

end BasicNetwork

/-! ### 2. Triangle-Freeness, Tetrahedron Types, and Twin Classification -/

section Structure

/-- For `4 ≤ n`, the cycle graph `cycleGraph n` is triangle-free. -/
theorem cliqueFree_cycleGraph_three {n : ℕ} (hn : 4 ≤ n) : (cycleGraph n).CliqueFree 3 := by
  have : NeZero n := ⟨by omega⟩
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have hval : ∀ u : Fin n, (u + 1).1 = if u.1 + 1 < n then u.1 + 1 else 0 :=
    fin_add_one_val (by omega)
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj
      (hs.isClique (by simp) (by simp) hab) with h0 | h0 <;>
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj
        (hs.isClique (by simp) (by simp) hac) with h1 | h1 <;>
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj
        (hs.isClique (by simp) (by simp) hbc) with h2 | h2
  all_goals
    simp only [Fin.ext_iff, hval] at hab hac hbc h0 h1 h2
    split_ifs at * <;> omega

private lemma cliqueFree_cycleGraph_four {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).CliqueFree 4 := by
  by_cases hn4 : 4 ≤ n
  · exact (cliqueFree_cycleGraph_three hn4).mono (by decide)
  · have hn3 : n = 3 := by omega
    subst hn3; intro s hs
    have hle : s.card ≤ Fintype.card (Fin 3) := Finset.card_le_univ s
    rw [hs.card_eq, Fintype.card_fin] at hle; omega

/-- Every edge of `cycleGraph n` (`3 ≤ n`) shares an endpoint with another edge. -/
theorem no_isolated_edge_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ∀ e : (cycleGraph n).edgeSet,
      ∃ e' : (cycleGraph n).edgeSet, e' ≠ e ∧ ∃ w : Fin n, w ∈ e.1 ∧ w ∈ e'.1 := by
  have : NeZero n := ⟨by omega⟩
  intro e; obtain ⟨i, rfl⟩ := cycleEdge_surjective n hn e
  exact ⟨cycleEdge n hn (i + 1),
    fun h ↦ fin_add_one_ne_self (by omega) i (cycleEdge_injective n hn h), i + 1,
    (mem_cycleEdge_iff n hn i (i + 1)).mpr (Or.inr rfl),
    (mem_cycleEdge_iff n hn (i + 1) (i + 1)).mpr (Or.inl rfl)⟩

private lemma not_isCubicVertex_inl_cyclic {n : ℕ} (hn : 3 ≤ n) (u : Fin n) :
    ¬ IsCubicVertex (cyclicSilicateGraph n) (.inl u) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [isCubicVertex_cyclicSilicateGraph_iff, isCubicVertex_inl_edgeTetrahedronNetwork_iff,
    cycleGraph_degree_three_le]
  omega

private lemma cubicSet_union {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (A B : Set V) :
    cubicSet G (A ∪ B) = cubicSet G A ∪ cubicSet G B := by
  ext x; simp only [Set.mem_union, mem_cubicSet]; tauto

private lemma cubicSet_cycleTetrahedron {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    cubicSet (cyclicSilicateGraph n) (cycleTetrahedron n hn i : Set _) =
      {.inr (cycleEdge n hn i, 0), .inr (cycleEdge n hn i, 1)} := by
  have : NeZero n := ⟨by omega⟩
  ext x; rw [mem_cubicSet, Finset.mem_coe, mem_cycleTetrahedron]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨u, rfl, _⟩ | ⟨j, rfl⟩, hxc⟩
    · exact absurd hxc (not_isCubicVertex_inl_cyclic hn u)
    · fin_cases j <;> [exact Or.inl rfl; exact Or.inr rfl]
  · rintro (rfl | rfl) <;> exact ⟨Or.inr ⟨_, rfl⟩,
      (isCubicVertex_cyclicSilicateGraph_iff _ _).mpr
        (isCubicVertex_inr_edgeTetrahedronNetwork _ _)⟩

/-- Every tetrahedron `cycleTetrahedron n hn i` in `CC_n` (`3 ≤ n`) is of Type II. -/
theorem isTypeIITetrahedron_cycleTetrahedron {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    IsTypeIITetrahedron (cyclicSilicateGraph n) (cycleTetrahedron n hn i) := by
  rw [isTypeIITetrahedron_def, cubicSet_cycleTetrahedron hn i, Set.ncard_pair (by simp)]
  refine ⟨?_, rfl⟩
  rw [cyclicSilicateGraph_def, cycleTetrahedron_def]
  exact isTetrahedron_tetrahedronFinset (cycleGraph n) (cycleEdge n hn i)

private lemma not_isTypeITetrahedron_cyclicSilicateGraph {n : ℕ} (hn : 3 ≤ n)
    (T : Finset (EdgeTetrahedronVertex (cycleGraph n))) :
    ¬ IsTypeITetrahedron (cyclicSilicateGraph n) T := by
  intro hT; rw [isTypeITetrahedron_cyclicSilicateGraph_iff, isTypeITetrahedron_def] at hT
  obtain ⟨e, rfl⟩ := exists_edge_eq_tetrahedronFinset_of_isTetrahedron
    (cliqueFree_cycleGraph_four hn) hT.1
  obtain ⟨i, rfl⟩ := cycleEdge_surjective n hn e
  have h2 := ((isTypeIITetrahedron_def _ _).mp
    ((isTypeIITetrahedron_cyclicSilicateGraph_iff n _).mp
      (isTypeIITetrahedron_cycleTetrahedron hn i))).2
  rw [cycleTetrahedron_def] at h2; rw [hT.2] at h2; omega

private lemma consecutive_of_adjacent_cycleEdges {n : ℕ} [NeZero n] (hn : 3 ≤ n) {i j : Fin n}
    (hne : i ≠ j) {w : Fin n} (hw1 : w ∈ (cycleEdge n hn i).1)
    (hw2 : w ∈ (cycleEdge n hn j).1) : j = i + 1 ∨ i = j + 1 := by
  rw [mem_cycleEdge_iff] at hw1 hw2
  rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
  · exact absurd h hne
  · exact Or.inr h
  · exact Or.inl h.symm
  · exact absurd (add_right_cancel h) hne

end Structure

/-! ### 3. Universal Lower Bound and Edge Metric Dimension of `CC_n` (`n ≥ 4`) -/

section MainTheorems

/-- Canonical cubic-vertex witness set for `CC_n` (`3 ≤ n`): includes `(e_i, 0)` for all `i`
and `(e_i, 1)` whenever `Odd i.1 ∨ i.1 = n - 1`. -/
def cyclicBasisSet (n : ℕ) (hn : 3 ≤ n) : Finset (EdgeTetrahedronVertex (cycleGraph n)) :=
  (Finset.univ.image fun i : Fin n ↦ (.inr (cycleEdge n hn i, 0) :
      EdgeTetrahedronVertex (cycleGraph n))) ∪
    ((Finset.univ.filter fun i : Fin n ↦ Odd i.1 ∨ i.1 = n - 1).image
      fun i : Fin n ↦ (.inr (cycleEdge n hn i, 1) :
        EdgeTetrahedronVertex (cycleGraph n)))

theorem cyclicBasisSet_def (n : ℕ) (hn : 3 ≤ n) :
    cyclicBasisSet n hn =
      (Finset.univ.image fun i : Fin n ↦ (.inr (cycleEdge n hn i, 0) :
          EdgeTetrahedronVertex (cycleGraph n))) ∪
        ((Finset.univ.filter fun i : Fin n ↦ Odd i.1 ∨ i.1 = n - 1).image
          fun i : Fin n ↦ (.inr (cycleEdge n hn i, 1) :
            EdgeTetrahedronVertex (cycleGraph n))) := by rfl

/-- No base vertex `.inl u` belongs to `cyclicBasisSet n hn`. -/
theorem mem_cyclicBasisSet_inl {n : ℕ} (hn : 3 ≤ n) (u : Fin n) :
    (.inl u : EdgeTetrahedronVertex (cycleGraph n)) ∉ cyclicBasisSet n hn := by
  rw [cyclicBasisSet_def]; simp

/-- Every first private vertex `.inr (cycleEdge n hn i, 0)` belongs to `cyclicBasisSet n hn`. -/
theorem mem_cyclicBasisSet_zero {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (.inr (cycleEdge n hn i, 0) : EdgeTetrahedronVertex (cycleGraph n)) ∈
      cyclicBasisSet n hn := by
  rw [cyclicBasisSet_def, Finset.mem_union]
  left; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- Membership of the second private vertex `.inr (cycleEdge n hn i, 1)` in `cyclicBasisSet n hn`.
-/
theorem mem_cyclicBasisSet_one_iff {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (.inr (cycleEdge n hn i, 1) : EdgeTetrahedronVertex (cycleGraph n)) ∈
        cyclicBasisSet n hn ↔ Odd i.1 ∨ i.1 = n - 1 := by
  rw [cyclicBasisSet_def, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨j, _, hj⟩ | ⟨j, hjf, hj⟩)
    · exact absurd (Prod.mk.inj (Sum.inr.inj hj)).2 (by decide)
    · have hij := cycleEdge_injective n hn (Prod.mk.inj (Sum.inr.inj hj)).1
      subst hij; exact (Finset.mem_filter.mp hjf).2
  · intro hi; right; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩

private lemma card_filter_odd_fin (n : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ Odd i.1).card = n / 2 := by
  have eqv : {i : Fin n // i ∈ Finset.univ.filter fun i : Fin n ↦ Odd i.1} ≃ Fin (n / 2) :=
    { toFun := fun ⟨i, hi⟩ ↦
        ⟨i.1 / 2, by obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hi).2; omega⟩
      invFun := fun k ↦
        ⟨⟨2 * k.1 + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k.1, rfl⟩⟩⟩
      left_inv := fun ⟨i, hi⟩ ↦ by
        ext; obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hi).2; dsimp; omega
      right_inv := fun k ↦ by ext; dsimp; omega }
  rw [← Fintype.card_coe, Fintype.card_congr eqv, Fintype.card_fin]

private lemma card_cyclicBasisSet_eq {n : ℕ} (hn : 3 ≤ n) :
    (cyclicBasisSet n hn).card =
      n + (Finset.univ.filter fun i : Fin n ↦ Odd i.1 ∨ i.1 = n - 1).card := by
  rw [cyclicBasisSet_def]
  have hdisj : Disjoint
      (Finset.univ.image fun i : Fin n ↦ (.inr (cycleEdge n hn i, 0) :
          EdgeTetrahedronVertex (cycleGraph n)))
      ((Finset.univ.filter fun i : Fin n ↦ Odd i.1 ∨ i.1 = n - 1).image
        fun i : Fin n ↦ (.inr (cycleEdge n hn i, 1) :
          EdgeTetrahedronVertex (cycleGraph n))) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_image] at hx1 hx2
    obtain ⟨i, _, rfl⟩ := hx1; obtain ⟨j, _, hj⟩ := hx2
    exact absurd (Prod.mk.inj (Sum.inr.inj hj)).2 (by decide)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _
    (fun _ _ h ↦ cycleEdge_injective n hn (Prod.mk.inj (Sum.inr.inj h)).1),
    Finset.card_image_of_injective _
      (fun _ _ h ↦ cycleEdge_injective n hn (Prod.mk.inj (Sum.inr.inj h)).1),
    Finset.card_univ, Fintype.card_fin]

/-- For even `n ≥ 3`, `cyclicBasisSet n hn` has cardinality `3 * n / 2`. -/
theorem card_cyclicBasisSet_even {n : ℕ} (heven : Even n) (hn : 3 ≤ n) :
    (cyclicBasisSet n hn).card = 3 * n / 2 := by
  rw [card_cyclicBasisSet_eq]
  have hpred : (Finset.univ.filter fun i : Fin n ↦ Odd i.1 ∨ i.1 = n - 1) =
      Finset.univ.filter fun i : Fin n ↦ Odd i.1 := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, or_iff_left_iff_imp]
    intro hi; rw [hi]; rcases heven with ⟨m, rfl⟩; exact ⟨m - 1, by omega⟩
  rw [hpred, card_filter_odd_fin]; rcases heven with ⟨m, rfl⟩; omega

/-- For odd `n ≥ 3`, `cyclicBasisSet n hn` has cardinality `3 * (n + 1) / 2 - 1`. -/
theorem card_cyclicBasisSet_odd {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    (cyclicBasisSet n hn).card = 3 * (n + 1) / 2 - 1 := by
  rw [card_cyclicBasisSet_eq]
  let last : Fin n := ⟨n - 1, by omega⟩
  have hnotOdd : ¬ Odd last.1 := by
    rcases hodd with ⟨m, rfl⟩; intro ⟨k, hk⟩; dsimp [last] at hk; omega
  have hpred : (Finset.univ.filter fun i : Fin n ↦ Odd i.1 ∨ i.1 = n - 1) =
      insert last (Finset.univ.filter fun i : Fin n ↦ Odd i.1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, last]; tauto
  rw [hpred, Finset.card_insert_of_notMem (by simp [hnotOdd]), card_filter_odd_fin]
  rcases hodd with ⟨m, rfl⟩; omega

private lemma cyclicBasisSet_satisfies_cubic_conditions {n : ℕ} (hn : 3 ≤ n) :
    (∀ T₁ T₂ v₀, IsTwinTetrahedron (edgeTetrahedronNetwork (cycleGraph n)) T₁ T₂ v₀ →
      (cubicSet (edgeTetrahedronNetwork (cycleGraph n)) ((T₁ : Set _) ∪ T₂) \
        (cyclicBasisSet n hn : Set _)).ncard ≤ 1) ∧
    (∀ T, IsTypeITetrahedron (edgeTetrahedronNetwork (cycleGraph n)) T →
      2 ≤ ((cyclicBasisSet n hn : Set _) ∩
        cubicSet (edgeTetrahedronNetwork (cycleGraph n)) (T : Set _)).ncard) ∧
    (∀ T, IsTypeIITetrahedron (edgeTetrahedronNetwork (cycleGraph n)) T →
      1 ≤ ((cyclicBasisSet n hn : Set _) ∩
        cubicSet (edgeTetrahedronNetwork (cycleGraph n)) (T : Set _)).ncard) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro T₁ T₂ v₀ hTwin
    obtain ⟨e₁, e₂, w, hne, _, hw1, hw2, rfl, rfl⟩ :=
      exists_adjacent_edges_of_isTwinTetrahedron (cliqueFree_cycleGraph_four hn) hTwin
    obtain ⟨i, rfl⟩ := cycleEdge_surjective n hn e₁
    obtain ⟨j, rfl⟩ := cycleEdge_surjective n hn e₂
    have hconsec := consecutive_of_adjacent_cycleEdges hn
      (fun h ↦ hne (congrArg (cycleEdge n hn) h)) hw1 hw2
    have hcond : (Odd i.1 ∨ i.1 = n - 1) ∨ (Odd j.1 ∨ j.1 = n - 1) := by
      have step : ∀ k : Fin n,
          (Odd k.1 ∨ k.1 = n - 1) ∨ (Odd (k + 1).1 ∨ (k + 1).1 = n - 1) := fun k ↦ by
        by_cases hk : k.1 = n - 1
        · exact Or.inl (Or.inr hk)
        · have hk1 : (k + 1).1 = k.1 + 1 := by
            rw [fin_add_one_val (by omega)]; split_ifs with h <;> omega
          rcases Nat.even_or_odd k.1 with ⟨r, hr⟩ | hkodd
          · exact Or.inr (Or.inl ⟨r, by omega⟩)
          · exact Or.inl (Or.inl hkodd)
      rcases hconsec with rfl | rfl <;> [exact step i; exact (step j).symm]
    have hdiff_sub :
        cubicSet (edgeTetrahedronNetwork (cycleGraph n))
          ((tetrahedronFinset (cycleGraph n) (cycleEdge n hn i) : Set _) ∪
            tetrahedronFinset (cycleGraph n) (cycleEdge n hn j)) \
            (cyclicBasisSet n hn : Set _) ⊆
          ({if Odd i.1 ∨ i.1 = n - 1 then
              .inr (cycleEdge n hn j, 1) else .inr (cycleEdge n hn i, 1)} :
            Set (EdgeTetrahedronVertex (cycleGraph n))) := by
      intro x hx
      rw [Set.mem_sdiff, ← cubicSet_cyclicSilicateGraph, cubicSet_union, ← cycleTetrahedron_def,
        ← cycleTetrahedron_def, cubicSet_cycleTetrahedron hn i, cubicSet_cycleTetrahedron hn j,
        Finset.mem_coe] at hx
      rcases hx with ⟨(hx1 | hx2), hxS⟩
      · rcases hx1 with rfl | rfl
        · exact absurd (mem_cyclicBasisSet_zero hn i) hxS
        · have hi_not : ¬ (Odd i.1 ∨ i.1 = n - 1) := fun h ↦
            hxS ((mem_cyclicBasisSet_one_iff hn i).mpr h)
          simp [hi_not]
      · rcases hx2 with rfl | rfl
        · exact absurd (mem_cyclicBasisSet_zero hn j) hxS
        · have hj_not : ¬ (Odd j.1 ∨ j.1 = n - 1) := fun h ↦
            hxS ((mem_cyclicBasisSet_one_iff hn j).mpr h)
          simp [hcond.resolve_right hj_not]
    exact (Set.ncard_le_ncard hdiff_sub (Set.finite_singleton _)).trans (by simp)
  · intro T hT
    exact absurd ((isTypeITetrahedron_cyclicSilicateGraph_iff n T).mpr hT)
      (not_isTypeITetrahedron_cyclicSilicateGraph hn T)
  · intro T hT; rw [isTypeIITetrahedron_def] at hT
    obtain ⟨e, rfl⟩ := exists_edge_eq_tetrahedronFinset_of_isTetrahedron
      (cliqueFree_cycleGraph_four hn) hT.1
    obtain ⟨i, rfl⟩ := cycleEdge_surjective n hn e
    exact (Set.ncard_pos ((cyclicBasisSet n hn).finite_toSet.inter_of_left _)).mpr
      ⟨.inr (cycleEdge n hn i, 0), mem_cyclicBasisSet_zero hn i, (mem_cubicSet _).mpr
        ⟨Finset.mem_coe.mpr ((mem_tetrahedronFinset _).mpr (Or.inr ⟨0, rfl⟩)),
          isCubicVertex_inr_edgeTetrahedronNetwork _ _⟩⟩

/-- For `4 ≤ n`, `cyclicBasisSet n` is an edge metric generator of `cyclicSilicateGraph n`. -/
theorem isEdgeMetricGenerator_cyclicBasisSet {n : ℕ} (hn : 4 ≤ n) :
    (cyclicSilicateGraph n).IsEdgeMetricGenerator (cyclicBasisSet n (by omega) : Set _) := by
  have hc := cyclicBasisSet_satisfies_cubic_conditions (by omega : 3 ≤ n)
  rw [cyclicSilicateGraph_def]
  exact isEdgeMetricGenerator_of_cubic_conditions (cliqueFree_cycleGraph_three hn)
    (no_isolated_edge_cycleGraph (by omega)) hc.1 hc.2.1 hc.2.2

private def cycleCubicPair (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    Finset (EdgeTetrahedronVertex (cycleGraph n)) :=
  {.inr (cycleEdge n hn i, 0), .inr (cycleEdge n hn i, 1)}

private lemma pairwiseDisjoint_cycleCubicPair {n : ℕ} (hn : 3 ≤ n) :
    (Set.univ : Set (Fin n)).PairwiseDisjoint (cycleCubicPair n hn) := by
  intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro x hx1 hx2
  simp only [cycleCubicPair, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
  rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
  · exact hij (cycleEdge_injective n hn (Prod.mk.inj (Sum.inr.inj h)).1)
  · exact absurd (Prod.mk.inj (Sum.inr.inj h)).2 (by decide)
  · exact absurd (Prod.mk.inj (Sum.inr.inj h)).2 (by decide)
  · exact hij (cycleEdge_injective n hn (Prod.mk.inj (Sum.inr.inj h)).1)

private lemma three_le_card_inter_consecutive_cubic {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {S : Finset (EdgeTetrahedronVertex (cycleGraph n))}
    (hS : (cyclicSilicateGraph n).IsEdgeMetricGenerator (S : Set _)) (i : Fin n) :
    3 ≤ (S ∩ cycleCubicPair n hn i).card + (S ∩ cycleCubicPair n hn (i + 1)).card := by
  classical
  have hne : cycleEdge n hn i ≠ cycleEdge n hn (i + 1) :=
    fun h ↦ fin_add_one_ne_self (by omega) i (cycleEdge_injective n hn h).symm
  have hTwin := isTwinTetrahedron_of_adjacent_edges (cycleGraph n) hne
    ((mem_cycleEdge_iff n hn i (i + 1)).mpr (Or.inr rfl))
    ((mem_cycleEdge_iff n hn (i + 1) (i + 1)).mpr (Or.inl rfl))
  have hS' : (edgeTetrahedronNetwork (cycleGraph n)).IsEdgeMetricGenerator (S : Set _) := by
    rwa [← cyclicSilicateGraph_def]
  let C : Finset (EdgeTetrahedronVertex (cycleGraph n)) :=
    cycleCubicPair n hn i ∪ cycleCubicPair n hn (i + 1)
  have hC_eq : (C : Set (EdgeTetrahedronVertex (cycleGraph n))) =
      cubicSet (edgeTetrahedronNetwork (cycleGraph n))
        ((tetrahedronFinset (cycleGraph n) (cycleEdge n hn i) : Set _) ∪
          tetrahedronFinset (cycleGraph n) (cycleEdge n hn (i + 1))) := by
    rw [← cubicSet_cyclicSilicateGraph, cubicSet_union, ← cycleTetrahedron_def,
      ← cycleTetrahedron_def, cubicSet_cycleTetrahedron hn i,
      cubicSet_cycleTetrahedron hn (i + 1)]
    ext x; simp only [C, cycleCubicPair, Finset.coe_union, Finset.coe_insert,
      Finset.coe_singleton, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hdisj : Disjoint (cycleCubicPair n hn i) (cycleCubicPair n hn (i + 1)) :=
    pairwiseDisjoint_cycleCubicPair hn (Set.mem_univ _) (Set.mem_univ _)
      (fin_add_one_ne_self (by omega) i).symm
  have hcardC : C.card = 4 := by
    dsimp only [C, cycleCubicPair] at hdisj ⊢
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair (by simp),
      Finset.card_pair (by simp)]
  have hsdiff : (C \ S).card ≤ 1 := by
    rw [← Set.ncard_coe_finset (C \ S), Finset.coe_sdiff, hC_eq]
    exact ncard_cubicSet_sdiff_le_one_of_isTwinTetrahedron hTwin hS'
  have hcard_inter : 3 ≤ (S ∩ C).card := by
    have h1 := Finset.card_sdiff_add_card_inter C S
    rw [hcardC, Finset.inter_comm] at h1; omega
  have hinter_eq : S ∩ C = (S ∩ cycleCubicPair n hn i) ∪ (S ∩ cycleCubicPair n hn (i + 1)) := by
    ext x; simp only [C, Finset.mem_inter, Finset.mem_union]; tauto
  rw [hinter_eq, Finset.card_union_of_disjoint
    (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)] at hcard_inter
  exact hcard_inter

private lemma three_mul_le_two_mul_card_of_isEdgeMetricGenerator {n : ℕ} (hn : 3 ≤ n)
    {S : Finset (EdgeTetrahedronVertex (cycleGraph n))}
    (hS : (cyclicSilicateGraph n).IsEdgeMetricGenerator (S : Set _)) :
    3 * n ≤ 2 * S.card := by
  have : NeZero n := ⟨by omega⟩
  have hsum : ∑ _ : Fin n, 3 ≤
      ∑ i : Fin n, ((S ∩ cycleCubicPair n hn i).card +
        (S ∩ cycleCubicPair n hn (i + 1)).card) :=
    Finset.sum_le_sum fun i _ ↦ three_le_card_inter_consecutive_cubic hn hS i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm,
    Finset.sum_add_distrib] at hsum
  have hshift : ∑ i : Fin n, (S ∩ cycleCubicPair n hn (i + 1)).card =
      ∑ i : Fin n, (S ∩ cycleCubicPair n hn i).card :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin n)) _ _ (fun _ ↦ rfl)
  have hle_S : ∑ i : Fin n, (S ∩ cycleCubicPair n hn i).card ≤ S.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦
      (pairwiseDisjoint_cycleCubicPair hn (Set.mem_univ _) (Set.mem_univ _) hij).mono
        Finset.inter_subset_right Finset.inter_subset_right)]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left)
  omega

/-- Edge metric dimension of `CC_n` for even `n ≥ 4`. -/
theorem edgeMetricDim_cyclicSilicateGraph_even {n : ℕ} (heven : Even n) (hn : 4 ≤ n) :
    (cyclicSilicateGraph n).edgeMetricDim = 3 * n / 2 := by
  apply le_antisymm
  · exact (edgeMetricDim_le_of_isEdgeMetricGenerator
      (isEdgeMetricGenerator_cyclicBasisSet hn)).trans_eq
      (card_cyclicBasisSet_even heven (by omega))
  · obtain ⟨S, hcard, hS⟩ := (cyclicSilicateGraph n).exists_finset_card_eq_edgeMetricDim
    have hmul := three_mul_le_two_mul_card_of_isEdgeMetricGenerator (by omega) hS
    rcases heven with ⟨m, rfl⟩; omega

/-- Edge metric dimension of `CC_n` for odd `n ≥ 5` (repaired from `n ≥ 3`). -/
theorem edgeMetricDim_cyclicSilicateGraph_odd {n : ℕ} (hodd : Odd n) (hn : 5 ≤ n) :
    (cyclicSilicateGraph n).edgeMetricDim = 3 * (n + 1) / 2 - 1 := by
  apply le_antisymm
  · exact (edgeMetricDim_le_of_isEdgeMetricGenerator
      (isEdgeMetricGenerator_cyclicBasisSet (by omega))).trans_eq
      (card_cyclicBasisSet_odd hodd (by omega))
  · obtain ⟨S, hcard, hS⟩ := (cyclicSilicateGraph n).exists_finset_card_eq_edgeMetricDim
    have hmul := three_mul_le_two_mul_card_of_isEdgeMetricGenerator (by omega) hS
    rcases hodd with ⟨m, rfl⟩; omega

end MainTheorems

/-! ### 4. Exact Analysis and Counterexamples for `CC_3` -/

section CyclicThree

private lemma edist_cyclicSilicateGraph_three
    (x y : EdgeTetrahedronVertex (cycleGraph 3)) :
    (cyclicSilicateGraph 3).edist x y =
      if x = y then 0 else if (cyclicSilicateGraph 3).Adj x y then 1 else 2 := by
  by_cases hxy : x = y
  · simp [hxy]
  · by_cases hadj : (cyclicSilicateGraph 3).Adj x y
    · simp only [hxy, hadj, ↓reduceIte]
      exact edist_eq_one_iff_adj.mpr hadj
    · simp only [hxy, hadj, ↓reduceIte]
      refine le_antisymm ?_ ?_
      · have hex : ∃ z, (cyclicSilicateGraph 3).Adj x z ∧ (cyclicSilicateGraph 3).Adj z y := by
          rcases x with u | ⟨e₁, i⟩ <;> rcases y with v | ⟨e₂, j⟩
          · exact absurd ((cyclicSilicateGraph_adj 3 _ _).mpr
              ((edgeTetrahedronNetwork_adj_inl_inl _ _ _).mpr
                (cycleGraph_three_eq_top.symm ▸ fun h ↦ hxy (congrArg Sum.inl h)))) hadj
          · obtain ⟨a, rfl⟩ := cycleEdge_surjective 3 (by decide) e₂
            have hua : u ≠ a := fun h ↦ hadj ((cyclicSilicateGraph_adj 3 _ _).mpr
              (by rw [h, edgeTetrahedronNetwork_adj_inl_inr, mem_cycleEdge_iff]; exact Or.inl rfl))
            have h3 : (cycleGraph 3).Adj u a := by rw [cycleGraph_three_eq_top]; exact hua
            exact ⟨.inl a,
              (cyclicSilicateGraph_adj 3 _ _).mpr
                ((edgeTetrahedronNetwork_adj_inl_inl _ _ _).mpr h3),
              (cyclicSilicateGraph_adj 3 _ _).mpr ((edgeTetrahedronNetwork_adj_inl_inr _ _ _).mpr
                ((mem_cycleEdge_iff 3 (by decide) a a).mpr (Or.inl rfl)))⟩
          · obtain ⟨a, rfl⟩ := cycleEdge_surjective 3 (by decide) e₁
            have hav : a ≠ v := fun h ↦ hadj ((cyclicSilicateGraph_adj 3 _ _).mpr
              (by rw [← h, edgeTetrahedronNetwork_adj_inr_inl, mem_cycleEdge_iff]
                  exact Or.inl rfl))
            have h3 : (cycleGraph 3).Adj a v := by rw [cycleGraph_three_eq_top]; exact hav
            exact ⟨.inl a, (cyclicSilicateGraph_adj 3 _ _).mpr
              ((edgeTetrahedronNetwork_adj_inr_inl _ _ _).mpr
                ((mem_cycleEdge_iff 3 (by decide) a a).mpr (Or.inl rfl))),
              (cyclicSilicateGraph_adj 3 _ _).mpr
                ((edgeTetrahedronNetwork_adj_inl_inl _ _ _).mpr h3)⟩
          · obtain ⟨a, rfl⟩ := cycleEdge_surjective 3 (by decide) e₁
            obtain ⟨b, rfl⟩ := cycleEdge_surjective 3 (by decide) e₂
            have hab : a ≠ b := fun h ↦ by
              subst h; exact hadj ((cyclicSilicateGraph_adj 3 _ _).mpr
                ((edgeTetrahedronNetwork_adj_inr_inr _ _ _).mpr
                  ⟨rfl, fun h' ↦ hxy (congrArg (fun k ↦ Sum.inr (cycleEdge 3 _ _, k)) h')⟩))
            have hshare : ∃ w : Fin 3, w ∈ (cycleEdge 3 (by decide) a).1 ∧
                w ∈ (cycleEdge 3 (by decide) b).1 := by
              simp only [mem_cycleEdge_iff]
              fin_cases a <;> fin_cases b <;> first
                | exact absurd rfl hab | exact ⟨0, by decide⟩
                | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
            obtain ⟨w, hw1, hw2⟩ := hshare
            exact ⟨.inl w, (cyclicSilicateGraph_adj 3 _ _).mpr
              ((edgeTetrahedronNetwork_adj_inr_inl _ _ _).mpr hw1),
              (cyclicSilicateGraph_adj 3 _ _).mpr
                ((edgeTetrahedronNetwork_adj_inl_inr _ _ _).mpr hw2)⟩
        obtain ⟨z, hxz, hzy⟩ := hex
        exact (edist_le (hxz.toWalk.append hzy.toWalk)).trans_eq (by simp)
      · by_contra hlt
        have hle1 : (cyclicSilicateGraph 3).edist x y ≤ 1 := by
          cases h : (cyclicSilicateGraph 3).edist x y with
          | top => simp [h] at hlt
          | coe d =>
            rw [h] at hlt; have hnd : ¬ 2 ≤ d := fun h2 ↦ hlt (Nat.cast_le.mpr h2)
            exact Nat.cast_le.mpr (by omega)
        rcases edist_le_one_iff_adj_or_eq.mp hle1 with h | h <;> contradiction

private lemma edgeEDist_inr_baseEdge_three (e : (cycleGraph 3).edgeSet) (j : Fin 2)
    {u v : Fin 3} (huv : u ≠ v) :
    (cyclicSilicateGraph 3).edgeEDist (.inr (e, j)) s(.inl u, .inl v) = 1 := by
  obtain ⟨a, rfl⟩ := cycleEdge_surjective 3 (by decide) e
  have hor : u ∈ (cycleEdge 3 (by decide) a).1 ∨ v ∈ (cycleEdge 3 (by decide) a).1 := by
    rw [mem_cycleEdge_iff, mem_cycleEdge_iff]
    fin_cases a <;> fin_cases u <;> fin_cases v <;> first
      | exact absurd rfl huv | exact Or.inl (by decide) | exact Or.inr (by decide)
  rw [edgeEDist_mk, edist_cyclicSilicateGraph_three, edist_cyclicSilicateGraph_three]
  simp only [reduceCtorEq, ↓reduceIte, cyclicSilicateGraph_adj, edgeTetrahedronNetwork_adj_inr_inl]
  rcases hor with hu | hv
  · simp only [hu, ↓reduceIte]; split_ifs <;> decide
  · simp only [hv, ↓reduceIte]; split_ifs <;> decide

/-- Explicit 7-vertex edge metric basis of `CC_3`. -/
def cyclicThreeBasis : Finset (EdgeTetrahedronVertex (cycleGraph 3)) :=
  {.inl 0, .inl 1, .inr (cycleEdge 3 (by decide) 0, 0), .inr (cycleEdge 3 (by decide) 0, 1),
    .inr (cycleEdge 3 (by decide) 1, 0), .inr (cycleEdge 3 (by decide) 1, 1),
    .inr (cycleEdge 3 (by decide) 2, 0)}

theorem cyclicThreeBasis_def :
    cyclicThreeBasis =
      ({.inl 0, .inl 1, .inr (cycleEdge 3 (by decide) 0, 0),
        .inr (cycleEdge 3 (by decide) 0, 1), .inr (cycleEdge 3 (by decide) 1, 0),
        .inr (cycleEdge 3 (by decide) 1, 1), .inr (cycleEdge 3 (by decide) 2, 0)} :
        Finset (EdgeTetrahedronVertex (cycleGraph 3))) := by rfl

/-- `cyclicThreeBasis` has cardinality `7`. -/
theorem card_cyclicThreeBasis : cyclicThreeBasis.card = 7 := by
  have hinj := cycleEdge_injective 3 (by decide)
  have h01 := hinj.ne (by decide : (0 : Fin 3) ≠ 1)
  have h02 := hinj.ne (by decide : (0 : Fin 3) ≠ 2)
  have h12 := hinj.ne (by decide : (1 : Fin 3) ≠ 2)
  rw [cyclicThreeBasis_def, Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp [h01, h02]),
    Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_insert_of_notMem (by simp [h12]),
    Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]

private lemma cyclicThreeBasis_compl (x : EdgeTetrahedronVertex (cycleGraph 3)) :
    x ∈ cyclicThreeBasis ∨ x = .inl 2 ∨ x = .inr (cycleEdge 3 (by decide) 2, 1) := by
  rw [cyclicThreeBasis_def]
  rcases x with w | ⟨e, j⟩
  · fin_cases w <;> simp
  · obtain ⟨a, rfl⟩ := cycleEdge_surjective 3 (by decide) e
    fin_cases a <;> fin_cases j <;> simp

private lemma exists_mem_notMem_of_edge_ne {V : Type*} {G : SimpleGraph V}
    {f₁ f₂ : G.edgeSet} (h : f₁ ≠ f₂) : ∃ z ∈ f₁.1, z ∉ f₂.1 := by
  classical
  by_contra hsub; push Not at hsub
  have hc1 := Sym2.card_toFinset_of_not_isDiag f₁.1 (G.not_isDiag_of_mem_edgeSet f₁.2)
  have hc2 := Sym2.card_toFinset_of_not_isDiag f₂.1 (G.not_isDiag_of_mem_edgeSet f₂.2)
  have heq := Finset.eq_of_subset_of_card_le (fun x hx ↦
    Sym2.mem_toFinset.mpr (hsub x (Sym2.mem_toFinset.mp hx))) (by omega)
  exact h (Subtype.ext (Sym2.ext fun x ↦ by
    rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, heq]))

private lemma edgeEDist_three_inl0_ne :
    (cyclicSilicateGraph 3).edgeEDist (.inr (cycleEdge 3 (by decide) 1, 0))
        s(.inl 0, .inl 2) ≠
      (cyclicSilicateGraph 3).edgeEDist (.inr (cycleEdge 3 (by decide) 1, 0))
        s(.inl 0, .inr (cycleEdge 3 (by decide) 2, 1)) := by
  rw [edgeEDist_mk, edgeEDist_mk, edist_cyclicSilicateGraph_three,
    edist_cyclicSilicateGraph_three, edist_cyclicSilicateGraph_three]
  have hc1 : ¬ (cyclicSilicateGraph 3).Adj (.inr (cycleEdge 3 (by decide) 1, 0)) (.inl 0) := by
    rw [cyclicSilicateGraph_adj, edgeTetrahedronNetwork_adj_inr_inl, mem_cycleEdge_iff]; decide
  have hc2 : (cyclicSilicateGraph 3).Adj (.inr (cycleEdge 3 (by decide) 1, 0)) (.inl 2) := by
    rw [cyclicSilicateGraph_adj, edgeTetrahedronNetwork_adj_inr_inl, mem_cycleEdge_iff]; decide
  have hc3 : ¬ (cyclicSilicateGraph 3).Adj (.inr (cycleEdge 3 (by decide) 1, 0))
      (.inr (cycleEdge 3 (by decide) 2, 1)) := by
    rw [cyclicSilicateGraph_adj, edgeTetrahedronNetwork_adj_inr_inr]
    exact fun h ↦ (cycleEdge_injective 3 (by decide)).ne (by decide) h.1
  have hne : (.inr (cycleEdge 3 (by decide) 1, 0) : EdgeTetrahedronVertex (cycleGraph 3)) ≠
      .inr (cycleEdge 3 (by decide) 2, 1) :=
    fun h ↦ (cycleEdge_injective 3 (by decide)).ne (by decide) (Prod.mk.inj (Sum.inr.inj h)).1
  simp only [reduceCtorEq, hc1, hc2, hc3, hne, ↓reduceIte]; decide

private lemma edgeEDist_three_inr20_ne :
    (cyclicSilicateGraph 3).edgeEDist (.inl 1)
        s(.inr (cycleEdge 3 (by decide) 2, 0), .inl 2) ≠
      (cyclicSilicateGraph 3).edgeEDist (.inl 1)
        s(.inr (cycleEdge 3 (by decide) 2, 0), .inr (cycleEdge 3 (by decide) 2, 1)) := by
  rw [edgeEDist_mk, edgeEDist_mk, edist_cyclicSilicateGraph_three,
    edist_cyclicSilicateGraph_three, edist_cyclicSilicateGraph_three]
  have hc1 : ¬ (cyclicSilicateGraph 3).Adj (.inl 1) (.inr (cycleEdge 3 (by decide) 2, 0)) := by
    rw [cyclicSilicateGraph_adj, edgeTetrahedronNetwork_adj_inl_inr, mem_cycleEdge_iff]; decide
  have hc2 : (cyclicSilicateGraph 3).Adj (.inl 1) (.inl 2) := by
    rw [cyclicSilicateGraph_adj, edgeTetrahedronNetwork_adj_inl_inl, cycleGraph_three_eq_top]
    decide
  have hc3 : ¬ (cyclicSilicateGraph 3).Adj (.inl 1) (.inr (cycleEdge 3 (by decide) 2, 1)) := by
    rw [cyclicSilicateGraph_adj, edgeTetrahedronNetwork_adj_inl_inr, mem_cycleEdge_iff]; decide
  simp only [reduceCtorEq, Sum.inl.injEq, hc1, hc2, hc3, ↓reduceIte]; decide

private lemma isEdgeMetricGenerator_cyclicThreeBasis :
    (cyclicSilicateGraph 3).IsEdgeMetricGenerator (cyclicThreeBasis : Set _) := by
  let u₁ : EdgeTetrahedronVertex (cycleGraph 3) := .inl 2
  let u₂ : EdgeTetrahedronVertex (cycleGraph 3) := .inr (cycleEdge 3 (by decide) 2, 1)
  intro f₁ f₂ hfne; by_contra hnone; push Not at hnone
  have hmem : ∀ v ∈ cyclicThreeBasis, (v ∈ f₁.1 ↔ v ∈ f₂.1) := fun v hv ↦ by
    rw [← (cyclicSilicateGraph 3).edgeEDist_eq_zero_iff (v := v) (e := f₁.1),
      ← (cyclicSilicateGraph 3).edgeEDist_eq_zero_iff (v := v) (e := f₂.1), hnone v hv]
  obtain ⟨z₁, hz₁_f1, hz₁_nf2⟩ := exists_mem_notMem_of_edge_ne hfne
  obtain ⟨z₂, hz₂_f2, hz₂_nf1⟩ := exists_mem_notMem_of_edge_ne hfne.symm
  have hz₁_u : z₁ = u₁ ∨ z₁ = u₂ := (cyclicThreeBasis_compl z₁).resolve_left
    fun h ↦ hz₁_nf2 ((hmem z₁ h).mp hz₁_f1)
  have hz₂_u : z₂ = u₁ ∨ z₂ = u₂ := (cyclicThreeBasis_compl z₂).resolve_left
    fun h ↦ hz₂_nf1 ((hmem z₂ h).mpr hz₂_f2)
  have hz₁₂ : z₁ ≠ z₂ := fun h ↦ hz₁_nf2 (h ▸ hz₂_f2)
  let w₁ := Sym2.Mem.other hz₁_f1
  have hw₁_eq : s(z₁, w₁) = f₁.1 := Sym2.other_spec hz₁_f1
  have hw₁_ne : w₁ ≠ z₁ := (by have h := f₁.2; rw [← hw₁_eq] at h; exact h.ne.symm)
  have hw₁_in_S : w₁ ∈ cyclicThreeBasis := by
    by_contra hw₁_notS
    rcases (cyclicThreeBasis_compl w₁).resolve_left hw₁_notS with hw1 | hw1
    · rcases hz₁_u with h1 | h1
      · exact hw₁_ne (hw1.trans h1.symm)
      · have h2 := hz₂_u.resolve_right (fun h' ↦ hz₁₂ (h1.trans h'.symm))
        exact hz₂_nf1 (hw₁_eq ▸ by rw [hw1, h2]; exact Sym2.mem_mk_right _ _)
    · rcases hz₁_u with h1 | h1
      · have h2 := hz₂_u.resolve_left (fun h' ↦ hz₁₂ (h1.trans h'.symm))
        exact hz₂_nf1 (hw₁_eq ▸ by rw [hw1, h2]; exact Sym2.mem_mk_right _ _)
      · exact hw₁_ne (hw1.trans h1.symm)
  have hw₁_mem_f1 : w₁ ∈ f₁.1 := by rw [← hw₁_eq]; exact Sym2.mem_mk_right z₁ w₁
  have hw₁_f2 : w₁ ∈ f₂.1 := (hmem w₁ hw₁_in_S).mp hw₁_mem_f1
  have hw₁_ne_z₂ : w₁ ≠ z₂ := fun h ↦ hz₂_nf1 (h ▸ hw₁_mem_f1)
  have hf2_eq : s(w₁, z₂) = f₂.1 :=
    ((Sym2.mem_and_mem_iff hw₁_ne_z₂).mp ⟨hw₁_f2, hz₂_f2⟩).symm
  have hadj1 : (cyclicSilicateGraph 3).Adj w₁ z₁ := by
    have h := f₁.2; rw [← hw₁_eq] at h; exact h.symm
  have hadj2 : (cyclicSilicateGraph 3).Adj w₁ z₂ := by
    have h := f₂.2; rw [← hf2_eq] at h; exact h
  have hadj_u2 : (cyclicSilicateGraph 3).Adj w₁ u₂ := by
    rcases hz₁_u with h1 | h1
    · exact (hz₂_u.resolve_left (fun h ↦ hz₁₂ (h1.trans h.symm))) ▸ hadj2
    · exact h1 ▸ hadj1
  have hw₁_cases : w₁ = .inl 0 ∨ w₁ = .inr (cycleEdge 3 (by decide) 2, 0) := by
    rw [cyclicThreeBasis_def] at hw₁_in_S
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁_in_S
    rcases hw₁_in_S with hw1 | hw1 | hw1 | hw1 | hw1 | hw1 | hw1
    · exact Or.inl hw1
    · exfalso; rw [hw1, cyclicSilicateGraph_adj, edgeTetrahedronNetwork_adj_inl_inr,
        mem_cycleEdge_iff] at hadj_u2; revert hadj_u2; decide
    · exfalso; rw [hw1, cyclicSilicateGraph_adj, edgeTetrahedronNetwork_adj_inr_inr] at hadj_u2
      exact (cycleEdge_injective 3 (by decide)).ne (by decide) hadj_u2.1
    · exfalso; rw [hw1, cyclicSilicateGraph_adj, edgeTetrahedronNetwork_adj_inr_inr] at hadj_u2
      exact (cycleEdge_injective 3 (by decide)).ne (by decide) hadj_u2.1
    · exfalso; rw [hw1, cyclicSilicateGraph_adj, edgeTetrahedronNetwork_adj_inr_inr] at hadj_u2
      exact (cycleEdge_injective 3 (by decide)).ne (by decide) hadj_u2.1
    · exfalso; rw [hw1, cyclicSilicateGraph_adj, edgeTetrahedronNetwork_adj_inr_inr] at hadj_u2
      exact (cycleEdge_injective 3 (by decide)).ne (by decide) hadj_u2.1
    · exact Or.inr hw1
  have heq_f : ∀ v ∈ cyclicThreeBasis,
      (cyclicSilicateGraph 3).edgeEDist v s(w₁, u₁) =
        (cyclicSilicateGraph 3).edgeEDist v s(w₁, u₂) := fun v hv ↦ by
    rcases hz₁_u with h1 | h1
    · have h2 := hz₂_u.resolve_left (fun h ↦ hz₁₂ (h1.trans h.symm))
      rw [← h1, ← h2, Sym2.eq_swap (a := w₁) (b := z₁), hw₁_eq, hf2_eq]; exact hnone v hv
    · have h2 := hz₂_u.resolve_right (fun h ↦ hz₁₂ (h1.trans h.symm))
      rw [← h1, ← h2, hf2_eq, Sym2.eq_swap (a := w₁) (b := z₁), hw₁_eq]
      exact (hnone v hv).symm
  rcases hw₁_cases with hw1 | hw1
  · have hd := heq_f (.inr (cycleEdge 3 (by decide) 1, 0)) (by rw [cyclicThreeBasis_def]; simp)
    rw [hw1] at hd; exact edgeEDist_three_inl0_ne hd
  · have hd := heq_f (.inl 1) (by rw [cyclicThreeBasis_def]; simp)
    rw [hw1] at hd; exact edgeEDist_three_inr20_ne hd

private lemma two_le_base_card_of_isEdgeMetricGenerator_three
    {S : Finset (EdgeTetrahedronVertex (cycleGraph 3))}
    (hS : (cyclicSilicateGraph 3).IsEdgeMetricGenerator (S : Set _)) :
    2 ≤ (S ∩ ({.inl 0, .inl 1, .inl 2} : Finset _)).card := by
  let base : Finset (EdgeTetrahedronVertex (cycleGraph 3)) := {.inl 0, .inl 1, .inl 2}
  change 2 ≤ (S ∩ base).card
  by_contra hlt
  have hbase : base.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
  have hdiff : 2 ≤ (base \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter base S
    rw [hbase, Finset.inter_comm] at h1; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (base \ S).card)
  rw [Finset.mem_sdiff] at hx hy
  have hx_mem := hx.1; simp only [base, Finset.mem_insert, Finset.mem_singleton] at hx_mem
  have hy_mem := hy.1; simp only [base, Finset.mem_insert, Finset.mem_singleton] at hy_mem
  have hx_inl : ∃ u : Fin 3, x = .inl u := by
    rcases hx_mem with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have hy_inl : ∃ v : Fin 3, y = .inl v := by
    rcases hy_mem with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨u, rfl⟩ := hx_inl; obtain ⟨v, rfl⟩ := hy_inl
  have huv : u ≠ v := fun h ↦ hxy (congrArg Sum.inl h)
  obtain ⟨w, hwu, hwv⟩ : ∃ w : Fin 3, w ≠ u ∧ w ≠ v := by
    fin_cases u <;> fin_cases v <;> first
      | exact absurd rfl huv | exact ⟨0, by decide, by decide⟩
      | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
  have he1 : (cyclicSilicateGraph 3).Adj (.inl u) (.inl w) := by
    rw [cyclicSilicateGraph_adj, edgeTetrahedronNetwork_adj_inl_inl, cycleGraph_three_eq_top]
    exact hwu.symm
  have he2 : (cyclicSilicateGraph 3).Adj (.inl v) (.inl w) := by
    rw [cyclicSilicateGraph_adj, edgeTetrahedronNetwork_adj_inl_inl, cycleGraph_three_eq_top]
    exact hwv.symm
  have hne : (⟨s(.inl u, .inl w), he1⟩ : (cyclicSilicateGraph 3).edgeSet) ≠
      ⟨s(.inl v, .inl w), he2⟩ := fun h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huv (Sum.inl_injective h1)
    · exact hwu.symm (Sum.inl_injective h1)
  obtain ⟨z, hzS, hdiffz⟩ := hS hne
  rcases z with a | ⟨e, j⟩
  · have haw : a = w := Fin.ext (by
      have hau : a.1 ≠ u.1 := fun h ↦ hx.2 (Fin.ext h ▸ hzS)
      have hav : a.1 ≠ v.1 := fun h ↦ hy.2 (Fin.ext h ▸ hzS)
      have huv' : u.1 ≠ v.1 := fun h ↦ huv (Fin.ext h)
      have hwu' : w.1 ≠ u.1 := fun h ↦ hwu (Fin.ext h)
      have hwv' : w.1 ≠ v.1 := fun h ↦ hwv (Fin.ext h)
      omega)
    subst haw
    rw [edgeEDist_mk, edgeEDist_mk, SimpleGraph.edist_self, min_zero, min_zero] at hdiffz
    exact hdiffz rfl
  · exact hdiffz ((edgeEDist_inr_baseEdge_three e j hwu.symm).trans
      (edgeEDist_inr_baseEdge_three e j hwv.symm).symm)

private lemma five_le_cubic_card_of_isEdgeMetricGenerator_three
    {S : Finset (EdgeTetrahedronVertex (cycleGraph 3))}
    (hS : (cyclicSilicateGraph 3).IsEdgeMetricGenerator (S : Set _)) :
    5 ≤ (S ∩ (Finset.univ.image fun p : (cycleGraph 3).edgeSet × Fin 2 ↦
      (.inr p : EdgeTetrahedronVertex (cycleGraph 3)))).card := by
  let cubFin : Finset (EdgeTetrahedronVertex (cycleGraph 3)) :=
    Finset.univ.image fun p : (cycleGraph 3).edgeSet × Fin 2 ↦ .inr p
  change 5 ≤ (S ∩ cubFin).card
  have hcub_card : cubFin.card = 6 := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_prod,
      card_cycleGraph_edgeSet (by decide), Fintype.card_fin]
  have hsdiff_sub : (cubFin \ S).card ≤ 1 := by
    rw [Finset.card_le_one]; intro p hp q hq; by_contra hpq
    simp only [cubFin, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and] at hp hq
    obtain ⟨⟨⟨e₁, i₁⟩, rfl⟩, hpS⟩ := hp; obtain ⟨⟨⟨e₂, i₂⟩, rfl⟩, hqS⟩ := hq
    have hS' : (edgeTetrahedronNetwork (cycleGraph 3)).IsEdgeMetricGenerator (S : Set _) := by
      rwa [← cyclicSilicateGraph_def]
    by_cases he : e₁ = e₂
    · subst he
      have hII := (isTypeIITetrahedron_cyclicSilicateGraph_iff 3 _).mp
        (isTypeIITetrahedron_cycleTetrahedron (by decide) (edgeSet_cycleGraph_equiv (by decide) e₁))
      have hT_eq : cycleTetrahedron 3 (by decide) (edgeSet_cycleGraph_equiv (by decide) e₁) =
          tetrahedronFinset (cycleGraph 3) e₁ := by
        rw [cycleTetrahedron_def]; congr 1
        exact (edgeSet_cycleGraph_equiv (by decide)).symm_apply_apply e₁
      rw [hT_eq] at hII
      have h1 := one_le_ncard_inter_cubicSet_of_isTypeIITetrahedron hII hS'
      have hfin : ((S : Set _) ∩ cubicSet (edgeTetrahedronNetwork (cycleGraph 3))
          (tetrahedronFinset (cycleGraph 3) e₁ : Set _)).Finite :=
        (tetrahedronFinset (cycleGraph 3) e₁).finite_toSet.subset
          (fun _ hx ↦ ((mem_cubicSet _).mp hx.2).1)
      obtain ⟨r, hrS, hrC⟩ := (Set.ncard_pos hfin).mp (by omega)
      rw [mem_cubicSet, Finset.mem_coe, mem_tetrahedronFinset] at hrC
      rcases hrC.1 with ⟨u, rfl, _⟩ | ⟨j, rfl⟩
      · exact absurd ((isCubicVertex_cyclicSilicateGraph_iff _ _).mpr hrC.2)
          (not_isCubicVertex_inl_cyclic (by decide) u)
      · have hij : i₁ ≠ i₂ := fun h ↦ hpq (by subst h; rfl)
        have hj : j = i₁ ∨ j = i₂ := by fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j <;> simp_all
        rcases hj with rfl | rfl <;> [exact hpS hrS; exact hqS hrS]
    · obtain ⟨a, rfl⟩ := cycleEdge_surjective 3 (by decide) e₁
      obtain ⟨b, rfl⟩ := cycleEdge_surjective 3 (by decide) e₂
      have hab : a ≠ b := fun h ↦ he (congrArg (cycleEdge 3 (by decide)) h)
      have hshare : ∃ w : Fin 3, w ∈ (cycleEdge 3 (by decide) a).1 ∧
          w ∈ (cycleEdge 3 (by decide) b).1 := by
        simp only [mem_cycleEdge_iff]
        fin_cases a <;> fin_cases b <;> first
          | exact absurd rfl hab | exact ⟨0, by decide⟩
          | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
      obtain ⟨w, hw1, hw2⟩ := hshare
      have h1 := ncard_cubicSet_sdiff_le_one_of_isTwinTetrahedron
        (isTwinTetrahedron_of_adjacent_edges (cycleGraph 3) he hw1 hw2) hS'
      have hsub2 : ({.inr (cycleEdge 3 (by decide) a, i₁),
            .inr (cycleEdge 3 (by decide) b, i₂)} :
            Set (EdgeTetrahedronVertex (cycleGraph 3))) ⊆
          cubicSet (edgeTetrahedronNetwork (cycleGraph 3))
            ((tetrahedronFinset (cycleGraph 3) (cycleEdge 3 (by decide) a) : Set _) ∪
              tetrahedronFinset (cycleGraph 3) (cycleEdge 3 (by decide) b)) \ S := by
        rintro x (rfl | hx)
        · exact ⟨(mem_cubicSet _).mpr ⟨Or.inl (Finset.mem_coe.mpr
            ((mem_tetrahedronFinset _).mpr (Or.inr ⟨i₁, rfl⟩))),
            isCubicVertex_inr_edgeTetrahedronNetwork _ _⟩, hpS⟩
        · rw [Set.mem_singleton_iff.mp hx]
          exact ⟨(mem_cubicSet _).mpr ⟨Or.inr (Finset.mem_coe.mpr
            ((mem_tetrahedronFinset _).mpr (Or.inr ⟨i₂, rfl⟩))),
            isCubicVertex_inr_edgeTetrahedronNetwork _ _⟩, hqS⟩
      have hfin : (cubicSet (edgeTetrahedronNetwork (cycleGraph 3))
          ((tetrahedronFinset (cycleGraph 3) (cycleEdge 3 (by decide) a) : Set _) ∪
            tetrahedronFinset (cycleGraph 3) (cycleEdge 3 (by decide) b)) \ S).Finite :=
        ((tetrahedronFinset (cycleGraph 3) (cycleEdge 3 (by decide) a)).finite_toSet.union
          (tetrahedronFinset (cycleGraph 3) (cycleEdge 3 (by decide) b)).finite_toSet).subset
          (fun _ hx ↦ ((mem_cubicSet _).mp hx.1).1)
      have hc2 := Set.ncard_le_ncard hsub2 hfin
      rw [Set.ncard_pair hpq] at hc2; omega
  have hadd := Finset.card_sdiff_add_card_inter cubFin S
  rw [hcub_card, Finset.inter_comm] at hadd; omega

/-- The exact edge metric dimension of `CC_3` is `7`. -/
theorem edgeMetricDim_cyclicSilicateGraph_three :
    (cyclicSilicateGraph 3).edgeMetricDim = 7 := by
  apply le_antisymm
  · exact (edgeMetricDim_le_of_isEdgeMetricGenerator
      isEdgeMetricGenerator_cyclicThreeBasis).trans_eq card_cyclicThreeBasis
  · obtain ⟨S, hcard, hS⟩ := (cyclicSilicateGraph 3).exists_finset_card_eq_edgeMetricDim
    have h2 := two_le_base_card_of_isEdgeMetricGenerator_three hS
    have h5 := five_le_cubic_card_of_isEdgeMetricGenerator_three hS
    let A := S ∩ ({.inl 0, .inl 1, .inl 2} : Finset (EdgeTetrahedronVertex (cycleGraph 3)))
    let B := S ∩ (Finset.univ.image fun p : (cycleGraph 3).edgeSet × Fin 2 ↦
      (.inr p : EdgeTetrahedronVertex (cycleGraph 3)))
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; rintro (u | p) hu hb <;> simp [A, B] at hu hb
    have hle : (A ∪ B).card ≤ S.card :=
      Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
    rw [Finset.card_union_of_disjoint hdisj] at hle; dsimp only [A, B] at hle; omega

/-- Counterexample on `CC_3` to the unweighted cubic-set sufficiency criterion: the 5-vertex
cubic set `cyclicBasisSet 3` satisfies all three cubic-set hypotheses on `CC_3`, yet is not an
edge metric generator (it fails to distinguish `s(.inl 0, .inl 1)` and `s(.inl 0, .inl 2)`). -/
theorem cyclicSilicateGraph_three_counterexample_lemma2 :
    (cyclicBasisSet 3 (by decide) : Set (EdgeTetrahedronVertex (cycleGraph 3))).ncard = 5 ∧
      (∀ T₁ T₂ v₀, IsTwinTetrahedron (cyclicSilicateGraph 3) T₁ T₂ v₀ →
        (cubicSet (cyclicSilicateGraph 3) ((T₁ : Set _) ∪ T₂) \
          (cyclicBasisSet 3 (by decide) : Set _)).ncard ≤ 1) ∧
      (∀ T, IsTypeITetrahedron (cyclicSilicateGraph 3) T →
        2 ≤ ((cyclicBasisSet 3 (by decide) : Set _) ∩
          cubicSet (cyclicSilicateGraph 3) (T : Set _)).ncard) ∧
      (∀ T, IsTypeIITetrahedron (cyclicSilicateGraph 3) T →
        1 ≤ ((cyclicBasisSet 3 (by decide) : Set _) ∩
          cubicSet (cyclicSilicateGraph 3) (T : Set _)).ncard) ∧
      ¬ (cyclicSilicateGraph 3).IsEdgeMetricGenerator (cyclicBasisSet 3 (by decide) : Set _) := by
  have hc := cyclicBasisSet_satisfies_cubic_conditions (by decide : 3 ≤ 3)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.ncard_coe_finset, card_cyclicBasisSet_odd (by decide) (by decide)]
  · intro T₁ T₂ v₀ hTwin; rw [isTwinTetrahedron_cyclicSilicateGraph_iff] at hTwin
    rw [cubicSet_cyclicSilicateGraph]; exact hc.1 T₁ T₂ v₀ hTwin
  · intro T hT; rw [isTypeITetrahedron_cyclicSilicateGraph_iff] at hT
    rw [cubicSet_cyclicSilicateGraph]; exact hc.2.1 T hT
  · intro T hT; rw [isTypeIITetrahedron_cyclicSilicateGraph_iff] at hT
    rw [cubicSet_cyclicSilicateGraph]; exact hc.2.2 T hT
  · intro hgen
    have he1 : (cyclicSilicateGraph 3).Adj (.inl 0) (.inl 1) := by
      rw [cyclicSilicateGraph_adj, edgeTetrahedronNetwork_adj_inl_inl, cycleGraph_three_eq_top]
      decide
    have he2 : (cyclicSilicateGraph 3).Adj (.inl 0) (.inl 2) := by
      rw [cyclicSilicateGraph_adj, edgeTetrahedronNetwork_adj_inl_inl, cycleGraph_three_eq_top]
      decide
    have hne : (⟨s(.inl 0, .inl 1), he1⟩ : (cyclicSilicateGraph 3).edgeSet) ≠
        ⟨s(.inl 0, .inl 2), he2⟩ := fun h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h1⟩ | ⟨h1, _⟩ <;> simp at h1
    obtain ⟨x, hxS, hdiff⟩ := hgen hne
    rcases x with u | ⟨e, j⟩
    · exact absurd hxS (mem_cyclicBasisSet_inl (by decide) u)
    · exact hdiff ((edgeEDist_inr_baseEdge_three e j (by decide : (0 : Fin 3) ≠ 1)).trans
        (edgeEDist_inr_baseEdge_three e j (by decide : (0 : Fin 3) ≠ 2)).symm)

/-- The `n = 3` cyclic silicate `CC_3` violates the odd-case formula `3 * (n + 1) / 2 - 1`. -/
theorem cyclicSilicateGraph_three_ne_paper_formula :
    (cyclicSilicateGraph 3).edgeMetricDim ≠ 3 * (3 + 1) / 2 - 1 := by
  rw [edgeMetricDim_cyclicSilicateGraph_three]; decide

end CyclicThree

/-! ### 5. Explicit Edge Metric Bases and Small-Instance Evaluations -/

section ConcreteWitnesses

/-- `cyclicBasisSet n` is an edge metric basis of `CC_n` for even `n ≥ 4`. -/
theorem isEdgeMetricBasis_cyclicBasisSet_even {n : ℕ} (heven : Even n) (hn : 4 ≤ n) :
    (cyclicSilicateGraph n).IsEdgeMetricBasis (cyclicBasisSet n (by omega) : Set _) :=
  isEdgeMetricBasis_coe_finset_iff.mpr
    ⟨isEdgeMetricGenerator_cyclicBasisSet hn,
      (card_cyclicBasisSet_even heven (by omega)).trans
        (edgeMetricDim_cyclicSilicateGraph_even heven hn).symm⟩

/-- `cyclicBasisSet n` is an edge metric basis of `CC_n` for odd `n ≥ 5`. -/
theorem isEdgeMetricBasis_cyclicBasisSet_odd {n : ℕ} (hodd : Odd n) (hn : 5 ≤ n) :
    (cyclicSilicateGraph n).IsEdgeMetricBasis (cyclicBasisSet n (by omega) : Set _) :=
  isEdgeMetricBasis_coe_finset_iff.mpr
    ⟨isEdgeMetricGenerator_cyclicBasisSet (by omega),
      (card_cyclicBasisSet_odd hodd (by omega)).trans
        (edgeMetricDim_cyclicSilicateGraph_odd hodd hn).symm⟩

/-- `cyclicThreeBasis` is an edge metric basis of `CC_3`. -/
theorem isEdgeMetricBasis_cyclicThreeBasis :
    (cyclicSilicateGraph 3).IsEdgeMetricBasis (cyclicThreeBasis : Set _) :=
  isEdgeMetricBasis_coe_finset_iff.mpr
    ⟨isEdgeMetricGenerator_cyclicThreeBasis,
      card_cyclicThreeBasis.trans edgeMetricDim_cyclicSilicateGraph_three.symm⟩

/-- The edge metric dimension of `CC_4` is `6`. -/
theorem edgeMetricDim_cyclicSilicateGraph_four : (cyclicSilicateGraph 4).edgeMetricDim = 6 :=
  edgeMetricDim_cyclicSilicateGraph_even (by decide) (by decide)

/-- The edge metric dimension of `CC_5` is `8`. -/
theorem edgeMetricDim_cyclicSilicateGraph_five : (cyclicSilicateGraph 5).edgeMetricDim = 8 :=
  edgeMetricDim_cyclicSilicateGraph_odd (by decide) (by decide)

/-- The edge metric dimension of `CC_8` is `12`. -/
theorem edgeMetricDim_cyclicSilicateGraph_eight : (cyclicSilicateGraph 8).edgeMetricDim = 12 :=
  edgeMetricDim_cyclicSilicateGraph_even (by decide) (by decide)

/-- Non-vacuity and concrete evaluation witness for `CC_3`. -/
theorem cyclicSilicateGraph_three_witness :
    (cyclicSilicateGraph 3).Connected ∧
      Fintype.card (EdgeTetrahedronVertex (cycleGraph 3)) = 9 ∧
      Fintype.card (cyclicSilicateGraph 3).edgeSet = 18 ∧
      (cyclicSilicateGraph 3).edgeMetricDim = 7 ∧
      (cyclicSilicateGraph 3).IsEdgeMetricBasis (cyclicThreeBasis : Set _) :=
  ⟨cyclicSilicateGraph_connected 3 (by decide), card_cyclicSilicateGraph_verts 3 (by decide),
    card_cyclicSilicateGraph_edgeSet (by decide), edgeMetricDim_cyclicSilicateGraph_three,
    isEdgeMetricBasis_cyclicThreeBasis⟩

/-- Non-vacuity and concrete evaluation witness for `CC_4`. -/
theorem cyclicSilicateGraph_four_witness :
    (cyclicSilicateGraph 4).Connected ∧
      Fintype.card (EdgeTetrahedronVertex (cycleGraph 4)) = 12 ∧
      Fintype.card (cyclicSilicateGraph 4).edgeSet = 24 ∧
      (cyclicSilicateGraph 4).edgeMetricDim = 6 ∧
      (cyclicSilicateGraph 4).IsEdgeMetricBasis (cyclicBasisSet 4 (by decide) : Set _) :=
  ⟨cyclicSilicateGraph_connected 4 (by decide), card_cyclicSilicateGraph_verts 4 (by decide),
    card_cyclicSilicateGraph_edgeSet (by decide), edgeMetricDim_cyclicSilicateGraph_four,
    isEdgeMetricBasis_cyclicBasisSet_even (by decide) (by decide)⟩

/-- Non-vacuity and concrete evaluation witness for `CC_5`. -/
theorem cyclicSilicateGraph_five_witness :
    (cyclicSilicateGraph 5).Connected ∧
      Fintype.card (EdgeTetrahedronVertex (cycleGraph 5)) = 15 ∧
      Fintype.card (cyclicSilicateGraph 5).edgeSet = 30 ∧
      (cyclicSilicateGraph 5).edgeMetricDim = 8 ∧
      (cyclicSilicateGraph 5).IsEdgeMetricBasis (cyclicBasisSet 5 (by decide) : Set _) :=
  ⟨cyclicSilicateGraph_connected 5 (by decide), card_cyclicSilicateGraph_verts 5 (by decide),
    card_cyclicSilicateGraph_edgeSet (by decide), edgeMetricDim_cyclicSilicateGraph_five,
    isEdgeMetricBasis_cyclicBasisSet_odd (by decide) (by decide)⟩

/-- Non-vacuity and concrete evaluation witness for `CC_8`. -/
theorem cyclicSilicateGraph_eight_witness :
    (cyclicSilicateGraph 8).Connected ∧
      Fintype.card (EdgeTetrahedronVertex (cycleGraph 8)) = 24 ∧
      Fintype.card (cyclicSilicateGraph 8).edgeSet = 48 ∧
      (cyclicSilicateGraph 8).edgeMetricDim = 12 ∧
      (cyclicSilicateGraph 8).IsEdgeMetricBasis (cyclicBasisSet 8 (by decide) : Set _) :=
  ⟨cyclicSilicateGraph_connected 8 (by decide), card_cyclicSilicateGraph_verts 8 (by decide),
    card_cyclicSilicateGraph_edgeSet (by decide), edgeMetricDim_cyclicSilicateGraph_eight,
    isEdgeMetricBasis_cyclicBasisSet_even (by decide) (by decide)⟩

end ConcreteWitnesses

end

end Papers.arxiv_2406_07019
