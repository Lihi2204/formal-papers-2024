module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Buzdalov, Pavel Martynov, Sergey
   Pankratov, Vitaly Aksenov, Stefan Schmid, "In the Search of Optimal Tree Networks: Hardness
   and Heuristics", arXiv:2403.03724, https://arxiv.org/abs/2403.03724. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Optimal Binary Tree Networks (`arXiv:2403.03724`)

This module defines the fundamental mathematical objects and decision problems from
Buzdalov, Martynov, Pankratov, Aksenov, and Schmid,
*In the Search of Optimal Tree Networks: Hardness and Heuristics* (`arXiv:2403.03724`):

- Binary tree graphs (`IsBinaryTree`) and their equivalence with rooted binary trees
  (`IsRootedBinaryTreeAt`, `isBinaryTree_iff_exists_root`).
- Network cost `networkCost` (Equation (1), `main.tex:293`) and unordered-pair arrangement cost
  `obtCost` (Problem 1, `main.tex:322`), together with the factor-of-2 identity
  `networkCost_eq_two_mul_obtCost`.
- Optimal Binary Tree Problem (`OBTInstance`, `encOBT`, `OBT`; Problem 1, `main.tex:313-323`).
- Simple Optimal Linear Arrangement Problem (`olaCost`, `OLAInstance`, `encOLA`, `OLA`;
  Problem 2, `main.tex:340-350`).

All declarations live in `namespace Papers.arxiv_2403_03724` and rely only on standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2403_03724

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Binary Tree Graphs -/

/-- A simple graph `B` on `V` is a **binary tree graph** if it is a tree (`SimpleGraph.IsTree`)
whose vertices all have degree at most `3`. For finite graphs this is equivalent to being the
underlying undirected graph of a rooted binary tree (`isBinaryTree_iff_exists_root`). -/
@[expose] def IsBinaryTree {V : Type*} (B : SimpleGraph V) : Prop :=
  B.IsTree ∧ ∀ v : V, (B.neighborSet v).encard ≤ 3

/-- A simple graph `B` on `V` is a **rooted binary tree** rooted at `r` if it is a tree in which
the root `r` has degree at most `2` (at most two children) and every non-root vertex has degree at
most `3` (one parent and at most two children). -/
@[expose] def IsRootedBinaryTreeAt {V : Type*} (B : SimpleGraph V) (r : V) : Prop :=
  B.IsTree ∧ (B.neighborSet r).encard ≤ 2 ∧ ∀ v : V, v ≠ r → (B.neighborSet v).encard ≤ 3

/-- On a finite graph with decidable adjacency, `IsBinaryTree B` means `B` is a tree with every
vertex having degree at most `3`. -/
theorem isBinaryTree_iff_degree_le_three {V : Type*} [Fintype V] (B : SimpleGraph V)
    [DecidableRel B.Adj] :
    IsBinaryTree B ↔ B.IsTree ∧ ∀ v : V, B.degree v ≤ 3 := by
  refine and_congr_right fun _ => forall_congr' fun v => ?_
  have hcard : (B.neighborSet v).encard = (B.degree v : ℕ∞) := by
    rw [← B.card_neighborFinset_eq_degree, ← Set.encard_coe_eq_coe_finsetCard,
      B.coe_neighborFinset]
  rw [hcard]
  exact_mod_cast Iff.rfl

/-- Graph isomorphisms preserve the `IsBinaryTree` property. -/
theorem IsBinaryTree.iso {V W : Type*} {B : SimpleGraph V} {B' : SimpleGraph W}
    (e : B ≃g B') (hB : IsBinaryTree B) : IsBinaryTree B' := by
  refine ⟨(SimpleGraph.Iso.isTree_iff e).mp hB.1, fun w => ?_⟩
  have himg : e.symm '' B'.neighborSet w = B.neighborSet (e.symm w) := by
    ext y
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact e.symm.map_rel_iff.mpr hx
    · intro hy
      exact ⟨e y, (e.symm.map_rel_iff).mp (by simpa using hy), e.symm_apply_apply y⟩
  rw [← e.symm.injective.encard_image, himg]
  exact hB.2 (e.symm w)

/-- Every finite binary tree graph (tree with maximum degree at most `3`) is the underlying
undirected graph of a rooted binary tree, and conversely. -/
theorem isBinaryTree_iff_exists_root {V : Type*} [Finite V] (B : SimpleGraph V) :
    IsBinaryTree B ↔ ∃ r : V, IsRootedBinaryTreeAt B r := by
  constructor
  · intro hB
    have hne : Nonempty V := hB.1.connected.nonempty
    cases subsingleton_or_nontrivial V with
    | inl hsub =>
      obtain ⟨r⟩ := hne
      refine ⟨r, hB.1, ?_, fun v hv => absurd (Subsingleton.elim v r) hv⟩
      have hemp : B.neighborSet r = ∅ := by
        ext x
        simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
        rw [Subsingleton.elim x r]
        exact B.loopless.irrefl r
      rw [hemp]
      simp
    | inr hnt =>
      have := Fintype.ofFinite V
      classical
      obtain ⟨r, hr⟩ := hB.1.exists_vert_degree_one_of_nontrivial
      refine ⟨r, hB.1, ?_, fun v _ => hB.2 v⟩
      have hcard : (B.neighborSet r).encard = (B.degree r : ℕ∞) := by
        rw [← B.card_neighborFinset_eq_degree, ← Set.encard_coe_eq_coe_finsetCard,
          B.coe_neighborFinset]
      rw [hcard, hr]
      norm_num
  · rintro ⟨r, htree, hr, hrest⟩
    refine ⟨htree, fun v => ?_⟩
    by_cases hv : v = r
    · subst hv
      exact hr.trans (by norm_num)
    · exact hrest v hv

/-! ### Network Cost and Optimal Binary Tree Problem (OBT) -/

/-- The full double-sum network cost `∑_{i, j} W_{ij} · D_B(i, j)` (Equation (1),
`main.tex:293`). -/
@[expose] noncomputable def networkCost {V : Type*} [Fintype V] (W : V → V → ℕ)
    (B : SimpleGraph V) : ℕ :=
  ∑ i : V, ∑ j : V, W i j * B.dist i j

/-- The unordered-pair arrangement cost `∑_{i > j} W_{ij} · D_B(i, j)` (Problem 1,
`main.tex:322`). -/
@[expose] noncomputable def obtCost {V : Type*} [Fintype V] [LinearOrder V]
    (W : V → V → ℕ) (B : SimpleGraph V) : ℕ :=
  ∑ i : V, ∑ j ∈ Finset.univ.filter (· < i), W i j * B.dist i j

/-- Explicit double-sum form of `networkCost`. -/
theorem networkCost_eq_sum {V : Type*} [Fintype V] (W : V → V → ℕ) (B : SimpleGraph V) :
    networkCost W B = ∑ i : V, ∑ j : V, W i j * B.dist i j :=
  rfl

/-- Explicit lower-triangular sum form of `obtCost`. -/
theorem obtCost_eq_sum {V : Type*} [Fintype V] [LinearOrder V]
    (W : V → V → ℕ) (B : SimpleGraph V) :
    obtCost W B = ∑ i : V, ∑ j ∈ Finset.univ.filter (· < i), W i j * B.dist i j :=
  rfl

/-- For a symmetric demand matrix `W`, the full network cost (Equation (1)) equals twice the
unordered-pair arrangement cost (Problem 1). -/
theorem networkCost_eq_two_mul_obtCost {V : Type*} [Fintype V] [LinearOrder V]
    {W : V → V → ℕ} (hW : ∀ i j, W i j = W j i) (B : SimpleGraph V) :
    networkCost W B = 2 * obtCost W B := by
  have hsplit : ∀ i : V,
      ∑ j : V, W i j * B.dist i j =
        (∑ j ∈ Finset.univ.filter (· < i), W i j * B.dist i j) +
        (∑ j ∈ Finset.univ.filter (i < ·), W i j * B.dist i j) := by
    intro i
    have hdisj : Disjoint (Finset.univ.filter (· < i)) (Finset.univ.filter (i < ·)) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2
      exact lt_asymm h1 h2
    have hsum :
        (∑ j ∈ Finset.univ.filter (· < i), W i j * B.dist i j) +
        (∑ j ∈ Finset.univ.filter (i < ·), W i j * B.dist i j) =
        ∑ j ∈ (Finset.univ.filter (· < i)) ∪ (Finset.univ.filter (i < ·)),
          W i j * B.dist i j :=
      (Finset.sum_union hdisj).symm
    rw [hsum]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
    have hij : j = i := le_antisymm (not_lt.mp hj.2) (not_lt.mp hj.1)
    subst hij
    simp [SimpleGraph.dist_self]
  have hswap :
      (∑ i : V, ∑ j ∈ Finset.univ.filter (i < ·), W i j * B.dist i j) =
      (∑ i : V, ∑ j ∈ Finset.univ.filter (· < i), W i j * B.dist i j) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hW j i, B.dist_comm]
  unfold networkCost obtCost
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, hswap, two_mul]

/-- An instance of the **Optimal Binary Tree Problem (OBT)** (Problem 1, `main.tex:313-323`):
a demand matrix `demand` given by its rows of natural numbers and a target cost `bound`. -/
@[ext]
structure OBTInstance where
  /-- The rows of the demand matrix `W`. -/
  demand : List (List ℕ)
  /-- The target arrangement cost `C`. -/
  bound : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `OBTInstance` as a framed matrix of binary natural numbers paired with a
binary cost bound. -/
enc_structure encOBT : OBTInstance where
  demand : (encList (encList encNat)),
  bound : encNat

namespace OBTInstance

/-- The number of network nodes (number of rows of the demand matrix). -/
@[expose] def size (x : OBTInstance) : ℕ := x.demand.length

/-- The number of nodes equals the number of rows in `x.demand`. -/
theorem size_eq (x : OBTInstance) : x.size = x.demand.length := rfl

/-- Entry `(i, j)` of the demand matrix, defaulting to `0` out of bounds. -/
@[expose] def entry (x : OBTInstance) (i j : ℕ) : ℕ := (x.demand.getD i []).getD j 0

/-- Matrix lookup unfolds to nested `List.getD`. -/
theorem entry_eq (x : OBTInstance) (i j : ℕ) :
    x.entry i j = (x.demand.getD i []).getD j 0 := rfl

/-- The demand matrix viewed as a function on `Fin x.size`. -/
@[expose] def weightMatrix (x : OBTInstance) (i j : Fin x.size) : ℕ := x.entry i.val j.val

/-- Evaluating `x.weightMatrix` at `Fin` indices agrees with `x.entry`. -/
theorem weightMatrix_apply (x : OBTInstance) (i j : Fin x.size) :
    x.weightMatrix i j = x.entry i.val j.val := rfl

/-- Whether `x.demand` is a square symmetric matrix of dimension `x.size × x.size`. -/
@[expose] def IsSymmetricMatrix (x : OBTInstance) : Prop :=
  (∀ row ∈ x.demand, row.length = x.size) ∧
    ∀ i j : Fin x.size, x.weightMatrix i j = x.weightMatrix j i

/-- Characterization of `OBTInstance.IsSymmetricMatrix`. -/
theorem isSymmetricMatrix_iff (x : OBTInstance) :
    x.IsSymmetricMatrix ↔
      (∀ row ∈ x.demand, row.length = x.size) ∧
        ∀ i j : Fin x.size, x.weightMatrix i j = x.weightMatrix j i :=
  Iff.rfl

end OBTInstance

/-- **Optimal Binary Tree Problem (OBT)** (Problem 1, `main.tex:313-323`): the set of instances
`(W, C)` where `W` is a symmetric demand matrix and there exists a binary tree graph `B` on its
vertices with arrangement cost `∑_{i > j} W_{ij} · D_B(i, j) ≤ C`. -/
@[expose] def OBT : Set OBTInstance :=
  {x | x.IsSymmetricMatrix ∧
    ∃ B : SimpleGraph (Fin x.size), IsBinaryTree B ∧ obtCost x.weightMatrix B ≤ x.bound}

/-! ### Simple Optimal Linear Arrangement Problem (OLA) -/

/-- The **linear arrangement cost** `∑_{uv ∈ E} |φ(u) - φ(v)|` of a bijection
`φ : V ≃ Fin (Fintype.card V)` on a finite simple graph `G` (Problem 2, `main.tex:340-350`). -/
@[expose] def olaCost {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : V ≃ Fin (Fintype.card V)) : ℕ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v => Nat.dist (φ u).val (φ v).val, fun _ _ => Nat.dist_comm _ _⟩ e

/-- Shifting vertex labels from `{0, ..., n - 1}` to `{1, ..., n}` leaves every edge stretch
`|φ(u) - φ(v)|` unchanged. -/
theorem olaCost_shift_one {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : V ≃ Fin (Fintype.card V)) :
    olaCost G φ =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift
          ⟨fun u v => Nat.dist ((φ u).val + 1) ((φ v).val + 1),
            fun _ _ => Nat.dist_comm _ _⟩ e := by
  unfold olaCost
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ u v => simp [Nat.dist_add_add_right]

/-- Twice the linear arrangement cost equals the ordered double sum of `|φ(u) - φ(v)|` over all
adjacent pairs `(u, v)`. -/
theorem two_mul_olaCost {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : V ≃ Fin (Fintype.card V)) :
    2 * olaCost G φ =
      ∑ u : V, ∑ v : V, if G.Adj u v then Nat.dist (φ u).val (φ v).val else 0 := by
  classical
  let f : Sym2 V → ℕ :=
    Sym2.lift ⟨fun u v => Nat.dist (φ u).val (φ v).val, fun _ _ => Nat.dist_comm _ _⟩
  have h1 :
      ∑ u : V, ∑ v : V, (if G.Adj u v then Nat.dist (φ u).val (φ v).val else 0) =
      ∑ d : G.Dart, f d.edge := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    symm
    refine Finset.sum_nbij (fun d : G.Dart => d.toProd)
      (fun d _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩)
      (fun d₁ _ d₂ _ h => SimpleGraph.Dart.ext _ _ h) ?_ (fun d _ => rfl)
    intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
    exact ⟨⟨p, hp⟩, Finset.mem_univ _, rfl⟩
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart => d.edge)
    (t := G.edgeFinset) (fun d _ => G.mem_edgeFinset.mpr d.edge_mem)]
  rw [olaCost, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hmem : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := hmem
    have hne : u ≠ v := huv.ne
    let d₁ : G.Dart := ⟨(u, v), huv⟩
    let d₂ : G.Dart := ⟨(v, u), huv.symm⟩
    have hd_ne : d₁ ≠ d₂ := fun h => hne (congrArg (fun d : G.Dart => d.fst) h)
    have hfib : (Finset.univ.filter fun d : G.Dart => d.edge = s(u, v)) = {d₁, d₂} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro h
        rw [SimpleGraph.Dart.edge, Sym2.eq_iff] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
        · right; exact SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
      · rintro (rfl | rfl)
        · rfl
        · exact Sym2.eq_swap
    rw [hfib, Finset.sum_pair hd_ne]
    have hf1 : f d₁.edge = f s(u, v) := rfl
    have hf2 : f d₂.edge = f s(u, v) := congrArg f Sym2.eq_swap
    rw [hf1, hf2, two_mul]

/-- The linear arrangement cost on a linearly ordered vertex type equals the sum over pairs
`j < i` of `|φ(i) - φ(j)|` on edges of `G`. -/
theorem olaCost_eq_sum_lt {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (φ : V ≃ Fin (Fintype.card V)) :
    olaCost G φ =
      ∑ i : V, ∑ j ∈ Finset.univ.filter (· < i),
        if G.Adj i j then Nat.dist (φ i).val (φ j).val else 0 := by
  have h := two_mul_olaCost G φ
  have hsplit : ∀ i : V,
      (∑ j : V, if G.Adj i j then Nat.dist (φ i).val (φ j).val else 0) =
      (∑ j ∈ Finset.univ.filter (· < i),
          if G.Adj i j then Nat.dist (φ i).val (φ j).val else 0) +
      (∑ j ∈ Finset.univ.filter (i < ·),
          if G.Adj i j then Nat.dist (φ i).val (φ j).val else 0) := by
    intro i
    have hdisj : Disjoint (Finset.univ.filter (· < i)) (Finset.univ.filter (i < ·)) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2
      exact lt_asymm h1 h2
    rw [← Finset.sum_union hdisj]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
    have hij : j = i := le_antisymm (not_lt.mp hj.2) (not_lt.mp hj.1)
    subst hij
    simp
  have hswap :
      (∑ i : V, ∑ j ∈ Finset.univ.filter (i < ·),
          if G.Adj i j then Nat.dist (φ i).val (φ j).val else 0) =
      (∑ i : V, ∑ j ∈ Finset.univ.filter (· < i),
          if G.Adj i j then Nat.dist (φ i).val (φ j).val else 0) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hadj : G.Adj j i
    · simp [hadj, hadj.symm, Nat.dist_comm]
    · have hnot : ¬G.Adj i j := fun h' => hadj h'.symm
      simp [hadj, hnot]
  simp_rw [hsplit] at h
  rw [Finset.sum_add_distrib, hswap, ← two_mul] at h
  omega

/-- Transporting a linear arrangement along a graph isomorphism preserves its cost. -/
theorem olaCost_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (φ : V ≃ Fin (Fintype.card V)) :
    olaCost H ((e.toEquiv.symm.trans φ).trans (finCongr (Fintype.card_congr e.toEquiv))) =
      olaCost G φ := by
  have h1 := two_mul_olaCost G φ
  have h2 := two_mul_olaCost H
    ((e.toEquiv.symm.trans φ).trans (finCongr (Fintype.card_congr e.toEquiv)))
  have hsum :
      (∑ u : W, ∑ v : W,
          if H.Adj u v then
            Nat.dist
              (((e.toEquiv.symm.trans φ).trans
                (finCongr (Fintype.card_congr e.toEquiv))) u).val
              (((e.toEquiv.symm.trans φ).trans
                (finCongr (Fintype.card_congr e.toEquiv))) v).val
          else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then Nat.dist (φ u).val (φ v).val else 0) := by
    refine Fintype.sum_equiv e.toEquiv.symm _ _ fun u => ?_
    refine Fintype.sum_equiv e.toEquiv.symm _ _ fun v => ?_
    have hadj : H.Adj u v ↔ G.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) :=
      e.symm.map_rel_iff.symm
    by_cases h : G.Adj (e.toEquiv.symm u) (e.toEquiv.symm v)
    · rw [ite_eq_left (hadj.mpr h), ite_eq_left h]; rfl
    · rw [ite_eq_right (mt hadj.mp h), ite_eq_right h]
  omega

/-- An edgeless graph has linear arrangement cost `0`. -/
theorem olaCost_eq_zero_of_edgeFinset_empty {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (φ : V ≃ Fin (Fintype.card V)) (h : G.edgeFinset = ∅) :
    olaCost G φ = 0 := by
  unfold olaCost
  rw [h, Finset.sum_empty]

/-- An instance of the **Simple Optimal Linear Arrangement Problem (OLA)** (Problem 2,
`main.tex:340-350`): an undirected graph `graph` and a required bijection cost `bound`. -/
@[ext]
structure OLAInstance where
  /-- The undirected graph `G = (V, E)`, read as `graph.induced` on its declared vertices. -/
  graph : Graph
  /-- The target linear arrangement cost bound `X`. -/
  bound : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `OLAInstance` as an encoded graph paired with a binary cost bound. -/
enc_structure encOLA : OLAInstance where
  graph : encGraph,
  bound : encNat

/-- **Simple Optimal Linear Arrangement Problem (OLA)** (Problem 2, `main.tex:340-350`): the set of
instances `(G, X)` for which there exists a bijection `φ : V ≃ Fin |V|` on the declared vertices
of `G` with `∑_{uv ∈ E} |φ(u) - φ(v)| ≤ X`. -/
@[expose] def OLA : Set OLAInstance :=
  {x | ∃ φ : {v // v ∈ x.graph.vertices} ≃ Fin (Fintype.card {v // v ∈ x.graph.vertices}),
    olaCost x.graph.induced φ ≤ x.bound}

end Papers.arxiv_2403_03724
