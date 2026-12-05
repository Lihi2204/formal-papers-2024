module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartłomiej Bosek, Aleksander Katan, "A Note
   About Majority Colorings of Countable DAGs", arXiv:2406.04189 (v1),
   https://arxiv.org/abs/2406.04189v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.MajorityColoring

/-!
# OR Gadgets and Lemma 1 of `arXiv:2406.04189v1`

This module formalizes the $\mathrm{OR}^T(v_1, v_2)$ and chained $\mathrm{OR}^T(u_1, \dots, u_k)$
gadgets from Section 2.1 (Figure 1) and Section 2.2 of Bosek and Katan,
*A note about majority colorings of countable DAGs* (`arXiv:2406.04189v1`):

1. **Truth assignment relative to $T$ (`colorTrue`)**:
   for any coloring `φ : V → α` and reference vertex `T : V`, `colorTrue φ T v` holds if and only if
   `φ v = φ T` (`\phi^T(v)` in Section 2.2), together with two-color (`Fin 2`) inversion and
   agreement lemmas.
2. **Base $2$-input $\mathrm{OR}^T(u_1, u_2)$ gadget (`colorTrue_base_or_gadget`)**:
   in any digraph `H : Digraph V` of arbitrary cardinality and under any majority $2$-coloring
   `φ : V → Fin 2` of `H`, if an intermediate vertex `m` has out-neighborhood `{T, u₁, u₂}` with
   `u₁ ≠ T`, `u₂ ≠ T`, and `u₁ ≠ u₂`, and an output vertex `o` has out-neighborhood `{m}`, then
   `colorTrue φ T o ↔ (colorTrue φ T u₁ ∨ colorTrue φ T u₂)`.
3. **Chained $k$-input $\mathrm{OR}^T(u_1, \dots, u_k)$ gadgets (`ValidOrGadget`) and Lemma 1**:
   a valid $(n + 2)$-input chained OR gadget embedded in a host digraph `H : Digraph V` of arbitrary
   cardinality (`ValidOrGadget H T u`), verification that its internal vertices have no outgoing
   arcs to `V \ U` (`ValidOrGadget.outNeighborSet_subset_vertexSet`), and Lemma 1
   (`ValidOrGadget.colorTrue_out_iff` and `ValidOrGadget.colorTrue_output_iff`) proved by
   induction on the gadget stages.
4. **Topological numbering, acyclicity, and non-vacuity of standalone OR gadgets**:
   internal topological rank functions `orGadgetMidRank` and `orGadgetOutRank` used in the proof of
   Theorem 3 (`\sigma_{i, j}`), together with the standalone acyclic OR-gadget digraph
   `standaloneOrGadgetDigraph n`, its canonical `ValidOrGadget` instantiation
   `standaloneValidOrGadget n`, and the explicit majority $2$-coloring extension
   `standaloneOrGadgetColoring` (`isMajorityColoring_standaloneOrGadgetColoring`) showing Lemma 1 is
   jointly non-vacuous for every $n \in \mathbb{N}$ and every input precoloring.
-/

@[expose] public section

namespace Papers.arxiv_2406_04189

open Digraph

section ColorTrue

variable {V α : Type*}

/-- For a vertex coloring `φ : V → α` and reference vertex `T : V`, `colorTrue φ T v` holds when
`v` receives the same color as `T` (`φ v = φ T`), corresponding to `\phi^T(v)` in Section 2.2. -/
def colorTrue (φ : V → α) (T v : V) : Prop :=
  φ v = φ T

/-- Definitional unfolding of `colorTrue`. -/
lemma colorTrue_def (φ : V → α) (T v : V) : colorTrue φ T v = (φ v = φ T) := rfl

/-- Characterization of `colorTrue`. -/
@[simp, grind =] theorem colorTrue_iff {φ : V → α} {T v : V} :
    colorTrue φ T v ↔ φ v = φ T := .rfl

/-- The reference vertex `T` is always colored true in `φ`. -/
theorem colorTrue_self (φ : V → α) (T : V) : colorTrue φ T T := rfl

/-- Under a $2$-coloring `φ : V → Fin 2`, any two vertices `u, v` that are both colored false
(`¬ colorTrue φ T u` and `¬ colorTrue φ T v`) receive the same color `φ u = φ v`. -/
theorem eq_of_not_colorTrue_of_not_colorTrue {φ : V → Fin 2} {T u v : V}
    (hu : ¬ colorTrue φ T u) (hv : ¬ colorTrue φ T v) : φ u = φ v := by
  simp only [colorTrue_iff] at hu hv
  generalize φ u = cu at hu ⊢
  generalize φ v = cv at hv ⊢
  generalize φ T = cT at hu hv
  revert cu cv cT
  decide

/-- Under a $2$-coloring `φ : V → Fin 2`, if `φ u ≠ φ v`, then `u` is colored true if and only if
`v` is colored false. -/
theorem colorTrue_iff_not_colorTrue_of_ne {φ : V → Fin 2} {T u v : V} (hne : φ u ≠ φ v) :
    colorTrue φ T u ↔ ¬ colorTrue φ T v := by
  simp only [colorTrue_iff]
  generalize φ u = cu at hne ⊢
  generalize φ v = cv at hne ⊢
  generalize φ T = cT
  revert cu cv cT hne
  decide

end ColorTrue

section BaseOrGadget

variable {V : Type*}

/-- **Base case of Lemma 1 (`\label{lem:outputs}`, Figure 1 left)**: in a digraph `H : Digraph V`
of arbitrary cardinality with a majority $2$-coloring `φ : V → Fin 2`, if an intermediate vertex `m`
has out-neighborhood `{T, u₁, u₂}` with `u₁ ≠ T`, `u₂ ≠ T`, and `u₁ ≠ u₂`, and an output vertex `o`
has out-neighborhood `{m}`, then `colorTrue φ T o ↔ (colorTrue φ T u₁ ∨ colorTrue φ T u₂)`. -/
theorem colorTrue_base_or_gadget {H : Digraph V} {φ : V → Fin 2} (hφ : H.IsMajorityColoring φ)
    {T u₁ u₂ m o : V} (hu₁T : u₁ ≠ T) (hu₂T : u₂ ≠ T) (hu₁₂ : u₁ ≠ u₂)
    (hm : H.outNeighborSet m = {T, u₁, u₂}) (ho : H.outNeighborSet o = {m}) :
    colorTrue φ T o ↔ (colorTrue φ T u₁ ∨ colorTrue φ T u₂) := by
  have hom : φ m ≠ φ o := hφ.ne_of_outNeighborSet_eq_singleton ho
  have ho_iff : colorTrue φ T o ↔ ¬ colorTrue φ T m :=
    colorTrue_iff_not_colorTrue_of_ne hom.symm
  rw [ho_iff]
  constructor
  · intro hnotm
    by_contra hnor
    rcases not_or.mp hnor with ⟨hnu₁, hnu₂⟩
    have hc1 : φ u₁ = φ m := eq_of_not_colorTrue_of_not_colorTrue hnu₁ hnotm
    have hc2 : φ u₂ = φ m := eq_of_not_colorTrue_of_not_colorTrue hnu₂ hnotm
    have hm_perm : H.outNeighborSet m = {u₁, u₂, T} := by
      rw [hm]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    exact hφ.not_eq_and_eq_of_outNeighborSet_eq_insert_pair hm_perm hu₁₂ ⟨hc1, hc2⟩
  · rintro (hu₁ | hu₂) hmT
    · have hcT : φ T = φ m := hmT.symm
      have hc1 : φ u₁ = φ m := hu₁.trans hmT.symm
      exact hφ.not_eq_and_eq_of_outNeighborSet_eq_insert_pair hm hu₁T.symm ⟨hcT, hc1⟩
    · have hcT : φ T = φ m := hmT.symm
      have hc2 : φ u₂ = φ m := hu₂.trans hmT.symm
      have hm_perm : H.outNeighborSet m = {T, u₂, u₁} := by
        rw [hm]
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      exact hφ.not_eq_and_eq_of_outNeighborSet_eq_insert_pair hm_perm hu₂T.symm ⟨hcT, hc2⟩

end BaseOrGadget

section ChainedOrGadget

variable {V : Type*}

/-- A valid chained $(n + 2)$-input $\mathrm{OR}^T(u_0, \dots, u_{n+1})$ gadget embedded in a host
digraph `H : Digraph V` (Section 2.1, Figure 1, and Section 2.2):
it consists of $n + 1$ stages indexed by `s : Fin (n + 1)`, with intermediate vertices `mid s` and
stage-output vertices `out s`, such that:
- each stage output `out s` has unique out-neighbor `mid s` in `H`,
- the first intermediate vertex `mid 0` has out-neighborhood `{T, u 0, u 1}` with `u 0, u 1, T`
  pairwise distinct,
- each subsequent intermediate vertex `mid (s + 1)` has out-neighborhood
  `{T, out s, u (s + 2)}` with `out s, u (s + 2), T` pairwise distinct. -/
structure ValidOrGadget (H : Digraph V) (T : V) {n : ℕ} (u : Fin (n + 2) → V) where
  /-- The intermediate vertex $m_s$ at stage $s \in \{0, \dots, n\}$. -/
  mid : Fin (n + 1) → V
  /-- The stage-output vertex $o_s$ at stage $s \in \{0, \dots, n\}$. -/
  out : Fin (n + 1) → V
  /-- Each stage-output vertex `out s` has out-neighborhood `{mid s}` in `H`. -/
  out_outNeighborSet : ∀ s : Fin (n + 1), H.outNeighborSet (out s) = {mid s}
  /-- The stage-$0$ intermediate vertex `mid 0` has out-neighborhood `{T, u 0, u 1}` in `H`. -/
  mid_zero_outNeighborSet :
    H.outNeighborSet (mid ⟨0, Nat.zero_lt_succ n⟩) =
      {T, u ⟨0, by omega⟩, u ⟨1, by omega⟩}
  /-- The first input `u 0` is distinct from `T`. -/
  u_zero_ne_T : u ⟨0, by omega⟩ ≠ T
  /-- The second input `u 1` is distinct from `T`. -/
  u_one_ne_T : u ⟨1, by omega⟩ ≠ T
  /-- The first two inputs `u 0` and `u 1` are distinct. -/
  u_zero_ne_u_one : u ⟨0, by omega⟩ ≠ u ⟨1, by omega⟩
  /-- At stage `s + 1`, `mid (s + 1)` has out-neighborhood `{T, out s, u (s + 2)}` in `H`. -/
  mid_succ_outNeighborSet :
    ∀ (s : ℕ) (hs : s + 1 < n + 1),
      H.outNeighborSet (mid ⟨s + 1, hs⟩) =
        {T, out ⟨s, by omega⟩, u ⟨s + 2, by omega⟩}
  /-- Each stage-output `out s` fed into stage `s + 1` is distinct from `T`. -/
  out_ne_T : ∀ (s : ℕ) (hs : s + 1 < n + 1), out ⟨s, by omega⟩ ≠ T
  /-- Each input `u (s + 2)` fed into stage `s + 1` is distinct from `T`. -/
  u_succ_ne_T : ∀ (s : ℕ) (hs : s + 1 < n + 1), u ⟨s + 2, by omega⟩ ≠ T
  /-- At stage `s + 1`, the previous stage output `out s` is distinct from the new input
  `u (s + 2)`. -/
  out_ne_u_succ : ∀ (s : ℕ) (hs : s + 1 < n + 1), out ⟨s, by omega⟩ ≠ u ⟨s + 2, by omega⟩

namespace ValidOrGadget

variable {H : Digraph V} {T : V} {n : ℕ} {u : Fin (n + 2) → V}

/-- The output vertex $o$ of a chained $\mathrm{OR}^T(u_0, \dots, u_{n+1})$ gadget, namely the final
stage output `out ⟨n, _⟩`. -/
def output (G : ValidOrGadget H T u) : V :=
  G.out ⟨n, Nat.lt_succ_self n⟩

/-- Definitional unfolding of `ValidOrGadget.output`. -/
lemma output_def (G : ValidOrGadget H T u) :
    G.output = G.out ⟨n, Nat.lt_succ_self n⟩ := rfl

/-- The set of internal vertices `U \ {T, u₀, ..., uₙ₊₁}` of the gadget `G`. -/
def internalVertices (G : ValidOrGadget H T u) : Set V :=
  Set.range G.mid ∪ Set.range G.out

/-- Definitional unfolding of `ValidOrGadget.internalVertices`. -/
lemma internalVertices_def (G : ValidOrGadget H T u) :
    G.internalVertices = Set.range G.mid ∪ Set.range G.out := rfl

/-- The full vertex set `U` of the gadget `G`, consisting of `{T}`, the inputs `u i`, and the
internal vertices `mid s` and `out s`. -/
def vertexSet (G : ValidOrGadget H T u) : Set V :=
  {T} ∪ Set.range u ∪ G.internalVertices

/-- Definitional unfolding of `ValidOrGadget.vertexSet`. -/
lemma vertexSet_def (G : ValidOrGadget H T u) :
    G.vertexSet = {T} ∪ Set.range u ∪ G.internalVertices := rfl

/-- Every internal vertex of a valid OR gadget `G` has all of its outgoing arcs in `H` contained
within `G.vertexSet` (i.e. there are no outgoing edges from `G.internalVertices` to
`V \ G.vertexSet`, matching the Section 2.2 validity criterion). -/
theorem outNeighborSet_subset_vertexSet (G : ValidOrGadget H T u) {x : V}
    (hx : x ∈ G.internalVertices) : H.outNeighborSet x ⊆ G.vertexSet := by
  rcases hx with ⟨⟨s, hs⟩, rfl⟩ | ⟨s, rfl⟩
  · rcases s with _ | s
    · rw [G.mid_zero_outNeighborSet]
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact Or.inl (Or.inl (Set.mem_singleton y))
      · exact Or.inl (Or.inr ⟨⟨0, by omega⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨⟨1, by omega⟩, rfl⟩)
    · rw [G.mid_succ_outNeighborSet s hs]
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact Or.inl (Or.inl (Set.mem_singleton y))
      · exact Or.inr (Or.inr ⟨⟨s, by omega⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨⟨s + 2, by omega⟩, rfl⟩)
  · rw [G.out_outNeighborSet s]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact Or.inr (Or.inl ⟨s, rfl⟩)

/-- **Stagewise Lemma 1**: under any majority $2$-coloring `φ : V → Fin 2`
of `H`, the stage-$s$ output vertex `G.out s` is colored true if and only if at least one of the
first `s + 2` inputs `u 0, ..., u (s + 1)` is colored true. -/
theorem colorTrue_out_iff (G : ValidOrGadget H T u) {φ : V → Fin 2}
    (hφ : H.IsMajorityColoring φ) (s : Fin (n + 1)) :
    colorTrue φ T (G.out s) ↔
      ∃ r : Fin (n + 2), r.1 ≤ s.1 + 1 ∧ colorTrue φ T (u r) := by
  rcases s with ⟨s, hs⟩
  induction s with
  | zero =>
    have hbase := colorTrue_base_or_gadget hφ G.u_zero_ne_T G.u_one_ne_T G.u_zero_ne_u_one
      G.mid_zero_outNeighborSet (G.out_outNeighborSet ⟨0, hs⟩)
    rw [hbase]
    constructor
    · rintro (h0 | h1)
      · exact ⟨⟨0, by omega⟩, Nat.zero_le _, h0⟩
      · exact ⟨⟨1, by omega⟩, le_rfl, h1⟩
    · rintro ⟨⟨r, hr⟩, hrle, hcol⟩
      change r ≤ 0 + 1 at hrle
      have hr01 : r = 0 ∨ r = 1 := by omega
      rcases hr01 with rfl | rfl
      · exact Or.inl hcol
      · exact Or.inr hcol
  | succ s ih =>
    have hs_prev : s < n + 1 := by omega
    have hstep := colorTrue_base_or_gadget hφ (G.out_ne_T s hs) (G.u_succ_ne_T s hs)
      (G.out_ne_u_succ s hs) (G.mid_succ_outNeighborSet s hs) (G.out_outNeighborSet ⟨s + 1, hs⟩)
    rw [hstep, ih hs_prev]
    constructor
    · rintro (⟨⟨r, hr⟩, hrle, hcol⟩ | hlast)
      · change r ≤ s + 1 at hrle
        exact ⟨⟨r, hr⟩, show r ≤ (s + 1) + 1 by omega, hcol⟩
      · exact ⟨⟨s + 2, by omega⟩, le_rfl, hlast⟩
    · rintro ⟨⟨r, hr⟩, hrle, hcol⟩
      change r ≤ (s + 1) + 1 at hrle
      by_cases hlt : r ≤ s + 1
      · exact Or.inl ⟨⟨r, hr⟩, hlt, hcol⟩
      · have heq : r = s + 2 := by omega
        subst heq
        exact Or.inr hcol

/-- **Lemma 1**: given a digraph `H = (V, E)` of any cardinality, any
majority $2$-coloring `φ : V → Fin 2` of `H`, and any valid $\mathrm{OR}^T(u_0, \dots, u_{n+1})$
gadget `G` in `H` with output vertex `o = G.output`,
$$\phi^T(u_0) \lor \dots \lor \phi^T(u_{n+1}) \iff \phi^T(o).$$ -/
theorem colorTrue_output_iff (G : ValidOrGadget H T u) {φ : V → Fin 2}
    (hφ : H.IsMajorityColoring φ) :
    colorTrue φ T G.output ↔ ∃ r : Fin (n + 2), colorTrue φ T (u r) := by
  rw [output_def, G.colorTrue_out_iff hφ ⟨n, Nat.lt_succ_self n⟩]
  constructor
  · rintro ⟨r, _, hcol⟩
    exact ⟨r, hcol⟩
  · rintro ⟨⟨r, hr⟩, hcol⟩
    exact ⟨⟨r, hr⟩, show r ≤ n + 1 by omega, hcol⟩

end ValidOrGadget

end ChainedOrGadget

section TopologicalRankAndStandalone

/-- Internal topological rank $\sigma(m_s) = 2(n - s) + 1$ assigned to the $s$-th intermediate
vertex of an $(n + 1)$-stage OR gadget in the proof of Theorem 3. -/
def orGadgetMidRank (n : ℕ) (s : Fin (n + 1)) : ℕ :=
  2 * (n - s.1) + 1

/-- Definitional unfolding of `orGadgetMidRank`. -/
lemma orGadgetMidRank_def (n : ℕ) (s : Fin (n + 1)) :
    orGadgetMidRank n s = 2 * (n - s.1) + 1 := rfl

/-- Internal topological rank $\sigma(o_s) = 2(n - s)$ assigned to the $s$-th stage-output vertex of
an $(n + 1)$-stage OR gadget in the proof of Theorem 3. -/
def orGadgetOutRank (n : ℕ) (s : Fin (n + 1)) : ℕ :=
  2 * (n - s.1)

/-- Definitional unfolding of `orGadgetOutRank`. -/
lemma orGadgetOutRank_def (n : ℕ) (s : Fin (n + 1)) :
    orGadgetOutRank n s = 2 * (n - s.1) := rfl

/-- Along the internal edge `out s → mid s`, the topological rank strictly increases:
`orGadgetOutRank n s < orGadgetMidRank n s`. -/
theorem orGadgetOutRank_lt_orGadgetMidRank (n : ℕ) (s : Fin (n + 1)) :
    orGadgetOutRank n s < orGadgetMidRank n s := by
  dsimp [orGadgetOutRank, orGadgetMidRank]
  omega

/-- Along the internal chaining edge `mid (s + 1) → out s`, the topological rank strictly increases:
`orGadgetMidRank n ⟨s + 1, hs⟩ < orGadgetOutRank n ⟨s, _⟩`. -/
theorem orGadgetMidRank_succ_lt_orGadgetOutRank (n : ℕ) (s : ℕ) (hs : s + 1 < n + 1) :
    orGadgetMidRank n ⟨s + 1, hs⟩ < orGadgetOutRank n ⟨s, by omega⟩ := by
  dsimp [orGadgetOutRank, orGadgetMidRank]
  omega

/-- Vertex type of the standalone $(n + 2)$-input $\mathrm{OR}^T(u_0, \dots, u_{n+1})$ gadget
digraph (Figure 1). -/
inductive StandaloneOrGadgetVertex (n : ℕ) : Type
  | T : StandaloneOrGadgetVertex n
  | input (r : Fin (n + 2)) : StandaloneOrGadgetVertex n
  | mid (s : Fin (n + 1)) : StandaloneOrGadgetVertex n
  | out (s : Fin (n + 1)) : StandaloneOrGadgetVertex n
  deriving DecidableEq

/-- Adjacency predicate of the standalone $(n + 2)$-input $\mathrm{OR}^T(u_0, \dots, u_{n+1})$
gadget digraph. -/
def standaloneOrGadgetAdj (n : ℕ) :
    StandaloneOrGadgetVertex n → StandaloneOrGadgetVertex n → Prop
  | .out s, .mid s' => s = s'
  | .mid _, .T => True
  | .mid s, .input r => (s.1 = 0 ∧ (r.1 = 0 ∨ r.1 = 1)) ∨ r.1 = s.1 + 1
  | .mid s, .out s' => s.1 = s'.1 + 1
  | _, _ => False

/-- The standalone $(n + 2)$-input $\mathrm{OR}^T(u_0, \dots, u_{n+1})$ gadget digraph. -/
def standaloneOrGadgetDigraph (n : ℕ) : Digraph (StandaloneOrGadgetVertex n) where
  Adj := standaloneOrGadgetAdj n

/-- Definitional unfolding of `standaloneOrGadgetDigraph`. -/
lemma standaloneOrGadgetDigraph_def (n : ℕ) :
    standaloneOrGadgetDigraph n = ⟨standaloneOrGadgetAdj n⟩ := rfl

/-- Full topological numbering $\sigma : V(\mathrm{OR}^T(u_0, \dots, u_{n+1})) \to \mathbb{N}$ of
the standalone OR gadget digraph. -/
def standaloneOrGadgetRank (n : ℕ) : StandaloneOrGadgetVertex n → ℕ
  | .out s => orGadgetOutRank n s
  | .mid s => orGadgetMidRank n s
  | .input r => 2 * n + 2 + r.1
  | .T => 3 * n + 5

/-- Every directed edge of `standaloneOrGadgetDigraph n` strictly increases
`standaloneOrGadgetRank n`. -/
theorem standaloneOrGadgetRank_lt_of_adj {n : ℕ} {x y : StandaloneOrGadgetVertex n}
    (h : (standaloneOrGadgetDigraph n).Adj x y) :
    standaloneOrGadgetRank n x < standaloneOrGadgetRank n y := by
  cases x <;> cases y <;> simp only [standaloneOrGadgetDigraph, standaloneOrGadgetAdj] at h
  · dsimp [standaloneOrGadgetRank, orGadgetMidRank]
    omega
  · dsimp [standaloneOrGadgetRank, orGadgetMidRank]
    omega
  · dsimp [standaloneOrGadgetRank, orGadgetMidRank, orGadgetOutRank]
    omega
  · subst h
    exact orGadgetOutRank_lt_orGadgetMidRank n _

/-- Every standalone $\mathrm{OR}^T(u_0, \dots, u_{n+1})$ gadget digraph is acyclic. -/
theorem standaloneOrGadgetDigraph_isAcyclic (n : ℕ) :
    (standaloneOrGadgetDigraph n).IsAcyclic := by
  have hlt : ∀ {x y : StandaloneOrGadgetVertex n},
      Relation.TransGen (standaloneOrGadgetDigraph n).Adj x y →
        standaloneOrGadgetRank n x < standaloneOrGadgetRank n y := by
    intro x y hxy
    induction hxy with
    | single h => exact standaloneOrGadgetRank_lt_of_adj h
    | tail _ hbc ih => exact ih.trans (standaloneOrGadgetRank_lt_of_adj hbc)
  intro v hv
  exact Nat.lt_irrefl _ (hlt hv)

/-- The standalone $\mathrm{OR}^T(u_0, \dots, u_{n+1})$ gadget digraph canonically instantiates
`ValidOrGadget` for every $n \in \mathbb{N}$. -/
def standaloneValidOrGadget (n : ℕ) :
    ValidOrGadget (standaloneOrGadgetDigraph n) .T (StandaloneOrGadgetVertex.input (n := n)) where
  mid := .mid
  out := .out
  out_outNeighborSet s := by
    ext x
    cases x <;> simp [Digraph.mem_outNeighborSet_iff, standaloneOrGadgetDigraph,
      standaloneOrGadgetAdj, eq_comm]
  mid_zero_outNeighborSet := by
    ext x
    cases x with
    | T =>
      simp [Digraph.mem_outNeighborSet_iff, standaloneOrGadgetDigraph, standaloneOrGadgetAdj]
    | input r =>
      rcases r with ⟨r, hr⟩
      simp [Digraph.mem_outNeighborSet_iff, standaloneOrGadgetDigraph, standaloneOrGadgetAdj]
    | mid s =>
      simp [Digraph.mem_outNeighborSet_iff, standaloneOrGadgetDigraph, standaloneOrGadgetAdj]
    | out s =>
      simp [Digraph.mem_outNeighborSet_iff, standaloneOrGadgetDigraph, standaloneOrGadgetAdj]
  u_zero_ne_T := by rintro ⟨⟩
  u_one_ne_T := by rintro ⟨⟩
  u_zero_ne_u_one h := by
    have : (0 : ℕ) = 1 := congrArg Fin.val (StandaloneOrGadgetVertex.input.inj h)
    omega
  mid_succ_outNeighborSet s hs := by
    ext x
    cases x with
    | T =>
      simp [Digraph.mem_outNeighborSet_iff, standaloneOrGadgetDigraph, standaloneOrGadgetAdj]
    | input r =>
      rcases r with ⟨r, hr⟩
      simp [Digraph.mem_outNeighborSet_iff, standaloneOrGadgetDigraph, standaloneOrGadgetAdj]
    | mid s' =>
      simp [Digraph.mem_outNeighborSet_iff, standaloneOrGadgetDigraph, standaloneOrGadgetAdj]
    | out s' =>
      rcases s' with ⟨s', hs'⟩
      simp [Digraph.mem_outNeighborSet_iff, standaloneOrGadgetDigraph, standaloneOrGadgetAdj]
      omega
  out_ne_T _ _ := by rintro ⟨⟩
  u_succ_ne_T _ _ := by rintro ⟨⟩
  out_ne_u_succ _ _ := by rintro ⟨⟩

private theorem fin2_one_sub_ne (c : Fin 2) : 1 - c ≠ c := by
  revert c; decide

private theorem ncard_same_le_diff_of_outNeighborSet_eq_triple {V : Type*} {D : Digraph V}
    {φ : V → Fin 2} {v a b c : V} (hout : D.outNeighborSet v = {a, b, c})
    (hab : a ≠ b) (ha : φ a ≠ φ v) (hb : φ b ≠ φ v) :
    (D.sameColorOutNeighborSet φ v).ncard ≤ (D.diffColorOutNeighborSet φ v).ncard := by
  have hfin : (D.outNeighborSet v).Finite := by
    rw [hout]; exact ((Set.finite_singleton c).insert b).insert a
  have hfs : (D.sameColorOutNeighborSet φ v).Finite :=
    hfin.subset (D.sameColorOutNeighborSet_subset_outNeighborSet φ v)
  have hfd : (D.diffColorOutNeighborSet φ v).Finite :=
    hfin.subset (D.diffColorOutNeighborSet_subset_outNeighborSet φ v)
  have hsum : (D.sameColorOutNeighborSet φ v).ncard + (D.diffColorOutNeighborSet φ v).ncard =
      (D.outNeighborSet v).ncard := by
    rw [← Set.ncard_union_eq (D.disjoint_sameColorOutNeighborSet_diffColorOutNeighborSet φ v)
      hfs hfd, D.sameColorOutNeighborSet_union_diffColorOutNeighborSet φ v]
  have hcard3 : (D.outNeighborSet v).ncard ≤ 3 := by
    rw [hout]
    exact (Set.ncard_insert_le a _).trans
      (Nat.add_le_add_right ((Set.ncard_insert_le b _).trans (by rw [Set.ncard_singleton])) 1)
  have hpair : ({a, b} : Set V) ⊆ D.diffColorOutNeighborSet φ v := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ⟨by rw [← mem_outNeighborSet_iff, hout]; simp, ha⟩
    · rw [Set.mem_singleton_iff] at hx; subst hx
      exact ⟨by rw [← mem_outNeighborSet_iff, hout]; simp, hb⟩
  have h2 : 2 ≤ (D.diffColorOutNeighborSet φ v).ncard := by
    have h := Set.ncard_le_ncard hpair hfd
    rwa [Set.ncard_pair hab] at h
  omega

/-- Explicit $2$-coloring of `standaloneOrGadgetDigraph n` extending any prescribed colors `cT` on
`T` and `cIn` on the input vertices `input r`. -/
def standaloneOrGadgetColoring (n : ℕ) (cT : Fin 2) (cIn : Fin (n + 2) → Fin 2) :
    StandaloneOrGadgetVertex n → Fin 2
  | .T => cT
  | .input r => cIn r
  | .out s => if ∃ r : Fin (n + 2), r.1 ≤ s.1 + 1 ∧ cIn r = cT then cT else 1 - cT
  | .mid s => if ∃ r : Fin (n + 2), r.1 ≤ s.1 + 1 ∧ cIn r = cT then 1 - cT else cT

/-- `standaloneOrGadgetColoring` assigns color `cT` to the reference vertex `.T`. -/
@[simp] theorem standaloneOrGadgetColoring_T (n : ℕ) (cT : Fin 2) (cIn : Fin (n + 2) → Fin 2) :
    standaloneOrGadgetColoring n cT cIn .T = cT := rfl

/-- `standaloneOrGadgetColoring` assigns color `cIn r` to each input vertex `.input r`. -/
@[simp] theorem standaloneOrGadgetColoring_input (n : ℕ) (cT : Fin 2) (cIn : Fin (n + 2) → Fin 2)
    (r : Fin (n + 2)) :
    standaloneOrGadgetColoring n cT cIn (.input r) = cIn r := rfl

/-- **Non-vacuity of Lemma 1 (`ValidOrGadget`)**: for every $n \in \mathbb{N}$ and every
precoloring `cT : Fin 2` of `T` and `cIn : Fin (n + 2) → Fin 2` of the inputs,
`standaloneOrGadgetColoring n cT cIn` is a majority $2$-coloring of `standaloneOrGadgetDigraph n`
matching `cT` on `.T` and `cIn` on `.input`. -/
theorem isMajorityColoring_standaloneOrGadgetColoring (n : ℕ) (cT : Fin 2)
    (cIn : Fin (n + 2) → Fin 2) :
    (standaloneOrGadgetDigraph n).IsMajorityColoring (standaloneOrGadgetColoring n cT cIn) := by
  let G := standaloneValidOrGadget n
  refine Digraph.isMajorityColoring_of_forall_ncard_le ?_ ?_
  · intro x
    cases x with
    | T =>
      have h : (standaloneOrGadgetDigraph n).outNeighborSet .T = ∅ := by
        ext y; cases y <;> simp [Digraph.mem_outNeighborSet_iff, standaloneOrGadgetDigraph,
          standaloneOrGadgetAdj]
      rw [h]; exact Set.finite_empty
    | input r =>
      have h : (standaloneOrGadgetDigraph n).outNeighborSet (.input r) = ∅ := by
        ext y; cases y <;> simp [Digraph.mem_outNeighborSet_iff, standaloneOrGadgetDigraph,
          standaloneOrGadgetAdj]
      rw [h]; exact Set.finite_empty
    | out s =>
      have h : (standaloneOrGadgetDigraph n).outNeighborSet (.out s) = {.mid s} :=
        G.out_outNeighborSet s
      rw [h]; exact Set.finite_singleton _
    | mid s =>
      rcases s with ⟨s, hs⟩
      rcases s with _ | s
      · have h : (standaloneOrGadgetDigraph n).outNeighborSet (.mid ⟨0, hs⟩) =
            {.T, .input ⟨0, by omega⟩, .input ⟨1, by omega⟩} := G.mid_zero_outNeighborSet
        rw [h]; exact ((Set.finite_singleton _).insert _).insert _
      · have h : (standaloneOrGadgetDigraph n).outNeighborSet (.mid ⟨s + 1, hs⟩) =
            {.T, .out ⟨s, by omega⟩, .input ⟨s + 2, by omega⟩} := G.mid_succ_outNeighborSet s hs
        rw [h]; exact ((Set.finite_singleton _).insert _).insert _
  · intro x
    cases x with
    | T =>
      have h : (standaloneOrGadgetDigraph n).sameColorOutNeighborSet
          (standaloneOrGadgetColoring n cT cIn) .T = ∅ := by
        ext y; cases y <;> simp [Digraph.mem_sameColorOutNeighborSet_iff,
          standaloneOrGadgetDigraph, standaloneOrGadgetAdj]
      rw [h, Set.ncard_empty]; exact Nat.zero_le _
    | input r =>
      have h : (standaloneOrGadgetDigraph n).sameColorOutNeighborSet
          (standaloneOrGadgetColoring n cT cIn) (.input r) = ∅ := by
        ext y; cases y <;> simp [Digraph.mem_sameColorOutNeighborSet_iff,
          standaloneOrGadgetDigraph, standaloneOrGadgetAdj]
      rw [h, Set.ncard_empty]; exact Nat.zero_le _
    | out s =>
      have hne : standaloneOrGadgetColoring n cT cIn (.mid s) ≠
          standaloneOrGadgetColoring n cT cIn (.out s) := by
        dsimp [standaloneOrGadgetColoring]
        split_ifs
        · exact fin2_one_sub_ne cT
        · exact (fin2_one_sub_ne cT).symm
      have hout : (standaloneOrGadgetDigraph n).outNeighborSet (.out s) = {.mid s} :=
        G.out_outNeighborSet s
      have hs : (standaloneOrGadgetDigraph n).sameColorOutNeighborSet
          (standaloneOrGadgetColoring n cT cIn) (.out s) = ∅ := by
        ext y
        simp only [Digraph.mem_sameColorOutNeighborSet_iff, ← Digraph.mem_outNeighborSet_iff,
          hout, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
        rintro rfl
        exact hne
      rw [hs, Set.ncard_empty]; exact Nat.zero_le _
    | mid s =>
      rcases s with ⟨s, hs⟩
      rcases s with _ | s
      · have hout : (standaloneOrGadgetDigraph n).outNeighborSet (.mid ⟨0, hs⟩) =
            {.T, .input ⟨0, by omega⟩, .input ⟨1, by omega⟩} := G.mid_zero_outNeighborSet
        by_cases h : ∃ r : Fin (n + 2), r.1 ≤ 0 + 1 ∧ cIn r = cT
        · have hmid : standaloneOrGadgetColoring n cT cIn (.mid ⟨0, hs⟩) = 1 - cT := by
            dsimp [standaloneOrGadgetColoring]; exact ite_eq_left h
          rcases h with ⟨⟨r, hr⟩, hrle, hcol⟩
          change r ≤ 0 + 1 at hrle
          have hr01 : r = 0 ∨ r = 1 := by omega
          rcases hr01 with rfl | rfl
          · exact ncard_same_le_diff_of_outNeighborSet_eq_triple hout G.u_zero_ne_T.symm
              (by rw [hmid]; exact (fin2_one_sub_ne cT).symm)
              (by rw [hmid]; change cIn ⟨0, hr⟩ ≠ 1 - cT; rw [hcol]
                  exact (fin2_one_sub_ne cT).symm)
          · have hout' : (standaloneOrGadgetDigraph n).outNeighborSet (.mid ⟨0, hs⟩) =
                {.T, .input ⟨1, by omega⟩, .input ⟨0, by omega⟩} := by
              rw [hout]; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            exact ncard_same_le_diff_of_outNeighborSet_eq_triple hout' G.u_one_ne_T.symm
              (by rw [hmid]; exact (fin2_one_sub_ne cT).symm)
              (by rw [hmid]; change cIn ⟨1, hr⟩ ≠ 1 - cT; rw [hcol]
                  exact (fin2_one_sub_ne cT).symm)
        · have hmid : standaloneOrGadgetColoring n cT cIn (.mid ⟨0, hs⟩) = cT := by
            dsimp [standaloneOrGadgetColoring]; exact ite_eq_right h
          have h0 : cIn ⟨0, by omega⟩ ≠ cT := fun hc ↦ h ⟨⟨0, by omega⟩, Nat.zero_le _, hc⟩
          have h1 : cIn ⟨1, by omega⟩ ≠ cT := fun hc ↦ h ⟨⟨1, by omega⟩, le_rfl, hc⟩
          have hout' : (standaloneOrGadgetDigraph n).outNeighborSet (.mid ⟨0, hs⟩) =
              {.input ⟨0, by omega⟩, .input ⟨1, by omega⟩, .T} := by
            rw [hout]; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          exact ncard_same_le_diff_of_outNeighborSet_eq_triple hout' G.u_zero_ne_u_one
            (by rw [hmid]; exact h0) (by rw [hmid]; exact h1)
      · have hout : (standaloneOrGadgetDigraph n).outNeighborSet (.mid ⟨s + 1, hs⟩) =
            {.T, .out ⟨s, by omega⟩, .input ⟨s + 2, by omega⟩} := G.mid_succ_outNeighborSet s hs
        by_cases h : ∃ r : Fin (n + 2), r.1 ≤ (s + 1) + 1 ∧ cIn r = cT
        · have hmid : standaloneOrGadgetColoring n cT cIn (.mid ⟨s + 1, hs⟩) = 1 - cT := by
            dsimp [standaloneOrGadgetColoring]; exact ite_eq_left h
          by_cases hprev : ∃ r : Fin (n + 2), r.1 ≤ s + 1 ∧ cIn r = cT
          · have hout_prev : standaloneOrGadgetColoring n cT cIn (.out ⟨s, by omega⟩) = cT := by
              dsimp [standaloneOrGadgetColoring]; exact ite_eq_left hprev
            exact ncard_same_le_diff_of_outNeighborSet_eq_triple hout (G.out_ne_T s hs).symm
              (by rw [hmid]; exact (fin2_one_sub_ne cT).symm)
              (by rw [hmid, hout_prev]; exact (fin2_one_sub_ne cT).symm)
          · have hlast : cIn ⟨s + 2, by omega⟩ = cT := by
              rcases h with ⟨⟨r, hr⟩, hrle, hcol⟩
              change r ≤ (s + 1) + 1 at hrle
              by_cases hlt : r ≤ s + 1
              · exact False.elim (hprev ⟨⟨r, hr⟩, hlt, hcol⟩)
              · have heq : r = s + 2 := by omega
                subst heq; exact hcol
            have hout' : (standaloneOrGadgetDigraph n).outNeighborSet (.mid ⟨s + 1, hs⟩) =
                {.T, .input ⟨s + 2, by omega⟩, .out ⟨s, by omega⟩} := by
              rw [hout]; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            exact ncard_same_le_diff_of_outNeighborSet_eq_triple hout' (G.u_succ_ne_T s hs).symm
              (by rw [hmid]; exact (fin2_one_sub_ne cT).symm)
              (by rw [hmid]; dsimp [standaloneOrGadgetColoring]; rw [hlast]
                  exact (fin2_one_sub_ne cT).symm)
        · have hmid : standaloneOrGadgetColoring n cT cIn (.mid ⟨s + 1, hs⟩) = cT := by
            dsimp [standaloneOrGadgetColoring]; exact ite_eq_right h
          have hprev : ¬ ∃ r : Fin (n + 2), r.1 ≤ s + 1 ∧ cIn r = cT := by
            rintro ⟨r, hrle, hcol⟩; exact h ⟨r, by omega, hcol⟩
          have hout_prev : standaloneOrGadgetColoring n cT cIn (.out ⟨s, by omega⟩) = 1 - cT := by
            dsimp [standaloneOrGadgetColoring]; exact ite_eq_right hprev
          have hlast : cIn ⟨s + 2, by omega⟩ ≠ cT :=
            fun hc ↦ h ⟨⟨s + 2, by omega⟩, le_rfl, hc⟩
          have hout' : (standaloneOrGadgetDigraph n).outNeighborSet (.mid ⟨s + 1, hs⟩) =
              {.out ⟨s, by omega⟩, .input ⟨s + 2, by omega⟩, .T} := by
            rw [hout]; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          exact ncard_same_le_diff_of_outNeighborSet_eq_triple hout' (G.out_ne_u_succ s hs)
            (by rw [hmid, hout_prev]; exact fin2_one_sub_ne cT) (by rw [hmid]; exact hlast)

/-- Every standalone $\mathrm{OR}^T(u_0, \dots, u_{n+1})$ gadget digraph is majority
$2$-colorable. -/
theorem standaloneOrGadgetDigraph_isMajorityColorable_two (n : ℕ) :
    (standaloneOrGadgetDigraph n).IsMajorityColorable 2 :=
  ⟨standaloneOrGadgetColoring n 0 (fun _ ↦ 0),
    isMajorityColoring_standaloneOrGadgetColoring n 0 (fun _ ↦ 0)⟩

end TopologicalRankAndStandalone

end Papers.arxiv_2406_04189
