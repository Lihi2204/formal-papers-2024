module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ted Dobson, Gregory Robson, "On the BCI
   Problem", arXiv:2411.07652, https://arxiv.org/abs/2411.07652. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07652.SemidirectReduction
public import Papers.arxiv_2411_07652.ConnectedCriteria
public import Papers.arxiv_2411_07652.DisconnectedCriteria

import Mathlib.GroupTheory.OrderOfElement

/-!
# Canonical Double Covers and Graph Stability for Haar Graphs

This module formalizes Problem 2.9 and the canonical-double-cover and stability definitions of
Section 5 (Definitions 5.1–5.3 and Problem 5.4) of Dobson and Robson ("On the BCI Problem",
arXiv:2411.07652v1) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2411.07652».HasNormalizingBipartitionSwap`,
  `Papers.«arxiv-2411.07652».ExistsVertexTransitiveHaarWithoutNormalizingSwap`,
  `Papers.«arxiv-2411.07652».hasNormalizingBipartitionSwap_of_commGroup`:
  normalizing bipartition swaps for Haar graphs and the abelian existence theorem.
* `Papers.«arxiv-2411.07652».canonicalDoubleCover`,
  `Papers.«arxiv-2411.07652».canonicalDoubleCoverIsoBipartiteDoubleCover`,
  `Papers.«arxiv-2411.07652».haarGraph_eq_canonicalDoubleCover_mulCayley`:
  canonical double cover on `ZMod 2 × V` and isomorphism with `SimpleGraph.bipartiteDoubleCover`.
* `Papers.«arxiv-2411.07652».IsUnstableGraph`,
  `Papers.«arxiv-2411.07652».IsNontriviallyUnstableGraph`,
  `Papers.«arxiv-2411.07652».IsTriviallyUnstableGraph`,
  `Papers.«arxiv-2411.07652».isUnstableGraph_of_not_connected`,
  `Papers.«arxiv-2411.07652».isUnstableGraph_of_hasTwins`,
  `Papers.«arxiv-2411.07652».isUnstableGraph_of_isBipartite_of_nontrivial_aut`,
  `Papers.«arxiv-2411.07652».isUnstableGraph_of_connected_of_isBipartite_iff`,
  `Papers.«arxiv-2411.07652».l1158_asymmetric_bipartite_isStable_counterexample`:
  graph instability predicates, trivial-instability criteria, and exact bipartite characterization.
* `Papers.«arxiv-2411.07652».IsWeaklyConnectedDigraph`,
  `Papers.«arxiv-2411.07652».IsBipartiteDigraph`,
  `Papers.«arxiv-2411.07652».IsUnstableCayley`,
  `Papers.«arxiv-2411.07652».IsNontriviallyUnstableCayley`,
  `Papers.«arxiv-2411.07652».isWeaklyConnectedDigraph_cayley_iff_mulCayley_connected`,
  `Papers.«arxiv-2411.07652».isBipartiteDigraph_cayley_iff_mulCayley_isBipartite`,
  `Papers.«arxiv-2411.07652».isWeaklyConnected_and_not_isBipartite_of_haarGraph_connected`:
  instability and nontrivial instability for abelian Cayley digraphs.

## Source correspondence

* `main.tex` (arXiv:2411.07652v1):
  * Section 2, Problem 2.9 (L275–279):
    `HasNormalizingBipartitionSwap`, `ExistsVertexTransitiveHaarWithoutNormalizingSwap`,
    `hasNormalizingBipartitionSwap_of_commGroup`.
  * Section 5, Definition 5.1 & L1156 (L1152–1156):
    `canonicalDoubleCover`, `canonicalDoubleCoverIsoBipartiteDoubleCover`,
    `haarGraph_eq_canonicalDoubleCover_mulCayley`.
  * Section 5, L1158 & Definition 5.2 (L1158–1162):
    `IsUnstableGraph`, `IsNontriviallyUnstableGraph`, `IsTriviallyUnstableGraph`,
    `isUnstableGraph_of_not_connected`, `isUnstableGraph_of_hasTwins`,
    `isUnstableGraph_of_isBipartite_of_nontrivial_aut`,
    `isUnstableGraph_mulCayley_of_isBipartite`,
    `l1158_asymmetric_bipartite_isStable_counterexample`.
  * Section 5, Definition 5.3 & Problem 5.4 (L1166–1174):
    `IsWeaklyConnectedDigraph`, `IsBipartiteDigraph`, `IsUnstableCayley`,
    `IsNontriviallyUnstableCayley`, `isWeaklyConnectedDigraph_cayley_iff_mulCayley_connected`,
    `isBipartiteDigraph_cayley_iff_mulCayley_isBipartite`,
    `isWeaklyConnected_and_not_isBipartite_of_haarGraph_connected`.
-/

@[expose] public section

namespace Papers.arxiv_2411_07652

open scoped Pointwise

/-! ### 1. Normalizing Bipartition Swaps for Haar Graphs -/

section NormalizingBipartitionSwap

/-- Predicate that `haarGraph G S` admits an automorphism interchanging `haarPart G 0` and
`haarPart G 1` while normalizing `haarLeftRegSubgroup G`. -/
def HasNormalizingBipartitionSwap (G : Type*) [Group G] (S : Set G) : Prop :=
  ∃ φ ∈ graphAutPermSubgroup (haarGraph G S),
    φ ∈ Subgroup.normalizer (haarLeftRegSubgroup G : Set (Equiv.Perm (ZMod 2 × G))) ∧
      (φ : ZMod 2 × G → ZMod 2 × G) '' haarPart G 0 = haarPart G 1 ∧
      (φ : ZMod 2 × G → ZMod 2 × G) '' haarPart G 1 = haarPart G 0

/-- Definitional unfolding of `HasNormalizingBipartitionSwap`. -/
lemma hasNormalizingBipartitionSwap_def (G : Type*) [Group G] (S : Set G) :
    HasNormalizingBipartitionSwap G S =
      ∃ φ ∈ graphAutPermSubgroup (haarGraph G S),
        φ ∈ Subgroup.normalizer (haarLeftRegSubgroup G : Set (Equiv.Perm (ZMod 2 × G))) ∧
          (φ : ZMod 2 × G → ZMod 2 × G) '' haarPart G 0 = haarPart G 1 ∧
          (φ : ZMod 2 × G → ZMod 2 × G) '' haarPart G 1 = haarPart G 0 := rfl

/-- Characterization of `HasNormalizingBipartitionSwap`. -/
@[simp, grind =]
theorem hasNormalizingBipartitionSwap_iff {G : Type*} [Group G] {S : Set G} :
    HasNormalizingBipartitionSwap G S ↔
      ∃ φ ∈ graphAutPermSubgroup (haarGraph G S),
        φ ∈ Subgroup.normalizer (haarLeftRegSubgroup G : Set (Equiv.Perm (ZMod 2 × G))) ∧
          (φ : ZMod 2 × G → ZMod 2 × G) '' haarPart G 0 = haarPart G 1 ∧
          (φ : ZMod 2 × G → ZMod 2 × G) '' haarPart G 1 = haarPart G 0 := Iff.rfl

/-- Open existence question asking whether some group `G` and connection set `S : Set G` yield a
vertex-transitive Haar graph `haarGraph G S` without a normalizing bipartition-swapping
automorphism. -/
def ExistsVertexTransitiveHaarWithoutNormalizingSwap.{u} : Prop :=
  ∃ (G : Type u) (_ : Group G) (S : Set G),
    MulAction.IsPretransitive (graphAutPermSubgroup (haarGraph G S)) (ZMod 2 × G) ∧
      ¬ HasNormalizingBipartitionSwap G S

/-- Definitional unfolding of `ExistsVertexTransitiveHaarWithoutNormalizingSwap`. -/
lemma existsVertexTransitiveHaarWithoutNormalizingSwap_def.{u} :
    ExistsVertexTransitiveHaarWithoutNormalizingSwap.{u} =
      ∃ (G : Type u) (_ : Group G) (S : Set G),
        MulAction.IsPretransitive (graphAutPermSubgroup (haarGraph G S)) (ZMod 2 × G) ∧
          ¬ HasNormalizingBipartitionSwap G S := rfl

/-- Characterization of `ExistsVertexTransitiveHaarWithoutNormalizingSwap`. -/
@[simp, grind =]
theorem existsVertexTransitiveHaarWithoutNormalizingSwap_iff.{u} :
    ExistsVertexTransitiveHaarWithoutNormalizingSwap.{u} ↔
      ∃ (G : Type u) (_ : Group G) (S : Set G),
        MulAction.IsPretransitive (graphAutPermSubgroup (haarGraph G S)) (ZMod 2 × G) ∧
          ¬ HasNormalizingBipartitionSwap G S := Iff.rfl

/-- Every Haar graph of an abelian group admits a normalizing bipartition-swapping automorphism,
witnessed by `haarInvSwap A`. -/
theorem hasNormalizingBipartitionSwap_of_commGroup (A : Type*) [CommGroup A] (S : Set A) :
    HasNormalizingBipartitionSwap A S := by
  refine ⟨haarInvSwap A, ⟨haarInvSwapAut A S, rfl⟩, haarInvSwap_mem_normalizer A, ?_, ?_⟩
  · ext ⟨i, x⟩
    simp only [Set.mem_image, mem_haarPart_iff]
    refine ⟨?_, fun hi ↦ ⟨(0, x⁻¹), rfl, ?_⟩⟩
    · rintro ⟨⟨_, _⟩, rfl, h⟩; exact (congrArg Prod.fst h).symm.trans (zero_add 1)
    · subst hi; exact Prod.ext (zero_add 1) (inv_inv x)
  · ext ⟨i, x⟩
    simp only [Set.mem_image, mem_haarPart_iff]
    refine ⟨?_, fun hi ↦ ⟨(1, x⁻¹), rfl, ?_⟩⟩
    · rintro ⟨⟨_, _⟩, rfl, h⟩
      exact (congrArg Prod.fst h).symm.trans (by decide : (1 : ZMod 2) + 1 = 0)
    · subst hi; exact Prod.ext (by decide : (1 : ZMod 2) + 1 = 0) (inv_inv x)

end NormalizingBipartitionSwap

/-! ### 2. Canonical Double Covers and Graph Stability -/

section CanonicalDoubleCoverAndStability

/-- The canonical double cover of a simple graph `Γ : SimpleGraph V` on vertex set `ZMod 2 × V`,
with edges between `(0, v)` and `(1, w)` whenever `Γ.Adj v w`. -/
def canonicalDoubleCover {V : Type*} (Γ : SimpleGraph V) : SimpleGraph (ZMod 2 × V) where
  Adj p q := (p.1 = 0 ∧ q.1 = 1 ∧ Γ.Adj p.2 q.2) ∨ (p.1 = 1 ∧ q.1 = 0 ∧ Γ.Adj q.2 p.2)
  symm.symm := by
    rintro p q (⟨h0, h1, hadj⟩ | ⟨h1, h0, hadj⟩)
    · exact Or.inr ⟨h1, h0, hadj⟩
    · exact Or.inl ⟨h0, h1, hadj⟩
  loopless.irrefl := by
    rintro ⟨_, _⟩ (⟨h0, h1, _⟩ | ⟨h1, h0, _⟩) <;> exact zero_ne_one (h0.symm.trans h1)

/-- Definitional unfolding of `canonicalDoubleCover`. -/
lemma canonicalDoubleCover_def {V : Type*} (Γ : SimpleGraph V) :
    (canonicalDoubleCover Γ).Adj = fun p q ↦
      (p.1 = 0 ∧ q.1 = 1 ∧ Γ.Adj p.2 q.2) ∨ (p.1 = 1 ∧ q.1 = 0 ∧ Γ.Adj q.2 p.2) := rfl

/-- Adjacency characterization for `canonicalDoubleCover Γ`. -/
@[simp, grind =]
theorem canonicalDoubleCover_adj {V : Type*} (Γ : SimpleGraph V) (p q : ZMod 2 × V) :
    (canonicalDoubleCover Γ).Adj p q ↔
      (p.1 = 0 ∧ q.1 = 1 ∧ Γ.Adj p.2 q.2) ∨ (p.1 = 1 ∧ q.1 = 0 ∧ Γ.Adj q.2 p.2) := Iff.rfl

/-- Adjacency between `(0, v)` and `(1, w)` in `canonicalDoubleCover Γ`. -/
theorem canonicalDoubleCover_adj_zero_one {V : Type*} (Γ : SimpleGraph V) (v w : V) :
    (canonicalDoubleCover Γ).Adj (0, v) (1, w) ↔ Γ.Adj v w := by simp [zero_ne_one]

/-- Adjacency between `(1, v)` and `(0, w)` in `canonicalDoubleCover Γ`. -/
theorem canonicalDoubleCover_adj_one_zero {V : Type*} (Γ : SimpleGraph V) (v w : V) :
    (canonicalDoubleCover Γ).Adj (1, v) (0, w) ↔ Γ.Adj w v := by simp [one_ne_zero]

/-- No two vertices in the same fiber `{i} × V` are adjacent in `canonicalDoubleCover Γ`. -/
theorem canonicalDoubleCover_not_adj_same {V : Type*} (Γ : SimpleGraph V) (i : ZMod 2) (v w : V) :
    ¬ (canonicalDoubleCover Γ).Adj (i, v) (i, w) := by
  rintro (⟨h0, h1, _⟩ | ⟨h1, h0, _⟩) <;> exact zero_ne_one (h0.symm.trans h1)

/-- Canonical graph isomorphism between `canonicalDoubleCover Γ` on `ZMod 2 × V` and
`Γ.bipartiteDoubleCover` on `V ⊕ V` via `zmodTwoProdEquivSum V`. -/
def canonicalDoubleCoverIsoBipartiteDoubleCover {V : Type*} (Γ : SimpleGraph V) :
    canonicalDoubleCover Γ ≃g Γ.bipartiteDoubleCover where
  toEquiv := zmodTwoProdEquivSum V
  map_rel_iff' := by
    rintro ⟨i, v⟩ ⟨j, w⟩
    rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
    · exact ⟨False.elim, canonicalDoubleCover_not_adj_same Γ 0 v w⟩
    · exact (canonicalDoubleCover_adj_zero_one Γ v w).symm
    · change Γ.Adj v w ↔ (canonicalDoubleCover Γ).Adj (1, v) (0, w)
      rw [canonicalDoubleCover_adj_one_zero, Γ.adj_comm]
    · exact ⟨False.elim, canonicalDoubleCover_not_adj_same Γ 1 v w⟩

/-- Definitional unfolding of `canonicalDoubleCoverIsoBipartiteDoubleCover`. -/
lemma canonicalDoubleCoverIsoBipartiteDoubleCover_def {V : Type*} (Γ : SimpleGraph V) :
    (canonicalDoubleCoverIsoBipartiteDoubleCover Γ).toEquiv = zmodTwoProdEquivSum V := rfl

/-- Evaluation of `canonicalDoubleCoverIsoBipartiteDoubleCover` at `(0, v)`. -/
@[simp, grind =]
theorem canonicalDoubleCoverIsoBipartiteDoubleCover_zero {V : Type*} (Γ : SimpleGraph V) (v : V) :
    canonicalDoubleCoverIsoBipartiteDoubleCover Γ (0, v) = .inl v := rfl

/-- Evaluation of `canonicalDoubleCoverIsoBipartiteDoubleCover` at `(1, v)`. -/
@[simp, grind =]
theorem canonicalDoubleCoverIsoBipartiteDoubleCover_one {V : Type*} (Γ : SimpleGraph V) (v : V) :
    canonicalDoubleCoverIsoBipartiteDoubleCover Γ (1, v) = .inr v := rfl

/-- When `(1 : G) ∉ S` and `S⁻¹ = S`, `haarGraph G S` coincides with the canonical double cover of
the undirected Cayley graph `SimpleGraph.mulCayley S`. -/
theorem haarGraph_eq_canonicalDoubleCover_mulCayley {G : Type*} [Group G] {S : Set G}
    (h1 : (1 : G) ∉ S) (hinv : S⁻¹ = S) :
    haarGraph G S = canonicalDoubleCover (SimpleGraph.mulCayley S) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [haarGraph_adj, canonicalDoubleCover_adj, mulCayley_adj_of_loopless_symm h1 hinv]

/-- A simple graph `Γ` is **unstable** if it is not stable (`¬ Γ.IsStable`). -/
def IsUnstableGraph {V : Type*} (Γ : SimpleGraph V) : Prop := ¬ Γ.IsStable

/-- Definitional unfolding of `IsUnstableGraph`. -/
lemma isUnstableGraph_def {V : Type*} (Γ : SimpleGraph V) : IsUnstableGraph Γ = ¬ Γ.IsStable := rfl

/-- Characterization of `IsUnstableGraph`. -/
@[simp, grind =]
theorem isUnstableGraph_iff {V : Type*} {Γ : SimpleGraph V} :
    IsUnstableGraph Γ ↔ ¬ Γ.IsStable := Iff.rfl

/-- A simple graph `Γ` is **nontrivially unstable** if it is connected, non-bipartite, twin-free,
and unstable. -/
def IsNontriviallyUnstableGraph {V : Type*} (Γ : SimpleGraph V) : Prop :=
  Γ.Connected ∧ ¬ Γ.IsBipartite ∧ Γ.IsTwinFree ∧ ¬ Γ.IsStable

/-- Definitional unfolding of `IsNontriviallyUnstableGraph`. -/
lemma isNontriviallyUnstableGraph_def {V : Type*} (Γ : SimpleGraph V) :
    IsNontriviallyUnstableGraph Γ =
      (Γ.Connected ∧ ¬ Γ.IsBipartite ∧ Γ.IsTwinFree ∧ ¬ Γ.IsStable) := rfl

/-- Characterization of `IsNontriviallyUnstableGraph`. -/
@[simp, grind =]
theorem isNontriviallyUnstableGraph_iff {V : Type*} {Γ : SimpleGraph V} :
    IsNontriviallyUnstableGraph Γ ↔
      Γ.Connected ∧ ¬ Γ.IsBipartite ∧ Γ.IsTwinFree ∧ ¬ Γ.IsStable := Iff.rfl

/-- A simple graph `Γ` is **trivially unstable** if it is unstable without being nontrivially
unstable. -/
def IsTriviallyUnstableGraph {V : Type*} (Γ : SimpleGraph V) : Prop :=
  ¬ Γ.IsStable ∧ ¬ IsNontriviallyUnstableGraph Γ

/-- Definitional unfolding of `IsTriviallyUnstableGraph`. -/
lemma isTriviallyUnstableGraph_def {V : Type*} (Γ : SimpleGraph V) :
    IsTriviallyUnstableGraph Γ = (¬ Γ.IsStable ∧ ¬ IsNontriviallyUnstableGraph Γ) := rfl

/-- Characterization of `IsTriviallyUnstableGraph`. -/
@[simp, grind =]
theorem isTriviallyUnstableGraph_iff {V : Type*} {Γ : SimpleGraph V} :
    IsTriviallyUnstableGraph Γ ↔ ¬ Γ.IsStable ∧ ¬ IsNontriviallyUnstableGraph Γ := Iff.rfl

/-- On a nonempty vertex type, every disconnected simple graph is unstable. -/
theorem isUnstableGraph_of_not_connected {V : Type*} [Nonempty V] {Γ : SimpleGraph V}
    (h : ¬ Γ.Connected) : IsUnstableGraph Γ :=
  Γ.not_isStable_of_not_connected h

/-- Every simple graph with twins is unstable. -/
theorem isUnstableGraph_of_hasTwins {V : Type*} {Γ : SimpleGraph V} (h : Γ.HasTwins) :
    IsUnstableGraph Γ :=
  Γ.not_isStable_of_hasTwins h

private def bipCopyFlag {V : Type*} {Γ : SimpleGraph V} (col : Γ.Coloring (Fin 2)) :
    V ⊕ V → Bool
  | .inl x => decide (col x = 0)
  | .inr x => decide (col x ≠ 0)

private def bipToCopy {V : Type*} {Γ : SimpleGraph V} (col : Γ.Coloring (Fin 2))
    (b : Bool) (x : V) : V ⊕ V :=
  if b then (if col x = 0 then .inl x else .inr x)
  else (if col x = 0 then .inr x else .inl x)

private lemma bipCopy_reconstruct {V : Type*} {Γ : SimpleGraph V} (col : Γ.Coloring (Fin 2))
    (s : V ⊕ V) : bipToCopy col (bipCopyFlag col s) (Sum.elim id id s) = s := by
  rcases s with x | x <;> by_cases hx : col x = 0 <;> simp [bipCopyFlag, bipToCopy, hx]

private lemma bipCopyFlag_toCopy {V : Type*} {Γ : SimpleGraph V} (col : Γ.Coloring (Fin 2))
    (b : Bool) (x : V) : bipCopyFlag col (bipToCopy col b x) = b := by
  cases b <;> by_cases hx : col x = 0 <;> simp [bipCopyFlag, bipToCopy, hx]

private lemma sumElim_bipToCopy {V : Type*} {Γ : SimpleGraph V} (col : Γ.Coloring (Fin 2))
    (b : Bool) (x : V) : Sum.elim id id (bipToCopy col b x) = x := by
  cases b <;> by_cases hx : col x = 0 <;> simp [bipToCopy, hx]

private lemma fin_two_eq_zero_iff_ne_zero {a b : Fin 2} (hne : a ≠ b) : (a = 0) ↔ (b ≠ 0) := by
  fin_cases a <;> fin_cases b <;> simp_all

private lemma bipartiteDoubleCover_adj_iff_copy {V : Type*} {Γ : SimpleGraph V}
    (col : Γ.Coloring (Fin 2)) (s t : V ⊕ V) :
    Γ.bipartiteDoubleCover.Adj s t ↔
      bipCopyFlag col s = bipCopyFlag col t ∧ Γ.Adj (Sum.elim id id s) (Sum.elim id id t) := by
  rcases s with x | x <;> rcases t with y | y
  · change False ↔ (decide (col x = 0) = decide (col y = 0)) ∧ Γ.Adj x y
    refine ⟨False.elim, fun ⟨_, hadj⟩ ↦ ?_⟩
    have := fin_two_eq_zero_iff_ne_zero (col.valid hadj); by_cases hx : col x = 0 <;> simp_all
  · change Γ.Adj x y ↔ (decide (col x = 0) = decide (col y ≠ 0)) ∧ Γ.Adj x y
    refine ⟨fun hadj ↦ ⟨?_, hadj⟩, fun h ↦ h.2⟩
    have := fin_two_eq_zero_iff_ne_zero (col.valid hadj); by_cases hx : col x = 0 <;> simp_all
  · change Γ.Adj x y ↔ (decide (col x ≠ 0) = decide (col y = 0)) ∧ Γ.Adj x y
    refine ⟨fun hadj ↦ ⟨?_, hadj⟩, fun h ↦ h.2⟩
    have := fin_two_eq_zero_iff_ne_zero (col.valid hadj); by_cases hx : col x = 0 <;> simp_all
  · change False ↔ (decide (col x ≠ 0) = decide (col y ≠ 0)) ∧ Γ.Adj x y
    refine ⟨False.elim, fun ⟨_, hadj⟩ ↦ ?_⟩
    have := fin_two_eq_zero_iff_ne_zero (col.valid hadj); by_cases hx : col x = 0 <;> simp_all

/-- Every bipartite simple graph possessing a nontrivial graph automorphism (`∃ ψ : Γ ≃g Γ, ψ ≠ 1`)
is unstable. -/
theorem isUnstableGraph_of_isBipartite_of_nontrivial_aut {V : Type*} {Γ : SimpleGraph V}
    (hbip : Γ.IsBipartite) (hAut : ∃ ψ : Γ ≃g Γ, ψ ≠ 1) : IsUnstableGraph Γ := by
  rcases hbip with ⟨col⟩; rcases hAut with ⟨ψ, hψ_ne⟩
  have ⟨v₀, hv₀⟩ : ∃ v₀ : V, ψ v₀ ≠ v₀ := by
    by_contra hall; push Not at hall; exact hψ_ne (RelIso.ext hall)
  let act (χ : Γ ≃g Γ) (s : V ⊕ V) : V ⊕ V :=
    if bipCopyFlag col s then bipToCopy col true (χ (Sum.elim id id s)) else s
  have hact_flag (χ : Γ ≃g Γ) (s : V ⊕ V) : bipCopyFlag col (act χ s) = bipCopyFlag col s := by
    dsimp only [act]; cases h : bipCopyFlag col s <;> simp [h, bipCopyFlag_toCopy]
  have hact_inv (χ₁ χ₂ : Γ ≃g Γ) (h12 : ∀ x, χ₁ (χ₂ x) = x) (s : V ⊕ V) :
      act χ₁ (act χ₂ s) = s := by
    dsimp only [act]; cases h : bipCopyFlag col s
    · simp [h]
    · simp only [↓reduceIte, bipCopyFlag_toCopy, sumElim_bipToCopy, h12]
      simpa [h] using bipCopy_reconstruct col s
  let φ : Γ.bipartiteDoubleCover ≃g Γ.bipartiteDoubleCover :=
    { toEquiv := ⟨act ψ, act ψ.symm, hact_inv ψ.symm ψ ψ.symm_apply_apply,
        hact_inv ψ ψ.symm ψ.apply_symm_apply⟩
      map_rel_iff' := fun {s t} ↦ by
        rw [bipartiteDoubleCover_adj_iff_copy col, bipartiteDoubleCover_adj_iff_copy col]
        change (bipCopyFlag col (act ψ s) = bipCopyFlag col (act ψ t) ∧
          Γ.Adj (Sum.elim id id (act ψ s)) (Sum.elim id id (act ψ t))) ↔ _
        rw [hact_flag, hact_flag]
        refine and_congr_right fun hfl ↦ ?_
        dsimp only [act]; cases hs : bipCopyFlag col s
        · simp [hfl.symm.trans hs]
        · simp [hfl.symm.trans hs, sumElim_bipToCopy, ψ.map_rel_iff] }
  intro hstab
  obtain ⟨α, hα | hα⟩ :=
    (Γ.mem_canonicalDoubleCoverAut_iff φ).mp ((SimpleGraph.isStable_iff.mp hstab) φ)
  · have hc2 : φ (bipToCopy col false v₀) = bipToCopy col false v₀ := by
      change act ψ _ = _; simp [act, bipCopyFlag_toCopy]
    have hα_v0 : α v₀ = v₀ := by
      have hval := hc2.symm.trans (DFunLike.congr_fun hα (bipToCopy col false v₀))
      by_cases hv : col v₀ = 0
      · simp only [bipToCopy, Bool.false_eq_true, ↓reduceIte, hv,
          SimpleGraph.autToBipartiteDoubleCover_inr, Sum.inr.injEq] at hval
        exact hval.symm
      · simp only [bipToCopy, Bool.false_eq_true, ↓reduceIte, hv,
          SimpleGraph.autToBipartiteDoubleCover_inl, Sum.inl.injEq] at hval
        exact hval.symm
    have hc1 : φ (bipToCopy col true v₀) = bipToCopy col true (ψ v₀) := by
      change act ψ _ = _; simp [act, bipCopyFlag_toCopy, sumElim_bipToCopy]
    have hψ_α : Sum.elim id id (φ (bipToCopy col true v₀)) = α v₀ := by
      rw [hα]
      by_cases hv : col v₀ = 0
      · simpa [bipToCopy, hv] using congrArg (Sum.elim id id) (Γ.autToBipartiteDoubleCover_inl α v₀)
      · simpa [bipToCopy, hv] using congrArg (Sum.elim id id) (Γ.autToBipartiteDoubleCover_inr α v₀)
    rw [hc1, sumElim_bipToCopy, hα_v0] at hψ_α; exact hv₀ hψ_α
  · have hc2 : φ (bipToCopy col false v₀) = bipToCopy col false v₀ := by
      change act ψ _ = _; simp [act, bipCopyFlag_toCopy]
    have hval := hc2.symm.trans (DFunLike.congr_fun hα (bipToCopy col false v₀))
    by_cases hv : col v₀ = 0
    · simp only [bipToCopy, Bool.false_eq_true, ↓reduceIte, hv, RelIso.mul_apply,
        SimpleGraph.autToBipartiteDoubleCover_inr, SimpleGraph.bipartiteDoubleCoverSwap_inr] at hval
      cases hval
    · simp only [bipToCopy, Bool.false_eq_true, ↓reduceIte, hv, RelIso.mul_apply,
        SimpleGraph.autToBipartiteDoubleCover_inl, SimpleGraph.bipartiteDoubleCoverSwap_inl] at hval
      cases hval

/-- Every bipartite Cayley graph `SimpleGraph.mulCayley S` on a nontrivial group `G` is unstable. -/
theorem isUnstableGraph_mulCayley_of_isBipartite {G : Type*} [Group G] [Nontrivial G]
    {S : Set G} (hbip : (SimpleGraph.mulCayley S).IsBipartite) :
    IsUnstableGraph (SimpleGraph.mulCayley S) := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  refine isUnstableGraph_of_isBipartite_of_nontrivial_aut hbip ⟨mulCayleyLeftAut G S g, fun h ↦ ?_⟩
  have h1 : mulCayleyLeftAut G S g 1 = 1 := DFunLike.congr_fun h 1
  rw [mulCayleyLeftAut_apply, mul_one] at h1; exact hg h1

/-- Exact characterization of instability for connected bipartite simple graphs: a connected
bipartite graph `Γ` is unstable if and only if `Γ` admits a nontrivial automorphism. -/
theorem isUnstableGraph_of_connected_of_isBipartite_iff {V : Type*} {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (hbip : Γ.IsBipartite) :
    IsUnstableGraph Γ ↔ ∃ ψ : Γ ≃g Γ, ψ ≠ 1 := by
  refine ⟨fun huns ↦ ?_, isUnstableGraph_of_isBipartite_of_nontrivial_aut hbip⟩
  by_contra htriv; push Not at htriv; apply huns
  rcases hbip with ⟨col⟩; obtain ⟨v₀⟩ := hconn.nonempty
  rw [SimpleGraph.isStable_iff]; intro φ
  have hswap_flag (s : V ⊕ V) :
      bipCopyFlag col (Γ.bipartiteDoubleCoverSwap s) = !bipCopyFlag col s := by
    rcases s with x | x <;> by_cases hx : col x = 0 <;>
      simp only [bipCopyFlag, SimpleGraph.bipartiteDoubleCoverSwap_inl,
        SimpleGraph.bipartiteDoubleCoverSwap_inr] <;> simp [hx]
  have hconst (Φ : Γ.bipartiteDoubleCover ≃g Γ.bipartiteDoubleCover) (b : Bool) (x : V) :
      bipCopyFlag col (Φ (bipToCopy col b x)) = bipCopyFlag col (Φ (bipToCopy col b v₀)) := by
    obtain ⟨w⟩ := hconn.preconnected v₀ x
    induction w with
    | nil => rfl
    | @cons u y _ huy _ ih =>
      have hadj : Γ.bipartiteDoubleCover.Adj (bipToCopy col b u) (bipToCopy col b y) := by
        rw [bipartiteDoubleCover_adj_iff_copy col, bipCopyFlag_toCopy, bipCopyFlag_toCopy,
          sumElim_bipToCopy, sumElim_bipToCopy]; exact ⟨rfl, huy⟩
      have hstep : bipCopyFlag col (Φ (bipToCopy col b u)) =
          bipCopyFlag col (Φ (bipToCopy col b y)) :=
        ((bipartiteDoubleCover_adj_iff_copy col _ _).mp (Φ.map_rel_iff.mpr hadj)).1
      exact ih.trans hstep.symm
  have hfix_case (Φ : Γ.bipartiteDoubleCover ≃g Γ.bipartiteDoubleCover)
      (h0 : bipCopyFlag col (Φ (bipToCopy col true v₀)) = true) : Φ = 1 := by
    have htrue (x : V) : bipCopyFlag col (Φ (bipToCopy col true x)) = true :=
      (hconst Φ true x).trans h0
    have hfalse_v0 : bipCopyFlag col (Φ (bipToCopy col false v₀)) = false := by
      cases hf : bipCopyFlag col (Φ (bipToCopy col false v₀))
      · rfl
      · exfalso
        let s₀ := Φ.symm (bipToCopy col false v₀)
        have hfl_false : bipCopyFlag col (Φ s₀) = false := by
          rw [Φ.apply_symm_apply, bipCopyFlag_toCopy]
        have hs₀_eq := bipCopy_reconstruct col s₀
        cases hs : bipCopyFlag col s₀ <;> rw [hs] at hs₀_eq
        · have h1 := (hconst Φ false (Sum.elim id id s₀)).trans hf
          rw [hs₀_eq, hfl_false] at h1; exact Bool.false_ne_true h1
        · have h1 := htrue (Sum.elim id id s₀)
          rw [hs₀_eq, hfl_false] at h1; exact Bool.false_ne_true h1
    have hfl_all (b : Bool) (x : V) : bipCopyFlag col (Φ (bipToCopy col b x)) = b := by
      cases b; exacts [(hconst Φ false x).trans hfalse_v0, htrue x]
    have hfl_symm (b : Bool) (x : V) : bipCopyFlag col (Φ.symm (bipToCopy col b x)) = b := by
      let t := Φ.symm (bipToCopy col b x)
      have h1 := hfl_all (bipCopyFlag col t) (Sum.elim id id t)
      rwa [bipCopy_reconstruct col t, Φ.apply_symm_apply, bipCopyFlag_toCopy, eq_comm] at h1
    have hcomp_id (b : Bool) (x : V) : Sum.elim id id (Φ (bipToCopy col b x)) = x := by
      let ψb : Γ ≃g Γ :=
        { toEquiv := ⟨fun y ↦ Sum.elim id id (Φ (bipToCopy col b y)),
            fun y ↦ Sum.elim id id (Φ.symm (bipToCopy col b y)),
            fun y ↦ by
              have hr : bipToCopy col b (Sum.elim id id (Φ (bipToCopy col b y))) =
                  Φ (bipToCopy col b y) := by
                have h := bipCopy_reconstruct col (Φ (bipToCopy col b y))
                rwa [hfl_all b y] at h
              change Sum.elim id id (Φ.symm (bipToCopy col b
                (Sum.elim id id (Φ (bipToCopy col b y))))) = y
              rw [hr, Φ.symm_apply_apply, sumElim_bipToCopy],
            fun y ↦ by
              have hr : bipToCopy col b (Sum.elim id id (Φ.symm (bipToCopy col b y))) =
                  Φ.symm (bipToCopy col b y) := by
                have h := bipCopy_reconstruct col (Φ.symm (bipToCopy col b y))
                rwa [hfl_symm b y] at h
              change Sum.elim id id (Φ (bipToCopy col b
                (Sum.elim id id (Φ.symm (bipToCopy col b y))))) = y
              rw [hr, Φ.apply_symm_apply, sumElim_bipToCopy]⟩
          map_rel_iff' := fun {y z} ↦ by
            have h1 := Φ.map_rel_iff (a := bipToCopy col b y) (b := bipToCopy col b z)
            rw [bipartiteDoubleCover_adj_iff_copy col, bipartiteDoubleCover_adj_iff_copy col,
              hfl_all b y, hfl_all b z, bipCopyFlag_toCopy, bipCopyFlag_toCopy,
              sumElim_bipToCopy, sumElim_bipToCopy] at h1
            simpa using h1 }
      exact DFunLike.congr_fun (htriv ψb) x
    ext s; rw [← bipCopy_reconstruct col s]
    have hr := bipCopy_reconstruct col (Φ (bipToCopy col (bipCopyFlag col s) (Sum.elim id id s)))
    rw [hfl_all, hcomp_id] at hr; exact hr.symm
  cases hφ0 : bipCopyFlag col (φ (bipToCopy col true v₀))
  · have hsw0 :
        bipCopyFlag col ((Γ.bipartiteDoubleCoverSwap * φ) (bipToCopy col true v₀)) = true := by
      change bipCopyFlag col (Γ.bipartiteDoubleCoverSwap (φ (bipToCopy col true v₀))) = true
      rw [hswap_flag, hφ0]; rfl
    have heq := hfix_case (Γ.bipartiteDoubleCoverSwap * φ) hsw0
    rw [Γ.mem_canonicalDoubleCoverAut_iff]
    refine ⟨1, Or.inr ?_⟩; rw [map_one, mul_one]
    calc φ = (Γ.bipartiteDoubleCoverSwap * Γ.bipartiteDoubleCoverSwap) * φ := by
            rw [Γ.bipartiteDoubleCoverSwap_mul_self, one_mul]
      _ = Γ.bipartiteDoubleCoverSwap * (Γ.bipartiteDoubleCoverSwap * φ) := mul_assoc _ _ _
      _ = Γ.bipartiteDoubleCoverSwap := by rw [heq, mul_one]
  · rw [hfix_case φ hφ0]; exact one_mem _

private def asymTree7Adj (u v : Fin 7) : Bool :=
  (u == 0 && (v == 1 || v == 2 || v == 4)) || (v == 0 && (u == 1 || u == 2 || u == 4)) ||
    (u == 2 && v == 3) || (v == 2 && u == 3) || (u == 4 && v == 5) || (v == 4 && u == 5) ||
    (u == 5 && v == 6) || (v == 5 && u == 6)

private def asymTree7 : SimpleGraph (Fin 7) where
  Adj u v := asymTree7Adj u v = true
  symm.symm := fun u v ↦ by revert u v; decide
  loopless.irrefl := fun u ↦ by revert u; decide

private lemma asymTree7_deg3_unique :
    ∀ v a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c →
      asymTree7Adj v a = true → asymTree7Adj v b = true → asymTree7Adj v c = true → v = 0 := by
  decide

private lemma asymTree7_branch456 :
    ∀ a b c : Fin 7, 0 ≠ b → a ≠ c →
      asymTree7Adj 0 a = true → asymTree7Adj a b = true → asymTree7Adj b c = true →
      a = 4 ∧ b = 5 ∧ c = 6 :=
  fun a b c _ _ _ _ _ ↦ by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [asymTree7Adj]

private lemma asymTree7_branch23 :
    ∀ a b : Fin 7, 0 ≠ b → a ≠ 4 →
      asymTree7Adj 0 a = true → asymTree7Adj a b = true → a = 2 ∧ b = 3 :=
  fun a b ↦ by revert a b; decide

private lemma asymTree7_branch1 :
    ∀ a : Fin 7, a ≠ 2 → a ≠ 4 → asymTree7Adj 0 a = true → a = 1 :=
  fun a ↦ by revert a; decide

private instance : DecidableRel asymTree7.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (asymTree7Adj u v = true))

/-- Counterexample to the unqualified bipartite instability assertion: the `7`-vertex asymmetric
tree on `Fin 7` is connected, bipartite, twin-free, and has edges, yet is stable. -/
theorem l1158_asymmetric_bipartite_isStable_counterexample :
    ∃ Γ : SimpleGraph (Fin 7),
      Γ.Connected ∧ Γ.IsBipartite ∧ Γ.IsTwinFree ∧ (∃ u v, Γ.Adj u v) ∧ Γ.IsStable := by
  have hconn : asymTree7.Connected := by
    have hr0 : ∀ v : Fin 7, asymTree7.Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact (SimpleGraph.Adj.reachable (v := 2) (by decide)).trans
          (SimpleGraph.Adj.reachable (by decide))
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact (SimpleGraph.Adj.reachable (v := 4) (by decide)).trans
          (SimpleGraph.Adj.reachable (by decide))
      · exact ((SimpleGraph.Adj.reachable (v := 4) (by decide)).trans
          (SimpleGraph.Adj.reachable (v := 5) (by decide))).trans
          (SimpleGraph.Adj.reachable (by decide))
    exact ⟨fun u v ↦ (hr0 u).symm.trans (hr0 v)⟩
  have hbip : asymTree7.IsBipartite :=
    ⟨SimpleGraph.Coloring.mk (fun v : Fin 7 ↦ if v = 0 ∨ v = 3 ∨ v = 5 then 0 else 1)
      (by intro u v; revert u v; decide)⟩
  refine ⟨asymTree7, hconn, hbip, ?_, ⟨0, 1, by decide⟩, ?_⟩
  · rw [SimpleGraph.isTwinFree_iff]
    have hcheck : ∀ u v : Fin 7, (∀ w : Fin 7, asymTree7Adj u w = asymTree7Adj v w) → u = v := by
      decide
    refine fun u v huv ↦ hcheck u v fun w ↦ Bool.eq_iff_iff.mpr ?_
    simpa [SimpleGraph.mem_neighborSet, asymTree7] using Set.ext_iff.mp huv w
  · by_contra hns
    obtain ⟨ψ, hψ⟩ := (isUnstableGraph_of_connected_of_isBipartite_iff hconn hbip).mp hns
    apply hψ
    have hne (x y : Fin 7) (h : x ≠ y) : ψ x ≠ ψ y := fun heq ↦ h (ψ.injective heq)
    have hadj (x y : Fin 7) (h : asymTree7Adj x y = true) : asymTree7Adj (ψ x) (ψ y) = true :=
      ψ.map_rel_iff.mpr h
    have h0 : ψ 0 = 0 := asymTree7_deg3_unique (ψ 0) (ψ 1) (ψ 2) (ψ 4)
      (hne 1 2 (by decide)) (hne 1 4 (by decide)) (hne 2 4 (by decide))
      (hadj 0 1 (by decide)) (hadj 0 2 (by decide)) (hadj 0 4 (by decide))
    obtain ⟨h4, h5, h6⟩ := asymTree7_branch456 (ψ 4) (ψ 5) (ψ 6)
      (h0 ▸ hne 0 5 (by decide)) (hne 4 6 (by decide))
      (h0 ▸ hadj 0 4 (by decide)) (hadj 4 5 (by decide)) (hadj 5 6 (by decide))
    obtain ⟨h2, h3⟩ := asymTree7_branch23 (ψ 2) (ψ 3)
      (h0 ▸ hne 0 3 (by decide)) (h4 ▸ hne 2 4 (by decide))
      (h0 ▸ hadj 0 2 (by decide)) (hadj 2 3 (by decide))
    have h1 : ψ 1 = 1 := asymTree7_branch1 (ψ 1)
      (h2 ▸ hne 1 2 (by decide)) (h4 ▸ hne 1 4 (by decide)) (h0 ▸ hadj 0 1 (by decide))
    apply RelIso.ext; intro v; fin_cases v; exacts [h0, h1, h2, h3, h4, h5, h6]

end CanonicalDoubleCoverAndStability

/-! ### 3. Unstable and Nontrivially Unstable Abelian Cayley Digraphs -/

section UnstableCayleyDigraph

/-- A digraph `D : Digraph V` is **weakly connected** if `V` is nonempty and every pair of vertices
is joined by a reflexive-transitive chain of forward or backward arcs. -/
def IsWeaklyConnectedDigraph {V : Type*} (D : Digraph V) : Prop :=
  Nonempty V ∧ ∀ u v : V, Relation.ReflTransGen (fun x y ↦ D.Adj x y ∨ D.Adj y x) u v

/-- Definitional unfolding of `IsWeaklyConnectedDigraph`. -/
lemma isWeaklyConnectedDigraph_def {V : Type*} (D : Digraph V) :
    IsWeaklyConnectedDigraph D =
      (Nonempty V ∧ ∀ u v : V, Relation.ReflTransGen (fun x y ↦ D.Adj x y ∨ D.Adj y x) u v) := rfl

/-- Characterization of `IsWeaklyConnectedDigraph`. -/
@[simp, grind =]
theorem isWeaklyConnectedDigraph_iff {V : Type*} {D : Digraph V} :
    IsWeaklyConnectedDigraph D ↔
      Nonempty V ∧ ∀ u v : V, Relation.ReflTransGen (fun x y ↦ D.Adj x y ∨ D.Adj y x) u v := Iff.rfl

/-- A digraph `D : Digraph V` is **bipartite** if there exists a 2-coloring `c : V → Bool` changing
color across every directed arc of `D`. -/
def IsBipartiteDigraph {V : Type*} (D : Digraph V) : Prop :=
  ∃ c : V → Bool, ∀ u v : V, D.Adj u v → c u ≠ c v

/-- Definitional unfolding of `IsBipartiteDigraph`. -/
lemma isBipartiteDigraph_def {V : Type*} (D : Digraph V) :
    IsBipartiteDigraph D = ∃ c : V → Bool, ∀ u v : V, D.Adj u v → c u ≠ c v := rfl

/-- Characterization of `IsBipartiteDigraph`. -/
@[simp, grind =]
theorem isBipartiteDigraph_iff {V : Type*} {D : Digraph V} :
    IsBipartiteDigraph D ↔ ∃ c : V → Bool, ∀ u v : V, D.Adj u v → c u ≠ c v := Iff.rfl

/-- An abelian Cayley digraph `Digraph.cayley A S` is **unstable** if `Aut(Haar(A, S))` is not of
the shifted semidirect form
`(haarCayleySemidirectSubgroup A (S * {a})).map (MulAut.conj (haarRightUpper a)).toMonoidHom` for
any `a : A`. -/
def IsUnstableCayley (A : Type*) [CommGroup A] (S : Set A) : Prop :=
  ¬ ∃ a : A,
    graphAutPermSubgroup (haarGraph A S) =
      (haarCayleySemidirectSubgroup A (S * {a})).map (MulAut.conj (haarRightUpper a)).toMonoidHom

/-- Definitional unfolding of `IsUnstableCayley`. -/
lemma isUnstableCayley_def (A : Type*) [CommGroup A] (S : Set A) :
    IsUnstableCayley A S =
      ¬ ∃ a : A,
        graphAutPermSubgroup (haarGraph A S) =
          (haarCayleySemidirectSubgroup A (S * {a})).map
            (MulAut.conj (haarRightUpper a)).toMonoidHom := rfl

/-- Characterization of `IsUnstableCayley`. -/
@[simp, grind =]
theorem isUnstableCayley_iff {A : Type*} [CommGroup A] {S : Set A} :
    IsUnstableCayley A S ↔
      ¬ ∃ a : A,
        graphAutPermSubgroup (haarGraph A S) =
          (haarCayleySemidirectSubgroup A (S * {a})).map
            (MulAut.conj (haarRightUpper a)).toMonoidHom := Iff.rfl

/-- An abelian Cayley digraph `Digraph.cayley A S` is **nontrivially unstable** if it is weakly
connected, non-bipartite, twin-free, and unstable. -/
def IsNontriviallyUnstableCayley (A : Type*) [CommGroup A] (S : Set A) : Prop :=
  IsWeaklyConnectedDigraph (Digraph.cayley A S) ∧
    ¬ IsBipartiteDigraph (Digraph.cayley A S) ∧
    (Digraph.cayley A S).IsTwinFree ∧
    IsUnstableCayley A S

/-- Definitional unfolding of `IsNontriviallyUnstableCayley`. -/
lemma isNontriviallyUnstableCayley_def (A : Type*) [CommGroup A] (S : Set A) :
    IsNontriviallyUnstableCayley A S =
      (IsWeaklyConnectedDigraph (Digraph.cayley A S) ∧
        ¬ IsBipartiteDigraph (Digraph.cayley A S) ∧
        (Digraph.cayley A S).IsTwinFree ∧
        IsUnstableCayley A S) := rfl

/-- Characterization of `IsNontriviallyUnstableCayley`. -/
@[simp, grind =]
theorem isNontriviallyUnstableCayley_iff {A : Type*} [CommGroup A] {S : Set A} :
    IsNontriviallyUnstableCayley A S ↔
      IsWeaklyConnectedDigraph (Digraph.cayley A S) ∧
        ¬ IsBipartiteDigraph (Digraph.cayley A S) ∧
        (Digraph.cayley A S).IsTwinFree ∧
        IsUnstableCayley A S := Iff.rfl

/-- Weak connectivity of `Digraph.cayley G S` is equivalent to connectivity of the underlying
undirected Cayley graph `SimpleGraph.mulCayley S`. -/
theorem isWeaklyConnectedDigraph_cayley_iff_mulCayley_connected {G : Type*} [Group G]
    (S : Set G) :
    IsWeaklyConnectedDigraph (Digraph.cayley G S) ↔ (SimpleGraph.mulCayley S).Connected := by
  constructor
  · rintro ⟨_, hrel⟩; refine ⟨fun u v ↦ ?_⟩
    induction hrel u v with
    | refl => exact SimpleGraph.Reachable.refl u
    | @tail y z _ hyz ih =>
      by_cases heq : y = z
      · subst heq; exact ih
      · refine ih.trans (SimpleGraph.Adj.reachable ?_)
        rw [SimpleGraph.mulCayley_adj]
        exact ⟨heq, by simpa [Digraph.cayley_adj] using hyz⟩
  · intro hconn; refine ⟨⟨1⟩, fun u v ↦ ?_⟩
    obtain ⟨w⟩ := hconn.preconnected u v
    induction w with
    | nil => exact Relation.ReflTransGen.refl
    | @cons _ _ _ hxy _ ih =>
      rw [SimpleGraph.mulCayley_adj] at hxy
      exact Relation.ReflTransGen.head (by simpa [Digraph.cayley_adj] using hxy.2) ih

/-- When `(1 : G) ∉ S`, bipartiteness of `Digraph.cayley G S` is equivalent to bipartiteness of
`SimpleGraph.mulCayley S`. -/
theorem isBipartiteDigraph_cayley_iff_mulCayley_isBipartite {G : Type*} [Group G] {S : Set G}
    (h1 : (1 : G) ∉ S) :
    IsBipartiteDigraph (Digraph.cayley G S) ↔ (SimpleGraph.mulCayley S).IsBipartite := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun x : G ↦ if c x then (1 : Fin 2) else 0) ?_⟩
    intro u v hadj; rw [SimpleGraph.mulCayley_adj] at hadj
    have hne : c u ≠ c v := hadj.2.elim (hc u v) fun hvu ↦ (hc v u hvu).symm
    cases hcu : c u <;> cases hcv : c v <;> simp_all
  · rintro ⟨col⟩
    refine ⟨fun x ↦ decide (col x = 0), fun u v hadj ↦ ?_⟩
    have huv_ne : u ≠ v := fun heq ↦ by
      subst heq; rw [Digraph.cayley_adj, inv_mul_cancel] at hadj; exact h1 hadj
    have hmadj : (SimpleGraph.mulCayley S).Adj u v := by
      rw [SimpleGraph.mulCayley_adj]; exact ⟨huv_ne, Or.inl hadj⟩
    have hc := fin_two_eq_zero_iff_ne_zero (col.valid hmadj)
    by_cases hu : col u = 0 <;> simp_all

/-- Whenever `haarGraph G S` is connected, `Digraph.cayley G S` is both weakly connected and
non-bipartite. -/
theorem isWeaklyConnected_and_not_isBipartite_of_haarGraph_connected {G : Type*} [Group G]
    {S : Set G} (hconn : (haarGraph G S).Connected) :
    IsWeaklyConnectedDigraph (Digraph.cayley G S) ∧
      ¬ IsBipartiteDigraph (Digraph.cayley G S) := by
  refine ⟨⟨⟨1⟩, fun u v ↦ ?_⟩, ?_⟩
  · have hwalk : ∀ {p q : ZMod 2 × G}, (haarGraph G S).Walk p q →
        Relation.ReflTransGen
          (fun x y ↦ (Digraph.cayley G S).Adj x y ∨ (Digraph.cayley G S).Adj y x) p.2 q.2 := by
      intro p q w
      induction w with
      | nil => exact Relation.ReflTransGen.refl
      | @cons _ _ _ hpr _ ih =>
        rcases hpr with ⟨_, _, hS⟩ | ⟨_, _, hS⟩
        · exact Relation.ReflTransGen.head (Or.inl hS) ih
        · exact Relation.ReflTransGen.head (Or.inr hS) ih
    obtain ⟨w⟩ := hconn.preconnected (0, u) (0, v); exact hwalk w
  · rintro ⟨c, hc⟩
    let cHaar : ZMod 2 × G → Bool := fun p ↦ if p.1 = 0 then c p.2 else !(c p.2)
    have hstep : ∀ {p q : ZMod 2 × G}, (haarGraph G S).Adj p q → cHaar p = cHaar q := by
      rintro ⟨i, x⟩ ⟨j, y⟩ (⟨rfl, rfl, hxy⟩ | ⟨rfl, rfl, hyx⟩)
      · have hne := hc x y hxy; dsimp [cHaar]
        cases hcx : c x <;> cases hcy : c y <;> simp_all
      · have hne := hc y x hyx; dsimp [cHaar]
        cases hcx : c x <;> cases hcy : c y <;> simp_all
    have hwalk : ∀ {p q : ZMod 2 × G}, (haarGraph G S).Walk p q → cHaar p = cHaar q := by
      intro p q w
      induction w with
      | nil => rfl
      | @cons _ _ _ hpr _ ih => exact (hstep hpr).trans ih
    obtain ⟨w⟩ := hconn.preconnected (0, 1) (1, 1)
    have heq : c 1 = !(c 1) := by simpa [cHaar, one_ne_zero] using hwalk w
    cases hc1 : c 1 <;> rw [hc1] at heq <;> cases heq

end UnstableCayleyDigraph
end Papers.arxiv_2411_07652
