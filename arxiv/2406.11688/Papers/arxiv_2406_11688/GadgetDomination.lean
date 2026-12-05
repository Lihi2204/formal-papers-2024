module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atílio Gomes Luiz, Francisco Anderson Silva
   Vieira, "Independent [k]-Roman Domination on Graphs", arXiv:2406.11688 (v1),
   https://arxiv.org/abs/2406.11688v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Papers.arxiv_2406_11688.GadgetGraph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# `[k]`-Roman and Independent `[k]`-Roman Domination on the Reduction Gadget Graph

Formalization of the gadget domination analysis (Lemmas 6 and 7 and Theorem 8) from Section 2 of
Atílio G. Luiz and Francisco Anderson Silva Vieira,
*Independent `[k]`-Roman Domination on Graphs* (`arXiv:2406.11688v1`), on `gadgetGraph G`.

We prove a universal local `[k]`-Roman weight inequality on each `10`-vertex edge gadget for all
`2 ≤ k`, sum over `V(G)` and `E(G)` to obtain
$\tau(G) + k |V(G)| + (3k + 2)|E(G)| \le \gamma_{[kR]}(\mathrm{gadgetGraph}(G))$, and construct the
canonical `[k]`-IRDF `gadgetCoverFn` from any vertex cover of `G` to match the upper bound on
$i_{[kR]}(\mathrm{gadgetGraph}(G))$, proving Theorem 8 unconditionally:
$$\gamma_{[kR]}(\mathrm{gadgetGraph}(G)) = i_{[kR]}(\mathrm{gadgetGraph}(G))
  = \tau(G) + k |V(G)| + (3k + 2)|E(G)|.$$

We also prove the normalized universal form of Lemma 6, the Case 1 exclusion and core lower bound
from Lemma 7, the existential joint form of Lemmas 6 and 7 on minimum `[k]`-RDFs, and two explicit
minimum `[3]`-RDF counterexamples on `gadgetGraph (completeGraph (Fin 4))` showing that the
unnormalized universal quantifiers in Lemmas 6 and 7 fail even on `2`-connected planar cubic `G`.

## Main declarations

- **Gadget subsets**: `internalGadgetSet`, `internalGadgetFinset`, `card_internalGadgetFinset`,
  `sum_internalGadgetFinset_of_dart`, `gadgetCoreSet`, `gadgetCoreFinset`, `card_gadgetCoreFinset`,
  `gadgetCoreFinset_symm`, `sum_gadgetCoreFinset`, `kRomanWeight_gadgetGraph`, `endContrib`.
- **Theorem 8**: `internalGadget_sum_ge`, `vertexCover_bound_le_kRomanWeight_gadgetGraph`,
  `vertexCover_bound_le_kRomanDomNum_gadgetGraph`, `gadgetCoverFn`,
  `isIndepKRomanDomFn_gadgetCoverFn`, `kRomanWeight_gadgetCoverFn`,
  `indepKRomanDomNum_gadgetGraph_le`, `kRomanDomNum_gadgetGraph`, `indepKRomanDomNum_gadgetGraph`,
  `kRomanDomNum_gadgetGraph_eq_indepKRomanDomNum`.
- **Repaired Lemmas 6 & 7**: `gadget_leaf_pair_of_normalized`,
  `not_gadget_both_leaves_eq_k_of_isMinKRomanDomFn`, `core_weight_ge_of_normalized`,
  `exists_isMinKRomanDomFn_gadget_aux1_aux2`.
- **$K_4$ counterexamples**: `isVertexConnected_two_completeGraph_fin4`,
  `isWagnerPlanar_completeGraph_fin4`, `isRegularOfDegree_three_completeGraph_fin4`,
  `kRomanDomNum_gadgetGraph_completeGraph_fin4`, `k4CounterexampleFn1`, `counterexample_lemma6_k4`,
  `k4CounterexampleFn2`, `counterexample_lemma7_k4`.

## Source correspondence

- `main.tex`, Section 2:
  - Lemma 6 (`\label{lemma:aux1}`, line 277): `gadget_leaf_pair_of_normalized`,
    `exists_isMinKRomanDomFn_gadget_aux1_aux2`.
  - Lemma 7 (`\label{lemma:aux2}`, line 290): `not_gadget_both_leaves_eq_k_of_isMinKRomanDomFn`,
    `core_weight_ge_of_normalized`, `exists_isMinKRomanDomFn_gadget_aux1_aux2`.
  - Theorem 8 (`\label{thm:BetaGammaUpperBound}`, line 325): `kRomanDomNum_gadgetGraph`,
    `indepKRomanDomNum_gadgetGraph`, `kRomanDomNum_gadgetGraph_eq_indepKRomanDomNum`.

## Formalization Notes

- Unnormalized universal quantifier in Lemma 6: refuted on $G = K_4$ at
  `k = 3` by `counterexample_lemma6_k4` (`(f(x₆), f(x₇)) = (1, 3)`).
- Universal core-weight equality and `(f(x₂), f(x₄))` classification in Lemma 7, even among
  normalized minimum `[3]`-RDFs: refuted on $G = K_4$ at `k = 3`
  by `counterexample_lemma7_k4` ($f(U_d) = 12 \ne 11$ and $(f(x_2), f(x_4)) = (2, 3)$).
-/

@[expose] public section

namespace Papers.arxiv_2406_11688

open SimpleGraph

/-! ### 1. Gadget Vertex Subsets, Core Subsets, and Weight Decomposition -/

section GadgetSubsets

variable {V : Type*}

private lemma gadgetX1_def {G : SimpleGraph V} (d : G.Dart) : gadgetX1 d = .side d 0 := rfl
private lemma gadgetX2_def {G : SimpleGraph V} (d : G.Dart) : gadgetX2 d = .side d 1 := rfl
private lemma gadgetX3_def {G : SimpleGraph V} (d : G.Dart) :
    gadgetX3 d = .mid ⟨d.edge, d.edge_mem⟩ false := rfl
private lemma gadgetX4_def {G : SimpleGraph V} (d : G.Dart) : gadgetX4 d = .side d.symm 1 := rfl
private lemma gadgetX5_def {G : SimpleGraph V} (d : G.Dart) : gadgetX5 d = .side d.symm 0 := rfl
private lemma gadgetX6_def {G : SimpleGraph V} (d : G.Dart) : gadgetX6 d = .side d 3 := rfl
private lemma gadgetX7_def {G : SimpleGraph V} (d : G.Dart) : gadgetX7 d = .side d 2 := rfl
private lemma gadgetX8_def {G : SimpleGraph V} (d : G.Dart) :
    gadgetX8 d = .mid ⟨d.edge, d.edge_mem⟩ true := rfl
private lemma gadgetX9_def {G : SimpleGraph V} (d : G.Dart) : gadgetX9 d = .side d.symm 2 := rfl
private lemma gadgetX10_def {G : SimpleGraph V} (d : G.Dart) : gadgetX10 d = .side d.symm 3 := rfl

/-- The `10`-element set of internal gadget vertices associated with an undirected edge
`e : G.edgeSet`. -/
def internalGadgetSet {G : SimpleGraph V} (e : G.edgeSet) : Set (GadgetVert G) :=
  {x | (∃ d : G.Dart, d.edge = e.1 ∧ ∃ i : Fin 4, x = .side d i) ∨
    ∃ b : Bool, x = .mid e b}

/-- Decidable Boolean indicator for `internalGadgetSet e`. -/
def internalGadgetBool [DecidableEq V] {G : SimpleGraph V} (e : G.edgeSet) :
    GadgetVert G → Bool
  | .orig _ => false
  | .side d _ => decide (d.edge = e.1)
  | .mid e' _ => decide (e' = e)

/-- The `10`-element finset of internal gadget vertices associated with `e : G.edgeSet`. -/
def internalGadgetFinset [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (e : G.edgeSet) : Finset (GadgetVert G) :=
  Finset.univ.filter fun x ↦ internalGadgetBool e x = true

@[simp] lemma orig_notMem_internalGadgetFinset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (e : G.edgeSet) (u : V) :
    GadgetVert.orig u ∉ internalGadgetFinset e := by
  rw [internalGadgetFinset, Finset.mem_filter]; simp [internalGadgetBool]

@[simp] lemma side_mem_internalGadgetFinset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {e : G.edgeSet} {d : G.Dart} {i : Fin 4} :
    GadgetVert.side d i ∈ internalGadgetFinset e ↔ d.edge = e.1 := by
  rw [internalGadgetFinset, Finset.mem_filter]; simp [internalGadgetBool]

@[simp] lemma mid_mem_internalGadgetFinset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {e e' : G.edgeSet} {b : Bool} :
    GadgetVert.mid e' b ∈ internalGadgetFinset e ↔ e' = e := by
  rw [internalGadgetFinset, Finset.mem_filter]; simp [internalGadgetBool]

@[simp, norm_cast] theorem coe_internalGadgetFinset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (e : G.edgeSet) :
    (internalGadgetFinset e : Set (GadgetVert G)) = internalGadgetSet e := by
  ext (u | ⟨d, i⟩ | ⟨e', b⟩)
  · simp only [Finset.mem_coe, orig_notMem_internalGadgetFinset, false_iff]
    rintro (⟨_, _, _, h⟩ | ⟨_, h⟩) <;> cases h
  · simp only [Finset.mem_coe, side_mem_internalGadgetFinset]
    exact ⟨fun h ↦ Or.inl ⟨d, h, i, rfl⟩,
      fun h ↦ by rcases h with ⟨d', hd', _, hEq⟩ | ⟨_, hEq⟩ <;> cases hEq; exact hd'⟩
  · simp only [Finset.mem_coe, mid_mem_internalGadgetFinset]
    exact ⟨fun h ↦ Or.inr ⟨b, h ▸ rfl⟩,
      fun h ↦ by rcases h with ⟨_, _, _, hEq⟩ | ⟨_, hEq⟩ <;> cases hEq; rfl⟩

/-- Internal gadget finsets of distinct edges of `G` are disjoint. -/
theorem disjoint_internalGadgetFinset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {e₁ e₂ : G.edgeSet} (hne : e₁ ≠ e₂) :
    Disjoint (internalGadgetFinset e₁) (internalGadgetFinset e₂) := by
  rw [Finset.disjoint_left]; rintro (u | ⟨d, i⟩ | ⟨e', b⟩) h₁ h₂
  · exact orig_notMem_internalGadgetFinset e₁ u h₁
  · rw [side_mem_internalGadgetFinset] at h₁ h₂; exact hne (Subtype.ext (h₁.symm.trans h₂))
  · rw [mid_mem_internalGadgetFinset] at h₁ h₂; exact hne (h₁.symm.trans h₂)

/-- Underlying map of `gadgetTenEmb` enumerating $x_1^d, \dots, x_{10}^d$. -/
def gadgetTenFun {G : SimpleGraph V} (d : G.Dart) : Fin 10 → GadgetVert G
  | 0 => gadgetX1 d | 1 => gadgetX2 d | 2 => gadgetX3 d | 3 => gadgetX4 d | 4 => gadgetX5 d
  | 5 => gadgetX6 d | 6 => gadgetX7 d | 7 => gadgetX8 d | 8 => gadgetX9 d | 9 => gadgetX10 d

/-- Canonical `10`-vertex embedding $x_1^d, \dots, x_{10}^d$ along an oriented dart `d`. -/
def gadgetTenEmb {G : SimpleGraph V} (d : G.Dart) : Fin 10 ↪ GadgetVert G where
  toFun := gadgetTenFun d
  inj' i j h := by
    have hds : d ≠ d.symm := d.symm_ne.symm
    fin_cases i <;> fin_cases j <;> simp_all [gadgetTenFun]

@[simp] lemma gadgetTenEmb_apply {G : SimpleGraph V} (d : G.Dart) (i : Fin 10) :
    gadgetTenEmb d i = gadgetTenFun d i := rfl

/-- Along any dart `d`, `internalGadgetFinset ⟨d.edge, d.edge_mem⟩` is the image of
`gadgetTenEmb d`. -/
theorem map_gadgetTenEmb_eq_internalGadgetFinset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (d : G.Dart) :
    Finset.univ.map (gadgetTenEmb d) = internalGadgetFinset ⟨d.edge, d.edge_mem⟩ := by
  ext (u | ⟨d', i⟩ | ⟨e', b⟩)
  · simp only [Finset.mem_map, Finset.mem_univ, true_and, orig_notMem_internalGadgetFinset,
      iff_false, not_exists, gadgetTenEmb_apply]
    intro j; fin_cases j <;> simp [gadgetTenFun]
  · simp only [Finset.mem_map, Finset.mem_univ, true_and, side_mem_internalGadgetFinset,
      dart_edge_eq_iff, gadgetTenEmb_apply]
    refine ⟨fun ⟨j, hj⟩ ↦ by fin_cases j <;> simp_all [gadgetTenFun], fun h ↦ ?_⟩
    rcases h with rfl | rfl <;> fin_cases i
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨6, rfl⟩, ⟨5, rfl⟩, ⟨4, rfl⟩, ⟨3, rfl⟩, ⟨8, rfl⟩, ⟨9, rfl⟩]
  · simp only [Finset.mem_map, Finset.mem_univ, true_and, mid_mem_internalGadgetFinset,
      gadgetTenEmb_apply]
    refine ⟨fun ⟨j, hj⟩ ↦ by fin_cases j <;> simp_all [gadgetTenFun], fun h ↦ ?_⟩
    subst h; cases b; exacts [⟨2, rfl⟩, ⟨7, rfl⟩]

/-- Every edge gadget has `10` internal vertices. -/
@[simp] theorem card_internalGadgetFinset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (e : G.edgeSet) :
    (internalGadgetFinset e).card = 10 := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ u v =>
    let d : G.Dart := ⟨(u, v), hs⟩
    change (internalGadgetFinset ⟨d.edge, d.edge_mem⟩).card = 10
    rw [← map_gadgetTenEmb_eq_internalGadgetFinset, Finset.card_map, Finset.card_univ,
      Fintype.card_fin]

/-- Explicit `10`-term sum formula on `internalGadgetFinset ⟨d.edge, d.edge_mem⟩`. -/
theorem sum_internalGadgetFinset_of_dart [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (d : G.Dart) (f : GadgetVert G → ℕ) :
    ∑ x ∈ internalGadgetFinset ⟨d.edge, d.edge_mem⟩, f x =
      f (gadgetX1 d) + f (gadgetX2 d) + f (gadgetX3 d) + f (gadgetX4 d) + f (gadgetX5 d) +
        f (gadgetX6 d) + f (gadgetX7 d) + f (gadgetX8 d) + f (gadgetX9 d) + f (gadgetX10 d) := by
  have huniv : (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  rw [← map_gadgetTenEmb_eq_internalGadgetFinset, Finset.sum_map, huniv]
  simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, gadgetTenEmb_apply]
  dsimp only [gadgetTenFun]; ac_rfl

/-- Underlying map of `gadgetCoreEmb` enumerating $U_d$. -/
def gadgetCoreFun {G : SimpleGraph V} (d : G.Dart) : Fin 8 → GadgetVert G
  | 0 => gadgetX2 d | 1 => gadgetX3 d | 2 => gadgetX4 d | 3 => gadgetX6 d
  | 4 => gadgetX7 d | 5 => gadgetX8 d | 6 => gadgetX9 d | 7 => gadgetX10 d

/-- Canonical `8`-vertex embedding of $U_d = \{x_2^d, x_3^d, x_4^d, x_6^d, x_7^d, x_8^d, x_9^d,
x_{10}^d\}$. -/
def gadgetCoreEmb {G : SimpleGraph V} (d : G.Dart) : Fin 8 ↪ GadgetVert G where
  toFun := gadgetCoreFun d
  inj' i j h := by
    have hds : d ≠ d.symm := d.symm_ne.symm
    fin_cases i <;> fin_cases j <;> simp_all [gadgetCoreFun]

@[simp] lemma gadgetCoreEmb_apply {G : SimpleGraph V} (d : G.Dart) (i : Fin 8) :
    gadgetCoreEmb d i = gadgetCoreFun d i := rfl

/-- The `8`-vertex core subset $U_d = \{x_2^d, x_3^d, x_4^d, x_6^d, x_7^d, x_8^d, x_9^d, x_{10}^d\}$
associated with a dart `d : G.Dart`. -/
def gadgetCoreSet {G : SimpleGraph V} (d : G.Dart) : Set (GadgetVert G) :=
  Set.range (gadgetCoreEmb d)

/-- The `8`-vertex core finset $U_d$ associated with a dart `d : G.Dart`. -/
def gadgetCoreFinset {G : SimpleGraph V} (d : G.Dart) : Finset (GadgetVert G) :=
  Finset.univ.map (gadgetCoreEmb d)

@[simp, norm_cast] theorem coe_gadgetCoreFinset {G : SimpleGraph V} (d : G.Dart) :
    (gadgetCoreFinset d : Set (GadgetVert G)) = gadgetCoreSet d := by
  simp [gadgetCoreFinset, gadgetCoreSet]

@[simp] theorem card_gadgetCoreFinset {G : SimpleGraph V} (d : G.Dart) :
    (gadgetCoreFinset d).card = 8 := by simp [gadgetCoreFinset]

private lemma gadgetCoreFinset_subset_symm {G : SimpleGraph V} (d : G.Dart) :
    gadgetCoreFinset d.symm ⊆ gadgetCoreFinset d := by
  intro x hx
  simp only [gadgetCoreFinset, Finset.mem_map, Finset.mem_univ, true_and, gadgetCoreEmb_apply] at *
  have he : (⟨d.symm.edge, d.symm.edge_mem⟩ : G.edgeSet) = ⟨d.edge, d.edge_mem⟩ :=
    Subtype.ext d.edge_symm
  obtain ⟨i, rfl⟩ := hx; fin_cases i
  exacts [⟨2, rfl⟩, ⟨1, by dsimp [gadgetCoreFun, gadgetX3_def]; rw [he]⟩,
    ⟨0, by simp [gadgetCoreFun]⟩, ⟨7, rfl⟩, ⟨6, rfl⟩,
    ⟨5, by dsimp [gadgetCoreFun, gadgetX8_def]; rw [he]⟩,
    ⟨4, by simp [gadgetCoreFun]⟩, ⟨3, by simp [gadgetCoreFun]⟩]

/-- `gadgetCoreFinset d` is invariant under reversing the dart orientation `d ↦ d.symm`. -/
@[simp] theorem gadgetCoreFinset_symm {G : SimpleGraph V} (d : G.Dart) :
    gadgetCoreFinset d.symm = gadgetCoreFinset d :=
  Finset.Subset.antisymm (gadgetCoreFinset_subset_symm d)
    (by simpa using gadgetCoreFinset_subset_symm d.symm)

@[simp] theorem gadgetCoreSet_symm {G : SimpleGraph V} (d : G.Dart) :
    gadgetCoreSet d.symm = gadgetCoreSet d := by
  rw [← coe_gadgetCoreFinset, ← coe_gadgetCoreFinset, gadgetCoreFinset_symm]

/-- Explicit `8`-term sum formula on `gadgetCoreFinset d`. -/
theorem sum_gadgetCoreFinset {G : SimpleGraph V} (d : G.Dart) (f : GadgetVert G → ℕ) :
    ∑ x ∈ gadgetCoreFinset d, f x =
      f (gadgetX2 d) + f (gadgetX3 d) + f (gadgetX4 d) + f (gadgetX6 d) +
        f (gadgetX7 d) + f (gadgetX8 d) + f (gadgetX9 d) + f (gadgetX10 d) := by
  have huniv : (Finset.univ : Finset (Fin 8)) = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
  rw [gadgetCoreFinset, Finset.sum_map, huniv]
  simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, gadgetCoreEmb_apply]
  dsimp only [gadgetCoreFun]; ac_rfl

/-- Global weight decomposition of any labeling `f : GadgetVert G → ℕ` into original vertices and
disjoint `10`-vertex edge gadgets. -/
theorem kRomanWeight_gadgetGraph [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (f : GadgetVert G → ℕ) :
    kRomanWeight f =
      (∑ u : V, f (.orig u)) + ∑ e : G.edgeSet, ∑ x ∈ internalGadgetFinset e, f x := by
  let origFinset : Finset (GadgetVert G) :=
    Finset.univ.map ⟨GadgetVert.orig, fun _ _ h ↦ by injection h⟩
  let edgeUnion : Finset (GadgetVert G) := Finset.univ.biUnion internalGadgetFinset
  have hdisj : Disjoint origFinset edgeUnion := by
    rw [Finset.disjoint_left]; intro x hx₁ hx₂
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨e, -, hxe⟩ := Finset.mem_biUnion.mp hx₂
    exact orig_notMem_internalGadgetFinset e u hxe
  have hunion : origFinset ∪ edgeUnion = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases x with u | ⟨d, i⟩ | ⟨e, b⟩
    · exact Or.inl (Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩)
    · exact Or.inr (Finset.mem_biUnion.mpr
        ⟨⟨d.edge, d.edge_mem⟩, Finset.mem_univ _, side_mem_internalGadgetFinset.mpr rfl⟩)
    · exact Or.inr (Finset.mem_biUnion.mpr
        ⟨e, Finset.mem_univ e, mid_mem_internalGadgetFinset.mpr rfl⟩)
  rw [kRomanWeight_def, ← hunion, Finset.sum_union hdisj, Finset.sum_map,
    Finset.sum_biUnion fun _ _ _ _ hne ↦ disjoint_internalGadgetFinset hne]
  rfl

/-- Excess contribution `if z < k then c - 1 else 0` sent from a gadget boundary vertex of label `c`
to an adjacent original vertex of label `z`. -/
def endContrib (k z c : ℕ) : ℕ := if z < k then c - 1 else 0

end GadgetSubsets

/-! ### 2. Local Gadget Inequality and Theorem 8 -/

section Theorem8

variable {V W : Type*}

private lemma bound_activeNeighborFinset_iff_sum_sub_one [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {k : ℕ} {f : W → ℕ} {v : W} {S : Finset W}
    (hN : H.neighborFinset v = S) :
    (k + (H.activeNeighborFinset f v).card ≤ f v + ∑ u ∈ H.activeNeighborFinset f v, f u) ↔
      k ≤ f v + ∑ u ∈ S, (f u - 1) := by
  classical
  have hcard : (H.activeNeighborFinset f v).card = ∑ u ∈ S, if 1 ≤ f u then 1 else 0 := by
    rw [H.activeNeighborFinset_def, hN, Finset.card_filter]
  have hsum : ∑ u ∈ H.activeNeighborFinset f v, f u =
      (∑ u ∈ S, if 1 ≤ f u then 1 else 0) + ∑ u ∈ S, (f u - 1) := by
    rw [H.activeNeighborFinset_def, hN,
      Finset.sum_filter_of_ne fun _ _ h ↦ Nat.one_le_iff_ne_zero.mpr h, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> omega
  rw [hcard, hsum]; omega

private lemma bound_activeNeighborFinset_singleton_iff [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {k : ℕ} {f : W → ℕ} {v y : W} (hN : H.neighborFinset v = {y}) :
    (k + (H.activeNeighborFinset f v).card ≤ f v + ∑ u ∈ H.activeNeighborFinset f v, f u) ↔
      k ≤ f v + (f y - 1) := by
  rw [bound_activeNeighborFinset_iff_sum_sub_one hN, Finset.sum_singleton]

private lemma bound_activeNeighborFinset_pair_iff [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {k : ℕ} {f : W → ℕ} {v y₁ y₂ : W}
    (hN : H.neighborFinset v = {y₁, y₂}) (hne : y₁ ≠ y₂) :
    (k + (H.activeNeighborFinset f v).card ≤ f v + ∑ u ∈ H.activeNeighborFinset f v, f u) ↔
      k ≤ f v + (f y₁ - 1) + (f y₂ - 1) := by
  rw [bound_activeNeighborFinset_iff_sum_sub_one hN, Finset.sum_pair hne, add_assoc]

private lemma bound_activeNeighborFinset_triple_iff [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {k : ℕ} {f : W → ℕ} {v y₁ y₂ y₃ : W}
    (hN : H.neighborFinset v = {y₁, y₂, y₃}) (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃) :
    (k + (H.activeNeighborFinset f v).card ≤ f v + ∑ u ∈ H.activeNeighborFinset f v, f u) ↔
      k ≤ f v + (f y₁ - 1) + (f y₂ - 1) + (f y₃ - 1) := by
  have hnotMem : y₁ ∉ ({y₂, y₃} : Finset W) := by simp [h12, h13]
  rw [bound_activeNeighborFinset_iff_sum_sub_one hN, Finset.sum_insert hnotMem,
    Finset.sum_pair h23]; omega

private lemma rdf_deg1 [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {k : ℕ} {f : W → ℕ} (hf : H.IsKRomanDomFn k f) {v y : W}
    (hN : H.neighborFinset v = {y}) :
    k ≤ f v ∨ k ≤ f v + (f y - 1) :=
  (le_or_gt k (f v)).imp_right fun hlt ↦
    (bound_activeNeighborFinset_singleton_iff hN).mp (hf.bound_activeNeighborFinset_of_lt hlt)

private lemma rdf_deg2 [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {k : ℕ} {f : W → ℕ} (hf : H.IsKRomanDomFn k f) {v y₁ y₂ : W}
    (hN : H.neighborFinset v = {y₁, y₂}) (hne : y₁ ≠ y₂) :
    k ≤ f v ∨ k ≤ f v + (f y₁ - 1) + (f y₂ - 1) :=
  (le_or_gt k (f v)).imp_right fun hlt ↦
    (bound_activeNeighborFinset_pair_iff hN hne).mp (hf.bound_activeNeighborFinset_of_lt hlt)

private lemma rdf_deg3 [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {k : ℕ} {f : W → ℕ} (hf : H.IsKRomanDomFn k f) {v y₁ y₂ y₃ : W}
    (hN : H.neighborFinset v = {y₁, y₂, y₃}) (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃) :
    k ≤ f v ∨ k ≤ f v + (f y₁ - 1) + (f y₂ - 1) + (f y₃ - 1) :=
  (le_or_gt k (f v)).imp_right fun hlt ↦
    (bound_activeNeighborFinset_triple_iff hN h12 h13 h23).mp
      (hf.bound_activeNeighborFinset_of_lt hlt)

private lemma top_five_lower_bound {k c₂ c₄ c₆ c₇ c₈ c₉ c₁₀ : ℕ} (hk : 2 ≤ k)
    (hx6 : k ≤ c₆ ∨ k ≤ c₆ + (c₇ - 1)) (hx10 : k ≤ c₁₀ ∨ k ≤ c₁₀ + (c₉ - 1))
    (hx8 : k ≤ c₈ ∨ k ≤ c₈ + (c₇ - 1) + (c₉ - 1))
    (hx7 : k ≤ c₇ ∨ k ≤ c₇ + (c₂ - 1) + (c₆ - 1) + (c₈ - 1))
    (hx9 : k ≤ c₉ ∨ k ≤ c₉ + (c₄ - 1) + (c₁₀ - 1) + (c₈ - 1)) :
    2 * k + 2 ≤ c₆ + c₇ + c₈ + c₉ + c₁₀ ∨
      (2 * k + 1 ≤ c₆ + c₇ + c₈ + c₉ + c₁₀ ∧ 2 ≤ c₂) ∨
      (2 * k + 1 ≤ c₆ + c₇ + c₈ + c₉ + c₁₀ ∧ 2 ≤ c₄) := by
  by_cases hc7 : c₇ = 0 <;> by_cases hc9 : c₉ = 0 <;> omega

private lemma endpoint_contrib_step {k z c₁ c₂ : ℕ} (hk : 2 ≤ k)
    (hx : k ≤ c₁ ∨ k ≤ c₁ + (z - 1) + (c₂ - 1)) :
    (c₁ = 0 ∧ endContrib k z c₁ = 0 ∧ (z ≤ k → 2 ≤ c₂)) ∨
      (1 ≤ c₁ ∧ endContrib k z c₁ + 1 ≤ c₁) := by
  dsimp only [endContrib]; by_cases hc1 : c₁ = 0 <;> split_ifs <;> omega

private lemma mid_three_bound {k c₂ c₃ c₄ : ℕ}
    (hx3 : k ≤ c₃ ∨ k ≤ c₃ + (c₂ - 1) + (c₄ - 1)) :
    k ≤ c₂ + c₃ + c₄ ∧ (2 ≤ c₂ → k + 1 ≤ c₂ + c₃ + c₄) ∧
      (2 ≤ c₄ → k + 1 ≤ c₂ + c₃ + c₄) ∧ (2 ≤ c₂ → 2 ≤ c₄ → k + 2 ≤ c₂ + c₃ + c₄) := by
  omega

private lemma bottom_five_lower_bound {k zu zv c₁ c₂ c₃ c₄ c₅ top : ℕ} (hk : 2 ≤ k)
    (htop : 2 * k + 2 ≤ top ∨ (2 * k + 1 ≤ top ∧ 2 ≤ c₂) ∨ (2 * k + 1 ≤ top ∧ 2 ≤ c₄))
    (hx3 : k ≤ c₃ ∨ k ≤ c₃ + (c₂ - 1) + (c₄ - 1))
    (hx1 : k ≤ c₁ ∨ k ≤ c₁ + (zu - 1) + (c₂ - 1))
    (hx5 : k ≤ c₅ ∨ k ≤ c₅ + (zv - 1) + (c₄ - 1)) :
    (3 * k + 2) + endContrib k zu c₁ + endContrib k zv c₅ +
        (if zu ≤ k ∧ zv ≤ k then 1 else 0) ≤
      c₁ + c₂ + c₃ + c₄ + c₅ + top := by
  have he1 := endpoint_contrib_step hk hx1
  have he5 := endpoint_contrib_step hk hx5
  have hm := mid_three_bound hx3
  generalize endContrib k zu c₁ = ec₁ at he1 ⊢; generalize endContrib k zv c₅ = ec₅ at he5 ⊢
  clear hx1 hx5 hx3; split_ifs <;> omega

/-- Universal local `[k]`-Roman weight bound on each `10`-vertex edge gadget (`2 ≤ k`): for every
`[k]`-RDF `f` of `gadgetGraph G` and every dart `d : G.Dart`, the internal gadget weight is at
least `3k + 2` plus the boundary contributions toward `d.fst` and `d.snd` plus `1` if neither
endpoint has label `k + 1`. -/
theorem internalGadget_sum_ge [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) {f : GadgetVert G → ℕ}
    (hf : (gadgetGraph G).IsKRomanDomFn k f) (d : G.Dart) :
    (3 * k + 2) + endContrib k (f (.orig d.fst)) (f (gadgetX1 d)) +
        endContrib k (f (.orig d.snd)) (f (gadgetX5 d)) +
        (if f (.orig d.fst) ≤ k ∧ f (.orig d.snd) ≤ k then 1 else 0) ≤
      ∑ x ∈ internalGadgetFinset ⟨d.edge, d.edge_mem⟩, f x := by
  have hds : d ≠ d.symm := d.symm_ne.symm
  have he_symm : (⟨d.symm.edge, d.symm.edge_mem⟩ : G.edgeSet) = ⟨d.edge, d.edge_mem⟩ :=
    Subtype.ext d.edge_symm
  have hN8 : (gadgetGraph G).neighborFinset (gadgetX8 d) = {gadgetX7 d, gadgetX9 d} := by
    simpa using neighborFinset_gadgetGraph_mid_of_dart G d true
  have hN3 : (gadgetGraph G).neighborFinset (gadgetX3 d) = {gadgetX2 d, gadgetX4 d} := by
    simpa using neighborFinset_gadgetGraph_mid_of_dart G d false
  have hx6 := rdf_deg1 hf (neighborFinset_gadgetGraph_side_three G d)
  have hx10 := rdf_deg1 hf (neighborFinset_gadgetGraph_side_three G d.symm)
  have hx8 := rdf_deg2 hf hN8 (by simp [hds])
  have hx3 := rdf_deg2 hf hN3 (by simp [hds])
  have hx7 := rdf_deg3 hf (neighborFinset_gadgetGraph_side_two G d) (by simp) (by simp) (by simp)
  have hx9 := rdf_deg3 hf (he_symm ▸ neighborFinset_gadgetGraph_side_two G d.symm)
    (by simp) (by simp) (by simp)
  have hx1 := rdf_deg2 hf (neighborFinset_gadgetGraph_side_zero G d) (by simp)
  have hx5 := rdf_deg2 hf (neighborFinset_gadgetGraph_side_zero G d.symm) (by simp)
  have hsymm_fst : d.symm.fst = d.snd := rfl; rw [hsymm_fst] at hx5
  have hbot := bottom_five_lower_bound hk (top_five_lower_bound hk hx6 hx10 hx8 hx7 hx9)
    hx3 hx1 hx5
  rw [sum_internalGadgetFinset_of_dart]
  dsimp only [gadgetX1_def, gadgetX2_def, gadgetX3_def, gadgetX4_def, gadgetX5_def, gadgetX6_def,
    gadgetX7_def, gadgetX8_def, gadgetX9_def, gadgetX10_def] at hbot ⊢
  omega

private lemma orig_vertex_contrib_bound [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {f : GadgetVert G → ℕ}
    (hf : (gadgetGraph G).IsKRomanDomFn k f) (z : V) :
    k + (if f (.orig z) = k + 1 then 1 else 0) ≤
      f (.orig z) + ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = z),
        endContrib k (f (.orig z)) (f (gadgetX1 d)) := by
  rcases lt_trichotomy (f (.orig z)) k with hlt | heq | hgt
  · have hb := (bound_activeNeighborFinset_iff_sum_sub_one
      (neighborFinset_gadgetGraph_orig G z)).mp (hf.bound_activeNeighborFinset_of_lt hlt)
    rw [Finset.sum_map] at hb
    have hnot : f (.orig z) ≠ k + 1 := by omega
    have hcongr : ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = z),
        endContrib k (f (.orig z)) (f (gadgetX1 d)) =
        ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = z), (f (.side d 0) - 1) :=
      Finset.sum_congr rfl fun d _ ↦ by simp [endContrib, hlt]
    rw [hcongr]; simp only [hnot, ↓reduceIte, add_zero]; exact hb
  · simp [endContrib, heq]
  · have hfk1 : f (.orig z) = k + 1 := by have := hf.le_add_one (.orig z); omega
    simp [endContrib, hfk1]

lemma exists_dart_of_edge {G : SimpleGraph V} (e : G.edgeSet) : ∃ d : G.Dart, d.edge = e.1 := by
  rcases e with ⟨s, hs⟩; induction s using Sym2.ind with | _ u v => exact ⟨⟨(u, v), hs⟩, rfl⟩

/-- Arbitrary chosen dart representing an undirected edge `e : G.edgeSet`. -/
noncomputable def repDart {G : SimpleGraph V} (e : G.edgeSet) : G.Dart :=
  (exists_dart_of_edge e).choose

lemma repDart_edge {G : SimpleGraph V} (e : G.edgeSet) : (repDart e).edge = e.1 :=
  (exists_dart_of_edge e).choose_spec

@[simp] lemma repDart_edgeSet {G : SimpleGraph V} (e : G.edgeSet) :
    (⟨(repDart e).edge, (repDart e).edge_mem⟩ : G.edgeSet) = e :=
  Subtype.ext (repDart_edge e)

private lemma sum_dart_eq_sum_edgeSet [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (g : G.Dart → ℕ) :
    ∑ d : G.Dart, g d = ∑ e : G.edgeSet, (g (repDart e) + g (repDart e).symm) := by
  classical
  rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset G.Dart))
    (g := fun d : G.Dart ↦ (⟨d.edge, d.edge_mem⟩ : G.edgeSet)) (f := g)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hpair : Finset.univ.filter (fun d : G.Dart ↦ (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = e) =
      {repDart e, (repDart e).symm} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff, Finset.mem_insert,
      Finset.mem_singleton]
    rw [← repDart_edge e, dart_edge_eq_iff]
  rw [hpair, Finset.sum_pair (repDart e).symm_ne.symm]

/-- Global weight lower bound for any `[k]`-RDF of `gadgetGraph G` (`2 ≤ k`). -/
theorem vertexCover_bound_le_kRomanWeight_gadgetGraph [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) {f : GadgetVert G → ℕ}
    (hf : (gadgetGraph G).IsKRomanDomFn k f) :
    G.vertexCoverNum.toNat + k * Fintype.card V + (3 * k + 2) * G.edgeFinset.card ≤
      kRomanWeight f := by
  classical
  let ecDart : G.Dart → ℕ := fun d ↦ endContrib k (f (.orig d.fst)) (f (gadgetX1 d))
  have horig_sum : ∑ z : V, (k + if f (.orig z) = k + 1 then 1 else 0) ≤
      (∑ z : V, f (.orig z)) + ∑ d : G.Dart, ecDart d := by
    have h1 := Finset.sum_le_sum fun z (_ : z ∈ (Finset.univ : Finset V)) ↦
      orig_vertex_contrib_bound hf z
    conv_rhs at h1 => rw [Finset.sum_add_distrib]
    have hfib : ∑ z : V, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = z),
        endContrib k (f (.orig z)) (f (gadgetX1 d)) = ∑ d : G.Dart, ecDart d := by
      have hcongr : ∀ z : V, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = z),
          endContrib k (f (.orig z)) (f (gadgetX1 d)) =
          ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = z), ecDart d := fun z ↦
        Finset.sum_congr rfl fun d hd ↦ by dsimp only [ecDart]; rw [(Finset.mem_filter.mp hd).2]
      simp_rw [hcongr]; exact Finset.sum_fiberwise Finset.univ (·.fst) ecDart
    rwa [hfib] at h1
  let uncovPred : G.edgeSet → Prop := fun e ↦
    f (.orig (repDart e).fst) ≤ k ∧ f (.orig (repDart e).snd) ≤ k
  have hedge_sum : ∑ e : G.edgeSet,
      ((3 * k + 2) + (ecDart (repDart e) + ecDart (repDart e).symm) +
        if uncovPred e then 1 else 0) ≤
      ∑ e : G.edgeSet, ∑ x ∈ internalGadgetFinset e, f x := by
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hloc := internalGadget_sum_ge hk hf (repDart e)
    have hsfst : (repDart e).symm.fst = (repDart e).snd := rfl
    rw [repDart_edgeSet] at hloc
    dsimp only [ecDart, uncovPred, gadgetX1_def, gadgetX5_def] at hloc ⊢; rw [hsfst]; omega
  let D : Finset V := Finset.univ.filter fun z : V ↦ f (.orig z) = k + 1
  let U : Finset G.edgeSet := Finset.univ.filter uncovPred
  have hD_sum : ∑ z : V, (k + if f (.orig z) = k + 1 then 1 else 0) =
      k * Fintype.card V + D.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
      ← Finset.card_filter]
  have hE_sum : ∑ e : G.edgeSet,
      ((3 * k + 2) + (ecDart (repDart e) + ecDart (repDart e).symm) +
        if uncovPred e then 1 else 0) =
      (3 * k + 2) * G.edgeFinset.card + (∑ d : G.Dart, ecDart d) + U.card := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ← G.edgeFinset_card, smul_eq_mul, mul_comm, ← sum_dart_eq_sum_edgeSet, ← Finset.card_filter]
  let C' : Finset V := D ∪ U.image fun e ↦ (repDart e).fst
  have hC'_vc : G.IsVertexCover (C' : Set V) := by
    intro u v hadj
    let e : G.edgeSet := ⟨s(u, v), hadj⟩
    have hends := dart_edge_eq_mk'_iff'.mp (repDart_edge e)
    by_cases hunc : uncovPred e
    · have hmem : (repDart e).fst ∈ C' := Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hunc⟩))
      rcases hends with ⟨hu, _⟩ | ⟨hv, _⟩ <;> [exact Or.inl (hu ▸ hmem); exact Or.inr (hv ▸ hmem)]
    · have hgt : f (.orig (repDart e).fst) = k + 1 ∨ f (.orig (repDart e).snd) = k + 1 := by
        have h1 := hf.le_add_one (.orig (repDart e).fst)
        have h2 := hf.le_add_one (.orig (repDart e).snd)
        simp only [uncovPred, not_and_or, not_le] at hunc; omega
      rcases hgt with hfst | hsnd
      · have hmem : (repDart e).fst ∈ C' :=
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfst⟩)
        rcases hends with ⟨hu, _⟩ | ⟨hv, _⟩ <;> [exact Or.inl (hu ▸ hmem); exact Or.inr (hv ▸ hmem)]
      · have hmem : (repDart e).snd ∈ C' :=
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsnd⟩)
        rcases hends with ⟨_, hv⟩ | ⟨_, hu⟩ <;> [exact Or.inr (hv ▸ hmem); exact Or.inl (hu ▸ hmem)]
  have hvc_le : G.vertexCoverNum.toNat ≤ D.card + U.card := by
    have h1 : G.vertexCoverNum ≤ (C'.card : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard]; exact hC'_vc.vertexCoverNum_le
    rw [← ENat.natCast_toNat G.vertexCoverNum_ne_top_of_finite] at h1
    have h2 : G.vertexCoverNum.toNat ≤ C'.card := by exact_mod_cast h1
    exact h2.trans ((Finset.card_union_le D _).trans (Nat.add_le_add_left Finset.card_image_le _))
  rw [kRomanWeight_gadgetGraph]; rw [hD_sum] at horig_sum; rw [hE_sum] at hedge_sum; omega

/-- Lower bound $\tau(G) + k |V(G)| + (3k + 2)|E(G)| \le \gamma_{[kR]}(\mathrm{gadgetGraph}(G))$
for `2 ≤ k`. -/
theorem vertexCover_bound_le_kRomanDomNum_gadgetGraph [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) :
    G.vertexCoverNum.toNat + k * Fintype.card V + (3 * k + 2) * G.edgeFinset.card ≤
      (gadgetGraph G).kRomanDomNum k := by
  obtain ⟨f, hf, hwf⟩ := (gadgetGraph G).exists_isMinKRomanDomFn k
  exact hwf ▸ vertexCover_bound_le_kRomanWeight_gadgetGraph hk hf

/-- Chosen dart representing `e : G.edgeSet` whose head `snd` belongs to a vertex cover `C`. -/
noncomputable def coverDart {G : SimpleGraph V} {C : Set V} (_hC : G.IsVertexCover C)
    (e : G.edgeSet) : G.Dart := by
  classical exact if (repDart e).snd ∈ C then repDart e else (repDart e).symm

lemma coverDart_edge {G : SimpleGraph V} {C : Set V} (hC : G.IsVertexCover C) (e : G.edgeSet) :
    (coverDart hC e).edge = e.1 := by
  classical unfold coverDart; split_ifs
  exacts [repDart_edge e, (repDart e).edge_symm.trans (repDart_edge e)]

@[simp] lemma coverDart_edgeSet {G : SimpleGraph V} {C : Set V} (hC : G.IsVertexCover C)
    (e : G.edgeSet) :
    (⟨(coverDart hC e).edge, (coverDart hC e).edge_mem⟩ : G.edgeSet) = e :=
  Subtype.ext (coverDart_edge hC e)

lemma coverDart_snd_mem {G : SimpleGraph V} {C : Set V} (hC : G.IsVertexCover C) (e : G.edgeSet) :
    (coverDart hC e).snd ∈ C := by
  classical unfold coverDart; split_ifs with hsnd
  exacts [hsnd, (hC (repDart e).adj).resolve_right hsnd]

/-- Canonical `[k]`-IRDF on `gadgetGraph G` constructed from a vertex cover `C` of `G`. -/
noncomputable def gadgetCoverFn {G : SimpleGraph V} {C : Set V} (hC : G.IsVertexCover C) (k : ℕ) :
    GadgetVert G → ℕ := fun x ↦ by
  classical
  exact match x with
  | .orig z => if z ∈ C then k + 1 else k
  | .side d i =>
      let d_e := coverDart hC ⟨d.edge, d.edge_mem⟩
      if d = d_e ∧ i = 1 then k + 1 else if d = d_e ∧ i = 3 then k
      else if d = d_e.symm ∧ i = 2 then k + 1 else 0
  | .mid _ _ => 0

lemma gadgetCoverFn_orig {G : SimpleGraph V} {C : Set V} [DecidablePred (· ∈ C)]
    (hC : G.IsVertexCover C) (k : ℕ) (z : V) :
    gadgetCoverFn hC k (.orig z) = if z ∈ C then k + 1 else k := by
  unfold gadgetCoverFn; dsimp only; split_ifs <;> omega

@[simp] lemma gadgetCoverFn_mid {G : SimpleGraph V} {C : Set V} (hC : G.IsVertexCover C) (k : ℕ)
    (e : G.edgeSet) (b : Bool) :
    gadgetCoverFn hC k (.mid e b) = 0 := rfl

lemma gadgetCoverFn_coverDart_values {G : SimpleGraph V} {C : Set V} (hC : G.IsVertexCover C)
    (k : ℕ) {e : G.edgeSet} {d : G.Dart} (hd : d = coverDart hC e) :
    gadgetCoverFn hC k (gadgetX1 d) = 0 ∧ gadgetCoverFn hC k (gadgetX2 d) = k + 1 ∧
    gadgetCoverFn hC k (gadgetX3 d) = 0 ∧ gadgetCoverFn hC k (gadgetX4 d) = 0 ∧
    gadgetCoverFn hC k (gadgetX5 d) = 0 ∧ gadgetCoverFn hC k (gadgetX6 d) = k ∧
    gadgetCoverFn hC k (gadgetX7 d) = 0 ∧ gadgetCoverFn hC k (gadgetX8 d) = 0 ∧
    gadgetCoverFn hC k (gadgetX9 d) = k + 1 ∧ gadgetCoverFn hC k (gadgetX10 d) = 0 := by
  subst hd
  have hds : coverDart hC e ≠ (coverDart hC e).symm := (coverDart hC e).symm_ne.symm
  have hd_eq : coverDart hC ⟨(coverDart hC e).edge, (coverDart hC e).edge_mem⟩ = coverDart hC e :=
    congrArg (coverDart hC) (coverDart_edgeSet hC e)
  have hd_symm_eq : coverDart hC ⟨(coverDart hC e).symm.edge, (coverDart hC e).symm.edge_mem⟩ =
      coverDart hC e :=
    congrArg (coverDart hC)
      ((Subtype.ext (coverDart hC e).edge_symm).trans (coverDart_edgeSet hC e))
  unfold gadgetCoverFn
  dsimp only [gadgetX1_def, gadgetX2_def, gadgetX3_def, gadgetX4_def, gadgetX5_def, gadgetX6_def,
    gadgetX7_def, gadgetX8_def, gadgetX9_def, gadgetX10_def]
  rw [hd_eq, hd_symm_eq]; simp [hds, hds.symm]

/-- For `1 ≤ k` and any vertex cover `C` of `G`, `gadgetCoverFn hC k` is an independent `[k]`-Roman
dominating function of `gadgetGraph G`. -/
theorem isIndepKRomanDomFn_gadgetCoverFn [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Set V} (hC : G.IsVertexCover C) {k : ℕ} (hk : 1 ≤ k) :
    IsIndepKRomanDomFn (gadgetGraph G) k (gadgetCoverFn hC k) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [isKRomanDomFn_iff_activeNeighborFinset]
    refine ⟨fun x ↦ ?_, fun x hx_lt ↦ ?_⟩
    · rcases x with z | ⟨d, i⟩ | ⟨e, b⟩
      · rw [gadgetCoverFn_orig]; split_ifs <;> omega
      · dsimp only [gadgetCoverFn]; split_ifs <;> omega
      · simp
    · rcases x with z | ⟨d, i⟩ | ⟨e, b⟩
      · rw [gadgetCoverFn_orig] at hx_lt; split_ifs at hx_lt <;> omega
      · let e : G.edgeSet := ⟨d.edge, d.edge_mem⟩
        let d_e := coverDart hC e
        obtain ⟨_, hv2, _, _, _, hv6, _, _, hv9, _⟩ :=
          gadgetCoverFn_coverDart_values hC k (e := e) (d := d_e) rfl
        have hd_or : d = d_e ∨ d = d_e.symm :=
          (dart_edge_eq_iff d d_e).mp (coverDart_edge hC e).symm
        rcases hd_or with hEq | hEq <;> rw [hEq] at hx_lt ⊢ <;> fin_cases i
        · exact bound_activeNeighborFinset_of_adj_eq_succ (w := gadgetX2 d_e) ⟨rfl, Or.inl rfl⟩ hv2
        · change gadgetCoverFn hC k (gadgetX2 d_e) < k at hx_lt; omega
        · exact bound_activeNeighborFinset_of_adj_eq_succ (w := gadgetX2 d_e) ⟨rfl, Or.inr rfl⟩ hv2
        · change gadgetCoverFn hC k (gadgetX6 d_e) < k at hx_lt; omega
        · have hsnd : gadgetCoverFn hC k (.orig d_e.symm.fst) = k + 1 := by
            change gadgetCoverFn hC k (.orig d_e.snd) = k + 1
            rw [gadgetCoverFn_orig]; split_ifs with hm
            exacts [rfl, absurd (coverDart_snd_mem hC e) hm]
          exact bound_activeNeighborFinset_of_adj_eq_succ (w := .orig d_e.symm.fst) ⟨rfl, rfl⟩ hsnd
        · exact bound_activeNeighborFinset_of_adj_eq_succ (w := gadgetX9 d_e) ⟨rfl, Or.inl rfl⟩ hv9
        · change gadgetCoverFn hC k (gadgetX9 d_e) < k at hx_lt; omega
        · exact bound_activeNeighborFinset_of_adj_eq_succ (w := gadgetX9 d_e) ⟨rfl, Or.inr rfl⟩ hv9
      · let d_e := coverDart hC e
        obtain ⟨_, hv2, _, _, _, _, _, _, hv9, _⟩ :=
          gadgetCoverFn_coverDart_values hC k (e := e) (d := d_e) rfl
        have he_edge : e.1 = d_e.edge := (coverDart_edge hC e).symm
        have he_symm_edge : e.1 = d_e.symm.edge := he_edge.trans d_e.edge_symm.symm
        cases b
        exacts [bound_activeNeighborFinset_of_adj_eq_succ
            (w := gadgetX2 d_e) ⟨he_edge, Or.inl ⟨rfl, rfl⟩⟩ hv2,
          bound_activeNeighborFinset_of_adj_eq_succ
            (w := gadgetX9 d_e) ⟨he_symm_edge, Or.inr ⟨rfl, rfl⟩⟩ hv9]
  · intro x hx y hy _ hadj
    change 1 ≤ gadgetCoverFn hC k x at hx; change 1 ≤ gadgetCoverFn hC k y at hy
    rcases x with u | ⟨d₁, i⟩ | ⟨e₁, b₁⟩ <;> rcases y with v | ⟨d₂, j⟩ | ⟨e₂, b₂⟩
    · exact hadj
    · obtain ⟨_, rfl⟩ := hadj; dsimp only [gadgetCoverFn] at hy; split_ifs at hy with h1 h2 h3
      exacts [absurd h1.2 (by decide), absurd h2.2 (by decide), absurd h3.2 (by decide), by omega]
    · exact hadj
    · obtain ⟨_, rfl⟩ := hadj; dsimp only [gadgetCoverFn] at hx; split_ifs at hx with h1 h2 h3
      exacts [absurd h1.2 (by decide), absurd h2.2 (by decide), absurd h3.2 (by decide), by omega]
    · obtain ⟨rfl, hstep⟩ := hadj
      let e : G.edgeSet := ⟨d₁.edge, d₁.edge_mem⟩
      let d_e := coverDart hC e
      obtain ⟨hv1, hv2, _, hv4, hv5, hv6, hv7, _, hv9, hv10⟩ :=
        gadgetCoverFn_coverDart_values hC k (e := e) (d := d_e) rfl
      have hd_or : d₁ = d_e ∨ d₁ = d_e.symm :=
        (dart_edge_eq_iff d₁ d_e).mp (coverDart_edge hC e).symm
      rcases hd_or with hEq | hEq <;> rw [hEq] at hx hy <;> fin_cases i <;> fin_cases j <;>
        simp_all [gadgetX1_def, gadgetX2_def, gadgetX6_def, gadgetX7_def]
    · simp [gadgetCoverFn_mid] at hy
    · exact hadj
    · simp [gadgetCoverFn_mid] at hx
    · exact hadj

/-- Exact weight formula for `gadgetCoverFn hC k`. -/
theorem kRomanWeight_gadgetCoverFn [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {C : Set V} [DecidablePred (· ∈ C)] (hC : G.IsVertexCover C) (k : ℕ) :
    kRomanWeight (gadgetCoverFn hC k) =
      (Finset.univ.filter (· ∈ C)).card + k * Fintype.card V + (3 * k + 2) * G.edgeFinset.card := by
  classical
  rw [kRomanWeight_gadgetGraph]
  have horig : ∑ z : V, gadgetCoverFn hC k (.orig z) =
      (Finset.univ.filter (· ∈ C)).card + k * Fintype.card V := by
    have hsplit : ∀ z : V, gadgetCoverFn hC k (.orig z) = k + if z ∈ C then 1 else 0 := fun z ↦ by
      rw [gadgetCoverFn_orig]; split_ifs <;> omega
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
      ← Finset.card_filter, add_comm]
  have hedge : ∑ e : G.edgeSet, ∑ x ∈ internalGadgetFinset e, gadgetCoverFn hC k x =
      (3 * k + 2) * G.edgeFinset.card := by
    have hper : ∀ e : G.edgeSet, ∑ x ∈ internalGadgetFinset e, gadgetCoverFn hC k x = 3 * k + 2 :=
      fun e ↦ by
        let d_e := coverDart hC e
        obtain ⟨hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10⟩ :=
          gadgetCoverFn_coverDart_values hC k (e := e) (d := d_e) rfl
        rw [(coverDart_edgeSet hC e).symm, sum_internalGadgetFinset_of_dart d_e]; omega
    simp_rw [hper]
    rw [Finset.sum_const, Finset.card_univ, ← G.edgeFinset_card, smul_eq_mul, mul_comm]
  rw [horig, hedge]

private lemma exists_min_vertexCover_finset [Finite V] (G : SimpleGraph V) :
    ∃ Cf : Finset V, G.IsVertexCover (Cf : Set V) ∧ Cf.card = G.vertexCoverNum.toNat := by
  classical
  cases nonempty_fintype V
  obtain ⟨C, hC_encard, hC⟩ := G.vertexCoverNum_exists
  refine ⟨Finset.univ.filter (· ∈ C), by convert hC; ext z; simp, ?_⟩
  have hcast : ((Finset.univ.filter (· ∈ C)).card : ℕ∞) = (G.vertexCoverNum.toNat : ℕ∞) := by
    rw [← Set.encard_coe_eq_coe_finsetCard,
      show ((Finset.univ.filter (· ∈ C) : Finset V) : Set V) = C by ext z; simp,
      hC_encard, ENat.natCast_toNat G.vertexCoverNum_ne_top_of_finite]
  exact_mod_cast hcast

/-- Upper bound $i_{[kR]}(\mathrm{gadgetGraph}(G)) \le \tau(G) + k |V(G)| + (3k + 2)|E(G)|$ for all
`1 ≤ k`. -/
theorem indepKRomanDomNum_gadgetGraph_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    indepKRomanDomNum (gadgetGraph G) k ≤
      G.vertexCoverNum.toNat + k * Fintype.card V + (3 * k + 2) * G.edgeFinset.card := by
  classical
  obtain ⟨Cf, hC, hCf_card⟩ := exists_min_vertexCover_finset G
  have hfilter : Finset.univ.filter (· ∈ (Cf : Set V)) = Cf := by ext z; simp
  exact (indepKRomanDomNum_le_of_isIndepKRomanDomFn
    (isIndepKRomanDomFn_gadgetCoverFn hC hk)).trans_eq
    ((kRomanWeight_gadgetCoverFn hC k).trans (by rw [hfilter, hCf_card]))

/-- Exact `[k]`-Roman domination number of `gadgetGraph G` for every finite graph `G` and `2 ≤ k`:
$\gamma_{[kR]}(\mathrm{gadgetGraph}(G)) = \tau(G) + k |V(G)| + (3k + 2)|E(G)|$. -/
theorem kRomanDomNum_gadgetGraph [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) :
    (gadgetGraph G).kRomanDomNum k =
      G.vertexCoverNum.toNat + k * Fintype.card V + (3 * k + 2) * G.edgeFinset.card :=
  le_antisymm ((kRomanDomNum_le_indepKRomanDomNum (gadgetGraph G) k).trans
    (indepKRomanDomNum_gadgetGraph_le G (by omega)))
    (vertexCover_bound_le_kRomanDomNum_gadgetGraph G hk)

/-- Exact independent `[k]`-Roman domination number of `gadgetGraph G` for every finite graph `G`
and `2 ≤ k`:
$i_{[kR]}(\mathrm{gadgetGraph}(G)) = \tau(G) + k |V(G)| + (3k + 2)|E(G)|$. -/
theorem indepKRomanDomNum_gadgetGraph [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) :
    indepKRomanDomNum (gadgetGraph G) k =
      G.vertexCoverNum.toNat + k * Fintype.card V + (3 * k + 2) * G.edgeFinset.card :=
  le_antisymm (indepKRomanDomNum_gadgetGraph_le G (by omega))
    ((vertexCover_bound_le_kRomanDomNum_gadgetGraph G hk).trans
      (kRomanDomNum_le_indepKRomanDomNum (gadgetGraph G) k))

/-- For every finite graph `G` and `2 ≤ k`, the `[k]`-Roman and independent `[k]`-Roman domination
numbers of $\mathrm{gadgetGraph}(G)$ coincide:
$\gamma_{[kR]}(\mathrm{gadgetGraph}(G)) = i_{[kR]}(\mathrm{gadgetGraph}(G))$. -/
theorem kRomanDomNum_gadgetGraph_eq_indepKRomanDomNum [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) :
    (gadgetGraph G).kRomanDomNum k = indepKRomanDomNum (gadgetGraph G) k :=
  (kRomanDomNum_gadgetGraph G hk).trans (indepKRomanDomNum_gadgetGraph G hk).symm

end Theorem8

/-! ### 3. Repaired Lemmas 6 and 7 -/

section RepairedLemmas

variable {V W : Type*}

private lemma isKRomanDomFn_of_local_relabel [Fintype W] {H : SimpleGraph W} {k : ℕ}
    {f f' : W → ℕ} (hf : H.IsKRomanDomFn k f) (S : Finset W)
    (hle : ∀ u, f' u ≤ k + 1) (heq : ∀ u, u ∉ S → f' u = f u)
    (hdom : ∀ u, u ∈ S ∨ (∃ y ∈ S, H.Adj u y) → k ≤ f' u ∨ ∃ w, H.Adj u w ∧ f' w = k + 1) :
    H.IsKRomanDomFn k f' := by
  classical
  rw [isKRomanDomFn_iff_activeNeighborFinset]
  refine ⟨hle, fun u hu_lt ↦ ?_⟩
  by_cases hhit : u ∈ S ∨ ∃ y ∈ S, H.Adj u y
  · rcases hdom u hhit with hge | ⟨w, hadj, hfw⟩
    exacts [by omega, bound_activeNeighborFinset_of_adj_eq_succ hadj hfw]
  · push Not at hhit
    obtain ⟨huS, hno_nb⟩ := hhit
    have hfu : f' u = f u := heq u huS
    have han : H.activeNeighborFinset f' u = H.activeNeighborFinset f u := by
      ext y; simp only [mem_activeNeighborFinset]
      exact and_congr_right fun huy ↦ by rw [heq y (fun hyS ↦ hno_nb y hyS huy)]
    have hsum : ∑ y ∈ H.activeNeighborFinset f u, f' y = ∑ y ∈ H.activeNeighborFinset f u, f y :=
      Finset.sum_congr rfl fun y hy ↦
        heq y (fun hyS ↦ hno_nb y hyS (mem_activeNeighborFinset.mp hy).1)
    rw [han, hsum, hfu]; exact hf.bound_activeNeighborFinset_of_lt (hfu ▸ hu_lt)

private lemma kRomanWeight_update_gadget [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (f : GadgetVert G → ℕ) (w : GadgetVert G) (a : ℕ) :
    f w + kRomanWeight (Function.update f w a) = a + kRomanWeight f := by
  have h1 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ w)).symm
  have h2 := (Finset.add_sum_erase Finset.univ (Function.update f w a) (Finset.mem_univ w)).symm
  have hsum : ∑ x ∈ Finset.univ.erase w, Function.update f w a x =
      ∑ x ∈ Finset.univ.erase w, f x :=
    Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.ne_of_mem_erase hx) a f
  simp only [kRomanWeight_def, Function.update_self] at *; omega

private lemma leaf_pair_single_dart [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) {f : GadgetVert G → ℕ}
    (hf : (gadgetGraph G).IsMinKRomanDomFn k f) (hne1 : ∀ w, f w ≠ 1)
    (hleaf : ∀ w, (gadgetGraph G).degree w = 1 → f w = 0 ∨ f w = k) (d : G.Dart) :
    (f (gadgetX6 d) = 0 ∧ f (gadgetX7 d) = k + 1) ∨
      (f (gadgetX6 d) = k ∧ f (gadgetX7 d) = 0) := by
  have hdeg6 : (gadgetGraph G).degree (gadgetX6 d) = 1 := degree_gadgetGraph_side_three G d
  have hx6 := rdf_deg1 hf.1 (neighborFinset_gadgetGraph_side_three G d)
  have h7_le := hf.1.le_add_one (gadgetX7 d)
  rcases hleaf (gadgetX6 d) hdeg6 with h6_0 | h6_k
  · refine Or.inl ⟨h6_0, ?_⟩
    dsimp only [gadgetX6_def, gadgetX7_def] at h6_0 hx6 h7_le ⊢; omega
  · refine Or.inr ⟨h6_k, ?_⟩
    by_contra h7_ne0
    have h7_ge2 : 2 ≤ f (gadgetX7 d) := by have := hne1 (gadgetX7 d); omega
    let x₆ := gadgetX6 d; let x₇ := gadgetX7 d
    have hne67 : x₆ ≠ x₇ := by simp [x₆, x₇]
    let f₁ := Function.update f x₆ 0; let f' := Function.update f₁ x₇ (k + 1)
    have hf'7 : f' x₇ = k + 1 := Function.update_self x₇ (k + 1) f₁
    have hf'_rdf : (gadgetGraph G).IsKRomanDomFn k f' :=
      isKRomanDomFn_of_local_relabel hf.1 {x₆, x₇}
        (fun u ↦ by
          rcases eq_or_ne u x₇ with rfl | hu7
          · simp [f']
          · rcases eq_or_ne u x₆ with rfl | hu6
            exacts [by simp [f', hu7, f₁], by simp [f', hu7, f₁, hu6, hf.1.le_add_one _]])
        (fun u hu ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
          simp [f', hu.2, f₁, hu.1])
        (fun u hhit ↦ by
          rcases eq_or_ne u x₇ with rfl | hu7
          · exact Or.inl (by omega)
          · right; refine ⟨x₇, ?_, hf'7⟩
            rcases hhit with hm | ⟨y, hm, huy⟩ <;>
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            · rcases hm with rfl | hEq; exacts [⟨rfl, Or.inr rfl⟩, (hu7 hEq).elim]
            · rcases hm with rfl | rfl
              · have hm' := ((gadgetGraph G).mem_neighborFinset x₆ u).mpr huy.symm
                rw [neighborFinset_gadgetGraph_side_three G d, Finset.mem_singleton] at hm'
                exact (hu7 hm').elim
              · exact huy)
    have hup1 := kRomanWeight_update_gadget f x₆ 0
    have hup2 := kRomanWeight_update_gadget f₁ x₇ (k + 1)
    have hf₁7 : f₁ x₇ = f x₇ := Function.update_of_ne hne67.symm 0 f
    rw [hf₁7] at hup2
    have hle := hf.le_kRomanWeight hf'_rdf
    dsimp only [f₁, f', x₆, x₇] at hup1 hup2 hle ⊢; omega

/-- For `2 ≤ k`, every minimum `[k]`-RDF `f` of `gadgetGraph G` that avoids label `1` and assigns
leaves label `0` or `k` satisfies $(f(x_6^d), f(x_7^d)) \in \{(0, k + 1), (k, 0)\}$ and
$(f(x_9^d), f(x_{10}^d)) \in \{(k + 1, 0), (0, k)\}$ on every dart `d : G.Dart`. -/
theorem gadget_leaf_pair_of_normalized [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) {f : GadgetVert G → ℕ}
    (hf : (gadgetGraph G).IsMinKRomanDomFn k f) (hne1 : ∀ w, f w ≠ 1)
    (hleaf : ∀ w, (gadgetGraph G).degree w = 1 → f w = 0 ∨ f w = k) (d : G.Dart) :
    ((f (gadgetX6 d) = 0 ∧ f (gadgetX7 d) = k + 1) ∨
        (f (gadgetX6 d) = k ∧ f (gadgetX7 d) = 0)) ∧
      ((f (gadgetX9 d) = k + 1 ∧ f (gadgetX10 d) = 0) ∨
        (f (gadgetX9 d) = 0 ∧ f (gadgetX10 d) = k)) :=
  ⟨leaf_pair_single_dart hk hf hne1 hleaf d,
    (leaf_pair_single_dart hk hf hne1 hleaf d.symm).imp (fun h ↦ ⟨h.2, h.1⟩) (fun h ↦ ⟨h.2, h.1⟩)⟩

/-- For `3 ≤ k`, no minimum `[k]`-RDF `f` of `gadgetGraph G` can assign
`(f(x₆), f(x₇), f(x₉), f(x₁₀)) = (k, 0, 0, k)` on any dart `d`. -/
theorem not_gadget_both_leaves_eq_k_of_isMinKRomanDomFn [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) {f : GadgetVert G → ℕ}
    (hf : (gadgetGraph G).IsMinKRomanDomFn k f) (d : G.Dart) :
    ¬ (f (gadgetX6 d) = k ∧ f (gadgetX7 d) = 0 ∧ f (gadgetX9 d) = 0 ∧ f (gadgetX10 d) = k) := by
  classical
  rintro ⟨h6, h7, h9, h10⟩
  have hds : d ≠ d.symm := d.symm_ne.symm
  have hN8 : (gadgetGraph G).neighborFinset (gadgetX8 d) = {gadgetX7 d, gadgetX9 d} := by
    simpa using neighborFinset_gadgetGraph_mid_of_dart G d true
  have hx8 := rdf_deg2 hf.1 hN8 (by simp [hds])
  have h8_ge_k : k ≤ f (gadgetX8 d) := by omega
  let topSet : Finset (GadgetVert G) :=
    {gadgetX6 d, gadgetX7 d, gadgetX8 d, gadgetX9 d, gadgetX10 d}
  let f' : GadgetVert G → ℕ := fun x ↦
    if x = gadgetX7 d ∨ x = gadgetX9 d then k + 1 else if x ∈ topSet then 0 else f x
  have hf'7 : f' (gadgetX7 d) = k + 1 := by simp [f']
  have hf'9 : f' (gadgetX9 d) = k + 1 := by simp [f']
  have hnot79 {u : GadgetVert G} (hu : u ∉ topSet) : ¬ (u = gadgetX7 d ∨ u = gadgetX9 d) := by
    rintro (rfl | rfl) <;> exact hu (by simp [topSet])
  have hf'_rdf : (gadgetGraph G).IsKRomanDomFn k f' :=
    isKRomanDomFn_of_local_relabel hf.1 topSet
      (fun u ↦ by dsimp only [f']; split_ifs <;> [omega; omega; exact hf.1.le_add_one u])
      (fun u hu ↦ by simp [f', hnot79 hu, hu])
      (fun u hhit ↦ by
        by_cases hu79 : u = gadgetX7 d ∨ u = gadgetX9 d
        · rcases hu79 with rfl | rfl <;> [rw [hf'7]; rw [hf'9]] <;> exact Or.inl (by omega)
        · right; rcases hhit with hm | ⟨y, hm, huy⟩ <;>
            simp only [topSet, Finset.mem_insert, Finset.mem_singleton] at hm
          · rcases hm with rfl | rfl | rfl | rfl | rfl
            exacts [⟨gadgetX7 d, ⟨rfl, Or.inr rfl⟩, hf'7⟩, (hu79 (Or.inl rfl)).elim,
              ⟨gadgetX7 d, ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩, hf'7⟩, (hu79 (Or.inr rfl)).elim,
              ⟨gadgetX9 d, ⟨rfl, Or.inr rfl⟩, hf'9⟩]
          · rcases hm with rfl | rfl | rfl | rfl | rfl
            · have hm' := ((gadgetGraph G).mem_neighborFinset (gadgetX6 d) u).mpr huy.symm
              rw [neighborFinset_gadgetGraph_side_three G d, Finset.mem_singleton] at hm'
              exact (hu79 (Or.inl hm')).elim
            · exact ⟨gadgetX7 d, huy, hf'7⟩
            · have hm' := ((gadgetGraph G).mem_neighborFinset (gadgetX8 d) u).mpr huy.symm
              rw [hN8, Finset.mem_insert, Finset.mem_singleton] at hm'
              exact (hu79 hm').elim
            · exact ⟨gadgetX9 d, huy, hf'9⟩
            · have hm' := ((gadgetGraph G).mem_neighborFinset (gadgetX10 d) u).mpr huy.symm
              rw [neighborFinset_gadgetGraph_side_three G d.symm, Finset.mem_singleton] at hm'
              exact (hu79 (Or.inr hm')).elim)
  have hwf_split (g : GadgetVert G → ℕ) :
      kRomanWeight g = (∑ x ∈ topSet, g x) + ∑ x ∈ Finset.univ \ topSet, g x := by
    rw [kRomanWeight_def, ← Finset.sum_sdiff (Finset.subset_univ topSet), add_comm]
  have hsdiff_eq : ∑ x ∈ Finset.univ \ topSet, f' x = ∑ x ∈ Finset.univ \ topSet, f x :=
    Finset.sum_congr rfl fun x hx ↦ by
      have hx_not := (Finset.mem_sdiff.mp hx).2; simp [f', hnot79 hx_not, hx_not]
  have htop_sum (g : GadgetVert G → ℕ) : ∑ x ∈ topSet, g x =
      g (gadgetX6 d) + (g (gadgetX7 d) + (g (gadgetX8 d) +
        (g (gadgetX9 d) + g (gadgetX10 d)))) := by
    dsimp only [topSet]
    rw [Finset.sum_insert (by simp [gadgetX6_def, gadgetX7_def, gadgetX8_def, hds]),
      Finset.sum_insert (by simp [gadgetX7_def, gadgetX8_def, gadgetX10_def, hds]),
      Finset.sum_insert (by simp [gadgetX8_def, gadgetX9_def, gadgetX10_def]),
      Finset.sum_pair (by simp [gadgetX9_def, gadgetX10_def])]
  have htop_f : 3 * k ≤ ∑ x ∈ topSet, f x := by rw [htop_sum]; omega
  have htop_f' : ∑ x ∈ topSet, f' x = 2 * k + 2 := by
    rw [htop_sum]
    simp [f', topSet, gadgetX6_def, gadgetX7_def, gadgetX8_def, hds, hds.symm]; omega
  have hle := hf.le_kRomanWeight hf'_rdf
  rw [hwf_split f, hwf_split f', hsdiff_eq] at hle; omega

/-- For `3 ≤ k`, every normalized minimum `[k]`-RDF `f` of `gadgetGraph G` has core weight
`3 * k + 2 ≤ ∑ w ∈ gadgetCoreFinset d, f w` on every dart `d`. -/
theorem core_weight_ge_of_normalized [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) {f : GadgetVert G → ℕ}
    (hf : (gadgetGraph G).IsMinKRomanDomFn k f) (hne1 : ∀ w, f w ≠ 1)
    (hleaf : ∀ w, (gadgetGraph G).degree w = 1 → f w = 0 ∨ f w = k) (d : G.Dart) :
    3 * k + 2 ≤ ∑ w ∈ gadgetCoreFinset d, f w := by
  have hds : d ≠ d.symm := d.symm_ne.symm
  have he_symm : (⟨d.symm.edge, d.symm.edge_mem⟩ : G.edgeSet) = ⟨d.edge, d.edge_mem⟩ :=
    Subtype.ext d.edge_symm
  have hN3 : (gadgetGraph G).neighborFinset (gadgetX3 d) = {gadgetX2 d, gadgetX4 d} := by
    simpa using neighborFinset_gadgetGraph_mid_of_dart G d false
  obtain ⟨hp1, hp2⟩ := gadget_leaf_pair_of_normalized (by omega) hf hne1 hleaf d
  have hno := not_gadget_both_leaves_eq_k_of_isMinKRomanDomFn hk hf d
  have hx3 := rdf_deg2 hf.1 hN3 (by simp [hds])
  have hx7 := rdf_deg3 hf.1 (neighborFinset_gadgetGraph_side_two G d) (by simp) (by simp) (by simp)
  have hx9 := rdf_deg3 hf.1 (he_symm ▸ neighborFinset_gadgetGraph_side_two G d.symm)
    (by simp) (by simp) (by simp)
  rw [sum_gadgetCoreFinset]
  dsimp only [gadgetX2_def, gadgetX3_def, gadgetX4_def, gadgetX6_def, gadgetX7_def, gadgetX8_def,
    gadgetX9_def, gadgetX10_def] at hp1 hp2 hx3 hx7 hx9 ⊢
  rcases hp1 with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> rcases hp2 with ⟨h9, h10⟩ | ⟨h9, h10⟩
  exacts [by omega, by omega, by omega, (hno ⟨h6, h7, h9, h10⟩).elim]

/-- For every finite graph `G` and `2 ≤ k` (in particular `3 ≤ k`), there exists a minimum `[k]`-RDF
(in fact a minimum `[k]`-IRDF) `f` of `gadgetGraph G` such that on every dart `d : G.Dart`:
1. $(f(x_6^d), f(x_7^d)) \in \{(0, k + 1), (k, 0)\}$ and
   $(f(x_9^d), f(x_{10}^d)) \in \{(k + 1, 0), (0, k)\}$,
2. the restriction of `f` to `gadgetCoreFinset d` ($U_d$) is a `[k]`-RDF of the induced subgraph
   `((gadgetGraph G).induce (gadgetCoreFinset d : Set (GadgetVert G)))`,
3. $\sum_{w \in U_d} f(w) = 3k + 2$, and
4. $(f(x_2^d), f(x_4^d)) \in \{(0, 0), (k + 1, 0), (0, k + 1)\}$. -/
theorem exists_isMinKRomanDomFn_gadget_aux1_aux2 [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) :
    ∃ f : GadgetVert G → ℕ, (gadgetGraph G).IsMinKRomanDomFn k f ∧
      IsIndepKRomanDomFn (gadgetGraph G) k f ∧
      ∀ d : G.Dart,
        (((f (gadgetX6 d) = 0 ∧ f (gadgetX7 d) = k + 1) ∨
            (f (gadgetX6 d) = k ∧ f (gadgetX7 d) = 0)) ∧
          ((f (gadgetX9 d) = k + 1 ∧ f (gadgetX10 d) = 0) ∨
            (f (gadgetX9 d) = 0 ∧ f (gadgetX10 d) = k))) ∧
        ((gadgetGraph G).induce (gadgetCoreFinset d : Set (GadgetVert G))).IsKRomanDomFn k
          (f ∘ Subtype.val) ∧ (∑ w ∈ gadgetCoreFinset d, f w = 3 * k + 2) ∧
        ((f (gadgetX2 d) = 0 ∧ f (gadgetX4 d) = 0) ∨
          (f (gadgetX2 d) = k + 1 ∧ f (gadgetX4 d) = 0) ∨
          (f (gadgetX2 d) = 0 ∧ f (gadgetX4 d) = k + 1)) := by
  classical
  obtain ⟨Cf, hC, hCf_card⟩ := exists_min_vertexCover_finset G
  have hfilter : Finset.univ.filter (· ∈ (Cf : Set V)) = Cf := by ext z; simp
  let f := gadgetCoverFn hC k
  have hindep : IsIndepKRomanDomFn (gadgetGraph G) k f :=
    isIndepKRomanDomFn_gadgetCoverFn hC (by omega)
  have hwf : kRomanWeight f = (gadgetGraph G).kRomanDomNum k := by
    dsimp only [f]
    rw [kRomanWeight_gadgetCoverFn hC k, hfilter, hCf_card, kRomanDomNum_gadgetGraph G hk]
  have hmin : (gadgetGraph G).IsMinKRomanDomFn k f := ⟨hindep.isKRomanDomFn, hwf⟩
  refine ⟨f, hmin, hindep, fun d ↦ ?_⟩
  let e : G.edgeSet := ⟨d.edge, d.edge_mem⟩
  let d_e := coverDart hC e
  obtain ⟨hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10⟩ :=
    gadgetCoverFn_coverDart_values hC k (e := e) (d := d_e) rfl
  have hcore_rdf :
      ((gadgetGraph G).induce (gadgetCoreFinset d_e : Set (GadgetVert G))).IsKRomanDomFn k
        (f ∘ Subtype.val) := by
    rw [isKRomanDomFn_iff_activeNeighborFinset]
    refine ⟨fun u ↦ hmin.1.le_add_one u.1, fun ⟨u, hu_mem⟩ hu_lt ↦ ?_⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin 8, gadgetCoreFun d_e i = u := by
      simpa [gadgetCoreFinset] using hu_mem
    let x₂U : (gadgetCoreFinset d_e : Set (GadgetVert G)) :=
      ⟨gadgetX2 d_e, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, rfl⟩)⟩
    let x₉U : (gadgetCoreFinset d_e : Set (GadgetVert G)) :=
      ⟨gadgetX9 d_e, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨6, Finset.mem_univ 6, rfl⟩)⟩
    have hx₂_eq : (f ∘ Subtype.val) x₂U = k + 1 := hv2
    have hx₉_eq : (f ∘ Subtype.val) x₉U = k + 1 := hv9
    fin_cases i <;> dsimp only [gadgetCoreFun] at hi <;> subst hi
    · change gadgetCoverFn hC k (gadgetX2 d_e) < k at hu_lt; omega
    · exact bound_activeNeighborFinset_of_adj_eq_succ (w := x₂U) ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩ hx₂_eq
    · exact bound_activeNeighborFinset_of_adj_eq_succ (w := x₉U) ⟨rfl, Or.inl rfl⟩ hx₉_eq
    · change gadgetCoverFn hC k (gadgetX6 d_e) < k at hu_lt; omega
    · exact bound_activeNeighborFinset_of_adj_eq_succ (w := x₂U) ⟨rfl, Or.inr rfl⟩ hx₂_eq
    · exact bound_activeNeighborFinset_of_adj_eq_succ (w := x₉U)
        ⟨d_e.edge_symm.symm, Or.inr ⟨rfl, rfl⟩⟩ hx₉_eq
    · change gadgetCoverFn hC k (gadgetX9 d_e) < k at hu_lt; omega
    · exact bound_activeNeighborFinset_of_adj_eq_succ (w := x₉U) ⟨rfl, Or.inr rfl⟩ hx₉_eq
  have hcore_sum : ∑ w ∈ gadgetCoreFinset d_e, f w = 3 * k + 2 := by
    rw [sum_gadgetCoreFinset]; dsimp only [f]; omega
  rcases (dart_edge_eq_iff d d_e).mp (coverDart_edge hC e).symm with hEq | hEq
  · rw [hEq]
    exact ⟨⟨Or.inr ⟨hv6, hv7⟩, Or.inl ⟨hv9, hv10⟩⟩, hcore_rdf, hcore_sum,
      Or.inr (Or.inl ⟨hv2, hv4⟩)⟩
  · rw [hEq]
    exact ⟨⟨Or.inl ⟨hv10, hv9⟩, Or.inr ⟨hv7, hv6⟩⟩, by rwa [gadgetCoreFinset_symm],
      by rwa [gadgetCoreFinset_symm], Or.inr (Or.inr ⟨hv4, hv2⟩)⟩

end RepairedLemmas

/-! ### 4. Compiling Discrepancy Counterexamples on $K_4$ (`k = 3`) -/

section CounterexamplesK4

/-- `completeGraph (Fin 4)` ($K_4$) is `2`-vertex-connected. -/
theorem isVertexConnected_two_completeGraph_fin4 :
    (completeGraph (Fin 4)).IsVertexConnected 2 := by
  rw [show completeGraph (Fin 4) = ⊤ from rfl, isVertexConnected_top_iff,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]; decide

/-- `completeGraph (Fin 4)` ($K_4$) is Wagner-planar. -/
theorem isWagnerPlanar_completeGraph_fin4 :
    (completeGraph (Fin 4)).IsWagnerPlanar :=
  isWagnerPlanar_of_card_le_four (completeGraph (Fin 4)) (by simp)

/-- `completeGraph (Fin 4)` ($K_4$) is `3`-regular. -/
theorem isRegularOfDegree_three_completeGraph_fin4 :
    (completeGraph (Fin 4)).IsRegularOfDegree 3 := by
  intro v; fin_cases v <;> decide

private lemma card_edgeFinset_completeGraph_fin4 :
    (completeGraph (Fin 4)).edgeFinset.card = 6 := by
  have hsum := (completeGraph (Fin 4)).sum_degrees_eq_twice_card_edges
  have hreg : ∑ v : Fin 4, (completeGraph (Fin 4)).degree v = 12 := by
    simp_rw [isRegularOfDegree_three_completeGraph_fin4 _]; simp
  omega

/-- Exact `[3]`-Roman domination number $\gamma_{[3R]}(\mathrm{gadgetGraph}(K_4)) = 81$. -/
theorem kRomanDomNum_gadgetGraph_completeGraph_fin4 :
    (gadgetGraph (completeGraph (Fin 4))).kRomanDomNum 3 = 81 := by
  rw [kRomanDomNum_gadgetGraph (completeGraph (Fin 4)) (by omega)]
  have hvc : (completeGraph (Fin 4)).vertexCoverNum.toNat = 3 := by
    rw [vertexCoverNum_top, ENat.card_eq_coe_fintype_card, Fintype.card_fin]; rfl
  rw [hvc, Fintype.card_fin, card_edgeFinset_completeGraph_fin4]

/-- Canonical `<`-oriented representative dart on `completeGraph (Fin 4)`. -/
def canonDartK4 (d : (completeGraph (Fin 4)).Dart) : (completeGraph (Fin 4)).Dart :=
  if d.fst < d.snd then d else d.symm

lemma canonDartK4_spec (d : (completeGraph (Fin 4)).Dart) :
    (canonDartK4 d).fst < (canonDartK4 d).snd ∧ (d = canonDartK4 d ∨ d = (canonDartK4 d).symm) ∧
      (canonDartK4 d).edge = d.edge := by
  rcases lt_or_gt_of_ne d.fst_ne_snd with hlt | hgt
  exacts [by simp [canonDartK4, hlt], by simp [canonDartK4, asymm hgt, hgt, d.edge_symm]]

private lemma isKRomanDomFn_k4_of_canonDart {f : GadgetVert (completeGraph (Fin 4)) → ℕ}
    (hle : ∀ x, f x ≤ 4) (horig : ∀ v : Fin 4, 3 ≤ f (.orig v))
    (hcan : ∀ dc : (completeGraph (Fin 4)).Dart, dc.fst < dc.snd → ∀ j : Fin 10,
      f (gadgetTenFun dc j) < 3 →
      3 + ((gadgetGraph (completeGraph (Fin 4))).activeNeighborFinset f
        (gadgetTenFun dc j)).card ≤
        f (gadgetTenFun dc j) +
          ∑ y ∈ (gadgetGraph (completeGraph (Fin 4))).activeNeighborFinset f (gadgetTenFun dc j),
            f y) :
    (gadgetGraph (completeGraph (Fin 4))).IsKRomanDomFn 3 f := by
  rw [isKRomanDomFn_iff_activeNeighborFinset]
  refine ⟨hle, fun x hx_lt ↦ ?_⟩
  rcases x with v | ⟨d, i⟩ | ⟨⟨s, hs⟩, b⟩
  · exact absurd hx_lt (not_lt_of_ge (horig v))
  · obtain ⟨hlt, hd_or, _⟩ := canonDartK4_spec d
    rcases hd_or with hEq | hEq <;> rw [hEq] at hx_lt ⊢ <;> fin_cases i
    exacts [hcan _ hlt 0 hx_lt, hcan _ hlt 1 hx_lt, hcan _ hlt 6 hx_lt, hcan _ hlt 5 hx_lt,
      hcan _ hlt 4 hx_lt, hcan _ hlt 3 hx_lt, hcan _ hlt 8 hx_lt, hcan _ hlt 9 hx_lt]
  · induction s using Sym2.ind with | _ u v =>
      let d : (completeGraph (Fin 4)).Dart := ⟨(u, v), hs⟩
      obtain ⟨hlt, _, hedge⟩ := canonDartK4_spec d
      have he : (⟨s(u, v), hs⟩ : (completeGraph (Fin 4)).edgeSet) =
          ⟨(canonDartK4 d).edge, (canonDartK4 d).edge_mem⟩ := Subtype.ext hedge.symm
      rw [he] at hx_lt ⊢; cases b; exacts [hcan _ hlt 2 hx_lt, hcan _ hlt 7 hx_lt]

private lemma standard_k4_gadget_bound {f : GadgetVert (completeGraph (Fin 4)) → ℕ}
    {dc : (completeGraph (Fin 4)).Dart}
    (hfst : f (.orig dc.fst) = 4) (hx4 : f (gadgetX4 dc) = 4) (hx7 : f (gadgetX7 dc) = 4)
    (hx10 : f (gadgetX10 dc) = 3) (j : Fin 10) (hj_lt : f (gadgetTenFun dc j) < 3) :
    3 + ((gadgetGraph (completeGraph (Fin 4))).activeNeighborFinset f
      (gadgetTenFun dc j)).card ≤
      f (gadgetTenFun dc j) +
        ∑ y ∈ (gadgetGraph (completeGraph (Fin 4))).activeNeighborFinset f (gadgetTenFun dc j),
          f y := by
  fin_cases j
  · exact bound_activeNeighborFinset_of_adj_eq_succ (w := .orig dc.fst) ⟨rfl, rfl⟩ hfst
  · exact bound_activeNeighborFinset_of_adj_eq_succ (w := gadgetX7 dc) ⟨rfl, Or.inl rfl⟩ hx7
  · exact bound_activeNeighborFinset_of_adj_eq_succ
      (w := gadgetX4 dc) ⟨dc.edge_symm.symm, Or.inl ⟨rfl, rfl⟩⟩ hx4
  · dsimp only [gadgetTenFun] at hj_lt; omega
  · exact bound_activeNeighborFinset_of_adj_eq_succ (w := gadgetX4 dc) ⟨rfl, Or.inl rfl⟩ hx4
  · exact bound_activeNeighborFinset_of_adj_eq_succ (w := gadgetX7 dc) ⟨rfl, Or.inr rfl⟩ hx7
  · dsimp only [gadgetTenFun] at hj_lt; omega
  · exact bound_activeNeighborFinset_of_adj_eq_succ
      (w := gadgetX7 dc) ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩ hx7
  · exact bound_activeNeighborFinset_of_adj_eq_succ (w := gadgetX4 dc) ⟨rfl, Or.inr rfl⟩ hx4
  · dsimp only [gadgetTenFun] at hj_lt; omega

private lemma kRomanWeight_k4_of_distinguished (f : GadgetVert (completeGraph (Fin 4)) → ℕ)
    (d₀ : (completeGraph (Fin 4)).Dart) (a b : ℕ)
    (hd₀ : ∑ x ∈ internalGadgetFinset ⟨d₀.edge, d₀.edge_mem⟩, f x = a)
    (hother : ∀ dc : (completeGraph (Fin 4)).Dart, dc.fst < dc.snd → dc ≠ d₀ →
      ∑ x ∈ internalGadgetFinset ⟨dc.edge, dc.edge_mem⟩, f x = b) :
    kRomanWeight f = (∑ u : Fin 4, f (.orig u)) + (a + 5 * b) := by
  let G := completeGraph (Fin 4)
  let e₀ : G.edgeSet := ⟨d₀.edge, d₀.edge_mem⟩
  have hrest : ∀ e ∈ (Finset.univ : Finset G.edgeSet).erase e₀,
      ∑ x ∈ internalGadgetFinset e, f x = b := by
    rintro ⟨s, hs⟩ hmem
    have hne : (⟨s, hs⟩ : G.edgeSet) ≠ e₀ := Finset.ne_of_mem_erase hmem
    induction s using Sym2.ind with | _ u v =>
      obtain ⟨hlt, _, hedge⟩ := canonDartK4_spec ⟨(u, v), hs⟩
      have he : (⟨s(u, v), hs⟩ : G.edgeSet) =
          ⟨(canonDartK4 ⟨(u, v), hs⟩).edge, (canonDartK4 ⟨(u, v), hs⟩).edge_mem⟩ :=
        Subtype.ext hedge.symm
      rw [he]; exact hother _ hlt fun hEq ↦ hne (he.trans (by rw [hEq]))
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun e : G.edgeSet ↦ ∑ x ∈ internalGadgetFinset e, f x) (Finset.mem_univ e₀)).symm
  have hcard : ((Finset.univ : Finset G.edgeSet).erase e₀).card = 5 := by
    have h1 := Finset.card_erase_add_one (Finset.mem_univ e₀)
    rw [Finset.card_univ, ← G.edgeFinset_card, card_edgeFinset_completeGraph_fin4] at h1; omega
  rw [kRomanWeight_gadgetGraph, hsplit, hd₀, Finset.sum_congr rfl hrest, Finset.sum_const,
    hcard, smul_eq_mul]

/-- Distinguished dart $0 \to 1$ of `completeGraph (Fin 4)` for `k4CounterexampleFn1`. -/
def k4Dart01 : (completeGraph (Fin 4)).Dart := ⟨(0, 1), by decide⟩

/-- Explicit minimum `[3]`-RDF on `gadgetGraph (completeGraph (Fin 4))` assigning
$(f(x_6^{d_0}), f(x_7^{d_0})) = (1, 3) \notin \{(0, 4), (3, 0)\}$ on `k4Dart01`. -/
def k4CounterexampleFn1 : GadgetVert (completeGraph (Fin 4)) → ℕ
  | .orig v => if v = 3 then 3 else 4
  | .side d i =>
      let dc := canonDartK4 d
      if dc = k4Dart01 then
        if d = dc ∧ i = 3 then 1 else if d = dc ∧ i = 2 then 3
        else if d = dc.symm ∧ i = 2 then 4 else 0
      else
        if d = dc ∧ i = 2 then 4 else if d = dc.symm ∧ i = 1 then 4
        else if d = dc.symm ∧ i = 3 then 3 else 0
  | .mid e b => if e.1 = s(0, 1) ∧ b = false then 3 else 0

private lemma k4CounterexampleFn1_vals_on_01 :
    k4CounterexampleFn1 (gadgetX1 k4Dart01) = 0 ∧ k4CounterexampleFn1 (gadgetX2 k4Dart01) = 0 ∧
    k4CounterexampleFn1 (gadgetX3 k4Dart01) = 3 ∧ k4CounterexampleFn1 (gadgetX4 k4Dart01) = 0 ∧
    k4CounterexampleFn1 (gadgetX5 k4Dart01) = 0 ∧ k4CounterexampleFn1 (gadgetX6 k4Dart01) = 1 ∧
    k4CounterexampleFn1 (gadgetX7 k4Dart01) = 3 ∧ k4CounterexampleFn1 (gadgetX8 k4Dart01) = 0 ∧
    k4CounterexampleFn1 (gadgetX9 k4Dart01) = 4 ∧ k4CounterexampleFn1 (gadgetX10 k4Dart01) = 0 := by
  decide

private lemma k4CounterexampleFn1_vals_other (dc : (completeGraph (Fin 4)).Dart)
    (hlt : dc.fst < dc.snd) (hne : dc ≠ k4Dart01) :
    k4CounterexampleFn1 (.orig dc.fst) = 4 ∧
    k4CounterexampleFn1 (gadgetX1 dc) = 0 ∧ k4CounterexampleFn1 (gadgetX2 dc) = 0 ∧
    k4CounterexampleFn1 (gadgetX3 dc) = 0 ∧ k4CounterexampleFn1 (gadgetX4 dc) = 4 ∧
    k4CounterexampleFn1 (gadgetX5 dc) = 0 ∧ k4CounterexampleFn1 (gadgetX6 dc) = 0 ∧
    k4CounterexampleFn1 (gadgetX7 dc) = 4 ∧ k4CounterexampleFn1 (gadgetX8 dc) = 0 ∧
    k4CounterexampleFn1 (gadgetX9 dc) = 0 ∧ k4CounterexampleFn1 (gadgetX10 dc) = 3 := by
  rcases dc with ⟨⟨u, v⟩, hadj⟩; dsimp only at hlt ⊢
  fin_cases u <;> fin_cases v <;>
    first | exact absurd hlt (by decide) |
      (obtain rfl : hadj = (by decide) := Subsingleton.elim _ _
       first | exact absurd rfl hne | decide)

/-- Unnormalized leaf-pair counterexample on $G = K_4$ (`2`-connected, Wagner-planar, `3`-regular)
at `k = 3`: `k4CounterexampleFn1` is a minimum `[3]`-RDF of `gadgetGraph (completeGraph (Fin 4))`
with $(f(x_6^{d_0}), f(x_7^{d_0})) = (1, 3) \notin \{(0, 4), (3, 0)\}$. -/
theorem counterexample_lemma6_k4 :
    (completeGraph (Fin 4)).IsVertexConnected 2 ∧ (completeGraph (Fin 4)).IsWagnerPlanar ∧
    (completeGraph (Fin 4)).IsRegularOfDegree 3 ∧
    (gadgetGraph (completeGraph (Fin 4))).IsMinKRomanDomFn 3 k4CounterexampleFn1 ∧
    k4CounterexampleFn1 (gadgetX6 k4Dart01) = 1 ∧ k4CounterexampleFn1 (gadgetX7 k4Dart01) = 3 ∧
    ¬ ((k4CounterexampleFn1 (gadgetX6 k4Dart01) = 0 ∧
          k4CounterexampleFn1 (gadgetX7 k4Dart01) = 4) ∨
        (k4CounterexampleFn1 (gadgetX6 k4Dart01) = 3 ∧
          k4CounterexampleFn1 (gadgetX7 k4Dart01) = 0)) := by
  let G := completeGraph (Fin 4)
  obtain ⟨hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10⟩ := k4CounterexampleFn1_vals_on_01
  refine ⟨isVertexConnected_two_completeGraph_fin4, isWagnerPlanar_completeGraph_fin4,
    isRegularOfDegree_three_completeGraph_fin4, ⟨?_, ?_⟩, hv6, hv7, by omega⟩
  · refine isKRomanDomFn_k4_of_canonDart
      (fun x ↦ by rcases x with v | ⟨d, i⟩ | ⟨e, b⟩ <;> dsimp only [k4CounterexampleFn1] <;>
        split_ifs <;> omega)
      (fun v ↦ by dsimp only [k4CounterexampleFn1]; split_ifs <;> omega)
      fun dc hlt j hj_lt ↦ ?_
    by_cases hdc : dc = k4Dart01
    · subst hdc
      have horig0 : k4CounterexampleFn1 (.orig k4Dart01.fst) = 4 := rfl
      have horig1 : k4CounterexampleFn1 (.orig k4Dart01.snd) = 4 := rfl
      fin_cases j
      · exact bound_activeNeighborFinset_of_adj_eq_succ (w := .orig k4Dart01.fst) ⟨rfl, rfl⟩ horig0
      · dsimp only [gadgetTenFun]
        rw [bound_activeNeighborFinset_triple_iff (neighborFinset_gadgetGraph_side_one G _)
          (by simp) (by simp) (by simp)]
        dsimp only [gadgetX1_def, gadgetX2_def, gadgetX3_def, gadgetX7_def] at hv1 hv2 hv3 hv7 ⊢
        omega
      · dsimp only [gadgetTenFun] at hj_lt; omega
      · exact bound_activeNeighborFinset_of_adj_eq_succ
          (w := gadgetX9 k4Dart01) ⟨rfl, Or.inl rfl⟩ hv9
      · exact bound_activeNeighborFinset_of_adj_eq_succ (w := .orig k4Dart01.snd) ⟨rfl, rfl⟩ horig1
      · dsimp only [gadgetTenFun]
        rw [bound_activeNeighborFinset_singleton_iff (neighborFinset_gadgetGraph_side_three G _)]
        dsimp only [gadgetX6_def, gadgetX7_def] at hv6 hv7 ⊢; omega
      · dsimp only [gadgetTenFun] at hj_lt; omega
      · exact bound_activeNeighborFinset_of_adj_eq_succ
          (w := gadgetX9 k4Dart01) ⟨k4Dart01.edge_symm.symm, Or.inr ⟨rfl, rfl⟩⟩ hv9
      · dsimp only [gadgetTenFun] at hj_lt; omega
      · exact bound_activeNeighborFinset_of_adj_eq_succ
          (w := gadgetX9 k4Dart01) ⟨rfl, Or.inr rfl⟩ hv9
    · obtain ⟨ho, _, _, _, hx4, _, _, hx7, _, _, hx10⟩ := k4CounterexampleFn1_vals_other dc hlt hdc
      exact standard_k4_gadget_bound ho hx4 hx7 hx10 j hj_lt
  · rw [kRomanDomNum_gadgetGraph_completeGraph_fin4,
      kRomanWeight_k4_of_distinguished k4CounterexampleFn1 k4Dart01 11 11
        (by rw [sum_internalGadgetFinset_of_dart k4Dart01]; omega) (fun dc hlt hdc ↦ by
          obtain ⟨_, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ :=
            k4CounterexampleFn1_vals_other dc hlt hdc
          rw [sum_internalGadgetFinset_of_dart dc]; omega)]; decide

/-- Distinguished dart $2 \to 3$ of `completeGraph (Fin 4)` for `k4CounterexampleFn2`. -/
def k4Dart23 : (completeGraph (Fin 4)).Dart := ⟨(2, 3), by decide⟩

/-- Normalized minimum `[3]`-RDF on `gadgetGraph (completeGraph (Fin 4))` with
$f(U_{d_1}) = 12 \ne 11$ and $(f(x_2^{d_1}), f(x_4^{d_1})) = (2, 3)$ on `k4Dart23`. -/
def k4CounterexampleFn2 : GadgetVert (completeGraph (Fin 4)) → ℕ
  | .orig v => if v.val < 2 then 4 else 3
  | .side d i =>
      let dc := canonDartK4 d
      if dc = k4Dart23 then
        if d = dc ∧ i = 1 then 2 else if d = dc ∧ i = 2 then 4
        else if d = dc.symm ∧ i = 1 then 3 else if d = dc.symm ∧ i = 3 then 3 else 0
      else
        if d = dc ∧ i = 2 then 4 else if d = dc.symm ∧ i = 1 then 4
        else if d = dc.symm ∧ i = 3 then 3 else 0
  | .mid _ _ => 0

private lemma k4CounterexampleFn2_vals_on_23 :
    k4CounterexampleFn2 (gadgetX1 k4Dart23) = 0 ∧ k4CounterexampleFn2 (gadgetX2 k4Dart23) = 2 ∧
    k4CounterexampleFn2 (gadgetX3 k4Dart23) = 0 ∧ k4CounterexampleFn2 (gadgetX4 k4Dart23) = 3 ∧
    k4CounterexampleFn2 (gadgetX5 k4Dart23) = 0 ∧ k4CounterexampleFn2 (gadgetX6 k4Dart23) = 0 ∧
    k4CounterexampleFn2 (gadgetX7 k4Dart23) = 4 ∧ k4CounterexampleFn2 (gadgetX8 k4Dart23) = 0 ∧
    k4CounterexampleFn2 (gadgetX9 k4Dart23) = 0 ∧ k4CounterexampleFn2 (gadgetX10 k4Dart23) = 3 := by
  decide

private lemma k4CounterexampleFn2_vals_other (dc : (completeGraph (Fin 4)).Dart)
    (hlt : dc.fst < dc.snd) (hne : dc ≠ k4Dart23) :
    k4CounterexampleFn2 (.orig dc.fst) = 4 ∧
    k4CounterexampleFn2 (gadgetX1 dc) = 0 ∧ k4CounterexampleFn2 (gadgetX2 dc) = 0 ∧
    k4CounterexampleFn2 (gadgetX3 dc) = 0 ∧ k4CounterexampleFn2 (gadgetX4 dc) = 4 ∧
    k4CounterexampleFn2 (gadgetX5 dc) = 0 ∧ k4CounterexampleFn2 (gadgetX6 dc) = 0 ∧
    k4CounterexampleFn2 (gadgetX7 dc) = 4 ∧ k4CounterexampleFn2 (gadgetX8 dc) = 0 ∧
    k4CounterexampleFn2 (gadgetX9 dc) = 0 ∧ k4CounterexampleFn2 (gadgetX10 dc) = 3 := by
  rcases dc with ⟨⟨u, v⟩, hadj⟩; dsimp only at hlt ⊢
  fin_cases u <;> fin_cases v <;>
    first | exact absurd hlt (by decide) |
      (obtain rfl : hadj = (by decide) := Subsingleton.elim _ _
       first | exact absurd rfl hne | decide)

/-- Normalized core-weight counterexample on $G = K_4$ (`2`-connected, Wagner-planar, `3`-regular)
at `k = 3`: `k4CounterexampleFn2` is a minimum `[3]`-RDF avoiding label `1` and assigning leaves `0`
or `3`, yet on `k4Dart23` its core weight is $12 \ne 11$ ($3k + 2$) and
$(f(x_2^{d_1}), f(x_4^{d_1})) = (2, 3) \notin \{(0, 0), (4, 0), (0, 4)\}$. -/
theorem counterexample_lemma7_k4 :
    (completeGraph (Fin 4)).IsVertexConnected 2 ∧ (completeGraph (Fin 4)).IsWagnerPlanar ∧
    (completeGraph (Fin 4)).IsRegularOfDegree 3 ∧
    (gadgetGraph (completeGraph (Fin 4))).IsMinKRomanDomFn 3 k4CounterexampleFn2 ∧
    (∀ w, k4CounterexampleFn2 w ≠ 1) ∧
    (∀ w, (gadgetGraph (completeGraph (Fin 4))).degree w = 1 →
      k4CounterexampleFn2 w = 0 ∨ k4CounterexampleFn2 w = 3) ∧
    ∑ w ∈ gadgetCoreFinset k4Dart23, k4CounterexampleFn2 w = 12 ∧
    ∑ w ∈ gadgetCoreFinset k4Dart23, k4CounterexampleFn2 w ≠ 3 * 3 + 2 ∧
    k4CounterexampleFn2 (gadgetX2 k4Dart23) = 2 ∧ k4CounterexampleFn2 (gadgetX4 k4Dart23) = 3 ∧
    ¬ ((k4CounterexampleFn2 (gadgetX2 k4Dart23) = 0 ∧
          k4CounterexampleFn2 (gadgetX4 k4Dart23) = 0) ∨
        (k4CounterexampleFn2 (gadgetX2 k4Dart23) = 4 ∧
          k4CounterexampleFn2 (gadgetX4 k4Dart23) = 0) ∨
        (k4CounterexampleFn2 (gadgetX2 k4Dart23) = 0 ∧
          k4CounterexampleFn2 (gadgetX4 k4Dart23) = 4)) := by
  let G := completeGraph (Fin 4)
  obtain ⟨hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10⟩ := k4CounterexampleFn2_vals_on_23
  have hcore12 : ∑ w ∈ gadgetCoreFinset k4Dart23, k4CounterexampleFn2 w = 12 := by
    rw [sum_gadgetCoreFinset]; omega
  refine ⟨isVertexConnected_two_completeGraph_fin4, isWagnerPlanar_completeGraph_fin4,
    isRegularOfDegree_three_completeGraph_fin4, ⟨?_, ?_⟩, ?_, ?_, hcore12, by omega,
    hv2, hv4, by omega⟩
  · refine isKRomanDomFn_k4_of_canonDart
      (fun x ↦ by rcases x with v | ⟨d, i⟩ | ⟨e, b⟩ <;> dsimp only [k4CounterexampleFn2] <;>
        (try split_ifs) <;> omega)
      (fun v ↦ by dsimp only [k4CounterexampleFn2]; split_ifs <;> omega)
      fun dc hlt j hj_lt ↦ ?_
    by_cases hdc : dc = k4Dart23
    · subst hdc
      have horig2 : k4CounterexampleFn2 (.orig k4Dart23.fst) = 3 := rfl
      have horig3 : k4CounterexampleFn2 (.orig k4Dart23.snd) = 3 := rfl
      have hds23 : k4Dart23 ≠ k4Dart23.symm := k4Dart23.symm_ne.symm
      have he_symm23 : (⟨k4Dart23.symm.edge, k4Dart23.symm.edge_mem⟩ : G.edgeSet) =
          ⟨k4Dart23.edge, k4Dart23.edge_mem⟩ := Subtype.ext k4Dart23.edge_symm
      have hN3_23 : (gadgetGraph G).neighborFinset (gadgetX3 k4Dart23) =
          {gadgetX2 k4Dart23, gadgetX4 k4Dart23} := by
        simpa using neighborFinset_gadgetGraph_mid_of_dart G k4Dart23 false
      fin_cases j
      · dsimp only [gadgetTenFun]
        rw [bound_activeNeighborFinset_pair_iff (neighborFinset_gadgetGraph_side_zero G _)
          (by simp)]
        dsimp only [gadgetX1_def, gadgetX2_def] at hv1 hv2 ⊢; omega
      · exact bound_activeNeighborFinset_of_adj_eq_succ
          (w := gadgetX7 k4Dart23) ⟨rfl, Or.inl rfl⟩ hv7
      · dsimp only [gadgetTenFun]; rw [bound_activeNeighborFinset_pair_iff hN3_23 (by simp [hds23])]
        omega
      · dsimp only [gadgetTenFun] at hj_lt; omega
      · dsimp only [gadgetTenFun]
        rw [bound_activeNeighborFinset_pair_iff
          (neighborFinset_gadgetGraph_side_zero G k4Dart23.symm) (by simp)]
        dsimp only [gadgetX4_def, gadgetX5_def] at hv4 hv5 ⊢
        change 3 ≤ _ + (k4CounterexampleFn2 (.orig k4Dart23.snd) - 1) + _; omega
      · exact bound_activeNeighborFinset_of_adj_eq_succ
          (w := gadgetX7 k4Dart23) ⟨rfl, Or.inr rfl⟩ hv7
      · dsimp only [gadgetTenFun] at hj_lt; omega
      · exact bound_activeNeighborFinset_of_adj_eq_succ
          (w := gadgetX7 k4Dart23) ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩ hv7
      · dsimp only [gadgetTenFun]
        rw [bound_activeNeighborFinset_triple_iff
          (he_symm23 ▸ neighborFinset_gadgetGraph_side_two G k4Dart23.symm)
          (by simp) (by simp) (by simp)]
        dsimp only [gadgetX4_def, gadgetX8_def, gadgetX9_def, gadgetX10_def] at hv4 hv8 hv9 hv10 ⊢
        omega
      · dsimp only [gadgetTenFun] at hj_lt; omega
    · obtain ⟨ho, _, _, _, hx4, _, _, hx7, _, _, hx10⟩ := k4CounterexampleFn2_vals_other dc hlt hdc
      exact standard_k4_gadget_bound ho hx4 hx7 hx10 j hj_lt
  · rw [kRomanDomNum_gadgetGraph_completeGraph_fin4,
      kRomanWeight_k4_of_distinguished k4CounterexampleFn2 k4Dart23 12 11
        (by rw [sum_internalGadgetFinset_of_dart k4Dart23]; omega) (fun dc hlt hdc ↦ by
          obtain ⟨_, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ :=
            k4CounterexampleFn2_vals_other dc hlt hdc
          rw [sum_internalGadgetFinset_of_dart dc]; omega)]; decide
  · rintro (v | ⟨d, i⟩ | ⟨e, b⟩) <;> dsimp only [k4CounterexampleFn2] <;> (try split_ifs) <;> omega
  · rintro (v | ⟨d, i⟩ | ⟨e, b⟩) hdeg
    · rw [degree_gadgetGraph_orig, isRegularOfDegree_three_completeGraph_fin4 v] at hdeg; omega
    · fin_cases i
      · exact absurd (hdeg.symm.trans (degree_gadgetGraph_side_zero G d)) (by decide)
      · exact absurd (hdeg.symm.trans (degree_gadgetGraph_side_one G d)) (by decide)
      · exact absurd (hdeg.symm.trans (degree_gadgetGraph_side_two G d)) (by decide)
      · obtain ⟨hlt, hd_or, _⟩ := canonDartK4_spec d
        by_cases hdc : canonDartK4 d = k4Dart23
        · rcases hd_or with hEq | hEq <;> rw [hEq, hdc]; exacts [Or.inl hv6, Or.inr hv10]
        · obtain ⟨_, _, _, _, _, _, hx6, _, _, _, hx10⟩ :=
            k4CounterexampleFn2_vals_other (canonDartK4 d) hlt hdc
          rcases hd_or with hEq | hEq <;> rw [hEq]; exacts [Or.inl hx6, Or.inr hx10]
    · rw [degree_gadgetGraph_mid] at hdeg; omega

end CounterexamplesK4

end Papers.arxiv_2406_11688
