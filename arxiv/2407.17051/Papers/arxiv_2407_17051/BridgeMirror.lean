module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Gregory Gutin, Hui Lei,
   Anders Yeo, Yacong Zhou, "Number of Subgraphs and Their Converses in Tournaments and New
   Digraph Polynomials", arXiv:2407.17051, https://arxiv.org/abs/2407.17051v1, DOI:
   https://doi.org/10.1002/jgt.23257. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.SubdigraphCount
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.SimpleGraph.TreeGluing

/-!
# Recursive Bridge-Mirror Constructions and Converse Invariance (Section 2)

This module formalizes Section 2 and the accompanying degree/star notation from
Section 1 (`Additional Notation`) of Ai–Gutin–Lei–Yeo–Zhou (`arXiv:2407.17051v1`), including
maximum total degree, oriented stars, the bridge-mirror operation, the 6-vertex diameter-3 tree
example (`figTwoDigraph`), a machine-checked disproof and sharp repair of the unlabelled Section 2
Observation, Observation `\ref{obs:2}`, Lemma `\ref{obs:4}`, and the infinite family of
non-self-converse converse-invariant oriented trees of arbitrary maximum degree `k ≥ 3`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_17051`:

- `maxTotalDegree`, `maxTotalDegree_def`, `totalDegree_le_maxTotalDegree`,
  `exists_totalDegree_eq_maxTotalDegree`, `maxTotalDegree_le_iff`, `maxTotalDegree_bot`,
  `maxTotalDegree_reverse`, `iso_totalDegree_eq`, `iso_maxTotalDegree_eq`,
  `isOrientationOf_maxTotalDegree_eq_maxDegree`
- `orientedStar`, `orientedStar_def`, `instDecidableRelOrientedStarAdj`,
  `orientedStar_adj_none_some`, `orientedStar_adj_some_none`, `orientedStar_adj_none_none`,
  `orientedStar_adj_some_some`, `orientedStar_isOriented`,
  `orientedStar_isOrientationOf_starGraph`, `outDegree_orientedStar_none`,
  `inDegree_orientedStar_none`, `outDegree_orientedStar_some`, `inDegree_orientedStar_some`,
  `totalDegree_orientedStar_none`, `totalDegree_orientedStar_some`, `orientedStarReverseIso`,
  `orientedStar_reverse_iso`
- `bridgeMirror`, `bridgeMirror_def`, `instDecidableRelBridgeMirrorAdj`,
  `bridgeMirror_adj_inl_inl`, `bridgeMirror_adj_inr_inr`, `bridgeMirror_adj_inl_inr`,
  `bridgeMirror_adj_inr_inl`, `bridgeMirror_isOriented`, `outDegree_bridgeMirror_inl`,
  `outDegree_bridgeMirror_inr`, `inDegree_bridgeMirror_inl`, `inDegree_bridgeMirror_inr`,
  `totalDegree_bridgeMirror_inl`, `totalDegree_bridgeMirror_inr`, `iso_bridgeMirror`,
  `bridgeMirrorReverseIso`, `bridgeMirror_reverse_iso`,
  `isTree_toSimpleGraphInclusive_bridgeMirror`, `isConverseInvariant_bridgeMirror`
- `figTwoDigraph`, `figTwoDigraph_def`, `figTwoDigraph_adj`, `figTwoConverseDigraph`,
  `figTwoConverseDigraph_def`, `figTwoConverseDigraph_adj`, `figTwoDigraphReverseIso`,
  `isConverseInvariant_figTwoDigraph`, `isEmpty_antiAut_figTwoDigraph`,
  `maxTotalDegree_figTwoDigraph`, `isTree_toSimpleGraphInclusive_figTwoDigraph`,
  `diam_toSimpleGraphInclusive_figTwoDigraph`
- `erratum_obs1_subdigraphCount_insertArc_false`, `two_mul_ismCount_insertArc`,
  `two_mul_subdigraphCount_mul_autCount_insertArc`, `isConverseInvariant_insertArc_of_ne`
- `exists_isConverseInvariant_maxTotalDegree_eq_and_isEmpty_antiAut`

## Source correspondence

- `main.tex` (`arXiv:2407.17051v1`, DOI `10.1002/jgt.23257`):
  - Section 1 (`Additional Notation`): `maxTotalDegree`, `orientedStar`.
  - Section 2:
    - Unlabelled Observation (Erratum 1): `erratum_obs1_subdigraphCount_insertArc_false`,
      `two_mul_ismCount_insertArc`, `two_mul_subdigraphCount_mul_autCount_insertArc`.
    - Observation `\label{obs:2}`: `isConverseInvariant_insertArc_of_ne`.
    - Bridge-mirroring (`2D^+_u`): `bridgeMirror`, `bridgeMirrorReverseIso`,
      `bridgeMirror_reverse_iso`, `isTree_toSimpleGraphInclusive_bridgeMirror`.
    - Figure `\label{fig:2}` (`2(\overrightarrow{K}^0_{1,2})^+_u`): `figTwoDigraph`,
      `figTwoConverseDigraph`, `figTwoDigraphReverseIso`, `isConverseInvariant_figTwoDigraph`,
      `isEmpty_antiAut_figTwoDigraph`, `maxTotalDegree_figTwoDigraph`,
      `isTree_toSimpleGraphInclusive_figTwoDigraph`, `diam_toSimpleGraphInclusive_figTwoDigraph`.
    - Lemma `\label{obs:4}`: `isConverseInvariant_bridgeMirror`.
    - Section 2 Corollary: `exists_isConverseInvariant_maxTotalDegree_eq_and_isEmpty_antiAut`.

## Formalization Notes

- **Erratum 1** (Section 2, unlabelled Observation): the source claims `f_T(D) = f_T(D + (u, v))`
  for non-adjacent vertex-transitive vertices `u, v` of an orgraph `D`. This fails whenever
  `aut(D + (u, v)) ≠ aut(D) / 2` (witnessed on the connected 4-vertex oriented tree
  `D = orientedStar 3 3` with leaves `u = some 0`, `v = some 1`, where
  `f_T(D) = 1 ≠ 3 = f_T(D + (u, v))` in the transitive `4`-tournament `T`). The sharp identity
  is `2 * ism(D + (u, v), T) = ism(D, T)`, i.e.
  `2 * f_T(D + (u, v)) * aut(D + (u, v)) = f_T(D) * aut(D)`.
- Note on Section 2 Corollary: the source uses `D ≇ -D` (`IsEmpty D.AntiAut`), which on finite
  tournaments gives `f_T(D) = f_T(-D)` for every tournament `T` (`IsConverseInvariant`).
-/

@[expose] public section

namespace Papers.arxiv_2407_17051

open Finset Function Digraph

/-! ### Section 1: Maximum Total Degree -/

section MaxTotalDegree

variable {U V W : Type*}

/-- The maximum total degree `Δ(D) = sup_{v ∈ V} (d^+(v) + d^-(v))` of a finite digraph `D`
(taking the value `0` when `V` is empty, matching `SimpleGraph.maxDegree`). -/
noncomputable def maxTotalDegree [Fintype V] (D : Digraph V) : ℕ :=
  Finset.univ.sup D.totalDegree

/-- Definitional unfolding of `maxTotalDegree`. -/
lemma maxTotalDegree_def [Fintype V] (D : Digraph V) :
    maxTotalDegree D = Finset.univ.sup D.totalDegree := rfl

/-- Every vertex of a finite digraph has total degree at most `maxTotalDegree D`. -/
theorem totalDegree_le_maxTotalDegree [Fintype V] (D : Digraph V) (v : V) :
    D.totalDegree v ≤ maxTotalDegree D := by
  rw [maxTotalDegree_def]
  exact Finset.le_sup (f := D.totalDegree) (Finset.mem_univ v)

/-- Every finite nonempty digraph has a vertex attaining `maxTotalDegree D`. -/
theorem exists_totalDegree_eq_maxTotalDegree [Fintype V] [Nonempty V] (D : Digraph V) :
    ∃ v : V, D.totalDegree v = maxTotalDegree D := by
  rw [maxTotalDegree_def]
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty D.totalDegree
  exact ⟨v, hv.symm⟩

/-- `maxTotalDegree D ≤ k` if and only if every vertex has total degree at most `k`. -/
theorem maxTotalDegree_le_iff [Fintype V] {D : Digraph V} {k : ℕ} :
    maxTotalDegree D ≤ k ↔ ∀ v : V, D.totalDegree v ≤ k := by
  rw [maxTotalDegree_def, Finset.sup_le_iff]
  simp

/-- The empty digraph `⊥` has maximum total degree `0`. -/
@[simp] theorem maxTotalDegree_bot [Fintype V] : maxTotalDegree (⊥ : Digraph V) = 0 := by
  rw [maxTotalDegree_def]
  simp

/-- Arc reversal preserves the maximum total degree of a finite digraph. -/
@[simp] theorem maxTotalDegree_reverse [Fintype V] (D : Digraph V) :
    maxTotalDegree D.reverse = maxTotalDegree D := by
  rw [maxTotalDegree_def, maxTotalDegree_def]
  congr 1
  ext v
  exact totalDegree_reverse D v

/-- Digraph isomorphisms preserve vertex total degrees on finite vertex types. -/
theorem iso_totalDegree_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (v : V) : E.totalDegree (φ v) = D.totalDegree v := by
  rw [totalDegree_def, totalDegree_def, φ.outDegree_eq v, φ.inDegree_eq v]

/-- Digraph isomorphisms preserve maximum total degree on finite vertex types. -/
theorem iso_maxTotalDegree_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : maxTotalDegree E = maxTotalDegree D := by
  refine le_antisymm ?_ ?_
  · rw [maxTotalDegree_le_iff]
    intro w
    obtain ⟨v, rfl⟩ := φ.surjective w
    rw [iso_totalDegree_eq φ v]
    exact totalDegree_le_maxTotalDegree D v
  · rw [maxTotalDegree_le_iff]
    intro v
    rw [← iso_totalDegree_eq φ v]
    exact totalDegree_le_maxTotalDegree E (φ v)

/-- For any orientation `D` of a finite simple graph `G`, `maxTotalDegree D = G.maxDegree`. -/
theorem isOrientationOf_maxTotalDegree_eq_maxDegree [Fintype V] {D : Digraph V}
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : D.IsOrientationOf G) :
    maxTotalDegree D = G.maxDegree := by
  refine le_antisymm ?_ ?_
  · rw [maxTotalDegree_le_iff]
    intro v
    rw [totalDegree_def, h.outDegree_add_inDegree v]
    exact G.degree_le_maxDegree v
  · refine G.maxDegree_le_of_forall_degree_le _ fun v ↦ ?_
    rw [← h.outDegree_add_inDegree v, ← totalDegree_def]
    exact totalDegree_le_maxTotalDegree D v

end MaxTotalDegree

/-! ### Section 2: Oriented Stars -/

section OrientedStar

/-- The oriented star `K⃗^i_{1, d}` on `Option (Fin d)` with center `none` having out-arcs to the
first `i` leaves `some j` (`j.val < i`) and in-arcs from the remaining leaves (`i ≤ j.val`). -/
def orientedStar (d i : ℕ) : Digraph (Option (Fin d)) where
  Adj x y := match x, y with
    | none, some j => j.val < i
    | some j, none => i ≤ j.val
    | _, _ => False

/-- Definitional unfolding of `orientedStar`. -/
lemma orientedStar_def (d i : ℕ) :
    orientedStar d i =
      ⟨fun x y ↦ match x, y with
        | none, some j => j.val < i
        | some j, none => i ≤ j.val
        | _, _ => False⟩ := rfl

/-- Adjacency characterization from center `none` to leaf `some j` in `orientedStar d i`. -/
@[simp, grind =] theorem orientedStar_adj_none_some (d i : ℕ) (j : Fin d) :
    (orientedStar d i).Adj none (some j) ↔ j.val < i := .rfl

/-- Adjacency characterization from leaf `some j` to center `none` in `orientedStar d i`. -/
@[simp, grind =] theorem orientedStar_adj_some_none (d i : ℕ) (j : Fin d) :
    (orientedStar d i).Adj (some j) none ↔ i ≤ j.val := .rfl

/-- There is no self-loop at `none` in `orientedStar d i`. -/
@[simp] theorem orientedStar_adj_none_none (d i : ℕ) :
    ¬ (orientedStar d i).Adj none none := id

/-- There are no arcs between leaves in `orientedStar d i`. -/
@[simp] theorem orientedStar_adj_some_some (d i : ℕ) (j k : Fin d) :
    ¬ (orientedStar d i).Adj (some j) (some k) := id

/-- Decidable adjacency instance for `orientedStar`. -/
instance instDecidableRelOrientedStarAdj (d i : ℕ) : DecidableRel (orientedStar d i).Adj
  | none, none => isFalse (orientedStar_adj_none_none d i)
  | none, some j => decidable_of_iff (j.val < i) (orientedStar_adj_none_some d i j).symm
  | some j, none => decidable_of_iff (i ≤ j.val) (orientedStar_adj_some_none d i j).symm
  | some j, some k => isFalse (orientedStar_adj_some_some d i j k)

/-- Every `orientedStar d i` is an oriented (asymmetric) digraph. -/
theorem orientedStar_isOriented (d i : ℕ) : (orientedStar d i).IsOriented := by
  intro x y hxy hyx
  cases x with
  | none => cases y with
    | none => exact hxy
    | some j => exact absurd hxy (Nat.not_lt_of_ge hyx)
  | some j => cases y with
    | none => exact absurd hyx (Nat.not_lt_of_ge hxy)
    | some k => exact hxy

/-- `orientedStar d i` is an orientation of `SimpleGraph.starGraph none`. -/
theorem orientedStar_isOrientationOf_starGraph (d i : ℕ) :
    (orientedStar d i).IsOrientationOf (SimpleGraph.starGraph none) := by
  rw [isOrientationOf_iff]
  refine ⟨orientedStar_isOriented d i, ?_⟩
  ext x y
  simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.starGraph_adj]
  cases x with
  | none => cases y with
    | none => simp
    | some j =>
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, orientedStar_adj_none_some,
        orientedStar_adj_some_none, true_and, true_or]
      rw [iff_true]
      exact Nat.lt_or_ge j.val i
  | some j => cases y with
    | none =>
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, orientedStar_adj_some_none,
        orientedStar_adj_none_some, true_and, or_true]
      rw [iff_true]
      exact (Nat.lt_or_ge j.val i).symm
    | some k => simp

private lemma card_filter_option_some_eq {d : ℕ} (P : Fin d → Prop) [DecidablePred P]
    (Q : Option (Fin d) → Prop) [DecidablePred Q]
    (hQ_none : ¬ Q none) (hQ_some : ∀ j : Fin d, Q (some j) ↔ P j) :
    #{x : Option (Fin d) | Q x} = Fintype.card {j : Fin d // P j} := by
  rw [Fintype.card_subtype]
  refine Finset.card_bij (fun x hx ↦ match x with
      | none => absurd (mem_filter.mp hx).2 hQ_none | some j => j)
    (fun x hx ↦ by
      cases x with
      | none => exact absurd (mem_filter.mp hx).2 hQ_none
      | some j => simpa [hQ_some] using (mem_filter.mp hx).2)
    (fun x₁ hx₁ x₂ hx₂ h ↦ by
      cases x₁ with
      | none => exact absurd (mem_filter.mp hx₁).2 hQ_none
      | some j₁ => cases x₂ with
        | none => exact absurd (mem_filter.mp hx₂).2 hQ_none
        | some j₂ => exact congrArg Option.some h)
    (fun j hj ↦ ⟨some j, by simpa [hQ_some] using hj, rfl⟩)

/-- The center `none` of `orientedStar d i` has outdegree `min i d`. -/
@[simp] theorem outDegree_orientedStar_none (d i : ℕ) :
    (orientedStar d i).outDegree none = min i d := by
  rw [outDegree_eq_card_filter, card_filter_option_some_eq (fun j : Fin d ↦ j.val < i)
    (fun x ↦ (orientedStar d i).Adj none x) (orientedStar_adj_none_none d i)
    (orientedStar_adj_none_some d i)]
  have e : {j : Fin d // j.val < i} ≃ Fin (min i d) :=
    { toFun := fun j ↦ ⟨j.1.val, lt_min j.2 j.1.isLt⟩
      invFun := fun k ↦ ⟨⟨k.val, lt_of_lt_of_le k.isLt (min_le_right i d)⟩,
        lt_of_lt_of_le k.isLt (min_le_left i d)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  simpa using Fintype.card_congr e

/-- The center `none` of `orientedStar d i` has indegree `d - min i d`. -/
@[simp] theorem inDegree_orientedStar_none (d i : ℕ) :
    (orientedStar d i).inDegree none = d - min i d := by
  rw [inDegree_eq_card_filter, card_filter_option_some_eq (fun j : Fin d ↦ i ≤ j.val)
    (fun x ↦ (orientedStar d i).Adj x none) (orientedStar_adj_none_none d i)
    (orientedStar_adj_some_none d i)]
  have e : {j : Fin d // i ≤ j.val} ≃ Fin (d - min i d) :=
    { toFun := fun j ↦ ⟨j.1.val - min i d, by have := j.1.isLt; have := j.2; omega⟩
      invFun := fun k ↦ ⟨⟨k.val + min i d, by have := k.isLt; omega⟩, by
        dsimp; have := k.isLt; omega⟩
      left_inv := fun j ↦ by have := j.2; ext; dsimp; omega
      right_inv := fun k ↦ by ext; dsimp; omega }
  simpa using Fintype.card_congr e

/-- Each leaf `some j` of `orientedStar d i` has outdegree `1` if `i ≤ j.val`, else `0`. -/
@[simp] theorem outDegree_orientedStar_some (d i : ℕ) (j : Fin d) :
    (orientedStar d i).outDegree (some j) = if i ≤ j.val then 1 else 0 := by
  rw [outDegree_eq_card_filter]
  split_ifs with h
  · rw [show Finset.univ.filter (fun x ↦ (orientedStar d i).Adj (some j) x) = {none} by
      ext x; cases x <;> simp [h], Finset.card_singleton]
  · rw [show Finset.univ.filter (fun x ↦ (orientedStar d i).Adj (some j) x) = ∅ by
      ext x; cases x <;> simp [h], Finset.card_empty]

/-- Each leaf `some j` of `orientedStar d i` has indegree `1` if `j.val < i`, else `0`. -/
@[simp] theorem inDegree_orientedStar_some (d i : ℕ) (j : Fin d) :
    (orientedStar d i).inDegree (some j) = if j.val < i then 1 else 0 := by
  rw [inDegree_eq_card_filter]
  split_ifs with h
  · rw [show Finset.univ.filter (fun x ↦ (orientedStar d i).Adj x (some j)) = {none} by
      ext x; cases x <;> simp [h], Finset.card_singleton]
  · rw [show Finset.univ.filter (fun x ↦ (orientedStar d i).Adj x (some j)) = ∅ by
      ext x; cases x <;> simp [h], Finset.card_empty]

/-- The center `none` of `orientedStar d i` has total degree `d`. -/
@[simp] theorem totalDegree_orientedStar_none (d i : ℕ) :
    (orientedStar d i).totalDegree none = d := by
  rw [totalDegree_def, outDegree_orientedStar_none, inDegree_orientedStar_none]
  have hle : min i d ≤ d := min_le_right i d
  omega

/-- Each leaf `some j` of `orientedStar d i` has total degree `1`. -/
@[simp] theorem totalDegree_orientedStar_some (d i : ℕ) (j : Fin d) :
    (orientedStar d i).totalDegree (some j) = 1 := by
  rw [totalDegree_def, outDegree_orientedStar_some, inDegree_orientedStar_some]
  split_ifs <;> omega

/-- Explicit isomorphism `(orientedStar d i).reverse.Iso (orientedStar d (d - i))` for `i ≤ d`,
reversing the leaf indices via `Fin.revPerm`. -/
def orientedStarReverseIso {d i : ℕ} (hi : i ≤ d) :
    (orientedStar d i).reverse.Iso (orientedStar d (d - i)) where
  toEquiv := Equiv.optionCongr Fin.revPerm
  map_rel_iff' := by
    intro x y
    cases x with
    | none => cases y with
      | none => simp
      | some j =>
        have hj := j.isLt
        simp only [Equiv.optionCongr_apply, Option.map_none, Option.map_some, Fin.revPerm_apply,
          orientedStar_adj_none_some, reverse_adj, orientedStar_adj_some_none, Fin.val_rev]
        omega
    | some j => cases y with
      | none =>
        have hj := j.isLt
        simp only [Equiv.optionCongr_apply, Option.map_some, Option.map_none, Fin.revPerm_apply,
          orientedStar_adj_some_none, reverse_adj, orientedStar_adj_none_some, Fin.val_rev]
        omega
      | some k => simp

/-- Definitional unfolding of `orientedStarReverseIso`. -/
lemma orientedStarReverseIso_def {d i : ℕ} (hi : i ≤ d) :
    (orientedStarReverseIso hi).toEquiv = Equiv.optionCongr Fin.revPerm := rfl

@[simp, grind =] theorem orientedStarReverseIso_apply_none {d i : ℕ} (hi : i ≤ d) :
    orientedStarReverseIso hi none = none := rfl

@[simp, grind =] theorem orientedStarReverseIso_apply_some {d i : ℕ} (hi : i ≤ d) (j : Fin d) :
    orientedStarReverseIso hi (some j) = some j.rev := rfl

@[simp, grind =] theorem orientedStarReverseIso_symm_apply_none {d i : ℕ} (hi : i ≤ d) :
    (orientedStarReverseIso hi).symm none = none := rfl

@[simp, grind =] theorem orientedStarReverseIso_symm_apply_some {d i : ℕ} (hi : i ≤ d) (j : Fin d) :
    (orientedStarReverseIso hi).symm (some j) = some j.rev := rfl

/-- When `i ≤ d`, the converse of `orientedStar d i` is isomorphic to `orientedStar d (d - i)`. -/
theorem orientedStar_reverse_iso {d i : ℕ} (hi : i ≤ d) :
    Nonempty ((orientedStar d i).reverse.Iso (orientedStar d (d - i))) :=
  ⟨orientedStarReverseIso hi⟩

end OrientedStar

/-! ### Section 3: Bridge-Mirror Operation and Converse Invariance -/

section BridgeMirror

variable {U V W : Type*}

/-- Bridge-mirroring a digraph `D` at vertex `u`: takes the disjoint union `D.sum D` on `V ⊕ V`
and inserts the bridge arc `(Sum.inl u, Sum.inr u)`. -/
def bridgeMirror (D : Digraph V) (u : V) : Digraph (V ⊕ V) :=
  (D.sum D).insertArc (.inl u) (.inr u)

/-- Definitional unfolding of `bridgeMirror`. -/
lemma bridgeMirror_def (D : Digraph V) (u : V) :
    bridgeMirror D u = (D.sum D).insertArc (.inl u) (.inr u) := rfl

/-- Left-summand adjacency in `bridgeMirror D u` coincides with `D.Adj`. -/
@[simp, grind =] theorem bridgeMirror_adj_inl_inl (D : Digraph V) (u a b : V) :
    (bridgeMirror D u).Adj (.inl a) (.inl b) ↔ D.Adj a b := by
  rw [bridgeMirror_def, insertArc_adj, sum_adj_inl_inl]
  simp

/-- Right-summand adjacency in `bridgeMirror D u` coincides with `D.Adj`. -/
@[simp, grind =] theorem bridgeMirror_adj_inr_inr (D : Digraph V) (u a b : V) :
    (bridgeMirror D u).Adj (.inr a) (.inr b) ↔ D.Adj a b := by
  rw [bridgeMirror_def, insertArc_adj, sum_adj_inr_inr]
  simp

/-- Cross-summand adjacency from left to right in `bridgeMirror D u` holds only at `(u, u)`. -/
@[simp, grind =] theorem bridgeMirror_adj_inl_inr (D : Digraph V) (u a b : V) :
    (bridgeMirror D u).Adj (.inl a) (.inr b) ↔ a = u ∧ b = u := by
  rw [bridgeMirror_def, insertArc_adj]
  simp [sum_adj_inl_inr]

/-- There are no arcs from the right summand to the left summand in `bridgeMirror D u`. -/
@[simp] theorem bridgeMirror_adj_inr_inl (D : Digraph V) (u a b : V) :
    ¬ (bridgeMirror D u).Adj (.inr a) (.inl b) := by
  rw [bridgeMirror_def, insertArc_adj]
  simp [sum_adj_inr_inl]

/-- Decidable adjacency instance for `bridgeMirror`. -/
instance instDecidableRelBridgeMirrorAdj [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (u : V) : DecidableRel (bridgeMirror D u).Adj
  | .inl a, .inl b => decidable_of_iff (D.Adj a b) (bridgeMirror_adj_inl_inl D u a b).symm
  | .inr a, .inr b => decidable_of_iff (D.Adj a b) (bridgeMirror_adj_inr_inr D u a b).symm
  | .inl a, .inr b =>
    decidable_of_iff (a = u ∧ b = u) (bridgeMirror_adj_inl_inr D u a b).symm
  | .inr a, .inl b => isFalse (bridgeMirror_adj_inr_inl D u a b)

/-- Bridge-mirroring preserves orientation (asymmetry). -/
theorem bridgeMirror_isOriented {D : Digraph V} (hD : D.IsOriented) (u : V) :
    (bridgeMirror D u).IsOriented := by
  rw [bridgeMirror_def]
  exact insertArc_isOriented (isOriented_sum_iff.mpr ⟨hD, hD⟩) Sum.inl_ne_inr
    (sum_adj_inr_inl D D u u)

/-- Outdegree of a left-summand vertex in `bridgeMirror D u`. -/
@[simp] theorem outDegree_bridgeMirror_inl [Fintype V] (D : Digraph V) (u a : V)
    [Decidable (a = u)] :
    (bridgeMirror D u).outDegree (.inl a) = D.outDegree a + if a = u then 1 else 0 := by
  classical
  rw [bridgeMirror_def, outDegree_insertArc, outDegree_sum_inl]
  by_cases h : a = u <;> simp [h, sum_adj_inl_inr]

/-- Outdegree of a right-summand vertex in `bridgeMirror D u`. -/
@[simp] theorem outDegree_bridgeMirror_inr [Fintype V] (D : Digraph V) (u a : V) :
    (bridgeMirror D u).outDegree (.inr a) = D.outDegree a := by
  classical
  rw [bridgeMirror_def, outDegree_insertArc, outDegree_sum_inr]
  simp

/-- Indegree of a left-summand vertex in `bridgeMirror D u`. -/
@[simp] theorem inDegree_bridgeMirror_inl [Fintype V] (D : Digraph V) (u a : V) :
    (bridgeMirror D u).inDegree (.inl a) = D.inDegree a := by
  classical
  rw [bridgeMirror_def, inDegree_insertArc, inDegree_sum_inl]
  simp

/-- Indegree of a right-summand vertex in `bridgeMirror D u`. -/
@[simp] theorem inDegree_bridgeMirror_inr [Fintype V] (D : Digraph V) (u a : V)
    [Decidable (a = u)] :
    (bridgeMirror D u).inDegree (.inr a) = D.inDegree a + if a = u then 1 else 0 := by
  classical
  rw [bridgeMirror_def, inDegree_insertArc, inDegree_sum_inr]
  by_cases h : a = u <;> simp [h, sum_adj_inl_inr]

/-- Total degree of a left-summand vertex in `bridgeMirror D u`. -/
@[simp] theorem totalDegree_bridgeMirror_inl [Fintype V] (D : Digraph V) (u a : V)
    [Decidable (a = u)] :
    (bridgeMirror D u).totalDegree (.inl a) = D.totalDegree a + if a = u then 1 else 0 := by
  rw [totalDegree_def, totalDegree_def, outDegree_bridgeMirror_inl, inDegree_bridgeMirror_inl]
  omega

/-- Total degree of a right-summand vertex in `bridgeMirror D u`. -/
@[simp] theorem totalDegree_bridgeMirror_inr [Fintype V] (D : Digraph V) (u a : V)
    [Decidable (a = u)] :
    (bridgeMirror D u).totalDegree (.inr a) = D.totalDegree a + if a = u then 1 else 0 := by
  rw [totalDegree_def, totalDegree_def, outDegree_bridgeMirror_inr, inDegree_bridgeMirror_inr]
  omega

/-- Functoriality of `bridgeMirror` under digraph isomorphism. -/
def iso_bridgeMirror {D : Digraph U} {E : Digraph W} (φ : D.Iso E) (u : U) :
    (bridgeMirror D u).Iso (bridgeMirror E (φ u)) where
  toEquiv := Equiv.sumCongr φ.toEquiv φ.toEquiv
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp [φ.map_rel_iff, φ.injective.eq_iff]

/-- Definitional unfolding of `iso_bridgeMirror`. -/
lemma iso_bridgeMirror_def {D : Digraph U} {E : Digraph W} (φ : D.Iso E) (u : U) :
    (iso_bridgeMirror φ u).toEquiv = Equiv.sumCongr φ.toEquiv φ.toEquiv := rfl

@[simp, grind =] theorem iso_bridgeMirror_apply_inl {D : Digraph U} {E : Digraph W}
    (φ : D.Iso E) (u a : U) : iso_bridgeMirror φ u (.inl a) = .inl (φ a) := rfl

@[simp, grind =] theorem iso_bridgeMirror_apply_inr {D : Digraph U} {E : Digraph W}
    (φ : D.Iso E) (u a : U) : iso_bridgeMirror φ u (.inr a) = .inr (φ a) := rfl

@[simp, grind =] theorem iso_bridgeMirror_symm_apply_inl {D : Digraph U} {E : Digraph W}
    (φ : D.Iso E) (u : U) (b : W) :
    (iso_bridgeMirror φ u).symm (.inl b) = .inl (φ.symm b) := rfl

@[simp, grind =] theorem iso_bridgeMirror_symm_apply_inr {D : Digraph U} {E : Digraph W}
    (φ : D.Iso E) (u : U) (b : W) :
    (iso_bridgeMirror φ u).symm (.inr b) = .inr (φ.symm b) := rfl

/-- Explicit isomorphism `(bridgeMirror D u).reverse.Iso (bridgeMirror D.reverse u)` via
`Equiv.sumComm`. -/
def bridgeMirrorReverseIso (D : Digraph V) (u : V) :
    (bridgeMirror D u).reverse.Iso (bridgeMirror D.reverse u) where
  toEquiv := Equiv.sumComm V V
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp [and_comm]

/-- Definitional unfolding of `bridgeMirrorReverseIso`. -/
lemma bridgeMirrorReverseIso_def (D : Digraph V) (u : V) :
    (bridgeMirrorReverseIso D u).toEquiv = Equiv.sumComm V V := rfl

@[simp, grind =] theorem bridgeMirrorReverseIso_apply_inl (D : Digraph V) (u a : V) :
    bridgeMirrorReverseIso D u (.inl a) = .inr a := rfl

@[simp, grind =] theorem bridgeMirrorReverseIso_apply_inr (D : Digraph V) (u a : V) :
    bridgeMirrorReverseIso D u (.inr a) = .inl a := rfl

@[simp, grind =] theorem bridgeMirrorReverseIso_symm_apply_inl (D : Digraph V) (u a : V) :
    (bridgeMirrorReverseIso D u).symm (.inl a) = .inr a := rfl

@[simp, grind =] theorem bridgeMirrorReverseIso_symm_apply_inr (D : Digraph V) (u a : V) :
    (bridgeMirrorReverseIso D u).symm (.inr a) = .inl a := rfl

/-- Reversing `bridgeMirror D u` yields a digraph isomorphic to `bridgeMirror D.reverse u`. -/
theorem bridgeMirror_reverse_iso (D : Digraph V) (u : V) :
    Nonempty ((bridgeMirror D u).reverse.Iso (bridgeMirror D.reverse u)) :=
  ⟨bridgeMirrorReverseIso D u⟩

/-- Bridge-mirroring preserves the property that the inclusive underlying simple graph is a tree.
-/
theorem isTree_toSimpleGraphInclusive_bridgeMirror {D : Digraph V}
    (hD : D.toSimpleGraphInclusive.IsTree) (u : V) :
    (bridgeMirror D u).toSimpleGraphInclusive.IsTree := by
  let T := D.toSimpleGraphInclusive
  have hT_att : (T.adjoinLeaf u).IsTree := SimpleGraph.isTree_attachLeaf hD u
  have hterm : (T.adjoinLeaf u).IsTerminalVertex none :=
    SimpleGraph.isTerminalVertex_attachLeaf_none T u
  have hglue : (SimpleGraph.glueTrees (T.adjoinLeaf u) (T.adjoinLeaf u) none none).IsTree :=
    SimpleGraph.isTree_glueTrees hT_att hT_att hterm hterm
  let eSide : {v : Option V // v ≠ none} ≃ V :=
    { toFun := fun x ↦ x.1.get (Option.isSome_iff_ne_none.mpr x.2)
      invFun := fun v ↦ ⟨some v, Option.some_ne_none v⟩
      left_inv := fun x ↦ by
        rcases x with ⟨_ | v, hx⟩
        · exact (hx rfl).elim
        · rfl
      right_inv := fun _ ↦ rfl }
  let φ : SimpleGraph.glueTrees (T.adjoinLeaf u) (T.adjoinLeaf u) none none ≃g
      (bridgeMirror D u).toSimpleGraphInclusive :=
    { toEquiv := Equiv.sumCongr eSide eSide
      map_rel_iff' := by
        intro x y
        rcases x with ⟨_ | a, ha⟩ | ⟨_ | a, ha⟩ <;> rcases y with ⟨_ | b, hb⟩ | ⟨_ | b, hb⟩
        all_goals try exact (ha rfl).elim
        all_goals try exact (hb rfl).elim
        · simp only [Equiv.sumCongr_apply, Sum.map_inl, eSide, Equiv.coe_fn_mk, Option.get_some,
            toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq, Sum.inl.injEq,
            bridgeMirror_adj_inl_inl, SimpleGraph.glueTrees_adj_inl_inl,
            SimpleGraph.attachLeaf_adj_some_some]
          rfl
        · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, eSide, Equiv.coe_fn_mk,
            Option.get_some, toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq, reduceCtorEq,
            not_false_eq_true, bridgeMirror_adj_inl_inr, bridgeMirror_adj_inr_inl, or_false,
            true_and, SimpleGraph.glueTrees_adj_inl_inr, SimpleGraph.attachLeaf_adj_none_some]
        · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, eSide, Equiv.coe_fn_mk,
            Option.get_some, toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq, reduceCtorEq,
            not_false_eq_true, bridgeMirror_adj_inr_inl, bridgeMirror_adj_inl_inr, false_or,
            true_and, SimpleGraph.glueTrees_adj_inr_inl, SimpleGraph.attachLeaf_adj_none_some]
          exact and_comm
        · simp only [Equiv.sumCongr_apply, Sum.map_inr, eSide, Equiv.coe_fn_mk, Option.get_some,
            toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq, Sum.inr.injEq,
            bridgeMirror_adj_inr_inr, SimpleGraph.glueTrees_adj_inr_inr,
            SimpleGraph.attachLeaf_adj_some_some]
          rfl }
  exact φ.isTree_iff.mp hglue

/-- Bridge-mirroring any converse-invariant digraph at any vertex preserves converse invariance. -/
theorem isConverseInvariant_bridgeMirror {D : Digraph V} (hD : D.IsConverseInvariant) (u : V) :
    (bridgeMirror D u).IsConverseInvariant := by
  have hsum : (D.sum D).IsConverseInvariant := hD.sum hD
  have hvt : (D.sum D).IsVertexTransitivePair (.inl u) (.inr u) := by
    refine ⟨⟨Equiv.sumComm V V, fun {x y} ↦ ?_⟩, rfl, rfl⟩
    cases x <;> cases y <;> simp
  rw [bridgeMirror_def]
  exact hsum.insertArc Sum.inl_ne_inr hvt

end BridgeMirror

/-! ### Section 4: The 6-Vertex Diameter-3 Witness `figTwoDigraph` -/

section FigTwo

/-- The 6-vertex converse-invariant oriented tree `2(K⃗^0_{1,2})^+_u`, obtained by bridge-mirroring
the oriented in-star `orientedStar 2 0` at its sink `none`. -/
def figTwoDigraph : Digraph (Option (Fin 2) ⊕ Option (Fin 2)) :=
  bridgeMirror (orientedStar 2 0) none

/-- Definitional unfolding of `figTwoDigraph`. -/
lemma figTwoDigraph_def :
    figTwoDigraph = bridgeMirror (orientedStar 2 0) none := rfl

/-- Adjacency characterization for `figTwoDigraph`. -/
@[simp, grind =] theorem figTwoDigraph_adj (x y : Option (Fin 2) ⊕ Option (Fin 2)) :
    figTwoDigraph.Adj x y ↔ (bridgeMirror (orientedStar 2 0) none).Adj x y := .rfl

/-- Decidable adjacency instance for `figTwoDigraph`. -/
instance instDecidableRelFigTwoDigraphAdj : DecidableRel figTwoDigraph.Adj :=
  fun x y ↦ inferInstanceAs (Decidable ((bridgeMirror (orientedStar 2 0) none).Adj x y))

/-- The converse form `2(K⃗^2_{1,2})^+_u` of `figTwoDigraph`, obtained by bridge-mirroring the
oriented out-star `orientedStar 2 2` at its source `none`. -/
def figTwoConverseDigraph : Digraph (Option (Fin 2) ⊕ Option (Fin 2)) :=
  bridgeMirror (orientedStar 2 2) none

/-- Definitional unfolding of `figTwoConverseDigraph`. -/
lemma figTwoConverseDigraph_def :
    figTwoConverseDigraph = bridgeMirror (orientedStar 2 2) none := rfl

/-- Adjacency characterization for `figTwoConverseDigraph`. -/
@[simp, grind =] theorem figTwoConverseDigraph_adj (x y : Option (Fin 2) ⊕ Option (Fin 2)) :
    figTwoConverseDigraph.Adj x y ↔ (bridgeMirror (orientedStar 2 2) none).Adj x y := .rfl

/-- Decidable adjacency instance for `figTwoConverseDigraph`. -/
instance instDecidableRelFigTwoConverseDigraphAdj : DecidableRel figTwoConverseDigraph.Adj :=
  fun x y ↦ inferInstanceAs (Decidable ((bridgeMirror (orientedStar 2 2) none).Adj x y))

/-- Explicit isomorphism between `figTwoDigraph.reverse` and `figTwoConverseDigraph`. -/
def figTwoDigraphReverseIso : figTwoDigraph.reverse.Iso figTwoConverseDigraph :=
  (bridgeMirrorReverseIso (orientedStar 2 0) none).trans
    (iso_bridgeMirror (orientedStarReverseIso (d := 2) (i := 0) (by decide)) none)

/-- Definitional unfolding of `figTwoDigraphReverseIso`. -/
lemma figTwoDigraphReverseIso_def :
    figTwoDigraphReverseIso =
      (bridgeMirrorReverseIso (orientedStar 2 0) none).trans
        (iso_bridgeMirror (orientedStarReverseIso (d := 2) (i := 0) (by decide)) none) := rfl

@[simp, grind =] theorem figTwoDigraphReverseIso_apply_inl (a : Option (Fin 2)) :
    figTwoDigraphReverseIso (.inl a) = .inr (Option.map Fin.rev a) := by
  cases a <;> rfl

@[simp, grind =] theorem figTwoDigraphReverseIso_apply_inr (a : Option (Fin 2)) :
    figTwoDigraphReverseIso (.inr a) = .inl (Option.map Fin.rev a) := by
  cases a <;> rfl

@[simp, grind =] theorem figTwoDigraphReverseIso_symm_apply_inl (a : Option (Fin 2)) :
    figTwoDigraphReverseIso.symm (.inl a) = .inr (Option.map Fin.rev a) := by
  cases a <;> rfl

@[simp, grind =] theorem figTwoDigraphReverseIso_symm_apply_inr (a : Option (Fin 2)) :
    figTwoDigraphReverseIso.symm (.inr a) = .inl (Option.map Fin.rev a) := by
  cases a <;> rfl

/-- `figTwoDigraph` is converse invariant. -/
theorem isConverseInvariant_figTwoDigraph : figTwoDigraph.IsConverseInvariant := by
  have hstar : (orientedStar 2 0).IsConverseInvariant := by
    refine (orientedStar_isOrientationOf_starGraph 2 0).isConverseInvariant_of_forall_degree_le_two
      fun v ↦ ?_
    cases v with
    | none =>
      rw [SimpleGraph.degree_starGraph_center, Fintype.card_option, Fintype.card_fin]
    | some j =>
      rw [SimpleGraph.degree_starGraph_of_ne_center (Option.some_ne_none j)]
      decide
  rw [figTwoDigraph_def]
  exact isConverseInvariant_bridgeMirror hstar none

/-- `figTwoDigraph` is not self-converse (`IsEmpty figTwoDigraph.AntiAut`). -/
theorem isEmpty_antiAut_figTwoDigraph : IsEmpty figTwoDigraph.AntiAut := by
  refine ⟨fun α ↦ ?_⟩
  have hin : figTwoDigraph.inDegree (.inr none) = 3 := by
    rw [figTwoDigraph_def, inDegree_bridgeMirror_inr, inDegree_orientedStar_none]
    simp
  have hout_eq : figTwoDigraph.outDegree (α (.inr none)) = 3 := by
    rw [α.outDegree_eq_inDegree (.inr none), hin]
  have hout_le : ∀ v, figTwoDigraph.outDegree v ≤ 1 := by
    intro v
    rw [figTwoDigraph_def]
    rcases v with (_ | j) | (_ | j) <;> simp
  have := hout_le (α (.inr none))
  omega

/-- The maximum total degree of `figTwoDigraph` is `3`. -/
theorem maxTotalDegree_figTwoDigraph : maxTotalDegree figTwoDigraph = 3 := by
  refine le_antisymm ?_ ?_
  · rw [maxTotalDegree_le_iff]
    intro v
    rw [figTwoDigraph_def]
    rcases v with (_ | j) | (_ | j) <;> simp
  · have htot : figTwoDigraph.totalDegree (.inr none) = 3 := by
      rw [figTwoDigraph_def]
      simp
    exact htot ▸ totalDegree_le_maxTotalDegree figTwoDigraph (.inr none)

/-- The inclusive underlying simple graph of `figTwoDigraph` is a tree. -/
theorem isTree_toSimpleGraphInclusive_figTwoDigraph :
    figTwoDigraph.toSimpleGraphInclusive.IsTree := by
  rw [figTwoDigraph_def]
  refine isTree_toSimpleGraphInclusive_bridgeMirror ?_ none
  rw [(orientedStar_isOrientationOf_starGraph 2 0).toSimpleGraphInclusive_eq]
  exact SimpleGraph.isTree_starGraph none

/-- The inclusive underlying simple graph of `figTwoDigraph` has diameter `3`. -/
theorem diam_toSimpleGraphInclusive_figTwoDigraph :
    figTwoDigraph.toSimpleGraphInclusive.diam = 3 := by
  let G := figTwoDigraph.toSimpleGraphInclusive
  have hadj_inl : ∀ j : Fin 2, G.Adj (.inl (some j)) (.inl none) := fun j ↦ by
    refine ⟨by simp, .inl ?_⟩
    rw [figTwoDigraph_adj, bridgeMirror_adj_inl_inl, orientedStar_adj_some_none]
    exact Nat.zero_le _
  have hadj_inr : ∀ j : Fin 2, G.Adj (.inr (some j)) (.inr none) := fun j ↦ by
    refine ⟨by simp, .inl ?_⟩
    rw [figTwoDigraph_adj, bridgeMirror_adj_inr_inr, orientedStar_adj_some_none]
    exact Nat.zero_le _
  have hadj_bridge : G.Adj (.inl none) (.inr none) := by
    refine ⟨by simp, .inl ?_⟩
    rw [figTwoDigraph_adj, bridgeMirror_adj_inl_inr]
    exact ⟨rfl, rfl⟩
  have hedist_inl : ∀ a : Option (Fin 2), G.edist (.inl a) (.inl none) ≤ 1 := fun
    | none => by simp
    | some j => (SimpleGraph.edist_eq_one_iff_adj.mpr (hadj_inl j)).le
  have hedist_inr : ∀ a : Option (Fin 2), G.edist (.inr a) (.inr none) ≤ 1 := fun
    | none => by simp
    | some j => (SimpleGraph.edist_eq_one_iff_adj.mpr (hadj_inr j)).le
  have hbridge_le : G.edist (.inl none) (.inr none) ≤ 1 :=
    (SimpleGraph.edist_eq_one_iff_adj.mpr hadj_bridge).le
  have h23 : (1 + 1 : ℕ∞) ≤ 3 := by decide
  have h33 : (1 + (1 + 1) : ℕ∞) ≤ 3 := le_rfl
  have hediam_le : G.ediam ≤ 3 := by
    refine SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_
    rcases x with a | a <;> rcases y with b | b
    · refine G.edist_triangle.trans (le_trans (add_le_add (hedist_inl a) ?_) h23)
      rw [SimpleGraph.edist_comm (G := G)]; exact hedist_inl b
    · refine G.edist_triangle.trans (le_trans (add_le_add (hedist_inl a)
        (G.edist_triangle.trans (add_le_add hbridge_le ?_))) h33)
      rw [SimpleGraph.edist_comm (G := G)]; exact hedist_inr b
    · refine G.edist_triangle.trans (le_trans (add_le_add (hedist_inr a)
        ((G.edist_triangle (v := .inl none)).trans (add_le_add ?_ ?_))) h33)
      · rw [SimpleGraph.edist_comm (G := G)]; exact hbridge_le
      · rw [SimpleGraph.edist_comm (G := G)]; exact hedist_inl b
    · refine G.edist_triangle.trans (le_trans (add_le_add (hedist_inr a) ?_) h23)
      rw [SimpleGraph.edist_comm (G := G)]; exact hedist_inr b
  have htwo_lt : 2 < G.edist (.inl (some 0)) (.inr (some 0)) := by
    rw [SimpleGraph.two_lt_edist_iff]
    refine ⟨by simp, by simp [G, toSimpleGraphInclusive, SimpleGraph.fromRel_adj], ?_⟩
    ext w
    simp only [SimpleGraph.mem_commonNeighbors, Set.mem_empty_iff_false, iff_false, not_and]
    intro hw1 hw2
    rcases w with (_ | j) | (_ | j) <;>
      simp [G, toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hw1 hw2
  have hthree_le : (3 : ℕ∞) ≤ G.edist (.inl (some 0)) (.inr (some 0)) :=
    Order.add_one_le_of_lt htwo_lt
  have hediam_eq : G.ediam = 3 :=
    le_antisymm hediam_le (hthree_le.trans SimpleGraph.edist_le_ediam)
  change G.diam = 3
  rw [SimpleGraph.diam, hediam_eq]
  rfl

end FigTwo

/-! ### Section 5: Vertex-Transitive Arc Addition Disproof and Sharp Identities -/

section Errata

variable {U W : Type*}

/-- Counterexample to unlabeled arc-addition invariance on a connected 4-vertex oriented tree:
`D = orientedStar 3 3` on `Option (Fin 3)` with distinct non-adjacent vertex-transitive leaves
`u = some 0`, `v = some 1`, and the transitive `4`-tournament
`T = ofLinearOrder (inferInstance : LinearOrder (Fin 4))` satisfy `D.IsOriented`,
`D.toSimpleGraphInclusive.IsTree`, `maxTotalDegree D = 3`, `u ≠ v`, `¬ D.Adj u v`, `¬ D.Adj v u`,
and `D.IsVertexTransitivePair u v`, yet
`D.subdigraphCount T = 1 ≠ 3 = (D.insertArc u v).subdigraphCount T`. -/
theorem erratum_obs1_subdigraphCount_insertArc_false :
    let D : Digraph (Option (Fin 3)) := orientedStar 3 3
    let u : Option (Fin 3) := some 0
    let v : Option (Fin 3) := some 1
    let T : Digraph (Fin 4) := ofLinearOrder (inferInstance : LinearOrder (Fin 4))
    D.IsOriented ∧ D.toSimpleGraphInclusive.IsTree ∧ maxTotalDegree D = 3 ∧
      u ≠ v ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u ∧ D.IsVertexTransitivePair u v ∧
      T.IsTournament ∧ D.subdigraphCount T = 1 ∧ (D.insertArc u v).subdigraphCount T = 3 ∧
      D.subdigraphCount T ≠ (D.insertArc u v).subdigraphCount T := by
  intro D u v T
  have hD_or : D.IsOriented := orientedStar_isOriented 3 3
  have hD_tree : D.toSimpleGraphInclusive.IsTree := by
    rw [(orientedStar_isOrientationOf_starGraph 3 3).toSimpleGraphInclusive_eq]
    exact SimpleGraph.isTree_starGraph none
  have hD_max : maxTotalDegree D = 3 := by
    refine le_antisymm ?_ ?_
    · rw [maxTotalDegree_le_iff]
      rintro (_ | j) <;> simp [D]
    · have h0 : D.totalDegree none = 3 := totalDegree_orientedStar_none 3 3
      have hle := totalDegree_le_maxTotalDegree D none
      omega
  have hne : u ≠ v := by decide
  have hnuv : ¬ D.Adj u v := orientedStar_adj_some_some 3 3 0 1
  have hnvu : ¬ D.Adj v u := orientedStar_adj_some_some 3 3 1 0
  have hvt : D.IsVertexTransitivePair u v := by
    refine ⟨⟨Equiv.optionCongr (Equiv.swap 0 1), fun {x y} ↦ ?_⟩, rfl, rfl⟩
    fin_cases x <;> fin_cases y <;> decide
  have hT : T.IsTournament := isTournament_ofLinearOrder _
  have hφ_none : ∀ φ : D.Iso D, φ none = none := fun φ ↦ by
    rcases hx : φ none with _ | j
    · rfl
    · obtain ⟨w, hw⟩ := φ.surjective none
      have hadj : D.Adj w none := by
        rw [← φ.map_rel_iff, hw, hx]
        exact (orientedStar_adj_none_some 3 3 j).mpr j.isLt
      rcases w with _ | i
      · exact False.elim (orientedStar_adj_none_none 3 3 hadj)
      · rw [orientedStar_adj_some_none] at hadj; exact absurd hadj (not_le_of_gt i.isLt)
  have hautD : D.autCount = 6 := by
    rw [autCount_def]
    let e : D.Iso D ≃ Equiv.Perm (Fin 3) :=
      { toFun := fun φ ↦
          { toFun := fun j ↦ (φ (some j)).get (Option.isSome_iff_ne_none.mpr fun h ↦
              Option.some_ne_none j (φ.injective (h.trans (hφ_none φ).symm)))
            invFun := fun j ↦ (φ.symm (some j)).get (Option.isSome_iff_ne_none.mpr fun h ↦
              Option.some_ne_none j (φ.symm.injective (h.trans (hφ_none φ.symm).symm)))
            left_inv := fun j ↦ by simp
            right_inv := fun j ↦ by simp }
        invFun := fun p ↦
          ⟨Equiv.optionCongr p, fun {x y} ↦ by
            rcases x with _ | i <;> rcases y with _ | j
            · rfl
            · simp [D, j.isLt, (p j).isLt]
            · simp [D, not_le_of_gt i.isLt, not_le_of_gt (p i).isLt]
            · rfl⟩
        left_inv := fun φ ↦ RelIso.ext fun
          | none => (hφ_none φ).symm
          | some j => Option.some_get _
        right_inv := fun p ↦ by ext j; rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hf_none : ∀ f : D.Copy T, f none = 0 := fun f ↦ by
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by decide⟩
    obtain ⟨x, hx⟩ := hbij.2 0
    rcases x with _ | j
    · exact hx
    · have hadj : T.Adj (f none) 0 := hx ▸ f.map_adj ((orientedStar_adj_none_some 3 3 j).mpr j.isLt)
      rw [ofLinearOrder_adj, Fin.lt_def] at hadj
      exact absurd hadj (Nat.not_lt_zero _)
  have hf_some : ∀ (f : D.Copy T) (j : Fin 3), f (some j) ≠ 0 := fun f j h0 ↦
    Option.some_ne_none j (f.injective (h0.trans (hf_none f).symm))
  have hismD : D.ismCount T = 6 := by
    rw [ismCount_def]
    let e : D.Copy T ≃ Equiv.Perm (Fin 3) :=
      { toFun := fun f ↦
          let g : Fin 3 → Fin 3 := fun j ↦ (f (some j)).pred (hf_some f j)
          have hg : Function.Injective g := fun i j hij ↦ by
            have hs := congrArg Fin.succ hij
            simp only [g, Fin.succ_pred] at hs
            exact Option.some_injective _ (f.injective hs)
          Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, rfl⟩)
        invFun := fun p ↦
          { toHom :=
              ⟨Option.elim' 0 (fun j ↦ (p j).succ), fun {x y} hxy ↦ by
                rcases x with _ | i <;> rcases y with _ | j
                · exact False.elim hxy
                · rw [ofLinearOrder_adj]; exact Fin.succ_pos (p j)
                · exact absurd ((orientedStar_adj_some_none 3 3 i).mp hxy) (not_le_of_gt i.isLt)
                · exact False.elim hxy⟩
            injective' := fun x y hxy ↦ by
              rcases x with _ | i <;> rcases y with _ | j
              · rfl
              · exact absurd hxy.symm (Fin.succ_ne_zero _)
              · exact absurd hxy (Fin.succ_ne_zero _)
              · exact congrArg Option.some (p.injective (Fin.succ_injective _ hxy)) }
        left_inv := fun f ↦ Copy.ext fun
          | none => (hf_none f).symm
          | some j => Fin.succ_pred (f (some j)) (hf_some f j)
        right_inv := fun p ↦ by
          ext j; simp
          rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hsubD : D.subdigraphCount T = 1 := by
    have hmul := subdigraphCount_mul_autCount_eq_ismCount D T
    rw [hautD, hismD] at hmul
    omega
  have hautD' : (D.insertArc u v).autCount = 1 := by
    rw [autCount_def, Nat.card_eq_one_iff_exists]
    refine ⟨RelIso.refl _, fun φ ↦ ?_⟩
    have hnone' : φ none = none := by
      rcases hx : φ none with _ | j
      · rfl
      · obtain ⟨w, hw⟩ := φ.surjective none
        have hadj : (D.insertArc u v).Adj w none := by
          rw [← φ.map_rel_iff, hw, hx, insertArc_adj]
          exact .inl ((orientedStar_adj_none_some 3 3 j).mpr j.isLt)
        rw [insertArc_adj] at hadj
        rcases hadj with hd | ⟨_, h1⟩
        · rcases w with _ | i
          · exact False.elim (orientedStar_adj_none_none 3 3 hd)
          · rw [orientedStar_adj_some_none] at hd; exact absurd hd (not_le_of_gt i.isLt)
        · exact absurd h1 (by decide)
    have hadj : (D.insertArc u v).Adj (φ u) (φ v) :=
      φ.map_rel_iff.mpr (by rw [insertArc_adj]; exact .inr ⟨rfl, rfl⟩)
    rw [insertArc_adj] at hadj
    rcases hadj with hd | ⟨h0, h1⟩
    · exfalso
      rcases hx : φ u with _ | i
      · exact Option.some_ne_none 0 (φ.injective (hx.trans hnone'.symm))
      · rw [hx] at hd
        rcases hy : φ v with _ | j
        · rw [hy, orientedStar_adj_some_none] at hd; exact absurd hd (not_le_of_gt i.isLt)
        · rw [hy] at hd; exact orientedStar_adj_some_some 3 3 i j hd
    · refine RelIso.ext fun x ↦ ?_
      rcases x with _ | k
      · exact hnone'
      · fin_cases k
        · exact h0
        · exact h1
        · have hne_n : φ (some 2) ≠ none :=
            ne_of_ne_of_eq (φ.injective.ne (Option.some_ne_none 2)) hnone'
          have hne_0 : φ (some 2) ≠ u :=
            ne_of_ne_of_eq (φ.injective.ne (by decide)) h0
          have hne_1 : φ (some 2) ≠ v :=
            ne_of_ne_of_eq (φ.injective.ne (by decide)) h1
          rcases h2 : φ (some 2) with _ | m
          · exact absurd h2 hne_n
          · fin_cases m
            · exact absurd h2 hne_0
            · exact absurd h2 hne_1
            · exact h2
  have hismD' : (D.insertArc u v).ismCount T = 3 := by
    have htwo := hvt.two_mul_ismCount_insertArc hne hT
    rw [hismD] at htwo
    omega
  have hsubD' : (D.insertArc u v).subdigraphCount T = 3 := by
    have hmul := subdigraphCount_mul_autCount_eq_ismCount (D.insertArc u v) T
    rw [hautD', hismD'] at hmul
    omega
  exact ⟨hD_or, hD_tree, hD_max, hne, hnuv, hnvu, hvt, hT, hsubD, hsubD', by omega⟩

/-- Labeled-copy identity under distinct vertex-transitive arc addition: when `u ≠ v` are a
vertex-transitive pair in a finite digraph `D`, every finite tournament `T` satisfies
`2 * (D.insertArc u v).ismCount T = D.ismCount T`. -/
theorem two_mul_ismCount_insertArc [Finite U] [Finite W] {D : Digraph U} {u v : U}
    (hne : u ≠ v) (hvt : D.IsVertexTransitivePair u v) {T : Digraph W} (hT : T.IsTournament) :
    2 * (D.insertArc u v).ismCount T = D.ismCount T :=
  hvt.two_mul_ismCount_insertArc hne hT

/-- Unlabeled subdigraph count and automorphism identity under distinct vertex-transitive arc
addition: when `u ≠ v` are a vertex-transitive pair in a finite digraph `D`, every finite
tournament `T` satisfies `2 * f_T(D + (u, v)) * aut(D + (u, v)) = f_T(D) * aut(D)`, i.e.,
`2 * (D.insertArc u v).subdigraphCount T * (D.insertArc u v).autCount =`
`D.subdigraphCount T * D.autCount`. -/
theorem two_mul_subdigraphCount_mul_autCount_insertArc [Finite U] [Finite W] {D : Digraph U}
    {u v : U} (hne : u ≠ v) (hvt : D.IsVertexTransitivePair u v) {T : Digraph W}
    (hT : T.IsTournament) :
    2 * (D.insertArc u v).subdigraphCount T * (D.insertArc u v).autCount =
      D.subdigraphCount T * D.autCount := by
  rw [mul_assoc, subdigraphCount_mul_autCount_eq_ismCount,
    hvt.two_mul_ismCount_insertArc hne hT, ← subdigraphCount_mul_autCount_eq_ismCount]

/-- Adding an arc `(u, v)` between distinct vertex-transitive vertices of a converse-invariant
digraph produces a converse-invariant digraph. -/
theorem isConverseInvariant_insertArc_of_ne {D : Digraph U} (hD : D.IsConverseInvariant)
    {u v : U} (hne : u ≠ v) (hvt : D.IsVertexTransitivePair u v) :
    (D.insertArc u v).IsConverseInvariant :=
  hD.insertArc hne hvt

end Errata

/-! ### Section 6: Converse-Invariant Non-Self-Converse Digraphs of Maximum Degree `k ≥ 3` -/

section ArbitraryMaxDegree

private lemma exists_bridgeMirror_iter (m : ℕ) :
    ∃ (U : Type) (_ : Fintype U) (D : Digraph U) (sink : U),
      D.IsConverseInvariant ∧ D.outDegree sink = 0 ∧ D.inDegree sink = m + 3 ∧
      (∀ v : U, D.outDegree v ≤ 1) ∧ (∀ v : U, D.totalDegree v ≤ m + 3) := by
  induction m with
  | zero =>
    refine ⟨Option (Fin 2) ⊕ Option (Fin 2), inferInstance, figTwoDigraph, .inr none,
      isConverseInvariant_figTwoDigraph, ?_, ?_, ?_, ?_⟩
    · rw [figTwoDigraph_def, outDegree_bridgeMirror_inr, outDegree_orientedStar_none]
      simp
    · rw [figTwoDigraph_def, inDegree_bridgeMirror_inr, inDegree_orientedStar_none]
      simp
    · intro v
      rw [figTwoDigraph_def]
      rcases v with (_ | j) | (_ | j) <;> simp
    · intro v
      exact (totalDegree_le_maxTotalDegree figTwoDigraph v).trans
        maxTotalDegree_figTwoDigraph.le
  | succ m ih =>
    classical
    obtain ⟨U, hFin, D, sink, hci, hout_sink, hin_sink, hout_le, htot_le⟩ := ih
    refine ⟨U ⊕ U, inferInstance, bridgeMirror D sink, .inr sink,
      isConverseInvariant_bridgeMirror hci sink, ?_, ?_, ?_, ?_⟩
    · simp [hout_sink]
    · simp [hin_sink]
    · rintro (v | v)
      · rw [outDegree_bridgeMirror_inl]
        by_cases hv : v = sink
        · subst hv; simp [hout_sink]
        · simp [hv, hout_le v]
      · rw [outDegree_bridgeMirror_inr]
        exact hout_le v
    · rintro (v | v)
      · rw [totalDegree_bridgeMirror_inl]
        have := htot_le v
        split_ifs <;> omega
      · rw [totalDegree_bridgeMirror_inr]
        have := htot_le v
        split_ifs <;> omega

/-- For every `k ≥ 3`, there exists a finite converse-invariant oriented digraph `D` of maximum
total degree `k` that is not self-converse (`IsEmpty D.AntiAut`), and hence satisfies
`f_T(D) = f_T(-D)` for every finite tournament `T`. -/
theorem exists_isConverseInvariant_maxTotalDegree_eq_and_isEmpty_antiAut (k : ℕ) (hk : 3 ≤ k) :
    ∃ (U : Type) (_ : Fintype U) (D : Digraph U),
      D.IsConverseInvariant ∧ maxTotalDegree D = k ∧ IsEmpty D.AntiAut ∧
        ∀ (W : Type) [Fintype W] (T : Digraph W),
          T.IsTournament → D.subdigraphCount T = D.reverse.subdigraphCount T := by
  obtain ⟨U, hFin, D, sink, hci, hout_sink, hin_sink, hout_le, htot_le⟩ :=
    exists_bridgeMirror_iter (k - 3)
  have hmax : maxTotalDegree D = k := by
    refine le_antisymm ?_ ?_
    · rw [maxTotalDegree_le_iff]
      intro v
      exact (htot_le v).trans (by omega)
    · have hsink : D.totalDegree sink = k := by
        rw [totalDegree_def, hout_sink, hin_sink]
        omega
      exact hsink ▸ totalDegree_le_maxTotalDegree D sink
  have hanti : IsEmpty D.AntiAut := by
    refine ⟨fun α ↦ ?_⟩
    have hout_eq : D.outDegree (α sink) = D.inDegree sink := α.outDegree_eq_inDegree sink
    have := hout_le (α sink)
    omega
  exact ⟨U, hFin, D, hci, hmax, hanti, fun W _ T hT ↦ hci.subdigraphCount_eq hT⟩

end ArbitraryMaxDegree

end Papers.arxiv_2407_17051
