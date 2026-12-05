module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Gamarnik, Devin Smedira, "Integrating
   High-Dimensional Functions Deterministically", arXiv:2402.08232 (v1),
   https://arxiv.org/abs/2402.08232v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Hypergraph.Basic
public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.Hypergraph.Component

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Hypergraph Potential Model and Recursive Marginal Decomposition

This module formalizes the hypergraph potential framework and the recursive marginal probability
identities of Gamarnik and Smedira (`arXiv:2402.08232v1`, Sections 2 and 3).

## Main declarations

- `unitBox`, `restrictToEdge`, `gridPoint`: Euclidean unit cube `[0, 1]^e` on a finite hyperedge
  `e`, restriction of real vertex assignments to `EuclideanSpace ℝ e`, and normalized discrete
  grid points in `{0, 1/N, ..., (N-1)/N}^V`.
- `edgeFinset`, `incEdgesFinset`, `hypergraphPotential`, `PotentialBounds`: finite hyperedge
  families on finite vertex types, separable hypergraph potential functions `∏_{e ∈ E} Φ_e(y_e)`,
  and multiplicative potential bounds parametrized by `(c, δ, Δ, η)`.
- `SatisfiesConstraints`, `gridDomain`, `partitionFun`, `marginalProb`, `prefixConstraints`,
  `partitionFun_eq_zero_eval_mul_prod_inv`: constrained discrete domains, restricted partition
  functions, single-vertex marginal distributions, and the telescoping product expansion.
- `degree_induce_diff_singleton_le`, `ncard_neighborSet_induce_diff_singleton_lt_of_mem`,
  `PrefixIdx`, `IsMarginalVec`, `sum_prod_prefix_eq_one`, `nbrAssign`, `localNumerator`,
  `localDenominator`, `recursionMap`, `extendPrefix`, `marginalProb_eq_recursionMap`:
  vertex-deletion degree/neighborhood bounds, marginal prefix vectors, the recursion map `g_m`,
  and the exact recursive identity relating marginals on `H` to marginals on `H \ {v}`.

## Source correspondence

- Section 2 (`sections/definitions.tex`): `hypergraphPotential`, `partitionFun`,
  `PotentialBounds`, `marginalProb`, `partitionFun_eq_zero_eval_mul_prod_inv`.
- Section 3 (`sections/preliminaries.tex`): `IsMarginalVec`, `sum_prod_prefix_eq_one`,
  `localNumerator`, `localDenominator`, `recursionMap`, `marginalProb_eq_recursionMap`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset
open Hypergraph

namespace Papers.arxiv_2402_08232

section EuclideanBoxAndGrid

variable {V : Type*}

/-- The unit hypercube `[0, 1]^e` inside `EuclideanSpace ℝ e` for a finite hyperedge `e`. -/
def unitBox (e : Finset V) : Set (EuclideanSpace ℝ e) :=
  { z | ∀ u : e, z u ∈ Set.Icc (0 : ℝ) 1 }

/-- Definitional unfolding of `unitBox`. -/
lemma unitBox_def (e : Finset V) :
    unitBox e = { z : EuclideanSpace ℝ e | ∀ u : e, z u ∈ Set.Icc (0 : ℝ) 1 } := rfl

/-- Membership characterization for `unitBox e`. -/
@[simp, grind =]
theorem mem_unitBox_iff {e : Finset V} {z : EuclideanSpace ℝ e} :
    z ∈ unitBox e ↔ ∀ u : e, z u ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- The unit hypercube `unitBox e` is convex. -/
theorem convex_unitBox (e : Finset V) : Convex ℝ (unitBox e) :=
  fun _ hx _ hy _ _ ha hb hab u => (convex_Icc (0 : ℝ) 1) (hx u) (hy u) ha hb hab

/-- Restriction of a vertex assignment `y : V → ℝ` to `EuclideanSpace ℝ e`. -/
def restrictToEdge (e : Finset V) (y : V → ℝ) : EuclideanSpace ℝ e :=
  WithLp.toLp 2 (fun u : e => y u.1)

/-- Definitional unfolding of `restrictToEdge`. -/
lemma restrictToEdge_def (e : Finset V) (y : V → ℝ) :
    restrictToEdge e y = WithLp.toLp 2 (fun u : e => y u.1) := rfl

/-- Coordinate evaluation of `restrictToEdge e y`. -/
@[simp]
theorem restrictToEdge_apply (e : Finset V) (y : V → ℝ) (u : e) :
    restrictToEdge e y u = y u.1 := rfl

/-- Subtraction commutes with `restrictToEdge`. -/
theorem restrictToEdge_sub (e : Finset V) (y' y : V → ℝ) :
    restrictToEdge e y' - restrictToEdge e y = restrictToEdge e (y' - y) := by
  ext u; simp

/-- If `y` takes values in `[0, 1]` on `e`, then `restrictToEdge e y` lies in `unitBox e`. -/
theorem restrictToEdge_mem_unitBox (e : Finset V) (y : V → ℝ)
    (hy : ∀ u ∈ e, y u ∈ Set.Icc (0 : ℝ) 1) : restrictToEdge e y ∈ unitBox e :=
  fun u => hy u.1 u.2

/-- Euclidean distance bound between two edge restrictions in terms of their coordinatewise
supremum difference on `e`. -/
theorem norm_restrictToEdge_sub_le (e : Finset V) (y' y : V → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hy : ∀ u ∈ e, |y' u - y u| ≤ r) :
    ‖restrictToEdge e y' - restrictToEdge e y‖ ≤ Real.sqrt e.card * r := by
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ u : e, ‖(restrictToEdge e y' - restrictToEdge e y) u‖ ^ 2 ≤
      (e.card : ℝ) * r ^ 2 := by
    calc ∑ u : e, ‖(restrictToEdge e y' - restrictToEdge e y) u‖ ^ 2
        = ∑ u : e, |y' u.1 - y u.1| ^ 2 :=
          Finset.sum_congr rfl fun u _ => by simp [Real.norm_eq_abs]
      _ ≤ ∑ _u : e, r ^ 2 :=
          Finset.sum_le_sum fun u _ => pow_le_pow_left₀ (abs_nonneg _) (hy u.1 u.2) 2
      _ = (e.card : ℝ) * r ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  calc √(∑ u : e, ‖(restrictToEdge e y' - restrictToEdge e y) u‖ ^ 2)
      ≤ √((e.card : ℝ) * r ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt e.card * r := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hr]

/-- Scaled discrete grid point `v ↦ (y v : ℝ) / N` associated to `y : V → Fin N`. -/
noncomputable def gridPoint (N : ℕ) (y : V → Fin N) : V → ℝ :=
  fun v => (y v : ℝ) / N

/-- Definitional unfolding of `gridPoint`. -/
lemma gridPoint_def (N : ℕ) (y : V → Fin N) : gridPoint N y = fun v => (y v : ℝ) / N := rfl

/-- Pointwise evaluation of `gridPoint`. -/
@[simp]
theorem gridPoint_apply (N : ℕ) (y : V → Fin N) (v : V) : gridPoint N y v = (y v : ℝ) / N := rfl

/-- The all-zero discrete configuration maps to the zero real vector under `gridPoint`. -/
@[simp]
theorem gridPoint_zero (N : ℕ) [NeZero N] : gridPoint N (fun _ : V => (0 : Fin N)) = 0 := by
  ext v; simp

/-- For `0 < N`, every coordinate of `gridPoint N y` lies in `[0, 1]`. -/
theorem gridPoint_mem_Icc (N : ℕ) (y : V → Fin N) (v : V) (hN : 0 < N) :
    gridPoint N y v ∈ Set.Icc (0 : ℝ) 1 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact ⟨div_nonneg (Nat.cast_nonneg _) hN'.le,
    div_le_one_of_le₀ (Nat.cast_le.mpr (y v).2.le) hN'.le⟩

/-- For `0 < N`, the edge restriction of `gridPoint N y` lies in `unitBox e`. -/
theorem restrictToEdge_gridPoint_mem_unitBox (e : Finset V) (N : ℕ) (y : V → Fin N) (hN : 0 < N) :
    restrictToEdge e (gridPoint N y) ∈ unitBox e :=
  restrictToEdge_mem_unitBox e (gridPoint N y) fun u _ => gridPoint_mem_Icc N y u hN

end EuclideanBoxAndGrid

section HypergraphPotential

/-- The finite set of hyperedges of `H` when `V` is finite. -/
noncomputable def edgeFinset {V : Type*} [Fintype V]
    (H : Hypergraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (fun e : Finset V => (e : Set V) ∈ E(H))

/-- Membership characterization for `edgeFinset H`. -/
@[simp, grind =]
theorem mem_edgeFinset_iff {V : Type*} [Fintype V]
    {H : Hypergraph V} {e : Finset V} : e ∈ edgeFinset H ↔ (e : Set V) ∈ E(H) := by
  classical
  simp [edgeFinset]

/-- The cardinality of `edgeFinset H` equals `E(H).ncard`. -/
theorem card_edgeFinset_eq_ncard {V : Type*} [Fintype V] (H : Hypergraph V) :
    (edgeFinset H).card = E(H).ncard := by
  have himg : (fun e : Finset V => (e : Set V)) '' (edgeFinset H : Set (Finset V)) = E(H) := by
    ext s
    simp only [Set.mem_image, Finset.mem_coe, mem_edgeFinset_iff]
    exact ⟨fun ⟨_, he, hEq⟩ => hEq ▸ he,
      fun hs => ⟨(Set.toFinite s).toFinset, by simpa using hs, Set.Finite.coe_toFinset _⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]

/-- The finite set of hyperedges of `H` incident to `v`. -/
noncomputable def incEdgesFinset {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (v : V) : Finset (Finset V) :=
  (edgeFinset H).filter (fun e => v ∈ e)

/-- Membership characterization for `incEdgesFinset H v`. -/
@[simp, grind =]
theorem mem_incEdgesFinset_iff {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {v : V} {e : Finset V} :
    e ∈ incEdgesFinset H v ↔ (e : Set V) ∈ E(H) ∧ v ∈ e := by
  simp [incEdgesFinset]

/-- The cardinality of `incEdgesFinset H v` equals `H.degree v`. -/
theorem card_incEdgesFinset_eq_degree {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (v : V) : (incEdgesFinset H v).card = H.degree v := by
  have himg : (fun e : Finset V => (e : Set V)) ''
      (incEdgesFinset H v : Set (Finset V)) = H.incEdges v := by
    ext s
    simp only [Set.mem_image, Finset.mem_coe, mem_incEdgesFinset_iff, Hypergraph.mem_incEdges_iff]
    exact ⟨fun ⟨_, he, hEq⟩ => hEq ▸ he,
      fun ⟨hs, hv⟩ => ⟨(Set.toFinite s).toFinset, by simpa using ⟨hs, hv⟩,
        Set.Finite.coe_toFinset _⟩⟩
  rw [Hypergraph.degree_def, ← himg, Set.ncard_image_of_injective _ Finset.coe_injective,
    Set.ncard_coe_finset]

/-- Hyperedges of `H.induce (V(H) \ {v})` are precisely hyperedges of `H` not containing `v`. -/
theorem edgeFinset_induce_diff_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (v : V) :
    edgeFinset (H.induce (V(H) \ {v})) = (edgeFinset H).filter (fun e => v ∉ e) := by
  ext e
  simp only [mem_edgeFinset_iff, Hypergraph.mem_induce_edgeSet_iff, Finset.mem_filter,
    Set.subset_sdiff, Set.disjoint_singleton_right, Finset.mem_coe]
  exact ⟨fun ⟨he, _, hv⟩ => ⟨he, hv⟩,
    fun ⟨he, hv⟩ => ⟨he, H.subset_vertexSet_of_mem_edgeSet he, hv⟩⟩

/-- Separable hypergraph potential `f(y) = ∏_{e ∈ E(H)} Φ_e(y_e)`. -/
noncomputable def hypergraphPotential {V : Type*} [Fintype V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ) (y : V → ℝ) : ℝ :=
  ∏ e ∈ edgeFinset H, Φ e (restrictToEdge e y)

/-- Definitional unfolding of `hypergraphPotential`. -/
lemma hypergraphPotential_def {V : Type*} [Fintype V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ) (y : V → ℝ) :
    hypergraphPotential H Φ y = ∏ e ∈ edgeFinset H, Φ e (restrictToEdge e y) := rfl

/-- Nonnegativity of `hypergraphPotential` when edge potentials are nonnegative on `[0, 1]^e`. -/
theorem hypergraphPotential_nonneg {V : Type*} [Fintype V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ}
    (hΦ : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, 0 ≤ Φ e z)
    {y : V → ℝ} (hy : ∀ v, y v ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ hypergraphPotential H Φ y :=
  Finset.prod_nonneg fun e he => hΦ e he _ (restrictToEdge_mem_unitBox e y fun u _ => hy u)

/-- Positivity of `hypergraphPotential` when edge potentials are positive on `[0, 1]^e`. -/
theorem hypergraphPotential_pos {V : Type*} [Fintype V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ}
    (hΦ : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, 0 < Φ e z)
    {y : V → ℝ} (hy : ∀ v, y v ∈ Set.Icc (0 : ℝ) 1) : 0 < hypergraphPotential H Φ y :=
  Finset.prod_pos fun e he => hΦ e he _ (restrictToEdge_mem_unitBox e y fun u _ => hy u)

/-- Factorization of `hypergraphPotential` into incident hyperedges at `v` and hyperedges of
`H.induce (V(H) \ {v})`. -/
theorem hypergraphPotential_eq_prod_incEdges_mul_induce {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ) (v : V) (y : V → ℝ) :
    hypergraphPotential H Φ y =
      (∏ e ∈ incEdgesFinset H v, Φ e (restrictToEdge e y)) *
        ∏ e ∈ edgeFinset (H.induce (V(H) \ {v})), Φ e (restrictToEdge e y) := by
  rw [hypergraphPotential_def, incEdgesFinset, edgeFinset_induce_diff_singleton]
  exact (Finset.prod_filter_mul_prod_filter_not (edgeFinset H) (fun e => v ∈ e)
    (fun e => Φ e (restrictToEdge e y))).symm

/-- Multiplicative upper and lower bounds on hypergraph edge potentials with parameters
`(c, δ, Δ, η)`. -/
def PotentialBounds {V : Type*} (H : Hypergraph V)
    (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ) (c : Finset V → ℝ)
    (δ : ℝ) (Δ η : ℕ) : Prop :=
  (∀ e : Finset V, (e : Set V) ∈ E(H) → 0 < c e) ∧
  0 < δ ∧ δ < 1 ∧
  (∀ v ∈ V(H), H.degree v ≤ Δ) ∧
  (∀ v ∈ V(H), (H.neighborSet v).ncard ≤ η) ∧
  ∀ e : Finset V, (e : Set V) ∈ E(H) → ∀ z ∈ unitBox e,
    c e ≤ Φ e z ∧
    Φ e z ≤ (1 - δ) ^ (1 / (2 * (Δ : ℝ))) * c e *
      (1 + Real.log (1 + 1 / (η : ℝ)) / (2 * (Δ : ℝ)))

/-- Definitional unfolding of `PotentialBounds`. -/
lemma potentialBounds_def {V : Type*} (H : Hypergraph V)
    (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ) (c : Finset V → ℝ)
    (δ : ℝ) (Δ η : ℕ) :
    PotentialBounds H Φ c δ Δ η ↔
      (∀ e : Finset V, (e : Set V) ∈ E(H) → 0 < c e) ∧
      0 < δ ∧ δ < 1 ∧
      (∀ v ∈ V(H), H.degree v ≤ Δ) ∧
      (∀ v ∈ V(H), (H.neighborSet v).ncard ≤ η) ∧
      ∀ e : Finset V, (e : Set V) ∈ E(H) → ∀ z ∈ unitBox e,
        c e ≤ Φ e z ∧
        Φ e z ≤ (1 - δ) ^ (1 / (2 * (Δ : ℝ))) * c e *
          (1 + Real.log (1 + 1 / (η : ℝ)) / (2 * (Δ : ℝ))) := Iff.rfl

/-- Characterization of `PotentialBounds`. -/
@[simp, grind =]
theorem potentialBounds_iff {V : Type*} {H : Hypergraph V}
    {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η : ℕ} :
    PotentialBounds H Φ c δ Δ η ↔
      (∀ e : Finset V, (e : Set V) ∈ E(H) → 0 < c e) ∧
      0 < δ ∧ δ < 1 ∧
      (∀ v ∈ V(H), H.degree v ≤ Δ) ∧
      (∀ v ∈ V(H), (H.neighborSet v).ncard ≤ η) ∧
      ∀ e : Finset V, (e : Set V) ∈ E(H) → ∀ z ∈ unitBox e,
        c e ≤ Φ e z ∧
        Φ e z ≤ (1 - δ) ^ (1 / (2 * (Δ : ℝ))) * c e *
          (1 + Real.log (1 + 1 / (η : ℝ)) / (2 * (Δ : ℝ))) := Iff.rfl

/-- `PotentialBounds` is inherited by any vertex-induced subhypergraph `H.induce X`. -/
theorem PotentialBounds.induce {V : Type*} {H : Hypergraph V} (hV : V(H).Finite)
    {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η : ℕ} (h : PotentialBounds H Φ c δ Δ η) (X : Set V) :
    PotentialBounds (H.induce X) Φ c δ Δ η := by
  obtain ⟨hc, hδ0, hδ1, hΔ, hη, hΦ⟩ := h
  refine ⟨fun e he => hc e he.1, hδ0, hδ1, ?_, ?_, fun e he => hΦ e he.1⟩
  · intro v hv
    have hsub : (H.induce X).incEdges v ⊆ H.incEdges v := fun _ he => ⟨he.1.1, he.2⟩
    exact (Set.ncard_le_ncard hsub (H.finite_incEdges hV v)).trans (hΔ v hv.1)
  · intro v hv
    have hsub : (H.induce X).neighborSet v ⊆ H.neighborSet v :=
      fun _ ⟨hne, e, he, hve, hwe⟩ => ⟨hne, e, he.1, hve, hwe⟩
    exact (Set.ncard_le_ncard hsub (hV.subset (H.neighborSet_subset_vertexSet v))).trans
      (hη v hv.1)

/-- If `PotentialBounds H Φ c δ Δ η` holds on a hypergraph with finite vertex set and at least one
nonempty hyperedge, then `1 ≤ Δ` and `1 ≤ η`. -/
theorem PotentialBounds.one_le_eta_of_nonempty_edge {V : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ}
    {δ : ℝ} {Δ η : ℕ} (h : PotentialBounds H Φ c δ Δ η) (hne : ∃ e ∈ E(H), e.Nonempty) :
    1 ≤ Δ ∧ 1 ≤ η := by
  obtain ⟨hc, hδ0, hδ1, hΔb, _, hΦ⟩ := h
  obtain ⟨e, heE, v, hv⟩ := hne
  have hvV : v ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet heE hv
  have hdegPos : 0 < H.degree v := (Set.ncard_pos (H.finite_incEdges hV v)).mpr ⟨e, heE, hv⟩
  have hΔ : 1 ≤ Δ := by have := hΔb v hvV; omega
  refine ⟨hΔ, ?_⟩
  by_contra hη
  have hη0 : η = 0 := by omega
  let eF : Finset V := (H.finite_of_mem_edgeSet hV heE).toFinset
  have heFE : (eF : Set V) ∈ E(H) := by simpa [eF] using heE
  let z : EuclideanSpace ℝ eF := restrictToEdge eF (fun _ => 0)
  have hz : z ∈ unitBox eF := restrictToEdge_mem_unitBox eF _ fun _ _ => ⟨le_rfl, zero_le_one⟩
  have hlo : c eF ≤ Φ eF z := (hΦ eF heFE z hz).1
  have hhi := (hΦ eF heFE z hz).2
  rw [hη0] at hhi
  simp only [Nat.cast_zero, div_zero, add_zero, Real.log_one, zero_div, mul_one] at hhi
  have hrpow : (1 - δ) ^ (1 / (2 * (Δ : ℝ))) < 1 :=
    Real.rpow_lt_one (sub_nonneg.mpr hδ1.le) (sub_lt_self 1 hδ0) (by positivity)
  linarith [(mul_lt_iff_lt_one_left (hc eF heFE)).mpr hrpow]

end HypergraphPotential

section PartitionAndMarginals

/-- A discrete configuration `y : V → Fin N` satisfies partial constraints `β : V → Option (Fin N)`
if `y v = m` whenever `β v = some m`. -/
def SatisfiesConstraints {V : Type*} {N : ℕ} (y : V → Fin N) (β : V → Option (Fin N)) : Prop :=
  ∀ v m, β v = some m → y v = m

/-- Definitional unfolding of `SatisfiesConstraints`. -/
lemma satisfiesConstraints_def {V : Type*} {N : ℕ} (y : V → Fin N) (β : V → Option (Fin N)) :
    SatisfiesConstraints y β ↔ ∀ v m, β v = some m → y v = m := Iff.rfl

/-- Characterization of `SatisfiesConstraints`. -/
@[simp, grind =]
theorem satisfiesConstraints_iff {V : Type*} {N : ℕ} {y : V → Fin N} {β : V → Option (Fin N)} :
    SatisfiesConstraints y β ↔ ∀ v m, β v = some m → y v = m := Iff.rfl

/-- Every discrete configuration satisfies the empty constraint assignment `fun _ => none`. -/
theorem satisfiesConstraints_none {V : Type*} {N : ℕ} (y : V → Fin N) :
    SatisfiesConstraints y (fun _ => none) := by
  intro _ _ h; simp at h

/-- When `β v = none`, updating `β` at `v` with `some m` is equivalent to adjoining `y v = m`. -/
theorem satisfiesConstraints_update_of_eq_none {V : Type*} [DecidableEq V] {N : ℕ}
    {y : V → Fin N} {β : V → Option (Fin N)} {v : V} (hv : β v = none) (m : Fin N) :
    SatisfiesConstraints y (Function.update β v (some m)) ↔
      y v = m ∧ SatisfiesConstraints y β := by
  constructor
  · intro h
    refine ⟨h v m (Function.update_self v (some m) β), fun w m' hw => ?_⟩
    have hwv : w ≠ v := fun hEq => by rw [hEq, hv] at hw; simp at hw
    exact h w m' (by rwa [Function.update_of_ne hwv])
  · rintro ⟨hyv, hβ⟩ w m' hw
    rcases eq_or_ne w v with rfl | hwv
    · simp only [Function.update_self, Option.some.injEq] at hw; exact hyv.trans hw
    · rw [Function.update_of_ne hwv] at hw; exact hβ w m' hw

/-- The finite domain of discrete configurations `y : V → Fin N` supported on `V(H)` and
satisfying `β`. -/
noncomputable def gridDomain {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (N : ℕ) [NeZero N] (β : V → Option (Fin N)) : Finset (V → Fin N) := by
  classical
  exact Finset.univ.filter (fun y => (∀ v, v ∉ V(H) → y v = 0) ∧ SatisfiesConstraints y β)

/-- Membership characterization for `gridDomain H N β`. -/
@[simp, grind =]
theorem mem_gridDomain_iff {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {N : ℕ} [NeZero N] {β : V → Option (Fin N)} {y : V → Fin N} :
    y ∈ gridDomain H N β ↔ (∀ v, v ∉ V(H) → y v = 0) ∧ SatisfiesConstraints y β := by
  classical
  simp [gridDomain]

/-- Restricted discrete partition function `Z(H, β) = ∑_{y ∈ D_β} f(y / N)`. -/
noncomputable def partitionFun {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) [NeZero N] (β : V → Option (Fin N)) : ℝ :=
  ∑ y ∈ gridDomain H N β, hypergraphPotential H Φ (gridPoint N y)

/-- Definitional unfolding of `partitionFun`. -/
lemma partitionFun_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) [NeZero N] (β : V → Option (Fin N)) :
    partitionFun H Φ N β =
      ∑ y ∈ gridDomain H N β, hypergraphPotential H Φ (gridPoint N y) := rfl

/-- Nonnegativity of `partitionFun` when edge potentials are nonnegative on `[0, 1]^e`. -/
theorem partitionFun_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ}
    (hΦ : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, 0 ≤ Φ e z)
    (N : ℕ) [NeZero N] (β : V → Option (Fin N)) : 0 ≤ partitionFun H Φ N β :=
  Finset.sum_nonneg fun y _ =>
    hypergraphPotential_nonneg hΦ fun v => gridPoint_mem_Icc N y v (NeZero.pos N)

/-- Positivity of `partitionFun H Φ N β` when edge potentials are positive on `[0, 1]^e` and
every constrained vertex of `β` belongs to `V(H)`. -/
theorem partitionFun_pos {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ}
    (hΦ : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, 0 < Φ e z)
    (N : ℕ) [NeZero N] {β : V → Option (Fin N)} (hβ : ∀ u, (β u).isSome → u ∈ V(H)) :
    0 < partitionFun H Φ N β := by
  classical
  let y₀ : V → Fin N := fun v => if v ∈ V(H) then (β v).getD 0 else 0
  have hy₀ : y₀ ∈ gridDomain H N β := by
    rw [mem_gridDomain_iff]
    refine ⟨fun v hv => by simp [y₀, hv], fun v m hv => ?_⟩
    simp [y₀, hβ v (by simp [hv]), hv]
  exact Finset.sum_pos'
    (fun y _ => hypergraphPotential_nonneg (fun e he z hz => (hΦ e he z hz).le)
      fun v => gridPoint_mem_Icc N y v (NeZero.pos N))
    ⟨y₀, hy₀, hypergraphPotential_pos hΦ fun v => gridPoint_mem_Icc N y₀ v (NeZero.pos N)⟩

/-- Law of total partition function over an unconstrained vertex `v`. -/
theorem partitionFun_eq_sum_update {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) [NeZero N] {v : V} {β : V → Option (Fin N)} (hv : β v = none) :
    partitionFun H Φ N β =
      ∑ m : Fin N, partitionFun H Φ N (Function.update β v (some m)) := by
  classical
  simp only [partitionFun_def]
  have hpart : gridDomain H N β =
      Finset.univ.biUnion (fun m : Fin N => gridDomain H N (Function.update β v (some m))) := by
    ext y
    simp only [mem_gridDomain_iff, Finset.mem_biUnion, Finset.mem_univ, true_and]
    simp_rw [satisfiesConstraints_update_of_eq_none hv]
    exact ⟨fun ⟨h1, h2⟩ => ⟨y v, h1, rfl, h2⟩, fun ⟨_, h1, _, h2⟩ => ⟨h1, h2⟩⟩
  rw [hpart, Finset.sum_biUnion fun m₁ _ m₂ _ hmNe => Finset.disjoint_left.mpr fun y hy₁ hy₂ => ?_]
  rw [mem_gridDomain_iff, satisfiesConstraints_update_of_eq_none hv] at hy₁ hy₂
  exact hmNe (hy₁.2.1.symm.trans hy₂.2.1)

/-- Single-vertex marginal probability `x(H, v ← m, β) = Z(H, (β, v ← m)) / Z(H, β)`. -/
noncomputable def marginalProb {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) [NeZero N] (v : V) (m : Fin N) (β : V → Option (Fin N)) : ℝ :=
  partitionFun H Φ N (Function.update β v (some m)) / partitionFun H Φ N β

/-- Definitional unfolding of `marginalProb`. -/
lemma marginalProb_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) [NeZero N] (v : V) (m : Fin N) (β : V → Option (Fin N)) :
    marginalProb H Φ N v m β =
      partitionFun H Φ N (Function.update β v (some m)) / partitionFun H Φ N β := rfl

/-- Nonnegativity of `marginalProb` when edge potentials are nonnegative on `[0, 1]^e`. -/
theorem marginalProb_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ}
    (hΦ : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, 0 ≤ Φ e z)
    (N : ℕ) [NeZero N] (v : V) (m : Fin N) (β : V → Option (Fin N)) :
    0 ≤ marginalProb H Φ N v m β :=
  div_nonneg (partitionFun_nonneg hΦ N _) (partitionFun_nonneg hΦ N _)

/-- Upper bound `marginalProb ≤ 1` when `β v = none` and edge potentials are nonnegative. -/
theorem marginalProb_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ}
    (hΦ : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, 0 ≤ Φ e z)
    (N : ℕ) [NeZero N] {v : V} (m : Fin N) {β : V → Option (Fin N)} (hv : β v = none) :
    marginalProb H Φ N v m β ≤ 1 := by
  rw [marginalProb_def]
  refine div_le_one_of_le₀ ?_ (partitionFun_nonneg hΦ N _)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ =>
    hypergraphPotential_nonneg hΦ fun w => gridPoint_mem_Icc N y w (NeZero.pos N)
  intro y hy
  rw [mem_gridDomain_iff, satisfiesConstraints_update_of_eq_none hv] at hy
  exact mem_gridDomain_iff.mpr ⟨hy.1, hy.2.2⟩

/-- Marginal probabilities at an unconstrained vertex `v` sum to `1` whenever `Z(H, β) ≠ 0`. -/
theorem sum_marginalProb_eq_one_of_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ}
    (N : ℕ) [NeZero N] {v : V} {β : V → Option (Fin N)} (hv : β v = none)
    (hZ : partitionFun H Φ N β ≠ 0) : ∑ m : Fin N, marginalProb H Φ N v m β = 1 := by
  simp only [marginalProb_def]
  rw [← Finset.sum_div, ← partitionFun_eq_sum_update H Φ N hv, div_self hZ]

/-- Marginal probabilities at an unconstrained vertex `v` sum to `1` under positive potentials. -/
theorem sum_marginalProb_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ}
    (hΦ : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, 0 < Φ e z)
    (N : ℕ) [NeZero N] {v : V} {β : V → Option (Fin N)} (hv : β v = none)
    (hβ : ∀ u, (β u).isSome → u ∈ V(H)) :
    ∑ m : Fin N, marginalProb H Φ N v m β = 1 :=
  sum_marginalProb_eq_one_of_ne_zero N hv (partitionFun_pos hΦ N hβ).ne'

/-- Prefix zero-constraint assignment `β_k = (v_i ← 0, i < k)` along a vertex enumeration
`vOrd : Fin n ≃ V(H)`. -/
def prefixConstraints {V : Type*} [DecidableEq V] {H : Hypergraph V} {N n : ℕ}
    (vOrd : Fin n ≃ V(H)) (k : ℕ) (v : V) : Option (Fin N) :=
  if hN : 0 < N then
    if ∃ i : Fin n, i.1 < k ∧ (vOrd i).1 = v then some ⟨0, hN⟩ else none
  else
    none

/-- At `k = 0`, `prefixConstraints vOrd 0` imposes no constraints. -/
@[simp]
theorem prefixConstraints_zero {V : Type*} [DecidableEq V] {H : Hypergraph V} {N n : ℕ}
    (vOrd : Fin n ≃ V(H)) :
    (prefixConstraints vOrd 0 : V → Option (Fin N)) = fun _ => none := by
  ext v; simp [prefixConstraints]

/-- For `i < k`, `prefixConstraints vOrd k` fixes `(vOrd i).1` to `some 0`. -/
theorem prefixConstraints_apply_of_lt {V : Type*} [DecidableEq V] {H : Hypergraph V} {N n : ℕ}
    [NeZero N] (vOrd : Fin n ≃ V(H)) {k : ℕ} {i : Fin n} (hi : i.1 < k) :
    (prefixConstraints vOrd k (vOrd i).1 : Option (Fin N)) = some 0 := by
  have hex : ∃ j : Fin n, j.1 < k ∧ (vOrd j).1 = (vOrd i).1 := ⟨i, hi, rfl⟩
  simp [prefixConstraints, NeZero.pos N, hex]

/-- For `k ≤ i`, `prefixConstraints vOrd k` leaves `(vOrd i).1` unconstrained. -/
theorem prefixConstraints_apply_of_le {V : Type*} [DecidableEq V] {H : Hypergraph V} {N n : ℕ}
    (vOrd : Fin n ≃ V(H)) {k : ℕ} {i : Fin n} (hi : k ≤ i.1) :
    (prefixConstraints vOrd k (vOrd i).1 : Option (Fin N)) = none := by
  have hnot : ¬ ∃ j : Fin n, j.1 < k ∧ (vOrd j).1 = (vOrd i).1 := by
    rintro ⟨j, hj, hEq⟩
    have hji : j = i := vOrd.injective (Subtype.ext hEq)
    omega
  simp [prefixConstraints, hnot]

/-- Outside `V(H)`, `prefixConstraints vOrd k` is always `none`. -/
theorem prefixConstraints_apply_notMem {V : Type*} [DecidableEq V] {H : Hypergraph V} {N n : ℕ}
    (vOrd : Fin n ≃ V(H)) (k : ℕ) {v : V} (hv : v ∉ V(H)) :
    (prefixConstraints vOrd k v : Option (Fin N)) = none := by
  have hnot : ¬ ∃ j : Fin n, j.1 < k ∧ (vOrd j).1 = v := by
    rintro ⟨j, -, rfl⟩; exact hv (vOrd j).2
  simp [prefixConstraints, hnot]

/-- Advancing `prefixConstraints` from `i` to `i + 1` updates `(vOrd i).1` to `some 0`. -/
theorem prefixConstraints_succ {V : Type*} [DecidableEq V] {H : Hypergraph V} {N n : ℕ}
    [NeZero N] (vOrd : Fin n ≃ V(H)) (i : Fin n) :
    (prefixConstraints vOrd (i.1 + 1) : V → Option (Fin N)) =
      Function.update (prefixConstraints vOrd i.1) (vOrd i).1 (some 0) := by
  ext v
  rcases eq_or_ne v (vOrd i).1 with rfl | hne
  · rw [Function.update_self, prefixConstraints_apply_of_lt vOrd (Nat.lt_succ_self i.1)]
  · rw [Function.update_of_ne hne]
    have hex : (∃ j : Fin n, j.1 < i.1 + 1 ∧ (vOrd j).1 = v) ↔
        (∃ j : Fin n, j.1 < i.1 ∧ (vOrd j).1 = v) := by
      refine exists_congr fun j => and_congr_left fun hEq => ?_
      have hji : j ≠ i := fun h => hne (hEq.symm.trans (congrArg Subtype.val (congrArg vOrd h)))
      have hval : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
      omega
    simp only [prefixConstraints, NeZero.pos N, ↓reduceDIte, hex]

/-- After all `n` steps, the only configuration in `gridDomain H N (prefixConstraints vOrd n)`
is the all-zero assignment. -/
theorem gridDomain_prefixConstraints_all {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} (N : ℕ) [NeZero N] {n : ℕ} (vOrd : Fin n ≃ V(H)) :
    gridDomain H N (prefixConstraints vOrd n) = {fun _ => 0} := by
  ext y
  rw [Finset.mem_singleton, mem_gridDomain_iff]
  constructor
  · rintro ⟨hout, hcons⟩
    funext v
    by_cases hv : v ∈ V(H)
    · let i := vOrd.symm ⟨v, hv⟩
      have hvi : (vOrd i).1 = v := congrArg Subtype.val (vOrd.apply_symm_apply ⟨v, hv⟩)
      rw [← hvi]
      exact hcons _ 0 (prefixConstraints_apply_of_lt vOrd i.2)
    · exact hout v hv
  · rintro rfl
    refine ⟨fun _ _ => rfl, fun v m hv => ?_⟩
    by_cases hvH : v ∈ V(H)
    · let i := vOrd.symm ⟨v, hvH⟩
      have hvi : (vOrd i).1 = v := congrArg Subtype.val (vOrd.apply_symm_apply ⟨v, hvH⟩)
      rw [← hvi, prefixConstraints_apply_of_lt vOrd i.2, Option.some.injEq] at hv
      exact hv
    · rw [prefixConstraints_apply_notMem vOrd n hvH] at hv; simp at hv

/-- After all `n` steps, `partitionFun` evaluates `hypergraphPotential` at the zero vector. -/
theorem partitionFun_prefixConstraints_all {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) [NeZero N] {n : ℕ} (vOrd : Fin n ≃ V(H)) :
    partitionFun H Φ N (prefixConstraints vOrd n) =
      hypergraphPotential H Φ (gridPoint N (fun _ => 0)) := by
  rw [partitionFun_def, gridDomain_prefixConstraints_all N vOrd, Finset.sum_singleton]

private lemma prod_fin_div_inv (f : ℕ → ℝ) (n : ℕ) (hf : ∀ k ≤ n, f k ≠ 0) :
    (∏ i : Fin n, (f (i.1 + 1) / f i.1)⁻¹) = f 0 / f n := by
  induction n with
  | zero => simp [div_self (hf 0 le_rfl)]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih fun k hk => hf k (by omega)]
    have hn : f n ≠ 0 := hf n (Nat.le_succ n)
    have hn1 : f (n + 1) ≠ 0 := hf (n + 1) le_rfl
    field_simp

private lemma prod_fin_div (f : ℕ → ℝ) (n : ℕ) (hf : ∀ k < n, f k ≠ 0) :
    f 0 * ∏ i : Fin n, (f (i.1 + 1) / f i.1) = f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← mul_assoc, ih fun k hk => hf k (Nat.lt_succ_of_lt hk)]
    exact mul_div_cancel₀ _ (hf n (Nat.lt_succ_self n))

/-- Telescoping product formula expressing `Z(H)` via `f(0)` and inverse sequential marginals,
assuming nonvanishing prefix partition functions. -/
theorem partitionFun_eq_zero_eval_mul_prod_inv_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) [NeZero N] {n : ℕ} (vOrd : Fin n ≃ V(H))
    (hZ : ∀ k ≤ n, 0 < partitionFun H Φ N (prefixConstraints vOrd k)) :
    partitionFun H Φ N (fun _ => none) =
      hypergraphPotential H Φ (gridPoint N (fun _ => 0)) *
        ∏ i : Fin n, (marginalProb H Φ N (vOrd i).1 0 (prefixConstraints vOrd i.1))⁻¹ := by
  let Z : ℕ → ℝ := fun k => partitionFun H Φ N (prefixConstraints vOrd k)
  have hm : ∀ i : Fin n,
      marginalProb H Φ N (vOrd i).1 0 (prefixConstraints vOrd i.1) = Z (i.1 + 1) / Z i.1 :=
    fun i => by rw [marginalProb_def, ← prefixConstraints_succ vOrd i]
  simp_rw [hm]
  rw [prod_fin_div_inv Z n fun k hk => (hZ k hk).ne',
    ← partitionFun_prefixConstraints_all H Φ N vOrd, ← prefixConstraints_zero vOrd]
  change Z 0 = Z n * (Z 0 / Z n)
  rw [mul_div_cancel₀ _ (hZ n le_rfl).ne']

/-- Telescoping product formula expressing `Z(H)` via `f(0)` and inverse sequential marginals
under positive edge potentials. -/
theorem partitionFun_eq_zero_eval_mul_prod_inv {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (hΦ : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, 0 < Φ e z)
    (N : ℕ) [NeZero N] {n : ℕ} (vOrd : Fin n ≃ V(H)) :
    partitionFun H Φ N (fun _ => none) =
      hypergraphPotential H Φ (gridPoint N (fun _ => 0)) *
        ∏ i : Fin n, (marginalProb H Φ N (vOrd i).1 0 (prefixConstraints vOrd i.1))⁻¹ := by
  refine partitionFun_eq_zero_eval_mul_prod_inv_of_pos H Φ N vOrd fun k _ =>
    partitionFun_pos hΦ N fun u hu => ?_
  by_contra huV
  rw [prefixConstraints_apply_notMem vOrd k huV] at hu
  simp at hu

end PartitionAndMarginals

section VertexDeletionAndRecursion

/-- Deleting a vertex `v` does not increase the degree of any vertex `u`. -/
theorem degree_induce_diff_singleton_le {V : Type*} (H : Hypergraph V) (u v : V)
    (hV : V(H).Finite) :
    (H.induce (V(H) \ {v})).degree u ≤ H.degree u :=
  Set.ncard_le_ncard (fun _ he => ⟨he.1.1, he.2⟩) (H.finite_incEdges hV u)

/-- Deleting a vertex `v` does not increase the number of neighbors of any vertex `u`. -/
theorem ncard_neighborSet_induce_diff_singleton_le {V : Type*} (H : Hypergraph V) (u v : V)
    (hV : V(H).Finite) :
    ((H.induce (V(H) \ {v})).neighborSet u).ncard ≤ (H.neighborSet u).ncard :=
  Set.ncard_le_ncard (fun _ ⟨hne, e, he, hue, hwe⟩ => ⟨hne, e, he.1, hue, hwe⟩)
    (hV.subset (H.neighborSet_subset_vertexSet u))

/-- When `u` is a neighbor of `v`, deleting `v` strictly decreases the number of neighbors of
`u`. -/
theorem ncard_neighborSet_induce_diff_singleton_lt_of_mem {V : Type*} (H : Hypergraph V)
    {u v : V} (huv : u ∈ H.neighborSet v) (hV : V(H).Finite) :
    ((H.induce (V(H) \ {v})).neighborSet u).ncard < (H.neighborSet u).ncard := by
  have hsub : (H.induce (V(H) \ {v})).neighborSet u ⊆ (H.neighborSet u) \ {v} := by
    rintro w ⟨hne, e, he, hue, hwe⟩
    have hwV := (H.induce (V(H) \ {v})).mem_vertexSet_of_mem_edgeSet he hwe
    exact ⟨⟨hne, e, he.1, hue, hwe⟩, hwV.2.2⟩
  have hv_mem : v ∈ H.neighborSet u := ⟨huv.1.symm, (H.adj_comm v u).mp huv.2⟩
  have hfin : (H.neighborSet u).Finite := hV.subset (H.neighborSet_subset_vertexSet u)
  have hle := Set.ncard_le_ncard hsub hfin.sdiff
  rw [Set.ncard_sdiff_singleton_of_mem hv_mem] at hle
  have hpos : 0 < (H.neighborSet u).ncard := (Set.ncard_pos hfin).mpr ⟨v, hv_mem⟩
  omega

/-- Index type for prefix marginal vectors `(x(\bar y_j))_{1 ≤ j ≤ η', \bar y_j ∈ [0, N-1]^j}`. -/
abbrev PrefixIdx (η' N : ℕ) : Type :=
  Σ j : Fin η', (Fin (j.1 + 1) → Fin N)

/-- Predicate stating that `x : PrefixIdx η' N → ℝ` is a valid tree of conditional marginal
distributions: nonnegative everywhere and summing to `1` over each next-coordinate extension. -/
def IsMarginalVec {η' N : ℕ} (x : PrefixIdx η' N → ℝ) : Prop :=
  (∀ p, 0 ≤ x p) ∧
    ∀ (j : Fin η') (pref : Fin j.1 → Fin N), ∑ y : Fin N, x ⟨j, Fin.snoc pref y⟩ = 1

/-- Definitional unfolding of `IsMarginalVec`. -/
lemma isMarginalVec_def {η' N : ℕ} (x : PrefixIdx η' N → ℝ) :
    IsMarginalVec x ↔
      (∀ p, 0 ≤ x p) ∧
        ∀ (j : Fin η') (pref : Fin j.1 → Fin N), ∑ y : Fin N, x ⟨j, Fin.snoc pref y⟩ = 1 :=
  Iff.rfl

/-- Characterization of `IsMarginalVec`. -/
@[simp, grind =]
theorem isMarginalVec_iff {η' N : ℕ} {x : PrefixIdx η' N → ℝ} :
    IsMarginalVec x ↔
      (∀ p, 0 ≤ x p) ∧
        ∀ (j : Fin η') (pref : Fin j.1 → Fin N), ∑ y : Fin N, x ⟨j, Fin.snoc pref y⟩ = 1 :=
  Iff.rfl

/-- The set of valid marginal vectors `IsMarginalVec` is convex. -/
theorem convex_isMarginalVec (η' N : ℕ) :
    Convex ℝ {x : PrefixIdx η' N → ℝ | IsMarginalVec x} := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun p => add_nonneg (mul_nonneg ha (hx.1 p)) (mul_nonneg hb (hy.1 p)), fun j pref => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hx.2 j pref, hy.2 j pref, mul_one, mul_one, hab]

/-- Chain-rule probability identity: for any `k ≤ η'`, the sum over length-`k` tuples of the
product of prefix conditionals equals `1`. -/
theorem sum_prod_prefix_eq_one {η' N : ℕ} {x : PrefixIdx η' N → ℝ} (hx : IsMarginalVec x)
    {k : ℕ} (hk : k ≤ η') :
    ∑ tuple : Fin k → Fin N,
      ∏ j : Fin k, x ⟨⟨j.1, by omega⟩, fun i : Fin (j.1 + 1) => tuple ⟨i.1, by omega⟩⟩ = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let eTuple : (Fin k → Fin N) × Fin N ≃ (Fin (k + 1) → Fin N) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun t => (fun i => t i.castSucc, t (Fin.last k))
        left_inv := fun p => Prod.ext
          (funext fun i => @Fin.snoc_castSucc k (fun _ => Fin N) p.2 p.1 i)
          (@Fin.snoc_last k (fun _ => Fin N) p.2 p.1)
        right_inv := fun t => Fin.snoc_init_self t }
    rw [← Equiv.sum_comp eTuple, Fintype.sum_prod_type]
    have hsplit : ∀ (pref : Fin k → Fin N) (last : Fin N),
        (∏ j : Fin (k + 1), x ⟨⟨j.1, by omega⟩,
          fun i : Fin (j.1 + 1) => eTuple (pref, last) ⟨i.1, by omega⟩⟩) =
        (∏ j : Fin k, x ⟨⟨j.1, by omega⟩, fun i : Fin (j.1 + 1) => pref ⟨i.1, by omega⟩⟩) *
          x ⟨⟨k, by omega⟩, Fin.snoc pref last⟩ := by
      intro pref last
      rw [Fin.prod_univ_castSucc]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 2
      funext i
      exact @Fin.snoc_castSucc k (fun _ => Fin N) last pref ⟨i.1, lt_of_lt_of_le i.isLt j.isLt⟩
    have hsum : ∀ pref : Fin k → Fin N,
        ∑ last : Fin N, x ⟨⟨k, by omega⟩, Fin.snoc pref last⟩ = 1 :=
      fun pref => hx.2 ⟨k, by omega⟩ pref
    simp_rw [hsplit, ← Finset.mul_sum, hsum, mul_one]
    exact ih (by omega)

/-- The finite set of unconstrained neighbors of `v` in `H` under partial constraints `β`. -/
noncomputable def unconstrainedNeighbors {V : Type*} [Fintype V]
    (H : Hypergraph V) {N : ℕ} (v : V) (β : V → Option (Fin N)) : Finset V := by
  classical
  exact Finset.univ.filter (fun u => u ∈ H.neighborSet v ∧ β u = none)

/-- Membership characterization for `unconstrainedNeighbors H v β`. -/
@[simp, grind =]
theorem mem_unconstrainedNeighbors_iff {V : Type*} [Fintype V]
    {H : Hypergraph V} {N : ℕ} {v u : V} {β : V → Option (Fin N)} :
    u ∈ unconstrainedNeighbors H v β ↔ u ∈ H.neighborSet v ∧ β u = none := by
  classical
  simp [unconstrainedNeighbors]

/-- `v` itself never belongs to `unconstrainedNeighbors H v β`. -/
theorem notMem_unconstrainedNeighbors_self {V : Type*} [Fintype V]
    (H : Hypergraph V) {N : ℕ} (v : V) (β : V → Option (Fin N)) :
    v ∉ unconstrainedNeighbors H v β := by
  simp

/-- Discrete assignment on `V` combining `v ↦ m`, neighbor values `yVec` via `vEnum`, and
existing constraint values `(β u).getD 0`. -/
noncomputable def nbrAssign {V : Type*} [Fintype V] [DecidableEq V] {H : Hypergraph V} {N η' : ℕ}
    (v : V) (β : V → Option (Fin N))
    (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    (yVec : Fin η' → Fin N) (m : Fin N) (u : V) : Fin N :=
  if u = v then m
  else if h : u ∈ unconstrainedNeighbors H v β then yVec (vEnum.symm ⟨u, h⟩)
  else if hN : 0 < N then (β u).getD ⟨0, hN⟩
  else m

/-- At the center vertex `v`, `nbrAssign` evaluates to `m`. -/
@[simp]
theorem nbrAssign_self {V : Type*} [Fintype V] [DecidableEq V] {H : Hypergraph V} {N η' : ℕ}
    (v : V) (β : V → Option (Fin N)) (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    (yVec : Fin η' → Fin N) (m : Fin N) : nbrAssign v β vEnum yVec m v = m := by
  simp [nbrAssign]

/-- At an enumerated unconstrained neighbor `(vEnum j).1`, `nbrAssign` evaluates to `yVec j`. -/
@[simp]
theorem nbrAssign_enum {V : Type*} [Fintype V] [DecidableEq V] {H : Hypergraph V} {N η' : ℕ}
    (v : V) (β : V → Option (Fin N)) (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    (yVec : Fin η' → Fin N) (m : Fin N) (j : Fin η') :
    nbrAssign v β vEnum yVec m (vEnum j).1 = yVec j := by
  have hne : (vEnum j).1 ≠ v := by
    intro h
    have hmem := (vEnum j).2
    rw [h] at hmem
    exact notMem_unconstrainedNeighbors_self H v β hmem
  simp [nbrAssign, hne]

/-- At any `u ∈ unconstrainedNeighbors H v β`, `nbrAssign` evaluates to `yVec (vEnum.symm ⟨u, hu⟩)`.
-/
theorem nbrAssign_of_mem_unconstrainedNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {N η' : ℕ} (v : V) (β : V → Option (Fin N))
    (vEnum : Fin η' ≃ unconstrainedNeighbors H v β) (yVec : Fin η' → Fin N) (m : Fin N) {u : V}
    (hu : u ∈ unconstrainedNeighbors H v β) :
    nbrAssign v β vEnum yVec m u = yVec (vEnum.symm ⟨u, hu⟩) := by
  have hne : u ≠ v := fun h => notMem_unconstrainedNeighbors_self H v β (h ▸ hu)
  simp [nbrAssign, hne, hu]

/-- At a vertex `u ≠ v` constrained by `β u = some a` when `β v = none`, `nbrAssign` evaluates
to `a`. -/
theorem nbrAssign_of_isSome {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {N η' : ℕ} {v : V} {β : V → Option (Fin N)}
    (hv : β v = none) (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    (yVec : Fin η' → Fin N) (m : Fin N) {u : V} {a : Fin N} (hbu : β u = some a) :
    nbrAssign v β vEnum yVec m u = a := by
  have huv : u ≠ v := fun h => by rw [h, hv] at hbu; simp at hbu
  have huNot : u ∉ unconstrainedNeighbors H v β := by
    rw [mem_unconstrainedNeighbors_iff]
    intro ⟨_, hnone⟩
    rw [hbu] at hnone
    simp at hnone
  have hN : 0 < N := Nat.zero_lt_of_lt a.2
  simp [nbrAssign, huv, huNot, hN, hbu]

/-- Numerator `U_m(x)` of the local recursion map `g_m(x)`. -/
noncomputable def localNumerator {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) (v : V) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    (m : Fin N) (x : PrefixIdx η' N → ℝ) : ℝ :=
  ∑ yVec : Fin η' → Fin N,
    (∏ j : Fin η', x ⟨j, fun i : Fin (j.1 + 1) => yVec ⟨i.1, by omega⟩⟩) *
      ∏ e ∈ incEdgesFinset H v,
        Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum yVec m)))

/-- Definitional unfolding of `localNumerator`. -/
lemma localNumerator_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) (v : V) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    (m : Fin N) (x : PrefixIdx η' N → ℝ) :
    localNumerator H Φ N v β vEnum m x =
      ∑ yVec : Fin η' → Fin N,
        (∏ j : Fin η', x ⟨j, fun i : Fin (j.1 + 1) => yVec ⟨i.1, by omega⟩⟩) *
          ∏ e ∈ incEdgesFinset H v,
            Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum yVec m))) := rfl

/-- Denominator `L(x) = ∑_{l : Fin N} U_l(x)` of the local recursion map `g_m(x)`. -/
noncomputable def localDenominator {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) (v : V) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    (x : PrefixIdx η' N → ℝ) : ℝ :=
  ∑ l : Fin N, localNumerator H Φ N v β vEnum l x

/-- Definitional unfolding of `localDenominator`. -/
lemma localDenominator_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) (v : V) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    (x : PrefixIdx η' N → ℝ) :
    localDenominator H Φ N v β vEnum x =
      ∑ l : Fin N, localNumerator H Φ N v β vEnum l x := rfl

/-- Local recursion map `g_m(x) = U_m(x) / L(x)` expressing the marginal at `v` in terms of
subproblem marginals `x`. -/
noncomputable def recursionMap {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) (v : V) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    (m : Fin N) (x : PrefixIdx η' N → ℝ) : ℝ :=
  localNumerator H Φ N v β vEnum m x / localDenominator H Φ N v β vEnum x

/-- Definitional unfolding of `recursionMap`. -/
lemma recursionMap_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) (v : V) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    (m : Fin N) (x : PrefixIdx η' N → ℝ) :
    recursionMap H Φ N v β vEnum m x =
      localNumerator H Φ N v β vEnum m x / localDenominator H Φ N v β vEnum x := rfl

/-- Nonnegativity of `localNumerator` for nonnegative marginal vectors and nonnegative edge
potentials. -/
theorem localNumerator_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {v : V}
    (hΦ : ∀ e ∈ incEdgesFinset H v, ∀ z ∈ unitBox e, 0 ≤ Φ e z)
    {N : ℕ} (hN : 0 < N) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    (m : Fin N) {x : PrefixIdx η' N → ℝ} (hx : ∀ p, 0 ≤ x p) :
    0 ≤ localNumerator H Φ N v β vEnum m x := by
  rw [localNumerator_def]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => hx _)
    (Finset.prod_nonneg fun e he => hΦ e he _ (restrictToEdge_gridPoint_mem_unitBox e N _ hN))

/-- Nonnegativity of `localDenominator` for nonnegative marginal vectors and nonnegative edge
potentials. -/
theorem localDenominator_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {v : V}
    (hΦ : ∀ e ∈ incEdgesFinset H v, ∀ z ∈ unitBox e, 0 ≤ Φ e z)
    {N : ℕ} (hN : 0 < N) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    {x : PrefixIdx η' N → ℝ} (hx : ∀ p, 0 ≤ x p) :
    0 ≤ localDenominator H Φ N v β vEnum x := by
  rw [localDenominator_def]
  exact Finset.sum_nonneg fun l _ => localNumerator_nonneg hΦ hN β vEnum l hx

/-- Nonnegativity of `recursionMap` for nonnegative marginal vectors and nonnegative edge
potentials. -/
theorem recursionMap_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {v : V}
    (hΦ : ∀ e ∈ incEdgesFinset H v, ∀ z ∈ unitBox e, 0 ≤ Φ e z)
    {N : ℕ} (hN : 0 < N) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    (m : Fin N) {x : PrefixIdx η' N → ℝ} (hx : ∀ p, 0 ≤ x p) :
    0 ≤ recursionMap H Φ N v β vEnum m x :=
  div_nonneg (localNumerator_nonneg hΦ hN β vEnum m hx) (localDenominator_nonneg hΦ hN β vEnum hx)

/-- The outputs `(recursionMap ... m x)_{m : Fin N}` sum to `1` whenever `localDenominator ≠ 0`.
-/
theorem sum_recursionMap_eq_one_of_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (N : ℕ) (v : V) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    {x : PrefixIdx η' N → ℝ} (hL : localDenominator H Φ N v β vEnum x ≠ 0) :
    ∑ m : Fin N, recursionMap H Φ N v β vEnum m x = 1 := by
  simp only [recursionMap_def]
  rw [← Finset.sum_div, ← localDenominator_def, div_self hL]

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Lower bound `N * ∏_{e ∋ v} c_e ≤ L(x)` and positivity of `L(x)` on any valid marginal vector
`x` when edge potentials are bounded below by positive constants `c_e`. -/
theorem localDenominator_pos_of_isMarginalVec {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {c : Finset V → ℝ} {v : V}
    (hc : ∀ e ∈ incEdgesFinset H v, 0 < c e)
    (hΦ : ∀ e ∈ incEdgesFinset H v, ∀ z ∈ unitBox e, c e ≤ Φ e z)
    {N : ℕ} (hN : 0 < N) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    {x : PrefixIdx η' N → ℝ} (hx : IsMarginalVec x) :
    0 < localDenominator H Φ N v β vEnum x := by
  have hprod_pos : 0 < ∏ e ∈ incEdgesFinset H v, c e := Finset.prod_pos hc
  have hnum_ge : ∀ l : Fin N,
      ∏ e ∈ incEdgesFinset H v, c e ≤ localNumerator H Φ N v β vEnum l x := by
    intro l
    rw [localNumerator_def]
    have hsum1 := sum_prod_prefix_eq_one hx le_rfl
    calc ∏ e ∈ incEdgesFinset H v, c e
        = (∑ yVec : Fin η' → Fin N,
            ∏ j : Fin η', x ⟨j, fun i : Fin (j.1 + 1) => yVec ⟨i.1, by omega⟩⟩) *
            ∏ e ∈ incEdgesFinset H v, c e := by rw [hsum1, one_mul]
      _ = ∑ yVec : Fin η' → Fin N,
            (∏ j : Fin η', x ⟨j, fun i : Fin (j.1 + 1) => yVec ⟨i.1, by omega⟩⟩) *
              ∏ e ∈ incEdgesFinset H v, c e := Finset.sum_mul _ _ _
      _ ≤ ∑ yVec : Fin η' → Fin N,
            (∏ j : Fin η', x ⟨j, fun i : Fin (j.1 + 1) => yVec ⟨i.1, by omega⟩⟩) *
              ∏ e ∈ incEdgesFinset H v,
                Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum yVec l))) := by
          refine Finset.sum_le_sum fun yVec _ => mul_le_mul_of_nonneg_left ?_ ?_
          · exact prod_le_prod_nonneg (incEdgesFinset H v) c _
              (fun e he => (hc e he).le)
              (fun e he => hΦ e he _ (restrictToEdge_gridPoint_mem_unitBox e N _ hN))
          · exact Finset.prod_nonneg fun j _ => hx.1 _
  have hL_ge : (N : ℝ) * ∏ e ∈ incEdgesFinset H v, c e ≤ localDenominator H Φ N v β vEnum x := by
    rw [localDenominator_def]
    calc (N : ℝ) * ∏ e ∈ incEdgesFinset H v, c e
        = ∑ _l : Fin N, ∏ e ∈ incEdgesFinset H v, c e := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ l : Fin N, localNumerator H Φ N v β vEnum l x := Finset.sum_le_sum fun l _ => hnum_ge l
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  linarith [mul_pos hNpos hprod_pos]

/-- Positivity of `localDenominator` on any valid marginal vector `x` under positive edge
potentials. -/
theorem localDenominator_pos {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {v : V}
    (hΦ : ∀ e ∈ incEdgesFinset H v, ∀ z ∈ unitBox e, 0 < Φ e z)
    {N : ℕ} (hN : 0 < N) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    {x : PrefixIdx η' N → ℝ} (hx : IsMarginalVec x) :
    0 < localDenominator H Φ N v β vEnum x := by
  have hsum1 := sum_prod_prefix_eq_one hx le_rfl
  have hex : ∃ yVec₀ : Fin η' → Fin N,
      ∏ j : Fin η', x ⟨j, fun i : Fin (j.1 + 1) => yVec₀ ⟨i.1, by omega⟩⟩ ≠ 0 := by
    by_contra h0
    push Not at h0
    have hzero : ∑ yVec : Fin η' → Fin N,
        ∏ j : Fin η', x ⟨j, fun i : Fin (j.1 + 1) => yVec ⟨i.1, by omega⟩⟩ = 0 :=
      Finset.sum_eq_zero fun yVec _ => h0 yVec
    linarith
  obtain ⟨yVec₀, hyVec₀⟩ := hex
  have hprod_pos :
      0 < ∏ j : Fin η', x ⟨j, fun i : Fin (j.1 + 1) => yVec₀ ⟨i.1, by omega⟩⟩ :=
    lt_of_le_of_ne (Finset.prod_nonneg fun j _ => hx.1 _) hyVec₀.symm
  let l₀ : Fin N := ⟨0, hN⟩
  have hnum_pos : 0 < localNumerator H Φ N v β vEnum l₀ x := by
    rw [localNumerator_def]
    refine Finset.sum_pos' (fun yVec _ => mul_nonneg (Finset.prod_nonneg fun j _ => hx.1 _) ?_)
      ⟨yVec₀, Finset.mem_univ _, mul_pos hprod_pos (Finset.prod_pos fun e he =>
        hΦ e he _ (restrictToEdge_gridPoint_mem_unitBox e N _ hN))⟩
    exact Finset.prod_nonneg fun e he =>
      (hΦ e he _ (restrictToEdge_gridPoint_mem_unitBox e N _ hN)).le
  rw [localDenominator_def]
  exact Finset.sum_pos' (fun l _ => localNumerator_nonneg
    (fun e he z hz => (hΦ e he z hz).le) hN β vEnum l hx.1) ⟨l₀, Finset.mem_univ _, hnum_pos⟩

/-- The outputs `(recursionMap ... m x)_{m : Fin N}` sum to `1` on any valid marginal vector `x`
under positive edge potentials. -/
theorem sum_recursionMap_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ} {v : V}
    (hΦ : ∀ e ∈ incEdgesFinset H v, ∀ z ∈ unitBox e, 0 < Φ e z)
    {N : ℕ} (hN : 0 < N) (β : V → Option (Fin N))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    {x : PrefixIdx η' N → ℝ} (hx : IsMarginalVec x) :
    ∑ m : Fin N, recursionMap H Φ N v β vEnum m x = 1 :=
  sum_recursionMap_eq_one_of_ne_zero H Φ N v β vEnum
    (localDenominator_pos hΦ hN β vEnum hx).ne'

/-- Prefix constraint extension on `S : Finset V` along `vEnum : Fin η' ≃ S`: assigns
`(vEnum i).1 ↦ some (barY i)` for `i < j`, and keeps `β` elsewhere. -/
def extendPrefix {V : Type*} [DecidableEq V] {N η' : ℕ} {S : Finset V}
    (β : V → Option (Fin N)) (vEnum : Fin η' ≃ S)
    {j : Fin η'} (barY : Fin (j.1 + 1) → Fin N) (u : V) : Option (Fin N) :=
  if hu : u ∈ S then
    if hi : (vEnum.symm ⟨u, hu⟩).1 < j.1 then
      some (barY ⟨(vEnum.symm ⟨u, hu⟩).1, Nat.lt_trans hi (Nat.lt_succ_self j.1)⟩)
    else
      β u
  else
    β u

/-- For `i < j`, `extendPrefix β vEnum barY` maps `(vEnum i).1` to `some (barY i)`. -/
theorem extendPrefix_apply_enum_lt {V : Type*} [DecidableEq V] {N η' : ℕ} {S : Finset V}
    (β : V → Option (Fin N)) (vEnum : Fin η' ≃ S)
    {j : Fin η'} (barY : Fin (j.1 + 1) → Fin N) {i : Fin η'} (hi : i.1 < j.1) :
    extendPrefix β vEnum barY (vEnum i).1 =
      some (barY ⟨i.1, Nat.lt_trans hi (Nat.lt_succ_self j.1)⟩) := by
  rw [extendPrefix]
  split_ifs with h1 h2
  · simp
  · exact absurd (by simpa using hi) h2
  · exact absurd (vEnum i).2 h1

/-- For `j ≤ i`, `extendPrefix β vEnum barY` preserves `β (vEnum i).1`. -/
theorem extendPrefix_apply_enum_le {V : Type*} [DecidableEq V] {N η' : ℕ} {S : Finset V}
    (β : V → Option (Fin N)) (vEnum : Fin η' ≃ S)
    {j : Fin η'} (barY : Fin (j.1 + 1) → Fin N) {i : Fin η'} (hi : j.1 ≤ i.1) :
    extendPrefix β vEnum barY (vEnum i).1 = β (vEnum i).1 := by
  rw [extendPrefix]
  split_ifs with h1 h2
  · simp only [Subtype.coe_eta, Equiv.symm_apply_apply] at h2; omega
  · rfl
  · rfl

/-- Outside `S`, `extendPrefix β vEnum barY` agrees with `β`. -/
theorem extendPrefix_apply_notMem {V : Type*} [DecidableEq V] {N η' : ℕ} {S : Finset V}
    (β : V → Option (Fin N)) (vEnum : Fin η' ≃ S)
    {j : Fin η'} (barY : Fin (j.1 + 1) → Fin N) {u : V} (hu : u ∉ S) :
    extendPrefix β vEnum barY u = β u := by
  simp [extendPrefix, hu]

private lemma extendPrefix_snoc_eq {V : Type*} [DecidableEq V] {N η' : ℕ} {S : Finset V}
    (β : V → Option (Fin N)) (vEnum : Fin η' ≃ S)
    {j : Fin η'} (pref : Fin j.1 → Fin N) (y z : Fin N) :
    extendPrefix β vEnum (Fin.snoc pref y) = extendPrefix β vEnum (Fin.snoc pref z) := by
  ext u
  rw [extendPrefix, extendPrefix]
  split_ifs with hu hi
  · have hcast : (⟨(vEnum.symm ⟨u, hu⟩).1, Nat.lt_trans hi (Nat.lt_succ_self j.1)⟩ :
        Fin (j.1 + 1)) = (⟨(vEnum.symm ⟨u, hu⟩).1, hi⟩ : Fin j.1).castSucc := rfl
    rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · rfl
  · rfl

private lemma extendPrefix_isSome_mem {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {N η' : ℕ} {v : V} {β : V → Option (Fin N)}
    (hvβ : β v = none) (hβ : ∀ u, (β u).isSome → u ∈ V(H))
    (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    {j : Fin η'} (barY : Fin (j.1 + 1) → Fin N) :
    ∀ u, (extendPrefix β vEnum barY u).isSome → u ∈ V(H.induce (V(H) \ {v})) := by
  intro u hu
  rw [Hypergraph.induce_vertexSet, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  by_cases huS : u ∈ unconstrainedNeighbors H v β
  · rw [mem_unconstrainedNeighbors_iff] at huS
    exact ⟨H.neighborSet_subset_vertexSet v huS.1, H.neighborSet_subset_vertexSet v huS.1, huS.1.1⟩
  · rw [extendPrefix_apply_notMem β vEnum barY huS] at hu
    refine ⟨hβ u hu, hβ u hu, ?_⟩
    rintro rfl; rw [hvβ] at hu; simp at hu

/-- The subproblem marginal probabilities on `H.induce (V(H) \ {v})` form a valid marginal vector
(`IsMarginalVec`). -/
theorem isMarginalVec_induce_marginals {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ}
    (hΦ : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, 0 < Φ e z)
    (N : ℕ) [NeZero N] {v : V} {β : V → Option (Fin N)}
    (hvβ : β v = none) (hβ : ∀ u, (β u).isSome → u ∈ V(H))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β) :
    IsMarginalVec (fun p : PrefixIdx η' N =>
      marginalProb (H.induce (V(H) \ {v})) Φ N (vEnum p.1).1
        (p.2 ⟨p.1.1, Nat.lt_succ_self p.1.1⟩) (extendPrefix β vEnum p.2)) := by
  let H' := H.induce (V(H) \ {v})
  have hΦ' : ∀ e ∈ edgeFinset H', ∀ z ∈ unitBox e, 0 < Φ e z := by
    intro e he z hz
    rw [mem_edgeFinset_iff, Hypergraph.mem_induce_edgeSet_iff] at he
    exact hΦ e (mem_edgeFinset_iff.mpr he.1) z hz
  refine ⟨fun p => marginalProb_nonneg (fun e he z hz => (hΦ' e he z hz).le) N _ _ _, ?_⟩
  intro j pref
  let barY₀ : Fin (j.1 + 1) → Fin N := Fin.snoc pref 0
  let β₀ := extendPrefix β vEnum barY₀
  have hcongr : ∀ y : Fin N,
      marginalProb H' Φ N (vEnum j).1
        ((@Fin.snoc j.1 (fun _ => Fin N) pref y) ⟨j.1, Nat.lt_succ_self j.1⟩)
        (extendPrefix β vEnum (@Fin.snoc j.1 (fun _ => Fin N) pref y)) =
      marginalProb H' Φ N (vEnum j).1 y β₀ := by
    intro y
    have hlast : (@Fin.snoc j.1 (fun _ => Fin N) pref y) ⟨j.1, Nat.lt_succ_self j.1⟩ = y :=
      @Fin.snoc_last j.1 (fun _ => Fin N) y pref
    rw [hlast, extendPrefix_snoc_eq β vEnum pref y 0]
  rw [Finset.sum_congr rfl fun y _ => hcongr y]
  have hvj : β₀ (vEnum j).1 = none := by
    dsimp only [β₀]
    rw [extendPrefix_apply_enum_le β vEnum barY₀ le_rfl]
    exact (mem_unconstrainedNeighbors_iff.mp (vEnum j).2).2
  exact sum_marginalProb_eq_one hΦ' N hvj (extendPrefix_isSome_mem hvβ hβ vEnum _)

private def extendPrefixNat {V : Type*} [DecidableEq V] {N η' : ℕ} {S : Finset V}
    (β : V → Option (Fin N)) (vEnum : Fin η' ≃ S)
    (yVec : Fin η' → Fin N) (k : ℕ) (u : V) : Option (Fin N) :=
  if hu : u ∈ S then
    if (vEnum.symm ⟨u, hu⟩).1 < k then some (yVec (vEnum.symm ⟨u, hu⟩)) else β u
  else
    β u

private lemma extendPrefixNat_zero {V : Type*} [DecidableEq V] {N η' : ℕ} {S : Finset V}
    (β : V → Option (Fin N)) (vEnum : Fin η' ≃ S) (yVec : Fin η' → Fin N) :
    extendPrefixNat β vEnum yVec 0 = β := by
  ext u; simp [extendPrefixNat]

private lemma extendPrefixNat_apply_notMem {V : Type*} [DecidableEq V] {N η' : ℕ} {S : Finset V}
    (β : V → Option (Fin N)) (vEnum : Fin η' ≃ S) (yVec : Fin η' → Fin N) (k : ℕ)
    {u : V} (hu : u ∉ S) : extendPrefixNat β vEnum yVec k u = β u := by
  simp [extendPrefixNat, hu]

private lemma extendPrefixNat_apply_enum_all {V : Type*} [DecidableEq V] {N η' : ℕ}
    {S : Finset V} (β : V → Option (Fin N)) (vEnum : Fin η' ≃ S)
    (yVec : Fin η' → Fin N) (i : Fin η') :
    extendPrefixNat β vEnum yVec η' (vEnum i).1 = some (yVec i) := by
  rw [extendPrefixNat]
  split_ifs with h1 h2
  · simp
  · simp only [Subtype.coe_eta, Equiv.symm_apply_apply] at h2
    exact absurd i.2 h2
  · exact absurd (vEnum i).2 h1

private lemma extendPrefixNat_eq_extendPrefix {V : Type*} [DecidableEq V] {N η' : ℕ}
    {S : Finset V} (β : V → Option (Fin N)) (vEnum : Fin η' ≃ S)
    (yVec : Fin η' → Fin N) (j : Fin η') :
    extendPrefixNat β vEnum yVec j.1 =
      extendPrefix β vEnum (fun i : Fin (j.1 + 1) => yVec ⟨i.1, by omega⟩) := by
  ext u
  rw [extendPrefixNat, extendPrefix]
  split_ifs <;> rfl

private lemma extendPrefixNat_succ {V : Type*} [DecidableEq V] {N η' : ℕ} {S : Finset V}
    (β : V → Option (Fin N)) (vEnum : Fin η' ≃ S)
    (yVec : Fin η' → Fin N) (j : Fin η') :
    extendPrefixNat β vEnum yVec (j.1 + 1) =
      Function.update (extendPrefixNat β vEnum yVec j.1) (vEnum j).1 (some (yVec j)) := by
  ext u
  by_cases hu : u ∈ S
  · let i := vEnum.symm ⟨u, hu⟩
    have hui : (vEnum i).1 = u := congrArg Subtype.val (vEnum.apply_symm_apply ⟨u, hu⟩)
    by_cases hij : i = j
    · subst hij; rw [hui, Function.update_self]; simp [extendPrefixNat, hu, i]
    · have hne : u ≠ (vEnum j).1 := fun h =>
        hij (vEnum.injective (Subtype.ext (hui.trans h)))
      rw [Function.update_of_ne hne]
      have hival : (vEnum.symm ⟨u, hu⟩).1 ≠ j.1 := fun h => hij (Fin.ext h)
      have hlt : (vEnum.symm ⟨u, hu⟩).1 < j.1 + 1 ↔ (vEnum.symm ⟨u, hu⟩).1 < j.1 := by omega
      simp only [extendPrefixNat, hu, ↓reduceDIte, hlt]
  · have hne : u ≠ (vEnum j).1 := fun h => hu (h ▸ (vEnum j).2)
    rw [Function.update_of_ne hne, extendPrefixNat_apply_notMem _ _ _ _ hu,
      extendPrefixNat_apply_notMem _ _ _ _ hu]

private lemma extendPrefixNat_isSome_mem {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {N η' : ℕ} {v : V} {β : V → Option (Fin N)}
    (hvβ : β v = none) (hβ : ∀ u, (β u).isSome → u ∈ V(H))
    (vEnum : Fin η' ≃ unconstrainedNeighbors H v β)
    (yVec : Fin η' → Fin N) (k : ℕ) :
    ∀ u, (extendPrefixNat β vEnum yVec k u).isSome → u ∈ V(H.induce (V(H) \ {v})) := by
  intro u hu
  rw [Hypergraph.induce_vertexSet, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  by_cases huS : u ∈ unconstrainedNeighbors H v β
  · rw [mem_unconstrainedNeighbors_iff] at huS
    exact ⟨H.neighborSet_subset_vertexSet v huS.1, H.neighborSet_subset_vertexSet v huS.1, huS.1.1⟩
  · rw [extendPrefixNat_apply_notMem β vEnum yVec k huS] at hu
    refine ⟨hβ u hu, hβ u hu, ?_⟩
    rintro rfl; rw [hvβ] at hu; simp at hu

private lemma sigma_subtype_ext {α β : Type*} {P : α → β → Prop}
    {a₁ a₂ : α} {b₁ : {b // P a₁ b}} {b₂ : {b // P a₂ b}}
    (ha : a₁ = a₂) (hb : (b₁ : β) = (b₂ : β)) :
    (⟨a₁, b₁⟩ : Σ a, {b // P a b}) = ⟨a₂, b₂⟩ := by
  subst ha; congr 1; exact Subtype.ext hb

/-- Recursive decomposition of single-vertex marginals: for any vertex `v ∈ V(H)`, constraint
assignment `β` with `β v = none` supported on `V(H)`, positive edge potentials, and enumeration
`vEnum` of the unconstrained neighbors of `v`, the marginal probability `marginalProb H Φ N v m β`
equals `recursionMap` evaluated on the subproblem marginals of `H.induce (V(H) \ {v})`. -/
theorem marginalProb_eq_recursionMap {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (hΦ : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, 0 < Φ e z)
    (N : ℕ) [NeZero N] {v : V} (hvV : v ∈ V(H)) {β : V → Option (Fin N)}
    (hvβ : β v = none) (hβ : ∀ u, (β u).isSome → u ∈ V(H))
    {η' : ℕ} (vEnum : Fin η' ≃ unconstrainedNeighbors H v β) (m : Fin N) :
    marginalProb H Φ N v m β =
      recursionMap H Φ N v β vEnum m (fun ⟨j, barY⟩ =>
        marginalProb (H.induce (V(H) \ {v})) Φ N (vEnum j).1
          (barY ⟨j.1, Nat.lt_succ_self j.1⟩) (extendPrefix β vEnum barY)) := by
  let H' := H.induce (V(H) \ {v})
  let xVec : PrefixIdx η' N → ℝ := fun ⟨j, barY⟩ =>
    marginalProb H' Φ N (vEnum j).1 (barY ⟨j.1, Nat.lt_succ_self j.1⟩)
      (extendPrefix β vEnum barY)
  have hΦ' : ∀ e ∈ edgeFinset H', ∀ z ∈ unitBox e, 0 < Φ e z := by
    intro e he z hz
    rw [mem_edgeFinset_iff, Hypergraph.mem_induce_edgeSet_iff] at he
    exact hΦ e (mem_edgeFinset_iff.mpr he.1) z hz
  have hZ'pos : 0 < partitionFun H' Φ N β := by
    refine partitionFun_pos hΦ' N fun u hu => ?_
    rw [Hypergraph.induce_vertexSet, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨hβ u hu, hβ u hu, ?_⟩
    rintro rfl; rw [hvβ] at hu; simp at hu
  have hSubProd : ∀ yVec : Fin η' → Fin N,
      partitionFun H' Φ N (extendPrefixNat β vEnum yVec η') =
        partitionFun H' Φ N β *
          ∏ j : Fin η', xVec ⟨j, fun i : Fin (j.1 + 1) => yVec ⟨i.1, by omega⟩⟩ := by
    intro yVec
    let Z' : ℕ → ℝ := fun k => partitionFun H' Φ N (extendPrefixNat β vEnum yVec k)
    have hxEq : ∀ j : Fin η',
        xVec ⟨j, fun i : Fin (j.1 + 1) => yVec ⟨i.1, by omega⟩⟩ = Z' (j.1 + 1) / Z' j.1 := by
      intro j
      change marginalProb H' Φ N (vEnum j).1 (yVec j)
        (extendPrefix β vEnum (fun i : Fin (j.1 + 1) => yVec ⟨i.1, by omega⟩)) =
        Z' (j.1 + 1) / Z' j.1
      rw [marginalProb_def, ← extendPrefixNat_eq_extendPrefix, ← extendPrefixNat_succ]
    simp_rw [hxEq]
    have hZ'ne : ∀ k < η', Z' k ≠ 0 := fun k _ =>
      (partitionFun_pos hΦ' N (extendPrefixNat_isSome_mem hvβ hβ vEnum yVec k)).ne'
    simpa [Z', extendPrefixNat_zero] using (prod_fin_div Z' η' hZ'ne).symm
  have hPartUpdate : ∀ l : Fin N,
      partitionFun H Φ N (Function.update β v (some l)) =
        partitionFun H' Φ N β * localNumerator H Φ N v β vEnum l xVec := by
    intro l
    let Dom : (Fin η' → Fin N) → Finset (V → Fin N) :=
      fun yVec => gridDomain H' N (extendPrefixNat β vEnum yVec η')
    let eDom : (Σ yVec : Fin η' → Fin N, { yRest : V → Fin N // yRest ∈ Dom yVec }) ≃
        { y : V → Fin N // y ∈ gridDomain H N (Function.update β v (some l)) } :=
      { toFun := fun ⟨yVec, ⟨yRest, hyRest⟩⟩ =>
          ⟨fun w => if w = v then l else yRest w, by
            rw [mem_gridDomain_iff, satisfiesConstraints_update_of_eq_none hvβ]
            rw [mem_gridDomain_iff] at hyRest
            refine ⟨fun w hw => ?_, by simp, fun w a hba => ?_⟩
            · have hwv : w ≠ v := fun h => hw (h ▸ hvV)
              have hw' : w ∉ V(H') := fun h => hw h.1
              simp [hwv, hyRest.1 w hw']
            · have hwv : w ≠ v := fun h => by rw [h, hvβ] at hba; simp at hba
              have hwS : w ∉ unconstrainedNeighbors H v β := by
                rw [mem_unconstrainedNeighbors_iff]
                intro ⟨_, hnone⟩; rw [hba] at hnone; simp at hnone
              simp only [hwv, ↓reduceIte]
              exact hyRest.2 w a (by rwa [extendPrefixNat_apply_notMem _ _ _ _ hwS])⟩
        invFun := fun ⟨y, hy⟩ =>
          ⟨fun j => y (vEnum j).1, ⟨fun w => if w = v then 0 else y w, by
            rw [mem_gridDomain_iff, satisfiesConstraints_update_of_eq_none hvβ] at hy
            rw [mem_gridDomain_iff]
            refine ⟨fun w hw => ?_, fun w a hba => ?_⟩
            · by_cases hwv : w = v
              · simp [hwv]
              · have hwH : w ∉ V(H) := fun h => hw ⟨h, h, hwv⟩
                simp [hwv, hy.1 w hwH]
            · by_cases hwS : w ∈ unconstrainedNeighbors H v β
              · have hwv : w ≠ v := fun h => notMem_unconstrainedNeighbors_self H v β (h ▸ hwS)
                let j := vEnum.symm ⟨w, hwS⟩
                have hwj : (vEnum j).1 = w :=
                  congrArg Subtype.val (vEnum.apply_symm_apply ⟨w, hwS⟩)
                rw [← hwj, extendPrefixNat_apply_enum_all, Option.some.injEq] at hba
                simp only [hwv, ↓reduceIte]
                rwa [hwj] at hba
              · rw [extendPrefixNat_apply_notMem _ _ _ _ hwS] at hba
                have hwv : w ≠ v := fun h => by rw [h, hvβ] at hba; simp at hba
                simp [hwv, hy.2.2 w a hba]⟩⟩
        left_inv := fun ⟨yVec, ⟨yRest, hyRest⟩⟩ => by
          rw [mem_gridDomain_iff] at hyRest
          refine sigma_subtype_ext (P := fun yVec yRest => yRest ∈ Dom yVec) ?_ ?_
          · funext j
            have hne : (vEnum j).1 ≠ v := by
              intro h
              have hmem := (vEnum j).2
              rw [h] at hmem
              exact notMem_unconstrainedNeighbors_self H v β hmem
            simp [hne,
              hyRest.2 (vEnum j).1 (yVec j) (extendPrefixNat_apply_enum_all β vEnum yVec j)]
          · funext w
            by_cases hwv : w = v
            · have hvNot : v ∉ V(H') := fun h => h.2.2 rfl
              simp [hwv, hyRest.1 v hvNot]
            · simp [hwv]
        right_inv := fun ⟨y, hy⟩ => by
          rw [mem_gridDomain_iff, satisfiesConstraints_update_of_eq_none hvβ] at hy
          ext w
          rcases eq_or_ne w v with rfl | hwv
          · simp [hy.2.1]
          · simp [hwv] }
    rw [partitionFun_def, ← Finset.sum_coe_sort, ← Equiv.sum_comp eDom, Fintype.sum_sigma]
    have hFiber : ∀ yVec : Fin η' → Fin N,
        (∑ yRest : {yRest // yRest ∈ Dom yVec},
          hypergraphPotential H Φ
            (gridPoint N fun w => if w = v then l else (yRest : V → Fin N) w)) =
        partitionFun H' Φ N β *
          ((∏ j : Fin η', xVec ⟨j, fun i : Fin (j.1 + 1) => yVec ⟨i.1, by omega⟩⟩) *
            ∏ e ∈ incEdgesFinset H v,
              Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum yVec l)))) := by
      intro yVec
      rw [Finset.sum_coe_sort (Dom yVec)
        (fun yRest => hypergraphPotential H Φ (gridPoint N fun w => if w = v then l else yRest w))]
      have hPot : ∀ yRest ∈ Dom yVec,
          hypergraphPotential H Φ (gridPoint N fun w => if w = v then l else yRest w) =
            (∏ e ∈ incEdgesFinset H v,
              Φ e (restrictToEdge e (gridPoint N (nbrAssign v β vEnum yVec l)))) *
            hypergraphPotential H' Φ (gridPoint N yRest) := by
        intro yRest hyRest
        rw [mem_gridDomain_iff] at hyRest
        let y : V → Fin N := fun w => if w = v then l else yRest w
        rw [hypergraphPotential_eq_prod_incEdges_mul_induce H Φ v (gridPoint N y)]
        congr 1
        · refine Finset.prod_congr rfl fun e he => ?_
          congr 1
          ext ⟨w, hw⟩
          simp only [restrictToEdge_apply, gridPoint_apply]
          congr 1
          rcases eq_or_ne w v with rfl | hwv
          · simp [y]
          · rw [mem_incEdgesFinset_iff] at he
            have hwNbr : w ∈ H.neighborSet v := ⟨hwv, e, he.1, he.2, hw⟩
            by_cases hbw : β w = none
            · have hwS : w ∈ unconstrainedNeighbors H v β :=
                mem_unconstrainedNeighbors_iff.mpr ⟨hwNbr, hbw⟩
              rw [nbrAssign_of_mem_unconstrainedNeighbors v β vEnum yVec l hwS]
              let j := vEnum.symm ⟨w, hwS⟩
              have hwj : (vEnum j).1 = w :=
                congrArg Subtype.val (vEnum.apply_symm_apply ⟨w, hwS⟩)
              have hyEq : y w = yVec j := by
                simp only [y, hwv, ↓reduceIte]
                exact hyRest.2 w (yVec j) (by rw [← hwj, extendPrefixNat_apply_enum_all])
              rw [hyEq]
            · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hbw
              rw [nbrAssign_of_isSome hvβ vEnum yVec l ha]
              have hwS : w ∉ unconstrainedNeighbors H v β := by
                rw [mem_unconstrainedNeighbors_iff]
                intro ⟨_, hnone⟩; rw [ha] at hnone; simp at hnone
              have hyEq : y w = a := by
                simp only [y, hwv, ↓reduceIte]
                exact hyRest.2 w a (by rwa [extendPrefixNat_apply_notMem _ _ _ _ hwS])
              rw [hyEq]
        · rw [hypergraphPotential_def]
          refine Finset.prod_congr rfl fun e he => ?_
          rw [mem_edgeFinset_iff, Hypergraph.mem_induce_edgeSet_iff, Set.subset_sdiff,
            Set.disjoint_singleton_right, Finset.mem_coe] at he
          congr 1
          ext ⟨w, hw⟩
          have hwv : w ≠ v := fun h => he.2.2 (h ▸ hw)
          simp [y, hwv]
      rw [Finset.sum_congr rfl hPot, ← Finset.mul_sum, ← partitionFun_def, hSubProd yVec]
      ring
    rw [localNumerator_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun yVec _ => hFiber yVec
  have hPartTotal :
      partitionFun H Φ N β = partitionFun H' Φ N β * localDenominator H Φ N v β vEnum xVec := by
    rw [partitionFun_eq_sum_update H Φ N hvβ]
    simp_rw [hPartUpdate]
    rw [← Finset.mul_sum, ← localDenominator_def]
  rw [marginalProb_def, hPartUpdate m, hPartTotal, recursionMap_def,
    mul_div_mul_left _ _ hZ'pos.ne']

end VertexDeletionAndRecursion

section NonVacuityWitness

private def witnessHypergraph : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {e | ∃ u v : Fin 4, u ≠ v ∧ e = {u, v}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _

@[simp]
private lemma mem_witnessHypergraph_edgeSet {e : Set (Fin 4)} :
    e ∈ E(witnessHypergraph) ↔ ∃ u v : Fin 4, u ≠ v ∧ e = {u, v} := Iff.rfl

/-- Intended-domain non-vacuity witness: on `Fin 4` with the complete `2`-uniform hypergraph
(`Δ = 3`, `η = 3`), constant potential `Φ _ _ = 1`, `c _ = 1`, `δ = 1 / 10`, and `N = 2`,
`PotentialBounds` holds on a connected hypergraph with nonempty hyperedges. -/
theorem exists_potentialBounds_witness :
    ∃ (H : Hypergraph (Fin 4)) (Φ : (e : Finset (Fin 4)) → EuclideanSpace ℝ e → ℝ)
      (c : Finset (Fin 4) → ℝ) (δ : ℝ) (Δ η : ℕ),
      H.IsConnected ∧ (∃ e ∈ E(H), e.Nonempty) ∧ PotentialBounds H Φ c δ Δ η := by
  let Φ : (e : Finset (Fin 4)) → EuclideanSpace ℝ e → ℝ := fun _ _ => 1
  let c : Finset (Fin 4) → ℝ := fun _ => 1
  refine ⟨witnessHypergraph, Φ, c, 1 / 10, 3, 3, ?_, ?_, ?_⟩
  · refine ⟨⟨0, Set.mem_univ 0⟩, fun u _ v _ => ?_⟩
    rcases eq_or_ne u v with rfl | huv
    · exact Hypergraph.VertReachable.refl (Set.mem_univ u)
    · exact Hypergraph.VertReachable.of_mem_edgeSet
        (mem_witnessHypergraph_edgeSet.mpr ⟨u, v, huv, rfl⟩) (by simp) (by simp)
  · exact ⟨{0, 1}, mem_witnessHypergraph_edgeSet.mpr ⟨0, 1, by decide, rfl⟩, ⟨0, by simp⟩⟩
  · refine ⟨fun _ _ => zero_lt_one, by norm_num, by norm_num, ?_, ?_, fun e _ z _ => ?_⟩
    · intro v _
      have hsub : witnessHypergraph.incEdges v ⊆
          (fun w : Fin 4 => ({v, w} : Set (Fin 4))) '' ↑(Finset.univ.erase v) := by
        rintro e ⟨heE, hv⟩
        obtain ⟨a, b, hab, rfl⟩ := mem_witnessHypergraph_edgeSet.mp heE
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_image, Set.mem_sdiff,
          Set.mem_univ, Set.mem_singleton_iff, true_and]
        rcases hv with rfl | rfl
        · exact ⟨b, hab.symm, rfl⟩
        · exact ⟨a, hab, Set.pair_comm v a⟩
      have hcard := (Set.ncard_le_ncard hsub ((Finset.univ.erase v).finite_toSet.image _)).trans
        (Set.ncard_image_le (Finset.univ.erase v).finite_toSet)
      have herase : ((Finset.univ.erase v : Finset (Fin 4)) : Set (Fin 4)).ncard = 3 := by
        rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
      exact Hypergraph.degree_def witnessHypergraph v ▸ hcard.trans herase.le
    · intro v _
      have hsub : witnessHypergraph.neighborSet v ⊆
          ((Finset.univ.erase v : Finset (Fin 4)) : Set (Fin 4)) :=
        fun w ⟨hwv, _⟩ => by simp [hwv]
      have hcard := Set.ncard_le_ncard hsub (Finset.univ.erase v).finite_toSet
      have herase : ((Finset.univ.erase v : Finset (Fin 4)) : Set (Fin 4)).ncard = 3 := by
        rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
      exact hcard.trans herase.le
    · refine ⟨le_rfl, ?_⟩
      simp only [Φ, c, mul_one, Nat.cast_ofNat]
      have h910 : (1 - (1 / 10 : ℝ)) ^ (1 / (2 * (3 : ℝ))) = Real.exp (Real.log (9 / 10) / 6) := by
        rw [show (1 - (1 / 10 : ℝ)) = 9 / 10 by norm_num,
          show (1 / (2 * (3 : ℝ))) = 1 / 6 by norm_num,
          Real.rpow_def_of_pos (by norm_num), mul_one_div]
      have hlog1 : (-1 / 9 : ℝ) ≤ Real.log (9 / 10) := by
        have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9)
        have hinv : Real.log (9 / 10 : ℝ) = -Real.log (10 / 9) := by rw [← Real.log_inv]; norm_num
        linarith
      have hlog2 : (1 / 4 : ℝ) ≤ Real.log (1 + 1 / (3 : ℝ)) := by
        have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
        have hinv : Real.log (1 + 1 / (3 : ℝ)) = -Real.log (3 / 4) := by
          rw [← Real.log_inv]; norm_num
        linarith
      have hexp_ge : Real.log (9 / 10) / 6 + 1 ≤ Real.exp (Real.log (9 / 10) / 6) :=
        Real.add_one_le_exp _
      rw [h910]
      nlinarith

end NonVacuityWitness

end Papers.arxiv_2402_08232
