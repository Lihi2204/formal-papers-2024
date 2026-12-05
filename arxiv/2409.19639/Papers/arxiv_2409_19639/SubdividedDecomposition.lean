module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Lis, "Zeros of Planar Ising Models
   via Flat SU(2) Connections", arXiv:2409.19639, https://arxiv.org/abs/2409.19639, DOI:
   https://doi.org/10.1007/s00220-025-05516-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.KacWard.Formula
public import Papers.arxiv_2409_19639.PlanarDecomposition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subdivided Dual Graphs, Kac–Ward Weights, and Planar Decomposition Arm Angles

This module formalizes the `(2k + 3)`-edge subdivision `dualSubGraph Φ k` of the dual graph
`Φ.dualGraph` (with `k = 0` recovering the triple subdivision `dualDag Φ`), the corresponding
undirected and directed Livine–Bonzom Kac–Ward weights, even-subgraph partition invariance, and
piecewise-linear planar decompositions with their arm turning angles for `arXiv:2409.19639`
(*Zeros of Planar Ising Models via Flat SU(2) Connections* by Marcin Lis) under standard Lean
axioms:

1. **Subdivided dual graphs**: `dualDag` (`G^\dagger`), `dualSubGraph` (`G^{\dagger\dagger}(k)`),
   decidable adjacency instances, and the graph isomorphism `dualSubGraphZeroIso`.
2. **Subdivision weights and partition invariance**: `dualSubGraphUndirWeight`,
   `dualSubGraphDirWeight`, the factorization `dualSubGraphDirWeight_mul_symm`,
   `evenSubgraphPartition_dualSubGraph`, `evenSubgraphPartition_dualDag`, and
   `evenSubgraphPartition_eq_zero_iff_exists_dualSubGraph_fixed`.
3. **Subdivided planar decompositions and arm angles**: `SubdividedPlanarDecomposition`,
   `SingleEdgePlanarDecomposition`, `armVertex`, `armDart`, `alphaAngle`, strict turning-angle
   bounds `turningAngle_lt_pi_of_straightLinePlanar`, reversal antisymmetry
   `turningAngle_symm_swap_of_lt_pi` and `alphaAngle_symm`, and the planar-angle identity
   `exp_I_mul_betaAngle_sub_symm`.

## Source correspondence

* `3d.tex`, lines 316–331: planar decompositions, piecewise-linear
  connecting paths, the triple-subdivided dual graph `G^\dagger`, directed Kac–Ward weights, and
  reduction to a fixed vector of the Kac–Ward matrix.
* `3d.tex`, lines 370–378: arm turning angle `\alpha_{uu'}` and the
  exponential angle identity.
-/

public section

universe u w

namespace Papers.arxiv_2409_19639

open Matrix Real SimpleGraph

/-! ### 1. Subdivided dual graphs `dualDag` and `dualSubGraph` -/

section SubdividedGraphs

variable {V : Type u} {G : SimpleGraph V}

/-- The triple subdivision of the dual graph `Φ.dualGraph` on vertex set
`Φ.Face ⊕ Φ.dualGraph.Dart`. -/
def dualDag (Φ : G.SurfaceEmbedding.{u, w}) : SimpleGraph (Φ.Face ⊕ Φ.dualGraph.Dart) :=
  Φ.dualGraph.tripleSubdivision

theorem dualDag_def (Φ : G.SurfaceEmbedding.{u, w}) :
    dualDag Φ = Φ.dualGraph.tripleSubdivision := by rfl

@[simp, grind =]
theorem dualDag_adj (Φ : G.SurfaceEmbedding.{u, w}) (a b : Φ.Face ⊕ Φ.dualGraph.Dart) :
    (dualDag Φ).Adj a b ↔ Φ.dualGraph.tripleSubdivision.Adj a b := by rfl

/-- Decidable adjacency instance for `dualDag Φ`. -/
instance instDecidableRelDualDagAdj (Φ : G.SurfaceEmbedding.{u, w}) [DecidableEq Φ.Face] :
    DecidableRel (dualDag Φ).Adj :=
  fun a b ↦ decidable_of_iff (Φ.dualGraph.tripleSubdivision.Adj a b) (dualDag_adj Φ a b).symm

/-- The `(2k + 3)`-edge subdivision of `Φ.dualGraph`, replacing each dual edge `{u, u'}` with a
chain `u — (e, 0) — … — (e, k) — (e.symm, k) — … — (e.symm, 0) — u'`. -/
def dualSubGraph (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ) :
    SimpleGraph (Φ.Face ⊕ (Φ.dualGraph.Dart × Fin (k + 1))) where
  Adj
    | Sum.inl _, Sum.inl _ => False
    | Sum.inl u, Sum.inr (e, i) | Sum.inr (e, i), Sum.inl u => e.fst = u ∧ i.1 = 0
    | Sum.inr (e₁, i₁), Sum.inr (e₂, i₂) =>
        (e₁ = e₂ ∧ (i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1)) ∨
          (i₁.1 = k ∧ i₂.1 = k ∧ e₂ = e₁.symm)
  symm := ⟨by
    rintro (u | ⟨e₁, i₁⟩) (v | ⟨e₂, i₂⟩) h
    · exact h
    · exact h
    · exact h
    · rcases h with ⟨rfl, h1 | h2⟩ | ⟨h1, h2, rfl⟩
      · exact Or.inl ⟨rfl, Or.inr h1⟩
      · exact Or.inl ⟨rfl, Or.inl h2⟩
      · exact Or.inr ⟨h2, h1, (Dart.symm_symm e₁).symm⟩⟩
  loopless := ⟨by
    rintro (u | ⟨e, i⟩) h
    · exact h
    · rcases h with ⟨_, h1 | h1⟩ | ⟨_, _, hsym⟩
      · omega
      · omega
      · exact e.symm_ne hsym.symm⟩

theorem dualSubGraph_def (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ)
    (a b : Φ.Face ⊕ (Φ.dualGraph.Dart × Fin (k + 1))) :
    (dualSubGraph Φ k).Adj a b =
      match a, b with
      | Sum.inl _, Sum.inl _ => False
      | Sum.inl u, Sum.inr (e, i) | Sum.inr (e, i), Sum.inl u => e.fst = u ∧ i.1 = 0
      | Sum.inr (e₁, i₁), Sum.inr (e₂, i₂) =>
          (e₁ = e₂ ∧ (i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1)) ∨
            (i₁.1 = k ∧ i₂.1 = k ∧ e₂ = e₁.symm) := by rfl

@[simp, grind =]
theorem dualSubGraph_adj_inl_inl (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ) (u v : Φ.Face) :
    (dualSubGraph Φ k).Adj (Sum.inl u) (Sum.inl v) ↔ False := by rfl

@[simp, grind =]
theorem dualSubGraph_adj_inl_inr (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ) (u : Φ.Face)
    (e : Φ.dualGraph.Dart) (i : Fin (k + 1)) :
    (dualSubGraph Φ k).Adj (Sum.inl u) (Sum.inr (e, i)) ↔ e.fst = u ∧ i.1 = 0 := by rfl

@[simp, grind =]
theorem dualSubGraph_adj_inr_inl (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ) (e : Φ.dualGraph.Dart)
    (i : Fin (k + 1)) (u : Φ.Face) :
    (dualSubGraph Φ k).Adj (Sum.inr (e, i)) (Sum.inl u) ↔ e.fst = u ∧ i.1 = 0 := by rfl

@[simp, grind =]
theorem dualSubGraph_adj_inr_inr (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ)
    (e₁ : Φ.dualGraph.Dart) (i₁ : Fin (k + 1)) (e₂ : Φ.dualGraph.Dart) (i₂ : Fin (k + 1)) :
    (dualSubGraph Φ k).Adj (Sum.inr (e₁, i₁)) (Sum.inr (e₂, i₂)) ↔
      (e₁ = e₂ ∧ (i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1)) ∨
        (i₁.1 = k ∧ i₂.1 = k ∧ e₂ = e₁.symm) := by rfl

/-- Explicit characterization of adjacency in `dualSubGraph Φ k`. -/
theorem dualSubGraph_adj_iff (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ)
    (a b : Φ.Face ⊕ (Φ.dualGraph.Dart × Fin (k + 1))) :
    (dualSubGraph Φ k).Adj a b ↔
      (∃ u e i, a = Sum.inl u ∧ b = Sum.inr (e, i) ∧ e.fst = u ∧ i.1 = 0) ∨
      (∃ e i u, a = Sum.inr (e, i) ∧ b = Sum.inl u ∧ e.fst = u ∧ i.1 = 0) ∨
      (∃ e₁ i₁ e₂ i₂, a = Sum.inr (e₁, i₁) ∧ b = Sum.inr (e₂, i₂) ∧
        ((e₁ = e₂ ∧ (i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1)) ∨
          (i₁.1 = k ∧ i₂.1 = k ∧ e₂ = e₁.symm))) := by
  rcases a with u | ⟨e₁, i₁⟩ <;> rcases b with v | ⟨e₂, i₂⟩ <;> simp [eq_comm, and_comm]

/-- Decidable adjacency instance for `dualSubGraph Φ k`. -/
instance instDecidableRelDualSubGraphAdj (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ)
    [DecidableEq Φ.Face] : DecidableRel (dualSubGraph Φ k).Adj
  | Sum.inl _, Sum.inl _ => isFalse (dualSubGraph_adj_inl_inl Φ k _ _).mp
  | Sum.inl u, Sum.inr (e, i) =>
      decidable_of_iff (e.fst = u ∧ i.1 = 0) (dualSubGraph_adj_inl_inr Φ k u e i).symm
  | Sum.inr (e, i), Sum.inl u =>
      decidable_of_iff (e.fst = u ∧ i.1 = 0) (dualSubGraph_adj_inr_inl Φ k e i u).symm
  | Sum.inr (e₁, i₁), Sum.inr (e₂, i₂) =>
      decidable_of_iff
        ((e₁ = e₂ ∧ (i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1)) ∨
          (i₁.1 = k ∧ i₂.1 = k ∧ e₂ = e₁.symm))
        (dualSubGraph_adj_inr_inr Φ k e₁ i₁ e₂ i₂).symm

/-- Canonical graph isomorphism `dualSubGraph Φ 0 ≃g dualDag Φ`. -/
def dualSubGraphZeroIso (Φ : G.SurfaceEmbedding.{u, w}) : dualSubGraph Φ 0 ≃g dualDag Φ where
  toFun
    | Sum.inl u => Sum.inl u
    | Sum.inr (e, _) => Sum.inr e
  invFun
    | Sum.inl u => Sum.inl u
    | Sum.inr e => Sum.inr (e, 0)
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr (_, i) => by fin_cases i; rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl
  map_rel_iff' := by
    rintro (u | ⟨e₁, i₁⟩) (v | ⟨e₂, i₂⟩)
    · simp
    · fin_cases i₂; simp
    · fin_cases i₁; simp
    · fin_cases i₁; fin_cases i₂; simp

@[simp, grind =]
theorem dualSubGraphZeroIso_apply_inl (Φ : G.SurfaceEmbedding.{u, w}) (u : Φ.Face) :
    dualSubGraphZeroIso Φ (Sum.inl u) = Sum.inl u := by rfl

@[simp, grind =]
theorem dualSubGraphZeroIso_apply_inr (Φ : G.SurfaceEmbedding.{u, w}) (e : Φ.dualGraph.Dart)
    (i : Fin 1) : dualSubGraphZeroIso Φ (Sum.inr (e, i)) = Sum.inr e := by rfl

@[simp, grind =]
theorem dualSubGraphZeroIso_symm_apply_inl (Φ : G.SurfaceEmbedding.{u, w}) (u : Φ.Face) :
    (dualSubGraphZeroIso Φ).symm (Sum.inl u) = Sum.inl u := by rfl

@[simp, grind =]
theorem dualSubGraphZeroIso_symm_apply_inr (Φ : G.SurfaceEmbedding.{u, w})
    (e : Φ.dualGraph.Dart) :
    (dualSubGraphZeroIso Φ).symm (Sum.inr e) = Sum.inr (e, 0) := by rfl

end SubdividedGraphs

/-! ### 2. Subdivision weights and even-subgraph partition invariance -/

section SubdivisionWeights

variable {V : Type u} {G : SimpleGraph V}

private noncomputable def dualSubGraphUndirWeightPair (Φ : G.SurfaceEmbedding.{u, w})
    (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual)
    (x : V → Fin 3 → ℝ) (n : Φ.Face → Fin 3 → ℝ) (k : ℕ)
    (a b : Φ.Face ⊕ (Φ.dualGraph.Dart × Fin (k + 1))) : ℂ :=
  match a, b with
  | Sum.inl _, Sum.inl _ => 0
  | Sum.inl u, Sum.inr (e, i) | Sum.inr (e, i), Sum.inl u =>
      @ite ℂ (e.fst = u ∧ i.1 = 0) (Classical.propDecidable _)
        ((√(Real.tan (oppositeFaceAngle Φ htri ho hsd x e / 2)) : ℝ) : ℂ) 0
  | Sum.inr (e₁, i₁), Sum.inr (e₂, i₂) =>
      @ite ℂ (e₁ = e₂ ∧ (i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1)) (Classical.propDecidable _) 1
        (@ite ℂ (i₁.1 = k ∧ i₂.1 = k ∧ e₂ = e₁.symm) (Classical.propDecidable _)
          (Complex.exp (Complex.I *
            (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e₁ : ℂ) / 2))
          0)

private theorem dualSubGraphUndirWeightPair_symm (Φ : G.SurfaceEmbedding.{u, w})
    (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual)
    (x : V → Fin 3 → ℝ) (n : Φ.Face → Fin 3 → ℝ) (k : ℕ)
    (a b : Φ.Face ⊕ (Φ.dualGraph.Dart × Fin (k + 1))) :
    dualSubGraphUndirWeightPair Φ htri ho hsd x n k a b =
      dualSubGraphUndirWeightPair Φ htri ho hsd x n k b a := by
  classical
  rcases a with u | ⟨e₁, i₁⟩ <;> rcases b with v | ⟨e₂, i₂⟩
  · rfl
  · rfl
  · rfl
  · dsimp only [dualSubGraphUndirWeightPair]
    by_cases h1 : e₁ = e₂ ∧ (i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1)
    · have h1' : e₂ = e₁ ∧ (i₂.1 + 1 = i₁.1 ∨ i₁.1 + 1 = i₂.1) := ⟨h1.1.symm, h1.2.symm⟩
      rw [ite_eq_left h1, ite_eq_left h1']
    · have h1' : ¬ (e₂ = e₁ ∧ (i₂.1 + 1 = i₁.1 ∨ i₁.1 + 1 = i₂.1)) :=
        fun h ↦ h1 ⟨h.1.symm, h.2.symm⟩
      rw [ite_eq_right h1, ite_eq_right h1']
      by_cases h2 : i₁.1 = k ∧ i₂.1 = k ∧ e₂ = e₁.symm
      · have h2' : i₂.1 = k ∧ i₁.1 = k ∧ e₁ = e₂.symm :=
          ⟨h2.2.1, h2.1, by rw [h2.2.2, Dart.symm_symm]⟩
        rw [ite_eq_left h2, ite_eq_left h2', h2.2.2, dihedralAngle_symm]
      · have h2' : ¬ (i₂.1 = k ∧ i₁.1 = k ∧ e₁ = e₂.symm) :=
          fun h ↦ h2 ⟨h.2.1, h.1, by rw [h.2.2, Dart.symm_symm]⟩
        rw [ite_eq_right h2, ite_eq_right h2']

/-- Undirected Ising edge weights on `dualSubGraph Φ k`: `√tan(φ_e / 2)` on spoke edges, `1` on
interior arm edges, `exp(i ϑ_e / 2)` on middle bridge edges, and `0` on non-edges. -/
noncomputable def dualSubGraphUndirWeight (Φ : G.SurfaceEmbedding.{u, w})
    (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual)
    (x : V → Fin 3 → ℝ) (n : Φ.Face → Fin 3 → ℝ) (k : ℕ) :
    Sym2 (Φ.Face ⊕ (Φ.dualGraph.Dart × Fin (k + 1))) → ℂ :=
  Sym2.lift ⟨dualSubGraphUndirWeightPair Φ htri ho hsd x n k,
    dualSubGraphUndirWeightPair_symm Φ htri ho hsd x n k⟩

theorem dualSubGraphUndirWeight_def (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ)
    (n : Φ.Face → Fin 3 → ℝ) (k : ℕ) (a b : Φ.Face ⊕ (Φ.dualGraph.Dart × Fin (k + 1))) :
    dualSubGraphUndirWeight Φ htri ho hsd x n k s(a, b) =
      match a, b with
      | Sum.inl _, Sum.inl _ => 0
      | Sum.inl u, Sum.inr (e, i) | Sum.inr (e, i), Sum.inl u =>
          @ite ℂ (e.fst = u ∧ i.1 = 0) (Classical.propDecidable _)
            ((√(Real.tan (oppositeFaceAngle Φ htri ho hsd x e / 2)) : ℝ) : ℂ) 0
      | Sum.inr (e₁, i₁), Sum.inr (e₂, i₂) =>
          @ite ℂ (e₁ = e₂ ∧ (i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1)) (Classical.propDecidable _) 1
            (@ite ℂ (i₁.1 = k ∧ i₂.1 = k ∧ e₂ = e₁.symm) (Classical.propDecidable _)
              (Complex.exp (Complex.I *
                (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e₁ : ℂ) / 2))
              0) := by
  rfl

@[simp, grind =]
theorem dualSubGraphUndirWeight_spoke (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ)
    (n : Φ.Face → Fin 3 → ℝ) (k : ℕ) (e : Φ.dualGraph.Dart) :
    dualSubGraphUndirWeight Φ htri ho hsd x n k s(Sum.inl e.fst, Sum.inr (e, 0)) =
      ((√(Real.tan (oppositeFaceAngle Φ htri ho hsd x e / 2)) : ℝ) : ℂ) := by
  rw [dualSubGraphUndirWeight_def]
  exact ite_eq_left ⟨rfl, rfl⟩

@[simp, grind =]
theorem dualSubGraphUndirWeight_arm (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ)
    (n : Φ.Face → Fin 3 → ℝ) (k : ℕ) (e : Φ.dualGraph.Dart) {i j : Fin (k + 1)}
    (hij : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
    dualSubGraphUndirWeight Φ htri ho hsd x n k s(Sum.inr (e, i), Sum.inr (e, j)) = 1 := by
  rw [dualSubGraphUndirWeight_def]
  exact ite_eq_left ⟨rfl, hij⟩

@[simp, grind =]
theorem dualSubGraphUndirWeight_bridge (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ)
    (n : Φ.Face → Fin 3 → ℝ) (k : ℕ) (e : Φ.dualGraph.Dart) :
    dualSubGraphUndirWeight Φ htri ho hsd x n k
        s(Sum.inr (e, Fin.last k), Sum.inr (e.symm, Fin.last k)) =
      Complex.exp (Complex.I *
        (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e : ℂ) / 2) := by
  rw [dualSubGraphUndirWeight_def]
  dsimp only
  have h1 : ¬ (e = e.symm ∧
      ((Fin.last k).1 + 1 = (Fin.last k).1 ∨ (Fin.last k).1 + 1 = (Fin.last k).1)) :=
    fun h ↦ e.symm_ne h.1.symm
  rw [ite_eq_right h1, ite_eq_left ⟨rfl, rfl, rfl⟩]

/-- Directed Kac–Ward weights on darts of `dualSubGraph Φ k` factoring `dualSubGraphUndirWeight`. -/
noncomputable def dualSubGraphDirWeight (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ)
    (n : Φ.Face → Fin 3 → ℝ) (k : ℕ) (d : (dualSubGraph Φ k).Dart) : ℂ :=
  match d.fst, d.snd with
  | Sum.inl _, Sum.inr (e, _) =>
      ((√(Real.tan (oppositeFaceAngle Φ htri ho hsd x e / 2)) : ℝ) : ℂ)
  | Sum.inr _, Sum.inl _ => 1
  | Sum.inr (e₁, _), Sum.inr (e₂, _) =>
      @ite ℂ (e₁ = e₂) (Classical.propDecidable _) 1
        (Complex.exp (Complex.I *
          (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e₁ : ℂ) / 4))
  | Sum.inl _, Sum.inl _ => 0

theorem dualSubGraphDirWeight_def (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ)
    (n : Φ.Face → Fin 3 → ℝ) (k : ℕ) (d : (dualSubGraph Φ k).Dart) :
    dualSubGraphDirWeight Φ htri ho hsd x n k d =
      match d.fst, d.snd with
      | Sum.inl _, Sum.inr (e, _) =>
          ((√(Real.tan (oppositeFaceAngle Φ htri ho hsd x e / 2)) : ℝ) : ℂ)
      | Sum.inr _, Sum.inl _ => 1
      | Sum.inr (e₁, _), Sum.inr (e₂, _) =>
          @ite ℂ (e₁ = e₂) (Classical.propDecidable _) 1
            (Complex.exp (Complex.I *
              (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e₁ : ℂ) / 4))
      | Sum.inl _, Sum.inl _ => 0 := by rfl

@[simp]
theorem dualSubGraphDirWeight_inl_inr (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ)
    (n : Φ.Face → Fin 3 → ℝ) (k : ℕ) (u : Φ.Face) (e : Φ.dualGraph.Dart) (i : Fin (k + 1))
    (h : (dualSubGraph Φ k).Adj (Sum.inl u) (Sum.inr (e, i))) :
    dualSubGraphDirWeight Φ htri ho hsd x n k ⟨(Sum.inl u, Sum.inr (e, i)), h⟩ =
      ((√(Real.tan (oppositeFaceAngle Φ htri ho hsd x e / 2)) : ℝ) : ℂ) := by rfl

@[simp]
theorem dualSubGraphDirWeight_inr_inl (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ)
    (n : Φ.Face → Fin 3 → ℝ) (k : ℕ) (e : Φ.dualGraph.Dart) (i : Fin (k + 1)) (u : Φ.Face)
    (h : (dualSubGraph Φ k).Adj (Sum.inr (e, i)) (Sum.inl u)) :
    dualSubGraphDirWeight Φ htri ho hsd x n k ⟨(Sum.inr (e, i), Sum.inl u), h⟩ = 1 := by rfl

@[simp]
theorem dualSubGraphDirWeight_inr_inr (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ)
    (n : Φ.Face → Fin 3 → ℝ) (k : ℕ) (e₁ : Φ.dualGraph.Dart) (i₁ : Fin (k + 1))
    (e₂ : Φ.dualGraph.Dart) (i₂ : Fin (k + 1))
    (h : (dualSubGraph Φ k).Adj (Sum.inr (e₁, i₁)) (Sum.inr (e₂, i₂))) :
    dualSubGraphDirWeight Φ htri ho hsd x n k ⟨(Sum.inr (e₁, i₁), Sum.inr (e₂, i₂)), h⟩ =
      @ite ℂ (e₁ = e₂) (Classical.propDecidable _) 1
        (Complex.exp (Complex.I *
          (dihedralAngle Φ (Φ.isTriangulation_iff.mp htri).1 ho hsd x n e₁ : ℂ) / 4)) := by rfl

@[simp]
theorem dualSubGraphDirWeight_inl_inl (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ)
    (n : Φ.Face → Fin 3 → ℝ) (k : ℕ) (u v : Φ.Face)
    (h : (dualSubGraph Φ k).Adj (Sum.inl u) (Sum.inl v)) :
    dualSubGraphDirWeight Φ htri ho hsd x n k ⟨(Sum.inl u, Sum.inl v), h⟩ = 0 := by rfl

/-- The directed Kac–Ward weights on `dualSubGraph Φ k` multiply to `dualSubGraphUndirWeight` on
every undirected edge. -/
theorem dualSubGraphDirWeight_mul_symm (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ)
    (n : Φ.Face → Fin 3 → ℝ) (k : ℕ) (d : (dualSubGraph Φ k).Dart) :
    dualSubGraphDirWeight Φ htri ho hsd x n k d *
        dualSubGraphDirWeight Φ htri ho hsd x n k d.symm =
      dualSubGraphUndirWeight Φ htri ho hsd x n k d.edge := by
  rcases d with ⟨⟨a, b⟩, hadj⟩
  rcases a with u | ⟨e₁, i₁⟩ <;> rcases b with v | ⟨e₂, i₂⟩
  · exact ((dualSubGraph_adj_inl_inl Φ k u v).mp hadj).elim
  · obtain ⟨rfl, hi0⟩ := (dualSubGraph_adj_inl_inr Φ k u e₂ i₂).mp hadj
    have hi : i₂ = 0 := Fin.ext hi0
    subst hi
    change dualSubGraphDirWeight Φ htri ho hsd x n k ⟨(Sum.inl e₂.fst, Sum.inr (e₂, 0)), hadj⟩ *
        dualSubGraphDirWeight Φ htri ho hsd x n k ⟨(Sum.inr (e₂, 0), Sum.inl e₂.fst), hadj.symm⟩ =
      dualSubGraphUndirWeight Φ htri ho hsd x n k s(Sum.inl e₂.fst, Sum.inr (e₂, 0))
    simp
  · obtain ⟨rfl, hi0⟩ := (dualSubGraph_adj_inr_inl Φ k e₁ i₁ v).mp hadj
    have hi : i₁ = 0 := Fin.ext hi0
    subst hi
    change dualSubGraphDirWeight Φ htri ho hsd x n k ⟨(Sum.inr (e₁, 0), Sum.inl e₁.fst), hadj⟩ *
        dualSubGraphDirWeight Φ htri ho hsd x n k ⟨(Sum.inl e₁.fst, Sum.inr (e₁, 0)), hadj.symm⟩ =
      dualSubGraphUndirWeight Φ htri ho hsd x n k s(Sum.inr (e₁, 0), Sum.inl e₁.fst)
    rw [Sym2.eq_swap]; simp
  · rcases (dualSubGraph_adj_inr_inr Φ k e₁ i₁ e₂ i₂).mp hadj with ⟨rfl, hij⟩ | ⟨h1, h2, rfl⟩
    · change dualSubGraphDirWeight Φ htri ho hsd x n k
          ⟨(Sum.inr (e₁, i₁), Sum.inr (e₁, i₂)), hadj⟩ *
        dualSubGraphDirWeight Φ htri ho hsd x n k
          ⟨(Sum.inr (e₁, i₂), Sum.inr (e₁, i₁)), hadj.symm⟩ =
        dualSubGraphUndirWeight Φ htri ho hsd x n k s(Sum.inr (e₁, i₁), Sum.inr (e₁, i₂))
      rw [dualSubGraphDirWeight_inr_inr, dualSubGraphDirWeight_inr_inr,
        dualSubGraphUndirWeight_arm Φ htri ho hsd x n k e₁ hij]
      simp
    · have hi1 : i₁ = Fin.last k := Fin.ext h1
      have hi2 : i₂ = Fin.last k := Fin.ext h2
      subst hi1; subst hi2
      change dualSubGraphDirWeight Φ htri ho hsd x n k
          ⟨(Sum.inr (e₁, Fin.last k), Sum.inr (e₁.symm, Fin.last k)), hadj⟩ *
        dualSubGraphDirWeight Φ htri ho hsd x n k
          ⟨(Sum.inr (e₁.symm, Fin.last k), Sum.inr (e₁, Fin.last k)), hadj.symm⟩ =
        dualSubGraphUndirWeight Φ htri ho hsd x n k
          s(Sum.inr (e₁, Fin.last k), Sum.inr (e₁.symm, Fin.last k))
      rw [dualSubGraphDirWeight_inr_inr, dualSubGraphDirWeight_inr_inr,
        dualSubGraphUndirWeight_bridge,
        ite_eq_right e₁.symm_ne.symm, ite_eq_right e₁.symm_ne,
        dihedralAngle_symm, ← Complex.exp_add]
      congr 1; ring

section SubLift

private def halfEdge (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ) (e : Φ.dualGraph.Dart)
    (r : Fin (k + 2)) : Sym2 (Φ.Face ⊕ (Φ.dualGraph.Dart × Fin (k + 1))) :=
  if _ : r.1 = 0 then s(Sum.inl e.fst, Sum.inr (e, 0))
  else if _ : r.1 = k + 1 then s(Sum.inr (e, Fin.last k), Sum.inr (e.symm, Fin.last k))
  else s(Sum.inr (e, ⟨r.1 - 1, by omega⟩), Sum.inr (e, ⟨r.1, by omega⟩))

private theorem halfEdge_zero (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ) (e : Φ.dualGraph.Dart) :
    halfEdge Φ k e 0 = s(Sum.inl e.fst, Sum.inr (e, 0)) := by
  simp [halfEdge]

private theorem halfEdge_last (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ) (e : Φ.dualGraph.Dart) :
    halfEdge Φ k e (Fin.last (k + 1)) =
      s(Sum.inr (e, Fin.last k), Sum.inr (e.symm, Fin.last k)) := by
  simp [halfEdge]

private theorem halfEdge_of_ne (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ) (e : Φ.dualGraph.Dart)
    {r : Fin (k + 2)} (hr0 : r.1 ≠ 0) (hrk : r.1 ≠ k + 1) :
    halfEdge Φ k e r =
      s(Sum.inr (e, ⟨r.1 - 1, by omega⟩), Sum.inr (e, ⟨r.1, by omega⟩)) := by
  unfold halfEdge
  rw [dite_eq_right (fun h ↦ (hr0 h).elim), dite_eq_right (fun h ↦ (hrk h).elim)]

private theorem halfEdge_mem_edgeSet (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ)
    (e : Φ.dualGraph.Dart) (r : Fin (k + 2)) :
    halfEdge Φ k e r ∈ (dualSubGraph Φ k).edgeSet := by
  by_cases h0 : r.1 = 0
  · rw [show r = 0 from Fin.ext h0, halfEdge_zero]; simp
  · by_cases hk : r.1 = k + 1
    · rw [show r = Fin.last (k + 1) from Fin.ext hk, halfEdge_last]; simp
    · have hr := r.isLt
      rw [halfEdge_of_ne Φ k e h0 hk, mem_edgeSet, dualSubGraph_adj_inr_inr]
      left; exact ⟨rfl, Or.inl (by dsimp only; omega)⟩

private theorem inr_mem_halfEdge_left (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ)
    (e : Φ.dualGraph.Dart) (i : Fin (k + 1)) :
    Sum.inr (e, i) ∈ halfEdge Φ k e ⟨i.1, by omega⟩ := by
  by_cases hi : i.1 = 0
  · rw [show (⟨i.1, by omega⟩ : Fin (k + 2)) = 0 from Fin.ext hi, halfEdge_zero,
      show i = 0 from Fin.ext hi]
    exact Sym2.mem_mk_right _ _
  · have hilt := i.isLt
    rw [halfEdge_of_ne Φ k e (by dsimp; omega) (by dsimp; omega)]
    rw [show (⟨(⟨i.1, by omega⟩ : Fin (k + 2)).1, by omega⟩ : Fin (k + 1)) = i from Fin.ext rfl]
    exact Sym2.mem_mk_right _ _

private theorem inr_mem_halfEdge_right (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ)
    (e : Φ.dualGraph.Dart) (i : Fin (k + 1)) :
    Sum.inr (e, i) ∈ halfEdge Φ k e ⟨i.1 + 1, by omega⟩ := by
  by_cases hi : i.1 = k
  · rw [show (⟨i.1 + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) from Fin.ext (by simp [hi]),
      halfEdge_last, show i = Fin.last k from Fin.ext hi]
    exact Sym2.mem_mk_left _ _
  · have hilt := i.isLt
    rw [halfEdge_of_ne Φ k e (by dsimp; omega) (by dsimp; omega)]
    rw [show (⟨(⟨i.1 + 1, by omega⟩ : Fin (k + 2)).1 - 1, by omega⟩ : Fin (k + 1)) = i from
      Fin.ext (by simp)]
    exact Sym2.mem_mk_left _ _

private theorem halfEdge_eq_iff (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ)
    (e₁ e₂ : Φ.dualGraph.Dart) (r₁ r₂ : Fin (k + 2)) :
    halfEdge Φ k e₁ r₁ = halfEdge Φ k e₂ r₂ ↔
      (e₁ = e₂ ∧ r₁ = r₂) ∨ (r₁ = Fin.last (k + 1) ∧ r₂ = Fin.last (k + 1) ∧ e₂ = e₁.symm) := by
  constructor
  · intro h
    have hr1lt := r₁.isLt
    have hr2lt := r₂.isLt
    by_cases h0₁ : r₁.1 = 0
    · rw [show r₁ = 0 from Fin.ext h0₁, halfEdge_zero] at h
      by_cases h0₂ : r₂.1 = 0
      · rw [show r₂ = 0 from Fin.ext h0₂, halfEdge_zero, Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inl ⟨congrArg Prod.fst (Sum.inr.inj h2), Fin.ext (by omega)⟩
        · cases h1
      · by_cases hk₂ : r₂.1 = k + 1
        · rw [show r₂ = Fin.last (k + 1) from Fin.ext hk₂, halfEdge_last, Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
        · rw [halfEdge_of_ne Φ k e₂ h0₂ hk₂, Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    · by_cases hk₁ : r₁.1 = k + 1
      · rw [show r₁ = Fin.last (k + 1) from Fin.ext hk₁, halfEdge_last] at h
        by_cases h0₂ : r₂.1 = 0
        · rw [show r₂ = 0 from Fin.ext h0₂, halfEdge_zero, Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [cases h1; cases h2]
        · by_cases hk₂ : r₂.1 = k + 1
          · rw [show r₂ = Fin.last (k + 1) from Fin.ext hk₂, halfEdge_last, Sym2.eq_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inl ⟨congrArg Prod.fst (Sum.inr.inj h1), Fin.ext (by omega)⟩
            · exact Or.inr ⟨Fin.ext hk₁, Fin.ext hk₂,
                (Dart.symm_symm e₂).symm.trans
                  (congrArg (fun p : Φ.dualGraph.Dart × Fin (k + 1) ↦ p.1.symm)
                    (Sum.inr.inj h1)).symm⟩
          · rw [halfEdge_of_ne Φ k e₂ h0₂ hk₂, Sym2.eq_iff] at h
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have he1 : e₁ = e₂ := congrArg Prod.fst (Sum.inr.inj h1)
              have he2 : e₁.symm = e₂ := congrArg Prod.fst (Sum.inr.inj h2)
              exact (e₁.symm_ne (he2.trans he1.symm)).elim
            · have he1 : e₁ = e₂ := congrArg Prod.fst (Sum.inr.inj h1)
              have he2 : e₁.symm = e₂ := congrArg Prod.fst (Sum.inr.inj h2)
              exact (e₁.symm_ne (he2.trans he1.symm)).elim
      · rw [halfEdge_of_ne Φ k e₁ h0₁ hk₁] at h
        by_cases h0₂ : r₂.1 = 0
        · rw [show r₂ = 0 from Fin.ext h0₂, halfEdge_zero, Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [cases h1; cases h2]
        · by_cases hk₂ : r₂.1 = k + 1
          · rw [show r₂ = Fin.last (k + 1) from Fin.ext hk₂, halfEdge_last, Sym2.eq_iff] at h
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have he1 : e₁ = e₂ := congrArg Prod.fst (Sum.inr.inj h1)
              have he2 : e₁ = e₂.symm := congrArg Prod.fst (Sum.inr.inj h2)
              exact (e₂.symm_ne (he2.symm.trans he1)).elim
            · have he1 : e₁ = e₂.symm := congrArg Prod.fst (Sum.inr.inj h1)
              have he2 : e₁ = e₂ := congrArg Prod.fst (Sum.inr.inj h2)
              exact (e₂.symm_ne (he1.symm.trans he2)).elim
          · rw [halfEdge_of_ne Φ k e₂ h0₂ hk₂, Sym2.eq_iff] at h
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have he : e₁ = e₂ := congrArg Prod.fst (Sum.inr.inj h1)
              have hr : r₁.1 = r₂.1 :=
                congrArg (fun p : Φ.dualGraph.Dart × Fin (k + 1) ↦ p.2.1) (Sum.inr.inj h2)
              exact Or.inl ⟨he, Fin.ext hr⟩
            · have hr1 : r₁.1 - 1 = r₂.1 :=
                congrArg (fun p : Φ.dualGraph.Dart × Fin (k + 1) ↦ p.2.1) (Sum.inr.inj h1)
              have hr2 : r₁.1 = r₂.1 - 1 :=
                congrArg (fun p : Φ.dualGraph.Dart × Fin (k + 1) ↦ p.2.1) (Sum.inr.inj h2)
              omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · rfl
    · rw [halfEdge_last, halfEdge_last, Dart.symm_symm, Sym2.eq_swap]

private theorem halfEdge_left_ne_right (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ)
    (e : Φ.dualGraph.Dart) (i : Fin (k + 1)) :
    halfEdge Φ k e ⟨i.1, by omega⟩ ≠ halfEdge Φ k e ⟨i.1 + 1, by omega⟩ := by
  intro h
  rcases (halfEdge_eq_iff Φ k e e _ _).mp h with ⟨_, hr⟩ | ⟨hr, _, _⟩
  · have hval := congrArg Fin.val hr
    dsimp only at hval; omega
  · have hval := congrArg Fin.val hr
    simp only [Fin.val_last] at hval; omega

private theorem adj_eq_halfEdge (Φ : G.SurfaceEmbedding.{u, w}) (k : ℕ)
    {a b : Φ.Face ⊕ (Φ.dualGraph.Dart × Fin (k + 1))} (hadj : (dualSubGraph Φ k).Adj a b) :
    ∃ (e : Φ.dualGraph.Dart) (r : Fin (k + 2)), s(a, b) = halfEdge Φ k e r := by
  rcases a with u | ⟨e₁, i₁⟩ <;> rcases b with v | ⟨e₂, i₂⟩
  · exact ((dualSubGraph_adj_inl_inl Φ k u v).mp hadj).elim
  · obtain ⟨rfl, hi0⟩ := (dualSubGraph_adj_inl_inr Φ k u e₂ i₂).mp hadj
    exact ⟨e₂, 0, by rw [halfEdge_zero, show i₂ = 0 from Fin.ext hi0]⟩
  · obtain ⟨rfl, hi0⟩ := (dualSubGraph_adj_inr_inl Φ k e₁ i₁ v).mp hadj
    exact ⟨e₁, 0, by rw [halfEdge_zero, show i₁ = 0 from Fin.ext hi0, Sym2.eq_swap]⟩
  · have hi1 := i₁.isLt; have hi2 := i₂.isLt
    rcases (dualSubGraph_adj_inr_inr Φ k e₁ i₁ e₂ i₂).mp hadj with ⟨rfl, h1 | h2⟩ | ⟨h1, h2, rfl⟩
    · refine ⟨e₁, ⟨i₂.1, by omega⟩, ?_⟩
      rw [halfEdge_of_ne Φ k e₁ (by dsimp; omega) (by dsimp; omega)]
      congr 1; exact congrArg (fun j ↦ Sum.inr (e₁, j)) (Fin.ext (by dsimp; omega))
    · refine ⟨e₁, ⟨i₁.1, by omega⟩, ?_⟩
      rw [halfEdge_of_ne Φ k e₁ (by dsimp; omega) (by dsimp; omega), Sym2.eq_swap]
      congr 1; exact congrArg (fun j ↦ Sum.inr (e₁, j)) (Fin.ext (by dsimp; omega))
    · exact ⟨e₁, Fin.last (k + 1), by
        rw [halfEdge_last, show i₁ = Fin.last k from Fin.ext h1,
          show i₂ = Fin.last k from Fin.ext h2]⟩

private def subLift (Φ : G.SurfaceEmbedding.{u, w}) [Fintype Φ.Face] [DecidableEq Φ.Face]
    [DecidableRel Φ.dualGraph.Adj] (k : ℕ) (ω : Finset (Sym2 Φ.Face)) :
    Finset (Sym2 (Φ.Face ⊕ (Φ.dualGraph.Dart × Fin (k + 1)))) :=
  (Finset.univ.filter fun p : Φ.dualGraph.Dart × Fin (k + 2) ↦ p.1.edge ∈ ω).image
    (fun p ↦ halfEdge Φ k p.1 p.2)

private def subUnlift (Φ : G.SurfaceEmbedding.{u, w}) [Fintype Φ.Face] [DecidableEq Φ.Face]
    [DecidableRel Φ.dualGraph.Adj] (k : ℕ)
    (ω' : Finset (Sym2 (Φ.Face ⊕ (Φ.dualGraph.Dart × Fin (k + 1))))) :
    Finset (Sym2 Φ.Face) :=
  (Finset.univ.filter fun e : Φ.dualGraph.Dart ↦
    halfEdge Φ k e (Fin.last (k + 1)) ∈ ω').image Dart.edge

private theorem mem_subLift_halfEdge (Φ : G.SurfaceEmbedding.{u, w}) [Fintype Φ.Face]
    [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj] (k : ℕ)
    (ω : Finset (Sym2 Φ.Face)) (e : Φ.dualGraph.Dart) (r : Fin (k + 2)) :
    halfEdge Φ k e r ∈ subLift Φ k ω ↔ e.edge ∈ ω := by
  simp only [subLift, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]
  refine ⟨?_, fun h ↦ ⟨e, r, h, rfl⟩⟩
  rintro ⟨e', r', he', heq⟩
  rcases (halfEdge_eq_iff Φ k e' e r' r).mp heq with ⟨rfl, rfl⟩ | ⟨-, -, rfl⟩
  · exact he'
  · simpa using he'

private theorem inr_incident_subset (Φ : G.SurfaceEmbedding.{u, w}) [Fintype Φ.Face]
    [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj] (k : ℕ)
    {ω' : Finset (Sym2 (Φ.Face ⊕ (Φ.dualGraph.Dart × Fin (k + 1))))}
    (hsub : ω' ⊆ (dualSubGraph Φ k).edgeFinset) (e : Φ.dualGraph.Dart) (i : Fin (k + 1)) :
    ω'.filter (Sum.inr (e, i) ∈ ·) ⊆
      {halfEdge Φ k e ⟨i.1, by omega⟩, halfEdge Φ k e ⟨i.1 + 1, by omega⟩} := by
  intro s hs
  obtain ⟨hsω, hmem⟩ := Finset.mem_filter.mp hs
  obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hmem
  have hadj : (dualSubGraph Φ k).Adj (Sum.inr (e, i)) x :=
    (dualSubGraph Φ k).mem_edgeFinset.mp (hsub hsω)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hi := i.isLt
  rcases x with u | ⟨e', i'⟩
  · obtain ⟨rfl, hi0⟩ := (dualSubGraph_adj_inr_inl Φ k e i u).mp hadj
    left
    rw [show (⟨i.1, by omega⟩ : Fin (k + 2)) = 0 from Fin.ext hi0, halfEdge_zero,
      show i = 0 from Fin.ext hi0, Sym2.eq_swap]
  · have hi' := i'.isLt
    rcases (dualSubGraph_adj_inr_inr Φ k e i e' i').mp hadj with ⟨rfl, h1 | h2⟩ | ⟨h1, h2, rfl⟩
    · right
      rw [halfEdge_of_ne Φ k e (by dsimp; omega) (by dsimp; omega)]
      have heq1 : (⟨(⟨i.1 + 1, by omega⟩ : Fin (k + 2)).1 - 1, by omega⟩ : Fin (k + 1)) = i :=
        Fin.ext (by simp)
      have heq2 : (⟨(⟨i.1 + 1, by omega⟩ : Fin (k + 2)).1, by dsimp; omega⟩ : Fin (k + 1)) = i' :=
        Fin.ext h1
      rw [heq1, heq2]
    · left
      rw [halfEdge_of_ne Φ k e (by dsimp; omega) (by dsimp; omega), Sym2.eq_swap]
      have heq1 : (⟨(⟨i.1, by omega⟩ : Fin (k + 2)).1 - 1, by omega⟩ : Fin (k + 1)) = i' :=
        Fin.ext (show i.1 - 1 = i'.1 by omega)
      have heq2 : (⟨(⟨i.1, by omega⟩ : Fin (k + 2)).1, by omega⟩ : Fin (k + 1)) = i :=
        Fin.ext rfl
      rw [heq1, heq2]
    · right
      rw [show (⟨i.1 + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) from Fin.ext (by simp [h1]),
        halfEdge_last, show i = Fin.last k from Fin.ext h1, show i' = Fin.last k from Fin.ext h2]

private theorem subLift_filter_inr (Φ : G.SurfaceEmbedding.{u, w}) [Fintype Φ.Face]
    [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj] (k : ℕ)
    (ω : Finset (Sym2 Φ.Face)) (e : Φ.dualGraph.Dart) (i : Fin (k + 1)) :
    (subLift Φ k ω).filter (Sum.inr (e, i) ∈ ·) =
      if e.edge ∈ ω then
        {halfEdge Φ k e ⟨i.1, by omega⟩, halfEdge Φ k e ⟨i.1 + 1, by omega⟩}
      else ∅ := by
  have hsub : subLift Φ k ω ⊆ (dualSubGraph Φ k).edgeFinset := by
    intro s hs
    simp only [subLift, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.exists] at hs
    rcases hs with ⟨e', r', _, rfl⟩
    exact (dualSubGraph Φ k).mem_edgeFinset.mpr (halfEdge_mem_edgeSet Φ k e' r')
  have hinc := inr_incident_subset Φ k hsub e i
  ext s
  split_ifs with he
  · constructor
    · exact fun hs ↦ hinc hs
    · intro hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact Finset.mem_filter.mpr
          ⟨(mem_subLift_halfEdge Φ k ω e _).mpr he, inr_mem_halfEdge_left Φ k e i⟩
      · exact Finset.mem_filter.mpr
          ⟨(mem_subLift_halfEdge Φ k ω e _).mpr he, inr_mem_halfEdge_right Φ k e i⟩
  · simp only [Finset.notMem_empty, iff_false]
    intro hs
    have hmem := hinc hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact he ((mem_subLift_halfEdge Φ k ω e _).mp (Finset.mem_filter.mp hs).1)
    · exact he ((mem_subLift_halfEdge Φ k ω e _).mp (Finset.mem_filter.mp hs).1)

private theorem subLift_filter_inl_card (Φ : G.SurfaceEmbedding.{u, w}) [Fintype Φ.Face]
    [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj] (k : ℕ)
    {ω : Finset (Sym2 Φ.Face)} (hω : ω ⊆ Φ.dualGraph.edgeFinset) (u : Φ.Face) :
    ((subLift Φ k ω).filter (Sum.inl u ∈ ·)).card = (ω.filter (u ∈ ·)).card := by
  refine Finset.card_bij
    (fun s _ ↦ Sym2.lift ⟨fun a b ↦ match a, b with
      | Sum.inl _, Sum.inr (e, _) | Sum.inr (e, _), Sum.inl _ => e.edge
      | _, _ => s(u, u), by rintro (a | ⟨_, _⟩) (b | ⟨_, _⟩) <;> rfl⟩ s) ?_ ?_ ?_
  · intro s hs
    obtain ⟨hsLift, hmem⟩ := Finset.mem_filter.mp hs
    simp only [subLift, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.exists] at hsLift
    rcases hsLift with ⟨e, r, heω, rfl⟩
    unfold halfEdge at hmem ⊢
    split_ifs at hmem ⊢ with h0 hk
    · simp only [Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false] at hmem
      subst hmem; exact Finset.mem_filter.mpr ⟨heω, Sym2.mem_mk_left _ _⟩
    · simp at hmem
    · simp at hmem
  · intro s₁ hs₁ s₂ hs₂ heq
    obtain ⟨hs₁', hm₁⟩ := Finset.mem_filter.mp hs₁
    obtain ⟨hs₂', hm₂⟩ := Finset.mem_filter.mp hs₂
    simp only [subLift, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.exists] at hs₁' hs₂'
    rcases hs₁' with ⟨e₁, r₁, _, rfl⟩
    rcases hs₂' with ⟨e₂, r₂, _, rfl⟩
    unfold halfEdge at hm₁ hm₂ heq ⊢
    split_ifs at hm₁ hm₂ heq ⊢ with h0₁ hk₁ h0₂ hk₂ <;>
      simp only [Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false] at hm₁ hm₂
    subst hm₁
    rcases (dart_edge_eq_iff e₁ e₂).mp heq with rfl | hsym
    · rfl
    · exact absurd (by rw [← Dart.fst_symm, ← hsym, ← hm₂] : e₂.snd = e₂.fst) e₂.snd_ne_fst
  · intro s hs
    obtain ⟨hsω, hus⟩ := Finset.mem_filter.mp hs
    obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hus
    let e : Φ.dualGraph.Dart := ⟨(u, v), Φ.dualGraph.mem_edgeFinset.mp (hω hsω)⟩
    refine ⟨halfEdge Φ k e 0, ?_, by rw [halfEdge_zero]; rfl⟩
    exact Finset.mem_filter.mpr
      ⟨(mem_subLift_halfEdge Φ k ω e 0).mpr hsω, by rw [halfEdge_zero]; exact Sym2.mem_mk_left _ _⟩

private theorem mem_dualSubGraph_even_step (Φ : G.SurfaceEmbedding.{u, w}) [Fintype Φ.Face]
    [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj] (k : ℕ)
    {ω' : Finset (Sym2 (Φ.Face ⊕ (Φ.dualGraph.Dart × Fin (k + 1))))}
    (hω' : ω' ∈ (dualSubGraph Φ k).evenSubgraphs) (e : Φ.dualGraph.Dart) (i : Fin (k + 1)) :
    halfEdge Φ k e ⟨i.1, by omega⟩ ∈ ω' ↔ halfEdge Φ k e ⟨i.1 + 1, by omega⟩ ∈ ω' := by
  obtain ⟨hsub, hdeg⟩ := (mem_evenSubgraphs_iff (dualSubGraph Φ k)).mp hω'
  set s₁ := halfEdge Φ k e ⟨i.1, by omega⟩
  set s₂ := halfEdge Φ k e ⟨i.1 + 1, by omega⟩
  have hfilt := inr_incident_subset Φ k hsub e i
  have hsingle : ∀ a b, a ∈ ω' → b ∉ ω' → Sum.inr (e, i) ∈ a →
      ω'.filter (Sum.inr (e, i) ∈ ·) ⊆ {a, b} → False := by
    intro a b ha hb hda hsub'
    have hEq : ω'.filter (Sum.inr (e, i) ∈ ·) = {a} := by
      ext s; simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun h ↦ ?_, by rintro rfl; exact ⟨ha, hda⟩⟩
      rcases Finset.mem_insert.mp (hsub' (Finset.mem_filter.mpr h)) with rfl | h2
      · rfl
      · exact absurd (Finset.mem_singleton.mp h2 ▸ h.1) hb
    exact Nat.not_even_one (by simpa [hEq] using hdeg (Sum.inr (e, i)))
  by_cases h1 : s₁ ∈ ω' <;> by_cases h2 : s₂ ∈ ω'
  · simp [h1, h2]
  · exact (hsingle s₁ s₂ h1 h2 (inr_mem_halfEdge_left Φ k e i) hfilt).elim
  · have hfilt' : ω'.filter (Sum.inr (e, i) ∈ ·) ⊆ {s₂, s₁} := fun s hs ↦ by
      have hm := hfilt hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      exact hm.symm
    exact (hsingle s₂ s₁ h2 h1 (inr_mem_halfEdge_right Φ k e i) hfilt').elim
  · simp [h1, h2]

private theorem mem_dualSubGraph_even_iff (Φ : G.SurfaceEmbedding.{u, w}) [Fintype Φ.Face]
    [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj] (k : ℕ)
    {ω' : Finset (Sym2 (Φ.Face ⊕ (Φ.dualGraph.Dart × Fin (k + 1))))}
    (hω' : ω' ∈ (dualSubGraph Φ k).evenSubgraphs) (e : Φ.dualGraph.Dart) (r : Fin (k + 2)) :
    halfEdge Φ k e r ∈ ω' ↔ halfEdge Φ k e (Fin.last (k + 1)) ∈ ω' := by
  have haux : ∀ (m : ℕ) (hm : m < k + 2),
      halfEdge Φ k e ⟨m, hm⟩ ∈ ω' ↔ halfEdge Φ k e 0 ∈ ω' := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hstep := mem_dualSubGraph_even_step Φ k hω' e ⟨m, by omega⟩
      exact hstep.symm.trans (ih (by omega))
  exact (haux r.1 r.2).trans (haux (k + 1) (by omega)).symm

private theorem subLift_subUnlift (Φ : G.SurfaceEmbedding.{u, w}) [Fintype Φ.Face]
    [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj] (k : ℕ)
    {ω' : Finset (Sym2 (Φ.Face ⊕ (Φ.dualGraph.Dart × Fin (k + 1))))}
    (hω' : ω' ∈ (dualSubGraph Φ k).evenSubgraphs) :
    subLift Φ k (subUnlift Φ k ω') = ω' := by
  have hsub := ((mem_evenSubgraphs_iff (dualSubGraph Φ k)).mp hω').1
  have hmem_unlift : ∀ e : Φ.dualGraph.Dart,
      e.edge ∈ subUnlift Φ k ω' ↔ halfEdge Φ k e (Fin.last (k + 1)) ∈ ω' := by
    intro e
    simp only [subUnlift, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun h ↦ ⟨e, h, rfl⟩⟩
    rintro ⟨e', he', heq⟩
    rcases (dart_edge_eq_iff e' e).mp heq with rfl | rfl
    · exact he'
    · rw [halfEdge_last, Sym2.eq_swap] at he'; simpa [halfEdge_last] using he'
  ext s
  constructor
  · intro hs
    simp only [subLift, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.exists] at hs
    rcases hs with ⟨e, r, he, rfl⟩
    exact (mem_dualSubGraph_even_iff Φ k hω' e r).mpr ((hmem_unlift e).mp he)
  · intro hs
    have hedge := (dualSubGraph Φ k).mem_edgeFinset.mp (hsub hs)
    induction s using Sym2.ind with | _ a b =>
    obtain ⟨e, r, hEq⟩ := adj_eq_halfEdge Φ k hedge
    rw [hEq] at hs ⊢
    exact (mem_subLift_halfEdge Φ k _ e r).mpr
      ((hmem_unlift e).mpr ((mem_dualSubGraph_even_iff Φ k hω' e r).mp hs))

private theorem prod_subLift (Φ : G.SurfaceEmbedding.{u, w}) [Fintype Φ.Face] [DecidableEq Φ.Face]
    [DecidableRel Φ.dualGraph.Adj] (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation)
    (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ) (n : Φ.Face → Fin 3 → ℝ)
    (hori : IsOrientedImmersion Φ htri ho x n) (k : ℕ) :
    ∀ ω : Finset (Sym2 Φ.Face), ω ⊆ Φ.dualGraph.edgeFinset →
      ∏ s ∈ subLift Φ k ω, dualSubGraphUndirWeight Φ htri ho hsd x n k s =
        ∏ e ∈ ω, livineBonzomWeight Φ htri ho hsd x n e := by
  intro ω
  induction ω using Finset.induction with
  | empty => intro _; simp [subLift]
  | @insert s ω hsω ih =>
    intro hsub
    have hsG : s ∈ Φ.dualGraph.edgeSet :=
      Φ.dualGraph.mem_edgeFinset.mp (hsub (Finset.mem_insert_self s ω))
    have hωG : ω ⊆ Φ.dualGraph.edgeFinset := (Finset.subset_insert s ω).trans hsub
    induction s using Sym2.ind with | _ u v =>
    let e : Φ.dualGraph.Dart := ⟨(u, v), hsG⟩
    set s₁ := halfEdge Φ k e 0
    set s₂ := halfEdge Φ k e (Fin.last (k + 1))
    set s₃ := halfEdge Φ k e.symm 0
    have h12 : s₁ ≠ s₂ := fun h ↦ by
      rcases (halfEdge_eq_iff Φ k e e 0 (Fin.last (k + 1))).mp h with ⟨_, hr⟩ | ⟨hr, _, _⟩
      · exact absurd (congrArg Fin.val hr) (by simp)
      · exact absurd (congrArg Fin.val hr) (by simp)
    have h13 : s₁ ≠ s₃ := fun h ↦ by
      rcases (halfEdge_eq_iff Φ k e e.symm 0 0).mp h with ⟨he, _⟩ | ⟨hr, _, _⟩
      · exact e.symm_ne he.symm
      · exact absurd (congrArg Fin.val hr) (by simp)
    have h23 : s₂ ≠ s₃ := fun h ↦ by
      rcases (halfEdge_eq_iff Φ k e e.symm (Fin.last (k + 1)) 0).mp h with ⟨_, hr⟩ | ⟨_, hr, _⟩
      · exact absurd (congrArg Fin.val hr) (by simp)
      · exact absurd (congrArg Fin.val hr) (by simp)
    have h1_not : s₁ ∉ subLift Φ k ω := by rw [mem_subLift_halfEdge]; exact hsω
    have h2_not : s₂ ∉ subLift Φ k ω := by rw [mem_subLift_halfEdge]; exact hsω
    have h3_not : s₃ ∉ subLift Φ k ω := by
      rw [mem_subLift_halfEdge, Dart.edge_symm]; exact hsω
    set S₁ := insert s₁ (insert s₂ (insert s₃ (subLift Φ k ω)))
    have hS₁_sub : S₁ ⊆ subLift Φ k (insert s(u, v) ω) := by
      intro a ha
      simp only [S₁, Finset.mem_insert] at ha
      rcases ha with rfl | rfl | rfl | ha'
      · exact (mem_subLift_halfEdge Φ k _ e 0).mpr (Finset.mem_insert_self _ _)
      · exact (mem_subLift_halfEdge Φ k _ e (Fin.last (k + 1))).mpr (Finset.mem_insert_self _ _)
      · exact (mem_subLift_halfEdge Φ k _ e.symm 0).mpr
          (by rw [Dart.edge_symm]; exact Finset.mem_insert_self _ _)
      · simp only [subLift, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Prod.exists] at ha' ⊢
        rcases ha' with ⟨e', r', he', rfl⟩
        exact ⟨e', r', Finset.mem_insert_of_mem he', rfl⟩
    have hprod_eq : ∏ a ∈ subLift Φ k (insert s(u, v) ω),
          dualSubGraphUndirWeight Φ htri ho hsd x n k a =
        ∏ a ∈ S₁, dualSubGraphUndirWeight Φ htri ho hsd x n k a := by
      refine (Finset.prod_subset hS₁_sub fun a ha hna ↦ ?_).symm
      simp only [subLift, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.exists, Finset.mem_insert] at ha
      rcases ha with ⟨e', r', he' | heω, rfl⟩
      · have hr0 : r'.1 ≠ 0 := by
          intro h0
          have hr : r' = 0 := Fin.ext h0; subst hr
          rcases (dart_edge_eq_iff e' e).mp he' with rfl | rfl
          · exact hna (Finset.mem_insert_self _ _)
          · exact hna (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_self _ _)))
        have hrk : r'.1 ≠ k + 1 := by
          intro hk
          have hr : r' = Fin.last (k + 1) := Fin.ext hk; subst hr
          rcases (dart_edge_eq_iff e' e).mp he' with rfl | rfl
          · exact hna (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · exact hna (Finset.mem_insert_of_mem (by
              rw [show halfEdge Φ k e.symm (Fin.last (k + 1)) = s₂ from
                (halfEdge_eq_iff Φ k e.symm e _ _).mpr (Or.inr ⟨rfl, rfl, (Dart.symm_symm e).symm⟩)]
              exact Finset.mem_insert_self _ _))
        rw [halfEdge_of_ne Φ k e' hr0 hrk]
        exact dualSubGraphUndirWeight_arm Φ htri ho hsd x n k e'
          (Or.inl (by dsimp only; omega))
      · exact absurd (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem ((mem_subLift_halfEdge Φ k ω e' r').mpr heω)))) hna
    rw [hprod_eq, Finset.prod_insert (by simp [h12, h13, h1_not]),
      Finset.prod_insert (by simp [h23, h2_not]), Finset.prod_insert h3_not,
      ih hωG, Finset.prod_insert hsω, ← mul_assoc, ← mul_assoc]
    congr 1
    have hmul : dualSubGraphUndirWeight Φ htri ho hsd x n k s₁ *
          dualSubGraphUndirWeight Φ htri ho hsd x n k s₂ *
          dualSubGraphUndirWeight Φ htri ho hsd x n k s₃ =
        livineBonzomWeight Φ htri ho hsd x n e.edge := by
      simp only [s₁, s₂, s₃, halfEdge_zero, halfEdge_last, dualSubGraphUndirWeight_spoke,
        dualSubGraphUndirWeight_bridge, livineBonzomWeight_dart_edge, livineBonzomDartWeight_def]
      rw [mul_right_comm, ← Complex.ofReal_mul,
        ← Real.sqrt_mul (hori.tan_half_oppositeFaceAngle_pos hsd e).le, mul_comm]
    exact hmul

end SubLift

/-- **Subdivision Invariance of the Even-Subgraph Partition Function**:
`Z_{G^*}(y) = Z_{G^{\dagger\dagger}(k)}(y)` for every subdivision order `k : ℕ`. -/
theorem evenSubgraphPartition_dualSubGraph (Φ : G.SurfaceEmbedding.{u, w}) [Fintype Φ.Face]
    [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj] {htri : Φ.IsTriangulation}
    {ho : Φ.IsConsistentOrientation} (hsd : Φ.IsSimpleDual) {x : V → Fin 3 → ℝ}
    {n : Φ.Face → Fin 3 → ℝ} (hori : IsOrientedImmersion Φ htri ho x n) (k : ℕ) :
    Φ.dualGraph.evenSubgraphPartition (livineBonzomWeight Φ htri ho hsd x n) =
      (dualSubGraph Φ k).evenSubgraphPartition
        (dualSubGraphUndirWeight Φ htri ho hsd x n k) := by
  symm
  rw [evenSubgraphPartition_def, evenSubgraphPartition_def]
  have hsub_unlift : ∀ ω', subUnlift Φ k ω' ⊆ Φ.dualGraph.edgeFinset := by
    intro ω' s hs
    simp only [subUnlift, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rcases hs with ⟨e, _, rfl⟩; exact Φ.dualGraph.mem_edgeFinset.mpr e.edge_mem
  refine Finset.sum_nbij' (subUnlift Φ k) (subLift Φ k) ?_ ?_ ?_ ?_ ?_
  · intro ω' hω'
    rw [mem_evenSubgraphs_iff]
    refine ⟨hsub_unlift ω', fun u ↦ ?_⟩
    rw [← subLift_filter_inl_card Φ k (hsub_unlift ω') u, subLift_subUnlift Φ k hω']
    exact ((mem_evenSubgraphs_iff (dualSubGraph Φ k)).mp hω').2 (Sum.inl u)
  · intro ω hω
    obtain ⟨hsub, hdeg⟩ := (mem_evenSubgraphs_iff Φ.dualGraph).mp hω
    rw [mem_evenSubgraphs_iff]
    refine ⟨fun s hs ↦ ?_, fun v ↦ ?_⟩
    · simp only [subLift, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.exists] at hs
      rcases hs with ⟨e, r, _, rfl⟩
      exact (dualSubGraph Φ k).mem_edgeFinset.mpr (halfEdge_mem_edgeSet Φ k e r)
    · rcases v with u | ⟨e, i⟩
      · rw [subLift_filter_inl_card Φ k hsub u]; exact hdeg u
      · rw [subLift_filter_inr Φ k ω e i]
        split_ifs
        · rw [Finset.card_pair (halfEdge_left_ne_right Φ k e i)]; exact even_two
        · simp
  · exact fun _ hω' ↦ subLift_subUnlift Φ k hω'
  · intro ω hω
    ext s
    simp only [subUnlift, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_subLift_halfEdge]
    refine ⟨by rintro ⟨e, he, rfl⟩; exact he, fun hs ↦ ?_⟩
    have hedge := Φ.dualGraph.mem_edgeFinset.mp (((mem_evenSubgraphs_iff Φ.dualGraph).mp hω).1 hs)
    induction s using Sym2.ind with | _ u v => exact ⟨⟨(u, v), hedge⟩, hs, rfl⟩
  · intro ω' hω'
    rw [← prod_subLift Φ htri ho hsd x n hori k (subUnlift Φ k ω') (hsub_unlift ω'),
      subLift_subUnlift Φ k hω']

/-- **Triple-Subdivision Invariance (`k = 0`)**: `Z_{G^*}(y) = Z_{G^\dagger}(y)` on `dualDag Φ`. -/
theorem evenSubgraphPartition_dualDag (Φ : G.SurfaceEmbedding.{u, w}) [Fintype Φ.Face]
    [DecidableEq Φ.Face] [DecidableRel Φ.dualGraph.Adj] {htri : Φ.IsTriangulation}
    {ho : Φ.IsConsistentOrientation} (hsd : Φ.IsSimpleDual) {x : V → Fin 3 → ℝ}
    {n : Φ.Face → Fin 3 → ℝ} (hori : IsOrientedImmersion Φ htri ho x n) :
    Φ.dualGraph.evenSubgraphPartition (livineBonzomWeight Φ htri ho hsd x n) =
      (dualDag Φ).evenSubgraphPartition
        (fun s ↦ dualSubGraphUndirWeight Φ htri ho hsd x n 0
          (Sym2.map (dualSubGraphZeroIso Φ).symm s)) := by
  have htriple := Φ.dualGraph.evenSubgraphPartition_tripleSubdivision
    (livineBonzomWeight Φ htri ho hsd x n)
    (fun s ↦ dualSubGraphUndirWeight Φ htri ho hsd x n 0
      (Sym2.map (dualSubGraphZeroIso Φ).symm s))
    (fun e ↦ by
      simp only [Sym2.map_mk, livineBonzomWeight_dart_edge, livineBonzomDartWeight_def]
      rw [show (dualSubGraphZeroIso Φ).symm (Sum.inl e.fst) = Sum.inl e.fst from rfl,
        show (dualSubGraphZeroIso Φ).symm (Sum.inr e) = Sum.inr (e, (0 : Fin 1)) from rfl,
        show (dualSubGraphZeroIso Φ).symm (Sum.inr e.symm) =
          Sum.inr (e.symm, (0 : Fin 1)) from rfl,
        show (dualSubGraphZeroIso Φ).symm (Sum.inl e.snd) = Sum.inl e.snd from rfl,
        dualSubGraphUndirWeight_spoke,
        show (0 : Fin 1) = Fin.last 0 from rfl, dualSubGraphUndirWeight_bridge,
        show Fin.last 0 = (0 : Fin 1) from rfl,
        Sym2.eq_swap, show e.snd = e.symm.fst from rfl, dualSubGraphUndirWeight_spoke,
        mul_right_comm, ← Complex.ofReal_mul,
        ← Real.sqrt_mul (hori.tan_half_oppositeFaceAngle_pos hsd e).le, mul_comm])
  rw [evenSubgraphPartition_def, evenSubgraphPartition_def] at htriple ⊢
  refine htriple.symm.trans ?_
  congr 1

/-- **Null-Eigenvector Criterion on `dualSubGraph Φ k`**: under any straight-line planar embedding
`z` of `dualSubGraph Φ k`, `Z_{G^*}(y) = 0` iff the Kac–Ward matrix of `dualSubGraph Φ k` admits a
nonzero fixed vector. -/
theorem evenSubgraphPartition_eq_zero_iff_exists_dualSubGraph_fixed
    (Φ : G.SurfaceEmbedding.{u, w}) [Fintype Φ.Face] [DecidableEq Φ.Face]
    [DecidableRel Φ.dualGraph.Adj] {htri : Φ.IsTriangulation} {ho : Φ.IsConsistentOrientation}
    (hsd : Φ.IsSimpleDual) {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ}
    (hori : IsOrientedImmersion Φ htri ho x n) (k : ℕ)
    {z : Φ.Face ⊕ (Φ.dualGraph.Dart × Fin (k + 1)) → ℂ}
    (hz : (dualSubGraph Φ k).IsStraightLinePlanarEmbedding z) :
    Φ.dualGraph.evenSubgraphPartition (livineBonzomWeight Φ htri ho hsd x n) = 0 ↔
      ∃ φ : (dualSubGraph Φ k).Dart → ℂ, φ ≠ 0 ∧
        (dualSubGraph Φ k).kacWardMatrix z
          (dualSubGraphDirWeight Φ htri ho hsd x n k) *ᵥ φ = φ := by
  rw [evenSubgraphPartition_dualSubGraph Φ hsd hori k]
  exact evenSubgraphPartition_eq_zero_iff_exists_kacWardMatrix_fixed (dualSubGraph Φ k) hz
    (dualSubGraphDirWeight Φ htri ho hsd x n k) (dualSubGraphUndirWeight Φ htri ho hsd x n k)
    (dualSubGraphDirWeight_mul_symm Φ htri ho hsd x n k)

end SubdivisionWeights

/-! ### 3. `SubdividedPlanarDecomposition`, `alphaAngle`, and the planar angle identity -/

section PlanarDecompositionArms

variable {V : Type u} {G : SimpleGraph V}

/-- A subdivided planar decomposition of an immersion `(x, n)` of `Φ` of order `k`: a collection of
disjoint orientation-preserving planar face isometries `toFaceIsometry` together with planar
subdivision points `zBridge` starting at `zPort` such that the induced map is a straight-line
planar embedding of `dualSubGraph Φ k`. -/
structure SubdividedPlanarDecomposition (Φ : G.SurfaceEmbedding.{u, w})
    (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual)
    (x : V → Fin 3 → ℝ) (n : Φ.Face → Fin 3 → ℝ) (k : ℕ) where
  /-- Planar face isometries mapping disjoint planar triangles onto the 3D triangular faces. -/
  toFaceIsometry : FaceIsometryData Φ htri ho x n
  /-- Planar positions of the `k + 1` subdivision vertices along each dual dart `e`. -/
  zBridge : Φ.dualGraph.Dart → Fin (k + 1) → ℂ
  /-- The `0`-th subdivision vertex along `e` coincides with the boundary port `zPort hsd e`. -/
  zBridge_zero : ∀ e : Φ.dualGraph.Dart, zBridge e 0 = toFaceIsometry.zPort hsd e
  /-- The induced vertex map is a straight-line planar embedding of `dualSubGraph Φ k`. -/
  isStraightLinePlanar :
    (dualSubGraph Φ k).IsStraightLinePlanarEmbedding
      (fun v ↦ match v with
        | Sum.inl u => toFaceIsometry.zFace u
        | Sum.inr (e, i) => zBridge e i)

/-- Single-edge planar decomposition (`k = 0`), corresponding to a straight-line planar embedding of
`dualDag Φ`. -/
abbrev SingleEdgePlanarDecomposition (Φ : G.SurfaceEmbedding.{u, w}) (htri : Φ.IsTriangulation)
    (ho : Φ.IsConsistentOrientation) (hsd : Φ.IsSimpleDual) (x : V → Fin 3 → ℝ)
    (n : Φ.Face → Fin 3 → ℝ) :=
  SubdividedPlanarDecomposition Φ htri ho hsd x n 0

namespace SubdividedPlanarDecomposition

variable {Φ : G.SurfaceEmbedding.{u, w}} {htri : Φ.IsTriangulation}
  {ho : Φ.IsConsistentOrientation} {hsd : Φ.IsSimpleDual}
  {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ} {k : ℕ}

/-- Planar vertex coordinates `Φ.Face ⊕ (Φ.dualGraph.Dart × Fin (k + 1)) → ℂ` induced by a
`SubdividedPlanarDecomposition`. -/
noncomputable def vertexPos (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k) :
    Φ.Face ⊕ (Φ.dualGraph.Dart × Fin (k + 1)) → ℂ
  | Sum.inl u => decomp.toFaceIsometry.zFace u
  | Sum.inr (e, i) => decomp.zBridge e i

theorem vertexPos_def (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k) :
    decomp.vertexPos = fun v ↦ match v with
      | Sum.inl u => decomp.toFaceIsometry.zFace u
      | Sum.inr (e, i) => decomp.zBridge e i := by
  funext v; rcases v with u | ⟨e, i⟩ <;> rfl

@[simp, grind =]
theorem vertexPos_inl (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k) (u : Φ.Face) :
    decomp.vertexPos (Sum.inl u) = decomp.toFaceIsometry.zFace u := by rfl

@[simp, grind =]
theorem vertexPos_inr (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (e : Φ.dualGraph.Dart) (i : Fin (k + 1)) :
    decomp.vertexPos (Sum.inr (e, i)) = decomp.zBridge e i := by rfl

theorem isStraightLinePlanar_vertexPos
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k) :
    (dualSubGraph Φ k).IsStraightLinePlanarEmbedding decomp.vertexPos := by
  rw [vertexPos_def]; exact decomp.isStraightLinePlanar

/-- The `r`-th vertex (`r : Fin (2 * k + 4)`) along the subdivided dual arm
`e.fst → (e, 0) → … → (e, k) → (e.symm, k) → … → (e.symm, 0) → e.snd`. -/
def armVertex (e : Φ.dualGraph.Dart) (r : Fin (2 * k + 4)) :
    Φ.Face ⊕ (Φ.dualGraph.Dart × Fin (k + 1)) :=
  if _ : r.1 = 0 then Sum.inl e.fst
  else if h1 : r.1 ≤ k + 1 then Sum.inr (e, ⟨r.1 - 1, by omega⟩)
  else if h2 : r.1 ≤ 2 * k + 2 then Sum.inr (e.symm, ⟨2 * k + 2 - r.1, by omega⟩)
  else Sum.inl e.snd

theorem armVertex_def (e : Φ.dualGraph.Dart) (r : Fin (2 * k + 4)) :
    armVertex (k := k) e r =
      if _ : r.1 = 0 then Sum.inl e.fst
      else if h1 : r.1 ≤ k + 1 then Sum.inr (e, ⟨r.1 - 1, by omega⟩)
      else if h2 : r.1 ≤ 2 * k + 2 then Sum.inr (e.symm, ⟨2 * k + 2 - r.1, by omega⟩)
      else Sum.inl e.snd := by rfl

private theorem armVertex_eq_inl_fst (e : Φ.dualGraph.Dart) {r : Fin (2 * k + 4)} (h0 : r.1 = 0) :
    armVertex (k := k) e r = Sum.inl e.fst := by
  rw [armVertex_def, dite_eq_left h0]

private theorem armVertex_eq_inr_self (e : Φ.dualGraph.Dart) {r : Fin (2 * k + 4)}
    (h0 : r.1 ≠ 0) (h1 : r.1 ≤ k + 1) :
    armVertex (k := k) e r = Sum.inr (e, ⟨r.1 - 1, by omega⟩) := by
  rw [armVertex_def, dite_eq_right h0, dite_eq_left h1]

private theorem armVertex_eq_inr_symm (e : Φ.dualGraph.Dart) {r : Fin (2 * k + 4)}
    (h1 : ¬ r.1 ≤ k + 1) (h2 : r.1 ≤ 2 * k + 2) :
    armVertex (k := k) e r = Sum.inr (e.symm, ⟨2 * k + 2 - r.1, by omega⟩) := by
  have h0 : r.1 ≠ 0 := by omega
  rw [armVertex_def, dite_eq_right h0, dite_eq_right h1, dite_eq_left h2]

private theorem armVertex_eq_inl_snd (e : Φ.dualGraph.Dart) {r : Fin (2 * k + 4)}
    (h2 : ¬ r.1 ≤ 2 * k + 2) :
    armVertex (k := k) e r = Sum.inl e.snd := by
  have h0 : r.1 ≠ 0 := by omega
  have h1 : ¬ r.1 ≤ k + 1 := by omega
  rw [armVertex_def, dite_eq_right h0, dite_eq_right h1, dite_eq_right h2]

@[simp, grind =]
theorem armVertex_rev (e : Φ.dualGraph.Dart) (r : Fin (2 * k + 4)) :
    armVertex (k := k) e r.rev = armVertex (k := k) e.symm r := by
  have hr := r.isLt
  have hrev : r.rev.1 = 2 * k + 3 - r.1 := by simp [Fin.rev]
  by_cases h0 : r.1 = 0
  · rw [armVertex_eq_inl_snd e (by omega), armVertex_eq_inl_fst e.symm h0]; rfl
  · by_cases h1 : r.1 ≤ k + 1
    · rw [armVertex_eq_inr_symm e (by omega) (by omega), armVertex_eq_inr_self e.symm h0 h1]
      exact congrArg (fun j ↦ Sum.inr (e.symm, j)) (Fin.ext (by dsimp; omega))
    · by_cases h2 : r.1 ≤ 2 * k + 2
      · rw [armVertex_eq_inr_self e (by omega) (by omega), armVertex_eq_inr_symm e.symm h1 h2]
        exact congrArg Sum.inr (Prod.ext (Dart.symm_symm e).symm (Fin.ext (by dsimp; omega)))
      · rw [armVertex_eq_inl_fst e (by omega), armVertex_eq_inl_snd e.symm h2]; rfl

private theorem armVertex_injective (e : Φ.dualGraph.Dart) :
    Function.Injective (armVertex (k := k) e) := by
  intro r₁ r₂ h
  have hr1 := r₁.isLt; have hr2 := r₂.isLt
  by_cases h0₁ : r₁.1 = 0
  · rw [armVertex_eq_inl_fst e h0₁] at h
    by_cases h0₂ : r₂.1 = 0
    · exact Fin.ext (by omega)
    · by_cases h1₂ : r₂.1 ≤ k + 1
      · rw [armVertex_eq_inr_self e h0₂ h1₂] at h; cases h
      · by_cases h2₂ : r₂.1 ≤ 2 * k + 2
        · rw [armVertex_eq_inr_symm e h1₂ h2₂] at h; cases h
        · rw [armVertex_eq_inl_snd e h2₂] at h; exact absurd (Sum.inl.inj h) e.adj.ne
  · by_cases h1₁ : r₁.1 ≤ k + 1
    · rw [armVertex_eq_inr_self e h0₁ h1₁] at h
      by_cases h0₂ : r₂.1 = 0
      · rw [armVertex_eq_inl_fst e h0₂] at h; cases h
      · by_cases h1₂ : r₂.1 ≤ k + 1
        · rw [armVertex_eq_inr_self e h0₂ h1₂] at h
          have hi := congrArg (fun p : Φ.dualGraph.Dart × Fin (k + 1) ↦ p.2.1) (Sum.inr.inj h)
          dsimp only at hi; exact Fin.ext (by omega)
        · by_cases h2₂ : r₂.1 ≤ 2 * k + 2
          · rw [armVertex_eq_inr_symm e h1₂ h2₂] at h
            exact absurd (congrArg Prod.fst (Sum.inr.inj h)) e.symm_ne.symm
          · rw [armVertex_eq_inl_snd e h2₂] at h; cases h
    · by_cases h2₁ : r₁.1 ≤ 2 * k + 2
      · rw [armVertex_eq_inr_symm e h1₁ h2₁] at h
        by_cases h0₂ : r₂.1 = 0
        · rw [armVertex_eq_inl_fst e h0₂] at h; cases h
        · by_cases h1₂ : r₂.1 ≤ k + 1
          · rw [armVertex_eq_inr_self e h0₂ h1₂] at h
            exact absurd (congrArg Prod.fst (Sum.inr.inj h)) e.symm_ne
          · by_cases h2₂ : r₂.1 ≤ 2 * k + 2
            · rw [armVertex_eq_inr_symm e h1₂ h2₂] at h
              have hi := congrArg (fun p : Φ.dualGraph.Dart × Fin (k + 1) ↦ p.2.1) (Sum.inr.inj h)
              dsimp only at hi; exact Fin.ext (by omega)
            · rw [armVertex_eq_inl_snd e h2₂] at h; cases h
      · rw [armVertex_eq_inl_snd e h2₁] at h
        by_cases h0₂ : r₂.1 = 0
        · rw [armVertex_eq_inl_fst e h0₂] at h; exact absurd (Sum.inl.inj h).symm e.adj.ne
        · by_cases h1₂ : r₂.1 ≤ k + 1
          · rw [armVertex_eq_inr_self e h0₂ h1₂] at h; cases h
          · by_cases h2₂ : r₂.1 ≤ 2 * k + 2
            · rw [armVertex_eq_inr_symm e h1₂ h2₂] at h; cases h
            · exact Fin.ext (by omega)

theorem armVertex_adj (e : Φ.dualGraph.Dart) (j : Fin (2 * k + 3)) :
    (dualSubGraph Φ k).Adj (armVertex (k := k) e j.castSucc) (armVertex (k := k) e j.succ) := by
  have hj := j.isLt
  by_cases h0 : j.1 = 0
  · rw [armVertex_eq_inl_fst e (by simp [h0]),
      armVertex_eq_inr_self e (by simp) (by simp [h0]), dualSubGraph_adj_inl_inr]
    exact ⟨rfl, by simp [h0]⟩
  · by_cases h1 : j.1 ≤ k
    · rw [armVertex_eq_inr_self e (by simp [h0]) (by simp; omega),
        armVertex_eq_inr_self e (by simp) (by simp; omega), dualSubGraph_adj_inr_inr]
      left; exact ⟨rfl, Or.inl (by simp; omega)⟩
    · by_cases hk : j.1 = k + 1
      · rw [armVertex_eq_inr_self e (by simp [hk]) (by simp [hk]),
          armVertex_eq_inr_symm e (by simp [hk]) (by simp [hk]; omega), dualSubGraph_adj_inr_inr]
        right; exact ⟨by simp [hk], by simp [hk]; omega, rfl⟩
      · by_cases h2 : j.1 ≤ 2 * k + 1
        · rw [armVertex_eq_inr_symm e (by simp; omega) (by simp; omega),
            armVertex_eq_inr_symm e (by simp; omega) (by simp; omega), dualSubGraph_adj_inr_inr]
          left; exact ⟨rfl, Or.inr (by simp; omega)⟩
        · rw [armVertex_eq_inr_symm e (by simp; omega) (by simp; omega),
            armVertex_eq_inl_snd e (by simp; omega), dualSubGraph_adj_inr_inl]
          exact ⟨rfl, by simp; omega⟩

/-- The `j`-th directed dart (`j : Fin (2 * k + 3)`) along the subdivided arm of `e`. -/
def armDart (e : Φ.dualGraph.Dart) (j : Fin (2 * k + 3)) : (dualSubGraph Φ k).Dart :=
  ⟨(armVertex (k := k) e j.castSucc, armVertex (k := k) e j.succ), armVertex_adj e j⟩

theorem armDart_def (e : Φ.dualGraph.Dart) (j : Fin (2 * k + 3)) :
    armDart (k := k) e j =
      ⟨(armVertex (k := k) e j.castSucc, armVertex (k := k) e j.succ), armVertex_adj e j⟩ := by
  rfl

@[simp, grind =]
theorem armDart_symm (e : Φ.dualGraph.Dart) (j : Fin (2 * k + 3)) :
    armDart (k := k) e.symm j = (armDart (k := k) e j.rev).symm := by
  have h1 : j.castSucc.rev = j.rev.succ := Fin.ext (by simp [Fin.rev]; omega)
  have h2 : j.succ.rev = j.rev.castSucc := Fin.ext (by simp [Fin.rev])
  apply Dart.ext
  exact Prod.ext
    (by change armVertex e.symm j.castSucc = armVertex e j.rev.succ
        rw [← armVertex_rev, h1])
    (by change armVertex e.symm j.succ = armVertex e j.rev.castSucc
        rw [← armVertex_rev, h2])

@[simp, grind =]
theorem armDart_zero (e : Φ.dualGraph.Dart) :
    armDart (k := k) e 0 =
      ⟨(Sum.inl e.fst, Sum.inr (e, 0)),
        (dualSubGraph_adj_inl_inr Φ k e.fst e 0).mpr ⟨rfl, rfl⟩⟩ := by
  apply Dart.ext
  refine Prod.ext ?_ ?_
  · change armVertex (k := k) e (0 : Fin (2 * k + 3)).castSucc = Sum.inl e.fst
    exact armVertex_eq_inl_fst e rfl
  · change armVertex (k := k) e (0 : Fin (2 * k + 3)).succ = Sum.inr (e, 0)
    rw [armVertex_eq_inr_self e (by simp) (by simp)]
    exact congrArg (fun j ↦ Sum.inr (e, j)) (Fin.ext (by simp))

@[simp, grind =]
theorem armDart_last (e : Φ.dualGraph.Dart) :
    armDart (k := k) e (Fin.last (2 * k + 2)) =
      ⟨(Sum.inr (e.symm, 0), Sum.inl e.snd),
        (dualSubGraph_adj_inr_inl Φ k e.symm 0 e.snd).mpr ⟨rfl, rfl⟩⟩ := by
  apply Dart.ext
  refine Prod.ext ?_ ?_
  · change armVertex (k := k) e (Fin.last (2 * k + 2)).castSucc = Sum.inr (e.symm, 0)
    rw [armVertex_eq_inr_symm e (by simp; omega) (by simp)]
    exact congrArg (fun j ↦ Sum.inr (e.symm, j)) (Fin.ext (by simp))
  · change armVertex (k := k) e (Fin.last (2 * k + 2)).succ = Sum.inl e.snd
    exact armVertex_eq_inl_snd e (by simp)

/-- Total turning angle `α_e` along the subdivided dual arm of `e`. -/
noncomputable def alphaAngle (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (e : Φ.dualGraph.Dart) : ℝ :=
  ∑ j : Fin (2 * k + 2),
    turningAngle decomp.vertexPos (armDart (k := k) e j.castSucc) (armDart (k := k) e j.succ)

theorem alphaAngle_def (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (e : Φ.dualGraph.Dart) :
    decomp.alphaAngle e = ∑ j : Fin (2 * k + 2),
      turningAngle decomp.vertexPos (armDart (k := k) e j.castSucc)
        (armDart (k := k) e j.succ) := by rfl

end SubdividedPlanarDecomposition

/-- Under a straight-line planar embedding, the turning angle between two consecutive
non-backtracking darts is strictly less than `π`. -/
theorem turningAngle_lt_pi_of_straightLinePlanar {W : Type*} {H : SimpleGraph W} {z : W → ℂ}
    (hz : H.IsStraightLinePlanarEmbedding z) {d₁ d₂ : H.Dart}
    (hmid : d₁.snd = d₂.fst) (hnb : d₁.fst ≠ d₂.snd) :
    turningAngle z d₁ d₂ < π := by
  have hfst : d₁.symm.fst = d₂.fst := hmid
  have hne : d₁.symm ≠ d₂ := fun heq ↦ hnb (by rw [← heq]; rfl)
  have hang_ne : dartAngle z d₁.symm ≠ dartAngle z d₂ := hz.dartAngle_ne hfst hne
  have hturn := turningAngle_symm_left (hz.dart_snd_ne_fst d₁.symm) (hz.dart_snd_ne_fst d₂) hang_ne
  rw [Dart.symm_symm] at hturn
  rw [hturn]
  have hlt₁ := neg_pi_lt_dartAngle z d₁.symm
  have hle₂ := dartAngle_le_pi z d₂
  split_ifs with hlt
  · linarith
  · have hgt : dartAngle z d₂ < dartAngle z d₁.symm :=
      lt_of_le_of_ne (not_lt.mp hlt) hang_ne.symm
    linarith

/-- Reversing and swapping two consecutive non-backtracking darts in a straight-line planar
embedding negates their turning angle. -/
theorem turningAngle_symm_swap_of_lt_pi {W : Type*} {H : SimpleGraph W} {z : W → ℂ}
    (hz : H.IsStraightLinePlanarEmbedding z) {d₁ d₂ : H.Dart}
    (hmid : d₁.snd = d₂.fst) (hnb : d₁.fst ≠ d₂.snd) :
    turningAngle z d₂.symm d₁.symm = -turningAngle z d₁ d₂ := by
  have hlt : turningAngle z d₁ d₂ < π :=
    turningAngle_lt_pi_of_straightLinePlanar hz hmid hnb
  rw [turningAngle_def] at hlt
  rw [turningAngle_def, turningAngle_def]
  set w : ℂ := (z d₂.snd - z d₂.fst) / (z d₁.snd - z d₁.fst)
  have hinv : (z d₁.symm.snd - z d₁.symm.fst) / (z d₂.symm.snd - z d₂.symm.fst) = w⁻¹ := by
    change (z d₁.fst - z d₁.snd) / (z d₂.fst - z d₂.snd) =
      ((z d₂.snd - z d₂.fst) / (z d₁.snd - z d₁.fst))⁻¹
    rw [inv_div, show z d₁.fst - z d₁.snd = -(z d₁.snd - z d₁.fst) by ring,
      show z d₂.fst - z d₂.snd = -(z d₂.snd - z d₂.fst) by ring, neg_div_neg_eq]
  rw [hinv, Complex.arg_inv, ite_eq_right hlt.ne]

namespace SubdividedPlanarDecomposition

variable {Φ : G.SurfaceEmbedding.{u, w}} {htri : Φ.IsTriangulation}
  {ho : Φ.IsConsistentOrientation} {hsd : Φ.IsSimpleDual}
  {x : V → Fin 3 → ℝ} {n : Φ.Face → Fin 3 → ℝ} {k : ℕ}

/-- Reversing a dual dart negates its total arm turning angle: `α_{e.symm} = -α_e`. -/
theorem alphaAngle_symm (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (e : Φ.dualGraph.Dart) :
    decomp.alphaAngle e.symm = -decomp.alphaAngle e := by
  rw [alphaAngle_def, alphaAngle_def, ← Finset.sum_neg_distrib]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
    (Equiv.sum_comp Fin.revPerm (fun j : Fin (2 * k + 2) ↦
      -turningAngle decomp.vertexPos (armDart (k := k) e j.castSucc)
        (armDart (k := k) e j.succ)))
  rw [armDart_symm, armDart_symm]
  have h1 : j.castSucc.rev = j.rev.succ := Fin.ext (by simp [Fin.rev]; omega)
  have h2 : j.succ.rev = j.rev.castSucc := Fin.ext (by simp [Fin.rev])
  rw [h1, h2]
  have hmid : (armDart (k := k) e j.rev.castSucc).snd = (armDart (k := k) e j.rev.succ).fst := by
    change armVertex (k := k) e j.rev.castSucc.succ = armVertex (k := k) e j.rev.succ.castSucc
    exact congrArg (armVertex e) (Fin.ext (by simp))
  have hnb : (armDart (k := k) e j.rev.castSucc).fst ≠ (armDart (k := k) e j.rev.succ).snd := by
    intro heq
    have hinj := armVertex_injective e (by simpa [armDart_def] using heq)
    have hval := congrArg Fin.val hinj
    simp at hval; omega
  exact turningAngle_symm_swap_of_lt_pi decomp.isStraightLinePlanar_vertexPos hmid hnb

private theorem exp_I_mul_arg_eq_div_norm {w : ℂ} (hw : w ≠ 0) :
    Complex.exp (Complex.I * (w.arg : ℂ)) = w / (‖w‖ : ℂ) := by
  have hnorm : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
  exact eq_div_of_mul_eq hnorm
    (by rw [mul_comm, mul_comm Complex.I]; exact Complex.norm_mul_exp_arg_mul_I w)

private theorem prod_div_telescope {m : ℕ} (f : Fin (m + 1) → ℂ) (hf : ∀ i, f i ≠ 0) :
    ∏ j : Fin m, f j.succ / f j.castSucc = f (Fin.last m) / f 0 := by
  induction m with
  | zero => simp [div_self (hf 0)]
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    have hcs : ∀ j : Fin m, j.castSucc.succ = j.succ.castSucc := fun _ ↦ Fin.ext rfl
    simp_rw [hcs]
    rw [ih (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc), Fin.succ_last, Fin.castSucc_zero,
      mul_comm, div_mul_div_cancel₀ (hf (Fin.last m).castSucc)]

/-- **Planar Angle Identity**: along every dual dart `e` of an oriented immersion,
`exp(i (β_e - β_{e.symm})) = -exp(-i α_e)`. -/
theorem exp_I_mul_betaAngle_sub_symm
    (decomp : SubdividedPlanarDecomposition Φ htri ho hsd x n k)
    (hori : IsOrientedImmersion Φ htri ho x n) (e : Φ.dualGraph.Dart) :
    Complex.exp (Complex.I * ((decomp.toFaceIsometry.betaAngle hsd e -
        decomp.toFaceIsometry.betaAngle hsd e.symm : ℝ) : ℂ)) =
      -Complex.exp (-Complex.I * (decomp.alphaAngle e : ℂ)) := by
  set z := decomp.vertexPos
  set w : Fin (2 * k + 3) → ℂ := fun j ↦
    z (armDart (k := k) e j).snd - z (armDart (k := k) e j).fst
  have hw_ne : ∀ j, w j ≠ 0 := fun j ↦
    sub_ne_zero.mpr (decomp.isStraightLinePlanar_vertexPos.dart_snd_ne_fst (armDart (k := k) e j))
  set u : Fin (2 * k + 3) → ℂ := fun j ↦ w j / (‖w j‖ : ℂ)
  have hu_ne : ∀ j, u j ≠ 0 := fun j ↦
    div_ne_zero (hw_ne j) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hw_ne j)))
  have hexp_alpha : Complex.exp (Complex.I * (decomp.alphaAngle e : ℂ)) =
      u (Fin.last (2 * k + 2)) / u 0 := by
    rw [alphaAngle_def, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    have hterm : ∀ j : Fin (2 * k + 2),
        Complex.exp (Complex.I *
          (turningAngle z (armDart (k := k) e j.castSucc) (armDart (k := k) e j.succ) : ℂ)) =
        u j.succ / u j.castSucc := by
      intro j
      rw [turningAngle_def,
        exp_I_mul_arg_eq_div_norm (div_ne_zero (hw_ne j.succ) (hw_ne j.castSucc)),
        norm_div, Complex.ofReal_div]
      dsimp only [u, w]
      have hn1 : (‖w j.castSucc‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hw_ne j.castSucc))
      have hn2 : (‖w j.succ‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hw_ne j.succ))
      rw [div_div_div_eq, div_div_div_eq]; ring
    rw [Finset.prod_congr rfl fun j _ ↦ hterm j, prod_div_telescope u hu_ne]
  have hu0 : u 0 =
      -Complex.I * Complex.exp (Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) := by
    dsimp only [u]
    rw [← exp_I_mul_arg_eq_div_norm (hw_ne 0)]
    have hw0 : w 0 = decomp.toFaceIsometry.zPort hsd e - decomp.toFaceIsometry.zFace e.fst := by
      simp only [w, z, armDart_zero, vertexPos_inr, vertexPos_inl, decomp.zBridge_zero]
    rw [hw0]
    exact (decomp.toFaceIsometry.zPort_mem_openSegment_and_spoke hori hsd e).2.2.choose_spec.2.2
  have hulast : u (Fin.last (2 * k + 2)) =
      Complex.I * Complex.exp (Complex.I * (decomp.toFaceIsometry.betaAngle hsd e.symm : ℂ)) := by
    have hsp := (decomp.toFaceIsometry.zPort_mem_openSegment_and_spoke hori hsd e.symm).2.2
    obtain ⟨h_e, hpos, hv_eq, hexp_eq⟩ := hsp
    have hwlast : w (Fin.last (2 * k + 2)) =
        -(decomp.toFaceIsometry.zPort hsd e.symm - decomp.toFaceIsometry.zFace e.symm.fst) := by
      simp only [w, z, armDart_last, vertexPos_inr, vertexPos_inl, decomp.zBridge_zero]
      change decomp.toFaceIsometry.zFace e.snd - decomp.toFaceIsometry.zPort hsd e.symm =
        -(decomp.toFaceIsometry.zPort hsd e.symm - decomp.toFaceIsometry.zFace e.snd)
      ring
    have hv_ne :
        decomp.toFaceIsometry.zPort hsd e.symm - decomp.toFaceIsometry.zFace e.symm.fst ≠ 0 :=
      fun h0 ↦ hw_ne (Fin.last (2 * k + 2)) (by rw [hwlast, h0, neg_zero])
    dsimp only [u]
    rw [hwlast, norm_neg, neg_div, ← exp_I_mul_arg_eq_div_norm hv_ne, hexp_eq]; ring
  rw [hu0, hulast] at hexp_alpha
  have h1 : Complex.exp (Complex.I * (decomp.alphaAngle e : ℂ)) =
      -Complex.exp (Complex.I * ((decomp.toFaceIsometry.betaAngle hsd e.symm -
        decomp.toFaceIsometry.betaAngle hsd e : ℝ) : ℂ)) := by
    rw [hexp_alpha, Complex.ofReal_sub, mul_sub, Complex.exp_sub]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have he : Complex.exp (Complex.I * (decomp.toFaceIsometry.betaAngle hsd e : ℂ)) ≠ 0 :=
      Complex.exp_ne_zero _
    rw [neg_mul, div_neg, mul_div_mul_left _ _ hI]
  have h2 := congrArg (·⁻¹) h1
  rw [← Complex.exp_neg, inv_neg, ← Complex.exp_neg] at h2
  have hlhs : -(Complex.I * (decomp.alphaAngle e : ℂ)) =
      -Complex.I * (decomp.alphaAngle e : ℂ) := by ring
  have hrhs : -(Complex.I * ((decomp.toFaceIsometry.betaAngle hsd e.symm -
      decomp.toFaceIsometry.betaAngle hsd e : ℝ) : ℂ)) =
      Complex.I * ((decomp.toFaceIsometry.betaAngle hsd e -
        decomp.toFaceIsometry.betaAngle hsd e.symm : ℝ) : ℂ) := by
    push_cast; ring
  rw [hlhs, hrhs] at h2
  have h3 := congrArg Neg.neg h2
  simpa using h3.symm

end SubdividedPlanarDecomposition

end PlanarDecompositionArms

end Papers.arxiv_2409_19639
