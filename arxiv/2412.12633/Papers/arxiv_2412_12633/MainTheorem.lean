module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muchen Ju, Junjie Ni, Kaixin Wang, Yihan
   Xiao, "Arborescences of Random Covering Graphs", arXiv:2412.12633,
   https://arxiv.org/abs/2412.12633. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2412_12633.Background
public import Papers.arxiv_2412_12633.RandomMatrix

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Arborescence Ratio Formula and Expected Value for Random Covering Digraphs

This module formalizes the covering voltage Laplacian, the Galashin–Pylyavskyy root-invariance
identities, the Chepuri et al. arborescence ratio determinant formula, and the main expectation
theorem of Muchen Ju, Junjie Ni, Kaixin Wang, and Yihan Xiao, *"Arborescences of Random Covering
Graphs"* (`arXiv:2412.12633`), under standard Lean axioms.

## Main declarations

- **Sheet trivializations and general covering voltage matrices**: `FiberTrivialization`,
  `FiberTrivialization.derived`, `coverDegreeMatrix`, `coverVoltageAdjMatrix`,
  `coverVoltageLaplacian`, `coverDegreeMatrix_derived`, `coverVoltageAdjMatrix_derived`,
  `coverVoltageLaplacian_derived`, `FiberTrivialization.inducedVoltage`,
  `FiberTrivialization.toDigraphCoverIso`, `coverDegreeMatrix_eq_voltageDegreeMatrix`,
  `coverVoltageAdjMatrix_eq_voltageAdjMatrix`, `coverVoltageLaplacian_eq_voltageLaplacianMatrix`.
- **Root-invariance and the Chepuri et al. arborescence ratio formula**:
  `sum_fiber_laplacianMatrix_derivedGraph`, `derivedGraph_arborescenceWeightSum_cross_mul`,
  `derivedGraph_arborescenceWeightSum_sheet_eq`, `mul_arborescenceWeightSum_derivedGraph_eq`,
  `arborescenceWeightSum_eq_of_isKFoldCover_mapV_eq`,
  `arborescenceWeightSum_cross_mul_of_isKFoldCover`, `arborescenceWeightSum_div_eq_of_isKFoldCover`,
  `mul_arborescenceWeightSum_of_isKFoldCover_eq`,
  `arborescenceWeightSum_div_eq_det_coverVoltageLaplacian`,
  `arborescenceWeightSum_derivedGraph_div_eq`.
- **Universal arborescence ratio and expected value for random coverings**:
  `voltageArborescenceRatio`, `arborescenceWeightSum_derivedGraph_eq_mul_voltageArborescenceRatio`,
  `arborescenceWeightSum_derivedGraph_div_eq_voltageArborescenceRatio`,
  `isProbabilityMeasure_uniformOn_voltage`, `hasLaw_eval_uniformOn_voltage`,
  `iIndepFun_eval_uniformOn_voltage`, `integral_voltageArborescenceRatio_of_iIndepFun`,
  `integral_derivedGraph_arborescenceWeightSum_of_iIndepFun`,
  `integral_derivedGraph_arborescenceQuotient_of_iIndepFun`,
  `integral_voltageArborescenceRatio_uniformOn`,
  `integral_derivedGraph_arborescenceWeightSum_uniformOn`,
  `integral_derivedGraph_arborescenceQuotient_uniformOn`.
- **Intended-domain non-vacuity witness**: `intended_domain_nonvacuity_witness`.

## Source correspondence

Source file: `main.tex`:

- **Section 3 (`main.tex` lines 280–318)**:
  - Root-invariance observation (Galashin–Pylyavskyy, line 280):
    `derivedGraph_arborescenceWeightSum_cross_mul`, `derivedGraph_arborescenceWeightSum_sheet_eq`,
    `arborescenceWeightSum_eq_of_isKFoldCover_mapV_eq`,
    `arborescenceWeightSum_cross_mul_of_isKFoldCover`,
    `arborescenceWeightSum_div_eq_of_isKFoldCover`.
  - Theorem 3.6 (Chepuri et al., lines 287–292):
    `mul_arborescenceWeightSum_derivedGraph_eq`, `mul_arborescenceWeightSum_of_isKFoldCover_eq`,
    `arborescenceWeightSum_div_eq_det_coverVoltageLaplacian`,
    `arborescenceWeightSum_derivedGraph_div_eq`.
  - Definition 3.7 (`\label{lowerright}`, lines 311–318): `FiberTrivialization`,
    `FiberTrivialization.derived`, `coverDegreeMatrix`, `coverVoltageAdjMatrix`,
    `coverVoltageLaplacian`, `coverVoltageLaplacian_eq_voltageLaplacianMatrix`.
- **Section 1 & Section 4.2 (`main.tex` lines 159–165, 371–388)**:
  - Theorem 1.1 & equation `R(Γ̃) = (1/k) det L`: `voltageArborescenceRatio`,
    `arborescenceWeightSum_derivedGraph_div_eq_voltageArborescenceRatio`,
    `isProbabilityMeasure_uniformOn_voltage`, `hasLaw_eval_uniformOn_voltage`,
    `iIndepFun_eval_uniformOn_voltage`, `integral_voltageArborescenceRatio_of_iIndepFun`,
    `integral_derivedGraph_arborescenceWeightSum_of_iIndepFun`,
    `integral_derivedGraph_arborescenceQuotient_of_iIndepFun`,
    `integral_voltageArborescenceRatio_uniformOn`,
    `integral_derivedGraph_arborescenceWeightSum_uniformOn`,
    `integral_derivedGraph_arborescenceQuotient_uniformOn`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2412_12633

/-! ### 1. Sheet Trivializations and General $k$-Fold Covering Voltage Matrices -/

section CoverVoltageLaplacian

/-- Sheet-labeling trivialization of the vertex fibers of a directed multigraph projection
`π : Γ' → Γ`, identifying `W ≃ V × Fin k` compatibly with `π.mapV` (with `0 : Fin k` representing
base sheet $v_i^1$ and `NonZeroSheet k` representing non-base sheets $v_i^2, \dots, v_i^k$). -/
@[ext]
structure FiberTrivialization {V E W F : Type*} {Γ' : DirectedMultigraph W F}
    {Γ : DirectedMultigraph V E} (π : DigraphProj Γ' Γ) (k : ℕ) where
  /-- Equivalence identifying covering vertices with base-vertex and sheet pairs `V × Fin k`. -/
  equivV : W ≃ V × Fin k
  /-- Compatibility of the first coordinate with the base vertex projection `π.mapV`. -/
  proj_eq : ∀ w : W, (equivV w).1 = π.mapV w

/-- Applying `π.mapV` to `Φ.equivV.symm (v, x)` recovers the base vertex `v`. -/
@[simp, grind =]
theorem FiberTrivialization.symm_mapV {V E W F : Type*} {Γ' : DirectedMultigraph W F}
    {Γ : DirectedMultigraph V E} {π : DigraphProj Γ' Γ} {k : ℕ}
    (Φ : FiberTrivialization π k) (v : V) (x : Fin k) :
    π.mapV (Φ.equivV.symm (v, x)) = v := by
  rw [← Φ.proj_eq, Φ.equivV.apply_symm_apply]

/-- Canonical identity fiber trivialization on a permutation-voltage derived covering graph
`derivedGraph Γ ν`. -/
def FiberTrivialization.derived {V E : Type*} {k : ℕ} (Γ : DirectedMultigraph V E)
    (ν : E → Equiv.Perm (Fin k)) : FiberTrivialization (derivedProj Γ ν) k where
  equivV := Equiv.refl (V × Fin k)
  proj_eq := by intro w; rw [Equiv.refl_apply, derivedProj_mapV]

/-- Definitional expansion of `FiberTrivialization.derived`. -/
theorem FiberTrivialization.derived_def {V E : Type*} {k : ℕ} (Γ : DirectedMultigraph V E)
    (ν : E → Equiv.Perm (Fin k)) :
    FiberTrivialization.derived Γ ν =
      { equivV := Equiv.refl (V × Fin k)
        proj_eq := by intro w; rw [Equiv.refl_apply, derivedProj_mapV] } := by rfl

/-- Underlying vertex equivalence of `FiberTrivialization.derived`. -/
@[simp, grind =]
theorem FiberTrivialization.derived_equivV {V E : Type*} {k : ℕ} (Γ : DirectedMultigraph V E)
    (ν : E → Equiv.Perm (Fin k)) :
    (FiberTrivialization.derived Γ ν).equivV = Equiv.refl (V × Fin k) := by rfl

section CoverMatrixDefs

variable {V E W F R : Type*} [Fintype F] [DecidableEq W]

/-- Reduced $n(k-1) \times n(k-1)$ outgoing degree matrix $D$ of a covering digraph `(Γ', wt')`
with respect to a sheet trivialization `Φ : FiberTrivialization π k`. -/
def coverDegreeMatrix [DecidableEq V] [AddCommMonoid R] {Γ : DirectedMultigraph V E}
    (Γ' : DirectedMultigraph W F) (wt' : F → R) {π : DigraphProj Γ' Γ} {k : ℕ} [NeZero k]
    (Φ : FiberTrivialization π k) : Matrix (VoltageIndex V k) (VoltageIndex V k) R :=
  Matrix.diagonal fun p ↦ ∑ e' ∈ Γ'.outEdges (Φ.equivV.symm (p.1, p.2.1)), wt' e'

/-- Definitional expansion of `coverDegreeMatrix`. -/
theorem coverDegreeMatrix_def [DecidableEq V] [AddCommMonoid R] {Γ : DirectedMultigraph V E}
    (Γ' : DirectedMultigraph W F) (wt' : F → R) {π : DigraphProj Γ' Γ} {k : ℕ} [NeZero k]
    (Φ : FiberTrivialization π k) :
    coverDegreeMatrix Γ' wt' Φ =
      Matrix.diagonal fun p ↦ ∑ e' ∈ Γ'.outEdges (Φ.equivV.symm (p.1, p.2.1)), wt' e' := by rfl

/-- Entrywise evaluation of `coverDegreeMatrix`. -/
@[simp, grind =]
theorem coverDegreeMatrix_apply [DecidableEq V] [AddCommMonoid R] {Γ : DirectedMultigraph V E}
    (Γ' : DirectedMultigraph W F) (wt' : F → R) {π : DigraphProj Γ' Γ} {k : ℕ} [NeZero k]
    (Φ : FiberTrivialization π k) (p q : VoltageIndex V k) :
    coverDegreeMatrix Γ' wt' Φ p q =
      if p = q then ∑ e' ∈ Γ'.outEdges (Φ.equivV.symm (p.1, p.2.1)), wt' e' else 0 := by
  rw [coverDegreeMatrix_def, Matrix.diagonal_apply]

/-- Reduced $n(k-1) \times n(k-1)$ voltage adjacency matrix $\mathcal{A}$ of a covering digraph
`(Γ', wt')` with respect to a sheet trivialization `Φ : FiberTrivialization π k`, whose
`((v_i, t), (v_j, r))`-entry subtracts the weight of edges from $v_i^t$ to $v_j^1$ from the weight
of edges from $v_i^t$ to $v_j^r$. -/
def coverVoltageAdjMatrix [AddCommGroup R] {Γ : DirectedMultigraph V E}
    (Γ' : DirectedMultigraph W F) (wt' : F → R) {π : DigraphProj Γ' Γ} {k : ℕ} [NeZero k]
    (Φ : FiberTrivialization π k) : Matrix (VoltageIndex V k) (VoltageIndex V k) R :=
  Matrix.of fun p q ↦
    (∑ e' ∈ (Γ'.outEdges (Φ.equivV.symm (p.1, p.2.1))).filter
        (fun e' ↦ Γ'.tgt e' = Φ.equivV.symm (q.1, q.2.1)), wt' e') -
      (∑ e' ∈ (Γ'.outEdges (Φ.equivV.symm (p.1, p.2.1))).filter
        (fun e' ↦ Γ'.tgt e' = Φ.equivV.symm (q.1, 0)), wt' e')

/-- Definitional expansion of `coverVoltageAdjMatrix`. -/
theorem coverVoltageAdjMatrix_def [AddCommGroup R] {Γ : DirectedMultigraph V E}
    (Γ' : DirectedMultigraph W F) (wt' : F → R) {π : DigraphProj Γ' Γ} {k : ℕ} [NeZero k]
    (Φ : FiberTrivialization π k) :
    coverVoltageAdjMatrix Γ' wt' Φ = Matrix.of fun p q ↦
      (∑ e' ∈ (Γ'.outEdges (Φ.equivV.symm (p.1, p.2.1))).filter
          (fun e' ↦ Γ'.tgt e' = Φ.equivV.symm (q.1, q.2.1)), wt' e') -
        (∑ e' ∈ (Γ'.outEdges (Φ.equivV.symm (p.1, p.2.1))).filter
          (fun e' ↦ Γ'.tgt e' = Φ.equivV.symm (q.1, 0)), wt' e') := by rfl

/-- Entrywise evaluation of `coverVoltageAdjMatrix`. -/
@[simp, grind =]
theorem coverVoltageAdjMatrix_apply [AddCommGroup R] {Γ : DirectedMultigraph V E}
    (Γ' : DirectedMultigraph W F) (wt' : F → R) {π : DigraphProj Γ' Γ} {k : ℕ} [NeZero k]
    (Φ : FiberTrivialization π k) (p q : VoltageIndex V k) :
    coverVoltageAdjMatrix Γ' wt' Φ p q =
      (∑ e' ∈ (Γ'.outEdges (Φ.equivV.symm (p.1, p.2.1))).filter
          (fun e' ↦ Γ'.tgt e' = Φ.equivV.symm (q.1, q.2.1)), wt' e') -
        (∑ e' ∈ (Γ'.outEdges (Φ.equivV.symm (p.1, p.2.1))).filter
          (fun e' ↦ Γ'.tgt e' = Φ.equivV.symm (q.1, 0)), wt' e') := by rfl

/-- Reduced $n(k-1) \times n(k-1)$ voltage Laplacian $\mathcal{L} = D - \mathcal{A}$ of a covering
digraph `(Γ', wt')` with respect to a sheet trivialization `Φ : FiberTrivialization π k`. -/
def coverVoltageLaplacian [DecidableEq V] [AddCommGroup R] {Γ : DirectedMultigraph V E}
    (Γ' : DirectedMultigraph W F) (wt' : F → R) {π : DigraphProj Γ' Γ} {k : ℕ} [NeZero k]
    (Φ : FiberTrivialization π k) : Matrix (VoltageIndex V k) (VoltageIndex V k) R :=
  coverDegreeMatrix Γ' wt' Φ - coverVoltageAdjMatrix Γ' wt' Φ

/-- Definitional expansion of `coverVoltageLaplacian`. -/
theorem coverVoltageLaplacian_def [DecidableEq V] [AddCommGroup R] {Γ : DirectedMultigraph V E}
    (Γ' : DirectedMultigraph W F) (wt' : F → R) {π : DigraphProj Γ' Γ} {k : ℕ} [NeZero k]
    (Φ : FiberTrivialization π k) :
    coverVoltageLaplacian Γ' wt' Φ =
      coverDegreeMatrix Γ' wt' Φ - coverVoltageAdjMatrix Γ' wt' Φ := by rfl

/-- Entrywise decomposition of `coverVoltageLaplacian` into `coverDegreeMatrix` minus
`coverVoltageAdjMatrix`. -/
@[simp, grind =]
theorem coverVoltageLaplacian_apply [DecidableEq V] [AddCommGroup R] {Γ : DirectedMultigraph V E}
    (Γ' : DirectedMultigraph W F) (wt' : F → R) {π : DigraphProj Γ' Γ} {k : ℕ} [NeZero k]
    (Φ : FiberTrivialization π k) (p q : VoltageIndex V k) :
    coverVoltageLaplacian Γ' wt' Φ p q =
      coverDegreeMatrix Γ' wt' Φ p q - coverVoltageAdjMatrix Γ' wt' Φ p q := by rfl

end CoverMatrixDefs

private lemma sum_outEdges_derivedGraph {V E R : Type*} [Fintype E] [DecidableEq V]
    [AddCommMonoid R] {k : ℕ} (Γ : DirectedMultigraph V E) (wt : E → R)
    (ν : E → Equiv.Perm (Fin k)) (u : V) (x : Fin k) :
    ∑ e' ∈ (derivedGraph Γ ν).outEdges (u, x), derivedWeight wt e' = ∑ e ∈ Γ.outEdges u, wt e := by
  refine (Finset.sum_bij (fun e _ ↦ (e, x)) (fun e he ↦ ?_)
    (fun _ _ _ _ h ↦ congrArg Prod.fst h) (fun e' he' ↦ ?_)
    (fun e _ ↦ (derivedWeight_apply wt (e, x)).symm)).symm
  · rw [DirectedMultigraph.mem_outEdges] at he ⊢; rw [derivedGraph_src, he]
  · rw [DirectedMultigraph.mem_outEdges, derivedGraph_src, Prod.ext_iff] at he'
    exact ⟨e'.1, (DirectedMultigraph.mem_outEdges Γ u e'.1).mpr he'.1, Prod.ext rfl he'.2.symm⟩

private lemma sum_filter_outEdges_derivedGraph {V E R : Type*} [Fintype E] [DecidableEq V]
    [AddCommMonoid R] {k : ℕ} (Γ : DirectedMultigraph V E) (wt : E → R)
    (ν : E → Equiv.Perm (Fin k)) (u v : V) (x y : Fin k) :
    ∑ e' ∈ ((derivedGraph Γ ν).outEdges (u, x)).filter
        (fun e' ↦ (derivedGraph Γ ν).tgt e' = (v, y)), derivedWeight wt e' =
      ∑ e ∈ (Γ.outEdges u).filter (fun e ↦ Γ.tgt e = v ∧ ν e x = y), wt e := by
  refine (Finset.sum_bij (fun e _ ↦ (e, x)) (fun e he ↦ ?_)
    (fun _ _ _ _ h ↦ congrArg Prod.fst h) (fun e' he' ↦ ?_)
    (fun e _ ↦ (derivedWeight_apply wt (e, x)).symm)).symm
  · simp only [Finset.mem_filter, DirectedMultigraph.mem_outEdges] at he ⊢
    rw [derivedGraph_src, derivedGraph_tgt, he.1, he.2.1, he.2.2]; exact ⟨rfl, rfl⟩
  · simp only [Finset.mem_filter, DirectedMultigraph.mem_outEdges, derivedGraph_src,
      derivedGraph_tgt, Prod.ext_iff] at he'
    exact ⟨e'.1, Finset.mem_filter.mpr
      ⟨(DirectedMultigraph.mem_outEdges Γ u e'.1).mpr he'.1.1, he'.2.1, he'.1.2 ▸ he'.2.2⟩,
      Prod.ext rfl he'.1.2.symm⟩

/-- On `derivedGraph Γ ν` with `FiberTrivialization.derived`, `coverDegreeMatrix` coincides with
`voltageDegreeMatrix Γ wt k`. -/
theorem coverDegreeMatrix_derived {V E R : Type*} [Fintype E] [DecidableEq V] [AddCommMonoid R]
    {k : ℕ} [NeZero k] (Γ : DirectedMultigraph V E) (wt : E → R) (ν : E → Equiv.Perm (Fin k)) :
    coverDegreeMatrix (derivedGraph Γ ν) (derivedWeight wt) (FiberTrivialization.derived Γ ν) =
      voltageDegreeMatrix Γ wt k := by
  ext p q
  rw [coverDegreeMatrix_apply, voltageDegreeMatrix_apply, FiberTrivialization.derived_equivV,
    Equiv.refl_symm, Equiv.refl_apply]
  by_cases hpq : p = q
  · rw [ite_eq_left hpq, ite_eq_left hpq, sum_outEdges_derivedGraph]
  · rw [ite_eq_right hpq, ite_eq_right hpq]

/-- On `derivedGraph Γ ν` with `FiberTrivialization.derived`, `coverVoltageAdjMatrix` coincides
with `voltageAdjMatrix Γ wt ν`. -/
theorem coverVoltageAdjMatrix_derived {V E R : Type*} [Fintype E] [DecidableEq V] [CommRing R]
    {k : ℕ} [NeZero k] (Γ : DirectedMultigraph V E) (wt : E → R) (ν : E → Equiv.Perm (Fin k)) :
    coverVoltageAdjMatrix (derivedGraph Γ ν) (derivedWeight wt) (FiberTrivialization.derived Γ ν) =
      voltageAdjMatrix Γ wt ν := by
  ext p q
  rw [coverVoltageAdjMatrix_apply, voltageAdjMatrix_apply, FiberTrivialization.derived_equivV,
    Equiv.refl_symm, Equiv.refl_apply, Equiv.refl_apply, Equiv.refl_apply,
    sum_filter_outEdges_derivedGraph, sum_filter_outEdges_derivedGraph]

/-- On `derivedGraph Γ ν` with `FiberTrivialization.derived`, `coverVoltageLaplacian` coincides
with `voltageLaplacianMatrix Γ wt ν`. -/
theorem coverVoltageLaplacian_derived {V E R : Type*} [Fintype E] [DecidableEq V] [CommRing R]
    {k : ℕ} [NeZero k] (Γ : DirectedMultigraph V E) (wt : E → R) (ν : E → Equiv.Perm (Fin k)) :
    coverVoltageLaplacian (derivedGraph Γ ν) (derivedWeight wt) (FiberTrivialization.derived Γ ν) =
      voltageLaplacianMatrix Γ wt ν := by
  rw [coverVoltageLaplacian_def, voltageLaplacianMatrix_def, coverDegreeMatrix_derived,
    coverVoltageAdjMatrix_derived]

section InducedVoltage

variable {V E W F R : Type*} [Fintype E] [Fintype W] [Fintype F]
  [DecidableEq V] [DecidableEq E] [DecidableEq W]
  {Γ' : DirectedMultigraph W F} {wt' : F → R} {Γ : DirectedMultigraph V E} {wt : E → R}
  {π : DigraphProj Γ' Γ} {k : ℕ}

private lemma exists_unique_outEdge_lift (Φ : FiberTrivialization π k)
    (hcov : IsKFoldCover Γ' wt' Γ wt π k) (e : E) (x : Fin k) :
    ∃ e' : F, e' ∈ Γ'.outEdges (Φ.equivV.symm (Γ.src e, x)) ∧ π.mapE e' = e :=
  (((isKFoldCover_def Γ' wt' Γ wt π k).mp hcov).2.2.2 (Φ.equivV.symm (Γ.src e, x))).1.2.2
    (by rw [Finset.mem_coe, DirectedMultigraph.mem_outEdges, Φ.symm_mapV])

private noncomputable def liftOutEdge (Φ : FiberTrivialization π k)
    (hcov : IsKFoldCover Γ' wt' Γ wt π k) (e : E) (x : Fin k) : F :=
  Classical.choose (exists_unique_outEdge_lift Φ hcov e x)

private lemma liftOutEdge_mem (Φ : FiberTrivialization π k)
    (hcov : IsKFoldCover Γ' wt' Γ wt π k) (e : E) (x : Fin k) :
    liftOutEdge Φ hcov e x ∈ Γ'.outEdges (Φ.equivV.symm (Γ.src e, x)) :=
  (Classical.choose_spec (exists_unique_outEdge_lift Φ hcov e x)).1

private lemma liftOutEdge_src (Φ : FiberTrivialization π k)
    (hcov : IsKFoldCover Γ' wt' Γ wt π k) (e : E) (x : Fin k) :
    Γ'.src (liftOutEdge Φ hcov e x) = Φ.equivV.symm (Γ.src e, x) :=
  (Γ'.mem_outEdges _ _).mp (liftOutEdge_mem Φ hcov e x)

private lemma liftOutEdge_mapE (Φ : FiberTrivialization π k)
    (hcov : IsKFoldCover Γ' wt' Γ wt π k) (e : E) (x : Fin k) :
    π.mapE (liftOutEdge Φ hcov e x) = e :=
  (Classical.choose_spec (exists_unique_outEdge_lift Φ hcov e x)).2

private lemma eq_liftOutEdge_of_src_of_mapE (Φ : FiberTrivialization π k)
    (hcov : IsKFoldCover Γ' wt' Γ wt π k) {e : E} {x : Fin k} {e' : F}
    (hs : Γ'.src e' = Φ.equivV.symm (Γ.src e, x)) (hm : π.mapE e' = e) :
    e' = liftOutEdge Φ hcov e x :=
  (((isKFoldCover_def Γ' wt' Γ wt π k).mp hcov).2.2.2 (Φ.equivV.symm (Γ.src e, x))).1.2.1
    ((Γ'.mem_outEdges _ _).mpr hs) (liftOutEdge_mem Φ hcov e x)
    (hm.trans (liftOutEdge_mapE Φ hcov e x).symm)

private lemma inducedVoltage_fun_injective (Φ : FiberTrivialization π k)
    (hcov : IsKFoldCover Γ' wt' Γ wt π k) (e : E) :
    Function.Injective (fun x : Fin k ↦ (Φ.equivV (Γ'.tgt (liftOutEdge Φ hcov e x))).2) := by
  intro x₁ x₂ hEq
  have hfst (x : Fin k) : (Φ.equivV (Γ'.tgt (liftOutEdge Φ hcov e x))).1 = Γ.tgt e := by
    rw [Φ.proj_eq, ← π.map_tgt, liftOutEdge_mapE]
  have hw : Γ'.tgt (liftOutEdge Φ hcov e x₁) = Γ'.tgt (liftOutEdge Φ hcov e x₂) :=
    Φ.equivV.injective (Prod.ext ((hfst x₁).trans (hfst x₂).symm) hEq)
  let w' := Γ'.tgt (liftOutEdge Φ hcov e x₂)
  have hbij := ((isKFoldCover_def Γ' wt' Γ wt π k).mp hcov).2.2.2 w'
  have he_eq : liftOutEdge Φ hcov e x₁ = liftOutEdge Φ hcov e x₂ :=
    hbij.2.2.1 ((Γ'.mem_inEdges w' _).mpr hw) ((Γ'.mem_inEdges w' _).mpr rfl)
      ((liftOutEdge_mapE Φ hcov e x₁).trans (liftOutEdge_mapE Φ hcov e x₂).symm)
  have hsrc_eq : (Γ.src e, x₁) = (Γ.src e, x₂) := by
    calc (Γ.src e, x₁) = Φ.equivV (Γ'.src (liftOutEdge Φ hcov e x₁)) := by
          rw [liftOutEdge_src, Φ.equivV.apply_symm_apply]
      _ = Φ.equivV (Γ'.src (liftOutEdge Φ hcov e x₂)) := by rw [he_eq]
      _ = (Γ.src e, x₂) := by rw [liftOutEdge_src, Φ.equivV.apply_symm_apply]
  exact congrArg Prod.snd hsrc_eq

/-- Gross–Tucker permutation voltage `E → Equiv.Perm (Fin k)` induced by a `k`-fold covering
`hcov : IsKFoldCover Γ' wt' Γ wt π k` and a vertex-fiber trivialization `Φ`. -/
noncomputable def FiberTrivialization.inducedVoltage (Φ : FiberTrivialization π k)
    (hcov : IsKFoldCover Γ' wt' Γ wt π k) : E → Equiv.Perm (Fin k) :=
  fun e ↦ Equiv.ofBijective (fun x ↦ (Φ.equivV (Γ'.tgt (liftOutEdge Φ hcov e x))).2)
    (Finite.injective_iff_bijective.mp (inducedVoltage_fun_injective Φ hcov e))

/-- Bundled covering isomorphism from `(Γ', wt', π)` to the derived covering graph of
`Φ.inducedVoltage hcov` whose vertex equivalence is `Φ.equivV`. -/
noncomputable def FiberTrivialization.toDigraphCoverIso (Φ : FiberTrivialization π k)
    (hcov : IsKFoldCover Γ' wt' Γ wt π k) :
    DigraphCoverIso Γ' wt' π
      (derivedGraph Γ (Φ.inducedVoltage hcov)) (derivedWeight wt)
      (derivedProj Γ (Φ.inducedVoltage hcov)) where
  equivV := Φ.equivV
  equivE :=
    { toFun := fun e' ↦ (π.mapE e', (Φ.equivV (Γ'.src e')).2)
      invFun := fun p ↦ liftOutEdge Φ hcov p.1 p.2
      left_inv := fun e' ↦ (eq_liftOutEdge_of_src_of_mapE Φ hcov
        (Φ.equivV.injective (by
          rw [Φ.equivV.apply_symm_apply]
          exact Prod.ext ((Φ.proj_eq _).trans (π.map_src e').symm) rfl)) rfl).symm
      right_inv := fun ⟨e, x⟩ ↦ Prod.ext (liftOutEdge_mapE Φ hcov e x)
        (by dsimp only; rw [liftOutEdge_src, Φ.equivV.apply_symm_apply]) }
  map_src e' := by
    rw [derivedGraph_src]; exact Prod.ext ((π.map_src e').trans (Φ.proj_eq _).symm) rfl
  map_tgt e' := by
    rw [derivedGraph_tgt]
    have he' : e' = liftOutEdge Φ hcov (π.mapE e') (Φ.equivV (Γ'.src e')).2 :=
      eq_liftOutEdge_of_src_of_mapE Φ hcov (Φ.equivV.injective (by
        rw [Φ.equivV.apply_symm_apply]
        exact Prod.ext ((Φ.proj_eq _).trans (π.map_src e').symm) rfl)) rfl
    refine Prod.ext ((π.map_tgt e').trans (Φ.proj_eq _).symm) ?_
    change (Φ.equivV (Γ'.tgt (liftOutEdge Φ hcov (π.mapE e') (Φ.equivV (Γ'.src e')).2))).2 =
      (Φ.equivV (Γ'.tgt e')).2
    rw [← he']
  map_wt e' := by
    rw [derivedWeight_apply]; exact (((isKFoldCover_def Γ' wt' Γ wt π k).mp hcov).2.2.1 e').symm
  proj_mapV v' := by rw [derivedProj_mapV, Φ.proj_eq]
  proj_mapE _ := by rw [derivedProj_mapE]; rfl

/-- The vertex equivalence of `Φ.toDigraphCoverIso hcov` is `Φ.equivV`. -/
@[simp, grind =]
theorem FiberTrivialization.toDigraphCoverIso_equivV (Φ : FiberTrivialization π k)
    (hcov : IsKFoldCover Γ' wt' Γ wt π k) :
    (Φ.toDigraphCoverIso hcov).equivV = Φ.equivV := by rfl

end InducedVoltage

private lemma sum_filter_outEdges_digraphCoverIso {V E R W₁ F₁ W₂ F₂ : Type*}
    [Fintype F₁] [Fintype F₂] [DecidableEq W₁] [DecidableEq W₂] [AddCommMonoid R]
    {Γ : DirectedMultigraph V E}
    {Γ₁ : DirectedMultigraph W₁ F₁} {wt₁ : F₁ → R} {π₁ : DigraphProj Γ₁ Γ}
    {Γ₂ : DirectedMultigraph W₂ F₂} {wt₂ : F₂ → R} {π₂ : DigraphProj Γ₂ Γ}
    (iso : DigraphCoverIso Γ₁ wt₁ π₁ Γ₂ wt₂ π₂) (u₁ v₁ : W₁) :
    ∑ e₁ ∈ (Γ₁.outEdges u₁).filter (fun e₁ ↦ Γ₁.tgt e₁ = v₁), wt₁ e₁ =
      ∑ e₂ ∈ (Γ₂.outEdges (iso.equivV u₁)).filter (fun e₂ ↦ Γ₂.tgt e₂ = iso.equivV v₁),
        wt₂ e₂ := by
  refine Finset.sum_bij (fun e₁ _ ↦ iso.equivE e₁) (fun e₁ he₁ ↦ ?_)
    (fun _ _ _ _ h ↦ iso.equivE.injective h) (fun e₂ he₂ ↦ ?_)
    (fun e₁ _ ↦ (iso.map_wt e₁).symm)
  · simp only [Finset.mem_filter, DirectedMultigraph.mem_outEdges] at he₁ ⊢
    rw [iso.map_src, iso.map_tgt, he₁.1, he₁.2]; exact ⟨rfl, rfl⟩
  · simp only [Finset.mem_filter, DirectedMultigraph.mem_outEdges] at he₂
    refine ⟨iso.equivE.symm e₂, Finset.mem_filter.mpr ⟨?_, ?_⟩, iso.equivE.apply_symm_apply e₂⟩
    · rw [DirectedMultigraph.mem_outEdges]
      exact iso.equivV.injective (by rw [← iso.map_src, iso.equivE.apply_symm_apply, he₂.1])
    · exact iso.equivV.injective (by rw [← iso.map_tgt, iso.equivE.apply_symm_apply, he₂.2])

/-- For any `k`-fold cover `hcov` and sheet trivialization `Φ`, `coverDegreeMatrix Γ' wt' Φ`
coincides with the deterministic `voltageDegreeMatrix Γ wt k`. -/
theorem coverDegreeMatrix_eq_voltageDegreeMatrix {V E W F R : Type*}
    [Fintype E] [Fintype W] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq W]
    [AddCommMonoid R] {Γ' : DirectedMultigraph W F} {wt' : F → R}
    {Γ : DirectedMultigraph V E} {wt : E → R} {π : DigraphProj Γ' Γ} {k : ℕ} [NeZero k]
    (hcov : IsKFoldCover Γ' wt' Γ wt π k) (Φ : FiberTrivialization π k) :
    coverDegreeMatrix Γ' wt' Φ = voltageDegreeMatrix Γ wt k := by
  ext p q
  rw [coverDegreeMatrix_apply, voltageDegreeMatrix_apply]
  by_cases hpq : p = q
  · rw [ite_eq_left hpq, ite_eq_left hpq, hcov.sum_outEdges_wt_eq, Φ.symm_mapV]
  · rw [ite_eq_right hpq, ite_eq_right hpq]

/-- For any `k`-fold cover `hcov` and sheet trivialization `Φ`, `coverVoltageAdjMatrix Γ' wt' Φ`
coincides with `voltageAdjMatrix Γ wt (Φ.inducedVoltage hcov)`. -/
theorem coverVoltageAdjMatrix_eq_voltageAdjMatrix {V E W F R : Type*}
    [Fintype E] [Fintype W] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq W]
    [CommRing R] {Γ' : DirectedMultigraph W F} {wt' : F → R}
    {Γ : DirectedMultigraph V E} {wt : E → R} {π : DigraphProj Γ' Γ} {k : ℕ} [NeZero k]
    (hcov : IsKFoldCover Γ' wt' Γ wt π k) (Φ : FiberTrivialization π k) :
    coverVoltageAdjMatrix Γ' wt' Φ = voltageAdjMatrix Γ wt (Φ.inducedVoltage hcov) := by
  let iso := Φ.toDigraphCoverIso hcov
  rw [← coverVoltageAdjMatrix_derived Γ wt (Φ.inducedVoltage hcov)]
  ext p q
  rw [coverVoltageAdjMatrix_apply, coverVoltageAdjMatrix_apply,
    FiberTrivialization.derived_equivV, Equiv.refl_symm, Equiv.refl_apply, Equiv.refl_apply,
    Equiv.refl_apply]
  have h1 := sum_filter_outEdges_digraphCoverIso iso
    (Φ.equivV.symm (p.1, p.2.1)) (Φ.equivV.symm (q.1, q.2.1))
  have h0 := sum_filter_outEdges_digraphCoverIso iso
    (Φ.equivV.symm (p.1, p.2.1)) (Φ.equivV.symm (q.1, 0))
  simp only [iso, FiberTrivialization.toDigraphCoverIso_equivV, Equiv.apply_symm_apply] at h1 h0
  rw [h1, h0]

/-- For any `k`-fold cover `hcov` and sheet trivialization `Φ`, `coverVoltageLaplacian Γ' wt' Φ`
coincides with `voltageLaplacianMatrix Γ wt (Φ.inducedVoltage hcov)`. -/
theorem coverVoltageLaplacian_eq_voltageLaplacianMatrix {V E W F R : Type*}
    [Fintype E] [Fintype W] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq W]
    [CommRing R] {Γ' : DirectedMultigraph W F} {wt' : F → R}
    {Γ : DirectedMultigraph V E} {wt : E → R} {π : DigraphProj Γ' Γ} {k : ℕ} [NeZero k]
    (hcov : IsKFoldCover Γ' wt' Γ wt π k) (Φ : FiberTrivialization π k) :
    coverVoltageLaplacian Γ' wt' Φ = voltageLaplacianMatrix Γ wt (Φ.inducedVoltage hcov) := by
  rw [coverVoltageLaplacian_def, voltageLaplacianMatrix_def,
    coverDegreeMatrix_eq_voltageDegreeMatrix hcov Φ,
    coverVoltageAdjMatrix_eq_voltageAdjMatrix hcov Φ]

end CoverVoltageLaplacian

/-! ### 2. Root-Invariance and the Chepuri et al. Arborescence Ratio Formula -/

section ArborescenceRatioFormula

/-- Summing `laplacianMatrix (derivedGraph Γ ν) (derivedWeight wt)` over all sheets `x : Fin k` in
the source fiber above `u` recovers the `(u, v)`-entry of the base Laplacian `laplacianMatrix Γ wt`
for every target sheet `r : Fin k`. -/
theorem sum_fiber_laplacianMatrix_derivedGraph {V E R : Type*} [Fintype E] [DecidableEq V]
    [AddCommGroup R] {k : ℕ} (Γ : DirectedMultigraph V E) (wt : E → R)
    (ν : E → Equiv.Perm (Fin k)) (u v : V) (r : Fin k) :
    ∑ x : Fin k, laplacianMatrix (derivedGraph Γ ν) (derivedWeight wt) (u, x) (v, r) =
      laplacianMatrix Γ wt u v := by
  simp only [laplacianMatrix_apply, Finset.sum_sub_distrib]
  have hdeg : ∑ x : Fin k, degreeMatrix (derivedGraph Γ ν) (derivedWeight wt) (u, x) (v, r) =
      degreeMatrix Γ wt u v := by
    by_cases huv : u = v
    · subst huv
      rw [Finset.sum_eq_single r
        (fun x _ hxr ↦ degreeMatrix_apply_ne _ _ (fun h ↦ hxr (congrArg Prod.snd h)))
        (fun hr ↦ absurd (Finset.mem_univ r) hr),
        degreeMatrix_apply_same, degreeMatrix_apply_same, sum_outEdges_derivedGraph]
    · rw [degreeMatrix_apply_ne _ _ huv]
      exact Finset.sum_eq_zero fun x _ ↦
        degreeMatrix_apply_ne _ _ (fun h ↦ huv (congrArg Prod.fst h))
  have hadj : ∑ x : Fin k, adjacencyMatrix (derivedGraph Γ ν) (derivedWeight wt) (u, x) (v, r) =
      adjacencyMatrix Γ wt u v := by
    simp only [adjacencyMatrix_apply, sum_filter_outEdges_derivedGraph]
    let s : Finset E := (Γ.outEdges u).filter (fun e ↦ Γ.tgt e = v)
    have hfilt (x : Fin k) :
        ∑ e ∈ (Γ.outEdges u).filter (fun e ↦ Γ.tgt e = v ∧ ν e x = r), wt e =
          ∑ e ∈ s, if ν e x = r then wt e else 0 := by
      rw [← Finset.filter_filter, ← Finset.sum_filter]
    simp_rw [hfilt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hne_imp (x : Fin k) (hne : x ≠ (ν e).symm r) : ν e x ≠ r :=
      fun hx ↦ hne ((ν e).injective (hx.trans ((ν e).apply_symm_apply r).symm))
    rw [Finset.sum_eq_single ((ν e).symm r) (fun x _ hne ↦ ite_eq_right (hne_imp x hne))
      (fun hm ↦ absurd (Finset.mem_univ _) hm), ite_eq_left ((ν e).apply_symm_apply r)]
  rw [hdeg, hadj]

private lemma sum_arborescenceWeightSum_mul_laplacianMatrix_derivedGraph {V E R : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [CommRing R] {k : ℕ}
    (Γ : DirectedMultigraph V E) (wt : E → R) (ν : E → Equiv.Perm (Fin k)) (q : V × Fin k) :
    ∑ p : V × Fin k,
      Γ.arborescenceWeightSum wt p.1 *
        laplacianMatrix (derivedGraph Γ ν) (derivedWeight wt) p q = 0 := by
  rcases q with ⟨v, r⟩
  let _ : Nonempty V := ⟨v⟩
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, sum_fiber_laplacianMatrix_derivedGraph,
    laplacianMatrix_eq_outLaplacianMatrix]
  have hadj (u : V) : Γ.arborescenceWeightSum wt u = (Γ.outLaplacianMatrix wt).adjugate v u :=
    (Γ.adjugate_outLaplacianMatrix wt v u).symm
  simp_rw [hadj]
  change ((Γ.outLaplacianMatrix wt).adjugate * Γ.outLaplacianMatrix wt) v v = 0
  rw [Matrix.adjugate_mul, Γ.det_outLaplacianMatrix_eq_zero wt, zero_smul, Matrix.zero_apply]

/-- Universal Galashin–Pylyavskyy cross-root identity for derived covering graphs over any
commutative ring `R`: for all `z₁, z₂ : V × Fin k`,
`A_{z₂.1}(Γ) * A_{z₁}(Γ̃) = A_{z₁.1}(Γ) * A_{z₂}(Γ̃)`. -/
theorem derivedGraph_arborescenceWeightSum_cross_mul {V E R : Type*}
    [Finite V] [Fintype E] [CommRing R] {k : ℕ}
    (Γ : DirectedMultigraph V E) (wt : E → R) (ν : E → Equiv.Perm (Fin k))
    (z₁ z₂ : V × Fin k) :
    Γ.arborescenceWeightSum wt z₂.1 *
        (derivedGraph Γ ν).arborescenceWeightSum (derivedWeight wt) z₁ =
      Γ.arborescenceWeightSum wt z₁.1 *
        (derivedGraph Γ ν).arborescenceWeightSum (derivedWeight wt) z₂ := by
  classical
  cases nonempty_fintype V
  rcases eq_or_ne z₂ z₁ with rfl | hz
  · rfl
  · let L := laplacianMatrix (derivedGraph Γ ν) (derivedWeight wt)
    let y : V × Fin k → R := fun p ↦ Γ.arborescenceWeightSum wt p.1
    let e₁ : V × Fin k → R := Pi.single z₁ (1 : R)
    let Q := L.updateRow z₁ e₁
    have hdet_update (p r : V × Fin k) :
        (L.updateRow r (Pi.single p (1 : R))).det =
          (derivedGraph Γ ν).arborescenceWeightSum (derivedWeight wt) r := by
      dsimp only [L]
      rw [laplacianMatrix_eq_outLaplacianMatrix, ← Matrix.adjugate_apply,
        DirectedMultigraph.adjugate_outLaplacianMatrix]
    have hsumQ : (∑ p : V × Fin k, y p • Q p) = y z₁ • e₁ + (-y z₁) • L z₁ := by
      ext q
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hker := sum_arborescenceWeightSum_mul_laplacianMatrix_derivedGraph Γ wt ν q
      have hdiff : (∑ p : V × Fin k, y p * Q p q) - (∑ p : V × Fin k, y p * L p q) =
          y z₁ * e₁ q - y z₁ * L z₁ q := by
        rw [← Finset.sum_sub_distrib,
          Finset.sum_eq_single z₁ (fun p _ hpz₁ ↦ by simp [Q, Matrix.updateRow_ne hpz₁])
            (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        simp [Q]
      rw [hker, sub_zero] at hdiff
      rw [hdiff]; ring
    have hsum_det := Matrix.det_updateRow_sum Q z₂ y
    rw [hsumQ, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
      smul_eq_mul, hdet_update z₁ z₁] at hsum_det
    have hdup : (Q.updateRow z₂ e₁).det = 0 := by
      refine Matrix.det_zero_of_row_eq hz (funext fun q ↦ ?_)
      rw [Matrix.updateRow_self]; dsimp only [Q]
      rw [Matrix.updateRow_ne hz.symm, Matrix.updateRow_self]
    let R' := Q.updateRow z₂ (L z₁)
    have hswap_mat : R'.submatrix (Equiv.swap z₁ z₂) id = L.updateRow z₂ e₁ := by
      ext p q
      simp only [Matrix.submatrix_apply, id_eq]
      rcases eq_or_ne p z₁ with rfl | hp1
      · rw [Equiv.swap_apply_left]; dsimp only [R']
        rw [Matrix.updateRow_self, Matrix.updateRow_ne hz.symm]
      · rcases eq_or_ne p z₂ with rfl | hp2
        · rw [Equiv.swap_apply_right, Matrix.updateRow_self]; dsimp only [R', Q]
          rw [Matrix.updateRow_ne hz.symm, Matrix.updateRow_self]
        · rw [Equiv.swap_apply_of_ne_of_ne hp1 hp2]; dsimp only [R', Q]
          rw [Matrix.updateRow_ne hp2, Matrix.updateRow_ne hp1, Matrix.updateRow_ne hp2]
    have hswap_det := Matrix.det_permute (Equiv.swap z₁ z₂) R'
    rw [hswap_mat, hdet_update z₁ z₂, Equiv.Perm.sign_swap hz.symm] at hswap_det
    push_cast at hswap_det
    have hR'_det : R'.det = -(derivedGraph Γ ν).arborescenceWeightSum (derivedWeight wt) z₂ := by
      linear_combination hswap_det
    change y z₁ * (Q.updateRow z₂ e₁).det + (-y z₁) * R'.det = _ at hsum_det
    rw [hdup, mul_zero, zero_add, hR'_det] at hsum_det
    linear_combination -hsum_det

private lemma reachesIn_map_digraphProj {V E W F : Type*} [Fintype E]
    {Γ' : DirectedMultigraph W F} {Γ : DirectedMultigraph V E} (π : DigraphProj Γ' Γ)
    {T' : Finset F} {w₁ w₂ : W} (h : Γ'.ReachesIn T' w₁ w₂) :
    Γ.ReachesIn Finset.univ (π.mapV w₁) (π.mapV w₂) := by
  rw [DirectedMultigraph.reachesIn_def] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨e', _, hs, ht⟩
    exact ih.tail ⟨π.mapE e', Finset.mem_univ _, by rw [π.map_src, hs], by rw [π.map_tgt, ht]⟩

private lemma first_step_of_directedWalk {V E : Type*} {G : DirectedMultigraph V E}
    {T : Finset E} {a b : V} (hab : a ≠ b) (w : G.DirectedWalk T a b) :
    ∃ e : E, G.src e = a ∧ ∃ p : G.DirectedWalk T (G.tgt e) b, w.length = p.length + 1 := by
  cases w with
  | nil _ => exact absurd rfl hab
  | cons e _ hs ht p => subst ht; exact ⟨e, hs, p, rfl⟩

private lemma exists_isInArborescence_of_forall_reachesIn {V E : Type*} [Finite V] [Fintype E]
    {G : DirectedMultigraph V E} {v : V} (hreach : ∀ u : V, G.ReachesIn Finset.univ u v) :
    ∃ T : Finset E, G.IsInArborescence v T := by
  classical
  cases nonempty_fintype V
  have hex_len (u : V) : ∃ n : ℕ, ∃ w : G.DirectedWalk Finset.univ u v, w.length = n := by
    obtain ⟨w⟩ := (G.reachesIn_iff_nonempty_directedWalk Finset.univ u v).mp (hreach u)
    exact ⟨w.length, w, rfl⟩
  let dist : V → ℕ := fun u ↦ Nat.find (hex_len u)
  have hex_edge (u : {u : V // u ≠ v}) : ∃ e : E, G.src e = u.1 ∧ dist (G.tgt e) < dist u.1 := by
    obtain ⟨w, hw⟩ := Nat.find_spec (hex_len u.1)
    obtain ⟨e, hs, p, hlen⟩ := first_step_of_directedWalk u.2 w
    have hle : dist (G.tgt e) ≤ p.length := Nat.find_le ⟨p, rfl⟩
    have hdu : dist u.1 = p.length + 1 := hw.symm.trans hlen
    exact ⟨e, hs, by omega⟩
  let φ : {u : V // u ≠ v} → E := fun u ↦ Classical.choose (hex_edge u)
  have hstep (n : ℕ) : ∀ x : V, dist x = n →
      Relation.ReflTransGen (fun a b ↦ ∃ hv : a ≠ v, G.tgt (φ ⟨a, hv⟩) = b) x v := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hdx
      by_cases hx : x = v
      · subst hx; exact Relation.ReflTransGen.refl
      · have hlt : dist (G.tgt (φ ⟨x, hx⟩)) < n :=
          hdx ▸ (Classical.choose_spec (hex_edge ⟨x, hx⟩)).2
        exact Relation.ReflTransGen.head ⟨hx, rfl⟩ (ih _ hlt _ rfl)
  have hacyc : G.IsAcyclicChoice v φ :=
    (DirectedMultigraph.isAcyclicChoice_def G v φ).mpr
      ⟨fun u ↦ (Classical.choose_spec (hex_edge u)).1, fun u ↦ hstep (dist u.1) u.1 rfl⟩
  exact ⟨((G.inArborescenceEquivAcyclicChoice v).symm ⟨φ, hacyc⟩).1,
    ((G.inArborescenceEquivAcyclicChoice v).symm ⟨φ, hacyc⟩).2⟩

/-- Same-fiber invariance for derived covering graphs over any commutative ring `R`: the weighted
arborescence sum `(derivedGraph Γ ν).arborescenceWeightSum (derivedWeight wt) (v, r)` is
independent of the sheet `r : Fin k` above `v`. -/
theorem derivedGraph_arborescenceWeightSum_sheet_eq {V E R : Type*}
    [Finite V] [Fintype E] [CommRing R] {k : ℕ}
    (Γ : DirectedMultigraph V E) (wt : E → R) (ν : E → Equiv.Perm (Fin k))
    (v : V) (r₁ r₂ : Fin k) :
    (derivedGraph Γ ν).arborescenceWeightSum (derivedWeight wt) (v, r₁) =
      (derivedGraph Γ ν).arborescenceWeightSum (derivedWeight wt) (v, r₂) := by
  classical
  cases nonempty_fintype V
  by_cases hex : ∃ T : Finset E, Γ.IsInArborescence v T
  · let X : E → MvPolynomial E ℤ := MvPolynomial.X
    have hcross := derivedGraph_arborescenceWeightSum_cross_mul Γ X ν (v, r₁) (v, r₂)
    dsimp only at hcross
    rw [← DirectedMultigraph.arborescencePoly_def] at hcross
    have hEqPoly := mul_left_cancel₀ ((Γ.arborescencePoly_ne_zero_iff ℤ v).mpr hex) hcross
    let φ : MvPolynomial E ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) wt
    have hcomp : φ ∘ derivedWeight (k := k) X = derivedWeight wt := by ext p; simp [φ, X]
    have hmap := congrArg φ hEqPoly
    rw [DirectedMultigraph.arborescenceWeightSum_map, DirectedMultigraph.arborescenceWeightSum_map,
      hcomp] at hmap
    exact hmap
  · have hno_lift (r : Fin k) :
        (derivedGraph Γ ν).arborescenceWeightSum (derivedWeight wt) (v, r) = 0 := by
      rw [DirectedMultigraph.arborescenceWeightSum_def]
      refine Finset.sum_eq_zero fun T' hT' ↦ ?_
      exfalso
      have hArb := (DirectedMultigraph.isInArborescence_def _ _ _).mp (Finset.mem_filter.mp hT').2
      exact hex (exists_isInArborescence_of_forall_reachesIn fun u ↦ by
        simpa using reachesIn_map_digraphProj (derivedProj Γ ν) (hArb.2.2 (u, r)))
    rw [hno_lift r₁, hno_lift r₂]

private def sheetSplitEquiv (V : Type*) (k : ℕ) [NeZero k] :
    V ⊕ VoltageIndex V k ≃ V × Fin k where
  toFun | Sum.inl u => (u, 0) | Sum.inr p => (p.1, p.2.1)
  invFun p := if hx : p.2 = 0 then Sum.inl p.1 else Sum.inr (p.1, ⟨p.2, hx⟩)
  left_inv | Sum.inl _ => dite_eq_left rfl | Sum.inr (_, ⟨_, hx⟩) => dite_eq_right hx
  right_inv := fun ⟨_, x⟩ ↦ by by_cases hx : x = 0 <;> [ (subst hx; simp); simp [hx] ]

private lemma add_sum_nonZeroSheet {R : Type*} [AddCommMonoid R] {k : ℕ} [NeZero k]
    (f : Fin k → R) :
    f 0 + ∑ t : NonZeroSheet k, f t.1 = ∑ x : Fin k, f x := by
  have hsub : ∑ t : NonZeroSheet k, f t.1 = ∑ x ∈ Finset.univ.erase (0 : Fin k), f x :=
    Finset.sum_bij (fun t _ ↦ t.1) (fun t _ ↦ Finset.mem_erase.mpr ⟨t.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hsub, Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin k))]

private lemma det_updateRow_finset_sum {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (i : ι) {α : Type*} (s : Finset α) (f : α → ι → R) :
    (M.updateRow i (∑ a ∈ s, f a)).det = ∑ a ∈ s, (M.updateRow i (f a)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact Matrix.det_eq_zero_of_row_eq_zero i (fun _ ↦ by simp)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.det_updateRow_add, ih]

/-- Division-free Chepuri et al. determinant identity for derived covering graphs over any
commutative ring `R`: for all `v : V` and `x : Fin k` (`[NeZero k]`),
`k * A_{(v, x)}(Γ̃) = A_v(Γ) * det(voltageLaplacianMatrix Γ wt ν)`. -/
theorem mul_arborescenceWeightSum_derivedGraph_eq {V E R : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [CommRing R] {k : ℕ} [NeZero k]
    (Γ : DirectedMultigraph V E) (wt : E → R) (ν : E → Equiv.Perm (Fin k))
    (v : V) (x : Fin k) :
    (k : R) * (derivedGraph Γ ν).arborescenceWeightSum (derivedWeight wt) (v, x) =
      Γ.arborescenceWeightSum wt v * (voltageLaplacianMatrix Γ wt ν).det := by
  rw [derivedGraph_arborescenceWeightSum_sheet_eq Γ wt ν v x 0]
  let L := laplacianMatrix (derivedGraph Γ ν) (derivedWeight wt)
  let rowV : V × Fin k → R := fun q ↦ if q.1 = v then 1 else 0
  let N := L.updateRow (v, 0) rowV
  have hrowV : rowV = ∑ y : Fin k, Pi.single (v, y) (1 : R) := by
    ext ⟨w, r⟩
    simp only [rowV, Finset.sum_apply, Pi.single_apply]
    by_cases hwv : w = v
    · subst hwv
      rw [ite_eq_left rfl,
        Finset.sum_eq_single r
          (fun y _ hyr ↦ ite_eq_right (fun h ↦ hyr (congrArg Prod.snd h).symm))
          (fun hr ↦ absurd (Finset.mem_univ r) hr), ite_eq_left rfl]
    · rw [ite_eq_right hwv]
      exact (Finset.sum_eq_zero fun y _ ↦
        ite_eq_right (fun h ↦ hwv (congrArg Prod.fst h))).symm
  have hN_det : N.det =
      (k : R) * (derivedGraph Γ ν).arborescenceWeightSum (derivedWeight wt) (v, 0) := by
    dsimp only [N]; rw [hrowV, det_updateRow_finset_sum]
    have hterm (y : Fin k) (_ : y ∈ (Finset.univ : Finset (Fin k))) :
        (L.updateRow (v, 0) (Pi.single (v, y) (1 : R))).det =
          (derivedGraph Γ ν).arborescenceWeightSum (derivedWeight wt) (v, 0) := by
      dsimp only [L]
      rw [laplacianMatrix_eq_outLaplacianMatrix, ← Matrix.adjugate_apply,
        DirectedMultigraph.adjugate_outLaplacianMatrix]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  let e := sheetSplitEquiv V k
  let A₀ : Matrix V V R := Matrix.of fun u w ↦ N (u, 0) (w, 0)
  let B₀ : Matrix V (VoltageIndex V k) R := Matrix.of fun u q ↦ N (u, 0) (q.1, q.2.1)
  let C₀ : Matrix (VoltageIndex V k) V R := Matrix.of fun p w ↦ L (p.1, p.2.1) (w, 0)
  let D₀ : Matrix (VoltageIndex V k) (VoltageIndex V k) R :=
    Matrix.of fun p q ↦ L (p.1, p.2.1) (q.1, q.2.1)
  have hsub_blocks : N.submatrix e e = Matrix.fromBlocks A₀ B₀ C₀ D₀ := by
    ext i j
    cases i with
    | inl u => cases j <;> rfl
    | inr p =>
      have hp_ne : (p.1, p.2.1) ≠ (v, 0) := fun h ↦ p.2.2 (congrArg Prod.snd h)
      cases j with
      | inl w =>
        change N (p.1, p.2.1) (w, 0) = L (p.1, p.2.1) (w, 0)
        dsimp only [N]; rw [Matrix.updateRow_ne hp_ne]
      | inr q =>
        change N (p.1, p.2.1) (q.1, q.2.1) = L (p.1, p.2.1) (q.1, q.2.1)
        dsimp only [N]; rw [Matrix.updateRow_ne hp_ne]
  let E₁₂ : Matrix V (VoltageIndex V k) R := Matrix.of fun u p ↦ if u ≠ v ∧ u = p.1 then 1 else 0
  let F₁₂ : Matrix V (VoltageIndex V k) R := Matrix.of fun w q ↦ if w = q.1 then 1 else 0
  let A₁ : Matrix V V R := (laplacianMatrix Γ wt).updateRow v (Pi.single v 1)
  let B₁ : Matrix V (VoltageIndex V k) R := Matrix.of fun u q ↦ A₁ u q.1
  have htop_entry (u w : V) (y : Fin k) :
      N (u, 0) (w, y) +
        (∑ p : VoltageIndex V k, (if u ≠ v ∧ u = p.1 then (1 : R) else 0) * L (p.1, p.2.1) (w, y)) =
        A₁ u w := by
    dsimp only [A₁]
    by_cases huv : u = v
    · subst huv
      have hzero : (∑ p : VoltageIndex V k,
          (if u ≠ u ∧ u = p.1 then (1 : R) else 0) * L (p.1, p.2.1) (w, y)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp
      rw [hzero, add_zero, Matrix.updateRow_self]; simp [N, rowV, Pi.single_apply]
    · rw [Matrix.updateRow_ne huv]
      have hu0_ne : (u, (0 : Fin k)) ≠ (v, 0) := fun h ↦ huv (congrArg Prod.fst h)
      have hN_ne : N (u, 0) (w, y) = L (u, 0) (w, y) := by
        dsimp only [N]; rw [Matrix.updateRow_ne hu0_ne]
      have hsum : (∑ p : VoltageIndex V k,
          (if u ≠ v ∧ u = p.1 then (1 : R) else 0) * L (p.1, p.2.1) (w, y)) =
            ∑ t : NonZeroSheet k, L (u, t.1) (w, y) := by
        rw [Fintype.sum_prod_type,
          Finset.sum_eq_single u (fun u' _ hu' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hu'.symm])
            (fun hm ↦ absurd (Finset.mem_univ u) hm)]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [huv]
      rw [hN_ne, hsum, add_sum_nonZeroSheet (fun z ↦ L (u, z) (w, y)),
        sum_fiber_laplacianMatrix_derivedGraph]
  have hA₁_eq : A₀ + E₁₂ * C₀ = A₁ := Matrix.ext fun u w ↦ htop_entry u w 0
  have hB₁_eq : B₀ + E₁₂ * D₀ = B₁ := Matrix.ext fun u q ↦ htop_entry u q.1 q.2.1
  have hAF : A₁ * F₁₂ = B₁ := Matrix.ext fun u q ↦ by
    simp only [Matrix.mul_apply, F₁₂, B₁, Matrix.of_apply]
    rw [Finset.sum_eq_single q.1 (fun w _ hw ↦ by rw [ite_eq_right hw, mul_zero])
      (fun hm ↦ absurd (Finset.mem_univ q.1) hm), ite_eq_left rfl, mul_one]
  have hD₂ : D₀ - C₀ * F₁₂ = voltageLaplacianMatrix Γ wt ν := by
    rw [← coverVoltageLaplacian_derived Γ wt ν]
    ext p q
    have hCF : (C₀ * F₁₂) p q = L (p.1, p.2.1) (q.1, 0) := by
      simp only [Matrix.mul_apply, C₀, F₁₂, Matrix.of_apply]
      rw [Finset.sum_eq_single q.1 (fun w _ hw ↦ by rw [ite_eq_right hw, mul_zero])
        (fun hm ↦ absurd (Finset.mem_univ q.1) hm), ite_eq_left rfl, mul_one]
    rw [Matrix.sub_apply, hCF]
    change L (p.1, p.2.1) (q.1, q.2.1) - L (p.1, p.2.1) (q.1, 0) = _
    dsimp only [L]
    have hd0 : degreeMatrix (derivedGraph Γ ν) (derivedWeight wt) (p.1, p.2.1) (q.1, 0) = 0 :=
      degreeMatrix_apply_ne _ _ (fun h ↦ p.2.2 (congrArg Prod.snd h))
    rw [laplacianMatrix_apply, laplacianMatrix_apply, hd0,
      coverVoltageLaplacian_apply, coverDegreeMatrix_apply, coverVoltageAdjMatrix_apply,
      FiberTrivialization.derived_equivV, Equiv.refl_symm, Equiv.refl_apply, Equiv.refl_apply,
      Equiv.refl_apply, adjacencyMatrix_apply, adjacencyMatrix_apply]
    have hdeg_pq : degreeMatrix (derivedGraph Γ ν) (derivedWeight wt) (p.1, p.2.1) (q.1, q.2.1) =
        if p = q then ∑ e' ∈ (derivedGraph Γ ν).outEdges (p.1, p.2.1), derivedWeight wt e'
        else 0 := by
      rw [degreeMatrix_apply]
      have hpq_iff : ((p.1, p.2.1) : V × Fin k) = (q.1, q.2.1) ↔ p = q :=
        ⟨fun h ↦ Prod.ext (Prod.ext_iff.mp h).1 (Subtype.ext (Prod.ext_iff.mp h).2),
         fun h ↦ h ▸ rfl⟩
      by_cases hpq : p = q
      · rw [ite_eq_left (hpq_iff.mpr hpq), ite_eq_left hpq]
      · rw [ite_eq_right (mt hpq_iff.mp hpq), ite_eq_right hpq]
    rw [hdeg_pq]; ring
  let P₁ : Matrix (V ⊕ VoltageIndex V k) (V ⊕ VoltageIndex V k) R := Matrix.fromBlocks 1 E₁₂ 0 1
  let P₂ : Matrix (V ⊕ VoltageIndex V k) (V ⊕ VoltageIndex V k) R := Matrix.fromBlocks 1 (-F₁₂) 0 1
  have hmul : P₁ * N.submatrix e e * P₂ =
      Matrix.fromBlocks A₁ 0 C₀ (voltageLaplacianMatrix Γ wt ν) := by
    rw [hsub_blocks]
    simp only [P₁, P₂, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg]
    rw [hA₁_eq, hB₁_eq, hAF, neg_add_cancel, ← sub_eq_neg_add, hD₂]
  have hdet_eq := congrArg Matrix.det hmul
  have hP₁_det : P₁.det = 1 := by simp [P₁]
  have hP₂_det : P₂.det = 1 := by simp [P₂]
  have hA₁_det : A₁.det = Γ.arborescenceWeightSum wt v := by
    dsimp only [A₁]
    rw [laplacianMatrix_eq_outLaplacianMatrix, ← Matrix.adjugate_apply,
      DirectedMultigraph.adjugate_outLaplacianMatrix]
  rw [Matrix.det_mul, Matrix.det_mul, hP₁_det, hP₂_det, one_mul, mul_one,
    Matrix.det_submatrix_equiv_self e, hN_det, Matrix.det_fromBlocks_zero₁₂, hA₁_det] at hdet_eq
  exact hdet_eq

/-- Fiber-lift invariance of `arborescenceWeightSum` for an arbitrary `k`-fold cover: two covering
vertices `v₁', v₂'` over the same base vertex have equal weighted arborescence sums. -/
theorem arborescenceWeightSum_eq_of_isKFoldCover_mapV_eq {V E W F R : Type*}
    [Finite V] [Fintype E] [Fintype W] [Fintype F]
    [DecidableEq V] [DecidableEq E] [DecidableEq W] [CommRing R]
    {Γ' : DirectedMultigraph W F} {wt' : F → R} {Γ : DirectedMultigraph V E} {wt : E → R}
    {π : DigraphProj Γ' Γ} {k : ℕ} (hcov : IsKFoldCover Γ' wt' Γ wt π k)
    {v₁' v₂' : W} (hmap : π.mapV v₁' = π.mapV v₂') :
    Γ'.arborescenceWeightSum wt' v₁' = Γ'.arborescenceWeightSum wt' v₂' := by
  obtain ⟨ν, ⟨iso⟩⟩ := exists_derivedGraph_iso_of_isKFoldCover hcov
  rw [← iso.arborescenceWeightSum_eq v₁', ← iso.arborescenceWeightSum_eq v₂']
  have hpair₁ : iso.equivV v₁' = (π.mapV v₁', (iso.equivV v₁').2) :=
    Prod.ext (iso.proj_mapV v₁') rfl
  have hpair₂ : iso.equivV v₂' = (π.mapV v₁', (iso.equivV v₂').2) :=
    Prod.ext ((iso.proj_mapV v₂').trans hmap.symm) rfl
  rw [hpair₁, hpair₂]
  exact derivedGraph_arborescenceWeightSum_sheet_eq Γ wt ν (π.mapV v₁') _ _

/-- Galashin–Pylyavskyy cross-root identity for an arbitrary `k`-fold cover over any commutative
ring `R`: `A_{π(v₂')}(Γ) * A_{v₁'}(Γ') = A_{π(v₁')}(Γ) * A_{v₂'}(Γ')`. -/
theorem arborescenceWeightSum_cross_mul_of_isKFoldCover {V E W F R : Type*}
    [Finite V] [Fintype E] [Fintype W] [Fintype F]
    [DecidableEq V] [DecidableEq E] [DecidableEq W] [CommRing R]
    {Γ' : DirectedMultigraph W F} {wt' : F → R} {Γ : DirectedMultigraph V E} {wt : E → R}
    {π : DigraphProj Γ' Γ} {k : ℕ} (hcov : IsKFoldCover Γ' wt' Γ wt π k) (v₁' v₂' : W) :
    Γ.arborescenceWeightSum wt (π.mapV v₂') * Γ'.arborescenceWeightSum wt' v₁' =
      Γ.arborescenceWeightSum wt (π.mapV v₁') * Γ'.arborescenceWeightSum wt' v₂' := by
  obtain ⟨ν, ⟨iso⟩⟩ := exists_derivedGraph_iso_of_isKFoldCover hcov
  rw [← iso.arborescenceWeightSum_eq v₁', ← iso.arborescenceWeightSum_eq v₂',
    ← iso.proj_mapV v₁', ← iso.proj_mapV v₂']
  exact derivedGraph_arborescenceWeightSum_cross_mul Γ wt ν (iso.equivV v₁') (iso.equivV v₂')

/-- Galashin–Pylyavskyy root-invariance of the arborescence ratio $A_{\tilde{v}}(\tilde{\Gamma}) /
A_v(\Gamma)$ over any field `K` at covering vertices whose base arborescence sums are nonzero. -/
theorem arborescenceWeightSum_div_eq_of_isKFoldCover {V E W F K : Type*}
    [Finite V] [Fintype E] [Fintype W] [Fintype F]
    [DecidableEq V] [DecidableEq E] [DecidableEq W] [Field K]
    {Γ' : DirectedMultigraph W F} {wt' : F → K} {Γ : DirectedMultigraph V E} {wt : E → K}
    {π : DigraphProj Γ' Γ} {k : ℕ} (hcov : IsKFoldCover Γ' wt' Γ wt π k)
    {v₁' v₂' : W} (hv₁ : Γ.arborescenceWeightSum wt (π.mapV v₁') ≠ 0)
    (hv₂ : Γ.arborescenceWeightSum wt (π.mapV v₂') ≠ 0) :
    Γ'.arborescenceWeightSum wt' v₁' / Γ.arborescenceWeightSum wt (π.mapV v₁') =
      Γ'.arborescenceWeightSum wt' v₂' / Γ.arborescenceWeightSum wt (π.mapV v₂') := by
  rw [div_eq_div_iff hv₁ hv₂]
  linear_combination arborescenceWeightSum_cross_mul_of_isKFoldCover hcov v₁' v₂'

/-- Division-free Chepuri et al. identity for an arbitrary `k`-fold cover `(Γ', wt', π)` equipped
with a vertex-fiber trivialization `Φ`:
`k * A_{v'}(Γ') = A_{π(v')}(Γ) * det(coverVoltageLaplacian Γ' wt' Φ)`. -/
theorem mul_arborescenceWeightSum_of_isKFoldCover_eq {V E W F R : Type*}
    [Fintype V] [Fintype E] [Fintype W] [Fintype F]
    [DecidableEq V] [DecidableEq E] [DecidableEq W] [CommRing R]
    {Γ' : DirectedMultigraph W F} {wt' : F → R} {Γ : DirectedMultigraph V E} {wt : E → R}
    {π : DigraphProj Γ' Γ} {k : ℕ} [NeZero k]
    (hcov : IsKFoldCover Γ' wt' Γ wt π k) (Φ : FiberTrivialization π k) (v' : W) :
    (k : R) * Γ'.arborescenceWeightSum wt' v' =
      Γ.arborescenceWeightSum wt (π.mapV v') * (coverVoltageLaplacian Γ' wt' Φ).det := by
  let iso := Φ.toDigraphCoverIso hcov
  rw [← iso.arborescenceWeightSum_eq v', coverVoltageLaplacian_eq_voltageLaplacianMatrix hcov Φ]
  have hv' : iso.equivV v' = (π.mapV v', (Φ.equivV v').2) := by
    rw [FiberTrivialization.toDigraphCoverIso_equivV]; exact Prod.ext (Φ.proj_eq v') rfl
  rw [hv']
  exact mul_arborescenceWeightSum_derivedGraph_eq Γ wt (Φ.inducedVoltage hcov) (π.mapV v') _

private lemma div_eq_one_div_mul_of_mul_eq {K : Type*} [Field K] {c a b d : K}
    (hc : c ≠ 0) (hb : b ≠ 0) (h : c * a = b * d) :
    a / b = (1 / c) * d := by
  rw [div_eq_iff hb]
  refine mul_left_cancel₀ hc ?_
  calc c * a = b * d := h
    _ = (c * (1 / c)) * (b * d) := by rw [one_div, mul_inv_cancel₀ hc, one_mul]
    _ = c * (1 / c * d * b) := by ring

/-- **Chepuri et al. Arborescence Ratio Formula**: over a characteristic-zero field `K`, for any
`k`-fold cover `(Γ', wt', π)` of `(Γ, wt)` with sheet trivialization `Φ`, any base vertex `v` with
`A_v(Γ) ≠ 0`, and any lift `v'` of `v` (`π.mapV v' = v`),
$A_{v'}(\Gamma') / A_v(\Gamma) = \frac{1}{k} \det(\mathcal{L})$. -/
theorem arborescenceWeightSum_div_eq_det_coverVoltageLaplacian {V E W F K : Type*}
    [Fintype V] [Fintype E] [Fintype W] [Fintype F]
    [DecidableEq V] [DecidableEq E] [DecidableEq W] [Field K] [CharZero K]
    {Γ' : DirectedMultigraph W F} {wt' : F → K} {Γ : DirectedMultigraph V E} {wt : E → K}
    {π : DigraphProj Γ' Γ} {k : ℕ} [NeZero k]
    (hcov : IsKFoldCover Γ' wt' Γ wt π k) (Φ : FiberTrivialization π k)
    {v : V} {v' : W} (hmv : π.mapV v' = v) (hAv : Γ.arborescenceWeightSum wt v ≠ 0) :
    Γ'.arborescenceWeightSum wt' v' / Γ.arborescenceWeightSum wt v =
      (1 / (k : K)) * (coverVoltageLaplacian Γ' wt' Φ).det :=
  div_eq_one_div_mul_of_mul_eq (Nat.cast_ne_zero.mpr (NeZero.ne k)) hAv
    (hmv ▸ mul_arborescenceWeightSum_of_isKFoldCover_eq hcov Φ v')

/-- Ratio form of the Chepuri et al. determinant formula for a permutation-voltage derived covering
graph `derivedGraph Γ ν` over a characteristic-zero field `K`. -/
theorem arborescenceWeightSum_derivedGraph_div_eq {V E K : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [Field K] [CharZero K] {k : ℕ} [NeZero k]
    (Γ : DirectedMultigraph V E) (wt : E → K) (ν : E → Equiv.Perm (Fin k))
    {v : V} (x : Fin k) (hAv : Γ.arborescenceWeightSum wt v ≠ 0) :
    (derivedGraph Γ ν).arborescenceWeightSum (derivedWeight wt) (v, x) /
        Γ.arborescenceWeightSum wt v =
      (1 / (k : K)) * (voltageLaplacianMatrix Γ wt ν).det :=
  div_eq_one_div_mul_of_mul_eq (Nat.cast_ne_zero.mpr (NeZero.ne k)) hAv
    (mul_arborescenceWeightSum_derivedGraph_eq Γ wt ν v x)

end ArborescenceRatioFormula

/-! ### 3. Universal Arborescence Ratio and Expected Value of Random Covering Graphs -/

section MainExpectationTheorem

/-- Universal arborescence ratio $R(\tilde{\Gamma}) = \frac{1}{k}\det\mathcal{L}$ of the derived
$k$-fold covering graph associated to edge weights `wt : E → K` and permutation voltages
`ν : E → Equiv.Perm (Fin k)`. -/
def voltageArborescenceRatio {V E K : Type*} [Fintype V] [Fintype E] [DecidableEq V] [Field K]
    {k : ℕ} [NeZero k] (Γ : DirectedMultigraph V E) (wt : E → K)
    (ν : E → Equiv.Perm (Fin k)) : K :=
  (1 / (k : K)) * (voltageLaplacianMatrix Γ wt ν).det

/-- Definitional expansion of `voltageArborescenceRatio`. -/
theorem voltageArborescenceRatio_def {V E K : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [Field K] {k : ℕ} [NeZero k] (Γ : DirectedMultigraph V E) (wt : E → K)
    (ν : E → Equiv.Perm (Fin k)) :
    voltageArborescenceRatio Γ wt ν = (1 / (k : K)) * (voltageLaplacianMatrix Γ wt ν).det := by rfl

/-- Over any characteristic-zero field `K`, the covering arborescence weight sum at `(v, x)` equals
`A_v(Γ) * voltageArborescenceRatio Γ wt ν` unconditionally (including when `A_v(Γ) = 0`). -/
theorem arborescenceWeightSum_derivedGraph_eq_mul_voltageArborescenceRatio {V E K : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [Field K] [CharZero K] {k : ℕ} [NeZero k]
    (Γ : DirectedMultigraph V E) (wt : E → K) (ν : E → Equiv.Perm (Fin k)) (v : V) (x : Fin k) :
    (derivedGraph Γ ν).arborescenceWeightSum (derivedWeight wt) (v, x) =
      Γ.arborescenceWeightSum wt v * voltageArborescenceRatio Γ wt ν := by
  have hk_ne : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  apply mul_left_cancel₀ hk_ne
  rw [mul_arborescenceWeightSum_derivedGraph_eq, voltageArborescenceRatio_def]
  calc Γ.arborescenceWeightSum wt v * (voltageLaplacianMatrix Γ wt ν).det
      = ((k : K) * (1 / (k : K))) *
          (Γ.arborescenceWeightSum wt v * (voltageLaplacianMatrix Γ wt ν).det) := by
        rw [one_div, mul_inv_cancel₀ hk_ne, one_mul]
    _ = (k : K) * (Γ.arborescenceWeightSum wt v *
          (1 / (k : K) * (voltageLaplacianMatrix Γ wt ν).det)) := by ring

/-- Over any characteristic-zero field `K`, whenever `A_v(Γ) ≠ 0`, the literal arborescence ratio
$A_{(v, x)}(\tilde{\Gamma}) / A_v(\Gamma)$ equals `voltageArborescenceRatio Γ wt ν`. -/
theorem arborescenceWeightSum_derivedGraph_div_eq_voltageArborescenceRatio {V E K : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [Field K] [CharZero K] {k : ℕ} [NeZero k]
    (Γ : DirectedMultigraph V E) (wt : E → K) (ν : E → Equiv.Perm (Fin k))
    {v : V} (x : Fin k) (hAv : Γ.arborescenceWeightSum wt v ≠ 0) :
    (derivedGraph Γ ν).arborescenceWeightSum (derivedWeight wt) (v, x) /
        Γ.arborescenceWeightSum wt v =
      voltageArborescenceRatio Γ wt ν := by
  rw [arborescenceWeightSum_derivedGraph_div_eq Γ wt ν x hAv, voltageArborescenceRatio_def]

private lemma uniformOn_voltage_eq_pi {E : Type*} [Fintype E] {k : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin k))] [MeasurableSingletonClass (Equiv.Perm (Fin k))] :
    ProbabilityTheory.uniformOn (Set.univ : Set (E → Equiv.Perm (Fin k))) =
      Measure.pi fun _ : E ↦ Equiv.Perm.uniformMeasure (Fin k) := by
  have huniv : (Set.univ : Set (E → Equiv.Perm (Fin k))) =
      Set.univ.pi (fun _ : E ↦ (Set.univ : Set (Equiv.Perm (Fin k)))) :=
    (Set.pi_univ Set.univ).symm
  rw [huniv, ProbabilityTheory.uniformOn_pi]; rfl

/-- The uniform measure `ProbabilityTheory.uniformOn Set.univ` on the space `E → Equiv.Perm (Fin k)`
of permutation-voltage assignments is a probability measure. -/
theorem isProbabilityMeasure_uniformOn_voltage {E : Type*} [Finite E] {k : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin k))] [MeasurableSingletonClass (Equiv.Perm (Fin k))] :
    IsProbabilityMeasure
      (ProbabilityTheory.uniformOn (Set.univ : Set (E → Equiv.Perm (Fin k)))) := by
  cases nonempty_fintype E; rw [uniformOn_voltage_eq_pi]; infer_instance

/-- Under `ProbabilityTheory.uniformOn Set.univ` on `E → Equiv.Perm (Fin k)`, evaluating at any
edge `e : E` has law `Equiv.Perm.uniformMeasure (Fin k)`. -/
theorem hasLaw_eval_uniformOn_voltage {E : Type*} [Finite E] {k : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin k))] [MeasurableSingletonClass (Equiv.Perm (Fin k))]
    (e : E) :
    ProbabilityTheory.HasLaw (fun ν : E → Equiv.Perm (Fin k) ↦ ν e)
      (Equiv.Perm.uniformMeasure (Fin k))
      (ProbabilityTheory.uniformOn (Set.univ : Set (E → Equiv.Perm (Fin k)))) := by
  cases nonempty_fintype E
  rw [uniformOn_voltage_eq_pi]
  have hmp := MeasureTheory.measurePreserving_eval
    (fun _ : E ↦ Equiv.Perm.uniformMeasure (Fin k)) e
  exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩

/-- Under `ProbabilityTheory.uniformOn Set.univ` on `E → Equiv.Perm (Fin k)`, the coordinate edge
voltages `fun ν ↦ ν e` are mutually independent across all edges `e : E`. -/
theorem iIndepFun_eval_uniformOn_voltage {E : Type*} [Finite E] {k : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin k))] [MeasurableSingletonClass (Equiv.Perm (Fin k))] :
    ProbabilityTheory.iIndepFun (fun e (ν : E → Equiv.Perm (Fin k)) ↦ ν e)
      (ProbabilityTheory.uniformOn (Set.univ : Set (E → Equiv.Perm (Fin k)))) := by
  cases nonempty_fintype E
  let _ := isProbabilityMeasure_uniformOn_voltage (E := E) (k := k)
  rw [ProbabilityTheory.iIndepFun_iff_hasLaw_pi_pi hasLaw_eval_uniformOn_voltage]
  refine ⟨aemeasurable_id, ?_⟩
  change Measure.map id (ProbabilityTheory.uniformOn (Set.univ : Set (E → Equiv.Perm (Fin k)))) = _
  rw [Measure.map_id, uniformOn_voltage_eq_pi]

section RealExpectations

variable {V E Ω : Type*} [Fintype V] [Fintype E] [DecidableEq V] {k : ℕ} [NeZero k]
  [MeasurableSpace (Equiv.Perm (Fin k))] [MeasurableSingletonClass (Equiv.Perm (Fin k))]

/-- **Expected Arborescence Ratio of a Random Covering Digraph** (general probability-space form):
if the edge voltages $\sigma_e : \Omega \to \mathfrak{S}_k$ are mutually independent and each is
uniformly distributed on $\mathfrak{S}_k$, then
$\mathbb{E}[R(\tilde{\Gamma})] = \frac{1}{k} \prod_{w \in V}
(\sum_{\alpha \in E_s(w)} \mathrm{wt}(\alpha))^{k - 1}$. -/
theorem integral_voltageArborescenceRatio_of_iIndepFun
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Γ : DirectedMultigraph V E) (wt : E → ℝ) (σ : E → Ω → Equiv.Perm (Fin k))
    (hIndep : ProbabilityTheory.iIndepFun σ P)
    (hUnif : ∀ e, ProbabilityTheory.HasLaw (σ e) (Equiv.Perm.uniformMeasure (Fin k)) P) :
    ∫ ω, voltageArborescenceRatio Γ wt (fun e ↦ σ e ω) ∂P =
      (1 / (k : ℝ)) * ∏ w : V, (∑ α ∈ Γ.outEdges w, wt α) ^ (k - 1) := by
  simp_rw [voltageArborescenceRatio_def]
  rw [integral_const_mul, integral_det_voltageLaplacianMatrix_of_iIndepFun Γ wt σ hIndep hUnif]

/-- Division-free expected covering arborescence weight sum on an arbitrary probability space
(holding unconditionally even when $A_v(\Gamma) = 0$):
$\mathbb{E}[A_{(v, x)}(\tilde{\Gamma})] = \frac{1}{k} A_v(\Gamma) \prod_{w \in V}
(\sum_{\alpha \in E_s(w)} \mathrm{wt}(\alpha))^{k - 1}$. -/
theorem integral_derivedGraph_arborescenceWeightSum_of_iIndepFun
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Γ : DirectedMultigraph V E) (wt : E → ℝ) (σ : E → Ω → Equiv.Perm (Fin k))
    (hIndep : ProbabilityTheory.iIndepFun σ P)
    (hUnif : ∀ e, ProbabilityTheory.HasLaw (σ e) (Equiv.Perm.uniformMeasure (Fin k)) P)
    (v : V) (x : Fin k) :
    ∫ ω, (derivedGraph Γ (fun e ↦ σ e ω)).arborescenceWeightSum (derivedWeight wt) (v, x) ∂P =
      (1 / (k : ℝ)) * Γ.arborescenceWeightSum wt v *
        ∏ w : V, (∑ α ∈ Γ.outEdges w, wt α) ^ (k - 1) := by
  simp_rw [arborescenceWeightSum_derivedGraph_eq_mul_voltageArborescenceRatio]
  rw [integral_const_mul, integral_voltageArborescenceRatio_of_iIndepFun Γ wt σ hIndep hUnif]; ring

/-- Literal arborescence-quotient expectation on an arbitrary probability space when `A_v(Γ) ≠ 0`:
$\mathbb{E}[A_{(v, x)}(\tilde{\Gamma}) / A_v(\Gamma)] = \frac{1}{k} \prod_{w \in V}
(\sum_{\alpha \in E_s(w)} \mathrm{wt}(\alpha))^{k - 1}$. -/
theorem integral_derivedGraph_arborescenceQuotient_of_iIndepFun
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Γ : DirectedMultigraph V E) (wt : E → ℝ) (σ : E → Ω → Equiv.Perm (Fin k))
    (hIndep : ProbabilityTheory.iIndepFun σ P)
    (hUnif : ∀ e, ProbabilityTheory.HasLaw (σ e) (Equiv.Perm.uniformMeasure (Fin k)) P)
    {v : V} (x : Fin k) (hAv : Γ.arborescenceWeightSum wt v ≠ 0) :
    ∫ ω, ((derivedGraph Γ (fun e ↦ σ e ω)).arborescenceWeightSum (derivedWeight wt) (v, x) /
        Γ.arborescenceWeightSum wt v) ∂P =
      (1 / (k : ℝ)) * ∏ w : V, (∑ α ∈ Γ.outEdges w, wt α) ^ (k - 1) := by
  simp_rw [arborescenceWeightSum_derivedGraph_div_eq_voltageArborescenceRatio Γ wt _ x hAv]
  exact integral_voltageArborescenceRatio_of_iIndepFun Γ wt σ hIndep hUnif

/-- Canonical uniform-sample-space specialization of the expected arborescence ratio theorem on
`E → Equiv.Perm (Fin k)`. -/
theorem integral_voltageArborescenceRatio_uniformOn (Γ : DirectedMultigraph V E) (wt : E → ℝ) :
    ∫ ν, voltageArborescenceRatio Γ wt ν
        ∂ProbabilityTheory.uniformOn (Set.univ : Set (E → Equiv.Perm (Fin k))) =
      (1 / (k : ℝ)) * ∏ w : V, (∑ α ∈ Γ.outEdges w, wt α) ^ (k - 1) := by
  simp_rw [voltageArborescenceRatio_def]
  rw [integral_const_mul, integral_det_voltageLaplacianMatrix_uniformOn]

/-- Canonical uniform-sample-space specialization of the division-free expected covering
arborescence weight sum on `E → Equiv.Perm (Fin k)`. -/
theorem integral_derivedGraph_arborescenceWeightSum_uniformOn
    (Γ : DirectedMultigraph V E) (wt : E → ℝ) (v : V) (x : Fin k) :
    ∫ ν, (derivedGraph Γ ν).arborescenceWeightSum (derivedWeight wt) (v, x)
        ∂ProbabilityTheory.uniformOn (Set.univ : Set (E → Equiv.Perm (Fin k))) =
      (1 / (k : ℝ)) * Γ.arborescenceWeightSum wt v *
        ∏ w : V, (∑ α ∈ Γ.outEdges w, wt α) ^ (k - 1) := by
  simp_rw [arborescenceWeightSum_derivedGraph_eq_mul_voltageArborescenceRatio]
  rw [integral_const_mul, integral_voltageArborescenceRatio_uniformOn]; ring

/-- Canonical uniform-sample-space specialization of the literal arborescence-quotient expectation
on `E → Equiv.Perm (Fin k)` when `A_v(Γ) ≠ 0`. -/
theorem integral_derivedGraph_arborescenceQuotient_uniformOn
    (Γ : DirectedMultigraph V E) (wt : E → ℝ) {v : V} (x : Fin k)
    (hAv : Γ.arborescenceWeightSum wt v ≠ 0) :
    ∫ ν, ((derivedGraph Γ ν).arborescenceWeightSum (derivedWeight wt) (v, x) /
        Γ.arborescenceWeightSum wt v)
        ∂ProbabilityTheory.uniformOn (Set.univ : Set (E → Equiv.Perm (Fin k))) =
      (1 / (k : ℝ)) * ∏ w : V, (∑ α ∈ Γ.outEdges w, wt α) ^ (k - 1) := by
  simp_rw [arborescenceWeightSum_derivedGraph_div_eq_voltageArborescenceRatio Γ wt _ x hAv]
  exact integral_voltageArborescenceRatio_uniformOn Γ wt

end RealExpectations

end MainExpectationTheorem

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Joint intended-domain non-vacuity witness on `completeDigraph (Fin 3)` (`3` vertices and all
`9` directed edges including self-loops and bidirectional edges) with positive real weights
`wt (i, j) = i + j + 1` and sheet count `k = 3`: simultaneously inhabits a discrete measurable
structure on `Equiv.Perm (Fin 3)` with `IsProbabilityMeasure`, mutual independence, and uniform
marginal laws across all `9` edges, verifies `A_0(Γ) = 26 ≠ 0`, and evaluates both the expected
voltage arborescence ratio and the expected literal arborescence quotient at `(0, 0)` to
`139968 > 0`. -/
theorem intended_domain_nonvacuity_witness :
    let Γ := completeDigraph (Fin 3)
    let wt : Fin 3 × Fin 3 → ℝ := fun e ↦ (e.1.1 + e.2.1 + 1 : ℝ)
    ∃ (_ : MeasurableSpace (Equiv.Perm (Fin 3)))
      (_ : MeasurableSingletonClass (Equiv.Perm (Fin 3))),
      let P_unif :=
        ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3 × Fin 3 → Equiv.Perm (Fin 3)))
      IsProbabilityMeasure P_unif ∧
      ProbabilityTheory.iIndepFun (fun e (ν : Fin 3 × Fin 3 → Equiv.Perm (Fin 3)) ↦ ν e) P_unif ∧
      (∀ e : Fin 3 × Fin 3,
        ProbabilityTheory.HasLaw (fun ν : Fin 3 × Fin 3 → Equiv.Perm (Fin 3) ↦ ν e)
          (Equiv.Perm.uniformMeasure (Fin 3)) P_unif) ∧
      Γ.arborescenceWeightSum wt 0 = 26 ∧
      Γ.arborescenceWeightSum wt 0 ≠ 0 ∧
      ∫ ν, voltageArborescenceRatio Γ wt ν ∂P_unif = 139968 ∧
      0 < ∫ ν, voltageArborescenceRatio Γ wt ν ∂P_unif ∧
      ∫ ν, ((derivedGraph Γ ν).arborescenceWeightSum (derivedWeight wt) (0, 0) /
          Γ.arborescenceWeightSum wt 0) ∂P_unif = 139968 ∧
      0 < ∫ ν, ((derivedGraph Γ ν).arborescenceWeightSum (derivedWeight wt) (0, 0) /
          Γ.arborescenceWeightSum wt 0) ∂P_unif := by
  intro Γ wt
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin 3)) := ⟨fun _ ↦ trivial⟩
  refine ⟨⊤, inferInstance, ?_⟩
  intro P_unif
  have hwt_uncurry : wt = Function.uncurry (fun i j : Fin 3 ↦ (i.1 + j.1 + 1 : ℝ)) := by
    ext ⟨i, j⟩; rfl
  have hA0 : Γ.arborescenceWeightSum wt 0 = 26 := by
    rw [hwt_uncurry, arborescenceWeightSum_completeDigraph_fin3_zero]; norm_num
  have hA0_ne : Γ.arborescenceWeightSum wt 0 ≠ 0 := by rw [hA0]; norm_num
  have hprod : (1 / ((3 : ℕ) : ℝ)) *
      ∏ w : Fin 3, (∑ α ∈ Γ.outEdges w, wt α) ^ (3 - 1) = 139968 := by
    rw [Fin.prod_univ_three]
    simp only [Γ, outEdges_completeDigraph, Finset.sum_map, Function.Embedding.coeFn_mk,
      Fin.sum_univ_three, wt]
    norm_num
  have hint_ratio : ∫ ν, voltageArborescenceRatio Γ wt ν ∂P_unif = 139968 := by
    rw [integral_voltageArborescenceRatio_uniformOn, hprod]
  have hint_quot : ∫ ν, ((derivedGraph Γ ν).arborescenceWeightSum (derivedWeight wt) (0, 0) /
      Γ.arborescenceWeightSum wt 0) ∂P_unif = 139968 := by
    rw [integral_derivedGraph_arborescenceQuotient_uniformOn Γ wt 0 hA0_ne, hprod]
  exact ⟨isProbabilityMeasure_uniformOn_voltage, iIndepFun_eval_uniformOn_voltage,
    hasLaw_eval_uniformOn_voltage, hA0, hA0_ne, hint_ratio, by rw [hint_ratio]; norm_num,
    hint_quot, by rw [hint_quot]; norm_num⟩

end NonVacuityWitness

end Papers.arxiv_2412_12633
