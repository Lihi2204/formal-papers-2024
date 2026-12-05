module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Guy Caputo, Adel Hamdi, "Tracking
   disturbances in transmission networks", arXiv:2411.05462 (v1),
   https://arxiv.org/abs/2411.05462, DOI: https://doi.org/10.1088/1361-6420/ade4f8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2411_05462.AbsorbentInversion
public import Papers.arxiv_2411_05462.AbsorbentTikhonov
public import Papers.arxiv_2411_05462.DominantlyAbsorbent
public import Papers.arxiv_2411_05462.HealthyLeastSquares
public import Papers.arxiv_2411_05462.HealthyState
public import Papers.arxiv_2411_05462.ModalODE
public import Papers.arxiv_2411_05462.Model
public import Papers.arxiv_2411_05462.Strategic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Concrete Network Examples, Sharpness Witnesses, and Joint Non-Vacuity

Concrete network examples, sharpness witnesses, connected-graph mode-indexing counterexample,
and joint intended-domain non-vacuity instantiations for Jean-Guy Caputo and Adel Hamdi,
*"Tracking disturbances in transmission networks"* (`arXiv:2411.05462v1`), under standard Lean
axioms:
1. `jointGraph` on `Fin 6` (Figure 1 / Section 4.1): connectedness, `6 × 6` Laplacian, cut vertex
   `2`, non-dominant absorbency of `{0, 1, 2, 3}`, and `det = -1`, dominant absorbency,
   absorbency, and strategic property of `{0, 1, 4}`.
2. `g5Graph` on `Fin 5` (Figure 2 / Section 6): connectedness, `5 × 5` Laplacian, strategic and
   dominantly absorbent `{0, 3, 4}`, and strategic, total-absorbent, non-dominantly-absorbent
   `{0, 3}`.
3. `path4Graph` on `Fin 4` (sharpness when `|B₂| = 1`) and `star3Graph` (`K_{1,3}` on `Fin 4`,
   spectrum `{0, 1, 4}` with multiplicities `1, 2, 1`, `naivePaperModeIndex` collision vs
   `modeBlockEquiv` separation).
4. Joint non-vacuity witnesses on `g5Graph` with nonzero `exampleFsour` and nonzero sinusoidal
   `exampleFdis` instantiating forward existence/uniqueness, identifiability, healthy
   least-squares, and absorbent Tikhonov minimization.

## Main declarations

* `jointGraph`, `jointGraph_connected`, `laplacianMatrix_jointGraph`, `isCutVertex_jointGraph_two`,
  `not_isDominantlyAbsorbent_jointObsSet1`, `isDominantlyAbsorbent_jointObsSet2`,
  `isAbsorbent_jointObsSet2`, `not_isTotalAbsorbent_jointObsSet2`, `isStrategic_jointObsSet2`.
* `g5Graph`, `g5Graph_connected`, `laplacianMatrix_g5Graph`, `isDominantlyAbsorbent_g5ObsSetDA`,
  `isStrategic_g5ObsSetDA`, `isTotalAbsorbent_g5ObsSetAbs`, `isAbsorbent_g5ObsSetAbs`,
  `not_isDominantlyAbsorbent_g5ObsSetAbs`, `isStrategic_g5ObsSetAbs`.
* `path4Graph`, `isCutVertex_path4Graph_two`, `card_path4_cutoff_component_eq_one`,
  `isDominantlyAbsorbent_path4ObsSet`, `star3Graph`, `star3_naivePaperModeIndex_collision`,
  `star3_modeBlockEquiv_ne`.
* `exampleFsour`, `exampleFdis`, `g5_forwardProblem_witness`, `g5_identifiability_witness`,
  `g5_healthyLeastSquares_witness`, `g5_tikhonov_witness`.

## Source correspondence

* `ch.tex`: Section 4.1 (`joint.eps` Figure 1), Section 6 (`g5.eps` Figure 2, Sections 6.2–6.3).

## Formalization Notes

* Verifies the three `arXiv:2411.05462v1` counterexamples documented in
  `README.md#formalization-notes`:
  `star3_naivePaperModeIndex_collision` (Section 6.1 / Appendix D flat index `k + ℓ - 1`),
  `isDominantlyAbsorbent_path4ObsSet` (Theorem 4.4 when `k ∈ S` and `|B₂| = 1`), and
  `not_isTotalAbsorbent_jointObsSet2` (Definition 2.3 vs. Proposition 4.2 on Figure 1).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix Topology

namespace Papers.arxiv_2411_05462

open Matrix SimpleGraph

/-! ### 1. Computable Graph Carriers and Observation Sets -/

section GraphDefs

/-- Boolean adjacency predicate of `jointGraph`. -/
@[expose]
def jointAdjBool (i j : Fin 6) : Bool :=
  (i == 0 && (j == 1 || j == 3)) || (i == 1 && (j == 0 || j == 2 || j == 3)) ||
    (i == 2 && (j == 1 || j == 3 || j == 4 || j == 5)) ||
    (i == 3 && (j == 0 || j == 1 || j == 2)) ||
    (i == 4 && (j == 2 || j == 5)) || (i == 5 && (j == 2 || j == 4))

/-- Six-vertex network graph with a cut vertex at `2`, joining `{0, 1, 2, 3}` and `{2, 4, 5}`. -/
@[expose]
def jointGraph : SimpleGraph (Fin 6) where
  Adj i j := jointAdjBool i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency in `jointGraph`. -/
instance instDecidableRelJointGraphAdj : DecidableRel jointGraph.Adj :=
  fun i j ↦ instDecidableEqBool (jointAdjBool i j) true

@[simp, grind =]
theorem jointGraph_adj_iff (i j : Fin 6) :
    jointGraph.Adj i j ↔
      (i = 0 ∧ (j = 1 ∨ j = 3)) ∨ (i = 1 ∧ (j = 0 ∨ j = 2 ∨ j = 3)) ∨
      (i = 2 ∧ (j = 1 ∨ j = 3 ∨ j = 4 ∨ j = 5)) ∨ (i = 3 ∧ (j = 0 ∨ j = 1 ∨ j = 2)) ∨
      (i = 4 ∧ (j = 2 ∨ j = 5)) ∨ (i = 5 ∧ (j = 2 ∨ j = 4)) := by
  fin_cases i <;> fin_cases j <;> decide

/-- Four-vertex observation set `{0, 1, 2, 3}` on `jointGraph` on one side of cut vertex `2`. -/
@[expose]
def jointObsSet1 : Finset (Fin 6) := {0, 1, 2, 3}
theorem jointObsSet1_def : jointObsSet1 = ({0, 1, 2, 3} : Finset (Fin 6)) := by rfl
@[simp, grind =]
theorem mem_jointObsSet1_iff (v : Fin 6) :
    v ∈ jointObsSet1 ↔ v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by simp [jointObsSet1_def]

/-- Three-vertex observation set `{0, 1, 4}` on `jointGraph` sampling both sides of vertex `2`. -/
@[expose]
def jointObsSet2 : Finset (Fin 6) := {0, 1, 4}
theorem jointObsSet2_def : jointObsSet2 = ({0, 1, 4} : Finset (Fin 6)) := by rfl
@[simp, grind =]
theorem mem_jointObsSet2_iff (v : Fin 6) : v ∈ jointObsSet2 ↔ v = 0 ∨ v = 1 ∨ v = 4 := by
  simp [jointObsSet2_def]

/-- Boolean adjacency predicate of `g5Graph`. -/
@[expose]
def g5AdjBool (i j : Fin 5) : Bool :=
  (i == 0 && (j == 3 || j == 4)) || (i == 1 && (j == 2 || j == 3 || j == 4)) ||
    (i == 2 && (j == 1 || j == 3)) || (i == 3 && (j == 0 || j == 1 || j == 2 || j == 4)) ||
    (i == 4 && (j == 0 || j == 1 || j == 3))

/-- Five-vertex benchmark network graph on `Fin 5`. -/
@[expose]
def g5Graph : SimpleGraph (Fin 5) where
  Adj i j := g5AdjBool i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency in `g5Graph`. -/
instance instDecidableRelG5GraphAdj : DecidableRel g5Graph.Adj :=
  fun i j ↦ instDecidableEqBool (g5AdjBool i j) true

@[simp, grind =]
theorem g5Graph_adj_iff (i j : Fin 5) :
    g5Graph.Adj i j ↔
      (i = 0 ∧ (j = 3 ∨ j = 4)) ∨ (i = 1 ∧ (j = 2 ∨ j = 3 ∨ j = 4)) ∨
      (i = 2 ∧ (j = 1 ∨ j = 3)) ∨ (i = 3 ∧ (j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 4)) ∨
      (i = 4 ∧ (j = 0 ∨ j = 1 ∨ j = 3)) := by
  fin_cases i <;> fin_cases j <;> decide

/-- Dominantly absorbent three-vertex observation set `{0, 3, 4}` on `g5Graph`. -/
@[expose]
def g5ObsSetDA : Finset (Fin 5) := {0, 3, 4}
theorem g5ObsSetDA_def : g5ObsSetDA = ({0, 3, 4} : Finset (Fin 5)) := by rfl
@[simp, grind =]
theorem mem_g5ObsSetDA_iff (v : Fin 5) : v ∈ g5ObsSetDA ↔ v = 0 ∨ v = 3 ∨ v = 4 := by
  simp [g5ObsSetDA_def]

/-- Two-vertex absorbent (non-dominantly-absorbent) observation set `{0, 3}` on `g5Graph`. -/
@[expose]
def g5ObsSetAbs : Finset (Fin 5) := {0, 3}
theorem g5ObsSetAbs_def : g5ObsSetAbs = ({0, 3} : Finset (Fin 5)) := by rfl
@[simp, grind =]
theorem mem_g5ObsSetAbs_iff (v : Fin 5) : v ∈ g5ObsSetAbs ↔ v = 0 ∨ v = 3 := by
  simp [g5ObsSetAbs_def]

/-- Boolean adjacency predicate of `path4Graph`. -/
@[expose]
def path4AdjBool (i j : Fin 4) : Bool :=
  (i == 0 && j == 1) || (i == 1 && (j == 0 || j == 2)) ||
    (i == 2 && (j == 1 || j == 3)) || (i == 3 && j == 2)

/-- Four-vertex path graph `P₄` on `Fin 4` with edges `(0, 1)`, `(1, 2)`, and `(2, 3)`. -/
@[expose]
def path4Graph : SimpleGraph (Fin 4) where
  Adj i j := path4AdjBool i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency in `path4Graph`. -/
instance instDecidableRelPath4GraphAdj : DecidableRel path4Graph.Adj :=
  fun i j ↦ instDecidableEqBool (path4AdjBool i j) true

@[simp, grind =]
theorem path4Graph_adj_iff (i j : Fin 4) :
    path4Graph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ (j = 0 ∨ j = 2)) ∨
      (i = 2 ∧ (j = 1 ∨ j = 3)) ∨ (i = 3 ∧ j = 2) := by
  fin_cases i <;> fin_cases j <;> decide

/-- Three-vertex observation set `{0, 1, 2}` on `path4Graph`, leaving `{3}` unobserved. -/
@[expose]
def path4ObsSet : Finset (Fin 4) := {0, 1, 2}
theorem path4ObsSet_def : path4ObsSet = ({0, 1, 2} : Finset (Fin 4)) := by rfl
@[simp, grind =]
theorem mem_path4ObsSet_iff (v : Fin 4) : v ∈ path4ObsSet ↔ v = 0 ∨ v = 1 ∨ v = 2 := by
  simp [path4ObsSet_def]

/-- Boolean adjacency predicate of `star3Graph`. -/
@[expose]
def star3AdjBool (i j : Fin 4) : Bool :=
  (i == 0 && (j == 1 || j == 2 || j == 3)) || ((i == 1 || i == 2 || i == 3) && j == 0)

/-- Four-vertex star graph `K_{1,3}` on `Fin 4` with central hub `0` and leaves `1, 2, 3`. -/
@[expose]
def star3Graph : SimpleGraph (Fin 4) where
  Adj i j := star3AdjBool i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency in `star3Graph`. -/
instance instDecidableRelStar3GraphAdj : DecidableRel star3Graph.Adj :=
  fun i j ↦ instDecidableEqBool (star3AdjBool i j) true

@[simp, grind =]
theorem star3Graph_adj_iff (i j : Fin 4) :
    star3Graph.Adj i j ↔
      (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨ ((i = 1 ∨ i = 2 ∨ i = 3) ∧ j = 0) := by
  fin_cases i <;> fin_cases j <;> decide

end GraphDefs

noncomputable section

/-! ### 2. Shared Helpers -/

private lemma isStrategic_of_isDominantlyAbsorbent {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {S : Finset V} (hS : IsDominantlyAbsorbent G S) :
    IsStrategic G (S : Set V) := by
  rw [isStrategic_iff_laplacianMatrix_eigenvector_vanish]; intro μ v heig hvan
  have hmul : subLaplacian G S *ᵥ (fun m ↦ v m.1) = 0 := by
    ext n
    have hn_eig : (laplacianMatrix G *ᵥ v) n.1 = 0 := by
      rw [heig, Pi.smul_apply, hvan n.1 n.2, smul_zero]
    have hdecomp := laplacianToCLM_apply_eq_add_subLaplacian G S (WithLp.toLp 2 v) n
    rw [laplacianToCLM_apply] at hdecomp
    change (laplacianMatrix G *ᵥ v) n.1 =
      (∑ m : {m // m ∈ S}, laplacianMatrix G n.1 m.1 * v m.1) +
        (subLaplacian G S *ᵥ fun m ↦ v m.1) n at hdecomp
    have hsum_S : ∑ m : {m // m ∈ S}, laplacianMatrix G n.1 m.1 * v m.1 = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by rw [hvan m.1 m.2, mul_zero]
    rw [hn_eig, hsum_S, zero_add] at hdecomp; exact hdecomp.symm
  have hE := (isDominantlyAbsorbent_iff_forall_mulVec_eq_zero G S).mp hS _ hmul
  ext x; by_cases hx : x ∈ S
  · exact hvan x hx
  · exact congrFun hE ⟨x, (mem_nonObsFinset_iff S x).mpr hx⟩

private lemma laplacianMatrix_eq_of_int {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (M : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j : Fin n, (if i = j then -(G.degree i : ℤ) else if G.Adj i j then 1 else 0) = M i j)
    (MR : Matrix (Fin n) (Fin n) ℝ) (hR : ∀ i j : Fin n, (M i j : ℝ) = MR i j) :
    laplacianMatrix G = MR := by
  ext i j; rw [← hR i j, ← h i j]
  by_cases hij : i = j <;> [subst hij; skip] <;> simp [*, laplacianMatrix_apply_ne G]

/-! ### 3. Six-Vertex Network with a Joint (`jointGraph`) -/

section JointGraphSection

/-- Connectedness of `jointGraph`. -/
theorem jointGraph_connected : jointGraph.Connected :=
  (SimpleGraph.connected_iff_exists_forall_reachable jointGraph).mpr ⟨2, fun v ↦ by
    fin_cases v <;> first
      | exact Reachable.refl 2
      | exact Adj.reachable (by decide)
      | exact (Adj.reachable (by decide : jointGraph.Adj 2 1)).trans (Adj.reachable (by decide))⟩

/-- Explicit `6 × 6` graph Laplacian matrix of `jointGraph`. -/
theorem laplacianMatrix_jointGraph :
    laplacianMatrix jointGraph =
      !![(-2 : ℝ), 1, 0, 1, 0, 0; 1, -3, 1, 1, 0, 0; 0, 1, -4, 1, 1, 1;
         1, 1, 1, -3, 0, 0; 0, 0, 1, 0, -2, 1; 0, 0, 1, 0, 1, -2] := by
  refine laplacianMatrix_eq_of_int jointGraph
    !![(-2 : ℤ), 1, 0, 1, 0, 0; 1, -3, 1, 1, 0, 0; 0, 1, -4, 1, 1, 1;
       1, 1, 1, -3, 0, 0; 0, 0, 1, 0, -2, 1; 0, 0, 1, 0, 1, -2]
    (by intro i j; fin_cases i <;> fin_cases j <;> decide) _ ?_
  intro i j; fin_cases i <;> fin_cases j <;> norm_num

private lemma jointGraph_walk_mem_two {a b : Fin 6} (p : jointGraph.Walk a b)
    (ha : a = 0 ∨ a = 1 ∨ a = 3) (hb : b = 4) : (2 : Fin 6) ∈ p.support := by
  induction p with
  | nil => subst hb; rcases ha with h | h | h <;> exact absurd h (by decide)
  | @cons u w _ _ q ih =>
    have hstep : w = 2 ∨ (w = 0 ∨ w = 1 ∨ w = 3) := by fin_cases u <;> fin_cases w <;> simp_all
    exact hstep.elim (fun h ↦ h ▸ List.mem_cons_of_mem u q.start_mem_support)
      (fun hw ↦ List.mem_cons_of_mem u (ih hw hb))

/-- Vertex `2` is a cut vertex ("joint") of `jointGraph`. -/
theorem isCutVertex_jointGraph_two : jointGraph.IsCutVertex 2 :=
  SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mpr
    ⟨0, 4, by decide, by decide, jointGraph_connected 0 4,
      fun p ↦ jointGraph_walk_mem_two p (Or.inl rfl) rfl⟩

/-- `jointObsSet1` satisfies the vertex-count inequality `N ≤ 2 N_S` (`6 ≤ 8`). -/
theorem card_le_two_mul_card_jointObsSet1 : Fintype.card (Fin 6) ≤ 2 * jointObsSet1.card := by
  decide

/-- `jointObsSet1 = {0, 1, 2, 3}` is not dominantly absorbent despite `6 ≤ 2 * S₁.card`. -/
theorem not_isDominantlyAbsorbent_jointObsSet1 :
    ¬ IsDominantlyAbsorbent jointGraph jointObsSet1 := by
  rw [isDominantlyAbsorbent_iff_forall_mulVec_eq_zero]; push Not
  let m4 : {m // m ∈ nonObsFinset jointObsSet1} := ⟨4, by decide⟩
  let m5 : {m // m ∈ nonObsFinset jointObsSet1} := ⟨5, by decide⟩
  let x : {m // m ∈ nonObsFinset jointObsSet1} → ℝ := Pi.single m4 1 - Pi.single m5 1
  have huniv : (Finset.univ : Finset {m // m ∈ nonObsFinset jointObsSet1}) = {m4, m5} := by
    ext ⟨m, hm⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff, m4, m5]
    fin_cases m <;> first | decide | exact absurd hm (by decide)
  refine ⟨x, ?_, fun h0 ↦ by have hm4 : x m4 = 1 := by simp [x, m4, m5]
                             rw [h0, Pi.zero_apply] at hm4; norm_num at hm4⟩
  ext ⟨n, hn⟩
  rw [subLaplacian_mulVec_apply, Pi.zero_apply, huniv,
    Finset.sum_pair (by decide : m4 ≠ m5), laplacianMatrix_jointGraph]
  have hx : x m4 = 1 ∧ x m5 = -1 := by constructor <;> simp [x, m4, m5]
  rw [hx.1, hx.2]; fin_cases n <;> first | (norm_num [m4, m5]; done) | exact absurd hn (by decide)

/-- Canonical ordered `Fin 3` row equivalence for `jointObsSet2 = {0, 1, 4}`. -/
def jointObsSet2Equiv : Fin 3 ≃ {n // n ∈ jointObsSet2} where
  toFun := ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩]
  invFun x := if x.1 = 0 then 0 else if x.1 = 1 then 1 else 2
  left_inv i := by fin_cases i <;> rfl
  right_inv := by rintro ⟨x, hx⟩; fin_cases x <;> first | rfl | exact absurd hx (by decide)

@[simp, grind =]
theorem jointObsSet2Equiv_apply (i : Fin 3) : (jointObsSet2Equiv i).1 = ![0, 1, 4] i := by
  fin_cases i <;> rfl

/-- Canonical ordered `Fin 3` column equivalence for `nonObsFinset jointObsSet2 = {2, 3, 5}`. -/
def jointNonObsSet2Equiv : Fin 3 ≃ {m // m ∈ nonObsFinset jointObsSet2} where
  toFun := ![⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩]
  invFun x := if x.1 = 2 then 0 else if x.1 = 3 then 1 else 2
  left_inv i := by fin_cases i <;> rfl
  right_inv := by rintro ⟨x, hx⟩; fin_cases x <;> first | rfl | exact absurd hx (by decide)

@[simp, grind =]
theorem jointNonObsSet2Equiv_apply (j : Fin 3) : (jointNonObsSet2Equiv j).1 = ![2, 3, 5] j := by
  fin_cases j <;> rfl

/-- Ordered `3 × 3` sub-Laplacian matrix `Δ(S₂; ℰ₂)` for `jointObsSet2 = {0, 1, 4}`. -/
theorem subLaplacian_jointObsSet2_reindex :
    (subLaplacian jointGraph jointObsSet2).reindex
        jointObsSet2Equiv.symm jointNonObsSet2Equiv.symm =
      !![(0 : ℝ), 1, 0; 1, 1, 0; 1, 0, 1] := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, subLaplacian_apply,
    jointObsSet2Equiv_apply, jointNonObsSet2Equiv_apply, laplacianMatrix_jointGraph]
  fin_cases i <;> fin_cases j <;> simp

/-- Ordered `3 × 3` sub-Laplacian `Δ(S₂; ℰ₂)` for `jointObsSet2 = {0, 1, 4}` has `det = -1`. -/
theorem det_subLaplacian_jointGraph_jointObsSet2 :
    ((subLaplacian jointGraph jointObsSet2).reindex
      jointObsSet2Equiv.symm jointNonObsSet2Equiv.symm).det = -1 := by
  rw [subLaplacian_jointObsSet2_reindex, Matrix.det_fin_three]; norm_num

/-- `jointObsSet2 = {0, 1, 4}` is dominantly absorbent on `jointGraph`. -/
theorem isDominantlyAbsorbent_jointObsSet2 : IsDominantlyAbsorbent jointGraph jointObsSet2 := by
  rw [isDominantlyAbsorbent_iff_forall_mulVec_eq_zero]; intro x hx
  let M := (subLaplacian jointGraph jointObsSet2).reindex
    jointObsSet2Equiv.symm jointNonObsSet2Equiv.symm
  have hM : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr <| by
    rw [det_subLaplacian_jointGraph_jointObsSet2]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hmul : M *ᵥ (x ∘ jointNonObsSet2Equiv) = M *ᵥ 0 := by
    rw [Matrix.mulVec_zero]; ext i
    have hi := congrFun hx (jointObsSet2Equiv i)
    rw [subLaplacian_mulVec_apply, Pi.zero_apply, ← Equiv.sum_comp jointNonObsSet2Equiv] at hi
    simpa [M, Matrix.mulVec, dotProduct] using hi
  have h0 : x ∘ jointNonObsSet2Equiv = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr hM) hmul
  ext m; simpa using congrFun h0 (jointNonObsSet2Equiv.symm m)

/-- `jointObsSet2 = {0, 1, 4}` is absorbent on `jointGraph`. -/
theorem isAbsorbent_jointObsSet2 : IsAbsorbent jointGraph (jointObsSet2 : Set (Fin 6)) :=
  isAbsorbent_of_isDominantlyAbsorbent isDominantlyAbsorbent_jointObsSet2

/-- `jointObsSet2 = {0, 1, 4}` is not totally absorbent on `jointGraph` (vertex `4` has neighbors
`{2, 5}` outside `jointObsSet2`), witnessing that Proposition 4.2 requires standard absorbency
(`IsAbsorbent` / `G.IsDominatingSet`) rather than total domination (`IsTotalAbsorbent`). -/
theorem not_isTotalAbsorbent_jointObsSet2 :
    ¬ IsTotalAbsorbent jointGraph (jointObsSet2 : Set (Fin 6)) := by
  rw [isTotalAbsorbent_iff]
  rintro h
  obtain ⟨v, hvS, hadj⟩ := h 4
  fin_cases v <;> simp_all

/-- `jointObsSet2 = {0, 1, 4}` is strategic on `jointGraph`. -/
theorem isStrategic_jointObsSet2 : IsStrategic jointGraph (jointObsSet2 : Set (Fin 6)) :=
  isStrategic_of_isDominantlyAbsorbent isDominantlyAbsorbent_jointObsSet2

end JointGraphSection

/-! ### 4. Five-Vertex Benchmark Network (`g5Graph`) -/

section G5GraphSection

/-- Connectedness of `g5Graph`. -/
theorem g5Graph_connected : g5Graph.Connected :=
  (SimpleGraph.connected_iff_exists_forall_reachable g5Graph).mpr ⟨3, fun v ↦ by
    fin_cases v <;> first | exact Reachable.refl 3 | exact Adj.reachable (by decide)⟩

/-- Explicit `5 × 5` graph Laplacian matrix of `g5Graph`. -/
theorem laplacianMatrix_g5Graph :
    laplacianMatrix g5Graph =
      !![(-2 : ℝ), 0, 0, 1, 1; 0, -3, 1, 1, 1; 0, 1, -2, 1, 0;
         1, 1, 1, -4, 1; 1, 1, 0, 1, -3] := by
  refine laplacianMatrix_eq_of_int g5Graph
    !![(-2 : ℤ), 0, 0, 1, 1; 0, -3, 1, 1, 1; 0, 1, -2, 1, 0;
       1, 1, 1, -4, 1; 1, 1, 0, 1, -3]
    (by intro i j; fin_cases i <;> fin_cases j <;> decide) _ ?_
  intro i j; fin_cases i <;> fin_cases j <;> norm_num

/-- `g5ObsSetDA = {0, 3, 4}` is dominantly absorbent on `g5Graph`. -/
theorem isDominantlyAbsorbent_g5ObsSetDA : IsDominantlyAbsorbent g5Graph g5ObsSetDA := by
  rw [isDominantlyAbsorbent_iff_forall_mulVec_eq_zero]; intro x hx
  let m1 : {m // m ∈ nonObsFinset g5ObsSetDA} := ⟨1, by decide⟩
  let m2 : {m // m ∈ nonObsFinset g5ObsSetDA} := ⟨2, by decide⟩
  have huniv : (Finset.univ : Finset {m // m ∈ nonObsFinset g5ObsSetDA}) = {m1, m2} := by
    ext ⟨m, hm⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff, m1, m2]
    fin_cases m <;> first | decide | exact absurd hm (by decide)
  have hrow4 := congrFun hx ⟨4, by decide⟩
  have hrow3 := congrFun hx ⟨3, by decide⟩
  rw [subLaplacian_mulVec_apply, Pi.zero_apply, huniv,
    Finset.sum_pair (by decide : m1 ≠ m2), laplacianMatrix_g5Graph] at hrow4 hrow3
  norm_num [m1, m2] at hrow4 hrow3
  ext ⟨m, hm⟩; fin_cases m
  · exact absurd hm (by decide)
  · change x m1 = 0; linarith
  · change x m2 = 0; linarith
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

/-- `g5ObsSetDA = {0, 3, 4}` is absorbent on `g5Graph`. -/
theorem isAbsorbent_g5ObsSetDA : IsAbsorbent g5Graph (g5ObsSetDA : Set (Fin 5)) :=
  isAbsorbent_of_isDominantlyAbsorbent isDominantlyAbsorbent_g5ObsSetDA

/-- `g5ObsSetDA = {0, 3, 4}` is strategic on `g5Graph`. -/
theorem isStrategic_g5ObsSetDA : IsStrategic g5Graph (g5ObsSetDA : Set (Fin 5)) :=
  isStrategic_of_isDominantlyAbsorbent isDominantlyAbsorbent_g5ObsSetDA

/-- `g5ObsSetAbs = {0, 3}` is strongly (totally) absorbent on `g5Graph`. -/
theorem isTotalAbsorbent_g5ObsSetAbs : IsTotalAbsorbent g5Graph (g5ObsSetAbs : Set (Fin 5)) :=
  (isTotalAbsorbent_iff g5Graph _).mpr fun u ↦ by
    fin_cases u <;> first | exact ⟨3, by simp, by decide⟩ | exact ⟨0, by simp, by decide⟩

/-- `g5ObsSetAbs = {0, 3}` is absorbent on `g5Graph`. -/
theorem isAbsorbent_g5ObsSetAbs : IsAbsorbent g5Graph (g5ObsSetAbs : Set (Fin 5)) :=
  isTotalAbsorbent_g5ObsSetAbs.isAbsorbent

/-- `g5ObsSetAbs = {0, 3}` is not dominantly absorbent on `g5Graph` (`2 * 2 < 5`). -/
theorem not_isDominantlyAbsorbent_g5ObsSetAbs : ¬ IsDominantlyAbsorbent g5Graph g5ObsSetAbs :=
  fun hdom ↦ (by decide : ¬ (Fintype.card (Fin 5) ≤ 2 * g5ObsSetAbs.card))
    (card_le_two_mul_card_of_isDominantlyAbsorbent hdom)

/-- `g5ObsSetAbs = {0, 3}` is strategic on `g5Graph`. -/
theorem isStrategic_g5ObsSetAbs : IsStrategic g5Graph (g5ObsSetAbs : Set (Fin 5)) := by
  rw [isStrategic_iff_laplacianMatrix_eigenvector_vanish]; intro μ v heig hvan
  have hv0 : v 0 = 0 := hvan 0 (by simp)
  have hv3 : v 3 = 0 := hvan 3 (by simp)
  have hrow0 := congrFun heig 0; have hrow4 := congrFun heig 4; have hrow3 := congrFun heig 3
  rw [laplacianMatrix_g5Graph] at hrow0 hrow4 hrow3
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Pi.smul_apply, smul_eq_mul]
    at hrow0 hrow4 hrow3
  norm_num [hv0, hv3] at hrow0 hrow4 hrow3
  have hv4 : v 4 = 0 := by linarith
  rw [hv4] at hrow4 hrow3
  have hv1 : v 1 = 0 := by linarith
  have hv2 : v 2 = 0 := by linarith
  ext i; fin_cases i <;> assumption

end G5GraphSection

/-! ### 5. Cut-Vertex Sharpness (`path4Graph`) and Connected Mode Collision (`star3Graph`) -/

section SharpnessAndStar3

/-- Connectedness of `path4Graph`. -/
theorem path4Graph_connected : path4Graph.Connected :=
  (SimpleGraph.connected_iff_exists_forall_reachable path4Graph).mpr ⟨1, fun v ↦ by
    fin_cases v <;> first
      | exact Reachable.refl 1
      | exact Adj.reachable (by decide)
      | exact (Adj.reachable (by decide : path4Graph.Adj 1 2)).trans (Adj.reachable (by decide))⟩

private lemma path4Graph_walk_mem_two {a b : Fin 4} (p : path4Graph.Walk a b)
    (ha : a = 0 ∨ a = 1) (hb : b = 3) : (2 : Fin 4) ∈ p.support := by
  induction p with
  | nil => subst hb; rcases ha with h | h <;> exact absurd h (by decide)
  | @cons u w _ _ q ih =>
    have hstep : w = 2 ∨ (w = 0 ∨ w = 1) := by fin_cases u <;> fin_cases w <;> simp_all
    exact hstep.elim (fun h ↦ h ▸ List.mem_cons_of_mem u q.start_mem_support)
      (fun hw ↦ List.mem_cons_of_mem u (ih hw hb))

/-- Vertex `2` is a cut vertex of `path4Graph`. -/
theorem isCutVertex_path4Graph_two : path4Graph.IsCutVertex 2 :=
  SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mpr
    ⟨0, 3, by decide, by decide, path4Graph_connected 0 3,
      fun p ↦ path4Graph_walk_mem_two p (Or.inl rfl) rfl⟩

/-- Component `{3}` in `path4Graph` without `2` has size `1`, with `path4ObsSet ⊆ insert 2 c₁`. -/
theorem card_path4_cutoff_component_eq_one :
    let H := path4Graph.induce ({2}ᶜ : Set (Fin 4))
    let c₁ := H.connectedComponentMk ⟨0, by decide⟩
    let c₂ := H.connectedComponentMk ⟨3, by decide⟩
    c₁ ≠ c₂ ∧ Nat.card {v : {w : Fin 4 // w ≠ 2} // H.connectedComponentMk v = c₂} = 1 ∧
    (path4ObsSet : Set (Fin 4)) ⊆
      insert 2 {v : Fin 4 | ∃ h : v ≠ 2, H.connectedComponentMk ⟨v, h⟩ = c₁} := by
  intro H c₁ c₂
  have hiso : ∀ w : {w : Fin 4 // w ≠ 2}, ¬ H.Adj ⟨3, by decide⟩ w := by
    rintro ⟨w, hw⟩ hadj; change path4Graph.Adj 3 w at hadj; fin_cases w <;> simp_all
  have hwalk_eq : ∀ {w : {w : Fin 4 // w ≠ 2}} (p : H.Walk ⟨3, by decide⟩ w),
      w = ⟨3, by decide⟩ := fun p ↦ by
    cases p with | nil => rfl | cons hadj _ => exact absurd hadj (hiso _)
  refine ⟨fun heq ↦ ?_, Nat.card_eq_one_iff_exists.mpr ⟨⟨⟨3, by decide⟩, rfl⟩, fun ⟨_, hv⟩ ↦ ?_⟩,
    fun x hx ↦ ?_⟩
  · obtain ⟨p⟩ := ConnectedComponent.eq.mp heq.symm
    exact absurd (congrArg Subtype.val (hwalk_eq p)) (by decide)
  · obtain ⟨p⟩ := ConnectedComponent.eq.mp hv.symm; exact Subtype.ext (hwalk_eq p)
  · rcases (mem_path4ObsSet_iff x).mp hx with rfl | rfl | rfl
    · exact Set.mem_insert_of_mem _ ⟨by decide, rfl⟩
    · exact Set.mem_insert_of_mem _ ⟨by decide,
        ConnectedComponent.eq.mpr (Adj.reachable (by decide : path4Graph.Adj 1 0))⟩
    · exact Set.mem_insert 2 _

/-- **Sharpness of `2 ≤ |B₂|` in `not_isDominantlyAbsorbent_of_subset_insert_cutVertex`**:
when `|B₂| = 1`, `path4ObsSet = {0, 1, 2}` is dominantly absorbent despite `2` being a joint. -/
theorem isDominantlyAbsorbent_path4ObsSet : IsDominantlyAbsorbent path4Graph path4ObsSet := by
  rw [isDominantlyAbsorbent_iff_forall_mulVec_eq_zero]; intro x hx
  let m3 : {m // m ∈ nonObsFinset path4ObsSet} := ⟨3, by decide⟩
  have huniv : (Finset.univ : Finset {m // m ∈ nonObsFinset path4ObsSet}) = {m3} := by
    ext ⟨m, hm⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff, m3]
    fin_cases m <;> first | decide | exact absurd hm (by decide)
  have h23 : laplacianMatrix path4Graph 2 3 = 1 := by
    rw [laplacianMatrix_apply_ne path4Graph (by decide)]; simp
  have hrow2 := congrFun hx ⟨2, by decide⟩
  rw [subLaplacian_mulVec_apply, Pi.zero_apply, huniv, Finset.sum_singleton] at hrow2
  change laplacianMatrix path4Graph 2 3 * x m3 = 0 at hrow2
  rw [h23, one_mul] at hrow2
  ext ⟨m, hm⟩; fin_cases m <;> first | exact absurd hm (by decide) | exact hrow2

/-- Connectedness of the four-vertex star graph `star3Graph` (`K_{1,3}`). -/
theorem star3Graph_connected : star3Graph.Connected :=
  (SimpleGraph.connected_iff_exists_forall_reachable star3Graph).mpr ⟨0, fun v ↦ by
    fin_cases v <;> first | exact Reachable.refl 0 | exact Adj.reachable (by decide)⟩

/-- Explicit `4 × 4` Laplacian matrix of `star3Graph`. -/
theorem laplacianMatrix_star3Graph :
    laplacianMatrix star3Graph =
      !![(-3 : ℝ), 1, 1, 1; 1, -1, 0, 0; 1, 0, -1, 0; 1, 0, 0, -1] := by
  refine laplacianMatrix_eq_of_int star3Graph
    !![(-3 : ℤ), 1, 1, 1; 1, -1, 0, 0; 1, 0, -1, 0; 1, 0, 0, -1]
    (by intro i j; fin_cases i <;> fin_cases j <;> decide) _ ?_
  intro i j; fin_cases i <;> fin_cases j <;> norm_num

/-- Multiplicity of eigenvalue `0` on `star3Graph` equals `1`. -/
theorem finrank_laplacianEigenspace_star3Graph_zero :
    Module.finrank ℝ (laplacianEigenspace star3Graph 0) = 1 :=
  finrank_laplacianEigenspace_zero_eq_one star3Graph star3Graph_connected

private lemma star3_eig_bounds :
    (1 : ℝ) ∈ laplacianEigSpectrum star3Graph ∧
    2 ≤ Module.finrank ℝ (laplacianEigenspace star3Graph 1) ∧
    (4 : ℝ) ∈ laplacianEigSpectrum star3Graph ∧
    1 ≤ Module.finrank ℝ (laplacianEigenspace star3Graph 4) := by
  let u1 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, -1, 0]
  let u2 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 0, 1, -1]
  let u4 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![-3, 1, 1, 1]
  have heig : ∀ (μ : ℝ) (w : EuclideanSpace ℝ (Fin 4)),
      (∀ i : Fin 4, ∑ j, laplacianMatrix star3Graph i j * w j = -μ * w i) →
      w ∈ laplacianEigenspace star3Graph μ := fun μ w hw ↦
    (mem_laplacianEigenspace_iff_mulVec star3Graph μ w).mpr <| funext fun i ↦ by
      simpa [Matrix.mulVec, dotProduct] using hw i
  have hu1 : u1 ∈ laplacianEigenspace star3Graph 1 := heig 1 u1 fun i ↦ by
    rw [laplacianMatrix_star3Graph, Fin.sum_univ_four]; fin_cases i <;> norm_num [u1]
  have hu2 : u2 ∈ laplacianEigenspace star3Graph 1 := heig 1 u2 fun i ↦ by
    rw [laplacianMatrix_star3Graph, Fin.sum_univ_four]; fin_cases i <;> norm_num [u2]
  have hu4 : u4 ∈ laplacianEigenspace star3Graph 4 := heig 4 u4 fun i ↦ by
    rw [laplacianMatrix_star3Graph, Fin.sum_univ_four]; fin_cases i <;> norm_num [u4]
  have hu1_ne : u1 ≠ 0 := fun h ↦ by
    have h1 := congrFun (congrArg WithLp.ofLp h) 1; norm_num [u1] at h1
  have hu4_ne : u4 ≠ 0 := fun h ↦ by
    have h1 := congrFun (congrArg WithLp.ofLp h) 1; norm_num [u4] at h1
  let v : Fin 2 → laplacianEigenspace star3Graph 1 := ![⟨u1, hu1⟩, ⟨u2, hu2⟩]
  have hlin : LinearIndependent ℝ v := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have hval : c 0 • u1 + c 1 • u2 = 0 := by
      simpa [Fin.sum_univ_two, v] using congrArg Subtype.val hc
    have hc1 := congrFun (congrArg WithLp.ofLp hval) 1
    have hc3 := congrFun (congrArg WithLp.ofLp hval) 3
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul, u1, u2] at hc1 hc3
    norm_num at hc1 hc3; fin_cases i <;> assumption
  exact ⟨(mem_laplacianEigSpectrum_iff star3Graph 1).mpr fun hb ↦
      hu1_ne ((Submodule.mem_bot ℝ).mp (hb ▸ hu1)),
    by simpa using hlin.fintype_card_le_finrank,
    (mem_laplacianEigSpectrum_iff star3Graph 4).mpr fun hb ↦
      hu4_ne ((Submodule.mem_bot ℝ).mp (hb ▸ hu4)),
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨u4, hu4⟩, Subtype.coe_ne_coe.mp hu4_ne⟩⟩

private lemma star3_spectrum_and_finranks :
    laplacianEigSpectrum star3Graph = {0, 1, 4} ∧
    Module.finrank ℝ (laplacianEigenspace star3Graph 1) = 2 ∧
    Module.finrank ℝ (laplacianEigenspace star3Graph 4) = 1 := by
  have hsum : ∑ μ ∈ laplacianEigSpectrum star3Graph,
      Module.finrank ℝ (laplacianEigenspace star3Graph μ) = 4 := by
    have hs := sum_finrank_laplacianEigenspace_eq_card star3Graph
    rw [Fintype.card_fin] at hs; refine Eq.trans ?_ hs; symm
    refine Finset.sum_bij (fun k _ ↦ omegaSq star3Graph k)
      (fun k _ ↦ omegaSq_mem_laplacianEigSpectrum star3Graph k)
      (fun _ _ _ _ h ↦ (omegaSq_strictMono star3Graph).injective h)
      (fun μ hμ ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨k, rfl⟩ := (mem_laplacianEigSpectrum_iff_exists_omegaSq star3Graph μ).mp hμ
    exact ⟨k, Finset.mem_univ k, rfl⟩
  have h0 := zero_mem_laplacianEigSpectrum star3Graph
  obtain ⟨h1, hf1, h4, hf4⟩ := star3_eig_bounds
  have hf0 := finrank_laplacianEigenspace_star3Graph_zero
  let S0 : Finset ℝ := {0, 1, 4}
  have hsub : S0 ⊆ laplacianEigSpectrum star3Graph := fun μ hμ ↦ by
    simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hμ
    rcases hμ with rfl | rfl | rfl <;> assumption
  have hS0_eq : ∑ μ ∈ S0, Module.finrank ℝ (laplacianEigenspace star3Graph μ) =
      1 + Module.finrank ℝ (laplacianEigenspace star3Graph 1) +
        Module.finrank ℝ (laplacianEigenspace star3Graph 4) := by
    dsimp only [S0]
    rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
      Finset.sum_singleton, hf0]
    omega
  have hle0 := Finset.sum_le_sum_of_subset
    (f := fun ν ↦ Module.finrank ℝ (laplacianEigenspace star3Graph ν)) hsub
  rw [hS0_eq, hsum] at hle0
  refine ⟨Finset.Subset.antisymm (fun μ hμ ↦ by_contra fun hnot ↦ ?_) hsub, by omega, by omega⟩
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((mem_laplacianEigSpectrum_iff star3Graph μ).mp hμ)
  have hpos : 1 ≤ Module.finrank ℝ (laplacianEigenspace star3Graph μ) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x, hx⟩, Subtype.coe_ne_coe.mp hx0⟩
  have hle := Finset.sum_le_sum_of_subset
    (f := fun ν ↦ Module.finrank ℝ (laplacianEigenspace star3Graph ν))
    (Finset.insert_subset hμ hsub)
  rw [Finset.sum_insert hnot, hS0_eq, hsum] at hle; omega

/-- The distinct nonnegative Laplacian eigenvalues of `star3Graph` are `{0, 1, 4}`. -/
theorem laplacianEigSpectrum_star3Graph : laplacianEigSpectrum star3Graph = {0, 1, 4} :=
  star3_spectrum_and_finranks.1

/-- Multiplicity of eigenvalue `1` on `star3Graph` equals `2`. -/
theorem finrank_laplacianEigenspace_star3Graph_one :
    Module.finrank ℝ (laplacianEigenspace star3Graph 1) = 2 := star3_spectrum_and_finranks.2.1

/-- Multiplicity of eigenvalue `4` on `star3Graph` equals `1`. -/
theorem finrank_laplacianEigenspace_star3Graph_four :
    Module.finrank ℝ (laplacianEigenspace star3Graph 4) = 1 := star3_spectrum_and_finranks.2.2

/-- Number of distinct Laplacian eigenvalues of `star3Graph` equals `3`. -/
theorem card_laplacianEigSpectrum_star3Graph : (laplacianEigSpectrum star3Graph).card = 3 := by
  rw [laplacianEigSpectrum_star3Graph, Finset.card_insert_of_notMem (by norm_num),
    Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]

/-- Sorted eigenvalue multiplicities `m_k` of `star3Graph`. -/
@[expose]
def star3Mult (k : Fin (laplacianEigSpectrum star3Graph).card) : ℕ :=
  Module.finrank ℝ (laplacianEigenspace star3Graph (omegaSq star3Graph k))
theorem star3Mult_def :
    star3Mult = fun k ↦
      Module.finrank ℝ (laplacianEigenspace star3Graph (omegaSq star3Graph k)) := by rfl
@[simp, grind =]
theorem star3Mult_apply (k : Fin (laplacianEigSpectrum star3Graph).card) :
    star3Mult k = Module.finrank ℝ (laplacianEigenspace star3Graph (omegaSq star3Graph k)) := by
  rfl

/-- Sorted eigenvalues `ω_k²` of `star3Graph` are `0, 1, 4`. -/
theorem omegaSq_star3Graph_vals :
    omegaSq star3Graph ⟨0, by rw [card_laplacianEigSpectrum_star3Graph]; decide⟩ = 0 ∧
    omegaSq star3Graph ⟨1, by rw [card_laplacianEigSpectrum_star3Graph]; decide⟩ = 1 ∧
    omegaSq star3Graph ⟨2, by rw [card_laplacianEigSpectrum_star3Graph]; decide⟩ = 4 := by
  let k0 : Fin (laplacianEigSpectrum star3Graph).card :=
    ⟨0, by rw [card_laplacianEigSpectrum_star3Graph]; decide⟩
  let k1 : Fin (laplacianEigSpectrum star3Graph).card :=
    ⟨1, by rw [card_laplacianEigSpectrum_star3Graph]; decide⟩
  let k2 : Fin (laplacianEigSpectrum star3Graph).card :=
    ⟨2, by rw [card_laplacianEigSpectrum_star3Graph]; decide⟩
  have hm0 := omegaSq_mem_laplacianEigSpectrum star3Graph k0
  have hm1 := omegaSq_mem_laplacianEigSpectrum star3Graph k1
  have hm2 := omegaSq_mem_laplacianEigSpectrum star3Graph k2
  rw [laplacianEigSpectrum_star3Graph] at hm0 hm1 hm2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2
  have hlt01 : omegaSq star3Graph k0 < omegaSq star3Graph k1 :=
    omegaSq_strictMono star3Graph (by change (0 : ℕ) < 1; decide)
  have hlt12 : omegaSq star3Graph k1 < omegaSq star3Graph k2 :=
    omegaSq_strictMono star3Graph (by change (1 : ℕ) < 2; decide)
  rcases hm0 with h0 | h0 | h0 <;> rcases hm1 with h1 | h1 | h1 <;>
    rcases hm2 with h2 | h2 | h2 <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **Connected-graph mode-index collision**: `naivePaperModeIndex 2 2 = naivePaperModeIndex 3 1`
collides on the valid mode pairs `(2, 2)` and `(3, 1)` of the connected graph `star3Graph`. -/
theorem star3_naivePaperModeIndex_collision :
    star3Graph.Connected ∧ (laplacianEigSpectrum star3Graph).card = 3 ∧
    2 ≤ Module.finrank ℝ (laplacianEigenspace star3Graph 1) ∧
    1 ≤ Module.finrank ℝ (laplacianEigenspace star3Graph 4) ∧
    naivePaperModeIndex 2 2 = 3 ∧ naivePaperModeIndex 3 1 = 3 ∧
    naivePaperModeIndex 2 2 = naivePaperModeIndex 3 1 := by
  refine ⟨star3Graph_connected, card_laplacianEigSpectrum_star3Graph, ?_, ?_, rfl, rfl, rfl⟩
  · rw [finrank_laplacianEigenspace_star3Graph_one]
  · rw [finrank_laplacianEigenspace_star3Graph_four]

/-- **Bijective block-offset separation on `star3Graph`**: `modeBlockEquiv star3Mult` maps
`(1, 1)` to `2` and `(2, 0)` to `3`, separating the modes merged by `naivePaperModeIndex`. -/
theorem star3_modeBlockEquiv_ne
    (hm1 : 1 < star3Mult ⟨1, by rw [card_laplacianEigSpectrum_star3Graph]; decide⟩ := by
      rw [star3Mult_apply, omegaSq_star3Graph_vals.2.1,
        finrank_laplacianEigenspace_star3Graph_one]; decide)
    (hm2 : 0 < star3Mult ⟨2, by rw [card_laplacianEigSpectrum_star3Graph]; decide⟩ := by
      rw [star3Mult_apply, omegaSq_star3Graph_vals.2.2,
        finrank_laplacianEigenspace_star3Graph_four]; decide) :
    (modeBlockEquiv star3Mult
      ⟨⟨1, by rw [card_laplacianEigSpectrum_star3Graph]; decide⟩, ⟨1, hm1⟩⟩ : ℕ) = 2 ∧
    (modeBlockEquiv star3Mult
      ⟨⟨2, by rw [card_laplacianEigSpectrum_star3Graph]; decide⟩, ⟨0, hm2⟩⟩ : ℕ) = 3 ∧
    modeBlockEquiv star3Mult
      ⟨⟨1, by rw [card_laplacianEigSpectrum_star3Graph]; decide⟩, ⟨1, hm1⟩⟩ ≠
    modeBlockEquiv star3Mult
      ⟨⟨2, by rw [card_laplacianEigSpectrum_star3Graph]; decide⟩, ⟨0, hm2⟩⟩ := by
  obtain ⟨hw0, hw1, _⟩ := omegaSq_star3Graph_vals
  let k0 : Fin (laplacianEigSpectrum star3Graph).card :=
    ⟨0, by rw [card_laplacianEigSpectrum_star3Graph]; decide⟩
  let k1 : Fin (laplacianEigSpectrum star3Graph).card :=
    ⟨1, by rw [card_laplacianEigSpectrum_star3Graph]; decide⟩
  let k2 : Fin (laplacianEigSpectrum star3Graph).card :=
    ⟨2, by rw [card_laplacianEigSpectrum_star3Graph]; decide⟩
  have huniv : (Finset.univ : Finset (Fin (laplacianEigSpectrum star3Graph).card)) =
      {k0, k1, k2} := by
    ext ⟨i, hi⟩; rw [card_laplacianEigSpectrum_star3Graph] at hi
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      k0, k1, k2, true_iff]; omega
  have hoff1 : modeBlockOffset star3Mult k1 = 1 := by
    rw [modeBlockOffset_apply, huniv, Finset.sum_insert (by simp [Fin.ext_iff, k0, k1, k2]),
      Finset.sum_insert (by simp [Fin.ext_iff, k1, k2]), Finset.sum_singleton,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by change (0 : ℕ) < 1; decide : k0 < k1) h),
      ite_eq_right_iff.mpr (fun h : k1 < k1 ↦ absurd h (lt_irrefl k1)),
      ite_eq_right_iff.mpr (fun h : k2 < k1 ↦ absurd h (by change ¬ ((2 : ℕ) < 1); decide)),
      star3Mult_apply, hw0, finrank_laplacianEigenspace_star3Graph_zero]; rfl
  have hoff2 : modeBlockOffset star3Mult k2 = 3 := by
    rw [modeBlockOffset_apply, huniv, Finset.sum_insert (by simp [Fin.ext_iff, k0, k1, k2]),
      Finset.sum_insert (by simp [Fin.ext_iff, k1, k2]), Finset.sum_singleton,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by change (0 : ℕ) < 2; decide : k0 < k2) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by change (1 : ℕ) < 2; decide : k1 < k2) h),
      ite_eq_right_iff.mpr (fun h : k2 < k2 ↦ absurd h (lt_irrefl k2)), star3Mult_apply,
      star3Mult_apply, hw0, hw1, finrank_laplacianEigenspace_star3Graph_zero,
      finrank_laplacianEigenspace_star3Graph_one]; rfl
  have hval1 : (modeBlockEquiv star3Mult ⟨k1, ⟨1, hm1⟩⟩ : ℕ) = 2 := by
    rw [modeBlockEquiv_apply, modeBlockIndex_val, hoff1]; rfl
  have hval2 : (modeBlockEquiv star3Mult ⟨k2, ⟨0, hm2⟩⟩ : ℕ) = 3 := by
    rw [modeBlockEquiv_apply, modeBlockIndex_val, hoff2]; rfl
  refine ⟨hval1, hval2, fun heq ↦ ?_⟩
  have hval : (modeBlockEquiv star3Mult ⟨k1, ⟨1, hm1⟩⟩ : ℕ) =
      (modeBlockEquiv star3Mult ⟨k2, ⟨0, hm2⟩⟩ : ℕ) := congrArg Fin.val heq
  omega

end SharpnessAndStar3

/-! ### 6. Joint Intended-Domain Non-Vacuity Witnesses on `g5Graph` -/

section NonVacuityWitnesses

/-- Nonzero constant healthy forcing `F^{sour}(t) = (1, 1, 1, 1, 1)ᵀ` on `g5Graph`. -/
def exampleFsour : ℝ → EuclideanSpace ℝ (Fin 5) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
theorem exampleFsour_def :
    exampleFsour = fun _ ↦ WithLp.toLp 2 (fun _ : Fin 5 ↦ (1 : ℝ)) := by rfl
@[simp, grind =]
theorem exampleFsour_apply (t : ℝ) (n : Fin 5) : exampleFsour t n = 1 := by rfl

/-- Nonzero sinusoidal disturbance `F^{dis}` supported on `t > 1` at non-observation vertex `1`
with profile `sin(π (t - 1) / 2)`. -/
def exampleFdis : ℝ → EuclideanSpace ℝ (Fin 5) :=
  fun t ↦ WithLp.toLp 2 (Pi.single 1 (if 1 < t then Real.sin (Real.pi * (t - 1) / 2) else 0))

theorem exampleFdis_def :
    exampleFdis = fun t ↦ WithLp.toLp 2
      (Pi.single (1 : Fin 5) (if 1 < t then Real.sin (Real.pi * (t - 1) / 2) else 0)) := by rfl

@[simp, grind =]
theorem exampleFdis_apply (t : ℝ) (n : Fin 5) :
    exampleFdis t n =
      if n = 1 then (if 1 < t then Real.sin (Real.pi * (t - 1) / 2) else 0) else 0 := by
  unfold exampleFdis; change Pi.single (1 : Fin 5) _ n = _
  by_cases hn : n = 1
  · subst hn; simp
  · rw [Pi.single_eq_of_ne hn, ite_eq_right_iff.mpr fun h ↦ absurd h hn]

/-- `exampleFsour` is nonzero. -/
theorem exampleFsour_ne_zero : exampleFsour ≠ 0 := fun h ↦ by
  have h0 : exampleFsour 0 0 = 0 := by simp [h]
  norm_num at h0

/-- `exampleFdis` is continuous on `ℝ` (vanishing continuously across `t = 1`). -/
theorem continuous_exampleFdis : Continuous exampleFdis := by
  have hscalar :
      Continuous (fun t : ℝ ↦ if 1 < t then Real.sin (Real.pi * (t - 1) / 2) else 0) := by
    have heq : (fun t : ℝ ↦ if 1 < t then Real.sin (Real.pi * (t - 1) / 2) else 0) =
        fun t ↦ Real.sin (Real.pi * max 0 (t - 1) / 2) := by
      ext t; by_cases ht : 1 < t
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, max_eq_right (sub_nonneg.mpr ht.le)]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht,
          max_eq_left (sub_nonpos.mpr (not_lt.mp ht)), mul_zero, zero_div, Real.sin_zero]
    rw [heq]
    have harg : Continuous (fun t : ℝ ↦ Real.pi * max 0 (t - 1) / 2) :=
      (continuous_const.mul
        (continuous_const.max (continuous_id.sub continuous_const))).div_const 2
    exact Real.continuous_sin.comp harg
  let e1 : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 (Pi.single 1 1)
  have hvec : exampleFdis =
      fun t ↦ (if 1 < t then Real.sin (Real.pi * (t - 1) / 2) else 0) • e1 := by
    ext t n; simp only [exampleFdis_apply, e1, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hn : n = 1 <;> [subst hn; skip] <;> simp [*]
  rw [hvec]; exact hscalar.smul continuous_const

/-- `exampleFdis` is nonzero on `(1, 2)` (both pointwise and modulo null sets). -/
theorem exampleFdis_not_ae_zero_Ioo :
    exampleFdis ≠ 0 ∧ ¬ (exampleFdis =ᵐ[volume.restrict (Ioo 1 2)] 0) := by
  have hpos : ∀ t ∈ Ioo (5 / 4 : ℝ) (7 / 4), 0 < exampleFdis t 1 := fun t ht ↦ by
    rw [exampleFdis_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith [ht.1] : (1 : ℝ) < t) h)]
    exact Real.sin_pos_of_pos_of_lt_pi
      (by have := Real.pi_pos; nlinarith [ht.1]) (by have := Real.pi_pos; nlinarith [ht.2])
  refine ⟨fun h0 ↦ by have h := hpos (3 / 2) (by norm_num); simp [h0] at h, fun hae ↦ ?_⟩
  have hae_sub : ∀ᵐ t ∂volume.restrict (Ioo (5 / 4 : ℝ) (7 / 4)), exampleFdis t = 0 :=
    ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo (by norm_num : (1 : ℝ) ≤ 5 / 4) (by norm_num : (7 / 4 : ℝ) ≤ 2)) hae
  have hfalse : ∀ᵐ _ ∂volume.restrict (Ioo (5 / 4 : ℝ) (7 / 4)), False := by
    rw [ae_restrict_iff' measurableSet_Ioo] at hae_sub ⊢
    filter_upwards [hae_sub] with t ht htmem
    have hp := hpos t htmem
    have hz : exampleFdis t 1 = 0 := by simpa using congrFun (congrArg WithLp.ofLp (ht htmem)) 1
    linarith
  have hvol : volume (Ioo (5 / 4 : ℝ) (7 / 4)) = 0 := by
    have h0 := ae_iff.mp hfalse
    simpa [Measure.restrict_apply_univ] using h0
  rw [Real.volume_Ioo] at hvol; norm_num at hvol

/-- `exampleFdis` satisfies the initial-window silence condition `SatisfiesC1 1`. -/
theorem satisfiesC1_exampleFdis : SatisfiesC1 1 exampleFdis :=
  SatisfiesC1.of_eqOn fun t ht ↦ by
    ext n; rw [exampleFdis_apply, Pi.zero_apply]; simp [not_lt.mpr ht.2.le]

/-- `exampleFdis` satisfies `SatisfiesC2` on `g5ObsSetDA = {0, 3, 4}` over `(0, 2)`. -/
theorem satisfiesC2_g5ObsSetDA_exampleFdis :
    SatisfiesC2 (g5ObsSetDA : Set (Fin 5)) 2 exampleFdis :=
  SatisfiesC2.of_eqOn fun n hn t _ ↦ by
    have hne : n ≠ 1 := by rcases (mem_g5ObsSetDA_iff n).mp hn with rfl | rfl | rfl <;> decide
    simp [exampleFdis_apply, hne]

/-- `exampleFdis` satisfies `SatisfiesC2` on `g5ObsSetAbs = {0, 3}` over `(0, 2)`. -/
theorem satisfiesC2_g5ObsSetAbs_exampleFdis :
    SatisfiesC2 (g5ObsSetAbs : Set (Fin 5)) 2 exampleFdis :=
  SatisfiesC2.of_eqOn fun n hn t _ ↦ by
    have hne : n ≠ 1 := by rcases (mem_g5ObsSetAbs_iff n).mp hn with rfl | rfl <;> decide
    simp [exampleFdis_apply, hne]

/-- `L²(0, 2)` membership of `exampleFsour` and `exampleFdis`. -/
theorem memLp_exampleFsour_and_exampleFdis :
    MemLp exampleFsour 2 (volume.restrict (Ioo 0 2)) ∧
    MemLp exampleFdis 2 (volume.restrict (Ioo 0 2)) ∧
    MemLp (exampleFsour + exampleFdis) 2 (volume.restrict (Ioo 0 2)) := by
  have hFsour : MemLp exampleFsour 2 (volume.restrict (Ioo 0 2)) :=
    continuous_const.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  have hFdis : MemLp exampleFdis 2 (volume.restrict (Ioo 0 2)) :=
    continuous_exampleFdis.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  exact ⟨hFsour, hFdis, hFsour.add hFdis⟩

/-- **Joint witness 1 (`forwardProblem_existsUnique_of_memLp`)**: unique trajectory on `g5Graph`
with nonzero `exampleFsour`, nonzero `exampleFdis`, and nonzero initial displacement. -/
theorem g5_forwardProblem_witness :
    ∃ X Vdot : ℝ → EuclideanSpace ℝ (Fin 5),
      IsNetworkSolOn g5Graph 1 (exampleFsour + exampleFdis) 0 2 X Vdot ∧
      X 0 = EuclideanSpace.single 0 1 ∧ Vdot 0 = 0 ∧
      ∀ X' Vdot', IsNetworkSolOn g5Graph 1 (exampleFsour + exampleFdis) 0 2 X' Vdot' →
        X' 0 = EuclideanSpace.single 0 1 → Vdot' 0 = 0 →
        EqOn X' X (Icc 0 2) ∧ EqOn Vdot' Vdot (Icc 0 2) :=
  forwardProblem_existsUnique_of_memLp g5Graph 1 (by norm_num : (0 : ℝ) ≤ 2)
    memLp_exampleFsour_and_exampleFdis.2.2 (EuclideanSpace.single 0 1) 0

/-- **Joint witness 2 (`identifiability_of_isDominantlyAbsorbent`)**: unique recovery of
`(X₁, V₁)` and `exampleFdis` on `g5Graph` from observations on `g5ObsSetDA = {0, 3, 4}`. -/
theorem g5_identifiability_witness :
    ∃ X₁ V₁ : ℝ → EuclideanSpace ℝ (Fin 5),
      IsNetworkSolOn g5Graph 1 (exampleFsour + exampleFdis) 0 2 X₁ V₁ ∧
      ¬ (exampleFdis =ᵐ[volume.restrict (Ioo 1 2)] 0) ∧
      ∀ (Fdis₂ X₂ V₂ : ℝ → EuclideanSpace ℝ (Fin 5)),
        IntegrableOn Fdis₂ (Ioo 0 2) → SatisfiesC1 1 Fdis₂ →
        SatisfiesC2 (g5ObsSetDA : Set (Fin 5)) 2 Fdis₂ →
        IsNetworkSolOn g5Graph 1 (exampleFsour + Fdis₂) 0 2 X₂ V₂ →
        (∀ t ∈ Ioo 0 2, ∀ n ∈ g5ObsSetDA, X₂ t n = X₁ t n) →
        X₂ 0 = X₁ 0 ∧ V₂ 0 = V₁ 0 ∧ EqOn X₂ X₁ (Icc 0 2) ∧ EqOn V₂ V₁ (Icc 0 2) ∧
          Fdis₂ =ᵐ[volume.restrict (Ioo 1 2)] exampleFdis := by
  obtain ⟨X₁, V₁, hsol₁, _, _, _⟩ := g5_forwardProblem_witness
  exact ⟨X₁, V₁, hsol₁, exampleFdis_not_ae_zero_Ioo.2,
    fun Fdis₂ X₂ V₂ hFdis₂ hC1₂ hC2₂ hsol₂ hobs ↦
      identifiability_of_isDominantlyAbsorbent g5Graph (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (1 : ℝ) ≤ 2) isStrategic_g5ObsSetDA isDominantlyAbsorbent_g5ObsSetDA
        (integrableOn_of_memLp memLp_exampleFsour_and_exampleFdis.1)
        (integrableOn_of_memLp memLp_exampleFsour_and_exampleFdis.2.1) hFdis₂
        satisfiesC1_exampleFdis hC1₂ satisfiesC2_g5ObsSetDA_exampleFdis hC2₂ hsol₁ hsol₂ hobs⟩

/-- Eigenvalue multiplicities `m_k` of `g5Graph` for healthy-state modal reconstruction. -/
@[expose]
def g5Mult (k : Fin (laplacianEigSpectrum g5Graph).card) : ℕ :=
  Module.finrank ℝ (laplacianEigenspace g5Graph (omegaSq g5Graph k))
theorem g5Mult_def :
    g5Mult = fun k ↦ Module.finrank ℝ (laplacianEigenspace g5Graph (omegaSq g5Graph k)) := by rfl
@[simp, grind =]
theorem g5Mult_apply (k : Fin (laplacianEigSpectrum g5Graph).card) :
    g5Mult k = Module.finrank ℝ (laplacianEigenspace g5Graph (omegaSq g5Graph k)) := by rfl

/-- Canonical orthonormal eigenvector bases `v_k` of `g5Graph`. -/
def g5EigBasis (k : Fin (laplacianEigSpectrum g5Graph).card) :
    OrthonormalBasis (Fin (g5Mult k)) ℝ (laplacianEigenspace g5Graph (omegaSq g5Graph k)) :=
  stdOrthonormalBasis ℝ (laplacianEigenspace g5Graph (omegaSq g5Graph k))
theorem g5EigBasis_def (k : Fin (laplacianEigSpectrum g5Graph).card) :
    g5EigBasis k = stdOrthonormalBasis ℝ (laplacianEigenspace g5Graph (omegaSq g5Graph k)) := by
  rfl

/-- **Joint witness 3 (`existsUnique_minimizer_initialCondLeastSquares`)**: unique minimizer of
the healthy least-squares functional on `g5Graph` with strategic set `g5ObsSetAbs = {0, 3}`. -/
theorem g5_healthyLeastSquares_witness :
    ∃ XF X₁ : ℝ → EuclideanSpace ℝ (Fin 5),
      (∃ VF, IsNetworkSolOn g5Graph 1 exampleFsour 0 2 XF VF ∧ XF 0 = 0 ∧ VF 0 = 0) ∧
      (∃ V₁, IsNetworkSolOn g5Graph 1 (exampleFsour + exampleFdis) 0 2 X₁ V₁ ∧
        X₁ 0 = EuclideanSpace.single 0 1) ∧
      ∃! Y₀ : Fin (2 * ∑ k, g5Mult k) → ℝ,
        ∀ Y, initialCondLeastSquares g5Graph g5Mult g5EigBasis g5ObsSetAbs 1 1
            (fun n t ↦ XF t n) (fun n t ↦ X₁ t n) Y₀ ≤
          initialCondLeastSquares g5Graph g5Mult g5EigBasis g5ObsSetAbs 1 1
            (fun n t ↦ XF t n) (fun n t ↦ X₁ t n) Y := by
  obtain ⟨XF, VF, hsolF, hXF0, hVF0, _⟩ := forwardProblem_existsUnique_of_memLp g5Graph 1
    (by norm_num : (0 : ℝ) ≤ 2) memLp_exampleFsour_and_exampleFdis.1 0 0
  obtain ⟨X₁, V₁, hsol₁, hX₁0, _, _⟩ := g5_forwardProblem_witness
  have hXF_cont : ContinuousOn XF (Icc 0 1) :=
    ((isNetworkSolOn_def g5Graph 1 exampleFsour 0 2 XF VF).mp hsolF).1.mono
      (Icc_subset_Icc le_rfl (by norm_num))
  have hX₁_cont : ContinuousOn X₁ (Icc 0 1) :=
    ((isNetworkSolOn_def g5Graph 1 (exampleFsour + exampleFdis) 0 2 X₁ V₁).mp hsol₁).1.mono
      (Icc_subset_Icc le_rfl (by norm_num))
  have hdiff : ∀ n ∈ g5ObsSetAbs,
      MemLp (fun t ↦ XF t n - X₁ t n) 2 (volume.restrict (Ioo 0 1)) := fun n _ ↦ by
    let pr : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 5 ↦ ℝ) n
    exact ((pr.continuous.comp_continuousOn hXF_cont).sub
      (pr.continuous.comp_continuousOn hX₁_cont)).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  exact ⟨XF, X₁, ⟨VF, hsolF, hXF0, hVF0⟩, ⟨V₁, hsol₁, hX₁0⟩,
    existsUnique_minimizer_initialCondLeastSquares g5Graph g5Mult g5EigBasis
      isStrategic_g5ObsSetAbs 1 (by norm_num : (0 : ℝ) < 1)
      (fun n t ↦ XF t n) (fun n t ↦ X₁ t n) hdiff⟩

/-- Sample grid `t_i = 1 + (i + 1) / 4` (`i ∈ Fin 4`) in `(1, 2]` on `g5Graph`. -/
def g5SampleTimes (i : Fin 4) : ℝ := 1 + ((i : ℝ) + 1) / 4
theorem g5SampleTimes_def : g5SampleTimes = fun i : Fin 4 ↦ 1 + ((i : ℝ) + 1) / 4 := by rfl
@[simp, grind =]
theorem g5SampleTimes_apply (i : Fin 4) : g5SampleTimes i = 1 + ((i : ℝ) + 1) / 4 := by rfl

/-- **Joint witness 4 (`existsUnique_minimizer_tikhonov`)**: unique Tikhonov minimizer on
`g5Graph` with absorbent non-dominantly-absorbent strategic set `g5ObsSetAbs = {0, 3}`. -/
theorem g5_tikhonov_witness :
    IsStrategic g5Graph (g5ObsSetAbs : Set (Fin 5)) ∧
    IsAbsorbent g5Graph (g5ObsSetAbs : Set (Fin 5)) ∧
    ¬ IsDominantlyAbsorbent g5Graph g5ObsSetAbs ∧
    ∃ XR : ℝ → EuclideanSpace ℝ (Fin 5),
      (∃ VR, IsNetworkSolOn g5Graph 1 exampleFdis 1 2 XR VR) ∧
      ∃! X₀ : ({m // m ∈ nonObsFinset g5ObsSetAbs} × Fin (3 + 1)) → ℝ,
        ∀ X, tikhonovObjective g5Graph g5ObsSetAbs 3 1 2 g5SampleTimes
            (fun r ↦ residualObsRhs g5Graph g5ObsSetAbs 1 XR (deriv XR)
              (iteratedDeriv 2 XR) (g5SampleTimes r.1) r.2) (1 / 100) X₀ ≤
          tikhonovObjective g5Graph g5ObsSetAbs 3 1 2 g5SampleTimes
            (fun r ↦ residualObsRhs g5Graph g5ObsSetAbs 1 XR (deriv XR)
              (iteratedDeriv 2 XR) (g5SampleTimes r.1) r.2) (1 / 100) X := by
  have hFdis_mem : MemLp exampleFdis 2 (volume.restrict (Ioo 1 2)) :=
    continuous_exampleFdis.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  obtain ⟨XR, VR, hsolR, _, _, _⟩ := forwardProblem_existsUnique_of_memLp g5Graph 1
    (by norm_num : (1 : ℝ) ≤ 2) hFdis_mem 0 0
  exact ⟨isStrategic_g5ObsSetAbs, isAbsorbent_g5ObsSetAbs,
    not_isDominantlyAbsorbent_g5ObsSetAbs, XR, ⟨VR, hsolR⟩,
    existsUnique_minimizer_tikhonov g5Graph g5ObsSetAbs 3 (by norm_num : (0 : ℝ) < 1 / 100)
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) g5SampleTimes _⟩

end NonVacuityWitnesses

end

end Papers.arxiv_2411_05462
