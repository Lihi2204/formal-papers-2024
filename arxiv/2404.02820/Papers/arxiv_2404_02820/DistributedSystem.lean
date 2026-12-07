module

/- Source paper attribution (adapted work):
   Adapted from: Danilo Saccani, Leonardo Massai, Luca Furieri, and Giancarlo Ferrari-Trecate,
   "Optimal distributed control with stability guarantees by training a network of neural
   closed-loop maps", arXiv:2404.02820v2, https://arxiv.org/abs/2404.02820v2.
   Copyright (c) 2024 Danilo Saccani, Leonardo Massai, Luca Furieri, and Giancarlo
   Ferrari-Trecate, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Distributed Nonlinear Systems, Causal Sequence Operators, and Neural SLS

This module formalizes the foundational mathematical objects and preliminary results of
Danilo Saccani, Leonardo Massai, Luca Furieri, and Giancarlo Ferrari-Trecate,
*Optimal distributed control with stability guarantees by training a network of neural closed-loop
maps* (`arXiv:2404.02820v2`), under standard Lean axioms. It develops stacked network Euclidean
spaces and closed-neighborhood projections over an undirected graph, $\ell_2$ sequence norms and
causal / $\mathcal{L}_2$-stable sequence operators, distributed discrete-time nonlinear plant
dynamics and unique closed-loop trajectories, the Optimal Distributed Control (ODC) problem and
Remark 2 feasibility, and the centralized Neural System Level Synthesis (Neur-SLS) characterization
of stabilizing causal state-feedback policies.

## Main declarations

- `Papers.arxiv_2404_02820.stackVec`, `Papers.arxiv_2404_02820.sliceVec`,
  `Papers.arxiv_2404_02820.stackVecEquiv`, `Papers.arxiv_2404_02820.norm_stackVec_sq`,
  `Papers.arxiv_2404_02820.NbrCoord`, `Papers.arxiv_2404_02820.sliceNbr`,
  `Papers.arxiv_2404_02820.nbrSelfVec`, `Papers.arxiv_2404_02820.sliceNbrCLM`,
  `Papers.arxiv_2404_02820.norm_sliceNbr_sq_le`, `Papers.arxiv_2404_02820.sliceNbr_eq_iff`.
- `Papers.arxiv_2404_02820.l2SeqNorm`, `Papers.arxiv_2404_02820.memℓp_two_iff_summable`,
  `Papers.arxiv_2404_02820.l2SeqNorm_sq`,
  `Papers.arxiv_2404_02820.memℓp_two_iff_forall_sliceVec`, `Papers.arxiv_2404_02820.truncSeq`,
  `Papers.arxiv_2404_02820.IsCausalOp`, `Papers.arxiv_2404_02820.IsStrictlyCausalOp`,
  `Papers.arxiv_2404_02820.IsL2StableOp`, `Papers.arxiv_2404_02820.HasL2GainLE`,
  `Papers.arxiv_2404_02820.HasL2GainLE.isL2StableOp`,
  `Papers.arxiv_2404_02820.HasL2GainLE.l2SeqNorm_le`.
- `Papers.arxiv_2404_02820.localPlantOp`, `Papers.arxiv_2404_02820.globalPlantOp`,
  `Papers.arxiv_2404_02820.IsStrictlyCausalPlant`,
  `Papers.arxiv_2404_02820.isStrictlyCausalPlant_globalPlantOp`,
  `Papers.arxiv_2404_02820.eq_globalPlantOp_add_iff_local`,
  `Papers.arxiv_2404_02820.eq_globalPlantOp_add_iff_localPlantOp`,
  `Papers.arxiv_2404_02820.openLoopStateMap`,
  `Papers.arxiv_2404_02820.existsUnique_openLoopTrajectory`,
  `Papers.arxiv_2404_02820.IsOpenLoopL2Plant`,
  `Papers.arxiv_2404_02820.isOpenLoopL2Plant_of_contractive_step`,
  `Papers.arxiv_2404_02820.coupledSatLocalMap`,
  `Papers.arxiv_2404_02820.isOpenLoopL2Plant_coupledSatLocalMap`,
  `Papers.arxiv_2404_02820.IsCausalFeedbackPolicy`,
  `Papers.arxiv_2404_02820.closedLoopStateMap`, `Papers.arxiv_2404_02820.closedLoopControlMap`,
  `Papers.arxiv_2404_02820.existsUnique_closedLoopTrajectory`,
  `Papers.arxiv_2404_02820.isCausalOp_closedLoopStateMap`,
  `Papers.arxiv_2404_02820.isCausalOp_closedLoopControlMap`.
- `Papers.arxiv_2404_02820.expectedFiniteHorizonLoss`,
  `Papers.arxiv_2404_02820.expectedFiniteHorizonLoss_nonneg`,
  `Papers.arxiv_2404_02820.quadTrajectoryStageCost`,
  `Papers.arxiv_2404_02820.quadTrajectoryStageCost_nonneg`,
  `Papers.arxiv_2404_02820.IsDistributedPolicy`, `Papers.arxiv_2404_02820.IsODCFeasible`,
  `Papers.arxiv_2404_02820.isODCFeasible_zero`, `Papers.arxiv_2404_02820.nonempty_odcFeasible`.
- `Papers.arxiv_2404_02820.reconstructedDisturbance`,
  `Papers.arxiv_2404_02820.localReconstructedDisturbance`,
  `Papers.arxiv_2404_02820.sliceVec_reconstructedDisturbance_globalPlantOp`,
  `Papers.arxiv_2404_02820.neurSLSPolicy`,
  `Papers.arxiv_2404_02820.isCausalFeedbackPolicy_neurSLSPolicy`,
  `Papers.arxiv_2404_02820.closedLoopStateMap_neurSLSPolicy`,
  `Papers.arxiv_2404_02820.closedLoopControlMap_neurSLSPolicy`,
  `Papers.arxiv_2404_02820.closedLoop_eq_iff_neurSLSPolicy`,
  `Papers.arxiv_2404_02820.neurSLS_sufficiency`, `Papers.arxiv_2404_02820.neurSLS_necessity`,
  `Papers.arxiv_2404_02820.closedLoop_l2Stable_iff_exists_neurSLS`,
  `Papers.arxiv_2404_02820.isODCFeasible_neurSLSPolicy`.

## Source correspondence

From `Main_v1.tex` (`arXiv:2404.02820v2`):
- **Notation** (lines 141–147): `Papers.arxiv_2404_02820.stackVec`,
  `Papers.arxiv_2404_02820.sliceVec`, `Papers.arxiv_2404_02820.stackVecEquiv`,
  `Papers.arxiv_2404_02820.NbrCoord`, `Papers.arxiv_2404_02820.sliceNbr`,
  `Papers.arxiv_2404_02820.l2SeqNorm`, `Papers.arxiv_2404_02820.truncSeq`,
  `Papers.arxiv_2404_02820.IsCausalOp`, `Papers.arxiv_2404_02820.IsStrictlyCausalOp`,
  `Papers.arxiv_2404_02820.IsL2StableOp`, `Papers.arxiv_2404_02820.HasL2GainLE`.
- **Section II.A** (`\label{eq:nonlinsyslocal}`, `\label{eq:sub-operator}`, `\label{eq:nonlinsys}`,
  `\label{eq:operator}`, `\label{ass1}`, `\label{eq:policy}`):
  `Papers.arxiv_2404_02820.localPlantOp`, `Papers.arxiv_2404_02820.globalPlantOp`,
  `Papers.arxiv_2404_02820.eq_globalPlantOp_add_iff_local`,
  `Papers.arxiv_2404_02820.eq_globalPlantOp_add_iff_localPlantOp`,
  `Papers.arxiv_2404_02820.IsStrictlyCausalPlant`,
  `Papers.arxiv_2404_02820.isStrictlyCausalPlant_globalPlantOp`,
  `Papers.arxiv_2404_02820.openLoopStateMap`,
  `Papers.arxiv_2404_02820.existsUnique_openLoopTrajectory`,
  `Papers.arxiv_2404_02820.IsOpenLoopL2Plant`,
  `Papers.arxiv_2404_02820.IsCausalFeedbackPolicy`,
  `Papers.arxiv_2404_02820.closedLoopStateMap`, `Papers.arxiv_2404_02820.closedLoopControlMap`,
  `Papers.arxiv_2404_02820.existsUnique_closedLoopTrajectory`,
  `Papers.arxiv_2404_02820.isCausalOp_closedLoopStateMap`,
  `Papers.arxiv_2404_02820.isCausalOp_closedLoopControlMap`.
- **Section II.B & Section IV stage cost** (`\label{eq:loss}`, `\label{eq:distributed_constraint}`,
  `\label{eq:NLPproblem}`, `\label{seq:costODC}`, `\label{seq:distrConstr}`,
  `\label{seq:globalStab}`, Remark 2, eq. (32), line 808):
  `Papers.arxiv_2404_02820.expectedFiniteHorizonLoss`,
  `Papers.arxiv_2404_02820.expectedFiniteHorizonLoss_nonneg`,
  `Papers.arxiv_2404_02820.quadTrajectoryStageCost`,
  `Papers.arxiv_2404_02820.quadTrajectoryStageCost_nonneg`,
  `Papers.arxiv_2404_02820.IsDistributedPolicy`, `Papers.arxiv_2404_02820.IsODCFeasible`,
  `Papers.arxiv_2404_02820.isODCFeasible_zero`, `Papers.arxiv_2404_02820.nonempty_odcFeasible`.
- **Section III.A** (`\label{sec:InterconOper}`, `\label{eq:closedloopglobal}`, lines 311–321):
  `Papers.arxiv_2404_02820.reconstructedDisturbance`,
  `Papers.arxiv_2404_02820.localReconstructedDisturbance`,
  `Papers.arxiv_2404_02820.sliceVec_reconstructedDisturbance_globalPlantOp`,
  `Papers.arxiv_2404_02820.neurSLSPolicy`,
  `Papers.arxiv_2404_02820.isCausalFeedbackPolicy_neurSLSPolicy`,
  `Papers.arxiv_2404_02820.closedLoopStateMap_neurSLSPolicy`,
  `Papers.arxiv_2404_02820.closedLoopControlMap_neurSLSPolicy`,
  `Papers.arxiv_2404_02820.closedLoop_eq_iff_neurSLSPolicy`,
  `Papers.arxiv_2404_02820.neurSLS_sufficiency`, `Papers.arxiv_2404_02820.neurSLS_necessity`,
  `Papers.arxiv_2404_02820.closedLoop_l2Stable_iff_exists_neurSLS`,
  `Papers.arxiv_2404_02820.isODCFeasible_neurSLSPolicy`.
-/

public section

namespace Papers.arxiv_2404_02820

open scoped BigOperators ENNReal Matrix

/-! ### 1. Stacked Euclidean Vectors and Graph Neighborhood Projections -/

section StackedVectors

variable {N : ℕ} {d : Fin N → ℕ}

/-- Stacks subsystem Euclidean vectors `v i` across `i : Fin N` into a single network vector
$\mathrm{col}_{i \in \mathcal{V}}(v^{[i]})$ indexed by `Σ i : Fin N, Fin (d i)`. -/
@[expose] def stackVec (v : ∀ i : Fin N, EuclideanSpace ℝ (Fin (d i))) :
    EuclideanSpace ℝ (Σ i : Fin N, Fin (d i)) :=
  WithLp.toLp 2 fun p ↦ v p.1 p.2

/-- Extracts the `i`-th subsystem subvector $x^{[i]} \in \mathbb{R}^{d_i}$ from `x`. -/
@[expose] def sliceVec (x : EuclideanSpace ℝ (Σ i : Fin N, Fin (d i))) (i : Fin N) :
    EuclideanSpace ℝ (Fin (d i)) :=
  WithLp.toLp 2 fun k ↦ x ⟨i, k⟩

theorem stackVec_def (v : ∀ i : Fin N, EuclideanSpace ℝ (Fin (d i))) :
    stackVec v = WithLp.toLp 2 fun p ↦ v p.1 p.2 := rfl

theorem sliceVec_def (x : EuclideanSpace ℝ (Σ i : Fin N, Fin (d i))) (i : Fin N) :
    sliceVec x i = WithLp.toLp 2 fun k ↦ x ⟨i, k⟩ := rfl

@[simp, grind =] theorem stackVec_apply (v : ∀ i : Fin N, EuclideanSpace ℝ (Fin (d i)))
    (p : Σ i : Fin N, Fin (d i)) : stackVec v p = v p.1 p.2 := rfl

@[simp, grind =] theorem sliceVec_apply (x : EuclideanSpace ℝ (Σ i : Fin N, Fin (d i))) (i : Fin N)
    (k : Fin (d i)) : sliceVec x i k = x ⟨i, k⟩ := rfl

@[simp, grind =] theorem sliceVec_stackVec (v : ∀ i : Fin N, EuclideanSpace ℝ (Fin (d i)))
    (i : Fin N) : sliceVec (stackVec v) i = v i := by ext k; rfl

@[simp, grind =] theorem stackVec_sliceVec (x : EuclideanSpace ℝ (Σ i : Fin N, Fin (d i))) :
    stackVec (sliceVec x) = x := by ext ⟨i, k⟩; rfl

/-- Two stacked network vectors are equal iff all subsystem slices coincide. -/
theorem ext_sliceVec {x y : EuclideanSpace ℝ (Σ i : Fin N, Fin (d i))}
    (h : ∀ i : Fin N, sliceVec x i = sliceVec y i) : x = y := by
  rw [← stackVec_sliceVec x, ← stackVec_sliceVec y, funext h]

@[simp, grind =] theorem stackVec_zero :
    stackVec (0 : ∀ i : Fin N, EuclideanSpace ℝ (Fin (d i))) = 0 := by ext p; rfl

@[simp, grind =] theorem stackVec_add (u v : ∀ i : Fin N, EuclideanSpace ℝ (Fin (d i))) :
    stackVec (u + v) = stackVec u + stackVec v := by ext p; rfl

@[simp, grind =] theorem stackVec_sub (u v : ∀ i : Fin N, EuclideanSpace ℝ (Fin (d i))) :
    stackVec (u - v) = stackVec u - stackVec v := by ext p; rfl

@[simp, grind =] theorem stackVec_neg (v : ∀ i : Fin N, EuclideanSpace ℝ (Fin (d i))) :
    stackVec (-v) = -stackVec v := by ext p; rfl

@[simp, grind =] theorem stackVec_smul (c : ℝ) (v : ∀ i : Fin N, EuclideanSpace ℝ (Fin (d i))) :
    stackVec (c • v) = c • stackVec v := by ext p; rfl

@[simp, grind =] theorem sliceVec_zero (i : Fin N) :
    sliceVec (0 : EuclideanSpace ℝ (Σ j : Fin N, Fin (d j))) i = 0 := by ext k; rfl

@[simp, grind =] theorem sliceVec_add (x y : EuclideanSpace ℝ (Σ j : Fin N, Fin (d j)))
    (i : Fin N) : sliceVec (x + y) i = sliceVec x i + sliceVec y i := by ext k; rfl

@[simp, grind =] theorem sliceVec_sub (x y : EuclideanSpace ℝ (Σ j : Fin N, Fin (d j)))
    (i : Fin N) : sliceVec (x - y) i = sliceVec x i - sliceVec y i := by ext k; rfl

@[simp, grind =] theorem sliceVec_neg (x : EuclideanSpace ℝ (Σ j : Fin N, Fin (d j)))
    (i : Fin N) : sliceVec (-x) i = -sliceVec x i := by ext k; rfl

@[simp, grind =] theorem sliceVec_smul (c : ℝ) (x : EuclideanSpace ℝ (Σ j : Fin N, Fin (d j)))
    (i : Fin N) : sliceVec (c • x) i = c • sliceVec x i := by ext k; rfl

/-- Squared Euclidean norm of a stacked network vector equals the sum of squared subsystem norms. -/
theorem norm_stackVec_sq (v : ∀ i : Fin N, EuclideanSpace ℝ (Fin (d i))) :
    ‖stackVec v‖ ^ 2 = ∑ i : Fin N, ‖v i‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, stackVec_apply, Fintype.sum_sigma]

/-- Squared Euclidean norm of a global network vector equals the sum of squared slice norms. -/
theorem norm_sq_eq_sum_norm_sliceVec_sq (x : EuclideanSpace ℝ (Σ i : Fin N, Fin (d i))) :
    ‖x‖ ^ 2 = ∑ i : Fin N, ‖sliceVec x i‖ ^ 2 := by
  simpa using norm_stackVec_sq (sliceVec x)

/-- Each subsystem slice has squared Euclidean norm at most `‖x‖ ^ 2`. -/
theorem norm_sliceVec_sq_le (x : EuclideanSpace ℝ (Σ i : Fin N, Fin (d i))) (i : Fin N) :
    ‖sliceVec x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [norm_sq_eq_sum_norm_sliceVec_sq]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖sliceVec x j‖) (Finset.mem_univ i)

/-- Isometric linear equivalence between `PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (d i)))` and
`EuclideanSpace ℝ (Σ i : Fin N, Fin (d i))`. -/
noncomputable def stackVecEquiv :
    (PiLp 2 fun i : Fin N ↦ EuclideanSpace ℝ (Fin (d i))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Σ i : Fin N, Fin (d i)) where
  toFun v := stackVec v.ofLp
  invFun x := WithLp.toLp 2 (sliceVec x)
  map_add' u v := stackVec_add u.ofLp v.ofLp
  map_smul' c v := stackVec_smul c v.ofLp
  left_inv v := by ext i k; rfl
  right_inv x := stackVec_sliceVec x
  norm_map' v := by
    have hv : ‖stackVec v.ofLp‖ ^ 2 = ‖v‖ ^ 2 := by rw [norm_stackVec_sq, PiLp.norm_sq_eq_of_L2]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hv

@[simp, grind =] theorem stackVecEquiv_apply
    (v : PiLp 2 fun i : Fin N ↦ EuclideanSpace ℝ (Fin (d i))) :
    stackVecEquiv v = stackVec v.ofLp := by rfl

@[simp, grind =] theorem stackVecEquiv_symm_apply
    (x : EuclideanSpace ℝ (Σ i : Fin N, Fin (d i))) (i : Fin N) :
    stackVecEquiv.symm x i = sliceVec x i := by rfl

end StackedVectors

section GraphNeighborhoods

variable {N : ℕ} (G : SimpleGraph (Fin N)) {d : Fin N → ℕ}

/-- Coordinate index type for the closed neighborhood
$\mathcal{N}_i = \{i\} \cup \{j \mid \{i, j\} \in \mathcal{E}\}$ of node `i`. -/
@[expose] def NbrCoord (d : Fin N → ℕ) (i : Fin N) : Type :=
  {p : Σ j : Fin N, Fin (d j) // p.1 = i ∨ G.Adj i p.1}

/-- Decidable equality on closed-neighborhood coordinate indices. -/
instance instDecidableEqNbrCoord (d : Fin N → ℕ) (i : Fin N) :
    DecidableEq (NbrCoord G d i) := Subtype.instDecidableEq

/-- Finite-type structure on closed-neighborhood coordinates without `[DecidableRel G.Adj]`. -/
noncomputable instance instFintypeNbrCoord (d : Fin N → ℕ) (i : Fin N) :
    Fintype (NbrCoord G d i) :=
  let _ := Classical.decPred fun p : Σ j : Fin N, Fin (d j) ↦ p.1 = i ∨ G.Adj i p.1
  Subtype.fintype _

/-- Closed-neighborhood projection
$x^{[\mathcal{N}_i]} = \mathrm{col}_{j \in \mathcal{N}_i}(x^{[j]})$ at node `i`. -/
@[expose] def sliceNbr (x : EuclideanSpace ℝ (Σ j : Fin N, Fin (d j))) (i : Fin N) :
    EuclideanSpace ℝ (NbrCoord G d i) :=
  WithLp.toLp 2 fun q ↦ x q.1

/-- Extracts the self-coordinate subvector $x^{[i]} \in \mathbb{R}^{d_i}$ from a closed-neighborhood
vector $z \in \mathbb{R}^{d_{\mathcal{N}_i}}$. -/
@[expose] def nbrSelfVec {G : SimpleGraph (Fin N)} {i : Fin N}
    (z : EuclideanSpace ℝ (NbrCoord G d i)) : EuclideanSpace ℝ (Fin (d i)) :=
  WithLp.toLp 2 fun k ↦ z ⟨⟨i, k⟩, Or.inl rfl⟩

theorem sliceNbr_def (x : EuclideanSpace ℝ (Σ j : Fin N, Fin (d j))) (i : Fin N) :
    sliceNbr G x i = WithLp.toLp 2 fun q ↦ x q.1 := rfl

theorem nbrSelfVec_def {G : SimpleGraph (Fin N)} {i : Fin N}
    (z : EuclideanSpace ℝ (NbrCoord G d i)) :
    nbrSelfVec z = WithLp.toLp 2 fun k ↦ z ⟨⟨i, k⟩, Or.inl rfl⟩ := rfl

@[simp, grind =] theorem sliceNbr_apply (x : EuclideanSpace ℝ (Σ j : Fin N, Fin (d j)))
    (i : Fin N) (q : NbrCoord G d i) : sliceNbr G x i q = x q.1 := rfl

@[simp, grind =] theorem nbrSelfVec_apply {G : SimpleGraph (Fin N)} {i : Fin N}
    (z : EuclideanSpace ℝ (NbrCoord G d i)) (k : Fin (d i)) :
    nbrSelfVec z k = z ⟨⟨i, k⟩, Or.inl rfl⟩ := rfl

@[simp, grind =] theorem nbrSelfVec_sliceNbr (x : EuclideanSpace ℝ (Σ j : Fin N, Fin (d j)))
    (i : Fin N) : nbrSelfVec (sliceNbr G x i) = sliceVec x i := by ext k; rfl

@[simp, grind =] theorem sliceNbr_zero (i : Fin N) :
    sliceNbr G (0 : EuclideanSpace ℝ (Σ j : Fin N, Fin (d j))) i = 0 := by ext q; rfl

@[simp, grind =] theorem sliceNbr_add (x y : EuclideanSpace ℝ (Σ j : Fin N, Fin (d j)))
    (i : Fin N) : sliceNbr G (x + y) i = sliceNbr G x i + sliceNbr G y i := by ext q; rfl

@[simp, grind =] theorem sliceNbr_sub (x y : EuclideanSpace ℝ (Σ j : Fin N, Fin (d j)))
    (i : Fin N) : sliceNbr G (x - y) i = sliceNbr G x i - sliceNbr G y i := by ext q; rfl

@[simp, grind =] theorem sliceNbr_neg (x : EuclideanSpace ℝ (Σ j : Fin N, Fin (d j)))
    (i : Fin N) : sliceNbr G (-x) i = -sliceNbr G x i := by ext q; rfl

@[simp, grind =] theorem sliceNbr_smul (c : ℝ) (x : EuclideanSpace ℝ (Σ j : Fin N, Fin (d j)))
    (i : Fin N) : sliceNbr G (c • x) i = c • sliceNbr G x i := by ext q; rfl

/-- Squared Euclidean norm of $x^{[\mathcal{N}_i]}$ is at most `‖x‖ ^ 2`. -/
theorem norm_sliceNbr_sq_le (x : EuclideanSpace ℝ (Σ j : Fin N, Fin (d j))) (i : Fin N) :
    ‖sliceNbr G x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, sliceNbr_apply]
  let emb : NbrCoord G d i ↪ Σ j : Fin N, Fin (d j) := ⟨Subtype.val, Subtype.val_injective⟩
  calc
    ∑ q : NbrCoord G d i, ‖x (emb q)‖ ^ 2
      = ∑ p ∈ Finset.univ.map emb, ‖x p‖ ^ 2 :=
        (Finset.sum_map Finset.univ emb fun p ↦ ‖x p‖ ^ 2).symm
    _ ≤ ∑ p : Σ j : Fin N, Fin (d j), ‖x p‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun p ↦ sq_nonneg ‖x p‖

/-- Euclidean norm of $x^{[\mathcal{N}_i]}$ is at most `‖x‖`. -/
theorem norm_sliceNbr_le (x : EuclideanSpace ℝ (Σ j : Fin N, Fin (d j))) (i : Fin N) :
    ‖sliceNbr G x i‖ ≤ ‖x‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sliceNbr_sq_le G x i)

/-- Continuous linear map bundling the closed-neighborhood projection `sliceNbr G · i`. -/
noncomputable def sliceNbrCLM (d : Fin N → ℕ) (i : Fin N) :
    EuclideanSpace ℝ (Σ j : Fin N, Fin (d j)) →L[ℝ] EuclideanSpace ℝ (NbrCoord G d i) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ sliceNbr G x i
      map_add' := fun x y ↦ sliceNbr_add G x y i
      map_smul' := fun c x ↦ sliceNbr_smul G c x i }
    1 (fun x ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using norm_sliceNbr_le G x i)

@[simp, grind =] theorem sliceNbrCLM_apply (d : Fin N → ℕ) (i : Fin N)
    (x : EuclideanSpace ℝ (Σ j : Fin N, Fin (d j))) :
    sliceNbrCLM G d i x = sliceNbr G x i := by rfl

/-- Closed-neighborhood projections at `i` coincide iff the global vectors agree on
`{j | j = i ∨ G.Adj i j}`. -/
theorem sliceNbr_eq_iff {x y : EuclideanSpace ℝ (Σ j : Fin N, Fin (d j))} {i : Fin N} :
    sliceNbr G x i = sliceNbr G y i ↔
      ∀ j : Fin N, j = i ∨ G.Adj i j → sliceVec x j = sliceVec y j := by
  constructor
  · intro h j hj; ext k; exact congr_fun (congr_arg WithLp.ofLp h) ⟨⟨j, k⟩, hj⟩
  · intro h; ext ⟨⟨j, k⟩, hj⟩; exact congr_fun (congr_arg WithLp.ofLp (h j hj)) k

/-- Congruence rule for `sliceNbr` when two vectors agree on `{j | j = i ∨ G.Adj i j}`. -/
theorem sliceNbr_congr {x y : EuclideanSpace ℝ (Σ j : Fin N, Fin (d j))} {i : Fin N}
    (h : ∀ j : Fin N, j = i ∨ G.Adj i j → sliceVec x j = sliceVec y j) :
    sliceNbr G x i = sliceNbr G y i := (sliceNbr_eq_iff G).mpr h

end GraphNeighborhoods

/-! ### 2. Sequence Spaces, Truncations, and Causal / $\mathcal{L}_2$ Operators -/

section SequenceSpaces

variable {ι : Type*} [Fintype ι]

/-- The $\ell_2$ sequence norm $\|\mathbf{v}\|_2 = (\sum_{t=0}^\infty \|v_t\|^2)^{1/2}$. -/
noncomputable def l2SeqNorm (v : ℕ → EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt (∑' t : ℕ, ‖v t‖ ^ 2)

theorem l2SeqNorm_def (v : ℕ → EuclideanSpace ℝ ι) :
    l2SeqNorm v = Real.sqrt (∑' t : ℕ, ‖v t‖ ^ 2) := by rfl

/-- A sequence `v` belongs to $\ell_2$ (`Memℓp v 2`) iff `fun t ↦ ‖v t‖ ^ 2` is summable. -/
theorem memℓp_two_iff_summable {v : ℕ → EuclideanSpace ℝ ι} :
    Memℓp v 2 ↔ Summable fun t : ℕ ↦ ‖v t‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp_rw [ENNReal.toReal_ofNat, Real.rpow_two]

/-- Nonnegativity of `l2SeqNorm v`. -/
theorem l2SeqNorm_nonneg (v : ℕ → EuclideanSpace ℝ ι) : 0 ≤ l2SeqNorm v := Real.sqrt_nonneg _

@[simp, grind =] theorem l2SeqNorm_zero : l2SeqNorm (0 : ℕ → EuclideanSpace ℝ ι) = 0 := by
  simp [l2SeqNorm]

@[simp, grind =] theorem l2SeqNorm_neg (v : ℕ → EuclideanSpace ℝ ι) :
    l2SeqNorm (-v) = l2SeqNorm v := by simp [l2SeqNorm]

/-- For `Memℓp v 2`, $\sum_{t=0}^\infty \|v_t\|^2$ sums to `l2SeqNorm v ^ 2`. -/
theorem hasSum_norm_sq_l2SeqNorm_sq {v : ℕ → EuclideanSpace ℝ ι} (hv : Memℓp v 2) :
    HasSum (fun t : ℕ ↦ ‖v t‖ ^ 2) (l2SeqNorm v ^ 2) := by
  rw [l2SeqNorm, Real.sq_sqrt (tsum_nonneg fun t ↦ sq_nonneg ‖v t‖)]
  exact (memℓp_two_iff_summable.mp hv).hasSum

/-- Squared $\ell_2$ norm identity `l2SeqNorm v ^ 2 = ∑' t, ‖v t‖ ^ 2` under `Memℓp v 2`. -/
theorem l2SeqNorm_sq {v : ℕ → EuclideanSpace ℝ ι} (hv : Memℓp v 2) :
    l2SeqNorm v ^ 2 = ∑' t : ℕ, ‖v t‖ ^ 2 :=
  (hasSum_norm_sq_l2SeqNorm_sq hv).tsum_eq.symm

end SequenceSpaces

section StackedSequences

/-- A stacked sequence `v` belongs to $\ell_2$ iff every subsystem slice sequence lies in $\ell_2$.
-/
theorem memℓp_two_iff_forall_sliceVec {N : ℕ} {d : Fin N → ℕ}
    {v : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (d i))} :
    Memℓp v 2 ↔ ∀ i : Fin N, Memℓp (fun t ↦ sliceVec (v t) i) 2 := by
  simp_rw [memℓp_two_iff_summable, norm_sq_eq_sum_norm_sliceVec_sq]
  refine ⟨fun hv i ↦ Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun t ↦ ?_) hv,
    fun hv ↦ summable_sum fun i _ ↦ hv i⟩
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖sliceVec (v t) j‖) (Finset.mem_univ i)

@[simp] theorem memℓp_two_stackVec_iff {N : ℕ} {d : Fin N → ℕ}
    {v : ∀ i : Fin N, ℕ → EuclideanSpace ℝ (Fin (d i))} :
    Memℓp (fun t ↦ stackVec fun i ↦ v i t) 2 ↔ ∀ i : Fin N, Memℓp (v i) 2 := by
  simpa only [sliceVec_stackVec] using
    (memℓp_two_iff_forall_sliceVec (v := fun t ↦ stackVec fun i ↦ v i t))

/-- Closed-neighborhood projection preserves $\ell_2$ sequence membership. -/
theorem Memℓp.sliceNbr {N : ℕ} (G : SimpleGraph (Fin N)) {d : Fin N → ℕ}
    {v : ℕ → EuclideanSpace ℝ (Σ j : Fin N, Fin (d j))} (hv : Memℓp v 2) (i : Fin N) :
    Memℓp (fun t ↦ Papers.arxiv_2404_02820.sliceNbr G (v t) i) 2 := by
  rw [memℓp_two_iff_summable] at hv ⊢
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun t ↦ norm_sliceNbr_sq_le G (v t) i) hv

/-- Finite-horizon truncation $\mathbf{v}_T = (v_0, \dots, v_T)$ indexed by `Fin (T + 1)`. -/
@[expose] def truncSeq {α : Type*} (v : ℕ → α) (T : ℕ) : Fin (T + 1) → α := fun t ↦ v t.1

theorem truncSeq_def {α : Type*} (v : ℕ → α) (T : ℕ) : truncSeq v T = fun t ↦ v t.1 := rfl

@[simp, grind =] theorem truncSeq_apply {α : Type*} (v : ℕ → α) (T : ℕ) (t : Fin (T + 1)) :
    truncSeq v T t = v t.1 := rfl

/-- Horizon-`T` truncations coincide iff the sequences agree on all `s ≤ T`. -/
theorem truncSeq_eq_iff {α : Type*} {u v : ℕ → α} {T : ℕ} :
    truncSeq u T = truncSeq v T ↔ ∀ s ≤ T, u s = v s :=
  ⟨fun h s hs ↦ congr_fun h ⟨s, Nat.lt_succ_of_le hs⟩,
    fun h ↦ funext fun ⟨s, hs⟩ ↦ h s (Nat.le_of_lt_succ hs)⟩

end StackedSequences

section CausalOperators

variable {α β γ : Type*}

/-- A sequence operator `A : (ℕ → α) → (ℕ → β)` is *causal* if `A x t` depends only on `x s` for
`s ≤ t`. -/
@[expose] def IsCausalOp (A : (ℕ → α) → (ℕ → β)) : Prop :=
  ∀ x y t, (∀ s ≤ t, x s = y s) → A x t = A y t

/-- A sequence operator `A : (ℕ → α) → (ℕ → β)` is *strictly causal* if `A x t` depends only on
`x s` for `s < t`. -/
@[expose] def IsStrictlyCausalOp (A : (ℕ → α) → (ℕ → β)) : Prop :=
  ∀ x y t, (∀ s < t, x s = y s) → A x t = A y t

theorem isCausalOp_def (A : (ℕ → α) → (ℕ → β)) :
    IsCausalOp A ↔ ∀ x y t, (∀ s ≤ t, x s = y s) → A x t = A y t := Iff.rfl

theorem isStrictlyCausalOp_def (A : (ℕ → α) → (ℕ → β)) :
    IsStrictlyCausalOp A ↔ ∀ x y t, (∀ s < t, x s = y s) → A x t = A y t := Iff.rfl

/-- Every strictly causal sequence operator is causal. -/
theorem IsStrictlyCausalOp.isCausalOp {A : (ℕ → α) → (ℕ → β)} (hA : IsStrictlyCausalOp A) :
    IsCausalOp A := fun x y t h ↦ hA x y t fun s hs ↦ h s hs.le

/-- A strictly causal operator takes the same value at `t = 0` on all input sequences. -/
theorem IsStrictlyCausalOp.apply_zero_eq {A : (ℕ → α) → (ℕ → β)} (hA : IsStrictlyCausalOp A)
    (x y : ℕ → α) : A x 0 = A y 0 := hA x y 0 fun _ hs ↦ absurd hs (Nat.not_lt_zero _)

/-- A causal operator agrees at `t` whenever the horizon-`t` truncations coincide. -/
theorem IsCausalOp.congr_truncSeq {A : (ℕ → α) → (ℕ → β)} (hA : IsCausalOp A)
    {x y : ℕ → α} {t : ℕ} (h : truncSeq x t = truncSeq y t) : A x t = A y t :=
  hA x y t (truncSeq_eq_iff.mp h)

/-- Composition of causal operators is causal. -/
theorem IsCausalOp.comp {B : (ℕ → β) → (ℕ → γ)} {A : (ℕ → α) → (ℕ → β)}
    (hB : IsCausalOp B) (hA : IsCausalOp A) : IsCausalOp (B ∘ A) :=
  fun x y t h ↦ hB (A x) (A y) t fun s hs ↦ hA x y s fun r hr ↦ h r (hr.trans hs)

/-- Composing a strictly causal operator on the left with a causal operator is strictly causal. -/
theorem IsStrictlyCausalOp.comp_isCausalOp {B : (ℕ → β) → (ℕ → γ)} {A : (ℕ → α) → (ℕ → β)}
    (hB : IsStrictlyCausalOp B) (hA : IsCausalOp A) : IsStrictlyCausalOp (B ∘ A) :=
  fun x y t h ↦ hB (A x) (A y) t fun s hs ↦ hA x y s fun r hr ↦ h r (Nat.lt_of_le_of_lt hr hs)

/-- Composing a causal operator on the left with a strictly causal operator is strictly causal. -/
theorem IsCausalOp.comp_isStrictlyCausalOp {B : (ℕ → β) → (ℕ → γ)} {A : (ℕ → α) → (ℕ → β)}
    (hB : IsCausalOp B) (hA : IsStrictlyCausalOp A) : IsStrictlyCausalOp (B ∘ A) :=
  fun x y t h ↦ hB (A x) (A y) t fun s hs ↦ hA x y s fun r hr ↦ h r (Nat.lt_of_lt_of_le hr hs)

/-- The identity sequence operator is causal. -/
theorem isCausalOp_id : IsCausalOp (id : (ℕ → α) → (ℕ → α)) := fun _ _ t h ↦ h t le_rfl

/-- The zero sequence operator is strictly causal. -/
theorem isStrictlyCausalOp_zero [Zero β] : IsStrictlyCausalOp (0 : (ℕ → α) → (ℕ → β)) :=
  fun _ _ _ _ ↦ rfl

/-- The zero sequence operator is causal. -/
theorem isCausalOp_zero [Zero β] : IsCausalOp (0 : (ℕ → α) → (ℕ → β)) :=
  isStrictlyCausalOp_zero.isCausalOp

/-- Pointwise sum of causal operators is causal. -/
theorem IsCausalOp.add [Add β] {A B : (ℕ → α) → (ℕ → β)} (hA : IsCausalOp A)
    (hB : IsCausalOp B) : IsCausalOp (A + B) :=
  fun x y t h ↦ congrArg₂ (· + ·) (hA x y t h) (hB x y t h)

/-- Pointwise sum of strictly causal operators is strictly causal. -/
theorem IsStrictlyCausalOp.add [Add β] {A B : (ℕ → α) → (ℕ → β)}
    (hA : IsStrictlyCausalOp A) (hB : IsStrictlyCausalOp B) : IsStrictlyCausalOp (A + B) :=
  fun x y t h ↦ congrArg₂ (· + ·) (hA x y t h) (hB x y t h)

/-- Pointwise negation of a causal operator is causal. -/
theorem IsCausalOp.neg [Neg β] {A : (ℕ → α) → (ℕ → β)} (hA : IsCausalOp A) : IsCausalOp (-A) :=
  fun x y t h ↦ congrArg Neg.neg (hA x y t h)

/-- Pointwise negation of a strictly causal operator is strictly causal. -/
theorem IsStrictlyCausalOp.neg [Neg β] {A : (ℕ → α) → (ℕ → β)} (hA : IsStrictlyCausalOp A) :
    IsStrictlyCausalOp (-A) := fun x y t h ↦ congrArg Neg.neg (hA x y t h)

/-- Pointwise difference of causal operators is causal. -/
theorem IsCausalOp.sub [Sub β] {A B : (ℕ → α) → (ℕ → β)} (hA : IsCausalOp A)
    (hB : IsCausalOp B) : IsCausalOp (A - B) :=
  fun x y t h ↦ congrArg₂ (· - ·) (hA x y t h) (hB x y t h)

/-- Pointwise difference of strictly causal operators is strictly causal. -/
theorem IsStrictlyCausalOp.sub [Sub β] {A B : (ℕ → α) → (ℕ → β)}
    (hA : IsStrictlyCausalOp A) (hB : IsStrictlyCausalOp B) : IsStrictlyCausalOp (A - B) :=
  fun x y t h ↦ congrArg₂ (· - ·) (hA x y t h) (hB x y t h)

end CausalOperators

section L2Stability

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]

/-- An operator `A` between Euclidean sequence spaces is *$\mathcal{L}_2$-stable*
($\mathbf{A} \in \mathcal{L}_2$) if it is causal and maps $\ell_2$ inputs to $\ell_2$ outputs. -/
@[expose] def IsL2StableOp (A : (ℕ → EuclideanSpace ℝ ι₁) → (ℕ → EuclideanSpace ℝ ι₂)) : Prop :=
  IsCausalOp A ∧ ∀ a, Memℓp a 2 → Memℓp (A a) 2

/-- A causal operator `A` has finite $\mathcal{L}_2$-gain at most `γ` if every finite-horizon
output energy is bounded by `γ ^ 2` times the corresponding finite-horizon input energy. -/
@[expose] def HasL2GainLE (A : (ℕ → EuclideanSpace ℝ ι₁) → (ℕ → EuclideanSpace ℝ ι₂))
    (γ : ℝ) : Prop :=
  IsCausalOp A ∧ ∀ a T,
    ∑ t ∈ Finset.range (T + 1), ‖A a t‖ ^ 2 ≤ γ ^ 2 * ∑ t ∈ Finset.range (T + 1), ‖a t‖ ^ 2

theorem isL2StableOp_def (A : (ℕ → EuclideanSpace ℝ ι₁) → (ℕ → EuclideanSpace ℝ ι₂)) :
    IsL2StableOp A ↔ IsCausalOp A ∧ ∀ a, Memℓp a 2 → Memℓp (A a) 2 := Iff.rfl

theorem hasL2GainLE_def (A : (ℕ → EuclideanSpace ℝ ι₁) → (ℕ → EuclideanSpace ℝ ι₂)) (γ : ℝ) :
    HasL2GainLE A γ ↔ IsCausalOp A ∧ ∀ a T,
      ∑ t ∈ Finset.range (T + 1), ‖A a t‖ ^ 2 ≤
        γ ^ 2 * ∑ t ∈ Finset.range (T + 1), ‖a t‖ ^ 2 := Iff.rfl

/-- Causality projection of `IsL2StableOp`. -/
theorem IsL2StableOp.isCausalOp {A : (ℕ → EuclideanSpace ℝ ι₁) → (ℕ → EuclideanSpace ℝ ι₂)}
    (hA : IsL2StableOp A) : IsCausalOp A := hA.1

/-- Output $\ell_2$ membership projection of `IsL2StableOp`. -/
theorem IsL2StableOp.memℓp {A : (ℕ → EuclideanSpace ℝ ι₁) → (ℕ → EuclideanSpace ℝ ι₂)}
    (hA : IsL2StableOp A) {a : ℕ → EuclideanSpace ℝ ι₁} (ha : Memℓp a 2) : Memℓp (A a) 2 :=
  hA.2 a ha

/-- The zero operator is $\mathcal{L}_2$-stable. -/
theorem isL2StableOp_zero :
    IsL2StableOp (0 : (ℕ → EuclideanSpace ℝ ι₁) → (ℕ → EuclideanSpace ℝ ι₂)) :=
  ⟨isCausalOp_zero, fun _ _ ↦ zero_memℓp⟩

/-- The identity operator is $\mathcal{L}_2$-stable. -/
theorem isL2StableOp_id :
    IsL2StableOp (id : (ℕ → EuclideanSpace ℝ ι₁) → (ℕ → EuclideanSpace ℝ ι₁)) :=
  ⟨isCausalOp_id, fun _ ha ↦ ha⟩

/-- Composition of $\mathcal{L}_2$-stable operators is $\mathcal{L}_2$-stable. -/
theorem IsL2StableOp.comp {B : (ℕ → EuclideanSpace ℝ ι₂) → (ℕ → EuclideanSpace ℝ ι₃)}
    {A : (ℕ → EuclideanSpace ℝ ι₁) → (ℕ → EuclideanSpace ℝ ι₂)}
    (hB : IsL2StableOp B) (hA : IsL2StableOp A) : IsL2StableOp (B ∘ A) :=
  ⟨hB.1.comp hA.1, fun a ha ↦ hB.2 (A a) (hA.2 a ha)⟩

private lemma sum_finset_norm_sq_le_of_hasL2GainLE
    {A : (ℕ → EuclideanSpace ℝ ι₁) → (ℕ → EuclideanSpace ℝ ι₂)} {γ : ℝ}
    (hA : HasL2GainLE A γ) {a : ℕ → EuclideanSpace ℝ ι₁} (ha : Memℓp a 2) (s : Finset ℕ) :
    ∑ t ∈ s, ‖A a t‖ ^ 2 ≤ γ ^ 2 * ∑' t : ℕ, ‖a t‖ ^ 2 := by
  have hsa : Summable fun t : ℕ ↦ ‖a t‖ ^ 2 := memℓp_two_iff_summable.mp ha
  let T : ℕ := s.sup id
  have hsT : s ⊆ Finset.range (T + 1) := fun t ht ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) ht))
  calc
    ∑ t ∈ s, ‖A a t‖ ^ 2 ≤ ∑ t ∈ Finset.range (T + 1), ‖A a t‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsT fun t _ _ ↦ sq_nonneg ‖A a t‖
    _ ≤ γ ^ 2 * ∑ t ∈ Finset.range (T + 1), ‖a t‖ ^ 2 := hA.2 a T
    _ ≤ γ ^ 2 * ∑' t : ℕ, ‖a t‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (hsa.sum_le_tsum (Finset.range (T + 1)) fun _ _ ↦ sq_nonneg _)
        (sq_nonneg γ)

/-- Every operator with finite $\mathcal{L}_2$-gain is $\mathcal{L}_2$-stable. -/
theorem HasL2GainLE.isL2StableOp {A : (ℕ → EuclideanSpace ℝ ι₁) → (ℕ → EuclideanSpace ℝ ι₂)}
    {γ : ℝ} (hA : HasL2GainLE A γ) : IsL2StableOp A := by
  refine ⟨hA.1, fun a ha ↦ memℓp_gen' (C := γ ^ 2 * ∑' t : ℕ, ‖a t‖ ^ 2) fun s ↦ ?_⟩
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    sum_finset_norm_sq_le_of_hasL2GainLE hA ha s

/-- Infinite-horizon squared $\ell_2$-norm bound for an operator with $\mathcal{L}_2$-gain `≤ γ`. -/
theorem HasL2GainLE.tsum_norm_sq_le {A : (ℕ → EuclideanSpace ℝ ι₁) → (ℕ → EuclideanSpace ℝ ι₂)}
    {γ : ℝ} (hA : HasL2GainLE A γ) {a : ℕ → EuclideanSpace ℝ ι₁} (ha : Memℓp a 2) :
    ∑' t : ℕ, ‖A a t‖ ^ 2 ≤ γ ^ 2 * ∑' t : ℕ, ‖a t‖ ^ 2 :=
  (memℓp_two_iff_summable.mp (hA.isL2StableOp.memℓp ha)).tsum_le_of_sum_le
    fun s ↦ sum_finset_norm_sq_le_of_hasL2GainLE hA ha s

/-- Global $\ell_2$ sequence norm bound `l2SeqNorm (A a) ≤ γ * l2SeqNorm a` when `0 ≤ γ` and
`Memℓp a 2`. -/
theorem HasL2GainLE.l2SeqNorm_le {A : (ℕ → EuclideanSpace ℝ ι₁) → (ℕ → EuclideanSpace ℝ ι₂)}
    {γ : ℝ} (hA : HasL2GainLE A γ) (hγ : 0 ≤ γ) {a : ℕ → EuclideanSpace ℝ ι₁}
    (ha : Memℓp a 2) : l2SeqNorm (A a) ≤ γ * l2SeqNorm a := by
  rw [l2SeqNorm, l2SeqNorm]
  calc
    Real.sqrt (∑' t : ℕ, ‖A a t‖ ^ 2)
      ≤ Real.sqrt (γ ^ 2 * ∑' t : ℕ, ‖a t‖ ^ 2) := Real.sqrt_le_sqrt (hA.tsum_norm_sq_le ha)
    _ = Real.sqrt (γ ^ 2) * Real.sqrt (∑' t : ℕ, ‖a t‖ ^ 2) := Real.sqrt_mul (sq_nonneg γ) _
    _ = γ * Real.sqrt (∑' t : ℕ, ‖a t‖ ^ 2) := by rw [Real.sqrt_sq hγ]

end L2Stability

/-! ### 3. Distributed Nonlinear Systems and Closed-Loop Trajectories -/

section DistributedPlant

variable {N : ℕ} {G : SimpleGraph (Fin N)} {nDim mDim : Fin N → ℕ}
  (f : ∀ i : Fin N, EuclideanSpace ℝ (NbrCoord G nDim i) →
    EuclideanSpace ℝ (Fin (mDim i)) → EuclideanSpace ℝ (Fin (nDim i)))

/-- Local subsystem strictly causal operator $\mathbf{F}^{[i]} : l^{n_{\mathcal{N}_i}} \times
l^{m_i} \to l^{n_i}$, equal to `0` at `t = 0` and $f^{[i]}(x_t^{[\mathcal{N}_i]}, u_t^{[i]})$ at
`t + 1`. -/
@[expose] def localPlantOp (i : Fin N) (xNbr : ℕ → EuclideanSpace ℝ (NbrCoord G nDim i))
    (uLoc : ℕ → EuclideanSpace ℝ (Fin (mDim i))) : ℕ → EuclideanSpace ℝ (Fin (nDim i))
  | 0 => 0
  | t + 1 => f i (xNbr t) (uLoc t)

/-- Global network strictly causal plant operator $\mathbf{F}(\mathbf{x}, \mathbf{u})$ stacking the
local subsystem transitions $f^{[i]}(x_{t-1}^{[\mathcal{N}_i]}, u_{t-1}^{[i]})$ for $t \ge 1$. -/
@[expose] def globalPlantOp (x : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i)))
    (u : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i))) :
    ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))
  | 0 => 0
  | t + 1 => stackVec fun i ↦ f i (sliceNbr G (x t) i) (sliceVec (u t) i)

@[simp, grind =] theorem localPlantOp_zero (i : Fin N)
    (xNbr : ℕ → EuclideanSpace ℝ (NbrCoord G nDim i))
    (uLoc : ℕ → EuclideanSpace ℝ (Fin (mDim i))) : localPlantOp f i xNbr uLoc 0 = 0 := rfl

@[simp, grind =] theorem localPlantOp_succ (i : Fin N)
    (xNbr : ℕ → EuclideanSpace ℝ (NbrCoord G nDim i))
    (uLoc : ℕ → EuclideanSpace ℝ (Fin (mDim i))) (t : ℕ) :
    localPlantOp f i xNbr uLoc (t + 1) = f i (xNbr t) (uLoc t) := rfl

@[simp, grind =] theorem globalPlantOp_zero (x : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i)))
    (u : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i))) : globalPlantOp f x u 0 = 0 := rfl

@[simp, grind =] theorem globalPlantOp_succ (x : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i)))
    (u : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i))) (t : ℕ) :
    globalPlantOp f x u (t + 1) =
      stackVec fun i ↦ f i (sliceNbr G (x t) i) (sliceVec (u t) i) := rfl

@[simp, grind =] theorem sliceVec_globalPlantOp
    (x : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i)))
    (u : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i))) (t : ℕ) (i : Fin N) :
    sliceVec (globalPlantOp f x u t) i =
      localPlantOp f i (fun s ↦ sliceNbr G (x s) i) (fun s ↦ sliceVec (u s) i) t := by
  cases t <;> simp

/-- Equivalence between the global operator equation $\mathbf{x} = \mathbf{F}(\mathbf{x},
\mathbf{u}) + \mathbf{w}$ and the subsystem operator equations
$\mathbf{x}^{[i]} = \mathbf{F}^{[i]}(\mathbf{x}^{[\mathcal{N}_i]}, \mathbf{u}^{[i]}) +
\mathbf{w}^{[i]}$. -/
theorem eq_globalPlantOp_add_iff_localPlantOp
    (x w : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i)))
    (u : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i))) :
    x = globalPlantOp f x u + w ↔
      ∀ i : Fin N, (fun t ↦ sliceVec (x t) i) =
        localPlantOp f i (fun t ↦ sliceNbr G (x t) i) (fun t ↦ sliceVec (u t) i) +
          fun t ↦ sliceVec (w t) i := by
  constructor
  · intro h i; ext t k
    simpa [Pi.add_apply, sliceVec_add, sliceVec_globalPlantOp] using
      congr_fun (congr_arg WithLp.ofLp (congr_arg (fun z ↦ sliceVec z i) (congr_fun h t))) k
  · intro h; funext t; refine ext_sliceVec fun i ↦ ?_
    simpa [Pi.add_apply, sliceVec_add, sliceVec_globalPlantOp] using congr_fun (h i) t

/-- Equivalence between the global operator equation $\mathbf{x} = \mathbf{F}(\mathbf{x},
\mathbf{u}) + \mathbf{w}$ and the subsystem recurrences $x_0^{[i]} = w_0^{[i]}$ and
$x_{t+1}^{[i]} = f^{[i]}(x_t^{[\mathcal{N}_i]}, u_t^{[i]}) + w_{t+1}^{[i]}$. -/
theorem eq_globalPlantOp_add_iff_local
    (x w : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i)))
    (u : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i))) :
    x = globalPlantOp f x u + w ↔
      ∀ i : Fin N, sliceVec (x 0) i = sliceVec (w 0) i ∧
        ∀ t : ℕ, sliceVec (x (t + 1)) i =
          f i (sliceNbr G (x t) i) (sliceVec (u t) i) + sliceVec (w (t + 1)) i := by
  rw [eq_globalPlantOp_add_iff_localPlantOp]
  refine forall_congr' fun i ↦ ⟨fun hi ↦ ⟨by simpa using congr_fun hi 0,
    fun t ↦ by simpa using congr_fun hi (t + 1)⟩, ?_⟩
  rintro ⟨h0, hsucc⟩; funext t
  cases t with
  | zero => simpa using h0
  | succ t => simpa using hsucc t

end DistributedPlant

section CausalityPredicates

/-- A binary plant operator `F` is *strictly causal* if `F x u t` depends only on `(x s, u s)` for
`s < t`. -/
@[expose] def IsStrictlyCausalPlant {α β : Type*} (F : (ℕ → α) → (ℕ → β) → (ℕ → α)) : Prop :=
  ∀ x₁ x₂ u₁ u₂ t, (∀ s < t, x₁ s = x₂ s ∧ u₁ s = u₂ s) → F x₁ u₁ t = F x₂ u₂ t

theorem isStrictlyCausalPlant_def {α β : Type*} (F : (ℕ → α) → (ℕ → β) → (ℕ → α)) :
    IsStrictlyCausalPlant F ↔
      ∀ x₁ x₂ u₁ u₂ t, (∀ s < t, x₁ s = x₂ s ∧ u₁ s = u₂ s) → F x₁ u₁ t = F x₂ u₂ t := Iff.rfl

/-- Every distributed global plant operator `globalPlantOp f` is strictly causal. -/
theorem isStrictlyCausalPlant_globalPlantOp {N : ℕ} {G : SimpleGraph (Fin N)}
    {nDim mDim : Fin N → ℕ}
    (f : ∀ i : Fin N, EuclideanSpace ℝ (NbrCoord G nDim i) →
      EuclideanSpace ℝ (Fin (mDim i)) → EuclideanSpace ℝ (Fin (nDim i))) :
    IsStrictlyCausalPlant (globalPlantOp f) := by
  intro x₁ x₂ u₁ u₂ t h
  cases t with
  | zero => rfl
  | succ t => obtain ⟨hx, hu⟩ := h t (Nat.lt_succ_self t); simp [hx, hu]

/-- A state-feedback policy `K` is *causal* ($u_t = K_t(\mathbf{x}_t, \mathbf{u}_{t-1})$) if
`K x u t` depends only on `x s` for `s ≤ t` and `u s` for `s < t`. -/
@[expose] def IsCausalFeedbackPolicy {α β : Type*} (K : (ℕ → α) → (ℕ → β) → (ℕ → β)) : Prop :=
  ∀ x₁ x₂ u₁ u₂ t, (∀ s ≤ t, x₁ s = x₂ s) → (∀ s < t, u₁ s = u₂ s) → K x₁ u₁ t = K x₂ u₂ t

theorem isCausalFeedbackPolicy_def {α β : Type*} (K : (ℕ → α) → (ℕ → β) → (ℕ → β)) :
    IsCausalFeedbackPolicy K ↔
      ∀ x₁ x₂ u₁ u₂ t, (∀ s ≤ t, x₁ s = x₂ s) → (∀ s < t, u₁ s = u₂ s) →
        K x₁ u₁ t = K x₂ u₂ t := Iff.rfl

/-- The zero feedback policy is causal. -/
theorem isCausalFeedbackPolicy_zero {α β : Type*} [Zero β] :
    IsCausalFeedbackPolicy (0 : (ℕ → α) → (ℕ → β) → (ℕ → β)) := fun _ _ _ _ _ _ _ ↦ rfl

end CausalityPredicates

section Trajectories

variable {ι_x ι_u : Type*}

section TrajectoryDefs

variable (F : (ℕ → EuclideanSpace ℝ ι_x) → (ℕ → EuclideanSpace ℝ ι_u) →
    (ℕ → EuclideanSpace ℝ ι_x))
  (K : (ℕ → EuclideanSpace ℝ ι_x) → (ℕ → EuclideanSpace ℝ ι_u) → (ℕ → EuclideanSpace ℝ ι_u))

private def openLoopStep (w : ℕ → EuclideanSpace ℝ ι_x) (u : ℕ → EuclideanSpace ℝ ι_u)
    (t : ℕ) (prev : ∀ s, s < t → EuclideanSpace ℝ ι_x) : EuclideanSpace ℝ ι_x :=
  F (fun s ↦ if hs : s < t then prev s hs else 0) u t + w t

/-- Open-loop state trajectory $(\mathbf{w}, \mathbf{u}) \mapsto \mathbf{x}$ defined recursively on
`t : ℕ` by evaluating `F` on the zero-padded strict-past state prefix and adding `w t`. -/
def openLoopStateMap (w : ℕ → EuclideanSpace ℝ ι_x) (u : ℕ → EuclideanSpace ℝ ι_u) :
    ℕ → EuclideanSpace ℝ ι_x :=
  WellFounded.fix Nat.lt_wfRel.wf (openLoopStep F w u)

private def closedLoopStep (w : ℕ → EuclideanSpace ℝ ι_x)
    (t : ℕ) (prev : ∀ s, s < t → EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_u) :
    EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_u :=
  let xPrev : ℕ → EuclideanSpace ℝ ι_x := fun s ↦ if hs : s < t then (prev s hs).1 else 0
  let uPrev : ℕ → EuclideanSpace ℝ ι_u := fun s ↦ if hs : s < t then (prev s hs).2 else 0
  let xt : EuclideanSpace ℝ ι_x := F xPrev uPrev t + w t
  let xCur : ℕ → EuclideanSpace ℝ ι_x :=
    fun s ↦ if s < t then xPrev s else if s = t then xt else 0
  (xt, K xCur uPrev t)

private def closedLoopPair (w : ℕ → EuclideanSpace ℝ ι_x) :
    ℕ → EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_u :=
  WellFounded.fix Nat.lt_wfRel.wf (closedLoopStep F K w)

/-- Closed-loop disturbance-to-state map $\mathbf{\Phi^x}[\mathbf{F}, \mathbf{K}](\mathbf{w})$. -/
def closedLoopStateMap (w : ℕ → EuclideanSpace ℝ ι_x) : ℕ → EuclideanSpace ℝ ι_x :=
  fun t ↦ (closedLoopPair F K w t).1

/-- Closed-loop disturbance-to-control map $\mathbf{\Phi^u}[\mathbf{F}, \mathbf{K}](\mathbf{w})$. -/
def closedLoopControlMap (w : ℕ → EuclideanSpace ℝ ι_x) : ℕ → EuclideanSpace ℝ ι_u :=
  fun t ↦ (closedLoopPair F K w t).2

private lemma closedLoopPair_congr {w₁ w₂ : ℕ → EuclideanSpace ℝ ι_x} {t : ℕ}
    (hw : ∀ s ≤ t, w₁ s = w₂ s) : closedLoopPair F K w₁ t = closedLoopPair F K w₂ t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    unfold closedLoopPair; rw [WellFounded.fix_eq, WellFounded.fix_eq]
    dsimp only [closedLoopStep]
    have hx (s : ℕ) (hs : s < t) :
        (WellFounded.fix Nat.lt_wfRel.wf (closedLoopStep F K w₁) s).1 =
          (WellFounded.fix Nat.lt_wfRel.wf (closedLoopStep F K w₂) s).1 :=
      congrArg Prod.fst (ih s hs fun r hr ↦ hw r (hr.trans hs.le))
    have hu (s : ℕ) (hs : s < t) :
        (WellFounded.fix Nat.lt_wfRel.wf (closedLoopStep F K w₁) s).2 =
          (WellFounded.fix Nat.lt_wfRel.wf (closedLoopStep F K w₂) s).2 :=
      congrArg Prod.snd (ih s hs fun r hr ↦ hw r (hr.trans hs.le))
    simp +contextual only [hx, hu, hw t le_rfl]

/-- The closed-loop disturbance-to-state operator $\mathbf{\Phi^x}[\mathbf{F}, \mathbf{K}]$ is
causal. -/
theorem isCausalOp_closedLoopStateMap : IsCausalOp (closedLoopStateMap F K) :=
  fun _ _ _ hw ↦ congrArg Prod.fst (closedLoopPair_congr F K hw)

/-- The closed-loop disturbance-to-control operator $\mathbf{\Phi^u}[\mathbf{F}, \mathbf{K}]$ is
causal. -/
theorem isCausalOp_closedLoopControlMap : IsCausalOp (closedLoopControlMap F K) :=
  fun _ _ _ hw ↦ congrArg Prod.snd (closedLoopPair_congr F K hw)

@[simp, grind =] theorem closedLoopControlMap_zero (w : ℕ → EuclideanSpace ℝ ι_x) :
    closedLoopControlMap F 0 w = 0 := by
  funext t; simp only [closedLoopControlMap]; unfold closedLoopPair; rw [WellFounded.fix_eq]; rfl

end TrajectoryDefs

section TrajectoryTheorems

variable {F : (ℕ → EuclideanSpace ℝ ι_x) → (ℕ → EuclideanSpace ℝ ι_u) →
    (ℕ → EuclideanSpace ℝ ι_x)}
  {K : (ℕ → EuclideanSpace ℝ ι_x) → (ℕ → EuclideanSpace ℝ ι_u) → (ℕ → EuclideanSpace ℝ ι_u)}

/-- Under strict causality of `F`, `openLoopStateMap F w u` solves `x = F x u + w`. -/
theorem openLoopStateMap_eq (hF : IsStrictlyCausalPlant F)
    (w : ℕ → EuclideanSpace ℝ ι_x) (u : ℕ → EuclideanSpace ℝ ι_u) :
    openLoopStateMap F w u = F (openLoopStateMap F w u) u + w := by
  funext t; unfold openLoopStateMap; rw [WellFounded.fix_eq, openLoopStep, Pi.add_apply]
  congr 1; exact hF _ _ u u t fun s hs ↦ ⟨by simp [hs], rfl⟩

/-- Any sequence `x` solving `x = F x u + w` for strictly causal `F` equals
`openLoopStateMap F w u`. -/
theorem eq_openLoopStateMap_of_eq (hF : IsStrictlyCausalPlant F)
    {x w : ℕ → EuclideanSpace ℝ ι_x} {u : ℕ → EuclideanSpace ℝ ι_u} (hx : x = F x u + w) :
    x = openLoopStateMap F w u := by
  funext t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rw [congr_fun hx t, congr_fun (openLoopStateMap_eq hF w u) t]
    simp only [Pi.add_apply]; congr 1
    exact hF x (openLoopStateMap F w u) u u t fun s hs ↦ ⟨ih s hs, rfl⟩

/-- Unique existence of the open-loop state trajectory solving `x = F x u + w`. -/
theorem existsUnique_openLoopTrajectory (hF : IsStrictlyCausalPlant F)
    (w : ℕ → EuclideanSpace ℝ ι_x) (u : ℕ → EuclideanSpace ℝ ι_u) :
    ∃! x : ℕ → EuclideanSpace ℝ ι_x, x = F x u + w :=
  ⟨openLoopStateMap F w u, openLoopStateMap_eq hF w u, fun _ hx ↦ eq_openLoopStateMap_of_eq hF hx⟩

/-- Causality of `openLoopStateMap F` in `(w, u)`. -/
theorem openLoopStateMap_congr (hF : IsStrictlyCausalPlant F)
    {w₁ w₂ : ℕ → EuclideanSpace ℝ ι_x} {u₁ u₂ : ℕ → EuclideanSpace ℝ ι_u} {t : ℕ}
    (hw : ∀ s ≤ t, w₁ s = w₂ s) (hu : ∀ s < t, u₁ s = u₂ s) :
    openLoopStateMap F w₁ u₁ t = openLoopStateMap F w₂ u₂ t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rw [congr_fun (openLoopStateMap_eq hF w₁ u₁) t, congr_fun (openLoopStateMap_eq hF w₂ u₂) t]
    simp only [Pi.add_apply, hw t le_rfl]; congr 1
    exact hF _ _ u₁ u₂ t fun s hs ↦
      ⟨ih s hs (fun r hr ↦ hw r (hr.trans hs.le)) (fun r hr ↦ hu r (hr.trans hs)), hu s hs⟩

/-- Under strict causality of `F`, `closedLoopStateMap F K w` satisfies `x = F x u + w`. -/
theorem closedLoopStateMap_eq (hF : IsStrictlyCausalPlant F)
    (K : (ℕ → EuclideanSpace ℝ ι_x) → (ℕ → EuclideanSpace ℝ ι_u) → (ℕ → EuclideanSpace ℝ ι_u))
    (w : ℕ → EuclideanSpace ℝ ι_x) :
    closedLoopStateMap F K w =
      F (closedLoopStateMap F K w) (closedLoopControlMap F K w) + w := by
  funext t; simp only [closedLoopStateMap, Pi.add_apply]
  unfold closedLoopPair; rw [WellFounded.fix_eq]; dsimp only [closedLoopStep]
  congr 1
  exact hF _ _ _ _ t fun s hs ↦
    ⟨by simp [hs, closedLoopStateMap, closedLoopPair],
      by simp [hs, closedLoopControlMap, closedLoopPair]⟩

/-- Under feedback causality of `K`, `closedLoopControlMap F K w` satisfies `u = K x u`. -/
theorem closedLoopControlMap_eq
    (F : (ℕ → EuclideanSpace ℝ ι_x) → (ℕ → EuclideanSpace ℝ ι_u) → (ℕ → EuclideanSpace ℝ ι_x))
    (hK : IsCausalFeedbackPolicy K) (w : ℕ → EuclideanSpace ℝ ι_x) :
    closedLoopControlMap F K w =
      K (closedLoopStateMap F K w) (closedLoopControlMap F K w) := by
  funext t
  have hxt : F (fun s ↦ if hs : s < t then (closedLoopPair F K w s).1 else 0)
      (fun s ↦ if hs : s < t then (closedLoopPair F K w s).2 else 0) t + w t =
      closedLoopStateMap F K w t := by
    simp only [closedLoopStateMap]
    conv_rhs => unfold closedLoopPair; rw [WellFounded.fix_eq]
    rfl
  simp only [closedLoopControlMap]; conv_lhs => unfold closedLoopPair; rw [WellFounded.fix_eq]
  dsimp only [closedLoopStep]
  refine hK _ (closedLoopStateMap F K w) _ (closedLoopControlMap F K w) t (fun s hs ↦ ?_)
    (fun s hs ↦ by simp [hs, closedLoopControlMap, closedLoopPair])
  rcases lt_or_eq_of_le hs with hlt | rfl
  · simp [hlt, closedLoopStateMap, closedLoopPair]
  · simpa [closedLoopPair] using hxt

/-- Uniqueness of closed-loop trajectories solving `x = F x u + w` and `u = K x u`. -/
theorem eq_closedLoopMaps_of_eq (hF : IsStrictlyCausalPlant F) (hK : IsCausalFeedbackPolicy K)
    {x w : ℕ → EuclideanSpace ℝ ι_x} {u : ℕ → EuclideanSpace ℝ ι_u}
    (hx : x = F x u + w) (hu : u = K x u) :
    x = closedLoopStateMap F K w ∧ u = closedLoopControlMap F K w := by
  have htu : ∀ t, x t = closedLoopStateMap F K w t ∧ u t = closedLoopControlMap F K w t := by
    intro t; induction t using Nat.strong_induction_on with
    | ind t ih =>
      have hxt : x t = closedLoopStateMap F K w t := by
        rw [congr_fun hx t, congr_fun (closedLoopStateMap_eq hF K w) t]
        simp only [Pi.add_apply]; congr 1
        exact hF x (closedLoopStateMap F K w) u (closedLoopControlMap F K w) t fun s hs ↦ ih s hs
      refine ⟨hxt, ?_⟩
      rw [congr_fun hu t, congr_fun (closedLoopControlMap_eq F hK w) t]
      refine hK x (closedLoopStateMap F K w) u (closedLoopControlMap F K w) t
        (fun s hs ↦ ?_) (fun s hs ↦ (ih s hs).2)
      rcases lt_or_eq_of_le hs with hlt | rfl
      · exact (ih s hlt).1
      · exact hxt
  exact ⟨funext fun t ↦ (htu t).1, funext fun t ↦ (htu t).2⟩

/-- Well-definedness of $\mathbf{\Phi^x}[\mathbf{F}, \mathbf{K}]$ and
$\mathbf{\Phi^u}[\mathbf{F}, \mathbf{K}]$: `(closedLoopStateMap F K w, closedLoopControlMap F K w)`
is the unique trajectory pair solving `x = F x u + w` and `u = K x u`. -/
theorem existsUnique_closedLoopTrajectory (hF : IsStrictlyCausalPlant F)
    (hK : IsCausalFeedbackPolicy K) (w : ℕ → EuclideanSpace ℝ ι_x) :
    ∃! xu : (ℕ → EuclideanSpace ℝ ι_x) × (ℕ → EuclideanSpace ℝ ι_u),
      xu.1 = F xu.1 xu.2 + w ∧ xu.2 = K xu.1 xu.2 := by
  refine ⟨(closedLoopStateMap F K w, closedLoopControlMap F K w),
    ⟨closedLoopStateMap_eq hF K w, closedLoopControlMap_eq F hK w⟩, ?_⟩
  rintro ⟨x, u⟩ ⟨hx, hu⟩
  obtain ⟨rfl, rfl⟩ := eq_closedLoopMaps_of_eq hF hK hx hu
  rfl

/-- Under strict causality of `F`, `closedLoopStateMap F K w` equals `openLoopStateMap` driven by
`closedLoopControlMap F K w`. -/
theorem closedLoopStateMap_eq_openLoopStateMap (hF : IsStrictlyCausalPlant F)
    (K : (ℕ → EuclideanSpace ℝ ι_x) → (ℕ → EuclideanSpace ℝ ι_u) → (ℕ → EuclideanSpace ℝ ι_u))
    (w : ℕ → EuclideanSpace ℝ ι_x) :
    closedLoopStateMap F K w = openLoopStateMap F w (closedLoopControlMap F K w) :=
  eq_openLoopStateMap_of_eq hF (closedLoopStateMap_eq hF K w)

/-- Under strict causality of `F`, `closedLoopStateMap F 0 w = openLoopStateMap F w 0`. -/
theorem closedLoopStateMap_zero (hF : IsStrictlyCausalPlant F) (w : ℕ → EuclideanSpace ℝ ι_x) :
    closedLoopStateMap F (0 : (ℕ → EuclideanSpace ℝ ι_x) → (ℕ → EuclideanSpace ℝ ι_u) →
      (ℕ → EuclideanSpace ℝ ι_u)) w = openLoopStateMap F w 0 := by
  rw [closedLoopStateMap_eq_openLoopStateMap hF, closedLoopControlMap_zero]

end TrajectoryTheorems

end Trajectories

section OpenLoopAssumption

variable {ι_x ι_u : Type*} [Fintype ι_x] [Fintype ι_u]

/-- Open-loop $\mathcal{L}_2$ plant assumption: `F` is strictly causal and
`(w, u) ↦ openLoopStateMap F w u` maps $\ell_2 \times \ell_2$ into $\ell_2$. -/
@[expose] def IsOpenLoopL2Plant
    (F : (ℕ → EuclideanSpace ℝ ι_x) → (ℕ → EuclideanSpace ℝ ι_u) →
      (ℕ → EuclideanSpace ℝ ι_x)) : Prop :=
  IsStrictlyCausalPlant F ∧ ∀ w u, Memℓp w 2 → Memℓp u 2 → Memℓp (openLoopStateMap F w u) 2

theorem isOpenLoopL2Plant_def
    (F : (ℕ → EuclideanSpace ℝ ι_x) → (ℕ → EuclideanSpace ℝ ι_u) →
      (ℕ → EuclideanSpace ℝ ι_x)) :
    IsOpenLoopL2Plant F ↔ IsStrictlyCausalPlant F ∧
      ∀ w u, Memℓp w 2 → Memℓp u 2 → Memℓp (openLoopStateMap F w u) 2 := Iff.rfl

/-- Strict causality projection of `IsOpenLoopL2Plant`. -/
theorem IsOpenLoopL2Plant.isStrictlyCausalPlant
    {F : (ℕ → EuclideanSpace ℝ ι_x) → (ℕ → EuclideanSpace ℝ ι_u) →
      (ℕ → EuclideanSpace ℝ ι_x)} (hF : IsOpenLoopL2Plant F) : IsStrictlyCausalPlant F := hF.1

/-- Sufficient condition for `IsOpenLoopL2Plant F`: any strictly causal nonlinear plant `F`
vanishing at `t = 0` with one-step contraction factor `c ∈ [0, 1)` and input gain `L` maps
$\ell_2 \times \ell_2$ disturbances and controls to $\ell_2$ state trajectories. -/
theorem isOpenLoopL2Plant_of_contractive_step
    {F : (ℕ → EuclideanSpace ℝ ι_x) → (ℕ → EuclideanSpace ℝ ι_u) →
      (ℕ → EuclideanSpace ℝ ι_x)}
    {c L : ℝ} (hF : IsStrictlyCausalPlant F) (h0 : ∀ x u, F x u 0 = 0)
    (hc₀ : 0 ≤ c) (hc₁ : c < 1)
    (hStep : ∀ x u t, ‖F x u (t + 1)‖ ≤ c * ‖x t‖ + L * ‖u t‖) :
    IsOpenLoopL2Plant F := by
  refine ⟨hF, fun w u hw hu ↦ ?_⟩
  have hsw : Summable fun t : ℕ ↦ ‖w t‖ ^ 2 := memℓp_two_iff_summable.mp hw
  have hsu : Summable fun t : ℕ ↦ ‖u t‖ ^ 2 := memℓp_two_iff_summable.mp hu
  set x := openLoopStateMap F w u
  have hxEq : x = F x u + w := openLoopStateMap_eq hF w u
  have hx0 : ‖x 0‖ ^ 2 = ‖w 0‖ ^ 2 := by
    have h := congr_fun hxEq 0
    simp only [Pi.add_apply, h0 x u, zero_add] at h
    rw [h]
  have hpt (t : ℕ) : (1 - c) * ‖x (t + 1)‖ ^ 2 ≤
      c * (1 - c) * ‖x t‖ ^ 2 + 2 * L ^ 2 * ‖u t‖ ^ 2 + 2 * ‖w (t + 1)‖ ^ 2 := by
    have hxt : x (t + 1) = F x u (t + 1) + w (t + 1) := congr_fun hxEq (t + 1)
    have hle : ‖x (t + 1)‖ ≤ c * ‖x t‖ + (L * ‖u t‖ + ‖w (t + 1)‖) := by
      calc
        ‖x (t + 1)‖ = ‖F x u (t + 1) + w (t + 1)‖ := by rw [hxt]
        _ ≤ ‖F x u (t + 1)‖ + ‖w (t + 1)‖ := norm_add_le _ _
        _ ≤ c * ‖x t‖ + (L * ‖u t‖ + ‖w (t + 1)‖) := by linarith [hStep x u t]
    have hsq : ‖x (t + 1)‖ ^ 2 ≤ (c * ‖x t‖ + (L * ‖u t‖ + ‖w (t + 1)‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hmul : (1 - c) * ‖x (t + 1)‖ ^ 2 ≤
        (1 - c) * (c * ‖x t‖ + (L * ‖u t‖ + ‖w (t + 1)‖)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hc₁.le)
    nlinarith [mul_nonneg hc₀ (sq_nonneg ((1 - c) * ‖x t‖ - (L * ‖u t‖ + ‖w (t + 1)‖))),
      sq_nonneg (L * ‖u t‖ - ‖w (t + 1)‖)]
  let C : ℝ := ((3 - c) * (∑' t : ℕ, ‖w t‖ ^ 2) + 2 * L ^ 2 * (∑' t : ℕ, ‖u t‖ ^ 2)) /
    (1 - c) ^ 2
  have hRange (T : ℕ) : ∑ t ∈ Finset.range (T + 1), ‖x t‖ ^ 2 ≤ C := by
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hpt t
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hxr1 := Finset.sum_range_succ' (fun t ↦ ‖x t‖ ^ 2) T
    have hxr2 := Finset.sum_range_succ (fun t ↦ ‖x t‖ ^ 2) T
    have hwr : ∑ t ∈ Finset.range T, ‖w (t + 1)‖ ^ 2 + ‖w 0‖ ^ 2 ≤ ∑' t : ℕ, ‖w t‖ ^ 2 := by
      rw [← Finset.sum_range_succ' (fun t ↦ ‖w t‖ ^ 2) T]
      exact hsw.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    have hur : ∑ t ∈ Finset.range T, ‖u t‖ ^ 2 ≤ ∑' t : ℕ, ‖u t‖ ^ 2 :=
      hsu.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    have htw : 0 ≤ ∑' t : ℕ, ‖w t‖ ^ 2 := tsum_nonneg fun t ↦ sq_nonneg ‖w t‖
    have h1c : 0 < (1 - c) ^ 2 := sq_pos_of_pos (sub_pos.mpr hc₁)
    rw [le_div_iff₀' h1c]
    nlinarith [mul_nonneg hc₀ (sub_nonneg.mpr hc₁.le), sq_nonneg ‖x T‖, sq_nonneg ‖w 0‖]
  refine memℓp_gen' (C := C) fun s ↦ ?_
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun t ht ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) ht)))
      fun t _ _ ↦ sq_nonneg ‖x t‖).trans (hRange (s.sup id))

end OpenLoopAssumption

/-! ### 4. ODC Problem Formulation, Stage Costs, and Feasibility of Zero Control -/

section ExpectedLoss

variable {ι_x ι_u : Type*}
  (F : (ℕ → EuclideanSpace ℝ ι_x) → (ℕ → EuclideanSpace ℝ ι_u) → (ℕ → EuclideanSpace ℝ ι_x))
  (K : (ℕ → EuclideanSpace ℝ ι_x) → (ℕ → EuclideanSpace ℝ ι_u) → (ℕ → EuclideanSpace ℝ ι_u))
  (𝒟 : MeasureTheory.Measure (ℕ → EuclideanSpace ℝ ι_x)) (T : ℕ)

/-- Expected finite-horizon closed-loop loss
$J = \mathbb{E}_{\mathbf{w} \sim \mathcal{D}}[\ell(\mathbf{x}_T, \mathbf{u}_T)]$. -/
noncomputable def expectedFiniteHorizonLoss
    (ℓ : (Fin (T + 1) → EuclideanSpace ℝ ι_x) → (Fin (T + 1) → EuclideanSpace ℝ ι_u) → ℝ) : ℝ :=
  ∫ w, ℓ (truncSeq (closedLoopStateMap F K w) T) (truncSeq (closedLoopControlMap F K w) T) ∂𝒟

theorem expectedFiniteHorizonLoss_def
    (ℓ : (Fin (T + 1) → EuclideanSpace ℝ ι_x) → (Fin (T + 1) → EuclideanSpace ℝ ι_u) → ℝ) :
    expectedFiniteHorizonLoss F K 𝒟 T ℓ =
      ∫ w, ℓ (truncSeq (closedLoopStateMap F K w) T)
        (truncSeq (closedLoopControlMap F K w) T) ∂𝒟 := by rfl

/-- Nonnegativity of `expectedFiniteHorizonLoss` whenever `ℓ` is pointwise nonnegative. -/
theorem expectedFiniteHorizonLoss_nonneg
    {ℓ : (Fin (T + 1) → EuclideanSpace ℝ ι_x) → (Fin (T + 1) → EuclideanSpace ℝ ι_u) → ℝ}
    (hℓ : ∀ xT uT, 0 ≤ ℓ xT uT) : 0 ≤ expectedFiniteHorizonLoss F K 𝒟 T ℓ :=
  MeasureTheory.integral_nonneg fun w ↦
    hℓ (truncSeq (closedLoopStateMap F K w) T) (truncSeq (closedLoopControlMap F K w) T)

end ExpectedLoss

section QuadraticStageCost

variable {ι_x ι_u : Type*} [Fintype ι_x] [Fintype ι_u]

/-- Quadratic trajectory stage cost $\ell_{\mathrm{traj}}(x, u) = [x^\top \; u^\top] Q
[x^\top \; u^\top]^\top$ for $Q \in \mathbb{R}^{(n+m) \times (n+m)}$. -/
@[expose] def quadTrajectoryStageCost (Q : Matrix (ι_x ⊕ ι_u) (ι_x ⊕ ι_u) ℝ)
    (x : EuclideanSpace ℝ ι_x) (u : EuclideanSpace ℝ ι_u) : ℝ :=
  let xu : ι_x ⊕ ι_u → ℝ := Sum.elim (fun i ↦ x i) (fun j ↦ u j)
  xu ⬝ᵥ (Q *ᵥ xu)

theorem quadTrajectoryStageCost_def (Q : Matrix (ι_x ⊕ ι_u) (ι_x ⊕ ι_u) ℝ)
    (x : EuclideanSpace ℝ ι_x) (u : EuclideanSpace ℝ ι_u) :
    quadTrajectoryStageCost Q x u =
      Sum.elim (fun i ↦ x i) (fun j ↦ u j) ⬝ᵥ
        (Q *ᵥ Sum.elim (fun i ↦ x i) (fun j ↦ u j)) := rfl

/-- Positive semidefiniteness `Q.PosSemidef` implies `0 ≤ quadTrajectoryStageCost Q x u`. -/
theorem quadTrajectoryStageCost_nonneg {Q : Matrix (ι_x ⊕ ι_u) (ι_x ⊕ ι_u) ℝ}
    (hQ : Q.PosSemidef) (x : EuclideanSpace ℝ ι_x) (u : EuclideanSpace ℝ ι_u) :
    0 ≤ quadTrajectoryStageCost Q x u := by
  simpa [quadTrajectoryStageCost] using
    hQ.dotProduct_mulVec_nonneg (Sum.elim (fun i ↦ x i) (fun j ↦ u j))

@[simp, grind =] theorem quadTrajectoryStageCost_fromBlocks_zero
    (Qx : Matrix ι_x ι_x ℝ) (Qu : Matrix ι_u ι_u ℝ)
    (x : EuclideanSpace ℝ ι_x) (u : EuclideanSpace ℝ ι_u) :
    quadTrajectoryStageCost (Matrix.fromBlocks Qx 0 0 Qu) x u =
      (fun i ↦ x i) ⬝ᵥ (Qx *ᵥ fun i ↦ x i) + (fun j ↦ u j) ⬝ᵥ (Qu *ᵥ fun j ↦ u j) := by
  simp [quadTrajectoryStageCost, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]

end QuadraticStageCost

section DistributedODC

variable {N : ℕ} (G : SimpleGraph (Fin N)) {nDim mDim : Fin N → ℕ}

/-- Distributed neighbor-to-neighbor communication constraint
$\mathbf{u}^{[i]} = \mathbf{K}^{[i]}(\mathbf{x}^{[\mathcal{N}_i]}, \mathbf{u}^{[\mathcal{N}_i]})$.
-/
@[expose] def IsDistributedPolicy
    (K : (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i)))) : Prop :=
  ∀ i : Fin N, ∀ x₁ x₂ u₁ u₂ t,
    (∀ s, sliceNbr G (x₁ s) i = sliceNbr G (x₂ s) i) →
    (∀ s, sliceNbr G (u₁ s) i = sliceNbr G (u₂ s) i) →
    sliceVec (K x₁ u₁ t) i = sliceVec (K x₂ u₂ t) i

theorem isDistributedPolicy_def
    (K : (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i)))) :
    IsDistributedPolicy G K ↔
      ∀ i : Fin N, ∀ x₁ x₂ u₁ u₂ t,
        (∀ s, sliceNbr G (x₁ s) i = sliceNbr G (x₂ s) i) →
        (∀ s, sliceNbr G (u₁ s) i = sliceNbr G (u₂ s) i) →
        sliceVec (K x₁ u₁ t) i = sliceVec (K x₂ u₂ t) i := Iff.rfl

/-- The zero policy satisfies `IsDistributedPolicy G 0`. -/
theorem isDistributedPolicy_zero :
    IsDistributedPolicy G
      (0 : (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) →
        (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i))) →
        (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i)))) := fun _ _ _ _ _ _ _ _ ↦ rfl

/-- Feasibility of `K` for the Optimal Distributed Control (ODC) problem: feedback causality,
distributed graph sparsity, and global $\mathcal{L}_2$-stability of closed-loop state and control
maps. -/
@[expose] def IsODCFeasible
    (f : ∀ i : Fin N, EuclideanSpace ℝ (NbrCoord G nDim i) →
      EuclideanSpace ℝ (Fin (mDim i)) → EuclideanSpace ℝ (Fin (nDim i)))
    (K : (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i)))) : Prop :=
  IsCausalFeedbackPolicy K ∧ IsDistributedPolicy G K ∧
    IsL2StableOp (closedLoopStateMap (globalPlantOp f) K) ∧
    IsL2StableOp (closedLoopControlMap (globalPlantOp f) K)

theorem isODCFeasible_def
    (f : ∀ i : Fin N, EuclideanSpace ℝ (NbrCoord G nDim i) →
      EuclideanSpace ℝ (Fin (mDim i)) → EuclideanSpace ℝ (Fin (nDim i)))
    (K : (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i)))) :
    IsODCFeasible G f K ↔
      IsCausalFeedbackPolicy K ∧ IsDistributedPolicy G K ∧
        IsL2StableOp (closedLoopStateMap (globalPlantOp f) K) ∧
        IsL2StableOp (closedLoopControlMap (globalPlantOp f) K) := Iff.rfl

/-- Feasibility of the zero controller $\mathbf{K} = 0$ for the ODC problem under open-loop
$\mathcal{L}_2$ plant stability. -/
theorem isODCFeasible_zero
    {f : ∀ i : Fin N, EuclideanSpace ℝ (NbrCoord G nDim i) →
      EuclideanSpace ℝ (Fin (mDim i)) → EuclideanSpace ℝ (Fin (nDim i))}
    (hF : IsOpenLoopL2Plant (globalPlantOp f)) : IsODCFeasible G f 0 := by
  refine ⟨isCausalFeedbackPolicy_zero, isDistributedPolicy_zero G, ?_, ?_⟩
  · refine ⟨isCausalOp_closedLoopStateMap (globalPlantOp f) 0, fun w hw ↦ ?_⟩
    rw [closedLoopStateMap_zero hF.1 w]; exact hF.2 w 0 hw zero_memℓp
  · refine ⟨isCausalOp_closedLoopControlMap (globalPlantOp f) 0, fun w _ ↦ ?_⟩
    rw [closedLoopControlMap_zero]; exact zero_memℓp

/-- Under open-loop $\mathcal{L}_2$ plant stability, the ODC feasible set is nonempty. -/
theorem nonempty_odcFeasible
    {f : ∀ i : Fin N, EuclideanSpace ℝ (NbrCoord G nDim i) →
      EuclideanSpace ℝ (Fin (mDim i)) → EuclideanSpace ℝ (Fin (nDim i))}
    (hF : IsOpenLoopL2Plant (globalPlantOp f)) : {K | IsODCFeasible G f K}.Nonempty :=
  ⟨0, isODCFeasible_zero G hF⟩

end DistributedODC

/-! ### 5. Centralized Neur-SLS / Internal Model Control Characterization -/

section NeurSLSCausal

variable {ι_x ι_u : Type*}

section NeurSLSDefs

variable (F : (ℕ → EuclideanSpace ℝ ι_x) → (ℕ → EuclideanSpace ℝ ι_u) →
    (ℕ → EuclideanSpace ℝ ι_x))
  (R : (ℕ → EuclideanSpace ℝ ι_x) → (ℕ → EuclideanSpace ℝ ι_u))

/-- Reconstructed disturbance $\widehat{\mathbf{w}} = \mathbf{x} - \mathbf{F}(\mathbf{x},
\mathbf{u})$. -/
@[expose] def reconstructedDisturbance (x : ℕ → EuclideanSpace ℝ ι_x)
    (u : ℕ → EuclideanSpace ℝ ι_u) : ℕ → EuclideanSpace ℝ ι_x :=
  x - F x u

/-- Internal-model / Neur-SLS feedback policy
$\mathbf{K}_{\mathcal{R}}(\mathbf{x}, \mathbf{u}) = \mathcal{R}(\mathbf{x} -
\mathbf{F}(\mathbf{x}, \mathbf{u}))$. -/
@[expose] def neurSLSPolicy (x : ℕ → EuclideanSpace ℝ ι_x)
    (u : ℕ → EuclideanSpace ℝ ι_u) : ℕ → EuclideanSpace ℝ ι_u :=
  R (x - F x u)

theorem reconstructedDisturbance_def (x : ℕ → EuclideanSpace ℝ ι_x)
    (u : ℕ → EuclideanSpace ℝ ι_u) : reconstructedDisturbance F x u = x - F x u := rfl

theorem neurSLSPolicy_def (x : ℕ → EuclideanSpace ℝ ι_x) (u : ℕ → EuclideanSpace ℝ ι_u) :
    neurSLSPolicy F R x u = R (reconstructedDisturbance F x u) := rfl

@[simp, grind =] theorem reconstructedDisturbance_apply (x : ℕ → EuclideanSpace ℝ ι_x)
    (u : ℕ → EuclideanSpace ℝ ι_u) (t : ℕ) :
    reconstructedDisturbance F x u t = x t - F x u t := rfl

@[simp, grind =] theorem neurSLSPolicy_apply (x : ℕ → EuclideanSpace ℝ ι_x)
    (u : ℕ → EuclideanSpace ℝ ι_u) (t : ℕ) :
    neurSLSPolicy F R x u t = R (reconstructedDisturbance F x u) t := rfl

end NeurSLSDefs

section FixedPlant

variable {F : (ℕ → EuclideanSpace ℝ ι_x) → (ℕ → EuclideanSpace ℝ ι_u) →
    (ℕ → EuclideanSpace ℝ ι_x)}
  {R : (ℕ → EuclideanSpace ℝ ι_x) → (ℕ → EuclideanSpace ℝ ι_u)}
  {K : (ℕ → EuclideanSpace ℝ ι_x) → (ℕ → EuclideanSpace ℝ ι_u) →
    (ℕ → EuclideanSpace ℝ ι_u)}

/-- Prefix congruence of `reconstructedDisturbance F` for strictly causal `F`. -/
theorem reconstructedDisturbance_congr (hF : IsStrictlyCausalPlant F)
    {x₁ x₂ : ℕ → EuclideanSpace ℝ ι_x} {u₁ u₂ : ℕ → EuclideanSpace ℝ ι_u} {t : ℕ} (s : ℕ)
    (hs : s ≤ t) (hx : ∀ r ≤ t, x₁ r = x₂ r) (hu : ∀ r < t, u₁ r = u₂ r) :
    reconstructedDisturbance F x₁ u₁ s = reconstructedDisturbance F x₂ u₂ s := by
  simp only [reconstructedDisturbance_apply, hx s hs]; congr 1
  exact hF x₁ x₂ u₁ u₂ s fun r hr ↦
    ⟨hx r (hr.le.trans hs), hu r (Nat.lt_of_lt_of_le hr hs)⟩

/-- Whenever `F` is a strictly causal plant and `R` is causal, `neurSLSPolicy F R` is a causal
feedback policy. -/
theorem isCausalFeedbackPolicy_neurSLSPolicy (hF : IsStrictlyCausalPlant F) (hR : IsCausalOp R) :
    IsCausalFeedbackPolicy (neurSLSPolicy F R) := fun x₁ x₂ u₁ u₂ t hx hu ↦
  hR (reconstructedDisturbance F x₁ u₁) (reconstructedDisturbance F x₂ u₂) t
    fun s hs ↦ reconstructedDisturbance_congr hF s hs hx hu

/-- Along any closed-loop trajectory of a strictly causal plant `F`, `reconstructedDisturbance F`
recovers the true exogenous disturbance `w` identically. -/
@[simp, grind =] theorem reconstructedDisturbance_closedLoop (hF : IsStrictlyCausalPlant F)
    (K : (ℕ → EuclideanSpace ℝ ι_x) → (ℕ → EuclideanSpace ℝ ι_u) → (ℕ → EuclideanSpace ℝ ι_u))
    (w : ℕ → EuclideanSpace ℝ ι_x) :
    reconstructedDisturbance F (closedLoopStateMap F K w) (closedLoopControlMap F K w) = w := by
  funext t
  rw [reconstructedDisturbance_apply, congr_fun (closedLoopStateMap_eq hF K w) t,
    Pi.add_apply, add_sub_cancel_left]

/-- Under strict causality of `F` and causality of `R`, `closedLoopStateMap F (neurSLSPolicy F R) w`
equals `openLoopStateMap F w (R w)`. -/
theorem closedLoopStateMap_neurSLSPolicy (hF : IsStrictlyCausalPlant F) (hR : IsCausalOp R)
    (w : ℕ → EuclideanSpace ℝ ι_x) :
    closedLoopStateMap F (neurSLSPolicy F R) w = openLoopStateMap F w (R w) := by
  have hx := openLoopStateMap_eq hF w (R w)
  have hw : reconstructedDisturbance F (openLoopStateMap F w (R w)) (R w) = w := by
    funext t; rw [reconstructedDisturbance_apply, congr_fun hx t, Pi.add_apply, add_sub_cancel_left]
  have hu : R w = neurSLSPolicy F R (openLoopStateMap F w (R w)) (R w) := by
    rw [neurSLSPolicy_def, hw]
  exact (eq_closedLoopMaps_of_eq hF (isCausalFeedbackPolicy_neurSLSPolicy hF hR) hx hu).1.symm

/-- Under strict causality of `F` and causality of `R`,
`closedLoopControlMap F (neurSLSPolicy F R) w = R w`. -/
theorem closedLoopControlMap_neurSLSPolicy (hF : IsStrictlyCausalPlant F) (hR : IsCausalOp R)
    (w : ℕ → EuclideanSpace ℝ ι_x) : closedLoopControlMap F (neurSLSPolicy F R) w = R w := by
  rw [closedLoopControlMap_eq F (isCausalFeedbackPolicy_neurSLSPolicy hF hR) w,
    neurSLSPolicy_def, reconstructedDisturbance_closedLoop hF]

/-- Operator-level identity `closedLoopControlMap F (neurSLSPolicy F R) = R`. -/
theorem closedLoopControlMap_neurSLSPolicy_eq (hF : IsStrictlyCausalPlant F) (hR : IsCausalOp R) :
    closedLoopControlMap F (neurSLSPolicy F R) = R :=
  funext (closedLoopControlMap_neurSLSPolicy hF hR)

/-- Exact trajectory-level equivalence between any causal feedback policy `K` and its internal-model
re-implementation `neurSLSPolicy F (closedLoopControlMap F K)` for strictly causal `F`. -/
theorem closedLoop_eq_iff_neurSLSPolicy (hF : IsStrictlyCausalPlant F)
    (hK : IsCausalFeedbackPolicy K) (w x : ℕ → EuclideanSpace ℝ ι_x)
    (u : ℕ → EuclideanSpace ℝ ι_u) :
    (x = F x u + w ∧ u = K x u) ↔
      (x = F x u + w ∧ u = neurSLSPolicy F (closedLoopControlMap F K) x u) := by
  have hCausR : IsCausalOp (closedLoopControlMap F K) := isCausalOp_closedLoopControlMap F K
  constructor
  · rintro ⟨hx, hu⟩
    obtain ⟨rfl, rfl⟩ := eq_closedLoopMaps_of_eq hF hK hx hu
    exact ⟨hx, by rw [neurSLSPolicy_def, reconstructedDisturbance_closedLoop hF]⟩
  · rintro ⟨hx, hu⟩
    obtain ⟨rfl, hEqU⟩ := eq_closedLoopMaps_of_eq hF
      (isCausalFeedbackPolicy_neurSLSPolicy hF hCausR) hx hu
    rw [closedLoopControlMap_neurSLSPolicy hF hCausR w] at hEqU
    rw [closedLoopStateMap_neurSLSPolicy hF hCausR w,
      ← closedLoopStateMap_eq_openLoopStateMap hF K w] at hx ⊢
    subst hEqU
    exact ⟨hx, closedLoopControlMap_eq F hK w⟩

end FixedPlant

end NeurSLSCausal

section LocalDisturbance

variable {N : ℕ} {G : SimpleGraph (Fin N)} {nDim mDim : Fin N → ℕ}
  (f : ∀ i : Fin N, EuclideanSpace ℝ (NbrCoord G nDim i) →
    EuclideanSpace ℝ (Fin (mDim i)) → EuclideanSpace ℝ (Fin (nDim i)))

/-- Local subsystem reconstructed disturbance
$\widehat{\mathbf{w}}^{[i]} = \mathbf{x}^{[i]} - \mathbf{F}^{[i]}(\mathbf{x}^{[\mathcal{N}_i]},
\mathbf{u}^{[i]})$ computed from neighboring states `xNbr` and local control `uLoc`. -/
@[expose] def localReconstructedDisturbance (i : Fin N)
    (xNbr : ℕ → EuclideanSpace ℝ (NbrCoord G nDim i))
    (uLoc : ℕ → EuclideanSpace ℝ (Fin (mDim i))) : ℕ → EuclideanSpace ℝ (Fin (nDim i)) :=
  (fun s ↦ nbrSelfVec (xNbr s)) - localPlantOp f i xNbr uLoc

theorem localReconstructedDisturbance_def (i : Fin N)
    (xNbr : ℕ → EuclideanSpace ℝ (NbrCoord G nDim i))
    (uLoc : ℕ → EuclideanSpace ℝ (Fin (mDim i))) :
    localReconstructedDisturbance f i xNbr uLoc =
      (fun s ↦ nbrSelfVec (xNbr s)) - localPlantOp f i xNbr uLoc := rfl

@[simp, grind =] theorem localReconstructedDisturbance_zero (i : Fin N)
    (xNbr : ℕ → EuclideanSpace ℝ (NbrCoord G nDim i))
    (uLoc : ℕ → EuclideanSpace ℝ (Fin (mDim i))) :
    localReconstructedDisturbance f i xNbr uLoc 0 = nbrSelfVec (xNbr 0) := by
  simp [localReconstructedDisturbance]

@[simp, grind =] theorem localReconstructedDisturbance_succ (i : Fin N)
    (xNbr : ℕ → EuclideanSpace ℝ (NbrCoord G nDim i))
    (uLoc : ℕ → EuclideanSpace ℝ (Fin (mDim i))) (t : ℕ) :
    localReconstructedDisturbance f i xNbr uLoc (t + 1) =
      nbrSelfVec (xNbr (t + 1)) - f i (xNbr t) (uLoc t) := by
  simp [localReconstructedDisturbance]

/-- The `i`-th subsystem slice of `reconstructedDisturbance (globalPlantOp f) x u` equals
`localReconstructedDisturbance f i` applied to the closed-neighborhood state sequence and local
control sequence. -/
@[grind =] theorem sliceVec_reconstructedDisturbance_globalPlantOp
    (x : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i)))
    (u : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i))) (t : ℕ) (i : Fin N) :
    sliceVec (reconstructedDisturbance (globalPlantOp f) x u t) i =
      localReconstructedDisturbance f i
        (fun s ↦ sliceNbr G (x s) i) (fun s ↦ sliceVec (u s) i) t := by
  simp [reconstructedDisturbance, localReconstructedDisturbance]

/-- Local closed-neighborhood invariance of subsystem disturbance reconstruction at node `i`. -/
theorem sliceVec_reconstructedDisturbance_globalPlantOp_congr
    {x₁ x₂ : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))}
    {u₁ u₂ : ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i))} {i : Fin N}
    (hx : ∀ s, sliceNbr G (x₁ s) i = sliceNbr G (x₂ s) i)
    (hu : ∀ s, sliceNbr G (u₁ s) i = sliceNbr G (u₂ s) i) (t : ℕ) :
    sliceVec (reconstructedDisturbance (globalPlantOp f) x₁ u₁ t) i =
      sliceVec (reconstructedDisturbance (globalPlantOp f) x₂ u₂ t) i := by
  have huSelf : (fun s ↦ sliceVec (u₁ s) i) = fun s ↦ sliceVec (u₂ s) i := by
    funext s; rw [← nbrSelfVec_sliceNbr G (u₁ s) i, ← nbrSelfVec_sliceNbr G (u₂ s) i, hu s]
  rw [sliceVec_reconstructedDisturbance_globalPlantOp,
    sliceVec_reconstructedDisturbance_globalPlantOp, funext hx, huSelf]

end LocalDisturbance

section NeurSLSL2

variable {ι_x ι_u : Type*} [Fintype ι_x] [Fintype ι_u]
  {F : (ℕ → EuclideanSpace ℝ ι_x) → (ℕ → EuclideanSpace ℝ ι_u) → (ℕ → EuclideanSpace ℝ ι_x)}
  {R : (ℕ → EuclideanSpace ℝ ι_x) → (ℕ → EuclideanSpace ℝ ι_u)}
  {K : (ℕ → EuclideanSpace ℝ ι_x) → (ℕ → EuclideanSpace ℝ ι_u) → (ℕ → EuclideanSpace ℝ ι_u)}

/-- **Neur-SLS Sufficiency**: for an open-loop $\mathcal{L}_2$-stable plant `F`, every
$\mathcal{L}_2$-stable operator `R` yields a causal feedback policy `neurSLSPolicy F R` whose
closed-loop state and control maps are both $\mathcal{L}_2$-stable. -/
theorem neurSLS_sufficiency (hF : IsOpenLoopL2Plant F) (hR : IsL2StableOp R) :
    IsCausalFeedbackPolicy (neurSLSPolicy F R) ∧
      IsL2StableOp (closedLoopStateMap F (neurSLSPolicy F R)) ∧
      IsL2StableOp (closedLoopControlMap F (neurSLSPolicy F R)) := by
  refine ⟨isCausalFeedbackPolicy_neurSLSPolicy hF.1 hR.1, ?_, ?_⟩
  · refine ⟨isCausalOp_closedLoopStateMap F (neurSLSPolicy F R), fun w hw ↦ ?_⟩
    rw [closedLoopStateMap_neurSLSPolicy hF.1 hR.1 w]
    exact hF.2 w (R w) hw (hR.2 w hw)
  · rwa [closedLoopControlMap_neurSLSPolicy_eq hF.1 hR.1]

/-- **Neur-SLS Necessity**: if a causal feedback policy `K` renders `(closedLoopStateMap F K,
closedLoopControlMap F K)` $\mathcal{L}_2$-stable for strictly causal `F`, then
`R := closedLoopControlMap F K` is $\mathcal{L}_2$-stable, reproduces `(closedLoopStateMap F K,
closedLoopControlMap F K)` and all closed-loop trajectories of `K` under `neurSLSPolicy F R`, and
makes `closedLoopStateMap F (neurSLSPolicy F R)` $\mathcal{L}_2$-stable. -/
theorem neurSLS_necessity (hF : IsStrictlyCausalPlant F) (hK : IsCausalFeedbackPolicy K)
    (hStabX : IsL2StableOp (closedLoopStateMap F K))
    (hStabU : IsL2StableOp (closedLoopControlMap F K)) :
    let R := closedLoopControlMap F K
    IsL2StableOp R ∧
      IsL2StableOp (closedLoopStateMap F (neurSLSPolicy F R)) ∧
      closedLoopStateMap F (neurSLSPolicy F R) = closedLoopStateMap F K ∧
      closedLoopControlMap F (neurSLSPolicy F R) = closedLoopControlMap F K ∧
      (∀ w x u, (x = F x u + w ∧ u = K x u) ↔
        (x = F x u + w ∧ u = neurSLSPolicy F R x u)) := by
  dsimp only
  have hEqX : closedLoopStateMap F (neurSLSPolicy F (closedLoopControlMap F K)) =
      closedLoopStateMap F K := by
    funext w
    rw [closedLoopStateMap_neurSLSPolicy hF hStabU.1 w,
      ← closedLoopStateMap_eq_openLoopStateMap hF K w]
  have hEqU : closedLoopControlMap F (neurSLSPolicy F (closedLoopControlMap F K)) =
      closedLoopControlMap F K := closedLoopControlMap_neurSLSPolicy_eq hF hStabU.1
  refine ⟨hStabU, ?_, hEqX, hEqU, fun w x u ↦ closedLoop_eq_iff_neurSLSPolicy hF hK w x u⟩
  rwa [hEqX]

/-- Complete **Neur-SLS Characterization** ("all and only"): under `IsOpenLoopL2Plant F`, a causal
feedback policy `K` stabilizes `(x, u)` in $\mathcal{L}_2$ iff its closed-loop maps are generated
by `neurSLSPolicy F R` for some $\mathcal{L}_2$-stable operator `R`. -/
theorem closedLoop_l2Stable_iff_exists_neurSLS (hF : IsOpenLoopL2Plant F)
    (hK : IsCausalFeedbackPolicy K) :
    (IsL2StableOp (closedLoopStateMap F K) ∧ IsL2StableOp (closedLoopControlMap F K)) ↔
      ∃ R : (ℕ → EuclideanSpace ℝ ι_x) → (ℕ → EuclideanSpace ℝ ι_u),
        IsL2StableOp R ∧
          closedLoopStateMap F (neurSLSPolicy F R) = closedLoopStateMap F K ∧
          closedLoopControlMap F (neurSLSPolicy F R) = closedLoopControlMap F K := by
  constructor
  · rintro ⟨hStabX, hStabU⟩
    have hNec := neurSLS_necessity hF.1 hK hStabX hStabU
    exact ⟨closedLoopControlMap F K, hNec.1, hNec.2.2.1, hNec.2.2.2.1⟩
  · rintro ⟨R, hR, hEqX, hEqU⟩
    obtain ⟨_, hStabX, hStabU⟩ := neurSLS_sufficiency hF hR
    rw [hEqX] at hStabX; rw [hEqU] at hStabU
    exact ⟨hStabX, hStabU⟩

/-- Distributed Neur-SLS feasibility criterion: for an open-loop $\mathcal{L}_2$-stable distributed
plant `globalPlantOp f`, any $\mathcal{L}_2$-stable operator `R` whose induced policy
`neurSLSPolicy (globalPlantOp f) R` satisfies `IsDistributedPolicy G` is ODC-feasible. -/
theorem isODCFeasible_neurSLSPolicy {N : ℕ} (G : SimpleGraph (Fin N)) {nDim mDim : Fin N → ℕ}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (NbrCoord G nDim i) →
      EuclideanSpace ℝ (Fin (mDim i)) → EuclideanSpace ℝ (Fin (nDim i))}
    {R : (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (nDim i))) →
      (ℕ → EuclideanSpace ℝ (Σ i : Fin N, Fin (mDim i)))}
    (hF : IsOpenLoopL2Plant (globalPlantOp f)) (hR : IsL2StableOp R)
    (hDist : IsDistributedPolicy G (neurSLSPolicy (globalPlantOp f) R)) :
    IsODCFeasible G f (neurSLSPolicy (globalPlantOp f) R) := by
  obtain ⟨hCaus, hStabX, hStabU⟩ := neurSLS_sufficiency hF hR
  exact ⟨hCaus, hDist, hStabX, hStabU⟩

end NeurSLSL2

section CoupledNonlinearWitness

/-- Concrete coupled nonlinear two-subsystem transition map on `⊤ : SimpleGraph (Fin 2)`, where
each agent `i ∈ {0, 1}` couples to its neighbor `i + 1` through a smooth rational saturation
nonlinearity `z / (1 + z ^ 2)` plus local control `uLoc`. -/
noncomputable def coupledSatLocalMap (i : Fin 2)
    (xNbr : EuclideanSpace ℝ (NbrCoord (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) i))
    (uLoc : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  let z : ℝ := xNbr ⟨⟨i, 0⟩, Or.inl rfl⟩ +
    xNbr ⟨⟨i + 1, 0⟩, Or.inr (by fin_cases i <;> decide)⟩
  WithLp.toLp 2 fun k ↦ (1 / 8 : ℝ) * (z / (1 + z ^ 2)) + uLoc k

/-- The coupled two-agent nonlinear saturation plant satisfies `IsOpenLoopL2Plant`,
demonstrating joint inhabitation on a genuinely coupled nonlinear distributed system. -/
theorem isOpenLoopL2Plant_coupledSatLocalMap :
    IsOpenLoopL2Plant (globalPlantOp coupledSatLocalMap) := by
  refine isOpenLoopL2Plant_of_contractive_step
    (isStrictlyCausalPlant_globalPlantOp coupledSatLocalMap)
    (fun x u ↦ globalPlantOp_zero coupledSatLocalMap x u)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (L := 1)
    fun x u t ↦ ?_
  let g : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦
    let xNbr := sliceNbr (⊤ : SimpleGraph (Fin 2)) (x t) i
    let z : ℝ := xNbr ⟨⟨i, 0⟩, Or.inl rfl⟩ +
      xNbr ⟨⟨i + 1, 0⟩, Or.inr (by fin_cases i <;> decide)⟩
    WithLp.toLp 2 fun _ ↦ (1 / 8 : ℝ) * (z / (1 + z ^ 2))
  have hDecomp : globalPlantOp coupledSatLocalMap x u (t + 1) = stackVec g + u t := by
    ext ⟨i, k⟩; fin_cases k; simp [globalPlantOp_succ, coupledSatLocalMap, g]
  have hgi (i : Fin 2) : ‖g i‖ ^ 2 ≤ (1 / 32 : ℝ) * ‖x t‖ ^ 2 := by
    have hnorm : ‖x t‖ ^ 2 = (x t ⟨0, 0⟩) ^ 2 + (x t ⟨1, 0⟩) ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sigma, Fin.sum_univ_two]
    set z : ℝ := sliceNbr (⊤ : SimpleGraph (Fin 2)) (x t) i ⟨⟨i, 0⟩, Or.inl rfl⟩ +
      sliceNbr (⊤ : SimpleGraph (Fin 2)) (x t) i ⟨⟨i + 1, 0⟩, Or.inr (by fin_cases i <;> decide)⟩
    have hz_sq : (z / (1 + z ^ 2)) ^ 2 ≤ z ^ 2 := by
      have h1 : 1 ≤ (1 + z ^ 2) ^ 2 := by nlinarith [sq_nonneg z]
      rw [div_pow]
      exact div_le_self (sq_nonneg z) h1
    have hz_xt : z ^ 2 ≤ 2 * ‖x t‖ ^ 2 := by
      rw [hnorm]
      fin_cases i <;>
        (dsimp [z, sliceNbr]; nlinarith [sq_nonneg (x t ⟨0, 0⟩ - x t ⟨1, 0⟩)])
    calc
      ‖g i‖ ^ 2 = (1 / 64 : ℝ) * (z / (1 + z ^ 2)) ^ 2 := by
        simp [g, z, EuclideanSpace.real_norm_sq_eq]; ring
      _ ≤ (1 / 64 : ℝ) * (2 * ‖x t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hz_sq.trans hz_xt) (by norm_num)
      _ = (1 / 32 : ℝ) * ‖x t‖ ^ 2 := by ring
  have hg_sq : ‖stackVec g‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖x t‖) ^ 2 := by
    rw [norm_stackVec_sq, Fin.sum_univ_two]
    calc
      ‖g 0‖ ^ 2 + ‖g 1‖ ^ 2 ≤ (1 / 32 : ℝ) * ‖x t‖ ^ 2 + (1 / 32 : ℝ) * ‖x t‖ ^ 2 :=
        add_le_add (hgi 0) (hgi 1)
      _ ≤ ((1 / 2 : ℝ) * ‖x t‖) ^ 2 := by
        rw [mul_pow, ← add_mul]
        exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg ‖x t‖)
  have hg_le : ‖stackVec g‖ ≤ (1 / 2 : ℝ) * ‖x t‖ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hg_sq
  rw [hDecomp, one_mul]
  exact (norm_add_le _ _).trans (add_le_add hg_le le_rfl)

end CoupledNonlinearWitness

end Papers.arxiv_2404_02820
