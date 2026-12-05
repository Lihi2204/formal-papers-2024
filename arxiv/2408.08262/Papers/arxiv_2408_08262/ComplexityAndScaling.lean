module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dargaville, R. P. Smedley-Stevenson,
   P. N. Smith, C. C. Pain, "Coarsening and parallelism with reduction multigrids for hyperbolic
   Boltzmann transport", arXiv:2408.08262, https://arxiv.org/abs/2408.08262. Original paper
   UK Ministry of Defence © Crown owned copyright 2024/AWE, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2408_08262.BoltzmannDiscretisation
public import Papers.arxiv_2408_08262.CFSplitting
public import Papers.arxiv_2408_08262.ReductionMultigrid

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multigrid Complexity, Parallel Repartitioning, and Scaling Analysis

This module formalizes the multilevel complexity metrics, parallel MPI rank repartitioning
properties, scaling efficiency identities, and an end-to-end two-angle Sub-Grid Scale (SGS) +
PMISR DDC + AIRG reduction multigrid hierarchy instantiation from Section 5
of Dargaville, Smedley-Stevenson, Smith, and Pain (`arXiv:2408.08262`):

1. **Multilevel hierarchy and complexity metrics**: `MultigridLevel`
   and `MultigridHierarchy`, unknown counts (`levelDOFs`, `topDOFs`), matrix nonzero counts
   (`levelMatrixNnz`, `topMatrixNnz`, `storedNnz`), `gridComplexity`, `operatorComplexity`, and
   `storageComplexity`. We prove single-iteration coarse-solve storage elimination
   (`storageComplexity_vCoarse_one`), multi-iteration coarse-matrix retention
   (`storageComplexity_vCoarse_ge_two`), geometric grid-complexity bounds
   (`gridComplexity_le_geometric`, `gridComplexity_lt_geometric`, `gridComplexity_lt_two_of_half`),
   unknown conservation (`sum_nF_add_nCoarse_le_topDOFs`), and level-independent internal-level
   storage bounds (`storageComplexity_le_of_fine_proportional`).
2. **Parallel MPI rank partitioning and interlaced rank halving (Sections 5.2.2–5.2.5)**:
   `localNnz` and `nonlocalNnz`, total nonzero conservation (`sum_localNnz_add_nonlocalNnz_eq_nnz`),
   `interlacedRankHalve`, exact per-node active-rank balance (`interlacedRankHalve_perNode_card`),
   and monotonic reduction of non-local nonzeros under interlaced rank halving
   (`sum_nonlocalNnz_interlacedRankHalve_le` and strict decrease
   `sum_nonlocalNnz_interlacedRankHalve_lt`).
3. **Work units, grind times, and scaling efficiency identities (Sections 5.2.3–5.2.4)**:
   `workUnits`, `wuRatio`, `cGrindTime`, `dGrindTime`, `strongScalingEfficiency`, and
   `weakScalingEfficiency`, together with `cGrindTime_eq_dGrindTime_mul_ratio`,
   `weakScalingEfficiency_eq_iter_mul_timePerIter`, and `strongScalingEfficiency_ideal`.
4. **End-to-end intended-domain instantiation**: a concrete two-angle stabilized CG/DG SGS
   advection discretisation `endToEndSgs` on `(Fin 2 × Fin 3)` CG and `(Fin 2 × Fin 2)` DG
   unknowns via `SgsDiscretisation.angularBlock`, Schur-complement elimination `endToEndSchur`,
   two-pass `pmisrDDC` splitting producing 4 F-points and 2 C-points satisfying **H1R**, **H2R**,
   and invertibility (`IsUnit`) of `Aff`, first-order fixed-sparsity GMRES approximate inverse
   `fixedSparsityGmresPoly`, approximate ideal restrictor `approxRestrictor`, one-point
   prolongator `onePointProlongator`, and assembly into a two-level `MultigridHierarchy ℝ` with
   `gridComplexity < 2` and `0 < storageComplexity`.

## Main declarations

- `Papers.arxiv_2408_08262.MultigridLevel`, `Papers.arxiv_2408_08262.MultigridLevel.nDOFs`,
  `Papers.arxiv_2408_08262.MultigridLevel.storedNnz`,
  `Papers.arxiv_2408_08262.MultigridHierarchy`,
  `Papers.arxiv_2408_08262.MultigridHierarchy.levelDOFs`,
  `Papers.arxiv_2408_08262.MultigridHierarchy.topDOFs`,
  `Papers.arxiv_2408_08262.MultigridHierarchy.levelMatrixNnz`,
  `Papers.arxiv_2408_08262.MultigridHierarchy.topMatrixNnz`,
  `Papers.arxiv_2408_08262.MultigridHierarchy.gridComplexity`,
  `Papers.arxiv_2408_08262.MultigridHierarchy.operatorComplexity`,
  `Papers.arxiv_2408_08262.MultigridHierarchy.storageComplexity`,
  `Papers.arxiv_2408_08262.storageComplexity_vCoarse_one`,
  `Papers.arxiv_2408_08262.storageComplexity_vCoarse_ge_two`,
  `Papers.arxiv_2408_08262.gridComplexity_le_geometric`,
  `Papers.arxiv_2408_08262.gridComplexity_lt_geometric`,
  `Papers.arxiv_2408_08262.gridComplexity_lt_two_of_half`,
  `Papers.arxiv_2408_08262.sum_nF_add_nCoarse_le_topDOFs`,
  `Papers.arxiv_2408_08262.sum_nF_le_topDOFs`,
  `Papers.arxiv_2408_08262.storageComplexity_internal_le_of_fine_proportional`,
  `Papers.arxiv_2408_08262.storageComplexity_le_of_fine_proportional`.
- `Papers.arxiv_2408_08262.localNnz`, `Papers.arxiv_2408_08262.nonlocalNnz`,
  `Papers.arxiv_2408_08262.sum_localNnz_add_nonlocalNnz_eq_nnz`,
  `Papers.arxiv_2408_08262.interlacedRankHalve`,
  `Papers.arxiv_2408_08262.interlacedRankHalve_perNode_card`,
  `Papers.arxiv_2408_08262.sum_nonlocalNnz_interlacedRankHalve_le`,
  `Papers.arxiv_2408_08262.sum_nonlocalNnz_interlacedRankHalve_lt`.
- `Papers.arxiv_2408_08262.workUnits`, `Papers.arxiv_2408_08262.wuRatio`,
  `Papers.arxiv_2408_08262.cGrindTime`, `Papers.arxiv_2408_08262.dGrindTime`,
  `Papers.arxiv_2408_08262.strongScalingEfficiency`,
  `Papers.arxiv_2408_08262.weakScalingEfficiency`,
  `Papers.arxiv_2408_08262.cGrindTime_eq_dGrindTime_mul_ratio`,
  `Papers.arxiv_2408_08262.weakScalingEfficiency_eq_iter_mul_timePerIter`,
  `Papers.arxiv_2408_08262.strongScalingEfficiency_ideal`.
- `Papers.arxiv_2408_08262.sgsBackwardAdvectionWitness`,
  `Papers.arxiv_2408_08262.endToEndSgs`, `Papers.arxiv_2408_08262.endToEndSchur`,
  `Papers.arxiv_2408_08262.endToEndWeights`, `Papers.arxiv_2408_08262.endToEndSplitting`,
  `Papers.arxiv_2408_08262.endToEndHierarchy`,
  `Papers.arxiv_2408_08262.endToEnd_cfSplitting_spec`,
  `Papers.arxiv_2408_08262.endToEnd_hierarchy_spec`.

## Source correspondence

Corresponds to `paper.tex`, Section 5:

- Subsection ,  (lines 401–409):
  `MultigridLevel`, `MultigridHierarchy`, `gridComplexity`, `operatorComplexity`,
  `storageComplexity`, `storageComplexity_vCoarse_one`, `storageComplexity_vCoarse_ge_two`,
  `gridComplexity_le_geometric`, `gridComplexity_lt_two_of_half`,
  `storageComplexity_le_of_fine_proportional`.
- Subsections –:
  `localNnz`, `nonlocalNnz`, `sum_localNnz_add_nonlocalNnz_eq_nnz`,
  `interlacedRankHalve`, `interlacedRankHalve_perNode_card`,
  `sum_nonlocalNnz_interlacedRankHalve_le`, `sum_nonlocalNnz_interlacedRankHalve_lt`.
- Subsections –:
  `workUnits`, `wuRatio`, `cGrindTime`, `dGrindTime`, `strongScalingEfficiency`,
  `weakScalingEfficiency`, `cGrindTime_eq_dGrindTime_mul_ratio`,
  `weakScalingEfficiency_eq_iter_mul_timePerIter`, `strongScalingEfficiency_ideal`.

## Formalization Notes: None.
-/

@[expose] public section

namespace Papers.arxiv_2408_08262

open scoped Matrix

/-! ### 1. Multilevel Hierarchy and Complexity Metrics -/

section ComplexityMetrics

/-- Single internal level `l < l_max` of a reduction multigrid hierarchy with `nF` fine DOFs
and `nC` coarse DOFs. -/
@[ext]
structure MultigridLevel (R : Type*) where
  /-- Number of fine (F-point) degrees of freedom on this level. -/
  nF : ℕ
  /-- Number of coarse (C-point) degrees of freedom on this level. -/
  nC : ℕ
  /-- Full level operator `A^l` of size `(nF + nC) × (nF + nC)`. -/
  A : Matrix (Fin (nF + nC)) (Fin (nF + nC)) R
  /-- Fine-fine block `A_ff^l`. -/
  Aff : Matrix (Fin nF) (Fin nF) R
  /-- Fine-coarse coupling block `A_fc^l`. -/
  Afc : Matrix (Fin nF) (Fin nC) R
  /-- Approximate inverse `Ahat_ff^{-1}` used for F-point smoothing. -/
  AffInv : Matrix (Fin nF) (Fin nF) R
  /-- Restriction operator `R^l` of size `nC × (nF + nC)`. -/
  Rop : Matrix (Fin nC) (Fin (nF + nC)) R
  /-- Prolongation operator `P^l` of size `(nF + nC) × nC`. -/
  Pop : Matrix (Fin (nF + nC)) (Fin nC) R

/-- Total number of degrees of freedom `nF + nC` on a multigrid level. -/
def MultigridLevel.nDOFs {R : Type*} (lvl : MultigridLevel R) : ℕ :=
  lvl.nF + lvl.nC

/-- Definitional formula for `MultigridLevel.nDOFs`. -/
theorem MultigridLevel.nDOFs_def {R : Type*} (lvl : MultigridLevel R) :
    lvl.nDOFs = lvl.nF + lvl.nC := rfl

/-- Solve-phase nonzero storage on internal level `l`:
`nnz(Ahat_ff^{-1}) + nnz(A_ff) + nnz(A_fc) + nnz(R) + nnz(P)`. -/
noncomputable def MultigridLevel.storedNnz {R : Type*} [Zero R] (lvl : MultigridLevel R) : ℕ :=
  Matrix.nnz lvl.AffInv + Matrix.nnz lvl.Aff + Matrix.nnz lvl.Afc +
    Matrix.nnz lvl.Rop + Matrix.nnz lvl.Pop

/-- Definitional formula for `MultigridLevel.storedNnz`. -/
theorem MultigridLevel.storedNnz_def {R : Type*} [Zero R] (lvl : MultigridLevel R) :
    lvl.storedNnz =
      Matrix.nnz lvl.AffInv + Matrix.nnz lvl.Aff + Matrix.nnz lvl.Afc +
        Matrix.nnz lvl.Rop + Matrix.nnz lvl.Pop := rfl

/-- Complete `l_max = numInternalLevels + 1` level reduction multigrid hierarchy, storing
`numInternalLevels` fine/intermediate levels together with the coarsest operator `ACoarse`,
coarsest approximate inverse `ACoarseInv`, and coarse-solver iteration count `vCoarse`. -/
@[ext]
structure MultigridHierarchy (R : Type*) where
  /-- Number of internal (pre-coarsest) levels `l_max - 1`. -/
  numInternalLevels : ℕ
  /-- Internal multigrid levels indexed by `Fin numInternalLevels`. -/
  levels : Fin numInternalLevels → MultigridLevel R
  /-- Number of degrees of freedom on the coarsest grid `l_max`. -/
  nCoarse : ℕ
  /-- Coarsest-grid operator `A^{l_max}`. -/
  ACoarse : Matrix (Fin nCoarse) (Fin nCoarse) R
  /-- Approximate inverse `Ahat^{-1}` used by the coarsest-grid solver. -/
  ACoarseInv : Matrix (Fin nCoarse) (Fin nCoarse) R
  /-- Number of iterations `v_coarse` performed by the coarsest-grid solver. -/
  vCoarse : ℕ

/-- Number of degrees of freedom on level `l : Fin (h.numInternalLevels + 1)` of hierarchy `h`. -/
def MultigridHierarchy.levelDOFs {R : Type*} (h : MultigridHierarchy R)
    (l : Fin (h.numInternalLevels + 1)) : ℕ :=
  if hl : (l : ℕ) < h.numInternalLevels then (h.levels ⟨l, hl⟩).nDOFs else h.nCoarse

/-- Definitional formula for `MultigridHierarchy.levelDOFs`. -/
theorem MultigridHierarchy.levelDOFs_def {R : Type*} (h : MultigridHierarchy R)
    (l : Fin (h.numInternalLevels + 1)) :
    h.levelDOFs l =
      if hl : (l : ℕ) < h.numInternalLevels then (h.levels ⟨l, hl⟩).nDOFs else h.nCoarse := rfl

@[simp, grind =]
theorem MultigridHierarchy.levelDOFs_castSucc {R : Type*} (h : MultigridHierarchy R)
    (l : Fin h.numInternalLevels) :
    h.levelDOFs l.castSucc = (h.levels l).nDOFs := by
  rw [levelDOFs_def]
  split_ifs with hl
  · rfl
  · exact absurd l.isLt hl

@[simp, grind =]
theorem MultigridHierarchy.levelDOFs_last {R : Type*} (h : MultigridHierarchy R) :
    h.levelDOFs (Fin.last h.numInternalLevels) = h.nCoarse := by
  rw [levelDOFs_def]
  split_ifs with hl
  · exact absurd hl (by simp)
  · rfl

/-- Number of degrees of freedom on the finest (top) grid of `h`. -/
def MultigridHierarchy.topDOFs {R : Type*} (h : MultigridHierarchy R) : ℕ :=
  h.levelDOFs 0

/-- Definitional formula for `MultigridHierarchy.topDOFs`. -/
theorem MultigridHierarchy.topDOFs_def {R : Type*} (h : MultigridHierarchy R) :
    h.topDOFs = h.levelDOFs 0 := rfl

/-- Number of nonzeros in the system matrix `A^l` on level `l : Fin (h.numInternalLevels + 1)`. -/
noncomputable def MultigridHierarchy.levelMatrixNnz {R : Type*} [Zero R]
    (h : MultigridHierarchy R) (l : Fin (h.numInternalLevels + 1)) : ℕ :=
  if hl : (l : ℕ) < h.numInternalLevels then Matrix.nnz (h.levels ⟨l, hl⟩).A
  else Matrix.nnz h.ACoarse

/-- Definitional formula for `MultigridHierarchy.levelMatrixNnz`. -/
theorem MultigridHierarchy.levelMatrixNnz_def {R : Type*} [Zero R]
    (h : MultigridHierarchy R) (l : Fin (h.numInternalLevels + 1)) :
    h.levelMatrixNnz l =
      if hl : (l : ℕ) < h.numInternalLevels then Matrix.nnz (h.levels ⟨l, hl⟩).A
      else Matrix.nnz h.ACoarse := rfl

@[simp, grind =]
theorem MultigridHierarchy.levelMatrixNnz_castSucc {R : Type*} [Zero R]
    (h : MultigridHierarchy R) (l : Fin h.numInternalLevels) :
    h.levelMatrixNnz l.castSucc = Matrix.nnz (h.levels l).A := by
  rw [levelMatrixNnz_def]
  split_ifs with hl
  · rfl
  · exact absurd l.isLt hl

@[simp, grind =]
theorem MultigridHierarchy.levelMatrixNnz_last {R : Type*} [Zero R]
    (h : MultigridHierarchy R) :
    h.levelMatrixNnz (Fin.last h.numInternalLevels) = Matrix.nnz h.ACoarse := by
  rw [levelMatrixNnz_def]
  split_ifs with hl
  · exact absurd hl (by simp)
  · rfl

/-- Number of nonzeros in the top-grid operator `A^1` of `h`. -/
noncomputable def MultigridHierarchy.topMatrixNnz {R : Type*} [Zero R]
    (h : MultigridHierarchy R) : ℕ :=
  h.levelMatrixNnz 0

/-- Definitional formula for `MultigridHierarchy.topMatrixNnz`. -/
theorem MultigridHierarchy.topMatrixNnz_def {R : Type*} [Zero R]
    (h : MultigridHierarchy R) :
    h.topMatrixNnz = h.levelMatrixNnz 0 := rfl

/-- Grid complexity: total unknowns across all levels divided by top-grid unknowns. -/
noncomputable def MultigridHierarchy.gridComplexity {R : Type*} (h : MultigridHierarchy R) : ℝ :=
  ((∑ l : Fin (h.numInternalLevels + 1), h.levelDOFs l : ℕ) : ℝ) / (h.topDOFs : ℝ)

/-- Definitional formula for `MultigridHierarchy.gridComplexity`. -/
theorem MultigridHierarchy.gridComplexity_def {R : Type*} (h : MultigridHierarchy R) :
    h.gridComplexity =
      ((∑ l : Fin (h.numInternalLevels + 1), h.levelDOFs l : ℕ) : ℝ) / (h.topDOFs : ℝ) := rfl

/-- Operator complexity: total matrix nonzeros across all levels divided by top-grid nonzeros. -/
noncomputable def MultigridHierarchy.operatorComplexity {R : Type*} [Zero R]
    (h : MultigridHierarchy R) : ℝ :=
  ((∑ l : Fin (h.numInternalLevels + 1), h.levelMatrixNnz l : ℕ) : ℝ) / (h.topMatrixNnz : ℝ)

/-- Definitional formula for `MultigridHierarchy.operatorComplexity`. -/
theorem MultigridHierarchy.operatorComplexity_def {R : Type*} [Zero R]
    (h : MultigridHierarchy R) :
    h.operatorComplexity =
      ((∑ l : Fin (h.numInternalLevels + 1), h.levelMatrixNnz l : ℕ) : ℝ) /
        (h.topMatrixNnz : ℝ) := rfl

/-- Solve-phase storage complexity:
`(nnz(Ahat^{-1}^{l_max}) + min(v_coarse - 1, 1) * nnz(A^{l_max}) + ∑ storedNnz) / nnz(A^1)`. -/
noncomputable def MultigridHierarchy.storageComplexity {R : Type*} [Zero R]
    (h : MultigridHierarchy R) : ℝ :=
  ((Matrix.nnz h.ACoarseInv + min (h.vCoarse - 1) 1 * Matrix.nnz h.ACoarse +
    ∑ l : Fin h.numInternalLevels, (h.levels l).storedNnz : ℕ) : ℝ) / (h.topMatrixNnz : ℝ)

/-- Definitional formula for `MultigridHierarchy.storageComplexity`. -/
theorem MultigridHierarchy.storageComplexity_def {R : Type*} [Zero R]
    (h : MultigridHierarchy R) :
    h.storageComplexity =
      ((Matrix.nnz h.ACoarseInv + min (h.vCoarse - 1) 1 * Matrix.nnz h.ACoarse +
        ∑ l : Fin h.numInternalLevels, (h.levels l).storedNnz : ℕ) : ℝ) /
        (h.topMatrixNnz : ℝ) := rfl

/-- When the coarse solver performs a single iteration (`vCoarse = 1`), `min (vCoarse - 1) 1 = 0`,
so the coarsest-level matrix `ACoarse` is not stored during the solve phase. -/
theorem storageComplexity_vCoarse_one {R : Type*} [Zero R]
    (h : MultigridHierarchy R) (hv : h.vCoarse = 1) :
    h.storageComplexity =
      ((Matrix.nnz h.ACoarseInv +
        ∑ l : Fin h.numInternalLevels, (h.levels l).storedNnz : ℕ) : ℝ) /
        (h.topMatrixNnz : ℝ) := by
  rw [MultigridHierarchy.storageComplexity_def, hv]
  simp

/-- When the coarse solver performs two or more iterations (`2 ≤ vCoarse`),
`min (vCoarse - 1) 1 = 1`, so `ACoarse` is stored once for residual evaluation. -/
theorem storageComplexity_vCoarse_ge_two {R : Type*} [Zero R]
    (h : MultigridHierarchy R) (hv : 2 ≤ h.vCoarse) :
    h.storageComplexity =
      ((Matrix.nnz h.ACoarseInv + Matrix.nnz h.ACoarse +
        ∑ l : Fin h.numInternalLevels, (h.levels l).storedNnz : ℕ) : ℝ) /
        (h.topMatrixNnz : ℝ) := by
  have hmin : min (h.vCoarse - 1) 1 = 1 := by omega
  rw [MultigridHierarchy.storageComplexity_def, hmin, one_mul]

private lemma geom_sum_fin_identity (ρ : ℝ) :
    ∀ n : ℕ, (1 - ρ) * (∑ l : Fin n, ρ ^ (l : ℕ)) = 1 - ρ ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [geom_sum_fin_identity ρ n]
    ring

private lemma levelDOFs_le_mul_pow {R : Type*} (h : MultigridHierarchy R) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ)
    (hstep : ∀ l : Fin h.numInternalLevels,
      (h.levelDOFs l.succ : ℝ) ≤ ρ * (h.levelDOFs l.castSucc : ℝ)) :
    ∀ k : ℕ, (hk : k < h.numInternalLevels + 1) →
      (h.levelDOFs ⟨k, hk⟩ : ℝ) ≤ (h.topDOFs : ℝ) * ρ ^ k
  | 0, hk => by
    have h0 : (⟨0, hk⟩ : Fin (h.numInternalLevels + 1)) = 0 := Fin.ext rfl
    rw [h0, pow_zero, mul_one, MultigridHierarchy.topDOFs_def]
  | k + 1, hk => by
    have hk' : k < h.numInternalLevels := Nat.lt_of_succ_lt_succ hk
    have hk_prev : k < h.numInternalLevels + 1 := Nat.lt_succ_of_lt hk'
    have ih := levelDOFs_le_mul_pow h hρ0 hstep k hk_prev
    let l : Fin h.numInternalLevels := ⟨k, hk'⟩
    have hsucc : (⟨k + 1, hk⟩ : Fin (h.numInternalLevels + 1)) = l.succ := Fin.ext rfl
    have hcast : (⟨k, hk_prev⟩ : Fin (h.numInternalLevels + 1)) = l.castSucc := Fin.ext rfl
    rw [hsucc]
    calc
      (h.levelDOFs l.succ : ℝ)
        ≤ ρ * (h.levelDOFs l.castSucc : ℝ) := hstep l
      _ ≤ ρ * ((h.topDOFs : ℝ) * ρ ^ k) := mul_le_mul_of_nonneg_left (hcast ▸ ih) hρ0
      _ = (h.topDOFs : ℝ) * ρ ^ (k + 1) := by rw [pow_succ]; ring

/-- **Geometric grid-complexity bound**: if `0 < h.topDOFs` and consecutive level unknown counts
contract by at most `ρ ∈ [0, 1)`, then
`h.gridComplexity ≤ (1 - ρ ^ (h.numInternalLevels + 1)) / (1 - ρ)`. -/
theorem gridComplexity_le_geometric {R : Type*} (h : MultigridHierarchy R)
    (htop : 0 < h.topDOFs) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hstep : ∀ l : Fin h.numInternalLevels,
      (h.levelDOFs l.succ : ℝ) ≤ ρ * (h.levelDOFs l.castSucc : ℝ)) :
    h.gridComplexity ≤ (1 - ρ ^ (h.numInternalLevels + 1)) / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have htopR : (0 : ℝ) < (h.topDOFs : ℝ) := Nat.cast_pos.mpr htop
  have hsum_le :
      ((∑ l : Fin (h.numInternalLevels + 1), h.levelDOFs l : ℕ) : ℝ) ≤
        (h.topDOFs : ℝ) * (∑ l : Fin (h.numInternalLevels + 1), ρ ^ (l : ℕ)) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _hl ↦ ?_
    exact levelDOFs_le_mul_pow h hρ0 hstep l.1 l.2
  have hgeom :
      (∑ l : Fin (h.numInternalLevels + 1), ρ ^ (l : ℕ)) =
        (1 - ρ ^ (h.numInternalLevels + 1)) / (1 - ρ) :=
    (eq_div_iff h1ρ.ne').mpr (by rw [mul_comm]; exact geom_sum_fin_identity ρ _)
  rw [MultigridHierarchy.gridComplexity_def]
  calc
    ((∑ l : Fin (h.numInternalLevels + 1), h.levelDOFs l : ℕ) : ℝ) / (h.topDOFs : ℝ)
      ≤ ((h.topDOFs : ℝ) * (∑ l : Fin (h.numInternalLevels + 1), ρ ^ (l : ℕ))) /
          (h.topDOFs : ℝ) :=
        div_le_div_of_nonneg_right hsum_le htopR.le
    _ = ∑ l : Fin (h.numInternalLevels + 1), ρ ^ (l : ℕ) := by field_simp
    _ = (1 - ρ ^ (h.numInternalLevels + 1)) / (1 - ρ) := hgeom

/-- Strict asymptotic geometric grid-complexity bound `h.gridComplexity < 1 / (1 - ρ)` whenever
`0 < ρ < 1` and `0 < h.topDOFs`. -/
theorem gridComplexity_lt_geometric {R : Type*} (h : MultigridHierarchy R)
    (htop : 0 < h.topDOFs) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hstep : ∀ l : Fin h.numInternalLevels,
      (h.levelDOFs l.succ : ℝ) ≤ ρ * (h.levelDOFs l.castSucc : ℝ)) :
    h.gridComplexity < 1 / (1 - ρ) := by
  have hle := gridComplexity_le_geometric h htop hρ0.le hρ1 hstep
  have hpow : 0 < ρ ^ (h.numInternalLevels + 1) := pow_pos hρ0 _
  have hlt : (1 - ρ ^ (h.numInternalLevels + 1)) / (1 - ρ) < 1 / (1 - ρ) :=
    div_lt_div_of_pos_right (sub_lt_self 1 hpow) (sub_pos.mpr hρ1)
  exact hle.trans_lt hlt

/-- **Characteristic semi-coarsening grid-complexity bound**: for the characteristic hyperbolic
semi-coarsening rate `ρ = 1 / 2` with `0 < h.topDOFs`, `h.gridComplexity < 2`. -/
theorem gridComplexity_lt_two_of_half {R : Type*} (h : MultigridHierarchy R)
    (htop : 0 < h.topDOFs)
    (hstep : ∀ l : Fin h.numInternalLevels,
      (h.levelDOFs l.succ : ℝ) ≤ (1 / 2 : ℝ) * (h.levelDOFs l.castSucc : ℝ)) :
    h.gridComplexity < 2 := by
  have hlt := gridComplexity_lt_geometric h htop (by norm_num) (by norm_num) hstep
  have htwo : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
  rwa [htwo] at hlt

private lemma sum_nF_add_levelDOFs_last_le {R : Type*} (h : MultigridHierarchy R)
    (hcoarse : ∀ l : Fin h.numInternalLevels, h.levelDOFs l.succ ≤ (h.levels l).nC) :
    ∀ k : ℕ, (hk : k ≤ h.numInternalLevels) →
      (∑ l : Fin k, (h.levels ⟨l.1, lt_of_lt_of_le l.2 hk⟩).nF) +
        h.levelDOFs ⟨k, Nat.lt_succ_of_le hk⟩ ≤ h.topDOFs
  | 0, hk => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    have h0 : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (h.numInternalLevels + 1)) = 0 := Fin.ext rfl
    rw [h0, MultigridHierarchy.topDOFs_def]
  | k + 1, hk => by
    have hk' : k ≤ h.numInternalLevels := Nat.le_of_succ_le hk
    have ih := sum_nF_add_levelDOFs_last_le h hcoarse k hk'
    let l : Fin h.numInternalLevels := ⟨k, hk⟩
    have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (h.numInternalLevels + 1)) = l.succ :=
      Fin.ext rfl
    have hcast : (⟨k, Nat.lt_succ_of_le hk'⟩ : Fin (h.numInternalLevels + 1)) = l.castSucc :=
      Fin.ext rfl
    have hstep : (h.levels l).nF + h.levelDOFs l.succ ≤ h.levelDOFs l.castSucc := by
      rw [MultigridHierarchy.levelDOFs_castSucc, MultigridLevel.nDOFs_def]
      exact Nat.add_le_add_left (hcoarse l) _
    rw [Fin.sum_univ_castSucc, hsucc]
    have hsum_eq :
        (∑ x : Fin k, (h.levels ⟨x.castSucc.1, lt_of_lt_of_le x.castSucc.2 hk⟩).nF) =
          ∑ x : Fin k, (h.levels ⟨x.1, lt_of_lt_of_le x.2 hk'⟩).nF := rfl
    have hlast_eq :
        (h.levels ⟨(Fin.last k).1, lt_of_lt_of_le (Fin.last k).2 hk⟩).nF = (h.levels l).nF := rfl
    rw [hsum_eq, hlast_eq]
    rw [hcast] at ih
    omega

/-- **Unknown conservation across a multigrid hierarchy**: if each next level's unknowns are bounded
by the current level's C-points (`levelDOFs l.succ ≤ (levels l).nC`), then
`(∑ l, (levels l).nF) + nCoarse ≤ topDOFs`. -/
theorem sum_nF_add_nCoarse_le_topDOFs {R : Type*} (h : MultigridHierarchy R)
    (hcoarse : ∀ l : Fin h.numInternalLevels, h.levelDOFs l.succ ≤ (h.levels l).nC) :
    (∑ l : Fin h.numInternalLevels, (h.levels l).nF) + h.nCoarse ≤ h.topDOFs := by
  have hle := sum_nF_add_levelDOFs_last_le h hcoarse h.numInternalLevels le_rfl
  have hlast : (⟨h.numInternalLevels, Nat.lt_succ_self _⟩ : Fin (h.numInternalLevels + 1)) =
      Fin.last h.numInternalLevels := Fin.ext rfl
  rw [hlast, MultigridHierarchy.levelDOFs_last] at hle
  exact hle

/-- The total number of fine (F-point) unknowns across all internal levels is at most `topDOFs`. -/
theorem sum_nF_le_topDOFs {R : Type*} (h : MultigridHierarchy R)
    (hcoarse : ∀ l : Fin h.numInternalLevels, h.levelDOFs l.succ ≤ (h.levels l).nC) :
    (∑ l : Fin h.numInternalLevels, (h.levels l).nF) ≤ h.topDOFs :=
  Nat.le_of_add_right_le (sum_nF_add_nCoarse_le_topDOFs h hcoarse)

/-- **Level-independent internal storage bound under slow coarsening**: if on every internal level
`l`, `(h.levels l).storedNnz ≤ c * (h.levels l).nF` and `h.levelDOFs l.succ ≤ (h.levels l).nC`,
then the internal-level storage contribution to `h.storageComplexity` is bounded by
`(c * h.topDOFs : ℝ) / (h.topMatrixNnz : ℝ)`, independent of `h.numInternalLevels` and
`Matrix.nnz h.ACoarse`. -/
theorem storageComplexity_internal_le_of_fine_proportional {R : Type*} [Zero R]
    (h : MultigridHierarchy R) (c : ℕ)
    (hprop : ∀ l : Fin h.numInternalLevels, (h.levels l).storedNnz ≤ c * (h.levels l).nF)
    (hcoarse : ∀ l : Fin h.numInternalLevels, h.levelDOFs l.succ ≤ (h.levels l).nC) :
    ((∑ l : Fin h.numInternalLevels, (h.levels l).storedNnz : ℕ) : ℝ) / (h.topMatrixNnz : ℝ) ≤
      ((c * h.topDOFs : ℕ) : ℝ) / (h.topMatrixNnz : ℝ) := by
  have hsumN : (∑ l : Fin h.numInternalLevels, (h.levels l).storedNnz) ≤ c * h.topDOFs := by
    calc
      ∑ l : Fin h.numInternalLevels, (h.levels l).storedNnz
        ≤ ∑ l : Fin h.numInternalLevels, c * (h.levels l).nF :=
          Finset.sum_le_sum fun l _hl ↦ hprop l
      _ = c * ∑ l : Fin h.numInternalLevels, (h.levels l).nF := (Finset.mul_sum _ _ _).symm
      _ ≤ c * h.topDOFs := Nat.mul_le_mul_left c (sum_nF_le_topDOFs h hcoarse)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hsumN) (Nat.cast_nonneg _)

/-- Full solve-phase storage complexity bound when internal-level storage is proportional to fine
unknowns: `h.storageComplexity` is bounded independently of `h.numInternalLevels`. -/
theorem storageComplexity_le_of_fine_proportional {R : Type*} [Zero R]
    (h : MultigridHierarchy R) (c : ℕ)
    (hprop : ∀ l : Fin h.numInternalLevels, (h.levels l).storedNnz ≤ c * (h.levels l).nF)
    (hcoarse : ∀ l : Fin h.numInternalLevels, h.levelDOFs l.succ ≤ (h.levels l).nC) :
    h.storageComplexity ≤
      ((Matrix.nnz h.ACoarseInv + min (h.vCoarse - 1) 1 * Matrix.nnz h.ACoarse +
        c * h.topDOFs : ℕ) : ℝ) / (h.topMatrixNnz : ℝ) := by
  have hsumN : (∑ l : Fin h.numInternalLevels, (h.levels l).storedNnz) ≤ c * h.topDOFs := by
    calc
      ∑ l : Fin h.numInternalLevels, (h.levels l).storedNnz
        ≤ ∑ l : Fin h.numInternalLevels, c * (h.levels l).nF :=
          Finset.sum_le_sum fun l _hl ↦ hprop l
      _ = c * ∑ l : Fin h.numInternalLevels, (h.levels l).nF := (Finset.mul_sum _ _ _).symm
      _ ≤ c * h.topDOFs := Nat.mul_le_mul_left c (sum_nF_le_topDOFs h hcoarse)
  rw [MultigridHierarchy.storageComplexity_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_left hsumN _))
    (Nat.cast_nonneg _)

end ComplexityMetrics

/-! ### 2. Parallel MPI Rank Partitioning and Interlaced Rank Halving -/

section ParallelPartitioning

/-- Number of rank-local nonzero entries `(i, j)` of `A` with `rank i = p` and `rank j = p`. -/
noncomputable def localNnz {V R : Type*} [Fintype V] [Zero R]
    (A : Matrix V V R) {P : ℕ} (rank : V → Fin P) (p : Fin P) : ℕ := by
  classical
  exact ((Finset.univ : Finset (V × V)).filter
    (fun x ↦ A x.1 x.2 ≠ 0 ∧ rank x.1 = p ∧ rank x.2 = p)).card

/-- Definitional formula for `localNnz`. -/
theorem localNnz_def {V R : Type*} [Fintype V] [Zero R]
    (A : Matrix V V R) {P : ℕ} (rank : V → Fin P) (p : Fin P) :
    localNnz A rank p = by
      classical
      exact ((Finset.univ : Finset (V × V)).filter
        (fun x ↦ A x.1 x.2 ≠ 0 ∧ rank x.1 = p ∧ rank x.2 = p)).card := rfl

/-- Number of non-local (off-rank) nonzero entries `(i, j)` of `A` owned by rank `p`
(`rank i = p` and `rank j ≠ p`). -/
noncomputable def nonlocalNnz {V R : Type*} [Fintype V] [Zero R]
    (A : Matrix V V R) {P : ℕ} (rank : V → Fin P) (p : Fin P) : ℕ := by
  classical
  exact ((Finset.univ : Finset (V × V)).filter
    (fun x ↦ A x.1 x.2 ≠ 0 ∧ rank x.1 = p ∧ rank x.2 ≠ p)).card

/-- Definitional formula for `nonlocalNnz`. -/
theorem nonlocalNnz_def {V R : Type*} [Fintype V] [Zero R]
    (A : Matrix V V R) {P : ℕ} (rank : V → Fin P) (p : Fin P) :
    nonlocalNnz A rank p = by
      classical
      exact ((Finset.univ : Finset (V × V)).filter
        (fun x ↦ A x.1 x.2 ≠ 0 ∧ rank x.1 = p ∧ rank x.2 ≠ p)).card := rfl

private lemma matrix_nnz_eq_card_filter {V R : Type*} [Fintype V] [Zero R]
    (A : Matrix V V R) :
    Matrix.nnz A = by
      classical
      exact ((Finset.univ : Finset (V × V)).filter (fun x ↦ A x.1 x.2 ≠ 0)).card := by
  classical
  rw [Matrix.nnz_def, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨i, j⟩
  simp [Matrix.mem_supportPattern_iff]

private lemma sum_rank_filter_card {V : Type*} [Fintype V] {P : ℕ} (rank : V → Fin P)
    (Q : V × V → Prop) [DecidablePred Q] :
    (∑ p : Fin P, ((Finset.univ : Finset (V × V)).filter (fun x ↦ rank x.1 = p ∧ Q x)).card) =
      ((Finset.univ : Finset (V × V)).filter Q).card := by
  classical
  let T : Finset (V × V) := Finset.univ.filter Q
  have hpart : T = Finset.univ.biUnion (fun p : Fin P ↦ T.filter (fun x ↦ rank x.1 = p)) := by
    ext x
    simp [T]
  have hdisj : ∀ p₁ ∈ (Finset.univ : Finset (Fin P)),
      ∀ p₂ ∈ (Finset.univ : Finset (Fin P)), p₁ ≠ p₂ →
        Disjoint (T.filter (fun x ↦ rank x.1 = p₁)) (T.filter (fun x ↦ rank x.1 = p₂)) := by
    intro p₁ _hp₁ p₂ _hp₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  change (∑ p : Fin P, ((Finset.univ : Finset (V × V)).filter
    (fun x ↦ rank x.1 = p ∧ Q x)).card) = T.card
  conv_rhs => rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun p _hp ↦ ?_
  congr 1
  ext x
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- Total local nonzeros across all ranks equal the count of nonzero entries `(i, j)` with
`rank i = rank j`. -/
theorem sum_localNnz_eq {V R : Type*} [Fintype V] [Zero R]
    (A : Matrix V V R) {P : ℕ} (rank : V → Fin P) :
    (∑ p : Fin P, localNnz A rank p) = by
      classical
      exact ((Finset.univ : Finset (V × V)).filter
        (fun x ↦ A x.1 x.2 ≠ 0 ∧ rank x.1 = rank x.2)).card := by
  classical
  have hcongr : ∀ p : Fin P,
      localNnz A rank p =
        ((Finset.univ : Finset (V × V)).filter
          (fun x ↦ rank x.1 = p ∧ (A x.1 x.2 ≠ 0 ∧ rank x.1 = rank x.2))).card := by
    intro p
    rw [localNnz_def]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hA, h1, h2⟩; exact ⟨h1, hA, h1.trans h2.symm⟩
    · rintro ⟨h1, hA, h12⟩; exact ⟨hA, h1, h12.symm.trans h1⟩
  simp_rw [hcongr]
  exact sum_rank_filter_card rank (fun x ↦ A x.1 x.2 ≠ 0 ∧ rank x.1 = rank x.2)

/-- Total non-local nonzeros across all ranks equal the count of nonzero entries `(i, j)` with
`rank i ≠ rank j`. -/
theorem sum_nonlocalNnz_eq {V R : Type*} [Fintype V] [Zero R]
    (A : Matrix V V R) {P : ℕ} (rank : V → Fin P) :
    (∑ p : Fin P, nonlocalNnz A rank p) = by
      classical
      exact ((Finset.univ : Finset (V × V)).filter
        (fun x ↦ A x.1 x.2 ≠ 0 ∧ rank x.1 ≠ rank x.2)).card := by
  classical
  have hcongr : ∀ p : Fin P,
      nonlocalNnz A rank p =
        ((Finset.univ : Finset (V × V)).filter
          (fun x ↦ rank x.1 = p ∧ (A x.1 x.2 ≠ 0 ∧ rank x.1 ≠ rank x.2))).card := by
    intro p
    rw [nonlocalNnz_def]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hA, h1, h2⟩; exact ⟨h1, hA, fun h12 ↦ h2 (h12.symm.trans h1)⟩
    · rintro ⟨h1, hA, h12⟩; exact ⟨hA, h1, fun h2 ↦ h12 (h1.trans h2.symm)⟩
  simp_rw [hcongr]
  exact sum_rank_filter_card rank (fun x ↦ A x.1 x.2 ≠ 0 ∧ rank x.1 ≠ rank x.2)

/-- **Nonzero conservation under MPI rank partitioning**: the sum of rank-local nonzeros and
non-local nonzeros across all `P` ranks equals `Matrix.nnz A`. -/
theorem sum_localNnz_add_nonlocalNnz_eq_nnz {V R : Type*} [Fintype V] [Zero R]
    (A : Matrix V V R) {P : ℕ} (rank : V → Fin P) :
    (∑ p : Fin P, localNnz A rank p) + (∑ p : Fin P, nonlocalNnz A rank p) = Matrix.nnz A := by
  classical
  rw [sum_localNnz_eq, sum_nonlocalNnz_eq, matrix_nnz_eq_card_filter]
  let S : Finset (V × V) := Finset.univ.filter (fun x ↦ A x.1 x.2 ≠ 0)
  have h1 :
      ((Finset.univ : Finset (V × V)).filter
        (fun x ↦ A x.1 x.2 ≠ 0 ∧ rank x.1 = rank x.2)).card =
        (S.filter (fun x ↦ rank x.1 = rank x.2)).card := by
    congr 1; ext x; simp [S, and_comm]
  have h2 :
      ((Finset.univ : Finset (V × V)).filter
        (fun x ↦ A x.1 x.2 ≠ 0 ∧ rank x.1 ≠ rank x.2)).card =
        (S.filter (fun x ↦ ¬ (rank x.1 = rank x.2))).card := by
    congr 1; ext x; simp [S, and_comm]
  rw [h1, h2]
  simpa [S] using
    (Finset.card_filter_add_card_filter_not (s := S) fun x : V × V ↦ rank x.1 = rank x.2)

/-- Interlaced rank-halving map `r ↦ r / 2` collapsing pairs of consecutive ranks
`(2 * q, 2 * q + 1)` onto active rank `q : Fin K`. -/
def interlacedRankHalve {K : ℕ} (r : Fin (2 * K)) : Fin K :=
  ⟨r.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩

/-- Definitional formula for `interlacedRankHalve`. -/
theorem interlacedRankHalve_def {K : ℕ} (r : Fin (2 * K)) :
    interlacedRankHalve r = ⟨r.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩ := rfl

@[simp, grind =]
theorem interlacedRankHalve_val {K : ℕ} (r : Fin (2 * K)) :
    (interlacedRankHalve r : ℕ) = (r : ℕ) / 2 := rfl

/-- **Per-node active-rank balance under interlaced halving**: when `2 * M` MPI ranks reside on
each of `N` compute nodes (with node index `r.1 / (2 * M)`), every node `node : Fin N` hosts
exactly `M` even-indexed active ranks (`r.1 % 2 = 0`). -/
theorem interlacedRankHalve_perNode_card (N M : ℕ) (node : Fin N) :
    ((Finset.univ : Finset (Fin (2 * (N * M)))).filter
      (fun r ↦ r.1 % 2 = 0 ∧ r.1 / (2 * M) = node.1)).card = M := by
  let S : Finset (Fin (2 * (N * M))) :=
    Finset.univ.filter (fun r ↦ r.1 % 2 = 0 ∧ r.1 / (2 * M) = node.1)
  change S.card = M
  have hcard : S.card = (Finset.univ : Finset (Fin M)).card := by
    refine (Finset.card_bij
      (fun (j : Fin M) _hj ↦
        (⟨2 * (node.1 * M + j.1), by nlinarith [node.2, j.2]⟩ : Fin (2 * (N * M))))
      ?_ ?_ ?_).symm
    · intro j _hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hjM : j.1 < M := j.2
      refine ⟨Nat.mul_mod_right 2 _, ?_⟩
      have hMpos : 0 < 2 * M := by omega
      have hmul : 2 * (node.1 * M + j.1) = 2 * M * node.1 + 2 * j.1 := by ring
      rw [hmul, Nat.mul_add_div hMpos, Nat.div_eq_of_lt (by omega : 2 * j.1 < 2 * M), add_zero]
    · intro j₁ _hj₁ j₂ _hj₂ hEq
      have hval := congrArg Fin.val hEq
      dsimp only at hval
      exact Fin.ext (by omega)
    · intro r hr
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rcases hr with ⟨hr2, hrdiv⟩
      have hMpos : 0 < M := by
        by_contra hle
        have hM0 : M = 0 := by omega
        subst hM0
        exact Nat.not_lt_zero r.1 (by simpa using r.2)
      have h2Mpos : 0 < 2 * M := by omega
      have hdivmod : 2 * M * (r.1 / (2 * M)) + r.1 % (2 * M) = r.1 := Nat.div_add_mod r.1 (2 * M)
      rw [hrdiv] at hdivmod
      have hmodlt : r.1 % (2 * M) < 2 * M := Nat.mod_lt r.1 h2Mpos
      have hmul2 : (2 * M * node.1) % 2 = 0 := by
        rw [show 2 * M * node.1 = 2 * (M * node.1) by ring]
        exact Nat.mul_mod_right 2 _
      have hmod2 : (r.1 % (2 * M)) % 2 = 0 := by omega
      have hmod_eq : 2 * ((r.1 % (2 * M)) / 2) = r.1 % (2 * M) := by omega
      refine ⟨⟨(r.1 % (2 * M)) / 2, by omega⟩, Finset.mem_univ _, ?_⟩
      refine Fin.ext ?_
      calc
        2 * (node.1 * M + (r.1 % (2 * M)) / 2)
          = 2 * M * node.1 + 2 * ((r.1 % (2 * M)) / 2) := by ring
        _ = 2 * M * node.1 + r.1 % (2 * M) := by rw [hmod_eq]
        _ = r.1 := hdivmod
  simpa using hcard

/-- **Monotonicity of non-local nonzeros under interlaced rank halving**: coarsening a `2 * K`-rank
partition via `interlacedRankHalve ∘ rank` never increases total non-local nonzeros. -/
theorem sum_nonlocalNnz_interlacedRankHalve_le {V R : Type*} [Fintype V] [Zero R]
    (A : Matrix V V R) {K : ℕ} (rank : V → Fin (2 * K)) :
    (∑ q : Fin K, nonlocalNnz A (interlacedRankHalve ∘ rank) q) ≤
      ∑ r : Fin (2 * K), nonlocalNnz A rank r := by
  classical
  rw [sum_nonlocalNnz_eq, sum_nonlocalNnz_eq]
  refine Finset.card_le_card fun x hx ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, Function.comp_apply, ne_eq, true_and] at hx ⊢
  exact ⟨hx.1, fun hEq ↦ hx.2 (congrArg interlacedRankHalve hEq)⟩

/-- **Strict communication reduction under interlaced rank halving**: whenever at least one nonzero
entry `A i j ≠ 0` connects paired ranks `2 * q` and `2 * q + 1`, interlaced rank halving strictly
decreases total non-local nonzeros. -/
theorem sum_nonlocalNnz_interlacedRankHalve_lt {V R : Type*} [Fintype V] [Zero R]
    (A : Matrix V V R) {K : ℕ} (rank : V → Fin (2 * K))
    (hpair : ∃ (i j : V) (q : Fin K), A i j ≠ 0 ∧
      (((rank i).1 = 2 * q.1 ∧ (rank j).1 = 2 * q.1 + 1) ∨
       ((rank i).1 = 2 * q.1 + 1 ∧ (rank j).1 = 2 * q.1))) :
    (∑ q : Fin K, nonlocalNnz A (interlacedRankHalve ∘ rank) q) <
      ∑ r : Fin (2 * K), nonlocalNnz A rank r := by
  classical
  rw [sum_nonlocalNnz_eq, sum_nonlocalNnz_eq]
  obtain ⟨i, j, q, hAij, hcases⟩ := hpair
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨(i, j), ?_, ?_⟩)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, Function.comp_apply, ne_eq, true_and] at hx ⊢
    exact ⟨hx.1, fun hEq ↦ hx.2 (congrArg interlacedRankHalve hEq)⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, ne_eq, true_and]
    refine ⟨hAij, fun hEq ↦ ?_⟩
    have hval := congrArg Fin.val hEq
    omega
  · simp only [Finset.mem_filter, Finset.mem_univ, Function.comp_apply, ne_eq, true_and, not_and,
      not_not]
    intro _hA
    ext
    simp only [interlacedRankHalve_val]
    omega

end ParallelPartitioning

/-! ### 3. Work Units, Grind Times, and Scaling Efficiency Identities -/

noncomputable section ScalingAnalysis

/-- Work units (`WUs`): total solver FLOPs scaled by the FLOPs of one top-grid matvec. -/
def workUnits (totalFlops topMatvecFlops : ℝ) : ℝ :=
  totalFlops / topMatvecFlops

/-- Definitional formula for `workUnits`. -/
theorem workUnits_def (totalFlops topMatvecFlops : ℝ) :
    workUnits totalFlops topMatvecFlops = totalFlops / topMatvecFlops := rfl

/-- Work-unit ratio (`WU ratio`): observed solve time divided by `(wus * topMatvecTime)`. -/
def wuRatio (solveTime wus topMatvecTime : ℝ) : ℝ :=
  (solveTime / wus) / topMatvecTime

/-- Definitional formula for `wuRatio`. -/
theorem wuRatio_def (solveTime wus topMatvecTime : ℝ) :
    wuRatio solveTime wus topMatvecTime = (solveTime / wus) / topMatvecTime := rfl

/-- When observed solve time equals `wus * topMatvecTime` (zero lower-grid communication overhead),
`wuRatio = 1`. -/
theorem wuRatio_eq_one_of_ideal {solveTime wus topMatvecTime : ℝ}
    (hwus : 0 < wus) (htop : 0 < topMatvecTime) (hideal : solveTime = wus * topMatvecTime) :
    wuRatio solveTime wus topMatvecTime = 1 := by
  rw [wuRatio_def, hideal]
  field_simp

/-- Continuous-DOF grind time (`C-Grind time`): `(solveTime / nCDOFs) / iters`. -/
def cGrindTime (solveTime : ℝ) (nCDOFs iters : ℕ) : ℝ :=
  (solveTime / (nCDOFs : ℝ)) / (iters : ℝ)

/-- Definitional formula for `cGrindTime`. -/
theorem cGrindTime_def (solveTime : ℝ) (nCDOFs iters : ℕ) :
    cGrindTime solveTime nCDOFs iters = (solveTime / (nCDOFs : ℝ)) / (iters : ℝ) := rfl

/-- Discontinuous-DOF grind time (`D-Grind time`): `(solveTime / nDDOFs) / iters`. -/
def dGrindTime (solveTime : ℝ) (nDDOFs iters : ℕ) : ℝ :=
  (solveTime / (nDDOFs : ℝ)) / (iters : ℝ)

/-- Definitional formula for `dGrindTime`. -/
theorem dGrindTime_def (solveTime : ℝ) (nDDOFs iters : ℕ) :
    dGrindTime solveTime nDDOFs iters = (solveTime / (nDDOFs : ℝ)) / (iters : ℝ) := rfl

/-- Strong scaling efficiency comparing `nodesP` nodes (`solveTimeP`) against baseline `nodes0`
nodes (`solveTime0`): `((nodes0 : ℝ) * solveTime0) / ((nodesP : ℝ) * solveTimeP)`. -/
def strongScalingEfficiency (nodes0 : ℕ) (solveTime0 : ℝ) (nodesP : ℕ) (solveTimeP : ℝ) : ℝ :=
  ((nodes0 : ℝ) * solveTime0) / ((nodesP : ℝ) * solveTimeP)

/-- Definitional formula for `strongScalingEfficiency`. -/
theorem strongScalingEfficiency_def (nodes0 : ℕ) (solveTime0 : ℝ)
    (nodesP : ℕ) (solveTimeP : ℝ) :
    strongScalingEfficiency nodes0 solveTime0 nodesP solveTimeP =
      ((nodes0 : ℝ) * solveTime0) / ((nodesP : ℝ) * solveTimeP) := rfl

/-- Weak scaling efficiency comparing `solveTimeP` against baseline `solveTime0`:
`solveTime0 / solveTimeP`. -/
def weakScalingEfficiency (solveTime0 solveTimeP : ℝ) : ℝ :=
  solveTime0 / solveTimeP

/-- Definitional formula for `weakScalingEfficiency`. -/
theorem weakScalingEfficiency_def (solveTime0 solveTimeP : ℝ) :
    weakScalingEfficiency solveTime0 solveTimeP = solveTime0 / solveTimeP := rfl

/-- **C-Grind to D-Grind conversion identity**: when `0 < nCDOFs`, `0 < nDDOFs`, and `0 < iters`,
`cGrindTime solveTime nCDOFs iters = dGrindTime solveTime nDDOFs iters * (nDDOFs / nCDOFs)`. -/
theorem cGrindTime_eq_dGrindTime_mul_ratio (solveTime : ℝ) {nCDOFs nDDOFs iters : ℕ}
    (hc : 0 < nCDOFs) (hd : 0 < nDDOFs) (hi : 0 < iters) :
    cGrindTime solveTime nCDOFs iters =
      dGrindTime solveTime nDDOFs iters * ((nDDOFs : ℝ) / (nCDOFs : ℝ)) := by
  have hcR : (0 : ℝ) < nCDOFs := Nat.cast_pos.mpr hc
  have hdR : (0 : ℝ) < nDDOFs := Nat.cast_pos.mpr hd
  have hiR : (0 : ℝ) < iters := Nat.cast_pos.mpr hi
  rw [cGrindTime_def, dGrindTime_def]
  field_simp

/-- **Weak scaling decomposition into iteration count and time per iteration**: when
`0 < solveTimeP`, `0 < iters0`, and `0 < itersP`, weak scaling efficiency factors as the product of
algorithmic iteration scaling `iters0 / itersP` and per-iteration wall-time scaling
`(solveTime0 / iters0) / (solveTimeP / itersP)`. -/
theorem weakScalingEfficiency_eq_iter_mul_timePerIter (solveTime0 : ℝ) {solveTimeP : ℝ}
    (htP : 0 < solveTimeP) {iters0 itersP : ℕ} (hi0 : 0 < iters0) (hiP : 0 < itersP) :
    weakScalingEfficiency solveTime0 solveTimeP =
      ((iters0 : ℝ) / (itersP : ℝ)) *
        ((solveTime0 / (iters0 : ℝ)) / (solveTimeP / (itersP : ℝ))) := by
  have hi0R : (0 : ℝ) < iters0 := Nat.cast_pos.mpr hi0
  have hiPR : (0 : ℝ) < itersP := Nat.cast_pos.mpr hiP
  rw [weakScalingEfficiency_def]
  field_simp

/-- **Ideal strong scaling efficiency**: when `solveTimeP = (nodes0 / nodesP) * solveTime0` with
`0 < nodes0`, `0 < nodesP`, and `solveTime0 ≠ 0`, `strongScalingEfficiency = 1`. -/
theorem strongScalingEfficiency_ideal {nodes0 nodesP : ℕ} (hn0 : 0 < nodes0) (hnP : 0 < nodesP)
    {solveTime0 solveTimeP : ℝ} (ht0 : solveTime0 ≠ 0)
    (hideal : solveTimeP = ((nodes0 : ℝ) / (nodesP : ℝ)) * solveTime0) :
    strongScalingEfficiency nodes0 solveTime0 nodesP solveTimeP = 1 := by
  have hn0R : (0 : ℝ) < nodes0 := Nat.cast_pos.mpr hn0
  have hnPR : (0 : ℝ) < nodesP := Nat.cast_pos.mpr hnP
  rw [strongScalingEfficiency_def, hideal]
  field_simp

end ScalingAnalysis

/-! ### 4. End-to-End Intended-Domain Instantiation Witness -/

noncomputable section EndToEndWitness

/-- Opposite-direction (`Ω = -1`) 1D stabilized CG/DG advection-reaction SGS discretisation on
`Fin 3` and `Fin 2` over `ℝ`, obtained by reversing the spatial mesh orientation of
`sgsAdvectionWitness`. -/
def sgsBackwardAdvectionWitness : SgsDiscretisation (Fin 3) (Fin 2) ℝ where
  A := sgsAdvectionWitness.A.submatrix Fin.rev Fin.rev
  B := sgsAdvectionWitness.B.submatrix Fin.rev Fin.rev
  C := sgsAdvectionWitness.C.submatrix Fin.rev Fin.rev
  Dhat := sgsAdvectionWitness.Dhat.submatrix Fin.rev Fin.rev

private lemma sgsBackwardAdvectionWitness_Dhat_eq :
    sgsBackwardAdvectionWitness.Dhat = !![3 / 2, 0; 0, 3 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The element-local DG block `Dhat` of `sgsBackwardAdvectionWitness` is invertible. -/
theorem sgsBackwardAdvectionWitness_isUnit_Dhat : IsUnit sgsBackwardAdvectionWitness.Dhat := by
  rw [sgsBackwardAdvectionWitness_Dhat_eq]
  exact sgsAdvectionWitness_isUnit_Dhat

private lemma sgsBackwardAdvectionWitness_Dhat_inv :
    sgsBackwardAdvectionWitness.Dhat⁻¹ = !![2 / 3, 0; 0, 2 / 3] := by
  have hdet : IsUnit sgsBackwardAdvectionWitness.Dhat.det :=
    (Matrix.isUnit_iff_isUnit_det _).1 sgsBackwardAdvectionWitness_isUnit_Dhat
  have hmul : sgsBackwardAdvectionWitness.Dhat * !![2 / 3, 0; 0, 2 / 3] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sgsBackwardAdvectionWitness_Dhat_eq, Matrix.mul_apply]
  calc
    sgsBackwardAdvectionWitness.Dhat⁻¹
      = sgsBackwardAdvectionWitness.Dhat⁻¹ *
          (sgsBackwardAdvectionWitness.Dhat * !![2 / 3, 0; 0, 2 / 3]) := by
        rw [hmul, Matrix.mul_one]
    _ = !![2 / 3, 0; 0, 2 / 3] := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Explicit entrywise Schur-complement operator of `sgsBackwardAdvectionWitness`. -/
theorem sgsBackwardAdvectionWitness_schurOperator :
    sgsBackwardAdvectionWitness.schurOperator =
      !![11 / 24, -7 / 24, 0; -11 / 24, 3 / 4, -7 / 24; 0, -11 / 24, 31 / 24] := by
  have hA : sgsAdvectionWitness.A =
      !![2 / 3, 7 / 12, 0; -5 / 12, 1 / 3, 7 / 12; 0, -5 / 12, 2 / 3] := rfl
  have hB : sgsAdvectionWitness.B = !![5 / 4, 0; 1 / 4, 5 / 4; 0, 1 / 4] := rfl
  have hC : sgsAdvectionWitness.C = !![-3 / 4, 5 / 4, 0; 0, -3 / 4, 5 / 4] := rfl
  change sgsSchurOperator sgsBackwardAdvectionWitness.A sgsBackwardAdvectionWitness.B
    sgsBackwardAdvectionWitness.C sgsBackwardAdvectionWitness.Dhat = _
  rw [sgsSchurOperator_def, Matrix.genSchurComplement₂₂_def, sgsBackwardAdvectionWitness_Dhat_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [sgsBackwardAdvectionWitness, hA, hB, hC, Matrix.submatrix_apply,
      Fin.rev, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> norm_num

/-- Two-angle (`Ω = ±1`) stabilized CG/DG SGS advection discretisation on `(Fin 2 × Fin 3)` CG
and `(Fin 2 × Fin 2)` DG unknowns built via `SgsDiscretisation.angularBlock`. -/
def endToEndSgs : SgsDiscretisation (Fin 2 × Fin 3) (Fin 2 × Fin 2) ℝ :=
  SgsDiscretisation.angularBlock fun g : Fin 2 ↦
    if g = 0 then sgsAdvectionWitness else sgsBackwardAdvectionWitness

/-- Definitional formula for `endToEndSgs`. -/
theorem endToEndSgs_def :
    endToEndSgs =
      SgsDiscretisation.angularBlock fun g : Fin 2 ↦
        if g = 0 then sgsAdvectionWitness else sgsBackwardAdvectionWitness := rfl

/-- Schur-complement streaming/removal operator `S` of `endToEndSgs`. -/
def endToEndSchur : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ :=
  endToEndSgs.schurOperator

/-- Definitional formula for `endToEndSchur`. -/
theorem endToEndSchur_def : endToEndSchur = endToEndSgs.schurOperator := rfl

private def endToEndSchurBlocks (g : Fin 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  if g = 0 then !![31 / 24, -11 / 24, 0; -7 / 24, 3 / 4, -11 / 24; 0, -7 / 24, 11 / 24]
  else !![11 / 24, -7 / 24, 0; -11 / 24, 3 / 4, -7 / 24; 0, -11 / 24, 31 / 24]

private lemma endToEndSchur_eq_angularBlock :
    endToEndSchur = angularBlockMatrix endToEndSchurBlocks := by
  let disc : Fin 2 → SgsDiscretisation (Fin 3) (Fin 2) ℝ :=
    fun g ↦ if g = 0 then sgsAdvectionWitness else sgsBackwardAdvectionWitness
  change sgsSchurOperator (angularBlockMatrix fun g ↦ (disc g).A)
    (angularBlockMatrix fun g ↦ (disc g).B) (angularBlockMatrix fun g ↦ (disc g).C)
    (angularBlockMatrix fun g ↦ (disc g).Dhat) = angularBlockMatrix endToEndSchurBlocks
  have hDhat : ∀ g : Fin 2, IsUnit (disc g).Dhat := by
    intro g
    fin_cases g
    · exact sgsAdvectionWitness_isUnit_Dhat
    · exact sgsBackwardAdvectionWitness_isUnit_Dhat
  rw [sgsSchurOperator_angularBlock _ _ _ _ hDhat]
  congr 1
  ext g i j
  fin_cases g
  · simpa [disc, endToEndSchurBlocks] using congr_fun₂ sgsAdvectionWitness_schurOperator i j
  · have hback :
        sgsSchurOperator sgsBackwardAdvectionWitness.A sgsBackwardAdvectionWitness.B
          sgsBackwardAdvectionWitness.C sgsBackwardAdvectionWitness.Dhat =
          !![11 / 24, -7 / 24, 0; -11 / 24, 3 / 4, -7 / 24; 0, -11 / 24, 31 / 24] :=
      sgsBackwardAdvectionWitness_schurOperator
    simpa [disc, endToEndSchurBlocks] using congr_fun₂ hback i j

private lemma offDiagMaxNorm_prod_eq_of_le (A : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ)
    (x : Fin 2 × Fin 3) (M : ℝ)
    (hle : ∀ y ≠ x, ‖A x y‖ ≤ M) (hex : ∃ y ≠ x, ‖A x y‖ = M) :
    offDiagMaxNorm A x = M := by
  obtain ⟨y₀, hy₀, hmax⟩ := hex
  have hne : (Finset.univ.erase x).Nonempty := ⟨y₀, Finset.mem_erase.mpr ⟨hy₀, Finset.mem_univ y₀⟩⟩
  rw [offDiagMaxNorm_def]
  split_ifs
  refine le_antisymm (Finset.sup'_le _ _ fun y hy ↦ hle y (Finset.mem_erase.mp hy).1) ?_
  exact hmax ▸ Finset.le_sup' (fun y ↦ ‖A x y‖) (Finset.mem_erase.mpr ⟨hy₀, Finset.mem_univ y₀⟩)

private lemma strongDepSet_endToEndSchur (g : Fin 2) (i : Fin 3) :
    strongDepSet endToEndSchur (1 / 2) (g, i) =
      (![{(g, 1)}, {(g, 0), (g, 2)}, {(g, 1)}] : Fin 3 → Finset (Fin 2 × Fin 3)) i := by
  have hoff : offDiagMaxNorm endToEndSchur (g, i) =
      (if g = 0 then ![11 / 24, 11 / 24, 7 / 24] else ![7 / 24, 11 / 24, 11 / 24]) i := by
    rw [endToEndSchur_eq_angularBlock]
    fin_cases g <;> fin_cases i <;> dsimp
    · refine offDiagMaxNorm_prod_eq_of_le (angularBlockMatrix endToEndSchurBlocks) (0, 0)
        (11 / 24) (fun y hy ↦ ?_)
        ⟨(0, 1), by decide, by simp [endToEndSchurBlocks]⟩
      rcases y with ⟨gy, iy⟩
      fin_cases gy <;> fin_cases iy <;> simp [endToEndSchurBlocks] at hy ⊢ <;> norm_num
    · refine offDiagMaxNorm_prod_eq_of_le (angularBlockMatrix endToEndSchurBlocks) (0, 1)
        (11 / 24) (fun y hy ↦ ?_)
        ⟨(0, 2), by decide, by simp [endToEndSchurBlocks]⟩
      rcases y with ⟨gy, iy⟩
      fin_cases gy <;> fin_cases iy <;> simp [endToEndSchurBlocks] at hy ⊢ <;> norm_num
    · refine offDiagMaxNorm_prod_eq_of_le (angularBlockMatrix endToEndSchurBlocks) (0, 2)
        (7 / 24) (fun y hy ↦ ?_)
        ⟨(0, 1), by decide, by simp [endToEndSchurBlocks]⟩
      rcases y with ⟨gy, iy⟩
      fin_cases gy <;> fin_cases iy <;> simp [endToEndSchurBlocks] at hy ⊢ <;> norm_num
    · refine offDiagMaxNorm_prod_eq_of_le (angularBlockMatrix endToEndSchurBlocks) (1, 0)
        (7 / 24) (fun y hy ↦ ?_)
        ⟨(1, 1), by decide, by simp [endToEndSchurBlocks]⟩
      rcases y with ⟨gy, iy⟩
      fin_cases gy <;> fin_cases iy <;> simp [endToEndSchurBlocks] at hy ⊢ <;> norm_num
    · refine offDiagMaxNorm_prod_eq_of_le (angularBlockMatrix endToEndSchurBlocks) (1, 1)
        (11 / 24) (fun y hy ↦ ?_)
        ⟨(1, 0), by decide, by simp [endToEndSchurBlocks]⟩
      rcases y with ⟨gy, iy⟩
      fin_cases gy <;> fin_cases iy <;> simp [endToEndSchurBlocks] at hy ⊢ <;> norm_num
    · refine offDiagMaxNorm_prod_eq_of_le (angularBlockMatrix endToEndSchurBlocks) (1, 2)
        (11 / 24) (fun y hy ↦ ?_)
        ⟨(1, 1), by decide, by simp [endToEndSchurBlocks]⟩
      rcases y with ⟨gy, iy⟩
      fin_cases gy <;> fin_cases iy <;> simp [endToEndSchurBlocks] at hy ⊢ <;> norm_num
  ext ⟨gy, iy⟩
  rw [mem_strongDepSet_iff, hoff, endToEndSchur_eq_angularBlock]
  fin_cases g <;> fin_cases i <;> fin_cases gy <;> fin_cases iy <;>
    simp [endToEndSchurBlocks] <;> norm_num

private def endToEndGraph : SimpleGraph (Fin 2 × Fin 3) where
  Adj x y := x.1 = y.1 ∧ ((x.2 = 0 ∧ y.2 = 1) ∨ (x.2 = 1 ∧ y.2 = 0) ∨
    (x.2 = 1 ∧ y.2 = 2) ∨ (x.2 = 2 ∧ y.2 = 1))
  symm := ⟨fun ⟨gx, ix⟩ ⟨gy, iy⟩ h ↦ by
    fin_cases gx <;> fin_cases gy <;> fin_cases ix <;> fin_cases iy <;> simp_all⟩
  loopless := ⟨fun ⟨gx, ix⟩ h ↦ by fin_cases gx <;> fin_cases ix <;> simp_all⟩

private lemma symmSocGraph_endToEndSchur :
    symmSocGraph endToEndSchur (1 / 2) = endToEndGraph := by
  ext ⟨gx, ix⟩ ⟨gy, iy⟩
  rw [symmSocGraph_adj, strongDepSet_endToEndSchur, strongDepSet_endToEndSchur]
  fin_cases gx <;> fin_cases gy <;> fin_cases ix <;> fin_cases iy <;> simp [endToEndGraph]

/-- Explicit PMISR random tie-breaking offsets `r : Fin 2 × Fin 3 → ℝ` in `(0, 1)`. -/
def endToEndWeights : Fin 2 × Fin 3 → ℝ :=
  fun x ↦ (![1 / 4, 1 / 2, 3 / 4] : Fin 3 → ℝ) x.2

/-- Definitional formula for `endToEndWeights`. -/
theorem endToEndWeights_def :
    endToEndWeights = fun x : Fin 2 × Fin 3 ↦ (![1 / 4, 1 / 2, 3 / 4] : Fin 3 → ℝ) x.2 := rfl

@[simp, grind =]
theorem endToEndWeights_apply (x : Fin 2 × Fin 3) :
    endToEndWeights x = (![1 / 4, 1 / 2, 3 / 4] : Fin 3 → ℝ) x.2 := rfl

private def endToEndNodeWeight : Fin 2 × Fin 3 → ℝ :=
  fun x ↦ (![9 / 4, 9 / 2, 11 / 4] : Fin 3 → ℝ) x.2

private lemma pmisrWeight_endToEndSchur :
    pmisrWeight endToEndSchur (1 / 2) endToEndWeights = endToEndNodeWeight := by
  ext ⟨g, i⟩
  have hinf : strongInfSet endToEndSchur (1 / 2) (g, i) =
      (![{(g, 1)}, {(g, 0), (g, 2)}, {(g, 1)}] : Fin 3 → Finset (Fin 2 × Fin 3)) i := by
    ext ⟨gx, ix⟩
    rw [mem_strongInfSet_iff, strongDepSet_endToEndSchur]
    fin_cases g <;> fin_cases i <;> fin_cases gx <;> fin_cases ix <;> simp
  rw [pmisrWeight_def, strongDepSet_endToEndSchur, hinf, endToEndWeights_def, endToEndNodeWeight]
  fin_cases g <;> fin_cases i <;> simp <;> norm_num

/-- Two-pass `pmisrDDC` CF splitting `(F, C)` of `endToEndSchur` with strength threshold `1 / 2`,
3 PMISR loops, and diagonal dominance threshold `4 / 5`. -/
def endToEndSplitting : Finset (Fin 2 × Fin 3) × Finset (Fin 2 × Fin 3) :=
  pmisrDDC endToEndSchur (1 / 2) endToEndWeights 3 (4 / 5)

/-- Definitional formula for `endToEndSplitting`. -/
theorem endToEndSplitting_def :
    endToEndSplitting = pmisrDDC endToEndSchur (1 / 2) endToEndWeights 3 (4 / 5) := rfl

private def endToEndFSet : Finset (Fin 2 × Fin 3) := {(0, 0), (0, 2), (1, 0), (1, 2)}

private def endToEndCSet : Finset (Fin 2 × Fin 3) := {(0, 1), (1, 1)}

private lemma endToEndSplitting_eq :
    endToEndSplitting = (endToEndFSet, endToEndCSet) := by
  rw [endToEndSplitting, pmisrDDC_def, symmSocGraph_endToEndSchur, pmisrWeight_endToEndSchur]
  have hinit : pmisrInit endToEndNodeWeight = (∅, ∅) := by
    refine Prod.ext ?_ rfl
    ext ⟨g, i⟩
    fin_cases g <;> fin_cases i <;> simp [endToEndNodeWeight] <;> norm_num
  have hp1 : pmisrStep endToEndGraph endToEndNodeWeight (∅, ∅) =
      (endToEndFSet, endToEndCSet) := by
    have hcand : pmisrCandidates endToEndGraph endToEndNodeWeight ∅ ∅ = endToEndFSet := by
      ext ⟨g, i⟩
      fin_cases g <;> fin_cases i <;>
        simp [endToEndGraph, endToEndNodeWeight, endToEndFSet] <;> norm_num
    refine Prod.ext (by simp [pmisrStep_fst, hcand]) ?_
    ext ⟨g, i⟩
    simp only [mem_pmisrStep_snd, Finset.notMem_empty, false_or, hcand, endToEndFSet,
      Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
    fin_cases g <;> fin_cases i <;> simp [endToEndGraph, endToEndCSet]
  have hp2 : pmisrStep endToEndGraph endToEndNodeWeight (endToEndFSet, endToEndCSet) =
      (endToEndFSet, endToEndCSet) := by
    have hcand :
        pmisrCandidates endToEndGraph endToEndNodeWeight endToEndFSet endToEndCSet = ∅ := by
      ext ⟨g, i⟩
      fin_cases g <;> fin_cases i <;> simp [endToEndFSet, endToEndCSet]
    exact Prod.ext (by simp [pmisrStep_fst, hcand]) (by ext x; simp [mem_pmisrStep_snd, hcand])
  have hpmisr : pmisr endToEndGraph endToEndNodeWeight 3 = (endToEndFSet, endToEndCSet) := by
    rw [pmisr_def]
    have hit : (pmisrStep endToEndGraph endToEndNodeWeight)^[3] (pmisrInit endToEndNodeWeight) =
        (endToEndFSet, endToEndCSet) := by
      rw [hinit, Function.iterate_succ_apply, hp1, Function.iterate_fixed hp2]
    rw [hit]
    dsimp only
    have huniv : Finset.univ \ (endToEndFSet ∪ endToEndCSet) = ∅ := by decide
    rw [huniv, Finset.union_empty]
  rw [hpmisr]
  refine ddcStep_eq_self_of_isDiag endToEndSchur (fun x hx y hy hxy ↦ ?_) (4 / 5)
  rw [endToEndSchur_eq_angularBlock]
  rcases x with ⟨gx, ix⟩
  rcases y with ⟨gy, iy⟩
  fin_cases gx <;> fin_cases ix <;> fin_cases gy <;> fin_cases iy <;>
    simp_all [endToEndFSet, endToEndSchurBlocks]

/-- Canonical enumeration of the 4 fine (F-point) unknowns in `endToEndSplitting`. -/
def endToEndFSeq : Fin 4 → Fin 2 × Fin 3 :=
  ![(0, 0), (0, 2), (1, 0), (1, 2)]

/-- Definitional formula for `endToEndFSeq`. -/
theorem endToEndFSeq_def :
    endToEndFSeq = ![(0, 0), (0, 2), (1, 0), (1, 2)] := rfl

@[simp, grind =]
theorem endToEndFSeq_apply (i : Fin 4) :
    endToEndFSeq i = (![(0, 0), (0, 2), (1, 0), (1, 2)] : Fin 4 → Fin 2 × Fin 3) i := rfl

/-- Canonical enumeration of the 2 coarse (C-point) unknowns in `endToEndSplitting`. -/
def endToEndCSeq : Fin 2 → Fin 2 × Fin 3 :=
  ![(0, 1), (1, 1)]

/-- Definitional formula for `endToEndCSeq`. -/
theorem endToEndCSeq_def :
    endToEndCSeq = ![(0, 1), (1, 1)] := rfl

@[simp, grind =]
theorem endToEndCSeq_apply (i : Fin 2) :
    endToEndCSeq i = (![(0, 1), (1, 1)] : Fin 2 → Fin 2 × Fin 3) i := rfl

private def endToEndFInv (x : Fin 2 × Fin 3) : Fin 4 :=
  if x = (0, 0) then 0
  else if x = (0, 2) then 1
  else if x = (1, 0) then 2
  else 3

private lemma endToEndFSeq_mem (i : Fin 4) : endToEndFSeq i ∈ endToEndSplitting.1 := by
  rw [endToEndSplitting_eq]
  fin_cases i <;> decide

private def endToEndFEquiv : Fin 4 ≃ endToEndSplitting.1 where
  toFun i := ⟨endToEndFSeq i, endToEndFSeq_mem i⟩
  invFun x := endToEndFInv x.1
  left_inv i := by fin_cases i <;> decide
  right_inv x := by
    rcases x with ⟨⟨g, i⟩, hx⟩
    rw [endToEndSplitting_eq] at hx
    fin_cases g <;> fin_cases i <;> simp_all [endToEndFSet, endToEndFSeq, endToEndFInv]

private lemma isUnit_submatrix_equiv {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Ring R] {M : Matrix n n R} (hM : IsUnit M)
    (e : m ≃ n) : IsUnit (M.submatrix e e) := by
  rcases hM with ⟨U, rfl⟩
  refine ⟨⟨(U : Matrix n n R).submatrix e e,
    ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R).submatrix e e, ?_, ?_⟩, rfl⟩
  · rw [Matrix.submatrix_mul_equiv, Units.mul_inv, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Units.inv_mul, Matrix.submatrix_one_equiv]

/-- Fine-fine block `Aff` (`4 × 4`) of `endToEndSchur` indexed by `Fin 4`. -/
def endToEndAff : Matrix (Fin 4) (Fin 4) ℝ :=
  endToEndSchur.submatrix endToEndFSeq endToEndFSeq

/-- Definitional formula for `endToEndAff`. -/
theorem endToEndAff_def :
    endToEndAff = endToEndSchur.submatrix endToEndFSeq endToEndFSeq := rfl

@[simp, grind =]
theorem endToEndAff_apply (i j : Fin 4) :
    endToEndAff i j = endToEndSchur (endToEndFSeq i) (endToEndFSeq j) := rfl

/-- Fine-coarse coupling block `Afc` (`4 × 2`) of `endToEndSchur`. -/
def endToEndAfc : Matrix (Fin 4) (Fin 2) ℝ :=
  endToEndSchur.submatrix endToEndFSeq endToEndCSeq

/-- Definitional formula for `endToEndAfc`. -/
theorem endToEndAfc_def :
    endToEndAfc = endToEndSchur.submatrix endToEndFSeq endToEndCSeq := rfl

@[simp, grind =]
theorem endToEndAfc_apply (i : Fin 4) (j : Fin 2) :
    endToEndAfc i j = endToEndSchur (endToEndFSeq i) (endToEndCSeq j) := rfl

/-- Coarse-fine coupling block `Acf` (`2 × 4`) of `endToEndSchur`. -/
def endToEndAcf : Matrix (Fin 2) (Fin 4) ℝ :=
  endToEndSchur.submatrix endToEndCSeq endToEndFSeq

/-- Definitional formula for `endToEndAcf`. -/
theorem endToEndAcf_def :
    endToEndAcf = endToEndSchur.submatrix endToEndCSeq endToEndFSeq := rfl

@[simp, grind =]
theorem endToEndAcf_apply (i : Fin 2) (j : Fin 4) :
    endToEndAcf i j = endToEndSchur (endToEndCSeq i) (endToEndFSeq j) := rfl

/-- Coarse-coarse block `Acc` (`2 × 2`) of `endToEndSchur`. -/
def endToEndAcc : Matrix (Fin 2) (Fin 2) ℝ :=
  endToEndSchur.submatrix endToEndCSeq endToEndCSeq

/-- Definitional formula for `endToEndAcc`. -/
theorem endToEndAcc_def :
    endToEndAcc = endToEndSchur.submatrix endToEndCSeq endToEndCSeq := rfl

@[simp, grind =]
theorem endToEndAcc_apply (i j : Fin 2) :
    endToEndAcc i j = endToEndSchur (endToEndCSeq i) (endToEndCSeq j) := rfl

/-- First-order fixed-sparsity GMRES polynomial approximate inverse `fixedSparsityGmresPoly Aff 1 α`
for the fine-fine block `endToEndAff`. -/
def endToEndAffInv : Matrix (Fin 4) (Fin 4) ℝ :=
  fixedSparsityGmresPoly endToEndAff 1 ![24 / 31, 0]

/-- Definitional formula for `endToEndAffInv`. -/
theorem endToEndAffInv_def :
    endToEndAffInv = fixedSparsityGmresPoly endToEndAff 1 ![24 / 31, 0] := rfl

/-- Permuted `6 × 6` top-grid operator on `Fin (4 + 2)` matching the CF block decomposition
`cfBlockMatrix endToEndAff endToEndAfc endToEndAcf endToEndAcc`. -/
def endToEndFullA : Matrix (Fin (4 + 2)) (Fin (4 + 2)) ℝ :=
  (cfBlockMatrix endToEndAff endToEndAfc endToEndAcf endToEndAcc).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

/-- Definitional formula for `endToEndFullA`. -/
theorem endToEndFullA_def :
    endToEndFullA =
      (cfBlockMatrix endToEndAff endToEndAfc endToEndAcf endToEndAcc).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := rfl

/-- Top-level `MultigridLevel ℝ` assembled from `endToEndSchur` and its PMISR-DDC splitting. -/
def endToEndLevel : MultigridLevel ℝ where
  nF := 4
  nC := 2
  A := endToEndFullA
  Aff := endToEndAff
  Afc := endToEndAfc
  AffInv := endToEndAffInv
  Rop := (approxRestrictor endToEndAcf endToEndAffInv).submatrix id finSumFinEquiv.symm
  Pop := (onePointProlongator (Fin 4) (Fin 2) ℝ).submatrix finSumFinEquiv.symm id

/-- Coarse-grid operator `amgCoarseMatrix R A P` obtained from `approxRestrictor` and
`onePointProlongator`. -/
def endToEndACoarse : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.amgCoarseMatrix (approxRestrictor endToEndAcf endToEndAffInv)
    (cfBlockMatrix endToEndAff endToEndAfc endToEndAcf endToEndAcc)
    (onePointProlongator (Fin 4) (Fin 2) ℝ)

/-- Definitional formula for `endToEndACoarse`. -/
theorem endToEndACoarse_def :
    endToEndACoarse =
      Matrix.amgCoarseMatrix (approxRestrictor endToEndAcf endToEndAffInv)
        (cfBlockMatrix endToEndAff endToEndAfc endToEndAcf endToEndAcc)
        (onePointProlongator (Fin 4) (Fin 2) ℝ) := rfl

/-- Two-level reduction multigrid hierarchy `endToEndHierarchy : MultigridHierarchy ℝ`
assembled from the two-angle SGS advection operator, PMISR-DDC CF splitting, first-order
fixed-sparsity GMRES polynomial smoother, approximate ideal restrictor, and one-point
prolongator. -/
def endToEndHierarchy : MultigridHierarchy ℝ where
  numInternalLevels := 1
  levels := fun _l ↦ endToEndLevel
  nCoarse := 2
  ACoarse := endToEndACoarse
  ACoarseInv := fixedSparsityGmresPoly endToEndACoarse 1 ![1, 0]
  vCoarse := 1

/-- **End-to-end CF splitting specification**: `endToEndWeights` lies strictly in `(0, 1)`, and
`pmisrDDC` produces 4 F-points and 2 C-points satisfying **H1R** (`IsH1RSplitting`), **H2R**
(`IsH2RSplitting`), and invertibility (`IsUnit`) of both the subtype block and `endToEndAff`. -/
theorem endToEnd_cfSplitting_spec :
    (∀ x : Fin 2 × Fin 3, 0 < endToEndWeights x ∧ endToEndWeights x < 1) ∧
      endToEndSplitting.1.card = 4 ∧
      endToEndSplitting.2.card = 2 ∧
      IsH1RSplitting endToEndSchur (1 / 2) endToEndSplitting.1 ∧
      IsH2RSplitting endToEndSchur endToEndSplitting.1 (4 / 5) ∧
      IsUnit (endToEndSchur.submatrix (fun i : endToEndSplitting.1 ↦ (i : Fin 2 × Fin 3))
        (fun j : endToEndSplitting.1 ↦ (j : Fin 2 × Fin 3))) ∧
      IsUnit endToEndAff := by
  have hr_pos : ∀ x : Fin 2 × Fin 3, 0 ≤ endToEndWeights x := fun ⟨g, i⟩ ↦ by
    fin_cases g <;> fin_cases i <;> simp [endToEndWeights] <;> norm_num
  have hr_bounds : ∀ x : Fin 2 × Fin 3, 0 < endToEndWeights x ∧ endToEndWeights x < 1 :=
    fun ⟨g, i⟩ ↦ by fin_cases g <;> fin_cases i <;> simp [endToEndWeights] <;> norm_num
  have hdiag : ∀ x ∈ endToEndSplitting.1, endToEndSchur x x ≠ 0 := by
    intro ⟨g, i⟩ hx
    rw [endToEndSplitting_eq] at hx
    rw [endToEndSchur_eq_angularBlock]
    fin_cases g <;> fin_cases i <;> simp [endToEndFSet, endToEndSchurBlocks] at hx ⊢
  have hunitSub :
      IsUnit (endToEndSchur.submatrix (fun i : endToEndSplitting.1 ↦ (i : Fin 2 × Fin 3))
        (fun j : endToEndSplitting.1 ↦ (j : Fin 2 × Fin 3))) :=
    isUnit_submatrix_pmisrDDC endToEndSchur (1 / 2) endToEndWeights 3 (by norm_num) (by norm_num)
      hdiag
  have hunitAff : IsUnit endToEndAff := by
    change IsUnit ((endToEndSchur.submatrix (fun i : endToEndSplitting.1 ↦ (i : Fin 2 × Fin 3))
      (fun j : endToEndSplitting.1 ↦ (j : Fin 2 × Fin 3))).submatrix
      endToEndFEquiv endToEndFEquiv)
    exact isUnit_submatrix_equiv hunitSub endToEndFEquiv
  refine ⟨hr_bounds, ?_, ?_, ?_, ?_, hunitSub, hunitAff⟩
  · rw [endToEndSplitting_eq]; decide
  · rw [endToEndSplitting_eq]; decide
  · exact isH1RSplitting_pmisrDDC endToEndSchur (1 / 2) hr_pos 3 (4 / 5)
  · exact isH2RSplitting_pmisrDDC endToEndSchur (1 / 2) endToEndWeights 3 (by norm_num)

/-- **End-to-end multigrid hierarchy verification**: the assembled two-level hierarchy
`endToEndHierarchy` satisfies `gridComplexity < 2` (with exact value `4 / 3`) and
`0 < storageComplexity`. -/
theorem endToEnd_hierarchy_spec :
    endToEndHierarchy.gridComplexity < 2 ∧ 0 < endToEndHierarchy.storageComplexity := by
  have htopDOFs : endToEndHierarchy.topDOFs = 6 := by
    rw [MultigridHierarchy.topDOFs_def, MultigridHierarchy.levelDOFs_def]
    rfl
  have hstep : ∀ l : Fin endToEndHierarchy.numInternalLevels,
      (endToEndHierarchy.levelDOFs l.succ : ℝ) ≤
        (1 / 2 : ℝ) * (endToEndHierarchy.levelDOFs l.castSucc : ℝ) := by
    rintro ⟨l, hl⟩
    have hl0 : l = 0 := by change l < 1 at hl; omega
    subst hl0
    have h1 : endToEndHierarchy.levelDOFs (⟨0, hl⟩ : Fin 1).succ = 2 := rfl
    have h0 : endToEndHierarchy.levelDOFs (⟨0, hl⟩ : Fin 1).castSucc = 6 := rfl
    change (endToEndHierarchy.levelDOFs (⟨0, hl⟩ : Fin 1).succ : ℝ) ≤
      (1 / 2 : ℝ) * (endToEndHierarchy.levelDOFs (⟨0, hl⟩ : Fin 1).castSucc : ℝ)
    rw [h1, h0]
    norm_num
  have hgrid : endToEndHierarchy.gridComplexity < 2 :=
    gridComplexity_lt_two_of_half endToEndHierarchy (by omega) hstep
  have hAff00 : endToEndAff 0 0 ≠ 0 := by
    rw [endToEndAff_apply, endToEndFSeq_apply, endToEndSchur_eq_angularBlock]
    simp [endToEndSchurBlocks]
  have hAff_nnz : 0 < Matrix.nnz endToEndAff := by
    refine Nat.pos_of_ne_zero (Matrix.nnz_eq_zero_iff.not.mpr fun h0 ↦ ?_)
    exact hAff00 (congr_fun₂ h0 0 0)
  have hA00 :
      endToEndFullA (finSumFinEquiv (Sum.inl 0)) (finSumFinEquiv (Sum.inl 0)) ≠ 0 := by
    simpa [endToEndFullA_def] using hAff00
  have htop_nnz : 0 < endToEndHierarchy.topMatrixNnz := by
    rw [MultigridHierarchy.topMatrixNnz_def, MultigridHierarchy.levelMatrixNnz_def]
    change 0 < Matrix.nnz endToEndFullA
    refine Nat.pos_of_ne_zero (Matrix.nnz_eq_zero_iff.not.mpr fun h0 ↦ ?_)
    exact hA00 (congr_fun₂ h0 _ _)
  have hnum_pos :
      0 < Matrix.nnz endToEndHierarchy.ACoarseInv +
        min (endToEndHierarchy.vCoarse - 1) 1 * Matrix.nnz endToEndHierarchy.ACoarse +
        ∑ l : Fin endToEndHierarchy.numInternalLevels, (endToEndHierarchy.levels l).storedNnz := by
    have h0lt : 0 < endToEndHierarchy.numInternalLevels := by decide
    have hstored : 0 < (endToEndHierarchy.levels ⟨0, h0lt⟩).storedNnz := by
      rw [MultigridLevel.storedNnz_def]
      change 0 < Matrix.nnz endToEndAffInv + Matrix.nnz endToEndAff +
        Matrix.nnz endToEndAfc +
        Matrix.nnz ((approxRestrictor endToEndAcf endToEndAffInv).submatrix
          id finSumFinEquiv.symm) +
        Matrix.nnz ((onePointProlongator (Fin 4) (Fin 2) ℝ).submatrix
          finSumFinEquiv.symm id)
      omega
    have hsum : 0 < ∑ l : Fin endToEndHierarchy.numInternalLevels,
        (endToEndHierarchy.levels l).storedNnz := by
      have hle : (endToEndHierarchy.levels ⟨0, h0lt⟩).storedNnz ≤
          ∑ l : Fin endToEndHierarchy.numInternalLevels, (endToEndHierarchy.levels l).storedNnz :=
        Finset.single_le_sum
          (f := fun l : Fin endToEndHierarchy.numInternalLevels ↦
            (endToEndHierarchy.levels l).storedNnz)
          (fun _l _hl ↦ Nat.zero_le _)
          (Finset.mem_univ (⟨0, h0lt⟩ : Fin endToEndHierarchy.numInternalLevels))
      omega
    omega
  have hstor : 0 < endToEndHierarchy.storageComplexity := by
    rw [MultigridHierarchy.storageComplexity_def]
    exact div_pos (Nat.cast_pos.mpr hnum_pos) (Nat.cast_pos.mpr htop_nnz)
  exact ⟨hgrid, hstor⟩

end EndToEndWitness

end Papers.arxiv_2408_08262
