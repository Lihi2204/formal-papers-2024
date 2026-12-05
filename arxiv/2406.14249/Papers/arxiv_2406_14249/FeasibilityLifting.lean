module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monse Guedes-Ayala, Pierre-Louis Poirion,
   Lars Schewe, Akiko Takeda, "Sparse Sub-gaussian Random Projections for Semidefinite
   Programming Relaxations", arXiv:2406.14249v1, https://arxiv.org/abs/2406.14249v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14249.Defs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Weak Duality, Feasibility Lifting, and Diagonal Outer-Product Projections

Algebraic and duality lifting results for congruence-projected semidefinite programs, formalized
in Lean with standard axioms:

1. **Weak SDP duality**: exact duality-gap identities, pointwise weak duality, and `EReal`
   optimal-value inequalities `dualOptVal ≤ primalOptVal` for both standard SDPs `(P)/(D)` and
   dual-bounded regularized SDPs `(P_λ)/(D_λ)`.
2. **Primal feasibility lifting and dual feasibility inclusion**: lifting feasible projected
   solutions `Y ∈ F_{(RP)}` via `P^\top Y P` into `F_{(P)}` with identical objective value,
   inclusion of original dual feasible solutions `y ∈ F_{(D)}` into `F_{(RD)}`, and optimal-value
   monotonicity.
3. **Regularized and auxiliary counterparts**: feasibility lifting, dual inclusion, and
   optimal-value monotonicity for `(P_λ)/(D_λ)` and `(RP_λ)/(RD_λ)`, plus invariance of the
   regularized dual feasible region under the auxiliary RHS shift `(RP'_λ)/(RD'_λ)`.
4. **Diagonal unit outer-product projection**: exact norms (`nuclearNorm = 1`, `‖·‖_F = 1`,
   `rank = 1`) and congruence outer-product formula `P E_{ii} P^\top = P_{:,i} P_{:,i}^\top`
   for `MAXCUT` and `MAX-2-SAT` diagonal constraints.
5. **Concrete `Fin 3 → Fin 2` witness**: non-degenerate SDP projection witness exhibiting strict
   primal objective separation between `(P)` and `(RP)` alongside dual feasibility preservation.

## Main declarations

- `SdpData.duality_gap_eq`, `SdpData.weak_duality_of_mem`, `SdpData.dualOptVal_le_primalOptVal`.
- `reg_duality_gap_eq`, `reg_weak_duality_of_mem`, `regDualOptVal_le_regPrimalOptVal`.
- `SdpData.liftMap_mem_primalFeasibleSet`, `SdpData.primalObj_liftMap`,
  `prop_feasibility_of_lifting`, `SdpData.mem_projectedDualFeasibleSet_of_mem_dualFeasibleSet`,
  `prop_feasibility_of_dual`, `inclusion_of_feasible_regions`,
  `SdpData.primalOptVal_le_projectedPrimalOptVal`, `SdpData.dualOptVal_le_projectedDualOptVal`.
- `lift_mem_regPrimalFeasibleSet`, `regPrimalObj_lift`, `regDualFeasibleSet_subset_projected`,
  `regPrimalOptVal_le_projected`, `regDualOptVal_le_projected`,
  `regDualFeasibleSet_auxProjected_eq`, `project_mem_regPrimalFeasibleSet_auxProjected`.
- `diagUnit`, `frobeniusInner_diagUnit_left`, `nuclearNorm_diagUnit`, `frobeniusNorm_diagUnit`,
  `rank_diagUnit`, `congruenceMap_diagUnit`.
- `witnessSdp`, `witnessProj`, `witnessY`, `witnessDual`, `witness_primalOptVal_lt_projected`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (`\label{sec: RP for SDP}`, lines 254–281):
  - `\label{prop: feasibility of lifting}`: `SdpData.liftMap_mem_primalFeasibleSet`,
    `SdpData.primalObj_liftMap`, `prop_feasibility_of_lifting`.
  - `\label{prop: feasibility of dual}`:
    `SdpData.mem_projectedDualFeasibleSet_of_mem_dualFeasibleSet`, `prop_feasibility_of_dual`.
  - `\label{cor: inclusion of feasible regions}`: `SdpData.liftedProjectedPrimalFeasibleSet_subset`,
    `SdpData.dualFeasibleSet_subset_projected`, `inclusion_of_feasible_regions`,
    `SdpData.primalOptVal_le_projectedPrimalOptVal`, `SdpData.dualOptVal_le_projectedDualOptVal`.
- Section 4 (`\label{sec: feasibility and optimality bound}`, lines 789, 825–855):
  `lift_mem_regPrimalFeasibleSet`, `regPrimalObj_lift`, `regDualFeasibleSet_subset_projected`,
  `regPrimalOptVal_le_projected`, `regDualOptVal_le_projected`,
  `regDualFeasibleSet_auxProjected_eq`, `project_mem_regPrimalFeasibleSet_auxProjected`.
- Sections 5–6 (lines 988–990, 1029, 1049–1078): `diagUnit`, `nuclearNorm_diagUnit`,
  `frobeniusNorm_diagUnit`, `rank_diagUnit`, `congruenceMap_diagUnit`.
-/

@[expose] public section

namespace Papers.arxiv_2406_14249

open Matrix
open scoped BigOperators Matrix

/-! ### 1. Weak Duality for Standard and Regularized SDPs -/

section WeakDuality

variable {n m : ℕ}

private lemma frobeniusInner_posSemidef_nonneg {p : Type*} [Fintype p]
    {A B : Matrix p p ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ frobeniusInner A B := by
  rw [frobeniusInner_eq_trace_mul_of_isSymm (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian)]
  exact hA.trace_mul_nonneg hB

/-- Exact duality-gap identity for standard-form SDP `(P)/(D)`: for any primal feasible `X` and
any `y ∈ ℝ^m`, `\langle C, X \rangle - b^\top y = \langle C - \sum_i y_i A_i, X \rangle`. -/
theorem SdpData.duality_gap_eq {S : SdpData n m} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ S.primalFeasibleSet) (y : Fin m → ℝ) :
    S.primalObj X - S.dualObj y = frobeniusInner (S.C - ∑ i : Fin m, y i • S.A i) X := by
  rw [SdpData.primalObj_def, SdpData.dualObj_def, frobeniusInner_sub_left,
    frobeniusInner_sum_left]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobeniusInner_smul_left, hX.2 i, mul_comm]

/-- Pointwise weak SDP duality: `b^\top y ≤ \langle C, X \rangle` for every primal feasible `X`
and dual feasible `y`. -/
theorem SdpData.weak_duality_of_mem {S : SdpData n m} {X : Matrix (Fin n) (Fin n) ℝ}
    {y : Fin m → ℝ} (hX : X ∈ S.primalFeasibleSet) (hy : y ∈ S.dualFeasibleSet) :
    S.dualObj y ≤ S.primalObj X := by
  rw [← sub_nonneg, S.duality_gap_eq hX y]
  exact frobeniusInner_posSemidef_nonneg hy hX.1

/-- Extended-real weak duality for `(P)/(D)`: `S.dualOptVal ≤ S.primalOptVal`. -/
theorem SdpData.dualOptVal_le_primalOptVal (S : SdpData n m) :
    S.dualOptVal ≤ S.primalOptVal :=
  SdpData.dualOptVal_le_iff.mpr fun _ hy ↦
    SdpData.le_primalOptVal_iff.mpr fun _ hX ↦
      EReal.coe_le_coe_iff.mpr (S.weak_duality_of_mem hX hy)

/-- Exact duality-gap identity for the regularized SDP pair `(P_λ)/(D_λ)`. -/
theorem reg_duality_gap_eq {S : SdpData n m} {B : DualBounds m} {V : RegPrimalVar n m}
    (hV : V ∈ regPrimalFeasibleSet S) (y : Fin m → ℝ) :
    regPrimalObj S B V - S.dualObj y =
      frobeniusInner (S.C - ∑ i : Fin m, y i • S.A i) V.X +
        (∑ i : Fin m, V.lamUpper i * (B.ub i - y i)) +
          ∑ i : Fin m, V.lamLower i * (y i - B.lb i) := by
  rw [regPrimalObj_def, SdpData.dualObj_def, frobeniusInner_sub_left, frobeniusInner_sum_left]
  have hsum : ∑ i : Fin m, S.b i * y i =
      (∑ i : Fin m, frobeniusInner (y i • S.A i) V.X) +
        (∑ i : Fin m, V.lamUpper i * y i) - ∑ i : Fin m, V.lamLower i * y i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hV.2.2.2 i, frobeniusInner_smul_left]
    ring
  rw [hsum]
  have hub : ∑ i : Fin m, V.lamUpper i * (B.ub i - y i) =
      (∑ i : Fin m, V.lamUpper i * B.ub i) - ∑ i : Fin m, V.lamUpper i * y i := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hlb : ∑ i : Fin m, V.lamLower i * (y i - B.lb i) =
      (∑ i : Fin m, V.lamLower i * y i) - ∑ i : Fin m, V.lamLower i * B.lb i := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hub, hlb]
  ring

/-- Pointwise weak duality for `(P_λ)/(D_λ)`. -/
theorem reg_weak_duality_of_mem {S : SdpData n m} {B : DualBounds m} {V : RegPrimalVar n m}
    {y : Fin m → ℝ} (hV : V ∈ regPrimalFeasibleSet S) (hy : y ∈ regDualFeasibleSet S B) :
    S.dualObj y ≤ regPrimalObj S B V := by
  rw [← sub_nonneg, reg_duality_gap_eq hV y]
  refine add_nonneg (add_nonneg (frobeniusInner_posSemidef_nonneg hy.1 hV.1) ?_) ?_
  · exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hV.2.1 i) (sub_nonneg.mpr (hy.2 i).2)
  · exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hV.2.2.1 i) (sub_nonneg.mpr (hy.2 i).1)

/-- Extended-real weak duality for `(P_λ)/(D_λ)`: `regDualOptVal S B ≤ regPrimalOptVal S B`. -/
theorem regDualOptVal_le_regPrimalOptVal (S : SdpData n m) (B : DualBounds m) :
    regDualOptVal S B ≤ regPrimalOptVal S B :=
  regDualOptVal_le_iff.mpr fun _ hy ↦
    le_regPrimalOptVal_iff.mpr fun _ hV ↦
      EReal.coe_le_coe_iff.mpr (reg_weak_duality_of_mem hV hy)

end WeakDuality

/-! ### 2. Primal Feasibility Lifting and Dual Feasibility Inclusion -/

section FeasibilityLifting

variable {n k m : ℕ}

/-- Lifting a projected primal feasible matrix `Y ∈ F_{(RP)}` via `P^\top Y P` produces a primal
feasible matrix for `(P)`. -/
theorem SdpData.liftMap_mem_primalFeasibleSet {S : SdpData n m} {P : Matrix (Fin k) (Fin n) ℝ}
    {Y : Matrix (Fin k) (Fin k) ℝ} (hY : Y ∈ (S.project P).primalFeasibleSet) :
    liftMap P Y ∈ S.primalFeasibleSet := by
  refine ⟨PosSemidef.liftMap hY.1, fun i ↦ ?_⟩
  rw [← frobeniusInner_congruenceMap]
  exact hY.2 i

/-- Lifting preserves the primal SDP objective:
`\langle C, P^\top Y P \rangle = \langle P C P^\top, Y \rangle`. -/
theorem SdpData.primalObj_liftMap (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ)
    (Y : Matrix (Fin k) (Fin k) ℝ) :
    S.primalObj (liftMap P Y) = (S.project P).primalObj Y := by
  rw [SdpData.primalObj_def, SdpData.primalObj_def, SdpData.project_C, frobeniusInner_liftMap]

/-- Feasibility and objective preservation under primal lifting: every `Y ∈ F_{(RP)}` lifts via
`P^\top Y P` to a feasible solution of `(P)` with equal objective value. -/
theorem prop_feasibility_of_lifting (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ)
    {Y : Matrix (Fin k) (Fin k) ℝ} (hY : Y ∈ (S.project P).primalFeasibleSet) :
    liftMap P Y ∈ S.primalFeasibleSet ∧ S.primalObj (liftMap P Y) = (S.project P).primalObj Y :=
  ⟨S.liftMap_mem_primalFeasibleSet hY, S.primalObj_liftMap P Y⟩

/-- Any dual feasible solution `y ∈ F_{(D)}` of the original SDP is also dual feasible for the
projected dual `(RD)`. -/
theorem SdpData.mem_projectedDualFeasibleSet_of_mem_dualFeasibleSet {S : SdpData n m}
    {P : Matrix (Fin k) (Fin n) ℝ} {y : Fin m → ℝ} (hy : y ∈ S.dualFeasibleSet) :
    y ∈ (S.project P).dualFeasibleSet := by
  rw [SdpData.mem_dualFeasibleSet_iff] at hy ⊢
  have hcongr : (S.project P).C - ∑ i : Fin m, y i • (S.project P).A i =
      congruenceMap P (S.C - ∑ i : Fin m, y i • S.A i) := by
    simp only [SdpData.project_C, SdpData.project_A, map_sub, map_sum, map_smul]
  rw [hcongr]
  exact PosSemidef.congruenceMap hy

/-- Dual feasibility preservation with identical dual objective value under projection. -/
theorem prop_feasibility_of_dual (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ)
    {y : Fin m → ℝ} (hy : y ∈ S.dualFeasibleSet) :
    y ∈ (S.project P).dualFeasibleSet ∧ (S.project P).dualObj y = S.dualObj y :=
  ⟨S.mem_projectedDualFeasibleSet_of_mem_dualFeasibleSet hy, S.dualObj_project P y⟩

/-- The lifted projected primal feasible region is contained in the original primal feasible
region: `\{P^\top Y P : Y \in F_{(RP)}\} ⊆ F_{(P)}`. -/
theorem SdpData.liftedProjectedPrimalFeasibleSet_subset (S : SdpData n m)
    (P : Matrix (Fin k) (Fin n) ℝ) :
    S.liftedProjectedPrimalFeasibleSet P ⊆ S.primalFeasibleSet := by
  rintro _ ⟨Y, hY, rfl⟩
  exact S.liftMap_mem_primalFeasibleSet hY

/-- The original dual feasible region is contained in the projected dual feasible region:
`F_{(D)} ⊆ F_{(RD)}`. -/
theorem SdpData.dualFeasibleSet_subset_projected (S : SdpData n m)
    (P : Matrix (Fin k) (Fin n) ℝ) :
    S.dualFeasibleSet ⊆ (S.project P).dualFeasibleSet :=
  fun _ hy ↦ S.mem_projectedDualFeasibleSet_of_mem_dualFeasibleSet hy

/-- Inclusion of feasible regions between the original and projected SDP pairs `(P)/(D)` and
`(RP)/(RD)`. -/
theorem inclusion_of_feasible_regions (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ) :
    S.liftedProjectedPrimalFeasibleSet P ⊆ S.primalFeasibleSet ∧
      S.dualFeasibleSet ⊆ (S.project P).dualFeasibleSet :=
  ⟨S.liftedProjectedPrimalFeasibleSet_subset P, S.dualFeasibleSet_subset_projected P⟩

/-- Optimal-value monotonicity for the primal SDP under projection:
`\mathrm{val}(P) ≤ \mathrm{val}(RP)`. -/
theorem SdpData.primalOptVal_le_projectedPrimalOptVal (S : SdpData n m)
    (P : Matrix (Fin k) (Fin n) ℝ) :
    S.primalOptVal ≤ (S.project P).primalOptVal :=
  SdpData.le_primalOptVal_iff.mpr fun Y hY ↦ by
    rw [← S.primalObj_liftMap P Y]
    exact SdpData.primalOptVal_le_of_mem (S.liftMap_mem_primalFeasibleSet hY)

/-- Optimal-value monotonicity for the dual SDP under projection:
`\mathrm{val}(D) ≤ \mathrm{val}(RD)`. -/
theorem SdpData.dualOptVal_le_projectedDualOptVal (S : SdpData n m)
    (P : Matrix (Fin k) (Fin n) ℝ) :
    S.dualOptVal ≤ (S.project P).dualOptVal :=
  SdpData.dualOptVal_le_iff.mpr fun y hy ↦ by
    rw [← S.dualObj_project P y]
    exact SdpData.le_dualOptVal_of_mem (S.mem_projectedDualFeasibleSet_of_mem_dualFeasibleSet hy)

end FeasibilityLifting

/-! ### 3. Regularized and Auxiliary Lifting Counterparts -/

section RegularizedLifting

variable {n k m : ℕ}

/-- Lifting `(Y, \bar{\lambda}, \underline{\lambda}) \mapsto (P^\top Y P, \bar{\lambda},
\underline{\lambda})` preserves feasibility for the dual-bounded regularized primal `(P_λ)`. -/
theorem lift_mem_regPrimalFeasibleSet {S : SdpData n m} {P : Matrix (Fin k) (Fin n) ℝ}
    {V : RegPrimalVar k m} (hV : V ∈ regPrimalFeasibleSet (S.project P)) :
    V.lift P ∈ regPrimalFeasibleSet S := by
  refine ⟨PosSemidef.liftMap hV.1, hV.2.1, hV.2.2.1, fun i ↦ ?_⟩
  rw [RegPrimalVar.lift_X, RegPrimalVar.lift_lamUpper, RegPrimalVar.lift_lamLower,
    ← frobeniusInner_congruenceMap]
  exact hV.2.2.2 i

/-- Lifting preserves the regularized primal objective `regPrimalObj`. -/
theorem regPrimalObj_lift (S : SdpData n m) (B : DualBounds m) (P : Matrix (Fin k) (Fin n) ℝ)
    (V : RegPrimalVar k m) :
    regPrimalObj S B (V.lift P) = regPrimalObj (S.project P) B V := by
  simp only [regPrimalObj_def, RegPrimalVar.lift_X, RegPrimalVar.lift_lamUpper,
    RegPrimalVar.lift_lamLower, SdpData.project_C, frobeniusInner_liftMap]

/-- Image of `regPrimalFeasibleSet (S.project P)` under `RegPrimalVar.lift` is contained in
`regPrimalFeasibleSet S`. -/
theorem lift_image_regPrimalFeasibleSet_subset (S : SdpData n m)
    (P : Matrix (Fin k) (Fin n) ℝ) :
    (fun V : RegPrimalVar k m ↦ V.lift P) '' regPrimalFeasibleSet (S.project P) ⊆
      regPrimalFeasibleSet S := by
  rintro _ ⟨V, hV, rfl⟩
  exact lift_mem_regPrimalFeasibleSet hV

/-- Dual feasibility inclusion for the regularized dual programs: `F_{(D_λ)} ⊆ F_{(RD_λ)}`. -/
theorem regDualFeasibleSet_subset_projected (S : SdpData n m) (B : DualBounds m)
    (P : Matrix (Fin k) (Fin n) ℝ) :
    regDualFeasibleSet S B ⊆ regDualFeasibleSet (S.project P) B := fun _ hy ↦
  ⟨S.mem_projectedDualFeasibleSet_of_mem_dualFeasibleSet hy.1, hy.2⟩

/-- Optimal-value monotonicity for the regularized primal:
`\mathrm{val}(P_λ) ≤ \mathrm{val}(RP_λ)`. -/
theorem regPrimalOptVal_le_projected (S : SdpData n m) (B : DualBounds m)
    (P : Matrix (Fin k) (Fin n) ℝ) :
    regPrimalOptVal S B ≤ regPrimalOptVal (S.project P) B :=
  le_regPrimalOptVal_iff.mpr fun V hV ↦ by
    rw [← regPrimalObj_lift S B P V]
    exact regPrimalOptVal_le_of_mem (lift_mem_regPrimalFeasibleSet hV)

/-- Optimal-value monotonicity for the regularized dual:
`\mathrm{val}(D_λ) ≤ \mathrm{val}(RD_λ)`. -/
theorem regDualOptVal_le_projected (S : SdpData n m) (B : DualBounds m)
    (P : Matrix (Fin k) (Fin n) ℝ) :
    regDualOptVal S B ≤ regDualOptVal (S.project P) B :=
  regDualOptVal_le_iff.mpr fun y hy ↦ by
    rw [← S.dualObj_project P y]
    exact le_regDualOptVal_of_mem (regDualFeasibleSet_subset_projected S B P hy)

/-- The auxiliary projected dual `(RD'_λ)` has the exact same feasible region as `(RD_λ)`. -/
theorem regDualFeasibleSet_auxProjected_eq (S : SdpData n m) (B : DualBounds m)
    (P : Matrix (Fin k) (Fin n) ℝ) (Xstar : Matrix (Fin n) (Fin n) ℝ) :
    regDualFeasibleSet (S.auxProjected P Xstar) B = regDualFeasibleSet (S.project P) B := by
  ext y
  simp only [mem_regDualFeasibleSet_iff, SdpData.auxProjected_C, SdpData.auxProjected_A,
    SdpData.project_C, SdpData.project_A]

/-- Projecting a feasible regularized primal variable `(X^*, \bar{\lambda}^*,
\underline{\lambda}^*)` to `(P X^* P^\top, \bar{\lambda}^*, \underline{\lambda}^*)` yields a
feasible point of the auxiliary projected primal `(RP'_λ)`. -/
theorem project_mem_regPrimalFeasibleSet_auxProjected {S : SdpData n m}
    (P : Matrix (Fin k) (Fin n) ℝ) {V : RegPrimalVar n m} (hV : V ∈ regPrimalFeasibleSet S) :
    (⟨congruenceMap P V.X, V.lamUpper, V.lamLower⟩ : RegPrimalVar k m) ∈
      regPrimalFeasibleSet (S.auxProjected P V.X) := by
  refine ⟨PosSemidef.congruenceMap hV.1, hV.2.1, hV.2.2.1, fun i ↦ ?_⟩
  simp only [SdpData.auxProjected_A, SdpData.auxProjected_b, auxRhs_def]
  linarith [hV.2.2.2 i]

end RegularizedLifting

/-! ### 4. Diagonal Unit Outer-Product Projection Identity -/

section DiagonalUnit

/-- The `i`-th diagonal matrix unit `E_{ii} : Matrix (Fin n) (Fin n) ℝ`, having entry `1` at
`(i, i)` and `0` elsewhere. -/
def diagUnit (n : ℕ) (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.single i i 1

/-- Definitional formula for `diagUnit`. -/
lemma diagUnit_def (n : ℕ) (i : Fin n) : diagUnit n i = Matrix.single i i 1 := rfl

/-- Entrywise formula for `diagUnit`. -/
@[simp, grind =] lemma diagUnit_apply (n : ℕ) (i a b : Fin n) :
    diagUnit n i a b = if a = i ∧ b = i then 1 else 0 := by
  simp only [diagUnit_def, Matrix.single_apply, eq_comm]

/-- `diagUnit n i` is symmetric. -/
theorem diagUnit_isSymm (n : ℕ) (i : Fin n) : (diagUnit n i).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, diagUnit_apply, and_comm]

/-- `diagUnit n i` equals the rank-one outer product `e_i e_i^\top`. -/
theorem diagUnit_eq_vecMulVec (n : ℕ) (i : Fin n) :
    diagUnit n i = Matrix.vecMulVec (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) := by
  ext a b
  simp only [diagUnit_apply, Matrix.vecMulVec_apply, Pi.single_apply]
  by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb]

/-- `diagUnit n i` is positive semidefinite. -/
theorem diagUnit_posSemidef (n : ℕ) (i : Fin n) : (diagUnit n i).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (diagUnit_isSymm n i)) fun x ↦ ?_
  have hmul : (diagUnit n i *ᵥ x) = fun a ↦ if a = i then x i else 0 := by
    ext a
    simp only [Matrix.mulVec, dotProduct, diagUnit_apply]
    by_cases ha : a = i
    · subst ha
      simp
    · simp [ha]
  rw [hmul]
  simp only [star_trivial, dotProduct]
  have hsum : (∑ a : Fin n, x a * (if a = i then x i else 0)) = x i * x i := by
    simp
  rw [hsum]
  exact mul_self_nonneg _

/-- Pairing `diagUnit n i` on the left under `frobeniusInner` extracts the diagonal entry `X i i`.
-/
@[simp] theorem frobeniusInner_diagUnit_left (n : ℕ) (i : Fin n)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusInner (diagUnit n i) X = X i i := by
  rw [frobeniusInner_eq_trace_mul_of_isSymm (diagUnit_isSymm n i), diagUnit_def,
    Matrix.trace_single_mul, one_smul]

/-- Pairing `diagUnit n i` on the right under `frobeniusInner` extracts the diagonal entry
`X i i`. -/
@[simp] theorem frobeniusInner_diagUnit_right (n : ℕ) (i : Fin n)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusInner X (diagUnit n i) = X i i := by
  rw [frobeniusInner_symm, frobeniusInner_diagUnit_left]

/-- The nuclear norm of `diagUnit n i` equals `1`. -/
@[simp] theorem nuclearNorm_diagUnit (n : ℕ) (i : Fin n) :
    Matrix.nuclearNorm (diagUnit n i) = 1 := by
  rw [diagUnit_eq_vecMulVec, Matrix.nuclearNorm_vecMulVec]
  have hnorm : ‖WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin n → ℝ)‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    simp only [Pi.single_apply, Real.norm_eq_abs]
    simp
  rw [hnorm, one_mul]

open scoped Matrix.Norms.Frobenius in
/-- The Frobenius norm of `diagUnit n i` equals `1`. -/
@[simp] theorem frobeniusNorm_diagUnit (n : ℕ) (i : Fin n) :
    ‖diagUnit n i‖ = 1 := by
  have hsq : ‖diagUnit n i‖ ^ 2 = 1 := by
    rw [← frobeniusInner_self_eq_norm_sq, frobeniusInner_diagUnit_left, diagUnit_apply]
    simp
  have h0 : 0 ≤ ‖diagUnit n i‖ := norm_nonneg _
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · exact h1
  · linarith

/-- The rank of `diagUnit n i` equals `1`. -/
@[simp] theorem rank_diagUnit (n : ℕ) (i : Fin n) :
    (diagUnit n i).rank = 1 := by
  have hrange : LinearMap.range (diagUnit n i).mulVecLin =
      Submodule.span ℝ {Pi.single i (1 : ℝ)} := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      have hmul : (diagUnit n i).mulVecLin x = x i • Pi.single i (1 : ℝ) := by
        ext a
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, diagUnit_apply,
          Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases ha : a = i <;> simp [ha]
      rw [hmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨Pi.single i (1 : ℝ), ?_⟩
      ext a
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, diagUnit_apply,
        Pi.single_apply]
      by_cases ha : a = i <;> simp [ha]
  have hne : (Pi.single i (1 : ℝ) : Fin n → ℝ) ≠ 0 := fun h ↦ by
    have hi := congrFun h i
    simp at hi
  rw [Matrix.rank, hrange, finrank_span_singleton hne]

/-- Projecting a diagonal constraint matrix `diagUnit n i` via `congruenceMap P` equals the
outer product `P_{:,i} P_{:,i}^\top` of the `i`-th column of `P`. -/
theorem congruenceMap_diagUnit {k n : ℕ} (P : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) :
    congruenceMap P (diagUnit n i) = Matrix.vecMulVec (fun r ↦ P r i) (fun r ↦ P r i) := by
  ext a b
  simp only [congruenceMap_apply, diagUnit_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply]
  have hinner (c : Fin n) :
      (∑ x : Fin n, P a x * (if x = i ∧ c = i then (1 : ℝ) else 0)) =
        if c = i then P a i else 0 := by
    by_cases hc : c = i <;> simp [hc]
  simp_rw [hinner]
  simp

end DiagonalUnit

/-! ### 5. Non-Degenerate Concrete Witness on `Fin 3 → Fin 2` -/

section Witness

private lemma posSemidef_diagonal_of_nonneg {m : Type*} [Finite m] [DecidableEq m]
    {d : m → ℝ} (hd : ∀ i, 0 ≤ d i) : (Matrix.diagonal d).PosSemidef := by
  have := Fintype.ofFinite m
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_diagonal_of_self_adjoint d (funext fun i ↦ ?_)) fun x ↦ ?_
  · simp
  · simp only [star_trivial, Matrix.mulVec_diagonal, dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ by
      rw [mul_comm (d i) (x i), ← mul_assoc]
      exact mul_nonneg (mul_self_nonneg (x i)) (hd i)

/-- Concrete `3 × 3` SDP with `C = I_3`, diagonal constraints `X_{00} = 1` and `X_{11} = 1`. -/
def witnessSdp : SdpData 3 2 where
  C := 1
  A := ![diagUnit 3 0, diagUnit 3 1]
  b := ![1, 1]

/-- Concrete full-row-rank projection matrix `P ∈ ℝ^{2 × 3}`. -/
def witnessProj : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 2 => 1
    | 1, 1 => 1
    | _, _ => 0

/-- Concrete `2 × 2` identity matrix feasible for `(witnessSdp.project witnessProj)`. -/
def witnessY : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Concrete dual feasible vector `y = (1, 1)` for `witnessSdp`. -/
def witnessDual : Fin 2 → ℝ := ![1, 1]

/-- Symmetry of `witnessSdp`. -/
theorem witnessSdp_isSymmetric : witnessSdp.IsSymmetric := by
  refine ⟨Matrix.isSymm_one, fun i ↦ ?_⟩
  fin_cases i <;> exact diagUnit_isSymm 3 _

/-- `witnessProj` has full row rank (`Function.Surjective witnessProj.mulVec`). -/
theorem witnessProj_surjective : Function.Surjective witnessProj.mulVec := by
  intro v
  refine ⟨![v 0, v 1, 0], ?_⟩
  ext i
  fin_cases i <;> simp [witnessProj, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- `witnessY` is primal feasible for the projected SDP `(witnessSdp.project witnessProj)`. -/
theorem witnessY_mem_projectedPrimal :
    witnessY ∈ (witnessSdp.project witnessProj).primalFeasibleSet := by
  have hy_diag : witnessY = Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [witnessY, Matrix.diagonal]
  refine ⟨hy_diag ▸ posSemidef_diagonal_of_nonneg (fun _ ↦ zero_le_one), fun i ↦ ?_⟩
  rw [SdpData.project_A, frobeniusInner_congruenceMap]
  fin_cases i
  · change frobeniusInner (diagUnit 3 0) (liftMap witnessProj witnessY) = 1
    rw [frobeniusInner_diagUnit_left]
    simp [witnessY, liftMap_apply, witnessProj, Matrix.mul_apply, Fin.sum_univ_two,
      Function.swap]
  · change frobeniusInner (diagUnit 3 1) (liftMap witnessProj witnessY) = 1
    rw [frobeniusInner_diagUnit_left]
    simp [witnessY, liftMap_apply, witnessProj, Matrix.mul_apply, Fin.sum_univ_two,
      Function.swap]

/-- Lifting `witnessY` yields a primal feasible solution of `witnessSdp` with objective `3`. -/
theorem liftMap_witnessY_mem_primal :
    liftMap witnessProj witnessY ∈ witnessSdp.primalFeasibleSet ∧
      witnessSdp.primalObj (liftMap witnessProj witnessY) = 3 := by
  refine ⟨witnessSdp.liftMap_mem_primalFeasibleSet witnessY_mem_projectedPrimal, ?_⟩
  simp only [SdpData.primalObj_def, witnessSdp, liftMap_apply, witnessY, Matrix.mul_one,
    frobeniusInner_def, Matrix.transpose_one, Matrix.one_mul, witnessProj, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    Fin.sum_univ_two]
  norm_num

/-- `witnessDual` is dual feasible for `witnessSdp` and therefore also for the projected dual. -/
theorem witnessDual_mem_dual_and_projectedDual :
    witnessDual ∈ witnessSdp.dualFeasibleSet ∧
      witnessDual ∈ (witnessSdp.project witnessProj).dualFeasibleSet := by
  have hD : witnessDual ∈ witnessSdp.dualFeasibleSet := by
    rw [SdpData.mem_dualFeasibleSet_iff]
    have heq : witnessSdp.C - ∑ i : Fin 2, witnessDual i • witnessSdp.A i =
        Matrix.diagonal ![0, 0, 1] := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [witnessSdp, witnessDual, diagUnit_apply, Fin.sum_univ_two, Matrix.diagonal]
    rw [heq]
    refine posSemidef_diagonal_of_nonneg fun i ↦ ?_
    fin_cases i <;> norm_num
  exact ⟨hD, witnessSdp.mem_projectedDualFeasibleSet_of_mem_dualFeasibleSet hD⟩

/-- Strict separation between original and projected primal optimal values on `witnessSdp`:
`witnessSdp.primalOptVal = 2 < 3 ≤ (witnessSdp.project witnessProj).primalOptVal`. -/
theorem witness_primalOptVal_lt_projected :
    witnessSdp.primalOptVal < (witnessSdp.project witnessProj).primalOptVal := by
  let X₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 0]
  have hX₀ : X₀ ∈ witnessSdp.primalFeasibleSet := by
    refine ⟨posSemidef_diagonal_of_nonneg fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> norm_num
    · fin_cases i
      · change frobeniusInner (diagUnit 3 0) X₀ = 1
        rw [frobeniusInner_diagUnit_left]
        simp [X₀]
      · change frobeniusInner (diagUnit 3 1) X₀ = 1
        rw [frobeniusInner_diagUnit_left]
        simp [X₀]
  have hobj₀ : witnessSdp.primalObj X₀ = 2 := by
    simp only [SdpData.primalObj_def, witnessSdp, frobeniusInner_def, Matrix.transpose_one,
      Matrix.one_mul, X₀, Matrix.trace_diagonal, Fin.sum_univ_three]
    norm_num
  have hlow : (3 : EReal) ≤ (witnessSdp.project witnessProj).primalOptVal := by
    refine SdpData.le_primalOptVal_iff.mpr fun Y hY ↦ EReal.coe_le_coe_iff.mpr ?_
    have h0 := hY.2 0
    have h1 := hY.2 1
    have hcon0 : congruenceMap witnessProj (witnessSdp.A 0) = Matrix.single 0 0 1 := by
      rw [show witnessSdp.A 0 = diagUnit 3 0 from rfl, congruenceMap_diagUnit]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [witnessProj, Matrix.vecMulVec_apply, Matrix.single]
    have hcon1 : congruenceMap witnessProj (witnessSdp.A 1) = Matrix.single 1 1 1 := by
      rw [show witnessSdp.A 1 = diagUnit 3 1 from rfl, congruenceMap_diagUnit]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [witnessProj, Matrix.vecMulVec_apply, Matrix.single]
    have hconC : (witnessSdp.project witnessProj).C = Matrix.diagonal ![2, 1] := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [witnessSdp, witnessProj, congruenceMap_apply, Matrix.mul_apply,
          Fin.sum_univ_three, Matrix.diagonal, Function.swap];
        norm_num
    have hY00 : Y 0 0 = 1 := by
      have h := h0
      rw [SdpData.project_A, hcon0] at h
      change frobeniusInner (diagUnit 2 0) Y = 1 at h
      rwa [frobeniusInner_diagUnit_left] at h
    have hY11 : Y 1 1 = 1 := by
      have h := h1
      rw [SdpData.project_A, hcon1] at h
      change frobeniusInner (diagUnit 2 1) Y = 1 at h
      rwa [frobeniusInner_diagUnit_left] at h
    have hobjY : (witnessSdp.project witnessProj).primalObj Y = 2 * Y 0 0 + Y 1 1 := by
      rw [SdpData.primalObj_def, hconC, frobeniusInner_eq_trace_mul_of_isSymm (by
        ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal])]
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hobjY, hY00, hY11]
    norm_num
  have hup : witnessSdp.primalOptVal ≤ ((2 : ℝ) : EReal) := by
    rw [← hobj₀]
    exact witnessSdp.primalOptVal_le_of_mem hX₀
  exact lt_of_le_of_lt hup (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num)) hlow)

end Witness

end Papers.arxiv_2406_14249
