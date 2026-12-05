module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhixiao Xiong, Fangyu Zong, Huigen Ye, Hua
   Xu, "NeuralQP: A General Hypergraph-based Optimization Framework for Large-scale QCQPs",
   arXiv:2410.03720, https://arxiv.org/abs/2410.03720. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.McCormickEnvelope
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2410_03720.Defs

/-!
# Parallel Neighborhood Optimization, Q-Repair, and Adaptive Partitioning

Formalizes Parallel Neighborhood Optimization (`PNO`) for QCQPs from `arXiv:2410.03720v1`
(`main.tex`) under standard Lean axioms: fixed-variable subproblems,
McCormick linearizations on finite variable boxes, `Q-REPAIR`, dense/sparse `ACP` partitioning,
crossover, and PNO rounds.

## Main declarations

- `Papers.«arxiv-2410.03720».QCQP.IsSubproblemContFeasible`,
  `Papers.«arxiv-2410.03720».QCQP.IsSubproblemFeasible`,
  `Papers.«arxiv-2410.03720».QCQP.IsMcCormickSubproblemFeasible`: fixed-variable subproblems,
  McCormick linearizations, relaxation soundness, and monotonicity under unfixing.
- `Papers.«arxiv-2410.03720».qRepairConstraintLB`,
  `Papers.«arxiv-2410.03720».qRepairSignedConstraintLB`,
  `Papers.«arxiv-2410.03720».constraintTermSupports`, `Papers.«arxiv-2410.03720».qRepairLoop`:
  `Q-REPAIR` bounds, infeasibility certificates, monotonicity, linear/quadratic term supports, and
  loop invariants/restoration.
- `Papers.«arxiv-2410.03720».denseVarPartition`, `Papers.«arxiv-2410.03720».QCQP.acpPartition`,
  `Papers.«arxiv-2410.03720».QCQP.adaptivePartition`: dense, sparse ACP, and adaptive partitions.
- `Papers.«arxiv-2410.03720».crossoverPoint`, `Papers.«arxiv-2410.03720».crossoverCandidate`,
  `Papers.«arxiv-2410.03720».IsImprovingSubproblemSolver`,
  `Papers.«arxiv-2410.03720».crossoverAndRepair`, `Papers.«arxiv-2410.03720».pnoRound`,
  `Papers.«arxiv-2410.03720».pnoIter`: crossover, feasibility-restoring subproblem solvers,
  coupling witnesses, and Parallel Neighborhood Optimization rounds and trajectories.

## Source correspondence

- Section 4.2.1 (`main.tex:294-327`, Eq. `\ref{eq:qrepair}`): `QCQP.IsSubproblemContFeasible`,
  `QCQP.IsSubproblemFeasible`, `QCQP.IsMcCormickSubproblemFeasible`,
  `QCQP.isMcCormickSubproblemFeasible_of_isSubproblemContFeasible`.
- Appendix F.1 (`main.tex:1178-1235`, Algorithm `\ref{alg:qrepair}`): `qRepairCurLower`,
  `qRepairCurUpper`, `qRepairCurProdLower`, `qRepairCurProdUpper`, `qRepairConstraintLB`,
  `qRepairSignedConstraintLB`, `not_subproblemFeasible_of_lt_qRepairConstraintLB`,
  `not_isMcCormickSubproblemFeasible_of_lt_qRepairSignedConstraintLB`,
  `qRepairConstraintLB_mono_fixed`, `qRepairSignedConstraintLB_mono_fixed`,
  `constraintTermSupports`, `qRepairTermStep`, `qRepairLoop`,
  `qRepairSignedConstraintLB_qRepairLoop_le`.
- Section 4.2.2 & Appendix F.2 (`main.tex:328-337, 1237-1282`,
  Algorithm `\ref{alg:neighborhood_partition}`): `QCQP.constraintVars`, `QCQP.totalVarIncidences`,
  `QCQP.avgConstraintDensity`, `denseVarPartition`, `QCQP.acpPartition`, `QCQP.adaptivePartition`.
- Section 4.2.3 & Appendix F.3 (`main.tex:338-346, 1284-1334`,
  Algorithms `\ref{alg:crossover}` & `\ref{alg:neighborhood_optimization}`): `crossoverPoint`,
  `crossoverCandidate`, `inBox_crossoverPoint`, `isIntegralOn_crossoverPoint`,
  `exists_crossoverPoint_infeasible_detected_by_qRepair`, `IsImprovingSubproblemSolver`,
  `crossoverAndRepair`, `isSubproblemFeasible_crossoverAndRepair`, `pairwiseCrossovers`,
  `pnoRound`, `pnoIter`, `exists_crossoverAndRepair_and_pnoRound_witness`.
-/

public section

namespace Papers.arxiv_2410_03720
open Matrix
variable {n m : ℕ}

/-! ### Fixed-neighborhood QCQP subproblems, McCormick relaxation, and incidence density -/

namespace QCQP
variable {I : QCQP n m} {F F' : Finset (Fin n)} {xHat x : Fin n → ℝ}
variable {φ : Matrix (Fin n) (Fin n) ℝ}

/-- Continuous feasibility of `x` for `I` with coordinates in `F` fixed to `xHat`. -/
def IsSubproblemContFeasible (I : QCQP n m) (F : Finset (Fin n)) (xHat x : Fin n → ℝ) : Prop :=
  I.IsContFeasible x ∧ ∀ j ∈ F, x j = xHat j
@[simp, grind =] theorem isSubproblemContFeasible_iff :
    I.IsSubproblemContFeasible F xHat x ↔ I.IsContFeasible x ∧ ∀ j ∈ F, x j = xHat j := by rfl
/-- Full mixed-integer feasibility of `x` for `I` with coordinates in `F` fixed to `xHat`. -/
def IsSubproblemFeasible (I : QCQP n m) (F : Finset (Fin n)) (xHat x : Fin n → ℝ) : Prop :=
  I.IsFeasible x ∧ ∀ j ∈ F, x j = xHat j
@[simp, grind =] theorem isSubproblemFeasible_iff :
    I.IsSubproblemFeasible F xHat x ↔ I.IsFeasible x ∧ ∀ j ∈ F, x j = xHat j := by rfl
/-- Every mixed-integer feasible subproblem point is continuous-relaxation subproblem feasible. -/
theorem IsSubproblemFeasible.isSubproblemContFeasible (h : I.IsSubproblemFeasible F xHat x) :
    I.IsSubproblemContFeasible F xHat x :=
  isSubproblemContFeasible_iff.mpr ⟨(isFeasible_iff.mp (isSubproblemFeasible_iff.mp h).1).1,
    (isSubproblemFeasible_iff.mp h).2⟩
/-- Feasibility of `(x, φ)` for the McCormick linearized subproblem with `F` fixed to `xHat`
on a finite-box QCQP (`I.HasFiniteBox`). -/
def IsMcCormickSubproblemFeasible (I : QCQP n m) (F : Finset (Fin n)) (xHat x : Fin n → ℝ)
    (φ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  I.HasFiniteBox ∧
    (∀ i : Fin m, (∑ j : Fin n, ∑ k : Fin n, I.Q i j k * φ j k) + I.r i ⬝ᵥ x ≤ I.b i) ∧
    I.InBox x ∧ (∀ j k : Fin n,
      Optimization.IsMcCormickProduct (I.lowerVal j) (I.upperVal j) (I.lowerVal k)
        (I.upperVal k) (x j) (x k) (φ j k)) ∧
    (∀ j ∈ F, x j = xHat j ∧ ∀ k : Fin n, φ j k = xHat j * x k ∧ φ k j = x k * xHat j) ∧
    ∀ j ∈ F, ∀ k ∈ F, φ j k = xHat j * xHat k
@[simp, grind =] theorem isMcCormickSubproblemFeasible_iff :
    I.IsMcCormickSubproblemFeasible F xHat x φ ↔
      I.HasFiniteBox ∧
        (∀ i : Fin m, (∑ j : Fin n, ∑ k : Fin n, I.Q i j k * φ j k) + I.r i ⬝ᵥ x ≤ I.b i) ∧
        I.InBox x ∧ (∀ j k : Fin n,
          Optimization.IsMcCormickProduct (I.lowerVal j) (I.upperVal j) (I.lowerVal k)
            (I.upperVal k) (x j) (x k) (φ j k)) ∧
        (∀ j ∈ F, x j = xHat j ∧ ∀ k : Fin n, φ j k = xHat j * x k ∧ φ k j = x k * xHat j) ∧
        ∀ j ∈ F, ∀ k ∈ F, φ j k = xHat j * xHat k := by rfl
/-- Every McCormick-feasible pair `(x, φ)` satisfies the four-corner box bounds on `φ j k`. -/
theorem IsMcCormickSubproblemFeasible.mccormickBoxBounds
    (h : I.IsMcCormickSubproblemFeasible F xHat x φ) (j k : Fin n) :
    Optimization.mccormickBoxMin (I.lowerVal j) (I.upperVal j) (I.lowerVal k) (I.upperVal k) ≤
        φ j k ∧
      φ j k ≤
        Optimization.mccormickBoxMax (I.lowerVal j) (I.upperVal j) (I.lowerVal k)
          (I.upperVal k) := by
  have hmc := (isMcCormickSubproblemFeasible_iff.mp h).2.2.2.1 j k
  exact ⟨Optimization.mccormickBoxMin_le_of_isMcCormickProduct hmc,
    Optimization.le_mccormickBoxMax_of_isMcCormickProduct hmc⟩
/-- Relaxation soundness: on a finite-box QCQP (`I.HasFiniteBox`), every continuous-feasible
subproblem point `x` lifts via `φ j k = x j * x k` to a feasible solution of the McCormick
subproblem. -/
theorem isMcCormickSubproblemFeasible_of_isSubproblemContFeasible (hfb : I.HasFiniteBox)
    (h : I.IsSubproblemContFeasible F xHat x) :
    I.IsMcCormickSubproblemFeasible F xHat x (Matrix.of fun j k ↦ x j * x k) := by
  rcases isSubproblemContFeasible_iff.mp h with ⟨hc, hfix⟩
  rcases isContFeasible_iff.mp hc with ⟨hcon, hbox⟩
  have hb := (inBox_iff_lowerVal_upperVal hfb).mp hbox
  refine isMcCormickSubproblemFeasible_iff.mpr ⟨hfb, fun i ↦ ?_, hbox, fun j k ↦
    Optimization.isMcCormickProduct_mul_self (hb j).1 (hb j).2 (hb k).1 (hb k).2,
    fun j hj ↦ ⟨hfix j hj, fun k ↦ ⟨by simp [hfix j hj], by simp [hfix j hj]⟩⟩,
    fun j hj k hk ↦ by simp [hfix j hj, hfix k hk]⟩
  have hquad : (∑ j : Fin n, ∑ k : Fin n, I.Q i j k * (x j * x k)) = x ⬝ᵥ (I.Q i *ᵥ x) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  simpa only [of_apply, hquad, ← evalCon_apply] using hcon i
/-- Unfixing variables from `F` to `F' ⊆ F` enlarges the mixed-integer subproblem feasible set. -/
theorem IsSubproblemFeasible.anti_fixed (hsub : F' ⊆ F) (h : I.IsSubproblemFeasible F xHat x) :
    I.IsSubproblemFeasible F' xHat x :=
  isSubproblemFeasible_iff.mpr ⟨(isSubproblemFeasible_iff.mp h).1,
    fun j hj ↦ (isSubproblemFeasible_iff.mp h).2 j (hsub hj)⟩
/-- Unfixing variables from `F` to `F' ⊆ F` enlarges the McCormick subproblem feasible set. -/
theorem IsMcCormickSubproblemFeasible.anti_fixed (hsub : F' ⊆ F)
    (h : I.IsMcCormickSubproblemFeasible F xHat x φ) :
    I.IsMcCormickSubproblemFeasible F' xHat x φ := by
  rw [isMcCormickSubproblemFeasible_iff] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun j hj ↦ h.2.2.2.2.1 j (hsub hj),
    fun j hj k hk ↦ h.2.2.2.2.2 j (hsub hj) k (hsub hk)⟩
/-- With `F = ∅`, `IsSubproblemFeasible` reduces to `I.IsFeasible`. -/
theorem isSubproblemFeasible_empty_iff : I.IsSubproblemFeasible ∅ xHat x ↔ I.IsFeasible x := by
  simp [isSubproblemFeasible_iff]
/-- Any feasible incumbent `xHat` is subproblem-feasible on every fixed set `F`. -/
theorem IsFeasible.isSubproblemFeasible_self (h : I.IsFeasible xHat) (F : Finset (Fin n)) :
    I.IsSubproblemFeasible F xHat xHat :=
  isSubproblemFeasible_iff.mpr ⟨h, fun _ _ ↦ rfl⟩
/-- Variable indices appearing with a nonzero coefficient in constraint `i`. -/
noncomputable def constraintVars (I : QCQP n m) (i : Fin m) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun j ↦ I.r i j ≠ 0 ∨ ∃ k : Fin n, I.Q i j k ≠ 0 ∨ I.Q i k j ≠ 0)
    (Classical.decPred _) Finset.univ
@[simp, grind =] theorem mem_constraintVars_iff {i : Fin m} {j : Fin n} :
    j ∈ I.constraintVars i ↔ I.r i j ≠ 0 ∨ ∃ k : Fin n, I.Q i j k ≠ 0 ∨ I.Q i k j ≠ 0 := by
  simp [constraintVars]
/-- Total variable-constraint incidence count `∑ i, (I.constraintVars i).card`. -/
noncomputable def totalVarIncidences (I : QCQP n m) : ℕ := ∑ i : Fin m, (I.constraintVars i).card
@[simp, grind =] theorem totalVarIncidences_apply (I : QCQP n m) :
    I.totalVarIncidences = ∑ i : Fin m, (I.constraintVars i).card := by rfl
/-- Average number of active variables per constraint `(I.totalVarIncidences : ℝ) / (m : ℝ)`. -/
noncomputable def avgConstraintDensity (I : QCQP n m) : ℝ := (I.totalVarIncidences : ℝ) / (m : ℝ)
theorem avgConstraintDensity_nonneg (I : QCQP n m) : 0 ≤ I.avgConstraintDensity := by
  rw [avgConstraintDensity]; positivity
end QCQP

/-! ### The Q-Repair bound, infeasibility certificates, monotonicity, and repair loop -/

section QRepair
/-- Current lower bound of coordinate `j` under fixed set `F` and incumbent `xHat`. -/
def qRepairCurLower (I : QCQP n m) (F : Finset (Fin n)) (xHat : Fin n → ℝ) (j : Fin n) : ℝ :=
  if j ∈ F then xHat j else I.lowerVal j
@[simp, grind =] theorem qRepairCurLower_apply (I : QCQP n m) (F : Finset (Fin n))
    (xHat : Fin n → ℝ) (j : Fin n) :
    qRepairCurLower I F xHat j = if j ∈ F then xHat j else I.lowerVal j := by rfl
/-- Current upper bound of coordinate `j` under fixed set `F` and incumbent `xHat`. -/
def qRepairCurUpper (I : QCQP n m) (F : Finset (Fin n)) (xHat : Fin n → ℝ) (j : Fin n) : ℝ :=
  if j ∈ F then xHat j else I.upperVal j
@[simp, grind =] theorem qRepairCurUpper_apply (I : QCQP n m) (F : Finset (Fin n))
    (xHat : Fin n → ℝ) (j : Fin n) :
    qRepairCurUpper I F xHat j = if j ∈ F then xHat j else I.upperVal j := by rfl
/-- Four-corner McCormick product lower bound for `(j, k)` under fixed set `F` and `xHat`. -/
def qRepairCurProdLower (I : QCQP n m) (F : Finset (Fin n)) (xHat : Fin n → ℝ)
    (j k : Fin n) : ℝ :=
  Optimization.mccormickBoxMin (qRepairCurLower I F xHat j) (qRepairCurUpper I F xHat j)
    (qRepairCurLower I F xHat k) (qRepairCurUpper I F xHat k)
@[simp, grind =] theorem qRepairCurProdLower_apply (I : QCQP n m) (F : Finset (Fin n))
    (xHat : Fin n → ℝ) (j k : Fin n) :
    qRepairCurProdLower I F xHat j k =
      Optimization.mccormickBoxMin (qRepairCurLower I F xHat j) (qRepairCurUpper I F xHat j)
        (qRepairCurLower I F xHat k) (qRepairCurUpper I F xHat k) := by rfl
/-- Four-corner McCormick product upper bound for `(j, k)` under fixed set `F` and `xHat`. -/
def qRepairCurProdUpper (I : QCQP n m) (F : Finset (Fin n)) (xHat : Fin n → ℝ)
    (j k : Fin n) : ℝ :=
  Optimization.mccormickBoxMax (qRepairCurLower I F xHat j) (qRepairCurUpper I F xHat j)
    (qRepairCurLower I F xHat k) (qRepairCurUpper I F xHat k)
@[simp, grind =] theorem qRepairCurProdUpper_apply (I : QCQP n m) (F : Finset (Fin n))
    (xHat : Fin n → ℝ) (j k : Fin n) :
    qRepairCurProdUpper I F xHat j k =
      Optimization.mccormickBoxMax (qRepairCurLower I F xHat j) (qRepairCurUpper I F xHat j)
        (qRepairCurLower I F xHat k) (qRepairCurUpper I F xHat k) := by rfl
/-- Nonnegative-coefficient `Q-REPAIR` lower bound for constraint `i` under fixed set `F`. -/
def qRepairConstraintLB (I : QCQP n m) (F : Finset (Fin n)) (xHat : Fin n → ℝ) (i : Fin m) : ℝ :=
  (∑ j : Fin n, I.r i j * qRepairCurLower I F xHat j) +
    ∑ j : Fin n, ∑ k : Fin n, I.Q i j k * qRepairCurProdLower I F xHat j k
@[simp, grind =] theorem qRepairConstraintLB_apply (I : QCQP n m) (F : Finset (Fin n))
    (xHat : Fin n → ℝ) (i : Fin m) :
    qRepairConstraintLB I F xHat i =
      (∑ j : Fin n, I.r i j * qRepairCurLower I F xHat j) +
        ∑ j : Fin n, ∑ k : Fin n, I.Q i j k * qRepairCurProdLower I F xHat j k := by rfl
/-- Sign-generalized `Q-REPAIR` lower bound for constraint `i`. -/
noncomputable def qRepairSignedConstraintLB (I : QCQP n m) (F : Finset (Fin n))
    (xHat : Fin n → ℝ) (i : Fin m) : ℝ :=
  (∑ j : Fin n, if 0 ≤ I.r i j then I.r i j * qRepairCurLower I F xHat j
      else I.r i j * qRepairCurUpper I F xHat j) +
    ∑ j : Fin n, ∑ k : Fin n, if 0 ≤ I.Q i j k then I.Q i j k * qRepairCurProdLower I F xHat j k
      else I.Q i j k * qRepairCurProdUpper I F xHat j k
@[simp, grind =] theorem qRepairSignedConstraintLB_apply (I : QCQP n m) (F : Finset (Fin n))
    (xHat : Fin n → ℝ) (i : Fin m) :
    qRepairSignedConstraintLB I F xHat i =
      (∑ j : Fin n, if 0 ≤ I.r i j then I.r i j * qRepairCurLower I F xHat j
          else I.r i j * qRepairCurUpper I F xHat j) +
        ∑ j : Fin n, ∑ k : Fin n,
          if 0 ≤ I.Q i j k then I.Q i j k * qRepairCurProdLower I F xHat j k
          else I.Q i j k * qRepairCurProdUpper I F xHat j k := by rfl
/-- Single-term `Q-REPAIR` step unfixing support `S` when `i` is violated within `maxUnfixed`. -/
noncomputable def qRepairTermStep (I : QCQP n m) (xHat : Fin n → ℝ) (maxUnfixed : ℕ) (i : Fin m)
    (state : Finset (Fin n) × Finset (Fin n)) (S : Finset (Fin n)) :
    Finset (Fin n) × Finset (Fin n) :=
  if I.b i < qRepairSignedConstraintLB I state.1 xHat i ∧
      (S ∩ state.1).Nonempty ∧ (state.2 ∪ S).card ≤ maxUnfixed then
    (state.1 \ S, state.2 ∪ S)
  else state
/-- Ordered linear `{j}` and quadratic `{j, k}` term supports appearing in constraint `i`. -/
noncomputable def constraintTermSupports (I : QCQP n m) (i : Fin m) : List (Finset (Fin n)) :=
  ((List.finRange n).filterMap fun j ↦
      @ite _ (I.r i j ≠ 0) (Classical.propDecidable _) (some ({j} : Finset (Fin n))) none) ++
    ((List.finRange n).flatMap fun j ↦ (List.finRange n).filterMap fun k ↦
      @ite _ (I.Q i j k ≠ 0) (Classical.propDecidable _) (some ({j, k} : Finset (Fin n))) none)
/-- Full `Q-REPAIR` loop iterating `qRepairTermStep` over both linear `{j}` and quadratic `{j, k}`
supports of each constraint (`Algorithm \ref{alg:qrepair}`). -/
noncomputable def qRepairLoop (I : QCQP n m) (xHat : Fin n → ℝ) (maxUnfixed : ℕ)
    (state : Finset (Fin n) × Finset (Fin n)) : Finset (Fin n) × Finset (Fin n) :=
  ((List.finRange m).flatMap fun i ↦ (constraintTermSupports I i).map fun S ↦ (i, S)).foldl
    (fun s p ↦ qRepairTermStep I xHat maxUnfixed p.1 s p.2) state

variable {I : QCQP n m} {F F' : Finset (Fin n)} {xHat x : Fin n → ℝ}
variable {φ : Matrix (Fin n) (Fin n) ℝ} {i : Fin m}

private theorem mem_constraintTermSupports_lin {j : Fin n} (hr : I.r i j ≠ 0) :
    ({j} : Finset (Fin n)) ∈ constraintTermSupports I i := by
  refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨j, List.mem_finRange j, ?_⟩)
  exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hr h

private theorem mem_constraintTermSupports_quad {j k : Fin n} (hQ : I.Q i j k ≠ 0) :
    ({j, k} : Finset (Fin n)) ∈ constraintTermSupports I i := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
    List.mem_filterMap.mpr ⟨k, List.mem_finRange k, ?_⟩⟩)
  exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hQ h

/-- When `I.r i ≥ 0` and `I.Q i ≥ 0`, `qRepairSignedConstraintLB` equals `qRepairConstraintLB`. -/
theorem qRepairSignedConstraintLB_eq_of_nonneg (hr : ∀ j : Fin n, 0 ≤ I.r i j)
    (hQ : ∀ j k : Fin n, 0 ≤ I.Q i j k) :
    qRepairSignedConstraintLB I F xHat i = qRepairConstraintLB I F xHat i := by
  rw [qRepairSignedConstraintLB_apply, qRepairConstraintLB_apply]; congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hr j) h
  · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (hQ j k) h
private theorem signed_mul_le {c lo hi v : ℝ} (hlo : lo ≤ v) (hhi : v ≤ hi) :
    (if 0 ≤ c then c * lo else c * hi) ≤ c * v := by
  split_ifs with hc
  exacts [mul_le_mul_of_nonneg_left hlo hc, mul_le_mul_of_nonpos_left hhi (le_of_not_ge hc)]
/-- Every McCormick subproblem-feasible pair `(x, φ)` satisfies
`qRepairSignedConstraintLB I F xHat i ≤ I.b i`. -/
theorem qRepairSignedConstraintLB_le_of_isMcCormickSubproblemFeasible
    (h : I.IsMcCormickSubproblemFeasible F xHat x φ) (i : Fin m) :
    qRepairSignedConstraintLB I F xHat i ≤ I.b i := by
  rcases QCQP.isMcCormickSubproblemFeasible_iff.mp h with ⟨hfb, hcon, hbox, hmc, hfix, _⟩
  have hb := (QCQP.inBox_iff_lowerVal_upperVal hfb).mp hbox
  have hcur : ∀ j, qRepairCurLower I F xHat j ≤ x j ∧ x j ≤ qRepairCurUpper I F xHat j :=
    fun j ↦ by
      by_cases hj : j ∈ F
      · simp [hj, (hfix j hj).1]
      · simp [hj, (hb j).1, (hb j).2]
  have hprod : ∀ j k, qRepairCurProdLower I F xHat j k ≤ φ j k ∧
      φ j k ≤ qRepairCurProdUpper I F xHat j k := fun j k ↦ by
    rw [qRepairCurProdLower_apply, qRepairCurProdUpper_apply]
    by_cases hjk : j ∈ F ∨ k ∈ F
    · have hmul : φ j k = x j * x k := hjk.elim
        (fun hj ↦ by rw [((hfix j hj).2 k).1, (hfix j hj).1])
        (fun hk ↦ by rw [((hfix k hk).2 j).2, (hfix k hk).1])
      rw [hmul]
      exact ⟨Optimization.mccormickBoxMin_le_mul (hcur j).1 (hcur j).2 (hcur k).1 (hcur k).2,
        Optimization.mul_le_mccormickBoxMax (hcur j).1 (hcur j).2 (hcur k).1 (hcur k).2⟩
    · push Not at hjk
      simp only [qRepairCurLower_apply, qRepairCurUpper_apply, hjk.1, hjk.2, ↓reduceIte]
      exact ⟨Optimization.mccormickBoxMin_le_of_isMcCormickProduct (hmc j k),
        Optimization.le_mccormickBoxMax_of_isMcCormickProduct (hmc j k)⟩
  have hlin : (∑ j, if 0 ≤ I.r i j then I.r i j * qRepairCurLower I F xHat j
      else I.r i j * qRepairCurUpper I F xHat j) ≤ I.r i ⬝ᵥ x := by
    rw [dotProduct]; exact Finset.sum_le_sum fun j _ ↦ signed_mul_le (hcur j).1 (hcur j).2
  have hquad : (∑ j, ∑ k, if 0 ≤ I.Q i j k then I.Q i j k * qRepairCurProdLower I F xHat j k
      else I.Q i j k * qRepairCurProdUpper I F xHat j k) ≤ ∑ j, ∑ k, I.Q i j k * φ j k :=
    Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
      signed_mul_le (hprod j k).1 (hprod j k).2
  rw [qRepairSignedConstraintLB_apply]; linarith [hcon i]
/-- Unconditional signed `Q-REPAIR` infeasibility certificate for the McCormick subproblem. -/
theorem not_isMcCormickSubproblemFeasible_of_lt_qRepairSignedConstraintLB
    (hlt : I.b i < qRepairSignedConstraintLB I F xHat i) :
    ¬ I.IsMcCormickSubproblemFeasible F xHat x φ :=
  fun h ↦ (qRepairSignedConstraintLB_le_of_isMcCormickSubproblemFeasible h i).not_gt hlt
/-- Nonnegative-coefficient `Q-REPAIR` infeasibility certificate ruling out McCormick, continuous,
and mixed-integer subproblem feasibility when `I.b i < qRepairConstraintLB I F xHat i`. -/
theorem not_subproblemFeasible_of_lt_qRepairConstraintLB (hfb : I.HasFiniteBox)
    (hr : ∀ j : Fin n, 0 ≤ I.r i j) (hQ : ∀ j k : Fin n, 0 ≤ I.Q i j k)
    (hlt : I.b i < qRepairConstraintLB I F xHat i) :
    (∀ x φ, ¬ I.IsMcCormickSubproblemFeasible F xHat x φ) ∧
      (∀ x, ¬ I.IsSubproblemContFeasible F xHat x) ∧ (∀ x, ¬ I.IsSubproblemFeasible F xHat x) := by
  rw [← qRepairSignedConstraintLB_eq_of_nonneg hr hQ] at hlt
  have hmc : ∀ x φ, ¬ I.IsMcCormickSubproblemFeasible F xHat x φ :=
    fun _ _ ↦ not_isMcCormickSubproblemFeasible_of_lt_qRepairSignedConstraintLB hlt
  exact ⟨hmc, fun x hx ↦ hmc x _
      (QCQP.isMcCormickSubproblemFeasible_of_isSubproblemContFeasible hfb hx),
    fun x hx ↦ hmc x _
      (QCQP.isMcCormickSubproblemFeasible_of_isSubproblemContFeasible hfb
        hx.isSubproblemContFeasible)⟩

/-- When `I.HasFiniteBox`, `I.InBox xHat`, and `F' ⊆ F`, unfixing variables decreases
`qRepairSignedConstraintLB`. -/
theorem qRepairSignedConstraintLB_mono_fixed (hfb : I.HasFiniteBox) (hxHat : I.InBox xHat)
    (hsub : F' ⊆ F) (i : Fin m) :
    qRepairSignedConstraintLB I F' xHat i ≤ qRepairSignedConstraintLB I F xHat i := by
  have hbox : ∀ j, qRepairCurLower I F' xHat j ≤ qRepairCurLower I F xHat j ∧
      qRepairCurUpper I F xHat j ≤ qRepairCurUpper I F' xHat j ∧
      qRepairCurLower I F xHat j ≤ qRepairCurUpper I F xHat j := fun j ↦ by
    obtain ⟨hl, hu⟩ := (QCQP.inBox_iff_lowerVal_upperVal hfb).mp hxHat j
    by_cases hj' : j ∈ F'
    · simp [hj', hsub hj']
    · by_cases hj : j ∈ F <;> simp [hj', hj, hl, hu, hl.trans hu]
  rw [qRepairSignedConstraintLB_apply, qRepairSignedConstraintLB_apply]
  refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_)
    (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_)
  · split_ifs with hc
    exacts [mul_le_mul_of_nonneg_left (hbox j).1 hc,
      mul_le_mul_of_nonpos_left (hbox j).2.1 (le_of_not_ge hc)]
  · split_ifs with hc
    exacts [mul_le_mul_of_nonneg_left (Optimization.mccormickBoxMin_mono_subbox (hbox j).1
        (hbox j).2.1 (hbox k).1 (hbox k).2.1 (hbox j).2.2 (hbox k).2.2) hc,
      mul_le_mul_of_nonpos_left (Optimization.mccormickBoxMax_anti_subbox (hbox j).1
        (hbox j).2.1 (hbox k).1 (hbox k).2.1 (hbox j).2.2 (hbox k).2.2) (le_of_not_ge hc)]

/-- When `I.HasFiniteBox`, `I.InBox xHat`, `I.r i ≥ 0`, `I.Q i ≥ 0`, and `F' ⊆ F`,
`qRepairConstraintLB` decreases. -/
theorem qRepairConstraintLB_mono_fixed (hfb : I.HasFiniteBox) (hxHat : I.InBox xHat)
    (hr : ∀ j : Fin n, 0 ≤ I.r i j) (hQ : ∀ j k : Fin n, 0 ≤ I.Q i j k) (hsub : F' ⊆ F) :
    qRepairConstraintLB I F' xHat i ≤ qRepairConstraintLB I F xHat i := by
  rw [← qRepairSignedConstraintLB_eq_of_nonneg hr hQ,
    ← qRepairSignedConstraintLB_eq_of_nonneg hr hQ]
  exact qRepairSignedConstraintLB_mono_fixed hfb hxHat hsub i

private theorem foldl_termStep_inv (I : QCQP n m) (xHat : Fin n → ℝ) (maxUnfixed : ℕ)
    (ps : List (Fin m × Finset (Fin n))) (st : Finset (Fin n) × Finset (Fin n)) :
    let st' := ps.foldl (fun s p ↦ qRepairTermStep I xHat maxUnfixed p.1 s p.2) st
    st'.1 ⊆ st.1 ∧ st.2 ⊆ st'.2 ∧
      (Disjoint st.1 st.2 ∧ st.1 ∪ st.2 = Finset.univ →
        Disjoint st'.1 st'.2 ∧ st'.1 ∪ st'.2 = Finset.univ) ∧
      (st.2.card ≤ maxUnfixed → st'.2.card ≤ maxUnfixed) := by
  induction ps generalizing st with
  | nil => exact ⟨Finset.Subset.refl _, Finset.Subset.refl _, id, id⟩
  | cons p ps ih =>
    simp only [List.foldl_cons]
    have h1 : let s1 := qRepairTermStep I xHat maxUnfixed p.1 st p.2
        s1.1 ⊆ st.1 ∧ st.2 ⊆ s1.2 ∧
          (Disjoint st.1 st.2 ∧ st.1 ∪ st.2 = Finset.univ →
            Disjoint s1.1 s1.2 ∧ s1.1 ∪ s1.2 = Finset.univ) ∧
          (st.2.card ≤ maxUnfixed → s1.2.card ≤ maxUnfixed) := by
      dsimp only [qRepairTermStep]; split_ifs with hcond
      · refine ⟨Finset.sdiff_subset, Finset.subset_union_left, fun ⟨hdisj, huniv⟩ ↦
          ⟨Finset.disjoint_union_right.mpr ⟨hdisj.mono_left Finset.sdiff_subset,
            Finset.sdiff_disjoint⟩, ?_⟩, fun _ ↦ hcond.2.2⟩
        ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true]
        by_cases hvS : v ∈ p.2
        · exact Or.inr (Or.inr hvS)
        · exact (by simpa [← huniv] using Finset.mem_univ v : v ∈ st.1 ∨ v ∈ st.2).imp
            (fun hv1 ↦ ⟨hv1, hvS⟩) Or.inl
      · exact ⟨Finset.Subset.refl _, Finset.Subset.refl _, id, id⟩
    obtain ⟨ih1, ih2, ihp, ihc⟩ := ih (qRepairTermStep I xHat maxUnfixed p.1 st p.2)
    exact ⟨ih1.trans h1.1, h1.2.1.trans ih2, ihp ∘ h1.2.2.1, ihc ∘ h1.2.2.2⟩

/-- `qRepairLoop` shrinks `F`, expands `U`, preserves `Disjoint F U ∧ F ∪ U = Finset.univ`, and
maintains `U'.card ≤ maxUnfixed`. -/
theorem qRepairLoop_invariants (I : QCQP n m) (xHat : Fin n → ℝ) (maxUnfixed : ℕ)
    (st : Finset (Fin n) × Finset (Fin n)) :
    let st' := qRepairLoop I xHat maxUnfixed st
    st'.1 ⊆ st.1 ∧ st.2 ⊆ st'.2 ∧
      (Disjoint st.1 st.2 ∧ st.1 ∪ st.2 = Finset.univ →
        Disjoint st'.1 st'.2 ∧ st'.1 ∪ st'.2 = Finset.univ) ∧
      (st.2.card ≤ maxUnfixed → st'.2.card ≤ maxUnfixed) :=
  foldl_termStep_inv I xHat maxUnfixed _ st

/-- Uncapped `Q-REPAIR` bound-restoration theorem: when `I.HasFiniteBox`, `I.InBox xHat`, and
`n ≤ maxUnfixed`, every constraint `i` with `qRepairSignedConstraintLB I ∅ xHat i ≤ I.b i` satisfies
`qRepairSignedConstraintLB I (qRepairLoop I xHat maxUnfixed st).1 xHat i ≤ I.b i`. -/
theorem qRepairSignedConstraintLB_qRepairLoop_le {maxUnfixed : ℕ} (hfb : I.HasFiniteBox)
    (hxHat : I.InBox xHat) (hcap : n ≤ maxUnfixed) (st : Finset (Fin n) × Finset (Fin n))
    (hempty : qRepairSignedConstraintLB I ∅ xHat i ≤ I.b i) :
    qRepairSignedConstraintLB I (qRepairLoop I xHat maxUnfixed st).1 xHat i ≤ I.b i := by
  by_contra! hlt
  have hunf : ∀ (ps : List (Fin m × Finset (Fin n))) (s₀ : Finset (Fin n) × Finset (Fin n)),
      I.b i < qRepairSignedConstraintLB I
        (ps.foldl (fun s p ↦ qRepairTermStep I xHat maxUnfixed p.1 s p.2) s₀).1 xHat i →
      ∀ S : Finset (Fin n), (i, S) ∈ ps → ∀ v ∈ S,
        v ∉ (ps.foldl (fun s p ↦ qRepairTermStep I xHat maxUnfixed p.1 s p.2) s₀).1 := by
    intro ps; induction ps with
    | nil => intro _ _ _ h; cases h
    | cons p ps ih =>
      intro s₀ hltp S hS v hvS
      simp only [List.foldl_cons, List.mem_cons] at hltp hS ⊢
      let s₁ := qRepairTermStep I xHat maxUnfixed p.1 s₀ p.2
      have hsub1 := (foldl_termStep_inv I xHat maxUnfixed ps s₁).1
      rcases hS with rfl | hps
      · intro hvF; have hv1 : v ∈ s₁.1 := hsub1 hvF
        have hsub0 : s₁.1 ⊆ s₀.1 := (foldl_termStep_inv I xHat maxUnfixed [(i, S)] s₀).1
        have hlt0 :=
          hltp.trans_le (qRepairSignedConstraintLB_mono_fixed hfb hxHat (hsub1.trans hsub0) i)
        have hcard : (s₀.2 ∪ S).card ≤ maxUnfixed :=
          (Finset.card_le_univ _).trans (by simpa using hcap)
        dsimp only [s₁, qRepairTermStep] at hv1; split_ifs at hv1 with hcond
        · exact (Finset.mem_sdiff.mp hv1).2 hvS
        · exact hcond ⟨hlt0, ⟨v, Finset.mem_inter.mpr ⟨hvS, hv1⟩⟩, hcard⟩
      · exact ih s₁ hltp S hps v hvS
  set F₁ := (qRepairLoop I xHat maxUnfixed st).1
  have hnotLin : ∀ j, I.r i j ≠ 0 → j ∉ F₁ := fun j hj ↦ hunf _ st hlt {j}
    (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_map.mpr ⟨{j}, mem_constraintTermSupports_lin hj, rfl⟩⟩) j
    (Finset.mem_singleton_self j)
  have hnotQuad : ∀ j k, I.Q i j k ≠ 0 → j ∉ F₁ ∧ k ∉ F₁ := fun j k hjk ↦
    have hmem : (i, ({j, k} : Finset (Fin n))) ∈
        (List.finRange m).flatMap fun i' ↦ (constraintTermSupports I i').map fun S ↦ (i', S) :=
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_map.mpr ⟨{j, k}, mem_constraintTermSupports_quad hjk, rfl⟩⟩
    ⟨hunf _ st hlt {j, k} hmem j (by simp), hunf _ st hlt {j, k} hmem k (by simp)⟩
  have heq : qRepairSignedConstraintLB I F₁ xHat i = qRepairSignedConstraintLB I ∅ xHat i := by
    rw [qRepairSignedConstraintLB_apply, qRepairSignedConstraintLB_apply]; congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hr0 : I.r i j = 0
      · simp [hr0]
      · simp [hnotLin j hr0]
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hQ0 : I.Q i j k = 0
      · simp [hQ0]
      · obtain ⟨hj, hk⟩ := hnotQuad j k hQ0
        simp [qRepairCurProdLower_apply, qRepairCurProdUpper_apply, hj, hk]
  linarith
end QRepair

/-! ### Dense, sparse ACP, and adaptive neighborhood partitioning -/

/-- Dense variable-based neighborhood partition slicing `perm` into blocks of size `≤ sMax`. -/
def denseVarPartition (perm : Equiv.Perm (Fin n)) (sMax : ℕ) : List (Finset (Fin n)) :=
  (List.range ((n + sMax - 1) / sMax)).map fun b ↦
    Finset.univ.filter fun j : Fin n ↦ (perm.symm j).1 / sMax = b
/-- Every block emitted by `denseVarPartition perm sMax` (`0 < sMax`) has size at most `sMax`. -/
theorem card_le_of_mem_denseVarPartition {perm : Equiv.Perm (Fin n)} {sMax : ℕ} (hsMax : 0 < sMax)
    {B : Finset (Fin n)} (hB : B ∈ denseVarPartition perm sMax) : B.card ≤ sMax := by
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hB
  let f : Fin n → Fin sMax := fun j ↦ ⟨(perm.symm j).1 % sMax, Nat.mod_lt _ hsMax⟩
  refine (Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) ?_).trans_eq (by simp)
  intro j₁ hj₁ j₂ hj₂ hfeq
  have hmod : (perm.symm j₁).1 % sMax = (perm.symm j₂).1 % sMax := congrArg Fin.val hfeq
  have h1 := Nat.div_add_mod (perm.symm j₁).1 sMax
  have h2 := Nat.div_add_mod (perm.symm j₂).1 sMax
  rw [(Finset.mem_filter.mp hj₁).2] at h1; rw [(Finset.mem_filter.mp hj₂).2, ← hmod] at h2
  exact perm.symm.injective (Fin.ext (h1.symm.trans h2))
/-- Neighborhoods in `denseVarPartition perm sMax` are pairwise disjoint. -/
theorem pairwise_disjoint_denseVarPartition (perm : Equiv.Perm (Fin n)) (sMax : ℕ) :
    (denseVarPartition perm sMax).Pairwise Disjoint := by
  rw [denseVarPartition, List.pairwise_map]
  refine List.nodup_range.imp fun {b₁ b₂} hne ↦ Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ hne ?_
  have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2; omega
/-- When `0 < sMax`, every variable `j : Fin n` belongs to a unique block of `denseVarPartition`. -/
theorem existsUnique_mem_denseVarPartition {perm : Equiv.Perm (Fin n)} {sMax : ℕ}
    (hsMax : 0 < sMax) (j : Fin n) :
    ∃! B : Finset (Fin n), B ∈ denseVarPartition perm sMax ∧ j ∈ B := by
  let b := (perm.symm j).1 / sMax
  have hlt : b < (n + sMax - 1) / sMax := Nat.lt_of_succ_le
    ((Nat.le_div_iff_mul_le hsMax).mpr (by
      have hjlt := (perm.symm j).2
      have hmul : b * sMax ≤ (perm.symm j).1 := Nat.div_mul_le_self _ _
      rw [Nat.succ_mul]; omega))
  refine ⟨Finset.univ.filter fun k : Fin n ↦ (perm.symm k).1 / sMax = b,
    ⟨List.mem_map.mpr ⟨b, List.mem_range.mpr hlt, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩, fun B ⟨hB, hjB⟩ ↦ ?_⟩
  obtain ⟨b', _, rfl⟩ := List.mem_map.mp hB
  have hb' : b' = b := by have := (Finset.mem_filter.mp hjB).2; omega
  subst hb'; rfl
/-- When `0 < sMax`, the blocks of `denseVarPartition perm sMax` cover `Finset.univ`. -/
theorem foldr_union_denseVarPartition {perm : Equiv.Perm (Fin n)} {sMax : ℕ} (hsMax : 0 < sMax) :
    (denseVarPartition perm sMax).foldr (· ∪ ·) ∅ = Finset.univ := by
  ext j; simp only [Finset.mem_univ, iff_true]
  obtain ⟨B, ⟨hB, hjB⟩, _⟩ := existsUnique_mem_denseVarPartition hsMax j
  generalize denseVarPartition perm sMax = L at hB
  induction L with
  | nil => cases hB
  | cons hd tl ih =>
    simp only [List.foldr_cons, Finset.mem_union]
    exact (List.mem_cons.mp hB).elim (fun h ↦ Or.inl (h ▸ hjB)) (Or.inr ∘ ih)

private def acpChunks (sMax : ℕ) (cur : Finset (Fin n)) : List (Fin n) → List (Finset (Fin n))
  | [] => if cur.Nonempty then [cur] else []
  | j :: vs =>
      if (insert j cur).card ≤ sMax then acpChunks sMax (insert j cur) vs
      else cur :: acpChunks sMax {j} vs
private theorem acpChunks_spec {sMax : ℕ} (hsMax : 0 < sMax) :
    ∀ (vs : List (Fin n)) (cur : Finset (Fin n)), cur.card ≤ sMax →
      (∀ B ∈ acpChunks sMax cur vs, B.card ≤ sMax) ∧
        ∀ v, (∃ B ∈ acpChunks sMax cur vs, v ∈ B) ↔ v ∈ cur ∨ v ∈ vs
  | [], cur, hcur => by
      dsimp only [acpChunks]; split_ifs with hne
      · exact ⟨fun B hB ↦ (List.mem_singleton.mp hB) ▸ hcur, fun v ↦ by simp⟩
      · exact ⟨by simp, fun v ↦ ⟨by simp, fun hv ↦ absurd ⟨v, hv.resolve_right (by simp)⟩ hne⟩⟩
  | j :: vs, cur, hcur => by
      dsimp only [acpChunks]; split_ifs with hfit
      · obtain ⟨hc, hcov⟩ := acpChunks_spec hsMax vs (insert j cur) hfit
        refine ⟨hc, fun v ↦ (hcov v).trans ?_⟩; simp [or_left_comm, or_assoc]
      · obtain ⟨hc, hcov⟩ := acpChunks_spec hsMax vs {j} (by simp [Nat.succ_le_of_lt hsMax])
        refine ⟨fun B hB ↦ (List.mem_cons.mp hB).elim (fun h ↦ h ▸ hcur) (hc B), fun v ↦ ?_⟩
        simp only [List.mem_cons, exists_eq_or_imp, hcov v, Finset.mem_singleton]

namespace QCQP
/-- Sparse `ACP` partition streaming active constraint variables into blocks of size `≤ sMax`. -/
noncomputable def acpPartition (I : QCQP n m) (cOrder : List (Fin m)) (sMax : ℕ) :
    List (Finset (Fin n)) :=
  acpChunks sMax ∅ (cOrder.flatMap fun i ↦ (I.constraintVars i).sort (· ≤ ·))
/-- Every neighborhood emitted by `QCQP.acpPartition` (`0 < sMax`) has cardinality `≤ sMax`. -/
theorem card_le_of_mem_acpPartition {I : QCQP n m} {cOrder : List (Fin m)} {sMax : ℕ}
    (hsMax : 0 < sMax) {B : Finset (Fin n)} (hB : B ∈ I.acpPartition cOrder sMax) :
    B.card ≤ sMax :=
  (acpChunks_spec hsMax _ ∅ (by simp)).1 B hB
/-- `j` lies in some `QCQP.acpPartition` block iff `j ∈ I.constraintVars i` (`i ∈ cOrder`). -/
theorem exists_mem_acpPartition_iff {I : QCQP n m} {cOrder : List (Fin m)} {sMax : ℕ}
    (hsMax : 0 < sMax) {j : Fin n} :
    (∃ B ∈ I.acpPartition cOrder sMax, j ∈ B) ↔ ∃ i ∈ cOrder, j ∈ I.constraintVars i :=
  ((acpChunks_spec hsMax _ ∅ (by simp)).2 j).trans
    (by simp only [Finset.notMem_empty, false_or, List.mem_flatMap, Finset.mem_sort])
/-- Every `j ∈ I.constraintVars i` (`i ∈ cOrder`) belongs to a block of `I.acpPartition`. -/
theorem exists_mem_acpPartition_of_mem_constraintVars {I : QCQP n m} {cOrder : List (Fin m)}
    {sMax : ℕ} (hsMax : 0 < sMax) {i : Fin m} (hi : i ∈ cOrder) {j : Fin n}
    (hj : j ∈ I.constraintVars i) : ∃ B ∈ I.acpPartition cOrder sMax, j ∈ B :=
  (I.exists_mem_acpPartition_iff hsMax).mpr ⟨i, hi, hj⟩
/-- Adaptive partition choosing `denseVarPartition` above `threshold` and `acpPartition` below. -/
noncomputable def adaptivePartition (I : QCQP n m) (threshold : ℝ)
    (perm : Equiv.Perm (Fin n)) (cOrder : List (Fin m)) (sMax : ℕ) : List (Finset (Fin n)) :=
  if threshold < I.avgConstraintDensity then denseVarPartition perm sMax
  else I.acpPartition cOrder sMax
/-- Every neighborhood in `QCQP.adaptivePartition` (`0 < sMax`) has cardinality at most `sMax`. -/
theorem card_le_of_mem_adaptivePartition {I : QCQP n m} {threshold : ℝ}
    {perm : Equiv.Perm (Fin n)} {cOrder : List (Fin m)} {sMax : ℕ} (hsMax : 0 < sMax)
    {B : Finset (Fin n)} (hB : B ∈ I.adaptivePartition threshold perm cOrder sMax) :
    B.card ≤ sMax := by
  rw [adaptivePartition] at hB; split_ifs at hB
  exacts [card_le_of_mem_denseVarPartition hsMax hB, I.card_le_of_mem_acpPartition hsMax hB]
end QCQP

/-! ### Neighborhood crossover, coupling witness, and Parallel Neighborhood Optimization -/

section PNO
private theorem better_refl (I : QCQP n m) (x : Fin n → ℝ) : I.IsBetterOrEqual x x := by
  rcases h : I.sense with _ | _ <;> simp [h]
private theorem better_trans {I : QCQP n m} {x y z : Fin n → ℝ}
    (hxy : I.IsBetterOrEqual x y) (hyz : I.IsBetterOrEqual y z) : I.IsBetterOrEqual x z := by
  rcases h : I.sense with _ | _
  · rw [QCQP.isBetterOrEqual_of_min h] at hxy hyz ⊢; exact hxy.trans hyz
  · rw [QCQP.isBetterOrEqual_of_max h] at hxy hyz ⊢; exact hyz.trans hxy
private theorem better_total (I : QCQP n m) (x y : Fin n → ℝ) :
    I.IsBetterOrEqual x y ∨ I.IsBetterOrEqual y x := by
  rcases h : I.sense with _ | _ <;> simp [h, le_total]

/-- Coordinatewise neighborhood crossover taking `x₁` on `N₁` and `x₂` on `N₁ᶜ`. -/
def crossoverPoint (N₁ : Finset (Fin n)) (x₁ x₂ : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i ∈ N₁ then x₁ i else x₂ i
@[simp, grind =] theorem crossoverPoint_apply (N₁ : Finset (Fin n)) (x₁ x₂ : Fin n → ℝ)
    (i : Fin n) : crossoverPoint N₁ x₁ x₂ i = if i ∈ N₁ then x₁ i else x₂ i := by rfl
/-- Neighborhood crossover preserves coordinatewise box bounds `QCQP.InBox`. -/
theorem inBox_crossoverPoint {I : QCQP n m} (N₁ : Finset (Fin n)) {x₁ x₂ : Fin n → ℝ}
    (hx₁ : I.InBox x₁) (hx₂ : I.InBox x₂) : I.InBox (crossoverPoint N₁ x₁ x₂) := by
  rw [QCQP.inBox_iff] at hx₁ hx₂ ⊢; intro i; by_cases hi : i ∈ N₁ <;> simp [hi, hx₁ i, hx₂ i]
/-- Neighborhood crossover preserves integrality constraints `QCQP.IsIntegralOn`. -/
theorem isIntegralOn_crossoverPoint {I : QCQP n m} (N₁ : Finset (Fin n)) {x₁ x₂ : Fin n → ℝ}
    (hx₁ : I.IsIntegralOn x₁) (hx₂ : I.IsIntegralOn x₂) :
    I.IsIntegralOn (crossoverPoint N₁ x₁ x₂) := by
  rw [QCQP.isIntegralOn_iff] at hx₁ hx₂ ⊢
  intro i hi; by_cases hiN : i ∈ N₁ <;> simp [hiN, hx₁ i hi, hx₂ i hi]

/-- Concrete two-variable BQCP witness where `x₁` and `x₂` are feasible, `crossoverPoint {0} x₁ x₂`
violates the coupling constraint, `Q-REPAIR` detects infeasibility, and `qRepairLoop` restores it.
-/
theorem exists_crossoverPoint_infeasible_detected_by_qRepair :
    ∃ (I : QCQP 2 1) (x₁ x₂ : Fin 2 → ℝ),
      I.IsFeasible x₁ ∧ I.IsFeasible x₂ ∧
        ¬ I.IsContFeasible (crossoverPoint {0} x₁ x₂) ∧
        I.b 0 < qRepairConstraintLB I Finset.univ (crossoverPoint {0} x₁ x₂) 0 ∧
        qRepairConstraintLB I
          (qRepairLoop I (crossoverPoint {0} x₁ x₂) 2 (Finset.univ, ∅)).1
          (crossoverPoint {0} x₁ x₂) 0 ≤ I.b 0 := by
  let I : QCQP 2 1 := ⟨.min, 0, 0, fun _ ↦ Matrix.of fun j k ↦ if j = 0 ∧ k = 1 then 1 else 0,
    fun _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ ((0 : ℝ) : WithBot ℝ),
    fun _ ↦ ((1 : ℝ) : WithTop ℝ), Finset.univ⟩
  let x₁ : Fin 2 → ℝ := ![1, 0]; let x₂ : Fin 2 → ℝ := ![0, 1]
  have hB : I.IsBQCP := QCQP.isBQCP_iff.mpr ⟨rfl, rfl, rfl⟩
  have hbin₁ : I.InBox x₁ ∧ I.IsIntegralOn x₁ :=
    (QCQP.inBox_and_isIntegralOn_iff_isBinaryVec_of_isBQCP hB).mpr fun i ↦ by
      fin_cases i <;> simp [x₁]
  have hbin₂ : I.InBox x₂ ∧ I.IsIntegralOn x₂ :=
    (QCQP.inBox_and_isIntegralOn_iff_isBinaryVec_of_isBQCP hB).mpr fun i ↦ by
      fin_cases i <;> simp [x₂]
  have hf₁ : I.IsFeasible x₁ := QCQP.isFeasible_iff.mpr ⟨QCQP.isContFeasible_iff.mpr ⟨fun k ↦ by
    fin_cases k; simp [QCQP.evalCon_apply, I, x₁, Fin.sum_univ_two, dotProduct, mulVec],
    hbin₁.1⟩, hbin₁.2⟩
  have hf₂ : I.IsFeasible x₂ := QCQP.isFeasible_iff.mpr ⟨QCQP.isContFeasible_iff.mpr ⟨fun k ↦ by
    fin_cases k; simp [QCQP.evalCon_apply, I, x₂, Fin.sum_univ_two, dotProduct, mulVec],
    hbin₂.1⟩, hbin₂.2⟩
  let xc := crossoverPoint ({0} : Finset (Fin 2)) x₁ x₂
  have hxc : xc 0 = 1 ∧ xc 1 = 1 := ⟨by simp [xc, x₁], by simp [xc, x₂]⟩
  have hinfeas : ¬ I.IsContFeasible xc := fun hc ↦ by
    have h0 := (QCQP.isContFeasible_iff.mp hc).1 0
    simp only [QCQP.evalCon_apply, I, Fin.sum_univ_two, dotProduct, mulVec, of_apply, Fin.isValue,
      hxc.1, hxc.2] at h0; norm_num at h0
  have hdetect : I.b 0 < qRepairConstraintLB I Finset.univ xc 0 := by
    simp only [qRepairConstraintLB_apply, qRepairCurLower_apply, qRepairCurProdLower_apply,
      qRepairCurUpper_apply, Finset.mem_univ, ↓reduceIte, Optimization.mccormickBoxMin_def,
      Fin.sum_univ_two, Fin.isValue, hxc.1, hxc.2, I]; norm_num
  have hr : ∀ j : Fin 2, 0 ≤ I.r 0 j := fun _ ↦ zero_le_one
  have hQ : ∀ j k : Fin 2, 0 ≤ I.Q 0 j k := fun j k ↦ by fin_cases j <;> fin_cases k <;> simp [I]
  refine ⟨I, x₁, x₂, hf₁, hf₂, hinfeas, hdetect, ?_⟩
  rw [← qRepairSignedConstraintLB_eq_of_nonneg hr hQ]
  refine qRepairSignedConstraintLB_qRepairLoop_le hB.hasFiniteBox
    (inBox_crossoverPoint _ hbin₁.1 hbin₂.1) le_rfl (Finset.univ, ∅) ?_
  rw [qRepairSignedConstraintLB_eq_of_nonneg hr hQ]
  have hl0 : ∀ j, I.lowerVal j = 0 := fun _ ↦ QCQP.lowerVal_coe rfl
  have hu1 : ∀ j, I.upperVal j = 1 := fun _ ↦ QCQP.upperVal_coe rfl
  simp only [qRepairConstraintLB_apply, qRepairCurLower_apply, qRepairCurProdLower_apply,
    qRepairCurUpper_apply, Finset.notMem_empty, ↓reduceIte, Optimization.mccormickBoxMin_def,
    Fin.sum_univ_two, Fin.isValue, hl0, hu1, I]
  norm_num

/-- Contract for a local subproblem solver `search U x`: whenever `(Uᶜ, x)` is feasible it returns
a subproblem-feasible point, and whenever `x` is already feasible it preserves or improves the
objective. -/
def IsImprovingSubproblemSolver (I : QCQP n m)
    (search : Finset (Fin n) → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ (U : Finset (Fin n)) (x : Fin n → ℝ),
    ((∃ y, I.IsSubproblemFeasible Uᶜ x y) → I.IsSubproblemFeasible Uᶜ x (search U x)) ∧
      (I.IsFeasible x → I.IsBetterOrEqual (search U x) x)

@[simp, grind =]
theorem isImprovingSubproblemSolver_iff {I : QCQP n m}
    {search : Finset (Fin n) → (Fin n → ℝ) → (Fin n → ℝ)} :
    IsImprovingSubproblemSolver I search ↔ ∀ (U : Finset (Fin n)) (x : Fin n → ℝ),
      ((∃ y, I.IsSubproblemFeasible Uᶜ x y) → I.IsSubproblemFeasible Uᶜ x (search U x)) ∧
        (I.IsFeasible x → I.IsBetterOrEqual (search U x) x) := by rfl

/-- Every `QCQP` admits a local solver satisfying `IsImprovingSubproblemSolver`. -/
theorem exists_improvingSubproblemSolver (I : QCQP n m) :
    ∃ search : Finset (Fin n) → (Fin n → ℝ) → (Fin n → ℝ),
      IsImprovingSubproblemSolver I search := by
  classical
  let search : Finset (Fin n) → (Fin n → ℝ) → (Fin n → ℝ) := fun U x ↦
    if h : ∃ y, I.IsSubproblemFeasible Uᶜ x y then
      if I.IsFeasible x then
        if I.IsBetterOrEqual h.choose x then h.choose else x
      else h.choose
    else x
  refine ⟨search, fun U x ↦ ⟨fun h ↦ ?_, fun hx ↦ ?_⟩⟩
  · dsimp only [search]
    split_ifs with hfx hbx
    · exact h.choose_spec
    · exact hfx.isSubproblemFeasible_self Uᶜ
    · exact h.choose_spec
  · have h : ∃ y, I.IsSubproblemFeasible Uᶜ x y := ⟨x, hx.isSubproblemFeasible_self Uᶜ⟩
    dsimp only [search]
    split_ifs with hbx
    · exact hbx
    · exact better_refl I x

/-- Sense-ordered neighborhood crossover candidate taking `x₁` on `N₁` when `x₁` is at least
as good as `x₂`, and `x₂` on `N₂` otherwise. -/
noncomputable def crossoverCandidate (I : QCQP n m) (N₁ N₂ : Finset (Fin n))
    (x₁ x₂ : Fin n → ℝ) : Fin n → ℝ :=
  @ite _ (I.IsBetterOrEqual x₁ x₂) (Classical.propDecidable _)
    (crossoverPoint N₁ x₁ x₂) (crossoverPoint N₂ x₂ x₁)

theorem crossoverCandidate_def (I : QCQP n m) (N₁ N₂ : Finset (Fin n)) (x₁ x₂ : Fin n → ℝ) :
    crossoverCandidate I N₁ N₂ x₁ x₂ =
      @ite _ (I.IsBetterOrEqual x₁ x₂) (Classical.propDecidable _)
        (crossoverPoint N₁ x₁ x₂) (crossoverPoint N₂ x₂ x₁) := by rfl

/-- Unfixed search neighborhood produced by `qRepairLoop` after crossover
(`Alg. \ref{alg:crossover}`). -/
noncomputable def crossoverRepairNeighborhood (I : QCQP n m) (sMax : ℕ)
    (N₁ N₂ : Finset (Fin n)) (x₁ x₂ : Fin n → ℝ) : Finset (Fin n) :=
  (qRepairLoop I (crossoverCandidate I N₁ N₂ x₁ x₂) sMax (Finset.univ, ∅)).2

/-- Sense-ordered neighborhood crossover followed by `qRepairLoop` and `search`. -/
noncomputable def crossoverAndRepair (I : QCQP n m) (sMax : ℕ)
    (search : Finset (Fin n) → (Fin n → ℝ) → (Fin n → ℝ)) (N₁ N₂ : Finset (Fin n))
    (x₁ x₂ : Fin n → ℝ) : Fin n → ℝ :=
  search (crossoverRepairNeighborhood I sMax N₁ N₂ x₁ x₂) (crossoverCandidate I N₁ N₂ x₁ x₂)

/-- Whenever `search` satisfies `IsImprovingSubproblemSolver` and the `Q-REPAIR`ed crossover
subproblem is nonempty, `crossoverAndRepair` returns a feasible point of that subproblem. -/
theorem isSubproblemFeasible_crossoverAndRepair {I : QCQP n m} {sMax : ℕ}
    {search : Finset (Fin n) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hsol : IsImprovingSubproblemSolver I search) {N₁ N₂ : Finset (Fin n)} {x₁ x₂ : Fin n → ℝ}
    (hfeas : ∃ y, I.IsSubproblemFeasible
      (crossoverRepairNeighborhood I sMax N₁ N₂ x₁ x₂)ᶜ
      (crossoverCandidate I N₁ N₂ x₁ x₂) y) :
    I.IsSubproblemFeasible (crossoverRepairNeighborhood I sMax N₁ N₂ x₁ x₂)ᶜ
      (crossoverCandidate I N₁ N₂ x₁ x₂) (crossoverAndRepair I sMax search N₁ N₂ x₁ x₂) :=
  (hsol _ _).1 hfeas

/-- Whenever `search` satisfies `IsImprovingSubproblemSolver` and the `Q-REPAIR`ed crossover
subproblem is feasible, `crossoverAndRepair` restores global feasibility `I.IsFeasible`. -/
theorem isFeasible_crossoverAndRepair {I : QCQP n m} {sMax : ℕ}
    {search : Finset (Fin n) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hsol : IsImprovingSubproblemSolver I search) {N₁ N₂ : Finset (Fin n)} {x₁ x₂ : Fin n → ℝ}
    (hfeas : ∃ y, I.IsSubproblemFeasible
      (crossoverRepairNeighborhood I sMax N₁ N₂ x₁ x₂)ᶜ
      (crossoverCandidate I N₁ N₂ x₁ x₂) y) :
    I.IsFeasible (crossoverAndRepair I sMax search N₁ N₂ x₁ x₂) :=
  (QCQP.isSubproblemFeasible_iff.mp (isSubproblemFeasible_crossoverAndRepair hsol hfeas)).1

private def mapPairs {α β : Type*} (f : α → α → β) : List α → List β
  | a :: b :: rest => f a b :: mapPairs f rest
  | _ => []
private theorem exists_of_mem_mapPairs {α β : Type*} {f : α → α → β} :
    ∀ {xs : List α} {y : β}, y ∈ mapPairs f xs → ∃ a b, y = f a b
  | [], _, h => by cases h
  | [_], _, h => by cases h
  | a :: b :: _, _, h => (List.mem_cons.mp h).elim (fun hy ↦ ⟨a, b, hy⟩) exists_of_mem_mapPairs

/-- Pairwise crossover across consecutive pairs producing `⌊l / 2⌋` repaired candidates. -/
noncomputable def pairwiseCrossovers (I : QCQP n m) (sMax : ℕ)
    (search : Finset (Fin n) → (Fin n → ℝ) → (Fin n → ℝ))
    (pairs : List (Finset (Fin n) × (Fin n → ℝ))) : List (Fin n → ℝ) :=
  mapPairs (fun p₁ p₂ ↦ crossoverAndRepair I sMax search p₁.1 p₂.1 p₁.2 p₂.2) pairs
/-- `pairwiseCrossovers` produces `pairs.length / 2` (`⌊l / 2⌋`) crossover solutions. -/
@[simp] theorem length_pairwiseCrossovers (I : QCQP n m) (sMax : ℕ)
    (search : Finset (Fin n) → (Fin n → ℝ) → (Fin n → ℝ)) :
    ∀ pairs : List (Finset (Fin n) × (Fin n → ℝ)),
      (pairwiseCrossovers I sMax search pairs).length = pairs.length / 2
  | [] => by simp [pairwiseCrossovers, mapPairs]
  | [_] => by simp [pairwiseCrossovers, mapPairs]
  | _ :: _ :: rest => by
      simp only [pairwiseCrossovers, mapPairs, List.length_cons]
      have ih := length_pairwiseCrossovers I sMax search rest
      simp only [pairwiseCrossovers] at ih; omega

private noncomputable def selectBestFeasible (I : QCQP n m) (inc : Fin n → ℝ)
    (cands : List (Fin n → ℝ)) : Fin n → ℝ :=
  cands.foldl (fun best cand ↦
    @ite _ (I.IsFeasible cand ∧ I.IsBetterOrEqual cand best)
      (Classical.propDecidable _) cand best) inc
private theorem selectBestFeasible_props (I : QCQP n m) (inc : Fin n → ℝ)
    (cands : List (Fin n → ℝ)) :
    (I.IsFeasible inc → I.IsFeasible (selectBestFeasible I inc cands)) ∧
      I.IsBetterOrEqual (selectBestFeasible I inc cands) inc ∧
      (∀ y ∈ cands, I.IsFeasible y → I.IsBetterOrEqual (selectBestFeasible I inc cands) y) := by
  rw [selectBestFeasible]; induction cands generalizing inc with
  | nil => exact ⟨id, better_refl I inc, fun _ hy ↦ by cases hy⟩
  | cons cand tl ih =>
    simp only [List.foldl_cons, List.mem_cons]
    let next := @ite _ (I.IsFeasible cand ∧ I.IsBetterOrEqual cand inc)
      (Classical.propDecidable _) cand inc
    obtain ⟨ihf, ihb, ihm⟩ := ih next
    have hF : I.IsFeasible inc → I.IsFeasible next := fun hinc ↦ by
      dsimp only [next]; split_ifs with h; exacts [h.1, hinc]
    have hB : I.IsBetterOrEqual next inc := by
      dsimp only [next]; split_ifs with h; exacts [h.2, better_refl I inc]
    have hC : I.IsFeasible cand → I.IsBetterOrEqual next cand := fun hfc ↦ by
      dsimp only [next]; split_ifs with h
      exacts [better_refl I cand, (better_total I cand inc).resolve_left fun hci ↦ h ⟨hfc, hci⟩]
    refine ⟨ihf ∘ hF, better_trans ihb hB, fun y hy hfy ↦ ?_⟩
    rcases hy with rfl | hytl; exacts [better_trans ihb (hC hfy), ihm y hytl hfy]

/-- Single round of Parallel Neighborhood Optimization over partition `Ns`. -/
noncomputable def pnoRound (I : QCQP n m) (sMax : ℕ)
    (search : Finset (Fin n) → (Fin n → ℝ) → (Fin n → ℝ)) (Ns : List (Finset (Fin n)))
    (x : Fin n → ℝ) : Fin n → ℝ :=
  let searched := Ns.map fun U ↦ search U x
  selectBestFeasible I x (searched ++ pairwiseCrossovers I sMax search (Ns.zip searched))
/-- All unfixed variable neighborhoods dispatched to `search` during one `pnoRound`. -/
noncomputable def pnoRoundNeighborhoods (I : QCQP n m) (sMax : ℕ)
    (search : Finset (Fin n) → (Fin n → ℝ) → (Fin n → ℝ)) (Ns : List (Finset (Fin n)))
    (x : Fin n → ℝ) : List (Finset (Fin n)) :=
  Ns ++ mapPairs (fun p₁ p₂ ↦ crossoverRepairNeighborhood I sMax p₁.1 p₂.1 p₁.2 p₂.2)
    (Ns.zip (Ns.map fun U ↦ search U x))
/-- Multi-round Parallel Neighborhood Optimization trajectory iterating `pnoRound` over `Ns t`. -/
noncomputable def pnoIter (I : QCQP n m) (sMax : ℕ)
    (search : Finset (Fin n) → (Fin n → ℝ) → (Fin n → ℝ))
    (Ns : ℕ → List (Finset (Fin n))) : ℕ → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, x₀ => x₀
  | t + 1, x₀ => pnoRound I sMax search (Ns t) (pnoIter I sMax search Ns t x₀)
@[simp, grind =] theorem pnoIter_zero (I : QCQP n m) (sMax : ℕ)
    (search : Finset (Fin n) → (Fin n → ℝ) → (Fin n → ℝ)) (Ns : ℕ → List (Finset (Fin n)))
    (x₀ : Fin n → ℝ) : pnoIter I sMax search Ns 0 x₀ = x₀ := by rfl
@[simp, grind =] theorem pnoIter_succ (I : QCQP n m) (sMax : ℕ)
    (search : Finset (Fin n) → (Fin n → ℝ) → (Fin n → ℝ)) (Ns : ℕ → List (Finset (Fin n)))
    (t : ℕ) (x₀ : Fin n → ℝ) :
    pnoIter I sMax search Ns (t + 1) x₀ =
      pnoRound I sMax search (Ns t) (pnoIter I sMax search Ns t x₀) := by rfl

variable {I : QCQP n m} {sMax : ℕ} {search : Finset (Fin n) → (Fin n → ℝ) → (Fin n → ℝ)}

/-- Every subproblem dispatched during `pnoRound` has at most `sMax` unfixed variables. -/
theorem card_le_of_mem_pnoRoundNeighborhoods {Ns : List (Finset (Fin n))} {x : Fin n → ℝ}
    (hNs : ∀ U ∈ Ns, U.card ≤ sMax) {U : Finset (Fin n)}
    (hU : U ∈ pnoRoundNeighborhoods I sMax search Ns x) : U.card ≤ sMax := by
  rcases List.mem_append.mp hU with hmem | hcross
  · exact hNs U hmem
  · obtain ⟨p₁, p₂, rfl⟩ := exists_of_mem_mapPairs hcross
    exact (qRepairLoop_invariants I _ sMax (Finset.univ, ∅)).2.2.2 (by simp)

/-- `pnoRound` preserves feasibility, monotonically improves the objective, guarantees subproblem
feasibility and dominance for every neighborhood search, and dominates every feasible repaired
crossover candidate. -/
theorem pnoRound_sound {Ns : List (Finset (Fin n))} {x : Fin n → ℝ} :
    (I.IsFeasible x → I.IsFeasible (pnoRound I sMax search Ns x)) ∧
      I.IsBetterOrEqual (pnoRound I sMax search Ns x) x ∧
      (IsImprovingSubproblemSolver I search → I.IsFeasible x →
        ∀ U ∈ Ns, I.IsFeasible (search U x) ∧
          I.IsBetterOrEqual (pnoRound I sMax search Ns x) (search U x)) ∧
      (∀ y ∈ pairwiseCrossovers I sMax search (Ns.zip (Ns.map fun U ↦ search U x)),
        I.IsFeasible y → I.IsBetterOrEqual (pnoRound I sMax search Ns x) y) := by
  refine ⟨(selectBestFeasible_props I x _).1, (selectBestFeasible_props I x _).2.1,
    fun hsol hx U hU ↦ ?_,
    fun y hy hfy ↦ (selectBestFeasible_props I x _).2.2 y (List.mem_append_right _ hy) hfy⟩
  have hfs : I.IsFeasible (search U x) := (QCQP.isSubproblemFeasible_iff.mp
    ((hsol U x).1 ⟨x, hx.isSubproblemFeasible_self Uᶜ⟩)).1
  exact ⟨hfs, (selectBestFeasible_props I x _).2.2 (search U x)
    (List.mem_append_left _ (List.mem_map.mpr ⟨U, hU, rfl⟩)) hfs⟩

/-- Under `IsImprovingSubproblemSolver`, any repaired crossover candidate whose `Q-REPAIR`
subproblem is nonempty is guaranteed feasible and dominated by `pnoRound`. -/
theorem isBetterOrEqual_pnoRound_crossoverAndRepair {Ns : List (Finset (Fin n))}
    {x : Fin n → ℝ} (hsol : IsImprovingSubproblemSolver I search) {N₁ N₂ : Finset (Fin n)}
    {x₁ x₂ : Fin n → ℝ}
    (hmem : crossoverAndRepair I sMax search N₁ N₂ x₁ x₂ ∈
      pairwiseCrossovers I sMax search (Ns.zip (Ns.map fun U ↦ search U x)))
    (hfeas : ∃ y, I.IsSubproblemFeasible
      (crossoverRepairNeighborhood I sMax N₁ N₂ x₁ x₂)ᶜ
      (crossoverCandidate I N₁ N₂ x₁ x₂) y) :
    I.IsFeasible (crossoverAndRepair I sMax search N₁ N₂ x₁ x₂) ∧
      I.IsBetterOrEqual (pnoRound I sMax search Ns x)
        (crossoverAndRepair I sMax search N₁ N₂ x₁ x₂) :=
  let hf := isFeasible_crossoverAndRepair hsol hfeas
  ⟨hf, pnoRound_sound.2.2.2 _ hmem hf⟩

/-- Feasibility preservation across all rounds `T` of `pnoIter`. -/
theorem isFeasible_pnoIter {Ns : ℕ → List (Finset (Fin n))} (T : ℕ) {x₀ : Fin n → ℝ}
    (hx₀ : I.IsFeasible x₀) : I.IsFeasible (pnoIter I sMax search Ns T x₀) := by
  induction T with
  | zero => exact hx₀
  | succ _ ih => exact pnoRound_sound.1 ih

/-- One-step monotonic objective improvement along `pnoIter`. -/
theorem isBetterOrEqual_pnoIter_succ (I : QCQP n m) (sMax : ℕ)
    (search : Finset (Fin n) → (Fin n → ℝ) → (Fin n → ℝ)) (Ns : ℕ → List (Finset (Fin n)))
    (t : ℕ) (x₀ : Fin n → ℝ) :
    I.IsBetterOrEqual (pnoIter I sMax search Ns (t + 1) x₀) (pnoIter I sMax search Ns t x₀) :=
  pnoRound_sound.2.1

/-- Multi-step monotonic objective improvement along `pnoIter` for `t₁ ≤ t₂`. -/
theorem isBetterOrEqual_pnoIter_of_le {Ns : ℕ → List (Finset (Fin n))} {t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) (x₀ : Fin n → ℝ) :
    I.IsBetterOrEqual (pnoIter I sMax search Ns t₂ x₀) (pnoIter I sMax search Ns t₁ x₀) := by
  induction hle with
  | refl => exact better_refl I _
  | @step k _ ih => exact better_trans (isBetterOrEqual_pnoIter_succ I sMax search Ns k x₀) ih

/-- Concrete `3 × 1` quadratic-pair unfixing witness (`maxUnfixed = 2 < 3`): `qRepairLoop` unfixes
the quadratic variable pair `{0, 1}` together while leaving variable `2` fixed. -/
theorem qRepairLoop_quad_pair_unfixes_both :
    let I : QCQP 3 1 := ⟨.min, 0, 0, fun _ ↦ Matrix.of fun j k ↦ if j = 0 ∧ k = 1 then 1 else 0,
      0, 0, fun _ ↦ ((0 : ℝ) : WithBot ℝ), fun _ ↦ ((1 : ℝ) : WithTop ℝ), Finset.univ⟩
    let st := qRepairLoop I ![1, 1, 0] 2 (Finset.univ, ∅)
    st.2 = {0, 1} ∧ st.1 = {2} ∧ qRepairSignedConstraintLB I st.1 ![1, 1, 0] 0 ≤ I.b 0 := by
  let I : QCQP 3 1 := ⟨.min, 0, 0, fun _ ↦ Matrix.of fun j k ↦ if j = 0 ∧ k = 1 then 1 else 0,
    0, 0, fun _ ↦ ((0 : ℝ) : WithBot ℝ), fun _ ↦ ((1 : ℝ) : WithTop ℝ), Finset.univ⟩
  have hl0 : ∀ j, I.lowerVal j = 0 := fun _ ↦ QCQP.lowerVal_coe rfl
  have hu1 : ∀ j, I.upperVal j = 1 := fun _ ↦ QCQP.upperVal_coe rfl
  have hfr3 : List.finRange 3 = [(0 : Fin 3), 1, 2] := by decide
  have hsup : constraintTermSupports I 0 = [({0, 1} : Finset (Fin 3))] := by
    rw [constraintTermSupports, hfr3]
    simp [I]
  have hcond : I.b 0 < qRepairSignedConstraintLB I (Finset.univ : Finset (Fin 3)) ![1, 1, 0] 0 := by
    simp only [qRepairSignedConstraintLB_apply, qRepairCurLower_apply, qRepairCurProdLower_apply,
      qRepairCurUpper_apply, Finset.mem_univ, ↓reduceIte, Optimization.mccormickBoxMin_def,
      Fin.sum_univ_three, Fin.isValue, I, Pi.zero_apply]
    norm_num
  have hstep : qRepairTermStep I ![1, 1, 0] 2 0 (Finset.univ, ∅) {0, 1} = ({2}, {0, 1}) := by
    dsimp only [qRepairTermStep]
    split_ifs with hc
    · ext v <;> fin_cases v <;> simp
    · exact absurd ⟨hcond, ⟨0, by simp⟩, by decide⟩ hc
  have hloop : qRepairLoop I ![1, 1, 0] 2 (Finset.univ, ∅) = ({2}, {0, 1}) := by
    simp [qRepairLoop, List.finRange, hsup, hstep]
  have hlb : qRepairSignedConstraintLB I ({2} : Finset (Fin 3)) ![1, 1, 0] 0 ≤ I.b 0 := by
    simp only [qRepairSignedConstraintLB_apply, qRepairCurLower_apply, qRepairCurProdLower_apply,
      qRepairCurUpper_apply, Fin.sum_univ_three, Fin.isValue, I, Pi.zero_apply, hl0, hu1,
      Optimization.mccormickBoxMin_def]
    simp
  refine ⟨congrArg Prod.snd hloop, congrArg Prod.fst hloop, ?_⟩
  rw [congrArg Prod.fst hloop]; exact hlb

/-- Concrete non-fallback `PNO` + `Q-REPAIR` crossover witness on a `2 × 1` coupling BQCP with a
genuine optimal binary subproblem solver `optSearch`: `crossoverCandidate` produces an infeasible
vector `![1, 1]`, `qRepairLoop` (`maxUnfixed = 1`) unfixes `{0}`, `crossoverAndRepair` restores
feasibility to `![0, 1]`, and `pnoRound` strictly improves on `![0, 0]`. -/
theorem exists_crossoverAndRepair_and_pnoRound_witness :
    ∃ (I : QCQP 2 1) (optSearch : Finset (Fin 2) → (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      IsImprovingSubproblemSolver I optSearch ∧
        ¬ I.IsFeasible (crossoverCandidate I {0} {1} (optSearch {0} 0) (optSearch {1} 0)) ∧
        crossoverRepairNeighborhood I 1 {0} {1} (optSearch {0} 0) (optSearch {1} 0) = {0} ∧
        I.IsFeasible
          (crossoverAndRepair I 1 optSearch {0} {1} (optSearch {0} 0) (optSearch {1} 0)) ∧
        pnoRound I 1 optSearch [{0}, {1}] 0 = ![0, 1] ∧
        I.evalObj (pnoRound I 1 optSearch [{0}, {1}] 0) < I.evalObj 0 := by
  let I : QCQP 2 1 := ⟨.min, 0, ![-1, -2],
    fun _ ↦ Matrix.of fun j k ↦ if j = 0 ∧ k = 1 then 1 else 0,
    fun _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ ((0 : ℝ) : WithBot ℝ),
    fun _ ↦ ((1 : ℝ) : WithTop ℝ), Finset.univ⟩
  let hl0 : ∀ j, I.lowerVal j = 0 := fun _ ↦ QCQP.lowerVal_coe rfl
  let hu1 : ∀ j, I.upperVal j = 1 := fun _ ↦ QCQP.upperVal_coe rfl
  let agrees (y x : Fin 2 → ℝ) (U : Finset (Fin 2)) : Prop := ∀ j ∈ Uᶜ, y j = x j
  let optSearch : Finset (Fin 2) → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun U x ↦
    @ite _ (agrees ![0, 1] x U) (Classical.propDecidable _) ![0, 1]
      (@ite _ (agrees ![1, 0] x U) (Classical.propDecidable _) ![1, 0]
        (@ite _ (agrees ![0, 0] x U) (Classical.propDecidable _) ![0, 0] x))
  have hB : I.IsBQCP := QCQP.isBQCP_iff.mpr ⟨rfl, rfl, rfl⟩
  have mkFeas : ∀ y : Fin 2 → ℝ, (∀ i, y i = 0 ∨ y i = 1) →
      (y 0 + y 1 + y 0 * y 1 ≤ 1) → I.IsFeasible y := fun y hbin hcon ↦ by
    have hbi := (QCQP.inBox_and_isIntegralOn_iff_isBinaryVec_of_isBQCP hB).mpr
      ((Optimization.isBinaryVec_iff).mpr hbin)
    refine QCQP.isFeasible_iff.mpr ⟨QCQP.isContFeasible_iff.mpr ⟨fun k ↦ ?_, hbi.1⟩, hbi.2⟩
    fin_cases k; simp [QCQP.evalCon_apply, I, Fin.sum_univ_two, dotProduct, mulVec]; linarith
  have hf01 : I.IsFeasible ![0, 1] :=
    mkFeas ![0, 1] (fun i ↦ by fin_cases i <;> simp) (by norm_num)
  have hf10 : I.IsFeasible ![1, 0] :=
    mkFeas ![1, 0] (fun i ↦ by fin_cases i <;> simp) (by norm_num)
  have hf00 : I.IsFeasible ![0, 0] :=
    mkFeas ![0, 0] (fun i ↦ by fin_cases i <;> simp) (by norm_num)
  have feasCases : ∀ y : Fin 2 → ℝ, I.IsFeasible y →
      y = ![0, 1] ∨ y = ![1, 0] ∨ y = ![0, 0] := fun y hy ↦ by
    have hbin := (Optimization.isBinaryVec_iff).mp
      ((QCQP.inBox_and_isIntegralOn_iff_isBinaryVec_of_isBQCP hB).mp
        ⟨(QCQP.isContFeasible_iff.mp (QCQP.isFeasible_iff.mp hy).1).2,
          (QCQP.isFeasible_iff.mp hy).2⟩)
    have hc := (QCQP.isContFeasible_iff.mp (QCQP.isFeasible_iff.mp hy).1).1 0
    simp only [QCQP.evalCon_apply, I, Fin.sum_univ_two, dotProduct, mulVec, of_apply,
      Fin.isValue] at hc
    rcases hbin 0 with h0 | h0 <;> rcases hbin 1 with h1 | h1
    · exact Or.inr (Or.inr (by ext i; fin_cases i <;> simp [h0, h1]))
    · exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1])
    · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1]))
    · exfalso; rw [h0, h1] at hc; norm_num at hc
  have he01 : I.evalObj ![0, 1] = -2 := by simp [QCQP.evalObj_apply, I, dotProduct]
  have he10 : I.evalObj ![1, 0] = -1 := by simp [QCQP.evalObj_apply, I, dotProduct]
  have he00 : I.evalObj ![0, 0] = 0 := by simp [QCQP.evalObj_apply, I]
  have hsol : IsImprovingSubproblemSolver I optSearch := fun U x ↦ by
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨hyf, hyc⟩ := QCQP.isSubproblemFeasible_iff.mp hy
      dsimp only [optSearch]
      split_ifs with h1 h2 h3
      · exact QCQP.isSubproblemFeasible_iff.mpr ⟨hf01, h1⟩
      · exact QCQP.isSubproblemFeasible_iff.mpr ⟨hf10, h2⟩
      · exact QCQP.isSubproblemFeasible_iff.mpr ⟨hf00, h3⟩
      · rcases feasCases y hyf with rfl | rfl | rfl
        · exact absurd hyc h1
        · exact absurd hyc h2
        · exact absurd hyc h3
    · have hc := feasCases x hx
      have hsub : agrees x x U := fun _ _ ↦ rfl
      rw [QCQP.isBetterOrEqual_of_min (rfl : I.sense = .min)]
      dsimp only [optSearch]
      split_ifs with h1 h2 h3 <;> rcases hc with rfl | rfl | rfl
      all_goals try exact absurd hsub ‹_›
      all_goals simp only [he01, he10, he00]; norm_num
  have hs0 : optSearch {0} 0 = ![1, 0] := by
    have hn1 : ¬ agrees ![0, 1] 0 ({0} : Finset (Fin 2)) := fun h ↦ by
      have h1 := h 1 (by simp); norm_num at h1
    have h2 : agrees ![1, 0] 0 ({0} : Finset (Fin 2)) := fun j hj ↦ by
      fin_cases j <;> simp at hj ⊢
    dsimp only [optSearch]
    rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hn1,
      (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h2 h]
  have hs1 : optSearch {1} 0 = ![0, 1] := by
    have h1 : agrees ![0, 1] 0 ({1} : Finset (Fin 2)) := fun j hj ↦ by
      fin_cases j <;> simp at hj ⊢
    dsimp only [optSearch]
    exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h1 h
  have hnb : ¬ I.IsBetterOrEqual ![1, 0] ![0, 1] := by
    rw [QCQP.isBetterOrEqual_of_min (rfl : I.sense = .min), he10, he01]; norm_num
  have hcand : crossoverCandidate I {0} {1} (optSearch {0} 0) (optSearch {1} 0) = ![1, 1] := by
    rw [crossoverCandidate_def, hs0, hs1]
    rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hnb]
    ext i; fin_cases i <;> simp
  have hinf : ¬ I.IsFeasible ![1, 1] := fun h ↦ by
    rcases feasCases ![1, 1] h with heq | heq | heq
    · exact absurd (congrFun heq 0) (by norm_num)
    · exact absurd (congrFun heq 1) (by norm_num)
    · exact absurd (congrFun heq 0) (by norm_num)
  have hfr2 : List.finRange 2 = [(0 : Fin 2), 1] := by decide
  have hsup : constraintTermSupports I 0 = [({0} : Finset (Fin 2)), {1}, {0, 1}] := by
    rw [constraintTermSupports, hfr2]; simp [I]
  have hqr : crossoverRepairNeighborhood I 1 {0} {1} (optSearch {0} 0) (optSearch {1} 0) = {0} := by
    rw [crossoverRepairNeighborhood, hcand, qRepairLoop]
    have hlb0 : I.b 0 < qRepairSignedConstraintLB I Finset.univ ![1, 1] 0 := by
      simp only [qRepairSignedConstraintLB_apply, qRepairCurLower_apply, qRepairCurProdLower_apply,
        qRepairCurUpper_apply, Finset.mem_univ, ↓reduceIte, Optimization.mccormickBoxMin_def,
        Fin.sum_univ_two, Fin.isValue, I]
      norm_num
    have hst0 : qRepairTermStep I ![1, 1] 1 0 (Finset.univ, ∅) {0} = ({1}, {0}) := by
      dsimp only [qRepairTermStep]; split_ifs with hc
      · ext v <;> fin_cases v <;> simp
      · exact absurd ⟨hlb0, ⟨0, by simp⟩, by decide⟩ hc
    have hlb1 : ¬ I.b 0 < qRepairSignedConstraintLB I {1} ![1, 1] 0 := by
      simp only [qRepairSignedConstraintLB_apply, qRepairCurLower_apply, qRepairCurProdLower_apply,
        qRepairCurUpper_apply, Fin.sum_univ_two, Fin.isValue, I, hl0, hu1,
        Optimization.mccormickBoxMin_def]
      norm_num
    have hst1 : qRepairTermStep I ![1, 1] 1 0 ({1}, {0}) {1} = ({1}, {0}) := by
      dsimp only [qRepairTermStep]; split_ifs with hc; exacts [absurd hc.1 hlb1, rfl]
    have hst2 : qRepairTermStep I ![1, 1] 1 0 ({1}, {0}) {0, 1} = ({1}, {0}) := by
      dsimp only [qRepairTermStep]; split_ifs with hc; exacts [absurd hc.1 hlb1, rfl]
    simp [List.finRange, hsup, hst0, hst1, hst2]
  have hcr : crossoverAndRepair I 1 optSearch {0} {1} (optSearch {0} 0) (optSearch {1} 0) =
      ![0, 1] := by
    rw [crossoverAndRepair, hqr, hcand]
    have h1 : agrees ![0, 1] ![1, 1] {0} := fun j hj ↦ by fin_cases j <;> simp at hj ⊢
    dsimp only [optSearch]
    exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h1 h
  have hcr' : crossoverAndRepair I 1 optSearch {0} {1} ![1, 0] ![0, 1] = ![0, 1] := by
    simpa only [hs0, hs1] using hcr
  have hpno : pnoRound I 1 optSearch [{0}, {1}] 0 = ![0, 1] := by
    have h0z : (0 : Fin 2 → ℝ) = ![0, 0] := by ext i; fin_cases i <;> rfl
    have hfz : I.IsFeasible (0 : Fin 2 → ℝ) := by simpa only [h0z] using hf00
    have hfr :=
      (pnoRound_sound (I := I) (sMax := 1) (search := optSearch) (Ns := [{0}, {1}])).1 hfz
    have hmem : ![0, 1] ∈ pairwiseCrossovers I 1 optSearch
        (([{0}, {1}] : List (Finset (Fin 2))).zip
          (([{0}, {1}] : List (Finset (Fin 2))).map fun U ↦ optSearch U 0)) := by
      simp [pairwiseCrossovers, mapPairs, hs0, hs1, hcr']
    have hbet := pnoRound_sound.2.2.2 ![0, 1] hmem hf01
    rw [QCQP.isBetterOrEqual_of_min (rfl : I.sense = .min), he01] at hbet
    rcases feasCases _ hfr with heq | heq | heq
    · exact heq
    · exfalso; rw [heq, he10] at hbet; norm_num at hbet
    · exfalso; rw [heq, he00] at hbet; norm_num at hbet
  refine ⟨I, optSearch, hsol, ?_, hqr, ?_, hpno, ?_⟩
  · rw [hcand]; exact hinf
  · rw [hcr]; exact hf01
  · rw [hpno, he01, show (0 : Fin 2 → ℝ) = ![0, 0] from by ext i; fin_cases i <;> rfl, he00]
    norm_num

end PNO
end Papers.arxiv_2410_03720
