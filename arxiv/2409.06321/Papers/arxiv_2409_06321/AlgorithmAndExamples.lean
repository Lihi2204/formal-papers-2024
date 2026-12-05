module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "Core-Conditioned
   Regularized Matrix Tri-Factorization for High-Dimensional Structured Systems",
   arXiv:2409.06321, https://arxiv.org/abs/2409.06321. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06321.AlternatingConvergence
public import Papers.arxiv_2409_06321.BlockUpdatesAndConditioning
public import Papers.arxiv_2409_06321.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.SingularValues

import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import Mathlib.Analysis.CStarAlgebra.Matrix
import Papers.arxiv_2409_06321.RankBenchmarkAndStability
import Papers.arxiv_2409_06321.ScopeAndExistence

/-!
# Core-Conditioned Algorithm, Diagnostics, Per-Sweep Complexity, and Illustrative Examples

This module formalizes the algorithmic framework, convergence diagnostics, per-sweep arithmetic
complexity bounds, and illustrative examples of `arXiv:2409.06321`:

1. **SVD-Clipping Core Projection and Algorithm 1 (`alg:ccd_tf`)**: defines the singular-value
   clipping projection `svdClipSingularValues` onto `coreAdmissibleSet r δ M`, proves its
   feasibility, invertibility, and condition-number bound `κ(D) ≤ M / δ`, proves that
   `coreAdmissibleSet 2 1 1` is nonconvex, formalizes both the conditioned-core backtracked sweep
   `condCoreStep` / `algConditionedSeq` (preserving `coreAdmissibleSet` and decreasing `Φ_A`
   monotonically) and the unconstrained trajectory `algUnconstrainedSeq` (= `altSeq`), and
   formalizes the convergence diagnostics (`relErr`, `cleanErr`, `relObjDecrease`, `relStepSize`,
   `stoppingCriterion`).
2. **Per-Sweep Complexity Bounds**: defines exact operation counts `denseSweepOps` and
   `sparseSweepOps`, proving the big-`O` bounds `O(mnr + (m + n)r^2 + r^3)`, `O(n^2 r)` in the
   square regime `r ≤ n`, `O(nnz * r + (m + n)r^2 + r^3)`, and `sparseSweepOps ≤ denseSweepOps`.
3. **Illustrative Examples 1–5**: formalizes exact rank-`2` tri-factorization (`ex:exact_rank`),
   core-conditioning gauge choice (`ex:core_conditioning`), masked missing-entry invariance
   (`ex:weighted_missing`), product perturbation stability (`ex:perturbation`), and numerical
   scaling operation counts (`ex:scaling`).

## Main declarations

* `Papers.arxiv_2409_06321.svdClipSingularValues`,
  `Papers.arxiv_2409_06321.svdClipSingularValues_mem_coreAdmissibleSet`,
  `Papers.arxiv_2409_06321.not_convex_coreAdmissibleSet`.
* `Papers.arxiv_2409_06321.condCoreStep`, `Papers.arxiv_2409_06321.algConditionedSeq`,
  `Papers.arxiv_2409_06321.algConditionedSeq_mem_coreAdmissibleSet`,
  `Papers.arxiv_2409_06321.algConditionedSeq_objective_antitone`,
  `Papers.arxiv_2409_06321.algUnconstrainedSeq`,
  `Papers.arxiv_2409_06321.algUnconstrainedSeq_eq_altSeq`.
* `Papers.arxiv_2409_06321.relErr`, `Papers.arxiv_2409_06321.cleanErr`,
  `Papers.arxiv_2409_06321.relObjDecrease`, `Papers.arxiv_2409_06321.relStepSize`,
  `Papers.arxiv_2409_06321.stoppingCriterion`.
* `Papers.arxiv_2409_06321.matMulOps`, `Papers.arxiv_2409_06321.sparseMatMulOps`,
  `Papers.arxiv_2409_06321.denseSweepOps`, `Papers.arxiv_2409_06321.sparseSweepOps`,
  `Papers.arxiv_2409_06321.denseSweepOps_le_bigO`,
  `Papers.arxiv_2409_06321.denseSweepOps_square_le`,
  `Papers.arxiv_2409_06321.sparseSweepOps_le_bigO`,
  `Papers.arxiv_2409_06321.sparseSweepOps_le_denseSweepOps`.
* `Papers.arxiv_2409_06321.example1_exact_rank`,
  `Papers.arxiv_2409_06321.example2_core_conditioning`,
  `Papers.arxiv_2409_06321.example3_weighted_missing`,
  `Papers.arxiv_2409_06321.example4_perturbation_recovery`,
  `Papers.arxiv_2409_06321.example5_scaling_numbers`.

## Source correspondence

Corresponds to `preprint.tex`, Section 2.5, Section 3.5,
Section 4.1 (`\label{alg:ccd_tf}`, `\label{eq:algorithm_P_update}` through
`\label{eq:algorithm_Q_update}`), Section 4.2, Section 5 (`\label{ex:exact_rank}` through
`\label{ex:scaling}`), and Section 6 diagnostics.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_06321

open Filter Matrix Set Topology
open scoped ENNReal

/-! ### Core Projection, Algorithm 1, and Convergence Diagnostics -/

section CoreProjectionL2

open scoped Matrix.Norms.L2Operator

/-- SVD-clipping projection onto `coreAdmissibleSet r δ M`: given a unitary SVD
`D = U * Σ * V` (`Matrix.exists_unitary_mul_diagonal_mul_unitary`), clips each singular value of
`D` into `[δ, M]`. -/
noncomputable def svdClipSingularValues {r : ℕ} (D : Matrix (Fin r) (Fin r) ℝ) (δ M : ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  let hSVD := Matrix.exists_unitary_mul_diagonal_mul_unitary D
  let U := Classical.choose hSVD
  let V := Classical.choose (Classical.choose_spec hSVD)
  (U : Matrix (Fin r) (Fin r) ℝ) *
    Matrix.diagonal (fun i : Fin r ↦ min M (max δ (D.toEuclideanLin.singularValues i))) *
    (V : Matrix (Fin r) (Fin r) ℝ)

/-- Definitional formula for `svdClipSingularValues`. -/
theorem svdClipSingularValues_def {r : ℕ} (D : Matrix (Fin r) (Fin r) ℝ) (δ M : ℝ) :
    svdClipSingularValues D δ M =
      let hSVD := Matrix.exists_unitary_mul_diagonal_mul_unitary D
      let U := Classical.choose hSVD
      let V := Classical.choose (Classical.choose_spec hSVD)
      (U : Matrix (Fin r) (Fin r) ℝ) *
        Matrix.diagonal (fun i : Fin r ↦ min M (max δ (D.toEuclideanLin.singularValues i))) *
        (V : Matrix (Fin r) (Fin r) ℝ) := by
  rfl

/-- Each singular value of `svdClipSingularValues D δ M` equals the clipped singular value
`min M (max δ (σ_i(D)))` when `0 < δ ≤ M`. -/
theorem svdClipSingularValues_singularValues {r : ℕ} {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M)
    (D : Matrix (Fin r) (Fin r) ℝ) (i : Fin r) :
    (svdClipSingularValues D δ M).toEuclideanLin.singularValues i =
      min M (max δ (D.toEuclideanLin.singularValues i)) := by
  let hSVD := Matrix.exists_unitary_mul_diagonal_mul_unitary D
  let U := Classical.choose hSVD
  let V := Classical.choose (Classical.choose_spec hSVD)
  let d : Fin r → ℝ := fun j ↦ min M (max δ (D.toEuclideanLin.singularValues j))
  have hd_nn : ∀ j : Fin r, 0 ≤ d j := fun j ↦
    hδ.le.trans (le_min hδM (le_max_left δ _))
  have hd_anti : Antitone d := by
    intro a b hab
    have hsing : D.toEuclideanLin.singularValues b ≤ D.toEuclideanLin.singularValues a :=
      D.toEuclideanLin.singularValues_antitone hab
    exact min_le_min_left M (max_le_max_left δ hsing)
  have hmul : svdClipSingularValues D δ M =
      (U : Matrix (Fin r) (Fin r) ℝ) * Matrix.diagonal d * (V : Matrix (Fin r) (Fin r) ℝ) :=
    rfl
  exact Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (svdClipSingularValues D δ M) d hd_nn hd_anti U V hmul i

/-- For `[NeZero r]` and `0 < δ ≤ M`, `svdClipSingularValues D δ M` belongs to
`coreAdmissibleSet r δ M`. -/
theorem svdClipSingularValues_mem_coreAdmissibleSet {r : ℕ} [NeZero r] {δ M : ℝ} (hδ : 0 < δ)
    (hδM : δ ≤ M) (D : Matrix (Fin r) (Fin r) ℝ) :
    svdClipSingularValues D δ M ∈ coreAdmissibleSet r δ M := by
  rw [mem_coreAdmissibleSet_iff]
  let i₀ : Fin r := ⟨0, NeZero.pos r⟩
  let iLast : Fin r := ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩
  have hmin : δ ≤ (svdClipSingularValues D δ M).minSingularValue := by
    rw [Matrix.minSingularValue_def, Fintype.card_fin]
    have hsing := svdClipSingularValues_singularValues hδ hδM D iLast
    change δ ≤ (svdClipSingularValues D δ M).toEuclideanLin.singularValues (iLast : ℕ)
    rw [hsing]
    exact le_min hδM (le_max_left δ _)
  have hmax : ‖svdClipSingularValues D δ M‖ ≤ M := by
    rw [Matrix.l2_opNorm_eq_singularValues_zero]
    have hsing := svdClipSingularValues_singularValues hδ hδM D i₀
    change (svdClipSingularValues D δ M).toEuclideanLin.singularValues (i₀ : ℕ) ≤ M
    rw [hsing]
    exact min_le_left M _
  exact ⟨hmin, hmax⟩

/-- For `[NeZero r]` and `0 < δ ≤ M`, `svdClipSingularValues D δ M` is nonsingular. -/
theorem isUnit_svdClipSingularValues {r : ℕ} [NeZero r] {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M)
    (D : Matrix (Fin r) (Fin r) ℝ) :
    IsUnit (svdClipSingularValues D δ M) :=
  isUnit_of_mem_coreAdmissibleSet hδ (svdClipSingularValues_mem_coreAdmissibleSet hδ hδM D)

/-- For `[NeZero r]` and `0 < δ ≤ M`, `condNumber (svdClipSingularValues D δ M) ≤ M / δ`. -/
theorem condNumber_svdClipSingularValues_le {r : ℕ} [NeZero r] {δ M : ℝ} (hδ : 0 < δ)
    (hδM : δ ≤ M) (D : Matrix (Fin r) (Fin r) ℝ) :
    condNumber (svdClipSingularValues D δ M) ≤ ENNReal.ofReal (M / δ) :=
  condNumber_le_of_mem_coreAdmissibleSet hδ
    (svdClipSingularValues_mem_coreAdmissibleSet hδ hδM D)

/-- Any core matrix already in `coreAdmissibleSet r δ M` is fixed by `svdClipSingularValues`. -/
theorem svdClipSingularValues_eq_self_of_mem_coreAdmissibleSet {r : ℕ} {δ M : ℝ}
    {D : Matrix (Fin r) (Fin r) ℝ} (hD : D ∈ coreAdmissibleSet r δ M) :
    svdClipSingularValues D δ M = D := by
  rw [mem_coreAdmissibleSet_iff] at hD
  let hSVD := Matrix.exists_unitary_mul_diagonal_mul_unitary D
  let U := Classical.choose hSVD
  let V := Classical.choose (Classical.choose_spec hSVD)
  have hfact : D = (U : Matrix (Fin r) (Fin r) ℝ) *
      Matrix.diagonal (fun i : Fin r ↦ D.toEuclideanLin.singularValues i) *
      (V : Matrix (Fin r) (Fin r) ℝ) :=
    Classical.choose_spec (Classical.choose_spec hSVD)
  have hdiag : (fun i : Fin r ↦ min M (max δ (D.toEuclideanLin.singularValues i))) =
      (fun i : Fin r ↦ D.toEuclideanLin.singularValues i) := by
    ext i
    have hlow : δ ≤ D.toEuclideanLin.singularValues i := by
      have hmin_eq : D.minSingularValue = D.toEuclideanLin.singularValues (r - 1) := by
        rw [Matrix.minSingularValue_def, Fintype.card_fin]
      have hanti : D.toEuclideanLin.singularValues (r - 1) ≤
          D.toEuclideanLin.singularValues i :=
        D.toEuclideanLin.singularValues_antitone (Nat.le_sub_one_of_lt i.isLt)
      exact hD.1.trans (hmin_eq ▸ hanti)
    have hhigh : D.toEuclideanLin.singularValues i ≤ M := by
      have h0 : D.toEuclideanLin.singularValues i ≤ D.toEuclideanLin.singularValues 0 :=
        D.toEuclideanLin.singularValues_antitone (Nat.zero_le i)
      rw [← Matrix.l2_opNorm_eq_singularValues_zero] at h0
      exact h0.trans hD.2
    rw [max_eq_right hlow, min_eq_right hhigh]
  rw [svdClipSingularValues_def]
  dsimp only [hSVD, U, V]
  rw [hdiag]
  exact hfact.symm

/-- Nonconvexity of `coreAdmissibleSet`: both `1` and `-1` belong to `coreAdmissibleSet 2 1 1`,
yet their midpoint `0` fails the minimum singular value lower bound (`preprint.tex:598, 968`). -/
theorem not_convex_coreAdmissibleSet : ¬ Convex ℝ (coreAdmissibleSet 2 1 1) := by
  intro hconv
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ coreAdmissibleSet 2 1 1 := by
    simpa only [one_smul] using smul_one_mem_coreAdmissibleSet (r := 2) one_pos le_rfl
  have hneg1 : (-1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ coreAdmissibleSet 2 1 1 := by
    let Uneg : Matrix.unitaryGroup (Fin 2) ℝ := ⟨-1, by simp [Matrix.mem_unitaryGroup_iff]⟩
    let e : Matrix.unitaryGroup (Fin 2) ℝ := 1
    have hmul : (-1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (Uneg : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) *
          (e : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp [Uneg, e]
    have hsing : ∀ i : Fin 2, (-1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin.singularValues i =
        1 :=
      Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
        (-1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) (fun _ ↦ zero_le_one)
        (fun _ _ _ ↦ le_rfl) Uneg e hmul
    have hmin : (1 : ℝ) ≤ (-1 : Matrix (Fin 2) (Fin 2) ℝ).minSingularValue := by
      rw [Matrix.minSingularValue_def, Fintype.card_fin]
      exact (hsing 1).ge
    have hnorm : ‖(-1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_eq_singularValues_zero]
      exact (hsing 0).le
    rw [mem_coreAdmissibleSet_iff]
    exact ⟨hmin, hnorm⟩
  have hmid : (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (1 / 2 : ℝ) • (-1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ coreAdmissibleSet 2 1 1 :=
    hconv h1 hneg1 (by norm_num) (by norm_num) (by norm_num)
  have hzero_eq : (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (1 / 2 : ℝ) • (-1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    simp [smul_neg]
  rw [hzero_eq, mem_coreAdmissibleSet_iff, Matrix.minSingularValue_zero] at hmid
  linarith

end CoreProjectionL2

section AlgorithmSteps

/-- One sweep of Algorithm 1 (`alg:ccd_tf`) with SVD-clipping onto `coreAdmissibleSet r δ M`
and dyadic backtracking acceptance: updates `P` via `pUpdateMat`, computes `D_hat = dUpdateMat`,
projects to `D_cand = svdClipSingularValues D_hat δ M`, accepts `D_cand` if it does not increase
`Φ_A(P', ·, Q)`, otherwise picks the first dyadic convex combination
`(1 - 2^(-k)) D + 2^(-k) D_cand` (`k ≥ 1`) in `coreAdmissibleSet r δ M` that does not increase
`Φ_A(P', ·, Q)` (falling back to `D` if none), and updates `Q` via `qUpdateMat`. -/
noncomputable def condCoreStep {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ δ M : ℝ)
    (z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) :
    Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ :=
  let P' := pUpdateMat A αP z.2.1 z.2.2
  let D_hat := dUpdateMat A αD P' z.2.2
  let D_cand := svdClipSingularValues D_hat δ M
  let P_acc : Prop :=
    quadraticObjective A αP αD αQ P' D_cand z.2.2 ≤
      quadraticObjective A αP αD αQ P' z.2.1 z.2.2
  let Q_bt : ℕ → Prop := fun k ↦ 1 ≤ k ∧
    let Dk := (1 - (2 : ℝ) ^ (-(k : ℤ))) • z.2.1 + (2 : ℝ) ^ (-(k : ℤ)) • D_cand
    Dk ∈ coreAdmissibleSet r δ M ∧
      quadraticObjective A αP αD αQ P' Dk z.2.2 ≤
        quadraticObjective A αP αD αQ P' z.2.1 z.2.2
  let D' :=
    @ite _ P_acc (Classical.propDecidable P_acc) D_cand
      (@dite _ (∃ k : ℕ, Q_bt k) (Classical.propDecidable _)
        (fun hbt ↦
          let k := @Nat.find Q_bt (Classical.decPred Q_bt) hbt
          (1 - (2 : ℝ) ^ (-(k : ℤ))) • z.2.1 + (2 : ℝ) ^ (-(k : ℤ)) • D_cand)
        (fun _ ↦ z.2.1))
  let Q' := qUpdateMat A αQ P' D'
  (P', D', Q')

/-- Definitional unfolding of `condCoreStep`. -/
theorem condCoreStep_def {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ δ M : ℝ)
    (z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) :
    condCoreStep A αP αD αQ δ M z =
      let P' := pUpdateMat A αP z.2.1 z.2.2
      let D_hat := dUpdateMat A αD P' z.2.2
      let D_cand := svdClipSingularValues D_hat δ M
      let P_acc : Prop :=
        quadraticObjective A αP αD αQ P' D_cand z.2.2 ≤
          quadraticObjective A αP αD αQ P' z.2.1 z.2.2
      let Q_bt : ℕ → Prop := fun k ↦ 1 ≤ k ∧
        let Dk := (1 - (2 : ℝ) ^ (-(k : ℤ))) • z.2.1 + (2 : ℝ) ^ (-(k : ℤ)) • D_cand
        Dk ∈ coreAdmissibleSet r δ M ∧
          quadraticObjective A αP αD αQ P' Dk z.2.2 ≤
            quadraticObjective A αP αD αQ P' z.2.1 z.2.2
      let D' :=
        @ite _ P_acc (Classical.propDecidable P_acc) D_cand
          (@dite _ (∃ k : ℕ, Q_bt k) (Classical.propDecidable _)
            (fun hbt ↦
              let k := @Nat.find Q_bt (Classical.decPred Q_bt) hbt
              (1 - (2 : ℝ) ^ (-(k : ℤ))) • z.2.1 + (2 : ℝ) ^ (-(k : ℤ)) • D_cand)
            (fun _ ↦ z.2.1))
      let Q' := qUpdateMat A αQ P' D'
      (P', D', Q') := by
  rfl

/-- First block coordinate of `condCoreStep`. -/
@[simp]
theorem condCoreStep_fst {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ δ M : ℝ)
    (z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) :
    (condCoreStep A αP αD αQ δ M z).1 = pUpdateMat A αP z.2.1 z.2.2 := by
  rfl

/-- Third block coordinate of `condCoreStep`. -/
@[simp]
theorem condCoreStep_snd_snd {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ δ M : ℝ)
    (z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) :
    (condCoreStep A αP αD αQ δ M z).2.2 =
      qUpdateMat A αQ (condCoreStep A αP αD αQ δ M z).1
        (condCoreStep A αP αD αQ δ M z).2.1 := by
  rfl

/-- The unconstrained candidate core `dUpdateMat A αD P' z.2.2` before clipping minimizes the
`D`-block subproblem when `0 < αD`. -/
theorem condCoreStep_dCand_base_isMinOn {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (αP : ℝ) {αD : ℝ} (αQ δ M : ℝ) (hαD : 0 < αD)
    (z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) :
    IsMinOn
      (fun D ↦ quadraticObjective A αP αD αQ (condCoreStep A αP αD αQ δ M z).1 D z.2.2)
      Set.univ (dUpdateMat A αD (condCoreStep A αP αD αQ δ M z).1 z.2.2) :=
  isMinOn_dUpdateMat A αP αQ hαD (condCoreStep A αP αD αQ δ M z).1 z.2.2

/-- `condCoreStep` preserves membership of the core matrix in `coreAdmissibleSet r δ M`. -/
theorem condCoreStep_mem_coreAdmissibleSet {m r n : ℕ} [NeZero r]
    (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ : ℝ) {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M)
    {z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ}
    (hz : z.2.1 ∈ coreAdmissibleSet r δ M) :
    (condCoreStep A αP αD αQ δ M z).2.1 ∈ coreAdmissibleSet r δ M := by
  classical
  rw [condCoreStep_def]
  dsimp only
  split_ifs with hacc hbt
  · exact svdClipSingularValues_mem_coreAdmissibleSet hδ hδM _
  · exact (@Nat.find_spec _ (Classical.decPred _) hbt).2.1
  · exact hz

/-- When the unconstrained core update `dUpdateMat A αD P' z.2.2` already lies in
`coreAdmissibleSet r δ M` and `0 < αD`, `condCoreStep` accepts it without modification. -/
theorem condCoreStep_snd_fst_eq_dUpdateMat_of_mem {m r n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (αP : ℝ) {αD : ℝ} (αQ δ M : ℝ) (hαD : 0 < αD)
    (z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ)
    (hmem : dUpdateMat A αD (pUpdateMat A αP z.2.1 z.2.2) z.2.2 ∈ coreAdmissibleSet r δ M) :
    (condCoreStep A αP αD αQ δ M z).2.1 =
      dUpdateMat A αD (pUpdateMat A αP z.2.1 z.2.2) z.2.2 := by
  classical
  rw [condCoreStep_def]
  dsimp only
  rw [svdClipSingularValues_eq_self_of_mem_coreAdmissibleSet hmem]
  have hle :
      quadraticObjective A αP αD αQ (pUpdateMat A αP z.2.1 z.2.2)
          (dUpdateMat A αD (pUpdateMat A αP z.2.1 z.2.2) z.2.2) z.2.2 ≤
        quadraticObjective A αP αD αQ (pUpdateMat A αP z.2.1 z.2.2) z.2.1 z.2.2 :=
    isMinOn_dUpdateMat A αP αQ hαD (pUpdateMat A αP z.2.1 z.2.2) z.2.2 (Set.mem_univ z.2.1)
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot

/-- One sweep of `condCoreStep` never increases `quadraticObjective A αP αD αQ`. -/
theorem condCoreStep_objective_le {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {αP : ℝ} (αD : ℝ) {αQ : ℝ} (δ M : ℝ) (hαP : 0 < αP) (hαQ : 0 < αQ)
    (z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) :
    let z' := condCoreStep A αP αD αQ δ M z
    quadraticObjective A αP αD αQ z'.1 z'.2.1 z'.2.2 ≤
      quadraticObjective A αP αD αQ z.1 z.2.1 z.2.2 := by
  classical
  intro z'
  have hP : quadraticObjective A αP αD αQ z'.1 z.2.1 z.2.2 ≤
      quadraticObjective A αP αD αQ z.1 z.2.1 z.2.2 :=
    isMinOn_pUpdateMat A αD αQ hαP z.2.1 z.2.2 (Set.mem_univ z.1)
  have hD : quadraticObjective A αP αD αQ z'.1 z'.2.1 z.2.2 ≤
      quadraticObjective A αP αD αQ z'.1 z.2.1 z.2.2 := by
    dsimp only [z']
    rw [condCoreStep_def]
    dsimp only
    split_ifs with hacc hbt
    · exact hacc
    · exact (@Nat.find_spec _ (Classical.decPred _) hbt).2.2
    · exact le_rfl
  have hQ : quadraticObjective A αP αD αQ z'.1 z'.2.1 z'.2.2 ≤
      quadraticObjective A αP αD αQ z'.1 z'.2.1 z.2.2 :=
    isMinOn_qUpdateMat A αP αD hαQ z'.1 z'.2.1 (Set.mem_univ z.2.2)
  exact hQ.trans (hD.trans hP)

/-- Core-conditioned iterate sequence generated by Algorithm 1 (`alg:ccd_tf`). -/
noncomputable def algConditionedSeq {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (αP αD αQ δ M : ℝ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) :
    ℕ → Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ :=
  fun t ↦ (condCoreStep A αP αD αQ δ M)^[t] z₀

/-- Definitional formula for `algConditionedSeq`. -/
theorem algConditionedSeq_def {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (αP αD αQ δ M : ℝ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) :
    algConditionedSeq A αP αD αQ δ M z₀ =
      fun t ↦ (condCoreStep A αP αD αQ δ M)^[t] z₀ := by
  rfl

/-- Base iterate of `algConditionedSeq` at `t = 0`. -/
@[simp]
theorem algConditionedSeq_zero {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (αP αD αQ δ M : ℝ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) :
    algConditionedSeq A αP αD αQ δ M z₀ 0 = z₀ := by
  rfl

/-- Recurrence relation for `algConditionedSeq` at `t + 1`. -/
@[simp]
theorem algConditionedSeq_succ {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (αP αD αQ δ M : ℝ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ)
    (t : ℕ) :
    algConditionedSeq A αP αD αQ δ M z₀ (t + 1) =
      condCoreStep A αP αD αQ δ M (algConditionedSeq A αP αD αQ δ M z₀ t) := by
  rw [algConditionedSeq_def]
  exact Function.iterate_succ_apply' (condCoreStep A αP αD αQ δ M) t z₀

/-- Every iterate of `algConditionedSeq` keeps its core matrix in `coreAdmissibleSet r δ M`. -/
theorem algConditionedSeq_mem_coreAdmissibleSet {m r n : ℕ} [NeZero r]
    (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ : ℝ) {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M)
    {z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ}
    (hz₀ : z₀.2.1 ∈ coreAdmissibleSet r δ M) (t : ℕ) :
    (algConditionedSeq A αP αD αQ δ M z₀ t).2.1 ∈ coreAdmissibleSet r δ M := by
  induction t with
  | zero => exact hz₀
  | succ t ih =>
      rw [algConditionedSeq_succ]
      exact condCoreStep_mem_coreAdmissibleSet A αP αD αQ hδ hδM ih

/-- Every iterate of `algConditionedSeq` satisfies the core condition-number bound
`κ(D^t) ≤ M / δ` whenever `D⁰ ∈ coreAdmissibleSet r δ M`. -/
theorem algConditionedSeq_condNumber_le {m r n : ℕ} [NeZero r]
    (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ : ℝ) {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M)
    {z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ}
    (hz₀ : z₀.2.1 ∈ coreAdmissibleSet r δ M) (t : ℕ) :
    condNumber (algConditionedSeq A αP αD αQ δ M z₀ t).2.1 ≤ ENNReal.ofReal (M / δ) :=
  condNumber_le_of_mem_coreAdmissibleSet hδ
    (algConditionedSeq_mem_coreAdmissibleSet A αP αD αQ hδ hδM hz₀ t)

/-- One-step objective monotonicity along `algConditionedSeq`. -/
theorem algConditionedSeq_objective_succ_le {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {αP : ℝ} (αD : ℝ) {αQ : ℝ} (δ M : ℝ) (hαP : 0 < αP) (hαQ : 0 < αQ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ)
    (t : ℕ) :
    quadraticObjective A αP αD αQ
        (algConditionedSeq A αP αD αQ δ M z₀ (t + 1)).1
        (algConditionedSeq A αP αD αQ δ M z₀ (t + 1)).2.1
        (algConditionedSeq A αP αD αQ δ M z₀ (t + 1)).2.2 ≤
      quadraticObjective A αP αD αQ
        (algConditionedSeq A αP αD αQ δ M z₀ t).1
        (algConditionedSeq A αP αD αQ δ M z₀ t).2.1
        (algConditionedSeq A αP αD αQ δ M z₀ t).2.2 := by
  rw [algConditionedSeq_succ]
  exact condCoreStep_objective_le A αD δ M hαP hαQ _

/-- The objective sequence along `algConditionedSeq` is antitone (monotonically nonincreasing). -/
theorem algConditionedSeq_objective_antitone {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {αP : ℝ} (αD : ℝ) {αQ : ℝ} (δ M : ℝ) (hαP : 0 < αP) (hαQ : 0 < αQ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) :
    Antitone (fun t ↦ quadraticObjective A αP αD αQ
      (algConditionedSeq A αP αD αQ δ M z₀ t).1
      (algConditionedSeq A αP αD αQ δ M z₀ t).2.1
      (algConditionedSeq A αP αD αQ δ M z₀ t).2.2) :=
  antitone_nat_of_succ_le (algConditionedSeq_objective_succ_le A αD δ M hαP hαQ z₀)

/-- Unconstrained sweep of Algorithm 1 (`preprint.tex:969-971`, `Else` branch
`D^{t+1} = D_hat`). -/
noncomputable def algUnconstrainedStep {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (αP αD αQ : ℝ)
    (z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) :
    Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ :=
  let P' := pUpdateMat A αP z.2.1 z.2.2
  let D' := dUpdateMat A αD P' z.2.2
  let Q' := qUpdateMat A αQ P' D'
  (P', D', Q')

/-- Definitional formula for `algUnconstrainedStep`. -/
theorem algUnconstrainedStep_def {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ : ℝ)
    (z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) :
    algUnconstrainedStep A αP αD αQ z =
      let P' := pUpdateMat A αP z.2.1 z.2.2
      let D' := dUpdateMat A αD P' z.2.2
      let Q' := qUpdateMat A αQ P' D'
      (P', D', Q') := by
  rfl

/-- `algUnconstrainedStep` coincides with `altSweepStep`. -/
theorem algUnconstrainedStep_eq_altSweepStep {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (αP αD αQ : ℝ) :
    algUnconstrainedStep (r := r) A αP αD αQ = altSweepStep (r := r) A αP αD αQ := by
  funext z
  rw [algUnconstrainedStep_def, altSweepStep_def]

/-- Unconstrained trajectory of Algorithm 1 (`Else` branch, no core bounds imposed). -/
noncomputable def algUnconstrainedSeq {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (αP αD αQ : ℝ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) :
    ℕ → Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ :=
  fun t ↦ (algUnconstrainedStep A αP αD αQ)^[t] z₀

/-- Definitional formula for `algUnconstrainedSeq`. -/
theorem algUnconstrainedSeq_def {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ : ℝ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) :
    algUnconstrainedSeq A αP αD αQ z₀ =
      fun t ↦ (algUnconstrainedStep A αP αD αQ)^[t] z₀ := by
  rfl

/-- Base iterate of `algUnconstrainedSeq` at `t = 0`. -/
@[simp]
theorem algUnconstrainedSeq_zero {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ : ℝ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) :
    algUnconstrainedSeq A αP αD αQ z₀ 0 = z₀ := by
  rfl

/-- Recurrence relation for `algUnconstrainedSeq` at `t + 1`. -/
@[simp]
theorem algUnconstrainedSeq_succ {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ : ℝ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ)
    (t : ℕ) :
    algUnconstrainedSeq A αP αD αQ z₀ (t + 1) =
      algUnconstrainedStep A αP αD αQ (algUnconstrainedSeq A αP αD αQ z₀ t) := by
  rw [algUnconstrainedSeq_def]
  exact Function.iterate_succ_apply' (algUnconstrainedStep A αP αD αQ) t z₀

/-- The unconstrained Algorithm 1 trajectory `algUnconstrainedSeq` coincides identically with
`altSeq`. -/
theorem algUnconstrainedSeq_eq_altSeq {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (αP αD αQ : ℝ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) :
    algUnconstrainedSeq A αP αD αQ z₀ = altSeq A αP αD αQ z₀ := by
  funext t
  induction t with
  | zero => rw [algUnconstrainedSeq_zero, altSeq_zero]
  | succ t ih =>
      rw [algUnconstrainedSeq_succ, altSeq_succ, ih, algUnconstrainedStep_eq_altSweepStep]

end AlgorithmSteps

section AlgorithmDiagnostics

open scoped Matrix.Norms.Frobenius

/-- Boundedness of `algConditionedSeq` for positive regularization parameters `αP, αD, αQ > 0`. -/
theorem isBounded_range_algConditionedSeq {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {αP αD αQ : ℝ} (δ M : ℝ) (hαP : 0 < αP) (hαD : 0 < αD) (hαQ : 0 < αQ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) :
    Bornology.IsBounded (Set.range (algConditionedSeq A αP αD αQ δ M z₀)) := by
  let R₀ := Real.sqrt
    (2 * quadraticObjective A αP αD αQ z₀.1 z₀.2.1 z₀.2.2 / min αP (min αD αQ))
  have hc_pos : 0 < min αP (min αD αQ) := lt_min hαP (lt_min hαD hαQ)
  have hR0_nn : 0 ≤ R₀ := Real.sqrt_nonneg _
  rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix (Fin m) (Fin r) ℝ ×
    Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ)]
  refine ⟨R₀, ?_⟩
  rintro z ⟨t, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  let zt := algConditionedSeq A αP αD αQ δ M z₀ t
  have hanti := algConditionedSeq_objective_antitone A αD δ M hαP hαQ z₀ (Nat.zero_le t)
  dsimp only at hanti
  rw [algConditionedSeq_zero] at hanti
  have hres_nn : 0 ≤ (1 / 2 : ℝ) * ‖A - zt.1 * zt.2.1 * zt.2.2‖ ^ 2 := by positivity
  have hcP : min αP (min αD αQ) / 2 ≤ αP / 2 := by gcongr; exact min_le_left _ _
  have hcD : min αP (min αD αQ) / 2 ≤ αD / 2 := by
    gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
  have hcQ : min αP (min αD αQ) / 2 ≤ αQ / 2 := by
    gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
  have h1 : (min αP (min αD αQ) / 2) * ‖zt.1‖ ^ 2 ≤ (αP / 2) * ‖zt.1‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcP (sq_nonneg _)
  have h2 : (min αP (min αD αQ) / 2) * ‖zt.2.1‖ ^ 2 ≤ (αD / 2) * ‖zt.2.1‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcD (sq_nonneg _)
  have h3 : (min αP (min αD αQ) / 2) * ‖zt.2.2‖ ^ 2 ≤ (αQ / 2) * ‖zt.2.2‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcQ (sq_nonneg _)
  rw [quadraticObjective_def, quadraticReg_def] at hanti
  have hsum : (min αP (min αD αQ) / 2) * (‖zt.1‖ ^ 2 + ‖zt.2.1‖ ^ 2 + ‖zt.2.2‖ ^ 2) ≤
      quadraticObjective A αP αD αQ z₀.1 z₀.2.1 z₀.2.2 := by
    dsimp only [zt] at h1 h2 h3 hres_nn ⊢
    linarith
  have hR₀_sq : R₀ ^ 2 =
      2 * quadraticObjective A αP αD αQ z₀.1 z₀.2.1 z₀.2.2 / min αP (min αD αQ) :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num)
      (quadraticObjective_nonneg A hαP.le hαD.le hαQ.le z₀.1 z₀.2.1 z₀.2.2)) hc_pos.le)
  have hbound (x : ℝ) (hx : (min αP (min αD αQ) / 2) * x ^ 2 ≤
      quadraticObjective A αP αD αQ z₀.1 z₀.2.1 z₀.2.2) : x ≤ R₀ := by
    have hsq : x ^ 2 ≤ R₀ ^ 2 := by
      rw [hR₀_sq, le_div_iff₀ hc_pos]
      linarith
    exact (abs_le_of_sq_le_sq' hsq hR0_nn).2
  have hP : ‖zt.1‖ ≤ R₀ := by
    have hnn1 : 0 ≤ (min αP (min αD αQ) / 2) * ‖zt.2.1‖ ^ 2 := by positivity
    have hnn2 : 0 ≤ (min αP (min αD αQ) / 2) * ‖zt.2.2‖ ^ 2 := by positivity
    exact hbound ‖zt.1‖ (by linarith)
  have hD : ‖zt.2.1‖ ≤ R₀ := by
    have hnn1 : 0 ≤ (min αP (min αD αQ) / 2) * ‖zt.1‖ ^ 2 := by positivity
    have hnn2 : 0 ≤ (min αP (min αD αQ) / 2) * ‖zt.2.2‖ ^ 2 := by positivity
    exact hbound ‖zt.2.1‖ (by linarith)
  have hQ : ‖zt.2.2‖ ≤ R₀ := by
    have hnn1 : 0 ≤ (min αP (min αD αQ) / 2) * ‖zt.1‖ ^ 2 := by positivity
    have hnn2 : 0 ≤ (min αP (min αD αQ) / 2) * ‖zt.2.1‖ ^ 2 := by positivity
    exact hbound ‖zt.2.2‖ (by linarith)
  change ‖zt‖ ≤ R₀
  simp only [Prod.norm_def]
  exact max_le hP (max_le hD hQ)

/-- Corollary of `alternating_convergence_full_data_quadratic` for the unconstrained Algorithm 1
trajectory `algUnconstrainedSeq`. -/
theorem algUnconstrainedSeq_convergence {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {αP αD αQ : ℝ} (hαP : 0 < αP) (hαD : 0 < αD) (hαQ : 0 < αQ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) :
    (∀ t : ℕ, quadObjFun A r αP αD αQ (algUnconstrainedSeq A αP αD αQ z₀ (t + 1)) ≤
        quadObjFun A r αP αD αQ (algUnconstrainedSeq A αP αD αQ z₀ t)) ∧
      Bornology.IsBounded (Set.range (algUnconstrainedSeq A αP αD αQ z₀)) ∧
      Summable (fun t ↦
        ‖(algUnconstrainedSeq A αP αD αQ z₀ (t + 1)).1 -
            (algUnconstrainedSeq A αP αD αQ z₀ t).1‖ ^ 2 +
          ‖(algUnconstrainedSeq A αP αD αQ z₀ (t + 1)).2.1 -
            (algUnconstrainedSeq A αP αD αQ z₀ t).2.1‖ ^ 2 +
          ‖(algUnconstrainedSeq A αP αD αQ z₀ (t + 1)).2.2 -
            (algUnconstrainedSeq A αP αD αQ z₀ t).2.2‖ ^ 2) ∧
      (∀ x ∈ PaperLib.Optimization.omegaLimitSet (algUnconstrainedSeq A αP αD αQ z₀),
        fderiv ℝ (quadObjFun A r αP αD αQ) x = 0) ∧
      (Summable (fun t ↦
          ‖algUnconstrainedSeq A αP αD αQ z₀ (t + 1) -
            algUnconstrainedSeq A αP αD αQ z₀ t‖) ∧
        ∃ z_star, Tendsto (algUnconstrainedSeq A αP αD αQ z₀) atTop (𝓝 z_star) ∧
          fderiv ℝ (quadObjFun A r αP αD αQ) z_star = 0) := by
  rw [algUnconstrainedSeq_eq_altSeq]
  exact alternating_convergence_full_data_quadratic A hαP hαD hαQ z₀

/-- Relative Frobenius reconstruction error `‖A - P * D * Q‖_F / ‖A‖_F`. -/
noncomputable def relErr {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) : ℝ :=
  ‖A - P * D * Q‖ / ‖A‖

/-- Definitional formula for `relErr`. -/
theorem relErr_def {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) :
    relErr A P D Q = ‖A - P * D * Q‖ / ‖A‖ := by
  rfl

/-- `relErr` is always nonnegative. -/
theorem relErr_nonneg {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) :
    0 ≤ relErr A P D Q :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- `relErr A P D Q = 0` whenever `P * D * Q = A`. -/
theorem relErr_eq_zero_of_eq {m r n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {P : Matrix (Fin m) (Fin r) ℝ} {D : Matrix (Fin r) (Fin r) ℝ}
    {Q : Matrix (Fin r) (Fin n) ℝ} (h : P * D * Q = A) :
    relErr A P D Q = 0 := by
  rw [relErr_def, h, sub_self, norm_zero, zero_div]

/-- Clean-signal relative Frobenius error `‖A₀ - P * D * Q‖_F / ‖A₀‖_F` against noiseless `A₀`. -/
noncomputable def cleanErr {m r n : ℕ} (A₀ : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) : ℝ :=
  ‖A₀ - P * D * Q‖ / ‖A₀‖

/-- Definitional formula for `cleanErr`. -/
theorem cleanErr_def {m r n : ℕ} (A₀ : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) :
    cleanErr A₀ P D Q = ‖A₀ - P * D * Q‖ / ‖A₀‖ := by
  rfl

/-- `cleanErr` is always nonnegative. -/
theorem cleanErr_nonneg {m r n : ℕ} (A₀ : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) :
    0 ≤ cleanErr A₀ P D Q :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- `cleanErr A₀ P D Q = 0` whenever `P * D * Q = A₀`. -/
theorem cleanErr_eq_zero_of_eq {m r n : ℕ} {A₀ : Matrix (Fin m) (Fin n) ℝ}
    {P : Matrix (Fin m) (Fin r) ℝ} {D : Matrix (Fin r) (Fin r) ℝ}
    {Q : Matrix (Fin r) (Fin n) ℝ} (h : P * D * Q = A₀) :
    cleanErr A₀ P D Q = 0 := by
  rw [cleanErr_def, h, sub_self, norm_zero, zero_div]

/-- Relative objective decrease `Δ_t = (Φ_A(z_prev) - Φ_A(z_curr)) / max 1 (Φ_A(z_prev))`. -/
noncomputable def relObjDecrease {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ : ℝ)
    (z_prev z_curr : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) : ℝ :=
  (quadraticObjective A αP αD αQ z_prev.1 z_prev.2.1 z_prev.2.2 -
      quadraticObjective A αP αD αQ z_curr.1 z_curr.2.1 z_curr.2.2) /
    max 1 (quadraticObjective A αP αD αQ z_prev.1 z_prev.2.1 z_prev.2.2)

/-- Definitional formula for `relObjDecrease`. -/
theorem relObjDecrease_def {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ : ℝ)
    (z_prev z_curr : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) :
    relObjDecrease A αP αD αQ z_prev z_curr =
      (quadraticObjective A αP αD αQ z_prev.1 z_prev.2.1 z_prev.2.2 -
          quadraticObjective A αP αD αQ z_curr.1 z_curr.2.1 z_curr.2.2) /
        max 1 (quadraticObjective A αP αD αQ z_prev.1 z_prev.2.1 z_prev.2.2) := by
  rfl

/-- `relObjDecrease` is nonnegative whenever the objective does not increase. -/
theorem relObjDecrease_nonneg_of_le {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ : ℝ)
    {z_prev z_curr : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ}
    (hle : quadraticObjective A αP αD αQ z_curr.1 z_curr.2.1 z_curr.2.2 ≤
      quadraticObjective A αP αD αQ z_prev.1 z_prev.2.1 z_prev.2.2) :
    0 ≤ relObjDecrease A αP αD αQ z_prev z_curr :=
  div_nonneg (sub_nonneg.mpr hle) (zero_le_one.trans (le_max_left 1 _))

/-- Along `algConditionedSeq`, the relative objective decrease `relObjDecrease` is nonnegative at
every step (`0 < αP, 0 < αQ`). -/
theorem relObjDecrease_algConditionedSeq_nonneg {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {αP : ℝ} (αD : ℝ) {αQ : ℝ} (δ M : ℝ) (hαP : 0 < αP) (hαQ : 0 < αQ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ)
    (t : ℕ) :
    0 ≤ relObjDecrease A αP αD αQ (algConditionedSeq A αP αD αQ δ M z₀ t)
      (algConditionedSeq A αP αD αQ δ M z₀ (t + 1)) :=
  relObjDecrease_nonneg_of_le A αP αD αQ
    (algConditionedSeq_objective_succ_le A αD δ M hαP hαQ z₀ t)

/-- Relative step size
`s_t = (‖P' - P‖_F + ‖D' - D‖_F + ‖Q' - Q‖_F) / max 1 (‖P‖_F + ‖D‖_F + ‖Q‖_F)`. -/
noncomputable def relStepSize {m r n : ℕ}
    (z_prev z_curr : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) : ℝ :=
  (‖z_curr.1 - z_prev.1‖ + ‖z_curr.2.1 - z_prev.2.1‖ + ‖z_curr.2.2 - z_prev.2.2‖) /
    max 1 (‖z_prev.1‖ + ‖z_prev.2.1‖ + ‖z_prev.2.2‖)

/-- Definitional formula for `relStepSize`. -/
theorem relStepSize_def {m r n : ℕ}
    (z_prev z_curr : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) :
    relStepSize z_prev z_curr =
      (‖z_curr.1 - z_prev.1‖ + ‖z_curr.2.1 - z_prev.2.1‖ + ‖z_curr.2.2 - z_prev.2.2‖) /
        max 1 (‖z_prev.1‖ + ‖z_prev.2.1‖ + ‖z_prev.2.2‖) := by
  rfl

/-- `relStepSize` is always nonnegative. -/
theorem relStepSize_nonneg {m r n : ℕ}
    (z_prev z_curr : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) :
    0 ≤ relStepSize z_prev z_curr :=
  div_nonneg (by positivity) (zero_le_one.trans (le_max_left 1 _))

/-- `relStepSize z z = 0`. -/
@[simp]
theorem relStepSize_self {m r n : ℕ}
    (z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) :
    relStepSize z z = 0 := by
  simp [relStepSize_def]

/-- Stopping criterion of Algorithm 1: `max Δ_t s_t ≤ τ ∨ t = Tmax`. -/
def stoppingCriterion {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ : ℝ)
    (z_prev z_curr : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ)
    (τ : ℝ) (t Tmax : ℕ) : Prop :=
  max (relObjDecrease A αP αD αQ z_prev z_curr) (relStepSize z_prev z_curr) ≤ τ ∨ t = Tmax

/-- Definitional unfolding of `stoppingCriterion`. -/
theorem stoppingCriterion_def {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ : ℝ)
    (z_prev z_curr : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ)
    (τ : ℝ) (t Tmax : ℕ) :
    stoppingCriterion A αP αD αQ z_prev z_curr τ t Tmax =
      (max (relObjDecrease A αP αD αQ z_prev z_curr) (relStepSize z_prev z_curr) ≤ τ ∨
        t = Tmax) := by
  rfl

@[simp, grind =]
theorem stoppingCriterion_iff {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ : ℝ)
    (z_prev z_curr : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ)
    (τ : ℝ) (t Tmax : ℕ) :
    stoppingCriterion A αP αD αQ z_prev z_curr τ t Tmax ↔
      max (relObjDecrease A αP αD αQ z_prev z_curr) (relStepSize z_prev z_curr) ≤ τ ∨
        t = Tmax :=
  Iff.rfl

/-- Reaching `Tmax` satisfies `stoppingCriterion`. -/
theorem stoppingCriterion_of_eq_Tmax {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ : ℝ)
    (z_prev z_curr : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ)
    (τ : ℝ) (Tmax : ℕ) :
    stoppingCriterion A αP αD αQ z_prev z_curr τ Tmax Tmax :=
  Or.inr rfl

/-- Any fixed point (`z_curr = z_prev`) satisfies `stoppingCriterion` for every `0 ≤ τ`. -/
theorem stoppingCriterion_of_fixed_point {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (αP αD αQ : ℝ)
    (z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) (t Tmax : ℕ) :
    stoppingCriterion A αP αD αQ z z τ t Tmax := by
  left
  have h0 : relObjDecrease A αP αD αQ z z = 0 := by simp [relObjDecrease_def]
  rw [h0, relStepSize_self, max_self]
  exact hτ

end AlgorithmDiagnostics

/-! ### Per-Sweep Arithmetic Complexity Bounds -/

section PerSweepComplexity

/-- Floating-point operation count `2 * a * b * c` for multiplying an `a × b` matrix by a `b × c`
matrix. -/
def matMulOps (a b c : ℕ) : ℕ := 2 * a * b * c

/-- Definitional formula for `matMulOps`. -/
theorem matMulOps_def (a b c : ℕ) : matMulOps a b c = 2 * a * b * c := by rfl

/-- Sparse matrix-thin-matrix multiplication cost `2 * nnz * r`. -/
def sparseMatMulOps (nnz r : ℕ) : ℕ := 2 * nnz * r

/-- Definitional formula for `sparseMatMulOps`. -/
theorem sparseMatMulOps_def (nnz r : ℕ) : sparseMatMulOps nnz r = 2 * nnz * r := by rfl

/-- Number of nonzero entries `nnz(A)` of a matrix `A : Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def matrixNnz {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  (@Finset.filter _ (fun p : Fin m × Fin n ↦ A p.1 p.2 ≠ 0) (Classical.decPred _)
    Finset.univ).card

/-- Definitional formula for `matrixNnz`. -/
theorem matrixNnz_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixNnz A =
      (@Finset.filter _ (fun p : Fin m × Fin n ↦ A p.1 p.2 ≠ 0) (Classical.decPred _)
        Finset.univ).card := by
  rfl

/-- `matrixNnz A ≤ m * n`. -/
theorem matrixNnz_le_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : matrixNnz A ≤ m * n := by
  rw [matrixNnz_def]
  exact (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_fin])

/-- Exact arithmetic operation count for one dense alternating sweep (`P`, `D`, `Q` updates):
- `P`-update: `A * Qᵀ`, `(A * Qᵀ) * Dᵀ`, `Q * Qᵀ`, `D * (Q * Qᵀ) * Dᵀ`, and `r × r` solve with
  `m` right-hand sides (`r^3 + m * r^2`).
- `D`-update: `P'ᵀ * P'`, `P'ᵀ * A`, `(P'ᵀ * A) * Qᵀ`, and `r × r` Sylvester solve (`4 * r^3`).
- `Q`-update: `D'ᵀ * (P'ᵀ * P') * D'`, `D'ᵀ * (P'ᵀ * A)`, and `r × r` solve with `n` right-hand
  sides (`r^3 + n * r^2`). -/
def denseSweepOps (m n r : ℕ) : ℕ :=
  matMulOps m n r + matMulOps m r r + matMulOps r n r + 2 * matMulOps r r r +
    (r ^ 3 + m * r ^ 2) +
    (matMulOps r m r + matMulOps r m n + matMulOps r n r + 4 * r ^ 3) +
    (2 * matMulOps r r r + matMulOps r r n + (r ^ 3 + n * r ^ 2))

/-- Definitional formula for `denseSweepOps`. -/
theorem denseSweepOps_def (m n r : ℕ) :
    denseSweepOps m n r =
      matMulOps m n r + matMulOps m r r + matMulOps r n r + 2 * matMulOps r r r +
        (r ^ 3 + m * r ^ 2) +
      (matMulOps r m r + matMulOps r m n + matMulOps r n r + 4 * r ^ 3) +
      (2 * matMulOps r r r + matMulOps r r n + (r ^ 3 + n * r ^ 2)) := by
  rfl

/-- Sparse alternating sweep operation count, replacing the dense products `A * Qᵀ` and
`P'ᵀ * A` with `sparseMatMulOps nnz r`. -/
def sparseSweepOps (nnz m n r : ℕ) : ℕ :=
  sparseMatMulOps nnz r + matMulOps m r r + matMulOps r n r + 2 * matMulOps r r r +
    (r ^ 3 + m * r ^ 2) +
    (matMulOps r m r + sparseMatMulOps nnz r + matMulOps r n r + 4 * r ^ 3) +
    (2 * matMulOps r r r + matMulOps r r n + (r ^ 3 + n * r ^ 2))

/-- Definitional formula for `sparseSweepOps`. -/
theorem sparseSweepOps_def (nnz m n r : ℕ) :
    sparseSweepOps nnz m n r =
      sparseMatMulOps nnz r + matMulOps m r r + matMulOps r n r + 2 * matMulOps r r r +
        (r ^ 3 + m * r ^ 2) +
      (matMulOps r m r + sparseMatMulOps nnz r + matMulOps r n r + 4 * r ^ 3) +
      (2 * matMulOps r r r + matMulOps r r n + (r ^ 3 + n * r ^ 2)) := by
  rfl

/-- Closed-form polynomial expansion of `denseSweepOps`. -/
theorem denseSweepOps_eq (m n r : ℕ) :
    denseSweepOps m n r = 4 * (m * n * r) + 5 * (m * r ^ 2) + 7 * (n * r ^ 2) + 14 * r ^ 3 := by
  simp only [denseSweepOps_def, matMulOps_def]
  ring

/-- Closed-form polynomial expansion of `sparseSweepOps`. -/
theorem sparseSweepOps_eq (nnz m n r : ℕ) :
    sparseSweepOps nnz m n r =
      4 * (nnz * r) + 5 * (m * r ^ 2) + 7 * (n * r ^ 2) + 14 * r ^ 3 := by
  simp only [sparseSweepOps_def, sparseMatMulOps_def, matMulOps_def]
  ring

/-- Dense per-sweep complexity bound `O(m * n * r + (m + n) * r^2 + r^3)`. -/
theorem denseSweepOps_le_bigO :
    ∃ C > 0, ∀ m n r : ℕ, r ≤ min m n →
      denseSweepOps m n r ≤ C * (m * n * r + (m + n) * r ^ 2 + r ^ 3) := by
  refine ⟨14, by norm_num, fun m n r _ ↦ ?_⟩
  rw [denseSweepOps_eq]
  calc 4 * (m * n * r) + 5 * (m * r ^ 2) + 7 * (n * r ^ 2) + 14 * r ^ 3
      ≤ 14 * (m * n * r) + 14 * (m * r ^ 2) + 14 * (n * r ^ 2) + 14 * r ^ 3 := by
        gcongr <;> norm_num
    _ = 14 * (m * n * r + (m + n) * r ^ 2 + r ^ 3) := by ring

/-- Square-matrix per-sweep complexity bound `O(n^2 * r)` whenever `r ≤ n`. -/
theorem denseSweepOps_square_le :
    ∃ C > 0, ∀ n r : ℕ, r ≤ n → denseSweepOps n n r ≤ C * (n ^ 2 * r) := by
  refine ⟨30, by norm_num, fun n r hr ↦ ?_⟩
  rw [denseSweepOps_eq]
  have h0 : n * n * r = n ^ 2 * r := by ring
  have h1 : n * r ^ 2 ≤ n ^ 2 * r := by
    calc n * r ^ 2 = n * r * r := by ring
      _ ≤ n * r * n := Nat.mul_le_mul_left (n * r) hr
      _ = n ^ 2 * r := by ring
  have h2 : r ^ 3 ≤ n ^ 2 * r := by
    calc r ^ 3 = (r * r) * r := by ring
      _ ≤ (n * n) * r := Nat.mul_le_mul_right r (Nat.mul_le_mul hr hr)
      _ = n ^ 2 * r := by ring
  calc 4 * (n * n * r) + 5 * (n * r ^ 2) + 7 * (n * r ^ 2) + 14 * r ^ 3
      = 4 * (n ^ 2 * r) + 5 * (n * r ^ 2) + 7 * (n * r ^ 2) + 14 * r ^ 3 := by rw [h0]
    _ ≤ 4 * (n ^ 2 * r) + 5 * (n ^ 2 * r) + 7 * (n ^ 2 * r) + 14 * (n ^ 2 * r) := by gcongr
    _ = 30 * (n ^ 2 * r) := by ring

/-- Sparse per-sweep complexity bound `O(nnz * r + (m + n) * r^2 + r^3)`. -/
theorem sparseSweepOps_le_bigO :
    ∃ C > 0, ∀ nnz m n r : ℕ,
      sparseSweepOps nnz m n r ≤ C * (nnz * r + (m + n) * r ^ 2 + r ^ 3) := by
  refine ⟨14, by norm_num, fun nnz m n r ↦ ?_⟩
  rw [sparseSweepOps_eq]
  calc 4 * (nnz * r) + 5 * (m * r ^ 2) + 7 * (n * r ^ 2) + 14 * r ^ 3
      ≤ 14 * (nnz * r) + 14 * (m * r ^ 2) + 14 * (n * r ^ 2) + 14 * r ^ 3 := by
        gcongr <;> norm_num
    _ = 14 * (nnz * r + (m + n) * r ^ 2 + r ^ 3) := by ring

/-- Sparse sweep operation count never exceeds dense sweep operation count when `nnz ≤ m * n`. -/
theorem sparseSweepOps_le_denseSweepOps_of_le {nnz m n r : ℕ} (hnnz : nnz ≤ m * n) :
    sparseSweepOps nnz m n r ≤ denseSweepOps m n r := by
  rw [sparseSweepOps_eq, denseSweepOps_eq]
  have hmul : nnz * r ≤ m * n * r := Nat.mul_le_mul_right r hnnz
  linarith

/-- Sparse sweep operation count for `A : Matrix (Fin m) (Fin n) ℝ` never exceeds the dense
sweep operation count (`preprint.tex:876-880`). -/
theorem sparseSweepOps_le_denseSweepOps {m n r nnz : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    [DecidablePred fun p : Fin m × Fin n ↦ A p.1 p.2 ≠ 0]
    (hnnz : (Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 ≠ 0).card = nnz) :
    sparseSweepOps nnz m n r ≤ denseSweepOps m n r := by
  refine sparseSweepOps_le_denseSweepOps_of_le ?_
  rw [← hnnz]
  exact (Finset.card_filter_le _ _).trans_eq (by simp [Fintype.card_fin])

end PerSweepComplexity

/-! ### Illustrative Examples 1–5 -/

section IllustrativeExamples

/-- **Example 1 (`ex:exact_rank`, `preprint.tex:1057-1094`)**:
`A = [[3,0,3],[0,1,1],[3,1,4]]` satisfies `A = U * Σ * Uᵀ` with `U = [[1,0],[0,1],[1,1]]` and
`Σ = [[3,0],[0,1]]`, has `A.rank = 2`, belongs to `modelClass 3 3 2`, and does not belong to
`modelClass 3 3 1`. -/
theorem example1_exact_rank :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![3, 0, 3], ![0, 1, 1], ![3, 1, 4]]
    let U : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![1, 1]]
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 0], ![0, 1]]
    U * S * Uᵀ = A ∧ A.rank = 2 ∧ A ∈ modelClass 3 3 2 ∧ A ∉ modelClass 3 3 1 := by
  intro A U S
  have hprod : U * S * Uᵀ = A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, U, S, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hrank_le : A.rank ≤ 2 := by
    rw [← hprod]
    exact rank_mul_three_le U S Uᵀ
  have hrank_ge : 2 ≤ A.rank := by
    let v : Fin 2 → LinearMap.range A.mulVecLin :=
      ![⟨A.mulVecLin ![1, 0, 0], ⟨![1, 0, 0], rfl⟩⟩,
        ⟨A.mulVecLin ![0, 1, 0], ⟨![0, 1, 0], rfl⟩⟩]
    have hv_ind : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hvec : (∑ k : Fin 2, c k • (v k : Fin 3 → ℝ)) = 0 := by
        simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hc
      have hv0_0 : (v 0 : Fin 3 → ℝ) 0 = 3 := by
        simp [v, A]
      have hv0_1 : (v 0 : Fin 3 → ℝ) 1 = 0 := by
        simp [v, A]
      have hv1_0 : (v 1 : Fin 3 → ℝ) 0 = 0 := by
        simp [v, A]
      have hv1_1 : (v 1 : Fin 3 → ℝ) 1 = 1 := by
        simp [v, A]
      have hc0_eq : c 0 = 0 := by
        have h0 := congrFun hvec 0
        simp [Fin.sum_univ_two, hv0_0, hv1_0] at h0
        linarith
      have hc1_eq : c 1 = 0 := by
        have h1 := congrFun hvec 1
        simpa [Fin.sum_univ_two, hv0_1, hv1_1] using h1
      fin_cases i
      · exact hc0_eq
      · exact hc1_eq
    have hcard := hv_ind.fintype_card_le_finrank
    simpa [Fintype.card_fin, Matrix.rank] using hcard
  have hrank : A.rank = 2 := le_antisymm hrank_le hrank_ge
  have hmem2 : A ∈ modelClass 3 3 2 := mem_modelClass_iff.mpr ⟨U, S, Uᵀ, hprod.symm⟩
  have hnot1 : A ∉ modelClass 3 3 1 := not_mem_modelClass_of_lt_rank hrank one_lt_two
  exact ⟨hprod, hrank, hmem2, hnot1⟩

section Example2L2

open scoped Matrix.Norms.L2Operator

/-- **Example 2 (`ex:core_conditioning`, `preprint.tex:1096-1144`)**:
for `0 < ε ≤ 1`, `A = Matrix.diagonal ![1, ε]` admits both the ill-conditioned core
representation `(1, A, 1)` with `condNumber A = ENNReal.ofReal ε⁻¹` and the perfectly conditioned
core representation `(diag(1, √ε), 1, diag(1, √ε))` with `condNumber 1 = 1`. -/
theorem example2_core_conditioning {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, ε]
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, Real.sqrt ε]
    (1 : Matrix (Fin 2) (Fin 2) ℝ) * A * 1 = A ∧
      condNumber A = ENNReal.ofReal ε⁻¹ ∧
      S * (1 : Matrix (Fin 2) (Fin 2) ℝ) * S = A ∧
      condNumber (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  intro A S
  have hprod1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) * A * 1 = A := by simp
  have hunitA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [A, Fin.prod_univ_two, hε0.ne']
  have hcondA : condNumber A = ENNReal.ofReal ε⁻¹ := by
    let d : Fin 2 → ℝ := ![1, ε]
    have hd_nn : ∀ i : Fin 2, 0 ≤ d i := Fin.forall_fin_two.mpr ⟨zero_le_one, hε0.le⟩
    have hd_anti : Antitone d := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · exact hε1
      · exact absurd hij (by decide)
      · exact le_rfl
    let e : Matrix.unitaryGroup (Fin 2) ℝ := 1
    have hmul : A = (e : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal d *
        (e : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp [A, d, e]
    have hsing := Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      A d hd_nn hd_anti e e hmul
    rw [condNumber_eq_div_singularValues hunitA]
    have hs0 : A.toEuclideanLin.singularValues 0 = 1 := by simpa [d] using hsing 0
    have hs1 : A.toEuclideanLin.singularValues (2 - 1) = ε := by simpa [d] using hsing 1
    rw [hs0, hs1, one_div]
  have hprod2 : S * (1 : Matrix (Fin 2) (Fin 2) ℝ) * S = A := by
    rw [Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i
    · simp
    · simp [Real.mul_self_sqrt hε0.le]
  exact ⟨hprod1, hcondA, hprod2, condNumber_one⟩

end Example2L2

section Example3And4Frobenius

open scoped Matrix.Norms.Frobenius

/-- **Example 3 (general missing-entry identity & invariance, `preprint.tex:1146-1178`)**:
with observation mask `W = Matrix.of ![![1, 0, 1], ![1, 1, 0], ![0, 1, 1]]`, for ANY
`A : Matrix (Fin 3) (Fin 3) ℝ` and any factors `(P, D, Q)`, the masked squared residual
`‖W ⊙ (A - P * D * Q)‖_F^2` equals the sum of squared errors over the six observed entries
`(0,0), (0,2), (1,0), (1,1), (2,1), (2,2)`, and `weightedObjective` is invariant to changing
unobserved entries at `(0,1), (1,2), (2,0)`. -/
theorem example3_weighted_missing_general {r : ℕ}
    (A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (P : Matrix (Fin 3) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin 3) ℝ)
    (R : Matrix (Fin 3) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin 3) ℝ → ℝ)
    (hobs : A₁ 0 0 = A₂ 0 0 ∧ A₁ 0 2 = A₂ 0 2 ∧ A₁ 1 0 = A₂ 1 0 ∧
      A₁ 1 1 = A₂ 1 1 ∧ A₁ 2 1 = A₂ 2 1 ∧ A₁ 2 2 = A₂ 2 2) :
    let W : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![1, 1, 0], ![0, 1, 1]]
    let X := P * D * Q
    ‖W ⊙ (A₁ - X)‖ ^ 2 =
        (A₁ 0 0 - X 0 0) ^ 2 + (A₁ 0 2 - X 0 2) ^ 2 +
          (A₁ 1 0 - X 1 0) ^ 2 + (A₁ 1 1 - X 1 1) ^ 2 +
          (A₁ 2 1 - X 2 1) ^ 2 + (A₁ 2 2 - X 2 2) ^ 2 ∧
      ‖W ⊙ (A₁ - X)‖ ^ 2 =
        ∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ W p.1 p.2 = 1),
          (A₁ p.1 p.2 - X p.1 p.2) ^ 2 ∧
      weightedObjective A₁ W R P D Q = weightedObjective A₂ W R P D Q := by
  intro W X
  have hform : ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
      ‖W ⊙ (M - X)‖ ^ 2 =
        (M 0 0 - X 0 0) ^ 2 + (M 0 2 - X 0 2) ^ 2 +
          (M 1 0 - X 1 0) ^ 2 + (M 1 1 - X 1 1) ^ 2 +
          (M 2 1 - X 2 1) ^ 2 + (M 2 2 - X 2 2) ^ 2 := by
    intro M
    rw [frob_norm_sq_eq_sum_sq]
    simp only [Fin.sum_univ_three, Matrix.hadamard_apply, Matrix.sub_apply, W, Matrix.of_apply]
    norm_num
    ring
  have hsum : ‖W ⊙ (A₁ - X)‖ ^ 2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ W p.1 p.2 = 1),
        (A₁ p.1 p.2 - X p.1 p.2) ^ 2 := by
    rw [hform A₁, Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, W, Matrix.of_apply]
    norm_num
    ring
  have hmask : ‖W ⊙ (A₁ - X)‖ ^ 2 = ‖W ⊙ (A₂ - X)‖ ^ 2 := by
    rw [hform A₁, hform A₂, hobs.1, hobs.2.1, hobs.2.2.1, hobs.2.2.2.1, hobs.2.2.2.2.1,
      hobs.2.2.2.2.2]
  refine ⟨hform A₁, hsum, ?_⟩
  rw [weightedObjective_def, weightedObjective_def, hmask]

/-- **Example 3 (`ex:weighted_missing`, `preprint.tex:1146-1178`)**:
specialization to `A = [[5, ?, 1], [4, 3, ?], [?, 2, 1]]` with arbitrary unobserved placeholders
`a01 a12 a20 : ℝ`. -/
theorem example3_weighted_missing {r : ℕ} (a01 a12 a20 : ℝ)
    (P : Matrix (Fin 3) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin 3) ℝ)
    (R : Matrix (Fin 3) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin 3) ℝ → ℝ) :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![5, a01, 1], ![4, 3, a12], ![a20, 2, 1]]
    let A0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![5, 0, 1], ![4, 3, 0], ![0, 2, 1]]
    let W : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![1, 1, 0], ![0, 1, 1]]
    let X := P * D * Q
    ‖W ⊙ (A - X)‖ ^ 2 =
        (5 - X 0 0) ^ 2 + (1 - X 0 2) ^ 2 + (4 - X 1 0) ^ 2 +
          (3 - X 1 1) ^ 2 + (2 - X 2 1) ^ 2 + (1 - X 2 2) ^ 2 ∧
      weightedObjective A W R P D Q = weightedObjective A0 W R P D Q := by
  intro A A0 W X
  have hobs : A 0 0 = A0 0 0 ∧ A 0 2 = A0 0 2 ∧ A 1 0 = A0 1 0 ∧
      A 1 1 = A0 1 1 ∧ A 2 1 = A0 2 1 ∧ A 2 2 = A0 2 2 := by
    simp [A, A0]
  have hgen := example3_weighted_missing_general A A0 P D Q R hobs
  refine ⟨?_, hgen.2.2⟩
  simpa [A] using hgen.1

/-- **Example 4 (`ex:perturbation`, `preprint.tex:1180-1209`)**:
applying `exact_reference_product_stability` with full observations `W = Matrix.of 1`, exact
reference `A₀ = P₀ * D₀ * Q₀`, `‖E‖_F ≤ ε`, and `R(P₀, D₀, Q₀) ≤ c₀ * ε^2` yields
`‖A₀ - P_* * D_* * Q_*‖_F ≤ (1 + √(1 + 2 * c₀)) * ε`. -/
theorem example4_perturbation_recovery {m r n : ℕ}
    (A A₀ E : Matrix (Fin m) (Fin n) ℝ) (hA : A = A₀ + E) {ε c₀ : ℝ}
    (hE : ‖E‖ ≤ ε)
    {R : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ → ℝ}
    (hR : ∀ z, 0 ≤ R z)
    {P_star : Matrix (Fin m) (Fin r) ℝ} {D_star : Matrix (Fin r) (Fin r) ℝ}
    {Q_star : Matrix (Fin r) (Fin n) ℝ}
    (hMin : IsMinOn (fun z ↦ weightedObjective A (Matrix.of 1) R z.1 z.2.1 z.2.2)
      Set.univ (P_star, D_star, Q_star))
    {P₀ : Matrix (Fin m) (Fin r) ℝ} {D₀ : Matrix (Fin r) (Fin r) ℝ}
    {Q₀ : Matrix (Fin r) (Fin n) ℝ}
    (hA₀ : A₀ = P₀ * D₀ * Q₀) (hR₀ : R (P₀, D₀, Q₀) ≤ c₀ * ε ^ 2) :
    ‖A₀ - P_star * D_star * Q_star‖ ≤ (1 + Real.sqrt (1 + 2 * c₀)) * ε := by
  have hE_had : ‖(Matrix.of 1 : Matrix (Fin m) (Fin n) ℝ) ⊙ E‖ ≤ ε := by
    simpa [Matrix.of_one_hadamard] using hE
  have hexact : (Matrix.of 1 : Matrix (Fin m) (Fin n) ℝ) ⊙ (A₀ - P₀ * D₀ * Q₀) = 0 := by
    simp [hA₀]
  have hstab := exact_reference_product_stability A A₀ E (Matrix.of 1) hA hE_had
    (fun z _ ↦ hR z) (Set.mem_univ _) hMin (Set.mem_univ _) hexact
  rw [Matrix.of_one_hadamard] at hstab
  have hε_nn : 0 ≤ ε := (norm_nonneg E).trans hE
  by_cases hε0 : ε = 0
  · subst hε0
    have hR₀_eq : R (P₀, D₀, Q₀) = 0 :=
      le_antisymm (by simpa using hR₀) (hR (P₀, D₀, Q₀))
    simpa [hR₀_eq] using hstab
  · have hε_pos : 0 < ε := lt_of_le_of_ne hε_nn (Ne.symm hε0)
    have hc₀_nn : 0 ≤ c₀ := by
      have hmul_nn : 0 ≤ c₀ * ε ^ 2 := (hR (P₀, D₀, Q₀)).trans hR₀
      exact nonneg_of_mul_nonneg_left hmul_nn (pow_pos hε_pos 2)
    have hrad : Real.sqrt (ε ^ 2 + 2 * R (P₀, D₀, Q₀)) ≤ Real.sqrt (1 + 2 * c₀) * ε := by
      calc Real.sqrt (ε ^ 2 + 2 * R (P₀, D₀, Q₀))
          ≤ Real.sqrt (ε ^ 2 + 2 * (c₀ * ε ^ 2)) :=
            Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt ((1 + 2 * c₀) * ε ^ 2) := by ring_nf
        _ = Real.sqrt (1 + 2 * c₀) * Real.sqrt (ε ^ 2) :=
            Real.sqrt_mul (by linarith) (ε ^ 2)
        _ = Real.sqrt (1 + 2 * c₀) * ε := by rw [Real.sqrt_sq hε_nn]
    calc ‖A₀ - P_star * D_star * Q_star‖
        ≤ ε + Real.sqrt (ε ^ 2 + 2 * R (P₀, D₀, Q₀)) := hstab
      _ ≤ ε + Real.sqrt (1 + 2 * c₀) * ε := add_le_add_right hrad ε
      _ = (1 + Real.sqrt (1 + 2 * c₀)) * ε := by ring

end Example3And4Frobenius

/-- **Example 5 (`ex:scaling`, `preprint.tex:1211-1234`)**:
for `(m, n, r) = (3000, 2000, 100)` and `nnz = 2 * 10^6`, verifies the exact leading dense term
`6 * 10^8`, the `(m + n) * r^2 + r^3` lower-order term `51 * 10^6`, the leading sparse term
`2 * 10^8`, and the instantiated `denseSweepOps` / `sparseSweepOps` bounds. -/
theorem example5_scaling_numbers :
    3000 * 2000 * 100 = 6 * 10 ^ 8 ∧
      (3000 + 2000) * 100 ^ 2 + 100 ^ 3 = 51 * 10 ^ 6 ∧
      2 * 10 ^ 6 * 100 = 2 * 10 ^ 8 ∧
      denseSweepOps 3000 2000 100 ≤
        14 * (3000 * 2000 * 100 + (3000 + 2000) * 100 ^ 2 + 100 ^ 3) ∧
      sparseSweepOps (2 * 10 ^ 6) 3000 2000 100 ≤
        14 * (2 * 10 ^ 6 * 100 + (3000 + 2000) * 100 ^ 2 + 100 ^ 3) ∧
      sparseSweepOps (2 * 10 ^ 6) 3000 2000 100 < denseSweepOps 3000 2000 100 := by
  simp only [denseSweepOps_eq, sparseSweepOps_eq]
  norm_num

end IllustrativeExamples

end Papers.arxiv_2409_06321
