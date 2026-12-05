/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinit Ranjan, Bartolomeo Stellato,
   "Verification of first-order methods for parametric quadratic optimization",
   arXiv:2403.03331, https://arxiv.org/abs/2403.03331, DOI:
   https://doi.org/10.1007/s10107-025-02261-w. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.Optimization.FirstOrder.GradientResidualContraction
public import Papers.arxiv_2403_03331.Relaxations

/-!
# Nonnegative Least Squares, Projected Gradient Descent, Silver Schedules, and Consensus VPSDP

Formalization of Section 5 (`\label{sec:experiments}` benchmark metrics `VPSDP`, `PEP`, `SM`),
Section 5.1 (`\label{subsec:nnls}`, Algorithm 1 `\label{alg:proj_gd}`), and
Appendix C (`\label{apx:sdp_coupling}`, complete `K = 2` consensus-variable
VPSDP) of *Verification of First-Order Methods for Parametric Quadratic Optimization* (Ranjan &
Stellato, `arXiv:2403.03331`).

## Main declarations

- **Section 5 benchmark metrics**:
  `sampleMaxResidualSq`, `sampleMaxResidualSq_def`, `sampleMaxResidualSq_nonneg`,
  `vpResidualSq_le_sampleMaxResidualSq`, `exists_mem_vpResidualSq_eq_sampleMaxResidualSq`,
  `sampleMaxResidualSq_le_vpOptVal`, `pep_ratio_le_of_sampleMaxResidualSq_le`.
- **NNLS problem & KKT optimality**:
  `nnlsObj`, `nnlsObj_def`, `nnlsObj_nonneg`, `nnlsObj_eq_qpObj`, `IsNnlsOptimal`,
  `isNnlsOptimal_def`, `isNnlsOptimal_iff`, `isNnlsOptimal_iff_isQPPrimalOpt`,
  `isNnlsOptimal_iff_isPQPOptimal`, `isNnlsOptimal_iff_kkt`.
- **Algorithm 1: Projected gradient descent**:
  `nnlsMatA`, `nnlsMatB`, `nnlsPgdStep`, `nnlsMatA_mulVec_add_nnlsMatB_mulVec`,
  `isAffineStep_nnls_and_vecMax_iff`, `nnlsPgdStep_eq_operatorChain`,
  `isFixedPt_nnlsPgdStep_iff_isNnlsOptimal`, `norm_nnlsPgdStep_sub_le`,
  `norm_nnlsPgdStep_iterate_sub_opt_le`, `norm_nnlsPgdStep_iterate_sub_pred_le`,
  `nnls_optimal_step_two_div_add`, `nnls_boundary_two_div_L_pep_vs_pgd_fin2`.
- **Variable step-size & Altschuler–Parrilo silver schedule**:
  `nnlsScheduleRollout`, `silverRatio`, `silverRatio_sq`, `two_lt_silverRatio`,
  `silverSchedule`, `silverSchedule_length`, `silverSchedule_pos`,
  `nnls_silver_vs_constant_step_fin2`.
- **Appendix C: `K = 2` consensus-variable VPSDP**:
  `NnlsK2ConsensusVars`, `IsNnlsK2ConsensusFeasible`, `nnlsK2ConsensusObj`,
  `nnls_apxC_minimize_counterexample_fin2`, `posSemidef_rankOneLift_b_of_consensus`,
  `mem_l2BallRelaxSet_of_consensus`, `norm_sub_le_of_consensus`,
  `nnlsK2ConsensusLift`, `isNnlsK2ConsensusFeasible_lift`,
  `nnlsK2ConsensusObj_lift`, `isVerifiedWithin_of_nnlsK2Consensus_le`,
  `vpOptVal_le_of_nnlsK2Consensus_le`, `nnls_predicates_witnesses_fin2`.

## Source correspondence

Anchored to `perf_verify_qp.tex`:
- `\label{sec:experiments}` (lines 1191–1217): `sampleMaxResidualSq`,
  `sampleMaxResidualSq_le_vpOptVal`, `pep_ratio_le_of_sampleMaxResidualSq_le`.
- `\label{subsec:nnls}`, `\label{prob:NNLS}` (lines 1239–1246): `nnlsObj`,
  `nnlsObj_eq_qpObj`, `IsNnlsOptimal`, `isNnlsOptimal_iff_isQPPrimalOpt`,
  `isNnlsOptimal_iff_isPQPOptimal`, `isNnlsOptimal_iff_kkt`.
- `\label{alg:proj_gd}` (lines 1247–1265, 1322–1325): `nnlsMatA`, `nnlsMatB`, `nnlsPgdStep`,
  `isAffineStep_nnls_and_vecMax_iff`, `nnlsPgdStep_eq_operatorChain`,
  `isFixedPt_nnlsPgdStep_iff_isNnlsOptimal`, `norm_nnlsPgdStep_sub_le`,
  `norm_nnlsPgdStep_iterate_sub_pred_le`, `nnls_optimal_step_two_div_add`,
  `nnls_boundary_two_div_L_pep_vs_pgd_fin2`.
- Silver step-size schedule (lines 1270–1272, 1280, 1333–1342): `nnlsScheduleRollout`,
  `silverRatio`, `silverSchedule`, `silverSchedule_length`, `nnls_silver_vs_constant_step_fin2`.
- `\label{apx:sdp_coupling}`, `\label{prob:nnls_vp}` (lines 2476–2588):
  `NnlsK2ConsensusVars`, `IsNnlsK2ConsensusFeasible`, `nnlsK2ConsensusObj`,
  `nnls_apxC_minimize_counterexample_fin2`, `posSemidef_rankOneLift_b_of_consensus`,
  `mem_l2BallRelaxSet_of_consensus`, `norm_sub_le_of_consensus`, `nnlsK2ConsensusLift`,
  `isNnlsK2ConsensusFeasible_lift`, `nnlsK2ConsensusObj_lift`,
  `isVerifiedWithin_of_nnlsK2Consensus_le`, `vpOptVal_le_of_nnlsK2Consensus_le`,
  `nnls_predicates_witnesses_fin2`.

## Formalization notes

- **Appendix C objective sense (`\label{prob:nnls_vp}`, lines 2483 & 2540)**:
  Both `\eqref{prob:nnls_vp}` (line 2483) and the consensus-variable VPSDP (line 2540) write
  `\text{minimize}` instead of `\text{maximize}` on $\|z^2 - z^1\|^2$ and
  $\mathrm{tr}(\mathrm{diffSqMat} \cdot M)$. Minimizing over the nonempty feasible set yields a
  lower bound (`0` on `Fin 2` when `b = 0` lies in the parameter ball, whereas the worst-case
  residual over `‖b - c‖ ≤ r` is strictly positive, witnessed in
  `nnls_apxC_minimize_counterexample_fin2`). Maximizing `nnlsK2ConsensusObj` matches `(VP)`
  `\eqref{prob:general_verifyprob}` and gives sound upper-bound certificates
  (`isVerifiedWithin_of_nnlsK2Consensus_le`, `vpOptVal_le_of_nnlsK2Consensus_le`).
-/

@[expose] public section

open Matrix Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2403_03331

open Optimization

/-! ### 1. Section 5 Benchmark Metrics (`VPSDP`, `PEP`, `SM`) -/

section BenchmarkMetrics

variable {Θ d : Type*} [Fintype d]

/-- Sample-maximum squared fixed-point residual `SM = sup' S (vpResidualSq T K)` over a nonempty
finite sample set `S : Finset ((d → ℝ) × Θ)`. -/
noncomputable def sampleMaxResidualSq (T : Θ → (d → ℝ) → (d → ℝ)) (K : ℕ)
    (S : Finset ((d → ℝ) × Θ)) (hS : S.Nonempty) : ℝ :=
  S.sup' hS (vpResidualSq T K)

/-- Unfolding formula for `sampleMaxResidualSq`. -/
lemma sampleMaxResidualSq_def (T : Θ → (d → ℝ) → (d → ℝ)) (K : ℕ)
    (S : Finset ((d → ℝ) × Θ)) (hS : S.Nonempty) :
    sampleMaxResidualSq T K S hS = S.sup' hS (vpResidualSq T K) := rfl

/-- `sampleMaxResidualSq` is always nonnegative. -/
theorem sampleMaxResidualSq_nonneg (T : Θ → (d → ℝ) → (d → ℝ)) (K : ℕ)
    (S : Finset ((d → ℝ) × Θ)) (hS : S.Nonempty) :
    0 ≤ sampleMaxResidualSq T K S hS := by
  obtain ⟨p, hp⟩ := hS
  exact (vpResidualSq_nonneg T K p).trans (Finset.le_sup' (vpResidualSq T K) hp)

/-- Every sample point `p ∈ S` satisfies `vpResidualSq T K p ≤ sampleMaxResidualSq T K S hS`. -/
theorem vpResidualSq_le_sampleMaxResidualSq (T : Θ → (d → ℝ) → (d → ℝ)) (K : ℕ)
    {S : Finset ((d → ℝ) × Θ)} (hS : S.Nonempty) {p : (d → ℝ) × Θ} (hp : p ∈ S) :
    vpResidualSq T K p ≤ sampleMaxResidualSq T K S hS :=
  Finset.le_sup' (vpResidualSq T K) hp

/-- There exists a sample `p ∈ S` attaining `vpResidualSq T K p = sampleMaxResidualSq T K S hS`. -/
theorem exists_mem_vpResidualSq_eq_sampleMaxResidualSq (T : Θ → (d → ℝ) → (d → ℝ)) (K : ℕ)
    (S : Finset ((d → ℝ) × Θ)) (hS : S.Nonempty) :
    ∃ p ∈ S, vpResidualSq T K p = sampleMaxResidualSq T K S hS := by
  obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup' hS (vpResidualSq T K)
  exact ⟨p, hp, hmax.symm⟩

/-- **Sample-maximum soundness lower bound**: whenever all samples lie in `Z ×ˢ Θ_set` and the
verification image is bounded above, `sampleMaxResidualSq T K S hS ≤ vpOptVal T Z Θ_set K`. -/
theorem sampleMaxResidualSq_le_vpOptVal (T : Θ → (d → ℝ) → (d → ℝ)) (Z : Set (d → ℝ))
    (Θ_set : Set Θ) (K : ℕ) (S : Finset ((d → ℝ) × Θ)) (hS : S.Nonempty)
    (hsub : (↑S : Set ((d → ℝ) × Θ)) ⊆ Z ×ˢ Θ_set)
    (hbdd : BddAbove (vpResidualSq T K '' (Z ×ˢ Θ_set))) :
    sampleMaxResidualSq T K S hS ≤ vpOptVal T Z Θ_set K := by
  rw [sampleMaxResidualSq_def, vpOptVal_def]
  refine Finset.sup'_le hS _ fun p hp ↦ ?_
  exact le_csSup hbdd ⟨p, hsub hp, rfl⟩

/-- **Benchmark improvement ratio inequality**: whenever `0 < sm`, `sm ≤ vpOptVal ≤ vpsdpVal ≤
pepVal`, the PEP improvement ratios satisfy `1 ≤ pepVal / vpsdpVal ≤ pepVal / sm`. -/
theorem pep_ratio_le_of_sampleMaxResidualSq_le {sm vpsdpVal pepVal : ℝ}
    (T : Θ → (d → ℝ) → (d → ℝ)) (Z : Set (d → ℝ)) (Θ_set : Set Θ) (K : ℕ)
    (S : Finset ((d → ℝ) × Θ)) (hS : S.Nonempty)
    (hsub : (↑S : Set ((d → ℝ) × Θ)) ⊆ Z ×ˢ Θ_set)
    (hbdd : BddAbove (vpResidualSq T K '' (Z ×ˢ Θ_set)))
    (hsm_pos : 0 < sm) (hsm_eq : sm = sampleMaxResidualSq T K S hS)
    (hvpsdp : vpOptVal T Z Θ_set K ≤ vpsdpVal) (hpep : vpsdpVal ≤ pepVal) :
    1 ≤ pepVal / vpsdpVal ∧ pepVal / vpsdpVal ≤ pepVal / sm := by
  have hsm_le : sm ≤ vpsdpVal :=
    hsm_eq.symm ▸ (sampleMaxResidualSq_le_vpOptVal T Z Θ_set K S hS hsub hbdd).trans hvpsdp
  have hvpsdp_pos : 0 < vpsdpVal := hsm_pos.trans_le hsm_le
  have hpep_pos : 0 < pepVal := hvpsdp_pos.trans_le hpep
  refine ⟨(one_le_div hvpsdp_pos).mpr hpep, ?_⟩
  exact div_le_div_of_nonneg_left hpep_pos.le hsm_pos hsm_le

end BenchmarkMetrics

/-! ### 2. NNLS Problem & KKT Optimality -/

section NnlsProblem

section NnlsCore
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Nonnegative least-squares objective `(1 / 2) * ‖WithLp.toLp 2 (A *ᵥ x - b)‖ ^ 2`. -/
noncomputable def nnlsObj (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x - b)‖ ^ 2

/-- Unfolding formula for `nnlsObj`. -/
lemma nnlsObj_def (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    nnlsObj A b x = (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x - b)‖ ^ 2 := rfl

/-- `nnlsObj A b x` is always nonnegative. -/
theorem nnlsObj_nonneg (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : 0 ≤ nnlsObj A b x := by
  rw [nnlsObj_def]; positivity

private lemma transpose_mulVec_dotProduct_nnls (A : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    (Aᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by
  rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]

/-- Exact QP reformulation of `nnlsObj A b x`:
`nnlsObj A b x = Optimization.qpObj (Aᵀ * A) (-(Aᵀ *ᵥ b)) x + (1 / 2) * (b ⬝ᵥ b)`. -/
theorem nnlsObj_eq_qpObj (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    nnlsObj A b x = Optimization.qpObj (Aᵀ * A) (-(Aᵀ *ᵥ b)) x + (1 / 2 : ℝ) * (b ⬝ᵥ b) := by
  have h1 : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_comm x, transpose_mulVec_dotProduct_nnls]
  have h2 : b ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ b) ⬝ᵥ x := (transpose_mulVec_dotProduct_nnls A b x).symm
  rw [nnlsObj_def, norm_toLp_two_sq_eq_dotProduct, qpObj_eq_half_quad_add_lin,
    sub_dotProduct, dotProduct_sub, dotProduct_sub, h1, dotProduct_comm (A *ᵥ x) b, h2,
    neg_dotProduct]
  ring

/-- Global optimality predicate for the nonnegative least squares problem over the nonnegative
orthant. -/
def IsNnlsOptimal (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ y, (∀ j, 0 ≤ y j) → nnlsObj A b x ≤ nnlsObj A b y

/-- Unfolding formula for `IsNnlsOptimal`. -/
lemma isNnlsOptimal_def (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    IsNnlsOptimal A b x =
      ((∀ j, 0 ≤ x j) ∧ ∀ y, (∀ j, 0 ≤ y j) → nnlsObj A b x ≤ nnlsObj A b y) := rfl

@[simp, grind =] lemma isNnlsOptimal_iff {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    IsNnlsOptimal A b x ↔
      (∀ j, 0 ≤ x j) ∧ ∀ y, (∀ j, 0 ≤ y j) → nnlsObj A b x ≤ nnlsObj A b y := Iff.rfl

/-- Bridge from `IsNnlsOptimal A b x` to `Optimization.IsQPPrimalOpt` on `-1 *ᵥ x ≤ 0`. -/
theorem isNnlsOptimal_iff_isQPPrimalOpt [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ)
    (x : n → ℝ) :
    IsNnlsOptimal A b x ↔
      Optimization.IsQPPrimalOpt (Aᵀ * A) (-(Aᵀ *ᵥ b)) (-1 : Matrix n n ℝ) 0 x := by
  have hfeas : ∀ y : n → ℝ, Optimization.IsQPFeasible (-1 : Matrix n n ℝ) 0 y ↔ ∀ j, 0 ≤ y j := by
    intro y; rw [Optimization.isQPFeasible_iff]
    exact forall_congr' fun j ↦ by simp [Matrix.neg_mulVec, Matrix.one_mulVec]
  rw [isNnlsOptimal_iff, Optimization.isQPPrimalOpt_iff, hfeas]
  refine and_congr_right fun _ ↦ forall_congr' fun y ↦ ?_
  rw [hfeas, nnlsObj_eq_qpObj, nnlsObj_eq_qpObj]
  exact imp_congr_right fun _ ↦ add_le_add_iff_right _

/-- Bridge from `IsNnlsOptimal A b x` to `IsPQPOptimal (Aᵀ * A) (-(Aᵀ *ᵥ b)) 1 ... x`. -/
theorem isNnlsOptimal_iff_isPQPOptimal [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ)
    (x : n → ℝ) :
    IsNnlsOptimal A b x ↔
      IsPQPOptimal (Aᵀ * A) (-(Aᵀ *ᵥ b)) (1 : Matrix n n ℝ) (fun _ ↦ 0) (fun _ ↦ ⊤) x := by
  have hfeas : ∀ y : n → ℝ,
      IsPQPFeasible (1 : Matrix n n ℝ) (fun _ ↦ 0) (fun _ ↦ ⊤) y ↔ ∀ j, 0 ≤ y j := by
    intro y; rw [isPQPFeasible_iff]
    exact forall_congr' fun j ↦ by simp
  rw [isNnlsOptimal_iff, isPQPOptimal_iff, hfeas]
  refine and_congr_right fun _ ↦ forall_congr' fun y ↦ ?_
  rw [hfeas, nnlsObj_eq_qpObj, nnlsObj_eq_qpObj]
  exact imp_congr_right fun _ ↦ add_le_add_iff_right _

end NnlsCore

private lemma posSemidef_transpose_mul_self {m n : Type*} [Fintype m] [Finite n]
    (A : Matrix m n ℝ) : (Aᵀ * A).PosSemidef := by
  let _ := Fintype.ofFinite n
  have hsym : (Aᵀ * A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hsym)
    fun x ↦ ?_
  have hdot : (Aᵀ *ᵥ (A *ᵥ x)) ⬝ᵥ x = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]
  rw [star_trivial, ← Matrix.mulVec_mulVec, dotProduct_comm x, hdot]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- **Exact KKT complementarity characterization of NNLS optimality**:
`x` is NNLS-optimal iff `x ≥ 0`, `(Aᵀ * A) *ᵥ x - Aᵀ *ᵥ b ≥ 0`, and
`x ⬝ᵥ ((Aᵀ * A) *ᵥ x - Aᵀ *ᵥ b) = 0`. -/
theorem isNnlsOptimal_iff_kkt {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (x : n → ℝ) :
    IsNnlsOptimal A b x ↔
      (∀ j, 0 ≤ x j) ∧ (∀ j, 0 ≤ ((Aᵀ * A) *ᵥ x - Aᵀ *ᵥ b) j) ∧
        x ⬝ᵥ ((Aᵀ * A) *ᵥ x - Aᵀ *ᵥ b) = 0 := by
  classical
  rw [isNnlsOptimal_iff_isQPPrimalOpt,
    Optimization.isQPPrimalOpt_iff_exists_isQPKKT (posSemidef_transpose_mul_self A)]
  refine ⟨?_, ?_⟩
  · rintro ⟨lam, hfeas, hlam_nn, hcomp, hstat⟩
    have hfeas' : ∀ j, 0 ≤ x j := fun j ↦ by
      have hj := hfeas j; simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply,
        Pi.zero_apply, neg_nonpos] at hj; exact hj
    have hlam_eq : lam = (Aᵀ * A) *ᵥ x - Aᵀ *ᵥ b := by
      ext j; have hj := congrFun hstat j
      simp only [Pi.add_apply, Matrix.transpose_neg, Matrix.transpose_one, Matrix.neg_mulVec,
        Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply, Pi.sub_apply] at hj ⊢
      linarith
    refine ⟨hfeas', fun j ↦ hlam_eq ▸ hlam_nn j, ?_⟩
    rw [← hlam_eq, dotProduct_comm]
    calc lam ⬝ᵥ x = ∑ j : n, lam j * x j := rfl
      _ = ∑ j : n, -(lam j * ((-1 *ᵥ x) j - 0)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [Matrix.neg_mulVec, Matrix.one_mulVec]
      _ = ∑ j : n, -(0 : ℝ) := Finset.sum_congr rfl fun j _ ↦ by
          have hj := hcomp j; simpa using congrArg Neg.neg hj
      _ = 0 := by simp
  · rintro ⟨hx_nn, hgrad_nn, hdot⟩
    let lam : n → ℝ := (Aᵀ * A) *ᵥ x - Aᵀ *ᵥ b
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset n), 0 ≤ x j * lam j :=
      fun j _ ↦ mul_nonneg (hx_nn j) (hgrad_nn j)
    have hcomp : ∀ j, x j * lam j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdot j (Finset.mem_univ j)
    refine ⟨lam, fun j ↦ by simp [Matrix.neg_mulVec, Matrix.one_mulVec, hx_nn j], hgrad_nn,
      fun j ↦ ?_, ?_⟩
    · simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply, sub_zero,
        mul_neg, neg_eq_zero]
      rw [mul_comm]; exact hcomp j
    · ext j; simp only [lam, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Pi.sub_apply,
        Matrix.transpose_neg, Matrix.transpose_one, Matrix.neg_mulVec, Matrix.one_mulVec]
      ring

end NnlsProblem

/-! ### 3. Algorithm 1: Projected Gradient Descent -/

section ProjectedGradientDescent

section StepMatrices

/-- State transition matrix `A_t = I - t Aᵀ A` for NNLS projected gradient descent. -/
def nnlsMatA {m n : Type*} [Fintype m] [DecidableEq n] (A : Matrix m n ℝ) (t : ℝ) :
    Matrix n n ℝ := 1 - t • (Aᵀ * A)

/-- Unfolding formula for `nnlsMatA`. -/
lemma nnlsMatA_def {m n : Type*} [Fintype m] [DecidableEq n] (A : Matrix m n ℝ) (t : ℝ) :
    nnlsMatA A t = 1 - t • (Aᵀ * A) := rfl

@[simp, grind =] lemma nnlsMatA_apply {m n : Type*} [Fintype m] [DecidableEq n]
    (A : Matrix m n ℝ) (t : ℝ) (i j : n) :
    nnlsMatA A t i j = (1 : Matrix n n ℝ) i j - t * (Aᵀ * A) i j := rfl

/-- Parameter input matrix `B_t = t Aᵀ` for NNLS projected gradient descent. -/
def nnlsMatB {m n : Type*} (A : Matrix m n ℝ) (t : ℝ) : Matrix n m ℝ := t • Aᵀ

/-- Unfolding formula for `nnlsMatB`. -/
lemma nnlsMatB_def {m n : Type*} (A : Matrix m n ℝ) (t : ℝ) : nnlsMatB A t = t • Aᵀ := rfl

@[simp, grind =] lemma nnlsMatB_apply {m n : Type*} (A : Matrix m n ℝ) (t : ℝ) (i : n) (j : m) :
    nnlsMatB A t i j = t * Aᵀ i j := rfl

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- One-step projected gradient descent operator `(A_t z + B_t b)_+` for NNLS. -/
def nnlsPgdStep (A : Matrix m n ℝ) (t : ℝ) (b : m → ℝ) (z : n → ℝ) : n → ℝ :=
  Optimization.vecMax (nnlsMatA A t *ᵥ z + nnlsMatB A t *ᵥ b) 0

/-- Unfolding formula for `nnlsPgdStep`. -/
lemma nnlsPgdStep_def (A : Matrix m n ℝ) (t : ℝ) (b : m → ℝ) (z : n → ℝ) :
    nnlsPgdStep A t b z = Optimization.vecMax (nnlsMatA A t *ᵥ z + nnlsMatB A t *ᵥ b) 0 := rfl

@[simp, grind =] lemma nnlsPgdStep_apply (A : Matrix m n ℝ) (t : ℝ) (b : m → ℝ) (z : n → ℝ)
    (i : n) : nnlsPgdStep A t b z i = max ((nnlsMatA A t *ᵥ z + nnlsMatB A t *ᵥ b) i) 0 := rfl

/-- Gradient formula `nnlsMatA A t *ᵥ z + nnlsMatB A t *ᵥ b = z - t • ((Aᵀ * A) *ᵥ z - Aᵀ *ᵥ b)`.
-/
theorem nnlsMatA_mulVec_add_nnlsMatB_mulVec (A : Matrix m n ℝ) (t : ℝ) (b : m → ℝ) (z : n → ℝ) :
    nnlsMatA A t *ᵥ z + nnlsMatB A t *ᵥ b = z - t • ((Aᵀ * A) *ᵥ z - Aᵀ *ᵥ b) := by
  rw [nnlsMatA_def, nnlsMatB_def, sub_mulVec, one_mulVec, smul_mulVec, smul_mulVec, smul_sub]
  abel

/-- Primitive-step decomposition of `nnlsPgdStep` via `IsAffineStep` and `Optimization.vecMax`. -/
theorem isAffineStep_nnls_and_vecMax_iff (A : Matrix m n ℝ) (t : ℝ) (b : m → ℝ)
    (z y z' : n → ℝ) :
    (IsAffineStep 1 (nnlsMatA A t) (nnlsMatB A t) b z y ∧ z' = Optimization.vecMax y 0) ↔
      y = nnlsMatA A t *ᵥ z + nnlsMatB A t *ᵥ b ∧ z' = nnlsPgdStep A t b z := by
  rw [isAffineStep_iff, one_mulVec, nnlsPgdStep_def]
  exact ⟨fun ⟨hy, hz⟩ ↦ ⟨hy, hy ▸ hz⟩, fun ⟨hy, hz⟩ ↦ ⟨hy, hy ▸ hz⟩⟩

/-- Representation of `nnlsPgdStep A t` as an `operatorChain` of one affine step and one
`vecMax · 0` step. -/
theorem nnlsPgdStep_eq_operatorChain (A : Matrix m n ℝ) (t : ℝ) (b : m → ℝ) (z : n → ℝ) :
    nnlsPgdStep A t b z = operatorChain
      [fun _ w ↦ Optimization.vecMax w 0,
        fun b' w ↦ affineStepOp 1 (nnlsMatA A t) (nnlsMatB A t) b' w] b z := by
  simp [nnlsPgdStep_def]

/-- **Exact fixed-point ↔ NNLS optimality theorem**: for every positive step size `0 < t`, `z` is
a fixed point of `nnlsPgdStep A t b` if and only if `IsNnlsOptimal A b z`. -/
theorem isFixedPt_nnlsPgdStep_iff_isNnlsOptimal (A : Matrix m n ℝ) {t : ℝ} (ht : 0 < t)
    (b : m → ℝ) (z : n → ℝ) :
    Function.IsFixedPt (nnlsPgdStep A t b) z ↔ IsNnlsOptimal A b z := by
  let y := nnlsMatA A t *ᵥ z + nnlsMatB A t *ᵥ b
  have hy_sub : z - y = t • ((Aᵀ * A) *ᵥ z - Aᵀ *ᵥ b) := by
    dsimp [y]; rw [nnlsMatA_mulVec_add_nnlsMatB_mulVec, sub_sub_cancel]
  rw [Function.IsFixedPt, eq_comm, nnlsPgdStep_def,
    eq_vecMax_zero_iff_nonneg_and_dotProduct_eq_zero, isNnlsOptimal_iff_kkt]
  refine ⟨fun ⟨hle, hdot⟩ ↦ ?_, fun ⟨hz_nn, hgrad_nn, hdot⟩ ↦ ?_⟩
  · have hgrad_nn : ∀ j, 0 ≤ ((Aᵀ * A) *ᵥ z - Aᵀ *ᵥ b) j := fun j ↦ by
      have hj : 0 ≤ (z - y) j := sub_nonneg.mpr (hle j).2
      rw [hy_sub, Pi.smul_apply, smul_eq_mul] at hj
      exact nonneg_of_mul_nonneg_right hj ht
    refine ⟨fun j ↦ (hle j).1, hgrad_nn, ?_⟩
    rw [hy_sub, dotProduct_smul, smul_eq_mul, mul_eq_zero] at hdot
    exact hdot.resolve_left ht.ne'
  · refine ⟨fun j ↦ ⟨hz_nn j, ?_⟩, ?_⟩
    · change y j ≤ z j
      rw [← sub_nonneg]; change 0 ≤ (z - y) j
      rw [hy_sub, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg ht.le (hgrad_nn j)
    · change z ⬝ᵥ (z - y) = 0
      rw [hy_sub, dotProduct_smul, smul_eq_mul, hdot, mul_zero]

end StepMatrices

section ContractionAndOptimalStep

private lemma vecMax_zero_nonexpansive {n : Type*} [Fintype n] (x y : n → ℝ) :
    ‖WithLp.toLp 2 (Optimization.vecMax x 0 - Optimization.vecMax y 0)‖ ≤
      ‖WithLp.toLp 2 (x - y)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_toLp_two_sq_eq_dotProduct, norm_toLp_two_sq_eq_dotProduct]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Pi.sub_apply, Optimization.vecMax_apply, Pi.zero_apply]
  have h1 : |max (x i) 0 - max (y i) 0| ≤ |x i - y i| := by
    simpa [sub_self, abs_zero] using abs_max_sub_max_le_max (x i) (0 : ℝ) (y i) (0 : ℝ)
  simpa [sq] using sq_le_sq.mpr h1

private lemma rayleigh_matA_sq_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {μ L t : ℝ} (ht : 0 ≤ t)
    (hray : ∀ u : n → ℝ,
      μ * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((Aᵀ * A) *ᵥ u) ∧ u ⬝ᵥ ((Aᵀ * A) *ᵥ u) ≤ L * (u ⬝ᵥ u))
    (v : n → ℝ) :
    (nnlsMatA A t *ᵥ v) ⬝ᵥ (nnlsMatA A t *ᵥ v) ≤
      Optimization.gradStepContraction μ L t ^ 2 * (v ⬝ᵥ v) := by
  let P : Matrix n n ℝ := Aᵀ * A
  have hP_symm : P.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hP_herm : P.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hP_symm
  let U := hP_herm.eigenvectorUnitary
  let eig := hP_herm.eigenvalues
  have hU_val_mul : (U : Matrix n n ℝ) * star (U : Matrix n n ℝ) = 1 :=
    Unitary.coe_mul_star_self U
  have hstarU_val_mul : star (U : Matrix n n ℝ) * (U : Matrix n n ℝ) = 1 :=
    Unitary.coe_star_mul_self U
  have hUtU : (U : Matrix n n ℝ)ᵀ * (U : Matrix n n ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hstarU_val_mul
  have hspec := hP_herm.spectral_theorem
  have hP_eq : P = (U : Matrix n n ℝ) * Matrix.diagonal eig * star (U : Matrix n n ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply] using hspec
  have heig_bounds : ∀ i : n, μ ≤ eig i ∧ eig i ≤ L := fun i ↦ by
    let ei := hP_herm.eigenvectorBasis i
    have hei_norm : ei.ofLp ⬝ᵥ ei.ofLp = 1 := by
      rw [← norm_toLp_two_sq_eq_dotProduct]
      have h1 : ‖(ei : EuclideanSpace ℝ n)‖ = 1 :=
        hP_herm.eigenvectorBasis.orthonormal.1 i
      simp [h1]
    have hPei : P *ᵥ ei.ofLp = eig i • ei.ofLp := by
      have h1 := hP_herm.mulVec_eigenvectorBasis i
      simpa using h1
    have hdot : ei.ofLp ⬝ᵥ (P *ᵥ ei.ofLp) = eig i := by
      rw [hPei, dotProduct_smul, hei_norm, smul_eq_mul, mul_one]
    have hri := hray ei.ofLp
    rw [hei_norm, mul_one, mul_one, hdot] at hri
    exact hri
  have hmatA_eq : nnlsMatA A t =
      (U : Matrix n n ℝ) * Matrix.diagonal (fun i ↦ 1 - t * eig i) * star (U : Matrix n n ℝ) := by
    rw [nnlsMatA_def]
    calc (1 : Matrix n n ℝ) - t • P
        = (U : Matrix n n ℝ) * (1 : Matrix n n ℝ) * star (U : Matrix n n ℝ) -
            t • ((U : Matrix n n ℝ) * Matrix.diagonal eig * star (U : Matrix n n ℝ)) := by
          rw [Matrix.mul_one, hU_val_mul, hP_eq]
      _ = (U : Matrix n n ℝ) * (1 - t • Matrix.diagonal eig) * star (U : Matrix n n ℝ) := by
          simp [Matrix.mul_sub, Matrix.sub_mul]
      _ = (U : Matrix n n ℝ) * Matrix.diagonal (fun i ↦ 1 - t * eig i) *
            star (U : Matrix n n ℝ) := by
          congr 2; ext i j
          by_cases hij : i = j <;> simp [hij, smul_eq_mul]
  let dvec : n → ℝ := fun i ↦ (1 - t * eig i) * (star (U : Matrix n n ℝ) *ᵥ v) i
  have hmulA : nnlsMatA A t *ᵥ v = (U : Matrix n n ℝ) *ᵥ dvec := by
    rw [hmatA_eq, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 1; ext i; simp [dvec, Matrix.mulVec_diagonal]
  have hdotA : (nnlsMatA A t *ᵥ v) ⬝ᵥ (nnlsMatA A t *ᵥ v) = dvec ⬝ᵥ dvec := by
    rw [hmulA, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hUtU, one_mulVec]
  rw [hdotA]
  have hw_eq : (star (U : Matrix n n ℝ) *ᵥ v) ⬝ᵥ (star (U : Matrix n n ℝ) *ᵥ v) = v ⬝ᵥ v := by
    have hstar_tr : (star (U : Matrix n n ℝ))ᵀ = (U : Matrix n n ℝ) := by
      rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
    rw [dotProduct_mulVec, ← mulVec_transpose, hstar_tr, mulVec_mulVec, hU_val_mul, one_mulVec]
  rw [← hw_eq]
  simp only [dotProduct, dvec, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hci : |1 - t * eig i| ≤ Optimization.gradStepContraction μ L t := by
    rw [Optimization.gradStepContraction_def]
    have hb := heig_bounds i
    have htm : 1 - t * L ≤ 1 - t * eig i := by nlinarith
    have htm2 : 1 - t * eig i ≤ 1 - t * μ := by nlinarith
    exact abs_le.mpr ⟨by linarith [neg_le_abs (1 - t * L), le_max_right |1 - t * μ| |1 - t * L|],
      by linarith [le_abs_self (1 - t * μ), le_max_left |1 - t * μ| |1 - t * L|]⟩
  have hsq : (1 - t * eig i) ^ 2 ≤ Optimization.gradStepContraction μ L t ^ 2 := by
    rw [← sq_abs (1 - t * eig i)]
    exact pow_le_pow_left₀ (abs_nonneg _) hci 2
  nlinarith [mul_self_nonneg ((star U.val *ᵥ v) i)]

/-- **One-step PGD contraction bound**: for `0 ≤ t` and Rayleigh eigenvalue bounds `μ ≤ λ_i ≤ L` on
`Aᵀ A`, `nnlsPgdStep A t b` is Lipschitz with constant `Optimization.gradStepContraction μ L t`. -/
theorem norm_nnlsPgdStep_sub_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {μ L t : ℝ} (ht : 0 ≤ t)
    (hray : ∀ u : n → ℝ,
      μ * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((Aᵀ * A) *ᵥ u) ∧ u ⬝ᵥ ((Aᵀ * A) *ᵥ u) ≤ L * (u ⬝ᵥ u))
    (b : m → ℝ) (z₁ z₂ : n → ℝ) :
    ‖WithLp.toLp 2 (nnlsPgdStep A t b z₁ - nnlsPgdStep A t b z₂)‖ ≤
      Optimization.gradStepContraction μ L t * ‖WithLp.toLp 2 (z₁ - z₂)‖ := by
  have h1 := vecMax_zero_nonexpansive (nnlsMatA A t *ᵥ z₁ + nnlsMatB A t *ᵥ b)
    (nnlsMatA A t *ᵥ z₂ + nnlsMatB A t *ᵥ b)
  have hdiff : (nnlsMatA A t *ᵥ z₁ + nnlsMatB A t *ᵥ b) -
      (nnlsMatA A t *ᵥ z₂ + nnlsMatB A t *ᵥ b) = nnlsMatA A t *ᵥ (z₁ - z₂) := by
    rw [mulVec_sub]; abel
  rw [nnlsPgdStep_def, nnlsPgdStep_def]
  refine h1.trans ?_
  rw [hdiff]
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Optimization.gradStepContraction_nonneg μ L t) (norm_nonneg _))).mp ?_
  rw [mul_pow, norm_toLp_two_sq_eq_dotProduct, norm_toLp_two_sq_eq_dotProduct]
  exact rayleigh_matA_sq_le ht hray (z₁ - z₂)

/-- **Finite-step PGD iterate distance contraction** toward an NNLS minimizer `zStar` (`0 < t`). -/
theorem norm_nnlsPgdStep_iterate_sub_opt_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {μ L t : ℝ} (ht : 0 < t)
    (hray : ∀ u : n → ℝ,
      μ * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((Aᵀ * A) *ᵥ u) ∧ u ⬝ᵥ ((Aᵀ * A) *ᵥ u) ≤ L * (u ⬝ᵥ u))
    {b : m → ℝ} {zStar : n → ℝ} (hz : IsNnlsOptimal A b zStar) (z₀ : n → ℝ) (K : ℕ) :
    ‖WithLp.toLp 2 ((nnlsPgdStep A t b)^[K] z₀ - zStar)‖ ≤
      Optimization.gradStepContraction μ L t ^ K * ‖WithLp.toLp 2 (z₀ - zStar)‖ := by
  have hfix : nnlsPgdStep A t b zStar = zStar :=
    (isFixedPt_nnlsPgdStep_iff_isNnlsOptimal A ht b zStar).mpr hz
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc ‖WithLp.toLp 2 (nnlsPgdStep A t b ((nnlsPgdStep A t b)^[k] z₀) - zStar)‖
        = ‖WithLp.toLp 2 (nnlsPgdStep A t b ((nnlsPgdStep A t b)^[k] z₀) -
            nnlsPgdStep A t b zStar)‖ := by conv_lhs => rw [← hfix]
      _ ≤ Optimization.gradStepContraction μ L t *
            ‖WithLp.toLp 2 ((nnlsPgdStep A t b)^[k] z₀ - zStar)‖ :=
          norm_nnlsPgdStep_sub_le ht.le hray b _ _
      _ ≤ Optimization.gradStepContraction μ L t *
            (Optimization.gradStepContraction μ L t ^ k * ‖WithLp.toLp 2 (z₀ - zStar)‖) :=
          mul_le_mul_of_nonneg_left ih (Optimization.gradStepContraction_nonneg μ L t)
      _ = Optimization.gradStepContraction μ L t ^ (k + 1) * ‖WithLp.toLp 2 (z₀ - zStar)‖ := by
          rw [pow_succ', mul_assoc]

/-- **Finite-step PGD residual bound**: for `0 < t` and Rayleigh bounds `μ ≤ λ_i ≤ L` on `Aᵀ A`, at
any NNLS minimizer `zStar`,
`‖z^K - z^{K-1}‖_2 ≤ gradStepResidualFactor μ L t K * ‖z₀ - zStar‖_2`. -/
theorem norm_nnlsPgdStep_iterate_sub_pred_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {μ L t : ℝ} (ht : 0 < t)
    (hray : ∀ u : n → ℝ,
      μ * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((Aᵀ * A) *ᵥ u) ∧ u ⬝ᵥ ((Aᵀ * A) *ᵥ u) ≤ L * (u ⬝ᵥ u))
    {b : m → ℝ} {zStar : n → ℝ} (hz : IsNnlsOptimal A b zStar) (z₀ : n → ℝ) (K : ℕ) :
    ‖WithLp.toLp 2 ((nnlsPgdStep A t b)^[K] z₀ - (nnlsPgdStep A t b)^[K - 1] z₀)‖ ≤
      Optimization.gradStepResidualFactor μ L t K * ‖WithLp.toLp 2 (z₀ - zStar)‖ := by
  cases K with
  | zero =>
    simp only [Nat.zero_sub, sub_self]
    have h0 : WithLp.toLp 2 (0 : n → ℝ) = 0 := rfl
    rw [h0, norm_zero]
    exact mul_nonneg (Optimization.gradStepResidualFactor_nonneg μ L t 0) (norm_nonneg _)
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hfix : nnlsPgdStep A t b zStar = zStar :=
      (isFixedPt_nnlsPgdStep_iff_isNnlsOptimal A ht b zStar).mpr hz
    let xk := (nnlsPgdStep A t b)^[k] z₀
    have hsplit : WithLp.toLp 2 (nnlsPgdStep A t b xk - xk) =
        WithLp.toLp 2 (nnlsPgdStep A t b xk - zStar) - WithLp.toLp 2 (xk - zStar) := by
      ext i; simp
    have hstep : ‖WithLp.toLp 2 (nnlsPgdStep A t b xk - zStar)‖ ≤
        Optimization.gradStepContraction μ L t * ‖WithLp.toLp 2 (xk - zStar)‖ := by
      calc ‖WithLp.toLp 2 (nnlsPgdStep A t b xk - zStar)‖
          = ‖WithLp.toLp 2 (nnlsPgdStep A t b xk - nnlsPgdStep A t b zStar)‖ := by
              conv_lhs => rw [← hfix]
        _ ≤ Optimization.gradStepContraction μ L t * ‖WithLp.toLp 2 (xk - zStar)‖ :=
            norm_nnlsPgdStep_sub_le ht.le hray b xk zStar
    have hdist := norm_nnlsPgdStep_iterate_sub_opt_le ht hray hz z₀ k
    have h1c : 0 ≤ 1 + Optimization.gradStepContraction μ L t := by
      linarith [Optimization.gradStepContraction_nonneg μ L t]
    rw [Function.iterate_succ_apply']
    calc ‖WithLp.toLp 2 (nnlsPgdStep A t b xk - xk)‖
        = ‖WithLp.toLp 2 (nnlsPgdStep A t b xk - zStar) - WithLp.toLp 2 (xk - zStar)‖ := by
            rw [hsplit]
      _ ≤ ‖WithLp.toLp 2 (nnlsPgdStep A t b xk - zStar)‖ + ‖WithLp.toLp 2 (xk - zStar)‖ :=
            norm_sub_le _ _
      _ ≤ (1 + Optimization.gradStepContraction μ L t) * ‖WithLp.toLp 2 (xk - zStar)‖ := by
            linarith
      _ ≤ (1 + Optimization.gradStepContraction μ L t) *
            (Optimization.gradStepContraction μ L t ^ k * ‖WithLp.toLp 2 (z₀ - zStar)‖) :=
            mul_le_mul_of_nonneg_left hdist h1c
      _ = Optimization.gradStepResidualFactor μ L t (k + 1) * ‖WithLp.toLp 2 (z₀ - zStar)‖ := by
            rw [Optimization.gradStepResidualFactor_succ]; ring

/-- **Global optimality of `t⋆ = 2 / (μ + L)` for strongly convex NNLS** (`0 < μ ≤ L`):
minimizes both the contraction factor and the finite-step residual factor over all `t : ℝ`. -/
theorem nnls_optimal_step_two_div_add {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hray : ∀ u : n → ℝ,
      μ * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((Aᵀ * A) *ᵥ u) ∧ u ⬝ᵥ ((Aᵀ * A) *ᵥ u) ≤ L * (u ⬝ᵥ u))
    {b : m → ℝ} {zStar : n → ℝ} (hz : IsNnlsOptimal A b zStar) (z₀ : n → ℝ) (t : ℝ) (K : ℕ) :
    let tStar := 2 / (μ + L)
    0 < tStar ∧
      Optimization.gradStepContraction μ L tStar = (L - μ) / (L + μ) ∧
      Optimization.gradStepContraction μ L tStar ≤ Optimization.gradStepContraction μ L t ∧
      Optimization.gradStepResidualFactor μ L tStar K ≤
        Optimization.gradStepResidualFactor μ L t K ∧
      ‖WithLp.toLp 2 ((nnlsPgdStep A tStar b)^[K] z₀ -
        (nnlsPgdStep A tStar b)^[K - 1] z₀)‖ ≤
          ((L - μ) / (L + μ)) ^ (K - 1) * (2 * L / (L + μ)) *
            ‖WithLp.toLp 2 (z₀ - zStar)‖ := by
  intro tStar
  have hL : 0 < L := hμ.trans_le hμL
  have htStar : 0 < tStar := div_pos two_pos (add_pos hμ hL)
  have hcon := Optimization.gradStepContraction_two_div_add hμ.le hL hμL
  have hres := Optimization.gradStepResidualFactor_two_div_add hμ.le hL hμL K
  have hopt_res := Optimization.gradStepResidualFactor_two_div_add_le hμ.le hL hμL t K
  have hopt_con :
      Optimization.gradStepContraction μ L tStar ≤ Optimization.gradStepContraction μ L t := by
    rw [hcon]; exact Optimization.div_sub_add_le_gradStepContraction hμ.le hL t
  have hbound := norm_nnlsPgdStep_iterate_sub_pred_le htStar hray hz z₀ K
  rw [hres] at hbound
  exact ⟨htStar, hcon, hopt_con, hopt_res, hbound⟩

/-- **Boundary `t = 2 / L` PEP non-convergence vs NNLS convergence witness on `Fin 2`**:
at `L = 2 > 0` and boundary step `t = 2 / L = 1`:
1. The worst-case PEP contraction factor is `gradStepContraction 0 2 1 = 1` and gradient descent
   on the unconstrained `2`-smooth quadratic `(1/2) * (2 * x₀^2)` oscillates with constant
   non-decaying residual `‖z^K - z^{K-1}‖_2 = 2` for every `K ≥ 1`.
2. In contrast, for the `Fin 2` NNLS problem with `A = Matrix.diagonal ![√2, 1]`, `b = ![-√2, 1]`,
   and initial iterate `z₀ = ![1, 0]`, projected gradient descent converges in `2` steps:
   `z¹ = ![0, 1]`, `z^K = ![0, 1]` for all `K ≥ 1` (`z² = z¹`, residual `0` for all `K ≥ 2`),
   and `IsNnlsOptimal A b ![0, 1]` holds! -/
theorem nnls_boundary_two_div_L_pep_vs_pgd_fin2 :
    let L : ℝ := 2
    let t : ℝ := 2 / L
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![Real.sqrt 2, 1]
    let b : Fin 2 → ℝ := ![-Real.sqrt 2, 1]
    let z₀ : Fin 2 → ℝ := ![1, 0]
    Optimization.gradStepContraction 0 L t = 1 ∧
      (∀ K : ℕ, 1 ≤ K →
        ‖Optimization.gradStepIter (fun z : EuclideanSpace ℝ (Fin 2) ↦
            Matrix.diagonal (![L, 0] : Fin 2 → ℝ) |>.toEuclideanLin z)
          t (WithLp.toLp 2 z₀) K -
          Optimization.gradStepIter (fun z : EuclideanSpace ℝ (Fin 2) ↦
            Matrix.diagonal (![L, 0] : Fin 2 → ℝ) |>.toEuclideanLin z)
          t (WithLp.toLp 2 z₀) (K - 1)‖ = 2) ∧
      (∀ K : ℕ, 1 ≤ K → (nnlsPgdStep A t b)^[K] z₀ = ![0, 1]) ∧
      (∀ K : ℕ, 2 ≤ K → vpResidualSq (nnlsPgdStep A t) K (z₀, b) = 0) ∧
      IsNnlsOptimal A b ![0, 1] := by
  intro L t A b z₀
  have ht1 : t = 1 := by norm_num [L, t]
  have hcon : Optimization.gradStepContraction 0 L t = 1 := by
    rw [Optimization.gradStepContraction_def, ht1]; norm_num [L]
  have hAtA : Aᵀ * A = Matrix.diagonal ![2, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hAtb : Aᵀ *ᵥ b = ![-2, 1] := by
    ext i; fin_cases i <;> simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hz1 : nnlsPgdStep A t b z₀ = ![0, 1] := by
    ext i; fin_cases i <;>
    · simp only [nnlsPgdStep_apply, nnlsMatA_def, nnlsMatB_def, ht1, one_smul, sub_mulVec,
        one_mulVec, hAtA, hAtb, Matrix.mulVec_diagonal, Pi.add_apply, Pi.sub_apply, z₀]
      norm_num
  have hfix : nnlsPgdStep A t b ![0, 1] = ![0, 1] := by
    ext i; fin_cases i <;>
    · simp only [nnlsPgdStep_apply, nnlsMatA_def, nnlsMatB_def, ht1, one_smul, sub_mulVec,
        one_mulVec, hAtA, hAtb, Matrix.mulVec_diagonal, Pi.add_apply, Pi.sub_apply]
      norm_num
  have hiter_nnls : ∀ K : ℕ, 1 ≤ K → (nnlsPgdStep A t b)^[K] z₀ = ![0, 1] := by
    intro K hK; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK
    induction k with
    | zero => simpa using hz1
    | succ k ih =>
      rw [Nat.add_assoc, Function.iterate_succ_apply', ih (by omega), hfix]
  have hunc : ∀ K : ℕ,
      Optimization.gradStepIter (fun z : EuclideanSpace ℝ (Fin 2) ↦
          (Matrix.diagonal (![L, 0] : Fin 2 → ℝ)).toEuclideanLin z) t (WithLp.toLp 2 z₀) K =
        WithLp.toLp 2 ![(-1 : ℝ) ^ K, 0] := by
    intro K; induction K with
    | zero => ext i; fin_cases i <;> simp [z₀]
    | succ k ih =>
      rw [Optimization.gradStepIter_succ, ih]
      ext i; fin_cases i
      · change (-1 : ℝ) ^ k - t * (Matrix.diagonal ![L, 0] *ᵥ ![(-1 : ℝ) ^ k, 0]) 0 =
          (-1 : ℝ) ^ (k + 1)
        simp [ht1, L, Matrix.mulVec_diagonal]; ring
      · change 0 - t * (Matrix.diagonal ![L, 0] *ᵥ ![(-1 : ℝ) ^ k, 0]) 1 = 0
        simp [ht1, L, Matrix.mulVec_diagonal]
  refine ⟨hcon, fun K hK ↦ ?_, hiter_nnls, fun K hK ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK
    simp only [Nat.add_sub_cancel, hunc]
    have hsq : ‖WithLp.toLp 2 ![(-1 : ℝ) ^ (k + 1), 0] -
        WithLp.toLp 2 ![(-1 : ℝ) ^ k, 0]‖ ^ 2 = 2 ^ 2 := by
      have heq : WithLp.toLp 2 ![(-1 : ℝ) ^ (k + 1), 0] - WithLp.toLp 2 ![(-1 : ℝ) ^ k, 0] =
          WithLp.toLp 2 ![(-1 : ℝ) ^ (k + 1) - (-1 : ℝ) ^ k, 0] := by
        ext i; fin_cases i <;> simp
      rw [heq, norm_toLp_two_sq_eq_dotProduct]
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, add_zero, pow_succ']
      have h1 : (-1 * (-1 : ℝ) ^ k - (-1 : ℝ) ^ k) * (-1 * (-1 : ℝ) ^ k - (-1 : ℝ) ^ k) =
          4 * ((-1 : ℝ) ^ k) ^ 2 := by ring
      rw [h1, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  · rw [vpResidualSq_mk, hiter_nnls K (by omega), hiter_nnls (K - 1) (by omega), sub_self]
    have h0 : WithLp.toLp 2 (0 : Fin 2 → ℝ) = 0 := rfl
    rw [h0, norm_zero]; norm_num
  · exact (isFixedPt_nnlsPgdStep_iff_isNnlsOptimal A (by norm_num [ht1]) b ![0, 1]).mp hfix

end ContractionAndOptimalStep

end ProjectedGradientDescent

/-! ### 4. Variable Step-Size & Altschuler–Parrilo Silver Schedule -/

section SilverSchedule

section Rollout
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Variable step-size PGD rollout `z^{k+1} = nnlsPgdStep A (sched k) b z^k` for NNLS. -/
def nnlsScheduleRollout (A : Matrix m n ℝ) (sched : ℕ → ℝ) (b : m → ℝ) (z₀ : n → ℝ) :
    ℕ → n → ℝ
  | 0 => z₀
  | k + 1 => nnlsPgdStep A (sched k) b (nnlsScheduleRollout A sched b z₀ k)

@[simp, grind =] lemma nnlsScheduleRollout_zero (A : Matrix m n ℝ) (sched : ℕ → ℝ) (b : m → ℝ)
    (z₀ : n → ℝ) : nnlsScheduleRollout A sched b z₀ 0 = z₀ := rfl

@[simp, grind =] lemma nnlsScheduleRollout_succ (A : Matrix m n ℝ) (sched : ℕ → ℝ) (b : m → ℝ)
    (z₀ : n → ℝ) (k : ℕ) :
    nnlsScheduleRollout A sched b z₀ (k + 1) =
      nnlsPgdStep A (sched k) b (nnlsScheduleRollout A sched b z₀ k) := rfl

/-- Constant step-size `nnlsScheduleRollout A (fun _ ↦ t)` coincides with `(nnlsPgdStep A t b)^[k]`.
-/
theorem nnlsScheduleRollout_const_eq_iterate (A : Matrix m n ℝ) (t : ℝ) (b : m → ℝ) (z₀ : n → ℝ)
    (k : ℕ) :
    nnlsScheduleRollout A (fun _ ↦ t) b z₀ k = (nnlsPgdStep A t b)^[k] z₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [nnlsScheduleRollout_succ, ih, Function.iterate_succ_apply']

end Rollout

/-- The silver ratio `ρ = 1 + √2`. -/
noncomputable def silverRatio : ℝ := 1 + Real.sqrt 2

/-- Unfolding formula for `silverRatio`. -/
lemma silverRatio_def : silverRatio = 1 + Real.sqrt 2 := rfl

/-- Defining quadratic identity `silverRatio ^ 2 = 2 * silverRatio + 1`. -/
theorem silverRatio_sq : silverRatio ^ 2 = 2 * silverRatio + 1 := by
  rw [silverRatio_def]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linarith [show (1 + Real.sqrt 2) ^ 2 = 1 + 2 * Real.sqrt 2 + Real.sqrt 2 ^ 2 by ring]

/-- Positivity and lower bound `2 < silverRatio` (from `1 < √2`). -/
theorem two_lt_silverRatio : 2 < silverRatio := by
  rw [silverRatio_def]
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Recursive Altschuler–Parrilo nonstrongly-convex silver step-size schedule of length
`2 ^ p - 1`, scaled by `L⁻¹`:
- `silverSchedule L 0 = []`
- `silverSchedule L 1 = [√2 / L]`
- `silverSchedule L (p + 2) = silverSchedule L (p + 1) ++ [(1 + silverRatio ^ p) / L] ++
    silverSchedule L (p + 1)`
In particular, `p = 2` gives `[√2 / L, 2 / L, √2 / L]` and `p = 3` gives `K = 7` steps with
midpoint `(2 + √2) / L`. -/
noncomputable def silverSchedule (L : ℝ) : ℕ → List ℝ
  | 0 => []
  | 1 => [Real.sqrt 2 / L]
  | p + 2 =>
      silverSchedule L (p + 1) ++ [(1 + silverRatio ^ p) / L] ++ silverSchedule L (p + 1)

@[simp, grind =] lemma silverSchedule_zero (L : ℝ) : silverSchedule L 0 = [] := rfl
@[simp, grind =] lemma silverSchedule_one (L : ℝ) : silverSchedule L 1 = [Real.sqrt 2 / L] := rfl
@[simp, grind =] lemma silverSchedule_succ_succ (L : ℝ) (p : ℕ) :
    silverSchedule L (p + 2) =
      silverSchedule L (p + 1) ++ [(1 + silverRatio ^ p) / L] ++ silverSchedule L (p + 1) :=
  rfl

/-- Length of `silverSchedule L p` is `2 ^ p - 1` (in particular, `p = 3` gives `K = 7` steps). -/
theorem silverSchedule_length (L : ℝ) (p : ℕ) : (silverSchedule L p).length = 2 ^ p - 1 := by
  induction p with
  | zero => simp
  | succ p ih =>
    cases p with
    | zero => simp
    | succ p =>
      rw [silverSchedule_succ_succ, List.length_append, List.length_append, ih,
        List.length_singleton]
      have hpow : 1 ≤ 2 ^ (p + 1) := Nat.one_le_two_pow
      omega

/-- Every entry in `silverSchedule L p` is strictly positive whenever `0 < L`. -/
theorem silverSchedule_pos {L : ℝ} (hL : 0 < L) (p : ℕ) :
    ∀ t ∈ silverSchedule L p, 0 < t := by
  induction p with
  | zero => intro t ht; cases ht
  | succ p ih =>
    cases p with
    | zero =>
      intro t ht; rw [silverSchedule_one, List.mem_singleton] at ht; subst ht
      exact div_pos (Real.sqrt_pos.mpr two_pos) hL
    | succ p =>
      intro t ht
      rw [silverSchedule_succ_succ, List.mem_append, List.mem_append, List.mem_singleton] at ht
      rcases ht with (ht | rfl) | ht
      · exact ih t ht
      · have hsr : 0 < silverRatio := (by norm_num : (0 : ℝ) < 2).trans two_lt_silverRatio
        exact div_pos (add_pos one_pos (pow_pos hsr _)) hL
      · exact ih t ht

/-- **Silver schedule vs constant `1 / L` step-size witness on `Fin 2`**: for
`A = Matrix.of ![![1, 0], ![0, 1/2], ![0, 1/2]]` (`Aᵀ A = diag(1, 1/2)`, so `L = 1`),
`b = ![-1, 1, 1]`, and `z₀ = 0`:
1. Under the `p = 2` (`K = 3`) silver schedule `[√2, 2, √2]`, `nnlsScheduleRollout` clips
   coordinate `0` at `0` and hits the exact NNLS optimum `![0, 2]` at `K = 2`, giving zero
   residual `= 0` at `K = 3`.
2. Under the constant step size `t = 1 / L = 1`, `nnlsScheduleRollout` reaches `![0, 3/2]` at
   `K = 2` and `![0, 7/4]` at `K = 3`, with strictly positive residual `1 / 16 > 0`. -/
theorem nnls_silver_vs_constant_step_fin2 :
    let L : ℝ := 1
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 1 / 2], ![0, 1 / 2]]
    let b : Fin 3 → ℝ := ![-1, 1, 1]
    let z₀ : Fin 2 → ℝ := 0
    let silverSched : ℕ → ℝ := fun k ↦ (silverSchedule L 2).getD k 0
    let constSched : ℕ → ℝ := fun _ ↦ 1 / L
    nnlsScheduleRollout A silverSched b z₀ 3 = ![0, 2] ∧
      ‖WithLp.toLp 2 (nnlsScheduleRollout A silverSched b z₀ 3 -
          nnlsScheduleRollout A silverSched b z₀ 2)‖ ^ 2 = 0 ∧
      ‖WithLp.toLp 2 (nnlsScheduleRollout A constSched b z₀ 3 -
          nnlsScheduleRollout A constSched b z₀ 2)‖ ^ 2 = 1 / 16 ∧
      ‖WithLp.toLp 2 (nnlsScheduleRollout A silverSched b z₀ 3 -
          nnlsScheduleRollout A silverSched b z₀ 2)‖ ^ 2 <
        ‖WithLp.toLp 2 (nnlsScheduleRollout A constSched b z₀ 3 -
          nnlsScheduleRollout A constSched b z₀ 2)‖ ^ 2 := by
  intro L A b z₀ silverSched constSched
  have hAtA : Aᵀ * A = Matrix.diagonal ![1, 1 / 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three];
      norm_num
  have hAtb : Aᵀ *ᵥ b = ![-1, 1] := by
    ext i; fin_cases i <;> simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  have hstep : ∀ (t : ℝ) (z : Fin 2 → ℝ),
      nnlsPgdStep A t b z =
        ![max ((1 - t) * z 0 - t) 0, max ((1 - t / 2) * z 1 + t) 0] := fun t z ↦ by
    ext i; fin_cases i
    · simp only [nnlsPgdStep_apply, nnlsMatA_def, nnlsMatB_def, hAtA, hAtb,
        sub_mulVec, one_mulVec, smul_mulVec, Matrix.mulVec_diagonal, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      dsimp; ring_nf
    · simp only [nnlsPgdStep_apply, nnlsMatA_def, nnlsMatB_def, hAtA, hAtb,
        sub_mulVec, one_mulVec, smul_mulVec, Matrix.mulVec_diagonal, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      dsimp; ring_nf
  have hsilv_0 : silverSched 0 = Real.sqrt 2 := by
    simp [silverSched, silverSchedule_succ_succ, silverSchedule_one, L]
  have hsilv_1 : silverSched 1 = 2 := by
    simp [silverSched, silverSchedule_succ_succ, silverSchedule_one, L]; norm_num
  have hsilv_2 : silverSched 2 = Real.sqrt 2 := by
    simp [silverSched, silverSchedule_succ_succ, silverSchedule_one, L]
  have hsqrt2_pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs1 : nnlsScheduleRollout A silverSched b z₀ 1 = ![0, Real.sqrt 2] := by
    rw [nnlsScheduleRollout_succ, nnlsScheduleRollout_zero, hsilv_0, hstep]
    ext i; fin_cases i
    · simp [z₀, neg_nonpos.mpr hsqrt2_pos]
    · simp [z₀, hsqrt2_pos]
  have hs2 : nnlsScheduleRollout A silverSched b z₀ 2 = ![0, 2] := by
    rw [nnlsScheduleRollout_succ, hs1, hsilv_1, hstep]
    ext i; fin_cases i <;> norm_num
  have hs3 : nnlsScheduleRollout A silverSched b z₀ 3 = ![0, 2] := by
    rw [nnlsScheduleRollout_succ, hs2, hsilv_2, hstep]
    ext i; fin_cases i
    · simp [neg_nonpos.mpr hsqrt2_pos]
    · have h2 : (1 - Real.sqrt 2 / 2) * 2 + Real.sqrt 2 = 2 := by ring
      change max ((1 - Real.sqrt 2 / 2) * 2 + Real.sqrt 2) 0 = 2
      rw [h2]; norm_num
  have hc0 : constSched 0 = 1 := by norm_num [constSched, L]
  have hc1 : constSched 1 = 1 := by norm_num [constSched, L]
  have hc2 : constSched 2 = 1 := by norm_num [constSched, L]
  have hcs1 : nnlsScheduleRollout A constSched b z₀ 1 = ![0, 1] := by
    rw [nnlsScheduleRollout_succ, nnlsScheduleRollout_zero, hc0, hstep]
    ext i; fin_cases i <;> norm_num [z₀]
  have hcs2 : nnlsScheduleRollout A constSched b z₀ 2 = ![0, 3 / 2] := by
    rw [nnlsScheduleRollout_succ, hcs1, hc1, hstep]
    ext i; fin_cases i <;> norm_num
  have hcs3 : nnlsScheduleRollout A constSched b z₀ 3 = ![0, 7 / 4] := by
    rw [nnlsScheduleRollout_succ, hcs2, hc2, hstep]
    ext i; fin_cases i <;> norm_num
  have hs_res :
      ‖WithLp.toLp 2 (nnlsScheduleRollout A silverSched b z₀ 3 -
        nnlsScheduleRollout A silverSched b z₀ 2)‖ ^ 2 = 0 := by
    rw [hs3, hs2, sub_self, norm_toLp_two_sq_eq_dotProduct, zero_dotProduct]
  have hc_res :
      ‖WithLp.toLp 2 (nnlsScheduleRollout A constSched b z₀ 3 -
        nnlsScheduleRollout A constSched b z₀ 2)‖ ^ 2 = 1 / 16 := by
    rw [hcs3, hcs2, norm_toLp_two_sq_eq_dotProduct]
    norm_num [dotProduct, Fin.sum_univ_two]
  exact ⟨hs3, hs_res, hc_res, by linarith⟩

end SilverSchedule

/-! ### 5. Appendix C: Complete `K = 2` Consensus-Variable VPSDP -/

section ConsensusVPSDP

/-- Consensus-variable data for the `K = 2` NNLS verification SDP relaxation, storing iterates
`z₀, y₁, z₁, y₂, z₂ : n → ℝ`, parameter `b : m → ℝ`, and the shared outer-product relaxation
blocks. -/
@[ext]
structure NnlsK2ConsensusVars (m n : Type*) where
  /-- Initial iterate vector `z⁰ : n → ℝ`. -/
  z₀ : n → ℝ
  /-- First pre-projection gradient iterate `y¹ : n → ℝ`. -/
  y₁ : n → ℝ
  /-- First projected iterate `z¹ : n → ℝ`. -/
  z₁ : n → ℝ
  /-- Second pre-projection gradient iterate `y² : n → ℝ`. -/
  y₂ : n → ℝ
  /-- Second projected iterate `z² : n → ℝ`. -/
  z₂ : n → ℝ
  /-- Parameter right-hand side vector `b(θ) : m → ℝ`. -/
  b : m → ℝ
  /-- Consensus matrix block relaxing `z⁰ (z⁰)ᵀ`. -/
  matZ0Z0 : Matrix n n ℝ
  /-- Consensus matrix block relaxing `y¹ (y¹)ᵀ`. -/
  matY1Y1 : Matrix n n ℝ
  /-- Consensus matrix block relaxing `z¹ (y¹)ᵀ`. -/
  matZ1Y1 : Matrix n n ℝ
  /-- Consensus matrix block relaxing `z¹ (z¹)ᵀ`. -/
  matZ1Z1 : Matrix n n ℝ
  /-- Consensus matrix block relaxing `y² (y²)ᵀ`. -/
  matY2Y2 : Matrix n n ℝ
  /-- Consensus matrix block relaxing `z² (y²)ᵀ`. -/
  matZ2Y2 : Matrix n n ℝ
  /-- Consensus matrix block relaxing `z² (z¹)ᵀ`. -/
  matZ2Z1 : Matrix n n ℝ
  /-- Consensus matrix block relaxing `z² (z²)ᵀ`. -/
  matZ2Z2 : Matrix n n ℝ
  /-- Consensus matrix block relaxing `z⁰ b(θ)ᵀ`. -/
  matZ0B : Matrix n m ℝ
  /-- Consensus matrix block relaxing `z¹ b(θ)ᵀ`. -/
  matZ1B : Matrix n m ℝ
  /-- Consensus matrix block relaxing `b(θ) b(θ)ᵀ`. -/
  matBB : Matrix m m ℝ

section ConsensusObj
variable {m n : Type*} [Fintype n] [DecidableEq n]

/-- Linearized `K = 2` consensus-variable objective
`vpObjRelaxed (Matrix.fromBlocks V.matZ2Z2 V.matZ2Z1 V.matZ2Z1ᵀ V.matZ1Z1)`. -/
noncomputable def nnlsK2ConsensusObj (V : NnlsK2ConsensusVars m n) : ℝ :=
  vpObjRelaxed (Matrix.fromBlocks V.matZ2Z2 V.matZ2Z1 V.matZ2Z1ᵀ V.matZ1Z1)

/-- Unfolding formula for `nnlsK2ConsensusObj`. -/
lemma nnlsK2ConsensusObj_def (V : NnlsK2ConsensusVars m n) :
    nnlsK2ConsensusObj V =
      vpObjRelaxed (Matrix.fromBlocks V.matZ2Z2 V.matZ2Z1 V.matZ2Z1ᵀ V.matZ1Z1) := rfl

end ConsensusObj

section ConsensusPredicates
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Complete consensus-variable SDP constraint system for `K = 2` projected gradient descent on
NNLS with initial set `Z = {0}` and `ℓ₂`-ball parameter set `{b | ‖b - c‖_2 ≤ r}`, encoding every
affine, complementarity, `rankOneLift` PSD, cold-start, and trace-ball constraint. -/
def IsNnlsK2ConsensusFeasible (A : Matrix m n ℝ) (t : ℝ) (c : m → ℝ) (r : ℝ)
    (V : NnlsK2ConsensusVars m n) : Prop :=
  let At := nnlsMatA A t
  let Bt := nnlsMatB A t
  let Ct := Matrix.fromCols At Bt
  (Matrix.fromBlocks V.matZ2Z2 V.matZ2Z1 V.matZ2Z1ᵀ V.matZ1Z1).PosSemidef ∧
    V.y₁ = At *ᵥ V.z₀ + Bt *ᵥ V.b ∧
    V.matY1Y1 = Ct * Matrix.fromBlocks V.matZ0Z0 V.matZ0B V.matZ0Bᵀ V.matBB * Ctᵀ ∧
    (Matrix.rankOneLift (Matrix.fromBlocks V.matZ0Z0 V.matZ0B V.matZ0Bᵀ V.matBB)
      (Sum.elim V.z₀ V.b)).PosSemidef ∧
    (∀ i, 0 ≤ V.z₁ i) ∧ (∀ i, V.y₁ i ≤ V.z₁ i) ∧
    (nonnegComplTraceMat n *
      Matrix.fromBlocks V.matZ1Z1 V.matZ1Y1 V.matZ1Y1ᵀ V.matY1Y1).trace = 0 ∧
    (Matrix.rankOneLift (Matrix.fromBlocks V.matZ1Z1 V.matZ1Y1 V.matZ1Y1ᵀ V.matY1Y1)
      (Sum.elim V.z₁ V.y₁)).PosSemidef ∧
    V.y₂ = At *ᵥ V.z₁ + Bt *ᵥ V.b ∧
    V.matY2Y2 = Ct * Matrix.fromBlocks V.matZ1Z1 V.matZ1B V.matZ1Bᵀ V.matBB * Ctᵀ ∧
    (Matrix.rankOneLift (Matrix.fromBlocks V.matZ1Z1 V.matZ1B V.matZ1Bᵀ V.matBB)
      (Sum.elim V.z₁ V.b)).PosSemidef ∧
    (∀ i, 0 ≤ V.z₂ i) ∧ (∀ i, V.y₂ i ≤ V.z₂ i) ∧
    (nonnegComplTraceMat n *
      Matrix.fromBlocks V.matZ2Z2 V.matZ2Y2 V.matZ2Y2ᵀ V.matY2Y2).trace = 0 ∧
    (Matrix.rankOneLift (Matrix.fromBlocks V.matZ2Z2 V.matZ2Y2 V.matZ2Y2ᵀ V.matY2Y2)
      (Sum.elim V.z₂ V.y₂)).PosSemidef ∧
    V.z₀ = 0 ∧ V.matZ0Z0 = 0 ∧
    V.matBB.trace - 2 * (c ⬝ᵥ V.b) + c ⬝ᵥ c ≤ r ^ 2

/-- Unfolding formula for `IsNnlsK2ConsensusFeasible`. -/
lemma isNnlsK2ConsensusFeasible_def (A : Matrix m n ℝ) (t : ℝ) (c : m → ℝ) (r : ℝ)
    (V : NnlsK2ConsensusVars m n) :
    IsNnlsK2ConsensusFeasible A t c r V =
      let At := nnlsMatA A t
      let Bt := nnlsMatB A t
      let Ct := Matrix.fromCols At Bt
      ((Matrix.fromBlocks V.matZ2Z2 V.matZ2Z1 V.matZ2Z1ᵀ V.matZ1Z1).PosSemidef ∧
        V.y₁ = At *ᵥ V.z₀ + Bt *ᵥ V.b ∧
        V.matY1Y1 = Ct * Matrix.fromBlocks V.matZ0Z0 V.matZ0B V.matZ0Bᵀ V.matBB * Ctᵀ ∧
        (Matrix.rankOneLift (Matrix.fromBlocks V.matZ0Z0 V.matZ0B V.matZ0Bᵀ V.matBB)
          (Sum.elim V.z₀ V.b)).PosSemidef ∧
        (∀ i, 0 ≤ V.z₁ i) ∧ (∀ i, V.y₁ i ≤ V.z₁ i) ∧
        (nonnegComplTraceMat n *
          Matrix.fromBlocks V.matZ1Z1 V.matZ1Y1 V.matZ1Y1ᵀ V.matY1Y1).trace = 0 ∧
        (Matrix.rankOneLift (Matrix.fromBlocks V.matZ1Z1 V.matZ1Y1 V.matZ1Y1ᵀ V.matY1Y1)
          (Sum.elim V.z₁ V.y₁)).PosSemidef ∧
        V.y₂ = At *ᵥ V.z₁ + Bt *ᵥ V.b ∧
        V.matY2Y2 = Ct * Matrix.fromBlocks V.matZ1Z1 V.matZ1B V.matZ1Bᵀ V.matBB * Ctᵀ ∧
        (Matrix.rankOneLift (Matrix.fromBlocks V.matZ1Z1 V.matZ1B V.matZ1Bᵀ V.matBB)
          (Sum.elim V.z₁ V.b)).PosSemidef ∧
        (∀ i, 0 ≤ V.z₂ i) ∧ (∀ i, V.y₂ i ≤ V.z₂ i) ∧
        (nonnegComplTraceMat n *
          Matrix.fromBlocks V.matZ2Z2 V.matZ2Y2 V.matZ2Y2ᵀ V.matY2Y2).trace = 0 ∧
        (Matrix.rankOneLift (Matrix.fromBlocks V.matZ2Z2 V.matZ2Y2 V.matZ2Y2ᵀ V.matY2Y2)
          (Sum.elim V.z₂ V.y₂)).PosSemidef ∧
        V.z₀ = 0 ∧ V.matZ0Z0 = 0 ∧
        V.matBB.trace - 2 * (c ⬝ᵥ V.b) + c ⬝ᵥ c ≤ r ^ 2) := rfl

@[simp, grind =] lemma isNnlsK2ConsensusFeasible_iff {A : Matrix m n ℝ} {t : ℝ} {c : m → ℝ}
    {r : ℝ} {V : NnlsK2ConsensusVars m n} :
    IsNnlsK2ConsensusFeasible A t c r V ↔
      let At := nnlsMatA A t
      let Bt := nnlsMatB A t
      let Ct := Matrix.fromCols At Bt
      (Matrix.fromBlocks V.matZ2Z2 V.matZ2Z1 V.matZ2Z1ᵀ V.matZ1Z1).PosSemidef ∧
        V.y₁ = At *ᵥ V.z₀ + Bt *ᵥ V.b ∧
        V.matY1Y1 = Ct * Matrix.fromBlocks V.matZ0Z0 V.matZ0B V.matZ0Bᵀ V.matBB * Ctᵀ ∧
        (Matrix.rankOneLift (Matrix.fromBlocks V.matZ0Z0 V.matZ0B V.matZ0Bᵀ V.matBB)
          (Sum.elim V.z₀ V.b)).PosSemidef ∧
        (∀ i, 0 ≤ V.z₁ i) ∧ (∀ i, V.y₁ i ≤ V.z₁ i) ∧
        (nonnegComplTraceMat n *
          Matrix.fromBlocks V.matZ1Z1 V.matZ1Y1 V.matZ1Y1ᵀ V.matY1Y1).trace = 0 ∧
        (Matrix.rankOneLift (Matrix.fromBlocks V.matZ1Z1 V.matZ1Y1 V.matZ1Y1ᵀ V.matY1Y1)
          (Sum.elim V.z₁ V.y₁)).PosSemidef ∧
        V.y₂ = At *ᵥ V.z₁ + Bt *ᵥ V.b ∧
        V.matY2Y2 = Ct * Matrix.fromBlocks V.matZ1Z1 V.matZ1B V.matZ1Bᵀ V.matBB * Ctᵀ ∧
        (Matrix.rankOneLift (Matrix.fromBlocks V.matZ1Z1 V.matZ1B V.matZ1Bᵀ V.matBB)
          (Sum.elim V.z₁ V.b)).PosSemidef ∧
        (∀ i, 0 ≤ V.z₂ i) ∧ (∀ i, V.y₂ i ≤ V.z₂ i) ∧
        (nonnegComplTraceMat n *
          Matrix.fromBlocks V.matZ2Z2 V.matZ2Y2 V.matZ2Y2ᵀ V.matY2Y2).trace = 0 ∧
        (Matrix.rankOneLift (Matrix.fromBlocks V.matZ2Z2 V.matZ2Y2 V.matZ2Y2ᵀ V.matY2Y2)
          (Sum.elim V.z₂ V.y₂)).PosSemidef ∧
        V.z₀ = 0 ∧ V.matZ0Z0 = 0 ∧
        V.matBB.trace - 2 * (c ⬝ᵥ V.b) + c ⬝ᵥ c ≤ r ^ 2 := Iff.rfl

/-- **Implied `ℓ₂`-ball PSD constraint**: from the `(z₀, b, 1)` PSD block in
`IsNnlsK2ConsensusFeasible A t c r V`, principal submatrix extraction along `Sum.map Sum.inr id`
yields `(Matrix.rankOneLift V.matBB V.b).PosSemidef`. -/
theorem posSemidef_rankOneLift_b_of_consensus {A : Matrix m n ℝ} {t : ℝ} {c : m → ℝ} {r : ℝ}
    {V : NnlsK2ConsensusVars m n} (hV : IsNnlsK2ConsensusFeasible A t c r V) :
    (Matrix.rankOneLift V.matBB V.b).PosSemidef := by
  have hpsd := (isNnlsK2ConsensusFeasible_iff.mp hV).2.2.2.1
  let ι : m ⊕ Unit → (n ⊕ m) ⊕ Unit := Sum.map Sum.inr id
  have hsub :
      (Matrix.rankOneLift (Matrix.fromBlocks V.matZ0Z0 V.matZ0B V.matZ0Bᵀ V.matBB)
        (Sum.elim V.z₀ V.b)).submatrix ι ι = Matrix.rankOneLift V.matBB V.b := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;> rfl
  exact hsub ▸ hpsd.submatrix ι

/-- **Implied `l2BallRelaxSet` membership**: every consensus-feasible `V` satisfies
`(V.b, V.matBB) ∈ l2BallRelaxSet c r`. -/
theorem mem_l2BallRelaxSet_of_consensus {A : Matrix m n ℝ} {t : ℝ} {c : m → ℝ} {r : ℝ}
    {V : NnlsK2ConsensusVars m n} (hV : IsNnlsK2ConsensusFeasible A t c r V) :
    (V.b, V.matBB) ∈ l2BallRelaxSet c r := by
  rw [mem_l2BallRelaxSet_iff]
  exact ⟨(isNnlsK2ConsensusFeasible_iff.mp hV).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    posSemidef_rankOneLift_b_of_consensus hV⟩

/-- **Implied `ℓ₂`-ball norm bound**: for `0 ≤ r`, `IsNnlsK2ConsensusFeasible A t c r V` implies
`‖WithLp.toLp 2 (V.b - c)‖ ≤ r`. -/
theorem norm_sub_le_of_consensus {A : Matrix m n ℝ} {t : ℝ} {c : m → ℝ} {r : ℝ}
    (hr : 0 ≤ r) {V : NnlsK2ConsensusVars m n} (hV : IsNnlsK2ConsensusFeasible A t c r V) :
    ‖WithLp.toLp 2 (V.b - c)‖ ≤ r :=
  norm_sub_le_of_mem_l2BallRelaxSet hr (mem_l2BallRelaxSet_of_consensus hV)

/-- Canonical exact rank-one lift of the 2-step PGD trajectory from `z₀ = 0` at parameter `b`. -/
noncomputable def nnlsK2ConsensusLift (A : Matrix m n ℝ) (t : ℝ) (b : m → ℝ) :
    NnlsK2ConsensusVars m n :=
  let At := nnlsMatA A t
  let Bt := nnlsMatB A t
  let z₀ : n → ℝ := 0
  let y₁ := At *ᵥ z₀ + Bt *ᵥ b
  let z₁ := Optimization.vecMax y₁ 0
  let y₂ := At *ᵥ z₁ + Bt *ᵥ b
  let z₂ := Optimization.vecMax y₂ 0
  { z₀ := z₀
    y₁ := y₁
    z₁ := z₁
    y₂ := y₂
    z₂ := z₂
    b := b
    matZ0Z0 := Matrix.vecMulVec z₀ z₀
    matY1Y1 := Matrix.vecMulVec y₁ y₁
    matZ1Y1 := Matrix.vecMulVec z₁ y₁
    matZ1Z1 := Matrix.vecMulVec z₁ z₁
    matY2Y2 := Matrix.vecMulVec y₂ y₂
    matZ2Y2 := Matrix.vecMulVec z₂ y₂
    matZ2Z1 := Matrix.vecMulVec z₂ z₁
    matZ2Z2 := Matrix.vecMulVec z₂ z₂
    matZ0B := Matrix.vecMulVec z₀ b
    matZ1B := Matrix.vecMulVec z₁ b
    matBB := Matrix.vecMulVec b b }

private lemma fromBlocks_vecMulVec_eq {α β : Type*} (u : α → ℝ) (v : β → ℝ) :
    Matrix.fromBlocks (Matrix.vecMulVec u u) (Matrix.vecMulVec u v) (Matrix.vecMulVec u v)ᵀ
        (Matrix.vecMulVec v v) =
      Matrix.vecMulVec (Sum.elim u v) (Sum.elim u v) := by
  ext (i | i) (j | j) <;> simp [Matrix.vecMulVec_apply, mul_comm]

/-- **Exact rank-one lifting soundness**: for `0 ≤ r` and `‖WithLp.toLp 2 (b - c)‖ ≤ r`,
`nnlsK2ConsensusLift A t b` satisfies `IsNnlsK2ConsensusFeasible A t c r`. -/
theorem isNnlsK2ConsensusFeasible_lift (A : Matrix m n ℝ) (t : ℝ) {c : m → ℝ} {r : ℝ}
    (hr : 0 ≤ r) {b : m → ℝ} (hb : ‖WithLp.toLp 2 (b - c)‖ ≤ r) :
    IsNnlsK2ConsensusFeasible A t c r (nnlsK2ConsensusLift A t b) := by
  let At := nnlsMatA A t
  let Bt := nnlsMatB A t
  let Ct := Matrix.fromCols At Bt
  let z₀ : n → ℝ := 0
  let y₁ := At *ᵥ z₀ + Bt *ᵥ b
  let z₁ := Optimization.vecMax y₁ 0
  let y₂ := At *ᵥ z₁ + Bt *ᵥ b
  let z₂ := Optimization.vecMax y₂ 0
  have hnz₁ := isNonnegProxRelaxed_vecMulVec_of_eq_vecMax (z := z₁) (v := y₁) rfl
  have hnz₂ := isNonnegProxRelaxed_vecMulVec_of_eq_vecMax (z := z₂) (v := y₂) rfl
  have hnz₁' := isNonnegProxRelaxed_iff.mp hnz₁
  have hnz₂' := isNonnegProxRelaxed_iff.mp hnz₂
  have hball : (Matrix.vecMulVec b b).trace - 2 * (c ⬝ᵥ b) + c ⬝ᵥ c ≤ r ^ 2 := by
    rw [Matrix.trace_vecMulVec_sub_two_dotProduct_add]
    have hdot := (l2Ball_norm_le_iff_dotProduct_le_sq c b hr).mp hb
    simpa [sub_dotProduct, dotProduct_sub, dotProduct_comm b c] using hdot
  rw [isNnlsK2ConsensusFeasible_iff]
  dsimp only [nnlsK2ConsensusLift]
  rw [fromBlocks_vecMulVec_eq z₂ z₁, fromBlocks_vecMulVec_eq z₀ b,
    fromBlocks_vecMulVec_eq z₁ y₁, fromBlocks_vecMulVec_eq z₁ b,
    fromBlocks_vecMulVec_eq z₂ y₂]
  have haff1 : Matrix.vecMulVec y₁ y₁ =
      Ct * Matrix.vecMulVec (Sum.elim z₀ b) (Sum.elim z₀ b) * Ctᵀ := by
    have h := Matrix.affineLift_eq_of_mulVec_eq (D := (1 : Matrix n n ℝ)) (A := At) (B := Bt)
      (by simp [y₁] : (1 : Matrix n n ℝ) *ᵥ y₁ = At *ᵥ z₀ + Bt *ᵥ b)
    simpa [Ct] using h
  have haff2 : Matrix.vecMulVec y₂ y₂ =
      Ct * Matrix.vecMulVec (Sum.elim z₁ b) (Sum.elim z₁ b) * Ctᵀ := by
    have h := Matrix.affineLift_eq_of_mulVec_eq (D := (1 : Matrix n n ℝ)) (A := At) (B := Bt)
      (by simp [y₂] : (1 : Matrix n n ℝ) *ᵥ y₂ = At *ᵥ z₁ + Bt *ᵥ b)
    simpa [Ct] using h
  refine ⟨?_, ?_, ?_, Matrix.posSemidef_rankOneLift_self _, hnz₁'.1, hnz₁'.2.1,
    hnz₁'.2.2.1, hnz₁'.2.2.2, ?_, ?_, Matrix.posSemidef_rankOneLift_self _,
    hnz₂'.1, hnz₂'.2.1, hnz₂'.2.2.1, hnz₂'.2.2.2, rfl, ?_, hball⟩
  · exact Matrix.posSemidef_of_posSemidef_rankOneLift (Matrix.posSemidef_rankOneLift_self _)
  · rfl
  · exact haff1
  · rfl
  · exact haff2
  · ext i j; simp

/-- **Exact objective equality under rank-one lifting**:
`nnlsK2ConsensusObj (nnlsK2ConsensusLift A t b) = vpResidualSq (nnlsPgdStep A t) 2 (0, b)`. -/
theorem nnlsK2ConsensusObj_lift (A : Matrix m n ℝ) (t : ℝ) (b : m → ℝ) :
    nnlsK2ConsensusObj (nnlsK2ConsensusLift A t b) =
      vpResidualSq (nnlsPgdStep A t) 2 (0, b) := by
  rw [nnlsK2ConsensusObj_def]
  dsimp only [nnlsK2ConsensusLift]
  rw [fromBlocks_vecMulVec_eq, vpObjRelaxed_vecMulVec, vpObjExact_def, vpResidualSq_mk]
  have hz1 : (nnlsPgdStep A t b)^[1] 0 =
      Optimization.vecMax (nnlsMatA A t *ᵥ 0 + nnlsMatB A t *ᵥ b) 0 := by
    simp [nnlsPgdStep_def]
  have hz2 : (nnlsPgdStep A t b)^[2] 0 =
      Optimization.vecMax (nnlsMatA A t *ᵥ
        Optimization.vecMax (nnlsMatA A t *ᵥ 0 + nnlsMatB A t *ᵥ b) 0 +
        nnlsMatB A t *ᵥ b) 0 := by
    simp [Function.iterate_succ_apply', nnlsPgdStep_def]
  rw [hz2, hz1]

/-- **Worst-case `(VP)` certification from `K = 2` consensus VPSDP**: if `0 ≤ r` and every
`IsNnlsK2ConsensusFeasible A t c r V` satisfies `nnlsK2ConsensusObj V ≤ u`, then
`IsVerifiedWithin (nnlsPgdStep A t) {0} {b | ‖WithLp.toLp 2 (b - c)‖ ≤ r} 2 u`. -/
theorem isVerifiedWithin_of_nnlsK2Consensus_le (A : Matrix m n ℝ) (t : ℝ) (c : m → ℝ)
    {r u : ℝ} (hr : 0 ≤ r)
    (hub : ∀ V : NnlsK2ConsensusVars m n,
      IsNnlsK2ConsensusFeasible A t c r V → nnlsK2ConsensusObj V ≤ u) :
    IsVerifiedWithin (nnlsPgdStep A t) {0} {b | ‖WithLp.toLp 2 (b - c)‖ ≤ r} 2 u := by
  rw [isVerifiedWithin_singleton_zero_iff]
  intro b hb
  have hle := hub (nnlsK2ConsensusLift A t b) (isNnlsK2ConsensusFeasible_lift A t hr hb)
  rw [nnlsK2ConsensusObj_lift, vpResidualSq_mk] at hle
  simpa using hle

/-- **Optimal-value `(VP)` upper bound from `K = 2` consensus VPSDP**:
`vpOptVal (nnlsPgdStep A t) {0} {b | ‖WithLp.toLp 2 (b - c)‖ ≤ r} 2 ≤ u`. -/
theorem vpOptVal_le_of_nnlsK2Consensus_le (A : Matrix m n ℝ) (t : ℝ) (c : m → ℝ)
    {r u : ℝ} (hr : 0 ≤ r)
    (hub : ∀ V : NnlsK2ConsensusVars m n,
      IsNnlsK2ConsensusFeasible A t c r V → nnlsK2ConsensusObj V ≤ u) :
    vpOptVal (nnlsPgdStep A t) {0} {b | ‖WithLp.toLp 2 (b - c)‖ ≤ r} 2 ≤ u := by
  have hver := isVerifiedWithin_of_nnlsK2Consensus_le A t c hr hub
  have hne : ({(0 : n → ℝ)} ×ˢ {b : m → ℝ | ‖WithLp.toLp 2 (b - c)‖ ≤ r}).Nonempty :=
    ⟨(0, c), Set.mem_singleton 0, by
      have h0 : WithLp.toLp 2 (c - c) = 0 := by simp
      simpa [h0] using hr⟩
  exact (isVerifiedWithin_iff_vpOptVal_le hne
    (bddAbove_vpResidualSq_of_isVerifiedWithin hver) u).mp hver

end ConsensusPredicates

/-- **Minimization vs maximization counterexample on `Fin 2` for `K = 2` NNLS consensus SDP**:
minimizing `nnlsK2ConsensusObj` instead of maximizing it fails to certify an upper bound on the
worst-case `K = 2` residual. On `Fin 2` with `A = 1`, `t = 1 / 2`, `c = 0`, and `r = 1`:
1. `V₀ = nnlsK2ConsensusLift A t 0` is feasible (`IsNnlsK2ConsensusFeasible A t c r V₀`) with
   `nnlsK2ConsensusObj V₀ = 0`, so minimizing `nnlsK2ConsensusObj` yields `0`.
2. Yet `b₁ = ![1, 0]` also lies in the parameter ball `‖b₁ - c‖_2 ≤ 1`, and its `K = 2`
   squared residual is `vpResidualSq (nnlsPgdStep A t) 2 (0, b₁) = 1 / 16 > 0`, refuting `0` as
   an upper bound. -/
theorem nnls_apxC_minimize_counterexample_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let t : ℝ := 1 / 2
    let c : Fin 2 → ℝ := 0
    let r : ℝ := 1
    let V₀ := nnlsK2ConsensusLift A t 0
    let b₁ : Fin 2 → ℝ := ![1, 0]
    IsNnlsK2ConsensusFeasible A t c r V₀ ∧ nnlsK2ConsensusObj V₀ = 0 ∧
      ‖WithLp.toLp 2 (b₁ - c)‖ ≤ r ∧
      vpResidualSq (nnlsPgdStep A t) 2 (0, b₁) = 1 / 16 ∧
      ¬ IsVerifiedWithin (nnlsPgdStep A t) {0} {b | ‖WithLp.toLp 2 (b - c)‖ ≤ r} 2 0 := by
  intro A t c r V₀ b₁
  have hb0 : ‖WithLp.toLp 2 ((0 : Fin 2 → ℝ) - c)‖ ≤ r := by
    have h0 : WithLp.toLp 2 ((0 : Fin 2 → ℝ) - c) = 0 := by simp [c]
    rw [h0, norm_zero]; norm_num [r]
  have hb1 : ‖WithLp.toLp 2 (b₁ - c)‖ ≤ r := by
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num [r])).mp ?_
    rw [norm_toLp_two_sq_eq_dotProduct]
    norm_num [b₁, c, r, dotProduct, Fin.sum_univ_two]
  have hfeas₀ := isNnlsK2ConsensusFeasible_lift A t (by norm_num [r]) hb0
  have hobj₀ : nnlsK2ConsensusObj V₀ = 0 := by
    rw [nnlsK2ConsensusObj_lift, vpResidualSq_mk]
    have hstep0 : nnlsPgdStep A t 0 0 = 0 := by
      ext i; fin_cases i <;> simp [nnlsPgdStep_apply]
    have h1 : (nnlsPgdStep A t 0)^[1] 0 = 0 := by simpa using hstep0
    have h2 : (nnlsPgdStep A t 0)^[2] 0 = 0 := by simp [Function.iterate_succ_apply', hstep0]
    rw [h2, h1, sub_self]
    have h0 : WithLp.toLp 2 (0 : Fin 2 → ℝ) = 0 := rfl
    rw [h0, norm_zero]; norm_num
  have hres1 : vpResidualSq (nnlsPgdStep A t) 2 (0, b₁) = 1 / 16 := by
    have hstep_b1 : ∀ z : Fin 2 → ℝ,
        nnlsPgdStep A t b₁ z = ![max ((1 / 2 : ℝ) * z 0 + 1 / 2) 0, max ((1 / 2 : ℝ) * z 1) 0] :=
      fun z ↦ by
        ext i; fin_cases i <;>
        · simp [nnlsPgdStep_apply, nnlsMatA_def, nnlsMatB_def, A, t, b₁, sub_mulVec,
            one_mulVec, smul_mulVec]
          ring_nf
    have h1 : (nnlsPgdStep A t b₁)^[1] 0 = ![1 / 2, 0] := by
      rw [Function.iterate_one, hstep_b1]; ext i; fin_cases i <;> norm_num
    have h2 : (nnlsPgdStep A t b₁)^[2] 0 = ![3 / 4, 0] := by
      rw [Function.iterate_succ_apply', h1, hstep_b1]
      ext i; fin_cases i <;> norm_num
    rw [vpResidualSq_mk, h2, h1, norm_toLp_two_sq_eq_dotProduct]
    norm_num [dotProduct, Fin.sum_univ_two]
  refine ⟨hfeas₀, hobj₀, hb1, hres1, fun hbad ↦ ?_⟩
  have hle := (isVerifiedWithin_singleton_zero_iff (nnlsPgdStep A t)
    {b | ‖WithLp.toLp 2 (b - c)‖ ≤ r} 2 0).mp hbad b₁ hb1
  rw [← vpResidualSq_mk, hres1] at hle
  norm_num at hle

/-- Active positive and negative `Fin 2` witnesses for `IsNnlsOptimal` and
`IsNnlsK2ConsensusFeasible`. -/
theorem nnls_predicates_witnesses_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : Fin 2 → ℝ := ![2, -1]
    IsNnlsOptimal A b ![2, 0] ∧
      ¬ IsNnlsOptimal A b ![0, 0] ∧
      ¬ IsNnlsOptimal A b ![2, -1] ∧
      IsNnlsK2ConsensusFeasible A (1 / 2) 0 1 (nnlsK2ConsensusLift A (1 / 2) ![1, 0]) ∧
      ¬ IsNnlsK2ConsensusFeasible A (1 / 2) 0 1 (nnlsK2ConsensusLift A (1 / 2) ![1, 1]) := by
  intro A b
  have hkkt := isNnlsOptimal_iff_kkt A b
  refine ⟨(hkkt ![2, 0]).mpr ⟨fun j ↦ by fin_cases j <;> norm_num,
    fun j ↦ by fin_cases j <;> norm_num [A, b],
    by norm_num [A, b, dotProduct, Fin.sum_univ_two]⟩, ?_, ?_, ?_, ?_⟩
  · intro hbad
    have hg := ((hkkt ![0, 0]).mp hbad).2.1 0
    norm_num [A, b] at hg
  · intro hbad
    have hf := ((hkkt ![2, -1]).mp hbad).1 1
    norm_num at hf
  · refine isNnlsK2ConsensusFeasible_lift A (1 / 2) zero_le_one ?_
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_toLp_two_sq_eq_dotProduct]
    norm_num [dotProduct, Fin.sum_univ_two]
  · intro hbad
    have hnorm := norm_sub_le_of_consensus zero_le_one hbad
    have hsq := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hnorm
    rw [norm_toLp_two_sq_eq_dotProduct] at hsq
    dsimp [nnlsK2ConsensusLift] at hsq
    norm_num [dotProduct, Fin.sum_univ_two] at hsq

end ConsensusVPSDP

end Papers.arxiv_2403_03331
