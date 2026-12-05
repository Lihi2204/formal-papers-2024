module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Das, Siddhartha Ganguly, Ashwin
   Aravind, Debasish Chatterjee, "Data-driven distributionally robust MPC for systems with
   multiplicative noise: A semi-infinite semi-definite programming approach", arXiv:2408.15193,
   https://arxiv.org/abs/2408.15193. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15193.DRMPC.CorollaryAndTightness

/-!
# Numerical Experiment Benchmark and Joint Non-Vacuity Witness (`Numerics.tex`)

Formalizes the 2-state, 2-input, scalar-multiplicative-noise (`d = 2, m = 2, q = 1`) discrete-time
control benchmark from Section 4 (`Numerics.tex`, lines 1–46) of Das, Ganguly, Aravind, and
Chatterjee (`arXiv:2408.15193`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), together with a complete joint intended-domain non-vacuity verification of
the DRMPC SI-SDP soundness theorem (`drmpcSISDP_sound`), Corollary `\ref{cor:value_func_equality}`
(`cor_value_func_equality`, `cor_value_func_equality_real`), and the baseline stochastic MPC
feasible policy (`IsDRMPCFeasible`, `IsBaselineSOCPFeasible`):

1. **Concrete problem data (`Numerics.tex`, lines 3–45)**:
   `numDyn`, `numObj` (positive-semidefinite/positive-definite `Q, R`, and `S = M_F ≻ 0`), `numMF`,
   `numStateConstraint` (`𝔼[(-2, 1)ᵀ x_t] ≤ 2.3`), `numX0 = (0.1, 1.2)ᵀ`, `numSigmaHatW = 1.04`,
   `numGamma = 1`, and terminal bound `numAlpha = 45`.
2. **Matrix definiteness and ambiguity-set verification**:
   `posSemidef_numQ`, `posDef_numR`, `posDef_numMF`, `numSigmaHatW_mem_realizable`, and
   `numWorstCaseNoiseModel_pos`.
3. **Joint non-vacuity witness (`N = 1`)**:
   Constructs an explicit feasible SI-SDP decision `numDecision1` solving all structural, moment,
   expected state, terminal, and semi-infinite covariance LMI constraints (`IsDRMPCSISDPFeasible`),
   inducing a robustly feasible `AffineDeviationPolicy` (`IsDRMPCFeasible`), and simultaneously
   establishing all hypotheses of `cor_value_func_equality`, `cor_value_func_equality_real`, and
   `drmpcOptVal_le_drmpcSISDPValue` on the concrete benchmark (`num_benchmark_joint_nonvacuity`).

## Main declarations

- `Papers.«arxiv-2408.15193».numDyn`, `Papers.«arxiv-2408.15193».numObj`,
  `Papers.«arxiv-2408.15193».numMF`, `Papers.«arxiv-2408.15193».numStateConstraint`,
  `Papers.«arxiv-2408.15193».numX0`, `Papers.«arxiv-2408.15193».numSigmaHatW`,
  `Papers.«arxiv-2408.15193».numGamma`, `Papers.«arxiv-2408.15193».numAlpha`.
- `Papers.«arxiv-2408.15193».posSemidef_numQ`, `Papers.«arxiv-2408.15193».posDef_numR`,
  `Papers.«arxiv-2408.15193».posDef_numMF`.
- `Papers.«arxiv-2408.15193».numDecision1`,
  `Papers.«arxiv-2408.15193».numDecision1_sisdpFeasible`,
  `Papers.«arxiv-2408.15193».num_benchmark_joint_nonvacuity`.

## Source correspondence

- `Numerics.tex`, Section 4 (`\eqref{num:mtns:sys_dyn}` and `\eqref{eq:chance_const}`), lines 1–46.
-/

@[expose] public section

namespace Papers.arxiv_2408_15193

open Finset
open scoped Matrix

section NumericalExample

/-! ### Benchmark Matrices and Parameters (`Numerics.tex`, lines 8–45) -/

/-- Nominal state matrix `A` from `Numerics.tex`, lines 8–10. -/
noncomputable def numA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 102 / 100
    | 0, 1 => -(1 / 10)
    | 1, 0 => 1 / 10
    | _, _ => 98 / 100

/-- Nominal input matrix `B` from `Numerics.tex`, lines 10–12. -/
noncomputable def numB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 / 10
    | 0, 1 => 0
    | 1, 0 => 5 / 100
    | _, _ => 1 / 100

/-- State-multiplicative noise matrix `C` from `Numerics.tex`, lines 13–15. -/
noncomputable def numC : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 4 / 100
    | 0, 1 => 0
    | 1, 0 => 0
    | _, _ => 4 / 100

/-- Input-multiplicative noise matrix `D` from `Numerics.tex`, lines 15–17. -/
noncomputable def numD : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 4 / 100
    | 0, 1 => 0
    | 1, 0 => -(4 / 100)
    | _, _ => 8 / 1000

/-- Multiplicative-noise dynamics (`d = 2, m = 2, q = 1`) of `\eqref{num:mtns:sys_dyn}`. -/
noncomputable def numDyn : MultiplicativeNoiseDynamics 2 2 1 where
  A := numA
  B := numB
  C := fun _ ↦ numC
  D := fun _ ↦ numD

/-- State cost matrix `Q = diag(2, 1)` from `Numerics.tex`, lines 21–23. -/
def numQ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 2
    | 1, 1 => 1
    | _, _ => 0

/-- Control cost matrix `R = diag(5, 20)` from `Numerics.tex`, lines 23–25. -/
def numR : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 5
    | 1, 1 => 20
    | _, _ => 0

/-- Terminal cost/constraint matrix `M_F` (`Numerics.tex`, lines 25–27). -/
noncomputable def numMF : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 410331 / 10000
    | 0, 1 => -(57929 / 10000)
    | 1, 0 => -(57929 / 10000)
    | _, _ => 543889 / 10000

/-- Quadratic control objective `(Q, R, S := M_F)` for Section 4 (`Numerics.tex`, lines 21–27). -/
noncomputable def numObj : QuadraticControlObjective 2 2 where
  Q := numQ
  R := numR
  S := numMF

/-- Empty state-action constraint family (`L_1 = 0`, `Numerics.tex`, line 29). -/
def numEmptySAConstraint : Fin 0 → StateActionQuadConstraint 2 2 :=
  fun i ↦ Fin.elim0 i

/-- Expected state constraint `𝔼[(-2, 1)ᵀ x_t] ≤ 2.3` (`\eqref{eq:chance_const}`). -/
noncomputable def numStateConstraint : Fin 1 → StateQuadConstraint 2 := fun _ ↦
  { Hx := 0
    fx := ![(-2 : ℝ), 1]
    rhs := 23 / 10 }

/-- Initial state `\bar{x} = (0.1, 1.2)ᵀ` (`Numerics.tex`, line 45). -/
noncomputable def numX0 : Fin 2 → ℝ := ![1 / 10, 12 / 10]

/-- Empirical noise variance `\hat{Σ}_w = 1.04` (`Numerics.tex`, line 45). -/
noncomputable def numSigmaHatW : Fin 1 → ℝ := fun _ ↦ 104 / 100

/-- Ambiguity radius parameter `γ = 1`. -/
def numGamma : ℝ := 1

/-- Terminal expected quadratic bound `α = 45` (`Numerics.tex`, line 36). -/
def numAlpha : ℝ := 45

/-! ### Definiteness, Symmetry, and Ambiguity-Set Membership Proofs -/

private lemma symm_numQ : numQ.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma symm_numR : numR.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma symm_numMF : numMF.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `numQ = diag(2, 1)` is positive definite (hence positive semidefinite). -/
theorem posDef_numQ : numQ.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr symm_numQ) fun v hv ↦ ?_
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! hall
    exact hv (funext fun i ↦ by fin_cases i <;> [exact hall.1; exact hall.2])
  have hquad : star v ⬝ᵥ (numQ *ᵥ v) = 2 * (v 0) ^ 2 + (v 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, numQ, Matrix.of_apply]
    norm_num
    ring
  rw [hquad]
  rcases hne with h0 | h1
  · have := sq_pos_iff.mpr h0
    nlinarith [sq_nonneg (v 1)]
  · have := sq_pos_iff.mpr h1
    nlinarith [sq_nonneg (v 0)]

/-- `numQ` is positive semidefinite. -/
theorem posSemidef_numQ : numQ.PosSemidef :=
  posDef_numQ.posSemidef

/-- `numR = diag(5, 20)` is positive definite. -/
theorem posDef_numR : numR.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr symm_numR) fun v hv ↦ ?_
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! hall
    exact hv (funext fun i ↦ by fin_cases i <;> [exact hall.1; exact hall.2])
  have hquad : star v ⬝ᵥ (numR *ᵥ v) = 5 * (v 0) ^ 2 + 20 * (v 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, numR, Matrix.of_apply]
    norm_num
    ring
  rw [hquad]
  rcases hne with h0 | h1
  · have := sq_pos_iff.mpr h0
    nlinarith [sq_nonneg (v 1)]
  · have := sq_pos_iff.mpr h1
    nlinarith [sq_nonneg (v 0)]

/-- `numMF` (`41.0331, -5.7929; -5.7929, 54.3889`) is positive definite. -/
theorem posDef_numMF : numMF.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr symm_numMF) fun v hv ↦ ?_
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! hall
    exact hv (funext fun i ↦ by fin_cases i <;> [exact hall.1; exact hall.2])
  have hquad : star v ⬝ᵥ (numMF *ᵥ v) =
      30 * (v 0) ^ 2 + 40 * (v 1) ^ 2 +
        (110331 / 10000 * (v 0 - (57929 / 110331) * v 1) ^ 2 +
          (143889 / 10000 - 57929 ^ 2 / (10000 * 110331)) * (v 1) ^ 2) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, numMF, Matrix.of_apply]
    norm_num
    ring
  rw [hquad]
  have hsq1 : 0 ≤ 110331 / 10000 * (v 0 - (57929 / 110331) * v 1) ^ 2 := by positivity
  have hcoeff : (0 : ℝ) ≤ 143889 / 10000 - 57929 ^ 2 / (10000 * 110331) := by norm_num
  have hsq2 : 0 ≤ (143889 / 10000 - 57929 ^ 2 / (10000 * 110331)) * (v 1) ^ 2 :=
    mul_nonneg hcoeff (sq_nonneg _)
  rcases hne with h0 | h1
  · have := sq_pos_iff.mpr h0
    linarith [sq_nonneg (v 1)]
  · have := sq_pos_iff.mpr h1
    linarith [sq_nonneg (v 0)]

/-- `numSigmaHatW` lies in `RealizableEmpiricalCovSet 1 numGamma` (`AssumptionABST 1 numGamma`). -/
theorem numSigmaHatW_mem_realizable :
    numSigmaHatW ∈ RealizableEmpiricalCovSet 1 numGamma := by
  rw [realizableEmpiricalCovSet_eq_nonneg]
  intro j
  norm_num [numSigmaHatW]

/-- Every empirical noise coordinate `numSigmaHatW j` is strictly positive (`1.04 > 0`). -/
lemma numSigmaHatW_pos (j : Fin 1) : 0 < numSigmaHatW j := by
  norm_num [numSigmaHatW]

/-- `numGamma > 0` (`1 > 0`). -/
lemma numGamma_pos : 0 < numGamma := by
  norm_num [numGamma]

/-! ### Explicit Joint Non-Vacuity Witness for Section 4 (`N = 1`) -/

/-- Nominal feedforward control `ū₀ = (-2, -31)ᵀ` steering `x₀ = (0.1, 1.2)ᵀ` into the terminal
ellipsoid `{x | xᵀ M_F x ≤ 45}` in one step while keeping `(-2, 1)ᵀ x₀ = 1 ≤ 2.3`. -/
def numUBar1 : Fin 1 → (Fin 2 → ℝ) := fun _ ↦ ![(-2 : ℝ), -31]

/-- First-step covariance noise vector `d₀ = C x₀ + D ū₀ = (-19/250, -3/25)ᵀ`. -/
noncomputable def numD0 : Fin 2 → ℝ := ![-19 / 250, -3 / 25]

/-- Exact deterministic first-step mean `μ₁ = A x₀ + B ū₀ = (-109/500, 97/125)ᵀ`. -/
noncomputable def numMu1 : Fin 2 → ℝ := ![-109 / 500, 97 / 125]

/-- Slack-shifted state covariance upper bound
`Σ₁^x = 1.04 * (d₀ d₀ᵀ) + (1/100) * I₂` at `t = 1`. -/
noncomputable def numSx1 : Matrix (Fin 2) (Fin 2) ℝ :=
  (104 / 100 : ℝ) • Matrix.vecMulVec numD0 numD0 + (1 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Explicit feasible SI-SDP decision tuple `numDecision1 : DRMPCDecision 2 2 1` for the
Section 4 system (`numDyn`, `numX0`, `numStateConstraint`, `numMF`, `numAlpha = 45`). -/
noncomputable def numDecision1 : DRMPCDecision 2 2 1 where
  uBar := numUBar1
  mu
    | ⟨0, _⟩ => numX0
    | ⟨1, _⟩ => numMu1
  P _ := expectedStateActionUpper 0 0 numX0 (numUBar1 0)
  Sx
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => numSx1
  U _ := 0
  PNx := numSx1 + Matrix.vecMulVec numMu1 numMu1

private lemma num_mean_step :
    numDyn.A *ᵥ numX0 + numDyn.B *ᵥ numUBar1 0 = numMu1 := by
  ext i
  fin_cases i <;>
    (simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      numDyn, numA, numB, numX0, numUBar1, numMu1, Matrix.of_apply]
     norm_num)

private lemma num_d0_eq :
    numDyn.C 0 *ᵥ numX0 + numDyn.D 0 *ᵥ numUBar1 0 = numD0 := by
  ext i
  fin_cases i <;>
    (simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      numDyn, numC, numD, numX0, numUBar1, numD0, Matrix.of_apply]
     norm_num)

private lemma symm_numSx1 : numSx1.IsSymm := by
  dsimp only [numSx1]
  exact ((isSymm_vecMulVec_self numD0).smul _).add (Matrix.isSymm_one.smul _)

private lemma symm_numP0 : (numDecision1.P ⟨0, by decide⟩).IsSymm := by
  dsimp only [numDecision1]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [expectedStateActionUpper_def, Matrix.vecMulVec_apply, mul_comm]

private lemma symm_numPNx : numDecision1.PNx.IsSymm :=
  symm_numSx1.add (isSymm_vecMulVec_self numMu1)

private lemma num_tr_MF_PNx_le : (numMF * numDecision1.PNx).trace ≤ numAlpha := by
  dsimp only [numDecision1, numSx1]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two,
    numMF, numD0, numMu1, numAlpha, Matrix.of_apply]
  norm_num

/-- `numDecision1` is semi-infinitely feasible for `\eqref{eq:SDSIP_DRMPC}` (`IsDRMPCSISDPFeasible`)
on the Section 4 numerical benchmark. -/
theorem numDecision1_sisdpFeasible :
    IsDRMPCSISDPFeasible numDyn numSigmaHatW numGamma numX0
      numEmptySAConstraint numStateConstraint numMF numAlpha numDecision1 := by
  rw [isDRMPCSISDPFeasible_def]
  refine ⟨?_, ?_⟩
  · rw [isDRMPCStructFeasible_def]
    refine ⟨rfl, rfl, fun _ ↦ rfl, ?_, ?_, symm_numPNx, ?_, ?_, ?_, ?_, ?_, num_tr_MF_PNx_le⟩
    · intro t
      fin_cases t
      · exact Matrix.isSymm_zero
      · exact symm_numSx1
    · intro t
      fin_cases t
      exact symm_numP0
    · intro t
      fin_cases t
      exact num_mean_step.symm
    · intro t
      fin_cases t
      change (stageMomentLMI 2 2 (expectedStateActionUpper 0 0 numX0 (numUBar1 0)) 0 0 numX0
        (numUBar1 0)).PosSemidef
      rw [posSemidef_stageMomentLMI_zero, sub_self]
      exact Matrix.PosSemidef.zero
    · rw [posSemidef_terminalMomentLMI_iff]
      dsimp only [numDecision1]
      have h0 : numSx1 + Matrix.vecMulVec numMu1 numMu1 -
          (numSx1 + Matrix.vecMulVec numMu1 numMu1) = (0 : Matrix (Fin 2) (Fin 2) ℝ) := sub_self _
      change (numSx1 + Matrix.vecMulVec numMu1 numMu1 -
        (numSx1 + Matrix.vecMulVec numMu1 numMu1)).PosSemidef
      rw [h0]
      exact Matrix.PosSemidef.zero
    · intro _ l
      exact Fin.elim0 l
    · intro t l
      fin_cases t
      fin_cases l
      dsimp only [numDecision1, numStateConstraint]
      have hsm : stateMomentBlock (expectedStateActionUpper 0 0 numX0 (numUBar1 0)) =
          Matrix.vecMulVec numX0 numX0 := by
        ext i j
        simp [stateMomentBlock_apply, expectedStateActionUpper_def]
      rw [hsm, Matrix.zero_mul, Matrix.trace_zero, zero_add]
      change (![(-2 : ℝ), 1] ⬝ᵥ numX0) ≤ 23 / 10
      simp only [dotProduct, Fin.sum_univ_two, numX0]
      norm_num
  · intro σw hσw
    rw [mem_ambiguityPosCovSet_iff] at hσw
    have hσ0 : 0 ≤ σw 0 := (hσw.1 0).le
    have hσ_le : σw 0 ≤ 104 / 100 := by
      simpa only [numGamma, numSigmaHatW, one_mul] using hσw.2 0
    have hσAll : ∀ j : Fin 1, 0 ≤ σw j := fun j ↦ by fin_cases j; exact hσ0
    rw [isDRMPCCovLMIFeasibleAt_def]
    refine ⟨fun _ ↦ ?_, fun t ht ↦ ?_⟩
    · rw [posDef_covInitLMI_iff numDyn _ numX0 (numDecision1.uBar ⟨0, Nat.zero_lt_one⟩) hσAll]
      dsimp only
      have hdiff : numDecision1.Sx ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩ -
          ∑ j : Fin 1, σw j • Matrix.vecMulVec
            (numDyn.C j *ᵥ numX0 + numDyn.D j *ᵥ numDecision1.uBar ⟨0, Nat.zero_lt_one⟩)
            (numDyn.C j *ᵥ numX0 + numDyn.D j *ᵥ numDecision1.uBar ⟨0, Nat.zero_lt_one⟩) =
          (104 / 100 - σw 0) • Matrix.vecMulVec numD0 numD0 +
            (1 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [Fin.sum_univ_one]
        have hu : numDecision1.uBar ⟨0, Nat.zero_lt_one⟩ = numUBar1 0 := rfl
        have hs : numDecision1.Sx ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩ = numSx1 := rfl
        rw [hu, hs, num_d0_eq]
        dsimp only [numSx1]
        rw [sub_smul]
        abel
      rw [hdiff]
      exact Matrix.PosDef.posSemidef_add
        ((posSemidef_vecMulVec_self numD0).smul (sub_nonneg.mpr hσ_le))
        (Matrix.PosDef.one.smul (by norm_num))
    · have ht0 : t.1 = 0 := Nat.lt_one_iff.mp t.2
      exact absurd ht (by omega)

/-- **Joint Non-Vacuity Theorem on Section 4 Benchmark (`Numerics.tex`)**:
Simultaneously establishes on the Section 4 `2 × 2` multiplicative-noise benchmark:
1. All standing structural assumptions hold (`numSigmaHatW ∈ RealizableEmpiricalCovSet 1 numGamma`,
   `numQ, numR, numObj.S, numMF ⪰ 0`, `∀ l, (numStateConstraint l).Hx.PosSemidef`).
2. `numDecision1` is feasible for `\eqref{eq:SDSIP_DRMPC}` (`IsDRMPCSISDPFeasible`), and by
   `drmpcSISDP_sound` its policy `numDecision1.toPolicy` is feasible for `\eqref{eq:DRMPC}`
   (`IsDRMPCFeasible`), with
   `drmpcOptVal ≤ drmpcSISDPValue ≤ drmpcSISDPObjective numObj numDecision1`.
3. Every hypothesis of Corollary `\ref{cor:value_func_equality}` (`cor_value_func_equality_real`)
   holds jointly, yielding the finite value-equality maximizer `σTupleStar` over
   `(AmbiguityPosCovSet 1 numSigmaHatW numGamma)^{drmpcNBar 2 2 1}`. -/
theorem num_benchmark_joint_nonvacuity :
    numSigmaHatW ∈ RealizableEmpiricalCovSet 1 numGamma ∧
    IsDRMPCSISDPFeasible numDyn numSigmaHatW numGamma numX0
      numEmptySAConstraint numStateConstraint numMF numAlpha numDecision1 ∧
    IsDRMPCFeasible numDyn numSigmaHatW numGamma numX0
      numEmptySAConstraint numStateConstraint numMF numAlpha numDecision1.toPolicy ∧
    drmpcOptVal 1 numDyn numObj numSigmaHatW numGamma numX0
      numEmptySAConstraint numStateConstraint numMF numAlpha ≤
      drmpcSISDPValue 1 numDyn numObj numSigmaHatW numGamma numX0
        numEmptySAConstraint numStateConstraint numMF numAlpha ∧
    (∃ σTupleStar ∈
      Set.pi Set.univ (fun _ : Fin (drmpcNBar 2 2 1) ↦
        AmbiguityPosCovSet 1 numSigmaHatW numGamma),
      (∀ σTuple ∈
          Set.pi Set.univ (fun _ : Fin (drmpcNBar 2 2 1) ↦
            AmbiguityPosCovSet 1 numSigmaHatW numGamma),
        drmpcRelaxedValueReal 1 numDyn numObj numX0
          numEmptySAConstraint numStateConstraint numMF numAlpha σTuple ≤
          drmpcRelaxedValueReal 1 numDyn numObj numX0
            numEmptySAConstraint numStateConstraint numMF numAlpha σTupleStar) ∧
      drmpcRelaxedValueReal 1 numDyn numObj numX0
        numEmptySAConstraint numStateConstraint numMF numAlpha σTupleStar =
        (drmpcSISDPValue 1 numDyn numObj numSigmaHatW numGamma numX0
          numEmptySAConstraint numStateConstraint numMF numAlpha).toReal) := by
  have hfeas := numDecision1_sisdpFeasible
  have hQ : numObj.Q.PosSemidef := posSemidef_numQ
  have hR : numObj.R.PosSemidef := posDef_numR.posSemidef
  have hS : numObj.S.PosSemidef := posDef_numMF.posSemidef
  have hMF : numMF.PosSemidef := posDef_numMF.posSemidef
  have hcSA : ∀ l : Fin 0, (numEmptySAConstraint l).H.PosSemidef := fun l ↦ Fin.elim0 l
  have hcS : ∀ l : Fin 1, (numStateConstraint l).Hx.PosSemidef := fun _ ↦ Matrix.PosSemidef.zero
  have hpol : IsDRMPCFeasible numDyn numSigmaHatW numGamma numX0
      numEmptySAConstraint numStateConstraint numMF numAlpha numDecision1.toPolicy :=
    (drmpcSISDP_sound numDyn numObj numGamma_pos numSigmaHatW_pos hQ hR hS numX0
      numEmptySAConstraint hcSA numStateConstraint hcS numMF hMF numAlpha hfeas).1
  have hopt := drmpcOptVal_le_drmpcSISDPValue 1 numDyn numObj numGamma_pos numSigmaHatW_pos
    hQ hR hS numX0 numEmptySAConstraint hcSA numStateConstraint hcS numMF hMF numAlpha
  have hcor := cor_value_func_equality_real 1 numDyn numObj hQ hR hS
    numGamma_pos numSigmaHatW_pos numX0 numEmptySAConstraint numStateConstraint numMF numAlpha
    ⟨numDecision1, hfeas⟩
  exact ⟨numSigmaHatW_mem_realizable, hfeas, hpol, hopt, hcor⟩

end NumericalExample

end Papers.arxiv_2408_15193
