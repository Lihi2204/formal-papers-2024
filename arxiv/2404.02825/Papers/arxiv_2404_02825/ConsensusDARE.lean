module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Sara Bicego, Dante Kalise,
   "Control of high-dimensional collective dynamics by deep neural feedback laws and kinetic
   modelling", arXiv:2404.02825 (v2, 2025-07-14), https://arxiv.org/abs/2404.02825v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2404_02825.BinaryOptimalControl

/-!
# Consensus-Subspace Algebraic DARE Fixed Points and Non-Stabilizability

Formalization of the consensus-subspace DSDRE (`\eqref{dsdre}`, `\eqref{cost_operators}`) for the
second-order binary collective-dynamics system (`arXiv:2404.02825v2`, `2025-07-14`) under standard
Lean axioms: non-stabilizability and non-`PosDef` theorems, closed-form positive-semidefinite
consensus DARE fixed points, zero-sum feedback with geometric velocity-consensus contraction, and
infinite-horizon consensus optimality.

## Main declarations

- **Non-stabilizability & non-`PosDef`**: `no_isStabilizingDARE_of_fixed_zeroCost`,
  `fromBlocks_not_isStabilizingDARE`, `fromBlocks_not_posDef_of_riccatiStep`,
  `binaryFull_not_isStabilizingDARE`, `binaryFull_not_posDef_of_riccatiStep`,
  `binaryVelocity_consensus_not_isStabilizingDARE`.
- **Closed-form consensus DARE & contraction**: `consensusRiccatiScalar`,
  `consensusRiccatiScalar_pos`, `half_le_consensusRiccatiScalar`, `consensusRiccatiScalar_riccati`,
  `consensusRiccatiScalar_unique`, `consensusBinaryVelSol`, `consensusBinaryRiccatiSol`,
  `consensusClosedLoopCoeff`, `abs_consensusClosedLoopCoeff_lt_one`, `lqrGain_consensusVel_smul`,
  `riccatiStep_consensusVel_smul`, `sdreFeedback_binaryFull_consensus_eq`,
  `alg1Step_binaryFull_consensus_vel`, `posSemidef_consensusBinaryRiccatiSol`,
  `exists_loewnerLim_riccatiStep_of_isControllable`.
- **Infinite-horizon consensus optimality & `d = 2` witness**: `binaryFull_consensus_optimal`,
  `witness_binaryFull_consensus_dsdre_alg1`.

## Source correspondence

In `main.tex`:
- Section 4.2–4.3 (`lines 572–615`): `\eqref{semilinear}`, `\eqref{u_sdre}`, `\eqref{dsdre}`,
  and `alg1`.
- Section 5.3 (`lines 736–782`) & Section 6.2 (`lines 922–960`): second-order binary system
  `\eqref{tilde_din}` with consensus weights `\eqref{cost_operators}`.

## Formalization Notes

- Section 4.3 (`line 598`): assumes `Π ≻ 0` for `\eqref{dsdre}`, whereas under velocity-consensus
  penalties `Q = diag(0, Q_v)` no `PosDef` or Schur-stabilizing solution exists on `ℝ^{4d}` or
  `ℝ^{2d}` (`binaryFull_not_posDef_of_riccatiStep`,
  `binaryVelocity_consensus_not_isStabilizingDARE`, and
  `errata_dsdre_consensus_not_posDef_not_stabilizing` in `Errata.lean`); instead the
  rank-deficient positive-semidefinite matrix `consensusBinaryRiccatiSol ⪰ 0` uniquely solves the
  consensus infinite-horizon problem (`binaryFull_consensus_optimal`).
-/

@[expose] public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2404_02825

private lemma mul_one_sub_pairAvgProjMat_self (d : ℕ) :
    (1 - pairAvgProjMat d) * (1 - pairAvgProjMat d) = 1 - pairAvgProjMat d := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, mul_self_pairAvgProjMat]
  abel

private lemma one_sub_pairAvgProjMat_isSymm (d : ℕ) : (1 - pairAvgProjMat d).IsSymm :=
  Matrix.isSymm_one.sub (isSymm_pairAvgProjMat d)

private lemma binaryInteractionBlock_symm_eq_smul {d : ℕ} {P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {x x_star : Fin d → ℝ} (hP : P x x_star = P x_star x) :
    binaryInteractionBlock P x x_star = (-2 * P x x_star) • (1 - pairAvgProjMat d) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [binaryInteractionBlock_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    pairAvgProjMat_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b <;> by_cases hij : i = j <;> simp [hij, hP] <;> ring

private lemma one_sub_pairAvgProjMat_mulVec_pairVec {d : ℕ} (v v_star : Fin d → ℝ) :
    (1 - pairAvgProjMat d) *ᵥ pairVec v v_star =
      (1 / 2 : ℝ) • pairVec (fun i ↦ v i - v_star i) (fun i ↦ v_star i - v i) := by
  ext ⟨a, i⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.sub_apply, Matrix.one_apply, pairAvgProjMat_apply, Pi.smul_apply, smul_eq_mul,
    sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  fin_cases a <;> simp <;> ring

private lemma affine_one_sub_pairAvgProjMat_mul_affine {d : ℕ} (α β γ δ : ℝ) :
    (α • (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) + β • (1 - pairAvgProjMat d)) *
        (γ • (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) + δ • (1 - pairAvgProjMat d)) =
      (α * γ) • 1 + (α * δ + β * γ + β * δ) • (1 - pairAvgProjMat d) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, mul_one_sub_pairAvgProjMat_self]
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma inv_add_smul_one_sub_pairAvgProjMat (d : ℕ) {r k : ℝ}
    (hr : r ≠ 0) (hrk : r + k ≠ 0) :
    (r • (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) + k • (1 - pairAvgProjMat d))⁻¹ =
      (1 / r) • 1 + (-(k / (r * (r + k)))) • (1 - pairAvgProjMat d) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [affine_one_sub_pairAvgProjMat_mul_affine, mul_one_div_cancel hr, one_smul,
    show r * -(k / (r * (r + k))) + k * (1 / r) + k * -(k / (r * (r + k))) = 0 by
      field_simp [hr, hrk]; ring, zero_smul, add_zero]

/-! ### 1. General Non-Stabilizability and Non-`PosDef` Criteria for Consensus DARE -/

section NonStabilizableAndNonPosDef

/-- Any non-zero unpenalized unit eigenvector of `A` prevents `Matrix.IsStabilizingDARE`. -/
theorem no_isStabilizingDARE_of_fixed_zeroCost {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) {z : n → ℝ} (hz : z ≠ 0) (hAz : A *ᵥ z = z) (hQz : Q *ᵥ z = 0)
    (P_mat : Matrix n n ℝ) : ¬ Matrix.IsStabilizingDARE A B Q R P_mat := by
  intro hP
  obtain ⟨hPsd, hdare, hstab⟩ := Matrix.isStabilizingDARE_iff.mp hP
  have hS_pos : (Matrix.lqrControlHessian B R P_mat).PosDef :=
    Matrix.posDef_lqrControlHessian B hR hPsd
  let K := Matrix.lqrGain A B R P_mat
  have hcomp := Matrix.lqr_step_completion_of_squares A B Q hR hPsd z 0
  change z ⬝ᵥ (Q *ᵥ z) + (0 : m → ℝ) ⬝ᵥ (R *ᵥ 0) +
      (A *ᵥ z + B *ᵥ 0) ⬝ᵥ (P_mat *ᵥ (A *ᵥ z + B *ᵥ 0)) =
    z ⬝ᵥ (Matrix.riccatiStep A B Q R P_mat *ᵥ z) +
      (0 + K *ᵥ z) ⬝ᵥ (Matrix.lqrControlHessian B R P_mat *ᵥ (0 + K *ᵥ z)) at hcomp
  rw [hdare, hQz, hAz] at hcomp
  simp only [dotProduct_zero, Matrix.mulVec_zero, add_zero, zero_add] at hcomp
  have hquad_zero : (K *ᵥ z) ⬝ᵥ (Matrix.lqrControlHessian B R P_mat *ᵥ (K *ᵥ z)) = 0 := by
    linarith
  have hKz : K *ᵥ z = 0 := by
    have hSv : Matrix.lqrControlHessian B R P_mat *ᵥ (K *ᵥ z) = 0 :=
      hS_pos.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using hquad_zero)
    exact hS_pos.mulVec_injective (by simpa using hSv)
  have hcl : (A - B * K) *ᵥ z = z := by
    rw [Matrix.sub_mulVec, hAz, ← Matrix.mulVec_mulVec, hKz, Matrix.mulVec_zero, sub_zero]
  have hpow : ∀ k : ℕ, ((A - B * K) ^ k) *ᵥ z = z := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hcl]
  have hlim : Tendsto (fun k : ℕ ↦ ((A - B * K) ^ k) *ᵥ z) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Matrix.zero_mulVec] using
      ((by fun_prop : Continuous fun M : Matrix n n ℝ ↦ M *ᵥ z).tendsto 0).comp
        (Matrix.isSchurStable_iff.mp hstab)
  exact hz (tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hpow k).symm) hlim)

/-- Block-matrix specialization of `no_isStabilizingDARE_of_fixed_zeroCost` for velocity-only
cost weights `Q = Matrix.fromBlocks 0 0 0 Q₂₂`. -/
theorem fromBlocks_not_isStabilizingDARE {n₁ n₂ m : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype m] [DecidableEq m]
    (B₁₂ : Matrix n₁ n₂ ℝ) (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ)
    (B : Matrix (n₁ ⊕ n₂) m ℝ) (Q₂₂ : Matrix n₂ n₂ ℝ) {R : Matrix m m ℝ} (hR : R.PosDef)
    {z : n₁ → ℝ} (hz : z ≠ 0) (hA21 : A₂₁ *ᵥ z = 0)
    (P_mat : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) :
    ¬ Matrix.IsStabilizingDARE (Matrix.fromBlocks 1 B₁₂ A₂₁ A₂₂) B
      (Matrix.fromBlocks 0 0 0 Q₂₂) R P_mat := by
  refine no_isStabilizingDARE_of_fixed_zeroCost hR (z := Sum.elim z 0)
    (fun h ↦ hz (funext fun i ↦ congrFun h (Sum.inl i))) ?_ ?_ P_mat
  · rw [Matrix.fromBlocks_mulVec]; simp [hA21]
  · rw [Matrix.fromBlocks_mulVec]; simp

/-- Unpenalized position modes preclude any `PosDef` fixed point of `Matrix.riccatiStep` on
block systems `(fromBlocks 1 (Δt • 1) A₂₁ A₂₂, fromRows 0 (Δt • 1), fromBlocks 0 0 0 Q₂₂)` for any
`Δt ≠ 0`, `R.PosDef`, and nonzero `y` with `A₂₁ *ᵥ y = 0`. -/
theorem fromBlocks_not_posDef_of_riccatiStep {n : Type*} [Fintype n] [DecidableEq n]
    {Δt : ℝ} (hΔt : Δt ≠ 0) (A₂₁ A₂₂ Q₂₂ : Matrix n n ℝ)
    {R : Matrix n n ℝ} (hR : R.PosDef)
    {P_mat : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hP : P_mat.PosSemidef)
    (hdare : Matrix.riccatiStep (Matrix.fromBlocks (1 : Matrix n n ℝ) (Δt • 1) A₂₁ A₂₂)
      (Matrix.fromRows (0 : Matrix n n ℝ) (Δt • 1))
      (Matrix.fromBlocks 0 0 0 Q₂₂) R P_mat = P_mat)
    {y : n → ℝ} (hy : y ≠ 0) (hA21 : A₂₁ *ᵥ y = 0) :
    ¬ P_mat.PosDef := by
  intro hP_pd
  let A := Matrix.fromBlocks (1 : Matrix n n ℝ) (Δt • 1) A₂₁ A₂₂
  let B := Matrix.fromRows (0 : Matrix n n ℝ) (Δt • (1 : Matrix n n ℝ))
  let Q := Matrix.fromBlocks (0 : Matrix n n ℝ) 0 0 Q₂₂
  let w₁ : n ⊕ n → ℝ := Sum.elim y 0
  let w₂ : n ⊕ n → ℝ := Sum.elim 0 y
  let w₃ : n ⊕ n → ℝ := Sum.elim 0 (A₂₂ *ᵥ y)
  have hw₁_ne : w₁ ≠ 0 := fun h ↦ hy (funext fun i ↦ congrFun h (Sum.inl i))
  have hAw₁ : A *ᵥ w₁ = w₁ := by simp [A, w₁, Matrix.fromBlocks_mulVec, hA21]
  have hQw₁ : Q *ᵥ w₁ = 0 := by simp [Q, w₁, Matrix.fromBlocks_mulVec]
  have hS_pos : (Matrix.lqrControlHessian B R P_mat).PosDef :=
    Matrix.posDef_lqrControlHessian B hR hP
  let K := Matrix.lqrGain A B R P_mat
  have hcomp := Matrix.lqr_step_completion_of_squares A B Q hR hP w₁ 0
  change w₁ ⬝ᵥ (Q *ᵥ w₁) + (0 : n → ℝ) ⬝ᵥ (R *ᵥ 0) +
      (A *ᵥ w₁ + B *ᵥ 0) ⬝ᵥ (P_mat *ᵥ (A *ᵥ w₁ + B *ᵥ 0)) =
    w₁ ⬝ᵥ (Matrix.riccatiStep A B Q R P_mat *ᵥ w₁) +
      (0 + K *ᵥ w₁) ⬝ᵥ (Matrix.lqrControlHessian B R P_mat *ᵥ (0 + K *ᵥ w₁)) at hcomp
  rw [hdare, hQw₁, hAw₁] at hcomp
  simp only [dotProduct_zero, Matrix.mulVec_zero, add_zero, zero_add] at hcomp
  have hquad_zero : (K *ᵥ w₁) ⬝ᵥ (Matrix.lqrControlHessian B R P_mat *ᵥ (K *ᵥ w₁)) = 0 := by
    linarith
  have hKw₁ : K *ᵥ w₁ = 0 := by
    have hSv : Matrix.lqrControlHessian B R P_mat *ᵥ (K *ᵥ w₁) = 0 :=
      hS_pos.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using hquad_zero)
    exact hS_pos.mulVec_injective (by simpa using hSv)
  have hBTPw₁ : Bᵀ *ᵥ (P_mat *ᵥ w₁) = 0 := by
    have h1 := congrArg (· *ᵥ w₁) (Matrix.lqrControlHessian_mul_lqrGain A B hS_pos.isUnit)
    change (Matrix.lqrControlHessian B R P_mat * K) *ᵥ w₁ = (Bᵀ * P_mat * A) *ᵥ w₁ at h1
    rw [← Matrix.mulVec_mulVec, hKw₁, Matrix.mulVec_zero, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAw₁] at h1
    exact h1.symm
  have hPw₁_inr : (P_mat *ᵥ w₁) ∘ Sum.inr = 0 := by
    rw [show Bᵀ = Matrix.fromCols (0 : Matrix n n ℝ) (Δt • 1) by
      simp [B, Matrix.transpose_fromRows], Matrix.fromCols_mulVec, Matrix.zero_mulVec, zero_add,
      Matrix.smul_mulVec, Matrix.one_mulVec] at hBTPw₁
    exact (smul_eq_zero.mp hBTPw₁).resolve_left hΔt
  have hPw₁_orth : ∀ u : n → ℝ, w₁ ⬝ᵥ (P_mat *ᵥ Sum.elim 0 u) = 0 := fun u ↦ by
    rw [hP.isHermitian.isSymm.dotProduct_mulVec_comm]
    simp [dotProduct, Fintype.sum_sum_type, show ∀ i, (P_mat *ᵥ w₁) (Sum.inr i) = 0 from
      fun i ↦ congrFun hPw₁_inr i]
  have hP₁ : 0 < w₁ ⬝ᵥ (P_mat *ᵥ w₁) := by
    simpa only [star_trivial] using hP_pd.dotProduct_mulVec_pos hw₁_ne
  let p₁₁ := w₁ ⬝ᵥ (P_mat *ᵥ w₁)
  let c₀ := y ⬝ᵥ (Q₂₂ *ᵥ y) + w₃ ⬝ᵥ (P_mat *ᵥ w₃) - w₂ ⬝ᵥ (P_mat *ᵥ w₂)
  have hle_all : ∀ t : ℝ, 0 ≤ (2 * Δt * p₁₁) * t + (Δt ^ 2 * p₁₁ + c₀) := fun t ↦ by
    let z := t • w₁ + w₂
    have hzP : z ⬝ᵥ (P_mat *ᵥ z) = t ^ 2 * p₁₁ + w₂ ⬝ᵥ (P_mat *ᵥ w₂) := by
      have hsym : w₂ ⬝ᵥ (P_mat *ᵥ w₁) = w₁ ⬝ᵥ (P_mat *ᵥ w₂) :=
        hP.isHermitian.isSymm.dotProduct_mulVec_comm
      have h0 : w₁ ⬝ᵥ (P_mat *ᵥ w₂) = 0 := hPw₁_orth y
      dsimp only [z, p₁₁]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
        add_dotProduct, smul_dotProduct, add_dotProduct, smul_dotProduct]
      simp only [smul_eq_mul, hsym, h0]
      ring
    have hzQ : z ⬝ᵥ (Q *ᵥ z) = y ⬝ᵥ (Q₂₂ *ᵥ y) := by
      have hQz : Q *ᵥ z = Sum.elim (0 : n → ℝ) (Q₂₂ *ᵥ y) := by
        rw [show z = t • w₁ + w₂ from rfl, Matrix.mulVec_add, Matrix.mulVec_smul, hQw₁, smul_zero,
          zero_add]
        simp [Q, w₂, Matrix.fromBlocks_mulVec]
      rw [hQz]
      simp [z, w₁, w₂, dotProduct, Fintype.sum_sum_type]
    have hAz : A *ᵥ z = (t + Δt) • w₁ + w₃ := by
      have hAw₂ : A *ᵥ w₂ = Δt • w₁ + w₃ := by
        ext (i | i) <;> simp [A, w₁, w₂, w₃, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec]
      rw [show z = t • w₁ + w₂ from rfl, Matrix.mulVec_add, Matrix.mulVec_smul, hAw₁, hAw₂,
        add_smul, add_assoc]
    have hAzP : (A *ᵥ z) ⬝ᵥ (P_mat *ᵥ (A *ᵥ z)) =
        (t + Δt) ^ 2 * p₁₁ + w₃ ⬝ᵥ (P_mat *ᵥ w₃) := by
      have hsym : w₃ ⬝ᵥ (P_mat *ᵥ w₁) = w₁ ⬝ᵥ (P_mat *ᵥ w₃) :=
        hP.isHermitian.isSymm.dotProduct_mulVec_comm
      have h0 : w₁ ⬝ᵥ (P_mat *ᵥ w₃) = 0 := hPw₁_orth (A₂₂ *ᵥ y)
      rw [hAz]
      dsimp only [p₁₁]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
        add_dotProduct, smul_dotProduct, add_dotProduct, smul_dotProduct]
      simp only [smul_eq_mul, hsym, h0]
      ring
    have hstep := Matrix.le_lqr_step_cost A B Q hR hP z 0
    change z ⬝ᵥ (Matrix.riccatiStep A B Q R P_mat *ᵥ z) ≤
      z ⬝ᵥ (Q *ᵥ z) + (0 : n → ℝ) ⬝ᵥ (R *ᵥ 0) +
        (A *ᵥ z + B *ᵥ 0) ⬝ᵥ (P_mat *ᵥ (A *ᵥ z + B *ᵥ 0)) at hstep
    rw [hdare, hzP, hzQ] at hstep
    simp only [Matrix.mulVec_zero, dotProduct_zero, add_zero] at hstep
    rw [hAzP] at hstep
    dsimp only [c₀]; linarith
  have ha_ne : 2 * Δt * p₁₁ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hΔt) hP₁.ne'
  have hbad := hle_all (-(Δt ^ 2 * p₁₁ + c₀ + 1) / (2 * Δt * p₁₁))
  rw [mul_div_cancel₀ _ ha_ne] at hbad
  linarith

/-- On `ℝ^{4d}` (`0 < d`), the second-order binary system with any velocity-only penalty
`Q = Matrix.fromBlocks 0 0 0 Q_v` admits **zero** stabilizing DARE solutions (`IsStabilizingDARE`).
-/
theorem binaryFull_not_isStabilizingDARE {d : ℕ} (hd : 0 < d)
    (P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (Δt : ℝ) (x x_star : Fin d → ℝ)
    (Q_v : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ)
    {R : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ} (hR : R.PosDef)
    (P_mat : Matrix ((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) ((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) ℝ) :
    ¬ Matrix.IsStabilizingDARE (binaryFullStateMat P Δt x x_star) (binaryFullControlMat Δt)
      (Matrix.fromBlocks 0 0 0 Q_v) R P_mat := by
  let e0 : Fin d → ℝ := fun i ↦ if i = ⟨0, hd⟩ then 1 else 0
  have he0 : pairVec e0 e0 ≠ 0 := fun h ↦ by
    have h0 := congrFun h (0, ⟨0, hd⟩); simp [e0] at h0
  rw [binaryFullStateMat_eq_fromBlocks]
  exact fromBlocks_not_isStabilizingDARE (Δt • 1) 0 (1 + Δt • binaryInteractionBlock P x x_star)
    (binaryFullControlMat Δt) Q_v hR he0 (Matrix.zero_mulVec _) P_mat

/-- On `ℝ^{4d}` (`0 < d`, `Δt ≠ 0`), no positive-semidefinite fixed point of the algebraic DSDRE
with velocity-only penalty `Q = Matrix.fromBlocks 0 0 0 Q_v` can be positive definite (`PosDef`). -/
theorem binaryFull_not_posDef_of_riccatiStep {d : ℕ} (hd : 0 < d)
    (P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) {Δt : ℝ} (hΔt : Δt ≠ 0) (x x_star : Fin d → ℝ)
    (Q_v : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ)
    {R : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ} (hR : R.PosDef)
    {P_mat : Matrix ((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) ((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) ℝ}
    (hP : P_mat.PosSemidef)
    (hdare : Matrix.riccatiStep (binaryFullStateMat P Δt x x_star) (binaryFullControlMat Δt)
      (Matrix.fromBlocks 0 0 0 Q_v) R P_mat = P_mat) :
    ¬ P_mat.PosDef := by
  let e0 : Fin d → ℝ := fun i ↦ if i = ⟨0, hd⟩ then 1 else 0
  have he0 : pairVec e0 e0 ≠ 0 := fun h ↦ by
    have h0 := congrFun h (0, ⟨0, hd⟩); simp [e0] at h0
  rw [binaryFullStateMat_eq_fromBlocks, binaryFullControlMat_eq_fromRows] at hdare
  exact fromBlocks_not_posDef_of_riccatiStep hΔt 0 (1 + Δt • binaryInteractionBlock P x x_star)
    Q_v hR hP hdare he0 (Matrix.zero_mulVec _)

/-- Even on the reduced `2d` velocity subsystem, the consensus penalty `(1/2) • (1 - M)` admits
**zero** `Matrix.IsStabilizingDARE` solutions because synchronized velocities `(e₀, e₀)` are
unpenalized fixed modes. -/
theorem binaryVelocity_consensus_not_isStabilizingDARE {d : ℕ} (hd : 0 < d)
    (P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (Δt : ℝ) (x x_star : Fin d → ℝ)
    {R : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ} (hR : R.PosDef)
    (P_v : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) :
    ¬ Matrix.IsStabilizingDARE (1 + Δt • binaryInteractionBlock P x x_star)
      (Δt • (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ))
      ((1 / 2 : ℝ) • (1 - pairAvgProjMat d)) R P_v := by
  let e0 : Fin d → ℝ := fun i ↦ if i = ⟨0, hd⟩ then 1 else 0
  let z : Fin 2 × Fin d → ℝ := pairVec e0 e0
  have hz : z ≠ 0 := fun h ↦ by have h0 := congrFun h (0, ⟨0, hd⟩); simp [z, e0] at h0
  have hAz : (1 + Δt • binaryInteractionBlock P x x_star) *ᵥ z = z := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      binaryInteractionBlock_mulVec_pairVec]
    ext ⟨a, i⟩; fin_cases a <;> simp [z]
  have hQz : ((1 / 2 : ℝ) • (1 - pairAvgProjMat d)) *ᵥ z = 0 := by
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    ext ⟨a, i⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      pairAvgProjMat_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      z, pairVec_zero, pairVec_one, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    fin_cases a <;> simp <;> ring
  exact no_isStabilizingDARE_of_fixed_zeroCost hR hz hAz hQz P_v

end NonStabilizableAndNonPosDef

/-! ### 2. Closed-Form Consensus DARE Solution, Geometric Contraction, and Optimality -/

section ConsensusDARE

/-- Scalar positive Riccati fixed point `π` on the velocity-difference eigenspace for kernel value
`p`, step size `Δt ≠ 0`, and control weight `γ > 0`. -/
noncomputable def consensusRiccatiScalar (p Δt γ : ℝ) : ℝ :=
  let a := 1 - 2 * Δt * p
  let c := γ * (1 - a ^ 2) - Δt ^ 2
  (-c + Real.sqrt (c ^ 2 + 4 * γ * Δt ^ 2)) / (4 * Δt ^ 2)
theorem consensusRiccatiScalar_def :
    consensusRiccatiScalar = fun p Δt γ : ℝ ↦
      let a := 1 - 2 * Δt * p
      let c := γ * (1 - a ^ 2) - Δt ^ 2
      (-c + Real.sqrt (c ^ 2 + 4 * γ * Δt ^ 2)) / (4 * Δt ^ 2) := rfl
@[simp, grind =] lemma consensusRiccatiScalar_apply (p Δt γ : ℝ) :
    consensusRiccatiScalar p Δt γ =
      let a := 1 - 2 * Δt * p
      let c := γ * (1 - a ^ 2) - Δt ^ 2
      (-c + Real.sqrt (c ^ 2 + 4 * γ * Δt ^ 2)) / (4 * Δt ^ 2) := rfl

theorem consensusRiccatiScalar_pos {p Δt γ : ℝ} (hΔt : Δt ≠ 0) (hγ : 0 < γ) :
    0 < consensusRiccatiScalar p Δt γ := by
  dsimp only [consensusRiccatiScalar]
  set a := 1 - 2 * Δt * p
  set c := γ * (1 - a ^ 2) - Δt ^ 2
  have hdt2 : 0 < Δt ^ 2 := sq_pos_of_ne_zero hΔt
  have hlt : c ^ 2 < c ^ 2 + 4 * γ * Δt ^ 2 := by nlinarith
  have hsqrt : |c| < Real.sqrt (c ^ 2 + 4 * γ * Δt ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  have hnum : 0 < -c + Real.sqrt (c ^ 2 + 4 * γ * Δt ^ 2) := by
    linarith [neg_le_abs c, le_abs_self c]
  exact div_pos hnum (by positivity)

theorem half_le_consensusRiccatiScalar {p Δt γ : ℝ} (hΔt : Δt ≠ 0) (hγ : 0 < γ) :
    1 / 2 ≤ consensusRiccatiScalar p Δt γ := by
  dsimp only [consensusRiccatiScalar]
  set a := 1 - 2 * Δt * p
  set c := γ * (1 - a ^ 2) - Δt ^ 2
  have hdt2 : 0 < Δt ^ 2 := sq_pos_of_ne_zero hΔt
  have hbd : c + 2 * Δt ^ 2 ≤ Real.sqrt (c ^ 2 + 4 * γ * Δt ^ 2) := by
    by_cases hsign : c + 2 * Δt ^ 2 ≤ 0
    · exact hsign.trans (Real.sqrt_nonneg _)
    · push Not at hsign
      rw [← Real.sqrt_sq hsign.le]
      refine Real.sqrt_le_sqrt ?_
      have h0 : 0 ≤ 4 * Δt ^ 2 * (γ * a ^ 2) := by positivity
      have hid : (c + 2 * Δt ^ 2) ^ 2 + 4 * Δt ^ 2 * (γ * a ^ 2) = c ^ 2 + 4 * γ * Δt ^ 2 := by
        dsimp only [c]; ring
      linarith
  rw [le_div_iff₀ (by positivity)]; linarith

/-- Scalar algebraic Riccati fixed-point equation satisfied by `consensusRiccatiScalar`. -/
theorem consensusRiccatiScalar_riccati {p Δt γ : ℝ} (hΔt : Δt ≠ 0) (hγ : 0 < γ) :
    let π := consensusRiccatiScalar p Δt γ
    let a := 1 - 2 * Δt * p
    1 / 2 + a ^ 2 * (γ / 2) * π / (γ / 2 + Δt ^ 2 * π) = π := by
  intro π a
  set c := γ * (1 - a ^ 2) - Δt ^ 2
  have hdt2 : 0 < Δt ^ 2 := sq_pos_of_ne_zero hΔt
  have h4dt : 4 * Δt ^ 2 ≠ 0 := by positivity
  have hpi_pos : 0 < π := consensusRiccatiScalar_pos hΔt hγ
  have hden : γ / 2 + Δt ^ 2 * π ≠ 0 := by positivity
  have hsq : Real.sqrt (c ^ 2 + 4 * γ * Δt ^ 2) ^ 2 = c ^ 2 + 4 * γ * Δt ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hpi_def : 4 * Δt ^ 2 * π + c = Real.sqrt (c ^ 2 + 4 * γ * Δt ^ 2) := by
    dsimp only [π, consensusRiccatiScalar]
    rw [mul_div_cancel₀ _ h4dt]; ring
  have hquad : 2 * Δt ^ 2 * π ^ 2 + c * π - γ / 2 = 0 := by
    have hsq2 : (4 * Δt ^ 2 * π + c) ^ 2 = c ^ 2 + 4 * γ * Δt ^ 2 := by rw [hpi_def, hsq]
    have hmul : 8 * Δt ^ 2 * (2 * Δt ^ 2 * π ^ 2 + c * π - γ / 2) =
        (4 * Δt ^ 2 * π + c) ^ 2 - (c ^ 2 + 4 * γ * Δt ^ 2) := by ring
    rw [hsq2, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  have hclear : (1 / 2 : ℝ) * (γ / 2 + Δt ^ 2 * π) + a ^ 2 * (γ / 2) * π =
      π * (γ / 2 + Δt ^ 2 * π) := by
    dsimp only [c] at hquad; linarith
  field_simp [hden]; linarith

/-- Uniqueness of the nonnegative scalar fixed point `consensusRiccatiScalar`. -/
theorem consensusRiccatiScalar_unique {p Δt γ π : ℝ} (hΔt : Δt ≠ 0) (hγ : 0 < γ) (hπ : 0 ≤ π)
    (heq : 1 / 2 + (1 - 2 * Δt * p) ^ 2 * (γ / 2) * π / (γ / 2 + Δt ^ 2 * π) = π) :
    π = consensusRiccatiScalar p Δt γ := by
  set a := 1 - 2 * Δt * p
  set c := γ * (1 - a ^ 2) - Δt ^ 2
  have hdt2 : 0 < Δt ^ 2 := sq_pos_of_ne_zero hΔt
  have hden : γ / 2 + Δt ^ 2 * π ≠ 0 := by positivity
  have hclear : (1 / 2 : ℝ) * (γ / 2 + Δt ^ 2 * π) + a ^ 2 * (γ / 2) * π =
      π * (γ / 2 + Δt ^ 2 * π) := by
    have := congrArg (· * (γ / 2 + Δt ^ 2 * π)) heq
    rw [add_mul, div_mul_cancel₀ _ hden] at this; exact this
  have hquad : 2 * Δt ^ 2 * π ^ 2 + c * π - γ / 2 = 0 := by
    dsimp only [c]; linarith
  have hsum : (4 * Δt ^ 2 * π + c) ^ 2 = c ^ 2 + 4 * γ * Δt ^ 2 := by
    linear_combination 8 * Δt ^ 2 * hquad
  have h4pos : 0 ≤ 4 * Δt ^ 2 * π + c := by
    by_contra hlt; push Not at hlt
    have hterm : 0 ≤ 4 * Δt ^ 2 * π := by positivity
    have hq : (4 * Δt ^ 2 * π + c) ^ 2 ≤ c ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_neg hlt, abs_of_neg (by linarith)]; linarith)
    nlinarith
  have hsqrt : 4 * Δt ^ 2 * π + c = Real.sqrt (c ^ 2 + 4 * γ * Δt ^ 2) := by
    rw [← hsum, Real.sqrt_sq h4pos]
  have h4dt : 4 * Δt ^ 2 ≠ 0 := by positivity
  dsimp only [consensusRiccatiScalar]
  rw [eq_div_iff h4dt]; linarith

/-- Reduced `2d` consensus DARE fixed point `consensusRiccatiScalar • (1 - M)`. -/
noncomputable def consensusBinaryVelSol (p Δt γ : ℝ) (d : ℕ) :
    Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ :=
  consensusRiccatiScalar p Δt γ • (1 - pairAvgProjMat d)
theorem consensusBinaryVelSol_def (p Δt γ : ℝ) (d : ℕ) :
    consensusBinaryVelSol p Δt γ d = consensusRiccatiScalar p Δt γ • (1 - pairAvgProjMat d) := rfl
@[simp, grind =] lemma consensusBinaryVelSol_apply (p Δt γ : ℝ) (d : ℕ) (i j : Fin 2 × Fin d) :
    consensusBinaryVelSol p Δt γ d i j =
      consensusRiccatiScalar p Δt γ * (1 - pairAvgProjMat d) i j := rfl

/-- Lifted `4d` positive-semidefinite consensus algebraic DSDRE solution
`Matrix.fromBlocks 0 0 0 (consensusBinaryVelSol p Δt γ d)`. -/
noncomputable def consensusBinaryRiccatiSol (p Δt γ : ℝ) (d : ℕ) :
    Matrix ((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) ((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) ℝ :=
  Matrix.fromBlocks 0 0 0 (consensusBinaryVelSol p Δt γ d)
theorem consensusBinaryRiccatiSol_def (p Δt γ : ℝ) (d : ℕ) :
    consensusBinaryRiccatiSol p Δt γ d =
      Matrix.fromBlocks 0 0 0 (consensusBinaryVelSol p Δt γ d) := rfl
@[simp, grind =] lemma consensusBinaryRiccatiSol_apply (p Δt γ : ℝ) (d : ℕ)
    (i j : (Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) :
    consensusBinaryRiccatiSol p Δt γ d i j =
      Matrix.fromBlocks (0 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) 0 0
        (consensusBinaryVelSol p Δt γ d) i j := rfl

/-- Closed-loop contraction factor on `v - v_*` under the consensus DSDRE feedback law. -/
noncomputable def consensusClosedLoopCoeff (p Δt γ : ℝ) : ℝ :=
  (1 - 2 * Δt * p) * (γ / 2) / (γ / 2 + Δt ^ 2 * consensusRiccatiScalar p Δt γ)
theorem consensusClosedLoopCoeff_def :
    consensusClosedLoopCoeff = fun p Δt γ : ℝ ↦
      (1 - 2 * Δt * p) * (γ / 2) / (γ / 2 + Δt ^ 2 * consensusRiccatiScalar p Δt γ) := rfl
@[simp, grind =] lemma consensusClosedLoopCoeff_apply (p Δt γ : ℝ) :
    consensusClosedLoopCoeff p Δt γ =
      (1 - 2 * Δt * p) * (γ / 2) / (γ / 2 + Δt ^ 2 * consensusRiccatiScalar p Δt γ) := rfl

theorem consensusClosedLoopCoeff_sq_le {p Δt γ : ℝ} (hΔt : Δt ≠ 0) (hγ : 0 < γ) :
    consensusClosedLoopCoeff p Δt γ ^ 2 ≤ γ / (γ + Δt ^ 2) := by
  set π := consensusRiccatiScalar p Δt γ
  set a := 1 - 2 * Δt * p
  have hpi_ge := half_le_consensusRiccatiScalar (p := p) hΔt hγ
  have hdt2 : 0 < Δt ^ 2 := sq_pos_of_ne_zero hΔt
  have hden_pos : 0 < γ / 2 + Δt ^ 2 * π := by positivity
  have hricc := consensusRiccatiScalar_riccati (p := p) hΔt hγ
  change 1 / 2 + a ^ 2 * (γ / 2) * π / (γ / 2 + Δt ^ 2 * π) = π at hricc
  have h1 : a ^ 2 * (γ / 2) / (γ / 2 + Δt ^ 2 * π) = (π - 1 / 2) / π := by
    have hpi_ne : π ≠ 0 := by linarith
    field_simp [hden_pos.ne', hpi_ne] at hricc ⊢
    linarith
  have hf1 : a ^ 2 * (γ / 2) / (γ / 2 + Δt ^ 2 * π) ≤ 1 := by
    rw [h1, div_le_one (by linarith)]; linarith
  have hf2 : (γ / 2) / (γ / 2 + Δt ^ 2 * π) ≤ γ / (γ + Δt ^ 2) := by
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hpi_ge hdt2.le]
  calc consensusClosedLoopCoeff p Δt γ ^ 2
      = (a ^ 2 * (γ / 2) / (γ / 2 + Δt ^ 2 * π)) * ((γ / 2) / (γ / 2 + Δt ^ 2 * π)) := by
        dsimp only [consensusClosedLoopCoeff, a, π]; ring
    _ ≤ 1 * (γ / (γ + Δt ^ 2)) := mul_le_mul hf1 hf2 (by positivity) zero_le_one
    _ = γ / (γ + Δt ^ 2) := one_mul _

theorem abs_consensusClosedLoopCoeff_lt_one {p Δt γ : ℝ} (hΔt : Δt ≠ 0) (hγ : 0 < γ) :
    |consensusClosedLoopCoeff p Δt γ| < 1 := by
  have hdt2 : 0 < Δt ^ 2 := sq_pos_of_ne_zero hΔt
  have hlt : γ / (γ + Δt ^ 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
  exact (sq_lt_one_iff_abs_lt_one _).mp ((consensusClosedLoopCoeff_sq_le hΔt hγ).trans_lt hlt)

private lemma lqrControlHessian_consensusVel {d : ℕ} (Δt γ π : ℝ) :
    Matrix.lqrControlHessian (Δt • (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ))
        ((γ / 2 : ℝ) • 1) (π • (1 - pairAvgProjMat d)) =
      (γ / 2 : ℝ) • 1 + (Δt ^ 2 * π) • (1 - pairAvgProjMat d) := by
  rw [Matrix.lqrControlHessian_def, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_one, smul_smul, smul_smul]
  congr 2; ring

/-- Closed-form LQR gain on the consensus velocity eigenspace. -/
theorem lqrGain_consensusVel_smul {d : ℕ} {P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {x x_star : Fin d → ℝ} (hP : P x x_star = P x_star x) {Δt γ π : ℝ} (hγ : 0 < γ)
    (hπ : 0 ≤ π) :
    Matrix.lqrGain (1 + Δt • binaryInteractionBlock P x x_star)
        (Δt • (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ)) ((γ / 2 : ℝ) • 1)
        (π • (1 - pairAvgProjMat d)) =
      ((Δt * (1 - 2 * Δt * P x x_star) * π) / (γ / 2 + Δt ^ 2 * π)) •
        (1 - pairAvgProjMat d) := by
  have hr : γ / 2 ≠ 0 := by linarith
  have hrk : γ / 2 + Δt ^ 2 * π ≠ 0 := by positivity
  rw [Matrix.lqrGain_def, lqrControlHessian_consensusVel,
    inv_add_smul_one_sub_pairAvgProjMat d hr hrk]
  have hBTP : (Δt • (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ))ᵀ *
      (π • (1 - pairAvgProjMat d)) *
      (1 + Δt • binaryInteractionBlock P x x_star) =
      (0 : ℝ) • 1 + (Δt * (1 - 2 * Δt * P x x_star) * π) • (1 - pairAvgProjMat d) := by
    rw [binaryInteractionBlock_symm_eq_smul hP, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, Matrix.one_mul, smul_smul,
      show (Δt * π) • (1 - pairAvgProjMat d) =
        (0 : ℝ) • (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) +
          (Δt * π) • (1 - pairAvgProjMat d) by simp,
      show (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) +
        Δt • ((-2 * P x x_star) • (1 - pairAvgProjMat d)) =
        (1 : ℝ) • 1 + (-2 * Δt * P x x_star) • (1 - pairAvgProjMat d) by
        rw [one_smul, smul_smul]; congr 2; ring,
      affine_one_sub_pairAvgProjMat_mul_affine]
    simp only [zero_mul, zero_add]
    congr 2; ring
  rw [hBTP, affine_one_sub_pairAvgProjMat_mul_affine]
  simp only [mul_zero, zero_smul, zero_add, add_zero]
  congr 1; field_simp [hr, hrk]; ring

/-- Closed-form action of `Matrix.riccatiStep` on the consensus eigenspace `π • (1 - M)`. -/
theorem riccatiStep_consensusVel_smul {d : ℕ} {P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {x x_star : Fin d → ℝ} (hP : P x x_star = P x_star x) {Δt γ π : ℝ} (hγ : 0 < γ)
    (hπ : 0 ≤ π) :
    Matrix.riccatiStep (1 + Δt • binaryInteractionBlock P x x_star)
        (Δt • (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ))
        ((1 / 2 : ℝ) • (1 - pairAvgProjMat d)) ((γ / 2 : ℝ) • 1)
        (π • (1 - pairAvgProjMat d)) =
      (1 / 2 + (1 - 2 * Δt * P x x_star) ^ 2 * (γ / 2) * π / (γ / 2 + Δt ^ 2 * π)) •
        (1 - pairAvgProjMat d) := by
  let A := (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) + Δt • binaryInteractionBlock P x x_star
  let B : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ := Δt • 1
  let R : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ := (γ / 2) • 1
  let P_v := π • (1 - pairAvgProjMat d)
  let k := (Δt * (1 - 2 * Δt * P x x_star) * π) / (γ / 2 + Δt ^ 2 * π)
  have hK : Matrix.lqrGain A B R P_v = k • (1 - pairAvgProjMat d) :=
    lqrGain_consensusVel_smul hP hγ hπ
  have hABK : A - B * Matrix.lqrGain A B R P_v =
      (1 : ℝ) • 1 + (-2 * Δt * P x x_star - Δt * k) • (1 - pairAvgProjMat d) := by
    rw [hK]
    dsimp only [A, B]
    rw [binaryInteractionBlock_symm_eq_smul hP, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      one_smul, smul_smul, smul_smul, add_sub_assoc, ← sub_smul]
    congr 2; ring
  have hABK_symm : (A - B * Matrix.lqrGain A B R P_v).IsSymm := by
    rw [hABK]; exact ((Matrix.isSymm_one).smul 1).add ((one_sub_pairAvgProjMat_isSymm d).smul _)
  have hKTK : (Matrix.lqrGain A B R P_v)ᵀ * R * Matrix.lqrGain A B R P_v =
      ((γ / 2) * k ^ 2) • (1 - pairAvgProjMat d) := by
    rw [hK, Matrix.transpose_smul, (one_sub_pairAvgProjMat_isSymm d).eq]
    rw [show k • (1 - pairAvgProjMat d) = (0 : ℝ) • 1 + k • (1 - pairAvgProjMat d) by simp,
      show R = (γ / 2 : ℝ) • 1 + (0 : ℝ) • (1 - pairAvgProjMat d) by simp [R],
      affine_one_sub_pairAvgProjMat_mul_affine, affine_one_sub_pairAvgProjMat_mul_affine]
    simp only [zero_mul, mul_zero, zero_smul, zero_add, add_zero]
    congr 1; ring
  have hABKP : (A - B * Matrix.lqrGain A B R P_v)ᵀ * P_v * (A - B * Matrix.lqrGain A B R P_v) =
      ((1 - 2 * Δt * P x x_star - Δt * k) ^ 2 * π) • (1 - pairAvgProjMat d) := by
    rw [hABK_symm.eq, hABK,
      show P_v = (0 : ℝ) • 1 + π • (1 - pairAvgProjMat d) by simp [P_v],
      affine_one_sub_pairAvgProjMat_mul_affine, affine_one_sub_pairAvgProjMat_mul_affine]
    simp only [mul_zero, zero_mul, zero_smul, zero_add, add_zero]
    congr 1; ring
  rw [Matrix.riccatiStep_eq_joseph A B ((posSemidef_consensusQMat d).smul (by norm_num))
    (Matrix.PosDef.one.smul (by linarith)) ((posSemidef_consensusQMat d).smul hπ), hKTK, hABKP]
  change (1 / 2 : ℝ) • (1 - pairAvgProjMat d) + ((γ / 2) * k ^ 2) • (1 - pairAvgProjMat d) +
    ((1 - 2 * Δt * P x x_star - Δt * k) ^ 2 * π) • (1 - pairAvgProjMat d) = _
  rw [← add_smul, ← add_smul]
  congr 1
  have hden : γ / 2 + Δt ^ 2 * π ≠ 0 := by positivity
  dsimp only [k]; field_simp [hden]; ring

/-- On the consensus eigenspace, `sdreFeedback` is zero-sum (`u + u_* = 0`) and depends only on
`v - v_*`. -/
theorem sdreFeedback_binaryFull_consensus_eq {d : ℕ} {P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {x x_star : Fin d → ℝ} (hP : P x x_star = P x_star x) {Δt γ : ℝ} (hγ : 0 < γ)
    {π : ℝ} (hπ : 0 ≤ π) (x_cur x_star_cur v v_star : Fin d → ℝ) :
    let A := binaryFullStateMat P Δt x x_star
    let B := binaryFullControlMat (d := d) Δt
    let R := ((γ / 2 : ℝ) • (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ))
    let P_mat := Matrix.fromBlocks 0 0 0 (π • (1 - pairAvgProjMat d))
    let k := (Δt * (1 - 2 * Δt * P x x_star) * π) / (γ / 2 + Δt ^ 2 * π)
    let u := sdreFeedback (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_mat)
      (Sum.elim (pairVec x_cur x_star_cur) (pairVec v v_star))
    u = (-(k / 2)) • pairVec (fun i ↦ v i - v_star i) (fun i ↦ v_star i - v i) ∧
      (∀ i, u (0, i) + u (1, i) = 0) := by
  intro A B R P_mat k u
  have hgain_v : Matrix.lqrGain (1 + Δt • binaryInteractionBlock P x x_star)
      (Δt • (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ)) R (π • (1 - pairAvgProjMat d)) =
      k • (1 - pairAvgProjMat d) :=
    lqrGain_consensusVel_smul hP hγ hπ
  have hu : u = -(k • ((1 - pairAvgProjMat d) *ᵥ pairVec v v_star)) := by
    dsimp only [u, sdreFeedback_apply, sdreGain_apply, P_mat, A, B]
    rw [lqrGain_binaryFull_eq_fromCols, Matrix.fromCols_mulVec, Matrix.zero_mulVec, zero_add,
      hgain_v, Matrix.smul_mulVec]
    rfl
  rw [hu, one_sub_pairAvgProjMat_mulVec_pairVec]
  refine ⟨by ext ⟨a, i⟩; fin_cases a <;> simp [smul_eq_mul] <;> ring, fun i ↦ ?_⟩
  simp [smul_eq_mul]; ring

/-- One step of `alg1Step` under the consensus ansatz preserves mean velocity and scales
`v - v_*` by `rho = (1 - 2 Δt P) (γ / 2) / (γ / 2 + Δt^2 π)`. -/
theorem alg1Step_binaryFull_consensus_vel {d : ℕ} {P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {x x_star : Fin d → ℝ} (hP : P x x_star = P x_star x) {Δt γ : ℝ} (hγ : 0 < γ)
    {π : ℝ} (hπ : 0 ≤ π) (x_cur x_star_cur v v_star : Fin d → ℝ) :
    let A := binaryFullStateMat P Δt x x_star
    let B := binaryFullControlMat (d := d) Δt
    let R := ((γ / 2 : ℝ) • (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ))
    let P_mat := Matrix.fromBlocks 0 0 0 (π • (1 - pairAvgProjMat d))
    let s := Sum.elim (pairVec x_cur x_star_cur) (pairVec v v_star)
    let s' := alg1Step (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_mat) s
    let v' : Fin d → ℝ := fun i ↦ s' (Sum.inr (0, i))
    let v_star' : Fin d → ℝ := fun i ↦ s' (Sum.inr (1, i))
    let rho := (1 - 2 * Δt * P x x_star) * (γ / 2) / (γ / 2 + Δt ^ 2 * π)
    (∀ i, v' i + v_star' i = v i + v_star i) ∧
      (∀ i, v' i - v_star' i = rho * (v i - v_star i)) ∧
      s' = Sum.elim
        (pairVec (fun i ↦ x_cur i + Δt * v i) (fun i ↦ x_star_cur i + Δt * v_star i))
        (pairVec v' v_star') := by
  intro A B R P_mat s s' v' v_star' rho
  obtain ⟨hu, hzero⟩ := sdreFeedback_binaryFull_consensus_eq hP hγ hπ x_cur x_star_cur v v_star
  set u := sdreFeedback (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_mat) s
  have hmul : s' = Sum.elim
      (pairVec (fun i ↦ x_cur i + Δt * v i) (fun i ↦ x_star_cur i + Δt * v_star i))
      (pairVec
        (fun i ↦ v i + Δt * (P x x_star * (v_star i - v i) + u (0, i)))
        (fun i ↦ v_star i + Δt * (P x_star x * (v i - v_star i) + u (1, i)))) := by
    have hu_pair : u = pairVec (fun i ↦ u (0, i)) (fun i ↦ u (1, i)) := by
      ext ⟨a, i⟩; fin_cases a <;> rfl
    change A *ᵥ s + B *ᵥ u = _
    dsimp only [A, B, s]
    rw [binaryFullStateMat_eq_fromBlocks, binaryFullControlMat_eq_fromRows,
      Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec]
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.zero_mulVec, zero_add, binaryInteractionBlock_mulVec_pairVec]
    conv_lhs => rw [hu_pair]
    ext (⟨a, i⟩ | ⟨a, i⟩) <;> (fin_cases a <;>
      simp [pairVec_zero, pairVec_one, smul_eq_mul] <;> ring)
  have hv' : v' = fun i ↦ v i + Δt * (P x x_star * (v_star i - v i) + u (0, i)) := by
    ext i; dsimp only [v']; rw [hmul]; simp
  have hv_star' : v_star' =
      fun i ↦ v_star i + Δt * (P x_star x * (v i - v_star i) + u (1, i)) := by
    ext i; dsimp only [v_star']; rw [hmul]; simp
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, by rw [hmul, ← hv', ← hv_star']⟩
  · rw [hv', hv_star', ← hP]; linear_combination Δt * hzero i
  · have hu0 : u (0, i) = -(((Δt * (1 - 2 * Δt * P x x_star) * π) / (γ / 2 + Δt ^ 2 * π)) / 2) *
        (v i - v_star i) := by
      have h0 := congrFun hu (0, i); simpa [smul_eq_mul] using h0
    have hu1 : u (1, i) = -(((Δt * (1 - 2 * Δt * P x x_star) * π) / (γ / 2 + Δt ^ 2 * π)) / 2) *
        (v_star i - v i) := by
      have h1 := congrFun hu (1, i); simpa [smul_eq_mul] using h1
    have hden : γ / 2 + Δt ^ 2 * π ≠ 0 := by positivity
    rw [hv', hv_star', ← hP]
    dsimp only [rho]
    rw [hu0, hu1]
    field_simp [hden]; ring

theorem posSemidef_consensusBinaryRiccatiSol {p Δt γ : ℝ} (hΔt : Δt ≠ 0) (hγ : 0 < γ) (d : ℕ) :
    (consensusBinaryRiccatiSol p Δt γ d).PosSemidef :=
  posSemidef_fromBlocks_zero_left
    ((posSemidef_consensusQMat d).smul (consensusRiccatiScalar_pos hΔt hγ).le)

/-- General existence of a positive-semidefinite fixed point of `Matrix.riccatiStep` for any
controllable pair `(A, B)`, `Q.PosSemidef`, and `R.PosDef` via `Matrix.loewnerLim`. -/
theorem exists_loewnerLim_riccatiStep_of_isControllable {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hctrl : Matrix.IsControllable A B) :
    let Pstar := Matrix.loewnerLim (Matrix.riccatiIter A B Q R 0)
    Pstar.PosSemidef ∧ Matrix.riccatiStep A B Q R Pstar = Pstar :=
  Matrix.riccatiStep_loewnerLim_riccatiIter hQ hR hctrl.isStabilizable

/-- **Consensus DARE fixed-point, contraction, and infinite-horizon optimality theorem**:
for any `P x x_* = P x_* x`, `Δt ≠ 0`, `γ > 0`, and initial state `(x, x_*, v₀, v_{*0})`,
`consensusBinaryRiccatiSol` solves `riccatiStep`, conserves mean velocity, contracts `v_k - v_{*k}`
geometrically at rate `|consensusClosedLoopCoeff| < 1`, and uniquely minimizes `infHorizonQuadCost`
among all summable consensus-stabilizing controls. -/
theorem binaryFull_consensus_optimal {d : ℕ} {P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {x x_star : Fin d → ℝ} (hP : P x x_star = P x_star x) {Δt γ : ℝ} (hΔt : Δt ≠ 0)
    (hγ : 0 < γ) (v₀ v_star₀ : Fin d → ℝ) :
    let A := binaryFullStateMat P Δt x x_star
    let B := binaryFullControlMat (d := d) Δt
    let Q := Matrix.fromBlocks (0 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) 0 0
      ((1 / 2 : ℝ) • (1 - pairAvgProjMat d))
    let R := ((γ / 2 : ℝ) • (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ))
    let P_sol := consensusBinaryRiccatiSol (P x x_star) Δt γ d
    let s₀ := Sum.elim (pairVec x x_star) (pairVec v₀ v_star₀)
    let uStar : ℕ → Fin 2 × Fin d → ℝ := fun k ↦
      sdreFeedback (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol)
        (alg1Rollout (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol) s₀ k)
    let rollStar := controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ uStar
    let diffStar := fun k : ℕ ↦ fun i : Fin d ↦
      rollStar k (Sum.inr (0, i)) - rollStar k (Sum.inr (1, i))
    P_sol.PosSemidef ∧
      Matrix.riccatiStep A B Q R P_sol = P_sol ∧
      lqrValueAnsatz P_sol s₀ =
        (consensusRiccatiScalar (P x x_star) Δt γ / 2) * ∑ i : Fin d, (v₀ i - v_star₀ i) ^ 2 ∧
      (∀ k i, rollStar k (Sum.inr (0, i)) + rollStar k (Sum.inr (1, i)) =
        v₀ i + v_star₀ i) ∧
      (∀ k i, diffStar k i =
        consensusClosedLoopCoeff (P x x_star) Δt γ ^ k * (v₀ i - v_star₀ i)) ∧
      Tendsto diffStar atTop (𝓝 0) ∧
      Summable (fun k ↦ infHorizonQuadStageCost Q R (rollStar k) (uStar k)) ∧
      infHorizonQuadCost (fun z ↦ A *ᵥ z) (fun _ ↦ B) Q R s₀ uStar = lqrValueAnsatz P_sol s₀ ∧
      ∀ u : ℕ → Fin 2 × Fin d → ℝ,
        Tendsto (fun k : ℕ ↦ fun i : Fin d ↦
          controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u k (Sum.inr (0, i)) -
          controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u k (Sum.inr (1, i)))
          atTop (𝓝 0) →
        Summable (fun k ↦ infHorizonQuadStageCost Q R
          (controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u k) (u k)) →
        lqrValueAnsatz P_sol s₀ ≤
          infHorizonQuadCost (fun z ↦ A *ᵥ z) (fun _ ↦ B) Q R s₀ u ∧
        (infHorizonQuadCost (fun z ↦ A *ᵥ z) (fun _ ↦ B) Q R s₀ u = lqrValueAnsatz P_sol s₀ ↔
          ∀ k : ℕ, u k = -(Matrix.lqrGain A B R P_sol *ᵥ
            controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u k)) := by
  intro A B Q R P_sol s₀ uStar rollStar diffStar
  have hQ_psd : Q.PosSemidef :=
    posSemidef_fromBlocks_zero_left ((posSemidef_consensusQMat d).smul (by norm_num))
  have hR_pd : R.PosDef := Matrix.PosDef.one.smul (by linarith)
  have hP_psd : P_sol.PosSemidef := posSemidef_consensusBinaryRiccatiSol hΔt hγ d
  have hdare : Matrix.riccatiStep A B Q R P_sol = P_sol := by
    rw [show P_sol = consensusBinaryRiccatiSol (P x x_star) Δt γ d from rfl,
      consensusBinaryRiccatiSol, consensusBinaryVelSol, riccatiStep_binaryFull_eq_fromBlocks,
      riccatiStep_consensusVel_smul hP hγ (consensusRiccatiScalar_pos hΔt hγ).le,
      consensusRiccatiScalar_riccati hΔt hγ]
  have hval : ∀ z : (Fin 2 × Fin d) ⊕ (Fin 2 × Fin d) → ℝ,
      lqrValueAnsatz P_sol z =
        (consensusRiccatiScalar (P x x_star) Δt γ / 2) *
          ∑ i : Fin d, (z (Sum.inr (0, i)) - z (Sum.inr (1, i))) ^ 2 := fun z ↦ by
    rw [lqrValueAnsatz_apply]
    change z ⬝ᵥ (Matrix.fromBlocks 0 0 0 (consensusBinaryVelSol (P x x_star) Δt γ d) *ᵥ z) = _
    rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
      Matrix.dotProduct_block]
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, dotProduct_zero, zero_add]
    change (z ∘ Sum.inr) ⬝ᵥ
        ((consensusRiccatiScalar (P x x_star) Δt γ • (1 - pairAvgProjMat d)) *ᵥ
          (z ∘ Sum.inr)) = _
    rw [Matrix.smul_mulVec, dotProduct_smul, dotProduct_one_sub_pairAvgProjMat, smul_eq_mul]
    simp only [Function.comp_apply]; ring
  have hval0 : lqrValueAnsatz P_sol s₀ =
      (consensusRiccatiScalar (P x x_star) Δt γ / 2) * ∑ i : Fin d, (v₀ i - v_star₀ i) ^ 2 := by
    rw [hval s₀]; rfl
  have hroll_eq : rollStar = alg1Rollout (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol) s₀ := by
    funext k; induction k with
    | zero => rfl
    | succ k ih =>
      dsimp only [rollStar] at ih ⊢
      rw [controlAffineRollout_succ, ih, alg1Rollout_succ, alg1Step_def]
  have hstepStar : ∀ k : ℕ,
      (∀ i, rollStar k (Sum.inr (0, i)) + rollStar k (Sum.inr (1, i)) = v₀ i + v_star₀ i) ∧
      (∀ i, diffStar k i = consensusClosedLoopCoeff (P x x_star) Δt γ ^ k *
        (v₀ i - v_star₀ i)) := by
    intro k; induction k with
    | zero =>
      have hz : rollStar 0 = s₀ := rfl
      refine ⟨fun i ↦ by simp [hz, s₀], fun i ↦ ?_⟩
      dsimp only [diffStar]; simp [hz, s₀]
    | succ k ih =>
      let vk : Fin d → ℝ := fun i ↦ rollStar k (Sum.inr (0, i))
      let vk' : Fin d → ℝ := fun i ↦ rollStar k (Sum.inr (1, i))
      let xk : Fin d → ℝ := fun i ↦ rollStar k (Sum.inl (0, i))
      let xk' : Fin d → ℝ := fun i ↦ rollStar k (Sum.inl (1, i))
      have hk_elim : rollStar k = Sum.elim (pairVec xk xk') (pairVec vk vk') := by
        ext (⟨a, i⟩ | ⟨a, i⟩) <;> fin_cases a <;> rfl
      obtain ⟨hsum, hdiff, -⟩ := alg1Step_binaryFull_consensus_vel (d := d) (P := P)
        (x := x) (x_star := x_star) (Δt := Δt) (γ := γ)
        (π := consensusRiccatiScalar (P x x_star) Δt γ) hP hγ
        (consensusRiccatiScalar_pos hΔt hγ).le xk xk' vk vk'
      have hsucc : rollStar (k + 1) =
          alg1Step (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol)
            (Sum.elim (pairVec xk xk') (pairVec vk vk')) := by
        rw [← hk_elim, hroll_eq, alg1Rollout_succ]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have hi := hsum i
        change (alg1Step (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol)
            (Sum.elim (pairVec xk xk') (pairVec vk vk'))) (Sum.inr (0, i)) +
          (alg1Step (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol)
            (Sum.elim (pairVec xk xk') (pairVec vk vk'))) (Sum.inr (1, i)) =
          vk i + vk' i at hi
        rw [← hsucc] at hi
        exact hi.trans (ih.1 i)
      · have hi := hdiff i
        change (alg1Step (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol)
            (Sum.elim (pairVec xk xk') (pairVec vk vk'))) (Sum.inr (0, i)) -
          (alg1Step (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol)
            (Sum.elim (pairVec xk xk') (pairVec vk vk'))) (Sum.inr (1, i)) =
          consensusClosedLoopCoeff (P x x_star) Δt γ * (vk i - vk' i) at hi
        rw [← hsucc] at hi
        change diffStar (k + 1) i = _
        dsimp only [diffStar] at ih ⊢
        rw [hi, ih.2 i, pow_succ', mul_assoc]
  have hdiff_lim : Tendsto diffStar atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i
    have hpow : Tendsto (fun k : ℕ ↦ consensusClosedLoopCoeff (P x x_star) Δt γ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_consensusClosedLoopCoeff_lt_one hΔt hγ)
    have hmul := hpow.mul_const (v₀ i - v_star₀ i)
    simp only [zero_mul] at hmul
    exact hmul.congr fun k ↦ ((hstepStar k).2 i).symm
  have hval_tendsto : ∀ {u : ℕ → Fin 2 × Fin d → ℝ},
      Tendsto (fun k : ℕ ↦ fun i : Fin d ↦
        controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u k (Sum.inr (0, i)) -
        controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u k (Sum.inr (1, i)))
        atTop (𝓝 0) →
      Tendsto (fun k ↦ lqrValueAnsatz P_sol
        (controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u k)) atTop (𝓝 0) := by
    intro u hu
    have hcoord : ∀ i : Fin d, Tendsto (fun k ↦
        (controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u k (Sum.inr (0, i)) -
          controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u k (Sum.inr (1, i))) ^ 2)
        atTop (𝓝 0) := fun i ↦ by
      simpa using ((tendsto_pi_nhds.mp hu i).pow 2)
    have hsum_0 : Tendsto (fun k ↦ ∑ i : Fin d,
        (controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u k (Sum.inr (0, i)) -
          controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u k (Sum.inr (1, i))) ^ 2)
        atTop (𝓝 0) := by
      have h : ∀ s : Finset (Fin d), Tendsto (fun k ↦ ∑ i ∈ s,
          (controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u k (Sum.inr (0, i)) -
            controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u k (Sum.inr (1, i))) ^ 2)
          atTop (𝓝 0) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          simp_rw [Finset.sum_insert hi]
          simpa using (hcoord i).add ih
      exact h Finset.univ
    have hsum_lim : Tendsto (fun k ↦
        (consensusRiccatiScalar (P x x_star) Δt γ / 2) * ∑ i : Fin d,
          (controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u k (Sum.inr (0, i)) -
            controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u k (Sum.inr (1, i))) ^ 2)
        atTop (𝓝 0) := by
      simpa using hsum_0.const_mul (consensusRiccatiScalar (P x x_star) Δt γ / 2)
    exact hsum_lim.congr fun k ↦ (hval _).symm
  have htele : ∀ N (u : ℕ → Fin 2 × Fin d → ℝ),
      (∑ k ∈ Finset.range N, infHorizonQuadStageCost Q R
        (controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u k) (u k)) =
        lqrValueAnsatz P_sol s₀ - lqrValueAnsatz P_sol
          (controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u N) +
        ∑ k ∈ Finset.range N,
          (u k + Matrix.lqrGain A B R P_sol *ᵥ
            controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u k) ⬝ᵥ
            (Matrix.lqrControlHessian B R P_sol *ᵥ
              (u k + Matrix.lqrGain A B R P_sol *ᵥ
                controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u k)) := fun N u ↦ by
    simpa only [controlAffineRollout_linear_eq_controlTrajectory, infHorizonQuadStageCost_apply,
      lqrValueAnsatz_apply] using Matrix.sum_stageCost_eq_of_dare hR_pd hP_psd hdare N s₀ u
  have hS_pos : (Matrix.lqrControlHessian B R P_sol).PosDef :=
    Matrix.posDef_lqrControlHessian B hR_pd hP_psd
  have hstar_partial : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, infHorizonQuadStageCost Q R (rollStar k) (uStar k)) =
        lqrValueAnsatz P_sol s₀ - lqrValueAnsatz P_sol (rollStar N) := fun N ↦ by
    have h0 : ∀ k, uStar k + Matrix.lqrGain A B R P_sol *ᵥ rollStar k = 0 := fun k ↦ by
      dsimp only [uStar, sdreFeedback_apply, sdreGain_apply]
      rw [← hroll_eq, neg_add_cancel]
    have ht := htele N uStar
    change (∑ k ∈ Finset.range N, infHorizonQuadStageCost Q R (rollStar k) (uStar k)) =
        lqrValueAnsatz P_sol s₀ - lqrValueAnsatz P_sol (rollStar N) +
          ∑ k ∈ Finset.range N, (uStar k + Matrix.lqrGain A B R P_sol *ᵥ rollStar k) ⬝ᵥ
            (Matrix.lqrControlHessian B R P_sol *ᵥ
              (uStar k + Matrix.lqrGain A B R P_sol *ᵥ rollStar k)) at ht
    simp only [h0, Matrix.mulVec_zero, dotProduct_zero, Finset.sum_const_zero, add_zero] at ht
    exact ht
  have hstar_bd : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, infHorizonQuadStageCost Q R (rollStar k) (uStar k)) ≤
        lqrValueAnsatz P_sol s₀ := fun N ↦ by
    rw [hstar_partial N]; linarith [lqrValueAnsatz_nonneg hP_psd (rollStar N)]
  have hstar_sum : Summable (fun k ↦ infHorizonQuadStageCost Q R (rollStar k) (uStar k)) :=
    summable_of_sum_range_le (fun k ↦ infHorizonQuadStageCost_nonneg hQ_psd hR_pd.posSemidef _ _)
      hstar_bd
  have hstar_tsum :
      infHorizonQuadCost (fun z ↦ A *ᵥ z) (fun _ ↦ B) Q R s₀ uStar = lqrValueAnsatz P_sol s₀ := by
    rw [infHorizonQuadCost_apply]
    have hlim_part : Tendsto (fun N : ℕ ↦
        ∑ k ∈ Finset.range N, infHorizonQuadStageCost Q R (rollStar k) (uStar k))
        atTop (𝓝 (lqrValueAnsatz P_sol s₀)) := by
      have hsub := (tendsto_const_nhds (x := lqrValueAnsatz P_sol s₀)).sub (hval_tendsto hdiff_lim)
      rw [sub_zero] at hsub
      exact hsub.congr fun N ↦ (hstar_partial N).symm
    exact tendsto_nhds_unique hstar_sum.hasSum.tendsto_sum_nat hlim_part
  refine ⟨hP_psd, hdare, hval0, fun k i ↦ (hstepStar k).1 i, fun k i ↦ (hstepStar k).2 i,
    hdiff_lim, hstar_sum, hstar_tsum, fun u hu_lim hu_sum ↦ ⟨?_, ?_⟩⟩
  · have hlow : Tendsto (fun N : ℕ ↦ lqrValueAnsatz P_sol s₀ -
        lqrValueAnsatz P_sol (controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u N))
        atTop (𝓝 (lqrValueAnsatz P_sol s₀)) := by
      simpa using (tendsto_const_nhds (x := lqrValueAnsatz P_sol s₀)).sub (hval_tendsto hu_lim)
    rw [infHorizonQuadCost_apply]
    refine le_of_tendsto_of_tendsto' hlow hu_sum.hasSum.tendsto_sum_nat fun N ↦ ?_
    rw [htele N u]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ by
      simpa only [star_trivial] using hS_pos.posSemidef.dotProduct_mulVec_nonneg _)
  · refine ⟨fun heq k ↦ ?_, fun hu ↦ ?_⟩
    · let r := controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u
      let w := fun k : ℕ ↦ u k + Matrix.lqrGain A B R P_sol *ᵥ r k
      have hw_nn : ∀ k : ℕ, 0 ≤ w k ⬝ᵥ (Matrix.lqrControlHessian B R P_sol *ᵥ w k) := fun k ↦ by
        simpa only [star_trivial] using hS_pos.posSemidef.dotProduct_mulVec_nonneg (w k)
      have hw_lim : Tendsto (fun N : ℕ ↦
          ∑ k ∈ Finset.range N, w k ⬝ᵥ (Matrix.lqrControlHessian B R P_sol *ᵥ w k))
          atTop (𝓝 0) := by
        rw [infHorizonQuadCost_apply] at heq
        have h1 := hu_sum.hasSum.tendsto_sum_nat
        rw [heq] at h1
        have h2 := (h1.sub (tendsto_const_nhds (x := lqrValueAnsatz P_sol s₀))).add
          (hval_tendsto hu_lim)
        rw [sub_self, zero_add] at h2
        refine h2.congr fun N ↦ ?_
        have ht := htele N u
        dsimp only [w, r] at ht ⊢; linarith
      have hw_le : w k ⬝ᵥ (Matrix.lqrControlHessian B R P_sol *ᵥ w k) ≤ 0 := by
        refine ge_of_tendsto hw_lim ?_
        filter_upwards [eventually_gt_atTop k] with N hNk
        exact Finset.single_le_sum (fun j _ ↦ hw_nn j) (Finset.mem_range.mpr hNk)
      have hw_zero : w k ⬝ᵥ (Matrix.lqrControlHessian B R P_sol *ᵥ w k) = 0 :=
        le_antisymm hw_le (hw_nn k)
      have hSv : Matrix.lqrControlHessian B R P_sol *ᵥ w k = 0 :=
        hS_pos.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using hw_zero)
      exact add_eq_zero_iff_eq_neg.mp (hS_pos.mulVec_injective (by simpa using hSv))
    · have ht : ∀ N : ℕ,
          (∑ k ∈ Finset.range N, infHorizonQuadStageCost Q R
            (controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u k) (u k)) =
            lqrValueAnsatz P_sol s₀ - lqrValueAnsatz P_sol
              (controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u N) := fun N ↦ by
        have ht0 := htele N u
        have hz : ∀ k, u k + Matrix.lqrGain A B R P_sol *ᵥ
            controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u k = 0 := fun k ↦ by
          rw [hu k, neg_add_cancel]
        simp only [hz, Matrix.mulVec_zero, dotProduct_zero, Finset.sum_const_zero, add_zero]
          at ht0
        exact ht0
      have hlim_part : Tendsto (fun N : ℕ ↦
          ∑ k ∈ Finset.range N, infHorizonQuadStageCost Q R
            (controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u k) (u k))
          atTop (𝓝 (lqrValueAnsatz P_sol s₀)) := by
        have hsub := (tendsto_const_nhds (x := lqrValueAnsatz P_sol s₀)).sub (hval_tendsto hu_lim)
        rw [sub_zero] at hsub
        exact hsub.congr fun N ↦ (ht N).symm
      rw [infHorizonQuadCost_apply]
      exact tendsto_nhds_unique hu_sum.hasSum.tendsto_sum_nat hlim_part

end ConsensusDARE

/-! ### 3. Consensus DSDRE and Algorithm 1 Non-Vacuity Witness -/

section ConsensusWitness

/-- **Consensus DSDRE & Algorithm 1 witness** on the `d = 2` Cucker–Smale system with the true
consensus weight `Q = Matrix.fromBlocks 0 0 0 ((1 / 2) • (1 - pairAvgProjMat 2))` and
`R = (1 / 200) • 1`: non-`PosDef`, non-stabilizing on `ℝ^{4d}`/`ℝ^{2d}`, exact `riccatiStep` fixed
point `consensusBinaryRiccatiSol`, zero-sum control, geometric velocity contraction, and optimal
infinite-horizon consensus cost. -/
theorem witness_binaryFull_consensus_dsdre_alg1 :
    let P := cuckerSmaleKernel (d := 2)
    let Δt : ℝ := 1 / 10
    let γ : ℝ := 1 / 100
    let A := binaryFullStateMat P Δt witnessPosA witnessPosB
    let B := binaryFullControlMat (d := 2) Δt
    let Q := Matrix.fromBlocks (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) 0 0
      ((1 / 2 : ℝ) • (1 - pairAvgProjMat 2))
    let R := ((γ / 2 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ))
    let P_sol := consensusBinaryRiccatiSol (P witnessPosA witnessPosB) Δt γ 2
    let v₀ : Fin 2 → ℝ := fun _ ↦ 1
    let v_star₀ : Fin 2 → ℝ := fun _ ↦ -1
    let s₀ := Sum.elim (pairVec witnessPosA witnessPosB) (pairVec v₀ v_star₀)
    P_sol ≠ 0 ∧ P_sol.PosSemidef ∧ ¬ P_sol.PosDef ∧
      ¬ Matrix.IsStabilizingDARE A B Q R P_sol ∧
      Matrix.riccatiStep A B Q R P_sol = P_sol ∧
      (alg1Rollout (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol) s₀ 1 (Sum.inr (0, 0)) +
        alg1Rollout (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol) s₀ 1 (Sum.inr (1, 0)) = 0) ∧
      Tendsto (fun k : ℕ ↦ fun i : Fin 2 ↦
        alg1Rollout (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol) s₀ k (Sum.inr (0, i)) -
        alg1Rollout (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol) s₀ k (Sum.inr (1, i)))
        atTop (𝓝 0) ∧
      0 < infHorizonQuadCost (fun z ↦ A *ᵥ z) (fun _ ↦ B) Q R s₀
        (fun k ↦ sdreFeedback (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol)
          (alg1Rollout (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol) s₀ k)) := by
  intro P Δt γ A B Q R P_sol v₀ v_star₀ s₀
  have hP : P witnessPosA witnessPosB = P witnessPosB witnessPosA := by
    change (1 + ∑ i : Fin 2, (witnessPosA i - witnessPosB i) ^ 2)⁻¹ =
      (1 + ∑ i : Fin 2, (witnessPosB i - witnessPosA i) ^ 2)⁻¹
    congr 1; exact congrArg (1 + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hR : R.PosDef := Matrix.PosDef.one.smul (by norm_num [γ])
  have hne : P_sol ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 (Sum.inr (0, 0))) (Sum.inr (0, 0))
    rw [show P_sol = consensusBinaryRiccatiSol (P witnessPosA witnessPosB) Δt γ 2 from rfl,
      consensusBinaryRiccatiSol_def, consensusBinaryVelSol_def] at h00
    simp only [Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply_eq, pairAvgProjMat_apply, ↓reduceIte, smul_eq_mul,
      Matrix.zero_apply] at h00
    linarith [consensusRiccatiScalar_pos (p := P witnessPosA witnessPosB)
      (by norm_num : Δt ≠ 0) (by norm_num : 0 < γ)]
  obtain ⟨hpsd, hdare, hval0, hsum, -, hdiff_lim, -, hcost, -⟩ :=
    binaryFull_consensus_optimal hP (by norm_num : Δt ≠ 0) (by norm_num : 0 < γ) v₀ v_star₀
  have hcost_pos : 0 < lqrValueAnsatz P_sol s₀ := by
    rw [hval0]
    have hpi : 0 < consensusRiccatiScalar (P witnessPosA witnessPosB) Δt γ :=
      consensusRiccatiScalar_pos (by norm_num) (by norm_num)
    have hs : ∑ i : Fin 2, (v₀ i - v_star₀ i) ^ 2 = 8 := by simp [v₀, v_star₀]; norm_num
    rw [hs]; positivity
  have hroll : controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀
      (fun k ↦ sdreFeedback (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol)
        (alg1Rollout (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol) s₀ k)) =
      alg1Rollout (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol) s₀ := by
    funext j; induction j with
    | zero => rfl
    | succ j ih =>
      rw [controlAffineRollout_succ, ih, alg1Rollout_succ, alg1Step_def]
  refine ⟨hne, hpsd,
    binaryFull_not_posDef_of_riccatiStep (by decide : 0 < 2) P (by norm_num) _ _ _ hR hpsd hdare,
    binaryFull_not_isStabilizingDARE (by decide : 0 < 2) P Δt _ _ _ hR P_sol,
    hdare, ?_, ?_, hcost_pos.trans_eq hcost.symm⟩
  · have h1 := hsum 1 0
    rw [hroll] at h1
    simpa [v₀, v_star₀] using h1
  · refine hdiff_lim.congr fun k ↦ ?_
    change (fun i : Fin 2 ↦
        controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀
          (fun k ↦ sdreFeedback (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol)
            (alg1Rollout (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol) s₀ k)) k (Sum.inr (0, i)) -
        controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀
          (fun k ↦ sdreFeedback (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol)
            (alg1Rollout (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol) s₀ k)) k (Sum.inr (1, i))) = _
    rw [hroll]

end ConsensusWitness

end Papers.arxiv_2404_02825
