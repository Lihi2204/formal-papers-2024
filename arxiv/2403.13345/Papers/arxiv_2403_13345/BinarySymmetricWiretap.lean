module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil M. Athanasakos, Nicholas
   Kalouptsidis, Hariprasad Manjunath, "Local Approximation of Secrecy Capacity",
   arXiv:2403.13345 (v1), https://arxiv.org/abs/2403.13345v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13345.LagrangianDuality
public import PaperLib.InformationTheory.ChannelCapacity.Defs

import Papers.arxiv_2403_13345.ProblemFormulation
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section IV.A: Binary Symmetric Wiretap Matrix Analysis and Primal Capacity

Spectral decomposition, KKT eigenvalue dichotomy, collinearity reduction, and unconditional Eq.
(26) primal capacity for the Binary Symmetric Wiretap Channel (BSWC) in Section IV.A
(`manath_LIC.tex`, lines 662–741) of `arXiv:2403.13345v1` (*Local Approximation of Secrecy
Capacity*):

- Uniform marginal preservation, equality `B_{Y|X} = W^{(m)}`, symmetry, and exact PSD threshold
  `B_{Y|X}.PosSemidef ↔ p ≤ 1 / 2` (sharpening line 684).
- Closed-form Gram matrices `V` and `Λ`, orthogonal eigenvector `bscEigenvecTau`, simultaneous
  diagonalization `Q * Δ * Qᵀ`, and PSD threshold `(kMatrix V Λ ν ρ).PosSemidef ↔ 1 ≤ ν + ρ ∧
  λ_V ≤ ν λ_Λ + ρ`.
- KKT nullspace dichotomy `ν λ_Λ + ρ = λ_V` and collinearity reduction `L_u = s(u) τ`.
- Unconditional primal optimality of Eq. (26) (`bscApproxSecrecyCap`) for both
  `linearizedSecrecyObjective` and `-qcqpCost`, plus `ε^2 / 2`-rescaled Eq. (23)–(25) values.

Duality characterization, Figure 2 rate-active strict-duality-gap analysis, physical degradation,
and exact Csiszár–Körner secrecy capacity `H_b(q) - H_b(p)` are in
`Papers/arxiv_2403_13345/BinarySymmetricExactCapacity.lean`.

## Source correspondence

In `manath_LIC.tex` (`arXiv:2403.13345v1`, Section IV.A):
- Lines 663–698: `channelOutputPMF_uniform_bsc`, `divergenceTransferMatrix_uniform_bsc`,
  `posSemidef_divergenceTransferMatrix_bsc_iff`, `dtmGramMatrix_bsc_apply`.
- Lines 699–717: `bscEigenvecTau`, `bscDiagQ`, `dtmGramMatrix_bsc_eq_diag`, `kMatrix_bsc_eq_diag`,
  `posSemidef_kMatrix_bsc_iff`, `kkt_bsc_eigenval_eq`, `bsc_isQCQPFeasible_iff`,
  `neg_qcqpCost_bsc_eq_of_orthog`.
- Lines 718–741, –: `bscApproxSecrecyCap`,
  `bscCollinearPerturbation`, `bsc_linearized_primal_optimal`, `bsc_qcqp_primal_optimal`.

## Formalization Notes

See `README.md#formalization-notes` and
`Papers/arxiv_2403_13345/BinarySymmetricExactCapacity.lean` for the Section IV.A line 684 DTM
PSD bound and line 727 rate-active KKT / duality-gap refutations.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Matrix
open InformationTheory

namespace Papers.arxiv_2403_13345

/-! ### BSC outputs, divergence transfer matrices, and orthogonal eigenbasis -/
section BSCMatrix

private lemma sqrtPMF_unifBool_apply (b : Bool) :
    sqrtPMF (PMF.uniformFintype Bool) b = √(1 / 2) := by
  simp [PMF.uniformFintype_apply, one_div]

/-- Uniform input `PMF.uniformFintype Bool` yields uniform output on any `binarySymmetricChannel`.
-/
theorem channelOutputPMF_uniform_bsc (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    channelOutputPMF (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) =
      PMF.uniformFintype Bool := by
  ext y
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ y) (PMF.apply_ne_top _ y)).mp ?_
  rw [toReal_channelOutputPMF_apply, Fintype.sum_bool]
  simp_rw [toReal_binarySymmetricChannel_apply]
  cases y <;> simp [PMF.uniformFintype_apply] <;> ring

/-- For uniform input on `Bool`, the DTM of `BSC(p)` equals its transition matrix `W^{(m)}`. -/
theorem divergenceTransferMatrix_uniform_bsc (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    divergenceTransferMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) =
      channelMatrix (binarySymmetricChannel p hp0 hp1) := by
  ext y x
  rw [divergenceTransferMatrix_apply, channelOutputPMF_uniform_bsc, channelMatrix_apply]
  have hx : √((PMF.uniformFintype Bool x).toReal) = √((PMF.uniformFintype Bool y).toReal) := by
    simp [PMF.uniformFintype_apply]
  rw [hx, mul_div_cancel_right₀ _
    (Real.sqrt_pos.mpr (isStrictlyPositivePMF_uniformFintype.toReal_pos y)).ne']

/-- Symmetry of the `BSC(p)` divergence transfer matrix under uniform input. -/
theorem isSymm_divergenceTransferMatrix_bsc (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (divergenceTransferMatrix (PMF.uniformFintype Bool)
      (binarySymmetricChannel p hp0 hp1)).IsSymm := by
  ext x y
  rw [Matrix.transpose_apply, divergenceTransferMatrix_uniform_bsc,
    channelMatrix_apply, channelMatrix_apply,
    toReal_binarySymmetricChannel_apply, toReal_binarySymmetricChannel_apply]
  cases x <;> cases y <;> simp

/-- Second eigenvalue $\lambda(p) = (1 - 2p)^2$ of the BSC Gram matrix `V = Bᵀ B`. -/
def bscGramEigenval (p : ℝ) : ℝ := (1 - 2 * p) ^ 2

/-- Definitional unfolding of `bscGramEigenval`. -/
lemma bscGramEigenval_def (p : ℝ) : bscGramEigenval p = (1 - 2 * p) ^ 2 := by rfl

/-- Nonnegativity of `bscGramEigenval p`. -/
theorem bscGramEigenval_nonneg (p : ℝ) : 0 ≤ bscGramEigenval p := by
  rw [bscGramEigenval_def]; exact sq_nonneg _

/-- Upper bound `bscGramEigenval p ≤ 1` for `p ∈ [0, 1]`. -/
theorem bscGramEigenval_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : bscGramEigenval p ≤ 1 := by
  rw [bscGramEigenval_def]; nlinarith

/-- Strict upper bound `bscGramEigenval p < 1` for every interior crossover `p ∈ (0, 1)`. -/
theorem bscGramEigenval_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : bscGramEigenval p < 1 := by
  rw [bscGramEigenval_def]; nlinarith

/-- Closed-form entries of the BSC Gram matrix `V = Bᵀ B` matching Eqs. (686)–(698). -/
theorem dtmGramMatrix_bsc_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : Bool) :
    dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) x y =
      if x = y then (1 - p) ^ 2 + p ^ 2 else 2 * p * (1 - p) := by
  rw [dtmGramMatrix_def, divergenceTransferMatrix_uniform_bsc, Matrix.mul_apply, Fintype.sum_bool]
  simp only [Matrix.transpose_apply, channelMatrix_apply, toReal_binarySymmetricChannel_apply]
  cases x <;> cases y <;> simp <;> ring

/-- Unique-up-to-sign unit vector $\tau = [1/\sqrt{2}, -1/\sqrt{2}]^\top$ orthogonal to
$\sqrt{P_X}$ for `P_X = PMF.uniformFintype Bool`. -/
def bscEigenvecTau : EuclideanSpace ℝ Bool :=
  WithLp.toLp 2 fun b : Bool ↦ if b then -√(1 / 2) else √(1 / 2)

/-- Definitional unfolding of `bscEigenvecTau`. -/
lemma bscEigenvecTau_def :
    bscEigenvecTau = WithLp.toLp 2 fun b : Bool ↦ if b then -√(1 / 2) else √(1 / 2) := by rfl

/-- Pointwise coordinate evaluation of `bscEigenvecTau`. -/
@[simp, grind =] theorem bscEigenvecTau_apply (b : Bool) :
    bscEigenvecTau b = if b then -√(1 / 2) else √(1 / 2) := by rfl

/-- `bscEigenvecTau` has Euclidean norm `1`. -/
@[simp, grind =] theorem norm_bscEigenvecTau : ‖bscEigenvecTau‖ = 1 := by
  have hsq : ‖bscEigenvecTau‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [bscEigenvecTau_apply, ↓reduceIte, Bool.false_eq_true, Real.norm_eq_abs, sq_abs,
      neg_sq]
    norm_num
  nlinarith [norm_nonneg bscEigenvecTau]

/-- `bscEigenvecTau` is orthogonal to `sqrtPMF (PMF.uniformFintype Bool)`. -/
@[simp, grind =] theorem inner_sqrtPMF_bscEigenvecTau :
    inner ℝ (sqrtPMF (PMF.uniformFintype Bool)) bscEigenvecTau = 0 := by
  rw [PiLp.inner_apply, Fintype.sum_bool]
  simp only [RCLike.inner_apply, conj_trivial, sqrtPMF_unifBool_apply, bscEigenvecTau_apply,
    ↓reduceIte, Bool.false_eq_true]
  ring

/-- Sharp characterization of line 684: `divergenceTransferMatrix unif (BSC p)` is positive
semidefinite if and only if `p ≤ 1 / 2`. -/
theorem posSemidef_divergenceTransferMatrix_bsc_iff (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (divergenceTransferMatrix (PMF.uniformFintype Bool)
      (binarySymmetricChannel p hp0 hp1)).PosSemidef ↔ p ≤ 1 / 2 := by
  let B := divergenceTransferMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1)
  have hBquad : ∀ v : Bool → ℝ, v ⬝ᵥ (B *ᵥ v) =
      (v false + v true) ^ 2 / 2 + (1 - 2 * p) * ((v false - v true) ^ 2 / 2) := fun v ↦ by
    rw [dotProduct, Fintype.sum_bool]
    simp only [B, divergenceTransferMatrix_uniform_bsc, Matrix.mulVec, dotProduct, Fintype.sum_bool,
      channelMatrix_apply, toReal_binarySymmetricChannel_apply, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false]
    ring
  have hBherm : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (isSymm_divergenceTransferMatrix_bsc p hp0 hp1).eq
  constructor
  · intro hPSD
    have hq := hPSD.dotProduct_mulVec_nonneg bscEigenvecTau.ofLp
    rw [star_trivial, hBquad] at hq
    simp only [bscEigenvecTau_apply, Bool.false_eq_true, ↓reduceIte] at hq
    have hsq : √(1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hq' : 0 ≤ 1 - 2 * p := by
      calc 0 ≤ (√(1 / 2) + -√(1 / 2)) ^ 2 / 2 +
            (1 - 2 * p) * ((√(1 / 2) - -√(1 / 2)) ^ 2 / 2) := hq
        _ = (1 - 2 * p) * (2 * √(1 / 2) ^ 2) := by ring
        _ = 1 - 2 * p := by rw [hsq]; ring
    linarith
  · intro hp_half
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hBherm fun v ↦ ?_
    rw [star_trivial, hBquad]
    nlinarith [sq_nonneg (v false + v true), sq_nonneg (v false - v true)]

/-- Orthogonal eigenbasis matrix $Q = [\sqrt{P_X}, \tau]$ diagonalizing `V` and `Λ`. -/
def bscDiagQ : Matrix Bool Bool ℝ :=
  Matrix.of fun x i ↦ if i then bscEigenvecTau x else sqrtPMF (PMF.uniformFintype Bool) x

/-- Definitional unfolding of `bscDiagQ`. -/
lemma bscDiagQ_def :
    bscDiagQ = Matrix.of fun x i ↦
      if i then bscEigenvecTau x else sqrtPMF (PMF.uniformFintype Bool) x := by rfl

/-- Entrywise evaluation of `bscDiagQ`. -/
@[simp, grind =] theorem bscDiagQ_apply (x i : Bool) :
    bscDiagQ x i = if i then bscEigenvecTau x else sqrtPMF (PMF.uniformFintype Bool) x := by rfl

/-- Orthogonality `bscDiagQᵀ * bscDiagQ = 1`. -/
theorem bscDiagQ_transpose_mul_self : bscDiagQᵀ * bscDiagQ = 1 := by
  have h2 : (√2)⁻¹ * (√2)⁻¹ = 1 / 2 := by
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  ext i j; rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]
  cases i <;> cases j <;> simp [bscDiagQ_apply, h2] <;> norm_num

/-- Orthogonality `bscDiagQ * bscDiagQᵀ = 1`. -/
theorem bscDiagQ_mul_transpose_self : bscDiagQ * bscDiagQᵀ = 1 := by
  have h2 : (√2)⁻¹ * (√2)⁻¹ = 1 / 2 := by
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  ext x y; rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]
  cases x <;> cases y <;> simp [bscDiagQ_apply, h2] <;> norm_num

/-- Simultaneous diagonalization $V = Q \mathrm{diag}(1, \lambda(p)) Q^\top$ of the BSC Gram
matrix. -/
theorem dtmGramMatrix_bsc_eq_diag (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) =
      bscDiagQ * Matrix.diagonal (fun i : Bool ↦ if i then bscGramEigenval p else 1) *
        bscDiagQᵀ := by
  have h2 : (√2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_bool,
    Fintype.sum_bool]
  cases x <;> cases y <;>
    simp only [dtmGramMatrix_bsc_apply, bscDiagQ_apply, bscGramEigenval, ↓reduceIte,
      bscEigenvecTau_apply, Bool.false_eq_true, one_div, Real.sqrt_inv, Matrix.diagonal_apply_eq,
      sqrtPMF_apply, PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, ne_eq, not_false_eq_true,
      Matrix.diagonal_apply_ne, mul_zero, add_zero, Matrix.transpose_apply, mul_neg, neg_neg,
      Bool.true_eq_false, mul_one, zero_add, neg_mul] <;>
    (ring_nf; simp only [h2]; ring)

/-- Action of the BSC Gram matrix on `bscEigenvecTau`: `V *ᵥ τ = (1 - 2p)^2 • τ`. -/
theorem dtmGramMatrix_bsc_mulVec_tau (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) *ᵥ
      bscEigenvecTau.ofLp = bscGramEigenval p • bscEigenvecTau.ofLp := by
  ext x; rw [Matrix.mulVec, dotProduct, Fintype.sum_bool, Pi.smul_apply, smul_eq_mul]
  cases x <;> simp [dtmGramMatrix_bsc_apply, bscGramEigenval] <;> ring

/-- Coordinate-sum expansion of `inner ℝ (sqrtPMF (PMF.uniformFintype Bool)) v`. -/
private lemma inner_sqrtPMF_unifBool_eq (v : EuclideanSpace ℝ Bool) :
    inner ℝ (sqrtPMF (PMF.uniformFintype Bool)) v = √(1 / 2) * (v false + v true) := by
  rw [PiLp.inner_apply, Fintype.sum_bool]
  simp [RCLike.inner_apply, conj_trivial]; ring

/-- Coordinate-difference expansion of `inner ℝ bscEigenvecTau v`. -/
private lemma inner_bscEigenvecTau_eq (v : EuclideanSpace ℝ Bool) :
    inner ℝ bscEigenvecTau v = √(1 / 2) * (v false - v true) := by
  rw [PiLp.inner_apply, Fintype.sum_bool]
  simp [RCLike.inner_apply, conj_trivial, bscEigenvecTau_apply]; ring

/-- Any `v : EuclideanSpace ℝ Bool` orthogonal to `sqrtPMF (PMF.uniformFintype Bool)` is
collinear with `bscEigenvecTau`: `v = ⟪bscEigenvecTau, v⟫ • bscEigenvecTau`. -/
theorem eq_smul_bscEigenvecTau_of_inner_sqrtPMF_eq_zero {v : EuclideanSpace ℝ Bool}
    (h : inner ℝ (sqrtPMF (PMF.uniformFintype Bool)) v = 0) :
    v = inner ℝ bscEigenvecTau v • bscEigenvecTau := by
  rw [inner_sqrtPMF_unifBool_eq, mul_eq_zero] at h
  have hsum : v false + v true = 0 := h.resolve_left (by positivity)
  have hsq : √(1 / 2) * √(1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  ext b
  rw [PiLp.smul_apply, smul_eq_mul, inner_bscEigenvecTau_eq, bscEigenvecTau_apply]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (calc √(1 / 2) * (v false - v true) * √(1 / 2)
        = (√(1 / 2) * √(1 / 2)) * (v false - v true) := by ring
      _ = (1 / 2) * (v false - v true) := by rw [hsq]
      _ = v false := by linarith).symm
  · simp only [↓reduceIte]
    exact (calc √(1 / 2) * (v false - v true) * -√(1 / 2)
        = -(√(1 / 2) * √(1 / 2)) * (v false - v true) := by ring
      _ = -(1 / 2) * (v false - v true) := by rw [hsq]
      _ = v true := by linarith).symm

/-- Quadratic form expansion of the BSC Gram matrix in the `(√P_X, τ)` eigenbasis. -/
theorem quadFormVal_dtmGramMatrix_bsc (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (v : EuclideanSpace ℝ Bool) :
    quadFormVal (dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1)) v =
      (inner ℝ (sqrtPMF (PMF.uniformFintype Bool)) v) ^ 2 +
        bscGramEigenval p * (inner ℝ bscEigenvecTau v) ^ 2 := by
  rw [quadFormVal_def, dotProduct, Fintype.sum_bool, inner_sqrtPMF_unifBool_eq,
    inner_bscEigenvecTau_eq, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, dtmGramMatrix_bsc_apply, bscGramEigenval]
  cases decide (false = false) <;> simp <;> ring

/-- Simultaneous diagonalization of `kMatrix V Λ ν ρ` for the `BSC(p)/BSC(q)` wiretap channel. -/
theorem kMatrix_bsc_eq_diag (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ν ρ : ℝ) :
    kMatrix (dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1))
        (dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1)) ν ρ =
      bscDiagQ * Matrix.diagonal (fun i : Bool ↦
        if i then ν * bscGramEigenval q + ρ - bscGramEigenval p else ν + ρ - 1) * bscDiagQᵀ := by
  rw [kMatrix_def, dtmGramMatrix_bsc_eq_diag p hp0 hp1, dtmGramMatrix_bsc_eq_diag q hq0 hq1]
  have h1 : (1 : Matrix Bool Bool ℝ) = bscDiagQ * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * bscDiagQᵀ :=
    by rw [Matrix.diagonal_one, Matrix.mul_one, bscDiagQ_mul_transpose_self]
  nth_rw 1 [h1]
  ext x y
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ↓reduceIte,
    Bool.false_eq_true, Bool.true_eq_false, Fintype.sum_bool]
  ring

/-- Quadratic form expansion of `kMatrix` for the `BSC(p)/BSC(q)` wiretap channel. -/
theorem quadFormVal_kMatrix_bsc (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ν ρ : ℝ) (v : EuclideanSpace ℝ Bool) :
    quadFormVal (kMatrix (dtmGramMatrix (PMF.uniformFintype Bool)
          (binarySymmetricChannel p hp0 hp1))
        (dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1)) ν ρ) v =
      (ν + ρ - 1) * (inner ℝ (sqrtPMF (PMF.uniformFintype Bool)) v) ^ 2 +
        (ν * bscGramEigenval q + ρ - bscGramEigenval p) * (inner ℝ bscEigenvecTau v) ^ 2 := by
  rw [quadFormVal_kMatrix, quadFormVal_dtmGramMatrix_bsc, quadFormVal_dtmGramMatrix_bsc,
    inner_sqrtPMF_unifBool_eq, inner_bscEigenvecTau_eq, mul_pow, mul_pow,
    Real.sq_sqrt (by norm_num), dotProduct, Fintype.sum_bool]
  ring

/-- Exact PSD characterization of `kMatrix` for the `BSC(p)/BSC(q)` wiretap channel:
`K(ν, ρ) ⪰ 0 ↔ 1 ≤ ν + ρ ∧ bscGramEigenval p ≤ ν * bscGramEigenval q + ρ`. -/
theorem posSemidef_kMatrix_bsc_iff (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (ν ρ : ℝ) :
    (kMatrix (dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1))
      (dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1))
      ν ρ).PosSemidef ↔ 1 ≤ ν + ρ ∧ bscGramEigenval p ≤ ν * bscGramEigenval q + ρ := by
  constructor
  · intro hKp
    have h0 : 0 ≤ quadFormVal (kMatrix (dtmGramMatrix (PMF.uniformFintype Bool)
          (binarySymmetricChannel p hp0 hp1))
        (dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1)) ν ρ)
        (sqrtPMF (PMF.uniformFintype Bool)) := by
      simpa [quadFormVal_def] using
        hKp.dotProduct_mulVec_nonneg (sqrtPMF (PMF.uniformFintype Bool)).ofLp
    have h1 : 0 ≤ quadFormVal (kMatrix (dtmGramMatrix (PMF.uniformFintype Bool)
          (binarySymmetricChannel p hp0 hp1))
        (dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1)) ν ρ)
        bscEigenvecTau := by
      simpa [quadFormVal_def] using hKp.dotProduct_mulVec_nonneg bscEigenvecTau.ofLp
    have h0_comm : inner ℝ bscEigenvecTau (sqrtPMF (PMF.uniformFintype Bool)) = 0 := by
      rw [real_inner_comm, inner_sqrtPMF_bscEigenvecTau]
    rw [quadFormVal_kMatrix_bsc, real_inner_self_eq_norm_sq, norm_sqrtPMF, h0_comm] at h0
    rw [quadFormVal_kMatrix_bsc, inner_sqrtPMF_bscEigenvecTau, real_inner_self_eq_norm_sq,
      norm_bscEigenvecTau] at h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_kMatrix (isSymm_dtmGramMatrix _ _) (isSymm_dtmGramMatrix _ _) ν ρ) fun v ↦ ?_
    rw [star_trivial,
      show v ⬝ᵥ _ *ᵥ v = quadFormVal _ (WithLp.toLp 2 v) from by rw [quadFormVal_def],
      quadFormVal_kMatrix_bsc]
    nlinarith [sq_nonneg (inner ℝ (sqrtPMF (PMF.uniformFintype Bool)) (WithLp.toLp 2 v)),
      sq_nonneg (inner ℝ bscEigenvecTau (WithLp.toLp 2 v))]

end BSCMatrix

/-! ### KKT dichotomy, collinearity reduction, and Eq. (26) closed-form capacity -/
section BSCOptimization

/-- KKT eigenvalue dichotomy (lines 704–711, generalized without requiring `K.PosSemidef`): if
`L_u ⊥ √P_X`, `K L_u = 0` for all `u`, and some `L u₀ ≠ 0`, then necessarily `ν λ_Λ + ρ = λ_V`. -/
theorem kkt_bsc_eigenval_eq {U : Type*} (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) {ν ρ : ℝ} {L : U → EuclideanSpace ℝ Bool}
    (hOrth : ∀ u : U, inner ℝ (sqrtPMF (PMF.uniformFintype Bool)) (L u) = 0)
    (hNull : ∀ u : U, kMatrix (dtmGramMatrix (PMF.uniformFintype Bool)
        (binarySymmetricChannel p hp0 hp1))
      (dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1))
      ν ρ *ᵥ (L u).ofLp = 0)
    (hNe : ∃ u₀ : U, L u₀ ≠ 0) :
    ν * bscGramEigenval q + ρ = bscGramEigenval p := by
  obtain ⟨u₀, hu₀⟩ := hNe
  have hcol : L u₀ = inner ℝ bscEigenvecTau (L u₀) • bscEigenvecTau :=
    eq_smul_bscEigenvecTau_of_inner_sqrtPMF_eq_zero (hOrth u₀)
  have hs0 : inner ℝ bscEigenvecTau (L u₀) ≠ 0 := fun hs ↦
    hu₀ (by rw [hcol, hs, zero_smul])
  have hq0 : quadFormVal (kMatrix (dtmGramMatrix (PMF.uniformFintype Bool)
        (binarySymmetricChannel p hp0 hp1))
      (dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1)) ν ρ)
      (L u₀) = 0 := by
    rw [quadFormVal_def, hNull u₀, dotProduct_zero]
  rw [quadFormVal_kMatrix_bsc, hOrth u₀, zero_pow two_ne_zero, mul_zero, zero_add,
    mul_eq_zero] at hq0
  have heig : ν * bscGramEigenval q + ρ - bscGramEigenval p = 0 :=
    hq0.resolve_right (pow_ne_zero 2 hs0)
  linarith

/-- Collinearity reduction (lines 712–717): feasibility of the BSC QCQP reduces to scalar
zero-mean and quadratic moment inequalities in `s(u) = ⟪τ, L_u⟫`. -/
theorem bsc_isQCQPFeasible_iff {U : Type*} [Fintype U] (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (rBound θBound : ℝ) (pU : PMF U) (L : U → EuclideanSpace ℝ Bool) :
    IsQCQPFeasible (dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1))
        (PMF.uniformFintype Bool) rBound θBound pU L ↔
      (∀ u : U, inner ℝ (sqrtPMF (PMF.uniformFintype Bool)) (L u) = 0) ∧
      (∑ u : U, (pU u).toReal * inner ℝ bscEigenvecTau (L u) = 0) ∧
      (∑ u : U, (pU u).toReal * (inner ℝ bscEigenvecTau (L u)) ^ 2 ≤ rBound) ∧
      (bscGramEigenval q * ∑ u : U, (pU u).toReal * (inner ℝ bscEigenvecTau (L u)) ^ 2 ≤
        θBound) := by
  let s : U → ℝ := fun u ↦ inner ℝ bscEigenvecTau (L u)
  have hcol_of : (∀ u : U, inner ℝ (sqrtPMF (PMF.uniformFintype Bool)) (L u) = 0) →
      ∀ u : U, L u = inner ℝ bscEigenvecTau (L u) • bscEigenvecTau := fun hO u ↦
    eq_smul_bscEigenvecTau_of_inner_sqrtPMF_eq_zero (hO u)
  have hdot_of : (∀ u : U, inner ℝ (sqrtPMF (PMF.uniformFintype Bool)) (L u) = 0) →
      ∀ u : U, dotProduct (L u).ofLp (L u).ofLp = (inner ℝ bscEigenvecTau (L u)) ^ 2 :=
    fun hO u ↦ by
      have hu := hcol_of hO u
      have hτ : bscEigenvecTau.ofLp ⬝ᵥ bscEigenvecTau.ofLp = 1 := by
        have h2 : (√2)⁻¹ * (√2)⁻¹ = 1 / 2 := by
          rw [← sq, inv_pow, Real.sq_sqrt (by norm_num), one_div]
        simp [dotProduct, bscEigenvecTau_apply, h2]; norm_num
      conv_lhs => rw [hu]
      rw [WithLp.ofLp_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        hτ, mul_one, ← sq]
  have hquad_of : (∀ u : U, inner ℝ (sqrtPMF (PMF.uniformFintype Bool)) (L u) = 0) →
      ∀ u : U, quadFormVal (dtmGramMatrix (PMF.uniformFintype Bool)
        (binarySymmetricChannel q hq0 hq1)) (L u) =
        bscGramEigenval q * (inner ℝ bscEigenvecTau (L u)) ^ 2 :=
    fun hO u ↦ by
      rw [quadFormVal_dtmGramMatrix_bsc, hO u, zero_pow two_ne_zero, zero_add]
  rw [isQCQPFeasible_def]; constructor
  · rintro ⟨hr, hθ, hO, hm⟩
    refine ⟨hO, ?_, ?_, ?_⟩
    · have hmean : (∑ u : U, (pU u).toReal • L u) = 0 :=
        (sum_smul_sqrt_eq_zero_iff_sum_smul_eq_zero isStrictlyPositivePMF_uniformFintype
          pU L).mp hm
      have hf : (∑ u : U, (pU u).toReal * L u false) = 0 := by
        simpa using congrArg (fun v : EuclideanSpace ℝ Bool ↦ v false) hmean
      have hs : ∀ u : U, inner ℝ bscEigenvecTau (L u) = (√(1 / 2) * 2) * L u false :=
        fun u ↦ by
          rw [inner_bscEigenvecTau_eq]
          have h0 : L u false + L u true = 0 := by
            have := hO u; rw [inner_sqrtPMF_unifBool_eq, mul_eq_zero] at this
            exact this.resolve_left (by positivity)
          have ht : L u true = -L u false := by linarith
          rw [ht]; ring
      simp_rw [hs, mul_left_comm _ (√(1 / 2) * 2), ← Finset.mul_sum, hf, mul_zero]
    · simpa only [hdot_of hO] using hr
    · simp_rw [hquad_of hO, mul_left_comm _ (bscGramEigenval q), ← Finset.mul_sum] at hθ
      exact hθ
  · rintro ⟨hO, hs0, hr, hθ⟩
    refine ⟨by simpa only [hdot_of hO] using hr, ?_, hO, ?_⟩
    · simp_rw [hquad_of hO, mul_left_comm _ (bscGramEigenval q), ← Finset.mul_sum]; exact hθ
    · rw [sum_smul_sqrt_eq_zero_iff_sum_smul_eq_zero isStrictlyPositivePMF_uniformFintype]
      have hcol : ∀ u : U, L u = inner ℝ bscEigenvecTau (L u) • bscEigenvecTau := hcol_of hO
      calc (∑ u : U, (pU u).toReal • L u)
          = ∑ u : U, (pU u).toReal • (inner ℝ bscEigenvecTau (L u) • bscEigenvecTau) :=
            Finset.sum_congr rfl fun u _ ↦ by conv_lhs => rw [hcol u]
        _ = (∑ u : U, (pU u).toReal * inner ℝ bscEigenvecTau (L u)) • bscEigenvecTau := by
            simp_rw [smul_smul, ← Finset.sum_smul]
        _ = 0 := by rw [hs0, zero_smul]

/-- Orthogonal BSC objective identity: when `∀ u, L u ⊥ √P_X`,
`-qcqpCost V pU L = λ_V * ∑ u, P_U(u) ⟪τ, L_u⟫^2`. -/
theorem neg_qcqpCost_bsc_eq_of_orthog {U : Type*} [Fintype U] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (pU : PMF U) {L : U → EuclideanSpace ℝ Bool}
    (hOrth : ∀ u : U, inner ℝ (sqrtPMF (PMF.uniformFintype Bool)) (L u) = 0) :
    -qcqpCost (dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1)) pU L =
      bscGramEigenval p * ∑ u : U, (pU u).toReal * (inner ℝ bscEigenvecTau (L u)) ^ 2 := by
  rw [qcqpCost_def, neg_neg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [quadFormVal_dtmGramMatrix_bsc, hOrth u, zero_pow two_ne_zero, zero_add]; ring

/-- Scaled closed-form BSWC QCQP optimal value for thresholds `(rBound, θBound)`. -/
def bscQCQPCap (p q rBound θBound : ℝ) : ℝ :=
  if bscGramEigenval q * rBound ≤ θBound then rBound * bscGramEigenval p
  else (θBound / bscGramEigenval q) * bscGramEigenval p

/-- Definitional unfolding of `bscQCQPCap`. -/
lemma bscQCQPCap_def (p q rBound θBound : ℝ) : bscQCQPCap p q rBound θBound =
    if bscGramEigenval q * rBound ≤ θBound then rBound * bscGramEigenval p
    else (θBound / bscGramEigenval q) * bscGramEigenval p := by rfl

/-- Approximate BSWC secrecy capacity Eq. (26) with `δ = Θ / R`. -/
def bscApproxSecrecyCap (p q R Θ ε : ℝ) : ℝ :=
  if bscGramEigenval q ≤ Θ / R then (2 / ε ^ 2) * R * bscGramEigenval p
  else (2 / ε ^ 2) * (Θ / bscGramEigenval q) * bscGramEigenval p

/-- Definitional unfolding of `bscApproxSecrecyCap`. -/
lemma bscApproxSecrecyCap_def (p q R Θ ε : ℝ) : bscApproxSecrecyCap p q R Θ ε =
    if bscGramEigenval q ≤ Θ / R then (2 / ε ^ 2) * R * bscGramEigenval p
    else (2 / ε ^ 2) * (Θ / bscGramEigenval q) * bscGramEigenval p := by rfl

/-- Equivalence between `bscApproxSecrecyCap` and `bscQCQPCap` at `(2 * R / ε ^ 2, 2 * Θ / ε ^ 2)`
for `0 < R` and `ε ≠ 0`. -/
theorem bscApproxSecrecyCap_eq_bscQCQPCap (p q : ℝ) {R : ℝ} (hR : 0 < R) (Θ : ℝ) {ε : ℝ}
    (hε : ε ≠ 0) :
    bscApproxSecrecyCap p q R Θ ε = bscQCQPCap p q (2 * R / ε ^ 2) (2 * Θ / ε ^ 2) := by
  have h2ε : 0 < 2 / ε ^ 2 := div_pos two_pos (sq_pos_iff.mpr hε)
  have hiff : bscGramEigenval q ≤ Θ / R ↔
      bscGramEigenval q * (2 * R / ε ^ 2) ≤ 2 * Θ / ε ^ 2 := by
    rw [le_div_iff₀ hR, ← mul_le_mul_iff_right₀ h2ε]
    constructor <;> intro h <;> linarith [show bscGramEigenval q * R * (2 / ε ^ 2) =
      bscGramEigenval q * (2 * R / ε ^ 2) by ring, show Θ * (2 / ε ^ 2) = 2 * Θ / ε ^ 2 by ring]
  rw [bscApproxSecrecyCap_def, bscQCQPCap_def]
  by_cases h₁ : bscGramEigenval q ≤ Θ / R
  · have h₂ := hiff.mp h₁; simp only [h₁, h₂, ↓reduceIte]; ring
  · have h₂ : ¬(bscGramEigenval q * (2 * R / ε ^ 2) ≤ 2 * Θ / ε ^ 2) :=
      fun hc ↦ h₁ (hiff.mpr hc)
    simp only [h₁, h₂, ↓reduceIte]; ring

/-- Rescaled Eq. (23)–(25) value `(ε^2 / 2) * bscApproxSecrecyCap p q R Θ ε` when `ε ≠ 0`. -/
theorem half_sq_mul_bscApproxSecrecyCap (p q R Θ : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    (ε ^ 2 / 2) * bscApproxSecrecyCap p q R Θ ε =
      if bscGramEigenval q ≤ Θ / R then R * bscGramEigenval p
      else (Θ / bscGramEigenval q) * bscGramEigenval p := by
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  rw [bscApproxSecrecyCap_def]; split_ifs <;> field_simp [hε2]

/-- Collinear perturbation family `L u = s u • bscEigenvecTau` supported on two distinct symbols
`u₀ ≠ u₁` with `pU u₀ ≠ 0`, `pU u₁ ≠ 0`, zero mean `∑ u, pU(u) s(u) = 0`, and second moment `c`.
-/
def bscCollinearPerturbation {U : Type*} [DecidableEq U] (pU : PMF U) (u₀ u₁ : U) (c : ℝ) :
    U → EuclideanSpace ℝ Bool :=
  let a := (pU u₀).toReal; let b := (pU u₁).toReal
  fun u ↦
    if u = u₀ then √(c * b / (a * (a + b))) • bscEigenvecTau
    else if u = u₁ then (-√(c * a / (b * (a + b)))) • bscEigenvecTau
    else 0

private lemma bscCollinearPerturbation_orthog {U : Type*} [DecidableEq U] (pU : PMF U) (u₀ u₁ : U)
    (c : ℝ) (u : U) :
    inner ℝ (sqrtPMF (PMF.uniformFintype Bool)) (bscCollinearPerturbation pU u₀ u₁ c u) = 0 := by
  dsimp [bscCollinearPerturbation]; split_ifs <;> simp [real_inner_smul_right]

private lemma bscCollinearPerturbation_moments {U : Type*} [Fintype U] [DecidableEq U] {pU : PMF U}
    {u₀ u₁ : U} (hu : u₀ ≠ u₁) (hp₀ : pU u₀ ≠ 0) (hp₁ : pU u₁ ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    (∑ u : U, (pU u).toReal * inner ℝ bscEigenvecTau (bscCollinearPerturbation pU u₀ u₁ c u) = 0)
      ∧ (∑ u : U, (pU u).toReal *
        (inner ℝ bscEigenvecTau (bscCollinearPerturbation pU u₀ u₁ c u)) ^ 2 = c) := by
  let L := bscCollinearPerturbation pU u₀ u₁ c
  let a := (pU u₀).toReal; let b := (pU u₁).toReal
  have ha : 0 < a := ENNReal.toReal_pos hp₀ (pU.apply_ne_top u₀)
  have hb : 0 < b := ENNReal.toReal_pos hp₁ (pU.apply_ne_top u₁)
  have hab : 0 < a + b := add_pos ha hb
  have h1 (u : U) : u ∉ ({u₀, u₁} : Finset U) →
      (pU u).toReal * inner ℝ bscEigenvecTau (L u) = 0 := fun hmem ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    simp [L, bscCollinearPerturbation, hmem.1, hmem.2]
  have h2 (u : U) : u ∉ ({u₀, u₁} : Finset U) →
      (pU u).toReal * (inner ℝ bscEigenvecTau (L u)) ^ 2 = 0 := fun hmem ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    simp [L, bscCollinearPerturbation, hmem.1, hmem.2]
  have hτ : inner ℝ bscEigenvecTau bscEigenvecTau = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_bscEigenvecTau, one_pow]
  refine ⟨?_, ?_⟩
  · rw [← Finset.sum_subset (Finset.subset_univ _) fun u _ ↦ h1 u, Finset.sum_pair hu]
    simp only [L, bscCollinearPerturbation, ↓reduceIte, hu.symm, real_inner_smul_right, hτ,
      mul_one]
    have ha_eq : a * √(c * b / (a * (a + b))) = √(c * a * b / (a + b)) := by
      calc a * √(c * b / (a * (a + b)))
          = √(a ^ 2) * √(c * b / (a * (a + b))) := by rw [Real.sqrt_sq ha.le]
        _ = √(a ^ 2 * (c * b / (a * (a + b)))) := (Real.sqrt_mul (sq_nonneg a) _).symm
        _ = √(c * a * b / (a + b)) := by congr 1; field_simp [ha.ne']
    have hb_eq : b * √(c * a / (b * (a + b))) = √(c * a * b / (a + b)) := by
      calc b * √(c * a / (b * (a + b)))
          = √(b ^ 2) * √(c * a / (b * (a + b))) := by rw [Real.sqrt_sq hb.le]
        _ = √(b ^ 2 * (c * a / (b * (a + b)))) := (Real.sqrt_mul (sq_nonneg b) _).symm
        _ = √(c * a * b / (a + b)) := by congr 1; field_simp [hb.ne']
    change a * √(c * b / (a * (a + b))) + b * -√(c * a / (b * (a + b))) = 0
    rw [mul_neg, ha_eq, hb_eq, add_neg_cancel]
  · rw [← Finset.sum_subset (Finset.subset_univ _) fun u _ ↦ h2 u, Finset.sum_pair hu]
    simp only [L, bscCollinearPerturbation, ↓reduceIte, hu.symm, real_inner_smul_right, hτ,
      mul_one, neg_sq]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    change a * (c * b / (a * (a + b))) + b * (c * a / (b * (a + b))) = c
    field_simp [ha.ne', hb.ne', hab.ne']; ring

private lemma bscQCQP_budget_props (q rBound θBound : ℝ) (hr : 0 ≤ rBound) (hθ : 0 ≤ θBound) :
    let c := if bscGramEigenval q * rBound ≤ θBound then rBound else θBound / bscGramEigenval q
    0 ≤ c ∧ c ≤ rBound ∧ bscGramEigenval q * c ≤ θBound ∧
      ∀ p, c * bscGramEigenval p = bscQCQPCap p q rBound θBound := by
  dsimp only; simp_rw [bscQCQPCap_def]; split_ifs with h
  · exact ⟨hr, le_rfl, h, fun _ ↦ rfl⟩
  · have hq0 : 0 < bscGramEigenval q := lt_of_le_of_ne (bscGramEigenval_nonneg q) fun hz ↦
      h (by rw [← hz, zero_mul]; exact hθ)
    have hlt : θBound < bscGramEigenval q * rBound := lt_of_not_ge h
    exact ⟨div_nonneg hθ hq0.le, (div_le_iff₀ hq0).mpr (by linarith),
      by rw [mul_div_cancel₀ _ hq0.ne'], fun _ ↦ rfl⟩

/-- **Unconditional primal optimality for the BSC QCQP** (fixed `pU` with two support points
`u₀ ≠ u₁`): `bscCollinearPerturbation` achieves the exact maximum `bscQCQPCap p q rBound θBound`.
-/
theorem bsc_qcqp_primal_optimal {U : Type*} [Fintype U] [DecidableEq U] (p q : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {rBound θBound : ℝ} (hr : 0 ≤ rBound)
    (hθ : 0 ≤ θBound) {pU : PMF U} {u₀ u₁ : U} (hu : u₀ ≠ u₁) (hp₀ : pU u₀ ≠ 0)
    (hp₁ : pU u₁ ≠ 0) :
    let c := if bscGramEigenval q * rBound ≤ θBound then rBound else θBound / bscGramEigenval q
    let LStar := bscCollinearPerturbation pU u₀ u₁ c
    IsPrimalOptimal (dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1))
      (dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1))
      (PMF.uniformFintype Bool) rBound θBound pU LStar ∧
      -qcqpCost (dtmGramMatrix (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1)) pU
        LStar = bscQCQPCap p q rBound θBound := by
  intro c LStar
  obtain ⟨hc0, hcr, hcq, hcap⟩ := bscQCQP_budget_props q rBound θBound hr hθ
  obtain ⟨hm1, hm2⟩ := bscCollinearPerturbation_moments hu hp₀ hp₁ hc0
  have hFeas : IsQCQPFeasible (dtmGramMatrix (PMF.uniformFintype Bool)
      (binarySymmetricChannel q hq0 hq1)) (PMF.uniformFintype Bool) rBound θBound pU LStar :=
    (bsc_isQCQPFeasible_iff q hq0 hq1 rBound θBound pU LStar).mpr
      ⟨bscCollinearPerturbation_orthog pU u₀ u₁ c, hm1, hm2.le.trans hcr,
        (mul_le_mul_of_nonneg_left hm2.le (bscGramEigenval_nonneg q)).trans hcq⟩
  have hVal : -qcqpCost (dtmGramMatrix (PMF.uniformFintype Bool)
      (binarySymmetricChannel p hp0 hp1)) pU LStar = bscQCQPCap p q rBound θBound := by
    rw [neg_qcqpCost_bsc_eq_of_orthog p hp0 hp1 pU (bscCollinearPerturbation_orthog pU u₀ u₁ c),
      hm2, mul_comm, hcap p]
  refine ⟨(isPrimalOptimal_def _ _ _ _ _ _ _).mpr ⟨hFeas, fun L hL ↦ ?_⟩, hVal⟩
  obtain ⟨hLO, _, hLr, hLq⟩ := (bsc_isQCQPFeasible_iff q hq0 hq1 rBound θBound pU L).mp hL
  rw [← neg_le_neg_iff, neg_qcqpCost_bsc_eq_of_orthog p hp0 hp1 pU hLO, hVal, bscQCQPCap_def]
  split_ifs with hcond
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_right hLr (bscGramEigenval_nonneg p)
  · have hq_pos : 0 < bscGramEigenval q := lt_of_le_of_ne (bscGramEigenval_nonneg q) fun hz ↦
      hcond (by rw [← hz, zero_mul]; exact hθ)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀' hq_pos).mpr hLq) (bscGramEigenval_nonneg p)

/-- **Unconditional primal optimality of Eq. (26) (`bscApproxSecrecyCap`)** over all `(pU, L)` in
`IsLinearizedSecrecyFeasible` for any nontrivial finite auxiliary alphabet `U`. -/
theorem bsc_linearized_primal_optimal (U : Type*) [Fintype U] [Nontrivial U] (p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {R Θ ε : ℝ} (hR : 0 < R)
    (hΘ : 0 ≤ Θ) (hε : ε ≠ 0) :
    (∀ (pU : PMF U) (L : U → EuclideanSpace ℝ Bool),
      IsLinearizedSecrecyFeasible (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1)
        R Θ ε pU L →
      linearizedSecrecyObjective (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1)
        pU L ≤ bscApproxSecrecyCap p q R Θ ε) ∧
    (∃ (pU : PMF U) (LStar : U → EuclideanSpace ℝ Bool),
      IsLinearizedSecrecyFeasible (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1)
        R Θ ε pU LStar ∧
      linearizedSecrecyObjective (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1)
        pU LStar = bscApproxSecrecyCap p q R Θ ε) := by
  classical
  have hε2 : 0 < ε ^ 2 := sq_pos_iff.mpr hε
  have hr : 0 ≤ 2 * R / ε ^ 2 := by positivity
  have hθ : 0 ≤ 2 * Θ / ε ^ 2 := by positivity
  constructor
  · intro pU L hFeas
    have hq_feas := (isQCQPFeasible_dtmGramMatrix_iff (PMF.uniformFintype Bool)
      (binarySymmetricChannel q hq0 hq1) R Θ ε pU L).mpr hFeas
    obtain ⟨hLO, _, hLr, hLq⟩ :=
      (bsc_isQCQPFeasible_iff q hq0 hq1 (2 * R / ε ^ 2) (2 * Θ / ε ^ 2) pU L).mp hq_feas
    rw [← neg_neg (linearizedSecrecyObjective _ _ _ _), ← qcqpCost_dtmGramMatrix_eq,
      neg_qcqpCost_bsc_eq_of_orthog p hp0 hp1 pU hLO, bscApproxSecrecyCap_eq_bscQCQPCap p q hR Θ hε,
      bscQCQPCap_def]
    split_ifs with hcond
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right hLr (bscGramEigenval_nonneg p)
    · have hq_pos : 0 < bscGramEigenval q := lt_of_le_of_ne (bscGramEigenval_nonneg q) fun hz ↦
        hcond (by rw [← hz, zero_mul]; exact hθ)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀' hq_pos).mpr hLq) (bscGramEigenval_nonneg p)
  · obtain ⟨u₀, u₁, hu⟩ := exists_pair_ne U
    let pU : PMF U := (PMF.pure u₀).mix (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1) (PMF.pure u₁)
    have hp₀ : pU u₀ ≠ 0 := by simp [pU, PMF.mix_apply]
    have hp₁ : pU u₁ ≠ 0 := by simp [pU, PMF.mix_apply]
    obtain ⟨hOpt, hVal⟩ := bsc_qcqp_primal_optimal p q hp0 hp1 hq0 hq1 hr hθ hu hp₀ hp₁
    refine ⟨pU, _, (isQCQPFeasible_dtmGramMatrix_iff _ _ R Θ ε pU _).mp
      ((isPrimalOptimal_def _ _ _ _ _ _ _).mp hOpt).1, ?_⟩
    rw [← neg_neg (linearizedSecrecyObjective _ _ _ _), ← qcqpCost_dtmGramMatrix_eq, hVal,
      bscApproxSecrecyCap_eq_bscQCQPCap p q hR Θ hε]

end BSCOptimization
end Papers.arxiv_2403_13345
end
