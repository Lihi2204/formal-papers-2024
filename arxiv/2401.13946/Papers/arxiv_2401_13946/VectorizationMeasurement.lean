module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Xia Shang, Zi-Han Chen, Chao-Yang Lu,
   Jian-Wei Pan, Ming-Cheng Chen, "A polynomial-time dissipation-based quantum algorithm for
   solving the ground states of a class of classically hard Hamiltonians", arXiv:2401.13946,
   https://arxiv.org/abs/2401.13946. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Clifford
public import Papers.arxiv_2401_13946.Defs
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vectorization-Picture Measurement, Pauli Substitute Tables, Bell Amplitudes & Sampling Complexity

This module formalizes Section II.B, Section III.C, Appendix A, Appendix B, and Appendix D of
Shang–Chen–Lu–Pan–Chen (`arXiv:2401.13946`):

- **Expectation value formula (`Eq. (5)`, `Appendix A Eq. (a1)`)**:
  `⟨ρ|A|ρ⟩ = Tr(B (ρ ⊗ ρ)) / Tr(ρ²)` for Hermitian `ρ` with `Tr(ρ²) ≠ 0` and substitute operator
  `B = substituteOp A`, plus imaginary-part cancellation for Hermitian `A = ∑ g_i P_i`
  (`Eqs. (8)`–`(9)`).
- **Tensor factorization (`Eq. (7)`) and `2n`-qubit Pauli operators**: product factorization of
  `substituteOp` and unitarity of every `2n`-qubit Pauli substitute operator.
- **Complete Table 1 & Appendix B (Sets 1–4)**: all 16 two-qubit Pauli substitute operators,
  their exact Pauli expansions, explicit `4 × 4` matrices, `SWAP`-based quantum circuits,
  unitarity, and exact eigenvalue multiplicities via fourth-root-of-unity spectral projectors.
- **Hadamard test (Fig. 3) & Swap test (Fig. 4)**: exact ancilla measurement probabilities
  `2 p₀ - 1 = Re(Tr(Q σ))` and `2 p_s - 1 = Tr(ρ²)`.
- **Bell-basis amplitude formula (`Sec. III.C Eq. (dfgh)`)**:
  `⟨b_i | ρ⟩ = Tr(P_i ρ) / (2^{n/2} √(Tr(ρ²)))` and the `2^{-n}` variance reduction factor.
- **Measurement sampling complexity (`Appendix D Eqs. (m7)`–`(m13)`)**: Parseval identity for
  distinct Pauli decompositions, Bernoulli variance bounds, and delta-method bias/variance/MSE
  bounds yielding the sample complexity `N ≥ 2 / (γ² ε²) * (‖A‖₂² + m ‖A‖_F² / 2^{2n})`.

## Main definitions

* `Papers.arxiv_2401_13946.PauliLabel`, `pauliMatrix`, `nQubitPauli`: single-qubit and
  `n`-qubit Pauli operators built on `Cslib.Quantum.pauliX`, `pauliY`, `pauliZ`.
* `Papers.arxiv_2401_13946.twoQubitPauliSubst`, `tablePauliExpansion`, `tableExplicitMatrix`,
  `tableCircuitGates`: the 16 two-qubit Pauli substitute operators from Table 1 and Appendix B.
* `Papers.arxiv_2401_13946.hadamardTestUnitary`, `hadamardTestProbZero`: the Hadamard-test
  circuit (Fig. 3) and its ancilla `|0⟩` probability.
* `Papers.arxiv_2401_13946.bellPauliState`: the `4^n` orthonormal `2n`-qubit Bell basis states
  `(P_i ⊗ I) |Φ⁺⟩`.

## Main results

* `Papers.arxiv_2401_13946.expect_dmState_eq_trace_substituteOp_div_purity`: `Eq. (5)` /
  `Eq. (a1)`.
* `Papers.arxiv_2401_13946.substituteOp_factorizes`: `Eq. (7)`.
* `Papers.arxiv_2401_13946.twoQubitPauliSubst_eq_tablePauliExpansion`,
  `twoQubitPauliSubst_eq_tableExplicitMatrix`, `twoQubitPauliSubst_eq_tableCircuit`,
  `twoQubitPauliSubst_eigMult`: full verification of Table 1 and Appendix B Sets 1–4.
* `Papers.arxiv_2401_13946.hadamardTest_expectZ`, `swapTest_expectZ`: Fig. 3 and Fig. 4.
* `Papers.arxiv_2401_13946.inner_bellPauliState_dmState`: `Eq. (dfgh)`.
* `Papers.arxiv_2401_13946.measurement_sample_complexity`: `Eq. (m13)`.
-/

public section

namespace Papers.arxiv_2401_13946

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder Matrix.Norms.Frobenius

variable {ι : Type*}

/-! ### Expectation value formula (`Eq. (5)` and `Appendix A Eq. (a1)`) -/

/-- Numerator identity in Appendix A (`Eq. (a1)`): for Hermitian `ρ`,
`⟨vecRow ρ, A vecRow ρ⟩ = Tr(substituteOp A * (ρ ⊗ₖ ρ))`. -/
theorem inner_vecRow_toEuclideanCLM_eq_trace_substituteOp [Fintype ι] [DecidableEq ι]
    (A : Matrix (ι × ι) (ι × ι) ℂ) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    inner ℂ (vecRow ρ) (Matrix.toEuclideanCLM (𝕜 := ℂ) A (vecRow ρ)) =
      (substituteOp A * (ρ ⊗ₖ ρ)).trace := by
  have hρstar : ∀ i j : ι, (starRingEnd ℂ) (ρ i j) = ρ j i := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using congrFun (congrFun hρ.eq j) i
  rw [PiLp.inner_apply]
  have hclm : ∀ p : ι × ι, (Matrix.toEuclideanCLM (𝕜 := ℂ) A (vecRow ρ)).ofLp p =
      ∑ q : ι × ι, A p q * ρ q.1 q.2 := fun p ↦ by
    rw [toEuclideanCLM_apply_ofLp]
    simp [Matrix.mulVec, dotProduct, vecRow_apply]
  simp_rw [hclm, vecRow_apply, RCLike.inner_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Finset.sum_mul, hρstar]
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, substituteOp_apply,
    kroneckerMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc ∑ j : ι, ∑ k : ι, ∑ l : ι, A (i, j) (k, l) * ρ k l * ρ j i
      = ∑ j : ι, ∑ l : ι, ∑ k : ι, A (i, j) (k, l) * ρ k l * ρ j i :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ l : ι, ∑ j : ι, ∑ k : ι, A (i, j) (k, l) * ρ k l * ρ j i := Finset.sum_comm
    _ = ∑ l : ι, ∑ j : ι, ∑ k : ι, A (i, j) (k, l) * (ρ j i * ρ k l) := by
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ ?_
        ring

/-- **Main measurement identity (`Eq. (5)` / `Appendix A Eq. (a1)` of `arXiv:2401.13946`)**:
for any Hermitian matrix `ρ` with nonzero purity and any bipartite operator `A`,
`⟨ρ|A|ρ⟩ = Tr(B (ρ ⊗ ρ)) / Tr(ρ²)` where `B = substituteOp A`. -/
theorem expect_dmState_eq_trace_substituteOp_div_purity [Fintype ι] [DecidableEq ι]
    (A : Matrix (ι × ι) (ι × ι) ℂ) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian)
    (hp : purity ρ ≠ 0) :
    inner ℂ (dmState ρ) (Matrix.toEuclideanCLM (𝕜 := ℂ) A (dmState ρ)) =
      (substituteOp A * (ρ ⊗ₖ ρ)).trace / (ρ * ρ).trace := by
  have hnorm_sq : ‖vecRow ρ‖ ^ 2 = purity ρ := norm_vecRow_sq_of_isHermitian hρ
  have htr : (ρ * ρ).trace = ((‖vecRow ρ‖ ^ 2 : ℝ) : ℂ) := by
    rw [trace_sq_eq_purity hρ, hnorm_sq]
  have hnorm_ne : (‖vecRow ρ‖ : ℂ) ≠ 0 := by
    intro h0
    have hr : ‖vecRow ρ‖ = 0 := Complex.ofReal_eq_zero.mp h0
    rw [hr, zero_pow two_ne_zero] at hnorm_sq
    exact hp hnorm_sq.symm
  rw [dmState_eq_smul_vecRow, map_smul, inner_smul_left, inner_smul_right,
    inner_vecRow_toEuclideanCLM_eq_trace_substituteOp A hρ, htr]
  simp only [Complex.ofReal_inv, Complex.ofReal_pow, map_inv₀, Complex.conj_ofReal]
  field_simp [hnorm_ne]

/-- Corollary of `Eq. (5)` for any density matrix `ρ` on a nonempty finite space. -/
theorem expect_dmState_of_isDensityMatrix [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A : Matrix (ι × ι) (ι × ι) ℂ) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    inner ℂ (dmState ρ) (Matrix.toEuclideanCLM (𝕜 := ℂ) A (dmState ρ)) =
      (substituteOp A * (ρ ⊗ₖ ρ)).trace / (ρ * ρ).trace :=
  expect_dmState_eq_trace_substituteOp_div_purity A hρ.posSemidef.isHermitian
    (ne_of_gt (purity_pos_of_isDensityMatrix hρ))

/-- For Hermitian `A` and Hermitian `ρ`, `Tr(substituteOp A * (ρ ⊗ ρ))` has zero imaginary part
(Sec. II.B: imaginary parts of individual Pauli terms cancel). -/
theorem trace_substituteOp_mul_kronecker_im_zero [Fintype ι]
    {A : Matrix (ι × ι) (ι × ι) ℂ} (hA : A.IsHermitian)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    ((substituteOp A * (ρ ⊗ₖ ρ)).trace).im = 0 := by
  classical
  rw [← inner_vecRow_toEuclideanCLM_eq_trace_substituteOp A hρ]
  have hconj : (starRingEnd ℂ) (inner ℂ (vecRow ρ) (Matrix.toEuclideanCLM (𝕜 := ℂ) A (vecRow ρ))) =
      inner ℂ (vecRow ρ) (Matrix.toEuclideanCLM (𝕜 := ℂ) A (vecRow ρ)) := by
    rw [inner_conj_symm]
    have hadj : ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) A) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) A := by
      have hstar : star (Matrix.toEuclideanCLM (𝕜 := ℂ) A) = Matrix.toEuclideanCLM (𝕜 := ℂ) A := by
        rw [← map_star]
        exact congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) hA.eq
      exact hstar
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

/-- Imaginary-part cancellation for `Eqs. (8)`–`(9)`: if `A = ∑ i, g_i P_i` is Hermitian with real
weights `g_i`, then `Tr(B (ρ ⊗ ρ)) = ∑ i, g_i Re(Tr(Q_i (ρ ⊗ ρ)))`. -/
theorem trace_substituteOp_sum_eq_re [Fintype ι] {m : ℕ}
    (g : Fin m → ℝ) (P : Fin m → Matrix (ι × ι) (ι × ι) ℂ)
    (hA : (∑ i : Fin m, (g i : ℂ) • P i).IsHermitian)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    (substituteOp (∑ i : Fin m, (g i : ℂ) • P i) * (ρ ⊗ₖ ρ)).trace =
      ((∑ i : Fin m, g i * ((substituteOp (P i) * (ρ ⊗ₖ ρ)).trace).re : ℝ) : ℂ) := by
  have him := trace_substituteOp_mul_kronecker_im_zero hA hρ
  have hre : ((substituteOp (∑ i : Fin m, (g i : ℂ) • P i) * (ρ ⊗ₖ ρ)).trace).re =
      ∑ i : Fin m, g i * ((substituteOp (P i) * (ρ ⊗ₖ ρ)).trace).re := by
    simp only [substituteOp_sum, substituteOp_smul, Finset.sum_mul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  apply Complex.ext
  · rw [hre, Complex.ofReal_re]
  · rw [him, Complex.ofReal_im]

/-! ### Tensor-product factorization (`Eq. (7)`) and `n`-qubit Pauli operators -/

/-- **Tensor-product factorization of the substitute operator (`Eq. (7)` of `arXiv:2401.13946`)**:
if an operator `A` on `n`-qubit pairs factors sitewise as `∏ r, A_r`, then its substitute
operator `B = substituteOp A` factors sitewise as `∏ r, substituteOp (A_r)`. -/
theorem substituteOp_factorizes {n : ℕ}
    (A : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ)
    (A_site : Fin n → Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (hfac : ∀ x y z w : Fin n → Bool,
      A (x, y) (z, w) = ∏ r : Fin n, A_site r (x r, y r) (z r, w r))
    (x w y z : Fin n → Bool) :
    substituteOp A (x, w) (y, z) =
      ∏ r : Fin n, substituteOp (A_site r) (x r, w r) (y r, z r) := by
  rw [substituteOp_apply, hfac x y z w]
  refine Finset.prod_congr rfl fun r _ ↦ (substituteOp_apply (A_site r) _ _ _ _).symm

/-- Single-qubit Pauli labels `{I, X, Y, Z}`. -/
inductive PauliLabel : Type
  | I | X | Y | Z
  deriving DecidableEq

/-- `Fintype` instance on the 4 single-qubit Pauli labels. -/
instance instFintypePauliLabel : Fintype PauliLabel where
  elems := {.I, .X, .Y, .Z}
  complete := fun p ↦ by cases p <;> simp

@[simp] theorem card_pauliLabel : Fintype.card PauliLabel = 4 := by decide

/-- Single-qubit Pauli matrices on `Bool` (`1`, `Cslib.Quantum.pauliX`, `pauliY`, `pauliZ`). -/
noncomputable def pauliMatrix : PauliLabel → Matrix Bool Bool ℂ
  | .I => 1
  | .X => Cslib.Quantum.pauliX
  | .Y => Cslib.Quantum.pauliY
  | .Z => Cslib.Quantum.pauliZ

/-- Every single-qubit Pauli matrix is Hermitian. -/
theorem pauliMatrix_isHermitian (p : PauliLabel) : (pauliMatrix p).IsHermitian := by
  cases p
  · exact Matrix.isHermitian_one
  · exact pauliX_isHermitian
  · exact pauliY_isHermitian
  · exact pauliZ_isHermitian

/-- Every single-qubit Pauli matrix squares to the identity. -/
theorem pauliMatrix_mul_self (p : PauliLabel) : pauliMatrix p * pauliMatrix p = 1 := by
  cases p
  · exact Matrix.one_mul 1
  · exact pauliX_mul_self
  · exact pauliY_mul_self
  · exact pauliZ_mul_self

/-- Every single-qubit Pauli matrix is unitary. -/
theorem pauliMatrix_mem_unitaryGroup (p : PauliLabel) :
    pauliMatrix p ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, (pauliMatrix_isHermitian p).eq]
  exact pauliMatrix_mul_self p

/-- Hilbert–Schmidt orthogonality of single-qubit Pauli matrices: `Tr(σ_p σ_q) = 2 δ_{p,q}`. -/
theorem trace_pauliMatrix_mul (p q : PauliLabel) :
    (pauliMatrix p * pauliMatrix q).trace = if p = q then 2 else 0 := by
  cases p <;> cases q <;>
    simp [pauliMatrix, Matrix.trace, Matrix.mul_apply, pauliX_apply, pauliY_apply, pauliZ_apply]
    <;> ring

/-- Transpose of a single-qubit Pauli matrix: `Yᵀ = -Y`, and `Pᵀ = P` for `I, X, Z`. -/
theorem pauliMatrix_transpose (p : PauliLabel) :
    (pauliMatrix p)ᵀ = if p = .Y then -(pauliMatrix p) else pauliMatrix p := by
  cases p <;> ext b c <;> cases b <;> cases c <;>
    simp [pauliMatrix, pauliX_apply, pauliY_apply, pauliZ_apply]

/-- Equation lemma for `pauliMatrix .I`. -/
theorem pauliMatrix_I : pauliMatrix .I = 1 := by rfl

/-- Equation lemma for `pauliMatrix .X`. -/
theorem pauliMatrix_X : pauliMatrix .X = pauliX := by rfl

/-- Equation lemma for `pauliMatrix .Y`. -/
theorem pauliMatrix_Y : pauliMatrix .Y = pauliY := by rfl

/-- Equation lemma for `pauliMatrix .Z`. -/
theorem pauliMatrix_Z : pauliMatrix .Z = pauliZ := by rfl

/-- An `n`-qubit Pauli string operator `P = ⨂_{r=1}^n σ_{p_r}`. -/
noncomputable def nQubitPauli {n : ℕ} (p : Fin n → PauliLabel) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y ↦ ∏ r : Fin n, pauliMatrix (p r) (x r) (y r)

/-- Entrywise formula for `nQubitPauli`. -/
theorem nQubitPauli_apply {n : ℕ} (p : Fin n → PauliLabel) (x y : Fin n → Bool) :
    nQubitPauli p x y = ∏ r : Fin n, pauliMatrix (p r) (x r) (y r) := by rfl

/-- Every `n`-qubit Pauli operator is Hermitian. -/
theorem nQubitPauli_isHermitian {n : ℕ} (p : Fin n → PauliLabel) :
    (nQubitPauli p).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, nQubitPauli_apply, star_prod]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simpa [Matrix.conjTranspose_apply] using
    congrFun (congrFun (pauliMatrix_isHermitian (p r)).eq (x r)) (y r)

/-- Multiplication of `n`-qubit Pauli operators factors sitewise. -/
theorem nQubitPauli_mul_apply {n : ℕ} (p q : Fin n → PauliLabel) (x z : Fin n → Bool) :
    (nQubitPauli p * nQubitPauli q) x z =
      ∏ r : Fin n, (pauliMatrix (p r) * pauliMatrix (q r)) (x r) (z r) := by
  simp only [Matrix.mul_apply, nQubitPauli_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun r b ↦ pauliMatrix (p r) (x r) b * pauliMatrix (q r) b (z r)).symm

/-- Every `n`-qubit Pauli operator squares to the identity. -/
theorem nQubitPauli_mul_self {n : ℕ} (p : Fin n → PauliLabel) :
    nQubitPauli p * nQubitPauli p = 1 := by
  ext x z
  rw [nQubitPauli_mul_apply]
  simp only [pauliMatrix_mul_self, Matrix.one_apply]
  by_cases hxz : x = z
  · subst hxz; simp
  · rw [ite_eq_right hxz]
    have hex : ∃ r : Fin n, x r ≠ z r := by
      by_contra hall; push Not at hall; exact hxz (funext hall)
    rcases hex with ⟨r, hr⟩
    exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)

/-- Every `n`-qubit Pauli operator is unitary. -/
theorem nQubitPauli_mem_unitaryGroup {n : ℕ} (p : Fin n → PauliLabel) :
    nQubitPauli p ∈ unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, (nQubitPauli_isHermitian p).eq]
  exact nQubitPauli_mul_self p

/-- Hilbert–Schmidt orthogonality of `n`-qubit Pauli operators: `Tr(P_p P_q) = 2^n δ_{p,q}`. -/
theorem trace_nQubitPauli_mul {n : ℕ} (p q : Fin n → PauliLabel) :
    (nQubitPauli p * nQubitPauli q).trace = if p = q then (2 : ℂ) ^ n else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, nQubitPauli_mul_apply]
  rw [← Fintype.prod_sum (fun r b ↦ (pauliMatrix (p r) * pauliMatrix (q r)) b b)]
  have hsite : ∀ r : Fin n,
      ∑ b : Bool, (pauliMatrix (p r) * pauliMatrix (q r)) b b =
        if p r = q r then (2 : ℂ) else 0 := fun r ↦ by
    simpa [Matrix.trace, Matrix.diag_apply] using trace_pauliMatrix_mul (p r) (q r)
  simp_rw [hsite]
  by_cases hpq : p = q
  · subst hpq; simp
  · rw [ite_eq_right hpq]
    have hex : ∃ r : Fin n, p r ≠ q r := by
      by_contra hall; push Not at hall; exact hpq (funext hall)
    rcases hex with ⟨r, hr⟩
    exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)

/-- Every `2n`-qubit Pauli substitute operator `Q = substituteOp (P_p ⊗ P_q)` is unitary
(Sec. II.B of `arXiv:2401.13946`). -/
theorem substituteOp_nQubitPauli_mem_unitaryGroup {n : ℕ} (p q : Fin n → PauliLabel) :
    substituteOp (nQubitPauli p ⊗ₖ nQubitPauli q) ∈
      unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  substituteOp_kronecker_mem_unitaryGroup
    (nQubitPauli_mem_unitaryGroup p) (nQubitPauli_mem_unitaryGroup q)

/-! ### Complete Table 1 and Appendix B (Sets 1–4): All 16 two-qubit Pauli substitute operators -/

/-- Two-qubit Pauli operator `A = σ_p ⊗ σ_q`. -/
noncomputable def twoQubitPauli (p q : PauliLabel) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  pauliMatrix p ⊗ₖ pauliMatrix q

/-- Two-qubit Pauli substitute operator `B = substituteOp (σ_p ⊗ σ_q)` (Table 1 & Appendix B). -/
noncomputable def twoQubitPauliSubst (p q : PauliLabel) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  substituteOp (twoQubitPauli p q)

/-- Every one of the 16 two-qubit Pauli substitute operators is unitary (Table 1). -/
theorem twoQubitPauliSubst_mem_unitaryGroup (p q : PauliLabel) :
    twoQubitPauliSubst p q ∈ unitaryGroup (Bool × Bool) ℂ :=
  substituteOp_kronecker_mem_unitaryGroup
    (pauliMatrix_mem_unitaryGroup p) (pauliMatrix_mem_unitaryGroup q)

/-- Explicit Pauli expansion of all 16 two-qubit Pauli substitute operators from Table 1 and
Appendix B (Sets 1–4) of `arXiv:2401.13946`. -/
noncomputable def tablePauliExpansion (p q : PauliLabel) :
    Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  let h : ℂ := (2 : ℂ)⁻¹
  let hi : ℂ := h * Complex.I
  match p, q with
  | .I, .I => h • twoQubitPauli .I .I + h • twoQubitPauli .X .X +
              h • twoQubitPauli .Y .Y + h • twoQubitPauli .Z .Z
  | .X, .X => h • twoQubitPauli .I .I + h • twoQubitPauli .X .X -
              h • twoQubitPauli .Y .Y - h • twoQubitPauli .Z .Z
  | .Y, .Y => -h • twoQubitPauli .I .I + h • twoQubitPauli .X .X -
              h • twoQubitPauli .Y .Y + h • twoQubitPauli .Z .Z
  | .Z, .Z => h • twoQubitPauli .I .I - h • twoQubitPauli .X .X -
              h • twoQubitPauli .Y .Y + h • twoQubitPauli .Z .Z
  | .I, .X => h • twoQubitPauli .I .X + h • twoQubitPauli .X .I +
              hi • twoQubitPauli .Y .Z - hi • twoQubitPauli .Z .Y
  | .X, .I => h • twoQubitPauli .I .X + h • twoQubitPauli .X .I -
              hi • twoQubitPauli .Y .Z + hi • twoQubitPauli .Z .Y
  | .Y, .Z => -hi • twoQubitPauli .I .X + hi • twoQubitPauli .X .I +
              h • twoQubitPauli .Y .Z + h • twoQubitPauli .Z .Y
  | .Z, .Y => -hi • twoQubitPauli .I .X + hi • twoQubitPauli .X .I -
              h • twoQubitPauli .Y .Z - h • twoQubitPauli .Z .Y
  | .I, .Y => -h • twoQubitPauli .I .Y + hi • twoQubitPauli .X .Z -
              h • twoQubitPauli .Y .I - hi • twoQubitPauli .Z .X
  | .Y, .I => h • twoQubitPauli .I .Y + hi • twoQubitPauli .X .Z +
              h • twoQubitPauli .Y .I - hi • twoQubitPauli .Z .X
  | .X, .Z => hi • twoQubitPauli .I .Y + h • twoQubitPauli .X .Z -
              hi • twoQubitPauli .Y .I + h • twoQubitPauli .Z .X
  | .Z, .X => -hi • twoQubitPauli .I .Y + h • twoQubitPauli .X .Z +
              hi • twoQubitPauli .Y .I + h • twoQubitPauli .Z .X
  | .I, .Z => h • twoQubitPauli .I .Z + hi • twoQubitPauli .X .Y -
              hi • twoQubitPauli .Y .X + h • twoQubitPauli .Z .I
  | .Z, .I => h • twoQubitPauli .I .Z - hi • twoQubitPauli .X .Y +
              hi • twoQubitPauli .Y .X + h • twoQubitPauli .Z .I
  | .X, .Y => hi • twoQubitPauli .I .Z - h • twoQubitPauli .X .Y -
              h • twoQubitPauli .Y .X - hi • twoQubitPauli .Z .I
  | .Y, .X => hi • twoQubitPauli .I .Z + h • twoQubitPauli .X .Y +
              h • twoQubitPauli .Y .X - hi • twoQubitPauli .Z .I

/-- Verification of all 16 Pauli expansions in Table 1 and Appendix B (Sets 1–4). -/
theorem twoQubitPauliSubst_eq_tablePauliExpansion (p q : PauliLabel) :
    twoQubitPauliSubst p q = tablePauliExpansion p q := by
  cases p <;> cases q <;> ext ⟨a, b⟩ ⟨c, d⟩ <;>
    cases a <;> cases b <;> cases c <;> cases d <;>
    apply Complex.ext <;>
    simp [twoQubitPauliSubst, twoQubitPauli, tablePauliExpansion, substituteOp_apply,
      pauliMatrix, pauliX_apply, pauliY_apply, pauliZ_apply, kroneckerMap_apply] <;>
    norm_num

/-- Helper building a `4 × 4` matrix indexed by `Bool × Bool` from its 16 entries in
computational order `(false,false), (false,true), (true,false), (true,true)`. -/
def mat4 (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : ℂ) :
    Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun r c ↦ match r, c with
    | (false, false), (false, false) => a00 | (false, false), (false, true) => a01
    | (false, false), (true, false)  => a02 | (false, false), (true, true)  => a03
    | (false, true),  (false, false) => a10 | (false, true),  (false, true) => a11
    | (false, true),  (true, false)  => a12 | (false, true),  (true, true)  => a13
    | (true, false),  (false, false) => a20 | (true, false),  (false, true) => a21
    | (true, false),  (true, false)  => a22 | (true, false),  (true, true)  => a23
    | (true, true),   (false, false) => a30 | (true, true),   (false, true) => a31
    | (true, true),   (true, false)  => a32 | (true, true),   (true, true)  => a33

/-- The 16 explicit `4 × 4` matrices listed in Appendix B (Sets 1–4) of `arXiv:2401.13946`. -/
def tableExplicitMatrix (p q : PauliLabel) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  let i := Complex.I
  match p, q with
  | .I, .I => mat4 1 0 0 0  0 0 1 0  0 1 0 0  0 0 0 1
  | .X, .X => mat4 0 0 0 1  0 1 0 0  0 0 1 0  1 0 0 0
  | .Y, .Y => mat4 0 0 0 1  0 (-1) 0 0  0 0 (-1) 0  1 0 0 0
  | .Z, .Z => mat4 1 0 0 0  0 0 (-1) 0  0 (-1) 0 0  0 0 0 1
  | .I, .X => mat4 0 0 1 0  1 0 0 0  0 0 0 1  0 1 0 0
  | .X, .I => mat4 0 1 0 0  0 0 0 1  1 0 0 0  0 0 1 0
  | .Y, .Z => mat4 0 (-i) 0 0  0 0 0 i  i 0 0 0  0 0 (-i) 0
  | .Z, .Y => mat4 0 0 i 0  (-i) 0 0 0  0 0 0 (-i)  0 i 0 0
  | .I, .Y => mat4 0 0 i 0  (-i) 0 0 0  0 0 0 i  0 (-i) 0 0
  | .Y, .I => mat4 0 (-i) 0 0  0 0 0 (-i)  i 0 0 0  0 0 i 0
  | .X, .Z => mat4 0 1 0 0  0 0 0 (-1)  1 0 0 0  0 0 (-1) 0
  | .Z, .X => mat4 0 0 1 0  1 0 0 0  0 0 0 (-1)  0 (-1) 0 0
  | .I, .Z => mat4 1 0 0 0  0 0 (-1) 0  0 1 0 0  0 0 0 (-1)
  | .Z, .I => mat4 1 0 0 0  0 0 1 0  0 (-1) 0 0  0 0 0 (-1)
  | .X, .Y => mat4 0 0 0 i  0 (-i) 0 0  0 0 i 0  (-i) 0 0 0
  | .Y, .X => mat4 0 0 0 (-i)  0 (-i) 0 0  0 0 i 0  i 0 0 0

/-- Verification of all 16 explicit `4 × 4` matrices in Appendix B (Sets 1–4). -/
theorem twoQubitPauliSubst_eq_tableExplicitMatrix (p q : PauliLabel) :
    twoQubitPauliSubst p q = tableExplicitMatrix p q := by
  cases p <;> cases q <;> ext ⟨a, b⟩ ⟨c, d⟩ <;>
    cases a <;> cases b <;> cases c <;> cases d <;>
    simp [twoQubitPauliSubst, twoQubitPauli, tableExplicitMatrix, mat4, substituteOp_apply,
      pauliMatrix, pauliX_apply, pauliY_apply, pauliZ_apply, kroneckerMap_apply]

/-- Single-qubit gate pairs `(G₁, G₂)` preceding `SWAP` in the 16 quantum circuits of Appendix B
(Sets 1–4): the circuit implements `SWAP * (G₁ ⊗ G₂)`. -/
noncomputable def tableCircuitGates (p q : PauliLabel) : Matrix Bool Bool ℂ × Matrix Bool Bool ℂ :=
  let i := Complex.I
  match p, q with
  | .I, .I => (1, 1)
  | .X, .X => (pauliX, pauliX)
  | .Y, .Y => (i • pauliY, i • pauliY)
  | .Z, .Z => (pauliZ, pauliZ)
  | .I, .X => (pauliX, 1)
  | .X, .I => (1, pauliX)
  | .Y, .Z => (pauliZ, pauliY)
  | .Z, .Y => (i • pauliY, i • pauliZ)
  | .I, .Y => (-pauliY, 1)
  | .Y, .I => (1, pauliY)
  | .X, .Z => (pauliZ, pauliX)
  | .Z, .X => (pauliX, pauliZ)
  | .I, .Z => (pauliZ, 1)
  | .Z, .I => (1, pauliZ)
  | .X, .Y => (i • pauliY, i • pauliX)
  | .Y, .X => (pauliX, pauliY)

/-- Verification of all 16 quantum circuits in Appendix B (Sets 1–4):
`twoQubitPauliSubst p q = swapMatrix Bool * (G₁ ⊗ₖ G₂)`. -/
theorem twoQubitPauliSubst_eq_tableCircuit (p q : PauliLabel) :
    twoQubitPauliSubst p q =
      swapMatrix Bool * ((tableCircuitGates p q).1 ⊗ₖ (tableCircuitGates p q).2) := by
  rw [twoQubitPauliSubst, twoQubitPauli, substituteOp_kronecker]
  congr 1
  rw [pauliMatrix_transpose]
  cases p <;> cases q <;> ext ⟨a, b⟩ ⟨c, d⟩ <;>
    cases a <;> cases b <;> cases c <;> cases d <;>
    simp [tableCircuitGates, pauliMatrix, pauliX_apply, pauliY_apply, pauliZ_apply,
      kroneckerMap_apply]

/-- Algebraic square identity for any substitute operator `B = swapMatrix * (Nᵀ ⊗ M)`:
`B * B = (M * Nᵀ) ⊗ (Nᵀ * M)`. -/
private theorem subst_kronecker_sq [Fintype ι] (M N : Matrix ι ι ℂ) :
    substituteOp (M ⊗ₖ N) * substituteOp (M ⊗ₖ N) = (M * Nᵀ) ⊗ₖ (Nᵀ * M) := by
  classical
  rw [substituteOp_kronecker]
  calc swapMatrix ι * (Nᵀ ⊗ₖ M) * (swapMatrix ι * (Nᵀ ⊗ₖ M))
      = (swapMatrix ι * (Nᵀ ⊗ₖ M) * swapMatrix ι) * (Nᵀ ⊗ₖ M) := by simp only [Matrix.mul_assoc]
    _ = (M ⊗ₖ Nᵀ) * (Nᵀ ⊗ₖ M) := by rw [swapMatrix_mul_kronecker_mul_swapMatrix]
    _ = (M * Nᵀ) ⊗ₖ (Nᵀ * M) := (Matrix.mul_kronecker_mul M Nᵀ Nᵀ M).symm

/-- Spectral projection onto the `μ`-eigenspace of a matrix `B` satisfying `B⁴ = 1`, for
fourth roots of unity `μ ∈ {1, -1, I, -I}`. -/
noncomputable def fourthRootProj (B : Matrix (Bool × Bool) (Bool × Bool) ℂ) (μ : ℂ) :
    Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  ((4 : ℂ)⁻¹) • (1 + μ⁻¹ • B + (μ ^ 2)⁻¹ • (B * B) + (μ ^ 3)⁻¹ • (B * B * B))

private theorem pauli_mul_transpose_sq (p q : PauliLabel) :
    (pauliMatrix p * (pauliMatrix q)ᵀ) * (pauliMatrix p * (pauliMatrix q)ᵀ) =
      if p = q ∨ p = .I ∨ q = .I then 1 else -1 := by
  rw [pauliMatrix_transpose]
  cases p <;> cases q <;> ext a b <;> cases a <;> cases b <;>
    simp [pauliMatrix, Matrix.mul_apply, pauliX_apply, pauliY_apply, pauliZ_apply]

/-- Every two-qubit Pauli substitute operator satisfies `B⁴ = 1`. -/
theorem twoQubitPauliSubst_pow_four (p q : PauliLabel) :
    twoQubitPauliSubst p q ^ 4 = 1 := by
  have hsq := subst_kronecker_sq (pauliMatrix p) (pauliMatrix q)
  have h4 : twoQubitPauliSubst p q ^ 4 =
      (twoQubitPauliSubst p q * twoQubitPauliSubst p q) *
        (twoQubitPauliSubst p q * twoQubitPauliSubst p q) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [h4, twoQubitPauliSubst, twoQubitPauli, hsq, ← Matrix.mul_kronecker_mul]
  have h1 := pauli_mul_transpose_sq p q
  have h2 : ((pauliMatrix q)ᵀ * pauliMatrix p) * ((pauliMatrix q)ᵀ * pauliMatrix p) =
      if p = q ∨ p = .I ∨ q = .I then 1 else -1 := by
    rw [pauliMatrix_transpose]
    cases p <;> cases q <;> ext a b <;> cases a <;> cases b <;>
      simp [pauliMatrix, Matrix.mul_apply, pauliX_apply, pauliY_apply, pauliZ_apply]
  rw [h1, h2]
  split_ifs
  · exact Matrix.one_kronecker_one
  · ext ⟨a, b⟩ ⟨c, d⟩
    by_cases h1 : a = c <;> by_cases h2 : b = d <;>
      simp [kroneckerMap_apply, Matrix.one_apply, h1, h2]

/-- For `B = twoQubitPauliSubst p q` and any fourth root of unity `μ` (`μ⁴ = 1`),
`fourthRootProj B μ` is an eigenprojection: `B * P_μ = μ • P_μ`. -/
theorem twoQubitPauliSubst_mul_fourthRootProj (p q : PauliLabel) {μ : ℂ} (hμ : μ ^ 4 = 1) :
    twoQubitPauliSubst p q * fourthRootProj (twoQubitPauliSubst p q) μ =
      μ • fourthRootProj (twoQubitPauliSubst p q) μ := by
  set B := twoQubitPauliSubst p q
  have hB4 : B * B * B * B = 1 := by
    have h := twoQubitPauliSubst_pow_four p q
    simpa [pow_succ, mul_assoc] using h
  have hμne : μ ≠ 0 := by intro h0; rw [h0] at hμ; norm_num at hμ
  have hc1 : μ * (4 : ℂ)⁻¹ = (4 : ℂ)⁻¹ * (μ ^ 3)⁻¹ := by
    have hpow : μ * μ ^ 3 = 1 := by simpa [pow_succ'] using hμ
    have hinv : (μ ^ 3)⁻¹ = μ := inv_eq_of_mul_eq_one_left hpow
    rw [hinv, mul_comm]
  have hc2 : μ * (4 : ℂ)⁻¹ * μ⁻¹ = (4 : ℂ)⁻¹ := by field_simp [hμne]
  have hc3 : μ * (4 : ℂ)⁻¹ * (μ ^ 2)⁻¹ = (4 : ℂ)⁻¹ * μ⁻¹ := by field_simp [hμne]
  have hc4 : μ * (4 : ℂ)⁻¹ * (μ ^ 3)⁻¹ = (4 : ℂ)⁻¹ * (μ ^ 2)⁻¹ := by field_simp [hμne]
  simp only [fourthRootProj, Matrix.mul_smul, smul_smul, mul_add, Matrix.mul_one, ← mul_assoc, hB4,
    smul_add]
  rw [hc2, hc3, hc4, hc1]
  abel

private theorem trace_pauliMatrix_transpose_mul (p q : PauliLabel) :
    ((pauliMatrix q)ᵀ * pauliMatrix p).trace =
      if p = q then (if p = .Y then -2 else 2) else 0 := by
  rw [pauliMatrix_transpose]
  cases p <;> cases q <;>
    simp [Matrix.trace_neg, trace_pauliMatrix_mul]

/-- Exact traces of `B`, `B²`, and `B³` for all 16 two-qubit Pauli substitute operators. -/
private theorem twoQubitPauliSubst_traces (p q : PauliLabel) :
    let B := twoQubitPauliSubst p q
    B.trace = (if p = q then (if p = .Y then -2 else 2) else 0) ∧
    (B * B).trace = (if p = q then 4 else 0) ∧
    (B * B * B).trace = (if p = q then (if p = .Y then -2 else 2) else 0) := by
  intro B
  have hB : B = swapMatrix Bool * ((pauliMatrix q)ᵀ ⊗ₖ pauliMatrix p) := by
    rw [show B = twoQubitPauliSubst p q from rfl, twoQubitPauliSubst, twoQubitPauli,
      substituteOp_kronecker]
  have hB2 : B * B = (pauliMatrix p * (pauliMatrix q)ᵀ) ⊗ₖ ((pauliMatrix q)ᵀ * pauliMatrix p) :=
    subst_kronecker_sq (pauliMatrix p) (pauliMatrix q)
  have hB3 : B * B * B = swapMatrix Bool *
      (((pauliMatrix q)ᵀ * pauliMatrix p * (pauliMatrix q)ᵀ) ⊗ₖ
        (pauliMatrix p * (pauliMatrix q)ᵀ * pauliMatrix p)) := by
    rw [hB2, hB]
    have hsw : ((pauliMatrix p * (pauliMatrix q)ᵀ) ⊗ₖ ((pauliMatrix q)ᵀ * pauliMatrix p)) *
        swapMatrix Bool =
        swapMatrix Bool *
          (((pauliMatrix q)ᵀ * pauliMatrix p) ⊗ₖ (pauliMatrix p * (pauliMatrix q)ᵀ)) := by
      calc ((pauliMatrix p * (pauliMatrix q)ᵀ) ⊗ₖ ((pauliMatrix q)ᵀ * pauliMatrix p)) *
              swapMatrix Bool
          = swapMatrix Bool * swapMatrix Bool *
              ((pauliMatrix p * (pauliMatrix q)ᵀ) ⊗ₖ ((pauliMatrix q)ᵀ * pauliMatrix p)) *
              swapMatrix Bool := by rw [swapMatrix_mul_self, Matrix.one_mul]
        _ = swapMatrix Bool * (swapMatrix Bool *
              ((pauliMatrix p * (pauliMatrix q)ᵀ) ⊗ₖ ((pauliMatrix q)ᵀ * pauliMatrix p)) *
              swapMatrix Bool) := by simp only [Matrix.mul_assoc]
        _ = swapMatrix Bool *
              (((pauliMatrix q)ᵀ * pauliMatrix p) ⊗ₖ (pauliMatrix p * (pauliMatrix q)ᵀ)) := by
            rw [swapMatrix_mul_kronecker_mul_swapMatrix]
    rw [← Matrix.mul_assoc, hsw, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hB, trace_swapMatrix_mul_kronecker_pair, trace_pauliMatrix_transpose_mul]
  · rw [hB2, Matrix.trace_kronecker, Matrix.trace_mul_comm (pauliMatrix p),
      trace_pauliMatrix_transpose_mul]
    cases p <;> cases q <;> norm_num
  · rw [hB3, trace_swapMatrix_mul_kronecker_pair]
    have hprod : ((pauliMatrix q)ᵀ * pauliMatrix p * (pauliMatrix q)ᵀ) *
        (pauliMatrix p * (pauliMatrix q)ᵀ * pauliMatrix p) =
        (((pauliMatrix q)ᵀ * pauliMatrix p) * ((pauliMatrix q)ᵀ * pauliMatrix p)) *
          ((pauliMatrix q)ᵀ * pauliMatrix p) := by
      simp only [Matrix.mul_assoc]
    have hsq2 : ((pauliMatrix q)ᵀ * pauliMatrix p) * ((pauliMatrix q)ᵀ * pauliMatrix p) =
        if p = q ∨ p = .I ∨ q = .I then 1 else -1 := by
      rw [pauliMatrix_transpose]
      cases p <;> cases q <;> ext a b <;> cases a <;> cases b <;>
        simp [pauliMatrix, Matrix.mul_apply, pauliX_apply, pauliY_apply, pauliZ_apply]
    rw [hprod, hsq2]
    by_cases hcond : p = q ∨ p = .I ∨ q = .I
    · rw [ite_eq_left hcond, Matrix.one_mul, trace_pauliMatrix_transpose_mul]
    · rw [ite_eq_right hcond, Matrix.neg_mul, Matrix.one_mul, Matrix.trace_neg,
        trace_pauliMatrix_transpose_mul]
      have hne : p ≠ q := fun hpq ↦ hcond (Or.inl hpq)
      simp [hne]

/-- Exact eigenvalue multiplicities `Tr(P_μ)` of all 16 two-qubit Pauli substitute operators
(matching the "Spectra of B" column of Table 1 and Appendix B Sets 1–4):
- `II, XX, ZZ`: `{1: 3, -1: 1}`,
- `YY`: `{1: 1, -1: 3}`,
- all 12 operators in Sets 2–4: `{1: 1, -1: 1, I: 1, -I: 1}`. -/
theorem twoQubitPauliSubst_eigMult (p q : PauliLabel) :
    (p = q ∧ p ≠ .Y →
      (fourthRootProj (twoQubitPauliSubst p q) 1).trace = 3 ∧
      (fourthRootProj (twoQubitPauliSubst p q) (-1)).trace = 1 ∧
      (fourthRootProj (twoQubitPauliSubst p q) Complex.I).trace = 0 ∧
      (fourthRootProj (twoQubitPauliSubst p q) (-Complex.I)).trace = 0) ∧
    (p = .Y ∧ q = .Y →
      (fourthRootProj (twoQubitPauliSubst p q) 1).trace = 1 ∧
      (fourthRootProj (twoQubitPauliSubst p q) (-1)).trace = 3 ∧
      (fourthRootProj (twoQubitPauliSubst p q) Complex.I).trace = 0 ∧
      (fourthRootProj (twoQubitPauliSubst p q) (-Complex.I)).trace = 0) ∧
    (p ≠ q →
      (fourthRootProj (twoQubitPauliSubst p q) 1).trace = 1 ∧
      (fourthRootProj (twoQubitPauliSubst p q) (-1)).trace = 1 ∧
      (fourthRootProj (twoQubitPauliSubst p q) Complex.I).trace = 1 ∧
      (fourthRootProj (twoQubitPauliSubst p q) (-Complex.I)).trace = 1) := by
  obtain ⟨htr1, htr2, htr3⟩ := twoQubitPauliSubst_traces p q
  have htr_proj : ∀ μ : ℂ, (fourthRootProj (twoQubitPauliSubst p q) μ).trace =
      (4 : ℂ)⁻¹ * (4 + μ⁻¹ * (twoQubitPauliSubst p q).trace +
        (μ ^ 2)⁻¹ * (twoQubitPauliSubst p q * twoQubitPauliSubst p q).trace +
        (μ ^ 3)⁻¹ * (twoQubitPauliSubst p q * twoQubitPauliSubst p q *
          twoQubitPauliSubst p q).trace) := fun μ ↦ by
    simp only [fourthRootProj, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, Matrix.trace_one,
      Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨rfl, hpY⟩
    simp only [htr_proj, htr1, htr2, htr3, ↓reduceIte, hpY]
    refine ⟨by norm_num, by norm_num, by norm_num [Complex.I_sq, pow_succ],
      by norm_num [Complex.I_sq, pow_succ]⟩
  · rintro ⟨rfl, rfl⟩
    simp only [htr_proj, htr1, htr2, htr3, ↓reduceIte]
    refine ⟨by norm_num, by norm_num, by norm_num [Complex.I_sq, pow_succ],
      by norm_num [Complex.I_sq, pow_succ]⟩
  · intro hne
    simp only [htr_proj, htr1, htr2, htr3, hne, ↓reduceIte]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Hadamard Test (Fig. 3) and Swap Test (Fig. 4) -/

/-- Controlled-`Q` operator on `Bool × ι`: acts as `1` when ancilla is `false` (`|0⟩`) and as `Q`
when ancilla is `true` (`|1⟩`). -/
def controlledOp [DecidableEq ι] (Q : Matrix ι ι ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then (if p.1 then Q p.2 q.2 else (1 : Matrix ι ι ℂ) p.2 q.2) else 0

/-- The Hadamard test circuit unitary `(H ⊗ I) * cQ * (H ⊗ I)` (Fig. 3 of `arXiv:2401.13946`). -/
noncomputable def hadamardTestUnitary [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℂ) :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  (Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ)) * controlledOp Q *
    (Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ))

/-- Probability of measuring the Hadamard-test ancilla qubit in `false` (`|0⟩`) when the initial
joint state is `|0⟩⟨0| ⊗ σ`. -/
noncomputable def hadamardTestProbZero [Fintype ι] [DecidableEq ι]
    (Q σ : Matrix ι ι ℂ) : ℝ :=
  let U := hadamardTestUnitary Q
  let ρ_in := pureState (ket false) ⊗ₖ σ
  let ρ_out := U * ρ_in * Uᴴ
  (partialTraceRight ρ_out false false).re

/-- **Hadamard test identity (Fig. 3 of `arXiv:2401.13946`)**: for any unitary `Q` and density
matrix `σ`, measuring the ancilla in `|0⟩` succeeds with probability `(1 + Re(Tr(Q σ))) / 2`. -/
theorem hadamardTest_probZero [Fintype ι] [DecidableEq ι]
    {Q σ : Matrix ι ι ℂ} (hQ : Q ∈ unitaryGroup ι ℂ) (hσ : IsDensityMatrix σ) :
    hadamardTestProbZero Q σ = (1 + (Q * σ).trace.re) / 2 := by
  have hσH : σ.IsHermitian := hσ.posSemidef.isHermitian
  have hQHtr : (Qᴴ * σ).trace = star ((Q * σ).trace) := by
    calc (Qᴴ * σ).trace = ((Qᴴ * σ)ᴴ)ᴴ.trace := by rw [Matrix.conjTranspose_conjTranspose]
      _ = star ((Qᴴ * σ)ᴴ).trace := by rw [Matrix.trace_conjTranspose]
      _ = star ((σ * Q)).trace := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hσH.eq]
      _ = star ((Q * σ).trace) := by rw [Matrix.trace_mul_comm]
  have hH_apply : ∀ a b : Bool,
      Gate.hadamardMatrix a b = (if a && b then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    intro a b
    cases a <;> cases b <;> simp [Gate.hadamardMatrix]
  have hinv2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat] using
      congrArg Complex.ofReal hr
  have hUblock : ∀ (i j : ι),
      hadamardTestUnitary Q (false, i) (false, j) =
        ((2 : ℂ)⁻¹) * ((1 : Matrix ι ι ℂ) i j + Q i j) := by
    intro i j
    simp only [hadamardTestUnitary, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, controlledOp, Matrix.of_apply, Fintype.sum_bool, hH_apply]
    simp only [Bool.false_and, Bool.and_false, ↓reduceIte, one_mul, Bool.true_eq_false,
      Bool.false_eq_true, mul_zero, zero_mul, Matrix.one_apply, mul_ite, mul_one, ite_mul,
      Finset.sum_const_zero, zero_add, add_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Q j j * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
          = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (1 + Q j j) := by ring
        _ = (2 : ℂ)⁻¹ * (1 + Q j j) := by rw [hinv2]
    · simp only [hij, ↓reduceIte, zero_add, add_zero]
      calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Q i j * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
          = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * Q i j := by ring
        _ = (2 : ℂ)⁻¹ * Q i j := by rw [hinv2]
  have htrace_out :
      partialTraceRight (hadamardTestUnitary Q * (pureState (ket false) ⊗ₖ σ) *
        (hadamardTestUnitary Q)ᴴ) false false =
      ((2 : ℂ)⁻¹) * (1 + (((Q * σ).trace.re : ℝ) : ℂ)) := by
    rw [partialTraceRight_apply]
    have hstep : ∀ x : ι,
        (hadamardTestUnitary Q * (pureState (ket false) ⊗ₖ σ) *
          (hadamardTestUnitary Q)ᴴ) (false, x) (false, x) =
        ∑ y : ι, (∑ z : ι, (2 : ℂ)⁻¹ * ((1 : Matrix ι ι ℂ) x z + Q x z) * σ z y) *
          star ((2 : ℂ)⁻¹ * ((1 : Matrix ι ι ℂ) x y + Q x y)) := by
      intro x
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
        kroneckerMap_apply, pureState_apply, ket_apply, Fintype.sum_bool, Bool.true_eq_false,
        ↓reduceIte, star_one, star_zero, one_mul, mul_zero, zero_mul, Finset.sum_const_zero,
        zero_add]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hUblock x y]
      congr 1
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [hUblock x z]
    simp_rw [hstep]
    have hcalc :
        ∑ x : ι, ∑ y : ι, (∑ z : ι, (2 : ℂ)⁻¹ * ((1 : Matrix ι ι ℂ) x z + Q x z) * σ z y) *
          star ((2 : ℂ)⁻¹ * ((1 : Matrix ι ι ℂ) x y + Q x y)) =
        ((4 : ℂ)⁻¹) * (((1 + Q) * σ * (1 + Q)ᴴ).trace) := by
      have h4 : (2 : ℂ)⁻¹ * star (2 : ℂ)⁻¹ = (4 : ℂ)⁻¹ := by norm_num
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply,
        Matrix.conjTranspose_apply, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
        star_mul', star_add]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have h1H : star ((1 : Matrix ι ι ℂ) x y) = (1 : Matrix ι ι ℂ) y x := by
        simpa [Matrix.conjTranspose_apply] using
          congrFun (congrFun (Matrix.isHermitian_one (n := ι) (α := ℂ)).eq y) x
      rw [h1H]
      calc (2 : ℂ)⁻¹ * ((1 : Matrix ι ι ℂ) x z + Q x z) * σ z y *
              (star (2 : ℂ)⁻¹ * ((1 : Matrix ι ι ℂ) y x + star (Q x y)))
          = ((2 : ℂ)⁻¹ * star (2 : ℂ)⁻¹) *
              (((1 : Matrix ι ι ℂ) x z + Q x z) * σ z y *
                ((1 : Matrix ι ι ℂ) y x + star (Q x y))) := by ring
        _ = (4 : ℂ)⁻¹ * (((1 : Matrix ι ι ℂ) x z + Q x z) * σ z y *
              ((1 : Matrix ι ι ℂ) y x + star (Q x y))) := by rw [h4]
    rw [hcalc]
    have hexp : ((1 + Q) * σ * (1 + Q)ᴴ).trace =
        2 * σ.trace + (Q * σ).trace + (Qᴴ * σ).trace := by
      have hmul : (1 + Q) * σ * (1 + Q)ᴴ = σ + Q * σ + σ * Qᴴ + Q * σ * Qᴴ := by
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, add_mul, one_mul, mul_add,
          mul_one, add_mul]
        abel
      rw [hmul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_mul_comm σ Qᴴ, Matrix.trace_mul_comm (Q * σ) Qᴴ, ← mul_assoc]
      have hQ2 : Qᴴ * Q = 1 := by
        simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ
      rw [hQ2, one_mul]
      ring
    rw [hexp, hσ.trace_eq_one, hQHtr, Complex.star_def, add_assoc (2 * (1 : ℂ)), Complex.add_conj]
    push_cast
    ring
  change (partialTraceRight (hadamardTestUnitary Q * (pureState (ket false) ⊗ₖ σ) *
    (hadamardTestUnitary Q)ᴴ) false false).re = (1 + (Q * σ).trace.re) / 2
  rw [htrace_out]
  simp [div_eq_mul_inv, mul_comm]

/-- Ancilla `Z`-expectation `2 p₀ - 1` of the Hadamard test equals `Re(Tr(Q σ))` (Fig. 3). -/
theorem hadamardTest_expectZ [Fintype ι] [DecidableEq ι]
    {Q σ : Matrix ι ι ℂ} (hQ : Q ∈ unitaryGroup ι ℂ) (hσ : IsDensityMatrix σ) :
    2 * hadamardTestProbZero Q σ - 1 = (Q * σ).trace.re := by
  rw [hadamardTest_probZero hQ hσ]
  ring

/-- Swap trick: `Tr(SWAP * (ρ ⊗ ρ)) = Tr(ρ²)` for any matrix `ρ`. -/
theorem trace_swapMatrix_mul_kronecker [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) :
    (swapMatrix ι * (ρ ⊗ₖ ρ)).trace = (ρ * ρ).trace :=
  trace_swapMatrix_mul_kronecker_pair ρ ρ

/-- **Swap test identity (Fig. 4 of `arXiv:2401.13946`)**: for any density matrix `ρ`,
`2 p_s - 1 = Tr(ρ²)`, where `p_s = hadamardTestProbZero (swapMatrix ι) (ρ ⊗ₖ ρ)`. -/
theorem swapTest_expectZ [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    2 * hadamardTestProbZero (swapMatrix ι) (ρ ⊗ₖ ρ) - 1 = purity ρ := by
  have hρρ : IsDensityMatrix (ρ ⊗ₖ ρ) :=
    ⟨hρ.posSemidef.kronecker hρ.posSemidef, by
      rw [Matrix.trace_kronecker, hρ.trace_eq_one, mul_one]⟩
  rw [hadamardTest_expectZ swapMatrix_mem_unitaryGroup hρρ, trace_swapMatrix_mul_kronecker,
    purity_eq_trace_sq_re]

/-! ### Bell-basis amplitude formula (`Sec. III.C Eq. (dfgh)`) -/

/-- The `2n`-qubit Bell basis state `|b_p⟩ = (P_p ⊗ I) |Φ⁺⟩` associated with an `n`-qubit Pauli
string `p : Fin n → PauliLabel` (`Sec. III.C` of `arXiv:2401.13946`). -/
noncomputable def bellPauliState {n : ℕ} (p : Fin n → PauliLabel) :
    EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (nQubitPauli p ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
    (maxEntangled (Fin n → Bool))

/-- Coordinate formula for `bellPauliState`. -/
theorem bellPauliState_apply {n : ℕ} (p : Fin n → PauliLabel)
    (x y : Fin n → Bool) :
    (bellPauliState p).ofLp (x, y) =
      (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) * nQubitPauli p x y := by
  rw [bellPauliState, toEuclideanCLM_apply_ofLp]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    maxEntangled_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool]
  rw [hcard, mul_comm]

/-- The `4^n` Bell states `bellPauliState p` form an orthonormal family in `ℂ^{2^n × 2^n}`. -/
theorem orthonormal_bellPauliState (n : ℕ) :
    Orthonormal ℂ (bellPauliState (n := n)) := by
  have hinner : ∀ p q : Fin n → PauliLabel,
      inner ℂ (bellPauliState p) (bellPauliState q) = if p = q then 1 else 0 := by
    intro p q
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    have hpow : ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ)) = ((2 : ℂ) ^ n)⁻¹ := by
      have hr : (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ = ((2 : ℝ) ^ n)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
      simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
        Complex.ofReal_ofNat] using congrArg Complex.ofReal hr
    have hPstar : ∀ x y : Fin n → Bool,
        (starRingEnd ℂ) (nQubitPauli p x y) = nQubitPauli p y x := fun x y ↦ by
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using
        congrFun (congrFun (nQubitPauli_isHermitian p).eq y) x
    have hterm : ∀ x y : Fin n → Bool,
        inner ℂ ((bellPauliState p).ofLp (x, y)) ((bellPauliState q).ofLp (x, y)) =
        (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
          (nQubitPauli p y x * nQubitPauli q x y) := fun x y ↦ by
      rw [bellPauliState_apply, bellPauliState_apply, RCLike.inner_apply, map_mul,
        Complex.conj_ofReal, hPstar]
      ring
    simp_rw [hterm, ← Finset.mul_sum, hpow]
    have htr : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, nQubitPauli p y x * nQubitPauli q x y =
        (nQubitPauli p * nQubitPauli q).trace := by
      rw [Matrix.trace, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp [Matrix.diag_apply, Matrix.mul_apply]
    rw [htr, trace_nQubitPauli_mul]
    by_cases hpq : p = q
    · subst hpq
      simp
    · simp [hpq]
  rw [orthonormal_iff_ite]
  exact hinner

/-- **Bell-basis amplitude identity (`Eq. (dfgh)` of `arXiv:2401.13946`)**:
for any `n`-qubit Pauli operator `P_p` and any Hermitian matrix `ρ`,
`⟨b_p | ρ⟩ = Tr(P_p ρ) / (2^{n/2} √(Tr(ρ²)))`. -/
theorem inner_bellPauliState_dmState {n : ℕ} (p : Fin n → PauliLabel)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : ρ.IsHermitian) :
    inner ℂ (bellPauliState p) (dmState ρ) =
      (((Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt (purity ρ)) : ℝ) : ℂ)⁻¹ *
        (nQubitPauli p * ρ).trace := by
  have hnorm : ‖vecRow ρ‖ = Real.sqrt (purity ρ) := by
    rw [← norm_vecRow_sq_of_isHermitian hρ, Real.sqrt_sq (norm_nonneg _)]
  have hPstar : ∀ x y : Fin n → Bool,
      (starRingEnd ℂ) (nQubitPauli p x y) = nQubitPauli p y x := fun x y ↦ by
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using
      congrFun (congrFun (nQubitPauli_isHermitian p).eq y) x
  have hterm : ∀ x y : Fin n → Bool,
      inner ℂ ((bellPauliState p).ofLp (x, y)) ((dmState ρ).ofLp (x, y)) =
      (((Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt (purity ρ)) : ℝ) : ℂ)⁻¹ *
        (nQubitPauli p y x * ρ x y) := fun x y ↦ by
    rw [bellPauliState_apply, dmState_apply, hnorm, RCLike.inner_apply, map_mul,
      Complex.conj_ofReal, hPstar]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, mul_inv]
    ring
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp [Matrix.diag_apply, Matrix.mul_apply]

/-- Precision-scaling observation from Section III.C (`main.tex:249`):
if `est` estimates `Re(Tr(P_p ρ))` to additive error `2^{n/2} √(Tr(ρ²)) ε`, then rescaling by
`(2^{n/2} √(Tr(ρ²)))⁻¹` estimates `Re(⟨b_p | ρ⟩)` to additive error `ε`. -/
theorem bellAmplitude_precision_scaling {n : ℕ} (p : Fin n → PauliLabel)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    {ε est : ℝ}
    (hest : |est - ((nQubitPauli p * ρ).trace).re| ≤
      Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt (purity ρ) * ε) :
    |est / (Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt (purity ρ)) -
      (inner ℂ (bellPauliState p) (dmState ρ)).re| ≤ ε := by
  have hp : 0 < purity ρ := purity_pos_of_isDensityMatrix hρ
  have hden : 0 < Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt (purity ρ) := by positivity
  rw [inner_bellPauliState_dmState p hρ.posSemidef.isHermitian]
  simp only [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  rw [show (Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt (purity ρ))⁻¹ *
      ((nQubitPauli p * ρ).trace).re =
      ((nQubitPauli p * ρ).trace).re / (Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt (purity ρ)) by
      ring, ← sub_div, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  linarith

/-! ### Measurement sampling complexity (`Appendix D Eqs. (m7)`–`(m13)`) -/

/-- Bipartite `2n`-qubit Pauli operator `P_p ⊗ P_q` acting on row and column `n`-qubit registers. -/
noncomputable def twoRegisterPauli {n : ℕ} (p q : Fin n → PauliLabel) :
    Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  nQubitPauli p ⊗ₖ nQubitPauli q

/-- Equation lemma for `twoRegisterPauli`. -/
theorem twoRegisterPauli_eq {n : ℕ} (p q : Fin n → PauliLabel) :
    twoRegisterPauli p q = nQubitPauli p ⊗ₖ nQubitPauli q := by rfl

/-- **Parseval identity for distinct `2n`-qubit Pauli decompositions (`Appendix D Eq. (m11)`)**:
for `A = ∑ i : Fin m, g_i (P_{p_i} ⊗ P_{q_i})` with pairwise distinct Pauli strings `(p_i, q_i)`
and real coefficients `g_i`, `‖A‖_F² = 2^{2n} ∑ i, g_i²`. -/
theorem frobenius_norm_sq_pauli_sum {n m : ℕ} (g : Fin m → ℝ)
    (p q : Fin m → (Fin n → PauliLabel))
    (hinj : Function.Injective fun i ↦ (p i, q i)) :
    ‖∑ i : Fin m, (g i : ℂ) • twoRegisterPauli (p i) (q i)‖ ^ 2 =
      (2 : ℝ) ^ (2 * n) * ∑ i : Fin m, (g i) ^ 2 := by
  set A := ∑ i : Fin m, (g i : ℂ) • twoRegisterPauli (p i) (q i)
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, twoRegisterPauli,
      kronecker_conjTranspose, (nQubitPauli_isHermitian (p i)).eq,
      (nQubitPauli_isHermitian (q i)).eq]
  rw [frobenius_norm_sq_of_isHermitian hH, purity_eq_trace_sq_re]
  have htr : (A * A).trace = (((2 : ℝ) ^ (2 * n) * ∑ i : Fin m, (g i) ^ 2 : ℝ) : ℂ) := by
    simp only [A, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, twoRegisterPauli,
      ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, trace_nQubitPauli_mul]
    have hsum_eq :
        ∑ i : Fin m, ∑ j : Fin m, (g i : ℂ) * ((g j : ℂ) *
          ((if p j = p i then (2 : ℂ) ^ n else 0) *
            (if q j = q i then (2 : ℂ) ^ n else 0))) =
        ∑ i : Fin m, (2 : ℂ) ^ (2 * n) * (g i : ℂ) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        rw [two_mul, pow_add]
        ring
      · intro j _ hji
        have hne : p j ≠ p i ∨ q j ≠ q i := by
          by_contra h
          push Not at h
          exact hji (hinj (Prod.ext h.1 h.2))
        rcases hne with hpi | hqi
        · simp [hpi]
        · simp [hqi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_eq]
    push_cast
    rfl
  rw [htr, Complex.ofReal_re]

private theorem bernoulli_pmOne_var_le_one (p : ℝ) :
    4 * p * (1 - p) ≤ 1 := by
  nlinarith [sq_nonneg (2 * p - 1)]

/-- Operator-norm bound `|⟨ρ|A|ρ⟩| ≤ ‖A‖₂` for any nonzero `ρ`. -/
theorem expect_dmState_norm_le_opNorm [Fintype ι] [DecidableEq ι]
    (A : Matrix (ι × ι) (ι × ι) ℂ) {ρ : Matrix ι ι ℂ} (hρ : ρ ≠ 0) :
    ‖inner ℂ (dmState ρ) (Matrix.toEuclideanCLM (𝕜 := ℂ) A (dmState ρ))‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ := by
  have h1 : ‖dmState ρ‖ = 1 := norm_dmState hρ
  calc ‖inner ℂ (dmState ρ) (Matrix.toEuclideanCLM (𝕜 := ℂ) A (dmState ρ))‖
      ≤ ‖dmState ρ‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A (dmState ρ)‖ := norm_inner_le_norm _ _
    _ ≤ ‖dmState ρ‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖dmState ρ‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ := by rw [h1]; ring

/-- Asymptotic numerator variance formula `Var[Tr(B ρ⊗ρ)_bar]` (`Eq. (m8)`). -/
noncomputable def numeratorSampleVar {m : ℕ} (g p : Fin m → ℝ) (N_h : ℝ) : ℝ :=
  ∑ i : Fin m, (m : ℝ) * (g i) ^ 2 * (4 * p i * (1 - p i)) / N_h

/-- Asymptotic denominator variance formula `Var[Tr(ρ²)_bar]` (`Eq. (m9)` of `arXiv:2401.13946`). -/
noncomputable def denominatorSampleVar (p_s N_s : ℝ) : ℝ :=
  4 * p_s * (1 - p_s) / N_s

/-- **Squared asymptotic bias bound (`Appendix D Eq. (m10)` of `arXiv:2401.13946`)**:
`((⟨ρ|A|ρ⟩ / Tr(ρ²)²) * Var[Tr(ρ²)_bar])² ≤ ‖A‖₂² / (γ⁴ N_s²)`. -/
theorem measurement_bias_sq_bound [Fintype ι] [DecidableEq ι]
    (A : Matrix (ι × ι) (ι × ι) ℂ) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    {γ p_s N_s : ℝ} (hγ : 0 < γ) (hγle : γ ≤ purity ρ) (hNs : 0 < N_s)
    (hp0 : 0 ≤ p_s) (hp1 : p_s ≤ 1)
    (hps : 2 * p_s - 1 = purity ρ) :
    ((inner ℂ (dmState ρ) (Matrix.toEuclideanCLM (𝕜 := ℂ) A (dmState ρ))).re /
        (2 * p_s - 1) ^ 2 * denominatorSampleVar p_s N_s) ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 / (γ ^ 4 * N_s ^ 2) := by
  have hexp : |(inner ℂ (dmState ρ) (Matrix.toEuclideanCLM (𝕜 := ℂ) A (dmState ρ))).re| ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ :=
    le_trans (Complex.abs_re_le_norm _)
      (expect_dmState_norm_le_opNorm A (isDensityMatrix_ne_zero hρ))
  have hvar0 : 0 ≤ 4 * p_s * (1 - p_s) := by nlinarith
  have hvar1 : 4 * p_s * (1 - p_s) ≤ 1 := bernoulli_pmOne_var_le_one p_s
  have hp_pos : 0 < purity ρ := lt_of_lt_of_le hγ hγle
  rw [hps, denominatorSampleVar]
  have habs :
      |(inner ℂ (dmState ρ) (Matrix.toEuclideanCLM (𝕜 := ℂ) A (dmState ρ))).re /
          (purity ρ) ^ 2 * (4 * p_s * (1 - p_s) / N_s)| ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ / (γ ^ 2 * N_s) := by
    rw [abs_mul, abs_div, abs_div, abs_of_pos (sq_pos_of_pos hp_pos),
      abs_of_nonneg hvar0, abs_of_pos hNs]
    have h1 : |(inner ℂ (dmState ρ) (Matrix.toEuclideanCLM (𝕜 := ℂ) A (dmState ρ))).re| /
          (purity ρ) ^ 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ / γ ^ 2 := by
      have hsq : γ ^ 2 ≤ (purity ρ) ^ 2 := sq_le_sq' (by linarith) hγle
      calc |(inner ℂ (dmState ρ) (Matrix.toEuclideanCLM (𝕜 := ℂ) A (dmState ρ))).re| /
            (purity ρ) ^ 2
          ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ / (purity ρ) ^ 2 :=
            div_le_div_of_nonneg_right hexp (sq_nonneg _)
        _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ / γ ^ 2 :=
            div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hγ) hsq
    have h2 : 4 * p_s * (1 - p_s) / N_s ≤ 1 / N_s :=
      div_le_div_of_nonneg_right hvar1 (le_of_lt hNs)
    calc |(inner ℂ (dmState ρ) (Matrix.toEuclideanCLM (𝕜 := ℂ) A (dmState ρ))).re| /
            (purity ρ) ^ 2 * (4 * p_s * (1 - p_s) / N_s)
        ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ / γ ^ 2) * (1 / N_s) :=
          mul_le_mul h1 h2 (div_nonneg hvar0 (le_of_lt hNs))
            (div_nonneg (norm_nonneg _) (sq_nonneg _))
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ / (γ ^ 2 * N_s) := by ring
  calc ((inner ℂ (dmState ρ) (Matrix.toEuclideanCLM (𝕜 := ℂ) A (dmState ρ))).re /
          (purity ρ) ^ 2 * (4 * p_s * (1 - p_s) / N_s)) ^ 2
      = |(inner ℂ (dmState ρ) (Matrix.toEuclideanCLM (𝕜 := ℂ) A (dmState ρ))).re /
          (purity ρ) ^ 2 * (4 * p_s * (1 - p_s) / N_s)| ^ 2 := (sq_abs _).symm
    _ ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ / (γ ^ 2 * N_s)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 / (γ ^ 4 * N_s ^ 2) := by ring

/-- **Asymptotic variance bound (`Appendix D Eq. (m11)` of `arXiv:2401.13946`)**:
for a distinct `2n`-qubit Pauli decomposition `A = ∑_{i=1}^m g_i (P_{p_i} ⊗ P_{q_i})`,
the delta-method variance is bounded by `‖A‖₂² / (γ² N_s) + m ‖A‖_F² / (2^{2n} γ² N_h)`. -/
theorem measurement_var_bound {n m : ℕ}
    (g : Fin m → ℝ) (p q : Fin m → (Fin n → PauliLabel))
    (hinj : Function.Injective fun i ↦ (p i, q i))
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    {γ p_s N_s N_h : ℝ} (hγ : 0 < γ) (hγle : γ ≤ purity ρ) (hNs : 0 < N_s) (hNh : 0 < N_h)
    (hp0 : 0 ≤ p_s) (hp1 : p_s ≤ 1) (hps : 2 * p_s - 1 = purity ρ)
    (p_i : Fin m → ℝ) :
    let A := ∑ i : Fin m, (g i : ℂ) • twoRegisterPauli (p i) (q i)
    ((inner ℂ (dmState ρ) (Matrix.toEuclideanCLM (𝕜 := ℂ) A (dmState ρ))).re ^ 2 *
        denominatorSampleVar p_s N_s + numeratorSampleVar g p_i N_h) / (2 * p_s - 1) ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 / (γ ^ 2 * N_s) +
        (m : ℝ) * ‖A‖ ^ 2 / ((2 : ℝ) ^ (2 * n) * γ ^ 2 * N_h) := by
  intro A
  have hexp : (inner ℂ (dmState ρ) (Matrix.toEuclideanCLM (𝕜 := ℂ) A (dmState ρ))).re ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 := by
    have h := le_trans (Complex.abs_re_le_norm _)
      (expect_dmState_norm_le_opNorm A (isDensityMatrix_ne_zero hρ))
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hden_var : denominatorSampleVar p_s N_s ≤ 1 / N_s :=
    div_le_div_of_nonneg_right (bernoulli_pmOne_var_le_one p_s) (le_of_lt hNs)
  have hden_nonneg : 0 ≤ denominatorSampleVar p_s N_s :=
    div_nonneg (by nlinarith) (le_of_lt hNs)
  have hnum_var : numeratorSampleVar g p_i N_h ≤ (m : ℝ) * ‖A‖ ^ 2 / ((2 : ℝ) ^ (2 * n) * N_h) := by
    have hparseval : ‖A‖ ^ 2 = (2 : ℝ) ^ (2 * n) * ∑ i : Fin m, (g i) ^ 2 :=
      frobenius_norm_sq_pauli_sum g p q hinj
    have hsum_le : numeratorSampleVar g p_i N_h ≤
        ∑ i : Fin m, (m : ℝ) * (g i) ^ 2 / N_h := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hbi : 4 * p_i i * (1 - p_i i) ≤ 1 := bernoulli_pmOne_var_le_one (p_i i)
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hNh)
      calc (m : ℝ) * g i ^ 2 * (4 * p_i i * (1 - p_i i))
          ≤ (m : ℝ) * g i ^ 2 * 1 := mul_le_mul_of_nonneg_left hbi (by positivity)
        _ = (m : ℝ) * g i ^ 2 := mul_one _
    have hsum_eq : ∑ i : Fin m, (m : ℝ) * (g i) ^ 2 / N_h =
        (m : ℝ) * (∑ i : Fin m, (g i) ^ 2) / N_h := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
    rw [hsum_eq] at hsum_le
    calc numeratorSampleVar g p_i N_h
        ≤ (m : ℝ) * (∑ i : Fin m, (g i) ^ 2) / N_h := hsum_le
      _ = (m : ℝ) * ((2 : ℝ) ^ (2 * n) * ∑ i : Fin m, (g i) ^ 2) / ((2 : ℝ) ^ (2 * n) * N_h) := by
          field_simp [ne_of_gt h2pos, ne_of_gt hNh]
      _ = (m : ℝ) * ‖A‖ ^ 2 / ((2 : ℝ) ^ (2 * n) * N_h) := by rw [← hparseval]
  have hsq : γ ^ 2 ≤ (purity ρ) ^ 2 := sq_le_sq' (by linarith) hγle
  rw [hps, add_div]
  refine add_le_add ?_ ?_
  · calc (inner ℂ (dmState ρ) (Matrix.toEuclideanCLM (𝕜 := ℂ) A (dmState ρ))).re ^ 2 *
            denominatorSampleVar p_s N_s / (purity ρ) ^ 2
        ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 * (1 / N_s)) / (purity ρ) ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul hexp hden_var hden_nonneg (sq_nonneg _)) (sq_nonneg _)
      _ ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 * (1 / N_s)) / γ ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hγ) hsq
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 / (γ ^ 2 * N_s) := by ring
  · calc numeratorSampleVar g p_i N_h / (purity ρ) ^ 2
        ≤ ((m : ℝ) * ‖A‖ ^ 2 / ((2 : ℝ) ^ (2 * n) * N_h)) / (purity ρ) ^ 2 :=
          div_le_div_of_nonneg_right hnum_var (sq_nonneg _)
      _ ≤ ((m : ℝ) * ‖A‖ ^ 2 / ((2 : ℝ) ^ (2 * n) * N_h)) / γ ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hγ) hsq
      _ = (m : ℝ) * ‖A‖ ^ 2 / ((2 : ℝ) ^ (2 * n) * γ ^ 2 * N_h) := by ring

/-- **Sample complexity bound (`Appendix D Eq. (m13)` of `arXiv:2401.13946`)**:
choosing `N_s = N_h = N / 2`, any total shot count
`N ≥ 2 / (γ² ε²) * (‖A‖₂² + m ‖A‖_F² / 2^{2n})` guarantees that the leading MSE bound
`‖A‖₂² / (γ² N_s) + m ‖A‖_F² / (2^{2n} γ² N_h)` is at most `ε²`. -/
theorem measurement_sample_complexity {n m : ℕ} (A : Matrix ((Fin n → Bool) × (Fin n → Bool))
    ((Fin n → Bool) × (Fin n → Bool)) ℂ)
    {γ ε N : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hN : 0 < N)
    (hreq : 2 / (γ ^ 2 * ε ^ 2) *
      (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 +
        (m : ℝ) * ‖A‖ ^ 2 / (2 : ℝ) ^ (2 * n)) ≤ N) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 / (γ ^ 2 * (N / 2)) +
      (m : ℝ) * ‖A‖ ^ 2 / ((2 : ℝ) ^ (2 * n) * γ ^ 2 * (N / 2)) ≤ ε ^ 2 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
  have hLHS : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 / (γ ^ 2 * (N / 2)) +
      (m : ℝ) * ‖A‖ ^ 2 / ((2 : ℝ) ^ (2 * n) * γ ^ 2 * (N / 2)) =
      2 * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 +
        (m : ℝ) * ‖A‖ ^ 2 / (2 : ℝ) ^ (2 * n)) / (γ ^ 2 * N) := by
    field_simp [ne_of_gt hγ, ne_of_gt hN, ne_of_gt h2pos]
  rw [hLHS, div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hreq (show 0 ≤ γ ^ 2 * ε ^ 2 by positivity)
  have hsimp : γ ^ 2 * ε ^ 2 * (2 / (γ ^ 2 * ε ^ 2) *
      (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 +
        (m : ℝ) * ‖A‖ ^ 2 / (2 : ℝ) ^ (2 * n))) =
      2 * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 +
        (m : ℝ) * ‖A‖ ^ 2 / (2 : ℝ) ^ (2 * n)) := by
    field_simp [ne_of_gt hγ, ne_of_gt hε]
  linarith

end Papers.arxiv_2401_13946
