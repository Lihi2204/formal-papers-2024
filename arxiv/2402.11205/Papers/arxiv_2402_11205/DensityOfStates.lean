module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diyi Liu, Weijie Du, Lin Lin, James P.
   Vary, Chao Yang, "An Efficient Quantum Circuit for Block Encoding a Pairing Hamiltonian",
   arXiv:2402.11205 (v3), https://arxiv.org/abs/2402.11205. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.HermitianQSVT
public import Papers.arxiv_2402_11205.ThreeNucleonPairing

import Papers.arxiv_2402_11205.QSPRealization
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Density of States via QSVT and Thermofield-Double Preparation (`arXiv:2402.11205v3`)

This module formalizes Section 5.3 (`examples.tex:387-566`) of D. Liu, W. Du, L. Lin, J. P. Vary,
and C. Yang, *"An Efficient Quantum Circuit for Block Encoding a Pairing Hamiltonian"*
(`arXiv:2402.11205v3`), proved under standard Lean axioms.

## Main declarations

- `gaussianKernel`, `sqrtGaussianKernel`, `symmGaussianKernel`, `sqrtSymmGaussianKernel`,
  `literal_unsigned_symmGaussian_exceeds_one`, `literal_unsigned_symmGaussian_not_qsp_bounded`:
  Gaussian and even symmetrized Gaussian Dirac-$\delta$ surrogates, square-root factorization,
  even-parity symmetry, and unachievability of the literal unsigned exponent under QSP unitarity.
- `matrixKernelDOS`, `gaussianDOS`, `symmGaussianDOS`, `gaussianDOS_eq_sum_eigenvalues`,
  `symmGaussianDOS_eq_sum_eigenvalues`: functional-calculus regularized density of states and its
  spectral eigenvalue-sum representation.
- `scaledThreeNucleonHamiltonian`, `threeNucleonHamiltonian_eq_conjTranspose_mul_self`,
  `threeNucleonHamiltonian_posSemidef`, `scaledThreeNucleonHamiltonian_posSemidef`,
  `scaledThreeNucleonHamiltonian_eigenvalues_mem_Icc`,
  `symmGaussianDOS_scaledThreeNucleon_eq_gaussianDOS`: $B^\dagger B$ Gram factorization and
  positive-semidefiniteness of the six-qubit pairing Hamiltonian, $[0, 1]$ spectral containment of
  $\mathcal{H}_{\mathrm{pair}} / 16$, and exact zero-error agreement between symmetrized and
  unsymmetrized Gaussian DOS.
- `thermofieldDoubleState`, `matchingPairCNOT`, `matchingPairCNOT_three_prod_eq_cnotChain`,
  `thermofield_norm_sq_eq_re_trace`, `thermofield_sqrtGaussian_norm_sq_eq_gaussianDOS`,
  `thermofield_sqrtSymmGaussian_norm_sq_eq_symmGaussianDOS`: $2n$-qubit thermofield-double state
  $|\chi\rangle$, matching-pair CNOT synthesis, and exact trace-norm identity.
- `dosQuantumCircuit`, `dosSuccessProb`, `dosQuantumCircuit_mem_unitaryGroup`,
  `dosQuantumCircuit_postselect_state`, `dosSuccessProb_eq_sum_eigenvalues`,
  `abs_dosSuccessProb_sub_symmGaussianDOS_le`, `exists_dosQuantumCircuit_realPoly_approx`,
  `exists_dosQuantumCircuit_complex_qsp_approx`, `exists_dosQuantumCircuit_symmGaussianDOS_approx`:
  complete Hadamard-sandwiched QSVT + thermofield-double unitary DOS circuit, post-selected
  eigenvalue-sum probability formula, real-part QSP lifting under `|f(t)| ≤ 1`, and unconditional
  Weierstrass + QSP error bounds.
- `dosAncillaCompressCNOT`, `dosFlagCircuit`, `dosFlagProbOne_eq_dosSuccessProb`,
  `threeNucleonDOSCircuit`, `threeNucleonDOS6_approx_gaussianDOS`,
  `exists_threeNucleonDOSCircuit_approx`, `exists_threeNucleonDOSCircuit6_approx`:
  single-flag ancilla measurement compression and concrete 18/19-qubit (`threeNucleonCircuit5`)
  and 19/20-qubit (`threeNucleonCircuit6`) instantiations.

## Source correspondence

- `Eq. (30)–(31)` (`examples.tex:389-402`):
  `gaussianKernel`, `matrixKernelDOS`, `gaussianDOS`, `gaussianDOS_eq_sum_eigenvalues`.
- `Eq. (32)` (`examples.tex:405-415`):
  `thermofieldDoubleState`, `thermofield_norm_sq_eq_re_trace`,
  `thermofield_sqrtGaussian_norm_sq_eq_gaussianDOS`,
  `thermofield_sqrtSymmGaussian_norm_sq_eq_symmGaussianDOS`.
- `Figures 15 & 16` (`examples.tex:423-459, 507`):
  `cnotChain_diffusion_eq_thermofieldDoubleState`, `matchingPairCNOT`,
  `matchingPairCNOT_three_prod_eq_cnotChain`, `dosQuantumCircuit`, `dosAncillaCompressCNOT`,
  `dosFlagCircuit`, `dosFlagProbOne_eq_dosSuccessProb`.
- `Figure 17` (`examples.tex:437-441, 461-472`):
  `symmGaussianKernel`, `sqrtSymmGaussianKernel`, `qsvtRealResponse`,
  `dosSuccessProb_eq_sum_eigenvalues`, `abs_dosSuccessProb_sub_symmGaussianDOS_le`,
  `exists_dosQuantumCircuit_realPoly_approx`.
- `Figure 18` (`examples.tex:511-520, 555-566`):
  `scaledThreeNucleonHamiltonian`, `threeNucleonHamiltonian_eq_conjTranspose_mul_self`,
  `symmGaussianDOS_scaledThreeNucleon_eq_gaussianDOS`, `threeNucleonDOSCircuit`,
  `threeNucleonDOS_approx_gaussianDOS`, `threeNucleonDOSFlag_approx_gaussianDOS`.

## Formalization notes

- In `examples.tex:439` and the caption of `Figure 17` (`examples.tex:468`), the displayed
  expressions $\tilde{g}(\lambda - \omega_j) = \exp\bigl((|\lambda| - \omega_j)^2 / (2\sigma^2)
  \bigr)$ and $\sqrt{\tilde{g}}(\lambda - \omega_j) = \exp\bigl((|\lambda| - \omega_j)^2 /
  (4\sigma^2)\bigr)$ omit the leading minus sign in the exponent relative to
  $g(\omega) = \exp(-\omega^2 / (2\sigma^2))$ (`examples.tex:396`). Without the minus sign,
  the literal value strictly exceeds $1$ whenever $\sigma \neq 0$ and $|\lambda| \neq \omega_j$
  (`literal_unsigned_symmGaussian_exceeds_one`), violating the unitary QSP bound $|P(t)| \le 1$ on
  $[-1, 1]$ (`literal_unsigned_symmGaussian_not_qsp_bounded`); `symmGaussianKernel` and
  `sqrtSymmGaussianKernel` restore the negative exponent consistent with `examples.tex:396`.
-/

public section

open scoped Matrix Kronecker Matrix.Norms.L2Operator ComplexOrder
open QuantumInformation

namespace Papers.arxiv_2402_11205

/-! ### 1. Gaussian & symmetrized Gaussian surrogates and regularized DOS -/

/-- Gaussian Dirac-$\delta$ surrogate kernel $g(x) = \exp(-x^2 / (2\sigma^2))$ for $\sigma > 0$
(totalized to `0` when `σ ≤ 0`). -/
noncomputable def gaussianKernel (σ x : ℝ) : ℝ :=
  if 0 < σ then Real.exp (-(x ^ 2) / (2 * σ ^ 2)) else 0

lemma gaussianKernel_def (σ x : ℝ) :
    gaussianKernel σ x = if 0 < σ then Real.exp (-(x ^ 2) / (2 * σ ^ 2)) else 0 := by rfl

lemma gaussianKernel_def_of_pos {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gaussianKernel σ x = Real.exp (-(x ^ 2) / (2 * σ ^ 2)) := by
  simp [gaussianKernel_def, hσ]

/-- Square-root Gaussian kernel $\sqrt{g(x)} = \exp(-x^2 / (4\sigma^2))$ for $\sigma > 0$
(totalized to `0` when `σ ≤ 0`). -/
noncomputable def sqrtGaussianKernel (σ x : ℝ) : ℝ :=
  if 0 < σ then Real.exp (-(x ^ 2) / (4 * σ ^ 2)) else 0

lemma sqrtGaussianKernel_def (σ x : ℝ) :
    sqrtGaussianKernel σ x = if 0 < σ then Real.exp (-(x ^ 2) / (4 * σ ^ 2)) else 0 := by rfl

lemma sqrtGaussianKernel_def_of_pos {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    sqrtGaussianKernel σ x = Real.exp (-(x ^ 2) / (4 * σ ^ 2)) := by
  simp [sqrtGaussianKernel_def, hσ]

/-- `gaussianKernel σ x` is strictly positive whenever `0 < σ`. -/
theorem gaussianKernel_pos {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : 0 < gaussianKernel σ x := by
  rw [gaussianKernel_def_of_pos hσ]
  exact Real.exp_pos _

/-- `sqrtGaussianKernel σ x` is strictly positive whenever `0 < σ`. -/
theorem sqrtGaussianKernel_pos {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : 0 < sqrtGaussianKernel σ x := by
  rw [sqrtGaussianKernel_def_of_pos hσ]
  exact Real.exp_pos _

lemma gaussianKernel_nonneg (σ x : ℝ) : 0 ≤ gaussianKernel σ x := by
  by_cases hσ : 0 < σ
  · exact (gaussianKernel_pos hσ x).le
  · simp [gaussianKernel_def, hσ]

lemma sqrtGaussianKernel_nonneg (σ x : ℝ) : 0 ≤ sqrtGaussianKernel σ x := by
  by_cases hσ : 0 < σ
  · exact (sqrtGaussianKernel_pos hσ x).le
  · simp [sqrtGaussianKernel_def, hσ]

@[simp]
lemma gaussianKernel_zero_right {σ : ℝ} (hσ : 0 < σ) : gaussianKernel σ 0 = 1 := by
  simp [gaussianKernel_def_of_pos hσ]

@[simp]
lemma sqrtGaussianKernel_zero_right {σ : ℝ} (hσ : 0 < σ) : sqrtGaussianKernel σ 0 = 1 := by
  simp [sqrtGaussianKernel_def_of_pos hσ]

/-- `gaussianKernel σ` is bounded above by `1` for all `σ, x : ℝ`. -/
theorem gaussianKernel_le_one (σ x : ℝ) : gaussianKernel σ x ≤ 1 := by
  by_cases hσ : 0 < σ
  · rw [gaussianKernel_def_of_pos hσ, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)
  · simp [gaussianKernel_def, hσ]

/-- When `0 < σ` and `x ≠ 0`, `gaussianKernel σ x` is strictly less than `1`. -/
theorem gaussianKernel_lt_one {σ x : ℝ} (hσ : 0 < σ) (hx : x ≠ 0) :
    gaussianKernel σ x < 1 := by
  rw [gaussianKernel_def_of_pos hσ, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hx))
    (mul_pos two_pos (sq_pos_of_ne_zero hσ.ne'))

/-- `sqrtGaussianKernel σ` is bounded above by `1` for all `σ, x : ℝ`. -/
theorem sqrtGaussianKernel_le_one (σ x : ℝ) : sqrtGaussianKernel σ x ≤ 1 := by
  by_cases hσ : 0 < σ
  · rw [sqrtGaussianKernel_def_of_pos hσ, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)
  · simp [sqrtGaussianKernel_def, hσ]

/-- Squaring `sqrtGaussianKernel σ x` recovers `gaussianKernel σ x`. -/
theorem sqrtGaussianKernel_sq (σ x : ℝ) :
    (sqrtGaussianKernel σ x) ^ 2 = gaussianKernel σ x := by
  by_cases hσ : 0 < σ
  · rw [sqrtGaussianKernel_def_of_pos hσ, gaussianKernel_def_of_pos hσ, sq, ← Real.exp_add]
    congr 1
    ring
  · simp [sqrtGaussianKernel_def, gaussianKernel_def, hσ]

/-- `Real.sqrt (gaussianKernel σ x)` equals `sqrtGaussianKernel σ x`. -/
theorem sqrt_gaussianKernel_eq (σ x : ℝ) :
    Real.sqrt (gaussianKernel σ x) = sqrtGaussianKernel σ x := by
  rw [← sqrtGaussianKernel_sq, Real.sqrt_sq (sqrtGaussianKernel_nonneg σ x)]

/-- Even symmetrized Gaussian surrogate $\tilde{g}_\omega(x) = \exp(-( |x| - \omega )^2 /
(2\sigma^2))$. -/
noncomputable def symmGaussianKernel (σ ω x : ℝ) : ℝ :=
  gaussianKernel σ (|x| - ω)

lemma symmGaussianKernel_def (σ ω x : ℝ) :
    symmGaussianKernel σ ω x = gaussianKernel σ (|x| - ω) := by rfl

/-- Square-root even symmetrized Gaussian surrogate
$\sqrt{\tilde{g}_\omega(x)} = \exp(-( |x| - \omega )^2 / (4\sigma^2))$. -/
noncomputable def sqrtSymmGaussianKernel (σ ω x : ℝ) : ℝ :=
  sqrtGaussianKernel σ (|x| - ω)

lemma sqrtSymmGaussianKernel_def (σ ω x : ℝ) :
    sqrtSymmGaussianKernel σ ω x = sqrtGaussianKernel σ (|x| - ω) := by rfl

/-- Even parity $\tilde{g}_\omega(-x) = \tilde{g}_\omega(x)$ of `symmGaussianKernel`. -/
theorem symmGaussianKernel_even (σ ω x : ℝ) :
    symmGaussianKernel σ ω (-x) = symmGaussianKernel σ ω x := by
  simp [symmGaussianKernel_def]

/-- Even parity $\sqrt{\tilde{g}_\omega(-x)} = \sqrt{\tilde{g}_\omega(x)}$ of
`sqrtSymmGaussianKernel`, enabling pure even-parity QSP polynomial approximation. -/
theorem sqrtSymmGaussianKernel_even (σ ω x : ℝ) :
    sqrtSymmGaussianKernel σ ω (-x) = sqrtSymmGaussianKernel σ ω x := by
  simp [sqrtSymmGaussianKernel_def]

/-- Squaring `sqrtSymmGaussianKernel σ ω x` recovers `symmGaussianKernel σ ω x`. -/
theorem sqrtSymmGaussianKernel_sq (σ ω x : ℝ) :
    (sqrtSymmGaussianKernel σ ω x) ^ 2 = symmGaussianKernel σ ω x :=
  sqrtGaussianKernel_sq σ (|x| - ω)

lemma sqrtSymmGaussianKernel_nonneg (σ ω x : ℝ) : 0 ≤ sqrtSymmGaussianKernel σ ω x :=
  sqrtGaussianKernel_nonneg σ (|x| - ω)

lemma sqrtSymmGaussianKernel_le_one (σ ω x : ℝ) : sqrtSymmGaussianKernel σ ω x ≤ 1 :=
  sqrtGaussianKernel_le_one σ (|x| - ω)

lemma symmGaussianKernel_nonneg (σ ω x : ℝ) : 0 ≤ symmGaussianKernel σ ω x :=
  gaussianKernel_nonneg σ (|x| - ω)

lemma symmGaussianKernel_le_one (σ ω x : ℝ) : symmGaussianKernel σ ω x ≤ 1 :=
  gaussianKernel_le_one σ (|x| - ω)

/-- On nonnegative spectral arguments `0 ≤ x`, `symmGaussianKernel σ ω x` agrees identically with
`gaussianKernel σ (x - ω)`. -/
theorem symmGaussianKernel_eq_of_nonneg (σ ω : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    symmGaussianKernel σ ω x = gaussianKernel σ (x - ω) := by
  rw [symmGaussianKernel_def, abs_of_nonneg hx]

/-- On nonnegative spectral arguments `0 ≤ x`, `sqrtSymmGaussianKernel σ ω x` agrees identically
with `sqrtGaussianKernel σ (x - ω)`. -/
theorem sqrtSymmGaussianKernel_eq_of_nonneg (σ ω : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    sqrtSymmGaussianKernel σ ω x = sqrtGaussianKernel σ (x - ω) := by
  rw [sqrtSymmGaussianKernel_def, abs_of_nonneg hx]

/-- Counterexample to the literal unsigned exponents $\exp((|x| - \omega)^2 / (2\sigma^2))$ and
$\exp((|x| - \omega)^2 / (4\sigma^2))$: whenever `σ ≠ 0` and `|x| ≠ ω`, both literal expressions
strictly exceed `1`. -/
theorem literal_unsigned_symmGaussian_exceeds_one {σ ω x : ℝ} (hσ : σ ≠ 0) (hx : |x| ≠ ω) :
    1 < Real.exp ((|x| - ω) ^ 2 / (4 * σ ^ 2)) ∧
      1 < Real.exp ((|x| - ω) ^ 2 / (2 * σ ^ 2)) := by
  have hnum : 0 < (|x| - ω) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  exact ⟨Real.one_lt_exp_iff.mpr (div_pos hnum (by positivity)),
    Real.one_lt_exp_iff.mpr (div_pos hnum (by positivity))⟩

/-- Every QSP polynomial `P = (qspPolyPair Φ).1` satisfies `‖P.eval (t : ℂ)‖ ≤ 1` for all
`t ∈ Set.Icc (-1 : ℝ) 1`. -/
theorem norm_qspPolyPair_fst_le_one {d : ℕ} (Φ : Fin (d + 1) → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ‖(qspPolyPair Φ).1.eval (t : ℂ)‖ ≤ 1 := by
  have htabs : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
  have hunit : qspTargetMatrix (qspPolyPair Φ).1 (qspPolyPair Φ).2 t ∈
      Matrix.unitaryGroup Bool ℂ := by
    rw [← qspCircuitMatrix_eq_qspTargetMatrix_qspPolyPair Φ htabs]
    exact qspCircuitMatrix_mem_unitaryGroup Φ htabs
  have hcol := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hunit) false) false
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fintype.sum_bool,
    Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
    qspTargetMatrix_false_false, Matrix.one_apply_eq] at hcol
  have hre := congrArg Complex.re hcol
  simp only [Complex.add_re, Complex.star_def, mul_comm (starRingEnd ℂ _) _, Complex.mul_conj,
    Complex.ofReal_re, Complex.one_re, Complex.normSq_eq_norm_sq] at hre
  have hsq : ‖(qspPolyPair Φ).1.eval (t : ℂ)‖ ^ 2 ≤ 1 ^ 2 := by
    nlinarith [sq_nonneg ‖qspTargetMatrix (qspPolyPair Φ).1 (qspPolyPair Φ).2 t true false‖]
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- QSP unachievability of the literal unsigned expression $\exp((|x| - \omega)^2 / (4\sigma^2))$:
for every degree `d`, phase vector `Φ : Fin (d + 1) → ℝ`, `σ ≠ 0`, and `x ∈ [-1, 1]` with
`|x| ≠ ω`, the approximation error is bounded below by the strictly positive gap
`Real.exp ((|x| - ω) ^ 2 / (4 * σ ^ 2)) - 1 > 0`. -/
theorem literal_unsigned_symmGaussian_not_qsp_bounded {d : ℕ} (Φ : Fin (d + 1) → ℝ)
    {σ ω x : ℝ} (hσ : σ ≠ 0) (hx_mem : x ∈ Set.Icc (-1 : ℝ) 1) (hx : |x| ≠ ω) :
    0 < Real.exp ((|x| - ω) ^ 2 / (4 * σ ^ 2)) - 1 ∧
      Real.exp ((|x| - ω) ^ 2 / (4 * σ ^ 2)) - 1 ≤
        ‖(qspPolyPair Φ).1.eval (x : ℂ) -
          ((Real.exp ((|x| - ω) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ)‖ := by
  have hgt := (literal_unsigned_symmGaussian_exceeds_one hσ hx).1
  have hle := norm_qspPolyPair_fst_le_one Φ hx_mem
  refine ⟨sub_pos.mpr hgt, ?_⟩
  have htri := norm_sub_norm_le ((Real.exp ((|x| - ω) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ)
    ((qspPolyPair Φ).1.eval (x : ℂ))
  rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at htri
  linarith

/-- Regularized functional density of states `2^{-n} Re Tr(K(H'))` of an `n`-qubit matrix `H'`
with respect to a real smoothing kernel `K : ℝ → ℝ`. -/
noncomputable def matrixKernelDOS {n : ℕ} (K : ℝ → ℝ)
    (H' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℝ :=
  (2 ^ n : ℝ)⁻¹ * (cfc K H').trace.re

lemma matrixKernelDOS_def {n : ℕ} (K : ℝ → ℝ)
    (H' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    matrixKernelDOS K H' = (2 ^ n : ℝ)⁻¹ * (cfc K H').trace.re := by rfl

/-- Gaussian-regularized density of states
$d_g(\omega) = 2^{-n} \mathrm{Re}\,\mathrm{Tr}\bigl(g(H' - \omega I)\bigr)$. -/
noncomputable def gaussianDOS {n : ℕ} (σ ω : ℝ)
    (H' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℝ :=
  matrixKernelDOS (fun x ↦ gaussianKernel σ (x - ω)) H'

lemma gaussianDOS_def {n : ℕ} (σ ω : ℝ)
    (H' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    gaussianDOS σ ω H' = matrixKernelDOS (fun x ↦ gaussianKernel σ (x - ω)) H' := by rfl

/-- Even-symmetrized Gaussian density of states
$d_{\tilde{g}}(\omega) = 2^{-n} \mathrm{Re}\,\mathrm{Tr}\bigl(\tilde{g}_\omega(H')\bigr)$. -/
noncomputable def symmGaussianDOS {n : ℕ} (σ ω : ℝ)
    (H' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℝ :=
  matrixKernelDOS (symmGaussianKernel σ ω) H'

lemma symmGaussianDOS_def {n : ℕ} (σ ω : ℝ)
    (H' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    symmGaussianDOS σ ω H' = matrixKernelDOS (symmGaussianKernel σ ω) H' := by rfl

/-- Spectral trace formula for `matrixKernelDOS`: for any Hermitian `n`-qubit matrix `H'`,
`matrixKernelDOS K H'` equals the normalized eigenvalue average
`2^{-n} ∑ i, K (hH.eigenvalues i)`. -/
theorem matrixKernelDOS_eq_sum_eigenvalues {n : ℕ} (K : ℝ → ℝ)
    {H' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H'.IsHermitian) :
    matrixKernelDOS K H' = (2 ^ n : ℝ)⁻¹ * ∑ i : Fin n → Bool, K (hH.eigenvalues i) := by
  rw [matrixKernelDOS_def, hH.trace_cfc, Complex.re_sum]
  simp

/-- Spectral eigenvalue-sum identity for the Gaussian-regularized density of states (`0 < σ`):
$d_g(\omega) = 2^{-n} \sum_j \exp(-(\lambda_j - \omega)^2 / (2\sigma^2))$. -/
theorem gaussianDOS_eq_sum_eigenvalues {n : ℕ} (σ ω : ℝ) (hσ : 0 < σ)
    {H' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H'.IsHermitian) :
    gaussianDOS σ ω H' =
      (2 ^ n : ℝ)⁻¹ * ∑ i : Fin n → Bool,
        Real.exp (-((hH.eigenvalues i - ω) ^ 2) / (2 * σ ^ 2)) := by
  rw [gaussianDOS_def, matrixKernelDOS_eq_sum_eigenvalues _ hH]
  simp_rw [gaussianKernel_def_of_pos hσ]

/-- Spectral eigenvalue-sum identity for the symmetrized Gaussian density of states (`0 < σ`):
$d_{\tilde{g}}(\omega) = 2^{-n} \sum_j \exp(-(|\lambda_j| - \omega)^2 / (2\sigma^2))$. -/
theorem symmGaussianDOS_eq_sum_eigenvalues {n : ℕ} (σ ω : ℝ) (hσ : 0 < σ)
    {H' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H'.IsHermitian) :
    symmGaussianDOS σ ω H' =
      (2 ^ n : ℝ)⁻¹ * ∑ i : Fin n → Bool,
        Real.exp (-((|hH.eigenvalues i| - ω) ^ 2) / (2 * σ ^ 2)) := by
  rw [symmGaussianDOS_def, matrixKernelDOS_eq_sum_eigenvalues _ hH]
  simp_rw [symmGaussianKernel_def, gaussianKernel_def_of_pos hσ]

/-- Whenever `0 < σ` and `H'` is positive-semidefinite, all eigenvalues of `H'` are nonnegative
and `symmGaussianDOS σ ω H'` equals `gaussianDOS σ ω H'` with zero symmetrization error. -/
theorem symmGaussianDOS_eq_gaussianDOS_of_posSemidef {n : ℕ} (σ ω : ℝ) (hσ : 0 < σ)
    {H' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hPSD : H'.PosSemidef) :
    symmGaussianDOS σ ω H' = gaussianDOS σ ω H' := by
  rw [symmGaussianDOS_eq_sum_eigenvalues σ ω hσ hPSD.isHermitian,
    gaussianDOS_eq_sum_eigenvalues σ ω hσ hPSD.isHermitian]
  refine congrArg ((2 ^ n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [abs_of_nonneg (hPSD.eigenvalues_nonneg i)]

/-! ### 2. Positive-semidefiniteness of `threeNucleonHamiltonian` and exact DOS agreement -/

private lemma isExactBlockEncoding_of_qubit {m n : ℕ} {α : ℝ}
    {U_B : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (h : IsExactQubitBlockEncoding m n α U_B A) :
    IsExactBlockEncoding (fun _ : Fin m ↦ false) α U_B A :=
  (isExactBlockEncoding_iff _ α U_B A).mpr ((isExactQubitBlockEncoding_iff m n α U_B A).mp h)

private lemma qubit_blockEncoding_entry_eq {m n : ℕ}
    {U_B : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (h : IsExactQubitBlockEncoding m n 1 U_B A) (j k : Fin n → Bool) :
    U_B (fun _ : Fin m ↦ false, j) (fun _ : Fin m ↦ false, k) = A j k := by
  simpa using (isExactBlockEncoding_of_qubit h).entry_eq j k

private lemma eigenvalue_mem_Icc_of_isExactQubitBlockEncoding {m n : ℕ}
    {U_B : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    {H' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hBE : IsExactQubitBlockEncoding m n 1 U_B H') (hH : H'.IsHermitian)
    (i : Fin n → Bool) :
    hH.eigenvalues i ∈ Set.Icc (-1 : ℝ) 1 := by
  have hU : U_B ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ :=
    ((isExactQubitBlockEncoding_iff m n 1 U_B H').mp hBE).2.1
  let v := (hH.eigenvectorBasis i).ofLp
  have hv_eig : H' *ᵥ v = ((hH.eigenvalues i : ℝ) : ℂ) • v := by
    ext k; simpa [v] using congrFun (hH.mulVec_eigenvectorBasis i) k
  have hv_ne : v ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have hn := hH.eigenvectorBasis.orthonormal.1 i
    have hzero : hH.eigenvectorBasis i = 0 := by ext k; exact congrFun h0 k
    rwa [hzero, norm_zero] at hn
  have habs := abs_eigenvalue_le_one_of_unitary_blockEncoding U_B hU H'
    (qubit_blockEncoding_entry_eq hBE) hv_eig hv_ne
  exact ⟨(abs_le.mp habs).1, (abs_le.mp habs).2⟩

/-- Scaled six-qubit pairing Hamiltonian $\mathcal{H}'_{\mathrm{pair}} = \mathcal{H}_{\mathrm{pair}}
/ 16$ block-encoded with unit scale by `threeNucleonCircuit5` and `threeNucleonCircuit6`. -/
noncomputable def scaledThreeNucleonHamiltonian : Matrix (Fin 6 → Bool) (Fin 6 → Bool) ℂ :=
  (1 / 16 : ℂ) • threeNucleonHamiltonian

lemma scaledThreeNucleonHamiltonian_def :
    scaledThreeNucleonHamiltonian = (1 / 16 : ℂ) • threeNucleonHamiltonian := by rfl

/-- Exact Gram factorization $\mathcal{H}_{\mathrm{pair}} = B^\dagger B$ where
$B = \sum_{l=0}^2 a_l = \sum_{l=0}^2 \mathrm{pairAnnihilate}\ 3\ l$. -/
theorem threeNucleonHamiltonian_eq_conjTranspose_mul_self :
    threeNucleonHamiltonian =
      (∑ l : Fin 3, pairAnnihilate 3 l)ᴴ * (∑ l : Fin 3, pairAnnihilate 3 l) := by
  rw [threeNucleonHamiltonian_eq_sum_pair, Matrix.conjTranspose_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  rw [pairAnnihilate_conjTranspose, Finset.mul_sum]

/-- `threeNucleonHamiltonian` is positive-semidefinite on the 64-dimensional six-qubit Fock
space. -/
theorem threeNucleonHamiltonian_posSemidef : threeNucleonHamiltonian.PosSemidef := by
  rw [threeNucleonHamiltonian_eq_conjTranspose_mul_self]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- `scaledThreeNucleonHamiltonian` is positive-semidefinite on the 64-dimensional six-qubit Fock
space. -/
theorem scaledThreeNucleonHamiltonian_posSemidef :
    scaledThreeNucleonHamiltonian.PosSemidef := by
  have hfac : scaledThreeNucleonHamiltonian =
      ((1 / 4 : ℂ) • ∑ l : Fin 3, pairAnnihilate 3 l)ᴴ *
        ((1 / 4 : ℂ) • ∑ l : Fin 3, pairAnnihilate 3 l) := by
    rw [scaledThreeNucleonHamiltonian_def, threeNucleonHamiltonian_eq_conjTranspose_mul_self,
      Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    norm_num
  rw [hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- `scaledThreeNucleonHamiltonian` is Hermitian. -/
theorem scaledThreeNucleonHamiltonian_isHermitian :
    scaledThreeNucleonHamiltonian.IsHermitian :=
  scaledThreeNucleonHamiltonian_posSemidef.isHermitian

/-- `threeNucleonCircuit5` is a `(1, 5)` exact qubit block-encoding of
`scaledThreeNucleonHamiltonian`. -/
theorem threeNucleonCircuit5_isExactQubitBlockEncoding_scaled :
    IsExactQubitBlockEncoding 5 6 1 threeNucleonCircuit5 scaledThreeNucleonHamiltonian := by
  have h := (isExactBlockEncoding_of_qubit
    threeNucleonCircuit5_isExactQubitBlockEncoding).inv_smul (by norm_num : (0 : ℝ) < 16)
  rw [isExactQubitBlockEncoding_iff, ← isExactBlockEncoding_iff, scaledThreeNucleonHamiltonian_def]
  convert h using 2
  norm_num

/-- `threeNucleonCircuit6` is a `(1, 6)` exact qubit block-encoding of
`scaledThreeNucleonHamiltonian`. -/
theorem threeNucleonCircuit6_isExactQubitBlockEncoding_scaled :
    IsExactQubitBlockEncoding 6 6 1 threeNucleonCircuit6 scaledThreeNucleonHamiltonian := by
  have h := (isExactBlockEncoding_of_qubit
    threeNucleonCircuit6_isExactQubitBlockEncoding).inv_smul (by norm_num : (0 : ℝ) < 16)
  rw [isExactQubitBlockEncoding_iff, ← isExactBlockEncoding_iff, scaledThreeNucleonHamiltonian_def]
  convert h using 2
  norm_num

/-- Every eigenvalue of `scaledThreeNucleonHamiltonian` on the 64-dimensional Fock space lies in
`[0, 1]`. -/
theorem scaledThreeNucleonHamiltonian_eigenvalues_mem_Icc (i : Fin 6 → Bool) :
    scaledThreeNucleonHamiltonian_isHermitian.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨scaledThreeNucleonHamiltonian_posSemidef.eigenvalues_nonneg i,
    (eigenvalue_mem_Icc_of_isExactQubitBlockEncoding
      threeNucleonCircuit5_isExactQubitBlockEncoding_scaled
      scaledThreeNucleonHamiltonian_isHermitian i).2⟩

/-- Exact zero-error agreement of `symmGaussianDOS` and `gaussianDOS` on
`scaledThreeNucleonHamiltonian` for `0 < σ`. -/
theorem symmGaussianDOS_scaledThreeNucleon_eq_gaussianDOS (σ ω : ℝ) (hσ : 0 < σ) :
    symmGaussianDOS σ ω scaledThreeNucleonHamiltonian =
      gaussianDOS σ ω scaledThreeNucleonHamiltonian :=
  symmGaussianDOS_eq_gaussianDOS_of_posSemidef σ ω hσ scaledThreeNucleonHamiltonian_posSemidef

/-! ### 3. Thermofield-double state $|\chi\rangle$ and trace-norm identity -/

/-- Maximally entangled $2n$-qubit thermofield-double state
$|\chi\rangle = 2^{-n/2} \sum_{x \in \{0,1\}^n} |x\rangle|x\rangle$. -/
noncomputable def thermofieldDoubleState (n : ℕ) :
    (Fin n → Bool) × (Fin n → Bool) → ℂ :=
  ((Real.sqrt (2 ^ n : ℕ) : ℝ) : ℂ)⁻¹ • ∑ x : Fin n → Bool, Pi.single (x, x) 1

lemma thermofieldDoubleState_def (n : ℕ) :
    thermofieldDoubleState n =
      ((Real.sqrt (2 ^ n : ℕ) : ℝ) : ℂ)⁻¹ • ∑ x : Fin n → Bool, Pi.single (x, x) 1 := by rfl

@[simp]
lemma thermofieldDoubleState_apply (n : ℕ) (x y : Fin n → Bool) :
    thermofieldDoubleState n (x, y) =
      if x = y then ((Real.sqrt (2 ^ n : ℕ) : ℝ) : ℂ)⁻¹ else 0 := by
  rw [thermofieldDoubleState_def, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    Finset.sum_eq_single x (fun z _ hz ↦ by simp [Prod.ext_iff, hz.symm]) (by simp)]
  by_cases hxy : x = y <;> simp [hxy, Prod.ext_iff]

/-- Preparing `thermofieldDoubleState n` from $|0^n\rangle|0^n\rangle$ via Hadamard layer
`diffusionOp n ⊗ₖ 1` followed by `cnotChain n`. -/
theorem cnotChain_diffusion_eq_thermofieldDoubleState (n : ℕ) :
    (cnotChain n * (diffusionOp n ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))) *ᵥ
        Pi.single (fun _ : Fin n ↦ false, fun _ : Fin n ↦ false) 1 =
      thermofieldDoubleState n :=
  cnotChain_diffusion_mulVec_zero n

private def matchingPairCNOTPerm (n : ℕ) (r : Fin n) :
    Equiv.Perm ((Fin n → Bool) × (Fin n → Bool)) where
  toFun p := (p.1, Function.update p.2 r (xor (p.1 r) (p.2 r)))
  invFun p := (p.1, Function.update p.2 r (xor (p.1 r) (p.2 r)))
  left_inv := fun ⟨_, _⟩ ↦ by
    ext i
    · rfl
    · by_cases hi : i = r
      · subst hi; simp
      · simp [hi]
  right_inv := fun ⟨_, _⟩ ↦ by
    ext i
    · rfl
    · by_cases hi : i = r
      · subst hi; simp
      · simp [hi]

/-- Elementary two-qubit CNOT gate coupling control wire `r` of the first `n`-qubit register to
target wire `r` of the second `n`-qubit register. -/
def matchingPairCNOT (n : ℕ) (r : Fin n) :
    Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  Matrix.of fun p q ↦ if p = (q.1, Function.update q.2 r (xor (q.1 r) (q.2 r))) then 1 else 0

lemma matchingPairCNOT_def (n : ℕ) (r : Fin n) :
    matchingPairCNOT n r =
      Matrix.of fun p q ↦
        if p = (q.1, Function.update q.2 r (xor (q.1 r) (q.2 r))) then 1 else 0 := by rfl

private lemma matchingPairCNOT_eq_perm (n : ℕ) (r : Fin n) :
    matchingPairCNOT n r =
      Matrix.of fun p q ↦ if p = matchingPairCNOTPerm n r q then 1 else 0 := by rfl

private lemma permMatrix_mul {α : Type*} [Fintype α] [DecidableEq α] (σ₁ σ₂ : Equiv.Perm α) :
    (Matrix.of fun x y : α ↦ if x = σ₁ y then (1 : ℂ) else 0) *
        (Matrix.of fun x y : α ↦ if x = σ₂ y then (1 : ℂ) else 0) =
      Matrix.of fun x y : α ↦ if x = (σ₁ * σ₂) y then (1 : ℂ) else 0 := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Finset.sum_eq_single (σ₂ y) (fun z _ hz ↦ by simp [hz]) (by simp)]
  by_cases hx : x = σ₁ (σ₂ y) <;> simp [hx]

/-- Each matching two-qubit CNOT gate `matchingPairCNOT n r` is unitary. -/
theorem matchingPairCNOT_mem_unitaryGroup (n : ℕ) (r : Fin n) :
    matchingPairCNOT n r ∈
      Matrix.unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hct : (matchingPairCNOT n r)ᴴ = matchingPairCNOT n r := by
    ext p q
    simp only [Matrix.conjTranspose_apply, matchingPairCNOT_eq_perm, Matrix.of_apply]
    have heq : (q = matchingPairCNOTPerm n r p) ↔ (p = matchingPairCNOTPerm n r q) :=
      ⟨fun h ↦ by rw [h]; exact ((matchingPairCNOTPerm n r).left_inv p).symm,
       fun h ↦ by rw [h]; exact ((matchingPairCNOTPerm n r).left_inv q).symm⟩
    simp only [heq]
    split_ifs <;> simp
  rw [hct, matchingPairCNOT_eq_perm, permMatrix_mul]
  ext p q
  have hinv : matchingPairCNOTPerm n r (matchingPairCNOTPerm n r q) = q :=
    (matchingPairCNOTPerm n r).left_inv q
  simp [hinv, Matrix.one_apply]

/-- At `n = 3`, `cnotChain 3` factors into the three commuting two-qubit CNOT gates coupling wires
`0 → 3`, `1 → 4`, and `2 → 5`. -/
theorem matchingPairCNOT_three_prod_eq_cnotChain :
    matchingPairCNOT 3 2 * matchingPairCNOT 3 1 * matchingPairCNOT 3 0 = cnotChain 3 ∧
      matchingPairCNOT 3 0 * matchingPairCNOT 3 1 * matchingPairCNOT 3 2 = cnotChain 3 := by
  constructor
  · rw [matchingPairCNOT_eq_perm, matchingPairCNOT_eq_perm, matchingPairCNOT_eq_perm,
      permMatrix_mul, permMatrix_mul]
    ext p q
    rw [Matrix.of_apply, cnotChain_apply]
    have hperm : (matchingPairCNOTPerm 3 2 * matchingPairCNOTPerm 3 1 *
        matchingPairCNOTPerm 3 0) q = (q.1, fun i : Fin 3 ↦ xor (q.1 i) (q.2 i)) := by
      ext i
      · rfl
      · fin_cases i <;> simp [matchingPairCNOTPerm]
    rw [hperm]
  · rw [matchingPairCNOT_eq_perm, matchingPairCNOT_eq_perm, matchingPairCNOT_eq_perm,
      permMatrix_mul, permMatrix_mul]
    ext p q
    rw [Matrix.of_apply, cnotChain_apply]
    have hperm : (matchingPairCNOTPerm 3 0 * matchingPairCNOTPerm 3 1 *
        matchingPairCNOTPerm 3 2) q = (q.1, fun i : Fin 3 ↦ xor (q.1 i) (q.2 i)) := by
      ext i
      · rfl
      · fin_cases i <;> simp [matchingPairCNOTPerm]
    rw [hperm]

/-- Choi–Jamiołkowski amplitude identity: applying `M ⊗ₖ 1` to `thermofieldDoubleState n` produces
the vector with `(y, z)` coordinate `2^{-n/2} * M y z`. -/
theorem kronecker_one_mulVec_thermofieldDoubleState_apply {n : ℕ}
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (y z : Fin n → Bool) :
    ((M ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *ᵥ thermofieldDoubleState n) (y, z) =
      ((Real.sqrt (2 ^ n : ℕ) : ℝ) : ℂ)⁻¹ * M y z := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hinner : ∀ x : Fin n → Bool,
      (∑ w : Fin n → Bool,
        (M ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) (y, z) (x, w) *
          thermofieldDoubleState n (x, w)) =
        if z = x then ((Real.sqrt (2 ^ n : ℕ) : ℝ) : ℂ)⁻¹ * M y x else 0 := fun x ↦ by
    rw [Finset.sum_eq_single x (fun w _ hw ↦ by simp [hw.symm]) (by simp)]
    simp only [Matrix.kronecker_apply, Matrix.one_apply, thermofieldDoubleState_apply, ↓reduceIte]
    split_ifs <;> ring
  simp_rw [hinner]
  rw [Finset.sum_eq_single z (fun x _ hx ↦ by simp [hx.symm]) (by simp)]
  simp

/-- Squared $\ell^2$-norm identity on the thermofield-double state: for any `n`-qubit matrix `M`,
the total squared norm of `(M ⊗ₖ 1) *ᵥ thermofieldDoubleState n` equals
`(2 ^ n : ℝ)⁻¹ * (Mᴴ * M).trace.re`. -/
theorem thermofield_norm_sq_eq_re_trace {n : ℕ}
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (∑ p : (Fin n → Bool) × (Fin n → Bool),
      ‖((M ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *ᵥ
        thermofieldDoubleState n) p‖ ^ 2) =
      (2 ^ n : ℝ)⁻¹ * (Mᴴ * M).trace.re := by
  have hinv_sq : ‖(((Real.sqrt (2 ^ n : ℕ) : ℝ) : ℂ)⁻¹)‖ ^ 2 = (2 ^ n : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have hterm : ∀ p : (Fin n → Bool) × (Fin n → Bool),
      ‖((M ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *ᵥ
        thermofieldDoubleState n) p‖ ^ 2 = (2 ^ n : ℝ)⁻¹ * ‖M p.1 p.2‖ ^ 2 := fun ⟨y, z⟩ ↦ by
    rw [kronecker_one_mulVec_thermofieldDoubleState_apply, norm_mul, mul_pow, hinv_sq]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_comm, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm (starRingEnd ℂ _) _,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma isHermitian_cfc_real {n : ℕ} (H' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (f : ℝ → ℝ) : (cfc f H').IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate f H')

private lemma cfc_conjTranspose_mul_self_eq_cfc_sq {n : ℕ}
    (H' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (f : ℝ → ℝ) :
    (cfc f H')ᴴ * cfc f H' = cfc (fun x ↦ f x ^ 2) H' := by
  rw [(isHermitian_cfc_real H' f).eq,
    ← _root_.cfc_mul f f H' (H'.finite_real_spectrum.continuousOn f)
      (H'.finite_real_spectrum.continuousOn f)]
  exact cfc_congr fun x _ ↦ (sq (f x)).symm

/-- Functional-calculus thermofield trace identity: for any Hermitian `H'` and nonnegative kernel
`K : ℝ → ℝ` (`∀ x, 0 ≤ K x`), applying `cfc (fun x ↦ Real.sqrt (K x)) H' ⊗ₖ 1` to
`thermofieldDoubleState n` produces a vector with squared $\ell^2$-norm equal to
`matrixKernelDOS K H'`. -/
theorem thermofield_cfc_sqrt_norm_sq_eq_matrixKernelDOS {n : ℕ} {K : ℝ → ℝ}
    (hK : ∀ x, 0 ≤ K x) {H' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H'.IsHermitian) :
    (∑ p : (Fin n → Bool) × (Fin n → Bool),
      ‖((cfc (fun x ↦ Real.sqrt (K x)) H' ⊗ₖ
        (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *ᵥ thermofieldDoubleState n) p‖ ^ 2) =
      matrixKernelDOS K H' := by
  rw [thermofield_norm_sq_eq_re_trace, cfc_conjTranspose_mul_self_eq_cfc_sq H',
    ← matrixKernelDOS_def, matrixKernelDOS_eq_sum_eigenvalues _ hH,
    matrixKernelDOS_eq_sum_eigenvalues _ hH]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hK (hH.eigenvalues i))

/-- For `0 < σ`, applying `cfc (fun x ↦ sqrtGaussianKernel σ (x - ω)) H' ⊗ₖ 1` to
`thermofieldDoubleState n` yields a state whose squared $\ell^2$-norm equals `gaussianDOS σ ω H'`
exactly. -/
theorem thermofield_sqrtGaussian_norm_sq_eq_gaussianDOS {n : ℕ} (σ ω : ℝ) (hσ : 0 < σ)
    {H' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H'.IsHermitian) :
    (∑ p : (Fin n → Bool) × (Fin n → Bool),
      ‖((cfc (fun x ↦ sqrtGaussianKernel σ (x - ω)) H' ⊗ₖ
        (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *ᵥ thermofieldDoubleState n) p‖ ^ 2) =
      gaussianDOS σ ω H' := by
  have hsqrt : (fun x ↦ sqrtGaussianKernel σ (x - ω)) =
      fun x ↦ Real.sqrt (gaussianKernel σ (x - ω)) := by
    ext x
    rw [sqrtGaussianKernel_def_of_pos hσ, gaussianKernel_def_of_pos hσ,
      ← Real.sqrt_sq (Real.exp_pos _).le, sq, ← Real.exp_add]
    congr 2
    ring
  rw [hsqrt, gaussianDOS_def]
  exact thermofield_cfc_sqrt_norm_sq_eq_matrixKernelDOS
    (fun x ↦ (gaussianKernel_pos hσ (x - ω)).le) hH

/-- For `0 < σ`, applying `cfc (sqrtSymmGaussianKernel σ ω) H' ⊗ₖ 1` to `thermofieldDoubleState n`
yields a state whose squared $\ell^2$-norm equals `symmGaussianDOS σ ω H'` exactly. -/
theorem thermofield_sqrtSymmGaussian_norm_sq_eq_symmGaussianDOS {n : ℕ} (σ ω : ℝ) (hσ : 0 < σ)
    {H' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H'.IsHermitian) :
    (∑ p : (Fin n → Bool) × (Fin n → Bool),
      ‖((cfc (sqrtSymmGaussianKernel σ ω) H' ⊗ₖ
        (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *ᵥ thermofieldDoubleState n) p‖ ^ 2) =
      symmGaussianDOS σ ω H' := by
  have hsqrt : sqrtSymmGaussianKernel σ ω =
      fun x ↦ Real.sqrt (symmGaussianKernel σ ω x) := by
    ext x
    rw [sqrtSymmGaussianKernel_def, symmGaussianKernel_def,
      sqrtGaussianKernel_def_of_pos hσ, gaussianKernel_def_of_pos hσ,
      ← Real.sqrt_sq (Real.exp_pos _).le, sq, ← Real.exp_add]
    congr 2
    ring
  rw [hsqrt, symmGaussianDOS_def]
  exact thermofield_cfc_sqrt_norm_sq_eq_matrixKernelDOS
    (fun x ↦ (gaussianKernel_pos hσ (|x| - ω)).le) hH

/-! ### 4. Complete QSVT + thermofield-double DOS quantum circuit -/

/-- Composite `(1 + m + 2n)`-qubit workspace `((s, (a, x)), y)` for the QSVT density-of-states
circuit: signal qubit `s : Bool`, `m`-qubit block-encoding ancilla `a : Fin m → Bool`, first
`n`-qubit Fock register `x : Fin n → Bool`, and second `n`-qubit thermofield partner register
`y : Fin n → Bool`. -/
abbrev DOSReg (m n : ℕ) : Type :=
  (Bool × ((Fin m → Bool) × (Fin n → Bool))) × (Fin n → Bool)

/-- Associativity equivalence regrouping `((s, a), (x, y))` into `((s, (a, x)), y) : DOSReg m n`. -/
def dosAssocEquiv (m n : ℕ) :
    ((Bool × (Fin m → Bool)) × ((Fin n → Bool) × (Fin n → Bool))) ≃ DOSReg m n where
  toFun | ((s, a), (x, y)) => ((s, (a, x)), y)
  invFun | ((s, (a, x)), y) => ((s, a), (x, y))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  right_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ ↦ rfl

/-- Initial thermofield-double state-preparation unitary
`1_{s,a} ⊗ (cnotChain n * (diffusionOp n ⊗ₖ 1_y))` reindexed onto `DOSReg m n`. -/
noncomputable def dosInitCircuit (m n : ℕ) : Matrix (DOSReg m n) (DOSReg m n) ℂ :=
  ((1 : Matrix (Bool × (Fin m → Bool)) (Bool × (Fin m → Bool)) ℂ) ⊗ₖ
    (cnotChain n * (diffusionOp n ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)))).reindex
    (dosAssocEquiv m n) (dosAssocEquiv m n)

lemma dosInitCircuit_def (m n : ℕ) :
    dosInitCircuit m n =
      ((1 : Matrix (Bool × (Fin m → Bool)) (Bool × (Fin m → Bool)) ℂ) ⊗ₖ
        (cnotChain n * (diffusionOp n ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)))).reindex
        (dosAssocEquiv m n) (dosAssocEquiv m n) := by rfl

/-- Complete unitary QSVT density-of-states quantum circuit on `DOSReg m n`: prepares
`|0⟩_s |0^m⟩_a |χ⟩_{x,y}` via `dosInitCircuit m n`, then applies
`qsvtHermitianCircuit m n U_B Φ ⊗ₖ 1_y`. -/
noncomputable def dosQuantumCircuit {d : ℕ} (m n : ℕ)
    (U_B : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (Φ : Fin (d + 1) → ℝ) :
    Matrix (DOSReg m n) (DOSReg m n) ℂ :=
  (qsvtHermitianCircuit m n U_B Φ ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *
    dosInitCircuit m n

lemma dosQuantumCircuit_def {d : ℕ} (m n : ℕ)
    (U_B : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (Φ : Fin (d + 1) → ℝ) :
    dosQuantumCircuit m n U_B Φ =
      (qsvtHermitianCircuit m n U_B Φ ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *
        dosInitCircuit m n := by rfl

/-- All-zero computational basis state `|0⟩_s |0^m⟩_a |0^n⟩_x |0^n⟩_y` on `DOSReg m n`. -/
def dosZeroState (m n : ℕ) : DOSReg m n → ℂ :=
  Pi.single ((false, (fun _ : Fin m ↦ false, fun _ : Fin n ↦ false)), fun _ : Fin n ↦ false) 1

lemma dosZeroState_def (m n : ℕ) :
    dosZeroState m n =
      Pi.single
        ((false, (fun _ : Fin m ↦ false, fun _ : Fin n ↦ false)), fun _ : Fin n ↦ false) 1 := by
  rfl

/-- Real polynomial eigenvalue response `x ↦ Re(i^d P_Φ(x))` realized in the `|0⟩_s |0^m⟩_a`
ancilla sector of `qsvtHermitianCircuit m n U_B Φ`. -/
noncomputable def qsvtRealResponse {d : ℕ} (Φ : Fin (d + 1) → ℝ) (x : ℝ) : ℝ :=
  (Complex.I ^ d * (qspPolyPair Φ).1.eval (x : ℂ)).re

lemma qsvtRealResponse_def {d : ℕ} (Φ : Fin (d + 1) → ℝ) (x : ℝ) :
    qsvtRealResponse Φ x = (Complex.I ^ d * (qspPolyPair Φ).1.eval (x : ℂ)).re := by rfl

/-- Every QSVT real polynomial response satisfies `|qsvtRealResponse Φ t| ≤ 1` for all
`t ∈ Set.Icc (-1 : ℝ) 1`. -/
theorem abs_qsvtRealResponse_le_one {d : ℕ} (Φ : Fin (d + 1) → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |qsvtRealResponse Φ t| ≤ 1 := by
  rw [qsvtRealResponse_def]
  calc
    |(Complex.I ^ d * (qspPolyPair Φ).1.eval (t : ℂ)).re|
        ≤ ‖Complex.I ^ d * (qspPolyPair Φ).1.eval (t : ℂ)‖ := Complex.abs_re_le_norm _
    _ = ‖(qspPolyPair Φ).1.eval (t : ℂ)‖ := by
          rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    _ ≤ 1 := norm_qspPolyPair_fst_le_one Φ ht

/-- Ancilla-`(false, 0^m)` post-selection success probability of `dosQuantumCircuit m n U_B Φ`
initialized in `dosZeroState m n`. -/
noncomputable def dosSuccessProb {d : ℕ} (m n : ℕ)
    (U_B : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (Φ : Fin (d + 1) → ℝ) : ℝ :=
  ∑ p : (Fin n → Bool) × (Fin n → Bool),
    ‖(dosQuantumCircuit m n U_B Φ *ᵥ dosZeroState m n)
      ((false, (fun _ : Fin m ↦ false, p.1)), p.2)‖ ^ 2

lemma dosSuccessProb_def {d : ℕ} (m n : ℕ)
    (U_B : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (Φ : Fin (d + 1) → ℝ) :
    dosSuccessProb m n U_B Φ =
      ∑ p : (Fin n → Bool) × (Fin n → Bool),
        ‖(dosQuantumCircuit m n U_B Φ *ᵥ dosZeroState m n)
          ((false, (fun _ : Fin m ↦ false, p.1)), p.2)‖ ^ 2 := by rfl

private lemma kronecker_mem_unitary_dos {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {U : Matrix α α ℂ} {V : Matrix β β ℂ}
    (hU : U ∈ Matrix.unitaryGroup α ℂ) (hV : V ∈ Matrix.unitaryGroup β ℂ) :
    U ⊗ₖ V ∈ Matrix.unitaryGroup (α × β) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU hV ⊢
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU, hV,
    Matrix.one_kronecker_one]

/-- `dosInitCircuit m n` is unitary on `DOSReg m n`. -/
theorem dosInitCircuit_mem_unitaryGroup (m n : ℕ) :
    dosInitCircuit m n ∈ Matrix.unitaryGroup (DOSReg m n) ℂ := by
  rw [dosInitCircuit_def, reindex_mem_unitaryGroup_iff]
  exact kronecker_mem_unitary_dos (OneMemClass.one_mem _)
    (mul_mem (cnotChain_mem_unitaryGroup n)
      (kronecker_mem_unitary_dos (diffusionOp_mem_unitaryGroup n) (OneMemClass.one_mem _)))

/-- Whenever `U_B` is unitary on `(m + n)` qubits, the complete DOS circuit
`dosQuantumCircuit m n U_B Φ` is unitary on `DOSReg m n` (`1 + m + 2n` qubits). -/
theorem dosQuantumCircuit_mem_unitaryGroup {d : ℕ} (m n : ℕ)
    {U_B : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    (hU : U_B ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (Φ : Fin (d + 1) → ℝ) :
    dosQuantumCircuit m n U_B Φ ∈ Matrix.unitaryGroup (DOSReg m n) ℂ := by
  rw [dosQuantumCircuit_def]
  exact mul_mem
    (kronecker_mem_unitary_dos (qsvtHermitianCircuit_mem_unitaryGroup m n hU Φ)
      (OneMemClass.one_mem _))
    (dosInitCircuit_mem_unitaryGroup m n)

private lemma dosInitCircuit_mulVec_zero (m n : ℕ) :
    dosInitCircuit m n *ᵥ dosZeroState m n =
      fun w : DOSReg m n ↦
        if w.1.1 = false ∧ w.1.2.1 = (fun _ : Fin m ↦ false) then
          thermofieldDoubleState n (w.1.2.2, w.2)
        else 0 := by
  ext ⟨⟨s, a, x⟩, y⟩
  rw [dosZeroState_def, Matrix.mulVec_single_one, Matrix.col_apply, dosInitCircuit_def,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  have he1 : (dosAssocEquiv m n).symm ((s, a, x), y) = ((s, a), (x, y)) := rfl
  have he0 : (dosAssocEquiv m n).symm
      ((false, (fun _ : Fin m ↦ false, fun _ : Fin n ↦ false)), fun _ : Fin n ↦ false) =
      ((false, fun _ : Fin m ↦ false), (fun _ : Fin n ↦ false, fun _ : Fin n ↦ false)) := rfl
  rw [he1, he0, Matrix.kronecker_apply, Matrix.one_apply]
  have hprep : (cnotChain n * (diffusionOp n ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)))
      (x, y) (fun _ : Fin n ↦ false, fun _ : Fin n ↦ false) = thermofieldDoubleState n (x, y) := by
    have hcol := congrFun (cnotChain_diffusion_eq_thermofieldDoubleState n) (x, y)
    rwa [Matrix.mulVec_single_one, Matrix.col_apply] at hcol
  rw [hprep]
  by_cases hs : s = false <;> by_cases ha : a = (fun _ : Fin m ↦ false) <;>
    simp [hs, ha, Prod.ext_iff]

/-- Post-selected state identity: for any `(1, m)` exact qubit block-encoding `U_B` of a Hermitian
matrix `H'` and any phase vector `Φ : Fin (d + 1) → ℝ`, post-selecting `(s, a) = (false, 0^m)` on
`dosQuantumCircuit m n U_B Φ *ᵥ dosZeroState m n` yields the exact `2n`-qubit vector
`(cfc (qsvtRealResponse Φ) H' ⊗ₖ 1) *ᵥ thermofieldDoubleState n`. -/
theorem dosQuantumCircuit_postselect_state {d : ℕ} (m n : ℕ)
    {U_B : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    {H' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hBE : IsExactQubitBlockEncoding m n 1 U_B H') (hH : H'.IsHermitian)
    (Φ : Fin (d + 1) → ℝ) (x y : Fin n → Bool) :
    (dosQuantumCircuit m n U_B Φ *ᵥ dosZeroState m n)
        ((false, (fun _ : Fin m ↦ false, x)), y) =
      ((cfc (qsvtRealResponse Φ) H' ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *ᵥ
        thermofieldDoubleState n) (x, y) := by
  have hU : U_B ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ :=
    ((isExactQubitBlockEncoding_iff m n 1 U_B H').mp hBE).2.1
  rw [dosQuantumCircuit_def, ← Matrix.mulVec_mulVec, dosInitCircuit_mulVec_zero, Matrix.mulVec,
    dotProduct, Fintype.sum_prod_type]
  have houter : ∀ u : Bool × ((Fin m → Bool) × (Fin n → Bool)),
      (∑ z : Fin n → Bool,
        (qsvtHermitianCircuit m n U_B Φ ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
          ((false, (fun _ : Fin m ↦ false, x)), y) (u, z) *
          (if u.1 = false ∧ u.2.1 = (fun _ : Fin m ↦ false) then
            thermofieldDoubleState n (u.2.2, z) else 0)) =
        if u.1 = false ∧ u.2.1 = (fun _ : Fin m ↦ false) then
          qsvtHermitianCircuit m n U_B Φ (false, fun _ : Fin m ↦ false, x) u *
            thermofieldDoubleState n (u.2.2, y)
        else 0 := fun u ↦ by
    rw [Finset.sum_eq_single y (fun z _ hz ↦ by simp [hz.symm]) (by simp)]
    simp only [Matrix.kronecker_apply, Matrix.one_apply, ↓reduceIte, mul_one]
    split_ifs <;> ring
  simp_rw [houter]
  rw [Fintype.sum_prod_type,
    Finset.sum_eq_single false (fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hb]) (by simp),
    Fintype.sum_prod_type,
    Finset.sum_eq_single (fun _ : Fin m ↦ false)
      (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha]) (by simp)]
  simp only [and_self, ↓reduceIte]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single y (fun z _ hz ↦ by simp [hz.symm]) (by simp)]
  simp only [Matrix.kronecker_apply, Matrix.one_apply, ↓reduceIte, mul_one]
  rw [qsvtHermitianCircuit_block_eq_cfc U_B hU H' hH (qubit_blockEncoding_entry_eq hBE) Φ x k]
  rfl

/-- Exact post-selection success probability formula: for any `(1, m)` exact qubit block-encoding
`U_B` of a Hermitian matrix `H'` and any phase vector `Φ : Fin (d + 1) → ℝ`,
`dosSuccessProb m n U_B Φ = (2 ^ n : ℝ)⁻¹ * ∑ i, (qsvtRealResponse Φ (hH.eigenvalues i)) ^ 2`. -/
theorem dosSuccessProb_eq_sum_eigenvalues {d : ℕ} (m n : ℕ)
    {U_B : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    {H' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hBE : IsExactQubitBlockEncoding m n 1 U_B H') (hH : H'.IsHermitian)
    (Φ : Fin (d + 1) → ℝ) :
    dosSuccessProb m n U_B Φ =
      (2 ^ n : ℝ)⁻¹ * ∑ i : Fin n → Bool, (qsvtRealResponse Φ (hH.eigenvalues i)) ^ 2 := by
  rw [dosSuccessProb_def]
  have hpt : ∀ p : (Fin n → Bool) × (Fin n → Bool),
      (dosQuantumCircuit m n U_B Φ *ᵥ dosZeroState m n)
        ((false, (fun _ : Fin m ↦ false, p.1)), p.2) =
      ((cfc (qsvtRealResponse Φ) H' ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *ᵥ
        thermofieldDoubleState n) p := fun ⟨x, y⟩ ↦
    dosQuantumCircuit_postselect_state m n hBE hH Φ x y
  simp_rw [hpt]
  rw [thermofield_norm_sq_eq_re_trace, cfc_conjTranspose_mul_self_eq_cfc_sq H',
    ← matrixKernelDOS_def, matrixKernelDOS_eq_sum_eigenvalues _ hH]

private lemma abs_sq_avg_sub_symmGaussianDOS_le {n : ℕ}
    {H' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H'.IsHermitian)
    (heig : ∀ i : Fin n → Bool, hH.eigenvalues i ∈ Set.Icc (-1 : ℝ) 1)
    (g : ℝ → ℝ) (hg_le : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |g t| ≤ 1)
    (σ ω ε_qsp : ℝ) (hσ : 0 < σ)
    (h_approx : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |g t - sqrtSymmGaussianKernel σ ω t| ≤ ε_qsp) :
    |(2 ^ n : ℝ)⁻¹ * (∑ i : Fin n → Bool, (g (hH.eigenvalues i)) ^ 2) -
        symmGaussianDOS σ ω H'| ≤ 2 * ε_qsp := by
  rw [symmGaussianDOS_eq_sum_eigenvalues σ ω hσ hH, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (2 ^ n : ℝ)⁻¹)]
  have hterm : ∀ i : Fin n → Bool,
      |(g (hH.eigenvalues i)) ^ 2 - Real.exp (-((|hH.eigenvalues i| - ω) ^ 2) / (2 * σ ^ 2))| ≤
        2 * ε_qsp := fun i ↦ by
    have hmem := heig i
    have h1 := hg_le (hH.eigenvalues i) hmem
    have h2 : |sqrtSymmGaussianKernel σ ω (hH.eigenvalues i)| ≤ 1 := by
      rw [abs_of_nonneg (sqrtSymmGaussianKernel_nonneg σ ω _)]
      exact sqrtSymmGaussianKernel_le_one σ ω _
    have hsum_le : |g (hH.eigenvalues i) + sqrtSymmGaussianKernel σ ω (hH.eigenvalues i)| ≤ 2 := by
      linarith [abs_add_le (g (hH.eigenvalues i)) (sqrtSymmGaussianKernel σ ω (hH.eigenvalues i))]
    have hdiff := h_approx (hH.eigenvalues i) hmem
    have hexp : Real.exp (-((|hH.eigenvalues i| - ω) ^ 2) / (2 * σ ^ 2)) =
        (sqrtSymmGaussianKernel σ ω (hH.eigenvalues i)) ^ 2 := by
      rw [sqrtSymmGaussianKernel_sq, symmGaussianKernel_def, gaussianKernel_def_of_pos hσ]
    calc
      |(g (hH.eigenvalues i)) ^ 2 - Real.exp (-((|hH.eigenvalues i| - ω) ^ 2) / (2 * σ ^ 2))|
          = |g (hH.eigenvalues i) - sqrtSymmGaussianKernel σ ω (hH.eigenvalues i)| *
            |g (hH.eigenvalues i) + sqrtSymmGaussianKernel σ ω (hH.eigenvalues i)| := by
            rw [hexp, ← abs_mul]; ring_nf
      _ ≤ ε_qsp * 2 := mul_le_mul hdiff hsum_le (abs_nonneg _) ((abs_nonneg _).trans hdiff)
      _ = 2 * ε_qsp := by ring
  have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    simp [Fintype.card_bool]
  calc
    (2 ^ n : ℝ)⁻¹ * |∑ i : Fin n → Bool,
        ((g (hH.eigenvalues i)) ^ 2 - Real.exp (-((|hH.eigenvalues i| - ω) ^ 2) / (2 * σ ^ 2)))|
        ≤ (2 ^ n : ℝ)⁻¹ * ∑ i : Fin n → Bool,
            |(g (hH.eigenvalues i)) ^ 2 -
              Real.exp (-((|hH.eigenvalues i| - ω) ^ 2) / (2 * σ ^ 2))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (2 ^ n : ℝ)⁻¹ * ∑ _i : Fin n → Bool, (2 * ε_qsp) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
    _ = 2 * ε_qsp := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero n two_ne_zero), one_mul]

/-- **Uniform QSVT Density-of-States Approximation Bound**:
for `0 < σ`, if the QSVT real polynomial response `qsvtRealResponse Φ` approximates
`sqrtSymmGaussianKernel σ ω` within `ε_qsp` uniformly on `[-1, 1]`, then for every `(1, m)` exact
qubit block-encoding `U_B` of a Hermitian matrix `H'`, `dosSuccessProb m n U_B Φ` approximates
`symmGaussianDOS σ ω H'` within `2 * ε_qsp`. -/
theorem abs_dosSuccessProb_sub_symmGaussianDOS_le {d : ℕ} (m n : ℕ)
    {U_B : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    {H' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hBE : IsExactQubitBlockEncoding m n 1 U_B H') (hH : H'.IsHermitian)
    (Φ : Fin (d + 1) → ℝ) (σ ω ε_qsp : ℝ) (hσ : 0 < σ)
    (h_approx : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |qsvtRealResponse Φ t - sqrtSymmGaussianKernel σ ω t| ≤ ε_qsp) :
    |dosSuccessProb m n U_B Φ - symmGaussianDOS σ ω H'| ≤ 2 * ε_qsp := by
  rw [dosSuccessProb_eq_sum_eigenvalues m n hBE hH Φ]
  exact abs_sq_avg_sub_symmGaussianDOS_le hH
    (eigenvalue_mem_Icc_of_isExactQubitBlockEncoding hBE hH)
    (qsvtRealResponse Φ) (fun _ ht ↦ abs_qsvtRealResponse_le_one Φ ht) σ ω ε_qsp hσ h_approx

/-- Real-part complex QSP polynomial form of the DOS error bound: for `0 < σ`, if
`Re(i^d P_Φ(t))` approximates `sqrtSymmGaussianKernel σ ω t` within `ε_qsp` on `[-1, 1]` (only
requiring QSP unitarity `|Re(i^d P_Φ(t))| ≤ 1`, not `|P_Φ(±1)| = 1`), then
`|dosSuccessProb m n U_B Φ - symmGaussianDOS σ ω H'| ≤ 2 * ε_qsp`. -/
theorem abs_dosSuccessProb_sub_symmGaussianDOS_le_of_complex_qsp {d : ℕ} (m n : ℕ)
    {U_B : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    {H' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hBE : IsExactQubitBlockEncoding m n 1 U_B H') (hH : H'.IsHermitian)
    (Φ : Fin (d + 1) → ℝ) (σ ω ε_qsp : ℝ) (hσ : 0 < σ)
    (h_approx : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |(Complex.I ^ d * (qspPolyPair Φ).1.eval (t : ℂ)).re -
        sqrtSymmGaussianKernel σ ω t| ≤ ε_qsp) :
    |dosSuccessProb m n U_B Φ - symmGaussianDOS σ ω H'| ≤ 2 * ε_qsp :=
  abs_dosSuccessProb_sub_symmGaussianDOS_le m n hBE hH Φ σ ω ε_qsp hσ fun t ht ↦ by
    simpa only [qsvtRealResponse_def] using h_approx t ht

/-- **QSVT Phase-Angle Realization for Real Polynomial Surrogates** (`examples.tex:437-512`):
for `0 < σ`, given ANY real polynomial `f : Polynomial ℝ` of degree `≤ d`, parity `d mod 2`,
satisfying only the sharp QSP contraction bound `|f(t)| ≤ 1` on `[-1, 1]` (without forcing
`|f(±1)| = 1`) and approximating `sqrtSymmGaussianKernel σ ω` within `ε_qsp` on `[-1, 1]`, there
exists a phase sequence `Φ : Fin (d + 1) → ℝ` whose unitary DOS circuit
`dosQuantumCircuit m n U_B Φ` realizes
`dosSuccessProb m n U_B Φ = 2^{-n} ∑ i, (f.eval (hH.eigenvalues i)) ^ 2` and approximates
`symmGaussianDOS σ ω H'` within `2 * ε_qsp`. -/
theorem exists_dosQuantumCircuit_realPoly_approx {m n d : ℕ}
    {U_B : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    {H' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hBE : IsExactQubitBlockEncoding m n 1 U_B H') (hH : H'.IsHermitian)
    (f : Polynomial ℝ) (hf_deg : f.natDegree ≤ d)
    (hf_par : HasParity (f.map (algebraMap ℝ ℂ)) d)
    (hf_bound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f.eval t| ≤ 1)
    (σ ω ε_qsp : ℝ) (hσ : 0 < σ)
    (hf_approx : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f.eval t - sqrtSymmGaussianKernel σ ω t| ≤ ε_qsp) :
    ∃ Φ : Fin (d + 1) → ℝ,
      dosQuantumCircuit m n U_B Φ ∈ Matrix.unitaryGroup (DOSReg m n) ℂ ∧
      dosSuccessProb m n U_B Φ =
        (2 ^ n : ℝ)⁻¹ * ∑ i : Fin n → Bool, (f.eval (hH.eigenvalues i)) ^ 2 ∧
      |dosSuccessProb m n U_B Φ - symmGaussianDOS σ ω H'| ≤ 2 * ε_qsp := by
  have hU : U_B ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ :=
    ((isExactQubitBlockEncoding_iff m n 1 U_B H').mp hBE).2.1
  have hBE_entry := qubit_blockEncoding_entry_eq hBE
  obtain ⟨Φ, hΦ_cfc⟩ :=
    qsvtHermitian_exists_realPart_cfc U_B hU H' hH hBE_entry f hf_deg hf_par hf_bound
  have hcfc_eq : cfc (qsvtRealResponse Φ) H' = cfc (fun x ↦ f.eval x) H' := by
    have hfun : qsvtRealResponse Φ =
        fun x : ℝ ↦ (Complex.I ^ d * (qspPolyPair Φ).1.eval (x : ℂ)).re := rfl
    refine Matrix.ext fun i j ↦ ?_
    rw [hfun, ← qsvtHermitianCircuit_block_eq_cfc U_B hU H' hH hBE_entry Φ i j, hΦ_cfc i j]
  have hprob : dosSuccessProb m n U_B Φ =
      (2 ^ n : ℝ)⁻¹ * ∑ i : Fin n → Bool, (f.eval (hH.eigenvalues i)) ^ 2 := by
    rw [dosSuccessProb_def]
    have hpt : ∀ p : (Fin n → Bool) × (Fin n → Bool),
        (dosQuantumCircuit m n U_B Φ *ᵥ dosZeroState m n)
          ((false, (fun _ : Fin m ↦ false, p.1)), p.2) =
        ((cfc (fun x ↦ f.eval x) H' ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *ᵥ
          thermofieldDoubleState n) p := fun ⟨x, y⟩ ↦ by
      rw [dosQuantumCircuit_postselect_state m n hBE hH Φ x y, hcfc_eq]
    simp_rw [hpt]
    rw [thermofield_norm_sq_eq_re_trace, cfc_conjTranspose_mul_self_eq_cfc_sq H',
      ← matrixKernelDOS_def, matrixKernelDOS_eq_sum_eigenvalues _ hH]
  refine ⟨Φ, dosQuantumCircuit_mem_unitaryGroup m n hU Φ, hprob, ?_⟩
  rw [hprob]
  exact abs_sq_avg_sub_symmGaussianDOS_le hH
    (eigenvalue_mem_Icc_of_isExactQubitBlockEncoding hBE hH)
    (fun t ↦ f.eval t) hf_bound σ ω ε_qsp hσ hf_approx

/-- **Complex QSP Real-Part Lifting for Arbitrary Bounded Real Polynomials**:
given `f : Polynomial ℝ` of degree `≤ d`, parity `d mod 2`, and `|f(t)| ≤ 1` on `[-1, 1]`,
explicitly constructs both the complementary complex QSP pair `(p, q)` with
`Re(i^d p(t)) = f(t)` and the unitary phase angles `Φ : Fin (d + 1) → ℝ`. -/
theorem exists_dosQuantumCircuit_complex_qsp_approx {m n d : ℕ}
    {U_B : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    {H' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hBE : IsExactQubitBlockEncoding m n 1 U_B H') (hH : H'.IsHermitian)
    (f : Polynomial ℝ) (hf_deg : f.natDegree ≤ d)
    (hf_par : HasParity (f.map (algebraMap ℝ ℂ)) d)
    (hf_bound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f.eval t| ≤ 1)
    (σ ω ε_qsp : ℝ) (hσ : 0 < σ)
    (hf_approx : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f.eval t - sqrtSymmGaussianKernel σ ω t| ≤ ε_qsp) :
    ∃ (Φ : Fin (d + 1) → ℝ) (p q : Polynomial ℂ),
      p.natDegree ≤ d ∧
      (d = 0 → q = 0) ∧
      (0 < d → q.natDegree ≤ d - 1 ∧ HasParity q (d - 1)) ∧
      HasParity p d ∧
      (∀ t : ℝ, |t| ≤ 1 → (Complex.I ^ d * p.eval (t : ℂ)).re = f.eval t) ∧
      (∀ t : ℝ, |t| ≤ 1 →
        ‖p.eval (t : ℂ)‖ ^ 2 + (1 - t ^ 2) * ‖q.eval (t : ℂ)‖ ^ 2 = 1) ∧
      dosQuantumCircuit m n U_B Φ ∈ Matrix.unitaryGroup (DOSReg m n) ℂ ∧
      dosSuccessProb m n U_B Φ =
        (2 ^ n : ℝ)⁻¹ * ∑ i : Fin n → Bool, (f.eval (hH.eigenvalues i)) ^ 2 ∧
      |dosSuccessProb m n U_B Φ - symmGaussianDOS σ ω H'| ≤ 2 * ε_qsp := by
  have hU : U_B ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ :=
    ((isExactQubitBlockEncoding_iff m n 1 U_B H').mp hBE).2.1
  have hBE_entry := qubit_blockEncoding_entry_eq hBE
  obtain ⟨p, q, hpdeg, hq0, hqdeg, hppar, hre, hnorm⟩ :=
    exists_qspPolyPair_realPart_eq_of_abs_le_one d f hf_deg hf_par hf_bound
  obtain ⟨Φ, hΦ_cfc⟩ :=
    qsvtHermitian_exists_poly_cfc U_B hU H' hH hBE_entry p q hpdeg hq0 hqdeg hppar hnorm
  have hcfc_eq : cfc (qsvtRealResponse Φ) H' = cfc (fun x ↦ f.eval x) H' := by
    have hfun : qsvtRealResponse Φ =
        fun x : ℝ ↦ (Complex.I ^ d * (qspPolyPair Φ).1.eval (x : ℂ)).re := rfl
    refine Matrix.ext fun i j ↦ ?_
    rw [hfun, ← qsvtHermitianCircuit_block_eq_cfc U_B hU H' hH hBE_entry Φ i j, hΦ_cfc i j]
    have hcongr : cfc (fun x : ℝ ↦ (Complex.I ^ d * p.eval (x : ℂ)).re) H' =
        cfc (fun x : ℝ ↦ f.eval x) H' := by
      refine cfc_congr fun x hx ↦ ?_
      obtain ⟨k, _, rfl⟩ := by simpa [hH.spectrum_real_eq_range_eigenvalues] using hx
      have hmem := eigenvalue_mem_Icc_of_isExactQubitBlockEncoding hBE hH k
      exact hre (hH.eigenvalues k) (abs_le.mpr hmem)
    exact congrFun (congrFun hcongr i) j
  have hprob : dosSuccessProb m n U_B Φ =
      (2 ^ n : ℝ)⁻¹ * ∑ i : Fin n → Bool, (f.eval (hH.eigenvalues i)) ^ 2 := by
    rw [dosSuccessProb_def]
    have hpt : ∀ r : (Fin n → Bool) × (Fin n → Bool),
        (dosQuantumCircuit m n U_B Φ *ᵥ dosZeroState m n)
          ((false, (fun _ : Fin m ↦ false, r.1)), r.2) =
        ((cfc (fun x ↦ f.eval x) H' ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *ᵥ
          thermofieldDoubleState n) r := fun ⟨x, y⟩ ↦ by
      rw [dosQuantumCircuit_postselect_state m n hBE hH Φ x y, hcfc_eq]
    simp_rw [hpt]
    rw [thermofield_norm_sq_eq_re_trace, cfc_conjTranspose_mul_self_eq_cfc_sq H',
      ← matrixKernelDOS_def, matrixKernelDOS_eq_sum_eigenvalues _ hH]
  refine ⟨Φ, p, q, hpdeg, hq0, hqdeg, hppar, hre, hnorm,
    dosQuantumCircuit_mem_unitaryGroup m n hU Φ, hprob, ?_⟩
  rw [hprob]
  exact abs_sq_avg_sub_symmGaussianDOS_le hH
    (eigenvalue_mem_Icc_of_isExactQubitBlockEncoding hBE hH)
    (fun t ↦ f.eval t) hf_bound σ ω ε_qsp hσ hf_approx

private lemma sqrtSymmGaussianKernel_continuous {σ : ℝ} (hσ : 0 < σ) (ω : ℝ) :
    Continuous (sqrtSymmGaussianKernel σ ω) := by
  have hfun : sqrtSymmGaussianKernel σ ω =
      fun x : ℝ ↦ Real.exp (-((|x| - ω) ^ 2) / (4 * σ ^ 2)) := by
    ext x; simp [sqrtSymmGaussianKernel_def, sqrtGaussianKernel_def_of_pos hσ]
  rw [hfun]
  exact Real.continuous_exp.comp
    (((continuous_abs.sub continuous_const).pow 2).neg.div_const _)

/-- **Unconditional Weierstrass + QSP Density-of-States Approximation Theorem**:
for ANY `(1, m)` exact qubit block-encoding `U_B` of a Hermitian matrix `H'`, and EVERY `σ > 0`,
`ω : ℝ`, `ε > 0`, there exists an even-degree QSVT phase sequence `Φ : Fin (2 * d + 1) → ℝ`
such that the unitary DOS circuit `dosQuantumCircuit m n U_B Φ` estimates `symmGaussianDOS σ ω H'`
within `ε` unconditionally (no external polynomial hypothesis required). -/
theorem exists_dosQuantumCircuit_symmGaussianDOS_approx (m n : ℕ)
    {U_B : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    {H' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hBE : IsExactQubitBlockEncoding m n 1 U_B H') (hH : H'.IsHermitian)
    (σ ω ε : ℝ) (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ (d : ℕ) (Φ : Fin (2 * d + 1) → ℝ),
      dosQuantumCircuit m n U_B Φ ∈ Matrix.unitaryGroup (DOSReg m n) ℂ ∧
      |dosSuccessProb m n U_B Φ - symmGaussianDOS σ ω H'| ≤ ε := by
  obtain ⟨d, f, hf_deg, hf_par, hf_bound, hf_approx⟩ :=
    exists_even_realPoly_approx_of_abs_le_one (sqrtSymmGaussianKernel σ ω)
      (sqrtSymmGaussianKernel_continuous hσ ω).continuousOn (sqrtSymmGaussianKernel_even σ ω)
      (fun t _ ↦ sqrtSymmGaussianKernel_nonneg σ ω t)
      (fun t _ ↦ sqrtSymmGaussianKernel_le_one σ ω t) (half_pos hε)
  obtain ⟨Φ, hunit, _, herr⟩ := exists_dosQuantumCircuit_realPoly_approx hBE hH f hf_deg hf_par
    hf_bound σ ω (ε / 2) hσ hf_approx
  exact ⟨d, Φ, hunit, herr.trans (by linarith)⟩

/-! ### 5. Single-flag ancilla compression and concrete 6-qubit pairing instantiation -/

/-- Extended `(2 + m + 2n)`-qubit workspace `Bool × DOSReg m n` adding a top single-qubit
measurement flag wire `f : Bool`. -/
abbrev DOSFlagReg (m n : ℕ) : Type :=
  Bool × DOSReg m n

/-- Decidable equality on the composite DOS register `DOSReg m n`. -/
local instance instDecidableEqDOSReg (m n : ℕ) : DecidableEq (DOSReg m n) :=
  @instDecidableEqProd (Bool × ((Fin m → Bool) × (Fin n → Bool))) (Fin n → Bool)
    inferInstance inferInstance

/-- Decidable equality on the flag-extended DOS register `DOSFlagReg m n`. -/
local instance instDecidableEqDOSFlagReg (m n : ℕ) : DecidableEq (DOSFlagReg m n) :=
  @instDecidableEqProd Bool (DOSReg m n) inferInstance (instDecidableEqDOSReg m n)

/-- Multi-qubit open-control CNOT gate on `DOSFlagReg m n` flipping the top flag qubit `f : Bool`
precisely when the QSVT and block-encoding ancillas `(s, a)` are in `(false, 0^m)`. -/
def dosAncillaCompressCNOT (m n : ℕ) :
    Matrix (DOSFlagReg m n) (DOSFlagReg m n) ℂ :=
  (controlledNot fun w : DOSReg m n ↦
      w.1.1 = false ∧ w.1.2.1 = (fun _ : Fin m ↦ false)).reindex
    (Equiv.prodComm _ _) (Equiv.prodComm _ _)

lemma dosAncillaCompressCNOT_def (m n : ℕ) :
    dosAncillaCompressCNOT m n =
      (controlledNot fun w : DOSReg m n ↦
          w.1.1 = false ∧ w.1.2.1 = (fun _ : Fin m ↦ false)).reindex
        (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by rfl

/-- Complete flag-compressed DOS circuit applying `1_f ⊗ dosQuantumCircuit m n U_B Φ` followed by
`dosAncillaCompressCNOT m n` so a single-qubit measurement on `f` suffices. -/
noncomputable def dosFlagCircuit {d : ℕ} (m n : ℕ)
    (U_B : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (Φ : Fin (d + 1) → ℝ) :
    Matrix (DOSFlagReg m n) (DOSFlagReg m n) ℂ :=
  dosAncillaCompressCNOT m n * ((1 : Matrix Bool Bool ℂ) ⊗ₖ dosQuantumCircuit m n U_B Φ)

lemma dosFlagCircuit_def {d : ℕ} (m n : ℕ)
    (U_B : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (Φ : Fin (d + 1) → ℝ) :
    dosFlagCircuit m n U_B Φ =
      dosAncillaCompressCNOT m n *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ dosQuantumCircuit m n U_B Φ) := by rfl

/-- All-zero initial state `|0⟩_f |0⟩_s |0^m⟩_a |0^n⟩_x |0^n⟩_y` on `DOSFlagReg m n`. -/
def dosFlagZeroState (m n : ℕ) : DOSFlagReg m n → ℂ :=
  Pi.single (M := fun _ : DOSFlagReg m n ↦ ℂ)
    (false, ((false, (fun _ : Fin m ↦ false, fun _ : Fin n ↦ false)),
      fun _ : Fin n ↦ false)) 1

lemma dosFlagZeroState_def (m n : ℕ) :
    dosFlagZeroState m n =
      Pi.single (M := fun _ : DOSFlagReg m n ↦ ℂ)
        (false, ((false, (fun _ : Fin m ↦ false, fun _ : Fin n ↦ false)),
          fun _ : Fin n ↦ false)) 1 := by rfl

/-- Marginal probability of measuring `f = true` (`|1⟩`) on the single top flag qubit after
applying `dosFlagCircuit m n U_B Φ` to `dosFlagZeroState m n`. -/
noncomputable def dosFlagProbOne {d : ℕ} (m n : ℕ)
    (U_B : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (Φ : Fin (d + 1) → ℝ) : ℝ :=
  ∑ w : DOSReg m n, ‖(dosFlagCircuit m n U_B Φ *ᵥ dosFlagZeroState m n) (true, w)‖ ^ 2

lemma dosFlagProbOne_def {d : ℕ} (m n : ℕ)
    (U_B : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (Φ : Fin (d + 1) → ℝ) :
    dosFlagProbOne m n U_B Φ =
      ∑ w : DOSReg m n, ‖(dosFlagCircuit m n U_B Φ *ᵥ dosFlagZeroState m n) (true, w)‖ ^ 2 := by
  rfl

/-- `dosAncillaCompressCNOT m n` is unitary on `DOSFlagReg m n`. -/
theorem dosAncillaCompressCNOT_mem_unitaryGroup (m n : ℕ) :
    dosAncillaCompressCNOT m n ∈ Matrix.unitaryGroup (DOSFlagReg m n) ℂ := by
  rw [dosAncillaCompressCNOT_def, reindex_mem_unitaryGroup_iff]
  exact controlledNot_mem_unitaryGroup _

/-- Whenever `U_B` is unitary, `dosFlagCircuit m n U_B Φ` is unitary on `DOSFlagReg m n`. -/
theorem dosFlagCircuit_mem_unitaryGroup {d : ℕ} (m n : ℕ)
    {U_B : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    (hU : U_B ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (Φ : Fin (d + 1) → ℝ) :
    dosFlagCircuit m n U_B Φ ∈ Matrix.unitaryGroup (DOSFlagReg m n) ℂ :=
  mul_mem (dosAncillaCompressCNOT_mem_unitaryGroup m n)
    (kronecker_mem_unitary_dos (OneMemClass.one_mem _)
      (dosQuantumCircuit_mem_unitaryGroup m n hU Φ))

/-- Single-qubit ancilla measurement reduction: the marginal probability `dosFlagProbOne m n U_B Φ`
of measuring `1` on the single top flag qubit equals the multi-qubit `(false, 0^m)` post-selection
probability `dosSuccessProb m n U_B Φ` identically. -/
theorem dosFlagProbOne_eq_dosSuccessProb {d : ℕ} (m n : ℕ)
    (U_B : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (Φ : Fin (d + 1) → ℝ) :
    dosFlagProbOne m n U_B Φ = dosSuccessProb m n U_B Φ := by
  have hamp : ∀ w : DOSReg m n,
      (dosFlagCircuit m n U_B Φ *ᵥ dosFlagZeroState m n) (true, w) =
        if w.1.1 = false ∧ w.1.2.1 = (fun _ : Fin m ↦ false) then
          (dosQuantumCircuit m n U_B Φ *ᵥ dosZeroState m n) w
        else 0 := fun w ↦ by
    have hstep1 : ((1 : Matrix Bool Bool ℂ) ⊗ₖ dosQuantumCircuit m n U_B Φ) *ᵥ
        dosFlagZeroState m n =
        fun p ↦ if p.1 = false then (dosQuantumCircuit m n U_B Φ *ᵥ dosZeroState m n) p.2
          else 0 := by
      ext ⟨b, u⟩
      dsimp only
      rw [dosFlagZeroState_def, dosZeroState_def, Matrix.mulVec_single_one,
        Matrix.mulVec_single_one, Matrix.col_apply, Matrix.col_apply, Matrix.kronecker_apply,
        Matrix.one_apply]
      by_cases hb : b = false <;> simp [hb]
    rw [dosFlagCircuit_def, ← Matrix.mulVec_mulVec, hstep1, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type,
      Finset.sum_eq_single false (fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hb])
        (by simp)]
    rw [Finset.sum_eq_single w (fun u _ hu ↦ by
      rw [dosAncillaCompressCNOT_def, Matrix.reindex_apply, Matrix.submatrix_apply]
      simp [controlledNot_def, hu.symm]) (by simp)]
    rw [dosAncillaCompressCNOT_def, Matrix.reindex_apply, Matrix.submatrix_apply]
    simp only [Equiv.prodComm_symm, Equiv.prodComm_apply, controlledNot_def, ↓reduceIte]
    by_cases hw : w.1.1 = false ∧ w.1.2.1 = (fun _ : Fin m ↦ false) <;> simp [hw]
  rw [dosFlagProbOne_def, dosSuccessProb_def]
  simp_rw [hamp]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single false
      (fun s _ hs ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [hs]) (by simp),
    Finset.sum_eq_single (fun _ : Fin m ↦ false)
      (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha])
      (by simp)]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  simp

/-- Concrete 18-qubit (`1 + 5 + 6 + 6`) QSVT density-of-states quantum circuit instantiated with
the five-ancilla pairing block-encoding circuit `threeNucleonCircuit5`. -/
noncomputable def threeNucleonDOSCircuit {d : ℕ} (Φ : Fin (d + 1) → ℝ) :
    Matrix (DOSReg 5 6) (DOSReg 5 6) ℂ :=
  dosQuantumCircuit 5 6 threeNucleonCircuit5 Φ

/-- `threeNucleonDOSCircuit Φ` is unitary on `DOSReg 5 6` (`18` qubits) for every phase sequence
`Φ : Fin (d + 1) → ℝ`. -/
theorem threeNucleonDOSCircuit_mem_unitaryGroup {d : ℕ} (Φ : Fin (d + 1) → ℝ) :
    threeNucleonDOSCircuit Φ ∈ Matrix.unitaryGroup (DOSReg 5 6) ℂ :=
  dosQuantumCircuit_mem_unitaryGroup 5 6
    ((isExactQubitBlockEncoding_iff 5 6 1 threeNucleonCircuit5
      scaledThreeNucleonHamiltonian).mp threeNucleonCircuit5_isExactQubitBlockEncoding_scaled).2.1 Φ

/-- Exact post-selected output probability of `threeNucleonDOSCircuit Φ` over the 64-dimensional
six-spin-orbital Fock space (`2^6 = 64`). -/
theorem threeNucleonDOSSuccessProb_eq_sum_eigenvalues {d : ℕ} (Φ : Fin (d + 1) → ℝ) :
    dosSuccessProb 5 6 threeNucleonCircuit5 Φ =
      (64 : ℝ)⁻¹ * ∑ i : Fin 6 → Bool,
        (qsvtRealResponse Φ (scaledThreeNucleonHamiltonian_isHermitian.eigenvalues i)) ^ 2 := by
  have h := dosSuccessProb_eq_sum_eigenvalues 5 6
    threeNucleonCircuit5_isExactQubitBlockEncoding_scaled
    scaledThreeNucleonHamiltonian_isHermitian Φ
  norm_num at h ⊢
  exact h

/-- **End-to-End 6-Qubit Pairing Hamiltonian Density-of-States Theorem**:
because `scaledThreeNucleonHamiltonian` is positive-semidefinite, `threeNucleonDOSCircuit Φ` incurs
zero symmetrization error between `symmGaussianDOS` and `gaussianDOS`, so for `0 < σ`, any QSVT
phase sequence `Φ : Fin (d + 1) → ℝ` (for instance `d = 50`) approximating
`sqrtSymmGaussianKernel σ ω` within `ε_qsp` on `[-1, 1]` estimates BOTH
`symmGaussianDOS σ ω scaledThreeNucleonHamiltonian` and the unsymmetrized
`gaussianDOS σ ω scaledThreeNucleonHamiltonian` within `2 * ε_qsp`. -/
theorem threeNucleonDOS_approx_gaussianDOS {d : ℕ} (Φ : Fin (d + 1) → ℝ)
    (σ ω ε_qsp : ℝ) (hσ : 0 < σ)
    (h_approx : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |qsvtRealResponse Φ t - sqrtSymmGaussianKernel σ ω t| ≤ ε_qsp) :
    |dosSuccessProb 5 6 threeNucleonCircuit5 Φ -
        symmGaussianDOS σ ω scaledThreeNucleonHamiltonian| ≤ 2 * ε_qsp ∧
      |dosSuccessProb 5 6 threeNucleonCircuit5 Φ -
        gaussianDOS σ ω scaledThreeNucleonHamiltonian| ≤ 2 * ε_qsp := by
  have hsymm := abs_dosSuccessProb_sub_symmGaussianDOS_le 5 6
    threeNucleonCircuit5_isExactQubitBlockEncoding_scaled
    scaledThreeNucleonHamiltonian_isHermitian Φ σ ω ε_qsp hσ h_approx
  refine ⟨hsymm, ?_⟩
  rwa [← symmGaussianDOS_scaledThreeNucleon_eq_gaussianDOS σ ω hσ]

/-- Single-qubit flag measurement form of the 6-qubit pairing DOS theorem on `DOSFlagReg 5 6`
(`19` qubits): for `0 < σ`, measuring `1` on the single compressed flag qubit estimates
`gaussianDOS σ ω scaledThreeNucleonHamiltonian` within `2 * ε_qsp`. -/
theorem threeNucleonDOSFlag_approx_gaussianDOS {d : ℕ} (Φ : Fin (d + 1) → ℝ)
    (σ ω ε_qsp : ℝ) (hσ : 0 < σ)
    (h_approx : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |qsvtRealResponse Φ t - sqrtSymmGaussianKernel σ ω t| ≤ ε_qsp) :
    |dosFlagProbOne 5 6 threeNucleonCircuit5 Φ -
        gaussianDOS σ ω scaledThreeNucleonHamiltonian| ≤ 2 * ε_qsp := by
  rw [dosFlagProbOne_eq_dosSuccessProb]
  exact (threeNucleonDOS_approx_gaussianDOS Φ σ ω ε_qsp hσ h_approx).2

/-- Concrete non-vacuity realization on `threeNucleonCircuit5`: there exists an explicit degree-2
QSVT phase vector `Φ : Fin 3 → ℝ` whose 18-qubit DOS circuit `threeNucleonDOSCircuit Φ` is unitary
and realizes the Chebyshev-squared spectral sum
`(64 : ℝ)⁻¹ * ∑ i, (2 * λ_i ^ 2 - 1) ^ 2` across all 64 eigenvalues of
`scaledThreeNucleonHamiltonian`. -/
theorem threeNucleonDOS_exists_chebyshev_two :
    ∃ Φ : Fin 3 → ℝ,
      threeNucleonDOSCircuit Φ ∈ Matrix.unitaryGroup (DOSReg 5 6) ℂ ∧
      dosSuccessProb 5 6 threeNucleonCircuit5 Φ =
        (64 : ℝ)⁻¹ * ∑ i : Fin 6 → Bool,
          (2 * (scaledThreeNucleonHamiltonian_isHermitian.eigenvalues i) ^ 2 - 1) ^ 2 := by
  have hU : threeNucleonCircuit5 ∈
      Matrix.unitaryGroup ((Fin 5 → Bool) × (Fin 6 → Bool)) ℂ :=
    ((isExactQubitBlockEncoding_iff 5 6 1 threeNucleonCircuit5
      scaledThreeNucleonHamiltonian).mp threeNucleonCircuit5_isExactQubitBlockEncoding_scaled).2.1
  have hBE_entry := qubit_blockEncoding_entry_eq
    threeNucleonCircuit5_isExactQubitBlockEncoding_scaled
  obtain ⟨Φ, hΦ⟩ := qsvtHermitian_exists_chebyshev_two_cfc threeNucleonCircuit5 hU
    scaledThreeNucleonHamiltonian scaledThreeNucleonHamiltonian_isHermitian hBE_entry
  refine ⟨Φ, threeNucleonDOSCircuit_mem_unitaryGroup Φ, ?_⟩
  have hcfc_eq : cfc (qsvtRealResponse Φ) scaledThreeNucleonHamiltonian =
      cfc (fun x : ℝ ↦ 2 * x ^ 2 - 1) scaledThreeNucleonHamiltonian := by
    have hfun : qsvtRealResponse Φ =
        fun x : ℝ ↦ (Complex.I ^ 2 * (qspPolyPair Φ).1.eval (x : ℂ)).re := rfl
    refine Matrix.ext fun i j ↦ ?_
    rw [hfun, ← qsvtHermitianCircuit_block_eq_cfc threeNucleonCircuit5 hU
      scaledThreeNucleonHamiltonian scaledThreeNucleonHamiltonian_isHermitian hBE_entry Φ i j,
      hΦ i j]
  rw [dosSuccessProb_def]
  have hpt : ∀ p : (Fin 6 → Bool) × (Fin 6 → Bool),
      (dosQuantumCircuit 5 6 threeNucleonCircuit5 Φ *ᵥ dosZeroState 5 6)
        ((false, (fun _ : Fin 5 ↦ false, p.1)), p.2) =
      ((cfc (fun x : ℝ ↦ 2 * x ^ 2 - 1) scaledThreeNucleonHamiltonian ⊗ₖ
        (1 : Matrix (Fin 6 → Bool) (Fin 6 → Bool) ℂ)) *ᵥ
        thermofieldDoubleState 6) p := fun ⟨x, y⟩ ↦ by
    rw [dosQuantumCircuit_postselect_state 5 6
      threeNucleonCircuit5_isExactQubitBlockEncoding_scaled
      scaledThreeNucleonHamiltonian_isHermitian Φ x y, hcfc_eq]
  simp_rw [hpt]
  rw [thermofield_norm_sq_eq_re_trace,
    cfc_conjTranspose_mul_self_eq_cfc_sq scaledThreeNucleonHamiltonian,
    ← matrixKernelDOS_def,
    matrixKernelDOS_eq_sum_eigenvalues _ scaledThreeNucleonHamiltonian_isHermitian]
  norm_num

/-- **Unconditional 6-Qubit Pairing DOS Approximation Theorem**:
for EVERY `σ > 0`, `ω : ℝ`, and `ε > 0` (including the paper's `σ = 0.01`, `ω ∈ [-0.05, 0.2]`),
there exists an even-degree QSVT phase sequence `Φ : Fin (2 * d + 1) → ℝ` whose 18-qubit
unitary circuit `threeNucleonDOSCircuit Φ` estimates `gaussianDOS σ ω scaledThreeNucleonHamiltonian`
within `ε`. -/
theorem exists_threeNucleonDOSCircuit_approx (σ ω ε : ℝ) (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ (d : ℕ) (Φ : Fin (2 * d + 1) → ℝ),
      threeNucleonDOSCircuit Φ ∈ Matrix.unitaryGroup (DOSReg 5 6) ℂ ∧
      |dosSuccessProb 5 6 threeNucleonCircuit5 Φ -
          gaussianDOS σ ω scaledThreeNucleonHamiltonian| ≤ ε := by
  obtain ⟨d, Φ, hunit, herr⟩ := exists_dosQuantumCircuit_symmGaussianDOS_approx 5 6
    threeNucleonCircuit5_isExactQubitBlockEncoding_scaled
    scaledThreeNucleonHamiltonian_isHermitian σ ω ε hσ hε
  refine ⟨d, Φ, hunit, ?_⟩
  rwa [← symmGaussianDOS_scaledThreeNucleon_eq_gaussianDOS σ ω hσ]

/-- Concrete 19-qubit (`1 + 6 + 6 + 6`) QSVT density-of-states quantum circuit instantiated with
the full 4-slice gate-level Figure 14 6-ancilla block-encoding circuit `threeNucleonCircuit6`. -/
noncomputable def threeNucleonDOSCircuit6 {d : ℕ} (Φ : Fin (d + 1) → ℝ) :
    Matrix (DOSReg 6 6) (DOSReg 6 6) ℂ :=
  dosQuantumCircuit 6 6 threeNucleonCircuit6 Φ

/-- `threeNucleonDOSCircuit6 Φ` is unitary on `DOSReg 6 6` (`19` qubits) for every phase sequence
`Φ : Fin (d + 1) → ℝ`. -/
theorem threeNucleonDOSCircuit6_mem_unitaryGroup {d : ℕ} (Φ : Fin (d + 1) → ℝ) :
    threeNucleonDOSCircuit6 Φ ∈ Matrix.unitaryGroup (DOSReg 6 6) ℂ :=
  dosQuantumCircuit_mem_unitaryGroup 6 6
    ((isExactQubitBlockEncoding_iff 6 6 1 threeNucleonCircuit6
      scaledThreeNucleonHamiltonian).mp threeNucleonCircuit6_isExactQubitBlockEncoding_scaled).2.1 Φ

/-- Exact post-selected output probability of `threeNucleonDOSCircuit6 Φ` matches the 5-ancilla
circuit `dosSuccessProb 5 6 threeNucleonCircuit5 Φ` identically. -/
theorem threeNucleonDOSSuccessProb6_eq_five {d : ℕ} (Φ : Fin (d + 1) → ℝ) :
    dosSuccessProb 6 6 threeNucleonCircuit6 Φ =
      dosSuccessProb 5 6 threeNucleonCircuit5 Φ := by
  rw [dosSuccessProb_eq_sum_eigenvalues 6 6 threeNucleonCircuit6_isExactQubitBlockEncoding_scaled
      scaledThreeNucleonHamiltonian_isHermitian Φ,
    dosSuccessProb_eq_sum_eigenvalues 5 6 threeNucleonCircuit5_isExactQubitBlockEncoding_scaled
      scaledThreeNucleonHamiltonian_isHermitian Φ]

/-- **End-to-End Figure 14 6-Ancilla Pairing Hamiltonian Density-of-States Theorem**:
for `0 < σ`, any QSVT phase sequence `Φ` approximating `sqrtSymmGaussianKernel σ ω` within `ε_qsp`
on `[-1, 1]` yields a unitary 19-qubit `threeNucleonDOSCircuit6 Φ` estimating both `symmGaussianDOS`
and `gaussianDOS` within `2 * ε_qsp`. -/
theorem threeNucleonDOS6_approx_gaussianDOS {d : ℕ} (Φ : Fin (d + 1) → ℝ)
    (σ ω ε_qsp : ℝ) (hσ : 0 < σ)
    (h_approx : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |qsvtRealResponse Φ t - sqrtSymmGaussianKernel σ ω t| ≤ ε_qsp) :
    |dosSuccessProb 6 6 threeNucleonCircuit6 Φ -
        symmGaussianDOS σ ω scaledThreeNucleonHamiltonian| ≤ 2 * ε_qsp ∧
      |dosSuccessProb 6 6 threeNucleonCircuit6 Φ -
        gaussianDOS σ ω scaledThreeNucleonHamiltonian| ≤ 2 * ε_qsp := by
  rw [threeNucleonDOSSuccessProb6_eq_five]
  exact threeNucleonDOS_approx_gaussianDOS Φ σ ω ε_qsp hσ h_approx

/-- Single-qubit flag measurement form of the Figure 14 6-ancilla pairing DOS theorem on
`DOSFlagReg 6 6` (`20` qubits). -/
theorem threeNucleonDOSFlag6_approx_gaussianDOS {d : ℕ} (Φ : Fin (d + 1) → ℝ)
    (σ ω ε_qsp : ℝ) (hσ : 0 < σ)
    (h_approx : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |qsvtRealResponse Φ t - sqrtSymmGaussianKernel σ ω t| ≤ ε_qsp) :
    |dosFlagProbOne 6 6 threeNucleonCircuit6 Φ -
        gaussianDOS σ ω scaledThreeNucleonHamiltonian| ≤ 2 * ε_qsp := by
  rw [dosFlagProbOne_eq_dosSuccessProb]
  exact (threeNucleonDOS6_approx_gaussianDOS Φ σ ω ε_qsp hσ h_approx).2

/-- **Unconditional Figure 14 6-Ancilla Pairing DOS Approximation Theorem**:
for every `σ > 0`, `ω : ℝ`, and `ε > 0`, there exists an even-degree QSVT phase sequence
`Φ : Fin (2 * d + 1) → ℝ` whose 19-qubit unitary circuit `threeNucleonDOSCircuit6 Φ` estimates
`gaussianDOS σ ω scaledThreeNucleonHamiltonian` within `ε`. -/
theorem exists_threeNucleonDOSCircuit6_approx (σ ω ε : ℝ) (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ (d : ℕ) (Φ : Fin (2 * d + 1) → ℝ),
      threeNucleonDOSCircuit6 Φ ∈ Matrix.unitaryGroup (DOSReg 6 6) ℂ ∧
      |dosSuccessProb 6 6 threeNucleonCircuit6 Φ -
          gaussianDOS σ ω scaledThreeNucleonHamiltonian| ≤ ε := by
  obtain ⟨d, Φ, _, herr⟩ := exists_threeNucleonDOSCircuit_approx σ ω ε hσ hε
  refine ⟨d, Φ, threeNucleonDOSCircuit6_mem_unitaryGroup Φ, ?_⟩
  rwa [threeNucleonDOSSuccessProb6_eq_five]

end Papers.arxiv_2402_11205
