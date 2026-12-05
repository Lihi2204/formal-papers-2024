module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke S. Baker, Syed A. Shah, Anatoly
   Zlotnik, Andrei Piryatinski, "Robust Quantum Gate Preparation in Open Environments",
   arXiv:2410.01161v2, https://arxiv.org/abs/2410.01161v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Ring

/-!
# Two-Qubit Lindblad Dynamics and Real-Imaginary Vectorization

Formalizes the two-qubit open quantum system model of Baker, Shah, Zlotnik, and Piryatinski:
1. Two-qubit Pauli operators $\sigma_1^m = \sigma^m \otimes I_2$ and
   $\sigma_2^m = I_2 \otimes \sigma^m$ ($m \in \{x, y, z\}$), the interacting two-qubit Ising
   Hamiltonian $H$, the collective Lindblad jump operators $\Gamma_z, \Gamma_{\pm}$, and the
   Markovian GKLS generator $\mathcal{L}_{H,\Gamma}$ with trace- and Hermiticity-preservation.
2. Column-major matrix vectorization `Matrix.vec`, Roth's Kronecker identity
   `Matrix.kronecker_mulVec_vec` ($\mathrm{vec}(A\rho B) = (B^\top \otimes A)\mathrm{vec}(\rho)$),
   and real-imaginary decomposition $\vec{\mathcal{X}} = [\mathrm{Re}(\mathrm{vec}(\rho)),
   \mathrm{Im}(\mathrm{vec}(\rho))]^\top \in \mathbb{R}^{32}$.
3. Exact equivalence between the two-qubit GKLS generator with scaled parameters
   $(\alpha J, \alpha\gamma, \beta u_n^m)$ and the real bilinear state-space generator
   $\alpha \mathcal{A} + \beta \sum_{n,m} u_n^m \mathcal{B}_n^m$, together with concrete two-qubit
   counterexamples documenting the Hamiltonian block sign and Lindblad transpose discrepancies in
   the source vectorization formulas.

## Main declarations

- `Papers.«arxiv-2410.01161».TwoQubitIdx`, `pauliX1`, `pauliY1`, `pauliZ1`, `pauliX2`, `pauliY2`,
  `pauliZ2`: two-qubit Pauli matrices on `Fin 2 × Fin 2`.
- `Papers.«arxiv-2410.01161».twoQubitHamiltonian`, `twoQubitHamiltonian_isHermitian`: two-qubit
  Ising control Hamiltonian and Hermiticity.
- `Papers.«arxiv-2410.01161».LindbladChannel`, `twoQubitJumpOp`, `twoQubitLindbladGen`,
  `trace_twoQubitLindbladGen`, `twoQubitLindbladGen_conjTranspose`,
  `twoQubitLindbladGen_zero_decoherence`: two-qubit GKLS generator and conservation properties.
- `Papers.«arxiv-2410.01161».realImagVec`, `ofRealImagVec`: real/imaginary decomposition of
  column-major vectorized matrices (`Matrix.vec`).
- `Papers.«arxiv-2410.01161».trueDriftMat`, `trueCtrlXMat1`, `trueCtrlXMat2`, `trueCtrlYMat1`,
  `trueCtrlYMat2`, `realImagVec_twoQubitLindbladGen`: exact real state-space generator matrices and
  GKLS vectorization theorem.
- `Papers.«arxiv-2410.01161».paperDriftMat`, `paperCtrlXMat1`, `paperCtrlXMat2`,
  `paperCtrlXMat1_ne_trueCtrlXMat1`, `paperDriftMat_ne_trueDriftMat`: source block-matrix formulas
  and concrete counterexamples for `README.md#formalization-notes`.

## Source correspondence

- `ACC2024.tex`, Section `\label{sec:motion_eqs}`:
  - Subsection `\label{sec:lindblad}` (`\label{eq:Lindblad_motion}`, `\label{eq:Hamiltonian}`):
    `twoQubitHamiltonian`, `twoQubitJumpOp`, `twoQubitLindbladGen`, `trace_twoQubitLindbladGen`,
    `twoQubitLindbladGen_conjTranspose`.
  - Subsection `\label{sec:vectorizing}` (`\label{eq:dynamics_vectorized}`): `Matrix.vec`,
    `Matrix.kronecker_mulVec_vec`, `realImagVec`, `trueDriftMat`, `trueCtrlXMat1`, `trueCtrlXMat2`,
    `trueCtrlYMat1`, `trueCtrlYMat2`, `realImagVec_twoQubitLindbladGen`.

## Formalization notes

- In `ACC2024.tex` (`arXiv:2410.01161`, Subsection II-B "Vectorizing the Density Matrix"), the
  off-diagonal $2 \times 2$ real-imaginary blocks for $\mathcal{A}$ and $\mathcal{B}_n^x$ use
  $\begin{bmatrix} 0 & -M \\ M & 0 \end{bmatrix}$ (corresponding to $+i[H, \rho]$) rather than
  $\begin{bmatrix} 0 & M \\ -M & 0 \end{bmatrix}$ (corresponding to $-i[H, \rho]$ in Eq. (1)),
  and $\tilde{\mathcal{A}}^L$ uses the transpose $\Gamma_m'$ rather than the conjugate transpose
  $\Gamma_m^\dagger$ for general complex $\Gamma_m$ (producing $\Gamma_m \otimes \Gamma_m$ instead
  of $\overline{\Gamma_m} \otimes \Gamma_m$; for the paper's specific $\Gamma_\pm$ with
  $\gamma \ge 0$, $i\sigma^y$ is real). Concrete disproofs are formalized in
  `paperCtrlXMat1_ne_trueCtrlXMat1` and `paperDriftMat_ne_trueDriftMat`.
-/

public section

open Matrix QuantumInformation
open scoped Kronecker

namespace Papers.arxiv_2410_01161

/-! ### 1. Two-Qubit Pauli Matrices, Ising Hamiltonian, and Lindblad Generator -/

/-- Computational basis index type `Fin 2 × Fin 2` for a two-qubit Hilbert space of dimension 4. -/
abbrev TwoQubitIdx := Fin 2 × Fin 2

/-- Single-qubit Pauli-$X$ matrix promoted to `Matrix (Fin 2) (Fin 2) ℂ`. -/
noncomputable def pauliXComplex : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliXMat.map (algebraMap ℝ ℂ)

/-- Single-qubit Pauli-$Z$ matrix promoted to `Matrix (Fin 2) (Fin 2) ℂ`. -/
noncomputable def pauliZComplex : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliZMat.map (algebraMap ℝ ℂ)

/-- Two-qubit operator $\sigma_1^x = \sigma^x \otimes I_2$ acting on the first qubit. -/
noncomputable def pauliX1 : Matrix TwoQubitIdx TwoQubitIdx ℂ :=
  pauliXComplex ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Two-qubit operator $\sigma_1^y = \sigma^y \otimes I_2$ acting on the first qubit. -/
noncomputable def pauliY1 : Matrix TwoQubitIdx TwoQubitIdx ℂ :=
  pauliYMat ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Two-qubit operator $\sigma_1^z = \sigma^z \otimes I_2$ acting on the first qubit. -/
noncomputable def pauliZ1 : Matrix TwoQubitIdx TwoQubitIdx ℂ :=
  pauliZComplex ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Two-qubit operator $\sigma_2^x = I_2 \otimes \sigma^x$ acting on the second qubit. -/
noncomputable def pauliX2 : Matrix TwoQubitIdx TwoQubitIdx ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliXComplex

/-- Two-qubit operator $\sigma_2^y = I_2 \otimes \sigma^y$ acting on the second qubit. -/
noncomputable def pauliY2 : Matrix TwoQubitIdx TwoQubitIdx ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliYMat

/-- Two-qubit operator $\sigma_2^z = I_2 \otimes \sigma^z$ acting on the second qubit. -/
noncomputable def pauliZ2 : Matrix TwoQubitIdx TwoQubitIdx ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZComplex

private lemma kronecker_conjTranspose_complex {m n : Type*}
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [conjTranspose_apply]

private lemma pauliXComplex_isHermitian : pauliXComplex.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliXComplex, conjTranspose_apply]

private lemma pauliZComplex_isHermitian : pauliZComplex.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZComplex, conjTranspose_apply]

/-- Hermiticity of $\sigma_1^x = \sigma^x \otimes I_2$. -/
theorem pauliX1_isHermitian : pauliX1.IsHermitian := by
  rw [Matrix.IsHermitian, pauliX1, kronecker_conjTranspose_complex,
    pauliXComplex_isHermitian.eq, conjTranspose_one]

/-- Hermiticity of $\sigma_1^y = \sigma^y \otimes I_2$. -/
theorem pauliY1_isHermitian : pauliY1.IsHermitian := by
  rw [Matrix.IsHermitian, pauliY1, kronecker_conjTranspose_complex,
    pauliYMat_isHermitian.eq, conjTranspose_one]

/-- Hermiticity of $\sigma_1^z = \sigma^z \otimes I_2$. -/
theorem pauliZ1_isHermitian : pauliZ1.IsHermitian := by
  rw [Matrix.IsHermitian, pauliZ1, kronecker_conjTranspose_complex,
    pauliZComplex_isHermitian.eq, conjTranspose_one]

/-- Hermiticity of $\sigma_2^x = I_2 \otimes \sigma^x$. -/
theorem pauliX2_isHermitian : pauliX2.IsHermitian := by
  rw [Matrix.IsHermitian, pauliX2, kronecker_conjTranspose_complex,
    conjTranspose_one, pauliXComplex_isHermitian.eq]

/-- Hermiticity of $\sigma_2^y = I_2 \otimes \sigma^y$. -/
theorem pauliY2_isHermitian : pauliY2.IsHermitian := by
  rw [Matrix.IsHermitian, pauliY2, kronecker_conjTranspose_complex,
    conjTranspose_one, pauliYMat_isHermitian.eq]

/-- Hermiticity of $\sigma_2^z = I_2 \otimes \sigma^z$. -/
theorem pauliZ2_isHermitian : pauliZ2.IsHermitian := by
  rw [Matrix.IsHermitian, pauliZ2, kronecker_conjTranspose_complex,
    conjTranspose_one, pauliZComplex_isHermitian.eq]

/-- Hermiticity of the two-qubit Ising interaction operator $\sigma_1^z \sigma_2^z$. -/
theorem pauliZ1_mul_pauliZ2_isHermitian : (pauliZ1 * pauliZ2).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_mul, pauliZ1_isHermitian.eq, pauliZ2_isHermitian.eq]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [pauliZ1, pauliZ2, pauliZComplex, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Two-qubit Ising interaction Hamiltonian with local transverse electromagnetic controls:
$$H = \frac{J}{4}\sigma_1^z \sigma_2^z +
\frac{1}{2}(u_1^x \sigma_1^x + u_1^y \sigma_1^y + u_2^x \sigma_2^x + u_2^y \sigma_2^y).$$ -/
noncomputable def twoQubitHamiltonian (J u1x u1y u2x u2y : ℝ) :
    Matrix TwoQubitIdx TwoQubitIdx ℂ :=
  ((J / 4 : ℝ) : ℂ) • (pauliZ1 * pauliZ2) +
    ((1 / 2 : ℝ) : ℂ) • ((u1x : ℂ) • pauliX1 + (u1y : ℂ) • pauliY1 +
      (u2x : ℂ) • pauliX2 + (u2y : ℂ) • pauliY2)

/-- The two-qubit Ising control Hamiltonian is Hermitian for all real coupling `J` and real
control amplitudes `u1x, u1y, u2x, u2y`. -/
theorem twoQubitHamiltonian_isHermitian (J u1x u1y u2x u2y : ℝ) :
    (twoQubitHamiltonian J u1x u1y u2x u2y).IsHermitian := by
  rw [Matrix.IsHermitian, twoQubitHamiltonian, conjTranspose_add, conjTranspose_smul,
    pauliZ1_mul_pauliZ2_isHermitian.eq,
    conjTranspose_smul, conjTranspose_add, conjTranspose_add, conjTranspose_add,
    conjTranspose_smul, conjTranspose_smul, conjTranspose_smul, conjTranspose_smul,
    pauliX1_isHermitian.eq, pauliY1_isHermitian.eq, pauliX2_isHermitian.eq,
    pauliY2_isHermitian.eq]
  simp [RCLike.star_def]

/-- Index type for the three collective Lindblad decoherence channels $m \in \{z, +, -\}$. -/
inductive LindbladChannel : Type
  | z
  | plus
  | minus
  deriving DecidableEq

instance : Fintype LindbladChannel where
  elems := {.z, .plus, .minus}
  complete x := by cases x <;> simp

/-- Collective Lindblad jump operators for uniform decoherence rate $\gamma \ge 0$:
$\Gamma_z = \frac{\sqrt{\gamma}}{2}(\sigma_1^z + \sigma_2^z)$ and
$\Gamma_\pm = \frac{\sqrt{\gamma}}{2}(\sigma_1^x + \sigma_2^x) \pm
i \frac{\sqrt{\gamma}}{2}(\sigma_1^y + \sigma_2^y)$. -/
noncomputable def twoQubitJumpOp (γ : ℝ) :
    LindbladChannel → Matrix TwoQubitIdx TwoQubitIdx ℂ
  | .z => ((Real.sqrt γ / 2 : ℝ) : ℂ) • (pauliZ1 + pauliZ2)
  | .plus => ((Real.sqrt γ / 2 : ℝ) : ℂ) • (pauliX1 + pauliX2) +
      Complex.I • (((Real.sqrt γ / 2 : ℝ) : ℂ) • (pauliY1 + pauliY2))
  | .minus => ((Real.sqrt γ / 2 : ℝ) : ℂ) • (pauliX1 + pauliX2) -
      Complex.I • (((Real.sqrt γ / 2 : ℝ) : ℂ) • (pauliY1 + pauliY2))

/-- At zero decoherence rate $\gamma = 0$, every collective jump operator vanishes. -/
@[simp]
theorem twoQubitJumpOp_zero (m : LindbladChannel) : twoQubitJumpOp 0 m = 0 := by
  cases m <;> simp [twoQubitJumpOp]

/-- The two-qubit GKLS/Lindblad master-equation generator
$\mathcal{L}(\rho) = -i[H, \rho] + \sum_{m \in \{z,+,-\}}
\left(\Gamma_m \rho \Gamma_m^\dagger - \frac{1}{2}\{\Gamma_m^\dagger \Gamma_m, \rho\}\right)$. -/
noncomputable def twoQubitLindbladGen (J γ u1x u1y u2x u2y : ℝ) :
    Module.End ℂ (Matrix TwoQubitIdx TwoQubitIdx ℂ) :=
  gklsGenerator (twoQubitHamiltonian J u1x u1y u2x u2y) (twoQubitJumpOp γ)

/-- The two-qubit Lindblad generator has identically zero matrix trace (trace preservation). -/
theorem trace_twoQubitLindbladGen (J γ u1x u1y u2x u2y : ℝ)
    (ρ : Matrix TwoQubitIdx TwoQubitIdx ℂ) :
    (twoQubitLindbladGen J γ u1x u1y u2x u2y ρ).trace = 0 :=
  trace_gklsGenerator_apply _ _ ρ

/-- The two-qubit Lindblad generator commutes with conjugate transpose (Hermiticity
preservation). -/
theorem twoQubitLindbladGen_conjTranspose (J γ u1x u1y u2x u2y : ℝ)
    (ρ : Matrix TwoQubitIdx TwoQubitIdx ℂ) :
    twoQubitLindbladGen J γ u1x u1y u2x u2y (ρᴴ) =
      (twoQubitLindbladGen J γ u1x u1y u2x u2y ρ)ᴴ :=
  gklsGenerator_conjTranspose (twoQubitHamiltonian_isHermitian J u1x u1y u2x u2y) _ ρ

/-- At zero decoherence rate $\gamma = 0$, the two-qubit Lindblad generator reduces to the
unitary Liouville–von Neumann commutator $-i[H, \rho]$. -/
theorem twoQubitLindbladGen_zero_decoherence (J u1x u1y u2x u2y : ℝ)
    (ρ : Matrix TwoQubitIdx TwoQubitIdx ℂ) :
    twoQubitLindbladGen J 0 u1x u1y u2x u2y ρ =
      (-Complex.I) • (twoQubitHamiltonian J u1x u1y u2x u2y * ρ -
        ρ * twoQubitHamiltonian J u1x u1y u2x u2y) := by
  simp [twoQubitLindbladGen, gklsGenerator_apply]

/-! ### 2. Column-Major Vectorization and Real-Imaginary Decomposition -/

/-- Real-imaginary stacking $\vec{\mathcal{X}} = [\mathrm{Re}(\vec{R}), \mathrm{Im}(\vec{R})]^\top$
indexed by `Sum ι ι`. -/
def realImagVec {ι : Type*} (v : ι → ℂ) : Sum ι ι → ℝ
  | .inl i => (v i).re
  | .inr i => (v i).im

/-- Reconstruct a complex vector from its stacked real and imaginary parts. -/
noncomputable def ofRealImagVec {ι : Type*} (x : Sum ι ι → ℝ) : ι → ℂ :=
  fun i ↦ (x (.inl i) : ℂ) + Complex.I * (x (.inr i) : ℂ)

@[simp]
theorem realImagVec_ofRealImagVec {ι : Type*} (x : Sum ι ι → ℝ) :
    realImagVec (ofRealImagVec x) = x := by
  ext s; cases s <;> simp [realImagVec, ofRealImagVec]

@[simp]
theorem ofRealImagVec_realImagVec {ι : Type*} (v : ι → ℂ) :
    ofRealImagVec (realImagVec v) = v := by
  ext i
  simp only [ofRealImagVec, realImagVec, mul_comm Complex.I]
  exact Complex.re_add_im (v i)

/-- Real-linear block matrix representing a complex matrix $M = A + i B$ on stacked
$[\mathrm{Re}(v), \mathrm{Im}(v)]^\top$:
$$\begin{bmatrix} A & -B \\ B & A \end{bmatrix}.$$ -/
def complexToRealBlock {ι : Type*} (M : Matrix ι ι ℂ) : Matrix (Sum ι ι) (Sum ι ι) ℝ :=
  Matrix.fromBlocks (M.map Complex.re) (-(M.map Complex.im)) (M.map Complex.im) (M.map Complex.re)

@[simp]
theorem complexToRealBlock_apply_inl_inl {ι : Type*} (M : Matrix ι ι ℂ) (i j : ι) :
    complexToRealBlock M (.inl i) (.inl j) = (M i j).re := by
  simp [complexToRealBlock, Matrix.fromBlocks_apply₁₁]

@[simp]
theorem complexToRealBlock_apply_inl_inr {ι : Type*} (M : Matrix ι ι ℂ) (i j : ι) :
    complexToRealBlock M (.inl i) (.inr j) = -(M i j).im := by
  simp [complexToRealBlock, Matrix.fromBlocks_apply₁₂]

@[simp]
theorem complexToRealBlock_apply_inr_inl {ι : Type*} (M : Matrix ι ι ℂ) (i j : ι) :
    complexToRealBlock M (.inr i) (.inl j) = (M i j).im := by
  simp [complexToRealBlock, Matrix.fromBlocks_apply₂₁]

@[simp]
theorem complexToRealBlock_apply_inr_inr {ι : Type*} (M : Matrix ι ι ℂ) (i j : ι) :
    complexToRealBlock M (.inr i) (.inr j) = (M i j).re := by
  simp [complexToRealBlock, Matrix.fromBlocks_apply₂₂]

/-- Exact action of `complexToRealBlock M` on `realImagVec v`:
`complexToRealBlock M *ᵥ realImagVec v = realImagVec (M *ᵥ v)`. -/
theorem complexToRealBlock_mulVec {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    complexToRealBlock M *ᵥ realImagVec v = realImagVec (M *ᵥ v) := by
  ext s
  cases s with
  | inl i =>
    simp [realImagVec, mulVec, dotProduct, Fintype.sum_sum_type, Complex.mul_re,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, sub_eq_add_neg]
  | inr i =>
    simp [realImagVec, mulVec, dotProduct, Fintype.sum_sum_type, Complex.mul_im,
      Finset.sum_add_distrib, add_comm]

/-! ### 3. Exact Real State-Space Generators and Vectorized GKLS Equivalence -/

/-- Complex superoperator matrix $\mathcal{L}_{\mathrm{vec}}(J, \gamma)$ representing
$\rho \mapsto -i[\frac{J}{4}\sigma_1^z \sigma_2^z, \rho] + \sum_{m \in \{z,+,-\}}
(\Gamma_m \rho \Gamma_m^\dagger - \frac{1}{2}\{\Gamma_m^\dagger \Gamma_m, \rho\})$
on $\mathrm{vec}(\rho)$, using $(\Gamma_m^\dagger)^\top = \overline{\Gamma_m}$. -/
noncomputable def driftSuperopMat (J γ : ℝ) :
    Matrix (TwoQubitIdx × TwoQubitIdx) (TwoQubitIdx × TwoQubitIdx) ℂ :=
  let H0 : Matrix TwoQubitIdx TwoQubitIdx ℂ := ((J / 4 : ℝ) : ℂ) • (pauliZ1 * pauliZ2)
  let I4 : Matrix TwoQubitIdx TwoQubitIdx ℂ := 1
  (-Complex.I) • (I4 ⊗ₖ H0 - H0ᵀ ⊗ₖ I4) +
    ∑ m : LindbladChannel,
      let G := twoQubitJumpOp γ m
      ((Gᴴ)ᵀ ⊗ₖ G - (1 / 2 : ℂ) • (I4 ⊗ₖ (Gᴴ * G) + (Gᴴ * G)ᵀ ⊗ₖ I4))

/-- Complex superoperator matrix representing $\rho \mapsto -i[\frac{1}{2}\sigma_n^m, \rho]$. -/
noncomputable def ctrlSuperopMat (S : Matrix TwoQubitIdx TwoQubitIdx ℂ) :
    Matrix (TwoQubitIdx × TwoQubitIdx) (TwoQubitIdx × TwoQubitIdx) ℂ :=
  let I4 : Matrix TwoQubitIdx TwoQubitIdx ℂ := 1
  (-Complex.I * (1 / 2 : ℂ)) • (I4 ⊗ₖ S - Sᵀ ⊗ₖ I4)

/-- Skew-Hermiticity of `ctrlSuperopMat S` whenever `S` is Hermitian. -/
theorem ctrlSuperopMat_conjTranspose_of_isHermitian {S : Matrix TwoQubitIdx TwoQubitIdx ℂ}
    (hS : S.IsHermitian) :
    (ctrlSuperopMat S)ᴴ = -ctrlSuperopMat S := by
  have hSt : (Sᵀ)ᴴ = Sᵀ := by
    ext i j
    simpa [conjTranspose_apply, transpose_apply] using congrFun (congrFun hS.eq j) i
  have hstar : star (-Complex.I * (1 / 2 : ℂ)) = -(-Complex.I * (1 / 2 : ℂ)) := by simp
  dsimp only [ctrlSuperopMat]
  rw [conjTranspose_smul, conjTranspose_sub, kronecker_conjTranspose_complex,
    kronecker_conjTranspose_complex, conjTranspose_one, hS.eq, hSt, hstar, neg_smul]

/-- Skew-Hermiticity of `driftSuperopMat J 0` at zero decoherence rate. -/
theorem driftSuperopMat_zero_conjTranspose (J : ℝ) :
    (driftSuperopMat J 0)ᴴ = -driftSuperopMat J 0 := by
  have hH0 : (((J / 4 : ℝ) : ℂ) • (pauliZ1 * pauliZ2)).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, pauliZ1_mul_pauliZ2_isHermitian.eq,
      RCLike.star_def, Complex.conj_ofReal]
  have hH0t : ((((J / 4 : ℝ) : ℂ) • (pauliZ1 * pauliZ2))ᵀ)ᴴ =
      (((J / 4 : ℝ) : ℂ) • (pauliZ1 * pauliZ2))ᵀ := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul, star_mul, RCLike.star_def, Complex.conj_ofReal,
      mul_comm _ ((J / 4 : ℝ) : ℂ)]
    exact congrArg (fun z : ℂ ↦ ((J / 4 : ℝ) : ℂ) * z)
      (congrFun (congrFun pauliZ1_mul_pauliZ2_isHermitian.eq j) i)
  have hstar : star (-Complex.I) = -(-Complex.I) := by simp
  dsimp only [driftSuperopMat]
  simp only [twoQubitJumpOp_zero, conjTranspose_zero, zero_mul, transpose_zero,
    zero_kronecker, kronecker_zero, sub_self, smul_zero, Finset.sum_const_zero, add_zero]
  rw [conjTranspose_smul, conjTranspose_sub, kronecker_conjTranspose_complex,
    kronecker_conjTranspose_complex, conjTranspose_one, hH0.eq, hH0t, hstar, neg_smul]

/-- Real $32 \times 32$ drift generator matrix $\mathcal{A}_{\mathrm{true}}(J, \gamma)$ on
$\vec{\mathcal{X}} \in \mathbb{R}^{32}$. -/
noncomputable def trueDriftMat (J γ : ℝ) :
    Matrix (Sum (TwoQubitIdx × TwoQubitIdx) (TwoQubitIdx × TwoQubitIdx))
      (Sum (TwoQubitIdx × TwoQubitIdx) (TwoQubitIdx × TwoQubitIdx)) ℝ :=
  complexToRealBlock (driftSuperopMat J γ)

/-- Real $32 \times 32$ control matrix $\mathcal{B}_{1,\mathrm{true}}^x$ for $u_1^x$. -/
noncomputable def trueCtrlXMat1 :
    Matrix (Sum (TwoQubitIdx × TwoQubitIdx) (TwoQubitIdx × TwoQubitIdx))
      (Sum (TwoQubitIdx × TwoQubitIdx) (TwoQubitIdx × TwoQubitIdx)) ℝ :=
  complexToRealBlock (ctrlSuperopMat pauliX1)

/-- Real $32 \times 32$ control matrix $\mathcal{B}_{1,\mathrm{true}}^y$ for $u_1^y$. -/
noncomputable def trueCtrlYMat1 :
    Matrix (Sum (TwoQubitIdx × TwoQubitIdx) (TwoQubitIdx × TwoQubitIdx))
      (Sum (TwoQubitIdx × TwoQubitIdx) (TwoQubitIdx × TwoQubitIdx)) ℝ :=
  complexToRealBlock (ctrlSuperopMat pauliY1)

/-- Real $32 \times 32$ control matrix $\mathcal{B}_{2,\mathrm{true}}^x$ for $u_2^x$. -/
noncomputable def trueCtrlXMat2 :
    Matrix (Sum (TwoQubitIdx × TwoQubitIdx) (TwoQubitIdx × TwoQubitIdx))
      (Sum (TwoQubitIdx × TwoQubitIdx) (TwoQubitIdx × TwoQubitIdx)) ℝ :=
  complexToRealBlock (ctrlSuperopMat pauliX2)

/-- Real $32 \times 32$ control matrix $\mathcal{B}_{2,\mathrm{true}}^y$ for $u_2^y$. -/
noncomputable def trueCtrlYMat2 :
    Matrix (Sum (TwoQubitIdx × TwoQubitIdx) (TwoQubitIdx × TwoQubitIdx))
      (Sum (TwoQubitIdx × TwoQubitIdx) (TwoQubitIdx × TwoQubitIdx)) ℝ :=
  complexToRealBlock (ctrlSuperopMat pauliY2)

private lemma complexToRealBlock_transpose_of_skewHermitian {ι : Type*} {M : Matrix ι ι ℂ}
    (hM : Mᴴ = -M) :
    (complexToRealBlock M)ᵀ = -complexToRealBlock M := by
  have hre : ∀ i j : ι, (M j i).re = -(M i j).re := by
    intro i j
    have hij := congrArg Complex.re (congrFun (congrFun hM i) j)
    simpa [conjTranspose_apply] using hij
  have him : ∀ i j : ι, (M j i).im = (M i j).im := by
    intro i j
    have hij := congrArg Complex.im (congrFun (congrFun hM i) j)
    simp only [conjTranspose_apply, Complex.star_def, Complex.conj_im, Matrix.neg_apply,
      Complex.neg_im, neg_inj] at hij
    exact hij
  ext s t
  cases s with
  | inl i =>
    cases t with
    | inl j => simp [complexToRealBlock, hre i j]
    | inr j => simp [complexToRealBlock, him i j]
  | inr i =>
    cases t with
    | inl j => simp [complexToRealBlock, him i j]
    | inr j => simp [complexToRealBlock, hre i j]

/-- At zero decoherence rate $\gamma = 0$, the two-qubit drift matrix $\mathcal{A}(J, 0)$ is
skew-symmetric: $\mathcal{A}(J, 0)^\top = -\mathcal{A}(J, 0)$. -/
theorem trueDriftMat_zero_transpose (J : ℝ) :
    (trueDriftMat J 0)ᵀ = -trueDriftMat J 0 :=
  complexToRealBlock_transpose_of_skewHermitian (driftSuperopMat_zero_conjTranspose J)

/-- The first-qubit $X$ control matrix $\mathcal{B}_1^x$ is skew-symmetric. -/
theorem trueCtrlXMat1_transpose : trueCtrlXMat1ᵀ = -trueCtrlXMat1 :=
  complexToRealBlock_transpose_of_skewHermitian
    (ctrlSuperopMat_conjTranspose_of_isHermitian pauliX1_isHermitian)

/-- The first-qubit $Y$ control matrix $\mathcal{B}_1^y$ is skew-symmetric. -/
theorem trueCtrlYMat1_transpose : trueCtrlYMat1ᵀ = -trueCtrlYMat1 :=
  complexToRealBlock_transpose_of_skewHermitian
    (ctrlSuperopMat_conjTranspose_of_isHermitian pauliY1_isHermitian)

/-- The second-qubit $X$ control matrix $\mathcal{B}_2^x$ is skew-symmetric. -/
theorem trueCtrlXMat2_transpose : trueCtrlXMat2ᵀ = -trueCtrlXMat2 :=
  complexToRealBlock_transpose_of_skewHermitian
    (ctrlSuperopMat_conjTranspose_of_isHermitian pauliX2_isHermitian)

/-- The second-qubit $Y$ control matrix $\mathcal{B}_2^y$ is skew-symmetric. -/
theorem trueCtrlYMat2_transpose : trueCtrlYMat2ᵀ = -trueCtrlYMat2 :=
  complexToRealBlock_transpose_of_skewHermitian
    (ctrlSuperopMat_conjTranspose_of_isHermitian pauliY2_isHermitian)

private lemma vec_commutator (H ρ : Matrix TwoQubitIdx TwoQubitIdx ℂ) :
    Matrix.vec (H * ρ - ρ * H) =
      (((1 : Matrix TwoQubitIdx TwoQubitIdx ℂ) ⊗ₖ H) -
        Hᵀ ⊗ₖ (1 : Matrix TwoQubitIdx TwoQubitIdx ℂ)) *ᵥ Matrix.vec ρ := by
  have h1 : Matrix.vec (H * ρ) =
      ((1 : Matrix TwoQubitIdx TwoQubitIdx ℂ) ⊗ₖ H) *ᵥ Matrix.vec ρ := by
    simpa [transpose_one, Matrix.mul_one] using
      (Matrix.kronecker_mulVec_vec H ρ (1 : Matrix TwoQubitIdx TwoQubitIdx ℂ)).symm
  have h2 : Matrix.vec (ρ * H) =
      (Hᵀ ⊗ₖ (1 : Matrix TwoQubitIdx TwoQubitIdx ℂ)) *ᵥ Matrix.vec ρ := by
    simpa [Matrix.one_mul] using
      (Matrix.kronecker_mulVec_vec (1 : Matrix TwoQubitIdx TwoQubitIdx ℂ) ρ Hᵀ).symm
  rw [Matrix.vec_sub, h1, h2, sub_mulVec]

private lemma vec_lindblad_term (G ρ : Matrix TwoQubitIdx TwoQubitIdx ℂ) :
    Matrix.vec (G * ρ * Gᴴ - (1 / 2 : ℂ) • (Gᴴ * G * ρ + ρ * Gᴴ * G)) =
      ((Gᴴ)ᵀ ⊗ₖ G - (1 / 2 : ℂ) • ((1 : Matrix TwoQubitIdx TwoQubitIdx ℂ) ⊗ₖ (Gᴴ * G) +
        (Gᴴ * G)ᵀ ⊗ₖ (1 : Matrix TwoQubitIdx TwoQubitIdx ℂ))) *ᵥ Matrix.vec ρ := by
  have h1 : Matrix.vec (G * ρ * Gᴴ) = ((Gᴴ)ᵀ ⊗ₖ G) *ᵥ Matrix.vec ρ := by
    simpa using (Matrix.kronecker_mulVec_vec G ρ (Gᴴ)ᵀ).symm
  have h2 : Matrix.vec (Gᴴ * G * ρ) =
      ((1 : Matrix TwoQubitIdx TwoQubitIdx ℂ) ⊗ₖ (Gᴴ * G)) *ᵥ Matrix.vec ρ := by
    simpa [transpose_one, Matrix.mul_one] using
      (Matrix.kronecker_mulVec_vec (Gᴴ * G) ρ (1 : Matrix TwoQubitIdx TwoQubitIdx ℂ)).symm
  have h3 : Matrix.vec (ρ * Gᴴ * G) =
      ((Gᴴ * G)ᵀ ⊗ₖ (1 : Matrix TwoQubitIdx TwoQubitIdx ℂ)) *ᵥ Matrix.vec ρ := by
    simpa [Matrix.one_mul, Matrix.mul_assoc] using
      (Matrix.kronecker_mulVec_vec (1 : Matrix TwoQubitIdx TwoQubitIdx ℂ) ρ (Gᴴ * G)ᵀ).symm
  rw [Matrix.vec_sub, Matrix.vec_smul, Matrix.vec_add, h1, h2, h3,
    sub_mulVec, smul_mulVec, add_mulVec]

private lemma driftSuperopMat_scale {α J γ : ℝ} (hα : 0 ≤ α) :
    driftSuperopMat (α * J) (α * γ) = (α : ℂ) • driftSuperopMat J γ := by
  have hsq : Real.sqrt (α * γ) = Real.sqrt α * Real.sqrt γ := Real.sqrt_mul hα γ
  have hsq_sq : ((Real.sqrt α : ℝ) : ℂ) * ((Real.sqrt α : ℝ) : ℂ) = (α : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hα]
  have hjump : ∀ m : LindbladChannel,
      twoQubitJumpOp (α * γ) m = ((Real.sqrt α : ℝ) : ℂ) • twoQubitJumpOp γ m := by
    intro m
    cases m <;> simp only [twoQubitJumpOp, hsq, div_eq_mul_inv, mul_assoc,
      Complex.ofReal_mul, mul_smul, smul_add, smul_sub, smul_comm Complex.I]
  have hH : (((α * J / 4 : ℝ) : ℂ) • (pauliZ1 * pauliZ2)) =
      (α : ℂ) • (((J / 4 : ℝ) : ℂ) • (pauliZ1 * pauliZ2)) := by
    rw [smul_smul]; congr 1; push_cast; ring
  simp only [driftSuperopMat, hH, hjump, conjTranspose_smul, transpose_smul, smul_kronecker,
    kronecker_smul, smul_mul_assoc, mul_smul_comm, smul_smul, RCLike.star_def,
    Complex.conj_ofReal, hsq_sq, smul_sub, smul_add, Finset.smul_sum,
    mul_comm, mul_left_comm]

private lemma complexToRealBlock_smul {ι : Type*} (r : ℝ) (M : Matrix ι ι ℂ) :
    complexToRealBlock ((r : ℂ) • M) = r • complexToRealBlock M := by
  ext s t
  cases s <;> cases t <;> simp

private lemma complexToRealBlock_add {ι : Type*} (M N : Matrix ι ι ℂ) :
    complexToRealBlock (M + N) = complexToRealBlock M + complexToRealBlock N := by
  ext s t
  cases s <;> cases t <;> simp [add_comm]

/-- **Vectorized Two-Qubit Lindblad Evolution**:
For uncertainty scaling parameters $\alpha \ge 0$, $\beta \in \mathbb{R}$, coupling
$J \in \mathbb{R}$, decoherence rate $\gamma \in \mathbb{R}$, and real control amplitudes $u_n^m$,
the vectorized GKLS generator satisfies
$$\vec{\mathcal{X}}(\mathcal{L}_{\alpha,\beta}(\rho)) =
\left(\alpha \mathcal{A}_{\mathrm{true}}(J, \gamma) +
\beta (u_1^x \mathcal{B}_{1,\mathrm{true}}^x + u_1^y \mathcal{B}_{1,\mathrm{true}}^y +
u_2^x \mathcal{B}_{2,\mathrm{true}}^x + u_2^y \mathcal{B}_{2,\mathrm{true}}^y)\right)
\vec{\mathcal{X}}(\rho).$$ -/
theorem realImagVec_twoQubitLindbladGen {α β J γ u1x u1y u2x u2y : ℝ}
    (hα : 0 ≤ α) (ρ : Matrix TwoQubitIdx TwoQubitIdx ℂ) :
    realImagVec (Matrix.vec (twoQubitLindbladGen (α * J) (α * γ)
      (β * u1x) (β * u1y) (β * u2x) (β * u2y) ρ)) =
      (α • trueDriftMat J γ + β • (u1x • trueCtrlXMat1 + u1y • trueCtrlYMat1 +
        u2x • trueCtrlXMat2 + u2y • trueCtrlYMat2)) *ᵥ realImagVec (Matrix.vec ρ) := by
  have hhalf : (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by norm_num
  have hH_comm :
      (-Complex.I) • (twoQubitHamiltonian (α * J) (β * u1x) (β * u1y) (β * u2x) (β * u2y) * ρ -
        ρ * twoQubitHamiltonian (α * J) (β * u1x) (β * u1y) (β * u2x) (β * u2y)) =
      (-Complex.I) • ((((α * J / 4 : ℝ) : ℂ) • (pauliZ1 * pauliZ2)) * ρ -
        ρ * (((α * J / 4 : ℝ) : ℂ) • (pauliZ1 * pauliZ2))) +
      (β : ℂ) • ((u1x : ℂ) • ((-Complex.I * (1 / 2 : ℂ)) • (pauliX1 * ρ - ρ * pauliX1)) +
        (u1y : ℂ) • ((-Complex.I * (1 / 2 : ℂ)) • (pauliY1 * ρ - ρ * pauliY1)) +
        (u2x : ℂ) • ((-Complex.I * (1 / 2 : ℂ)) • (pauliX2 * ρ - ρ * pauliX2)) +
        (u2y : ℂ) • ((-Complex.I * (1 / 2 : ℂ)) • (pauliY2 * ρ - ρ * pauliY2))) := by
    simp only [twoQubitHamiltonian, hhalf, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      Complex.ofReal_mul, mul_smul, smul_add, smul_sub]
    module
  have hcol : Matrix.vec (twoQubitLindbladGen (α * J) (α * γ)
      (β * u1x) (β * u1y) (β * u2x) (β * u2y) ρ) =
      (driftSuperopMat (α * J) (α * γ) +
        (β : ℂ) • ((u1x : ℂ) • ctrlSuperopMat pauliX1 + (u1y : ℂ) • ctrlSuperopMat pauliY1 +
          (u2x : ℂ) • ctrlSuperopMat pauliX2 + (u2y : ℂ) • ctrlSuperopMat pauliY2)) *ᵥ
        Matrix.vec ρ := by
    dsimp only [driftSuperopMat, ctrlSuperopMat]
    simp only [twoQubitLindbladGen, gklsGenerator_apply, hH_comm, Matrix.vec_add, Matrix.vec_sum]
    simp_rw [vec_lindblad_term]
    simp only [smul_add, Matrix.vec_add, Matrix.vec_smul]
    simp_rw [vec_commutator]
    simp only [add_mulVec, sub_mulVec, smul_mulVec, sum_mulVec]
    ext p
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hcol, ← complexToRealBlock_mulVec, driftSuperopMat_scale hα,
    complexToRealBlock_add, complexToRealBlock_smul, complexToRealBlock_smul,
    complexToRealBlock_add, complexToRealBlock_add, complexToRealBlock_add,
    complexToRealBlock_smul, complexToRealBlock_smul, complexToRealBlock_smul,
    complexToRealBlock_smul]
  rfl

/-! ### 4. Source Vectorization Matrices and Concrete Counterexamples -/

/-- Source matrix $\tilde{\mathcal{B}}_1^x = \frac{1}{2}(I_4 \otimes \sigma_1^x -
(\sigma_1^x)^\top \otimes I_4)$ from `ACC2024.tex` (`\label{sec:vectorizing}`). -/
noncomputable def paperTildeBx1 :
    Matrix (TwoQubitIdx × TwoQubitIdx) (TwoQubitIdx × TwoQubitIdx) ℝ :=
  let I4 : Matrix TwoQubitIdx TwoQubitIdx ℝ := 1
  let Sx1 : Matrix TwoQubitIdx TwoQubitIdx ℝ := pauliXMat ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  (1 / 2 : ℝ) • (I4 ⊗ₖ Sx1 - Sx1ᵀ ⊗ₖ I4)

/-- Source block matrix $\mathcal{B}_1^x = \begin{bmatrix} 0 & -\tilde{\mathcal{B}}_1^x \\
\tilde{\mathcal{B}}_1^x & 0 \end{bmatrix}$ from `ACC2024.tex` (`\label{sec:vectorizing}`). -/
noncomputable def paperCtrlXMat1 :
    Matrix (Sum (TwoQubitIdx × TwoQubitIdx) (TwoQubitIdx × TwoQubitIdx))
      (Sum (TwoQubitIdx × TwoQubitIdx) (TwoQubitIdx × TwoQubitIdx)) ℝ :=
  Matrix.fromBlocks 0 (-paperTildeBx1) paperTildeBx1 0

/-- Source matrix $\tilde{\mathcal{A}}^L$ using transpose $\Gamma_m'$ rather than conjugate
transpose $\Gamma_m^\dagger$ from `ACC2024.tex` (`\label{sec:vectorizing}`). -/
noncomputable def paperTildeAL (γ : ℝ) :
    Matrix (TwoQubitIdx × TwoQubitIdx) (TwoQubitIdx × TwoQubitIdx) ℂ :=
  let I4 : Matrix TwoQubitIdx TwoQubitIdx ℂ := 1
  ∑ m : LindbladChannel,
    let G := twoQubitJumpOp γ m
    G ⊗ₖ G - (1 / 2 : ℂ) • (I4 ⊗ₖ (Gᵀ * G) + (Gᵀ * G)ᵀ ⊗ₖ I4)

/-- Counterexample showing that `paperCtrlXMat1` has the opposite off-diagonal sign to
`trueCtrlXMat1` (giving $+i[\frac{1}{2}\sigma_1^x, \rho]$ instead of
$-i[\frac{1}{2}\sigma_1^x, \rho]$) on $\rho = |00\rangle\langle 10|$. -/
theorem paperCtrlXMat1_ne_trueCtrlXMat1 :
    ∃ ρ : Matrix TwoQubitIdx TwoQubitIdx ℂ,
      paperCtrlXMat1 *ᵥ realImagVec (Matrix.vec ρ) ≠
        realImagVec (Matrix.vec (twoQubitLindbladGen 0 0 1 0 0 0 ρ)) := by
  let ρ : Matrix TwoQubitIdx TwoQubitIdx ℂ := Matrix.single ((0, 0) : TwoQubitIdx) (1, 0) 1
  refine ⟨ρ, fun h ↦ ?_⟩
  have hidx := congrFun h (.inr ((0, 0), (0, 0)))
  have huniv : (Finset.univ : Finset LindbladChannel) = {.z, .plus, .minus} := rfl
  simp [paperCtrlXMat1, paperTildeBx1, twoQubitLindbladGen, gklsGenerator_apply,
    twoQubitHamiltonian, twoQubitJumpOp, pauliX1, pauliXComplex,
    realImagVec, Matrix.vec, ρ, mulVec, dotProduct, huniv, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.single] at hidx
  norm_num at hidx

/-- Counterexample showing that the general-$d$ transpose Lindblad superoperator formula
$\Gamma \otimes \Gamma - \frac{1}{2}(I \otimes \Gamma^\top \Gamma + (\Gamma^\top \Gamma)^\top
\otimes I)$ (`ACC2024.tex`, Subsection `\label{sec:vectorizing}`) disagrees with
$\mathrm{vec}(\Gamma \rho \Gamma^\dagger - \frac{1}{2}\{\Gamma^\dagger \Gamma, \rho\})$ for
$\Gamma = i |00\rangle\langle 00| + |01\rangle\langle 01|$ and $\rho = |01\rangle\langle 00|$. -/
theorem paperDriftMat_ne_trueDriftMat :
    ∃ (G ρ : Matrix TwoQubitIdx TwoQubitIdx ℂ),
      (G ⊗ₖ G - (1 / 2 : ℂ) •
        ((1 : Matrix TwoQubitIdx TwoQubitIdx ℂ) ⊗ₖ (Gᵀ * G) +
          (Gᵀ * G)ᵀ ⊗ₖ (1 : Matrix TwoQubitIdx TwoQubitIdx ℂ))) *ᵥ Matrix.vec ρ ≠
      Matrix.vec (G * ρ * Gᴴ - (1 / 2 : ℂ) • (Gᴴ * G * ρ + ρ * Gᴴ * G)) := by
  let G : Matrix TwoQubitIdx TwoQubitIdx ℂ :=
    Matrix.single ((0, 0) : TwoQubitIdx) (0, 0) Complex.I +
      Matrix.single ((0, 1) : TwoQubitIdx) (0, 1) 1
  let ρ : Matrix TwoQubitIdx TwoQubitIdx ℂ := Matrix.single ((0, 1) : TwoQubitIdx) (0, 0) 1
  refine ⟨G, ρ, fun h ↦ ?_⟩
  have hidx := congrArg Complex.im (congrFun h ((0, 0), (0, 1)))
  simp [G, ρ, Matrix.vec, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.mul_apply, Matrix.single, conjTranspose_apply, Function.swap] at hidx
  norm_num at hidx

end Papers.arxiv_2410_01161
