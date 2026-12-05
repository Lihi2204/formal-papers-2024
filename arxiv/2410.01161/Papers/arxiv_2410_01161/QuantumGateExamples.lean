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

public import Papers.arxiv_2410_01161.RobustOptimalControl

import Mathlib.Tactic.NormNum

/-!
# Two-Qubit Quantum Gate Preparation Examples (CNOT and SWAP)

Formalizes Section IV (`\label{sec:examples}`) of Baker, Shah, Zlotnik, and Piryatinski:
1. Single-qubit computational basis vectors $|0\rangle, |1\rangle \in \mathbb{C}^2$ and two-qubit
   product basis vectors $|00\rangle, |01\rangle, |10\rangle, |11\rangle \in
   \mathbb{C}^{\mathrm{Fin}\,2 \times \mathrm{Fin}\,2}$.
2. Controlled-NOT (`cnotGateMat`) and SWAP (`swapGateMat`) quantum gate operators, their exact
   actions on two-qubit computational basis states (`|10⟩ ↔ |11⟩` for CNOT; `|01⟩ ↔ |10⟩` for
   SWAP), Hermiticity, involution ($U^2 = I$), unitarity ($U \in \mathrm{U}(4)$), and
   trace/Hermiticity preservation on density matrices $\rho \mapsto U \rho U^\dagger$.
3. The Section IV benchmark parameter regime ($\alpha \in [0, 2]$, $\beta \in [0.8, 1.2]$,
   $J = 0.1$, $T = 1$, $K = 100$, $N_\alpha = 1$, $N_\beta = 2$, $u_{\min} = -10$, $u_{\max} = 10$,
   $\gamma \in \{0, 0.001\}$) together with exact proofs of the 100% / 20% uncertainty half-widths
   and the $192 \times 400$ Galerkin Jacobian dimensions.

## Main declarations

- `Papers.«arxiv-2410.01161».qubitZero`, `qubitOne`, `twoQubitBasisKet`, `ket00`, `ket01`, `ket10`,
  `ket11`: computational basis states of one and two qubits.
- `Papers.«arxiv-2410.01161».cnotGateMat`, `cnotGateMat_mulVec_ket00`, `cnotGateMat_mulVec_ket01`,
  `cnotGateMat_mulVec_ket10`, `cnotGateMat_mulVec_ket11`, `cnotGateMat_isHermitian`,
  `cnotGateMat_mul_self`, `cnotGateMat_mem_unitary`: two-qubit CNOT gate operator and properties.
- `Papers.«arxiv-2410.01161».swapGateMat`, `swapGateMat_mulVec_ket00`, `swapGateMat_mulVec_ket01`,
  `swapGateMat_mulVec_ket10`, `swapGateMat_mulVec_ket11`, `swapGateMat_mulVec_tensor`,
  `swapGateMat_isHermitian`, `swapGateMat_mul_self`, `swapGateMat_mem_unitary`: two-qubit SWAP
  gate operator and properties.
- `Papers.«arxiv-2410.01161».paperAlphaMin`, `paperAlphaMax`, `paperBetaMin`, `paperBetaMax`,
  `paperCouplingJ`, `paperHorizonT`, `paperNumSteps`, `paperDegAlpha`, `paperDegBeta`,
  `paperUMin`, `paperUMax`, `paperAlpha_mid_halfWidth`, `paperBeta_mid_halfWidth`,
  `paperGalerkinDriftMat`, `paperGalerkinCtrlMat`, `paperGrapeJacobian`,
  `paperIsAdmissibleControl`, `paperGrapeJacobian_row_dim`, `paperGrapeJacobian_col_dim`:
  Section IV benchmark parameters, Galerkin/GRAPE operators, and $192 \times 400$ Jacobian
  dimensions.

## Source correspondence

- `ACC2024.tex`:
  - Section `\label{sec:examples}` (introductory paragraph, line 296): `qubitZero`, `qubitOne`,
    `twoQubitBasisKet`, `ket00`, `ket01`, `ket10`, `ket11`.
  - Subsection "CNOT Gate" (lines 298–302): `cnotGateMat`, `cnotGateMat_mulVec_ket*`,
    `cnotGateMat_mem_unitary`, `paperGalerkinDriftMat`, `paperGalerkinCtrlMat`,
    `paperGrapeJacobian`, `paperGrapeJacobian_row_dim`, `paperGrapeJacobian_col_dim`.
  - Subsection "SWAP Gate" (lines 340–342): `swapGateMat`, `swapGateMat_mulVec_ket*`,
    `swapGateMat_mulVec_tensor`, `swapGateMat_mem_unitary`.

-/

public section

open Matrix

namespace Papers.arxiv_2410_01161

/-! ### 1. Computational Basis States of Single and Two-Qubit Systems -/

/-- Single-qubit computational basis state $|0\rangle = [1, 0]^\top \in \mathbb{C}^2$. -/
def qubitZero : Fin 2 → ℂ
  | 0 => 1
  | 1 => 0

/-- Single-qubit computational basis state $|1\rangle = [0, 1]^\top \in \mathbb{C}^2$. -/
def qubitOne : Fin 2 → ℂ
  | 0 => 0
  | 1 => 1

/-- Tensor product of two single-qubit state vectors $|A\rangle \otimes |B\rangle$. -/
def twoQubitTensorState (ψ φ : Fin 2 → ℂ) : TwoQubitIdx → ℂ :=
  fun p ↦ ψ p.1 * φ p.2

/-- Two-qubit computational basis state $|00\rangle = |0\rangle \otimes |0\rangle$. -/
def ket00 : TwoQubitIdx → ℂ := twoQubitTensorState qubitZero qubitZero

/-- Two-qubit computational basis state $|01\rangle = |0\rangle \otimes |1\rangle$. -/
def ket01 : TwoQubitIdx → ℂ := twoQubitTensorState qubitZero qubitOne

/-- Two-qubit computational basis state $|10\rangle = |1\rangle \otimes |0\rangle$. -/
def ket10 : TwoQubitIdx → ℂ := twoQubitTensorState qubitOne qubitZero

/-- Two-qubit computational basis state $|11\rangle = |1\rangle \otimes |1\rangle$. -/
def ket11 : TwoQubitIdx → ℂ := twoQubitTensorState qubitOne qubitOne

/-- Standard basis indicator `ket p q = δ_{p,q}` on `TwoQubitIdx`. -/
def twoQubitBasisKet (p : TwoQubitIdx) : TwoQubitIdx → ℂ :=
  fun q ↦ if q = p then 1 else 0

@[simp]
theorem ket00_eq_twoQubitBasisKet : ket00 = twoQubitBasisKet (0, 0) := by
  ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [ket00, twoQubitTensorState, qubitZero,
    twoQubitBasisKet]

@[simp]
theorem ket01_eq_twoQubitBasisKet : ket01 = twoQubitBasisKet (0, 1) := by
  ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [ket01, twoQubitTensorState, qubitZero,
    qubitOne, twoQubitBasisKet]

@[simp]
theorem ket10_eq_twoQubitBasisKet : ket10 = twoQubitBasisKet (1, 0) := by
  ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [ket10, twoQubitTensorState, qubitZero,
    qubitOne, twoQubitBasisKet]

@[simp]
theorem ket11_eq_twoQubitBasisKet : ket11 = twoQubitBasisKet (1, 1) := by
  ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [ket11, twoQubitTensorState, qubitOne,
    twoQubitBasisKet]

/-! ### 2. Controlled-NOT (CNOT) Quantum Gate -/

/-- Two-qubit Controlled-NOT (CNOT) gate matrix with first qubit as control and second qubit as
target (`ACC2024.tex`, Section IV-A): interchanges $|10\rangle \leftrightarrow |11\rangle$ while
leaving $|00\rangle$ and $|01\rangle$ invariant. -/
def cnotGateMat : Matrix TwoQubitIdx TwoQubitIdx ℂ :=
  Matrix.of fun i j ↦ if i = (j.1, j.2 + j.1) then 1 else 0

/-- CNOT leaves $|00\rangle$ invariant: $\mathrm{CNOT}|00\rangle = |00\rangle$. -/
theorem cnotGateMat_mulVec_ket00 : cnotGateMat *ᵥ ket00 = ket00 := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [cnotGateMat, ket00, twoQubitTensorState, qubitZero, mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two]

/-- CNOT leaves $|01\rangle$ invariant: $\mathrm{CNOT}|01\rangle = |01\rangle$. -/
theorem cnotGateMat_mulVec_ket01 : cnotGateMat *ᵥ ket01 = ket01 := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [cnotGateMat, ket01, twoQubitTensorState, qubitZero, qubitOne, mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two]

/-- CNOT maps $|10\rangle \mapsto |11\rangle$. -/
theorem cnotGateMat_mulVec_ket10 : cnotGateMat *ᵥ ket10 = ket11 := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [cnotGateMat, ket10, ket11, twoQubitTensorState, qubitZero, qubitOne, mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two]

/-- CNOT maps $|11\rangle \mapsto |10\rangle$. -/
theorem cnotGateMat_mulVec_ket11 : cnotGateMat *ᵥ ket11 = ket10 := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [cnotGateMat, ket10, ket11, twoQubitTensorState, qubitZero, qubitOne, mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The CNOT gate matrix is Hermitian: $\mathrm{CNOT}^\dagger = \mathrm{CNOT}$. -/
theorem cnotGateMat_isHermitian : cnotGateMat.IsHermitian := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [cnotGateMat, conjTranspose_apply]

/-- The CNOT gate matrix is involutory: $\mathrm{CNOT}^2 = I_4$. -/
theorem cnotGateMat_mul_self : cnotGateMat * cnotGateMat = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [cnotGateMat, Matrix.mul_apply]

/-- The CNOT gate matrix is unitary: $\mathrm{CNOT} \in \mathrm{U}(4)$. -/
theorem cnotGateMat_mem_unitary :
    cnotGateMat ∈ unitary (Matrix TwoQubitIdx TwoQubitIdx ℂ) :=
  ⟨by rw [Matrix.star_eq_conjTranspose, cnotGateMat_isHermitian.eq, cnotGateMat_mul_self],
   by rw [Matrix.star_eq_conjTranspose, cnotGateMat_isHermitian.eq, cnotGateMat_mul_self]⟩

/-- The CNOT gate matrix has trace $2$. -/
theorem cnotGateMat_trace : cnotGateMat.trace = 2 := by
  simp only [cnotGateMat, Matrix.trace, Matrix.diag, Matrix.of_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

/-! ### 3. SWAP Quantum Gate -/

/-- Two-qubit SWAP gate matrix (`ACC2024.tex`, Section IV-B): interchanges
$|01\rangle \leftrightarrow |10\rangle$ while leaving $|00\rangle$ and $|11\rangle$ invariant. -/
def swapGateMat : Matrix TwoQubitIdx TwoQubitIdx ℂ :=
  Matrix.of fun i j ↦ if i = (j.2, j.1) then 1 else 0

/-- SWAP leaves $|00\rangle$ invariant: $\mathrm{SWAP}|00\rangle = |00\rangle$. -/
theorem swapGateMat_mulVec_ket00 : swapGateMat *ᵥ ket00 = ket00 := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [swapGateMat, ket00, twoQubitTensorState, qubitZero, mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two]

/-- SWAP maps $|01\rangle \mapsto |10\rangle$. -/
theorem swapGateMat_mulVec_ket01 : swapGateMat *ᵥ ket01 = ket10 := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [swapGateMat, ket01, ket10, twoQubitTensorState, qubitZero, qubitOne, mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two]

/-- SWAP maps $|10\rangle \mapsto |01\rangle$. -/
theorem swapGateMat_mulVec_ket10 : swapGateMat *ᵥ ket10 = ket01 := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [swapGateMat, ket01, ket10, twoQubitTensorState, qubitZero, qubitOne, mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two]

/-- SWAP leaves $|11\rangle$ invariant: $\mathrm{SWAP}|11\rangle = |11\rangle$. -/
theorem swapGateMat_mulVec_ket11 : swapGateMat *ᵥ ket11 = ket11 := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [swapGateMat, ket11, twoQubitTensorState, qubitOne, mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two]

/-- On any separable two-qubit product state $|A\rangle \otimes |B\rangle$, SWAP exchanges the
tensor factors: $\mathrm{SWAP}(|A\rangle \otimes |B\rangle) = |B\rangle \otimes |A\rangle$. -/
theorem swapGateMat_mulVec_tensor (ψ φ : Fin 2 → ℂ) :
    swapGateMat *ᵥ twoQubitTensorState ψ φ = twoQubitTensorState φ ψ := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [swapGateMat, twoQubitTensorState, mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

/-- The SWAP gate matrix is Hermitian: $\mathrm{SWAP}^\dagger = \mathrm{SWAP}$. -/
theorem swapGateMat_isHermitian : swapGateMat.IsHermitian := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [swapGateMat, conjTranspose_apply]

/-- The SWAP gate matrix is involutory: $\mathrm{SWAP}^2 = I_4$. -/
theorem swapGateMat_mul_self : swapGateMat * swapGateMat = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [swapGateMat, Matrix.mul_apply]

/-- The SWAP gate matrix is unitary: $\mathrm{SWAP} \in \mathrm{U}(4)$. -/
theorem swapGateMat_mem_unitary :
    swapGateMat ∈ unitary (Matrix TwoQubitIdx TwoQubitIdx ℂ) :=
  ⟨by rw [Matrix.star_eq_conjTranspose, swapGateMat_isHermitian.eq, swapGateMat_mul_self],
   by rw [Matrix.star_eq_conjTranspose, swapGateMat_isHermitian.eq, swapGateMat_mul_self]⟩

/-- The SWAP gate matrix has trace $2$. -/
theorem swapGateMat_trace : swapGateMat.trace = 2 := by
  simp only [swapGateMat, Matrix.trace, Matrix.diag, Matrix.of_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

/-! ### 4. Section IV Benchmark Regime, Galerkin Operators, and Jacobian Dimensions -/

/-- Lower uncertainty bound $\alpha_{\min} = 0$ (`ACC2024.tex`, line 302). -/
def paperAlphaMin : ℝ := 0

/-- Upper uncertainty bound $\alpha_{\max} = 2$ (`ACC2024.tex`, line 302). -/
def paperAlphaMax : ℝ := 2

/-- Lower uncertainty bound $\beta_{\min} = 0.8$ (`ACC2024.tex`, line 302). -/
def paperBetaMin : ℝ := 0.8

/-- Upper uncertainty bound $\beta_{\max} = 1.2$ (`ACC2024.tex`, line 302). -/
def paperBetaMax : ℝ := 1.2

/-- Nominal two-qubit Ising coupling constant $J = 0.1$ (`ACC2024.tex`, line 302). -/
def paperCouplingJ : ℝ := 0.1

/-- Total gate duration $T = 1$ (`ACC2024.tex`, line 302). -/
def paperHorizonT : ℝ := 1

/-- Number of uniform piecewise-constant time steps $K = 100$ (`ACC2024.tex`, line 302). -/
def paperNumSteps : ℕ := 100

/-- Maximum Legendre polynomial degree $N_\alpha = 1$ for $\alpha$ (`ACC2024.tex`, line 302). -/
def paperDegAlpha : ℕ := 1

/-- Maximum Legendre polynomial degree $N_\beta = 2$ for $\beta$ (`ACC2024.tex`, line 302). -/
def paperDegBeta : ℕ := 2

/-- Lower control amplitude bound $u_{\min} = -10$ (`ACC2024.tex`, line 302). -/
def paperUMin : ℝ := -10

/-- Upper control amplitude bound $u_{\max} = 10$ (`ACC2024.tex`, line 302). -/
def paperUMax : ℝ := 10

/-- The drift uncertainty interval $[0, 2]$ has midpoint $\overline{\alpha} = 1$ and half-width
$\underline{\alpha} = 1$ (100% uncertainty around nominal $1$). -/
theorem paperAlpha_mid_halfWidth :
    paramMid paperAlphaMin paperAlphaMax = 1 ∧
    paramHalfWidth paperAlphaMin paperAlphaMax = 1 := by
  simp only [paperAlphaMin, paperAlphaMax, paramMid_def, paramHalfWidth_def]
  norm_num

/-- The control-intensity uncertainty interval $[0.8, 1.2]$ has midpoint $\overline{\beta} = 1$
and half-width $\underline{\beta} = 0.2$ (20% uncertainty around nominal $1$). -/
theorem paperBeta_mid_halfWidth :
    paramMid paperBetaMin paperBetaMax = 1 ∧
    paramHalfWidth paperBetaMin paperBetaMax = 0.2 := by
  simp only [paperBetaMin, paperBetaMax, paramMid_def, paramHalfWidth_def]
  norm_num

/-- Real $192 \times 192$ Legendre-Galerkin drift matrix $A(\gamma)$ instantiated on the Section IV
benchmark parameters ($N_\alpha = 1$, $N_\beta = 2$, $\alpha \in [0, 2]$, $J = 0.1$) at
environmental decoherence rate $\gamma$ (`ACC2024.tex`, lines 302 & 338). -/
noncomputable def paperGalerkinDriftMat (γ : ℝ) :
    Matrix
      (GalerkinIdx paperDegAlpha paperDegBeta
        (Sum (TwoQubitIdx × TwoQubitIdx) (TwoQubitIdx × TwoQubitIdx)))
      (GalerkinIdx paperDegAlpha paperDegBeta
        (Sum (TwoQubitIdx × TwoQubitIdx) (TwoQubitIdx × TwoQubitIdx))) ℝ :=
  galerkinDriftMat paperDegAlpha paperDegBeta paperAlphaMin paperAlphaMax
    (trueDriftMat paperCouplingJ γ)

/-- Real $192 \times 192$ Legendre-Galerkin control matrix $B_n^m$ instantiated on the Section IV
benchmark parameters ($N_\alpha = 1$, $N_\beta = 2$, $\beta \in [0.8, 1.2]$) for each control
channel (`ACC2024.tex`, line 302). -/
noncomputable def paperGalerkinCtrlMat :
    ControlChannel →
      Matrix
        (GalerkinIdx paperDegAlpha paperDegBeta
          (Sum (TwoQubitIdx × TwoQubitIdx) (TwoQubitIdx × TwoQubitIdx)))
        (GalerkinIdx paperDegAlpha paperDegBeta
          (Sum (TwoQubitIdx × TwoQubitIdx) (TwoQubitIdx × TwoQubitIdx))) ℝ
  | .u1x => galerkinCtrlMat paperDegAlpha paperDegBeta paperBetaMin paperBetaMax trueCtrlXMat1
  | .u1y => galerkinCtrlMat paperDegAlpha paperDegBeta paperBetaMin paperBetaMax trueCtrlYMat1
  | .u2x => galerkinCtrlMat paperDegAlpha paperDegBeta paperBetaMin paperBetaMax trueCtrlXMat2
  | .u2y => galerkinCtrlMat paperDegAlpha paperDegBeta paperBetaMin paperBetaMax trueCtrlYMat2

/-- $192 \times 400$ approximate GRAPE Jacobian matrix $Q$ instantiated on the Section IV
benchmark system (`ACC2024.tex`, line 302). -/
noncomputable def paperGrapeJacobian (γ : ℝ) (u : DiscreteControl paperNumSteps)
    (x0 : GalerkinIdx paperDegAlpha paperDegBeta
      (Sum (TwoQubitIdx × TwoQubitIdx) (TwoQubitIdx × TwoQubitIdx)) → ℝ) :
    Matrix
      (GalerkinIdx paperDegAlpha paperDegBeta
        (Sum (TwoQubitIdx × TwoQubitIdx) (TwoQubitIdx × TwoQubitIdx)))
      (Fin paperNumSteps × ControlChannel) ℝ :=
  grapeJacobian paperNumSteps (paperHorizonT / (paperNumSteps : ℝ))
    (paperGalerkinDriftMat γ) paperGalerkinCtrlMat u x0

/-- Control admissibility predicate instantiated on the Section IV amplitude bounds $[-10, 10]$
and step duration $\Delta t = T / K = 1 / 100$ (`ACC2024.tex`, line 302). -/
def paperIsAdmissibleControl (duMin duMax : ℝ) (u : DiscreteControl paperNumSteps) : Prop :=
  IsAdmissibleControl paperUMin paperUMax duMin duMax (paperHorizonT / (paperNumSteps : ℝ)) u

/-- Non-vacuity of `paperIsAdmissibleControl`: the identically zero control sequence is
admissible whenever $\Delta u_{\min} \le 0 \le \Delta u_{\max}$. -/
theorem paperIsAdmissibleControl_zero {duMin duMax : ℝ} (hmin : duMin ≤ 0) (hmax : 0 ≤ duMax) :
    paperIsAdmissibleControl duMin duMax (fun _ _ ↦ 0) := by
  rw [paperIsAdmissibleControl, isAdmissibleControl_iff]
  refine ⟨fun _ _ ↦ ?_, fun _ _ _ ↦ ?_⟩
  · simp only [paperUMin, paperUMax]
    constructor <;> norm_num
  · have hdt : 0 ≤ paperHorizonT / (paperNumSteps : ℝ) := by
      simp only [paperHorizonT, paperNumSteps]; norm_num
    simp only [sub_self]
    exact ⟨mul_nonpos_of_nonpos_of_nonneg hmin hdt, mul_nonneg hmax hdt⟩

/-- At zero decoherence ($\gamma = 0$), the $192 \times 192$ benchmark Galerkin drift matrix
`paperGalerkinDriftMat 0` is skew-symmetric. -/
theorem paperGalerkinDriftMat_closed_transpose :
    (paperGalerkinDriftMat 0)ᵀ = -paperGalerkinDriftMat 0 :=
  galerkinDriftMat_zero_decoherence_transpose paperDegAlpha paperDegBeta
    paperAlphaMin paperAlphaMax paperCouplingJ

/-- Each of the four $192 \times 192$ benchmark Galerkin control matrices `paperGalerkinCtrlMat c`
is skew-symmetric. -/
theorem paperGalerkinCtrlMat_transpose (c : ControlChannel) :
    (paperGalerkinCtrlMat c)ᵀ = -paperGalerkinCtrlMat c := by
  cases c with
  | u1x =>
    exact galerkinCtrlMat_transpose_of_skewSymm paperDegAlpha paperDegBeta
      paperBetaMin paperBetaMax trueCtrlXMat1_transpose
  | u1y =>
    exact galerkinCtrlMat_transpose_of_skewSymm paperDegAlpha paperDegBeta
      paperBetaMin paperBetaMax trueCtrlYMat1_transpose
  | u2x =>
    exact galerkinCtrlMat_transpose_of_skewSymm paperDegAlpha paperDegBeta
      paperBetaMin paperBetaMax trueCtrlXMat2_transpose
  | u2y =>
    exact galerkinCtrlMat_transpose_of_skewSymm paperDegAlpha paperDegBeta
      paperBetaMin paperBetaMax trueCtrlYMat2_transpose

/-- Row dimension of `paperGrapeJacobian` (`ACC2024.tex`, line 302):
for $N_\alpha = 1$, $N_\beta = 2$, and two qubits ($2 d^2 = 32$), the Galerkin state space has
$32(N_\alpha + 1)(N_\beta + 1) = 192$ real components. -/
theorem paperGrapeJacobian_row_dim :
    Fintype.card
      (GalerkinIdx paperDegAlpha paperDegBeta
        (Sum (TwoQubitIdx × TwoQubitIdx) (TwoQubitIdx × TwoQubitIdx))) = 192 := by
  rw [card_galerkinIdx]
  simp [paperDegAlpha, paperDegBeta, Fintype.card_prod, Fintype.card_sum]

/-- Column dimension of `paperGrapeJacobian` (`ACC2024.tex`, line 302):
for $K = 100$ time steps and $4$ local control channels ($u_1^x, u_1^y, u_2^x, u_2^y$), the
discrete control space has $4K = 400$ real components, making `paperGrapeJacobian` of size
$192 \times 400$. -/
theorem paperGrapeJacobian_col_dim :
    Fintype.card (Fin paperNumSteps × ControlChannel) = 400 := by
  have hctrl : Fintype.card ControlChannel = 4 := by decide
  rw [Fintype.card_prod, Fintype.card_fin, hctrl]
  rfl

end Papers.arxiv_2410_01161
