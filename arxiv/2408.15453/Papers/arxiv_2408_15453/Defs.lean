module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Novikau, I. Joseph, "Estimating QSVT
   angles for matrix inversion with large condition numbers", arXiv:2408.15453,
   https://arxiv.org/abs/2408.15453, DOI: https://doi.org/10.1016/j.jcp.2025.113767. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for QSVT Angle Estimation (`arXiv:2408.15453`)

Core mathematical objects for I. Novikau and I. Joseph, *Estimating QSVT angles for matrix
inversion with large condition numbers* (`arXiv:2408.15453`, `arXiv:2408.15453`).

## Main definitions

* **SVD, QSVT transform, and condition number (Sec. 2.1, Eqs. 1–2, 6, 8–9):**
  `qsvtTransform`, `minSingVal`, `matrixConditionNumber`, `invDomain`.
* **Regularized inverse target (Sec. 2.1, Eq. 7; Sec. 2.2):**
  `regInvParam`, `regInv`, `etaQSVTDefault`, `normalizedTarget`.
* **QSP `SU(2)` signal processing, phase conversions, and QSVT odd circuit
  (Sec. 2.1 Eqs. 3–4b; Sec. 2.2 Eqs. 15–19):**
  `zRot`, `qspSignal`, `qspUnitary`, `qspPoly`, `phiToAlpha`, `alphaToPhi`, `phiToTheta`,
  `thetaToPhi`, `thetaToAlpha`, `IsSymmetricAngles`, `chebyshevRoot`, `qspLoss`,
  `IsBlockEncoding`, `qsvtReflectorRot`, `qsvtBranchProd`, `qsvtOddCircuit`.
* **Chebyshev expansion and discrete Fourier quadrature (Sec. 2.2, Eqs. 12–13):**
  `chebyshevSeries`, `chebyshevFourierCoeff`.
* **Metaparameter angle-estimation algorithm (Sec. 3, Eqs. 21–30, Table 1):**
  `estNumAnglesRaw`, `estNumAngles`, `maxAbsAngle`, `amplSeries`, `amplLoss`,
  `normalizeAngles`, `numPosAngles`, `numNegAngles`, `envGrid`, `envApprox`, `envLoss`,
  `QSVTMetaParams`, `reconstructNormEnvelope`, `estimateTheta`, `estimatePhi`,
  `estimateAlpha`, `stageIIOpCount`.
* **Numerical-test matrices and 1D stationary EM wave BVP (Sec. 4, Eqs. 31–38):**
  `testMatrixF`, `sinGrid`, `testMatrixSin`, `dielectricPermittivity`, `IsStationaryEMWave`.
-/

public section

namespace Papers.arxiv_2408_15453

open scoped Matrix ComplexConjugate

/-! ### Section 2.1: SVD, QSVT Transformation, and Condition Number -/

/-- The QSVT singular-value matrix transformation `P(A) = U_l · diag(f(s_i)) · U_rᴴ`
associated with singular value factors `U_l, U_r` and singular values `s`
(Sec. 2.1, Eq. (2) `\label{eq:qsvt-definition}`). -/
noncomputable def qsvtTransform {N : ℕ}
    (U_l U_r : Matrix.unitaryGroup (Fin N) ℂ) (s : Fin N → ℝ) (f : ℝ → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (U_l : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun i ↦ f (s i)) *
    (U_r : Matrix (Fin N) (Fin N) ℂ)ᴴ

/-- Equation characterizing `qsvtTransform`. -/
theorem qsvtTransform_eq {N : ℕ}
    (U_l U_r : Matrix.unitaryGroup (Fin N) ℂ) (s : Fin N → ℝ) (f : ℝ → ℂ) :
    qsvtTransform U_l U_r s f =
      (U_l : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun i ↦ f (s i)) *
        (U_r : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
  rfl

/-- The smallest singular value `s_min` of an `N × N` complex matrix `A` (`N > 0`),
defined as the last ordered singular value `Matrix.OrderedSVD.singVal A (N - 1)`
(Sec. 2.1, Eq. (6)). -/
noncomputable def minSingVal {N : ℕ} (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  Matrix.OrderedSVD.singVal A ⟨N - 1, by simp [Nat.sub_lt hN Nat.zero_lt_one]⟩

/-- Equation characterizing `minSingVal`. -/
theorem minSingVal_eq {N : ℕ} (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℂ) :
    minSingVal hN A =
      Matrix.OrderedSVD.singVal A ⟨N - 1, by simp [Nat.sub_lt hN Nat.zero_lt_one]⟩ := by
  rfl

/-- The spectral condition number `ρ_A = s_max / s_min = ‖A‖ / s_min` of a square complex matrix
(Sec. 2.1, Eq. (6) `\label{eq:kappa}`). Returns `0` when `N = 0`. -/
noncomputable def matrixConditionNumber {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  if hN : 0 < N then Matrix.OrderedSVD.spectralOpNorm A / minSingVal hN A else 0

/-- Condition number formula for positive dimension `N > 0`. -/
theorem matrixConditionNumber_of_pos {N : ℕ} (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℂ) :
    matrixConditionNumber A = Matrix.OrderedSVD.spectralOpNorm A / minSingVal hN A := by
  simp [matrixConditionNumber, hN]

/-- The spectral inversion domain `[-1, -κ⁻¹] ∪ [κ⁻¹, 1]` on which `ℱ(s)` approximates `s⁻¹`
(Sec. 2.1, Eq. (8) `\label{eq:interv}`). -/
noncomputable def invDomain (κ : ℝ) : Set ℝ :=
  Set.Icc (-1) (-κ⁻¹) ∪ Set.Icc κ⁻¹ 1

/-- Membership characterization of `invDomain`. -/
theorem mem_invDomain_iff (κ s : ℝ) :
    s ∈ invDomain κ ↔ (-1 ≤ s ∧ s ≤ -κ⁻¹) ∨ (κ⁻¹ ≤ s ∧ s ≤ 1) := by
  rfl

/-! ### Section 2.1–2.2: Regularized Inverse Approximation -/

/-- Parameterized Gaussian-regularized inverse `(1 - exp(-(c · s · κ)²)) / s` with width
parameter `c` (specializes to `regInv` at `c = 5`, Sec. 2.1, Eq. (7)). At `s = 0`, Lean's
division yields `0`, matching the continuous removable-singularity limit `lim_{s → 0} ℱ(s) = 0`. -/
noncomputable def regInvParam (c κ s : ℝ) : ℝ :=
  (1 - Real.exp (-(c * s * κ) ^ 2)) / s

/-- Equation characterizing `regInvParam`. -/
theorem regInvParam_eq (c κ s : ℝ) :
    regInvParam c κ s = (1 - Real.exp (-(c * s * κ) ^ 2)) / s := by
  rfl

/-- The odd regularized inverse approximation `ℱ(s) = (1 - exp(-(5 · s · κ_qsvt)²)) / s`
(Sec. 2.1, Eq. (7) `\label{eq:F}`). -/
noncomputable def regInv (κ s : ℝ) : ℝ :=
  regInvParam 5 κ s

/-- Equation characterizing `regInv`. -/
theorem regInv_eq (κ s : ℝ) :
    regInv κ s = (1 - Real.exp (-(5 * s * κ) ^ 2)) / s := by
  rfl

/-- Default normalization constant `η_qsvt = 0.125 = 1/8` used in the paper
(Sec. 2.1, `main.tex:277`). -/
noncomputable def etaQSVTDefault : ℝ := 1 / 8

/-- Equation characterizing `etaQSVTDefault`. -/
theorem etaQSVTDefault_eq : etaQSVTDefault = 1 / 8 := by
  rfl

/-- Normalized target function `F(s) = η_qsvt · ℱ(s) / κ_qsvt` for QSVT angle optimization
(Sec. 2.2, `main.tex:285`, Eq. (18)). -/
noncomputable def normalizedTarget (η κ s : ℝ) : ℝ :=
  η * regInv κ s / κ

/-- Equation characterizing `normalizedTarget`. -/
theorem normalizedTarget_eq (η κ s : ℝ) :
    normalizedTarget η κ s = η * regInv κ s / κ := by
  rfl

/-! ### Section 2.1–2.2: QSP `SU(2)` Operators, Phase Conversions, and QSVT Circuit -/

/-- Single-qubit Pauli-`Z` phase rotation `exp(i α Z) = diag(e^{i α}, e^{-i α})` on `Fin 2`
(Sec. 2.2, Eq. (15a)). -/
noncomputable def zRot (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.exp (Complex.I * α), Complex.exp (-(Complex.I * α))]

/-- Diagonal `(0, 0)` entry of `zRot`. -/
@[simp]
theorem zRot_apply_zero_zero (α : ℝ) :
    zRot α 0 0 = Complex.exp (Complex.I * α) := by
  simp [zRot]

/-- Off-diagonal `(0, 1)` entry of `zRot`. -/
@[simp]
theorem zRot_apply_zero_one (α : ℝ) : zRot α 0 1 = 0 := by
  simp [zRot]

/-- Off-diagonal `(1, 0)` entry of `zRot`. -/
@[simp]
theorem zRot_apply_one_zero (α : ℝ) : zRot α 1 0 = 0 := by
  simp [zRot]

/-- Diagonal `(1, 1)` entry of `zRot`. -/
@[simp]
theorem zRot_apply_one_one (α : ℝ) :
    zRot α 1 1 = Complex.exp (-(Complex.I * α)) := by
  simp [zRot]

/-- The QSP signal operator `W(s) = [[s, i √(1 - s²)], [i √(1 - s²), s]]`
(Sec. 2.2, Eq. (15b) `\label{eq:qsvt-comp}`). -/
noncomputable def qspSignal (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = j then (s : ℂ) else Complex.I * (Real.sqrt (1 - s ^ 2) : ℂ)

/-- Diagonal `(0, 0)` entry of `qspSignal`. -/
@[simp]
theorem qspSignal_apply_zero_zero (s : ℝ) : qspSignal s 0 0 = (s : ℂ) := by
  simp [qspSignal]

/-- Off-diagonal `(0, 1)` entry of `qspSignal`. -/
@[simp]
theorem qspSignal_apply_zero_one (s : ℝ) :
    qspSignal s 0 1 = Complex.I * (Real.sqrt (1 - s ^ 2) : ℂ) := by
  simp [qspSignal]

/-- Off-diagonal `(1, 0)` entry of `qspSignal`. -/
@[simp]
theorem qspSignal_apply_one_zero (s : ℝ) :
    qspSignal s 1 0 = Complex.I * (Real.sqrt (1 - s ^ 2) : ℂ) := by
  simp [qspSignal]

/-- Diagonal `(1, 1)` entry of `qspSignal`. -/
@[simp]
theorem qspSignal_apply_one_one (s : ℝ) : qspSignal s 1 1 = (s : ℂ) := by
  simp [qspSignal]

/-- The `SU(2)` QSP unitary sequence `U[α](s) = e^{i α_0 Z} ∏_{l=1}^{n} (W(s) e^{i α_l Z})`
for `N_a = n + 1` phase angles `α : Fin (n + 1) → ℝ`
(Sec. 2.2, Eq. (15a) `\label{eq:qsvt-comp}`). -/
noncomputable def qspUnitary : {n : ℕ} → (Fin (n + 1) → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℂ
  | 0, α, _ => zRot (α 0)
  | _ + 1, α, s =>
      qspUnitary (Fin.init α) s * (qspSignal s * zRot (α (Fin.last _)))

/-- Base equation (`n = 0`, single angle `α_0`) for `qspUnitary`. -/
@[simp]
theorem qspUnitary_zero (α : Fin 1 → ℝ) (s : ℝ) :
    qspUnitary α s = zRot (α 0) := by
  rfl

/-- Recursive step equation for `qspUnitary`. -/
@[simp]
theorem qspUnitary_succ {n : ℕ} (α : Fin (n + 2) → ℝ) (s : ℝ) :
    qspUnitary α s =
      qspUnitary (Fin.init α) s * (qspSignal s * zRot (α (Fin.last (n + 1)))) := by
  rfl

/-- The real QSP polynomial `P[α](s) = Re(U_{00}[α](s))`
(Sec. 2.2, Eq. (15c) `\label{eq:qsvt-comp}`). -/
noncomputable def qspPoly {n : ℕ} (α : Fin (n + 1) → ℝ) (s : ℝ) : ℝ :=
  (qspUnitary α s 0 0).re

/-- Equation characterizing `qspPoly`. -/
theorem qspPoly_eq_re {n : ℕ} (α : Fin (n + 1) → ℝ) (s : ℝ) :
    qspPoly α s = (qspUnitary α s 0 0).re := by
  rfl

/-- Conversion from QSVT phase angles `φ` to QSP angles `α`:
`α_j = φ_j - π/4` at endpoints `j = 0, N_a - 1` and `α_j = φ_j - π/2` for interior indices
(Sec. 2.2, Eq. (16) `\label{eq:alpha}`). -/
noncomputable def phiToAlpha {n : ℕ} (φ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  if j = 0 ∨ j = Fin.last n then φ j - Real.pi / 4 else φ j - Real.pi / 2

/-- Inverse conversion from QSP angles `α` to QSVT angles `φ` (inverse of Eq. (16)). -/
noncomputable def alphaToPhi {n : ℕ} (α : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  if j = 0 ∨ j = Fin.last n then α j + Real.pi / 4 else α j + Real.pi / 2

/-- Equation characterizing `phiToAlpha`. -/
theorem phiToAlpha_eq {n : ℕ} (φ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    phiToAlpha φ j =
      if j = 0 ∨ j = Fin.last n then φ j - Real.pi / 4 else φ j - Real.pi / 2 := by
  rfl

/-- Equation characterizing `alphaToPhi`. -/
theorem alphaToPhi_eq {n : ℕ} (α : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    alphaToPhi α j =
      if j = 0 ∨ j = Fin.last n then α j + Real.pi / 4 else α j + Real.pi / 2 := by
  rfl

/-- Shifted QSVT angles `θ_j = φ_j - π/2` (Sec. 2.2, Eq. (19) `\label{eq:theta}`). -/
noncomputable def phiToTheta {N_a : ℕ} (φ : Fin N_a → ℝ) (j : Fin N_a) : ℝ :=
  φ j - Real.pi / 2

/-- Inverse shift `φ_j = θ_j + π/2` (inverse of Eq. (19)). -/
noncomputable def thetaToPhi {N_a : ℕ} (θ : Fin N_a → ℝ) (j : Fin N_a) : ℝ :=
  θ j + Real.pi / 2

/-- Direct conversion from shifted angles `θ` to QSP angles `α`:
`α_j = θ_j + π/4` at endpoints and `α_j = θ_j` in the interior. -/
noncomputable def thetaToAlpha {n : ℕ} (θ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  phiToAlpha (thetaToPhi θ) j

/-- Equation characterizing `phiToTheta`. -/
theorem phiToTheta_eq {N_a : ℕ} (φ : Fin N_a → ℝ) (j : Fin N_a) :
    phiToTheta φ j = φ j - Real.pi / 2 := by
  rfl

/-- Equation characterizing `thetaToPhi`. -/
theorem thetaToPhi_eq {N_a : ℕ} (θ : Fin N_a → ℝ) (j : Fin N_a) :
    thetaToPhi θ j = θ j + Real.pi / 2 := by
  rfl

/-- Equation characterizing `thetaToAlpha`. -/
theorem thetaToAlpha_eq {n : ℕ} (θ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    thetaToAlpha θ j =
      if j = 0 ∨ j = Fin.last n then θ j + Real.pi / 4 else θ j := by
  unfold thetaToAlpha phiToAlpha thetaToPhi
  split_ifs <;> ring

/-- Inversion symmetry `φ_j = φ_{N_a - 1 - j}` of QSVT/QSP angle sequences
(Sec. 2.2, `main.tex:326`). -/
def IsSymmetricAngles {N_a : ℕ} (φ : Fin N_a → ℝ) : Prop :=
  ∀ j : Fin N_a, φ j = φ j.rev

/-- Characterization of `IsSymmetricAngles`. -/
theorem isSymmetricAngles_iff {N_a : ℕ} (φ : Fin N_a → ℝ) :
    IsSymmetricAngles φ ↔ ∀ j : Fin N_a, φ j = φ j.rev := by
  rfl

/-- The `k`-th root `cos((2k + 1)π / (2d))` of the degree-`d` Chebyshev polynomial `T_d`
(used in the QSP minimization loss Eq. (17)). -/
noncomputable def chebyshevRoot (d k : ℕ) : ℝ :=
  Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * (d : ℝ)))

/-- Equation characterizing `chebyshevRoot`. -/
theorem chebyshevRoot_eq (d k : ℕ) :
    chebyshevRoot d k = Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * (d : ℝ))) := by
  rfl

/-- The QSP optimization loss `L(α) = ∑_{k=0}^{N_a/2 - 1} |P[α](x_k^Ch) - F̄(x_k^Ch)|²`
for an even number of angles `N_a = 2m + 2` (Sec. 2.2, Eq. (17) `\label{eq:loss-function}`). -/
noncomputable def qspLoss {m : ℕ} (α : Fin (2 * m + 2) → ℝ) (Fbar : ℝ → ℝ) : ℝ :=
  ∑ k : Fin (m + 1),
    (qspPoly α (chebyshevRoot (2 * m + 2) k) - Fbar (chebyshevRoot (2 * m + 2) k)) ^ 2

/-- Equation characterizing `qspLoss`. -/
theorem qspLoss_eq {m : ℕ} (α : Fin (2 * m + 2) → ℝ) (Fbar : ℝ → ℝ) :
    qspLoss α Fbar =
      ∑ k : Fin (m + 1),
        (qspPoly α (chebyshevRoot (2 * m + 2) k) - Fbar (chebyshevRoot (2 * m + 2) k)) ^ 2 := by
  rfl

/-- A unitary matrix `U_A` on `anc × Fin N` block-encodes `A : Matrix (Fin N) (Fin N) ℂ` in
ancilla sector `a0` iff `U_A` is unitary and `⟨a0| U_A |a0⟩ = A`
(Sec. 2.1, Eq. (4b) `\label{eq:UA}`). -/
def IsBlockEncoding {anc : Type*} [Fintype anc] [DecidableEq anc] {N : ℕ}
    (a0 : anc) (U_A : Matrix (anc × Fin N) (anc × Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  U_A ∈ Matrix.unitaryGroup (anc × Fin N) ℂ ∧
    ∀ i j : Fin N, U_A (a0, i) (a0, j) = A i j

/-- Characterization of `IsBlockEncoding`. -/
theorem isBlockEncoding_iff {anc : Type*} [Fintype anc] [DecidableEq anc] {N : ℕ}
    (a0 : anc) (U_A : Matrix (anc × Fin N) (anc × Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    IsBlockEncoding a0 U_A A ↔
      U_A ∈ Matrix.unitaryGroup (anc × Fin N) ℂ ∧
        ∀ i j : Fin N, U_A (a0, i) (a0, j) = A i j := by
  rfl

/-- The block-encoding projector-controlled phase rotation `exp(i φ Z_Π)` acting as `e^{i φ}` on
ancilla state `a0` and `e^{-i φ}` on all nonzero ancilla states
(Sec. 2.1, `main.tex:220-222`). -/
noncomputable def qsvtReflectorRot {anc : Type*} [DecidableEq anc] {N : ℕ}
    (a0 : anc) (φ : ℝ) : Matrix (anc × Fin N) (anc × Fin N) ℂ :=
  Matrix.diagonal fun p : anc × Fin N ↦
    if p.1 = a0 then Complex.exp (Complex.I * φ) else Complex.exp (-(Complex.I * φ))

/-- Equation characterizing `qsvtReflectorRot`. -/
theorem qsvtReflectorRot_eq {anc : Type*} [DecidableEq anc] {N : ℕ}
    (a0 : anc) (φ : ℝ) :
    qsvtReflectorRot (N := N) a0 φ =
      Matrix.diagonal fun p : anc × Fin N ↦
        if p.1 = a0 then Complex.exp (Complex.I * φ) else Complex.exp (-(Complex.I * φ)) := by
  rfl

/-- Single QSVT odd-circuit branch product
`e^{i φ_0 Z_Π} U_A e^{i φ_1 Z_Π} ∏_{k=1}^{m} (U_Aᴴ e^{i φ_{2k} Z_Π} U_A e^{i φ_{2k+1} Z_Π})`
for odd degree `N_c = 2m + 1` (`N_a = 2m + 2`) (Sec. 2.1, Eqs. (3)–(4a)). -/
noncomputable def qsvtBranchProd {anc : Type*} [Fintype anc] [DecidableEq anc] {N : ℕ}
    (a0 : anc) (U_A : Matrix (anc × Fin N) (anc × Fin N) ℂ) :
    {m : ℕ} → (Fin (2 * m + 2) → ℝ) → Matrix (anc × Fin N) (anc × Fin N) ℂ
  | 0, φ => qsvtReflectorRot a0 (φ 0) * U_A * qsvtReflectorRot a0 (φ 1)
  | m + 1, φ =>
      qsvtBranchProd a0 U_A (fun j : Fin (2 * m + 2) ↦ φ ⟨j.1, by omega⟩) *
        (U_Aᴴ * qsvtReflectorRot a0 (φ ⟨2 * m + 2, by omega⟩) *
          U_A * qsvtReflectorRot a0 (φ ⟨2 * m + 3, by omega⟩))

/-- Base equation (`m = 0`, `N_c = 1`) for `qsvtBranchProd`. -/
@[simp]
theorem qsvtBranchProd_zero {anc : Type*} [Fintype anc] [DecidableEq anc] {N : ℕ}
    (a0 : anc) (U_A : Matrix (anc × Fin N) (anc × Fin N) ℂ) (φ : Fin (2 * 0 + 2) → ℝ) :
    qsvtBranchProd a0 U_A φ = qsvtReflectorRot a0 (φ 0) * U_A * qsvtReflectorRot a0 (φ 1) := by
  rfl

/-- Recursive step equation (`m + 1`) for `qsvtBranchProd`. -/
@[simp]
theorem qsvtBranchProd_succ {anc : Type*} [Fintype anc] [DecidableEq anc] {N m : ℕ}
    (a0 : anc) (U_A : Matrix (anc × Fin N) (anc × Fin N) ℂ)
    (φ : Fin (2 * (m + 1) + 2) → ℝ) :
    qsvtBranchProd a0 U_A φ =
      qsvtBranchProd a0 U_A (fun j : Fin (2 * m + 2) ↦ φ ⟨j.1, by omega⟩) *
        (U_Aᴴ * qsvtReflectorRot a0 (φ ⟨2 * m + 2, by omega⟩) *
          U_A * qsvtReflectorRot a0 (φ ⟨2 * m + 3, by omega⟩)) := by
  rfl

/-- The full QSVT odd-polynomial circuit `P[φ](A)` projected onto `⟨+|_q ⟨0|_be (···) |+⟩_q |0⟩_be`
using the signal qubit `q : Bool` with `Cslib.Quantum.pauliZ` and controlled rotations
`φ` on `|0⟩_q` and `-φ` on `|1⟩_q` (Sec. 2.1, Eq. (3) `\label{eq:qsvt-odd}`). -/
noncomputable def qsvtOddCircuit {anc : Type*} [Fintype anc] [DecidableEq anc] {N m : ℕ}
    (a0 : anc) (U_A : Matrix (anc × Fin N) (anc × Fin N) ℂ) (φ : Fin (2 * m + 2) → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j : Fin N ↦
    (1 / 2 : ℂ) * ∑ b : Bool,
      Cslib.Quantum.pauliZ b b *
        (qsvtBranchProd a0 U_A (fun k ↦ if b then -φ k else φ k) (a0, i) (a0, j))

/-- Entrywise expansion of `qsvtOddCircuit` as the LCU half-difference of the `+φ` and `-φ`
branches. -/
theorem qsvtOddCircuit_apply {anc : Type*} [Fintype anc] [DecidableEq anc] {N m : ℕ}
    (a0 : anc) (U_A : Matrix (anc × Fin N) (anc × Fin N) ℂ) (φ : Fin (2 * m + 2) → ℝ)
    (i j : Fin N) :
    qsvtOddCircuit a0 U_A φ i j =
      (1 / 2 : ℂ) *
        (qsvtBranchProd a0 U_A φ (a0, i) (a0, j) -
          qsvtBranchProd a0 U_A (fun k ↦ -φ k) (a0, i) (a0, j)) := by
  unfold qsvtOddCircuit
  simp only [Matrix.of_apply, Fintype.sum_bool, Cslib.Quantum.pauliZ_apply, ↓reduceIte,
    Bool.false_eq_true]
  ring

/-! ### Section 2.2: Chebyshev Series and Discrete Fourier Quadrature -/

/-- Truncated Chebyshev polynomial expansion `F̄(s) = ∑_{k=0}^{N_c} c_k T_k(s)`
(Sec. 2.2, Eq. (12a) `\label{eq:series-Tk}`). -/
noncomputable def chebyshevSeries (N_c : ℕ) (c : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N_c + 1), c k * (Polynomial.Chebyshev.T ℝ k).eval s

/-- Equation characterizing `chebyshevSeries`. -/
theorem chebyshevSeries_eq (N_c : ℕ) (c : ℕ → ℝ) (s : ℝ) :
    chebyshevSeries N_c c s =
      ∑ k ∈ Finset.range (N_c + 1), c k * (Polynomial.Chebyshev.T ℝ k).eval s := by
  rfl

/-- Discrete Fourier–Chebyshev quadrature coefficient formula
`c_k ≈ ((2 - δ_{k0}) / (2 N_q)) (-1)^k ∑_{j=0}^{2 N_q - 1} F(-cos(j π / N_q)) e^{i k j π / N_q}`
(Sec. 2.2, Eq. (13) `\label{eq:fourier-ck}`). -/
noncomputable def chebyshevFourierCoeff (N_q k : ℕ) (F : ℝ → ℝ) : ℂ :=
  ((((2 - if k = 0 then (1 : ℝ) else 0) / (2 * (N_q : ℝ))) * (-1 : ℝ) ^ k : ℝ) : ℂ) *
    ∑ j ∈ Finset.range (2 * N_q),
      (F (-Real.cos ((j : ℝ) * Real.pi / (N_q : ℝ))) : ℂ) *
        Complex.exp (Complex.I * ((k : ℝ) * (j : ℝ) * Real.pi / (N_q : ℝ)))

/-- Equation characterizing `chebyshevFourierCoeff`. -/
theorem chebyshevFourierCoeff_eq (N_q k : ℕ) (F : ℝ → ℝ) :
    chebyshevFourierCoeff N_q k F =
      ((((2 - if k = 0 then (1 : ℝ) else 0) / (2 * (N_q : ℝ))) * (-1 : ℝ) ^ k : ℝ) : ℂ) *
        ∑ j ∈ Finset.range (2 * N_q),
          (F (-Real.cos ((j : ℝ) * Real.pi / (N_q : ℝ))) : ℂ) *
            Complex.exp (Complex.I * ((k : ℝ) * (j : ℝ) * Real.pi / (N_q : ℝ))) := by
  rfl

/-! ### Section 3: QSVT Angle Estimation Algorithm -/

/-- Unrounded linear angle-count estimate `N_{a,0} = ⌊N_{a,ref} · κ_0 / κ_ref⌋`
(Sec. 3, Eq. (22a) `\label{eq:Na-est}`). -/
noncomputable def estNumAnglesRaw (N_ref : ℕ) (κ_0 κ_ref : ℝ) : ℕ :=
  ⌊(N_ref : ℝ) * κ_0 / κ_ref⌋₊

/-- Parity-adjusted even angle-count estimate `N_a = N_{a,0} + (N_{a,0} mod 2)`
(Sec. 3, Eq. (22b) `\label{eq:Na-parity-condition}`). -/
noncomputable def estNumAngles (N_ref : ℕ) (κ_0 κ_ref : ℝ) : ℕ :=
  let n := estNumAnglesRaw N_ref κ_0 κ_ref
  n + n % 2

/-- Equation characterizing `estNumAnglesRaw`. -/
theorem estNumAnglesRaw_eq (N_ref : ℕ) (κ_0 κ_ref : ℝ) :
    estNumAnglesRaw N_ref κ_0 κ_ref = ⌊(N_ref : ℝ) * κ_0 / κ_ref⌋₊ := by
  rfl

/-- Equation characterizing `estNumAngles`. -/
theorem estNumAngles_eq (N_ref : ℕ) (κ_0 κ_ref : ℝ) :
    estNumAngles N_ref κ_0 κ_ref =
      estNumAnglesRaw N_ref κ_0 κ_ref + estNumAnglesRaw N_ref κ_0 κ_ref % 2 := by
  rfl

/-- Maximum absolute shifted angle `θ_max = max_j |θ_j|` (Sec. 3, Eq. (21)).
Returns `0` when `N_a = 0`. -/
noncomputable def maxAbsAngle {N_a : ℕ} (θ : Fin N_a → ℝ) : ℝ :=
  if h : 0 < N_a then
    (Finset.univ.image fun j : Fin N_a ↦ |θ j|).max'
      ⟨|θ ⟨0, h⟩|, Finset.mem_image.mpr ⟨⟨0, h⟩, Finset.mem_univ _, rfl⟩⟩
  else 0

/-- Formula for `maxAbsAngle` when `0 < N_a`. -/
theorem maxAbsAngle_of_pos {N_a : ℕ} (h : 0 < N_a) (θ : Fin N_a → ℝ) :
    maxAbsAngle θ =
      (Finset.univ.image fun j : Fin N_a ↦ |θ j|).max'
        ⟨|θ ⟨0, h⟩|, Finset.mem_image.mpr ⟨⟨0, h⟩, Finset.mem_univ _, rfl⟩⟩ := by
  simp [maxAbsAngle, h]

/-- Formula for `maxAbsAngle` when `N_a = 0`. -/
theorem maxAbsAngle_zero (θ : Fin 0 → ℝ) : maxAbsAngle θ = 0 := by
  simp [maxAbsAngle]

/-- Inverse-power amplitude series `Θ_max(κ) = ∑_{l=0}^{N_ampl - 1} c_{ampl,l} / κ^l`
(Sec. 3, Eq. (23) `\label{eq:series-ampl}`). -/
noncomputable def amplSeries (N_ampl : ℕ) (c : ℕ → ℝ) (κ : ℝ) : ℝ :=
  ∑ l ∈ Finset.range N_ampl, c l / κ ^ l

/-- Equation characterizing `amplSeries`. -/
theorem amplSeries_eq (N_ampl : ℕ) (c : ℕ → ℝ) (κ : ℝ) :
    amplSeries N_ampl c κ = ∑ l ∈ Finset.range N_ampl, c l / κ ^ l := by
  rfl

/-- Least-squares loss `L_ampl(c) = ∑_{j=0}^{N_ref - 1} |Θ_max(κ_{ref,j}) - θ_max(κ_{ref,j})|²`
for amplitude metaparameters (Sec. 3, Eq. (24) `\label{eq:L-ampl}`). -/
noncomputable def amplLoss {N_ref : ℕ} (N_ampl : ℕ) (κ_refs θ_maxs : Fin N_ref → ℝ)
    (c : ℕ → ℝ) : ℝ :=
  ∑ j : Fin N_ref, (amplSeries N_ampl c (κ_refs j) - θ_maxs j) ^ 2

/-- Equation characterizing `amplLoss`. -/
theorem amplLoss_eq {N_ref : ℕ} (N_ampl : ℕ) (κ_refs θ_maxs : Fin N_ref → ℝ) (c : ℕ → ℝ) :
    amplLoss N_ampl κ_refs θ_maxs c =
      ∑ j : Fin N_ref, (amplSeries N_ampl c (κ_refs j) - θ_maxs j) ^ 2 := by
  rfl

/-- Normalized shifted angles `θ̃_j = θ_j / θ_max` (Sec. 3, Eq. (25) `\label{eq:norm-angles}`). -/
noncomputable def normalizeAngles {N_a : ℕ} (θ : Fin N_a → ℝ) (j : Fin N_a) : ℝ :=
  θ j / maxAbsAngle θ

/-- Equation characterizing `normalizeAngles`. -/
theorem normalizeAngles_eq {N_a : ℕ} (θ : Fin N_a → ℝ) (j : Fin N_a) :
    normalizeAngles θ j = θ j / maxAbsAngle θ := by
  rfl

/-- Number of positive half-angles `N_pos = ⌊N_a / 4⌋`
(Sec. 3, Eq. (26a) `\label{eq:Npos-Nneg}`). -/
def numPosAngles (N_a : ℕ) : ℕ := N_a / 4

/-- Number of negative half-angles `N_neg = N_a / 2 - ⌊N_a / 4⌋`
(Sec. 3, Eq. (26b) `\label{eq:Npos-Nneg}`). -/
def numNegAngles (N_a : ℕ) : ℕ := N_a / 2 - N_a / 4

/-- Equation characterizing `numPosAngles`. -/
theorem numPosAngles_eq (N_a : ℕ) : numPosAngles N_a = N_a / 4 := by
  rfl

/-- Equation characterizing `numNegAngles`. -/
theorem numNegAngles_eq (N_a : ℕ) : numNegAngles N_a = N_a / 2 - N_a / 4 := by
  rfl

/-- Uniform envelope grid node `r_j = j / (M - 1)` on `[0, 1]`
(Sec. 3, Eq. (27) `\label{eq:G-pos}`). -/
noncomputable def envGrid (M j : ℕ) : ℝ :=
  (j : ℝ) / ((M - 1 : ℕ) : ℝ)

/-- Equation characterizing `envGrid`. -/
theorem envGrid_eq (M j : ℕ) : envGrid M j = (j : ℝ) / ((M - 1 : ℕ) : ℝ) := by
  rfl

/-- Even-degree cosine/Chebyshev envelope approximation
`Ḡ(r) = ∑_{l=0}^{N_sh - 1} c_{sh,l} cos(2 l arccos(r))`
(Sec. 3, Eq. (28) `\label{eq:series-env-pos}`). -/
noncomputable def envApprox (N_sh : ℕ) (c : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑ l ∈ Finset.range N_sh, c l * Real.cos (2 * (l : ℝ) * Real.arccos r)

/-- Equation characterizing `envApprox`. -/
theorem envApprox_eq (N_sh : ℕ) (c : ℕ → ℝ) (r : ℝ) :
    envApprox N_sh c r =
      ∑ l ∈ Finset.range N_sh, c l * Real.cos (2 * (l : ℝ) * Real.arccos r) := by
  rfl

/-- Least-squares loss `L_sh(c) = ∑_{j=0}^{M-1} |Ḡ(r_j) - G(r_j)|²` for envelope metaparameters
(Sec. 3, Eq. (29) `\label{eq:L-sh}`). -/
noncomputable def envLoss (M N_sh : ℕ) (G : ℕ → ℝ) (c : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range M, (envApprox N_sh c (envGrid M j) - G j) ^ 2

/-- Equation characterizing `envLoss`. -/
theorem envLoss_eq (M N_sh : ℕ) (G : ℕ → ℝ) (c : ℕ → ℝ) :
    envLoss M N_sh G c =
      ∑ j ∈ Finset.range M, (envApprox N_sh c (envGrid M j) - G j) ^ 2 := by
  rfl

/-- Metaparameter tuple learned in Stage I of Table 1 and consumed by Stage II to estimate
QSVT angles for an arbitrary target `κ_0` (Sec. 3, `main.tex:487`, Table 1). -/
@[ext]
structure QSVTMetaParams where
  /-- Number of amplitude inverse-power terms `N_ampl` (paper default: `5`). -/
  nAmpl : ℕ
  /-- Number of even-Chebyshev envelope terms `N_sh` (paper default: `20`). -/
  nSh : ℕ
  /-- Reference condition-number parameter `κ_ref` (paper default: `650`). -/
  kappaRef : ℝ
  /-- Number of high-precision reference angles `N_{a,ref}` at `κ_ref`. -/
  nAnglesRef : ℕ
  /-- Amplitude metaparameters `c_{ampl,l}` (`0 ≤ l < nAmpl`). -/
  cAmpl : ℕ → ℝ
  /-- Positive-envelope metaparameters `c^{pos}_{sh,l}` (`0 ≤ l < nSh`). -/
  cShPos : ℕ → ℝ
  /-- Negative-envelope metaparameters `c^{neg}_{sh,l}` (`0 ≤ l < nSh`). -/
  cShNeg : ℕ → ℝ

/-- Total metaparameter count `N_ampl + 2 N_sh + 2` (Sec. 3, `main.tex:487`). -/
def QSVTMetaParams.metaParamCount (p : QSVTMetaParams) : ℕ :=
  p.nAmpl + 2 * p.nSh + 2

/-- Equation characterizing `QSVTMetaParams.metaParamCount`. -/
theorem QSVTMetaParams.metaParamCount_eq (p : QSVTMetaParams) :
    p.metaParamCount = p.nAmpl + 2 * p.nSh + 2 := by
  rfl

/-- Mirror-symmetric reconstructed normalized envelope `θ̃̄_j` of even length `N_a` from
`QSVTMetaParams` (Sec. 3, Table 1 Step II.3, `main.tex:489-491`). The first half interleaves
the positive and negative envelopes ending on the negative center angle (`j = N_a / 2 - 1`),
and the second half is its exact mirror reflection (`j ↦ N_a - 1 - j`). -/
noncomputable def reconstructNormEnvelope (p : QSVTMetaParams) (N_a : ℕ)
    (j : Fin N_a) : ℝ :=
  let m := min j.1 (N_a - 1 - j.1)
  let d := (N_a / 2 - 1) - m
  if d % 2 = 0 then
    envApprox p.nSh p.cShNeg (envGrid (numNegAngles N_a) (numNegAngles N_a - 1 - d / 2))
  else
    envApprox p.nSh p.cShPos (envGrid (numPosAngles N_a) (numPosAngles N_a - 1 - d / 2))

/-- Equation characterizing `reconstructNormEnvelope`. -/
theorem reconstructNormEnvelope_eq (p : QSVTMetaParams) (N_a : ℕ) (j : Fin N_a) :
    reconstructNormEnvelope p N_a j =
      let m := min j.1 (N_a - 1 - j.1)
      let d := (N_a / 2 - 1) - m
      if d % 2 = 0 then
        envApprox p.nSh p.cShNeg (envGrid (numNegAngles N_a) (numNegAngles N_a - 1 - d / 2))
      else
        envApprox p.nSh p.cShPos (envGrid (numPosAngles N_a) (numPosAngles N_a - 1 - d / 2)) := by
  rfl

/-- Estimated shifted QSVT angles `θ̄ = Θ_max(κ_0) · θ̃̄` (Sec. 3, Eq. (30) `\label{eq:est-theta}`,
Table 1 Steps II.2–II.5). -/
noncomputable def estimateTheta (p : QSVTMetaParams) (κ_0 : ℝ)
    (j : Fin (estNumAngles p.nAnglesRef κ_0 p.kappaRef)) : ℝ :=
  amplSeries p.nAmpl p.cAmpl κ_0 *
    reconstructNormEnvelope p (estNumAngles p.nAnglesRef κ_0 p.kappaRef) j

/-- Equation characterizing `estimateTheta`. -/
theorem estimateTheta_eq (p : QSVTMetaParams) (κ_0 : ℝ)
    (j : Fin (estNumAngles p.nAnglesRef κ_0 p.kappaRef)) :
    estimateTheta p κ_0 j =
      amplSeries p.nAmpl p.cAmpl κ_0 *
        reconstructNormEnvelope p (estNumAngles p.nAnglesRef κ_0 p.kappaRef) j := by
  rfl

/-- Estimated QSVT angles `φ̄ = θ̄ + π/2` (Sec. 3, Table 1 Step II.5, Eq. (19)). -/
noncomputable def estimatePhi (p : QSVTMetaParams) (κ_0 : ℝ)
    (j : Fin (estNumAngles p.nAnglesRef κ_0 p.kappaRef)) : ℝ :=
  thetaToPhi (estimateTheta p κ_0) j

/-- Equation characterizing `estimatePhi`. -/
theorem estimatePhi_eq (p : QSVTMetaParams) (κ_0 : ℝ)
    (j : Fin (estNumAngles p.nAnglesRef κ_0 p.kappaRef)) :
    estimatePhi p κ_0 j = estimateTheta p κ_0 j + Real.pi / 2 := by
  rfl

/-- Estimated QSP angles `ᾱ` derived from `θ̄` via Eq. (16) and Eq. (19) when the estimated
angle count is positive (`N_a = n + 1`). -/
noncomputable def estimateAlpha (p : QSVTMetaParams) (κ_0 : ℝ)
    {n : ℕ} (h : estNumAngles p.nAnglesRef κ_0 p.kappaRef = n + 1)
    (j : Fin (n + 1)) : ℝ :=
  thetaToAlpha (fun i : Fin (n + 1) ↦ estimateTheta p κ_0 (Fin.cast h.symm i)) j

/-- Equation characterizing `estimateAlpha`. -/
theorem estimateAlpha_eq (p : QSVTMetaParams) (κ_0 : ℝ)
    {n : ℕ} (h : estNumAngles p.nAnglesRef κ_0 p.kappaRef = n + 1)
    (j : Fin (n + 1)) :
    estimateAlpha p κ_0 h j =
      thetaToAlpha (fun i : Fin (n + 1) ↦ estimateTheta p κ_0 (Fin.cast h.symm i)) j := by
  rfl

/-- Exact operation-count model for Stage II (Table 1, Steps II.2–II.5): evaluating `N_pos` and
`N_neg` Chebyshev sums of length `N_sh`, mirroring to length `N_a`, evaluating `Θ_max(κ_0)`
of length `N_ampl`, and scaling + shifting `N_a` angles. -/
noncomputable def stageIIOpCount (p : QSVTMetaParams) (κ_0 : ℝ) : ℕ :=
  let N_a := estNumAngles p.nAnglesRef κ_0 p.kappaRef
  (numPosAngles N_a + numNegAngles N_a) * p.nSh + p.nAmpl + 2 * N_a

/-- Equation characterizing `stageIIOpCount`. -/
theorem stageIIOpCount_eq (p : QSVTMetaParams) (κ_0 : ℝ) :
    stageIIOpCount p κ_0 =
      (numPosAngles (estNumAngles p.nAnglesRef κ_0 p.kappaRef) +
        numNegAngles (estNumAngles p.nAnglesRef κ_0 p.kappaRef)) * p.nSh +
      p.nAmpl + 2 * estNumAngles p.nAnglesRef κ_0 p.kappaRef := by
  rfl

/-! ### Section 4: Numerical-Test Matrices and 1D Stationary EM Wave BVP -/

/-- Diagonal test matrix `A_ℱ = (η_A / κ_qsvt) · diag(ℱ(x_0), …, ℱ(x_{N_x - 1}))`
(Sec. 4.1, Eq. (31) `\label{eq:A-inv-F}`). -/
noncomputable def testMatrixF {N_x : ℕ} (η_A κ : ℝ) (x : Fin N_x → ℝ) :
    Matrix (Fin N_x) (Fin N_x) ℂ :=
  Matrix.diagonal fun k ↦ ((η_A / κ * regInv κ (x k) : ℝ) : ℂ)

/-- Equation characterizing `testMatrixF`. -/
theorem testMatrixF_eq {N_x : ℕ} (η_A κ : ℝ) (x : Fin N_x → ℝ) :
    testMatrixF η_A κ x =
      Matrix.diagonal fun k ↦ ((η_A / κ * regInv κ (x k) : ℝ) : ℂ) := by
  rfl

/-- Uniform sine-test grid `ξ_k = -ξ_max + 2 ξ_max k / (2^{n_x} - 1)`
(Sec. 4.1, Eq. (34b) `\label{eq:test-sin}`). -/
noncomputable def sinGrid (n_x : ℕ) (ξ_max : ℝ) (k : Fin (2 ^ n_x)) : ℝ :=
  -ξ_max + 2 * ξ_max * (k : ℝ) / ((2 ^ n_x - 1 : ℕ) : ℝ)

/-- Equation characterizing `sinGrid`. -/
theorem sinGrid_eq (n_x : ℕ) (ξ_max : ℝ) (k : Fin (2 ^ n_x)) :
    sinGrid n_x ξ_max k = -ξ_max + 2 * ξ_max * (k : ℝ) / ((2 ^ n_x - 1 : ℕ) : ℝ) := by
  rfl

/-- Diagonal sine test matrix `A_sin = diag(sin ξ_k)`
(Sec. 4.1, Eq. (34a) `\label{eq:test-sin}`). -/
noncomputable def testMatrixSin (n_x : ℕ) (ξ_max : ℝ) :
    Matrix (Fin (2 ^ n_x)) (Fin (2 ^ n_x)) ℂ :=
  Matrix.diagonal fun k ↦ ((Real.sin (sinGrid n_x ξ_max k) : ℝ) : ℂ)

/-- Equation characterizing `testMatrixSin`. -/
theorem testMatrixSin_eq (n_x : ℕ) (ξ_max : ℝ) :
    testMatrixSin n_x ξ_max =
      Matrix.diagonal fun k ↦ ((Real.sin (sinGrid n_x ξ_max k) : ℝ) : ℂ) := by
  rfl

/-- Piecewise-constant dielectric permittivity `ε_L(x)` equal to `ε_0` on `x < 1/2` and `ε_1` on
`x ≥ 1/2` (Sec. 4.2, Eq. (38) `\label{eq:epsilon-rint}`). -/
noncomputable def dielectricPermittivity (ε₀ ε₁ x : ℝ) : ℝ :=
  if x < 1 / 2 then ε₀ else ε₁

/-- Equation characterizing `dielectricPermittivity` for `x < 1 / 2`. -/
theorem dielectricPermittivity_of_lt {ε₀ ε₁ x : ℝ} (hx : x < 1 / 2) :
    dielectricPermittivity ε₀ ε₁ x = ε₀ := by
  unfold dielectricPermittivity
  simp only [hx, ↓reduceIte]

/-- Equation characterizing `dielectricPermittivity` for `1 / 2 < x`. -/
theorem dielectricPermittivity_of_gt {ε₀ ε₁ x : ℝ} (hx : 1 / 2 < x) :
    dielectricPermittivity ε₀ ε₁ x = ε₁ := by
  unfold dielectricPermittivity
  simp only [not_lt.mpr hx.le, ↓reduceIte]

/-- 1D stationary electromagnetic wave boundary-value system
`i ω ε_L E(x) + ∂_x B(x) = 0`, `i ω B(x) + ∂_x E(x) = 0` on `(0, 1/2) ∪ (1/2, 1)`
with outgoing boundary conditions `(i ω - ∂_x) E|_{x=0} = 0` and `(i ω + ∂_x) B|_{x=1} = Q_0`
(Sec. 4.2, Eqs. (36a)–(37b) `\label{sys:model}`). -/
def IsStationaryEMWave (ω ε₀ ε₁ : ℝ) (Q₀ : ℂ) (E B : ℝ → ℂ) : Prop :=
  (∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2 : ℝ) 1,
    HasDerivAt B (-(Complex.I * ω * dielectricPermittivity ε₀ ε₁ x) * E x) x ∧
    HasDerivAt E (-(Complex.I * ω) * B x) x) ∧
  HasDerivAt E (Complex.I * ω * E 0) 0 ∧
  HasDerivAt B (Q₀ - Complex.I * ω * B 1) 1

/-- Characterization of `IsStationaryEMWave`. -/
theorem isStationaryEMWave_iff (ω ε₀ ε₁ : ℝ) (Q₀ : ℂ) (E B : ℝ → ℂ) :
    IsStationaryEMWave ω ε₀ ε₁ Q₀ E B ↔
      (∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2 : ℝ) 1,
        HasDerivAt B (-(Complex.I * ω * dielectricPermittivity ε₀ ε₁ x) * E x) x ∧
        HasDerivAt E (-(Complex.I * ω) * B x) x) ∧
      HasDerivAt E (Complex.I * ω * E 0) 0 ∧
      HasDerivAt B (Q₀ - Complex.I * ω * B 1) 1 := by
  rfl

end Papers.arxiv_2408_15453
