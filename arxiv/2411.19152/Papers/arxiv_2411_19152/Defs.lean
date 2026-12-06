module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Pérez-Salinas, Mahtab Yaghubi Rad,
   Alice Barthe, Vedran Dunjko, "Universal approximation of continuous functions with minimal
   quantum circuits", arXiv:2411.19152, https://arxiv.org/abs/2411.19152, DOI:
   https://doi.org/10.1103/t49h-jmty. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Fourier.Fejer
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Universal Approximation with Minimal Quantum Circuits

This module defines the domains, universality notions, Pauli rotation gates, single-qubit and
multi-qubit data re-uploading quantum circuits, Frobenius and spectral matrix norms, and Cesàro
means used throughout the formalization of Pérez-Salinas, Yaghubi Rad, Barthe, and Dunjko,
*Universal approximation of continuous functions with minimal quantum circuits*
(`arXiv:2411.19152`).

## Main definitions

- `Cube m`: the compact unit cube `[0, 1]^m` as a subtype of `Fin m → ℝ`.
- `IsUniversalUniform` and `IsUniversalL2`: Definition 1 (`def.universality`) in `L^∞` and `L^2`.
- `pauliY`, `pauliZ`, `rotY`, `rotZ`: Pauli matrices (via `TauCeti.pauli`) and their matrix
  exponentials `exp(i φ σ_y)` and `exp(i θ σ_z)`.
- `gqspGate`: the Generalized Quantum Signal Processing gate `R(θ, φ, λ)` (`eq.R`).
- `univariateFixedCircuit`, `tunableCircuit`, `oneGateBlock`, `multiFixedCircuit`: single-qubit
  data re-uploading circuits (`eq.dru_fixed`, `eq.dru_tunable`, `eq.R_gate`,
  `def.dru_multi_fixed`).
- `denseEncodingGate`, `condensedEncodingGate`, `multiQubitCircuit`: multi-qubit encoding gates
  `V_m(x)` (`eq.multi`), `V'_m(x)` (`eq.encoding_multidimension`), and circuits
  (`def.dru_fixed_large`).
- `frobeniusNorm`, `spectralNorm`: Frobenius and `∞`-Schatten matrix norms.
- `cesaroMean`: order-`N` Cesàro mean on `AddCircle T` (Definition in `app.multivariate_fixed`).
-/

public section

open scoped Matrix ComplexConjugate BigOperators
open Complex Matrix MeasureTheory AddCircle

namespace Papers.arxiv_2411_19152

/-! ### Domains and Function Families -/

/-- The closed unit cube `[0, 1]^m` inside `Fin m → ℝ`. -/
abbrev Cube (m : ℕ) : Type := {x : Fin m → ℝ // ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- The scaled closed cube `[0, a]^m` inside `Fin m → ℝ`. -/
abbrev ScaledCube (m : ℕ) (a : ℝ) : Type := {x : Fin m → ℝ // ∀ i, x i ∈ Set.Icc (0 : ℝ) a}

/-- The unit-cube subtype is compact. -/
instance instCompactSpaceCube (m : ℕ) : CompactSpace (Cube m) := by
  have h : Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) =
      {x : Fin m → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by
    ext x
    exact Set.mem_univ_pi
  have hc : IsCompact {x : Fin m → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by
    rw [← h]
    exact isCompact_univ_pi (fun _ : Fin m ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1))
  exact isCompact_iff_compactSpace.mp hc

/-- The scaled cube `[0, a]^m` is compact. -/
instance instCompactSpaceScaledCube (m : ℕ) (a : ℝ) : CompactSpace (ScaledCube m a) := by
  have h : Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (0 : ℝ) a) =
      {x : Fin m → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) a} := by
    ext x
    exact Set.mem_univ_pi
  have hc : IsCompact {x : Fin m → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) a} := by
    rw [← h]
    exact isCompact_univ_pi (fun _ : Fin m ↦ isCompact_Icc (a := (0 : ℝ)) (b := a))
  exact isCompact_iff_compactSpace.mp hc

/-- The origin `0 ∈ [0, 1]^m`. -/
def cubeZero (m : ℕ) : Cube m :=
  ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- Coordinate value of `cubeZero`. -/
@[simp]
theorem cubeZero_val (m : ℕ) (i : Fin m) : (cubeZero m).val i = 0 := by rfl

/-- The `k`-th standard basis vertex `e_k ∈ [0, 1]^m`. -/
def cubeBasis {m : ℕ} (k : Fin m) : Cube m :=
  ⟨Pi.single k 1, fun i ↦ by
    classical
    by_cases h : i = k
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]⟩

/-- Coordinate value of `cubeBasis`. -/
@[simp]
theorem cubeBasis_val {m : ℕ} (k i : Fin m) :
    (cubeBasis k).val i = if i = k then 1 else 0 := by
  classical
  by_cases h : i = k
  · subst h; simp [cubeBasis]
  · simp [cubeBasis, h]

/-- The cube `[0, 1]^m` is nonempty for all `m`. -/
instance instNonemptyCube (m : ℕ) : Nonempty (Cube m) := ⟨cubeZero m⟩

/-- The scaled cube `[0, a]^m` is nonempty when `0 ≤ a`. -/
def scaledCubeZero (m : ℕ) {a : ℝ} (ha : 0 ≤ a) : ScaledCube m a :=
  ⟨0, fun _ ↦ ⟨le_rfl, ha⟩⟩

/-- Continuous functions `f : X → ℂ` satisfying `|f x|² ≤ 1` everywhere (as in
Theorems 1, 2, A3, A5, A6, A9). -/
def BoundedUnitContinuous (X : Type*) [TopologicalSpace X] : Set C(X, ℂ) :=
  {f : C(X, ℂ) | ∀ x : X, ‖f x‖ ^ 2 ≤ 1}

/-- Membership in `BoundedUnitContinuous` is equivalent to uniform bound `‖f x‖ ≤ 1`. -/
theorem mem_boundedUnitContinuous_iff {X : Type*} [TopologicalSpace X] {f : C(X, ℂ)} :
    f ∈ BoundedUnitContinuous X ↔ ∀ x : X, ‖f x‖ ≤ 1 := by
  constructor
  · intro hf x
    have h1 := hf x
    nlinarith [norm_nonneg (f x)]
  · intro hf x
    have h1 := hf x
    nlinarith [norm_nonneg (f x)]

/-- Definition 1 (`def.universality`, `main.tex:148-157`) in the uniform (`L^∞`) norm:
a monotone sequence `G : ℕ → Set (X → ℂ)` (`G L ⊆ G (L + 1)`) is universal with respect to
a reference family `F : Set (X → ℂ)` if every `f ∈ F` can be uniformly approximated to
arbitrary `ε > 0` by some `g ∈ G L`. -/
def IsUniversalUniform {X : Type*} (G : ℕ → Set (X → ℂ)) (F : Set (X → ℂ)) : Prop :=
  (∀ L, G L ⊆ G (L + 1)) ∧
    ∀ f ∈ F, ∀ ε > 0, ∃ L, ∃ g ∈ G L, ∀ x : X, ‖f x - g x‖ ≤ ε

/-- Characterization of `IsUniversalUniform`. -/
theorem isUniversalUniform_iff {X : Type*} {G : ℕ → Set (X → ℂ)} {F : Set (X → ℂ)} :
    IsUniversalUniform G F ↔
      (∀ L, G L ⊆ G (L + 1)) ∧
        ∀ f ∈ F, ∀ ε > 0, ∃ L, ∃ g ∈ G L, ∀ x : X, ‖f x - g x‖ ≤ ε := by
  rfl

/-- Definition 1 (`def.universality`, `main.tex:148-157`) in the `L^2` norm on a measure space
`(X, μ)`: a monotone sequence `G : ℕ → Set (X → ℂ)` is `L^2`-universal with respect to `F` if
every `f ∈ F` has an approximant `g ∈ G L` such that `x ↦ ‖f x - g x‖ ^ 2` is `μ`-integrable
and `(∫ x, ‖f x - g x‖ ^ 2 ∂μ)^(1/2) ≤ ε`. -/
def IsUniversalL2 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (G : ℕ → Set (X → ℂ)) (F : Set (X → ℂ)) : Prop :=
  (∀ L, G L ⊆ G (L + 1)) ∧
    ∀ f ∈ F, ∀ ε > 0, ∃ L, ∃ g ∈ G L,
      Integrable (fun x ↦ ‖f x - g x‖ ^ 2) μ ∧ Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ) ≤ ε

/-- Characterization of `IsUniversalL2`. -/
theorem isUniversalL2_iff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G : ℕ → Set (X → ℂ)} {F : Set (X → ℂ)} :
    IsUniversalL2 μ G F ↔
      (∀ L, G L ⊆ G (L + 1)) ∧
        ∀ f ∈ F, ∀ ε > 0, ∃ L, ∃ g ∈ G L,
          Integrable (fun x ↦ ‖f x - g x‖ ^ 2) μ ∧ Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ) ≤ ε := by
  rfl

/-- The restriction of Lebesgue measure on `Fin m → ℝ` to `[0, 1]^m`. -/
noncomputable def unitCubeSet (m : ℕ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1)

/-- Explicit description of `unitCubeSet`. -/
theorem unitCubeSet_eq_pi (m : ℕ) :
    unitCubeSet m = Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) := by rfl

/-- The restricted Lebesgue measure on `[0, 1]^m`. -/
noncomputable def unitCubeMeasure (m : ℕ) : Measure (Fin m → ℝ) :=
  volume.restrict (unitCubeSet m)

/-- Explicit description of `unitCubeMeasure`. -/
theorem unitCubeMeasure_eq_restrict (m : ℕ) :
    unitCubeMeasure m = volume.restrict (unitCubeSet m) := by rfl

/-! ### Pauli Matrices and Single-Qubit Rotation Gates -/

/-- The Pauli-`X` matrix `σ_x = [[0, 1], [1, 0]]`, bridged to `TauCeti.pauli`. -/
noncomputable def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]

/-- The Pauli-`Y` matrix `σ_y = [[0, -i], [i, 0]]`, bridged to `TauCeti.pauli`. -/
noncomputable def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 1, 0]

/-- The Pauli-`Z` matrix `σ_z = [[1, 0], [0, -1]]`, bridged to `TauCeti.pauli`. -/
noncomputable def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1]

/-- Entrywise values of `pauliX`. -/
theorem pauliX_apply (i j : Fin 2) :
    pauliX i j = Matrix.of (fun r c : Fin 2 ↦
      if r = 0 then (if c = 0 then (0 : ℂ) else 1)
      else (if c = 0 then 1 else 0)) i j := by
  rw [pauliX, TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Entrywise values of `pauliY`. -/
theorem pauliY_apply (i j : Fin 2) :
    pauliY i j = Matrix.of (fun r c : Fin 2 ↦
      if r = 0 then (if c = 0 then (0 : ℂ) else -I)
      else (if c = 0 then I else 0)) i j := by
  rw [pauliY, TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Entrywise values of `pauliZ`. -/
theorem pauliZ_apply (i j : Fin 2) :
    pauliZ i j = Matrix.diagonal (fun r : Fin 2 ↦ if r = 0 then (1 : ℂ) else -1) i j := by
  rw [pauliZ, TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- `pauliZ` as a diagonal matrix. -/
theorem pauliZ_eq_diagonal :
    pauliZ = Matrix.diagonal (fun r : Fin 2 ↦ if r = 0 then (1 : ℂ) else -1) := by
  ext i j
  exact pauliZ_apply i j

/-- `pauliY * pauliY = 1`. -/
theorem pauliY_sq : pauliY * pauliY = 1 := by
  rw [pauliY, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

/-- `pauliZ * pauliZ = 1`. -/
theorem pauliZ_sq : pauliZ * pauliZ = 1 := by
  rw [pauliZ, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

/-- Single-qubit Z-rotation gate `exp(i θ σ_z)`. -/
noncomputable def rotZ (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((I * (θ : ℂ)) • pauliZ)

/-- Single-qubit Y-rotation gate `exp(i φ σ_y)`. -/
noncomputable def rotY (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((I * (φ : ℂ)) • pauliY)

/-- Explicit diagonal form of `rotZ θ = diag(e^{iθ}, e^{-iθ})`. -/
theorem rotZ_eq_diagonal (θ : ℝ) :
    rotZ θ = Matrix.diagonal (fun r : Fin 2 ↦
      if r = 0 then Complex.exp (I * θ) else Complex.exp (-(I * θ))) := by
  have hsmul : (I * (θ : ℂ)) • pauliZ =
      Matrix.diagonal (fun r : Fin 2 ↦ if r = 0 then I * (θ : ℂ) else -(I * (θ : ℂ))) := by
    rw [pauliZ_eq_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [rotZ, hsmul, Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Pi.exp_def, Complex.exp_eq_exp_ℂ]

/-- Entrywise evaluation of `rotZ θ`. -/
@[simp]
theorem rotZ_apply_00 (θ : ℝ) : rotZ θ 0 0 = Complex.exp (I * θ) := by
  simp [rotZ_eq_diagonal]

/-- Entrywise evaluation of `rotZ θ`. -/
@[simp]
theorem rotZ_apply_01 (θ : ℝ) : rotZ θ 0 1 = 0 := by
  simp [rotZ_eq_diagonal]

/-- Entrywise evaluation of `rotZ θ`. -/
@[simp]
theorem rotZ_apply_10 (θ : ℝ) : rotZ θ 1 0 = 0 := by
  simp [rotZ_eq_diagonal]

/-- Entrywise evaluation of `rotZ θ`. -/
@[simp]
theorem rotZ_apply_11 (θ : ℝ) : rotZ θ 1 1 = Complex.exp (-(I * θ)) := by
  simp [rotZ_eq_diagonal]

/-- Explicit matrix form of `rotY φ = [[cos φ, sin φ], [-sin φ, cos φ]]`. -/
theorem rotY_eq_matrix (φ : ℝ) :
    rotY φ = Matrix.of (fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (Real.cos φ : ℂ) else (Real.sin φ : ℂ))
      else (if j = 0 then -(Real.sin φ : ℂ) else (Real.cos φ : ℂ))) := by
  -- Diagonalize `pauliY` via the unitary `U = (1/√2) * [[1, 1], [i, -i]]`
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let U : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of (fun i j : Fin 2 ↦
      if i = 0 then s else (if j = 0 then I * s else -(I * s)))
  let Uinv : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of (fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then s else -(I * s))
      else (if j = 0 then s else I * s))
  have hs2 : s ^ 2 = (2 : ℂ)⁻¹ := by
    simp only [s, sq]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hUU : U * Uinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Uinv, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;>
      simp [hs2, Complex.I_sq]
  have hUinvU : Uinv * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Uinv, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;>
      simp [hs2, Complex.I_sq] <;>
      norm_num
  have hunit : IsUnit U := ⟨⟨U, Uinv, hUU, hUinvU⟩, rfl⟩
  have hUinv_eq : U⁻¹ = Uinv := Matrix.inv_eq_right_inv hUU
  have hconj : U * ((I * (φ : ℂ)) • pauliZ) * U⁻¹ = (I * (φ : ℂ)) • pauliY := by
    rw [hUinv_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Uinv, pauliZ_apply, pauliY_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;>
      simp [hs2, Complex.I_sq]
  rw [rotY, ← hconj, Matrix.exp_conj U _ hunit, hUinv_eq]
  change U * rotZ φ * Uinv = _
  rw [rotZ_eq_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U, Uinv, Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.cos, Complex.sin] <;>
    ring_nf <;>
    simp [hs2, Complex.I_sq] <;>
    ring

/-- Entrywise evaluation of `rotY φ`. -/
@[simp]
theorem rotY_apply_00 (φ : ℝ) : rotY φ 0 0 = (Real.cos φ : ℂ) := by
  simp [rotY_eq_matrix]

/-- Entrywise evaluation of `rotY φ`. -/
@[simp]
theorem rotY_apply_01 (φ : ℝ) : rotY φ 0 1 = (Real.sin φ : ℂ) := by
  simp [rotY_eq_matrix]

/-- Entrywise evaluation of `rotY φ`. -/
@[simp]
theorem rotY_apply_10 (φ : ℝ) : rotY φ 1 0 = -(Real.sin φ : ℂ) := by
  simp [rotY_eq_matrix]

/-- Entrywise evaluation of `rotY φ`. -/
@[simp]
theorem rotY_apply_11 (φ : ℝ) : rotY φ 1 1 = (Real.cos φ : ℂ) := by
  simp [rotY_eq_matrix]

/-- `rotZ 0 = 1`. -/
@[simp]
theorem rotZ_zero : rotZ 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `rotY 0 = 1`. -/
@[simp]
theorem rotY_zero : rotY 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `rotZ` is a group homomorphism `(ℝ, +) → SU(2)`. -/
theorem rotZ_add (α β : ℝ) : rotZ (α + β) = rotZ α * rotZ β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add] <;>
    ring_nf

/-- `rotY` is a group homomorphism `(ℝ, +) → SU(2)`. -/
theorem rotY_add (α β : ℝ) : rotY (α + β) = rotY α * rotY β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;>
    ring

/-- `rotZ π = -1` (the key half-period identity underlying the factor-of-2 discrepancy). -/
@[simp]
theorem rotZ_pi : rotZ Real.pi = -1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [mul_comm I (Real.pi : ℂ), Complex.exp_pi_mul_I]
  · simp
  · simp
  · simp [Complex.exp_neg, mul_comm I (Real.pi : ℂ), Complex.exp_pi_mul_I]

/-- Shifting a Z-rotation angle by `π` negates the gate. -/
theorem rotZ_add_pi (θ : ℝ) : rotZ (θ + Real.pi) = -rotZ θ := by
  rw [rotZ_add, rotZ_pi, mul_neg, mul_one]

/-- Conjugating `rotZ θ` by `rotY (π / 2)` negates the angle: `e^{i(π/2)σ_y} e^{iθσ_z} =
e^{-iθσ_z} e^{i(π/2)σ_y}`. -/
theorem rotY_pi_div_two_mul_rotZ (θ : ℝ) :
    rotY (Real.pi / 2) * rotZ θ = rotZ (-θ) * rotY (Real.pi / 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- `rotZ θ` belongs to `SU(2)`. -/
theorem rotZ_mem_specialUnitaryGroup (θ : ℝ) :
    rotZ θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
        ← Complex.exp_conj, ← Complex.exp_add]
  · rw [Matrix.det_fin_two]
    simp [← Complex.exp_add]

/-- `rotY φ` belongs to `SU(2)`. -/
theorem rotY_mem_specialUnitaryGroup (φ : ℝ) :
    rotY φ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    match i, j with
    | 0, 0 =>
      simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Complex.star_def, rotY_apply_00, rotY_apply_01,
        Complex.conj_ofReal, Matrix.one_apply_eq]
      norm_cast
      linarith [Real.sin_sq_add_cos_sq φ]
    | 0, 1 =>
      simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Complex.star_def, rotY_apply_00, rotY_apply_01,
        rotY_apply_10, rotY_apply_11, Complex.conj_ofReal, map_neg, Matrix.one_apply_ne,
        ne_eq, Fin.reduceEq, not_false_eq_true]
      ring
    | 1, 0 =>
      simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Complex.star_def, rotY_apply_00, rotY_apply_01,
        rotY_apply_10, rotY_apply_11, Complex.conj_ofReal, Matrix.one_apply_ne,
        ne_eq, Fin.reduceEq, not_false_eq_true]
      ring
    | 1, 1 =>
      simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Complex.star_def, rotY_apply_10, rotY_apply_11,
        Complex.conj_ofReal, map_neg, Matrix.one_apply_eq]
      norm_cast
      linarith [Real.sin_sq_add_cos_sq φ]
  · rw [Matrix.det_fin_two]
    simp only [rotY_apply_00, rotY_apply_11, rotY_apply_01, rotY_apply_10, mul_neg, sub_neg_eq_add]
    norm_cast
    nlinarith [Real.sin_sq_add_cos_sq φ]

/-- `rotZ θ` belongs to `U(2)`. -/
theorem rotZ_mem_unitaryGroup (θ : ℝ) :
    rotZ θ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Matrix.specialUnitaryGroup_le_unitaryGroup (rotZ_mem_specialUnitaryGroup θ)

/-- `rotY φ` belongs to `U(2)`. -/
theorem rotY_mem_unitaryGroup (φ : ℝ) :
    rotY φ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Matrix.specialUnitaryGroup_le_unitaryGroup (rotY_mem_specialUnitaryGroup φ)

/-- Continuity of `rotZ`. -/
@[fun_prop]
theorem continuous_rotZ : Continuous rotZ := by
  refine continuous_matrix fun i j ↦ ?_
  match i, j with
  | 0, 0 => simp only [rotZ_apply_00]; fun_prop
  | 0, 1 => simp only [rotZ_apply_01]; fun_prop
  | 1, 0 => simp only [rotZ_apply_10]; fun_prop
  | 1, 1 => simp only [rotZ_apply_11]; fun_prop

/-- Continuity of `rotY`. -/
@[fun_prop]
theorem continuous_rotY : Continuous rotY := by
  refine continuous_matrix fun i j ↦ ?_
  match i, j with
  | 0, 0 => simp only [rotY_apply_00]; fun_prop
  | 0, 1 => simp only [rotY_apply_01]; fun_prop
  | 1, 0 => simp only [rotY_apply_10]; fun_prop
  | 1, 1 => simp only [rotY_apply_11]; fun_prop

/-- Every `U ∈ SU(2)` has the standard form `[[a, -conj b], [b, conj a]]`. -/
theorem su2_entries {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    U 0 1 = -conj (U 1 0) ∧ U 1 1 = conj (U 0 0) ∧ ‖U 0 0‖ ^ 2 + ‖U 1 0‖ ^ 2 = 1 := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff'] at hU
  obtain ⟨hunit, hdet⟩ := hU
  have h00 : conj (U 0 0) * U 0 0 + conj (U 1 0) * U 1 0 = 1 := by
    have := congr_fun (congr_fun hunit 0) 0
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply] using this
  have h01 : conj (U 0 0) * U 0 1 + conj (U 1 0) * U 1 1 = 0 := by
    have := congr_fun (congr_fun hunit 0) 1
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply] using this
  have hdet' : U 0 0 * U 1 1 - U 0 1 * U 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  have hU11 : U 1 1 = conj (U 0 0) := by
    calc U 1 1 = (conj (U 0 0) * U 0 0 + conj (U 1 0) * U 1 0) * U 1 1 := by rw [h00, one_mul]
      _ = conj (U 0 0) * (U 0 0 * U 1 1 - U 0 1 * U 1 0) +
            U 1 0 * (conj (U 0 0) * U 0 1 + conj (U 1 0) * U 1 1) := by ring
      _ = conj (U 0 0) := by rw [hdet', h01]; ring
  have hU01 : U 0 1 = -conj (U 1 0) := by
    calc U 0 1 = (conj (U 0 0) * U 0 0 + conj (U 1 0) * U 1 0) * U 0 1 := by rw [h00, one_mul]
      _ = U 0 0 * (conj (U 0 0) * U 0 1 + conj (U 1 0) * U 1 1) -
            conj (U 1 0) * (U 0 0 * U 1 1 - U 0 1 * U 1 0) := by ring
      _ = -conj (U 1 0) := by rw [h01, hdet']; ring
  have hnorm : ‖U 0 0‖ ^ 2 + ‖U 1 0‖ ^ 2 = 1 := by
    have hre := congr_arg Complex.re h00
    simp only [Complex.add_re, Complex.one_re, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re] at hre
    exact hre
  exact ⟨hU01, hU11, hnorm⟩

/-! ### Generalized Quantum Signal Processing Gate (`eq.R`) -/

/-- The GQSP building block `R(θ, φ, λ)` from Eq. (17) (`eq.R`, `main.tex:550-555`):
`[[e^{i(φ+λ)} cos θ, e^{iφ} sin θ], [e^{iλ} sin θ, -cos θ]]`. -/
noncomputable def gqspGate (θ φ lam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of (fun i j : Fin 2 ↦
    if i = 0 then
      (if j = 0 then Complex.exp (I * (φ + lam)) * (Real.cos θ : ℂ)
       else Complex.exp (I * φ) * (Real.sin θ : ℂ))
    else
      (if j = 0 then Complex.exp (I * lam) * (Real.sin θ : ℂ)
       else -(Real.cos θ : ℂ)))

/-- The `(0, 0)` entry of `gqspGate θ φ lam`. -/
@[simp]
theorem gqspGate_apply_00 (θ φ lam : ℝ) :
    gqspGate θ φ lam 0 0 = Complex.exp (I * (φ + lam)) * (Real.cos θ : ℂ) := by
  simp [gqspGate]

/-- The `(0, 1)` entry of `gqspGate θ φ lam`. -/
@[simp]
theorem gqspGate_apply_01 (θ φ lam : ℝ) :
    gqspGate θ φ lam 0 1 = Complex.exp (I * φ) * (Real.sin θ : ℂ) := by
  simp [gqspGate]

/-- The `(1, 0)` entry of `gqspGate θ φ lam`. -/
@[simp]
theorem gqspGate_apply_10 (θ φ lam : ℝ) :
    gqspGate θ φ lam 1 0 = Complex.exp (I * lam) * (Real.sin θ : ℂ) := by
  simp [gqspGate]

/-- The `(1, 1)` entry of `gqspGate θ φ lam`. -/
@[simp]
theorem gqspGate_apply_11 (θ φ lam : ℝ) :
    gqspGate θ φ lam 1 1 = -(Real.cos θ : ℂ) := by
  simp [gqspGate]

/-- Signal diagonal operator `diag(z, 1)` used in GQSP. -/
def gqspSignal (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then z else 1)

/-- Factoring `R(θ, φ, λ) = R(θ, φ, 0) * diag(e^{iλ}, 1)`. -/
theorem gqspGate_eq_mul_signal (θ φ lam : ℝ) :
    gqspGate θ φ lam = gqspGate θ φ 0 * gqspSignal (Complex.exp (I * lam)) := by
  ext i j
  match i, j with
  | 0, 0 =>
    simp only [gqspGate, gqspSignal, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ite_true, ite_false, Complex.ofReal_zero,
      add_zero, mul_zero]
    rw [mul_add, Complex.exp_add]
    ring
  | 0, 1 => simp [gqspGate, gqspSignal, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 0 =>
    simp [gqspGate, gqspSignal, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  | 1, 1 => simp [gqspGate, gqspSignal, Matrix.mul_apply, Fin.sum_univ_two]

/-- `gqspGate θ φ lam` is unitary. -/
theorem gqspGate_mem_unitaryGroup (θ φ lam : ℝ) :
    gqspGate θ φ lam ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  match i, j with
  | 0, 0 =>
    simp only [Matrix.star_eq_conjTranspose, gqspGate, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.conjTranspose_apply, Complex.star_def, Matrix.one_apply_eq,
      ite_true, Fin.isValue, Fin.reduceEq, ite_false, map_mul, map_add, Complex.conj_I,
      Complex.conj_ofReal, ← Complex.exp_conj]
    have h1 : Complex.exp (I * (↑φ + ↑lam)) * Complex.exp (-I * (↑φ + ↑lam)) = 1 := by
      rw [← Complex.exp_add]; simp [neg_mul]
    have h2 : Complex.exp (I * ↑φ) * Complex.exp (-I * ↑φ) = 1 := by
      rw [← Complex.exp_add]; simp [neg_mul]
    calc Complex.exp (I * (↑φ + ↑lam)) * ↑(Real.cos θ) *
          (Complex.exp (-I * (↑φ + ↑lam)) * ↑(Real.cos θ)) +
          Complex.exp (I * ↑φ) * ↑(Real.sin θ) * (Complex.exp (-I * ↑φ) * ↑(Real.sin θ))
        = (Complex.exp (I * (↑φ + ↑lam)) * Complex.exp (-I * (↑φ + ↑lam))) *
            (Real.cos θ : ℂ) ^ 2 +
          (Complex.exp (I * ↑φ) * Complex.exp (-I * ↑φ)) * (Real.sin θ : ℂ) ^ 2 := by ring
      _ = (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 := by rw [h1, h2]; ring
      _ = 1 := by norm_cast; linarith [Real.sin_sq_add_cos_sq θ]
  | 0, 1 =>
    simp only [Matrix.star_eq_conjTranspose, gqspGate, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.conjTranspose_apply, Complex.star_def, Matrix.one_apply_ne,
      Fin.reduceEq, ite_true, ite_false, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_conj, Fin.isValue, ne_eq, not_false_eq_true]
    have h1 : Complex.exp (I * (↑φ + ↑lam)) * Complex.exp (-I * ↑lam) =
        Complex.exp (I * ↑φ) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc Complex.exp (I * (↑φ + ↑lam)) * ↑(Real.cos θ) *
          (Complex.exp (-I * ↑lam) * ↑(Real.sin θ)) +
          Complex.exp (I * ↑φ) * ↑(Real.sin θ) * -↑(Real.cos θ)
        = (Complex.exp (I * (↑φ + ↑lam)) * Complex.exp (-I * ↑lam)) *
            ↑(Real.cos θ) * ↑(Real.sin θ) -
          Complex.exp (I * ↑φ) * ↑(Real.cos θ) * ↑(Real.sin θ) := by ring
      _ = 0 := by rw [h1]; ring
  | 1, 0 =>
    simp only [Matrix.star_eq_conjTranspose, gqspGate, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.conjTranspose_apply, Complex.star_def, Matrix.one_apply_ne,
      Fin.reduceEq, ite_true, ite_false, map_mul, map_add, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_conj, Fin.isValue, ne_eq, not_false_eq_true]
    have h1 : Complex.exp (I * ↑lam) * Complex.exp (-I * (↑φ + ↑lam)) =
        Complex.exp (-I * ↑φ) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc Complex.exp (I * ↑lam) * ↑(Real.sin θ) *
          (Complex.exp (-I * (↑φ + ↑lam)) * ↑(Real.cos θ)) +
          -↑(Real.cos θ) * (Complex.exp (-I * ↑φ) * ↑(Real.sin θ))
        = (Complex.exp (I * ↑lam) * Complex.exp (-I * (↑φ + ↑lam))) *
            ↑(Real.sin θ) * ↑(Real.cos θ) -
          Complex.exp (-I * ↑φ) * ↑(Real.sin θ) * ↑(Real.cos θ) := by ring
      _ = 0 := by rw [h1]; ring
  | 1, 1 =>
    simp only [Matrix.star_eq_conjTranspose, gqspGate, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.conjTranspose_apply, Complex.star_def, Matrix.one_apply_eq,
      ite_true, ite_false, Fin.isValue, Fin.reduceEq, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, ← Complex.exp_conj]
    have h1 : Complex.exp (I * ↑lam) * Complex.exp (-I * ↑lam) = 1 := by
      rw [← Complex.exp_add]; simp [neg_mul]
    calc Complex.exp (I * ↑lam) * ↑(Real.sin θ) *
          (Complex.exp (-I * ↑lam) * ↑(Real.sin θ)) +
          -↑(Real.cos θ) * -↑(Real.cos θ)
        = (Complex.exp (I * ↑lam) * Complex.exp (-I * ↑lam)) * (Real.sin θ : ℂ) ^ 2 +
          (Real.cos θ : ℂ) ^ 2 := by ring
      _ = (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 := by rw [h1]; ring
      _ = 1 := by norm_cast; exact Real.sin_sq_add_cos_sq θ

/-- Decomposition of `gqspGate θ φ 0` into `rotZ`, `rotY`, and a scalar phase `i e^{iφ/2}`. -/
theorem gqspGate_zero_eq_phase_mul_rotZ_rotY (θ φ : ℝ) :
    gqspGate θ φ 0 =
      (I * Complex.exp (I * (φ / 2))) • (rotZ (φ / 2 - Real.pi / 2) * rotY θ) := by
  have hexp : Complex.exp (I * (Real.pi / 2)) = I := by
    rw [mul_comm I, Complex.exp_mul_I]
    simp
  have hpos : I * Complex.exp (I * ((φ : ℂ) / 2)) *
      Complex.exp (I * ↑(φ / 2 - Real.pi / 2)) = Complex.exp (I * ↑φ) := by
    calc I * Complex.exp (I * ((φ : ℂ) / 2)) * Complex.exp (I * ↑(φ / 2 - Real.pi / 2))
        = Complex.exp (I * (↑Real.pi / 2)) * Complex.exp (I * ((φ : ℂ) / 2)) *
            Complex.exp (I * ↑(φ / 2 - Real.pi / 2)) := by rw [hexp]
      _ = Complex.exp (I * (↑Real.pi / 2) + I * ((φ : ℂ) / 2) +
            I * ↑(φ / 2 - Real.pi / 2)) := by rw [← Complex.exp_add, ← Complex.exp_add]
      _ = Complex.exp (I * ↑φ) := by congr 1; push_cast; ring
  have hneg : I * Complex.exp (I * ((φ : ℂ) / 2)) *
      Complex.exp (-(I * ↑(φ / 2 - Real.pi / 2))) = -1 := by
    calc I * Complex.exp (I * ((φ : ℂ) / 2)) * Complex.exp (-(I * ↑(φ / 2 - Real.pi / 2)))
        = Complex.exp (I * (↑Real.pi / 2)) * Complex.exp (I * ((φ : ℂ) / 2)) *
            Complex.exp (-(I * ↑(φ / 2 - Real.pi / 2))) := by rw [hexp]
      _ = Complex.exp (I * (↑Real.pi / 2) + I * ((φ : ℂ) / 2) +
            -(I * ↑(φ / 2 - Real.pi / 2))) := by rw [← Complex.exp_add, ← Complex.exp_add]
      _ = Complex.exp (Real.pi * I) := by congr 1; push_cast; ring
      _ = -1 := Complex.exp_pi_mul_I
  ext i j
  match i, j with
  | 0, 0 =>
    simp only [gqspGate, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
      rotZ_apply_00, rotZ_apply_01, rotY_apply_00, Matrix.of_apply, ite_true, zero_mul, add_zero,
      Complex.ofReal_zero]
    linear_combination (Real.cos θ : ℂ) * hpos.symm
  | 0, 1 =>
    simp only [gqspGate, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
      rotZ_apply_00, rotZ_apply_01, rotY_apply_01, Matrix.of_apply, ite_true, ite_false,
      Fin.reduceEq, zero_mul, add_zero]
    linear_combination (Real.sin θ : ℂ) * hpos.symm
  | 1, 0 =>
    simp only [gqspGate, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
      rotZ_apply_10, rotZ_apply_11, rotY_apply_10, Matrix.of_apply, ite_true, ite_false,
      Fin.reduceEq, zero_mul, zero_add, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    linear_combination -(Real.sin θ : ℂ) * hneg.symm
  | 1, 1 =>
    simp only [gqspGate, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
      rotZ_apply_10, rotZ_apply_11, rotY_apply_11, Matrix.of_apply, ite_false, Fin.reduceEq,
      zero_mul, zero_add]
    linear_combination (Real.cos θ : ℂ) * hneg.symm

/-- Decomposition of `gqspGate θ φ lam` into `rotZ`, `rotY`, `rotZ`, and a scalar phase. -/
theorem gqspGate_eq_phase_mul_rotZ_rotY_rotZ (θ φ lam : ℝ) :
    gqspGate θ φ lam =
      (I * Complex.exp (I * ((φ + lam) / 2))) •
        (rotZ (φ / 2 - Real.pi / 2) * rotY θ * rotZ (lam / 2)) := by
  have hsig : gqspSignal (Complex.exp (I * lam)) =
      Complex.exp (I * (lam / 2)) • rotZ (lam / 2) := by
    ext i j
    match i, j with
    | 0, 0 =>
      simp only [gqspSignal, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
        rotZ_apply_00, ite_true, ← Complex.exp_add]
      congr 1; push_cast; ring
    | 0, 1 => simp [gqspSignal]
    | 1, 0 => simp [gqspSignal]
    | 1, 1 =>
      simp only [gqspSignal, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
        rotZ_apply_11, Fin.reduceEq, ite_false, ← Complex.exp_add]
      have harg : I * ((lam : ℂ) / 2) + -(I * ↑(lam / 2)) = 0 := by push_cast; ring
      rw [harg, Complex.exp_zero]
  rw [gqspGate_eq_mul_signal, gqspGate_zero_eq_phase_mul_rotZ_rotY, hsig,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  congr 1
  calc I * Complex.exp (I * (↑φ / 2)) * Complex.exp (I * (↑lam / 2))
      = I * (Complex.exp (I * (↑φ / 2)) * Complex.exp (I * (↑lam / 2))) := by ring
    _ = I * Complex.exp (I * ((↑φ + ↑lam) / 2)) := by
        rw [← Complex.exp_add]; congr 2; ring

/-! ### Single-Qubit Data Re-Uploading Circuits -/

/-- Ordered product of a sequence of matrices `M (L - 1) * ... * M 1 * M 0`. -/
def matProd {n : Type*} [Fintype n] [DecidableEq n] :
    (L : ℕ) → (Fin L → Matrix n n ℂ) → Matrix n n ℂ
  | 0, _ => 1
  | L + 1, M => M (Fin.last L) * matProd L (fun i ↦ M i.castSucc)

/-- `matProd` of length `0` is the identity matrix. -/
@[simp]
theorem matProd_zero {n : Type*} [Fintype n] [DecidableEq n] (M : Fin 0 → Matrix n n ℂ) :
    matProd 0 M = 1 := by rfl

/-- Recursive step of `matProd`. -/
@[simp]
theorem matProd_succ {n : Type*} [Fintype n] [DecidableEq n] (L : ℕ)
    (M : Fin (L + 1) → Matrix n n ℂ) :
    matProd (L + 1) M = M (Fin.last L) * matProd L (fun i ↦ M i.castSucc) := by rfl

/-- Reindexing `matProd` across an equality of lengths. -/
theorem matProd_cast {n : Type*} [Fintype n] [DecidableEq n] {L₁ L₂ : ℕ} (h : L₁ = L₂)
    (M : Fin L₁ → Matrix n n ℂ) :
    matProd L₂ (fun i ↦ M (finCongr h.symm i)) = matProd L₁ M := by
  subst h
  rfl

/-- `matProd` of matrices in `SU(n)` lies in `SU(n)`. -/
theorem matProd_mem_specialUnitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {L : ℕ} {M : Fin L → Matrix n n ℂ}
    (hM : ∀ i, M i ∈ Matrix.specialUnitaryGroup n ℂ) :
    matProd L M ∈ Matrix.specialUnitaryGroup n ℂ := by
  induction L with
  | zero => exact one_mem _
  | succ L ih => exact mul_mem (hM (Fin.last L)) (ih (fun i ↦ hM i.castSucc))

/-- `matProd` of matrices in `U(n)` lies in `U(n)`. -/
theorem matProd_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {L : ℕ} {M : Fin L → Matrix n n ℂ}
    (hM : ∀ i, M i ∈ Matrix.unitaryGroup n ℂ) :
    matProd L M ∈ Matrix.unitaryGroup n ℂ := by
  induction L with
  | zero => exact one_mem _
  | succ L ih => exact mul_mem (hM (Fin.last L)) (ih (fun i ↦ hM i.castSucc))

/-- `matProd` scales by `c ^ L` when every factor is scaled by `c`. -/
theorem matProd_smul {n : Type*} [Fintype n] [DecidableEq n]
    (L : ℕ) (c : ℂ) (M : Fin L → Matrix n n ℂ) :
    matProd L (fun i ↦ c • M i) = (c ^ L) • matProd L M := by
  induction L with
  | zero => simp [matProd]
  | succ L ih =>
    simp only [matProd, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ]

/-- Splitting `matProd (L₁ + L₂)` into the product of the top `L₂` factors and bottom `L₁`
factors. -/
theorem matProd_add {n : Type*} [Fintype n] [DecidableEq n]
    (L₁ L₂ : ℕ) (M : Fin (L₁ + L₂) → Matrix n n ℂ) :
    matProd (L₁ + L₂) M =
      matProd L₂ (fun i ↦ M (Fin.natAdd L₁ i)) * matProd L₁ (fun i ↦ M (Fin.castAdd L₂ i)) := by
  induction L₂ with
  | zero =>
    simp only [Nat.add_zero, matProd, one_mul]
    rfl
  | succ L₂ ih =>
    simp only [matProd]
    change M (Fin.last (L₁ + L₂)) * matProd (L₁ + L₂) (fun i ↦ M i.castSucc) = _
    rw [ih (fun i ↦ M i.castSucc), ← Matrix.mul_assoc]
    rfl

/-- Output function `h(x) = ⟨0 | U(x) | 0⟩` of a quantum circuit unitary (`main.tex:242`). -/
def circuitOutput {n : ℕ} [NeZero n] (U : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  U 0 0

/-- Evaluation of `circuitOutput` as the `(0, 0)` matrix entry. -/
theorem circuitOutput_eq {n : ℕ} [NeZero n] (U : Matrix (Fin n) (Fin n) ℂ) :
    circuitOutput U = U 0 0 := by rfl

/-- Univariate fixed-encoding single-qubit circuit with encoding frequency `α`
(`eq.dru_fixed`, `main.tex:540-542`, where the paper writes `α = 2π` and the sharp repair
uses `α = π`):
`U_L^f(θ, φ, λ; x) = (∏_{j=1}^L e^{iθ_j σ_z} e^{iφ_j σ_y} e^{iαx σ_z}) e^{iθ_0 σ_z}
e^{iφ_0 σ_y} e^{iλ σ_z}`. -/
noncomputable def univariateFixedCircuit (α : ℝ) (L : ℕ)
    (θ φ : Fin L → ℝ) (θ₀ φ₀ lam : ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  matProd L (fun j ↦ rotZ (θ j) * rotY (φ j) * rotZ (α * x)) *
    (rotZ θ₀ * rotY φ₀ * rotZ lam)

/-- Single-qubit circuit with tunable encoding weights `w_j · x`
(`eq.dru_tunable`, `main.tex:610-615`). -/
noncomputable def tunableCircuit {m : ℕ} (L : ℕ)
    (θ φ : Fin L → ℝ) (w : Fin L → Fin m → ℝ) (θ₀ φ₀ lam : ℝ) (x : Fin m → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  matProd L (fun j ↦ rotZ (θ j) * rotY (φ j) * rotZ (∑ k : Fin m, w j k * x k)) *
    (rotZ θ₀ * rotY φ₀ * rotZ lam)

/-- Single-coordinate fixed-encoding block `R(θ, φ, x) = ∏_{n=1}^N e^{iθ_n σ_z} e^{iφ_n σ_y}
e^{iαx σ_z}` (`eq.R_gate`, `main.tex:626`, where the paper writes `α = π` and the sharp
repair uses `α = π / 2`). -/
noncomputable def oneGateBlock (α : ℝ) (N : ℕ) (θ φ : Fin N → ℝ) (x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  matProd N (fun n ↦ rotZ (θ n) * rotY (φ n) * rotZ (α * x))

/-- Multivariate single-qubit fixed-encoding circuit `U_L^{mf}(θ, φ, λ; x)`
(`def.dru_multi_fixed`, `eq.dru_multi_fixed`, `main.tex:305-311`, where the paper writes
`α = π` and the sharp repair uses `α = π / 2`). -/
noncomputable def multiFixedCircuit (α : ℝ) {m : ℕ} (L N : ℕ)
    (θ φ : Fin L → Fin m → Fin N → ℝ) (θ₀ φ₀ lam : ℝ) (x : Fin m → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  matProd L (fun j ↦ matProd m (fun k ↦ oneGateBlock α N (θ j k) (φ j k) (x k))) *
    (rotZ θ₀ * rotY φ₀ * rotZ lam)

/-- Product formula for `oneGateBlock`. -/
theorem oneGateBlock_eq_matProd (α : ℝ) (N : ℕ) (θ φ : Fin N → ℝ) (x : ℝ) :
    oneGateBlock α N θ φ x = matProd N (fun n ↦ rotZ (θ n) * rotY (φ n) * rotZ (α * x)) := by rfl

/-- Factorization of `univariateFixedCircuit` via `oneGateBlock`. -/
theorem univariateFixedCircuit_eq (α : ℝ) (L : ℕ) (θ φ : Fin L → ℝ) (θ₀ φ₀ lam x : ℝ) :
    univariateFixedCircuit α L θ φ θ₀ φ₀ lam x =
      oneGateBlock α L θ φ x * (rotZ θ₀ * rotY φ₀ * rotZ lam) := by rfl

/-- Product formula for `tunableCircuit`. -/
theorem tunableCircuit_eq {m : ℕ} (L : ℕ) (θ φ : Fin L → ℝ) (w : Fin L → Fin m → ℝ)
    (θ₀ φ₀ lam : ℝ) (x : Fin m → ℝ) :
    tunableCircuit L θ φ w θ₀ φ₀ lam x =
      matProd L (fun j ↦ rotZ (θ j) * rotY (φ j) * rotZ (∑ k : Fin m, w j k * x k)) *
        (rotZ θ₀ * rotY φ₀ * rotZ lam) := by rfl

/-- Product formula for `multiFixedCircuit`. -/
theorem multiFixedCircuit_eq (α : ℝ) {m : ℕ} (L N : ℕ)
    (θ φ : Fin L → Fin m → Fin N → ℝ) (θ₀ φ₀ lam : ℝ) (x : Fin m → ℝ) :
    multiFixedCircuit α L N θ φ θ₀ φ₀ lam x =
      matProd L (fun j ↦ matProd m (fun k ↦ oneGateBlock α N (θ j k) (φ j k) (x k))) *
        (rotZ θ₀ * rotY φ₀ * rotZ lam) := by rfl

/-- `oneGateBlock` lies in `SU(2)`. -/
theorem oneGateBlock_mem_specialUnitaryGroup (α : ℝ) (N : ℕ) (θ φ : Fin N → ℝ) (x : ℝ) :
    oneGateBlock α N θ φ x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  matProd_mem_specialUnitaryGroup (fun _ ↦
    mul_mem (mul_mem (rotZ_mem_specialUnitaryGroup _) (rotY_mem_specialUnitaryGroup _))
      (rotZ_mem_specialUnitaryGroup _))

/-- `univariateFixedCircuit` lies in `SU(2)`. -/
theorem univariateFixedCircuit_mem_specialUnitaryGroup (α : ℝ) (L : ℕ)
    (θ φ : Fin L → ℝ) (θ₀ φ₀ lam x : ℝ) :
    univariateFixedCircuit α L θ φ θ₀ φ₀ lam x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  mul_mem
    (matProd_mem_specialUnitaryGroup (fun _ ↦
      mul_mem (mul_mem (rotZ_mem_specialUnitaryGroup _) (rotY_mem_specialUnitaryGroup _))
        (rotZ_mem_specialUnitaryGroup _)))
    (mul_mem (mul_mem (rotZ_mem_specialUnitaryGroup _) (rotY_mem_specialUnitaryGroup _))
      (rotZ_mem_specialUnitaryGroup _))

/-- `tunableCircuit` lies in `SU(2)`. -/
theorem tunableCircuit_mem_specialUnitaryGroup {m : ℕ} (L : ℕ)
    (θ φ : Fin L → ℝ) (w : Fin L → Fin m → ℝ) (θ₀ φ₀ lam : ℝ) (x : Fin m → ℝ) :
    tunableCircuit L θ φ w θ₀ φ₀ lam x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  mul_mem
    (matProd_mem_specialUnitaryGroup (fun _ ↦
      mul_mem (mul_mem (rotZ_mem_specialUnitaryGroup _) (rotY_mem_specialUnitaryGroup _))
        (rotZ_mem_specialUnitaryGroup _)))
    (mul_mem (mul_mem (rotZ_mem_specialUnitaryGroup _) (rotY_mem_specialUnitaryGroup _))
      (rotZ_mem_specialUnitaryGroup _))

/-- `multiFixedCircuit` lies in `SU(2)`. -/
theorem multiFixedCircuit_mem_specialUnitaryGroup (α : ℝ) {m : ℕ} (L N : ℕ)
    (θ φ : Fin L → Fin m → Fin N → ℝ) (θ₀ φ₀ lam : ℝ) (x : Fin m → ℝ) :
    multiFixedCircuit α L N θ φ θ₀ φ₀ lam x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  mul_mem
    (matProd_mem_specialUnitaryGroup (fun j ↦
      matProd_mem_specialUnitaryGroup (fun k ↦
        oneGateBlock_mem_specialUnitaryGroup α N (θ j k) (φ j k) (x k))))
    (mul_mem (mul_mem (rotZ_mem_specialUnitaryGroup _) (rotY_mem_specialUnitaryGroup _))
      (rotZ_mem_specialUnitaryGroup _))

/-- Evaluation of `oneGateBlock` at `α = π` flips sign by `(-1)^N` between `x = 0` and `x = 1`. -/
theorem oneGateBlock_pi_one (N : ℕ) (θ φ : Fin N → ℝ) :
    oneGateBlock Real.pi N θ φ 1 = ((-1 : ℂ) ^ N) • oneGateBlock Real.pi N θ φ 0 := by
  have hstep : ∀ n : Fin N,
      rotZ (θ n) * rotY (φ n) * rotZ (Real.pi * 1) =
        (-1 : ℂ) • (rotZ (θ n) * rotY (φ n) * rotZ (Real.pi * 0)) := by
    intro n
    simp [mul_one, mul_zero, rotZ_pi, rotZ_zero]
  simpa [oneGateBlock, hstep] using
    matProd_smul N (-1 : ℂ) (fun n ↦ rotZ (θ n) * rotY (φ n) * rotZ (Real.pi * 0))

/-- Evaluation of `univariateFixedCircuit (2 * π)` shifts by `(-1)^L` under `x ↦ x + 1/2`. -/
theorem univariateFixedCircuit_twoPi_add_half (L : ℕ)
    (θ φ : Fin L → ℝ) (θ₀ φ₀ lam x : ℝ) :
    univariateFixedCircuit (2 * Real.pi) L θ φ θ₀ φ₀ lam (x + 1 / 2) =
      ((-1 : ℂ) ^ L) • univariateFixedCircuit (2 * Real.pi) L θ φ θ₀ φ₀ lam x := by
  have hstep : ∀ j : Fin L,
      rotZ (θ j) * rotY (φ j) * rotZ (2 * Real.pi * (x + 1 / 2)) =
        (-1 : ℂ) • (rotZ (θ j) * rotY (φ j) * rotZ (2 * Real.pi * x)) := by
    intro j
    have harg : 2 * Real.pi * (x + 1 / 2) = 2 * Real.pi * x + Real.pi := by ring
    rw [harg, rotZ_add_pi, Matrix.mul_neg, neg_one_smul]
  simp only [univariateFixedCircuit, hstep]
  rw [matProd_smul, Matrix.smul_mul]

/-! ### Multi-Qubit Encoding Gates and Circuits (`def.dru_fixed_large`) -/

/-- Dense diagonal encoding gate `V_m(x) = ⨁_{k=1}^m e^{i π x_k σ_z / 2} ∈ SU(2m)`
(`eq.multi`, `main.tex:344-346`). -/
noncomputable def denseEncodingGate (m : ℕ) (x : Fin m → ℝ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  Matrix.diagonal (fun idx : Fin (2 * m) ↦
    let k : Fin m := ⟨idx.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    if idx.val % 2 = 0 then Complex.exp (I * (Real.pi * x k / 2))
    else Complex.exp (-(I * (Real.pi * x k / 2))))

/-- Condensed diagonal encoding gate `V'_m(x) ∈ SU(m + 1)`
(`eq.encoding_multidimension`, `main.tex:952-961`): diagonal entries
`e^{i π x_1 / m}, ..., e^{i π x_m / m}, e^{-i (π / m) ∑ x_k}`. -/
noncomputable def condensedEncodingGate (m : ℕ) (x : Fin m → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.diagonal (fun idx : Fin (m + 1) ↦
    if h : idx.val < m then
      Complex.exp (I * (Real.pi * x ⟨idx.val, h⟩ / m))
    else
      Complex.exp (-(I * (Real.pi * (∑ k : Fin m, x k) / m))))

/-- `denseEncodingGate m x` belongs to `SU(2m)`. -/
theorem denseEncodingGate_mem_specialUnitaryGroup (m : ℕ) (x : Fin m → ℝ) :
    denseEncodingGate m x ∈ Matrix.specialUnitaryGroup (Fin (2 * m)) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    rw [Matrix.star_eq_conjTranspose, denseEncodingGate, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, Complex.star_def]
      split_ifs <;>
        · rw [← Complex.exp_conj, ← Complex.exp_add]
          simp [map_ofNat]
    · simp [hij]
  · rw [denseEncodingGate, Matrix.det_diagonal]
    have hpair : ∀ k : Fin m,
        (if (2 * k.val) % 2 = 0 then Complex.exp (I * (Real.pi * x ⟨(2 * k.val) / 2,
            Nat.div_lt_of_lt_mul (by omega)⟩ / 2))
          else Complex.exp (-(I * (Real.pi * x ⟨(2 * k.val) / 2,
            Nat.div_lt_of_lt_mul (by omega)⟩ / 2)))) *
        (if (2 * k.val + 1) % 2 = 0 then Complex.exp (I * (Real.pi * x ⟨(2 * k.val + 1) / 2,
            Nat.div_lt_of_lt_mul (by omega)⟩ / 2))
          else Complex.exp (-(I * (Real.pi * x ⟨(2 * k.val + 1) / 2,
            Nat.div_lt_of_lt_mul (by omega)⟩ / 2)))) = 1 := by
      intro k
      have h0 : (2 * k.val) % 2 = 0 := by omega
      have h1 : (2 * k.val + 1) % 2 ≠ 0 := by omega
      have hd0 : (⟨(2 * k.val) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin m) = k := by
        apply Fin.ext; dsimp; omega
      have hd1 : (⟨(2 * k.val + 1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin m) = k := by
        apply Fin.ext; dsimp; omega
      simp only [h0, h1, ↓reduceIte, hd0, hd1, ← Complex.exp_add]
      simp
    let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
      { toFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
        invFun := fun i ↦ (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
        left_inv := fun ⟨a, b⟩ ↦ by ext <;> simp <;> omega
        right_inv := fun i ↦ by ext; simp; omega }
    rw [← Equiv.prod_comp e]
    rw [Fintype.prod_prod_type]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    rw [Fin.prod_univ_two]
    simpa [e] using hpair k

/-- `condensedEncodingGate m x` belongs to `SU(m + 1)`. -/
theorem condensedEncodingGate_mem_specialUnitaryGroup (m : ℕ) (x : Fin m → ℝ) :
    condensedEncodingGate m x ∈ Matrix.specialUnitaryGroup (Fin (m + 1)) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    rw [Matrix.star_eq_conjTranspose, condensedEncodingGate, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, Complex.star_def]
      split_ifs <;>
        · rw [← Complex.exp_conj, ← Complex.exp_add]
          simp
    · simp [hij]
  · rw [condensedEncodingGate, Matrix.det_diagonal, Fin.prod_univ_castSucc]
    have hlast : ¬ (Fin.last m).val < m := by simp
    simp only [hlast, ↓reduceDIte]
    have hcast : ∀ k : Fin m,
        (if h : k.castSucc.val < m then
            Complex.exp (I * (Real.pi * x ⟨k.castSucc.val, h⟩ / m))
          else
            Complex.exp (-(I * (Real.pi * (∑ j : Fin m, x j) / m)))) =
          Complex.exp (I * (Real.pi * x k / m)) := by
      intro k
      have hk : k.castSucc.val < m := k.isLt
      simp only [hk, ↓reduceDIte]
      rfl
    simp_rw [hcast, ← Complex.exp_sum, ← Complex.exp_add]
    have hsum : (∑ k : Fin m, I * (↑Real.pi * ↑(x k) / ↑m)) +
        -(I * (↑Real.pi * ↑(∑ k : Fin m, x k) / ↑m)) = 0 := by
      rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
      simp [mul_div_assoc]
    rw [hsum, Complex.exp_zero]

/-- Multi-qubit fixed-encoding circuit `U_L(Θ, Φ, λ; x) = (∏_{j=1}^L R_j V(x)) R_0 V(λ)`
(`def.dru_fixed_large`, `eq.dru_fixed_large`, `main.tex:349-357`), parameterized by
`R_j ∈ SU(d)` and an encoding gate `V : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℂ`. -/
noncomputable def multiQubitCircuit {m d : ℕ}
    (V : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℂ) (L : ℕ)
    (R : Fin L → Matrix.specialUnitaryGroup (Fin d) ℂ)
    (R₀ : Matrix.specialUnitaryGroup (Fin d) ℂ)
    (lam x : Fin m → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  matProd L (fun j ↦ (R j : Matrix (Fin d) (Fin d) ℂ) * V x) *
    ((R₀ : Matrix (Fin d) (Fin d) ℂ) * V lam)

/-- Product formula for `multiQubitCircuit`. -/
theorem multiQubitCircuit_eq {m d : ℕ}
    (V : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℂ) (L : ℕ)
    (R : Fin L → Matrix.specialUnitaryGroup (Fin d) ℂ)
    (R₀ : Matrix.specialUnitaryGroup (Fin d) ℂ)
    (lam x : Fin m → ℝ) :
    multiQubitCircuit V L R R₀ lam x =
      matProd L (fun j ↦ (R j : Matrix (Fin d) (Fin d) ℂ) * V x) *
        ((R₀ : Matrix (Fin d) (Fin d) ℂ) * V lam) := by rfl

/-- Diagonal formula for `denseEncodingGate`. -/
theorem denseEncodingGate_eq_diagonal (m : ℕ) (x : Fin m → ℝ) :
    denseEncodingGate m x =
      Matrix.diagonal (fun idx : Fin (2 * m) ↦
        let k : Fin m := ⟨idx.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
        if idx.val % 2 = 0 then Complex.exp (I * (Real.pi * x k / 2))
        else Complex.exp (-(I * (Real.pi * x k / 2)))) := by rfl

/-- Diagonal formula for `condensedEncodingGate`. -/
theorem condensedEncodingGate_eq_diagonal (m : ℕ) (x : Fin m → ℝ) :
    condensedEncodingGate m x =
      Matrix.diagonal (fun idx : Fin (m + 1) ↦
        if h : idx.val < m then
          Complex.exp (I * (Real.pi * x ⟨idx.val, h⟩ / m))
        else
          Complex.exp (-(I * (Real.pi * (∑ k : Fin m, x k) / m)))) := by rfl

/-- Number of qubits `⌈log₂ d⌉` needed to host a `d`-dimensional Hilbert space. -/
def qubitCount (d : ℕ) : ℕ := Nat.clog 2 d

/-- Definitional formula for `qubitCount`. -/
theorem qubitCount_eq (d : ℕ) : qubitCount d = Nat.clog 2 d := by rfl

/-- `d ≤ 2 ^ (qubitCount d)` for every `d`. -/
theorem le_two_pow_qubitCount (d : ℕ) : d ≤ 2 ^ qubitCount d :=
  Nat.le_pow_clog (by norm_num : 1 < 2) d

/-- Embedding a `d × d` matrix into a `D × D` matrix by padding with the identity. -/
def padWithIdentity {d D : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of (fun i j : Fin D ↦
    if hi : i.val < d then
      if hj : j.val < d then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if i = j then 1 else 0)

/-- `padWithIdentity` preserves matrix multiplication when `d ≤ D`. -/
theorem padWithIdentity_mul {d D : ℕ} (h : d ≤ D) (A B : Matrix (Fin d) (Fin d) ℂ) :
    padWithIdentity (D := D) (A * B) = padWithIdentity A * padWithIdentity B := by
  ext i j
  simp only [padWithIdentity, Matrix.of_apply, Matrix.mul_apply]
  by_cases hi : i.val < d
  · by_cases hj : j.val < d
    · simp only [hi, hj, ↓reduceDIte]
      symm
      have hsub : Finset.univ.filter (fun k : Fin D ↦ k.val < d) ⊆ Finset.univ :=
        Finset.filter_subset _ _
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_bij (fun k hk ↦ ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
        · intro k _
          exact ⟨⟨k.val, lt_of_lt_of_le k.isLt h⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩
        · intro k hk
          have hk' : k.val < d := (Finset.mem_filter.mp hk).2
          simp [hk']
      · intro k _ hk
        have hk' : ¬ k.val < d := by simpa using hk
        simp [hk']
    · simp only [hi, hj, ↓reduceDIte]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k.val < d
      · simp [hk]
      · simp [hk]
  · simp only [hi, ↓reduceDIte]
    symm
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem

/-- Entrywise evaluation of `padWithIdentity`. -/
theorem padWithIdentity_apply {d D : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (i j : Fin D) :
    padWithIdentity (D := D) A i j =
      if hi : i.val < d then
        if hj : j.val < d then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if i = j then 1 else 0 := by rfl

/-- `padWithIdentity` preserves the `(0, 0)` output entry when `0 < d`. -/
theorem padWithIdentity_apply_00 {d D : ℕ} [NeZero d] [NeZero D]
    (A : Matrix (Fin d) (Fin d) ℂ) :
    padWithIdentity (D := D) A 0 0 = A 0 0 := by
  have h0 : (0 : Fin D).val < d := Nat.pos_of_ne_zero (NeZero.ne d)
  simp only [padWithIdentity, Matrix.of_apply, h0, ↓reduceDIte]
  rfl

/-- `padWithIdentity` commutes with conjugate transpose. -/
theorem padWithIdentity_conjTranspose {d D : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (padWithIdentity (D := D) A)ᴴ = padWithIdentity Aᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, padWithIdentity, Matrix.of_apply]
  by_cases hi : i.val < d <;> by_cases hj : j.val < d
  · simp [hi, hj]
  · have hne : j ≠ i := fun heq ↦ hj (heq ▸ hi)
    simp [hi, hj, hne]
  · have hne : i ≠ j := fun heq ↦ hi (heq ▸ hj)
    simp [hi, hj, hne]
  · simp only [hi, hj, ↓reduceDIte, eq_comm (a := j) (b := i)]
    split_ifs <;> simp

/-- `padWithIdentity` maps the identity matrix to the identity matrix. -/
theorem padWithIdentity_one {d D : ℕ} :
    padWithIdentity (D := D) (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext i j
  by_cases hi : i.val < d <;> by_cases hj : j.val < d
  · simp [padWithIdentity, hi, hj, Matrix.one_apply, Fin.ext_iff]
  · have hij : i ≠ j := fun heq ↦ hj (heq ▸ hi)
    simp [padWithIdentity, hi, hj, hij]
  · have hij : i ≠ j := fun heq ↦ hi (heq.symm ▸ hj)
    simp [padWithIdentity, hi, hij]
  · simp [padWithIdentity, hi, Matrix.one_apply]

/-- `padWithIdentity` maps `U(d)` into `U(D)`. -/
theorem padWithIdentity_mem_unitaryGroup {d D : ℕ} (h : d ≤ D)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    padWithIdentity (D := D) A ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA ⊢
  rw [Matrix.star_eq_conjTranspose, padWithIdentity_conjTranspose, ← padWithIdentity_mul h,
    ← Matrix.star_eq_conjTranspose, hA, padWithIdentity_one]

/-- `padWithIdentity` maps `SU(d)` into `SU(D)`. -/
theorem padWithIdentity_mem_specialUnitaryGroup {d D : ℕ} (h : d ≤ D)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A ∈ Matrix.specialUnitaryGroup (Fin d) ℂ) :
    padWithIdentity (D := D) A ∈ Matrix.specialUnitaryGroup (Fin D) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff] at hA ⊢
  refine ⟨padWithIdentity_mem_unitaryGroup h hA.1, ?_⟩
  · let e : Fin d ⊕ Fin (D - d) ≃ Fin D :=
      (finSumFinEquiv).trans (finCongr (Nat.add_sub_of_le h))
    have hreindex : (padWithIdentity (D := D) A).submatrix e e =
        Matrix.fromBlocks A (0 : Matrix (Fin d) (Fin (D - d)) ℂ) 0 1 := by
      ext (i | i) (j | j)
      · simp [e, padWithIdentity, i.isLt, j.isLt]
      · have hj : ¬ (d + j.val) < d := by omega
        simp [e, padWithIdentity, i.isLt, hj]
      · have hi : ¬ (d + i.val) < d := by omega
        have hi_lt : d + i.val < D := by have := i.isLt; omega
        have hj_lt : j.val < D := lt_of_lt_of_le j.isLt h
        have hne : (⟨d + i.val, hi_lt⟩ : Fin D) ≠ ⟨j.val, hj_lt⟩ := by
          intro heq; have hval := congr_arg Fin.val heq; dsimp at hval; have := j.isLt; omega
        simp only [Matrix.submatrix_apply, e, Equiv.trans_apply, finSumFinEquiv_apply_right,
          finSumFinEquiv_apply_left, finCongr_apply, padWithIdentity, Matrix.of_apply,
          Fin.val_cast, Fin.val_natAdd, hi, ↓reduceDIte, Matrix.fromBlocks_apply₂₁,
          Matrix.zero_apply]
        have hne' : (Fin.natAdd d i).cast (Nat.add_sub_of_le h) ≠
            (Fin.castAdd (D - d) j).cast (Nat.add_sub_of_le h) := by
          intro heq; apply hne; apply Fin.ext; simpa using congr_arg Fin.val heq
        simp [hne']
      · have hi : ¬ (d + i.val) < d := by omega
        simp only [Matrix.submatrix_apply, e, Equiv.trans_apply, finSumFinEquiv_apply_right,
          finCongr_apply, padWithIdentity, Matrix.of_apply, Fin.val_cast, Fin.val_natAdd, hi,
          ↓reduceDIte, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
        congr 1
        simp [Fin.ext_iff]
    have hdet_eq : (padWithIdentity (D := D) A).det =
        ((padWithIdentity (D := D) A).submatrix e e).det := by
      simp
    rw [hdet_eq, hreindex, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, hA.2]

/-! ### Frobenius Norm, Spectral Norm, and Unitary Telescoping (`eq.telescopit`) -/

/-- The Frobenius norm `‖A‖_F = √(∑_{i,j} |A_{ij}|²)` (`main.tex:639`). -/
noncomputable def frobeniusNorm {n : Type*} [Fintype n] (A : Matrix n n ℂ) : ℝ :=
  Real.sqrt (∑ i : n, ∑ j : n, ‖A i j‖ ^ 2)

/-- The spectral (`∞`-Schatten) norm `‖A‖_∞` of a complex matrix. -/
noncomputable def spectralNorm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A‖

/-- Nonnegativity of the Frobenius norm. -/
theorem frobeniusNorm_nonneg {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    0 ≤ frobeniusNorm A :=
  Real.sqrt_nonneg _

/-- Squared Frobenius norm equals the sum of squared entry norms. -/
theorem frobeniusNorm_sq {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    frobeniusNorm A ^ 2 = ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Trace characterization `‖A‖_F = √(Re Tr(Aᴴ A))` (`main.tex:639`). -/
theorem frobeniusNorm_eq_sqrt_trace {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    frobeniusNorm A = Real.sqrt ((Aᴴ * A).trace).re := by
  unfold frobeniusNorm
  congr 1
  rw [Matrix.trace, Finset.sum_comm]
  simp only [Matrix.diag_apply, Complex.re_sum, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

open scoped Matrix.Norms.Frobenius in
/-- Agreement of `frobeniusNorm` with Mathlib's scoped Frobenius norm `Matrix.Norms.Frobenius`. -/
theorem frobeniusNorm_eq_norm {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    frobeniusNorm A = ‖A‖ := by
  rw [Matrix.frobenius_norm_def, frobeniusNorm, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two]

/-- Triangle inequality for the Frobenius norm. -/
theorem frobeniusNorm_add_le {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := n) (n := n) (α := ℂ)
  rw [frobeniusNorm_eq_norm, frobeniusNorm_eq_norm, frobeniusNorm_eq_norm]
  exact norm_add_le A B

/-- Symmetry `‖A - B‖_F = ‖B - A‖_F`. -/
theorem frobeniusNorm_sub_comm {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    frobeniusNorm (A - B) = frobeniusNorm (B - A) := by
  unfold frobeniusNorm
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [norm_sub_rev]

/-- `frobeniusNorm (-A) = frobeniusNorm A`. -/
@[simp]
theorem frobeniusNorm_neg {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    frobeniusNorm (-A) = frobeniusNorm A := by
  unfold frobeniusNorm
  simp

/-- `frobeniusNorm 0 = 0`. -/
@[simp]
theorem frobeniusNorm_zero {n : Type*} [Fintype n] :
    frobeniusNorm (0 : Matrix n n ℂ) = 0 := by
  unfold frobeniusNorm
  simp

/-- Every entry norm is bounded by the Frobenius norm. -/
theorem norm_apply_le_frobeniusNorm {n : Type*} [Fintype n] (A : Matrix n n ℂ) (i j : n) :
    ‖A i j‖ ≤ frobeniusNorm A := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := n) (n := n) (α := ℂ)
  rw [frobeniusNorm_eq_norm]
  exact Matrix.norm_apply_le_frobenius_norm A i j

/-- Left unitary invariance of the Frobenius norm. -/
theorem frobeniusNorm_mul_left_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    frobeniusNorm (U * A) = frobeniusNorm A := by
  have hU' : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hU
  rw [frobeniusNorm_eq_sqrt_trace, frobeniusNorm_eq_sqrt_trace, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, hU', Matrix.one_mul]

/-- Right unitary invariance of the Frobenius norm. -/
theorem frobeniusNorm_mul_right_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    frobeniusNorm (A * U) = frobeniusNorm A := by
  have hU' : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hU
  rw [frobeniusNorm_eq_sqrt_trace, frobeniusNorm_eq_sqrt_trace, Matrix.conjTranspose_mul,
    Matrix.mul_assoc Uᴴ, Matrix.trace_mul_comm Uᴴ, Matrix.mul_assoc Aᴴ, Matrix.mul_assoc A U Uᴴ,
    hU', Matrix.mul_one]

/-- Spectral norm is bounded by Frobenius norm (`main.tex:825`). -/
theorem spectralNorm_le_frobeniusNorm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    spectralNorm A ≤ frobeniusNorm A := by
  unfold spectralNorm
  refine ContinuousLinearMap.opNorm_le_bound _ (frobeniusNorm_nonneg A) fun v ↦ ?_
  have hv_nonneg : 0 ≤ ‖v‖ := norm_nonneg v
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (frobeniusNorm_nonneg A) hv_nonneg), mul_pow,
    frobeniusNorm_sq]
  have hnorm_lhs : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A v‖ ^ 2 =
      ∑ i : n, ‖∑ j : n, A i j * v.ofLp j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rfl
  have hnorm_v : ‖v‖ ^ 2 = ∑ j : n, ‖v.ofLp j‖ ^ 2 := EuclideanSpace.norm_sq_eq v
  rw [hnorm_lhs, hnorm_v, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc ‖∑ j : n, A i j * v.ofLp j‖ ^ 2
      ≤ (∑ j : n, ‖A i j * v.ofLp j‖) ^ 2 := by
        gcongr
        exact norm_sum_le _ _
    _ = (∑ j : n, ‖A i j‖ * ‖v.ofLp j‖) ^ 2 := by simp_rw [norm_mul]
    _ ≤ (∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖v.ofLp j‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖v.ofLp j‖)

/-- Hölder / entry bound `|A 0 0| ≤ ‖A‖_∞` (`main.tex:812`). -/
theorem norm_apply_le_spectralNorm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (i j : n) :
    ‖A i j‖ ≤ spectralNorm A := by
  let ej : EuclideanSpace ℂ n := EuclideanSpace.single j 1
  have hej : ‖ej‖ = 1 := by simp [ej]
  have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) ej
  rw [hej, mul_one] at hle
  have hcoord : ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A ej).ofLp i‖ ≤
      ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A ej‖ :=
    PiLp.norm_apply_le _ i
  have hval : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A ej).ofLp i = A i j := by
    change ∑ k : n, A i k * (EuclideanSpace.single j (1 : ℂ)).ofLp k = A i j
    simp
  rw [hval] at hcoord
  exact hcoord.trans hle

/-- Unitary product telescoping bound (`eq.telescopit`, `main.tex:818`) in Frobenius norm:
`‖u U - v V‖_F ≤ ‖u - v‖_F + ‖U - V‖_F` for unitaries `v, U`. -/
theorem frobeniusNorm_mul_sub_mul_le {n : Type*} [Fintype n] [DecidableEq n]
    {u v U V : Matrix n n ℂ}
    (hv : v ∈ Matrix.unitaryGroup n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    frobeniusNorm (u * U - v * V) ≤ frobeniusNorm (u - v) + frobeniusNorm (U - V) := by
  have hsplit : u * U - v * V = (u - v) * U + v * (U - V) := by
    simp [sub_mul, mul_sub]
  rw [hsplit]
  calc frobeniusNorm ((u - v) * U + v * (U - V))
      ≤ frobeniusNorm ((u - v) * U) + frobeniusNorm (v * (U - V)) := frobeniusNorm_add_le _ _
    _ = frobeniusNorm (u - v) + frobeniusNorm (U - V) := by
        rw [frobeniusNorm_mul_right_unitary hU, frobeniusNorm_mul_left_unitary hv]

/-- Iterated unitary telescoping bound for `matProd` (`main.tex:823`). -/
theorem frobeniusNorm_matProd_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    (L : ℕ) {A B : Fin L → Matrix n n ℂ}
    (hA : ∀ j, A j ∈ Matrix.unitaryGroup n ℂ)
    (hB : ∀ j, B j ∈ Matrix.unitaryGroup n ℂ) :
    frobeniusNorm (matProd L A - matProd L B) ≤ ∑ j : Fin L, frobeniusNorm (A j - B j) := by
  induction L with
  | zero => simp [matProd]
  | succ L ih =>
    simp only [matProd, Fin.sum_univ_castSucc]
    have hprodA : matProd L (fun i ↦ A i.castSucc) ∈ Matrix.unitaryGroup n ℂ :=
      matProd_mem_unitaryGroup (fun i ↦ hA i.castSucc)
    calc frobeniusNorm (A (Fin.last L) * matProd L (fun i ↦ A i.castSucc) -
            B (Fin.last L) * matProd L (fun i ↦ B i.castSucc))
        ≤ frobeniusNorm (A (Fin.last L) - B (Fin.last L)) +
            frobeniusNorm (matProd L (fun i ↦ A i.castSucc) -
              matProd L (fun i ↦ B i.castSucc)) :=
          frobeniusNorm_mul_sub_mul_le (hB (Fin.last L)) hprodA
      _ ≤ frobeniusNorm (A (Fin.last L) - B (Fin.last L)) +
            ∑ i : Fin L, frobeniusNorm (A i.castSucc - B i.castSucc) := by
          gcongr
          exact ih (fun i ↦ hA i.castSucc) (fun i ↦ hB i.castSucc)
      _ = ∑ i : Fin L, frobeniusNorm (A i.castSucc - B i.castSucc) +
            frobeniusNorm (A (Fin.last L) - B (Fin.last L)) := add_comm _ _

/-- Key `SU(2)` Frobenius-error bound from the proof of Lemma A1 (`main.tex:690-700`):
for `U ∈ SU(2)` with `P = U 0 0` and unit-modulus target `z` (`‖z‖ = 1`),
`‖U - diag(z, conj z)‖_F ≤ √(2 * (‖z - P‖² + 2 ‖z - P‖))`. -/
theorem frobeniusNorm_su2_sub_diag_le {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    frobeniusNorm (U - Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then z else conj z)) ≤
      Real.sqrt (2 * (‖z - U 0 0‖ ^ 2 + 2 * ‖z - U 0 0‖)) := by
  obtain ⟨h01, h11, hnorm⟩ := su2_entries hU
  have hQ : ‖U 1 0‖ ^ 2 ≤ 2 * ‖z - U 0 0‖ := by
    have hP_le : ‖U 0 0‖ ≤ 1 := by nlinarith [sq_nonneg ‖U 1 0‖, norm_nonneg (U 0 0)]
    have htri : 1 - ‖U 0 0‖ ≤ ‖z - U 0 0‖ := by
      have h1 := norm_sub_norm_le z (U 0 0)
      linarith [hz]
    have hsq : ‖U 1 0‖ ^ 2 = (1 - ‖U 0 0‖) * (1 + ‖U 0 0‖) := by linarith
    nlinarith [norm_nonneg (U 0 0)]
  have hsum :
      ∑ i : Fin 2, ∑ j : Fin 2,
        ‖(U - Matrix.diagonal (fun r : Fin 2 ↦ if r = 0 then z else conj z)) i j‖ ^ 2 =
      2 * (‖z - U 0 0‖ ^ 2 + ‖U 1 0‖ ^ 2) := by
    simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.diagonal_apply, Fin.isValue,
      ite_true, ite_false, Fin.reduceEq, sub_zero, h01, h11, norm_neg, Complex.norm_conj]
    have hconj : ‖conj (U 0 0) - conj z‖ = ‖z - U 0 0‖ := by
      rw [← map_sub, Complex.norm_conj, norm_sub_rev]
    rw [hconj, norm_sub_rev (U 0 0) z]
    ring
  rw [frobeniusNorm, hsum]
  exact Real.sqrt_le_sqrt (by linarith)

/-! ### Cesàro Means (`main.tex:653-662`) -/

/-- The `N`-th Cesàro mean `P_N(f)(x) = ∑_{k=-N}^N ((N + 1 - |k|) / (N + 1)) c_k e^{2πikx/T}`
of a periodic function `f : AddCircle T → ℂ` (`main.tex:653-662`, with the standard `0 ≤ n ≤ N`
summation range and general period `T > 0`). -/
noncomputable def cesaroMean {T : ℝ} [Fact (0 < T)] (N : ℕ) (f : AddCircle T → ℂ)
    (x : AddCircle T) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    (((N + 1 - k.natAbs : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)) *
      fourierCoeff f k * fourier k x

/-- Explicit Fourier-sum formula for `cesaroMean`. -/
theorem cesaroMean_eq_sum {T : ℝ} [Fact (0 < T)] (N : ℕ) (f : AddCircle T → ℂ)
    (x : AddCircle T) :
    cesaroMean N f x =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (((N + 1 - k.natAbs : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)) *
          fourierCoeff f k * fourier k x := by
  rfl

/-- The Cesàro mean equals the average of the `0`-th through `N`-th symmetric Fourier partial
sums `P_N(f)(x) = (1 / (N + 1)) ∑_{n=0}^N ∑_{k=-n}^n c_k e^{2πikx/T}`. -/
theorem cesaroMean_eq_avg_partial_sums {T : ℝ} [Fact (0 < T)] (N : ℕ) (f : AddCircle T → ℂ)
    (x : AddCircle T) :
    cesaroMean N f x =
      (((N + 1 : ℕ) : ℂ)⁻¹) *
        ∑ n ∈ Finset.range (N + 1),
          ∑ k ∈ Finset.Icc (-(n : ℤ)) n, fourierCoeff f k * fourier k x := by
  unfold cesaroMean
  have hswap :
      ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n, fourierCoeff f k * fourier k x =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        ((N + 1 - k.natAbs : ℕ) : ℂ) * (fourierCoeff f k * fourier k x) := by
    let g : ℤ → ℂ := fun k ↦ fourierCoeff f k * fourier k x
    calc ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.Icc (-(n : ℤ)) n, g k
        = ∑ n ∈ Finset.range (N + 1),
            ∑ k ∈ Finset.Icc (-(N : ℤ)) N, if k.natAbs ≤ n then g k else 0 := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext k
          simp only [Finset.mem_Icc, Finset.mem_filter]
          constructor
          · intro ⟨h1, h2⟩
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            omega
          · intro ⟨_, hle⟩
            omega
      _ = ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            ∑ n ∈ Finset.range (N + 1), if k.natAbs ≤ n then g k else 0 := Finset.sum_comm
      _ = ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ((N + 1 - k.natAbs : ℕ) : ℂ) * g k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkN : k.natAbs ≤ N := by
            have ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
            omega
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hset : Finset.filter (fun n ↦ k.natAbs ≤ n) (Finset.range (N + 1)) =
              Finset.Ico k.natAbs (N + 1) := by
            ext n
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
            tauto
          rw [hset]
          simp
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end Papers.arxiv_2411_19152
