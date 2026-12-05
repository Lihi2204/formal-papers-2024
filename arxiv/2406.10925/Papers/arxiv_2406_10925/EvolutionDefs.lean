module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Ru Lee, "Determination of the
   Hamiltonian from the Equations of Motion with Illustration from Examples", arXiv:2406.10925
   (v1), https://arxiv.org/abs/2406.10925. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_10925/README.md.
-/

public import Papers.arxiv_2406_10925.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Admissible Evolution Systems, Second-Order Equations of Motion, and Subgroup `P`

Foundational predicates and ODE reductions for Chung-Ru Lee, *Determination of the Hamiltonian
from the Equations of Motion with Illustration from Examples* (`arXiv:2406.10925v1`):

- **Hamiltonian criterion predicates**: `AllowsHamiltonian M` (existence of a constant symplectic
  form $\omega$ and symmetric matrix $S$ whose Hamiltonian vector field equals $\xi \mapsto M\xi$,
  proved equivalent to $M = A S$ with $A$ alternating and invertible and $S$ symmetric) and
  `AllowsCanonicalHamiltonian M` (equipped with the canonical symplectic form
  $\omega_{\mathrm{can}}$).
- **Admissible evolution systems and second-order equations of motion**: `IsAdmissible M`
  ($M \in \mathrm{GL}_{2n}(\mathbb{R})$ and $M_{21} \in \mathrm{GL}_n(\mathbb{R})$), the
  associated second-order coefficient matrices `motionB1 M` and `motionB2 M` for
  $\ddot{\mathbf{x}} - B_1 \dot{\mathbf{x}} - B_2 \mathbf{x} = 0$, the standard companion
  evolution matrix `stdEvolutionMatrix B₁ B₂`, equivalence between first-order evolutionary
  solutions $\dot{\xi} = M\xi$ and second-order trajectories when $M_{21}$ is invertible, and the
  upper-triangular block subgroup `upperBlockSubgroup n` ($P \le \mathrm{GL}_{2n}(\mathbb{R})$)
  inducing $P$-conjugacy `IsPConj`.

## Main declarations

- `Papers.arxiv_2406_10925.AllowsHamiltonian`,
  `Papers.arxiv_2406_10925.allowsHamiltonian_iff_exists_isAlternating_isUnit_isSymm`,
  `Papers.arxiv_2406_10925.AllowsCanonicalHamiltonian`,
  `Papers.arxiv_2406_10925.allowsCanonicalHamiltonian_iff`
- `Papers.arxiv_2406_10925.IsAdmissible`, `Papers.arxiv_2406_10925.motionB1`,
  `Papers.arxiv_2406_10925.motionB2`, `Papers.arxiv_2406_10925.stdEvolutionMatrix`
- `Papers.arxiv_2406_10925.SatisfiesFirstOrderEvolution`,
  `Papers.arxiv_2406_10925.SatisfiesSecondOrderMotion`,
  `Papers.arxiv_2406_10925.satisfiesSecondOrderMotion_of_firstOrder`,
  `Papers.arxiv_2406_10925.exists_firstOrder_of_satisfiesSecondOrderMotion`
- `Papers.arxiv_2406_10925.upperBlockGL`, `Papers.arxiv_2406_10925.upperBlockSubgroup`,
  `Papers.arxiv_2406_10925.IsPConj`

## Source correspondence

- `main.tex`:
  - Lines 210–223: `SatisfiesFirstOrderEvolution`,
    `SatisfiesSecondOrderMotion`, `motionB1`, `motionB2`, `AllowsHamiltonian`,
    `allowsHamiltonian_iff_exists_isAlternating_isUnit_isSymm`.
  - Lines 224–229 (Definition 2.1): `IsAdmissible`.
  - Lines 246–249 (`M_std`): `stdEvolutionMatrix`, `isUnit_stdEvolutionMatrix_iff`.
  - Lines 271, 415 (`H_can`): `AllowsCanonicalHamiltonian`, `allowsCanonicalHamiltonian_iff`.
  - Lines 360–372 (`P` subgroup and ODE association): `upperBlockGL`, `upperBlockSubgroup`,
    `IsPConj`, `satisfiesSecondOrderMotion_of_firstOrder`,
    `exists_firstOrder_of_satisfiesSecondOrderMotion`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2406_10925

open Matrix

/-! ### Hamiltonian structure predicates (`AllowsHamiltonian` and `AllowsCanonicalHamiltonian`) -/

/-- A linear evolutionary system $\dot{\xi} = M\xi$ on `PhaseSpace n` *allows a (quadratic)
Hamiltonian $H$ with accompanied constant symplectic structure $\omega$* (`main.tex` lines 220–236)
if there exist a linear symplectic form $\omega$ on `PhaseSpace n` and a symmetric matrix
$S \in M_{2n}(\mathbb{R})$ such that $\mathbf{X}_{H_S}(\xi) = M\xi$ for all $\xi$, where
$H_S(\xi) = \frac{1}{2}\xi^T S\xi$. -/
def AllowsHamiltonian {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : Prop :=
  ∃ (ω : TauCeti.SymplecticForm (PhaseSpace n))
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
    S.IsSymm ∧ ∀ ξ : PhaseSpace n, hamiltonianVec ω (quadraticHamiltonian S) ξ = M *ᵥ ξ

theorem allowsHamiltonian_def {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    AllowsHamiltonian M =
      ∃ (ω : TauCeti.SymplecticForm (PhaseSpace n))
        (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
        S.IsSymm ∧ ∀ ξ : PhaseSpace n, hamiltonianVec ω (quadraticHamiltonian S) ξ = M *ᵥ ξ := by
  rfl

/-- Equivalence between `AllowsHamiltonian M` and the matrix factorization criterion (`main.tex`
lines 221–223): a linear system $\dot{\xi} = M\xi$ allows a quadratic Hamiltonian with a constant
symplectic structure $\omega$ if and only if $M = A S$ for some invertible alternating matrix $A$
(namely $A = \underline{\omega}^{-1}$) and symmetric matrix $S$ (namely $S = 2\underline{H}$). -/
theorem allowsHamiltonian_iff_exists_isAlternating_isUnit_isSymm {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    AllowsHamiltonian M ↔
      ∃ A S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
        A.IsAlternating ∧ IsUnit A ∧ S.IsSymm ∧ M = A * S := by
  constructor
  · rintro ⟨ω, S, hS, hvec⟩
    have hΩ_alt := isAlternating_symplecticMatrix ω
    have hΩ_unit := isUnit_symplecticMatrix ω
    refine ⟨(symplecticMatrix ω)⁻¹, S, isAlternating_inv_of_isUnit hΩ_alt hΩ_unit, ?_, hS, ?_⟩
    · obtain ⟨U, hU⟩ := hΩ_unit
      have hmul1 : (U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) *
          (↑U⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) = 1 := Units.mul_inv U
      have hinv : (symplecticMatrix ω)⁻¹ = (↑U⁻¹ : Matrix _ _ ℝ) := by
        rw [← hU]; exact inv_eq_right_inv hmul1
      rw [hinv]
      exact (U⁻¹).isUnit
    · symm
      ext i j
      have hj := congrFun (hvec (Pi.single j 1)) i
      rw [hamiltonianVec_quadraticHamiltonian ω hS] at hj
      simpa [mulVec_single] using hj
  · rintro ⟨A, S, hA_alt, hA_unit, hS, rfl⟩
    obtain ⟨U, rfl⟩ := hA_unit
    have hmul1 : (U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) *
        (↑U⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) = 1 := Units.mul_inv U
    have hmul2 : (↑U⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) *
        (U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) = 1 := Units.inv_mul U
    have hUinv_alt : (↑U⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).IsAlternating := by
      have hinv : (U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)⁻¹ =
          (↑U⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := inv_eq_right_inv hmul1
      rw [← hinv]
      exact isAlternating_inv_of_isUnit hA_alt U.isUnit
    have hUinv_unit : IsUnit (↑U⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := (U⁻¹).isUnit
    let ω := symplecticFormOfMatrix (↑U⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
      hUinv_alt hUinv_unit
    refine ⟨ω, S, hS, fun ξ ↦ ?_⟩
    rw [hamiltonianVec_quadraticHamiltonian ω hS ξ, symplecticMatrix_symplecticFormOfMatrix]
    have hinv2 : (↑U⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)⁻¹ =
        (U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :=
      inv_eq_right_inv hmul2
    rw [hinv2]

/-- A linear evolutionary system $\dot{\xi} = M\xi$ allows a quadratic Hamiltonian equipped with
the *canonical* symplectic form $\omega_{\mathrm{can}} = \sum_i dp_i \wedge dx_i$ (`main.tex`
Theorem 2.3, line 271). -/
def AllowsCanonicalHamiltonian {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : Prop :=
  ∃ S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
    S.IsSymm ∧
      ∀ ξ : PhaseSpace n,
        hamiltonianVec (canonicalSymplecticForm n) (quadraticHamiltonian S) ξ = M *ᵥ ξ

theorem allowsCanonicalHamiltonian_def {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    AllowsCanonicalHamiltonian M =
      ∃ S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
        S.IsSymm ∧
          ∀ ξ : PhaseSpace n,
            hamiltonianVec (canonicalSymplecticForm n) (quadraticHamiltonian S) ξ = M *ᵥ ξ := by
  rfl

theorem AllowsCanonicalHamiltonian.allowsHamiltonian {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h : AllowsCanonicalHamiltonian M) :
    AllowsHamiltonian M :=
  let ⟨S, hS, hvec⟩ := h
  ⟨canonicalSymplecticForm n, S, hS, hvec⟩

/-- Matrix characterization of `AllowsCanonicalHamiltonian M` (`main.tex` line 415):
$M = \begin{pmatrix} 0 & -I_n \\ I_n & 0 \end{pmatrix} S$ for a symmetric matrix $S$. -/
theorem allowsCanonicalHamiltonian_iff {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    AllowsCanonicalHamiltonian M ↔
      ∃ S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
        S.IsSymm ∧ M = fromBlocks 0 (-1) 1 0 * S := by
  constructor
  · rintro ⟨S, hS, hvec⟩
    refine ⟨S, hS, ?_⟩
    symm
    ext i j
    have hj := congrFun (hvec (Pi.single j 1)) i
    rw [hamiltonianVec_quadraticHamiltonian (canonicalSymplecticForm n) hS,
      symplecticMatrix_canonicalSymplecticForm, inv_canonicalSymplecticMatrix] at hj
    simpa [mulVec_single] using hj
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S, hS, fun ξ ↦ ?_⟩
    rw [hamiltonianVec_quadraticHamiltonian (canonicalSymplecticForm n) hS,
      symplecticMatrix_canonicalSymplecticForm, inv_canonicalSymplecticMatrix]

/-! ### Admissible evolution matrices, second-order equations of motion, and subgroup `P` -/

/-- Definition 2.1 (`main.tex` lines 224–229): an evolution system $\dot{\xi} = M\xi$ is
*admissible* if both $M \in \mathrm{GL}_{2n}(\mathbb{R})$ and its bottom-left block
$M_{21} \in \mathrm{GL}_n(\mathbb{R})$ are invertible. -/
def IsAdmissible {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : Prop :=
  IsUnit M ∧ IsUnit (block21 M)

theorem isAdmissible_def {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    IsAdmissible M = (IsUnit M ∧ IsUnit (block21 M)) := by rfl

@[simp]
theorem isAdmissible_iff {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    IsAdmissible M ↔ IsUnit M ∧ IsUnit (block21 M) := by rfl

/-- First-order coefficient matrix $B_1(M) = M_{21} M_{11} M_{21}^{-1} + M_{22}$ of the
second-order equation of motion $\ddot{\mathbf{x}} - B_1 \dot{\mathbf{x}} - B_2 \mathbf{x} = 0$
associated to an evolution matrix $M$ with invertible $M_{21}$ (`main.tex` line 265). -/
noncomputable def motionB1 {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  block21 M * block11 M * (block21 M)⁻¹ + block22 M

theorem motionB1_def {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    motionB1 M = block21 M * block11 M * (block21 M)⁻¹ + block22 M := by rfl

/-- Zeroth-order coefficient matrix $B_2(M) = M_{21} M_{12} - M_{21} M_{11} M_{21}^{-1} M_{22}$ of
the second-order equation of motion $\ddot{\mathbf{x}} - B_1 \dot{\mathbf{x}} - B_2 \mathbf{x} = 0$
associated to an evolution matrix $M$ with invertible $M_{21}$ (`main.tex` line 265). -/
noncomputable def motionB2 {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  block21 M * block12 M - block21 M * block11 M * (block21 M)⁻¹ * block22 M

theorem motionB2_def {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    motionB2 M = block21 M * block12 M - block21 M * block11 M * (block21 M)⁻¹ * block22 M := by
  rfl

/-- Standard companion evolution matrix $M_{\mathrm{std}}(B_1, B_2) =
\begin{pmatrix} B_1 & B_2 \\ I_n & 0_n \end{pmatrix}$ (`main.tex` lines 246–249). -/
def stdEvolutionMatrix {n : ℕ} (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  fromBlocks B₁ B₂ 1 0

theorem stdEvolutionMatrix_def {n : ℕ} (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    stdEvolutionMatrix B₁ B₂ = fromBlocks B₁ B₂ 1 0 := by rfl

@[simp]
theorem block11_stdEvolutionMatrix {n : ℕ} (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    block11 (stdEvolutionMatrix B₁ B₂) = B₁ := by
  rw [stdEvolutionMatrix_def, block11_fromBlocks]

@[simp]
theorem block12_stdEvolutionMatrix {n : ℕ} (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    block12 (stdEvolutionMatrix B₁ B₂) = B₂ := by
  rw [stdEvolutionMatrix_def, block12_fromBlocks]

@[simp]
theorem block21_stdEvolutionMatrix {n : ℕ} (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    block21 (stdEvolutionMatrix B₁ B₂) = 1 := by
  rw [stdEvolutionMatrix_def, block21_fromBlocks]

@[simp]
theorem block22_stdEvolutionMatrix {n : ℕ} (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    block22 (stdEvolutionMatrix B₁ B₂) = 0 := by
  rw [stdEvolutionMatrix_def, block22_fromBlocks]

@[simp]
theorem motionB1_stdEvolutionMatrix {n : ℕ} (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    motionB1 (stdEvolutionMatrix B₁ B₂) = B₁ := by
  simp [motionB1]

@[simp]
theorem motionB2_stdEvolutionMatrix {n : ℕ} (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    motionB2 (stdEvolutionMatrix B₁ B₂) = B₂ := by
  simp [motionB2]

/-- `stdEvolutionMatrix B₁ B₂` is invertible if and only if $B_2$ is invertible. -/
theorem isUnit_stdEvolutionMatrix_iff {n : ℕ} (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    IsUnit (stdEvolutionMatrix B₁ B₂) ↔ IsUnit B₂ := by
  constructor
  · intro h
    obtain ⟨U, hU⟩ := h
    let N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := ↑U⁻¹
    have hMN : stdEvolutionMatrix B₁ B₂ * N = 1 := by
      rw [← hU]; exact Units.mul_inv U
    have hNM : N * stdEvolutionMatrix B₁ B₂ = 1 := by
      rw [← hU]; exact Units.inv_mul U
    have h1 : fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin n) ℝ)
        (0 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := fromBlocks_one
    have hMN' : fromBlocks B₁ B₂ (1 : Matrix (Fin n) (Fin n) ℝ) 0 *
        fromBlocks (block11 N) (block12 N) (block21 N) (block22 N) =
        fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 1 := by
      rw [← stdEvolutionMatrix_def, fromBlocks_blocks N, hMN, ← h1]
    have hNM' : fromBlocks (block11 N) (block12 N) (block21 N) (block22 N) *
        fromBlocks B₁ B₂ (1 : Matrix (Fin n) (Fin n) ℝ) 0 =
        fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 1 := by
      rw [← stdEvolutionMatrix_def, fromBlocks_blocks N, hNM, ← h1]
    rw [fromBlocks_multiply] at hMN' hNM'
    have hN11 : block11 N = 0 := by
      have h := congrArg block21 hMN'
      rw [block21_fromBlocks, block21_fromBlocks] at h
      simpa using h
    have hB2_right : B₂ * block21 N = 1 := by
      have h11 := congrArg block11 hMN'
      rw [block11_fromBlocks, block11_fromBlocks] at h11
      simpa [hN11] using h11
    have hB2_left : block21 N * B₂ = 1 := by
      have h22 := congrArg block22 hNM'
      rw [block22_fromBlocks, block22_fromBlocks] at h22
      simpa using h22
    exact ⟨⟨B₂, block21 N, hB2_right, hB2_left⟩, rfl⟩
  · intro hB₂
    obtain ⟨V, rfl⟩ := hB₂
    let Vval : Matrix (Fin n) (Fin n) ℝ := V
    let Vinv : Matrix (Fin n) (Fin n) ℝ := ↑V⁻¹
    have hVV : Vval * Vinv = 1 := Units.mul_inv V
    have hVV' : Vinv * Vval = 1 := Units.inv_mul V
    let W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      fromBlocks 0 1 Vinv (-Vinv * B₁)
    have hMW : stdEvolutionMatrix B₁ Vval * W = 1 := by
      have hsub : -(Vval * (Vinv * B₁)) = -B₁ := by
        rw [← Matrix.mul_assoc, hVV, one_mul]
      simp [stdEvolutionMatrix, W, fromBlocks_multiply, hVV, hsub]
    have hWM : W * stdEvolutionMatrix B₁ Vval = 1 := by
      simp [stdEvolutionMatrix, W, fromBlocks_multiply, hVV']
    exact ⟨⟨stdEvolutionMatrix B₁ Vval, W, hMW, hWM⟩, rfl⟩

/-- A smooth trajectory $\xi : \mathbb{R} \to \mathrm{PhaseSpace}\,n$ satisfies the first-order
evolutionary system $\dot{\xi}(t) = M \xi(t)$ (`main.tex` line 217). -/
def SatisfiesFirstOrderEvolution {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (ξ : ℝ → PhaseSpace n) : Prop :=
  ∃ ξ' : ℝ → PhaseSpace n, (∀ t, HasDerivAt ξ (ξ' t) t) ∧ ∀ t, ξ' t = M *ᵥ ξ t

theorem satisfiesFirstOrderEvolution_def {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (ξ : ℝ → PhaseSpace n) :
    SatisfiesFirstOrderEvolution M ξ =
      ∃ ξ' : ℝ → PhaseSpace n, (∀ t, HasDerivAt ξ (ξ' t) t) ∧ ∀ t, ξ' t = M *ᵥ ξ t := by rfl

theorem satisfiesFirstOrderEvolution_iff {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {ξ : ℝ → PhaseSpace n} :
    SatisfiesFirstOrderEvolution M ξ ↔
      ∃ ξ' : ℝ → PhaseSpace n, (∀ t, HasDerivAt ξ (ξ' t) t) ∧ ∀ t, ξ' t = M *ᵥ ξ t := by rfl

/-- A twice-differentiable position trajectory $\mathbf{x} : \mathbb{R} \to \mathbb{R}^n$ satisfies
the linear second-order equation of motion $\ddot{\mathbf{x}}(t) - B_1 \dot{\mathbf{x}}(t) -
B_2 \mathbf{x}(t) = 0$ (`main.tex` eq. `\label{eq:motion}`, line 212). -/
def SatisfiesSecondOrderMotion {n : ℕ} (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ)
    (x : ℝ → Fin n → ℝ) : Prop :=
  ∃ x' x'' : ℝ → Fin n → ℝ,
    (∀ t, HasDerivAt x (x' t) t) ∧
    (∀ t, HasDerivAt x' (x'' t) t) ∧
    ∀ t, x'' t - B₁ *ᵥ x' t - B₂ *ᵥ x t = 0

theorem satisfiesSecondOrderMotion_def {n : ℕ} (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ)
    (x : ℝ → Fin n → ℝ) :
    SatisfiesSecondOrderMotion B₁ B₂ x =
      ∃ x' x'' : ℝ → Fin n → ℝ,
        (∀ t, HasDerivAt x (x' t) t) ∧
        (∀ t, HasDerivAt x' (x'' t) t) ∧
        ∀ t, x'' t - B₁ *ᵥ x' t - B₂ *ᵥ x t = 0 := by rfl

theorem satisfiesSecondOrderMotion_iff {n : ℕ} {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin n → ℝ} :
    SatisfiesSecondOrderMotion B₁ B₂ x ↔
      ∃ x' x'' : ℝ → Fin n → ℝ,
        (∀ t, HasDerivAt x (x' t) t) ∧
        (∀ t, HasDerivAt x' (x'' t) t) ∧
        ∀ t, x'' t - B₁ *ᵥ x' t - B₂ *ᵥ x t = 0 := by rfl

/-- Every solution $\xi(t) = (\mathbf{p}(t), \mathbf{x}(t))$ of $\dot{\xi} = M\xi$ with invertible
$M_{21}$ projects to a position trajectory $\mathbf{x}(t)$ solving the associated second-order
equation of motion $\ddot{\mathbf{x}} - B_1(M)\dot{\mathbf{x}} - B_2(M)\mathbf{x} = 0$
(`main.tex` lines 216–218, 368–372). -/
theorem satisfiesSecondOrderMotion_of_firstOrder {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h21 : IsUnit (block21 M))
    {ξ : ℝ → PhaseSpace n} (hξ : SatisfiesFirstOrderEvolution M ξ) :
    SatisfiesSecondOrderMotion (motionB1 M) (motionB2 M) (fun t ↦ positionCoord (ξ t)) := by
  obtain ⟨U, hU⟩ := h21
  have hmul1 : (U : Matrix (Fin n) (Fin n) ℝ) * (↑U⁻¹ : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Units.mul_inv U
  have hmul2 : (↑U⁻¹ : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Units.inv_mul U
  have hinv : (block21 M)⁻¹ = (↑U⁻¹ : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← hU]; exact inv_eq_right_inv hmul1
  have hinv_mul : (block21 M)⁻¹ * block21 M = 1 := by rw [hinv, ← hU]; exact hmul2
  obtain ⟨ξ', hderiv, heq⟩ := hξ
  let p : ℝ → Fin n → ℝ := fun t ↦ momentumCoord (ξ t)
  let x : ℝ → Fin n → ℝ := fun t ↦ positionCoord (ξ t)
  let p' : ℝ → Fin n → ℝ := fun t ↦ block11 M *ᵥ p t + block12 M *ᵥ x t
  let x' : ℝ → Fin n → ℝ := fun t ↦ block21 M *ᵥ p t + block22 M *ᵥ x t
  have hp_deriv : ∀ t, HasDerivAt p (p' t) t := by
    intro t
    have h1 := hasDerivAt_momentumCoord (hderiv t)
    have h2 : momentumCoord (ξ' t) = p' t := by
      rw [heq t, ← phaseVec_momentum_position (ξ t), momentumCoord_mulVec]
    rwa [h2] at h1
  have hx_deriv : ∀ t, HasDerivAt x (x' t) t := by
    intro t
    have h1 := hasDerivAt_positionCoord (hderiv t)
    have h2 : positionCoord (ξ' t) = x' t := by
      rw [heq t, ← phaseVec_momentum_position (ξ t), positionCoord_mulVec]
    rwa [h2] at h1
  let x'' : ℝ → Fin n → ℝ := fun t ↦ block21 M *ᵥ p' t + block22 M *ᵥ x' t
  have hx'_deriv : ∀ t, HasDerivAt x' (x'' t) t := fun t ↦
    (hasDerivAt_mulVec (block21 M) (hp_deriv t)).add (hasDerivAt_mulVec (block22 M) (hx_deriv t))
  refine ⟨x', x'', hx_deriv, hx'_deriv, fun t ↦ ?_⟩
  have hp_solve : p t = (block21 M)⁻¹ *ᵥ (x' t - block22 M *ᵥ x t) := by
    have hsub : x' t - block22 M *ᵥ x t = block21 M *ᵥ p t := by
      simp [x', add_sub_cancel_right]
    rw [hsub, mulVec_mulVec, hinv_mul, one_mulVec]
  change (block21 M *ᵥ (block11 M *ᵥ p t + block12 M *ᵥ x t) + block22 M *ᵥ x' t) -
      motionB1 M *ᵥ x' t - motionB2 M *ᵥ x t = 0
  rw [hp_solve, motionB1_def, motionB2_def]
  simp only [mulVec_add, mulVec_sub, add_mulVec, sub_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
  ring

/-- Conversely, every solution $\mathbf{x}(t)$ of $\ddot{\mathbf{x}} - B_1(M)\dot{\mathbf{x}} -
B_2(M)\mathbf{x} = 0$ lifts via $\mathbf{p}(t) = M_{21}^{-1}(\dot{\mathbf{x}}(t) -
M_{22}\mathbf{x}(t))$ to a solution $\xi(t) = (\mathbf{p}(t), \mathbf{x}(t))$ of $\dot{\xi} = M\xi$.
-/
theorem exists_firstOrder_of_satisfiesSecondOrderMotion {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h21 : IsUnit (block21 M))
    {x : ℝ → Fin n → ℝ}
    (hx : SatisfiesSecondOrderMotion (motionB1 M) (motionB2 M) x) :
    ∃ p : ℝ → Fin n → ℝ, SatisfiesFirstOrderEvolution M (fun t ↦ phaseVec (p t) (x t)) := by
  obtain ⟨U, hU⟩ := h21
  have hmul1 : (U : Matrix (Fin n) (Fin n) ℝ) * (↑U⁻¹ : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Units.mul_inv U
  have hmul2 : (↑U⁻¹ : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Units.inv_mul U
  have hinv : (block21 M)⁻¹ = (↑U⁻¹ : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← hU]; exact inv_eq_right_inv hmul1
  have hmul_inv : block21 M * (block21 M)⁻¹ = 1 := by rw [hinv, ← hU]; exact hmul1
  have hinv_mul : (block21 M)⁻¹ * block21 M = 1 := by rw [hinv, ← hU]; exact hmul2
  obtain ⟨x', x'', hx_d, hx'_d, hode⟩ := hx
  let p : ℝ → Fin n → ℝ := fun t ↦ (block21 M)⁻¹ *ᵥ (x' t - block22 M *ᵥ x t)
  let p' : ℝ → Fin n → ℝ := fun t ↦ (block21 M)⁻¹ *ᵥ (x'' t - block22 M *ᵥ x' t)
  have hp_d : ∀ t, HasDerivAt p (p' t) t := by
    intro t
    have hsub : HasDerivAt (fun s ↦ x' s - block22 M *ᵥ x s) (x'' t - block22 M *ᵥ x' t) t :=
      (hx'_d t).sub (hasDerivAt_mulVec (block22 M) (hx_d t))
    exact hasDerivAt_mulVec (block21 M)⁻¹ hsub
  refine ⟨p, fun t ↦ phaseVec (p' t) (x' t), fun t ↦ hasDerivAt_phaseVec (hp_d t) (hx_d t),
    fun t ↦ ?_⟩
  conv_rhs => rw [← fromBlocks_blocks M, fromBlocks_mulVec_phaseVec]
  rw [phaseVec_eq_iff]
  constructor
  · have hx'' : x'' t = motionB1 M *ᵥ x' t + motionB2 M *ᵥ x t := by
      have h0 := hode t
      ext i
      have hi := congrFun h0 i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hi ⊢
      linarith
    dsimp only [p', p]
    rw [hx'', motionB1_def, motionB2_def]
    simp only [add_mulVec, sub_mulVec, mulVec_sub, mulVec_add, mulVec_mulVec]
    have hcancel1 :
        (block21 M)⁻¹ * (block21 M * block11 M * (block21 M)⁻¹) =
          block11 M * (block21 M)⁻¹ := by
      calc (block21 M)⁻¹ * (block21 M * block11 M * (block21 M)⁻¹)
          = ((block21 M)⁻¹ * block21 M) * (block11 M * (block21 M)⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = block11 M * (block21 M)⁻¹ := by rw [hinv_mul, one_mul]
    have hcancel2 : (block21 M)⁻¹ * (block21 M * block12 M) = block12 M := by
      rw [← Matrix.mul_assoc, hinv_mul, one_mul]
    have hcancel3 :
        (block21 M)⁻¹ * (block21 M * block11 M * (block21 M)⁻¹ * block22 M) =
          block11 M * ((block21 M)⁻¹ * block22 M) := by
      calc (block21 M)⁻¹ * (block21 M * block11 M * (block21 M)⁻¹ * block22 M)
          = ((block21 M)⁻¹ * block21 M) * (block11 M * ((block21 M)⁻¹ * block22 M)) := by
            simp only [Matrix.mul_assoc]
        _ = block11 M * ((block21 M)⁻¹ * block22 M) := by rw [hinv_mul, one_mul]
    rw [hcancel1, hcancel2, hcancel3]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  · dsimp only [p]
    rw [mulVec_mulVec, hmul_inv, one_mulVec]
    ext i
    simp

/-- Element $\begin{pmatrix} T & X \\ 0 & I_n \end{pmatrix} \in \mathrm{GL}_{2n}(\mathbb{R})$ of the
upper-block subgroup $P$ (`main.tex` Lemma 3.1, lines 362–365). -/
def upperBlockGL {n : ℕ} (T : GL (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    GL (Fin n ⊕ Fin n) ℝ where
  val := fromBlocks (T : Matrix (Fin n) (Fin n) ℝ) X 0 1
  inv := fromBlocks (↑T⁻¹ : Matrix (Fin n) (Fin n) ℝ) (-(↑T⁻¹ : Matrix (Fin n) (Fin n) ℝ) * X) 0 1
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]

@[simp]
theorem coe_upperBlockGL {n : ℕ} (T : GL (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    ((upperBlockGL T X : GL (Fin n ⊕ Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
      fromBlocks (T : Matrix (Fin n) (Fin n) ℝ) X 0 1 := by rfl

theorem coe_upperBlockGL_inv {n : ℕ} (T : GL (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    ((↑(upperBlockGL T X)⁻¹ : GL (Fin n ⊕ Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
      fromBlocks (↑T⁻¹ : Matrix (Fin n) (Fin n) ℝ) (-(↑T⁻¹ : Matrix (Fin n) (Fin n) ℝ) * X) 0 1 :=
  by rfl

@[simp]
theorem upperBlockGL_one {n : ℕ} : upperBlockGL (1 : GL (Fin n) ℝ) 0 = 1 := by
  ext i j; cases i <;> cases j <;> simp [upperBlockGL]

/-- The upper-triangular block subgroup $P \le \mathrm{GL}_{2n}(\mathbb{R})$ of matrices of the
form $\begin{pmatrix} T & X \\ 0 & I_n \end{pmatrix}$ with $T \in \mathrm{GL}_n(\mathbb{R})$ and
$X \in M_n(\mathbb{R})$ (`main.tex` Lemma 3.1, lines 361–365). -/
def upperBlockSubgroup (n : ℕ) : Subgroup (GL (Fin n ⊕ Fin n) ℝ) where
  carrier := {g | ∃ (T : GL (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ), g = upperBlockGL T X}
  one_mem' := ⟨1, 0, upperBlockGL_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨T₁, X₁, rfl⟩ ⟨T₂, X₂, rfl⟩
    refine ⟨T₁ * T₂, (T₁ : Matrix (Fin n) (Fin n) ℝ) * X₂ + X₁, ?_⟩
    ext i j
    cases i <;> cases j <;> simp [upperBlockGL, fromBlocks_multiply]
  inv_mem' := by
    rintro _ ⟨T, X, rfl⟩
    refine ⟨T⁻¹, -(↑T⁻¹ : Matrix (Fin n) (Fin n) ℝ) * X, ?_⟩
    ext i j
    cases i <;> cases j <;> simp [upperBlockGL]

@[simp]
theorem mem_upperBlockSubgroup_iff {n : ℕ} {g : GL (Fin n ⊕ Fin n) ℝ} :
    g ∈ upperBlockSubgroup n ↔
      ∃ (T : GL (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ), g = upperBlockGL T X := by rfl

/-- Two $2n \times 2n$ matrices $M$ and $W$ are *$P$-conjugate* (`main.tex` Lemma 3.1, line 361) if
$W = g^{-1} M g$ for some $g \in P = \mathrm{upperBlockSubgroup}\,n$. -/
def IsPConj {n : ℕ} (M W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : Prop :=
  ∃ g ∈ upperBlockSubgroup n,
    W = ((↑g⁻¹ : GL (Fin n ⊕ Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * M *
      (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)

theorem isPConj_def {n : ℕ} (M W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    IsPConj M W =
      ∃ g ∈ upperBlockSubgroup n,
        W = ((↑g⁻¹ : GL (Fin n ⊕ Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * M *
          (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by rfl

theorem isPConj_iff {n : ℕ} {M W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    IsPConj M W ↔
      ∃ (T : GL (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ),
        W = ((↑(upperBlockGL T X)⁻¹ : GL (Fin n ⊕ Fin n) ℝ) :
            Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * M *
          ((upperBlockGL T X : GL (Fin n ⊕ Fin n) ℝ) :
            Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨T, X, rfl⟩ := mem_upperBlockSubgroup_iff.mp hg
    exact ⟨T, X, rfl⟩
  · rintro ⟨T, X, rfl⟩
    exact ⟨upperBlockGL T X, mem_upperBlockSubgroup_iff.mpr ⟨T, X, rfl⟩, rfl⟩

theorem IsPConj.refl {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    IsPConj M M :=
  ⟨1, (upperBlockSubgroup n).one_mem, by simp⟩

theorem IsPConj.symm {n : ℕ} {M W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (h : IsPConj M W) : IsPConj W M := by
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨g⁻¹, (upperBlockSubgroup n).inv_mem hg, ?_⟩
  have h1 : (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) *
      (↑g⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) = 1 := Units.mul_inv g
  calc M = 1 * M * 1 := by simp
    _ = ((g : Matrix _ _ ℝ) * (↑g⁻¹ : Matrix _ _ ℝ)) * M *
        ((g : Matrix _ _ ℝ) * (↑g⁻¹ : Matrix _ _ ℝ)) := by rw [h1]
    _ = (g : Matrix _ _ ℝ) * ((↑g⁻¹ : Matrix _ _ ℝ) * M * (g : Matrix _ _ ℝ)) *
        (↑g⁻¹ : Matrix _ _ ℝ) := by simp only [Matrix.mul_assoc]

theorem IsPConj.trans {n : ℕ} {M W Z : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hMW : IsPConj M W) (hWZ : IsPConj W Z) : IsPConj M Z := by
  obtain ⟨g₁, hg₁, rfl⟩ := hMW
  obtain ⟨g₂, hg₂, rfl⟩ := hWZ
  refine ⟨g₁ * g₂, (upperBlockSubgroup n).mul_mem hg₁ hg₂, ?_⟩
  simp [Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc]

/-- Every $P$-conjugacy is in particular a $\mathrm{GL}_{2n}(\mathbb{R})$-conjugacy (`IsConj`). -/
theorem IsPConj.isConj {n : ℕ} {M W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (h : IsPConj M W) : IsConj M W := by
  obtain ⟨g, _, rfl⟩ := h
  refine ⟨g⁻¹, ?_⟩
  change (↑g⁻¹ : Matrix _ _ ℝ) * M = ((↑g⁻¹ : Matrix _ _ ℝ) * M * (g : Matrix _ _ ℝ)) *
    (↑g⁻¹ : Matrix _ _ ℝ)
  have h1 : (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) *
      (↑g⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) = 1 := Units.mul_inv g
  symm
  calc ((↑g⁻¹ : Matrix _ _ ℝ) * M * (g : Matrix _ _ ℝ)) * (↑g⁻¹ : Matrix _ _ ℝ)
      = ((↑g⁻¹ : Matrix _ _ ℝ) * M) * ((g : Matrix _ _ ℝ) * (↑g⁻¹ : Matrix _ _ ℝ)) :=
        Matrix.mul_assoc _ _ _
    _ = (↑g⁻¹ : Matrix _ _ ℝ) * M := by rw [h1, mul_one]

end Papers.arxiv_2406_10925
