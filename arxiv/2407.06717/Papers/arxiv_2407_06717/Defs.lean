module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakov Itin, "Acoustic axes conditions
   revised", arXiv:2407.06717 (v1), https://arxiv.org/abs/2407.06717. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.TensorInvariants
public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Traceless Matrix Algebra for Acoustic Axes

This module provides the shared mathematical definitions and foundational $3 \times 3$ symmetric
and traceless matrix identities for the formalization of Yakov Itin, *Acoustic axes conditions
revised* (`arXiv:2407.06717v1`).

## Main declarations

- `christoffelTensor`: the Christoffel (acoustic) tensor $\Gamma = \rho^{-1} Q(C, n)$ constructed
  directly on `Elasticity.FourthOrderTensor (Fin 3)` and `Elasticity.acousticTensor`.
- `traceParam` and `reducedChristoffel`: the trace scalar $\gamma = \frac{1}{3}\mathrm{tr}\,\Gamma$
  and the traceless reduced Christoffel tensor $\mathbf{Y} = \Gamma - \gamma\mathbf{I}$
  (`Elasticity.deviatoric`).
- `IsAcousticAxis`, `IsPureLongitudinal`, `IsPureShear`: wave-propagation direction predicates.
- `cubicDiscriminant`, `speedParam`, `IsProlateAxis`, `IsOblateAxis`, `IsSphericalAxis`:
  spectral invariants and acoustic-axis type predicates.
- `charpoly_fin_three_invariants`, `charpoly_traceless_fin_three`, `trace_cube_eq_three_mul_det`,
  `adjugate_traceless_eq`, `adjugate_smul_one_sub_traceless`, and
  `exists_orthogonal_diag_acousticAxis`: core $3 \times 3$ invariant and diagonalization identities.

## Source correspondence

Section 2 (`ac-ax2`, `ac-ax3`, `ac-ax6`, `ac-ax7`, `ac-ax9`–`ac-ax17x`) and Section 3.1
(`adj-cond0`, `adj-cond`) of `arXiv:2407.06717v1`.

## Formalization Notes

Equation `ac-ax8` (line 128) prints $-4 M^2 Q^2$ instead of $-4 M^3 Q$ in the general cubic
discriminant; `cubicDiscriminant` uses the exact cubic discriminant (see `Counterexamples.lean`
and `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2407_06717

open Matrix Polynomial

/-! ### 1. Christoffel Tensor and Reduced Christoffel Tensor -/

/-- The Christoffel (acoustic) tensor $\Gamma^{il} = \rho^{-1} C^{ijkl} n_j n_k$ associated with a
fourth-order elasticity tensor `C`, mass density `ρ`, and propagation vector `n`. -/
noncomputable def christoffelTensor (C : Elasticity.FourthOrderTensor (Fin 3)) (ρ : ℝ)
    (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ρ⁻¹ • Elasticity.acousticTensor C n

theorem christoffelTensor_def (C : Elasticity.FourthOrderTensor (Fin 3)) (ρ : ℝ)
    (n : Fin 3 → ℝ) :
    christoffelTensor C ρ n = ρ⁻¹ • Elasticity.acousticTensor C n := rfl

@[simp]
theorem christoffelTensor_apply (C : Elasticity.FourthOrderTensor (Fin 3)) (ρ : ℝ)
    (n : Fin 3 → ℝ) (i l : Fin 3) :
    christoffelTensor C ρ n i l =
      ρ⁻¹ * ∑ j : Fin 3, ∑ k : Fin 3, n j * C i j l k * n k := by
  simp [christoffelTensor_def, Elasticity.acousticTensor_apply]

/-- Under minor symmetry of `C`, `christoffelTensor C ρ n i l` agrees with the index ordering
$\rho^{-1} \sum_{j,k} C^{ijkl} n_j n_k$. -/
theorem christoffelTensor_eq_sum {C : Elasticity.FourthOrderTensor (Fin 3)}
    (hmin : Elasticity.HasMinorSymm C) (ρ : ℝ) (n : Fin 3 → ℝ) (i l : Fin 3) :
    christoffelTensor C ρ n i l =
      ρ⁻¹ * ∑ j : Fin 3, ∑ k : Fin 3, C i j k l * n j * n k := by
  rw [christoffelTensor_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(Elasticity.hasMinorSymm_iff.mp hmin i j k l).2]
  ring

/-- Symmetry of the Christoffel tensor when the elasticity tensor has major symmetry. -/
theorem isSymm_christoffelTensor {C : Elasticity.FourthOrderTensor (Fin 3)}
    (hmaj : Elasticity.HasMajorSymm C) (ρ : ℝ) (n : Fin 3 → ℝ) :
    (christoffelTensor C ρ n).IsSymm := by
  rw [christoffelTensor_def]
  exact (Elasticity.isSymm_acousticTensor hmaj n).smul ρ⁻¹

/-- Homogeneity of degree 2 of the Christoffel tensor in the propagation vector. -/
theorem christoffelTensor_smul_dir (C : Elasticity.FourthOrderTensor (Fin 3)) (ρ c : ℝ)
    (n : Fin 3 → ℝ) :
    christoffelTensor C ρ (c • n) = (c ^ 2) • christoffelTensor C ρ n := by
  rw [christoffelTensor_def, christoffelTensor_def, Elasticity.acousticTensor_smul_right,
    smul_comm]

/-- The trace scalar $\gamma = \frac{1}{3}\,\mathrm{tr}\,\Gamma$. -/
noncomputable def traceParam (Γ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 3 : ℝ) * Γ.trace

theorem traceParam_def (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    traceParam Γ = (1 / 3 : ℝ) * Γ.trace := rfl

theorem traceParam_eq_sum (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    traceParam Γ = (1 / 3 : ℝ) * (Γ 0 0 + Γ 1 1 + Γ 2 2) := by
  simp [traceParam_def, Matrix.trace, Fin.sum_univ_three, add_assoc]

/-- The reduced (deviatoric, traceless) Christoffel tensor $\mathbf{Y} = \Gamma - \gamma\mathbf{I}$.
Defined directly as `Elasticity.deviatoric`. -/
noncomputable def reducedChristoffel (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Elasticity.deviatoric Γ

theorem reducedChristoffel_def (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    reducedChristoffel Γ = Elasticity.deviatoric Γ := rfl

/-- Explicit expansion $\mathbf{Y} = \Gamma - \gamma \mathbf{I}$. -/
theorem reducedChristoffel_eq (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    reducedChristoffel Γ = Γ - traceParam Γ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [reducedChristoffel_def, Elasticity.deviatoric_def, traceParam_def, smul_smul]
  simp

/-- Additive decomposition $\Gamma = \mathbf{Y} + \gamma \mathbf{I}$. -/
theorem christoffel_eq_reduced_add_traceParam (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    Γ = reducedChristoffel Γ + traceParam Γ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [reducedChristoffel_eq, sub_add_cancel]

/-- The reduced Christoffel tensor inherits symmetry. -/
theorem isSymm_reducedChristoffel {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : Γ.IsSymm) :
    (reducedChristoffel Γ).IsSymm :=
  Elasticity.isSymm_deviatoric hΓ

/-- The reduced Christoffel tensor is traceless. -/
@[simp]
theorem trace_reducedChristoffel (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    (reducedChristoffel Γ).trace = 0 :=
  Elasticity.trace_deviatoric Γ

theorem reducedChristoffel_smul (c : ℝ) (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    reducedChristoffel (c • Γ) = c • reducedChristoffel Γ :=
  Elasticity.deviatoric_smul c Γ

theorem reducedChristoffel_eq_self_iff {A : Matrix (Fin 3) (Fin 3) ℝ} :
    reducedChristoffel A = A ↔ A.trace = 0 :=
  Elasticity.deviatoric_eq_self_iff

/-- Entrywise difference of diagonal elements is invariant under reduction. -/
theorem reducedChristoffel_diag_sub (Γ : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    reducedChristoffel Γ i i - reducedChristoffel Γ j j = Γ i i - Γ j j := by
  rw [reducedChristoffel_eq]
  simp

/-- Off-diagonal entries are unchanged by reduction. -/
theorem reducedChristoffel_offDiag (Γ : Matrix (Fin 3) (Fin 3) ℝ) {i j : Fin 3} (hij : i ≠ j) :
    reducedChristoffel Γ i j = Γ i j := by
  rw [reducedChristoffel_eq]
  simp [Matrix.one_apply_ne hij]

/-! ### 2. Predicates for Acoustic Axes, Special Directions, and Speed Parameter -/

/-- A $3 \times 3$ real matrix represents an acoustic axis (degenerate wave propagation) when its
characteristic polynomial admits a repeated real root, i.e., factors as $(X - a)^2 (X - b)$. -/
def IsAcousticAxis (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ a b : ℝ, A.charpoly = (X - C a) ^ 2 * (X - C b)

theorem isAcousticAxis_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    IsAcousticAxis A = ∃ a b : ℝ, A.charpoly = (X - C a) ^ 2 * (X - C b) := rfl

@[simp]
theorem isAcousticAxis_iff {A : Matrix (Fin 3) (Fin 3) ℝ} :
    IsAcousticAxis A ↔ ∃ a b : ℝ, A.charpoly = (X - C a) ^ 2 * (X - C b) := Iff.rfl

/-- A direction `n` is a pure longitudinal direction for `Γ` if `n` is a nonzero eigenvector. -/
def IsPureLongitudinal (Γ : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ) : Prop :=
  n ≠ 0 ∧ ∃ l : ℝ, Γ *ᵥ n = l • n

theorem isPureLongitudinal_def (Γ : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ) :
    IsPureLongitudinal Γ n = (n ≠ 0 ∧ ∃ l : ℝ, Γ *ᵥ n = l • n) := rfl

@[simp]
theorem isPureLongitudinal_iff {Γ : Matrix (Fin 3) (Fin 3) ℝ} {n : Fin 3 → ℝ} :
    IsPureLongitudinal Γ n ↔ n ≠ 0 ∧ ∃ l : ℝ, Γ *ᵥ n = l • n := Iff.rfl

/-- A direction `n` is a pure shear direction for `Γ` if `Γ` admits a nonzero eigenvector
orthogonal to `n`. -/
def IsPureShear (Γ : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ) : Prop :=
  ∃ U : Fin 3 → ℝ, U ≠ 0 ∧ dotProduct n U = 0 ∧ ∃ l : ℝ, Γ *ᵥ U = l • U

theorem isPureShear_def (Γ : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ) :
    IsPureShear Γ n =
      ∃ U : Fin 3 → ℝ, U ≠ 0 ∧ dotProduct n U = 0 ∧ ∃ l : ℝ, Γ *ᵥ U = l • U := rfl

@[simp]
theorem isPureShear_iff {Γ : Matrix (Fin 3) (Fin 3) ℝ} {n : Fin 3 → ℝ} :
    IsPureShear Γ n ↔
      ∃ U : Fin 3 → ℝ, U ≠ 0 ∧ dotProduct n U = 0 ∧ ∃ l : ℝ, Γ *ᵥ U = l • U := Iff.rfl

/-- The exact discriminant of the monic cubic polynomial $\lambda^3 + M\lambda^2 + P\lambda + Q$. -/
def cubicDiscriminant (M P Q : ℝ) : ℝ :=
  M ^ 2 * P ^ 2 - 4 * P ^ 3 - 4 * M ^ 3 * Q + 18 * M * P * Q - 27 * Q ^ 2

theorem cubicDiscriminant_def (M P Q : ℝ) :
    cubicDiscriminant M P Q =
      M ^ 2 * P ^ 2 - 4 * P ^ 3 - 4 * M ^ 3 * Q + 18 * M * P * Q - 27 * Q ^ 2 := rfl

/-- The speed parameter $\sigma = -3 \det(\mathbf{Y}) / \mathrm{tr}(\mathbf{Y}^2)$.
For $\mathbf{Y} = 0$ (spherical axis), this evaluates to $0$. -/
noncomputable def speedParam (Y : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  -3 * Y.det / (Y ^ 2).trace

theorem speedParam_def (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    speedParam Y = -3 * Y.det / (Y ^ 2).trace := rfl

/-- A prolate acoustic axis has a strictly negative double eigenvalue of the reduced tensor
($\sigma < 0$). -/
def IsProlateAxis (Y : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  IsAcousticAxis Y ∧ speedParam Y < 0

theorem isProlateAxis_def (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    IsProlateAxis Y = (IsAcousticAxis Y ∧ speedParam Y < 0) := rfl

@[simp]
theorem isProlateAxis_iff {Y : Matrix (Fin 3) (Fin 3) ℝ} :
    IsProlateAxis Y ↔ IsAcousticAxis Y ∧ speedParam Y < 0 := Iff.rfl

/-- An oblate acoustic axis has a strictly positive double eigenvalue of the reduced tensor
($\sigma > 0$). -/
def IsOblateAxis (Y : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  IsAcousticAxis Y ∧ 0 < speedParam Y

theorem isOblateAxis_def (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    IsOblateAxis Y = (IsAcousticAxis Y ∧ 0 < speedParam Y) := rfl

@[simp]
theorem isOblateAxis_iff {Y : Matrix (Fin 3) (Fin 3) ℝ} :
    IsOblateAxis Y ↔ IsAcousticAxis Y ∧ 0 < speedParam Y := Iff.rfl

/-- A spherical acoustic axis has a triple eigenvalue of the reduced tensor ($\sigma = 0$,
equivalently $\mathbf{Y} = 0$ for symmetric traceless $\mathbf{Y}$). -/
def IsSphericalAxis (Y : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  IsAcousticAxis Y ∧ speedParam Y = 0

theorem isSphericalAxis_def (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    IsSphericalAxis Y = (IsAcousticAxis Y ∧ speedParam Y = 0) := rfl

@[simp]
theorem isSphericalAxis_iff {Y : Matrix (Fin 3) (Fin 3) ℝ} :
    IsSphericalAxis Y ↔ IsAcousticAxis Y ∧ speedParam Y = 0 := Iff.rfl

/-! ### 3. Core $3 \times 3$ Matrix Invariants and Traceless Identities -/

/-- A real symmetric matrix is Hermitian. -/
theorem isHermitian_of_isSymm {n : Type*} {A : Matrix n n ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hA.eq

/-- Characteristic polynomial of a $3 \times 3$ real matrix in terms of the fundamental invariants
$M = -\mathrm{tr}\,\Gamma$, $P = \frac{1}{2}((\mathrm{tr}\,\Gamma)^2 - \mathrm{tr}\,\Gamma^2)$,
and $Q = -\det\,\Gamma$. -/
theorem charpoly_fin_three_invariants (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    Γ.charpoly =
      X ^ 3 + C (-Γ.trace) * X ^ 2 +
        C ((1 / 2 : ℝ) * (Γ.trace ^ 2 - (Γ ^ 2).trace)) * X + C (-Γ.det) := by
  rw [Matrix.charpoly_fin_three_eq]
  have hp : (Γ 0 0 * Γ 1 1 - Γ 0 1 * Γ 1 0) + (Γ 0 0 * Γ 2 2 - Γ 0 2 * Γ 2 0) +
      (Γ 1 1 * Γ 2 2 - Γ 1 2 * Γ 2 1) = (1 / 2 : ℝ) * (Γ.trace ^ 2 - (Γ ^ 2).trace) := by
    simp only [Matrix.trace, Matrix.diag_apply, sq, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  rw [hp]
  simp only [map_neg]
  ring

/-- Depressed characteristic polynomial of a traceless $3 \times 3$ matrix:
$\det(\rho\mathbf{I} - \mathbf{Y}) = \rho^3 - \frac{1}{2}(\mathrm{tr}\,\mathbf{Y}^2)\rho -
\det\,\mathbf{Y}$. -/
theorem charpoly_traceless_fin_three {Y : Matrix (Fin 3) (Fin 3) ℝ} (htr : Y.trace = 0) :
    Y.charpoly = X ^ 3 + C (-(1 / 2 : ℝ) * (Y ^ 2).trace) * X + C (-Y.det) := by
  rw [charpoly_fin_three_invariants, htr]
  have h1 : (1 / 2 : ℝ) * ((0 : ℝ) ^ 2 - (Y ^ 2).trace) = -(1 / 2 : ℝ) * (Y ^ 2).trace := by ring
  rw [h1]
  simp only [neg_zero, map_zero, zero_mul, add_zero]

/-- Cayley–Hamilton identity for a traceless $3 \times 3$ matrix:
$\mathbf{Y}^3 - \frac{1}{2}(\mathrm{tr}\,\mathbf{Y}^2)\mathbf{Y} - (\det\,\mathbf{Y})\mathbf{I} =
0$. -/
theorem cayley_hamilton_traceless {Y : Matrix (Fin 3) (Fin 3) ℝ} (htr : Y.trace = 0) :
    Y ^ 3 - ((1 / 2 : ℝ) * (Y ^ 2).trace) • Y - Y.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  have hch := Matrix.aeval_self_charpoly Y
  rw [charpoly_traceless_fin_three htr] at hch
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, neg_mul, neg_smul] at hch
  simpa [sub_eq_add_neg, add_assoc] using hch

/-- For any traceless $3 \times 3$ matrix, $\mathrm{tr}(\mathbf{Y}^3) = 3 \det \mathbf{Y}$. -/
theorem trace_cube_eq_three_mul_det {Y : Matrix (Fin 3) (Fin 3) ℝ} (htr : Y.trace = 0) :
    (Y ^ 3).trace = 3 * Y.det := by
  have h := congrArg Matrix.trace (cayley_hamilton_traceless htr)
  simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr, mul_zero, sub_zero,
    Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, Matrix.trace_zero] at h
  linarith

/-- For a symmetric $3 \times 3$ matrix, $\mathrm{tr}(A^2) = \sum_{i,j} A_{ij}^2$. -/
theorem trace_sq_eq_sum_sq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    (A ^ 2).trace = ∑ i : Fin 3, ∑ j : Fin 3, A i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, sq, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : A j i = A i j := congrFun (congrFun hA.eq i) j
  rw [hji]

/-- For a symmetric $3 \times 3$ matrix, $\mathrm{tr}(A^2) \ge 0$. -/
theorem trace_sq_nonneg {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    0 ≤ (A ^ 2).trace := by
  rw [trace_sq_eq_sum_sq hA]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- For a symmetric $3 \times 3$ matrix, $\mathrm{tr}(A^2) = 0 \iff A = 0$. -/
theorem trace_sq_eq_zero_iff {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    (A ^ 2).trace = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [trace_sq_eq_sum_sq hA] at h
    have hi_all := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j))).mp h
    ext i j
    have hi := hi_all i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (A i k))).mp hi j
      (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  · rintro rfl
    simp

/-- For a symmetric $3 \times 3$ matrix, $A^2 = 0 \iff A = 0$. -/
theorem sq_eq_zero_iff_of_isSymm {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    A ^ 2 = 0 ↔ A = 0 := by
  constructor
  · intro h
    exact (trace_sq_eq_zero_iff hA).mp (by rw [h, Matrix.trace_zero])
  · rintro rfl
    simp

/-- For any traceless $3 \times 3$ matrix, $\mathrm{adj}\,\mathbf{Y} = \mathbf{Y}^2 -
\frac{1}{2}(\mathrm{tr}\,\mathbf{Y}^2)\mathbf{I}$. -/
theorem adjugate_traceless_eq {Y : Matrix (Fin 3) (Fin 3) ℝ} (htr : Y.trace = 0) :
    Y.adjugate = Y ^ 2 - ((1 / 2 : ℝ) * (Y ^ 2).trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have htr' : Y 0 0 + Y 1 1 + Y 2 2 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_three, add_assoc] using htr
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.adjugate_apply,
      Matrix.det_fin_three, Matrix.updateRow_apply, Pi.single_apply, Matrix.sub_apply, sq,
      Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_three, smul_eq_mul, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero,
      one_mul, zero_mul]
  · linear_combination ((1 / 2 : ℝ) * (Y 0 0 + Y 1 1 + Y 2 2) - Y 0 0) * htr'
  · linear_combination -Y 0 1 * htr'
  · linear_combination -Y 0 2 * htr'
  · linear_combination -Y 1 0 * htr'
  · linear_combination ((1 / 2 : ℝ) * (Y 0 0 + Y 1 1 + Y 2 2) - Y 1 1) * htr'
  · linear_combination -Y 1 2 * htr'
  · linear_combination -Y 2 0 * htr'
  · linear_combination -Y 2 1 * htr'
  · linear_combination ((1 / 2 : ℝ) * (Y 0 0 + Y 1 1 + Y 2 2) - Y 2 2) * htr'

/-- For any traceless $3 \times 3$ matrix, $\mathrm{tr}(\mathrm{adj}\,\mathbf{Y}) =
-\frac{1}{2}\,\mathrm{tr}(\mathbf{Y}^2)$. -/
theorem trace_adjugate_traceless {Y : Matrix (Fin 3) (Fin 3) ℝ} (htr : Y.trace = 0) :
    Y.adjugate.trace = -(1 / 2 : ℝ) * (Y ^ 2).trace := by
  rw [adjugate_traceless_eq htr, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
  simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
  ring

/-- For any traceless $3 \times 3$ matrix and any scalar $\rho$,
$\mathrm{adj}(\rho\mathbf{I} - \mathbf{Y}) = \rho^2 \mathbf{I} + \rho \mathbf{Y} +
\mathrm{adj}\,\mathbf{Y}$. -/
theorem adjugate_smul_one_sub_traceless {Y : Matrix (Fin 3) (Fin 3) ℝ} (htr : Y.trace = 0)
    (r : ℝ) :
    (r • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Y).adjugate =
      r ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) + r • Y + Y.adjugate := by
  have htr' : Y 0 0 + Y 1 1 + Y 2 2 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_three, add_assoc] using htr
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.adjugate_apply,
      Matrix.det_fin_three, Matrix.updateRow_apply, Pi.single_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, one_mul, zero_mul]
  · linear_combination -r * htr'
  · ring
  · ring
  · ring
  · linear_combination -r * htr'
  · ring
  · ring
  · ring
  · linear_combination -r * htr'

/-! ### 4. Spectral Bridges and Characterizations of `IsAcousticAxis` -/

/-- Orthogonal diagonalization of a real symmetric $3 \times 3$ matrix. -/
theorem exists_orthogonal_diagonal_of_isSymm {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ,
      Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
        A = Q * Matrix.diagonal (isHermitian_of_isSymm hA).eigenvalues * Qᵀ := by
  let hH := isHermitian_of_isSymm hA
  let Q : Matrix (Fin 3) (Fin 3) ℝ := hH.eigenvectorUnitary
  refine ⟨Q, ?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    have hmem := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hmem
  · have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Function.comp_def] using hspec

/-- Helper relating `charpoly` of a real symmetric $3 \times 3$ matrix to its eigenvalues. -/
theorem charpoly_eq_prod_eigenvalues_fin_three {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    A.charpoly =
      (X - C ((isHermitian_of_isSymm hA).eigenvalues 0)) *
        (X - C ((isHermitian_of_isSymm hA).eigenvalues 1)) *
        (X - C ((isHermitian_of_isSymm hA).eigenvalues 2)) := by
  have h := (isHermitian_of_isSymm hA).charpoly_eq
  simpa [Fin.prod_univ_three, mul_assoc] using h

/-- Equality of monic degree-3 factored polynomials implies equality of their root multisets. -/
private lemma multiset_of_prod_linear_eq {a b c d e f : ℝ}
    (h : (X - C a) * (X - C b) * (X - C c) = (X - C d) * (X - C e) * (X - C f)) :
    ({a, b, c} : Multiset ℝ) = {d, e, f} := by
  have hr := congrArg Polynomial.roots h
  have h1 : ((X - C a) * (X - C b) * (X - C c)).roots = {a, b, c} := by
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero a)
        (Polynomial.X_sub_C_ne_zero b)) (Polynomial.X_sub_C_ne_zero c)),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero a)
        (Polynomial.X_sub_C_ne_zero b)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have h2 : ((X - C d) * (X - C e) * (X - C f)).roots = {d, e, f} := by
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero d)
        (Polynomial.X_sub_C_ne_zero e)) (Polynomial.X_sub_C_ne_zero f)),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero d)
        (Polynomial.X_sub_C_ne_zero e)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  rw [h1, h2] at hr
  exact hr

/-- For a real symmetric $3 \times 3$ matrix, `IsAcousticAxis A` holds if and only if at least two
of its eigenvalues coincide. -/
theorem isAcousticAxis_iff_exists_eq_eigenvalues {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    IsAcousticAxis A ↔
      ∃ i j : Fin 3, i ≠ j ∧
        (isHermitian_of_isSymm hA).eigenvalues i = (isHermitian_of_isSymm hA).eigenvalues j := by
  let e := (isHermitian_of_isSymm hA).eigenvalues
  have hcharA : A.charpoly = (X - C (e 0)) * (X - C (e 1)) * (X - C (e 2)) :=
    charpoly_eq_prod_eigenvalues_fin_three hA
  constructor
  · rintro ⟨a, b, hchar⟩
    rw [hcharA, sq] at hchar
    have hms := multiset_of_prod_linear_eq hchar
    have hcard : ({a, a, b} : Multiset ℝ).count a ≥ 2 := by
      have h1 : ({a, a, b} : Multiset ℝ).count a = ({a, b} : Multiset ℝ).count a + 1 :=
        Multiset.count_cons_self a {a, b}
      have h2 : ({a, b} : Multiset ℝ).count a = ({b} : Multiset ℝ).count a + 1 :=
        Multiset.count_cons_self a {b}
      omega
    have hcard' : ({e 0, e 1, e 2} : Multiset ℝ).count a ≥ 2 := by
      rw [hms]
      exact hcard
    by_contra hne
    push Not at hne
    have h01 : e 0 ≠ e 1 := hne 0 1 (by decide)
    have h02 : e 0 ≠ e 2 := hne 0 2 (by decide)
    have h12 : e 1 ≠ e 2 := hne 1 2 (by decide)
    have hle : ({e 0, e 1, e 2} : Multiset ℝ).count a ≤ 1 := by
      by_cases ha0 : a = e 0
      · subst ha0
        simp [h01, h02]
      · by_cases ha1 : a = e 1
        · subst ha1
          simp [Ne.symm h01, h12]
        · by_cases ha2 : a = e 2
          · subst ha2
            simp [Ne.symm h02, Ne.symm h12]
          · simp [ha0, ha1, ha2]
    omega
  · rintro ⟨i, j, hij, heq⟩
    rw [isAcousticAxis_iff]
    change e i = e j at heq
    fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk]
    · exact ⟨e 1, e 2, by ring⟩
    · exact ⟨e 2, e 1, by ring⟩
    · exact ⟨e 0, e 2, by ring⟩
    · exact ⟨e 2, e 0, by ring⟩
    · exact ⟨e 0, e 1, by ring⟩
    · exact ⟨e 1, e 0, by ring⟩

/-- For a real symmetric $3 \times 3$ matrix, `IsAcousticAxis A` holds if and only if its
characteristic polynomial has a real root of multiplicity at least 2 (common root with its
derivative). -/
theorem isAcousticAxis_iff_exists_multiple_root {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    IsAcousticAxis A ↔
      ∃ r : ℝ, A.charpoly.IsRoot r ∧ (Polynomial.derivative A.charpoly).IsRoot r := by
  let e := (isHermitian_of_isSymm hA).eigenvalues
  have hchar : A.charpoly = (X - C (e 0)) * (X - C (e 1)) * (X - C (e 2)) :=
    charpoly_eq_prod_eigenvalues_fin_three hA
  have hderiv : Polynomial.derivative A.charpoly =
      (X - C (e 1)) * (X - C (e 2)) + (X - C (e 0)) * (X - C (e 2)) +
        (X - C (e 0)) * (X - C (e 1)) := by
    rw [hchar]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, mul_one]
    ring
  rw [isAcousticAxis_iff_exists_eq_eigenvalues hA]
  constructor
  · rintro ⟨i, j, hij, heq⟩
    change e i = e j at heq
    refine ⟨e i, ?_, ?_⟩
    · rw [Polynomial.IsRoot, hchar]
      fin_cases i <;> simp [Polynomial.eval_mul, Polynomial.eval_sub]
    · rw [Polynomial.IsRoot, hderiv]
      fin_cases i <;> fin_cases j <;> simp_all [Polynomial.eval_add, Polynomial.eval_mul]
  · rintro ⟨r, hr, hdr⟩
    rw [Polynomial.IsRoot, hchar] at hr
    rw [Polynomial.IsRoot, hderiv] at hdr
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      mul_eq_zero, sub_eq_zero] at hr
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hdr
    rcases hr with (rfl | rfl) | rfl
    · have hdr' : (e 0 - e 1) * (e 0 - e 2) = 0 := by linarith
      rcases mul_eq_zero.mp hdr' with h01 | h02
      · exact ⟨0, 1, by decide, sub_eq_zero.mp h01⟩
      · exact ⟨0, 2, by decide, sub_eq_zero.mp h02⟩
    · have hdr' : (e 1 - e 0) * (e 1 - e 2) = 0 := by linarith
      rcases mul_eq_zero.mp hdr' with h10 | h12
      · exact ⟨1, 0, by decide, sub_eq_zero.mp h10⟩
      · exact ⟨1, 2, by decide, sub_eq_zero.mp h12⟩
    · have hdr' : (e 2 - e 0) * (e 2 - e 1) = 0 := by linarith
      rcases mul_eq_zero.mp hdr' with h20 | h21
      · exact ⟨2, 0, by decide, sub_eq_zero.mp h20⟩
      · exact ⟨2, 1, by decide, sub_eq_zero.mp h21⟩

/-- Shifting a matrix by a scalar multiple of the identity shifts its characteristic polynomial:
$(A - c\mathbf{I}).\mathrm{charpoly} = A.\mathrm{charpoly}.\mathrm{comp}(X + C\,c)$. -/
theorem charpoly_sub_smul_one (A : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) :
    (A - c • (1 : Matrix (Fin 3) (Fin 3) ℝ)).charpoly = A.charpoly.comp (X + C c) := by
  rw [charpoly_fin_three_invariants, charpoly_fin_three_invariants]
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.C_comp]
  have htr : -(A - c • (1 : Matrix (Fin 3) (Fin 3) ℝ)).trace = 3 * c - A.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three, ↓reduceIte, mul_one]
    ring
  have hp : (1 / 2 : ℝ) * ((A - c • (1 : Matrix (Fin 3) (Fin 3) ℝ)).trace ^ 2 -
      ((A - c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ^ 2).trace) =
      3 * c ^ 2 - 2 * c * A.trace + (1 / 2 : ℝ) * (A.trace ^ 2 - (A ^ 2).trace) := by
    simp only [Matrix.trace, Matrix.diag_apply, sq, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, sub_zero]
    ring
  have hdet : -(A - c • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det =
      c ^ 3 - c ^ 2 * A.trace + c * ((1 / 2 : ℝ) * (A.trace ^ 2 - (A ^ 2).trace)) - A.det := by
    simp only [Matrix.det_fin_three, Matrix.trace, Matrix.diag_apply, sq, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, sub_zero]
    ring
  rw [htr, hp, hdet]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  ring

/-- The acoustic axis property is invariant under passing to the reduced Christoffel tensor. -/
theorem isAcousticAxis_iff_reduced {Γ : Matrix (Fin 3) (Fin 3) ℝ} :
    IsAcousticAxis Γ ↔ IsAcousticAxis (reducedChristoffel Γ) := by
  set γ := traceParam Γ
  have hcomp : (reducedChristoffel Γ).charpoly = Γ.charpoly.comp (X + C γ) := by
    rw [reducedChristoffel_eq]
    exact charpoly_sub_smul_one Γ γ
  constructor
  · rintro ⟨a, b, hchar⟩
    refine ⟨a - γ, b - γ, ?_⟩
    rw [hcomp, hchar]
    simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.C_comp, map_sub]
    ring
  · rintro ⟨a, b, hchar⟩
    refine ⟨a + γ, b + γ, ?_⟩
    have hback : Γ.charpoly = (reducedChristoffel Γ).charpoly.comp (X - C γ) := by
      rw [hcomp, Polynomial.comp_assoc]
      have hid : (X + C γ).comp (X - C γ) = X := by
        simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
        ring
      rw [hid, Polynomial.comp_X]
    rw [hback, hchar]
    simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.C_comp, map_add]
    ring

/-- Extracting the $X^2$, $X^1$, and $X^0$ coefficients from an equality of monic cubics. -/
private lemma monic_cubic_coeffs_eq {a₂ a₁ a₀ b₂ b₁ b₀ : ℝ}
    (h : X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ =
      X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀) :
    a₂ = b₂ ∧ a₁ = b₁ ∧ a₀ = b₀ := by
  have hc2 := congrArg (fun p : ℝ[X] ↦ p.coeff 2) h
  have hc1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h
  have hc0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc2 hc1 hc0
  norm_num at hc2 hc1 hc0
  exact ⟨hc2, hc1, hc0⟩

/-- For a traceless $3 \times 3$ matrix, `IsAcousticAxis Y` holds iff `Y.charpoly = (X - C σ)^2 *
(X + C (2 * σ))` for some $\sigma \in \mathbb{R}$. -/
theorem isAcousticAxis_traceless_iff {Y : Matrix (Fin 3) (Fin 3) ℝ} (htr : Y.trace = 0) :
    IsAcousticAxis Y ↔
      ∃ σ : ℝ, Y.charpoly = (X - C σ) ^ 2 * (X + C (2 * σ)) := by
  constructor
  · rintro ⟨a, b, hchar⟩
    have h1 := charpoly_traceless_fin_three htr
    have hpoly : (X - C a) ^ 2 * (X - C b) =
        X ^ 3 + C (-(2 * a + b)) * X ^ 2 + C (a ^ 2 + 2 * a * b) * X + C (-(a ^ 2 * b)) := by
      simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]
      ring
    have heq : X ^ 3 + C (-(2 * a + b)) * X ^ 2 + C (a ^ 2 + 2 * a * b) * X + C (-(a ^ 2 * b)) =
        X ^ 3 + C 0 * X ^ 2 + C (-(1 / 2 : ℝ) * (Y ^ 2).trace) * X + C (-Y.det) := by
      rw [← hpoly, ← hchar, h1]
      simp
    have hba : -(2 * a + b) = 0 := (monic_cubic_coeffs_eq heq).1
    have hb : b = -2 * a := by linarith
    refine ⟨a, ?_⟩
    rw [hchar, hb]
    simp only [neg_mul, map_neg, sub_neg_eq_add]
  · rintro ⟨σ, hchar⟩
    refine ⟨σ, -2 * σ, ?_⟩
    rw [hchar]
    simp only [neg_mul, map_neg, sub_neg_eq_add]

/-- Orthogonal conjugation preserves the characteristic polynomial and hence `IsAcousticAxis`. -/
theorem charpoly_conj_orthogonal {A Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    (Q * A * Qᵀ).charpoly = A.charpoly := by
  rw [Matrix.mem_orthogonalGroup_iff'] at hQ
  have hchar := Matrix.charpoly_mul_comm (Q * A) Qᵀ
  rw [← Matrix.mul_assoc, hQ, Matrix.one_mul] at hchar
  exact hchar

/-- `IsAcousticAxis` is invariant under orthogonal coordinate transformations. -/
theorem isAcousticAxis_conj_orthogonal {A Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    IsAcousticAxis (Q * A * Qᵀ) ↔ IsAcousticAxis A := by
  simp only [isAcousticAxis_iff, charpoly_conj_orthogonal hQ]

/-- Nonzero rescaling preserves `IsAcousticAxis`. -/
theorem isAcousticAxis_smul {A : Matrix (Fin 3) (Fin 3) ℝ} {c : ℝ} (hc : c ≠ 0) :
    IsAcousticAxis (c • A) ↔ IsAcousticAxis A := by
  have hchar_smul : ∀ (B : Matrix (Fin 3) (Fin 3) ℝ) (k : ℝ),
      (k • B).charpoly =
        X ^ 3 + C (-k * B.trace) * X ^ 2 +
          C (k ^ 2 * ((1 / 2 : ℝ) * (B.trace ^ 2 - (B ^ 2).trace))) * X +
          C (-k ^ 3 * B.det) := by
    intro B k
    rw [charpoly_fin_three_invariants, smul_pow, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.det_smul, Fintype.card_fin]
    simp only [smul_eq_mul]
    have ha : -(k * B.trace) = -k * B.trace := by ring
    have hb : (1 / 2 : ℝ) * ((k * B.trace) ^ 2 - k ^ 2 * (B ^ 2).trace) =
        k ^ 2 * ((1 / 2 : ℝ) * (B.trace ^ 2 - (B ^ 2).trace)) := by ring
    have hc' : -(k ^ 3 * B.det) = -k ^ 3 * B.det := by ring
    rw [ha, hb, hc']
  have hfactor : ∀ (B : Matrix (Fin 3) (Fin 3) ℝ) (a b k : ℝ),
      B.charpoly = (X - C a) ^ 2 * (X - C b) →
      (k • B).charpoly = (X - C (k * a)) ^ 2 * (X - C (k * b)) := by
    intro B a b k hB
    have hBinv := charpoly_fin_three_invariants B
    have hexp : (X - C a) ^ 2 * (X - C b) =
        X ^ 3 + C (-(2 * a + b)) * X ^ 2 + C (a ^ 2 + 2 * a * b) * X + C (-(a ^ 2 * b)) := by
      simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]
      ring
    obtain ⟨hc2, hc1, hc0⟩ := monic_cubic_coeffs_eq (hBinv.symm.trans (hB.trans hexp))
    rw [hchar_smul]
    have htarget : (X - C (k * a)) ^ 2 * (X - C (k * b)) =
        X ^ 3 + C (-(2 * (k * a) + k * b)) * X ^ 2 +
          C ((k * a) ^ 2 + 2 * (k * a) * (k * b)) * X +
          C (-((k * a) ^ 2 * (k * b))) := by
      simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]
      ring
    rw [htarget]
    have h2 : -k * B.trace = -(2 * (k * a) + k * b) := by linear_combination k * hc2
    have h1 : k ^ 2 * ((1 / 2 : ℝ) * (B.trace ^ 2 - (B ^ 2).trace)) =
        (k * a) ^ 2 + 2 * (k * a) * (k * b) := by linear_combination k ^ 2 * hc1
    have h0 : -k ^ 3 * B.det = -((k * a) ^ 2 * (k * b)) := by linear_combination k ^ 3 * hc0
    rw [h2, h1, h0]
  constructor
  · rintro ⟨a, b, h⟩
    have hinv := hfactor (c • A) a b c⁻¹ h
    rw [inv_smul_smul₀ hc] at hinv
    exact ⟨c⁻¹ * a, c⁻¹ * b, hinv⟩
  · rintro ⟨a, b, h⟩
    exact ⟨c * a, c * b, hfactor A a b c h⟩

/-- The zero matrix is trivially an acoustic axis (spherical axis). -/
theorem isAcousticAxis_zero : IsAcousticAxis (0 : Matrix (Fin 3) (Fin 3) ℝ) := by
  refine ⟨0, 0, ?_⟩
  rw [charpoly_traceless_fin_three (by simp)]
  simp only [zero_pow (by decide : 2 ≠ 0), Matrix.trace_zero, mul_zero, Matrix.det_zero,
    neg_zero, map_zero, zero_mul, add_zero, sub_zero]
  ring

/-- Orthogonal diagonalization into the canonical acoustic-axis form $\mathrm{diag}(\sigma,
\sigma, -2\sigma)$ for any symmetric traceless $3 \times 3$ matrix with characteristic polynomial
$(X - \sigma)^2 (X + 2\sigma)$. -/
theorem exists_orthogonal_diag_acousticAxis {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hY : Y.IsSymm) {σ : ℝ}
    (hchar : Y.charpoly = (X - C σ) ^ 2 * (X + C (2 * σ))) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ,
      Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
        Y = Q * Matrix.diagonal ![σ, σ, -2 * σ] * Qᵀ := by
  obtain ⟨Q₀, hQ₀, hdiag⟩ := exists_orthogonal_diagonal_of_isSymm hY
  let e := (isHermitian_of_isSymm hY).eigenvalues
  have hchar_e : (X - C σ) ^ 2 * (X + C (2 * σ)) =
      (X - C (e 0)) * (X - C (e 1)) * (X - C (e 2)) :=
    hchar.symm.trans (charpoly_eq_prod_eigenvalues_fin_three hY)
  have he_mem : ∀ i : Fin 3, e i = σ ∨ e i = -2 * σ := by
    intro i
    have hroot : ((X - C σ) ^ 2 * (X + C (2 * σ))).eval (e i) = 0 := by
      rw [hchar_e]
      fin_cases i <;> simp [Polynomial.eval_mul, Polynomial.eval_sub]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sq_eq_zero_iff] at hroot
    rcases hroot with h1 | h2
    · left; linarith
    · right; linarith
  have hsum : e 0 + e 1 + e 2 = 0 := by
    have h1 : (X - C σ) ^ 2 * (X + C (2 * σ)) =
        X ^ 3 + C 0 * X ^ 2 + C (-3 * σ ^ 2) * X + C (2 * σ ^ 3) := by
      simp only [map_zero, map_neg, map_mul, map_pow, map_ofNat]
      ring
    have h2 : (X - C (e 0)) * (X - C (e 1)) * (X - C (e 2)) =
        X ^ 3 + C (-(e 0 + e 1 + e 2)) * X ^ 2 +
          C (e 0 * e 1 + e 0 * e 2 + e 1 * e 2) * X + C (-(e 0 * e 1 * e 2)) := by
      simp only [map_neg, map_add, map_mul]
      ring
    have hc2 := (monic_cubic_coeffs_eq (h1.symm.trans (hchar_e.trans h2))).1
    linarith
  have hperm : ∃ π : Equiv.Perm (Fin 3), ∀ i : Fin 3, e (π i) = ![σ, σ, -2 * σ] i := by
    rcases he_mem 0 with h0 | h0 <;> rcases he_mem 1 with h1 | h1 <;>
      rcases he_mem 2 with h2 | h2
    · have hσ : σ = 0 := by linarith
      refine ⟨Equiv.refl (Fin 3), fun i ↦ ?_⟩
      fin_cases i <;> simp [h0, h1, h2, hσ]
    · refine ⟨Equiv.refl (Fin 3), fun i ↦ ?_⟩
      fin_cases i <;> simp [h0, h1, h2]
    · refine ⟨Equiv.swap (1 : Fin 3) 2, fun i ↦ ?_⟩
      fin_cases i <;> simp [Equiv.swap_apply_def, h0, h1, h2]
    · have hσ : σ = 0 := by linarith
      refine ⟨Equiv.refl (Fin 3), fun i ↦ ?_⟩
      fin_cases i <;> simp [h0, h1, h2, hσ]
    · refine ⟨Equiv.swap (0 : Fin 3) 2, fun i ↦ ?_⟩
      fin_cases i <;> simp [Equiv.swap_apply_def, h0, h1, h2]
    · have hσ : σ = 0 := by linarith
      refine ⟨Equiv.refl (Fin 3), fun i ↦ ?_⟩
      fin_cases i <;> simp [h0, h1, h2, hσ]
    · have hσ : σ = 0 := by linarith
      refine ⟨Equiv.refl (Fin 3), fun i ↦ ?_⟩
      fin_cases i <;> simp [h0, h1, h2, hσ]
    · have hσ : σ = 0 := by linarith
      refine ⟨Equiv.refl (Fin 3), fun i ↦ ?_⟩
      fin_cases i <;> simp [h0, h1, h2, hσ]
  obtain ⟨π, hπ⟩ := hperm
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = π j then 1 else 0
  have hPorth : P ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (π.symm i)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro k _ hk
      have hne : i ≠ π k := fun h ↦ hk ((Equiv.symm_apply_eq π).mpr h).symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPdiag : P * Matrix.diagonal ![σ, σ, -2 * σ] * Pᵀ = Matrix.diagonal e := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (π.symm i)]
    · rw [Finset.sum_eq_single (π.symm i)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul, ← hπ]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      have hne : i ≠ π k := fun h ↦ hk ((Equiv.symm_apply_eq π).mpr h).symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨Q₀ * P, mul_mem hQ₀ hPorth, ?_⟩
  calc
    Y = Q₀ * Matrix.diagonal e * Q₀ᵀ := hdiag
    _ = Q₀ * (P * Matrix.diagonal ![σ, σ, -2 * σ] * Pᵀ) * Q₀ᵀ := by rw [hPdiag]
    _ = Q₀ * P * Matrix.diagonal ![σ, σ, -2 * σ] * (Q₀ * P)ᵀ := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]

end Papers.arxiv_2407_06717
