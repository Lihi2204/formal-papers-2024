module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondrej Maxian, Aleksandar Donev, "A
   simulation platform for slender, semiflexible, and inextensible fibers with Brownian
   hydrodynamics and steric repulsion", arXiv:2408.15913 (v2; initial submission v1),
   https://arxiv.org/abs/2408.15913v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15913.SpectralSaddlePoint

/-!
# Deterministic Backward Euler, Preconditioner, and Time-Lagging

This module formalizes Sections 5.1--5.1.1 of Maxian and Donev (`arXiv:2408.15913v2`) under
standard Lean axioms: the deterministic linearized backward Euler saddle-point integrator, its
unconditional solvability and bending-energy dissipation stability, the block-diagonal fiber
mobility preconditioner, the time-lagged nonlocal backward Euler system, and the exact GMRES
residual perturbation equivalence.

## Source correspondence

Corresponds to `NonLocalHydroTemporal.tex` (`arXiv:2408.15913v2`),
Section 5.1 (`\label{sec:TInt}`, lines 584--660).

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2408_15913

/-! ### 1. Deterministic Linearized Backward Euler Saddle-Point System -/

section DeterministicBE

/-- Linearized trial position update $\mathbf{X}_{n+1,*} = \mathbf{X}_n + \Delta t\,\mathbf{K}_n
\boldsymbol{\alpha}_n$. -/
def linearizedPositionUpdate {m k : Type*} [Fintype k] (Xn : m → ℝ) (dt : ℝ)
    (Kn : Matrix m k ℝ) (αn : k → ℝ) : m → ℝ :=
  Xn + dt • (Kn *ᵥ αn)

/-- Definitional unfolding of `linearizedPositionUpdate`. -/
theorem linearizedPositionUpdate_def {m k : Type*} [Fintype k] (Xn : m → ℝ) (dt : ℝ)
    (Kn : Matrix m k ℝ) (αn : k → ℝ) :
    linearizedPositionUpdate Xn dt Kn αn = Xn + dt • (Kn *ᵥ αn) := by rfl

/-- Coordinate evaluation of `linearizedPositionUpdate`. -/
@[simp, grind =] theorem linearizedPositionUpdate_apply {m k : Type*} [Fintype k] (Xn : m → ℝ)
    (dt : ℝ) (Kn : Matrix m k ℝ) (αn : k → ℝ) (i : m) :
    linearizedPositionUpdate Xn dt Kn αn i = Xn i + dt * (Kn *ᵥ αn) i := by rfl

/-- At zero time step `dt = 0`, `linearizedPositionUpdate` returns `Xn`. -/
@[simp] theorem linearizedPositionUpdate_zero_dt {m k : Type*} [Fintype k] (Xn : m → ℝ)
    (Kn : Matrix m k ℝ) (αn : k → ℝ) : linearizedPositionUpdate Xn 0 Kn αn = Xn := by
  simp [linearizedPositionUpdate_def]

/-- At zero kinematic velocity `αn = 0`, `linearizedPositionUpdate` returns `Xn`. -/
@[simp] theorem linearizedPositionUpdate_zero_alpha {m k : Type*} [Fintype k] (Xn : m → ℝ)
    (dt : ℝ) (Kn : Matrix m k ℝ) : linearizedPositionUpdate Xn dt Kn 0 = Xn := by
  simp [linearizedPositionUpdate_def]

/-- $2 \times 2$ block backward Euler saddle-point matrix
$\begin{pmatrix} -\widetilde{\mathbf{M}} & \mathbf{K} + \Delta t \widetilde{\mathbf{M}}
\mathbf{L}\mathbf{K} \\ \mathbf{K}^T & \mathbf{0} \end{pmatrix}$. -/
def implicitBEMatrix {m k : Type*} [Fintype m] (Mfor Lmat : Matrix m m ℝ)
    (Kn : Matrix m k ℝ) (dt : ℝ) : Matrix (m ⊕ k) (m ⊕ k) ℝ :=
  Matrix.fromBlocks (-Mfor) (Kn + dt • (Mfor * Lmat * Kn)) Knᵀ (0 : Matrix k k ℝ)

/-- Definitional unfolding of `implicitBEMatrix`. -/
theorem implicitBEMatrix_def {m k : Type*} [Fintype m] (Mfor Lmat : Matrix m m ℝ)
    (Kn : Matrix m k ℝ) (dt : ℝ) :
    implicitBEMatrix Mfor Lmat Kn dt =
      Matrix.fromBlocks (-Mfor) (Kn + dt • (Mfor * Lmat * Kn)) Knᵀ (0 : Matrix k k ℝ) := by rfl

/-- Solution predicate for the general backward Euler saddle-point linear system with arbitrary
first-block right-hand side `rhs`. -/
def IsGeneralBESolution {m k : Type*} [Fintype m] [Fintype k] (Mfor Lmat : Matrix m m ℝ)
    (Kn : Matrix m k ℝ) (dt : ℝ) (rhs Λn : m → ℝ) (αn : k → ℝ) : Prop :=
  -(Mfor *ᵥ Λn) + (Kn + dt • (Mfor * Lmat * Kn)) *ᵥ αn = rhs ∧ Knᵀ *ᵥ Λn = 0

/-- Definitional unfolding of `IsGeneralBESolution`. -/
theorem isGeneralBESolution_def {m k : Type*} [Fintype m] [Fintype k]
    (Mfor Lmat : Matrix m m ℝ) (Kn : Matrix m k ℝ) (dt : ℝ)
    (rhs Λn : m → ℝ) (αn : k → ℝ) :
    IsGeneralBESolution Mfor Lmat Kn dt rhs Λn αn ↔
      -(Mfor *ᵥ Λn) + (Kn + dt • (Mfor * Lmat * Kn)) *ᵥ αn = rhs ∧ Knᵀ *ᵥ Λn = 0 := by rfl

/-- Characterization of `IsGeneralBESolution`. -/
@[simp, grind =] theorem isGeneralBESolution_iff {m k : Type*} [Fintype m] [Fintype k]
    {Mfor Lmat : Matrix m m ℝ} {Kn : Matrix m k ℝ} {dt : ℝ} {rhs Λn : m → ℝ} {αn : k → ℝ} :
    IsGeneralBESolution Mfor Lmat Kn dt rhs Λn αn ↔
      -(Mfor *ᵥ Λn) + (Kn + dt • (Mfor * Lmat * Kn)) *ᵥ αn = rhs ∧ Knᵀ *ᵥ Λn = 0 := by rfl

/-- Equivalence between `IsGeneralBESolution` and the block-matrix equation
`implicitBEMatrix Mfor Lmat Kn dt *ᵥ Sum.elim Λn αn = Sum.elim rhs 0`. -/
theorem implicitBEMatrix_mulVec_iff_isGeneralBESolution {m k : Type*} [Fintype m] [Fintype k]
    (Mfor Lmat : Matrix m m ℝ) (Kn : Matrix m k ℝ) (dt : ℝ) (rhs Λn : m → ℝ) (αn : k → ℝ) :
    implicitBEMatrix Mfor Lmat Kn dt *ᵥ Sum.elim Λn αn = Sum.elim rhs 0 ↔
      IsGeneralBESolution Mfor Lmat Kn dt rhs Λn αn := by
  rw [implicitBEMatrix_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    neg_mulVec, zero_mulVec, add_zero, isGeneralBESolution_iff]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · ext i; exact congrFun h (Sum.inl i)
  · ext j; exact congrFun h (Sum.inr j)
  · ext (i | j)
    · exact congrFun h1 i
    · exact congrFun h2 j

/-- Solution predicate for the eliminated deterministic linearized backward Euler saddle-point
system with implicit bending and external forcing `Fext`. -/
def IsImplicitBESolution {m k : Type*} [Fintype m] [Fintype k] (Mfor Lmat : Matrix m m ℝ)
    (Kn : Matrix m k ℝ) (dt : ℝ) (Xn Fext Λn : m → ℝ) (αn : k → ℝ) : Prop :=
  -(Mfor *ᵥ Λn) + (Kn + dt • (Mfor * Lmat * Kn)) *ᵥ αn =
      Mfor *ᵥ (-(Lmat *ᵥ Xn) + Fext) ∧
    Knᵀ *ᵥ Λn = 0

/-- Definitional unfolding of `IsImplicitBESolution`. -/
theorem isImplicitBESolution_def {m k : Type*} [Fintype m] [Fintype k]
    (Mfor Lmat : Matrix m m ℝ) (Kn : Matrix m k ℝ) (dt : ℝ)
    (Xn Fext Λn : m → ℝ) (αn : k → ℝ) :
    IsImplicitBESolution Mfor Lmat Kn dt Xn Fext Λn αn ↔
      -(Mfor *ᵥ Λn) + (Kn + dt • (Mfor * Lmat * Kn)) *ᵥ αn =
          Mfor *ᵥ (-(Lmat *ᵥ Xn) + Fext) ∧
        Knᵀ *ᵥ Λn = 0 := by rfl

/-- Characterization of `IsImplicitBESolution`. -/
@[simp, grind =] theorem isImplicitBESolution_iff {m k : Type*} [Fintype m] [Fintype k]
    {Mfor Lmat : Matrix m m ℝ} {Kn : Matrix m k ℝ} {dt : ℝ}
    {Xn Fext Λn : m → ℝ} {αn : k → ℝ} :
    IsImplicitBESolution Mfor Lmat Kn dt Xn Fext Λn αn ↔
      -(Mfor *ᵥ Λn) + (Kn + dt • (Mfor * Lmat * Kn)) *ᵥ αn =
          Mfor *ᵥ (-(Lmat *ᵥ Xn) + Fext) ∧
        Knᵀ *ᵥ Λn = 0 := by rfl

/-- `IsImplicitBESolution` is `IsGeneralBESolution` with right-hand side
`Mfor *ᵥ (-(Lmat *ᵥ Xn) + Fext)`. -/
theorem isImplicitBESolution_iff_isGeneralBESolution {m k : Type*} [Fintype m] [Fintype k]
    (Mfor Lmat : Matrix m m ℝ) (Kn : Matrix m k ℝ) (dt : ℝ)
    (Xn Fext Λn : m → ℝ) (αn : k → ℝ) :
    IsImplicitBESolution Mfor Lmat Kn dt Xn Fext Λn αn ↔
      IsGeneralBESolution Mfor Lmat Kn dt (Mfor *ᵥ (-(Lmat *ᵥ Xn) + Fext)) Λn αn :=
  Iff.rfl

/-- Equivalence between `IsImplicitBESolution` and the $2 \times 2$ block-matrix equation. -/
theorem implicitBEMatrix_mulVec_iff_isImplicitBESolution {m k : Type*} [Fintype m] [Fintype k]
    (Mfor Lmat : Matrix m m ℝ) (Kn : Matrix m k ℝ) (dt : ℝ)
    (Xn Fext Λn : m → ℝ) (αn : k → ℝ) :
    implicitBEMatrix Mfor Lmat Kn dt *ᵥ Sum.elim Λn αn =
        Sum.elim (Mfor *ᵥ (-(Lmat *ᵥ Xn) + Fext)) 0 ↔
      IsImplicitBESolution Mfor Lmat Kn dt Xn Fext Λn αn :=
  implicitBEMatrix_mulVec_iff_isGeneralBESolution Mfor Lmat Kn dt
    (Mfor *ᵥ (-(Lmat *ᵥ Xn) + Fext)) Λn αn

/-- **Exact algebraic equivalence of trial implicit bending and eliminated backward Euler systems.**
Substituting `Xn_star = linearizedPositionUpdate Xn dt Kn αn` into the implicit bending force in
`IsSaddlePointSolution` yields `IsImplicitBESolution` identically for all matrices and step sizes.
-/
theorem isSaddlePointSolution_trial_iff_isImplicitBESolution {m k : Type*} [Fintype m] [Fintype k]
    (Mfor Lmat : Matrix m m ℝ) (Kn : Matrix m k ℝ) (dt : ℝ)
    (Xn Fext Λn : m → ℝ) (αn : k → ℝ) :
    IsSaddlePointSolution Mfor Kn
        (Mfor *ᵥ (-(Lmat *ᵥ linearizedPositionUpdate Xn dt Kn αn) + Fext)) Λn αn ↔
      IsImplicitBESolution Mfor Lmat Kn dt Xn Fext Λn αn := by
  rw [isSaddlePointSolution_iff, isImplicitBESolution_iff]
  refine and_congr ?_ Iff.rfl
  have hexp : Mfor *ᵥ (-(Lmat *ᵥ linearizedPositionUpdate Xn dt Kn αn) + Fext) =
      Mfor *ᵥ (-(Lmat *ᵥ Xn) + Fext) - (dt • (Mfor * Lmat * Kn)) *ᵥ αn := by
    simp only [linearizedPositionUpdate_def, mulVec_add, mulVec_neg, mulVec_smul, smul_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
    abel
  rw [hexp, add_mulVec, ← add_assoc, eq_sub_iff_add_eq]

section PosDefBE

variable {m k : Type*} [Fintype m]

private lemma inv_mulVec_mulVec_unit [DecidableEq m] {M : Matrix m m ℝ} (hM : IsUnit M.det)
    (v : m → ℝ) : M⁻¹ *ᵥ (M *ᵥ v) = v := by
  rw [mulVec_mulVec, M.nonsing_inv_mul hM, one_mulVec]

private lemma mulVec_inv_mulVec_unit [DecidableEq m] {M : Matrix m m ℝ} (hM : IsUnit M.det)
    (v : m → ℝ) : M *ᵥ (M⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, M.mul_nonsing_inv hM, one_mulVec]

/-- Effective backward Euler mobility matrix
$(\widetilde{\mathbf{M}}^{-1} + \Delta t\,\mathbf{L})^{-1}$. -/
def effectiveBEMobility [DecidableEq m] (Mfor Lmat : Matrix m m ℝ) (dt : ℝ) : Matrix m m ℝ :=
  (Mfor⁻¹ + dt • Lmat)⁻¹

/-- Definitional unfolding of `effectiveBEMobility`. -/
theorem effectiveBEMobility_def [DecidableEq m] (Mfor Lmat : Matrix m m ℝ) (dt : ℝ) :
    effectiveBEMobility Mfor Lmat dt = (Mfor⁻¹ + dt • Lmat)⁻¹ := by rfl

/-- If `Mfor` is positive definite, `Lmat` is positive semidefinite, and `0 ≤ dt`, then
`Mfor⁻¹ + dt • Lmat` is strictly positive definite. -/
theorem posDef_inv_add_smul [DecidableEq m] {Mfor Lmat : Matrix m m ℝ} (hM : Mfor.PosDef)
    (hL : Lmat.PosSemidef) {dt : ℝ} (hdt : 0 ≤ dt) :
    (Mfor⁻¹ + dt • Lmat).PosDef := by
  have hMinv : Mfor⁻¹.PosDef := hM.inv
  have hdtL : (dt • Lmat).PosSemidef := hL.smul hdt
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hMinv.isHermitian.add hdtL.isHermitian, fun x hx ↦ ?_⟩
  have h1 : 0 < star x ⬝ᵥ (Mfor⁻¹ *ᵥ x) := hMinv.dotProduct_mulVec_pos hx
  have h2 : 0 ≤ star x ⬝ᵥ ((dt • Lmat) *ᵥ x) := hdtL.dotProduct_mulVec_nonneg x
  rw [add_mulVec, dotProduct_add]
  linarith

/-- Positive-definiteness of `effectiveBEMobility` whenever `Mfor.PosDef`, `Lmat.PosSemidef`, and
`0 ≤ dt`. -/
theorem posDef_effectiveBEMobility [DecidableEq m] {Mfor Lmat : Matrix m m ℝ} (hM : Mfor.PosDef)
    (hL : Lmat.PosSemidef) {dt : ℝ} (hdt : 0 ≤ dt) :
    (effectiveBEMobility Mfor Lmat dt).PosDef :=
  (posDef_inv_add_smul hM hL hdt).inv

/-- **Reduction of general backward Euler saddle-point systems to effective mobility.**
For `Mfor.PosDef`, `Lmat.PosSemidef`, and `0 ≤ dt`, `IsGeneralBESolution Mfor Lmat Kn dt rhs Λn αn`
is equivalent to `IsSaddlePointSolution` with effective mobility
`Meff = (Mfor⁻¹ + dt • Lmat)⁻¹` and force `Mfor⁻¹ *ᵥ rhs`. -/
theorem isGeneralBESolution_iff_isSaddlePointSolution [Fintype k] [DecidableEq m]
    {Mfor Lmat : Matrix m m ℝ} (hM : Mfor.PosDef) (hL : Lmat.PosSemidef) (Kn : Matrix m k ℝ)
    {dt : ℝ} (hdt : 0 ≤ dt) (rhs Λn : m → ℝ) (αn : k → ℝ) :
    IsGeneralBESolution Mfor Lmat Kn dt rhs Λn αn ↔
      IsSaddlePointSolution (effectiveBEMobility Mfor Lmat dt) Kn
        (effectiveBEMobility Mfor Lmat dt *ᵥ (Mfor⁻¹ *ᵥ rhs)) Λn αn := by
  let R := Mfor⁻¹ + dt • Lmat
  have hR : R.PosDef := posDef_inv_add_smul hM hL hdt
  have hdetM : IsUnit Mfor.det := (isUnit_iff_isUnit_det Mfor).mp hM.isUnit
  have hdetR : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR.isUnit
  have hMR : Mfor * R = 1 + dt • (Mfor * Lmat) := by
    simp only [R, Matrix.mul_add, Mfor.mul_nonsing_inv hdetM, Matrix.mul_smul]
  have hMRK : Kn + dt • (Mfor * Lmat * Kn) = Mfor * (R * Kn) := by
    rw [← Matrix.mul_assoc, hMR, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  rw [isGeneralBESolution_iff, isSaddlePointSolution_iff]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h
    have h1 : -Λn + R *ᵥ (Kn *ᵥ αn) = Mfor⁻¹ *ᵥ rhs := by
      have hmul := congrArg (fun v ↦ Mfor⁻¹ *ᵥ v) h
      rw [mulVec_add, mulVec_neg, hMRK, ← mulVec_mulVec αn Mfor (R * Kn),
        ← mulVec_mulVec αn R Kn, inv_mulVec_mulVec_unit hdetM,
        inv_mulVec_mulVec_unit hdetM] at hmul
      exact hmul
    have h2 := congrArg (fun v ↦ R⁻¹ *ᵥ v) h1
    rw [mulVec_add, mulVec_neg, inv_mulVec_mulVec_unit hdetR] at h2
    simpa only [effectiveBEMobility_def, R] using h2
  · intro h
    have h1 : -Λn + R *ᵥ (Kn *ᵥ αn) = Mfor⁻¹ *ᵥ rhs := by
      have hmul := congrArg (fun v ↦ R *ᵥ v) h
      simp only [effectiveBEMobility_def, R] at hmul
      rw [mulVec_add, mulVec_neg, mulVec_inv_mulVec_unit hdetR,
        mulVec_inv_mulVec_unit hdetR] at hmul
      exact hmul
    have h2 := congrArg (fun v ↦ Mfor *ᵥ v) h1
    rw [mulVec_add, mulVec_neg, mulVec_inv_mulVec_unit hdetM] at h2
    have hKeq : Mfor *ᵥ (R *ᵥ (Kn *ᵥ αn)) = (Kn + dt • (Mfor * Lmat * Kn)) *ᵥ αn := by
      rw [hMRK, ← mulVec_mulVec αn Mfor (R * Kn), ← mulVec_mulVec αn R Kn]
    rw [hKeq] at h2
    exact h2

/-- **Reduction of `IsImplicitBESolution` to an effective-mobility saddle-point system.** -/
theorem isImplicitBESolution_iff_isSaddlePointSolution [Fintype k] [DecidableEq m]
    {Mfor Lmat : Matrix m m ℝ} (hM : Mfor.PosDef) (hL : Lmat.PosSemidef) (Kn : Matrix m k ℝ)
    {dt : ℝ} (hdt : 0 ≤ dt) (Xn Fext Λn : m → ℝ) (αn : k → ℝ) :
    IsImplicitBESolution Mfor Lmat Kn dt Xn Fext Λn αn ↔
      IsSaddlePointSolution (effectiveBEMobility Mfor Lmat dt) Kn
        (effectiveBEMobility Mfor Lmat dt *ᵥ (-(Lmat *ᵥ Xn) + Fext)) Λn αn := by
  have hdetM : IsUnit Mfor.det := (isUnit_iff_isUnit_det Mfor).mp hM.isUnit
  rw [isImplicitBESolution_iff_isGeneralBESolution,
    isGeneralBESolution_iff_isSaddlePointSolution hM hL Kn hdt,
    inv_mulVec_mulVec_unit hdetM]

/-- Canonical minimum-norm solution to the general backward Euler saddle-point system for
arbitrary right-hand side `rhs` when `Mfor.PosDef`, `Lmat.PosSemidef`, and `0 ≤ dt`. -/
theorem isGeneralBESolution_canonical [Fintype k] [DecidableEq m] {Mfor Lmat : Matrix m m ℝ}
    (hM : Mfor.PosDef) (hL : Lmat.PosSemidef) (Kn : Matrix m k ℝ) {dt : ℝ} (hdt : 0 ≤ dt)
    (rhs : m → ℝ) :
    let Meff := effectiveBEMobility Mfor Lmat dt
    let F := Mfor⁻¹ *ᵥ rhs
    let α₀ := (Knᵀ * (Mfor⁻¹ + dt • Lmat) * Kn).pinv *ᵥ (Knᵀ *ᵥ F)
    let Λ₀ := (Mfor⁻¹ + dt • Lmat) *ᵥ (projectedMobility Meff Kn *ᵥ F) - F
    IsGeneralBESolution Mfor Lmat Kn dt rhs Λ₀ α₀ ∧
      ∀ β : k → ℝ, Kn *ᵥ β = 0 → α₀ ⬝ᵥ β = 0 := by
  intro Meff F α₀ Λ₀
  have hMeff : Meff.PosDef := posDef_effectiveBEMobility hM hL hdt
  have hR : (Mfor⁻¹ + dt • Lmat).PosDef := posDef_inv_add_smul hM hL hdt
  have hMinv : Meff⁻¹ = Mfor⁻¹ + dt • Lmat := by
    simp only [Meff, effectiveBEMobility_def]
    exact nonsing_inv_nonsing_inv (Mfor⁻¹ + dt • Lmat)
      ((isUnit_iff_isUnit_det _).mp hR.isUnit)
  obtain ⟨hsol, horth⟩ := isSaddlePointSolution_canonical_of_posDef hMeff Kn F
  rw [hMinv] at hsol
  rw [← isGeneralBESolution_iff_isSaddlePointSolution hM hL Kn hdt] at hsol
  exact ⟨hsol, fun β hβ ↦ by simpa only [hMinv] using horth β hβ⟩

/-- Unique constrained velocity for every solution `(Λn, αn)` of `IsGeneralBESolution`. -/
theorem IsGeneralBESolution.velocity_eq [Fintype k] [DecidableEq m] {Mfor Lmat : Matrix m m ℝ}
    (hM : Mfor.PosDef) (hL : Lmat.PosSemidef) {Kn : Matrix m k ℝ} {dt : ℝ} (hdt : 0 ≤ dt)
    {rhs Λn : m → ℝ} {αn : k → ℝ} (hsol : IsGeneralBESolution Mfor Lmat Kn dt rhs Λn αn) :
    Kn *ᵥ αn = projectedMobility (effectiveBEMobility Mfor Lmat dt) Kn *ᵥ (Mfor⁻¹ *ᵥ rhs) := by
  rw [isGeneralBESolution_iff_isSaddlePointSolution hM hL Kn hdt] at hsol
  exact hsol.velocity_eq_projectedMobility (posDef_effectiveBEMobility hM hL hdt)

/-- Unique constraint force for every solution `(Λn, αn)` of `IsGeneralBESolution`. -/
theorem IsGeneralBESolution.constraintForce_eq [Fintype k] [DecidableEq m]
    {Mfor Lmat : Matrix m m ℝ} (hM : Mfor.PosDef) (hL : Lmat.PosSemidef) {Kn : Matrix m k ℝ}
    {dt : ℝ} (hdt : 0 ≤ dt) {rhs Λn : m → ℝ} {αn : k → ℝ}
    (hsol : IsGeneralBESolution Mfor Lmat Kn dt rhs Λn αn) :
    Λn = (Mfor⁻¹ + dt • Lmat) *ᵥ
        (projectedMobility (effectiveBEMobility Mfor Lmat dt) Kn *ᵥ (Mfor⁻¹ *ᵥ rhs)) -
      Mfor⁻¹ *ᵥ rhs := by
  have hR : (Mfor⁻¹ + dt • Lmat).PosDef := posDef_inv_add_smul hM hL hdt
  have hMeff_inv : (effectiveBEMobility Mfor Lmat dt)⁻¹ = Mfor⁻¹ + dt • Lmat := by
    rw [effectiveBEMobility_def]
    exact nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hR.isUnit)
  rw [isGeneralBESolution_iff_isSaddlePointSolution hM hL Kn hdt] at hsol
  simpa only [hMeff_inv] using hsol.constraintForce_eq (posDef_effectiveBEMobility hM hL hdt)

/-- **Canonical minimum-norm solution to `IsImplicitBESolution`.**
When `Mfor.PosDef`, `Lmat.PosSemidef`, and `0 ≤ dt`, the linearized backward Euler saddle-point
system admits a canonical solution `(Λ₀, α₀)` with `α₀` orthogonal to `ker Kn`. -/
theorem isImplicitBESolution_canonical [Fintype k] [DecidableEq m] {Mfor Lmat : Matrix m m ℝ}
    (hM : Mfor.PosDef) (hL : Lmat.PosSemidef) (Kn : Matrix m k ℝ) {dt : ℝ} (hdt : 0 ≤ dt)
    (Xn Fext : m → ℝ) :
    let F := -(Lmat *ᵥ Xn) + Fext
    let α₀ := (Knᵀ * (Mfor⁻¹ + dt • Lmat) * Kn).pinv *ᵥ (Knᵀ *ᵥ F)
    let Λ₀ := (Mfor⁻¹ + dt • Lmat) *ᵥ
        (projectedMobility (Mfor⁻¹ + dt • Lmat)⁻¹ Kn *ᵥ F) - F
    IsImplicitBESolution Mfor Lmat Kn dt Xn Fext Λ₀ α₀ ∧
      ∀ β : k → ℝ, Kn *ᵥ β = 0 → α₀ ⬝ᵥ β = 0 := by
  intro F α₀ Λ₀
  have hdetM : IsUnit Mfor.det := (isUnit_iff_isUnit_det Mfor).mp hM.isUnit
  obtain ⟨hsol, horth⟩ := isGeneralBESolution_canonical hM hL Kn hdt (Mfor *ᵥ F)
  have hMinv : Mfor⁻¹ *ᵥ (Mfor *ᵥ F) = F := inv_mulVec_mulVec_unit hdetM F
  rw [hMinv] at hsol horth
  exact ⟨hsol, horth⟩

/-- **Unique velocity for `IsImplicitBESolution`.** -/
theorem IsImplicitBESolution.velocity_eq [Fintype k] [DecidableEq m] {Mfor Lmat : Matrix m m ℝ}
    (hM : Mfor.PosDef) (hL : Lmat.PosSemidef) {Kn : Matrix m k ℝ} {dt : ℝ} (hdt : 0 ≤ dt)
    {Xn Fext Λn : m → ℝ} {αn : k → ℝ} (hsol : IsImplicitBESolution Mfor Lmat Kn dt Xn Fext Λn αn) :
    Kn *ᵥ αn = projectedMobility (Mfor⁻¹ + dt • Lmat)⁻¹ Kn *ᵥ (-(Lmat *ᵥ Xn) + Fext) := by
  have hdetM : IsUnit Mfor.det := (isUnit_iff_isUnit_det Mfor).mp hM.isUnit
  have hv :=
    (isImplicitBESolution_iff_isGeneralBESolution Mfor Lmat Kn dt Xn Fext Λn αn |>.mp
      hsol).velocity_eq hM hL hdt
  rw [inv_mulVec_mulVec_unit hdetM, effectiveBEMobility_def] at hv
  exact hv

/-- **Unique constraint force for `IsImplicitBESolution`.** -/
theorem IsImplicitBESolution.constraintForce_eq [Fintype k] [DecidableEq m]
    {Mfor Lmat : Matrix m m ℝ} (hM : Mfor.PosDef) (hL : Lmat.PosSemidef) {Kn : Matrix m k ℝ}
    {dt : ℝ} (hdt : 0 ≤ dt) {Xn Fext Λn : m → ℝ} {αn : k → ℝ}
    (hsol : IsImplicitBESolution Mfor Lmat Kn dt Xn Fext Λn αn) :
    Λn = (Mfor⁻¹ + dt • Lmat) *ᵥ
        (projectedMobility (Mfor⁻¹ + dt • Lmat)⁻¹ Kn *ᵥ (-(Lmat *ᵥ Xn) + Fext)) -
      (-(Lmat *ᵥ Xn) + Fext) := by
  have hdetM : IsUnit Mfor.det := (isUnit_iff_isUnit_det Mfor).mp hM.isUnit
  have hlam :=
    (isImplicitBESolution_iff_isGeneralBESolution Mfor Lmat Kn dt Xn Fext Λn αn |>.mp
      hsol).constraintForce_eq hM hL hdt
  rw [inv_mulVec_mulVec_unit hdetM, effectiveBEMobility_def] at hlam
  exact hlam

/-- **Exact bending-energy dissipation identity for backward Euler.**
When `Fext = 0`, `Mfor.PosDef`, `Lmat.PosSemidef`, and `0 ≤ dt`, any solution `(Λn, αn)` of
`IsImplicitBESolution` satisfies the exact discrete energy dissipation identity. -/
theorem discreteBendingEnergy_linearizedPositionUpdate_sub [Fintype k] [DecidableEq m]
    {Mfor Lmat : Matrix m m ℝ} (hM : Mfor.PosDef) (hL : Lmat.PosSemidef) {Kn : Matrix m k ℝ}
    {dt : ℝ} {Xn Λn : m → ℝ} {αn : k → ℝ}
    (hsol : IsImplicitBESolution Mfor Lmat Kn dt Xn 0 Λn αn) :
    discreteBendingEnergy Lmat (linearizedPositionUpdate Xn dt Kn αn) -
        discreteBendingEnergy Lmat Xn =
      -dt * ((Kn *ᵥ αn) ⬝ᵥ (Mfor⁻¹ *ᵥ (Kn *ᵥ αn))) -
        (dt ^ 2 / 2) * ((Kn *ᵥ αn) ⬝ᵥ (Lmat *ᵥ (Kn *ᵥ αn))) := by
  have hL_symm : Lmatᵀ = Lmat := by
    rw [← conjTranspose_eq_transpose_of_trivial, hL.isHermitian.eq]
  have hdetM : IsUnit Mfor.det := (isUnit_iff_isUnit_det Mfor).mp hM.isUnit
  let v := Kn *ᵥ αn
  have hBE := (isImplicitBESolution_iff (Mfor := Mfor) (Lmat := Lmat) (Kn := Kn)
    (dt := dt) (Xn := Xn) (Fext := 0) (Λn := Λn) (αn := αn)).mp hsol
  have h1 : -Λn + (Mfor⁻¹ + dt • Lmat) *ᵥ v = -(Lmat *ᵥ Xn) := by
    have hMRK : Kn + dt • (Mfor * Lmat * Kn) = Mfor * ((Mfor⁻¹ + dt • Lmat) * Kn) := by
      rw [← Matrix.mul_assoc, Matrix.mul_add, Mfor.mul_nonsing_inv hdetM, Matrix.mul_smul,
        Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    have hmul := congrArg (fun u ↦ Mfor⁻¹ *ᵥ u) hBE.1
    rw [mulVec_add, mulVec_neg, hMRK, add_zero, ← mulVec_mulVec αn Mfor ((Mfor⁻¹ + dt • Lmat) * Kn),
      ← mulVec_mulVec αn (Mfor⁻¹ + dt • Lmat) Kn] at hmul
    simp only [inv_mulVec_mulVec_unit hdetM] at hmul
    exact hmul
  have hv_lam : v ⬝ᵥ Λn = 0 := by
    change (Kn *ᵥ αn) ⬝ᵥ Λn = 0
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hBE.2, zero_dotProduct]
  have hv_eq : v ⬝ᵥ (Lmat *ᵥ Xn) =
      -(v ⬝ᵥ (Mfor⁻¹ *ᵥ v)) - dt * (v ⬝ᵥ (Lmat *ᵥ v)) := by
    have hd := congrArg (fun u ↦ v ⬝ᵥ u) h1
    rw [dotProduct_add, dotProduct_neg, hv_lam, neg_zero, zero_add, add_mulVec, dotProduct_add,
      smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_neg] at hd
    linarith
  have hcross : Xn ⬝ᵥ (Lmat *ᵥ v) = v ⬝ᵥ (Lmat *ᵥ Xn) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hL_symm, dotProduct_comm]
  have hdot : (Xn + dt • v) ⬝ᵥ (Lmat *ᵥ (Xn + dt • v)) =
      Xn ⬝ᵥ (Lmat *ᵥ Xn) + 2 * dt * (v ⬝ᵥ (Lmat *ᵥ Xn)) + dt ^ 2 * (v ⬝ᵥ (Lmat *ᵥ v)) := by
    rw [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hcross]
    ring
  rw [discreteBendingEnergy_def, discreteBendingEnergy_def, linearizedPositionUpdate_def]
  change (1 / 2 : ℝ) * ((Xn + dt • v) ⬝ᵥ (Lmat *ᵥ (Xn + dt • v))) -
      (1 / 2 : ℝ) * (Xn ⬝ᵥ (Lmat *ᵥ Xn)) =
    -dt * (v ⬝ᵥ (Mfor⁻¹ *ᵥ v)) - (dt ^ 2 / 2) * (v ⬝ᵥ (Lmat *ᵥ v))
  rw [hdot, hv_eq]
  ring

/-- **Unconditional bending-energy stability of linearized backward Euler.**
For `Fext = 0`, `Mfor.PosDef`, `Lmat.PosSemidef`, and **all** `dt ≥ 0`, every backward Euler
solution satisfies `discreteBendingEnergy Lmat (linearizedPositionUpdate Xn dt Kn αn) ≤
discreteBendingEnergy Lmat Xn`. -/
theorem discreteBendingEnergy_linearizedPositionUpdate_le [Fintype k]
    {Mfor Lmat : Matrix m m ℝ} (hM : Mfor.PosDef) (hL : Lmat.PosSemidef) {Kn : Matrix m k ℝ}
    {dt : ℝ} (hdt : 0 ≤ dt) {Xn Λn : m → ℝ} {αn : k → ℝ}
    (hsol : IsImplicitBESolution Mfor Lmat Kn dt Xn 0 Λn αn) :
    discreteBendingEnergy Lmat (linearizedPositionUpdate Xn dt Kn αn) ≤
      discreteBendingEnergy Lmat Xn := by
  classical
  have hdiff := discreteBendingEnergy_linearizedPositionUpdate_sub hM hL hsol
  have h1 : 0 ≤ (Kn *ᵥ αn) ⬝ᵥ (Mfor⁻¹ *ᵥ (Kn *ᵥ αn)) := by
    simpa only [star_trivial] using hM.inv.posSemidef.dotProduct_mulVec_nonneg (Kn *ᵥ αn)
  have h2 : 0 ≤ (Kn *ᵥ αn) ⬝ᵥ (Lmat *ᵥ (Kn *ᵥ αn)) := by
    simpa only [star_trivial] using hL.dotProduct_mulVec_nonneg (Kn *ᵥ αn)
  have h3 : 0 ≤ dt * ((Kn *ᵥ αn) ⬝ᵥ (Mfor⁻¹ *ᵥ (Kn *ᵥ αn))) := mul_nonneg hdt h1
  have h4 : 0 ≤ (dt ^ 2 / 2) * ((Kn *ᵥ αn) ⬝ᵥ (Lmat *ᵥ (Kn *ᵥ αn))) :=
    mul_nonneg (by positivity) h2
  linarith

/-- Strict bending-energy decrease whenever `0 < dt` and the velocity `Kn *ᵥ αn` is nonzero. -/
theorem discreteBendingEnergy_linearizedPositionUpdate_lt [Fintype k]
    {Mfor Lmat : Matrix m m ℝ} (hM : Mfor.PosDef) (hL : Lmat.PosSemidef) {Kn : Matrix m k ℝ}
    {dt : ℝ} (hdt : 0 < dt) {Xn Λn : m → ℝ} {αn : k → ℝ}
    (hsol : IsImplicitBESolution Mfor Lmat Kn dt Xn 0 Λn αn) (hv : Kn *ᵥ αn ≠ 0) :
    discreteBendingEnergy Lmat (linearizedPositionUpdate Xn dt Kn αn) <
      discreteBendingEnergy Lmat Xn := by
  classical
  have hdiff := discreteBendingEnergy_linearizedPositionUpdate_sub hM hL hsol
  have h1 : 0 < (Kn *ᵥ αn) ⬝ᵥ (Mfor⁻¹ *ᵥ (Kn *ᵥ αn)) := by
    simpa only [star_trivial] using hM.inv.dotProduct_mulVec_pos hv
  have h2 : 0 ≤ (Kn *ᵥ αn) ⬝ᵥ (Lmat *ᵥ (Kn *ᵥ αn)) := by
    simpa only [star_trivial] using hL.dotProduct_mulVec_nonneg (Kn *ᵥ αn)
  have h3 : 0 < dt * ((Kn *ᵥ αn) ⬝ᵥ (Mfor⁻¹ *ᵥ (Kn *ᵥ αn))) := mul_pos hdt h1
  have h4 : 0 ≤ (dt ^ 2 / 2) * ((Kn *ᵥ αn) ⬝ᵥ (Lmat *ᵥ (Kn *ᵥ αn))) :=
    mul_nonneg (by positivity) h2
  linarith

/-- Existence of a solution `(Λn, αn)` to the general backward Euler saddle-point system for
every right-hand side `rhs` when `Mfor.PosDef`, `Lmat.PosSemidef`, and `0 ≤ dt`. -/
theorem exists_isGeneralBESolution [Fintype k] {Mfor Lmat : Matrix m m ℝ} (hM : Mfor.PosDef)
    (hL : Lmat.PosSemidef) (Kn : Matrix m k ℝ) {dt : ℝ} (hdt : 0 ≤ dt) (rhs : m → ℝ) :
    ∃ Λn αn, IsGeneralBESolution Mfor Lmat Kn dt rhs Λn αn := by
  classical exact ⟨_, _, (isGeneralBESolution_canonical hM hL Kn hdt rhs).1⟩

/-- Unconditional existence of a solution `(Λn, αn)` to `IsImplicitBESolution` for all `0 ≤ dt`,
`Mfor.PosDef`, and `Lmat.PosSemidef`. -/
theorem exists_isImplicitBESolution [Fintype k] {Mfor Lmat : Matrix m m ℝ} (hM : Mfor.PosDef)
    (hL : Lmat.PosSemidef) (Kn : Matrix m k ℝ) {dt : ℝ} (hdt : 0 ≤ dt) (Xn Fext : m → ℝ) :
    ∃ Λn αn, IsImplicitBESolution Mfor Lmat Kn dt Xn Fext Λn αn := by
  classical exact ⟨_, _, (isImplicitBESolution_canonical hM hL Kn hdt Xn Fext).1⟩

end PosDefBE

end DeterministicBE

/-! ### 2. Preconditioner, Time-Lagged Nonlocal System, and Residual GMRES System -/

section PreconditionerAndTimeLagging

/-- Mobility splitting predicate $\widetilde{\mathbf{M}} = \widetilde{\mathbf{M}}^L +
\widetilde{\mathbf{M}}^{NL}$ separating local and nonlocal hydrodynamic interactions. -/
def IsMobilitySplitting {m : Type*} (Mfor ML MNL : Matrix m m ℝ) : Prop :=
  Mfor = ML + MNL

/-- Definitional unfolding of `IsMobilitySplitting`. -/
theorem isMobilitySplitting_def {m : Type*} (Mfor ML MNL : Matrix m m ℝ) :
    IsMobilitySplitting Mfor ML MNL ↔ Mfor = ML + MNL := Iff.rfl

/-- Characterization of `IsMobilitySplitting`. -/
@[simp] theorem isMobilitySplitting_iff {m : Type*} {Mfor ML MNL : Matrix m m ℝ} :
    IsMobilitySplitting Mfor ML MNL ↔ Mfor = ML + MNL := Iff.rfl

/-- Fiberwise block-diagonal local mobility matrix extracting each fiber's self-mobility block on
`Fin F × m`. -/
def fiberBlockDiagMobility {F : ℕ} {m : Type*} (Mfor : Matrix (Fin F × m) (Fin F × m) ℝ) :
    Matrix (Fin F × m) (Fin F × m) ℝ :=
  Matrix.of fun (i, p) (j, q) ↦ if i = j then Mfor (i, p) (j, q) else 0

/-- Definitional unfolding of `fiberBlockDiagMobility`. -/
theorem fiberBlockDiagMobility_def {F : ℕ} {m : Type*}
    (Mfor : Matrix (Fin F × m) (Fin F × m) ℝ) :
    fiberBlockDiagMobility Mfor =
      Matrix.of fun (i, p) (j, q) ↦ if i = j then Mfor (i, p) (j, q) else 0 := by rfl

/-- Nonlocal off-block mobility matrix `Mfor - fiberBlockDiagMobility Mfor`. -/
def fiberNonlocalMobility {F : ℕ} {m : Type*} (Mfor : Matrix (Fin F × m) (Fin F × m) ℝ) :
    Matrix (Fin F × m) (Fin F × m) ℝ :=
  Mfor - fiberBlockDiagMobility Mfor

/-- Definitional unfolding of `fiberNonlocalMobility`. -/
theorem fiberNonlocalMobility_def {F : ℕ} {m : Type*}
    (Mfor : Matrix (Fin F × m) (Fin F × m) ℝ) :
    fiberNonlocalMobility Mfor = Mfor - fiberBlockDiagMobility Mfor := by rfl

/-- The fiberwise block-diagonal/nonlocal decomposition satisfies `IsMobilitySplitting`. -/
theorem isMobilitySplitting_fiberBlockDiag {F : ℕ} {m : Type*}
    (Mfor : Matrix (Fin F × m) (Fin F × m) ℝ) :
    IsMobilitySplitting Mfor (fiberBlockDiagMobility Mfor) (fiberNonlocalMobility Mfor) := by
  rw [isMobilitySplitting_iff, fiberNonlocalMobility_def, add_sub_cancel]

/-- Extracting the diagonal fiber blocks preserves symmetric positive-definiteness. -/
theorem posDef_fiberBlockDiagMobility {F : ℕ} {m : Type*} [Finite m]
    {Mfor : Matrix (Fin F × m) (Fin F × m) ℝ} (hM : Mfor.PosDef) :
    (fiberBlockDiagMobility Mfor).PosDef := by
  classical
  have : Fintype m := Fintype.ofFinite m
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [isHermitian_iff_isSymm, Matrix.IsSymm]
    ext ⟨i, p⟩ ⟨j, q⟩
    simp only [transpose_apply, fiberBlockDiagMobility_def, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      have hsym : Mforᵀ = Mfor := by
        rw [← conjTranspose_eq_transpose_of_trivial, hM.isHermitian.eq]
      have hMpq : Mfor (i, q) (i, p) = Mfor (i, p) (i, q) := by
        simpa using congrFun (congrFun hsym (i, p)) (i, q)
      simp [hMpq]
    · simp [hij, Ne.symm hij]
  · let blk (i : Fin F) : Fin F × m → ℝ := fun (j, q) ↦ if j = i then v (j, q) else 0
    have hdot_eq : v ⬝ᵥ (fiberBlockDiagMobility Mfor *ᵥ v) =
        ∑ i : Fin F, blk i ⬝ᵥ (Mfor *ᵥ blk i) := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, fiberBlockDiagMobility_def,
        Matrix.of_apply, blk]
      have hinner : ∀ i : Fin F,
          (∑ p : m, v (i, p) * ∑ j : Fin F, ∑ q : m,
            (if i = j then Mfor (i, p) (j, q) else 0) * v (j, q)) =
          ∑ x : Fin F, ∑ p : m, (if x = i then v (x, p) else 0) *
            ∑ j : Fin F, ∑ q : m, Mfor (x, p) (j, q) * (if j = i then v (j, q) else 0) := by
        intro i
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp_rw [eq_comm (a := i)]
          simp only [↓reduceIte, mul_ite, mul_zero, ite_mul, zero_mul]
        · intro x _ hxi
          simp [hxi]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      simp_rw [← hinner]
    have hnonneg : ∀ i : Fin F, 0 ≤ blk i ⬝ᵥ (Mfor *ᵥ blk i) := fun i ↦ by
      simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg (blk i)
    obtain ⟨⟨i₀, p₀⟩, hp₀⟩ := Function.ne_iff.mp hv
    have hblk0 : blk i₀ ≠ 0 := fun h0 ↦ hp₀ <| by
      simpa [blk] using congrFun h0 (i₀, p₀)
    have hpos0 : 0 < blk i₀ ⬝ᵥ (Mfor *ᵥ blk i₀) := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_pos hblk0
    have hsum_pos : 0 < ∑ i : Fin F, blk i ⬝ᵥ (Mfor *ᵥ blk i) :=
      Finset.sum_pos' (fun i _ ↦ hnonneg i) ⟨i₀, Finset.mem_univ i₀, hpos0⟩
    simpa only [star_trivial, hdot_eq] using hsum_pos

/-- Block-diagonal backward Euler saddle-point preconditioner matrix
$\mathbf{P} = \begin{pmatrix} -\widetilde{\mathbf{M}}^L & \mathbf{K} + \Delta t
\widetilde{\mathbf{M}}^L\mathbf{L}\mathbf{K} \\ \mathbf{K}^T & \mathbf{0} \end{pmatrix}$. -/
def preconditionerBEMatrix {m k : Type*} [Fintype m] (ML Lmat : Matrix m m ℝ)
    (Kn : Matrix m k ℝ) (dt : ℝ) : Matrix (m ⊕ k) (m ⊕ k) ℝ :=
  implicitBEMatrix ML Lmat Kn dt

/-- Definitional unfolding of `preconditionerBEMatrix`. -/
theorem preconditionerBEMatrix_def {m k : Type*} [Fintype m] (ML Lmat : Matrix m m ℝ)
    (Kn : Matrix m k ℝ) (dt : ℝ) :
    preconditionerBEMatrix ML Lmat Kn dt =
      Matrix.fromBlocks (-ML) (Kn + dt • (ML * Lmat * Kn)) Knᵀ (0 : Matrix k k ℝ) := by rfl

/-- Solution predicate for the preconditioned linear system `preconditionerBEMatrix ML Lmat Kn dt
*ᵥ Sum.elim Λ α = Sum.elim rhs 0`. -/
def IsPreconditionerBESolution {m k : Type*} [Fintype m] [Fintype k]
    (ML Lmat : Matrix m m ℝ) (Kn : Matrix m k ℝ) (dt : ℝ)
    (rhs Λ : m → ℝ) (α : k → ℝ) : Prop :=
  IsGeneralBESolution ML Lmat Kn dt rhs Λ α

/-- Definitional unfolding of `IsPreconditionerBESolution`. -/
theorem isPreconditionerBESolution_def {m k : Type*} [Fintype m] [Fintype k]
    (ML Lmat : Matrix m m ℝ) (Kn : Matrix m k ℝ) (dt : ℝ)
    (rhs Λ : m → ℝ) (α : k → ℝ) :
    IsPreconditionerBESolution ML Lmat Kn dt rhs Λ α ↔
      -(ML *ᵥ Λ) + (Kn + dt • (ML * Lmat * Kn)) *ᵥ α = rhs ∧ Knᵀ *ᵥ Λ = 0 := by rfl

/-- Unconditional solvability of the block-diagonal preconditioner system whenever `ML.PosDef`,
`Lmat.PosSemidef`, and `0 ≤ dt`. -/
theorem exists_isPreconditionerBESolution {m k : Type*} [Fintype m] [Fintype k]
    {ML Lmat : Matrix m m ℝ} (hML : ML.PosDef) (hL : Lmat.PosSemidef) (Kn : Matrix m k ℝ)
    {dt : ℝ} (hdt : 0 ≤ dt) (rhs : m → ℝ) :
    ∃ Λ α, IsPreconditionerBESolution ML Lmat Kn dt rhs Λ α :=
  exists_isGeneralBESolution hML hL Kn hdt rhs

/-- Solution predicate for the time-lagged nonlocal backward Euler system treating only the local
mobility `ML` implicitly and lagging the nonlocal constraint force `Λprev`. -/
def IsTimeLaggedBESolution {m k : Type*} [Fintype m] [Fintype k]
    (ML MNL Lmat : Matrix m m ℝ) (Kn : Matrix m k ℝ) (dt : ℝ)
    (Xn Fext Λprev Λtilde : m → ℝ) (αtilde : k → ℝ) : Prop :=
  -(ML *ᵥ Λtilde) + (Kn + dt • (ML * Lmat * Kn)) *ᵥ αtilde =
      (ML + MNL) *ᵥ (-(Lmat *ᵥ Xn) + Fext) + MNL *ᵥ Λprev ∧
    Knᵀ *ᵥ Λtilde = 0

/-- Definitional unfolding of `IsTimeLaggedBESolution`. -/
theorem isTimeLaggedBESolution_def {m k : Type*} [Fintype m] [Fintype k]
    (ML MNL Lmat : Matrix m m ℝ) (Kn : Matrix m k ℝ) (dt : ℝ)
    (Xn Fext Λprev Λtilde : m → ℝ) (αtilde : k → ℝ) :
    IsTimeLaggedBESolution ML MNL Lmat Kn dt Xn Fext Λprev Λtilde αtilde ↔
      -(ML *ᵥ Λtilde) + (Kn + dt • (ML * Lmat * Kn)) *ᵥ αtilde =
          (ML + MNL) *ᵥ (-(Lmat *ᵥ Xn) + Fext) + MNL *ᵥ Λprev ∧
        Knᵀ *ᵥ Λtilde = 0 := by rfl

/-- Characterization of `IsTimeLaggedBESolution`. -/
@[simp, grind =] theorem isTimeLaggedBESolution_iff {m k : Type*} [Fintype m] [Fintype k]
    {ML MNL Lmat : Matrix m m ℝ} {Kn : Matrix m k ℝ} {dt : ℝ}
    {Xn Fext Λprev Λtilde : m → ℝ} {αtilde : k → ℝ} :
    IsTimeLaggedBESolution ML MNL Lmat Kn dt Xn Fext Λprev Λtilde αtilde ↔
      -(ML *ᵥ Λtilde) + (Kn + dt • (ML * Lmat * Kn)) *ᵥ αtilde =
          (ML + MNL) *ᵥ (-(Lmat *ᵥ Xn) + Fext) + MNL *ᵥ Λprev ∧
        Knᵀ *ᵥ Λtilde = 0 := by rfl

/-- Unconditional solvability of the time-lagged nonlocal backward Euler system when `ML.PosDef`,
`Lmat.PosSemidef`, and `0 ≤ dt`. -/
theorem exists_isTimeLaggedBESolution {m k : Type*} [Fintype m] [Fintype k]
    {ML Lmat : Matrix m m ℝ} (hML : ML.PosDef) (hL : Lmat.PosSemidef) (MNL : Matrix m m ℝ)
    (Kn : Matrix m k ℝ) {dt : ℝ} (hdt : 0 ≤ dt) (Xn Fext Λprev : m → ℝ) :
    ∃ Λtilde αtilde, IsTimeLaggedBESolution ML MNL Lmat Kn dt Xn Fext Λprev Λtilde αtilde :=
  exists_isGeneralBESolution hML hL Kn hdt _

/-- **Intermediate rearrangement identity for the time-lagged velocity.**
Any solution `(Λtilde, αtilde)` of `IsTimeLaggedBESolution` satisfies the exact rearranged
velocity decomposition
`Kn *ᵥ αtilde = (ML + MNL) *ᵥ (-(Lmat *ᵥ Xn) - dt • (Lmat *ᵥ (Kn *ᵥ αtilde)) + Fext + Λtilde) +
MNL *ᵥ (dt • (Lmat *ᵥ (Kn *ᵥ αtilde)) - Λtilde + Λprev)`. -/
theorem IsTimeLaggedBESolution.velocity_rearrangement {m k : Type*} [Fintype m] [Fintype k]
    {ML MNL Lmat : Matrix m m ℝ} {Kn : Matrix m k ℝ} {dt : ℝ}
    {Xn Fext Λprev Λtilde : m → ℝ} {αtilde : k → ℝ}
    (htil : IsTimeLaggedBESolution ML MNL Lmat Kn dt Xn Fext Λprev Λtilde αtilde) :
    Kn *ᵥ αtilde =
      (ML + MNL) *ᵥ (-(Lmat *ᵥ Xn) - dt • (Lmat *ᵥ (Kn *ᵥ αtilde)) + Fext + Λtilde) +
        MNL *ᵥ (dt • (Lmat *ᵥ (Kn *ᵥ αtilde)) - Λtilde + Λprev) := by
  have h1 := htil.1
  have hL_part : (Kn + dt • (ML * Lmat * Kn)) *ᵥ αtilde =
      Kn *ᵥ αtilde + ML *ᵥ (dt • (Lmat *ᵥ (Kn *ᵥ αtilde))) := by
    rw [add_mulVec, smul_mulVec, mulVec_smul]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hL_part] at h1
  have hRHS : (ML + MNL) *ᵥ (-(Lmat *ᵥ Xn) - dt • (Lmat *ᵥ (Kn *ᵥ αtilde)) + Fext + Λtilde) +
      MNL *ᵥ (dt • (Lmat *ᵥ (Kn *ᵥ αtilde)) - Λtilde + Λprev) =
      (ML + MNL) *ᵥ (-(Lmat *ᵥ Xn) + Fext) + MNL *ᵥ Λprev + ML *ᵥ Λtilde -
        ML *ᵥ (dt • (Lmat *ᵥ (Kn *ᵥ αtilde))) := by
    simp only [sub_eq_add_neg, mulVec_add, mulVec_neg, add_mulVec]
    abel
  rw [hRHS]
  ext i
  have hi := congrFun h1 i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at hi ⊢
  linarith

/-- Solution predicate for the residual GMRES backward Euler saddle-point system for the
perturbation `(dΛ, dα)` around a time-lagged predictor `(Λtilde, αtilde)`. -/
def IsResidualBESolution {m k : Type*} [Fintype m] [Fintype k]
    (Mfor MNL Lmat : Matrix m m ℝ) (Kn : Matrix m k ℝ) (dt : ℝ)
    (Λprev Λtilde : m → ℝ) (αtilde : k → ℝ) (dΛ : m → ℝ) (dα : k → ℝ) : Prop :=
  -(Mfor *ᵥ dΛ) + (Kn + dt • (Mfor * Lmat * Kn)) *ᵥ dα =
      MNL *ᵥ (-(dt • (Lmat *ᵥ (Kn *ᵥ αtilde))) + Λtilde - Λprev) ∧
    Knᵀ *ᵥ dΛ = 0

/-- Definitional unfolding of `IsResidualBESolution`. -/
theorem isResidualBESolution_def {m k : Type*} [Fintype m] [Fintype k]
    (Mfor MNL Lmat : Matrix m m ℝ) (Kn : Matrix m k ℝ) (dt : ℝ)
    (Λprev Λtilde : m → ℝ) (αtilde : k → ℝ) (dΛ : m → ℝ) (dα : k → ℝ) :
    IsResidualBESolution Mfor MNL Lmat Kn dt Λprev Λtilde αtilde dΛ dα ↔
      -(Mfor *ᵥ dΛ) + (Kn + dt • (Mfor * Lmat * Kn)) *ᵥ dα =
          MNL *ᵥ (-(dt • (Lmat *ᵥ (Kn *ᵥ αtilde))) + Λtilde - Λprev) ∧
        Knᵀ *ᵥ dΛ = 0 := by rfl

/-- Characterization of `IsResidualBESolution`. -/
@[simp, grind =] theorem isResidualBESolution_iff {m k : Type*} [Fintype m] [Fintype k]
    {Mfor MNL Lmat : Matrix m m ℝ} {Kn : Matrix m k ℝ} {dt : ℝ}
    {Λprev Λtilde : m → ℝ} {αtilde : k → ℝ} {dΛ : m → ℝ} {dα : k → ℝ} :
    IsResidualBESolution Mfor MNL Lmat Kn dt Λprev Λtilde αtilde dΛ dα ↔
      -(Mfor *ᵥ dΛ) + (Kn + dt • (Mfor * Lmat * Kn)) *ᵥ dα =
          MNL *ᵥ (-(dt • (Lmat *ᵥ (Kn *ᵥ αtilde))) + Λtilde - Λprev) ∧
        Knᵀ *ᵥ dΛ = 0 := by rfl

/-- **Residual perturbation equivalence theorem.**
Given any mobility splitting `Mfor = ML + MNL` and any time-lagged predictor solution
`IsTimeLaggedBESolution ML MNL Lmat Kn dt Xn Fext Λprev Λtilde αtilde`, a pair `(Λn, αn)` solves
the fully implicit backward Euler system `IsImplicitBESolution` if and only if the perturbation
`(Λn - Λtilde, αn - αtilde)` solves the residual GMRES system `IsResidualBESolution`. -/
theorem isImplicitBESolution_iff_isResidualBESolution {m k : Type*} [Fintype m] [Fintype k]
    {Mfor ML MNL Lmat : Matrix m m ℝ} (hsplit : IsMobilitySplitting Mfor ML MNL)
    {Kn : Matrix m k ℝ} {dt : ℝ} {Xn Fext Λprev Λtilde : m → ℝ} {αtilde : k → ℝ}
    (htil : IsTimeLaggedBESolution ML MNL Lmat Kn dt Xn Fext Λprev Λtilde αtilde)
    (Λn : m → ℝ) (αn : k → ℝ) :
    IsImplicitBESolution Mfor Lmat Kn dt Xn Fext Λn αn ↔
      IsResidualBESolution Mfor MNL Lmat Kn dt Λprev Λtilde αtilde
        (Λn - Λtilde) (αn - αtilde) := by
  have hrearr := htil.velocity_rearrangement
  rw [← hsplit] at hrearr
  have htilde_eq : -(Mfor *ᵥ Λtilde) + (Kn + dt • (Mfor * Lmat * Kn)) *ᵥ αtilde =
      Mfor *ᵥ (-(Lmat *ᵥ Xn) + Fext) -
        MNL *ᵥ (-(dt • (Lmat *ᵥ (Kn *ᵥ αtilde))) + Λtilde - Λprev) := by
    have hM_part : (Kn + dt • (Mfor * Lmat * Kn)) *ᵥ αtilde =
        Kn *ᵥ αtilde + Mfor *ᵥ (dt • (Lmat *ᵥ (Kn *ᵥ αtilde))) := by
      rw [add_mulVec, smul_mulVec, mulVec_smul]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hM_part]
    conv_lhs =>
      arg 2; arg 1
      rw [hrearr]
    have hneg : -(dt • (Lmat *ᵥ (Kn *ᵥ αtilde))) + Λtilde - Λprev =
        -(dt • (Lmat *ᵥ (Kn *ᵥ αtilde)) - Λtilde + Λprev) := by abel
    rw [hneg, mulVec_neg, sub_neg_eq_add]
    simp only [sub_eq_add_neg, mulVec_add, mulVec_neg]
    abel
  have hdiff : -(Mfor *ᵥ (Λn - Λtilde)) + (Kn + dt • (Mfor * Lmat * Kn)) *ᵥ (αn - αtilde) =
      (-(Mfor *ᵥ Λn) + (Kn + dt • (Mfor * Lmat * Kn)) *ᵥ αn) -
        (-(Mfor *ᵥ Λtilde) + (Kn + dt • (Mfor * Lmat * Kn)) *ᵥ αtilde) := by
    rw [mulVec_sub, mulVec_sub]; abel
  have hKdiff : Knᵀ *ᵥ (Λn - Λtilde) = Knᵀ *ᵥ Λn := by
    rw [mulVec_sub, htil.2, sub_zero]
  rw [isImplicitBESolution_iff, isResidualBESolution_iff, hKdiff, hdiff, htilde_eq]
  refine and_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ Iff.rfl
  · rw [h]; abel
  · ext i; have hi := congrFun h i
    simp only [Pi.sub_apply] at hi ⊢; linarith

/-- When the nonlocal mobility `MNL` vanishes (`Mfor = ML`), the time-lagged solution
`(Λtilde, αtilde)` already solves the full implicit backward Euler system, and any residual
perturbation `(dΛ, dα)` has `dΛ = 0` and `Kn *ᵥ dα = 0`. -/
theorem isImplicitBESolution_of_nonlocal_zero {m k : Type*} [Fintype m] [Fintype k]
    {Mfor ML Lmat : Matrix m m ℝ} (hsplit : IsMobilitySplitting Mfor ML 0)
    {Kn : Matrix m k ℝ} {dt : ℝ} {Xn Fext Λprev Λtilde : m → ℝ} {αtilde : k → ℝ}
    (htil : IsTimeLaggedBESolution ML 0 Lmat Kn dt Xn Fext Λprev Λtilde αtilde) :
    IsImplicitBESolution Mfor Lmat Kn dt Xn Fext Λtilde αtilde := by
  rw [isImplicitBESolution_iff_isResidualBESolution hsplit htil, isResidualBESolution_iff,
    zero_mulVec, sub_self, mulVec_zero, sub_self, mulVec_zero]
  exact ⟨by simp, mulVec_zero _⟩

/-- When `MNL = 0` and `Mfor.PosDef`, `Lmat.PosSemidef`, `0 ≤ dt`, every solution `(dΛ, dα)` of
`IsResidualBESolution` satisfies `dΛ = 0` and `Kn *ᵥ dα = 0`. -/
theorem IsResidualBESolution.eq_zero_of_nonlocal_zero {m k : Type*} [Fintype m] [Fintype k]
    {Mfor Lmat : Matrix m m ℝ} (hM : Mfor.PosDef) (hL : Lmat.PosSemidef) {Kn : Matrix m k ℝ}
    {dt : ℝ} (hdt : 0 ≤ dt) {Λprev Λtilde : m → ℝ} {αtilde : k → ℝ}
    {dΛ : m → ℝ} {dα : k → ℝ}
    (hres : IsResidualBESolution Mfor 0 Lmat Kn dt Λprev Λtilde αtilde dΛ dα) :
    dΛ = 0 ∧ Kn *ᵥ dα = 0 := by
  classical
  have hgen : IsGeneralBESolution Mfor Lmat Kn dt 0 dΛ dα := by
    simpa [IsGeneralBESolution, IsResidualBESolution] using hres
  exact ⟨by simpa using hgen.constraintForce_eq hM hL hdt,
    by simpa using hgen.velocity_eq hM hL hdt⟩

end PreconditionerAndTimeLagging

end Papers.arxiv_2408_15913
