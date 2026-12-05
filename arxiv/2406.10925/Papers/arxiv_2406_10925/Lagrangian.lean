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

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2406_10925.Defs
public import Papers.arxiv_2406_10925.EvolutionDefs
public import Papers.arxiv_2406_10925.Examples
public import Papers.arxiv_2406_10925.StandardForm
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Lagrangian Construction from Non-Canonical Symplectic Structures (Section 5)

Formalization of Section 5 (`main.tex` lines 518–549) of Chung-Ru Lee, *Determination of the
Hamiltonian from the Equations of Motion with Illustration from Examples* (`arXiv:2406.10925v1`)
under standard Lean axioms:

- **Semi-canonical symplectic form and potential 1-form**: `semiCanonicalOmega`,
  `semiCanonicalSymplecticForm`, `semiCanonicalTheta`, and `extDeriv_semiCanonicalTheta` ($d\theta
  = \omega$).
- **Symplectic-to-Lagrangian correspondence**: `lagrangianFromSymplectic` ($L = \theta(\mathbf{X}_H)
  - H$), `semiCanonicalTheta_hamiltonianVec` (with repaired $1/2$
  factor), `surgeryLagrangian`, and `lagrangianFromSymplectic_semiCanonical`.
- **Euler–Lagrange equations and Hamilton's principle**: `hasFDerivAt_surgeryLagrangian_vel`,
  `hasFDerivAt_surgeryLagrangian_pos`, `surgeryLagrangian_eulerLagrange_iff`, and
  `surgeryLagrangian_isActionStationary_iff` via
  `TauCeti.isActionStationary_iff_eulerLagrange`.
- **Gauge freedom and dual Bateman–Bender Lagrangians**: `lagrangianFromSymplectic_add_extDeriv`,
  `eulerLagrange_add_totalDeriv_iff`, `dualBenderLagrangian`, `dualBenderLagrangianGauge`, their
  derivation from `eq:lagrangian`, and equivalence with `eq:new`.

## Formalization Notes

- `main.tex` line 530 prints $\underline{\omega}^{-1} = \begin{pmatrix} 0 & S_1 \\ -S_1 &
  S_1 A_1 S_1 \end{pmatrix}$, whereas this matrix is $\underline{\omega}$ (`semiCanonicalOmega`),
  inverse to `semiCanonicalSkew` (`semiCanonicalOmega_ne_inv_witness`).
- `main.tex` line 535 omits the $\frac{1}{2}$ factor on $\mathbf{x}^t S_1 A_1 S_1 \dot{\mathbf{x}}$
  in $\theta(\mathbf{X}_H)$; without it, $\theta(\mathbf{X}_H) - H$ differs from
  `surgeryLagrangian` when $B_1 \neq 0$ (`theta_missing_half_mismatch`).
- `main.tex` line 537 prints $H = \frac{1}{2}(\dot{\mathbf{x}}^t S_1 \dot{\mathbf{x}} -
  \mathbf{x}^t S_2 \mathbf{x})$ with $S_2 = -S_1 B_2$, reversing the sign on $\mathbf{x}^t S_2
  \mathbf{x}$ (`quadraticHamiltonian_semiCanonicalSymm`, `semiCanonicalHamiltonian_sign_mismatch`).
- `main.tex` line 543 writes $-\frac{1}{2}\gamma(x\dot{y} + y\dot{x})$ instead of
  $-\frac{1}{2}\gamma(x\dot{y} - y\dot{x})$ (`dualBenderLagrangian`); with `+`, the $\gamma$ term
  is a total time derivative and drops out of the Euler–Lagrange equations
  (`dualBenderLagrangianPrinted_counterexample`).
-/

public section

namespace Papers.arxiv_2406_10925

open Matrix
open scoped Topology

/-! ### Semi-canonical symplectic matrix, symplectic form, and potential 1-form -/

/-- The semi-canonical symplectic matrix
$\underline{\omega} = \begin{pmatrix} 0 & S_1 \\ -S_1 & S_1 A_1 S_1 \end{pmatrix}$
(`main.tex` lines 530–533, inverse to `semiCanonicalSkew S₁ A₁`). -/
def semiCanonicalOmega {n : ℕ} (S₁ A₁ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  fromBlocks 0 S₁ (-S₁) (S₁ * A₁ * S₁)

theorem semiCanonicalOmega_def {n : ℕ} (S₁ A₁ : Matrix (Fin n) (Fin n) ℝ) :
    semiCanonicalOmega S₁ A₁ = fromBlocks 0 S₁ (-S₁) (S₁ * A₁ * S₁) := by rfl

@[simp] theorem block11_semiCanonicalOmega {n : ℕ} (S₁ A₁ : Matrix (Fin n) (Fin n) ℝ) :
    block11 (semiCanonicalOmega S₁ A₁) = 0 := by simp [semiCanonicalOmega_def]
@[simp] theorem block12_semiCanonicalOmega {n : ℕ} (S₁ A₁ : Matrix (Fin n) (Fin n) ℝ) :
    block12 (semiCanonicalOmega S₁ A₁) = S₁ := by simp [semiCanonicalOmega_def]
@[simp] theorem block21_semiCanonicalOmega {n : ℕ} (S₁ A₁ : Matrix (Fin n) (Fin n) ℝ) :
    block21 (semiCanonicalOmega S₁ A₁) = -S₁ := by simp [semiCanonicalOmega_def]
@[simp] theorem block22_semiCanonicalOmega {n : ℕ} (S₁ A₁ : Matrix (Fin n) (Fin n) ℝ) :
    block22 (semiCanonicalOmega S₁ A₁) = S₁ * A₁ * S₁ := by simp [semiCanonicalOmega_def]

/-- `semiCanonicalSkew S₁ A₁` is a left inverse to `semiCanonicalOmega S₁ A₁`. -/
theorem semiCanonicalSkew_mul_semiCanonicalOmega {n : ℕ} {S₁ A₁ : Matrix (Fin n) (Fin n) ℝ}
    (hUnit : IsUnit S₁) : semiCanonicalSkew S₁ A₁ * semiCanonicalOmega S₁ A₁ = 1 := by
  have hinv : S₁⁻¹ * S₁ = 1 := nonsing_inv_mul S₁ (isUnit_iff_isUnit_det S₁ |>.mp hUnit)
  rw [semiCanonicalSkew_def, semiCanonicalOmega_def, fromBlocks_multiply, ← fromBlocks_one]
  simp only [mul_zero, zero_mul, neg_mul, mul_neg, neg_neg, neg_zero, zero_add, add_zero]
  rw [← Matrix.mul_assoc S₁⁻¹ (S₁ * A₁) S₁, ← Matrix.mul_assoc S₁⁻¹ S₁ A₁, hinv, one_mul,
    add_neg_cancel]

/-- `semiCanonicalSkew S₁ A₁` is a right inverse to `semiCanonicalOmega S₁ A₁`. -/
theorem semiCanonicalOmega_mul_semiCanonicalSkew {n : ℕ} {S₁ A₁ : Matrix (Fin n) (Fin n) ℝ}
    (hUnit : IsUnit S₁) : semiCanonicalOmega S₁ A₁ * semiCanonicalSkew S₁ A₁ = 1 := by
  have hmul : S₁ * S₁⁻¹ = 1 := mul_nonsing_inv S₁ (isUnit_iff_isUnit_det S₁ |>.mp hUnit)
  rw [semiCanonicalOmega_def, semiCanonicalSkew_def, fromBlocks_multiply, ← fromBlocks_one]
  simp only [zero_mul, mul_zero, neg_mul, mul_neg, neg_neg, neg_zero, zero_add, add_zero]
  rw [Matrix.mul_assoc (S₁ * A₁) S₁ S₁⁻¹, hmul, mul_one, neg_add_cancel]

/-- `semiCanonicalOmega S₁ A₁` is alternating when `A₁` is alternating and `S₁` is symmetric. -/
theorem isAlternating_semiCanonicalOmega {n : ℕ} {S₁ A₁ : Matrix (Fin n) (Fin n) ℝ}
    (hA₁ : A₁.IsAlternating) (hS₁ : S₁.IsSymm) :
    (semiCanonicalOmega S₁ A₁).IsAlternating := by
  rw [Matrix.isAlternating_iff_transpose_eq_neg (fun x hx ↦ by linarith)]
  rw [semiCanonicalOmega_def, fromBlocks_transpose, fromBlocks_neg, transpose_zero, neg_zero,
    transpose_neg, hS₁.eq, Matrix.mul_assoc, transpose_mul, transpose_mul, hS₁.eq,
    hA₁.transpose_eq_neg, mul_neg, neg_mul, Matrix.mul_assoc, neg_neg]

/-- `semiCanonicalOmega S₁ A₁` is invertible whenever `S₁` is invertible. -/
theorem isUnit_semiCanonicalOmega {n : ℕ} {S₁ : Matrix (Fin n) (Fin n) ℝ}
    (A₁ : Matrix (Fin n) (Fin n) ℝ) (hUnit : IsUnit S₁) :
    IsUnit (semiCanonicalOmega S₁ A₁) :=
  ⟨⟨semiCanonicalOmega S₁ A₁, semiCanonicalSkew S₁ A₁,
    semiCanonicalOmega_mul_semiCanonicalSkew hUnit,
    semiCanonicalSkew_mul_semiCanonicalOmega hUnit⟩, rfl⟩

/-- Matrix inverse of `semiCanonicalOmega S₁ A₁`. -/
@[simp] theorem inv_semiCanonicalOmega {n : ℕ} {S₁ A₁ : Matrix (Fin n) (Fin n) ℝ}
    (hUnit : IsUnit S₁) : (semiCanonicalOmega S₁ A₁)⁻¹ = semiCanonicalSkew S₁ A₁ :=
  inv_eq_right_inv (semiCanonicalOmega_mul_semiCanonicalSkew hUnit)

/-- The non-canonical linear symplectic form $\omega$ represented by `semiCanonicalOmega S₁ A₁`
on `PhaseSpace n`. -/
noncomputable def semiCanonicalSymplecticForm {n : ℕ} (S₁ A₁ : Matrix (Fin n) (Fin n) ℝ)
    (hA₁ : A₁.IsAlternating) (hS₁ : S₁.IsSymm) (hUnit : IsUnit S₁) :
    TauCeti.SymplecticForm (PhaseSpace n) :=
  symplecticFormOfMatrix (semiCanonicalOmega S₁ A₁)
    (isAlternating_semiCanonicalOmega hA₁ hS₁) (isUnit_semiCanonicalOmega A₁ hUnit)

@[simp] theorem semiCanonicalSymplecticForm_apply {n : ℕ} (S₁ A₁ : Matrix (Fin n) (Fin n) ℝ)
    (hA₁ : A₁.IsAlternating) (hS₁ : S₁.IsSymm) (hUnit : IsUnit S₁) (u v : PhaseSpace n) :
    semiCanonicalSymplecticForm S₁ A₁ hA₁ hS₁ hUnit u v =
      u ⬝ᵥ (semiCanonicalOmega S₁ A₁ *ᵥ v) := symplecticFormOfMatrix_apply _ _ _ u v

@[simp] theorem symplecticMatrix_semiCanonicalSymplecticForm {n : ℕ}
    (S₁ A₁ : Matrix (Fin n) (Fin n) ℝ) (hA₁ : A₁.IsAlternating) (hS₁ : S₁.IsSymm)
    (hUnit : IsUnit S₁) :
    symplecticMatrix (semiCanonicalSymplecticForm S₁ A₁ hA₁ hS₁ hUnit) =
      semiCanonicalOmega S₁ A₁ := symplecticMatrix_symplecticFormOfMatrix _ _ _

private lemma momentumCoord_add {n : ℕ} (ξ₁ ξ₂ : PhaseSpace n) :
    momentumCoord (ξ₁ + ξ₂) = momentumCoord ξ₁ + momentumCoord ξ₂ := by ext i; simp
private lemma momentumCoord_smul {n : ℕ} (c : ℝ) (ξ : PhaseSpace n) :
    momentumCoord (c • ξ) = c • momentumCoord ξ := by ext i; simp
private lemma positionCoord_add {n : ℕ} (ξ₁ ξ₂ : PhaseSpace n) :
    positionCoord (ξ₁ + ξ₂) = positionCoord ξ₁ + positionCoord ξ₂ := by ext i; simp
private lemma positionCoord_smul {n : ℕ} (c : ℝ) (ξ : PhaseSpace n) :
    positionCoord (c • ξ) = c • positionCoord ξ := by ext i; simp

private noncomputable def semiCanonicalThetaCLM {n : ℕ}
    (S₁ A₁ : Matrix (Fin n) (Fin n) ℝ) : PhaseSpace n →L[ℝ] (PhaseSpace n →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ momentumCoord ξ ⬝ᵥ (S₁ *ᵥ positionCoord v) +
            (1 / 2 : ℝ) * (positionCoord ξ ⬝ᵥ ((S₁ * A₁ * S₁) *ᵥ positionCoord v))
          map_add' := fun v₁ v₂ ↦ by
            simp only [positionCoord_add, mulVec_add, dotProduct_add]; ring
          map_smul' := fun c v ↦ by
            simp only [positionCoord_smul, mulVec_smul, dotProduct_smul, smul_eq_mul,
              RingHom.id_apply]; ring }
      map_add' := fun ξ₁ ξ₂ ↦ by
        ext v
        simp only [add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, momentumCoord_add, positionCoord_add, add_dotProduct]; ring
      map_smul' := fun c ξ ↦ by
        ext v
        simp only [smul_apply, RingHom.id_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, momentumCoord_smul, positionCoord_smul, smul_dotProduct,
          smul_eq_mul]; ring }

/-- The symplectic potential 1-form $\theta_\xi(v) = \mathbf{p} \cdot (S_1 v_{\mathbf{x}}) +
\frac{1}{2} \mathbf{x} \cdot (S_1 A_1 S_1 v_{\mathbf{x}})$ on `PhaseSpace n`, satisfying
$d\theta = \omega$ for `semiCanonicalSymplecticForm`. -/
noncomputable def semiCanonicalTheta {n : ℕ} (S₁ A₁ : Matrix (Fin n) (Fin n) ℝ)
    (ξ : PhaseSpace n) : (PhaseSpace n) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (PhaseSpace n) ℝ (0 : Fin 1)
    (semiCanonicalThetaCLM S₁ A₁ ξ)

theorem semiCanonicalTheta_def {n : ℕ} (S₁ A₁ : Matrix (Fin n) (Fin n) ℝ) (ξ : PhaseSpace n) :
    semiCanonicalTheta S₁ A₁ ξ =
      ContinuousAlternatingMap.ofSubsingleton ℝ (PhaseSpace n) ℝ (0 : Fin 1)
        (LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ momentumCoord ξ ⬝ᵥ (S₁ *ᵥ positionCoord v) +
              (1 / 2 : ℝ) * (positionCoord ξ ⬝ᵥ ((S₁ * A₁ * S₁) *ᵥ positionCoord v))
            map_add' := fun _ _ ↦ by simp only [positionCoord_add, mulVec_add, dotProduct_add]; ring
            map_smul' := fun _ _ ↦ by
              simp only [positionCoord_smul, mulVec_smul, dotProduct_smul, smul_eq_mul,
                RingHom.id_apply]; ring }) := by ext v; rfl

@[simp] theorem semiCanonicalTheta_apply {n : ℕ} (S₁ A₁ : Matrix (Fin n) (Fin n) ℝ)
    (ξ : PhaseSpace n) (v : Fin 1 → PhaseSpace n) :
    semiCanonicalTheta S₁ A₁ ξ v = momentumCoord ξ ⬝ᵥ (S₁ *ᵥ positionCoord (v 0)) +
      (1 / 2 : ℝ) * (positionCoord ξ ⬝ᵥ ((S₁ * A₁ * S₁) *ᵥ positionCoord (v 0))) := by rfl

private lemma semiCanonicalTheta_eq_clm {n : ℕ} (S₁ A₁ : Matrix (Fin n) (Fin n) ℝ) :
    semiCanonicalTheta S₁ A₁ =
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := PhaseSpace n) (F := ℝ)
        (0 : Fin 1)).toContinuousLinearMap.comp (semiCanonicalThetaCLM S₁ A₁) := by
  ext ξ v; rfl

/-- Exterior derivative of `semiCanonicalTheta` in matrix pairing form:
$d\theta_\xi(u, v) = u \cdot (\underline{\omega}\, v)$. -/
theorem extDeriv_semiCanonicalTheta_apply {n : ℕ} {S₁ A₁ : Matrix (Fin n) (Fin n) ℝ}
    (hA₁ : A₁.IsAlternating) (hS₁ : S₁.IsSymm) (ξ u v : PhaseSpace n) :
    extDeriv (semiCanonicalTheta S₁ A₁) ξ ![u, v] =
      u ⬝ᵥ (semiCanonicalOmega S₁ A₁ *ᵥ v) := by
  have hdiff : DifferentiableAt ℝ (semiCanonicalTheta S₁ A₁) ξ := by
    rw [semiCanonicalTheta_eq_clm]; exact ContinuousLinearMap.differentiableAt _
  let w : Fin 2 → PhaseSpace n := ![u, v]
  change extDeriv (semiCanonicalTheta S₁ A₁) ξ w = _
  rw [extDeriv_apply hdiff, Fin.sum_univ_two]
  have hlin : ∀ (z : Fin 1 → PhaseSpace n) (y : PhaseSpace n),
      fderiv ℝ (fun η ↦ semiCanonicalTheta S₁ A₁ η z) ξ y = semiCanonicalTheta S₁ A₁ y z := by
    intro z y
    have hcomp : (fun η ↦ semiCanonicalTheta S₁ A₁ η z) =
        (ContinuousLinearMap.apply ℝ ℝ (z 0)).comp (semiCanonicalThetaCLM S₁ A₁) := by
      ext η; rfl
    rw [hcomp, ContinuousLinearMap.fderiv]; rfl
  have hr0 : Fin.removeNth 0 w = ![v] := by ext i j; fin_cases i; rfl
  have hr1 : Fin.removeNth 1 w = ![u] := by ext i j; fin_cases i; rfl
  rw [hlin, hlin, hr0, hr1]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, w, semiCanonicalTheta_apply]
  have hS_dot : momentumCoord v ⬝ᵥ (S₁ *ᵥ positionCoord u) =
      positionCoord u ⬝ᵥ (S₁ *ᵥ momentumCoord v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hS₁.eq, dotProduct_comm]
  have hM_skew : (S₁ * A₁ * S₁)ᵀ = -(S₁ * A₁ * S₁) := by
    rw [Matrix.mul_assoc, transpose_mul, transpose_mul, hS₁.eq, hA₁.transpose_eq_neg,
      mul_neg, neg_mul, Matrix.mul_assoc]
  have hM_dot : positionCoord v ⬝ᵥ ((S₁ * A₁ * S₁) *ᵥ positionCoord u) =
      -(positionCoord u ⬝ᵥ ((S₁ * A₁ * S₁) *ᵥ positionCoord v)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM_skew, neg_mulVec, neg_dotProduct, dotProduct_comm]
  rw [hS_dot, hM_dot]
  conv_rhs =>
    rw [← phaseVec_momentum_position u, ← phaseVec_momentum_position v,
      semiCanonicalOmega_def, fromBlocks_mulVec_phaseVec, dotProduct_phaseVec]
  simp only [zero_mulVec, zero_add, neg_mulVec, dotProduct_add, dotProduct_neg]; ring

/-- The semi-canonical 1-form `semiCanonicalTheta S₁ A₁` is a symplectic potential for
`semiCanonicalSymplecticForm`: $d\theta_\xi(u, v) = \omega(u, v)$ (`main.tex` line 523). -/
theorem extDeriv_semiCanonicalTheta {n : ℕ} {S₁ A₁ : Matrix (Fin n) (Fin n) ℝ}
    (hA₁ : A₁.IsAlternating) (hS₁ : S₁.IsSymm) (hUnit : IsUnit S₁) (ξ u v : PhaseSpace n) :
    extDeriv (semiCanonicalTheta S₁ A₁) ξ ![u, v] =
      semiCanonicalSymplecticForm S₁ A₁ hA₁ hS₁ hUnit u v := by
  rw [semiCanonicalSymplecticForm_apply]; exact extDeriv_semiCanonicalTheta_apply hA₁ hS₁ ξ u v

/-! ### Lagrangian construction `L = θ(X_H) - H` and `surgeryLagrangian` -/

/-- The Lagrangian constructed from a symplectic potential 1-form $\theta$, symplectic form
$\omega$, and Hamiltonian $H$ via $L(\xi) = \theta_\xi(\mathbf{X}_H(\xi)) - H(\xi)$ (`main.tex`
eq. `\label{eq:lagrangian}`, line 521). -/
noncomputable def lagrangianFromSymplectic {n : ℕ}
    (θ : PhaseSpace n → (PhaseSpace n) [⋀^Fin 1]→L[ℝ] ℝ)
    (ω : TauCeti.SymplecticForm (PhaseSpace n)) (H : PhaseSpace n → ℝ) (ξ : PhaseSpace n) : ℝ :=
  θ ξ ![hamiltonianVec ω H ξ] - H ξ

theorem lagrangianFromSymplectic_def {n : ℕ}
    (θ : PhaseSpace n → (PhaseSpace n) [⋀^Fin 1]→L[ℝ] ℝ)
    (ω : TauCeti.SymplecticForm (PhaseSpace n)) (H : PhaseSpace n → ℝ) :
    lagrangianFromSymplectic θ ω H = fun ξ ↦ θ ξ ![hamiltonianVec ω H ξ] - H ξ := by rfl

@[simp] theorem lagrangianFromSymplectic_apply {n : ℕ}
    (θ : PhaseSpace n → (PhaseSpace n) [⋀^Fin 1]→L[ℝ] ℝ)
    (ω : TauCeti.SymplecticForm (PhaseSpace n)) (H : PhaseSpace n → ℝ) (ξ : PhaseSpace n) :
    lagrangianFromSymplectic θ ω H ξ = θ ξ ![hamiltonianVec ω H ξ] - H ξ := by rfl

/-- The explicit Lagrangian $L(\mathbf{x}, \dot{\mathbf{x}}) = \frac{1}{2}(\dot{\mathbf{x}}^T S_1
\dot{\mathbf{x}} + \mathbf{x}^T S_1 B_1 \dot{\mathbf{x}} + \mathbf{x}^T S_1 B_2 \mathbf{x})$
associated to Theorem 2.3 (`main.tex` line 539), taking `p = (x, v)`. -/
noncomputable def surgeryLagrangian {n : ℕ}
    (S₁ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * (p.2 ⬝ᵥ (S₁ *ᵥ p.2) + p.1 ⬝ᵥ ((S₁ * B₁) *ᵥ p.2) + p.1 ⬝ᵥ ((S₁ * B₂) *ᵥ p.1))

theorem surgeryLagrangian_def {n : ℕ} (S₁ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    surgeryLagrangian S₁ B₁ B₂ = fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (1 / 2 : ℝ) *
      (p.2 ⬝ᵥ (S₁ *ᵥ p.2) + p.1 ⬝ᵥ ((S₁ * B₁) *ᵥ p.2) + p.1 ⬝ᵥ ((S₁ * B₂) *ᵥ p.1)) := by rfl

@[simp] theorem surgeryLagrangian_apply {n : ℕ} (S₁ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    surgeryLagrangian S₁ B₁ B₂ p = (1 / 2 : ℝ) *
      (p.2 ⬝ᵥ (S₁ *ᵥ p.2) + p.1 ⬝ᵥ ((S₁ * B₁) *ᵥ p.2) + p.1 ⬝ᵥ ((S₁ * B₂) *ᵥ p.1)) := by rfl

/-- Explicit Hamiltonian vector field of `quadraticHamiltonian (semiCanonicalSymm S₁ B₂)` under
`semiCanonicalSymplecticForm S₁ A₁`. -/
theorem hamiltonianVec_semiCanonical {n : ℕ}
    {S₁ A₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (hA₁ : A₁.IsAlternating) (hS₁ : S₁.IsSymm) (hUnit : IsUnit S₁)
    (hS₂ : (S₁ * B₂).IsSymm) (v x : Fin n → ℝ) :
    hamiltonianVec (semiCanonicalSymplecticForm S₁ A₁ hA₁ hS₁ hUnit)
        (quadraticHamiltonian (semiCanonicalSymm S₁ B₂)) (phaseVec v x) =
      phaseVec ((A₁ * S₁) *ᵥ v + B₂ *ᵥ x) v := by
  have hSymm := isSymm_semiCanonicalSymm hS₁ hS₂
  rw [hamiltonianVec_quadraticHamiltonian _ hSymm, symplecticMatrix_semiCanonicalSymplecticForm,
    inv_semiCanonicalOmega hUnit, ← stdEvolutionMatrix_eq_semiCanonical (B₁ := A₁ * S₁) rfl hUnit,
    stdEvolutionMatrix_def, fromBlocks_mulVec_phaseVec, one_mulVec, zero_mulVec, add_zero]

/-- Repaired evaluation of $\theta(\mathbf{X}_H)$ (`main.tex` line 535 with the missing
$\frac{1}{2}$ factor restored on the second term):
$\theta_{(\dot{\mathbf{x}}, \mathbf{x})}(\mathbf{X}_H) =
\dot{\mathbf{x}}^T S_1 \dot{\mathbf{x}} + \frac{1}{2} \mathbf{x}^T S_1 A_1 S_1 \dot{\mathbf{x}}$. -/
theorem semiCanonicalTheta_hamiltonianVec {n : ℕ}
    {S₁ A₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (hA₁ : A₁.IsAlternating) (hS₁ : S₁.IsSymm) (hUnit : IsUnit S₁)
    (hS₂ : (S₁ * B₂).IsSymm) (v x : Fin n → ℝ) :
    semiCanonicalTheta S₁ A₁ (phaseVec v x)
        ![hamiltonianVec (semiCanonicalSymplecticForm S₁ A₁ hA₁ hS₁ hUnit)
          (quadraticHamiltonian (semiCanonicalSymm S₁ B₂)) (phaseVec v x)] =
      v ⬝ᵥ (S₁ *ᵥ v) + (1 / 2 : ℝ) * (x ⬝ᵥ ((S₁ * A₁ * S₁) *ᵥ v)) := by
  rw [hamiltonianVec_semiCanonical hA₁ hS₁ hUnit hS₂]
  simp only [semiCanonicalTheta_apply, Matrix.cons_val_zero, momentumCoord_phaseVec,
    positionCoord_phaseVec]

/-- Repaired block evaluation of the semi-canonical quadratic Hamiltonian (`main.tex` line 537,
correcting the printed $-\mathbf{x}^t S_2 \mathbf{x}$ to $+\mathbf{x}^t S_2 \mathbf{x} =
-\mathbf{x}^t (S_1 B_2) \mathbf{x}$ with $S_2 = -S_1 B_2$ from line 400):
$H(\dot{\mathbf{x}}, \mathbf{x}) = \frac{1}{2}(\dot{\mathbf{x}}^T S_1 \dot{\mathbf{x}} -
\mathbf{x}^T (S_1 B_2) \mathbf{x})$. -/
theorem quadraticHamiltonian_semiCanonicalSymm {n : ℕ}
    (S₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (v x : Fin n → ℝ) :
    quadraticHamiltonian (semiCanonicalSymm S₁ B₂) (phaseVec v x) =
      (1 / 2 : ℝ) * (v ⬝ᵥ (S₁ *ᵥ v) - x ⬝ᵥ ((S₁ * B₂) *ᵥ x)) := by
  rw [quadraticHamiltonian_def, semiCanonicalSymm_def, fromBlocks_mulVec_phaseVec,
    dotProduct_phaseVec]
  simp only [zero_mulVec, add_zero, zero_add, neg_mul, neg_mulVec, dotProduct_neg, sub_eq_add_neg]

/-- Equivalence between the symplectic formula $L = \theta(\mathbf{X}_H) - H$ and
`surgeryLagrangian` (`main.tex` line 539). -/
theorem lagrangianFromSymplectic_semiCanonical {n : ℕ}
    {B₁ B₂ A₁ S₁ : Matrix (Fin n) (Fin n) ℝ}
    (hB₁ : B₁ = A₁ * S₁) (hA₁ : A₁.IsAlternating) (hS₁ : S₁.IsSymm)
    (hUnit : IsUnit S₁) (hS₂ : (S₁ * B₂).IsSymm) (v x : Fin n → ℝ) :
    lagrangianFromSymplectic (semiCanonicalTheta S₁ A₁)
        (semiCanonicalSymplecticForm S₁ A₁ hA₁ hS₁ hUnit)
        (quadraticHamiltonian (semiCanonicalSymm S₁ B₂)) (phaseVec v x) =
      surgeryLagrangian S₁ B₁ B₂ (x, v) := by
  rw [lagrangianFromSymplectic_apply, semiCanonicalTheta_hamiltonianVec hA₁ hS₁ hUnit hS₂,
    quadraticHamiltonian_semiCanonicalSymm, surgeryLagrangian_apply, hB₁, Matrix.mul_assoc]
  ring

/-! ### Derivatives, Euler–Lagrange equations, and stationary action for `surgeryLagrangian` -/

/-- Continuous linear map `(Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ)` representing the Euclidean
dot product `g ↦ (v ↦ g ⬝ᵥ v)`. -/
noncomputable def vecDotCLM {n : ℕ} : (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ g ⬝ᵥ v
          map_add' := dotProduct_add g
          map_smul' := fun c v ↦ by simp [dotProduct_smul, smul_eq_mul] }
      map_add' := fun g₁ g₂ ↦ by ext v; simp [add_dotProduct]
      map_smul' := fun c g ↦ by ext v; simp [smul_dotProduct, smul_eq_mul] }

theorem vecDotCLM_def {n : ℕ} (g : Fin n → ℝ) :
    vecDotCLM g = LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ g ⬝ᵥ v
        map_add' := dotProduct_add g
        map_smul' := fun c v ↦ by simp [dotProduct_smul, smul_eq_mul] } := by rfl

@[simp] theorem vecDotCLM_apply {n : ℕ} (g v : Fin n → ℝ) : vecDotCLM g v = g ⬝ᵥ v := by rfl

theorem vecDotCLM_injective {n : ℕ} : Function.Injective (vecDotCLM (n := n)) := by
  intro g₁ g₂ h
  ext i
  have hi := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) h
  simpa [vecDotCLM_apply, dotProduct_single] using hi

private theorem hasFDerivAt_quadForm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (v : Fin n → ℝ) :
    HasFDerivAt (fun u : Fin n → ℝ ↦ u ⬝ᵥ (M *ᵥ u)) (vecDotCLM ((2 : ℝ) • (M *ᵥ v))) v := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := M.mulVecLin.toContinuousLinearMap
  have hfn : (fun u : Fin n → ℝ ↦ u ⬝ᵥ (M *ᵥ u)) = fun u ↦ vecDotCLM u (L u) := rfl
  rw [hfn]
  refine ((vecDotCLM.hasFDerivAt (x := v)).clm_apply (L.hasFDerivAt (x := v))).congr_fderiv ?_
  ext δ
  change v ⬝ᵥ (M *ᵥ δ) + δ ⬝ᵥ (M *ᵥ v) = ((2 : ℝ) • (M *ᵥ v)) ⬝ᵥ δ
  have hsym : v ⬝ᵥ (M *ᵥ δ) = (M *ᵥ v) ⬝ᵥ δ := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq]
  rw [hsym, dotProduct_comm δ (M *ᵥ v), smul_dotProduct, smul_eq_mul]; ring

/-- Exact velocity Fréchet derivative of `surgeryLagrangian S₁ B₁ B₂ (x, ·)`. -/
theorem hasFDerivAt_surgeryLagrangian_vel {n : ℕ}
    {S₁ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.IsSymm) (x v : Fin n → ℝ) :
    HasFDerivAt (fun u ↦ surgeryLagrangian S₁ B₁ B₂ (x, u))
      (vecDotCLM (S₁ *ᵥ v + (1 / 2 : ℝ) • ((S₁ * B₁)ᵀ *ᵥ x))) v := by
  let L₁ : (Fin n → ℝ) →L[ℝ] ℝ :=
    (vecDotCLM x).comp (S₁ * B₁).mulVecLin.toContinuousLinearMap
  have h2 : HasFDerivAt (fun u : Fin n → ℝ ↦ x ⬝ᵥ ((S₁ * B₁) *ᵥ u)) L₁ v := L₁.hasFDerivAt
  refine ((((hasFDerivAt_quadForm hS₁ v).add h2).add_const
    (x ⬝ᵥ ((S₁ * B₂) *ᵥ x))).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext δ
  change (1 / 2 : ℝ) * (((2 : ℝ) • (S₁ *ᵥ v)) ⬝ᵥ δ + x ⬝ᵥ ((S₁ * B₁) *ᵥ δ)) =
    (S₁ *ᵥ v + (1 / 2 : ℝ) • ((S₁ * B₁)ᵀ *ᵥ x)) ⬝ᵥ δ
  have htr : x ⬝ᵥ ((S₁ * B₁) *ᵥ δ) = ((S₁ * B₁)ᵀ *ᵥ x) ⬝ᵥ δ := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  rw [htr, smul_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring

/-- Exact position Fréchet derivative of `surgeryLagrangian S₁ B₁ B₂ (·, v)`. -/
theorem hasFDerivAt_surgeryLagrangian_pos {n : ℕ}
    {S₁ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} (hS₂ : (S₁ * B₂).IsSymm) (x v : Fin n → ℝ) :
    HasFDerivAt (fun y ↦ surgeryLagrangian S₁ B₁ B₂ (y, v))
      (vecDotCLM ((1 / 2 : ℝ) • ((S₁ * B₁) *ᵥ v) + (S₁ * B₂) *ᵥ x)) x := by
  let L₂ : (Fin n → ℝ) →L[ℝ] ℝ := vecDotCLM ((S₁ * B₁) *ᵥ v)
  have h2 : HasFDerivAt (fun y : Fin n → ℝ ↦ y ⬝ᵥ ((S₁ * B₁) *ᵥ v)) L₂ x := by
    have hfn : (fun y : Fin n → ℝ ↦ y ⬝ᵥ ((S₁ * B₁) *ᵥ v)) = fun y ↦ L₂ y := by
      ext y; exact dotProduct_comm y ((S₁ * B₁) *ᵥ v)
    rw [hfn]; exact L₂.hasFDerivAt
  refine (((h2.const_add (v ⬝ᵥ (S₁ *ᵥ v))).add
    (hasFDerivAt_quadForm hS₂ x)).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext δ
  change (1 / 2 : ℝ) * (((S₁ * B₁) *ᵥ v) ⬝ᵥ δ + ((2 : ℝ) • ((S₁ * B₂) *ᵥ x)) ⬝ᵥ δ) =
    ((1 / 2 : ℝ) • ((S₁ * B₁) *ᵥ v) + (S₁ * B₂) *ᵥ x) ⬝ᵥ δ
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring

theorem fderiv_surgeryLagrangian_vel {n : ℕ}
    {S₁ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.IsSymm) (x v : Fin n → ℝ) :
    fderiv ℝ (fun u ↦ surgeryLagrangian S₁ B₁ B₂ (x, u)) v =
      vecDotCLM (S₁ *ᵥ v + (1 / 2 : ℝ) • ((S₁ * B₁)ᵀ *ᵥ x)) :=
  (hasFDerivAt_surgeryLagrangian_vel hS₁ x v).fderiv

theorem fderiv_surgeryLagrangian_pos {n : ℕ}
    {S₁ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} (hS₂ : (S₁ * B₂).IsSymm) (x v : Fin n → ℝ) :
    fderiv ℝ (fun y ↦ surgeryLagrangian S₁ B₁ B₂ (y, v)) x =
      vecDotCLM ((1 / 2 : ℝ) • ((S₁ * B₁) *ᵥ v) + (S₁ * B₂) *ᵥ x) :=
  (hasFDerivAt_surgeryLagrangian_pos hS₂ x v).fderiv

private lemma skew_mul_surgery {n : ℕ} {B₁ A₁ S₁ : Matrix (Fin n) (Fin n) ℝ}
    (hB₁ : B₁ = A₁ * S₁) (hA₁ : A₁.IsAlternating) (hS₁ : S₁.IsSymm) :
    (S₁ * B₁)ᵀ = -(S₁ * B₁) := by
  rw [hB₁, ← Matrix.mul_assoc, transpose_mul, transpose_mul, hS₁.eq, hA₁.transpose_eq_neg,
    neg_mul, mul_neg, ← Matrix.mul_assoc]

/-- The Legendre map of `surgeryLagrangian S₁ B₁ B₂` in `TauCeti.linearLegendreMap`. -/
theorem linearLegendreMap_surgeryLagrangian {n : ℕ}
    {S₁ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.IsSymm) (x v : Fin n → ℝ) :
    TauCeti.linearLegendreMap (surgeryLagrangian S₁ B₁ B₂) (x, v) =
      (x, vecDotCLM (S₁ *ᵥ v + (1 / 2 : ℝ) • ((S₁ * B₁)ᵀ *ᵥ x))) :=
  Prod.ext (TauCeti.linearLegendreMap_fst _ _)
    (by rw [TauCeti.linearLegendreMap_snd, fderiv_surgeryLagrangian_vel hS₁ x v])

/-- The Legendre energy of `surgeryLagrangian S₁ B₁ B₂` equals `quadraticHamiltonian
(semiCanonicalSymm S₁ B₂) (phaseVec v x)` when `B₁ = A₁ * S₁`, `A₁` alternating, `S₁` symmetric. -/
theorem surgeryLagrangian_energy_eq_quadraticHamiltonian {n : ℕ}
    {B₁ B₂ A₁ S₁ : Matrix (Fin n) (Fin n) ℝ}
    (hB₁ : B₁ = A₁ * S₁) (hA₁ : A₁.IsAlternating) (hS₁ : S₁.IsSymm) (x v : Fin n → ℝ) :
    fderiv ℝ (fun u ↦ surgeryLagrangian S₁ B₁ B₂ (x, u)) v v - surgeryLagrangian S₁ B₁ B₂ (x, v) =
      quadraticHamiltonian (semiCanonicalSymm S₁ B₂) (phaseVec v x) := by
  have hskew := skew_mul_surgery hB₁ hA₁ hS₁
  have hdot : ((S₁ * B₁) *ᵥ x) ⬝ᵥ v = -(x ⬝ᵥ ((S₁ * B₁) *ᵥ v)) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hskew, neg_mulVec, neg_dotProduct,
      dotProduct_comm]
  rw [fderiv_surgeryLagrangian_vel hS₁ x v, vecDotCLM_apply, surgeryLagrangian_apply,
    quadraticHamiltonian_semiCanonicalSymm, hskew, neg_mulVec, smul_neg, add_dotProduct,
    neg_dotProduct, smul_dotProduct, smul_eq_mul, hdot, dotProduct_comm (S₁ *ᵥ v) v]
  ring

open scoped ContDiff in
private lemma contDiff_surgeryLagrangian {n : ℕ} (S₁ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ ∞ (Function.uncurry fun (_ : ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) ↦
      surgeryLagrangian S₁ B₁ B₂ p) := by
  let s1 := ContinuousLinearMap.snd ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ))
  let L₁ := (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).comp s1
  let L₀ := (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)).comp s1
  let M₁ := S₁.mulVecLin.toContinuousLinearMap
  let M₂ := (S₁ * B₁).mulVecLin.toContinuousLinearMap
  let M₃ := (S₁ * B₂).mulVecLin.toContinuousLinearMap
  have hfn : (Function.uncurry fun (_ : ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) ↦
      surgeryLagrangian S₁ B₁ B₂ p) = fun z ↦ (1 / 2 : ℝ) * (vecDotCLM (L₁ z) (M₁ (L₁ z)) +
        vecDotCLM (L₀ z) (M₂ (L₁ z)) + vecDotCLM (L₀ z) (M₃ (L₀ z))) := by ext ⟨t, x, v⟩; rfl
  rw [hfn]
  exact contDiff_const.mul
    (((vecDotCLM.contDiff.comp L₁.contDiff).clm_apply (M₁.contDiff.comp L₁.contDiff)).add
      ((vecDotCLM.contDiff.comp L₀.contDiff).clm_apply (M₂.contDiff.comp L₁.contDiff)) |>.add
      ((vecDotCLM.contDiff.comp L₀.contDiff).clm_apply (M₃.contDiff.comp L₀.contDiff)))

/-- Exact equivalence between the Euler–Lagrange equation for `surgeryLagrangian S₁ B₁ B₂` and the
second-order equation of motion $\ddot{\mathbf{x}} = B_1 \dot{\mathbf{x}} + B_2 \mathbf{x}$
(`main.tex` eq. `\label{eq:our_equation}`, line 527). -/
theorem surgeryLagrangian_eulerLagrange_iff {n : ℕ}
    {B₁ B₂ A₁ S₁ : Matrix (Fin n) (Fin n) ℝ}
    (hB₁ : B₁ = A₁ * S₁) (hA₁ : A₁.IsAlternating) (hS₁ : S₁.IsSymm)
    (hUnit : IsUnit S₁) (hS₂ : (S₁ * B₂).IsSymm)
    {x x' x'' : ℝ → Fin n → ℝ} {t : ℝ}
    (hx : HasDerivAt x (x' t) t) (hx' : HasDerivAt x' (x'' t) t) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ surgeryLagrangian S₁ B₁ B₂ (x s, u)) (x' s))
        (fderiv ℝ (fun y ↦ surgeryLagrangian S₁ B₁ B₂ (y, x' t)) (x t)) t ↔
      x'' t = B₁ *ᵥ x' t + B₂ *ᵥ x t := by
  have hskew := skew_mul_surgery hB₁ hA₁ hS₁
  have hfn : (fun s ↦ fderiv ℝ (fun u ↦ surgeryLagrangian S₁ B₁ B₂ (x s, u)) (x' s)) =
      fun s ↦ vecDotCLM (S₁ *ᵥ x' s + (1 / 2 : ℝ) • ((S₁ * B₁)ᵀ *ᵥ x s)) := by
    funext s; exact fderiv_surgeryLagrangian_vel hS₁ (x s) (x' s)
  rw [hfn, fderiv_surgeryLagrangian_pos hS₂ (x t) (x' t)]
  have hmom_clm : HasDerivAt (fun s ↦ vecDotCLM (S₁ *ᵥ x' s + (1 / 2 : ℝ) • ((S₁ * B₁)ᵀ *ᵥ x s)))
      (vecDotCLM (S₁ *ᵥ x'' t + (1 / 2 : ℝ) • ((S₁ * B₁)ᵀ *ᵥ x' t))) t :=
    vecDotCLM.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_mulVec S₁ hx').add ((hasDerivAt_mulVec (S₁ * B₁)ᵀ hx).const_smul (1 / 2 : ℝ)))
  have hinv_mul : S₁⁻¹ * S₁ = 1 := nonsing_inv_mul S₁ (isUnit_iff_isUnit_det S₁ |>.mp hUnit)
  constructor
  · intro hEL
    have hvec := vecDotCLM_injective (hmom_clm.unique hEL)
    rw [hskew, neg_mulVec, smul_neg] at hvec
    have hS_eq : S₁ *ᵥ x'' t = S₁ *ᵥ (B₁ *ᵥ x' t + B₂ *ᵥ x t) := by
      rw [mulVec_add, mulVec_mulVec, mulVec_mulVec]
      ext i; have hi := congrFun hvec i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
    have hmul : x'' t = S₁⁻¹ *ᵥ (S₁ *ᵥ x'' t) := by rw [mulVec_mulVec, hinv_mul, one_mulVec]
    rw [hmul, hS_eq, mulVec_mulVec, hinv_mul, one_mulVec]
  · intro hode
    refine hmom_clm.congr_deriv (congrArg vecDotCLM ?_)
    rw [hode, mulVec_add, mulVec_mulVec, mulVec_mulVec, hskew, neg_mulVec, smul_neg]
    ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Hamilton's principle of stationary action for `surgeryLagrangian S₁ B₁ B₂` via
`TauCeti.isActionStationary_iff_eulerLagrange`: a $C^2$ curve `x` on `Set.uIcc a b` is
stationary iff it solves $\ddot{\mathbf{x}} = B_1 \dot{\mathbf{x}} + B_2 \mathbf{x}$ on
`Set.uIoo a b`. -/
theorem surgeryLagrangian_isActionStationary_iff {n : ℕ}
    {B₁ B₂ A₁ S₁ : Matrix (Fin n) (Fin n) ℝ}
    (hB₁ : B₁ = A₁ * S₁) (hA₁ : A₁.IsAlternating) (hS₁ : S₁.IsSymm)
    (hUnit : IsUnit S₁) (hS₂ : (S₁ * B₂).IsSymm)
    {x : ℝ → Fin n → ℝ} {a b : ℝ} (hx : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ 2 x t) :
    TauCeti.IsActionStationary 2 (fun _ p ↦ surgeryLagrangian S₁ B₁ B₂ p) x a b ↔
      ∀ t ∈ Set.uIoo a b, iteratedDeriv 2 x t = B₁ *ᵥ deriv x t + B₂ *ᵥ x t := by
  have hL : ∀ t ∈ Set.uIcc a b,
      ContDiffAt ℝ 2 (Function.uncurry (fun (_ : ℝ) p ↦ surgeryLagrangian S₁ B₁ B₂ p))
        (t, (x t, deriv x t)) :=
    fun t _ ↦ (contDiff_surgeryLagrangian S₁ B₁ B₂).contDiffAt.of_le (by simp)
  rw [TauCeti.isActionStationary_iff_eulerLagrange le_rfl (by simp) hx hL]
  refine forall₂_congr fun t ht ↦ ?_
  have ht' := Set.uIoo_subset_uIcc_self ht
  have hx1 : HasDerivAt x (deriv x t) t := ((hx t ht').differentiableAt two_ne_zero).hasDerivAt
  have hx2 : HasDerivAt (deriv x) (iteratedDeriv 2 x t) t := by
    have hda : DifferentiableAt ℝ (deriv x) t :=
      ((hx t ht').derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hda.hasDerivAt
  exact surgeryLagrangian_eulerLagrange_iff hB₁ hA₁ hS₁ hUnit hS₂ hx1 hx2

/-! ### Gauge freedom: exact 1-forms and total time derivatives -/

/-- Adding an exact 1-form $df$ to $\theta$ leaves $d\theta$ invariant when $f$ is $C^2$. -/
theorem extDeriv_add_exact {n : ℕ}
    {θ : PhaseSpace n → (PhaseSpace n) [⋀^Fin 1]→L[ℝ] ℝ} {f : PhaseSpace n → ℝ}
    {ξ : PhaseSpace n} (hθ : DifferentiableAt ℝ θ ξ) (hf : ContDiffAt ℝ 2 f ξ) :
    extDeriv (θ + extDeriv (fun η ↦
      ContinuousAlternatingMap.constOfIsEmpty ℝ (PhaseSpace n) (Fin 0) (f η))) ξ =
      extDeriv θ ξ := by
  let φ : PhaseSpace n → (PhaseSpace n) [⋀^Fin 0]→L[ℝ] ℝ :=
    fun η ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (PhaseSpace n) (Fin 0) (f η)
  let ψ := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := PhaseSpace n) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearMap
  have hφ : ContDiffAt ℝ 2 φ ξ := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (PhaseSpace n)
    ℝ (Fin 0)).toContinuousLinearMap.contDiff.contDiffAt.comp ξ hf
  have hderiv_eq : extDeriv φ = ψ ∘ fderiv ℝ f := by
    ext η v; simp [φ, ψ, extDeriv_constOfIsEmpty]
  have hdφ : DifferentiableAt ℝ (extDeriv φ) ξ := by
    rw [hderiv_eq]
    exact ψ.differentiableAt.comp ξ
      ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  rw [extDeriv_add hθ hdφ, extDeriv_extDeriv_apply hφ (by simp), add_zero]

/-- Adding an exact 1-form $df$ to $\theta$ shifts `lagrangianFromSymplectic θ ω H` by
$df(\mathbf{X}_H)$ (`main.tex` line 541). -/
theorem lagrangianFromSymplectic_add_extDeriv {n : ℕ}
    (θ : PhaseSpace n → (PhaseSpace n) [⋀^Fin 1]→L[ℝ] ℝ)
    (ω : TauCeti.SymplecticForm (PhaseSpace n)) (H f : PhaseSpace n → ℝ) (ξ : PhaseSpace n) :
    let df := extDeriv (fun η ↦
      ContinuousAlternatingMap.constOfIsEmpty ℝ (PhaseSpace n) (Fin 0) (f η))
    lagrangianFromSymplectic (θ + df) ω H ξ =
      lagrangianFromSymplectic θ ω H ξ + fderiv ℝ f ξ (hamiltonianVec ω H ξ) := by
  intro df
  simp only [lagrangianFromSymplectic_apply, Pi.add_apply, ContinuousAlternatingMap.add_apply, df,
    extDeriv_constOfIsEmpty, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    Matrix.cons_val_zero]
  ring

/-- Along an integral curve $\xi$ of $\mathbf{X}_H$, $df_{\xi(t)}(\mathbf{X}_H(\xi(t)))$ equals
the total time derivative $\frac{d}{dt} f(\xi(t))$. -/
theorem hasDerivAt_comp_of_hamiltonianVec {n : ℕ}
    {ω : TauCeti.SymplecticForm (PhaseSpace n)} {H f : PhaseSpace n → ℝ}
    {ξ : ℝ → PhaseSpace n} {t : ℝ} (hξ : HasDerivAt ξ (hamiltonianVec ω H (ξ t)) t)
    (hf : DifferentiableAt ℝ f (ξ t)) :
    HasDerivAt (fun s ↦ f (ξ s)) (fderiv ℝ f (ξ t) (hamiltonianVec ω H (ξ t))) t :=
  hf.hasFDerivAt.comp_hasDerivAt t hξ

/-- Adding a total time derivative $\frac{d}{dt} f(\mathbf{x}(t)) =
Df_{\mathbf{x}}(\dot{\mathbf{x}})$ to any Lagrangian $L(\mathbf{x}, \dot{\mathbf{x}})$ preserves
Euler–Lagrange equations (`main.tex` line 541). -/
theorem eulerLagrange_add_totalDeriv_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E × E → ℝ) (f : E → ℝ) {x x' : ℝ → E} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f (x t)) (hx : HasDerivAt x (x' t) t)
    (hL_vel : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun u ↦ L (x s, u)) (x' s))
    (hL_pos : DifferentiableAt ℝ (fun y ↦ L (y, x' t)) (x t)) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L (x s, u) + fderiv ℝ f (x s) u) (x' s))
        (fderiv ℝ (fun y ↦ L (y, x' t) + fderiv ℝ f y (x' t)) (x t)) t ↔
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L (x s, u)) (x' s))
        (fderiv ℝ (fun y ↦ L (y, x' t)) (x t)) t := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) (x t) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ f y (x' t))
      ((ContinuousLinearMap.apply ℝ ℝ (x' t)).comp (fderiv ℝ (fderiv ℝ f) (x t))) (x t) :=
    (ContinuousLinearMap.apply ℝ ℝ (x' t)).hasFDerivAt.comp (x t) hdf.hasFDerivAt
  have hsym : fderiv ℝ (fun y ↦ fderiv ℝ f y (x' t)) (x t) =
      fderiv ℝ (fderiv ℝ f) (x t) (x' t) := by
    rw [hcomp.fderiv]; ext δ
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    exact (hf.isSymmSndFDerivAt (by simp)).eq δ (x' t)
  have hpos_sum : fderiv ℝ (fun y ↦ L (y, x' t) + fderiv ℝ f y (x' t)) (x t) =
      fderiv ℝ (fun y ↦ L (y, x' t)) (x t) + fderiv ℝ (fderiv ℝ f) (x t) (x' t) := by
    rw [fderiv_fun_add hL_pos hcomp.differentiableAt, hsym]
  have hvel_ev : (fun s ↦ fderiv ℝ (fun u ↦ L (x s, u) + fderiv ℝ f (x s) u) (x' s)) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ (fun u ↦ L (x s, u)) (x' s) + fderiv ℝ f (x s) := by
    filter_upwards [hL_vel] with s hs
    rw [fderiv_fun_add hs (fderiv ℝ f (x s)).differentiableAt, (fderiv ℝ f (x s)).fderiv]
  have htot : HasDerivAt (fun s ↦ fderiv ℝ f (x s)) (fderiv ℝ (fderiv ℝ f) (x t) (x' t)) t :=
    hdf.hasFDerivAt.comp_hasDerivAt t hx
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hpos_sum] at h
    have hsub := ((h.congr_of_eventuallyEq hvel_ev.symm).sub htot).congr_deriv
      (add_sub_cancel_right _ _)
    exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp)
  · rw [hpos_sum]; exact (h.add htot).congr_of_eventuallyEq hvel_ev

/-! ### Source discrepancy counterexamples -/

/-- Source erratum witness (`main.tex` line 530): the paper labels $\begin{pmatrix} 0 & S_1 \\
-S_1 & S_1 A_1 S_1 \end{pmatrix}$ as $\underline{\omega}^{-1}$, whereas it is $\underline{\omega}$
(`semiCanonicalOmega`); witnessed at $n = 1$, $S_1 = 2 \cdot 1$, $A_1 = 0$. -/
theorem semiCanonicalOmega_ne_inv_witness :
    let S₁ : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let A₁ : Matrix (Fin 1) (Fin 1) ℝ := 0
    IsUnit S₁ ∧ S₁.IsSymm ∧ A₁.IsAlternating ∧
      (semiCanonicalOmega S₁ A₁)⁻¹ = semiCanonicalSkew S₁ A₁ ∧
      semiCanonicalOmega S₁ A₁ ≠ (semiCanonicalOmega S₁ A₁)⁻¹ := by
  intro S₁ A₁
  have hUnit : IsUnit S₁ := ⟨⟨S₁, (1 / 2 : ℝ) • 1,
    by ext i j; simp [S₁, Matrix.one_apply, Subsingleton.elim i j],
    by ext i j; simp [S₁, Matrix.one_apply, Subsingleton.elim i j]⟩, rfl⟩
  have hSymm : S₁.IsSymm := by simp [S₁, Matrix.IsSymm, transpose_smul, transpose_one]
  have hAlt : A₁.IsAlternating := by
    rw [Matrix.isAlternating_iff_transpose_eq_neg (fun x hx ↦ by linarith)]; simp [A₁]
  have hInv : (semiCanonicalOmega S₁ A₁)⁻¹ = semiCanonicalSkew S₁ A₁ := inv_semiCanonicalOmega hUnit
  refine ⟨hUnit, hSymm, hAlt, hInv, fun hne ↦ ?_⟩
  have h01 := congrFun (congrFun hne (Sum.inl 0)) (Sum.inr 0)
  rw [hInv, semiCanonicalOmega_def, semiCanonicalSkew_def] at h01
  have hS_inv : S₁⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    inv_eq_right_inv (by ext i j; simp [S₁, Matrix.one_apply, Subsingleton.elim i j])
  simp [S₁, hS_inv] at h01; norm_num at h01

/-- Algebraic discrepancy identity for the missing $\frac{1}{2}$ factor in `main.tex` line 535:
$\dot{\mathbf{x}}^T S_1 \dot{\mathbf{x}} + \mathbf{x}^T S_1 A_1 S_1 \dot{\mathbf{x}} - H$
differs from `surgeryLagrangian` by $\frac{1}{2} \mathbf{x}^T (S_1 B_1) \dot{\mathbf{x}}$. -/
theorem theta_missing_half_discrepancy {n : ℕ}
    {B₁ B₂ A₁ S₁ : Matrix (Fin n) (Fin n) ℝ} (hB₁ : B₁ = A₁ * S₁) (v x : Fin n → ℝ) :
    (v ⬝ᵥ (S₁ *ᵥ v) + x ⬝ᵥ ((S₁ * A₁ * S₁) *ᵥ v)) -
        quadraticHamiltonian (semiCanonicalSymm S₁ B₂) (phaseVec v x) -
        surgeryLagrangian S₁ B₁ B₂ (x, v) =
      (1 / 2 : ℝ) * (x ⬝ᵥ ((S₁ * B₁) *ᵥ v)) := by
  rw [quadraticHamiltonian_semiCanonicalSymm, surgeryLagrangian_apply, hB₁, Matrix.mul_assoc]; ring

/-- Source erratum witness (`main.tex` line 535): omitting the $\frac{1}{2}$ factor on
$\mathbf{x}^t S_1 A_1 S_1 \dot{\mathbf{x}}$ differs from `surgeryLagrangian` when $B_1 \neq 0$,
witnessed at $n = 2$ with $S_1 = I_2$, $A_1 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$,
$B_1 = A_1$, $B_2 = I_2$. -/
theorem theta_missing_half_mismatch :
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then 1 else -1
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ := A₁ * S₁
    let B₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x : Fin 2 → ℝ := ![1, 0]
    let v : Fin 2 → ℝ := ![0, 1]
    B₁ = A₁ * S₁ ∧ B₁ ≠ 0 ∧ A₁.IsAlternating ∧ S₁.IsSymm ∧ IsUnit S₁ ∧ (S₁ * B₂).IsSymm ∧
      (v ⬝ᵥ (S₁ *ᵥ v) + x ⬝ᵥ ((S₁ * A₁ * S₁) *ᵥ v)) -
        quadraticHamiltonian (semiCanonicalSymm S₁ B₂) (phaseVec v x) ≠
        surgeryLagrangian S₁ B₁ B₂ (x, v) := by
  intro S₁ A₁ B₁ B₂ x v
  have hB1_ne : B₁ ≠ 0 := fun h0 ↦ by
    have h01 := congrFun (congrFun h0 0) 1; simp [B₁, A₁, S₁] at h01
  have hAlt : A₁.IsAlternating := by
    rw [Matrix.isAlternating_iff_transpose_eq_neg (fun z hz ↦ by linarith)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₁]
  have hS2 : (S₁ * B₂).IsSymm := by rw [show S₁ * B₂ = 1 from one_mul 1]; exact isSymm_one
  refine ⟨rfl, hB1_ne, hAlt, isSymm_one, isUnit_one, hS2, fun heq ↦ ?_⟩
  have hdisc := theta_missing_half_discrepancy (B₁ := B₁) (B₂ := B₂) (A₁ := A₁) (S₁ := S₁) rfl v x
  rw [heq, sub_self] at hdisc
  have hval : x ⬝ᵥ ((S₁ * B₁) *ᵥ v) = 1 := by
    simp [S₁, B₁, A₁, x, v, dotProduct, mulVec, Fin.sum_univ_two]
  rw [hval] at hdisc; norm_num at hdisc

/-- Algebraic discrepancy identity for the sign error on $-\mathbf{x}^t S_2 \mathbf{x}$ in
`main.tex` line 537 (`S₂ = -S₁ * B₂` per `main.tex` line 400): the literal printed expression
$\frac{1}{2}(\dot{\mathbf{x}}^T S_1 \dot{\mathbf{x}} - \mathbf{x}^T S_2 \mathbf{x})$ differs from
`quadraticHamiltonian (semiCanonicalSymm S₁ B₂) (phaseVec v x)` by
$\mathbf{x}^T (S_1 B_2) \mathbf{x}$. -/
theorem semiCanonicalHamiltonian_sign_discrepancy {n : ℕ}
    (S₁ B₂ : Matrix (Fin n) (Fin n) ℝ) (v x : Fin n → ℝ) :
    (1 / 2 : ℝ) * (v ⬝ᵥ (S₁ *ᵥ v) - x ⬝ᵥ ((-S₁ * B₂) *ᵥ x)) -
        quadraticHamiltonian (semiCanonicalSymm S₁ B₂) (phaseVec v x) =
      x ⬝ᵥ ((S₁ * B₂) *ᵥ x) := by
  rw [quadraticHamiltonian_semiCanonicalSymm, neg_mul, neg_mulVec, dotProduct_neg]; ring

/-- Source erratum witness (`main.tex` line 537): with $S_2 = -S_1 B_2$ (`main.tex` line 400) on
the Theorem 2.3 instance $n = 1, S_1 = I_1, A_1 = 0, B_1 = 0, B_2 = -I_1, S_2 = I_1$, the
printed Hamiltonian $\frac{1}{2}(\dot{\mathbf{x}}^t S_1 \dot{\mathbf{x}} - \mathbf{x}^t S_2
\mathbf{x})$ differs from `quadraticHamiltonian (semiCanonicalSymm S₁ B₂)` and fails to recover
`surgeryLagrangian` under $L = \theta(\mathbf{X}_H) - H$. -/
theorem semiCanonicalHamiltonian_sign_mismatch :
    let S₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A₁ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B₁ : Matrix (Fin 1) (Fin 1) ℝ := A₁ * S₁
    let B₂ : Matrix (Fin 1) (Fin 1) ℝ := -1
    let S₂ : Matrix (Fin 1) (Fin 1) ℝ := -S₁ * B₂
    let x : Fin 1 → ℝ := ![1]
    let v : Fin 1 → ℝ := ![0]
    let H_printed : ℝ := (1 / 2 : ℝ) * (v ⬝ᵥ (S₁ *ᵥ v) - x ⬝ᵥ (S₂ *ᵥ x))
    B₁ = A₁ * S₁ ∧ A₁.IsAlternating ∧ S₁.IsSymm ∧ IsUnit S₁ ∧ (S₁ * B₂).IsSymm ∧
      H_printed ≠ quadraticHamiltonian (semiCanonicalSymm S₁ B₂) (phaseVec v x) ∧
      (v ⬝ᵥ (S₁ *ᵥ v) + (1 / 2 : ℝ) * (x ⬝ᵥ ((S₁ * A₁ * S₁) *ᵥ v))) - H_printed ≠
        surgeryLagrangian S₁ B₁ B₂ (x, v) := by
  intro S₁ A₁ B₁ B₂ S₂ x v H_printed
  have hAlt : A₁.IsAlternating := by
    rw [Matrix.isAlternating_iff_transpose_eq_neg (fun z hz ↦ by linarith)]; simp [A₁]
  have hS2 : (S₁ * B₂).IsSymm := by
    rw [show S₁ * B₂ = -(1 : Matrix (Fin 1) (Fin 1) ℝ) by simp [S₁, B₂]]
    exact isSymm_one.neg
  refine ⟨rfl, hAlt, isSymm_one, isUnit_one, hS2, ?_, ?_⟩
  · have hdisc := semiCanonicalHamiltonian_sign_discrepancy S₁ B₂ v x
    intro heq
    rw [show H_printed = (1 / 2 : ℝ) * (v ⬝ᵥ (S₁ *ᵥ v) - x ⬝ᵥ ((-S₁ * B₂) *ᵥ x)) from rfl] at heq
    rw [heq, sub_self] at hdisc
    have hval : x ⬝ᵥ ((S₁ * B₂) *ᵥ x) = -1 := by
      simp [S₁, B₂, x, dotProduct, mulVec]
    rw [hval] at hdisc; norm_num at hdisc
  · intro heq
    have hval1 : (v ⬝ᵥ (S₁ *ᵥ v) + (1 / 2 : ℝ) * (x ⬝ᵥ ((S₁ * A₁ * S₁) *ᵥ v))) - H_printed =
        (1 / 2 : ℝ) := by
      simp [H_printed, S₁, A₁, B₂, S₂, x, v, dotProduct, mulVec]
    have hval2 : surgeryLagrangian S₁ B₁ B₂ (x, v) = -(1 / 2 : ℝ) := by
      simp [surgeryLagrangian_apply, S₁, A₁, B₁, B₂, x, v, dotProduct, mulVec]
    rw [hval1, hval2] at heq; norm_num at heq

/-! ### Dual Bateman–Bender Lagrangians (`main.tex` lines 541–549) -/

/-- Repaired symmetric-gyroscopic Lagrangian for the dual Bateman–Bender system (`main.tex`
line 543, correcting $(x\dot{y} + y\dot{x})$ to $(x\dot{y} - y\dot{x})$):
$L(x, y, \dot{x}, \dot{y}) = \frac{1}{2}(\dot{x}^2 + \dot{y}^2) -
\frac{1}{2}\gamma(x\dot{y} - y\dot{x}) - \frac{1}{2}(x^2 + y^2 + 2\lambda x y)$. -/
noncomputable def dualBenderLagrangian (γ lam : ℝ) (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * (p.2 0 ^ 2 + p.2 1 ^ 2) -
    (1 / 2 : ℝ) * γ * (p.1 0 * p.2 1 - p.1 1 * p.2 0) -
    (1 / 2 : ℝ) * (p.1 0 ^ 2 + p.1 1 ^ 2 + 2 * lam * p.1 0 * p.1 1)

theorem dualBenderLagrangian_def (γ lam : ℝ) (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    dualBenderLagrangian γ lam p = (1 / 2 : ℝ) * (p.2 0 ^ 2 + p.2 1 ^ 2) -
      (1 / 2 : ℝ) * γ * (p.1 0 * p.2 1 - p.1 1 * p.2 0) -
      (1 / 2 : ℝ) * (p.1 0 ^ 2 + p.1 1 ^ 2 + 2 * lam * p.1 0 * p.1 1) := by rfl

/-- Gauge-shifted Lagrangian for the dual Bateman–Bender system (`main.tex` line 547):
$L(x, y, \dot{x}, \dot{y}) = \frac{1}{2}(\dot{x}^2 + \dot{y}^2) -
\frac{1}{2}(x^2 + y^2) - \gamma x \dot{y} - \lambda x y$. -/
noncomputable def dualBenderLagrangianGauge (γ lam : ℝ) (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * (p.2 0 ^ 2 + p.2 1 ^ 2) - (1 / 2 : ℝ) * (p.1 0 ^ 2 + p.1 1 ^ 2) -
    γ * p.1 0 * p.2 1 - lam * p.1 0 * p.1 1

theorem dualBenderLagrangianGauge_def (γ lam : ℝ) (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    dualBenderLagrangianGauge γ lam p = (1 / 2 : ℝ) * (p.2 0 ^ 2 + p.2 1 ^ 2) -
      (1 / 2 : ℝ) * (p.1 0 ^ 2 + p.1 1 ^ 2) - γ * p.1 0 * p.2 1 - lam * p.1 0 * p.1 1 := by rfl

/-- Gauge generator $f(\mathbf{x}) = -\frac{1}{2}\gamma x y$ on position space $\mathbb{R}^2$. -/
noncomputable def dualBenderPosGaugeFn (γ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * γ * (x 0 * x 1)

/-- Phase-space lift $f(\mathbf{p}, \mathbf{x}) = -\frac{1}{2}\gamma x y$. -/
noncomputable def dualBenderGaugeFn (γ : ℝ) (ξ : PhaseSpace 2) : ℝ :=
  -(1 / 2 : ℝ) * γ * (ξ (Sum.inr 0) * ξ (Sum.inr 1))

private lemma isAlternating_dualBenderB1 (γ : ℝ) : (dualBenderB1 γ).IsAlternating := by
  rw [Matrix.isAlternating_iff_transpose_eq_neg (fun x hx ↦ by linarith)]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma isSymm_one_mul_dualBenderB2 (lam : ℝ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) * dualBenderB2 lam).IsSymm := by
  rw [one_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma semiCanonicalOmega_dualBender (γ : ℝ) :
    semiCanonicalOmega (1 : Matrix (Fin 2) (Fin 2) ℝ) (dualBenderB1 γ) =
      dualBenderSymplecticMatrix γ := by
  rw [semiCanonicalOmega_def, dualBenderSymplecticMatrix_def, one_mul, mul_one]

/-- `dualBenderLagrangian` equals `surgeryLagrangian 1 (dualBenderB1 γ) (dualBenderB2 lam)`. -/
theorem dualBenderLagrangian_eq_surgeryLagrangian (γ lam : ℝ)
    (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    dualBenderLagrangian γ lam p =
      surgeryLagrangian (1 : Matrix (Fin 2) (Fin 2) ℝ) (dualBenderB1 γ) (dualBenderB2 lam) p := by
  rw [dualBenderLagrangian_def, surgeryLagrangian_apply, one_mul, one_mul, one_mulVec]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, dualBenderB1_apply, dualBenderB2_apply]
  norm_num; ring

/-- `lagrangianFromSymplectic` evaluated at `semiCanonicalTheta 1 (dualBenderB1 γ)`,
`dualBenderSymplecticForm γ`, and `dualBenderH lam` yields `dualBenderLagrangian`
(`main.tex` lines 521, 543). -/
theorem lagrangianFromSymplectic_dualBender_symm (γ lam : ℝ) (v x : Fin 2 → ℝ) :
    (∀ ξ u w, extDeriv (semiCanonicalTheta (1 : Matrix (Fin 2) (Fin 2) ℝ) (dualBenderB1 γ))
        ξ ![u, w] = dualBenderSymplecticForm γ u w) ∧
      lagrangianFromSymplectic
          (semiCanonicalTheta (1 : Matrix (Fin 2) (Fin 2) ℝ) (dualBenderB1 γ))
          (dualBenderSymplecticForm γ) (dualBenderH lam) (phaseVec v x) =
        dualBenderLagrangian γ lam (x, v) := by
  refine ⟨fun ξ u w ↦ ?_, ?_⟩
  · rw [extDeriv_semiCanonicalTheta_apply (isAlternating_dualBenderB1 γ) isSymm_one,
      semiCanonicalOmega_dualBender, ← symplecticMatrix_dualBenderSymplecticForm,
      ← symplecticForm_apply_eq_dotProduct]
  · rw [lagrangianFromSymplectic_apply, hamiltonianVec_dualBender, dualBenderMatrix_def,
      stdEvolutionMatrix_def, fromBlocks_mulVec_phaseVec, one_mulVec, zero_mulVec, add_zero,
      semiCanonicalTheta_apply, Matrix.cons_val_zero, momentumCoord_phaseVec,
      positionCoord_phaseVec, one_mulVec, one_mul, mul_one, dualBenderH_apply,
      dualBenderLagrangian_def]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, dualBenderB1_apply, phaseVec_inl,
      phaseVec_inr, positionCoord_phaseVec]
    norm_num; ring

private lemma hasFDerivAt_dualBenderPosGaugeFn (γ : ℝ) (x : Fin 2 → ℝ) :
    HasFDerivAt (dualBenderPosGaugeFn γ)
      ((-(1 / 2 : ℝ) * γ) •
        (x 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
         x 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) x := by
  have h0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  refine ((h0.mul h1).const_mul (-(1 / 2 : ℝ) * γ)).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

open scoped ContDiff in
private lemma contDiff_dualBenderPosGaugeFn (γ : ℝ) :
    ContDiff ℝ ∞ (dualBenderPosGaugeFn γ) :=
  contDiff_const.mul ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.mul
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff)

private lemma hasFDerivAt_dualBenderGaugeFn (γ : ℝ) (ξ : PhaseSpace 2) :
    HasFDerivAt (dualBenderGaugeFn γ)
      ((-(1 / 2 : ℝ) * γ) •
        (ξ (Sum.inr 1) • ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ) (Sum.inr 0) +
         ξ (Sum.inr 0) • ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ) (Sum.inr 1))) ξ := by
  have h0 : HasFDerivAt (fun η : PhaseSpace 2 ↦ η (Sum.inr 0))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ) (Sum.inr 0)) ξ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ) (Sum.inr 0)).hasFDerivAt
  have h1 : HasFDerivAt (fun η : PhaseSpace 2 ↦ η (Sum.inr 1))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ) (Sum.inr 1)) ξ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ) (Sum.inr 1)).hasFDerivAt
  refine ((h0.mul h1).const_mul (-(1 / 2 : ℝ) * γ)).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

open scoped ContDiff in
private lemma contDiff_dualBenderGaugeFn (γ : ℝ) : ContDiff ℝ ∞ (dualBenderGaugeFn γ) :=
  contDiff_const.mul
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ) (Sum.inr 0)).contDiff.mul
     (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ) (Sum.inr 1)).contDiff)

/-- Total time-derivative relation between `dualBenderLagrangianGauge` (`main.tex` line 547) and
`dualBenderLagrangian` (`main.tex` line 543):
$L_{\mathrm{gauge}}(x, \dot{x}) = L(x, \dot{x}) + \frac{d}{dt}\left(-\frac{1}{2}\gamma x y\right)$.
-/
theorem dualBenderLagrangianGauge_eq_add_totalDeriv (γ lam : ℝ) (x v : Fin 2 → ℝ) :
    dualBenderLagrangianGauge γ lam (x, v) =
      dualBenderLagrangian γ lam (x, v) + fderiv ℝ (dualBenderPosGaugeFn γ) x v := by
  rw [(hasFDerivAt_dualBenderPosGaugeFn γ x).fderiv, dualBenderLagrangianGauge_def,
    dualBenderLagrangian_def]
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

/-- Gauge-shifted symplectic derivation (`main.tex` lines 547–549): adding $df$ for
$f = -\frac{1}{2}\gamma xy$ to `semiCanonicalTheta 1 (dualBenderB1 γ)` preserves $d\theta = \omega$
and transforms `lagrangianFromSymplectic` into `dualBenderLagrangianGauge`. -/
theorem lagrangianFromSymplectic_dualBender_gauge (γ lam : ℝ) (v x : Fin 2 → ℝ) :
    let θ₁ := semiCanonicalTheta (1 : Matrix (Fin 2) (Fin 2) ℝ) (dualBenderB1 γ)
    let df := extDeriv (fun η ↦
      ContinuousAlternatingMap.constOfIsEmpty ℝ (PhaseSpace 2) (Fin 0) (dualBenderGaugeFn γ η))
    (∀ ξ u w, extDeriv (θ₁ + df) ξ ![u, w] = dualBenderSymplecticForm γ u w) ∧
      lagrangianFromSymplectic (θ₁ + df) (dualBenderSymplecticForm γ) (dualBenderH lam)
          (phaseVec v x) =
        dualBenderLagrangianGauge γ lam (x, v) := by
  intro θ₁ df
  have hθ₁ := lagrangianFromSymplectic_dualBender_symm γ lam v x
  refine ⟨fun ξ u w ↦ ?_, ?_⟩
  · have hdiff : DifferentiableAt ℝ θ₁ ξ := by
      dsimp only [θ₁]; rw [semiCanonicalTheta_eq_clm]; exact ContinuousLinearMap.differentiableAt _
    have hf : ContDiffAt ℝ 2 (dualBenderGaugeFn γ) ξ :=
      (contDiff_dualBenderGaugeFn γ).contDiffAt.of_le (by simp)
    rw [extDeriv_add_exact hdiff hf, hθ₁.1 ξ u w]
  · rw [lagrangianFromSymplectic_add_extDeriv, hθ₁.2,
      (hasFDerivAt_dualBenderGaugeFn γ (phaseVec v x)).fderiv,
      hamiltonianVec_dualBender, dualBenderMatrix_def, stdEvolutionMatrix_def,
      fromBlocks_mulVec_phaseVec, one_mulVec, zero_mulVec, add_zero]
    simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, phaseVec_inr, dualBenderLagrangianGauge_def,
      dualBenderLagrangian_def]
    ring

/-- Euler–Lagrange equations for `dualBenderLagrangian γ lam` are equivalent to the dual
Bateman–Bender system (`main.tex` `\label{eq:new}`). -/
theorem dualBenderLagrangian_eulerLagrange_iff (γ lam : ℝ) {x x' x'' : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hx : HasDerivAt x (x' t) t) (hx' : HasDerivAt x' (x'' t) t) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ dualBenderLagrangian γ lam (x s, u)) (x' s))
        (fderiv ℝ (fun y ↦ dualBenderLagrangian γ lam (y, x' t)) (x t)) t ↔
      x'' t 0 + γ * x' t 1 + x t 0 = -lam * x t 1 ∧
        x'' t 1 - γ * x' t 0 + x t 1 = -lam * x t 0 := by
  simp_rw [dualBenderLagrangian_eq_surgeryLagrangian]
  rw [surgeryLagrangian_eulerLagrange_iff (B₁ := dualBenderB1 γ) (B₂ := dualBenderB2 lam)
      (A₁ := dualBenderB1 γ) (S₁ := 1) (mul_one _).symm (isAlternating_dualBenderB1 γ) isSymm_one
      isUnit_one (isSymm_one_mul_dualBenderB2 lam) hx hx']
  simp only [funext_iff, Fin.forall_fin_two, Pi.add_apply, mulVec_apply_eq_sum, Fin.sum_univ_two,
    dualBenderB1_apply, dualBenderB2_apply]
  norm_num
  constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith

/-- Euler–Lagrange equations for `dualBenderLagrangianGauge γ lam` (`main.tex` line 547) are
equivalent to the dual Bateman–Bender system (`main.tex` `\label{eq:new}`). -/
theorem dualBenderLagrangianGauge_eulerLagrange_iff (γ lam : ℝ)
    {x x' x'' : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hx : HasDerivAt x (x' t) t) (hx' : HasDerivAt x' (x'' t) t) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ dualBenderLagrangianGauge γ lam (x s, u)) (x' s))
        (fderiv ℝ (fun y ↦ dualBenderLagrangianGauge γ lam (y, x' t)) (x t)) t ↔
      x'' t 0 + γ * x' t 1 + x t 0 = -lam * x t 1 ∧
        x'' t 1 - γ * x' t 0 + x t 1 = -lam * x t 0 := by
  have hfn (y v : Fin 2 → ℝ) : dualBenderLagrangianGauge γ lam (y, v) =
      dualBenderLagrangian γ lam (y, v) + fderiv ℝ (dualBenderPosGaugeFn γ) y v :=
    dualBenderLagrangianGauge_eq_add_totalDeriv γ lam y v
  simp_rw [hfn]
  have hL_vel : ∀ᶠ s in 𝓝 t,
      DifferentiableAt ℝ (fun u ↦ dualBenderLagrangian γ lam (x s, u)) (x' s) :=
    Filter.Eventually.of_forall fun s ↦ by
      simp_rw [dualBenderLagrangian_eq_surgeryLagrangian]
      exact (hasFDerivAt_surgeryLagrangian_vel isSymm_one (x s) (x' s)).differentiableAt
  have hL_pos : DifferentiableAt ℝ (fun y ↦ dualBenderLagrangian γ lam (y, x' t)) (x t) := by
    simp_rw [dualBenderLagrangian_eq_surgeryLagrangian]
    exact (hasFDerivAt_surgeryLagrangian_pos (isSymm_one_mul_dualBenderB2 lam)
      (x t) (x' t)).differentiableAt
  have hf : ContDiffAt ℝ 2 (dualBenderPosGaugeFn γ) (x t) :=
    (contDiff_dualBenderPosGaugeFn γ).contDiffAt.of_le (by simp)
  rw [eulerLagrange_add_totalDeriv_iff (dualBenderLagrangian γ lam) (dualBenderPosGaugeFn γ)
      hf hx hL_vel hL_pos, dualBenderLagrangian_eulerLagrange_iff γ lam hx hx']

/-- Literal printed Lagrangian of `main.tex` line 543 (with `+ y\dot{x}` instead of `- y\dot{x}`):
$\frac{1}{2}(\dot{x}^2 + \dot{y}^2) - \frac{1}{2}\gamma(x\dot{y} + y\dot{x}) -
\frac{1}{2}(x^2 + y^2 + 2\lambda x y)$. -/
noncomputable def dualBenderLagrangianPrinted (γ lam : ℝ)
    (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * (p.2 0 ^ 2 + p.2 1 ^ 2) -
    (1 / 2 : ℝ) * γ * (p.1 0 * p.2 1 + p.1 1 * p.2 0) -
    (1 / 2 : ℝ) * (p.1 0 ^ 2 + p.1 1 ^ 2 + 2 * lam * p.1 0 * p.1 1)

private lemma dualBenderLagrangianPrinted_eq_add_totalDeriv (γ lam : ℝ) (x v : Fin 2 → ℝ) :
    dualBenderLagrangianPrinted γ lam (x, v) =
      surgeryLagrangian (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (dualBenderB2 lam) (x, v) +
        fderiv ℝ (dualBenderPosGaugeFn γ) x v := by
  rw [(hasFDerivAt_dualBenderPosGaugeFn γ x).fderiv, dualBenderLagrangianPrinted,
    surgeryLagrangian_apply, one_mulVec, mul_zero, zero_mulVec, dotProduct_zero, add_zero, one_mul]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, dualBenderB2_apply, FunLike.coe_smul,
    FunLike.coe_add, Pi.smul_apply, Pi.add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  norm_num; ring

/-- The Euler–Lagrange equations of `dualBenderLagrangianPrinted γ lam` drop $\gamma$ identically
and reduce to $\ddot{x} + x = -\lambda y$, $\ddot{y} + y = -\lambda x$. -/
theorem dualBenderLagrangianPrinted_eulerLagrange_iff (γ lam : ℝ)
    {x x' x'' : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hx : HasDerivAt x (x' t) t) (hx' : HasDerivAt x' (x'' t) t) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ dualBenderLagrangianPrinted γ lam (x s, u)) (x' s))
        (fderiv ℝ (fun y ↦ dualBenderLagrangianPrinted γ lam (y, x' t)) (x t)) t ↔
      x'' t 0 + x t 0 = -lam * x t 1 ∧ x'' t 1 + x t 1 = -lam * x t 0 := by
  have hfn (y v : Fin 2 → ℝ) : dualBenderLagrangianPrinted γ lam (y, v) =
      surgeryLagrangian (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (dualBenderB2 lam) (y, v) +
        fderiv ℝ (dualBenderPosGaugeFn γ) y v :=
    dualBenderLagrangianPrinted_eq_add_totalDeriv γ lam y v
  simp_rw [hfn]
  have hL_vel : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ
      (fun u ↦ surgeryLagrangian (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (dualBenderB2 lam) (x s, u))
      (x' s) :=
    Filter.Eventually.of_forall fun s ↦
      (hasFDerivAt_surgeryLagrangian_vel isSymm_one (x s) (x' s)).differentiableAt
  have hL_pos : DifferentiableAt ℝ
      (fun y ↦ surgeryLagrangian (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (dualBenderB2 lam) (y, x' t))
      (x t) :=
    (hasFDerivAt_surgeryLagrangian_pos (isSymm_one_mul_dualBenderB2 lam)
      (x t) (x' t)).differentiableAt
  have hf : ContDiffAt ℝ 2 (dualBenderPosGaugeFn γ) (x t) :=
    (contDiff_dualBenderPosGaugeFn γ).contDiffAt.of_le (by simp)
  have hAlt0 : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsAlternating := by
    rw [Matrix.isAlternating_iff_transpose_eq_neg (fun z hz ↦ by linarith)]; simp
  rw [eulerLagrange_add_totalDeriv_iff _ (dualBenderPosGaugeFn γ) hf hx hL_vel hL_pos,
    surgeryLagrangian_eulerLagrange_iff (B₁ := 0) (B₂ := dualBenderB2 lam) (A₁ := 0) (S₁ := 1)
      (zero_mul _).symm hAlt0 isSymm_one isUnit_one (isSymm_one_mul_dualBenderB2 lam) hx hx']
  simp only [funext_iff, Fin.forall_fin_two, zero_mulVec, zero_add, mulVec_apply_eq_sum,
    Fin.sum_univ_two, dualBenderB2_apply]
  norm_num
  constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith

/-- Counterexample to the printed `+` sign in `main.tex` line 543: for $\gamma = 1, \lambda = 0$,
the trajectory $(x(t), y(t)) = (0, \sin t)$ solves the Euler–Lagrange equations of
`dualBenderLagrangianPrinted 1 0` for all $t \in \mathbb{R}$, yet fails
`SatisfiesSecondOrderMotion (dualBenderB1 1) (dualBenderB2 0) x`. -/
theorem dualBenderLagrangianPrinted_counterexample :
    let x : ℝ → Fin 2 → ℝ := fun t ↦ ![0, Real.sin t]
    let x' : ℝ → Fin 2 → ℝ := fun t ↦ ![0, Real.cos t]
    let x'' : ℝ → Fin 2 → ℝ := fun t ↦ ![0, -Real.sin t]
    (∀ t, HasDerivAt x (x' t) t) ∧ (∀ t, HasDerivAt x' (x'' t) t) ∧
      (∀ t, HasDerivAt
          (fun s ↦ fderiv ℝ (fun u ↦ dualBenderLagrangianPrinted 1 0 (x s, u)) (x' s))
          (fderiv ℝ (fun y ↦ dualBenderLagrangianPrinted 1 0 (y, x' t)) (x t)) t) ∧
      ¬ SatisfiesSecondOrderMotion (dualBenderB1 1) (dualBenderB2 0) x := by
  intro x x' x''
  have hx : ∀ t, HasDerivAt x (x' t) t := fun t ↦ by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [x, x'] using hasDerivAt_const t (0 : ℝ)
    · simpa [x, x'] using Real.hasDerivAt_sin t
  have hx' : ∀ t, HasDerivAt x' (x'' t) t := fun t ↦ by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [x', x''] using hasDerivAt_const t (0 : ℝ)
    · simpa [x', x''] using Real.hasDerivAt_cos t
  refine ⟨hx, hx', fun t ↦ ?_, fun hsat ↦ ?_⟩
  · rw [dualBenderLagrangianPrinted_eulerLagrange_iff 1 0 (hx t) (hx' t)]
    simp [x, x'']
  · obtain ⟨y', y'', hy, hy', hode⟩ := (satisfiesSecondOrderMotion_dualBender_iff 1 0 x).mp hsat
    have hy'_eq : y' 0 = x' 0 := (hy 0).unique (hx 0)
    have hy''_eq : y'' 0 = x'' 0 := by
      have hfun : y' = x' := funext fun s ↦ (hy s).unique (hx s)
      rw [hfun] at hy'; exact (hy' 0).unique (hx' 0)
    have h0 := (hode 0).1
    rw [hy''_eq, hy'_eq] at h0
    simp [x, x', x''] at h0

end Papers.arxiv_2406_10925
