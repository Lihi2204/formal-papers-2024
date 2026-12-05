module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. C. García-Naranjo, R. Ortega, A. J.
   Ureña, "Invariant measures as obstructions to attractors in dynamical systems and their role
   in nonholonomic mechanics", arXiv:2404.14156, https://arxiv.org/abs/2404.14156, DOI:
   https://doi.org/10.1134/s156035472456003x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.Analysis.ODE.GlobalSolution
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.ODE.InitialCondition

/-!
# Generalized Suslov Carrier-Rotor Nonholonomic System

This module formalizes Sections 3.1–3.3 of García-Naranjo, Ortega, and Ureña
(`arXiv:2404.14156`): the carrier-rotor rigid body parameters and inertia matrices, the
Euler–Poincaré–Suslov equations and their reduction to the 3-dimensional quadratic ODE
`\eqref{eq:motionB}`, the reconstruction equations on $\mathrm{SO}(3) \times S^1$, conservation of
energy, the complete smooth global flow with its scaling and time-reversibility symmetries, and
the classification of equilibria on constant-energy ellipsoids.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2404_14156.CarrierRotorBody`: physical parameters $(I_1, I_2, I_3, K_1, K_3,
  a_1, a_2)$ satisfying $0 < I_3 < I_2 < I_1$, $0 \le K_1$, and $0 < K_3$.
* `Papers.arxiv_2404_14156.CarrierRotorBody.matrixKa` and
  `Papers.arxiv_2404_14156.CarrierRotorBody.matrixBa`: the reduced inertia and gyroscopic
  matrices $\mathbb{K}_a$ and $\mathbb{B}_a$, together with `det_matrixKa_pos`,
  `dotProduct_matrixKa_ge`, and the explicit inverse `matrixKaInv`.
* `Papers.arxiv_2404_14156.SolvesEPS`, `Papers.arxiv_2404_14156.eps_a3_zero_conservation`,
  and `Papers.arxiv_2404_14156.eps_reduction_to_motionB`: the Euler–Poincaré–Suslov equations,
  conservation of rotor axial momentum when $a_3 = 0$, and reduction to `\eqref{eq:motionB}`
  when $a = (a_1, a_2, 1)$.
* `Papers.arxiv_2404_14156.SolvesReconstruction`: kinematical reconstruction equations
  `\eqref{eq:reconst}` on $\mathrm{SO}(3) \times S^1$.
* `Papers.arxiv_2404_14156.suslovField`, `Papers.arxiv_2404_14156.suslovEnergy`, and
  `Papers.arxiv_2404_14156.suslovFlow`: the reduced vector field, conserved kinetic energy,
  compact energy ellipsoids $\mathcal{E}_\eta$, complete $C^\infty$ global flow, time-scaling
  symmetry, and time-reversibility.
* `Papers.arxiv_2404_14156.suslovField_eq_zero_iff` and
  `Papers.arxiv_2404_14156.energyEllipsoid_inter_equilibria`: complete classification of
  equilibria into three eigenlines $V_1, V_2, V_3$ and six points $\pm v_i$ on $\mathcal{E}_\eta$.
-/

public section

namespace Papers.arxiv_2404_14156

open Matrix
open scoped Topology NNReal

/-! ### Section 3.1: Carrier-rotor parameters and inertia matrices -/

/-- Physical parameters of the carrier-rotor rigid body system (`\eqref{eq:mom-inertia}` and
Section 3.1): principal moments of inertia $0 < I_3 < I_2 < I_1$ of the carrier, principal
moments $K_1 \ge 0, K_3 > 0$ of the symmetric rotor aligned with the third axis, and the
normalized vector of forbidden rotations $a = (a_1, a_2, 1)$. -/
@[ext]
structure CarrierRotorBody where
  /-- First principal moment of inertia of the carrier. -/
  I₁ : ℝ
  /-- Second principal moment of inertia of the carrier. -/
  I₂ : ℝ
  /-- Third principal moment of inertia of the carrier. -/
  I₃ : ℝ
  /-- Transverse principal moment of inertia of the rotor. -/
  K₁ : ℝ
  /-- Axial principal moment of inertia of the rotor. -/
  K₃ : ℝ
  /-- First component of the normalized forbidden rotation vector $a = (a_1, a_2, 1)$. -/
  a₁ : ℝ
  /-- Second component of the normalized forbidden rotation vector $a = (a_1, a_2, 1)$. -/
  a₂ : ℝ
  /-- Positivity of the smallest principal moment $I_3 > 0$. -/
  hI₃ : 0 < I₃
  /-- Strict ordering $I_3 < I_2$. -/
  hI₃₂ : I₃ < I₂
  /-- Strict ordering $I_2 < I_1$. -/
  hI₂₁ : I₂ < I₁
  /-- Nonnegativity of the transverse rotor inertia $K_1 \ge 0$. -/
  hK₁ : 0 ≤ K₁
  /-- Positivity of the axial rotor inertia $K_3 > 0$. -/
  hK₃ : 0 < K₃

namespace CarrierRotorBody

/-- Intended-domain witness with $a_1 = 1, a_2 = 0$. -/
def sample : CarrierRotorBody where
  I₁ := 3; I₂ := 2; I₃ := 1; K₁ := 1; K₃ := 1; a₁ := 1; a₂ := 0
  hI₃ := (zero_lt_one : (0 : ℝ) < 1)
  hI₃₂ := (one_lt_two : (1 : ℝ) < 2)
  hI₂₁ := by linarith [(one_lt_two : (1 : ℝ) < 2)]
  hK₁ := (zero_le_one : (0 : ℝ) ≤ 1)
  hK₃ := (zero_lt_one : (0 : ℝ) < 1)

/-- Intended-domain witness with both $a_1 \ne 0$ and $a_2 \ne 0$. -/
def sampleNonzero : CarrierRotorBody where
  I₁ := 3; I₂ := 2; I₃ := 1; K₁ := 1; K₃ := 1; a₁ := 1; a₂ := 1
  hI₃ := (zero_lt_one : (0 : ℝ) < 1)
  hI₃₂ := (one_lt_two : (1 : ℝ) < 2)
  hI₂₁ := by linarith [(one_lt_two : (1 : ℝ) < 2)]
  hK₁ := (zero_le_one : (0 : ℝ) ≤ 1)
  hK₃ := (zero_lt_one : (0 : ℝ) < 1)

/-- Effective first principal moment $\lambda_1 = I_1 + K_1$. -/
def «λ₁» (p : CarrierRotorBody) : ℝ := p.I₁ + p.K₁

/-- Effective second principal moment $\lambda_2 = I_2 + K_1$. -/
def «λ₂» (p : CarrierRotorBody) : ℝ := p.I₂ + p.K₁

/-- Effective third principal moment $\lambda_3 = I_3$. -/
def «λ₃» (p : CarrierRotorBody) : ℝ := p.I₃

theorem «λ₃_pos» (p : CarrierRotorBody) : 0 < p.«λ₃» := p.hI₃

theorem «λ₃_lt_λ₂» (p : CarrierRotorBody) : p.«λ₃» < p.«λ₂» := by
  unfold «λ₃» «λ₂»; linarith [p.hI₃₂, p.hK₁]

theorem «λ₂_lt_λ₁» (p : CarrierRotorBody) : p.«λ₂» < p.«λ₁» := by
  unfold «λ₂» «λ₁»; linarith [p.hI₂₁]

theorem «λ₂_pos» (p : CarrierRotorBody) : 0 < p.«λ₂» :=
  p.«λ₃_pos».trans p.«λ₃_lt_λ₂»

theorem «λ₁_pos» (p : CarrierRotorBody) : 0 < p.«λ₁» :=
  p.«λ₂_pos».trans p.«λ₂_lt_λ₁»

/-- Normalized vector of forbidden rotations $a = (a_1, a_2, 1)$. -/
def forbiddenVec (p : CarrierRotorBody) : Fin 3 → ℝ := ![p.a₁, p.a₂, 1]

/-- Principal inertia tensor $\mathbb{I}_0 = \mathrm{diag}(I_1, I_2, I_3)$ of the carrier. -/
def inertiaCarrier (p : CarrierRotorBody) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![p.I₁, p.I₂, p.I₃]

/-- Principal inertia tensor $\mathbb{I}_r = \mathrm{diag}(K_1, K_1, K_3)$ of the rotor. -/
def inertiaRotor (p : CarrierRotorBody) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![p.K₁, p.K₁, p.K₃]

/-- Modified inertia tensor $\tilde{\mathbb{I}} = \mathrm{diag}(\lambda_1, \lambda_2, \lambda_3)$
(`\eqref{eq:mat-def}`). -/
def inertiaTilde (p : CarrierRotorBody) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![p.«λ₁», p.«λ₂», p.«λ₃»]

/-- Symmetric positive-definite reduced inertia matrix $\mathbb{K}_a$ (`\eqref{eq:mat-def}`). -/
def matrixKa (p : CarrierRotorBody) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![p.«λ₁» + p.a₁ ^ 2 * p.K₃, p.a₁ * p.a₂ * p.K₃, 0;
     p.a₁ * p.a₂ * p.K₃, p.«λ₂» + p.a₂ ^ 2 * p.K₃, 0;
     0, 0, p.«λ₃»]

theorem matrixKa_def (p : CarrierRotorBody) :
    p.matrixKa =
      !![p.«λ₁» + p.a₁ ^ 2 * p.K₃, p.a₁ * p.a₂ * p.K₃, 0;
         p.a₁ * p.a₂ * p.K₃, p.«λ₂» + p.a₂ ^ 2 * p.K₃, 0;
         0, 0, p.«λ₃»] := by
  simp [matrixKa]

/-- Gyroscopic matrix $\mathbb{B}_a$ (`\eqref{eq:mat-def}`). -/
def matrixBa (p : CarrierRotorBody) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![p.«λ₁», 0, 0;
     0, p.«λ₂», 0;
     -p.a₁ * p.K₃, -p.a₂ * p.K₃, p.«λ₃»]

theorem matrixBa_def (p : CarrierRotorBody) :
    p.matrixBa =
      !![p.«λ₁», 0, 0;
         0, p.«λ₂», 0;
         -p.a₁ * p.K₃, -p.a₂ * p.K₃, p.«λ₃»] := by
  simp [matrixBa]

end CarrierRotorBody

/-- Third standard basis vector $E_3 = (0, 0, 1)$ aligned with the rotor symmetry axis. -/
def unitE₃ : Fin 3 → ℝ := ![0, 0, 1]

/-- Rank-one outer product $b \otimes c = b c^T$ on $\mathbb{R}^3$. -/
def outerProd (b c : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ b i * c j

namespace CarrierRotorBody

theorem inertiaTilde_eq (p : CarrierRotorBody) :
    p.inertiaTilde = p.inertiaCarrier + p.inertiaRotor - p.K₃ • outerProd unitE₃ unitE₃ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [inertiaTilde, inertiaCarrier, inertiaRotor, outerProd, unitE₃, «λ₁», «λ₂», «λ₃»]

theorem matrixKa_eq (p : CarrierRotorBody) :
    p.matrixKa = p.inertiaTilde +
      p.K₃ • outerProd (unitE₃ - p.forbiddenVec) (unitE₃ - p.forbiddenVec) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matrixKa, inertiaTilde, outerProd, unitE₃, forbiddenVec] <;> ring

theorem matrixBa_eq (p : CarrierRotorBody) :
    p.matrixBa = p.inertiaTilde + p.K₃ • outerProd unitE₃ (unitE₃ - p.forbiddenVec) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matrixBa, inertiaTilde, outerProd, unitE₃, forbiddenVec] <;> ring

theorem det_matrixKa (p : CarrierRotorBody) :
    p.matrixKa.det =
      p.«λ₃» * (p.«λ₁» * p.«λ₂» + p.K₃ * (p.a₁ ^ 2 * p.«λ₂» + p.a₂ ^ 2 * p.«λ₁»)) := by
  simp [matrixKa, Matrix.det_fin_three]; ring

private theorem denom_ka_pos (p : CarrierRotorBody) :
    0 < p.«λ₁» * p.«λ₂» + p.K₃ * (p.a₁ ^ 2 * p.«λ₂» + p.a₂ ^ 2 * p.«λ₁») := by
  have h1 : 0 < p.«λ₁» * p.«λ₂» := mul_pos p.«λ₁_pos» p.«λ₂_pos»
  have h2 : 0 ≤ p.K₃ * (p.a₁ ^ 2 * p.«λ₂» + p.a₂ ^ 2 * p.«λ₁») := mul_nonneg p.hK₃.le
    (add_nonneg (mul_nonneg (sq_nonneg _) p.«λ₂_pos».le) (mul_nonneg (sq_nonneg _) p.«λ₁_pos».le))
  linarith

theorem det_matrixKa_pos (p : CarrierRotorBody) : 0 < p.matrixKa.det := by
  rw [det_matrixKa]; exact mul_pos p.«λ₃_pos» p.denom_ka_pos

theorem matrixKa_transpose (p : CarrierRotorBody) : p.matrixKa.transpose = p.matrixKa := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matrixKa]

theorem dotProduct_matrixKa_eq (p : CarrierRotorBody) (Ω : Fin 3 → ℝ) :
    dotProduct (p.matrixKa.mulVec Ω) Ω =
      p.«λ₁» * (Ω 0) ^ 2 + p.«λ₂» * (Ω 1) ^ 2 + p.«λ₃» * (Ω 2) ^ 2 +
        p.K₃ * (p.a₁ * Ω 0 + p.a₂ * Ω 1) ^ 2 := by
  simp [matrixKa, dotProduct, mulVec, Fin.sum_univ_three]; ring

theorem dotProduct_matrixKa_ge (p : CarrierRotorBody) (Ω : Fin 3 → ℝ) :
    dotProduct (p.matrixKa.mulVec Ω) Ω ≥ p.«λ₃» * ∑ i, (Ω i) ^ 2 := by
  rw [dotProduct_matrixKa_eq, Fin.sum_univ_three]
  have h0 : p.«λ₃» * (Ω 0) ^ 2 ≤ p.«λ₁» * (Ω 0) ^ 2 :=
    mul_le_mul_of_nonneg_right (p.«λ₃_lt_λ₂».trans p.«λ₂_lt_λ₁»).le (sq_nonneg _)
  have h1 : p.«λ₃» * (Ω 1) ^ 2 ≤ p.«λ₂» * (Ω 1) ^ 2 :=
    mul_le_mul_of_nonneg_right p.«λ₃_lt_λ₂».le (sq_nonneg _)
  have hk : 0 ≤ p.K₃ * (p.a₁ * Ω 0 + p.a₂ * Ω 1) ^ 2 := mul_nonneg p.hK₃.le (sq_nonneg _)
  linarith

/-- Explicit inverse $\mathbb{K}_a^{-1}$ of the reduced inertia matrix. -/
noncomputable def matrixKaInv (p : CarrierRotorBody) : Matrix (Fin 3) (Fin 3) ℝ :=
  let D := p.«λ₁» * p.«λ₂» + p.K₃ * (p.a₁ ^ 2 * p.«λ₂» + p.a₂ ^ 2 * p.«λ₁»)
  !![(p.«λ₂» + p.a₂ ^ 2 * p.K₃) / D, -(p.a₁ * p.a₂ * p.K₃) / D, 0;
     -(p.a₁ * p.a₂ * p.K₃) / D, (p.«λ₁» + p.a₁ ^ 2 * p.K₃) / D, 0;
     0, 0, 1 / p.«λ₃»]

theorem matrixKaInv_def (p : CarrierRotorBody) :
    p.matrixKaInv =
      let D := p.«λ₁» * p.«λ₂» + p.K₃ * (p.a₁ ^ 2 * p.«λ₂» + p.a₂ ^ 2 * p.«λ₁»)
      !![(p.«λ₂» + p.a₂ ^ 2 * p.K₃) / D, -(p.a₁ * p.a₂ * p.K₃) / D, 0;
         -(p.a₁ * p.a₂ * p.K₃) / D, (p.«λ₁» + p.a₁ ^ 2 * p.K₃) / D, 0;
         0, 0, 1 / p.«λ₃»] := by
  simp [matrixKaInv]

theorem matrixKaInv_mul (p : CarrierRotorBody) : p.matrixKaInv * p.matrixKa = 1 := by
  have hD := p.denom_ka_pos.ne'; have h3 := p.«λ₃_pos».ne'
  ext i j; fin_cases i <;> fin_cases j
  · simp [matrixKaInv, matrixKa, Matrix.mul_apply, Fin.sum_univ_three,
      div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hD]; ring
  · simp [matrixKaInv, matrixKa, Matrix.mul_apply, Fin.sum_univ_three]; field_simp [hD]; ring
  · simp [matrixKaInv, matrixKa, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [matrixKaInv, matrixKa, Matrix.mul_apply, Fin.sum_univ_three]; field_simp [hD]; ring
  · simp [matrixKaInv, matrixKa, Matrix.mul_apply, Fin.sum_univ_three]; field_simp [hD]; ring
  · simp [matrixKaInv, matrixKa, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [matrixKaInv, matrixKa, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [matrixKaInv, matrixKa, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [matrixKaInv, matrixKa, Matrix.mul_apply, Fin.sum_univ_three, inv_mul_cancel₀ h3]

theorem matrixKaInv_transpose (p : CarrierRotorBody) :
    p.matrixKaInv.transpose = p.matrixKaInv := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matrixKaInv]

theorem mul_matrixKaInv (p : CarrierRotorBody) : p.matrixKa * p.matrixKaInv = 1 := by
  rw [← p.matrixKa_transpose, ← p.matrixKaInv_transpose, ← Matrix.transpose_mul,
    p.matrixKaInv_mul, Matrix.transpose_one]

theorem matrixKaInv_mulVec_matrixKa (p : CarrierRotorBody) (v : Fin 3 → ℝ) :
    p.matrixKaInv.mulVec (p.matrixKa.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, p.matrixKaInv_mul, Matrix.one_mulVec]

theorem matrixKa_mulVec_matrixKaInv (p : CarrierRotorBody) (v : Fin 3 → ℝ) :
    p.matrixKa.mulVec (p.matrixKaInv.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, p.mul_matrixKaInv, Matrix.one_mulVec]

end CarrierRotorBody

private theorem hasDerivAt_eval {f : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {t : ℝ}
    (hf : HasDerivAt f v t) (i : Fin 3) : HasDerivAt (fun s ↦ f s i) (v i) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hf

private theorem hasDerivAt_pi3 {f : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {t : ℝ}
    (hf : ∀ i : Fin 3, HasDerivAt (fun s ↦ f s i) (v i) t) : HasDerivAt f v t := by
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin 3, Pi.single i (f s i))
      (∑ i : Fin 3, Pi.single i (v i)) t :=
    HasDerivAt.fun_sum fun i _ ↦
      (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
        t (hf i)
  have hfun : (fun s ↦ ∑ i : Fin 3, Pi.single i (f s i)) = f := by
    ext s i; simp
  have hv : (∑ i : Fin 3, Pi.single i (v i)) = v := by
    ext i; simp
  rwa [hfun, hv] at hsum

/-! ### Section 3.2: Euler–Poincaré–Suslov equations and reconstruction -/

/-- Kinetic energy Lagrangian $L(\Omega, \dot\theta) = \frac{1}{2}\langle \mathbb{I}_0 \Omega,
\Omega \rangle + \frac{1}{2}\langle \mathbb{I}_r(\Omega + \dot\theta E_3),
\Omega + \dot\theta E_3 \rangle$. -/
noncomputable def suslovLagrangian (p : CarrierRotorBody) (Ω : Fin 3 → ℝ) (dθ : ℝ) : ℝ :=
  (1 / 2) * dotProduct (p.inertiaCarrier.mulVec Ω) Ω +
    (1 / 2) * dotProduct (p.inertiaRotor.mulVec (Ω + dθ • unitE₃)) (Ω + dθ • unitE₃)

/-- Nonholonomic Suslov constraint $\langle a, \Omega + \dot\theta E_3 \rangle = 0$
(`\eqref{eq:const}`). -/
def suslovConstraint (a Ω : Fin 3 → ℝ) (dθ : ℝ) : Prop :=
  dotProduct a (Ω + dθ • unitE₃) = 0

/-- Partial derivative $\partial L / \partial \Omega = (\mathbb{I}_0 + \mathbb{I}_r)\Omega +
K_3 \dot\theta E_3$. -/
def suslovMomentumΩ (p : CarrierRotorBody) (Ω : Fin 3 → ℝ) (dθ : ℝ) : Fin 3 → ℝ :=
  (p.inertiaCarrier + p.inertiaRotor).mulVec Ω + (p.K₃ * dθ) • unitE₃

/-- Partial derivative $\partial L / \partial \dot\theta = K_3(\dot\theta + \Omega_3)$. -/
def suslovMomentumθ (p : CarrierRotorBody) (Ω : Fin 3 → ℝ) (dθ : ℝ) : ℝ :=
  p.K₃ * (dθ + Ω 2)

theorem hasDerivAt_suslovLagrangian_dθ (p : CarrierRotorBody) (Ω : Fin 3 → ℝ) (dθ : ℝ) :
    HasDerivAt (fun r ↦ suslovLagrangian p Ω r) (suslovMomentumθ p Ω dθ) dθ := by
  have hpoly : (fun r ↦ suslovLagrangian p Ω r) = fun r ↦
      (1 / 2) * (p.I₁ * Ω 0 ^ 2 + p.I₂ * Ω 1 ^ 2 + p.I₃ * Ω 2 ^ 2 +
        p.K₁ * Ω 0 ^ 2 + p.K₁ * Ω 1 ^ 2 + p.K₃ * (Ω 2 + r) ^ 2) := by
    ext r
    simp [suslovLagrangian, CarrierRotorBody.inertiaCarrier, CarrierRotorBody.inertiaRotor,
      unitE₃, dotProduct, mulVec, Fin.sum_univ_three]; ring
  rw [hpoly]
  have hlin : HasDerivAt (fun r ↦ Ω 2 + r) (0 + 1) dθ :=
    (hasDerivAt_const dθ (Ω 2)).add (hasDerivAt_id dθ)
  have hsq : HasDerivAt (fun r ↦ (Ω 2 + r) ^ 2) (2 * (Ω 2 + dθ) ^ 1 * (0 + 1)) dθ :=
    hlin.pow 2
  have hterm : HasDerivAt (fun r ↦ p.K₃ * (Ω 2 + r) ^ 2)
      (p.K₃ * (2 * (Ω 2 + dθ) ^ 1 * (0 + 1))) dθ := hsq.const_mul p.K₃
  have hsum := hterm.const_add
    (p.I₁ * Ω 0 ^ 2 + p.I₂ * Ω 1 ^ 2 + p.I₃ * Ω 2 ^ 2 + p.K₁ * Ω 0 ^ 2 + p.K₁ * Ω 1 ^ 2)
  refine (hsum.const_mul (1 / 2)).congr_deriv ?_
  simp [suslovMomentumθ]; ring

theorem hasDerivAt_suslovLagrangian_dir (p : CarrierRotorBody) (Ω δΩ : Fin 3 → ℝ) (dθ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ suslovLagrangian p (Ω + s • δΩ) dθ)
      (dotProduct (suslovMomentumΩ p Ω dθ) δΩ) (0 : ℝ) := by
  have h0 : HasDerivAt (fun s : ℝ ↦ Ω 0 + s * δΩ 0) (0 + 1 * δΩ 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (Ω 0)).add ((hasDerivAt_id (0 : ℝ)).mul_const (δΩ 0))
  have h1 : HasDerivAt (fun s : ℝ ↦ Ω 1 + s * δΩ 1) (0 + 1 * δΩ 1) 0 :=
    (hasDerivAt_const (0 : ℝ) (Ω 1)).add ((hasDerivAt_id (0 : ℝ)).mul_const (δΩ 1))
  have h2 : HasDerivAt (fun s : ℝ ↦ Ω 2 + s * δΩ 2) (0 + 1 * δΩ 2) 0 :=
    (hasDerivAt_const (0 : ℝ) (Ω 2)).add ((hasDerivAt_id (0 : ℝ)).mul_const (δΩ 2))
  have h2θ : HasDerivAt (fun s : ℝ ↦ Ω 2 + s * δΩ 2 + dθ) ((0 + 1 * δΩ 2) + 0) 0 :=
    h2.add (hasDerivAt_const (0 : ℝ) dθ)
  have hall := (((((h0.pow 2).const_mul p.I₁).add ((h1.pow 2).const_mul p.I₂)).add
    ((h2.pow 2).const_mul p.I₃)).add ((h0.pow 2).const_mul p.K₁)).add
    (((h1.pow 2).const_mul p.K₁).add ((h2θ.pow 2).const_mul p.K₃)) |>.const_mul (1 / 2)
  have hall' : HasDerivAt (fun s : ℝ ↦ suslovLagrangian p (Ω + s • δΩ) dθ)
      ((1 / 2) * (p.I₁ * (2 * (Ω 0 + 0 * δΩ 0) ^ 1 * (0 + 1 * δΩ 0)) +
        p.I₂ * (2 * (Ω 1 + 0 * δΩ 1) ^ 1 * (0 + 1 * δΩ 1)) +
        p.I₃ * (2 * (Ω 2 + 0 * δΩ 2) ^ 1 * (0 + 1 * δΩ 2)) +
        p.K₁ * (2 * (Ω 0 + 0 * δΩ 0) ^ 1 * (0 + 1 * δΩ 0)) +
        (p.K₁ * (2 * (Ω 1 + 0 * δΩ 1) ^ 1 * (0 + 1 * δΩ 1)) +
          p.K₃ * (2 * (Ω 2 + 0 * δΩ 2 + dθ) ^ 1 * ((0 + 1 * δΩ 2) + 0))))) 0 := by
    refine hall.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
    simp [suslovLagrangian, CarrierRotorBody.inertiaCarrier, CarrierRotorBody.inertiaRotor,
      unitE₃, dotProduct, mulVec, Fin.sum_univ_three]; ring
  refine hall'.congr_deriv ?_
  simp [suslovMomentumΩ, CarrierRotorBody.inertiaCarrier, CarrierRotorBody.inertiaRotor,
    unitE₃, dotProduct, mulVec, Fin.sum_univ_three]; ring

/-- The Euler–Poincaré–Suslov equations `\eqref{eq:EPS1}` together with the nonholonomic
constraint `\eqref{eq:const}` for an arbitrary constraint vector $a \in \mathbb{R}^3$. -/
def SolvesEPS (p : CarrierRotorBody) (a : Fin 3 → ℝ)
    (Ω : ℝ → Fin 3 → ℝ) (dθ : ℝ → ℝ) (ζ : ℝ → ℝ) : Prop :=
  (∀ t, suslovConstraint a (Ω t) (dθ t)) ∧
  (∀ t, HasDerivAt (fun s ↦ suslovMomentumΩ p (Ω s) (dθ s))
    (crossProduct (suslovMomentumΩ p (Ω t) (dθ t)) (Ω t) + ζ t • a) t) ∧
  (∀ t, HasDerivAt (fun s ↦ suslovMomentumθ p (Ω s) (dθ s)) (ζ t * a 2) t)

/-- When $a_3 = 0$ (the forbidden rotation vector is perpendicular to the rotor axis), the
second Euler–Poincaré–Suslov equation becomes a conservation law: $K_3(\dot\theta + \Omega_3)$
is constant along any EPS solution (lines 483–486). -/
theorem eps_a3_zero_conservation {p : CarrierRotorBody} {a : Fin 3 → ℝ} (ha3 : a 2 = 0)
    {Ω : ℝ → Fin 3 → ℝ} {dθ ζ : ℝ → ℝ} (hEPS : SolvesEPS p a Ω dθ ζ) (t : ℝ) :
    p.K₃ * (dθ t + Ω t 2) = p.K₃ * (dθ 0 + Ω 0 2) := by
  have hderiv : ∀ s, HasDerivAt (fun r ↦ suslovMomentumθ p (Ω r) (dθ r)) 0 s := fun s ↦ by
    simpa [ha3] using hEPS.2.2 s
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- Differentiation of the constraint `\eqref{eq:const}` yields `\eqref{eq:lambda-aux1}`:
$\ddot\theta + \langle a, \dot\Omega \rangle = 0$. -/
theorem eps_multiplier_aux1 {p : CarrierRotorBody} {Ω dΩ : ℝ → Fin 3 → ℝ}
    {dθ ddθ : ℝ → ℝ} (hΩ : ∀ t, HasDerivAt Ω (dΩ t) t) (hdθ : ∀ t, HasDerivAt dθ (ddθ t) t)
    (hconst : ∀ t, suslovConstraint p.forbiddenVec (Ω t) (dθ t)) (t : ℝ) :
    ddθ t + dotProduct p.forbiddenVec (dΩ t) = 0 := by
  have hcomp : ∀ s, p.a₁ * Ω s 0 + p.a₂ * Ω s 1 + Ω s 2 + dθ s = 0 := by
    intro s
    have hs := hconst s
    simp [suslovConstraint, CarrierRotorBody.forbiddenVec, unitE₃, dotProduct,
      Fin.sum_univ_three] at hs
    linarith
  have hΩi := hasDerivAt_eval (hΩ t)
  have hd : HasDerivAt (fun s ↦ p.a₁ * Ω s 0 + p.a₂ * Ω s 1 + Ω s 2 + dθ s)
      (p.a₁ * dΩ t 0 + p.a₂ * dΩ t 1 + dΩ t 2 + ddθ t) t :=
    ((((hΩi 0).const_mul p.a₁).add ((hΩi 1).const_mul p.a₂)).add (hΩi 2)).add (hdθ t)
  have hd' : HasDerivAt (fun s ↦ p.a₁ * Ω s 0 + p.a₂ * Ω s 1 + Ω s 2 + dθ s) 0 t :=
    (hasDerivAt_const t 0).congr_of_eventuallyEq (.of_forall fun s ↦ hcomp s)
  have heq := hd.unique hd'
  simp [CarrierRotorBody.forbiddenVec, dotProduct, Fin.sum_univ_three]
  linarith

/-- The second Euler–Poincaré–Suslov equation yields `\eqref{eq:lambda-aux2}`:
$\zeta = K_3(\ddot\theta + \dot\Omega_3)$. -/
theorem eps_multiplier_aux2 {p : CarrierRotorBody} {Ω dΩ : ℝ → Fin 3 → ℝ}
    {dθ ddθ ζ : ℝ → ℝ} (hΩ : ∀ t, HasDerivAt Ω (dΩ t) t) (hdθ : ∀ t, HasDerivAt dθ (ddθ t) t)
    (heqθ : ∀ t, HasDerivAt (fun s ↦ suslovMomentumθ p (Ω s) (dθ s))
      (ζ t * p.forbiddenVec 2) t) (t : ℝ) :
    ζ t = p.K₃ * (ddθ t + dΩ t 2) := by
  have hΩ2 := hasDerivAt_eval (hΩ t) 2
  have hd : HasDerivAt (fun s ↦ suslovMomentumθ p (Ω s) (dθ s))
      (p.K₃ * (ddθ t + dΩ t 2)) t :=
    ((hdθ t).add hΩ2).const_mul p.K₃
  simpa [CarrierRotorBody.forbiddenVec] using (heqθ t).unique hd

/-- Explicit Lagrange multiplier `\eqref{eq:lambda}`:
$\zeta = K_3(\dot\Omega_3 - \langle a, \dot\Omega \rangle)$. -/
theorem eps_multiplier_eq {p : CarrierRotorBody} {Ω dΩ : ℝ → Fin 3 → ℝ}
    {dθ ddθ ζ : ℝ → ℝ} (hΩ : ∀ t, HasDerivAt Ω (dΩ t) t) (hdθ : ∀ t, HasDerivAt dθ (ddθ t) t)
    (hEPS : SolvesEPS p p.forbiddenVec Ω dθ ζ) (t : ℝ) :
    ζ t = p.K₃ * (dΩ t 2 - dotProduct p.forbiddenVec (dΩ t)) := by
  have h1 := eps_multiplier_aux1 hΩ hdθ hEPS.1 t
  have h2 := eps_multiplier_aux2 hΩ hdθ hEPS.2.2 t
  rw [show ddθ t = -dotProduct p.forbiddenVec (dΩ t) by linarith] at h2
  linarith

/-- Eliminating $\dot\theta$ and $\zeta$ yields `\eqref{eq:motion-aux}`. -/
theorem eps_motion_aux {p : CarrierRotorBody} {Ω dΩ : ℝ → Fin 3 → ℝ}
    {dθ ddθ ζ : ℝ → ℝ} (hΩ : ∀ t, HasDerivAt Ω (dΩ t) t) (hdθ : ∀ t, HasDerivAt dθ (ddθ t) t)
    (hEPS : SolvesEPS p p.forbiddenVec Ω dθ ζ) (t : ℝ) :
    (p.inertiaCarrier + p.inertiaRotor).mulVec (dΩ t) -
        (p.K₃ * dotProduct p.forbiddenVec (dΩ t)) • unitE₃ =
      crossProduct ((p.inertiaCarrier + p.inertiaRotor).mulVec (Ω t) -
        (p.K₃ * dotProduct p.forbiddenVec (Ω t)) • unitE₃) (Ω t) +
      (p.K₃ * (dΩ t 2 - dotProduct p.forbiddenVec (dΩ t))) • p.forbiddenVec := by
  have hdθ_eq : ∀ s, dθ s = -dotProduct p.forbiddenVec (Ω s) := fun s ↦ by
    have hs := hEPS.1 s
    simp [suslovConstraint, CarrierRotorBody.forbiddenVec, unitE₃, dotProduct,
      Fin.sum_univ_three] at hs ⊢; linarith
  have hmom_eq : ∀ s, suslovMomentumΩ p (Ω s) (dθ s) =
      (p.inertiaCarrier + p.inertiaRotor).mulVec (Ω s) -
        (p.K₃ * dotProduct p.forbiddenVec (Ω s)) • unitE₃ := fun s ↦ by
    ext i; fin_cases i <;> simp [suslovMomentumΩ, hdθ_eq s, unitE₃, sub_eq_add_neg, mul_neg]
  have hΩi := hasDerivAt_eval (hΩ t)
  have hcomp0 : HasDerivAt (fun s ↦ (p.inertiaCarrier + p.inertiaRotor).mulVec (Ω s) -
      (p.K₃ * dotProduct p.forbiddenVec (Ω s)) • unitE₃)
      ((p.inertiaCarrier + p.inertiaRotor).mulVec (dΩ t) -
        (p.K₃ * dotProduct p.forbiddenVec (dΩ t)) • unitE₃) t := by
    refine hasDerivAt_pi3 fun i ↦ ?_
    fin_cases i
    · refine (((hΩi 0).const_mul (p.I₁ + p.K₁)).congr_of_eventuallyEq
          (.of_forall fun s ↦ ?_)).congr_deriv ?_
      · simp [CarrierRotorBody.inertiaCarrier, CarrierRotorBody.inertiaRotor, unitE₃, mulVec]
      · simp [CarrierRotorBody.inertiaCarrier, CarrierRotorBody.inertiaRotor, unitE₃, mulVec]
    · refine (((hΩi 1).const_mul (p.I₂ + p.K₁)).congr_of_eventuallyEq
          (.of_forall fun s ↦ ?_)).congr_deriv ?_
      · simp [CarrierRotorBody.inertiaCarrier, CarrierRotorBody.inertiaRotor, unitE₃, mulVec]
      · simp [CarrierRotorBody.inertiaCarrier, CarrierRotorBody.inertiaRotor, unitE₃, mulVec]
    · have hd2 := ((hΩi 2).const_mul (p.I₃ + p.K₃)).sub
        ((((hΩi 0).const_mul p.a₁).add ((hΩi 1).const_mul p.a₂) |>.add (hΩi 2)).const_mul p.K₃)
      refine (hd2.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
      · simp [CarrierRotorBody.inertiaCarrier, CarrierRotorBody.inertiaRotor,
          CarrierRotorBody.forbiddenVec, unitE₃, dotProduct, mulVec, Fin.sum_univ_three]
      · simp [CarrierRotorBody.inertiaCarrier, CarrierRotorBody.inertiaRotor,
          CarrierRotorBody.forbiddenVec, unitE₃, dotProduct, mulVec, Fin.sum_univ_three]
  have hd_lhs : HasDerivAt (fun s ↦ suslovMomentumΩ p (Ω s) (dθ s))
      ((p.inertiaCarrier + p.inertiaRotor).mulVec (dΩ t) -
        (p.K₃ * dotProduct p.forbiddenVec (dΩ t)) • unitE₃) t :=
    hcomp0.congr_of_eventuallyEq (.of_forall hmom_eq)
  rw [hd_lhs.unique (hEPS.2.1 t), hmom_eq t, eps_multiplier_eq hΩ hdθ hEPS t]

/-- Exact algebraic equivalence between `\eqref{eq:motion-aux}` and `\eqref{eq:motionB}`. -/
theorem motion_aux_iff_motionB (p : CarrierRotorBody) (Ω v : Fin 3 → ℝ) :
    ((p.inertiaCarrier + p.inertiaRotor).mulVec v -
        (p.K₃ * dotProduct p.forbiddenVec v) • unitE₃ =
      crossProduct ((p.inertiaCarrier + p.inertiaRotor).mulVec Ω -
        (p.K₃ * dotProduct p.forbiddenVec Ω) • unitE₃) Ω +
      (p.K₃ * (v 2 - dotProduct p.forbiddenVec v)) • p.forbiddenVec) ↔
    p.matrixKa.mulVec v = crossProduct (p.matrixBa.mulVec Ω) Ω := by
  rw [funext_iff, funext_iff]
  have hcomp : ∀ i : Fin 3,
      ((p.inertiaCarrier + p.inertiaRotor).mulVec v -
          (p.K₃ * dotProduct p.forbiddenVec v) • unitE₃) i =
        (crossProduct ((p.inertiaCarrier + p.inertiaRotor).mulVec Ω -
          (p.K₃ * dotProduct p.forbiddenVec Ω) • unitE₃) Ω +
        (p.K₃ * (v 2 - dotProduct p.forbiddenVec v)) • p.forbiddenVec) i ↔
      (p.matrixKa.mulVec v) i = (crossProduct (p.matrixBa.mulVec Ω) Ω) i := by
    intro i; fin_cases i <;>
      dsimp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk]
    · have hl : ((p.inertiaCarrier + p.inertiaRotor).mulVec v -
          (p.K₃ * dotProduct p.forbiddenVec v) • unitE₃) 0 = (p.I₁ + p.K₁) * v 0 := by
        simp [CarrierRotorBody.inertiaCarrier, CarrierRotorBody.inertiaRotor, unitE₃, mulVec]
      have hr : (crossProduct ((p.inertiaCarrier + p.inertiaRotor).mulVec Ω -
          (p.K₃ * dotProduct p.forbiddenVec Ω) • unitE₃) Ω +
          (p.K₃ * (v 2 - dotProduct p.forbiddenVec v)) • p.forbiddenVec) 0 =
          (p.I₂ + p.K₁) * Ω 1 * Ω 2 -
            ((p.I₃ + p.K₃) * Ω 2 - p.K₃ * (p.a₁ * Ω 0 + p.a₂ * Ω 1 + Ω 2)) * Ω 1 +
            p.K₃ * (v 2 - (p.a₁ * v 0 + p.a₂ * v 1 + v 2)) * p.a₁ := by
        simp [CarrierRotorBody.inertiaCarrier, CarrierRotorBody.inertiaRotor,
          CarrierRotorBody.forbiddenVec, unitE₃, dotProduct, mulVec, crossProduct,
          Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]
      have hl' : (p.matrixKa.mulVec v) 0 =
          (p.«λ₁» + p.a₁ ^ 2 * p.K₃) * v 0 + (p.a₁ * p.a₂ * p.K₃) * v 1 := by
        simp [CarrierRotorBody.matrixKa, mulVec, Matrix.vecHead, Matrix.vecTail]
      have hr' : (crossProduct (p.matrixBa.mulVec Ω) Ω) 0 =
          p.«λ₂» * Ω 1 * Ω 2 - (-p.a₁ * p.K₃ * Ω 0 - p.a₂ * p.K₃ * Ω 1 + p.«λ₃» * Ω 2) * Ω 1 := by
        simp [CarrierRotorBody.matrixBa, crossProduct, Matrix.vecHead, Matrix.vecTail,
          -mul_eq_zero, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
        ring
      rw [hl, hr, hl', hr']
      simp only [CarrierRotorBody.«λ₁», CarrierRotorBody.«λ₂», CarrierRotorBody.«λ₃»]
      constructor <;> intro h <;> linarith
    · have hl : ((p.inertiaCarrier + p.inertiaRotor).mulVec v -
          (p.K₃ * dotProduct p.forbiddenVec v) • unitE₃) 1 = (p.I₂ + p.K₁) * v 1 := by
        simp [CarrierRotorBody.inertiaCarrier, CarrierRotorBody.inertiaRotor, unitE₃, mulVec]
      have hr : (crossProduct ((p.inertiaCarrier + p.inertiaRotor).mulVec Ω -
          (p.K₃ * dotProduct p.forbiddenVec Ω) • unitE₃) Ω +
          (p.K₃ * (v 2 - dotProduct p.forbiddenVec v)) • p.forbiddenVec) 1 =
          ((p.I₃ + p.K₃) * Ω 2 - p.K₃ * (p.a₁ * Ω 0 + p.a₂ * Ω 1 + Ω 2)) * Ω 0 -
            (p.I₁ + p.K₁) * Ω 0 * Ω 2 +
            p.K₃ * (v 2 - (p.a₁ * v 0 + p.a₂ * v 1 + v 2)) * p.a₂ := by
        simp [CarrierRotorBody.inertiaCarrier, CarrierRotorBody.inertiaRotor,
          CarrierRotorBody.forbiddenVec, unitE₃, dotProduct, mulVec, crossProduct,
          Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]
      have hl' : (p.matrixKa.mulVec v) 1 =
          (p.a₁ * p.a₂ * p.K₃) * v 0 + (p.«λ₂» + p.a₂ ^ 2 * p.K₃) * v 1 := by
        simp [CarrierRotorBody.matrixKa, mulVec, Matrix.vecHead, Matrix.vecTail]
      have hr' : (crossProduct (p.matrixBa.mulVec Ω) Ω) 1 =
          (-p.a₁ * p.K₃ * Ω 0 - p.a₂ * p.K₃ * Ω 1 + p.«λ₃» * Ω 2) * Ω 0 - p.«λ₁» * Ω 0 * Ω 2 := by
        simp [CarrierRotorBody.matrixBa, crossProduct, Matrix.vecHead, Matrix.vecTail,
          -mul_eq_zero, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
        ring
      rw [hl, hr, hl', hr']
      simp only [CarrierRotorBody.«λ₁», CarrierRotorBody.«λ₂», CarrierRotorBody.«λ₃»]
      constructor <;> intro h <;> linarith
    · have hl : ((p.inertiaCarrier + p.inertiaRotor).mulVec v -
          (p.K₃ * dotProduct p.forbiddenVec v) • unitE₃) 2 =
          (p.I₃ + p.K₃) * v 2 - p.K₃ * (p.a₁ * v 0 + p.a₂ * v 1 + v 2) := by
        simp [CarrierRotorBody.inertiaCarrier, CarrierRotorBody.inertiaRotor,
          CarrierRotorBody.forbiddenVec, unitE₃, dotProduct, mulVec, Fin.sum_univ_three]
      have hr : (crossProduct ((p.inertiaCarrier + p.inertiaRotor).mulVec Ω -
          (p.K₃ * dotProduct p.forbiddenVec Ω) • unitE₃) Ω +
          (p.K₃ * (v 2 - dotProduct p.forbiddenVec v)) • p.forbiddenVec) 2 =
          (p.I₁ + p.K₁) * Ω 0 * Ω 1 - (p.I₂ + p.K₁) * Ω 1 * Ω 0 +
            p.K₃ * (v 2 - (p.a₁ * v 0 + p.a₂ * v 1 + v 2)) := by
        simp [CarrierRotorBody.inertiaCarrier, CarrierRotorBody.inertiaRotor,
          CarrierRotorBody.forbiddenVec, unitE₃, dotProduct, mulVec, crossProduct,
          Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]
      have hl' : (p.matrixKa.mulVec v) 2 = p.«λ₃» * v 2 := by
        simp [CarrierRotorBody.matrixKa, mulVec, Matrix.vecHead, Matrix.vecTail]
      have hr' : (crossProduct (p.matrixBa.mulVec Ω) Ω) 2 =
          p.«λ₁» * Ω 0 * Ω 1 - p.«λ₂» * Ω 1 * Ω 0 := by
        simp [CarrierRotorBody.matrixBa, crossProduct, Matrix.vecHead, Matrix.vecTail]
      rw [hl, hr, hl', hr']
      simp only [CarrierRotorBody.«λ₁», CarrierRotorBody.«λ₂», CarrierRotorBody.«λ₃»]
      constructor <;> intro h <;> linarith
  exact ⟨fun h i ↦ (hcomp i).mp (h i), fun h i ↦ (hcomp i).mpr (h i)⟩

/-- Complete reduction of the Euler–Poincaré–Suslov equations `\eqref{eq:EPS1}` to the
reduced 3-dimensional system `\eqref{eq:motionB}` when $a = (a_1, a_2, 1)$. -/
theorem eps_reduction_to_motionB {p : CarrierRotorBody} {Ω dΩ : ℝ → Fin 3 → ℝ}
    {dθ ddθ ζ : ℝ → ℝ} (hΩ : ∀ t, HasDerivAt Ω (dΩ t) t) (hdθ : ∀ t, HasDerivAt dθ (ddθ t) t)
    (hEPS : SolvesEPS p p.forbiddenVec Ω dθ ζ) (t : ℝ) :
    p.matrixKa.mulVec (dΩ t) = crossProduct (p.matrixBa.mulVec (Ω t)) (Ω t) :=
  (motion_aux_iff_motionB p (Ω t) (dΩ t)).mp (eps_motion_aux hΩ hdθ hEPS t)

/-- Configuration space $Q = \mathrm{SO}(3) \times S^1$ of the carrier-rotor system. -/
abbrev SuslovConfig :=
  Matrix.specialOrthogonalGroup (Fin 3) ℝ × AddCircle (2 * Real.pi)

/-- Skew-symmetric hat matrix $\hat\Omega \in \mathfrak{so}(3)$ satisfying
$\hat\Omega v = \Omega \times v$ for all $v \in \mathbb{R}^3$ (line 561). -/
def hatMatrix (Ω : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -Ω 2, Ω 1;
     Ω 2, 0, -Ω 0;
     -Ω 1, Ω 0, 0]

theorem hatMatrix_transpose (Ω : Fin 3 → ℝ) : (hatMatrix Ω).transpose = -hatMatrix Ω := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hatMatrix]

theorem hatMatrix_mulVec (Ω v : Fin 3 → ℝ) : (hatMatrix Ω).mulVec v = crossProduct Ω v := by
  ext i; fin_cases i <;>
    simp [hatMatrix, crossProduct, mulVec, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Kinematical reconstruction equations `\eqref{eq:reconst}` on $\mathrm{SO}(3) \times S^1$:
$\dot g = g \hat\Omega$ and $\dot\theta = -\langle a, \Omega \rangle$. -/
def SolvesReconstruction (p : CarrierRotorBody) (Ω : ℝ → Fin 3 → ℝ)
    (g : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ → AddCircle (2 * Real.pi)) : Prop :=
  (∀ t, g t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
  (∀ t, HasDerivAt g (g t * hatMatrix (Ω t)) t) ∧
  (∃ θlift : ℝ → ℝ, (∀ t, θ t = (θlift t : AddCircle (2 * Real.pi))) ∧
    ∀ t, HasDerivAt θlift (-dotProduct p.forbiddenVec (Ω t)) t)

/-! ### Section 3.3: Vector field, energy conservation, global flow, and symmetries -/

/-- Reduced vector field $X_a(\Omega) = \mathbb{K}_a^{-1}(\mathbb{B}_a \Omega \times \Omega)$
defining the autonomous system `\eqref{eq:motionB}`. -/
noncomputable def suslovField (p : CarrierRotorBody) (Ω : Fin 3 → ℝ) : Fin 3 → ℝ :=
  p.matrixKaInv.mulVec (crossProduct (p.matrixBa.mulVec Ω) Ω)

theorem suslovField_def (p : CarrierRotorBody) (Ω : Fin 3 → ℝ) :
    suslovField p Ω = p.matrixKaInv.mulVec (crossProduct (p.matrixBa.mulVec Ω) Ω) := by
  simp [suslovField]

theorem matrixKa_mulVec_suslovField (p : CarrierRotorBody) (Ω : Fin 3 → ℝ) :
    p.matrixKa.mulVec (suslovField p Ω) = crossProduct (p.matrixBa.mulVec Ω) Ω :=
  p.matrixKa_mulVec_matrixKaInv _

theorem suslovField_apply_zero (p : CarrierRotorBody) (Ω : Fin 3 → ℝ) :
    suslovField p Ω 0 =
      ((p.«λ₂» + p.a₂ ^ 2 * p.K₃) *
          ((p.«λ₂» - p.«λ₃») * Ω 1 * Ω 2 + p.a₁ * p.K₃ * Ω 0 * Ω 1 + p.a₂ * p.K₃ * Ω 1 ^ 2) -
        (p.a₁ * p.a₂ * p.K₃) *
          ((p.«λ₃» - p.«λ₁») * Ω 0 * Ω 2 - p.a₁ * p.K₃ * Ω 0 ^ 2 - p.a₂ * p.K₃ * Ω 0 * Ω 1)) /
      (p.«λ₁» * p.«λ₂» + p.K₃ * (p.a₁ ^ 2 * p.«λ₂» + p.a₂ ^ 2 * p.«λ₁»)) := by
  simp [suslovField, CarrierRotorBody.matrixKaInv, CarrierRotorBody.matrixBa,
    crossProduct, mulVec, Matrix.vecHead, Matrix.vecTail]; ring

theorem suslovField_apply_one (p : CarrierRotorBody) (Ω : Fin 3 → ℝ) :
    suslovField p Ω 1 =
      (-(p.a₁ * p.a₂ * p.K₃) *
          ((p.«λ₂» - p.«λ₃») * Ω 1 * Ω 2 + p.a₁ * p.K₃ * Ω 0 * Ω 1 + p.a₂ * p.K₃ * Ω 1 ^ 2) +
        (p.«λ₁» + p.a₁ ^ 2 * p.K₃) *
          ((p.«λ₃» - p.«λ₁») * Ω 0 * Ω 2 - p.a₁ * p.K₃ * Ω 0 ^ 2 - p.a₂ * p.K₃ * Ω 0 * Ω 1)) /
      (p.«λ₁» * p.«λ₂» + p.K₃ * (p.a₁ ^ 2 * p.«λ₂» + p.a₂ ^ 2 * p.«λ₁»)) := by
  simp [suslovField, CarrierRotorBody.matrixKaInv, CarrierRotorBody.matrixBa,
    crossProduct, mulVec, Matrix.vecHead, Matrix.vecTail]; ring

theorem suslovField_apply_two (p : CarrierRotorBody) (Ω : Fin 3 → ℝ) :
    suslovField p Ω 2 = ((p.«λ₁» - p.«λ₂») * Ω 0 * Ω 1) / p.«λ₃» := by
  simp [suslovField, CarrierRotorBody.matrixKaInv, CarrierRotorBody.matrixBa,
    crossProduct, mulVec, div_eq_mul_inv, Matrix.vecHead, Matrix.vecTail]; ring

theorem suslovField_smul (p : CarrierRotorBody) (c : ℝ) (Ω : Fin 3 → ℝ) :
    suslovField p (c • Ω) = c ^ 2 • suslovField p Ω := by
  ext i; fin_cases i
  · change suslovField p (c • Ω) 0 = c ^ 2 * suslovField p Ω 0
    simp only [suslovField_apply_zero, Pi.smul_apply, smul_eq_mul]; ring
  · change suslovField p (c • Ω) 1 = c ^ 2 * suslovField p Ω 1
    simp only [suslovField_apply_one, Pi.smul_apply, smul_eq_mul]; ring
  · change suslovField p (c • Ω) 2 = c ^ 2 * suslovField p Ω 2
    simp only [suslovField_apply_two, Pi.smul_apply, smul_eq_mul]; ring

theorem contDiff_suslovField (p : CarrierRotorBody) : ContDiff ℝ (⊤ : ℕ∞) (suslovField p) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · change ContDiff ℝ (⊤ : ℕ∞) fun Ω ↦ suslovField p Ω 0
    simp only [suslovField_apply_zero]; fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) fun Ω ↦ suslovField p Ω 1
    simp only [suslovField_apply_one]; fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) fun Ω ↦ suslovField p Ω 2
    simp only [suslovField_apply_two]; fun_prop

/-- Reduced kinetic energy $E(\Omega) = \frac{1}{2}\langle \mathbb{K}_a \Omega, \Omega \rangle$. -/
noncomputable def suslovEnergy (p : CarrierRotorBody) (Ω : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * dotProduct (p.matrixKa.mulVec Ω) Ω

theorem suslovEnergy_def (p : CarrierRotorBody) (Ω : Fin 3 → ℝ) :
    suslovEnergy p Ω = (1 / 2) * dotProduct (p.matrixKa.mulVec Ω) Ω := by
  simp [suslovEnergy]

theorem suslovEnergy_nonneg (p : CarrierRotorBody) (Ω : Fin 3 → ℝ) : 0 ≤ suslovEnergy p Ω := by
  unfold suslovEnergy
  have hge := p.dotProduct_matrixKa_ge Ω
  have hsum : 0 ≤ ∑ i, (Ω i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  nlinarith [p.«λ₃_pos»]

theorem suslovEnergy_eq_zero_iff (p : CarrierRotorBody) (Ω : Fin 3 → ℝ) :
    suslovEnergy p Ω = 0 ↔ Ω = 0 := by
  constructor
  · intro h0
    have hge := p.dotProduct_matrixKa_ge Ω
    unfold suslovEnergy at h0
    have hsum : ∑ i, (Ω i) ^ 2 ≤ 0 := by nlinarith [p.«λ₃_pos»]
    ext i
    have hi : (Ω i) ^ 2 ≤ ∑ j, (Ω j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (Ω j)) (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp (le_antisymm (hi.trans hsum) (sq_nonneg _))
  · rintro rfl; simp [suslovEnergy]

theorem suslovEnergy_smul (p : CarrierRotorBody) (c : ℝ) (Ω : Fin 3 → ℝ) :
    suslovEnergy p (c • Ω) = c ^ 2 * suslovEnergy p Ω := by
  simp only [suslovEnergy, p.dotProduct_matrixKa_eq]
  change (1 / 2) * (p.«λ₁» * (c * Ω 0) ^ 2 + p.«λ₂» * (c * Ω 1) ^ 2 + p.«λ₃» * (c * Ω 2) ^ 2 +
      p.K₃ * (p.a₁ * (c * Ω 0) + p.a₂ * (c * Ω 1)) ^ 2) =
    c ^ 2 * ((1 / 2) * (p.«λ₁» * Ω 0 ^ 2 + p.«λ₂» * Ω 1 ^ 2 + p.«λ₃» * Ω 2 ^ 2 +
      p.K₃ * (p.a₁ * Ω 0 + p.a₂ * Ω 1) ^ 2))
  ring

theorem suslovEnergy_neg (p : CarrierRotorBody) (Ω : Fin 3 → ℝ) :
    suslovEnergy p (-Ω) = suslovEnergy p Ω := by
  simpa using suslovEnergy_smul p (-1) Ω

theorem contDiff_suslovEnergy (p : CarrierRotorBody) : ContDiff ℝ (⊤ : ℕ∞) (suslovEnergy p) := by
  have hpoly : suslovEnergy p = fun Ω ↦
      (1 / 2) * (p.«λ₁» * Ω 0 ^ 2 + p.«λ₂» * Ω 1 ^ 2 + p.«λ₃» * Ω 2 ^ 2 +
        p.K₃ * (p.a₁ * Ω 0 + p.a₂ * Ω 1) ^ 2) := by
    ext Ω; simp [suslovEnergy, p.dotProduct_matrixKa_eq]
  rw [hpoly]; fun_prop

/-- Constant-energy ellipsoid
$\mathcal{E}_\eta = \{\Omega \in \mathbb{R}^3 : E(\Omega) = \eta\}$. -/
def energyEllipsoid (p : CarrierRotorBody) (η : ℝ) : Set (Fin 3 → ℝ) :=
  {Ω | suslovEnergy p Ω = η}

@[simp]
theorem mem_energyEllipsoid_iff (p : CarrierRotorBody) (η : ℝ) (Ω : Fin 3 → ℝ) :
    Ω ∈ energyEllipsoid p η ↔ suslovEnergy p Ω = η := by
  simp [energyEllipsoid]

theorem isCompact_energySublevel (p : CarrierRotorBody) (η : ℝ) :
    IsCompact {Ω | suslovEnergy p Ω ≤ η} := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨isClosed_le (contDiff_suslovEnergy p).continuous continuous_const, ?_⟩
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt (2 * max η 0 / p.«λ₃»), fun Ω hΩ ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  have hge := p.dotProduct_matrixKa_ge Ω
  have hi : (Ω i) ^ 2 ≤ ∑ j, (Ω j) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (Ω j)) (Finset.mem_univ i)
  have hmul : (Ω i) ^ 2 * p.«λ₃» ≤ p.«λ₃» * ∑ j, (Ω j) ^ 2 := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hi p.«λ₃_pos».le
  rw [Set.mem_ofPred_eq] at hΩ
  unfold suslovEnergy at hΩ
  have hsq : (Ω i) ^ 2 ≤ 2 * max η 0 / p.«λ₃» := by
    rw [le_div_iff₀ p.«λ₃_pos»]; linarith [le_max_left η 0]
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq

theorem isCompact_energyEllipsoid (p : CarrierRotorBody) (η : ℝ) :
    IsCompact (energyEllipsoid p η) :=
  (isCompact_energySublevel p η).of_isClosed_subset
    (isClosed_eq (contDiff_suslovEnergy p).continuous continuous_const) (fun _ hΩ ↦ le_of_eq hΩ)

theorem hasDerivAt_suslovEnergy_comp (p : CarrierRotorBody) {γ : ℝ → Fin 3 → ℝ}
    {v : Fin 3 → ℝ} {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ suslovEnergy p (γ s)) (dotProduct (p.matrixKa.mulVec v) (γ t)) t := by
  have hpoly : (fun s ↦ suslovEnergy p (γ s)) = fun s ↦
      (1 / 2) * (p.«λ₁» * (γ s 0) ^ 2 + p.«λ₂» * (γ s 1) ^ 2 + p.«λ₃» * (γ s 2) ^ 2 +
        p.K₃ * (p.a₁ * γ s 0 + p.a₂ * γ s 1) ^ 2) := by
    ext s; simp [suslovEnergy, p.dotProduct_matrixKa_eq]
  rw [hpoly]
  have hγi := hasDerivAt_eval hγ
  have h0 := hγi 0
  have h1 := hγi 1
  have h2 := hγi 2
  have hall := ((((h0.pow 2).const_mul p.«λ₁»).add ((h1.pow 2).const_mul p.«λ₂»)).add
    ((h2.pow 2).const_mul p.«λ₃»)).add
    ((((h0.const_mul p.a₁).add (h1.const_mul p.a₂)).pow 2).const_mul p.K₃) |>.const_mul (1 / 2)
  refine hall.congr_deriv ?_
  simp [CarrierRotorBody.matrixKa, dotProduct, mulVec, Fin.sum_univ_three]; ring

private theorem dotProduct_matrixKa_suslovField_self (p : CarrierRotorBody) (Ω : Fin 3 → ℝ) :
    dotProduct (p.matrixKa.mulVec (suslovField p Ω)) Ω = 0 := by
  rw [matrixKa_mulVec_suslovField, dotProduct_comm, ← cross_anticomm, dotProduct_neg,
    dot_self_cross, neg_zero]

/-- Smooth energy cutoff $\chi(R + 1 - E(\Omega))$ used to globalize `suslovField`. -/
noncomputable def energyCutoff (p : CarrierRotorBody) (R : ℝ) (Ω : Fin 3 → ℝ) : ℝ :=
  Real.smoothTransition (R + 1 - suslovEnergy p Ω)

/-- Energy-truncated vector field agreeing with `suslovField` on $\{E \le R\}$. -/
noncomputable def cutoffField (p : CarrierRotorBody) (R : ℝ) (Ω : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  energyCutoff p R Ω • suslovField p Ω

theorem contDiff_cutoffField (p : CarrierRotorBody) (R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (cutoffField p R) := by
  have hst : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  exact (hst.comp (contDiff_const.sub (contDiff_suslovEnergy p))).smul (contDiff_suslovField p)

theorem cutoffField_eq_zero_of_gt {p : CarrierRotorBody} {R : ℝ} {Ω : Fin 3 → ℝ}
    (hΩ : R + 1 < suslovEnergy p Ω) : cutoffField p R Ω = 0 := by
  have hle : R + 1 - suslovEnergy p Ω ≤ 0 := by linarith
  simp [cutoffField, energyCutoff, Real.smoothTransition.zero_of_nonpos hle]

theorem exists_lipschitz_cutoffField (p : CarrierRotorBody) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (cutoffField p R) := by
  have hdiff : Differentiable ℝ (cutoffField p R) :=
    (contDiff_cutoffField p R).differentiable (by decide)
  have hcont_norm : Continuous fun Ω ↦ ‖fderiv ℝ (cutoffField p R) Ω‖ :=
    continuous_norm.comp ((contDiff_cutoffField p R).continuous_fderiv (by decide))
  have hcomp : IsCompact {Ω | suslovEnergy p Ω ≤ R + 1} := isCompact_energySublevel p (R + 1)
  obtain ⟨C, hC⟩ := hcomp.bddAbove_image hcont_norm.continuousOn
  refine ⟨⟨max C 0, le_max_right _ _⟩, lipschitzWith_of_nnNorm_fderiv_le hdiff fun Ω ↦ ?_⟩
  rcases le_or_gt (suslovEnergy p Ω) (R + 1) with hle | hgt
  · exact (hC ⟨Ω, hle, rfl⟩).trans (le_max_left C 0)
  · have hopen : IsOpen {x | R + 1 < suslovEnergy p x} :=
      isOpen_lt continuous_const (contDiff_suslovEnergy p).continuous
    have hev : cutoffField p R =ᶠ[𝓝 Ω] 0 :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hgt) fun x hx ↦ cutoffField_eq_zero_of_gt hx
    have hzero : ‖fderiv ℝ (cutoffField p R) Ω‖₊ = 0 := by
      rw [← NNReal.coe_eq_zero, coe_nnNorm, hev.fderiv_eq]; simp
    rw [hzero]
    exact le_max_right C 0

/-- Global Lipschitz constant of the energy-truncated Suslov vector field. -/
noncomputable def cutoffLip (p : CarrierRotorBody) (R : ℝ) : ℝ≥0 :=
  (exists_lipschitz_cutoffField p R).choose

theorem lipschitzWith_cutoffField (p : CarrierRotorBody) (R : ℝ) :
    LipschitzWith (cutoffLip p R) (cutoffField p R) :=
  (exists_lipschitz_cutoffField p R).choose_spec

/-- Global complete smooth flow $\phi_t(\Omega)$ of the reduced Suslov system `\eqref{eq:motionB}`
on $\mathbb{R}^3$. -/
noncomputable def suslovFlow (p : CarrierRotorBody) (t : ℝ) (Ω : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ODE.globalSolution (cutoffField p (suslovEnergy p Ω))
    (lipschitzWith_cutoffField p (suslovEnergy p Ω)) Ω t

@[simp]
theorem suslovFlow_zero (p : CarrierRotorBody) (Ω : Fin 3 → ℝ) : suslovFlow p 0 Ω = Ω :=
  ODE.globalSolution_zero _ _ Ω

private theorem energy_const_of_cutoff_sol (p : CarrierRotorBody) (R : ℝ) (Ω : Fin 3 → ℝ)
    (t : ℝ) :
    suslovEnergy p (ODE.globalSolution (cutoffField p R) (lipschitzWith_cutoffField p R) Ω t) =
      suslovEnergy p Ω := by
  let γ := ODE.globalSolution (cutoffField p R) (lipschitzWith_cutoffField p R) Ω
  have hderiv : ∀ s, HasDerivAt (fun r ↦ suslovEnergy p (γ r)) 0 s := fun s ↦ by
    have he := hasDerivAt_suslovEnergy_comp p
      (ODE.hasDerivAt_globalSolution (cutoffField p R) (lipschitzWith_cutoffField p R) Ω s)
    have hzero : dotProduct (p.matrixKa.mulVec (cutoffField p R (γ s))) (γ s) = 0 := by
      simp [cutoffField, Matrix.mulVec_smul, dotProduct_matrixKa_suslovField_self]
    rwa [hzero] at he
  simpa [γ, ODE.globalSolution_zero] using
    is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
      (fun s ↦ (hderiv s).deriv) t 0

theorem suslovEnergy_suslovFlow (p : CarrierRotorBody) (t : ℝ) (Ω : Fin 3 → ℝ) :
    suslovEnergy p (suslovFlow p t Ω) = suslovEnergy p Ω :=
  energy_const_of_cutoff_sol p (suslovEnergy p Ω) Ω t

theorem hasDerivAt_suslovFlow (p : CarrierRotorBody) (Ω : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ suslovFlow p s Ω) (suslovField p (suslovFlow p t Ω)) t := by
  let R := suslovEnergy p Ω
  have hsol := ODE.hasDerivAt_globalSolution (cutoffField p R) (lipschitzWith_cutoffField p R) Ω t
  change HasDerivAt (fun s ↦ suslovFlow p s Ω) (cutoffField p R (suslovFlow p t Ω)) t at hsol
  have he : suslovEnergy p (suslovFlow p t Ω) = R := suslovEnergy_suslovFlow p t Ω
  have hcut : energyCutoff p R (suslovFlow p t Ω) = 1 := by
    simp only [energyCutoff, he]; exact Real.smoothTransition.one_of_one_le (by linarith)
  have hfield : cutoffField p R (suslovFlow p t Ω) = suslovField p (suslovFlow p t Ω) := by
    simp [cutoffField, hcut]
  rwa [hfield] at hsol

/-- Uniqueness of global trajectories of the reduced Suslov vector field. -/
theorem eq_suslovFlow (p : CarrierRotorBody) {γ : ℝ → Fin 3 → ℝ}
    (hγ : ∀ t, HasDerivAt γ (suslovField p (γ t)) t) :
    γ = fun t ↦ suslovFlow p t (γ 0) := by
  let R := suslovEnergy p (γ 0)
  have hderivE : ∀ s, HasDerivAt (fun r ↦ suslovEnergy p (γ r)) 0 s := fun s ↦ by
    have he := hasDerivAt_suslovEnergy_comp p (hγ s)
    rwa [dotProduct_matrixKa_suslovField_self] at he
  have hE : ∀ s, suslovEnergy p (γ s) = R := fun s ↦
    is_const_of_deriv_eq_zero (fun r ↦ (hderivE r).differentiableAt)
      (fun r ↦ (hderivE r).deriv) s 0
  have hγ_cut : ∀ s, HasDerivAt γ (cutoffField p R (γ s)) s := fun s ↦ by
    have hcut : energyCutoff p R (γ s) = 1 := by
      simp only [energyCutoff, hE s]; exact Real.smoothTransition.one_of_one_le (by linarith)
    simpa [cutoffField, hcut] using hγ s
  exact ODE.eq_globalSolution (cutoffField p R) (lipschitzWith_cutoffField p R) hγ_cut

theorem suslovFlow_add (p : CarrierRotorBody) (t s : ℝ) (Ω : Fin 3 → ℝ) :
    suslovFlow p (t + s) Ω = suslovFlow p s (suslovFlow p t Ω) := by
  have hγ : ∀ r, HasDerivAt (fun u ↦ suslovFlow p (t + u) Ω)
      (suslovField p (suslovFlow p (t + r) Ω)) r := fun r ↦ by
    have hd := HasDerivAt.scomp r (hasDerivAt_suslovFlow p Ω (t + r))
      ((hasDerivAt_id r).const_add t)
    refine hd.congr_deriv ?_
    simp
  simpa using congrFun (eq_suslovFlow p hγ) s

/-- Joint $C^\infty$ smoothness of the global Suslov flow in initial condition and time. -/
theorem contDiff_suslovFlow (p : CarrierRotorBody) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : (Fin 3 → ℝ) × ℝ ↦ suslovFlow p q.2 q.1) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨Ω₀, t₀⟩
  let R₀ := suslovEnergy p Ω₀ + 1
  let φR := ODE.globalSolution (cutoffField p R₀) (lipschitzWith_cutoffField p R₀)
  have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = (⊤ : ℕ∞) := by decide
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun q : (Fin 3 → ℝ) × ℝ ↦ φR q.1 q.2) :=
    ODE.contDiff_globalSolution (n := (⊤ : ℕ∞)) (cutoffField p R₀)
      (lipschitzWith_cutoffField p R₀) (htop.symm ▸ contDiff_cutoffField p R₀)
  have hopen : IsOpen ({Ω | suslovEnergy p Ω < R₀} ×ˢ (Set.univ : Set ℝ)) :=
    (isOpen_lt (contDiff_suslovEnergy p).continuous continuous_const).prod isOpen_univ
  have hmem : (Ω₀, t₀) ∈ {Ω | suslovEnergy p Ω < R₀} ×ˢ (Set.univ : Set ℝ) :=
    ⟨by simp [R₀], trivial⟩
  refine hcd.contDiffAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun q hq ↦ ?_)
  have hq1 : suslovEnergy p q.1 < R₀ := hq.1
  have hγ : ∀ s, HasDerivAt (fun r ↦ φR q.1 r) (suslovField p (φR q.1 s)) s := fun s ↦ by
    have hsol := ODE.hasDerivAt_globalSolution (cutoffField p R₀)
      (lipschitzWith_cutoffField p R₀) q.1 s
    change HasDerivAt (fun r ↦ φR q.1 r) (cutoffField p R₀ (φR q.1 s)) s at hsol
    have hEs : suslovEnergy p (φR q.1 s) = suslovEnergy p q.1 :=
      energy_const_of_cutoff_sol p R₀ q.1 s
    have hcut : energyCutoff p R₀ (φR q.1 s) = 1 := by
      simp only [energyCutoff, hEs]; exact Real.smoothTransition.one_of_one_le (by linarith)
    have hfield : cutoffField p R₀ (φR q.1 s) = suslovField p (φR q.1 s) := by
      simp [cutoffField, hcut]
    rwa [hfield] at hsol
  have heq := congrFun (eq_suslovFlow p hγ) q.2
  have h0 : φR q.1 0 = q.1 := ODE.globalSolution_zero _ _ q.1
  rw [h0] at heq
  exact heq.symm

/-- Quadratic time-scaling symmetry (lines 584–589): if $t \mapsto \Omega(t)$ is a solution of
`\eqref{eq:motionB}`, then so is $t \mapsto c\,\Omega(c t)$ for every $c \in \mathbb{R}$. -/
theorem suslovFlow_scale (p : CarrierRotorBody) (c t : ℝ) (Ω : Fin 3 → ℝ) :
    c • suslovFlow p (c * t) Ω = suslovFlow p t (c • Ω) := by
  have hγ : ∀ s, HasDerivAt (fun r ↦ c • suslovFlow p (c * r) Ω)
      (suslovField p (c • suslovFlow p (c * s) Ω)) s := fun s ↦ by
    have hd :=
      ((hasDerivAt_suslovFlow p Ω (c * s)).scomp s ((hasDerivAt_id s).const_mul c)).const_smul c
    refine hd.congr_deriv ?_
    rw [suslovField_smul, sq, ← mul_smul]; simp
  simpa using congrFun (eq_suslovFlow p hγ) t

/-- Time-reversibility of the reduced Suslov dynamics (lines 608–609):
$-\phi_{-t}(-\Omega) = \phi_t(\Omega)$. -/
theorem suslovFlow_neg_rev (p : CarrierRotorBody) (t : ℝ) (Ω : Fin 3 → ℝ) :
    -suslovFlow p (-t) (-Ω) = suslovFlow p t Ω := by
  simpa using suslovFlow_scale p (-1) t (-Ω)

/-! ### Section 3.3: Classification of equilibria on energy ellipsoids -/

/-- Spanning eigenvector $v_1 \in \ker(\mathbb{B}_a - \lambda_1 I)$ of the first equilibrium
line $V_1$. -/
def eqVec1 (p : CarrierRotorBody) : Fin 3 → ℝ := ![p.«λ₃» - p.«λ₁», 0, p.a₁ * p.K₃]

theorem eqVec1_def (p : CarrierRotorBody) :
    eqVec1 p = ![p.«λ₃» - p.«λ₁», 0, p.a₁ * p.K₃] := by
  simp [eqVec1]

/-- Spanning eigenvector $v_2 \in \ker(\mathbb{B}_a - \lambda_2 I)$ of the second equilibrium
line $V_2$. -/
def eqVec2 (p : CarrierRotorBody) : Fin 3 → ℝ := ![0, p.«λ₃» - p.«λ₂», p.a₂ * p.K₃]

theorem eqVec2_def (p : CarrierRotorBody) :
    eqVec2 p = ![0, p.«λ₃» - p.«λ₂», p.a₂ * p.K₃] := by
  simp [eqVec2]

/-- Spanning eigenvector $v_3 = E_3 \in \ker(\mathbb{B}_a - \lambda_3 I)$ of the third equilibrium
line $V_3$. -/
def eqVec3 (_p : CarrierRotorBody) : Fin 3 → ℝ := ![0, 0, 1]

theorem eqVec3_def (p : CarrierRotorBody) :
    eqVec3 p = ![0, 0, 1] := by
  simp [eqVec3]

theorem eqVec1_ne_zero (p : CarrierRotorBody) : eqVec1 p ≠ 0 := by
  intro h; have h0 := congrFun h 0
  simp only [eqVec1, Matrix.cons_val_zero, Pi.zero_apply] at h0
  linarith [p.«λ₃_lt_λ₂», p.«λ₂_lt_λ₁»]

theorem eqVec2_ne_zero (p : CarrierRotorBody) : eqVec2 p ≠ 0 := by
  intro h; have h1 := congrFun h 1
  simp only [eqVec2, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h1
  linarith [p.«λ₃_lt_λ₂»]

theorem eqVec3_ne_zero (p : CarrierRotorBody) : eqVec3 p ≠ 0 := by
  intro h; have h2 := congrFun h 2; simp [eqVec3] at h2

theorem suslovEnergy_eqVec1_pos (p : CarrierRotorBody) : 0 < suslovEnergy p (eqVec1 p) :=
  lt_of_le_of_ne (suslovEnergy_nonneg p _)
    (Ne.symm (mt (suslovEnergy_eq_zero_iff p _).mp (eqVec1_ne_zero p)))

theorem suslovEnergy_eqVec2_pos (p : CarrierRotorBody) : 0 < suslovEnergy p (eqVec2 p) :=
  lt_of_le_of_ne (suslovEnergy_nonneg p _)
    (Ne.symm (mt (suslovEnergy_eq_zero_iff p _).mp (eqVec2_ne_zero p)))

theorem suslovEnergy_eqVec3_pos (p : CarrierRotorBody) : 0 < suslovEnergy p (eqVec3 p) :=
  lt_of_le_of_ne (suslovEnergy_nonneg p _)
    (Ne.symm (mt (suslovEnergy_eq_zero_iff p _).mp (eqVec3_ne_zero p)))

theorem matrixBa_mulVec_eqVec1 (p : CarrierRotorBody) :
    p.matrixBa.mulVec (eqVec1 p) = p.«λ₁» • eqVec1 p := by
  ext i; fin_cases i <;>
    simp [CarrierRotorBody.matrixBa, eqVec1, mulVec]; ring

theorem matrixBa_mulVec_eqVec2 (p : CarrierRotorBody) :
    p.matrixBa.mulVec (eqVec2 p) = p.«λ₂» • eqVec2 p := by
  ext i; fin_cases i <;>
    simp [CarrierRotorBody.matrixBa, eqVec2, mulVec]; ring

theorem matrixBa_mulVec_eqVec3 (p : CarrierRotorBody) :
    p.matrixBa.mulVec (eqVec3 p) = p.«λ₃» • eqVec3 p := by
  ext i; fin_cases i <;>
    simp [CarrierRotorBody.matrixBa, eqVec3, mulVec]

/-- Complete classification of equilibria of `\eqref{eq:motionB}` (lines 597–604):
$\Omega$ is an equilibrium point iff $\Omega \in V_1 \cup V_2 \cup V_3$. -/
theorem suslovField_eq_zero_iff (p : CarrierRotorBody) (Ω : Fin 3 → ℝ) :
    suslovField p Ω = 0 ↔
      (∃ c : ℝ, Ω = c • eqVec1 p) ∨
      (∃ c : ℝ, Ω = c • eqVec2 p) ∨
      (∃ c : ℝ, Ω = c • eqVec3 p) := by
  have hzero_iff : suslovField p Ω = 0 ↔ crossProduct (p.matrixBa.mulVec Ω) Ω = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [suslovField, h]⟩
    simpa [matrixKa_mulVec_suslovField] using congrArg p.matrixKa.mulVec h
  rw [hzero_iff]
  constructor
  · intro hcross
    have hc0 : p.«λ₂» * Ω 1 * Ω 2 -
        (-p.a₁ * p.K₃ * Ω 0 + (-p.a₂ * p.K₃ * Ω 1 + p.«λ₃» * Ω 2)) * Ω 1 = 0 := by
      have h := congrFun hcross 0
      simp [CarrierRotorBody.matrixBa, crossProduct, Matrix.vecHead, Matrix.vecTail] at h
      linarith
    have hc1 : (-p.a₁ * p.K₃ * Ω 0 + (-p.a₂ * p.K₃ * Ω 1 + p.«λ₃» * Ω 2)) * Ω 0 -
        p.«λ₁» * Ω 0 * Ω 2 = 0 := by
      have h := congrFun hcross 1
      simp [CarrierRotorBody.matrixBa, crossProduct, Matrix.vecHead, Matrix.vecTail] at h
      linarith
    have hc2 : p.«λ₁» * Ω 0 * Ω 1 - p.«λ₂» * Ω 1 * Ω 0 = 0 := by
      have h := congrFun hcross 2
      simp [CarrierRotorBody.matrixBa, crossProduct, Matrix.vecHead, Matrix.vecTail] at h
      linarith
    have h12 : p.«λ₁» - p.«λ₂» ≠ 0 := sub_ne_zero.mpr p.«λ₂_lt_λ₁».ne'
    have h31 : p.«λ₃» - p.«λ₁» ≠ 0 :=
      sub_ne_zero.mpr (p.«λ₃_lt_λ₂».trans p.«λ₂_lt_λ₁»).ne
    have h32 : p.«λ₃» - p.«λ₂» ≠ 0 := sub_ne_zero.mpr p.«λ₃_lt_λ₂».ne
    have hprod : (p.«λ₁» - p.«λ₂») * (Ω 0 * Ω 1) = 0 := by linarith
    have hxy : Ω 0 * Ω 1 = 0 := (mul_eq_zero.mp hprod).resolve_left h12
    rcases mul_eq_zero.mp hxy with hx0 | hy0
    · by_cases hy1 : Ω 1 = 0
      · exact Or.inr (Or.inr ⟨Ω 2, by ext i; fin_cases i <;> simp [eqVec3, hx0, hy1]⟩)
      · refine Or.inr (Or.inl ⟨Ω 1 / (p.«λ₃» - p.«λ₂»), ?_⟩)
        ext i; fin_cases i
        · simp [eqVec2, hx0]
        · simp [eqVec2, div_mul_cancel₀ _ h32]
        · have heq : Ω 1 * ((p.«λ₃» - p.«λ₂») * Ω 2 - Ω 1 * (p.a₂ * p.K₃)) = 0 := by
            rw [hx0] at hc0; linarith
          have hlin : (p.«λ₃» - p.«λ₂») * Ω 2 = Ω 1 * (p.a₂ * p.K₃) :=
            sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hy1)
          change Ω 2 = Ω 1 / (p.«λ₃» - p.«λ₂») * (p.a₂ * p.K₃)
          rw [div_mul_eq_mul_div, ← hlin, mul_div_cancel_left₀ _ h32]
    · by_cases hx0' : Ω 0 = 0
      · exact Or.inr (Or.inr ⟨Ω 2, by ext i; fin_cases i <;> simp [eqVec3, hx0', hy0]⟩)
      · refine Or.inl ⟨Ω 0 / (p.«λ₃» - p.«λ₁»), ?_⟩
        ext i; fin_cases i
        · simp [eqVec1, div_mul_cancel₀ _ h31]
        · simp [eqVec1, hy0]
        · have heq : Ω 0 * ((p.«λ₃» - p.«λ₁») * Ω 2 - Ω 0 * (p.a₁ * p.K₃)) = 0 := by
            rw [hy0] at hc1; linarith
          have hlin : (p.«λ₃» - p.«λ₁») * Ω 2 = Ω 0 * (p.a₁ * p.K₃) :=
            sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hx0')
          change Ω 2 = Ω 0 / (p.«λ₃» - p.«λ₁») * (p.a₁ * p.K₃)
          rw [div_mul_eq_mul_div, ← hlin, mul_div_cancel_left₀ _ h31]
  · rintro (⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩)
    · rw [Matrix.mulVec_smul, matrixBa_mulVec_eqVec1, map_smul]; simp [cross_self]
    · rw [Matrix.mulVec_smul, matrixBa_mulVec_eqVec2, map_smul]; simp [cross_self]
    · rw [Matrix.mulVec_smul, matrixBa_mulVec_eqVec3, map_smul]; simp [cross_self]

/-- On each constant-energy ellipsoid $\mathcal{E}_\eta$ ($\eta > 0$), the equilibria are
precisely the 6 opposite pairs $\pm \sqrt{\eta / E(v_i)}\,v_i$ for $i = 1, 2, 3$
(lines 605–607). -/
theorem energyEllipsoid_inter_equilibria (p : CarrierRotorBody) {η : ℝ} (hη : 0 < η)
    (Ω : Fin 3 → ℝ) :
    (Ω ∈ energyEllipsoid p η ∧ suslovField p Ω = 0) ↔
      Ω = Real.sqrt (η / suslovEnergy p (eqVec1 p)) • eqVec1 p ∨
      Ω = -(Real.sqrt (η / suslovEnergy p (eqVec1 p)) • eqVec1 p) ∨
      Ω = Real.sqrt (η / suslovEnergy p (eqVec2 p)) • eqVec2 p ∨
      Ω = -(Real.sqrt (η / suslovEnergy p (eqVec2 p)) • eqVec2 p) ∨
      Ω = Real.sqrt (η / suslovEnergy p (eqVec3 p)) • eqVec3 p ∨
      Ω = -(Real.sqrt (η / suslovEnergy p (eqVec3 p)) • eqVec3 p) := by
  have line_iff (v : Fin 3 → ℝ) (hv : 0 < suslovEnergy p v) :
      (suslovEnergy p Ω = η ∧ ∃ c : ℝ, Ω = c • v) ↔
        Ω = Real.sqrt (η / suslovEnergy p v) • v ∨
        Ω = -(Real.sqrt (η / suslovEnergy p v) • v) := by
    constructor
    · rintro ⟨hE, ⟨c, rfl⟩⟩
      rw [suslovEnergy_smul] at hE
      have hsq : c ^ 2 = (Real.sqrt (η / suslovEnergy p v)) ^ 2 := by
        rw [(eq_div_iff hv.ne').mpr hE, Real.sq_sqrt (div_nonneg hη.le hv.le)]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (neg_smul _ _)
    · rintro (rfl | rfl)
      · refine ⟨?_, ⟨Real.sqrt (η / suslovEnergy p v), rfl⟩⟩
        rw [suslovEnergy_smul, Real.sq_sqrt (div_nonneg hη.le hv.le), div_mul_cancel₀ _ hv.ne']
      · refine ⟨?_, ⟨-Real.sqrt (η / suslovEnergy p v), by rw [neg_smul]⟩⟩
        rw [suslovEnergy_neg, suslovEnergy_smul, Real.sq_sqrt (div_nonneg hη.le hv.le),
          div_mul_cancel₀ _ hv.ne']
  rw [suslovField_eq_zero_iff]
  simp only [energyEllipsoid, Set.mem_ofPred_eq]
  rw [and_or_left, and_or_left,
    line_iff _ (suslovEnergy_eqVec1_pos p),
    line_iff _ (suslovEnergy_eqVec2_pos p),
    line_iff _ (suslovEnergy_eqVec3_pos p)]
  tauto

/-- The six equilibrium points on any positive energy ellipsoid $\mathcal{E}_\eta$ ($\eta > 0$)
are pairwise distinct. -/
theorem pairwise_distinct_equilibria_on_ellipsoid (p : CarrierRotorBody) {η : ℝ} (hη : 0 < η) :
    let v₁ := Real.sqrt (η / suslovEnergy p (eqVec1 p)) • eqVec1 p
    let v₂ := Real.sqrt (η / suslovEnergy p (eqVec2 p)) • eqVec2 p
    let v₃ := Real.sqrt (η / suslovEnergy p (eqVec3 p)) • eqVec3 p
    [v₁, -v₁, v₂, -v₂, v₃, -v₃].Nodup := by
  intro v₁ v₂ v₃
  have hr₁ : 0 < Real.sqrt (η / suslovEnergy p (eqVec1 p)) :=
    Real.sqrt_pos.mpr (div_pos hη (suslovEnergy_eqVec1_pos p))
  have hr₂ : 0 < Real.sqrt (η / suslovEnergy p (eqVec2 p)) :=
    Real.sqrt_pos.mpr (div_pos hη (suslovEnergy_eqVec2_pos p))
  have hr₃ : 0 < Real.sqrt (η / suslovEnergy p (eqVec3 p)) :=
    Real.sqrt_pos.mpr (div_pos hη (suslovEnergy_eqVec3_pos p))
  have h10 : v₁ 0 ≠ 0 := mul_ne_zero hr₁.ne'
    (sub_ne_zero.mpr (p.«λ₃_lt_λ₂».trans p.«λ₂_lt_λ₁»).ne)
  have h21 : v₂ 1 ≠ 0 := mul_ne_zero hr₂.ne' (sub_ne_zero.mpr p.«λ₃_lt_λ₂».ne)
  have h32 : v₃ 2 ≠ 0 := mul_ne_zero hr₃.ne' one_ne_zero
  have hv1_1 : v₁ 1 = 0 := by simp [v₁, eqVec1]
  have hv2_0 : v₂ 0 = 0 := by simp [v₂, eqVec2]
  have hv3_0 : v₃ 0 = 0 := by simp [v₃, eqVec3]
  have hv3_1 : v₃ 1 = 0 := by simp [v₃, eqVec3]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, not_false⟩ <;>
    intro h <;>
    first
    | exact h10 (by have h0 := congrFun h 0; simp [hv2_0, hv3_0] at h0; linarith)
    | exact h21 (by have h1 := congrFun h 1; simp [hv3_1] at h1; linarith)
    | exact h32 (by have h2 := congrFun h 2; simp at h2; linarith)

end Papers.arxiv_2404_14156
