module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Ferdinand Thein, "On the
   relation between approaches for boundary feedback control of hyperbolic systems",
   arXiv:2401.14137, https://arxiv.org/abs/2401.14137, DOI:
   https://doi.org/10.1016/j.ejcon.2025.101182. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14137.MatrixSqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Box
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Generic LMI Framework and Box Divergence Dissipation for Symmetric Hyperbolic Systems

Formalizes Section 2 (`\label{sec:lmi_ansatz}`) of Herty and Thein (arXiv:2401.14137):
1. The symmetric part $\mathbf{B}^{sym} = \frac{1}{2}(\mathbf{B} + \mathbf{B}^T)$ and the
   LMI remainder matrix
   $\mathcal{R}(\mathbf{x}) = \sum_{k=1}^d \partial_{x_k}\mathbf{A}^{(k)}(\mathbf{x}) -
   2\mathbf{B}^{sym}(\mathbf{x})$.
2. Feasible Lyapunov potentials (`\label{cond:feas_potential}`), the homogeneous control LMI
   (`\label{ineq:control_LMI}`), the modified control LMI (`\label{ineq:control_LMI2}`), and
   the gradient-scaling implication $\mu(\mathbf{x}) = -C\overline{\mu}(\mathbf{x})$.
3. The weighted $L^2$ Lyapunov functional $L_1(t)$ (`\label{eq:lyapunov_gen}`), the pointwise
   quadratic energy balance along classical solutions of
   $\partial_t \mathbf{w} + \sum_{k=1}^d \mathbf{A}^{(k)}(\mathbf{x})\partial_{x_k}\mathbf{w} +
   \mathbf{B}(\mathbf{x})\mathbf{w} = 0$, and exponential decay $L_1(t) \le L_1(0) e^{-Ct}$ on
   box domains $\Omega = [\mathbf{a}, \mathbf{b}]$ via Mathlib's divergence theorem
   (`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'`) and
   `TauCeti.boxBoundarySum`.

## Main declarations

- `Papers.«arxiv-2401.14137».symmPart`, `Papers.«arxiv-2401.14137».lmiRemainder`: symmetric part
  and modified LMI remainder matrix.
- `Papers.«arxiv-2401.14137».IsFeasibleLyapunovPotential`,
  `Papers.«arxiv-2401.14137».IsHomogeneousLMIFeasible`,
  `Papers.«arxiv-2401.14137».IsModifiedLMIFeasible`,
  `Papers.«arxiv-2401.14137».feasiblePotential_implies_homogeneousLMI`: LMI feasibility predicates
  and scaling theorem.
- `Papers.«arxiv-2401.14137».lyapunovL1`, `Papers.«arxiv-2401.14137».energyFlux`,
  `Papers.«arxiv-2401.14137».pointwise_energy_balance`,
  `Papers.«arxiv-2401.14137».lyapunovL1_exp_decay_box_Ico`,
  `Papers.«arxiv-2401.14137».lyapunovL1_exp_decay_box`: weighted $L^2$ Lyapunov functional,
  pointwise dissipation identity, and exponential decay via the divergence theorem.

## Source correspondence

- `main.tex` (`\label{sec:lmi_ansatz}`, lines 145–206;
  energy balance and boundary integral, lines 365–370).
-/

public section

namespace Papers.arxiv_2401_14137

open Matrix MeasureTheory Set Topology

section GenericLMI

/-- The symmetric part $\mathbf{B}^{sym} = \frac{1}{2}(\mathbf{B} + \mathbf{B}^T)$ of a real
square matrix. -/
noncomputable def symmPart {n : Type*} (B : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (B + Bᵀ)

theorem symmPart_def {n : Type*} (B : Matrix n n ℝ) :
    symmPart B = (1 / 2 : ℝ) • (B + Bᵀ) := by
  rw [symmPart]

@[simp]
theorem symmPart_apply {n : Type*} (B : Matrix n n ℝ) (i j : n) :
    symmPart B i j = (1 / 2 : ℝ) * (B i j + B j i) := by
  simp [symmPart]

/-- `symmPart B` is symmetric. -/
theorem isSymm_symmPart {n : Type*} (B : Matrix n n ℝ) : (symmPart B).IsSymm := by
  ext i j
  simp [add_comm]

/-- Scaling `symmPart B` by `2` recovers `B + Bᵀ`. -/
theorem two_smul_symmPart {n : Type*} (B : Matrix n n ℝ) :
    (2 : ℝ) • symmPart B = B + Bᵀ := by
  ext i j
  simp [symmPart]
  ring

/-- The quadratic form of `symmPart B` agrees with that of `B`:
$\mathbf{w}^T \mathbf{B}^{sym} \mathbf{w} = \mathbf{w}^T \mathbf{B} \mathbf{w}$. -/
theorem dotProduct_symmPart_mulVec {n : Type*} [Fintype n] (B : Matrix n n ℝ) (w : n → ℝ) :
    w ⬝ᵥ (symmPart B *ᵥ w) = w ⬝ᵥ (B *ᵥ w) := by
  have hBt : w ⬝ᵥ (Bᵀ *ᵥ w) = w ⬝ᵥ (B *ᵥ w) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  simp only [symmPart, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul, hBt]
  ring

/-- The LMI remainder matrix
$\mathcal{R}(\mathbf{x}) := \sum_{k=1}^d \partial_{x_k}\mathbf{A}^{(k)}(\mathbf{x}) -
2\mathbf{B}^{sym}(\mathbf{x})$. -/
noncomputable def lmiRemainder {d : ℕ} {n : Type*}
    (dA : Fin d → Matrix n n ℝ) (B : Matrix n n ℝ) : Matrix n n ℝ :=
  (∑ k, dA k) - (2 : ℝ) • symmPart B

theorem lmiRemainder_def {d : ℕ} {n : Type*}
    (dA : Fin d → Matrix n n ℝ) (B : Matrix n n ℝ) :
    lmiRemainder dA B = (∑ k, dA k) - (2 : ℝ) • symmPart B := by
  rw [lmiRemainder]

/-- When the flux Jacobians have zero spatial derivatives, `lmiRemainder` reduces to
$-(\mathbf{B} + \mathbf{B}^T)$. -/
theorem lmiRemainder_zero_dA {d : ℕ} {n : Type*} (B : Matrix n n ℝ) :
    lmiRemainder (fun _ : Fin d ↦ (0 : Matrix n n ℝ)) B = -(B + Bᵀ) := by
  rw [lmiRemainder_def, Finset.sum_const_zero, zero_sub, two_smul_symmPart]

/-- Feasibility condition (`\label{cond:feas_potential}`) for a Lyapunov potential gradient
$\overline{\mathbf{m}} = \nabla\overline{\mu}$:
$-\mathbf{Id} + \sum_{k=1}^d \overline{m}_k(\mathbf{x})\mathbf{A}^{(k)}(\mathbf{x}) \ge 0$ on
$\Omega$. -/
def IsFeasibleLyapunovPotential {d : ℕ} {n : Type*} [DecidableEq n]
    (A : (Fin d → ℝ) → Fin d → Matrix n n ℝ) (mBar : (Fin d → ℝ) → Fin d → ℝ)
    (Ω : Set (Fin d → ℝ)) : Prop :=
  ∀ x ∈ Ω, (-1 + ∑ k, mBar x k • A x k).PosSemidef

theorem isFeasibleLyapunovPotential_def {d : ℕ} {n : Type*} [DecidableEq n]
    (A : (Fin d → ℝ) → Fin d → Matrix n n ℝ) (mBar : (Fin d → ℝ) → Fin d → ℝ)
    (Ω : Set (Fin d → ℝ)) :
    IsFeasibleLyapunovPotential A mBar Ω ↔
      ∀ x ∈ Ω, (-1 + ∑ k, mBar x k • A x k).PosSemidef :=
  Iff.rfl

/-- Homogeneous control LMI (`\label{ineq:control_LMI}`): $C > 0$ and
$C\mathbf{Id} + \sum_{k=1}^d m_k(\mathbf{x})\mathbf{A}^{(k)}(\mathbf{x}) \le 0$ on $\Omega$. -/
def IsHomogeneousLMIFeasible {d : ℕ} {n : Type*} [DecidableEq n]
    (A : (Fin d → ℝ) → Fin d → Matrix n n ℝ) (m : (Fin d → ℝ) → Fin d → ℝ)
    (Ω : Set (Fin d → ℝ)) (C : ℝ) : Prop :=
  0 < C ∧ ∀ x ∈ Ω, (-(C • (1 : Matrix n n ℝ) + ∑ k, m x k • A x k)).PosSemidef

theorem isHomogeneousLMIFeasible_def {d : ℕ} {n : Type*} [DecidableEq n]
    (A : (Fin d → ℝ) → Fin d → Matrix n n ℝ) (m : (Fin d → ℝ) → Fin d → ℝ)
    (Ω : Set (Fin d → ℝ)) (C : ℝ) :
    IsHomogeneousLMIFeasible A m Ω C ↔
      0 < C ∧ ∀ x ∈ Ω, (-(C • (1 : Matrix n n ℝ) + ∑ k, m x k • A x k)).PosSemidef :=
  Iff.rfl

/-- Modified control LMI (`\label{ineq:control_LMI2}`) including the remainder term
$\mathcal{R}(\mathbf{x})$: $C > 0$ and
$C\mathbf{Id} + \mathcal{R}(\mathbf{x}) + \sum_{k=1}^d m_k(\mathbf{x})\mathbf{A}^{(k)}(\mathbf{x})
\le 0$ on $\Omega$. -/
def IsModifiedLMIFeasible {d : ℕ} {n : Type*} [DecidableEq n]
    (A : (Fin d → ℝ) → Fin d → Matrix n n ℝ) (R : (Fin d → ℝ) → Matrix n n ℝ)
    (m : (Fin d → ℝ) → Fin d → ℝ) (Ω : Set (Fin d → ℝ)) (C : ℝ) : Prop :=
  0 < C ∧ ∀ x ∈ Ω, (-(C • (1 : Matrix n n ℝ) + R x + ∑ k, m x k • A x k)).PosSemidef

theorem isModifiedLMIFeasible_def {d : ℕ} {n : Type*} [DecidableEq n]
    (A : (Fin d → ℝ) → Fin d → Matrix n n ℝ) (R : (Fin d → ℝ) → Matrix n n ℝ)
    (m : (Fin d → ℝ) → Fin d → ℝ) (Ω : Set (Fin d → ℝ)) (C : ℝ) :
    IsModifiedLMIFeasible A R m Ω C ↔
      0 < C ∧ ∀ x ∈ Ω, (-(C • (1 : Matrix n n ℝ) + R x + ∑ k, m x k • A x k)).PosSemidef :=
  Iff.rfl

/-- With zero remainder $\mathcal{R} \equiv 0$, the modified LMI reduces to the homogeneous LMI. -/
theorem isModifiedLMIFeasible_zero_remainder_iff {d : ℕ} {n : Type*} [DecidableEq n]
    (A : (Fin d → ℝ) → Fin d → Matrix n n ℝ) (m : (Fin d → ℝ) → Fin d → ℝ)
    (Ω : Set (Fin d → ℝ)) (C : ℝ) :
    IsModifiedLMIFeasible A (fun _ ↦ 0) m Ω C ↔ IsHomogeneousLMIFeasible A m Ω C := by
  simp [IsModifiedLMIFeasible, IsHomogeneousLMIFeasible]

/-- If $\overline{\mathbf{m}}$ is a feasible Lyapunov potential gradient and $C > 0$, then
$\mathbf{m} = -C\overline{\mathbf{m}}$ satisfies the homogeneous LMI
(`\label{ineq:control_LMI}`). -/
theorem feasiblePotential_implies_homogeneousLMI {d : ℕ} {n : Type*} [DecidableEq n]
    {A : (Fin d → ℝ) → Fin d → Matrix n n ℝ} {mBar : (Fin d → ℝ) → Fin d → ℝ}
    {Ω : Set (Fin d → ℝ)} {C : ℝ}
    (hfeas : IsFeasibleLyapunovPotential A mBar Ω) (hC : 0 < C) :
    IsHomogeneousLMIFeasible A (fun x k ↦ -C * mBar x k) Ω C := by
  refine ⟨hC, fun x hx ↦ ?_⟩
  have hscaled : (C • (-1 + ∑ k, mBar x k • A x k)).PosSemidef :=
    (hfeas x hx).smul (le_of_lt hC)
  have heq : -(C • (1 : Matrix n n ℝ) + ∑ k, (-C * mBar x k) • A x k) =
      C • (-1 + ∑ k, mBar x k • A x k) := by
    ext i j
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, neg_add, mul_add, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine congr_arg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun k _ ↦ by ring)
  rw [heq]
  exact hscaled

/-- Scaling $\mu(\mathbf{x}) = -C\overline{\mu}(\mathbf{x})$ scales each Fréchet derivative
$\nabla\overline{\mu}(\mathbf{x})$ to $-C\nabla\overline{\mu}(\mathbf{x})$. -/
theorem scaledPotential_hasFDerivAt {d : ℕ}
    {μBar : (Fin d → ℝ) → ℝ} {DμBar : (Fin d → ℝ) →L[ℝ] ℝ}
    (x : Fin d → ℝ) (C : ℝ) (hμ : HasFDerivAt μBar DμBar x) :
    HasFDerivAt (fun y ↦ -C * μBar y) ((-C) • DμBar) x :=
  hμ.const_smul (-C)

/-- Weighted $L^2$ Lyapunov functional (`\label{eq:lyapunov_gen}`):
$L_1(t) = \int_\Omega \mathbf{w}(t,\mathbf{x})^T \mathbf{w}(t,\mathbf{x})\exp(\mu(\mathbf{x}))\,
\mathrm{d}\mathbf{x}$. -/
noncomputable def lyapunovL1 {d : ℕ} {ι : Type*} [Fintype ι]
    (Ω : Set (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    (w : ℝ → (Fin d → ℝ) → ι → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ω, (w t x ⬝ᵥ w t x) * Real.exp (μ x)

theorem lyapunovL1_def {d : ℕ} {ι : Type*} [Fintype ι]
    (Ω : Set (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    (w : ℝ → (Fin d → ℝ) → ι → ℝ) (t : ℝ) :
    lyapunovL1 Ω μ w t = ∫ x in Ω, (w t x ⬝ᵥ w t x) * Real.exp (μ x) := by
  rw [lyapunovL1]

/-- The weighted Lyapunov functional `lyapunovL1` is always nonnegative. -/
theorem lyapunovL1_nonneg {d : ℕ} {ι : Type*} [Fintype ι]
    (Ω : Set (Fin d → ℝ)) (μ : (Fin d → ℝ) → ℝ)
    (w : ℝ → (Fin d → ℝ) → ι → ℝ) (t : ℝ) :
    0 ≤ lyapunovL1 Ω μ w t := by
  refine integral_nonneg fun x ↦ ?_
  have hdot : 0 ≤ w t x ⬝ᵥ w t x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  exact mul_nonneg hdot (Real.exp_nonneg _)

/-- Spatial energy flux field $\mathcal{A}_k(\mathbf{x}) =
\mathbf{u}(\mathbf{x})^T \mathbf{A}^{(k)}(\mathbf{x})\mathbf{u}(\mathbf{x})\exp(\mu(\mathbf{x}))$
entering the divergence term of $\frac{\mathrm{d}}{\mathrm{d}t} L_1(t)$. -/
noncomputable def energyFlux {d : ℕ} {ι : Type*} [Fintype ι]
    (A : (Fin d → ℝ) → Fin d → Matrix ι ι ℝ) (μ : (Fin d → ℝ) → ℝ)
    (u : (Fin d → ℝ) → ι → ℝ) (k : Fin d) (x : Fin d → ℝ) : ℝ :=
  (u x ⬝ᵥ (A x k *ᵥ u x)) * Real.exp (μ x)

theorem energyFlux_def {d : ℕ} {ι : Type*} [Fintype ι]
    (A : (Fin d → ℝ) → Fin d → Matrix ι ι ℝ) (μ : (Fin d → ℝ) → ℝ)
    (u : (Fin d → ℝ) → ι → ℝ) (k : Fin d) (x : Fin d → ℝ) :
    energyFlux A μ u k x = (u x ⬝ᵥ (A x k *ᵥ u x)) * Real.exp (μ x) := by
  rw [energyFlux]

/-- Algebraic energy identity: if
$\mathbf{w}_t + \sum_{k=1}^d \mathbf{A}^{(k)}\mathbf{w}_{x_k} + \mathbf{B}\mathbf{w} = 0$, then
$2(\mathbf{w}\cdot\mathbf{w}_t)e^\mu = -\sum_{k=1}^d \left(2\mathbf{w}^T\mathbf{A}^{(k)}
\mathbf{w}_{x_k} + \mathbf{w}^T(\partial_{x_k}\mathbf{A}^{(k)})\mathbf{w} + m_k\mathbf{w}^T
\mathbf{A}^{(k)}\mathbf{w}\right)e^\mu + \mathbf{w}^T\left(\mathcal{R} + \sum_{k=1}^d m_k
\mathbf{A}^{(k)}\right)\mathbf{w}\,e^\mu$. -/
theorem pointwise_energy_algebraic {d : ℕ} {ι : Type*} [Fintype ι]
    {A dA : Fin d → Matrix ι ι ℝ} {B : Matrix ι ι ℝ}
    {m : Fin d → ℝ} {μx : ℝ} {w wt : ι → ℝ} {wx : Fin d → ι → ℝ}
    (hpde : wt + ∑ k, A k *ᵥ wx k + B *ᵥ w = 0) :
    2 * (w ⬝ᵥ wt) * Real.exp μx =
      -(∑ k, (2 * (w ⬝ᵥ (A k *ᵥ wx k)) + w ⬝ᵥ (dA k *ᵥ w) +
          m k * (w ⬝ᵥ (A k *ᵥ w))) * Real.exp μx) +
        (w ⬝ᵥ ((lmiRemainder dA B + ∑ k, m k • A k) *ᵥ w)) * Real.exp μx := by
  have hpde' : wt + ((∑ k, A k *ᵥ wx k) + B *ᵥ w) = 0 := by
    rw [← add_assoc]
    exact hpde
  have hwt : wt = -(∑ k, A k *ᵥ wx k + B *ᵥ w) := eq_neg_of_add_eq_zero_left hpde'
  have hlhs : 2 * (w ⬝ᵥ wt) =
      -2 * (∑ k, w ⬝ᵥ (A k *ᵥ wx k)) - 2 * (w ⬝ᵥ (symmPart B *ᵥ w)) := by
    rw [hwt, dotProduct_neg, dotProduct_add, dotProduct_sum, dotProduct_symmPart_mulVec]
    ring
  have hrem : w ⬝ᵥ ((lmiRemainder dA B + ∑ k, m k • A k) *ᵥ w) =
      (∑ k, w ⬝ᵥ (dA k *ᵥ w)) - 2 * (w ⬝ᵥ (symmPart B *ᵥ w)) +
        ∑ k, m k * (w ⬝ᵥ (A k *ᵥ w)) := by
    simp only [lmiRemainder, sub_add_eq_add_sub, add_mulVec, sub_mulVec, smul_mulVec, sum_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  rw [hlhs, hrem, ← Finset.sum_mul]
  simp only [Finset.sum_add_distrib]
  rw [← Finset.mul_sum]
  ring

private noncomputable def energyFluxDeriv {d : ℕ} {ι : Type*} [Fintype ι]
    (Ak : Matrix ι ι ℝ) (DAk : ι → ι → (Fin d → ℝ) →L[ℝ] ℝ)
    (μx : ℝ) (Dμ : (Fin d → ℝ) →L[ℝ] ℝ)
    (ux : ι → ℝ) (Du : (Fin d → ℝ) →L[ℝ] ι → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  let dq : (Fin d → ℝ) →L[ℝ] ℝ :=
    ∑ i : ι, ∑ j : ι,
      (ux i • (Ak i j • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).comp Du) +
          ux j • DAk i j) +
        (Ak i j * ux j) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp Du))
  Real.exp μx • dq + (ux ⬝ᵥ (Ak *ᵥ ux) * Real.exp μx) • Dμ

private lemma hasFDerivAt_energyFlux {d : ℕ} {ι : Type*} [Fintype ι]
    {A : (Fin d → ℝ) → Fin d → Matrix ι ι ℝ} {μ : (Fin d → ℝ) → ℝ}
    {u : (Fin d → ℝ) → ι → ℝ} {x : Fin d → ℝ} {k : Fin d}
    {DAk : ι → ι → (Fin d → ℝ) →L[ℝ] ℝ}
    {Dμ : (Fin d → ℝ) →L[ℝ] ℝ} {Du : (Fin d → ℝ) →L[ℝ] ι → ℝ}
    (hA : ∀ i j : ι, HasFDerivAt (fun y ↦ A y k i j) (DAk i j) x)
    (hμ : HasFDerivAt μ Dμ x)
    (hu : HasFDerivAt u Du x) :
    HasFDerivAt (energyFlux A μ u k) (energyFluxDeriv (A x k) DAk (μ x) Dμ (u x) Du) x := by
  have hui : ∀ i : ι,
      HasFDerivAt (fun y ↦ u y i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp Du) x :=
    fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.comp x hu
  have hq : HasFDerivAt (fun y ↦ u y ⬝ᵥ (A y k *ᵥ u y))
      (∑ i : ι, ∑ j : ι,
        (u x i • (A x k i j •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).comp Du) +
            u x j • DAk i j) +
          (A x k i j * u x j) •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp Du))) x := by
    have hterm : ∀ i j : ι,
        HasFDerivAt (fun y ↦ u y i * (A y k i j * u y j))
          (u x i • (A x k i j •
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).comp Du) +
              u x j • DAk i j) +
            (A x k i j * u x j) •
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp Du)) x :=
      fun i j ↦ (hui i).mul ((hA i j).mul (hui j))
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm i j
    convert hsum using 1
    ext y
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hprod := hq.mul hμ.exp
  unfold energyFlux
  convert hprod using 1
  ext v
  simp only [energyFluxDeriv, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma energyFluxDeriv_apply_single {d : ℕ} {ι : Type*} [Fintype ι]
    {Ak : Matrix ι ι ℝ} (hSymm : Ak.IsSymm)
    (DAk : ι → ι → (Fin d → ℝ) →L[ℝ] ℝ) (μx : ℝ) (Dμ : (Fin d → ℝ) →L[ℝ] ℝ)
    (ux : ι → ℝ) (Du : (Fin d → ℝ) →L[ℝ] ι → ℝ) (k : Fin d) :
    energyFluxDeriv Ak DAk μx Dμ ux Du (Pi.single k 1) =
      (2 * (ux ⬝ᵥ (Ak *ᵥ Du (Pi.single k 1))) +
        ux ⬝ᵥ (Matrix.of (fun i j ↦ DAk i j (Pi.single k 1)) *ᵥ ux) +
        Dμ (Pi.single k 1) * (ux ⬝ᵥ (Ak *ᵥ ux))) * Real.exp μx := by
  have hsym : Du (Pi.single k 1) ⬝ᵥ (Ak *ᵥ ux) = ux ⬝ᵥ (Ak *ᵥ Du (Pi.single k 1)) := by
    rw [dotProduct_mulVec, ← vecMul_transpose, hSymm.eq, dotProduct_comm]
  have hsum :
      (∑ i : ι, ∑ j : ι,
        (ux i • (Ak i j • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).comp Du) +
            ux j • DAk i j) +
          (Ak i j * ux j) •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp Du)))
          (Pi.single k 1) =
        2 * (ux ⬝ᵥ (Ak *ᵥ Du (Pi.single k 1))) +
          ux ⬝ᵥ (Matrix.of (fun i j ↦ DAk i j (Pi.single k 1)) *ᵥ ux) := by
    simp only [sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hs1 : ∑ i : ι, ∑ j : ι, Du (Pi.single k 1) i * (Ak i j * ux j) =
        Du (Pi.single k 1) ⬝ᵥ (Ak *ᵥ ux) := by
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hs2 : ∑ i : ι, ∑ j : ι, ux i * (DAk i j (Pi.single k 1) * ux j) =
        ux ⬝ᵥ (Matrix.of (fun i j ↦ DAk i j (Pi.single k 1)) *ᵥ ux) := by
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hs3 : ∑ i : ι, ∑ j : ι, ux i * (Ak i j * Du (Pi.single k 1) j) =
        ux ⬝ᵥ (Ak *ᵥ Du (Pi.single k 1)) := by
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hrewrite :
        ∑ i : ι, ∑ j : ι,
          (ux i * (Ak i j * Du (Pi.single k 1) j + ux j * DAk i j (Pi.single k 1)) +
            Ak i j * ux j * Du (Pi.single k 1) i) =
          (∑ i : ι, ∑ j : ι, Du (Pi.single k 1) i * (Ak i j * ux j)) +
            (∑ i : ι, ∑ j : ι, ux i * (DAk i j (Pi.single k 1) * ux j)) +
            (∑ i : ι, ∑ j : ι, ux i * (Ak i j * Du (Pi.single k 1) j)) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hrewrite, hs1, hs2, hs3, hsym]
    ring
  simp only [energyFluxDeriv, add_apply, smul_apply, smul_eq_mul, hsum]
  ring

private lemma hasDerivAt_quadForm_const_exp {ι : Type*} [Fintype ι]
    {w_t wt : ι → ℝ} (μx : ℝ) {wf : ℝ → ι → ℝ} {t : ℝ}
    (hw : HasDerivAt wf wt t) (hw0 : wf t = w_t) :
    HasDerivAt (fun s ↦ (wf s ⬝ᵥ wf s) * Real.exp μx)
      (2 * (w_t ⬝ᵥ wt) * Real.exp μx) t := by
  have hwi : ∀ i : ι, HasDerivAt (fun s ↦ wf s i) (wt i) t := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hw
  have hnorm : HasDerivAt (fun s ↦ wf s ⬝ᵥ wf s) (2 * (w_t ⬝ᵥ wt)) t := by
    have hterm : ∀ i : ι, HasDerivAt (fun s ↦ wf s i * wf s i) (2 * (w_t i * wt i)) t := by
      intro i
      convert (hwi i).mul (hwi i) using 1
      simp only [hw0]
      ring
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
    have heq : (∑ i : ι, 2 * (w_t i * wt i)) = 2 * (w_t ⬝ᵥ wt) := by
      simp [dotProduct, Finset.mul_sum]
    rw [heq] at hsum
    exact hsum
  exact hnorm.mul_const (Real.exp μx)

/-- Pointwise quadratic dissipation identity (`\label{sec:lmi_ansatz}`, lines 184–205) for a
classical solution $\mathbf{w}$ of
$\partial_t \mathbf{w} + \sum_{k=1}^d \mathbf{A}^{(k)}(\mathbf{x})\partial_{x_k}\mathbf{w} +
\mathbf{B}(\mathbf{x})\mathbf{w} = 0$: the time derivative of $\|\mathbf{w}(t,\mathbf{x})\|^2
e^{\mu(\mathbf{x})}$ equals $-\nabla\cdot \mathcal{A}(t,\mathbf{x}) +
\mathbf{w}^T(\mathcal{R}(\mathbf{x}) + \sum_{k=1}^d m_k(\mathbf{x})\mathbf{A}^{(k)}(\mathbf{x}))
\mathbf{w}\,e^{\mu(\mathbf{x})}$. -/
theorem pointwise_energy_balance {d : ℕ} {ι : Type*} [Fintype ι]
    {A : (Fin d → ℝ) → Fin d → Matrix ι ι ℝ} {B : (Fin d → ℝ) → Matrix ι ι ℝ}
    {μ : (Fin d → ℝ) → ℝ} {w : ℝ → (Fin d → ℝ) → ι → ℝ}
    {wt : ι → ℝ} {Dw : (Fin d → ℝ) →L[ℝ] ι → ℝ}
    {DA : Fin d → ι → ι → (Fin d → ℝ) →L[ℝ] ℝ} {Dμ : (Fin d → ℝ) →L[ℝ] ℝ}
    {t : ℝ} {x : Fin d → ℝ}
    (hAsymm : ∀ k : Fin d, (A x k).IsSymm)
    (hAdiff : ∀ (k : Fin d) (i j : ι), HasFDerivAt (fun y ↦ A y k i j) (DA k i j) x)
    (hw_t : HasDerivAt (fun s ↦ w s x) wt t)
    (hw_x : HasFDerivAt (w t) Dw x)
    (hμ_x : HasFDerivAt μ Dμ x)
    (hpde : wt + ∑ k, A x k *ᵥ Dw (Pi.single k 1) + B x *ᵥ w t x = 0) :
    ∃ DF : Fin d → (Fin d → ℝ) →L[ℝ] ℝ,
      (∀ k : Fin d, HasFDerivAt (energyFlux A μ (w t) k) (DF k) x) ∧
      HasDerivAt (fun s ↦ (w s x ⬝ᵥ w s x) * Real.exp (μ x))
        (-(∑ k, DF k (Pi.single k 1)) +
          (w t x ⬝ᵥ
            ((lmiRemainder (fun k ↦ Matrix.of fun i j ↦ DA k i j (Pi.single k 1)) (B x) +
              ∑ k, Dμ (Pi.single k 1) • A x k) *ᵥ w t x)) * Real.exp (μ x)) t := by
  refine ⟨fun k ↦ energyFluxDeriv (A x k) (DA k) (μ x) Dμ (w t x) Dw,
    fun k ↦ hasFDerivAt_energyFlux (hAdiff k) hμ_x hw_x, ?_⟩
  have htime := hasDerivAt_quadForm_const_exp (μ x) hw_t rfl
  have halg := pointwise_energy_algebraic
    (dA := fun k ↦ Matrix.of fun i j ↦ DA k i j (Pi.single k 1))
    (m := fun k ↦ Dμ (Pi.single k 1)) (μx := μ x) hpde
  have hdiv : (∑ k, energyFluxDeriv (A x k) (DA k) (μ x) Dμ (w t x) Dw (Pi.single k 1)) =
      ∑ k, (2 * (w t x ⬝ᵥ (A x k *ᵥ Dw (Pi.single k 1))) +
        w t x ⬝ᵥ (Matrix.of (fun i j ↦ DA k i j (Pi.single k 1)) *ᵥ w t x) +
        Dμ (Pi.single k 1) * (w t x ⬝ᵥ (A x k *ᵥ w t x))) * Real.exp (μ x) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact energyFluxDeriv_apply_single (hAsymm k) (DA k) (μ x) Dμ (w t x) Dw k
  rw [hdiv, ← halg]
  exact htime

private lemma continuousWithinAt_lyapunovL1_zero {d : ℕ} {ι : Type*} [Fintype ι]
    {a b : Fin (d + 1) → ℝ} {T : ℝ} (hT : 0 < T)
    {μ : (Fin (d + 1) → ℝ) → ℝ} {w : ℝ → (Fin (d + 1) → ℝ) → ι → ℝ}
    (hμ_cont : ContinuousOn μ (Icc a b))
    (hw_cont : ContinuousOn (fun p : ℝ × (Fin (d + 1) → ℝ) ↦ w p.1 p.2) (Ico 0 T ×ˢ Icc a b)) :
    ContinuousWithinAt (lyapunovL1 (Icc a b) μ w) (Ico 0 T) 0 := by
  have hK : IsCompact (Icc (0 : ℝ) (T / 2) ×ˢ Icc a b) :=
    isCompact_Icc.prod isCompact_Icc
  have hsub : Icc (0 : ℝ) (T / 2) ×ˢ Icc a b ⊆ Ico 0 T ×ˢ Icc a b := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    exact ⟨⟨hs.1, by linarith [hs.2]⟩, hx⟩
  let g : ℝ × (Fin (d + 1) → ℝ) → ℝ := fun p ↦ (w p.1 p.2 ⬝ᵥ w p.1 p.2) * Real.exp (μ p.2)
  have hg_cont_ico : ContinuousOn g (Ico 0 T ×ˢ Icc a b) := by
    have hdot : ContinuousOn (fun p : ℝ × (Fin (d + 1) → ℝ) ↦ w p.1 p.2 ⬝ᵥ w p.1 p.2)
        (Ico 0 T ×ˢ Icc a b) := by
      simp only [dotProduct]
      refine continuousOn_finsetSum _ fun i _ ↦ ?_
      have hi : ContinuousOn (fun p : ℝ × (Fin (d + 1) → ℝ) ↦ w p.1 p.2 i) (Ico 0 T ×ˢ Icc a b) :=
        (continuous_apply i).comp_continuousOn hw_cont
      exact hi.mul hi
    have hexp : ContinuousOn (fun p : ℝ × (Fin (d + 1) → ℝ) ↦ Real.exp (μ p.2))
        (Ico 0 T ×ˢ Icc a b) :=
      Real.continuous_exp.comp_continuousOn
        (hμ_cont.comp continuous_snd.continuousOn (fun _ h ↦ h.2))
    exact hdot.mul hexp
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) (T / 2) ×ˢ Icc a b) := hg_cont_ico.mono hsub
  obtain ⟨M, hM⟩ := hK.bddAbove_image hg_cont
  have hint_const : Integrable (fun _ : Fin (d + 1) → ℝ ↦ M) (volume.restrict (Icc a b)) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hmem : Ico 0 (T / 2) ∈ 𝓝[Ico 0 T] (0 : ℝ) := by
    rw [mem_nhdsWithin]
    refine ⟨Iio (T / 2), isOpen_Iio, half_pos hT, fun s hs ↦ ⟨hs.2.1, hs.1⟩⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_ hint_const ?_
  · filter_upwards [hmem] with s hs
    have hsc : ContinuousOn (fun x ↦ g (s, x)) (Icc a b) :=
      hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx ↦ ⟨⟨hs.1, hs.2.le⟩, hx⟩)
    exact hsc.aestronglyMeasurable measurableSet_Icc
  · filter_upwards [hmem] with s hs
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun x hx ↦ ?_)
    have hnn : 0 ≤ g (s, x) :=
      mul_nonneg (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _) (Real.exp_nonneg _)
    have hle : g (s, x) ≤ M := hM ⟨(s, x), ⟨⟨hs.1, hs.2.le⟩, hx⟩, rfl⟩
    rw [Real.norm_of_nonneg hnn]
    exact hle
  · refine (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun x hx ↦ ?_)
    exact (hg_cont_ico.continuousWithinAt ⟨Set.left_mem_Ico.mpr hT, hx⟩).comp
      (continuous_id.prodMk continuous_const).continuousWithinAt (fun s hs ↦ ⟨hs, hx⟩)

/-- Integral dissipation and exponential decay (`[Herty2023a, Thm. 2.4]`, lines 205, 365–370, 410)
on any rectangular box $\Omega = [\mathbf{a}, \mathbf{b}] \subset \mathbb{R}^{d+1}$ and time
interval $[0, T)$: if the modified LMI (`\label{ineq:control_LMI2}`) holds on $\Omega$ with decay
rate $C > 0$, $\mathbf{w}$ is a classical solution of
$\partial_t\mathbf{w} + \sum_{k=1}^{d+1} \mathbf{A}^{(k)}\partial_{x_k}\mathbf{w} +
\mathbf{B}\mathbf{w} = 0$, and the boundary flux `TauCeti.boxBoundarySum a b` is nonnegative on
$[0, T)$, then $L_1(t) \le L_1(0) e^{-Ct}$ for all $t \in [0, T)$. -/
theorem lyapunovL1_exp_decay_box_Ico {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : Fin (d + 1) → ℝ} (hab : a ≤ b) {T : ℝ} (hT : 0 < T)
    {A : (Fin (d + 1) → ℝ) → Fin (d + 1) → Matrix ι ι ℝ}
    {DA : (Fin (d + 1) → ℝ) → Fin (d + 1) → ι → ι → (Fin (d + 1) → ℝ) →L[ℝ] ℝ}
    {B : (Fin (d + 1) → ℝ) → Matrix ι ι ℝ}
    {μ : (Fin (d + 1) → ℝ) → ℝ} {Dμ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) →L[ℝ] ℝ}
    {C : ℝ} {w wt : ℝ → (Fin (d + 1) → ℝ) → ι → ℝ}
    {Dw : ℝ → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) →L[ℝ] ι → ℝ}
    (hLMI : IsModifiedLMIFeasible A
      (fun x ↦ lmiRemainder
        (fun k ↦ Matrix.of fun i j ↦ DA x k i j (Pi.single k 1)) (B x))
      (fun x k ↦ Dμ x (Pi.single k 1)) (Icc a b) C)
    (hAsymm : ∀ x ∈ Icc a b, ∀ k : Fin (d + 1), (A x k).IsSymm)
    (hA_cont : ∀ (k : Fin (d + 1)) (i j : ι), ContinuousOn (fun x ↦ A x k i j) (Icc a b))
    (hA_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)),
      ∀ (k : Fin (d + 1)) (i j : ι), HasFDerivAt (fun y ↦ A y k i j) (DA x k i j) x)
    (hμ_cont : ContinuousOn μ (Icc a b))
    (hμ_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)),
      HasFDerivAt μ (Dμ x) x)
    (hw_cont : ContinuousOn (fun p : ℝ × (Fin (d + 1) → ℝ) ↦ w p.1 p.2) (Ico 0 T ×ˢ Icc a b))
    (hw_x : ∀ t ∈ Set.Ico 0 T, ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)),
      HasFDerivAt (w t) (Dw t x) x)
    (hw_t : ∀ t ∈ Set.Ioo 0 T,
      ∃ ε > 0, Metric.ball t ε ⊆ Set.Ioo 0 T ∧
        AEStronglyMeasurable (fun x ↦ 2 * (w t x ⬝ᵥ wt t x) * Real.exp (μ x))
          (volume.restrict (Icc a b)) ∧
        (∃ bound : (Fin (d + 1) → ℝ) → ℝ,
          Integrable bound (volume.restrict (Icc a b)) ∧
          ∀ᵐ x ∂(volume.restrict (Icc a b)), ∀ s ∈ Metric.ball t ε,
            ‖2 * (w s x ⬝ᵥ wt s x) * Real.exp (μ x)‖ ≤ bound x) ∧
        ∀ᵐ x ∂(volume.restrict (Icc a b)), ∀ s ∈ Metric.ball t ε,
          HasDerivAt (fun s' ↦ w s' x) (wt s x) s)
    (hdiv_int : ∀ t ∈ Set.Ioo 0 T,
      IntegrableOn (fun x ↦ ∑ k,
        (2 * (w t x ⬝ᵥ (A x k *ᵥ Dw t x (Pi.single k 1))) +
          w t x ⬝ᵥ (Matrix.of (fun i j ↦ DA x k i j (Pi.single k 1)) *ᵥ w t x) +
          Dμ x (Pi.single k 1) * (w t x ⬝ᵥ (A x k *ᵥ w t x))) * Real.exp (μ x)) (Icc a b))
    (hpde : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)),
      wt t x + ∑ k, A x k *ᵥ Dw t x (Pi.single k 1) + B x *ᵥ w t x = 0)
    (hbc : ∀ t ∈ Set.Ioo 0 T,
      0 ≤ TauCeti.boxBoundarySum a b (energyFlux A μ (w t))) :
    (∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (lyapunovL1 (Icc a b) μ w)
        (∫ x in Icc a b, 2 * (w t x ⬝ᵥ wt t x) * Real.exp (μ x)) t ∧
      (∫ x in Icc a b, 2 * (w t x ⬝ᵥ wt t x) * Real.exp (μ x)) ≤
        -C * lyapunovL1 (Icc a b) μ w t) ∧
    ∀ t ∈ Set.Ico 0 T,
      lyapunovL1 (Icc a b) μ w t ≤ lyapunovL1 (Icc a b) μ w 0 * Real.exp (-C * t) := by
  obtain ⟨hC, hLMI_pt⟩ := hLMI
  let Ω : Set (Fin (d + 1) → ℝ) := Icc a b
  let Ωo : Set (Fin (d + 1) → ℝ) := Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i))
  have hΩo_ae : Ωo =ᵐ[volume] Ω := Measure.univ_pi_Ioo_ae_eq_Icc
  have hstep : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (lyapunovL1 Ω μ w)
        (∫ x in Ω, 2 * (w t x ⬝ᵥ wt t x) * Real.exp (μ x)) t ∧
      (∫ x in Ω, 2 * (w t x ⬝ᵥ wt t x) * Real.exp (μ x)) ≤
        -C * lyapunovL1 Ω μ w t := by
    intro t ht
    obtain ⟨ε, hε, hball_sub, hF'_meas, ⟨bound, hbound_int, hbound⟩, hwt_diff⟩ := hw_t t ht
    have hF_meas : ∀ᶠ s in 𝓝 t,
        AEStronglyMeasurable (fun x ↦ (w s x ⬝ᵥ w s x) * Real.exp (μ x))
          (volume.restrict Ω) := by
      filter_upwards [Metric.ball_mem_nhds t hε] with s hs
      have hs_ico : s ∈ Set.Ico 0 T := Ioo_subset_Ico_self (hball_sub hs)
      have hw_s : ContinuousOn (w s) Ω :=
        hw_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx ↦ ⟨hs_ico, hx⟩)
      have hdot : ContinuousOn (fun x ↦ w s x ⬝ᵥ w s x) Ω := by
        simp only [dotProduct]
        refine continuousOn_finsetSum _ fun i _ ↦ ?_
        have hi : ContinuousOn (fun x ↦ w s x i) Ω := (continuous_apply i).comp_continuousOn hw_s
        exact hi.mul hi
      exact (hdot.mul (Real.continuous_exp.comp_continuousOn hμ_cont)).aestronglyMeasurable
        measurableSet_Icc
    have hF_cont : ContinuousOn (fun x ↦ (w t x ⬝ᵥ w t x) * Real.exp (μ x)) Ω := by
      have hw_s : ContinuousOn (w t) Ω :=
        hw_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun x hx ↦ ⟨Ioo_subset_Ico_self ht, hx⟩)
      have hdot : ContinuousOn (fun x ↦ w t x ⬝ᵥ w t x) Ω := by
        simp only [dotProduct]
        refine continuousOn_finsetSum _ fun i _ ↦ ?_
        have hi : ContinuousOn (fun x ↦ w t x i) Ω := (continuous_apply i).comp_continuousOn hw_s
        exact hi.mul hi
      exact hdot.mul (Real.continuous_exp.comp_continuousOn hμ_cont)
    have hF_int : Integrable (fun x ↦ (w t x ⬝ᵥ w t x) * Real.exp (μ x)) (volume.restrict Ω) :=
      hF_cont.integrableOn_compact isCompact_Icc
    have hF_diff : ∀ᵐ x ∂(volume.restrict Ω), ∀ s ∈ Metric.ball t ε,
        HasDerivAt (fun s' ↦ (w s' x ⬝ᵥ w s' x) * Real.exp (μ x))
          (2 * (w s x ⬝ᵥ wt s x) * Real.exp (μ x)) s := by
      filter_upwards [hwt_diff] with x hx s hs
      exact hasDerivAt_quadForm_const_exp (μ x) (hx s hs) rfl
    obtain ⟨hF'_int, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds t hε) hF_meas hF_int hF'_meas hbound hbound_int hF_diff
    refine ⟨hderiv, ?_⟩
    let divF : (Fin (d + 1) → ℝ) → ℝ := fun x ↦
      ∑ k, energyFluxDeriv (A x k) (DA x k) (μ x) (Dμ x) (w t x) (Dw t x) (Pi.single k 1)
    have hflux_cont : ∀ k : Fin (d + 1), ContinuousOn (energyFlux A μ (w t) k) Ω := by
      intro k
      have hw_t_cont : ContinuousOn (w t) Ω :=
        hw_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun x hx ↦ ⟨Ioo_subset_Ico_self ht, hx⟩)
      have hquad : ContinuousOn (fun x ↦ w t x ⬝ᵥ (A x k *ᵥ w t x)) Ω := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
        have hwi : ContinuousOn (fun x ↦ w t x i) Ω :=
          (continuous_apply i).comp_continuousOn hw_t_cont
        have hwj : ContinuousOn (fun x ↦ w t x j) Ω :=
          (continuous_apply j).comp_continuousOn hw_t_cont
        exact hwi.mul ((hA_cont k i j).mul hwj)
      exact hquad.mul (Real.continuous_exp.comp_continuousOn hμ_cont)
    have hdiv_ae_eq : (fun x ↦ ∑ k,
        (2 * (w t x ⬝ᵥ (A x k *ᵥ Dw t x (Pi.single k 1))) +
          w t x ⬝ᵥ (Matrix.of (fun i j ↦ DA x k i j (Pi.single k 1)) *ᵥ w t x) +
          Dμ x (Pi.single k 1) * (w t x ⬝ᵥ (A x k *ᵥ w t x))) *
            Real.exp (μ x)) =ᵐ[volume.restrict Ω]
        divF := by
      rw [← Measure.restrict_congr_set hΩo_ae]
      have hmeas : MeasurableSet Ωo := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
      refine (ae_restrict_iff' hmeas).mpr (Filter.Eventually.of_forall fun x hxo ↦ ?_)
      have hxΩ : x ∈ Ω :=
        Set.mem_Icc.mpr ⟨fun i ↦ (hxo i trivial).1.le, fun i ↦ (hxo i trivial).2.le⟩
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact (energyFluxDeriv_apply_single (hAsymm x hxΩ k) (DA x k) (μ x) (Dμ x)
        (w t x) (Dw t x) k).symm
    have hdiv_int' : IntegrableOn divF Ω := (hdiv_int t ht).congr_fun_ae hdiv_ae_eq
    have hdiv_eq : ∫ x in Ω, divF x = TauCeti.boxBoundarySum a b (energyFlux A μ (w t)) := by
      have h := integral_divergence_of_hasFDerivAt_off_countable' a b hab
        (energyFlux A μ (w t))
        (fun k x ↦ energyFluxDeriv (A x k) (DA x k) (μ x) (Dμ x) (w t x) (Dw t x))
        ∅ countable_empty hflux_cont
        (fun x hx k ↦ hasFDerivAt_energyFlux (hA_diff x hx.1 k) (hμ_diff x hx.1)
          (hw_x t (Ioo_subset_Ico_self ht) x hx.1))
        hdiv_int'
      simpa only [divF, TauCeti.boxBoundarySum_def] using h
    have hbal_o : ∀ x ∈ Ωo,
        2 * (w t x ⬝ᵥ wt t x) * Real.exp (μ x) ≤
          -divF x + (-C) * ((w t x ⬝ᵥ w t x) * Real.exp (μ x)) := by
      intro x hxo
      have hxΩ : x ∈ Ω :=
        Set.mem_Icc.mpr ⟨fun i ↦ (hxo i trivial).1.le, fun i ↦ (hxo i trivial).2.le⟩
      have hbal_eq := pointwise_energy_algebraic
        (dA := fun k ↦ Matrix.of fun i j ↦ DA x k i j (Pi.single k 1))
        (m := fun k ↦ Dμ x (Pi.single k 1)) (μx := μ x)
        (hpde t ht x hxo)
      have hdiv_pt :
          ∑ k, (2 * (w t x ⬝ᵥ (A x k *ᵥ Dw t x (Pi.single k 1))) +
              w t x ⬝ᵥ (Matrix.of (fun i j ↦ DA x k i j (Pi.single k 1)) *ᵥ w t x) +
              Dμ x (Pi.single k 1) * (w t x ⬝ᵥ (A x k *ᵥ w t x))) * Real.exp (μ x) = divF x := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact (energyFluxDeriv_apply_single (hAsymm x hxΩ k) (DA x k) (μ x) (Dμ x)
          (w t x) (Dw t x) k).symm
      rw [hdiv_pt] at hbal_eq
      have hpsd := (hLMI_pt x hxΩ).dotProduct_mulVec_nonneg (w t x)
      simp only [star_trivial, neg_mulVec, add_mulVec, smul_mulVec, one_mulVec,
        dotProduct_neg, dotProduct_add, dotProduct_smul, smul_eq_mul] at hpsd
      have hquad : w t x ⬝ᵥ
          ((lmiRemainder (fun k ↦ Matrix.of fun i j ↦ DA x k i j (Pi.single k 1)) (B x) +
            ∑ k, Dμ x (Pi.single k 1) • A x k) *ᵥ w t x) ≤ -C * (w t x ⬝ᵥ w t x) := by
        simp only [add_mulVec, dotProduct_add]
        linarith
      have hexp_nn : 0 ≤ Real.exp (μ x) := Real.exp_nonneg _
      nlinarith
    have hae_le : (fun x ↦ 2 * (w t x ⬝ᵥ wt t x) * Real.exp (μ x)) ≤ᵐ[volume.restrict Ω]
        fun x ↦ -divF x + (-C) * ((w t x ⬝ᵥ w t x) * Real.exp (μ x)) := by
      rw [← Measure.restrict_congr_set hΩo_ae]
      have hmeas : MeasurableSet Ωo :=
        MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
      exact (ae_restrict_iff' hmeas).mpr (Filter.Eventually.of_forall hbal_o)
    have hdom_int : Integrable
        (fun x ↦ -divF x + (-C) * ((w t x ⬝ᵥ w t x) * Real.exp (μ x)))
        (volume.restrict Ω) :=
      hdiv_int'.neg.add (hF_int.const_mul (-C))
    have hint_le : (∫ x in Ω, 2 * (w t x ⬝ᵥ wt t x) * Real.exp (μ x)) ≤
        ∫ x in Ω, (-divF x + (-C) * ((w t x ⬝ᵥ w t x) * Real.exp (μ x))) :=
      integral_mono_ae hF'_int hdom_int hae_le
    have hint_eval :
        (∫ x in Ω, (-divF x + (-C) * ((w t x ⬝ᵥ w t x) * Real.exp (μ x)))) =
          -TauCeti.boxBoundarySum a b (energyFlux A μ (w t)) + -C * lyapunovL1 Ω μ w t := by
      have hdiv_neg_int : Integrable (fun x ↦ -divF x) (volume.restrict Ω) := hdiv_int'.neg
      rw [integral_add hdiv_neg_int (hF_int.const_mul (-C)), integral_neg,
        integral_const_mul, hdiv_eq, lyapunovL1_def]
    linarith [hbc t ht]
  refine ⟨hstep, fun t ht ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ lyapunovL1 Ω μ w s * Real.exp (C * s)
  have hg_deriv : ∀ s ∈ Set.Ioo 0 T,
      HasDerivAt g
        (((∫ x in Ω, 2 * (w s x ⬝ᵥ wt s x) * Real.exp (μ x)) +
          C * lyapunovL1 Ω μ w s) * Real.exp (C * s)) s := by
    intro s hs
    have hexp_d : HasDerivAt (fun u ↦ Real.exp (C * u)) (Real.exp (C * s) * C) s := by
      simpa using ((hasDerivAt_id s).const_mul C).exp
    convert (hstep s hs).1.mul hexp_d using 1
    ring
  have hg_cont : ContinuousOn g (Set.Ico 0 T) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      have hcL : ContinuousWithinAt (lyapunovL1 Ω μ w) (Set.Ico 0 T) 0 :=
        continuousWithinAt_lyapunovL1_zero hT hμ_cont hw_cont
      have hcExp : ContinuousWithinAt (fun u ↦ Real.exp (C * u)) (Set.Ico 0 T) 0 :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt
      exact hcL.mul hcExp
    · have hs_oo : s ∈ Set.Ioo 0 T := ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩
      exact (hg_deriv s hs_oo).continuousAt.continuousWithinAt
  have hg_antitone : AntitoneOn g (Set.Ico 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico 0 T) hg_cont ?_ ?_
    · intro s hs
      rw [interior_Ico] at hs
      exact (hg_deriv s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ico] at hs
      rw [(hg_deriv s hs).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(hstep s hs).2]) (Real.exp_nonneg _)
  have hle0 : g t ≤ g 0 := hg_antitone (Set.left_mem_Ico.mpr hT) ht ht.1
  simp only [g, mul_zero, Real.exp_zero, mul_one] at hle0
  calc
    lyapunovL1 Ω μ w t
      = (lyapunovL1 Ω μ w t * Real.exp (C * t)) * Real.exp (-C * t) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
          simp
    _ ≤ lyapunovL1 Ω μ w 0 * Real.exp (-C * t) :=
          mul_le_mul_of_nonneg_right hle0 (Real.exp_nonneg _)

/-- Global-in-time box exponential decay $L_1(t) \le L_1(0) e^{-Ct}$ for all $t \ge 0$, obtained
from `lyapunovL1_exp_decay_box_Ico` by taking $T = t + 1$. -/
theorem lyapunovL1_exp_decay_box {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : Fin (d + 1) → ℝ} (hab : a ≤ b)
    {A : (Fin (d + 1) → ℝ) → Fin (d + 1) → Matrix ι ι ℝ}
    {DA : (Fin (d + 1) → ℝ) → Fin (d + 1) → ι → ι → (Fin (d + 1) → ℝ) →L[ℝ] ℝ}
    {B : (Fin (d + 1) → ℝ) → Matrix ι ι ℝ}
    {μ : (Fin (d + 1) → ℝ) → ℝ} {Dμ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) →L[ℝ] ℝ}
    {C : ℝ} {w wt : ℝ → (Fin (d + 1) → ℝ) → ι → ℝ}
    {Dw : ℝ → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) →L[ℝ] ι → ℝ}
    (hLMI : IsModifiedLMIFeasible A
      (fun x ↦ lmiRemainder
        (fun k ↦ Matrix.of fun i j ↦ DA x k i j (Pi.single k 1)) (B x))
      (fun x k ↦ Dμ x (Pi.single k 1)) (Icc a b) C)
    (hAsymm : ∀ x ∈ Icc a b, ∀ k : Fin (d + 1), (A x k).IsSymm)
    (hA_cont : ∀ (k : Fin (d + 1)) (i j : ι), ContinuousOn (fun x ↦ A x k i j) (Icc a b))
    (hA_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)),
      ∀ (k : Fin (d + 1)) (i j : ι), HasFDerivAt (fun y ↦ A y k i j) (DA x k i j) x)
    (hμ_cont : ContinuousOn μ (Icc a b))
    (hμ_diff : ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)),
      HasFDerivAt μ (Dμ x) x)
    (hw_cont : ContinuousOn (fun p : ℝ × (Fin (d + 1) → ℝ) ↦ w p.1 p.2) (Ici 0 ×ˢ Icc a b))
    (hw_x : ∀ t ∈ Set.Ici (0 : ℝ), ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)),
      HasFDerivAt (w t) (Dw t x) x)
    (hw_t : ∀ t ∈ Set.Ioi (0 : ℝ),
      ∃ ε > 0, Metric.ball t ε ⊆ Set.Ioi 0 ∧
        AEStronglyMeasurable (fun x ↦ 2 * (w t x ⬝ᵥ wt t x) * Real.exp (μ x))
          (volume.restrict (Icc a b)) ∧
        (∃ bound : (Fin (d + 1) → ℝ) → ℝ,
          Integrable bound (volume.restrict (Icc a b)) ∧
          ∀ᵐ x ∂(volume.restrict (Icc a b)), ∀ s ∈ Metric.ball t ε,
            ‖2 * (w s x ⬝ᵥ wt s x) * Real.exp (μ x)‖ ≤ bound x) ∧
        ∀ᵐ x ∂(volume.restrict (Icc a b)), ∀ s ∈ Metric.ball t ε,
          HasDerivAt (fun s' ↦ w s' x) (wt s x) s)
    (hdiv_int : ∀ t ∈ Set.Ioi (0 : ℝ),
      IntegrableOn (fun x ↦ ∑ k,
        (2 * (w t x ⬝ᵥ (A x k *ᵥ Dw t x (Pi.single k 1))) +
          w t x ⬝ᵥ (Matrix.of (fun i j ↦ DA x k i j (Pi.single k 1)) *ᵥ w t x) +
          Dμ x (Pi.single k 1) * (w t x ⬝ᵥ (A x k *ᵥ w t x))) * Real.exp (μ x)) (Icc a b))
    (hpde : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)),
      wt t x + ∑ k, A x k *ᵥ Dw t x (Pi.single k 1) + B x *ᵥ w t x = 0)
    (hbc : ∀ t ∈ Set.Ioi (0 : ℝ),
      0 ≤ TauCeti.boxBoundarySum a b (energyFlux A μ (w t))) :
    ∀ t ≥ 0, lyapunovL1 (Icc a b) μ w t ≤ lyapunovL1 (Icc a b) μ w 0 * Real.exp (-C * t) := by
  intro t ht
  have hT : 0 < t + 1 := by linarith
  have hsub_ico : Ico 0 (t + 1) ×ˢ Icc a b ⊆ Ici 0 ×ˢ Icc a b :=
    Set.prod_mono Ico_subset_Ici_self Subset.rfl
  refine (lyapunovL1_exp_decay_box_Ico hab hT hLMI hAsymm hA_cont hA_diff hμ_cont hμ_diff
    (hw_cont.mono hsub_ico) (fun s hs ↦ hw_x s (Ico_subset_Ici_self hs))
    (fun s hs ↦ ?_) (fun s hs ↦ hdiv_int s hs.1) (fun s hs ↦ hpde s hs.1)
    (fun s hs ↦ hbc s hs.1)).2 t ⟨ht, by linarith⟩
  obtain ⟨ε, hε, hball_sub, hmeas, hbound, hdiff⟩ := hw_t s hs.1
  let ε' := min ε (t + 1 - s)
  have hε' : 0 < ε' := lt_min hε (sub_pos.mpr hs.2)
  refine ⟨ε', hε', fun u hu ↦ ?_, hmeas, ?_, ?_⟩
  · have hu' : u ∈ Metric.ball s ε := Metric.ball_subset_ball (min_le_left _ _) hu
    have hu_lt : u < t + 1 := by
      have hd : dist u s < t + 1 - s := lt_of_lt_of_le (Metric.mem_ball.mp hu) (min_le_right _ _)
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    exact ⟨hball_sub hu', hu_lt⟩
  · obtain ⟨bound, hbi, hb⟩ := hbound
    exact ⟨bound, hbi, hb.mono fun x hx u hu ↦ hx u (Metric.ball_subset_ball (min_le_left _ _) hu)⟩
  · exact hdiff.mono fun x hx u hu ↦ hx u (Metric.ball_subset_ball (min_le_left _ _) hu)

end GenericLMI

end Papers.arxiv_2401_14137
