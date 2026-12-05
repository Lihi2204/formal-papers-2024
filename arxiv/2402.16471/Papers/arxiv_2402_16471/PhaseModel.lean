module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge L. Ocampo-Espindola, István Z. Kiss,
   Christian Bick, Kyle C. A. Wedgwood, "Strong coupling yields abrupt synchronization
   transitions in coupled oscillators", arXiv:2402.16471, https://arxiv.org/abs/2402.16471, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033328. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.CoupledOscillator.PhaseConfig
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Phase-Reduced Model, Synchronized Manifolds, and Criticality Coefficients

Formalizes the delay-coupled nonlinear oscillator model, multi-harmonic phase reduction,
phase-difference reduction, criticality coefficients, and Hansel--Mato--Meunier (HMM) coupling
function from Section 2 (Eqs. (1)--(6)) and Section 4 (Eq. (11)) of Ocampo-Espindola, Kiss,
Bick, and Wedgwood (`arXiv:2402.16471`).

## Main declarations

- **Eq. (1) delay-coupled pair**: `IsDelayCoupledPairSol`, `isDelayCoupledPairSol_swap`,
  `isDelayCoupledPairSol_diag`, `euclideanPairSol_of_delayCoupled`.
- **Eq. (3) multi-harmonic coupling**: `couplingFn`, `couplingFn_periodic`, `couplingFn_contDiff`,
  `couplingFnCircle`.
- **Eq. (2) phase oscillator system and invariant manifolds**: `IsPhaseOscillatorSol`,
  `isPhaseOscillatorSol_swap`, `isPhaseOscillatorSol_shift`, `inPhaseManifold`,
  `antiPhaseManifold`, `mem_inPhaseManifold_iff_isSynchronized`, `isPhaseOscillatorSol_inPhase`,
  `isPhaseOscillatorSol_antiPhase`.
- **Eq. (4) phase-difference reduction**: `phaseDiffField`, `phaseDiffLitSum`,
  `phaseDiffField_eq_neg_sum`, `hasDerivAt_phaseDiff_of_isPhaseOscillatorSol`,
  `erratum_eq4_sign_disproof`, `phaseDiffField_periodic`, `phaseDiffFieldCircle`.
- **Eqs. (5)--(6) bifurcation and criticality coefficients**: `critD1Zero`, `critD3Zero`,
  `critD1Pi`, `critD3Pi`, `litD1Zero`, `litD3Zero`, `litD1Pi`, `litD3Pi`.
- **Eq. (11) HMM 2-harmonic coupling**: `hmmCoupling`, `hmmCoupling_eq_couplingFn`,
  `hmmLitComplexRHS`, `hmmLitComplexRHS_eq_neg_hmmCoupling`,
  `erratum_eq11_complex_identity_disproof`.

## Source correspondence

- `GoingStrong_FINAL.tex:228-233` (Eq. (1)): `IsDelayCoupledPairSol`,
  `euclideanPairSol_of_delayCoupled`.
- `GoingStrong_FINAL.tex:244-253` (Eqs. (2)--(3)): `IsPhaseOscillatorSol`, `couplingFn`,
  `couplingFnCircle`.
- `GoingStrong_FINAL.tex:267-279` (symmetries, $\Theta_0$, $\Theta_\pi$, Eq. (4)):
  `isPhaseOscillatorSol_swap`, `isPhaseOscillatorSol_shift`, `inPhaseManifold`,
  `antiPhaseManifold`, `phaseDiffField`, `hasDerivAt_phaseDiff_of_isPhaseOscillatorSol`.
- `GoingStrong_FINAL.tex:321-340` (Eqs. (5)--(6)): `critD1Zero`, `critD3Zero`, `critD1Pi`,
  `critD3Pi`, `litD1Zero`, `litD3Zero`, `litD1Pi`, `litD3Pi`.
- `GoingStrong_FINAL.tex:670-678` (Eq. (11)): `hmmCoupling`, `hmmLitComplexRHS`.

## Formalization Notes

- **Eq. (4) sign (`GoingStrong_FINAL.tex:276`, `arXiv:2402.16471`)**: With
  $g(\phi) = \frac{1}{2}\sum_{m=1}^n a_m \sin(m\phi + \gamma_m)$, the exact identity is
  $g(-\psi + \alpha) - g(\psi + \alpha) = -\sum_{m=1}^n a_m \cos(m\alpha + \gamma_m)\sin(m\psi)$
  (`phaseDiffField_eq_neg_sum`), whereas Eq. (4) omits the overall minus sign; witnessed by
  `erratum_eq4_sign_disproof`. Eqs. (5)--(6) (`GoingStrong_FINAL.tex:323-338`) inherit this sign
  relative to the exact Taylor expansion of `phaseDiffField`.
- **Eq. (11b) sign (`GoingStrong_FINAL.tex:674-675`, `arXiv:2402.16471`)**: The literal complex
  sum `hmmLitComplexRHS` evaluates to $-\sin(\theta - \tau) + r\sin(2(\theta - \tau))$
  (`hmmLitComplexRHS_eq_neg_hmmCoupling`), the negative of `hmmCoupling` in Eq. (11a); witnessed
  by `erratum_eq11_complex_identity_disproof`.
-/

public section

namespace Papers.arxiv_2402_16471

/-! ### Eq. (1): Delay-coupled nonlinear oscillator pair -/

section DelayCoupled

/-- Solution predicate for the two delay-coupled nonlinear oscillators (Eq. (1)):
$\dot{x}_1 = F(x_1) + K G(x_2(t - \tau))$ and $\dot{x}_2 = F(x_2) + K G(x_1(t - \tau))$. -/
def IsDelayCoupledPairSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : E → E) (K τ : ℝ) (x₁ x₂ : ℝ → E) : Prop :=
  ∀ t : ℝ,
    HasDerivAt x₁ (F (x₁ t) + K • G (x₂ (t - τ))) t ∧
      HasDerivAt x₂ (F (x₂ t) + K • G (x₁ (t - τ))) t

/-- Definitional unfolding of `IsDelayCoupledPairSol`. -/
theorem isDelayCoupledPairSol_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : E → E) (K τ : ℝ) (x₁ x₂ : ℝ → E) :
    IsDelayCoupledPairSol F G K τ x₁ x₂ =
      (∀ t : ℝ,
        HasDerivAt x₁ (F (x₁ t) + K • G (x₂ (t - τ))) t ∧
          HasDerivAt x₂ (F (x₂ t) + K • G (x₁ (t - τ))) t) := by
  rfl

/-- Characterization of `IsDelayCoupledPairSol`. -/
@[simp]
theorem isDelayCoupledPairSol_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : E → E) (K τ : ℝ) (x₁ x₂ : ℝ → E) :
    IsDelayCoupledPairSol F G K τ x₁ x₂ ↔
      ∀ t : ℝ,
        HasDerivAt x₁ (F (x₁ t) + K • G (x₂ (t - τ))) t ∧
          HasDerivAt x₂ (F (x₂ t) + K • G (x₁ (t - τ))) t := by
  rfl

/-- Permutational symmetry $(x_1, x_2) \mapsto (x_2, x_1)$ of the delay-coupled pair Eq. (1). -/
theorem isDelayCoupledPairSol_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : E → E) (K τ : ℝ) (x₁ x₂ : ℝ → E) :
    IsDelayCoupledPairSol F G K τ x₁ x₂ ↔ IsDelayCoupledPairSol F G K τ x₂ x₁ := by
  simp only [isDelayCoupledPairSol_iff]
  exact forall_congr' fun _ ↦ and_comm

/-- Synchronized diagonal solution $(x, x)$ of Eq. (1) from the scalar delay equation. -/
theorem isDelayCoupledPairSol_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : E → E) (K τ : ℝ) {x : ℝ → E}
    (hx : ∀ t : ℝ, HasDerivAt x (F (x t) + K • G (x (t - τ))) t) :
    IsDelayCoupledPairSol F G K τ x x :=
  fun t ↦ ⟨hx t, hx t⟩

/-- Instantiation of Eq. (1) on Euclidean state space $\mathbb{R}^N$. -/
theorem euclideanPairSol_of_delayCoupled {N : ℕ}
    {F G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {K τ : ℝ} {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin N)}
    (h : ∀ t : ℝ,
      HasDerivAt x₁ (F (x₁ t) + K • G (x₂ (t - τ))) t ∧
        HasDerivAt x₂ (F (x₂ t) + K • G (x₁ (t - τ))) t) :
    IsDelayCoupledPairSol F G K τ x₁ x₂ :=
  h

/-- Nontrivial planar harmonic-oscillator witness on $\mathbb{R}^2$ with $K = 1 > 0$ and
$\tau = 2\pi > 0$ satisfying Eq. (1). -/
theorem exists_euclideanPairSol_nontrivial :
    ∃ (F G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (K τ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 2)),
      0 < K ∧ 0 < τ ∧ x 0 ≠ x (Real.pi / 2) ∧ IsDelayCoupledPairSol F G K τ x x := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v ↦
    (-v 0 - v 1) • e₀ + (v 0 - v 1) • e₁
  let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.cos t • e₀ + Real.sin t • e₁
  refine ⟨F, G, 1, 2 * Real.pi, x, by norm_num, Real.two_pi_pos, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [x, e₀, e₁] at h1
  · refine isDelayCoupledPairSol_diag F G 1 (2 * Real.pi) fun t ↦ ?_
    have hc : HasDerivAt (fun s : ℝ ↦ Real.cos s • e₀) ((-Real.sin t) • e₀) t :=
      (Real.hasDerivAt_cos t).smul_const e₀
    have hs : HasDerivAt (fun s : ℝ ↦ Real.sin s • e₁) (Real.cos t • e₁) t :=
      (Real.hasDerivAt_sin t).smul_const e₁
    convert hc.add hs using 1
    ext i
    fin_cases i <;>
      simp [F, G, x, e₀, e₁, Real.cos_sub_two_pi, Real.sin_sub_two_pi]; ring

end DelayCoupled

/-! ### Eq. (3): Multi-harmonic $2\pi$-periodic coupling function -/

section CouplingFn

/-- Multi-harmonic phase coupling function (Eq. (3)):
$g(\phi) = \frac{1}{2}\sum_{m=1}^n a_m \sin(m\phi + \gamma_m)$. -/
noncomputable def couplingFn (n : ℕ) (a γ : ℕ → ℝ) (φ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 n, a m * Real.sin (m * φ + γ m)

/-- Definitional unfolding of `couplingFn`. -/
theorem couplingFn_def (n : ℕ) (a γ : ℕ → ℝ) :
    couplingFn n a γ =
      fun φ ↦ (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 n, a m * Real.sin (m * φ + γ m) := by
  rfl

/-- Pointwise evaluation of `couplingFn`. -/
@[simp]
theorem couplingFn_apply (n : ℕ) (a γ : ℕ → ℝ) (φ : ℝ) :
    couplingFn n a γ φ =
      (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 n, a m * Real.sin (m * φ + γ m) := by
  rfl

/-- The multi-harmonic coupling function `couplingFn` is $2\pi$-periodic. -/
theorem couplingFn_periodic (n : ℕ) (a γ : ℕ → ℝ) :
    Function.Periodic (couplingFn n a γ) (2 * Real.pi) := by
  intro φ
  simp only [couplingFn_apply]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have harg : (m : ℝ) * (φ + 2 * Real.pi) + γ m =
      ((m : ℝ) * φ + γ m) + (m : ℝ) * (2 * Real.pi) := by ring
  rw [harg, Real.sin_add_nat_mul_two_pi]

/-- The multi-harmonic coupling function `couplingFn` is smooth ($C^\omega / C^\infty$). -/
theorem couplingFn_contDiff (n : ℕ) (a γ : ℕ → ℝ) :
    ContDiff ℝ ⊤ (couplingFn n a γ) := by
  rw [couplingFn_def]
  refine contDiff_const.mul (ContDiff.sum fun m _ ↦ ?_)
  exact contDiff_const.mul (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).add
    contDiff_const))

/-- Descent of `couplingFn` to the phase circle $\mathbb{T} = \mathbb{R}/2\pi\mathbb{Z}$. -/
noncomputable def couplingFnCircle (n : ℕ) (a γ : ℕ → ℝ) : AddCircle (2 * Real.pi) → ℝ :=
  (couplingFn_periodic n a γ).lift

/-- Definitional unfolding of `couplingFnCircle`. -/
theorem couplingFnCircle_def (n : ℕ) (a γ : ℕ → ℝ) :
    couplingFnCircle n a γ = (couplingFn_periodic n a γ).lift := by
  rfl

/-- Pointwise evaluation of `couplingFnCircle`. -/
theorem couplingFnCircle_apply (n : ℕ) (a γ : ℕ → ℝ) (θ : AddCircle (2 * Real.pi)) :
    couplingFnCircle n a γ θ = (couplingFn_periodic n a γ).lift θ := by
  rfl

/-- Evaluation of `couplingFnCircle` on the canonical projection $\mathbb{R} \to \mathbb{T}$. -/
@[simp]
theorem couplingFnCircle_coe (n : ℕ) (a γ : ℕ → ℝ) (φ : ℝ) :
    couplingFnCircle n a γ (φ : AddCircle (2 * Real.pi)) = couplingFn n a γ φ :=
  Function.Periodic.lift_coe (couplingFn_periodic n a γ) φ

end CouplingFn

/-! ### Eq. (2): Phase oscillator system, symmetries, and $\Theta_0, \Theta_\pi$ -/

section PhaseOscillator

open PaperLib

/-- Solution predicate for the averaged phase equations (Eq. (2)):
$\dot{\theta}_1 = \omega + g(\theta_2 - \theta_1 + \alpha)$ and
$\dot{\theta}_2 = \omega + g(\theta_1 - \theta_2 + \alpha)$. -/
def IsPhaseOscillatorSol (n : ℕ) (a γ : ℕ → ℝ) (ω α : ℝ) (θ₁ θ₂ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt θ₁ (ω + couplingFn n a γ (θ₂ t - θ₁ t + α)) t ∧
      HasDerivAt θ₂ (ω + couplingFn n a γ (θ₁ t - θ₂ t + α)) t

/-- Definitional unfolding of `IsPhaseOscillatorSol`. -/
theorem isPhaseOscillatorSol_def (n : ℕ) (a γ : ℕ → ℝ) (ω α : ℝ) (θ₁ θ₂ : ℝ → ℝ) :
    IsPhaseOscillatorSol n a γ ω α θ₁ θ₂ =
      (∀ t : ℝ,
        HasDerivAt θ₁ (ω + couplingFn n a γ (θ₂ t - θ₁ t + α)) t ∧
          HasDerivAt θ₂ (ω + couplingFn n a γ (θ₁ t - θ₂ t + α)) t) := by
  rfl

/-- Characterization of `IsPhaseOscillatorSol`. -/
@[simp]
theorem isPhaseOscillatorSol_iff (n : ℕ) (a γ : ℕ → ℝ) (ω α : ℝ) (θ₁ θ₂ : ℝ → ℝ) :
    IsPhaseOscillatorSol n a γ ω α θ₁ θ₂ ↔
      ∀ t : ℝ,
        HasDerivAt θ₁ (ω + couplingFn n a γ (θ₂ t - θ₁ t + α)) t ∧
          HasDerivAt θ₂ (ω + couplingFn n a γ (θ₁ t - θ₂ t + α)) t := by
  rfl

/-- Permutational symmetry $(\theta_1, \theta_2) \mapsto (\theta_2, \theta_1)$ of Eq. (2). -/
theorem isPhaseOscillatorSol_swap (n : ℕ) (a γ : ℕ → ℝ) (ω α : ℝ) (θ₁ θ₂ : ℝ → ℝ) :
    IsPhaseOscillatorSol n a γ ω α θ₁ θ₂ ↔ IsPhaseOscillatorSol n a γ ω α θ₂ θ₁ := by
  simp only [isPhaseOscillatorSol_iff]
  exact forall_congr' fun _ ↦ and_comm

/-- Continuous phase-shift symmetry $(\theta_1, \theta_2) \mapsto (\theta_1 + c, \theta_2 + c)$
of Eq. (2). -/
theorem isPhaseOscillatorSol_shift (n : ℕ) (a γ : ℕ → ℝ) (ω α c : ℝ) {θ₁ θ₂ : ℝ → ℝ}
    (h : IsPhaseOscillatorSol n a γ ω α θ₁ θ₂) :
    IsPhaseOscillatorSol n a γ ω α (fun t ↦ θ₁ t + c) (fun t ↦ θ₂ t + c) := by
  rw [isPhaseOscillatorSol_iff]
  intro t
  obtain ⟨h₁, h₂⟩ := (isPhaseOscillatorSol_iff n a γ ω α θ₁ θ₂).mp h t
  refine ⟨?_, ?_⟩
  · have hd := h₁.add_const c
    convert hd using 1
    ring_nf
  · have hd := h₂.add_const c
    convert hd using 1
    ring_nf

/-- Equivalence form of the phase-shift symmetry of Eq. (2). -/
theorem isPhaseOscillatorSol_shift_iff (n : ℕ) (a γ : ℕ → ℝ) (ω α c : ℝ) (θ₁ θ₂ : ℝ → ℝ) :
    IsPhaseOscillatorSol n a γ ω α (fun t ↦ θ₁ t + c) (fun t ↦ θ₂ t + c) ↔
      IsPhaseOscillatorSol n a γ ω α θ₁ θ₂ := by
  refine ⟨fun h ↦ ?_, isPhaseOscillatorSol_shift n a γ ω α c⟩
  simpa using isPhaseOscillatorSol_shift n a γ ω α (-c) h

/-- In-phase synchronization manifold $\Theta_0 = \{(\theta_1, \theta_2) \in \mathbb{T}^2 \mid
\theta_1 = \theta_2\}$. -/
def inPhaseManifold : Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :=
  {p | p.1 = p.2}

/-- Definitional unfolding of `inPhaseManifold`. -/
theorem inPhaseManifold_def :
    inPhaseManifold = {p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) | p.1 = p.2} := by
  rfl

/-- Membership characterization for `inPhaseManifold`. -/
@[simp]
theorem mem_inPhaseManifold_iff (p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :
    p ∈ inPhaseManifold ↔ p.1 = p.2 := by
  rfl

/-- Anti-phase synchronization manifold $\Theta_\pi = \{(\theta_1, \theta_2) \in \mathbb{T}^2 \mid
\theta_1 = \theta_2 + \pi\}$. -/
def antiPhaseManifold : Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :=
  {p | p.1 = p.2 + (Real.pi : AddCircle (2 * Real.pi))}

/-- Definitional unfolding of `antiPhaseManifold`. -/
theorem antiPhaseManifold_def :
    antiPhaseManifold =
      {p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) |
        p.1 = p.2 + (Real.pi : AddCircle (2 * Real.pi))} := by
  rfl

/-- Membership characterization for `antiPhaseManifold`. -/
@[simp]
theorem mem_antiPhaseManifold_iff (p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :
    p ∈ antiPhaseManifold ↔ p.1 = p.2 + (Real.pi : AddCircle (2 * Real.pi)) := by
  rfl

/-- Bridge between `inPhaseManifold` and `Dynamics.IsSynchronized` on `Fin 2`. -/
theorem mem_inPhaseManifold_iff_isSynchronized
    (p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :
    p ∈ inPhaseManifold ↔ Dynamics.IsSynchronized ![p.1, p.2] := by
  rw [mem_inPhaseManifold_iff, Dynamics.isSynchronized_def]
  refine ⟨fun h u v ↦ ?_, fun h ↦ h 0 1⟩
  fin_cases u <;> fin_cases v <;> simp [h]

private lemma hasDerivAt_linear_phase (θ₀ Ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ θ₀ + Ω * s) Ω t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Ω * s) (Ω * 1) t := (hasDerivAt_id t).const_mul Ω
  simpa using h1.const_add θ₀

/-- For any parameters, the explicit linear-phase in-phase trajectory solves Eq. (2) and projects
into `inPhaseManifold` for all $t \in \mathbb{R}$. -/
theorem isPhaseOscillatorSol_inPhase (n : ℕ) (a γ : ℕ → ℝ) (ω α θ₀ : ℝ) :
    ∃ θ₁ θ₂ : ℝ → ℝ,
      θ₁ 0 = θ₀ ∧ θ₂ 0 = θ₀ ∧
      IsPhaseOscillatorSol n a γ ω α θ₁ θ₂ ∧
      ∀ t : ℝ,
        ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∈
          inPhaseManifold := by
  let Ω : ℝ := ω + couplingFn n a γ α
  refine ⟨fun t ↦ θ₀ + Ω * t, fun t ↦ θ₀ + Ω * t, by ring, by ring, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hd := hasDerivAt_linear_phase θ₀ Ω t
    have hdiff : (θ₀ + Ω * t) - (θ₀ + Ω * t) + α = α := by ring
    rw [hdiff]
    exact ⟨hd, hd⟩
  · simp

/-- For any parameters, the explicit linear-phase anti-phase trajectory solves Eq. (2) and
projects into `antiPhaseManifold` for all $t \in \mathbb{R}$. -/
theorem isPhaseOscillatorSol_antiPhase (n : ℕ) (a γ : ℕ → ℝ) (ω α θ₀ : ℝ) :
    ∃ θ₁ θ₂ : ℝ → ℝ,
      θ₁ 0 = θ₀ + Real.pi ∧ θ₂ 0 = θ₀ ∧
      IsPhaseOscillatorSol n a γ ω α θ₁ θ₂ ∧
      ∀ t : ℝ,
        ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∈
          antiPhaseManifold := by
  let Ω : ℝ := ω + couplingFn n a γ (α + Real.pi)
  have hper : couplingFn n a γ (α - Real.pi) = couplingFn n a γ (α + Real.pi) := by
    have h := couplingFn_periodic n a γ (α - Real.pi)
    have harg : α - Real.pi + 2 * Real.pi = α + Real.pi := by ring
    rw [harg] at h
    exact h.symm
  refine ⟨fun t ↦ (θ₀ + Real.pi) + Ω * t, fun t ↦ θ₀ + Ω * t,
    by ring, by ring, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hd₁ := hasDerivAt_linear_phase (θ₀ + Real.pi) Ω t
    have hd₂ := hasDerivAt_linear_phase θ₀ Ω t
    have h12 : (θ₀ + Ω * t) - ((θ₀ + Real.pi) + Ω * t) + α = α - Real.pi := by ring
    have h21 : ((θ₀ + Real.pi) + Ω * t) - (θ₀ + Ω * t) + α = α + Real.pi := by ring
    rw [h12, h21, hper]
    exact ⟨hd₁, hd₂⟩
  · rw [mem_antiPhaseManifold_iff, ← AddCircle.coe_add]
    exact congrArg ((↑) : ℝ → AddCircle (2 * Real.pi)) (by ring)

end PhaseOscillator

/-! ### Eq. (4): Phase-difference reduction and sign erratum -/

section PhaseDiff

/-- Exact phase-difference vector field $g(-\psi + \alpha) - g(\psi + \alpha)$ (Eq. (4a)). -/
noncomputable def phaseDiffField (n : ℕ) (a γ : ℕ → ℝ) (α ψ : ℝ) : ℝ :=
  couplingFn n a γ (-ψ + α) - couplingFn n a γ (ψ + α)

/-- Definitional unfolding of `phaseDiffField`. -/
theorem phaseDiffField_def (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    phaseDiffField n a γ α =
      fun ψ ↦ couplingFn n a γ (-ψ + α) - couplingFn n a γ (ψ + α) := by
  rfl

/-- Pointwise evaluation of `phaseDiffField`. -/
theorem phaseDiffField_apply (n : ℕ) (a γ : ℕ → ℝ) (α ψ : ℝ) :
    phaseDiffField n a γ α ψ = couplingFn n a γ (-ψ + α) - couplingFn n a γ (ψ + α) := by
  rfl

/-- Literal printed sum $\sum_{m=1}^n a_m \cos(m\alpha + \gamma_m)\sin(m\psi)$ in Eq. (4b). -/
noncomputable def phaseDiffLitSum (n : ℕ) (a γ : ℕ → ℝ) (α ψ : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n, a m * Real.cos (m * α + γ m) * Real.sin (m * ψ)

/-- Definitional unfolding of `phaseDiffLitSum`. -/
theorem phaseDiffLitSum_def (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    phaseDiffLitSum n a γ α =
      fun ψ ↦ ∑ m ∈ Finset.Icc 1 n, a m * Real.cos (m * α + γ m) * Real.sin (m * ψ) := by
  rfl

/-- Pointwise evaluation of `phaseDiffLitSum`. -/
@[simp]
theorem phaseDiffLitSum_apply (n : ℕ) (a γ : ℕ → ℝ) (α ψ : ℝ) :
    phaseDiffLitSum n a γ α ψ =
      ∑ m ∈ Finset.Icc 1 n, a m * Real.cos (m * α + γ m) * Real.sin (m * ψ) := by
  rfl

/-- Exact trigonometric identity for Eq. (4):
$g(-\psi + \alpha) - g(\psi + \alpha) = -\sum_{m=1}^n a_m \cos(m\alpha + \gamma_m)\sin(m\psi)$. -/
theorem phaseDiffField_eq_neg_sum (n : ℕ) (a γ : ℕ → ℝ) (α ψ : ℝ) :
    phaseDiffField n a γ α ψ = -phaseDiffLitSum n a γ α ψ := by
  rw [phaseDiffField_apply, phaseDiffLitSum_apply, couplingFn_apply, couplingFn_apply,
    ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : (m : ℝ) * (-ψ + α) + γ m = (m * α + γ m) - m * ψ := by ring
  have h2 : (m : ℝ) * (ψ + α) + γ m = (m * α + γ m) + m * ψ := by ring
  have hs1 := Real.sin_sub ((m : ℝ) * α + γ m) (m * ψ)
  have hs2 := Real.sin_add ((m : ℝ) * α + γ m) (m * ψ)
  rw [h1, h2, hs1, hs2]
  ring

/-- Phase-difference reduction: along any solution $(\theta_1, \theta_2)$ of Eq. (2), the phase
difference $\psi = \theta_2 - \theta_1$ satisfies $\dot{\psi} = \mathrm{phaseDiffField}(\psi)$.
-/
theorem hasDerivAt_phaseDiff_of_isPhaseOscillatorSol {n : ℕ} {a γ : ℕ → ℝ} {ω α : ℝ}
    {θ₁ θ₂ : ℝ → ℝ} (h : IsPhaseOscillatorSol n a γ ω α θ₁ θ₂) (t : ℝ) :
    HasDerivAt (fun s ↦ θ₂ s - θ₁ s) (phaseDiffField n a γ α (θ₂ t - θ₁ t)) t := by
  obtain ⟨h₁, h₂⟩ := (isPhaseOscillatorSol_iff n a γ ω α θ₁ θ₂).mp h t
  have hd := h₂.sub h₁
  convert hd using 1
  rw [phaseDiffField_apply]
  have harg : θ₁ t - θ₂ t + α = -(θ₂ t - θ₁ t) + α := by ring
  rw [harg]
  ring

/-- Counterexample witnessing the missing minus sign in Eq. (4b) (`GoingStrong_FINAL.tex:276`).
-/
theorem erratum_eq4_sign_disproof :
    couplingFn 1 (fun _ ↦ 1) (fun _ ↦ 0) (-(Real.pi / 2) + 0) -
        couplingFn 1 (fun _ ↦ 1) (fun _ ↦ 0) (Real.pi / 2 + 0) ≠
      phaseDiffLitSum 1 (fun _ ↦ 1) (fun _ ↦ 0) 0 (Real.pi / 2) := by
  have hL :
      couplingFn 1 (fun _ ↦ 1) (fun _ ↦ 0) (-(Real.pi / 2) + 0) -
          couplingFn 1 (fun _ ↦ 1) (fun _ ↦ 0) (Real.pi / 2 + 0) = -1 := by
    simp [couplingFn_apply]
    ring
  have hR : phaseDiffLitSum 1 (fun _ ↦ 1) (fun _ ↦ 0) 0 (Real.pi / 2) = 1 := by
    simp [phaseDiffLitSum_apply]
  rw [hL, hR]
  norm_num

/-- Existential counterexample showing Eq. (4b) fails even under the Section 2 normalization
$n \ge 1$, $a_1 = 1$, $\gamma_1 = 0$. -/
theorem exists_erratum_eq4_sign_disproof :
    ∃ (n : ℕ) (a γ : ℕ → ℝ) (α ψ : ℝ),
      1 ≤ n ∧ a 1 = 1 ∧ γ 1 = 0 ∧ phaseDiffField n a γ α ψ ≠ phaseDiffLitSum n a γ α ψ :=
  ⟨1, fun _ ↦ 1, fun _ ↦ 0, 0, Real.pi / 2, le_rfl, rfl, rfl, erratum_eq4_sign_disproof⟩

/-- In-phase equilibrium $\psi = 0$ of `phaseDiffField`. -/
@[simp]
theorem phaseDiffField_zero_right (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    phaseDiffField n a γ α 0 = 0 := by
  rw [phaseDiffField_apply]
  ring_nf

/-- Anti-phase equilibrium $\psi = \pi$ of `phaseDiffField`. -/
@[simp]
theorem phaseDiffField_pi_right (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    phaseDiffField n a γ α Real.pi = 0 := by
  have h := couplingFn_periodic n a γ (-Real.pi + α)
  have harg : -Real.pi + α + 2 * Real.pi = Real.pi + α := by ring
  rw [harg] at h
  rw [phaseDiffField_apply, h, sub_self]

/-- The phase-difference vector field `phaseDiffField` is $2\pi$-periodic in $\psi$. -/
theorem phaseDiffField_periodic (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    Function.Periodic (phaseDiffField n a γ α) (2 * Real.pi) := by
  intro ψ
  rw [phaseDiffField_apply, phaseDiffField_apply]
  have h1 : -(ψ + 2 * Real.pi) + α + 2 * Real.pi = -ψ + α := by ring
  have h2 : (ψ + 2 * Real.pi) + α = (ψ + α) + 2 * Real.pi := by ring
  have hp1 := couplingFn_periodic n a γ (-(ψ + 2 * Real.pi) + α)
  rw [h1] at hp1
  have hp2 := couplingFn_periodic n a γ (ψ + α)
  rw [← h2] at hp2
  rw [hp1, hp2]

/-- Descent of `phaseDiffField` to the phase-difference circle $\mathbb{T}$. -/
noncomputable def phaseDiffFieldCircle (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    AddCircle (2 * Real.pi) → ℝ :=
  (phaseDiffField_periodic n a γ α).lift

/-- Definitional unfolding of `phaseDiffFieldCircle`. -/
theorem phaseDiffFieldCircle_def (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    phaseDiffFieldCircle n a γ α = (phaseDiffField_periodic n a γ α).lift := by
  rfl

/-- Pointwise evaluation of `phaseDiffFieldCircle`. -/
theorem phaseDiffFieldCircle_apply (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ)
    (ψ : AddCircle (2 * Real.pi)) :
    phaseDiffFieldCircle n a γ α ψ = (phaseDiffField_periodic n a γ α).lift ψ := by
  rfl

/-- Evaluation of `phaseDiffFieldCircle` on the canonical projection $\mathbb{R} \to \mathbb{T}$.
-/
@[simp]
theorem phaseDiffFieldCircle_coe (n : ℕ) (a γ : ℕ → ℝ) (α ψ : ℝ) :
    phaseDiffFieldCircle n a γ α (ψ : AddCircle (2 * Real.pi)) = phaseDiffField n a γ α ψ :=
  Function.Periodic.lift_coe (phaseDiffField_periodic n a γ α) ψ

/-- Equilibrium at $0 \in \mathbb{T}$ for `phaseDiffFieldCircle`. -/
theorem phaseDiffFieldCircle_zero (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    phaseDiffFieldCircle n a γ α 0 = 0 := by
  change phaseDiffFieldCircle n a γ α ((0 : ℝ) : AddCircle (2 * Real.pi)) = 0
  rw [phaseDiffFieldCircle_coe, phaseDiffField_zero_right]

/-- Equilibrium at $\pi \in \mathbb{T}$ for `phaseDiffFieldCircle`. -/
theorem phaseDiffFieldCircle_pi (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    phaseDiffFieldCircle n a γ α (Real.pi : AddCircle (2 * Real.pi)) = 0 := by
  rw [phaseDiffFieldCircle_coe, phaseDiffField_pi_right]

end PhaseDiff

/-! ### Eqs. (5)--(6): Bifurcation and criticality Taylor coefficients -/

section Criticality

/-- Exact first-order Taylor coefficient of `phaseDiffField` at $\psi = 0$. -/
noncomputable def critD1Zero (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) : ℝ :=
  -∑ m ∈ Finset.Icc 1 n, (m : ℝ) * a m * Real.cos (m * α + γ m)

/-- Definitional unfolding of `critD1Zero`. -/
theorem critD1Zero_def (n : ℕ) (a γ : ℕ → ℝ) :
    critD1Zero n a γ =
      fun α ↦ -∑ m ∈ Finset.Icc 1 n, (m : ℝ) * a m * Real.cos (m * α + γ m) := by
  rfl

/-- Pointwise evaluation of `critD1Zero`. -/
@[simp]
theorem critD1Zero_apply (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    critD1Zero n a γ α =
      -∑ m ∈ Finset.Icc 1 n, (m : ℝ) * a m * Real.cos (m * α + γ m) := by
  rfl

/-- Exact third-order Taylor coefficient of `phaseDiffField` at $\psi = 0$. -/
noncomputable def critD3Zero (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) : ℝ :=
  (1 / 6 : ℝ) * ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 3 * a m * Real.cos (m * α + γ m)

/-- Definitional unfolding of `critD3Zero`. -/
theorem critD3Zero_def (n : ℕ) (a γ : ℕ → ℝ) :
    critD3Zero n a γ =
      fun α ↦ (1 / 6 : ℝ) * ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 3 * a m * Real.cos (m * α + γ m) := by
  rfl

/-- Pointwise evaluation of `critD3Zero`. -/
@[simp]
theorem critD3Zero_apply (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    critD3Zero n a γ α =
      (1 / 6 : ℝ) * ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 3 * a m * Real.cos (m * α + γ m) := by
  rfl

/-- Exact first-order Taylor coefficient of `phaseDiffField` at $\psi = \pi$. -/
noncomputable def critD1Pi (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) : ℝ :=
  -∑ m ∈ Finset.Icc 1 n, (-1 : ℝ) ^ m * (m : ℝ) * a m * Real.cos (m * α + γ m)

/-- Definitional unfolding of `critD1Pi`. -/
theorem critD1Pi_def (n : ℕ) (a γ : ℕ → ℝ) :
    critD1Pi n a γ =
      fun α ↦ -∑ m ∈ Finset.Icc 1 n, (-1 : ℝ) ^ m * (m : ℝ) * a m * Real.cos (m * α + γ m) := by
  rfl

/-- Pointwise evaluation of `critD1Pi`. -/
@[simp]
theorem critD1Pi_apply (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    critD1Pi n a γ α =
      -∑ m ∈ Finset.Icc 1 n, (-1 : ℝ) ^ m * (m : ℝ) * a m * Real.cos (m * α + γ m) := by
  rfl

/-- Exact third-order Taylor coefficient of `phaseDiffField` at $\psi = \pi$. -/
noncomputable def critD3Pi (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) : ℝ :=
  (1 / 6 : ℝ) *
    ∑ m ∈ Finset.Icc 1 n, (-1 : ℝ) ^ m * (m : ℝ) ^ 3 * a m * Real.cos (m * α + γ m)

/-- Definitional unfolding of `critD3Pi`. -/
theorem critD3Pi_def (n : ℕ) (a γ : ℕ → ℝ) :
    critD3Pi n a γ =
      fun α ↦
        (1 / 6 : ℝ) *
          ∑ m ∈ Finset.Icc 1 n, (-1 : ℝ) ^ m * (m : ℝ) ^ 3 * a m * Real.cos (m * α + γ m) := by
  rfl

/-- Pointwise evaluation of `critD3Pi`. -/
@[simp]
theorem critD3Pi_apply (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    critD3Pi n a γ α =
      (1 / 6 : ℝ) *
        ∑ m ∈ Finset.Icc 1 n, (-1 : ℝ) ^ m * (m : ℝ) ^ 3 * a m * Real.cos (m * α + γ m) := by
  rfl

/-- Literal coefficient $D_1(0; \alpha)$ in Eq. (5a). -/
noncomputable def litD1Zero (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n, (m : ℝ) * a m * Real.cos (m * α + γ m)

/-- Definitional unfolding of `litD1Zero`. -/
theorem litD1Zero_def (n : ℕ) (a γ : ℕ → ℝ) :
    litD1Zero n a γ =
      fun α ↦ ∑ m ∈ Finset.Icc 1 n, (m : ℝ) * a m * Real.cos (m * α + γ m) := by
  rfl

/-- Pointwise evaluation of `litD1Zero`. -/
theorem litD1Zero_apply (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    litD1Zero n a γ α = ∑ m ∈ Finset.Icc 1 n, (m : ℝ) * a m * Real.cos (m * α + γ m) := by
  rfl

/-- `litD1Zero` is the negative of the exact linear coefficient `critD1Zero`. -/
@[simp]
theorem litD1Zero_eq_neg (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    litD1Zero n a γ α = -critD1Zero n a γ α := by
  rw [litD1Zero_apply, critD1Zero_apply, neg_neg]

/-- Literal coefficient $D_3(0; \alpha)$ in Eq. (5b). -/
noncomputable def litD3Zero (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) : ℝ :=
  -(1 / 6 : ℝ) * ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 3 * a m * Real.cos (m * α + γ m)

/-- Definitional unfolding of `litD3Zero`. -/
theorem litD3Zero_def (n : ℕ) (a γ : ℕ → ℝ) :
    litD3Zero n a γ =
      fun α ↦ -(1 / 6 : ℝ) * ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 3 * a m * Real.cos (m * α + γ m) := by
  rfl

/-- Pointwise evaluation of `litD3Zero`. -/
theorem litD3Zero_apply (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    litD3Zero n a γ α =
      -(1 / 6 : ℝ) * ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 3 * a m * Real.cos (m * α + γ m) := by
  rfl

/-- `litD3Zero` is the negative of the exact cubic coefficient `critD3Zero`. -/
@[simp]
theorem litD3Zero_eq_neg (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    litD3Zero n a γ α = -critD3Zero n a γ α := by
  rw [litD3Zero_apply, critD3Zero_apply, neg_mul]

/-- Literal coefficient $D_1(\pi; \alpha)$ in Eq. (6a). -/
noncomputable def litD1Pi (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n, (-1 : ℝ) ^ m * (m : ℝ) * a m * Real.cos (m * α + γ m)

/-- Definitional unfolding of `litD1Pi`. -/
theorem litD1Pi_def (n : ℕ) (a γ : ℕ → ℝ) :
    litD1Pi n a γ =
      fun α ↦ ∑ m ∈ Finset.Icc 1 n, (-1 : ℝ) ^ m * (m : ℝ) * a m * Real.cos (m * α + γ m) := by
  rfl

/-- Pointwise evaluation of `litD1Pi`. -/
theorem litD1Pi_apply (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    litD1Pi n a γ α =
      ∑ m ∈ Finset.Icc 1 n, (-1 : ℝ) ^ m * (m : ℝ) * a m * Real.cos (m * α + γ m) := by
  rfl

/-- `litD1Pi` is the negative of the exact linear coefficient `critD1Pi`. -/
@[simp]
theorem litD1Pi_eq_neg (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    litD1Pi n a γ α = -critD1Pi n a γ α := by
  rw [litD1Pi_apply, critD1Pi_apply, neg_neg]

/-- Literal coefficient $D_3(\pi; \alpha)$ in Eq. (6b). -/
noncomputable def litD3Pi (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) : ℝ :=
  -(1 / 6 : ℝ) *
    ∑ m ∈ Finset.Icc 1 n, (-1 : ℝ) ^ m * (m : ℝ) ^ 3 * a m * Real.cos (m * α + γ m)

/-- Definitional unfolding of `litD3Pi`. -/
theorem litD3Pi_def (n : ℕ) (a γ : ℕ → ℝ) :
    litD3Pi n a γ =
      fun α ↦
        -(1 / 6 : ℝ) *
          ∑ m ∈ Finset.Icc 1 n, (-1 : ℝ) ^ m * (m : ℝ) ^ 3 * a m * Real.cos (m * α + γ m) := by
  rfl

/-- Pointwise evaluation of `litD3Pi`. -/
theorem litD3Pi_apply (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    litD3Pi n a γ α =
      -(1 / 6 : ℝ) *
        ∑ m ∈ Finset.Icc 1 n, (-1 : ℝ) ^ m * (m : ℝ) ^ 3 * a m * Real.cos (m * α + γ m) := by
  rfl

/-- `litD3Pi` is the negative of the exact cubic coefficient `critD3Pi`. -/
@[simp]
theorem litD3Pi_eq_neg (n : ℕ) (a γ : ℕ → ℝ) (α : ℝ) :
    litD3Pi n a γ α = -critD3Pi n a γ α := by
  rw [litD3Pi_apply, critD3Pi_apply, neg_mul]

end Criticality

/-! ### Eq. (11): Hansel--Mato--Meunier (HMM) 2-harmonic coupling and sign erratum -/

section HMM

/-- Phase-shifted Hansel--Mato--Meunier (HMM) 2-harmonic coupling function (Eq. (11a)):
$g(\theta) = \sin(\theta - \tau) - r \sin(2(\theta - \tau))$. -/
noncomputable def hmmCoupling (r τ θ : ℝ) : ℝ :=
  Real.sin (θ - τ) - r * Real.sin (2 * (θ - τ))

/-- Definitional unfolding of `hmmCoupling`. -/
theorem hmmCoupling_def (r τ : ℝ) :
    hmmCoupling r τ = fun θ ↦ Real.sin (θ - τ) - r * Real.sin (2 * (θ - τ)) := by
  rfl

/-- Pointwise evaluation of `hmmCoupling`. -/
@[simp]
theorem hmmCoupling_apply (r τ θ : ℝ) :
    hmmCoupling r τ θ = Real.sin (θ - τ) - r * Real.sin (2 * (θ - τ)) := by
  rfl

/-- Expresses `hmmCoupling` as a 2-harmonic `couplingFn` at shifted phase $\phi - \tau$. -/
theorem hmmCoupling_eq_couplingFn (r τ φ : ℝ) :
    hmmCoupling r τ φ =
      couplingFn 2 (fun m ↦ if m = 1 then 2 else if m = 2 then -2 * r else 0)
        (fun _ ↦ 0) (φ - τ) := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  simp only [hmmCoupling_apply, couplingFn_apply, hIcc]
  rw [Finset.sum_pair (by norm_num)]
  simp only [Nat.cast_one, one_mul, add_zero, Nat.cast_ofNat, ↓reduceIte,
    show (2 : ℕ) ≠ 1 by norm_num]
  ring

/-- Literal complex exponential RHS printed in Eq. (11b) (`GoingStrong_FINAL.tex:674-675`):
$-\frac{i}{2} e^{i\tau} e^{-i\theta} + \frac{ir}{2} e^{2i\tau} e^{-2i\theta} + \mathrm{cc}$. -/
noncomputable def hmmLitComplexRHS (r τ θ : ℝ) : ℂ :=
  let z : ℂ :=
    -(Complex.I / 2) * Complex.exp (Complex.I * (τ : ℂ)) *
        Complex.exp (-Complex.I * (θ : ℂ)) +
      (Complex.I * (r : ℂ) / 2) * Complex.exp (2 * Complex.I * (τ : ℂ)) *
        Complex.exp (-2 * Complex.I * (θ : ℂ))
  z + star z

/-- Definitional unfolding of `hmmLitComplexRHS`. -/
theorem hmmLitComplexRHS_def (r τ : ℝ) :
    hmmLitComplexRHS r τ = fun θ : ℝ ↦
      let z : ℂ :=
        -(Complex.I / 2) * Complex.exp (Complex.I * (τ : ℂ)) *
            Complex.exp (-Complex.I * (θ : ℂ)) +
          (Complex.I * (r : ℂ) / 2) * Complex.exp (2 * Complex.I * (τ : ℂ)) *
            Complex.exp (-2 * Complex.I * (θ : ℂ))
      z + star z := by
  rfl

/-- Pointwise evaluation of `hmmLitComplexRHS`. -/
@[simp]
theorem hmmLitComplexRHS_apply (r τ θ : ℝ) :
    hmmLitComplexRHS r τ θ =
      let z : ℂ :=
        -(Complex.I / 2) * Complex.exp (Complex.I * (τ : ℂ)) *
            Complex.exp (-Complex.I * (θ : ℂ)) +
          (Complex.I * (r : ℂ) / 2) * Complex.exp (2 * Complex.I * (τ : ℂ)) *
            Complex.exp (-2 * Complex.I * (θ : ℂ))
      z + star z := by
  rfl

/-- Exact evaluation of Eq. (11b): the literal complex RHS equals `-hmmCoupling r τ θ`. -/
theorem hmmLitComplexRHS_eq_neg_hmmCoupling (r τ θ : ℝ) :
    hmmLitComplexRHS r τ θ = (-hmmCoupling r τ θ : ℂ) := by
  rw [hmmLitComplexRHS_apply, hmmCoupling_apply]
  dsimp only
  have he1 : Complex.exp (Complex.I * (τ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) =
      Complex.exp (((-(θ - τ) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have he2 : Complex.exp (2 * Complex.I * (τ : ℂ)) * Complex.exp (-2 * Complex.I * (θ : ℂ)) =
      Complex.exp (((-(2 * (θ - τ)) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hhalf : Complex.I / 2 = ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hrhalf : Complex.I * (r : ℂ) / 2 = ((r / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [mul_assoc (-(Complex.I / 2)), he1, mul_assoc (Complex.I * (r : ℂ) / 2), he2,
    hhalf, hrhalf, Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Real.cos_neg, Real.sin_neg]
  rw [show star = starRingEnd ℂ from rfl]
  simp only [map_add, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.neg_im]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re, Complex.neg_re]
    ring

/-- Counterexample witnessing the sign reversal in Eq. (11b) (`GoingStrong_FINAL.tex:674-675`).
-/
theorem erratum_eq11_complex_identity_disproof :
    hmmLitComplexRHS 0 0 (Real.pi / 2) ≠ (hmmCoupling 0 0 (Real.pi / 2) : ℂ) := by
  rw [hmmLitComplexRHS_eq_neg_hmmCoupling]
  have hval : hmmCoupling 0 0 (Real.pi / 2) = 1 := by
    simp [hmmCoupling_apply]
  rw [hval]
  norm_num

/-- Counterexample at the paper's Section 4 choice $r = 1/2$ (`GoingStrong_FINAL.tex:681`). -/
theorem erratum_eq11_complex_identity_disproof_half :
    hmmLitComplexRHS (1 / 2) 0 (Real.pi / 2) ≠
      (hmmCoupling (1 / 2) 0 (Real.pi / 2) : ℂ) := by
  rw [hmmLitComplexRHS_eq_neg_hmmCoupling]
  have hval : hmmCoupling (1 / 2) 0 (Real.pi / 2) = 1 := by
    simp [hmmCoupling_apply, show 2 * (Real.pi / 2) = Real.pi by ring]
  rw [hval]
  norm_num

end HMM

end Papers.arxiv_2402_16471
