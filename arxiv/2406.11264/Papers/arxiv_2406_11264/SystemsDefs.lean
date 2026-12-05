module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchun Bi, Jun Zheng, Guchuan Zhu,
   "Input-to-State Stabilization of 1-D Parabolic PDEs under Output Feedback Control",
   arXiv:2406.11264, https://arxiv.org/abs/2406.11264. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_11264.Domains

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# PDE System Solution Predicates, Control Laws, Compatibility, and Forcing Bounds

Defines the six parabolic PDE solution predicates for the plant `(1)`, plant target `(8)`,
observer `(21)`, state estimation error `(26)`, error target `(28)`, and observer target `(35)`
systems via a unified Robin-Dirichlet target predicate `IsRobinDirichletTargetSol`, together with
the state and output feedback control laws `(12)` and `(33)`, initial-boundary compatibility
conditions (unnumbered displays in §§3.2.1 and 4.2), `IsC21On` algebraic closure, horizon
monotonicity, subtraction equivalence `(1) - (21) → (26)`, boundary continuity extensions, and
`L^∞` forcing bounds.

## Main declarations

* `intervalMaxNorm`: uniform supremum `max_{x ∈ [0,1]} |p(x)|`.
* `stateFeedbackLaw`, `outputFeedbackLaw`, `observerOutput`: feedback laws `(12)`, `(33)` and
  boundary measurement `y(t) = u(0, t) + d_m(t)` (`(20)`).
* `targetPsi`, `errorTildeF`, `errorTildeD0`, `errorTildePsi`, `observerBrevePsi`, `observerKp`:
  Volterra-induced forcing terms and observer gain expressions.
* `IsRobinDirichletTargetSol`, `IsPlantSol`, `IsPlantTargetSol`, `IsObserverSol`, `IsErrorSol`,
  `IsErrorTargetSol`, `IsObserverTargetSol`: classical solution predicates.
* `IsPlantCompatible`, `IsObserverCompatible`: initial-boundary compatibility predicates.
* `IsC21On.neg`, `IsC21On.sub`, `IsPlantSol.sub_isObserverSol_isErrorSol`,
  `eqOn_Icc_of_eqOn_Ioo_right`, `eqOn_Icc_of_eqOn_Ioo_init`, and `L^∞` forcing estimates.

## Source correspondence

* `ISS_Dirichlet_arxiv_0617.tex` (`arXiv:2406.11264`, §2 `(1)`,
  §3 `(8)–(9)`, `(12)`, §4 `(20)–(21)`, `(26)`, `(28)–(30)`, §5 `(33)`, `(35)`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2406_11264

/-! ### 1. Interval Supremum Norm, Feedback Control Laws, and Measured Output -/

/-- Uniform supremum `max_{x ∈ [0, 1]} |p(x)|` on `[0, 1]`. -/
def intervalMaxNorm (p : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |p x|) '' Icc (0 : ℝ) 1)

theorem intervalMaxNorm_def (p : ℝ → ℝ) :
    intervalMaxNorm p = sSup ((fun x ↦ |p x|) '' Icc (0 : ℝ) 1) := by rfl

@[simp]
theorem intervalMaxNorm_nonneg (p : ℝ → ℝ) : 0 ≤ intervalMaxNorm p := by
  by_cases hbdd : BddAbove ((fun x ↦ |p x|) '' Icc (0 : ℝ) 1)
  · exact le_csSup_of_le hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ (abs_nonneg _)
  · simp [intervalMaxNorm_def, Real.sSup_of_not_bddAbove hbdd]

/-- Pointwise bound on `[0, 1]` by `intervalMaxNorm` for continuous functions. -/
theorem abs_le_intervalMaxNorm_of_continuousOn {p : ℝ → ℝ}
    (hp : ContinuousOn p (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |p x| ≤ intervalMaxNorm p :=
  le_csSup (isCompact_Icc.image_of_continuousOn hp.abs).bddAbove ⟨x, hx, rfl⟩

/-- Backstepping state-feedback control law `U(t) := ∫_0^1 k(1, z) u(z, t) dz` from `(12)`. -/
def stateFeedbackLaw (k : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, k (1, z) * u (z, t)

theorem stateFeedbackLaw_def (k u : ℝ × ℝ → ℝ) (t : ℝ) :
    stateFeedbackLaw k u t = ∫ z in (0 : ℝ)..1, k (1, z) * u (z, t) := by rfl

@[simp] theorem stateFeedbackLaw_apply (k u : ℝ × ℝ → ℝ) (t : ℝ) :
    stateFeedbackLaw k u t = ∫ z in (0 : ℝ)..1, k (1, z) * u (z, t) := by rfl

/-- Observer-based output-feedback control law `U(t) := ∫_0^1 k(1, z) uHat(z, t) dz` from `(33)`. -/
def outputFeedbackLaw (k : ℝ × ℝ → ℝ) (uHat : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, k (1, z) * uHat (z, t)

theorem outputFeedbackLaw_def (k uHat : ℝ × ℝ → ℝ) (t : ℝ) :
    outputFeedbackLaw k uHat t = ∫ z in (0 : ℝ)..1, k (1, z) * uHat (z, t) := by rfl

@[simp] theorem outputFeedbackLaw_apply (k uHat : ℝ × ℝ → ℝ) (t : ℝ) :
    outputFeedbackLaw k uHat t = ∫ z in (0 : ℝ)..1, k (1, z) * uHat (z, t) := by rfl

/-- Measured boundary output `y(t) := u(0, t) + d_m(t)` from `(20)`. -/
def observerOutput (dₘ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (t : ℝ) : ℝ := u (0, t) + dₘ t

theorem observerOutput_def (dₘ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (t : ℝ) :
    observerOutput dₘ u t = u (0, t) + dₘ t := by rfl

@[simp] theorem observerOutput_apply (dₘ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (t : ℝ) :
    observerOutput dₘ u t = u (0, t) + dₘ t := by rfl

/-! ### 2. Induced Forcing Terms and Observer Kernel Expressions -/

/-- Plant target forcing `ψ(x, t) := f(x, t) - ∫_0^x k(x, z) f(z, t) dz + k(x, 0) d₀(t)`
from `(9)`. -/
def targetPsi (k : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) (d₀ : ℝ → ℝ) (pt : ℝ × ℝ) : ℝ :=
  f pt - (∫ z in (0 : ℝ)..pt.1, k (pt.1, z) * f (z, pt.2)) + k (pt.1, 0) * d₀ pt.2

theorem targetPsi_def (k f : ℝ × ℝ → ℝ) (d₀ : ℝ → ℝ) (pt : ℝ × ℝ) :
    targetPsi k f d₀ pt =
      f pt - (∫ z in (0 : ℝ)..pt.1, k (pt.1, z) * f (z, pt.2)) + k (pt.1, 0) * d₀ pt.2 := by rfl

@[simp] theorem targetPsi_apply (k f : ℝ × ℝ → ℝ) (d₀ : ℝ → ℝ) (x t : ℝ) :
    targetPsi k f d₀ (x, t) =
      f (x, t) - (∫ z in (0 : ℝ)..x, k (x, z) * f (z, t)) + k (x, 0) * d₀ t := by rfl

/-- Error-system in-domain disturbance `\tilde{f}(x, t) := f(x, t) - p(x) d_m(t)`. -/
def errorTildeF (p : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (dₘ : ℝ → ℝ) (pt : ℝ × ℝ) : ℝ :=
  f pt - p pt.1 * dₘ pt.2

theorem errorTildeF_def (p : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (dₘ : ℝ → ℝ) (pt : ℝ × ℝ) :
    errorTildeF p f dₘ pt = f pt - p pt.1 * dₘ pt.2 := by rfl

@[simp] theorem errorTildeF_apply (p : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (dₘ : ℝ → ℝ) (x t : ℝ) :
    errorTildeF p f dₘ (x, t) = f (x, t) - p x * dₘ t := by rfl

/-- Error-system Robin boundary disturbance `\tilde{d}_0(t) := d_0(t) + p_0 d_m(t)`. -/
def errorTildeD0 (p₀ : ℝ) (d₀ dₘ : ℝ → ℝ) (t : ℝ) : ℝ := d₀ t + p₀ * dₘ t

theorem errorTildeD0_def (p₀ : ℝ) (d₀ dₘ : ℝ → ℝ) (t : ℝ) :
    errorTildeD0 p₀ d₀ dₘ t = d₀ t + p₀ * dₘ t := by rfl

@[simp] theorem errorTildeD0_apply (p₀ : ℝ) (d₀ dₘ : ℝ → ℝ) (t : ℝ) :
    errorTildeD0 p₀ d₀ dₘ t = d₀ t + p₀ * dₘ t := by rfl

/-- Error target forcing
`\tilde{ψ}(x, t) := \tilde{f}(x, t) - ∫_0^x m(x, z) \tilde{f}(z, t) dz + m(x, 0) \tilde{d}_0(t)`. -/
def errorTildePsi (m : ℝ × ℝ → ℝ) (p : ℝ → ℝ) (p₀ : ℝ) (f : ℝ × ℝ → ℝ)
    (d₀ dₘ : ℝ → ℝ) (pt : ℝ × ℝ) : ℝ :=
  errorTildeF p f dₘ pt -
    (∫ z in (0 : ℝ)..pt.1, m (pt.1, z) * errorTildeF p f dₘ (z, pt.2)) +
    m (pt.1, 0) * errorTildeD0 p₀ d₀ dₘ pt.2

theorem errorTildePsi_def (m : ℝ × ℝ → ℝ) (p : ℝ → ℝ) (p₀ : ℝ) (f : ℝ × ℝ → ℝ)
    (d₀ dₘ : ℝ → ℝ) (pt : ℝ × ℝ) :
    errorTildePsi m p p₀ f d₀ dₘ pt = errorTildeF p f dₘ pt -
      (∫ z in (0 : ℝ)..pt.1, m (pt.1, z) * errorTildeF p f dₘ (z, pt.2)) +
      m (pt.1, 0) * errorTildeD0 p₀ d₀ dₘ pt.2 := by rfl

theorem errorTildePsi_apply (m : ℝ × ℝ → ℝ) (p : ℝ → ℝ) (p₀ : ℝ) (f : ℝ × ℝ → ℝ)
    (d₀ dₘ : ℝ → ℝ) (x t : ℝ) :
    errorTildePsi m p p₀ f d₀ dₘ (x, t) = errorTildeF p f dₘ (x, t) -
      (∫ z in (0 : ℝ)..x, m (x, z) * errorTildeF p f dₘ (z, t)) +
      m (x, 0) * errorTildeD0 p₀ d₀ dₘ t := by rfl

/-- `errorTildePsi` coincides with `targetPsi` applied to `errorTildeF` and `errorTildeD0`. -/
theorem errorTildePsi_eq_targetPsi (m : ℝ × ℝ → ℝ) (p : ℝ → ℝ) (p₀ : ℝ) (f : ℝ × ℝ → ℝ)
    (d₀ dₘ : ℝ → ℝ) :
    errorTildePsi m p p₀ f d₀ dₘ = targetPsi m (errorTildeF p f dₘ) (errorTildeD0 p₀ d₀ dₘ) := by
  rfl

/-- Observer target measurement-noise forcing
`\breve{ψ}(x, t) := p(x) d_m(t) - ∫_0^x k(x, z) p(z) d_m(t) dz - p_0 k(x, 0) d_m(t)`. -/
def observerBrevePsi (k : ℝ × ℝ → ℝ) (p : ℝ → ℝ) (p₀ : ℝ) (dₘ : ℝ → ℝ) (pt : ℝ × ℝ) : ℝ :=
  p pt.1 * dₘ pt.2 - (∫ z in (0 : ℝ)..pt.1, k (pt.1, z) * (p z * dₘ pt.2)) -
    p₀ * k (pt.1, 0) * dₘ pt.2

theorem observerBrevePsi_def (k : ℝ × ℝ → ℝ) (p : ℝ → ℝ) (p₀ : ℝ) (dₘ : ℝ → ℝ) (pt : ℝ × ℝ) :
    observerBrevePsi k p p₀ dₘ pt = p pt.1 * dₘ pt.2 -
      (∫ z in (0 : ℝ)..pt.1, k (pt.1, z) * (p z * dₘ pt.2)) - p₀ * k (pt.1, 0) * dₘ pt.2 := by
  rfl

@[simp] theorem observerBrevePsi_apply (k : ℝ × ℝ → ℝ) (p : ℝ → ℝ) (p₀ : ℝ) (dₘ : ℝ → ℝ)
    (x t : ℝ) :
    observerBrevePsi k p p₀ dₘ (x, t) =
      p x * dₘ t - (∫ z in (0 : ℝ)..x, k (x, z) * (p z * dₘ t)) - p₀ * k (x, 0) * dₘ t := by
  rfl

/-- Observer target coupling gain `K_p(x) := p(x) - p_0 k(x, 0) - ∫_0^x k(x, z) p(z) dz`. -/
def observerKp (k : ℝ × ℝ → ℝ) (p : ℝ → ℝ) (p₀ : ℝ) (x : ℝ) : ℝ :=
  p x - p₀ * k (x, 0) - ∫ z in (0 : ℝ)..x, k (x, z) * p z

theorem observerKp_def (k : ℝ × ℝ → ℝ) (p : ℝ → ℝ) (p₀ : ℝ) (x : ℝ) :
    observerKp k p p₀ x = p x - p₀ * k (x, 0) - ∫ z in (0 : ℝ)..x, k (x, z) * p z := by rfl

@[simp] theorem observerKp_apply (k : ℝ × ℝ → ℝ) (p : ℝ → ℝ) (p₀ : ℝ) (x : ℝ) :
    observerKp k p p₀ x = p x - p₀ * k (x, 0) - ∫ z in (0 : ℝ)..x, k (x, z) * p z := by rfl

/-- Factorization `\breve{ψ}(x, t) = K_p(x) d_m(t)`. -/
theorem observerBrevePsi_eq_observerKp_mul (k : ℝ × ℝ → ℝ) (p : ℝ → ℝ) (p₀ : ℝ)
    (dₘ : ℝ → ℝ) (pt : ℝ × ℝ) :
    observerBrevePsi k p p₀ dₘ pt = observerKp k p p₀ pt.1 * dₘ pt.2 := by
  rw [observerBrevePsi_def, observerKp_def]
  have hint :
      (∫ z in (0 : ℝ)..pt.1, k (pt.1, z) * (p z * dₘ pt.2)) =
        (∫ z in (0 : ℝ)..pt.1, k (pt.1, z) * p z) * dₘ pt.2 := by
    simpa [mul_assoc] using intervalIntegral.integral_mul_const
      (a := (0 : ℝ)) (b := pt.1) (dₘ pt.2) (fun z ↦ k (pt.1, z) * p z)
  rw [hint]
  ring

/-! ### 3. PDE System Solution Predicates and Compatibility Conditions -/

/-- Unified classical solution predicate for Robin-Dirichlet target parabolic PDEs on `Q_T`:
`w_t = w_{xx} - cCoeff(t) w + psi`, `w_x(0, t) = b w(0, t) + d₀(t)`, `w(1, t) = d₁(t)`,
`w(x, 0) = w₀(x)`. -/
def IsRobinDirichletTargetSol (cCoeff : ℝ → ℝ) (b : ℝ) (psi : ℝ × ℝ → ℝ)
    (d₀ d₁ w₀ : ℝ → ℝ) (w : ℝ × ℝ → ℝ) (T : ℝ) : Prop :=
  IsC21On w T ∧
    (∀ pt ∈ qtOpen T,
      partialSnd w pt = partialFst (partialFst w) pt - cCoeff pt.2 * w pt + psi pt) ∧
    (∀ t ∈ Ioo (0 : ℝ) T, spatialDeriv w (0, t) = b * w (0, t) + d₀ t) ∧
    (∀ t ∈ Ioo (0 : ℝ) T, w (1, t) = d₁ t) ∧ (∀ x ∈ Ioo (0 : ℝ) 1, w (x, 0) = w₀ x)

theorem isRobinDirichletTargetSol_def (cCoeff : ℝ → ℝ) (b : ℝ) (psi : ℝ × ℝ → ℝ)
    (d₀ d₁ w₀ : ℝ → ℝ) (w : ℝ × ℝ → ℝ) (T : ℝ) :
    IsRobinDirichletTargetSol cCoeff b psi d₀ d₁ w₀ w T =
      (IsC21On w T ∧ (∀ pt ∈ qtOpen T,
        partialSnd w pt = partialFst (partialFst w) pt - cCoeff pt.2 * w pt + psi pt) ∧
        (∀ t ∈ Ioo (0 : ℝ) T, spatialDeriv w (0, t) = b * w (0, t) + d₀ t) ∧
        (∀ t ∈ Ioo (0 : ℝ) T, w (1, t) = d₁ t) ∧
        (∀ x ∈ Ioo (0 : ℝ) 1, w (x, 0) = w₀ x)) := by rfl

@[simp] theorem isRobinDirichletTargetSol_iff {cCoeff : ℝ → ℝ} {b : ℝ} {psi : ℝ × ℝ → ℝ}
    {d₀ d₁ w₀ : ℝ → ℝ} {w : ℝ × ℝ → ℝ} {T : ℝ} :
    IsRobinDirichletTargetSol cCoeff b psi d₀ d₁ w₀ w T ↔
      IsC21On w T ∧ (∀ pt ∈ qtOpen T,
        partialSnd w pt = partialFst (partialFst w) pt - cCoeff pt.2 * w pt + psi pt) ∧
        (∀ t ∈ Ioo (0 : ℝ) T, spatialDeriv w (0, t) = b * w (0, t) + d₀ t) ∧
        (∀ t ∈ Ioo (0 : ℝ) T, w (1, t) = d₁ t) ∧
        (∀ x ∈ Ioo (0 : ℝ) 1, w (x, 0) = w₀ x) := by rfl

/-- Classical solution predicate for the original plant PDE `(1)` on `Q_T`. -/
def IsPlantSol (lam : ℝ → ℝ) (q : ℝ) (f : ℝ × ℝ → ℝ) (d₀ d₁ u₀ U : ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) (T : ℝ) : Prop :=
  IsC21On u T ∧
    (∀ pt ∈ qtOpen T,
      partialSnd u pt = partialFst (partialFst u) pt + lam pt.2 * u pt + f pt) ∧
    (∀ t ∈ Ioo (0 : ℝ) T, spatialDeriv u (0, t) = q * u (0, t) + d₀ t) ∧
    (∀ t ∈ Ioo (0 : ℝ) T, u (1, t) = U t + d₁ t) ∧ (∀ x ∈ Ioo (0 : ℝ) 1, u (x, 0) = u₀ x)

theorem isPlantSol_def (lam : ℝ → ℝ) (q : ℝ) (f : ℝ × ℝ → ℝ) (d₀ d₁ u₀ U : ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) (T : ℝ) :
    IsPlantSol lam q f d₀ d₁ u₀ U u T =
      (IsC21On u T ∧ (∀ pt ∈ qtOpen T,
        partialSnd u pt = partialFst (partialFst u) pt + lam pt.2 * u pt + f pt) ∧
        (∀ t ∈ Ioo (0 : ℝ) T, spatialDeriv u (0, t) = q * u (0, t) + d₀ t) ∧
        (∀ t ∈ Ioo (0 : ℝ) T, u (1, t) = U t + d₁ t) ∧
        (∀ x ∈ Ioo (0 : ℝ) 1, u (x, 0) = u₀ x)) := by rfl

@[simp] theorem isPlantSol_iff {lam : ℝ → ℝ} {q : ℝ} {f : ℝ × ℝ → ℝ} {d₀ d₁ u₀ U : ℝ → ℝ}
    {u : ℝ × ℝ → ℝ} {T : ℝ} :
    IsPlantSol lam q f d₀ d₁ u₀ U u T ↔
      IsC21On u T ∧ (∀ pt ∈ qtOpen T,
        partialSnd u pt = partialFst (partialFst u) pt + lam pt.2 * u pt + f pt) ∧
        (∀ t ∈ Ioo (0 : ℝ) T, spatialDeriv u (0, t) = q * u (0, t) + d₀ t) ∧
        (∀ t ∈ Ioo (0 : ℝ) T, u (1, t) = U t + d₁ t) ∧
        (∀ x ∈ Ioo (0 : ℝ) 1, u (x, 0) = u₀ x) := by rfl

/-- Classical solution predicate for the plant target PDE `(8)` on `Q_T`. -/
def IsPlantTargetSol (k : ℝ × ℝ → ℝ) (lam : ℝ → ℝ) (c₀ q : ℝ) (f : ℝ × ℝ → ℝ)
    (d₀ d₁ u₀ : ℝ → ℝ) (w : ℝ × ℝ → ℝ) (T : ℝ) : Prop :=
  IsRobinDirichletTargetSol (cFun lam c₀) q (targetPsi k f d₀) d₀ d₁ (volterraFwd01 k u₀) w T

theorem isPlantTargetSol_def (k : ℝ × ℝ → ℝ) (lam : ℝ → ℝ) (c₀ q : ℝ) (f : ℝ × ℝ → ℝ)
    (d₀ d₁ u₀ : ℝ → ℝ) (w : ℝ × ℝ → ℝ) (T : ℝ) :
    IsPlantTargetSol k lam c₀ q f d₀ d₁ u₀ w T =
      IsRobinDirichletTargetSol (cFun lam c₀) q (targetPsi k f d₀) d₀ d₁
        (volterraFwd01 k u₀) w T := by rfl

@[simp] theorem isPlantTargetSol_iff {k : ℝ × ℝ → ℝ} {lam : ℝ → ℝ} {c₀ q : ℝ} {f : ℝ × ℝ → ℝ}
    {d₀ d₁ u₀ : ℝ → ℝ} {w : ℝ × ℝ → ℝ} {T : ℝ} :
    IsPlantTargetSol k lam c₀ q f d₀ d₁ u₀ w T ↔
      IsC21On w T ∧ (∀ pt ∈ qtOpen T, partialSnd w pt =
        partialFst (partialFst w) pt - cFun lam c₀ pt.2 * w pt + targetPsi k f d₀ pt) ∧
        (∀ t ∈ Ioo (0 : ℝ) T, spatialDeriv w (0, t) = q * w (0, t) + d₀ t) ∧
        (∀ t ∈ Ioo (0 : ℝ) T, w (1, t) = d₁ t) ∧
        (∀ x ∈ Ioo (0 : ℝ) 1, w (x, 0) = volterraFwd01 k u₀ x) := by rfl

/-- Classical solution predicate for the Luenberger-type PDE observer `(21)` on `Q_T`. -/
def IsObserverSol (lam : ℝ → ℝ) (q p₀ : ℝ) (p : ℝ → ℝ) (dₘ uHat₀ U : ℝ → ℝ)
    (u uHat : ℝ × ℝ → ℝ) (T : ℝ) : Prop :=
  IsC21On uHat T ∧
    (∀ pt ∈ qtOpen T, partialSnd uHat pt = partialFst (partialFst uHat) pt +
      lam pt.2 * uHat pt + p pt.1 * (observerOutput dₘ u pt.2 - uHat (0, pt.2))) ∧
    (∀ t ∈ Ioo (0 : ℝ) T,
      spatialDeriv uHat (0, t) = q * uHat (0, t) - p₀ * (observerOutput dₘ u t - uHat (0, t))) ∧
    (∀ t ∈ Ioo (0 : ℝ) T, uHat (1, t) = U t) ∧ (∀ x ∈ Ioo (0 : ℝ) 1, uHat (x, 0) = uHat₀ x)

theorem isObserverSol_def (lam : ℝ → ℝ) (q p₀ : ℝ) (p : ℝ → ℝ) (dₘ uHat₀ U : ℝ → ℝ)
    (u uHat : ℝ × ℝ → ℝ) (T : ℝ) :
    IsObserverSol lam q p₀ p dₘ uHat₀ U u uHat T =
      (IsC21On uHat T ∧ (∀ pt ∈ qtOpen T, partialSnd uHat pt = partialFst (partialFst uHat) pt +
        lam pt.2 * uHat pt + p pt.1 * (observerOutput dₘ u pt.2 - uHat (0, pt.2))) ∧
        (∀ t ∈ Ioo (0 : ℝ) T, spatialDeriv uHat (0, t) =
          q * uHat (0, t) - p₀ * (observerOutput dₘ u t - uHat (0, t))) ∧
        (∀ t ∈ Ioo (0 : ℝ) T, uHat (1, t) = U t) ∧
        (∀ x ∈ Ioo (0 : ℝ) 1, uHat (x, 0) = uHat₀ x)) := by rfl

@[simp] theorem isObserverSol_iff {lam : ℝ → ℝ} {q p₀ : ℝ} {p : ℝ → ℝ} {dₘ uHat₀ U : ℝ → ℝ}
    {u uHat : ℝ × ℝ → ℝ} {T : ℝ} :
    IsObserverSol lam q p₀ p dₘ uHat₀ U u uHat T ↔
      IsC21On uHat T ∧ (∀ pt ∈ qtOpen T, partialSnd uHat pt = partialFst (partialFst uHat) pt +
        lam pt.2 * uHat pt + p pt.1 * (observerOutput dₘ u pt.2 - uHat (0, pt.2))) ∧
        (∀ t ∈ Ioo (0 : ℝ) T, spatialDeriv uHat (0, t) =
          q * uHat (0, t) - p₀ * (observerOutput dₘ u t - uHat (0, t))) ∧
        (∀ t ∈ Ioo (0 : ℝ) T, uHat (1, t) = U t) ∧
        (∀ x ∈ Ioo (0 : ℝ) 1, uHat (x, 0) = uHat₀ x) := by rfl

/-- Classical solution predicate for the state estimation error PDE `(26)` on `Q_T`. -/
def IsErrorSol (lam : ℝ → ℝ) (q p₀ : ℝ) (p : ℝ → ℝ) (f : ℝ × ℝ → ℝ)
    (d₀ d₁ dₘ u₀ uHat₀ : ℝ → ℝ) (uTilde : ℝ × ℝ → ℝ) (T : ℝ) : Prop :=
  IsC21On uTilde T ∧
    (∀ pt ∈ qtOpen T, partialSnd uTilde pt = partialFst (partialFst uTilde) pt +
      lam pt.2 * uTilde pt + errorTildeF p f dₘ pt - p pt.1 * uTilde (0, pt.2)) ∧
    (∀ t ∈ Ioo (0 : ℝ) T,
      spatialDeriv uTilde (0, t) = errorTildeD0 p₀ d₀ dₘ t + (q + p₀) * uTilde (0, t)) ∧
    (∀ t ∈ Ioo (0 : ℝ) T, uTilde (1, t) = d₁ t) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, uTilde (x, 0) = u₀ x - uHat₀ x)

theorem isErrorSol_def (lam : ℝ → ℝ) (q p₀ : ℝ) (p : ℝ → ℝ) (f : ℝ × ℝ → ℝ)
    (d₀ d₁ dₘ u₀ uHat₀ : ℝ → ℝ) (uTilde : ℝ × ℝ → ℝ) (T : ℝ) :
    IsErrorSol lam q p₀ p f d₀ d₁ dₘ u₀ uHat₀ uTilde T =
      (IsC21On uTilde T ∧ (∀ pt ∈ qtOpen T, partialSnd uTilde pt =
        partialFst (partialFst uTilde) pt + lam pt.2 * uTilde pt +
          errorTildeF p f dₘ pt - p pt.1 * uTilde (0, pt.2)) ∧
        (∀ t ∈ Ioo (0 : ℝ) T,
          spatialDeriv uTilde (0, t) = errorTildeD0 p₀ d₀ dₘ t + (q + p₀) * uTilde (0, t)) ∧
        (∀ t ∈ Ioo (0 : ℝ) T, uTilde (1, t) = d₁ t) ∧
        (∀ x ∈ Ioo (0 : ℝ) 1, uTilde (x, 0) = u₀ x - uHat₀ x)) := by rfl

@[simp] theorem isErrorSol_iff {lam : ℝ → ℝ} {q p₀ : ℝ} {p : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {d₀ d₁ dₘ u₀ uHat₀ : ℝ → ℝ} {uTilde : ℝ × ℝ → ℝ} {T : ℝ} :
    IsErrorSol lam q p₀ p f d₀ d₁ dₘ u₀ uHat₀ uTilde T ↔
      IsC21On uTilde T ∧ (∀ pt ∈ qtOpen T, partialSnd uTilde pt =
        partialFst (partialFst uTilde) pt + lam pt.2 * uTilde pt +
          errorTildeF p f dₘ pt - p pt.1 * uTilde (0, pt.2)) ∧
        (∀ t ∈ Ioo (0 : ℝ) T,
          spatialDeriv uTilde (0, t) = errorTildeD0 p₀ d₀ dₘ t + (q + p₀) * uTilde (0, t)) ∧
        (∀ t ∈ Ioo (0 : ℝ) T, uTilde (1, t) = d₁ t) ∧
        (∀ x ∈ Ioo (0 : ℝ) 1, uTilde (x, 0) = u₀ x - uHat₀ x) := by rfl

/-- Classical solution predicate for the error target PDE `(28)` on `Q_T`. -/
def IsErrorTargetSol (m : ℝ × ℝ → ℝ) (p : ℝ → ℝ) (lam : ℝ → ℝ) (c₀ q p₀ : ℝ)
    (f : ℝ × ℝ → ℝ) (d₀ d₁ dₘ u₀ uHat₀ : ℝ → ℝ) (wTilde : ℝ × ℝ → ℝ) (T : ℝ) : Prop :=
  IsRobinDirichletTargetSol (cFun lam c₀) (q + p₀ - m (0, 0))
    (errorTildePsi m p p₀ f d₀ dₘ) (errorTildeD0 p₀ d₀ dₘ) d₁
    (volterraFwd01 m (fun x ↦ u₀ x - uHat₀ x)) wTilde T

theorem isErrorTargetSol_def (m : ℝ × ℝ → ℝ) (p : ℝ → ℝ) (lam : ℝ → ℝ) (c₀ q p₀ : ℝ)
    (f : ℝ × ℝ → ℝ) (d₀ d₁ dₘ u₀ uHat₀ : ℝ → ℝ) (wTilde : ℝ × ℝ → ℝ) (T : ℝ) :
    IsErrorTargetSol m p lam c₀ q p₀ f d₀ d₁ dₘ u₀ uHat₀ wTilde T =
      IsRobinDirichletTargetSol (cFun lam c₀) (q + p₀ - m (0, 0))
        (errorTildePsi m p p₀ f d₀ dₘ) (errorTildeD0 p₀ d₀ dₘ) d₁
        (volterraFwd01 m (fun x ↦ u₀ x - uHat₀ x)) wTilde T := by rfl

@[simp] theorem isErrorTargetSol_iff {m : ℝ × ℝ → ℝ} {p : ℝ → ℝ} {lam : ℝ → ℝ} {c₀ q p₀ : ℝ}
    {f : ℝ × ℝ → ℝ} {d₀ d₁ dₘ u₀ uHat₀ : ℝ → ℝ} {wTilde : ℝ × ℝ → ℝ} {T : ℝ} :
    IsErrorTargetSol m p lam c₀ q p₀ f d₀ d₁ dₘ u₀ uHat₀ wTilde T ↔
      IsC21On wTilde T ∧ (∀ pt ∈ qtOpen T, partialSnd wTilde pt =
        partialFst (partialFst wTilde) pt - cFun lam c₀ pt.2 * wTilde pt +
          errorTildePsi m p p₀ f d₀ dₘ pt) ∧
        (∀ t ∈ Ioo (0 : ℝ) T, spatialDeriv wTilde (0, t) =
          (q + p₀ - m (0, 0)) * wTilde (0, t) + errorTildeD0 p₀ d₀ dₘ t) ∧
        (∀ t ∈ Ioo (0 : ℝ) T, wTilde (1, t) = d₁ t) ∧
        (∀ x ∈ Ioo (0 : ℝ) 1, wTilde (x, 0) = volterraFwd01 m (fun y ↦ u₀ y - uHat₀ y) x) := by
  rfl

/-- Classical solution predicate for the observer target PDE `(35)` on `Q_T`. -/
def IsObserverTargetSol (k : ℝ × ℝ → ℝ) (p : ℝ → ℝ) (lam : ℝ → ℝ) (c₀ q p₀ : ℝ)
    (dₘ uHat₀ : ℝ → ℝ) (uTilde wHat : ℝ × ℝ → ℝ) (T : ℝ) : Prop :=
  IsRobinDirichletTargetSol (cFun lam c₀) q
    (fun pt ↦ observerBrevePsi k p p₀ dₘ pt + observerKp k p p₀ pt.1 * uTilde (0, pt.2))
    (fun t ↦ -p₀ * dₘ t - p₀ * uTilde (0, t)) 0 (volterraFwd01 k uHat₀) wHat T

theorem isObserverTargetSol_def (k : ℝ × ℝ → ℝ) (p : ℝ → ℝ) (lam : ℝ → ℝ) (c₀ q p₀ : ℝ)
    (dₘ uHat₀ : ℝ → ℝ) (uTilde wHat : ℝ × ℝ → ℝ) (T : ℝ) :
    IsObserverTargetSol k p lam c₀ q p₀ dₘ uHat₀ uTilde wHat T =
      IsRobinDirichletTargetSol (cFun lam c₀) q
        (fun pt ↦ observerBrevePsi k p p₀ dₘ pt + observerKp k p p₀ pt.1 * uTilde (0, pt.2))
        (fun t ↦ -p₀ * dₘ t - p₀ * uTilde (0, t)) 0 (volterraFwd01 k uHat₀) wHat T := by rfl

@[simp] theorem isObserverTargetSol_iff {k : ℝ × ℝ → ℝ} {p : ℝ → ℝ} {lam : ℝ → ℝ} {c₀ q p₀ : ℝ}
    {dₘ uHat₀ : ℝ → ℝ} {uTilde wHat : ℝ × ℝ → ℝ} {T : ℝ} :
    IsObserverTargetSol k p lam c₀ q p₀ dₘ uHat₀ uTilde wHat T ↔
      IsC21On wHat T ∧ (∀ pt ∈ qtOpen T,
        partialSnd wHat pt = partialFst (partialFst wHat) pt - cFun lam c₀ pt.2 * wHat pt +
          (observerBrevePsi k p p₀ dₘ pt + observerKp k p p₀ pt.1 * uTilde (0, pt.2))) ∧
        (∀ t ∈ Ioo (0 : ℝ) T,
          spatialDeriv wHat (0, t) = q * wHat (0, t) + (-p₀ * dₘ t - p₀ * uTilde (0, t))) ∧
        (∀ t ∈ Ioo (0 : ℝ) T, wHat (1, t) = 0) ∧
        (∀ x ∈ Ioo (0 : ℝ) 1, wHat (x, 0) = volterraFwd01 k uHat₀ x) := by rfl

/-- Initial-boundary compatibility condition (§3.2.1) for the closed-loop plant initial datum
`u₀`. -/
def IsPlantCompatible (k : ℝ × ℝ → ℝ) (q : ℝ) (d₀ d₁ u₀ : ℝ → ℝ) : Prop :=
  derivWithin u₀ (Ici (0 : ℝ)) 0 = q * u₀ 0 + d₀ 0 ∧
    u₀ 1 = (∫ z in (0 : ℝ)..1, k (1, z) * u₀ z) + d₁ 0

theorem isPlantCompatible_def (k : ℝ × ℝ → ℝ) (q : ℝ) (d₀ d₁ u₀ : ℝ → ℝ) :
    IsPlantCompatible k q d₀ d₁ u₀ =
      (derivWithin u₀ (Ici (0 : ℝ)) 0 = q * u₀ 0 + d₀ 0 ∧
        u₀ 1 = (∫ z in (0 : ℝ)..1, k (1, z) * u₀ z) + d₁ 0) := by rfl

@[simp] theorem isPlantCompatible_iff {k : ℝ × ℝ → ℝ} {q : ℝ} {d₀ d₁ u₀ : ℝ → ℝ} :
    IsPlantCompatible k q d₀ d₁ u₀ ↔
      derivWithin u₀ (Ici (0 : ℝ)) 0 = q * u₀ 0 + d₀ 0 ∧
        u₀ 1 = (∫ z in (0 : ℝ)..1, k (1, z) * u₀ z) + d₁ 0 := by rfl

/-- Initial-boundary compatibility condition (§4.2) for the observer initial datum
`\hat{u}_0`. -/
def IsObserverCompatible (k : ℝ × ℝ → ℝ) (q p₀ : ℝ) (dₘ u₀ uHat₀ : ℝ → ℝ) : Prop :=
  derivWithin uHat₀ (Ici (0 : ℝ)) 0 = q * uHat₀ 0 - p₀ * (u₀ 0 + dₘ 0 - uHat₀ 0) ∧
    uHat₀ 1 = ∫ z in (0 : ℝ)..1, k (1, z) * uHat₀ z

theorem isObserverCompatible_def (k : ℝ × ℝ → ℝ) (q p₀ : ℝ) (dₘ u₀ uHat₀ : ℝ → ℝ) :
    IsObserverCompatible k q p₀ dₘ u₀ uHat₀ =
      (derivWithin uHat₀ (Ici (0 : ℝ)) 0 = q * uHat₀ 0 - p₀ * (u₀ 0 + dₘ 0 - uHat₀ 0) ∧
        uHat₀ 1 = ∫ z in (0 : ℝ)..1, k (1, z) * uHat₀ z) := by rfl

@[simp] theorem isObserverCompatible_iff {k : ℝ × ℝ → ℝ} {q p₀ : ℝ} {dₘ u₀ uHat₀ : ℝ → ℝ} :
    IsObserverCompatible k q p₀ dₘ u₀ uHat₀ ↔
      derivWithin uHat₀ (Ici (0 : ℝ)) 0 = q * uHat₀ 0 - p₀ * (u₀ 0 + dₘ 0 - uHat₀ 0) ∧
        uHat₀ 1 = ∫ z in (0 : ℝ)..1, k (1, z) * uHat₀ z := by rfl

/-! ### 4. Algebraic Closure, Horizon Monotonicity, and Boundary Continuity Extension -/

private theorem partialFst_neg_fun (u : ℝ × ℝ → ℝ) :
    partialFst (fun q ↦ -u q) = fun q ↦ -partialFst u q :=
  funext (partialFst_neg u)

private theorem spatialDeriv_neg (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    spatialDeriv (fun q ↦ -u q) p = -spatialDeriv u p := by
  rw [spatialDeriv_def, spatialDeriv_def]
  exact derivWithin.neg (f := fun x ↦ u (x, p.2))

private theorem partialSnd_sub_of_isC21On {u v : ℝ × ℝ → ℝ} {T : ℝ}
    (hu : IsC21On u T) (hv : IsC21On v T) {pt : ℝ × ℝ} (hpt : pt ∈ qtOpen T) :
    partialSnd (fun q ↦ u q - v q) pt = partialSnd u pt - partialSnd v pt := by
  rw [isC21On_iff] at hu hv
  exact partialSnd_sub (hu.2.2.2.2.2.1 pt hpt) (hv.2.2.2.2.2.1 pt hpt)

private theorem partialFst_partialFst_sub_of_isC21On {u v : ℝ × ℝ → ℝ} {T : ℝ}
    (hu : IsC21On u T) (hv : IsC21On v T) {pt : ℝ × ℝ} (hpt : pt ∈ qtOpen T) :
    partialFst (partialFst (fun q ↦ u q - v q)) pt =
      partialFst (partialFst u) pt - partialFst (partialFst v) pt := by
  rw [isC21On_iff] at hu hv
  have hpt' := mem_qtOpen_iff.1 hpt
  have hev : (fun x ↦ partialFst (fun q ↦ u q - v q) (x, pt.2)) =ᶠ[𝓝 pt.1]
      fun x ↦ partialFst u (x, pt.2) - partialFst v (x, pt.2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hpt'.1] with x hx
    have hmem : (x, pt.2) ∈ qtOpen T := mem_qtOpen_iff.2 ⟨hx, hpt'.2⟩
    exact partialFst_sub (hu.2.1 (x, pt.2) hmem) (hv.2.1 (x, pt.2) hmem)
  rw [partialFst_def, hev.deriv_eq]
  exact deriv_fun_sub (hu.2.2.2.1 pt hpt) (hv.2.2.2.1 pt hpt)

private theorem spatialDeriv_sub_of_isC21On {u v : ℝ × ℝ → ℝ} {T : ℝ}
    (hu : IsC21On u T) (hv : IsC21On v T)
    {x t : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) T) :
    spatialDeriv (fun q ↦ u q - v q) (x, t) = spatialDeriv u (x, t) - spatialDeriv v (x, t) := by
  have diffWithin_of : ∀ {w : ℝ × ℝ → ℝ}, IsC21On w T →
      DifferentiableWithinAt ℝ (fun y ↦ w (y, t)) (Ici (0 : ℝ)) x := by
    intro w hw
    rw [isC21On_iff] at hw
    rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · exact hw.2.2.2.2.2.2.2.1 t ht
    · exact (hw.2.1 (x, t) (mem_qtOpen_iff.2 ⟨⟨hxpos, hx.2⟩, ht⟩)).differentiableWithinAt
  rw [spatialDeriv_def, spatialDeriv_def, spatialDeriv_def]
  exact derivWithin_fun_sub (diffWithin_of hu) (diffWithin_of hv)

/-- Negation preserves `IsC21On`. -/
theorem IsC21On.neg {u : ℝ × ℝ → ℝ} {T : ℝ} (hu : IsC21On u T) :
    IsC21On (fun pt ↦ -u pt) T := by
  rw [isC21On_iff] at hu ⊢
  refine ⟨hu.1.neg, fun p hp ↦ (hu.2.1 p hp).neg,
    hu.2.2.1.neg.congr fun p _ ↦ partialFst_neg u p, ?_,
    hu.2.2.2.2.1.neg.congr fun p _ ↦ by rw [partialFst_neg_fun u, partialFst_neg]; rfl,
    fun p hp ↦ (hu.2.2.2.2.2.1 p hp).neg,
    hu.2.2.2.2.2.2.1.neg.congr fun p _ ↦ partialSnd_neg u p,
    fun t ht ↦ (hu.2.2.2.2.2.2.2.1 t ht).neg,
    hu.2.2.2.2.2.2.2.2.neg.congr fun p _ ↦ spatialDeriv_neg u p⟩
  intro p hp
  simpa [partialFst_neg_fun u] using (hu.2.2.2.1 p hp).neg

/-- Subtraction preserves `IsC21On`. -/
theorem IsC21On.sub {u v : ℝ × ℝ → ℝ} {T : ℝ} (hu : IsC21On u T) (hv : IsC21On v T) :
    IsC21On (fun pt ↦ u pt - v pt) T := by
  have hSnd : EqOn (partialSnd (fun q ↦ u q - v q))
      (fun p ↦ partialSnd u p - partialSnd v p) (qtOpen T) :=
    fun p hp ↦ partialSnd_sub_of_isC21On hu hv hp
  have hFst2 : EqOn (partialFst (partialFst (fun q ↦ u q - v q)))
      (fun p ↦ partialFst (partialFst u) p - partialFst (partialFst v) p) (qtOpen T) :=
    fun p hp ↦ partialFst_partialFst_sub_of_isC21On hu hv hp
  have hSpat : EqOn (spatialDeriv (fun q ↦ u q - v q))
      (fun p ↦ spatialDeriv u p - spatialDeriv v p) (Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T) :=
    fun p hp ↦ spatialDeriv_sub_of_isC21On hu hv hp.1 hp.2
  rw [isC21On_iff] at hu hv ⊢
  refine ⟨hu.1.sub hv.1, fun p hp ↦ (hu.2.1 p hp).sub (hv.2.1 p hp),
    (hu.2.2.1.sub hv.2.2.1).congr fun p hp ↦ partialFst_sub (hu.2.1 p hp) (hv.2.1 p hp), ?_,
    (hu.2.2.2.2.1.sub hv.2.2.2.2.1).congr hFst2,
    fun p hp ↦ (hu.2.2.2.2.2.1 p hp).sub (hv.2.2.2.2.2.1 p hp),
    (hu.2.2.2.2.2.2.1.sub hv.2.2.2.2.2.2.1).congr hSnd,
    fun t ht ↦ (hu.2.2.2.2.2.2.2.1 t ht).sub (hv.2.2.2.2.2.2.2.1 t ht),
    (hu.2.2.2.2.2.2.2.2.sub hv.2.2.2.2.2.2.2.2).congr hSpat⟩
  intro p hp
  have hp' := mem_qtOpen_iff.1 hp
  have hev : (fun x ↦ partialFst (fun q ↦ u q - v q) (x, p.2)) =ᶠ[𝓝 p.1]
      fun x ↦ partialFst u (x, p.2) - partialFst v (x, p.2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hp'.1] with x hx
    have hmem : (x, p.2) ∈ qtOpen T := mem_qtOpen_iff.2 ⟨hx, hp'.2⟩
    exact partialFst_sub (hu.2.1 (x, p.2) hmem) (hv.2.1 (x, p.2) hmem)
  exact ((hu.2.2.2.1 p hp).sub (hv.2.2.2.1 p hp)).congr_of_eventuallyEq hev

/-- Restriction of `IsRobinDirichletTargetSol` to a smaller horizon `s ≤ T`. -/
theorem IsRobinDirichletTargetSol.mono {cCoeff : ℝ → ℝ} {b : ℝ} {psi : ℝ × ℝ → ℝ}
    {d₀ d₁ w₀ : ℝ → ℝ} {w : ℝ × ℝ → ℝ} {s T : ℝ}
    (hw : IsRobinDirichletTargetSol cCoeff b psi d₀ d₁ w₀ w T) (hsT : s ≤ T) :
    IsRobinDirichletTargetSol cCoeff b psi d₀ d₁ w₀ w s := by
  rw [isRobinDirichletTargetSol_iff] at hw ⊢
  exact ⟨hw.1.mono hsT, fun pt hpt ↦ hw.2.1 pt (qtOpen_mono hsT hpt),
    fun t ht ↦ hw.2.2.1 t (Ioo_subset_Ioo_right hsT ht),
    fun t ht ↦ hw.2.2.2.1 t (Ioo_subset_Ioo_right hsT ht), hw.2.2.2.2⟩

/-- Negation of a solution to `IsRobinDirichletTargetSol` solves the negated data system. -/
theorem IsRobinDirichletTargetSol.neg {cCoeff : ℝ → ℝ} {b : ℝ} {psi : ℝ × ℝ → ℝ}
    {d₀ d₁ w₀ : ℝ → ℝ} {w : ℝ × ℝ → ℝ} {T : ℝ}
    (hw : IsRobinDirichletTargetSol cCoeff b psi d₀ d₁ w₀ w T) :
    IsRobinDirichletTargetSol cCoeff b (fun pt ↦ -psi pt) (fun t ↦ -d₀ t)
      (fun t ↦ -d₁ t) (fun x ↦ -w₀ x) (fun pt ↦ -w pt) T := by
  rw [isRobinDirichletTargetSol_iff] at hw ⊢
  refine ⟨hw.1.neg, ?_, ?_, fun t ht ↦ congrArg Neg.neg (hw.2.2.2.1 t ht),
    fun x hx ↦ congrArg Neg.neg (hw.2.2.2.2 x hx)⟩
  · intro pt hpt
    have hpde := hw.2.1 pt hpt
    rw [partialSnd_neg, partialFst_neg_fun w, partialFst_neg]
    linarith
  · intro t ht
    have hbc := hw.2.2.1 t ht
    rw [spatialDeriv_neg]
    linarith

/-- Restriction of `IsPlantSol` to a smaller horizon `s ≤ T`. -/
theorem IsPlantSol.mono {lam : ℝ → ℝ} {q : ℝ} {f : ℝ × ℝ → ℝ} {d₀ d₁ u₀ U : ℝ → ℝ}
    {u : ℝ × ℝ → ℝ} {s T : ℝ} (hu : IsPlantSol lam q f d₀ d₁ u₀ U u T) (hsT : s ≤ T) :
    IsPlantSol lam q f d₀ d₁ u₀ U u s := by
  rw [isPlantSol_iff] at hu ⊢
  exact ⟨hu.1.mono hsT, fun pt hpt ↦ hu.2.1 pt (qtOpen_mono hsT hpt),
    fun t ht ↦ hu.2.2.1 t (Ioo_subset_Ioo_right hsT ht),
    fun t ht ↦ hu.2.2.2.1 t (Ioo_subset_Ioo_right hsT ht), hu.2.2.2.2⟩

/-- Restriction of `IsPlantTargetSol` to a smaller horizon `s ≤ T`. -/
theorem IsPlantTargetSol.mono {k : ℝ × ℝ → ℝ} {lam : ℝ → ℝ} {c₀ q : ℝ} {f : ℝ × ℝ → ℝ}
    {d₀ d₁ u₀ : ℝ → ℝ} {w : ℝ × ℝ → ℝ} {s T : ℝ}
    (hw : IsPlantTargetSol k lam c₀ q f d₀ d₁ u₀ w T) (hsT : s ≤ T) :
    IsPlantTargetSol k lam c₀ q f d₀ d₁ u₀ w s :=
  IsRobinDirichletTargetSol.mono hw hsT

/-- Restriction of `IsObserverSol` to a smaller horizon `s ≤ T`. -/
theorem IsObserverSol.mono {lam : ℝ → ℝ} {q p₀ : ℝ} {p : ℝ → ℝ} {dₘ uHat₀ U : ℝ → ℝ}
    {u uHat : ℝ × ℝ → ℝ} {s T : ℝ}
    (hu : IsObserverSol lam q p₀ p dₘ uHat₀ U u uHat T) (hsT : s ≤ T) :
    IsObserverSol lam q p₀ p dₘ uHat₀ U u uHat s := by
  rw [isObserverSol_iff] at hu ⊢
  exact ⟨hu.1.mono hsT, fun pt hpt ↦ hu.2.1 pt (qtOpen_mono hsT hpt),
    fun t ht ↦ hu.2.2.1 t (Ioo_subset_Ioo_right hsT ht),
    fun t ht ↦ hu.2.2.2.1 t (Ioo_subset_Ioo_right hsT ht), hu.2.2.2.2⟩

/-- Restriction of `IsErrorSol` to a smaller horizon `s ≤ T`. -/
theorem IsErrorSol.mono {lam : ℝ → ℝ} {q p₀ : ℝ} {p : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {d₀ d₁ dₘ u₀ uHat₀ : ℝ → ℝ} {uTilde : ℝ × ℝ → ℝ} {s T : ℝ}
    (hu : IsErrorSol lam q p₀ p f d₀ d₁ dₘ u₀ uHat₀ uTilde T) (hsT : s ≤ T) :
    IsErrorSol lam q p₀ p f d₀ d₁ dₘ u₀ uHat₀ uTilde s := by
  rw [isErrorSol_iff] at hu ⊢
  exact ⟨hu.1.mono hsT, fun pt hpt ↦ hu.2.1 pt (qtOpen_mono hsT hpt),
    fun t ht ↦ hu.2.2.1 t (Ioo_subset_Ioo_right hsT ht),
    fun t ht ↦ hu.2.2.2.1 t (Ioo_subset_Ioo_right hsT ht), hu.2.2.2.2⟩

/-- Restriction of `IsErrorTargetSol` to a smaller horizon `s ≤ T`. -/
theorem IsErrorTargetSol.mono {m : ℝ × ℝ → ℝ} {p : ℝ → ℝ} {lam : ℝ → ℝ} {c₀ q p₀ : ℝ}
    {f : ℝ × ℝ → ℝ} {d₀ d₁ dₘ u₀ uHat₀ : ℝ → ℝ} {wTilde : ℝ × ℝ → ℝ} {s T : ℝ}
    (hw : IsErrorTargetSol m p lam c₀ q p₀ f d₀ d₁ dₘ u₀ uHat₀ wTilde T) (hsT : s ≤ T) :
    IsErrorTargetSol m p lam c₀ q p₀ f d₀ d₁ dₘ u₀ uHat₀ wTilde s :=
  IsRobinDirichletTargetSol.mono hw hsT

/-- Restriction of `IsObserverTargetSol` to a smaller horizon `s ≤ T`. -/
theorem IsObserverTargetSol.mono {k : ℝ × ℝ → ℝ} {p : ℝ → ℝ} {lam : ℝ → ℝ} {c₀ q p₀ : ℝ}
    {dₘ uHat₀ : ℝ → ℝ} {uTilde wHat : ℝ × ℝ → ℝ} {s T : ℝ}
    (hw : IsObserverTargetSol k p lam c₀ q p₀ dₘ uHat₀ uTilde wHat T) (hsT : s ≤ T) :
    IsObserverTargetSol k p lam c₀ q p₀ dₘ uHat₀ uTilde wHat s :=
  IsRobinDirichletTargetSol.mono hw hsT

/-- Subtracting an observer solution `(21)` from a plant solution `(1)` yields a solution to the
estimation error system `(26)`. -/
theorem IsPlantSol.sub_isObserverSol_isErrorSol {lam : ℝ → ℝ} {q p₀ : ℝ} {p : ℝ → ℝ}
    {f : ℝ × ℝ → ℝ} {d₀ d₁ dₘ u₀ uHat₀ U : ℝ → ℝ} {u uHat : ℝ × ℝ → ℝ} {T : ℝ}
    (hu : IsPlantSol lam q f d₀ d₁ u₀ U u T)
    (huHat : IsObserverSol lam q p₀ p dₘ uHat₀ U u uHat T) :
    IsErrorSol lam q p₀ p f d₀ d₁ dₘ u₀ uHat₀ (fun pt ↦ u pt - uHat pt) T := by
  rw [isPlantSol_iff] at hu
  rw [isObserverSol_iff] at huHat
  rw [isErrorSol_iff]
  refine ⟨hu.1.sub huHat.1, ?_, ?_, ?_, fun x hx ↦ by rw [hu.2.2.2.2 x hx, huHat.2.2.2.2 x hx]⟩
  · intro pt hpt
    rw [partialSnd_sub_of_isC21On hu.1 huHat.1 hpt,
      partialFst_partialFst_sub_of_isC21On hu.1 huHat.1 hpt,
      hu.2.1 pt hpt, huHat.2.1 pt hpt, observerOutput_apply, errorTildeF_def]
    ring
  · intro t ht
    rw [spatialDeriv_sub_of_isC21On hu.1 huHat.1 ⟨le_rfl, zero_lt_one⟩ ht,
      hu.2.2.1 t ht, huHat.2.2.1 t ht, observerOutput_apply, errorTildeD0_def]
    ring
  · intro t ht
    rw [hu.2.2.2.1 t ht, huHat.2.2.2.1 t ht]
    ring

/-- Boundary continuity extension from `(0, T)` to `[0, T]` at `x = 1` when `0 < T`. -/
theorem eqOn_Icc_of_eqOn_Ioo_right {T : ℝ} (hT : 0 < T) {w : ℝ × ℝ → ℝ} {d₁ : ℝ → ℝ}
    (hw : ContinuousOn w (qtClosed T)) (hd₁ : ContinuousOn d₁ (Icc (0 : ℝ) T))
    (heq : ∀ t ∈ Ioo (0 : ℝ) T, w (1, t) = d₁ t) :
    ∀ t ∈ Icc (0 : ℝ) T, w (1, t) = d₁ t := by
  have hw1 : ContinuousOn (fun t ↦ w (1, t)) (Icc (0 : ℝ) T) :=
    hw.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦
      mem_qtClosed_iff.2 ⟨⟨zero_le_one, le_rfl⟩, ht⟩
  exact Set.EqOn.of_subset_closure heq hw1 hd₁ Ioo_subset_Icc_self
    ((closure_Ioo hT.ne).symm ▸ Subset.rfl)

/-- Initial-time continuity extension from `(0, 1)` to `[0, 1]` at `t = 0` when `0 ≤ T`. -/
theorem eqOn_Icc_of_eqOn_Ioo_init {T : ℝ} (hT : 0 ≤ T) {w : ℝ × ℝ → ℝ} {w₀ : ℝ → ℝ}
    (hw : ContinuousOn w (qtClosed T)) (hw₀ : ContinuousOn w₀ (Icc (0 : ℝ) 1))
    (heq : ∀ x ∈ Ioo (0 : ℝ) 1, w (x, 0) = w₀ x) :
    ∀ x ∈ Icc (0 : ℝ) 1, w (x, 0) = w₀ x := by
  have hw_init : ContinuousOn (fun x ↦ w (x, 0)) (Icc (0 : ℝ) 1) :=
    hw.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
      mem_qtClosed_iff.2 ⟨hx, ⟨le_rfl, hT⟩⟩
  exact Set.EqOn.of_subset_closure heq hw_init hw₀ Ioo_subset_Icc_self
    ((closure_Ioo (zero_lt_one (α := ℝ)).ne).symm ▸ Subset.rfl)

/-! ### 5. `L^∞` Bounds for Induced Forcing Terms -/

private theorem abs_integral_kernel_mul_le {K : ℝ × ℝ → ℝ} (hK : ContinuousOn K kernelTriangle)
    {g : ℝ → ℝ} {C x : ℝ} (hC : 0 ≤ C) (hx : x ∈ Icc (0 : ℝ) 1)
    (hg : ∀ z ∈ Icc (0 : ℝ) x, |g z| ≤ C) :
    |∫ z in (0 : ℝ)..x, K (x, z) * g z| ≤ kernelMaxNorm K * C := by
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
    (C := kernelMaxNorm K * C) fun z hz ↦ by
      rw [Set.uIoc_of_le hx.1] at hz
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul
        (abs_le_kernelMaxNorm_of_continuousOn hK
          ((mem_kernelTriangle_iff (p := (x, z))).2 ⟨hz.1.le, hz.2, hx.2⟩))
        (hg z ⟨hz.1.le, hz.2⟩) (abs_nonneg _) (kernelMaxNorm_nonneg K)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at hle
  exact hle.trans (mul_le_of_le_one_right (mul_nonneg (kernelMaxNorm_nonneg K) hC) hx.2)

/-- Space-time `L^∞` bound for `targetPsi`:
`‖targetPsi k f d₀‖ ≤ ‖k‖_∞ ‖d₀‖_{L^∞(0,T)} + (‖k‖_∞ + 1) ‖f‖_{L^∞(Q_T)}`. -/
theorem linfNormSpacetime_targetPsi_le {T : ℝ} {k : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {d₀ : ℝ → ℝ}
    (hk : ContinuousOn k kernelTriangle) (hf : ContinuousOn f (qtClosed T))
    (hd₀ : ContinuousOn d₀ (Icc (0 : ℝ) T)) :
    linfNormSpacetime T (targetPsi k f d₀) ≤
      kernelMaxNorm k * linfNormTime T d₀ + (kernelMaxNorm k + 1) * linfNormSpacetime T f := by
  refine linfNormSpacetime_le_of_forall
    (add_nonneg (mul_nonneg (kernelMaxNorm_nonneg k) (linfNormTime_nonneg T d₀))
      (mul_nonneg (by linarith [kernelMaxNorm_nonneg k]) (linfNormSpacetime_nonneg T f)))
    fun ⟨x, t⟩ hpt ↦ ?_
  obtain ⟨hx, ht⟩ := mem_qtOpen_iff.1 hpt
  have hT := ht.1.trans ht.2
  have hx' := Ioo_subset_Icc_self hx
  have ht' := Ioo_subset_Icc_self ht
  have hInt := abs_integral_kernel_mul_le hk (linfNormSpacetime_nonneg T f) hx' fun z hz ↦
    abs_le_linfNormSpacetime_of_continuousOn hT hf ⟨hz.1, hz.2.trans hx'.2⟩ ht'
  have hbdry : |k (x, 0) * d₀ t| ≤ kernelMaxNorm k * linfNormTime T d₀ := by
    rw [abs_mul]
    exact mul_le_mul
      (abs_le_kernelMaxNorm_of_continuousOn hk (mem_kernelTriangle_iff.2 ⟨le_rfl, hx'.1, hx'.2⟩))
      (abs_le_linfNormTime_of_continuousOn hT hd₀ ht') (abs_nonneg _) (kernelMaxNorm_nonneg k)
  rw [targetPsi_apply]
  calc |f (x, t) - (∫ z in (0 : ℝ)..x, k (x, z) * f (z, t)) + k (x, 0) * d₀ t|
      ≤ (|f (x, t)| + |∫ z in (0 : ℝ)..x, k (x, z) * f (z, t)|) + |k (x, 0) * d₀ t| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ (linfNormSpacetime T f + kernelMaxNorm k * linfNormSpacetime T f) +
          kernelMaxNorm k * linfNormTime T d₀ :=
          add_le_add (add_le_add (abs_le_linfNormSpacetime_of_continuousOn hT hf hx' ht') hInt)
            hbdry
    _ = kernelMaxNorm k * linfNormTime T d₀ + (kernelMaxNorm k + 1) * linfNormSpacetime T f := by
          ring

/-- Space-time `L^∞` bound for `errorTildeF`:
`‖\tilde{f}‖_{L^∞(Q_T)} ≤ ‖f‖_{L^∞(Q_T)} + ‖p‖_{C([0,1])} ‖d_m‖_{L^∞(0,T)}`. -/
theorem linfNormSpacetime_errorTildeF_le {T : ℝ} {p : ℝ → ℝ} {f : ℝ × ℝ → ℝ} {dₘ : ℝ → ℝ}
    (hp : ContinuousOn p (Icc (0 : ℝ) 1)) (hf : ContinuousOn f (qtClosed T))
    (hdₘ : ContinuousOn dₘ (Icc (0 : ℝ) T)) :
    linfNormSpacetime T (errorTildeF p f dₘ) ≤
      linfNormSpacetime T f + intervalMaxNorm p * linfNormTime T dₘ := by
  refine linfNormSpacetime_le_of_forall
    (add_nonneg (linfNormSpacetime_nonneg T f)
      (mul_nonneg (intervalMaxNorm_nonneg p) (linfNormTime_nonneg T dₘ)))
    fun ⟨x, t⟩ hpt ↦ ?_
  obtain ⟨hx, ht⟩ := mem_qtOpen_iff.1 hpt
  have hT := ht.1.trans ht.2
  rw [errorTildeF_apply]
  calc |f (x, t) - p x * dₘ t|
      ≤ |f (x, t)| + |p x| * |dₘ t| := by simpa [abs_mul] using abs_sub (f (x, t)) (p x * dₘ t)
    _ ≤ linfNormSpacetime T f + intervalMaxNorm p * linfNormTime T dₘ :=
        add_le_add (abs_le_linfNormSpacetime_of_continuousOn hT hf (Ioo_subset_Icc_self hx)
          (Ioo_subset_Icc_self ht))
          (mul_le_mul (abs_le_intervalMaxNorm_of_continuousOn hp (Ioo_subset_Icc_self hx))
            (abs_le_linfNormTime_of_continuousOn hT hdₘ (Ioo_subset_Icc_self ht))
            (abs_nonneg _) (intervalMaxNorm_nonneg p))

/-- Temporal `L^∞` bound for `errorTildeD0`:
`‖\tilde{d}_0‖_{L^∞(0,T)} ≤ ‖d_0‖_{L^∞(0,T)} + |p_0| ‖d_m‖_{L^∞(0,T)}`. -/
theorem linfNormTime_errorTildeD0_le {T p₀ : ℝ} {d₀ dₘ : ℝ → ℝ}
    (hd₀ : ContinuousOn d₀ (Icc (0 : ℝ) T)) (hdₘ : ContinuousOn dₘ (Icc (0 : ℝ) T)) :
    linfNormTime T (errorTildeD0 p₀ d₀ dₘ) ≤ linfNormTime T d₀ + |p₀| * linfNormTime T dₘ := by
  refine linfNormTime_le_of_forall
    (add_nonneg (linfNormTime_nonneg T d₀) (mul_nonneg (abs_nonneg p₀) (linfNormTime_nonneg T dₘ)))
    fun t ht ↦ ?_
  have hT := ht.1.trans ht.2
  rw [errorTildeD0_apply]
  calc |d₀ t + p₀ * dₘ t|
      ≤ |d₀ t| + |p₀| * |dₘ t| := by simpa [abs_mul] using abs_add_le (d₀ t) (p₀ * dₘ t)
    _ ≤ linfNormTime T d₀ + |p₀| * linfNormTime T dₘ :=
        add_le_add (abs_le_linfNormTime_of_continuousOn hT hd₀ (Ioo_subset_Icc_self ht))
          (mul_le_mul_of_nonneg_left
            (abs_le_linfNormTime_of_continuousOn hT hdₘ (Ioo_subset_Icc_self ht)) (abs_nonneg p₀))

/-- Space-time `L^∞` bound for `errorTildePsi` in terms of `d₀`, `dₘ`, and `f`. -/
theorem linfNormSpacetime_errorTildePsi_le {T p₀ : ℝ} {m : ℝ × ℝ → ℝ} {p : ℝ → ℝ}
    {f : ℝ × ℝ → ℝ} {d₀ dₘ : ℝ → ℝ}
    (hm : ContinuousOn m kernelTriangle) (hp : ContinuousOn p (Icc (0 : ℝ) 1))
    (hf : ContinuousOn f (qtClosed T)) (hd₀ : ContinuousOn d₀ (Icc (0 : ℝ) T))
    (hdₘ : ContinuousOn dₘ (Icc (0 : ℝ) T)) :
    linfNormSpacetime T (errorTildePsi m p p₀ f d₀ dₘ) ≤
      kernelMaxNorm m * (linfNormTime T d₀ + |p₀| * linfNormTime T dₘ) +
        (kernelMaxNorm m + 1) *
          (linfNormSpacetime T f + intervalMaxNorm p * linfNormTime T dₘ) := by
  have hftCont : ContinuousOn (errorTildeF p f dₘ) (qtClosed T) :=
    (hf.sub ((hp.comp continuousOn_fst fun pt hpt ↦ (mem_qtClosed_iff.1 hpt).1).mul
      (hdₘ.comp continuousOn_snd fun pt hpt ↦ (mem_qtClosed_iff.1 hpt).2))).congr
      fun pt _ ↦ errorTildeF_def p f dₘ pt
  have hd0Cont : ContinuousOn (errorTildeD0 p₀ d₀ dₘ) (Icc (0 : ℝ) T) :=
    (hd₀.add (continuousOn_const.mul hdₘ)).congr fun t _ ↦ errorTildeD0_def p₀ d₀ dₘ t
  rw [errorTildePsi_eq_targetPsi]
  refine (linfNormSpacetime_targetPsi_le hm hftCont hd0Cont).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (linfNormTime_errorTildeD0_le hd₀ hdₘ) (kernelMaxNorm_nonneg m)
  · exact mul_le_mul_of_nonneg_left (linfNormSpacetime_errorTildeF_le hp hf hdₘ)
      (by linarith [kernelMaxNorm_nonneg m])

/-- Pointwise bound for the observer target coupling gain `K_p(x)` on `[0, 1]`. -/
theorem abs_observerKp_le {k : ℝ × ℝ → ℝ} {p : ℝ → ℝ} {p₀ x : ℝ}
    (hk : ContinuousOn k kernelTriangle) (hp : ContinuousOn p (Icc (0 : ℝ) 1))
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |observerKp k p p₀ x| ≤ (1 + kernelMaxNorm k) * intervalMaxNorm p + |p₀| * kernelMaxNorm k := by
  have hInt := abs_integral_kernel_mul_le hk (intervalMaxNorm_nonneg p) hx fun z hz ↦
    abs_le_intervalMaxNorm_of_continuousOn hp ⟨hz.1, hz.2.trans hx.2⟩
  have hbdry : |p₀ * k (x, 0)| ≤ |p₀| * kernelMaxNorm k := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_le_kernelMaxNorm_of_continuousOn hk (mem_kernelTriangle_iff.2 ⟨le_rfl, hx.1, hx.2⟩))
      (abs_nonneg p₀)
  rw [observerKp_apply]
  calc |p x - p₀ * k (x, 0) - ∫ z in (0 : ℝ)..x, k (x, z) * p z|
      ≤ (|p x| + |p₀ * k (x, 0)|) + |∫ z in (0 : ℝ)..x, k (x, z) * p z| :=
          (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ (intervalMaxNorm p + |p₀| * kernelMaxNorm k) + kernelMaxNorm k * intervalMaxNorm p :=
          add_le_add (add_le_add (abs_le_intervalMaxNorm_of_continuousOn hp hx) hbdry) hInt
    _ = (1 + kernelMaxNorm k) * intervalMaxNorm p + |p₀| * kernelMaxNorm k := by ring

/-- Space-time `L^∞` bound for `observerBrevePsi`. -/
theorem linfNormSpacetime_observerBrevePsi_le {T p₀ : ℝ} {k : ℝ × ℝ → ℝ} {p : ℝ → ℝ}
    {dₘ : ℝ → ℝ} (hk : ContinuousOn k kernelTriangle) (hp : ContinuousOn p (Icc (0 : ℝ) 1))
    (hdₘ : ContinuousOn dₘ (Icc (0 : ℝ) T)) :
    linfNormSpacetime T (observerBrevePsi k p p₀ dₘ) ≤
      ((1 + kernelMaxNorm k) * intervalMaxNorm p + |p₀| * kernelMaxNorm k) *
        linfNormTime T dₘ := by
  have hKp_nonneg : 0 ≤ (1 + kernelMaxNorm k) * intervalMaxNorm p + |p₀| * kernelMaxNorm k :=
    add_nonneg (mul_nonneg (by linarith [kernelMaxNorm_nonneg k]) (intervalMaxNorm_nonneg p))
      (mul_nonneg (abs_nonneg p₀) (kernelMaxNorm_nonneg k))
  refine linfNormSpacetime_le_of_forall (mul_nonneg hKp_nonneg (linfNormTime_nonneg T dₘ))
    fun pt hpt ↦ ?_
  obtain ⟨hx, ht⟩ := mem_qtOpen_iff.1 hpt
  rw [observerBrevePsi_eq_observerKp_mul, abs_mul]
  exact mul_le_mul (abs_observerKp_le hk hp (Ioo_subset_Icc_self hx))
    (abs_le_linfNormTime_of_continuousOn (ht.1.trans ht.2) hdₘ (Ioo_subset_Icc_self ht))
    (abs_nonneg _) hKp_nonneg

end Papers.arxiv_2406_11264
