module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Dherin, Mihaela Rosca, "Corridor
   Geometry in Gradient-Based Optimization", arXiv:2402.08818 (v1),
   https://arxiv.org/abs/2402.08818v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08818.Corridors
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Gradient-Based Optimization in Corridors

This module formalizes Section 3, Section 4 (including Section 4.1), and Appendix A (Sections A.1,
A.2, and A.3) of Benoit Dherin and Mihaela Rosca, *"Corridor Geometry in Gradient-Based
Optimization"* (`arXiv:2402.08818v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_08818.gdStep` and `Papers.arxiv_2402_08818.gdIter`: gradient descent
  one-step update `θ - h • g(θ)` and iterate sequence `θₙ`.
* `Papers.arxiv_2402_08818.IsCorridor.gdIter_eq_lineOfSteepestDescent`,
  `Papers.arxiv_2402_08818.IsCorridor.eq_gdIter_of_isGFSolutionOn`, and
  `Papers.arxiv_2402_08818.IsCorridor.loss_gdIter`: inside a corridor, gradient descent iterates
  step directly along the line of steepest descent `θ₀ - (n h) • g(θ₀)` (and hence on the gradient
  flow solution `θ(n h)`) with linear loss decrease `E(θₙ) = E(θ₀) - (n h) ‖g(θ₀)‖²`.
* `Papers.arxiv_2402_08818.hasDerivAt_deriv_gf_eq_lossHessian_apply_lossGrad`: second-order time
  derivative identity `θ''(t) = H(θ(t)) g(θ(t))` along gradient flow trajectories.
* `Papers.arxiv_2402_08818.GDStepsOnGF`,
  `Papers.arxiv_2402_08818.isCorridor_iff_gdStepsOnGF`, and
  `Papers.arxiv_2402_08818.gdStepsOnGF_iff_lossHessian_apply_lossGrad_eq_zero`: corridors are
  precisely the regions where gradient descent iterates step on the gradient flow solutions.
* `Papers.arxiv_2402_08818.corridorLearningRate`,
  `Papers.arxiv_2402_08818.corridorLRUpdate`,
  `Papers.arxiv_2402_08818.corridorLearningRate_spec`, and
  `Papers.arxiv_2402_08818.IsCorridor.apply_corridorLRUpdate_eq_zero`: the Corridor Learning Rate
  `h(θ) = E(θ) / ‖g(θ)‖²` and its exact one-step convergence to zero loss inside a corridor.
* `Papers.arxiv_2402_08818.polyakStepSize`, `Papers.arxiv_2402_08818.polyakUpdate`,
  `Papers.arxiv_2402_08818.hazanKakadeStepSize`, and
  `Papers.arxiv_2402_08818.corridorLearningRate_le_iff_polyakLojasiewicz`: connection between the
  Corridor Learning Rate, the Polyak step size `(E(θ) - E*) / ‖g(θ)‖²`, the Hazan–Kakade half-step
  `E(θ) / (2 ‖g(θ)‖²)`, and the Polyak–Łojasiewicz inequality `2 μ E(θ) ≤ ‖g(θ)‖²`.
* `Papers.arxiv_2402_08818.momentumIter`, `Papers.arxiv_2402_08818.momentumVel`,
  `Papers.arxiv_2402_08818.momentumStepCoeff`, `Papers.arxiv_2402_08818.momentumCumulTime`,
  `Papers.arxiv_2402_08818.IsCorridor.momentumVel_and_momentumIter_eq`,
  `Papers.arxiv_2402_08818.IsCorridor.momentumVel_eq_div`, and
  `Papers.arxiv_2402_08818.IsCorridor.momentumIter_eq_div`: closed-form momentum velocity and
  iterate trajectories inside corridors, together with aligned/unaligned initial-velocity behavior
  and the exact piecewise-scaled gradient flow ODE.
* `Papers.arxiv_2402_08818.rk4K1`, `Papers.arxiv_2402_08818.rk4K2`,
  `Papers.arxiv_2402_08818.rk4K3`, `Papers.arxiv_2402_08818.rk4K4`,
  `Papers.arxiv_2402_08818.rk4Step`, `Papers.arxiv_2402_08818.rk4UnitStep`,
  `Papers.arxiv_2402_08818.rk4Iter`, and
  `Papers.arxiv_2402_08818.IsCorridor.rk4Step_eq_gdStep`: fourth-order Runge–Kutta (RK4) stages
  collapse to `-g(θ)` in a corridor, so RK4 follows the gradient flow trajectory.
* `Papers.arxiv_2402_08818.sgdStep`,
  `Papers.arxiv_2402_08818.hasGradientAt_norm_lossGrad_sq`,
  `Papers.arxiv_2402_08818.half_gradient_norm_lossGrad_sq`,
  `Papers.arxiv_2402_08818.sgdModifiedFlowField`, and
  `Papers.arxiv_2402_08818.IsCorridor.sgdModifiedFlowField_eq`: stochastic gradient descent
  deviation from the line of steepest descent, the identity `(1/2) ∇ ‖g(θ)‖² = H(θ) g(θ)`, and the
  vanishing of the full-gradient-norm implicit regularizer in the modified SGD flow inside a
  corridor.
* `Papers.arxiv_2402_08818.convexCone_corridor_optimization_witness`: joint intended-domain
  non-vacuity witness on the `n`-dimensional convex cone corridor `E(θ) = α ‖θ‖` over `{0}ᶜ`.

## Source correspondence

* Section 3, Theorem 3.1 → `gdStep`, `gdIter`,
  `IsCorridor.gdIter_eq_lineOfSteepestDescent`, `IsCorridor.eq_gdIter_of_isGFSolutionOn`,
  `hasDerivAt_deriv_gf_eq_lossHessian_apply_lossGrad`, `GDStepsOnGF`,
  `IsCorridor.gdStepsOnGF`, `GDStepsOnGF.isCorridor`, `isCorridor_iff_gdStepsOnGF`,
  `gdStepsOnGF_iff_lossHessian_apply_lossGrad_eq_zero`
* Section 3, SGD discussion (lines 247–249) → `sgdStep`, `sgdStep_add_residual`,
  `sgdStep_ne_lineOfSteepestDescent`
* Section 4, Equations (3)–(4) (lines 256–269) → `corridorLearningRate`, `corridorLRUpdate`,
  `corridorLearningRate_spec`, `sub_corridorLearningRate_mul_norm_sq`,
  `IsCorridor.apply_corridorLRUpdate_eq_zero`, `IsCorridor.isMinOn_corridorLRUpdate_of_nonneg`
* Section 4.1 (lines 272–283) → `polyakStepSize`, `polyakUpdate`, `polyakStepSize_zero`,
  `polyakUpdate_zero`, `IsCorridor.apply_polyakUpdate_eq`, `hazanKakadeStepSize`,
  `hazanKakadeStepSize_eq_half_corridorLearningRate`, `IsCorridor.apply_gdStep_hazanKakadeStepSize`,
  `corridorLearningRate_le_iff_polyakLojasiewicz`
* Appendix A.1, Equations (5)–(9), Lemma A.1 → `momentumStateGen`,
  `momentumIterGen`, `momentumVelGen`, `momentumIter`, `momentumVel`, `momentumStepCoeff`,
  `momentumCumulTime`, `IsCorridor.momentumVel_and_momentumIter_eq`,
  `IsCorridor.momentumVel_eq_div`, `IsCorridor.momentumIter_eq_div`
* Appendix A.1, Remark A.2 (lines 393–395) → `momentumStepCoeffGen`, `momentumCumulTimeGen`,
  `IsCorridor.momentumIterGen_aligned_eq_lineOfSteepestDescent`, `momentumIterGen_one`,
  `momentumIterGen_one_ne_lineOfSteepestDescent`
* Appendix A.1, Remark A.3, Equations (11)–(12) (lines 397–411) →
  `hasDerivAt_lossGrad_comp_scaled_gf`, `IsCorridor.eq_sub_smul_of_hasDerivAt_scaled_gf`,
  `IsCorridor.scaled_gf_interval_step`
* Appendix A.2, Equations (13)–(17) → `rk4K1`, `rk4K2`, `rk4K3`, `rk4K4`,
  `rk4Step`, `rk4UnitStep`, `rk4Iter`, `IsCorridor.rk4_stages_eq`, `IsCorridor.rk4Step_eq_gdStep`,
  `IsCorridor.rk4UnitStep_eq_sub_lossGrad`, `IsCorridor.rk4Iter_eq_lineOfSteepestDescent`
* Appendix A.3, Equations (18)–(19) → `hasGradientAt_norm_lossGrad_sq`,
  `gradient_norm_lossGrad_sq`, `half_gradient_norm_lossGrad_sq`,
  `IsCorridor.gradient_norm_lossGrad_sq_eq_zero`, `sgdModifiedFlowField`,
  `IsCorridor.sgdModifiedFlowField_eq`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_08818

open Filter InnerProductSpace Set
open scoped Gradient RealInnerProductSpace Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ### Section 3: Gradient Descent Iterates and Corridors -/

/-- One step of gradient descent with learning rate `h` for the loss `E : V → ℝ`:
`θ ↦ θ - h • g(θ)`. -/
def gdStep (E : V → ℝ) (h : ℝ) (θ : V) : V :=
  θ - h • lossGrad E θ

theorem gdStep_def (E : V → ℝ) (h : ℝ) (θ : V) :
    gdStep E h θ = θ - h • lossGrad E θ :=
  rfl

@[simp]
theorem gdStep_zero (E : V → ℝ) (θ : V) :
    gdStep E 0 θ = θ := by
  simp [gdStep]

/-- A single gradient descent step of size `h` from `θ` evaluates the line of steepest descent
through `θ` at time `h`. -/
theorem gdStep_eq_lineOfSteepestDescent (E : V → ℝ) (h : ℝ) (θ : V) :
    gdStep E h θ = lineOfSteepestDescent E θ h :=
  rfl

/-- The sequence of gradient descent iterates `θₙ` starting at `θ₀` with constant step size `h`:
`θ₀ = θ₀` and `θₙ₊₁ = θₙ - h • g(θₙ)`. -/
def gdIter (E : V → ℝ) (h : ℝ) (θ₀ : V) : ℕ → V
  | 0 => θ₀
  | n + 1 => gdStep E h (gdIter E h θ₀ n)

theorem gdIter_def (E : V → ℝ) (h : ℝ) (θ₀ : V) :
    gdIter E h θ₀ 0 = θ₀ ∧ ∀ n : ℕ, gdIter E h θ₀ (n + 1) = gdStep E h (gdIter E h θ₀ n) :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp]
theorem gdIter_zero (E : V → ℝ) (h : ℝ) (θ₀ : V) :
    gdIter E h θ₀ 0 = θ₀ :=
  rfl

@[simp]
theorem gdIter_succ (E : V → ℝ) (h : ℝ) (θ₀ : V) (n : ℕ) :
    gdIter E h θ₀ (n + 1) = gdStep E h (gdIter E h θ₀ n) :=
  rfl

theorem gdIter_one (E : V → ℝ) (h : ℝ) (θ₀ : V) :
    gdIter E h θ₀ 1 = gdStep E h θ₀ :=
  rfl

private theorem natCast_mul_mem_of_convex {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    {n k : ℕ} {h : ℝ} (hk : k ≤ n) (hn : (n : ℝ) * h ∈ I) :
    (k : ℝ) * h ∈ I := by
  rcases eq_or_ne n 0 with rfl | hn0
  · obtain rfl : k = 0 := Nat.le_zero.mp hk
    simpa using h0
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
    let c : ℝ := (k : ℝ) / (n : ℝ)
    have hc0 : 0 ≤ c := div_nonneg (Nat.cast_nonneg k) hn_pos.le
    have hc1 : c ≤ 1 := (div_le_one hn_pos).mpr hkn
    have hcomb := hI h0 hn (sub_nonneg.mpr hc1) hc0 (sub_add_cancel 1 c)
    have h_eq : (1 - c) • (0 : ℝ) + c • ((n : ℝ) * h) = (k : ℝ) * h := by
      simp only [c, smul_eq_mul, mul_zero, zero_add]
      rw [← mul_assoc, div_mul_cancel₀ _ hn_pos.ne']
    rwa [h_eq] at hcomb

/-- Inside a corridor `U`, the `n`-th gradient descent iterate with step size `h` starting at
`θ₀ ∈ U` lies on the line of steepest descent at time `n h`:
`θₙ = θ₀ - (n h) • g(θ₀)`. -/
theorem IsCorridor.gdIter_eq_lineOfSteepestDescent {E : V → ℝ} {U : Set V}
    (hC : IsCorridor E U) {θ₀ : V} (hθ₀ : θ₀ ∈ U) {I : Set ℝ}
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hU : ∀ t ∈ I, lineOfSteepestDescent E θ₀ t ∈ U)
    (n : ℕ) (h : ℝ) (hn : (n : ℝ) * h ∈ I) :
    gdIter E h θ₀ n = lineOfSteepestDescent E θ₀ ((n : ℝ) * h) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hn_mem : (n : ℝ) * h ∈ I :=
      natCast_mul_mem_of_convex hI h0 (Nat.le_succ n) hn
    rw [gdIter_succ, ih hn_mem, gdStep_def,
      hC.lossGrad_lineOfSteepestDescent hθ₀ hI h0 hU hn_mem, lineOfSteepestDescent_def,
      lineOfSteepestDescent_def, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_smul, sub_sub]

/-- Inside a corridor `U`, if `θ : ℝ → V` solves the gradient flow on a convex time domain `I`
containing `0` and remains in `U`, then the gradient descent iterates starting at `θ(0)` step
directly on the gradient flow solution: `θ(n h) = θₙ`. -/
theorem IsCorridor.eq_gdIter_of_isGFSolutionOn {E : V → ℝ} {U : Set V}
    (hC : IsCorridor E U) {θ : ℝ → V} {I : Set ℝ}
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hU : ∀ t ∈ I, θ t ∈ U)
    (hGF : IsGFSolutionOn E θ I) (n : ℕ) (h : ℝ) (hn : (n : ℝ) * h ∈ I) :
    θ ((n : ℝ) * h) = gdIter E h (θ 0) n := by
  have hline : ∀ t ∈ I, θ t = lineOfSteepestDescent E (θ 0) t :=
    fun t ht ↦ hC.eq_lineOfSteepestDescent hI h0 hU hGF ht
  have hlineU : ∀ t ∈ I, lineOfSteepestDescent E (θ 0) t ∈ U := by
    intro t ht
    rw [← hline t ht]
    exact hU t ht
  rw [hline ((n : ℝ) * h) hn,
    hC.gdIter_eq_lineOfSteepestDescent (hU 0 h0) hI h0 hlineU n h hn]

/-- Inside a corridor `U`, the loss decreases linearly along gradient descent iterates:
`E(θₙ) = E(θ₀) - (n h) ‖g(θ₀)‖²`. -/
theorem IsCorridor.loss_gdIter {E : V → ℝ} {U : Set V}
    (hC : IsCorridor E U) (hE : ∀ x ∈ U, DifferentiableAt ℝ E x)
    {θ₀ : V} (hθ₀ : θ₀ ∈ U) {I : Set ℝ}
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hU : ∀ t ∈ I, lineOfSteepestDescent E θ₀ t ∈ U)
    (n : ℕ) (h : ℝ) (hn : (n : ℝ) * h ∈ I) :
    E (gdIter E h θ₀ n) = E θ₀ - ((n : ℝ) * h) * ‖lossGrad E θ₀‖ ^ 2 := by
  rw [hC.gdIter_eq_lineOfSteepestDescent hθ₀ hI h0 hU n h hn,
    hC.apply_lineOfSteepestDescent hE hθ₀ hI h0 hU hn]

/-- Second-order time derivative of a gradient flow trajectory: if `θ'(s) = -g(θ(s))` for `s` near
`t` and `g = lossGrad E` is differentiable at `θ(t)`, then
`θ''(t) = -(d/dt) g(θ(t)) = H(θ(t)) g(θ(t))`. -/
theorem hasDerivAt_deriv_gf_eq_lossHessian_apply_lossGrad {E : V → ℝ} {θ : ℝ → V} {t : ℝ}
    (hθ : ∀ᶠ s in 𝓝 t, HasDerivAt θ (-lossGrad E (θ s)) s)
    (hg : DifferentiableAt ℝ (lossGrad E) (θ t)) :
    HasDerivAt (deriv θ) (lossHessian E (θ t) (lossGrad E (θ t))) t := by
  have hev : (fun s ↦ -lossGrad E (θ s)) =ᶠ[𝓝 t] deriv θ :=
    hθ.mono fun s hs ↦ hs.deriv.symm
  have hd := (hasDerivAt_lossGrad_comp_gf hθ.self_of_nhds hg).neg
  rw [neg_neg] at hd
  exact hd.congr_of_eventuallyEq hev.symm

/-- The property that gradient descent iterates step on the gradient flow solutions in `U ⊆ V`:
every gradient flow solution `θ` in `U` on a convex time domain `I` containing `0` satisfies
`θ(n h) = θₙ` whenever `n h ∈ I`, and for every `θ₀ ∈ U` and convex `I` containing `0` whose line
of steepest descent remains in `U`, there is a gradient flow solution `θ` on `I` with `θ(0) = θ₀`
and `θ(n h) = θₙ` for all `n h ∈ I`. -/
def GDStepsOnGF (E : V → ℝ) (U : Set V) : Prop :=
  (∀ (θ : ℝ → V) (I : Set ℝ), Convex ℝ I → (0 : ℝ) ∈ I → (∀ t ∈ I, θ t ∈ U) →
    IsGFSolutionOn E θ I → ∀ (n : ℕ) (h : ℝ), (n : ℝ) * h ∈ I →
      θ ((n : ℝ) * h) = gdIter E h (θ 0) n) ∧
  (∀ θ₀ ∈ U, ∀ I : Set ℝ, Convex ℝ I → (0 : ℝ) ∈ I →
    (∀ t ∈ I, lineOfSteepestDescent E θ₀ t ∈ U) →
    ∃ θ : ℝ → V, θ 0 = θ₀ ∧ IsGFSolutionOn E θ I ∧
      ∀ (n : ℕ) (h : ℝ), (n : ℝ) * h ∈ I → θ ((n : ℝ) * h) = gdIter E h θ₀ n)

theorem gdStepsOnGF_def (E : V → ℝ) (U : Set V) :
    GDStepsOnGF E U ↔
      (∀ (θ : ℝ → V) (I : Set ℝ), Convex ℝ I → (0 : ℝ) ∈ I → (∀ t ∈ I, θ t ∈ U) →
        IsGFSolutionOn E θ I → ∀ (n : ℕ) (h : ℝ), (n : ℝ) * h ∈ I →
          θ ((n : ℝ) * h) = gdIter E h (θ 0) n) ∧
      (∀ θ₀ ∈ U, ∀ I : Set ℝ, Convex ℝ I → (0 : ℝ) ∈ I →
        (∀ t ∈ I, lineOfSteepestDescent E θ₀ t ∈ U) →
        ∃ θ : ℝ → V, θ 0 = θ₀ ∧ IsGFSolutionOn E θ I ∧
          ∀ (n : ℕ) (h : ℝ), (n : ℝ) * h ∈ I → θ ((n : ℝ) * h) = gdIter E h θ₀ n) :=
  Iff.rfl

/-- In any corridor `U`, gradient descent iterates step on the gradient flow solutions. -/
theorem IsCorridor.gdStepsOnGF {E : V → ℝ} {U : Set V} (hC : IsCorridor E U) :
    GDStepsOnGF E U := by
  refine ⟨fun θ I hI h0 hU hGF n h hn ↦ hC.eq_gdIter_of_isGFSolutionOn hI h0 hU hGF n h hn,
    fun θ₀ hθ₀ I hI h0 hU ↦ ⟨lineOfSteepestDescent E θ₀, lineOfSteepestDescent_zero E θ₀,
      hC.2 θ₀ hθ₀ I hI h0 hU, fun n h hn ↦
        (hC.gdIter_eq_lineOfSteepestDescent hθ₀ hI h0 hU n h hn).symm⟩⟩

/-- Conversely, if gradient descent iterates step on the gradient flow solutions in `U`, then `U`
is a corridor. -/
theorem GDStepsOnGF.isCorridor {E : V → ℝ} {U : Set V} (hGD : GDStepsOnGF E U) :
    IsCorridor E U := by
  refine ⟨fun θ I hI h0 hU hGF ↦ ?_, fun θ₀ hθ₀ I hI h0 hU ↦ ?_⟩
  · refine ⟨-lossGrad E (θ 0), fun t ht ↦ ?_⟩
    have h1 := hGD.1 θ I hI h0 hU hGF 1 t (by simpa using ht)
    simpa [gdIter_one, gdStep_def, smul_neg, sub_eq_add_neg] using h1
  · obtain ⟨θ, hθ0, hGF, hiter⟩ := hGD.2 θ₀ hθ₀ I hI h0 hU
    have hθ_eq : ∀ t ∈ I, θ t = lineOfSteepestDescent E θ₀ t := by
      intro t ht
      have h1 := hiter 1 t (by simpa using ht)
      simpa [gdIter_one, gdStep_eq_lineOfSteepestDescent] using h1
    have hLine : IsConstantSpeedLineOn θ I := by
      refine ⟨-lossGrad E (θ 0), fun t ht ↦ ?_⟩
      rw [hθ_eq t ht, hθ0, lineOfSteepestDescent_def, smul_neg, sub_eq_add_neg]
    have hconst := (eq_lineOfSteepestDescent_of_isConstantSpeedLineOn hI h0 hGF hLine).2
    rw [hθ0] at hconst
    exact isGFSolutionOn_lineOfSteepestDescent_iff.mpr hconst

/-- A region `U ⊆ V` is a corridor if and only if gradient descent iterates step on the gradient
flow solutions in `U`. -/
theorem isCorridor_iff_gdStepsOnGF {E : V → ℝ} {U : Set V} :
    IsCorridor E U ↔ GDStepsOnGF E U :=
  ⟨IsCorridor.gdStepsOnGF, GDStepsOnGF.isCorridor⟩

/-- An open domain `U ⊆ V` on which `lossGrad E` is differentiable with continuous Hessian
`lossHessian E` satisfies `GDStepsOnGF E U` if and only if `H(θ) g(θ) = 0` for all `θ ∈ U`. -/
theorem gdStepsOnGF_iff_lossHessian_apply_lossGrad_eq_zero {E : V → ℝ} {U : Set V}
    (hOpen : IsOpen U) (hDiff : ∀ θ ∈ U, DifferentiableAt ℝ (lossGrad E) θ)
    (hCont : ContinuousOn (lossHessian E) U) :
    GDStepsOnGF E U ↔ ∀ θ ∈ U, lossHessian E θ (lossGrad E θ) = 0 :=
  isCorridor_iff_gdStepsOnGF.symm.trans
    (isCorridor_iff_lossHessian_apply_lossGrad_eq_zero hOpen hDiff hCont)

/-! ### Section 4: Corridor Learning Rate Adaptation and Polyak Step Size -/

/-- The Corridor Learning Rate (CLR) `h(θ) = E(θ) / ‖g(θ)‖²`. -/
def corridorLearningRate (E : V → ℝ) (θ : V) : ℝ :=
  E θ / ‖lossGrad E θ‖ ^ 2

theorem corridorLearningRate_def (E : V → ℝ) (θ : V) :
    corridorLearningRate E θ = E θ / ‖lossGrad E θ‖ ^ 2 :=
  rfl

/-- The one-step gradient descent update using the Corridor Learning Rate:
`θ' = θ - (E(θ) / ‖g(θ)‖²) • g(θ)`. -/
def corridorLRUpdate (E : V → ℝ) (θ : V) : V :=
  θ - corridorLearningRate E θ • lossGrad E θ

theorem corridorLRUpdate_def (E : V → ℝ) (θ : V) :
    corridorLRUpdate E θ = θ - corridorLearningRate E θ • lossGrad E θ :=
  rfl

theorem corridorLRUpdate_eq_gdStep (E : V → ℝ) (θ : V) :
    corridorLRUpdate E θ = gdStep E (corridorLearningRate E θ) θ :=
  rfl

theorem corridorLRUpdate_eq_lineOfSteepestDescent (E : V → ℝ) (θ : V) :
    corridorLRUpdate E θ = lineOfSteepestDescent E θ (corridorLearningRate E θ) :=
  rfl

/-- When `g(θ) ≠ 0`, the Corridor Learning Rate `h(θ) = E(θ) / ‖g(θ)‖²` is the unique step size `h`
solving the linear loss equation `E(θ) - h ‖g(θ)‖² = 0`. -/
theorem corridorLearningRate_spec {E : V → ℝ} {θ : V} (hg : lossGrad E θ ≠ 0) (h : ℝ) :
    E θ - h * ‖lossGrad E θ‖ ^ 2 = 0 ↔ h = corridorLearningRate E θ := by
  have hnorm : ‖lossGrad E θ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  rw [sub_eq_zero, corridorLearningRate_def, eq_div_iff hnorm, eq_comm]

theorem sub_corridorLearningRate_mul_norm_sq {E : V → ℝ} {θ : V} (hg : lossGrad E θ ≠ 0) :
    E θ - corridorLearningRate E θ * ‖lossGrad E θ‖ ^ 2 = 0 :=
  (corridorLearningRate_spec hg (corridorLearningRate E θ)).mpr rfl

/-- Inside a corridor `U`, if `g(θ) ≠ 0` and the line segment from `θ` to `corridorLRUpdate E θ`
remains in `U`, then the Corridor Learning Rate update reaches `E(θ') = 0` in a single step. -/
theorem IsCorridor.apply_corridorLRUpdate_eq_zero {E : V → ℝ} {U : Set V}
    (hC : IsCorridor E U) (hE : ∀ x ∈ U, DifferentiableAt ℝ E x) {θ : V} (hθ : θ ∈ U)
    (hg : lossGrad E θ ≠ 0)
    (hU : ∀ s ∈ segment ℝ (0 : ℝ) (corridorLearningRate E θ),
      lineOfSteepestDescent E θ s ∈ U) :
    E (corridorLRUpdate E θ) = 0 := by
  rw [corridorLRUpdate_eq_lineOfSteepestDescent,
    hC.apply_lineOfSteepestDescent_of_segment hE hθ hU,
    sub_corridorLearningRate_mul_norm_sq hg]

/-- If the loss function `E` is nonnegative with minimum value `0`, then inside a corridor `U` the
Corridor Learning Rate update reaches a global minimum of `E` in one step. -/
theorem IsCorridor.isMinOn_corridorLRUpdate_of_nonneg {E : V → ℝ} {U : Set V}
    (hC : IsCorridor E U) (hE : ∀ x ∈ U, DifferentiableAt ℝ E x)
    (hNonneg : ∀ x : V, 0 ≤ E x) {θ : V} (hθ : θ ∈ U) (hg : lossGrad E θ ≠ 0)
    (hU : ∀ s ∈ segment ℝ (0 : ℝ) (corridorLearningRate E θ),
      lineOfSteepestDescent E θ s ∈ U) :
    IsMinOn E Set.univ (corridorLRUpdate E θ) := by
  intro x _
  change E (corridorLRUpdate E θ) ≤ E x
  rw [hC.apply_corridorLRUpdate_eq_zero hE hθ hg hU]
  exact hNonneg x

/-! #### Section 4.1: Connection to the Polyak Step Size -/

/-- The Polyak step size `h(θ) = (E(θ) - E*) / ‖g(θ)‖²` relative to an optimal loss value `E*`. -/
def polyakStepSize (E : V → ℝ) (E_star : ℝ) (θ : V) : ℝ :=
  (E θ - E_star) / ‖lossGrad E θ‖ ^ 2

theorem polyakStepSize_def (E : V → ℝ) (E_star : ℝ) (θ : V) :
    polyakStepSize E E_star θ = (E θ - E_star) / ‖lossGrad E θ‖ ^ 2 :=
  rfl

/-- One-step gradient descent update with the Polyak step size relative to `E*`. -/
def polyakUpdate (E : V → ℝ) (E_star : ℝ) (θ : V) : V :=
  θ - polyakStepSize E E_star θ • lossGrad E θ

theorem polyakUpdate_def (E : V → ℝ) (E_star : ℝ) (θ : V) :
    polyakUpdate E E_star θ = θ - polyakStepSize E E_star θ • lossGrad E θ :=
  rfl

theorem polyakUpdate_eq_gdStep (E : V → ℝ) (E_star : ℝ) (θ : V) :
    polyakUpdate E E_star θ = gdStep E (polyakStepSize E E_star θ) θ :=
  rfl

theorem polyakUpdate_eq_lineOfSteepestDescent (E : V → ℝ) (E_star : ℝ) (θ : V) :
    polyakUpdate E E_star θ = lineOfSteepestDescent E θ (polyakStepSize E E_star θ) :=
  rfl

/-- When the optimal loss value is `E* = 0`, the Polyak step size coincides with the Corridor
Learning Rate. -/
@[simp]
theorem polyakStepSize_zero (E : V → ℝ) (θ : V) :
    polyakStepSize E 0 θ = corridorLearningRate E θ := by
  simp [polyakStepSize, corridorLearningRate]

/-- When `E* = 0`, the Polyak update coincides with the Corridor Learning Rate update. -/
@[simp]
theorem polyakUpdate_zero (E : V → ℝ) (θ : V) :
    polyakUpdate E 0 θ = corridorLRUpdate E θ := by
  simp [polyakUpdate, corridorLRUpdate]

/-- Inside a corridor `U`, if `g(θ) ≠ 0` and the segment from `θ` to `polyakUpdate E E_star θ`
remains in `U`, then the Polyak update reaches the target loss value `E*` in one step. -/
theorem IsCorridor.apply_polyakUpdate_eq {E : V → ℝ} {U : Set V}
    (hC : IsCorridor E U) (hE : ∀ x ∈ U, DifferentiableAt ℝ E x) (E_star : ℝ)
    {θ : V} (hθ : θ ∈ U) (hg : lossGrad E θ ≠ 0)
    (hU : ∀ s ∈ segment ℝ (0 : ℝ) (polyakStepSize E E_star θ),
      lineOfSteepestDescent E θ s ∈ U) :
    E (polyakUpdate E E_star θ) = E_star := by
  have hnorm : ‖lossGrad E θ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  rw [polyakUpdate_eq_lineOfSteepestDescent,
    hC.apply_lineOfSteepestDescent_of_segment hE hθ hU, polyakStepSize_def,
    div_mul_cancel₀ _ hnorm]
  ring

/-- The Hazan–Kakade step size `h(θ) = E(θ) / (2 ‖g(θ)‖²)` corresponding to a lower bound `0` on
the optimal loss value, differing from the Corridor Learning Rate by a factor of `1/2`. -/
def hazanKakadeStepSize (E : V → ℝ) (θ : V) : ℝ :=
  E θ / (2 * ‖lossGrad E θ‖ ^ 2)

theorem hazanKakadeStepSize_def (E : V → ℝ) (θ : V) :
    hazanKakadeStepSize E θ = E θ / (2 * ‖lossGrad E θ‖ ^ 2) :=
  rfl

/-- The Hazan–Kakade step size equals one half of the Corridor Learning Rate. -/
theorem hazanKakadeStepSize_eq_half_corridorLearningRate (E : V → ℝ) (θ : V) :
    hazanKakadeStepSize E θ = (1 / 2 : ℝ) * corridorLearningRate E θ := by
  rw [hazanKakadeStepSize_def, corridorLearningRate_def]
  ring

/-- Inside a corridor `U`, a single gradient descent step with the Hazan–Kakade step size halves the
loss: `E(θ - h_HK(θ) g(θ)) = E(θ) / 2`. -/
theorem IsCorridor.apply_gdStep_hazanKakadeStepSize {E : V → ℝ} {U : Set V}
    (hC : IsCorridor E U) (hE : ∀ x ∈ U, DifferentiableAt ℝ E x)
    {θ : V} (hθ : θ ∈ U) (hg : lossGrad E θ ≠ 0)
    (hU : ∀ s ∈ segment ℝ (0 : ℝ) (hazanKakadeStepSize E θ),
      lineOfSteepestDescent E θ s ∈ U) :
    E (gdStep E (hazanKakadeStepSize E θ) θ) = E θ / 2 := by
  have hnorm : ‖lossGrad E θ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  rw [gdStep_eq_lineOfSteepestDescent,
    hC.apply_lineOfSteepestDescent_of_segment hE hθ hU,
    hazanKakadeStepSize_eq_half_corridorLearningRate, corridorLearningRate_def,
    mul_assoc, div_mul_cancel₀ _ hnorm]
  ring

/-- For `μ > 0` and `g(θ) ≠ 0`, bounding the Corridor Learning Rate above by `1 / (2 μ)` is
equivalent to the Polyak–Łojasiewicz (PL) inequality `2 μ E(θ) ≤ ‖g(θ)‖²` at `θ`. -/
theorem corridorLearningRate_le_iff_polyakLojasiewicz {E : V → ℝ} {θ : V} {μ : ℝ}
    (hμ : 0 < μ) (hg : lossGrad E θ ≠ 0) :
    corridorLearningRate E θ ≤ 1 / (2 * μ) ↔ 2 * μ * E θ ≤ ‖lossGrad E θ‖ ^ 2 := by
  have hnorm_pos : 0 < ‖lossGrad E θ‖ ^ 2 := pow_pos (norm_pos_iff.mpr hg) 2
  have h2μ : 0 < 2 * μ := by linarith
  rw [corridorLearningRate_def, div_le_div_iff₀ hnorm_pos h2μ]
  constructor <;> intro h <;> linarith

/-! ### Appendix A: Beyond Gradient Descent -/

/-! #### Section A.1: Momentum Follows a Sped-Up Gradient Flow in Corridors -/

/-- General-initial-velocity momentum state `(θₜ, vₜ)` with momentum decay `β`, learning rate `h`,
initial parameter `θ₀`, and initial velocity `v₀`, defined recursively by
`vₜ = β vₜ₋₁ - h g(θₜ₋₁)` and `θₜ = θₜ₋₁ + vₜ`. -/
def momentumStateGen (E : V → ℝ) (β h : ℝ) (θ₀ v₀ : V) : ℕ → V × V
  | 0 => (θ₀, v₀)
  | t + 1 =>
    let p := momentumStateGen E β h θ₀ v₀ t
    let v' := β • p.2 - h • lossGrad E p.1
    (p.1 + v', v')

/-- Parameter iterate `θₜ` of momentum with general initial velocity `v₀`. -/
def momentumIterGen (E : V → ℝ) (β h : ℝ) (θ₀ v₀ : V) (t : ℕ) : V :=
  (momentumStateGen E β h θ₀ v₀ t).1

/-- Velocity iterate `vₜ` of momentum with general initial velocity `v₀`. -/
def momentumVelGen (E : V → ℝ) (β h : ℝ) (θ₀ v₀ : V) (t : ℕ) : V :=
  (momentumStateGen E β h θ₀ v₀ t).2

theorem momentumIterGen_def (E : V → ℝ) (β h : ℝ) (θ₀ v₀ : V) (t : ℕ) :
    momentumIterGen E β h θ₀ v₀ t = (momentumStateGen E β h θ₀ v₀ t).1 :=
  rfl

theorem momentumVelGen_def (E : V → ℝ) (β h : ℝ) (θ₀ v₀ : V) (t : ℕ) :
    momentumVelGen E β h θ₀ v₀ t = (momentumStateGen E β h θ₀ v₀ t).2 :=
  rfl

@[simp]
theorem momentumIterGen_zero (E : V → ℝ) (β h : ℝ) (θ₀ v₀ : V) :
    momentumIterGen E β h θ₀ v₀ 0 = θ₀ :=
  rfl

@[simp]
theorem momentumVelGen_zero (E : V → ℝ) (β h : ℝ) (θ₀ v₀ : V) :
    momentumVelGen E β h θ₀ v₀ 0 = v₀ :=
  rfl

@[simp]
theorem momentumVelGen_succ (E : V → ℝ) (β h : ℝ) (θ₀ v₀ : V) (t : ℕ) :
    momentumVelGen E β h θ₀ v₀ (t + 1) =
      β • momentumVelGen E β h θ₀ v₀ t - h • lossGrad E (momentumIterGen E β h θ₀ v₀ t) :=
  rfl

@[simp]
theorem momentumIterGen_succ (E : V → ℝ) (β h : ℝ) (θ₀ v₀ : V) (t : ℕ) :
    momentumIterGen E β h θ₀ v₀ (t + 1) =
      momentumIterGen E β h θ₀ v₀ t + momentumVelGen E β h θ₀ v₀ (t + 1) :=
  rfl

/-- Parameter iterate `θₜ` of momentum with zero initial velocity `v₀ = 0`. -/
def momentumIter (E : V → ℝ) (β h : ℝ) (θ₀ : V) (t : ℕ) : V :=
  momentumIterGen E β h θ₀ 0 t

/-- Velocity iterate `vₜ` of momentum with zero initial velocity `v₀ = 0`. -/
def momentumVel (E : V → ℝ) (β h : ℝ) (θ₀ : V) (t : ℕ) : V :=
  momentumVelGen E β h θ₀ 0 t

theorem momentumIter_def (E : V → ℝ) (β h : ℝ) (θ₀ : V) (t : ℕ) :
    momentumIter E β h θ₀ t = momentumIterGen E β h θ₀ 0 t :=
  rfl

theorem momentumVel_def (E : V → ℝ) (β h : ℝ) (θ₀ : V) (t : ℕ) :
    momentumVel E β h θ₀ t = momentumVelGen E β h θ₀ 0 t :=
  rfl

@[simp]
theorem momentumVel_zero (E : V → ℝ) (β h : ℝ) (θ₀ : V) :
    momentumVel E β h θ₀ 0 = 0 :=
  rfl

@[simp]
theorem momentumIter_zero (E : V → ℝ) (β h : ℝ) (θ₀ : V) :
    momentumIter E β h θ₀ 0 = θ₀ :=
  rfl

@[simp]
theorem momentumVel_succ (E : V → ℝ) (β h : ℝ) (θ₀ : V) (t : ℕ) :
    momentumVel E β h θ₀ (t + 1) =
      β • momentumVel E β h θ₀ t - h • lossGrad E (momentumIter E β h θ₀ t) :=
  rfl

@[simp]
theorem momentumIter_succ (E : V → ℝ) (β h : ℝ) (θ₀ : V) (t : ℕ) :
    momentumIter E β h θ₀ (t + 1) =
      momentumIter E β h θ₀ t + momentumVel E β h θ₀ (t + 1) :=
  rfl

/-- Step-`t` momentum velocity coefficient `h ∑_{j=0}^{t-1} βʲ` (= `h (1 - βᵗ) / (1 - β)` when
`β ≠ 1`). -/
def momentumStepCoeff (β h : ℝ) (t : ℕ) : ℝ :=
  h * ∑ j ∈ Finset.range t, β ^ j

theorem momentumStepCoeff_def (β h : ℝ) (t : ℕ) :
    momentumStepCoeff β h t = h * ∑ j ∈ Finset.range t, β ^ j :=
  rfl

@[simp]
theorem momentumStepCoeff_zero (β h : ℝ) :
    momentumStepCoeff β h 0 = 0 := by
  simp [momentumStepCoeff]

theorem momentumStepCoeff_succ (β h : ℝ) (t : ℕ) :
    momentumStepCoeff β h (t + 1) = β * momentumStepCoeff β h t + h := by
  simp only [momentumStepCoeff, Finset.sum_range_succ', pow_add, pow_one, pow_zero,
    ← Finset.sum_mul]
  ring

private theorem sum_range_geom_eq_div {β : ℝ} (hβ : β ≠ 1) (t : ℕ) :
    ∑ j ∈ Finset.range t, β ^ j = (1 - β ^ t) / (1 - β) := by
  have hsub : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  rw [eq_div_iff hsub]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

/-- For `β ≠ 1`, the step-`t` momentum velocity coefficient equals `h (1 - βᵗ) / (1 - β)`. -/
theorem momentumStepCoeff_eq_div {β : ℝ} (hβ : β ≠ 1) (h : ℝ) (t : ℕ) :
    momentumStepCoeff β h t = h * ((1 - β ^ t) / (1 - β)) := by
  rw [momentumStepCoeff_def, sum_range_geom_eq_div hβ]

/-- Cumulative effective time `∑_{i=1}^t h ∑_{j=0}^{i-1} βʲ` traveled along the line of steepest
descent after `t` momentum steps with zero initial velocity. -/
def momentumCumulTime (β h : ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 t, momentumStepCoeff β h i

theorem momentumCumulTime_def (β h : ℝ) (t : ℕ) :
    momentumCumulTime β h t = ∑ i ∈ Finset.Icc 1 t, momentumStepCoeff β h i :=
  rfl

@[simp]
theorem momentumCumulTime_zero (β h : ℝ) :
    momentumCumulTime β h 0 = 0 := by
  simp [momentumCumulTime]

theorem momentumCumulTime_succ (β h : ℝ) (t : ℕ) :
    momentumCumulTime β h (t + 1) = momentumCumulTime β h t + momentumStepCoeff β h (t + 1) := by
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotMem : t + 1 ∉ Finset.Icc 1 t := by
    simp only [Finset.mem_Icc]
    omega
  rw [momentumCumulTime_def, momentumCumulTime_def, hIcc, Finset.sum_insert hnotMem, add_comm]

/-- For `β ≠ 1`, the cumulative momentum time after `t` steps equals
`(h / (1 - β)) ∑_{i=1}^t (1 - βⁱ)`. -/
theorem momentumCumulTime_eq_div {β : ℝ} (hβ : β ≠ 1) (h : ℝ) (t : ℕ) :
    momentumCumulTime β h t = (h / (1 - β)) * ∑ i ∈ Finset.Icc 1 t, (1 - β ^ i) := by
  rw [momentumCumulTime_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [momentumStepCoeff_eq_div hβ h i]
  ring

/-- Inside a corridor `U`, momentum initialized at `θ₀ ∈ U` with zero velocity satisfies
`vₜ = -momentumStepCoeff β h t • g(θ₀)` and
`θₜ = θ₀ - momentumCumulTime β h t • g(θ₀)` as long as the preceding iterates stay in `U`. -/
theorem IsCorridor.momentumVel_and_momentumIter_eq {E : V → ℝ} {U : Set V}
    (hC : IsCorridor E U) {θ₀ : V} (hθ₀ : θ₀ ∈ U) (β h : ℝ) (t : ℕ)
    (hU : ∀ k < t, ∀ s ∈ segment ℝ (0 : ℝ) (momentumCumulTime β h k),
      lineOfSteepestDescent E θ₀ s ∈ U) :
    momentumVel E β h θ₀ t = -momentumStepCoeff β h t • lossGrad E θ₀ ∧
      momentumIter E β h θ₀ t = lineOfSteepestDescent E θ₀ (momentumCumulTime β h t) := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    obtain ⟨hv, hθ⟩ := ih (fun k hk ↦ hU k (Nat.lt_succ_of_lt hk))
    have hg : lossGrad E (momentumIter E β h θ₀ t) = lossGrad E θ₀ := by
      rw [hθ]
      exact hC.lossGrad_lineOfSteepestDescent_of_segment hθ₀ (hU t (Nat.lt_succ_self t))
    have hv' : momentumVel E β h θ₀ (t + 1) =
        -momentumStepCoeff β h (t + 1) • lossGrad E θ₀ := by
      rw [momentumVel_succ, hv, hg, smul_smul, momentumStepCoeff_succ]
      have hcoeff : β * -momentumStepCoeff β h t = -(β * momentumStepCoeff β h t) := by ring
      rw [hcoeff, neg_add_rev, add_smul, neg_smul, neg_smul]
      abel
    refine ⟨hv', ?_⟩
    rw [momentumIter_succ, hθ, hv', lineOfSteepestDescent_def, lineOfSteepestDescent_def,
      momentumCumulTime_succ, add_smul, neg_smul]
    abel

/-- Explicit momentum velocity formula in a corridor for `β ≠ 1`:
`vₜ = -(h (1 - βᵗ) / (1 - β)) • g(θ₀)`. -/
theorem IsCorridor.momentumVel_eq_div {E : V → ℝ} {U : Set V}
    (hC : IsCorridor E U) {θ₀ : V} (hθ₀ : θ₀ ∈ U) {β : ℝ} (hβ : β ≠ 1) (h : ℝ) (t : ℕ)
    (hU : ∀ k < t, ∀ s ∈ segment ℝ (0 : ℝ) (momentumCumulTime β h k),
      lineOfSteepestDescent E θ₀ s ∈ U) :
    momentumVel E β h θ₀ t = -(h * ((1 - β ^ t) / (1 - β))) • lossGrad E θ₀ := by
  rw [(hC.momentumVel_and_momentumIter_eq hθ₀ β h t hU).1, momentumStepCoeff_eq_div hβ]

/-- Explicit momentum iterate formula in a corridor for `β ≠ 1`:
`θₜ = θ₀ - ((h / (1 - β)) ∑_{i=1}^t (1 - βⁱ)) • g(θ₀)`. -/
theorem IsCorridor.momentumIter_eq_div {E : V → ℝ} {U : Set V}
    (hC : IsCorridor E U) {θ₀ : V} (hθ₀ : θ₀ ∈ U) {β : ℝ} (hβ : β ≠ 1) (h : ℝ) (t : ℕ)
    (hU : ∀ k < t, ∀ s ∈ segment ℝ (0 : ℝ) (momentumCumulTime β h k),
      lineOfSteepestDescent E θ₀ s ∈ U) :
    momentumIter E β h θ₀ t =
      θ₀ - ((h / (1 - β)) * ∑ i ∈ Finset.Icc 1 t, (1 - β ^ i)) • lossGrad E θ₀ := by
  rw [(hC.momentumVel_and_momentumIter_eq hθ₀ β h t hU).2, lineOfSteepestDescent_def,
    momentumCumulTime_eq_div hβ]

/-- Step-`t` momentum velocity coefficient when initialized with aligned velocity
`v₀ = lam • g(θ₀)`. -/
def momentumStepCoeffGen (β h lam : ℝ) (t : ℕ) : ℝ :=
  momentumStepCoeff β h t - lam * β ^ t

/-- Cumulative effective time traveled along the line of steepest descent after `t` momentum steps
when initialized with aligned velocity `v₀ = lam • g(θ₀)`. -/
def momentumCumulTimeGen (β h lam : ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 t, momentumStepCoeffGen β h lam i

@[simp]
theorem momentumStepCoeffGen_zero (β h lam : ℝ) :
    momentumStepCoeffGen β h lam 0 = -lam := by
  simp [momentumStepCoeffGen]

theorem momentumStepCoeffGen_succ (β h lam : ℝ) (t : ℕ) :
    momentumStepCoeffGen β h lam (t + 1) = β * momentumStepCoeffGen β h lam t + h := by
  simp only [momentumStepCoeffGen, momentumStepCoeff_succ, pow_succ']
  ring

@[simp]
theorem momentumCumulTimeGen_zero (β h lam : ℝ) :
    momentumCumulTimeGen β h lam 0 = 0 := by
  simp [momentumCumulTimeGen]

theorem momentumCumulTimeGen_succ (β h lam : ℝ) (t : ℕ) :
    momentumCumulTimeGen β h lam (t + 1) =
      momentumCumulTimeGen β h lam t + momentumStepCoeffGen β h lam (t + 1) := by
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotMem : t + 1 ∉ Finset.Icc 1 t := by
    simp only [Finset.mem_Icc]
    omega
  rw [momentumCumulTimeGen, momentumCumulTimeGen, hIcc, Finset.sum_insert hnotMem, add_comm]

/-- If momentum enters a corridor `U` at `θ₀ ∈ U` with an initial velocity aligned with the
initial gradient (`v₀ = lam • g(θ₀)`), it continues to slide along the line of steepest descent
through `θ₀`. -/
theorem IsCorridor.momentumIterGen_aligned_eq_lineOfSteepestDescent {E : V → ℝ} {U : Set V}
    (hC : IsCorridor E U) {θ₀ : V} (hθ₀ : θ₀ ∈ U) (β h lam : ℝ) (t : ℕ)
    (hU : ∀ k < t, ∀ s ∈ segment ℝ (0 : ℝ) (momentumCumulTimeGen β h lam k),
      lineOfSteepestDescent E θ₀ s ∈ U) :
    momentumVelGen E β h θ₀ (lam • lossGrad E θ₀) t =
        -momentumStepCoeffGen β h lam t • lossGrad E θ₀ ∧
      momentumIterGen E β h θ₀ (lam • lossGrad E θ₀) t =
        lineOfSteepestDescent E θ₀ (momentumCumulTimeGen β h lam t) := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    obtain ⟨hv, hθ⟩ := ih (fun k hk ↦ hU k (Nat.lt_succ_of_lt hk))
    have hg : lossGrad E (momentumIterGen E β h θ₀ (lam • lossGrad E θ₀) t) = lossGrad E θ₀ := by
      rw [hθ]
      exact hC.lossGrad_lineOfSteepestDescent_of_segment hθ₀ (hU t (Nat.lt_succ_self t))
    have hv' : momentumVelGen E β h θ₀ (lam • lossGrad E θ₀) (t + 1) =
        -momentumStepCoeffGen β h lam (t + 1) • lossGrad E θ₀ := by
      rw [momentumVelGen_succ, hv, hg, smul_smul, momentumStepCoeffGen_succ]
      have hcoeff : β * -momentumStepCoeffGen β h lam t =
          -(β * momentumStepCoeffGen β h lam t) := by ring
      rw [hcoeff, neg_add_rev, add_smul, neg_smul, neg_smul]
      abel
    refine ⟨hv', ?_⟩
    rw [momentumIterGen_succ, hθ, hv', lineOfSteepestDescent_def, lineOfSteepestDescent_def,
      momentumCumulTimeGen_succ, add_smul, neg_smul]
    abel

/-- One step of momentum with general initial velocity `v₀` produces
`θ₁ = (θ₀ - h • g(θ₀)) + β • v₀`. -/
theorem momentumIterGen_one (E : V → ℝ) (β h : ℝ) (θ₀ v₀ : V) :
    momentumIterGen E β h θ₀ v₀ 1 = lineOfSteepestDescent E θ₀ h + β • v₀ := by
  simp only [momentumIterGen_succ, momentumIterGen_zero, momentumVelGen_succ,
    momentumVelGen_zero, lineOfSteepestDescent_def]
  abel

/-- If `β ≠ 0` and the initial velocity `v₀` is not aligned with `g(θ₀)`, then the very first
momentum iterate drifts off the line of steepest descent through `θ₀`. -/
theorem momentumIterGen_one_ne_lineOfSteepestDescent {E : V → ℝ} {β : ℝ} (hβ : β ≠ 0) (h : ℝ)
    {θ₀ v₀ : V} (hunaligned : ∀ c : ℝ, v₀ ≠ c • lossGrad E θ₀) (t : ℝ) :
    momentumIterGen E β h θ₀ v₀ 1 ≠ lineOfSteepestDescent E θ₀ t := by
  intro heq
  rw [momentumIterGen_one, lineOfSteepestDescent_def, lineOfSteepestDescent_def] at heq
  have hsmul : β • v₀ = (h - t) • lossGrad E θ₀ := by
    calc β • v₀ = (θ₀ - h • lossGrad E θ₀ + β • v₀) - (θ₀ - h • lossGrad E θ₀) := by abel
      _ = (θ₀ - t • lossGrad E θ₀) - (θ₀ - h • lossGrad E θ₀) := by rw [heq]
      _ = (h - t) • lossGrad E θ₀ := by rw [sub_smul]; abel
  have hv₀ : v₀ = (β⁻¹ * (h - t)) • lossGrad E θ₀ := by
    calc v₀ = β⁻¹ • (β • v₀) := by rw [inv_smul_smul₀ hβ]
      _ = (β⁻¹ * (h - t)) • lossGrad E θ₀ := by rw [hsmul, smul_smul]
  exact hunaligned (β⁻¹ * (h - t)) hv₀

/-- Time derivative of the loss gradient along a scaled gradient flow trajectory
`θ'(t) = -c • g(θ(t))`: `(d/dt) g(θ(t)) = -c • H(θ(t)) g(θ(t))`. -/
theorem hasDerivAt_lossGrad_comp_scaled_gf {E : V → ℝ} {θ : ℝ → V} {c t : ℝ}
    (hθ : HasDerivAt θ (-(c • lossGrad E (θ t))) t)
    (hg : DifferentiableAt ℝ (lossGrad E) (θ t)) :
    HasDerivAt (fun s ↦ lossGrad E (θ s))
      (-(c • lossHessian E (θ t) (lossGrad E (θ t)))) t := by
  have hcomp : HasDerivAt ((lossGrad E) ∘ θ) (lossHessian E (θ t) (-(c • lossGrad E (θ t)))) t :=
    hg.hasFDerivAt.comp_hasDerivAt t hθ
  simpa [Function.comp_def, map_neg, map_smul] using hcomp

private theorem eq_of_hasDerivAt_zero_on_convex' {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : ℝ → W} {I : Set ℝ} (hI : Convex ℝ I)
    (hf : ∀ t ∈ I, HasDerivAt f 0 t) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    f t = f s := by
  have h1 : ∀ r ∈ I, HasFDerivWithinAt f (0 : ℝ →L[ℝ] W) I r := fun r hr ↦ by
    simpa using (hf r hr).hasFDerivAt.hasFDerivWithinAt
  have h2 := hI.norm_image_sub_le_of_norm_hasFDerivWithin_le h1 (C := 0)
    (fun _ _ ↦ by simp) hs ht
  simpa [sub_eq_zero] using h2

/-- Inside an open corridor `U`, any trajectory solving the scaled gradient flow ODE
`θ'(t) = -c • g(θ(t))` on a convex interval `I` has constant gradient `g(θ(t)) = g(θ(a))` and
satisfies `θ(t) = θ(a) - ((t - a) c) • g(θ(a))`. -/
theorem IsCorridor.eq_sub_smul_of_hasDerivAt_scaled_gf {E : V → ℝ} {U : Set V}
    (hC : IsCorridor E U) (hOpen : IsOpen U)
    (hDiff : ∀ x ∈ U, DifferentiableAt ℝ (lossGrad E) x)
    {θ : ℝ → V} {I : Set ℝ} (hI : Convex ℝ I) (hU : ∀ t ∈ I, θ t ∈ U)
    {c : ℝ} (hODE : ∀ t ∈ I, HasDerivAt θ (-(c • lossGrad E (θ t))) t)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    lossGrad E (θ b) = lossGrad E (θ a) ∧
      θ b = θ a - ((b - a) * c) • lossGrad E (θ a) := by
  have hH := hC.lossHessian_apply_lossGrad_eq_zero hOpen hDiff
  have hg_deriv : ∀ t ∈ I, HasDerivAt (fun s ↦ lossGrad E (θ s)) 0 t := by
    intro t ht
    have hd := hasDerivAt_lossGrad_comp_scaled_gf (hODE t ht) (hDiff (θ t) (hU t ht))
    simpa [hH (θ t) (hU t ht)] using hd
  have hg_const : ∀ t ∈ I, lossGrad E (θ t) = lossGrad E (θ a) :=
    fun t ht ↦ eq_of_hasDerivAt_zero_on_convex' hI hg_deriv ha ht
  refine ⟨hg_const b hb, ?_⟩
  let φ : ℝ → V := fun s ↦ θ s - (θ a - ((s - a) * c) • lossGrad E (θ a))
  have hφ_deriv : ∀ t ∈ I, HasDerivAt φ 0 t := by
    intro t ht
    have h1 : HasDerivAt θ (-(c • lossGrad E (θ a))) t := by
      rw [← hg_const t ht]
      exact hODE t ht
    have h2 : HasDerivAt (fun s : ℝ ↦ θ a - ((s - a) * c) • lossGrad E (θ a))
        (-(c • lossGrad E (θ a))) t := by
      have hs : HasDerivAt (fun s : ℝ ↦ (s - a) * c) c t := by
        simpa using ((hasDerivAt_id t).sub_const a).mul_const c
      simpa using (hs.smul_const (lossGrad E (θ a))).const_sub (θ a)
    have hsub := h1.sub h2
    rwa [sub_self] at hsub
  have hφ_eq := eq_of_hasDerivAt_zero_on_convex' hI hφ_deriv ha hb
  have hφa : φ a = 0 := by simp [φ]
  rw [hφa] at hφ_eq
  exact sub_eq_zero.mp hφ_eq

/-- Exact integration of the momentum scaled-gradient-flow ODE
`θ'(t) = -((1 - βⁿ) / (1 - β)) • g(θ(t))` over the interval `[((n : ℝ) - 1) h, (n : ℝ) h]` inside an
open corridor `U`:
`θ(n h) = θ((n - 1) h) - (h (1 - βⁿ) / (1 - β)) • g(θ((n - 1) h))`. -/
theorem IsCorridor.scaled_gf_interval_step {E : V → ℝ} {U : Set V}
    (hC : IsCorridor E U) (hOpen : IsOpen U)
    (hDiff : ∀ x ∈ U, DifferentiableAt ℝ (lossGrad E) x)
    {θ : ℝ → V} {β h : ℝ} (hh : 0 ≤ h) (n : ℕ)
    (hU : ∀ t ∈ Icc (((n : ℝ) - 1) * h) ((n : ℝ) * h), θ t ∈ U)
    (hODE : ∀ t ∈ Icc (((n : ℝ) - 1) * h) ((n : ℝ) * h),
      HasDerivAt θ (-(((1 - β ^ n) / (1 - β)) • lossGrad E (θ t))) t) :
    θ ((n : ℝ) * h) =
      θ (((n : ℝ) - 1) * h) -
        (h * ((1 - β ^ n) / (1 - β))) • lossGrad E (θ (((n : ℝ) - 1) * h)) := by
  have hle : ((n : ℝ) - 1) * h ≤ (n : ℝ) * h :=
    mul_le_mul_of_nonneg_right (by linarith) hh
  have ha : ((n : ℝ) - 1) * h ∈ Icc (((n : ℝ) - 1) * h) ((n : ℝ) * h) :=
    left_mem_Icc.mpr hle
  have hb : (n : ℝ) * h ∈ Icc (((n : ℝ) - 1) * h) ((n : ℝ) * h) :=
    right_mem_Icc.mpr hle
  have hstep := (hC.eq_sub_smul_of_hasDerivAt_scaled_gf hOpen hDiff
    (convex_Icc (((n : ℝ) - 1) * h) ((n : ℝ) * h)) hU hODE ha hb).2
  have hdiff : (n : ℝ) * h - ((n : ℝ) - 1) * h = h := by ring
  rwa [hdiff] at hstep

/-! #### Section A.2: RK4 Follows the Gradient Flow in Corridors -/

/-- First RK4 stage `k₁ = -g(θ)` for the gradient flow `θ' = -g(θ)`. -/
def rk4K1 (E : V → ℝ) (θ : V) : V :=
  -lossGrad E θ

/-- Second RK4 stage `k₂ = -g(θ + (h / 2) k₁)` for the gradient flow. -/
def rk4K2 (E : V → ℝ) (h : ℝ) (θ : V) : V :=
  -lossGrad E (θ + (h / 2) • rk4K1 E θ)

/-- Third RK4 stage `k₃ = -g(θ + (h / 2) k₂)` for the gradient flow. -/
def rk4K3 (E : V → ℝ) (h : ℝ) (θ : V) : V :=
  -lossGrad E (θ + (h / 2) • rk4K2 E h θ)

/-- Fourth RK4 stage `k₄ = -g(θ + h k₃)` for the gradient flow. -/
def rk4K4 (E : V → ℝ) (h : ℝ) (θ : V) : V :=
  -lossGrad E (θ + h • rk4K3 E h θ)

/-- Standard fourth-order Runge–Kutta (RK4) one-step update with step size `h`:
`θ ↦ θ + (h / 6) (k₁ + 2 k₂ + 2 k₃ + k₄)`. -/
def rk4Step (E : V → ℝ) (h : ℝ) (θ : V) : V :=
  θ + (h / 6) • (rk4K1 E θ + (2 : ℝ) • rk4K2 E h θ + (2 : ℝ) • rk4K3 E h θ + rk4K4 E h θ)

/-- Unscaled RK4 combination `θ + (1 / 6) (k₁ + 2 k₂ + 2 k₃ + k₄)` corresponding to unit step in
the final stage combination. -/
def rk4UnitStep (E : V → ℝ) (h : ℝ) (θ : V) : V :=
  θ + ((1 : ℝ) / 6) • (rk4K1 E θ + (2 : ℝ) • rk4K2 E h θ + (2 : ℝ) • rk4K3 E h θ + rk4K4 E h θ)

/-- The sequence of RK4 iterates `θₙ` starting at `θ₀` with step size `h`. -/
def rk4Iter (E : V → ℝ) (h : ℝ) (θ₀ : V) : ℕ → V
  | 0 => θ₀
  | n + 1 => rk4Step E h (rk4Iter E h θ₀ n)

@[simp]
theorem rk4Iter_zero (E : V → ℝ) (h : ℝ) (θ₀ : V) :
    rk4Iter E h θ₀ 0 = θ₀ :=
  rfl

@[simp]
theorem rk4Iter_succ (E : V → ℝ) (h : ℝ) (θ₀ : V) (n : ℕ) :
    rk4Iter E h θ₀ (n + 1) = rk4Step E h (rk4Iter E h θ₀ n) :=
  rfl

private theorem half_segment_subset_segment (h : ℝ) :
    segment ℝ (0 : ℝ) (h / 2) ⊆ segment ℝ (0 : ℝ) h := by
  have hhalf_mem : h / 2 ∈ segment ℝ (0 : ℝ) h := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    simp only [smul_eq_mul, mul_zero, zero_add]
    ring
  exact (convex_segment (0 : ℝ) h).segment_subset (left_mem_segment ℝ 0 h) hhalf_mem

/-- Inside a corridor `U`, all four RK4 stages at `θ ∈ U` collapse to `-g(θ)`:
`k₁ = k₂ = k₃ = k₄ = -g(θ)`. -/
theorem IsCorridor.rk4_stages_eq {E : V → ℝ} {U : Set V}
    (hC : IsCorridor E U) {θ : V} (hθ : θ ∈ U) {h : ℝ}
    (hU : ∀ s ∈ segment ℝ (0 : ℝ) h, lineOfSteepestDescent E θ s ∈ U) :
    rk4K1 E θ = -lossGrad E θ ∧
      rk4K2 E h θ = -lossGrad E θ ∧
      rk4K3 E h θ = -lossGrad E θ ∧
      rk4K4 E h θ = -lossGrad E θ := by
  have hU_half : ∀ s ∈ segment ℝ (0 : ℝ) (h / 2), lineOfSteepestDescent E θ s ∈ U :=
    fun s hs ↦ hU s (half_segment_subset_segment h hs)
  have hk1 : rk4K1 E θ = -lossGrad E θ := rfl
  have hpt_half : θ + (h / 2) • (-lossGrad E θ) = lineOfSteepestDescent E θ (h / 2) := by
    simp [lineOfSteepestDescent_def, smul_neg, sub_eq_add_neg]
  have hk2 : rk4K2 E h θ = -lossGrad E θ := by
    rw [rk4K2, hk1, hpt_half, hC.lossGrad_lineOfSteepestDescent_of_segment hθ hU_half]
  have hk3 : rk4K3 E h θ = -lossGrad E θ := by
    rw [rk4K3, hk2, hpt_half, hC.lossGrad_lineOfSteepestDescent_of_segment hθ hU_half]
  have hpt_full : θ + h • (-lossGrad E θ) = lineOfSteepestDescent E θ h := by
    simp [lineOfSteepestDescent_def, smul_neg, sub_eq_add_neg]
  have hk4 : rk4K4 E h θ = -lossGrad E θ := by
    rw [rk4K4, hk3, hpt_full, hC.lossGrad_lineOfSteepestDescent_of_segment hθ hU]
  exact ⟨hk1, hk2, hk3, hk4⟩

/-- Inside a corridor `U`, the RK4 step of size `h` coincides with the gradient descent step and the
line of steepest descent at time `h`: `rk4Step E h θ = θ - h • g(θ)`. -/
theorem IsCorridor.rk4Step_eq_gdStep {E : V → ℝ} {U : Set V}
    (hC : IsCorridor E U) {θ : V} (hθ : θ ∈ U) {h : ℝ}
    (hU : ∀ s ∈ segment ℝ (0 : ℝ) h, lineOfSteepestDescent E θ s ∈ U) :
    rk4Step E h θ = gdStep E h θ := by
  obtain ⟨hk1, hk2, hk3, hk4⟩ := hC.rk4_stages_eq hθ hU
  rw [rk4Step, hk1, hk2, hk3, hk4, gdStep_def]
  have hsum : -lossGrad E θ + (2 : ℝ) • -lossGrad E θ + (2 : ℝ) • -lossGrad E θ + -lossGrad E θ =
      (-6 : ℝ) • lossGrad E θ := by
    calc -lossGrad E θ + (2 : ℝ) • -lossGrad E θ + (2 : ℝ) • -lossGrad E θ + -lossGrad E θ
        = ((-1 : ℝ) + (-2 : ℝ) + (-2 : ℝ) + (-1 : ℝ)) • lossGrad E θ := by
          simp [add_smul, neg_smul]
      _ = (-6 : ℝ) • lossGrad E θ := by norm_num
  rw [hsum, smul_smul]
  have hcoeff : h / 6 * (-6 : ℝ) = -h := by ring
  rw [hcoeff, neg_smul, sub_eq_add_neg]

/-- Inside a corridor `U`, the unscaled RK4 stage combination equals
`θ - g(θ) = lineOfSteepestDescent E θ 1`. -/
theorem IsCorridor.rk4UnitStep_eq_sub_lossGrad {E : V → ℝ} {U : Set V}
    (hC : IsCorridor E U) {θ : V} (hθ : θ ∈ U) {h : ℝ}
    (hU : ∀ s ∈ segment ℝ (0 : ℝ) h, lineOfSteepestDescent E θ s ∈ U) :
    rk4UnitStep E h θ = θ - lossGrad E θ := by
  obtain ⟨hk1, hk2, hk3, hk4⟩ := hC.rk4_stages_eq hθ hU
  rw [rk4UnitStep, hk1, hk2, hk3, hk4]
  have hsum : -lossGrad E θ + (2 : ℝ) • -lossGrad E θ + (2 : ℝ) • -lossGrad E θ + -lossGrad E θ =
      (-6 : ℝ) • lossGrad E θ := by
    calc -lossGrad E θ + (2 : ℝ) • -lossGrad E θ + (2 : ℝ) • -lossGrad E θ + -lossGrad E θ
        = ((-1 : ℝ) + (-2 : ℝ) + (-2 : ℝ) + (-1 : ℝ)) • lossGrad E θ := by
          simp [add_smul, neg_smul]
      _ = (-6 : ℝ) • lossGrad E θ := by norm_num
  rw [hsum, smul_smul]
  norm_num
  rw [sub_eq_add_neg]

/-- Inside a corridor `U`, the `n`-th RK4 iterate coincides with the `n`-th gradient descent iterate
and steps directly along the line of steepest descent at time `n h`:
`rk4Iter E h θ₀ n = lineOfSteepestDescent E θ₀ (n h)`. -/
theorem IsCorridor.rk4Iter_eq_lineOfSteepestDescent {E : V → ℝ} {U : Set V}
    (hC : IsCorridor E U) {θ₀ : V} (hθ₀ : θ₀ ∈ U) {I : Set ℝ}
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hU : ∀ t ∈ I, lineOfSteepestDescent E θ₀ t ∈ U)
    (n : ℕ) (h : ℝ) (hn : (n : ℝ) * h ∈ I) :
    rk4Iter E h θ₀ n = lineOfSteepestDescent E θ₀ ((n : ℝ) * h) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hn_mem : (n : ℝ) * h ∈ I :=
      natCast_mul_mem_of_convex hI h0 (Nat.le_succ n) hn
    let θₙ := lineOfSteepestDescent E θ₀ ((n : ℝ) * h)
    have hθₙ_mem : θₙ ∈ U := hU ((n : ℝ) * h) hn_mem
    have hgₙ : lossGrad E θₙ = lossGrad E θ₀ :=
      hC.lossGrad_lineOfSteepestDescent hθ₀ hI h0 hU hn_mem
    have hline_shift : ∀ s : ℝ, lineOfSteepestDescent E θₙ s =
        lineOfSteepestDescent E θ₀ ((n : ℝ) * h + s) := by
      intro s
      rw [lineOfSteepestDescent_def, hgₙ]
      simp only [θₙ, lineOfSteepestDescent_def, add_smul, sub_sub]
    have hseg : ∀ s ∈ segment ℝ (0 : ℝ) h, lineOfSteepestDescent E θₙ s ∈ U := by
      intro s hs
      rw [hline_shift s]
      have hs_mem : (n : ℝ) * h + s ∈ I := by
        rcases hs with ⟨a, b, ha, hb, hab, rfl⟩
        have h_comb : (n : ℝ) * h + (a • (0 : ℝ) + b • h) =
            a • ((n : ℝ) * h) + b • (((n + 1 : ℕ) : ℝ) * h) := by
          simp only [smul_eq_mul, mul_zero, zero_add, Nat.cast_add, Nat.cast_one]
          calc (n : ℝ) * h + b * h = (a + b) * ((n : ℝ) * h) + b * h := by rw [hab, one_mul]
            _ = a * ((n : ℝ) * h) + b * (((n : ℝ) + 1) * h) := by ring
        rw [h_comb]
        exact hI hn_mem hn ha hb hab
      exact hU ((n : ℝ) * h + s) hs_mem
    rw [rk4Iter_succ, ih hn_mem, hC.rk4Step_eq_gdStep hθₙ_mem hseg,
      gdStep_eq_lineOfSteepestDescent, hline_shift h, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-! #### Section A.3: Stochastic Gradient Descent and Implicit Regularization -/

/-- One step of Stochastic Gradient Descent (SGD) from parameter `θ` with learning rate `h` and
batch gradient `g_B`: `θ ↦ θ - h • g_B`. -/
def sgdStep (θ : V) (h : ℝ) (g_B : V) : V :=
  θ - h • g_B

omit [CompleteSpace V] in
theorem sgdStep_def (θ : V) (h : ℝ) (g_B : V) :
    sgdStep θ h g_B = θ - h • g_B :=
  rfl

/-- Decomposing the batch gradient as `g_B = g(θ) + ε_B` (full gradient plus batch noise residual),
the SGD update differs from the line of steepest descent at time `h` by `-h • ε_B`. -/
theorem sgdStep_add_residual (E : V → ℝ) (θ : V) (h : ℝ) (ε_B : V) :
    sgdStep θ h (lossGrad E θ + ε_B) = lineOfSteepestDescent E θ h - h • ε_B := by
  rw [sgdStep_def, lineOfSteepestDescent_def, smul_add, sub_sub]

/-- Whenever the learning rate `h` and batch noise residual `ε_B` are nonzero, an SGD step deviates
from the line of steepest descent through `θ`, even inside a corridor. -/
theorem sgdStep_ne_lineOfSteepestDescent (E : V → ℝ) (θ : V) {h : ℝ} {ε_B : V}
    (hh : h ≠ 0) (hε : ε_B ≠ 0) :
    sgdStep θ h (lossGrad E θ + ε_B) ≠ lineOfSteepestDescent E θ h := by
  rw [sgdStep_add_residual, ne_eq, sub_eq_self]
  exact smul_ne_zero hh hε

/-- The squared gradient norm `y ↦ ‖g(y)‖²` has gradient `2 • H(θ) g(θ)` at `θ` whenever `E` is
differentiable near `θ` and `g = lossGrad E` is differentiable at `θ`. -/
theorem hasGradientAt_norm_lossGrad_sq {E : V → ℝ} {θ : V}
    (hE : ∀ᶠ y in 𝓝 θ, DifferentiableAt ℝ E y)
    (hg : DifferentiableAt ℝ (lossGrad E) θ) :
    HasGradientAt (fun y ↦ ‖lossGrad E y‖ ^ 2)
      ((2 : ℝ) • lossHessian E θ (lossGrad E θ)) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsymm := isSymmetric_lossHessian hE hg
  refine (HasFDerivAt.norm_sq hg.hasFDerivAt).congr_fderiv ?_
  ext v
  have hinner : ⟪lossGrad E θ, lossHessian E θ v⟫_ℝ =
      ⟪lossHessian E θ (lossGrad E θ), v⟫_ℝ :=
    (hsymm (lossGrad E θ) v).symm
  simp only [toDual_apply_apply, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, real_inner_smul_left, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← lossHessian_def, hinner]

/-- The gradient of the squared gradient norm `y ↦ ‖g(y)‖²` at `θ` is `2 • H(θ) g(θ)`. -/
theorem gradient_norm_lossGrad_sq {E : V → ℝ} {θ : V}
    (hE : ∀ᶠ y in 𝓝 θ, DifferentiableAt ℝ E y)
    (hg : DifferentiableAt ℝ (lossGrad E) θ) :
    gradient (fun y ↦ ‖lossGrad E y‖ ^ 2) θ =
      (2 : ℝ) • lossHessian E θ (lossGrad E θ) :=
  (hasGradientAt_norm_lossGrad_sq hE hg).gradient

/-- Half the gradient of the squared loss-gradient norm equals the Hessian-gradient product:
`(1 / 2) • ∇(‖g(·)‖²)(θ) = H(θ) g(θ)`. -/
theorem half_gradient_norm_lossGrad_sq {E : V → ℝ} {θ : V}
    (hE : ∀ᶠ y in 𝓝 θ, DifferentiableAt ℝ E y)
    (hg : DifferentiableAt ℝ (lossGrad E) θ) :
    ((1 : ℝ) / 2) • gradient (fun y ↦ ‖lossGrad E y‖ ^ 2) θ =
      lossHessian E θ (lossGrad E θ) := by
  rw [gradient_norm_lossGrad_sq hE hg, smul_smul]
  norm_num

/-- Inside an open corridor `U`, the implicit gradient-norm regularizer `∇(‖g(·)‖²)(θ)` vanishes
identically. -/
theorem IsCorridor.gradient_norm_lossGrad_sq_eq_zero {E : V → ℝ} {U : Set V}
    (hC : IsCorridor E U) (hOpen : IsOpen U)
    (hE : ∀ x ∈ U, DifferentiableAt ℝ E x)
    (hDiff : ∀ x ∈ U, DifferentiableAt ℝ (lossGrad E) x)
    {θ : V} (hθ : θ ∈ U) :
    gradient (fun y ↦ ‖lossGrad E y‖ ^ 2) θ = 0 := by
  have hE_ev : ∀ᶠ y in 𝓝 θ, DifferentiableAt ℝ E y :=
    Filter.eventually_of_mem (hOpen.mem_nhds hθ) hE
  rw [gradient_norm_lossGrad_sq hE_ev (hDiff θ hθ),
    hC.lossHessian_apply_lossGrad_eq_zero hOpen hDiff θ hθ, smul_zero]

/-- The modified flow vector field describing expected one-epoch SGD dynamics with `m` mini-batches
and learning rate `h`:
`-g(θ) - (h / 4) ∇ ‖g(θ)‖² - (h / (4 m)) ∑_{i=1}^m ∇ ‖g(θ) - gᵢ(θ)‖²`. -/
def sgdModifiedFlowField (E : V → ℝ) {m : ℕ} (gBatch : Fin m → V → V)
    (h : ℝ) (θ : V) : V :=
  -lossGrad E θ - (h / 4) • gradient (fun y ↦ ‖lossGrad E y‖ ^ 2) θ -
    (h / (4 * (m : ℝ))) •
      ∑ i : Fin m, gradient (fun y ↦ ‖lossGrad E y - gBatch i y‖ ^ 2) θ

theorem sgdModifiedFlowField_def (E : V → ℝ) {m : ℕ} (gBatch : Fin m → V → V)
    (h : ℝ) (θ : V) :
    sgdModifiedFlowField E gBatch h θ =
      -lossGrad E θ - (h / 4) • gradient (fun y ↦ ‖lossGrad E y‖ ^ 2) θ -
        (h / (4 * (m : ℝ))) •
          ∑ i : Fin m, gradient (fun y ↦ ‖lossGrad E y - gBatch i y‖ ^ 2) θ :=
  rfl

/-- Inside an open corridor `U`, the full-gradient-norm regularizer `-(h / 4) ∇ ‖g(θ)‖²` vanishes in
the modified SGD flow vector field, leaving only the per-batch consistency regularizer
`-(h / (4 m)) ∑_{i=1}^m ∇ ‖g(θ) - gᵢ(θ)‖²`. -/
theorem IsCorridor.sgdModifiedFlowField_eq {E : V → ℝ} {U : Set V}
    (hC : IsCorridor E U) (hOpen : IsOpen U)
    (hE : ∀ x ∈ U, DifferentiableAt ℝ E x)
    (hDiff : ∀ x ∈ U, DifferentiableAt ℝ (lossGrad E) x)
    {m : ℕ} (gBatch : Fin m → V → V) (h : ℝ) {θ : V} (hθ : θ ∈ U) :
    sgdModifiedFlowField E gBatch h θ =
      -lossGrad E θ -
        (h / (4 * (m : ℝ))) •
          ∑ i : Fin m, gradient (fun y ↦ ‖lossGrad E y - gBatch i y‖ ^ 2) θ := by
  rw [sgdModifiedFlowField_def, hC.gradient_norm_lossGrad_sq_eq_zero hOpen hE hDiff hθ,
    smul_zero, sub_zero]

/-! ### Intended-Domain Optimization Witness on the Convex Cone Corridor -/

/-- Away from the origin, the gradient of `convexConeLoss α` has constant norm `|α|`. -/
theorem norm_lossGrad_convexConeLoss_of_ne_zero (α : ℝ) {θ : V} (hθ : θ ≠ 0) :
    ‖lossGrad (convexConeLoss α) θ‖ = |α| := by
  have hnorm : ‖θ‖ ≠ 0 := norm_ne_zero_iff.mpr hθ
  rw [lossGrad_convexConeLoss_of_ne_zero hθ, norm_smul, Real.norm_eq_abs, abs_div,
    abs_norm, div_mul_cancel₀ _ hnorm]

/-- For `α ≠ 0` and `θ ≠ 0`, the Corridor Learning Rate of `convexConeLoss α` at `θ` is
`‖θ‖ / α`. -/
theorem corridorLearningRate_convexConeLoss_of_ne_zero {α : ℝ} (hα : α ≠ 0) {θ : V} (hθ : θ ≠ 0) :
    corridorLearningRate (convexConeLoss α) θ = ‖θ‖ / α := by
  rw [corridorLearningRate_def, convexConeLoss_def, norm_lossGrad_convexConeLoss_of_ne_zero α hθ,
    sq_abs]
  field_simp

/-- For `α ≠ 0` and `θ ≠ 0`, the Corridor Learning Rate update on `convexConeLoss α` reaches the
origin `0` in one step. -/
theorem corridorLRUpdate_convexConeLoss_of_ne_zero {α : ℝ} (hα : α ≠ 0) {θ : V} (hθ : θ ≠ 0) :
    corridorLRUpdate (convexConeLoss α) θ = 0 := by
  have hnorm : ‖θ‖ ≠ 0 := norm_ne_zero_iff.mpr hθ
  rw [corridorLRUpdate_def, corridorLearningRate_convexConeLoss_of_ne_zero hα hθ,
    lossGrad_convexConeLoss_of_ne_zero hθ, smul_smul]
  have hscalar : ‖θ‖ / α * (α / ‖θ‖) = 1 := by field_simp
  rw [hscalar, one_smul, sub_self]

/-- Joint intended-domain witness on the `n`-dimensional convex cone loss `E(θ) = α ‖θ‖` (`α > 0`)
over the corridor `U = {0}ᶜ`: at every nonzero parameter `θ₀ ≠ 0`,
1. `{0}ᶜ` is a corridor for `convexConeLoss α` and satisfies `GDStepsOnGF`;
2. `H(θ₀) g(θ₀) = 0` and `∇(‖g(·)‖²)(θ₀) = 0`;
3. the Corridor Learning Rate update `corridorLRUpdate` jumps to the unique global minimizer `0` in
   a single step (`corridorLRUpdate (convexConeLoss α) θ₀ = 0` with loss `0`); and
4. for any step size `0 ≤ h < ‖θ₀‖ / α`, the gradient descent step and the RK4 step coincide with
   the line of steepest descent at time `h` and decrease the loss linearly by `h α²`. -/
theorem convexCone_corridor_optimization_witness {α : ℝ} (hα : 0 < α) {θ₀ : V} (hθ₀ : θ₀ ≠ 0) :
    IsCorridor (convexConeLoss α : V → ℝ) {0}ᶜ ∧
      GDStepsOnGF (convexConeLoss α : V → ℝ) {0}ᶜ ∧
      lossHessian (convexConeLoss α) θ₀ (lossGrad (convexConeLoss α) θ₀) = 0 ∧
      gradient (fun y : V ↦ ‖lossGrad (convexConeLoss α) y‖ ^ 2) θ₀ = 0 ∧
      corridorLRUpdate (convexConeLoss α) θ₀ = 0 ∧
      convexConeLoss α (corridorLRUpdate (convexConeLoss α) θ₀) = 0 ∧
      IsMinOn (convexConeLoss α : V → ℝ) Set.univ (corridorLRUpdate (convexConeLoss α) θ₀) ∧
      ∀ h : ℝ, 0 ≤ h → h < ‖θ₀‖ / α →
        rk4Step (convexConeLoss α) h θ₀ = gdStep (convexConeLoss α) h θ₀ ∧
          gdStep (convexConeLoss α) h θ₀ = lineOfSteepestDescent (convexConeLoss α) θ₀ h ∧
          convexConeLoss α (gdStep (convexConeLoss α) h θ₀) =
            convexConeLoss α θ₀ - h * α ^ 2 := by
  have hC := isCorridor_convexConeLoss_compl_zero (V := V) α
  have hOpen : IsOpen ({0}ᶜ : Set V) := isOpen_compl_singleton
  have hE : ∀ x ∈ ({0}ᶜ : Set V), DifferentiableAt ℝ (convexConeLoss α) x :=
    fun x hx ↦ (hasGradientAt_convexConeLoss_of_ne_zero hx).differentiableAt
  have hDiff : ∀ x ∈ ({0}ᶜ : Set V), DifferentiableAt ℝ (lossGrad (convexConeLoss α)) x :=
    fun x hx ↦ (hasFDerivAt_lossGrad_convexConeLoss_of_ne_zero hx).differentiableAt
  have hupd : corridorLRUpdate (convexConeLoss α) θ₀ = 0 :=
    corridorLRUpdate_convexConeLoss_of_ne_zero hα.ne' hθ₀
  refine ⟨hC, hC.gdStepsOnGF, lossHessian_apply_lossGrad_convexConeLoss_of_ne_zero hθ₀,
    hC.gradient_norm_lossGrad_sq_eq_zero hOpen hE hDiff hθ₀, hupd, by simp [hupd],
    by rw [hupd]; exact isMinOn_convexConeLoss_zero hα.le, ?_⟩
  intro h hh0 hlt
  have hnorm_pos : 0 < ‖θ₀‖ := norm_pos_iff.mpr hθ₀
  have hseg : ∀ s ∈ segment ℝ (0 : ℝ) h,
      lineOfSteepestDescent (convexConeLoss α) θ₀ s ∈ ({0}ᶜ : Set V) := by
    rw [segment_eq_Icc hh0]
    intro s hs
    rw [mem_compl_singleton_iff, lineOfSteepestDescent_def,
      lossGrad_convexConeLoss_of_ne_zero hθ₀, smul_smul]
    have hcoeff : θ₀ - (s * (α / ‖θ₀‖)) • θ₀ = (1 - s * (α / ‖θ₀‖)) • θ₀ := by
      rw [sub_smul, one_smul]
    rw [hcoeff]
    have hs_lt : s * (α / ‖θ₀‖) < 1 := by
      have h1 : s < ‖θ₀‖ / α := lt_of_le_of_lt hs.2 hlt
      have h2 : s * (α / ‖θ₀‖) < (‖θ₀‖ / α) * (α / ‖θ₀‖) :=
        mul_lt_mul_of_pos_right h1 (div_pos hα hnorm_pos)
      have h3 : (‖θ₀‖ / α) * (α / ‖θ₀‖) = 1 := by
        field_simp [hα.ne', hnorm_pos.ne']
      rwa [h3] at h2
    exact smul_ne_zero (by linarith) hθ₀
  refine ⟨hC.rk4Step_eq_gdStep hθ₀ hseg, rfl, ?_⟩
  rw [gdStep_eq_lineOfSteepestDescent,
    hC.apply_lineOfSteepestDescent_of_segment hE hθ₀ hseg,
    norm_lossGrad_convexConeLoss_of_ne_zero α hθ₀, sq_abs]

end Papers.arxiv_2402_08818

end
