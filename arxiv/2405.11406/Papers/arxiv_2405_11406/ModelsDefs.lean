module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingdong Zhang, Luan Yang, Qunxi Zhu, Wei
   Lin, "FESSNC: Fast Exponentially Stable and Safe Neural Controller", arXiv:2405.11406,
   https://arxiv.org/abs/2405.11406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Optimization.InputConvexNetwork.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2405_11406.Defs
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

/-!
# Canonical Neural Architectures and Benchmark Stochastic Control Models (`arXiv:2405.11406`)

Neural network parameterizations on canonical `Optimization.Ficnn` and
`TauCeti.Neuromanifold.MLPSpec` carriers, together with the benchmark controlled stochastic
dynamical systems and Gaussian radial-basis kernel controller studied in `arXiv:2405.11406`
(*"FESSNC: Fast Exponentially Stable and Safe Neural Controller"*), under standard Lean axioms.

## Main declarations

- **Canonical neural network architectures**: `eluActivation`, `icnnPotential`,
  `monotonicIntegralClassK`, `mlpClassK`, `umnnClassK`, `maskedZeroEquilibriumControl`,
  `mlpZeroEquilibriumControl`.
- **Shifted 4D stochastic double pendulum**: `doublePendulumDrift`, `doublePendulumDiff`,
  `doublePendulumZBF`.
- **4D planar kinematic bicycle**: `kinematicBicycleDrift`, `kinematicBicycleDiff`,
  `kinematicBicycleZBF`.
- **Coupled `n`-oscillator FitzHugh–Nagumo network**: `fhnSingleDrift`, `coupledFHNDrift`,
  `coupledFHNVarianceDrift`, `coupledFHNLinearVarianceDrift`, `coupledFHNDiff`, `coupledFHNZBF`.
- **6D three-link planar pendulum and kernel controllers**: `threeLinkInertiaCoeff`,
  `threeLinkInertiaMatrix`, `threeLinkCoriolisMatrix`, `threeLinkGravityVec`, `threeLinkDrift`,
  `threeLinkDiff`, `threeLinkZBF`, `rbfKernelController`, `fessKernelController`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.11406`):

- Section 4.1 (`\label{step1 safe}`): `monotonicIntegralClassK`, `umnnClassK`.
- Section 6.2 & Appendix B.1 (`\label{appen_details}`): `eluActivation`, `icnnPotential`,
  `mlpClassK`, `maskedZeroEquilibriumControl`, `mlpZeroEquilibriumControl`.
- Section 6.1 & Appendix B.2 (`\label{experiment1}`): `doublePendulumDrift`,
  `doublePendulumDiff`, `doublePendulumZBF`.
- Section 6.1 & Appendix B.3 (`\label{experiment2}`): `kinematicBicycleDrift`,
  `kinematicBicycleDiff`, `kinematicBicycleZBF`.
- Section 6.2 & Appendix B.4 (`\label{experiment3}`): `fhnSingleDrift`, `coupledFHNDrift`,
  `coupledFHNVarianceDrift`, `coupledFHNLinearVarianceDrift`, `coupledFHNDiff`, `coupledFHNZBF`.
- Appendix B.5 (`\label{experiment 4}`): `threeLinkInertiaCoeff`, `threeLinkInertiaMatrix`,
  `threeLinkCoriolisMatrix`, `threeLinkGravityVec`, `threeLinkDrift`, `threeLinkDiff`,
  `threeLinkZBF`, `rbfKernelController`, `fessKernelController`.

## Formalization notes

`mlpClassK` follows Appendix B.1 (`main.tex:989`) verbatim by omitting `+ 1` inside `ELU`,
whereas Section 4.1 (`main.tex:434`) requires a strictly positive integrand (`umnnClassK`).
Section 6.2 & Appendix B.4 (`main.tex:646, 1233, 1245`) contain coupling/summation index typos
and distinguish the unshifted FHN oscillators (`coupledFHNDrift`) from the zero-equilibrium
synchronization variance systems (`coupledFHNVarianceDrift`, `coupledFHNLinearVarianceDrift`); see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_11406

noncomputable section

open MeasureTheory Set Finset
open scoped Topology Matrix RealInnerProductSpace

/-! ### 1. Canonical neural network structures (`Appendix B.1`) -/

section NeuralArchitectures

/-- Exponential Linear Unit activation `ELU(s) = s` for `0 ≤ s` and `exp(s) - 1` for `s < 0`. -/
def eluActivation (s : ℝ) : ℝ := if 0 ≤ s then s else Real.exp s - 1

theorem eluActivation_def (s : ℝ) : eluActivation s = if 0 ≤ s then s else Real.exp s - 1 := by
  rw [eluActivation]

@[simp]
theorem eluActivation_of_nonneg {s : ℝ} (hs : 0 ≤ s) : eluActivation s = s := by
  rw [eluActivation_def, ite_eq_left_iff]; intro h; exact absurd hs h

@[simp]
theorem eluActivation_of_neg {s : ℝ} (hs : s < 0) : eluActivation s = Real.exp s - 1 := by
  rw [eluActivation_def, ite_eq_right_iff]; intro h; exact absurd hs (not_lt_of_ge h)

/-- Evaluation of `eluActivation` at `0`. -/
theorem eluActivation_zero : eluActivation 0 = 0 := eluActivation_of_nonneg le_rfl

/-- Positive-definite input-convex neural potential
`V(x) = σ(p(x) - p(0)) + ε ‖x‖²` realized on a canonical `Optimization.Ficnn d 1 width`. -/
def icnnPotential {k d : ℕ} {width : Fin (k + 1) → ℕ}
    (σ : ℝ → ℝ) (ε : ℝ) (net : Optimization.Ficnn d 1 width)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  σ (net.evalScalar σ x.ofLp - net.evalScalar σ 0) + ε * ‖x‖ ^ 2

theorem icnnPotential_def {k d : ℕ} {width : Fin (k + 1) → ℕ}
    (σ : ℝ → ℝ) (ε : ℝ) (net : Optimization.Ficnn d 1 width) :
    icnnPotential σ ε net =
      fun x ↦ σ (net.evalScalar σ x.ofLp - net.evalScalar σ 0) + ε * ‖x‖ ^ 2 := by
  ext x; rw [icnnPotential]

@[simp, grind =]
theorem icnnPotential_apply {k d : ℕ} {width : Fin (k + 1) → ℕ}
    (σ : ℝ → ℝ) (ε : ℝ) (net : Optimization.Ficnn d 1 width)
    (x : EuclideanSpace ℝ (Fin d)) :
    icnnPotential σ ε net x =
      σ (net.evalScalar σ x.ofLp - net.evalScalar σ 0) + ε * ‖x‖ ^ 2 := by
  rw [icnnPotential]

/-- Integral monotonic class-`K` candidate `α(x) = ∫₀ˣ q(s) ds` associated with integrand `q`. -/
def monotonicIntegralClassK (q : ℝ → ℝ) (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, q s

theorem monotonicIntegralClassK_def (q : ℝ → ℝ) :
    monotonicIntegralClassK q = fun x ↦ ∫ s in (0 : ℝ)..x, q s := by
  ext x; rw [monotonicIntegralClassK]

@[simp, grind =]
theorem monotonicIntegralClassK_apply (q : ℝ → ℝ) (x : ℝ) :
    monotonicIntegralClassK q x = ∫ s in (0 : ℝ)..x, q s := by
  rw [monotonicIntegralClassK]

/-- Multilayer perceptron integral class-`K` architecture integrating
`s ↦ ELU(A.realize θ (s) 0)` on canonical `TauCeti.Neuromanifold.MLPSpec`. -/
def mlpClassK (L : ℕ) (A : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1))
    (hIn : A.width 0 = 1) (hOut : A.width (Fin.last (L + 1)) = 1)
    (θ : A.Parameters) (x : ℝ) : ℝ :=
  monotonicIntegralClassK
    (fun s ↦ eluActivation (A.realize θ (![s] ∘ Fin.cast hIn) (Fin.cast hOut.symm 0))) x

theorem mlpClassK_def (L : ℕ) (A : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1))
    (hIn : A.width 0 = 1) (hOut : A.width (Fin.last (L + 1)) = 1) (θ : A.Parameters) :
    mlpClassK L A hIn hOut θ =
      monotonicIntegralClassK
        (fun s ↦ eluActivation (A.realize θ (![s] ∘ Fin.cast hIn) (Fin.cast hOut.symm 0))) := by
  ext x; rw [mlpClassK]

@[simp, grind =]
theorem mlpClassK_apply (L : ℕ) (A : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1))
    (hIn : A.width 0 = 1) (hOut : A.width (Fin.last (L + 1)) = 1)
    (θ : A.Parameters) (x : ℝ) :
    mlpClassK L A hIn hOut θ x =
      monotonicIntegralClassK
        (fun s ↦ eluActivation (A.realize θ (![s] ∘ Fin.cast hIn) (Fin.cast hOut.symm 0))) x := by
  rw [mlpClassK]

/-- Strictly positive-integrand unconstrained monotonic neural network class-`K` architecture
integrating `s ↦ ELU(A.realize θ (s) 0) + 1 > 0` on canonical `TauCeti.Neuromanifold.MLPSpec`. -/
def umnnClassK (L : ℕ) (A : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1))
    (hIn : A.width 0 = 1) (hOut : A.width (Fin.last (L + 1)) = 1)
    (θ : A.Parameters) (x : ℝ) : ℝ :=
  monotonicIntegralClassK
    (fun s ↦ eluActivation (A.realize θ (![s] ∘ Fin.cast hIn) (Fin.cast hOut.symm 0)) + 1) x

theorem umnnClassK_def (L : ℕ) (A : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1))
    (hIn : A.width 0 = 1) (hOut : A.width (Fin.last (L + 1)) = 1) (θ : A.Parameters) :
    umnnClassK L A hIn hOut θ =
      monotonicIntegralClassK
        (fun s ↦
          eluActivation (A.realize θ (![s] ∘ Fin.cast hIn) (Fin.cast hOut.symm 0)) + 1) := by
  ext x; rw [umnnClassK]

@[simp, grind =]
theorem umnnClassK_apply (L : ℕ) (A : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1))
    (hIn : A.width 0 = 1) (hOut : A.width (Fin.last (L + 1)) = 1)
    (θ : A.Parameters) (x : ℝ) :
    umnnClassK L A hIn hOut θ x =
      monotonicIntegralClassK
        (fun s ↦
          eluActivation (A.realize θ (![s] ∘ Fin.cast hIn) (Fin.cast hOut.symm 0)) + 1) x := by
  rw [umnnClassK]

/-- Coordinatewise zero-equilibrium masked controller `u(x)ᵢ = xᵢ * nn(x)ᵢ` (`diag(x) nn(x)`). -/
def maskedZeroEquilibriumControl {d : ℕ}
    (nn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ x i * nn x i

theorem maskedZeroEquilibriumControl_def {d : ℕ}
    (nn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    maskedZeroEquilibriumControl nn =
      fun x ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ x i * nn x i := by
  ext x i; rw [maskedZeroEquilibriumControl]

@[simp, grind =]
theorem maskedZeroEquilibriumControl_apply {d : ℕ}
    (nn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    maskedZeroEquilibriumControl nn x i = x i * nn x i := by
  rw [maskedZeroEquilibriumControl]; simp

/-- Multilayer perceptron zero-equilibrium controller `u(x) = diag(x) NN(x)` realized on
canonical `TauCeti.Neuromanifold.MLPSpec`. -/
def mlpZeroEquilibriumControl {d : ℕ} (L : ℕ)
    (A : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1))
    (hIn : A.width 0 = d) (hOut : A.width (Fin.last (L + 1)) = d)
    (θ : A.Parameters) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  maskedZeroEquilibriumControl
    (fun y ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
      A.realize θ (y.ofLp ∘ Fin.cast hIn) (Fin.cast hOut.symm i)) x

theorem mlpZeroEquilibriumControl_def {d : ℕ} (L : ℕ)
    (A : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1))
    (hIn : A.width 0 = d) (hOut : A.width (Fin.last (L + 1)) = d) (θ : A.Parameters) :
    mlpZeroEquilibriumControl L A hIn hOut θ =
      maskedZeroEquilibriumControl
        (fun y ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
          A.realize θ (y.ofLp ∘ Fin.cast hIn) (Fin.cast hOut.symm i)) := by
  ext x i; rw [mlpZeroEquilibriumControl]

@[simp, grind =]
theorem mlpZeroEquilibriumControl_apply {d : ℕ} (L : ℕ)
    (A : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1))
    (hIn : A.width 0 = d) (hOut : A.width (Fin.last (L + 1)) = d)
    (θ : A.Parameters) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    mlpZeroEquilibriumControl L A hIn hOut θ x i =
      x i * A.realize θ (x.ofLp ∘ Fin.cast hIn) (Fin.cast hOut.symm i) := by
  rw [mlpZeroEquilibriumControl]; simp

end NeuralArchitectures

/-! ### 2. Benchmark controlled stochastic dynamical systems (`Section 6 & Appendix B.2–B.5`) -/

section BenchmarkModels

/-- Uncontrolled drift of the shifted 4D stochastic double pendulum in coordinates
`(θ̃₁, z₁, θ̃₂, z₂)` centered at the upright equilibrium `(π, 0, π, 0)` (`θᵢ = θ̃ᵢ + π`),
with link masses `m₁, m₂`, link lengths `l₁, l₂`, and gravitational acceleration `gAcc`. -/
def doublePendulumDrift (m₁ m₂ l₁ l₂ gAcc : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  let θ₁ := x 0 + Real.pi
  let z₁ := x 1
  let θ₂ := x 2 + Real.pi
  let z₂ := x 3
  let denom1 := l₁ * (m₁ + m₂ * Real.sin (θ₁ - θ₂) ^ 2)
  let denom2 := l₂ * (m₁ + m₂ * Real.sin (θ₁ - θ₂) ^ 2)
  let dz₁ := (m₂ * gAcc * Real.sin θ₂ * Real.cos (θ₁ - θ₂) -
      m₂ * Real.sin (θ₁ - θ₂) * (l₁ * z₁ ^ 2 * Real.cos (θ₁ - θ₂) + l₂ * z₂ ^ 2) -
      (m₁ + m₂) * gAcc * Real.sin θ₁) / denom1
  let dz₂ := ((m₁ + m₂) * (l₁ * z₁ ^ 2 * Real.sin (θ₁ - θ₂) - gAcc * Real.sin θ₂ +
      gAcc * Real.sin θ₁ * Real.cos (θ₁ - θ₂)) +
      m₂ * l₂ * z₂ ^ 2 * Real.sin (θ₁ - θ₂) * Real.cos (θ₁ - θ₂)) / denom2
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![z₁, dz₁, z₂, dz₂]

theorem doublePendulumDrift_def (m₁ m₂ l₁ l₂ gAcc : ℝ) :
    doublePendulumDrift m₁ m₂ l₁ l₂ gAcc = fun x : EuclideanSpace ℝ (Fin 4) ↦
      let θ₁ := x 0 + Real.pi
      let z₁ := x 1
      let θ₂ := x 2 + Real.pi
      let z₂ := x 3
      let denom1 := l₁ * (m₁ + m₂ * Real.sin (θ₁ - θ₂) ^ 2)
      let denom2 := l₂ * (m₁ + m₂ * Real.sin (θ₁ - θ₂) ^ 2)
      let dz₁ := (m₂ * gAcc * Real.sin θ₂ * Real.cos (θ₁ - θ₂) -
          m₂ * Real.sin (θ₁ - θ₂) * (l₁ * z₁ ^ 2 * Real.cos (θ₁ - θ₂) + l₂ * z₂ ^ 2) -
          (m₁ + m₂) * gAcc * Real.sin θ₁) / denom1
      let dz₂ := ((m₁ + m₂) * (l₁ * z₁ ^ 2 * Real.sin (θ₁ - θ₂) - gAcc * Real.sin θ₂ +
          gAcc * Real.sin θ₁ * Real.cos (θ₁ - θ₂)) +
          m₂ * l₂ * z₂ ^ 2 * Real.sin (θ₁ - θ₂) * Real.cos (θ₁ - θ₂)) / denom2
      (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![z₁, dz₁, z₂, dz₂] := by
  ext x i; rw [doublePendulumDrift]

@[simp, grind =]
theorem doublePendulumDrift_apply (m₁ m₂ l₁ l₂ gAcc : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    doublePendulumDrift m₁ m₂ l₁ l₂ gAcc x i =
      (![x 1,
        (m₂ * gAcc * Real.sin (x 2 + Real.pi) * Real.cos ((x 0 + Real.pi) - (x 2 + Real.pi)) -
          m₂ * Real.sin ((x 0 + Real.pi) - (x 2 + Real.pi)) *
            (l₁ * x 1 ^ 2 * Real.cos ((x 0 + Real.pi) - (x 2 + Real.pi)) + l₂ * x 3 ^ 2) -
          (m₁ + m₂) * gAcc * Real.sin (x 0 + Real.pi)) /
          (l₁ * (m₁ + m₂ * Real.sin ((x 0 + Real.pi) - (x 2 + Real.pi)) ^ 2)),
        x 3,
        ((m₁ + m₂) * (l₁ * x 1 ^ 2 * Real.sin ((x 0 + Real.pi) - (x 2 + Real.pi)) -
            gAcc * Real.sin (x 2 + Real.pi) +
            gAcc * Real.sin (x 0 + Real.pi) * Real.cos ((x 0 + Real.pi) - (x 2 + Real.pi))) +
          m₂ * l₂ * x 3 ^ 2 * Real.sin ((x 0 + Real.pi) - (x 2 + Real.pi)) *
            Real.cos ((x 0 + Real.pi) - (x 2 + Real.pi))) /
          (l₂ * (m₁ + m₂ * Real.sin ((x 0 + Real.pi) - (x 2 + Real.pi)) ^ 2))] : Fin 4 → ℝ) i := by
  rw [doublePendulumDrift]; simp

/-- Multiplicative angular diffusion `(0, sin(x₀ + π), 0, sin(x₂ + π))ᵀ` of the shifted 4D
double pendulum. -/
def doublePendulumDiff (x : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦
    (![0, Real.sin (x 0 + Real.pi), 0, Real.sin (x 2 + Real.pi)] : Fin 4 → ℝ) i

theorem doublePendulumDiff_def :
    doublePendulumDiff = fun x : EuclideanSpace ℝ (Fin 4) ↦
      Matrix.of fun i (_ : Fin 1) ↦
        (![0, Real.sin (x 0 + Real.pi), 0, Real.sin (x 2 + Real.pi)] : Fin 4 → ℝ) i := by
  ext x i j; rw [doublePendulumDiff]

@[simp, grind =]
theorem doublePendulumDiff_apply (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) (j : Fin 1) :
    doublePendulumDiff x i j =
      (![0, Real.sin (x 0 + Real.pi), 0, Real.sin (x 2 + Real.pi)] : Fin 4 → ℝ) i := by
  rw [doublePendulumDiff, Matrix.of_apply]

/-- Zeroing barrier function `h(x) = 1 / 2 - sin(x₀)` of the shifted inverted double pendulum. -/
def doublePendulumZBF (x : EuclideanSpace ℝ (Fin 4)) : ℝ := 1 / 2 - Real.sin (x 0)

theorem doublePendulumZBF_def :
    doublePendulumZBF = fun x : EuclideanSpace ℝ (Fin 4) ↦ 1 / 2 - Real.sin (x 0) := by
  ext x; rw [doublePendulumZBF]

@[simp, grind =]
theorem doublePendulumZBF_apply (x : EuclideanSpace ℝ (Fin 4)) :
    doublePendulumZBF x = 1 / 2 - Real.sin (x 0) := by rw [doublePendulumZBF]

/-- Uncontrolled drift `(v cos θ, v sin θ, v, x² + y²)` of the 4D planar kinematic bicycle. -/
def kinematicBicycleDrift (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm
    ![x 3 * Real.cos (x 2), x 3 * Real.sin (x 2), x 3, x 0 ^ 2 + x 1 ^ 2]

theorem kinematicBicycleDrift_def :
    kinematicBicycleDrift = fun x : EuclideanSpace ℝ (Fin 4) ↦
      (WithLp.equiv 2 (Fin 4 → ℝ)).symm
        ![x 3 * Real.cos (x 2), x 3 * Real.sin (x 2), x 3, x 0 ^ 2 + x 1 ^ 2] := by
  ext x i; rw [kinematicBicycleDrift]

@[simp, grind =]
theorem kinematicBicycleDrift_apply (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    kinematicBicycleDrift x i =
      (![x 3 * Real.cos (x 2), x 3 * Real.sin (x 2), x 3, x 0 ^ 2 + x 1 ^ 2] : Fin 4 → ℝ) i := by
  rw [kinematicBicycleDrift]; simp

/-- Multiplicative position diffusion `(x₀, x₁, 0, 0)ᵀ` of the 4D planar kinematic bicycle. -/
def kinematicBicycleDiff (x : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ (![x 0, x 1, 0, 0] : Fin 4 → ℝ) i

theorem kinematicBicycleDiff_def :
    kinematicBicycleDiff = fun x : EuclideanSpace ℝ (Fin 4) ↦
      Matrix.of fun i (_ : Fin 1) ↦ (![x 0, x 1, 0, 0] : Fin 4 → ℝ) i := by
  ext x i j; rw [kinematicBicycleDiff]

@[simp, grind =]
theorem kinematicBicycleDiff_apply (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) (j : Fin 1) :
    kinematicBicycleDiff x i j = (![x 0, x 1, 0, 0] : Fin 4 → ℝ) i := by
  rw [kinematicBicycleDiff, Matrix.of_apply]

/-- Circular wall zeroing barrier function `h(x, y, θ, v) = 4 - (x² + y²)` of radius `2`. -/
def kinematicBicycleZBF (x : EuclideanSpace ℝ (Fin 4)) : ℝ := 4 - (x 0 ^ 2 + x 1 ^ 2)

theorem kinematicBicycleZBF_def :
    kinematicBicycleZBF = fun x : EuclideanSpace ℝ (Fin 4) ↦ 4 - (x 0 ^ 2 + x 1 ^ 2) := by
  ext x; rw [kinematicBicycleZBF]

@[simp, grind =]
theorem kinematicBicycleZBF_apply (x : EuclideanSpace ℝ (Fin 4)) :
    kinematicBicycleZBF x = 4 - (x 0 ^ 2 + x 1 ^ 2) := by rw [kinematicBicycleZBF]

/-- Single-oscillator FitzHugh–Nagumo drift `(v - v³/3 - w + 1, (1/10)(v + 7/10 - 4w/5))`. -/
def fhnSingleDrift (v w : ℝ) : ℝ × ℝ :=
  (v - v ^ 3 / 3 - w + 1, (1 / 10 : ℝ) * (v + (7 / 10 : ℝ) - (4 / 5 : ℝ) * w))

theorem fhnSingleDrift_def (v w : ℝ) :
    fhnSingleDrift v w =
      (v - v ^ 3 / 3 - w + 1, (1 / 10 : ℝ) * (v + (7 / 10 : ℝ) - (4 / 5 : ℝ) * w)) := by
  rw [fhnSingleDrift]

@[simp, grind =]
theorem fhnSingleDrift_fst (v w : ℝ) :
    (fhnSingleDrift v w).1 = v - v ^ 3 / 3 - w + 1 := by rw [fhnSingleDrift]

@[simp, grind =]
theorem fhnSingleDrift_snd (v w : ℝ) :
    (fhnSingleDrift v w).2 = (1 / 10 : ℝ) * (v + (7 / 10 : ℝ) - (4 / 5 : ℝ) * w) := by
  rw [fhnSingleDrift]

/-- Coupled `n`-oscillator FitzHugh–Nagumo drift in stacked state `(v₁, …, vₙ, w₁, …, wₙ)`. -/
def coupledFHNDrift (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n))) :
    EuclideanSpace ℝ (Fin (2 * n)) :=
  (WithLp.equiv 2 (Fin (2 * n) → ℝ)).symm fun idx ↦
    if h : idx.1 < n then (fhnSingleDrift (x idx) (x ⟨idx.1 + n, by omega⟩)).1
    else (fhnSingleDrift (x ⟨idx.1 - n, by omega⟩) (x idx)).2

theorem coupledFHNDrift_def (n : ℕ) :
    coupledFHNDrift n = fun x : EuclideanSpace ℝ (Fin (2 * n)) ↦
      (WithLp.equiv 2 (Fin (2 * n) → ℝ)).symm fun idx ↦
        if h : idx.1 < n then (fhnSingleDrift (x idx) (x ⟨idx.1 + n, by omega⟩)).1
        else (fhnSingleDrift (x ⟨idx.1 - n, by omega⟩) (x idx)).2 := by
  ext x idx; rw [coupledFHNDrift]

@[simp, grind =]
theorem coupledFHNDrift_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n))) (idx : Fin (2 * n)) :
    coupledFHNDrift n x idx =
      if h : idx.1 < n then (fhnSingleDrift (x idx) (x ⟨idx.1 + n, by omega⟩)).1
      else (fhnSingleDrift (x ⟨idx.1 - n, by omega⟩) (x idx)).2 := by
  rw [coupledFHNDrift]; simp

/-- Shifted synchronization variance drift relative to a reference trajectory state `(vRef, wRef)`
on the synchronization manifold, centering variance `δ = x - 1 ⊗ (vRef, wRef)` at `δ = 0`. -/
def coupledFHNVarianceDrift (n : ℕ) (vRef wRef : ℝ)
    (δ : EuclideanSpace ℝ (Fin (2 * n))) : EuclideanSpace ℝ (Fin (2 * n)) :=
  (WithLp.equiv 2 (Fin (2 * n) → ℝ)).symm fun idx ↦
    if h : idx.1 < n then
      (fhnSingleDrift (δ idx + vRef) (δ ⟨idx.1 + n, by omega⟩ + wRef)).1 -
        (fhnSingleDrift vRef wRef).1
    else
      (fhnSingleDrift (δ ⟨idx.1 - n, by omega⟩ + vRef) (δ idx + wRef)).2 -
        (fhnSingleDrift vRef wRef).2

theorem coupledFHNVarianceDrift_def (n : ℕ) (vRef wRef : ℝ) :
    coupledFHNVarianceDrift n vRef wRef = fun δ : EuclideanSpace ℝ (Fin (2 * n)) ↦
      (WithLp.equiv 2 (Fin (2 * n) → ℝ)).symm fun idx ↦
        if h : idx.1 < n then
          (fhnSingleDrift (δ idx + vRef) (δ ⟨idx.1 + n, by omega⟩ + wRef)).1 -
            (fhnSingleDrift vRef wRef).1
        else
          (fhnSingleDrift (δ ⟨idx.1 - n, by omega⟩ + vRef) (δ idx + wRef)).2 -
            (fhnSingleDrift vRef wRef).2 := by
  ext δ idx; rw [coupledFHNVarianceDrift]

@[simp, grind =]
theorem coupledFHNVarianceDrift_apply (n : ℕ) (vRef wRef : ℝ)
    (δ : EuclideanSpace ℝ (Fin (2 * n))) (idx : Fin (2 * n)) :
    coupledFHNVarianceDrift n vRef wRef δ idx =
      if h : idx.1 < n then
        (fhnSingleDrift (δ idx + vRef) (δ ⟨idx.1 + n, by omega⟩ + wRef)).1 -
          (fhnSingleDrift vRef wRef).1
      else
        (fhnSingleDrift (δ ⟨idx.1 - n, by omega⟩ + vRef) (δ idx + wRef)).2 -
          (fhnSingleDrift vRef wRef).2 := by
  rw [coupledFHNVarianceDrift]; simp

/-- Linearized synchronization variance drift `(I ⊗ ∇f(vRef, wRef)) δ` around reference membrane
potential `vRef` (`Appendix B.4`). -/
def coupledFHNLinearVarianceDrift (n : ℕ) (vRef : ℝ)
    (δ : EuclideanSpace ℝ (Fin (2 * n))) : EuclideanSpace ℝ (Fin (2 * n)) :=
  (WithLp.equiv 2 (Fin (2 * n) → ℝ)).symm fun idx ↦
    if h : idx.1 < n then (1 - vRef ^ 2) * δ idx - δ ⟨idx.1 + n, by omega⟩
    else (1 / 10 : ℝ) * (δ ⟨idx.1 - n, by omega⟩ - (4 / 5 : ℝ) * δ idx)

theorem coupledFHNLinearVarianceDrift_def (n : ℕ) (vRef : ℝ) :
    coupledFHNLinearVarianceDrift n vRef = fun δ : EuclideanSpace ℝ (Fin (2 * n)) ↦
      (WithLp.equiv 2 (Fin (2 * n) → ℝ)).symm fun idx ↦
        if h : idx.1 < n then (1 - vRef ^ 2) * δ idx - δ ⟨idx.1 + n, by omega⟩
        else (1 / 10 : ℝ) * (δ ⟨idx.1 - n, by omega⟩ - (4 / 5 : ℝ) * δ idx) := by
  ext δ idx; rw [coupledFHNLinearVarianceDrift]

@[simp, grind =]
theorem coupledFHNLinearVarianceDrift_apply (n : ℕ) (vRef : ℝ)
    (δ : EuclideanSpace ℝ (Fin (2 * n))) (idx : Fin (2 * n)) :
    coupledFHNLinearVarianceDrift n vRef δ idx =
      if h : idx.1 < n then (1 - vRef ^ 2) * δ idx - δ ⟨idx.1 + n, by omega⟩
      else (1 / 10 : ℝ) * (δ ⟨idx.1 - n, by omega⟩ - (4 / 5 : ℝ) * δ idx) := by
  rw [coupledFHNLinearVarianceDrift]; simp

/-- Coupled `n`-oscillator FitzHugh–Nagumo network diffusion `((1 / 3) ∑ⱼ Lᵢⱼ vⱼ, 0)ᵀ`. -/
def coupledFHNDiff (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * n))) : Matrix (Fin (2 * n)) (Fin 1) ℝ :=
  Matrix.of fun idx _ ↦
    if h : idx.1 < n then (1 / 3 : ℝ) * ∑ j : Fin n, L ⟨idx.1, h⟩ j * x ⟨j.1, by omega⟩ else 0

theorem coupledFHNDiff_def (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ) :
    coupledFHNDiff n L = fun x : EuclideanSpace ℝ (Fin (2 * n)) ↦
      Matrix.of fun idx (_ : Fin 1) ↦
        if h : idx.1 < n then (1 / 3 : ℝ) * ∑ j : Fin n, L ⟨idx.1, h⟩ j * x ⟨j.1, by omega⟩
        else 0 := by
  ext x idx k; rw [coupledFHNDiff]

@[simp, grind =]
theorem coupledFHNDiff_apply (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * n))) (idx : Fin (2 * n)) (k : Fin 1) :
    coupledFHNDiff n L x idx k =
      if h : idx.1 < n then (1 / 3 : ℝ) * ∑ j : Fin n, L ⟨idx.1, h⟩ j * x ⟨j.1, by omega⟩
      else 0 := by
  rw [coupledFHNDiff, Matrix.of_apply]

/-- Coupled FitzHugh–Nagumo synchronization barrier `h(δ) = 25 - maxᵢ δᵢ²` for `n ≥ 1`. -/
def coupledFHNZBF (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin (2 * n))) : ℝ :=
  25 - Finset.univ.sup' ⟨⟨0, Nat.mul_pos (by decide) (NeZero.pos n)⟩, Finset.mem_univ _⟩
    fun idx : Fin (2 * n) ↦ (x idx) ^ 2

theorem coupledFHNZBF_def (n : ℕ) [NeZero n] :
    coupledFHNZBF n = fun x : EuclideanSpace ℝ (Fin (2 * n)) ↦
      25 - Finset.univ.sup' ⟨⟨0, Nat.mul_pos (by decide) (NeZero.pos n)⟩, Finset.mem_univ _⟩
        fun idx : Fin (2 * n) ↦ (x idx) ^ 2 := by
  ext x; rw [coupledFHNZBF]

@[simp, grind =]
theorem coupledFHNZBF_apply (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin (2 * n))) :
    coupledFHNZBF n x =
      25 - Finset.univ.sup' ⟨⟨0, Nat.mul_pos (by decide) (NeZero.pos n)⟩, Finset.mem_univ _⟩
        fun idx : Fin (2 * n) ↦ (x idx) ^ 2 := by
  rw [coupledFHNZBF]

/-- Inertial coupling coefficient `aᵢⱼ` of the unit-parameter 3-link planar pendulum:
`aᵢᵢ = 2 + #{k | i < k}` and `aᵢⱼ = 1 + #{k | max(i, j) < k}` for `i ≠ j`. -/
def threeLinkInertiaCoeff (i j : Fin 3) : ℝ :=
  if i = j then (2 : ℝ) + ((Finset.univ.filter (i < ·)).card : ℝ)
  else (1 : ℝ) + ((Finset.univ.filter (max i j < ·)).card : ℝ)

theorem threeLinkInertiaCoeff_def (i j : Fin 3) :
    threeLinkInertiaCoeff i j =
      if i = j then (2 : ℝ) + ((Finset.univ.filter (i < ·)).card : ℝ)
      else (1 : ℝ) + ((Finset.univ.filter (max i j < ·)).card : ℝ) := by
  rw [threeLinkInertiaCoeff]

/-- Mass matrix `M(θ)ᵢⱼ = aᵢⱼ cos(θⱼ - θᵢ)` of the unit-parameter 3-link planar pendulum. -/
def threeLinkInertiaMatrix (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ threeLinkInertiaCoeff i j * Real.cos (x j - x i)

theorem threeLinkInertiaMatrix_def (x : Fin 3 → ℝ) :
    threeLinkInertiaMatrix x =
      Matrix.of fun i j ↦ threeLinkInertiaCoeff i j * Real.cos (x j - x i) := by
  rw [threeLinkInertiaMatrix]

@[simp, grind =]
theorem threeLinkInertiaMatrix_apply (x : Fin 3 → ℝ) (i j : Fin 3) :
    threeLinkInertiaMatrix x i j = threeLinkInertiaCoeff i j * Real.cos (x j - x i) := by
  rw [threeLinkInertiaMatrix, Matrix.of_apply]

/-- Coriolis and centrifugal matrix `N(θ, ω)ᵢⱼ = -aᵢⱼ ωⱼ sin(θⱼ - θᵢ)` of the 3-link pendulum. -/
def threeLinkCoriolisMatrix (x y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ -threeLinkInertiaCoeff i j * y j * Real.sin (x j - x i)

theorem threeLinkCoriolisMatrix_def (x y : Fin 3 → ℝ) :
    threeLinkCoriolisMatrix x y =
      Matrix.of fun i j ↦ -threeLinkInertiaCoeff i j * y j * Real.sin (x j - x i) := by
  rw [threeLinkCoriolisMatrix]

@[simp, grind =]
theorem threeLinkCoriolisMatrix_apply (x y : Fin 3 → ℝ) (i j : Fin 3) :
    threeLinkCoriolisMatrix x y i j =
      -threeLinkInertiaCoeff i j * y j * Real.sin (x j - x i) := by
  rw [threeLinkCoriolisMatrix, Matrix.of_apply]

/-- Gravitational torque vector `Q(θ)ᵢ = -bᵢ sin(θᵢ)` with `bᵢ = 1 + #{k | i < k}` (`3, 2, 1`). -/
def threeLinkGravityVec (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  -((1 : ℝ) + ((Finset.univ.filter (i < ·)).card : ℝ)) * Real.sin (x i)

theorem threeLinkGravityVec_def (x : Fin 3 → ℝ) :
    threeLinkGravityVec x = fun i : Fin 3 ↦
      -((1 : ℝ) + ((Finset.univ.filter (i < ·)).card : ℝ)) * Real.sin (x i) := by
  ext i; rw [threeLinkGravityVec]

@[simp, grind =]
theorem threeLinkGravityVec_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    threeLinkGravityVec x i =
      -((1 : ℝ) + ((Finset.univ.filter (i < ·)).card : ℝ)) * Real.sin (x i) := by
  rw [threeLinkGravityVec]

/-- Uncontrolled 6D drift of the 3-link planar pendulum in shifted upright coordinates
`(θ̃₁, θ̃₂, θ̃₃, ω₁, ω₂, ω₃)` (`θᵢ = θ̃ᵢ + π`). -/
def threeLinkDrift (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  let th : Fin 3 → ℝ := fun i ↦ x ⟨i.1, by omega⟩ + Real.pi
  let om : Fin 3 → ℝ := fun i ↦ x ⟨i.1 + 3, by omega⟩
  let acc := (threeLinkInertiaMatrix th)⁻¹ *ᵥ
    (-(threeLinkCoriolisMatrix th om *ᵥ om) - threeLinkGravityVec th)
  (WithLp.equiv 2 (Fin 6 → ℝ)).symm fun idx ↦
    if h : idx.1 < 3 then om ⟨idx.1, h⟩ else acc ⟨idx.1 - 3, by omega⟩

theorem threeLinkDrift_def :
    threeLinkDrift = fun x : EuclideanSpace ℝ (Fin 6) ↦
      let th : Fin 3 → ℝ := fun i ↦ x ⟨i.1, by omega⟩ + Real.pi
      let om : Fin 3 → ℝ := fun i ↦ x ⟨i.1 + 3, by omega⟩
      let acc := (threeLinkInertiaMatrix th)⁻¹ *ᵥ
        (-(threeLinkCoriolisMatrix th om *ᵥ om) - threeLinkGravityVec th)
      (WithLp.equiv 2 (Fin 6 → ℝ)).symm fun idx ↦
        if h : idx.1 < 3 then om ⟨idx.1, h⟩ else acc ⟨idx.1 - 3, by omega⟩ := by
  ext x idx; rw [threeLinkDrift]

@[simp, grind =]
theorem threeLinkDrift_apply (x : EuclideanSpace ℝ (Fin 6)) (idx : Fin 6) :
    threeLinkDrift x idx =
      let th : Fin 3 → ℝ := fun i ↦ x ⟨i.1, by omega⟩ + Real.pi
      let om : Fin 3 → ℝ := fun i ↦ x ⟨i.1 + 3, by omega⟩
      let acc := (threeLinkInertiaMatrix th)⁻¹ *ᵥ
        (-(threeLinkCoriolisMatrix th om *ᵥ om) - threeLinkGravityVec th)
      if h : idx.1 < 3 then om ⟨idx.1, h⟩ else acc ⟨idx.1 - 3, by omega⟩ := by
  rw [threeLinkDrift]; simp

/-- Multiplicative angular diffusion `(0, 0, 0, sin(θ̃₁ + π), sin(θ̃₂ + π), sin(θ̃₃ + π))ᵀ` of
the shifted 6D three-link planar pendulum. -/
def threeLinkDiff (x : EuclideanSpace ℝ (Fin 6)) : Matrix (Fin 6) (Fin 1) ℝ :=
  Matrix.of fun idx _ ↦
    if h : idx.1 < 3 then 0 else Real.sin (x ⟨idx.1 - 3, by omega⟩ + Real.pi)

theorem threeLinkDiff_def :
    threeLinkDiff = fun x : EuclideanSpace ℝ (Fin 6) ↦
      Matrix.of fun idx (_ : Fin 1) ↦
        if h : idx.1 < 3 then 0 else Real.sin (x ⟨idx.1 - 3, by omega⟩ + Real.pi) := by
  ext x idx k; rw [threeLinkDiff]

@[simp, grind =]
theorem threeLinkDiff_apply (x : EuclideanSpace ℝ (Fin 6)) (idx : Fin 6) (k : Fin 1) :
    threeLinkDiff x idx k =
      if h : idx.1 < 3 then 0 else Real.sin (x ⟨idx.1 - 3, by omega⟩ + Real.pi) := by
  rw [threeLinkDiff, Matrix.of_apply]

/-- Zeroing barrier function `h(x) = 1 / 2 - sin(x₀)` of the shifted 6D three-link pendulum. -/
def threeLinkZBF (x : EuclideanSpace ℝ (Fin 6)) : ℝ := 1 / 2 - Real.sin (x 0)

theorem threeLinkZBF_def :
    threeLinkZBF = fun x : EuclideanSpace ℝ (Fin 6) ↦ 1 / 2 - Real.sin (x 0) := by
  ext x; rw [threeLinkZBF]

@[simp, grind =]
theorem threeLinkZBF_apply (x : EuclideanSpace ℝ (Fin 6)) :
    threeLinkZBF x = 1 / 2 - Real.sin (x 0) := by rw [threeLinkZBF]

/-- Empirical rectified-flow Gaussian RBF kernel controller over `N × M` endpoint pairs with
bandwidth `hBW`. -/
def rbfKernelController {d N M : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hBW : ℝ)
    (z0Samples : Fin N → EuclideanSpace ℝ (Fin d))
    (z1Samples : Fin M → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  let kernel (a b : EuclideanSpace ℝ (Fin d)) : ℝ := Real.exp (-‖a - b‖ ^ 2 / hBW)
  let interp (z0 z1 : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
    (1 - t) • z0 + t • z1
  let denom : ℝ := ∑ a : Fin N, ∑ b : Fin M, kernel (interp (z0Samples a) (z1Samples b)) z
  (∑ a : Fin N, ∑ b : Fin M,
    ((kernel (interp (z0Samples a) (z1Samples b)) z / denom) / (1 - t)) • (z1Samples b - z)) - f z

theorem rbfKernelController_def {d N M : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hBW : ℝ)
    (z0Samples : Fin N → EuclideanSpace ℝ (Fin d))
    (z1Samples : Fin M → EuclideanSpace ℝ (Fin d)) :
    rbfKernelController f hBW z0Samples z1Samples = fun z t ↦
      let kernel (a b : EuclideanSpace ℝ (Fin d)) : ℝ := Real.exp (-‖a - b‖ ^ 2 / hBW)
      let interp (z0 z1 : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
        (1 - t) • z0 + t • z1
      let denom : ℝ := ∑ a : Fin N, ∑ b : Fin M, kernel (interp (z0Samples a) (z1Samples b)) z
      (∑ a : Fin N, ∑ b : Fin M,
        ((kernel (interp (z0Samples a) (z1Samples b)) z / denom) / (1 - t)) •
          (z1Samples b - z)) - f z := by
  ext z t i; rw [rbfKernelController]

@[simp, grind =]
theorem rbfKernelController_apply {d N M : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hBW : ℝ)
    (z0Samples : Fin N → EuclideanSpace ℝ (Fin d))
    (z1Samples : Fin M → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    rbfKernelController f hBW z0Samples z1Samples z t =
      let kernel (a b : EuclideanSpace ℝ (Fin d)) : ℝ := Real.exp (-‖a - b‖ ^ 2 / hBW)
      let interp (z0 z1 : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
        (1 - t) • z0 + t • z1
      let denom : ℝ := ∑ a : Fin N, ∑ b : Fin M, kernel (interp (z0Samples a) (z1Samples b)) z
      (∑ a : Fin N, ∑ b : Fin M,
        ((kernel (interp (z0Samples a) (z1Samples b)) z / denom) / (1 - t)) •
          (z1Samples b - z)) - f z := by
  rw [rbfKernelController]

/-- FESS+Kernel controller applying `fessncController` to `rbfKernelController`. -/
def fessKernelController {d r N M : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ → ℝ) (hBW : ℝ)
    (z0Samples : Fin N → EuclideanSpace ℝ (Fin d))
    (z1Samples : Fin M → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  fessncController f g V c h α (fun y ↦ rbfKernelController f hBW z0Samples z1Samples y t) z

theorem fessKernelController_def {d r N M : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ → ℝ) (hBW : ℝ)
    (z0Samples : Fin N → EuclideanSpace ℝ (Fin d))
    (z1Samples : Fin M → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    fessKernelController f g V c h α hBW z0Samples z1Samples t =
      fessncController f g V c h α
        (fun y ↦ rbfKernelController f hBW z0Samples z1Samples y t) := by
  ext z i; rw [fessKernelController]

@[simp, grind =]
theorem fessKernelController_apply {d r N M : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ → ℝ) (hBW : ℝ)
    (z0Samples : Fin N → EuclideanSpace ℝ (Fin d))
    (z1Samples : Fin M → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    fessKernelController f g V c h α hBW z0Samples z1Samples t z =
      fessncController f g V c h α
        (fun y ↦ rbfKernelController f hBW z0Samples z1Samples y t) z := by
  rw [fessKernelController]

end BenchmarkModels

end

end Papers.arxiv_2405_11406

end
