module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kayyunnapara Divya Joseph, P. A Dinesh,
   "Initial Boundary Value Problem For A Non-conservative System In Elastodynamics",
   arXiv:2408.08748, https://arxiv.org/abs/2408.08748, DOI:
   https://doi.org/10.1016/S0252-9602(18)30800-2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08748.Section3WeakSolution
public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Analysis.IntegralEquation.Volterra.SingularGronwall

/-!
# Section 3 (Part III-A): Core Definitions for Half-Line Robin Heat Kernels & Variational Iteration

Paper-local core definitions supporting the existence and vanishing-viscosity convergence of
parabolic/Hopf–Cole solutions `(u^ε, σ^ε)` (`\label{e3.1}`, Theorem 3.1,
`main.tex`, lines 662–688, 734–798):

1. `halfLineHeatKernel`, `halfLineHeatMode`, and `constRobinHeatKernel`: explicit half-line heat
   kernel and constant-coefficient Robin Green's function.
2. `constBoundaryMinAction`, `constCombinedAction`, `discreteActionStep`, `discreteActionIter`:
   piecewise-constant action functions and discrete dynamic programming operators for Varadhan
   bounds.
3. `initialHeatExtension`, `initialNeumannHeatSol`, `clampedHeatTimeKernel`, and
   `boundaryLayerPotential`: building blocks for the Abel–Volterra boundary layer construction of
   the general continuous-data Robin heat solution `w^ε`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_08748

open Set Filter Topology MeasureTheory ProbabilityTheory

/-! ### 1. Half-line heat kernel, heat modes, and constant-Robin Green's function -/

/-- Fundamental 1D Gaussian heat kernel `G_ε(x, t) = (4 π ε t)^{-1/2} exp(-x^2 / (4 ε t))`. -/
def halfLineHeatKernel (ε x t : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * ε * t))⁻¹ * Real.exp (-x ^ 2 / (4 * ε * t))

theorem halfLineHeatKernel_def (ε x t : ℝ) :
    halfLineHeatKernel ε x t =
      (Real.sqrt (4 * Real.pi * ε * t))⁻¹ * Real.exp (-x ^ 2 / (4 * ε * t)) := by
  rfl

theorem halfLineHeatKernel_pos {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (x : ℝ) :
    0 < halfLineHeatKernel ε x t := by
  unfold halfLineHeatKernel
  have hrad : 0 < 4 * Real.pi * ε * t := by positivity
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hrad)) (Real.exp_pos _)

theorem halfLineHeatKernel_nonneg {ε t : ℝ} (_hε : 0 ≤ ε) (_ht : 0 ≤ t) (x : ℝ) :
    0 ≤ halfLineHeatKernel ε x t := by
  unfold halfLineHeatKernel
  exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le

@[simp]
theorem halfLineHeatKernel_neg_x (ε x t : ℝ) :
    halfLineHeatKernel ε (-x) t = halfLineHeatKernel ε x t := by
  unfold halfLineHeatKernel
  rw [neg_sq]

/-- Exponential-Gaussian heat mode `E_ε(α, x, t) = exp(-(α x - α^2 t / 2) / (2 ε)) Q((α t - x) /
√(2 ε t))`. -/
def halfLineHeatMode (ε α x t : ℝ) : ℝ :=
  Real.exp (-(α * x - α ^ 2 * t / 2) / (2 * ε)) *
    gaussianQ ((α * t - x) / Real.sqrt (2 * ε * t))

theorem halfLineHeatMode_def (ε α x t : ℝ) :
    halfLineHeatMode ε α x t =
      Real.exp (-(α * x - α ^ 2 * t / 2) / (2 * ε)) *
        gaussianQ ((α * t - x) / Real.sqrt (2 * ε * t)) := by
  rfl

theorem halfLineHeatMode_pos (ε α x t : ℝ) :
    0 < halfLineHeatMode ε α x t := by
  unfold halfLineHeatMode
  exact mul_pos (Real.exp_pos _) (gaussianQ_pos _)

theorem halfLineHeatMode_nonneg (ε α x t : ℝ) :
    0 ≤ halfLineHeatMode ε α x t :=
  (halfLineHeatMode_pos ε α x t).le

/-- Exact half-line Green's function for `w_t = ε w_{xx}` with constant Robin boundary condition
`2 ε w_x(0, t) + β w(0, t) = 0`:
`R_ε^β(x, y, t) = G_ε(x - y, t) + G_ε(x + y, t) + (β / ε) E_ε(-β, -(x + y), t)`. -/
def constRobinHeatKernel (ε β x y t : ℝ) : ℝ :=
  halfLineHeatKernel ε (x - y) t + halfLineHeatKernel ε (x + y) t +
    (β / ε) * halfLineHeatMode ε (-β) (-(x + y)) t

theorem constRobinHeatKernel_def (ε β x y t : ℝ) :
    constRobinHeatKernel ε β x y t =
      halfLineHeatKernel ε (x - y) t + halfLineHeatKernel ε (x + y) t +
        (β / ε) * halfLineHeatMode ε (-β) (-(x + y)) t := by
  rfl

/-! ### 2. Constant-boundary action and discrete dynamic programming operator -/

/-- Closed-form minimum boundary action `B_β(x, y, t)` for constant boundary velocity `β` on
`[0, t]` (`x, y ≥ 0, t > 0`). -/
def constBoundaryMinAction (β x y t : ℝ) : ℝ :=
  if 0 < β ∧ x + y < β * t then β * (x + y) - β ^ 2 * t / 2
  else (x + y) ^ 2 / (2 * t)

theorem constBoundaryMinAction_def (β x y t : ℝ) :
    constBoundaryMinAction β x y t =
      if 0 < β ∧ x + y < β * t then β * (x + y) - β ^ 2 * t / 2
      else (x + y) ^ 2 / (2 * t) := by
  rfl

/-- Combined constant-boundary action `Q_β(x, y, t) = min (A(x, y, t), B_β(x, y, t))`. -/
def constCombinedAction (β x y t : ℝ) : ℝ :=
  min (interiorAction x y t) (constBoundaryMinAction β x y t)

theorem constCombinedAction_def (β x y t : ℝ) :
    constCombinedAction β x y t =
      min (interiorAction x y t) (constBoundaryMinAction β x y t) := by
  rfl

/-- One-step Lax–Oleinik / Bellman variational update with constant boundary parameter `β` over
step duration `Δt`. -/
def discreteActionStep (β Δt : ℝ) (U_prev : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf ((fun y : ℝ ↦ constCombinedAction β x y Δt + U_prev y) '' Ici 0)

theorem discreteActionStep_def (β Δt : ℝ) (U_prev : ℝ → ℝ) (x : ℝ) :
    discreteActionStep β Δt U_prev x =
      sInf ((fun y : ℝ ↦ constCombinedAction β x y Δt + U_prev y) '' Ici 0) := by
  rfl

/-- Multi-step Bellman iteration over `m` steps with constant boundary parameters `βSeq 0, ...,
βSeq (m - 1)` and step duration `Δt`. -/
def discreteActionIter (βSeq : ℕ → ℝ) (Δt : ℝ) (U₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => U₀
  | m + 1 => discreteActionStep (βSeq m) Δt (discreteActionIter βSeq Δt U₀ m)

@[simp]
theorem discreteActionIter_zero (βSeq : ℕ → ℝ) (Δt : ℝ) (U₀ : ℝ → ℝ) :
    discreteActionIter βSeq Δt U₀ 0 = U₀ := by
  rfl

@[simp]
theorem discreteActionIter_succ (βSeq : ℕ → ℝ) (Δt : ℝ) (U₀ : ℝ → ℝ) (m : ℕ) :
    discreteActionIter βSeq Δt U₀ (m + 1) =
      discreteActionStep (βSeq m) Δt (discreteActionIter βSeq Δt U₀ m) := by
  rfl

/-! ### 3. Initial Neumann heat solution and boundary layer potential -/

/-- Even-extended Hopf–Cole initial datum `φ^ε(|y|) = exp(-U_0(|y|) / (2 ε))`. -/
def initialHeatExtension (k : ℝ) (j : ℕ) (u₀ : ℝ → ℝ) (ε y : ℝ) : ℝ :=
  Real.exp (-initialPotential k j u₀ |y| / (2 * ε))

theorem initialHeatExtension_def (k : ℝ) (j : ℕ) (u₀ : ℝ → ℝ) (ε y : ℝ) :
    initialHeatExtension k j u₀ ε y = Real.exp (-initialPotential k j u₀ |y| / (2 * ε)) := by
  rfl

theorem initialHeatExtension_pos (k : ℝ) (j : ℕ) (u₀ : ℝ → ℝ) (ε y : ℝ) :
    0 < initialHeatExtension k j u₀ ε y :=
  Real.exp_pos _

@[simp]
theorem initialHeatExtension_neg (k : ℝ) (j : ℕ) (u₀ : ℝ → ℝ) (ε y : ℝ) :
    initialHeatExtension k j u₀ ε (-y) = initialHeatExtension k j u₀ ε y := by
  simp only [initialHeatExtension, abs_neg]

@[simp]
theorem initialHeatExtension_zero (k : ℝ) (j : ℕ) (u₀ : ℝ → ℝ) (ε : ℝ) :
    initialHeatExtension k j u₀ ε 0 = 1 := by
  simp [initialHeatExtension, initialPotential_def]

/-- Initial-data Neumann heat extension `(G_ε(·, t) * φ^ε_{even})(x)` solving `w_t = ε w_{xx}` on
`t > 0` with `∂_x w(0, t) = 0` and `w(x, 0) = φ^ε(|x|)`. -/
def initialNeumannHeatSol (k : ℝ) (j : ℕ) (u₀ : ℝ → ℝ) (ε x t : ℝ) : ℝ :=
  if t ≤ 0 then initialHeatExtension k j u₀ ε x
  else ∫ y : ℝ, halfLineHeatKernel ε (x - y) t * initialHeatExtension k j u₀ ε y

theorem initialNeumannHeatSol_def (k : ℝ) (j : ℕ) (u₀ : ℝ → ℝ) (ε x t : ℝ) :
    initialNeumannHeatSol k j u₀ ε x t =
      if t ≤ 0 then initialHeatExtension k j u₀ ε x
      else ∫ y : ℝ, halfLineHeatKernel ε (x - y) t * initialHeatExtension k j u₀ ε y := by
  rfl

theorem initialNeumannHeatSol_of_pos {k : ℝ} {j : ℕ} {u₀ : ℝ → ℝ} {ε x t : ℝ} (ht : 0 < t) :
    initialNeumannHeatSol k j u₀ ε x t =
      ∫ y : ℝ, halfLineHeatKernel ε (x - y) t * initialHeatExtension k j u₀ ε y := by
  simp [initialNeumannHeatSol, not_le.mpr ht]

theorem initialNeumannHeatSol_of_nonpos {k : ℝ} {j : ℕ} {u₀ : ℝ → ℝ} {ε x t : ℝ} (ht : t ≤ 0) :
    initialNeumannHeatSol k j u₀ ε x t = initialHeatExtension k j u₀ ε x := by
  simp [initialNeumannHeatSol, ht]

/-- Causal heat kernel `K_ε(x, r) = if 0 < r then G_ε(x, r) else 0`, smooth on `(0, ∞) × ℝ`. -/
def clampedHeatTimeKernel (ε x r : ℝ) : ℝ :=
  if 0 < r then halfLineHeatKernel ε x r else 0

theorem clampedHeatTimeKernel_def (ε x r : ℝ) :
    clampedHeatTimeKernel ε x r = if 0 < r then halfLineHeatKernel ε x r else 0 := by
  rfl

theorem clampedHeatTimeKernel_of_pos {ε x r : ℝ} (hr : 0 < r) :
    clampedHeatTimeKernel ε x r = halfLineHeatKernel ε x r := by
  simp [clampedHeatTimeKernel, hr]

theorem clampedHeatTimeKernel_of_nonpos {ε x r : ℝ} (hr : r ≤ 0) :
    clampedHeatTimeKernel ε x r = 0 := by
  simp [clampedHeatTimeKernel, not_lt.mpr hr]

theorem clampedHeatTimeKernel_nonneg {ε : ℝ} (hε : 0 ≤ ε) (x r : ℝ) :
    0 ≤ clampedHeatTimeKernel ε x r := by
  unfold clampedHeatTimeKernel
  split_ifs with hr
  · exact halfLineHeatKernel_nonneg hε hr.le x
  · exact le_rfl

/-- Single-layer boundary heat potential `∫_0^t K_ε(x, t - s) h(s) ds`. -/
def boundaryLayerPotential (ε : ℝ) (h : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, clampedHeatTimeKernel ε x (t - s) * h s

theorem boundaryLayerPotential_def (ε : ℝ) (h : ℝ → ℝ) (x t : ℝ) :
    boundaryLayerPotential ε h x t =
      ∫ s in (0 : ℝ)..t, clampedHeatTimeKernel ε x (t - s) * h s := by
  rfl

end Papers.arxiv_2408_08748
