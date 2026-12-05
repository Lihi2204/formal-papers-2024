module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minkai Xu, Jiaqi Han, Aaron Lou, Jean
   Kossaifi, Arvind Ramanathan, Kamyar Azizzadenesheli, Jure Leskovec, Stefano Ermon, Anima
   Anandkumar, "Equivariant Graph Neural Operator for Modeling 3D Dynamics", arXiv:2401.11037
   (v1), https://arxiv.org/abs/2401.11037v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11037.Defs
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.NonPolynomialUniversal
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Physical Dynamics Solution Operator and Universality of Fourier Neural Operators

This module formalizes the Newtonian multi-body physical dynamics ordinary differential equation,
its exact trajectory solution operator over temporal windows `[0, ΔT]`, continuous-time Fourier
neural operators parameterized by neural lifting/projection maps and spectral kernel integral
layers on `AddCircle T`, universal approximation of the physical dynamics solution operator on
compact sets of initial 3D geometric graph structures, continuous-time and discretized trajectory
training loss corollaries, and a concrete multi-body 3D harmonic interaction instantiation from
`arXiv:2401.11037v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_11037.PhaseVec`, `Papers.arxiv_2401_11037.PhaseGraphCarrier`,
  `Papers.arxiv_2401_11037.newtonianDrift`, `Papers.arxiv_2401_11037.dynamicsSolutionOp`:
  phase-space normed carriers, Newtonian drift vector field `(x, v) ↦ (v, -r(h, x) - γ • v)`, and
  exact ODE trajectory solution operator `F^†` preserving invariant node features `h`.
- `Papers.arxiv_2401_11037.dynamicsSolutionOp_zero`,
  `Papers.arxiv_2401_11037.hasDerivWithinAt_dynamicsSolutionOp_x`,
  `Papers.arxiv_2401_11037.hasDerivWithinAt_dynamicsSolutionOp_v`,
  `Papers.arxiv_2401_11037.eq_dynamicsSolutionOp_of_hasDerivWithinAt`,
  `Papers.arxiv_2401_11037.continuousOn_dynamicsSolutionOp_carrier`: initial condition,
  Newtonian equations of motion, Grönwall trajectory uniqueness, and joint continuity of `F^†`.
- `Papers.arxiv_2401_11037.FourierIntegralKernel`,
  `Papers.arxiv_2401_11037.fourierKernelEval`, `Papers.arxiv_2401_11037.FNOLayer`,
  `Papers.arxiv_2401_11037.FNOArch`, `Papers.arxiv_2401_11037.fnoEval`,
  `Papers.arxiv_2401_11037.fnoPredictGraph`: continuous-time Fourier integral operators
  `𝓕⁻¹(M_i · 𝓕 f)` on `AddCircle T`, `L`-layer Fourier neural operators
  `Q ∘ σ(W_L + K_L) ∘ ⋯ ∘ σ(W_1 + K_1) ∘ P`, and exact spectral reproduction on low-frequency
  trigonometric modes.
- `Papers.arxiv_2401_11037.exists_fno_approx_dynamicsSolutionOp`,
  `Papers.arxiv_2401_11037.exists_fno_trajectoryIntegralLoss_lt`,
  `Papers.arxiv_2401_11037.exists_fno_discretizedLoss_and_averageMSE_lt`,
  `Papers.arxiv_2401_11037.harmonicPairForce`,
  `Papers.arxiv_2401_11037.exists_fno_sigmoid_approx_harmonicPairDynamics`: universal
  approximation of `dynamicsSolutionOp` by `FNOArch`, integral and discretized training objective
  corollaries, and concrete 3D multi-body instantiation.

## Source correspondence

From `icml2024.tex` (`arXiv:2401.11037v1`):

- `\label{subsec:prelim-fno}`, `\label{eq:prelim-kernel}` (lines
  218--232): `FourierIntegralKernel`, `fourierKernelEval`, `FNOLayer`, `fnoLayerEval`,
  `fnoStackEval`, `FNOArch`, `fnoEval`.
- `\label{subsec:method-overview}`, `\label{eq:method-dynamics-ode}`
  (lines 240--266): `newtonianDrift`, `dynamicsSolutionOp`,
  `hasDerivWithinAt_dynamicsSolutionOp_x`, `hasDerivWithinAt_dynamicsSolutionOp_v`,
  `eq_dynamicsSolutionOp_of_hasDerivWithinAt`, `continuousOn_dynamicsSolutionOp_carrier`.
- `\label{subsec:method-train&sample}` (lines 339--349) and `\label{app:subsec:proof-universal}`,
  Proposition A.1 (lines 762--769): `exists_fno_approx_dynamicsSolutionOp`,
  `trajectoryIntegralLoss`, `exists_fno_trajectoryIntegralLoss_lt`,
  `discretizedTrajectoryLoss`, `exists_fno_discretizedLoss_and_averageMSE_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_11037

open Matrix BigOperators Set Filter Topology

private theorem continuous_sum_finset {ι X M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Phase-Space Carriers and Newtonian Physical Dynamics Solution Operator -/

/-- Normed phase-space directional state `(x, v) ∈ (ℝ³)^N × (ℝ³)^N` of an `N`-particle system. -/
abbrev PhaseVec (N : ℕ) := (Fin N → Vec3) × (Fin N → Vec3)

/-- Normed product carrier `(h, (x, v))` representing a full phase-space geometric graph state. -/
abbrev PhaseGraphCarrier (N k : ℕ) := (Fin N → Fin k → ℝ) × PhaseVec N

/-- Extract the coordinate-velocity pair `(G.x, G.v)` of a phase-space geometric graph `G`. -/
def PhaseGeomGraph.phaseVec {N k : ℕ} (G : PhaseGeomGraph N k) : PhaseVec N := (G.x, G.v)

theorem PhaseGeomGraph.phaseVec_def {N k : ℕ} (G : PhaseGeomGraph N k) :
    G.phaseVec = (G.x, G.v) := by rfl

@[simp] theorem PhaseGeomGraph.phaseVec_fst {N k : ℕ} (G : PhaseGeomGraph N k) :
    G.phaseVec.1 = G.x := by rfl

@[simp] theorem PhaseGeomGraph.phaseVec_snd {N k : ℕ} (G : PhaseGeomGraph N k) :
    G.phaseVec.2 = G.v := by rfl

/-- Embed a `PhaseGeomGraph N k` into the normed product space `PhaseGraphCarrier N k`. -/
def PhaseGeomGraph.toCarrier {N k : ℕ} (G : PhaseGeomGraph N k) : PhaseGraphCarrier N k :=
  (G.h, (G.x, G.v))

theorem PhaseGeomGraph.toCarrier_def {N k : ℕ} (G : PhaseGeomGraph N k) :
    G.toCarrier = (G.h, (G.x, G.v)) := by rfl

@[simp] theorem PhaseGeomGraph.toCarrier_fst {N k : ℕ} (G : PhaseGeomGraph N k) :
    G.toCarrier.1 = G.h := by rfl

@[simp] theorem PhaseGeomGraph.toCarrier_snd {N k : ℕ} (G : PhaseGeomGraph N k) :
    G.toCarrier.2 = G.phaseVec := by rfl

/-- Reconstruct a `PhaseGeomGraph N k` from `PhaseGraphCarrier N k`. -/
def PhaseGeomGraph.ofCarrier {N k : ℕ} (c : PhaseGraphCarrier N k) : PhaseGeomGraph N k :=
  ⟨c.1, c.2.1, c.2.2⟩

theorem PhaseGeomGraph.ofCarrier_def {N k : ℕ} (c : PhaseGraphCarrier N k) :
    PhaseGeomGraph.ofCarrier c = ⟨c.1, c.2.1, c.2.2⟩ := by rfl

@[simp] theorem PhaseGeomGraph.ofCarrier_h {N k : ℕ} (c : PhaseGraphCarrier N k) :
    (PhaseGeomGraph.ofCarrier c).h = c.1 := by rfl

@[simp] theorem PhaseGeomGraph.ofCarrier_phaseVec {N k : ℕ} (c : PhaseGraphCarrier N k) :
    (PhaseGeomGraph.ofCarrier c).phaseVec = c.2 := by rfl

@[simp] theorem PhaseGeomGraph.ofCarrier_toCarrier {N k : ℕ} (G : PhaseGeomGraph N k) :
    PhaseGeomGraph.ofCarrier G.toCarrier = G := by cases G; rfl

@[simp] theorem PhaseGeomGraph.toCarrier_ofCarrier {N k : ℕ} (c : PhaseGraphCarrier N k) :
    (PhaseGeomGraph.ofCarrier c).toCarrier = c := by rfl

/-- Newtonian phase-space drift vector field `(x, v) ↦ (v, -r(h, x) - γ • v)` with interaction
force `force`, friction weight `γ`, and time-invariant node features `h`. -/
noncomputable def newtonianDrift {N k : ℕ}
    (force : (Fin N → Fin k → ℝ) → (Fin N → Vec3) → (Fin N → Vec3))
    (γ : ℝ) (h : Fin N → Fin k → ℝ) (zv : PhaseVec N) : PhaseVec N :=
  (zv.2, -force h zv.1 - γ • zv.2)

theorem newtonianDrift_def {N k : ℕ}
    (force : (Fin N → Fin k → ℝ) → (Fin N → Vec3) → (Fin N → Vec3))
    (γ : ℝ) (h : Fin N → Fin k → ℝ) (zv : PhaseVec N) :
    newtonianDrift force γ h zv = (zv.2, -force h zv.1 - γ • zv.2) := by rfl

@[simp] theorem newtonianDrift_fst {N k : ℕ}
    (force : (Fin N → Fin k → ℝ) → (Fin N → Vec3) → (Fin N → Vec3))
    (γ : ℝ) (h : Fin N → Fin k → ℝ) (zv : PhaseVec N) :
    (newtonianDrift force γ h zv).1 = zv.2 := by rfl

@[simp] theorem newtonianDrift_snd {N k : ℕ}
    (force : (Fin N → Fin k → ℝ) → (Fin N → Vec3) → (Fin N → Vec3))
    (γ : ℝ) (h : Fin N → Fin k → ℝ) (zv : PhaseVec N) :
    (newtonianDrift force γ h zv).2 = -force h zv.1 - γ • zv.2 := by rfl

/-- Global Lipschitz estimate on `newtonianDrift` when `force h` is spatially `Lf`-Lipschitz. -/
theorem norm_newtonianDrift_sub_le {N k : ℕ}
    {force : (Fin N → Fin k → ℝ) → (Fin N → Vec3) → (Fin N → Vec3)}
    {γ Lf : ℝ} {h : Fin N → Fin k → ℝ} (hLf : 0 ≤ Lf)
    (hlip : ∀ x₁ x₂ : Fin N → Vec3, ‖force h x₁ - force h x₂‖ ≤ Lf * ‖x₁ - x₂‖)
    (zv₁ zv₂ : PhaseVec N) :
    ‖newtonianDrift force γ h zv₁ - newtonianDrift force γ h zv₂‖ ≤
      (1 + Lf + |γ|) * ‖zv₁ - zv₂‖ := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · calc ‖zv₁.2 - zv₂.2‖ ≤ 1 * ‖zv₁ - zv₂‖ := by simpa using norm_snd_le (zv₁ - zv₂)
      _ ≤ (1 + Lf + |γ|) * ‖zv₁ - zv₂‖ := by gcongr; linarith [abs_nonneg γ]
  · have hsub : (-force h zv₁.1 - γ • zv₁.2) - (-force h zv₂.1 - γ • zv₂.2) =
        -(force h zv₁.1 - force h zv₂.1) - γ • (zv₁.2 - zv₂.2) := by ext u a; simp; ring
    change ‖(-force h zv₁.1 - γ • zv₁.2) - (-force h zv₂.1 - γ • zv₂.2)‖ ≤ _
    rw [hsub]
    calc ‖-(force h zv₁.1 - force h zv₂.1) - γ • (zv₁.2 - zv₂.2)‖
        ≤ ‖-(force h zv₁.1 - force h zv₂.1)‖ + ‖γ • (zv₁.2 - zv₂.2)‖ := norm_sub_le _ _
      _ = ‖force h zv₁.1 - force h zv₂.1‖ + |γ| * ‖zv₁.2 - zv₂.2‖ := by
          rw [norm_neg, norm_smul, Real.norm_eq_abs]
      _ ≤ Lf * ‖zv₁.1 - zv₂.1‖ + |γ| * ‖zv₁.2 - zv₂.2‖ := by gcongr; exact hlip zv₁.1 zv₂.1
      _ ≤ Lf * ‖zv₁ - zv₂‖ + |γ| * ‖zv₁ - zv₂‖ := by
          gcongr
          · exact norm_fst_le (zv₁ - zv₂)
          · exact norm_snd_le (zv₁ - zv₂)
      _ ≤ (1 + Lf + |γ|) * ‖zv₁ - zv₂‖ := by nlinarith [norm_nonneg (zv₁ - zv₂)]

/-- Continuity of `newtonianDrift force γ h` when `force h` is globally Lipschitz. -/
theorem continuous_newtonianDrift {N k : ℕ}
    {force : (Fin N → Fin k → ℝ) → (Fin N → Vec3) → (Fin N → Vec3)}
    {γ Lf : ℝ} {h : Fin N → Fin k → ℝ} (hLf : 0 ≤ Lf)
    (hlip : ∀ x₁ x₂ : Fin N → Vec3, ‖force h x₁ - force h x₂‖ ≤ Lf * ‖x₁ - x₂‖) :
    Continuous (newtonianDrift force γ h) := by
  refine
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (1 + Lf + |γ|)) fun zv₁ zv₂ ↦ ?_).continuous
  have hpos : 0 ≤ 1 + Lf + |γ| := by linarith [abs_nonneg γ]
  simpa [dist_eq_norm, Real.coe_toNNReal _ hpos] using
    norm_newtonianDrift_sub_le (γ := γ) hLf hlip zv₁ zv₂

private theorem norm_newtonianDrift_sub_same_state {N k : ℕ}
    (force : (Fin N → Fin k → ℝ) → (Fin N → Vec3) → (Fin N → Vec3))
    (γ : ℝ) (h₁ h₂ : Fin N → Fin k → ℝ) (zv : PhaseVec N) :
    ‖newtonianDrift force γ h₁ zv - newtonianDrift force γ h₂ zv‖ =
      ‖force h₁ zv.1 - force h₂ zv.1‖ := by
  rw [Prod.norm_def]
  have hsnd : (-force h₁ zv.1 - γ • zv.2) - (-force h₂ zv.1 - γ • zv.2) =
      -(force h₁ zv.1 - force h₂ zv.1) := by abel
  change max ‖zv.2 - zv.2‖ ‖(-force h₁ zv.1 - γ • zv.2) - (-force h₂ zv.1 - γ • zv.2)‖ = _
  rw [sub_self, norm_zero, hsnd, norm_neg, max_eq_right (norm_nonneg _)]

/-- Exact physical dynamics solution operator `F^†` on `[0, ΔT]`, mapping an initial geometric
graph state `G₀` and time offset `Δt` to the evolved structure `G^{(t + Δt)}` with unchanged node
features `G₀.h` and phase trajectory governed by `newtonianDrift`. -/
noncomputable def dynamicsSolutionOp {N k : ℕ}
    (force : (Fin N → Fin k → ℝ) → (Fin N → Vec3) → (Fin N → Vec3))
    (γ ΔT : ℝ) (G₀ : PhaseGeomGraph N k) (Δt : ℝ) : PhaseGeomGraph N k :=
  let zv := ODE.nonautFlow (fun _ ↦ newtonianDrift force γ G₀.h) 0 ΔT 0 G₀.phaseVec Δt
  { h := G₀.h, x := zv.1, v := zv.2 }

theorem dynamicsSolutionOp_def {N k : ℕ}
    (force : (Fin N → Fin k → ℝ) → (Fin N → Vec3) → (Fin N → Vec3))
    (γ ΔT : ℝ) (G₀ : PhaseGeomGraph N k) (Δt : ℝ) :
    dynamicsSolutionOp force γ ΔT G₀ Δt =
      let zv := ODE.nonautFlow (fun _ ↦ newtonianDrift force γ G₀.h) 0 ΔT 0 G₀.phaseVec Δt
      { h := G₀.h, x := zv.1, v := zv.2 } := by rfl

@[simp] theorem dynamicsSolutionOp_h {N k : ℕ}
    (force : (Fin N → Fin k → ℝ) → (Fin N → Vec3) → (Fin N → Vec3))
    (γ ΔT : ℝ) (G₀ : PhaseGeomGraph N k) (Δt : ℝ) :
    (dynamicsSolutionOp force γ ΔT G₀ Δt).h = G₀.h := by rfl

@[simp] theorem dynamicsSolutionOp_phaseVec {N k : ℕ}
    (force : (Fin N → Fin k → ℝ) → (Fin N → Vec3) → (Fin N → Vec3))
    (γ ΔT : ℝ) (G₀ : PhaseGeomGraph N k) (Δt : ℝ) :
    (dynamicsSolutionOp force γ ΔT G₀ Δt).phaseVec =
      ODE.nonautFlow (fun _ ↦ newtonianDrift force γ G₀.h) 0 ΔT 0 G₀.phaseVec Δt := by rfl

/-- Initial condition `F^†(G₀)(0) = G₀` for any nonnegative horizon `0 ≤ ΔT`. -/
@[simp] theorem dynamicsSolutionOp_zero {N k : ℕ}
    (force : (Fin N → Fin k → ℝ) → (Fin N → Vec3) → (Fin N → Vec3))
    (γ : ℝ) {ΔT : ℝ} (hΔT : 0 ≤ ΔT) (G₀ : PhaseGeomGraph N k) :
    dynamicsSolutionOp force γ ΔT G₀ 0 = G₀ := by
  have hinit :=
    ODE.nonautFlow_init (fun _ ↦ newtonianDrift force γ G₀.h) ⟨le_rfl, hΔT⟩ G₀.phaseVec
  ext u j
  · rfl
  · exact congrFun (congrArg (fun p : PhaseVec N ↦ fun w ↦ (p.1 w).ofLp j) hinit) u
  · exact congrFun (congrArg (fun p : PhaseVec N ↦ fun w ↦ (p.2 w).ofLp j) hinit) u

private theorem continuousOn_uncurry_newtonianDrift {N k : ℕ}
    {force : (Fin N → Fin k → ℝ) → (Fin N → Vec3) → (Fin N → Vec3)}
    {γ ΔT Lf : ℝ} {h : Fin N → Fin k → ℝ} (hLf : 0 ≤ Lf)
    (hlip : ∀ x₁ x₂ : Fin N → Vec3, ‖force h x₁ - force h x₂‖ ≤ Lf * ‖x₁ - x₂‖) :
    ContinuousOn (Function.uncurry (fun _ : ℝ ↦ newtonianDrift force γ h)) (Icc 0 ΔT ×ˢ univ) :=
  ((continuous_newtonianDrift (γ := γ) hLf hlip).comp continuous_snd).continuousOn

/-- Temporal continuity of the exact phase trajectory `Δt ↦ (F^†(G₀)(Δt)).phaseVec` on
`[0, ΔT]`. -/
theorem continuousOn_dynamicsSolutionOp_phaseVec {N k : ℕ}
    {force : (Fin N → Fin k → ℝ) → (Fin N → Vec3) → (Fin N → Vec3)}
    {γ ΔT Lf : ℝ} (hΔT : 0 ≤ ΔT) (G₀ : PhaseGeomGraph N k) (hLf : 0 ≤ Lf)
    (hlip : ∀ x₁ x₂ : Fin N → Vec3, ‖force G₀.h x₁ - force G₀.h x₂‖ ≤ Lf * ‖x₁ - x₂‖) :
    ContinuousOn (fun Δt ↦ (dynamicsSolutionOp force γ ΔT G₀ Δt).phaseVec) (Icc 0 ΔT) :=
  ODE.continuousOn_nonautFlow ⟨le_rfl, hΔT⟩ (continuousOn_uncurry_newtonianDrift hLf hlip)
    (fun _ _ ↦ norm_newtonianDrift_sub_le hLf hlip) G₀.phaseVec

/-- Phase-space differential equation `d[x, v]/dt = [v, -force h x - γ • v]` on `[0, ΔT]`. -/
theorem hasDerivWithinAt_dynamicsSolutionOp_phaseVec {N k : ℕ}
    {force : (Fin N → Fin k → ℝ) → (Fin N → Vec3) → (Fin N → Vec3)}
    {γ ΔT Lf : ℝ} (hΔT : 0 ≤ ΔT) (G₀ : PhaseGeomGraph N k) (hLf : 0 ≤ Lf)
    (hlip : ∀ x₁ x₂ : Fin N → Vec3, ‖force G₀.h x₁ - force G₀.h x₂‖ ≤ Lf * ‖x₁ - x₂‖)
    {Δt : ℝ} (hΔt : Δt ∈ Icc 0 ΔT) :
    HasDerivWithinAt (fun τ ↦ (dynamicsSolutionOp force γ ΔT G₀ τ).phaseVec)
      (newtonianDrift force γ G₀.h (dynamicsSolutionOp force γ ΔT G₀ Δt).phaseVec)
      (Icc 0 ΔT) Δt :=
  ODE.hasDerivWithinAt_nonautFlow ⟨le_rfl, hΔT⟩ (continuousOn_uncurry_newtonianDrift hLf hlip)
    (fun _ _ ↦ norm_newtonianDrift_sub_le hLf hlip) G₀.phaseVec hΔt

/-- Coordinate kinematic equation `dx/dt = v` for `dynamicsSolutionOp` on `[0, ΔT]`. -/
theorem hasDerivWithinAt_dynamicsSolutionOp_x {N k : ℕ}
    {force : (Fin N → Fin k → ℝ) → (Fin N → Vec3) → (Fin N → Vec3)}
    {γ ΔT Lf : ℝ} (hΔT : 0 ≤ ΔT) (G₀ : PhaseGeomGraph N k) (hLf : 0 ≤ Lf)
    (hlip : ∀ x₁ x₂ : Fin N → Vec3, ‖force G₀.h x₁ - force G₀.h x₂‖ ≤ Lf * ‖x₁ - x₂‖)
    {Δt : ℝ} (hΔt : Δt ∈ Icc 0 ΔT) :
    HasDerivWithinAt (fun τ ↦ (dynamicsSolutionOp force γ ΔT G₀ τ).x)
      (dynamicsSolutionOp force γ ΔT G₀ Δt).v (Icc 0 ΔT) Δt :=
  (ContinuousLinearMap.fst ℝ (Fin N → Vec3) (Fin N → Vec3)).hasFDerivAt.comp_hasDerivWithinAt
    Δt (hasDerivWithinAt_dynamicsSolutionOp_phaseVec (γ := γ) hΔT G₀ hLf hlip hΔt)

/-- Velocity momentum equation `dv/dt = -force h x - γ • v` for `dynamicsSolutionOp` on
`[0, ΔT]`. -/
theorem hasDerivWithinAt_dynamicsSolutionOp_v {N k : ℕ}
    {force : (Fin N → Fin k → ℝ) → (Fin N → Vec3) → (Fin N → Vec3)}
    {γ ΔT Lf : ℝ} (hΔT : 0 ≤ ΔT) (G₀ : PhaseGeomGraph N k) (hLf : 0 ≤ Lf)
    (hlip : ∀ x₁ x₂ : Fin N → Vec3, ‖force G₀.h x₁ - force G₀.h x₂‖ ≤ Lf * ‖x₁ - x₂‖)
    {Δt : ℝ} (hΔt : Δt ∈ Icc 0 ΔT) :
    HasDerivWithinAt (fun τ ↦ (dynamicsSolutionOp force γ ΔT G₀ τ).v)
      (-force G₀.h (dynamicsSolutionOp force γ ΔT G₀ Δt).x -
        γ • (dynamicsSolutionOp force γ ΔT G₀ Δt).v) (Icc 0 ΔT) Δt :=
  (ContinuousLinearMap.snd ℝ (Fin N → Vec3) (Fin N → Vec3)).hasFDerivAt.comp_hasDerivWithinAt
    Δt (hasDerivWithinAt_dynamicsSolutionOp_phaseVec (γ := γ) hΔT G₀ hLf hlip hΔt)

/-- Uniqueness of the physical dynamics trajectory: any continuous geometric graph trajectory on
`[0, ΔT]` starting from `G₀`, preserving `G₀.h`, and solving the Newtonian equations of motion
coincides with `dynamicsSolutionOp`. -/
theorem eq_dynamicsSolutionOp_of_hasDerivWithinAt {N k : ℕ}
    {force : (Fin N → Fin k → ℝ) → (Fin N → Vec3) → (Fin N → Vec3)}
    {γ ΔT Lf : ℝ} (hΔT : 0 ≤ ΔT) {G₀ : PhaseGeomGraph N k} (hLf : 0 ≤ Lf)
    (hlip : ∀ x₁ x₂ : Fin N → Vec3, ‖force G₀.h x₁ - force G₀.h x₂‖ ≤ Lf * ‖x₁ - x₂‖)
    {traj : ℝ → PhaseGeomGraph N k} (hinit : traj 0 = G₀)
    (hh : ∀ τ ∈ Icc 0 ΔT, (traj τ).h = G₀.h)
    (hx_cont : ContinuousOn (fun τ ↦ (traj τ).x) (Icc 0 ΔT))
    (hv_cont : ContinuousOn (fun τ ↦ (traj τ).v) (Icc 0 ΔT))
    (hx_deriv : ∀ τ ∈ Icc 0 ΔT, HasDerivWithinAt (fun s ↦ (traj s).x) (traj τ).v (Icc 0 ΔT) τ)
    (hv_deriv : ∀ τ ∈ Icc 0 ΔT, HasDerivWithinAt (fun s ↦ (traj s).v)
        (-force G₀.h (traj τ).x - γ • (traj τ).v) (Icc 0 ΔT) τ) :
    ∀ Δt ∈ Icc 0 ΔT, traj Δt = dynamicsSolutionOp force γ ΔT G₀ Δt := by
  intro Δt hΔt
  have hpt := ODE.eq_nonautFlow_of_hasDerivWithinAt ⟨le_rfl, hΔT⟩
    (continuousOn_uncurry_newtonianDrift hLf hlip)
    (fun _ _ ↦ norm_newtonianDrift_sub_le hLf hlip) (hx_cont.prodMk hv_cont)
    (congrArg PhaseGeomGraph.phaseVec hinit)
    (fun τ hτ ↦ (hx_deriv τ hτ).prodMk (hv_deriv τ hτ)) hΔt
  ext u j
  · rw [hh Δt hΔt, dynamicsSolutionOp_h]
  · exact congrFun (congrArg (fun p : PhaseVec N ↦ fun w ↦ (p.1 w).ofLp j) hpt) u
  · exact congrFun (congrArg (fun p : PhaseVec N ↦ fun w ↦ (p.2 w).ofLp j) hpt) u

/-- Joint continuity of `(c, Δt) ↦ (dynamicsSolutionOp force γ ΔT (ofCarrier c) Δt).phaseVec` on
`S ×ˢ [0, ΔT]` for any initial-state set `S` on which `force` is spatially `Lf`-Lipschitz and
jointly continuous in `(h, x)`. -/
theorem continuousOn_dynamicsSolutionOp_carrier {N k : ℕ}
    {force : (Fin N → Fin k → ℝ) → (Fin N → Vec3) → (Fin N → Vec3)}
    {γ ΔT Lf : ℝ} (hΔT : 0 ≤ ΔT) (hforce_cont : Continuous (Function.uncurry force))
    (hLf : 0 ≤ Lf) {S : Set (PhaseGraphCarrier N k)}
    (hforce_lip : ∀ c ∈ S, ∀ x₁ x₂ : Fin N → Vec3,
      ‖force c.1 x₁ - force c.1 x₂‖ ≤ Lf * ‖x₁ - x₂‖) :
    ContinuousOn (fun p : PhaseGraphCarrier N k × ℝ ↦
        (dynamicsSolutionOp force γ ΔT (PhaseGeomGraph.ofCarrier p.1) p.2).phaseVec)
      (S ×ˢ Icc 0 ΔT) := by
  intro ⟨c₀, t₀⟩ ⟨hc₀, ht₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set Klip : ℝ := 1 + Lf + |γ|
  have hKpos : 0 < Klip := by linarith [abs_nonneg γ]
  let γ₀ : ℝ → PhaseVec N := ODE.nonautFlow (fun _ ↦ newtonianDrift force γ c₀.1) 0 ΔT 0 c₀.2
  have hγ₀_cont : ContinuousOn γ₀ (Icc 0 ΔT) :=
    ODE.continuousOn_nonautFlow ⟨le_rfl, hΔT⟩
      (continuousOn_uncurry_newtonianDrift hLf (hforce_lip c₀ hc₀))
      (fun _ _ ↦ norm_newtonianDrift_sub_le hLf (hforce_lip c₀ hc₀)) c₀.2
  obtain ⟨δ_t, hδ_t_pos, hδ_t⟩ :=
    Metric.continuousWithinAt_iff.mp (hγ₀_cont t₀ ht₀) (ε / 2) (half_pos hε)
  let Kx : Set (Fin N → Vec3) := (fun s ↦ (γ₀ s).1) '' Icc 0 ΔT
  have hunif : UniformContinuousOn (Function.uncurry force) (Metric.closedBall c₀.1 1 ×ˢ Kx) :=
    ((isCompact_closedBall c₀.1 1).prod
      (isCompact_Icc.image_of_continuousOn
        (continuous_fst.comp_continuousOn hγ₀_cont))).uniformContinuousOn_of_continuous
      hforce_cont.continuousOn
  set Eexp : ℝ := Real.exp (Klip * ΔT)
  have hEexp_ge : 1 ≤ Eexp := Real.one_le_exp (mul_nonneg hKpos.le hΔT)
  set η : ℝ := ε / 4 / Eexp
  have hη_pos : 0 < η := div_pos (by positivity) (Real.exp_pos _)
  obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ := Metric.uniformContinuousOn_iff.mp hunif η hη_pos
  set δ : ℝ := min (min δ_t 1) (min δ_u η)
  refine ⟨δ, lt_min (lt_min hδ_t_pos zero_lt_one) (lt_min hδ_u_pos hη_pos), ?_⟩
  rintro ⟨c, t⟩ ⟨hc, ht⟩ hdist
  rw [Prod.dist_eq] at hdist
  have hdist_c : dist c c₀ < δ := (le_max_left _ _).trans_lt hdist
  have hdist_t : dist t t₀ < δ_t :=
    ((le_max_right _ _).trans_lt hdist).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  rw [Prod.dist_eq] at hdist_c
  have hc1_1 : dist c.1 c₀.1 ≤ 1 :=
    ((le_max_left _ _).trans hdist_c.le).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc1_u : dist c.1 c₀.1 < δ_u :=
    ((le_max_left _ _).trans_lt hdist_c).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hc2_zv : ‖c.2 - c₀.2‖ < η := by
    rw [← dist_eq_norm]
    exact ((le_max_right _ _).trans_lt hdist_c).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
  let γc : ℝ → PhaseVec N := ODE.nonautFlow (fun _ ↦ newtonianDrift force γ c.1) 0 ΔT 0 c.2
  have hpert : ∀ s ∈ Icc 0 ΔT,
      ‖newtonianDrift force γ c.1 (γ₀ s) - newtonianDrift force γ c₀.1 (γ₀ s)‖ ≤ η := by
    intro s hs
    rw [norm_newtonianDrift_sub_same_state]
    have hd_pair : dist (c.1, (γ₀ s).1) (c₀.1, (γ₀ s).1) < δ_u := by
      simpa [Prod.dist_eq] using hc1_u
    exact dist_eq_norm (force c.1 (γ₀ s).1) (force c₀.1 (γ₀ s).1) ▸
      (hδ_u (c.1, (γ₀ s).1) ⟨Metric.mem_closedBall.mpr hc1_1, ⟨s, hs, rfl⟩⟩
        (c₀.1, (γ₀ s).1) ⟨Metric.mem_closedBall_self zero_le_one, ⟨s, hs, rfl⟩⟩ hd_pair).le
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun s ↦ γc s - γ₀ s)
    (f' := fun s ↦ newtonianDrift force γ c.1 (γc s) - newtonianDrift force γ c₀.1 (γ₀ s))
    (a := 0) (b := ΔT) (t₀ := 0) (δ := ‖c.2 - c₀.2‖) (K := Klip) (ε := η) ⟨le_rfl, hΔT⟩
    ((ODE.continuousOn_nonautFlow ⟨le_rfl, hΔT⟩
        (continuousOn_uncurry_newtonianDrift hLf (hforce_lip c hc))
        (fun _ _ ↦ norm_newtonianDrift_sub_le hLf (hforce_lip c hc)) c.2).sub hγ₀_cont)
    (fun s hs ↦
      (ODE.hasDerivAt_nonautFlow ⟨le_rfl, hΔT⟩
          (continuousOn_uncurry_newtonianDrift hLf (hforce_lip c hc))
          (fun _ _ ↦ norm_newtonianDrift_sub_le hLf (hforce_lip c hc)) c.2 hs).sub
        (ODE.hasDerivAt_nonautFlow ⟨le_rfl, hΔT⟩
          (continuousOn_uncurry_newtonianDrift hLf (hforce_lip c₀ hc₀))
          (fun _ _ ↦ norm_newtonianDrift_sub_le hLf (hforce_lip c₀ hc₀)) c₀.2 hs))
    (by simp [γc, γ₀, ODE.nonautFlow_init _ ⟨le_rfl, hΔT⟩])
    (fun s hs ↦ by
      rw [← sub_add_sub_cancel _ (newtonianDrift force γ c.1 (γ₀ s))]
      exact (norm_add_le _ _).trans (add_le_add
        (norm_newtonianDrift_sub_le hLf (hforce_lip c hc) (γc s) (γ₀ s))
        (hpert s (Ioo_subset_Icc_self hs)))) t ht
  have habs_le : |t - 0| ≤ ΔT := by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
  have hgr_ΔT : ‖γc t - γ₀ t‖ ≤ gronwallBound ‖c.2 - c₀.2‖ Klip η ΔT :=
    hgr.trans (gronwallBound_mono (norm_nonneg _) hη_pos.le hKpos.le habs_le)
  have hgr_lt : gronwallBound ‖c.2 - c₀.2‖ Klip η ΔT < ε / 2 := by
    rw [gronwallBound_of_K_ne_0 hKpos.ne']
    have h1 : ‖c.2 - c₀.2‖ * Eexp < ε / 4 :=
      (mul_lt_mul_of_pos_right hc2_zv (Real.exp_pos _)).trans_eq
        (div_mul_cancel₀ _ (Real.exp_pos _).ne')
    have hηK : η / Klip ≤ η := div_le_self hη_pos.le (by linarith [abs_nonneg γ])
    have h2 : η / Klip * (Eexp - 1) ≤ ε / 4 := calc
      η / Klip * (Eexp - 1) ≤ η * (Eexp - 1) :=
        mul_le_mul_of_nonneg_right hηK (sub_nonneg.mpr hEexp_ge)
      _ ≤ η * Eexp := by linarith
      _ = ε / 4 := div_mul_cancel₀ _ (Real.exp_pos _).ne'
    change ‖c.2 - c₀.2‖ * Eexp + η / Klip * (Eexp - 1) < ε / 2
    linarith
  change dist (γc t) (γ₀ t₀) < ε
  calc dist (γc t) (γ₀ t₀) ≤ dist (γc t) (γ₀ t) + dist (γ₀ t) (γ₀ t₀) := dist_triangle _ _ _
    _ = ‖γc t - γ₀ t‖ + dist (γ₀ t) (γ₀ t₀) := by rw [dist_eq_norm]
    _ < ε / 2 + ε / 2 := add_lt_add (hgr_ΔT.trans_lt hgr_lt) (hδ_t ht hdist_t)
    _ = ε := add_halves ε

/-! ### Continuous-Time Fourier Neural Operator Architecture on `AddCircle T` -/

/-- Symmetric integer Fourier frequency `(idx.val : ℤ) - I ∈ {-I, ..., I}`. -/
def modeOfFin (I : ℕ) (idx : Fin (2 * I + 1)) : ℤ := (idx.val : ℤ) - (I : ℤ)

theorem modeOfFin_def (I : ℕ) (idx : Fin (2 * I + 1)) :
    modeOfFin I idx = (idx.val : ℤ) - (I : ℤ) := by rfl

theorem modeOfFin_injective (I : ℕ) : Function.Injective (modeOfFin I) := by
  intro i j hij; ext; rw [modeOfFin_def, modeOfFin_def] at hij; omega

/-- Spectral weight tensor `M ∈ ℂ^{(2I + 1) × d × d}` parameterizing a continuous-time Fourier
integral operator on symmetric modes `{-I, ..., I}`. -/
@[ext] structure FourierIntegralKernel (I d : ℕ) where
  /-- Complex channel-mixing matrix on frequency mode `modeOfFin I idx`. -/
  weights : Fin (2 * I + 1) → Matrix (Fin d) (Fin d) ℂ

/-- Uniform scalar spectral multiplier `c • I_d` across retained modes `{-I, ..., I}`. -/
def FourierIntegralKernel.scalar (I d : ℕ) (c : ℂ) : FourierIntegralKernel I d :=
  ⟨fun _ ↦ c • (1 : Matrix (Fin d) (Fin d) ℂ)⟩

@[simp] theorem FourierIntegralKernel.scalar_weights (I d : ℕ) (c : ℂ) (idx : Fin (2 * I + 1)) :
    (FourierIntegralKernel.scalar I d c).weights idx =
      c • (1 : Matrix (Fin d) (Fin d) ℂ) := by rfl

/-- Channel-wise complex `n`-th Fourier coefficient `(𝓕 f)_n` on `AddCircle T` (`0 < T`). -/
noncomputable def fourierModeVec (T : ℝ) [Fact (0 < T)] {d : ℕ}
    (f : AddCircle T → Fin d → ℝ) (n : ℤ) : Fin d → ℂ :=
  fun j ↦ fourierCoeff (fun τ : AddCircle T ↦ (f τ j : ℂ)) n

theorem fourierModeVec_def (T : ℝ) [Fact (0 < T)] {d : ℕ}
    (f : AddCircle T → Fin d → ℝ) (n : ℤ) :
    fourierModeVec T f n = fun j ↦ fourierCoeff (fun τ : AddCircle T ↦ (f τ j : ℂ)) n := by rfl

@[simp] theorem fourierModeVec_apply (T : ℝ) [Fact (0 < T)] {d : ℕ}
    (f : AddCircle T → Fin d → ℝ) (n : ℤ) (j : Fin d) :
    fourierModeVec T f n j = fourierCoeff (fun τ : AddCircle T ↦ (f τ j : ℂ)) n := by rfl

/-- Truncated continuous-time Fourier integral operator `(K f)(t) = Re(𝓕⁻¹(M · 𝓕 f)(t))` on
`AddCircle T` (`0 < T`). -/
noncomputable def fourierKernelEval (T : ℝ) [Fact (0 < T)] {I d : ℕ}
    (K : FourierIntegralKernel I d) (f : AddCircle T → Fin d → ℝ) (t : AddCircle T) : Fin d → ℝ :=
  fun j ↦ (∑ idx : Fin (2 * I + 1), fourier (modeOfFin I idx) t *
    ((K.weights idx).mulVec (fourierModeVec T f (modeOfFin I idx)) j)).re

theorem fourierKernelEval_def (T : ℝ) [Fact (0 < T)] {I d : ℕ}
    (K : FourierIntegralKernel I d) (f : AddCircle T → Fin d → ℝ) (t : AddCircle T) :
    fourierKernelEval T K f t = fun j ↦ (∑ idx : Fin (2 * I + 1), fourier (modeOfFin I idx) t *
      ((K.weights idx).mulVec (fourierModeVec T f (modeOfFin I idx)) j)).re := by rfl

@[simp] theorem fourierKernelEval_apply (T : ℝ) [Fact (0 < T)] {I d : ℕ}
    (K : FourierIntegralKernel I d) (f : AddCircle T → Fin d → ℝ) (t : AddCircle T) (j : Fin d) :
    fourierKernelEval T K f t j = (∑ idx : Fin (2 * I + 1), fourier (modeOfFin I idx) t *
      ((K.weights idx).mulVec (fourierModeVec T f (modeOfFin I idx)) j)).re := by rfl

private theorem continuous_fourierKernelEval (T : ℝ) [Fact (0 < T)] {I d : ℕ}
    (K : FourierIntegralKernel I d) (f : AddCircle T → Fin d → ℝ) :
    Continuous (fourierKernelEval T K f) := by
  refine continuous_pi fun j ↦ ?_
  simp only [fourierKernelEval_apply]
  exact Complex.continuous_re.comp (continuous_sum_finset _ fun idx _ ↦
    (fourier (modeOfFin I idx)).continuous.mul continuous_const)

/-- Exact spectral action of `FourierIntegralKernel.scalar I d (c : ℂ)` on channel signals whose
components are degree-at-most-one real trigonometric polynomials on `AddCircle T` (`1 ≤ I`). -/
theorem fourierKernelEval_scalar_of_deg_one {T : ℝ} [Fact (0 < T)] {I d : ℕ} (hI : 1 ≤ I)
    (c : ℝ) {f : AddCircle T → Fin d → ℝ} (α β γ : Fin d → ℝ)
    (hf : ∀ (t : AddCircle T) (j : Fin d),
      f t j = α j + β j * (fourier 1 t).re + γ j * (fourier 1 t).im) (t : AddCircle T) :
    fourierKernelEval T (FourierIntegralKernel.scalar I d (c : ℂ)) f t = c • f t := by
  ext j
  let coeff (n : ℤ) : ℂ :=
    if n = 0 then (α j : ℂ)
    else if n = 1 then (β j : ℂ) / 2 - Complex.I * (γ j : ℂ) / 2
    else if n = -1 then (β j : ℂ) / 2 + Complex.I * (γ j : ℂ) / 2 else 0
  have hsum_eq : ∀ τ : AddCircle T,
      ∑ n ∈ ({-1, 0, 1} : Finset ℤ), fourier n τ * coeff n = (f τ j : ℂ) := fun τ ↦ by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      fourier_zero, fourier_neg, hf τ j]
    set z : ℂ := fourier 1 τ
    have hz_re : ((z.re : ℝ) : ℂ) = (z + starRingEnd ℂ z) / 2 :=
      Complex.ext (by simp) (by simp)
    have hz_im : ((z.im : ℝ) : ℂ) = -Complex.I * (z - starRingEnd ℂ z) / 2 :=
      Complex.ext (by simp) (by simp)
    simp only [coeff, show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte,
      show (1 : ℤ) ≠ 0 by decide]
    push_cast; rw [hz_re, hz_im]; ring
  have hhasSum : ∀ τ : AddCircle T, HasSum (fun n : ℤ ↦ fourier n τ • coeff n) (f τ j : ℂ) :=
    fun τ ↦ hsum_eq τ ▸ hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      have hn0 : n ≠ 0 := fun h ↦ hn (by simp [h])
      have hn1 : n ≠ 1 := fun h ↦ hn (by simp [h])
      have hnm1 : n ≠ -1 := fun h ↦ hn (by simp [h])
      simp [coeff, hn0, hn1, hnm1]
  have hfc : ∀ n : ℤ, fourierCoeff (fun τ : AddCircle T ↦ (f τ j : ℂ)) n = coeff n :=
    congrFun (fourierCoeff_eq_of_hasSum hhasSum)
  let idxm1 : Fin (2 * I + 1) := ⟨I - 1, by omega⟩
  let idx0 : Fin (2 * I + 1) := ⟨I, by omega⟩
  let idx1 : Fin (2 * I + 1) := ⟨I + 1, by omega⟩
  have hm_m1 : modeOfFin I idxm1 = -1 := by rw [modeOfFin_def]; dsimp [idxm1]; omega
  have hm_0 : modeOfFin I idx0 = 0 := by rw [modeOfFin_def]; dsimp [idx0]; omega
  have hm_1 : modeOfFin I idx1 = 1 := by rw [modeOfFin_def]; dsimp [idx1]; omega
  have hfin_sum : ∑ idx : Fin (2 * I + 1), fourier (modeOfFin I idx) t *
      ((c : ℂ) * coeff (modeOfFin I idx)) =
        (c : ℂ) * ∑ n ∈ ({-1, 0, 1} : Finset ℤ), fourier n t * coeff n := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij_ne_zero (fun idx _ _ ↦ modeOfFin I idx) ?_ ?_ ?_ fun _ _ _ ↦ by ring
    · intro idx _ hne
      by_contra hnot
      have hn0 : modeOfFin I idx ≠ 0 := fun h ↦ hnot (by simp [h])
      have hn1 : modeOfFin I idx ≠ 1 := fun h ↦ hnot (by simp [h])
      have hnm1 : modeOfFin I idx ≠ -1 := fun h ↦ hnot (by simp [h])
      have hc0 : coeff (modeOfFin I idx) = 0 := by simp only [coeff, hn0, hn1, hnm1, ↓reduceIte]
      exact hne (by rw [hc0, mul_zero, mul_zero])
    · exact fun _ _ _ _ _ _ heq ↦ modeOfFin_injective I heq
    · intro n hn hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl | rfl
      · exact ⟨idxm1, Finset.mem_univ _,
          fun hz ↦ hne (by rw [hm_m1] at hz; linear_combination hz), hm_m1⟩
      · exact ⟨idx0, Finset.mem_univ _,
          fun hz ↦ hne (by rw [hm_0] at hz; linear_combination hz), hm_0⟩
      · exact ⟨idx1, Finset.mem_univ _,
          fun hz ↦ hne (by rw [hm_1] at hz; linear_combination hz), hm_1⟩
  simp only [fourierKernelEval_apply, FourierIntegralKernel.scalar_weights, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, fourierModeVec_apply, hfc, smul_eq_mul]
  rw [hfin_sum, hsum_eq t]
  simp [mul_comm c]

/-- Single Fourier neural operator kernel integration layer `(W_i, K_i)`. -/
@[ext] structure FNOLayer (I d : ℕ) where
  /-- Pointwise linear transformation `W_i`. -/
  W : Matrix (Fin d) (Fin d) ℝ
  /-- Fourier-space integral operator `K_i`. -/
  K : FourierIntegralKernel I d

/-- Action `(σ(W + K) f)(t)` of a single Fourier neural operator layer on `AddCircle T`. -/
noncomputable def fnoLayerEval (T : ℝ) [Fact (0 < T)] (σ : ℝ → ℝ) {I d : ℕ}
    (layer : FNOLayer I d) (f : AddCircle T → Fin d → ℝ) : AddCircle T → Fin d → ℝ :=
  fun t ↦ NeuralNetwork.multidimAct σ (layer.W.mulVec (f t) + fourierKernelEval T layer.K f t)

theorem fnoLayerEval_def (T : ℝ) [Fact (0 < T)] (σ : ℝ → ℝ) {I d : ℕ}
    (layer : FNOLayer I d) (f : AddCircle T → Fin d → ℝ) :
    fnoLayerEval T σ layer f = fun t ↦
      NeuralNetwork.multidimAct σ
        (layer.W.mulVec (f t) + fourierKernelEval T layer.K f t) := by rfl

@[simp] theorem fnoLayerEval_apply (T : ℝ) [Fact (0 < T)] (σ : ℝ → ℝ) {I d : ℕ}
    (layer : FNOLayer I d) (f : AddCircle T → Fin d → ℝ) (t : AddCircle T) :
    fnoLayerEval T σ layer f t =
      NeuralNetwork.multidimAct σ
        (layer.W.mulVec (f t) + fourierKernelEval T layer.K f t) := by rfl

/-- Iterated composition `σ(W_L + K_L) ∘ ⋯ ∘ σ(W_1 + K_1)` of `L` FNO integration layers. -/
noncomputable def fnoStackEval (T : ℝ) [Fact (0 < T)] (σ : ℝ → ℝ) {I d : ℕ} :
    {L : ℕ} → (Fin L → FNOLayer I d) → (AddCircle T → Fin d → ℝ) → (AddCircle T → Fin d → ℝ)
  | 0, _, f => f
  | _ + 1, layers, f => fnoStackEval T σ (fun l ↦ layers l.succ) (fnoLayerEval T σ (layers 0) f)

@[simp] theorem fnoStackEval_zero (T : ℝ) [Fact (0 < T)] (σ : ℝ → ℝ) {I d : ℕ}
    (layers : Fin 0 → FNOLayer I d) (f : AddCircle T → Fin d → ℝ) :
    fnoStackEval T σ layers f = f := by rfl

@[simp] theorem fnoStackEval_succ (T : ℝ) [Fact (0 < T)] (σ : ℝ → ℝ) {I d L : ℕ}
    (layers : Fin (L + 1) → FNOLayer I d) (f : AddCircle T → Fin d → ℝ) :
    fnoStackEval T σ layers f =
      fnoStackEval T σ (fun l ↦ layers l.succ) (fnoLayerEval T σ (layers 0) f) := by rfl

/-- Continuous-time `L`-layer Fourier Neural Operator
`F_θ = Q ∘ σ(W_L + K_L) ∘ ⋯ ∘ σ(W_1 + K_1) ∘ P`. -/
@[ext] structure FNOArch (I dIn dHid dOut L : ℕ) where
  /-- Pointwise lifting operator `P` into hidden channel space `ℝ^{dHid}`. -/
  lift : NeuralNetwork.AffineLayer dIn dHid
  /-- Stack of `L` Fourier kernel integration layers. -/
  layers : Fin L → FNOLayer I dHid
  /-- Pointwise projection operator `Q` back to target channel space `ℝ^{dOut}`. -/
  proj : NeuralNetwork.AffineLayer dHid dOut

/-- Evaluation `(F_θ a)(t)` of a continuous-time `L`-layer Fourier Neural Operator. -/
noncomputable def fnoEval (T : ℝ) [Fact (0 < T)] (σ : ℝ → ℝ) {I dIn dHid dOut L : ℕ}
    (F : FNOArch I dIn dHid dOut L) (a : AddCircle T → Fin dIn → ℝ) :
    AddCircle T → Fin dOut → ℝ :=
  fun t ↦ F.proj.eval (fnoStackEval T σ F.layers (fun τ ↦ F.lift.eval (a τ)) t)

theorem fnoEval_def (T : ℝ) [Fact (0 < T)] (σ : ℝ → ℝ) {I dIn dHid dOut L : ℕ}
    (F : FNOArch I dIn dHid dOut L) (a : AddCircle T → Fin dIn → ℝ) :
    fnoEval T σ F a =
      fun t ↦ F.proj.eval (fnoStackEval T σ F.layers (fun τ ↦ F.lift.eval (a τ)) t) := by rfl

@[simp] theorem fnoEval_apply (T : ℝ) [Fact (0 < T)] (σ : ℝ → ℝ) {I dIn dHid dOut L : ℕ}
    (F : FNOArch I dIn dHid dOut L) (a : AddCircle T → Fin dIn → ℝ) (t : AddCircle T) :
    fnoEval T σ F a t =
      F.proj.eval (fnoStackEval T σ F.layers (fun τ ↦ F.lift.eval (a τ)) t) := by rfl

private theorem continuous_fnoStackEval (T : ℝ) [Fact (0 < T)] {σ : ℝ → ℝ} (hσ : Continuous σ)
    {I d : ℕ} : ∀ {L : ℕ} (layers : Fin L → FNOLayer I d) {f : AddCircle T → Fin d → ℝ},
      Continuous f → Continuous (fnoStackEval T σ layers f)
  | 0, _, _, hf => hf
  | _ + 1, layers, f, hf => by
      rw [fnoStackEval_succ]
      refine continuous_fnoStackEval T hσ _ ?_
      have hmul : Continuous (fun t : AddCircle T ↦ (layers 0).W.mulVec (f t)) := by
        refine continuous_pi fun i ↦ ?_
        change Continuous fun t : AddCircle T ↦ ∑ j : Fin d, (layers 0).W i j * f t j
        exact continuous_sum_finset Finset.univ fun j _ ↦
          continuous_const.mul ((continuous_apply j).comp hf)
      exact (NeuralNetwork.continuous_multidimAct hσ).comp
        (hmul.add (continuous_fourierKernelEval T (layers 0).K f))

private theorem continuous_fnoEval (T : ℝ) [Fact (0 < T)] {σ : ℝ → ℝ} (hσ : Continuous σ)
    {I dIn dHid dOut L : ℕ} (F : FNOArch I dIn dHid dOut L)
    {a : AddCircle T → Fin dIn → ℝ} (ha : Continuous a) : Continuous (fnoEval T σ F a) :=
  F.proj.continuous_eval.comp
    (continuous_fnoStackEval T hσ F.layers (F.lift.continuous_eval.comp ha))

/-! ### Geometric Graph Trajectory Encoding and Decoding -/

/-- Number of real directional output coordinates `N * 3 + N * 3` for `N` 3D positions and
velocities. -/
abbrev fnoOutDim (N : ℕ) : ℕ := N * 3 + N * 3

/-- Number of real input channels `(N * k + (N * 3 + N * 3)) + 2` combining flattened initial
geometric graph features with sinusoidal temporal coordinates on `AddCircle T`. -/
abbrev fnoInDim (N k : ℕ) : ℕ := (N * k + fnoOutDim N) + 2

private def phaseVecIndexEquiv (N : ℕ) :
    (Fin N × Fin 3) ⊕ (Fin N × Fin 3) ≃ Fin (fnoOutDim N) :=
  (finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv

private def graphCarrierIndexEquiv (N k : ℕ) :
    (Fin N × Fin k) ⊕ Fin (fnoOutDim N) ≃ Fin (N * k + fnoOutDim N) :=
  (finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv

private def fnoInputIndexEquiv (N k : ℕ) :
    Fin (N * k + fnoOutDim N) ⊕ Fin 2 ≃ Fin (fnoInDim N k) := finSumFinEquiv

/-- Flatten `(x, v) : PhaseVec N` into `Fin (fnoOutDim N) → ℝ`. -/
noncomputable def flattenPhaseVec {N : ℕ} (zv : PhaseVec N) : Fin (fnoOutDim N) → ℝ :=
  fun j ↦ match (phaseVecIndexEquiv N).symm j with
    | Sum.inl (u, a) => (zv.1 u).ofLp a
    | Sum.inr (u, a) => (zv.2 u).ofLp a

/-- Reconstruct `(x, v) : PhaseVec N` from `Fin (fnoOutDim N) → ℝ`. -/
noncomputable def unflattenPhaseVec {N : ℕ} (w : Fin (fnoOutDim N) → ℝ) : PhaseVec N :=
  (fun u ↦ WithLp.toLp 2 (fun a ↦ w (phaseVecIndexEquiv N (Sum.inl (u, a)))),
   fun u ↦ WithLp.toLp 2 (fun a ↦ w (phaseVecIndexEquiv N (Sum.inr (u, a)))))

@[simp] theorem unflattenPhaseVec_flattenPhaseVec {N : ℕ} (zv : PhaseVec N) :
    unflattenPhaseVec (flattenPhaseVec zv) = zv := by
  ext u a <;> simp [unflattenPhaseVec, flattenPhaseVec]

@[simp] theorem flattenPhaseVec_unflattenPhaseVec {N : ℕ} (w : Fin (fnoOutDim N) → ℝ) :
    flattenPhaseVec (unflattenPhaseVec w) = w := by
  ext j
  obtain ⟨s, rfl⟩ := (phaseVecIndexEquiv N).surjective j
  rcases s with ⟨u, a⟩ | ⟨u, a⟩ <;> simp [flattenPhaseVec, unflattenPhaseVec]

private theorem flattenPhaseVec_sub {N : ℕ} (zv₁ zv₂ : PhaseVec N) :
    flattenPhaseVec (zv₁ - zv₂) = flattenPhaseVec zv₁ - flattenPhaseVec zv₂ := by
  ext j; simp only [flattenPhaseVec, Pi.sub_apply]
  rcases (phaseVecIndexEquiv N).symm j with ⟨u, a⟩ | ⟨u, a⟩ <;> rfl

private theorem continuous_flattenPhaseVec {N : ℕ} : Continuous (flattenPhaseVec (N := N)) := by
  refine continuous_pi fun j ↦ ?_
  simp only [flattenPhaseVec]
  rcases (phaseVecIndexEquiv N).symm j with ⟨u, a⟩ | ⟨u, a⟩
  · exact (continuous_apply a).comp
      ((PiLp.continuous_ofLp 2 _).comp ((continuous_apply u).comp continuous_fst))
  · exact (continuous_apply a).comp
      ((PiLp.continuous_ofLp 2 _).comp ((continuous_apply u).comp continuous_snd))

private theorem continuous_unflattenPhaseVec {N : ℕ} :
    Continuous (unflattenPhaseVec (N := N)) :=
  Continuous.prodMk
    (continuous_pi fun _ ↦
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_apply _))
    (continuous_pi fun _ ↦
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_apply _))

private theorem norm_sq_toLp_flattenPhaseVec {N : ℕ} (zv : PhaseVec N) :
    ‖(WithLp.toLp 2 (flattenPhaseVec zv) : EuclideanSpace ℝ (Fin (fnoOutDim N)))‖ ^ 2 =
      (∑ u : Fin N, ‖zv.1 u‖ ^ 2) + (∑ u : Fin N, ‖zv.2 u‖ ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, ← (phaseVecIndexEquiv N).sum_comp, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1 <;> refine Finset.sum_congr rfl fun u _ ↦ ?_ <;>
    (rw [EuclideanSpace.norm_sq_eq]
     refine Finset.sum_congr rfl fun a _ ↦ ?_
     simp [flattenPhaseVec])

private theorem norm_phaseVec_le_toLp_flattenPhaseVec {N : ℕ} (zv : PhaseVec N) :
    ‖zv‖ ≤ ‖(WithLp.toLp 2 (flattenPhaseVec zv) : EuclideanSpace ℝ (Fin (fnoOutDim N)))‖ := by
  set R : ℝ := ‖(WithLp.toLp 2 (flattenPhaseVec zv) : EuclideanSpace ℝ (Fin (fnoOutDim N)))‖
  have hsq := norm_sq_toLp_flattenPhaseVec zv
  rw [Prod.norm_def]
  refine max_le (pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.mpr fun u ↦ ?_)
    (pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.mpr fun u ↦ ?_)
  · have hu : ‖zv.1 u‖ ^ 2 ≤ R ^ 2 := hsq ▸
      (Finset.single_le_sum (fun w _ ↦ sq_nonneg ‖zv.1 w‖) (Finset.mem_univ u)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    nlinarith [norm_nonneg (zv.1 u), norm_nonneg (WithLp.toLp 2 (flattenPhaseVec zv))]
  · have hu : ‖zv.2 u‖ ^ 2 ≤ R ^ 2 := hsq ▸
      (Finset.single_le_sum (fun w _ ↦ sq_nonneg ‖zv.2 w‖) (Finset.mem_univ u)).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    nlinarith [norm_nonneg (zv.2 u), norm_nonneg (WithLp.toLp 2 (flattenPhaseVec zv))]

private theorem finalMSE_le_sq_toLp_flattenPhaseVec {N : ℕ} (zv₁ zv₂ : PhaseVec N) :
    finalMSE zv₁.1 zv₂.1 ≤
      ‖(WithLp.toLp 2 (flattenPhaseVec (zv₁ - zv₂)) :
        EuclideanSpace ℝ (Fin (fnoOutDim N)))‖ ^ 2 := by
  rw [finalMSE_def, norm_sq_toLp_flattenPhaseVec]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private noncomputable def flattenGraphCarrier {N k : ℕ}
    (c : PhaseGraphCarrier N k) : Fin (N * k + fnoOutDim N) → ℝ :=
  fun idx ↦ match (graphCarrierIndexEquiv N k).symm idx with
    | Sum.inl (u, j) => c.1 u j
    | Sum.inr r => flattenPhaseVec c.2 r

private noncomputable def unflattenGraphCarrier {N k : ℕ}
    (v : Fin (N * k + fnoOutDim N) → ℝ) : PhaseGraphCarrier N k :=
  (fun u j ↦ v (graphCarrierIndexEquiv N k (Sum.inl (u, j))),
   unflattenPhaseVec (fun r ↦ v (graphCarrierIndexEquiv N k (Sum.inr r))))

private theorem unflattenGraphCarrier_flattenGraphCarrier {N k : ℕ} (c : PhaseGraphCarrier N k) :
    unflattenGraphCarrier (flattenGraphCarrier c) = c := by
  rcases c with ⟨h, zv⟩
  have hzv : unflattenPhaseVec (fun r ↦
      flattenGraphCarrier (h, zv) (graphCarrierIndexEquiv N k (Sum.inr r))) = zv := by
    simp [flattenGraphCarrier]
  ext u j
  · simp [unflattenGraphCarrier, flattenGraphCarrier]
  · exact congrFun (congrArg (fun p : PhaseVec N ↦ fun w ↦ (p.1 w).ofLp j) hzv) u
  · exact congrFun (congrArg (fun p : PhaseVec N ↦ fun w ↦ (p.2 w).ofLp j) hzv) u

private theorem continuous_flattenGraphCarrier {N k : ℕ} :
    Continuous (flattenGraphCarrier (N := N) (k := k)) := by
  refine continuous_pi fun idx ↦ ?_; simp only [flattenGraphCarrier]
  rcases (graphCarrierIndexEquiv N k).symm idx with ⟨u, j⟩ | r
  · exact (continuous_apply j).comp ((continuous_apply u).comp continuous_fst)
  · exact (continuous_apply r).comp (continuous_flattenPhaseVec.comp continuous_snd)

private theorem continuous_unflattenGraphCarrier {N k : ℕ} :
    Continuous (unflattenGraphCarrier (N := N) (k := k)) :=
  Continuous.prodMk (continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_apply _)
    (continuous_unflattenPhaseVec.comp (continuous_pi fun _ ↦ continuous_apply _))

/-- Periodic input trajectory `a_{G₀} : AddCircle T → Fin (fnoInDim N k) → ℝ` combining the
flattened initial geometric graph state `G₀` with fundamental Fourier temporal modes
`((fourier 1 t).re, (fourier 1 t).im)`. -/
noncomputable def graphTimeSignal (T : ℝ) {N k : ℕ}
    (G₀ : PhaseGeomGraph N k) (t : AddCircle T) : Fin (fnoInDim N k) → ℝ :=
  fun idx ↦ match (fnoInputIndexEquiv N k).symm idx with
    | Sum.inl m => flattenGraphCarrier G₀.toCarrier m
    | Sum.inr r => if r = 0 then (fourier 1 t).re else (fourier 1 t).im

private theorem continuous_graphTimeSignal (T : ℝ) {N k : ℕ}
    (G₀ : PhaseGeomGraph N k) : Continuous (graphTimeSignal T G₀) := by
  refine continuous_pi fun idx ↦ ?_; simp only [graphTimeSignal]
  rcases (fnoInputIndexEquiv N k).symm idx with m | r
  · exact continuous_const
  · by_cases hr : r = 0 <;> simp only [hr, ↓reduceIte]
    · exact Complex.continuous_re.comp (fourier 1).continuous
    · exact Complex.continuous_im.comp (fourier 1).continuous

/-- Predicted future geometric graph structure `(F_θ(G₀))(Δt)` at time offset `Δt`, updating
directional coordinates and velocities via `fnoEval` while keeping `G₀.h` invariant. -/
noncomputable def fnoPredictGraph (T : ℝ) [Fact (0 < T)] (σ : ℝ → ℝ)
    {N k I dHid L : ℕ} (F : FNOArch I (fnoInDim N k) dHid (fnoOutDim N) L)
    (G₀ : PhaseGeomGraph N k) (Δt : ℝ) : PhaseGeomGraph N k :=
  let zv := unflattenPhaseVec (fnoEval T σ F (graphTimeSignal T G₀) (Δt : AddCircle T))
  { h := G₀.h, x := zv.1, v := zv.2 }

theorem fnoPredictGraph_def (T : ℝ) [Fact (0 < T)] (σ : ℝ → ℝ)
    {N k I dHid L : ℕ} (F : FNOArch I (fnoInDim N k) dHid (fnoOutDim N) L)
    (G₀ : PhaseGeomGraph N k) (Δt : ℝ) :
    fnoPredictGraph T σ F G₀ Δt =
      let zv := unflattenPhaseVec (fnoEval T σ F (graphTimeSignal T G₀) (Δt : AddCircle T))
      { h := G₀.h, x := zv.1, v := zv.2 } := by rfl

@[simp] theorem fnoPredictGraph_h (T : ℝ) [Fact (0 < T)] (σ : ℝ → ℝ)
    {N k I dHid L : ℕ} (F : FNOArch I (fnoInDim N k) dHid (fnoOutDim N) L)
    (G₀ : PhaseGeomGraph N k) (Δt : ℝ) :
    (fnoPredictGraph T σ F G₀ Δt).h = G₀.h := by rfl

@[simp] theorem fnoPredictGraph_phaseVec (T : ℝ) [Fact (0 < T)] (σ : ℝ → ℝ)
    {N k I dHid L : ℕ} (F : FNOArch I (fnoInDim N k) dHid (fnoOutDim N) L)
    (G₀ : PhaseGeomGraph N k) (Δt : ℝ) :
    (fnoPredictGraph T σ F G₀ Δt).phaseVec =
      unflattenPhaseVec (fnoEval T σ F (graphTimeSignal T G₀) (Δt : AddCircle T)) := by rfl

private theorem continuous_fnoPredictGraph_phaseVec (T : ℝ) [Fact (0 < T)] {σ : ℝ → ℝ}
    (hσ : Continuous σ) {N k I dHid L : ℕ}
    (F : FNOArch I (fnoInDim N k) dHid (fnoOutDim N) L) (G₀ : PhaseGeomGraph N k) :
    Continuous (fun Δt : ℝ ↦ (fnoPredictGraph T σ F G₀ Δt).phaseVec) :=
  continuous_unflattenPhaseVec.comp
    ((continuous_fnoEval T hσ F (continuous_graphTimeSignal T G₀)).comp
      QuotientAddGroup.continuous_mk)

/-! ### Universal Approximation of the Physical Dynamics Solution Operator -/

private theorem fourier_one_coe_re {T : ℝ} (t : ℝ) :
    (fourier 1 (t : AddCircle T)).re = Real.cos (2 * Real.pi * t / T) := by
  rw [fourier_coe_apply]
  have hexp : 2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑t / ↑T =
      ((2 * Real.pi * t / T : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I_re]

/-- Universal approximation of the physical dynamics solution operator by a continuous-time
Fourier Neural Operator: for any continuous non-polynomial activation `σ`, spatially Lipschitz
continuous interaction force `force`, time window `[0, ΔT]` inside a torus period `T > 2 * ΔT`,
frequency cutoff `I ≥ 1`, compact set `K_G` of initial 3D geometric graph structures, and
tolerance `ε > 0`, there exist hidden channel dimension `dHid` and a Fourier Neural Operator `F`
with active pointwise and Fourier-space integral weights whose single forward evaluation uniformly
approximates `dynamicsSolutionOp` within `ε` across all `G₀ ∈ K_G` and `Δt ∈ [0, ΔT]`. -/
theorem exists_fno_approx_dynamicsSolutionOp {N k I : ℕ} (hI : 1 ≤ I)
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hnotpoly : ¬ NeuralNetwork.IsPolynomialFun σ)
    {force : (Fin N → Fin k → ℝ) → (Fin N → Vec3) → (Fin N → Vec3)}
    (hforce_cont : Continuous (Function.uncurry force))
    {γ ΔT T Lf : ℝ} [hT_pos : Fact (0 < T)] (hΔT : 0 ≤ ΔT) (hT : 2 * ΔT < T) (hLf : 0 ≤ Lf)
    {K_G : Set (PhaseGeomGraph N k)} (hK : IsCompact (PhaseGeomGraph.toCarrier '' K_G))
    (hforce_lip : ∀ G ∈ K_G, ∀ x₁ x₂ : Fin N → Vec3,
      ‖force G.h x₁ - force G.h x₂‖ ≤ Lf * ‖x₁ - x₂‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ (dHid : ℕ) (F : FNOArch I (fnoInDim N k) dHid (fnoOutDim N) 1),
      ∀ G₀ ∈ K_G, ∀ Δt ∈ Icc 0 ΔT,
        (fnoPredictGraph T σ F G₀ Δt).h = (dynamicsSolutionOp force γ ΔT G₀ Δt).h ∧
        ‖(fnoPredictGraph T σ F G₀ Δt).phaseVec -
            (dynamicsSolutionOp force γ ΔT G₀ Δt).phaseVec‖ < ε ∧
        finalMSE (fnoPredictGraph T σ F G₀ Δt).x
            (dynamicsSolutionOp force γ ΔT G₀ Δt).x < ε ^ 2 := by
  have hT0 : 0 < T := hT_pos.out
  let enc : PhaseGraphCarrier N k × ℝ → EuclideanSpace ℝ (Fin (fnoInDim N k)) :=
    fun p ↦ WithLp.toLp 2 (graphTimeSignal T (PhaseGeomGraph.ofCarrier p.1) (p.2 : AddCircle T))
  have henc_cont : Continuous enc := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx ↦ ?_)
    dsimp only [enc, graphTimeSignal]
    rcases (fnoInputIndexEquiv N k).symm idx with m | r
    · change Continuous fun p : PhaseGraphCarrier N k × ℝ ↦ flattenGraphCarrier p.1 m
      exact (continuous_apply m).comp (continuous_flattenGraphCarrier.comp continuous_fst)
    · by_cases hr : r = 0 <;> simp only [hr, ↓reduceIte]
      · exact Complex.continuous_re.comp
          ((fourier 1).continuous.comp (QuotientAddGroup.continuous_mk.comp continuous_snd))
      · exact Complex.continuous_im.comp
          ((fourier 1).continuous.comp (QuotientAddGroup.continuous_mk.comp continuous_snd))
  let S_c : Set (PhaseGraphCarrier N k) := PhaseGeomGraph.toCarrier '' K_G
  let K_prod : Set (PhaseGraphCarrier N k × ℝ) := S_c ×ˢ Icc 0 ΔT
  let K_enc : Set (EuclideanSpace ℝ (Fin (fnoInDim N k))) := enc '' K_prod
  have hK_enc : IsCompact K_enc := (hK.prod isCompact_Icc).image henc_cont
  let idxCos : Fin (fnoInDim N k) := fnoInputIndexEquiv N k (Sum.inr 0)
  let idxSin : Fin (fnoInDim N k) := fnoInputIndexEquiv N k (Sum.inr 1)
  let decPair : EuclideanSpace ℝ (Fin (fnoInDim N k)) → PhaseGraphCarrier N k × ℝ := fun u ↦
    (unflattenGraphCarrier (fun m ↦ u.ofLp (fnoInputIndexEquiv N k (Sum.inl m))),
     (projIcc 0 ΔT hΔT ((T / (2 * Real.pi)) * Real.arccos (u.ofLp idxCos)) : ℝ))
  have hdecPair_cont : Continuous decPair :=
    Continuous.prodMk
      (continuous_unflattenGraphCarrier.comp
        (continuous_pi fun _ ↦ (continuous_apply _).comp (PiLp.continuous_ofLp 2 _)))
      (continuous_subtype_val.comp (continuous_projIcc.comp
        (continuous_const.mul
          ((continuous_apply idxCos).comp (PiLp.continuous_ofLp 2 _)).arccos)))
  have hdecPair_enc : ∀ p ∈ K_prod, decPair (enc p) = p := by
    rintro ⟨c, Δt⟩ ⟨_, hΔt⟩
    have hfst : unflattenGraphCarrier
        (fun m ↦ (enc (c, Δt)).ofLp (fnoInputIndexEquiv N k (Sum.inl m))) = c := by
      simpa [enc, graphTimeSignal] using unflattenGraphCarrier_flattenGraphCarrier c
    have hcos_eq : (enc (c, Δt)).ofLp idxCos = Real.cos (2 * Real.pi * Δt / T) := by
      simpa [enc, idxCos, graphTimeSignal] using fourier_one_coe_re (T := T) Δt
    have hθ_nonneg : 0 ≤ 2 * Real.pi * Δt / T :=
      div_nonneg (mul_nonneg (by positivity) hΔt.1) hT0.le
    have hθ_le_pi : 2 * Real.pi * Δt / T ≤ Real.pi := by
      rw [div_le_iff₀ hT0]; nlinarith [Real.pi_pos, hΔt.2]
    have hraw : (T / (2 * Real.pi)) * Real.arccos ((enc (c, Δt)).ofLp idxCos) = Δt := by
      rw [hcos_eq, Real.arccos_cos hθ_nonneg hθ_le_pi]
      have : Real.pi ≠ 0 := Real.pi_ne_zero
      have : T ≠ 0 := hT0.ne'
      field_simp
    have hsnd : (projIcc 0 ΔT hΔT
        ((T / (2 * Real.pi)) * Real.arccos ((enc (c, Δt)).ofLp idxCos)) : ℝ) = Δt := by
      rw [hraw, coe_projIcc, min_eq_right hΔt.2, max_eq_right hΔt.1]
    exact Prod.ext hfst hsnd
  have hdec_maps : MapsTo decPair K_enc K_prod := by
    rintro _ ⟨p, hp, rfl⟩; rw [hdecPair_enc p hp]; exact hp
  have hlip_Sc : ∀ c ∈ S_c, ∀ x₁ x₂ : Fin N → Vec3,
      ‖force c.1 x₁ - force c.1 x₂‖ ≤ Lf * ‖x₁ - x₂‖ := by
    rintro _ ⟨G, hG, rfl⟩; exact hforce_lip G hG
  let targetFun : EuclideanSpace ℝ (Fin (fnoInDim N k)) → (Fin (fnoOutDim N) → ℝ) := fun u ↦
    flattenPhaseVec
      (dynamicsSolutionOp force γ ΔT
        (PhaseGeomGraph.ofCarrier (decPair u).1) (decPair u).2).phaseVec
  have htarget_coord : ∀ j : Fin (fnoOutDim N), ContinuousOn (fun u ↦ targetFun u j) K_enc :=
    fun j ↦ (continuous_apply j).comp_continuousOn
      ((continuous_flattenPhaseVec.comp_continuousOn
        (continuousOn_dynamicsSolutionOp_carrier hΔT hforce_cont hLf hlip_Sc)).comp
        hdecPair_cont.continuousOn hdec_maps)
  obtain ⟨dHid, W₁, b₁, W₂, happrox⟩ :=
    NeuralNetwork.exists_singleHiddenLayerMulti_approx_compact_of_not_polynomial
      hσ hnotpoly hK_enc htarget_coord hε
  let F : FNOArch I (fnoInDim N k) dHid (fnoOutDim N) 1 :=
    { lift := ⟨W₁, b₁⟩
      layers := fun _ ↦
        { W := (1 / 2 : ℝ) • (1 : Matrix (Fin dHid) (Fin dHid) ℝ)
          K := FourierIntegralKernel.scalar I dHid (1 / 2 : ℂ) }
      proj := ⟨W₂, 0⟩ }
  refine ⟨dHid, F, fun G₀ hG₀ Δt hΔt ↦ ?_⟩
  have hdeg1 : ∀ (τ : AddCircle T) (r : Fin dHid),
      F.lift.eval (graphTimeSignal T G₀ τ) r =
        (b₁ r + ∑ m : Fin (N * k + fnoOutDim N),
          W₁ r (fnoInputIndexEquiv N k (Sum.inl m)) * flattenGraphCarrier G₀.toCarrier m) +
        W₁ r idxCos * (fourier 1 τ).re + W₁ r idxSin * (fourier 1 τ).im := fun τ r ↦ by
    rw [NeuralNetwork.AffineLayer.eval_apply]
    change (∑ idx : Fin (fnoInDim N k), W₁ r idx * graphTimeSignal T G₀ τ idx) + b₁ r = _
    rw [← (fnoInputIndexEquiv N k).sum_comp, Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [graphTimeSignal, Equiv.symm_apply_apply, ↓reduceIte, one_ne_zero]
    dsimp only [idxCos, idxSin]; ring
  have hfno_eq : ∀ j : Fin (fnoOutDim N),
      fnoEval T σ F (graphTimeSignal T G₀) (Δt : AddCircle T) j =
        (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize σ
          (enc (G₀.toCarrier, Δt)).ofLp j := fun j ↦ by
    have hK_half := fourierKernelEval_scalar_of_deg_one (T := T) hI (1 / 2 : ℝ)
      (fun r ↦ b₁ r + ∑ m : Fin (N * k + fnoOutDim N),
        W₁ r (fnoInputIndexEquiv N k (Sum.inl m)) * flattenGraphCarrier G₀.toCarrier m)
      (fun r ↦ W₁ r idxCos) (fun r ↦ W₁ r idxSin) hdeg1 (Δt : AddCircle T)
    have hhalf_cast : (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by norm_num
    dsimp only [F] at hK_half
    rw [hhalf_cast] at hK_half
    have hsum_v :
        ((1 / 2 : ℝ) • (1 : Matrix (Fin dHid) (Fin dHid) ℝ)).mulVec
            ((⟨W₁, b₁⟩ : NeuralNetwork.AffineLayer _ _).eval
              (graphTimeSignal T G₀ (Δt : AddCircle T))) +
          (1 / 2 : ℝ) • (⟨W₁, b₁⟩ : NeuralNetwork.AffineLayer _ _).eval
            (graphTimeSignal T G₀ (Δt : AddCircle T)) =
          W₁.mulVec (graphTimeSignal T G₀ (Δt : AddCircle T)) + b₁ := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, ← add_smul]
      norm_num [NeuralNetwork.AffineLayer.eval_def]
    have heval : fnoEval T σ F (graphTimeSignal T G₀) (Δt : AddCircle T) =
        W₂.mulVec (NeuralNetwork.multidimAct σ
          (W₁.mulVec (enc (G₀.toCarrier, Δt)).ofLp + b₁)) := by
      rw [fnoEval_apply, fnoStackEval_succ, fnoStackEval_zero, fnoLayerEval_apply]
      dsimp only [F]
      rw [hK_half, hsum_v, NeuralNetwork.AffineLayer.eval_def, add_zero]
      simp [enc]
    rw [heval]
    exact (congrFun (NeuralNetwork.ANN.realize_singleHiddenLayerMulti W₁ b₁ W₂ σ
      (enc (G₀.toCarrier, Δt)).ofLp) j).symm
  have hp_mem : (G₀.toCarrier, Δt) ∈ K_prod := ⟨⟨G₀, hG₀, rfl⟩, hΔt⟩
  have hu_mem : enc (G₀.toCarrier, Δt) ∈ K_enc := ⟨(G₀.toCarrier, Δt), hp_mem, rfl⟩
  have htarget_eq : targetFun (enc (G₀.toCarrier, Δt)) =
      flattenPhaseVec (dynamicsSolutionOp force γ ΔT G₀ Δt).phaseVec := by
    dsimp only [targetFun]; rw [hdecPair_enc _ hp_mem, PhaseGeomGraph.ofCarrier_toCarrier]
  let nnVec : EuclideanSpace ℝ (Fin (fnoOutDim N)) := WithLp.toLp 2 fun j : Fin (fnoOutDim N) ↦
    (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize σ (enc (G₀.toCarrier, Δt)).ofLp j
  let trueVec : EuclideanSpace ℝ (Fin (fnoOutDim N)) :=
    WithLp.toLp 2 (flattenPhaseVec (dynamicsSolutionOp force γ ΔT G₀ Δt).phaseVec)
  have hl2_lt : ‖nnVec - trueVec‖ < ε := by
    dsimp only [nnVec, trueVec]; rw [← htarget_eq]; exact (happrox _ hu_mem).1
  let diffZV : PhaseVec N :=
    (fnoPredictGraph T σ F G₀ Δt).phaseVec - (dynamicsSolutionOp force γ ΔT G₀ Δt).phaseVec
  have hflat_diff :
      (WithLp.toLp 2 (flattenPhaseVec diffZV) : EuclideanSpace ℝ (Fin (fnoOutDim N))) =
        nnVec - trueVec := by
    ext j
    change flattenPhaseVec diffZV j = nnVec.ofLp j - trueVec.ofLp j
    rw [flattenPhaseVec_sub, Pi.sub_apply]
    dsimp only [diffZV, nnVec, trueVec]
    rw [fnoPredictGraph_phaseVec, flattenPhaseVec_unflattenPhaseVec, hfno_eq j]
  have hnorm_zv : ‖diffZV‖ < ε :=
    (norm_phaseVec_le_toLp_flattenPhaseVec diffZV).trans_lt (hflat_diff ▸ hl2_lt)
  have hmse :
      finalMSE (fnoPredictGraph T σ F G₀ Δt).x
        (dynamicsSolutionOp force γ ΔT G₀ Δt).x < ε ^ 2 := by
    have hle := finalMSE_le_sq_toLp_flattenPhaseVec
      (fnoPredictGraph T σ F G₀ Δt).phaseVec (dynamicsSolutionOp force γ ΔT G₀ Δt).phaseVec
    rw [hflat_diff] at hle
    exact hle.trans_lt (by nlinarith [hl2_lt, norm_nonneg (nnVec - trueVec)])
  exact ⟨rfl, hnorm_zv, hmse⟩

/-! ### Continuous-Time Integral and Discretized Trajectory Loss Bounds -/

/-- Continuous-time integral trajectory error `∫ Δt in 0..ΔT, ‖pred(Δt)_Z - target(Δt)_Z‖`. -/
noncomputable def trajectoryIntegralLoss {N k : ℕ} (ΔT : ℝ)
    (pred target : ℝ → PhaseGeomGraph N k) : ℝ :=
  ∫ Δt in (0 : ℝ)..ΔT, ‖(pred Δt).phaseVec - (target Δt).phaseVec‖

theorem trajectoryIntegralLoss_def {N k : ℕ} (ΔT : ℝ) (pred target : ℝ → PhaseGeomGraph N k) :
    trajectoryIntegralLoss ΔT pred target =
      ∫ Δt in (0 : ℝ)..ΔT, ‖(pred Δt).phaseVec - (target Δt).phaseVec‖ := by rfl

@[simp] theorem trajectoryIntegralLoss_self {N k : ℕ} (ΔT : ℝ) (traj : ℝ → PhaseGeomGraph N k) :
    trajectoryIntegralLoss ΔT traj traj = 0 := by simp [trajectoryIntegralLoss]

/-- Arbitrarily small continuous-time integral trajectory loss over `[0, ΔT]` for `FNOArch` with
verified Bochner interval integrability. -/
theorem exists_fno_trajectoryIntegralLoss_lt {N k I : ℕ} (hI : 1 ≤ I)
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hnotpoly : ¬ NeuralNetwork.IsPolynomialFun σ)
    {force : (Fin N → Fin k → ℝ) → (Fin N → Vec3) → (Fin N → Vec3)}
    (hforce_cont : Continuous (Function.uncurry force))
    {γ ΔT T Lf : ℝ} [Fact (0 < T)] (hΔT : 0 ≤ ΔT) (hT : 2 * ΔT < T) (hLf : 0 ≤ Lf)
    {K_G : Set (PhaseGeomGraph N k)} (hK : IsCompact (PhaseGeomGraph.toCarrier '' K_G))
    (hforce_lip : ∀ G ∈ K_G, ∀ x₁ x₂ : Fin N → Vec3,
      ‖force G.h x₁ - force G.h x₂‖ ≤ Lf * ‖x₁ - x₂‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ (dHid : ℕ) (F : FNOArch I (fnoInDim N k) dHid (fnoOutDim N) 1),
      ∀ G₀ ∈ K_G,
        IntervalIntegrable (fun Δt ↦ ‖(fnoPredictGraph T σ F G₀ Δt).phaseVec -
            (dynamicsSolutionOp force γ ΔT G₀ Δt).phaseVec‖) MeasureTheory.volume 0 ΔT ∧
        trajectoryIntegralLoss ΔT (fnoPredictGraph T σ F G₀)
          (dynamicsSolutionOp force γ ΔT G₀) < ε := by
  have hε_scaled : 0 < ε / (ΔT + 1) := div_pos hε (by linarith)
  obtain ⟨dHid, F, hF⟩ := exists_fno_approx_dynamicsSolutionOp hI hσ hnotpoly hforce_cont
    hΔT hT hLf hK hforce_lip hε_scaled
  refine ⟨dHid, F, fun G₀ hG₀ ↦ ?_⟩
  have hint : IntervalIntegrable (fun Δt ↦ ‖(fnoPredictGraph T σ F G₀ Δt).phaseVec -
      (dynamicsSolutionOp force γ ΔT G₀ Δt).phaseVec‖) MeasureTheory.volume 0 ΔT :=
    (((continuous_fnoPredictGraph_phaseVec T hσ F G₀).continuousOn.sub
      (continuousOn_dynamicsSolutionOp_phaseVec hΔT G₀ hLf
        (hforce_lip G₀ hG₀))).norm).intervalIntegrable_of_Icc hΔT
  refine ⟨hint, ?_⟩
  rw [trajectoryIntegralLoss_def]
  have hle := intervalIntegral.integral_mono_on hΔT hint intervalIntegrable_const
    fun Δt hΔt ↦ (hF G₀ hG₀ Δt hΔt).2.1.le
  have hconst_int : (∫ _ in (0 : ℝ)..ΔT, ε / (ΔT + 1)) = ΔT * ε / (ΔT + 1) := by simp
  have hlt : ΔT * ε / (ΔT + 1) < ε := by rw [div_lt_iff₀ (by linarith)]; linarith
  exact hle.trans_lt (hconst_int.trans_lt hlt)

/-- Temporally discretized trajectory objective
`P⁻¹ * ∑_{p=1}^P ‖pred(Δt_p)_Z - target(Δt_p)_Z‖` across `P` timesteps. -/
noncomputable def discretizedTrajectoryLoss {P N k : ℕ} (steps : Fin P → ℝ)
    (pred target : ℝ → PhaseGeomGraph N k) : ℝ :=
  (P : ℝ)⁻¹ * ∑ p : Fin P, ‖(pred (steps p)).phaseVec - (target (steps p)).phaseVec‖

theorem discretizedTrajectoryLoss_def {P N k : ℕ} (steps : Fin P → ℝ)
    (pred target : ℝ → PhaseGeomGraph N k) :
    discretizedTrajectoryLoss steps pred target =
      (P : ℝ)⁻¹ * ∑ p : Fin P, ‖(pred (steps p)).phaseVec - (target (steps p)).phaseVec‖ := by rfl

/-- Every uniform grid step `uniformGridStep P 0 ΔT p` lies in `[0, ΔT]` (`0 < P`, `0 ≤ ΔT`). -/
theorem uniformGridStep_zero_mem_Icc {P : ℕ} (hP : 0 < P) {ΔT : ℝ} (hΔT : 0 ≤ ΔT) (p : Fin P) :
    uniformGridStep P 0 ΔT p ∈ Icc 0 ΔT := by
  rw [uniformGridStep_apply, zero_add]
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  refine ⟨mul_nonneg (div_nonneg (Nat.cast_nonneg _) hP_pos.le) hΔT, ?_⟩
  have hle_one : (((p.val + 1 : ℕ) : ℝ) / (P : ℝ)) ≤ 1 :=
    (div_le_one hP_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt p.isLt)
  nlinarith

/-- Simultaneous universal approximation for both the temporally discretized trajectory loss and
coordinate `averageMSE` across any `P` timesteps (`0 < P`) in `[0, ΔT]`. -/
theorem exists_fno_discretizedLoss_and_averageMSE_lt {P N k I : ℕ} (hP : 0 < P) (hI : 1 ≤ I)
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hnotpoly : ¬ NeuralNetwork.IsPolynomialFun σ)
    {force : (Fin N → Fin k → ℝ) → (Fin N → Vec3) → (Fin N → Vec3)}
    (hforce_cont : Continuous (Function.uncurry force))
    {γ ΔT T Lf : ℝ} [Fact (0 < T)] (hΔT : 0 ≤ ΔT) (hT : 2 * ΔT < T) (hLf : 0 ≤ Lf)
    {K_G : Set (PhaseGeomGraph N k)} (hK : IsCompact (PhaseGeomGraph.toCarrier '' K_G))
    (hforce_lip : ∀ G ∈ K_G, ∀ x₁ x₂ : Fin N → Vec3,
      ‖force G.h x₁ - force G.h x₂‖ ≤ Lf * ‖x₁ - x₂‖)
    {steps : Fin P → ℝ} (hsteps : ∀ p : Fin P, steps p ∈ Icc 0 ΔT) {ε : ℝ} (hε : 0 < ε) :
    ∃ (dHid : ℕ) (F : FNOArch I (fnoInDim N k) dHid (fnoOutDim N) 1),
      ∀ G₀ ∈ K_G,
        discretizedTrajectoryLoss steps (fnoPredictGraph T σ F G₀)
          (dynamicsSolutionOp force γ ΔT G₀) < ε ∧
        averageMSE (fun p ↦ (fnoPredictGraph T σ F G₀ (steps p)).x)
          (fun p ↦ (dynamicsSolutionOp force γ ΔT G₀ (steps p)).x) < ε := by
  let tol : ℝ := min ε (Real.sqrt ε)
  have htol : 0 < tol := lt_min hε (Real.sqrt_pos.mpr hε)
  obtain ⟨dHid, F, hF⟩ := exists_fno_approx_dynamicsSolutionOp hI hσ hnotpoly hforce_cont
    hΔT hT hLf hK hforce_lip htol
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have _ : Nonempty (Fin P) := Fin.pos_iff_nonempty.mp hP
  refine ⟨dHid, F, fun G₀ hG₀ ↦ ⟨?_, ?_⟩⟩
  · rw [discretizedTrajectoryLoss_def, inv_mul_lt_iff₀ hP_pos]
    refine (Finset.sum_lt_sum_of_nonempty (g := fun _ ↦ ε) Finset.univ_nonempty fun p _ ↦
      (hF G₀ hG₀ (steps p) (hsteps p)).2.1.trans_le (min_le_left _ _)).trans_eq ?_
    simp
  · rw [averageMSE_def, inv_mul_lt_iff₀ hP_pos]
    refine
      (Finset.sum_lt_sum_of_nonempty (g := fun _ ↦ ε) Finset.univ_nonempty
        fun p _ ↦ ?_).trans_eq (by simp)
    exact (hF G₀ hG₀ (steps p) (hsteps p)).2.2.trans_le
      ((pow_le_pow_left₀ htol.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt hε.le))

/-! ### Concrete Multi-Body 3D Harmonic Interaction Instantiation -/

/-- `Real.sigmoid` is not a polynomial function on `ℝ`. -/
theorem not_isPolynomialFun_sigmoid : ¬ NeuralNetwork.IsPolynomialFun Real.sigmoid := by
  intro hpoly
  obtain ⟨d, ε, hε, hall⟩ :=
    NeuralNetwork.not_exists_singleHiddenLayer_isPolynomialFun_approx_Icc hpoly
  obtain ⟨N, w₁, b₁, w₂, b₂, happrox⟩ :=
    NeuralNetwork.exists_singleHiddenLayer1D_sigmoid_approx_Icc (continuous_pow d).continuousOn hε
  obtain ⟨x, hx, hge⟩ := hall N w₁ b₁ w₂ b₂
  exact not_lt_of_ge hge (happrox x hx)

/-- Feature-modulated 3D multi-body pair-interaction force
`r_u(h, x) = ∑_w (κ / (1 + (h_u - h_w)²)) • (x_u - x_w)` with coupling strength `κ ≥ 0`. -/
noncomputable def harmonicPairForce {N : ℕ} (κ : ℝ)
    (h : Fin N → Fin 1 → ℝ) (x : Fin N → Vec3) (u : Fin N) : Vec3 :=
  ∑ w : Fin N, (κ / (1 + (h u 0 - h w 0) ^ 2)) • (x u - x w)

theorem harmonicPairForce_def {N : ℕ} (κ : ℝ)
    (h : Fin N → Fin 1 → ℝ) (x : Fin N → Vec3) (u : Fin N) :
    harmonicPairForce κ h x u =
      ∑ w : Fin N, (κ / (1 + (h u 0 - h w 0) ^ 2)) • (x u - x w) := by rfl

/-- Joint continuity of `harmonicPairForce κ` in `(h, x)`. -/
theorem continuous_uncurry_harmonicPairForce {N : ℕ} (κ : ℝ) :
    Continuous (Function.uncurry (harmonicPairForce (N := N) κ)) := by
  refine continuous_pi fun u ↦ ?_
  change Continuous fun p : (Fin N → Fin 1 → ℝ) × (Fin N → Vec3) ↦
    ∑ w : Fin N, (κ / (1 + (p.1 u 0 - p.1 w 0) ^ 2)) • (p.2 u - p.2 w)
  refine continuous_sum_finset Finset.univ fun w _ ↦ ?_
  have hu0 : Continuous (fun p : (Fin N → Fin 1 → ℝ) × (Fin N → Vec3) ↦ p.1 u 0) :=
    (continuous_apply 0).comp ((continuous_apply u).comp continuous_fst)
  have hw0 : Continuous (fun p : (Fin N → Fin 1 → ℝ) × (Fin N → Vec3) ↦ p.1 w 0) :=
    (continuous_apply 0).comp ((continuous_apply w).comp continuous_fst)
  have hcoef : Continuous (fun p : (Fin N → Fin 1 → ℝ) × (Fin N → Vec3) ↦
      κ / (1 + (p.1 u 0 - p.1 w 0) ^ 2)) :=
    continuous_const.div (continuous_const.add ((hu0.sub hw0).pow 2)) fun _ ↦ by positivity
  exact hcoef.smul
    (((continuous_apply u).comp continuous_snd).sub ((continuous_apply w).comp continuous_snd))

/-- Global spatial Lipschitz bound `2 * κ * N` on `harmonicPairForce κ h` for `0 ≤ κ`. -/
theorem norm_harmonicPairForce_sub_le {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (h : Fin N → Fin 1 → ℝ) (x₁ x₂ : Fin N → Vec3) :
    ‖harmonicPairForce κ h x₁ - harmonicPairForce κ h x₂‖ ≤
      (2 * κ * (N : ℝ)) * ‖x₁ - x₂‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun u ↦ ?_
  change ‖harmonicPairForce κ h x₁ u - harmonicPairForce κ h x₂ u‖ ≤ _
  rw [harmonicPairForce_def, harmonicPairForce_def, ← Finset.sum_sub_distrib]
  have hterm : ∀ w : Fin N,
      (κ / (1 + (h u 0 - h w 0) ^ 2)) • (x₁ u - x₁ w) -
        (κ / (1 + (h u 0 - h w 0) ^ 2)) • (x₂ u - x₂ w) =
      (κ / (1 + (h u 0 - h w 0) ^ 2)) • ((x₁ u - x₁ w) - (x₂ u - x₂ w)) :=
    fun _ ↦ (smul_sub _ _ _).symm
  simp_rw [hterm]
  refine (norm_sum_le Finset.univ _).trans
    ((Finset.sum_le_sum (g := fun _ : Fin N ↦ 2 * κ * ‖x₁ - x₂‖) fun w _ ↦ ?_).trans_eq ?_)
  · have hc_nonneg : 0 ≤ κ / (1 + (h u 0 - h w 0) ^ 2) := div_nonneg hκ (by positivity)
    have hc_le : κ / (1 + (h u 0 - h w 0) ^ 2) ≤ κ :=
      div_le_self hκ (by linarith [sq_nonneg (h u 0 - h w 0)])
    have hdiff_eq : (x₁ u - x₁ w) - (x₂ u - x₂ w) = (x₁ u - x₂ u) - (x₁ w - x₂ w) := by abel
    have hdiff_le : ‖(x₁ u - x₁ w) - (x₂ u - x₂ w)‖ ≤ 2 * ‖x₁ - x₂‖ := by
      rw [hdiff_eq]
      exact (norm_sub_le _ _).trans ((add_le_add (norm_le_pi_norm (x₁ - x₂) u)
        (norm_le_pi_norm (x₁ - x₂) w)).trans_eq (by ring))
    rw [norm_smul, Real.norm_of_nonneg hc_nonneg]
    nlinarith [norm_nonneg ((x₁ u - x₁ w) - (x₂ u - x₂ w))]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Non-vacuous concrete 3D multi-body instantiation of Fourier Neural Operator universality with
`Real.sigmoid` activation, feature-modulated 3D harmonic pair interactions, damping `γ`, unit
horizon `ΔT = 1` inside period `T > 2`, and compact closed-ball initial graph ensemble. -/
theorem exists_fno_sigmoid_approx_harmonicPairDynamics {N : ℕ} {T : ℝ} [Fact (0 < T)]
    (hT : 2 < T) (κ γ R : ℝ) (hκ : 0 ≤ κ) {ε : ℝ} (hε : 0 < ε) :
    let K_G : Set (PhaseGeomGraph N 1) :=
      PhaseGeomGraph.ofCarrier '' Metric.closedBall (0 : PhaseGraphCarrier N 1) R
    ∃ (dHid : ℕ) (F : FNOArch 1 (fnoInDim N 1) dHid (fnoOutDim N) 1),
      ∀ G₀ ∈ K_G, ∀ Δt ∈ Icc (0 : ℝ) 1,
        ‖(fnoPredictGraph T Real.sigmoid F G₀ Δt).phaseVec -
            (dynamicsSolutionOp (harmonicPairForce κ) γ 1 G₀ Δt).phaseVec‖ < ε := by
  let K_G : Set (PhaseGeomGraph N 1) :=
    PhaseGeomGraph.ofCarrier '' Metric.closedBall (0 : PhaseGraphCarrier N 1) R
  have hK_img : PhaseGeomGraph.toCarrier '' K_G =
      Metric.closedBall (0 : PhaseGraphCarrier N 1) R := by
    rw [← Set.image_comp]
    exact Set.image_id _
  have hK : IsCompact (PhaseGeomGraph.toCarrier '' K_G) := hK_img ▸ isCompact_closedBall 0 R
  have hσ_cont : Continuous Real.sigmoid := (NeuralNetwork.contDiff_sigmoid' (k := 0)).continuous
  obtain ⟨dHid, F, hF⟩ := exists_fno_approx_dynamicsSolutionOp
    (I := 1) le_rfl hσ_cont not_isPolynomialFun_sigmoid
    (continuous_uncurry_harmonicPairForce κ) (γ := γ) (ΔT := 1) (T := T)
    (Lf := 2 * κ * (N : ℝ)) zero_le_one (by linarith) (by positivity) hK
    (fun G _ ↦ norm_harmonicPairForce_sub_le hκ G.h) hε
  exact ⟨dHid, F, fun G₀ hG₀ Δt hΔt ↦ (hF G₀ hG₀ Δt hΔt).2.1⟩

end Papers.arxiv_2401_11037
