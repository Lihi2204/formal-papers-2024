module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Espinel-Ríos, José L. Avalos,
   "Hybrid physics-informed metabolic cybergenetics: process rates augmented with
   machine-learning surrogates informed by flux balance analysis", arXiv:2401.00670 (v1),
   https://arxiv.org/abs/2401.00670v1, DOI: https://doi.org/10.1021/acs.iecr.4c00001. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DirectTranscription
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

/-!
# Hybrid Physics-Informed Metabolic Cybergenetics: Core Definitions and APIs

Core mathematical structures, rate equations, optimization formulations, and parameter
specifications for the hybrid physics-informed metabolic cybergenetic framework of
Espinel-Ríos and Avalos (`arXiv:2401.00670v1`), together with complete `@[simp]`, `@[ext]`, and
definitional unfolding APIs:

1. **Prokaryotic and eukaryotic hybrid ODE dynamics** (Section 2.1–2.3, Eqs. (1)–(10)):
   `ProkaryoticDynamics`, `EukaryoticDynamics`, `IsHybridExchangeRate`, `FeedforwardSurrogate`,
   and the bridge `FeedforwardSurrogate.ofMLPSpec` to `TauCeti.Neuromanifold.MLPSpec`.
2. **Flux balance analysis (FBA) grid exploration and surrogate loss** (Section 2.5,
   Eqs. (11)–(19)): `enzymeCapacity`, `cartesianGrid`, `FBANetwork`, `IsFBAFeasible`,
   `IsFBAOptimal`, and `surrogateMSE`.
3. **Single-level model predictive control and moving / full information state estimation**
   (Section 3.1–3.2, Eqs. (20)–(27)): `samplingTime`, `HorizonControlSpec`,
   `IsProkaryoticMPCFeasible`, `IsEukaryoticMPCFeasible`, `weightedNormSq`, `EstimatorSpec`,
   `IsMHEFeasible`, `mheObjective`, `IsFIEFeasible`, and `fieObjective`.
4. **Optogenetic *Escherichia coli* vOpt itaconate biosynthesis case study** (Section 4,
   Eqs. (28)–(31), Table 1, Figs. 4–9): `OptogeneticStrainSpec`, `hillActivation`,
   `firstOrderDegradation`, `monodAcetateFactor`, `pseudoSteadyStateEnzyme`, `ecoliVOptNominal`,
   `ecoliVOptReLUSpec`, `ecoliVOptReLUParams`, `ecoliVOptSurrogate`, `ecoliVOptDynamics`, and
   `ecoliVOptFIE_P` / `ecoliVOptFIE_R`.

## Source correspondence

- Compiled source `ms.tex` (`arXiv:2401.00670v1`, up to
  `\end{document}`):
  - Eqs. (`\ref{eq:z_dyn}`)–(`\ref{eq:x0}`): `ProkaryoticDynamics`, `ProkaryoticDynamics.zRhs`,
    `ProkaryoticDynamics.eRhs`, `IsProkaryoticTrajectory`.
  - Eqs. (`\ref{eq:z_dyn_e}`)–(`\ref{eq:x0_e}`): `EukaryoticDynamics`, `EukaryoticDynamics.zRhs`,
    `EukaryoticDynamics.eRhs`, `EukaryoticDynamics.pRhs`, `IsEukaryoticTrajectory`.
  - Eqs. (`\ref{eq:qi_def}`)–(`\ref{eq:fnn_form}`): `IsHybridExchangeRate`,
    `FeedforwardSurrogate`, `FeedforwardSurrogate.evalLayer`, `FeedforwardSurrogate.eval`.
    (Note: in Eq. (10), each layer activation `sigma l` acts on the affine pre-activation in
    `ℝ^{width (l + 1)}`.)
  - Eqs. (`\ref{eq:e_k_cat}`)–(`\ref{eq:mse}`): `enzymeCapacity`, `cartesianGrid`, `FBANetwork`,
    `IsFBAFeasible`, `IsFBAOptimal`, `surrogateMSE`.
  - Eqs. (`\ref{eq:MPC_obj}`)–(`\ref{eq:g_cons_mhe}`): `samplingTime`, `HorizonControlSpec`,
    `IsProkaryoticMPCFeasible`, `IsEukaryoticMPCFeasible`, `weightedNormSq`, `EstimatorSpec`,
    `IsMHEFeasible`, `mheObjective`, `IsFIEFeasible`, `fieObjective`.
  - Eqs. (`\ref{eq:hill_activation}`)–(`\ref{eq:e_ss}`), Table 1, Figs. 4–9:
    `OptogeneticStrainSpec`, `hillActivation`, `firstOrderDegradation`, `monodAcetateFactor`,
    `pseudoSteadyStateEnzyme`, `ecoliVOptNominal`, `ecoliVOptDesignTheta2`, `ecoliVOptReLUSpec`,
    `ecoliVOptReLUParams`, `ecoliVOptSurrogate`, `ecoliVOptDynamics`, `ecoliVOptFIE_P`,
    `ecoliVOptFIE_R`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2401_00670

/-! ### 1. Prokaryotic and Eukaryotic Hybrid ODE Dynamics and Neural Surrogates -/

section HybridDynamicsDefs

/-- Hybrid physics-informed prokaryotic batch process dynamics (Eqs. (1)–(3)), coupling
extracellular concentrations `z ∈ ℝ^{nz}` (including biomass `b = z biomassIdx`), manipulatable
intracellular enzymes `e ∈ ℝ^{ne}`, and transcriptional induction inputs `u ∈ ℝ^{ne}`. -/
@[ext]
structure ProkaryoticDynamics (nz ne nθ nΘ : ℕ) where
  /-- Biomass-specific process exchange rates `q_z(z, e, θ, Θ)`. -/
  qz : (Fin nz → ℝ) → (Fin ne → ℝ) → (Fin nθ → ℝ) → (Fin nΘ → ℝ) → (Fin nz → ℝ)
  /-- Index in `z` corresponding to biomass dry weight `b` (so `μ = q_z biomassIdx`). -/
  biomassIdx : Fin nz
  /-- Input-dependent lumped transcription-translation enzyme production rates `q_{e_p}(u, θ)`. -/
  qep : (Fin ne → ℝ) → (Fin nθ → ℝ) → (Fin ne → ℝ)
  /-- First-order / state-dependent enzyme degradation rate vector `d_e(e, θ)`. -/
  de : (Fin ne → ℝ) → (Fin nθ → ℝ) → (Fin ne → ℝ)
  /-- Constant mechanistic model parameters `θ ∈ ℝ^{nθ}`. -/
  theta : Fin nθ → ℝ
  /-- Constant neural-network surrogate parameters `Θ ∈ ℝ^{nΘ}`. -/
  bigTheta : Fin nΘ → ℝ

namespace ProkaryoticDynamics

variable {nz ne nθ nΘ : ℕ}

/-- Specific cellular growth rate `μ(z, e, θ, Θ) = q_{z, biomassIdx}(z, e, θ, Θ)`. -/
def growthRate (dyn : ProkaryoticDynamics nz ne nθ nΘ) (z : Fin nz → ℝ) (e : Fin ne → ℝ) : ℝ :=
  dyn.qz z e dyn.theta dyn.bigTheta dyn.biomassIdx

/-- Defining equality for `ProkaryoticDynamics.growthRate`. -/
theorem growthRate_def (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (z : Fin nz → ℝ) (e : Fin ne → ℝ) :
    dyn.growthRate z e = dyn.qz z e dyn.theta dyn.bigTheta dyn.biomassIdx := rfl

/-- Evaluation formula for `ProkaryoticDynamics.growthRate`. -/
@[simp, grind =]
theorem growthRate_apply (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (z : Fin nz → ℝ) (e : Fin ne → ℝ) :
    dyn.growthRate z e = dyn.qz z e dyn.theta dyn.bigTheta dyn.biomassIdx := rfl

/-- Right-hand side `b · q_z(z, e, θ, Θ)` of the extracellular batch balance Eq. (1). -/
def zRhs (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (z : Fin nz → ℝ) (e : Fin ne → ℝ) : Fin nz → ℝ :=
  fun i ↦ z dyn.biomassIdx * dyn.qz z e dyn.theta dyn.bigTheta i

/-- Defining equality for `ProkaryoticDynamics.zRhs`. -/
theorem zRhs_def (dyn : ProkaryoticDynamics nz ne nθ nΘ) (z : Fin nz → ℝ) (e : Fin ne → ℝ) :
    dyn.zRhs z e = fun i ↦ z dyn.biomassIdx * dyn.qz z e dyn.theta dyn.bigTheta i := rfl

/-- Coordinate evaluation of `ProkaryoticDynamics.zRhs`. -/
@[simp, grind =]
theorem zRhs_apply (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (z : Fin nz → ℝ) (e : Fin ne → ℝ) (i : Fin nz) :
    dyn.zRhs z e i = z dyn.biomassIdx * dyn.qz z e dyn.theta dyn.bigTheta i := rfl

/-- Right-hand side `q_{e_p}(u, θ) - (μ · 1 + d_e(e, θ)) ∘ e` of the prokaryotic enzyme ODE
Eq. (2). -/
def eRhs (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (z : Fin nz → ℝ) (e u : Fin ne → ℝ) : Fin ne → ℝ :=
  fun i ↦ dyn.qep u dyn.theta i - (dyn.growthRate z e + dyn.de e dyn.theta i) * e i

/-- Defining equality for `ProkaryoticDynamics.eRhs`. -/
theorem eRhs_def (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (z : Fin nz → ℝ) (e u : Fin ne → ℝ) :
    dyn.eRhs z e u =
      fun i ↦ dyn.qep u dyn.theta i - (dyn.growthRate z e + dyn.de e dyn.theta i) * e i := rfl

/-- Coordinate evaluation of `ProkaryoticDynamics.eRhs`. -/
@[simp, grind =]
theorem eRhs_apply (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (z : Fin nz → ℝ) (e u : Fin ne → ℝ) (i : Fin ne) :
    dyn.eRhs z e u i =
      dyn.qep u dyn.theta i - (dyn.growthRate z e + dyn.de e dyn.theta i) * e i := rfl

end ProkaryoticDynamics

/-- Trajectory predicate for Eqs. (1)–(3) on `[t0, tf]` under external input trajectory `u` and
initial conditions `(z0, e0)`. -/
def IsProkaryoticTrajectory {nz ne nθ nΘ : ℕ} (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e : ℝ → Fin ne → ℝ) : Prop :=
  ContinuousOn z (Set.Icc t0 tf) ∧
  ContinuousOn e (Set.Icc t0 tf) ∧
  z t0 = z0 ∧
  e t0 = e0 ∧
  (∀ t ∈ Set.Icc t0 tf, HasDerivWithinAt z (dyn.zRhs (z t) (e t)) (Set.Icc t0 tf) t) ∧
  (∀ t ∈ Set.Icc t0 tf, HasDerivWithinAt e (dyn.eRhs (z t) (e t) (u t)) (Set.Icc t0 tf) t)

/-- Defining equality for `IsProkaryoticTrajectory`. -/
theorem isProkaryoticTrajectory_def {nz ne nθ nΘ : ℕ} (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e : ℝ → Fin ne → ℝ) :
    IsProkaryoticTrajectory dyn u t0 tf z0 e0 z e =
      (ContinuousOn z (Set.Icc t0 tf) ∧
      ContinuousOn e (Set.Icc t0 tf) ∧
      z t0 = z0 ∧
      e t0 = e0 ∧
      (∀ t ∈ Set.Icc t0 tf, HasDerivWithinAt z (dyn.zRhs (z t) (e t)) (Set.Icc t0 tf) t) ∧
      (∀ t ∈ Set.Icc t0 tf, HasDerivWithinAt e (dyn.eRhs (z t) (e t) (u t)) (Set.Icc t0 tf) t)) :=
  rfl

/-- Characterization of `IsProkaryoticTrajectory`. -/
@[simp, grind =]
theorem isProkaryoticTrajectory_iff {nz ne nθ nΘ : ℕ} (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e : ℝ → Fin ne → ℝ) :
    IsProkaryoticTrajectory dyn u t0 tf z0 e0 z e ↔
      ContinuousOn z (Set.Icc t0 tf) ∧
      ContinuousOn e (Set.Icc t0 tf) ∧
      z t0 = z0 ∧
      e t0 = e0 ∧
      (∀ t ∈ Set.Icc t0 tf, HasDerivWithinAt z (dyn.zRhs (z t) (e t)) (Set.Icc t0 tf) t) ∧
      (∀ t ∈ Set.Icc t0 tf, HasDerivWithinAt e (dyn.eRhs (z t) (e t) (u t)) (Set.Icc t0 tf) t) :=
  Iff.rfl

/-- Multiplicative macro-scale hybrid exchange rate ansatz `q_{z,i} = v_{ext,i}(e, Θ) · h(z, θ)`
(Eq. (8)), decomposing process rates into FBA-informed exchange fluxes and macro-kinetic
modulation `h`. -/
def IsHybridExchangeRate {nz ne nθ nΘ : ℕ}
    (qz : (Fin nz → ℝ) → (Fin ne → ℝ) → (Fin nθ → ℝ) → (Fin nΘ → ℝ) → (Fin nz → ℝ))
    (vExt : (Fin ne → ℝ) → (Fin nΘ → ℝ) → (Fin nz → ℝ))
    (h : (Fin nz → ℝ) → (Fin nθ → ℝ) → ℝ) : Prop :=
  ∀ z e theta bigTheta i, qz z e theta bigTheta i = vExt e bigTheta i * h z theta

/-- Defining equality for `IsHybridExchangeRate`. -/
theorem isHybridExchangeRate_def {nz ne nθ nΘ : ℕ}
    (qz : (Fin nz → ℝ) → (Fin ne → ℝ) → (Fin nθ → ℝ) → (Fin nΘ → ℝ) → (Fin nz → ℝ))
    (vExt : (Fin ne → ℝ) → (Fin nΘ → ℝ) → (Fin nz → ℝ))
    (h : (Fin nz → ℝ) → (Fin nθ → ℝ) → ℝ) :
    IsHybridExchangeRate qz vExt h =
      (∀ z e theta bigTheta i, qz z e theta bigTheta i = vExt e bigTheta i * h z theta) := rfl

/-- Characterization of `IsHybridExchangeRate`. -/
@[simp, grind =]
theorem isHybridExchangeRate_iff {nz ne nθ nΘ : ℕ}
    (qz : (Fin nz → ℝ) → (Fin ne → ℝ) → (Fin nθ → ℝ) → (Fin nΘ → ℝ) → (Fin nz → ℝ))
    (vExt : (Fin ne → ℝ) → (Fin nΘ → ℝ) → (Fin nz → ℝ))
    (h : (Fin nz → ℝ) → (Fin nθ → ℝ) → ℝ) :
    IsHybridExchangeRate qz vExt h ↔
      ∀ z e theta bigTheta i, qz z e theta bigTheta i = vExt e bigTheta i * h z theta := Iff.rfl

/-- Hybrid physics-informed eukaryotic batch process dynamics (Eqs. (4)–(7)), separating nuclear
mRNA transcription `p ∈ ℝ^{ne}` from cytoplasmic translation into manipulatable enzymes
`e ∈ ℝ^{ne}`. -/
@[ext]
structure EukaryoticDynamics (nz ne nθ nΘ : ℕ) where
  /-- Biomass-specific process exchange rates `q_z(z, e, θ, Θ)`. -/
  qz : (Fin nz → ℝ) → (Fin ne → ℝ) → (Fin nθ → ℝ) → (Fin nΘ → ℝ) → (Fin nz → ℝ)
  /-- Index in `z` corresponding to biomass dry weight `b`. -/
  biomassIdx : Fin nz
  /-- Cytoplasmic mRNA-dependent translation rates `q_{e_e}(p, θ)`. -/
  qee : (Fin ne → ℝ) → (Fin nθ → ℝ) → (Fin ne → ℝ)
  /-- Enzyme degradation rates `d_e(e, θ)`. -/
  de : (Fin ne → ℝ) → (Fin nθ → ℝ) → (Fin ne → ℝ)
  /-- Nuclear input-dependent transcription rates `q_p(u, θ)`. -/
  qp : (Fin ne → ℝ) → (Fin nθ → ℝ) → (Fin ne → ℝ)
  /-- mRNA transcript degradation rates `d_p(p, θ)`. -/
  dp : (Fin ne → ℝ) → (Fin nθ → ℝ) → (Fin ne → ℝ)
  /-- Constant mechanistic model parameters `θ ∈ ℝ^{nθ}`. -/
  theta : Fin nθ → ℝ
  /-- Constant neural-network surrogate parameters `Θ ∈ ℝ^{nΘ}`. -/
  bigTheta : Fin nΘ → ℝ

namespace EukaryoticDynamics

variable {nz ne nθ nΘ : ℕ}

/-- Specific cellular growth rate `μ(z, e, θ, Θ)` for `EukaryoticDynamics`. -/
def growthRate (dyn : EukaryoticDynamics nz ne nθ nΘ) (z : Fin nz → ℝ) (e : Fin ne → ℝ) : ℝ :=
  dyn.qz z e dyn.theta dyn.bigTheta dyn.biomassIdx

/-- Defining equality for `EukaryoticDynamics.growthRate`. -/
theorem growthRate_def (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (z : Fin nz → ℝ) (e : Fin ne → ℝ) :
    dyn.growthRate z e = dyn.qz z e dyn.theta dyn.bigTheta dyn.biomassIdx := rfl

/-- Evaluation formula for `EukaryoticDynamics.growthRate`. -/
@[simp, grind =]
theorem growthRate_apply (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (z : Fin nz → ℝ) (e : Fin ne → ℝ) :
    dyn.growthRate z e = dyn.qz z e dyn.theta dyn.bigTheta dyn.biomassIdx := rfl

/-- Right-hand side of the eukaryotic extracellular state ODE Eq. (4). -/
def zRhs (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (z : Fin nz → ℝ) (e : Fin ne → ℝ) : Fin nz → ℝ :=
  fun i ↦ z dyn.biomassIdx * dyn.qz z e dyn.theta dyn.bigTheta i

/-- Defining equality for `EukaryoticDynamics.zRhs`. -/
theorem zRhs_def (dyn : EukaryoticDynamics nz ne nθ nΘ) (z : Fin nz → ℝ) (e : Fin ne → ℝ) :
    dyn.zRhs z e = fun i ↦ z dyn.biomassIdx * dyn.qz z e dyn.theta dyn.bigTheta i := rfl

/-- Coordinate evaluation of `EukaryoticDynamics.zRhs`. -/
@[simp, grind =]
theorem zRhs_apply (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (z : Fin nz → ℝ) (e : Fin ne → ℝ) (i : Fin nz) :
    dyn.zRhs z e i = z dyn.biomassIdx * dyn.qz z e dyn.theta dyn.bigTheta i := rfl

/-- Right-hand side of the eukaryotic enzyme translation ODE Eq. (5). -/
def eRhs (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (z : Fin nz → ℝ) (e p : Fin ne → ℝ) : Fin ne → ℝ :=
  fun i ↦ dyn.qee p dyn.theta i - (dyn.growthRate z e + dyn.de e dyn.theta i) * e i

/-- Defining equality for `EukaryoticDynamics.eRhs`. -/
theorem eRhs_def (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (z : Fin nz → ℝ) (e p : Fin ne → ℝ) :
    dyn.eRhs z e p =
      fun i ↦ dyn.qee p dyn.theta i - (dyn.growthRate z e + dyn.de e dyn.theta i) * e i := rfl

/-- Coordinate evaluation of `EukaryoticDynamics.eRhs`. -/
@[simp, grind =]
theorem eRhs_apply (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (z : Fin nz → ℝ) (e p : Fin ne → ℝ) (i : Fin ne) :
    dyn.eRhs z e p i =
      dyn.qee p dyn.theta i - (dyn.growthRate z e + dyn.de e dyn.theta i) * e i := rfl

/-- Right-hand side of the eukaryotic mRNA transcription ODE Eq. (6). -/
def pRhs (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (z : Fin nz → ℝ) (e p u : Fin ne → ℝ) : Fin ne → ℝ :=
  fun i ↦ dyn.qp u dyn.theta i - (dyn.growthRate z e + dyn.dp p dyn.theta i) * p i

/-- Defining equality for `EukaryoticDynamics.pRhs`. -/
theorem pRhs_def (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (z : Fin nz → ℝ) (e p u : Fin ne → ℝ) :
    dyn.pRhs z e p u =
      fun i ↦ dyn.qp u dyn.theta i - (dyn.growthRate z e + dyn.dp p dyn.theta i) * p i := rfl

/-- Coordinate evaluation of `EukaryoticDynamics.pRhs`. -/
@[simp, grind =]
theorem pRhs_apply (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (z : Fin nz → ℝ) (e p u : Fin ne → ℝ) (i : Fin ne) :
    dyn.pRhs z e p u i =
      dyn.qp u dyn.theta i - (dyn.growthRate z e + dyn.dp p dyn.theta i) * p i := rfl

end EukaryoticDynamics

/-- Trajectory predicate for Eqs. (4)–(7) on `[t0, tf]` under input `u` and initial state
`(z0, e0, p0)`. -/
def IsEukaryoticTrajectory {nz ne nθ nΘ : ℕ} (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e p : ℝ → Fin ne → ℝ) : Prop :=
  ContinuousOn z (Set.Icc t0 tf) ∧
  ContinuousOn e (Set.Icc t0 tf) ∧
  ContinuousOn p (Set.Icc t0 tf) ∧
  z t0 = z0 ∧
  e t0 = e0 ∧
  p t0 = p0 ∧
  (∀ t ∈ Set.Icc t0 tf, HasDerivWithinAt z (dyn.zRhs (z t) (e t)) (Set.Icc t0 tf) t) ∧
  (∀ t ∈ Set.Icc t0 tf, HasDerivWithinAt e (dyn.eRhs (z t) (e t) (p t)) (Set.Icc t0 tf) t) ∧
  (∀ t ∈ Set.Icc t0 tf, HasDerivWithinAt p (dyn.pRhs (z t) (e t) (p t) (u t)) (Set.Icc t0 tf) t)

/-- Defining equality for `IsEukaryoticTrajectory`. -/
theorem isEukaryoticTrajectory_def {nz ne nθ nΘ : ℕ} (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e p : ℝ → Fin ne → ℝ) :
    IsEukaryoticTrajectory dyn u t0 tf z0 e0 p0 z e p =
      (ContinuousOn z (Set.Icc t0 tf) ∧
      ContinuousOn e (Set.Icc t0 tf) ∧
      ContinuousOn p (Set.Icc t0 tf) ∧
      z t0 = z0 ∧
      e t0 = e0 ∧
      p t0 = p0 ∧
      (∀ t ∈ Set.Icc t0 tf, HasDerivWithinAt z (dyn.zRhs (z t) (e t)) (Set.Icc t0 tf) t) ∧
      (∀ t ∈ Set.Icc t0 tf, HasDerivWithinAt e (dyn.eRhs (z t) (e t) (p t)) (Set.Icc t0 tf) t) ∧
      (∀ t ∈ Set.Icc t0 tf,
        HasDerivWithinAt p (dyn.pRhs (z t) (e t) (p t) (u t)) (Set.Icc t0 tf) t)) := rfl

/-- Characterization of `IsEukaryoticTrajectory`. -/
@[simp, grind =]
theorem isEukaryoticTrajectory_iff {nz ne nθ nΘ : ℕ} (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e p : ℝ → Fin ne → ℝ) :
    IsEukaryoticTrajectory dyn u t0 tf z0 e0 p0 z e p ↔
      ContinuousOn z (Set.Icc t0 tf) ∧
      ContinuousOn e (Set.Icc t0 tf) ∧
      ContinuousOn p (Set.Icc t0 tf) ∧
      z t0 = z0 ∧
      e t0 = e0 ∧
      p t0 = p0 ∧
      (∀ t ∈ Set.Icc t0 tf, HasDerivWithinAt z (dyn.zRhs (z t) (e t)) (Set.Icc t0 tf) t) ∧
      (∀ t ∈ Set.Icc t0 tf, HasDerivWithinAt e (dyn.eRhs (z t) (e t) (p t)) (Set.Icc t0 tf) t) ∧
      (∀ t ∈ Set.Icc t0 tf,
        HasDerivWithinAt p (dyn.pRhs (z t) (e t) (p t) (u t)) (Set.Icc t0 tf) t) := Iff.rfl

/-- Scalar Rectified Linear Unit (ReLU) activation `x ↦ max x 0`. -/
def reluAct (x : ℝ) : ℝ := max x 0

/-- Defining equality for `reluAct`. -/
theorem reluAct_def (x : ℝ) : reluAct x = max x 0 := rfl

/-- Evaluation formula for `reluAct`. -/
@[simp, grind =]
theorem reluAct_apply (x : ℝ) : reluAct x = max x 0 := rfl

/-- Coordinatewise ReLU activation on `Fin n → ℝ`. -/
def reluVec (n : ℕ) (v : Fin n → ℝ) : Fin n → ℝ := fun i ↦ reluAct (v i)

/-- Defining equality for `reluVec`. -/
theorem reluVec_def (n : ℕ) (v : Fin n → ℝ) : reluVec n v = fun i ↦ reluAct (v i) := rfl

/-- Coordinate evaluation of `reluVec`. -/
@[simp, grind =]
theorem reluVec_apply (n : ℕ) (v : Fin n → ℝ) (i : Fin n) : reluVec n v i = reluAct (v i) := rfl

/-- Multilayer feedforward neural-network surrogate `f_NN(e, Θ)` of depth `L` (Eqs. (9)–(10)),
mapping input layer `width 0` through `L` affine-plus-activation layers to `width (Fin.last L)`. -/
@[ext]
structure FeedforwardSurrogate (L : ℕ) where
  /-- Layer widths `n_{a_0}, ..., n_{a_L}`. -/
  width : Fin (L + 1) → ℕ
  /-- Layer activation maps `σ_l : ℝ^{n_{a_l}} → ℝ^{n_{a_l}}` for `1 ≤ l ≤ L`. -/
  activation : (l : Fin L) → (Fin (width l.succ) → ℝ) → (Fin (width l.succ) → ℝ)
  /-- Weight matrices `W_l ∈ ℝ^{n_{a_l} × n_{a_{l-1}}}`. -/
  weights : (l : Fin L) → Matrix (Fin (width l.succ)) (Fin (width l.castSucc)) ℝ
  /-- Bias vectors `b_l ∈ ℝ^{n_{a_l}}`. -/
  biases : (l : Fin L) → (Fin (width l.succ) → ℝ)

namespace FeedforwardSurrogate

variable {L : ℕ}

/-- Layer-by-layer forward propagation `a_l` (Eq. (10)) starting from `a_0 = x`. -/
def evalLayer (net : FeedforwardSurrogate L) (x : Fin (net.width 0) → ℝ) :
    (l : Fin (L + 1)) → Fin (net.width l) → ℝ :=
  Fin.induction x fun l aPrev ↦ net.activation l (net.weights l *ᵥ aPrev + net.biases l)

/-- Zeroth layer activation equals the network input `x`. -/
@[simp, grind =]
theorem evalLayer_zero (net : FeedforwardSurrogate L) (x : Fin (net.width 0) → ℝ) :
    net.evalLayer x 0 = x :=
  Fin.induction_zero ..

/-- Recursive layer transition `a_{l+1} = σ_l(W_l a_l + b_l)` (Eq. (10)). -/
@[simp, grind =]
theorem evalLayer_succ (net : FeedforwardSurrogate L) (x : Fin (net.width 0) → ℝ) (l : Fin L) :
    net.evalLayer x l.succ =
      net.activation l (net.weights l *ᵥ net.evalLayer x l.castSucc + net.biases l) :=
  Fin.induction_succ ..

/-- Output vector `a_{n_l} = f_NN(e, Θ)` of a `FeedforwardSurrogate` (Eq. (9)). -/
def eval (net : FeedforwardSurrogate L) (x : Fin (net.width 0) → ℝ) :
    Fin (net.width (Fin.last L)) → ℝ :=
  net.evalLayer x (Fin.last L)

/-- Defining equality for `FeedforwardSurrogate.eval`. -/
theorem eval_def (net : FeedforwardSurrogate L) (x : Fin (net.width 0) → ℝ) :
    net.eval x = net.evalLayer x (Fin.last L) := rfl

/-- Canonical embedding of a `TauCeti.Neuromanifold.MLPSpec ℝ L` and parameter vector `θ` into
`FeedforwardSurrogate L`. -/
def ofMLPSpec (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters) :
    FeedforwardSurrogate L where
  width := A.width
  activation l v j := A.layerActivation l (v j)
  weights l := (θ l).1
  biases l := (θ l).2

/-- Width projection of `FeedforwardSurrogate.ofMLPSpec`. -/
@[simp]
theorem ofMLPSpec_width (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters) :
    (ofMLPSpec A θ).width = A.width := rfl

/-- Activation projection of `FeedforwardSurrogate.ofMLPSpec`. -/
@[simp]
theorem ofMLPSpec_activation (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters)
    (l : Fin L) (v : Fin (A.width l.succ) → ℝ) (j : Fin (A.width l.succ)) :
    (ofMLPSpec A θ).activation l v j = A.layerActivation l (v j) := rfl

/-- Weight matrix projection of `FeedforwardSurrogate.ofMLPSpec`. -/
@[simp]
theorem ofMLPSpec_weights (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters)
    (l : Fin L) :
    (ofMLPSpec A θ).weights l = (θ l).1 := rfl

/-- Bias vector projection of `FeedforwardSurrogate.ofMLPSpec`. -/
@[simp]
theorem ofMLPSpec_biases (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters)
    (l : Fin L) :
    (ofMLPSpec A θ).biases l = (θ l).2 := rfl

end FeedforwardSurrogate

end HybridDynamicsDefs

/-! ### 2. Flux Balance Analysis (FBA) Grid Exploration and Surrogate MSE Loss -/

section FBASurrogateDefs

/-- Enzyme-capacity relationship `e_i = |v_{man,i} / k_{cat,i}|` (Eq. (11)). -/
noncomputable def enzymeCapacity {ne : ℕ} (vMan kCat : Fin ne → ℝ) : Fin ne → ℝ :=
  fun i ↦ |vMan i / kCat i|

/-- Defining equality for `enzymeCapacity`. -/
theorem enzymeCapacity_def {ne : ℕ} (vMan kCat : Fin ne → ℝ) :
    enzymeCapacity vMan kCat = fun i ↦ |vMan i / kCat i| := rfl

/-- Coordinate evaluation of `enzymeCapacity`. -/
@[simp, grind =]
theorem enzymeCapacity_apply {ne : ℕ} (vMan kCat : Fin ne → ℝ) (i : Fin ne) :
    enzymeCapacity vMan kCat i = |vMan i / kCat i| := rfl

/-- Cartesian exploration grid `𝔾 = ∏_r 𝕍_{man,r}` over manipulatable flux discretizations
(Eq. (12)). -/
def cartesianGrid {ne : ℕ} (V : Fin ne → Finset ℝ) : Finset (Fin ne → ℝ) :=
  Fintype.piFinset V

/-- Defining equality for `cartesianGrid`. -/
theorem cartesianGrid_def {ne : ℕ} (V : Fin ne → Finset ℝ) :
    cartesianGrid V = Fintype.piFinset V := rfl

/-- Membership characterization for `cartesianGrid`. -/
@[simp, grind =]
theorem mem_cartesianGrid_iff {ne : ℕ} (V : Fin ne → Finset ℝ) (g : Fin ne → ℝ) :
    g ∈ cartesianGrid V ↔ ∀ r, g r ∈ V r :=
  Fintype.mem_piFinset

/-- Stoichiometric Flux Balance Analysis (FBA) network with manipulatable fluxes
`v_{man} ⊆ v`, extracellular exchange fluxes `v_{ext} ⊆ v`, enzyme-capacity catalytic constants
`k_{cat}`, and cellular objective `F(v, e)` (Eqs. (13)–(17)). -/
@[ext]
structure FBANetwork (nm nv ne nz : ℕ) where
  /-- Stoichiometric matrix `S ∈ ℝ^{nm × nv}`. -/
  S : Matrix (Fin nm) (Fin nv) ℝ
  /-- Lower flux bounds `v_{min} ∈ ℝ^{nv}`. -/
  vMin : Fin nv → ℝ
  /-- Upper flux bounds `v_{max} ∈ ℝ^{nv}`. -/
  vMax : Fin nv → ℝ
  /-- Indices of manipulatable intracellular fluxes `v_{man} ⊆ v`. -/
  manIdx : Fin ne → Fin nv
  /-- Indices of extracellular exchange fluxes `v_{ext} ⊆ v`. -/
  extIdx : Fin nz → Fin nv
  /-- Enzyme catalytic turnover constants `k_{cat} ∈ ℝ^{ne}`. -/
  kCat : Fin ne → ℝ
  /-- Cellular objective function `F(v, e)` maximized in FBA. -/
  obj : (Fin nv → ℝ) → (Fin ne → ℝ) → ℝ

namespace FBANetwork

variable {nm nv ne nz : ℕ}

/-- Projection extracting manipulatable intracellular fluxes `v_{man}` from `v`. -/
def vMan (net : FBANetwork nm nv ne nz) (v : Fin nv → ℝ) : Fin ne → ℝ :=
  fun i ↦ v (net.manIdx i)

/-- Defining equality for `FBANetwork.vMan`. -/
theorem vMan_def (net : FBANetwork nm nv ne nz) (v : Fin nv → ℝ) :
    net.vMan v = fun i ↦ v (net.manIdx i) := rfl

/-- Coordinate evaluation of `FBANetwork.vMan`. -/
@[simp, grind =]
theorem vMan_apply (net : FBANetwork nm nv ne nz) (v : Fin nv → ℝ) (i : Fin ne) :
    net.vMan v i = v (net.manIdx i) := rfl

/-- Projection extracting extracellular exchange fluxes `v_{ext}` from `v`. -/
def vExt (net : FBANetwork nm nv ne nz) (v : Fin nv → ℝ) : Fin nz → ℝ :=
  fun i ↦ v (net.extIdx i)

/-- Defining equality for `FBANetwork.vExt`. -/
theorem vExt_def (net : FBANetwork nm nv ne nz) (v : Fin nv → ℝ) :
    net.vExt v = fun i ↦ v (net.extIdx i) := rfl

/-- Coordinate evaluation of `FBANetwork.vExt`. -/
@[simp, grind =]
theorem vExt_apply (net : FBANetwork nm nv ne nz) (v : Fin nv → ℝ) (i : Fin nz) :
    net.vExt v i = v (net.extIdx i) := rfl

/-- FBA feasibility predicate for `(v, e)` at grid point `g` (Eqs. (14)–(17)). -/
def IsFBAFeasible (net : FBANetwork nm nv ne nz) (g : Fin ne → ℝ)
    (v : Fin nv → ℝ) (e : Fin ne → ℝ) : Prop :=
  net.S *ᵥ v = 0 ∧
  (∀ r, net.vMin r ≤ v r ∧ v r ≤ net.vMax r) ∧
  net.vMan v = g ∧
  e = enzymeCapacity g net.kCat

/-- Defining equality for `FBANetwork.IsFBAFeasible`. -/
theorem isFBAFeasible_def (net : FBANetwork nm nv ne nz) (g : Fin ne → ℝ)
    (v : Fin nv → ℝ) (e : Fin ne → ℝ) :
    net.IsFBAFeasible g v e =
      (net.S *ᵥ v = 0 ∧
      (∀ r, net.vMin r ≤ v r ∧ v r ≤ net.vMax r) ∧
      net.vMan v = g ∧
      e = enzymeCapacity g net.kCat) := rfl

/-- Characterization of `FBANetwork.IsFBAFeasible`. -/
@[simp, grind =]
theorem isFBAFeasible_iff (net : FBANetwork nm nv ne nz) (g : Fin ne → ℝ)
    (v : Fin nv → ℝ) (e : Fin ne → ℝ) :
    net.IsFBAFeasible g v e ↔
      net.S *ᵥ v = 0 ∧
      (∀ r, net.vMin r ≤ v r ∧ v r ≤ net.vMax r) ∧
      net.vMan v = g ∧
      e = enzymeCapacity g net.kCat := Iff.rfl

/-- FBA optimality predicate maximizing `F(v, e)` over `IsFBAFeasible net g` (Eq. (13)). -/
def IsFBAOptimal (net : FBANetwork nm nv ne nz) (g : Fin ne → ℝ)
    (v : Fin nv → ℝ) (e : Fin ne → ℝ) : Prop :=
  net.IsFBAFeasible g v e ∧
    ∀ v' e', net.IsFBAFeasible g v' e' → net.obj v' e' ≤ net.obj v e

/-- Defining equality for `FBANetwork.IsFBAOptimal`. -/
theorem isFBAOptimal_def (net : FBANetwork nm nv ne nz) (g : Fin ne → ℝ)
    (v : Fin nv → ℝ) (e : Fin ne → ℝ) :
    net.IsFBAOptimal g v e =
      (net.IsFBAFeasible g v e ∧
        ∀ v' e', net.IsFBAFeasible g v' e' → net.obj v' e' ≤ net.obj v e) := rfl

/-- Characterization of `FBANetwork.IsFBAOptimal`. -/
@[simp, grind =]
theorem isFBAOptimal_iff (net : FBANetwork nm nv ne nz) (g : Fin ne → ℝ)
    (v : Fin nv → ℝ) (e : Fin ne → ℝ) :
    net.IsFBAOptimal g v e ↔
      net.IsFBAFeasible g v e ∧
        ∀ v' e', net.IsFBAFeasible g v' e' → net.obj v' e' ≤ net.obj v e := Iff.rfl

end FBANetwork

/-- Mean squared error training loss `MSE = (1 / (n_g * n_z)) ∑_{j,i} (y_{j,i} - ŷ_{j,i})^2`
across `n_g` FBA grid solutions and `n_z` exchange flux labels (Eq. (19)). -/
noncomputable def surrogateMSE {ng nz : ℕ} (yTrue yPred : Fin ng → Fin nz → ℝ) : ℝ :=
  (1 / ((ng : ℝ) * (nz : ℝ))) * ∑ j : Fin ng, ∑ i : Fin nz, (yTrue j i - yPred j i) ^ 2

/-- Defining equality for `surrogateMSE`. -/
theorem surrogateMSE_def {ng nz : ℕ} (yTrue yPred : Fin ng → Fin nz → ℝ) :
    surrogateMSE yTrue yPred =
      (1 / ((ng : ℝ) * (nz : ℝ))) *
        ∑ j : Fin ng, ∑ i : Fin nz, (yTrue j i - yPred j i) ^ 2 := rfl

/-- Evaluation formula for `surrogateMSE`. -/
@[simp, grind =]
theorem surrogateMSE_apply {ng nz : ℕ} (yTrue yPred : Fin ng → Fin nz → ℝ) :
    surrogateMSE yTrue yPred =
      (1 / ((ng : ℝ) * (nz : ℝ))) *
        ∑ j : Fin ng, ∑ i : Fin nz, (yTrue j i - yPred j i) ^ 2 := rfl

end FBASurrogateDefs

/-! ### 3. Model Predictive Control and Moving / Full Information Estimation -/

section ControlEstimationDefs

/-- Equidistant sampling instant `t_k := k · h_s` for step `k ∈ ℕ` and step size `h_s`. -/
def samplingTime (hs : ℝ) (k : ℕ) : ℝ := (k : ℝ) * hs

/-- Defining equality for `samplingTime`. -/
theorem samplingTime_def (hs : ℝ) (k : ℕ) : samplingTime hs k = (k : ℝ) * hs := rfl

/-- Evaluation formula for `samplingTime`. -/
@[simp, grind =]
theorem samplingTime_apply (hs : ℝ) (k : ℕ) : samplingTime hs k = (k : ℝ) * hs := rfl

/-- Equivalence packing prokaryotic state `(z, e)` into `x = [z^T, e^T]^T ∈ ℝ^{nz + ne}`. -/
def packProkaryoticState {nz ne : ℕ} :
    (Fin nz → ℝ) × (Fin ne → ℝ) ≃ (Fin (nz + ne) → ℝ) where
  toFun p := Fin.append p.1 p.2
  invFun x := (fun i ↦ x (Fin.castAdd ne i), fun j ↦ x (Fin.natAdd nz j))
  left_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv x := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp [Fin.append_left]
    · simp [Fin.append_right]

/-- Forward application of `packProkaryoticState` on the first block `z`. -/
@[simp]
theorem packProkaryoticState_castAdd {nz ne : ℕ}
    (z : Fin nz → ℝ) (e : Fin ne → ℝ) (i : Fin nz) :
    packProkaryoticState (z, e) (Fin.castAdd ne i) = z i :=
  Fin.append_left z e i

/-- Forward application of `packProkaryoticState` on the second block `e`. -/
@[simp]
theorem packProkaryoticState_natAdd {nz ne : ℕ}
    (z : Fin nz → ℝ) (e : Fin ne → ℝ) (j : Fin ne) :
    packProkaryoticState (z, e) (Fin.natAdd nz j) = e j :=
  Fin.append_right z e j

/-- Equivalence packing eukaryotic state `(z, e, p)` into
`x = [z^T, e^T, p^T]^T ∈ ℝ^{nz + ne + ne}`. -/
def packEukaryoticState {nz ne : ℕ} :
    (Fin nz → ℝ) × (Fin ne → ℝ) × (Fin ne → ℝ) ≃ (Fin (nz + ne + ne) → ℝ) where
  toFun q := Fin.append (Fin.append q.1 q.2.1) q.2.2
  invFun x :=
    (fun i ↦ x (Fin.castAdd ne (Fin.castAdd ne i)),
     fun j ↦ x (Fin.castAdd ne (Fin.natAdd nz j)),
     fun k ↦ x (Fin.natAdd (nz + ne) k))
  left_inv q := by
    rcases q with ⟨z, e, p⟩
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_left, Fin.append_right]
    · simp [Fin.append_right]
  right_inv x := by
    ext idx
    refine Fin.addCases (fun m ↦ ?_) (fun k ↦ ?_) idx
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m
      · simp [Fin.append_left]
      · simp [Fin.append_left, Fin.append_right]
    · simp [Fin.append_right]

/-- First-block projection of `packEukaryoticState`. -/
@[simp]
theorem packEukaryoticState_fst {nz ne : ℕ}
    (z : Fin nz → ℝ) (e p : Fin ne → ℝ) (i : Fin nz) :
    packEukaryoticState (z, e, p) (Fin.castAdd ne (Fin.castAdd ne i)) = z i := by
  simp [packEukaryoticState, Fin.append_left]

/-- Second-block projection of `packEukaryoticState`. -/
@[simp]
theorem packEukaryoticState_snd {nz ne : ℕ}
    (z : Fin nz → ℝ) (e p : Fin ne → ℝ) (j : Fin ne) :
    packEukaryoticState (z, e, p) (Fin.castAdd ne (Fin.natAdd nz j)) = e j := by
  simp [packEukaryoticState, Fin.append_left, Fin.append_right]

/-- Third-block projection of `packEukaryoticState`. -/
@[simp]
theorem packEukaryoticState_thd {nz ne : ℕ}
    (z : Fin nz → ℝ) (e p : Fin ne → ℝ) (k : Fin ne) :
    packEukaryoticState (z, e, p) (Fin.natAdd (nz + ne) k) = p k := by
  simp [packEukaryoticState, Fin.append_right]

/-- Single-level receding-horizon / open-loop optimal control specification (Eqs. (20)–(25)),
with path inequality constraints `0 ≤ g_p(x, u)` and trajectory objective `J(x, u)`. -/
@[ext]
structure HorizonControlSpec (nx nu ngp : ℕ) where
  /-- Path inequality constraint vector `g_p(x, u) ≥ 0`. -/
  gp : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin ngp → ℝ)
  /-- Process efficiency objective functional `J(x, u)` to maximize. -/
  obj : (ℝ → Fin nx → ℝ) → (ℝ → Fin nu → ℝ) → ℝ

/-- Feasibility at sampling index `k` over prediction horizon `[t_k, th]` for prokaryotic MPC / OLO
(Eqs. (20)–(25)). At `k = 0`, `z0` and `e0` are free initial states; at `k > 0`, the initial state
at `t_k` is fixed to `(zk, ek)`. -/
def IsProkaryoticMPCFeasible {nz ne nθ nΘ ngp : ℕ}
    (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (ctrl : HorizonControlSpec (nz + ne) ne ngp)
    (hs th : ℝ) (k : ℕ) (zk : Fin nz → ℝ) (ek : Fin ne → ℝ)
    (z0 : Fin nz → ℝ) (e0 : Fin ne → ℝ)
    (u : ℝ → Fin ne → ℝ) (z : ℝ → Fin nz → ℝ) (e : ℝ → Fin ne → ℝ) : Prop :=
  IsProkaryoticTrajectory dyn u (samplingTime hs k) th z0 e0 z e ∧
  (k ≠ 0 → z0 = zk ∧ e0 = ek) ∧
  (∀ t ∈ Set.Icc (samplingTime hs k) th,
    ∀ j, 0 ≤ ctrl.gp (packProkaryoticState (z t, e t)) (u t) j)

/-- Defining equality for `IsProkaryoticMPCFeasible`. -/
theorem isProkaryoticMPCFeasible_def {nz ne nθ nΘ ngp : ℕ}
    (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (ctrl : HorizonControlSpec (nz + ne) ne ngp)
    (hs th : ℝ) (k : ℕ) (zk : Fin nz → ℝ) (ek : Fin ne → ℝ)
    (z0 : Fin nz → ℝ) (e0 : Fin ne → ℝ)
    (u : ℝ → Fin ne → ℝ) (z : ℝ → Fin nz → ℝ) (e : ℝ → Fin ne → ℝ) :
    IsProkaryoticMPCFeasible dyn ctrl hs th k zk ek z0 e0 u z e =
      (IsProkaryoticTrajectory dyn u (samplingTime hs k) th z0 e0 z e ∧
      (k ≠ 0 → z0 = zk ∧ e0 = ek) ∧
      (∀ t ∈ Set.Icc (samplingTime hs k) th,
        ∀ j, 0 ≤ ctrl.gp (packProkaryoticState (z t, e t)) (u t) j)) := rfl

/-- Characterization of `IsProkaryoticMPCFeasible`. -/
@[simp, grind =]
theorem isProkaryoticMPCFeasible_iff {nz ne nθ nΘ ngp : ℕ}
    (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (ctrl : HorizonControlSpec (nz + ne) ne ngp)
    (hs th : ℝ) (k : ℕ) (zk : Fin nz → ℝ) (ek : Fin ne → ℝ)
    (z0 : Fin nz → ℝ) (e0 : Fin ne → ℝ)
    (u : ℝ → Fin ne → ℝ) (z : ℝ → Fin nz → ℝ) (e : ℝ → Fin ne → ℝ) :
    IsProkaryoticMPCFeasible dyn ctrl hs th k zk ek z0 e0 u z e ↔
      IsProkaryoticTrajectory dyn u (samplingTime hs k) th z0 e0 z e ∧
      (k ≠ 0 → z0 = zk ∧ e0 = ek) ∧
      (∀ t ∈ Set.Icc (samplingTime hs k) th,
        ∀ j, 0 ≤ ctrl.gp (packProkaryoticState (z t, e t)) (u t) j) := Iff.rfl

/-- Optimality predicate for prokaryotic MPC / OLO at sampling step `k` (Eq. (20)). -/
def IsProkaryoticMPCOptimal {nz ne nθ nΘ ngp : ℕ}
    (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (ctrl : HorizonControlSpec (nz + ne) ne ngp)
    (hs th : ℝ) (k : ℕ) (zk : Fin nz → ℝ) (ek : Fin ne → ℝ)
    (z0 : Fin nz → ℝ) (e0 : Fin ne → ℝ)
    (u : ℝ → Fin ne → ℝ) (z : ℝ → Fin nz → ℝ) (e : ℝ → Fin ne → ℝ) : Prop :=
  IsProkaryoticMPCFeasible dyn ctrl hs th k zk ek z0 e0 u z e ∧
  ∀ z0' e0' u' z' e',
    IsProkaryoticMPCFeasible dyn ctrl hs th k zk ek z0' e0' u' z' e' →
      ctrl.obj (fun t ↦ packProkaryoticState (z' t, e' t)) u' ≤
        ctrl.obj (fun t ↦ packProkaryoticState (z t, e t)) u

/-- Defining equality for `IsProkaryoticMPCOptimal`. -/
theorem isProkaryoticMPCOptimal_def {nz ne nθ nΘ ngp : ℕ}
    (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (ctrl : HorizonControlSpec (nz + ne) ne ngp)
    (hs th : ℝ) (k : ℕ) (zk : Fin nz → ℝ) (ek : Fin ne → ℝ)
    (z0 : Fin nz → ℝ) (e0 : Fin ne → ℝ)
    (u : ℝ → Fin ne → ℝ) (z : ℝ → Fin nz → ℝ) (e : ℝ → Fin ne → ℝ) :
    IsProkaryoticMPCOptimal dyn ctrl hs th k zk ek z0 e0 u z e =
      (IsProkaryoticMPCFeasible dyn ctrl hs th k zk ek z0 e0 u z e ∧
      ∀ z0' e0' u' z' e',
        IsProkaryoticMPCFeasible dyn ctrl hs th k zk ek z0' e0' u' z' e' →
          ctrl.obj (fun t ↦ packProkaryoticState (z' t, e' t)) u' ≤
            ctrl.obj (fun t ↦ packProkaryoticState (z t, e t)) u) := rfl

/-- Characterization of `IsProkaryoticMPCOptimal`. -/
@[simp, grind =]
theorem isProkaryoticMPCOptimal_iff {nz ne nθ nΘ ngp : ℕ}
    (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (ctrl : HorizonControlSpec (nz + ne) ne ngp)
    (hs th : ℝ) (k : ℕ) (zk : Fin nz → ℝ) (ek : Fin ne → ℝ)
    (z0 : Fin nz → ℝ) (e0 : Fin ne → ℝ)
    (u : ℝ → Fin ne → ℝ) (z : ℝ → Fin nz → ℝ) (e : ℝ → Fin ne → ℝ) :
    IsProkaryoticMPCOptimal dyn ctrl hs th k zk ek z0 e0 u z e ↔
      IsProkaryoticMPCFeasible dyn ctrl hs th k zk ek z0 e0 u z e ∧
      ∀ z0' e0' u' z' e',
        IsProkaryoticMPCFeasible dyn ctrl hs th k zk ek z0' e0' u' z' e' →
          ctrl.obj (fun t ↦ packProkaryoticState (z' t, e' t)) u' ≤
            ctrl.obj (fun t ↦ packProkaryoticState (z t, e t)) u := Iff.rfl

/-- Feasibility at sampling index `k` over prediction horizon `[t_k, th]` for eukaryotic MPC / OLO
(Eqs. (20)–(25)). -/
def IsEukaryoticMPCFeasible {nz ne nθ nΘ ngp : ℕ}
    (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (ctrl : HorizonControlSpec (nz + ne + ne) ne ngp)
    (hs th : ℝ) (k : ℕ) (zk : Fin nz → ℝ) (ek pk : Fin ne → ℝ)
    (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (u : ℝ → Fin ne → ℝ) (z : ℝ → Fin nz → ℝ) (e p : ℝ → Fin ne → ℝ) : Prop :=
  IsEukaryoticTrajectory dyn u (samplingTime hs k) th z0 e0 p0 z e p ∧
  (k ≠ 0 → z0 = zk ∧ e0 = ek ∧ p0 = pk) ∧
  (∀ t ∈ Set.Icc (samplingTime hs k) th,
    ∀ j, 0 ≤ ctrl.gp (packEukaryoticState (z t, e t, p t)) (u t) j)

/-- Defining equality for `IsEukaryoticMPCFeasible`. -/
theorem isEukaryoticMPCFeasible_def {nz ne nθ nΘ ngp : ℕ}
    (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (ctrl : HorizonControlSpec (nz + ne + ne) ne ngp)
    (hs th : ℝ) (k : ℕ) (zk : Fin nz → ℝ) (ek pk : Fin ne → ℝ)
    (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (u : ℝ → Fin ne → ℝ) (z : ℝ → Fin nz → ℝ) (e p : ℝ → Fin ne → ℝ) :
    IsEukaryoticMPCFeasible dyn ctrl hs th k zk ek pk z0 e0 p0 u z e p =
      (IsEukaryoticTrajectory dyn u (samplingTime hs k) th z0 e0 p0 z e p ∧
      (k ≠ 0 → z0 = zk ∧ e0 = ek ∧ p0 = pk) ∧
      (∀ t ∈ Set.Icc (samplingTime hs k) th,
        ∀ j, 0 ≤ ctrl.gp (packEukaryoticState (z t, e t, p t)) (u t) j)) := rfl

/-- Characterization of `IsEukaryoticMPCFeasible`. -/
@[simp, grind =]
theorem isEukaryoticMPCFeasible_iff {nz ne nθ nΘ ngp : ℕ}
    (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (ctrl : HorizonControlSpec (nz + ne + ne) ne ngp)
    (hs th : ℝ) (k : ℕ) (zk : Fin nz → ℝ) (ek pk : Fin ne → ℝ)
    (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (u : ℝ → Fin ne → ℝ) (z : ℝ → Fin nz → ℝ) (e p : ℝ → Fin ne → ℝ) :
    IsEukaryoticMPCFeasible dyn ctrl hs th k zk ek pk z0 e0 p0 u z e p ↔
      IsEukaryoticTrajectory dyn u (samplingTime hs k) th z0 e0 p0 z e p ∧
      (k ≠ 0 → z0 = zk ∧ e0 = ek ∧ p0 = pk) ∧
      (∀ t ∈ Set.Icc (samplingTime hs k) th,
        ∀ j, 0 ≤ ctrl.gp (packEukaryoticState (z t, e t, p t)) (u t) j) := Iff.rfl

/-- Weighted quadratic form `‖a‖_A^2 := a^T A a` (Section 3.2). -/
def weightedNormSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) : ℝ :=
  a ⬝ᵥ (A *ᵥ a)

/-- Defining equality for `weightedNormSq`. -/
theorem weightedNormSq_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    weightedNormSq A a = a ⬝ᵥ (A *ᵥ a) := rfl

/-- Evaluation formula for `weightedNormSq`. -/
@[simp, grind =]
theorem weightedNormSq_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    weightedNormSq A a = a ⬝ᵥ (A *ᵥ a) := rfl

/-- Moving horizon / full information state estimator specification (Eqs. (24)–(27)). -/
@[ext]
structure EstimatorSpec (nx nu ny ngp : ℕ) where
  /-- Continuous-time state vector field `f_d(x, u)`. -/
  rhs : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)
  /-- Algebraic measurement map `η(x, u)`. -/
  meas : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin ny → ℝ)
  /-- Path inequality constraint vector `g_p(x, u) ≥ 0`. -/
  gp : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin ngp → ℝ)
  /-- Arrival-cost weight matrix `P ∈ ℝ^{nx × nx}`. -/
  P : Matrix (Fin nx) (Fin nx) ℝ
  /-- Measurement-residual weight matrix `R ∈ ℝ^{ny × ny}`. -/
  R : Matrix (Fin ny) (Fin ny) ℝ
  /-- Process-noise weight matrix `Q ∈ ℝ^{nx × nx}`. -/
  Q : Matrix (Fin nx) (Fin nx) ℝ

/-- Moving Horizon Estimation (MHE) feasibility on window `{k - N, ..., k}` with sampling step
`h_s` (Eqs. (25)–(27)). Each step `i` links `xSeq i` and `xSeq (i + 1)` through an interval
trajectory `xCont i` solving `x' = f_d(x, uHat i)` on `[t_i, t_i + h_s]` plus process noise
`wSeq i`. -/
def IsMHEFeasible {nx nu ny ngp : ℕ} (spec : EstimatorSpec nx nu ny ngp)
    (hs : ℝ) (N k : ℕ) (uHat : ℕ → Fin nu → ℝ)
    (xCont : ℕ → ℝ → Fin nx → ℝ)
    (xSeq wSeq : ℕ → Fin nx → ℝ) (ySeq : ℕ → Fin ny → ℝ) : Prop :=
  ∀ i ∈ Finset.Icc (k - N) k,
    ContinuousOn (xCont i) (Set.Icc (samplingTime hs i) (samplingTime hs i + hs)) ∧
    xCont i (samplingTime hs i) = xSeq i ∧
    (∀ t ∈ Set.Icc (samplingTime hs i) (samplingTime hs i + hs),
      HasDerivWithinAt (xCont i) (spec.rhs (xCont i t) (uHat i))
        (Set.Icc (samplingTime hs i) (samplingTime hs i + hs)) t) ∧
    (∀ coord : Fin nx,
      xSeq (i + 1) coord =
        xSeq i coord +
          (∫ t in samplingTime hs i..samplingTime hs i + hs,
            spec.rhs (xCont i t) (uHat i) coord) +
          wSeq i coord) ∧
    ySeq i = spec.meas (xSeq i) (uHat i) ∧
    (∀ j, 0 ≤ spec.gp (xSeq i) (uHat i) j)

/-- Defining equality for `IsMHEFeasible`. -/
theorem isMHEFeasible_def {nx nu ny ngp : ℕ} (spec : EstimatorSpec nx nu ny ngp)
    (hs : ℝ) (N k : ℕ) (uHat : ℕ → Fin nu → ℝ)
    (xCont : ℕ → ℝ → Fin nx → ℝ)
    (xSeq wSeq : ℕ → Fin nx → ℝ) (ySeq : ℕ → Fin ny → ℝ) :
    IsMHEFeasible spec hs N k uHat xCont xSeq wSeq ySeq =
      (∀ i ∈ Finset.Icc (k - N) k,
        ContinuousOn (xCont i) (Set.Icc (samplingTime hs i) (samplingTime hs i + hs)) ∧
        xCont i (samplingTime hs i) = xSeq i ∧
        (∀ t ∈ Set.Icc (samplingTime hs i) (samplingTime hs i + hs),
          HasDerivWithinAt (xCont i) (spec.rhs (xCont i t) (uHat i))
            (Set.Icc (samplingTime hs i) (samplingTime hs i + hs)) t) ∧
        (∀ coord : Fin nx,
          xSeq (i + 1) coord =
            xSeq i coord +
              (∫ t in samplingTime hs i..samplingTime hs i + hs,
                spec.rhs (xCont i t) (uHat i) coord) +
              wSeq i coord) ∧
        ySeq i = spec.meas (xSeq i) (uHat i) ∧
        (∀ j, 0 ≤ spec.gp (xSeq i) (uHat i) j)) := rfl

/-- Characterization of `IsMHEFeasible`. -/
@[simp, grind =]
theorem isMHEFeasible_iff {nx nu ny ngp : ℕ} (spec : EstimatorSpec nx nu ny ngp)
    (hs : ℝ) (N k : ℕ) (uHat : ℕ → Fin nu → ℝ)
    (xCont : ℕ → ℝ → Fin nx → ℝ)
    (xSeq wSeq : ℕ → Fin nx → ℝ) (ySeq : ℕ → Fin ny → ℝ) :
    IsMHEFeasible spec hs N k uHat xCont xSeq wSeq ySeq ↔
      ∀ i ∈ Finset.Icc (k - N) k,
        ContinuousOn (xCont i) (Set.Icc (samplingTime hs i) (samplingTime hs i + hs)) ∧
        xCont i (samplingTime hs i) = xSeq i ∧
        (∀ t ∈ Set.Icc (samplingTime hs i) (samplingTime hs i + hs),
          HasDerivWithinAt (xCont i) (spec.rhs (xCont i t) (uHat i))
            (Set.Icc (samplingTime hs i) (samplingTime hs i + hs)) t) ∧
        (∀ coord : Fin nx,
          xSeq (i + 1) coord =
            xSeq i coord +
              (∫ t in samplingTime hs i..samplingTime hs i + hs,
                spec.rhs (xCont i t) (uHat i) coord) +
              wSeq i coord) ∧
        ySeq i = spec.meas (xSeq i) (uHat i) ∧
        (∀ j, 0 ≤ spec.gp (xSeq i) (uHat i) j) := Iff.rfl

/-- Moving Horizon Estimation (MHE) quadratic objective function (Eq. (24)):
`‖x_{k-N} - x̄_{k-N}‖_P^2 + ∑_{i=k-N}^k ‖ŷ_i - y_i‖_R^2 + ∑_{i=k-N}^k ‖w_i‖_Q^2`. -/
def mheObjective {nx nu ny ngp : ℕ} (spec : EstimatorSpec nx nu ny ngp)
    (N k : ℕ) (xBar : Fin nx → ℝ) (yHat : ℕ → Fin ny → ℝ)
    (xSeq wSeq : ℕ → Fin nx → ℝ) (ySeq : ℕ → Fin ny → ℝ) : ℝ :=
  weightedNormSq spec.P (xSeq (k - N) - xBar) +
  ∑ i ∈ Finset.Icc (k - N) k, weightedNormSq spec.R (yHat i - ySeq i) +
  ∑ i ∈ Finset.Icc (k - N) k, weightedNormSq spec.Q (wSeq i)

/-- Defining equality for `mheObjective`. -/
theorem mheObjective_def {nx nu ny ngp : ℕ} (spec : EstimatorSpec nx nu ny ngp)
    (N k : ℕ) (xBar : Fin nx → ℝ) (yHat : ℕ → Fin ny → ℝ)
    (xSeq wSeq : ℕ → Fin nx → ℝ) (ySeq : ℕ → Fin ny → ℝ) :
    mheObjective spec N k xBar yHat xSeq wSeq ySeq =
      weightedNormSq spec.P (xSeq (k - N) - xBar) +
      ∑ i ∈ Finset.Icc (k - N) k, weightedNormSq spec.R (yHat i - ySeq i) +
      ∑ i ∈ Finset.Icc (k - N) k, weightedNormSq spec.Q (wSeq i) := rfl

/-- Evaluation formula for `mheObjective`. -/
@[simp, grind =]
theorem mheObjective_apply {nx nu ny ngp : ℕ} (spec : EstimatorSpec nx nu ny ngp)
    (N k : ℕ) (xBar : Fin nx → ℝ) (yHat : ℕ → Fin ny → ℝ)
    (xSeq wSeq : ℕ → Fin nx → ℝ) (ySeq : ℕ → Fin ny → ℝ) :
    mheObjective spec N k xBar yHat xSeq wSeq ySeq =
      weightedNormSq spec.P (xSeq (k - N) - xBar) +
      ∑ i ∈ Finset.Icc (k - N) k, weightedNormSq spec.R (yHat i - ySeq i) +
      ∑ i ∈ Finset.Icc (k - N) k, weightedNormSq spec.Q (wSeq i) := rfl

/-- Full Information Estimation (FIE) feasibility on `{0, ..., k}` (`N = k`, starting at `t_0`). -/
def IsFIEFeasible {nx nu ny ngp : ℕ} (spec : EstimatorSpec nx nu ny ngp)
    (hs : ℝ) (k : ℕ) (uHat : ℕ → Fin nu → ℝ)
    (xCont : ℕ → ℝ → Fin nx → ℝ)
    (xSeq wSeq : ℕ → Fin nx → ℝ) (ySeq : ℕ → Fin ny → ℝ) : Prop :=
  IsMHEFeasible spec hs k k uHat xCont xSeq wSeq ySeq

/-- Defining equality for `IsFIEFeasible`. -/
theorem isFIEFeasible_def {nx nu ny ngp : ℕ} (spec : EstimatorSpec nx nu ny ngp)
    (hs : ℝ) (k : ℕ) (uHat : ℕ → Fin nu → ℝ)
    (xCont : ℕ → ℝ → Fin nx → ℝ)
    (xSeq wSeq : ℕ → Fin nx → ℝ) (ySeq : ℕ → Fin ny → ℝ) :
    IsFIEFeasible spec hs k uHat xCont xSeq wSeq ySeq =
      IsMHEFeasible spec hs k k uHat xCont xSeq wSeq ySeq := rfl

/-- Characterization of `IsFIEFeasible`. -/
@[simp, grind =]
theorem isFIEFeasible_iff {nx nu ny ngp : ℕ} (spec : EstimatorSpec nx nu ny ngp)
    (hs : ℝ) (k : ℕ) (uHat : ℕ → Fin nu → ℝ)
    (xCont : ℕ → ℝ → Fin nx → ℝ)
    (xSeq wSeq : ℕ → Fin nx → ℝ) (ySeq : ℕ → Fin ny → ℝ) :
    IsFIEFeasible spec hs k uHat xCont xSeq wSeq ySeq ↔
      IsMHEFeasible spec hs k k uHat xCont xSeq wSeq ySeq := Iff.rfl

/-- Full Information Estimation (FIE) objective on `{0, ..., k}` (`N = k`). -/
def fieObjective {nx nu ny ngp : ℕ} (spec : EstimatorSpec nx nu ny ngp)
    (k : ℕ) (xBar0 : Fin nx → ℝ) (yHat : ℕ → Fin ny → ℝ)
    (xSeq wSeq : ℕ → Fin nx → ℝ) (ySeq : ℕ → Fin ny → ℝ) : ℝ :=
  mheObjective spec k k xBar0 yHat xSeq wSeq ySeq

/-- Defining equality for `fieObjective`. -/
theorem fieObjective_def {nx nu ny ngp : ℕ} (spec : EstimatorSpec nx nu ny ngp)
    (k : ℕ) (xBar0 : Fin nx → ℝ) (yHat : ℕ → Fin ny → ℝ)
    (xSeq wSeq : ℕ → Fin nx → ℝ) (ySeq : ℕ → Fin ny → ℝ) :
    fieObjective spec k xBar0 yHat xSeq wSeq ySeq =
      mheObjective spec k k xBar0 yHat xSeq wSeq ySeq := rfl

/-- Evaluation formula for `fieObjective`. -/
@[simp, grind =]
theorem fieObjective_apply {nx nu ny ngp : ℕ} (spec : EstimatorSpec nx nu ny ngp)
    (k : ℕ) (xBar0 : Fin nx → ℝ) (yHat : ℕ → Fin ny → ℝ)
    (xSeq wSeq : ℕ → Fin nx → ℝ) (ySeq : ℕ → Fin ny → ℝ) :
    fieObjective spec k xBar0 yHat xSeq wSeq ySeq =
      mheObjective spec k k xBar0 yHat xSeq wSeq ySeq := rfl

end ControlEstimationDefs

/-! ### 4. Optogenetic *E. coli* vOpt Itaconate Case Study -/

section CaseStudyDefs

/-- Kinetic and enzyme-capacity parameter specification for the optogenetically controlled
*Escherichia coli* vOpt itaconate biosynthesis model (Section 4.2, Eqs. (28)–(31)). -/
@[ext]
structure OptogeneticStrainSpec where
  /-- Basal constitutive expression rate `θ_1` (`0` in *E. coli* vOpt). -/
  theta1 : ℝ
  /-- Maximal light-inducible expression rate `θ_2` (`mmol / g_b / h`). -/
  theta2 : ℝ
  /-- Hill cooperativity exponent `θ_3` (`2.0780` for CcaS-CcaR 2.0). -/
  theta3 : ℝ
  /-- Half-maximal light activation threshold `θ_4` (`0.3799 W/m^2`). -/
  theta4 : ℝ
  /-- First-order enzyme degradation rate `θ_5` (`0.6931 h^{-1}`). -/
  theta5 : ℝ
  /-- Glucose Monod affinity constant `θ_6` (`2.964e-4 mmol/L`). -/
  theta6 : ℝ
  /-- Acetate hyperbolic inhibition constant `θ_7` (`134.63 mmol/L`). -/
  theta7 : ℝ
  /-- Catalytic turnover constant `k_{cadA}` (`66240 h^{-1}`). -/
  kCat : ℝ

/-- Light-inducible Hill activation rate
`q_{e_{cadA}}(u) = θ_1 + θ_2 u^{θ_3} / (θ_4^{θ_3} + u^{θ_3})` (Eq. (28)). -/
noncomputable def hillActivation (spec : OptogeneticStrainSpec) (u : ℝ) : ℝ :=
  spec.theta1 + spec.theta2 * (u ^ spec.theta3 / (spec.theta4 ^ spec.theta3 + u ^ spec.theta3))

/-- Defining equality for `hillActivation`. -/
theorem hillActivation_def (spec : OptogeneticStrainSpec) (u : ℝ) :
    hillActivation spec u =
      spec.theta1 +
        spec.theta2 * (u ^ spec.theta3 / (spec.theta4 ^ spec.theta3 + u ^ spec.theta3)) := rfl

/-- Evaluation formula for `hillActivation`. -/
@[simp, grind =]
theorem hillActivation_apply (spec : OptogeneticStrainSpec) (u : ℝ) :
    hillActivation spec u =
      spec.theta1 +
        spec.theta2 * (u ^ spec.theta3 / (spec.theta4 ^ spec.theta3 + u ^ spec.theta3)) := rfl

/-- Constant first-order enzyme degradation rate `d_{e_{cadA}} = θ_5` (Eq. (29)). -/
def firstOrderDegradation (spec : OptogeneticStrainSpec) : ℝ :=
  spec.theta5

/-- Defining equality for `firstOrderDegradation`. -/
theorem firstOrderDegradation_def (spec : OptogeneticStrainSpec) :
    firstOrderDegradation spec = spec.theta5 := rfl

/-- Evaluation formula for `firstOrderDegradation`. -/
@[simp, grind =]
theorem firstOrderDegradation_apply (spec : OptogeneticStrainSpec) :
    firstOrderDegradation spec = spec.theta5 := rfl

/-- Macro-kinetic substrate-limitation and acetate-inhibition modulation factor
`h(z_{glc}, z_{ace}) = (z_{glc} / (θ_6 + z_{glc})) · (θ_7 / (θ_7 + z_{ace}))` (Eq. (30)). -/
noncomputable def monodAcetateFactor (spec : OptogeneticStrainSpec) (zglc zace : ℝ) : ℝ :=
  (zglc / (spec.theta6 + zglc)) * (spec.theta7 / (spec.theta7 + zace))

/-- Defining equality for `monodAcetateFactor`. -/
theorem monodAcetateFactor_def (spec : OptogeneticStrainSpec) (zglc zace : ℝ) :
    monodAcetateFactor spec zglc zace =
      (zglc / (spec.theta6 + zglc)) * (spec.theta7 / (spec.theta7 + zace)) := rfl

/-- Evaluation formula for `monodAcetateFactor`. -/
@[simp, grind =]
theorem monodAcetateFactor_apply (spec : OptogeneticStrainSpec) (zglc zace : ℝ) :
    monodAcetateFactor spec zglc zace =
      (zglc / (spec.theta6 + zglc)) * (spec.theta7 / (spec.theta7 + zace)) := rfl

/-- Pseudo-steady-state intracellular enzyme concentration
`e_{cadA,ss} := q_{e_{cadA}} / d_{e_{cadA}}` under zero growth `μ = 0` (Eq. (31)). -/
noncomputable def pseudoSteadyStateEnzyme (spec : OptogeneticStrainSpec) (u : ℝ) : ℝ :=
  hillActivation spec u / firstOrderDegradation spec

/-- Defining equality for `pseudoSteadyStateEnzyme`. -/
theorem pseudoSteadyStateEnzyme_def (spec : OptogeneticStrainSpec) (u : ℝ) :
    pseudoSteadyStateEnzyme spec u = hillActivation spec u / firstOrderDegradation spec := rfl

/-- Evaluation formula for `pseudoSteadyStateEnzyme`. -/
@[simp, grind =]
theorem pseudoSteadyStateEnzyme_apply (spec : OptogeneticStrainSpec) (u : ℝ) :
    pseudoSteadyStateEnzyme spec u = hillActivation spec u / firstOrderDegradation spec := rfl

/-- Six optogenetic design parameter values `θ_2` (`OLO_1` through `OLO_6`, Fig. 7 caption). -/
def ecoliVOptDesignTheta2 : Fin 6 → ℝ :=
  ![3.674e-5, 3.306e-5, 2.939e-5, 2.572e-5, 2.204e-5, 1.837e-5]

/-- Nominal *E. coli* vOpt strain specification with selected design parameter `θ_2 = 3.674e-5`
(Section 4.2 & 4.4). -/
def ecoliVOptNominal : OptogeneticStrainSpec where
  theta1 := 0
  theta2 := 3.674e-5
  theta3 := 2.0780
  theta4 := 0.3799
  theta5 := 0.6931
  theta6 := 2.964e-4
  theta7 := 134.63
  kCat := 66240

/-- Strain specification for optogenetic design scenario `j ∈ Fin 6` (`OLO_1` to `OLO_6`). -/
def ecoliVOptVariant (j : Fin 6) : OptogeneticStrainSpec :=
  { ecoliVOptNominal with theta2 := ecoliVOptDesignTheta2 j }

/-- Modified plant/controller modulation factor `1.04 · h(z_{glc}, z_{ace})` modeling the 4%
parametric mismatch in Section 4.5. -/
noncomputable def ecoliVOptModifiedH (spec : OptogeneticStrainSpec) (zglc zace : ℝ) : ℝ :=
  (1.04 : ℝ) * monodAcetateFactor spec zglc zace

/-- Defining equality for `ecoliVOptModifiedH`. -/
theorem ecoliVOptModifiedH_def (spec : OptogeneticStrainSpec) (zglc zace : ℝ) :
    ecoliVOptModifiedH spec zglc zace = (1.04 : ℝ) * monodAcetateFactor spec zglc zace := rfl

/-- Evaluation formula for `ecoliVOptModifiedH`. -/
@[simp, grind =]
theorem ecoliVOptModifiedH_apply (spec : OptogeneticStrainSpec) (zglc zace : ℝ) :
    ecoliVOptModifiedH spec zglc zace = (1.04 : ℝ) * monodAcetateFactor spec zglc zace := rfl

/-- Constant FBA glucose uptake flux `3.48 mmol / g_b / h` (Section 4.3.2 & Fig. 5a). -/
def ecoliVOptGlcFlux : ℝ := 3.48

/-- Maximum FBA biomass growth flux `0.277 h^{-1}` at `e_{cadA} = 0` (Section 4.3.2). -/
def ecoliVOptMaxBioFlux : ℝ := 0.277

/-- Basal FBA acetate exchange flux `0.166 mmol / g_b / h` at `e_{cadA} = 0` (Fig. 5a). -/
def ecoliVOptInitAceFlux : ℝ := 0.166

/-- Maximum FBA manipulatable / itaconate flux `3.476 mmol / g_b / h` (Section 4.3.2). -/
def ecoliVOptMaxItaFlux : ℝ := 3.476

/-- Regime-transition breakpoint enzyme concentration `e_{kink} = 2.7666 / 66240` (`mmol / g_b`)
between the growth-coupled and production-steep FBA regimes (Fig. 5a–5b). -/
noncomputable def ecoliVOptKinkEnzyme : ℝ := 2.7666 / 66240

/-- Maximum feasible enzyme concentration `e_{max} = 3.476 / 66240` (`mmol / g_b`) where
`v_{ita} = 3.476` and `v_{bio} = v_{ace} = 0` (Section 4.3.2 & Fig. 5a). -/
noncomputable def ecoliVOptMaxEnzyme : ℝ := 3.476 / 66240

/-- FBA-predicted biomass growth flux `v_{bio}(e_{cadA})` on `[0, e_{max}]` (Fig. 5a), piecewise
linear with two regimes meeting at `e_{kink}` (`v_{bio}(e_{kink}) = 0.0898`). -/
noncomputable def ecoliVOptFBABio (e : ℝ) : ℝ :=
  if e ≤ ecoliVOptKinkEnzyme then
    0.277 - ((0.277 - 0.0898) / ecoliVOptKinkEnzyme) * e
  else
    0.0898 - (0.0898 / (ecoliVOptMaxEnzyme - ecoliVOptKinkEnzyme)) * (e - ecoliVOptKinkEnzyme)

/-- FBA-predicted acetate exchange flux `v_{ace}(e_{cadA})` on `[0, e_{max}]` (Fig. 5a), piecewise
linear with two regimes meeting at `e_{kink}` (`v_{ace}(e_{kink}) = 0.054`). -/
noncomputable def ecoliVOptFBAAce (e : ℝ) : ℝ :=
  if e ≤ ecoliVOptKinkEnzyme then
    0.166 - ((0.166 - 0.054) / ecoliVOptKinkEnzyme) * e
  else
    0.054 - (0.054 / (ecoliVOptMaxEnzyme - ecoliVOptKinkEnzyme)) * (e - ecoliVOptKinkEnzyme)

/-- FBA-predicted itaconate exchange flux `v_{ita}(e_{cadA}) = 66240 · e_{cadA}`
(Eq. (11) & Fig. 5a). -/
def ecoliVOptFBAIta (e : ℝ) : ℝ := 66240 * e

/-- Architecture specification `MLPSpec ℝ 3` of the 2-hidden-layer, 3-neuron-per-layer ReLU
neural-network surrogate (`1 → 3 → 3 → 3`) selected in Section 4.3.2 (Fig. 6). -/
def ecoliVOptReLUSpec : TauCeti.Neuromanifold.MLPSpec ℝ 3 where
  width := ![1, 3, 3, 3]
  activation := fun _ ↦ reluAct

/-- Trained parameters `Θ` of the `1 → 3 → 3 → 3` ReLU surrogate in Section 4.3.2, matching the
2-regime piecewise-linear FBA curves `(v_{bio}, v_{ace}, v_{ita})` on `[0, e_{max}]`. -/
noncomputable def ecoliVOptReLUParams : ecoliVOptReLUSpec.Parameters
  | ⟨0, _⟩ =>
      (Matrix.of ![![1], ![1], ![0]], ![0, -ecoliVOptKinkEnzyme, 0])
  | ⟨1, _⟩ =>
      (Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]], ![0, 0, 0])
  | ⟨2, _⟩ =>
      let sBio1 : ℝ := -((0.277 - 0.0898) / ecoliVOptKinkEnzyme)
      let sBio2 : ℝ := -(0.0898 / (ecoliVOptMaxEnzyme - ecoliVOptKinkEnzyme))
      let sAce1 : ℝ := -((0.166 - 0.054) / ecoliVOptKinkEnzyme)
      let sAce2 : ℝ := -(0.054 / (ecoliVOptMaxEnzyme - ecoliVOptKinkEnzyme))
      (Matrix.of ![![sBio1, sBio2 - sBio1, 0], ![sAce1, sAce2 - sAce1, 0], ![66240, 0, 0]],
       ![0.277, 0.166, 0])

/-- Feedforward surrogate instance for *E. coli* vOpt built from `ecoliVOptReLUSpec` and
`ecoliVOptReLUParams`. -/
noncomputable def ecoliVOptSurrogate : FeedforwardSurrogate 3 :=
  FeedforwardSurrogate.ofMLPSpec ecoliVOptReLUSpec ecoliVOptReLUParams

/-- Extracellular net exchange flux vector `[-v_{glc}, v_{ita}(e), v_{ace}(e), v_{bio}(e)]`
for `z = [z_{glc}, z_{ita}, z_{ace}, b]^T` (Fig. 4 & Fig. 8d). -/
noncomputable def ecoliVOptExchangeFlux (e : ℝ) : Fin 4 → ℝ :=
  ![-ecoliVOptGlcFlux, ecoliVOptFBAIta e, ecoliVOptFBAAce e, ecoliVOptFBABio e]

/-- Hybrid prokaryotic dynamics instance for *E. coli* vOpt (`z = [z_{glc}, z_{ita}, z_{ace}, b]^T`,
`b = z 3`, single enzyme `e_{cadA}`, and modulation scaling `hScale`). -/
noncomputable def ecoliVOptDynamics (spec : OptogeneticStrainSpec) (hScale : ℝ := 1) :
    ProkaryoticDynamics 4 1 8 1 where
  qz z e theta _ i :=
    ecoliVOptExchangeFlux (e 0) i *
      (hScale * ((z 0 / (theta 5 + z 0)) * (theta 6 / (theta 6 + z 2))))
  biomassIdx := 3
  qep u theta _ :=
    theta 0 + theta 1 * ((u 0) ^ (theta 2) / ((theta 3) ^ (theta 2) + (u 0) ^ (theta 2)))
  de _ theta _ := theta 4
  theta := ![spec.theta1, spec.theta2, spec.theta3, spec.theta4,
    spec.theta5, spec.theta6, spec.theta7, spec.kCat]
  bigTheta := ![0]

/-- Batch initial conditions `[z_{glc}(0), z_{ita}(0), z_{ace}(0), b(0), e_{cadA}(0)] =
[120, 0, 0, 0.05, 0]` for *E. coli* vOpt (Figs. 8–9 captions). -/
def ecoliVOptInitialState : Fin 5 → ℝ :=
  ![120, 0, 0, 0.05, 0]

/-- Full Information Estimator arrival-cost weight matrix `P = 10 I_5` (Section 4.5). -/
def ecoliVOptFIE_P : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal (fun _ ↦ 10)

/-- Full Information Estimator measurement weight matrix `R = 1000 I_4` (Section 4.5). -/
def ecoliVOptFIE_R : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (fun _ ↦ 1000)

/-- Evaluation formula for `ecoliVOptDesignTheta2`. -/
@[simp]
theorem ecoliVOptDesignTheta2_apply (j : Fin 6) :
    ecoliVOptDesignTheta2 j =
      (![3.674e-5, 3.306e-5, 2.939e-5, 2.572e-5, 2.204e-5, 1.837e-5] : Fin 6 → ℝ) j := rfl

/-- Basal expression parameter `θ_1 = 0` of `ecoliVOptNominal`. -/
@[simp] theorem ecoliVOptNominal_theta1 : ecoliVOptNominal.theta1 = 0 := rfl
/-- Maximal light induction rate `θ_2 = 3.674e-5` of `ecoliVOptNominal`. -/
@[simp] theorem ecoliVOptNominal_theta2 : ecoliVOptNominal.theta2 = 3.674e-5 := rfl
/-- Hill exponent `θ_3 = 2.0780` of `ecoliVOptNominal`. -/
@[simp] theorem ecoliVOptNominal_theta3 : ecoliVOptNominal.theta3 = 2.0780 := rfl
/-- Half-maximal light intensity `θ_4 = 0.3799` of `ecoliVOptNominal`. -/
@[simp] theorem ecoliVOptNominal_theta4 : ecoliVOptNominal.theta4 = 0.3799 := rfl
/-- Degradation rate `θ_5 = 0.6931` of `ecoliVOptNominal`. -/
@[simp] theorem ecoliVOptNominal_theta5 : ecoliVOptNominal.theta5 = 0.6931 := rfl
/-- Glucose Monod affinity `θ_6 = 2.964e-4` of `ecoliVOptNominal`. -/
@[simp] theorem ecoliVOptNominal_theta6 : ecoliVOptNominal.theta6 = 2.964e-4 := rfl
/-- Acetate inhibition constant `θ_7 = 134.63` of `ecoliVOptNominal`. -/
@[simp] theorem ecoliVOptNominal_theta7 : ecoliVOptNominal.theta7 = 134.63 := rfl
/-- Catalytic constant `k_{cadA} = 66240` of `ecoliVOptNominal`. -/
@[simp] theorem ecoliVOptNominal_kCat : ecoliVOptNominal.kCat = 66240 := rfl

/-- Maximal induction rate `θ_2` of `ecoliVOptVariant j`. -/
@[simp]
theorem ecoliVOptVariant_theta2 (j : Fin 6) :
    (ecoliVOptVariant j).theta2 = ecoliVOptDesignTheta2 j := rfl

/-- Basal expression rate `θ_1 = 0` of `ecoliVOptVariant j`. -/
@[simp] theorem ecoliVOptVariant_theta1 (j : Fin 6) : (ecoliVOptVariant j).theta1 = 0 := rfl
/-- Hill exponent `θ_3 = 2.0780` of `ecoliVOptVariant j`. -/
@[simp] theorem ecoliVOptVariant_theta3 (j : Fin 6) : (ecoliVOptVariant j).theta3 = 2.0780 := rfl
/-- Half-maximal threshold `θ_4 = 0.3799` of `ecoliVOptVariant j`. -/
@[simp] theorem ecoliVOptVariant_theta4 (j : Fin 6) : (ecoliVOptVariant j).theta4 = 0.3799 := rfl
/-- Degradation rate `θ_5 = 0.6931` of `ecoliVOptVariant j`. -/
@[simp] theorem ecoliVOptVariant_theta5 (j : Fin 6) : (ecoliVOptVariant j).theta5 = 0.6931 := rfl

/-- Evaluation formula for `ecoliVOptGlcFlux`. -/
@[simp] theorem ecoliVOptGlcFlux_eq : ecoliVOptGlcFlux = 3.48 := rfl
/-- Evaluation formula for `ecoliVOptMaxBioFlux`. -/
@[simp] theorem ecoliVOptMaxBioFlux_eq : ecoliVOptMaxBioFlux = 0.277 := rfl
/-- Evaluation formula for `ecoliVOptInitAceFlux`. -/
@[simp] theorem ecoliVOptInitAceFlux_eq : ecoliVOptInitAceFlux = 0.166 := rfl
/-- Evaluation formula for `ecoliVOptMaxItaFlux`. -/
@[simp] theorem ecoliVOptMaxItaFlux_eq : ecoliVOptMaxItaFlux = 3.476 := rfl
/-- Evaluation formula for `ecoliVOptKinkEnzyme`. -/
@[simp] theorem ecoliVOptKinkEnzyme_eq : ecoliVOptKinkEnzyme = 2.7666 / 66240 := rfl
/-- Evaluation formula for `ecoliVOptMaxEnzyme`. -/
@[simp] theorem ecoliVOptMaxEnzyme_eq : ecoliVOptMaxEnzyme = 3.476 / 66240 := rfl

/-- Evaluation formula for `ecoliVOptFBABio`. -/
@[simp]
theorem ecoliVOptFBABio_apply (e : ℝ) :
    ecoliVOptFBABio e =
      if e ≤ ecoliVOptKinkEnzyme then
        0.277 - ((0.277 - 0.0898) / ecoliVOptKinkEnzyme) * e
      else
        0.0898 - (0.0898 / (ecoliVOptMaxEnzyme - ecoliVOptKinkEnzyme)) *
          (e - ecoliVOptKinkEnzyme) := rfl

/-- Evaluation formula for `ecoliVOptFBAAce`. -/
@[simp]
theorem ecoliVOptFBAAce_apply (e : ℝ) :
    ecoliVOptFBAAce e =
      if e ≤ ecoliVOptKinkEnzyme then
        0.166 - ((0.166 - 0.054) / ecoliVOptKinkEnzyme) * e
      else
        0.054 - (0.054 / (ecoliVOptMaxEnzyme - ecoliVOptKinkEnzyme)) *
          (e - ecoliVOptKinkEnzyme) := rfl

/-- Evaluation formula for `ecoliVOptFBAIta`. -/
@[simp]
theorem ecoliVOptFBAIta_apply (e : ℝ) : ecoliVOptFBAIta e = 66240 * e := rfl

/-- Layer width evaluation for `ecoliVOptReLUSpec`. -/
@[simp]
theorem ecoliVOptReLUSpec_width (i : Fin 4) :
    ecoliVOptReLUSpec.width i = (![1, 3, 3, 3] : Fin 4 → ℕ) i := rfl

/-- Hidden activation evaluation for `ecoliVOptReLUSpec`. -/
@[simp]
theorem ecoliVOptReLUSpec_activation (j : Fin 2) :
    ecoliVOptReLUSpec.activation j = reluAct := rfl

/-- Layer 0 weight matrix evaluation for `ecoliVOptReLUParams`. -/
@[simp]
theorem ecoliVOptReLUParams_zero_fst (i : Fin 3) (j : Fin 1) :
    (ecoliVOptReLUParams 0).1 i j =
      (Matrix.of ![![1], ![1], ![0]] : Matrix (Fin 3) (Fin 1) ℝ) i j := rfl

/-- Layer 0 bias vector evaluation for `ecoliVOptReLUParams`. -/
@[simp]
theorem ecoliVOptReLUParams_zero_snd (i : Fin 3) :
    (ecoliVOptReLUParams 0).2 i =
      (![0, -ecoliVOptKinkEnzyme, 0] : Fin 3 → ℝ) i := rfl

/-- Layer 1 weight matrix evaluation for `ecoliVOptReLUParams`. -/
@[simp]
theorem ecoliVOptReLUParams_one_fst (i j : Fin 3) :
    (ecoliVOptReLUParams 1).1 i j =
      (Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]] : Matrix (Fin 3) (Fin 3) ℝ) i j := rfl

/-- Layer 1 bias vector evaluation for `ecoliVOptReLUParams`. -/
@[simp]
theorem ecoliVOptReLUParams_one_snd (i : Fin 3) :
    (ecoliVOptReLUParams 1).2 i = 0 := by
  fin_cases i <;> rfl

/-- Layer 2 weight matrix evaluation for `ecoliVOptReLUParams`. -/
@[simp]
theorem ecoliVOptReLUParams_two_fst (i j : Fin 3) :
    (ecoliVOptReLUParams 2).1 i j =
      (let sBio1 : ℝ := -((0.277 - 0.0898) / ecoliVOptKinkEnzyme)
       let sBio2 : ℝ := -(0.0898 / (ecoliVOptMaxEnzyme - ecoliVOptKinkEnzyme))
       let sAce1 : ℝ := -((0.166 - 0.054) / ecoliVOptKinkEnzyme)
       let sAce2 : ℝ := -(0.054 / (ecoliVOptMaxEnzyme - ecoliVOptKinkEnzyme))
       (Matrix.of ![![sBio1, sBio2 - sBio1, 0], ![sAce1, sAce2 - sAce1, 0], ![66240, 0, 0]] :
         Matrix (Fin 3) (Fin 3) ℝ)) i j := rfl

/-- Layer 2 bias vector evaluation for `ecoliVOptReLUParams`. -/
@[simp]
theorem ecoliVOptReLUParams_two_snd (i : Fin 3) :
    (ecoliVOptReLUParams 2).2 i = (![0.277, 0.166, 0] : Fin 3 → ℝ) i := rfl

/-- Evaluation formula for `ecoliVOptSurrogate`. -/
@[simp]
theorem ecoliVOptSurrogate_eq :
    ecoliVOptSurrogate = FeedforwardSurrogate.ofMLPSpec ecoliVOptReLUSpec ecoliVOptReLUParams :=
  rfl

/-- Evaluation formula for `ecoliVOptExchangeFlux`. -/
@[simp]
theorem ecoliVOptExchangeFlux_apply (e : ℝ) (i : Fin 4) :
    ecoliVOptExchangeFlux e i =
      (![-ecoliVOptGlcFlux, ecoliVOptFBAIta e, ecoliVOptFBAAce e, ecoliVOptFBABio e] :
        Fin 4 → ℝ) i := rfl

/-- Evaluation of `qz` on `ecoliVOptDynamics`. -/
@[simp]
theorem ecoliVOptDynamics_qz (spec : OptogeneticStrainSpec) (hScale : ℝ)
    (z : Fin 4 → ℝ) (e : Fin 1 → ℝ) (theta : Fin 8 → ℝ) (bigTheta : Fin 1 → ℝ) (i : Fin 4) :
    (ecoliVOptDynamics spec hScale).qz z e theta bigTheta i =
      ecoliVOptExchangeFlux (e 0) i *
        (hScale * ((z 0 / (theta 5 + z 0)) * (theta 6 / (theta 6 + z 2)))) := rfl

/-- Biomass index of `ecoliVOptDynamics`. -/
@[simp]
theorem ecoliVOptDynamics_biomassIdx (spec : OptogeneticStrainSpec) (hScale : ℝ) :
    (ecoliVOptDynamics spec hScale).biomassIdx = 3 := rfl

/-- Enzyme production rate `qep` of `ecoliVOptDynamics`. -/
@[simp]
theorem ecoliVOptDynamics_qep (spec : OptogeneticStrainSpec) (hScale : ℝ)
    (u : Fin 1 → ℝ) (theta : Fin 8 → ℝ) (j : Fin 1) :
    (ecoliVOptDynamics spec hScale).qep u theta j =
      theta 0 + theta 1 * ((u 0) ^ (theta 2) / ((theta 3) ^ (theta 2) + (u 0) ^ (theta 2))) := rfl

/-- Enzyme degradation rate `de` of `ecoliVOptDynamics`. -/
@[simp]
theorem ecoliVOptDynamics_de (spec : OptogeneticStrainSpec) (hScale : ℝ)
    (e : Fin 1 → ℝ) (theta : Fin 8 → ℝ) (j : Fin 1) :
    (ecoliVOptDynamics spec hScale).de e theta j = theta 4 := rfl

/-- Parameter vector `theta` of `ecoliVOptDynamics`. -/
@[simp]
theorem ecoliVOptDynamics_theta (spec : OptogeneticStrainSpec) (hScale : ℝ) (i : Fin 8) :
    (ecoliVOptDynamics spec hScale).theta i =
      (![spec.theta1, spec.theta2, spec.theta3, spec.theta4,
        spec.theta5, spec.theta6, spec.theta7, spec.kCat] : Fin 8 → ℝ) i := rfl

/-- Evaluation of `ecoliVOptInitialState`. -/
@[simp]
theorem ecoliVOptInitialState_apply (i : Fin 5) :
    ecoliVOptInitialState i = (![120, 0, 0, 0.05, 0] : Fin 5 → ℝ) i := rfl

/-- Evaluation of `ecoliVOptFIE_P`. -/
@[simp]
theorem ecoliVOptFIE_P_eq :
    ecoliVOptFIE_P = Matrix.diagonal (fun _ : Fin 5 ↦ (10 : ℝ)) := rfl

/-- Evaluation of `ecoliVOptFIE_R`. -/
@[simp]
theorem ecoliVOptFIE_R_eq :
    ecoliVOptFIE_R = Matrix.diagonal (fun _ : Fin 4 ↦ (1000 : ℝ)) := rfl

end CaseStudyDefs

end Papers.arxiv_2401_00670
