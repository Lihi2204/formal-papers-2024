module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koondanibha Mitra, Qiyao Peng, Cordula
   Reisch, "Studying wildfire fronts using advection-diffusion-reaction models",
   arXiv:2401.17468, https://arxiv.org/abs/2401.17468, DOI:
   https://doi.org/10.1007/978-3-031-86169-7_19. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Trace

/-!
# Section 2 Definitions: Multi-Dimensional and 1D Wildfire ADR Models

Defines the thermal diffusivity $K(T) = k + \varepsilon \sigma T^3$, the extinguishing-fire
($\Psi_0$) and persistent-fire ($\Psi_2$) reaction rates, the linearized Arrhenius factor, the
non-dimensionalization variables and parameters (Equations (5)–(6)), and the multi-dimensional and
1D dimensional/dimensionless ADR PDE predicates (Equations (1)–(4), (7)) of `arXiv:2401.17468`.
-/

public section

namespace Papers.arxiv_2401_17468

open Set

/-- Combined conductive and radiative thermal diffusivity $K(T) = k + \varepsilon \sigma T^3$
(`draft.tex:151–153`). -/
def thermalDiffusivity (k ε σ T : ℝ) : ℝ :=
  k + ε * σ * T ^ 3

theorem thermalDiffusivity_def (k ε σ T : ℝ) :
    thermalDiffusivity k ε σ T = k + ε * σ * T ^ 3 := by
  rfl

/-- Arrhenius exponential factor $\exp(-T_{\mathrm{ac}} / T)$ (Equations (2)–(4)). -/
noncomputable def arrheniusFactor (Tac T : ℝ) : ℝ :=
  Real.exp (-Tac / T)

theorem arrheniusFactor_def (Tac T : ℝ) :
    arrheniusFactor Tac T = Real.exp (-Tac / T) := by rfl

/-- Instantaneous spatial active burning set $\{x \mid T(x, t) \ge \bar{T}\}$ (Equation (2),
`draft.tex:157`). -/
def activeBurningSet {X : Type*} (Tbar : ℝ) (T : X → ℝ → ℝ) (t : ℝ) : Set X :=
  {x : X | Tbar ≤ T x t}

@[simp]
theorem mem_activeBurningSet_iff {X : Type*} (Tbar : ℝ) (T : X → ℝ → ℝ) (t : ℝ) (x : X) :
    x ∈ activeBurningSet Tbar T t ↔ Tbar ≤ T x t :=
  Iff.rfl

/-- Equation (2) (`\label{eq:Psi_1st}`, `draft.tex:156–158`): Extinguishing-fire (EF) reaction
rate $\Psi_0(T(x,t)) := A \mathbbm{1}(\{T(t) \ge \bar{T}\})(x) \exp(-T_{\mathrm{ac}} / T(x,t))$.
-/
noncomputable def psi0 {X : Type*} (A Tbar Tac : ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ) : ℝ :=
  A * (activeBurningSet Tbar T t).indicator (fun _ ↦ (1 : ℝ)) x * arrheniusFactor Tac (T x t)

theorem psi0_def {X : Type*} (A Tbar Tac : ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ) :
    psi0 A Tbar Tac T x t =
      A * (activeBurningSet Tbar T t).indicator (fun _ ↦ (1 : ℝ)) x *
        arrheniusFactor Tac (T x t) := by rfl

/-- Cumulative spatial ignited domain $\bigcup_{0 \le \tau \le t} \{x \mid T(x, \tau) \ge \bar{T}\}$
(Equation (3), `draft.tex:174`). -/
def ignitedSet {X : Type*} (Tbar : ℝ) (T : X → ℝ → ℝ) (t : ℝ) : Set X :=
  ⋃ τ ∈ Icc 0 t, {x : X | Tbar ≤ T x τ}

@[simp]
theorem mem_ignitedSet_iff {X : Type*} (Tbar : ℝ) (T : X → ℝ → ℝ) (t : ℝ) (x : X) :
    x ∈ ignitedSet Tbar T t ↔ ∃ τ ∈ Icc 0 t, Tbar ≤ T x τ := by
  simp [ignitedSet]

/-- Equation (3) (`\label{eq:new_psi2}`, `draft.tex:173–175`): Persistent-fire (PF) reaction rate
$\Psi_2(\{T(\tau) : \tau \in [0, t]\})(x)$. -/
noncomputable def psi2 {X : Type*} (A Tbar Tac : ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ) : ℝ :=
  A * (ignitedSet Tbar T t).indicator (fun _ ↦ (1 : ℝ)) x * arrheniusFactor Tac (T x t)

theorem psi2_def {X : Type*} (A Tbar Tac : ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ) :
    psi2 A Tbar Tac T x t =
      A * (ignitedSet Tbar T t).indicator (fun _ ↦ (1 : ℝ)) x *
        arrheniusFactor Tac (T x t) := by rfl

/-- Equation (4) (`\label{eq:linear_approx}`, `draft.tex:180–182`): Linearized Arrhenius factor
$\Lambda(T - T_\infty)$. -/
def linearArrhenius (Λ Tinf T : ℝ) : ℝ :=
  Λ * (T - Tinf)

theorem linearArrhenius_def (Λ Tinf T : ℝ) :
    linearArrhenius Λ Tinf T = Λ * (T - Tinf) := by rfl

/-- Persistent-fire reaction rate with linearized Arrhenius factor (Equations (3)–(4)). -/
noncomputable def psi2Linear {X : Type*} (A Λ Tbar Tinf : ℝ) (T : X → ℝ → ℝ) (x : X)
    (t : ℝ) : ℝ :=
  A * (ignitedSet Tbar T t).indicator (fun _ ↦ (1 : ℝ)) x * linearArrhenius Λ Tinf (T x t)

theorem psi2Linear_def {X : Type*} (A Λ Tbar Tinf : ℝ) (T : X → ℝ → ℝ) (x : X) (t : ℝ) :
    psi2Linear A Λ Tbar Tinf T x t =
      A * (ignitedSet Tbar T t).indicator (fun _ ↦ (1 : ℝ)) x *
        linearArrhenius Λ Tinf (T x t) := by rfl

/-- Reference time scale $t_{\mathrm{ref}} := \frac{C}{A \Lambda H}$ (Equation (5),
`draft.tex:203`). -/
noncomputable def refTime (C A Λ H : ℝ) : ℝ :=
  C / (A * Λ * H)

theorem refTime_def (C A Λ H : ℝ) : refTime C A Λ H = C / (A * Λ * H) := by rfl

/-- Reference length scale $L_{\mathrm{ref}} := \sqrt{\frac{k}{\rho_0 A \Lambda H}}$
(Equation (5), `draft.tex:203`). -/
noncomputable def refLength (k ρ₀ A Λ H : ℝ) : ℝ :=
  Real.sqrt (k / (ρ₀ * A * Λ * H))

theorem refLength_def (k ρ₀ A Λ H : ℝ) :
    refLength k ρ₀ A Λ H = Real.sqrt (k / (ρ₀ * A * Λ * H)) := by rfl

/-- Dimensionless time $\tilde{t} := t / t_{\mathrm{ref}}$ (Equation (5)). -/
noncomputable def scaledTime (t tref : ℝ) : ℝ := t / tref

theorem scaledTime_def (t tref : ℝ) : scaledTime t tref = t / tref := by rfl

/-- Dimensionless spatial coordinate $\tilde{\mathbf{x}} := \mathbf{x} / L_{\mathrm{ref}}$
(Equation (5)). -/
noncomputable def scaledSpace {E : Type*} [SMul ℝ E] (x : E) (Lref : ℝ) : E :=
  Lref⁻¹ • x

theorem scaledSpace_def {E : Type*} [SMul ℝ E] (x : E) (Lref : ℝ) :
    scaledSpace x Lref = Lref⁻¹ • x := by rfl

/-- Dimensionless temperature $u := \frac{T - T_\infty}{\bar{T} - T_\infty}$ (Equation (5)). -/
noncomputable def scaledTemp (Tinf Tbar T : ℝ) : ℝ :=
  (T - Tinf) / (Tbar - Tinf)

theorem scaledTemp_def (Tinf Tbar T : ℝ) : scaledTemp Tinf Tbar T = (T - Tinf) / (Tbar - Tinf) := by
  rfl

/-- Dimensionless biomass $v := Y / Y_{\mathrm{ref}}$ (Equation (5)). -/
noncomputable def scaledBiomass (Yref Y : ℝ) : ℝ := Y / Yref

theorem scaledBiomass_def (Yref Y : ℝ) : scaledBiomass Yref Y = Y / Yref := by rfl

/-- Dimensionless convection coefficient $\tilde{h} := \frac{h}{\rho_0 A \Lambda H}$
(Equation (6)). -/
noncomputable def scaledConvection (h ρ₀ A Λ H : ℝ) : ℝ :=
  h / (ρ₀ * A * Λ * H)

theorem scaledConvection_def (h ρ₀ A Λ H : ℝ) :
    scaledConvection h ρ₀ A Λ H = h / (ρ₀ * A * Λ * H) := by rfl

/-- Dimensionless wind $\tilde{\mathbf{w}} := \frac{t_{\mathrm{ref}} \mathbf{w}}{L_{\mathrm{ref}}}$
(Equation (6)). -/
noncomputable def scaledWind {E : Type*} [SMul ℝ E] (tref Lref : ℝ) (w : E) : E :=
  (tref / Lref) • w

theorem scaledWind_def {E : Type*} [SMul ℝ E] (tref Lref : ℝ) (w : E) :
    scaledWind tref Lref w = (tref / Lref) • w := by rfl

/-- Dimensionless heat-capacity ratio $\gamma := \frac{C(\bar{T} - T_\infty)}{H}$
(Equation (6)). -/
noncomputable def scaledGamma (C Tbar Tinf H : ℝ) : ℝ :=
  C * (Tbar - Tinf) / H

theorem scaledGamma_def (C Tbar Tinf H : ℝ) :
    scaledGamma C Tbar Tinf H = C * (Tbar - Tinf) / H := by rfl

/-- Dimensionless thermal diffusivity $\tilde{K}(u) := K(T_\infty + (\bar{T} - T_\infty) u) / k$
(Equation (6)). -/
noncomputable def scaledDiffusivity (k Tinf Tbar : ℝ) (K : ℝ → ℝ) (u : ℝ) : ℝ :=
  K (Tinf + (Tbar - Tinf) * u) / k

theorem scaledDiffusivity_def (k Tinf Tbar : ℝ) (K : ℝ → ℝ) (u : ℝ) :
    scaledDiffusivity k Tinf Tbar K u = K (Tinf + (Tbar - Tinf) * u) / k := by rfl

/-- Cumulative dimensionless burning domain $\bigcup_{0 \le \tau \le t} \{u(\tau) \ge 1\}$
(Equation (7), `draft.tex:210–211`). -/
def dimensionlessIgnitedSet {X : Type*} (u : X → ℝ → ℝ) (t : ℝ) : Set X :=
  ignitedSet 1 u t

@[simp]
theorem mem_dimensionlessIgnitedSet_iff {X : Type*} (u : X → ℝ → ℝ) (t : ℝ) (x : X) :
    x ∈ dimensionlessIgnitedSet u t ↔ ∃ τ ∈ Icc 0 t, 1 ≤ u x τ := by
  simp [dimensionlessIgnitedSet]

/-- Full-line cumulative burning domain $\bigcup_{\tau \le t} \{u(\tau) \ge 1\}$ for travelling
waves defined for all times $\tau \in (-\infty, t]$. -/
def fullTimeIgnitedSet {X : Type*} (Tbar : ℝ) (T : X → ℝ → ℝ) (t : ℝ) : Set X :=
  ⋃ τ ≤ t, {x : X | Tbar ≤ T x τ}

@[simp]
theorem mem_fullTimeIgnitedSet_iff {X : Type*} (Tbar : ℝ) (T : X → ℝ → ℝ) (t : ℝ) (x : X) :
    x ∈ fullTimeIgnitedSet Tbar T t ↔ ∃ τ ≤ t, Tbar ≤ T x τ := by
  simp [fullTimeIgnitedSet]

/-- Divergence $\nabla \cdot F(x) := \mathrm{tr}(DF(x))$ of a vector field $F : E \to E$ on a
real inner product space (equals the trace of the Fréchet derivative when finite-dimensional). -/
noncomputable def divergence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E)

theorem divergence_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (x : E) :
    divergence F x = LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) := by rfl

/-- Equation (1) (`\label{eq:original_model}`, `draft.tex:144–149`): Multi-dimensional dimensional
ADR PDE system on a finite-dimensional real inner product space $E$. -/
def DimensionalADREquationND {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ρ₀ C : ℝ) (w : E) (h Tinf H : ℝ) (K : ℝ → ℝ)
    (Ψ T Y : E → ℝ → ℝ) (x : E) (t : ℝ) : Prop :=
  ρ₀ * C * (deriv (fun s ↦ T x s) t + @inner ℝ E _ w (gradient (fun y ↦ T y t) x)) =
    divergence (fun y ↦ K (T y t) • gradient (fun z ↦ T z t) y) x -
      h * (T x t - Tinf) + Ψ x t * ρ₀ * H * Y x t ∧
  deriv (fun s ↦ Y x s) t = -Ψ x t * Y x t

@[simp]
theorem dimensionalADREquationND_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ρ₀ C : ℝ) (w : E) (h Tinf H : ℝ) (K : ℝ → ℝ)
    (Ψ T Y : E → ℝ → ℝ) (x : E) (t : ℝ) :
    DimensionalADREquationND ρ₀ C w h Tinf H K Ψ T Y x t ↔
      ρ₀ * C * (deriv (fun s ↦ T x s) t + @inner ℝ E _ w (gradient (fun y ↦ T y t) x)) =
        divergence (fun y ↦ K (T y t) • gradient (fun z ↦ T z t) y) x -
          h * (T x t - Tinf) + Ψ x t * ρ₀ * H * Y x t ∧
      deriv (fun s ↦ Y x s) t = -Ψ x t * Y x t :=
  Iff.rfl

/-- Exact multi-dimensional dimensionless ADR-PF system retaining $Y_{\mathrm{ref}}$ from
substituting $v = Y / Y_{\mathrm{ref}}$ and $t_{\mathrm{ref}} = C/(A\Lambda H)$ into Eq. (1). -/
def DimensionlessADRPFPDE_ND_withYref {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (w : E) (h γ Yref : ℝ) (K : ℝ → ℝ) (u v : E → ℝ → ℝ)
    (x : E) (t : ℝ) : Prop :=
  deriv (fun s ↦ u x s) t + @inner ℝ E _ w (gradient (fun y ↦ u y t) x) =
    divergence (fun y ↦ K (u y t) • gradient (fun z ↦ u z t) y) x - h * u x t +
      Yref * u x t * v x t * (dimensionlessIgnitedSet u t).indicator (fun _ ↦ (1 : ℝ)) x ∧
  deriv (fun s ↦ v x s) t =
    -γ * u x t * v x t * (dimensionlessIgnitedSet u t).indicator (fun _ ↦ (1 : ℝ)) x

@[simp]
theorem dimensionlessADRPFPDE_ND_withYref_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (w : E) (h γ Yref : ℝ) (K : ℝ → ℝ)
    (u v : E → ℝ → ℝ) (x : E) (t : ℝ) :
    DimensionlessADRPFPDE_ND_withYref w h γ Yref K u v x t ↔
      deriv (fun s ↦ u x s) t + @inner ℝ E _ w (gradient (fun y ↦ u y t) x) =
        divergence (fun y ↦ K (u y t) • gradient (fun z ↦ u z t) y) x - h * u x t +
          Yref * u x t * v x t * (dimensionlessIgnitedSet u t).indicator (fun _ ↦ (1 : ℝ)) x ∧
      deriv (fun s ↦ v x s) t =
        -γ * u x t * v x t * (dimensionlessIgnitedSet u t).indicator (fun _ ↦ (1 : ℝ)) x :=
  Iff.rfl

/-- Equation (7) (`\label{eq:model_uv}`, `draft.tex:208–213`): Multi-dimensional dimensionless
ADR-PF PDE system (normalized fuel scale $Y_{\mathrm{ref}} = 1$). -/
def DimensionlessADRPFPDE_ND {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (w : E) (h γ : ℝ) (K : ℝ → ℝ) (u v : E → ℝ → ℝ)
    (x : E) (t : ℝ) : Prop :=
  DimensionlessADRPFPDE_ND_withYref w h γ 1 K u v x t

@[simp]
theorem dimensionlessADRPFPDE_ND_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (w : E) (h γ : ℝ) (K : ℝ → ℝ) (u v : E → ℝ → ℝ)
    (x : E) (t : ℝ) :
    DimensionlessADRPFPDE_ND w h γ K u v x t ↔
      deriv (fun s ↦ u x s) t + @inner ℝ E _ w (gradient (fun y ↦ u y t) x) =
        divergence (fun y ↦ K (u y t) • gradient (fun z ↦ u z t) y) x - h * u x t +
          u x t * v x t * (dimensionlessIgnitedSet u t).indicator (fun _ ↦ (1 : ℝ)) x ∧
      deriv (fun s ↦ v x s) t =
        -γ * u x t * v x t * (dimensionlessIgnitedSet u t).indicator (fun _ ↦ (1 : ℝ)) x := by
  simp [DimensionlessADRPFPDE_ND]

/-- One-dimensional specialization of Equation (1) (`draft.tex:144–149`). -/
def DimensionalADREquation (ρ₀ C w h Tinf H : ℝ) (K : ℝ → ℝ) (Ψ T Y : ℝ → ℝ → ℝ)
    (x t : ℝ) : Prop :=
  ρ₀ * C * (deriv (fun s ↦ T x s) t + w * deriv (fun y ↦ T y t) x) =
    deriv (fun y ↦ K (T y t) * deriv (fun z ↦ T z t) y) x -
      h * (T x t - Tinf) + Ψ x t * ρ₀ * H * Y x t ∧
  deriv (fun s ↦ Y x s) t = -Ψ x t * Y x t

@[simp]
theorem dimensionalADREquation_iff (ρ₀ C w h Tinf H : ℝ) (K : ℝ → ℝ) (Ψ T Y : ℝ → ℝ → ℝ)
    (x t : ℝ) :
    DimensionalADREquation ρ₀ C w h Tinf H K Ψ T Y x t ↔
      ρ₀ * C * (deriv (fun s ↦ T x s) t + w * deriv (fun y ↦ T y t) x) =
        deriv (fun y ↦ K (T y t) * deriv (fun z ↦ T z t) y) x -
          h * (T x t - Tinf) + Ψ x t * ρ₀ * H * Y x t ∧
      deriv (fun s ↦ Y x s) t = -Ψ x t * Y x t :=
  Iff.rfl

/-- One-dimensional dimensionless ADR-PF PDE retaining biomass scale $Y_{\mathrm{ref}}$. -/
def DimensionlessADRPFPDE_withYref (w h γ Yref : ℝ) (K : ℝ → ℝ) (u v : ℝ → ℝ → ℝ)
    (x t : ℝ) : Prop :=
  deriv (fun s ↦ u x s) t + w * deriv (fun y ↦ u y t) x =
    deriv (fun y ↦ K (u y t) * deriv (fun z ↦ u z t) y) x - h * u x t +
      Yref * u x t * v x t * (dimensionlessIgnitedSet u t).indicator (fun _ ↦ (1 : ℝ)) x ∧
  deriv (fun s ↦ v x s) t =
    -γ * u x t * v x t * (dimensionlessIgnitedSet u t).indicator (fun _ ↦ (1 : ℝ)) x

@[simp]
theorem dimensionlessADRPFPDE_withYref_iff (w h γ Yref : ℝ) (K : ℝ → ℝ) (u v : ℝ → ℝ → ℝ)
    (x t : ℝ) :
    DimensionlessADRPFPDE_withYref w h γ Yref K u v x t ↔
      deriv (fun s ↦ u x s) t + w * deriv (fun y ↦ u y t) x =
        deriv (fun y ↦ K (u y t) * deriv (fun z ↦ u z t) y) x - h * u x t +
          Yref * u x t * v x t * (dimensionlessIgnitedSet u t).indicator (fun _ ↦ (1 : ℝ)) x ∧
      deriv (fun s ↦ v x s) t =
        -γ * u x t * v x t * (dimensionlessIgnitedSet u t).indicator (fun _ ↦ (1 : ℝ)) x :=
  Iff.rfl

/-- One-dimensional specialization of Equation (7) (`draft.tex:208–213, 245`). -/
def DimensionlessADRPFPDE (w h γ : ℝ) (K : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  DimensionlessADRPFPDE_withYref w h γ 1 K u v x t

@[simp]
theorem dimensionlessADRPFPDE_iff (w h γ : ℝ) (K : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (x t : ℝ) :
    DimensionlessADRPFPDE w h γ K u v x t ↔
      deriv (fun s ↦ u x s) t + w * deriv (fun y ↦ u y t) x =
        deriv (fun y ↦ K (u y t) * deriv (fun z ↦ u z t) y) x - h * u x t +
          u x t * v x t * (dimensionlessIgnitedSet u t).indicator (fun _ ↦ (1 : ℝ)) x ∧
      deriv (fun s ↦ v x s) t =
        -γ * u x t * v x t * (dimensionlessIgnitedSet u t).indicator (fun _ ↦ (1 : ℝ)) x := by
  simp [DimensionlessADRPFPDE]

end Papers.arxiv_2401_17468
