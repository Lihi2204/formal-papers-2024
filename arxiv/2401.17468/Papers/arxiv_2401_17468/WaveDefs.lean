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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2401_17468.Defs

/-!
# Sections 3–4 Definitions: Travelling Wave ODE, Equilibria, Claim 1, and Shooting Objective

Defines the 1D boundary/initial conditions (Equations (8a)–(8b)), travelling wave ansatz
(Equation (9)), transformed second-order ODE system (Equations (10)–(11)), thermal energy
(Equation (12)), first integral (Equation (13)), three-component dynamical system and boundary
conditions (Equations (15)–(16)), split-domain regularity `IsSplitTWODESolution`, equilibrium
points, Claim 1 predicates (`LiteralClaim1ODE` and `ADRPFTravellingWaveClaim`), and Algorithm 1
shooting functionals.
-/

public section

namespace Papers.arxiv_2401_17468

open Filter MeasureTheory Set Topology

/-- Equations (8a)–(8b) (`\label{eq:ICBC}`, `draft.tex:246–252`). -/
def PDEInitialBoundaryConditions (u v : ℝ → ℝ → ℝ) : Prop :=
  (∀ t > 0, Tendsto (fun x ↦ u x t) atTop (𝓝 0) ∧
    Tendsto (fun x ↦ u x t) atBot (𝓝 0) ∧
    Tendsto (fun x ↦ deriv (fun y ↦ u y t) x) atTop (𝓝 0) ∧
    Tendsto (fun x ↦ deriv (fun y ↦ u y t) x) atBot (𝓝 0)) ∧
  (∀ x > 0, u x 0 < 1 ∧ v x 0 = 1) ∧
  u 0 0 = 1

@[simp]
theorem pdeInitialBoundaryConditions_iff (u v : ℝ → ℝ → ℝ) :
    PDEInitialBoundaryConditions u v ↔
      (∀ t > 0, Tendsto (fun x ↦ u x t) atTop (𝓝 0) ∧
        Tendsto (fun x ↦ u x t) atBot (𝓝 0) ∧
        Tendsto (fun x ↦ deriv (fun y ↦ u y t) x) atTop (𝓝 0) ∧
        Tendsto (fun x ↦ deriv (fun y ↦ u y t) x) atBot (𝓝 0)) ∧
      (∀ x > 0, u x 0 < 1 ∧ v x 0 = 1) ∧
      u 0 0 = 1 :=
  Iff.rfl

/-- Travelling wave coordinate $\xi(x,t) = x - ct$ (Equation (9), `draft.tex:282`). -/
def waveCoord (c x t : ℝ) : ℝ := x - c * t

theorem waveCoord_def (c x t : ℝ) : waveCoord c x t = x - c * t := by rfl

@[simp]
theorem waveCoord_at_zero_time (c x : ℝ) : waveCoord c x 0 = x := by simp [waveCoord]

/-- Travelling wave ansatz $u(x,t) = U(x - ct)$ (Equation (9), `draft.tex:280`). -/
def twAnsatz (c : ℝ) (U : ℝ → ℝ) (x t : ℝ) : ℝ := U (waveCoord c x t)

theorem twAnsatz_def (c : ℝ) (U : ℝ → ℝ) (x t : ℝ) :
    twAnsatz c U x t = U (waveCoord c x t) := by rfl

@[simp]
theorem twAnsatz_at_zero_time (c : ℝ) (U : ℝ → ℝ) (x : ℝ) : twAnsatz c U x 0 = U x := by
  simp [twAnsatz]

/-- Active combustion interval $\{\xi \in \mathbb{R} \mid \xi \le 0\}$ (`draft.tex:288–296`). -/
def activeWaveRegion : Set ℝ := Iic (0 : ℝ)

@[simp]
theorem mem_activeWaveRegion_iff (ξ : ℝ) : ξ ∈ activeWaveRegion ↔ ξ ≤ 0 := Iff.rfl

/-- Characteristic function $\mathbbm{1}(\{\xi \le 0\})$ (Equations (10) and (15)). -/
noncomputable def waveBurningIndicator (ξ : ℝ) : ℝ :=
  activeWaveRegion.indicator (fun _ ↦ (1 : ℝ)) ξ

theorem waveBurningIndicator_def (ξ : ℝ) :
    waveBurningIndicator ξ = activeWaveRegion.indicator (fun _ ↦ (1 : ℝ)) ξ := by rfl

@[simp]
theorem waveBurningIndicator_of_nonpos {ξ : ℝ} (hξ : ξ ≤ 0) : waveBurningIndicator ξ = 1 :=
  Set.indicator_of_mem hξ _

@[simp]
theorem waveBurningIndicator_of_pos {ξ : ℝ} (hξ : 0 < ξ) : waveBurningIndicator ξ = 0 :=
  Set.indicator_of_notMem (not_le.mpr hξ) _

/-- Equation (10) (`\label{eq:transformed_system}`, `draft.tex:286–291`). -/
def TransformedTWODE (w c h γ : ℝ) (K U V : ℝ → ℝ) (ξ : ℝ) : Prop :=
  (w - c) * deriv U ξ =
    deriv (fun η ↦ K (U η) * deriv U η) ξ - h * U ξ + U ξ * V ξ * waveBurningIndicator ξ ∧
  c * deriv V ξ = γ * U ξ * V ξ * waveBurningIndicator ξ

@[simp]
theorem transformedTWODE_iff (w c h γ : ℝ) (K U V : ℝ → ℝ) (ξ : ℝ) :
    TransformedTWODE w c h γ K U V ξ ↔
      (w - c) * deriv U ξ =
        deriv (fun η ↦ K (U η) * deriv U η) ξ - h * U ξ +
          U ξ * V ξ * waveBurningIndicator ξ ∧
      c * deriv V ξ = γ * U ξ * V ξ * waveBurningIndicator ξ :=
  Iff.rfl

/-- Equation (11) (`\label{eq:bc_transformed}`, `draft.tex:293–295`). -/
def TransformedTWBoundary (U V : ℝ → ℝ) : Prop :=
  Tendsto U atTop (𝓝 0) ∧
  Tendsto U atBot (𝓝 0) ∧
  Tendsto (deriv U) atTop (𝓝 0) ∧
  Tendsto (deriv U) atBot (𝓝 0) ∧
  (∀ ξ > 0, U ξ < 1 ∧ V ξ = 1) ∧
  U 0 = 1

@[simp]
theorem transformedTWBoundary_iff (U V : ℝ → ℝ) :
    TransformedTWBoundary U V ↔
      Tendsto U atTop (𝓝 0) ∧
      Tendsto U atBot (𝓝 0) ∧
      Tendsto (deriv U) atTop (𝓝 0) ∧
      Tendsto (deriv U) atBot (𝓝 0) ∧
      (∀ ξ > 0, U ξ < 1 ∧ V ξ = 1) ∧
      U 0 = 1 :=
  Iff.rfl

/-- Equation (12) (`draft.tex:300`): Total thermal energy
$z(\xi) := \frac{1}{c} \int_\xi^\infty U(\tilde{\xi})\, d\tilde{\xi}$. -/
noncomputable def thermalEnergy (c : ℝ) (U : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  c⁻¹ * ∫ η in Ici ξ, U η

theorem thermalEnergy_def (c : ℝ) (U : ℝ → ℝ) (ξ : ℝ) :
    thermalEnergy c U ξ = c⁻¹ * ∫ η in Ici ξ, U η := by rfl

/-- Differential form of Equation (12): $c \frac{dz}{d\xi}(\xi) = -U(\xi)$. -/
def ThermalEnergyRelation (c : ℝ) (U z : ℝ → ℝ) (ξ : ℝ) : Prop :=
  c * deriv z ξ = -U ξ

@[simp]
theorem thermalEnergyRelation_iff (c : ℝ) (U z : ℝ → ℝ) (ξ : ℝ) :
    ThermalEnergyRelation c U z ξ ↔ c * deriv z ξ = -U ξ :=
  Iff.rfl

/-- Equation (13) (`\label{eq:first_integral}`, `draft.tex:303–305`): Conserved first integral
$K(U)U' + (c - w)U + c h z + \frac{c}{\gamma}V$. -/
noncomputable def firstIntegral (w c h γ : ℝ) (K U V z : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  K (U ξ) * deriv U ξ + (c - w) * U ξ + c * h * z ξ + c / γ * V ξ

theorem firstIntegral_def (w c h γ : ℝ) (K U V z : ℝ → ℝ) (ξ : ℝ) :
    firstIntegral w c h γ K U V z ξ =
      K (U ξ) * deriv U ξ + (c - w) * U ξ + c * h * z ξ + c / γ * V ξ := by rfl

/-- Equation (15) (`\label{eq:uvz_ODE_xi}`, `draft.tex:311–320`). -/
def TravellingWaveODESystem (w c h γ : ℝ) (K U V z : ℝ → ℝ) (ξ : ℝ) : Prop :=
  K (U ξ) * deriv U ξ = (w - c) * U ξ - c * h * z ξ + c / γ * (1 - V ξ) ∧
  c * deriv V ξ = γ * U ξ * V ξ * waveBurningIndicator ξ ∧
  c * deriv z ξ = -U ξ

@[simp]
theorem travellingWaveODESystem_iff (w c h γ : ℝ) (K U V z : ℝ → ℝ) (ξ : ℝ) :
    TravellingWaveODESystem w c h γ K U V z ξ ↔
      K (U ξ) * deriv U ξ = (w - c) * U ξ - c * h * z ξ + c / γ * (1 - V ξ) ∧
      c * deriv V ξ = γ * U ξ * V ξ * waveBurningIndicator ξ ∧
      c * deriv z ξ = -U ξ :=
  Iff.rfl

/-- Split-domain Carathéodory solution regularity of System (15) across the switching interface
$\xi = 0$: $U, V, z$ are continuous everywhere, $U$ and $z$ are differentiable everywhere and
satisfy Equations (15a) and (15c) at all $\xi \in \mathbb{R}$, while $V$ is differentiable on
$\mathbb{R} \setminus \{0\}$ and satisfies Equation (15b) on $\mathbb{R} \setminus \{0\}$. -/
def IsSplitTWODESolution (w c h γ : ℝ) (K U V z : ℝ → ℝ) : Prop :=
  Continuous U ∧
  Continuous V ∧
  Continuous z ∧
  Differentiable ℝ U ∧
  Differentiable ℝ z ∧
  (∀ ξ ≠ 0, DifferentiableAt ℝ V ξ) ∧
  (∀ ξ, K (U ξ) * deriv U ξ = (w - c) * U ξ - c * h * z ξ + c / γ * (1 - V ξ)) ∧
  (∀ ξ ≠ 0, c * deriv V ξ = γ * U ξ * V ξ * waveBurningIndicator ξ) ∧
  (∀ ξ, c * deriv z ξ = -U ξ)

@[simp]
theorem isSplitTWODESolution_iff (w c h γ : ℝ) (K U V z : ℝ → ℝ) :
    IsSplitTWODESolution w c h γ K U V z ↔
      Continuous U ∧ Continuous V ∧ Continuous z ∧
      Differentiable ℝ U ∧ Differentiable ℝ z ∧
      (∀ ξ ≠ 0, DifferentiableAt ℝ V ξ) ∧
      (∀ ξ, K (U ξ) * deriv U ξ = (w - c) * U ξ - c * h * z ξ + c / γ * (1 - V ξ)) ∧
      (∀ ξ ≠ 0, c * deriv V ξ = γ * U ξ * V ξ * waveBurningIndicator ξ) ∧
      (∀ ξ, c * deriv z ξ = -U ξ) :=
  Iff.rfl

/-- Equation (16) (`\label{eq:BC_ode}`, `draft.tex:321–328`), guarded with `.Nonempty` on
$\{\xi : U(\xi) > 1\}$ so `sSup` avoids the Lean empty-set default `0`. -/
def TravellingWaveODEBoundary (h γ r : ℝ) (U V z : ℝ → ℝ) : Prop :=
  r ∈ Ioo (0 : ℝ) 1 ∧
  Tendsto U atTop (𝓝 0) ∧
  Tendsto V atTop (𝓝 1) ∧
  Tendsto z atTop (𝓝 0) ∧
  Tendsto U atBot (𝓝 0) ∧
  Tendsto V atBot (𝓝 r) ∧
  Tendsto z atBot (𝓝 (1 / (γ * h) * (1 - r))) ∧
  {ξ : ℝ | 1 < U ξ}.Nonempty ∧
  sSup {ξ : ℝ | 1 < U ξ} = 0 ∧
  U 0 = 1 ∧
  (∀ ξ > 0, U ξ < 1 ∧ V ξ = 1)

@[simp]
theorem travellingWaveODEBoundary_iff (h γ r : ℝ) (U V z : ℝ → ℝ) :
    TravellingWaveODEBoundary h γ r U V z ↔
      r ∈ Ioo (0 : ℝ) 1 ∧
      Tendsto U atTop (𝓝 0) ∧
      Tendsto V atTop (𝓝 1) ∧
      Tendsto z atTop (𝓝 0) ∧
      Tendsto U atBot (𝓝 0) ∧
      Tendsto V atBot (𝓝 r) ∧
      Tendsto z atBot (𝓝 (1 / (γ * h) * (1 - r))) ∧
      {ξ : ℝ | 1 < U ξ}.Nonempty ∧
      sSup {ξ : ℝ | 1 < U ξ} = 0 ∧
      U 0 = 1 ∧
      (∀ ξ > 0, U ξ < 1 ∧ V ξ = 1) :=
  Iff.rfl

/-- Equilibrium point predicate for System (15) (`draft.tex:311–329`). -/
def IsODEEquilibrium (w c h γ u_eq v_eq z_eq : ℝ) : Prop :=
  (w - c) * u_eq - c * h * z_eq + c / γ * (1 - v_eq) = 0 ∧
  γ * u_eq * v_eq = 0 ∧
  -u_eq = 0

@[simp]
theorem isODEEquilibrium_iff_def (w c h γ u_eq v_eq z_eq : ℝ) :
    IsODEEquilibrium w c h γ u_eq v_eq z_eq ↔
      (w - c) * u_eq - c * h * z_eq + c / γ * (1 - v_eq) = 0 ∧
      γ * u_eq * v_eq = 0 ∧
      -u_eq = 0 :=
  Iff.rfl

/-- Spatial reflection $(x, t) \mapsto (-x, t)$ (`draft.tex:336, 511`). -/
def spatialReflect (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := u (-x) t

theorem spatialReflect_def (u : ℝ → ℝ → ℝ) (x t : ℝ) : spatialReflect u x t = u (-x) t := by rfl

/-- Existence of a forward (right-moving) split-domain travelling wave of System (15)–(16)
with $c > 0$. -/
def ExistsForwardTW (w c h γ : ℝ) (K : ℝ → ℝ) : Prop :=
  0 < c ∧ ∃ r U V z,
    IsSplitTWODESolution w c h γ K U V z ∧
    TravellingWaveODEBoundary h γ r U V z

theorem existsForwardTW_def (w c h γ : ℝ) (K : ℝ → ℝ) :
    ExistsForwardTW w c h γ K ↔
      0 < c ∧ ∃ r U V z,
        IsSplitTWODESolution w c h γ K U V z ∧ TravellingWaveODEBoundary h γ r U V z :=
  Iff.rfl

/-- Existence of a backward (left-moving) travelling wave with speed $c_- < 0$ via spatial
reflection $w' = -w$, $c' = -c_- > 0$ (`draft.tex:336, 511`). -/
def ExistsBackwardTW (w c_neg h γ : ℝ) (K : ℝ → ℝ) : Prop :=
  c_neg < 0 ∧ ExistsForwardTW (-w) (-c_neg) h γ K

theorem existsBackwardTW_def (w c_neg h γ : ℝ) (K : ℝ → ℝ) :
    ExistsBackwardTW w c_neg h γ K ↔ c_neg < 0 ∧ ExistsForwardTW (-w) (-c_neg) h γ K :=
  Iff.rfl

/-- Literal reading of Claim 1 (`draft.tex:333–334`) demanding that both $c_+ > 0$ and $c_- < 0$
directly solve System (15)–(16) with non-negative temperature $U \ge 0$ and $c_+ + c_- > 0$ for
all $w \in [0, \bar{w})$. -/
def LiteralClaim1ODE (h γ : ℝ) (K : ℝ → ℝ) : Prop :=
  h < 1 ∧ ∃ wbar > 0,
    (∀ w ∈ Ico (0 : ℝ) wbar, ∃ c_pos c_neg,
      0 < c_pos ∧ c_neg < 0 ∧ 0 < c_pos + c_neg ∧
      (∃ r U V z, (∀ ξ, 0 ≤ U ξ) ∧
        IsSplitTWODESolution w c_pos h γ K U V z ∧ TravellingWaveODEBoundary h γ r U V z) ∧
      (∃ r U V z, (∀ ξ, 0 ≤ U ξ) ∧
        IsSplitTWODESolution w c_neg h γ K U V z ∧ TravellingWaveODEBoundary h γ r U V z)) ∧
    (∀ w > wbar,
      (∃ c_pos, ExistsForwardTW w c_pos h γ K) ∧
      (∀ c_neg < 0, ¬ ∃ r U V z, (∀ ξ, 0 ≤ U ξ) ∧
        IsSplitTWODESolution w c_neg h γ K U V z ∧ TravellingWaveODEBoundary h γ r U V z))

@[simp]
theorem literalClaim1ODE_iff (h γ : ℝ) (K : ℝ → ℝ) :
    LiteralClaim1ODE h γ K ↔
      h < 1 ∧ ∃ wbar > 0,
        (∀ w ∈ Ico (0 : ℝ) wbar, ∃ c_pos c_neg,
          0 < c_pos ∧ c_neg < 0 ∧ 0 < c_pos + c_neg ∧
          (∃ r U V z, (∀ ξ, 0 ≤ U ξ) ∧
            IsSplitTWODESolution w c_pos h γ K U V z ∧ TravellingWaveODEBoundary h γ r U V z) ∧
          (∃ r U V z, (∀ ξ, 0 ≤ U ξ) ∧
            IsSplitTWODESolution w c_neg h γ K U V z ∧ TravellingWaveODEBoundary h γ r U V z)) ∧
        (∀ w > wbar,
          (∃ c_pos, ExistsForwardTW w c_pos h γ K) ∧
          (∀ c_neg < 0, ¬ ∃ r U V z, (∀ ξ, 0 ≤ U ξ) ∧
            IsSplitTWODESolution w c_neg h γ K U V z ∧
            TravellingWaveODEBoundary h γ r U V z)) :=
  Iff.rfl

/-- Symmetry-consistent Claim 1 (`draft.tex:333–334, 452, 511`): future-work travelling wave
existence and wind bifurcation claim. -/
def ADRPFTravellingWaveClaim (h γ : ℝ) (K : ℝ → ℝ) : Prop :=
  h < 1 ∧ ∃ wbar > 0,
    (∀ w ∈ Ico (0 : ℝ) wbar, ∃ c_pos c_neg,
      ExistsForwardTW w c_pos h γ K ∧
      ExistsBackwardTW w c_neg h γ K ∧
      0 ≤ c_pos + c_neg ∧
      (0 < w → 0 < c_pos + c_neg)) ∧
    (∀ w > wbar,
      (∃ c_pos, ExistsForwardTW w c_pos h γ K) ∧
      (∀ c_neg, ¬ ExistsBackwardTW w c_neg h γ K))

@[simp]
theorem adrpfTravellingWaveClaim_iff (h γ : ℝ) (K : ℝ → ℝ) :
    ADRPFTravellingWaveClaim h γ K ↔
      h < 1 ∧ ∃ wbar > 0,
        (∀ w ∈ Ico (0 : ℝ) wbar, ∃ c_pos c_neg,
          ExistsForwardTW w c_pos h γ K ∧
          ExistsBackwardTW w c_neg h γ K ∧
          0 ≤ c_pos + c_neg ∧
          (0 < w → 0 < c_pos + c_neg)) ∧
        (∀ w > wbar,
          (∃ c_pos, ExistsForwardTW w c_pos h γ K) ∧
          (∀ c_neg, ¬ ExistsBackwardTW w c_neg h γ K)) :=
  Iff.rfl

/-- Squared equilibrium residual $u^2 + (h z - \gamma^{-1}(1 - v))^2$ in Algorithm 1
(`\label{algo:shooting}`, `draft.tex:507`). -/
noncomputable def equilibriumSqDist (h γ u v z : ℝ) : ℝ :=
  u ^ 2 + (h * z - γ⁻¹ * (1 - v)) ^ 2

theorem equilibriumSqDist_def (h γ u v z : ℝ) :
    equilibriumSqDist h γ u v z = u ^ 2 + (h * z - γ⁻¹ * (1 - v)) ^ 2 := by rfl

/-- Algorithm 1 (`\label{algo:shooting}`, `draft.tex:507`): Shooting closest-approach residual
$d_c := \inf \{ u_c(\xi)^2 + (h z_c(\xi) - \gamma^{-1}(1 - v_c(\xi)))^2 : \xi < 0 \}$. -/
noncomputable def shootingDistance (h γ : ℝ) (U V z : ℝ → ℝ) : ℝ :=
  sInf ((fun ξ ↦ equilibriumSqDist h γ (U ξ) (V ξ) (z ξ)) '' Iio (0 : ℝ))

theorem shootingDistance_def (h γ : ℝ) (U V z : ℝ → ℝ) :
    shootingDistance h γ U V z =
      sInf ((fun ξ ↦ equilibriumSqDist h γ (U ξ) (V ξ) (z ξ)) '' Iio (0 : ℝ)) := by rfl

/-- Decaying eigenvalue $\lambda_-(w, c, h) = \frac{(w - c) - \sqrt{(w - c)^2 + 4h}}{2}$
for $K \equiv 1$ on $\xi > 0$. -/
noncomputable def aheadEigenvalue (w c h : ℝ) : ℝ :=
  ((w - c) - Real.sqrt ((w - c) ^ 2 + 4 * h)) / 2

theorem aheadEigenvalue_def (w c h : ℝ) :
    aheadEigenvalue w c h = ((w - c) - Real.sqrt ((w - c) ^ 2 + 4 * h)) / 2 := by rfl

/-- Closed-form ahead-of-front temperature $U_c(\xi) = \exp(\lambda_-(w, c, h) \xi)$ on $\xi \ge 0$
for $K \equiv 1$. -/
noncomputable def aheadShootingU (w c h ξ : ℝ) : ℝ :=
  Real.exp (aheadEigenvalue w c h * ξ)

theorem aheadShootingU_def (w c h ξ : ℝ) :
    aheadShootingU w c h ξ = Real.exp (aheadEigenvalue w c h * ξ) := by rfl

/-- Closed-form ahead-of-front thermal energy
$z_c(\xi) = (-c \lambda_-(w, c, h))^{-1} \exp(\lambda_-(w, c, h) \xi)$ on $\xi \ge 0$ for
$K \equiv 1$. -/
noncomputable def aheadShootingZ (w c h ξ : ℝ) : ℝ :=
  (-c * aheadEigenvalue w c h)⁻¹ * Real.exp (aheadEigenvalue w c h * ξ)

theorem aheadShootingZ_def (w c h ξ : ℝ) :
    aheadShootingZ w c h ξ =
      (-c * aheadEigenvalue w c h)⁻¹ * Real.exp (aheadEigenvalue w c h * ξ) := by rfl

end Papers.arxiv_2401_17468
