module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Cesar Agustin Sangay, Alexis
   Rodriguez Carranza, George J. Bautista, Juan Carlos Ponte Bejarano, Jose Luis Ponte Bejarano,
   Eddy Cristiam Miranda Ramos, "Numerical approximation of the insitu combustion model using
   the nonlinear mixed complementarity method", arXiv:2409.19502 (v1),
   https://arxiv.org/abs/2409.19502. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Physical and Dimensionless PDEs for One-Dimensional In-Situ Combustion

This module formalizes under standard Lean axioms the continuous one-dimensional in-situ
combustion equations, their dimensionless rescaling, and their continuous mixed complementarity
formulation on functions $\mathbb{R} \to \mathbb{R} \to \mathbb{R}$ of spatial coordinate $x$ and
time coordinate $t$.

## Main declarations

- `Papers.arxiv_2409_19502.partialT`, `Papers.arxiv_2409_19502.partialX`,
  `Papers.arxiv_2409_19502.partialXX`: temporal and first/second spatial partial derivative
  operators on $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, together with constant, scalar,
  addition, and affine coordinate-rescaling identities.
- `Papers.arxiv_2409_19502.idealGasDensity`, `Papers.arxiv_2409_19502.arrheniusRate`,
  `Papers.arxiv_2409_19502.IsDimensionalCombustionSolOn`: molar ideal-gas density
  $\rho = P / (T R)$, Arrhenius fuel oxidation rate
  $W_r = k_p \rho_f \exp(-E_r / (R T))$, and the dimensional heat-fuel-gas PDE predicate with
  positivity and differentiability guards, together with smooth equilibrium witnesses including
  typical reservoir constants.
- `Papers.arxiv_2409_19502.dimlessGasDensity`, `Papers.arxiv_2409_19502.unitConvectiveFlux`,
  `Papers.arxiv_2409_19502.convectiveFlux`, `Papers.arxiv_2409_19502.arrheniusFactor`,
  `Papers.arxiv_2409_19502.dimlessReactionRate`: dimensionless gas density
  $\theta_0 / (\theta + \theta_0)$, convective thermal flux $F(\theta) = u \rho(\theta) \theta$,
  and Arrhenius reaction rate
  $\Phi(\theta, \eta) = \beta (1 - \eta) \exp(-E / (\theta + \theta_0))$, with exact derivatives,
  strict monotonicity, global Lipschitz bounds on $[0, \infty)$, continuity, and uniform
  exponential bounds.
- `Papers.arxiv_2409_19502.dimlessActivationEnergy`,
  `Papers.arxiv_2409_19502.dimlessReservoirTemp`,
  `Papers.arxiv_2409_19502.dimlessWaveVelocity`,
  `Papers.arxiv_2409_19502.arrhenius_exponent_rescale`,
  `Papers.arxiv_2409_19502.idealGasDensity_ratio_eq_dimlessGasDensity`,
  `Papers.arxiv_2409_19502.arrheniusRate_rescale`,
  `Papers.arxiv_2409_19502.convectiveEnthalpy_rescale`: dimensionless parameter ratios and exact
  algebraic rescaling identities linking dimensional and dimensionless constitutive laws.
- `Papers.arxiv_2409_19502.thermalPDEResidual`, `Papers.arxiv_2409_19502.fuelPDEResidual`,
  `Papers.arxiv_2409_19502.IsDimensionlessCombustionSolOn`,
  `Papers.arxiv_2409_19502.IsReservoirInitialCond`,
  `Papers.arxiv_2409_19502.IsDirichletLeftCond`,
  `Papers.arxiv_2409_19502.IsNeumannRightCond`,
  `Papers.arxiv_2409_19502.IsContinuousComplementaritySolOn`: dimensionless PDE residuals,
  initial and Dirichlet/Neumann boundary predicates, continuous mixed complementarity solution
  predicate, active-zone PDE recovery where $\theta > 0$, non-constant parabolic burned-zone
  witnesses, and the chain-rule equivalences `isDimensionalCombustionSolOn_iff_dimensionless`
  and `isDimensionalCombustionSolOn_table1_iff_dimensionless`.

## Source correspondence

- Dimensional heat balance, immobile fuel balance, ideal-gas law, and Arrhenius reaction rate:
  `\label{S1}`, `\label{tabeladecombustaoinsitu}`.
- Dimensionless system, constitutive functions, dimensionless constants, and reservoir/injection
  conditions: `\label{5.5}`, `\label{constantesadimensionais}`.
- Boundary conditions and continuous mixed complementarity formulation:
  `\label{direchelt-insitu}`, `\label{Q en situ}`.

## Formalization notes

See `Papers/arxiv_2409_19502/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2409_19502

/-! ### Spatial and Temporal Partial Derivative Operators -/

/-- First temporal partial derivative $\partial_t u(x, t)$ of $u : \mathbb{R} \to \mathbb{R} \to
\mathbb{R}$ at $(x, t)$. -/
noncomputable def partialT (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun t' ↦ u x t') t

/-- Unfolding identity for `partialT`. -/
lemma partialT_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialT u x t = deriv (fun t' ↦ u x t') t := rfl

/-- First spatial partial derivative $\partial_x u(x, t)$ of $u : \mathbb{R} \to \mathbb{R} \to
\mathbb{R}$ at $(x, t)$. -/
noncomputable def partialX (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun x' ↦ u x' t) x

/-- Unfolding identity for `partialX`. -/
lemma partialX_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialX u x t = deriv (fun x' ↦ u x' t) x := rfl

/-- Second spatial partial derivative $\partial_{xx} u(x, t)$ of $u : \mathbb{R} \to \mathbb{R} \to
\mathbb{R}$ at $(x, t)$. -/
noncomputable def partialXX (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun x' ↦ partialX u x' t) x

/-- Unfolding identity for `partialXX`. -/
lemma partialXX_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialXX u x t = deriv (fun x' ↦ partialX u x' t) x := rfl

/-- The temporal partial derivative of a spatially and temporally constant field vanishes. -/
@[simp]
lemma partialT_const (c x t : ℝ) : partialT (fun _ _ ↦ c) x t = 0 := by
  simp [partialT]

/-- The first spatial partial derivative of a constant field vanishes. -/
@[simp]
lemma partialX_const (c x t : ℝ) : partialX (fun _ _ ↦ c) x t = 0 := by
  simp [partialX]

/-- The second spatial partial derivative of a constant field vanishes. -/
@[simp]
lemma partialXX_const (c x t : ℝ) : partialXX (fun _ _ ↦ c) x t = 0 := by
  simp [partialXX]

/-- Constant factors pull out of `partialT`. -/
@[simp]
lemma partialT_const_mul (c : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialT (fun x' t' ↦ c * u x' t') x t = c * partialT u x t := by
  simp [partialT]

/-- Constant factors pull out of `partialX`. -/
@[simp]
lemma partialX_const_mul (c : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialX (fun x' t' ↦ c * u x' t') x t = c * partialX u x t := by
  simp [partialX]

/-- Constant factors pull out of `partialXX`. -/
@[simp]
lemma partialXX_const_mul (c : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialXX (fun x' t' ↦ c * u x' t') x t = c * partialXX u x t := by
  simp [partialXX, partialX_const_mul]

/-- `partialT` is additive on functions differentiable in time at $(x, t)$. -/
lemma partialT_add {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun t' ↦ u x t') t)
    (hv : DifferentiableAt ℝ (fun t' ↦ v x t') t) :
    partialT (fun x' t' ↦ u x' t' + v x' t') x t = partialT u x t + partialT v x t :=
  deriv_add hu hv

/-- `partialX` is additive on functions differentiable in space at $(x, t)$. -/
lemma partialX_add {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun x' ↦ u x' t) x)
    (hv : DifferentiableAt ℝ (fun x' ↦ v x' t) x) :
    partialX (fun x' t' ↦ u x' t' + v x' t') x t = partialX u x t + partialX v x t :=
  deriv_add hu hv

private lemma differentiableAt_affine_div_iff {f : ℝ → ℝ} {a b τ z : ℝ}
    (hb : b ≠ 0) (hτ : τ ≠ 0) :
    DifferentiableAt ℝ (fun s ↦ a + b * f (s / τ)) z ↔ DifferentiableAt ℝ f (z / τ) := by
  constructor
  · intro hg
    have hmul : DifferentiableAt ℝ (fun w : ℝ ↦ τ * w) (z / τ) :=
      differentiableAt_id.const_mul τ
    have hg' : DifferentiableAt ℝ (fun s ↦ a + b * f (s / τ)) (τ * (z / τ)) := by
      rwa [mul_div_cancel₀ z hτ]
    have hcomp : DifferentiableAt ℝ
        ((fun s ↦ a + b * f (s / τ)) ∘ fun w ↦ τ * w) (z / τ) :=
      hg'.comp (z / τ) hmul
    rw [Function.comp_def] at hcomp
    have hsub := (hcomp.sub_const a).div_const b
    have hfun : (fun w ↦ (a + b * f (τ * w / τ) - a) / b) = f := by
      ext w
      rw [mul_div_cancel_left₀ w hτ, add_sub_cancel_left, mul_div_cancel_left₀ _ hb]
    rwa [hfun] at hsub
  · intro hf
    have hdiv : DifferentiableAt ℝ (fun s : ℝ ↦ s / τ) z :=
      differentiableAt_id.div_const τ
    have hcomp : DifferentiableAt ℝ (f ∘ fun s : ℝ ↦ s / τ) z := hf.comp z hdiv
    rw [Function.comp_def] at hcomp
    exact (hcomp.const_mul b).const_add a

private lemma deriv_affine_div (a b τ : ℝ) (f : ℝ → ℝ) (z : ℝ) :
    deriv (fun s ↦ a + b * f (s / τ)) z = (b / τ) * deriv f (z / τ) := by
  by_cases hb : b = 0
  · subst hb; simp
  by_cases hτ : τ = 0
  · subst hτ; simp
  by_cases hf : DifferentiableAt ℝ f (z / τ)
  · have hcomp : HasDerivAt (f ∘ fun s : ℝ ↦ s / τ) (deriv f (z / τ) * (1 / τ)) z :=
      hf.hasDerivAt.comp z ((hasDerivAt_id z).div_const τ)
    rw [Function.comp_def] at hcomp
    have hd : HasDerivAt (fun s ↦ a + b * f (s / τ))
        (0 + b * (deriv f (z / τ) * (1 / τ))) z :=
      (hasDerivAt_const z a).add (hcomp.const_mul b)
    rw [hd.deriv]
    ring
  · have hg : ¬ DifferentiableAt ℝ (fun s ↦ a + b * f (s / τ)) z :=
      fun h ↦ hf ((differentiableAt_affine_div_iff hb hτ).mp h)
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hg, mul_zero]

/-- Chain-rule rescaling of `partialT` under an affine value map and coordinate dilation
$(x', t') \mapsto (x' / \xi, t' / \tau)$. -/
lemma partialT_rescale (a b ξ τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialT (fun x' t' ↦ a + b * u (x' / ξ) (t' / τ)) x t =
      (b / τ) * partialT u (x / ξ) (t / τ) :=
  deriv_affine_div a b τ (fun s ↦ u (x / ξ) s) t

/-- Chain-rule rescaling of `partialT` under temporal dilation $t' \mapsto t' / \tau$. -/
lemma partialT_affine_div (a b τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialT (fun x' t' ↦ a + b * u x' (t' / τ)) x t = (b / τ) * partialT u x (t / τ) :=
  deriv_affine_div a b τ (fun s ↦ u x s) t

/-- Chain-rule rescaling of `partialX` under an affine value map and coordinate dilation
$(x', t') \mapsto (x' / \xi, t' / \tau)$. -/
lemma partialX_rescale (a b ξ τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialX (fun x' t' ↦ a + b * u (x' / ξ) (t' / τ)) x t =
      (b / ξ) * partialX u (x / ξ) (t / τ) :=
  deriv_affine_div a b ξ (fun s ↦ u s (t / τ)) x

/-- Chain-rule rescaling of `partialXX` under an affine value map and coordinate dilation
$(x', t') \mapsto (x' / \xi, t' / \tau)$. -/
lemma partialXX_rescale (a b ξ τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialXX (fun x' t' ↦ a + b * u (x' / ξ) (t' / τ)) x t =
      (b / ξ ^ 2) * partialXX u (x / ξ) (t / τ) := by
  have h1 : (fun x' ↦ partialX (fun x'' t'' ↦ a + b * u (x'' / ξ) (t'' / τ)) x' t) =
      fun x' ↦ (0 : ℝ) + (b / ξ) * (fun s ↦ partialX u s (t / τ)) (x' / ξ) := by
    ext x'
    simp [partialX_rescale]
  rw [partialXX, h1, deriv_affine_div 0 (b / ξ) ξ (fun s ↦ partialX u s (t / τ)) x,
    partialXX, div_div, sq]

/-! ### Dimensional Physical Quantities and PDE -/

/-- Molar gas density $\rho = P / (T R)$ given by the ideal gas law at prevailing pressure $P$,
ideal gas constant $R$, and absolute temperature $T$. -/
noncomputable def idealGasDensity (P R T_val : ℝ) : ℝ :=
  P / (T_val * R)

/-- Unfolding identity for `idealGasDensity`. -/
lemma idealGasDensity_def (P R T_val : ℝ) :
    idealGasDensity P R T_val = P / (T_val * R) := rfl

/-- `idealGasDensity` is strictly positive when pressure, gas constant, and absolute temperature
are strictly positive. -/
lemma idealGasDensity_pos {P R T_val : ℝ} (hP : 0 < P) (hR : 0 < R) (hT : 0 < T_val) :
    0 < idealGasDensity P R T_val :=
  div_pos hP (mul_pos hT hR)

/-- `idealGasDensity` is nonnegative for nonnegative pressure, gas constant, and temperature. -/
lemma idealGasDensity_nonneg {P R T_val : ℝ} (hP : 0 ≤ P) (hR : 0 ≤ R) (hT : 0 ≤ T_val) :
    0 ≤ idealGasDensity P R T_val :=
  div_nonneg hP (mul_nonneg hT hR)

/-- Arrhenius molar fuel reaction rate $W_r = k_p \rho_f \exp(-E_r / (R T))$. -/
noncomputable def arrheniusRate (k_p E_r R T_val ρ_f_val : ℝ) : ℝ :=
  k_p * ρ_f_val * Real.exp (-E_r / (R * T_val))

/-- Unfolding identity for `arrheniusRate`. -/
lemma arrheniusRate_def (k_p E_r R T_val ρ_f_val : ℝ) :
    arrheniusRate k_p E_r R T_val ρ_f_val = k_p * ρ_f_val * Real.exp (-E_r / (R * T_val)) := rfl

/-- The Arrhenius reaction rate vanishes when the fuel concentration is zero. -/
@[simp, grind =]
lemma arrheniusRate_zero_fuel (k_p E_r R T_val : ℝ) :
    arrheniusRate k_p E_r R T_val 0 = 0 := by
  simp [arrheniusRate]

/-- `arrheniusRate` is nonnegative when $k_p \ge 0$ and $\rho_f \ge 0$. -/
lemma arrheniusRate_nonneg {k_p ρ_f_val : ℝ} (hk : 0 ≤ k_p) (hρ : 0 ≤ ρ_f_val)
    (E_r R T_val : ℝ) :
    0 ≤ arrheniusRate k_p E_r R T_val ρ_f_val :=
  mul_nonneg (mul_nonneg hk hρ) (Real.exp_pos _).le

/-- `arrheniusRate` is strictly positive when $k_p > 0$ and $\rho_f > 0$. -/
lemma arrheniusRate_pos {k_p ρ_f_val : ℝ} (hk : 0 < k_p) (hρ : 0 < ρ_f_val)
    (E_r R T_val : ℝ) :
    0 < arrheniusRate k_p E_r R T_val ρ_f_val :=
  mul_pos (mul_pos hk hρ) (Real.exp_pos _)

/-- Pointwise classical solution predicate on $\Omega \subseteq \mathbb{R} \times \mathbb{R}$ for
the dimensional one-dimensional in-situ combustion equations coupling porous-medium heat balance,
immobile fuel oxidation, and the ideal gas law, with $R \ne 0$, strictly positive absolute
temperature $T(x, t) > 0$, and differentiability of every differentiated field. -/
def IsDimensionalCombustionSolOn (Ω : Set (ℝ × ℝ))
    (C_m C_g u_vel T_res lam Q_r μ_f k_p E_r R P : ℝ)
    (T ρ_f ρ : ℝ → ℝ → ℝ) : Prop :=
  R ≠ 0 ∧ ∀ p ∈ Ω,
    0 < T p.1 p.2 ∧
    DifferentiableAt ℝ (fun t' ↦ T p.1 t') p.2 ∧
    DifferentiableAt ℝ (fun x' ↦ T x' p.2) p.1 ∧
    DifferentiableAt ℝ (fun x' ↦ partialX T x' p.2) p.1 ∧
    DifferentiableAt ℝ (fun x' ↦ C_g * ρ x' p.2 * u_vel * (T x' p.2 - T_res)) p.1 ∧
    DifferentiableAt ℝ (fun t' ↦ ρ_f p.1 t') p.2 ∧
    C_m * partialT T p.1 p.2 +
        partialX (fun x' t' ↦ C_g * ρ x' t' * u_vel * (T x' t' - T_res)) p.1 p.2 =
      lam * partialXX T p.1 p.2 + Q_r * arrheniusRate k_p E_r R (T p.1 p.2) (ρ_f p.1 p.2) ∧
    partialT ρ_f p.1 p.2 = -μ_f * arrheniusRate k_p E_r R (T p.1 p.2) (ρ_f p.1 p.2) ∧
    ρ p.1 p.2 = idealGasDensity P R (T p.1 p.2)

/-- Unfolding equivalence for `IsDimensionalCombustionSolOn`. -/
lemma isDimensionalCombustionSolOn_def (Ω : Set (ℝ × ℝ))
    (C_m C_g u_vel T_res lam Q_r μ_f k_p E_r R P : ℝ)
    (T ρ_f ρ : ℝ → ℝ → ℝ) :
    IsDimensionalCombustionSolOn Ω C_m C_g u_vel T_res lam Q_r μ_f k_p E_r R P T ρ_f ρ ↔
      R ≠ 0 ∧ ∀ p ∈ Ω,
        0 < T p.1 p.2 ∧
        DifferentiableAt ℝ (fun t' ↦ T p.1 t') p.2 ∧
        DifferentiableAt ℝ (fun x' ↦ T x' p.2) p.1 ∧
        DifferentiableAt ℝ (fun x' ↦ partialX T x' p.2) p.1 ∧
        DifferentiableAt ℝ (fun x' ↦ C_g * ρ x' p.2 * u_vel * (T x' p.2 - T_res)) p.1 ∧
        DifferentiableAt ℝ (fun t' ↦ ρ_f p.1 t') p.2 ∧
        C_m * partialT T p.1 p.2 +
            partialX (fun x' t' ↦ C_g * ρ x' t' * u_vel * (T x' t' - T_res)) p.1 p.2 =
          lam * partialXX T p.1 p.2 + Q_r * arrheniusRate k_p E_r R (T p.1 p.2) (ρ_f p.1 p.2) ∧
        partialT ρ_f p.1 p.2 = -μ_f * arrheniusRate k_p E_r R (T p.1 p.2) (ρ_f p.1 p.2) ∧
        ρ p.1 p.2 = idealGasDensity P R (T p.1 p.2) := Iff.rfl

/-- Domain monotonicity for `IsDimensionalCombustionSolOn`. -/
lemma IsDimensionalCombustionSolOn.mono {Ω₁ Ω₂ : Set (ℝ × ℝ)}
    {C_m C_g u_vel T_res lam Q_r μ_f k_p E_r R P : ℝ} {T ρ_f ρ : ℝ → ℝ → ℝ}
    (h : IsDimensionalCombustionSolOn Ω₂ C_m C_g u_vel T_res lam Q_r μ_f k_p E_r R P T ρ_f ρ)
    (hsub : Ω₁ ⊆ Ω₂) :
    IsDimensionalCombustionSolOn Ω₁ C_m C_g u_vel T_res lam Q_r μ_f k_p E_r R P T ρ_f ρ :=
  ⟨h.1, fun p hp ↦ h.2 p (hsub hp)⟩

/-- Fuel-depleted reservoir equilibrium $T(x, t) = T_{\mathrm{res}} > 0$, $\rho_f(x, t) = 0$,
$\rho(x, t) = P / (T_{\mathrm{res}} R)$ is a global smooth solution of
`IsDimensionalCombustionSolOn` on $\mathbb{R} \times \mathbb{R}$. -/
theorem isDimensionalCombustionSolOn_reservoir_equilibrium
    (C_m C_g u_vel T_res lam Q_r μ_f k_p E_r R P : ℝ)
    (hR : R ≠ 0) (hTres : 0 < T_res) :
    IsDimensionalCombustionSolOn Set.univ C_m C_g u_vel T_res lam Q_r μ_f k_p E_r R P
      (fun _ _ ↦ T_res) (fun _ _ ↦ 0) (fun _ _ ↦ idealGasDensity P R T_res) := by
  refine ⟨hR, fun p _ ↦ ?_⟩
  refine ⟨hTres, differentiableAt_const _, differentiableAt_const _, ?_, ?_,
    differentiableAt_const _, ?_, ?_, rfl⟩
  · simp
  · simp
  · simp
  · simp

/-- Benchmark instantiation of `IsDimensionalCombustionSolOn` at the concrete physical reservoir
parameters ($T_{\mathrm{res}} = 273$, $C_m = 2 \times 10^6$, $C_g = 27.42$, $\lambda = 0.87$,
$Q_r = 4 \times 10^5$, $u_{\mathrm{inj}} = 0.0023$, $E_r = 58000$, $k_p = 500$, $R = 8.314$,
$P = 101325$, $\mu_f = 1$). -/
theorem isDimensionalCombustionSolOn_benchmark_params :
    IsDimensionalCombustionSolOn Set.univ
      2e6 27.42 0.0023 273 0.87 4e5 1 500 58000 8.314 101325
      (fun _ _ ↦ 273) (fun _ _ ↦ 0) (fun _ _ ↦ idealGasDensity 101325 8.314 273) :=
  isDimensionalCombustionSolOn_reservoir_equilibrium _ _ _ _ _ _ _ _ _ _ _
    (by norm_num) (by norm_num)

/-! ### Dimensionless Constitutive Functions, Parameters, and Analytic Properties -/

/-- Dimensionless gas density $\rho(\theta) = \theta_0 / (\theta + \theta_0)$. -/
noncomputable def dimlessGasDensity (θ₀ θ_val : ℝ) : ℝ :=
  θ₀ / (θ_val + θ₀)

/-- Unfolding identity for `dimlessGasDensity`. -/
lemma dimlessGasDensity_def (θ₀ θ_val : ℝ) :
    dimlessGasDensity θ₀ θ_val = θ₀ / (θ_val + θ₀) := rfl

/-- At zero dimensionless temperature $\theta = 0$ (with $\theta_0 \ne 0$), the dimensionless gas
density equals $1$. -/
@[simp, grind =]
lemma dimlessGasDensity_zero {θ₀ : ℝ} (hθ₀ : θ₀ ≠ 0) :
    dimlessGasDensity θ₀ 0 = 1 := by
  simp [dimlessGasDensity, hθ₀]

/-- Unit-speed dimensionless convective flux $\rho(\theta) \theta =
(\theta_0 / (\theta + \theta_0)) \theta$. -/
noncomputable def unitConvectiveFlux (θ₀ θ_val : ℝ) : ℝ :=
  dimlessGasDensity θ₀ θ_val * θ_val

/-- Unfolding identity for `unitConvectiveFlux`. -/
lemma unitConvectiveFlux_def (θ₀ θ_val : ℝ) :
    unitConvectiveFlux θ₀ θ_val = dimlessGasDensity θ₀ θ_val * θ_val := rfl

/-- The unit convective flux vanishes at $\theta = 0$. -/
@[simp, grind =]
lemma unitConvectiveFlux_zero (θ₀ : ℝ) : unitConvectiveFlux θ₀ 0 = 0 := by
  simp [unitConvectiveFlux]

/-- Dimensionless convective thermal flux $F(\theta) = u \rho(\theta) \theta$. -/
noncomputable def convectiveFlux (u θ₀ θ_val : ℝ) : ℝ :=
  u * unitConvectiveFlux θ₀ θ_val

/-- Unfolding identity for `convectiveFlux`. -/
lemma convectiveFlux_def (u θ₀ θ_val : ℝ) :
    convectiveFlux u θ₀ θ_val = u * unitConvectiveFlux θ₀ θ_val := rfl

/-- `convectiveFlux` vanishes at $\theta = 0$. -/
@[simp, grind =]
lemma convectiveFlux_zero (u θ₀ : ℝ) : convectiveFlux u θ₀ 0 = 0 := by
  simp [convectiveFlux]

/-- `convectiveFlux` vanishes when the dimensionless wave velocity $u$ is zero. -/
@[simp, grind =]
lemma zero_convectiveFlux (θ₀ θ_val : ℝ) : convectiveFlux 0 θ₀ θ_val = 0 := by
  simp [convectiveFlux]

/-- Temperature-dependent Arrhenius factor $\psi(\theta) = \beta \exp(-E / (\theta + \theta_0))$. -/
noncomputable def arrheniusFactor (β E θ₀ θ_val : ℝ) : ℝ :=
  β * Real.exp (-E / (θ_val + θ₀))

/-- Unfolding identity for `arrheniusFactor`. -/
lemma arrheniusFactor_def (β E θ₀ θ_val : ℝ) :
    arrheniusFactor β E θ₀ θ_val = β * Real.exp (-E / (θ_val + θ₀)) := rfl

/-- Dimensionless reaction rate $\Phi(\theta, \eta) = \beta (1 - \eta)
\exp(-E / (\theta + \theta_0))$. -/
noncomputable def dimlessReactionRate (β E θ₀ θ_val η_val : ℝ) : ℝ :=
  β * (1 - η_val) * Real.exp (-E / (θ_val + θ₀))

/-- Unfolding identity for `dimlessReactionRate`. -/
lemma dimlessReactionRate_def (β E θ₀ θ_val η_val : ℝ) :
    dimlessReactionRate β E θ₀ θ_val η_val =
      β * (1 - η_val) * Real.exp (-E / (θ_val + θ₀)) := rfl

/-- Factorization of `dimlessReactionRate` into `arrheniusFactor` times $(1 - \eta)$. -/
@[simp, grind =]
lemma dimlessReactionRate_eq_arrheniusFactor_mul (β E θ₀ θ_val η_val : ℝ) :
    dimlessReactionRate β E θ₀ θ_val η_val = arrheniusFactor β E θ₀ θ_val * (1 - η_val) := by
  simp only [dimlessReactionRate, arrheniusFactor]
  ring

/-- Complete fuel conversion ($\eta = 1$) annihilates `dimlessReactionRate`. -/
lemma dimlessReactionRate_one (β E θ₀ θ_val : ℝ) :
    dimlessReactionRate β E θ₀ θ_val 1 = 0 := by
  simp

/-- Scaled dimensionless activation energy $E = E_r / (R \Delta T^\star)$. -/
noncomputable def dimlessActivationEnergy (E_r R ΔT_star : ℝ) : ℝ :=
  E_r / (R * ΔT_star)

/-- Unfolding identity for `dimlessActivationEnergy`. -/
lemma dimlessActivationEnergy_def (E_r R ΔT_star : ℝ) :
    dimlessActivationEnergy E_r R ΔT_star = E_r / (R * ΔT_star) := rfl

/-- Scaled dimensionless reservoir temperature $\theta_0 = T_{\mathrm{res}} / \Delta T^\star$. -/
noncomputable def dimlessReservoirTemp (T_res ΔT_star : ℝ) : ℝ :=
  T_res / ΔT_star

/-- Unfolding identity for `dimlessReservoirTemp`. -/
lemma dimlessReservoirTemp_def (T_res ΔT_star : ℝ) :
    dimlessReservoirTemp T_res ΔT_star = T_res / ΔT_star := rfl

/-- Scaled dimensionless wave velocity $u = u_{\mathrm{inj}} t^\star / x^\star$. -/
noncomputable def dimlessWaveVelocity (u_inj t_star x_star : ℝ) : ℝ :=
  u_inj * t_star / x_star

/-- Unfolding identity for `dimlessWaveVelocity`. -/
lemma dimlessWaveVelocity_def (u_inj t_star x_star : ℝ) :
    dimlessWaveVelocity u_inj t_star x_star = u_inj * t_star / x_star := rfl

/-- `dimlessReservoirTemp` is strictly positive when $T_{\mathrm{res}} > 0$ and
$\Delta T^\star > 0$. -/
lemma dimlessReservoirTemp_pos {T_res ΔT_star : ℝ} (hT : 0 < T_res) (hΔT : 0 < ΔT_star) :
    0 < dimlessReservoirTemp T_res ΔT_star :=
  div_pos hT hΔT

/-- For $\theta_0 > 0$ and $\theta \ge 0$, `dimlessGasDensity` is strictly positive. -/
lemma dimlessGasDensity_pos {θ₀ θ_val : ℝ} (hθ₀ : 0 < θ₀) (hθ : 0 ≤ θ_val) :
    0 < dimlessGasDensity θ₀ θ_val :=
  div_pos hθ₀ (by linarith)

/-- For $\theta_0 > 0$ and $\theta \ge 0$, `dimlessGasDensity` is bounded above by $1$. -/
lemma dimlessGasDensity_le_one {θ₀ θ_val : ℝ} (hθ₀ : 0 < θ₀) (hθ : 0 ≤ θ_val) :
    dimlessGasDensity θ₀ θ_val ≤ 1 :=
  (div_le_one (by linarith)).mpr (by linarith)

/-- For $\theta_0 > 0$ and $\theta \ge 0$, `unitConvectiveFlux` is nonnegative. -/
lemma unitConvectiveFlux_nonneg {θ₀ θ_val : ℝ} (hθ₀ : 0 < θ₀) (hθ : 0 ≤ θ_val) :
    0 ≤ unitConvectiveFlux θ₀ θ_val :=
  mul_nonneg (dimlessGasDensity_pos hθ₀ hθ).le hθ

/-- For $\theta_0 > 0$ and $\theta \ge 0$, `unitConvectiveFlux` is strictly bounded above by
$\theta_0$. -/
lemma unitConvectiveFlux_lt {θ₀ θ_val : ℝ} (hθ₀ : 0 < θ₀) (hθ : 0 ≤ θ_val) :
    unitConvectiveFlux θ₀ θ_val < θ₀ := by
  have hden : 0 < θ_val + θ₀ := by linarith
  rw [unitConvectiveFlux, dimlessGasDensity, div_mul_eq_mul_div, div_lt_iff₀ hden]
  nlinarith

/-- Uniform magnitude bound $|F(\theta)| \le |u| \theta_0$ for $\theta_0 > 0$ and $\theta \ge 0$. -/
lemma abs_convectiveFlux_le (u : ℝ) {θ₀ θ_val : ℝ} (hθ₀ : 0 < θ₀) (hθ : 0 ≤ θ_val) :
    |convectiveFlux u θ₀ θ_val| ≤ |u| * θ₀ := by
  rw [convectiveFlux, abs_mul, abs_of_nonneg (unitConvectiveFlux_nonneg hθ₀ hθ)]
  exact mul_le_mul_of_nonneg_left (unitConvectiveFlux_lt hθ₀ hθ).le (abs_nonneg u)

/-- Exact difference identity for `unitConvectiveFlux` away from the pole $-\theta_0$. -/
lemma unitConvectiveFlux_sub {θ₀ s₁ s₂ : ℝ} (h₁ : s₁ + θ₀ ≠ 0) (h₂ : s₂ + θ₀ ≠ 0) :
    unitConvectiveFlux θ₀ s₁ - unitConvectiveFlux θ₀ s₂ =
      θ₀ ^ 2 * (s₁ - s₂) / ((s₁ + θ₀) * (s₂ + θ₀)) := by
  simp only [unitConvectiveFlux, dimlessGasDensity]
  field_simp
  ring

/-- Exact derivative of `unitConvectiveFlux` at any $\theta$ with $\theta + \theta_0 \ne 0$. -/
theorem hasDerivAt_unitConvectiveFlux {θ₀ θ_val : ℝ} (h : θ_val + θ₀ ≠ 0) :
    HasDerivAt (unitConvectiveFlux θ₀) (θ₀ ^ 2 / (θ_val + θ₀) ^ 2) θ_val := by
  have hnum : HasDerivAt (fun s ↦ θ₀ * s) (θ₀ * 1) θ_val :=
    (hasDerivAt_id θ_val).const_mul θ₀
  have hden : HasDerivAt (fun s ↦ s + θ₀) 1 θ_val :=
    (hasDerivAt_id θ_val).add_const θ₀
  have hq := hnum.div hden h
  have hfun : ((fun s ↦ θ₀ * s) / fun s ↦ s + θ₀) = unitConvectiveFlux θ₀ := by
    ext s
    simp [unitConvectiveFlux, dimlessGasDensity, div_mul_eq_mul_div]
  rw [hfun] at hq
  convert hq using 1
  ring

/-- Differentiability of `unitConvectiveFlux` away from $-\theta_0$. -/
lemma differentiableAt_unitConvectiveFlux {θ₀ θ_val : ℝ} (h : θ_val + θ₀ ≠ 0) :
    DifferentiableAt ℝ (unitConvectiveFlux θ₀) θ_val :=
  (hasDerivAt_unitConvectiveFlux h).differentiableAt

/-- Value of `deriv (unitConvectiveFlux θ₀)` away from $-\theta_0$. -/
lemma deriv_unitConvectiveFlux {θ₀ θ_val : ℝ} (h : θ_val + θ₀ ≠ 0) :
    deriv (unitConvectiveFlux θ₀) θ_val = θ₀ ^ 2 / (θ_val + θ₀) ^ 2 :=
  (hasDerivAt_unitConvectiveFlux h).deriv

/-- Exact derivative of `convectiveFlux` away from $-\theta_0$. -/
theorem hasDerivAt_convectiveFlux (u : ℝ) {θ₀ θ_val : ℝ} (h : θ_val + θ₀ ≠ 0) :
    HasDerivAt (convectiveFlux u θ₀) (u * (θ₀ ^ 2 / (θ_val + θ₀) ^ 2)) θ_val :=
  (hasDerivAt_unitConvectiveFlux h).const_mul u

/-- `unitConvectiveFlux` is strictly increasing on $[0, \infty)$ for $\theta_0 > 0$. -/
theorem strictMonoOn_unitConvectiveFlux {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    StrictMonoOn (unitConvectiveFlux θ₀) {s : ℝ | 0 ≤ s} := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hs₁' : 0 ≤ s₁ := hs₁
  have hs₂' : 0 ≤ s₂ := hs₂
  have h₁ : 0 < s₁ + θ₀ := by linarith
  have h₂ : 0 < s₂ + θ₀ := by linarith
  have hdiff := unitConvectiveFlux_sub h₂.ne' h₁.ne'
  have hpos : 0 < θ₀ ^ 2 * (s₂ - s₁) / ((s₂ + θ₀) * (s₁ + θ₀)) :=
    div_pos (mul_pos (sq_pos_of_pos hθ₀) (sub_pos.mpr hlt)) (mul_pos h₂ h₁)
  linarith

/-- `unitConvectiveFlux` is monotone nondecreasing on $[0, \infty)$ for $\theta_0 > 0$. -/
lemma monotoneOn_unitConvectiveFlux {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    MonotoneOn (unitConvectiveFlux θ₀) {s : ℝ | 0 ≤ s} :=
  (strictMonoOn_unitConvectiveFlux hθ₀).monotoneOn

/-- `unitConvectiveFlux` is $1$-Lipschitz on $[0, \infty)$ when $\theta_0 > 0$. -/
theorem abs_unitConvectiveFlux_sub_le {θ₀ s₁ s₂ : ℝ}
    (hθ₀ : 0 < θ₀) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    |unitConvectiveFlux θ₀ s₁ - unitConvectiveFlux θ₀ s₂| ≤ |s₁ - s₂| := by
  have h₁ : 0 < s₁ + θ₀ := by linarith
  have h₂ : 0 < s₂ + θ₀ := by linarith
  rw [unitConvectiveFlux_sub h₁.ne' h₂.ne', abs_div, abs_mul,
    abs_of_pos (sq_pos_of_pos hθ₀), abs_of_pos (mul_pos h₁ h₂), mul_div_right_comm]
  have hle : θ₀ ^ 2 / ((s₁ + θ₀) * (s₂ + θ₀)) ≤ 1 := by
    rw [div_le_one (mul_pos h₁ h₂)]
    nlinarith
  simpa using mul_le_mul_of_nonneg_right hle (abs_nonneg (s₁ - s₂))

/-- Global Lipschitz bound $|F(s_1) - F(s_2)| \le |u| |s_1 - s_2|$ for `convectiveFlux` on
$[0, \infty)$ when $\theta_0 > 0$. -/
theorem abs_convectiveFlux_sub_le (u : ℝ) {θ₀ s₁ s₂ : ℝ}
    (hθ₀ : 0 < θ₀) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    |convectiveFlux u θ₀ s₁ - convectiveFlux u θ₀ s₂| ≤ |u| * |s₁ - s₂| := by
  rw [convectiveFlux, convectiveFlux, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_unitConvectiveFlux_sub_le hθ₀ hs₁ hs₂) (abs_nonneg u)

/-- Continuity of `unitConvectiveFlux` on $[0, \infty)$ when $\theta_0 > 0$. -/
theorem continuousOn_unitConvectiveFlux {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    ContinuousOn (unitConvectiveFlux θ₀) {s : ℝ | 0 ≤ s} := by
  intro s hs
  have hs' : 0 ≤ s := hs
  exact (differentiableAt_unitConvectiveFlux
    (by linarith)).continuousAt.continuousWithinAt

/-- Continuity of `convectiveFlux` on $[0, \infty)$ when $\theta_0 > 0$. -/
theorem continuousOn_convectiveFlux (u : ℝ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    ContinuousOn (convectiveFlux u θ₀) {s : ℝ | 0 ≤ s} :=
  continuous_const.continuousOn.mul (continuousOn_unitConvectiveFlux hθ₀)

/-- Exact derivative of `arrheniusFactor` away from $-\theta_0$. -/
theorem hasDerivAt_arrheniusFactor (β E : ℝ) {θ₀ θ_val : ℝ} (h : θ_val + θ₀ ≠ 0) :
    HasDerivAt (arrheniusFactor β E θ₀)
      (arrheniusFactor β E θ₀ θ_val * (E / (θ_val + θ₀) ^ 2)) θ_val := by
  have hlin : HasDerivAt (fun s ↦ s + θ₀) 1 θ_val := (hasDerivAt_id θ_val).add_const θ₀
  have hquot : HasDerivAt (fun s ↦ -E / (s + θ₀)) (E / (θ_val + θ₀) ^ 2) θ_val := by
    convert (hasDerivAt_const θ_val (-E)).div hlin h using 1
    ring
  have hexp : HasDerivAt (Real.exp ∘ fun s ↦ -E / (s + θ₀))
      (Real.exp (-E / (θ_val + θ₀)) * (E / (θ_val + θ₀) ^ 2)) θ_val :=
    (Real.hasDerivAt_exp (-E / (θ_val + θ₀))).comp θ_val hquot
  rw [Function.comp_def] at hexp
  have hmul := hexp.const_mul β
  have hfun : (fun s ↦ β * Real.exp (-E / (s + θ₀))) = arrheniusFactor β E θ₀ := rfl
  rw [hfun, ← mul_assoc] at hmul
  exact hmul

/-- Continuity of `arrheniusFactor` on $[0, \infty)$ when $\theta_0 > 0$. -/
theorem continuousOn_arrheniusFactor (β E : ℝ) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    ContinuousOn (arrheniusFactor β E θ₀) {s : ℝ | 0 ≤ s} := by
  intro s hs
  have hs' : 0 ≤ s := hs
  exact (hasDerivAt_arrheniusFactor β E
    (by linarith)).continuousAt.continuousWithinAt

/-- Uniform upper bound $-E / (\theta + \theta_0) \le |E| / \theta_0$ for $\theta_0 > 0$,
$\theta \ge 0$, and arbitrary real $E$. -/
lemma neg_div_le_abs_div (E : ℝ) {θ₀ θ_val : ℝ} (hθ₀ : 0 < θ₀) (hθ : 0 ≤ θ_val) :
    -E / (θ_val + θ₀) ≤ |E| / θ₀ := by
  have hden : 0 < θ_val + θ₀ := by linarith
  calc
    -E / (θ_val + θ₀) ≤ |E| / (θ_val + θ₀) :=
      div_le_div_of_nonneg_right (neg_le_abs E) hden.le
    _ ≤ |E| / θ₀ :=
      div_le_div_of_nonneg_left (abs_nonneg E) hθ₀ (by linarith)

/-- Nonnegativity of `arrheniusFactor` when $\beta \ge 0$. -/
lemma arrheniusFactor_nonneg {β : ℝ} (hβ : 0 ≤ β) (E θ₀ θ_val : ℝ) :
    0 ≤ arrheniusFactor β E θ₀ θ_val :=
  mul_nonneg hβ (Real.exp_pos _).le

/-- Strict positivity of `arrheniusFactor` when $\beta > 0$. -/
lemma arrheniusFactor_pos {β : ℝ} (hβ : 0 < β) (E θ₀ θ_val : ℝ) :
    0 < arrheniusFactor β E θ₀ θ_val :=
  mul_pos hβ (Real.exp_pos _)

/-- Uniform upper bound $\psi(\theta) \le \beta \exp(|E| / \theta_0)$ for $\theta_0 > 0$,
$\beta \ge 0$, $\theta \ge 0$, and arbitrary $E \in \mathbb{R}$. -/
theorem arrheniusFactor_le_mul_exp_abs {β : ℝ} (hβ : 0 ≤ β) (E : ℝ) {θ₀ θ_val : ℝ}
    (hθ₀ : 0 < θ₀) (hθ : 0 ≤ θ_val) :
    arrheniusFactor β E θ₀ θ_val ≤ β * Real.exp (|E| / θ₀) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_div_le_abs_div E hθ₀ hθ)) hβ

/-- When $E \ge 0$, $\theta_0 > 0$, $\beta \ge 0$, and $\theta \ge 0$, `arrheniusFactor` is
bounded above by $\beta$. -/
lemma arrheniusFactor_le_of_nonneg {β E : ℝ} (hβ : 0 ≤ β) (hE : 0 ≤ E) {θ₀ θ_val : ℝ}
    (hθ₀ : 0 < θ₀) (hθ : 0 ≤ θ_val) :
    arrheniusFactor β E θ₀ θ_val ≤ β := by
  rw [arrheniusFactor]
  have hexp : Real.exp (-E / (θ_val + θ₀)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hE) (by linarith))
  calc
    β * Real.exp (-E / (θ_val + θ₀)) ≤ β * 1 := mul_le_mul_of_nonneg_left hexp hβ
    _ = β := mul_one β

/-- Nonnegativity of `dimlessReactionRate` for $\beta \ge 0$ and $\eta \le 1$. -/
lemma dimlessReactionRate_nonneg {β η_val : ℝ} (hβ : 0 ≤ β) (hη : η_val ≤ 1)
    (E θ₀ θ_val : ℝ) :
    0 ≤ dimlessReactionRate β E θ₀ θ_val η_val := by
  rw [dimlessReactionRate_eq_arrheniusFactor_mul]
  exact mul_nonneg (arrheniusFactor_nonneg hβ E θ₀ θ_val) (sub_nonneg.mpr hη)

/-! ### Nondimensionalization Algebraic Identities -/

/-- Exact rescaling identity for the Arrhenius exponent under
$T = T_{\mathrm{res}} + \Delta T^\star \theta$. -/
theorem arrhenius_exponent_rescale (E_r R T_res ΔT_star θ_val : ℝ) (hΔT : ΔT_star ≠ 0) :
    -E_r / (R * (T_res + ΔT_star * θ_val)) =
      -dimlessActivationEnergy E_r R ΔT_star /
        (θ_val + dimlessReservoirTemp T_res ΔT_star) := by
  have hshift : T_res + ΔT_star * θ_val = ΔT_star * (θ_val + T_res / ΔT_star) := by
    field_simp
    ring
  rw [dimlessActivationEnergy, dimlessReservoirTemp, hshift, neg_div, neg_div, div_div,
    ← mul_assoc]

/-- Ratio of ideal-gas molar density at $T_{\mathrm{res}} + \Delta T^\star \theta$ to its
reservoir value $P / (T_{\mathrm{res}} R)$ equals `dimlessGasDensity`. -/
theorem idealGasDensity_ratio_eq_dimlessGasDensity (P R T_res ΔT_star θ_val : ℝ)
    (hP : P ≠ 0) (hR : R ≠ 0) (hΔT : ΔT_star ≠ 0) :
    idealGasDensity P R (T_res + ΔT_star * θ_val) / idealGasDensity P R T_res =
      dimlessGasDensity (dimlessReservoirTemp T_res ΔT_star) θ_val := by
  simp only [idealGasDensity, dimlessGasDensity, dimlessReservoirTemp]
  by_cases hTres : T_res = 0
  · subst hTres; simp
  have hshift : T_res + ΔT_star * θ_val = ΔT_star * (θ_val + T_res / ΔT_star) := by
    field_simp; ring
  rw [hshift]
  by_cases hden : θ_val + T_res / ΔT_star = 0
  · rw [hden]; simp
  · field_simp

/-- Exact rescaling identity connecting dimensional `arrheniusRate` and dimensionless
`dimlessReactionRate` under $T = T_{\mathrm{res}} + \Delta T^\star \theta$ and
$\rho_f = \rho_f^\star (1 - \eta)$. -/
theorem arrheniusRate_rescale (k_p E_r R T_res ΔT_star ρ_f_star t_star θ_val η_val : ℝ)
    (hΔT : ΔT_star ≠ 0) (ht : t_star ≠ 0) :
    arrheniusRate k_p E_r R (T_res + ΔT_star * θ_val) (ρ_f_star * (1 - η_val)) =
      (ρ_f_star / t_star) *
        dimlessReactionRate (k_p * t_star) (dimlessActivationEnergy E_r R ΔT_star)
          (dimlessReservoirTemp T_res ΔT_star) θ_val η_val := by
  rw [arrheniusRate, dimlessReactionRate, arrhenius_exponent_rescale _ _ _ _ _ hΔT]
  field_simp

/-- Exact rescaling identity expressing dimensional convective enthalpy flux in terms of
`unitConvectiveFlux`. -/
theorem convectiveEnthalpy_rescale (C_g P R u_vel T_res ΔT_star θ_val : ℝ)
    (hTres : T_res ≠ 0) (hΔT : ΔT_star ≠ 0) :
    C_g * idealGasDensity P R (T_res + ΔT_star * θ_val) * u_vel *
        (T_res + ΔT_star * θ_val - T_res) =
      (C_g * idealGasDensity P R T_res * u_vel * ΔT_star) *
        unitConvectiveFlux (dimlessReservoirTemp T_res ΔT_star) θ_val := by
  simp only [idealGasDensity, unitConvectiveFlux, dimlessGasDensity, dimlessReservoirTemp,
    add_sub_cancel_left]
  by_cases hR : R = 0
  · subst hR; simp
  have hshift : T_res + ΔT_star * θ_val = ΔT_star * (θ_val + T_res / ΔT_star) := by
    field_simp; ring
  rw [hshift]
  by_cases hden : θ_val + T_res / ΔT_star = 0
  · rw [hden]; simp
  · field_simp

/-! ### Dimensionless PDE System and Continuous Complementarity Formulation -/

/-- Pointwise residual of the dimensionless heat equation:
$\partial_t \theta + \partial_x F(\theta) - P_{e_T}^{-1} \partial_{xx} \theta -
\Phi(\theta, \eta)$. -/
noncomputable def thermalPDEResidual (u P_e_T β E θ₀ : ℝ) (θ η : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  partialT θ x t + partialX (fun x' t' ↦ convectiveFlux u θ₀ (θ x' t')) x t -
    (1 / P_e_T) * partialXX θ x t - dimlessReactionRate β E θ₀ (θ x t) (η x t)

/-- Unfolding identity for `thermalPDEResidual`. -/
lemma thermalPDEResidual_def (u P_e_T β E θ₀ : ℝ) (θ η : ℝ → ℝ → ℝ) (x t : ℝ) :
    thermalPDEResidual u P_e_T β E θ₀ θ η x t =
      partialT θ x t + partialX (fun x' t' ↦ convectiveFlux u θ₀ (θ x' t')) x t -
        (1 / P_e_T) * partialXX θ x t - dimlessReactionRate β E θ₀ (θ x t) (η x t) := rfl

/-- Equivalence $\partial_x (u \rho(\theta) \theta) = u \partial_x (\rho(\theta) \theta)$ for the
spatial derivative of `convectiveFlux`. -/
@[simp]
lemma partialX_convectiveFlux_eq (u θ₀ : ℝ) (θ : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialX (fun x' t' ↦ convectiveFlux u θ₀ (θ x' t')) x t =
      u * partialX (fun x' t' ↦ unitConvectiveFlux θ₀ (θ x' t')) x t := by
  simp [convectiveFlux]

/-- Chain-rule formula for $\partial_x (\rho(\theta) \theta)$ when $\theta(x, t) + \theta_0 \ne 0$
and $x' \mapsto \theta(x', t)$ is differentiable at $x$. -/
lemma partialX_unitConvectiveFlux_comp {θ₀ : ℝ} {θ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hpos : θ x t + θ₀ ≠ 0) (hdiff : DifferentiableAt ℝ (fun x' ↦ θ x' t) x) :
    partialX (fun x' t' ↦ unitConvectiveFlux θ₀ (θ x' t')) x t =
      (θ₀ ^ 2 / (θ x t + θ₀) ^ 2) * partialX θ x t := by
  have hc : HasDerivAt (unitConvectiveFlux θ₀ ∘ fun x' ↦ θ x' t)
      ((θ₀ ^ 2 / (θ x t + θ₀) ^ 2) * partialX θ x t) x :=
    (hasDerivAt_unitConvectiveFlux hpos).comp x hdiff.hasDerivAt
  rw [Function.comp_def] at hc
  exact hc.deriv

/-- Pointwise residual of the dimensionless fuel conversion ODE:
$\partial_t \eta - \Phi(\theta, \eta)$. -/
noncomputable def fuelPDEResidual (β E θ₀ : ℝ) (θ η : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  partialT η x t - dimlessReactionRate β E θ₀ (θ x t) (η x t)

/-- Unfolding identity for `fuelPDEResidual`. -/
lemma fuelPDEResidual_def (β E θ₀ : ℝ) (θ η : ℝ → ℝ → ℝ) (x t : ℝ) :
    fuelPDEResidual β E θ₀ θ η x t =
      partialT η x t - dimlessReactionRate β E θ₀ (θ x t) (η x t) := rfl

/-- Pointwise classical solution predicate on $\Omega \subseteq \mathbb{R} \times \mathbb{R}$ for
the dimensionless in-situ combustion PDE system with thermal Péclet number $P_{e_T} \ne 0$,
positivity guard $\theta(x, t) + \theta_0 > 0$, and differentiability of all differentiated
quantities. -/
def IsDimensionlessCombustionSolOn (Ω : Set (ℝ × ℝ))
    (u P_e_T β E θ₀ : ℝ) (θ η : ℝ → ℝ → ℝ) : Prop :=
  P_e_T ≠ 0 ∧ ∀ p ∈ Ω,
    0 < θ p.1 p.2 + θ₀ ∧
    DifferentiableAt ℝ (fun t' ↦ θ p.1 t') p.2 ∧
    DifferentiableAt ℝ (fun x' ↦ θ x' p.2) p.1 ∧
    DifferentiableAt ℝ (fun x' ↦ partialX θ x' p.2) p.1 ∧
    DifferentiableAt ℝ (fun x' ↦ unitConvectiveFlux θ₀ (θ x' p.2)) p.1 ∧
    DifferentiableAt ℝ (fun t' ↦ η p.1 t') p.2 ∧
    thermalPDEResidual u P_e_T β E θ₀ θ η p.1 p.2 = 0 ∧
    fuelPDEResidual β E θ₀ θ η p.1 p.2 = 0

/-- Unfolding equivalence for `IsDimensionlessCombustionSolOn`. -/
lemma isDimensionlessCombustionSolOn_def (Ω : Set (ℝ × ℝ))
    (u P_e_T β E θ₀ : ℝ) (θ η : ℝ → ℝ → ℝ) :
    IsDimensionlessCombustionSolOn Ω u P_e_T β E θ₀ θ η ↔
      P_e_T ≠ 0 ∧ ∀ p ∈ Ω,
        0 < θ p.1 p.2 + θ₀ ∧
        DifferentiableAt ℝ (fun t' ↦ θ p.1 t') p.2 ∧
        DifferentiableAt ℝ (fun x' ↦ θ x' p.2) p.1 ∧
        DifferentiableAt ℝ (fun x' ↦ partialX θ x' p.2) p.1 ∧
        DifferentiableAt ℝ (fun x' ↦ unitConvectiveFlux θ₀ (θ x' p.2)) p.1 ∧
        DifferentiableAt ℝ (fun t' ↦ η p.1 t') p.2 ∧
        thermalPDEResidual u P_e_T β E θ₀ θ η p.1 p.2 = 0 ∧
        fuelPDEResidual β E θ₀ θ η p.1 p.2 = 0 := Iff.rfl

/-- Reservoir initial condition $\theta(x, 0) = 0$ and $\eta(x, 0) = 0$ for all $x \ge 0$. -/
def IsReservoirInitialCond (θ η : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ≥ 0, θ x 0 = 0 ∧ η x 0 = 0

/-- Unfolding equivalence for `IsReservoirInitialCond`. -/
lemma isReservoirInitialCond_def (θ η : ℝ → ℝ → ℝ) :
    IsReservoirInitialCond θ η ↔ ∀ x ≥ 0, θ x 0 = 0 ∧ η x 0 = 0 := Iff.rfl

/-- Left injection Dirichlet boundary condition $\theta(x_0, t) = 0$ and $\eta(x_0, t) = 1$ for
all $t \ge 0$. -/
def IsDirichletLeftCond (x₀ : ℝ) (θ η : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, θ x₀ t = 0 ∧ η x₀ t = 1

/-- Unfolding equivalence for `IsDirichletLeftCond`. -/
lemma isDirichletLeftCond_def (x₀ : ℝ) (θ η : ℝ → ℝ → ℝ) :
    IsDirichletLeftCond x₀ θ η ↔ ∀ t ≥ 0, θ x₀ t = 0 ∧ η x₀ t = 1 := Iff.rfl

/-- Time-stationarity of boundary values at $x_0$ under `IsDirichletLeftCond`. -/
lemma IsDirichletLeftCond.eq_at_times {x₀ : ℝ} {θ η : ℝ → ℝ → ℝ}
    (hbc : IsDirichletLeftCond x₀ θ η) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    θ x₀ t₁ = θ x₀ t₂ ∧ η x₀ t₁ = η x₀ t₂ :=
  ⟨(hbc t₁ ht₁).1.trans (hbc t₂ ht₂).1.symm, (hbc t₁ ht₁).2.trans (hbc t₂ ht₂).2.symm⟩

/-- Homogeneous right Neumann boundary condition $\partial_x \theta(x_M, t) = 0$ and
$\partial_x \eta(x_M, t) = 0$ for all $t \ge 0$, with spatial differentiability guards at $x_M$. -/
def IsNeumannRightCond (x_M : ℝ) (θ η : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ≥ 0,
    DifferentiableAt ℝ (fun x' ↦ θ x' t) x_M ∧
    DifferentiableAt ℝ (fun x' ↦ η x' t) x_M ∧
    partialX θ x_M t = 0 ∧
    partialX η x_M t = 0

/-- Unfolding equivalence for `IsNeumannRightCond`. -/
lemma isNeumannRightCond_def (x_M : ℝ) (θ η : ℝ → ℝ → ℝ) :
    IsNeumannRightCond x_M θ η ↔
      ∀ t ≥ 0,
        DifferentiableAt ℝ (fun x' ↦ θ x' t) x_M ∧
        DifferentiableAt ℝ (fun x' ↦ η x' t) x_M ∧
        partialX θ x_M t = 0 ∧
        partialX η x_M t = 0 := Iff.rfl

/-- Under `IsNeumannRightCond`, the spatial derivative of `convectiveFlux` also vanishes at the
right boundary $x_M$ whenever $\theta(x_M, t) + \theta_0 \ne 0$. -/
lemma IsNeumannRightCond.partialX_convectiveFlux_eq_zero {x_M : ℝ} {θ η : ℝ → ℝ → ℝ}
    (hbc : IsNeumannRightCond x_M θ η) (u θ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hpos : θ x_M t + θ₀ ≠ 0) :
    partialX (fun x' t' ↦ convectiveFlux u θ₀ (θ x' t')) x_M t = 0 := by
  obtain ⟨hdθ, -, hθx, -⟩ := hbc t ht
  rw [partialX_convectiveFlux_eq, partialX_unitConvectiveFlux_comp hpos hdθ, hθx,
    mul_zero, mul_zero]

/-- Pointwise solution predicate on $\Omega \subseteq \mathbb{R} \times \mathbb{R}$ for the
continuous mixed complementarity formulation of the dimensionless in-situ combustion equations:
$\theta \ge 0$, thermal residual $\ge 0$, complementarity $\theta \cdot \text{residual} = 0$, and
exact fuel conversion equation $\partial_t \eta - \Phi(\theta, \eta) = 0$. -/
def IsContinuousComplementaritySolOn (Ω : Set (ℝ × ℝ))
    (u P_e_T β E θ₀ : ℝ) (θ η : ℝ → ℝ → ℝ) : Prop :=
  P_e_T ≠ 0 ∧ ∀ p ∈ Ω,
    0 < θ p.1 p.2 + θ₀ ∧
    DifferentiableAt ℝ (fun t' ↦ θ p.1 t') p.2 ∧
    DifferentiableAt ℝ (fun x' ↦ θ x' p.2) p.1 ∧
    DifferentiableAt ℝ (fun x' ↦ partialX θ x' p.2) p.1 ∧
    DifferentiableAt ℝ (fun x' ↦ unitConvectiveFlux θ₀ (θ x' p.2)) p.1 ∧
    DifferentiableAt ℝ (fun t' ↦ η p.1 t') p.2 ∧
    0 ≤ θ p.1 p.2 ∧
    0 ≤ thermalPDEResidual u P_e_T β E θ₀ θ η p.1 p.2 ∧
    θ p.1 p.2 * thermalPDEResidual u P_e_T β E θ₀ θ η p.1 p.2 = 0 ∧
    fuelPDEResidual β E θ₀ θ η p.1 p.2 = 0

/-- Unfolding equivalence for `IsContinuousComplementaritySolOn`. -/
lemma isContinuousComplementaritySolOn_def (Ω : Set (ℝ × ℝ))
    (u P_e_T β E θ₀ : ℝ) (θ η : ℝ → ℝ → ℝ) :
    IsContinuousComplementaritySolOn Ω u P_e_T β E θ₀ θ η ↔
      P_e_T ≠ 0 ∧ ∀ p ∈ Ω,
        0 < θ p.1 p.2 + θ₀ ∧
        DifferentiableAt ℝ (fun t' ↦ θ p.1 t') p.2 ∧
        DifferentiableAt ℝ (fun x' ↦ θ x' p.2) p.1 ∧
        DifferentiableAt ℝ (fun x' ↦ partialX θ x' p.2) p.1 ∧
        DifferentiableAt ℝ (fun x' ↦ unitConvectiveFlux θ₀ (θ x' p.2)) p.1 ∧
        DifferentiableAt ℝ (fun t' ↦ η p.1 t') p.2 ∧
        0 ≤ θ p.1 p.2 ∧
        0 ≤ thermalPDEResidual u P_e_T β E θ₀ θ η p.1 p.2 ∧
        θ p.1 p.2 * thermalPDEResidual u P_e_T β E θ₀ θ η p.1 p.2 = 0 ∧
        fuelPDEResidual β E θ₀ θ η p.1 p.2 = 0 := Iff.rfl

/-- Every classical solution of `IsDimensionlessCombustionSolOn` with nonnegative dimensionless
temperature $\theta \ge 0$ on $\Omega$ satisfies `IsContinuousComplementaritySolOn`. -/
theorem IsDimensionlessCombustionSolOn.isContinuousComplementaritySolOn
    {Ω : Set (ℝ × ℝ)} {u P_e_T β E θ₀ : ℝ} {θ η : ℝ → ℝ → ℝ}
    (hsol : IsDimensionlessCombustionSolOn Ω u P_e_T β E θ₀ θ η)
    (hθ : ∀ p ∈ Ω, 0 ≤ θ p.1 p.2) :
    IsContinuousComplementaritySolOn Ω u P_e_T β E θ₀ θ η := by
  refine ⟨hsol.1, fun p hp ↦ ?_⟩
  obtain ⟨hpos, hdt, hdx, hdxx, hdf, hdη, hth, hfu⟩ := hsol.2 p hp
  refine ⟨hpos, hdt, hdx, hdxx, hdf, hdη, hθ p hp, ?_, ?_, hfu⟩
  · rw [hth]
  · rw [hth, mul_zero]

/-- At any point $p \in \Omega$ where $\theta(p.1, p.2) > 0$, a continuous complementarity
solution satisfies both exact dimensionless PDE equations (`thermalPDEResidual = 0` and
`fuelPDEResidual = 0`). -/
theorem IsContinuousComplementaritySolOn.pde_eq_zero_of_pos
    {Ω : Set (ℝ × ℝ)} {u P_e_T β E θ₀ : ℝ} {θ η : ℝ → ℝ → ℝ}
    (hcomp : IsContinuousComplementaritySolOn Ω u P_e_T β E θ₀ θ η)
    {p : ℝ × ℝ} (hp : p ∈ Ω) (hθpos : 0 < θ p.1 p.2) :
    thermalPDEResidual u P_e_T β E θ₀ θ η p.1 p.2 = 0 ∧
      fuelPDEResidual β E θ₀ θ η p.1 p.2 = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, hcompl, hfu⟩ := hcomp.2 p hp
  exact ⟨(mul_eq_zero.mp hcompl).resolve_left hθpos.ne', hfu⟩

/-- Restricting a continuous complementarity solution to its heated active zone
$\{p \in \Omega \mid 0 < \theta(p.1, p.2)\}$ yields an exact solution of
`IsDimensionlessCombustionSolOn`. -/
theorem IsContinuousComplementaritySolOn.isDimensionlessCombustionSolOn_activeZone
    {Ω : Set (ℝ × ℝ)} {u P_e_T β E θ₀ : ℝ} {θ η : ℝ → ℝ → ℝ}
    (hcomp : IsContinuousComplementaritySolOn Ω u P_e_T β E θ₀ θ η) :
    IsDimensionlessCombustionSolOn {p ∈ Ω | 0 < θ p.1 p.2} u P_e_T β E θ₀ θ η := by
  refine ⟨hcomp.1, fun p ⟨hp, hθpos⟩ ↦ ?_⟩
  obtain ⟨hpos, hdt, hdx, hdxx, hdf, hdη, -, -, hcompl, hfu⟩ := hcomp.2 p hp
  exact ⟨hpos, hdt, hdx, hdxx, hdf, hdη,
    (mul_eq_zero.mp hcompl).resolve_left hθpos.ne', hfu⟩

/-- Non-constant parabolic smooth solution $\theta(x, t) = x^2 + (2 / P_{e_T}) t$, $\eta(x, t) = 1$
in the fully burned region ($u = 0$, $P_{e_T} > 0$, $\theta_0 > 0$) on the first quadrant
$\{p \mid 0 \le p.1 \land 0 \le p.2\}$, simultaneously inhabiting `IsDimensionlessCombustionSolOn`
and `IsContinuousComplementaritySolOn`. -/
theorem isDimensionlessCombustionSolOn_parabolic_burned
    (P_e_T β E θ₀ : ℝ) (hPe : 0 < P_e_T) (hθ₀ : 0 < θ₀) :
    let θ : ℝ → ℝ → ℝ := fun x t ↦ x ^ 2 + (2 / P_e_T) * t
    let η : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    IsDimensionlessCombustionSolOn {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} 0 P_e_T β E θ₀ θ η ∧
      IsContinuousComplementaritySolOn {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} 0 P_e_T β E θ₀ θ η := by
  intro θ η
  have hθnonneg : ∀ p ∈ ({p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} : Set (ℝ × ℝ)), 0 ≤ θ p.1 p.2 := by
    intro p ⟨_, ht⟩
    exact add_nonneg (sq_nonneg p.1) (mul_nonneg (div_nonneg (by norm_num) hPe.le) ht)
  have hpx : ∀ x t : ℝ, partialX θ x t = 2 * x := by
    intro x t
    have hd : HasDerivAt (fun x' : ℝ ↦ θ x' t) (2 * x ^ (2 - 1) + 0) x :=
      (hasDerivAt_pow 2 x).add (hasDerivAt_const x ((2 / P_e_T) * t))
    rw [partialX, hd.deriv]
    ring
  have hsol : IsDimensionlessCombustionSolOn {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}
      0 P_e_T β E θ₀ θ η := by
    refine ⟨hPe.ne', fun p hp ↦ ?_⟩
    have hθ0 : 0 ≤ θ p.1 p.2 := hθnonneg p hp
    have hpos : 0 < θ p.1 p.2 + θ₀ := by linarith
    have hdt : HasDerivAt (fun t' : ℝ ↦ θ p.1 t') (0 + (2 / P_e_T) * 1) p.2 :=
      (hasDerivAt_const p.2 (p.1 ^ 2)).add ((hasDerivAt_id p.2).const_mul (2 / P_e_T))
    have hdx : DifferentiableAt ℝ (fun x' : ℝ ↦ θ x' p.2) p.1 :=
      (differentiableAt_pow 2).add (differentiableAt_const _)
    have hdxx_has : HasDerivAt (fun x' : ℝ ↦ partialX θ x' p.2) (2 * 1) p.1 := by
      have hfun : (fun x' : ℝ ↦ partialX θ x' p.2) = fun x' : ℝ ↦ 2 * x' := by
        ext x'; exact hpx x' p.2
      rw [hfun]
      exact (hasDerivAt_id p.1).const_mul (2 : ℝ)
    have hdf : DifferentiableAt ℝ (fun x' : ℝ ↦ unitConvectiveFlux θ₀ (θ x' p.2)) p.1 := by
      have hc := (differentiableAt_unitConvectiveFlux hpos.ne').comp p.1 hdx
      rwa [Function.comp_def] at hc
    refine ⟨hpos, hdt.differentiableAt, hdx, hdxx_has.differentiableAt, hdf,
      differentiableAt_const _, ?_, ?_⟩
    · have hpt : partialT θ p.1 p.2 = 2 / P_e_T := by
        rw [partialT, hdt.deriv]
        ring
      have hpxx : partialXX θ p.1 p.2 = 2 := by
        rw [partialXX, hdxx_has.deriv]
        ring
      rw [thermalPDEResidual, hpt, hpxx]
      simp [η]
      ring
    · simp [fuelPDEResidual, η]
  exact ⟨hsol, hsol.isContinuousComplementaritySolOn hθnonneg⟩

/-- Exact chain-rule nondimensionalization equivalence: under the affine rescaling
$T(x, t) = T_{\mathrm{res}} + \Delta T^\star \theta(x / x^\star, t / t^\star)$,
$\rho_f(x, t) = \rho_f^\star (1 - \eta(x / x^\star, t / t^\star))$, and
$\rho(x, t) = P / (T(x, t) R)$ with positive scale parameters, $Q_r \rho_f^\star =
C_m \Delta T^\star$, and $\mu_f = 1$, $(T, \rho_f, \rho)$ solves `IsDimensionalCombustionSolOn`
on the rescaled domain if and only if $(\theta, \eta)$ solves `IsDimensionlessCombustionSolOn` on
$\Omega$ with the corresponding dimensionless parameters. -/
theorem isDimensionalCombustionSolOn_iff_dimensionless
    (Ω : Set (ℝ × ℝ))
    (C_m C_g u_vel T_res lam Q_r μ_f k_p E_r R P x_star t_star ΔT_star ρ_f_star : ℝ)
    (θ η : ℝ → ℝ → ℝ)
    (hx : 0 < x_star) (ht : 0 < t_star) (hΔT : 0 < ΔT_star)
    (hCm : 0 < C_m) (hlam : 0 < lam) (hR : 0 < R) (hTres : 0 < T_res)
    (hcal : Q_r * ρ_f_star = C_m * ΔT_star) (hμ : μ_f = 1) :
    let T : ℝ → ℝ → ℝ := fun x t ↦ T_res + ΔT_star * θ (x / x_star) (t / t_star)
    let ρ_f : ℝ → ℝ → ℝ := fun x t ↦ ρ_f_star * (1 - η (x / x_star) (t / t_star))
    let ρ : ℝ → ℝ → ℝ := fun x t ↦ idealGasDensity P R (T x t)
    IsDimensionalCombustionSolOn
      {p : ℝ × ℝ | (p.1 / x_star, p.2 / t_star) ∈ Ω}
      C_m C_g u_vel T_res lam Q_r μ_f k_p E_r R P T ρ_f ρ ↔
    IsDimensionlessCombustionSolOn Ω
      ((C_g * idealGasDensity P R T_res / C_m) * dimlessWaveVelocity u_vel t_star x_star)
      (C_m * x_star ^ 2 / (lam * t_star))
      (k_p * t_star)
      (dimlessActivationEnergy E_r R ΔT_star)
      (dimlessReservoirTemp T_res ΔT_star)
      θ η := by
  intro T ρ_f ρ
  have hx0 : x_star ≠ 0 := hx.ne'
  have ht0 : t_star ≠ 0 := ht.ne'
  have hΔT0 : ΔT_star ≠ 0 := hΔT.ne'
  have hCm0 : C_m ≠ 0 := hCm.ne'
  have hlam0 : lam ≠ 0 := hlam.ne'
  have hR0 : R ≠ 0 := hR.ne'
  have hTres0 : T_res ≠ 0 := hTres.ne'
  have hPe0 : C_m * x_star ^ 2 / (lam * t_star) ≠ 0 := by positivity
  have hS0 : C_m * ΔT_star / t_star ≠ 0 := by positivity
  have hρf0 : ρ_f_star ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcal
    linarith [mul_pos hCm hΔT]
  let θ₀ := dimlessReservoirTemp T_res ΔT_star
  let E := dimlessActivationEnergy E_r R ΔT_star
  let β := k_p * t_star
  let P_e_T := C_m * x_star ^ 2 / (lam * t_star)
  let u_dim := (C_g * idealGasDensity P R T_res / C_m) * dimlessWaveVelocity u_vel t_star x_star
  have hρf_eq : ρ_f = fun x t ↦ ρ_f_star + (-ρ_f_star) * η (x / x_star) (t / t_star) := by
    ext x t; simp [ρ_f]; ring
  have hflux_fun : ∀ x' t' : ℝ,
      C_g * ρ x' t' * u_vel * (T x' t' - T_res) =
        (0 : ℝ) + (C_g * idealGasDensity P R T_res * u_vel * ΔT_star) *
          unitConvectiveFlux θ₀ (θ (x' / x_star) (t' / t_star)) := by
    intro x' t'
    simpa [ρ, T, θ₀] using convectiveEnthalpy_rescale C_g P R u_vel T_res ΔT_star
      (θ (x' / x_star) (t' / t_star)) hTres0 hΔT0
  have hpoint : ∀ x t : ℝ,
      let xh := x / x_star
      let th := t / t_star
      (0 < T x t ∧
        DifferentiableAt ℝ (fun t' ↦ T x t') t ∧
        DifferentiableAt ℝ (fun x' ↦ T x' t) x ∧
        DifferentiableAt ℝ (fun x' ↦ partialX T x' t) x ∧
        DifferentiableAt ℝ (fun x' ↦ C_g * ρ x' t * u_vel * (T x' t - T_res)) x ∧
        DifferentiableAt ℝ (fun t' ↦ ρ_f x t') t ∧
        C_m * partialT T x t +
            partialX (fun x' t' ↦ C_g * ρ x' t' * u_vel * (T x' t' - T_res)) x t =
          lam * partialXX T x t + Q_r * arrheniusRate k_p E_r R (T x t) (ρ_f x t) ∧
        partialT ρ_f x t = -μ_f * arrheniusRate k_p E_r R (T x t) (ρ_f x t) ∧
        ρ x t = idealGasDensity P R (T x t)) ↔
      (0 < θ xh th + θ₀ ∧
        DifferentiableAt ℝ (fun t' ↦ θ xh t') th ∧
        DifferentiableAt ℝ (fun x' ↦ θ x' th) xh ∧
        DifferentiableAt ℝ (fun x' ↦ partialX θ x' th) xh ∧
        DifferentiableAt ℝ (fun x' ↦ unitConvectiveFlux θ₀ (θ x' th)) xh ∧
        DifferentiableAt ℝ (fun t' ↦ η xh t') th ∧
        thermalPDEResidual u_dim P_e_T β E θ₀ θ η xh th = 0 ∧
        fuelPDEResidual β E θ₀ θ η xh th = 0) := by
    intro x t xh th
    have hTpos_iff : 0 < T x t ↔ 0 < θ xh th + θ₀ := by
      have hshift : T x t = ΔT_star * (θ xh th + θ₀) := by
        simp only [T, θ₀, dimlessReservoirTemp, xh, th]
        field_simp; ring
      rw [hshift, mul_pos_iff_of_pos_left hΔT]
    have hdt_iff : DifferentiableAt ℝ (fun t' ↦ T x t') t ↔
        DifferentiableAt ℝ (fun τ ↦ θ xh τ) th :=
      differentiableAt_affine_div_iff hΔT0 ht0
    have hdx_iff : DifferentiableAt ℝ (fun x' ↦ T x' t) x ↔
        DifferentiableAt ℝ (fun ξ ↦ θ ξ th) xh :=
      differentiableAt_affine_div_iff (f := fun ξ ↦ θ ξ th) (a := T_res) hΔT0 hx0
    have hpx_eq : (fun x' ↦ partialX T x' t) =
        fun x' ↦ (0 : ℝ) + (ΔT_star / x_star) * (fun ξ ↦ partialX θ ξ th) (x' / x_star) := by
      ext x'
      simpa [T, th] using partialX_rescale T_res ΔT_star x_star t_star θ x' t
    have hdxx_iff : DifferentiableAt ℝ (fun x' ↦ partialX T x' t) x ↔
        DifferentiableAt ℝ (fun ξ ↦ partialX θ ξ th) xh := by
      rw [hpx_eq]
      exact differentiableAt_affine_div_iff (div_ne_zero hΔT0 hx0) hx0
    have hdη_iff : DifferentiableAt ℝ (fun t' ↦ ρ_f x t') t ↔
        DifferentiableAt ℝ (fun τ ↦ η xh τ) th := by
      have hρf_t : (fun t' ↦ ρ_f x t') =
          fun t' ↦ ρ_f_star + (-ρ_f_star) * (fun τ ↦ η xh τ) (t' / t_star) := by
        ext t'; simp [hρf_eq, xh]
      rw [hρf_t]
      exact differentiableAt_affine_div_iff (neg_ne_zero.mpr hρf0) ht0
    have hheat_iff :
        (C_m * partialT T x t +
            partialX (fun x' t' ↦ C_g * ρ x' t' * u_vel * (T x' t' - T_res)) x t =
          lam * partialXX T x t + Q_r * arrheniusRate k_p E_r R (T x t) (ρ_f x t)) ↔
        thermalPDEResidual u_dim P_e_T β E θ₀ θ η xh th = 0 := by
      have hpt : partialT T x t = (ΔT_star / t_star) * partialT θ xh th :=
        partialT_rescale T_res ΔT_star x_star t_star θ x t
      have hpxx : partialXX T x t = (ΔT_star / x_star ^ 2) * partialXX θ xh th :=
        partialXX_rescale T_res ΔT_star x_star t_star θ x t
      have hpflux : partialX (fun x' t' ↦ C_g * ρ x' t' * u_vel * (T x' t' - T_res)) x t =
          ((C_g * idealGasDensity P R T_res * u_vel * ΔT_star) / x_star) *
            partialX (fun ξ τ ↦ unitConvectiveFlux θ₀ (θ ξ τ)) xh th := by
        have hfg : (fun x' t' ↦ C_g * ρ x' t' * u_vel * (T x' t' - T_res)) =
            fun x' t' ↦ (0 : ℝ) + (C_g * idealGasDensity P R T_res * u_vel * ΔT_star) *
              unitConvectiveFlux θ₀ (θ (x' / x_star) (t' / t_star)) := by
          ext x' t'; exact hflux_fun x' t'
        rw [hfg]
        exact partialX_rescale 0 (C_g * idealGasDensity P R T_res * u_vel * ΔT_star)
          x_star t_star (fun ξ τ ↦ unitConvectiveFlux θ₀ (θ ξ τ)) x t
      have harr : Q_r * arrheniusRate k_p E_r R (T x t) (ρ_f x t) =
          (C_m * ΔT_star / t_star) * dimlessReactionRate β E θ₀ (θ xh th) (η xh th) := by
        dsimp only [T, ρ_f, xh, th, β, E, θ₀]
        rw [arrheniusRate_rescale k_p E_r R T_res ΔT_star ρ_f_star t_star _ _ hΔT0 ht0,
          ← mul_assoc, ← mul_div_assoc, hcal]
      have hdiff_eq :
          (C_m * partialT T x t +
              partialX (fun x' t' ↦ C_g * ρ x' t' * u_vel * (T x' t' - T_res)) x t) -
            (lam * partialXX T x t + Q_r * arrheniusRate k_p E_r R (T x t) (ρ_f x t)) =
          (C_m * ΔT_star / t_star) * thermalPDEResidual u_dim P_e_T β E θ₀ θ η xh th := by
        rw [hpt, hpflux, hpxx, harr, thermalPDEResidual, partialX_convectiveFlux_eq]
        dsimp only [u_dim, P_e_T, dimlessWaveVelocity]
        field_simp
        ring
      rw [← sub_eq_zero, hdiff_eq, mul_eq_zero]
      exact or_iff_right hS0
    have hfuel_iff :
        (partialT ρ_f x t = -μ_f * arrheniusRate k_p E_r R (T x t) (ρ_f x t)) ↔
        fuelPDEResidual β E θ₀ θ η xh th = 0 := by
      have hptη : partialT ρ_f x t = (-ρ_f_star / t_star) * partialT η xh th := by
        rw [hρf_eq]
        exact partialT_rescale ρ_f_star (-ρ_f_star) x_star t_star η x t
      have harrη : -μ_f * arrheniusRate k_p E_r R (T x t) (ρ_f x t) =
          (-ρ_f_star / t_star) * dimlessReactionRate β E θ₀ (θ xh th) (η xh th) := by
        dsimp only [T, ρ_f, xh, th, β, E, θ₀]
        rw [hμ, arrheniusRate_rescale k_p E_r R T_res ΔT_star ρ_f_star t_star _ _ hΔT0 ht0]
        ring
      have hscale0 : -ρ_f_star / t_star ≠ 0 := div_ne_zero (neg_ne_zero.mpr hρf0) ht0
      rw [hptη, harrη, ← sub_eq_zero, ← mul_sub, mul_eq_zero, fuelPDEResidual]
      exact or_iff_right hscale0
    constructor
    · rintro ⟨hTpos, hdt, hdx, hdxx, -, hdη, hheat, hfuel, -⟩
      have hpos' : 0 < θ xh th + θ₀ := hTpos_iff.mp hTpos
      have hdx' : DifferentiableAt ℝ (fun ξ ↦ θ ξ th) xh := hdx_iff.mp hdx
      have hdf' : DifferentiableAt ℝ (fun ξ ↦ unitConvectiveFlux θ₀ (θ ξ th)) xh := by
        have hc := (differentiableAt_unitConvectiveFlux hpos'.ne').comp xh hdx'
        rwa [Function.comp_def] at hc
      exact ⟨hpos', hdt_iff.mp hdt, hdx', hdxx_iff.mp hdxx, hdf',
        hdη_iff.mp hdη, hheat_iff.mp hheat, hfuel_iff.mp hfuel⟩
    · rintro ⟨hpos', hdt', hdx', hdxx', hdf', hdη', hheat', hfuel'⟩
      have hdf_dim : DifferentiableAt ℝ
          (fun x' ↦ C_g * ρ x' t * u_vel * (T x' t - T_res)) x := by
        have hfx : (fun x' ↦ C_g * ρ x' t * u_vel * (T x' t - T_res)) =
            fun x' ↦ (0 : ℝ) + (C_g * idealGasDensity P R T_res * u_vel * ΔT_star) *
              (fun ξ ↦ unitConvectiveFlux θ₀ (θ ξ th)) (x' / x_star) := by
          ext x'; exact hflux_fun x' t
        rw [hfx]
        have hdiv : DifferentiableAt ℝ (fun x' : ℝ ↦ x' / x_star) x :=
          differentiableAt_id.div_const x_star
        have hc : DifferentiableAt ℝ
            ((fun ξ ↦ unitConvectiveFlux θ₀ (θ ξ th)) ∘ fun x' : ℝ ↦ x' / x_star) x :=
          hdf'.comp x hdiv
        rw [Function.comp_def] at hc
        exact (hc.const_mul _).const_add 0
      exact ⟨hTpos_iff.mpr hpos', hdt_iff.mpr hdt', hdx_iff.mpr hdx', hdxx_iff.mpr hdxx',
        hdf_dim, hdη_iff.mpr hdη', hheat_iff.mpr hheat', hfuel_iff.mpr hfuel', rfl⟩
  constructor
  · intro hdim
    refine ⟨hPe0, fun q hq ↦ ?_⟩
    have hp_mem : (x_star * q.1, t_star * q.2) ∈
        ({p : ℝ × ℝ | (p.1 / x_star, p.2 / t_star) ∈ Ω} : Set (ℝ × ℝ)) := by
      simp only [Set.mem_ofPred_eq, mul_div_cancel_left₀ _ hx0, mul_div_cancel_left₀ _ ht0]
      exact hq
    have hq_dim := (hpoint (x_star * q.1) (t_star * q.2)).mp (hdim.2 _ hp_mem)
    simpa only [mul_div_cancel_left₀ _ hx0, mul_div_cancel_left₀ _ ht0] using hq_dim
  · intro hdimless
    refine ⟨hR0, fun p hp ↦ ?_⟩
    exact (hpoint p.1 p.2).mpr (hdimless.2 (p.1 / x_star, p.2 / t_star) hp)

/-- Exact instantiation of `isDimensionalCombustionSolOn_iff_dimensionless` on all eleven
dimensional constants of Table 1 ($T_{\mathrm{res}} = 273$, $C_m = 2 \times 10^6$, $C_g = 27.42$,
$\lambda = 0.87$, $Q_r = 4 \times 10^5$, $u_{\mathrm{inj}} = 0.0023$, $E_r = 58000$, $k_p = 500$,
$R = 8.314$, $P = 101325$, $\rho_f^{\mathrm{res}} = 372$, with $\mu_f = 1$) and the Section 4
reference scales ($x^\star = 9.1 \times 10^4$, $t^\star = 1.48 \times 10^8$,
$\Delta T^\star = 74.4$), verifying the exact adiabatic temperature-rise balance
$Q_r \rho_f^{\mathrm{res}} = C_m \Delta T^\star$. -/
theorem isDimensionalCombustionSolOn_table1_iff_dimensionless
    (Ω : Set (ℝ × ℝ)) (θ η : ℝ → ℝ → ℝ) :
    (4e5 : ℝ) * 372 = 2e6 * 74.4 ∧
    (let T : ℝ → ℝ → ℝ := fun x t ↦ 273 + 74.4 * θ (x / 9.1e4) (t / 1.48e8)
     let ρ_f : ℝ → ℝ → ℝ := fun x t ↦ 372 * (1 - η (x / 9.1e4) (t / 1.48e8))
     let ρ : ℝ → ℝ → ℝ := fun x t ↦ idealGasDensity 101325 8.314 (T x t)
     IsDimensionalCombustionSolOn
       {p : ℝ × ℝ | (p.1 / 9.1e4, p.2 / 1.48e8) ∈ Ω}
       2e6 27.42 0.0023 273 0.87 4e5 1 500 58000 8.314 101325 T ρ_f ρ ↔
     IsDimensionlessCombustionSolOn Ω
       ((27.42 * idealGasDensity 101325 8.314 273 / 2e6) *
         dimlessWaveVelocity 0.0023 1.48e8 9.1e4)
       (2e6 * (9.1e4 : ℝ) ^ 2 / (0.87 * 1.48e8))
       (500 * 1.48e8)
       (dimlessActivationEnergy 58000 8.314 74.4)
       (dimlessReservoirTemp 273 74.4)
       θ η) := by
  refine ⟨by norm_num, ?_⟩
  exact isDimensionalCombustionSolOn_iff_dimensionless Ω
    2e6 27.42 0.0023 273 0.87 4e5 1 500 58000 8.314 101325 9.1e4 1.48e8 74.4 372 θ η
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) rfl

end Papers.arxiv_2409_19502
