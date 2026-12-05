module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Stefanescu, "The atmospheric Ekman
   spiral for piecewise-uniform eddy viscosity", arXiv:2409.04052,
   https://arxiv.org/abs/2409.04052v1, DOI: https://doi.org/10.1088/1402-4896/ad6d1b. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Governing Equations for the Atmospheric Ekman Spiral

This module develops the governing differential equations, non-dimensionalization, constant-layer
mode classification, radiation boundary conditions, and weak formulation for steady mesoscale
atmospheric Ekman flow in the $f$-plane approximation.

## Main declarations

* `EkmanSpiral.coriolisParam`: the Coriolis parameter $f = 2\Omega \sin\theta$, together with
  positivity `EkmanSpiral.coriolisParam_pos` on northern-hemisphere mid-latitudes
  $\theta \in (0, \pi / 2)$.
* `EkmanSpiral.IsDimensionalEkmanSolutionOn` and `EkmanSpiral.HasDimensionalBoundaryConditions`:
  the dimensional steady atmospheric Ekman system and no-slip / geostrophic boundary conditions.
* `EkmanSpiral.complexVelocity`, `EkmanSpiral.nondimViscosity`,
  `EkmanSpiral.IsComplexEkmanSolutionOn`, and `EkmanSpiral.HasEkmanBoundaryConditions`:
  the non-dimensional complex velocity formulation $(K\psi')' - 2i(\psi - \psi_g) = 0$ and its
  exact equivalence with the dimensional system via
  `EkmanSpiral.isDimensionalEkmanSolutionOn_iff_isComplexEkmanSolutionOn` and
  `EkmanSpiral.hasDimensionalBoundaryConditions_iff_hasEkmanBoundaryConditions`.
* `EkmanSpiral.ekmanMode`, `EkmanSpiral.ekmanLayerAnsatz`, and
  `EkmanSpiral.IsConstantLayerSolutionOn`: fundamental exponential modes
  $\exp((1 + i)z / l)$, constant-viscosity layer profiles, complete solution classification on
  nonempty open convex sets `EkmanSpiral.isConstantLayerSolutionOn_iff_existsUnique_ansatz`, and
  the high-altitude geostrophic decay characterization
  `EkmanSpiral.tendsto_ekmanLayerAnsatz_atTop_iff`.
* `EkmanSpiral.IsEkmanTestFunction`, `EkmanSpiral.IsWeakEkmanSolution`,
  `EkmanSpiral.intervalIntegral_ekmanLayerAnsatz_ibp`, `EkmanSpiral.quarticBump`,
  `EkmanSpiral.isEkmanTestFunction_quarticBump`, and
  `EkmanSpiral.IsComplexEkmanSolutionOn.isWeakEkmanSolution`: compactly supported $C^1$ test
  functions on $(0, \infty)$, the weak formulation of the Ekman equation, interval integration by
  parts for layer profiles, explicit $C^1$ quartic bump test functions, and consistency of
  classical solutions with the weak formulation.

## Source correspondence

* `arXiv:2409.04052v1`, Section 2, `\label{1-2}`: `EkmanSpiral.coriolisParam`,
  `EkmanSpiral.IsDimensionalEkmanSolutionOn`, `EkmanSpiral.HasDimensionalBoundaryConditions`.
* `arXiv:2409.04052v1`, Section 2, `\label{6}`: `EkmanSpiral.complexVelocity`,
  `EkmanSpiral.nondimViscosity`, `EkmanSpiral.IsComplexEkmanSolutionOn`,
  `EkmanSpiral.HasEkmanBoundaryConditions`,
  `EkmanSpiral.isDimensionalEkmanSolutionOn_iff_isComplexEkmanSolutionOn`,
  `EkmanSpiral.hasDimensionalBoundaryConditions_iff_hasEkmanBoundaryConditions`.
* `arXiv:2409.04052v1`, Section 3.1, `\label{320}`:
  `EkmanSpiral.ekmanMode`, `EkmanSpiral.ekmanLayerAnsatz`,
  `EkmanSpiral.IsConstantLayerSolutionOn`,
  `EkmanSpiral.isConstantLayerSolutionOn_iff_existsUnique_ansatz`,
  `EkmanSpiral.tendsto_ekmanLayerAnsatz_atTop_iff`, `EkmanSpiral.IsEkmanTestFunction`,
  `EkmanSpiral.IsWeakEkmanSolution`, `EkmanSpiral.intervalIntegral_ekmanLayerAnsatz_ibp`,
  `EkmanSpiral.quarticBump`.

## Formalization Notes

* In Section 2, display `\label{6}`, `\lim_{z \to \infty} \psi(z) = \psi_z` is a typographical
  subscript misprint for the geostrophic complex velocity `\psi_g` (stated explicitly as
  `\lim_{z \to \infty} \psi(z) = \psi_g` in Section 3.1).
-/

public section

namespace EkmanSpiral

/-! ### Dimensional Ekman equations and non-dimensionalization -/

/-- The Coriolis parameter $f = 2\Omega \sin\theta$ associated with planetary rotation rate
$\Omega$ and latitude $\theta$. -/
noncomputable def coriolisParam (Ω θ : ℝ) : ℝ := 2 * Ω * Real.sin θ

/-- Definitional unfolding of `coriolisParam`. -/
theorem coriolisParam_def (Ω θ : ℝ) : coriolisParam Ω θ = 2 * Ω * Real.sin θ := by rfl

/-- The Coriolis parameter vanishes at zero planetary rotation rate. -/
@[simp, grind =]
theorem coriolisParam_zero_left (θ : ℝ) : coriolisParam 0 θ = 0 := by simp [coriolisParam_def]

/-- The Coriolis parameter vanishes at the equator $\theta = 0$. -/
@[simp, grind =]
theorem coriolisParam_zero_right (Ω : ℝ) : coriolisParam Ω 0 = 0 := by simp [coriolisParam_def]

/-- At the north pole $\theta = \pi / 2$, the Coriolis parameter equals $2\Omega$. -/
@[simp, grind =]
theorem coriolisParam_pi_div_two (Ω : ℝ) : coriolisParam Ω (Real.pi / 2) = 2 * Ω := by
  simp [coriolisParam_def]

/-- For positive planetary rotation rate $\Omega > 0$ and northern-hemisphere latitude
$\theta \in (0, \pi / 2)$, the Coriolis parameter $2\Omega \sin\theta$ is strictly positive. -/
theorem coriolisParam_pos {Ω θ : ℝ} (hΩ : 0 < Ω) (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < coriolisParam Ω θ := by
  rw [coriolisParam_def]
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  positivity

/-- Under $\Omega > 0$ and $\theta \in (0, \pi / 2)$, the Coriolis parameter is nonzero. -/
theorem coriolisParam_ne_zero {Ω θ : ℝ} (hΩ : 0 < Ω) (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    coriolisParam Ω θ ≠ 0 :=
  (coriolisParam_pos hΩ hθ).ne'

/-- Classical solution predicate for the dimensional steady atmospheric Ekman system
$(U - U_g)f = (\nu V')'$, $(V - V_g)f = -(\nu U')'$ on an altitude set $s \subseteq \mathbb{R}$,
with explicit differentiability guards on both velocity components and shear stresses. -/
def IsDimensionalEkmanSolutionOn (f U_g V_g : ℝ) (ν U V : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ Z ∈ s, DifferentiableAt ℝ U Z ∧ DifferentiableAt ℝ V Z ∧
    DifferentiableAt ℝ (fun W ↦ ν W * deriv V W) Z ∧
    DifferentiableAt ℝ (fun W ↦ ν W * deriv U W) Z ∧
    (U Z - U_g) * f = deriv (fun W ↦ ν W * deriv V W) Z ∧
    (V Z - V_g) * f = -deriv (fun W ↦ ν W * deriv U W) Z

/-- Definitional unfolding of `IsDimensionalEkmanSolutionOn`. -/
theorem isDimensionalEkmanSolutionOn_def (f U_g V_g : ℝ) (ν U V : ℝ → ℝ) (s : Set ℝ) :
    IsDimensionalEkmanSolutionOn f U_g V_g ν U V s =
      ∀ Z ∈ s, DifferentiableAt ℝ U Z ∧ DifferentiableAt ℝ V Z ∧
        DifferentiableAt ℝ (fun W ↦ ν W * deriv V W) Z ∧
        DifferentiableAt ℝ (fun W ↦ ν W * deriv U W) Z ∧
        (U Z - U_g) * f = deriv (fun W ↦ ν W * deriv V W) Z ∧
        (V Z - V_g) * f = -deriv (fun W ↦ ν W * deriv U W) Z := by rfl

/-- Logical characterization of `IsDimensionalEkmanSolutionOn`. -/
theorem isDimensionalEkmanSolutionOn_iff {f U_g V_g : ℝ} {ν U V : ℝ → ℝ} {s : Set ℝ} :
    IsDimensionalEkmanSolutionOn f U_g V_g ν U V s ↔
      ∀ Z ∈ s, DifferentiableAt ℝ U Z ∧ DifferentiableAt ℝ V Z ∧
        DifferentiableAt ℝ (fun W ↦ ν W * deriv V W) Z ∧
        DifferentiableAt ℝ (fun W ↦ ν W * deriv U W) Z ∧
        (U Z - U_g) * f = deriv (fun W ↦ ν W * deriv V W) Z ∧
        (V Z - V_g) * f = -deriv (fun W ↦ ν W * deriv U W) Z := by rfl

/-- `IsDimensionalEkmanSolutionOn` holds vacuously on the empty set. -/
@[simp]
theorem isDimensionalEkmanSolutionOn_empty (f U_g V_g : ℝ) (ν U V : ℝ → ℝ) :
    IsDimensionalEkmanSolutionOn f U_g V_g ν U V ∅ := by simp [isDimensionalEkmanSolutionOn_iff]

/-- Monotonicity of `IsDimensionalEkmanSolutionOn` under shrinking the domain set. -/
theorem IsDimensionalEkmanSolutionOn.mono {f U_g V_g : ℝ} {ν U V : ℝ → ℝ} {s t : Set ℝ}
    (h : IsDimensionalEkmanSolutionOn f U_g V_g ν U V t) (hst : s ⊆ t) :
    IsDimensionalEkmanSolutionOn f U_g V_g ν U V s :=
  fun Z hZ ↦ h Z (hst hZ)

/-- Dimensional Ekman boundary conditions: no-slip vanishing $U(0) = V(0) = 0$ at the bottom of
the Ekman layer together with convergence $(U(Z), V(Z)) \to (U_g, V_g)$ as $Z \to \infty$. -/
def HasDimensionalBoundaryConditions (U_g V_g : ℝ) (U V : ℝ → ℝ) : Prop :=
  U 0 = 0 ∧ V 0 = 0 ∧ Filter.Tendsto (fun Z ↦ (U Z, V Z)) Filter.atTop (nhds (U_g, V_g))

/-- Definitional unfolding of `HasDimensionalBoundaryConditions`. -/
theorem hasDimensionalBoundaryConditions_def (U_g V_g : ℝ) (U V : ℝ → ℝ) :
    HasDimensionalBoundaryConditions U_g V_g U V =
      (U 0 = 0 ∧ V 0 = 0 ∧
        Filter.Tendsto (fun Z ↦ (U Z, V Z)) Filter.atTop (nhds (U_g, V_g))) := by rfl

/-- Logical characterization of `HasDimensionalBoundaryConditions`. -/
@[grind =]
theorem hasDimensionalBoundaryConditions_iff {U_g V_g : ℝ} {U V : ℝ → ℝ} :
    HasDimensionalBoundaryConditions U_g V_g U V ↔
      U 0 = 0 ∧ V 0 = 0 ∧ Filter.Tendsto (fun Z ↦ (U Z, V Z)) Filter.atTop (nhds (U_g, V_g)) := by
  rfl

/-- Complexified horizontal wind profile $\psi(z) = u(z) + i v(z)$ formed from real zonal and
meridional components $u, v : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def complexVelocity (u v : ℝ → ℝ) (z : ℝ) : ℂ := (u z : ℂ) + Complex.I * (v z : ℂ)

/-- Definitional unfolding of `complexVelocity`. -/
theorem complexVelocity_def (u v : ℝ → ℝ) :
    complexVelocity u v = fun z ↦ (u z : ℂ) + Complex.I * (v z : ℂ) := by rfl

/-- Pointwise evaluation of `complexVelocity`. -/
@[simp, grind =]
theorem complexVelocity_apply (u v : ℝ → ℝ) (z : ℝ) :
    complexVelocity u v z = (u z : ℂ) + Complex.I * (v z : ℂ) := by rfl

/-- The real part of `complexVelocity u v z` is `u z`. -/
theorem complexVelocity_re (u v : ℝ → ℝ) (z : ℝ) : (complexVelocity u v z).re = u z := by simp

/-- The imaginary part of `complexVelocity u v z` is `v z`. -/
theorem complexVelocity_im (u v : ℝ → ℝ) (z : ℝ) : (complexVelocity u v z).im = v z := by simp

/-- Derivative formula for `complexVelocity u v` at a point where both components have
derivatives. -/
theorem hasDerivAt_complexVelocity {u v : ℝ → ℝ} {u' v' z : ℝ}
    (hu : HasDerivAt u u' z) (hv : HasDerivAt v v' z) :
    HasDerivAt (complexVelocity u v) ((u' : ℂ) + Complex.I * (v' : ℂ)) z := by
  rw [complexVelocity_def]
  exact hu.ofReal_comp.add (hv.ofReal_comp.const_mul Complex.I)

/-- `complexVelocity u v` is differentiable at $z$ if and only if both $u$ and $v$ are
differentiable at $z$. -/
theorem differentiableAt_complexVelocity_iff {u v : ℝ → ℝ} {z : ℝ} :
    DifferentiableAt ℝ (complexVelocity u v) z ↔
      DifferentiableAt ℝ u z ∧ DifferentiableAt ℝ v z := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hv⟩ ↦
    (hasDerivAt_complexVelocity hu.hasDerivAt hv.hasDerivAt).differentiableAt⟩
  simpa [Function.comp_def, complexVelocity_apply] using And.intro
    (Complex.reCLM.differentiableAt.comp z h) (Complex.imCLM.differentiableAt.comp z h)

/-- Derivative of `complexVelocity u v` when both real components are differentiable at $z$. -/
theorem deriv_complexVelocity {u v : ℝ → ℝ} {z : ℝ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    deriv (complexVelocity u v) z =
      ((deriv u z : ℝ) : ℂ) + Complex.I * ((deriv v z : ℝ) : ℂ) :=
  (hasDerivAt_complexVelocity hu.hasDerivAt hv.hasDerivAt).deriv

/-- Non-dimensional eddy viscosity profile $K(z) = \frac{2}{f (H^*)^2} \nu(H^* z)$ associated with
Coriolis parameter $f$, boundary-layer height scale $H^*$, and dimensional eddy viscosity $\nu$. -/
noncomputable def nondimViscosity (f H_star : ℝ) (ν : ℝ → ℝ) (z : ℝ) : ℝ :=
  (2 / (f * H_star ^ 2)) * ν (H_star * z)

/-- Definitional unfolding of `nondimViscosity`. -/
theorem nondimViscosity_def (f H_star : ℝ) (ν : ℝ → ℝ) :
    nondimViscosity f H_star ν = fun z ↦ (2 / (f * H_star ^ 2)) * ν (H_star * z) := by rfl

/-- Pointwise evaluation of `nondimViscosity`. -/
@[simp, grind =]
theorem nondimViscosity_apply (f H_star : ℝ) (ν : ℝ → ℝ) (z : ℝ) :
    nondimViscosity f H_star ν z = (2 / (f * H_star ^ 2)) * ν (H_star * z) := by rfl

/-- Positivity of `nondimViscosity` when $f > 0$, $H^* > 0$, and $\nu(H^* z) > 0$. -/
theorem nondimViscosity_pos {f H_star z : ℝ} {ν : ℝ → ℝ}
    (hf : 0 < f) (hH_star : 0 < H_star) (hν : 0 < ν (H_star * z)) :
    0 < nondimViscosity f H_star ν z := by
  rw [nondimViscosity_apply]; positivity

/-- Classical solution predicate for the non-dimensional complex Ekman equation
$(K\psi')' - 2i(\psi - \psi_g) = 0$ on a domain $s \subseteq \mathbb{R}$, with explicit
differentiability guards on $\psi$ and $K\psi'$. -/
def IsComplexEkmanSolutionOn (K : ℝ → ℝ) (ψ_g : ℂ) (ψ : ℝ → ℂ) (s : Set ℝ) : Prop :=
  ∀ z ∈ s, DifferentiableAt ℝ ψ z ∧
    DifferentiableAt ℝ (fun w ↦ (K w : ℂ) * deriv ψ w) z ∧
    deriv (fun w ↦ (K w : ℂ) * deriv ψ w) z - 2 * Complex.I * (ψ z - ψ_g) = 0

/-- Definitional unfolding of `IsComplexEkmanSolutionOn`. -/
theorem isComplexEkmanSolutionOn_def (K : ℝ → ℝ) (ψ_g : ℂ) (ψ : ℝ → ℂ) (s : Set ℝ) :
    IsComplexEkmanSolutionOn K ψ_g ψ s =
      ∀ z ∈ s, DifferentiableAt ℝ ψ z ∧
        DifferentiableAt ℝ (fun w ↦ (K w : ℂ) * deriv ψ w) z ∧
        deriv (fun w ↦ (K w : ℂ) * deriv ψ w) z - 2 * Complex.I * (ψ z - ψ_g) = 0 := by rfl

/-- Logical characterization of `IsComplexEkmanSolutionOn`. -/
theorem isComplexEkmanSolutionOn_iff {K : ℝ → ℝ} {ψ_g : ℂ} {ψ : ℝ → ℂ} {s : Set ℝ} :
    IsComplexEkmanSolutionOn K ψ_g ψ s ↔
      ∀ z ∈ s, DifferentiableAt ℝ ψ z ∧
        DifferentiableAt ℝ (fun w ↦ (K w : ℂ) * deriv ψ w) z ∧
        deriv (fun w ↦ (K w : ℂ) * deriv ψ w) z - 2 * Complex.I * (ψ z - ψ_g) = 0 := by rfl

/-- `IsComplexEkmanSolutionOn` holds vacuously on the empty set. -/
@[simp]
theorem isComplexEkmanSolutionOn_empty (K : ℝ → ℝ) (ψ_g : ℂ) (ψ : ℝ → ℂ) :
    IsComplexEkmanSolutionOn K ψ_g ψ ∅ := by simp [isComplexEkmanSolutionOn_iff]

/-- Monotonicity of `IsComplexEkmanSolutionOn` under shrinking the domain set. -/
theorem IsComplexEkmanSolutionOn.mono {K : ℝ → ℝ} {ψ_g : ℂ} {ψ : ℝ → ℂ} {s t : Set ℝ}
    (h : IsComplexEkmanSolutionOn K ψ_g ψ t) (hst : s ⊆ t) :
    IsComplexEkmanSolutionOn K ψ_g ψ s :=
  fun z hz ↦ h z (hst hz)

/-- Non-dimensional complex Ekman boundary conditions: $\psi(0) = 0$ at the bottom of the Ekman
layer and $\lim_{z \to \infty} \psi(z) = \psi_g$ aloft. -/
def HasEkmanBoundaryConditions (ψ_g : ℂ) (ψ : ℝ → ℂ) : Prop :=
  ψ 0 = 0 ∧ Filter.Tendsto ψ Filter.atTop (nhds ψ_g)

/-- Definitional unfolding of `HasEkmanBoundaryConditions`. -/
theorem hasEkmanBoundaryConditions_def (ψ_g : ℂ) (ψ : ℝ → ℂ) :
    HasEkmanBoundaryConditions ψ_g ψ = (ψ 0 = 0 ∧ Filter.Tendsto ψ Filter.atTop (nhds ψ_g)) := by
  rfl

/-- Logical characterization of `HasEkmanBoundaryConditions`. -/
@[grind =]
theorem hasEkmanBoundaryConditions_iff {ψ_g : ℂ} {ψ : ℝ → ℂ} :
    HasEkmanBoundaryConditions ψ_g ψ ↔ ψ 0 = 0 ∧ Filter.Tendsto ψ Filter.atTop (nhds ψ_g) := by rfl

/-- Bottom no-slip condition extracted from `HasEkmanBoundaryConditions`. -/
theorem HasEkmanBoundaryConditions.eval_zero {ψ_g : ℂ} {ψ : ℝ → ℂ}
    (h : HasEkmanBoundaryConditions ψ_g ψ) : ψ 0 = 0 := h.1

/-- High-altitude geostrophic limit extracted from `HasEkmanBoundaryConditions`. -/
theorem HasEkmanBoundaryConditions.tendsto_atTop {ψ_g : ℂ} {ψ : ℝ → ℂ}
    (h : HasEkmanBoundaryConditions ψ_g ψ) : Filter.Tendsto ψ Filter.atTop (nhds ψ_g) := h.2

private lemma differentiableAt_rescaled_iff {U_star H_star z : ℝ} {g : ℝ → ℝ}
    (hU_star : 0 < U_star) (hH_star : 0 < H_star) :
    DifferentiableAt ℝ (fun W ↦ U_star * g (W / H_star)) (H_star * z) ↔
      DifferentiableAt ℝ g z := by
  have hU_ne : U_star ≠ 0 := hU_star.ne'
  have hH_ne : H_star ≠ 0 := hH_star.ne'
  constructor
  · intro h
    have hin : DifferentiableAt ℝ (fun w ↦ H_star * w) z := differentiableAt_id.const_mul H_star
    have hcomp := (h.comp z hin).const_mul U_star⁻¹
    simpa [Function.comp_def, mul_div_cancel_left₀ _ hH_ne, inv_mul_cancel_left₀ hU_ne] using hcomp
  · intro hg
    have hdiv : DifferentiableAt ℝ (fun W ↦ W / H_star) (H_star * z) :=
      differentiableAt_id.div_const H_star
    have hg' : DifferentiableAt ℝ g ((H_star * z) / H_star) := by
      rwa [mul_div_cancel_left₀ z hH_ne]
    exact (DifferentiableAt.comp (H_star * z) hg' hdiv).const_mul U_star

private lemma deriv_rescaled {U_star H_star W : ℝ} {g : ℝ → ℝ}
    (hg : DifferentiableAt ℝ g (W / H_star)) :
    deriv (fun X ↦ U_star * g (X / H_star)) W = (U_star / H_star) * deriv g (W / H_star) := by
  have hin : HasDerivAt (fun X ↦ X / H_star) H_star⁻¹ W := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id W).mul_const H_star⁻¹
  have hd : HasDerivAt (fun X ↦ U_star * g (X / H_star))
      (U_star * (deriv g (W / H_star) * H_star⁻¹)) W :=
    (hg.hasDerivAt.comp W hin).const_mul U_star
  rw [hd.deriv, div_eq_mul_inv]; ring

private lemma deriv_rescaled_mul {U_star H_star w : ℝ} {g : ℝ → ℝ}
    (hH_ne : H_star ≠ 0) (hg : DifferentiableAt ℝ g w) :
    deriv (fun X ↦ U_star * g (X / H_star)) (H_star * w) = (U_star / H_star) * deriv g w := by
  have hw_div : (H_star * w) / H_star = w := mul_div_cancel_left₀ w hH_ne
  have hg_div : DifferentiableAt ℝ g ((H_star * w) / H_star) := by rwa [hw_div]
  have h := deriv_rescaled (U_star := U_star) hg_div
  rwa [hw_div] at h

private lemma hasDerivAt_const_mul_comp_div {c H_star z d : ℝ} {g : ℝ → ℝ}
    (hH_ne : H_star ≠ 0) (hg : HasDerivAt g d z) :
    HasDerivAt (fun W ↦ c * g (W / H_star)) (c * (d * H_star⁻¹)) (H_star * z) := by
  have hin : HasDerivAt (fun W ↦ W / H_star) H_star⁻¹ (H_star * z) := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id (H_star * z)).mul_const H_star⁻¹
  have hg' : HasDerivAt g d ((H_star * z) / H_star) := by rwa [mul_div_cancel_left₀ z hH_ne]
  exact (HasDerivAt.comp (H_star * z) hg' hin).const_mul c

/-- Non-dimensionalization equivalence on an open set $s \subseteq \mathbb{R}$: for positive speed
scale $U^* > 0$, height scale $H^* > 0$, and Coriolis parameter $f > 0$, the dimensional profiles
$U(Z) = U^* u(Z / H^*)$ and $V(Z) = U^* v(Z / H^*)$ solve the dimensional Ekman system on
$H^* \cdot s$ if and only if $\psi = u + iv$ solves the non-dimensional complex Ekman equation on
$s$ with $K(z) = \frac{2}{f(H^*)^2}\nu(H^* z)$ and $\psi_g = u_g + iv_g$. -/
theorem isDimensionalEkmanSolutionOn_iff_isComplexEkmanSolutionOn
    {f U_star H_star u_g v_g : ℝ} {ν u v : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hU_star : 0 < U_star) (hH_star : 0 < H_star) (hf : 0 < f) :
    IsDimensionalEkmanSolutionOn f (U_star * u_g) (U_star * v_g) ν
        (fun Z ↦ U_star * u (Z / H_star)) (fun Z ↦ U_star * v (Z / H_star))
        ((H_star * ·) '' s) ↔
      IsComplexEkmanSolutionOn (nondimViscosity f H_star ν)
        ((u_g : ℂ) + Complex.I * (v_g : ℂ)) (complexVelocity u v) s := by
  have hU_ne : U_star ≠ 0 := hU_star.ne'
  have hH_ne : H_star ≠ 0 := hH_star.ne'
  have hf_ne : f ≠ 0 := hf.ne'
  let U : ℝ → ℝ := fun Z ↦ U_star * u (Z / H_star)
  let V' : ℝ → ℝ := fun Z ↦ U_star * v (Z / H_star)
  change IsDimensionalEkmanSolutionOn f (U_star * u_g) (U_star * v_g) ν U V'
      ((H_star * ·) '' s) ↔ _
  let ψ : ℝ → ℂ := complexVelocity u v
  let ψ_g : ℂ := (u_g : ℂ) + Complex.I * (v_g : ℂ)
  let K : ℝ → ℝ := nondimViscosity f H_star ν
  have hs_img_eq : (H_star * ·) '' s = (fun W ↦ W / H_star) ⁻¹' s := by
    ext W; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨w, hw, hEq⟩ ↦ hEq ▸ (mul_div_cancel_left₀ w hH_ne).symm ▸ hw,
      fun hW ↦ ⟨W / H_star, hW, mul_div_cancel₀ W hH_ne⟩⟩
  have hs_img_open : IsOpen ((H_star * ·) '' s) :=
    hs_img_eq ▸ hs.preimage (continuous_id.div_const H_star)
  constructor
  · intro hDim z hz
    have hu_all : ∀ w ∈ s, DifferentiableAt ℝ u w := fun w hw ↦
      (differentiableAt_rescaled_iff hU_star hH_star).mp (hDim (H_star * w) ⟨w, hw, rfl⟩).1
    have hv_all : ∀ w ∈ s, DifferentiableAt ℝ v w := fun w hw ↦
      (differentiableAt_rescaled_iff hU_star hH_star).mp (hDim (H_star * w) ⟨w, hw, rfl⟩).2.1
    obtain ⟨_, _, hdFV, hdFU, hEqV, hEqU⟩ := hDim (H_star * z) ⟨z, hz, rfl⟩
    let c : ℝ := 2 / (f * H_star * U_star)
    let G : ℝ → ℂ := fun w ↦
      (((c * (ν (H_star * w) * deriv U (H_star * w)) : ℝ) : ℂ) +
        Complex.I * ((c * (ν (H_star * w) * deriv V' (H_star * w)) : ℝ) : ℂ))
    have hEq_nhds : (fun w ↦ (K w : ℂ) * deriv ψ w) =ᶠ[nhds z] G := by
      filter_upwards [hs.mem_nhds hz] with w hw
      have hdw := deriv_complexVelocity (hu_all w hw) (hv_all w hw)
      have hdUw : deriv U (H_star * w) = (U_star / H_star) * deriv u w :=
        deriv_rescaled_mul hH_ne (hu_all w hw)
      have hdVw : deriv V' (H_star * w) = (U_star / H_star) * deriv v w :=
        deriv_rescaled_mul hH_ne (hv_all w hw)
      have hKw_u : K w * deriv u w = c * (ν (H_star * w) * deriv U (H_star * w)) := by
        simp only [K, c, nondimViscosity_apply, hdUw]; field_simp
      have hKw_v : K w * deriv v w = c * (ν (H_star * w) * deriv V' (H_star * w)) := by
        simp only [K, c, nondimViscosity_apply, hdVw]; field_simp
      simp only [G, ψ, hdw]; push_cast [← hKw_u, ← hKw_v]; ring
    have hin : HasDerivAt (fun w ↦ H_star * w) H_star z := by
      simpa using (hasDerivAt_id z).const_mul H_star
    have hdKψ := (((hdFU.hasDerivAt.comp z hin).const_mul c).ofReal_comp.add
      (((hdFV.hasDerivAt.comp z hin).const_mul c).ofReal_comp.const_mul
        Complex.I)).congr_of_eventuallyEq hEq_nhds
    refine ⟨differentiableAt_complexVelocity_iff.mpr ⟨hu_all z hz, hv_all z hz⟩,
      hdKψ.differentiableAt, ?_⟩
    rw [hdKψ.deriv]
    have hre_val : c * (deriv (fun W ↦ ν W * deriv U W) (H_star * z) * H_star) =
        -2 * (v z - v_g) := by
      have hEqU' : deriv (fun W ↦ ν W * deriv U W) (H_star * z) =
          -(V' (H_star * z) - U_star * v_g) * f := by linarith
      rw [hEqU']; simp only [c, V', mul_div_cancel_left₀ z hH_ne]; field_simp
    have him_val : c * (deriv (fun W ↦ ν W * deriv V' W) (H_star * z) * H_star) =
        2 * (u z - u_g) := by
      rw [← hEqV]; simp only [c, U, mul_div_cancel_left₀ z hH_ne]; field_simp
    rw [hre_val, him_val]
    change ((-2 * (v z - v_g) : ℝ) : ℂ) + Complex.I * ((2 * (u z - u_g) : ℝ) : ℂ) -
      2 * Complex.I * (complexVelocity u v z - ((u_g : ℂ) + Complex.I * (v_g : ℂ))) = 0
    rw [complexVelocity_apply]; push_cast
    linear_combination -2 * ((v z : ℂ) - (v_g : ℂ)) * Complex.I_sq
  · intro hCpx Z ⟨z, hz, hZ⟩
    subst hZ
    have hu_all : ∀ w ∈ s, DifferentiableAt ℝ u w := fun w hw ↦
      (differentiableAt_complexVelocity_iff.mp (hCpx w hw).1).1
    have hv_all : ∀ w ∈ s, DifferentiableAt ℝ v w := fun w hw ↦
      (differentiableAt_complexVelocity_iff.mp (hCpx w hw).1).2
    obtain ⟨_, hdKψ, hODE⟩ := hCpx z hz
    let c' : ℝ := (f * H_star * U_star) / 2
    let H_flux : ℝ → ℂ := fun w ↦ (K w : ℂ) * deriv ψ w
    let H_re : ℝ → ℝ := fun w ↦ Complex.reCLM (H_flux w)
    let H_im : ℝ → ℝ := fun w ↦ Complex.imCLM (H_flux w)
    have hEq_U : (fun W ↦ ν W * deriv U W) =ᶠ[nhds (H_star * z)]
        fun W ↦ c' * H_re (W / H_star) := by
      filter_upwards [hs_img_open.mem_nhds ⟨z, hz, rfl⟩] with W hW
      have hw : W / H_star ∈ s := by rwa [hs_img_eq] at hW
      have hdw := deriv_complexVelocity (hu_all _ hw) (hv_all _ hw)
      have hre : H_re (W / H_star) = K (W / H_star) * deriv u (W / H_star) := by
        simp [H_re, H_flux, ψ, hdw]
      rw [hre, show deriv U W = (U_star / H_star) * deriv u (W / H_star) from
        deriv_rescaled (hu_all _ hw)]
      simp only [c', K, nondimViscosity_apply, mul_div_cancel₀ W hH_ne]; field_simp
    have hEq_V : (fun W ↦ ν W * deriv V' W) =ᶠ[nhds (H_star * z)]
        fun W ↦ c' * H_im (W / H_star) := by
      filter_upwards [hs_img_open.mem_nhds ⟨z, hz, rfl⟩] with W hW
      have hw : W / H_star ∈ s := by rwa [hs_img_eq] at hW
      have hdw := deriv_complexVelocity (hu_all _ hw) (hv_all _ hw)
      have him : H_im (W / H_star) = K (W / H_star) * deriv v (W / H_star) := by
        simp [H_im, H_flux, ψ, hdw]
      rw [him, show deriv V' W = (U_star / H_star) * deriv v (W / H_star) from
        deriv_rescaled (hv_all _ hw)]
      simp only [c', K, nondimViscosity_apply, mul_div_cancel₀ W hH_ne]; field_simp
    have hdFU := (hasDerivAt_const_mul_comp_div (c := c') hH_ne
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt z hdKψ.hasDerivAt)).congr_of_eventuallyEq hEq_U
    have hdFV := (hasDerivAt_const_mul_comp_div (c := c') hH_ne
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt z hdKψ.hasDerivAt)).congr_of_eventuallyEq hEq_V
    have hODE' : deriv H_flux z = 2 * Complex.I * (ψ z - ψ_g) := sub_eq_zero.mp hODE
    refine ⟨(differentiableAt_rescaled_iff hU_star hH_star).mpr (hu_all z hz),
      (differentiableAt_rescaled_iff hU_star hH_star).mpr (hv_all z hz),
      hdFV.differentiableAt, hdFU.differentiableAt, ?_, ?_⟩
    · rw [hdFV.deriv, hODE', Complex.imCLM_apply,
        show (2 * Complex.I * (ψ z - ψ_g)).im = 2 * (u z - u_g) by simp [ψ, ψ_g]]
      simp only [c', U, mul_div_cancel_left₀ z hH_ne]; field_simp
    · rw [hdFU.deriv, hODE', Complex.reCLM_apply,
        show (2 * Complex.I * (ψ z - ψ_g)).re = -2 * (v z - v_g) by simp [ψ, ψ_g]]
      simp only [c', V', mul_div_cancel_left₀ z hH_ne]; field_simp

/-- Non-dimensionalization equivalence for boundary conditions: for positive speed scale
$U^* > 0$ and height scale $H^* > 0$, $(U, V) = U^*(u(\cdot / H^*), v(\cdot / H^*))$ satisfies the
dimensional Ekman boundary conditions toward $(U^* u_g, U^* v_g)$ if and only if
$\psi = u + iv$ satisfies `HasEkmanBoundaryConditions` toward $u_g + iv_g$. -/
theorem hasDimensionalBoundaryConditions_iff_hasEkmanBoundaryConditions
    {U_star H_star u_g v_g : ℝ} {u v : ℝ → ℝ}
    (hU_star : 0 < U_star) (hH_star : 0 < H_star) :
    HasDimensionalBoundaryConditions (U_star * u_g) (U_star * v_g)
        (fun Z ↦ U_star * u (Z / H_star)) (fun Z ↦ U_star * v (Z / H_star)) ↔
      HasEkmanBoundaryConditions ((u_g : ℂ) + Complex.I * (v_g : ℂ)) (complexVelocity u v) := by
  have hU_ne : U_star ≠ 0 := hU_star.ne'
  have hH_ne : H_star ≠ 0 := hH_star.ne'
  rw [hasDimensionalBoundaryConditions_iff, hasEkmanBoundaryConditions_iff, Prod.tendsto_iff]
  have hzero : (U_star * u (0 / H_star) = 0 ∧ U_star * v (0 / H_star) = 0) ↔
      complexVelocity u v 0 = 0 := by
    simp [complexVelocity_apply, Complex.ext_iff, hU_ne]
  have hlim_scale : ∀ (g : ℝ → ℝ) (g_lim : ℝ),
      Filter.Tendsto (fun Z ↦ U_star * g (Z / H_star)) Filter.atTop (nhds (U_star * g_lim)) ↔
        Filter.Tendsto g Filter.atTop (nhds g_lim) := fun g g_lim ↦
    ⟨fun h ↦ by
      simpa [mul_div_cancel_left₀ _ hH_ne, inv_mul_cancel_left₀ hU_ne] using
        (h.comp (Filter.tendsto_id.const_mul_atTop hH_star)).const_mul U_star⁻¹,
     fun h ↦ (h.comp (Filter.tendsto_id.atTop_div_const hH_star)).const_mul U_star⟩
  have hlim_cpx : (Filter.Tendsto u Filter.atTop (nhds u_g) ∧
      Filter.Tendsto v Filter.atTop (nhds v_g)) ↔
        Filter.Tendsto (complexVelocity u v) Filter.atTop
          (nhds ((u_g : ℂ) + Complex.I * (v_g : ℂ))) := by
    refine ⟨fun ⟨hu, hv⟩ ↦ ?_, fun hψ ↦ ?_⟩
    · rw [complexVelocity_def]
      exact (Complex.continuous_ofReal.tendsto u_g |>.comp hu).add
        ((Complex.continuous_ofReal.tendsto v_g |>.comp hv).const_mul Complex.I)
    · simpa [Function.comp_def] using And.intro ((Complex.continuous_re.tendsto _).comp hψ)
        ((Complex.continuous_im.tendsto _).comp hψ)
  rw [hlim_scale u u_g, hlim_scale v v_g, ← and_assoc, hzero, and_congr_right_iff]
  exact fun _ ↦ hlim_cpx

/-! ### Constant-layer ODE and complete solution classification -/

/-- Fundamental Ekman exponential mode $\exp\left(\frac{(1 + i)z}{l}\right)$ for viscosity scale
parameter $l$ and non-dimensional altitude $z$. -/
noncomputable def ekmanMode (l z : ℝ) : ℂ :=
  Complex.exp (((1 + Complex.I) * (z : ℂ)) / (l : ℂ))

/-- Definitional unfolding of `ekmanMode`. -/
theorem ekmanMode_def (l z : ℝ) :
    ekmanMode l z = Complex.exp (((1 + Complex.I) * (z : ℂ)) / (l : ℂ)) := by rfl

/-- At altitude $z = 0$, `ekmanMode l 0` equals $1$. -/
@[simp, grind =]
theorem ekmanMode_zero (l : ℝ) : ekmanMode l 0 = 1 := by simp [ekmanMode_def]

/-- For unit viscosity parameter $l = 1$, `ekmanMode 1 z` equals $\exp((1 + i)z)$. -/
theorem ekmanMode_one (z : ℝ) : ekmanMode 1 z = Complex.exp ((1 + Complex.I) * (z : ℂ)) := by
  simp [ekmanMode_def]

/-- Addition law $\mathrm{ekmanMode}(l, z_1 + z_2) = \mathrm{ekmanMode}(l, z_1)
\mathrm{ekmanMode}(l, z_2)$. -/
theorem ekmanMode_add (l z₁ z₂ : ℝ) :
    ekmanMode l (z₁ + z₂) = ekmanMode l z₁ * ekmanMode l z₂ := by
  simp only [ekmanMode_def, Complex.ofReal_add, ← Complex.exp_add]; congr 1; ring

/-- Product of growing and decaying Ekman modes at $z$ equals $1$. -/
@[simp, grind =]
theorem ekmanMode_mul_neg (l z : ℝ) : ekmanMode l z * ekmanMode l (-z) = 1 := by
  rw [← ekmanMode_add, add_neg_cancel, ekmanMode_zero]

/-- Product of decaying and growing Ekman modes at $z$ equals $1$. -/
@[simp, grind =]
theorem ekmanMode_neg_mul (l z : ℝ) : ekmanMode l (-z) * ekmanMode l z = 1 := by
  rw [mul_comm, ekmanMode_mul_neg]

/-- Inversion identity $\mathrm{ekmanMode}(l, -z) = \mathrm{ekmanMode}(l, z)^{-1}$. -/
theorem ekmanMode_neg (l z : ℝ) : ekmanMode l (-z) = (ekmanMode l z)⁻¹ := by
  rw [ekmanMode_def, ekmanMode_def, Complex.ofReal_neg, ← Complex.exp_neg]; congr 1; ring

private lemma ekmanMode_neg_left (l z : ℝ) : ekmanMode (-l) z = ekmanMode l (-z) := by
  rw [ekmanMode_def, ekmanMode_def, Complex.ofReal_neg, Complex.ofReal_neg]; congr 1; ring

/-- `ekmanMode l z` is never zero. -/
@[simp]
theorem ekmanMode_ne_zero (l z : ℝ) : ekmanMode l z ≠ 0 := Complex.exp_ne_zero _

/-- Euclidean norm of `ekmanMode l z` equals $\exp(z / l)$. -/
@[simp, grind =]
theorem norm_ekmanMode (l z : ℝ) : ‖ekmanMode l z‖ = Real.exp (z / l) := by
  rw [ekmanMode_def, Complex.norm_exp]
  have harg : ((1 + Complex.I) * (z : ℂ)) / (l : ℂ) =
      ((z / l : ℝ) : ℂ) + Complex.I * ((z / l : ℝ) : ℂ) := by push_cast; ring
  rw [harg]; simp

/-- Exact derivative of `ekmanMode l` at $z$. -/
theorem hasDerivAt_ekmanMode (l z : ℝ) :
    HasDerivAt (ekmanMode l) (((1 + Complex.I) / (l : ℂ)) * ekmanMode l z) z := by
  have hin : HasDerivAt (fun w : ℝ ↦ (((1 + Complex.I) * (w : ℂ)) / (l : ℂ)))
      ((1 + Complex.I) / (l : ℂ)) z := by
    simpa [mul_div_assoc, mul_comm] using
      (hasDerivAt_id z).ofReal_comp.mul_const ((1 + Complex.I) / (l : ℂ))
  have hexp := hin.cexp
  rwa [mul_comm] at hexp

/-- Exact derivative of `fun w ↦ ekmanMode l (-w)` at $z$. -/
theorem hasDerivAt_ekmanMode_neg (l z : ℝ) :
    HasDerivAt (fun w ↦ ekmanMode l (-w))
      (-(((1 + Complex.I) / (l : ℂ)) * ekmanMode l (-z))) z := by
  have h := hasDerivAt_ekmanMode (-l) z
  have hfun : ekmanMode (-l) = fun w ↦ ekmanMode l (-w) := funext (ekmanMode_neg_left l)
  rw [hfun, Complex.ofReal_neg] at h
  convert h using 1; ring

/-- First derivative formula for `ekmanMode l`. -/
@[simp, grind =]
theorem deriv_ekmanMode (l z : ℝ) :
    deriv (ekmanMode l) z = ((1 + Complex.I) / (l : ℂ)) * ekmanMode l z :=
  (hasDerivAt_ekmanMode l z).deriv

/-- First derivative formula for the decaying mode `fun w ↦ ekmanMode l (-w)`. -/
@[simp]
theorem deriv_ekmanMode_neg (l z : ℝ) :
    deriv (fun w ↦ ekmanMode l (-w)) z =
      -(((1 + Complex.I) / (l : ℂ)) * ekmanMode l (-z)) :=
  (hasDerivAt_ekmanMode_neg l z).deriv

/-- Smoothness of `ekmanMode l` of arbitrary order $n$. -/
theorem contDiff_ekmanMode {n : WithTop ℕ∞} (l : ℝ) : ContDiff ℝ n (ekmanMode l) :=
  Complex.contDiff_exp.comp
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).div_const (l : ℂ))

/-- Differentiability of `ekmanMode l` on all of $\mathbb{R}$. -/
theorem differentiable_ekmanMode (l : ℝ) : Differentiable ℝ (ekmanMode l) :=
  fun z ↦ (hasDerivAt_ekmanMode l z).differentiableAt

/-- Continuity of `ekmanMode l` on all of $\mathbb{R}$. -/
theorem continuous_ekmanMode (l : ℝ) : Continuous (ekmanMode l) :=
  Differentiable.continuous (differentiable_ekmanMode l)

/-- General constant-viscosity Ekman layer profile
$\psi(z) = A \exp\left(\frac{(1 + i)z}{l}\right) + B \exp\left(-\frac{(1 + i)z}{l}\right)$
$+ \psi_g$. -/
noncomputable def ekmanLayerAnsatz (l : ℝ) (A B ψ_g : ℂ) (z : ℝ) : ℂ :=
  A * ekmanMode l z + B * ekmanMode l (-z) + ψ_g

/-- Definitional unfolding of `ekmanLayerAnsatz`. -/
theorem ekmanLayerAnsatz_def (l : ℝ) (A B ψ_g : ℂ) (z : ℝ) :
    ekmanLayerAnsatz l A B ψ_g z = A * ekmanMode l z + B * ekmanMode l (-z) + ψ_g := by rfl

/-- Evaluation of `ekmanLayerAnsatz` at $z = 0$. -/
@[simp, grind =]
theorem ekmanLayerAnsatz_zero (l : ℝ) (A B ψ_g : ℂ) :
    ekmanLayerAnsatz l A B ψ_g 0 = A + B + ψ_g := by simp [ekmanLayerAnsatz_def]

/-- Exact first derivative of `ekmanLayerAnsatz l A B ψ_g` at $z$. -/
theorem hasDerivAt_ekmanLayerAnsatz (l : ℝ) (A B ψ_g : ℂ) (z : ℝ) :
    HasDerivAt (ekmanLayerAnsatz l A B ψ_g)
      (((1 + Complex.I) / (l : ℂ)) * (A * ekmanMode l z - B * ekmanMode l (-z))) z := by
  have hsum : HasDerivAt (ekmanLayerAnsatz l A B ψ_g)
      (A * (((1 + Complex.I) / (l : ℂ)) * ekmanMode l z) +
        B * (-(((1 + Complex.I) / (l : ℂ)) * ekmanMode l (-z)))) z :=
    (((hasDerivAt_ekmanMode l z).const_mul A).add
      ((hasDerivAt_ekmanMode_neg l z).const_mul B)).add_const ψ_g
  convert hsum using 1; ring

/-- First derivative formula for `ekmanLayerAnsatz`. -/
@[simp, grind =]
theorem deriv_ekmanLayerAnsatz (l : ℝ) (A B ψ_g : ℂ) (z : ℝ) :
    deriv (ekmanLayerAnsatz l A B ψ_g) z =
      ((1 + Complex.I) / (l : ℂ)) * (A * ekmanMode l z - B * ekmanMode l (-z)) :=
  (hasDerivAt_ekmanLayerAnsatz l A B ψ_g z).deriv

/-- Exact second derivative of `ekmanLayerAnsatz l A B ψ_g` at $z$. -/
theorem hasDerivAt_deriv_ekmanLayerAnsatz (l : ℝ) (A B ψ_g : ℂ) (z : ℝ) :
    HasDerivAt (deriv (ekmanLayerAnsatz l A B ψ_g))
      (((2 * Complex.I) / (l : ℂ) ^ 2) * (A * ekmanMode l z + B * ekmanMode l (-z))) z := by
  rw [funext (deriv_ekmanLayerAnsatz l A B ψ_g)]
  have hsub : HasDerivAt
      (fun w ↦ ((1 + Complex.I) / (l : ℂ)) * (A * ekmanMode l w - B * ekmanMode l (-w)))
      (((1 + Complex.I) / (l : ℂ)) *
        (A * (((1 + Complex.I) / (l : ℂ)) * ekmanMode l z) -
          B * (-(((1 + Complex.I) / (l : ℂ)) * ekmanMode l (-z))))) z :=
    (((hasDerivAt_ekmanMode l z).const_mul A).sub
      ((hasDerivAt_ekmanMode_neg l z).const_mul B)).const_mul ((1 + Complex.I) / (l : ℂ))
  convert hsub using 1
  linear_combination
    -((A * ekmanMode l z + B * ekmanMode l (-z)) / (l : ℂ) ^ 2) * Complex.I_sq

/-- Second derivative formula for `ekmanLayerAnsatz`. -/
@[simp, grind =]
theorem deriv_deriv_ekmanLayerAnsatz (l : ℝ) (A B ψ_g : ℂ) (z : ℝ) :
    deriv (deriv (ekmanLayerAnsatz l A B ψ_g)) z =
      (((2 * Complex.I) / (l : ℂ) ^ 2) * (A * ekmanMode l z + B * ekmanMode l (-z))) :=
  (hasDerivAt_deriv_ekmanLayerAnsatz l A B ψ_g z).deriv

/-- Smoothness of `ekmanLayerAnsatz l A B ψ_g` of arbitrary order $n$. -/
theorem contDiff_ekmanLayerAnsatz {n : WithTop ℕ∞} (l : ℝ) (A B ψ_g : ℂ) :
    ContDiff ℝ n (ekmanLayerAnsatz l A B ψ_g) :=
  ((contDiff_const.mul (contDiff_ekmanMode l)).add
    (contDiff_const.mul ((contDiff_ekmanMode l).comp contDiff_neg))).add contDiff_const

/-- Differentiability of `ekmanLayerAnsatz l A B ψ_g` on all of $\mathbb{R}$. -/
theorem differentiable_ekmanLayerAnsatz (l : ℝ) (A B ψ_g : ℂ) :
    Differentiable ℝ (ekmanLayerAnsatz l A B ψ_g) :=
  fun z ↦ (hasDerivAt_ekmanLayerAnsatz l A B ψ_g z).differentiableAt

/-- Continuity of `ekmanLayerAnsatz l A B ψ_g` on all of $\mathbb{R}$. -/
theorem continuous_ekmanLayerAnsatz (l : ℝ) (A B ψ_g : ℂ) :
    Continuous (ekmanLayerAnsatz l A B ψ_g) :=
  Differentiable.continuous (differentiable_ekmanLayerAnsatz l A B ψ_g)

/-- Scaled flux identity $l^2 \psi'(z) = (1 + i) l (A e^{(1+i)z/l} - B e^{-(1+i)z/l})$ for a
constant-viscosity layer profile when $l \neq 0$. -/
theorem sq_mul_deriv_ekmanLayerAnsatz {l : ℝ} (hl : l ≠ 0) (A B ψ_g : ℂ) (z : ℝ) :
    (l : ℂ) ^ 2 * deriv (ekmanLayerAnsatz l A B ψ_g) z =
      (1 + Complex.I) * (l : ℂ) * (A * ekmanMode l z - B * ekmanMode l (-z)) := by
  have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  rw [deriv_ekmanLayerAnsatz]; field_simp

/-- Classical solution predicate for the constant-viscosity Ekman layer ODE
$l^2 \psi''(z) - 2i(\psi(z) - \psi_g) = 0$ on a set $s \subseteq \mathbb{R}$, with explicit first-
and second-derivative differentiability guards. -/
def IsConstantLayerSolutionOn (l : ℝ) (ψ_g : ℂ) (ψ : ℝ → ℂ) (s : Set ℝ) : Prop :=
  ∀ z ∈ s, DifferentiableAt ℝ ψ z ∧ DifferentiableAt ℝ (deriv ψ) z ∧
    (l : ℂ) ^ 2 * deriv (deriv ψ) z - 2 * Complex.I * (ψ z - ψ_g) = 0

/-- Definitional unfolding of `IsConstantLayerSolutionOn`. -/
theorem isConstantLayerSolutionOn_def (l : ℝ) (ψ_g : ℂ) (ψ : ℝ → ℂ) (s : Set ℝ) :
    IsConstantLayerSolutionOn l ψ_g ψ s =
      ∀ z ∈ s, DifferentiableAt ℝ ψ z ∧ DifferentiableAt ℝ (deriv ψ) z ∧
        (l : ℂ) ^ 2 * deriv (deriv ψ) z - 2 * Complex.I * (ψ z - ψ_g) = 0 := by rfl

/-- Logical characterization of `IsConstantLayerSolutionOn`. -/
theorem isConstantLayerSolutionOn_iff {l : ℝ} {ψ_g : ℂ} {ψ : ℝ → ℂ} {s : Set ℝ} :
    IsConstantLayerSolutionOn l ψ_g ψ s ↔
      ∀ z ∈ s, DifferentiableAt ℝ ψ z ∧ DifferentiableAt ℝ (deriv ψ) z ∧
        (l : ℂ) ^ 2 * deriv (deriv ψ) z - 2 * Complex.I * (ψ z - ψ_g) = 0 := by rfl

/-- `IsConstantLayerSolutionOn` holds vacuously on the empty set. -/
@[simp]
theorem isConstantLayerSolutionOn_empty (l : ℝ) (ψ_g : ℂ) (ψ : ℝ → ℂ) :
    IsConstantLayerSolutionOn l ψ_g ψ ∅ := by simp [isConstantLayerSolutionOn_iff]

/-- Monotonicity of `IsConstantLayerSolutionOn` under shrinking the domain set. -/
theorem IsConstantLayerSolutionOn.mono {l : ℝ} {ψ_g : ℂ} {ψ : ℝ → ℂ} {s t : Set ℝ}
    (h : IsConstantLayerSolutionOn l ψ_g ψ t) (hst : s ⊆ t) :
    IsConstantLayerSolutionOn l ψ_g ψ s :=
  fun z hz ↦ h z (hst hz)

/-- Congruence of `IsConstantLayerSolutionOn` for two functions agreeing on an open set $s$. -/
theorem IsConstantLayerSolutionOn.congr {l : ℝ} {ψ_g : ℂ} {ψ₁ ψ₂ : ℝ → ℂ} {s : Set ℝ}
    (hs : IsOpen s) (h : IsConstantLayerSolutionOn l ψ_g ψ₁ s) (heq : ∀ z ∈ s, ψ₁ z = ψ₂ z) :
    IsConstantLayerSolutionOn l ψ_g ψ₂ s := by
  intro z hz
  have hnhds : ψ₁ =ᶠ[nhds z] ψ₂ := by filter_upwards [hs.mem_nhds hz] with w hw using heq w hw
  have hd_nhds : deriv ψ₁ =ᶠ[nhds z] deriv ψ₂ := by
    filter_upwards [hs.mem_nhds hz] with w hw
    exact (Filter.eventuallyEq_of_mem (hs.mem_nhds hw) fun x hx ↦ heq x hx).deriv_eq
  obtain ⟨hd1, hd2, hode⟩ := h z hz
  refine ⟨hd1.congr_of_eventuallyEq hnhds.symm, hd2.congr_of_eventuallyEq hd_nhds.symm, ?_⟩
  rwa [← hd_nhds.deriv_eq, ← heq z hz]

/-- On an open set $s$ where $K(z) = l^2$ with $l \neq 0$, `IsConstantLayerSolutionOn l ψ_g ψ s`
is equivalent to `IsComplexEkmanSolutionOn K ψ_g ψ s`. -/
theorem isConstantLayerSolutionOn_iff_isComplexEkmanSolutionOn
    {l : ℝ} {K : ℝ → ℝ} {ψ_g : ℂ} {ψ : ℝ → ℂ} {s : Set ℝ}
    (hs : IsOpen s) (hl : l ≠ 0) (hK : ∀ z ∈ s, K z = l ^ 2) :
    IsConstantLayerSolutionOn l ψ_g ψ s ↔ IsComplexEkmanSolutionOn K ψ_g ψ s := by
  have hl2 : (l : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hl)
  constructor
  · intro h z hz
    obtain ⟨hd1, hd2, hode⟩ := h z hz
    have hnhds : (fun w ↦ (K w : ℂ) * deriv ψ w) =ᶠ[nhds z] fun w ↦ (l : ℂ) ^ 2 * deriv ψ w := by
      filter_upwards [hs.mem_nhds hz] with w hw; simp [hK w hw]
    have hd_prod := (hd2.hasDerivAt.const_mul ((l : ℂ) ^ 2)).congr_of_eventuallyEq hnhds
    exact ⟨hd1, hd_prod.differentiableAt, by rwa [hd_prod.deriv]⟩
  · intro h z hz
    obtain ⟨hd1, hd_prod, hode⟩ := h z hz
    have hnhds : (fun w ↦ ((l : ℂ) ^ 2)⁻¹ * ((K w : ℂ) * deriv ψ w)) =ᶠ[nhds z] deriv ψ := by
      filter_upwards [hs.mem_nhds hz] with w hw; simp [hK w hw, inv_mul_cancel_left₀ hl2]
    have hd2 := (hd_prod.hasDerivAt.const_mul ((l : ℂ) ^ 2)⁻¹).congr_of_eventuallyEq hnhds.symm
    exact ⟨hd1, hd2.differentiableAt, by rw [hd2.deriv, mul_inv_cancel_left₀ hl2]; exact hode⟩

/-- Every profile `ekmanLayerAnsatz l A B ψ_g` with $l \neq 0$ solves the constant-layer Ekman
equation on any set $s \subseteq \mathbb{R}$. -/
theorem isConstantLayerSolutionOn_ekmanLayerAnsatz
    {l : ℝ} (hl : l ≠ 0) (A B ψ_g : ℂ) (s : Set ℝ) :
    IsConstantLayerSolutionOn l ψ_g (ekmanLayerAnsatz l A B ψ_g) s := by
  have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  intro z _
  refine ⟨(hasDerivAt_ekmanLayerAnsatz l A B ψ_g z).differentiableAt,
    (hasDerivAt_deriv_ekmanLayerAnsatz l A B ψ_g z).differentiableAt, ?_⟩
  rw [deriv_deriv_ekmanLayerAnsatz, ekmanLayerAnsatz_def]; field_simp; ring

private lemma is_const_on_open_convex {F : ℝ → ℂ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (hF : ∀ z ∈ s, HasDerivAt F 0 z)
    {z z₀ : ℝ} (hz : z ∈ s) (hz₀ : z₀ ∈ s) : F z = F z₀ := by
  have hdiff : DifferentiableOn ℝ F s :=
    fun w hw ↦ (hF w hw).differentiableAt.differentiableWithinAt
  have hfderiv : ∀ w ∈ s, fderivWithin ℝ F s w = 0 := fun w hw ↦ by
    rw [fderivWithin_eq_fderiv (hs_open.uniqueDiffWithinAt hw) (hF w hw).differentiableAt]
    simp [(hF w hw).hasFDerivAt.fderiv]
  exact Convex.is_const_of_fderivWithin_eq_zero hs_conv hdiff hfderiv hz hz₀

/-- Complete classification of classical solutions to the constant-layer Ekman ODE on any nonempty
open convex set $s \subseteq \mathbb{R}$ for $l > 0$: $\psi$ solves
$l^2 \psi'' - 2i(\psi - \psi_g) = 0$ on $s$ if and only if there exists a unique pair of complex
amplitudes $(A, B)$ such that $\psi(z) = A e^{(1 + i)z / l} + B e^{-(1 + i)z / l} + \psi_g$ for all
$z \in s$. -/
theorem isConstantLayerSolutionOn_iff_existsUnique_ansatz
    {l : ℝ} (hl : 0 < l) (ψ_g : ℂ) {ψ : ℝ → ℂ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (hs_ne : s.Nonempty) :
    IsConstantLayerSolutionOn l ψ_g ψ s ↔
      ∃! p : ℂ × ℂ, ∀ z ∈ s, ψ z = ekmanLayerAnsatz l p.1 p.2 ψ_g z := by
  have hl_ne : l ≠ 0 := hl.ne'
  have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl_ne
  have hl2 : (l : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hlC
  let ω : ℂ := (1 + Complex.I) / (l : ℂ)
  have h1I_ne : (1 : ℂ) + Complex.I ≠ 0 := fun h0 ↦ by
    have hre := congr_arg Complex.re h0; norm_num at hre
  have hω_ne : ω ≠ 0 := div_ne_zero h1I_ne hlC
  have h2ω_ne : 2 * ω ≠ 0 := mul_ne_zero two_ne_zero hω_ne
  have hω_sq : ω ^ 2 = (2 * Complex.I) / (l : ℂ) ^ 2 := by
    dsimp [ω]; linear_combination (1 / (l : ℂ) ^ 2) * Complex.I_sq
  have hunique : ∀ p q : ℂ × ℂ,
      (∀ z ∈ s, ekmanLayerAnsatz l p.1 p.2 ψ_g z = ekmanLayerAnsatz l q.1 q.2 ψ_g z) →
      p = q := by
    intro p q hpq
    obtain ⟨z₀, hz₀⟩ := hs_ne
    have hval := hpq z₀ hz₀
    have hder : deriv (ekmanLayerAnsatz l p.1 p.2 ψ_g) z₀ =
        deriv (ekmanLayerAnsatz l q.1 q.2 ψ_g) z₀ :=
      (Filter.eventuallyEq_of_mem (hs_open.mem_nhds hz₀) fun z hz ↦ hpq z hz).deriv_eq
    rw [ekmanLayerAnsatz_def, ekmanLayerAnsatz_def, add_left_inj] at hval
    rw [deriv_ekmanLayerAnsatz, deriv_ekmanLayerAnsatz] at hder
    have hsub := mul_left_cancel₀ hω_ne hder
    have hp1_mul : 2 * (p.1 * ekmanMode l z₀) = 2 * (q.1 * ekmanMode l z₀) := by
      linear_combination hval + hsub
    have hp2_mul : 2 * (p.2 * ekmanMode l (-z₀)) = 2 * (q.2 * ekmanMode l (-z₀)) := by
      linear_combination hval - hsub
    exact Prod.ext
      (mul_right_cancel₀ (ekmanMode_ne_zero l z₀) (mul_left_cancel₀ two_ne_zero hp1_mul))
      (mul_right_cancel₀ (ekmanMode_ne_zero l (-z₀)) (mul_left_cancel₀ two_ne_zero hp2_mul))
  constructor
  · intro hsol
    obtain ⟨z₀, hz₀⟩ := hs_ne
    let P : ℝ → ℂ := fun z ↦ ekmanMode l (-z) * (deriv ψ z + ω * (ψ z - ψ_g))
    let Q : ℝ → ℂ := fun z ↦ ekmanMode l z * (deriv ψ z - ω * (ψ z - ψ_g))
    have hdd : ∀ z ∈ s, deriv (deriv ψ) z = ω ^ 2 * (ψ z - ψ_g) := fun z hz ↦ by
      have hode := sub_eq_zero.mp (hsol z hz).2.2
      rw [hω_sq]; apply mul_left_cancel₀ hl2; rw [hode]; field_simp
    have hP_deriv : ∀ z ∈ s, HasDerivAt P 0 z := fun z hz ↦ by
      obtain ⟨hd1, hd2, _⟩ := hsol z hz
      have hmul : HasDerivAt P
          ((-(ω * ekmanMode l (-z))) * (deriv ψ z + ω * (ψ z - ψ_g)) +
            ekmanMode l (-z) * (deriv (deriv ψ) z + ω * deriv ψ z)) z :=
        (hasDerivAt_ekmanMode_neg l z).mul
          (hd2.hasDerivAt.add ((hd1.hasDerivAt.sub_const ψ_g).const_mul ω))
      convert hmul using 1; rw [hdd z hz]; ring
    have hQ_deriv : ∀ z ∈ s, HasDerivAt Q 0 z := fun z hz ↦ by
      obtain ⟨hd1, hd2, _⟩ := hsol z hz
      have hmul : HasDerivAt Q
          ((ω * ekmanMode l z) * (deriv ψ z - ω * (ψ z - ψ_g)) +
            ekmanMode l z * (deriv (deriv ψ) z - ω * deriv ψ z)) z :=
        (hasDerivAt_ekmanMode l z).mul
          (hd2.hasDerivAt.sub ((hd1.hasDerivAt.sub_const ψ_g).const_mul ω))
      convert hmul using 1; rw [hdd z hz]; ring
    let A : ℂ := P z₀ / (2 * ω)
    let B : ℂ := -Q z₀ / (2 * ω)
    have h2ωA : 2 * ω * A = P z₀ := mul_div_cancel₀ _ h2ω_ne
    have h2ωB : 2 * ω * B = -Q z₀ := mul_div_cancel₀ _ h2ω_ne
    have hex : ∀ z ∈ s, ψ z = ekmanLayerAnsatz l A B ψ_g z := fun z hz ↦ by
      have hPz : deriv ψ z + ω * (ψ z - ψ_g) = P z₀ * ekmanMode l z := by
        calc
          deriv ψ z + ω * (ψ z - ψ_g) = ekmanMode l z * P z := by
            dsimp [P]; rw [← mul_assoc, ekmanMode_mul_neg, one_mul]
          _ = P z₀ * ekmanMode l z := by
            rw [is_const_on_open_convex hs_open hs_conv hP_deriv hz hz₀, mul_comm]
      have hQz : deriv ψ z - ω * (ψ z - ψ_g) = Q z₀ * ekmanMode l (-z) := by
        calc
          deriv ψ z - ω * (ψ z - ψ_g) = ekmanMode l (-z) * Q z := by
            dsimp [Q]; rw [← mul_assoc, ekmanMode_neg_mul, one_mul]
          _ = Q z₀ * ekmanMode l (-z) := by
            rw [is_const_on_open_convex hs_open hs_conv hQ_deriv hz hz₀, mul_comm]
      have hdiff : 2 * ω * (ψ z - ψ_g) = P z₀ * ekmanMode l z - Q z₀ * ekmanMode l (-z) := by
        linear_combination hPz - hQz
      rw [ekmanLayerAnsatz_def]; apply mul_left_cancel₀ h2ω_ne
      linear_combination hdiff - ekmanMode l z * h2ωA - ekmanMode l (-z) * h2ωB
    exact ⟨(A, B), hex, fun q hq ↦ hunique q (A, B) fun z hz ↦ (hq z hz).symm.trans (hex z hz)⟩
  · rintro ⟨p, hp, _⟩
    exact (isConstantLayerSolutionOn_ekmanLayerAnsatz hl_ne p.1 p.2 ψ_g s).congr hs_open
      fun z hz ↦ (hp z hz).symm

/-- For $l > 0$, the decaying Ekman mode $\exp(-(1 + i)z / l)$ converges to $0$ as
$z \to \infty$. -/
theorem tendsto_ekmanMode_neg_atTop {l : ℝ} (hl : 0 < l) :
    Filter.Tendsto (fun z ↦ ekmanMode l (-z)) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun z ↦ ‖ekmanMode l (-z)‖) = fun z ↦ Real.exp (-(z / l)) := by
    ext z; rw [norm_ekmanMode, neg_div]
  rw [hnorm]
  exact Real.tendsto_exp_atBot.comp
    (Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.atTop_div_const hl))

/-- For $l > 0$, the norm of the growing Ekman mode $\exp((1 + i)z / l)$ diverges to $+\infty$ as
$z \to \infty$. -/
theorem tendsto_norm_ekmanMode_atTop {l : ℝ} (hl : 0 < l) :
    Filter.Tendsto (fun z ↦ ‖ekmanMode l z‖) Filter.atTop Filter.atTop := by
  rw [funext (norm_ekmanMode l)]
  exact Real.tendsto_exp_atTop.comp (Filter.tendsto_id.atTop_div_const hl)

/-- High-altitude radiation criterion: for $l > 0$, a constant-viscosity Ekman profile
$C e^{(1 + i)z / l} + D e^{-(1 + i)z / l} + \psi_g$ converges to $\psi_g$ as $z \to \infty$ if and
only if the growing-mode coefficient $C$ vanishes. -/
theorem tendsto_ekmanLayerAnsatz_atTop_iff {l : ℝ} (hl : 0 < l) (C D ψ_g : ℂ) :
    Filter.Tendsto (ekmanLayerAnsatz l C D ψ_g) Filter.atTop (nhds ψ_g) ↔ C = 0 := by
  have hD : Filter.Tendsto (fun z ↦ D * ekmanMode l (-z) + ψ_g) Filter.atTop (nhds ψ_g) := by
    simpa using ((tendsto_ekmanMode_neg_atTop hl).const_mul D).add_const ψ_g
  constructor
  · intro h
    have hfun : (fun z ↦ ekmanLayerAnsatz l C D ψ_g z - (D * ekmanMode l (-z) + ψ_g)) =
        fun z ↦ C * ekmanMode l z := by ext z; rw [ekmanLayerAnsatz_def]; ring
    have hC_zero : Filter.Tendsto (fun z ↦ C * ekmanMode l z) Filter.atTop (nhds 0) := by
      simpa [hfun] using h.sub hD
    have hnorm_zero : Filter.Tendsto (fun z ↦ ‖C * ekmanMode l z‖) Filter.atTop (nhds 0) := by
      simpa using hC_zero.norm
    have hle : ∀ᶠ z : ℝ in Filter.atTop, ‖C‖ ≤ ‖C * ekmanMode l z‖ := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with z hz
      rw [norm_mul, norm_ekmanMode]
      nlinarith [norm_nonneg C, Real.one_le_exp (div_nonneg hz hl.le)]
    exact norm_le_zero_iff.mp (ge_of_tendsto hnorm_zero hle)
  · rintro rfl
    have hfun : ekmanLayerAnsatz l 0 D ψ_g = fun z ↦ D * ekmanMode l (-z) + ψ_g := by
      ext z; simp [ekmanLayerAnsatz_def]
    rwa [hfun]

/-! ### Genuine weak formulation and integration-by-parts infrastructure -/

/-- Space of Ekman test functions: complex-valued $C^1$ functions on $\mathbb{R}$ whose
topological support is compact and strictly contained in $(0, \infty)$. -/
def IsEkmanTestFunction (φ : ℝ → ℂ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Set.Ioi 0

/-- Definitional unfolding of `IsEkmanTestFunction`. -/
theorem isEkmanTestFunction_def (φ : ℝ → ℂ) :
    IsEkmanTestFunction φ = (ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Set.Ioi 0) := by
  rfl

/-- Logical characterization of `IsEkmanTestFunction`. -/
@[grind =]
theorem isEkmanTestFunction_iff {φ : ℝ → ℂ} :
    IsEkmanTestFunction φ ↔ ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Set.Ioi 0 := by rfl

/-- $C^1$ regularity of an `IsEkmanTestFunction`. -/
theorem IsEkmanTestFunction.contDiff {φ : ℝ → ℂ} (hφ : IsEkmanTestFunction φ) :
    ContDiff ℝ 1 φ := hφ.1

/-- Compact support of an `IsEkmanTestFunction`. -/
theorem IsEkmanTestFunction.hasCompactSupport {φ : ℝ → ℂ} (hφ : IsEkmanTestFunction φ) :
    HasCompactSupport φ := hφ.2.1

/-- Strict positive support inclusion $\mathrm{tsupport}(\varphi) \subseteq (0, \infty)$ of an
`IsEkmanTestFunction`. -/
theorem IsEkmanTestFunction.tsupport_subset_Ioi {φ : ℝ → ℂ} (hφ : IsEkmanTestFunction φ) :
    tsupport φ ⊆ Set.Ioi 0 := hφ.2.2

/-- Every `IsEkmanTestFunction` vanishes on $(-\infty, 0]$. -/
theorem IsEkmanTestFunction.eq_zero_of_nonpos {φ : ℝ → ℂ} (hφ : IsEkmanTestFunction φ)
    {z : ℝ} (hz : z ≤ 0) : φ z = 0 := by
  by_contra hne
  exact lt_irrefl 0 (lt_of_lt_of_le (hφ.2.2 (subset_tsupport φ hne)) hz)

/-- Every `IsEkmanTestFunction` vanishes at $z = 0$. -/
theorem IsEkmanTestFunction.eval_zero {φ : ℝ → ℂ} (hφ : IsEkmanTestFunction φ) : φ 0 = 0 :=
  hφ.eq_zero_of_nonpos le_rfl

/-- Every `IsEkmanTestFunction` vanishes at $0$ and vanishes identically above some positive
cutoff height $R > 0$. -/
theorem IsEkmanTestFunction.exists_pos_lt_and_gt_eq_zero {φ : ℝ → ℂ}
    (hφ : IsEkmanTestFunction φ) :
    φ 0 = 0 ∧ ∃ R > 0, ∀ z ≥ R, φ z = 0 := by
  refine ⟨hφ.eval_zero, ?_⟩
  obtain ⟨M, hM⟩ := hφ.2.1.isCompact.bddAbove
  refine ⟨max 1 (M + 1), by positivity, fun z hz ↦ ?_⟩
  by_contra hne
  exact lt_irrefl M (lt_of_lt_of_le
    (lt_of_lt_of_le (lt_add_one M) ((le_max_right 1 (M + 1)).trans hz))
    (hM (subset_tsupport φ hne)))

/-- Every `IsEkmanTestFunction` has topological support strictly contained inside a compact
subinterval $(a, b) \Subset (0, \infty)$, so both $\varphi$ and $\varphi'$ vanish outside
$(a, b)$. -/
theorem IsEkmanTestFunction.exists_Ioo_support {φ : ℝ → ℂ} (hφ : IsEkmanTestFunction φ) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ tsupport φ ⊆ Set.Ioo a b ∧
      ∀ z ∉ Set.Ioo a b, φ z = 0 ∧ deriv φ z = 0 := by
  have hvanish : ∀ z ∉ tsupport φ, φ z = 0 ∧ deriv φ z = 0 := fun z hz ↦ by
    have hev : φ =ᶠ[nhds z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
    exact ⟨hev.eq_of_nhds, by simpa using hev.deriv_eq⟩
  rcases (tsupport φ).eq_empty_or_nonempty with hemp | hne
  · exact ⟨1, 2, zero_lt_one, one_lt_two, by simp [hemp], fun z _ ↦ hvanish z (by simp [hemp])⟩
  · obtain ⟨m, hm_mem, hm_le⟩ := hφ.2.1.isCompact.exists_isLeast hne
    obtain ⟨M, hM_mem, hM_ge⟩ := hφ.2.1.isCompact.exists_isGreatest hne
    have hm_pos : 0 < m := hφ.2.2 hm_mem
    have hmM : m ≤ M := hm_le hM_mem
    have hsub : tsupport φ ⊆ Set.Ioo (m / 2) (M + 1) := fun z hz ↦
      ⟨lt_of_lt_of_le (half_lt_self hm_pos) (hm_le hz), lt_of_le_of_lt (hM_ge hz) (lt_add_one M)⟩
    exact ⟨m / 2, M + 1, half_pos hm_pos, by linarith, hsub,
      fun z hz ↦ hvanish z fun hz_ts ↦ hz (hsub hz_ts)⟩

/-- Finite-cutoff reduction for any `IsEkmanTestFunction`: there exists $R_0 > 0$ such that for
every $R \ge R_0$ and any coefficient functions $A, B : \mathbb{R} \to \mathbb{C}$, the improper
domain $(0, \infty)$ in both `IntegrableOn` and the Lebesgue integral of
$A(z)\varphi'(z) + B(z)\varphi(z)$ reduces to the bounded interval $(0, R]$ and `0..R`. -/
theorem IsEkmanTestFunction.exists_cutoff {φ : ℝ → ℂ} (hφ : IsEkmanTestFunction φ) :
    ∃ R₀ > 0, (∀ z ≥ R₀, φ z = 0 ∧ deriv φ z = 0) ∧
      ∀ ⦃R : ℝ⦄, R₀ ≤ R → ∀ A B : ℝ → ℂ,
        (MeasureTheory.IntegrableOn (fun z ↦ A z * deriv φ z + B z * φ z) (Set.Ioi 0) ↔
          MeasureTheory.IntegrableOn (fun z ↦ A z * deriv φ z + B z * φ z) (Set.Ioc 0 R)) ∧
        (∫ z in Set.Ioi 0, (A z * deriv φ z + B z * φ z)) =
          ∫ z in (0 : ℝ)..R, (A z * deriv φ z + B z * φ z) := by
  obtain ⟨a, b, ha, hab, _, hvanish⟩ := hφ.exists_Ioo_support
  have hb_pos : 0 < b := lt_trans ha hab
  refine ⟨b, hb_pos, fun z hz ↦ hvanish z fun hoo ↦ not_lt_of_ge hz hoo.2, ?_⟩
  intro R hR A B
  have hR_nonneg : 0 ≤ R := le_trans hb_pos.le hR
  let g : ℝ → ℂ := fun z ↦ A z * deriv φ z + B z * φ z
  have hind : (Set.Ioi 0).indicator g = (Set.Ioc 0 R).indicator g := by
    ext z
    by_cases hz_oc : z ∈ Set.Ioc 0 R
    · rw [Set.indicator_of_mem hz_oc.1, Set.indicator_of_mem hz_oc]
    · rw [Set.indicator_of_notMem hz_oc]
      by_cases hz_oi : z ∈ Set.Ioi 0
      · rw [Set.indicator_of_mem hz_oi]
        have hz_gt : R < z := lt_of_not_ge fun hle ↦ hz_oc ⟨hz_oi, hle⟩
        obtain ⟨hφ0, hdφ0⟩ := hvanish z fun hoo ↦ not_lt_of_ge (hR.trans hz_gt.le) hoo.2
        simp [g, hφ0, hdφ0]
      · exact Set.indicator_of_notMem hz_oi g
  refine ⟨?_, ?_⟩
  · rw [← MeasureTheory.integrable_indicator_iff measurableSet_Ioi, hind,
      MeasureTheory.integrable_indicator_iff measurableSet_Ioc]
  · rw [← MeasureTheory.integral_indicator measurableSet_Ioi, hind,
      MeasureTheory.integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le hR_nonneg]

/-- Weak formulation of the non-dimensional Ekman equation $(K\psi')' - 2i(\psi - \psi_g) = 0$ on
$[0, \infty)$: $\psi$ is continuous on $[0, \infty)$ and for every compactly supported $C^1$ test
function $\varphi$ on $(0, \infty)$, the weak integrand $K\psi'\varphi' + 2i(\psi - \psi_g)\varphi$
is integrable on $(0, \infty)$ with zero integral. -/
def IsWeakEkmanSolution (K : ℝ → ℝ) (ψ_g : ℂ) (ψ : ℝ → ℂ) : Prop :=
  ContinuousOn ψ (Set.Ici 0) ∧
    ∀ φ : ℝ → ℂ, IsEkmanTestFunction φ →
      MeasureTheory.IntegrableOn
        (fun z ↦ (K z : ℂ) * deriv ψ z * deriv φ z + 2 * Complex.I * (ψ z - ψ_g) * φ z)
        (Set.Ioi 0) ∧
      (∫ z in Set.Ioi 0,
        ((K z : ℂ) * deriv ψ z * deriv φ z + 2 * Complex.I * (ψ z - ψ_g) * φ z)) = 0

/-- Definitional unfolding of `IsWeakEkmanSolution`. -/
theorem isWeakEkmanSolution_def (K : ℝ → ℝ) (ψ_g : ℂ) (ψ : ℝ → ℂ) :
    IsWeakEkmanSolution K ψ_g ψ =
      (ContinuousOn ψ (Set.Ici 0) ∧
        ∀ φ : ℝ → ℂ, IsEkmanTestFunction φ →
          MeasureTheory.IntegrableOn
            (fun z ↦ (K z : ℂ) * deriv ψ z * deriv φ z + 2 * Complex.I * (ψ z - ψ_g) * φ z)
            (Set.Ioi 0) ∧
          (∫ z in Set.Ioi 0,
            ((K z : ℂ) * deriv ψ z * deriv φ z +
              2 * Complex.I * (ψ z - ψ_g) * φ z)) = 0) := by rfl

/-- Logical characterization of `IsWeakEkmanSolution`. -/
theorem isWeakEkmanSolution_iff {K : ℝ → ℝ} {ψ_g : ℂ} {ψ : ℝ → ℂ} :
    IsWeakEkmanSolution K ψ_g ψ ↔
      ContinuousOn ψ (Set.Ici 0) ∧
        ∀ φ : ℝ → ℂ, IsEkmanTestFunction φ →
          MeasureTheory.IntegrableOn
            (fun z ↦ (K z : ℂ) * deriv ψ z * deriv φ z + 2 * Complex.I * (ψ z - ψ_g) * φ z)
            (Set.Ioi 0) ∧
          (∫ z in Set.Ioi 0,
            ((K z : ℂ) * deriv ψ z * deriv φ z +
              2 * Complex.I * (ψ z - ψ_g) * φ z)) = 0 := by rfl

/-- Continuity on $[0, \infty)$ extracted from `IsWeakEkmanSolution`. -/
theorem IsWeakEkmanSolution.continuousOn {K : ℝ → ℝ} {ψ_g : ℂ} {ψ : ℝ → ℂ}
    (h : IsWeakEkmanSolution K ψ_g ψ) : ContinuousOn ψ (Set.Ici 0) := h.1

/-- Integrability of the weak Ekman pairing against any `IsEkmanTestFunction`. -/
theorem IsWeakEkmanSolution.integrableOn {K : ℝ → ℝ} {ψ_g : ℂ} {ψ φ : ℝ → ℂ}
    (h : IsWeakEkmanSolution K ψ_g ψ) (hφ : IsEkmanTestFunction φ) :
    MeasureTheory.IntegrableOn
      (fun z ↦ (K z : ℂ) * deriv ψ z * deriv φ z + 2 * Complex.I * (ψ z - ψ_g) * φ z)
      (Set.Ioi 0) := (h.2 φ hφ).1

/-- Vanishing of the weak Ekman integral against any `IsEkmanTestFunction`. -/
theorem IsWeakEkmanSolution.integral_eq_zero {K : ℝ → ℝ} {ψ_g : ℂ} {ψ φ : ℝ → ℂ}
    (h : IsWeakEkmanSolution K ψ_g ψ) (hφ : IsEkmanTestFunction φ) :
    (∫ z in Set.Ioi 0,
      ((K z : ℂ) * deriv ψ z * deriv φ z + 2 * Complex.I * (ψ z - ψ_g) * φ z)) = 0 :=
  (h.2 φ hφ).2

/-- Interval integration-by-parts identity for `ekmanLayerAnsatz`: for $l \neq 0$, $a \le b$, and
any $C^1$ function $\varphi : \mathbb{R} \to \mathbb{C}$, integrating
$l^2 \psi' \varphi' + 2i(\psi - \psi_g)\varphi$ over $[a, b]$ yields the boundary flux difference
$l^2(\psi'(b)\varphi(b) - \psi'(a)\varphi(a))$. -/
theorem intervalIntegral_ekmanLayerAnsatz_ibp {l : ℝ} (hl : l ≠ 0) (A B ψ_g : ℂ)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) {a b : ℝ} (hab : a ≤ b) :
    (∫ z in a..b,
      (((l : ℂ) ^ 2) * deriv (ekmanLayerAnsatz l A B ψ_g) z * deriv φ z +
        2 * Complex.I * (ekmanLayerAnsatz l A B ψ_g z - ψ_g) * φ z)) =
      ((l : ℂ) ^ 2) *
        (deriv (ekmanLayerAnsatz l A B ψ_g) b * φ b -
          deriv (ekmanLayerAnsatz l A B ψ_g) a * φ a) := by
  let ψ := ekmanLayerAnsatz l A B ψ_g
  let F : ℝ → ℂ := fun z ↦ ((l : ℂ) ^ 2) * deriv ψ z * φ z
  let f' : ℝ → ℂ := fun z ↦
    ((l : ℂ) ^ 2) * deriv ψ z * deriv φ z + 2 * Complex.I * (ψ z - ψ_g) * φ z
  obtain ⟨hφ_diff, hφ'_cont⟩ := contDiff_one_iff_deriv.mp hφ
  have hdψ_cont : Continuous (deriv ψ) :=
    Differentiable.continuous fun z ↦
      (hasDerivAt_deriv_ekmanLayerAnsatz l A B ψ_g z).differentiableAt
  have hF_cont : Continuous F := (continuous_const.mul hdψ_cont).mul hφ_diff.continuous
  have hf'_cont : Continuous f' :=
    ((continuous_const.mul hdψ_cont).mul hφ'_cont).add
      ((continuous_const.mul ((continuous_ekmanLayerAnsatz l A B ψ_g).sub continuous_const)).mul
        hφ_diff.continuous)
  have hderiv : ∀ z ∈ Set.Ioo a b, HasDerivAt F (f' z) z := fun z _ ↦ by
    have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
    have hd1 : HasDerivAt (fun w ↦ ((l : ℂ) ^ 2) * deriv ψ w)
        (2 * Complex.I * (ψ z - ψ_g)) z := by
      convert (hasDerivAt_deriv_ekmanLayerAnsatz l A B ψ_g z).const_mul ((l : ℂ) ^ 2) using 1
      dsimp [ψ]; rw [ekmanLayerAnsatz_def]; field_simp; ring
    have hmul : HasDerivAt F
        ((2 * Complex.I * (ψ z - ψ_g)) * φ z + (((l : ℂ) ^ 2) * deriv ψ z) * deriv φ z) z :=
      hd1.mul (hφ_diff z).hasDerivAt
    convert hmul using 1; dsimp [f']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF_cont.continuousOn hderiv
    (hf'_cont.intervalIntegrable a b)]
  dsimp [F]; ring

/-- Elementary compactly supported $C^1$ quartic bump function centered at $c$ with half-width
$\delta$: $\varphi(z) = (1 - ((z - c) / \delta)^2)^2$ for $|z - c| \le \delta$ and $0$ otherwise. -/
noncomputable def quarticBump (c δ : ℝ) (z : ℝ) : ℂ :=
  if |z - c| ≤ δ then (((1 - ((z - c) / δ) ^ 2) ^ 2 : ℝ) : ℂ) else 0

/-- Definitional unfolding of `quarticBump`. -/
theorem quarticBump_def (c δ z : ℝ) :
    quarticBump c δ z =
      if |z - c| ≤ δ then (((1 - ((z - c) / δ) ^ 2) ^ 2 : ℝ) : ℂ) else 0 := by rfl

/-- At its center $z = c$, `quarticBump c δ c = 1` whenever $\delta > 0$. -/
theorem quarticBump_self {c δ : ℝ} (hδ : 0 < δ) : quarticBump c δ c = 1 := by
  simp [quarticBump_def, hδ.le]

/-- At its center $z = c$, `quarticBump c δ c = 1` whenever $\delta \ge 0$. -/
@[simp, grind =]
theorem quarticBump_self_of_nonneg {c δ : ℝ} (hδ : 0 ≤ δ) : quarticBump c δ c = 1 := by
  simp [quarticBump_def, hδ]

/-- Outside the open interval $(c - \delta, c + \delta)$ (for $|z - c| \ge \delta$ with
$\delta > 0$), `quarticBump c δ z` vanishes. -/
theorem quarticBump_of_abs_sub_ge {c δ z : ℝ} (hδ : 0 < δ) (hz : δ ≤ |z - c|) :
    quarticBump c δ z = 0 := by
  rw [quarticBump_def]
  split_ifs with hle
  · have hsq : ((z - c) / δ) ^ 2 = 1 := by
      rw [div_pow, ← sq_abs, le_antisymm hle hz, div_self (pow_ne_zero 2 hδ.ne')]
    simp [hsq]
  · rfl

private noncomputable def quarticBumpReal (c δ z : ℝ) : ℝ :=
  if |z - c| ≤ δ then (1 - ((z - c) / δ) ^ 2) ^ 2 else 0

private noncomputable def quarticBumpRealDeriv (c δ z : ℝ) : ℝ :=
  if |z - c| ≤ δ then -4 * ((z - c) / δ) * (1 - ((z - c) / δ) ^ 2) / δ else 0

private lemma hasDerivAt_quarticPoly {c δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ (1 - ((w - c) / δ) ^ 2) ^ 2)
      (-4 * ((z - c) / δ) * (1 - ((z - c) / δ) ^ 2) / δ) z := by
  have h1 : HasDerivAt (fun w : ℝ ↦ (w - c) / δ) δ⁻¹ z := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id z).sub_const c).mul_const δ⁻¹
  have hsub := (hasDerivAt_const z (1 : ℝ)).sub (h1.mul h1)
  have h3 := hsub.mul hsub
  convert h3 using 1
  · ext w; simp [sq]
  · simp only [Pi.sub_apply, Pi.mul_apply]
    have hne : δ ≠ 0 := hδ.ne'; field_simp; ring

private lemma hasDerivAt_quarticBumpReal {c δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    HasDerivAt (quarticBumpReal c δ) (quarticBumpRealDeriv c δ z) z := by
  rcases lt_trichotomy |z - c| δ with hlt | heq | hgt
  · have hopen : IsOpen {w : ℝ | |w - c| < δ} :=
      isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
    have hnhds : quarticBumpReal c δ =ᶠ[nhds z] fun w ↦ (1 - ((w - c) / δ) ^ 2) ^ 2 := by
      filter_upwards [hopen.mem_nhds hlt] with w hw
      have hle : |w - c| ≤ δ := hw.le
      simp [quarticBumpReal, hle]
    have hle_z : |z - c| ≤ δ := hlt.le
    rw [show quarticBumpRealDeriv c δ z =
      -4 * ((z - c) / δ) * (1 - ((z - c) / δ) ^ 2) / δ by simp [quarticBumpRealDeriv, hle_z]]
    exact (hasDerivAt_quarticPoly hδ z).congr_of_eventuallyEq hnhds
  · have hsq : ((z - c) / δ) ^ 2 = 1 := by
      rw [div_pow, ← sq_abs, heq, div_self (pow_ne_zero 2 hδ.ne')]
    have hpz : (1 - ((z - c) / δ) ^ 2) ^ 2 = 0 := by simp [hsq]
    have hp'z : -4 * ((z - c) / δ) * (1 - ((z - c) / δ) ^ 2) / δ = 0 := by simp [hsq]
    have hdz : quarticBumpRealDeriv c δ z = 0 := by simp [quarticBumpRealDeriv, heq, hsq]
    have hbz : quarticBumpReal c δ z = 0 := by simp [quarticBumpReal, heq, hsq]
    rw [hdz, hasDerivAt_iff_isLittleO]
    have hpoly0 : HasDerivAt (fun w : ℝ ↦ (1 - ((w - c) / δ) ^ 2) ^ 2) 0 z :=
      hp'z ▸ hasDerivAt_quarticPoly hδ z
    rw [hasDerivAt_iff_isLittleO] at hpoly0
    refine (Asymptotics.isBigO_of_le (nhds z) fun w ↦ ?_).trans_isLittleO hpoly0
    simp only [hbz, hpz, sub_zero, smul_zero]
    unfold quarticBumpReal
    split_ifs
    · exact le_rfl
    · simp only [norm_zero, Real.norm_eq_abs]; positivity
  · have hopen : IsOpen {w : ℝ | δ < |w - c|} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).abs
    have hnhds : quarticBumpReal c δ =ᶠ[nhds z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hgt] with w hw
      have hnle : ¬ |w - c| ≤ δ := not_le_of_gt hw
      simp [quarticBumpReal, hnle]
    have hnle_z : ¬ |z - c| ≤ δ := not_le_of_gt hgt
    rw [show quarticBumpRealDeriv c δ z = 0 by simp [quarticBumpRealDeriv, hnle_z]]
    exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hnhds

private lemma contDiff_quarticBumpReal {c δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 1 (quarticBumpReal c δ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z ↦ (hasDerivAt_quarticBumpReal hδ z).differentiableAt, ?_⟩
  have hderiv_eq : deriv (quarticBumpReal c δ) = quarticBumpRealDeriv c δ :=
    funext fun z ↦ (hasDerivAt_quarticBumpReal hδ z).deriv
  rw [hderiv_eq]
  refine Continuous.if_le (by fun_prop) continuous_const
    ((continuous_id.sub continuous_const).abs) continuous_const fun z hz ↦ ?_
  have hsq : ((z - c) / δ) ^ 2 = 1 := by
    rw [div_pow, ← sq_abs, hz, div_self (pow_ne_zero 2 hδ.ne')]
  simp [hsq]

/-- Outside $(c - \delta, c + \delta)$ (for $|z - c| \ge \delta$ with $\delta > 0$), the derivative
of `quarticBump c δ` vanishes. -/
theorem deriv_quarticBump_of_abs_sub_ge {c δ z : ℝ} (hδ : 0 < δ) (hz : δ ≤ |z - c|) :
    deriv (quarticBump c δ) z = 0 := by
  have heq : quarticBump c δ = fun w ↦ (quarticBumpReal c δ w : ℂ) := by
    ext w; unfold quarticBump quarticBumpReal; split_ifs <;> simp
  have hd : HasDerivAt (quarticBump c δ) ((quarticBumpRealDeriv c δ z : ℝ) : ℂ) z := by
    rw [heq]; exact (hasDerivAt_quarticBumpReal hδ z).ofReal_comp
  rw [hd.deriv]
  unfold quarticBumpRealDeriv
  split_ifs with hle
  · have hsq : ((z - c) / δ) ^ 2 = 1 := by
      rw [div_pow, ← sq_abs, le_antisymm hle hz, div_self (pow_ne_zero 2 hδ.ne')]
    simp [hsq]
  · simp

/-- Topological support of `quarticBump c δ` is contained in $[c - \delta, c + \delta]$. -/
theorem tsupport_quarticBump_subset {c δ : ℝ} :
    tsupport (quarticBump c δ) ⊆ Set.Icc (c - δ) (c + δ) := by
  refine closure_minimal (fun z hz ↦ ?_) isClosed_Icc
  have hle : |z - c| ≤ δ := by
    by_contra hnot; exact hz (by simp [quarticBump_def, hnot])
  rw [abs_sub_le_iff] at hle
  exact ⟨by linarith [hle.2], by linarith [hle.1]⟩

/-- For any $\delta > 0$ and center $c > \delta$, `quarticBump c δ` is a valid
`IsEkmanTestFunction`. -/
theorem isEkmanTestFunction_quarticBump {c δ : ℝ} (hδ : 0 < δ) (hc : δ < c) :
    IsEkmanTestFunction (quarticBump c δ) := by
  have heq : quarticBump c δ = fun w ↦ Complex.ofRealCLM (quarticBumpReal c δ w) := by
    ext w; unfold quarticBump quarticBumpReal; split_ifs <;> simp
  refine ⟨heq ▸ Complex.ofRealCLM.contDiff.comp (contDiff_quarticBumpReal hδ),
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := c - δ) (b := c + δ))
      ((subset_tsupport _).trans tsupport_quarticBump_subset),
    tsupport_quarticBump_subset.trans fun z hz ↦ ?_⟩
  change 0 < z; linarith [hz.1]

/-- Every classical solution of `IsComplexEkmanSolutionOn K ψ_g ψ (Set.Ioi 0)` that is continuous
on $[0, \infty)$ is a weak solution `IsWeakEkmanSolution K ψ_g ψ`. -/
theorem IsComplexEkmanSolutionOn.isWeakEkmanSolution {K : ℝ → ℝ} {ψ_g : ℂ} {ψ : ℝ → ℂ}
    (hsol : IsComplexEkmanSolutionOn K ψ_g ψ (Set.Ioi 0))
    (hcont : ContinuousOn ψ (Set.Ici 0)) :
    IsWeakEkmanSolution K ψ_g ψ := by
  refine ⟨hcont, fun φ hφ ↦ ?_⟩
  obtain ⟨a, b, ha, hab, _, hvanish⟩ := hφ.exists_Ioo_support
  obtain ⟨hφ_diff, hφ'_cont⟩ := contDiff_one_iff_deriv.mp hφ.contDiff
  let g : ℝ → ℂ := fun z ↦
    (K z : ℂ) * deriv ψ z * deriv φ z + 2 * Complex.I * (ψ z - ψ_g) * φ z
  let F : ℝ → ℂ := fun z ↦ ((K z : ℂ) * deriv ψ z) * φ z
  have hIcc_sub : Set.Icc a b ⊆ Set.Ioi 0 := fun z hz ↦ lt_of_lt_of_le ha hz.1
  have hKψ_cont : ContinuousOn (fun z ↦ (K z : ℂ) * deriv ψ z) (Set.Icc a b) :=
    fun z hz ↦ (hsol z (hIcc_sub hz)).2.1.continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (hKψ_cont.mul hφ'_cont.continuousOn).add
      ((continuousOn_const.mul
        ((hcont.mono fun z hz ↦ le_of_lt (hIcc_sub hz)).sub continuousOn_const)).mul
          hφ_diff.continuous.continuousOn)
  have hF_cont : ContinuousOn F (Set.Icc a b) := hKψ_cont.mul hφ_diff.continuous.continuousOn
  have hind_eq : (Set.Ioi 0).indicator g = (Set.Ioc a b).indicator g := by
    ext z
    by_cases hz_oc : z ∈ Set.Ioc a b
    · rw [Set.indicator_of_mem (lt_trans ha hz_oc.1), Set.indicator_of_mem hz_oc]
    · rw [Set.indicator_of_notMem hz_oc]
      by_cases hz_oi : z ∈ Set.Ioi 0
      · rw [Set.indicator_of_mem hz_oi]
        obtain ⟨hφ0, hdφ0⟩ := hvanish z fun hoo ↦ hz_oc ⟨hoo.1, hoo.2.le⟩
        simp [g, hφ0, hdφ0]
      · exact Set.indicator_of_notMem hz_oi g
  have hint_oi : MeasureTheory.IntegrableOn g (Set.Ioi 0) := by
    rw [← MeasureTheory.integrable_indicator_iff measurableSet_Ioi, hind_eq,
      MeasureTheory.integrable_indicator_iff measurableSet_Ioc]
    exact (hg_cont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  refine ⟨hint_oi, ?_⟩
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi, hind_eq,
    MeasureTheory.integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hab.le]
  have hderiv : ∀ z ∈ Set.Ioo a b, HasDerivAt F (g z) z := fun z hz ↦ by
    obtain ⟨_, hdKψ, hode⟩ := hsol z (lt_trans ha hz.1)
    have hd1 : HasDerivAt (fun w ↦ (K w : ℂ) * deriv ψ w) (2 * Complex.I * (ψ z - ψ_g)) z :=
      (sub_eq_zero.mp hode) ▸ hdKψ.hasDerivAt
    have hmul : HasDerivAt F
        ((2 * Complex.I * (ψ z - ψ_g)) * φ z + ((K z : ℂ) * deriv ψ z) * deriv φ z) z :=
      hd1.mul (hφ_diff z).hasDerivAt
    convert hmul using 1; dsimp [g]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hF_cont hderiv
    (hg_cont.intervalIntegrable_of_Icc hab.le)]
  simp [F, (hvanish a fun h ↦ lt_irrefl a h.1).1, (hvanish b fun h ↦ lt_irrefl b h.2).1]

/-- Every classical constant-layer solution on $(0, \infty)$ that is continuous on $[0, \infty)$,
with constant positive viscosity $K(z) = l^2$ ($l > 0$) on $(0, \infty)$, is a weak Ekman
solution. -/
theorem IsConstantLayerSolutionOn.isWeakEkmanSolution {l : ℝ} {K : ℝ → ℝ} {ψ_g : ℂ}
    {ψ : ℝ → ℂ} (hl : 0 < l)
    (hsol : IsConstantLayerSolutionOn l ψ_g ψ (Set.Ioi 0))
    (hcont : ContinuousOn ψ (Set.Ici 0))
    (hK : ∀ z ∈ Set.Ioi 0, K z = l ^ 2) :
    IsWeakEkmanSolution K ψ_g ψ :=
  ((isConstantLayerSolutionOn_iff_isComplexEkmanSolutionOn isOpen_Ioi hl.ne' hK).mp
    hsol).isWeakEkmanSolution hcont

/-- Any global classical $C^2$ solution of $l^2 \psi'' - 2i(\psi - \psi_g) = 0$ on $(0, \infty)$
that is continuous up to $z = 0$ is a weak Ekman solution for constant viscosity $K(z) = l^2$
($l > 0$). -/
theorem isWeakEkmanSolution_of_contDiffOn_two {l : ℝ} {K : ℝ → ℝ} {ψ_g : ℂ} {ψ : ℝ → ℂ}
    (hl : 0 < l) (hcont : ContinuousOn ψ (Set.Ici 0))
    (hc2 : ContDiffOn ℝ 2 ψ (Set.Ioi 0))
    (hode : ∀ z ∈ Set.Ioi 0,
      (l : ℂ) ^ 2 * deriv (deriv ψ) z - 2 * Complex.I * (ψ z - ψ_g) = 0)
    (hK : ∀ z ∈ Set.Ioi 0, K z = l ^ 2) :
    IsWeakEkmanSolution K ψ_g ψ := by
  have hc2' : ContDiffOn ℝ (1 + 1) ψ (Set.Ioi 0) := hc2
  obtain ⟨hd1_on, _, hc1_deriv⟩ := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hc2'
  have hc1_deriv' : ContDiffOn ℝ (0 + 1) (deriv ψ) (Set.Ioi 0) := hc1_deriv
  obtain ⟨hd2_on, _, _⟩ := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hc1_deriv'
  have hsol : IsConstantLayerSolutionOn l ψ_g ψ (Set.Ioi 0) := fun z hz ↦
    ⟨(hd1_on z hz).differentiableAt (isOpen_Ioi.mem_nhds hz),
      (hd2_on z hz).differentiableAt (isOpen_Ioi.mem_nhds hz), hode z hz⟩
  exact hsol.isWeakEkmanSolution hl hcont hK

/-- Concrete global constant-layer profiles `ekmanLayerAnsatz l A B ψ_g` ($l > 0$) satisfy
`IsWeakEkmanSolution` whenever $K(z) = l^2$ on $(0, \infty)$. -/
theorem isWeakEkmanSolution_ekmanLayerAnsatz {l : ℝ} {K : ℝ → ℝ}
    (hl : 0 < l) (A B ψ_g : ℂ) (hK : ∀ z ∈ Set.Ioi 0, K z = l ^ 2) :
    IsWeakEkmanSolution K ψ_g (ekmanLayerAnsatz l A B ψ_g) :=
  (isConstantLayerSolutionOn_ekmanLayerAnsatz hl.ne' A B ψ_g (Set.Ioi 0)).isWeakEkmanSolution hl
    (continuous_ekmanLayerAnsatz l A B ψ_g).continuousOn hK

end EkmanSpiral

end
