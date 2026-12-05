module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baihui Chen, Chengjie Zhan, Zhenhua Chai,
   Baochang Shi, "A phase-field-based lattice Boltzmann method for two-phase flows with the
   interfacial mass/heat transfer", arXiv:2402.15752 (v1), https://arxiv.org/abs/2402.15752v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Phase-Field and Two-Phase Navier–Stokes Governing Equations

Formalizes Sections 2.1, 2.2 (lines 90–127), and 4.3 (`\label{4.3}`, lines 635–647) of
`arXiv:2402.15752v1` using Euclidean calculus (`deriv`, `gradient`, `TauCeti.PDE.pointwiseDiv`,
`Laplacian.laplacian`, `TauCeti.PDE.symmGrad`, and `TauCeti.PDE.divMatrix`):

1. **Section 2.1 (Conservative Allen–Cahn phase-field model)**: `IsConservativeAllenCahnOn`
   (`\ref{1.2}`), hyperbolic tangent profile `tanhPhaseProfile` (`\ref{initial_phi}`),
   multivariable chain-rule gradient identity (`\ref{0.8}`), and exact sharpening-flux vanishing.
2. **Section 2.2 & 4.3 (Incompressible two-phase Navier–Stokes & exponential viscosity)**:
   `IsTwoPhaseNavierStokesOn` (`\ref{1.3}`, `\ref{ns_2}`) with divergence-free velocity,
   capillary chemical potential field (`\ref{nabla_2}`), surface tension force, linear mixture
   density/viscosity (`\ref{1.8}`), bridge to `TauCeti.PDE.IsClassicalNavierStokesOn`,
   and Grunberg–Nissan exponential viscosity (`\ref{4.3}`).

## Main declarations

- `Papers.arxiv_2402_15752.IsConservativeAllenCahnOn`, `tanhPhaseProfile`,
  `hasGradientAt_tanhPhaseProfile_comp`, `allenCahnSharpeningFlux_eq_zero_of_tanhPhaseProfile`
- `Papers.arxiv_2402_15752.IsTwoPhaseNavierStokesOn`, `chemicalPotentialField`,
  `isClassicalNavierStokesOn_of_isTwoPhaseNavierStokesOn_const`, `expMixtureViscosity`

## Source correspondence

- `document.tex`: Sections 2.1–2.2 (lines 90–127) and Section 4.3
  (`\label{4.3}`, lines 635–647) of `arXiv:2402.15752v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_15752

open scoped InnerProductSpace Gradient Laplacian Topology
open TauCeti.PDE PaperLib.Analysis.PDE


/-! ### Section 2.1: Conservative Allen–Cahn equation for phase field -/

/-- Interface unit normal vector $\mathbf{n} = \nabla \phi / \|\nabla \phi\|$, defined as $0$
when $\nabla \phi = 0$. -/
noncomputable def unitNormal {d : ℕ} (gradPhi : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ‖gradPhi‖⁻¹ • gradPhi

/-- Unfolding lemma for `unitNormal`. -/
theorem unitNormal_def {d : ℕ} (gradPhi : EuclideanSpace ℝ (Fin d)) :
    unitNormal gradPhi = ‖gradPhi‖⁻¹ • gradPhi :=
  rfl

/-- At a zero gradient, `unitNormal` vanishes. -/
@[simp]
theorem unitNormal_zero {d : ℕ} : unitNormal (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [unitNormal_def]

/-- For any nonzero phase-field gradient $\nabla \phi \neq 0$, `unitNormal` has unit Euclidean
norm: $\|\mathbf{n}\| = 1$. -/
theorem norm_unitNormal {d : ℕ} {gradPhi : EuclideanSpace ℝ (Fin d)} (h : gradPhi ≠ 0) :
    ‖unitNormal gradPhi‖ = 1 := by
  rw [unitNormal_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- Scaling identity $\nabla \phi = \|\nabla \phi\| \mathbf{n}$ (valid for all $\nabla \phi$,
including $\nabla \phi = 0$). -/
theorem norm_smul_unitNormal {d : ℕ} (gradPhi : EuclideanSpace ℝ (Fin d)) :
    ‖gradPhi‖ • unitNormal gradPhi = gradPhi := by
  by_cases h : gradPhi = 0
  · subst h; simp
  · rw [unitNormal_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

/-- Phase-field interface sharpening flux vector
$M \left(\nabla \phi - \frac{4\phi(1-\phi)}{W}\mathbf{n}\right)$ in Eq. (`\ref{1.2}`). -/
noncomputable def allenCahnSharpeningFlux {d : ℕ} (M W φ : ℝ)
    (gradPhi : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  M • (gradPhi - ((4 * φ * (1 - φ)) / W) • unitNormal gradPhi)

/-- Unfolding lemma for `allenCahnSharpeningFlux`. -/
theorem allenCahnSharpeningFlux_def {d : ℕ} (M W φ : ℝ)
    (gradPhi : EuclideanSpace ℝ (Fin d)) :
    allenCahnSharpeningFlux M W φ gradPhi =
      M • (gradPhi - ((4 * φ * (1 - φ)) / W) • unitNormal gradPhi) :=
  rfl

/-- Classical solutions $(\phi, \mathbf{u})$ of the conservative Allen–Cahn phase-field equation
(`\ref{1.2}`) on $I \times \Omega \subseteq \mathbb{R} \times \mathbb{R}^d$:
$$
\frac{\partial \phi}{\partial t} + \nabla \cdot (\phi \mathbf{u})
= \nabla \cdot \left[ M \left( \nabla \phi - \frac{4\phi(1-\phi)}{W}\mathbf{n} \right) \right],
$$
where $\mathbf{n} = \nabla\phi / \|\nabla\phi\|$. -/
def IsConservativeAllenCahnOn {d : ℕ} (M W : ℝ) (I : Set ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ φ s x) t ∧
    DifferentiableAt ℝ (fun y ↦ φ t y • u t y) x ∧
    DifferentiableAt ℝ (fun y ↦ allenCahnSharpeningFlux M W (φ t y) (∇ (φ t) y)) x ∧
    deriv (fun s ↦ φ s x) t + pointwiseDiv (fun y ↦ φ t y • u t y) x =
      pointwiseDiv (fun y ↦ allenCahnSharpeningFlux M W (φ t y) (∇ (φ t) y)) x

/-- Characterization of `IsConservativeAllenCahnOn`. -/
theorem isConservativeAllenCahnOn_iff {d : ℕ} {M W : ℝ} {I : Set ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsConservativeAllenCahnOn M W I Ω φ u ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ φ s x) t ∧
        DifferentiableAt ℝ (fun y ↦ φ t y • u t y) x ∧
        DifferentiableAt ℝ (fun y ↦ allenCahnSharpeningFlux M W (φ t y) (∇ (φ t) y)) x ∧
        deriv (fun s ↦ φ s x) t + pointwiseDiv (fun y ↦ φ t y • u t y) x =
          pointwiseDiv (fun y ↦ allenCahnSharpeningFlux M W (φ t y) (∇ (φ t) y)) x :=
  Iff.rfl

/-- Equilibrium hyperbolic tangent phase-field profile (`\ref{initial_phi}`):
$\phi(l) = \frac{1}{2} + \frac{1}{2} \tanh\left(\frac{2l}{W}\right)$
as a function of the signed-distance coordinate $l$ and interface thickness $W$. -/
noncomputable def tanhPhaseProfile (W l : ℝ) : ℝ :=
  1 / 2 + 1 / 2 * Real.tanh (2 * l / W)

/-- Unfolding lemma for `tanhPhaseProfile`. -/
theorem tanhPhaseProfile_def (W l : ℝ) :
    tanhPhaseProfile W l = 1 / 2 + 1 / 2 * Real.tanh (2 * l / W) :=
  rfl

/-- Strict bounds $0 < \phi(l) < 1$ for the hyperbolic tangent phase-field profile
(`tanhPhaseProfile W l`). -/
theorem tanhPhaseProfile_mem_Ioo (W l : ℝ) :
    0 < tanhPhaseProfile W l ∧ tanhPhaseProfile W l < 1 := by
  have h1 : -1 < Real.tanh (2 * l / W) := Real.neg_one_lt_tanh _
  have h2 : Real.tanh (2 * l / W) < 1 := Real.tanh_lt_one _
  rw [tanhPhaseProfile_def]
  constructor <;> linarith

/-- Algebraic identity $4 \phi(l) (1 - \phi(l)) = 1 - \tanh^2(2l/W)$ for the equilibrium
hyperbolic tangent profile. -/
theorem four_mul_tanhPhaseProfile_mul_one_sub (W l : ℝ) :
    4 * tanhPhaseProfile W l * (1 - tanhPhaseProfile W l) =
      1 - Real.tanh (2 * l / W) ^ 2 := by
  rw [tanhPhaseProfile_def]
  ring

/-- Derivative of `tanhPhaseProfile W` with respect to the signed-distance coordinate $l$:
$\frac{d\phi}{dl}(l) = \frac{4\phi(l)(1-\phi(l))}{W}$. -/
theorem hasDerivAt_tanhPhaseProfile {W : ℝ} (hW : W ≠ 0) (l : ℝ) :
    HasDerivAt (tanhPhaseProfile W)
      (4 * tanhPhaseProfile W l * (1 - tanhPhaseProfile W l) / W) l := by
  have hlin : HasDerivAt (fun x ↦ 2 * x / W) (2 / W) l := by
    convert (hasDerivAt_id l).const_mul (2 / W) using 1
    · ext x; dsimp [id]; ring
    · ring
  have htanh0 : HasDerivAt Real.tanh (1 - Real.tanh (2 * l / W) ^ 2) (2 * l / W) := by
    rw [Real.one_sub_tanh_sq]
    exact Real.hasDerivAt_tanh (2 * l / W)
  have htanh : HasDerivAt (fun x ↦ Real.tanh (2 * x / W))
      ((1 - Real.tanh (2 * l / W) ^ 2) * (2 / W)) l :=
    HasDerivAt.comp l (h₂ := Real.tanh) (h := fun x ↦ 2 * x / W) htanh0 hlin
  have hprof : HasDerivAt (fun x ↦ 1 / 2 + 1 / 2 * Real.tanh (2 * x / W))
      (1 / 2 * ((1 - Real.tanh (2 * l / W) ^ 2) * (2 / W))) l :=
    (htanh.const_mul (1 / 2)).const_add (1 / 2)
  have heq : (fun x ↦ 1 / 2 + 1 / 2 * Real.tanh (2 * x / W)) = tanhPhaseProfile W :=
    funext (tanhPhaseProfile_def W)
  rw [heq] at hprof
  convert hprof using 1
  rw [four_mul_tanhPhaseProfile_mul_one_sub]
  field_simp

/-- Multivariable gradient chain rule (`\ref{0.8}`) for
$\phi(\mathbf{x}) = \mathrm{tanhPhaseProfile}\;W\;(l(\mathbf{x}))$:
if $l : \mathbb{R}^d \to \mathbb{R}$ has gradient $\mathbf{g}$ at $\mathbf{x}$ and $W \neq 0$, then
$\nabla \phi(\mathbf{x}) = \frac{4\phi(\mathbf{x})(1-\phi(\mathbf{x}))}{W} \mathbf{g}$. -/
theorem hasGradientAt_tanhPhaseProfile_comp {d : ℕ} {W : ℝ} (hW : W ≠ 0)
    {l : EuclideanSpace ℝ (Fin d) → ℝ} {g x : EuclideanSpace ℝ (Fin d)}
    (hl : HasGradientAt l g x) :
    HasGradientAt (fun y ↦ tanhPhaseProfile W (l y))
      ((4 * tanhPhaseProfile W (l x) * (1 - tanhPhaseProfile W (l x)) / W) • g) x :=
  (hasDerivAt_tanhPhaseProfile hW (l x)).comp_hasGradientAt hl

/-- Direct `gradient` form of Eq. (`\ref{0.8}`): for $W \neq 0$ and differentiable $l$,
$\nabla (\phi \circ l)(\mathbf{x}) =
\frac{4\phi(l(\mathbf{x}))(1-\phi(l(\mathbf{x})))}{W} \nabla l(\mathbf{x})$. -/
theorem gradient_tanhPhaseProfile_comp {d : ℕ} {W : ℝ} (hW : W ≠ 0)
    {l : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hl : DifferentiableAt ℝ l x) :
    ∇ (fun y ↦ tanhPhaseProfile W (l y)) x =
      (4 * tanhPhaseProfile W (l x) * (1 - tanhPhaseProfile W (l x)) / W) • ∇ l x :=
  (hasGradientAt_tanhPhaseProfile_comp hW hl.hasGradientAt).gradient

/-- At equilibrium where $\nabla \phi = \frac{4\phi(1-\phi)}{W} \mathbf{n}$ for a unit normal
$\|\mathbf{n}\| = 1$ and $\frac{4\phi(1-\phi)}{W} \ge 0$, the Allen–Cahn sharpening flux
(`\ref{1.2}`) vanishes identically. -/
theorem allenCahnSharpeningFlux_eq_zero_of_eq_grad {d : ℕ} (M W φ : ℝ)
    (hnonneg : 0 ≤ 4 * φ * (1 - φ) / W)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) :
    allenCahnSharpeningFlux M W φ (((4 * φ * (1 - φ)) / W) • n) = 0 := by
  rw [allenCahnSharpeningFlux_def]
  set α := 4 * φ * (1 - φ) / W
  rcases eq_or_lt_of_le hnonneg with h0 | hpos
  · rw [← h0]; simp
  · have hun : unitNormal (α • n) = n := by
      rw [unitNormal_def, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hn, mul_one,
        smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    rw [hun, sub_self, smul_zero]

/-- For $\phi(\mathbf{x}) = \mathrm{tanhPhaseProfile}\;W\;(l(\mathbf{x}))$ with $W > 0$ and a
signed-distance function satisfying $\|\nabla l(\mathbf{x})\| = 1$, Eq. (`\ref{0.8}`) holds with
unit normal $\nabla l(\mathbf{x})$ and the Allen–Cahn sharpening flux (`\ref{1.2}`) vanishes
identically. -/
theorem allenCahnSharpeningFlux_eq_zero_of_tanhPhaseProfile {d : ℕ} {M W : ℝ} (hW : 0 < W)
    {l : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hl : DifferentiableAt ℝ l x) (hdist : ‖∇ l x‖ = 1) :
    allenCahnSharpeningFlux M W (tanhPhaseProfile W (l x))
      (∇ (fun y ↦ tanhPhaseProfile W (l y)) x) = 0 := by
  rw [gradient_tanhPhaseProfile_comp hW.ne' hl]
  have hmem := tanhPhaseProfile_mem_Ioo W (l x)
  have hnonneg : 0 ≤ 4 * tanhPhaseProfile W (l x) * (1 - tanhPhaseProfile W (l x)) / W :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hmem.1.le) (sub_nonneg.mpr hmem.2.le)) hW.le
  exact allenCahnSharpeningFlux_eq_zero_of_eq_grad M W (tanhPhaseProfile W (l x)) hnonneg hdist

/-! ### Section 2.2 & 4.3: Incompressible Navier–Stokes equations and mixture viscosity -/

/-- Double-well capillary parameter $\beta = 12\sigma / W$ in Eq. (118). -/
noncomputable def capillaryBeta (σ W : ℝ) : ℝ :=
  12 * σ / W

/-- Unfolding lemma for `capillaryBeta`. -/
theorem capillaryBeta_def (σ W : ℝ) : capillaryBeta σ W = 12 * σ / W := rfl

/-- Gradient-energy capillary parameter $k = 3\sigma W / 2$ in Eq. (118). -/
noncomputable def capillaryKappa (σ W : ℝ) : ℝ :=
  3 * σ * W / 2

/-- Unfolding lemma for `capillaryKappa`. -/
theorem capillaryKappa_def (σ W : ℝ) : capillaryKappa σ W = 3 * σ * W / 2 := rfl

/-- Pointwise algebraic chemical potential formula
$\mu_\phi = 4\beta \phi(\phi - 1)(\phi - 1/2) - k \cdot \mathrm{lapPhi}$. -/
noncomputable def chemicalPotential (β k φ lapPhi : ℝ) : ℝ :=
  4 * β * φ * (φ - 1) * (φ - 1 / 2) - k * lapPhi

/-- Unfolding lemma for `chemicalPotential`. -/
theorem chemicalPotential_def (β k φ lapPhi : ℝ) :
    chemicalPotential β k φ lapPhi = 4 * β * φ * (φ - 1) * (φ - 1 / 2) - k * lapPhi :=
  rfl

/-- Chemical potential field (`\ref{nabla_2}`) evaluated on a spatial order-parameter field
$\phi : \mathbb{R}^d \to \mathbb{R}$ using the true Laplacian $\Delta \phi(\mathbf{x})$:
$\mu_\phi(\mathbf{x}) = 4\beta \phi(\mathbf{x})(\phi(\mathbf{x}) - 1)(\phi(\mathbf{x}) - 1/2)
- k \Delta \phi(\mathbf{x})$. -/
noncomputable def chemicalPotentialField {d : ℕ} (β k : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  chemicalPotential β k (φ x) (Δ φ x)

/-- Unfolding lemma for `chemicalPotentialField`. -/
theorem chemicalPotentialField_def {d : ℕ} (β k : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    chemicalPotentialField β k φ x =
      4 * β * φ x * (φ x - 1) * (φ x - 1 / 2) - k * Δ φ x :=
  rfl

/-- Bulk chemical potential vanishes in pure phase 1 ($\phi = 1$), pure phase 2 ($\phi = 0$),
and at the interface centerline ($\phi = 1/2$) when $\nabla^2 \phi = 0$. -/
theorem chemicalPotential_zero_at_interface_and_bulks (β k : ℝ) :
    chemicalPotential β k 0 0 = 0 ∧
      chemicalPotential β k (1 / 2) 0 = 0 ∧
      chemicalPotential β k 1 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [chemicalPotential_def]

/-- Surface tension body force $\mathbf{F}_s = \mu_\phi \nabla \phi$ in Eq. (`\ref{ns_2}`). -/
noncomputable def surfaceTensionForce {d : ℕ} (muPhi : ℝ) (gradPhi : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  muPhi • gradPhi

/-- Unfolding lemma for `surfaceTensionForce`. -/
theorem surfaceTensionForce_def {d : ℕ} (muPhi : ℝ) (gradPhi : EuclideanSpace ℝ (Fin d)) :
    surfaceTensionForce muPhi gradPhi = muPhi • gradPhi :=
  rfl

/-- Linear two-phase mixture density $\rho(\phi) = \phi(\rho_1 - \rho_2) + \rho_2$
in Eq. (122). -/
noncomputable def mixtureDensity (ρ₁ ρ₂ φ : ℝ) : ℝ :=
  φ * (ρ₁ - ρ₂) + ρ₂

/-- Unfolding lemma for `mixtureDensity`. -/
theorem mixtureDensity_def (ρ₁ ρ₂ φ : ℝ) :
    mixtureDensity ρ₁ ρ₂ φ = φ * (ρ₁ - ρ₂) + ρ₂ :=
  rfl

/-- Pure-phase values of `mixtureDensity`: $\rho(1) = \rho_1$ and $\rho(0) = \rho_2$. -/
@[simp]
theorem mixtureDensity_one (ρ₁ ρ₂ : ℝ) : mixtureDensity ρ₁ ρ₂ 1 = ρ₁ := by
  simp [mixtureDensity_def]

@[simp]
theorem mixtureDensity_zero (ρ₁ ρ₂ : ℝ) : mixtureDensity ρ₁ ρ₂ 0 = ρ₂ := by
  simp [mixtureDensity_def]

/-- Linear two-phase mixture dynamic viscosity $\mu(\phi) = \phi(\mu_1 - \mu_2) + \mu_2$
in Eq. (`\ref{1.8}`). -/
noncomputable def linearMixtureViscosity (μ₁ μ₂ φ : ℝ) : ℝ :=
  φ * (μ₁ - μ₂) + μ₂

/-- Unfolding lemma for `linearMixtureViscosity`. -/
theorem linearMixtureViscosity_def (μ₁ μ₂ φ : ℝ) :
    linearMixtureViscosity μ₁ μ₂ φ = φ * (μ₁ - μ₂) + μ₂ :=
  rfl

@[simp]
theorem linearMixtureViscosity_one (μ₁ μ₂ : ℝ) : linearMixtureViscosity μ₁ μ₂ 1 = μ₁ := by
  simp [linearMixtureViscosity_def]

@[simp]
theorem linearMixtureViscosity_zero (μ₁ μ₂ : ℝ) : linearMixtureViscosity μ₁ μ₂ 0 = μ₂ := by
  simp [linearMixtureViscosity_def]

/-- Two-phase convective momentum tensor $(\rho \mathbf{u} \mathbf{u})_{\alpha\beta}
= \rho u_\alpha u_\beta$ used in Eq. (`\ref{ns_2}`). -/
noncomputable def momentumFluxTensor {d : ℕ} (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun α β ↦ ρ * u α * u β

/-- Unfolding lemma for `momentumFluxTensor`. -/
theorem momentumFluxTensor_def {d : ℕ} (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    momentumFluxTensor ρ u = Matrix.of fun α β ↦ ρ * u α * u β :=
  rfl

/-- Two-phase viscous Newtonian stress tensor
$\boldsymbol{\tau}(\mu, \mathbf{u}) = \mu (\nabla \mathbf{u} + \nabla \mathbf{u}^T)
= 2 \mu \, \mathrm{symmGrad}\;\mathbf{u}$ used in Eq. (`\ref{ns_2}`). -/
noncomputable def viscousStressTensor {d : ℕ} (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  (2 * μ) • symmGrad u x

/-- Unfolding lemma for `viscousStressTensor`. -/
theorem viscousStressTensor_def {d : ℕ} (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    viscousStressTensor μ u x = (2 * μ) • symmGrad u x :=
  rfl

/-- Componentwise expansion of `viscousStressTensor`:
$\mu (\partial_\beta u_\alpha + \partial_\alpha u_\beta)$. -/
theorem viscousStressTensor_apply {d : ℕ} (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (α β : Fin d) :
    viscousStressTensor μ u x α β =
      μ * (partialDeriv β (fun y ↦ u y α) x + partialDeriv α (fun y ↦ u y β) x) := by
  rw [viscousStressTensor_def, Matrix.smul_apply, smul_eq_mul, symmGrad_apply]
  ring

/-- Classical solutions of the incompressible two-phase Navier–Stokes equations (`\ref{1.3}`):
- Continuity (`\ref{1.3}`a): $\nabla \cdot \mathbf{u} = 0$ (`IsClassicalDivergenceFreeOn`);
- Momentum balance (`\ref{ns_2}`):
$$
\frac{\partial(\rho \mathbf{u})}{\partial t} + \nabla \cdot (\rho \mathbf{u} \mathbf{u})
= -\nabla p + \nabla \cdot \left[\mu(\nabla \mathbf{u} + \nabla \mathbf{u}^T)\right]
+ \mu_\phi \nabla \phi + \mathbf{G}
$$
with $\rho = \rho(\phi)$, $\mu = \mu(\phi)$, and $\mu_\phi = \mathrm{chemicalPotentialField}$. -/
def IsTwoPhaseNavierStokesOn {d : ℕ} (σ W ρ₁ ρ₂ μ₁ μ₂ : ℝ) (I : Set ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u G : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t ∈ I,
    ContDiffOn ℝ 2 (u t) Ω ∧
    IsClassicalDivergenceFreeOn Ω (u t) ∧
    DifferentiableOn ℝ (p t) Ω ∧
    ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun s ↦ mixtureDensity ρ₁ ρ₂ (φ s x) • u s x) t ∧
      deriv (fun s ↦ mixtureDensity ρ₁ ρ₂ (φ s x) • u s x) t +
        divMatrix (fun y ↦ momentumFluxTensor (mixtureDensity ρ₁ ρ₂ (φ t y)) (u t y)) x =
        -∇ (p t) x +
          divMatrix (fun y ↦
            viscousStressTensor (linearMixtureViscosity μ₁ μ₂ (φ t y)) (u t) y) x +
          surfaceTensionForce
            (chemicalPotentialField (capillaryBeta σ W) (capillaryKappa σ W) (φ t) x)
            (∇ (φ t) x) +
          G t x

/-- Characterization of `IsTwoPhaseNavierStokesOn`. -/
theorem isTwoPhaseNavierStokesOn_iff {d : ℕ} {σ W ρ₁ ρ₂ μ₁ μ₂ : ℝ} {I : Set ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u G : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsTwoPhaseNavierStokesOn σ W ρ₁ ρ₂ μ₁ μ₂ I Ω φ p u G ↔
      ∀ t ∈ I,
        ContDiffOn ℝ 2 (u t) Ω ∧
        IsClassicalDivergenceFreeOn Ω (u t) ∧
        DifferentiableOn ℝ (p t) Ω ∧
        ∀ x ∈ Ω,
          DifferentiableAt ℝ (fun s ↦ mixtureDensity ρ₁ ρ₂ (φ s x) • u s x) t ∧
          deriv (fun s ↦ mixtureDensity ρ₁ ρ₂ (φ s x) • u s x) t +
            divMatrix (fun y ↦ momentumFluxTensor (mixtureDensity ρ₁ ρ₂ (φ t y)) (u t y)) x =
            -∇ (p t) x +
              divMatrix (fun y ↦
                viscousStressTensor (linearMixtureViscosity μ₁ μ₂ (φ t y)) (u t) y) x +
              surfaceTensionForce
                (chemicalPotentialField (capillaryBeta σ W) (capillaryKappa σ W) (φ t) x)
                (∇ (φ t) x) +
              G t x :=
  Iff.rfl

private lemma divMatrix_momentumFluxTensor_const {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) {ρ : ℝ} {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hdiv : ∀ y ∈ Ω, pointwiseDiv u y = 0) :
    divMatrix (fun y ↦ momentumFluxTensor ρ (u y)) x = ρ • directionalConvection u u x := by
  have hu_at : ContDiffAt ℝ 2 u x := hu.contDiffAt (hΩ.mem_nhds hx)
  have hu_diff : DifferentiableAt ℝ u x := hu_at.differentiableAt (by norm_num)
  have hdiv_zero : spatialDiv u x = 0 := by
    rw [spatialDiv_eq_trace_fderiv hu_diff, ← pointwiseDiv_apply]
    exact hdiv x hx
  ext α
  rw [divMatrix_apply, PiLp.smul_apply, smul_eq_mul, directionalConvection_apply]
  have hterm : ∀ β : Fin d,
      partialDeriv β (fun y ↦ momentumFluxTensor ρ (u y) α β) x =
        ρ * (partialDeriv β (fun y ↦ u y α) x * u x β +
          u x α * partialDeriv β (fun y ↦ u y β) x) := by
    intro β
    have hα : DifferentiableAt ℝ (fun y ↦ u y α) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) α).differentiableAt.comp x hu_diff
    have hβ : DifferentiableAt ℝ (fun y ↦ u y β) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) β).differentiableAt.comp x hu_diff
    change partialDeriv β (fun y ↦ ρ * u y α * u y β) x = _
    have hmul := partialDeriv_fun_mul β (hα.const_mul ρ) hβ
    have hcm : partialDeriv β (fun y ↦ ρ * u y α) x = ρ * partialDeriv β (fun y ↦ u y α) x := by
      simpa only [smul_eq_mul] using partialDeriv_const_smul β ρ hα
    have hfn : (fun y ↦ ρ * u y α * u y β) = (fun y ↦ (ρ * u y α) * u y β) := rfl
    rw [hfn, hmul, hcm]
    ring
  have hdiv_sum : ∑ β : Fin d, ρ * (u x α * partialDeriv β (fun y ↦ u y β) x) = 0 := by
    have h1 : ∀ β : Fin d, ρ * (u x α * partialDeriv β (fun y ↦ u y β) x) =
        (ρ * u x α) * partialDeriv β (fun y ↦ u y β) x := fun β ↦ by ring
    simp_rw [h1, ← Finset.mul_sum, ← spatialDiv_apply, hdiv_zero, mul_zero]
  have hconv_sum : ∑ β : Fin d, ρ * (partialDeriv β (fun y ↦ u y α) x * u x β) =
      ρ * ∑ β : Fin d, partialDeriv β (fun y ↦ u y α) x * u x β := by
    rw [Finset.mul_sum]
  have hfderiv_sum : fderiv ℝ u x (u x) α =
      ∑ β : Fin d, partialDeriv β (fun y ↦ u y α) x * u x β := by
    have hrepr : u x = ∑ β : Fin d, u x β • EuclideanSpace.single β (1 : ℝ) := by
      ext γ
      simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
    conv_lhs => rw [hrepr, map_sum]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [partialDeriv_proj β α hu_diff, partialDeriv_apply, mul_comm]
  rw [hfderiv_sum, ← hconv_sum]
  have hsplit : ∑ β : Fin d, ρ * (partialDeriv β (fun y ↦ u y α) x * u x β +
        u x α * partialDeriv β (fun y ↦ u y β) x) =
      (∑ β : Fin d, ρ * (partialDeriv β (fun y ↦ u y α) x * u x β)) +
        ∑ β : Fin d, ρ * (u x α * partialDeriv β (fun y ↦ u y β) x) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have hsum_eq : ∑ β : Fin d, partialDeriv β (fun y ↦ momentumFluxTensor ρ (u y) α β) x =
      ∑ β : Fin d, ρ * (partialDeriv β (fun y ↦ u y α) x * u x β +
        u x α * partialDeriv β (fun y ↦ u y β) x) :=
    Finset.sum_congr rfl fun β _ ↦ hterm β
  rw [hsum_eq, hsplit, hdiv_sum, add_zero]

private lemma divMatrix_viscousStressTensor_const {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) {μ : ℝ} {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hdiv : ∀ y ∈ Ω, pointwiseDiv u y = 0) :
    divMatrix (fun y ↦ viscousStressTensor μ u y) x = μ • Δ u x := by
  have hu_at : ContDiffAt ℝ 2 u x := hu.contDiffAt (hΩ.mem_nhds hx)
  have h2 := two_smul_divMatrix_symmGrad hu_at
  have hdiv_zero : spatialDiv u =ᶠ[𝓝 x] 0 := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    have hy_at : ContDiffAt ℝ 2 u y := hu.contDiffAt (hΩ.mem_nhds hy)
    rw [spatialDiv_eq_trace_fderiv (hy_at.differentiableAt (by norm_num)), ← pointwiseDiv_apply]
    exact hdiv y hy
  have hgrad_div : spatialGrad (spatialDiv u) x = 0 := by
    rw [spatialGrad_eq_gradient, hdiv_zero.gradient_eq]
    simp
  rw [hgrad_div, add_zero] at h2
  have hdiv_half : divMatrix (symmGrad u) x = (1 / 2 : ℝ) • Δ u x := by
    have h := congr_arg ((1 / 2 : ℝ) • ·) h2
    simpa only [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] using h
  have hvisc : divMatrix (fun y ↦ viscousStressTensor μ u y) x =
      (2 * μ) • divMatrix (symmGrad u) x := by
    ext α
    rw [divMatrix_apply, PiLp.smul_apply, smul_eq_mul, divMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hsymm_diff : DifferentiableAt ℝ (fun y ↦ symmGrad u y α β) x := by
      have hcd : ContDiffAt ℝ 1 (fun y ↦ symmGrad u y α β) x := by
        have hp1 : ContDiffAt ℝ 1 (partialDeriv β (fun y ↦ u y α)) x :=
          ContDiffAt.partialDeriv (n := (2 : WithTop ℕ∞)) (m := (1 : WithTop ℕ∞))
            ((EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.comp_contDiffAt x hu_at)
            (by norm_num) β
        have hp2 : ContDiffAt ℝ 1 (partialDeriv α (fun y ↦ u y β)) x :=
          ContDiffAt.partialDeriv (n := (2 : WithTop ℕ∞)) (m := (1 : WithTop ℕ∞))
            ((EuclideanSpace.proj (𝕜 := ℝ) β).contDiff.comp_contDiffAt x hu_at)
            (by norm_num) α
        have hsum : (fun y ↦ symmGrad u y α β) = fun y ↦ (1 / 2 : ℝ) *
            (partialDeriv β (fun z ↦ u z α) y + partialDeriv α (fun z ↦ u z β) y) :=
          funext fun y ↦ symmGrad_apply u y α β
        rw [hsum]
        exact contDiffAt_const.mul (hp1.add hp2)
      exact hcd.differentiableAt (by norm_num)
    have hfn : (fun y ↦ viscousStressTensor μ u y α β) =
        fun y ↦ (2 * μ) * symmGrad u y α β := by
      ext y
      rw [viscousStressTensor_def, Matrix.smul_apply, smul_eq_mul]
    rw [hfn]
    simpa only [smul_eq_mul] using partialDeriv_const_smul β (2 * μ) hsymm_diff
  rw [hvisc, hdiv_half, smul_smul]
  ring_nf

/-- When the two fluids have equal positive density $\rho_1 = \rho_2 = \rho > 0$, equal viscosity
$\mu_1 = \mu_2 = \mu$, and vanishing capillary forcing $\mu_\phi \nabla \phi = 0$, a classical
solution of the two-phase Navier–Stokes system (`IsTwoPhaseNavierStokesOn`) on an open set
$\Omega$ satisfies the single-phase incompressible Navier–Stokes equation
`TauCeti.PDE.IsClassicalNavierStokesOn` with kinematic viscosity $\nu = \mu / \rho$, kinematic
pressure $p / \rho$, and body force $\mathbf{G} / \rho$. -/
theorem isClassicalNavierStokesOn_of_isTwoPhaseNavierStokesOn_const {d : ℕ}
    {σ W ρ μ : ℝ} (hρ : 0 < ρ) {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) {φ p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u G : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hns : IsTwoPhaseNavierStokesOn σ W ρ ρ μ μ I Ω φ p u G)
    (hcap : ∀ t ∈ I, ∀ x ∈ Ω,
      surfaceTensionForce
        (chemicalPotentialField (capillaryBeta σ W) (capillaryKappa σ W) (φ t) x)
        (∇ (φ t) x) = 0) :
    IsClassicalNavierStokesOn (μ / ρ) (fun q ↦ ρ⁻¹ • G q.1 q.2) I Ω
      (fun q ↦ u q.1 q.2) (fun q ↦ p q.1 q.2 / ρ) := by
  intro t ht
  rcases hns t ht with ⟨hu_cd, hu_div, hp_diff, hmom⟩
  refine ⟨hu_cd, hu_div, (hp_diff.mul_const ρ⁻¹).congr (fun _ _ ↦ (div_eq_mul_inv _ _).symm),
    fun x hx ↦ ?_⟩
  rcases hmom x hx with ⟨hdt, hbal⟩
  have hrho : ∀ ψ : ℝ, mixtureDensity ρ ρ ψ = ρ := fun ψ ↦ by
    rw [mixtureDensity_def]; ring
  have hmu : ∀ ψ : ℝ, linearMixtureViscosity μ μ ψ = μ := fun ψ ↦ by
    rw [linearMixtureViscosity_def]; ring
  have hdt_u : DifferentiableAt ℝ (fun s ↦ u s x) t := by
    have hfun : (fun s ↦ ρ⁻¹ • (mixtureDensity ρ ρ (φ s x) • u s x)) = fun s ↦ u s x := by
      ext s
      rw [hrho, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
    rw [← hfun]
    exact hdt.const_smul ρ⁻¹
  have hdt_eq : deriv (fun s ↦ mixtureDensity ρ ρ (φ s x) • u s x) t =
      ρ • deriv (fun s ↦ u s x) t := by
    have hfn : (fun s ↦ mixtureDensity ρ ρ (φ s x) • u s x) = fun s ↦ ρ • u s x :=
      funext fun s ↦ by rw [hrho]
    rw [hfn]
    exact (hdt_u.hasDerivAt.const_smul ρ).deriv
  have hconv_eq : divMatrix (fun y ↦ momentumFluxTensor (mixtureDensity ρ ρ (φ t y)) (u t y)) x =
      ρ • directionalConvection (u t) (u t) x := by
    have hfn : (fun y ↦ momentumFluxTensor (mixtureDensity ρ ρ (φ t y)) (u t y)) =
        fun y ↦ momentumFluxTensor ρ (u t y) := funext fun y ↦ by rw [hrho]
    rw [hfn]
    exact divMatrix_momentumFluxTensor_const hΩ hx hu_cd fun y hy ↦ hu_div.pointwiseDiv_eq_zero hy
  have hvisc_eq :
      divMatrix (fun y ↦ viscousStressTensor (linearMixtureViscosity μ μ (φ t y)) (u t) y) x =
        μ • Δ (u t) x := by
    have hfn : (fun y ↦ viscousStressTensor (linearMixtureViscosity μ μ (φ t y)) (u t) y) =
        fun y ↦ viscousStressTensor μ (u t) y := funext fun y ↦ by rw [hmu]
    rw [hfn]
    exact divMatrix_viscousStressTensor_const hΩ hx hu_cd fun y hy ↦ hu_div.pointwiseDiv_eq_zero hy
  have hgp : ∇ (fun y ↦ p t y / ρ) x = ρ⁻¹ • ∇ (p t) x := by
    have hfn : (fun y ↦ p t y / ρ) = ρ⁻¹ • (p t) := funext fun y ↦ by
      simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [hfn, TauCeti.gradient_const_smul]
    simp
  rw [hdt_eq, hconv_eq, hvisc_eq, hcap t ht x hx, add_zero] at hbal
  refine ⟨hdt_u, ?_⟩
  have hscale := congr_arg (ρ⁻¹ • ·) hbal
  rw [smul_add, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul, smul_smul,
    inv_mul_cancel₀ hρ.ne', one_smul] at hscale
  have hrhs : ρ⁻¹ • (-∇ (p t) x + μ • Δ (u t) x + G t x) =
      -(ρ⁻¹ • ∇ (p t) x) + (μ / ρ) • Δ (u t) x + ρ⁻¹ • G t x := by
    ext α
    simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hρ.ne']
  rw [hrhs] at hscale
  have hfin : deriv (fun s ↦ u s x) t + directionalConvection (u t) (u t) x -
      (μ / ρ) • Δ (u t) x + ∇ (fun y ↦ p t y / ρ) x = ρ⁻¹ • G t x := by
    rw [hgp]
    ext α
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v α) hscale
    simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hc
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  exact hfin

/-- Exponential concentration-dependent dynamic viscosity
$\mu = \exp(c_1 \log \mu_1 + c_2 \log \mu_2)$
satisfying $\log \mu = c_1 \log \mu_1 + c_2 \log \mu_2$ in Eq. (`\ref{4.3}`). -/
noncomputable def expMixtureViscosity (μ₁ μ₂ c₁ c₂ : ℝ) : ℝ :=
  Real.exp (c₁ * Real.log μ₁ + c₂ * Real.log μ₂)

/-- Unfolding lemma for `expMixtureViscosity`. -/
theorem expMixtureViscosity_def (μ₁ μ₂ c₁ c₂ : ℝ) :
    expMixtureViscosity μ₁ μ₂ c₁ c₂ = Real.exp (c₁ * Real.log μ₁ + c₂ * Real.log μ₂) :=
  rfl

/-- Logarithm identity $\log \mu = c_1 \log \mu_1 + c_2 \log \mu_2$ (`\ref{4.3}`) for positive
component viscosities $\mu_1, \mu_2 > 0$. -/
theorem log_expMixtureViscosity {μ₁ μ₂ : ℝ} (_hμ₁ : 0 < μ₁) (_hμ₂ : 0 < μ₂) (c₁ c₂ : ℝ) :
    Real.log (expMixtureViscosity μ₁ μ₂ c₁ c₂) = c₁ * Real.log μ₁ + c₂ * Real.log μ₂ := by
  rw [expMixtureViscosity_def, Real.log_exp]

/-- Pure-species limits of `expMixtureViscosity` for positive component viscosities
$\mu_1, \mu_2 > 0$. -/
theorem expMixtureViscosity_pure_one {μ₁ : ℝ} (hμ₁ : 0 < μ₁) {μ₂ : ℝ} (_hμ₂ : 0 < μ₂) :
    expMixtureViscosity μ₁ μ₂ 1 0 = μ₁ := by
  simp [expMixtureViscosity_def, Real.exp_log hμ₁]

theorem expMixtureViscosity_pure_two {μ₁ : ℝ} (_hμ₁ : 0 < μ₁) {μ₂ : ℝ} (hμ₂ : 0 < μ₂) :
    expMixtureViscosity μ₁ μ₂ 0 1 = μ₂ := by
  simp [expMixtureViscosity_def, Real.exp_log hμ₂]

/-- Equal-concentration equilibrium viscosity $\mu = \sqrt{\mu_1 \mu_2}$ at $c_1 = c_2 = 1/2$
in Eq. (646). -/
theorem expMixtureViscosity_half {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    expMixtureViscosity μ₁ μ₂ (1 / 2) (1 / 2) = Real.sqrt (μ₁ * μ₂) := by
  have hsq : expMixtureViscosity μ₁ μ₂ (1 / 2) (1 / 2) ^ 2 = μ₁ * μ₂ := by
    rw [expMixtureViscosity_def, ← Real.exp_nat_mul]
    have hexp : (2 : ℕ) * (1 / 2 * Real.log μ₁ + 1 / 2 * Real.log μ₂) =
        Real.log μ₁ + Real.log μ₂ := by push_cast; ring
    rw [hexp, Real.exp_add, Real.exp_log hμ₁, Real.exp_log hμ₂]
  have hnonneg : 0 ≤ expMixtureViscosity μ₁ μ₂ (1 / 2) (1 / 2) :=
    (Real.exp_pos _).le
  rw [← Real.sqrt_sq hnonneg, hsq]

/-- Strict monotonicity of `expMixtureViscosity` along $c_1 + c_2 = 1$ when $0 < \mu_2 < \mu_1$:
increasing $c_1$ strictly increases the mixture viscosity. -/
theorem expMixtureViscosity_strictMono {μ₁ μ₂ c₁ c₁' : ℝ}
    (hμ₂ : 0 < μ₂) (hμ : μ₂ < μ₁) (hc : c₁ < c₁') :
    expMixtureViscosity μ₁ μ₂ c₁ (1 - c₁) < expMixtureViscosity μ₁ μ₂ c₁' (1 - c₁') := by
  rw [expMixtureViscosity_def, expMixtureViscosity_def, Real.exp_lt_exp]
  have hlog : 0 < Real.log μ₁ - Real.log μ₂ := sub_pos.mpr (Real.log_lt_log hμ₂ hμ)
  nlinarith


end Papers.arxiv_2402_15752
