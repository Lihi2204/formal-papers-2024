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

public import Papers.arxiv_2402_15752.GoverningEquations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Scalar and Consistent One-Scalar Mass/Heat Transfer PDEs

Formalizes Sections 2.3 and 2.4 (lines 129–208) of `arXiv:2402.15752v1` using Euclidean calculus
(`deriv`, `gradient`, and `TauCeti.PDE.pointwiseDiv`):

1. **Section 2.3 (Bulk transport, 2D $y$-averaged reduction, and two-scalar PDEs)**:
   `IsBulkConvectionDiffusionOn` (`\ref{0.1}`), `SatisfiesMassFluxBalance` (`\ref{0.2}`),
   `IsBulkHeatTransportOn` (`\ref{0.11}`), `SatisfiesHeatFluxBalance` (`\ref{0.21}`),
   `SatisfiesHenryEquilibrium` (`\ref{0.31}`), calculus quotient-rule derivation from
   `IsOneDimPhaseAveragedPDEOn` (`\ref{0.3}`) via `IsOneDimSimplifiedPhasePDEOn`
   (`\ref{simplify-eq}`) to `IsOneDimPhaseFluxPDEOn` (`\ref{0.7}`), and the full two-scalar
   PDE system `IsTwoScalarOn` (`\ref{1.1}`, `\ref{two-scalar_1}`) with mixed diffusivity $D_m$.
2. **Section 2.4 (Consistent one-scalar model reduction)**:
   `IsOneDimOneScalarOn` (`\ref{1.5}`) and `IsOneScalarOn` (`\ref{31}`), together with
   calculus derivations from (`\ref{0.7}`) and (`\ref{1.1}`) under local thermodynamic
   equilibrium $\overline{\widetilde{c_1}} = K_{\mathrm{eq}} \overline{\widetilde{c_2}}$.

## Main declarations

- `Papers.arxiv_2402_15752.IsBulkConvectionDiffusionOn`, `IsOneDimPhaseAveragedPDEOn`,
  `IsOneDimSimplifiedPhasePDEOn`, `IsOneDimPhaseFluxPDEOn`, `oneDim_simplify_eq_of_advected_phi`,
  `oneDim_phaseFlux_of_simplify_eq_one`, `oneDim_phaseFlux_of_simplify_eq_two`,
  `IsTwoScalarOn`, `twoScalar_sum_conservation_on`
- `Papers.arxiv_2402_15752.IsOneDimOneScalarOn`, `IsOneScalarOn`,
  `isOneDimOneScalarOn_of_phaseFlux`, `isOneScalarOn_sum_of_isTwoScalar_under_equilibrium`

## Source correspondence

- `document.tex`: Sections 2.3–2.4 (lines 129–208) of
  `arXiv:2402.15752v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_15752

open scoped InnerProductSpace Gradient Topology
open TauCeti.PDE

open TauCeti.PDE

/-! ### Helper calculus identities on `EuclideanSpace ℝ (Fin d)` -/

private lemma pointwiseDiv_fun_add {d : ℕ}
    {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    pointwiseDiv (fun y ↦ F y + G y) x = pointwiseDiv F x + pointwiseDiv G x := by
  simp only [pointwiseDiv_apply]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ (F + G) x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ F x : _ →ₗ[ℝ] _) +
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ G x : _ →ₗ[ℝ] _)
  rw [fderiv_add hF hG]
  simp [map_add]
/-! ### Section 2.3: Bulk transport, 2D $y$-averaged reduction, and two-scalar PDEs -/

/-- Bulk convection-diffusion equation (`\ref{0.1}`):
$\partial_t \widetilde{c}_i + \nabla \cdot (\widetilde{c}_i \mathbf{u})
= \nabla \cdot (D_i \nabla \widetilde{c}_i)$. -/
def IsBulkConvectionDiffusionOn {d : ℕ} (D : ℝ) (I : Set ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (cTilde : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ cTilde s x) t ∧
    DifferentiableAt ℝ (fun y ↦ cTilde t y • u t y) x ∧
    DifferentiableAt ℝ (fun y ↦ D • ∇ (cTilde t) y) x ∧
    deriv (fun s ↦ cTilde s x) t + pointwiseDiv (fun y ↦ cTilde t y • u t y) x =
      pointwiseDiv (fun y ↦ D • ∇ (cTilde t) y) x

/-- Characterization of `IsBulkConvectionDiffusionOn`. -/
theorem isBulkConvectionDiffusionOn_iff {d : ℕ} {D : ℝ} {I : Set ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {cTilde : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsBulkConvectionDiffusionOn D I Ω cTilde u ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ cTilde s x) t ∧
        DifferentiableAt ℝ (fun y ↦ cTilde t y • u t y) x ∧
        DifferentiableAt ℝ (fun y ↦ D • ∇ (cTilde t) y) x ∧
        deriv (fun s ↦ cTilde s x) t + pointwiseDiv (fun y ↦ cTilde t y • u t y) x =
          pointwiseDiv (fun y ↦ D • ∇ (cTilde t) y) x :=
  Iff.rfl

/-- Bulk heat-content transport equation (`\ref{0.11}`):
$\partial_t \widetilde{q}_i + \nabla \cdot (\widetilde{q}_i \mathbf{u})
= \nabla \cdot \left(\frac{k_i}{\rho_i C_{p,i}} \nabla \widetilde{q}_i\right)$. -/
def IsBulkHeatTransportOn {d : ℕ} (k ρ Cp : ℝ) (I : Set ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (qTilde : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsBulkConvectionDiffusionOn (k / (ρ * Cp)) I Ω qTilde u

/-- Characterization of `IsBulkHeatTransportOn`. -/
theorem isBulkHeatTransportOn_iff {d : ℕ} {k ρ Cp : ℝ} {I : Set ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {qTilde : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsBulkHeatTransportOn k ρ Cp I Ω qTilde u ↔
      IsBulkConvectionDiffusionOn (k / (ρ * Cp)) I Ω qTilde u :=
  Iff.rfl

/-- Interfacial mass flux continuity (`\ref{0.2}`):
$D_1 \nabla_n \widetilde{c}_1 = D_2 \nabla_n \widetilde{c}_2$. -/
def SatisfiesMassFluxBalance {d : ℕ} (D₁ D₂ : ℝ)
    (cTilde₁ cTilde₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (n x : EuclideanSpace ℝ (Fin d)) : Prop :=
  D₁ * inner ℝ (∇ cTilde₁ x) n = D₂ * inner ℝ (∇ cTilde₂ x) n

/-- Characterization of `SatisfiesMassFluxBalance`. -/
theorem satisfiesMassFluxBalance_iff {d : ℕ} {D₁ D₂ : ℝ}
    {cTilde₁ cTilde₂ : EuclideanSpace ℝ (Fin d) → ℝ} {n x : EuclideanSpace ℝ (Fin d)} :
    SatisfiesMassFluxBalance D₁ D₂ cTilde₁ cTilde₂ n x ↔
      D₁ * inner ℝ (∇ cTilde₁ x) n = D₂ * inner ℝ (∇ cTilde₂ x) n :=
  Iff.rfl

/-- Interfacial heat flux continuity (`\ref{0.21}`):
$\frac{k_1}{\rho_1 C_{p,1}} \nabla_n \widetilde{q}_1
= \frac{k_2}{\rho_2 C_{p,2}} \nabla_n \widetilde{q}_2$. -/
def SatisfiesHeatFluxBalance {d : ℕ} (k₁ ρ₁ Cp₁ k₂ ρ₂ Cp₂ : ℝ)
    (qTilde₁ qTilde₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (n x : EuclideanSpace ℝ (Fin d)) : Prop :=
  SatisfiesMassFluxBalance (k₁ / (ρ₁ * Cp₁)) (k₂ / (ρ₂ * Cp₂)) qTilde₁ qTilde₂ n x

/-- Characterization of `SatisfiesHeatFluxBalance`. -/
theorem satisfiesHeatFluxBalance_iff {d : ℕ} {k₁ ρ₁ Cp₁ k₂ ρ₂ Cp₂ : ℝ}
    {qTilde₁ qTilde₂ : EuclideanSpace ℝ (Fin d) → ℝ} {n x : EuclideanSpace ℝ (Fin d)} :
    SatisfiesHeatFluxBalance k₁ ρ₁ Cp₁ k₂ ρ₂ Cp₂ qTilde₁ qTilde₂ n x ↔
      SatisfiesMassFluxBalance (k₁ / (ρ₁ * Cp₁)) (k₂ / (ρ₂ * Cp₂)) qTilde₁ qTilde₂ n x :=
  Iff.rfl

/-- Chemical/thermal equilibrium jump relations at the interface (`\ref{0.31}`):
$\widetilde{c}_1 / \widetilde{c}_2 = H$ and
$\widetilde{q}_1 / \widetilde{q}_2 = \frac{\rho_1 C_{p,1}}{\rho_2 C_{p,2}}$. -/
def SatisfiesHenryEquilibrium (H c₁ c₂ : ℝ) : Prop :=
  c₂ ≠ 0 ∧ c₁ / c₂ = H

/-- Characterization of `SatisfiesHenryEquilibrium`. -/
theorem satisfiesHenryEquilibrium_iff {H c₁ c₂ : ℝ} :
    SatisfiesHenryEquilibrium H c₁ c₂ ↔ c₂ ≠ 0 ∧ c₁ / c₂ = H :=
  Iff.rfl

/-- 1D $y$-averaged bulk convection-diffusion equation (`\ref{0.3}`):
$\partial_t \overline{\widetilde{c}}_i + \partial_x (\overline{\widetilde{c}}_i u)
= \partial_x (D_i \partial_x \overline{\widetilde{c}}_i)$. -/
def IsOneDimPhaseAveragedPDEOn (D : ℝ) (I Ω : Set ℝ)
    (cBar u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ cBar s x) t ∧
    DifferentiableAt ℝ (fun y ↦ cBar t y * u t y) x ∧
    DifferentiableAt ℝ (fun y ↦ D * deriv (cBar t) y) x ∧
    deriv (fun s ↦ cBar s x) t + deriv (fun y ↦ cBar t y * u t y) x =
      deriv (fun y ↦ D * deriv (cBar t) y) x

/-- Characterization of `IsOneDimPhaseAveragedPDEOn`. -/
theorem isOneDimPhaseAveragedPDEOn_iff {D : ℝ} {I Ω : Set ℝ} {cBar u : ℝ → ℝ → ℝ} :
    IsOneDimPhaseAveragedPDEOn D I Ω cBar u ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ cBar s x) t ∧
        DifferentiableAt ℝ (fun y ↦ cBar t y * u t y) x ∧
        DifferentiableAt ℝ (fun y ↦ D * deriv (cBar t) y) x ∧
        deriv (fun s ↦ cBar s x) t + deriv (fun y ↦ cBar t y * u t y) x =
          deriv (fun y ↦ D * deriv (cBar t) y) x :=
  Iff.rfl

/-- 1D simplified phase-weighted equation (`\ref{simplify-eq}` / `\ref{0.6}`):
$\partial_t c_i + \partial_x (c_i u) = w_i \partial_x (D_i \partial_x \overline{\widetilde{c}}_i)$
where $w_1 = \phi$ and $w_2 = 1 - \phi$. -/
def IsOneDimSimplifiedPhasePDEOn (D : ℝ) (I Ω : Set ℝ)
    (c w cBar u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ c s x) t ∧
    DifferentiableAt ℝ (fun y ↦ c t y * u t y) x ∧
    DifferentiableAt ℝ (fun y ↦ D * deriv (cBar t) y) x ∧
    deriv (fun s ↦ c s x) t + deriv (fun y ↦ c t y * u t y) x =
      w t x * deriv (fun y ↦ D * deriv (cBar t) y) x

/-- Characterization of `IsOneDimSimplifiedPhasePDEOn`. -/
theorem isOneDimSimplifiedPhasePDEOn_iff {D : ℝ} {I Ω : Set ℝ} {c w cBar u : ℝ → ℝ → ℝ} :
    IsOneDimSimplifiedPhasePDEOn D I Ω c w cBar u ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ c s x) t ∧
        DifferentiableAt ℝ (fun y ↦ c t y * u t y) x ∧
        DifferentiableAt ℝ (fun y ↦ D * deriv (cBar t) y) x ∧
        deriv (fun s ↦ c s x) t + deriv (fun y ↦ c t y * u t y) x =
          w t x * deriv (fun y ↦ D * deriv (cBar t) y) x :=
  Iff.rfl

/-- 1D phase-flux PDE form (`\ref{0.7}`) with sharpening correction:
$\partial_t c_i + \partial_x (c_i u)
= \partial_x \left[D_i \left(\partial_x c_i - \frac{4(1-\phi) c_i}{W} n_x\right)\right]$
(with $+ \frac{4\phi c_2}{W} n_x$ for phase 2 via signed coefficient). -/
def IsOneDimPhaseFluxPDEOn (D W : ℝ) (sgn : ℝ) (I Ω : Set ℝ)
    (c wOpposite nx u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ c s x) t ∧
    DifferentiableAt ℝ (fun y ↦ c t y * u t y) x ∧
    DifferentiableAt ℝ (fun y ↦ D * (deriv (c t) y - sgn * (4 * wOpposite t y * c t y / W) *
      nx t y)) x ∧
    deriv (fun s ↦ c s x) t + deriv (fun y ↦ c t y * u t y) x =
      deriv (fun y ↦ D * (deriv (c t) y - sgn * (4 * wOpposite t y * c t y / W) *
        nx t y)) x

/-- Characterization of `IsOneDimPhaseFluxPDEOn`. -/
theorem isOneDimPhaseFluxPDEOn_iff {D W sgn : ℝ} {I Ω : Set ℝ}
    {c wOpposite nx u : ℝ → ℝ → ℝ} :
    IsOneDimPhaseFluxPDEOn D W sgn I Ω c wOpposite nx u ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ c s x) t ∧
        DifferentiableAt ℝ (fun y ↦ c t y * u t y) x ∧
        DifferentiableAt ℝ (fun y ↦ D * (deriv (c t) y - sgn * (4 * wOpposite t y * c t y / W) *
          nx t y)) x ∧
        deriv (fun s ↦ c s x) t + deriv (fun y ↦ c t y * u t y) x =
          deriv (fun y ↦ D * (deriv (c t) y - sgn * (4 * wOpposite t y * c t y / W) *
            nx t y)) x :=
  Iff.rfl

/-- Calculus derivation of Eq. (`\ref{0.6}`) (`IsOneDimSimplifiedPhasePDEOn`) from Eq. (`\ref{0.3}`)
(`IsOneDimPhaseAveragedPDEOn`) under $c_i = w_i \overline{\widetilde{c}}_i$ and the interface
advection law $\partial_t w_i + u \partial_x w_i = 0$. -/
theorem oneDim_simplify_eq_of_advected_phi {D : ℝ} {I Ω : Set ℝ}
    {c w cBar u : ℝ → ℝ → ℝ}
    (hc : ∀ t x, c t x = w t x * cBar t x)
    (hw_t : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hw_x : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (w t) x)
    (hcBar_x : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (cBar t) x)
    (hu_x : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (u t) x)
    (hadv : ∀ t ∈ I, ∀ x ∈ Ω, deriv (fun s ↦ w s x) t + u t x * deriv (w t) x = 0)
    (havg : IsOneDimPhaseAveragedPDEOn D I Ω cBar u) :
    IsOneDimSimplifiedPhasePDEOn D I Ω c w cBar u := by
  intro t ht x hx
  rcases havg t ht x hx with ⟨hcBar_t, hcu_x, hdiff_x, hpde⟩
  have hct : DifferentiableAt ℝ (fun s ↦ c s x) t := by
    have hfn : (fun s ↦ c s x) = fun s ↦ w s x * cBar s x := funext fun s ↦ hc s x
    rw [hfn]
    exact (hw_t t ht x hx).mul hcBar_t
  have hcux : DifferentiableAt ℝ (fun y ↦ c t y * u t y) x := by
    have hfn : (fun y ↦ c t y * u t y) = fun y ↦ (w t y * cBar t y) * u t y :=
      funext fun y ↦ by rw [hc t y]
    rw [hfn]
    exact ((hw_x t ht x hx).mul (hcBar_x t ht x hx)).mul (hu_x t ht x hx)
  refine ⟨hct, hcux, hdiff_x, ?_⟩
  have hdt : deriv (fun s ↦ c s x) t =
      deriv (fun s ↦ w s x) t * cBar t x + w t x * deriv (fun s ↦ cBar s x) t := by
    have hfn : (fun s ↦ c s x) = fun s ↦ w s x * cBar s x := funext fun s ↦ hc s x
    rw [hfn]
    exact deriv_mul (hw_t t ht x hx) hcBar_t
  have hdx : deriv (fun y ↦ c t y * u t y) x =
      deriv (w t) x * (cBar t x * u t x) + w t x * deriv (fun y ↦ cBar t y * u t y) x := by
    have hfn : (fun y ↦ c t y * u t y) = fun y ↦ w t y * (cBar t y * u t y) :=
      funext fun y ↦ by rw [hc t y]; ring
    rw [hfn]
    exact deriv_mul (hw_x t ht x hx) ((hcBar_x t ht x hx).mul (hu_x t ht x hx))
  rw [hdt, hdx]
  have hadv_term := hadv t ht x hx
  linear_combination w t x * hpde + cBar t x * hadv_term

/-- Genuine 1D quotient-rule derivation for Eq. (`\ref{0.7}`) on phase 1:
if $c_1, \phi : \mathbb{R} \to \mathbb{R}$ are differentiable at $x$ with $\phi(x) \neq 0$ and
$\phi'(x) = \frac{4\phi(x)(1-\phi(x))}{W} n_x$, then
$$
\phi(x) \frac{d}{dx}\left(\frac{c_1}{\phi}\right)(x)
= \frac{dc_1}{dx}(x) - \frac{4(1-\phi(x)) c_1(x)}{W} n_x.
$$ -/
theorem oneDim_phase_weighted_deriv_one {W nx x : ℝ} {c₁ φ : ℝ → ℝ}
    (hc₁ : DifferentiableAt ℝ c₁ x) (hφ : DifferentiableAt ℝ φ x) (hφ0 : φ x ≠ 0)
    (hgrad : deriv φ x = 4 * φ x * (1 - φ x) / W * nx) :
    φ x * deriv (fun y ↦ c₁ y / φ y) x =
      deriv c₁ x - 4 * (1 - φ x) * c₁ x / W * nx := by
  have hq : deriv (fun y ↦ c₁ y / φ y) x =
      (deriv c₁ x * φ x - c₁ x * deriv φ x) / φ x ^ 2 :=
    deriv_fun_div hc₁ hφ hφ0
  rw [hq, hgrad]
  field_simp [hφ0]

/-- Genuine 1D quotient-rule derivation for Eq. (`\ref{0.7}`) on phase 2:
if $c_2, \phi : \mathbb{R} \to \mathbb{R}$ are differentiable at $x$ with $1 - \phi(x) \neq 0$ and
$\phi'(x) = \frac{4\phi(x)(1-\phi(x))}{W} n_x$, then
$$
(1 - \phi(x)) \frac{d}{dx}\left(\frac{c_2}{1 - \phi}\right)(x)
= \frac{dc_2}{dx}(x) + \frac{4\phi(x) c_2(x)}{W} n_x.
$$ -/
theorem oneDim_phase_weighted_deriv_two {W nx x : ℝ} {c₂ φ : ℝ → ℝ}
    (hc₂ : DifferentiableAt ℝ c₂ x) (hφ : DifferentiableAt ℝ φ x) (hφ1 : 1 - φ x ≠ 0)
    (hgrad : deriv φ x = 4 * φ x * (1 - φ x) / W * nx) :
    (1 - φ x) * deriv (fun y ↦ c₂ y / (1 - φ y)) x =
      deriv c₂ x + 4 * φ x * c₂ x / W * nx := by
  have h1φ : DifferentiableAt ℝ (fun y ↦ 1 - φ y) x := (differentiableAt_const 1).sub hφ
  have hd1φ : deriv (fun y ↦ 1 - φ y) x = -deriv φ x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub hφ.hasDerivAt
    simp only [zero_sub] at h
    exact h.deriv
  have hq : deriv (fun y ↦ c₂ y / (1 - φ y)) x =
      (deriv c₂ x * (1 - φ x) - c₂ x * deriv (fun y ↦ 1 - φ y) x) / (1 - φ x) ^ 2 :=
    deriv_fun_div hc₂ h1φ hφ1
  rw [hq, hd1φ, hgrad]
  field_simp [hφ1]
  ring

/-- Calculus derivation of Eq. (`\ref{0.7}`) (`IsOneDimPhaseFluxPDEOn`) for phase 1 from
Eq. (`\ref{0.6}`) (`IsOneDimSimplifiedPhasePDEOn`) using $c_1 = \phi \overline{\widetilde{c}}_1$,
the non-mixing condition $D_1 \partial_x \overline{\widetilde{c}}_1 \partial_x \phi = 0$,
Eq. (`\ref{0.8}`), and `oneDim_phase_weighted_deriv_one`. -/
theorem oneDim_phaseFlux_of_simplify_eq_one {D W : ℝ} {I Ω : Set ℝ} (hΩ : IsOpen Ω)
    {c₁ φ c₁Bar nx u : ℝ → ℝ → ℝ}
    (hdiv_c : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (c₁ t) x)
    (hdiv_φ : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (φ t) x)
    (hφ0 : ∀ t ∈ I, ∀ x ∈ Ω, φ t x ≠ 0)
    (hcBar : ∀ t x, c₁Bar t x = c₁ t x / φ t x)
    (hgrad : ∀ t ∈ I, ∀ x ∈ Ω, deriv (φ t) x = 4 * φ t x * (1 - φ t x) / W * nx t x)
    (hnomix : ∀ t ∈ I, ∀ x ∈ Ω, D * deriv (c₁Bar t) x * deriv (φ t) x = 0)
    (hsimp : IsOneDimSimplifiedPhasePDEOn D I Ω c₁ φ c₁Bar u) :
    IsOneDimPhaseFluxPDEOn D W 1 I Ω c₁ (fun t x ↦ 1 - φ t x) nx u := by
  intro t ht x hx
  rcases hsimp t ht x hx with ⟨hct, hcux, hdiff_x, hpde⟩
  have hflux_eq : ∀ y ∈ Ω,
      D * (deriv (c₁ t) y - 1 * (4 * (1 - φ t y) * c₁ t y / W) * nx t y) =
        φ t y * (D * deriv (c₁Bar t) y) := by
    intro y hy
    have hq := oneDim_phase_weighted_deriv_one (W := W) (nx := nx t y)
      (hdiv_c t ht y hy) (hdiv_φ t ht y hy) (hφ0 t ht y hy) (hgrad t ht y hy)
    have hcBar_y : deriv (c₁Bar t) y = deriv (fun z ↦ c₁ t z / φ t z) y := by
      congr 1; ext z; exact hcBar t z
    rw [← hcBar_y] at hq
    linear_combination -D * hq
  have hflux_nhds : (fun y ↦ D * (deriv (c₁ t) y -
        1 * (4 * (1 - φ t y) * c₁ t y / W) * nx t y)) =ᶠ[𝓝 x]
      (fun y ↦ φ t y * (D * deriv (c₁Bar t) y)) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hflux_eq y hy
  have hprod_diff : DifferentiableAt ℝ (fun y ↦ φ t y * (D * deriv (c₁Bar t) y)) x :=
    (hdiv_φ t ht x hx).mul hdiff_x
  have hflux_diff : DifferentiableAt ℝ (fun y ↦ D * (deriv (c₁ t) y -
      1 * (4 * (1 - φ t y) * c₁ t y / W) * nx t y)) x :=
    hprod_diff.congr_of_eventuallyEq hflux_nhds
  refine ⟨hct, hcux, hflux_diff, ?_⟩
  have hdm : deriv (fun y ↦ φ t y * (D * deriv (c₁Bar t) y)) x =
      deriv (φ t) x * (D * deriv (c₁Bar t) x) + φ t x * deriv (fun y ↦ D * deriv (c₁Bar t) y) x :=
    deriv_fun_mul (hdiv_φ t ht x hx) hdiff_x
  rw [hflux_nhds.deriv_eq, hdm]
  have hnomix_x : deriv (φ t) x * (D * deriv (c₁Bar t) x) = 0 := by
    linear_combination hnomix t ht x hx
  linarith [hpde, hnomix_x]

/-- Symmetric calculus derivation of Eq. (`\ref{0.7}`) (`IsOneDimPhaseFluxPDEOn`) for phase 2
from Eq. (`\ref{0.6}`) (`IsOneDimSimplifiedPhasePDEOn`) using
$c_2 = (1 - \phi) \overline{\widetilde{c}}_2$, the non-mixing condition
$D_2 \partial_x \overline{\widetilde{c}}_2 \partial_x \phi = 0$, Eq. (`\ref{0.8}`), and
`oneDim_phase_weighted_deriv_two`. -/
theorem oneDim_phaseFlux_of_simplify_eq_two {D W : ℝ} {I Ω : Set ℝ} (hΩ : IsOpen Ω)
    {c₂ φ c₂Bar nx u : ℝ → ℝ → ℝ}
    (hdiv_c : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (c₂ t) x)
    (hdiv_φ : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (φ t) x)
    (hφ1 : ∀ t ∈ I, ∀ x ∈ Ω, 1 - φ t x ≠ 0)
    (hcBar : ∀ t x, c₂Bar t x = c₂ t x / (1 - φ t x))
    (hgrad : ∀ t ∈ I, ∀ x ∈ Ω, deriv (φ t) x = 4 * φ t x * (1 - φ t x) / W * nx t x)
    (hnomix : ∀ t ∈ I, ∀ x ∈ Ω, D * deriv (c₂Bar t) x * deriv (φ t) x = 0)
    (hsimp : IsOneDimSimplifiedPhasePDEOn D I Ω c₂ (fun t x ↦ 1 - φ t x) c₂Bar u) :
    IsOneDimPhaseFluxPDEOn D W (-1) I Ω c₂ φ nx u := by
  intro t ht x hx
  rcases hsimp t ht x hx with ⟨hct, hcux, hdiff_x, hpde⟩
  have hflux_eq : ∀ y ∈ Ω,
      D * (deriv (c₂ t) y - (-1) * (4 * φ t y * c₂ t y / W) * nx t y) =
        (1 - φ t y) * (D * deriv (c₂Bar t) y) := by
    intro y hy
    have hq := oneDim_phase_weighted_deriv_two (W := W) (nx := nx t y)
      (hdiv_c t ht y hy) (hdiv_φ t ht y hy) (hφ1 t ht y hy) (hgrad t ht y hy)
    have hcBar_y : deriv (c₂Bar t) y = deriv (fun z ↦ c₂ t z / (1 - φ t z)) y := by
      congr 1; ext z; exact hcBar t z
    rw [← hcBar_y] at hq
    linear_combination -D * hq
  have hflux_nhds : (fun y ↦ D * (deriv (c₂ t) y -
        (-1) * (4 * φ t y * c₂ t y / W) * nx t y)) =ᶠ[𝓝 x]
      (fun y ↦ (1 - φ t y) * (D * deriv (c₂Bar t) y)) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hflux_eq y hy
  have h1φ : DifferentiableAt ℝ (fun y ↦ 1 - φ t y) x :=
    (differentiableAt_const 1).sub (hdiv_φ t ht x hx)
  have hprod_diff : DifferentiableAt ℝ (fun y ↦ (1 - φ t y) * (D * deriv (c₂Bar t) y)) x :=
    h1φ.mul hdiff_x
  have hflux_diff : DifferentiableAt ℝ (fun y ↦ D * (deriv (c₂ t) y -
      (-1) * (4 * φ t y * c₂ t y / W) * nx t y)) x :=
    hprod_diff.congr_of_eventuallyEq hflux_nhds
  refine ⟨hct, hcux, hflux_diff, ?_⟩
  have hd1φ : deriv (fun y ↦ 1 - φ t y) x = -deriv (φ t) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hdiv_φ t ht x hx).hasDerivAt
    simp only [zero_sub] at h
    exact h.deriv
  have hdm : deriv (fun y ↦ (1 - φ t y) * (D * deriv (c₂Bar t) y)) x =
      deriv (fun y ↦ 1 - φ t y) x * (D * deriv (c₂Bar t) x) +
        (1 - φ t x) * deriv (fun y ↦ D * deriv (c₂Bar t) y) x :=
    deriv_fun_mul h1φ hdiff_x
  rw [hflux_nhds.deriv_eq, hdm, hd1φ]
  have hnomix_x : deriv (φ t) x * (D * deriv (c₂Bar t) x) = 0 := by
    linear_combination hnomix t ht x hx
  linarith [hpde, hnomix_x]

/-- Mixed interfacial diffusivity $D_m = \frac{D_1 D_2}{K_{\mathrm{eq}} D_1 (1 - \phi) + D_2 \phi}$
in Eq. (189). -/
noncomputable def mixedDiffusivity (D₁ D₂ KEq φ : ℝ) : ℝ :=
  (D₁ * D₂) / (KEq * D₁ * (1 - φ) + D₂ * φ)

/-- Unfolding lemma for `mixedDiffusivity`. -/
theorem mixedDiffusivity_def (D₁ D₂ KEq φ : ℝ) :
    mixedDiffusivity D₁ D₂ KEq φ = (D₁ * D₂) / (KEq * D₁ * (1 - φ) + D₂ * φ) :=
  rfl

/-- Positivity of `mixedDiffusivity` when $D_1, D_2, K_{\mathrm{eq}} > 0$ and $\phi \in [0, 1]$. -/
theorem mixedDiffusivity_pos {D₁ D₂ KEq φ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hK : 0 < KEq) (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ 1) :
    0 < mixedDiffusivity D₁ D₂ KEq φ := by
  rw [mixedDiffusivity_def]
  refine div_pos (mul_pos hD₁ hD₂) ?_
  have h1 : 0 ≤ KEq * D₁ * (1 - φ) := mul_nonneg (mul_nonneg hK.le hD₁.le) (sub_nonneg.mpr hφ₁)
  by_cases hφ : φ = 0
  · subst hφ; norm_num; exact mul_pos hK hD₁
  · have hφpos : 0 < φ := lt_of_le_of_ne hφ₀ (Ne.symm hφ)
    linarith [mul_pos hD₂ hφpos]

/-- Interfacial mass/heat transfer relaxation source term
$A D_m [K_{\mathrm{eq}} c_2 \phi - c_1 (1 - \phi)]$ in Eq. (`\ref{two-scalar_1}`). -/
noncomputable def interfacialTransferSource (A Dm KEq φ c₁ c₂ : ℝ) : ℝ :=
  A * Dm * (KEq * c₂ * φ - c₁ * (1 - φ))

/-- Unfolding lemma for `interfacialTransferSource`. -/
theorem interfacialTransferSource_def (A Dm KEq φ c₁ c₂ : ℝ) :
    interfacialTransferSource A Dm KEq φ c₁ c₂ =
      A * Dm * (KEq * c₂ * φ - c₁ * (1 - φ)) :=
  rfl

/-- Interfacial gradient correction term $-D_m \nabla \phi \cdot \nabla(c_1 + K_{\mathrm{eq}} c_2)$
in Eq. (`\ref{two-scalar_1}`). -/
noncomputable def interfaceGradientSource {d : ℕ} (Dm : ℝ)
    (gradPhi gradCombined : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -Dm * inner ℝ gradPhi gradCombined

/-- Unfolding lemma for `interfaceGradientSource`. -/
theorem interfaceGradientSource_def {d : ℕ} (Dm : ℝ)
    (gradPhi gradCombined : EuclideanSpace ℝ (Fin d)) :
    interfaceGradientSource Dm gradPhi gradCombined = -Dm * inner ℝ gradPhi gradCombined :=
  rfl

/-- Species-1 diffusive flux vector
$D_1 \left(\nabla c_1 - \frac{4(1-\phi)c_1}{W}\mathbf{n}\right)$ in Eq. (`\ref{two-scalar_1}`). -/
noncomputable def twoScalarDiffusiveFlux1 {d : ℕ} (D₁ W φ c₁ : ℝ)
    (gradPhi gradC₁ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  D₁ • (gradC₁ - (4 * (1 - φ) * c₁ / W) • unitNormal gradPhi)

/-- Unfolding lemma for `twoScalarDiffusiveFlux1`. -/
theorem twoScalarDiffusiveFlux1_def {d : ℕ} (D₁ W φ c₁ : ℝ)
    (gradPhi gradC₁ : EuclideanSpace ℝ (Fin d)) :
    twoScalarDiffusiveFlux1 D₁ W φ c₁ gradPhi gradC₁ =
      D₁ • (gradC₁ - (4 * (1 - φ) * c₁ / W) • unitNormal gradPhi) :=
  rfl

/-- Species-2 diffusive flux vector
$D_2 \left(\nabla c_2 + \frac{4\phi c_2}{W}\mathbf{n}\right)$ in Eq. (`\ref{1.1}`b). -/
noncomputable def twoScalarDiffusiveFlux2 {d : ℕ} (D₂ W φ c₂ : ℝ)
    (gradPhi gradC₂ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  D₂ • (gradC₂ + (4 * φ * c₂ / W) • unitNormal gradPhi)

/-- Unfolding lemma for `twoScalarDiffusiveFlux2`. -/
theorem twoScalarDiffusiveFlux2_def {d : ℕ} (D₂ W φ c₂ : ℝ)
    (gradPhi gradC₂ : EuclideanSpace ℝ (Fin d)) :
    twoScalarDiffusiveFlux2 D₂ W φ c₂ gradPhi gradC₂ =
      D₂ • (gradC₂ + (4 * φ * c₂ / W) • unitNormal gradPhi) :=
  rfl

/-- Classical solutions of the coupled two-scalar mass/heat transfer PDE system (`\ref{1.1}`) on
$I \times \Omega \subseteq \mathbb{R} \times \mathbb{R}^d$ with mixed diffusivity
$D_m = \mathrm{mixedDiffusivity}\;D_1\;D_2\;K_{\mathrm{eq}}\;\phi$:
- Species 1 (`\ref{two-scalar_1}`):
$$
\partial_t c_1 + \nabla \cdot (c_1 \mathbf{u}) = \nabla \cdot \left[D_1 \left(\nabla c_1
- \frac{4(1-\phi)c_1}{W}\mathbf{n}\right)\right]
+ A D_m [K_{\mathrm{eq}} c_2 \phi - c_1 (1 - \phi)]
- D_m \nabla \phi \cdot \nabla(c_1 + K_{\mathrm{eq}} c_2),
$$
- Species 2 (`\ref{1.1}`b):
$$
\partial_t c_2 + \nabla \cdot (c_2 \mathbf{u}) = \nabla \cdot \left[D_2 \left(\nabla c_2
+ \frac{4\phi c_2}{W}\mathbf{n}\right)\right]
+ A D_m [c_1 (1 - \phi) - K_{\mathrm{eq}} c_2 \phi]
+ D_m \nabla \phi \cdot \nabla(c_1 + K_{\mathrm{eq}} c_2).
$$ -/
def IsTwoScalarOn {d : ℕ} (A W D₁ D₂ KEq : ℝ) (I : Set ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    let Dm := mixedDiffusivity D₁ D₂ KEq (φ t x)
    let gradPhi := ∇ (φ t) x
    let gradComb := ∇ (fun y ↦ c₁ t y + KEq * c₂ t y) x
    DifferentiableAt ℝ (fun s ↦ c₁ s x) t ∧
    DifferentiableAt ℝ (fun s ↦ c₂ s x) t ∧
    DifferentiableAt ℝ (fun y ↦ c₁ t y • u t y) x ∧
    DifferentiableAt ℝ (fun y ↦ c₂ t y • u t y) x ∧
    DifferentiableAt ℝ (fun y ↦ twoScalarDiffusiveFlux1 D₁ W (φ t y) (c₁ t y) (∇ (φ t) y)
      (∇ (c₁ t) y)) x ∧
    DifferentiableAt ℝ (fun y ↦ twoScalarDiffusiveFlux2 D₂ W (φ t y) (c₂ t y) (∇ (φ t) y)
      (∇ (c₂ t) y)) x ∧
    deriv (fun s ↦ c₁ s x) t + pointwiseDiv (fun y ↦ c₁ t y • u t y) x =
      pointwiseDiv (fun y ↦ twoScalarDiffusiveFlux1 D₁ W (φ t y) (c₁ t y) (∇ (φ t) y)
        (∇ (c₁ t) y)) x +
        interfacialTransferSource A Dm KEq (φ t x) (c₁ t x) (c₂ t x) +
        interfaceGradientSource Dm gradPhi gradComb ∧
    deriv (fun s ↦ c₂ s x) t + pointwiseDiv (fun y ↦ c₂ t y • u t y) x =
      pointwiseDiv (fun y ↦ twoScalarDiffusiveFlux2 D₂ W (φ t y) (c₂ t y) (∇ (φ t) y)
        (∇ (c₂ t) y)) x -
        interfacialTransferSource A Dm KEq (φ t x) (c₁ t x) (c₂ t x) -
        interfaceGradientSource Dm gradPhi gradComb

/-- Characterization of `IsTwoScalarOn`. -/
theorem isTwoScalarOn_iff {d : ℕ} {A W D₁ D₂ KEq : ℝ} {I : Set ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsTwoScalarOn A W D₁ D₂ KEq I Ω φ c₁ c₂ u ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        let Dm := mixedDiffusivity D₁ D₂ KEq (φ t x)
        let gradPhi := ∇ (φ t) x
        let gradComb := ∇ (fun y ↦ c₁ t y + KEq * c₂ t y) x
        DifferentiableAt ℝ (fun s ↦ c₁ s x) t ∧
        DifferentiableAt ℝ (fun s ↦ c₂ s x) t ∧
        DifferentiableAt ℝ (fun y ↦ c₁ t y • u t y) x ∧
        DifferentiableAt ℝ (fun y ↦ c₂ t y • u t y) x ∧
        DifferentiableAt ℝ (fun y ↦ twoScalarDiffusiveFlux1 D₁ W (φ t y) (c₁ t y) (∇ (φ t) y)
          (∇ (c₁ t) y)) x ∧
        DifferentiableAt ℝ (fun y ↦ twoScalarDiffusiveFlux2 D₂ W (φ t y) (c₂ t y) (∇ (φ t) y)
          (∇ (c₂ t) y)) x ∧
        deriv (fun s ↦ c₁ s x) t + pointwiseDiv (fun y ↦ c₁ t y • u t y) x =
          pointwiseDiv (fun y ↦ twoScalarDiffusiveFlux1 D₁ W (φ t y) (c₁ t y) (∇ (φ t) y)
            (∇ (c₁ t) y)) x +
            interfacialTransferSource A Dm KEq (φ t x) (c₁ t x) (c₂ t x) +
            interfaceGradientSource Dm gradPhi gradComb ∧
        deriv (fun s ↦ c₂ s x) t + pointwiseDiv (fun y ↦ c₂ t y • u t y) x =
          pointwiseDiv (fun y ↦ twoScalarDiffusiveFlux2 D₂ W (φ t y) (c₂ t y) (∇ (φ t) y)
            (∇ (c₂ t) y)) x -
            interfacialTransferSource A Dm KEq (φ t x) (c₁ t x) (c₂ t x) -
            interfaceGradientSource Dm gradPhi gradComb :=
  Iff.rfl

/-- Exact global conservation law for the two-scalar PDE system (`IsTwoScalarOn`):
summing the two PDEs cancels the interfacial transfer and gradient sources identically, giving
$\partial_t (c_1 + c_2) + \nabla \cdot ((c_1 + c_2)\mathbf{u})
= \nabla \cdot (\mathbf{J}_1 + \mathbf{J}_2)$. -/
theorem twoScalar_sum_conservation_on {d : ℕ} {A W D₁ D₂ KEq : ℝ} {I : Set ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsol : IsTwoScalarOn A W D₁ D₂ KEq I Ω φ c₁ c₂ u) :
    ∀ t ∈ I, ∀ x ∈ Ω,
      deriv (fun s ↦ c₁ s x + c₂ s x) t +
        pointwiseDiv (fun y ↦ (c₁ t y + c₂ t y) • u t y) x =
        pointwiseDiv (fun y ↦
          twoScalarDiffusiveFlux1 D₁ W (φ t y) (c₁ t y) (∇ (φ t) y) (∇ (c₁ t) y) +
          twoScalarDiffusiveFlux2 D₂ W (φ t y) (c₂ t y) (∇ (φ t) y) (∇ (c₂ t) y)) x := by
  intro t ht x hx
  rcases hsol t ht x hx with ⟨hc1t, hc2t, hc1u, hc2u, hj1, hj2, hpde1, hpde2⟩
  have hdt : deriv (fun s ↦ c₁ s x + c₂ s x) t =
      deriv (fun s ↦ c₁ s x) t + deriv (fun s ↦ c₂ s x) t :=
    deriv_add hc1t hc2t
  have hadv : pointwiseDiv (fun y ↦ (c₁ t y + c₂ t y) • u t y) x =
      pointwiseDiv (fun y ↦ c₁ t y • u t y) x +
      pointwiseDiv (fun y ↦ c₂ t y • u t y) x := by
    have hfn : (fun y ↦ (c₁ t y + c₂ t y) • u t y) =
        fun y ↦ c₁ t y • u t y + c₂ t y • u t y := funext fun y ↦ add_smul _ _ _
    rw [hfn]
    exact pointwiseDiv_fun_add hc1u hc2u
  have hdiff : pointwiseDiv (fun y ↦
      twoScalarDiffusiveFlux1 D₁ W (φ t y) (c₁ t y) (∇ (φ t) y) (∇ (c₁ t) y) +
      twoScalarDiffusiveFlux2 D₂ W (φ t y) (c₂ t y) (∇ (φ t) y) (∇ (c₂ t) y)) x =
      pointwiseDiv (fun y ↦
        twoScalarDiffusiveFlux1 D₁ W (φ t y) (c₁ t y) (∇ (φ t) y) (∇ (c₁ t) y)) x +
      pointwiseDiv (fun y ↦
        twoScalarDiffusiveFlux2 D₂ W (φ t y) (c₂ t y) (∇ (φ t) y) (∇ (c₂ t) y)) x :=
    pointwiseDiv_fun_add hj1 hj2
  rw [hdt, hadv, hdiff]
  linarith

/-! ### Section 2.4: Consistent one-scalar model reduction -/

/-- Effective diffusivity $D_{\mathrm{eff}} = D_1 K_{\mathrm{eq}} \phi + D_2 (1 - \phi)$
in Eq. (203). -/
noncomputable def effectiveDiffusivity (D₁ D₂ KEq φ : ℝ) : ℝ :=
  D₁ * KEq * φ + D₂ * (1 - φ)

/-- Unfolding lemma for `effectiveDiffusivity`. -/
theorem effectiveDiffusivity_def (D₁ D₂ KEq φ : ℝ) :
    effectiveDiffusivity D₁ D₂ KEq φ = D₁ * KEq * φ + D₂ * (1 - φ) :=
  rfl

/-- Effective equilibrium jump ratio $K_{\mathrm{eff}} = K_{\mathrm{eq}} \phi + (1 - \phi)$
in Eq. (207). -/
noncomputable def effectiveEquilibriumRatio (KEq φ : ℝ) : ℝ :=
  KEq * φ + (1 - φ)

/-- Unfolding lemma for `effectiveEquilibriumRatio`. -/
theorem effectiveEquilibriumRatio_def (KEq φ : ℝ) :
    effectiveEquilibriumRatio KEq φ = KEq * φ + (1 - φ) :=
  rfl

/-- Positivity of `effectiveEquilibriumRatio` when $K_{\mathrm{eq}} > 0$ and $\phi \in [0, 1]$. -/
theorem effectiveEquilibriumRatio_pos {KEq φ : ℝ}
    (hK : 0 < KEq) (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ 1) :
    0 < effectiveEquilibriumRatio KEq φ := by
  rw [effectiveEquilibriumRatio_def]
  by_cases hφ : φ = 0
  · subst hφ; norm_num
  · have hφpos : 0 < φ := lt_of_le_of_ne hφ₀ (Ne.symm hφ)
    linarith [mul_pos hK hφpos]

/-- Consistent 1D one-scalar model (`\ref{1.5}`):
$$
\partial_t c + \partial_x (c u)
= \partial_x \left[(D_1 \phi K_{\mathrm{eq}} + D_2 (1 - \phi))
\partial_x \overline{\widetilde{c}}_2\right].
$$ -/
def IsOneDimOneScalarOn (D₁ D₂ KEq : ℝ) (I Ω : Set ℝ)
    (c φ c₂Bar u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ c s x) t ∧
    DifferentiableAt ℝ (fun y ↦ c t y * u t y) x ∧
    DifferentiableAt ℝ (fun y ↦ effectiveDiffusivity D₁ D₂ KEq (φ t y) * deriv (c₂Bar t) y) x ∧
    deriv (fun s ↦ c s x) t + deriv (fun y ↦ c t y * u t y) x =
      deriv (fun y ↦ effectiveDiffusivity D₁ D₂ KEq (φ t y) * deriv (c₂Bar t) y) x

/-- Characterization of `IsOneDimOneScalarOn`. -/
theorem isOneDimOneScalarOn_iff {D₁ D₂ KEq : ℝ} {I Ω : Set ℝ}
    {c φ c₂Bar u : ℝ → ℝ → ℝ} :
    IsOneDimOneScalarOn D₁ D₂ KEq I Ω c φ c₂Bar u ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ c s x) t ∧
        DifferentiableAt ℝ (fun y ↦ c t y * u t y) x ∧
        DifferentiableAt ℝ (fun y ↦ effectiveDiffusivity D₁ D₂ KEq (φ t y) * deriv (c₂Bar t) y) x ∧
        deriv (fun s ↦ c s x) t + deriv (fun y ↦ c t y * u t y) x =
          deriv (fun y ↦ effectiveDiffusivity D₁ D₂ KEq (φ t y) * deriv (c₂Bar t) y) x :=
  Iff.rfl

/-- Classical solutions of the consistent one-scalar model (`\ref{31}`) on $I \times \Omega$:
$$
\frac{\partial c}{\partial t} + \nabla \cdot (c \mathbf{u})
= \nabla \cdot \left[D_{\mathrm{eff}} \nabla \left(\frac{c}{K_{\mathrm{eff}}}\right)\right].
$$ -/
def IsOneScalarOn {d : ℕ} (D₁ D₂ KEq : ℝ) (I : Set ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ c s x) t ∧
    DifferentiableAt ℝ (fun y ↦ c t y • u t y) x ∧
    DifferentiableAt ℝ (fun y ↦ effectiveDiffusivity D₁ D₂ KEq (φ t y) •
      ∇ (fun z ↦ c t z / effectiveEquilibriumRatio KEq (φ t z)) y) x ∧
    deriv (fun s ↦ c s x) t + pointwiseDiv (fun y ↦ c t y • u t y) x =
      pointwiseDiv (fun y ↦ effectiveDiffusivity D₁ D₂ KEq (φ t y) •
        ∇ (fun z ↦ c t z / effectiveEquilibriumRatio KEq (φ t z)) y) x

/-- Characterization of `IsOneScalarOn`. -/
theorem isOneScalarOn_iff {d : ℕ} {D₁ D₂ KEq : ℝ} {I : Set ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsOneScalarOn D₁ D₂ KEq I Ω φ c u ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ c s x) t ∧
        DifferentiableAt ℝ (fun y ↦ c t y • u t y) x ∧
        DifferentiableAt ℝ (fun y ↦ effectiveDiffusivity D₁ D₂ KEq (φ t y) •
          ∇ (fun z ↦ c t z / effectiveEquilibriumRatio KEq (φ t z)) y) x ∧
        deriv (fun s ↦ c s x) t + pointwiseDiv (fun y ↦ c t y • u t y) x =
          pointwiseDiv (fun y ↦ effectiveDiffusivity D₁ D₂ KEq (φ t y) •
            ∇ (fun z ↦ c t z / effectiveEquilibriumRatio KEq (φ t z)) y) x :=
  Iff.rfl

/-- Under local thermodynamic equilibrium $c_1 (1 - \phi) = K_{\mathrm{eq}} c_2 \phi$ with
total concentration $c = c_1 + c_2$ and $K_{\mathrm{eff}} \neq 0$, the species concentrations are
uniquely determined as $c_1 = \frac{K_{\mathrm{eq}} \phi}{K_{\mathrm{eff}}} c$ and
$c_2 = \frac{1 - \phi}{K_{\mathrm{eff}}} c$. -/
theorem equilibrium_species_partition {KEq φ c c₁ c₂ : ℝ}
    (hKeff : effectiveEquilibriumRatio KEq φ ≠ 0)
    (hsum : c₁ + c₂ = c)
    (heq : c₁ * (1 - φ) = KEq * c₂ * φ) :
    c₁ = KEq * φ / effectiveEquilibriumRatio KEq φ * c ∧
      c₂ = (1 - φ) / effectiveEquilibriumRatio KEq φ * c := by
  rw [effectiveEquilibriumRatio_def] at hKeff ⊢
  constructor
  · have h1 : c₁ * (KEq * φ + (1 - φ)) = KEq * φ * (c₁ + c₂) := by linarith
    rw [hsum] at h1
    field_simp
    linear_combination h1
  · have h2 : c₂ * (KEq * φ + (1 - φ)) = (1 - φ) * (c₁ + c₂) := by linarith
    rw [hsum] at h2
    rw [div_mul_eq_mul_div, eq_div_iff hKeff]
    linear_combination h2

/-- Derivation of the consistent 1D one-scalar model (`\ref{1.5}`) from the 1D simplified
phase equations (`\ref{0.6}`/`\ref{0.7}`) with $c = c_1 + c_2$ and thermodynamic equilibrium
$\overline{\widetilde{c}}_1 = K_{\mathrm{eq}} \overline{\widetilde{c}}_2$. -/
theorem isOneDimOneScalarOn_of_phaseFlux {D₁ D₂ KEq : ℝ} {I Ω : Set ℝ} (hΩ : IsOpen Ω)
    {c c₁ c₂ φ c₁Bar c₂Bar u : ℝ → ℝ → ℝ}
    (hc : ∀ t x, c t x = c₁ t x + c₂ t x)
    (heq : ∀ t x, c₁Bar t x = KEq * c₂Bar t x)
    (hc₂Bar_diff : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (c₂Bar t) x)
    (h1 : IsOneDimSimplifiedPhasePDEOn D₁ I Ω c₁ φ c₁Bar u)
    (h2 : IsOneDimSimplifiedPhasePDEOn D₂ I Ω c₂ (fun t x ↦ 1 - φ t x) c₂Bar u)
    (hnomix1 : ∀ t ∈ I, ∀ x ∈ Ω, D₁ * deriv (c₁Bar t) x * deriv (φ t) x = 0)
    (hnomix2 : ∀ t ∈ I, ∀ x ∈ Ω, D₂ * deriv (c₂Bar t) x * deriv (φ t) x = 0)
    (hφ_x : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (φ t) x) :
    IsOneDimOneScalarOn D₁ D₂ KEq I Ω c φ c₂Bar u := by
  intro t ht x hx
  rcases h1 t ht x hx with ⟨hc1t, hc1u, hdiff1, hpde1⟩
  rcases h2 t ht x hx with ⟨hc2t, hc2u, hdiff2, hpde2⟩
  have hct : DifferentiableAt ℝ (fun s ↦ c s x) t := by
    have hfn : (fun s ↦ c s x) = fun s ↦ c₁ s x + c₂ s x := funext fun s ↦ hc s x
    rw [hfn]; exact hc1t.add hc2t
  have hcux : DifferentiableAt ℝ (fun y ↦ c t y * u t y) x := by
    have hfn : (fun y ↦ c t y * u t y) = fun y ↦ c₁ t y * u t y + c₂ t y * u t y :=
      funext fun y ↦ by rw [hc t y]; ring
    rw [hfn]; exact hc1u.add hc2u
  have hflux_eq : ∀ y ∈ Ω,
      effectiveDiffusivity D₁ D₂ KEq (φ t y) * deriv (c₂Bar t) y =
        φ t y * (D₁ * deriv (c₁Bar t) y) + (1 - φ t y) * (D₂ * deriv (c₂Bar t) y) := by
    intro y hy
    have hder1 : deriv (c₁Bar t) y = KEq * deriv (c₂Bar t) y := by
      have hfn : c₁Bar t = fun z ↦ KEq * c₂Bar t z := funext (heq t)
      rw [hfn]
      exact (hc₂Bar_diff t ht y hy).hasDerivAt.const_mul KEq |>.deriv
    rw [hder1, effectiveDiffusivity_def]
    ring
  have hflux_nhds :
      (fun y ↦ effectiveDiffusivity D₁ D₂ KEq (φ t y) * deriv (c₂Bar t) y) =ᶠ[𝓝 x]
        (fun y ↦ φ t y * (D₁ * deriv (c₁Bar t) y) + (1 - φ t y) * (D₂ * deriv (c₂Bar t) y)) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hflux_eq y hy
  have hprod1 : DifferentiableAt ℝ (fun y ↦ φ t y * (D₁ * deriv (c₁Bar t) y)) x :=
    (hφ_x t ht x hx).mul hdiff1
  have hprod2 : DifferentiableAt ℝ (fun y ↦ (1 - φ t y) * (D₂ * deriv (c₂Bar t) y)) x :=
    ((differentiableAt_const 1).sub (hφ_x t ht x hx)).mul hdiff2
  have hflux_diff :
      DifferentiableAt ℝ (fun y ↦ effectiveDiffusivity D₁ D₂ KEq (φ t y) * deriv (c₂Bar t) y) x :=
    (hprod1.add hprod2).congr_of_eventuallyEq hflux_nhds
  refine ⟨hct, hcux, hflux_diff, ?_⟩
  have hdt : deriv (fun s ↦ c s x) t =
      deriv (fun s ↦ c₁ s x) t + deriv (fun s ↦ c₂ s x) t := by
    have hfn : (fun s ↦ c s x) = fun s ↦ c₁ s x + c₂ s x := funext fun s ↦ hc s x
    rw [hfn]; exact deriv_add hc1t hc2t
  have hdx : deriv (fun y ↦ c t y * u t y) x =
      deriv (fun y ↦ c₁ t y * u t y) x + deriv (fun y ↦ c₂ t y * u t y) x := by
    have hfn : (fun y ↦ c t y * u t y) = fun y ↦ c₁ t y * u t y + c₂ t y * u t y :=
      funext fun y ↦ by rw [hc t y]; ring
    rw [hfn]; exact deriv_add hc1u hc2u
  have hd_one_sub : deriv (fun y ↦ 1 - φ t y) x = -deriv (φ t) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hφ_x t ht x hx).hasDerivAt
    simp only [zero_sub] at h
    exact h.deriv
  have hadd : deriv (fun y ↦ φ t y * (D₁ * deriv (c₁Bar t) y) +
        (1 - φ t y) * (D₂ * deriv (c₂Bar t) y)) x =
      deriv (fun y ↦ φ t y * (D₁ * deriv (c₁Bar t) y)) x +
        deriv (fun y ↦ (1 - φ t y) * (D₂ * deriv (c₂Bar t) y)) x :=
    deriv_fun_add hprod1 hprod2
  have hm1 : deriv (fun y ↦ φ t y * (D₁ * deriv (c₁Bar t) y)) x =
      deriv (φ t) x * (D₁ * deriv (c₁Bar t) x) + φ t x * deriv (fun y ↦ D₁ * deriv (c₁Bar t) y) x :=
    deriv_fun_mul (hφ_x t ht x hx) hdiff1
  have hm2 : deriv (fun y ↦ (1 - φ t y) * (D₂ * deriv (c₂Bar t) y)) x =
      deriv (fun y ↦ 1 - φ t y) x * (D₂ * deriv (c₂Bar t) x) +
        (1 - φ t x) * deriv (fun y ↦ D₂ * deriv (c₂Bar t) y) x :=
    deriv_fun_mul ((differentiableAt_const 1).sub (hφ_x t ht x hx)) hdiff2
  rw [hdt, hdx, hflux_nhds.deriv_eq, hadd, hm1, hm2, hd_one_sub]
  have hnm1 : deriv (φ t) x * (D₁ * deriv (c₁Bar t) x) = 0 := by
    linear_combination hnomix1 t ht x hx
  have hnm2 : deriv (φ t) x * (D₂ * deriv (c₂Bar t) x) = 0 := by
    linear_combination hnomix2 t ht x hx
  linarith [hpde1, hpde2, hnm1, hnm2]

/-- Genuine multivariable gradient identity underlying the reduction from the two-scalar
diffusive fluxes to the consistent one-scalar diffusive flux (`\ref{31}`):
at equilibrium where $c_1(x) = \frac{K_{\mathrm{eq}}\phi(x)}{K_{\mathrm{eff}}(x)} c(x)$ and
$c_2(x) = \frac{1-\phi(x)}{K_{\mathrm{eff}}(x)} c(x)$ with $K_{\mathrm{eff}} \neq 0$,
setting $q(x) := c(x) / K_{\mathrm{eff}}(\phi(x))$, if $\phi$ has unit-normal gradient
$\nabla \phi = \frac{4\phi(1-\phi)}{W}\mathbf{n}$, then
$$
D_1 \left(\nabla c_1 - \frac{4(1-\phi)c_1}{W}\mathbf{n}\right)
+ D_2 \left(\nabla c_2 + \frac{4\phi c_2}{W}\mathbf{n}\right)
= D_{\mathrm{eff}} \nabla \left(\frac{c}{K_{\mathrm{eff}}}\right).
$$ -/
theorem twoScalarDiffusiveFlux_equilibrium_add {d : ℕ} {D₁ D₂ KEq W : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {φ c c₁ c₂ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω)
    (hφ : DifferentiableAt ℝ φ x) (hc : DifferentiableAt ℝ c x)
    (hKeff : ∀ y ∈ Ω, effectiveEquilibriumRatio KEq (φ y) ≠ 0)
    (hc₁ : ∀ y ∈ Ω, c₁ y = KEq * φ y * (c y / effectiveEquilibriumRatio KEq (φ y)))
    (hc₂ : ∀ y ∈ Ω, c₂ y = (1 - φ y) * (c y / effectiveEquilibriumRatio KEq (φ y)))
    (hgrad : ∇ φ x = (4 * φ x * (1 - φ x) / W) • unitNormal (∇ φ x)) :
    twoScalarDiffusiveFlux1 D₁ W (φ x) (c₁ x) (∇ φ x) (∇ c₁ x) +
      twoScalarDiffusiveFlux2 D₂ W (φ x) (c₂ x) (∇ φ x) (∇ c₂ x) =
      effectiveDiffusivity D₁ D₂ KEq (φ x) •
        ∇ (fun y ↦ c y / effectiveEquilibriumRatio KEq (φ y)) x := by
  have hKeff_diff : DifferentiableAt ℝ (fun y ↦ effectiveEquilibriumRatio KEq (φ y)) x := by
    have hfn : (fun y ↦ effectiveEquilibriumRatio KEq (φ y)) =
        fun y ↦ KEq * φ y + (1 - φ y) := funext fun y ↦ effectiveEquilibriumRatio_def _ _
    rw [hfn]
    exact (hφ.const_mul KEq).add ((differentiableAt_const 1).sub hφ)
  have hq_diff : DifferentiableAt ℝ (fun y ↦ c y / effectiveEquilibriumRatio KEq (φ y)) x := by
    have hinv : DifferentiableAt ℝ (fun y ↦ (effectiveEquilibriumRatio KEq (φ y))⁻¹) x :=
      hKeff_diff.inv (hKeff x hx)
    have hdiv : (fun y ↦ c y / effectiveEquilibriumRatio KEq (φ y)) =
        fun y ↦ c y * (effectiveEquilibriumRatio KEq (φ y))⁻¹ :=
      funext fun y ↦ div_eq_mul_inv _ _
    rw [hdiv]
    exact hc.mul hinv
  set q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ c y / effectiveEquilibriumRatio KEq (φ y)
  have hgrad_c₁ : ∇ c₁ x =
      (KEq * q x) • ∇ φ x + (KEq * φ x) • ∇ q x := by
    have hnhds : c₁ =ᶠ[𝓝 x] fun y ↦ (KEq * φ y) * q y := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hc₁ y hy
    have hg1 : HasGradientAt (fun y ↦ KEq * φ y) (KEq • ∇ φ x) x := by
      have h := (hφ.const_mul KEq).hasGradientAt
      have hgrad_cm : ∇ (fun y ↦ KEq * φ y) x = KEq • ∇ φ x := by
        have hfn : (fun y ↦ KEq * φ y) = KEq • φ := funext fun y ↦ smul_eq_mul KEq (φ y)
        rw [hfn, TauCeti.gradient_const_smul]
        simp
      rwa [hgrad_cm] at h
    have hg2 : HasGradientAt q (∇ q x) x := hq_diff.hasGradientAt
    have hprod : HasGradientAt (fun y ↦ (KEq * φ y) * q y)
        (q x • (KEq • ∇ φ x) + (KEq * φ x) • ∇ q x) x := by
      rw [hasGradientAt_iff_hasFDerivAt] at hg1 hg2 ⊢
      refine (hg1.mul hg2).congr_fderiv ?_
      ext v
      simp only [map_add, map_smul, add_apply, smul_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul]
      ring
    rw [hnhds.gradient_eq, hprod.gradient]
    simp [smul_smul, mul_comm]
  have hgrad_c₂ : ∇ c₂ x =
      (-q x) • ∇ φ x + (1 - φ x) • ∇ q x := by
    have hnhds : c₂ =ᶠ[𝓝 x] fun y ↦ (1 - φ y) * q y := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hc₂ y hy
    have hg1 : HasGradientAt (fun y ↦ 1 - φ y) (-∇ φ x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hsub := (hasFDerivAt_const (1 : ℝ) x).sub hφ.hasGradientAt
      refine hsub.congr_fderiv ?_
      ext v
      simp
    have hg2 : HasGradientAt q (∇ q x) x := hq_diff.hasGradientAt
    have hprod : HasGradientAt (fun y ↦ (1 - φ y) * q y)
        (q x • (-∇ φ x) + (1 - φ x) • ∇ q x) x := by
      rw [hasGradientAt_iff_hasFDerivAt] at hg1 hg2 ⊢
      refine (hg1.mul hg2).congr_fderiv ?_
      ext v
      simp only [map_add, map_smul, map_neg, add_apply, smul_apply, neg_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul]
      ring
    rw [hnhds.gradient_eq, hprod.gradient]
    simp [smul_neg]
  have hJ1 : twoScalarDiffusiveFlux1 D₁ W (φ x) (c₁ x) (∇ φ x) (∇ c₁ x) =
      (D₁ * KEq * φ x) • ∇ q x := by
    rw [twoScalarDiffusiveFlux1_def, hgrad_c₁, hc₁ x hx]
    set n := unitNormal (∇ φ x)
    rw [hgrad, smul_smul]
    have hcancel : (KEq * q x) * (4 * φ x * (1 - φ x) / W) -
        4 * (1 - φ x) * (KEq * φ x * q x) / W = 0 := by ring
    ext α
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have h0 := hcancel
    linear_combination D₁ * n α * h0
  have hJ2 : twoScalarDiffusiveFlux2 D₂ W (φ x) (c₂ x) (∇ φ x) (∇ c₂ x) =
      (D₂ * (1 - φ x)) • ∇ q x := by
    rw [twoScalarDiffusiveFlux2_def, hgrad_c₂, hc₂ x hx]
    set n := unitNormal (∇ φ x)
    rw [hgrad, smul_smul]
    have hcancel : (-q x) * (4 * φ x * (1 - φ x) / W) +
        4 * φ x * ((1 - φ x) * q x) / W = 0 := by ring
    ext α
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h0 := hcancel
    linear_combination D₂ * n α * h0
  rw [hJ1, hJ2, ← add_smul, ← effectiveDiffusivity_def]

/-- Full PDE reduction theorem (`\ref{1.1}` $\to$ `\ref{31}`):
if $(c_1, c_2)$ solves the two-scalar system (`IsTwoScalarOn`) on $I \times \Omega$ (open $\Omega$),
satisfies thermodynamic equilibrium $c_1(1-\phi) = K_{\mathrm{eq}} c_2 \phi$ with
$K_{\mathrm{eff}} \neq 0$, and the phase profile satisfies
$\nabla\phi = \frac{4\phi(1-\phi)}{W}\mathbf{n}$, then $c = c_1 + c_2$ solves the consistent
one-scalar PDE (`IsOneScalarOn`). -/
theorem isOneScalarOn_sum_of_isTwoScalar_under_equilibrium {d : ℕ} {A W D₁ D₂ KEq : ℝ}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {φ c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (φ t) x)
    (hc₁_diff : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (c₁ t) x)
    (hc₂_diff : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (c₂ t) x)
    (hKeff : ∀ t ∈ I, ∀ x ∈ Ω, effectiveEquilibriumRatio KEq (φ t x) ≠ 0)
    (heq : ∀ t ∈ I, ∀ x ∈ Ω, c₁ t x * (1 - φ t x) = KEq * c₂ t x * φ t x)
    (hgrad : ∀ t ∈ I, ∀ x ∈ Ω,
      ∇ (φ t) x = (4 * φ t x * (1 - φ t x) / W) • unitNormal (∇ (φ t) x))
    (hsol : IsTwoScalarOn A W D₁ D₂ KEq I Ω φ c₁ c₂ u) :
    IsOneScalarOn D₁ D₂ KEq I Ω φ (fun t x ↦ c₁ t x + c₂ t x) u := by
  intro t ht x hx
  set c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦ c₁ s y + c₂ s y
  have hcons := twoScalar_sum_conservation_on hsol t ht x hx
  rcases hsol t ht x hx with ⟨hc1t, hc2t, hc1u, hc2u, hj1, hj2, _, _⟩
  have hc₁_part : ∀ y ∈ Ω,
      c₁ t y = KEq * φ t y * (c t y / effectiveEquilibriumRatio KEq (φ t y)) := by
    intro y hy
    have hp := (equilibrium_species_partition (hKeff t ht y hy) (rfl : c₁ t y + c₂ t y = c t y)
      (heq t ht y hy)).1
    rw [hp]; ring
  have hc₂_part : ∀ y ∈ Ω,
      c₂ t y = (1 - φ t y) * (c t y / effectiveEquilibriumRatio KEq (φ t y)) := by
    intro y hy
    have hp := (equilibrium_species_partition (hKeff t ht y hy) (rfl : c₁ t y + c₂ t y = c t y)
      (heq t ht y hy)).2
    rw [hp]; ring
  have hflux_eq : ∀ y ∈ Ω,
      effectiveDiffusivity D₁ D₂ KEq (φ t y) •
        ∇ (fun z ↦ c t z / effectiveEquilibriumRatio KEq (φ t z)) y =
      twoScalarDiffusiveFlux1 D₁ W (φ t y) (c₁ t y) (∇ (φ t) y) (∇ (c₁ t) y) +
        twoScalarDiffusiveFlux2 D₂ W (φ t y) (c₂ t y) (∇ (φ t) y) (∇ (c₂ t) y) := by
    intro y hy
    exact (twoScalarDiffusiveFlux_equilibrium_add hΩ hy (hφ t ht y hy)
      ((hc₁_diff t ht y hy).add (hc₂_diff t ht y hy)) (hKeff t ht) hc₁_part hc₂_part
      (hgrad t ht y hy)).symm
  have hflux_nhds :
      (fun y ↦ effectiveDiffusivity D₁ D₂ KEq (φ t y) •
        ∇ (fun z ↦ c t z / effectiveEquilibriumRatio KEq (φ t z)) y) =ᶠ[𝓝 x]
      (fun y ↦ twoScalarDiffusiveFlux1 D₁ W (φ t y) (c₁ t y) (∇ (φ t) y) (∇ (c₁ t) y) +
        twoScalarDiffusiveFlux2 D₂ W (φ t y) (c₂ t y) (∇ (φ t) y) (∇ (c₂ t) y)) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hflux_eq y hy
  have hflux_diff : DifferentiableAt ℝ (fun y ↦ effectiveDiffusivity D₁ D₂ KEq (φ t y) •
      ∇ (fun z ↦ c t z / effectiveEquilibriumRatio KEq (φ t z)) y) x :=
    (hj1.add hj2).congr_of_eventuallyEq hflux_nhds
  have hcu_diff : DifferentiableAt ℝ (fun y ↦ c t y • u t y) x := by
    have hfn : (fun y ↦ c t y • u t y) = fun y ↦ c₁ t y • u t y + c₂ t y • u t y :=
      funext fun y ↦ add_smul _ _ _
    rw [hfn]; exact hc1u.add hc2u
  refine ⟨hc1t.add hc2t, hcu_diff, hflux_diff, ?_⟩
  have hdiv_eq :
      pointwiseDiv (fun y ↦ effectiveDiffusivity D₁ D₂ KEq (φ t y) •
        ∇ (fun z ↦ c t z / effectiveEquilibriumRatio KEq (φ t z)) y) x =
      pointwiseDiv (fun y ↦
        twoScalarDiffusiveFlux1 D₁ W (φ t y) (c₁ t y) (∇ (φ t) y) (∇ (c₁ t) y) +
        twoScalarDiffusiveFlux2 D₂ W (φ t y) (c₂ t y) (∇ (φ t) y) (∇ (c₂ t) y)) x := by
    simp only [pointwiseDiv_apply, hflux_nhds.fderiv_eq]
  rw [hdiv_eq]
  exact hcons

end Papers.arxiv_2402_15752

