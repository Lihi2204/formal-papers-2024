module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Kirisits, Kemal Raik, Otmar
   Scherzer, Christina Strohmenger, Jikai Yan, "Using the Transport of Intensity and the
   Transport of Phase Equation for Phase Retrieval", arXiv:2406.14143,
   https://arxiv.org/abs/2406.14143. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2406_14143.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Viscosity Approximation BVP and Cole–Hopf Linearization for TPE

Formalization of Section 4.2.1 of `arXiv:2406.14143`:
the regularized viscosity approximation boundary value problem for
the Transport of Phase Equation (TPE) on $\Omega = [0,1]^3$ and its Cole–Hopf linearization.

1. **Boundary value problem predicates**: `SolvesViscousTPEAt`, `SolvesViscousTPEBVP`,
   `SolvesColeHopfLinearAt`, and `SolvesColeHopfLinearBVP` on `unitCube`, `omegaSlice 0`, and
   `lateralBoundary`.
2. **Cole–Hopf transforms**: `coleHopfPhase` ($\phi^\epsilon = \epsilon \log \psi^\epsilon$) and
   its inverse `coleHopfPositive` ($\psi^\epsilon = \exp(\phi^\epsilon / \epsilon)$), together
   with positivity and round-trip identities.
3. **Differential identities**: longitudinal derivative `derivZ_coleHopfPhase`, transverse
   gradient `gradXY_coleHopfPhase`, and transverse Laplacian `laplacianXY_coleHopfPhase`.
4. **Equivalence and joint non-vacuity**: exact residual identity
   `viscousTPE_residual_coleHopfPhase`, pointwise and BVP equivalences
   `solvesViscousTPEAt_coleHopf_iff`, `solvesViscousTPEBVP_coleHopf_iff`,
   `solvesColeHopfLinearAt_inv_iff`, and `solvesColeHopfLinearBVP_inv_iff`, plus an explicit
   non-degenerate witness (`modelIntensity`, `modelPsi`, `modelPhi`) on `unitCube`.

## Main declarations

* `Papers.arxiv_2406_14143.SolvesViscousTPEAt`,
  `Papers.arxiv_2406_14143.SolvesViscousTPEBVP`
* `Papers.arxiv_2406_14143.SolvesColeHopfLinearAt`,
  `Papers.arxiv_2406_14143.SolvesColeHopfLinearBVP`
* `Papers.arxiv_2406_14143.coleHopfPhase`,
  `Papers.arxiv_2406_14143.coleHopfPositive`
* `Papers.arxiv_2406_14143.derivZ_coleHopfPhase`,
  `Papers.arxiv_2406_14143.gradXY_coleHopfPhase`,
  `Papers.arxiv_2406_14143.laplacianXY_coleHopfPhase`
* `Papers.arxiv_2406_14143.viscousTPE_residual_coleHopfPhase`,
  `Papers.arxiv_2406_14143.solvesViscousTPEAt_coleHopf_iff`,
  `Papers.arxiv_2406_14143.solvesViscousTPEBVP_coleHopf_iff`,
  `Papers.arxiv_2406_14143.solvesColeHopfLinearAt_inv_iff`,
  `Papers.arxiv_2406_14143.solvesColeHopfLinearBVP_inv_iff`
* `Papers.arxiv_2406_14143.modelIntensity`,
  `Papers.arxiv_2406_14143.modelPsi`,
  `Papers.arxiv_2406_14143.modelPhi`,
  `Papers.arxiv_2406_14143.exists_viscousTPEBVP_and_coleHopfLinearBVP`

## Source correspondence

- `\label{subsection: visco}` / `\label{eq:visc-bound}`: `SolvesViscousTPEAt`,
  `SolvesViscousTPEBVP`
- `\label{eq:colehopf}`: `coleHopfPhase`, `coleHopfPositive`, `SolvesColeHopfLinearAt`,
  `SolvesColeHopfLinearBVP`, `solvesViscousTPEBVP_coleHopf_iff`,
  `solvesColeHopfLinearBVP_inv_iff`
- Cole–Hopf derivative identities (`eq:colehopf` derivation): `derivZ_coleHopfPhase`,
  `gradXY_coleHopfPhase`, `laplacianXY_coleHopfPhase`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_14143

open InnerProductSpace Laplacian Set Topology
open scoped Gradient RealInnerProductSpace

/-! ### 1. Domain Inclusions on the Unit Cube -/

section DomainInclusions

/-- Any transverse slice $\Omega_z = [0,1]^2 \times \{z\}$ with $z \in [0,1]$ lies in
$\Omega = [0,1]^3$. -/
theorem omegaSlice_subset_unitCube {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    omegaSlice z ⊆ unitCube := by
  intro ⟨x, t⟩ ht
  rw [omegaSlice_def, Set.mem_prod, Set.mem_singleton_iff] at ht
  rw [unitCube_def, Set.mem_prod]
  exact ⟨ht.1, ht.2 ▸ hz⟩

/-- The unit square $[0,1]^2 \subseteq \mathbb{R}^2$ is closed. -/
theorem isClosed_unitSquare : IsClosed unitSquare := by
  rw [unitSquare_def]
  have h_eq : {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc 0 1} =
      ⋂ i : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) ⁻¹' Set.Icc 0 1 := by
    ext x
    simp
  rw [h_eq]
  exact isClosed_iInter fun i ↦
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i)

/-- The lateral boundary $\Gamma = (\partial [0,1]^2) \times [0,1]$ is contained in
$\Omega = [0,1]^3$. -/
theorem lateralBoundary_subset_unitCube : lateralBoundary ⊆ unitCube := by
  intro ⟨x, z⟩ hxz
  rw [lateralBoundary_def, Set.mem_prod] at hxz
  rw [unitCube_def, Set.mem_prod]
  exact ⟨isClosed_unitSquare.frontier_subset hxz.1, hxz.2⟩

end DomainInclusions

/-! ### 2. Viscosity Approximation and Cole–Hopf Linear BVP Predicates -/

section Predicates

/-- Pointwise viscous Transport of Phase Equation:
$2 k \phi_z - \epsilon \Delta_{\vx} \phi - \|\nabla_{\vx} \phi\|^2 = -\hat{I}$ at `(x, z)`. -/
def SolvesViscousTPEAt (k eps : ℝ) (I φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : Prop :=
  2 * k * derivZ φ x z - eps * Δ (fun y ↦ φ y z) x - ‖∇ (fun y ↦ φ y z) x‖ ^ 2 =
    -intensityHat I x z

/-- Unfolding equivalence for `SolvesViscousTPEAt`. -/
theorem solvesViscousTPEAt_iff (k eps : ℝ) (I φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    SolvesViscousTPEAt k eps I φ x z ↔
      2 * k * derivZ φ x z - eps * Δ (fun y ↦ φ y z) x - ‖∇ (fun y ↦ φ y z) x‖ ^ 2 =
        -intensityHat I x z :=
  Iff.rfl

/-- At vanishing viscosity $\epsilon = 0$, `SolvesViscousTPEAt` reduces to `SolvesTPEAt`. -/
@[simp]
theorem solvesViscousTPEAt_zero_iff (k : ℝ) (I φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    SolvesViscousTPEAt k 0 I φ x z ↔ SolvesTPEAt k I φ x z := by
  simp [solvesViscousTPEAt_iff, solvesTPEAt_iff]

/-- The viscosity approximation boundary value problem for the TPE on $\Omega = [0,1]^3$:
viscous TPE in `unitCube`, initial condition $\phi(\vx, 0) = g(\vx)$ on `omegaSlice 0`, and
virtual lateral boundary condition $\phi(\vx, z) = h(\vx, z)$ on `lateralBoundary`. -/
def SolvesViscousTPEBVP (k eps : ℝ) (I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (h φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : Prop :=
  (∀ x z, (x, z) ∈ unitCube → SolvesViscousTPEAt k eps I φ x z) ∧
    (∀ x, (x, 0) ∈ omegaSlice 0 → φ x 0 = g x) ∧
    (∀ x z, (x, z) ∈ lateralBoundary → φ x z = h x z)

/-- Unfolding equivalence for `SolvesViscousTPEBVP`. -/
theorem solvesViscousTPEBVP_iff (k eps : ℝ) (I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (h φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    SolvesViscousTPEBVP k eps I g h φ ↔
      (∀ x z, (x, z) ∈ unitCube → SolvesViscousTPEAt k eps I φ x z) ∧
        (∀ x, (x, 0) ∈ omegaSlice 0 → φ x 0 = g x) ∧
        (∀ x z, (x, z) ∈ lateralBoundary → φ x z = h x z) :=
  Iff.rfl

/-- Pointwise Cole–Hopf linearized PDE:
$2 k \psi_z - \epsilon \Delta_{\vx} \psi = -(\hat{I}/\epsilon)\psi$ at `(x, z)`.
Callers assume `eps ≠ 0` to avoid Mathlib's totalized division by zero. -/
def SolvesColeHopfLinearAt (k eps : ℝ) (I ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : Prop :=
  2 * k * derivZ ψ x z - eps * Δ (fun y ↦ ψ y z) x = -(intensityHat I x z / eps) * ψ x z

/-- Unfolding equivalence for `SolvesColeHopfLinearAt`. -/
theorem solvesColeHopfLinearAt_iff (k eps : ℝ) (I ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    SolvesColeHopfLinearAt k eps I ψ x z ↔
      2 * k * derivZ ψ x z - eps * Δ (fun y ↦ ψ y z) x =
        -(intensityHat I x z / eps) * ψ x z :=
  Iff.rfl

/-- The Cole–Hopf linearized boundary value problem on $\Omega = [0,1]^3$: linear PDE in
`unitCube`, initial condition $\psi(\vx, 0) = \exp(g(\vx)/\epsilon)$ on `omegaSlice 0`, and
lateral condition $\psi(\vx, z) = \exp(h(\vx, z)/\epsilon)$ on `lateralBoundary`. -/
def SolvesColeHopfLinearBVP (k eps : ℝ) (I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (h ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : Prop :=
  (∀ x z, (x, z) ∈ unitCube → SolvesColeHopfLinearAt k eps I ψ x z) ∧
    (∀ x, (x, 0) ∈ omegaSlice 0 → ψ x 0 = Real.exp (g x / eps)) ∧
    (∀ x z, (x, z) ∈ lateralBoundary → ψ x z = Real.exp (h x z / eps))

/-- Unfolding equivalence for `SolvesColeHopfLinearBVP`. -/
theorem solvesColeHopfLinearBVP_iff (k eps : ℝ) (I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (h ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    SolvesColeHopfLinearBVP k eps I g h ψ ↔
      (∀ x z, (x, z) ∈ unitCube → SolvesColeHopfLinearAt k eps I ψ x z) ∧
        (∀ x, (x, 0) ∈ omegaSlice 0 → ψ x 0 = Real.exp (g x / eps)) ∧
        (∀ x z, (x, z) ∈ lateralBoundary → ψ x z = Real.exp (h x z / eps)) :=
  Iff.rfl

end Predicates

/-! ### 3. Cole–Hopf Transforms and Inverse Identities -/

section Transforms

/-- Cole–Hopf phase recovery $\phi^\epsilon(\vx, z) = \epsilon \log \psi^\epsilon(\vx, z)$.
Callers assume `0 < ψ x z` and `eps ≠ 0`. -/
def coleHopfPhase (eps : ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : ℝ :=
  eps * Real.log (ψ x z)

/-- Definitional unfolding of `coleHopfPhase`. -/
theorem coleHopfPhase_def (eps : ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    coleHopfPhase eps ψ x z = eps * Real.log (ψ x z) :=
  rfl

/-- Inverse Cole–Hopf transform $\psi^\epsilon(\vx, z) = \exp(\phi^\epsilon(\vx, z)/\epsilon)$. -/
def coleHopfPositive (eps : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : ℝ :=
  Real.exp (φ x z / eps)

/-- Definitional unfolding of `coleHopfPositive`. -/
theorem coleHopfPositive_def (eps : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    coleHopfPositive eps φ x z = Real.exp (φ x z / eps) :=
  rfl

/-- The inverse Cole–Hopf field is strictly positive everywhere. -/
@[simp]
theorem coleHopfPositive_pos (eps : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    0 < coleHopfPositive eps φ x z :=
  Real.exp_pos _

/-- Left inverse identity: `coleHopfPhase eps (coleHopfPositive eps φ) = φ` for `eps ≠ 0`. -/
@[simp]
theorem coleHopfPhase_coleHopfPositive {eps : ℝ} (φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) (heps : eps ≠ 0) :
    coleHopfPhase eps (coleHopfPositive eps φ) x z = φ x z := by
  rw [coleHopfPhase_def, coleHopfPositive_def, Real.log_exp, mul_div_cancel₀ _ heps]

/-- Right inverse identity: `coleHopfPositive eps (coleHopfPhase eps ψ) = ψ` where `ψ > 0`
and `eps ≠ 0`. -/
theorem coleHopfPositive_coleHopfPhase {eps : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {z : ℝ} (heps : eps ≠ 0) (hψ : 0 < ψ x z) :
    coleHopfPositive eps (coleHopfPhase eps ψ) x z = ψ x z := by
  rw [coleHopfPositive_def, coleHopfPhase_def, mul_div_cancel_left₀ _ heps, Real.exp_log hψ]

/-- Boundary-value equivalence under the Cole–Hopf transform when `eps ≠ 0` and `0 < ψ x z`. -/
theorem coleHopfPhase_eq_iff {eps : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {z c : ℝ} (heps : eps ≠ 0) (hψ : 0 < ψ x z) :
    coleHopfPhase eps ψ x z = c ↔ ψ x z = Real.exp (c / eps) := by
  rw [coleHopfPhase_def]
  constructor
  · intro h
    have hlog : Real.log (ψ x z) = c / eps := by
      rw [eq_div_iff heps, mul_comm, h]
    rw [← Real.exp_log hψ, hlog]
  · intro h
    rw [h, Real.log_exp, mul_div_cancel₀ _ heps]

end Transforms

/-! ### 4. Cole–Hopf Derivative and Regularity Identities -/

section DerivativeIdentities

/-- Longitudinal derivative under the Cole–Hopf transform:
$\partial_z (\epsilon \log \psi) = \epsilon \psi_z / \psi$. -/
theorem derivZ_coleHopfPhase (eps : ℝ) {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {z : ℝ} (hψ : 0 < ψ x z)
    (hd : DifferentiableAt ℝ (ψ x) z) :
    derivZ (coleHopfPhase eps ψ) x z = eps * (derivZ ψ x z / ψ x z) := by
  have hfun : coleHopfPhase eps ψ x = fun t ↦ eps * Real.log (ψ x t) :=
    funext fun t ↦ coleHopfPhase_def eps ψ x t
  have hder : HasDerivAt (fun t ↦ eps * Real.log (ψ x t))
      (eps * ((ψ x z)⁻¹ * deriv (ψ x) z)) z :=
    ((Real.hasDerivAt_log hψ.ne').comp z hd.hasDerivAt).const_mul eps
  rw [derivZ_apply, hfun, hder.deriv, derivZ_apply]
  ring

/-- Transverse gradient under the Cole–Hopf transform:
$\nabla_{\vx} (\epsilon \log \psi) = (\epsilon / \psi) \nabla_{\vx} \psi$. -/
theorem gradXY_coleHopfPhase (eps : ℝ) {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {z : ℝ} (hψ : 0 < ψ x z)
    (hd : DifferentiableAt ℝ (fun y ↦ ψ y z) x) :
    ∇ (fun y ↦ coleHopfPhase eps ψ y z) x = (eps / ψ x z) • ∇ (fun y ↦ ψ y z) x := by
  have hfun : (fun y ↦ coleHopfPhase eps ψ y z) =
      (fun t ↦ eps * Real.log t) ∘ (fun y ↦ ψ y z) :=
    funext fun y ↦ coleHopfPhase_def eps ψ y z
  have hgrad : HasGradientAt ((fun t ↦ eps * Real.log t) ∘ (fun y ↦ ψ y z))
      ((eps * (ψ x z)⁻¹) • ∇ (fun y ↦ ψ y z) x) x :=
    ((Real.hasDerivAt_log hψ.ne').const_mul eps).comp_hasGradientAt
      (g := fun y ↦ ψ y z) hd.hasGradientAt
  rw [hfun, hgrad.gradient, div_eq_mul_inv]

/-- Transverse Laplacian under the Cole–Hopf transform via `ContDiffAt.laplacian_comp`:
$\Delta_{\vx} (\epsilon \log \psi) = \epsilon \Delta_{\vx}\psi / \psi -
\epsilon \|\nabla_{\vx}\psi\|^2 / \psi^2$. -/
theorem laplacianXY_coleHopfPhase (eps : ℝ) {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {z : ℝ} (hψ : 0 < ψ x z)
    (hc : ContDiffAt ℝ 2 (fun y ↦ ψ y z) x) :
    Δ (fun y ↦ coleHopfPhase eps ψ y z) x =
      eps * Δ (fun y ↦ ψ y z) x / ψ x z - eps * ‖∇ (fun y ↦ ψ y z) x‖ ^ 2 / (ψ x z) ^ 2 := by
  let F : ℝ → ℝ := fun t ↦ eps * Real.log t
  have hfun : (fun y ↦ coleHopfPhase eps ψ y z) = F ∘ (fun y ↦ ψ y z) :=
    funext fun y ↦ coleHopfPhase_def eps ψ y z
  have hF : ContDiffAt ℝ 2 F (ψ x z) :=
    contDiffAt_const.mul (Real.contDiffAt_log.mpr hψ.ne')
  have hlap := hF.laplacian_comp (q := fun y ↦ ψ y z) hc
  have hd1 : deriv F (ψ x z) = eps * (ψ x z)⁻¹ :=
    ((Real.hasDerivAt_log hψ.ne').const_mul eps).deriv
  have hev : deriv F =ᶠ[𝓝 (ψ x z)] fun t ↦ eps * t⁻¹ := by
    filter_upwards [eventually_ne_nhds hψ.ne'] with t ht
    exact ((Real.hasDerivAt_log ht).const_mul eps).deriv
  have hd2 : deriv (deriv F) (ψ x z) = -(eps / (ψ x z) ^ 2) := by
    rw [hev.deriv_eq, ((hasDerivAt_inv hψ.ne').const_mul eps).deriv]
    ring
  rw [hfun, hlap, hd1, hd2]
  ring

/-- Spatial $C^2$ regularity transfers to `coleHopfPositive`. -/
theorem contDiffAt_coleHopfPositive (eps : ℝ) {φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {z : ℝ} (hc : ContDiffAt ℝ 2 (fun y ↦ φ y z) x) :
    ContDiffAt ℝ 2 (fun y ↦ coleHopfPositive eps φ y z) x := by
  have hfun : (fun y ↦ coleHopfPositive eps φ y z) = fun y ↦ Real.exp (φ y z / eps) :=
    funext fun y ↦ coleHopfPositive_def eps φ y z
  rw [hfun]
  exact (hc.div_const eps).exp

/-- Longitudinal differentiability transfers to `coleHopfPositive`. -/
theorem differentiableAt_coleHopfPositive_z (eps : ℝ) {φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {z : ℝ} (hd : DifferentiableAt ℝ (φ x) z) :
    DifferentiableAt ℝ (coleHopfPositive eps φ x) z := by
  have hfun : coleHopfPositive eps φ x = fun t ↦ Real.exp (φ x t / eps) :=
    funext fun t ↦ coleHopfPositive_def eps φ x t
  rw [hfun]
  exact (hd.div_const eps).exp

end DerivativeIdentities

/-! ### 5. Equivalence of the Viscosity TPE and Cole–Hopf Linear BVPs -/

section Equivalences

/-- Exact residual factorization linking the viscous TPE for `coleHopfPhase eps ψ` to the
Cole–Hopf linear PDE for `ψ`. -/
theorem viscousTPE_residual_coleHopfPhase (k : ℝ) {eps : ℝ}
    (I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {z : ℝ} (heps : eps ≠ 0) (hψ : 0 < ψ x z)
    (hc : ContDiffAt ℝ 2 (fun y ↦ ψ y z) x) (hd : DifferentiableAt ℝ (ψ x) z) :
    2 * k * derivZ (coleHopfPhase eps ψ) x z -
        eps * Δ (fun y ↦ coleHopfPhase eps ψ y z) x -
        ‖∇ (fun y ↦ coleHopfPhase eps ψ y z) x‖ ^ 2 + intensityHat I x z =
      (eps / ψ x z) *
        (2 * k * derivZ ψ x z - eps * Δ (fun y ↦ ψ y z) x +
          (intensityHat I x z / eps) * ψ x z) := by
  have hd_xy : DifferentiableAt ℝ (fun y ↦ ψ y z) x := hc.differentiableAt (by norm_num)
  rw [derivZ_coleHopfPhase eps hψ hd, gradXY_coleHopfPhase eps hψ hd_xy,
    laplacianXY_coleHopfPhase eps hψ hc, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hψ_ne : ψ x z ≠ 0 := hψ.ne'
  field_simp
  ring

/-- Pointwise equivalence between `SolvesViscousTPEAt` for `coleHopfPhase eps ψ` and
`SolvesColeHopfLinearAt` for `ψ`. -/
theorem solvesViscousTPEAt_coleHopf_iff (k : ℝ) {eps : ℝ}
    (I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {z : ℝ} (heps : eps ≠ 0) (hψ : 0 < ψ x z)
    (hc : ContDiffAt ℝ 2 (fun y ↦ ψ y z) x) (hd : DifferentiableAt ℝ (ψ x) z) :
    SolvesViscousTPEAt k eps I (coleHopfPhase eps ψ) x z ↔
      SolvesColeHopfLinearAt k eps I ψ x z := by
  rw [solvesViscousTPEAt_iff, solvesColeHopfLinearAt_iff, ← sub_eq_zero,
    ← sub_eq_zero (b := -(intensityHat I x z / eps) * ψ x z),
    sub_neg_eq_add, neg_mul, sub_neg_eq_add,
    viscousTPE_residual_coleHopfPhase k I heps hψ hc hd,
    mul_eq_zero, or_iff_right (div_ne_zero heps hψ.ne')]

/-- Full BVP equivalence on $\Omega = [0,1]^3$: for `0 < eps` and a positive `ψ` that is
$C^2$ in $\vx$ and differentiable in $z$ on `unitCube`, `coleHopfPhase eps ψ` solves
`SolvesViscousTPEBVP` iff `ψ` solves `SolvesColeHopfLinearBVP`. -/
theorem solvesViscousTPEBVP_coleHopf_iff (k : ℝ) {eps : ℝ}
    (I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (h : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (heps : 0 < eps) (hpos : ∀ x z, (x, z) ∈ unitCube → 0 < ψ x z)
    (hc : ∀ x z, (x, z) ∈ unitCube → ContDiffAt ℝ 2 (fun y ↦ ψ y z) x)
    (hd : ∀ x z, (x, z) ∈ unitCube → DifferentiableAt ℝ (ψ x) z) :
    SolvesViscousTPEBVP k eps I g h (coleHopfPhase eps ψ) ↔
      SolvesColeHopfLinearBVP k eps I g h ψ := by
  rw [solvesViscousTPEBVP_iff, solvesColeHopfLinearBVP_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact forall₂_congr fun x z ↦ forall_congr' fun hxz ↦
      solvesViscousTPEAt_coleHopf_iff k I heps.ne' (hpos x z hxz) (hc x z hxz) (hd x z hxz)
  · refine forall_congr' fun x ↦ forall_congr' fun hx0 ↦ ?_
    have hcube : (x, (0 : ℝ)) ∈ unitCube :=
      omegaSlice_subset_unitCube (Set.left_mem_Icc.mpr zero_le_one) hx0
    exact coleHopfPhase_eq_iff heps.ne' (hpos x 0 hcube)
  · refine forall₂_congr fun x z ↦ forall_congr' fun hxz ↦ ?_
    exact coleHopfPhase_eq_iff heps.ne' (hpos x z (lateralBoundary_subset_unitCube hxz))

/-- Inverse pointwise equivalence starting from a phase function `φ`: `coleHopfPositive eps φ`
solves `SolvesColeHopfLinearAt` iff `φ` solves `SolvesViscousTPEAt`. -/
theorem solvesColeHopfLinearAt_inv_iff (k : ℝ) {eps : ℝ}
    (I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) {φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {z : ℝ} (heps : eps ≠ 0)
    (hc : ContDiffAt ℝ 2 (fun y ↦ φ y z) x) (hd : DifferentiableAt ℝ (φ x) z) :
    SolvesColeHopfLinearAt k eps I (coleHopfPositive eps φ) x z ↔
      SolvesViscousTPEAt k eps I φ x z := by
  have hinv : coleHopfPhase eps (coleHopfPositive eps φ) = φ :=
    funext fun y ↦ funext fun t ↦ coleHopfPhase_coleHopfPositive φ y t heps
  have heqv := solvesViscousTPEAt_coleHopf_iff k I heps (coleHopfPositive_pos eps φ x z)
    (contDiffAt_coleHopfPositive eps hc) (differentiableAt_coleHopfPositive_z eps hd)
  rw [hinv] at heqv
  exact heqv.symm

/-- Inverse BVP equivalence on $\Omega = [0,1]^3$ starting from a phase function `φ`:
`coleHopfPositive eps φ` solves `SolvesColeHopfLinearBVP` iff `φ` solves
`SolvesViscousTPEBVP`. -/
theorem solvesColeHopfLinearBVP_inv_iff (k : ℝ) {eps : ℝ}
    (I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (h : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) {φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (heps : 0 < eps)
    (hc : ∀ x z, (x, z) ∈ unitCube → ContDiffAt ℝ 2 (fun y ↦ φ y z) x)
    (hd : ∀ x z, (x, z) ∈ unitCube → DifferentiableAt ℝ (φ x) z) :
    SolvesColeHopfLinearBVP k eps I g h (coleHopfPositive eps φ) ↔
      SolvesViscousTPEBVP k eps I g h φ := by
  have hinv : coleHopfPhase eps (coleHopfPositive eps φ) = φ :=
    funext fun y ↦ funext fun t ↦ coleHopfPhase_coleHopfPositive φ y t heps.ne'
  have heqv := solvesViscousTPEBVP_coleHopf_iff k I g h heps
    (fun x z _ ↦ coleHopfPositive_pos eps φ x z)
    (fun x z hxz ↦ contDiffAt_coleHopfPositive eps (hc x z hxz))
    (fun x z hxz ↦ differentiableAt_coleHopfPositive_z eps (hd x z hxz))
  rw [hinv] at heqv
  exact heqv.symm

end Equivalences

/-! ### 6. Explicit Non-Degenerate Witness on the Unit Cube -/

section Witness

/-- Non-constant positive intensity $I(\vx, z) = \exp(2 x_0)$ with constant normalized
amplitude Laplacian $\hat{I} \equiv 1$. -/
def modelIntensity (x : EuclideanSpace ℝ (Fin 2)) (_z : ℝ) : ℝ :=
  Real.exp (2 * x 0)

/-- Definitional unfolding of `modelIntensity`. -/
theorem modelIntensity_def (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    modelIntensity x z = Real.exp (2 * x 0) :=
  rfl

/-- `modelIntensity` is strictly positive everywhere. -/
theorem modelIntensity_pos (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    0 < modelIntensity x z :=
  Real.exp_pos _

/-- The normalized Laplacian $\hat{I}$ of `modelIntensity` equals $1$ everywhere. -/
theorem intensityHat_modelIntensity (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    intensityHat modelIntensity x z = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ e₀
  have hL_apply : ∀ y : EuclideanSpace ℝ (Fin 2), L y = y 0 := fun y ↦ by
    simp [L, e₀, EuclideanSpace.inner_single_left]
  have hsqrt : (fun y ↦ Real.sqrt (modelIntensity y z)) = Real.exp ∘ L := by
    ext y
    rw [modelIntensity_def, Function.comp_apply, hL_apply y, two_mul, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos _).le]
  have hL_grad : ∇ (⇑L) x = e₀ :=
    (hasGradientAt_iff_hasFDerivAt.mpr L.hasFDerivAt).gradient
  have hL_lap : Δ (⇑L) x = 0 := by
    have hf2 : fderiv ℝ (fderiv ℝ (⇑L)) x = 0 := by
      have hfd : fderiv ℝ (⇑L) = fun _ ↦ L := funext fun y ↦ L.hasFDerivAt.fderiv
      rw [hfd]
      simp
    rw [TauCeti.laplacian_eq_traceL, hf2, map_zero]
  have he₀_norm : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.orthonormal_single.norm_eq_one 0, one_pow]
  have hlap_exp : Δ (Real.exp ∘ ⇑L) x = Real.exp (L x) := by
    rw [Real.contDiff_exp.contDiffAt.laplacian_comp L.contDiff.contDiffAt]
    simp [Real.deriv_exp, hL_grad, hL_lap, he₀_norm]
  have hsqrt_x : Real.sqrt (modelIntensity x z) = Real.exp (L x) := congrFun hsqrt x
  rw [intensityHat_def, hsqrt, hlap_exp, hsqrt_x, div_self (Real.exp_pos _).ne']

/-- Explicit positive solution of the Cole–Hopf linear BVP for `modelIntensity`:
$\psi(\vx, z) = (\|\vx\|^2 + \frac{2\epsilon}{k} z + 1) \exp(-z / (2 k \epsilon))$. -/
def modelPsi (k eps : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : ℝ :=
  (‖x‖ ^ 2 + 2 * eps / k * z + 1) * Real.exp (-(z / (2 * k * eps)))

/-- Definitional unfolding of `modelPsi`. -/
theorem modelPsi_def (k eps : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    modelPsi k eps x z = (‖x‖ ^ 2 + 2 * eps / k * z + 1) * Real.exp (-(z / (2 * k * eps))) :=
  rfl

/-- `modelPsi k eps` is strictly positive whenever `0 < k`, `0 < eps`, and `0 ≤ z`. -/
theorem modelPsi_pos {k eps : ℝ} (hk : 0 < k) (heps : 0 < eps)
    (x : EuclideanSpace ℝ (Fin 2)) {z : ℝ} (hz : 0 ≤ z) :
    0 < modelPsi k eps x z := by
  rw [modelPsi_def]
  have h1 : 0 < ‖x‖ ^ 2 + 2 * eps / k * z + 1 := by positivity
  exact mul_pos h1 (Real.exp_pos _)

/-- Spatial $C^2$ smoothness of `modelPsi k eps`. -/
theorem contDiffAt_modelPsi_xy (k eps : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    ContDiffAt ℝ 2 (fun y ↦ modelPsi k eps y z) x := by
  have hfun : (fun y ↦ modelPsi k eps y z) =
      fun y ↦ (‖y‖ ^ 2 + (2 * eps / k * z + 1)) * Real.exp (-(z / (2 * k * eps))) := by
    ext y
    rw [modelPsi_def]
    ring
  rw [hfun]
  exact (((contDiff_norm_sq ℝ).contDiffAt).add contDiffAt_const).mul contDiffAt_const

/-- Longitudinal differentiability of `modelPsi k eps`. -/
theorem differentiableAt_modelPsi_z (k eps : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    DifferentiableAt ℝ (modelPsi k eps x) z := by
  have hfun : modelPsi k eps x =
      fun t ↦ (‖x‖ ^ 2 + 2 * eps / k * t + 1) * Real.exp (-(t / (2 * k * eps))) :=
    funext fun t ↦ modelPsi_def k eps x t
  rw [hfun]
  have hu : DifferentiableAt ℝ (fun t ↦ ‖x‖ ^ 2 + 2 * eps / k * t + 1) z :=
    ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)).add
      (differentiableAt_const _)
  have hw : DifferentiableAt ℝ (fun t ↦ Real.exp (-(t / (2 * k * eps)))) z :=
    (differentiableAt_id.div_const _).neg.exp
  exact hu.mul hw

private lemma derivZ_modelPsi (k eps : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    derivZ (modelPsi k eps) x z =
      (2 * eps / k) * Real.exp (-(z / (2 * k * eps))) -
        (1 / (2 * k * eps)) * modelPsi k eps x z := by
  have hfun : modelPsi k eps x =
      fun t ↦ (‖x‖ ^ 2 + 2 * eps / k * t + 1) * Real.exp (-(t / (2 * k * eps))) :=
    funext fun t ↦ modelPsi_def k eps x t
  have hu : HasDerivAt (fun t ↦ ‖x‖ ^ 2 + 2 * eps / k * t + 1) (2 * eps / k) z := by
    simpa using (((hasDerivAt_id z).const_mul (2 * eps / k)).const_add (‖x‖ ^ 2)).add_const 1
  have hw : HasDerivAt (fun t ↦ Real.exp (-(t / (2 * k * eps))))
      (Real.exp (-(z / (2 * k * eps))) * -(1 / (2 * k * eps))) z := by
    have hlin : HasDerivAt (fun t ↦ -(t / (2 * k * eps))) (-(1 / (2 * k * eps))) z := by
      have h1 : HasDerivAt (fun t ↦ (-1 / (2 * k * eps)) * t) (-1 / (2 * k * eps)) z := by
        simpa using (hasDerivAt_id z).const_mul (-1 / (2 * k * eps))
      have heq : (fun t ↦ -(t / (2 * k * eps))) = fun t ↦ (-1 / (2 * k * eps)) * t := by
        ext t; ring
      rw [heq]
      convert h1 using 1
      ring
    exact hlin.exp
  rw [derivZ_apply, hfun, (hu.fun_mul hw).deriv]
  dsimp only
  ring

private lemma laplacianXY_modelPsi (k eps : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    Δ (fun y ↦ modelPsi k eps y z) x = 4 * Real.exp (-(z / (2 * k * eps))) := by
  let w : ℝ := Real.exp (-(z / (2 * k * eps)))
  let c : ℝ := 2 * eps / k * z + 1
  have hfun : (fun y ↦ modelPsi k eps y z) = w • ((fun y ↦ ‖y‖ ^ 2) + fun _ ↦ c) := by
    ext y
    rw [modelPsi_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hq : ContDiffAt ℝ 2 ((fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) + fun _ ↦ c) x :=
    (contDiff_norm_sq ℝ).contDiffAt.add contDiffAt_const
  rw [hfun, laplacian_smul w hq,
    (contDiff_norm_sq ℝ).contDiffAt.laplacian_add (contDiffAt_const (c := c)),
    TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin, laplacian_const]
  dsimp [w]
  ring

/-- Explicit Cole–Hopf phase solution $\phi = \epsilon \log \psi$ on `unitCube`. -/
def modelPhi (k eps : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : ℝ :=
  coleHopfPhase eps (modelPsi k eps) x z

/-- Definitional unfolding of `modelPhi`. -/
theorem modelPhi_def (k eps : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    modelPhi k eps x z = coleHopfPhase eps (modelPsi k eps) x z :=
  rfl

/-- `modelPsi k eps` solves `SolvesColeHopfLinearBVP` for `modelIntensity` with matching
initial and lateral boundary data for every `k > 0` and `eps > 0`. -/
theorem modelPsi_solvesColeHopfLinearBVP {k eps : ℝ} (hk : 0 < k) (heps : 0 < eps) :
    SolvesColeHopfLinearBVP k eps modelIntensity (fun x ↦ modelPhi k eps x 0) (modelPhi k eps)
      (modelPsi k eps) := by
  rw [solvesColeHopfLinearBVP_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x z hxz
    rw [solvesColeHopfLinearAt_iff, derivZ_modelPsi, laplacianXY_modelPsi,
      intensityHat_modelIntensity]
    have hk_ne : k ≠ 0 := hk.ne'
    have heps_ne : eps ≠ 0 := heps.ne'
    field_simp
    ring
  · intro x hx0
    have hcube : (x, (0 : ℝ)) ∈ unitCube :=
      omegaSlice_subset_unitCube (Set.left_mem_Icc.mpr zero_le_one) hx0
    rw [unitCube_def, Set.mem_prod] at hcube
    have hpos := modelPsi_pos hk heps x hcube.2.1
    exact (coleHopfPhase_eq_iff heps.ne' hpos).mp (modelPhi_def k eps x 0).symm
  · intro x z hxz
    have hcube := lateralBoundary_subset_unitCube hxz
    rw [unitCube_def, Set.mem_prod] at hcube
    have hpos := modelPsi_pos hk heps x hcube.2.1
    exact (coleHopfPhase_eq_iff heps.ne' hpos).mp (modelPhi_def k eps x z).symm

/-- `modelPhi k eps` solves `SolvesViscousTPEBVP` for `modelIntensity` for every `k > 0`
and `eps > 0`. -/
theorem modelPhi_solvesViscousTPEBVP {k eps : ℝ} (hk : 0 < k) (heps : 0 < eps) :
    SolvesViscousTPEBVP k eps modelIntensity (fun x ↦ modelPhi k eps x 0) (modelPhi k eps)
      (modelPhi k eps) := by
  have hphi : modelPhi k eps = coleHopfPhase eps (modelPsi k eps) :=
    funext₂ fun x z ↦ modelPhi_def k eps x z
  nth_rw 3 [hphi]
  rw [solvesViscousTPEBVP_coleHopf_iff k modelIntensity (fun x ↦ modelPhi k eps x 0)
    (modelPhi k eps) heps]
  · exact modelPsi_solvesColeHopfLinearBVP hk heps
  · intro x z hxz
    rw [unitCube_def, Set.mem_prod] at hxz
    exact modelPsi_pos hk heps x hxz.2.1
  · intro x z _
    exact contDiffAt_modelPsi_xy k eps x z
  · intro x z _
    exact differentiableAt_modelPsi_z k eps x z

/-- Non-degeneracy of the concrete witness on `unitCube`: at $(e_0, 0) \in [0,1]^3$, the
intensity, amplitude Laplacian, solution $\psi$, and all PDE derivative terms of $\phi$
(`derivZ`, `∇`, `Δ`) are simultaneously nonzero. -/
theorem modelPhi_nondegenerate :
    let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    (x₁, (0 : ℝ)) ∈ unitCube ∧
      0 < modelIntensity x₁ 0 ∧
      intensityHat modelIntensity x₁ 0 ≠ 0 ∧
      0 < modelPsi 1 1 x₁ 0 ∧
      derivZ (modelPhi 1 1) x₁ 0 ≠ 0 ∧
      ∇ (fun y ↦ modelPhi 1 1 y 0) x₁ ≠ 0 ∧
      Δ (fun y ↦ modelPhi 1 1 y 0) x₁ ≠ 0 := by
  let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hx₁_sq : x₁ ∈ unitSquare := by
    rw [unitSquare_def]
    intro i
    fin_cases i <;> simp [x₁]
  have hx₁_cube : (x₁, (0 : ℝ)) ∈ unitCube := by
    rw [unitCube_def, Set.mem_prod]
    exact ⟨hx₁_sq, Set.left_mem_Icc.mpr zero_le_one⟩
  have hx₁_norm : ‖x₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.orthonormal_single.norm_eq_one 0, one_pow]
  have hpsi_val : modelPsi 1 1 x₁ 0 = 2 := by
    rw [modelPsi_def, hx₁_norm]
    norm_num
  have hpsi_pos : 0 < modelPsi 1 1 x₁ 0 := by
    rw [hpsi_val]
    norm_num
  have hphi_eq : modelPhi 1 1 = coleHopfPhase 1 (modelPsi 1 1) :=
    funext₂ fun x z ↦ modelPhi_def 1 1 x z
  have hpsi_grad : ∇ (fun y ↦ modelPsi 1 1 y 0) x₁ = (2 : ℝ) • x₁ := by
    have hfun : (fun y ↦ modelPsi 1 1 y 0) = fun y ↦ (2 / 2 : ℝ) * ‖y‖ ^ 2 + 1 := by
      ext y
      rw [modelPsi_def]
      norm_num
    rw [hfun, TauCeti.gradient_mul_norm_sq_add]
  have hphi_dz : derivZ (modelPhi 1 1) x₁ 0 = 1 / 2 := by
    rw [hphi_eq, derivZ_coleHopfPhase 1 hpsi_pos (differentiableAt_modelPsi_z 1 1 x₁ 0),
      derivZ_modelPsi, hpsi_val]
    norm_num
  have hphi_grad : ∇ (fun y ↦ modelPhi 1 1 y 0) x₁ = x₁ := by
    have hd_xy : DifferentiableAt ℝ (fun y ↦ modelPsi 1 1 y 0) x₁ :=
      (contDiffAt_modelPsi_xy 1 1 x₁ 0).differentiableAt (by norm_num)
    rw [hphi_eq, gradXY_coleHopfPhase 1 hpsi_pos hd_xy, hpsi_grad, hpsi_val, smul_smul]
    norm_num
  have hx₁_ne : x₁ ≠ 0 := by
    intro h0
    have hx₁_zero : ‖x₁‖ ^ 2 = 0 := by simp [h0]
    linarith [hx₁_norm]
  have hphi_lap : Δ (fun y ↦ modelPhi 1 1 y 0) x₁ = 1 := by
    rw [hphi_eq, laplacianXY_coleHopfPhase 1 hpsi_pos (contDiffAt_modelPsi_xy 1 1 x₁ 0),
      laplacianXY_modelPsi, hpsi_grad, hpsi_val, norm_smul, Real.norm_eq_abs, mul_pow,
      hx₁_norm]
    norm_num
  refine ⟨hx₁_cube, modelIntensity_pos x₁ 0, ?_, hpsi_pos, ?_, ?_, ?_⟩
  · rw [intensityHat_modelIntensity]
    norm_num
  · rw [hphi_dz]
    norm_num
  · rw [hphi_grad]
    exact hx₁_ne
  · rw [hphi_lap]
    norm_num

/-- Joint satisfiability of `SolvesViscousTPEBVP` and `SolvesColeHopfLinearBVP` on `unitCube`
for all positive wave numbers `k > 0` and viscosity parameters `eps > 0`, with strictly
positive non-constant intensity `I`, positive `ψ`, and $\phi = \epsilon \log \psi$. -/
theorem exists_viscousTPEBVP_and_coleHopfLinearBVP {k eps : ℝ} (hk : 0 < k) (heps : 0 < eps) :
    ∃ (I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
      (h φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ),
      (∀ x z, 0 < I x z) ∧
      (∀ x z, (x, z) ∈ unitCube → 0 < ψ x z) ∧
      (∀ x z, (x, z) ∈ unitCube → φ x z = coleHopfPhase eps ψ x z) ∧
      SolvesViscousTPEBVP k eps I g h φ ∧
      SolvesColeHopfLinearBVP k eps I g h ψ :=
  ⟨modelIntensity, (fun x ↦ modelPhi k eps x 0), modelPhi k eps, modelPhi k eps, modelPsi k eps,
    modelIntensity_pos,
    fun x z hxz ↦ by
      rw [unitCube_def, Set.mem_prod] at hxz
      exact modelPsi_pos hk heps x hxz.2.1,
    fun x z _ ↦ modelPhi_def k eps x z,
    modelPhi_solvesViscousTPEBVP hk heps,
    modelPsi_solvesColeHopfLinearBVP hk heps⟩

end Witness

end Papers.arxiv_2406_14143
