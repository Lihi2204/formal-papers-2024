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

public import Papers.arxiv_2406_14143.Basic
public import Papers.arxiv_2406_14143.CharacteristicExamples
public import Papers.arxiv_2406_14143.CharacteristicTPE
public import Papers.arxiv_2406_14143.GaussianBeam
public import Papers.arxiv_2406_14143.PlaneWave
public import Papers.arxiv_2406_14143.ViscosityColeHopf

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# TIE Dirichlet Boundary Problems, Viscosity Gaussian Beam Example, and Hybrid Reconstruction

Formalization of the elliptic TIE Dirichlet boundary-value problem, the viscous TPE
Gaussian beam example, and the Case 1 vs. Case 2 hybrid
reconstruction comparison of
`arXiv:2406.14143`:

1. **TIE Dirichlet boundary-value problem**: `SolvesTIEDirichletBVP`
   on $\Omega_0 = [0,1]^2$ with boundary data on $\Gamma_0 = \partial [0,1]^2$, verification for
   `planeWavePhase` and `gaussianBeamPhase`, and exact zero-solution theorems under homogeneous
   Dirichlet data $\phi|_{\Gamma_0} = 0$ (using $I_z(\vx, 0) = 0$ for the Gaussian beam,
   `derivZ_gaussianBeamIntensity_at_zero`).
2. **Gaussian beam boundary-data sensitivity**:
   `gaussianBeam_ne_exp_neg_norm_sq_on_gammaSlice_zero` and
   `gaussianBeam_ne_ten_sin_on_gammaSlice_zero` show that $\phi|_{\Gamma_0} = e^{-\|\vx\|^2}$ and
   $\phi|_{\Gamma_0} = 10 \sin(2\pi x_0)$ disagree with the ground-truth phase $3\pi/2$ on
   $\Gamma_0$.
3. **Viscous Gaussian beam example**:
   `viscousGaussianBeamExampleBVP`, Cole–Hopf equivalence
   `viscousGaussianBeamExample_iff_viscousTPEBVP` (covering the experimental parameter choice
   $k = 1, z_R = 1, \epsilon = 5 \times 10^{-2}$), and lateral boundary mismatch
   `gaussianBeamPhase_ne_virtual_boundary_on_gammaSlice` explaining boundary-layer error at
   $z = 0.1, 0.5, 1$.
4. **Case 1 vs. Case 2 reconstruction regimes**:
   `case1_planeWave_slice_reconstruction` and `case2_hybrid_tie_tpe_reconstruction`.

## Main declarations

* `Papers.arxiv_2406_14143.SolvesTIEDirichletBVP`,
  `Papers.arxiv_2406_14143.solvesTIEDirichletBVP_iff`
* `Papers.arxiv_2406_14143.planeWavePhase_solvesTIEDirichletBVP`,
  `Papers.arxiv_2406_14143.zero_solvesTIEDirichletBVP_const_intensity`
* `Papers.arxiv_2406_14143.derivZ_gaussianBeamIntensity_at_zero`,
  `Papers.arxiv_2406_14143.gaussianBeamPhase_solvesTIEDirichletBVP`,
  `Papers.arxiv_2406_14143.zero_solvesTIEDirichletBVP_gaussianBeam_at_zero`
* `Papers.arxiv_2406_14143.gaussianBeam_ne_exp_neg_norm_sq_on_gammaSlice_zero`,
  `Papers.arxiv_2406_14143.gaussianBeam_ne_ten_sin_on_gammaSlice_zero`
* `Papers.arxiv_2406_14143.viscousGaussianBeamExampleBVP`,
  `Papers.arxiv_2406_14143.viscousGaussianBeamExample_iff_viscousTPEBVP`,
  `Papers.arxiv_2406_14143.gaussianBeamPhase_ne_virtual_boundary_on_gammaSlice`
* `Papers.arxiv_2406_14143.case1_planeWave_slice_reconstruction`,
  `Papers.arxiv_2406_14143.case2_hybrid_tie_tpe_reconstruction`

## Source correspondence

- `\label{sec:introduction}`, `\label{fig:introboundary}`: `case1_planeWave_slice_reconstruction`,
  `case2_hybrid_tie_tpe_reconstruction`
- `\label{sec:TIE}`, `\label{eq:stronginhomdir}`: `SolvesTIEDirichletBVP`,
  `solvesTIEDirichletBVP_iff`
- `\label{subsec:ex1}`, `\label{fig:phase:ex}`: `planeWavePhase_solvesTIEDirichletBVP`,
  `zero_solvesTIEDirichletBVP_const_intensity`
- `\label{subsec:ex2}`, `\label{fig:TIE_numerical2}`: `derivZ_gaussianBeamIntensity_at_zero`,
  `gaussianBeamPhase_solvesTIEDirichletBVP`, `zero_solvesTIEDirichletBVP_gaussianBeam_at_zero`,
  `gaussianBeam_ne_exp_neg_norm_sq_on_gammaSlice_zero`,
  `gaussianBeam_ne_ten_sin_on_gammaSlice_zero`
- `\label{ex:viscosity_gauss}`: `viscousGaussianBeamExampleBVP`,
  `viscousGaussianBeamExample_iff_viscousTPEBVP`,
  `gaussianBeamPhase_ne_virtual_boundary_on_gammaSlice`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_14143

open InnerProductSpace Laplacian Set Topology
open scoped Gradient RealInnerProductSpace

/-! ### 1. TIE Dirichlet Boundary-Value Problem -/

section TIEDirichlet

/-- The two-dimensional Dirichlet boundary-value problem for the Transport of Intensity Equation
on the slice $[0,1]^2$ at propagation coordinate `z`:
$\nabla_{\vx} \cdot (I(\cdot, z) \nabla_{\vx} \phi) = k I_z(\cdot, z)$ in `unitSquare` and
$\phi = g$ on `frontier unitSquare`. -/
def SolvesTIEDirichletBVP (k : ℝ) (I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (z : ℝ)
    (g φ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ x ∈ unitSquare, SolvesTIEAt k I (fun y _ ↦ φ y) x z) ∧
    (∀ x ∈ frontier unitSquare, φ x = g x)

theorem solvesTIEDirichletBVP_iff (k : ℝ) (I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (z : ℝ)
    (g φ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    SolvesTIEDirichletBVP k I z g φ ↔
      (∀ x ∈ unitSquare, SolvesTIEAt k I (fun y _ ↦ φ y) x z) ∧
        (∀ x ∈ frontier unitSquare, φ x = g x) :=
  Iff.rfl

/-- For constant intensity $I \equiv c$, the ground-truth plane wave phase `planeWavePhase ξ · z`
solves `SolvesTIEDirichletBVP` with its own boundary trace on $\Gamma_z$. -/
theorem planeWavePhase_solvesTIEDirichletBVP (k c : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    SolvesTIEDirichletBVP k (fun _ _ ↦ c) z
      (fun x ↦ planeWavePhase ξ x z) (fun x ↦ planeWavePhase ξ x z) := by
  refine ⟨fun x _ ↦ ?_, fun _ _ ↦ rfl⟩
  have htie := planeWavePhase_solvesTIE k c ξ x z
  rw [solvesTIEAt_iff] at htie ⊢
  simpa [planeWavePhase_def] using htie

/-- For constant intensity $I \equiv c$ and homogeneous Dirichlet boundary data $g = 0$, the
zero function $\phi \equiv 0$ solves the TIE Dirichlet BVP on $\Omega_z$. -/
theorem zero_solvesTIEDirichletBVP_const_intensity (k c : ℝ) (z : ℝ) :
    SolvesTIEDirichletBVP k (fun _ _ ↦ c) z 0 0 :=
  ⟨fun x _ ↦ solvesTIEAt_const k c 0 x z, fun _ _ ↦ rfl⟩

/-- At the focal plane $z = 0$, the longitudinal intensity derivative $I_z(\vx, 0)$ of the
Gaussian beam vanishes identically for every $\vx \in \mathbb{R}^2$. -/
theorem derivZ_gaussianBeamIntensity_at_zero {k zR : ℝ} (hk : 0 < k) (hzR : 0 < zR)
    (x : EuclideanSpace ℝ (Fin 2)) :
    derivZ (gaussianBeamIntensity k zR) x 0 = 0 := by
  rw [derivZ_apply]
  have hzR0 : zR ≠ 0 := hzR.ne'
  have hk0 : k ≠ 0 := hk.ne'
  have hfun : gaussianBeamIntensity k zR x =
      fun s ↦ (s ^ 2 + zR ^ 2)⁻¹ * Real.exp (-k * zR * ‖x‖ ^ 2 * (s ^ 2 + zR ^ 2)⁻¹) := by
    ext s
    rw [gaussianBeamIntensity_def, gaussianBeamWaistZero_sq hk hzR, gaussianBeamWaist_sq hk hzR s]
    have hDs : s ^ 2 + zR ^ 2 ≠ 0 := by positivity
    have hpref : (2 * zR / k) / (zR ^ 2 * (2 * (s ^ 2 + zR ^ 2) / (k * zR))) =
        (s ^ 2 + zR ^ 2)⁻¹ := by
      field_simp [hk0, hzR0, hDs]
    have hexp : -2 * ‖x‖ ^ 2 / (2 * (s ^ 2 + zR ^ 2) / (k * zR)) =
        -k * zR * ‖x‖ ^ 2 * (s ^ 2 + zR ^ 2)⁻¹ := by
      field_simp [hk0, hzR0, hDs]
    rw [hpref, hexp]
  have hD0 : (0 : ℝ) ^ 2 + zR ^ 2 ≠ 0 := by positivity
  have hD_der : HasDerivAt (fun s : ℝ ↦ s ^ 2 + zR ^ 2) (2 * (0 : ℝ)) 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).add_const (zR ^ 2))
  have hinv : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + zR ^ 2)⁻¹)
      (-(2 * (0 : ℝ)) / ((0 : ℝ) ^ 2 + zR ^ 2) ^ 2) 0 := hD_der.inv hD0
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-k * zR * ‖x‖ ^ 2 * (s ^ 2 + zR ^ 2)⁻¹))
      (Real.exp (-k * zR * ‖x‖ ^ 2 * ((0 : ℝ) ^ 2 + zR ^ 2)⁻¹) *
        ((-k * zR * ‖x‖ ^ 2) * (-(2 * (0 : ℝ)) / ((0 : ℝ) ^ 2 + zR ^ 2) ^ 2))) 0 :=
    (hinv.const_mul (-k * zR * ‖x‖ ^ 2)).exp
  rw [hfun, (hinv.fun_mul hexp).deriv]
  simp

/-- At $z = 0$, the ground-truth constant phase $\phi(\vx, 0) = \frac{3\pi}{2}$ solves
`SolvesTIEDirichletBVP` for the Gaussian beam intensity with boundary data
$g \equiv \frac{3\pi}{2}$. -/
theorem gaussianBeamPhase_solvesTIEDirichletBVP {k zR : ℝ} (hk : 0 < k) (hzR : 0 < zR) :
    SolvesTIEDirichletBVP k (gaussianBeamIntensity k zR) 0
      (fun _ ↦ 3 * Real.pi / 2) (fun _ ↦ 3 * Real.pi / 2) := by
  refine ⟨fun x _ ↦ ?_, fun _ _ ↦ rfl⟩
  rw [solvesTIEAt_iff, derivZ_gaussianBeamIntensity_at_zero hk hzR x, mul_zero]
  simp [divXY_def]

/-- For homogeneous Dirichlet boundary conditions $\phi|_{\Gamma_0} = 0$ on the Gaussian beam
intensity (`\label{subsec:ex2}`, line 415), the zero function $\phi \equiv 0$ solves the TIE
Dirichlet BVP at $z = 0$ because $I_z(\vx, 0) = 0$. -/
theorem zero_solvesTIEDirichletBVP_gaussianBeam_at_zero {k zR : ℝ} (hk : 0 < k) (hzR : 0 < zR) :
    SolvesTIEDirichletBVP k (gaussianBeamIntensity k zR) 0 0 0 := by
  refine ⟨fun x _ ↦ ?_, fun _ _ ↦ rfl⟩
  rw [solvesTIEAt_iff, derivZ_gaussianBeamIntensity_at_zero hk hzR x, mul_zero]
  simp [divXY_def]

private lemma origin_mem_frontier_unitSquare :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier unitSquare := by
  have h0_sq : (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitSquare := by
    rw [unitSquare_def]
    intro i; simp
  refine ⟨subset_closure h0_sq, ?_⟩
  intro hint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : EuclideanSpace ℝ (Fin 2)) hint
  let y : EuclideanSpace ℝ (Fin 2) := joinXY (-ε / 2) 0
  have hy_dist : dist y 0 < ε := by
    rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hy0 : y 0 = -ε / 2 := rfl
    have hy1 : y 1 = 0 := rfl
    rw [hy0, hy1]
    simp only [Real.norm_eq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    rw [abs_of_neg (by linarith), Real.sqrt_sq (by linarith)]
    linarith
  have hy0 : y 0 ∈ Set.Icc (0 : ℝ) 1 := (interior_subset (hball hy_dist)) 0
  change -ε / 2 ∈ Set.Icc (0 : ℝ) 1 at hy0
  rcases hy0 with ⟨hy0_ge, _⟩
  linarith

/-- For $k = 1, z_R = 1$, the boundary condition $\phi|_{\Gamma_0} = e^{-\|\vx\|^2}$ disagrees
with the ground-truth Gaussian beam phase $\frac{3\pi}{2}$
on $\Gamma_0$ (e.g. at $(0, 0, 0) \in \Gamma_0$, where $1 \neq \frac{3\pi}{2}$). -/
theorem gaussianBeam_ne_exp_neg_norm_sq_on_gammaSlice_zero :
    ((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) ∈ gammaSlice 0 ∧
      gaussianBeamPhase 1 1 0 0 ≠ Real.exp (-‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) := by
  refine ⟨⟨origin_mem_frontier_unitSquare, rfl⟩, ?_⟩
  rw [gaussianBeamPhase_at_zero]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    Real.exp_zero]
  have hpi := Real.two_le_pi
  linarith

/-- For $k = 1, z_R = 1$, the boundary condition $\phi|_{\Gamma_0} = 10 \sin(2\pi x_0)$
disagrees with the ground-truth Gaussian beam phase $\frac{3\pi}{2}$
on $\Gamma_0$ (e.g. at $(0, 0, 0) \in \Gamma_0$, where $0 \neq \frac{3\pi}{2}$). -/
theorem gaussianBeam_ne_ten_sin_on_gammaSlice_zero :
    ((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) ∈ gammaSlice 0 ∧
      gaussianBeamPhase 1 1 0 0 ≠
        10 * Real.sin (2 * Real.pi * (0 : EuclideanSpace ℝ (Fin 2)) 0) := by
  refine ⟨⟨origin_mem_frontier_unitSquare, rfl⟩, ?_⟩
  rw [gaussianBeamPhase_at_zero]
  simp only [PiLp.zero_apply, mul_zero, Real.sin_zero]
  have hpi := Real.two_le_pi
  linarith

end TIEDirichlet

/-! ### 2. Viscosity Gaussian Beam Example -/

section ViscosityGaussianBeamExample

/-- The Cole–Hopf linearized boundary-value problem in Example 4.1:
Gaussian beam intensity $I(\vx, z) = \frac{w_0^2}{w(z)^2}\exp(-2\|\vx\|^2/w(z)^2)$, constant
initial condition $g = 3\pi/2$ on $\Omega_0$, and constant virtual lateral condition $h = 3\pi/2$
on $\Gamma$. -/
def viscousGaussianBeamExampleBVP (eps k zR : ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : Prop :=
  SolvesColeHopfLinearBVP k eps (gaussianBeamIntensityNorm k zR)
    (fun _ ↦ 3 * Real.pi / 2) (fun _ _ ↦ 3 * Real.pi / 2) ψ

/-- In Example 4.1 (`\label{ex:viscosity_gauss}`, including the paper's parameters $k = 1, z_R = 1,
\epsilon = 5/100$), solving `viscousGaussianBeamExampleBVP` for a positive smooth $\psi^\epsilon$
is equivalent to solving `SolvesViscousTPEBVP` for $\phi^\epsilon = \epsilon \log \psi^\epsilon$
with $\hat{I}(\vx, z) = \frac{4\|\vx\|^2}{w(z)^4} - \frac{4}{w(z)^2}$. -/
theorem viscousGaussianBeamExample_iff_viscousTPEBVP {eps k zR : ℝ} (heps : 0 < eps)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hpos : ∀ x z, (x, z) ∈ unitCube → 0 < ψ x z)
    (hc : ∀ x z, (x, z) ∈ unitCube → ContDiffAt ℝ 2 (fun y ↦ ψ y z) x)
    (hd : ∀ x z, (x, z) ∈ unitCube → DifferentiableAt ℝ (ψ x) z) :
    viscousGaussianBeamExampleBVP eps k zR ψ ↔
      SolvesViscousTPEBVP k eps (gaussianBeamIntensityNorm k zR)
        (fun _ ↦ 3 * Real.pi / 2) (fun _ _ ↦ 3 * Real.pi / 2)
        (coleHopfPhase eps ψ) :=
  (solvesViscousTPEBVP_coleHopf_iff k (gaussianBeamIntensityNorm k zR)
    (fun _ ↦ 3 * Real.pi / 2) (fun _ _ ↦ 3 * Real.pi / 2) heps hpos hc hd).symm

/-- For every $z > 0$ (in particular the snapshot slices $z \in \{0.1, 0.5, 1\}$ in
`\label{fig:visco_rangez}`), the exact Gaussian beam phase $\phi_{\mathrm{GB}}$ disagrees on the
lateral boundary $\Gamma_z$ with the constant virtual boundary condition $h = \frac{3\pi}{2}$
used in Example 4.1, since at $(0, z) \in \Gamma_z$ the Gouy phase
shift $\arctan(z / z_R)$ is strictly positive. -/
theorem gaussianBeamPhase_ne_virtual_boundary_on_gammaSlice {k zR z : ℝ} (hzR : 0 < zR)
    (hz : 0 < z) :
    ((0 : EuclideanSpace ℝ (Fin 2)), z) ∈ gammaSlice z ∧
      gaussianBeamPhase k zR 0 z ≠ 3 * Real.pi / 2 := by
  refine ⟨⟨origin_mem_frontier_unitSquare, rfl⟩, ?_⟩
  rw [gaussianBeamPhase_def]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_mul, zero_div, zero_add]
  have harc : 0 < Real.arctan (z / zR) := Real.arctan_pos.mpr (div_pos hz hzR)
  linarith

end ViscosityGaussianBeamExample

/-! ### 3. Case 1 vs. Case 2 Hybrid Reconstruction -/

section HybridReconstruction

/-- **Case 1**: Given slice-by-slice
boundary data $g_z = \phi(\cdot, z)|_{\Gamma_z}$ for every $z \in [0, 1]$, the plane wave phase
satisfies `SolvesTIEDirichletBVP` on every slice $\Omega_z$ of $\Omega = [0,1]^3$. -/
theorem case1_planeWave_slice_reconstruction (k c : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ∀ z ∈ Set.Icc (0 : ℝ) 1,
      SolvesTIEDirichletBVP k (fun _ _ ↦ c) z
        (fun x ↦ planeWavePhase ξ x z) (fun x ↦ planeWavePhase ξ x z) :=
  fun z _ ↦ planeWavePhase_solvesTIEDirichletBVP k c ξ z

/-- **Case 2**: Given only the single
boundary trace on $\Gamma_0$, solving the TIE on $\Omega_0$ recovers the initial affine phase
$g(\vx) = \alpha x_0 + \beta x_1 + \gamma$ on $\Omega_0$, and propagating along the characteristic
curves of the TPE reconstructs the global 3D phase
$\phi(\vx, z) = g(\vx) + z \frac{\alpha^2 + \beta^2}{2k}$ throughout $\Omega = [0,1]^3$ without
requiring lateral boundary data on $\Gamma$. -/
theorem case2_hybrid_tie_tpe_reconstruction {k : ℝ} (hk : k ≠ 0) (c α β γ : ℝ) :
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ α * x 0 + β * x 1 + γ
    let φ := affineUniformPhase k α β γ
    SolvesTIEDirichletBVP k (fun _ _ ↦ c) 0 g g ∧
      (∀ x z, (x, z) ∈ unitCube → φ x 0 = g x ∧ SolvesTPEAt k (fun _ _ ↦ c) φ x z) := by
  intro g φ
  refine ⟨⟨fun x _ ↦ ?_, fun _ _ ↦ rfl⟩, fun x z _ ↦ ⟨affineUniformPhase_at_zero k α β γ x,
    affineUniformPhase_solvesTPE hk α β γ (fun _ ↦ c) x z⟩⟩
  let ξ : EuclideanSpace ℝ (Fin 2) := joinXY α β
  rw [solvesTIEAt_iff, derivZ_apply, deriv_const, mul_zero]
  have hfn2 : (fun y ↦ c • ∇ (fun w ↦ g w) y) = c • ∇ (fun w ↦ g w) := rfl
  rw [divXY_def, hfn2, fderiv_const_smul_field c, Pi.smul_apply]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (c • (fderiv ℝ (∇ (fun w ↦ g w)) x : _ →ₗ[ℝ] _)) = 0
  have hgrad : ∇ (fun w ↦ g w) = fun _ ↦ ξ := by
    ext1 y
    have h1 : (fun w ↦ g w) = fun w ↦ (innerSL ℝ ξ) w + γ := by
      ext w
      rw [innerSL_apply_apply, real_inner_comm, PiLp.inner_apply, Fin.sum_univ_two]
      simp [g, ξ]
    rw [h1, (((innerSL ℝ ξ).hasFDerivAt.add_const γ).hasGradientAt).gradient]
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    ext w
    simp
  rw [hgrad]
  simp

end HybridReconstruction

end Papers.arxiv_2406_14143
