module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Mossier, Steven Jöns,
   Simone Chiocchetti, Andrea D. Beck, and Claus-Dieter Munz, "Numerical Simulation of Phase
   Transition with the Hyperbolic Godunov-Peshkov-Romenski Model", arXiv:2403.01847 (v1),
   https://arxiv.org/abs/2403.01847. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SignedDistance.Differential
public import Papers.arxiv_2403_01847.PhaseTransition

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Level-Set Signed-Distance Geometry, Curvature & Characteristic Invariance (`arxiv-2403.01847`)

Lean 4 formalization of the $d$-dimensional level-set interface representation, spherical droplet
signed-distance eikonal property, mean curvature coupling to the Young–Laplace law, and
Lagrangian characteristic zero-contour invariance from Section 2.3 of
Mossier–Jöns–Chiocchetti–Beck–Munz (`arXiv:2403.01847v1`), built directly on
`EuclideanGeometry.levelSet`, `EuclideanGeometry.IsEikonalOn`, `EuclideanGeometry.euclideanDiv`,
`EuclideanGeometry.sphereSignedDist`, and Mathlib's `gradient`.

## Main declarations

- **Level-set normal and spherical signed-distance model**:
  `levelSetUnitNormal`, `norm_levelSetUnitNormal_eq_one`,
  `levelSetUnitNormal_eq_gradient_of_eikonal`, `sphericalSignedDist`,
  `sphericalSignedDist_zero_iff`, `hasGradientAt_sphericalSignedDist`,
  `gradient_sphericalSignedDist`, `isEikonalOn_sphericalSignedDist`,
  `levelSetUnitNormal_sphericalSignedDist`, `euclideanDiv_levelSetUnitNormal_sphericalSignedDist`,
  `meanCurvature_sphericalSignedDist`, `dropletCapillaryJump_eq_spherical3D`, and
  `dropletCapillaryJump_inward_eq_spherical3D`.
- **Characteristic zero-contour invariance and translating-droplet witness**:
  `hasDerivAt_levelSet_along_characteristic`, `levelSet_zero_contour_invariance`, and
  `translatingDroplet_zero_contour_witness`.

## Source correspondence

Corresponds to `gpr_paper_23.tex` (`arXiv:2403.01847v1`),
Section 2.3 (lines 357–368): level-set advection PDE, signed-distance
property, outward unit normal $\mathbf{n} = +\nabla \Phi / \|\nabla \Phi\|$ (opposite to
`TauCeti.PDE.levelSetUnitNormal := -‖∇v‖⁻¹ • ∇v`), and spherical curvature coupling
$\kappa = +\frac{1}{2} \nabla \cdot \mathbf{n} = (d - 1)/(2 R)$ (`p_v - p_l = +2 \sigma / R`
cavity sign convention; for a liquid droplet with $p_l > p_v$, the negated inward normal `-n`
gives $\kappa = -(d - 1)/(2 R)$) to Eq. (14).

## Formalization Notes

None for Section 2.3.
-/

public section

namespace Papers.arxiv_2403_01847

open EuclideanGeometry
open scoped RealInnerProductSpace Topology

/-! ### Section 2.3: Level-Set Geometry, Signed Distance & Spherical Curvature -/

section LevelSet

private lemma inner_gradient_eq_fderiv {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (gradient Φ x) v = fderiv ℝ Φ x v := by
  rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]

/-- Outward level-set unit normal vector field $\mathbf{n} = \frac{\nabla \Phi}{\|\nabla \Phi\|}$
(opposite to `TauCeti.PDE.levelSetUnitNormal`, which takes the inward normal $-\nabla v /
\|\nabla v\|$). -/
@[expose] noncomputable def levelSetUnitNormal {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ‖gradient Φ x‖⁻¹ • gradient Φ x

/-- Definitional equality for `levelSetUnitNormal`. -/
theorem levelSetUnitNormal_def {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    levelSetUnitNormal Φ x = ‖gradient Φ x‖⁻¹ • gradient Φ x := rfl

/-- Wherever $\nabla \Phi(\mathbf{x}) \ne 0$, `levelSetUnitNormal Φ x` has unit Euclidean norm. -/
theorem norm_levelSetUnitNormal_eq_one {d : ℕ} {Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hg : gradient Φ x ≠ 0) :
    ‖levelSetUnitNormal Φ x‖ = 1 := by
  rw [levelSetUnitNormal_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]

/-- For a signed-distance function satisfying $\|\nabla \Phi(\mathbf{x})\| = 1$, the unit normal
coincides directly with the spatial gradient $\nabla \Phi(\mathbf{x})$. -/
theorem levelSetUnitNormal_eq_gradient_of_eikonal {d : ℕ} {Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (heik : ‖gradient Φ x‖ = 1) :
    levelSetUnitNormal Φ x = gradient Φ x := by
  rw [levelSetUnitNormal_def, heik, inv_one, one_smul]

/-- Signed-distance level-set function $\Phi(\mathbf{x}) = \|\mathbf{x} - \mathbf{c}\| - R$
for a circular ($d = 2$) or spherical ($d = 3$) droplet or cavity of radius $R$ centered at
$\mathbf{c} \in \mathbb{R}^d$, shifted from `EuclideanGeometry.sphereSignedDist`. -/
@[expose] noncomputable def sphericalSignedDist {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sphereSignedDist R (x - c)

/-- Definitional equality for `sphericalSignedDist`. -/
theorem sphericalSignedDist_def {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    sphericalSignedDist c R x = sphereSignedDist R (x - c) := rfl

/-- Zero iso-contour characterization of `sphericalSignedDist`:
$\mathbf{x} \in \mathrm{levelSet}(\Phi, 0) \iff \Phi(\mathbf{x}) = 0 \iff
\|\mathbf{x} - \mathbf{c}\| = R$. -/
theorem sphericalSignedDist_zero_iff {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ levelSet (sphericalSignedDist c R) 0 ↔ ‖x - c‖ = R := by
  rw [mem_levelSet_iff, sphericalSignedDist_def, sphereSignedDist_def, sub_eq_zero]

/-- Exact spatial gradient of `sphericalSignedDist c R` away from the center
$\mathbf{x} \ne \mathbf{c}$:
$\nabla \Phi(\mathbf{x}) = \frac{\mathbf{x} - \mathbf{c}}{\|\mathbf{x} - \mathbf{c}\|}$. -/
theorem hasGradientAt_sphericalSignedDist {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ c) :
    HasGradientAt (sphericalSignedDist c R) (‖x - c‖⁻¹ • (x - c)) x := by
  have hne : x - c ≠ 0 := sub_ne_zero.mpr hx
  have hsph := (hasGradientAt_sphereSignedDist R hne).hasFDerivAt
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - c)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_id x).sub_const c
  have hcomp := hsph.comp x hsub
  rw [ContinuousLinearMap.comp_id] at hcomp
  change HasGradientAt (sphereSignedDist R ∘ fun y : EuclideanSpace ℝ (Fin d) ↦ y - c)
    (‖x - c‖⁻¹ • (x - c)) x
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hcomp.hasGradientAt

/-- Spatial gradient formula `gradient (sphericalSignedDist c R) x = ‖x - c‖⁻¹ • (x - c)` for
$\mathbf{x} \ne \mathbf{c}$. -/
theorem gradient_sphericalSignedDist {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ c) :
    gradient (sphericalSignedDist c R) x = ‖x - c‖⁻¹ • (x - c) :=
  (hasGradientAt_sphericalSignedDist c R hx).gradient

/-- The radial signed-distance function `sphericalSignedDist c R` satisfies
`EuclideanGeometry.IsEikonalOn` on the punctured space `{c}ᶜ`. -/
theorem isEikonalOn_sphericalSignedDist {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    IsEikonalOn (sphericalSignedDist c R) ({c}ᶜ) := by
  refine ⟨fun x hx ↦
    (hasGradientAt_sphericalSignedDist c R hx).differentiableAt.differentiableWithinAt,
    fun x hx ↦ ?_⟩
  rw [gradient_sphericalSignedDist c R hx, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))]

/-- For $\mathbf{x} \ne \mathbf{c}$, the unit normal vector of `sphericalSignedDist c R` equals
the radial unit vector $\frac{\mathbf{x} - \mathbf{c}}{\|\mathbf{x} - \mathbf{c}\|}$. -/
theorem levelSetUnitNormal_sphericalSignedDist {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ c) :
    levelSetUnitNormal (sphericalSignedDist c R) x = ‖x - c‖⁻¹ • (x - c) := by
  have heik := (isEikonalOn_sphericalSignedDist c R).2 x hx
  rw [levelSetUnitNormal_eq_gradient_of_eikonal heik, gradient_sphericalSignedDist c R hx]

/-- Exact Euclidean divergence of the unit normal of `sphericalSignedDist c R` in $\mathbb{R}^d$:
$\nabla \cdot \mathbf{n}(\mathbf{x}) = \frac{d - 1}{\|\mathbf{x} - \mathbf{c}\|}$. -/
theorem euclideanDiv_levelSetUnitNormal_sphericalSignedDist {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d)) (R : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ c) :
    euclideanDiv (levelSetUnitNormal (sphericalSignedDist c R)) x =
      ((d : ℝ) - 1) / ‖x - c‖ := by
  have hne : x - c ≠ 0 := sub_ne_zero.mpr hx
  have hnorm_ne : ‖x - c‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  let g := gradient (sphereSignedDist R) ∘ fun y : EuclideanSpace ℝ (Fin d) ↦ y - c
  have hev : levelSetUnitNormal (sphericalSignedDist c R) =ᶠ[𝓝 x] g := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    change levelSetUnitNormal (sphericalSignedDist c R) y =
      gradient (sphereSignedDist R) (y - c)
    rw [levelSetUnitNormal_sphericalSignedDist c R hy,
      gradient_sphereSignedDist R (sub_ne_zero.mpr hy)]
  have hdiff_sph : DifferentiableAt ℝ (gradient (sphereSignedDist R)) (x - c) := by
    have hloc : gradient (sphereSignedDist R) =ᶠ[𝓝 (x - c)] fun z ↦ ‖z‖⁻¹ • z := by
      filter_upwards [isOpen_ne.mem_nhds hne] with z hz
      exact gradient_sphereSignedDist R hz
    have hnorm_diff : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖) (x - c) :=
      (contDiffAt_norm ℝ (n := 1) hne).differentiableAt one_ne_zero
    exact ((hnorm_diff.inv hnorm_ne).smul differentiableAt_id).congr_of_eventuallyEq hloc
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - c)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x := (hasFDerivAt_id x).sub_const c
  have hg_fd : HasFDerivAt g (fderiv ℝ (gradient (sphereSignedDist R)) (x - c)) x := by
    simpa only [ContinuousLinearMap.comp_id] using hdiff_sph.hasFDerivAt.comp x hsub
  have hn_norm : ‖‖x - c‖⁻¹ • (x - c)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm_ne]
  have hn_sq : ∑ i : Fin d, (‖x - c‖⁻¹ • (x - c)) i ^ 2 = 1 := by
    have hinner := real_inner_self_eq_norm_sq (‖x - c‖⁻¹ • (x - c))
    rw [hn_norm, one_pow, PiLp.inner_apply] at hinner
    simpa only [RCLike.inner_apply, conj_trivial, ← sq] using hinner
  rw [euclideanDiv_eq_sum_inner (hg_fd.differentiableAt.congr_of_eventuallyEq hev),
    hev.fderiv_eq, hg_fd.fderiv]
  calc ∑ i : Fin d, inner ℝ (stdBasisVec i)
        (fderiv ℝ (gradient (sphereSignedDist R)) (x - c) (stdBasisVec i))
      = ∑ i : Fin d, ‖x - c‖⁻¹ * (1 - (‖x - c‖⁻¹ • (x - c)) i ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [fderiv_gradient_sphereSignedDist R hne, real_inner_smul_right, inner_sub_right,
          inner_stdBasisVec_left, stdBasisVec_apply, ite_eq_left rfl,
          real_inner_smul_right, inner_stdBasisVec_left, inner_stdBasisVec_right, sq]
    _ = ‖x - c‖⁻¹ * ((d : ℝ) - ∑ i : Fin d, (‖x - c‖⁻¹ • (x - c)) i ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
    _ = ((d : ℝ) - 1) / ‖x - c‖ := by
        rw [hn_sq, div_eq_inv_mul, mul_comm]

/-- Mean curvature $\kappa = \frac{1}{2} \nabla \cdot \mathbf{n}$ of a `d`-dimensional sphere of
radius $R > 0$ at any surface point $\mathbf{x} \in \mathrm{levelSet}(\Phi, 0)$ under the
outward-normal convention `levelSetUnitNormal`: $\kappa = \frac{d - 1}{2 R}$. For $d = 3$,
$\kappa = 1 / R$ gives `youngLaplaceJump κ σ = 2 σ / R` ($p_v - p_l = +2 \sigma / R$, i.e., the
vapor cavity / outward-normal sign convention; for a liquid droplet with $p_l > p_v$, the negated
inward normal gives $\kappa = -\frac{1}{2}\nabla\cdot\mathbf{n} = -\frac{d - 1}{2 R}$). -/
theorem meanCurvature_sphericalSignedDist {d : ℕ} {c : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR : 0 < R) {x : EuclideanSpace ℝ (Fin d)}
    (hx_surf : x ∈ levelSet (sphericalSignedDist c R) 0) :
    (1 / 2 : ℝ) * euclideanDiv (levelSetUnitNormal (sphericalSignedDist c R)) x =
      ((d : ℝ) - 1) / (2 * R) := by
  have hx_norm : ‖x - c‖ = R := (sphericalSignedDist_zero_iff c R x).mp hx_surf
  have hx_ne : x ≠ c := by
    intro heq
    rw [heq, sub_self, norm_zero] at hx_norm
    linarith
  rw [euclideanDiv_levelSetUnitNormal_sphericalSignedDist c R hx_ne, hx_norm]
  ring

/-- Bridge from spherical 3D signed-distance curvature (`meanCurvature = +1/R` with outward unit
normal) to `youngLaplaceJump`: $\Delta p_\sigma = 2 \kappa \sigma = +2 \sigma / R$ (vapor cavity /
outward-normal sign convention; liquid droplets with $p_l > p_v$ take $\kappa = -\frac{1}{2}
\nabla\cdot\mathbf{n}$ so $\Delta p_\sigma = p_v - p_l = -2\sigma/R$). -/
theorem dropletCapillaryJump_eq_spherical3D {c : EuclideanSpace ℝ (Fin 3)} {R σ : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx_surf : x ∈ levelSet (sphericalSignedDist c R) 0) :
    youngLaplaceJump
        ((1 / 2 : ℝ) * euclideanDiv (levelSetUnitNormal (sphericalSignedDist c R)) x) σ =
      2 * σ / R := by
  rw [meanCurvature_sphericalSignedDist hR hx_surf, youngLaplaceJump_def]
  norm_num
  ring

/-- Inward-normal liquid-droplet counterpart of `dropletCapillaryJump_eq_spherical3D`: taking the
inward normal $\mathbf{n}_{\mathrm{in}} = -\mathbf{n}$ gives mean curvature $\kappa_{\mathrm{in}}
= -\frac{1}{2}\nabla\cdot\mathbf{n} = -1/R$ and $\Delta p_\sigma = p_v - p_l = -2\sigma/R$
($p_l - p_v = +2\sigma/R$). -/
theorem dropletCapillaryJump_inward_eq_spherical3D {c : EuclideanSpace ℝ (Fin 3)} {R σ : ℝ}
    (hR : 0 < R) {x : EuclideanSpace ℝ (Fin 3)}
    (hx_surf : x ∈ levelSet (sphericalSignedDist c R) 0) :
    youngLaplaceJump
        (-((1 / 2 : ℝ) * euclideanDiv (levelSetUnitNormal (sphericalSignedDist c R)) x)) σ =
      -(2 * σ / R) := by
  rw [meanCurvature_sphericalSignedDist hR hx_surf, youngLaplaceJump_def]
  norm_num
  ring

/-! ### Characteristic Zero-Contour Invariance & Translating-Droplet Witness -/

/-- Pointwise Lagrangian material derivative along a characteristic curve $\gamma'(t) =
\mathbf{s}_\Gamma(t, \gamma(t))$ for a differentiable level-set field $\Phi(t, \mathbf{x})$
satisfying $\partial_t \Phi + \mathbf{s}_\Gamma \cdot \nabla_{\mathbf{x}} \Phi = 0$: the
derivative $\frac{d}{dt} \Phi(t, \gamma(t))$ equals $0$. -/
theorem hasDerivAt_levelSet_along_characteristic {d : ℕ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {sGamma : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {t₀ : ℝ}
    (hΦ_fderiv : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Φ p.1 p.2)
      (deriv (fun t ↦ Φ t (γ t₀)) t₀ • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)) +
        (fderiv ℝ (Φ t₀) (γ t₀)).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))))
      (t₀, γ t₀))
    (hγ : HasDerivAt γ (sGamma t₀ (γ t₀)) t₀)
    (hpde : deriv (fun t ↦ Φ t (γ t₀)) t₀ +
      inner ℝ (sGamma t₀ (γ t₀)) (gradient (Φ t₀) (γ t₀)) = 0) :
    HasDerivAt (fun t ↦ Φ t (γ t)) 0 t₀ := by
  have hpair : HasDerivAt (fun t ↦ (t, γ t)) (1, sGamma t₀ (γ t₀)) t₀ :=
    HasDerivAt.prodMk (hasDerivAt_id t₀) hγ
  have hcomp := hΦ_fderiv.comp_hasDerivAt t₀ hpair
  have hval : (deriv (fun t ↦ Φ t (γ t₀)) t₀ •
        ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)) +
        (fderiv ℝ (Φ t₀) (γ t₀)).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))))
      (1, sGamma t₀ (γ t₀)) = 0 := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one]
    rw [← inner_gradient_eq_fderiv (Φ t₀) (γ t₀) (sGamma t₀ (γ t₀)), real_inner_comm]
    exact hpde
  simpa only [Function.comp_def, hval] using hcomp

/-- **Level-Set Zero-Contour Invariance**: if $\Phi(t, \gamma(t))$ solves the advection PDE
$\partial_t \Phi + \mathbf{s}_\Gamma \cdot \nabla_{\mathbf{x}} \Phi = 0$ on $[t_0, t_1]$ along a
characteristic $\gamma$ and $\gamma(t_0) \in \mathrm{levelSet}(\Phi(t_0), 0)$, then
$\gamma(t) \in \mathrm{levelSet}(\Phi(t), 0)$ for all $t \in [t_0, t_1]$. -/
theorem levelSet_zero_contour_invariance {d : ℕ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {sGamma : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    (hΦ_fderiv : ∀ t ∈ Set.Icc t₀ t₁,
      HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Φ p.1 p.2)
        (deriv (fun s ↦ Φ s (γ t)) t • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)) +
          (fderiv ℝ (Φ t) (γ t)).comp
            (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))))
        (t, γ t))
    (hγ : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt γ (sGamma t (γ t)) t)
    (hpde : ∀ t ∈ Set.Icc t₀ t₁, deriv (fun s ↦ Φ s (γ t)) t +
      inner ℝ (sGamma t (γ t)) (gradient (Φ t) (γ t)) = 0)
    (hinit : γ t₀ ∈ levelSet (Φ t₀) 0) :
    ∀ t ∈ Set.Icc t₀ t₁, γ t ∈ levelSet (Φ t) 0 := by
  intro t ht
  have hderiv : ∀ s ∈ Set.Icc t₀ t₁, HasDerivAt (fun τ ↦ Φ τ (γ τ)) 0 s := fun s hs ↦
    hasDerivAt_levelSet_along_characteristic (hΦ_fderiv s hs) (hγ s hs) (hpde s hs)
  let g : ℝ → ℝ := fun τ ↦ Φ τ (γ τ)
  have hbound : ‖g t - g t₀‖ ≤ (0 : ℝ) * ‖t - t₀‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := fun _ ↦ (0 : ℝ))
      (fun s hs ↦ (hderiv s hs).hasDerivWithinAt)
      (fun _ _ ↦ by norm_num) (convex_Icc t₀ t₁) ⟨le_rfl, ht₀₁⟩ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbound
  exact mem_levelSet_iff.mpr (hbound.trans (mem_levelSet_iff.mp hinit))

/-- **Translating-Droplet Non-Vacuity Witness**: the uniformly translating 3D unit droplet
$\Phi(t, \mathbf{x}) = \mathrm{sphereSignedDist}\,1\,(\mathbf{x} - t \mathbf{v}_0)$ with
non-zero interface velocity $\mathbf{v}_0 = \mathbf{e}_0$ jointly satisfies all differentiability,
eikonal, characteristic advection, and PDE hypotheses of `levelSet_zero_contour_invariance` on
$[0, 1]$ along $\gamma(t) = \mathbf{e}_0 + t \mathbf{v}_0$, with non-zero
$\partial_t \Phi = -1 \ne 0$, $\|\nabla \Phi\| = 1$, and $\gamma(t) \in \mathrm{levelSet}(\Phi(t),
0)$ for all $t \in [0, 1]$. -/
theorem translatingDroplet_zero_contour_witness :
    let v₀ : EuclideanSpace ℝ (Fin 3) := stdBasisVec 0
    let Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x ↦ sphereSignedDist 1 (x - t • v₀)
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ stdBasisVec 0 + t • v₀
    v₀ ≠ 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        deriv (fun s ↦ Φ s (γ t)) t = -1 ∧
          ‖gradient (Φ t) (γ t)‖ = 1 ∧
          γ t ∈ levelSet (Φ t) 0) := by
  dsimp only
  let v₀ : EuclideanSpace ℝ (Fin 3) := stdBasisVec 0
  let Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x ↦ sphereSignedDist 1 (x - t • v₀)
  let sGamma : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ v₀
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ stdBasisVec 0 + t • v₀
  have hv₀_ne : v₀ ≠ 0 := norm_ne_zero_iff.mp (by simp [v₀])
  have hsph_grad : HasGradientAt (sphereSignedDist (d := 3) 1) v₀ (stdBasisVec 0) := by
    have h := hasGradientAt_sphereSignedDist (d := 3) 1 hv₀_ne
    simpa only [v₀, norm_stdBasisVec, inv_one, one_smul] using h
  have hγ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (sGamma t (γ t)) t := fun t _ ↦ by
    have h1 := ((hasDerivAt_id' t).smul_const v₀).const_add (stdBasisVec (d := 3) 0)
    simpa only [γ, sGamma, one_smul] using h1
  have h_diff_pt : ∀ t : ℝ, γ t - t • v₀ = stdBasisVec 0 := fun t ↦ by simp [γ]
  have hΦ_t_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ Φ s (γ t)) (-1) t := fun t ↦ by
    have hinner : HasDerivAt (fun s ↦ γ t - s • v₀) (-v₀) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v₀).const_sub (γ t)
    have hsph_at : HasFDerivAt (sphereSignedDist (d := 3) 1)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) v₀) (γ t - t • v₀) := by
      simpa only [h_diff_pt t] using hsph_grad.hasFDerivAt
    have hcomp := hsph_at.comp_hasDerivAt t hinner
    have hval : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) v₀) (-v₀) = -1 := by
      simp [v₀]
    simpa only [Function.comp_def, Φ, hval] using hcomp
  have hΦ_x_grad : ∀ t : ℝ, HasGradientAt (Φ t) v₀ (γ t) := fun t ↦ by
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y - t • v₀)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) (γ t) :=
      (hasFDerivAt_id (γ t)).sub_const (t • v₀)
    have hsph_at : HasFDerivAt (sphereSignedDist (d := 3) 1)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) v₀) (γ t - t • v₀) := by
      simpa only [h_diff_pt t] using hsph_grad.hasFDerivAt
    have hcomp := hsph_at.comp (γ t) hsub
    rw [ContinuousLinearMap.comp_id] at hcomp
    change HasGradientAt (sphereSignedDist (d := 3) 1 ∘ fun y ↦ y - t • v₀) v₀ (γ t)
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hcomp.hasGradientAt
  have hΦ_fderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ Φ p.1 p.2)
        (deriv (fun s ↦ Φ s (γ t)) t • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3)) +
          (fderiv ℝ (Φ t) (γ t)).comp
            (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))))
        (t, γ t) := fun t _ ↦ by
    have hg : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.2 - p.1 • v₀)
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)) -
          (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).smulRight v₀) (t, γ t) := by
      have h1 := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin 3)) (p := (t, γ t))
      have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin 3))
        (p := (t, γ t))).smul_const v₀
      exact h1.sub h2
    have hsph_at : HasFDerivAt (sphereSignedDist (d := 3) 1)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) v₀)
        ((t, γ t).2 - (t, γ t).1 • v₀) := by
      simpa only [h_diff_pt t] using hsph_grad.hasFDerivAt
    have hcomp := hsph_at.comp (t, γ t) hg
    have heq : (-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3)) +
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) v₀).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) v₀).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)) -
            (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).smulRight v₀) := by
      apply ContinuousLinearMap.ext
      intro p
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', InnerProductSpace.toDual_apply_apply, inner_sub_right,
        real_inner_smul_right, smul_eq_mul]
      have hvv : inner ℝ v₀ v₀ = 1 := by simp [v₀]
      rw [hvv]
      ring
    rw [(hΦ_t_deriv t).deriv, (hΦ_x_grad t).hasFDerivAt.fderiv, heq]
    exact hcomp
  have hpde : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv (fun s ↦ Φ s (γ t)) t +
      inner ℝ (sGamma t (γ t)) (gradient (Φ t) (γ t)) = 0 := fun t _ ↦ by
    rw [(hΦ_t_deriv t).deriv, (hΦ_x_grad t).gradient]
    simp [sGamma, v₀]
  have hinit : γ 0 ∈ levelSet (Φ 0) 0 := by
    simp [mem_levelSet_iff, Φ, γ]
  have hinv := levelSet_zero_contour_invariance (by norm_num : (0 : ℝ) ≤ 1)
    hΦ_fderiv hγ_deriv hpde hinit
  refine ⟨hv₀_ne, fun t ht ↦ ⟨(hΦ_t_deriv t).deriv, ?_, hinv t ht⟩⟩
  rw [(hΦ_x_grad t).gradient]
  simp [v₀]

end LevelSet

end Papers.arxiv_2403_01847
