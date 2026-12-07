module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Bryukhov, "Potential Vector Fields
   in $\mathbb R^3$ and $\alpha$-Meridional Mappings of the Second Kind $(\alpha \in \mathbb R)$",
   arXiv:2412.19536v2, https://arxiv.org/abs/2412.19536. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Papers.arxiv_2412_19536.InhomogeneousModes
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Elliptic Euler–Poisson–Darboux Equations and Generalized Stokes–Beltrami Systems

This module formalizes the concluding portion of Section 3 (and the $\alpha = 0$ EPD/Stokes-stream
specialization in Section 4) of Dmitry Bryukhov, *"Potential Vector Fields in $\mathbb{R}^3$ and
$\alpha$-Meridional Mappings of the Second Kind $(\alpha \in \mathbb{R})$"* (`arXiv:2412.19536v2`,
`Bryukhov-arXiv-15Sep26-3D.tex` lines 1063–1180 and 1483–1491), under standard Lean axioms.

## Main declarations & source correspondence (`Bryukhov-arXiv-15Sep26-3D.tex`)

* Elliptic EPD equation (`EPD equation`, lines 1063–1075) & $\alpha = 0$ specialization
  (`EPD equation-0`, `Stokes stream-0`, lines 1483–1491): `IsEllipticEPDOn`,
  `IsEllipticEPDOppositeOn`, `isEllipticEPDOn_zero_iff`, `pullbackCyl`,
  `isAxialHyperbolicPotentialOn_pullback_iff_isEllipticEPDOn`,
  `isAxialHyperbolicHarmonicPotential_pullback_iff_isEllipticEPDOn`.
* Level surfaces & implicit differentiation (`level-C-axisym`, lines 1077–1103):
  `axisymLevelFun`, `axisymLevelSurface`, `pullbackCyl_preimage_axisymLevelSurface`,
  `axisymLevel_implicit_deriv_x0`, `axisymLevel_implicit_deriv_rho`,
  `pullbackCyl_level_implicit_deriv`, `exists_axisymLevel_implicit_x0`,
  `exists_axisymLevel_implicit_rho`.
* First separated Bessel–hyperbolic modes (lines 1106–1119): `epdModeX0`, `epdModeRho`,
  `epdMode`, `epdMode_1d_smooth_and_ode`, `isEllipticEPDOn_epdMode`,
  `epdModeRho_zero_beta_vanishes`, `epdMode_neg_beta_not_real_witness`.
* Second separated trigonometric–modified-Bessel modes, Proposition 4
  (`eq-sep-x_2-x_0-hyper-cyl`, lines 1121–1164): `epdModModeX0`, `epdModModeRho`, `epdModMode`,
  `epdModModeSum`, `epdModMode_1d_smooth_and_ode`, `isEllipticEPDOn_epdModMode`,
  `isEllipticEPDOn_epdModModeSum`, `isEllipticEPDOn_limit`, `isEllipticEPDOn_epdModMode_tsum`,
  `epdModModeRho_zero_gamma_vanishes`, `epdModMode_neg_gamma_witness`,
  `not_prop4_bessel_nonpos_gamma_always_real_integrable`.
* Generalized Stokes–Beltrami system & Stokes stream equation (`Stokes stream`, lines 1167–1180):
  `IsStokesBeltramiPairOn`, `isEllipticEPDOn_of_isStokesBeltramiPairOn`,
  `exists_stokesStream_of_isEllipticEPDOn`, `exists_stokesStream_of_isEllipticEPDOn_of_starConvex`,
  `exists_local_stokesStream_of_isEllipticEPDOn`, `stokesBeltrami_polynomial_witness`.

## Formalization notes

* First separated EPD modes (`Bryukhov-arXiv-15Sep26-3D.tex` lines 1106–1119): the display writes
  $\breve{\beta} \in \mathbb{R}$, whereas $\breve{\beta} = 0$ annihilates the regular $J$-branch
  (while $Y_{\alpha/2}$ is singular at $0$ and misses $\rho^\alpha$, witness
  `epdModeRho_zero_beta_vanishes`) and $\breve{\beta} < 0$ places $\breve{\beta}\rho$ on the
  negative-real branch cut producing non-real complex values (`epdMode_neg_beta_not_real_witness`).
  Hence real separated modes require $\breve{\beta} > 0$ (or explicit real-part projection).
* Second separated EPD modes, Proposition 4 (`Bryukhov-arXiv-15Sep26-3D.tex` lines 1121–1164):
  lines 1125 and 1139 write $\breve{\gamma} \in \mathbb{R}$ (and $\breve{\gamma} \in \mathbb{Z}$),
  whereas $\breve{\gamma} = 0$ annihilates $I_{\alpha/2}(0)$ for $\alpha > 0$ while $K_{\alpha/2}$
  is non-integrable at $0$ (missing nonzero $\breve{\gamma} = 0$ solutions such as $\rho^\alpha$,
  witness `epdModModeRho_zero_gamma_vanishes`), and $\breve{\gamma} < 0$ leaves Schläfli's integral
  for $K_{\alpha/2}(\breve{\gamma}\rho)$ non-integrable while placing $\breve{\gamma}\rho < 0$ on
  the branch cut of `Complex.besselI` (`epdModMode_neg_gamma_witness`,
  `not_prop4_bessel_nonpos_gamma_always_real_integrable`). Hence real separated modes require
  $\breve{\gamma} > 0$.
-/

public section
noncomputable section

open Laplacian Set Filter
open scoped Gradient Topology

namespace Papers.arxiv_2412_19536

private def coordCLM2' (i : Fin 2) : Vec2 →L[ℝ] ℝ := EuclideanSpace.proj i

/-- Two-dimensional elliptic Euler–Poisson–Darboux (EPD) equation in meridian coordinates
$q = (x_0, \rho)$: $\rho (\partial_0^2 g + \partial_1^2 g) - (\alpha - 1)\partial_1 g = 0$. -/
@[expose] def IsEllipticEPDOn (α : ℝ) (g : Vec2 → ℝ) (D : Set Vec2) : Prop :=
  ∀ q ∈ D, q 1 * (partialDeriv 0 (partialDeriv 0 g) q + partialDeriv 1 (partialDeriv 1 g) q) -
    (α - 1) * partialDeriv 1 g q = 0

/-- Conjugate Stokes stream equation in meridian coordinates $q = (x_0, \rho)$:
$\rho (\partial_0^2 \hat{g} + \partial_1^2 \hat{g}) + (\alpha - 1)\partial_1 \hat{g} = 0$. -/
@[expose] def IsEllipticEPDOppositeOn (α : ℝ) (gHat : Vec2 → ℝ) (D : Set Vec2) : Prop :=
  ∀ q ∈ D, q 1 * (partialDeriv 0 (partialDeriv 0 gHat) q +
      partialDeriv 1 (partialDeriv 1 gHat) q) + (α - 1) * partialDeriv 1 gHat q = 0

/-- Specialization $\alpha = 0$ of the elliptic EPD and Stokes stream equations
(`Bryukhov-arXiv-15Sep26-3D.tex`, eqns `EPD equation-0` and `Stokes stream-0`, lines 1483–1491):
$\rho (\partial_{x_0}^2 g + \partial_\rho^2 g) + \partial_\rho g = 0$ and
$\rho (\partial_{x_0}^2 \hat{g} + \partial_\rho^2 \hat{g}) - \partial_\rho \hat{g} = 0$. -/
theorem isEllipticEPDOn_zero_iff (g gHat : Vec2 → ℝ) (D : Set Vec2) :
    (IsEllipticEPDOn 0 g D ↔ ∀ q ∈ D,
      q 1 * (partialDeriv 0 (partialDeriv 0 g) q + partialDeriv 1 (partialDeriv 1 g) q) +
        partialDeriv 1 g q = 0) ∧
      (IsEllipticEPDOppositeOn 0 gHat D ↔ ∀ q ∈ D,
        q 1 * (partialDeriv 0 (partialDeriv 0 gHat) q +
          partialDeriv 1 (partialDeriv 1 gHat) q) - partialDeriv 1 gHat q = 0) := by
  constructor <;> refine forall₂_congr fun q _ ↦ ?_ <;> ring_nf

/-- Pullback of an axisymmetric meridian function $g(x_0, \rho)$ to $\mathbb{R}^3$. -/
@[expose] def pullbackCyl (g : Vec2 → ℝ) (x : Vec3) : ℝ := g (vec2 (x 0) (cylRho x))

/-- Unfolding lemma for `pullbackCyl`. -/
@[simp, grind =]
theorem pullbackCyl_apply (g : Vec2 → ℝ) (x : Vec3) :
    pullbackCyl g x = g (vec2 (x 0) (cylRho x)) := by rfl

private lemma contDiffAt_cylRho {x : Vec3} (hx : 0 < cylRho x) : ContDiffAt ℝ 2 cylRho x := by
  have hsq_ne : x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by rw [← cylRho_sq]; exact (sq_pos_of_pos hx).ne'
  have hc : ContDiffAt ℝ 2 (fun y : Vec3 ↦ (y 1) ^ 2 + (y 2) ^ 2) x :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.pow 2)).contDiffAt
  have hrp : ContDiffAt ℝ 2 (fun y : Vec3 ↦ (y 1 ^ 2 + y 2 ^ 2) ^ (1 / 2 : ℝ)) x := by
    have hr : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (x 1 ^ 2 + x 2 ^ 2) :=
      Real.contDiffAt_rpow_const_of_ne (p := (1 / 2 : ℝ)) hsq_ne
    have hf : ContDiffAt ℝ 2 ((fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) ∘
        fun y : Vec3 ↦ y 1 ^ 2 + y 2 ^ 2) x := hr.comp x hc
    exact hf
  refine hrp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [cylRho_def, Real.sqrt_eq_rpow]

private lemma hasDerivAt_cylRho_partial (x : Vec3) (hx : 0 < cylRho x) :
    partialDeriv 0 cylRho x = 0 ∧
      partialDeriv 1 cylRho x = x 1 / cylRho x ∧
      partialDeriv 2 cylRho x = x 2 / cylRho x := by
  have hc1 : DifferentiableAt ℝ (fun y : Vec3 ↦ y 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt
  have hc2 : DifferentiableAt ℝ (fun y : Vec3 ↦ y 2) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt
  have hsq_pos : 0 < x 1 ^ 2 + x 2 ^ 2 := by rw [← cylRho_sq]; exact sq_pos_of_pos hx
  have hsq_diff : DifferentiableAt ℝ (fun y : Vec3 ↦ y 1 ^ 2 + y 2 ^ 2) x :=
    (hc1.pow 2).add (hc2.pow 2)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (1 / (2 * cylRho x))
      (x 1 ^ 2 + x 2 ^ 2) := by
    refine (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hsq_pos.ne')).congr_deriv ?_
    rw [cylRho_def, Real.sqrt_eq_rpow, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg hsq_pos.le]
    ring
  have hf_rad : HasFDerivAt cylRho
      ((1 / (2 * cylRho x)) • fderiv ℝ (fun y : Vec3 ↦ y 1 ^ 2 + y 2 ^ 2) x) x :=
    (hsqrt.comp_hasFDerivAt x hsq_diff.hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by rw [cylRho_def, Real.sqrt_eq_rpow]; rfl)
  have hp_sq : ∀ i j : Fin 3,
      partialDeriv i (fun y : Vec3 ↦ y j ^ 2) x = if j = i then 2 * x j else 0 := fun i j ↦ by
    have hcj : DifferentiableAt ℝ (fun y : Vec3 ↦ y j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
    have hsq : (fun y : Vec3 ↦ y j ^ 2) = fun y : Vec3 ↦ y j * y j := funext fun y ↦ sq (y j)
    rw [hsq, partialDeriv_mul i hcj hcj, partialDeriv_coord]
    split_ifs <;> ring
  have hsq_p : ∀ i : Fin 3, partialDeriv i (fun y : Vec3 ↦ y 1 ^ 2 + y 2 ^ 2) x =
      (if (1 : Fin 3) = i then 2 * x 1 else 0) +
        (if (2 : Fin 3) = i then 2 * x 2 else 0) := fun i ↦ by
    rw [partialDeriv_add i (hc1.fun_pow 2) (hc2.fun_pow 2), hp_sq i 1, hp_sq i 2]
  have hpd : ∀ i : Fin 3, partialDeriv i cylRho x =
      (1 / (2 * cylRho x)) * partialDeriv i (fun y : Vec3 ↦ y 1 ^ 2 + y 2 ^ 2) x := fun i ↦ by
    rw [partialDeriv_def, hf_rad.fderiv]; rfl
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [hpd 0, hsq_p 0]; simp [h10, h20]
  · rw [hpd 1, hsq_p 1]; simp [h21]; field_simp [hx.ne']
  · rw [hpd 2, hsq_p 2]; simp [h12]; field_simp [hx.ne']

private lemma contDiffAt_vec2_cylRho {n : WithTop ℕ∞} {x : Vec3} (hx : 0 < cylRho x)
    (hn : n ≤ 2) : ContDiffAt ℝ n (fun y : Vec3 ↦ vec2 (y 0) (cylRho y)) x := by
  have hc0 : ContDiffAt ℝ n (fun y : Vec3 ↦
      (y 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt).smul contDiffAt_const
  have hc1 : ContDiffAt ℝ n (fun y : Vec3 ↦
      cylRho y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) x :=
    ((contDiffAt_cylRho hx).of_le hn).smul contDiffAt_const
  refine (hc0.add hc1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  apply ext_vec2 <;> simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]

private lemma pullbackCyl_contDiffAt {g : Vec2 → ℝ} {x : Vec3} (hx : 0 < cylRho x)
    (hg : ContDiffAt ℝ 2 g (vec2 (x 0) (cylRho x))) : ContDiffAt ℝ 2 (pullbackCyl g) x :=
  hg.comp x (contDiffAt_vec2_cylRho hx le_rfl)

private lemma pullbackCyl_first_partials {g : Vec2 → ℝ} {x : Vec3} (hx : 0 < cylRho x)
    (hg : DifferentiableAt ℝ g (vec2 (x 0) (cylRho x))) :
    partialDeriv 0 (pullbackCyl g) x = partialDeriv 0 g (vec2 (x 0) (cylRho x)) ∧
      partialDeriv 1 (pullbackCyl g) x =
        partialDeriv 1 g (vec2 (x 0) (cylRho x)) * (x 1 / cylRho x) ∧
      partialDeriv 2 (pullbackCyl g) x =
        partialDeriv 1 g (vec2 (x 0) (cylRho x)) * (x 2 / cylRho x) := by
  have hρ_diff : DifferentiableAt ℝ cylRho x :=
    (contDiffAt_cylRho hx).differentiableAt two_ne_zero
  have hmap_fderiv : HasFDerivAt (fun y : Vec3 ↦ vec2 (y 0) (cylRho y))
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) +
        ((fderiv ℝ cylRho x).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))) x := by
    have hc0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have hc1 := hρ_diff.hasFDerivAt.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    refine (hc0.add hc1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    apply ext_vec2 <;> simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]
  have hcomp := hg.hasFDerivAt.comp x hmap_fderiv
  have hpd_chain : ∀ i : Fin 3, partialDeriv i (pullbackCyl g) x =
      partialDeriv 0 g (vec2 (x 0) (cylRho x)) * (if i = 0 then 1 else 0) +
        partialDeriv 1 g (vec2 (x 0) (cylRho x)) * partialDeriv i cylRho x := fun i ↦ by
    change (fderiv ℝ (g ∘ fun y : Vec3 ↦ vec2 (y 0) (cylRho y)) x)
      (EuclideanSpace.single i 1) = _
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.smulRight_apply]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h0 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) (EuclideanSpace.single i (1 : ℝ)) =
        if i = 0 then (1 : ℝ) else 0 := by fin_cases i <;> simp [EuclideanSpace.proj]
    rw [h0]
    change (if i = 0 then (1 : ℝ) else 0) * partialDeriv 0 g (vec2 (x 0) (cylRho x)) +
        partialDeriv i cylRho x * partialDeriv 1 g (vec2 (x 0) (cylRho x)) = _
    ring
  obtain ⟨hr0, hr1, hr2⟩ := hasDerivAt_cylRho_partial x hx
  refine ⟨?_, ?_, ?_⟩
  · simpa [hr0] using hpd_chain 0
  · simpa [Fin.reduceEq, hr1] using hpd_chain 1
  · simpa [Fin.reduceEq, hr2] using hpd_chain 2

/-- Equivalence between the 3D $\alpha$-axial-hyperbolic PDE and the 2D elliptic EPD equation:
on an open set $\Lambda \subset \{\rho > 0\}$ mapped onto
$D = \{(x_0, \rho(x)) \mid x \in \Lambda\}$, the axisymmetric potential
$h(x) = g(x_0, \rho(x))$ solves the 3D $\alpha$-axial-hyperbolic PDE iff $g$ solves the 2D
elliptic EPD equation on $D$. -/
theorem isAxialHyperbolicPotentialOn_pullback_iff_isEllipticEPDOn {α : ℝ} {g : Vec2 → ℝ}
    {Λ : Set Vec3} {D : Set Vec2} (hΛ : IsOpen Λ)
    (hρ : ∀ x ∈ Λ, 0 < cylRho x) (hmem : ∀ x ∈ Λ, vec2 (x 0) (cylRho x) ∈ D)
    (hsurj : ∀ q ∈ D, ∃ x ∈ Λ, vec2 (x 0) (cylRho x) = q)
    (hg : ContDiffOn ℝ 2 g D) :
    IsAxialHyperbolicPotentialOn α (pullbackCyl g) Λ ↔ IsEllipticEPDOn α g D := by
  have hD : IsOpen D := by
    have hD_eq : D = (fun x : Vec3 ↦ vec2 (x 0) (cylRho x)) '' Λ := Set.ext fun q ↦
      ⟨fun hq ↦ let ⟨x, hx, hx_eq⟩ := hsurj q hq; ⟨x, hx, hx_eq⟩,
       fun ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ hmem x hx⟩
    rw [hD_eq]
    exact isOpen_image_vec2_cylRho hΛ hρ
  have hpt : ∀ x ∈ Λ,
      (x 1 ^ 2 + x 2 ^ 2) * (Δ (pullbackCyl g)) x -
        α * (x 1 * partialDeriv 1 (pullbackCyl g) x +
          x 2 * partialDeriv 2 (pullbackCyl g) x) =
      cylRho x * (cylRho x * (partialDeriv 0 (partialDeriv 0 g) (vec2 (x 0) (cylRho x)) +
          partialDeriv 1 (partialDeriv 1 g) (vec2 (x 0) (cylRho x))) -
        (α - 1) * partialDeriv 1 g (vec2 (x 0) (cylRho x))) := by
    intro x hx
    have hx_pos : 0 < cylRho x := hρ x hx
    have hmem_nhds : Λ ∈ 𝓝 x := hΛ.mem_nhds hx
    have hg_at : ContDiffAt ℝ 2 g (vec2 (x 0) (cylRho x)) :=
      hg.contDiffAt (hD.mem_nhds (hmem x hx))
    have hh_at : ContDiffAt ℝ 2 (pullbackCyl g) x := pullbackCyl_contDiffAt hx_pos hg_at
    have hp_ev : ∀ y ∈ Λ,
        partialDeriv 0 (pullbackCyl g) y = partialDeriv 0 g (vec2 (y 0) (cylRho y)) ∧
          partialDeriv 1 (pullbackCyl g) y =
            partialDeriv 1 g (vec2 (y 0) (cylRho y)) * (y 1 / cylRho y) ∧
          partialDeriv 2 (pullbackCyl g) y =
            partialDeriv 1 g (vec2 (y 0) (cylRho y)) * (y 2 / cylRho y) := fun y hy ↦
      pullbackCyl_first_partials (hρ y hy)
        ((hg.contDiffAt (hD.mem_nhds (hmem y hy))).differentiableAt two_ne_zero)
    have hp0_ev : partialDeriv 0 (pullbackCyl g) =ᶠ[𝓝 x] pullbackCyl (partialDeriv 0 g) := by
      filter_upwards [hmem_nhds] with y hy using (hp_ev y hy).1
    have hp1_ev : partialDeriv 1 (pullbackCyl g) =ᶠ[𝓝 x]
        fun y ↦ pullbackCyl (partialDeriv 1 g) y * (y 1 / cylRho y) := by
      filter_upwards [hmem_nhds] with y hy using (hp_ev y hy).2.1
    have hp2_ev : partialDeriv 2 (pullbackCyl g) =ᶠ[𝓝 x]
        fun y ↦ pullbackCyl (partialDeriv 1 g) y * (y 2 / cylRho y) := by
      filter_upwards [hmem_nhds] with y hy using (hp_ev y hy).2.2
    have hg_d1 : ∀ k : Fin 2, ContDiffAt ℝ 1 (partialDeriv k g) (vec2 (x 0) (cylRho x)) :=
      fun k ↦ (hg_at.fderiv_right (by norm_num)).clm_apply contDiffAt_const
    have hpb_diff : ∀ k : Fin 2, DifferentiableAt ℝ (pullbackCyl (partialDeriv k g)) x := fun k ↦
      ((hg_d1 k).comp x (contDiffAt_vec2_cylRho hx_pos (by simp))).differentiableAt one_ne_zero
    have hp_pb0 : partialDeriv 0 (pullbackCyl (partialDeriv 0 g)) x =
        partialDeriv 0 (partialDeriv 0 g) (vec2 (x 0) (cylRho x)) :=
      (pullbackCyl_first_partials hx_pos ((hg_d1 0).differentiableAt one_ne_zero)).1
    have hp_pb1_1 : partialDeriv 1 (pullbackCyl (partialDeriv 1 g)) x =
        partialDeriv 1 (partialDeriv 1 g) (vec2 (x 0) (cylRho x)) * (x 1 / cylRho x) :=
      (pullbackCyl_first_partials hx_pos ((hg_d1 1).differentiableAt one_ne_zero)).2.1
    have hp_pb1_2 : partialDeriv 2 (pullbackCyl (partialDeriv 1 g)) x =
        partialDeriv 1 (partialDeriv 1 g) (vec2 (x 0) (cylRho x)) * (x 2 / cylRho x) :=
      (pullbackCyl_first_partials hx_pos ((hg_d1 1).differentiableAt one_ne_zero)).2.2
    have hρ_diff : DifferentiableAt ℝ cylRho x :=
      (contDiffAt_cylRho hx_pos).differentiableAt two_ne_zero
    have hq_diff : ∀ k : Fin 3, DifferentiableAt ℝ (fun y : Vec3 ↦ y k / cylRho y) x := fun k ↦
      have hk_d : DifferentiableAt ℝ (fun y : Vec3 ↦ y k) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt
      hk_d.fun_mul (hρ_diff.fun_inv hx_pos.ne')
    obtain ⟨_, hr1, hr2⟩ := hasDerivAt_cylRho_partial x hx_pos
    have hdiv : ∀ k : Fin 3, partialDeriv k (fun y : Vec3 ↦ y k / cylRho y) x =
        (cylRho x - x k * partialDeriv k cylRho x) / cylRho x ^ 2 := fun k ↦ by
      have hkd : DifferentiableAt ℝ (fun y : Vec3 ↦ y k) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt
      rw [partialDeriv_div k hkd hρ_diff hx_pos.ne', partialDeriv_coord_same]
      ring
    have h00 : partialDeriv 0 (partialDeriv 0 (pullbackCyl g)) x =
        partialDeriv 0 (partialDeriv 0 g) (vec2 (x 0) (cylRho x)) := by
      rw [partialDeriv_congr_nhds 0 hp0_ev, hp_pb0]
    have h11 : partialDeriv 1 (partialDeriv 1 (pullbackCyl g)) x =
        partialDeriv 1 (partialDeriv 1 g) (vec2 (x 0) (cylRho x)) * (x 1 / cylRho x) ^ 2 +
          partialDeriv 1 g (vec2 (x 0) (cylRho x)) *
            ((cylRho x - x 1 * (x 1 / cylRho x)) / cylRho x ^ 2) := by
      rw [partialDeriv_congr_nhds 1 hp1_ev, partialDeriv_mul 1 (hpb_diff 1) (hq_diff 1),
        hp_pb1_1, hdiv 1, hr1]
      dsimp only [pullbackCyl]; ring
    have h22 : partialDeriv 2 (partialDeriv 2 (pullbackCyl g)) x =
        partialDeriv 1 (partialDeriv 1 g) (vec2 (x 0) (cylRho x)) * (x 2 / cylRho x) ^ 2 +
          partialDeriv 1 g (vec2 (x 0) (cylRho x)) *
            ((cylRho x - x 2 * (x 2 / cylRho x)) / cylRho x ^ 2) := by
      rw [partialDeriv_congr_nhds 2 hp2_ev, partialDeriv_mul 2 (hpb_diff 1) (hq_diff 2),
        hp_pb1_2, hdiv 2, hr2]
      dsimp only [pullbackCyl]; ring
    have hsq := cylRho_sq x
    have h12sum :
        partialDeriv 1 (partialDeriv 1 (pullbackCyl g)) x +
          partialDeriv 2 (partialDeriv 2 (pullbackCyl g)) x =
        partialDeriv 1 (partialDeriv 1 g) (vec2 (x 0) (cylRho x)) +
          partialDeriv 1 g (vec2 (x 0) (cylRho x)) / cylRho x := by
      rw [h11, h22]
      field_simp [hx_pos.ne']
      linear_combination (partialDeriv 1 (partialDeriv 1 g) (vec2 (x 0) (cylRho x)) * cylRho x -
        partialDeriv 1 g (vec2 (x 0) (cylRho x))) * hsq.symm
    have hradsum :
        x 1 * partialDeriv 1 (pullbackCyl g) x + x 2 * partialDeriv 2 (pullbackCyl g) x =
          cylRho x * partialDeriv 1 g (vec2 (x 0) (cylRho x)) := by
      rw [(hp_ev x hx).2.1, (hp_ev x hx).2.2]
      field_simp [hx_pos.ne']
      linear_combination partialDeriv 1 g (vec2 (x 0) (cylRho x)) * hsq.symm
    rw [laplacian_vec3_eq_add_second_partialDeriv hh_at, add_assoc, h00, h12sum, hradsum, ← hsq]
    field_simp [hx_pos.ne']; ring
  constructor
  · intro hax q hq
    obtain ⟨x, hx, rfl⟩ := hsurj q hq
    have h0 := hax x hx
    rw [hpt x hx, mul_eq_zero] at h0
    exact h0.resolve_left (hρ x hx).ne'
  · intro hepd x hx
    have hq := hepd (vec2 (x 0) (cylRho x)) (hmem x hx)
    simp only [vec2_apply_one] at hq
    rw [hpt x hx, hq, mul_zero]

/-- On an open simply connected domain $\Lambda \subset \{\rho > 0\}$ mapped onto
$D = \{(x_0, \rho(x)) \mid x \in \Lambda\}$ with $\alpha > 0$, the pullback `pullbackCyl g` of a
$C^2$ meridian function $g$ is an $\alpha$-axial-hyperbolic harmonic potential on $\Lambda$ iff
$g$ solves the 2D elliptic EPD equation on $D$. -/
theorem isAxialHyperbolicHarmonicPotential_pullback_iff_isEllipticEPDOn {α : ℝ} {g : Vec2 → ℝ}
    {Λ : Set Vec3} {D : Set Vec2} (hα : 0 < α) (hΛ : IsOpen Λ) (hsc : IsSimplyConnected Λ)
    (hρ : ∀ x ∈ Λ, 0 < cylRho x) (hmem : ∀ x ∈ Λ, vec2 (x 0) (cylRho x) ∈ D)
    (hsurj : ∀ q ∈ D, ∃ x ∈ Λ, vec2 (x 0) (cylRho x) = q)
    (hg : ContDiffOn ℝ 2 g D) :
    IsAxialHyperbolicHarmonicPotential α (pullbackCyl g) Λ ↔ IsEllipticEPDOn α g D := by
  have hD : IsOpen D := by
    have hD_eq : D = (fun x : Vec3 ↦ vec2 (x 0) (cylRho x)) '' Λ := Set.ext fun q ↦
      ⟨fun hq ↦ let ⟨x, hx, hx_eq⟩ := hsurj q hq; ⟨x, hx, hx_eq⟩,
       fun ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ hmem x hx⟩
    rw [hD_eq]
    exact isOpen_image_vec2_cylRho hΛ hρ
  have hpb_cd : ContDiffOn ℝ 2 (pullbackCyl g) Λ := fun x hx ↦
    (pullbackCyl_contDiffAt (hρ x hx) (hg.contDiffAt (hD.mem_nhds (hmem x hx)))).contDiffWithinAt
  exact Iff.trans ⟨fun h ↦ h.2.2.2.2.2, fun h ↦ ⟨hα, hΛ, hsc, hρ, hpb_cd, h⟩⟩
    (isAxialHyperbolicPotentialOn_pullback_iff_isEllipticEPDOn hΛ hρ hmem hsurj hg)

/-! ### Level Surfaces and Implicit Differentiation (`Bryukhov-arXiv-15Sep26-3D.tex`,
  lines 1077–1103) -/

/-- Level-surface function $g_C(x_0, \rho) = g(x_0, \rho) - C$ in meridian coordinates. -/
def axisymLevelFun (g : Vec2 → ℝ) (C : ℝ) (q : Vec2) : ℝ := g q - C

/-- Unfolding lemma for `axisymLevelFun`. -/
@[simp, grind =]
theorem axisymLevelFun_apply (g : Vec2 → ℝ) (C : ℝ) (q : Vec2) :
    axisymLevelFun g C q = g q - C := by rfl

/-- Meridian level set $\{q \in D \mid g_C(q) = 0\} = \{q \in D \mid g(q) = C\}$. -/
def axisymLevelSurface (g : Vec2 → ℝ) (D : Set Vec2) (C : ℝ) : Set Vec2 :=
  {q ∈ D | axisymLevelFun g C q = 0}

/-- Membership characterization for `axisymLevelSurface`. -/
@[simp, grind =]
theorem mem_axisymLevelSurface_iff (g : Vec2 → ℝ) (D : Set Vec2) (C : ℝ) (q : Vec2) :
    q ∈ axisymLevelSurface g D C ↔ q ∈ D ∧ g q = C := by
  simp [axisymLevelSurface, axisymLevelFun, sub_eq_zero]

/-- Partial derivatives of $g_C(x_0, \rho) = g(x_0, \rho) - C$ coincide with those of $g$. -/
@[simp]
theorem partialDeriv_axisymLevelFun (i : Fin 2) (g : Vec2 → ℝ) (C : ℝ) (q : Vec2) :
    partialDeriv i (axisymLevelFun g C) q = partialDeriv i g q := by
  have heq : axisymLevelFun g C = fun y ↦ g y - C := rfl
  rw [partialDeriv_def, partialDeriv_def, heq, fderiv_sub_const]

/-- Preimage of a meridian level surface under $(x_0, \rho)$ equals the 3D equipotential surface
of `pullbackCyl g`. -/
theorem pullbackCyl_preimage_axisymLevelSurface {g : Vec2 → ℝ} {D : Set Vec2} {Λ : Set Vec3}
    {C : ℝ} (hmem : ∀ x ∈ Λ, vec2 (x 0) (cylRho x) ∈ D) :
    {x ∈ Λ | vec2 (x 0) (cylRho x) ∈ axisymLevelSurface g D C} =
      equipotentialSurface (pullbackCyl g) Λ C := by
  rw [equipotentialSurface_eq_zeroSet_levelFunction]
  ext x
  simp only [Set.mem_sep_iff, mem_axisymLevelSurface_iff, levelFunction_def, pullbackCyl_apply,
    sub_eq_zero]
  exact ⟨fun ⟨hx, _, hC⟩ ↦ ⟨hx, hC⟩, fun ⟨hx, hC⟩ ↦ ⟨hx, hmem x hx, hC⟩⟩

private lemma hasDerivAt_comp_vec2 {g : Vec2 → ℝ} {f₀ f₁ : ℝ → ℝ} {d₀ d₁ t : ℝ}
    (hg : DifferentiableAt ℝ g (vec2 (f₀ t) (f₁ t)))
    (hf₀ : HasDerivAt f₀ d₀ t) (hf₁ : HasDerivAt f₁ d₁ t) :
    HasDerivAt (fun s ↦ g (vec2 (f₀ s) (f₁ s)))
      (d₀ * partialDeriv 0 g (vec2 (f₀ t) (f₁ t)) +
        d₁ * partialDeriv 1 g (vec2 (f₀ t) (f₁ t))) t := by
  have hv : HasDerivAt (fun s ↦ vec2 (f₀ s) (f₁ s))
      (d₀ • EuclideanSpace.single (0 : Fin 2) 1 + d₁ • EuclideanSpace.single (1 : Fin 2) 1) t :=
    ((hf₀.smul_const _).add (hf₁.smul_const _)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by
        apply ext_vec2 <;> simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single])
  refine (hg.hasFDerivAt.comp_hasDerivAt t hv).congr_deriv ?_
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, partialDeriv_def, partialDeriv_def]

/-- Implicit differentiation of $g_C(x_0, \rho) = g(x_0, \rho) - C = 0$ for $x_0 = x_0(\rho)$
(`Bryukhov-arXiv-15Sep26-3D.tex`, lines 1084–1093): whenever $\tau \mapsto (x_0(\tau), \tau)$
lies on $g_C = 0$ near $\rho$ with $\partial_{x_0} g(x_0(\rho), \rho) \ne 0$,
$dx_0/d\rho = -(\partial_\rho g)(\partial_{x_0} g)^{-1}$. -/
theorem axisymLevel_implicit_deriv_x0 {g : Vec2 → ℝ} {x₀ : ℝ → ℝ} {C rho : ℝ}
    (hlevel : ∀ᶠ τ in 𝓝 rho, axisymLevelFun g C (vec2 (x₀ τ) τ) = 0)
    (hx₀ : DifferentiableAt ℝ x₀ rho) (hg : DifferentiableAt ℝ g (vec2 (x₀ rho) rho))
    (hg0 : partialDeriv 0 g (vec2 (x₀ rho) rho) ≠ 0) :
    HasDerivAt x₀ (-partialDeriv 1 g (vec2 (x₀ rho) rho) *
        (partialDeriv 0 g (vec2 (x₀ rho) rho))⁻¹) rho ∧
      deriv x₀ rho = -partialDeriv 1 g (vec2 (x₀ rho) rho) *
        (partialDeriv 0 g (vec2 (x₀ rho) rho))⁻¹ := by
  have hc : HasDerivAt (fun τ ↦ g (vec2 (x₀ τ) τ)) 0 rho :=
    (hasDerivAt_const rho C).congr_of_eventuallyEq (hlevel.mono fun _ h ↦ sub_eq_zero.mp h)
  have hz := (hasDerivAt_comp_vec2 hg hx₀.hasDerivAt (hasDerivAt_id rho)).unique hc
  have hdx : deriv x₀ rho = -partialDeriv 1 g (vec2 (x₀ rho) rho) *
      (partialDeriv 0 g (vec2 (x₀ rho) rho))⁻¹ :=
    (eq_mul_inv_iff_mul_eq₀ hg0).mpr (by dsimp at hz; rw [one_mul] at hz; linarith)
  exact ⟨hdx ▸ hx₀.hasDerivAt, hdx⟩

/-- Implicit differentiation of $g_C(x_0, \rho) = g(x_0, \rho) - C = 0$ for $\rho = \rho(x_0)$
(`Bryukhov-arXiv-15Sep26-3D.tex`, lines 1095–1103): whenever $\tau \mapsto (\tau, \rho(\tau))$
lies on $g_C = 0$ near $x_0$ with $\partial_\rho g(x_0, \rho(x_0)) \ne 0$,
$d\rho/dx_0 = -(\partial_{x_0} g)(\partial_\rho g)^{-1}$. -/
theorem axisymLevel_implicit_deriv_rho {g : Vec2 → ℝ} {rho : ℝ → ℝ} {C x₀ : ℝ}
    (hlevel : ∀ᶠ τ in 𝓝 x₀, axisymLevelFun g C (vec2 τ (rho τ)) = 0)
    (hrho : DifferentiableAt ℝ rho x₀) (hg : DifferentiableAt ℝ g (vec2 x₀ (rho x₀)))
    (hg1 : partialDeriv 1 g (vec2 x₀ (rho x₀)) ≠ 0) :
    HasDerivAt rho (-partialDeriv 0 g (vec2 x₀ (rho x₀)) *
        (partialDeriv 1 g (vec2 x₀ (rho x₀)))⁻¹) x₀ ∧
      deriv rho x₀ = -partialDeriv 0 g (vec2 x₀ (rho x₀)) *
        (partialDeriv 1 g (vec2 x₀ (rho x₀)))⁻¹ := by
  have hc : HasDerivAt (fun τ ↦ g (vec2 τ (rho τ))) 0 x₀ :=
    (hasDerivAt_const x₀ C).congr_of_eventuallyEq (hlevel.mono fun _ h ↦ sub_eq_zero.mp h)
  have hz := (hasDerivAt_comp_vec2 hg (hasDerivAt_id x₀) hrho.hasDerivAt).unique hc
  have hdr : deriv rho x₀ = -partialDeriv 0 g (vec2 x₀ (rho x₀)) *
      (partialDeriv 1 g (vec2 x₀ (rho x₀)))⁻¹ :=
    (eq_mul_inv_iff_mul_eq₀ hg1).mpr (by dsimp at hz; rw [one_mul] at hz; linarith)
  exact ⟨hdr ▸ hrho.hasDerivAt, hdr⟩

/-- Three-dimensional implicit differentiation for the axisymmetric level surface
$h_C(x_0, x_1, x_2) = g(x_0, \rho) - C = 0$ via `pullbackCyl`: if $x_0(y_1, y_2)$ solves
`pullbackCyl g (vec3 (x₀ y) (y 0) (y 1)) = C` near $y = (x_1, x_2)$ with $\rho > 0$ and
$\partial_{x_0} g \ne 0$, then
$\partial_{x_k} x_0 = -(\partial_k (\mathrm{pullbackCyl}\,g))(\partial_0
(\mathrm{pullbackCyl}\,g))^{-1}
= -(\partial_\rho g)(\partial_{x_0} g)^{-1} (x_k / \rho)$ for $k = 1, 2$. -/
theorem pullbackCyl_level_implicit_deriv {g : Vec2 → ℝ} {x₀ : Vec2 → ℝ} {C x₁ x₂ : ℝ}
    (hlevel : ∀ᶠ y : Vec2 in 𝓝 (vec2 x₁ x₂),
      pullbackCyl g (vec3 (x₀ y) (y 0) (y 1)) - C = 0)
    (hx₀ : DifferentiableAt ℝ x₀ (vec2 x₁ x₂))
    (hρ_pos : 0 < cylRho (vec3 (x₀ (vec2 x₁ x₂)) x₁ x₂))
    (hg : DifferentiableAt ℝ g (vec2 (x₀ (vec2 x₁ x₂)) (cylRho (vec3 (x₀ (vec2 x₁ x₂)) x₁ x₂))))
    (hg0 : partialDeriv 0 g
      (vec2 (x₀ (vec2 x₁ x₂)) (cylRho (vec3 (x₀ (vec2 x₁ x₂)) x₁ x₂))) ≠ 0) :
    let y₀ := vec2 x₁ x₂
    let x := vec3 (x₀ y₀) x₁ x₂
    let q := vec2 (x 0) (cylRho x)
    partialDeriv 0 x₀ y₀ =
        -partialDeriv 1 (pullbackCyl g) x * (partialDeriv 0 (pullbackCyl g) x)⁻¹ ∧
      partialDeriv 1 x₀ y₀ =
        -partialDeriv 2 (pullbackCyl g) x * (partialDeriv 0 (pullbackCyl g) x)⁻¹ ∧
      partialDeriv 0 x₀ y₀ =
        -(partialDeriv 1 g q * (x₁ / cylRho x)) * (partialDeriv 0 g q)⁻¹ ∧
      partialDeriv 1 x₀ y₀ =
        -(partialDeriv 1 g q * (x₂ / cylRho x)) * (partialDeriv 0 g q)⁻¹ := by
  intro y₀ x q
  have hmap : DifferentiableAt ℝ (fun z : Vec3 ↦ vec2 (z 0) (cylRho z)) x :=
    (contDiffAt_vec2_cylRho hρ_pos le_rfl).differentiableAt two_ne_zero
  let Φ : Vec2 → Vec3 := fun y ↦ vec3 (x₀ y) (y 0) (y 1)
  let L : Vec2 →L[ℝ] Vec3 :=
    (fderiv ℝ x₀ y₀).smulRight (EuclideanSpace.single (0 : Fin 3) 1) +
      (coordCLM2' 0).smulRight (EuclideanSpace.single (1 : Fin 3) 1) +
      (coordCLM2' 1).smulRight (EuclideanSpace.single (2 : Fin 3) 1)
  have hΦ : HasFDerivAt Φ L y₀ := by
    refine (((hx₀.hasFDerivAt.smul_const _).add ((coordCLM2' 0).hasFDerivAt.smul_const _)).add
      ((coordCLM2' 1).hasFDerivAt.smul_const _)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)
    apply ext_vec3 <;> simp [Φ, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, coordCLM2']
  have hpb : DifferentiableAt ℝ (pullbackCyl g) x := hg.comp (g := g) x hmap
  have hzero : HasFDerivAt (pullbackCyl g ∘ Φ) (0 : Vec2 →L[ℝ] ℝ) y₀ :=
    (hasFDerivAt_const (𝕜 := ℝ) (E := Vec2) C y₀).congr_of_eventuallyEq
      (hlevel.mono fun _ h ↦ sub_eq_zero.mp h)
  have hfd_zero := (hpb.hasFDerivAt.comp y₀ hΦ).unique hzero
  have hk_eq : ∀ k : Fin 2, partialDeriv k x₀ y₀ * partialDeriv 0 (pullbackCyl g) x +
      (if k = 0 then partialDeriv 1 (pullbackCyl g) x else partialDeriv 2 (pullbackCyl g) x) =
        0 := fun k ↦ by
    have hv := congrArg (fun T : Vec2 →L[ℝ] ℝ ↦ T (EuclideanSpace.single k 1)) hfd_zero
    have hLk : L (EuclideanSpace.single k 1) =
        partialDeriv k x₀ y₀ • EuclideanSpace.single (0 : Fin 3) 1 +
          if k = 0 then EuclideanSpace.single (1 : Fin 3) 1
          else EuclideanSpace.single (2 : Fin 3) 1 := by
      fin_cases k <;> apply ext_vec3 <;>
        simp [L, partialDeriv_def, coordCLM2', EuclideanSpace.proj]
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at hv
    rw [hLk, map_add, map_smul, smul_eq_mul] at hv
    fin_cases k <;> simpa [partialDeriv_def] using hv
  obtain ⟨hp0, hp1, hp2⟩ := pullbackCyl_first_partials hρ_pos hg
  have hp0_ne : partialDeriv 0 (pullbackCyl g) x ≠ 0 := by
    rw [hp0]; simpa [q, show x 0 = x₀ y₀ from rfl] using hg0
  have hd0 : partialDeriv 0 x₀ y₀ =
      -partialDeriv 1 (pullbackCyl g) x * (partialDeriv 0 (pullbackCyl g) x)⁻¹ :=
    (eq_mul_inv_iff_mul_eq₀ hp0_ne).mpr (by have h := hk_eq 0; simp at h; linarith)
  have hd1 : partialDeriv 1 x₀ y₀ =
      -partialDeriv 2 (pullbackCyl g) x * (partialDeriv 0 (pullbackCyl g) x)⁻¹ :=
    (eq_mul_inv_iff_mul_eq₀ hp0_ne).mpr (by have h := hk_eq 1; simp at h; linarith)
  exact ⟨hd0, hd1,
    by rw [hd0, hp0, hp1]; dsimp [x, q],
    by rw [hd1, hp0, hp2]; dsimp [x, q]⟩

private lemma exists_axisymLevel_implicit_gen {g : Vec2 → ℝ} {q : Vec2} (hg : ContDiffAt ℝ 1 g q)
    (j k : Fin 2) (hjk : j ≠ k) (hk : partialDeriv k g q ≠ 0) :
    ∃ ψ : ℝ → ℝ, ψ (q j) = q k ∧ ContDiffAt ℝ 1 ψ (q j) ∧
      (∀ᶠ s in 𝓝 (q j),
        axisymLevelFun g (g q) (s • EuclideanSpace.single j 1 +
          ψ s • EuclideanSpace.single k 1) = 0) := by
  let pairCLM : (ℝ × ℝ) →L[ℝ] Vec2 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single j 1) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single k 1)
  have hq_u : pairCLM (q j, q k) = q := by
    apply ext_vec2 <;> fin_cases j <;> fin_cases k <;>
      first | exact (hjk rfl).elim | simp [pairCLM, PiLp.add_apply, PiLp.smul_apply,
        EuclideanSpace.single]
  have hF_cd : ContDiffAt ℝ 1 (g ∘ pairCLM) (q j, q k) :=
    (hq_u ▸ hg).comp (q j, q k) pairCLM.contDiff.contDiffAt
  have hdg : HasFDerivAt g (fderiv ℝ g q) (pairCLM (q j, q k)) := by
    rw [hq_u]; exact (hg.differentiableAt one_ne_zero).hasFDerivAt
  have hF_fd : HasFDerivAt (g ∘ pairCLM) ((fderiv ℝ g q).comp pairCLM) (q j, q k) :=
    hdg.comp (q j, q k) pairCLM.hasFDerivAt
  have hL : ∀ t : ℝ, (fderiv ℝ (g ∘ pairCLM) (q j, q k) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) t =
      t * partialDeriv k g q := fun t ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hF_fd.fderiv]
    have h0t : pairCLM (0, t) = t • EuclideanSpace.single k (1 : ℝ) := by
      simp [pairCLM]
    simp [h0t, partialDeriv_def]
  have hinv : (fderiv ℝ (g ∘ pairCLM) (q j, q k) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    ContinuousLinearMap.IsInvertible.of_inverse
      (g := (partialDeriv k g q)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (ContinuousLinearMap.ext fun t ↦ by simp [hL, mul_left_comm, inv_mul_cancel₀ hk])
      (ContinuousLinearMap.ext fun t ↦ by
        simp only [ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul, hL]
        rw [← mul_assoc, mul_comm _ t, mul_assoc, inv_mul_cancel₀ hk, mul_one])
  refine ⟨hF_cd.implicitFunction one_ne_zero hinv,
    hF_cd.implicitFunction_apply_self one_ne_zero hinv,
    hF_cd.contDiffAt_implicitFunction one_ne_zero hinv, ?_⟩
  filter_upwards [hF_cd.eventually_apply_implicitFunction one_ne_zero hinv] with s hs
  dsimp [Function.comp_def] at hs
  have hpair : pairCLM (s, hF_cd.implicitFunction one_ne_zero hinv s) =
      s • EuclideanSpace.single j 1 +
        hF_cd.implicitFunction one_ne_zero hinv s • EuclideanSpace.single k 1 := by rfl
  rw [axisymLevelFun_apply, ← hpair, hs, hq_u, sub_self]

/-- Local Implicit Function Theorem existence for $g(x_0, \rho) = g(\breve{q})$ solved as
$x_0 = x_0(\rho)$ near $\breve{q} = (\breve{x}_0, \breve{\rho})$ whenever $g$ is $C^1$ at
$\breve{q}$ and $\partial_{x_0} g(\breve{q}) \ne 0$. -/
theorem exists_axisymLevel_implicit_x0 {g : Vec2 → ℝ} {q : Vec2} (hg : ContDiffAt ℝ 1 g q)
    (hg0 : partialDeriv 0 g q ≠ 0) :
    ∃ x₀ : ℝ → ℝ, x₀ (q 1) = q 0 ∧ ContDiffAt ℝ 1 x₀ (q 1) ∧
      (∀ᶠ rho in 𝓝 (q 1), axisymLevelFun g (g q) (vec2 (x₀ rho) rho) = 0) ∧
      HasDerivAt x₀ (-partialDeriv 1 g q * (partialDeriv 0 g q)⁻¹) (q 1) := by
  obtain ⟨x₀, hx₀_self, hx₀_cd, hlevel⟩ :=
    exists_axisymLevel_implicit_gen hg 1 0 (by decide) hg0
  have hlev' : ∀ᶠ rho in 𝓝 (q 1), axisymLevelFun g (g q) (vec2 (x₀ rho) rho) = 0 :=
    hlevel.mono fun rho hrho ↦ by
      rwa [show vec2 (x₀ rho) rho = rho • EuclideanSpace.single (1 : Fin 2) 1 +
        x₀ rho • EuclideanSpace.single (0 : Fin 2) 1 from by
        apply ext_vec2 <;> simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]]
  have hq_eq : vec2 (x₀ (q 1)) (q 1) = q := by rw [hx₀_self]; apply ext_vec2 <;> rfl
  have hd := (axisymLevel_implicit_deriv_x0 hlev' (hx₀_cd.differentiableAt one_ne_zero)
    (hq_eq ▸ hg.differentiableAt one_ne_zero) (hq_eq ▸ hg0)).1
  exact ⟨x₀, hx₀_self, hx₀_cd, hlev', hq_eq ▸ hd⟩

/-- Local Implicit Function Theorem existence for $g(x_0, \rho) = g(\breve{q})$ solved as
$\rho = \rho(x_0)$ near $\breve{q} = (\breve{x}_0, \breve{\rho})$ whenever $g$ is $C^1$ at
$\breve{q}$ and $\partial_\rho g(\breve{q}) \ne 0$. -/
theorem exists_axisymLevel_implicit_rho {g : Vec2 → ℝ} {q : Vec2} (hg : ContDiffAt ℝ 1 g q)
    (hg1 : partialDeriv 1 g q ≠ 0) :
    ∃ rho : ℝ → ℝ, rho (q 0) = q 1 ∧ ContDiffAt ℝ 1 rho (q 0) ∧
      (∀ᶠ x₀ in 𝓝 (q 0), axisymLevelFun g (g q) (vec2 x₀ (rho x₀)) = 0) ∧
      HasDerivAt rho (-partialDeriv 0 g q * (partialDeriv 1 g q)⁻¹) (q 0) := by
  obtain ⟨rho, hrho_self, hrho_cd, hlevel⟩ :=
    exists_axisymLevel_implicit_gen hg 0 1 (by decide) hg1
  have hlev' : ∀ᶠ x₀ in 𝓝 (q 0), axisymLevelFun g (g q) (vec2 x₀ (rho x₀)) = 0 :=
    hlevel.mono fun x₀ hx₀ ↦ by
      rwa [show vec2 x₀ (rho x₀) = x₀ • EuclideanSpace.single (0 : Fin 2) 1 +
        rho x₀ • EuclideanSpace.single (1 : Fin 2) 1 from by
        apply ext_vec2 <;> simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]]
  have hq_eq : vec2 (q 0) (rho (q 0)) = q := by rw [hrho_self]; apply ext_vec2 <;> rfl
  have hd := (axisymLevel_implicit_deriv_rho hlev' (hrho_cd.differentiableAt one_ne_zero)
    (hq_eq ▸ hg.differentiableAt one_ne_zero) (hq_eq ▸ hg1)).1
  exact ⟨rho, hrho_self, hrho_cd, hlev', hq_eq ▸ hd⟩

/-! ### First Special Class: Hyperbolic–Bessel Separated Modes (lines 1106–1119) -/

/-- Separated $x_0$-mode $\Xi_{\breve{\beta}}(x_0) = b_1 \cosh(\breve{\beta} x_0) +
b_2 \sinh(\breve{\beta} x_0)$ for the elliptic EPD equation. -/
@[expose] def epdModeX0 (beta b₁ b₂ x₀ : ℝ) : ℝ :=
  b₁ * Real.cosh (beta * x₀) + b₂ * Real.sinh (beta * x₀)

/-- Unfolding lemma for `epdModeX0`. -/
theorem epdModeX0_def (beta b₁ b₂ x₀ : ℝ) :
    epdModeX0 beta b₁ b₂ x₀ = b₁ * Real.cosh (beta * x₀) + b₂ * Real.sinh (beta * x₀) := by rfl

/-- Separated $\rho$-mode
$\Upsilon_{\breve{\beta}}(\rho) = \mathrm{Re}\!\left(\rho^{\alpha/2} \left(a_1 J_{\alpha/2}
(\breve{\beta}\rho) + a_2 Y_{\alpha/2}(\breve{\beta}\rho)\right)\right)$. -/
@[expose] def epdModeRho (α beta a₁ a₂ rho : ℝ) : ℝ :=
  (besselPowerModeℂ (α - 1) (beta : ℂ) (a₁ : ℂ) (a₂ : ℂ) rho).re

/-- Unfolding lemma for `epdModeRho`. -/
theorem epdModeRho_def (α beta a₁ a₂ rho : ℝ) :
    epdModeRho α beta a₁ a₂ rho =
      (besselPowerModeℂ (α - 1) (beta : ℂ) (a₁ : ℂ) (a₂ : ℂ) rho).re := by rfl

/-- Separated Bessel–hyperbolic mode $g(x_0, \rho) = \Xi_{\breve{\beta}}(x_0)\,
\Upsilon_{\breve{\beta}}(\rho)$ solving the elliptic EPD equation on $\{\rho > 0\}$ when
$\breve{\beta} > 0$. -/
@[expose] def epdMode (α beta b₁ b₂ a₁ a₂ : ℝ) (q : Vec2) : ℝ :=
  epdModeX0 beta b₁ b₂ (q 0) * epdModeRho α beta a₁ a₂ (q 1)

/-- Unfolding lemma for `epdMode`. -/
theorem epdMode_def (α beta b₁ b₂ a₁ a₂ : ℝ) (q : Vec2) :
    epdMode α beta b₁ b₂ a₁ a₂ q =
      epdModeX0 beta b₁ b₂ (q 0) * epdModeRho α beta a₁ a₂ (q 1) := by rfl

/-- Smoothness and 1D ODEs for `epdModeX0` and `epdModeRho`:
$\Xi''(x_0) - \breve{\beta}^2 \Xi(x_0) = 0$ and
$\rho \Upsilon''(\rho) - (\alpha - 1) \Upsilon'(\rho) + \breve{\beta}^2 \rho \Upsilon(\rho) = 0$.
-/
theorem epdMode_1d_smooth_and_ode (α beta b₁ b₂ a₁ a₂ x₀ : ℝ) {rho : ℝ}
    (hbeta : 0 < beta) (hrho : 0 < rho) :
    (ContDiff ℝ ⊤ (epdModeX0 beta b₁ b₂) ∧
        deriv (deriv (epdModeX0 beta b₁ b₂)) x₀ - beta ^ 2 * epdModeX0 beta b₁ b₂ x₀ = 0) ∧
      (ContDiffAt ℝ 2 (epdModeRho α beta a₁ a₂) rho ∧
        rho * deriv (deriv (epdModeRho α beta a₁ a₂)) rho -
            (α - 1) * deriv (epdModeRho α beta a₁ a₂) rho +
            beta ^ 2 * rho * epdModeRho α beta a₁ a₂ rho = 0) := by
  refine ⟨?_, ?_⟩
  · have hcd : ContDiff ℝ ⊤ (epdModeX0 beta b₁ b₂) :=
      (contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))).add
        (contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)))
    have hd1 : ∀ s : ℝ, HasDerivAt (epdModeX0 beta b₁ b₂)
        (b₁ * beta * Real.sinh (beta * s) + b₂ * beta * Real.cosh (beta * s)) s := fun s ↦ by
      have h1 := ((Real.hasDerivAt_cosh (beta * s)).comp s
        ((hasDerivAt_id' s).const_mul beta)).const_mul b₁
      have h2 := ((Real.hasDerivAt_sinh (beta * s)).comp s
        ((hasDerivAt_id' s).const_mul beta)).const_mul b₂
      exact (h1.add h2).congr_deriv (by ring)
    have hfun : deriv (epdModeX0 beta b₁ b₂) =
        fun s : ℝ ↦ b₁ * beta * Real.sinh (beta * s) + b₂ * beta * Real.cosh (beta * s) :=
      funext fun s ↦ (hd1 s).deriv
    have hd2 : HasDerivAt (deriv (epdModeX0 beta b₁ b₂))
        (beta ^ 2 * epdModeX0 beta b₁ b₂ x₀) x₀ := by
      rw [hfun]
      have h1 := ((Real.hasDerivAt_sinh (beta * x₀)).comp x₀
        ((hasDerivAt_id' x₀).const_mul beta)).const_mul (b₁ * beta)
      have h2 := ((Real.hasDerivAt_cosh (beta * x₀)).comp x₀
        ((hasDerivAt_id' x₀).const_mul beta)).const_mul (b₂ * beta)
      exact (h1.add h2).congr_deriv (by dsimp [epdModeX0]; ring)
    exact ⟨hcd, by rw [hd2.deriv]; ring⟩
  · have h1 := bihypModeX1_smooth_and_ode (α - 1) beta a₁ a₂ hbeta hrho
    refine ⟨h1.1, ?_⟩
    have h0 := congr_arg (rho * ·) h1.2
    rw [mul_zero] at h0
    change rho * deriv (deriv (bihypModeX1 (α - 1) beta a₁ a₂)) rho -
        (α - 1) * deriv (bihypModeX1 (α - 1) beta a₁ a₂) rho +
        beta ^ 2 * rho * bihypModeX1 (α - 1) beta a₁ a₂ rho = 0
    rw [← h0]; field_simp [hrho.ne']

private lemma partialDeriv_comp_coord2 {f : ℝ → ℝ} (i : Fin 2) {q : Vec2}
    (hf : DifferentiableAt ℝ f (q i)) :
    partialDeriv i (fun y : Vec2 ↦ f (y i)) q = deriv f (q i) ∧
      ∀ j : Fin 2, j ≠ i → partialDeriv j (fun y : Vec2 ↦ f (y i)) q = 0 := by
  refine ⟨?_, fun j hj ↦ ?_⟩
  · have h := partialDeriv_comp_real i hf (coordCLM2' i).differentiableAt
    have hcomp : partialDeriv i (fun y : Vec2 ↦ f (y i)) q =
        deriv f ((coordCLM2' i) q) * partialDeriv i (coordCLM2' i) q := h
    rw [hcomp]
    change deriv f (q i) * partialDeriv i (fun y : Vec2 ↦ y i) q = deriv f (q i)
    rw [partialDeriv_coord_same, mul_one]
  · have h := partialDeriv_comp_real j hf (coordCLM2' i).differentiableAt
    have hcomp : partialDeriv j (fun y : Vec2 ↦ f (y i)) q =
        deriv f ((coordCLM2' i) q) * partialDeriv j (coordCLM2' i) q := h
    rw [hcomp]
    change deriv f (q i) * partialDeriv j (fun y : Vec2 ↦ y i) q = 0
    rw [partialDeriv_coord_ne hj.symm, mul_zero]

private lemma isEllipticEPDOn_sep {α muSq : ℝ} {f₀ f₁ : ℝ → ℝ} {D : Set Vec2}
    (hD_pos : ∀ q ∈ D, 0 < q 1)
    (hf₀_cd : ∀ x₀ : ℝ, ContDiffAt ℝ 2 f₀ x₀)
    (hf₀_ode : ∀ x₀ : ℝ, deriv (deriv f₀) x₀ + muSq * f₀ x₀ = 0)
    (hf₁_cd : ∀ rho : ℝ, 0 < rho → ContDiffAt ℝ 2 f₁ rho)
    (hf₁_ode : ∀ rho : ℝ, 0 < rho →
      rho * deriv (deriv f₁) rho - (α - 1) * deriv f₁ rho - muSq * rho * f₁ rho = 0) :
    ContDiffOn ℝ 2 (fun q : Vec2 ↦ f₀ (q 0) * f₁ (q 1)) D ∧
      IsEllipticEPDOn α (fun q : Vec2 ↦ f₀ (q 0) * f₁ (q 1)) D := by
  have hpoint : ∀ q ∈ D, ContDiffAt ℝ 2 (fun y : Vec2 ↦ f₀ (y 0) * f₁ (y 1)) q ∧
      (q 1 * (partialDeriv 0 (partialDeriv 0 (fun y : Vec2 ↦ f₀ (y 0) * f₁ (y 1))) q +
          partialDeriv 1 (partialDeriv 1 (fun y : Vec2 ↦ f₀ (y 0) * f₁ (y 1))) q) -
        (α - 1) * partialDeriv 1 (fun y : Vec2 ↦ f₀ (y 0) * f₁ (y 1)) q = 0) := by
    intro q hq
    have hq1_pos : 0 < q 1 := hD_pos q hq
    have hf0 := hf₀_cd (q 0)
    have hf1 := hf₁_cd (q 1) hq1_pos
    have h0_at : ContDiffAt ℝ 2 (fun y : Vec2 ↦ f₀ (y 0)) q :=
      hf0.comp q (coordCLM2' 0).contDiff.contDiffAt
    have h1_at : ContDiffAt ℝ 2 (fun y : Vec2 ↦ f₁ (y 1)) q :=
      hf1.comp q (coordCLM2' 1).contDiff.contDiffAt
    have hf0_ev : ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ f₀ (y 0) :=
      Filter.Eventually.of_forall fun y ↦ (hf₀_cd (y 0)).differentiableAt two_ne_zero
    have hf1_ev : ∀ᶠ y in 𝓝 q, DifferentiableAt ℝ f₁ (y 1) :=
      (coordCLM2' 1).continuous.continuousAt.preimage_mem_nhds
        ((hf1.eventually (by norm_num)).mono fun _ hs ↦ hs.differentiableAt two_ne_zero)
    have hp0_ev : partialDeriv 0 (fun y : Vec2 ↦ f₀ (y 0) * f₁ (y 1)) =ᶠ[𝓝 q]
        fun y ↦ deriv f₀ (y 0) * f₁ (y 1) := by
      filter_upwards [hf0_ev, hf1_ev] with y hy0 hy1
      have d0 : DifferentiableAt ℝ (fun z : Vec2 ↦ f₀ (z 0)) y :=
        hy0.comp y (coordCLM2' 0).differentiableAt
      have d1 : DifferentiableAt ℝ (fun z : Vec2 ↦ f₁ (z 1)) y :=
        hy1.comp y (coordCLM2' 1).differentiableAt
      rw [partialDeriv_mul 0 d0 d1,
        (partialDeriv_comp_coord2 0 hy0).1, (partialDeriv_comp_coord2 1 hy1).2 0 (by decide)]
      ring
    have hp1_ev : partialDeriv 1 (fun y : Vec2 ↦ f₀ (y 0) * f₁ (y 1)) =ᶠ[𝓝 q]
        fun y ↦ f₀ (y 0) * deriv f₁ (y 1) := by
      filter_upwards [hf0_ev, hf1_ev] with y hy0 hy1
      have d0 : DifferentiableAt ℝ (fun z : Vec2 ↦ f₀ (z 0)) y :=
        hy0.comp y (coordCLM2' 0).differentiableAt
      have d1 : DifferentiableAt ℝ (fun z : Vec2 ↦ f₁ (z 1)) y :=
        hy1.comp y (coordCLM2' 1).differentiableAt
      rw [partialDeriv_mul 1 d0 d1,
        (partialDeriv_comp_coord2 0 hy0).2 1 (by decide), (partialDeriv_comp_coord2 1 hy1).1]
      ring
    have hd0_da : DifferentiableAt ℝ (deriv f₀) (q 0) :=
      ((hf0.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const 1)
    have hd1_da : DifferentiableAt ℝ (deriv f₁) (q 1) :=
      ((hf1.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const 1)
    have hp00 : partialDeriv 0 (partialDeriv 0 (fun y : Vec2 ↦ f₀ (y 0) * f₁ (y 1))) q =
        deriv (deriv f₀) (q 0) * f₁ (q 1) := by
      have dc0 : DifferentiableAt ℝ (fun z : Vec2 ↦ z 0) q := (coordCLM2' 0).differentiableAt
      have dd0 : DifferentiableAt ℝ (fun z : Vec2 ↦ deriv f₀ (z 0)) q :=
        (hd0_da.hasFDerivAt.comp (g := deriv f₀) q dc0.hasFDerivAt).differentiableAt
      rw [partialDeriv_congr_nhds 0 hp0_ev,
        partialDeriv_mul 0 dd0 (h1_at.differentiableAt two_ne_zero),
        (partialDeriv_comp_coord2 0 hd0_da).1,
        (partialDeriv_comp_coord2 1 (hf1.differentiableAt two_ne_zero)).2 0 (by decide)]; ring
    have hp11 : partialDeriv 1 (partialDeriv 1 (fun y : Vec2 ↦ f₀ (y 0) * f₁ (y 1))) q =
        f₀ (q 0) * deriv (deriv f₁) (q 1) := by
      have dc1 : DifferentiableAt ℝ (fun z : Vec2 ↦ z 1) q := (coordCLM2' 1).differentiableAt
      have dd1 : DifferentiableAt ℝ (fun z : Vec2 ↦ deriv f₁ (z 1)) q :=
        (hd1_da.hasFDerivAt.comp (g := deriv f₁) q dc1.hasFDerivAt).differentiableAt
      rw [partialDeriv_congr_nhds 1 hp1_ev,
        partialDeriv_mul 1 (h0_at.differentiableAt two_ne_zero) dd1,
        (partialDeriv_comp_coord2 0 (hf0.differentiableAt two_ne_zero)).2 1 (by decide),
        (partialDeriv_comp_coord2 1 hd1_da).1]; ring
    refine ⟨h0_at.mul h1_at, ?_⟩
    rw [hp00, hp11, hp1_ev.self_of_nhds]
    linear_combination (q 1 * f₁ (q 1)) * hf₀_ode (q 0) + f₀ (q 0) * hf₁_ode (q 1) hq1_pos
  exact ⟨fun q hq ↦ (hpoint q hq).1.contDiffWithinAt, fun q hq ↦ (hpoint q hq).2⟩

/-- Every separated mode `epdMode α beta b₁ b₂ a₁ a₂` with $\breve{\beta} > 0$ is $C^2$ and solves
the elliptic EPD equation on any set $D \subset \{\rho > 0\}$. -/
theorem isEllipticEPDOn_epdMode {α beta b₁ b₂ a₁ a₂ : ℝ} (hbeta : 0 < beta) {D : Set Vec2}
    (hD_pos : ∀ q ∈ D, 0 < q 1) :
    ContDiffOn ℝ 2 (epdMode α beta b₁ b₂ a₁ a₂) D ∧
      IsEllipticEPDOn α (epdMode α beta b₁ b₂ a₁ a₂) D :=
  isEllipticEPDOn_sep (muSq := -(beta ^ 2)) hD_pos
    (fun x₀ ↦ ((epdMode_1d_smooth_and_ode α beta b₁ b₂ a₁ a₂ x₀ hbeta one_pos).1.1.contDiffAt).of_le
      (by simp))
    (fun x₀ ↦ by
      linarith [(epdMode_1d_smooth_and_ode α beta b₁ b₂ a₁ a₂ x₀ hbeta one_pos).1.2])
    (fun _ hrho ↦ (epdMode_1d_smooth_and_ode α beta b₁ b₂ a₁ a₂ 0 hbeta hrho).2.1)
    (fun _ hrho ↦ by
      linarith [(epdMode_1d_smooth_and_ode α beta b₁ b₂ a₁ a₂ 0 hbeta hrho).2.2])

private lemma sq_radial_ode_zero {rho : ℝ} (hrho : 0 < rho) :
    let f : ℝ → ℝ := fun s ↦ s ^ 2
    rho * deriv (deriv f) rho - (2 - 1) * deriv f rho = 0 ∧ f rho ≠ 0 := by
  intro f
  have hd1 : deriv f = fun s : ℝ ↦ 2 * s := funext fun s ↦
    ((hasDerivAt_pow 2 s).congr_deriv (by simp [mul_comm])).deriv
  have hd2 : deriv (deriv f) rho = 2 := by
    rw [hd1]; exact (((hasDerivAt_id' rho).const_mul 2).congr_deriv (mul_one 2)).deriv
  exact ⟨by rw [hd2, hd1]; dsimp only [f]; ring, pow_ne_zero 2 hrho.ne'⟩

/-- Witness that at $\breve{\beta} = 0$ and $\alpha = 2 > 0$, the regular $J$-branch
`epdModeRho 2 0 a₁ 0` vanishes identically (since $J_1(0) = 0$ while $Y_1$ is singular at $0$),
whereas $\rho \mapsto \rho^2$ solves the $\breve{\beta} = 0$ radial ODE
$\rho \Upsilon''(\rho) - (\alpha - 1) \Upsilon'(\rho) = 0$ and is nonzero for $\rho > 0$. -/
theorem epdModeRho_zero_beta_vanishes :
    (∀ a₁ rho : ℝ, epdModeRho 2 0 a₁ 0 rho = 0) ∧
      ((0 : ℝ) < 2 ∧ ∀ rho : ℝ, 0 < rho →
        let f : ℝ → ℝ := fun s ↦ s ^ 2
        rho * deriv (deriv f) rho - (2 - 1) * deriv f rho + 0 ^ 2 * rho * f rho = 0 ∧
          f rho ≠ 0) := by
  refine ⟨fun a₁ rho ↦ ?_, by norm_num, fun rho hrho ↦ ?_⟩
  · have hJ : Complex.besselJ 1 0 = 0 := by rw [Complex.besselJ_def]; simp
    rw [epdModeRho_def, besselPowerModeℂ_def]; simp [hJ]
  · obtain ⟨hode, hne⟩ := sq_radial_ode_zero hrho
    exact ⟨by dsimp only; linarith, hne⟩

private lemma cpow_neg_half_eq_I_mul :
    ((-1 : ℂ) / 2) ^ (1 / 2 : ℂ) = Complex.I * ((1 / 2 : ℂ) ^ (1 / 2 : ℂ)) := by
  rw [show ((-1 : ℂ) / 2) = ((-1 / 2 : ℝ) : ℂ) by norm_num,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by norm_num)),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by norm_num))]
  have hlog : Complex.log ((-1 / 2 : ℝ) : ℂ) =
      Complex.log ((1 / 2 : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re]
    · rw [Complex.log_im, Complex.add_im, Complex.log_im, Complex.mul_im,
        Complex.arg_ofReal_of_neg (by norm_num), Complex.arg_ofReal_of_nonneg (by norm_num)]
      simp
  have hexp_pi : Complex.exp ((Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
        by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [hlog, add_mul, Complex.exp_add, hexp_pi, mul_comm]

/-- Witness that for $\breve{\beta} = -1 < 0$ (e.g., $\alpha = 1$, $\rho = 1$), the complex
separated Bessel mode `besselPowerModeℂ (1 - 1) (-1 : ℂ) 1 0 1` has strictly nonzero imaginary
part (lying on the negative-real branch cut of $z^{1/2}$), so requiring $\breve{\beta} > 0$
(or taking $\mathrm{Re}$) is necessary for real separated modes. -/
theorem epdMode_neg_beta_not_real_witness :
    (0 : ℝ) < 1 ∧ (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧
      (besselPowerModeℂ (1 - 1) ((-1 : ℝ) : ℂ) 1 0 1).im ≠ 0 := by
  refine ⟨one_pos, by norm_num, one_pos, ?_⟩
  have hval : besselPowerModeℂ (1 - 1) ((-1 : ℝ) : ℂ) 1 0 1 = Complex.besselJ (1 / 2 : ℂ) (-1) := by
    rw [besselPowerModeℂ_def]; simp
  have hJ_neg : Complex.besselJ (1 / 2 : ℂ) (-1) = Complex.I * (Real.besselJ (1 / 2) 1 : ℂ) := by
    have hJ1 : (Real.besselJ (1 / 2) 1 : ℂ) = Complex.besselJ (1 / 2 : ℂ) 1 := by
      simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
        Real.ofReal_besselJ_of_pos (1 / 2) one_pos
    rw [hJ1]
    simp only [Complex.besselJ_def]
    rw [cpow_neg_half_eq_I_mul, mul_assoc,
      show -((-1 : ℂ) / 2) ^ 2 = -((1 : ℂ) / 2) ^ 2 by norm_num]
  rw [hval, hJ_neg, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Real.besselJ_one_half one_pos]
  simp only [zero_mul, one_mul, zero_add]
  exact (mul_pos (Real.sqrt_pos.mpr (by positivity))
    (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi]))).ne'

/-! ### Second Special Class: Proposition 4 (`Bryukhov-arXiv-15Sep26-3D.tex`, lines 1121–1164) -/

/-- Separated $x_0$-mode $\Xi_{\breve{\gamma}}(x_0) = b_1 \cos(\breve{\gamma} x_0) +
b_2 \sin(\breve{\gamma} x_0)$ for Proposition 4. -/
def epdModModeX0 (gamma b₁ b₂ x₀ : ℝ) : ℝ := b₁ * Real.cos (gamma * x₀) + b₂ * Real.sin (gamma * x₀)

/-- Unfolding lemma for `epdModModeX0`. -/
@[simp, grind =]
theorem epdModModeX0_def (gamma b₁ b₂ x₀ : ℝ) :
    epdModModeX0 gamma b₁ b₂ x₀ = b₁ * Real.cos (gamma * x₀) + b₂ * Real.sin (gamma * x₀) := by rfl

/-- Separated $\rho$-mode $\Upsilon_{\breve{\gamma}}(\rho) = \rho^{\alpha/2} \left(a_1
I_{\alpha/2}(\breve{\gamma}\rho) + a_2 K_{\alpha/2}(\breve{\gamma}\rho)\right)$ via real
modified Bessel functions of the first and second kinds. -/
def epdModModeRho (α gamma a₁ a₂ rho : ℝ) : ℝ :=
  rho ^ (α / 2) * (a₁ * Real.besselI (α / 2) (gamma * rho) +
    a₂ * Real.besselK (α / 2) (gamma * rho))

/-- Unfolding lemma for `epdModModeRho`. -/
theorem epdModModeRho_def (α gamma a₁ a₂ rho : ℝ) :
    epdModModeRho α gamma a₁ a₂ rho =
      rho ^ (α / 2) * (a₁ * Real.besselI (α / 2) (gamma * rho) +
        a₂ * Real.besselK (α / 2) (gamma * rho)) := by rfl

/-- Separated trigonometric–modified-Bessel mode $g(x_0, \rho) = \Xi_{\breve{\gamma}}(x_0)\,
\Upsilon_{\breve{\gamma}}(\rho)$ solving the elliptic EPD equation on $\{\rho > 0\}$ when
$\breve{\gamma} > 0$ (Proposition 4). -/
def epdModMode (α gamma b₁ b₂ a₁ a₂ : ℝ) (q : Vec2) : ℝ :=
  epdModModeX0 gamma b₁ b₂ (q 0) * epdModModeRho α gamma a₁ a₂ (q 1)

/-- Unfolding lemma for `epdModMode`. -/
@[simp, grind =]
theorem epdModMode_def (α gamma b₁ b₂ a₁ a₂ : ℝ) (q : Vec2) :
    epdModMode α gamma b₁ b₂ a₁ a₂ q =
      epdModModeX0 gamma b₁ b₂ (q 0) * epdModModeRho α gamma a₁ a₂ (q 1) := by rfl

/-- Finite superposition of separated trigonometric–modified-Bessel EPD modes over `S : Finset ι`.
-/
def epdModModeSum {ι : Type*} (α : ℝ) (gamma b₁ b₂ a₁ a₂ : ι → ℝ) (S : Finset ι)
    (q : Vec2) : ℝ :=
  ∑ k ∈ S, epdModMode α (gamma k) (b₁ k) (b₂ k) (a₁ k) (a₂ k) q

/-- Unfolding lemma for `epdModModeSum`. -/
@[simp, grind =]
theorem epdModModeSum_def {ι : Type*} (α : ℝ) (gamma b₁ b₂ a₁ a₂ : ι → ℝ) (S : Finset ι)
    (q : Vec2) :
    epdModModeSum α gamma b₁ b₂ a₁ a₂ S q =
      ∑ k ∈ S, epdModMode α (gamma k) (b₁ k) (b₂ k) (a₁ k) (a₂ k) q := by rfl

private lemma contDiffAt_besselI_of_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ 2 (Real.besselI ν) x := by
  have heq : Real.besselI ν = fun t : ℝ ↦
      Complex.reCLM (Complex.besselI (ν : ℂ) (Complex.ofRealCLM t)) :=
    funext fun t ↦ (Complex.besselI_ofReal_re ν t).symm
  rw [heq]
  have ha : ContDiffAt ℂ 2 (Complex.besselI (ν : ℂ)) (x : ℂ) :=
    (Complex.analyticOnNhd_besselI (ν : ℂ) (x : ℂ) (Complex.ofReal_mem_slitPlane.mpr hx)).contDiffAt
  exact Complex.reCLM.contDiff.contDiffAt.comp x
    ((ha.restrict_scalars ℝ).comp x Complex.ofRealCLM.contDiff.contDiffAt)

private lemma modifiedBessel_comb_ode (ν a₁ a₂ : ℝ) {z : ℝ} (hz : 0 < z) :
    let F : ℝ → ℝ := fun w ↦ a₁ * Real.besselI ν w + a₂ * Real.besselK ν w
    ContDiffAt ℝ 2 F z ∧
      z ^ 2 * deriv (deriv F) z + z * deriv F z - (z ^ 2 + ν ^ 2) * F z = 0 := by
  intro F
  have hcd : ∀ {w : ℝ}, 0 < w → ContDiffAt ℝ 2 (Real.besselI ν) w ∧
      ContDiffAt ℝ 2 (Real.besselK ν) w := fun {w} hw ↦ ⟨contDiffAt_besselI_of_pos ν hw,
    ((Real.contDiffOn_besselK_Ioi ν).contDiffAt (isOpen_Ioi.mem_nhds hw)).of_le (by simp)⟩
  obtain ⟨hI_cd, hK_cd⟩ := hcd hz
  have hd1 : ∀ {w : ℝ}, 0 < w → HasDerivAt F
      (a₁ * deriv (Real.besselI ν) w + a₂ * deriv (Real.besselK ν) w) w := fun {w} hw ↦
    (((hcd hw).1.differentiableAt two_ne_zero).hasDerivAt.const_mul a₁).add
      (((hcd hw).2.differentiableAt two_ne_zero).hasDerivAt.const_mul a₂)
  have hev : deriv F =ᶠ[𝓝 z]
      fun w ↦ a₁ * deriv (Real.besselI ν) w + a₂ * deriv (Real.besselK ν) w := by
    filter_upwards [isOpen_Ioi.mem_nhds hz] with w hw using (hd1 hw).deriv
  have hI2 : HasDerivAt (deriv (Real.besselI ν)) (deriv (deriv (Real.besselI ν)) z) z :=
    (((hI_cd.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const 1)).hasDerivAt
  have hK2 : HasDerivAt (deriv (Real.besselK ν)) (deriv (deriv (Real.besselK ν)) z) z :=
    (((hK_cd.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const 1)).hasDerivAt
  have hF2 := ((hI2.const_mul a₁).add (hK2.const_mul a₂)).congr_of_eventuallyEq hev
  refine ⟨(contDiffAt_const.mul hI_cd).add (contDiffAt_const.mul hK_cd), ?_⟩
  rw [hF2.deriv, (hd1 hz).deriv]
  dsimp only [F]
  linear_combination a₁ * Real.sq_mul_deriv_deriv_besselI_sub ν hz.ne' +
    a₂ * Real.sq_mul_deriv_deriv_besselK_sub ν hz

/-- Smoothness and 1D ODEs for `epdModModeX0` and `epdModModeRho` (Proposition 4,
`Bryukhov-arXiv-15Sep26-3D.tex`, system `eq-sep-x_2-x_0-hyper-cyl`, lines 1142–1148):
$\Xi''(x_0) + \breve{\gamma}^2 \Xi(x_0) = 0$ and
$\rho \Upsilon''(\rho) - (\alpha - 1) \Upsilon'(\rho) - \breve{\gamma}^2 \rho \Upsilon(\rho) = 0$.
-/
theorem epdModMode_1d_smooth_and_ode (α gamma b₁ b₂ a₁ a₂ x₀ : ℝ) {rho : ℝ}
    (hgamma : 0 < gamma) (hrho : 0 < rho) :
    (ContDiff ℝ ⊤ (epdModModeX0 gamma b₁ b₂) ∧
        deriv (deriv (epdModModeX0 gamma b₁ b₂)) x₀ +
          gamma ^ 2 * epdModModeX0 gamma b₁ b₂ x₀ = 0) ∧
      (ContDiffAt ℝ 2 (epdModModeRho α gamma a₁ a₂) rho ∧
        rho * deriv (deriv (epdModModeRho α gamma a₁ a₂)) rho -
            (α - 1) * deriv (epdModModeRho α gamma a₁ a₂) rho -
            gamma ^ 2 * rho * epdModModeRho α gamma a₁ a₂ rho = 0) := by
  refine ⟨bihypModeX0_smooth_and_ode gamma b₁ b₂ x₀, ?_⟩
  let ν : ℝ := α / 2
  let F : ℝ → ℝ := fun z ↦ a₁ * Real.besselI ν z + a₂ * Real.besselK ν z
  have hF := fun {z : ℝ} (hz : 0 < z) ↦ modifiedBessel_comb_ode ν a₁ a₂ hz
  have hz0 : 0 < gamma * rho := mul_pos hgamma hrho
  have hcd : ContDiffAt ℝ 2 (epdModModeRho α gamma a₁ a₂) rho := by
    change ContDiffAt ℝ 2 (fun s : ℝ ↦ s ^ ν * F (gamma * s)) rho
    exact (Real.contDiffAt_rpow_const_of_ne hrho.ne').mul
      ((hF hz0).1.comp rho (contDiff_const.mul contDiff_id).contDiffAt)
  have hg_d : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ gamma * t) gamma s := fun s ↦
    ((hasDerivAt_id' s).const_mul gamma).congr_deriv (mul_one gamma)
  have hFg1 : ∀ {s : ℝ}, 0 < s →
      HasDerivAt (fun t : ℝ ↦ F (gamma * t)) (gamma * deriv F (gamma * s)) s := fun {s} hs ↦
    ((((hF (mul_pos hgamma hs)).1.differentiableAt two_ne_zero).hasDerivAt).comp s
      (hg_d s)).congr_deriv (by ring)
  have hFg2 : HasDerivAt (fun t : ℝ ↦ gamma * deriv F (gamma * t))
      (gamma ^ 2 * deriv (deriv F) (gamma * rho)) rho := by
    have hF' := ((((hF hz0).1.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const 1)).hasDerivAt
    refine ((hF'.comp rho (hg_d rho)).const_mul gamma).congr_deriv ?_
    change gamma * (deriv (deriv F) (gamma * rho) * gamma) =
      gamma ^ 2 * deriv (deriv F) (gamma * rho)
    ring
  have hd1 : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (epdModModeRho α gamma a₁ a₂)
      (ν * s ^ (ν - 1) * F (gamma * s) + s ^ ν * (gamma * deriv F (gamma * s))) s :=
    fun s (hs : 0 < s) ↦ (Real.hasDerivAt_rpow_const (p := ν) (Or.inl hs.ne')).mul (hFg1 hs)
  have hev1 : deriv (epdModModeRho α gamma a₁ a₂) =ᶠ[𝓝 rho] fun s : ℝ ↦
      ν * s ^ (ν - 1) * F (gamma * s) + s ^ ν * (gamma * deriv F (gamma * s)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hrho] with s hs using (hd1 s hs).deriv
  have hp1_d := ((Real.hasDerivAt_rpow_const (p := ν - 1) (Or.inl hrho.ne')).const_mul
    ν).congr_deriv (show ν * ((ν - 1) * rho ^ (ν - 1 - 1)) =
      ν * ((ν - 1) * rho ^ (ν - 2)) by ring_nf)
  have hd2 := ((hp1_d.mul (hFg1 hrho)).add
    ((Real.hasDerivAt_rpow_const (p := ν) (Or.inl hrho.ne')).mul hFg2)).congr_of_eventuallyEq hev1
  refine ⟨hcd, ?_⟩
  rw [hd2.deriv, (hd1 rho hrho).deriv]
  have hp1 : rho ^ (ν - 1) = rho ^ (ν - 2) * rho := by
    rw [show ν - 1 = (ν - 2) + 1 by ring, Real.rpow_add hrho, Real.rpow_one]
  have hp0 : rho ^ ν = rho ^ (ν - 2) * rho ^ 2 := by
    conv_lhs => rw [show ν = (ν - 2) + ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_add hrho,
      Real.rpow_natCast]
  have hs0 := congr_arg (rho ^ (ν - 2) * rho * ·) (hF hz0).2
  dsimp only [F] at hs0
  rw [mul_zero] at hs0
  change rho * (ν * ((ν - 1) * rho ^ (ν - 2)) * F (gamma * rho) +
      ν * rho ^ (ν - 1) * (gamma * deriv F (gamma * rho)) +
      (ν * rho ^ (ν - 1) * (gamma * deriv F (gamma * rho)) +
        rho ^ ν * (gamma ^ 2 * deriv (deriv F) (gamma * rho)))) -
    (α - 1) * (ν * rho ^ (ν - 1) * F (gamma * rho) + rho ^ ν * (gamma * deriv F (gamma * rho))) -
    gamma ^ 2 * rho * (rho ^ ν * F (gamma * rho)) = 0
  rw [hp0, hp1, show α = 2 * ν by dsimp [ν]; ring]
  linear_combination hs0

/-- Every separated mode `epdModMode α gamma b₁ b₂ a₁ a₂` with $\breve{\gamma} > 0$ is $C^2$ and
solves the elliptic EPD equation on any set $D \subset \{\rho > 0\}$. -/
theorem isEllipticEPDOn_epdModMode {α gamma b₁ b₂ a₁ a₂ : ℝ} (hgamma : 0 < gamma) {D : Set Vec2}
    (hD_pos : ∀ q ∈ D, 0 < q 1) :
    ContDiffOn ℝ 2 (epdModMode α gamma b₁ b₂ a₁ a₂) D ∧
      IsEllipticEPDOn α (epdModMode α gamma b₁ b₂ a₁ a₂) D :=
  isEllipticEPDOn_sep (muSq := gamma ^ 2) hD_pos
    (fun x₀ ↦ ((epdModMode_1d_smooth_and_ode α gamma b₁ b₂ a₁ a₂ x₀ hgamma
      one_pos).1.1.contDiffAt).of_le (by simp))
    (fun x₀ ↦ (epdModMode_1d_smooth_and_ode α gamma b₁ b₂ a₁ a₂ x₀ hgamma one_pos).1.2)
    (fun _ hrho ↦ (epdModMode_1d_smooth_and_ode α gamma b₁ b₂ a₁ a₂ 0 hgamma hrho).2.1)
    (fun _ hrho ↦ (epdModMode_1d_smooth_and_ode α gamma b₁ b₂ a₁ a₂ 0 hgamma hrho).2.2)

private lemma partialDeriv_finset_sum2 {ι : Type*} (S : Finset ι) (f : ι → Vec2 → ℝ)
    {q : Vec2} (i : Fin 2) (hf : ∀ k ∈ S, DifferentiableAt ℝ (f k) q) :
    partialDeriv i (fun y ↦ ∑ k ∈ S, f k y) q = ∑ k ∈ S, partialDeriv i (f k) q := by
  rw [partialDeriv_def, (HasFDerivAt.fun_sum fun k hk ↦ (hf k hk).hasFDerivAt).fderiv]
  simp [partialDeriv_def]

/-- Every finite superposition `epdModModeSum` over positive frequencies (`∀ k ∈ S, 0 < gamma k`)
is $C^2$ and solves the elliptic EPD equation on any set $D \subset \{\rho > 0\}$. -/
theorem isEllipticEPDOn_epdModModeSum {ι : Type*} {α : ℝ} {gamma b₁ b₂ a₁ a₂ : ι → ℝ}
    (S : Finset ι) (hgamma : ∀ k ∈ S, 0 < gamma k) {D : Set Vec2} (hD_pos : ∀ q ∈ D, 0 < q 1) :
    ContDiffOn ℝ 2 (epdModModeSum α gamma b₁ b₂ a₁ a₂ S) D ∧
      IsEllipticEPDOn α (epdModModeSum α gamma b₁ b₂ a₁ a₂ S) D := by
  let U : Set Vec2 := {q : Vec2 | 0 < q 1}
  let f : ι → Vec2 → ℝ := fun k ↦ epdModMode α (gamma k) (b₁ k) (b₂ k) (a₁ k) (a₂ k)
  have hU : IsOpen U := isOpen_lt continuous_const (coordCLM2' 1).continuous
  have hmode : ∀ k ∈ S, ContDiffOn ℝ 2 (f k) U ∧ IsEllipticEPDOn α (f k) U :=
    fun k hk ↦ isEllipticEPDOn_epdModMode (hgamma k hk) fun _ h ↦ h
  refine ⟨(ContDiffOn.sum fun k hk ↦ (hmode k hk).1).mono hD_pos, fun q hq ↦ ?_⟩
  have hmem : U ∈ 𝓝 q := hU.mem_nhds (hD_pos q hq)
  have hdiff_k : ∀ k ∈ S, DifferentiableAt ℝ (f k) q := fun k hk ↦
    ((hmode k hk).1.contDiffAt hmem).differentiableAt two_ne_zero
  have hd_k : ∀ (i : Fin 2) (k : ι), k ∈ S → DifferentiableAt ℝ (partialDeriv i (f k)) q :=
    fun i k hk ↦ ((((hmode k hk).1.contDiffAt hmem).fderiv_right (by norm_num)).differentiableAt
      one_ne_zero).clm_apply (differentiableAt_const _)
  have hpp : ∀ i : Fin 2, partialDeriv i (partialDeriv i (epdModModeSum α gamma b₁ b₂ a₁ a₂ S)) q =
      ∑ k ∈ S, partialDeriv i (partialDeriv i (f k)) q := fun i ↦ by
    have hev : partialDeriv i (epdModModeSum α gamma b₁ b₂ a₁ a₂ S) =ᶠ[𝓝 q]
        fun y ↦ ∑ k ∈ S, partialDeriv i (f k) y := by
      filter_upwards [hmem] with y hy using partialDeriv_finset_sum2 S f i fun k hk ↦
        ((hmode k hk).1.contDiffAt (hU.mem_nhds hy)).differentiableAt two_ne_zero
    rw [partialDeriv_congr_nhds i hev,
      partialDeriv_finset_sum2 S (fun k y ↦ partialDeriv i (f k) y) i (fun k hk ↦ hd_k i k hk)]
  rw [hpp 0, hpp 1, show partialDeriv 1 (epdModModeSum α gamma b₁ b₂ a₁ a₂ S) q =
      ∑ k ∈ S, partialDeriv 1 (f k) q from partialDeriv_finset_sum2 S f 1 hdiff_k,
    ← Finset.sum_add_distrib]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun k hk ↦ (hmode k hk).2 q (hD_pos q hq)

private lemma partialDeriv_hasFDerivAt2 {f : Vec2 → ℝ} {q : Vec2}
    (hf : ContDiffAt ℝ 2 f q) (i : Fin 2) :
    HasFDerivAt (partialDeriv i f)
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).comp
        (fderiv ℝ (fderiv ℝ f) q)) q := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) q :=
    (hf.fderiv_right (le_refl (1 + 1 : WithTop ℕ∞))).differentiableAt one_ne_zero
  exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt.comp q
    hfd.hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Locally uniform $C^2$ limit theorem for the elliptic EPD equation: if a sequence of $C^2$
solutions `gSeq n` on open `D` converges pointwise to `g` on `D`, with first and second Fréchet
derivatives converging locally uniformly on `D` to `g1` and `g2`, then `g` is $C^2$ on `D` and
satisfies `IsEllipticEPDOn α g D`. -/
theorem isEllipticEPDOn_limit {α : ℝ} {gSeq : ℕ → Vec2 → ℝ} {g : Vec2 → ℝ}
    {g1 : Vec2 → (Vec2 →L[ℝ] ℝ)} {g2 : Vec2 → (Vec2 →L[ℝ] (Vec2 →L[ℝ] ℝ))} {D : Set Vec2}
    (hD : IsOpen D)
    (hseq : ∀ n : ℕ, ContDiffOn ℝ 2 (gSeq n) D ∧ IsEllipticEPDOn α (gSeq n) D)
    (hconv0 : ∀ q ∈ D, Tendsto (fun n ↦ gSeq n q) atTop (𝓝 (g q)))
    (hconv1 : TendstoLocallyUniformlyOn (fun n q ↦ fderiv ℝ (gSeq n) q) g1 atTop D)
    (hconv2 : TendstoLocallyUniformlyOn (fun n q ↦ fderiv ℝ (fderiv ℝ (gSeq n)) q)
      g2 atTop D) :
    ContDiffOn ℝ 2 g D ∧ IsEllipticEPDOn α g D := by
  have h1 : ∀ q ∈ D, HasFDerivAt g (g1 q) q := fun q hq ↦
    hasFDerivAt_of_tendstoLocallyUniformlyOn hD hconv1
      (fun n y hy ↦ (((hseq n).1.contDiffAt (hD.mem_nhds hy)).differentiableAt
        two_ne_zero).hasFDerivAt) hconv0 hq
  have h2 : ∀ q ∈ D, HasFDerivAt g1 (g2 q) q := fun q hq ↦
    hasFDerivAt_of_tendstoLocallyUniformlyOn hD hconv2
      (fun n y hy ↦ (((hseq n).1.contDiffAt (hD.mem_nhds hy)).fderiv_right
        (le_refl (1 + 1 : WithTop ℕ∞))).differentiableAt one_ne_zero |>.hasFDerivAt)
      (fun y hy ↦ hconv1.tendsto_at hy) hq
  have hg2_cont : ContinuousOn g2 D := hconv2.continuousOn
    (Filter.Frequently.of_forall fun n y hy ↦
      ((((hseq n).1.contDiffAt (hD.mem_nhds hy)).fderiv_right
        (le_refl (1 + 1 : WithTop ℕ∞))).fderiv_right
        (le_refl (0 + 1 : WithTop ℕ∞))).continuousAt.continuousWithinAt)
  have hg_cd : ContDiffOn ℝ 2 g D := fun q hq ↦ by
    have h0 : ContDiffAt ℝ 0 g2 q := contDiffAt_zero.mpr ⟨D, hD.mem_nhds hq, hg2_cont⟩
    have h1_cd : ContDiffAt ℝ 1 g1 q := by
      rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num]
      exact (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr
        ⟨g2, ⟨D, hD.mem_nhds hq, h2⟩, by rwa [Nat.cast_zero]⟩
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num]
    exact ((contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
      ⟨g1, ⟨D, hD.mem_nhds hq, h1⟩, by rwa [Nat.cast_one]⟩).contDiffWithinAt
  refine ⟨hg_cd, fun q hq ↦ ?_⟩
  have hp1_tend : Tendsto (fun n ↦ partialDeriv 1 (gSeq n) q) atTop (𝓝 (partialDeriv 1 g q)) := by
    rw [partialDeriv_def, (h1 q hq).fderiv]
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)).continuous.tendsto
      (g1 q)).comp (hconv1.tendsto_at hq)
  have hp2_tend : ∀ i : Fin 2, Tendsto (fun n ↦ partialDeriv i (partialDeriv i (gSeq n)) q)
      atTop (𝓝 (partialDeriv i (partialDeriv i g) q)) := fun i ↦ by
    have hev : partialDeriv i g =ᶠ[𝓝 q] fun y ↦ g1 y (EuclideanSpace.single i 1) := by
      filter_upwards [hD.mem_nhds hq] with y hy using by rw [partialDeriv_def, (h1 y hy).fderiv]
    have hp2_eq : partialDeriv i (partialDeriv i g) q =
        g2 q (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
      rw [partialDeriv_def, (((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i 1)).hasFDerivAt.comp q (h2 q hq)).congr_of_eventuallyEq
          hev).fderiv]; rfl
    have hev_n (n : ℕ) : partialDeriv i (partialDeriv i (gSeq n)) q =
        fderiv ℝ (fderiv ℝ (gSeq n)) q (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) := by
      rw [partialDeriv_def,
        (partialDeriv_hasFDerivAt2 ((hseq n).1.contDiffAt (hD.mem_nhds hq)) i).fderiv]; rfl
    rw [hp2_eq]; simp_rw [hev_n]
    exact (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
      (ContinuousLinearMap.apply ℝ (Vec2 →L[ℝ] ℝ)
        (EuclideanSpace.single i 1)).continuous).tendsto (g2 q)).comp (hconv2.tendsto_at hq)
  have htend := ((((hp2_tend 0).add (hp2_tend 1)).const_mul (q 1)).sub (hp1_tend.const_mul (α - 1)))
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr fun n ↦ ((hseq n).2 q hq).symm)

/-- Convergent series theorem for Proposition 4 (`Bryukhov-arXiv-15Sep26-3D.tex`, lines 1121–1164):
if `0 < gamma k` for all `k` on an open domain $D \subset \{\rho > 0\}$, the series
$\sum_{k=0}^\infty \mathrm{epdModMode}$ converges (`HasSum`) pointwise to `g` on `D`, and first
and second Fréchet derivatives of the partial sums converge locally uniformly on `D`, then `g` is
$C^2$ on `D` and solves the elliptic EPD equation `IsEllipticEPDOn α g D`. -/
theorem isEllipticEPDOn_epdModMode_tsum {α : ℝ} {gamma b₁ b₂ a₁ a₂ : ℕ → ℝ} {g : Vec2 → ℝ}
    {g1 : Vec2 → (Vec2 →L[ℝ] ℝ)} {g2 : Vec2 → (Vec2 →L[ℝ] (Vec2 →L[ℝ] ℝ))} {D : Set Vec2}
    (hgamma : ∀ k : ℕ, 0 < gamma k) (hD : IsOpen D) (hD_pos : ∀ q ∈ D, 0 < q 1)
    (hhas0 : ∀ q ∈ D, HasSum
      (fun k : ℕ ↦ epdModMode α (gamma k) (b₁ k) (b₂ k) (a₁ k) (a₂ k) q) (g q))
    (hconv1 : TendstoLocallyUniformlyOn (fun N : ℕ ↦ fun q ↦
      fderiv ℝ (epdModModeSum α gamma b₁ b₂ a₁ a₂ (Finset.range N)) q) g1 atTop D)
    (hconv2 : TendstoLocallyUniformlyOn (fun N : ℕ ↦ fun q ↦
      fderiv ℝ (fderiv ℝ (epdModModeSum α gamma b₁ b₂ a₁ a₂ (Finset.range N))) q) g2 atTop D) :
    ContDiffOn ℝ 2 g D ∧ IsEllipticEPDOn α g D :=
  isEllipticEPDOn_limit hD
    (fun N ↦ isEllipticEPDOn_epdModModeSum (Finset.range N) (fun k _ ↦ hgamma k) hD_pos)
    (fun q hq ↦ (hhas0 q hq).tendsto_sum_nat) hconv1 hconv2

/-- Witness that at $\breve{\gamma} = 0$ and $\alpha = 2 > 0$, the regular $I$-branch
`epdModModeRho 2 0 a₁ 0` vanishes identically (since $I_1(0) = 0$ while $K_1$ is not integrable
at $0$), whereas $\rho \mapsto \rho^2$ solves the $\breve{\gamma} = 0$ radial ODE
$\rho \Upsilon''(\rho) - (\alpha - 1) \Upsilon'(\rho) = 0$ and is nonzero for $\rho > 0$. -/
theorem epdModModeRho_zero_gamma_vanishes :
    (∀ a₁ rho : ℝ, epdModModeRho 2 0 a₁ 0 rho = 0) ∧
      ¬ Real.BesselKIntegrable (2 / 2) 0 ∧
      ((0 : ℝ) < 2 ∧ ∀ rho : ℝ, 0 < rho →
        let f : ℝ → ℝ := fun s ↦ s ^ 2
        rho * deriv (deriv f) rho - (2 - 1) * deriv f rho - 0 ^ 2 * rho * f rho = 0 ∧
          f rho ≠ 0) := by
  refine ⟨fun a₁ rho ↦ by rw [epdModModeRho_def]; simp [Real.besselI_zero],
    Real.not_besselKIntegrable_of_nonpos _ le_rfl, by norm_num,
    fun rho hrho ↦ ?_⟩
  obtain ⟨hode, hne⟩ := sq_radial_ode_zero hrho
  exact ⟨by dsimp only; linarith, hne⟩

/-- Witness that at $\breve{\gamma} = -1 < 0$ (e.g., $\alpha = 1$, $\rho = 1$), Schläfli's
integral for $K_{1/2}(-1)$ fails integrability (`¬ Real.BesselKIntegrable (1 / 2) (-1)`) and
the complex modified Bessel function `Complex.besselI (1 / 2) (-1)` has strictly nonzero imaginary
part (`(Complex.besselI (1 / 2 : ℂ) (-1 : ℂ)).im = Real.besselI (1 / 2) 1 ≠ 0`), showing that
Proposition 4 (`Bryukhov-arXiv-15Sep26-3D.tex`, lines 1121–1164) requires $\breve{\gamma} > 0$.
-/
theorem epdModMode_neg_gamma_witness :
    (0 : ℝ) < 1 ∧ (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧
      ¬ Real.BesselKIntegrable (1 / 2) (-1) ∧
      (Complex.besselI (1 / 2 : ℂ) (-1 : ℂ)).im ≠ 0 := by
  refine ⟨one_pos, by norm_num, one_pos,
    Real.not_besselKIntegrable_of_nonpos (1 / 2) (by norm_num), ?_⟩
  have hI_neg : Complex.besselI (1 / 2 : ℂ) (-1 : ℂ) =
      Complex.I * (Real.besselI (1 / 2) 1 : ℂ) := by
    have hI1 : (Real.besselI (1 / 2) 1 : ℂ) = Complex.besselI (1 / 2 : ℂ) 1 := by
      simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
        Real.ofReal_besselI_of_pos (1 / 2) one_pos
    rw [hI1, Complex.besselI_def, Complex.besselI_def, cpow_neg_half_eq_I_mul, mul_assoc,
      show ((-1 : ℂ) / 2) ^ 2 = ((1 : ℂ) / 2) ^ 2 by norm_num]
  rw [hI_neg, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  simp only [zero_mul, one_mul, zero_add]
  exact (Real.besselI_pos (by norm_num) one_pos).ne'

/-- Explicit universal-negation disproof for Proposition 4
(`Bryukhov-arXiv-15Sep26-3D.tex`, lines 1121–1164): without the guard $\breve{\gamma} > 0$,
$K_{\alpha/2}(\breve{\gamma}\rho)$ need not be integrable and $I_{\alpha/2}(\breve{\gamma}\rho)$
need not remain real-valued for $\alpha > 0$, $\rho > 0$, and $\breve{\gamma} \in \mathbb{R}$. -/
theorem not_prop4_bessel_nonpos_gamma_always_real_integrable :
    ¬ ∀ (α gamma rho : ℝ), 0 < α → 0 < rho →
      (Complex.besselI ((α / 2 : ℝ) : ℂ) ((gamma * rho : ℝ) : ℂ)).im = 0 ∧
        Real.BesselKIntegrable (α / 2) (gamma * rho) := by
  intro H
  obtain ⟨hα, _, hrho, _, hneI⟩ := epdModMode_neg_gamma_witness
  have h1 := H 1 (-1) 1 hα hrho
  simp only [mul_one, one_div, Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_neg,
    Complex.ofReal_one] at h1
  exact hneI (by simpa [one_div] using h1.1)

/-- Generalized Stokes–Beltrami system in the meridian half-plane ($\rho > 0$):
$\rho^{-(\alpha - 1)} \partial_{x_0} g = \partial_\rho \hat{g}$ and
$\rho^{-(\alpha - 1)} \partial_\rho g = -\partial_{x_0} \hat{g}$. -/
def IsStokesBeltramiPairOn (α : ℝ) (g gHat : Vec2 → ℝ) (D : Set Vec2) : Prop :=
  ∀ q ∈ D,
    q 1 ^ (-(α - 1)) * partialDeriv 0 g q = partialDeriv 1 gHat q ∧
      q 1 ^ (-(α - 1)) * partialDeriv 1 g q = -partialDeriv 0 gHat q

/-- Unfolding lemma for `IsStokesBeltramiPairOn`. -/
theorem isStokesBeltramiPairOn_def (α : ℝ) (g gHat : Vec2 → ℝ) (D : Set Vec2) :
    IsStokesBeltramiPairOn α g gHat D ↔
      ∀ q ∈ D,
        q 1 ^ (-(α - 1)) * partialDeriv 0 g q = partialDeriv 1 gHat q ∧
          q 1 ^ (-(α - 1)) * partialDeriv 1 g q = -partialDeriv 0 gHat q := by
  exact Iff.rfl

private lemma contDiffAt_coord1_rpow {c : ℝ} {q : Vec2} (hq1 : q 1 ≠ 0) :
    ContDiffAt ℝ 1 (fun y : Vec2 ↦ y 1 ^ c) q :=
  (Real.contDiffAt_rpow_const_of_ne hq1).comp q (coordCLM2' 1).contDiff.contDiffAt

private lemma partialDeriv_coord1_rpow (c : ℝ) {q : Vec2} (hq1 : q 1 ≠ 0) :
    partialDeriv 0 (fun y : Vec2 ↦ y 1 ^ c) q = 0 ∧
      partialDeriv 1 (fun y : Vec2 ↦ y 1 ^ c) q = c * q 1 ^ (c - 1) := by
  have hc1 : DifferentiableAt ℝ (coordCLM2' 1) q := (coordCLM2' 1).differentiableAt
  have hrpow : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ c) (q 1) :=
    Real.differentiableAt_rpow_const_of_ne c hq1
  refine ⟨?_, ?_⟩
  · have h0 := partialDeriv_comp_real (n := 2) 0 (g := fun t : ℝ ↦ t ^ c)
      (f := coordCLM2' 1) (x := q) hrpow hc1
    have hc0 : partialDeriv 0 (coordCLM2' 1) q = 0 :=
      partialDeriv_coord_ne (n := 2) (i := 0) (j := 1) (by decide) q
    change partialDeriv 0 (fun y : Vec2 ↦ (coordCLM2' 1 y) ^ c) q = 0
    rw [h0, hc0, mul_zero]
  · have h1 := partialDeriv_comp_real (n := 2) 1 (g := fun t : ℝ ↦ t ^ c)
      (f := coordCLM2' 1) (x := q) hrpow hc1
    have hc1' : partialDeriv 1 (coordCLM2' 1) q = 1 := partialDeriv_coord_same (n := 2) 1 q
    change partialDeriv 1 (fun y : Vec2 ↦ (coordCLM2' 1 y) ^ c) q = c * q 1 ^ (c - 1)
    rw [h1, hc1', mul_one]
    change deriv (fun t : ℝ ↦ t ^ c) (q 1) = c * q 1 ^ (c - 1)
    rw [(Real.hasDerivAt_rpow_const (p := c) (Or.inl hq1)).deriv]

private lemma partialDeriv_rpow_cross_sum {c : ℝ} {B : Vec2 → ℝ} {q : Vec2} (hq1 : 0 < q 1)
    (hB : ContDiffAt ℝ 2 B q) :
    partialDeriv 0 (fun y : Vec2 ↦ y 1 ^ c * partialDeriv 0 B y) q +
        partialDeriv 1 (fun y : Vec2 ↦ y 1 ^ c * partialDeriv 1 B y) q =
      (q 1 ^ c / q 1) * (q 1 * (partialDeriv 0 (partialDeriv 0 B) q +
        partialDeriv 1 (partialDeriv 1 B) q) + c * partialDeriv 1 B q) := by
  have hp_d : DifferentiableAt ℝ (fun y : Vec2 ↦ y 1 ^ c) q :=
    (contDiffAt_coord1_rpow hq1.ne').differentiableAt one_ne_zero
  have hB0 : DifferentiableAt ℝ (partialDeriv 0 B) q :=
    ((hB.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hB1 : DifferentiableAt ℝ (partialDeriv 1 B) q :=
    ((hB.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  obtain ⟨hp0, hp1⟩ := partialDeriv_coord1_rpow c hq1.ne'
  rw [partialDeriv_mul 0 hp_d hB0, partialDeriv_mul 1 hp_d hB1, hp0, hp1,
    Real.rpow_sub_one hq1.ne']
  have hpow_pos : 0 < q 1 ^ c := Real.rpow_pos_of_pos hq1 c
  field_simp [hq1.ne', hpow_pos.ne']; ring

/-- For any $C^2$ solution pair $(g, \hat{g})$ of the generalized Stokes–Beltrami system on an open
set $D \subset \{\rho > 0\}$, $g$ satisfies the elliptic EPD equation and the Stokes stream function
$\hat{g}$ satisfies the conjugate stream equation on $D$. -/
theorem isEllipticEPDOn_of_isStokesBeltramiPairOn {α : ℝ} {g gHat : Vec2 → ℝ} {D : Set Vec2}
    (hD : IsOpen D) (hpos : ∀ q ∈ D, 0 < q 1)
    (hg : ContDiffOn ℝ 2 g D) (hgHat : ContDiffOn ℝ 2 gHat D)
    (hSB : IsStokesBeltramiPairOn α g gHat D) :
    IsEllipticEPDOn α g D ∧ IsEllipticEPDOppositeOn α gHat D := by
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have hmem : D ∈ 𝓝 q := hD.mem_nhds hq
    have hq1 : 0 < q 1 := hpos q hq
    have hev1 : partialDeriv 1 gHat =ᶠ[𝓝 q]
        fun y ↦ y 1 ^ (-(α - 1)) * partialDeriv 0 g y := by
      filter_upwards [hmem] with y hy using (hSB y hy).1.symm
    have hev0 : partialDeriv 0 gHat =ᶠ[𝓝 q]
        fun y ↦ -(y 1 ^ (-(α - 1)) * partialDeriv 1 g y) := by
      filter_upwards [hmem] with y hy using by linarith [(hSB y hy).2]
    have hcomm : partialDeriv 0 (partialDeriv 1 gHat) q -
        partialDeriv 1 (partialDeriv 0 gHat) q = 0 :=
      sub_eq_zero.mpr (partialDeriv_comm (hgHat.contDiffAt hmem) 0 1)
    rw [partialDeriv_congr_nhds 0 hev1, partialDeriv_congr_nhds 1 hev0, partialDeriv_neg,
      sub_neg_eq_add, partialDeriv_rpow_cross_sum hq1 (hg.contDiffAt hmem), mul_eq_zero] at hcomm
    have hp_pos : 0 < q 1 ^ (-(α - 1)) / q 1 := div_pos (Real.rpow_pos_of_pos hq1 _) hq1
    have hres := hcomm.resolve_left hp_pos.ne'
    linarith
  · have hmem : D ∈ 𝓝 q := hD.mem_nhds hq
    have hq1 : 0 < q 1 := hpos q hq
    have hpow_mul : ∀ t : ℝ, 0 < t → t ^ (α - 1) * t ^ (-(α - 1)) = 1 := fun t ht ↦ by
      rw [← Real.rpow_add ht]; simp
    have hev0 : partialDeriv 0 g =ᶠ[𝓝 q]
        fun y ↦ y 1 ^ (α - 1) * partialDeriv 1 gHat y := by
      filter_upwards [hmem] with y hy
      rw [← (hSB y hy).1, ← mul_assoc, hpow_mul (y 1) (hpos y hy), one_mul]
    have hev1 : partialDeriv 1 g =ᶠ[𝓝 q]
        fun y ↦ -(y 1 ^ (α - 1) * partialDeriv 0 gHat y) := by
      filter_upwards [hmem] with y hy
      calc partialDeriv 1 g y
          = y 1 ^ (α - 1) * (y 1 ^ (-(α - 1)) * partialDeriv 1 g y) := by
            rw [← mul_assoc, hpow_mul (y 1) (hpos y hy), one_mul]
        _ = -(y 1 ^ (α - 1) * partialDeriv 0 gHat y) := by rw [(hSB y hy).2]; ring
    have hcomm : partialDeriv 1 (partialDeriv 0 g) q - partialDeriv 0 (partialDeriv 1 g) q = 0 :=
      sub_eq_zero.mpr (partialDeriv_comm (hg.contDiffAt hmem) 1 0)
    rw [partialDeriv_congr_nhds 1 hev0, partialDeriv_congr_nhds 0 hev1, partialDeriv_neg,
      sub_neg_eq_add, add_comm, partialDeriv_rpow_cross_sum hq1 (hgHat.contDiffAt hmem),
      mul_eq_zero] at hcomm
    have hp_pos : 0 < q 1 ^ (α - 1) / q 1 := div_pos (Real.rpow_pos_of_pos hq1 _) hq1
    exact hcomm.resolve_left hp_pos.ne'

/-- Existence of the Stokes stream function on any simply connected open domain
$D \subset \{\rho > 0\}$: every $C^2$ generalized axially symmetric potential $g$ satisfying
`IsEllipticEPDOn α g D` admits a $C^2$ Stokes stream function $\hat{g}$ such that $(g, \hat{g})$
solves the generalized Stokes–Beltrami system on $D$ and $\hat{g}$ satisfies the conjugate Stokes
stream equation `IsEllipticEPDOppositeOn α gHat D`. -/
theorem exists_stokesStream_of_isEllipticEPDOn {α : ℝ} {g : Vec2 → ℝ} {D : Set Vec2}
    (hD : IsOpen D) (hsc : IsSimplyConnected D) (hpos : ∀ q ∈ D, 0 < q 1)
    (hg : ContDiffOn ℝ 2 g D) (hEPD : IsEllipticEPDOn α g D) :
    ∃ gHat : Vec2 → ℝ, ContDiffOn ℝ 2 gHat D ∧ IsStokesBeltramiPairOn α g gHat D ∧
      IsEllipticEPDOppositeOn α gHat D := by
  let W : Vec2 → Vec2 := fun q ↦
    vec2 (-(q 1 ^ (-(α - 1))) * partialDeriv 1 g q) (q 1 ^ (-(α - 1)) * partialDeriv 0 g q)
  have hpd_cd : ∀ (i : Fin 2) (q : Vec2), q ∈ D →
      ContDiffAt ℝ 1 (partialDeriv i g) q := fun i q hq ↦ by
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ g) q :=
      (hg.contDiffAt (hD.mem_nhds hq)).fderiv_right (le_refl (1 + 1 : WithTop ℕ∞))
    exact (hfd.clm_apply
      (contDiffAt_const (c := EuclideanSpace.single i (1 : ℝ)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (partialDeriv_def i g y).symm)
  have hW_cd : ContDiffOn ℝ 1 W D := fun q hq ↦ by
    have hp := contDiffAt_coord1_rpow (c := -(α - 1)) (hpos q hq).ne'
    have h0 := (hp.neg.mul (hpd_cd 1 q hq)).smul (contDiffAt_const (c := EuclideanSpace.single
      (0 : Fin 2) (1 : ℝ)))
    have h1 := (hp.mul (hpd_cd 0 q hq)).smul (contDiffAt_const (c := EuclideanSpace.single
      (1 : Fin 2) (1 : ℝ)))
    refine ((h0.add h1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_))
      |>.contDiffWithinAt
    apply ext_vec2 <;> simp [W, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]
  have hW_symm : ∀ q ∈ D, ∀ i j : Fin 2,
      partialDeriv i (fun y ↦ W y j) q = partialDeriv j (fun y ↦ W y i) q := by
    intro q hq i j
    have h01 : partialDeriv 0 (fun y ↦ W y 1) q = partialDeriv 1 (fun y ↦ W y 0) q := by
      have h0 : (fun y : Vec2 ↦ W y 1) = fun y ↦ y 1 ^ (-(α - 1)) * partialDeriv 0 g y := rfl
      have h1 : (fun y : Vec2 ↦ W y 0) = fun y ↦ -(y 1 ^ (-(α - 1)) * partialDeriv 1 g y) :=
        funext fun y ↦ by simp only [W, vec2_apply_zero, neg_mul]
      have hsum : partialDeriv 0 (fun y ↦ W y 1) q - partialDeriv 1 (fun y ↦ W y 0) q = 0 := by
        rw [h0, h1, partialDeriv_neg, sub_neg_eq_add,
          partialDeriv_rpow_cross_sum (hpos q hq) (hg.contDiffAt (hD.mem_nhds hq))]
        have hepd := hEPD q hq
        rw [show q 1 * (partialDeriv 0 (partialDeriv 0 g) q + partialDeriv 1 (partialDeriv 1 g) q) +
            -(α - 1) * partialDeriv 1 g q = 0 by linarith, mul_zero]
      exact sub_eq_zero.mp hsum
    fin_cases i <;> fin_cases j <;> first | rfl | exact h01 | exact h01.symm
  obtain ⟨gHat, hgHat, hgrad⟩ :=
    exists_potential_of_symm_jacobian (n := 2) hD hsc hW_cd hW_symm
  have hSB : IsStokesBeltramiPairOn α g gHat D := by
    intro q hq
    have h0 := congr_arg (fun v : Vec2 ↦ v 0) (hgrad q hq)
    have h1 := congr_arg (fun v : Vec2 ↦ v 1) (hgrad q hq)
    rw [gradient_apply_eq_partialDeriv] at h0 h1
    simp only [W, vec2_apply_zero, vec2_apply_one] at h0 h1
    exact ⟨h1.symm, by linarith⟩
  exact ⟨gHat, hgHat, hSB, (isEllipticEPDOn_of_isStokesBeltramiPairOn hD hpos hg hgHat hSB).2⟩

/-- Existence of the Stokes stream function on any star-convex open domain
$D \subset \{\rho > 0\}$: every $C^2$ generalized axially symmetric potential $g$ satisfying
`IsEllipticEPDOn α g D` admits a $C^2$ Stokes stream function $\hat{g}$ such that $(g, \hat{g})$
solves the generalized Stokes–Beltrami system on $D$ and $\hat{g}$ satisfies the conjugate Stokes
stream equation `IsEllipticEPDOppositeOn α gHat D`. -/
theorem exists_stokesStream_of_isEllipticEPDOn_of_starConvex {α : ℝ} {g : Vec2 → ℝ} {D : Set Vec2}
    {q₀ : Vec2} (hD : IsOpen D) (hstar : StarConvex ℝ q₀ D) (hpos : ∀ q ∈ D, 0 < q 1)
    (hg : ContDiffOn ℝ 2 g D) (hEPD : IsEllipticEPDOn α g D) :
    ∃ gHat : Vec2 → ℝ, ContDiffOn ℝ 2 gHat D ∧ IsStokesBeltramiPairOn α g gHat D ∧
      IsEllipticEPDOppositeOn α gHat D := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ 0, fun _ hq ↦ hq.elim, fun _ hq ↦ hq.elim, fun _ hq ↦ hq.elim⟩
  · exact exists_stokesStream_of_isEllipticEPDOn hD (hstar.isSimplyConnected hne) hpos hg hEPD

/-- Local existence of the Stokes stream function around any point `q` of an arbitrary open
domain $D \subset \{\rho > 0\}$: on an open ball $U \subseteq D$ containing `q`, any $C^2$
generalized axially symmetric potential `g` solving `IsEllipticEPDOn α g D` admits a $C^2$
Stokes stream function $\hat{g}$ on $U$ solving the generalized Stokes–Beltrami system and the
conjugate stream equation. -/
theorem exists_local_stokesStream_of_isEllipticEPDOn {α : ℝ} {g : Vec2 → ℝ} {D : Set Vec2}
    (hD : IsOpen D) (hpos : ∀ q ∈ D, 0 < q 1) (hg : ContDiffOn ℝ 2 g D)
    (hEPD : IsEllipticEPDOn α g D) {q : Vec2} (hq : q ∈ D) :
    ∃ U : Set Vec2, IsOpen U ∧ q ∈ U ∧ U ⊆ D ∧
      ∃ gHat : Vec2 → ℝ, ContDiffOn ℝ 2 gHat U ∧ IsStokesBeltramiPairOn α g gHat U ∧
        IsEllipticEPDOppositeOn α gHat U := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hD q hq
  have hq_ball : q ∈ Metric.ball q r := Metric.mem_ball_self hr_pos
  obtain ⟨gHat, hgHat, hSB, hOpp⟩ := exists_stokesStream_of_isEllipticEPDOn
    Metric.isOpen_ball ((convex_ball q r).isSimplyConnected ⟨q, hq_ball⟩)
    (fun y hy ↦ hpos y (hr_sub hy)) (hg.mono hr_sub) (fun y hy ↦ hEPD y (hr_sub hy))
  exact ⟨Metric.ball q r, Metric.isOpen_ball, hq_ball, hr_sub, gHat, hgHat, hSB, hOpp⟩

/-- Non-vacuity witness for the generalized Stokes–Beltrami system and both EPD equations at
$\alpha = 2$: $g(x_0, \rho) = 2 x_0^2 \rho^2 - \frac{1}{2}\rho^4$ and
$\hat{g}(x_0, \rho) = 2 x_0 \rho^2 - \frac{4}{3} x_0^3$ are non-constant $C^2$ solutions on the
open meridian half-plane $D = \{q \in \mathbb{R}^2 \mid q_1 > 0\}$. -/
theorem stokesBeltrami_polynomial_witness :
    let g : Vec2 → ℝ := fun q ↦ 2 * q 0 ^ 2 * q 1 ^ 2 - q 1 ^ 4 / 2
    let gHat : Vec2 → ℝ := fun q ↦ 2 * q 0 * q 1 ^ 2 - 4 / 3 * q 0 ^ 3
    let D : Set Vec2 := {q : Vec2 | 0 < q 1}
    IsOpen D ∧ D.Nonempty ∧ ContDiffOn ℝ 2 g D ∧ ContDiffOn ℝ 2 gHat D ∧
      (g (vec2 1 1) ≠ g (vec2 0 1)) ∧ IsStokesBeltramiPairOn 2 g gHat D ∧
      IsEllipticEPDOn 2 g D ∧ IsEllipticEPDOppositeOn 2 gHat D := by
  intro g gHat D
  have hD : IsOpen D := isOpen_lt continuous_const (coordCLM2' 1).continuous
  have hne : D.Nonempty := ⟨vec2 0 1, by simp [D]⟩
  have c0 : ContDiff ℝ 2 (coordCLM2' 0) := (coordCLM2' 0).contDiff
  have c1 : ContDiff ℝ 2 (coordCLM2' 1) := (coordCLM2' 1).contDiff
  have hg_cd : ContDiff ℝ 2 g :=
    ((contDiff_const.mul (c0.pow 2)).mul (c1.pow 2)).sub ((c1.pow 4).div_const 2)
  have hgHat_cd : ContDiff ℝ 2 gHat :=
    ((contDiff_const.mul c0).mul (c1.pow 2)).sub (contDiff_const.mul (c0.pow 3))
  have dc : ∀ (j : Fin 2) (q : Vec2), DifferentiableAt ℝ (fun y : Vec2 ↦ y j) q := fun j _ ↦
    (coordCLM2' j).differentiableAt
  have hpow_pd : ∀ (k : ℕ) (i j : Fin 2) (q : Vec2),
      partialDeriv i (fun y : Vec2 ↦ y j ^ k) q = if j = i then (k : ℝ) * q j ^ (k - 1) else 0 :=
    fun k i j q ↦ by
      have hp : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ k) (q j) :=
        (hasDerivAt_pow k (q j)).differentiableAt
      have hcomp := partialDeriv_comp_real i hp (dc j q)
      rw [hcomp, (hasDerivAt_pow k (q j)).deriv, partialDeriv_coord]
      split_ifs <;> ring
  have hmon : ∀ (c : ℝ) (a b : ℕ) (i : Fin 2) (q : Vec2),
      partialDeriv i (fun y : Vec2 ↦ c * y 0 ^ a * y 1 ^ b) q =
        c * ((if (0 : Fin 2) = i then (a : ℝ) * q 0 ^ (a - 1) else 0) * q 1 ^ b +
          q 0 ^ a * (if (1 : Fin 2) = i then (b : ℝ) * q 1 ^ (b - 1) else 0)) :=
    fun c a b i q ↦ by
      have heq : (fun y : Vec2 ↦ c * y 0 ^ a * y 1 ^ b) =
          fun y ↦ c * (y 0 ^ a * y 1 ^ b) := funext fun _ ↦ mul_assoc _ _ _
      rw [heq, partialDeriv_const_mul i c (((dc 0 q).fun_pow a).fun_mul ((dc 1 q).fun_pow b)),
        partialDeriv_mul i ((dc 0 q).fun_pow a) ((dc 1 q).fun_pow b),
        hpow_pd a i 0 q, hpow_pd b i 1 q]
  have dmon : ∀ (c : ℝ) (a b : ℕ) (q : Vec2),
      DifferentiableAt ℝ (fun y : Vec2 ↦ c * y 0 ^ a * y 1 ^ b) q := fun c a b q ↦
    (((dc 0 q).fun_pow a).const_mul c).fun_mul ((dc 1 q).fun_pow b)
  have hg_eq : g = fun y ↦ 2 * y 0 ^ 2 * y 1 ^ 2 - (1 / 2 : ℝ) * y 0 ^ 0 * y 1 ^ 4 :=
    funext fun y ↦ by dsimp [g]; ring
  have hgh_eq : gHat = fun y ↦ 2 * y 0 ^ 1 * y 1 ^ 2 - (4 / 3 : ℝ) * y 0 ^ 3 * y 1 ^ 0 :=
    funext fun y ↦ by dsimp [gHat]; ring
  have hSB : IsStokesBeltramiPairOn 2 g gHat D := fun q (hq : 0 < q 1) ↦ by
    have hg0 : partialDeriv 0 g q = 4 * q 0 * q 1 ^ 2 := by
      rw [hg_eq, partialDeriv_sub 0 (dmon _ _ _ q) (dmon _ _ _ q), hmon, hmon]; simp; ring
    have hg1 : partialDeriv 1 g q = 4 * q 0 ^ 2 * q 1 - 2 * q 1 ^ 3 := by
      rw [hg_eq, partialDeriv_sub 1 (dmon _ _ _ q) (dmon _ _ _ q), hmon, hmon]; simp; ring
    have hgh0 : partialDeriv 0 gHat q = 2 * q 1 ^ 2 - 4 * q 0 ^ 2 := by
      rw [hgh_eq, partialDeriv_sub 0 (dmon _ _ _ q) (dmon _ _ _ q), hmon, hmon]; simp; ring
    have hgh1 : partialDeriv 1 gHat q = 4 * q 0 * q 1 := by
      rw [hgh_eq, partialDeriv_sub 1 (dmon _ _ _ q) (dmon _ _ _ q), hmon, hmon]; simp; ring
    rw [hg0, hg1, hgh0, hgh1, show -((2 : ℝ) - 1) = -1 by norm_num, Real.rpow_neg_one]
    exact ⟨by field_simp [hq.ne'], by field_simp [hq.ne']; ring⟩
  obtain ⟨hEPD, hOpp⟩ := isEllipticEPDOn_of_isStokesBeltramiPairOn hD (fun _ h ↦ h)
    hg_cd.contDiffOn hgHat_cd.contDiffOn hSB
  exact ⟨hD, hne, hg_cd.contDiffOn, hgHat_cd.contDiffOn, by norm_num [g], hSB, hEPD, hOpp⟩

end Papers.arxiv_2412_19536
