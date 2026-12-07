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

public import PaperLib.Analysis.CylinderFunction.Hankel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Papers.arxiv_2412_19536.InhomogeneousModels
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Separation of Variables for $(\alpha_1, \alpha_2)$-Bihyperbolic Harmonic Potentials

This module formalizes the separation-of-variables theory in Section 3 (Theorem 1) and non-vacuity
witnesses for Weinstein and modified harmonic potentials of Dmitry Bryukhov, *"Potential Vector
Fields in $\mathbb{R}^3$ and $\alpha$-Meridional Mappings of the Second Kind
$(\alpha \in \mathbb{R})$"* (`arXiv:2412.19536v2`, `Bryukhov-arXiv-15Sep26-3D.tex` lines 861–987),
under standard Lean axioms.

## Main declarations

* `besselPowerModeℂ`, `bihypModeX1`, `bihypModeX0`, `bihypModeX2`, `bihypMode`, `bihypModeSum`:
  separation of variables for the $(\alpha_1, \alpha_2)$-bihyperbolic equation via Bessel functions
  of the first and second kinds ($J, Y$), trigonometric modes, modified Bessel functions of the
  first and second kinds ($I, K$), and finite superpositions.
* `bihypModeX1_smooth_and_ode`, `bihypModeX0_smooth_and_ode`, `bihypModeX2_smooth_and_ode`,
  `bihypModeX2_smooth_and_ode_of_ne_zero`, `isBihyperbolicHarmonicPotential_bihypMode`,
  `isBihyperbolicHarmonicPotential_bihypModeSum`, `isBihyperbolicHarmonicPotential_limit`,
  `isBihyperbolicHarmonicPotential_bihypMode_tsum`:
  1D ODE verification, single-mode and finite-sum bihyperbolic harmonicity, locally uniform limit
  theorem, and bilateral Fourier–Bessel series theorem.
* `bihypModeX1_zero_lambda_vanishes`, `bihypModeX2_zero_nu_singular`,
  `bihypModeX1_neg_lambda_not_real_witness`, `not_theorem1_bessel_neg_lambda_always_real`,
  `hyperbolic_and_modified_harmonic_witness`:
  concrete witnesses and universal-negation disproofs for the $\breve{\lambda} = 0$ and
  $(\breve{\lambda}, \breve{\mu}) = (0, 0)$ degeneracies, $\breve{\lambda} < 0$ branch-cut
  non-reality, and $\alpha_2$-hyperbolic / $\beta$-modified harmonic potentials.

## Formalization notes

* Separation of variables (Theorem 1, `Bryukhov-arXiv-15Sep26-3D.tex` lines 862–955):
  - $\breve{\lambda} = 0$ annihilates the regular $J$-branch in $\varpi(x_1)$ (while $Y$ is
    singular at $0$) despite nonzero $\breve{\lambda} = 0$ ODE solutions such as $x_1^2$
    (`bihypModeX1_zero_lambda_vanishes`), and when $\breve{\lambda} = \breve{\mu} = 0$ we also
    have $\breve{\nu} = 0$, annihilating $I_{(\alpha_2 + 1)/2}(0)$ for $\alpha_2 > 0$ while the
    Macdonald integral for $K_{(\alpha_2 + 1)/2}(0)$ diverges (`bihypModeX2_zero_nu_singular`).
  - $\breve{\lambda} < 0$ places $\breve{\lambda} x_1$ on the branch cut of $J_{(\alpha_1+1)/2}$,
    producing non-real values for non-integer $(\alpha_1 + 1)/2$ such as $\alpha_1 = 2$
    (`bihypModeX1_neg_lambda_not_real_witness`, `not_theorem1_bessel_neg_lambda_always_real`).
  - Minor typographic notes in the proof of Theorem 1: line 926 prints $d\Upsilon/d\rho$ for
    $d\Upsilon/dx_2$, and line 932 prints $\breve{\beta}^2 \Xi$ for $\breve{\mu}^2 \Xi$;
    `bihypModeX0_smooth_and_ode` and `bihypModeX2_smooth_and_ode` formalize the intended ODEs.
-/

public section
noncomputable section

open Laplacian Set Filter
open scoped Gradient Topology

namespace Papers.arxiv_2412_19536

private def coordCLM3 (i : Fin 3) : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj i

/-! ### Separation of Variables via Bessel Functions -/

/-- Separated complex Bessel combination
$t^{(\alpha + 1)/2} \left(c_1 J_{(\alpha + 1)/2}(\kappa t) + c_2 Y_{(\alpha + 1)/2}(\kappa t)
\right)$. -/
@[expose] def besselPowerModeℂ (α : ℝ) (κ c₁ c₂ : ℂ) (t : ℝ) : ℂ :=
  ((t : ℂ) ^ (((α + 1) / 2 : ℝ) : ℂ)) *
    (c₁ * Complex.besselJ (((α + 1) / 2 : ℝ) : ℂ) (κ * (t : ℂ)) +
      c₂ * Complex.besselY (((α + 1) / 2 : ℝ) : ℂ) (κ * (t : ℂ)))

/-- Unfolding lemma for `besselPowerModeℂ`. -/
theorem besselPowerModeℂ_def (α : ℝ) (κ c₁ c₂ : ℂ) (t : ℝ) :
    besselPowerModeℂ α κ c₁ c₂ t =
      ((t : ℂ) ^ (((α + 1) / 2 : ℝ) : ℂ)) *
        (c₁ * Complex.besselJ (((α + 1) / 2 : ℝ) : ℂ) (κ * (t : ℂ)) +
          c₂ * Complex.besselY (((α + 1) / 2 : ℝ) : ℂ) (κ * (t : ℂ))) := by rfl

/-- Separated $x_1$-mode
$\varpi(x_1) = x_1^{(\alpha_1 + 1)/2}\left(c_1 J_{(\alpha_1+1)/2}(\lambda x_1) +
c_2 Y_{(\alpha_1+1)/2}(\lambda x_1)\right)$ (real part). -/
@[expose] def bihypModeX1 (α₁ lam c₁ c₂ : ℝ) (x₁ : ℝ) : ℝ :=
  (besselPowerModeℂ α₁ (lam : ℂ) (c₁ : ℂ) (c₂ : ℂ) x₁).re

/-- Unfolding lemma for `bihypModeX1`. -/
@[simp, grind =]
theorem bihypModeX1_def (α₁ lam c₁ c₂ x₁ : ℝ) :
    bihypModeX1 α₁ lam c₁ c₂ x₁ =
      (besselPowerModeℂ α₁ (lam : ℂ) (c₁ : ℂ) (c₂ : ℂ) x₁).re := by rfl

/-- Separated $x_0$-mode $\Xi_\mu(x_0) = b_1 \cos(\mu x_0) + b_2 \sin(\mu x_0)$. -/
@[expose] def bihypModeX0 (mu b₁ b₂ : ℝ) (x₀ : ℝ) : ℝ :=
  b₁ * Real.cos (mu * x₀) + b₂ * Real.sin (mu * x₀)

/-- Unfolding lemma for `bihypModeX0`. -/
@[simp, grind =]
theorem bihypModeX0_def (mu b₁ b₂ x₀ : ℝ) :
    bihypModeX0 mu b₁ b₂ x₀ = b₁ * Real.cos (mu * x₀) + b₂ * Real.sin (mu * x₀) := by rfl

/-- Separated $x_2$-mode
$\Upsilon_{\lambda, \mu}(x_2) = x_2^{(\alpha_2 + 1)/2}
\left(a_1 I_{(\alpha_2+1)/2}(\nu x_2) + a_2 K_{(\alpha_2+1)/2}(\nu x_2)\right)$
with $\nu = \sqrt{\lambda^2 + \mu^2}$. -/
def bihypModeX2 (α₂ lam mu a₁ a₂ : ℝ) (x₂ : ℝ) : ℝ :=
  x₂ ^ ((α₂ + 1) / 2) *
    (a₁ * Real.besselI ((α₂ + 1) / 2) (Real.sqrt (lam ^ 2 + mu ^ 2) * x₂) +
      a₂ * Real.besselK ((α₂ + 1) / 2) (Real.sqrt (lam ^ 2 + mu ^ 2) * x₂))

/-- Unfolding lemma for `bihypModeX2`. -/
theorem bihypModeX2_def (α₂ lam mu a₁ a₂ x₂ : ℝ) :
    bihypModeX2 α₂ lam mu a₁ a₂ x₂ =
      x₂ ^ ((α₂ + 1) / 2) *
        (a₁ * Real.besselI ((α₂ + 1) / 2) (Real.sqrt (lam ^ 2 + mu ^ 2) * x₂) +
          a₂ * Real.besselK ((α₂ + 1) / 2) (Real.sqrt (lam ^ 2 + mu ^ 2) * x₂)) := by rfl

/-- Single separated Bessel–trigonometric mode for $(\alpha_1, \alpha_2)$-bihyperbolic harmonic
potentials. -/
def bihypMode (α₁ α₂ lam mu c₁ c₂ b₁ b₂ a₁ a₂ : ℝ) (x : Vec3) : ℝ :=
  bihypModeX1 α₁ lam c₁ c₂ (x 1) * bihypModeX0 mu b₁ b₂ (x 0) * bihypModeX2 α₂ lam mu a₁ a₂ (x 2)

/-- Unfolding lemma for `bihypMode`. -/
@[simp, grind =]
theorem bihypMode_def (α₁ α₂ lam mu c₁ c₂ b₁ b₂ a₁ a₂ : ℝ) (x : Vec3) :
    bihypMode α₁ α₂ lam mu c₁ c₂ b₁ b₂ a₁ a₂ x =
      bihypModeX1 α₁ lam c₁ c₂ (x 1) * bihypModeX0 mu b₁ b₂ (x 0) *
        bihypModeX2 α₂ lam mu a₁ a₂ (x 2) := by rfl

/-- Finite superposition over $\mu \in S \subset \mathbb{Z}$ of separated Bessel modes. -/
def bihypModeSum (α₁ α₂ lam c₁ c₂ : ℝ) (b₁ b₂ a₁ a₂ : ℤ → ℝ) (S : Finset ℤ) (x : Vec3) : ℝ :=
  bihypModeX1 α₁ lam c₁ c₂ (x 1) *
    ∑ mu ∈ S, bihypModeX0 (mu : ℝ) (b₁ mu) (b₂ mu) (x 0) *
      bihypModeX2 α₂ lam (mu : ℝ) (a₁ mu) (a₂ mu) (x 2)

/-- Unfolding lemma for `bihypModeSum`. -/
@[simp, grind =]
theorem bihypModeSum_def (α₁ α₂ lam c₁ c₂ : ℝ) (b₁ b₂ a₁ a₂ : ℤ → ℝ) (S : Finset ℤ)
    (x : Vec3) :
    bihypModeSum α₁ α₂ lam c₁ c₂ b₁ b₂ a₁ a₂ S x =
      bihypModeX1 α₁ lam c₁ c₂ (x 1) *
        ∑ mu ∈ S, bihypModeX0 (mu : ℝ) (b₁ mu) (b₂ mu) (x 0) *
          bihypModeX2 α₂ lam (mu : ℝ) (a₁ mu) (a₂ mu) (x 2) := by rfl

private lemma hasDerivAt_ofReal_cpow {p : ℂ} {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ p) (p * (t : ℂ) ^ (p - 1)) t := by
  have h : (t : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr ht
  have h1 := ((hasDerivAt_id' (t : ℂ)).cpow_const (c := p) h).comp_ofReal
  simpa using h1

private lemma contDiffAt_ofReal_slit_comp {g : ℂ → ℂ} {κ : ℂ} {t : ℝ}
    (hκt : κ * (t : ℂ) ∈ Complex.slitPlane) (hg : AnalyticOnNhd ℂ g Complex.slitPlane) :
    ContDiffAt ℝ 2 (fun s : ℝ ↦ g (κ * (s : ℂ))) t := by
  have ha : ContDiffAt ℂ 2 g (κ * (t : ℂ)) := (hg (κ * (t : ℂ)) hκt).contDiffAt
  have har : ContDiffAt ℝ 2 g (κ * (t : ℂ)) := ha.restrict_scalars ℝ
  have hlin : ContDiff ℝ 2 (fun s : ℝ ↦ κ * Complex.ofRealCLM s) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  exact har.comp t hlin.contDiffAt

private lemma bessel_comb_ode (p c₁ c₂ : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    let F : ℂ → ℂ := fun w ↦ c₁ * Complex.besselJ p w + c₂ * Complex.besselY p w
    HasDerivAt F (c₁ * deriv (Complex.besselJ p) z + c₂ * deriv (Complex.besselY p) z) z ∧
      HasDerivAt (deriv F)
        (c₁ * deriv (deriv (Complex.besselJ p)) z + c₂ * deriv (deriv (Complex.besselY p)) z) z ∧
      z ^ 2 * deriv (deriv F) z + z * deriv F z + (z ^ 2 - p ^ 2) * F z = 0 := by
  intro F
  have hJ_an : AnalyticOnNhd ℂ (Complex.besselJ p) Complex.slitPlane :=
    Complex.analyticOnNhd_besselJ p
  have hY_an : AnalyticOnNhd ℂ (Complex.besselY p) Complex.slitPlane :=
    Complex.analyticOnNhd_besselY p
  have hJ1 : HasDerivAt (Complex.besselJ p) (deriv (Complex.besselJ p) z) z :=
    (hJ_an z hz).differentiableAt.hasDerivAt
  have hY1 : HasDerivAt (Complex.besselY p) (deriv (Complex.besselY p) z) z :=
    (hY_an z hz).differentiableAt.hasDerivAt
  have hF1 : HasDerivAt F (c₁ * deriv (Complex.besselJ p) z + c₂ * deriv (Complex.besselY p) z) z :=
    (hJ1.const_mul c₁).add (hY1.const_mul c₂)
  have hJ2 : HasDerivAt (deriv (Complex.besselJ p)) (deriv (deriv (Complex.besselJ p)) z) z :=
    (hJ_an z hz).deriv.differentiableAt.hasDerivAt
  have hY2 : HasDerivAt (deriv (Complex.besselY p)) (deriv (deriv (Complex.besselY p)) z) z :=
    (hY_an z hz).deriv.differentiableAt.hasDerivAt
  have hev_deriv : deriv F =ᶠ[𝓝 z]
      fun w ↦ c₁ * deriv (Complex.besselJ p) w + c₂ * deriv (Complex.besselY p) w := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
    have hwJ := (hJ_an w hw).differentiableAt.hasDerivAt
    have hwY := (hY_an w hw).differentiableAt.hasDerivAt
    exact ((hwJ.const_mul c₁).add (hwY.const_mul c₂)).deriv
  have hF2 : HasDerivAt (deriv F)
      (c₁ * deriv (deriv (Complex.besselJ p)) z + c₂ * deriv (deriv (Complex.besselY p)) z) z := by
    have hsum : HasDerivAt (fun w ↦ c₁ * deriv (Complex.besselJ p) w +
          c₂ * deriv (Complex.besselY p) w)
        (c₁ * deriv (deriv (Complex.besselJ p)) z + c₂ * deriv (deriv (Complex.besselY p)) z) z :=
      (hJ2.const_mul c₁).add (hY2.const_mul c₂)
    exact hsum.congr_of_eventuallyEq hev_deriv
  have hodeJ := Complex.sq_mul_deriv_deriv_besselJ_add p hz
  have hodeY := Complex.sq_mul_deriv_deriv_besselY_add p hz
  have hodeF : z ^ 2 * deriv (deriv F) z + z * deriv F z + (z ^ 2 - p ^ 2) * F z = 0 := by
    rw [hF2.deriv, hF1.deriv]
    dsimp only [F]
    linear_combination c₁ * hodeJ + c₂ * hodeY
  exact ⟨hF1, hF2, hodeF⟩

private lemma besselPowerModeℂ_smooth_and_ode (α : ℝ) (κ c₁ c₂ : ℂ) {t : ℝ} (ht : 0 < t)
    (hκt : κ * (t : ℂ) ∈ Complex.slitPlane) :
    ContDiffAt ℝ 2 (besselPowerModeℂ α κ c₁ c₂) t ∧
      deriv (deriv (besselPowerModeℂ α κ c₁ c₂)) t -
          ((α : ℂ) / (t : ℂ)) * deriv (besselPowerModeℂ α κ c₁ c₂) t +
          κ ^ 2 * besselPowerModeℂ α κ c₁ c₂ t = 0 := by
  let p : ℂ := (((α + 1) / 2 : ℝ) : ℂ)
  let F : ℂ → ℂ := fun w ↦ c₁ * Complex.besselJ p w + c₂ * Complex.besselY p w
  have hp_α : 2 * p - 1 = (α : ℂ) := by dsimp [p]; push_cast; ring
  have hpow_cd : ContDiffAt ℝ 2 (fun s : ℝ ↦ (s : ℂ) ^ p) t := by
    have hlog : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (Complex.log w * p)) (t : ℂ) :=
      ((analyticAt_clog (Complex.ofReal_mem_slitPlane.mpr ht)).mul analyticAt_const).cexp
    have hcd_c : ContDiffAt ℝ 2 (fun w : ℂ ↦ Complex.exp (Complex.log w * p)) (t : ℂ) :=
      hlog.contDiffAt.restrict_scalars ℝ
    have hcomp := hcd_c.comp t Complex.ofRealCLM.contDiff.contDiffAt
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s)
    exact Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') p
  have hJ_cd : ContDiffAt ℝ 2 (fun s : ℝ ↦ Complex.besselJ p (κ * (s : ℂ))) t :=
    contDiffAt_ofReal_slit_comp hκt (Complex.analyticOnNhd_besselJ p)
  have hY_cd : ContDiffAt ℝ 2 (fun s : ℝ ↦ Complex.besselY p (κ * (s : ℂ))) t :=
    contDiffAt_ofReal_slit_comp hκt (Complex.analyticOnNhd_besselY p)
  have hF_cd : ContDiffAt ℝ 2 (fun s : ℝ ↦ F (κ * (s : ℂ))) t :=
    (contDiffAt_const.mul hJ_cd).add (contDiffAt_const.mul hY_cd)
  have hcd : ContDiffAt ℝ 2 (besselPowerModeℂ α κ c₁ c₂) t := hpow_cd.mul hF_cd
  have hpow_open : IsOpen {s : ℝ | 0 < s ∧ κ * (s : ℂ) ∈ Complex.slitPlane} :=
    isOpen_Ioi.inter (Complex.isOpen_slitPlane.preimage
      (continuous_const.mul Complex.continuous_ofReal))
  have hnhds : {s : ℝ | 0 < s ∧ κ * (s : ℂ) ∈ Complex.slitPlane} ∈ 𝓝 t :=
    hpow_open.mem_nhds ⟨ht, hκt⟩
  have hderiv1 : ∀ s ∈ {s : ℝ | 0 < s ∧ κ * (s : ℂ) ∈ Complex.slitPlane},
      HasDerivAt (besselPowerModeℂ α κ c₁ c₂)
        ((p * (s : ℂ) ^ (p - 1)) * F (κ * (s : ℂ)) +
          (s : ℂ) ^ p * (deriv F (κ * (s : ℂ)) * κ)) s := by
    intro s ⟨hs, hκs⟩
    obtain ⟨hF1, _, _⟩ := bessel_comb_ode p c₁ c₂ hκs
    have hcomp : HasDerivAt (fun u : ℝ ↦ F (κ * (u : ℂ))) (deriv F (κ * (s : ℂ)) * κ) s := by
      have hlin : HasDerivAt (fun u : ℝ ↦ κ * (u : ℂ)) κ s := by
        simpa using (hasDerivAt_id' s).ofReal_comp.const_mul κ
      have hF1' : HasDerivAt F (deriv F (κ * (s : ℂ))) (κ * (s : ℂ)) := by
        rwa [hF1.deriv]
      exact hF1'.comp s hlin
    exact (hasDerivAt_ofReal_cpow hs).mul hcomp
  have hev1 : deriv (besselPowerModeℂ α κ c₁ c₂) =ᶠ[𝓝 t] fun s : ℝ ↦
      (p * (s : ℂ) ^ (p - 1)) * F (κ * (s : ℂ)) +
        (s : ℂ) ^ p * (deriv F (κ * (s : ℂ)) * κ) := by
    filter_upwards [hnhds] with s hs using (hderiv1 s hs).deriv
  obtain ⟨hF1t, hF2t, hodeF⟩ := bessel_comb_ode p c₁ c₂ hκt
  have hlin_t : HasDerivAt (fun u : ℝ ↦ κ * (u : ℂ)) κ t := by
    simpa using (hasDerivAt_id' t).ofReal_comp.const_mul κ
  have hcompF : HasDerivAt (fun u : ℝ ↦ F (κ * (u : ℂ))) (deriv F (κ * (t : ℂ)) * κ) t := by
    have hF1t' : HasDerivAt F (deriv F (κ * (t : ℂ))) (κ * (t : ℂ)) := by rwa [hF1t.deriv]
    exact hF1t'.comp t hlin_t
  have hcompF' : HasDerivAt (fun u : ℝ ↦ deriv F (κ * (u : ℂ)))
      (deriv (deriv F) (κ * (t : ℂ)) * κ) t := by
    have hF2t' : HasDerivAt (deriv F) (deriv (deriv F) (κ * (t : ℂ))) (κ * (t : ℂ)) := by
      rwa [hF2t.deriv]
    exact hF2t'.comp t hlin_t
  have hderiv2 : HasDerivAt (deriv (besselPowerModeℂ α κ c₁ c₂))
      ((p * ((p - 1) * (t : ℂ) ^ (p - 2))) * F (κ * (t : ℂ)) +
        (p * (t : ℂ) ^ (p - 1)) * (deriv F (κ * (t : ℂ)) * κ) +
        ((p * (t : ℂ) ^ (p - 1)) * (deriv F (κ * (t : ℂ)) * κ) +
          (t : ℂ) ^ p * ((deriv (deriv F) (κ * (t : ℂ)) * κ) * κ))) t := by
    have hpow_d := ((hasDerivAt_ofReal_cpow (p := p - 1) ht).const_mul p).congr_deriv
      (show p * ((p - 1) * (t : ℂ) ^ (p - 1 - 1)) = p * ((p - 1) * (t : ℂ) ^ (p - 2)) by
        ring_nf)
    have h2 := hcompF'.mul_const κ
    have htot : HasDerivAt (fun s : ℝ ↦ (p * (s : ℂ) ^ (p - 1)) * F (κ * (s : ℂ)) +
          (s : ℂ) ^ p * (deriv F (κ * (s : ℂ)) * κ)) _ t :=
      (hpow_d.mul hcompF).add ((hasDerivAt_ofReal_cpow (p := p) ht).mul h2)
    exact htot.congr_of_eventuallyEq hev1
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hp1 : (t : ℂ) ^ (p - 1) = (t : ℂ) ^ (p - 2) * (t : ℂ) := by
    rw [show p - 1 = (p - 2) + 1 by ring, Complex.cpow_add _ _ ht0, Complex.cpow_one]
  have hp0 : (t : ℂ) ^ p = (t : ℂ) ^ (p - 2) * (t : ℂ) ^ 2 := by
    calc (t : ℂ) ^ p = (t : ℂ) ^ ((p - 2) + ((2 : ℕ) : ℂ)) := by congr 1; push_cast; ring
      _ = (t : ℂ) ^ (p - 2) * (t : ℂ) ^ ((2 : ℕ) : ℂ) := Complex.cpow_add _ _ ht0
      _ = (t : ℂ) ^ (p - 2) * (t : ℂ) ^ 2 := by rw [Complex.cpow_natCast]
  have hode_res : deriv (deriv (besselPowerModeℂ α κ c₁ c₂)) t -
      ((α : ℂ) / (t : ℂ)) * deriv (besselPowerModeℂ α κ c₁ c₂) t +
      κ ^ 2 * besselPowerModeℂ α κ c₁ c₂ t = 0 := by
    rw [hderiv2.deriv, (hderiv1 t ⟨ht, hκt⟩).deriv, ← hp_α]
    dsimp only [besselPowerModeℂ]
    change (p * ((p - 1) * (t : ℂ) ^ (p - 2)) * F (κ * (t : ℂ)) +
        p * (t : ℂ) ^ (p - 1) * (deriv F (κ * (t : ℂ)) * κ) +
        (p * (t : ℂ) ^ (p - 1) * (deriv F (κ * (t : ℂ)) * κ) +
          (t : ℂ) ^ p * (deriv (deriv F) (κ * (t : ℂ)) * κ * κ))) -
      ((2 * p - 1) / (t : ℂ)) * (p * (t : ℂ) ^ (p - 1) * F (κ * (t : ℂ)) +
        (t : ℂ) ^ p * (deriv F (κ * (t : ℂ)) * κ)) +
      κ ^ 2 * ((t : ℂ) ^ p * F (κ * (t : ℂ))) = 0
    rw [hp0, hp1]
    have hscaled : (t : ℂ) ^ (p - 2) * ((κ * (t : ℂ)) ^ 2 * deriv (deriv F) (κ * (t : ℂ)) +
        (κ * (t : ℂ)) * deriv F (κ * (t : ℂ)) + ((κ * (t : ℂ)) ^ 2 - p ^ 2) * F (κ * (t : ℂ))) =
        0 := by rw [hodeF, mul_zero]
    field_simp [ht0]; linear_combination hscaled
  exact ⟨hcd, hode_res⟩

/-- Smoothness and 1D ODE for `bihypModeX1`: for $\lambda > 0$ and $x_1 > 0$,
$\varpi''(x_1) - \frac{\alpha_1}{x_1}\varpi'(x_1) + \lambda^2 \varpi(x_1) = 0$. -/
theorem bihypModeX1_smooth_and_ode (α₁ lam c₁ c₂ : ℝ) (hlam : 0 < lam) {x₁ : ℝ} (hx₁ : 0 < x₁) :
    ContDiffAt ℝ 2 (bihypModeX1 α₁ lam c₁ c₂) x₁ ∧
      deriv (deriv (bihypModeX1 α₁ lam c₁ c₂)) x₁ -
          (α₁ / x₁) * deriv (bihypModeX1 α₁ lam c₁ c₂) x₁ +
          lam ^ 2 * bihypModeX1 α₁ lam c₁ c₂ x₁ = 0 := by
  have hκt : (lam : ℂ) * (x₁ : ℂ) ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_mul]; exact Complex.ofReal_mem_slitPlane.mpr (mul_pos hlam hx₁)
  obtain ⟨hcd, hode⟩ := besselPowerModeℂ_smooth_and_ode α₁ (lam : ℂ) (c₁ : ℂ) (c₂ : ℂ) hx₁ hκt
  have hcd_re : ContDiffAt ℝ 2 (bihypModeX1 α₁ lam c₁ c₂) x₁ :=
    Complex.reCLM.contDiff.contDiffAt.comp x₁ hcd
  have hev_d1 : deriv (bihypModeX1 α₁ lam c₁ c₂) =ᶠ[𝓝 x₁]
      fun s ↦ (deriv (besselPowerModeℂ α₁ (lam : ℂ) (c₁ : ℂ) (c₂ : ℂ)) s).re := by
    filter_upwards [hcd.eventually (by norm_num)] with s hs
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      (hs.differentiableAt two_ne_zero).hasDerivAt).deriv
  have hd1_re : deriv (bihypModeX1 α₁ lam c₁ c₂) x₁ =
      (deriv (besselPowerModeℂ α₁ (lam : ℂ) (c₁ : ℂ) (c₂ : ℂ)) x₁).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x₁
      (hcd.differentiableAt two_ne_zero).hasDerivAt).deriv
  have hcd_d1 : DifferentiableAt ℝ (deriv (besselPowerModeℂ α₁ (lam : ℂ) (c₁ : ℂ) (c₂ : ℂ))) x₁ :=
    ((hcd.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const 1)
  have hd2_re : deriv (deriv (bihypModeX1 α₁ lam c₁ c₂)) x₁ =
      (deriv (deriv (besselPowerModeℂ α₁ (lam : ℂ) (c₁ : ℂ) (c₂ : ℂ))) x₁).re :=
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x₁ hcd_d1.hasDerivAt).congr_of_eventuallyEq
      hev_d1).deriv
  have hre := congrArg Complex.re hode
  simp only [Complex.zero_re, Complex.add_re, Complex.sub_re] at hre
  rw [show (((α₁ : ℂ) / (x₁ : ℂ)) * deriv (besselPowerModeℂ α₁ (lam : ℂ) (c₁ : ℂ) (c₂ : ℂ)) x₁).re =
      (α₁ / x₁) * (deriv (besselPowerModeℂ α₁ (lam : ℂ) (c₁ : ℂ) (c₂ : ℂ)) x₁).re by
    rw [← Complex.ofReal_div, Complex.re_ofReal_mul],
    show ((lam : ℂ) ^ 2 * besselPowerModeℂ α₁ (lam : ℂ) (c₁ : ℂ) (c₂ : ℂ) x₁).re =
      lam ^ 2 * (besselPowerModeℂ α₁ (lam : ℂ) (c₁ : ℂ) (c₂ : ℂ) x₁).re by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul], ← hd2_re, ← hd1_re] at hre
  exact ⟨hcd_re, hre⟩

/-- Smoothness and 1D ODE for `bihypModeX0`: $\Xi_\mu''(x_0) + \mu^2 \Xi_\mu(x_0) = 0$. -/
theorem bihypModeX0_smooth_and_ode (mu b₁ b₂ x₀ : ℝ) :
    ContDiff ℝ ⊤ (bihypModeX0 mu b₁ b₂) ∧
      deriv (deriv (bihypModeX0 mu b₁ b₂)) x₀ + mu ^ 2 * bihypModeX0 mu b₁ b₂ x₀ = 0 := by
  have hcd : ContDiff ℝ ⊤ (bihypModeX0 mu b₁ b₂) :=
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  have hd1 : ∀ s : ℝ, HasDerivAt (bihypModeX0 mu b₁ b₂)
      (-b₁ * mu * Real.sin (mu * s) + b₂ * mu * Real.cos (mu * s)) s := fun s ↦ by
    have hcos := ((Real.hasDerivAt_cos (mu * s)).comp s
      ((hasDerivAt_id' s).const_mul mu)).const_mul b₁
    have hsin := ((Real.hasDerivAt_sin (mu * s)).comp s
      ((hasDerivAt_id' s).const_mul mu)).const_mul b₂
    exact (hcos.add hsin).congr_deriv (by ring)
  have hfun : deriv (bihypModeX0 mu b₁ b₂) =
      fun s : ℝ ↦ -b₁ * mu * Real.sin (mu * s) + b₂ * mu * Real.cos (mu * s) :=
    funext fun s ↦ (hd1 s).deriv
  have hd2 : HasDerivAt (deriv (bihypModeX0 mu b₁ b₂))
      (-mu ^ 2 * bihypModeX0 mu b₁ b₂ x₀) x₀ := by
    rw [hfun]
    have hsin := ((Real.hasDerivAt_sin (mu * x₀)).comp x₀
      ((hasDerivAt_id' x₀).const_mul mu)).const_mul (-b₁ * mu)
    have hcos := ((Real.hasDerivAt_cos (mu * x₀)).comp x₀
      ((hasDerivAt_id' x₀).const_mul mu)).const_mul (b₂ * mu)
    exact (hsin.add hcos).congr_deriv (by dsimp [bihypModeX0]; ring)
  exact ⟨hcd, by rw [hd2.deriv]; ring⟩

private lemma contDiffAt_besselI_of_pos (p : ℝ) {u : ℝ} (hu : 0 < u) :
    ContDiffAt ℝ 2 (Real.besselI p) u := by
  have han : AnalyticAt ℂ (Complex.besselI (p : ℂ)) (u : ℂ) :=
    Complex.analyticOnNhd_besselI (p : ℂ) (u : ℂ) (Complex.ofReal_mem_slitPlane.mpr hu)
  have hcd_c : ContDiffAt ℝ 2 (Complex.besselI (p : ℂ)) (u : ℂ) :=
    han.contDiffAt.restrict_scalars ℝ
  have hcomp : ContDiffAt ℝ 2 (fun s : ℝ ↦ (Complex.besselI (p : ℂ) (s : ℂ)).re) u :=
    Complex.reCLM.contDiff.contDiffAt.comp u (hcd_c.comp u Complex.ofRealCLM.contDiff.contDiffAt)
  have heq : (fun s : ℝ ↦ (Complex.besselI (p : ℂ) (s : ℂ)).re) = Real.besselI p :=
    funext fun s ↦ Complex.besselI_ofReal_re p s
  rwa [heq] at hcomp

private lemma modifiedBessel_comb_ode (p a₁ a₂ : ℝ) {u : ℝ} (hu : 0 < u) :
    let F : ℝ → ℝ := fun w ↦ a₁ * Real.besselI p w + a₂ * Real.besselK p w
    ContDiffAt ℝ 2 F u ∧
      HasDerivAt F (a₁ * deriv (Real.besselI p) u + a₂ * deriv (Real.besselK p) u) u ∧
      HasDerivAt (deriv F)
        (a₁ * deriv (deriv (Real.besselI p)) u + a₂ * deriv (deriv (Real.besselK p)) u) u ∧
      u ^ 2 * deriv (deriv F) u + u * deriv F u - (u ^ 2 + p ^ 2) * F u = 0 := by
  intro F
  have hI_cd : ∀ w : ℝ, 0 < w → ContDiffAt ℝ 2 (Real.besselI p) w :=
    fun _ hw ↦ contDiffAt_besselI_of_pos p hw
  have hK_cd : ∀ w : ℝ, 0 < w → ContDiffAt ℝ 2 (Real.besselK p) w := fun _ hw ↦
    (contDiffOn_infty.mp (Real.contDiffOn_besselK_Ioi p) 2).contDiffAt (isOpen_Ioi.mem_nhds hw)
  have hF_cd : ContDiffAt ℝ 2 F u :=
    (contDiffAt_const.mul (hI_cd u hu)).add (contDiffAt_const.mul (hK_cd u hu))
  have hF1_of : ∀ w : ℝ, 0 < w →
      HasDerivAt F (a₁ * deriv (Real.besselI p) w + a₂ * deriv (Real.besselK p) w) w :=
    fun w hw ↦
      (((hI_cd w hw).differentiableAt two_ne_zero).hasDerivAt.const_mul a₁).add
        (((hK_cd w hw).differentiableAt two_ne_zero).hasDerivAt.const_mul a₂)
  have hev_deriv : deriv F =ᶠ[𝓝 u]
      fun w ↦ a₁ * deriv (Real.besselI p) w + a₂ * deriv (Real.besselK p) w := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with w hw using (hF1_of w hw).deriv
  have hI_d1 : DifferentiableAt ℝ (deriv (Real.besselI p)) u :=
    (((hI_cd u hu).fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const 1)
  have hK_d1 : DifferentiableAt ℝ (deriv (Real.besselK p)) u :=
    (((hK_cd u hu).fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const 1)
  have hF2 : HasDerivAt (deriv F)
      (a₁ * deriv (deriv (Real.besselI p)) u + a₂ * deriv (deriv (Real.besselK p)) u) u :=
    ((hI_d1.hasDerivAt.const_mul a₁).add (hK_d1.hasDerivAt.const_mul a₂)).congr_of_eventuallyEq
      hev_deriv
  have hodeI := Real.sq_mul_deriv_deriv_besselI_sub p hu.ne'
  have hodeK := Real.sq_mul_deriv_deriv_besselK_sub p hu
  have hodeF : u ^ 2 * deriv (deriv F) u + u * deriv F u - (u ^ 2 + p ^ 2) * F u = 0 := by
    rw [hF2.deriv, (hF1_of u hu).deriv]
    dsimp only [F]
    linear_combination a₁ * hodeI + a₂ * hodeK
  exact ⟨hF_cd, hF1_of u hu, hF2, hodeF⟩

private lemma modifiedBesselPowerMode_smooth_and_ode (α nu a₁ a₂ : ℝ) (hnu : 0 < nu) {t : ℝ}
    (ht : 0 < t) :
    let p : ℝ := (α + 1) / 2
    let g : ℝ → ℝ := fun s ↦ s ^ p * (a₁ * Real.besselI p (nu * s) + a₂ * Real.besselK p (nu * s))
    ContDiffAt ℝ 2 g t ∧
      deriv (deriv g) t - (α / t) * deriv g t - nu ^ 2 * g t = 0 := by
  intro p g
  let F : ℝ → ℝ := fun w ↦ a₁ * Real.besselI p w + a₂ * Real.besselK p w
  have hp_α : 2 * p - 1 = α := by dsimp [p]; ring
  have hpow_cd : ContDiffAt ℝ 2 (fun s : ℝ ↦ s ^ p) t := Real.contDiffAt_rpow_const_of_ne ht.ne'
  obtain ⟨hF_cd, hF1t, hF2t, hodeF⟩ := modifiedBessel_comb_ode p a₁ a₂ (mul_pos hnu ht)
  have hF_cd_comp : ContDiffAt ℝ 2 (fun s : ℝ ↦ F (nu * s)) t :=
    hF_cd.comp t (contDiff_const.mul contDiff_id).contDiffAt
  have hcd : ContDiffAt ℝ 2 g t := hpow_cd.mul hF_cd_comp
  have hderiv1 : ∀ s : ℝ, 0 < s →
      HasDerivAt g ((p * s ^ (p - 1)) * F (nu * s) + s ^ p * (deriv F (nu * s) * nu)) s := by
    intro s hs
    obtain ⟨_, hF1s, _, _⟩ := modifiedBessel_comb_ode p a₁ a₂ (mul_pos hnu hs)
    have hlin : HasDerivAt (fun u : ℝ ↦ nu * u) nu s := by
      simpa using (hasDerivAt_id' s).const_mul nu
    have hF1s' : HasDerivAt F (deriv F (nu * s)) (nu * s) := by rwa [hF1s.deriv]
    exact (Real.hasDerivAt_rpow_const (p := p) (Or.inl hs.ne')).mul (hF1s'.comp s hlin)
  have hev1 : deriv g =ᶠ[𝓝 t] fun s : ℝ ↦
      (p * s ^ (p - 1)) * F (nu * s) + s ^ p * (deriv F (nu * s) * nu) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs using (hderiv1 s hs).deriv
  have hlin_t : HasDerivAt (fun u : ℝ ↦ nu * u) nu t := by
    simpa using (hasDerivAt_id' t).const_mul nu
  have hcompF : HasDerivAt (fun u : ℝ ↦ F (nu * u)) (deriv F (nu * t) * nu) t := by
    have hF1t' : HasDerivAt F (deriv F (nu * t)) (nu * t) := by rwa [hF1t.deriv]
    exact hF1t'.comp t hlin_t
  have hcompF' : HasDerivAt (fun u : ℝ ↦ deriv F (nu * u)) (deriv (deriv F) (nu * t) * nu) t := by
    have hF2t' : HasDerivAt (deriv F) (deriv (deriv F) (nu * t)) (nu * t) := by rwa [hF2t.deriv]
    exact hF2t'.comp t hlin_t
  have hderiv2 : HasDerivAt (deriv g)
      ((p * ((p - 1) * t ^ (p - 2))) * F (nu * t) +
        (p * t ^ (p - 1)) * (deriv F (nu * t) * nu) +
        ((p * t ^ (p - 1)) * (deriv F (nu * t) * nu) +
          t ^ p * ((deriv (deriv F) (nu * t) * nu) * nu))) t := by
    have hpow_d := ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl ht.ne')).const_mul p)
      |>.congr_deriv (by rw [show p - 1 - 1 = p - 2 by ring])
    have htot : HasDerivAt (fun s : ℝ ↦ (p * s ^ (p - 1)) * F (nu * s) +
          s ^ p * (deriv F (nu * s) * nu)) _ t :=
      (hpow_d.mul hcompF).add
        ((Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).mul (hcompF'.mul_const nu))
    exact htot.congr_of_eventuallyEq hev1
  have hp1 : t ^ (p - 1) = t ^ (p - 2) * t := by
    rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add ht, Real.rpow_one]
  have hp0 : t ^ p = t ^ (p - 2) * t ^ 2 := by
    conv_lhs => rw [show p = (p - 2) + 2 by ring, Real.rpow_add ht]
    norm_num
  have hode_res : deriv (deriv g) t - (α / t) * deriv g t - nu ^ 2 * g t = 0 := by
    rw [hderiv2.deriv, (hderiv1 t ht).deriv, ← hp_α]
    dsimp only [g]
    change (p * ((p - 1) * t ^ (p - 2)) * F (nu * t) +
        p * t ^ (p - 1) * (deriv F (nu * t) * nu) +
        (p * t ^ (p - 1) * (deriv F (nu * t) * nu) +
          t ^ p * (deriv (deriv F) (nu * t) * nu * nu))) -
      ((2 * p - 1) / t) * (p * t ^ (p - 1) * F (nu * t) +
        t ^ p * (deriv F (nu * t) * nu)) -
      nu ^ 2 * (t ^ p * F (nu * t)) = 0
    rw [hp0, hp1]
    have hdiv : ((2 * p - 1) / t) * (p * (t ^ (p - 2) * t) * F (nu * t) +
        (t ^ (p - 2) * t ^ 2) * (deriv F (nu * t) * nu)) =
        (2 * p - 1) * (p * t ^ (p - 2) * F (nu * t) +
          t ^ (p - 2) * t * (deriv F (nu * t) * nu)) := by
      field_simp [ht.ne']
    rw [hdiv]
    have hscaled : t ^ (p - 2) * ((nu * t) ^ 2 * deriv (deriv F) (nu * t) +
        (nu * t) * deriv F (nu * t) - ((nu * t) ^ 2 + p ^ 2) * F (nu * t)) = 0 := by
      rw [hodeF, mul_zero]
    linear_combination hscaled
  exact ⟨hcd, hode_res⟩

/-- Smoothness and 1D ODE for `bihypModeX2`: whenever $\lambda \ne 0$ or $\mu \ne 0$ (so
$\nu = \sqrt{\lambda^2 + \mu^2} > 0$) and $x_2 > 0$,
$\Upsilon''(x_2) - \frac{\alpha_2}{x_2}\Upsilon'(x_2) -
(\lambda^2 + \mu^2)\Upsilon(x_2) = 0$. -/
theorem bihypModeX2_smooth_and_ode_of_ne_zero (α₂ lam mu a₁ a₂ : ℝ) (hν : lam ≠ 0 ∨ mu ≠ 0)
    {x₂ : ℝ} (hx₂ : 0 < x₂) :
    ContDiffAt ℝ 2 (bihypModeX2 α₂ lam mu a₁ a₂) x₂ ∧
      deriv (deriv (bihypModeX2 α₂ lam mu a₁ a₂)) x₂ -
          (α₂ / x₂) * deriv (bihypModeX2 α₂ lam mu a₁ a₂) x₂ -
          (lam ^ 2 + mu ^ 2) * bihypModeX2 α₂ lam mu a₁ a₂ x₂ = 0 := by
  have hsum_pos : 0 < lam ^ 2 + mu ^ 2 := by
    rcases hν with hlam | hmu
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hlam) (sq_nonneg mu)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg lam) (sq_pos_of_ne_zero hmu)
  have hnu_pos : 0 < Real.sqrt (lam ^ 2 + mu ^ 2) := Real.sqrt_pos.mpr hsum_pos
  have hnu_sq : Real.sqrt (lam ^ 2 + mu ^ 2) ^ 2 = lam ^ 2 + mu ^ 2 :=
    Real.sq_sqrt hsum_pos.le
  obtain ⟨hcd, hode⟩ := modifiedBesselPowerMode_smooth_and_ode α₂ (Real.sqrt (lam ^ 2 + mu ^ 2))
    a₁ a₂ hnu_pos hx₂
  rw [hnu_sq] at hode
  exact ⟨hcd, hode⟩

/-- Smoothness and 1D ODE for `bihypModeX2`: for $\lambda > 0$ and $x_2 > 0$,
$\Upsilon''(x_2) - \frac{\alpha_2}{x_2}\Upsilon'(x_2) -
(\lambda^2 + \mu^2)\Upsilon(x_2) = 0$. -/
theorem bihypModeX2_smooth_and_ode (α₂ lam mu a₁ a₂ : ℝ) (hlam : 0 < lam) {x₂ : ℝ} (hx₂ : 0 < x₂) :
    ContDiffAt ℝ 2 (bihypModeX2 α₂ lam mu a₁ a₂) x₂ ∧
      deriv (deriv (bihypModeX2 α₂ lam mu a₁ a₂)) x₂ -
          (α₂ / x₂) * deriv (bihypModeX2 α₂ lam mu a₁ a₂) x₂ -
          (lam ^ 2 + mu ^ 2) * bihypModeX2 α₂ lam mu a₁ a₂ x₂ = 0 :=
  bihypModeX2_smooth_and_ode_of_ne_zero α₂ lam mu a₁ a₂ (Or.inl hlam.ne') hx₂

private lemma partialDeriv_comp_coord {f : ℝ → ℝ} (i : Fin 3) {x : Vec3}
    (hf : DifferentiableAt ℝ f (x i)) :
    partialDeriv i (fun y : Vec3 ↦ f (y i)) x = deriv f (x i) ∧
      ∀ j : Fin 3, j ≠ i → partialDeriv j (fun y : Vec3 ↦ f (y i)) x = 0 := by
  refine ⟨?_, fun j hj ↦ ?_⟩
  · have h := partialDeriv_comp_real i hf (coordCLM3 i).differentiableAt
    have hcomp : partialDeriv i (fun y : Vec3 ↦ f (y i)) x =
        deriv f ((coordCLM3 i) x) * partialDeriv i (coordCLM3 i) x := h
    rw [hcomp]
    change deriv f (x i) * partialDeriv i (fun y : Vec3 ↦ y i) x = deriv f (x i)
    rw [partialDeriv_coord_same, mul_one]
  · have h := partialDeriv_comp_real j hf (coordCLM3 i).differentiableAt
    have hcomp : partialDeriv j (fun y : Vec3 ↦ f (y i)) x =
        deriv f ((coordCLM3 i) x) * partialDeriv j (coordCLM3 i) x := h
    rw [hcomp]
    change deriv f (x i) * partialDeriv j (fun y : Vec3 ↦ y i) x = 0
    rw [partialDeriv_coord_ne hj.symm, mul_zero]

private lemma partialDeriv_sep3 {g₁ g₀ g₂ : ℝ → ℝ} {y : Vec3}
    (hg₁ : DifferentiableAt ℝ g₁ (y 1)) (hg₀ : DifferentiableAt ℝ g₀ (y 0))
    (hg₂ : DifferentiableAt ℝ g₂ (y 2)) :
    let F : Vec3 → ℝ := fun z ↦ g₁ (z 1) * g₀ (z 0) * g₂ (z 2)
    partialDeriv 0 F y = g₁ (y 1) * deriv g₀ (y 0) * g₂ (y 2) ∧
      partialDeriv 1 F y = deriv g₁ (y 1) * g₀ (y 0) * g₂ (y 2) ∧
      partialDeriv 2 F y = g₁ (y 1) * g₀ (y 0) * deriv g₂ (y 2) := by
  intro F
  have d1 : DifferentiableAt ℝ (fun z : Vec3 ↦ g₁ (z 1)) y :=
    hg₁.comp y (coordCLM3 1).differentiableAt
  have d0 : DifferentiableAt ℝ (fun z : Vec3 ↦ g₀ (z 0)) y :=
    hg₀.comp y (coordCLM3 0).differentiableAt
  have d2 : DifferentiableAt ℝ (fun z : Vec3 ↦ g₂ (z 2)) y :=
    hg₂.comp y (coordCLM3 2).differentiableAt
  obtain ⟨h11, h1ne⟩ := partialDeriv_comp_coord 1 hg₁
  obtain ⟨h00, h0ne⟩ := partialDeriv_comp_coord 0 hg₀
  obtain ⟨h22, h2ne⟩ := partialDeriv_comp_coord 2 hg₂
  have step : ∀ i : Fin 3, partialDeriv i F y =
      (partialDeriv i (fun z : Vec3 ↦ g₁ (z 1)) y * g₀ (y 0) +
        g₁ (y 1) * partialDeriv i (fun z : Vec3 ↦ g₀ (z 0)) y) * g₂ (y 2) +
      (g₁ (y 1) * g₀ (y 0)) * partialDeriv i (fun z : Vec3 ↦ g₂ (z 2)) y := fun i ↦ by
    have hpd : partialDeriv i (fun z : Vec3 ↦ (g₁ (z 1) * g₀ (z 0)) * g₂ (z 2)) y =
        partialDeriv i (fun z : Vec3 ↦ g₁ (z 1) * g₀ (z 0)) y * g₂ (y 2) +
          (g₁ (y 1) * g₀ (y 0)) * partialDeriv i (fun z : Vec3 ↦ g₂ (z 2)) y :=
      partialDeriv_mul i (d1.mul d0) d2
    have hpd12 : partialDeriv i (fun z : Vec3 ↦ g₁ (z 1) * g₀ (z 0)) y =
        partialDeriv i (fun z : Vec3 ↦ g₁ (z 1)) y * g₀ (y 0) +
          g₁ (y 1) * partialDeriv i (fun z : Vec3 ↦ g₀ (z 0)) y :=
      partialDeriv_mul i d1 d0
    exact hpd.trans (by rw [hpd12])
  refine ⟨?_, ?_, ?_⟩
  · rw [step 0, h1ne 0 (by decide), h00, h2ne 0 (by decide)]; ring
  · rw [step 1, h11, h0ne 1 (by decide), h2ne 1 (by decide)]; ring
  · rw [step 2, h1ne 2 (by decide), h0ne 2 (by decide), h22]; ring

private lemma bihyperbolic_prod_ode {α₁ α₂ : ℝ} {f₁ f₀ f₂ : ℝ → ℝ} {x : Vec3}
    (hf₁ : ContDiffAt ℝ 2 f₁ (x 1)) (hf₀ : ContDiffAt ℝ 2 f₀ (x 0))
    (hf₂ : ContDiffAt ℝ 2 f₂ (x 2))
    {lam mu : ℝ}
    (hode1 : deriv (deriv f₁) (x 1) - (α₁ / x 1) * deriv f₁ (x 1) + lam ^ 2 * f₁ (x 1) = 0)
    (hode0 : deriv (deriv f₀) (x 0) + mu ^ 2 * f₀ (x 0) = 0)
    (hode2 : deriv (deriv f₂) (x 2) - (α₂ / x 2) * deriv f₂ (x 2) -
      (lam ^ 2 + mu ^ 2) * f₂ (x 2) = 0) :
    let h : Vec3 → ℝ := fun y ↦ f₁ (y 1) * f₀ (y 0) * f₂ (y 2)
    ContDiffAt ℝ 2 h x ∧
      (Δ h) x - (α₁ / x 1) * partialDeriv 1 h x - (α₂ / x 2) * partialDeriv 2 h x = 0 := by
  intro h
  have hh_cd : ContDiffAt ℝ 2 h x :=
    ((hf₁.comp x (coordCLM3 1).contDiff.contDiffAt).mul
      (hf₀.comp x (coordCLM3 0).contDiff.contDiffAt)).mul
      (hf₂.comp x (coordCLM3 2).contDiff.contDiffAt)
  have h1_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f₁ (y 1) :=
    (coordCLM3 1).continuous.continuousAt.preimage_mem_nhds
      ((hf₁.eventually (by norm_num)).mono fun _ hs ↦ hs.differentiableAt two_ne_zero)
  have h0_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f₀ (y 0) :=
    (coordCLM3 0).continuous.continuousAt.preimage_mem_nhds
      ((hf₀.eventually (by norm_num)).mono fun _ hs ↦ hs.differentiableAt two_ne_zero)
  have h2_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f₂ (y 2) :=
    (coordCLM3 2).continuous.continuousAt.preimage_mem_nhds
      ((hf₂.eventually (by norm_num)).mono fun _ hs ↦ hs.differentiableAt two_ne_zero)
  have hp0_ev : partialDeriv 0 h =ᶠ[𝓝 x] fun y ↦ f₁ (y 1) * deriv f₀ (y 0) * f₂ (y 2) := by
    filter_upwards [h1_diff, h0_diff, h2_diff] with y hy1 hy0 hy2
    exact (partialDeriv_sep3 hy1 hy0 hy2).1
  have hp1_ev : partialDeriv 1 h =ᶠ[𝓝 x] fun y ↦ deriv f₁ (y 1) * f₀ (y 0) * f₂ (y 2) := by
    filter_upwards [h1_diff, h0_diff, h2_diff] with y hy1 hy0 hy2
    exact (partialDeriv_sep3 hy1 hy0 hy2).2.1
  have hp2_ev : partialDeriv 2 h =ᶠ[𝓝 x] fun y ↦ f₁ (y 1) * f₀ (y 0) * deriv f₂ (y 2) := by
    filter_upwards [h1_diff, h0_diff, h2_diff] with y hy1 hy0 hy2
    exact (partialDeriv_sep3 hy1 hy0 hy2).2.2
  have hd1_da : DifferentiableAt ℝ (deriv f₁) (x 1) :=
    ((hf₁.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const 1)
  have hd0_da : DifferentiableAt ℝ (deriv f₀) (x 0) :=
    ((hf₀.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const 1)
  have hd2_da : DifferentiableAt ℝ (deriv f₂) (x 2) :=
    ((hf₂.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const 1)
  have hp00 : partialDeriv 0 (partialDeriv 0 h) x =
      f₁ (x 1) * deriv (deriv f₀) (x 0) * f₂ (x 2) := by
    rw [partialDeriv_congr_nhds 0 hp0_ev]
    exact (partialDeriv_sep3 (hf₁.differentiableAt two_ne_zero) hd0_da
      (hf₂.differentiableAt two_ne_zero)).1
  have hp11 : partialDeriv 1 (partialDeriv 1 h) x =
      deriv (deriv f₁) (x 1) * f₀ (x 0) * f₂ (x 2) := by
    rw [partialDeriv_congr_nhds 1 hp1_ev]
    exact (partialDeriv_sep3 hd1_da (hf₀.differentiableAt two_ne_zero)
      (hf₂.differentiableAt two_ne_zero)).2.1
  have hp22 : partialDeriv 2 (partialDeriv 2 h) x =
      f₁ (x 1) * f₀ (x 0) * deriv (deriv f₂) (x 2) := by
    rw [partialDeriv_congr_nhds 2 hp2_ev]
    exact (partialDeriv_sep3 (hf₁.differentiableAt two_ne_zero)
      (hf₀.differentiableAt two_ne_zero) hd2_da).2.2
  refine ⟨hh_cd, ?_⟩
  rw [laplacian_vec3_eq_add_second_partialDeriv hh_cd, hp00, hp11, hp22, hp1_ev.self_of_nhds,
    hp2_ev.self_of_nhds]
  linear_combination (f₀ (x 0) * f₂ (x 2)) * hode1 + (f₁ (x 1) * f₂ (x 2)) * hode0 +
    (f₁ (x 1) * f₀ (x 0)) * hode2

/-- Every separated Bessel–trigonometric mode `bihypMode` with $\lambda > 0$ is an
$(\alpha_1, \alpha_2)$-bihyperbolic harmonic potential on any simply connected open domain
$\Lambda \subset \{x \in \mathbb{R}^3 \mid x_1 > 0, x_2 > 0\}$. -/
theorem isBihyperbolicHarmonicPotential_bihypMode {α₁ α₂ lam mu c₁ c₂ b₁ b₂ a₁ a₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam : 0 < lam) {Λ : Set Vec3}
    (hΛ_open : IsOpen Λ) (hΛ_sc : IsSimplyConnected Λ) (hΛ_pos : ∀ x ∈ Λ, 0 < x 1 ∧ 0 < x 2) :
    IsBihyperbolicHarmonicPotential α₁ α₂ (bihypMode α₁ α₂ lam mu c₁ c₂ b₁ b₂ a₁ a₂) Λ := by
  have hpoint : ∀ x ∈ Λ, ContDiffAt ℝ 2 (bihypMode α₁ α₂ lam mu c₁ c₂ b₁ b₂ a₁ a₂) x ∧
      ((Δ (bihypMode α₁ α₂ lam mu c₁ c₂ b₁ b₂ a₁ a₂)) x -
        (α₁ / x 1) * partialDeriv 1 (bihypMode α₁ α₂ lam mu c₁ c₂ b₁ b₂ a₁ a₂) x -
        (α₂ / x 2) * partialDeriv 2 (bihypMode α₁ α₂ lam mu c₁ c₂ b₁ b₂ a₁ a₂) x = 0) := by
    intro x hx
    obtain ⟨h1_cd, h1_ode⟩ := bihypModeX1_smooth_and_ode α₁ lam c₁ c₂ hlam (hΛ_pos x hx).1
    obtain ⟨h0_cd, h0_ode⟩ := bihypModeX0_smooth_and_ode mu b₁ b₂ (x 0)
    obtain ⟨h2_cd, h2_ode⟩ := bihypModeX2_smooth_and_ode α₂ lam mu a₁ a₂ hlam (hΛ_pos x hx).2
    exact bihyperbolic_prod_ode h1_cd (h0_cd.contDiffAt.of_le (by simp)) h2_cd h1_ode h0_ode h2_ode
  exact ⟨hα₁, hα₂, hΛ_open, hΛ_sc, hΛ_pos,
    fun x hx ↦ (hpoint x hx).1.contDiffWithinAt,
    fun x hx ↦ (hpoint x hx).2⟩

private lemma partialDeriv_finset_sum {ι : Type*} (S : Finset ι) (f : ι → Vec3 → ℝ)
    {x : Vec3} (i : Fin 3) (hf : ∀ k ∈ S, DifferentiableAt ℝ (f k) x) :
    partialDeriv i (fun y ↦ ∑ k ∈ S, f k y) x = ∑ k ∈ S, partialDeriv i (f k) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
    have hs : ∀ k ∈ s, DifferentiableAt ℝ (f k) x :=
      fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    have hs_sum : DifferentiableAt ℝ (fun y ↦ ∑ k ∈ s, f k y) x :=
      DifferentiableAt.fun_sum hs
    simp only [Finset.sum_insert has]
    rw [show (fun y ↦ f a y + ∑ k ∈ s, f k y) = (fun y ↦ f a y + (fun z ↦ ∑ k ∈ s, f k z) y)
      from rfl, partialDeriv_add i ha hs_sum, ih hs]

private lemma isBihyperbolicPotentialOn_finset_sum {α₁ α₂ : ℝ} {ι : Type*} (S : Finset ι)
    (f : ι → Vec3 → ℝ) {Ω : Set Vec3} (hΩ : IsOpen Ω)
    (hf_cd : ∀ k ∈ S, ContDiffOn ℝ 2 (f k) Ω)
    (hf_pde : ∀ k ∈ S, IsBihyperbolicPotentialOn α₁ α₂ (f k) Ω) :
    ContDiffOn ℝ 2 (fun y ↦ ∑ k ∈ S, f k y) Ω ∧
      IsBihyperbolicPotentialOn α₁ α₂ (fun y ↦ ∑ k ∈ S, f k y) Ω := by
  have hsum_cd : ContDiffOn ℝ 2 (fun y ↦ ∑ k ∈ S, f k y) Ω :=
    ContDiffOn.sum fun k hk ↦ hf_cd k hk
  refine ⟨hsum_cd, fun x hx ↦ ?_⟩
  have hmem : Ω ∈ 𝓝 x := hΩ.mem_nhds hx
  have hdiff_k : ∀ k ∈ S, DifferentiableAt ℝ (f k) x := fun k hk ↦
    ((hf_cd k hk).contDiffAt hmem).differentiableAt two_ne_zero
  have hd_k : ∀ (i : Fin 3) (k : ι), k ∈ S →
      DifferentiableAt ℝ (partialDeriv i (f k)) x := fun i k hk ↦
    ((((hf_cd k hk).contDiffAt hmem).fderiv_right (by norm_num)).differentiableAt
      one_ne_zero).clm_apply (differentiableAt_const _)
  have hp_ev : ∀ i : Fin 3, partialDeriv i (fun y ↦ ∑ k ∈ S, f k y) =ᶠ[𝓝 x]
      fun y ↦ ∑ k ∈ S, partialDeriv i (f k) y := fun i ↦ by
    filter_upwards [hmem] with y hy
    exact partialDeriv_finset_sum S f i fun k hk ↦
      ((hf_cd k hk).contDiffAt (hΩ.mem_nhds hy)).differentiableAt two_ne_zero
  have hpp : ∀ i : Fin 3, partialDeriv i (partialDeriv i (fun y ↦ ∑ k ∈ S, f k y)) x =
      ∑ k ∈ S, partialDeriv i (partialDeriv i (f k)) x := fun i ↦ by
    rw [partialDeriv_congr_nhds i (hp_ev i),
      partialDeriv_finset_sum S (fun k y ↦ partialDeriv i (f k) y) i (fun k hk ↦ hd_k i k hk)]
  have hlap_sum : (Δ (fun y ↦ ∑ k ∈ S, f k y)) x = ∑ k ∈ S, (Δ (f k)) x := by
    rw [laplacian_vec3_eq_add_second_partialDeriv (hsum_cd.contDiffAt hmem),
      hpp 0, hpp 1, hpp 2]
    have hsum_lap : ∑ k ∈ S, (Δ (f k)) x = ∑ k ∈ S,
        (partialDeriv 0 (partialDeriv 0 (f k)) x + partialDeriv 1 (partialDeriv 1 (f k)) x +
          partialDeriv 2 (partialDeriv 2 (f k)) x) := Finset.sum_congr rfl fun k hk ↦
      laplacian_vec3_eq_add_second_partialDeriv ((hf_cd k hk).contDiffAt hmem)
    rw [hsum_lap, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hlap_sum, partialDeriv_finset_sum S f 1 hdiff_k, partialDeriv_finset_sum S f 2 hdiff_k]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun k hk ↦ hf_pde k hk x hx

/-- Every finite superposition `bihypModeSum` over $S \subset \mathbb{Z}$ with $\lambda > 0$ is
an $(\alpha_1, \alpha_2)$-bihyperbolic harmonic potential on any simply connected open domain
$\Lambda \subset \{x \in \mathbb{R}^3 \mid x_1 > 0, x_2 > 0\}$. -/
theorem isBihyperbolicHarmonicPotential_bihypModeSum {α₁ α₂ lam c₁ c₂ : ℝ}
    {b₁ b₂ a₁ a₂ : ℤ → ℝ} (S : Finset ℤ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam : 0 < lam)
    {Λ : Set Vec3} (hΛ_open : IsOpen Λ) (hΛ_sc : IsSimplyConnected Λ)
    (hΛ_pos : ∀ x ∈ Λ, 0 < x 1 ∧ 0 < x 2) :
    IsBihyperbolicHarmonicPotential α₁ α₂ (bihypModeSum α₁ α₂ lam c₁ c₂ b₁ b₂ a₁ a₂ S) Λ := by
  have heq : bihypModeSum α₁ α₂ lam c₁ c₂ b₁ b₂ a₁ a₂ S =
      fun x ↦ ∑ mu ∈ S, bihypMode α₁ α₂ lam (mu : ℝ) c₁ c₂ (b₁ mu) (b₂ mu) (a₁ mu) (a₂ mu) x := by
    ext x; simp [bihypModeSum, bihypMode, Finset.mul_sum, mul_assoc]
  rw [heq]
  have hmode := fun (mu : ℤ) (_ : mu ∈ S) ↦
    isBihyperbolicHarmonicPotential_bihypMode hα₁ hα₂ hlam hΛ_open hΛ_sc hΛ_pos
      (mu := (mu : ℝ)) (c₁ := c₁) (c₂ := c₂) (b₁ := b₁ mu) (b₂ := b₂ mu)
      (a₁ := a₁ mu) (a₂ := a₂ mu)
  obtain ⟨hcd, hpde⟩ := isBihyperbolicPotentialOn_finset_sum S
    (fun mu ↦ bihypMode α₁ α₂ lam (mu : ℝ) c₁ c₂ (b₁ mu) (b₂ mu) (a₁ mu) (a₂ mu)) hΛ_open
    (fun mu hmu ↦ (hmode mu hmu).2.2.2.2.2.1)
    (fun mu hmu ↦ (hmode mu hmu).2.2.2.2.2.2)
  exact ⟨hα₁, hα₂, hΛ_open, hΛ_sc, hΛ_pos, hcd, hpde⟩

private lemma partialDeriv_hasFDerivAt2_vec3 {f : Vec3 → ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin 3) :
    HasFDerivAt (partialDeriv i f)
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).comp
        (fderiv ℝ (fderiv ℝ f) x)) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (le_refl (1 + 1 : WithTop ℕ∞))).differentiableAt one_ne_zero
  exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt.comp x
    hfd.hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Locally uniform $C^2$ limit theorem for $(\alpha_1, \alpha_2)$-bihyperbolic harmonic
potentials: if a sequence of $C^2$ solutions `hSeq n` of the $(\alpha_1, \alpha_2)$-bihyperbolic
PDE converges pointwise to `h` on open simply connected $\Lambda \subset \{x_1 > 0, x_2 > 0\}$,
with first and second Fréchet derivatives converging locally uniformly on $\Lambda$ to `h1` and
`h2`, then `h` is $C^2$ on $\Lambda$ and is an $(\alpha_1, \alpha_2)$-bihyperbolic harmonic
potential on $\Lambda$. -/
theorem isBihyperbolicHarmonicPotential_limit {α₁ α₂ : ℝ} {hSeq : ℕ → Vec3 → ℝ} {h : Vec3 → ℝ}
    {h1 : Vec3 → (Vec3 →L[ℝ] ℝ)} {h2 : Vec3 → (Vec3 →L[ℝ] (Vec3 →L[ℝ] ℝ))} {Λ : Set Vec3}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hΛ_open : IsOpen Λ)
    (hΛ_sc : IsSimplyConnected Λ) (hΛ_pos : ∀ x ∈ Λ, 0 < x 1 ∧ 0 < x 2)
    (hseq_sol : ∀ n : ℕ, ContDiffOn ℝ 2 (hSeq n) Λ ∧ IsBihyperbolicPotentialOn α₁ α₂ (hSeq n) Λ)
    (hconv0 : ∀ x ∈ Λ, Tendsto (fun n ↦ hSeq n x) atTop (𝓝 (h x)))
    (hconv1 : TendstoLocallyUniformlyOn (fun n x ↦ fderiv ℝ (hSeq n) x) h1 atTop Λ)
    (hconv2 : TendstoLocallyUniformlyOn (fun n x ↦ fderiv ℝ (fderiv ℝ (hSeq n)) x) h2 atTop Λ) :
    IsBihyperbolicHarmonicPotential α₁ α₂ h Λ := by
  have hh1 : ∀ x ∈ Λ, HasFDerivAt h (h1 x) x := fun x hx ↦
    hasFDerivAt_of_tendstoLocallyUniformlyOn hΛ_open hconv1
      (fun n y hy ↦ (((hseq_sol n).1.contDiffAt (hΛ_open.mem_nhds hy)).differentiableAt
        two_ne_zero).hasFDerivAt) hconv0 hx
  have hh2 : ∀ x ∈ Λ, HasFDerivAt h1 (h2 x) x := fun x hx ↦
    hasFDerivAt_of_tendstoLocallyUniformlyOn hΛ_open hconv2
      (fun n y hy ↦ (((hseq_sol n).1.contDiffAt (hΛ_open.mem_nhds hy)).fderiv_right
        (le_refl (1 + 1 : WithTop ℕ∞))).differentiableAt one_ne_zero |>.hasFDerivAt)
      (fun y hy ↦ hconv1.tendsto_at hy) hx
  have hh2_cont : ContinuousOn h2 Λ := hconv2.continuousOn
    (Filter.Frequently.of_forall fun n y hy ↦
      ((((hseq_sol n).1.contDiffAt (hΛ_open.mem_nhds hy)).fderiv_right
        (le_refl (1 + 1 : WithTop ℕ∞))).fderiv_right
        (le_refl (0 + 1 : WithTop ℕ∞))).continuousAt.continuousWithinAt)
  have hh_cd : ContDiffOn ℝ 2 h Λ := fun x hx ↦ by
    have h0 : ContDiffAt ℝ 0 h2 x := contDiffAt_zero.mpr ⟨Λ, hΛ_open.mem_nhds hx, hh2_cont⟩
    have h1_cd : ContDiffAt ℝ 1 h1 x := by
      rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num]
      exact (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr
        ⟨h2, ⟨Λ, hΛ_open.mem_nhds hx, hh2⟩, by rwa [Nat.cast_zero]⟩
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num]
    exact ((contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
      ⟨h1, ⟨Λ, hΛ_open.mem_nhds hx, hh1⟩, by rwa [Nat.cast_one]⟩).contDiffWithinAt
  refine ⟨hα₁, hα₂, hΛ_open, hΛ_sc, hΛ_pos, hh_cd, fun x hx ↦ ?_⟩
  have hp1_tend : ∀ i : Fin 3,
      Tendsto (fun n ↦ partialDeriv i (hSeq n) x) atTop (𝓝 (partialDeriv i h x)) := fun i ↦ by
    rw [partialDeriv_def, (hh1 x hx).fderiv]
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.tendsto
      (h1 x)).comp (hconv1.tendsto_at hx)
  have hp2_tend : ∀ i : Fin 3,
      Tendsto (fun n ↦ partialDeriv i (partialDeriv i (hSeq n)) x) atTop
        (𝓝 (partialDeriv i (partialDeriv i h) x)) := fun i ↦ by
    have hev : partialDeriv i h =ᶠ[𝓝 x] fun y ↦ h1 y (EuclideanSpace.single i 1) := by
      filter_upwards [hΛ_open.mem_nhds hx] with y hy using by
        rw [partialDeriv_def, (hh1 y hy).fderiv]
    have hp2_eq : partialDeriv i (partialDeriv i h) x =
        h2 x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
      rw [partialDeriv_def, (((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i 1)).hasFDerivAt.comp x (hh2 x hx)).congr_of_eventuallyEq
          hev).fderiv]; rfl
    have hev_n (n : ℕ) : partialDeriv i (partialDeriv i (hSeq n)) x =
        fderiv ℝ (fderiv ℝ (hSeq n)) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) := by
      rw [partialDeriv_def,
        (partialDeriv_hasFDerivAt2_vec3 ((hseq_sol n).1.contDiffAt (hΛ_open.mem_nhds hx)) i).fderiv]
      rfl
    rw [hp2_eq]; simp_rw [hev_n]
    exact (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
      (ContinuousLinearMap.apply ℝ (Vec3 →L[ℝ] ℝ)
        (EuclideanSpace.single i 1)).continuous).tendsto (h2 x)).comp (hconv2.tendsto_at hx)
  have hlap_tend : Tendsto (fun n ↦ (Δ (hSeq n)) x) atTop (𝓝 ((Δ h) x)) := by
    have heq_n : ∀ n : ℕ, (Δ (hSeq n)) x =
        partialDeriv 0 (partialDeriv 0 (hSeq n)) x +
          partialDeriv 1 (partialDeriv 1 (hSeq n)) x +
          partialDeriv 2 (partialDeriv 2 (hSeq n)) x := fun n ↦
      laplacian_vec3_eq_add_second_partialDeriv ((hseq_sol n).1.contDiffAt (hΛ_open.mem_nhds hx))
    have heq_h : (Δ h) x = partialDeriv 0 (partialDeriv 0 h) x +
        partialDeriv 1 (partialDeriv 1 h) x + partialDeriv 2 (partialDeriv 2 h) x :=
      laplacian_vec3_eq_add_second_partialDeriv (hh_cd.contDiffAt (hΛ_open.mem_nhds hx))
    rw [heq_h]
    exact (((hp2_tend 0).add (hp2_tend 1)).add (hp2_tend 2)).congr fun n ↦ (heq_n n).symm
  have hpde_tend : Tendsto (fun n ↦ (Δ (hSeq n)) x - (α₁ / x 1) * partialDeriv 1 (hSeq n) x -
        (α₂ / x 2) * partialDeriv 2 (hSeq n) x) atTop
      (𝓝 ((Δ h) x - (α₁ / x 1) * partialDeriv 1 h x - (α₂ / x 2) * partialDeriv 2 h x)) :=
    (hlap_tend.sub ((hp1_tend 1).const_mul (α₁ / x 1))).sub ((hp1_tend 2).const_mul (α₂ / x 2))
  exact tendsto_nhds_unique hpde_tend
    (tendsto_const_nhds.congr fun n ↦ ((hseq_sol n).2 x hx).symm)

/-- Bilateral Fourier–Bessel series theorem (`Bryukhov-arXiv-15Sep26-3D.tex`, Theorem 1,
lines 862–877): if `0 < α₁`, `0 < α₂`, `0 < lam` on a simply connected open domain
$\Lambda \subset \{x \in \mathbb{R}^3 \mid x_1 > 0, x_2 > 0\}$, the symmetric partial sums
$S_N(x) = \sum_{\mu = -N}^N \dots$ converge pointwise to `h` on $\Lambda$, and first and second
Fréchet derivatives converge locally uniformly on $\Lambda$ to `h1` and `h2`, then `h` is an
$(\alpha_1, \alpha_2)$-bihyperbolic harmonic potential on $\Lambda$. -/
theorem isBihyperbolicHarmonicPotential_bihypMode_tsum {α₁ α₂ lam c₁ c₂ : ℝ}
    {b₁ b₂ a₁ a₂ : ℤ → ℝ} {h : Vec3 → ℝ}
    {h1 : Vec3 → (Vec3 →L[ℝ] ℝ)} {h2 : Vec3 → (Vec3 →L[ℝ] (Vec3 →L[ℝ] ℝ))} {Λ : Set Vec3}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam : 0 < lam)
    (hΛ_open : IsOpen Λ) (hΛ_sc : IsSimplyConnected Λ) (hΛ_pos : ∀ x ∈ Λ, 0 < x 1 ∧ 0 < x 2)
    (hconv0 : ∀ x ∈ Λ, Tendsto (fun N : ℕ ↦
      bihypModeSum α₁ α₂ lam c₁ c₂ b₁ b₂ a₁ a₂ (Finset.Icc (-(N : ℤ)) (N : ℤ)) x)
      atTop (𝓝 (h x)))
    (hconv1 : TendstoLocallyUniformlyOn (fun N : ℕ ↦ fun x ↦
      fderiv ℝ (bihypModeSum α₁ α₂ lam c₁ c₂ b₁ b₂ a₁ a₂ (Finset.Icc (-(N : ℤ)) (N : ℤ))) x)
      h1 atTop Λ)
    (hconv2 : TendstoLocallyUniformlyOn (fun N : ℕ ↦ fun x ↦
      fderiv ℝ (fderiv ℝ
        (bihypModeSum α₁ α₂ lam c₁ c₂ b₁ b₂ a₁ a₂ (Finset.Icc (-(N : ℤ)) (N : ℤ)))) x)
      h2 atTop Λ) :
    IsBihyperbolicHarmonicPotential α₁ α₂ h Λ := by
  refine isBihyperbolicHarmonicPotential_limit hα₁ hα₂ hΛ_open hΛ_sc hΛ_pos
    (fun N ↦ ?_) hconv0 hconv1 hconv2
  have hS := isBihyperbolicHarmonicPotential_bihypModeSum (Finset.Icc (-(N : ℤ)) (N : ℤ))
    hα₁ hα₂ hlam hΛ_open hΛ_sc hΛ_pos (c₁ := c₁) (c₂ := c₂)
    (b₁ := b₁) (b₂ := b₂) (a₁ := a₁) (a₂ := a₂)
  exact ⟨hS.2.2.2.2.2.1, hS.2.2.2.2.2.2⟩

/-- Witness that at $\breve{\lambda} = 0$ and $\breve{\mu} = 0$ (so $\breve{\nu} =
\sqrt{0^2 + 0^2} = 0$), for every $\alpha_2 > 0$ and $x_2 \in \mathbb{R}$, the modified Bessel
$I$-branch `bihypModeX2 α₂ 0 0 a₁ 0 x₂` vanishes identically (since $I_{(\alpha_2 + 1)/2}(0) = 0$)
and the Macdonald integral defining $K_{(\alpha_2 + 1)/2}(\breve{\nu} x_2)$ diverges
(`¬ Real.BesselKIntegrable ((α₂ + 1) / 2) (Real.sqrt (0 ^ 2 + 0 ^ 2) * x₂)`). -/
theorem bihypModeX2_zero_nu_singular :
    (∀ α₂ a₁ x₂ : ℝ, 0 < α₂ → bihypModeX2 α₂ 0 0 a₁ 0 x₂ = 0) ∧
      (∀ α₂ x₂ : ℝ, ¬ Real.BesselKIntegrable ((α₂ + 1) / 2)
        (Real.sqrt ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) * x₂)) := by
  refine ⟨fun α₂ a₁ x₂ hα₂ ↦ ?_, fun α₂ x₂ ↦ ?_⟩
  · rw [bihypModeX2_def]
    have hord : (α₂ + 1) / 2 ≠ 0 := by linarith
    simp [Real.besselI_zero, hord]
  · have hnu : Real.sqrt ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) * x₂ = 0 := by simp
    rw [hnu]
    exact Real.not_besselKIntegrable_of_nonpos _ le_rfl

/-- Witness that at $\lambda = 0$ and $\alpha_1 = 1 > 0$, the regular Bessel $J$-branch
`bihypModeX1 1 0 c₁ 0` vanishes identically (since $J_1(0) = 0$ while $Y_1$ is singular at $0$),
whereas the true $\lambda = 0$ ODE solution $x_1 \mapsto x_1^2$ is nonzero for every
$x_1 > 0$. -/
theorem bihypModeX1_zero_lambda_vanishes :
    (∀ c₁ x₁ : ℝ, bihypModeX1 1 0 c₁ 0 x₁ = 0) ∧
      ((0 : ℝ) < 1 ∧ ∀ t : ℝ, 0 < t →
        let f : ℝ → ℝ := fun s ↦ s ^ 2
        deriv (deriv f) t - (1 / t) * deriv f t + 0 ^ 2 * f t = 0 ∧ f t ≠ 0) := by
  refine ⟨fun c₁ x₁ ↦ ?_, one_pos, fun t ht ↦ ?_⟩
  · have hJ : Complex.besselJ 1 0 = 0 := by rw [Complex.besselJ_def]; simp
    simp [bihypModeX1, besselPowerModeℂ, hJ]
  · intro f
    have hf_d : deriv f = fun s : ℝ ↦ 2 * s := funext fun s ↦ by
      have hd : HasDerivAt f (2 * s) s :=
        (hasDerivAt_pow 2 s).congr_deriv (by simp [mul_comm])
      exact hd.deriv
    have hf_dd : deriv (deriv f) t = 2 := by
      rw [hf_d]
      have hd : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t :=
        ((hasDerivAt_id' t).const_mul 2).congr_deriv (mul_one 2)
      exact hd.deriv
    refine ⟨?_, pow_ne_zero 2 ht.ne'⟩
    rw [hf_dd, hf_d]
    dsimp only [f]
    field_simp [ht.ne']
    ring

/-- Witness that for $\alpha_1 = 2 > 0$, $\lambda = -1 < 0$, and $x_1 = 1 > 0$, the separated
complex Bessel mode `besselPowerModeℂ 2 ((-1 : ℝ) : ℂ) 1 0 1` has strictly nonzero imaginary part
(because $\lambda x_1 = -1 < 0$ lies on the branch cut of $z^{3/2}$), so Theorem 1 requires
$\breve{\lambda} > 0$ (or taking $\mathrm{Re}$) for real-valued separated modes. -/
theorem bihypModeX1_neg_lambda_not_real_witness :
    (0 : ℝ) < 2 ∧ (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧
      (besselPowerModeℂ 2 ((-1 : ℝ) : ℂ) 1 0 1).im ≠ 0 := by
  refine ⟨by norm_num, by norm_num, one_pos, ?_⟩
  have hval : besselPowerModeℂ 2 ((-1 : ℝ) : ℂ) 1 0 1 =
      Complex.besselJ (3 / 2 : ℂ) (-1) := by
    rw [besselPowerModeℂ_def]
    norm_num
  have hrec : Complex.besselJ (3 / 2 : ℂ) (-1) =
      (-1 : ℂ)⁻¹ * Complex.besselJ (1 / 2 : ℂ) (-1) - Complex.besselJ (-1 / 2 : ℂ) (-1) := by
    have h := Complex.two_mul_self_mul_besselJ (1 / 2 : ℂ) (-1)
    rw [show 2 * (1 / 2 : ℂ) = 1 by norm_num, one_mul,
      show (1 / 2 : ℂ) - 1 = (-1 / 2 : ℂ) by norm_num,
      show (1 / 2 : ℂ) + 1 = (3 / 2 : ℂ) by norm_num] at h
    rw [show (-1 : ℂ)⁻¹ = -1 by norm_num]
    rw [h]
    ring
  have hcpow_pos_half : ((-1 : ℂ) / 2) ^ (1 / 2 : ℂ) =
      Complex.I * ((1 / 2 : ℂ) ^ (1 / 2 : ℂ)) := by
    have hneg_eq : ((-1 : ℂ) / 2) = ((-1 / 2 : ℝ) : ℂ) := by norm_num
    have hpos_eq : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hneg_eq, hpos_eq,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by norm_num)),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by norm_num))]
    have hlog : Complex.log ((-1 / 2 : ℝ) : ℂ) =
        Complex.log ((1 / 2 : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by
      have harg1 : ((-1 / 2 : ℝ) : ℂ).arg = Real.pi := Complex.arg_ofReal_of_neg (by norm_num)
      have harg2 : ((1 / 2 : ℝ) : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg (by norm_num)
      apply Complex.ext
      · simp [Complex.log_re]
      · rw [Complex.log_im, Complex.add_im, Complex.log_im, Complex.mul_im, harg1, harg2]
        simp
    have hexp_pi : Complex.exp ((Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ)) = Complex.I := by
      have harg_pi : (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) =
          ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg_pi, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [hlog, add_mul, Complex.exp_add, hexp_pi, mul_comm]
  have hcpow_neg_half : ((-1 : ℂ) / 2) ^ (-1 / 2 : ℂ) =
      -Complex.I * ((1 / 2 : ℂ) ^ (-1 / 2 : ℂ)) := by
    have hlhs : ((-1 : ℂ) / 2) ^ (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) ^ ((-1 / 2 : ℝ) : ℂ) := by
      norm_num
    have hrhs : (1 / 2 : ℂ) ^ (-1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) ^ ((-1 / 2 : ℝ) : ℂ) := by
      norm_num
    rw [hlhs, hrhs, Complex.cpow_ofReal, Complex.cpow_ofReal,
      Complex.arg_ofReal_of_neg (by norm_num), Complex.arg_ofReal_of_nonneg (by norm_num)]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div, abs_one, abs_two,
      zero_mul, Real.cos_zero, Real.sin_zero, Complex.ofReal_zero, add_zero,
      Complex.ofReal_one, mul_one]
    rw [show Real.pi * (-1 / 2 : ℝ) = -(Real.pi / 2) by ring, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [mul_comm]
  have hJ_pos_half : Complex.besselJ (1 / 2 : ℂ) (-1) =
      Complex.I * (Real.besselJ (1 / 2) 1 : ℂ) := by
    have hJ1 : (Real.besselJ (1 / 2) 1 : ℂ) = Complex.besselJ (1 / 2 : ℂ) 1 := by
      simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
        Real.ofReal_besselJ_of_pos (1 / 2) one_pos
    rw [hJ1, Complex.besselJ_def]
    dsimp only
    rw [hcpow_pos_half, mul_assoc]
    have hsq : -((-1 : ℂ) / 2) ^ 2 = -((1 : ℂ) / 2) ^ 2 := by norm_num
    rw [hsq]
  have hJ_neg_half : Complex.besselJ (-1 / 2 : ℂ) (-1) =
      -Complex.I * (Real.besselJ (-1 / 2) 1 : ℂ) := by
    have hJ1 : (Real.besselJ (-1 / 2) 1 : ℂ) = Complex.besselJ (-1 / 2 : ℂ) 1 := by
      simpa only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one,
        Complex.ofReal_ofNat] using Real.ofReal_besselJ_of_pos (-1 / 2) one_pos
    rw [hJ1, Complex.besselJ_def]
    dsimp only
    rw [hcpow_neg_half, mul_assoc]
    have hsq : -((-1 : ℂ) / 2) ^ 2 = -((1 : ℂ) / 2) ^ 2 := by norm_num
    rw [hsq]
  rw [hval, hrec, hJ_pos_half, hJ_neg_half,
    Real.besselJ_one_half one_pos, Real.besselJ_neg_one_half one_pos]
  have him : ((-1 : ℂ)⁻¹ * (Complex.I * ((Real.sqrt (2 / (Real.pi * 1)) * Real.sin 1 : ℝ) : ℂ)) -
      -Complex.I * ((Real.sqrt (2 / (Real.pi * 1)) * Real.cos 1 : ℝ) : ℂ)).im =
      Real.sqrt (2 / (Real.pi * 1)) * (Real.cos 1 - Real.sin 1) := by
    simp only [inv_neg, inv_one, neg_mul, one_mul, Complex.sub_im, Complex.neg_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_add]
    ring
  rw [him]
  have hsqrt : 0 < Real.sqrt (2 / (Real.pi * 1)) := Real.sqrt_pos.mpr (by positivity)
  have hsin_gt : 5 / 6 < Real.sin 1 := by
    have h := Real.sin_gt_sub_cube (x := 1) one_pos
    linarith
  have hcos_lt : Real.cos 1 < 5 / 6 := by
    have h := Real.cos_one_le
    linarith
  have hdiff : Real.cos 1 - Real.sin 1 < 0 := by linarith
  exact (mul_neg_of_pos_of_neg hsqrt hdiff).ne

/-- Explicit universal-negation disproof for `bihypModeX1_neg_lambda_not_real_witness`: without
restricting $\breve{\lambda} > 0$ (or taking $\mathrm{Re}$), the separated complex $x_1$-mode
`besselPowerModeℂ α (lam : ℂ) (c₁ : ℂ) (c₂ : ℂ) t` is not real-valued for all $\alpha > 0$,
$\lambda < 0$, $c_1, c_2 \in \mathbb{R}$, and $t > 0$. -/
theorem not_theorem1_bessel_neg_lambda_always_real :
    ¬ ∀ (α lam c₁ c₂ t : ℝ), 0 < α → lam < 0 → 0 < t →
      (besselPowerModeℂ α (lam : ℂ) (c₁ : ℂ) (c₂ : ℂ) t).im = 0 := by
  intro H
  obtain ⟨hα, hlam, ht, hne⟩ := bihypModeX1_neg_lambda_not_real_witness
  have him := H 2 (-1) 1 0 1 hα hlam ht
  simp only [Complex.ofReal_one, Complex.ofReal_zero] at him
  exact hne him

/-- Non-vacuity witness for $\alpha_2$-hyperbolic harmonic potentials and $\beta$-modified harmonic
functions (`IsHyperbolicHarmonicPotential` and `IsModifiedHarmonicFunction`, Section 3,
`Bryukhov-arXiv-15Sep26-3D.tex` lines 966–987): on the open simply connected upper half-space
$\Lambda = \{x \in \mathbb{R}^3 \mid 0 < x_2\}$, $h_1(x) = x_0^2 + x_2^2$ satisfies
`IsHyperbolicHarmonicPotential 2 h₁ Λ` with $h_1(1, 0, 1) \ne h_1(0, 0, 1)$, and
$h_2(x) = 3 x_0^2 - x_2^2$ satisfies `IsModifiedHarmonicFunction 2 h₂ Λ` with
$h_2(1, 0, 1) \ne h_2(0, 0, 1)$. -/
theorem hyperbolic_and_modified_harmonic_witness :
    let Λ : Set Vec3 := {x : Vec3 | 0 < x 2}
    let h₁ : Vec3 → ℝ := fun x ↦ x 0 ^ 2 + x 2 ^ 2
    let h₂ : Vec3 → ℝ := fun x ↦ 3 * x 0 ^ 2 - x 2 ^ 2
    IsOpen Λ ∧ IsSimplyConnected Λ ∧
      IsHyperbolicHarmonicPotential 2 h₁ Λ ∧ h₁ (vec3 1 0 1) ≠ h₁ (vec3 0 0 1) ∧
      IsModifiedHarmonicFunction 2 h₂ Λ ∧ h₂ (vec3 1 0 1) ≠ h₂ (vec3 0 0 1) := by
  intro Λ h₁ h₂
  have hΛ_open : IsOpen Λ := isOpen_lt continuous_const (coordCLM3 2).continuous
  have hΛ_conv : Convex ℝ Λ := fun x hx y hy a b ha hb hab ↦ by
    change 0 < (a • x + b • y) 2
    change 0 < x 2 at hx
    change 0 < y 2 at hy
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hy
    · have hau : 0 < a * x 2 := mul_pos ha' hx
      have hbv : 0 ≤ b * y 2 := mul_nonneg hb hy.le
      linarith
  have hΛ_ne : Λ.Nonempty := ⟨vec3 0 0 1, by simp [Λ]⟩
  have hΛ_sc : IsSimplyConnected Λ := by
    let : ContractibleSpace Λ := hΛ_conv.contractibleSpace hΛ_ne
    exact SimplyConnectedSpace.ofContractible Λ
  have hΛ_pos : ∀ x ∈ Λ, 0 < x 2 := fun x hx ↦ hx
  have hh₁_cd : ContDiff ℝ 2 h₁ :=
    ((coordCLM3 0).contDiff.pow 2).add ((coordCLM3 2).contDiff.pow 2)
  have hh₂_cd : ContDiff ℝ 2 h₂ :=
    (contDiff_const.mul ((coordCLM3 0).contDiff.pow 2)).sub ((coordCLM3 2).contDiff.pow 2)
  have hsq_p : ∀ i j : Fin 3, ∀ x : Vec3,
      partialDeriv i (fun y : Vec3 ↦ y j ^ 2) x = if j = i then 2 * x j else 0 := by
    intro i j x
    have hdiff : DifferentiableAt ℝ (fun y : Vec3 ↦ y j) x := (coordCLM3 j).differentiableAt
    have hpow : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ 2) (x j) := differentiableAt_pow 2
    have hd : deriv (fun t : ℝ ↦ t ^ 2) (x j) = 2 * x j := by
      rw [(hasDerivAt_pow 2 (x j)).deriv]; simp
    change partialDeriv i (fun y : Vec3 ↦ (fun t : ℝ ↦ t ^ 2) (y j)) x = _
    rw [partialDeriv_comp_real i hpow hdiff, hd, partialDeriv_coord]
    split_ifs <;> ring
  have hh₁_p : ∀ x : Vec3, partialDeriv 0 h₁ x = 2 * x 0 ∧ partialDeriv 1 h₁ x = 0 ∧
      partialDeriv 2 h₁ x = 2 * x 2 := fun x ↦ by
    have d0 : DifferentiableAt ℝ (fun y : Vec3 ↦ y 0 ^ 2) x :=
      ((coordCLM3 0).differentiableAt).pow 2
    have d2 : DifferentiableAt ℝ (fun y : Vec3 ↦ y 2 ^ 2) x :=
      ((coordCLM3 2).differentiableAt).pow 2
    refine ⟨?_, ?_, ?_⟩ <;>
    · change partialDeriv _ (fun y : Vec3 ↦ y 0 ^ 2 + y 2 ^ 2) x = _
      rw [partialDeriv_add _ d0 d2, hsq_p _ 0 x, hsq_p _ 2 x]
      simp
  have hh₂_p : ∀ x : Vec3, partialDeriv 0 h₂ x = 6 * x 0 ∧ partialDeriv 1 h₂ x = 0 ∧
      partialDeriv 2 h₂ x = -(2 * x 2) := fun x ↦ by
    have d0 : DifferentiableAt ℝ (fun y : Vec3 ↦ 3 * y 0 ^ 2) x :=
      (((coordCLM3 0).differentiableAt).pow 2).const_mul 3
    have d0' : DifferentiableAt ℝ (fun y : Vec3 ↦ y 0 ^ 2) x :=
      ((coordCLM3 0).differentiableAt).pow 2
    have d2 : DifferentiableAt ℝ (fun y : Vec3 ↦ y 2 ^ 2) x :=
      ((coordCLM3 2).differentiableAt).pow 2
    refine ⟨?_, ?_, ?_⟩
    · change partialDeriv 0 (fun y : Vec3 ↦ 3 * y 0 ^ 2 - y 2 ^ 2) x = 6 * x 0
      rw [partialDeriv_sub 0 d0 d2, partialDeriv_const_mul 0 3 d0', hsq_p 0 0 x, hsq_p 0 2 x]
      simp; ring
    · change partialDeriv 1 (fun y : Vec3 ↦ 3 * y 0 ^ 2 - y 2 ^ 2) x = 0
      rw [partialDeriv_sub 1 d0 d2, partialDeriv_const_mul 1 3 d0', hsq_p 1 0 x, hsq_p 1 2 x]
      simp
    · change partialDeriv 2 (fun y : Vec3 ↦ 3 * y 0 ^ 2 - y 2 ^ 2) x = -(2 * x 2)
      rw [partialDeriv_sub 2 d0 d2, partialDeriv_const_mul 2 3 d0', hsq_p 2 0 x, hsq_p 2 2 x]
      simp
  have hh₁_lap : ∀ x : Vec3, (Δ h₁) x = 4 := fun x ↦ by
    have hp0 : partialDeriv 0 h₁ = fun y : Vec3 ↦ 2 * y 0 := funext fun y ↦ (hh₁_p y).1
    have hp1 : partialDeriv 1 h₁ = fun _ : Vec3 ↦ 0 := funext fun y ↦ (hh₁_p y).2.1
    have hp2 : partialDeriv 2 h₁ = fun y : Vec3 ↦ 2 * y 2 := funext fun y ↦ (hh₁_p y).2.2
    have d0 : DifferentiableAt ℝ (fun y : Vec3 ↦ y 0) x := (coordCLM3 0).differentiableAt
    have d2 : DifferentiableAt ℝ (fun y : Vec3 ↦ y 2) x := (coordCLM3 2).differentiableAt
    rw [laplacian_vec3_eq_add_second_partialDeriv hh₁_cd.contDiffAt, hp0, hp1, hp2,
      partialDeriv_const_mul 0 2 d0, partialDeriv_coord_same, partialDeriv_const,
      partialDeriv_const_mul 2 2 d2, partialDeriv_coord_same]
    ring
  have hh₂_lap : ∀ x : Vec3, (Δ h₂) x = 4 := fun x ↦ by
    have hp0 : partialDeriv 0 h₂ = fun y : Vec3 ↦ 6 * y 0 := funext fun y ↦ (hh₂_p y).1
    have hp1 : partialDeriv 1 h₂ = fun _ : Vec3 ↦ 0 := funext fun y ↦ (hh₂_p y).2.1
    have hp2 : partialDeriv 2 h₂ = fun y : Vec3 ↦ -(2 * y 2) := funext fun y ↦ (hh₂_p y).2.2
    have d0 : DifferentiableAt ℝ (fun y : Vec3 ↦ y 0) x := (coordCLM3 0).differentiableAt
    have d2 : DifferentiableAt ℝ (fun y : Vec3 ↦ y 2) x := (coordCLM3 2).differentiableAt
    rw [laplacian_vec3_eq_add_second_partialDeriv hh₂_cd.contDiffAt, hp0, hp1, hp2,
      partialDeriv_const_mul 0 6 d0, partialDeriv_coord_same, partialDeriv_const,
      partialDeriv_neg 2 (fun y : Vec3 ↦ 2 * y 2) x,
      partialDeriv_const_mul 2 2 d2, partialDeriv_coord_same]
    ring
  have hh₁_hyp : IsHyperbolicHarmonicPotential 2 h₁ Λ := by
    refine ⟨by norm_num, hΛ_open, hΛ_sc, hΛ_pos, hh₁_cd.contDiffOn, fun x _ ↦ ?_⟩
    rw [hh₁_lap x, (hh₁_p x).2.2]
    ring
  have hh₂_mod : IsModifiedHarmonicFunction 2 h₂ Λ := by
    refine ⟨by norm_num, hΛ_open, hΛ_sc, hΛ_pos, hh₂_cd.contDiffOn, fun x _ ↦ ?_⟩
    rw [hh₂_lap x, (hh₂_p x).2.2]
    ring
  have h1_ne : h₁ (vec3 1 0 1) ≠ h₁ (vec3 0 0 1) := by
    dsimp only [h₁]
    simp only [vec3_apply_zero, vec3_apply_two]
    norm_num
  have h2_ne : h₂ (vec3 1 0 1) ≠ h₂ (vec3 0 0 1) := by
    dsimp only [h₂]
    simp only [vec3_apply_zero, vec3_apply_two]
    norm_num
  exact ⟨hΛ_open, hΛ_sc, hh₁_hyp, h1_ne, hh₂_mod, h2_ne⟩

end Papers.arxiv_2412_19536
