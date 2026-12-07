module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziluo Zhang, Shurui Yuan, Shigeyuki Komura,
   "Field Theory of Active Brownian Particles with Dry Friction", arXiv:2406.03817 (v2),
   https://arxiv.org/abs/2406.03817, DOI: https://doi.org/10.1088/1367-2630/ad748e. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03817.Model
import Papers.arxiv_2406_03817.PropagatorFourier
public import Papers.arxiv_2406_03817.OneDimDiffusion
public import Papers.arxiv_2406_03817.TwoDimDiffusion
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Active Brownian Particles with Dry Friction

Formalizes Section 5 (`sec:abp`) and Appendix A.2 (`app:observables_abp`) of Ziluo Zhang, Shurui
Yuan, and Shigeyuki Komura, *Field Theory of Active Brownian Particles with Dry Friction*
(`arXiv:2406.03817v2`).

## Main declarations

- `abpFreeOp1D`, `abpDryFrictionOp1D`, `abpSelfPropulsionOp1D`: the 1D-projected active Brownian
  particle Fokker–Planck operators (`eq:ABP_operator`, Eqs. 56a–56c), together with the mode
  identities `abpFreeOp1D_hermite_cos`, `abpFreeOp1DComplex_mode`,
  `abpDryFrictionOp1D_hermiteRightEigenfn_of_ne_zero`, and
  `abpSelfPropulsionOp1D_hermiteRightEigenfn`.
- `abpFrictionVertex`, `abpSelfPropulsionVertex`, `abpBarePropagator`: the dry-friction vertex
  $\Lambda^{m,n}_{\alpha',\alpha}$, the self-propulsion vertex $\Upsilon^{m,n}_{\alpha',\alpha}$,
  and the bare propagator $G(n, \alpha, \omega)$ (`eq:abp_vertices`, `eq:abp_bare_prop`,
  Eqs. 61–62), together with `abpSelfPropulsionVertex_eq_integral`.
- `abpPropagatorOrder` and `abpPropagatorOrder_one`: the Dyson recurrence for
  $E_j(n, m, \alpha, \alpha', \omega)$ (`main.tex:1105`, Eq. 65) and first-order expansion
  (`main.tex:1095`).
- `abpStationaryPhi00`, `abpStationaryPhi20`, `abpStationaryPhi11`: the stationary observables
  $\langle\phi_{0,0}\tilde{\phi}_{0,0}\rangle$, $\langle\phi_{2,0}\tilde{\phi}_{0,0}\rangle$, and
  $\langle\phi_{1,\pm 1}\tilde{\phi}_{0,0}\rangle$ (`eq:ABP_time_independent_observable`,
  Eqs. 69a–69c) and their diagrammatic geometric series derivations in Appendix A.2.
- `tsum_abpPropagator1010`, `tsum_abpPropagator1001`, and
  `tendsto_symmetric_invFourier_abpPropagator1001`: propagator resummations and inverse Fourier
  transforms (`main.tex:1148, 1157`).
- `abpVelocityCorrX`, `abpEffDiffusion`, `greenKuboDiffusion_abpVelocityCorr`,
  `abpEffDiffusion_zero_beta`, and `abpEffDiffusion_sub_firstOrder`: the $x$-axis velocity
  autocorrelation (`eq:abp_velo_corr`, Eq. 72), the effective diffusion coefficient
  $D_{\mathrm{eff}}^{(2)}$ (`eq:abp_effD`, Eq. 73), its Green–Kubo derivation, the
  zero-dry-friction limit $D_0 = D + w^2/(2D_{\mathrm{r}})$ (`eq:effeD_abp_no_fric`, Eq. 74),
  and the first-order $\tilde{\beta}$ expansion (`eq:abp_effD_first_order`, Eq. 75).

## Source correspondence

- `eq:ABP_operator` (`main.tex:1023`): `abpFreeOp1D`, `abpDryFrictionOp1D`, `abpSelfPropulsionOp1D`
- `eq:ABP_fields` (`main.tex:1043`): `integral_abp_basis_biortho`, `integral_cexp_mul_cos_two_pi`
- `eq:abp_vertices` (`main.tex:1069`): `abpFrictionVertex`, `abpSelfPropulsionVertex`,
  `abpSelfPropulsionVertex_eq_integral`
- `eq:abp_bare_prop` (`main.tex:1077`): `abpBarePropagator`
- Dyson recurrence (`main.tex:1105`): `abpPropagatorOrder`, `abpPropagatorOrder_one`
- `eq:ABP_time_independent_observable` (`main.tex:1129`): `abpStationaryPhi00`,
  `abpStationaryPhi20`, `abpStationaryPhi11`
- `eq:abp_velo_corr` (`main.tex:1162`): `abpVelocityCorrX`,
  `abpVelocityCorrX_eq_mode_combination`
- `eq:abp_effD` (`main.tex:1168`): `abpEffDiffusion`, `greenKuboDiffusion_abpVelocityCorr`
- `eq:effeD_abp_no_fric` (`main.tex:1173`): `abpEffDiffusion_zero_beta`
- `eq:abp_effD_first_order` (`main.tex:1178`): `abpEffDiffusion_sub_firstOrder`
- Appendix A.2 (`main.tex:1318–1336`): `abpStationaryPhi20_eq_geometric_series`,
  `abpStationaryPhi11_eq_geometric_series`, `source_eq62_counterexample`

## Formalization notes

- In `main.tex:1095-1096` (`eq:ABP_first_third_order`) and `main.tex:1105`, the velocity and
  angular indices on $\Upsilon$ and $\Lambda$ are printed in inverted positions relative to their
  definition in `eq:abp_vertices` (`main.tex:1071-1072`, where superscripts are velocity indices
  and subscripts are angular indices). `abpPropagatorOrder` follows the `eq:abp_vertices`
  convention.
- In `main.tex:1334` (`eq:ABP_phi11_final_2`), the leading self-propulsion vertex is printed as
  $\Upsilon_{1,0}^{0,0}$ (which vanishes because $0 \ne 0 - 1$), whereas in `main.tex:1322`
  (`eq:ABP_phi20_final_2`) and `main.tex:1332` it is
  $\Upsilon_{1,0}^{1,0} = \gamma w / (2\Omega^2)$. See `source_eq62_counterexample`.
-/

namespace Papers.arxiv_2406_03817

open scoped Topology
open Filter MeasureTheory

public section

/-! ### 1. 1D-Projected ABP Fokker–Planck Operators and Basis Orthogonality -/

/-- Unperturbed 1D-projected ABP Fokker–Planck operator
$\mathcal{L}_0 P(v, \theta) = (D\gamma^2 \partial_v^2 + \gamma\partial_v v +
D_{\mathrm{r}}\partial_\theta^2) P(v, \theta)$ (`eq:ABP_operator`a, `main.tex:1025`). -/
noncomputable def abpFreeOp1D (D γ Dr : ℝ) (P : ℝ → ℝ → ℝ) (v θ : ℝ) : ℝ :=
  freeVelocityFokkerPlanckOp1D D γ (fun u => P u θ) v +
    Dr * deriv (deriv (fun φ => P v φ)) θ

theorem abpFreeOp1D_def (D γ Dr : ℝ) (P : ℝ → ℝ → ℝ) (v θ : ℝ) :
    abpFreeOp1D D γ Dr P v θ =
      freeVelocityFokkerPlanckOp1D D γ (fun u => P u θ) v +
        Dr * deriv (deriv (fun φ => P v φ)) θ := by
  simp [abpFreeOp1D]

/-- Complex-valued extension of `abpFreeOp1D` acting on Fourier–Hermite modes
$u_n(v)\mathrm{e}^{-i\alpha\theta}$. -/
noncomputable def abpFreeOp1DComplex (D γ Dr : ℝ) (P : ℝ → ℝ → ℂ) (v θ : ℝ) : ℂ :=
  ((D * γ ^ 2 : ℝ) : ℂ) * deriv (deriv (fun u : ℝ => P u θ)) v +
    ((γ : ℝ) : ℂ) * deriv (fun u : ℝ => (u : ℂ) * P u θ) v +
    ((Dr : ℝ) : ℂ) * deriv (deriv (fun φ : ℝ => P v φ)) θ

theorem abpFreeOp1DComplex_def (D γ Dr : ℝ) (P : ℝ → ℝ → ℂ) (v θ : ℝ) :
    abpFreeOp1DComplex D γ Dr P v θ =
      ((D * γ ^ 2 : ℝ) : ℂ) * deriv (deriv (fun u : ℝ => P u θ)) v +
        ((γ : ℝ) : ℂ) * deriv (fun u : ℝ => (u : ℂ) * P u θ) v +
        ((Dr : ℝ) : ℂ) * deriv (deriv (fun φ : ℝ => P v φ)) θ := by
  simp [abpFreeOp1DComplex]

/-- Approximate isotropic 1D-projected dry-friction operator
$\mathcal{L}'_\mu P(v, \theta) = \mu \mathrm{e}^{-1/4} \partial_v(\mathrm{sign}(v) P(v, \theta))$
(`eq:ABP_operator`b, `main.tex:1026`). -/
noncomputable def abpDryFrictionOp1D (μ : ℝ) (P : ℝ → ℝ → ℝ) (v θ : ℝ) : ℝ :=
  dryFrictionOp1D (μ * Real.exp (-(1 / 4 : ℝ))) (fun u => P u θ) v

theorem abpDryFrictionOp1D_def (μ : ℝ) (P : ℝ → ℝ → ℝ) (v θ : ℝ) :
    abpDryFrictionOp1D μ P v θ =
      dryFrictionOp1D (μ * Real.exp (-(1 / 4 : ℝ))) (fun u => P u θ) v := by
  simp [abpDryFrictionOp1D]

/-- Self-propulsion drift operator
$\mathcal{L}_w P(v, \theta) = -\gamma w \cos\theta\,\partial_v P(v, \theta)$
(`eq:ABP_operator`c, `main.tex:1027`). -/
noncomputable def abpSelfPropulsionOp1D (γ w : ℝ) (P : ℝ → ℝ → ℝ) (v θ : ℝ) : ℝ :=
  -γ * w * Real.cos θ * deriv (fun u => P u θ) v

theorem abpSelfPropulsionOp1D_def (γ w : ℝ) (P : ℝ → ℝ → ℝ) (v θ : ℝ) :
    abpSelfPropulsionOp1D γ w P v θ =
      -γ * w * Real.cos θ * deriv (fun u => P u θ) v := by
  simp [abpSelfPropulsionOp1D]

/-- Eigenmode identity for the real 1D-projected free ABP operator `abpFreeOp1D` on
$u_n(v)\cos(\alpha\theta)$ when $\Omega^2 = D\gamma$ and $\Omega \ne 0$. -/
theorem abpFreeOp1D_hermite_cos {D γ Dr Ω : ℝ} (hΩ : Ω ≠ 0) (hΩsq : Ω ^ 2 = D * γ)
    (n : ℕ) (α : ℝ) (v θ : ℝ) :
    abpFreeOp1D D γ Dr (fun u φ => hermiteRightEigenfn Ω n u * Real.cos (α * φ)) v θ =
      -(γ * (n : ℝ) + Dr * α ^ 2) * (hermiteRightEigenfn Ω n v * Real.cos (α * θ)) := by
  rw [abpFreeOp1D_def, freeVelocityFokkerPlanckOp1D_def]
  dsimp only
  have h1 : D * γ ^ 2 = γ * Ω ^ 2 := by
    calc D * γ ^ 2 = γ * (D * γ) := by ring
      _ = γ * Ω ^ 2 := by rw [hΩsq]
  have hd1 : deriv (hermiteRightEigenfn Ω n) =
      fun u => -Ω⁻¹ * hermiteRightEigenfn Ω (n + 1) u := by
    ext u; exact deriv_hermiteRightEigenfn hΩ n u
  have hv1 :
      deriv (fun u : ℝ => hermiteRightEigenfn Ω n u * Real.cos (α * θ)) =
        fun u : ℝ => deriv (hermiteRightEigenfn Ω n) u * Real.cos (α * θ) := by
    ext u
    exact (differentiable_hermiteRightEigenfn hΩ n u).hasDerivAt.mul_const (Real.cos (α * θ))
      |>.deriv
  have hv2 :
      deriv (deriv (fun u : ℝ => hermiteRightEigenfn Ω n u * Real.cos (α * θ))) v =
        deriv (deriv (hermiteRightEigenfn Ω n)) v * Real.cos (α * θ) := by
    rw [hv1]
    have hdiff : DifferentiableAt ℝ (deriv (hermiteRightEigenfn Ω n)) v := by
      rw [hd1]
      exact (differentiable_hermiteRightEigenfn hΩ (n + 1) v).const_mul (-Ω⁻¹)
    exact (hdiff.hasDerivAt.mul_const (Real.cos (α * θ))).deriv
  have hx :
      deriv (fun u : ℝ => u * (hermiteRightEigenfn Ω n u * Real.cos (α * θ))) v =
        deriv (fun u : ℝ => u * hermiteRightEigenfn Ω n u) v * Real.cos (α * θ) := by
    have hfn :
        (fun u : ℝ => u * (hermiteRightEigenfn Ω n u * Real.cos (α * θ))) =
        fun u : ℝ => (u * hermiteRightEigenfn Ω n u) * Real.cos (α * θ) := by
      ext u; ring
    rw [hfn]
    have hdiff : DifferentiableAt ℝ (fun u : ℝ => u * hermiteRightEigenfn Ω n u) v :=
      differentiableAt_id.mul (differentiable_hermiteRightEigenfn hΩ n v)
    exact (hdiff.hasDerivAt.mul_const (Real.cos (α * θ))).deriv
  have hθ1 :
      deriv (fun φ : ℝ => hermiteRightEigenfn Ω n v * Real.cos (α * φ)) =
        fun φ : ℝ => hermiteRightEigenfn Ω n v * (-α * Real.sin (α * φ)) := by
    ext φ
    have hlin : HasDerivAt (fun s : ℝ => α * s) α φ := by
      simpa using (hasDerivAt_id φ).const_mul α
    have hcos :
        HasDerivAt (fun φ : ℝ => hermiteRightEigenfn Ω n v * Real.cos (α * φ))
          (hermiteRightEigenfn Ω n v * (-Real.sin (α * φ) * α)) φ :=
      ((Real.hasDerivAt_cos (α * φ)).comp φ hlin).const_mul (hermiteRightEigenfn Ω n v)
    rw [hcos.deriv]
    ring
  have hθ2 :
      deriv (deriv (fun φ : ℝ => hermiteRightEigenfn Ω n v * Real.cos (α * φ))) θ =
        hermiteRightEigenfn Ω n v * (-α ^ 2 * Real.cos (α * θ)) := by
    rw [hθ1]
    have hlin : HasDerivAt (fun s : ℝ => α * s) α θ := by
      simpa using (hasDerivAt_id θ).const_mul α
    have hsin :
        HasDerivAt (fun φ : ℝ => hermiteRightEigenfn Ω n v * (-α * Real.sin (α * φ)))
          (hermiteRightEigenfn Ω n v * (-α * (Real.cos (α * θ) * α))) θ :=
      (((Real.hasDerivAt_sin (α * θ)).comp θ hlin).const_mul (-α)).const_mul
        (hermiteRightEigenfn Ω n v)
    rw [hsin.deriv]
    ring
  rw [hv2, hx, hθ2]
  have heig := hermite_eigen_eq hΩ n v
  have hcomb :
      D * γ ^ 2 * (deriv (deriv (hermiteRightEigenfn Ω n)) v * Real.cos (α * θ)) +
          γ * (deriv (fun u : ℝ => u * hermiteRightEigenfn Ω n u) v * Real.cos (α * θ)) =
        γ * (Ω ^ 2 * deriv (deriv (hermiteRightEigenfn Ω n)) v +
          deriv (fun u : ℝ => u * hermiteRightEigenfn Ω n u) v) * Real.cos (α * θ) := by
    rw [h1]; ring
  rw [hcomb, heig]
  ring

/-- Action of `abpDryFrictionOp1D` on $u_n(v) g(\theta)$ away from $v = 0$ ($\Omega \ne 0$). -/
theorem abpDryFrictionOp1D_hermiteRightEigenfn_of_ne_zero {μ Ω : ℝ} (hΩ : Ω ≠ 0)
    (n : ℕ) (g : ℝ → ℝ) {v : ℝ} (hv : v ≠ 0) (θ : ℝ) :
    abpDryFrictionOp1D μ (fun u φ => hermiteRightEigenfn Ω n u * g φ) v θ =
      -(μ * Real.exp (-(1 / 4 : ℝ)) * regularizedSign v * Ω⁻¹) *
        hermiteRightEigenfn Ω (n + 1) v * g θ := by
  rw [abpDryFrictionOp1D_def, dryFrictionOp1D_apply]
  have hev :
      (fun x : ℝ => regularizedSign x * (hermiteRightEigenfn Ω n x * g θ)) =ᶠ[𝓝 v]
        fun x : ℝ => regularizedSign v * (hermiteRightEigenfn Ω n x * g θ) := by
    rcases lt_or_gt_of_ne hv with hvneg | hvpos
    · filter_upwards [Iio_mem_nhds hvneg] with x hx
      rw [regularizedSign_of_neg hx, regularizedSign_of_neg hvneg]
    · filter_upwards [Ioi_mem_nhds hvpos] with x hx
      rw [regularizedSign_of_pos hx, regularizedSign_of_pos hvpos]
  rw [hev.deriv_eq]
  have hd := (((hasDerivAt_hermiteRightEigenfn hΩ n v).mul_const (g θ)).const_mul
    (regularizedSign v)).deriv
  rw [hd]
  ring

/-- Action of the self-propulsion drift operator `abpSelfPropulsionOp1D` on
$u_n(v) g(\theta)$ for $\Omega \ne 0$:
$\mathcal{L}_w(u_n(v)g(\theta)) = (\gamma w / \Omega) \cos\theta\,u_{n+1}(v) g(\theta)$. -/
theorem abpSelfPropulsionOp1D_hermiteRightEigenfn {γ w Ω : ℝ} (hΩ : Ω ≠ 0)
    (n : ℕ) (g : ℝ → ℝ) (v θ : ℝ) :
    abpSelfPropulsionOp1D γ w (fun u φ => hermiteRightEigenfn Ω n u * g φ) v θ =
      (γ * w / Ω) * Real.cos θ * hermiteRightEigenfn Ω (n + 1) v * g θ := by
  rw [abpSelfPropulsionOp1D_def]
  have hd := ((hasDerivAt_hermiteRightEigenfn hΩ n v).mul_const (g θ)).deriv
  rw [hd]
  field_simp [hΩ]

/-- Eigenvalue identity for $\mathcal{L}_0$ on the Fourier–Hermite basis mode
$u_n(v)\mathrm{e}^{-i\alpha\theta}$ when $\Omega^2 = D\gamma$ (`main.tex:1054`):
$\mathcal{L}_0(u_n(v)\mathrm{e}^{-i\alpha\theta}) =
-(\gamma n + D_{\mathrm{r}}\alpha^2)\,u_n(v)\mathrm{e}^{-i\alpha\theta}$. -/
theorem abpFreeOp1DComplex_mode {D γ Dr Ω : ℝ} (hΩ : Ω ≠ 0) (hΩsq : Ω ^ 2 = D * γ)
    (n : ℕ) (α : ℤ) (v θ : ℝ) :
    abpFreeOp1DComplex D γ Dr
        (fun u φ => (hermiteRightEigenfn Ω n u : ℂ) * Complex.exp (-Complex.I * (α : ℤ) * φ))
        v θ =
      -(((γ * (n : ℝ) + Dr * ((α : ℤ) : ℝ) ^ 2 : ℝ) : ℂ)) *
        ((hermiteRightEigenfn Ω n v : ℂ) * Complex.exp (-Complex.I * (α : ℤ) * θ)) := by
  let e : ℂ := Complex.exp (-Complex.I * (α : ℤ) * θ)
  have h2 :
      deriv (deriv (fun u : ℝ => (hermiteRightEigenfn Ω n u : ℂ) * e)) v =
        ((deriv (deriv (hermiteRightEigenfn Ω n)) v : ℝ) : ℂ) * e := by
    have hfun : deriv (fun u : ℝ => (hermiteRightEigenfn Ω n u : ℂ) * e) =
        fun u : ℝ => ((deriv (hermiteRightEigenfn Ω n) u : ℝ) : ℂ) * e := by
      ext u
      have hd : HasDerivAt (fun s : ℝ => (hermiteRightEigenfn Ω n s : ℂ) * e)
          (((deriv (hermiteRightEigenfn Ω n) u : ℝ) : ℂ) * e) u := by
        simpa using
          ((differentiable_hermiteRightEigenfn hΩ n u).hasDerivAt.ofReal_comp).mul_const e
      exact hd.deriv
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (deriv (hermiteRightEigenfn Ω n)) v := by
      have hderiv_eq : deriv (hermiteRightEigenfn Ω n) =
          fun u : ℝ => -Ω⁻¹ * hermiteRightEigenfn Ω (n + 1) u := by
        ext u
        exact deriv_hermiteRightEigenfn hΩ n u
      rw [hderiv_eq]
      exact (differentiable_hermiteRightEigenfn hΩ (n + 1) v).const_mul (-Ω⁻¹)
    have hd2 : HasDerivAt (fun u : ℝ => ((deriv (hermiteRightEigenfn Ω n) u : ℝ) : ℂ) * e)
        (((deriv (deriv (hermiteRightEigenfn Ω n)) v : ℝ) : ℂ) * e) v := by
      simpa using (hdiff.hasDerivAt.ofReal_comp).mul_const e
    exact hd2.deriv
  have h3 :
      deriv (fun u : ℝ => (u : ℂ) * ((hermiteRightEigenfn Ω n u : ℂ) * e)) v =
        ((deriv (fun u : ℝ => u * hermiteRightEigenfn Ω n u) v : ℝ) : ℂ) * e := by
    have hrew : (fun u : ℝ => (u : ℂ) * ((hermiteRightEigenfn Ω n u : ℂ) * e)) =
        fun u : ℝ => ((u * hermiteRightEigenfn Ω n u : ℝ) : ℂ) * e := by
      ext u; push_cast; ring
    rw [hrew]
    have hdiff : DifferentiableAt ℝ (fun u : ℝ => u * hermiteRightEigenfn Ω n u) v :=
      differentiableAt_id.mul (differentiable_hermiteRightEigenfn hΩ n v)
    have hd3 : HasDerivAt (fun u : ℝ => ((u * hermiteRightEigenfn Ω n u : ℝ) : ℂ) * e)
        (((deriv (fun u : ℝ => u * hermiteRightEigenfn Ω n u) v : ℝ) : ℂ) * e) v := by
      simpa using (hdiff.hasDerivAt.ofReal_comp).mul_const e
    exact hd3.deriv
  have hθ1 :
      ∀ φ : ℝ,
        deriv (fun s : ℝ =>
            (hermiteRightEigenfn Ω n v : ℂ) * Complex.exp (-Complex.I * (α : ℤ) * s)) φ =
          (hermiteRightEigenfn Ω n v : ℂ) *
            ((-Complex.I * (α : ℤ)) * Complex.exp (-Complex.I * (α : ℤ) * φ)) := by
    intro φ
    have hd_lin : HasDerivAt (fun s : ℝ => -Complex.I * (α : ℤ) * (s : ℂ))
        (-Complex.I * (α : ℤ)) φ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul (-Complex.I * (α : ℤ))
    have hd_exp : HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * (α : ℤ) * (s : ℂ)))
        (Complex.exp (-Complex.I * (α : ℤ) * (φ : ℂ)) * (-Complex.I * (α : ℤ))) φ :=
      hd_lin.cexp
    simpa [mul_comm, mul_left_comm] using
      (hd_exp.const_mul (hermiteRightEigenfn Ω n v : ℂ)).deriv
  have hθ2 :
      deriv (deriv (fun s : ℝ =>
          (hermiteRightEigenfn Ω n v : ℂ) * Complex.exp (-Complex.I * (α : ℤ) * s))) θ =
        -((α : ℤ) : ℂ) ^ 2 * ((hermiteRightEigenfn Ω n v : ℂ) * e) := by
    have hfun : deriv (fun s : ℝ =>
        (hermiteRightEigenfn Ω n v : ℂ) * Complex.exp (-Complex.I * (α : ℤ) * s)) =
        fun s : ℝ => ((hermiteRightEigenfn Ω n v : ℂ) * (-Complex.I * (α : ℤ))) *
          Complex.exp (-Complex.I * (α : ℤ) * s) := by
      ext s
      rw [hθ1 s]
      ring
    rw [hfun]
    have hd_lin : HasDerivAt (fun s : ℝ => -Complex.I * (α : ℤ) * (s : ℂ))
        (-Complex.I * (α : ℤ)) θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (-Complex.I * (α : ℤ))
    have hd2 :=
      (hd_lin.cexp.const_mul ((hermiteRightEigenfn Ω n v : ℂ) * (-Complex.I * (α : ℤ)))).deriv
    rw [hd2]
    dsimp [e]
    calc (hermiteRightEigenfn Ω n v : ℂ) * (-Complex.I * (α : ℤ)) *
          (Complex.exp (-Complex.I * (α : ℤ) * θ) * (-Complex.I * (α : ℤ)))
        = Complex.I ^ 2 * ((α : ℤ) : ℂ) ^ 2 *
            ((hermiteRightEigenfn Ω n v : ℂ) * Complex.exp (-Complex.I * (α : ℤ) * θ)) := by ring
      _ = -((α : ℤ) : ℂ) ^ 2 *
            ((hermiteRightEigenfn Ω n v : ℂ) * Complex.exp (-Complex.I * (α : ℤ) * θ)) := by
          rw [Complex.I_sq]; ring
  have hv_eig :
      ((D * γ ^ 2 : ℝ) : ℂ) * ((deriv (deriv (hermiteRightEigenfn Ω n)) v : ℝ) : ℂ) +
        ((γ : ℝ) : ℂ) * ((deriv (fun u : ℝ => u * hermiteRightEigenfn Ω n u) v : ℝ) : ℂ) =
      -(((γ * (n : ℝ) : ℝ) : ℂ)) * (hermiteRightEigenfn Ω n v : ℂ) := by
    have h := freeVelocityFokkerPlanckOp1D_hermiteRightEigenfn hΩ hΩsq n v
    rw [freeVelocityFokkerPlanckOp1D_def] at h
    exact_mod_cast h
  rw [abpFreeOp1DComplex]
  rw [h2, h3, hθ2]
  have hcomb :
      ((D * γ ^ 2 : ℝ) : ℂ) * (((deriv (deriv (hermiteRightEigenfn Ω n)) v : ℝ) : ℂ) * e) +
        ((γ : ℝ) : ℂ) *
          (((deriv (fun u : ℝ => u * hermiteRightEigenfn Ω n u) v : ℝ) : ℂ) * e) =
      (((D * γ ^ 2 : ℝ) : ℂ) * ((deriv (deriv (hermiteRightEigenfn Ω n)) v : ℝ) : ℂ) +
        ((γ : ℝ) : ℂ) * ((deriv (fun u : ℝ => u * hermiteRightEigenfn Ω n u) v : ℝ) : ℂ)) * e := by
    ring
  rw [hcomb, hv_eig]
  push_cast
  ring

private theorem integral_cexp_int_mul_two_pi (k : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * θ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    have hkc : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (k : ℂ) * s) / (Complex.I * (k : ℂ)))
          (Complex.exp (Complex.I * (k : ℂ) * θ)) θ := by
      intro θ _
      have hd_lin : HasDerivAt (fun s : ℝ => Complex.I * (k : ℂ) * (s : ℂ))
          (Complex.I * (k : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (k : ℂ))
      convert (hd_lin.cexp.div_const (Complex.I * (k : ℂ))) using 1
      field_simp [hkc]
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (Complex.I * (k : ℂ) * θ))
        volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun θ : ℝ =>
        Complex.exp (Complex.I * (k : ℂ) * θ)).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at h2pi
    simp [h2pi]

/-- Angular-velocity bi-orthogonality relation for the ABP field expansion (`eq:ABP_fields`,
`main.tex:1045–1047`):
$\frac{1}{2\pi} \int_{-\infty}^\infty \mathrm{d}v \int_0^{2\pi} \mathrm{d}\theta\,
u_n(v)\mathrm{e}^{-i\alpha\theta}\,\tilde{u}_m(v)\mathrm{e}^{i\alpha'\theta} =
\Omega\,\delta_{n,m}\,\delta_{\alpha,\alpha'}$ for $\Omega > 0$. -/
theorem integral_abp_basis_biortho {Ω : ℝ} (hΩ : 0 < Ω) (n m : ℕ) (α α' : ℤ) :
    (1 / (2 * Real.pi : ℂ)) *
        (∫ v : ℝ, ((hermiteRightEigenfn Ω n v * hermiteLeftEigenfn Ω m v : ℝ) : ℂ)) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * (α : ℤ) * θ) * Complex.exp (Complex.I * (α' : ℤ) * θ)) =
      (Ω : ℂ) * (if n = m then 1 else 0) * (if α = α' then 1 else 0) := by
  have hv :
      (∫ v : ℝ, ((hermiteRightEigenfn Ω n v * hermiteLeftEigenfn Ω m v : ℝ) : ℂ)) =
        (Ω : ℂ) * (if n = m then 1 else 0) := by
    have hre := integral_hermiteRightEigenfn_mul_hermiteLeftEigenfn hΩ n m
    have hco := congrArg Complex.ofReal hre
    refine (_root_.integral_ofReal.trans hco).trans ?_
    split_ifs <;> simp
  have hθ_rew :
      (fun θ : ℝ =>
        Complex.exp (-Complex.I * (α : ℤ) * θ) * Complex.exp (Complex.I * (α' : ℤ) * θ)) =
      fun θ : ℝ => Complex.exp (Complex.I * ((α' - α : ℤ) : ℂ) * θ) := by
    ext θ
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hθ :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * (α : ℤ) * θ) * Complex.exp (Complex.I * (α' : ℤ) * θ)) =
      (2 * Real.pi : ℂ) * (if α = α' then 1 else 0) := by
    rw [hθ_rew, integral_cexp_int_mul_two_pi (α' - α)]
    have hiff : α' - α = 0 ↔ α = α' := by omega
    by_cases hα : α = α'
    · simp [hα]
    · simp [hα, mt hiff.mp hα]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  rw [hv, hθ]
  field_simp [hpi]

/-- Angular cosine selection integral (`main.tex:1061–1062`):
$\int_0^{2\pi} \mathrm{d}\theta\,\mathrm{e}^{-i(\alpha - \alpha')\theta}\cos\theta =
\pi(\delta_{\alpha+1,\alpha'} + \delta_{\alpha-1,\alpha'})$. -/
theorem integral_cexp_mul_cos_two_pi (α α' : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-Complex.I * ((α : ℤ) - (α' : ℤ)) * θ) * (Real.cos θ : ℂ)) =
      (Real.pi : ℂ) * ((if α + 1 = α' then 1 else 0) + (if α - 1 = α' then 1 else 0)) := by
  have hsplit :
      (fun θ : ℝ => Complex.exp (-Complex.I * ((α : ℤ) - (α' : ℤ)) * θ) * (Real.cos θ : ℂ)) =
      fun θ : ℝ =>
        ((1 / 2 : ℂ) * Complex.exp (Complex.I * ((α' - α + 1 : ℤ) : ℂ) * θ)) +
          ((1 / 2 : ℂ) * Complex.exp (Complex.I * ((α' - α - 1 : ℤ) : ℂ) * θ)) := by
    ext θ
    rw [Complex.ofReal_cos, Complex.cos]
    have e1 :
        Complex.exp (-Complex.I * ((α : ℤ) - (α' : ℤ)) * θ) * Complex.exp ((θ : ℂ) * Complex.I) =
          Complex.exp (Complex.I * ((α' - α + 1 : ℤ) : ℂ) * θ) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have e2 :
        Complex.exp (-Complex.I * ((α : ℤ) - (α' : ℤ)) * θ) * Complex.exp (-(θ : ℂ) * Complex.I) =
          Complex.exp (Complex.I * ((α' - α - 1 : ℤ) : ℂ) * θ) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc Complex.exp (-Complex.I * ((α : ℤ) - (α' : ℤ)) * θ) *
          ((Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I)) / 2)
        = (1 / 2 : ℂ) * (Complex.exp (-Complex.I * ((α : ℤ) - (α' : ℤ)) * θ) *
            Complex.exp ((θ : ℂ) * Complex.I)) +
          (1 / 2 : ℂ) * (Complex.exp (-Complex.I * ((α : ℤ) - (α' : ℤ)) * θ) *
            Complex.exp (-(θ : ℂ) * Complex.I)) := by ring
      _ = (1 / 2 : ℂ) * Complex.exp (Complex.I * ((α' - α + 1 : ℤ) : ℂ) * θ) +
          (1 / 2 : ℂ) * Complex.exp (Complex.I * ((α' - α - 1 : ℤ) : ℂ) * θ) := by
          rw [e1, e2]
  have hint1 : IntervalIntegrable
      (fun θ : ℝ => (1 / 2 : ℂ) * Complex.exp (Complex.I * ((α' - α + 1 : ℤ) : ℂ) * θ))
      volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun θ : ℝ =>
      (1 / 2 : ℂ) * Complex.exp (Complex.I * ((α' - α + 1 : ℤ) : ℂ) * θ)).intervalIntegrable
      0 (2 * Real.pi)
  have hint2 : IntervalIntegrable
      (fun θ : ℝ => (1 / 2 : ℂ) * Complex.exp (Complex.I * ((α' - α - 1 : ℤ) : ℂ) * θ))
      volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun θ : ℝ =>
      (1 / 2 : ℂ) * Complex.exp (Complex.I * ((α' - α - 1 : ℤ) : ℂ) * θ)).intervalIntegrable
      0 (2 * Real.pi)
  rw [hsplit, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cexp_int_mul_two_pi (α' - α + 1), integral_cexp_int_mul_two_pi (α' - α - 1)]
  have hiff1 : α' - α + 1 = 0 ↔ α - 1 = α' := by omega
  have hiff2 : α' - α - 1 = 0 ↔ α + 1 = α' := by omega
  by_cases h1 : α + 1 = α'
  · have h2 : ¬ (α - 1 = α') := by omega
    have hz1 : α' - α - 1 = 0 := hiff2.mpr h1
    have hz2 : α' - α + 1 ≠ 0 := fun h => h2 (hiff1.mp h)
    simp [h1, h2, hz1, hz2]
  · by_cases h2 : α - 1 = α'
    · have hz1 : α' - α + 1 = 0 := hiff1.mpr h2
      have hz2 : α' - α - 1 ≠ 0 := fun h => h1 (hiff2.mp h)
      simp [h1, h2, hz1, hz2]
    · have hz1 : α' - α + 1 ≠ 0 := fun h => h2 (hiff1.mp h)
      have hz2 : α' - α - 1 ≠ 0 := fun h => h1 (hiff2.mp h)
      simp [h1, h2, hz1, hz2]

/-! ### 2. Perturbative Vertices, Bare Propagator, and Dyson Recurrence -/

/-- Dry-friction vertex $\Lambda^{m,n}_{\alpha',\alpha} = \delta_{\alpha,\alpha'}
\Lambda^{m,n}_{\mathrm{1D}}(\mathrm{e}^{-1/4}\mu, \Omega)$ (`eq:abp_vertices`a,
`main.tex:1071`). -/
noncomputable def abpFrictionVertex (μ Ω : ℝ) (m n : ℕ) (α' α : ℤ) : ℝ :=
  if α = α' then frictionVertex1D (μ * Real.exp (-(1 / 4 : ℝ))) Ω m n else 0

theorem abpFrictionVertex_def (μ Ω : ℝ) (m n : ℕ) (α' α : ℤ) :
    abpFrictionVertex μ Ω m n α' α =
      if α = α' then frictionVertex1D (μ * Real.exp (-(1 / 4 : ℝ))) Ω m n else 0 := by
  simp [abpFrictionVertex]

/-- Self-propulsion vertex $\Upsilon^{m,n}_{\alpha',\alpha} =
\gamma w \frac{\delta_{\alpha+1,\alpha'} + \delta_{\alpha-1,\alpha'}}{2\Omega^2} \delta_{n,m-1}$
(`eq:abp_vertices`b, `main.tex:1072`). -/
noncomputable def abpSelfPropulsionVertex (γ w Ω : ℝ) (m n : ℕ) (α' α : ℤ) : ℝ :=
  γ * w * ((if α + 1 = α' then 1 else 0) + (if α - 1 = α' then 1 else 0)) / (2 * Ω ^ 2) *
    (if n + 1 = m then 1 else 0)

theorem abpSelfPropulsionVertex_def (γ w Ω : ℝ) (m n : ℕ) (α' α : ℤ) :
    abpSelfPropulsionVertex γ w Ω m n α' α =
      γ * w * ((if α + 1 = α' then 1 else 0) + (if α - 1 = α' then 1 else 0)) / (2 * Ω ^ 2) *
        (if n + 1 = m then 1 else 0) := by
  simp [abpSelfPropulsionVertex]

/-- Derivation of the self-propulsion vertex $\Upsilon^{m,n}_{\alpha',\alpha}$ from the velocity
and angular overlap integrals in $\mathcal{A}_w$ (`main.tex:1061–1062`, `eq:abp_vertices`b). -/
theorem abpSelfPropulsionVertex_eq_integral {γ w Ω : ℝ} (hΩ : 0 < Ω) (m n : ℕ) (α' α : ℤ) :
    ((abpSelfPropulsionVertex γ w Ω m n α' α : ℝ) : ℂ) =
      -(((γ * w / (2 * Real.pi * Ω ^ 2) : ℝ) : ℂ)) *
        ((∫ v : ℝ, hermiteLeftEigenfn Ω m v * deriv (hermiteRightEigenfn Ω n) v : ℝ) : ℂ) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * ((α : ℤ) - (α' : ℤ)) * θ) * (Real.cos θ : ℂ)) := by
  have hΩne : Ω ≠ 0 := hΩ.ne'
  have hv :
      (∫ v : ℝ, hermiteLeftEigenfn Ω m v * deriv (hermiteRightEigenfn Ω n) v) =
        -Ω⁻¹ * (Ω * if n + 1 = m then 1 else 0) := by
    have hfn :
        (fun v : ℝ => hermiteLeftEigenfn Ω m v * deriv (hermiteRightEigenfn Ω n) v) =
        fun v : ℝ => (-Ω⁻¹) * (hermiteRightEigenfn Ω (n + 1) v * hermiteLeftEigenfn Ω m v) := by
      ext v
      rw [deriv_hermiteRightEigenfn hΩne n v]
      ring
    rw [hfn, MeasureTheory.integral_const_mul,
      integral_hermiteRightEigenfn_mul_hermiteLeftEigenfn hΩ (n + 1) m]
    split_ifs <;> simp
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  have hΩc : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩne
  rw [abpSelfPropulsionVertex, hv, integral_cexp_mul_cos_two_pi α α']
  push_cast
  field_simp [hpi, hΩc]
  split_ifs <;> simp

/-- Leading diagonal ABP dry-friction vertex $\Lambda^{1,1}_{0,0} = -\gamma\tilde{\beta}/\Omega$
for $\Omega > 0$ and $\gamma \ne 0$. -/
theorem abpFrictionVertex_one_one_zero (μ : ℝ) {Ω γ : ℝ} (hΩ : 0 < Ω) (hγ : γ ≠ 0) :
    abpFrictionVertex μ Ω 1 1 0 0 = -(γ * beta2D μ Ω γ / Ω) := by
  simp only [abpFrictionVertex, ↓reduceIte]
  rw [frictionVertex1D_one_one _ hΩ, beta2D_def]
  have hΩne : Ω ≠ 0 := hΩ.ne'
  field_simp [hΩne, hγ]

/-- Leading diagonal ABP dry-friction vertex $\Lambda^{1,1}_{\alpha,\alpha} =
-\gamma\tilde{\beta}/\Omega$ for any angular mode $\alpha \in \mathbb{Z}$, $\Omega > 0$, and
$\gamma \ne 0$. -/
theorem abpFrictionVertex_one_one_diag (μ : ℝ) {Ω γ : ℝ} (hΩ : 0 < Ω) (hγ : γ ≠ 0) (α : ℤ) :
    abpFrictionVertex μ Ω 1 1 α α = -(γ * beta2D μ Ω γ / Ω) := by
  simp only [abpFrictionVertex, ↓reduceIte]
  rw [frictionVertex1D_one_one _ hΩ, beta2D_def]
  have hΩne : Ω ≠ 0 := hΩ.ne'
  field_simp [hΩne, hγ]

/-- Leading off-diagonal ABP dry-friction vertex $\Lambda^{2,0}_{0,0} = -\gamma\tilde{\beta}/\Omega$
for $\Omega > 0$ and $\gamma \ne 0$. -/
theorem abpFrictionVertex_two_zero_zero (μ : ℝ) {Ω γ : ℝ} (hΩ : 0 < Ω) (hγ : γ ≠ 0) :
    abpFrictionVertex μ Ω 2 0 0 0 = -(γ * beta2D μ Ω γ / Ω) := by
  simp only [abpFrictionVertex, ↓reduceIte]
  rw [frictionVertex1D_two_zero _ hΩ, beta2D_def]
  have hΩne : Ω ≠ 0 := hΩ.ne'
  field_simp [hΩne, hγ]

/-- Leading diagonal ABP dry-friction vertex $\Lambda^{2,2}_{0,0} = -\gamma\tilde{\beta}/\Omega$
for $\Omega > 0$ and $\gamma \ne 0$. -/
theorem abpFrictionVertex_two_two_zero (μ : ℝ) {Ω γ : ℝ} (hΩ : 0 < Ω) (hγ : γ ≠ 0) :
    abpFrictionVertex μ Ω 2 2 0 0 = -(γ * beta2D μ Ω γ / Ω) := by
  simp only [abpFrictionVertex, ↓reduceIte]
  rw [frictionVertex1D_two_two _ hΩ, beta2D_def]
  have hΩne : Ω ≠ 0 := hΩ.ne'
  field_simp [hΩne, hγ]

/-- Bare ABP propagator $G(n, \alpha, \omega) = (-i\omega + \gamma n + D_{\mathrm{r}}\alpha^2 +
r)^{-1}$ (`eq:abp_bare_prop`, `main.tex:1078`). -/
noncomputable def abpBarePropagator (γ Dr r : ℝ) (n : ℕ) (α : ℤ) (ω : ℂ) : ℂ :=
  1 / (-Complex.I * ω + ((γ * (n : ℝ) + Dr * ((α : ℤ) : ℝ) ^ 2 + r : ℝ) : ℂ))

@[simp]
theorem abpBarePropagator_apply (γ Dr r : ℝ) (n : ℕ) (α : ℤ) (ω : ℂ) :
    abpBarePropagator γ Dr r n α ω =
      1 / (-Complex.I * ω + ((γ * (n : ℝ) + Dr * ((α : ℤ) : ℝ) ^ 2 + r : ℝ) : ℂ)) := by
  simp [abpBarePropagator]

/-- $j$-th perturbative order $E_j(n, m, \alpha, \alpha', \omega)$ of the ABP full propagator
(`main.tex:1105`, Eq. 65). -/
noncomputable def abpPropagatorOrder (μ γ w Dr Ω r : ℝ) :
    ℕ → ℕ → ℕ → ℤ → ℤ → ℂ → ℂ
  | 0, n, m, α, α', ω =>
    if n = m ∧ α = α' then (Ω : ℂ) * abpBarePropagator γ Dr r n α ω else 0
  | j + 1, n, m, α, α', ω =>
    (Ω : ℂ) * abpBarePropagator γ Dr r n α ω *
      ∑' q : ℕ, ∑' ν : ℤ,
        ((abpSelfPropulsionVertex γ w Ω n q α ν + abpFrictionVertex μ Ω n q α ν : ℝ) : ℂ) *
          abpPropagatorOrder μ γ w Dr Ω r j q m ν α' ω

@[simp]
theorem abpPropagatorOrder_zero (μ γ w Dr Ω r : ℝ) (n m : ℕ) (α α' : ℤ) (ω : ℂ) :
    abpPropagatorOrder μ γ w Dr Ω r 0 n m α α' ω =
      if n = m ∧ α = α' then (Ω : ℂ) * abpBarePropagator γ Dr r n α ω else 0 := by
  simp [abpPropagatorOrder]

theorem abpPropagatorOrder_succ (μ γ w Dr Ω r : ℝ) (j n m : ℕ) (α α' : ℤ) (ω : ℂ) :
    abpPropagatorOrder μ γ w Dr Ω r (j + 1) n m α α' ω =
      (Ω : ℂ) * abpBarePropagator γ Dr r n α ω *
        ∑' q : ℕ, ∑' ν : ℤ,
          ((abpSelfPropulsionVertex γ w Ω n q α ν + abpFrictionVertex μ Ω n q α ν : ℝ) : ℂ) *
            abpPropagatorOrder μ γ w Dr Ω r j q m ν α' ω := by
  simp [abpPropagatorOrder]

/-- First-order ABP propagator (`main.tex:1095`):
$E_1(n, m, \alpha, \alpha', \omega) = \Omega^2 G(n,\alpha,\omega)
(\Upsilon^{n,m}_{\alpha,\alpha'} + \Lambda^{n,m}_{\alpha,\alpha'}) G(m,\alpha',\omega)$. -/
theorem abpPropagatorOrder_one (μ γ w Dr Ω r : ℝ) (n m : ℕ) (α α' : ℤ) (ω : ℂ) :
    abpPropagatorOrder μ γ w Dr Ω r 1 n m α α' ω =
      (Ω : ℂ) ^ 2 * abpBarePropagator γ Dr r n α ω *
        ((abpSelfPropulsionVertex γ w Ω n m α α' + abpFrictionVertex μ Ω n m α α' : ℝ) : ℂ) *
        abpBarePropagator γ Dr r m α' ω := by
  rw [abpPropagatorOrder_succ]
  have hinner : ∀ q : ℕ,
      (∑' ν : ℤ,
        ((abpSelfPropulsionVertex γ w Ω n q α ν + abpFrictionVertex μ Ω n q α ν : ℝ) : ℂ) *
          abpPropagatorOrder μ γ w Dr Ω r 0 q m ν α' ω) =
        if q = m then
          ((abpSelfPropulsionVertex γ w Ω n m α α' + abpFrictionVertex μ Ω n m α α' : ℝ) : ℂ) *
            ((Ω : ℂ) * abpBarePropagator γ Dr r m α' ω)
        else 0 := by
    intro q
    by_cases hqm : q = m
    · subst hqm
      have hterm :
          (fun ν : ℤ =>
            ((abpSelfPropulsionVertex γ w Ω n q α ν + abpFrictionVertex μ Ω n q α ν : ℝ) : ℂ) *
              abpPropagatorOrder μ γ w Dr Ω r 0 q q ν α' ω) =
          fun ν : ℤ => if ν = α' then
            ((abpSelfPropulsionVertex γ w Ω n q α α' +
                abpFrictionVertex μ Ω n q α α' : ℝ) : ℂ) *
              ((Ω : ℂ) * abpBarePropagator γ Dr r q α' ω) else 0 := by
        ext ν
        by_cases hν : ν = α'
        · subst hν; simp
        · simp [hν]
      rw [hterm, tsum_ite_eq]
      simp only [↓reduceIte]
    · have hterm :
          (fun ν : ℤ =>
            ((abpSelfPropulsionVertex γ w Ω n q α ν + abpFrictionVertex μ Ω n q α ν : ℝ) : ℂ) *
              abpPropagatorOrder μ γ w Dr Ω r 0 q m ν α' ω) = fun _ => (0 : ℂ) := by
        ext ν
        simp [hqm]
      rw [hterm, tsum_zero]
      simp only [hqm, ↓reduceIte]
  simp_rw [hinner]
  rw [tsum_ite_eq]
  ring

/-! ### 3. Stationary ABP Observables and Appendix A.2 Geometric Series -/

/-- Stationary diagonal zeroth-mode observable $\langle \phi_{0,0}\tilde{\phi}_{0,0} \rangle =
\Omega$ (`eq:ABP_time_independent_observable_1`, Eq. 69a). -/
def abpStationaryPhi00 (Ω : ℝ) : ℝ := Ω

theorem abpStationaryPhi00_def (Ω : ℝ) : abpStationaryPhi00 Ω = Ω := by
  simp [abpStationaryPhi00]

/-- Second-order truncated stationary observable $\langle \phi_{2,0}\tilde{\phi}_{0,0} \rangle =
-\Omega \frac{\tilde{\beta}}{2 + \tilde{\beta}} + \frac{w^2 \gamma}{4\Omega(\gamma +
D_{\mathrm{r}} + \tilde{\beta}\gamma)(1 + \tilde{\beta}/2)}$
(`eq:ABP_time_independent_observable_2`, Eq. 69b). -/
noncomputable def abpStationaryPhi20 (Ω w γ Dr βtilde : ℝ) : ℝ :=
  -Ω * βtilde / (2 + βtilde) +
    w ^ 2 * γ / (4 * Ω * (γ + Dr + βtilde * γ) * (1 + βtilde / 2))

theorem abpStationaryPhi20_def (Ω w γ Dr βtilde : ℝ) :
    abpStationaryPhi20 Ω w γ Dr βtilde =
      -Ω * βtilde / (2 + βtilde) +
        w ^ 2 * γ / (4 * Ω * (γ + Dr + βtilde * γ) * (1 + βtilde / 2)) := by
  simp [abpStationaryPhi20]

/-- Second-order truncated stationary observable
$\langle \phi_{1,\pm 1}\tilde{\phi}_{0,0} \rangle =
\frac{w\gamma}{2(\gamma + D_{\mathrm{r}} + \tilde{\beta}\gamma)}$
(`eq:ABP_time_independent_observable_3`, Eq. 69c). -/
noncomputable def abpStationaryPhi11 (w γ Dr βtilde : ℝ) : ℝ :=
  w * γ / (2 * (γ + Dr + βtilde * γ))

theorem abpStationaryPhi11_def (w γ Dr βtilde : ℝ) :
    abpStationaryPhi11 w γ Dr βtilde = w * γ / (2 * (γ + Dr + βtilde * γ)) := by
  simp [abpStationaryPhi11]

/-- Discrepancy witness for `main.tex:1334` (`eq:ABP_phi11_final_2`): the printed vertex
$\Upsilon^{0,0}_{1,0}$ vanishes identically because $0 \ne 0 - 1$, whereas $\Upsilon^{1,0}_{1,0} =
\gamma w / (2\Omega^2) \ne 0$ for $\gamma, w, \Omega \ne 0$. -/
theorem source_eq62_counterexample {γ w Ω : ℝ} (hγ : γ ≠ 0) (hw : w ≠ 0) (hΩ : Ω ≠ 0) :
    abpSelfPropulsionVertex γ w Ω 0 0 1 0 = 0 ∧
      abpSelfPropulsionVertex γ w Ω 1 0 1 0 = γ * w / (2 * Ω ^ 2) ∧
      abpSelfPropulsionVertex γ w Ω 1 0 1 0 ≠ 0 := by
  refine ⟨by simp [abpSelfPropulsionVertex], ?_, ?_⟩
  · simp [abpSelfPropulsionVertex]
  · simp only [abpSelfPropulsionVertex, zero_add, ↓reduceIte, mul_one, ne_eq]
    exact div_ne_zero (by simp [hγ, hw]) (by positivity)

/-- Geometric series derivation of $\langle \phi_{1,1}\tilde{\phi}_{0,0} \rangle$ in Appendix A.2
(`eq:ABP_phi11_final_2`, `main.tex:1333–1334`, repairing $\Upsilon^{0,0}_{1,0} \mapsto
\Upsilon^{1,0}_{1,0}$):
$\sum_{k=0}^\infty \Omega \frac{\Upsilon^{1,0}_{1,0}\Omega}{\gamma + D_{\mathrm{r}}}
\bigl(\frac{\Lambda^{1,1}_{1,1}\Omega}{\gamma + D_{\mathrm{r}}}\bigr)^k =
\frac{w\gamma}{2(\gamma + D_{\mathrm{r}} + \tilde{\beta}\gamma)}$. -/
theorem abpStationaryPhi11_eq_geometric_series (μ w : ℝ) {Ω γ Dr : ℝ}
    (hΩ : 0 < Ω) (hγ : γ ≠ 0) (hγDr : γ + Dr ≠ 0)
    (hconv : ‖abpFrictionVertex μ Ω 1 1 1 1 * Ω / (γ + Dr)‖ < 1)
    (hden : γ + Dr + beta2D μ Ω γ * γ ≠ 0) :
    HasSum
      (fun k : ℕ =>
        Ω * (abpSelfPropulsionVertex γ w Ω 1 0 1 0 * Ω / (γ + Dr)) *
          (abpFrictionVertex μ Ω 1 1 1 1 * Ω / (γ + Dr)) ^ k)
      (abpStationaryPhi11 w γ Dr (beta2D μ Ω γ)) := by
  have hΩne : Ω ≠ 0 := hΩ.ne'
  have hden' : γ + Dr + γ * beta2D μ Ω γ ≠ 0 := mt (fun h => by linear_combination h) hden
  have hυ : abpSelfPropulsionVertex γ w Ω 1 0 1 0 = γ * w / (2 * Ω ^ 2) := by
    simp [abpSelfPropulsionVertex]
  have hΛ : abpFrictionVertex μ Ω 1 1 1 1 = -(γ * beta2D μ Ω γ / Ω) :=
    abpFrictionVertex_one_one_diag μ hΩ hγ 1
  have hgeom :=
    (hasSum_geometric_of_norm_lt_one hconv).mul_left
      (Ω * (abpSelfPropulsionVertex γ w Ω 1 0 1 0 * Ω / (γ + Dr)))
  have hval :
      (Ω * (abpSelfPropulsionVertex γ w Ω 1 0 1 0 * Ω / (γ + Dr))) *
        (1 - abpFrictionVertex μ Ω 1 1 1 1 * Ω / (γ + Dr))⁻¹ =
      abpStationaryPhi11 w γ Dr (beta2D μ Ω γ) := by
    rw [hυ, hΛ, abpStationaryPhi11]
    have h1mr :
        1 - -(γ * beta2D μ Ω γ / Ω) * Ω / (γ + Dr) =
          (γ + Dr + beta2D μ Ω γ * γ) / (γ + Dr) := by
      field_simp [hΩne, hγDr]
      ring
    rw [h1mr]
    field_simp [hΩne, hγDr, hden, hden']
  rwa [hval] at hgeom

/-- Diagrammatic double-geometric-series derivation of $\langle \phi_{2,0}\tilde{\phi}_{0,0}
\rangle$ in Appendix A.2 (`eq:ABP_phi20_final_2`, `main.tex:1321–1322`):
$\Omega \frac{\Lambda^{2,0}_{0,0}\Omega}{2\gamma} \frac{1}{1 - \Lambda^{2,2}_{0,0}\Omega/(2\gamma)}
+ 2\Omega \frac{\Upsilon^{2,1}_{0,1}\Upsilon^{1,0}_{1,0}\Omega^2}{2\gamma(\gamma + D_{\mathrm{r}})}
\frac{1}{1 - \Lambda^{2,2}_{0,0}\Omega/(2\gamma)}
\frac{1}{1 - \Lambda^{1,1}_{1,1}\Omega/(\gamma + D_{\mathrm{r}})} =
\mathrm{abpStationaryPhi20}(\Omega, w, \gamma, D_{\mathrm{r}}, \tilde{\beta})$. -/
theorem abpStationaryPhi20_eq_geometric_series (μ w : ℝ) {Ω γ Dr : ℝ}
    (hΩ : 0 < Ω) (hγ : γ ≠ 0) (hγDr : γ + Dr ≠ 0)
    (hconv2 : ‖abpFrictionVertex μ Ω 2 2 0 0 * Ω / (2 * γ)‖ < 1)
    (hconv1 : ‖abpFrictionVertex μ Ω 1 1 1 1 * Ω / (γ + Dr)‖ < 1)
    (h2β : 2 + beta2D μ Ω γ ≠ 0)
    (hden : γ + Dr + beta2D μ Ω γ * γ ≠ 0) :
    (∑' k : ℕ,
        Ω * (abpFrictionVertex μ Ω 2 0 0 0 * Ω / (2 * γ)) *
          (abpFrictionVertex μ Ω 2 2 0 0 * Ω / (2 * γ)) ^ k) +
      2 * Ω *
        (abpSelfPropulsionVertex γ w Ω 2 1 0 1 * abpSelfPropulsionVertex γ w Ω 1 0 1 0 *
          Ω ^ 2 / (2 * γ * (γ + Dr))) *
        (∑' k : ℕ, (abpFrictionVertex μ Ω 2 2 0 0 * Ω / (2 * γ)) ^ k) *
        (∑' l : ℕ, (abpFrictionVertex μ Ω 1 1 1 1 * Ω / (γ + Dr)) ^ l) =
      abpStationaryPhi20 Ω w γ Dr (beta2D μ Ω γ) := by
  have hΩne : Ω ≠ 0 := hΩ.ne'
  have hden' : γ + Dr + γ * beta2D μ Ω γ ≠ 0 := mt (fun h => by linear_combination h) hden
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hconv2, tsum_geometric_of_norm_lt_one hconv1]
  have h20 : abpFrictionVertex μ Ω 2 0 0 0 = -(γ * beta2D μ Ω γ / Ω) :=
    abpFrictionVertex_two_zero_zero μ hΩ hγ
  have h22 : abpFrictionVertex μ Ω 2 2 0 0 = -(γ * beta2D μ Ω γ / Ω) :=
    abpFrictionVertex_two_two_zero μ hΩ hγ
  have h11 : abpFrictionVertex μ Ω 1 1 1 1 = -(γ * beta2D μ Ω γ / Ω) :=
    abpFrictionVertex_one_one_diag μ hΩ hγ 1
  have hυ21 : abpSelfPropulsionVertex γ w Ω 2 1 0 1 = γ * w / (2 * Ω ^ 2) := by
    simp [abpSelfPropulsionVertex]
  have hυ10 : abpSelfPropulsionVertex γ w Ω 1 0 1 0 = γ * w / (2 * Ω ^ 2) := by
    simp [abpSelfPropulsionVertex]
  have h1β : 1 + beta2D μ Ω γ / 2 ≠ 0 := by
    intro h0; apply h2β; linarith
  rw [h20, h22, h11, hυ21, hυ10, abpStationaryPhi20]
  have hr2 : 1 - -(γ * beta2D μ Ω γ / Ω) * Ω / (2 * γ) = 1 + beta2D μ Ω γ / 2 := by
    field_simp [hΩne, hγ]
    ring
  have hr1 :
      1 - -(γ * beta2D μ Ω γ / Ω) * Ω / (γ + Dr) =
        (γ + Dr + beta2D μ Ω γ * γ) / (γ + Dr) := by
    field_simp [hΩne, hγDr]
    ring
  rw [hr2, hr1]
  field_simp [hΩne, hγ, hγDr, h2β, h1β, hden, hden']
  ring

/-! ### 4. Time-Dependent ABP Propagator Resummation and Inverse Fourier Transforms -/

/-- Geometric resummation of the $(1, 0) \to (1, 0)$ ABP propagator chain (`main.tex:1147–1148`):
$\sum_{\ell=0}^\infty \Omega G(1, 0, \omega) (\Omega G(1, 0, \omega)\Lambda^{1,1}_{0,0})^\ell =
\frac{\Omega}{-i\omega + \gamma(1 + \tilde{\beta}) + r}$. -/
theorem tsum_abpPropagator1010 (μ : ℝ) {Ω γ Dr r : ℝ} (hΩ : 0 < Ω) (hγ : γ ≠ 0) (ω : ℂ)
    (hnorm :
      ‖(Ω : ℂ) * abpBarePropagator γ Dr r 1 0 ω * (abpFrictionVertex μ Ω 1 1 0 0 : ℂ)‖ < 1)
    (hden0 : -Complex.I * ω + ((γ + r : ℝ) : ℂ) ≠ 0)
    (hdenβ : -Complex.I * ω + ((γ * (1 + beta2D μ Ω γ) + r : ℝ) : ℂ) ≠ 0) :
    (∑' l : ℕ,
      (Ω : ℂ) * abpBarePropagator γ Dr r 1 0 ω *
        ((Ω : ℂ) * abpBarePropagator γ Dr r 1 0 ω *
          (abpFrictionVertex μ Ω 1 1 0 0 : ℂ)) ^ l) =
      (Ω : ℂ) / (-Complex.I * ω + ((γ * (1 + beta2D μ Ω γ) + r : ℝ) : ℂ)) := by
  let q : ℂ :=
    (Ω : ℂ) * abpBarePropagator γ Dr r 1 0 ω * (abpFrictionVertex μ Ω 1 1 0 0 : ℂ)
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm]
  have h11 : (abpFrictionVertex μ Ω 1 1 0 0 : ℂ) = -((γ * beta2D μ Ω γ : ℝ) : ℂ) / (Ω : ℂ) := by
    rw [abpFrictionVertex_one_one_zero μ hΩ hγ]
    push_cast
    ring
  have hG : abpBarePropagator γ Dr r 1 0 ω = 1 / (-Complex.I * ω + ((γ + r : ℝ) : ℂ)) := by
    simp [abpBarePropagator]
  have hΩc : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ.ne'
  have hq : q = -((γ * beta2D μ Ω γ : ℝ) : ℂ) / (-Complex.I * ω + ((γ + r : ℝ) : ℂ)) := by
    dsimp [q]
    rw [hG, h11]
    field_simp [hden0, hΩc]
  have h1mq : 1 - q =
      (-Complex.I * ω + ((γ * (1 + beta2D μ Ω γ) + r : ℝ) : ℂ)) /
        (-Complex.I * ω + ((γ + r : ℝ) : ℂ)) := by
    rw [hq, one_sub_div hden0]
    congr 1
    push_cast
    ring
  have hdenβ' :
      -(Complex.I * ω) + ((γ : ℂ) + (γ : ℂ) * (beta2D μ Ω γ : ℂ) + (r : ℂ)) ≠ 0 := by
    push_cast at hdenβ
    exact mt (fun h => by linear_combination h) hdenβ
  have hq_eq :
      (Ω : ℂ) * abpBarePropagator γ Dr r 1 0 ω * (abpFrictionVertex μ Ω 1 1 0 0 : ℂ) = q := rfl
  rw [hq_eq, hG, h1mq, inv_div]
  field_simp [hden0, hdenβ, hdenβ']
  rw [← neg_mul]
  conv_lhs => arg 1; rw [← mul_one (-Complex.I * ω + ((γ + r : ℝ) : ℂ))]
  exact mul_div_mul_left 1 _ hden0

/-- Geometric resummation of the $(1, 0) \to (0, 1)$ ABP propagator chain (`main.tex:1156`):
$\sum_{\ell=0}^\infty \Omega^2 G(1, 0, \omega) \Upsilon^{1,0}_{0,1} G(0, 1, \omega)
(\Omega G(1, 0, \omega)\Lambda^{1,1}_{0,0})^\ell =
\frac{\gamma w}{2} \frac{1}{(-i\omega + \gamma(1 + \tilde{\beta}) + r)
(-i\omega + D_{\mathrm{r}} + r)}$. -/
theorem tsum_abpPropagator1001 (μ w : ℝ) {Ω γ Dr r : ℝ} (hΩ : 0 < Ω) (hγ : γ ≠ 0) (ω : ℂ)
    (hnorm :
      ‖(Ω : ℂ) * abpBarePropagator γ Dr r 1 0 ω * (abpFrictionVertex μ Ω 1 1 0 0 : ℂ)‖ < 1)
    (hden0 : -Complex.I * ω + ((γ + r : ℝ) : ℂ) ≠ 0)
    (hdenβ : -Complex.I * ω + ((γ * (1 + beta2D μ Ω γ) + r : ℝ) : ℂ) ≠ 0)
    (hdenDr : -Complex.I * ω + ((Dr + r : ℝ) : ℂ) ≠ 0) :
    (∑' l : ℕ,
      (Ω : ℂ) ^ 2 * abpBarePropagator γ Dr r 1 0 ω *
        (abpSelfPropulsionVertex γ w Ω 1 0 0 1 : ℂ) * abpBarePropagator γ Dr r 0 1 ω *
        ((Ω : ℂ) * abpBarePropagator γ Dr r 1 0 ω *
          (abpFrictionVertex μ Ω 1 1 0 0 : ℂ)) ^ l) =
      ((γ * w / 2 : ℝ) : ℂ) /
        ((-Complex.I * ω + ((γ * (1 + beta2D μ Ω γ) + r : ℝ) : ℂ)) *
          (-Complex.I * ω + ((Dr + r : ℝ) : ℂ))) := by
  have hΩc : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ.ne'
  have hrew :
      (fun l : ℕ =>
        (Ω : ℂ) ^ 2 * abpBarePropagator γ Dr r 1 0 ω *
          (abpSelfPropulsionVertex γ w Ω 1 0 0 1 : ℂ) * abpBarePropagator γ Dr r 0 1 ω *
          ((Ω : ℂ) * abpBarePropagator γ Dr r 1 0 ω *
            (abpFrictionVertex μ Ω 1 1 0 0 : ℂ)) ^ l) =
      fun l : ℕ =>
        ((Ω : ℂ) * (abpSelfPropulsionVertex γ w Ω 1 0 0 1 : ℂ) *
            abpBarePropagator γ Dr r 0 1 ω) *
          ((Ω : ℂ) * abpBarePropagator γ Dr r 1 0 ω *
            ((Ω : ℂ) * abpBarePropagator γ Dr r 1 0 ω *
              (abpFrictionVertex μ Ω 1 1 0 0 : ℂ)) ^ l) := by
    ext l
    ring
  rw [hrew, tsum_mul_left, tsum_abpPropagator1010 μ hΩ hγ ω hnorm hden0 hdenβ]
  have hυ : (abpSelfPropulsionVertex γ w Ω 1 0 0 1 : ℂ) =
      ((γ * w : ℝ) : ℂ) / (2 * (Ω : ℂ) ^ 2) := by
    simp [abpSelfPropulsionVertex]
  have hG01 : abpBarePropagator γ Dr r 0 1 ω = 1 / (-Complex.I * ω + ((Dr + r : ℝ) : ℂ)) := by
    simp [abpBarePropagator]
  have hdenβ' :
      -(Complex.I * ω) + ((γ : ℂ) + (γ : ℂ) * (beta2D μ Ω γ : ℂ) + (r : ℂ)) ≠ 0 := by
    push_cast at hdenβ
    exact mt (fun h => by linear_combination h) hdenβ
  have hdenDr' : -(Complex.I * ω) + ((Dr : ℂ) + (r : ℂ)) ≠ 0 := by
    push_cast at hdenDr
    exact mt (fun h => by linear_combination h) hdenDr
  rw [hυ, hG01]
  push_cast
  field_simp [hΩc, hdenβ, hdenDr, hdenβ', hdenDr']

/-- Partial-fraction identity for the two-pole propagator product (`main.tex:1156–1157`):
$\frac{1}{(-i\omega + a)(-i\omega + b)} = \frac{1}{a - b}\bigl(\frac{1}{-i\omega + b} -
\frac{1}{-i\omega + a}\bigr)$. -/
theorem inv_mul_propagator_partial_fraction {a b : ℝ} (hab : a ≠ b) (ω : ℂ)
    (ha : -Complex.I * ω + (a : ℂ) ≠ 0) (hb : -Complex.I * ω + (b : ℂ) ≠ 0) :
    1 / ((-Complex.I * ω + (a : ℂ)) * (-Complex.I * ω + (b : ℂ))) =
      (1 / ((a - b : ℝ) : ℂ)) *
        (1 / (-Complex.I * ω + (b : ℂ)) - 1 / (-Complex.I * ω + (a : ℂ))) := by
  have habc : ((a - b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hab)
  rw [div_sub_div _ _ hb ha, div_mul_div_comm, one_mul,
    div_eq_div_iff (mul_ne_zero ha hb) (mul_ne_zero habc (mul_ne_zero hb ha))]
  push_cast
  ring

/-- Symmetric inverse Fourier transform of the $(1, 0) \to (0, 1)$ propagator for $a =
\gamma(1 + \tilde{\beta}) > 0$, $b = D_{\mathrm{r}} > 0$, $a \ne b$, and $\tau = t - t' > 0$
(`main.tex:1157`):
$\lim_{R \to \infty} \frac{1}{2\pi} \int_{-R}^R \mathrm{d}\omega\,\mathrm{e}^{-i\omega\tau}
\frac{\gamma w / 2}{(-i\omega + a)(-i\omega + b)} =
\frac{w\gamma}{2(a - b)} (\mathrm{e}^{-b\tau} - \mathrm{e}^{-a\tau})$. -/
theorem tendsto_symmetric_invFourier_abpPropagator1001 {γ w a b τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hτ : 0 < τ) :
    Tendsto
      (fun R : ℝ =>
        (1 / (2 * Real.pi : ℂ)) *
          ∫ ω in (-R)..R,
            Complex.exp (-Complex.I * ω * τ) *
              (((γ * w / 2 : ℝ) : ℂ) /
                ((-Complex.I * ω + (a : ℂ)) * (-Complex.I * ω + (b : ℂ)))))
      atTop
      (𝓝 (((w * γ / (2 * (a - b))) * (Real.exp (-b * τ) - Real.exp (-a * τ)) : ℝ) : ℂ)) := by
  have hdena : ∀ ω : ℝ, -Complex.I * (ω : ℂ) + (a : ℂ) ≠ 0 := by
    intro ω h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hdenb : ∀ ω : ℝ, -Complex.I * (ω : ℂ) + (b : ℂ) ≠ 0 := by
    intro ω h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  let c : ℂ := ((γ * w / 2 : ℝ) : ℂ) * (1 / ((a - b : ℝ) : ℂ))
  have hrew :
      (fun R : ℝ =>
        (1 / (2 * Real.pi : ℂ)) *
          ∫ ω in (-R)..R,
            Complex.exp (-Complex.I * ω * τ) *
              (((γ * w / 2 : ℝ) : ℂ) /
                ((-Complex.I * ω + (a : ℂ)) * (-Complex.I * ω + (b : ℂ))))) =
      fun R : ℝ =>
        c * ((1 / (2 * Real.pi : ℂ)) *
          ∫ ω in (-R)..R, Complex.exp (-Complex.I * ω * τ) * (1 / (-Complex.I * ω + (b : ℂ)))) -
        c * ((1 / (2 * Real.pi : ℂ)) *
          ∫ ω in (-R)..R, Complex.exp (-Complex.I * ω * τ) * (1 / (-Complex.I * ω + (a : ℂ)))) := by
    ext R
    have hfn :
        (fun ω : ℝ =>
          Complex.exp (-Complex.I * ω * τ) *
            (((γ * w / 2 : ℝ) : ℂ) /
              ((-Complex.I * ω + (a : ℂ)) * (-Complex.I * ω + (b : ℂ))))) =
        fun ω : ℝ =>
          c * (Complex.exp (-Complex.I * ω * τ) * (1 / (-Complex.I * ω + (b : ℂ)))) -
            c * (Complex.exp (-Complex.I * ω * τ) * (1 / (-Complex.I * ω + (a : ℂ)))) := by
      ext ω
      have hpf := inv_mul_propagator_partial_fraction hab (ω : ℂ) (hdena ω) (hdenb ω)
      calc Complex.exp (-Complex.I * ω * τ) *
            (((γ * w / 2 : ℝ) : ℂ) /
              ((-Complex.I * ω + (a : ℂ)) * (-Complex.I * ω + (b : ℂ))))
          = Complex.exp (-Complex.I * ω * τ) * (((γ * w / 2 : ℝ) : ℂ) *
              (1 / ((-Complex.I * ω + (a : ℂ)) * (-Complex.I * ω + (b : ℂ))))) := by ring
        _ = Complex.exp (-Complex.I * ω * τ) * (((γ * w / 2 : ℝ) : ℂ) *
              ((1 / ((a - b : ℝ) : ℂ)) *
                (1 / (-Complex.I * ω + (b : ℂ)) - 1 / (-Complex.I * ω + (a : ℂ))))) := by
              rw [hpf]
        _ = c * (Complex.exp (-Complex.I * ω * τ) * (1 / (-Complex.I * ω + (b : ℂ)))) -
              c * (Complex.exp (-Complex.I * ω * τ) * (1 / (-Complex.I * ω + (a : ℂ)))) := by
              dsimp [c]
              ring
    have hintb : IntervalIntegrable
        (fun ω : ℝ => c * (Complex.exp (-Complex.I * ω * τ) * (1 / (-Complex.I * ω + (b : ℂ)))))
        volume (-R) R :=
      Continuous.intervalIntegrable (by fun_prop) (-R) R
    have hinta : IntervalIntegrable
        (fun ω : ℝ => c * (Complex.exp (-Complex.I * ω * τ) * (1 / (-Complex.I * ω + (a : ℂ)))))
        volume (-R) R :=
      Continuous.intervalIntegrable (by fun_prop) (-R) R
    rw [hfn, intervalIntegral.integral_sub hintb hinta,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  rw [hrew]
  have hlimb := tendsto_symmetric_invFourier_barePropagator hb τ
  have hlima := tendsto_symmetric_invFourier_barePropagator ha τ
  simp only [hτ, ↓reduceIte] at hlimb hlima
  have hsub := (hlimb.const_mul c).sub (hlima.const_mul c)
  convert hsub using 2
  have habc : ((a - b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hab)
  dsimp [c]
  push_cast
  field_simp [habc]

/-! ### 5. Velocity–Velocity Correlation Function and Effective Diffusion Coefficient -/

/-- Second-order truncated stationary $x$-axis velocity–velocity correlation function
$\langle v(t) v(t') \rangle$ for elapsed time $\tau = t - t'$ (`eq:abp_velo_corr`, Eq. 72). -/
noncomputable def abpVelocityCorrX (Ω w γ Dr βtilde τ : ℝ) : ℝ :=
  if 0 < τ then
    Ω ^ 2 * Real.exp (-γ * (1 + βtilde) * τ) * (1 - βtilde / (1 + βtilde / 2)) +
      γ * w ^ 2 * Real.exp (-γ * (1 + βtilde) * τ) /
        (2 * (γ + Dr + γ * βtilde) * (1 + βtilde / 2)) +
      ((Real.exp (-Dr * τ) - Real.exp (-γ * (1 + βtilde) * τ)) / (γ + βtilde * γ - Dr)) *
        (w ^ 2 * γ ^ 2 / (2 * (γ + Dr + βtilde * γ)))
  else 0

theorem abpVelocityCorrX_def (Ω w γ Dr βtilde τ : ℝ) :
    abpVelocityCorrX Ω w γ Dr βtilde τ =
      if 0 < τ then
        Ω ^ 2 * Real.exp (-γ * (1 + βtilde) * τ) * (1 - βtilde / (1 + βtilde / 2)) +
          γ * w ^ 2 * Real.exp (-γ * (1 + βtilde) * τ) /
            (2 * (γ + Dr + γ * βtilde) * (1 + βtilde / 2)) +
          ((Real.exp (-Dr * τ) - Real.exp (-γ * (1 + βtilde) * τ)) / (γ + βtilde * γ - Dr)) *
            (w ^ 2 * γ ^ 2 / (2 * (γ + Dr + βtilde * γ)))
      else 0 := by
  simp [abpVelocityCorrX]

theorem abpVelocityCorrX_of_nonpos {Ω w γ Dr βtilde τ : ℝ} (hτ : τ ≤ 0) :
    abpVelocityCorrX Ω w γ Dr βtilde τ = 0 := by
  simp [abpVelocityCorrX, not_lt.mpr hτ]

/-- Mode-decomposition identity (`main.tex:1120`, Eq. 67): `abpVelocityCorrX` equals the exact
diagrammatic combination
$C_{10,10}(\tau)\bigl(2\langle\phi_{2,0}\tilde{\phi}_{0,0}\rangle +
\langle\phi_{0,0}\tilde{\phi}_{0,0}\rangle\bigr) +
2\,C_{10,01}(\tau)\langle\phi_{1,1}\tilde{\phi}_{0,0}\rangle$ for $\tau > 0$. -/
theorem abpVelocityCorrX_eq_mode_combination {Ω w γ Dr βtilde τ : ℝ}
    (hΩ : Ω ≠ 0) (h2β : 2 + βtilde ≠ 0) (hden : γ + Dr + βtilde * γ ≠ 0) (hτ : 0 < τ) :
    abpVelocityCorrX Ω w γ Dr βtilde τ =
      (Ω * Real.exp (-(γ + γ * βtilde) * τ)) *
        (2 * abpStationaryPhi20 Ω w γ Dr βtilde + abpStationaryPhi00 Ω) +
      2 * ((w * γ / (2 * (γ + βtilde * γ - Dr))) *
        (Real.exp (-Dr * τ) - Real.exp (-γ * (1 + βtilde) * τ))) *
        abpStationaryPhi11 w γ Dr βtilde := by
  have h1β : 1 + βtilde / 2 ≠ 0 := by
    intro h0; apply h2β; linarith
  have hden' : γ + Dr + γ * βtilde ≠ 0 := mt (fun h => by linear_combination h) hden
  have hexp : -(γ + γ * βtilde) * τ = -γ * (1 + βtilde) * τ := by ring
  simp only [abpVelocityCorrX, hτ, ↓reduceIte, abpStationaryPhi20, abpStationaryPhi00,
    abpStationaryPhi11, hexp]
  field_simp [hΩ, h2β, h1β, hden, hden']
  ring

/-- Second-order truncated effective diffusion coefficient $D_{\mathrm{eff}}^{(2)}$ for a 2D
active Brownian particle with dry friction (`eq:abp_effD`, Eq. 73):
$D_{\mathrm{eff}}^{(2)} = \frac{D}{1 + \tilde{\beta}}\bigl(1 -
\frac{\tilde{\beta}}{1 + \tilde{\beta}/2}\bigr) +
\frac{w^2}{2(\gamma + D_{\mathrm{r}} + \gamma\tilde{\beta})(1 + \tilde{\beta})
(1 + \tilde{\beta}/2)} +
\frac{w^2\gamma}{2D_{\mathrm{r}}(\gamma + D_{\mathrm{r}} + \gamma\tilde{\beta})
(1 + \tilde{\beta})}$. -/
noncomputable def abpEffDiffusion (D w γ Dr βtilde : ℝ) : ℝ :=
  (D / (1 + βtilde)) * (1 - βtilde / (1 + βtilde / 2)) +
    w ^ 2 / (2 * (γ + Dr + γ * βtilde) * (1 + βtilde) * (1 + βtilde / 2)) +
    w ^ 2 * γ / (2 * Dr * (γ + Dr + γ * βtilde) * (1 + βtilde))

theorem abpEffDiffusion_def (D w γ Dr βtilde : ℝ) :
    abpEffDiffusion D w γ Dr βtilde =
      (D / (1 + βtilde)) * (1 - βtilde / (1 + βtilde / 2)) +
        w ^ 2 / (2 * (γ + Dr + γ * βtilde) * (1 + βtilde) * (1 + βtilde / 2)) +
        w ^ 2 * γ / (2 * Dr * (γ + Dr + γ * βtilde) * (1 + βtilde)) := by
  simp [abpEffDiffusion]

/-- Green–Kubo derivation of the ABP effective diffusion coefficient (`eq:abp_effD`, Eq. 73)
from the 1D projected velocity–velocity correlation function `abpVelocityCorrX` (`eq:abp_velo_corr`,
Eq. 72) with $\Omega^2 = D\gamma$:
$\int_0^\infty \langle v(\tau) v(0) \rangle\,\mathrm{d}\tau = D_{\mathrm{eff}}^{(2)}$. -/
theorem greenKuboDiffusion_abpVelocityCorr {D w γ Dr βtilde : ℝ}
    (hD : 0 < D) (hγ : 0 < γ) (hDr : 0 < Dr) (hβ : -1 < βtilde)
    (hdiff : γ + βtilde * γ - Dr ≠ 0) (hden : γ + Dr + βtilde * γ ≠ 0) :
    greenKuboDiffusion 1 (abpVelocityCorrX (Real.sqrt (D * γ)) w γ Dr βtilde) =
      abpEffDiffusion D w γ Dr βtilde := by
  have h1β : 0 < 1 + βtilde := by linarith
  have ha : 0 < γ * (1 + βtilde) := mul_pos hγ h1β
  have h2β : 2 + βtilde ≠ 0 := by linarith
  have h12β : 1 + βtilde / 2 ≠ 0 := by linarith
  have hΩsq : Real.sqrt (D * γ) ^ 2 = D * γ := Real.sq_sqrt (mul_nonneg hD.le hγ.le)
  let c1 : ℝ :=
    Real.sqrt (D * γ) ^ 2 * (1 - βtilde / (1 + βtilde / 2)) +
      γ * w ^ 2 / (2 * (γ + Dr + γ * βtilde) * (1 + βtilde / 2)) -
      (w ^ 2 * γ ^ 2 / (2 * (γ + Dr + βtilde * γ))) / (γ + βtilde * γ - Dr)
  let c2 : ℝ :=
    (w ^ 2 * γ ^ 2 / (2 * (γ + Dr + βtilde * γ))) / (γ + βtilde * γ - Dr)
  have hae :
      (fun τ : ℝ => abpVelocityCorrX (Real.sqrt (D * γ)) w γ Dr βtilde τ) =ᵐ[
        volume.restrict (Set.Ioi (0 : ℝ))]
      fun τ : ℝ => c1 * Real.exp (-(γ * (1 + βtilde)) * τ) + c2 * Real.exp (-Dr * τ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτpos : 0 < τ := hτ
    have hexp : -γ * (1 + βtilde) * τ = -(γ * (1 + βtilde)) * τ := by ring
    simp only [abpVelocityCorrX, hτpos, ↓reduceIte, hexp]
    dsimp [c1, c2]
    ring
  have hint1 : IntegrableOn (fun τ : ℝ => c1 * Real.exp (-(γ * (1 + βtilde)) * τ)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -(γ * (1 + βtilde))) (by linarith) 0).const_mul c1
  have hint2 : IntegrableOn (fun τ : ℝ => c2 * Real.exp (-Dr * τ)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -Dr) (by linarith) 0).const_mul c2
  rw [greenKuboDiffusion_def, div_self one_ne_zero, one_mul,
    integral_congr_ae hae,
    integral_add hint1 hint2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_exp_mul_Ioi (a := -(γ * (1 + βtilde))) (by linarith) 0,
    integral_exp_mul_Ioi (a := -Dr) (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]
  dsimp [c1, c2]
  rw [hΩsq, abpEffDiffusion]
  have hγne : γ ≠ 0 := hγ.ne'
  have hDrne : Dr ≠ 0 := hDr.ne'
  have h1βne : 1 + βtilde ≠ 0 := h1β.ne'
  have hden' : Dr + βtilde * γ + γ ≠ 0 := mt (fun h => by linear_combination h) hden
  have hden'' : γ + Dr + γ * βtilde ≠ 0 := mt (fun h => by linear_combination h) hden
  have hdiff' : -Dr + βtilde * γ + γ ≠ 0 := mt (fun h => by linear_combination h) hdiff
  field_simp [hγne, hDrne, h1βne, h2β, h12β, hdiff, hdiff', hden, hden', hden'']
  have hu : (-Dr + βtilde * γ + γ)⁻¹ * (-Dr + βtilde * γ + γ) = 1 := inv_mul_cancel₀ hdiff'
  linear_combination (βtilde * γ + 2 * γ) * w ^ 2 * hu

/-- Zero-dry-friction limit (`eq:effeD_abp_no_fric`, Eq. 74): when $\tilde{\beta} = 0$,
$D_{\mathrm{r}} \ne 0$, and $\gamma + D_{\mathrm{r}} \ne 0$, $D_{\mathrm{eff}}^{(2)}$ reduces to
the isolated ABP diffusion coefficient $D_0 = D + w^2 / (2D_{\mathrm{r}})$. -/
theorem abpEffDiffusion_zero_beta (D w : ℝ) {γ Dr : ℝ}
    (hDr : Dr ≠ 0) (hγDr : γ + Dr ≠ 0) :
    abpEffDiffusion D w γ Dr 0 = isolatedAbpDiffusion D w Dr := by
  simp only [abpEffDiffusion, isolatedAbpDiffusion_def, add_zero, zero_div, sub_zero, mul_one,
    mul_zero]
  field_simp [hDr, hγDr]
  ring

/-- First-order dry-friction expansion (`eq:abp_effD_first_order`, Eq. 75):
$D_{\mathrm{eff}}^{(2)} = D(1 - 2\tilde{\beta}) +
\frac{w^2}{2D_{\mathrm{r}}}\bigl(1 - \frac{3D_{\mathrm{r}} + 4\gamma}{2(D_{\mathrm{r}} + \gamma)}
\tilde{\beta}\bigr) + \mathcal{O}(\tilde{\beta}^2)$, with exact remainder proportional to
$\tilde{\beta}^2$. -/
theorem abpEffDiffusion_sub_firstOrder (D w γ Dr β : ℝ)
    (hDr : Dr ≠ 0) (hγDr : Dr + γ ≠ 0) (h1β : 1 + β ≠ 0)
    (h2β : 2 + β ≠ 0) (hden : γ + Dr + γ * β ≠ 0) :
    abpEffDiffusion D w γ Dr β -
      (D * (1 - 2 * β) +
        (w ^ 2 / (2 * Dr)) * (1 - ((3 * Dr + 4 * γ) / (2 * (Dr + γ))) * β)) =
    β ^ 2 *
      (D * (5 + 2 * β) / ((1 + β) * (2 + β)) +
        w ^ 2 *
          ((7 * Dr ^ 2 + 17 * Dr * γ + 12 * γ ^ 2) +
            β * (3 * Dr ^ 2 + 14 * Dr * γ + 14 * γ ^ 2) +
            β ^ 2 * γ * (3 * Dr + 4 * γ)) /
          (4 * Dr * (Dr + γ) * (γ + Dr + γ * β) * (1 + β) * (2 + β))) := by
  have h12β : 1 + β / 2 ≠ 0 := by
    intro h0; apply h2β; linarith
  have hden' : Dr + β * γ + γ ≠ 0 := mt (fun h => by linear_combination h) hden
  rw [abpEffDiffusion, show γ + Dr + γ * β = Dr + β * γ + γ by ring]
  field_simp [hDr, hγDr, h1β, h2β, h12β, hden']
  ring

end

end Papers.arxiv_2406_03817
