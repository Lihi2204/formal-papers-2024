module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Pham, Florian Faucher, Damien Fournier,
   Hélène Barucq, Laurent Gizon, "Assembling algorithm for Green's tensors and absorbing
   boundary conditions for Galbrun's equation in radial symmetry", arXiv:2401.17080 (v2),
   https://arxiv.org/abs/2401.17080. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17080.AbsorbingBC
public import Papers.arxiv_2401_17080.ModalODE

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Atmospheric Asymptotics, First-Order System, and Zero-Gravity Radial Reduction

Formalizes the square-root branch consistency of the Liouville factor and guarded $L^2$ relative
error characterization, the Section 4 infinity asymptotics of the centrifugal exponent and modal
Schrödinger potential together with the radiative-zone buoyancy frequency, the Section 3.4
regularized coefficients, first-order homogeneous ODE system, and absorbing boundary condition
conjugation, and the Section 6 zero-gravity approximation and 3D radial Galbrun-to-modal-ODE
reduction of Ha Pham, Florian Faucher, Damien Fournier, Hélène Barucq, and Laurent Gizon,
*Assembling algorithm for Green's tensors and absorbing boundary conditions for Galbrun's
equation in radial symmetry* (`arXiv:2401.17080v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_17080.SolarBackground.liouvilleFactor_eq_sqrtUpper`,
  `Papers.arxiv_2401_17080.l2RelErr_eq_zero_iff`: Upper-half-plane square-root representation
  of $\mathfrak{I}_\ell$ and guarded $L^2$ relative error vanishing criterion.
- `Papers.arxiv_2401_17080.SolarBackground.tendsto_nuSq_sub_quarter_atTop`,
  `tendsto_neg_potentialV_atTop`, `tendsto_mul_sq_neg_potentialV_sub_potQG_atTop`,
  `buoyancyFreq`, `buoyancyFreqRad`, `le_buoyancyFreqRad`: Infinity limits of
  $\nu_\ell^2 - 1/4$, $-V_\ell$, and $r^2((-V_\ell) - Q_\ell^{\mathrm{G}})$, and radiative-zone
  maximum buoyancy frequency $N_{\mathrm{rad}}$.
- `Papers.arxiv_2401_17080.SolarBackground.qReg1`, `qReg2`, `qReg3`,
  `FirstOrderHomogeneous`, `firstOrderHomogeneous_iff_Lorigin`, `origABCCoeff`,
  `abc_conjugation_iff`, `abc_firstOrder_bc_iff`: Regularized ODE coefficients, first-order
  system equivalence with $\mathfrak{L}_\ell$, and ABC conjugation.
- `Papers.arxiv_2401_17080.SolarBackground.galbrunOp_zero_gravity`, `radialField3`,
  `SolarBackground.galbrunOp_radial_eq_Lorigin_zero`: Zero-gravity Galbrun operator reduction and
  exact 3D radial vector-field reduction to $\mathfrak{L}_0$.

## Source correspondence

- `sections/1.intro_v2.tex`: Equation `main_eqn_Galbrun`.
- `sections/2.notations_v3.tex`: Equation `unif_inth_ell`.
- `sections/3.forward.tex`: Equations `coeffq::def`, `phasefcn::def`,
  `eq:rbc-equivalent:origin-conj`, `eq:first-order-assemble_1`, `eq:first-order-assemble_2`,
  `sqrt::def`, `infbehavior`, `Buoyrad_freq::def`, `QGell::def`, and `muell::def`.
- `sections/4.numerics_01.tex`: Equations `eq:numeric:conjug-original_dirac` and `eq:error:norm`.
- `sections/4.numerics_02_spectrum.tex`: Equation `eq:zero-gravity_approximation` and the
  accompanying zero-gravity Galbrun remark.

## Formalization Notes

In `sections/3.forward.tex` (Eq. `eq:rbc-equivalent:origin-conj`, line 1487), for the Liouville
relation $u = \mathfrak{I}_\ell \tilde{u}$, the left-hand side prints
$u' = \mathcal{Z}_{\mathrm{abc}} u$ instead of
$\tilde{u}' = \mathcal{Z}_{\mathrm{abc}} \tilde{u}$; the repaired equivalence is established in
`SolarBackground.abc_conjugation_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_17080

open scoped Real Topology

/-! ### Square-root branch consistency and guarded $L^2$ relative error -/

namespace SolarBackground

variable (B : SolarBackground)

/-- Consistency of the principal-branch definition of $\mathfrak{I}_\ell$ with the
upper-half-plane square root $\sqrt{\cdot}$ for $\omega \ge 0$ and $r \ge 0$. -/
theorem liouvilleFactor_eq_sqrtUpper {ω r : ℝ} (ℓ : ℕ) (hω : 0 ≤ ω) (hr : 0 ≤ r) :
    B.liouvilleFactor ω ℓ r =
      (1 / ((r * B.c0 r * Real.sqrt (B.rho0 r) : ℝ) : ℂ)) *
        (sqrtUpper (B.Fell ω ℓ r) / sqrtUpper (B.F0 ω r)) := by
  have hΓ : 0 ≤ B.Gamma ω r := B.Gamma_nonneg ω r hr
  have hRsun : 0 < B.Rsun := B.Rsun_pos
  have him_Fell : 0 ≤ (B.Fell ω ℓ r).im := by rw [B.Fell_im]; positivity
  have him_F0 : 0 ≤ (B.F0 ω r).im := by rw [B.F0_im]; positivity
  rw [B.liouvilleFactor_def, ← sqrtPrincipal_def, ← sqrtPrincipal_def,
    sqrtUpper_eq_sqrtPrincipal_of_im_nonneg him_Fell,
    sqrtUpper_eq_sqrtPrincipal_of_im_nonneg him_F0]

end SolarBackground

/-- Guarded vanishing characterization of the $L^2(a, b)$ relative error: for square-integrable
fields with $w^{\mathrm{ref}}$ not almost-everywhere zero on $(a, b)$, `l2RelErr` vanishes if and
only if $w^{\mathrm{ref}} = w^{\mathrm{num}}$ almost everywhere on $(a, b)$. -/
theorem l2RelErr_eq_zero_iff {wRef wNum : ℝ → ℂ} {a b : ℝ}
    (hRef : MeasureTheory.MemLp wRef 2 (MeasureTheory.volume.restrict (Set.Ioo a b)))
    (hNum : MeasureTheory.MemLp wNum 2 (MeasureTheory.volume.restrict (Set.Ioo a b)))
    (hRef0 : ¬(wRef =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a b)] 0)) :
    l2RelErr wRef wNum a b = 0 ↔
      wRef =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a b)] wNum := by
  set μ := MeasureTheory.volume.restrict (Set.Ioo a b)
  constructor
  · intro h
    have hden_ne : (MeasureTheory.eLpNorm wRef 2 μ).toReal ≠ 0 := by
      rw [ne_eq, ENNReal.toReal_eq_zero_iff, not_or]
      refine ⟨fun hz ↦ hRef0 ((MeasureTheory.eLpNorm_eq_zero_iff (by norm_num)).mp hz),
        ne_of_lt hRef.eLpNorm_lt_top⟩
    rw [l2RelErr_def, div_eq_zero_iff] at h
    have hnum_zero : (MeasureTheory.eLpNorm (fun r ↦ wRef r - wNum r) 2 μ).toReal = 0 :=
      h.resolve_right hden_ne
    have hSub : MeasureTheory.MemLp (fun r ↦ wRef r - wNum r) 2 μ := hRef.sub hNum
    have heLp : MeasureTheory.eLpNorm (fun r ↦ wRef r - wNum r) 2 μ = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp hnum_zero).resolve_right (ne_of_lt hSub.eLpNorm_lt_top)
    have hae := (MeasureTheory.eLpNorm_eq_zero_iff (by norm_num)).mp heLp
    filter_upwards [hae] with r hr
    exact sub_eq_zero.mp hr
  · exact l2RelErr_eq_zero_of_ae_eq

/-! ### Atmospheric infinity asymptotics and radiative-zone buoyancy frequency -/

namespace SolarBackground

variable (B : SolarBackground)

/-- Asymptotic limit $\lim_{r \to \infty} r^2 \phi_0'(r) = G R_{\mathrm{S}}^2 \mathfrak{m}$. -/
theorem tendsto_mul_sq_phi0Deriv_atTop :
    Filter.Tendsto (fun r ↦ r ^ 2 * B.phi0Deriv r) Filter.atTop
      (nhds (B.G * B.Rsun ^ 2 * B.totalSolarMass)) := by
  have hev : (fun r ↦ r ^ 2 * B.phi0Deriv r) =ᶠ[Filter.atTop]
      fun r ↦ 4 * Real.pi * B.G * B.Rsun ^ 2 * ∫ s in (0 : ℝ)..r, s ^ 2 * B.rho0 s := by
    filter_upwards [Filter.eventually_gt_atTop 0] with r hr
    rw [B.phi0Deriv_def, mul_sq_gravPotentialDeriv (ne_of_gt hr)]
    congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _
  rw [Filter.tendsto_congr' hev]
  have hint : Filter.Tendsto (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, s ^ 2 * B.rho0 s) Filter.atTop
      (nhds (∫ s in Set.Ioi (0 : ℝ), s ^ 2 * B.rho0 s)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
      B.integrableOn_sq_mul_rho0_Ioi Filter.tendsto_id
  convert hint.const_mul (4 * Real.pi * B.G * B.Rsun ^ 2) using 2
  rw [B.totalSolarMass_eq_integral]; ring

/-- Asymptotic limit $\lim_{r \to \infty} \phi_0'(r) = 0$. -/
theorem tendsto_phi0Deriv_atTop : Filter.Tendsto B.phi0Deriv Filter.atTop (nhds 0) := by
  have hev : B.phi0Deriv =ᶠ[Filter.atTop] fun r : ℝ ↦ (r ^ 2 * B.phi0Deriv r) * (r ^ 2)⁻¹ := by
    filter_upwards [Filter.eventually_gt_atTop 0] with r hr
    field_simp [ne_of_gt hr]
  rw [Filter.tendsto_congr' hev]
  have hinv2 : Filter.Tendsto (fun r : ℝ ↦ (r ^ 2)⁻¹) Filter.atTop (nhds 0) := by
    simpa [inv_pow] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  simpa using B.tendsto_mul_sq_phi0Deriv_atTop.mul hinv2

private theorem tendsto_mul_phi0Deriv_atTop :
    Filter.Tendsto (fun r ↦ r * B.phi0Deriv r) Filter.atTop (nhds 0) := by
  have hev : (fun r ↦ r * B.phi0Deriv r) =ᶠ[Filter.atTop]
      fun r : ℝ ↦ (r ^ 2 * B.phi0Deriv r) * r⁻¹ := by
    filter_upwards [Filter.eventually_gt_atTop 0] with r hr
    field_simp [ne_of_gt hr]
  rw [Filter.tendsto_congr' hev]
  simpa using B.tendsto_mul_sq_phi0Deriv_atTop.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))

private theorem Ehe_atmo {r : ℝ} (hr : B.ra < r) :
    B.Ehe r = B.phi0Deriv r / B.c_a ^ 2 - B.alpha_a / B.gamma_a := by
  rw [B.Ehe_def, hydrostaticDeviation_def, ← B.phi0Deriv_def, B.c0_atmo r (le_of_lt hr),
    B.invScaleHeight_p0_atmo hr, B.gamma_atmo r (le_of_lt hr)]

/-- Asymptotic limit $\lim_{r \to \infty} E_{\mathrm{he}}(r) = -\alpha_{\mathrm{a}} /
\gamma_{\mathrm{a}}$. -/
theorem tendsto_Ehe_atTop :
    Filter.Tendsto B.Ehe Filter.atTop (nhds (-B.alpha_a / B.gamma_a)) := by
  have hev : B.Ehe =ᶠ[Filter.atTop]
      fun r ↦ B.phi0Deriv r / B.c_a ^ 2 - B.alpha_a / B.gamma_a := by
    filter_upwards [Filter.eventually_gt_atTop B.ra] with r hr
    exact B.Ehe_atmo hr
  rw [Filter.tendsto_congr' hev]
  simpa [neg_div] using (B.tendsto_phi0Deriv_atTop.div_const (B.c_a ^ 2)).sub_const
    (B.alpha_a / B.gamma_a)

private theorem tendsto_ofReal_atTop {f : ℝ → ℝ} {a : ℝ}
    (hf : Filter.Tendsto f Filter.atTop (nhds a)) :
    Filter.Tendsto (fun r : ℝ ↦ (f r : ℂ)) Filter.atTop (nhds (a : ℂ)) :=
  (Complex.continuous_ofReal.tendsto a).comp hf

private theorem tendsto_ofReal_zero {f : ℝ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun r : ℝ ↦ (f r : ℂ)) Filter.atTop (nhds 0) :=
  (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp hf

/-- Asymptotic limit
$\lim_{r \to \infty} \mathsf{F}_0(r; \omega) / r^2 = k_{\mathrm{a}}^2(\omega)$. -/
theorem tendsto_F0_div_sq_atTop (ω : ℝ) :
    Filter.Tendsto (fun r : ℝ ↦ B.F0 ω r / (r : ℂ) ^ 2) Filter.atTop (nhds (B.kAtmoSq ω)) := by
  have hev : (fun r : ℝ ↦ B.F0 ω r / (r : ℂ) ^ 2) =ᶠ[Filter.atTop]
      fun r : ℝ ↦ B.kAtmoSq ω - ((B.Ehe r * r⁻¹ : ℝ) : ℂ) := by
    filter_upwards [Filter.eventually_gt_atTop B.ra] with r hr
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans B.ra_pos hr))
    rw [B.F0_def, B.k0Sq_atmo ω (le_of_lt hr)]
    push_cast; field_simp [hr0]
  rw [Filter.tendsto_congr' hev]
  have hE : Filter.Tendsto (fun r : ℝ ↦ ((B.Ehe r * r⁻¹ : ℝ) : ℂ)) Filter.atTop (nhds 0) :=
    tendsto_ofReal_zero (by simpa using B.tendsto_Ehe_atTop.mul (tendsto_inv_atTop_zero (𝕜 := ℝ)))
  simpa using tendsto_const_nhds.sub hE

/-- Asymptotic limit $\lim_{r \to \infty} \mathsf{F}_\ell(r; \omega) / r^2 =
k_{\mathrm{a}}^2(\omega)$. -/
theorem tendsto_Fell_div_sq_atTop (ω : ℝ) (ℓ : ℕ) :
    Filter.Tendsto (fun r : ℝ ↦ B.Fell ω ℓ r / (r : ℂ) ^ 2)
      Filter.atTop (nhds (B.kAtmoSq ω)) := by
  have hev : (fun r : ℝ ↦ B.Fell ω ℓ r / (r : ℂ) ^ 2) =ᶠ[Filter.atTop]
      fun r : ℝ ↦ B.F0 ω r / (r : ℂ) ^ 2 -
        ((ℓ * (ℓ + 1) : ℕ) : ℂ) * (((r ^ 2)⁻¹ : ℝ) : ℂ) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with r hr
    rw [B.Fell_eq_F0_sub, sub_div, div_eq_mul_inv]
    push_cast; rfl
  rw [Filter.tendsto_congr' hev]
  have hinv2 : Filter.Tendsto (fun r : ℝ ↦ (((r ^ 2)⁻¹ : ℝ) : ℂ)) Filter.atTop (nhds 0) :=
    tendsto_ofReal_zero (by simpa [inv_pow] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2)
  simpa using (B.tendsto_F0_div_sq_atTop ω).sub (hinv2.const_mul _)

private theorem tendsto_pow_mul_rho0_atTop (n : ℕ) :
    Filter.Tendsto (fun r ↦ r ^ n * B.rho0 r) Filter.atTop (nhds 0) := by
  have hev : (fun r ↦ r ^ n * B.rho0 r) =ᶠ[Filter.atTop]
      fun r ↦ (B.rho0 B.ra * Real.exp (B.alpha_a * B.ra) / B.alpha_a ^ n) *
        ((B.alpha_a * r) ^ n * Real.exp (-(B.alpha_a * r))) := by
    filter_upwards [Filter.eventually_ge_atTop B.ra] with r hr
    have ha0 : B.alpha_a ≠ 0 := ne_of_gt B.alpha_a_pos
    rw [B.rho0_atmo r hr]
    have hexp : Real.exp (-B.alpha_a * (r - B.ra)) =
        Real.exp (B.alpha_a * B.ra) * Real.exp (-(B.alpha_a * r)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp, mul_pow]
    field_simp [ha0]
  rw [Filter.tendsto_congr' hev]
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (Filter.Tendsto.const_mul_atTop B.alpha_a_pos Filter.tendsto_id)
  simpa using h0.const_mul (B.rho0 B.ra * Real.exp (B.alpha_a * B.ra) / B.alpha_a ^ n)

private theorem tendsto_integral_Ioi_sq_mul_rho0_atTop :
    Filter.Tendsto (fun r : ℝ ↦ ∫ s in Set.Ioi r, s ^ 2 * B.rho0 s) Filter.atTop (nhds 0) := by
  have hev : (fun r : ℝ ↦ ∫ s in Set.Ioi r, s ^ 2 * B.rho0 s) =ᶠ[Filter.atTop]
      fun r ↦ (B.alpha_a ^ 2 * (r ^ 2 * B.rho0 r) +
        2 * B.alpha_a * (r ^ 1 * B.rho0 r) + 2 * (r ^ 0 * B.rho0 r)) / B.alpha_a ^ 3 := by
    filter_upwards [Filter.eventually_ge_atTop B.ra] with r hr
    rw [B.integral_Ioi_sq_mul_rho0_atmo hr, pow_one, pow_zero]; ring
  rw [Filter.tendsto_congr' hev]
  have h2 := (B.tendsto_pow_mul_rho0_atTop 2).const_mul (B.alpha_a ^ 2)
  have h1 := (B.tendsto_pow_mul_rho0_atTop 1).const_mul (2 * B.alpha_a)
  have h0 := (B.tendsto_pow_mul_rho0_atTop 0).const_mul 2
  simpa using ((h2.add h1).add h0).div_const (B.alpha_a ^ 3)

private theorem tendsto_deriv_phi0Deriv_atTop :
    Filter.Tendsto (deriv B.phi0Deriv) Filter.atTop (nhds 0) := by
  have hev : deriv B.phi0Deriv =ᶠ[Filter.atTop]
      fun r ↦ 4 * Real.pi * B.G * B.Rsun ^ 2 * (r ^ 0 * B.rho0 r) -
        2 * (r⁻¹ * B.phi0Deriv r) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with r hr
    rw [B.deriv_phi0Deriv hr, pow_zero, one_mul]; ring
  rw [Filter.tendsto_congr' hev]
  simpa using ((B.tendsto_pow_mul_rho0_atTop 0).const_mul _).sub
    ((tendsto_inv_atTop_zero.mul B.tendsto_phi0Deriv_atTop).const_mul 2)

/-- Asymptotic limit $\lim_{r \to \infty} k_{\mathcal{N}}^2(r) =
\frac{\alpha_{\mathrm{a}}}{\gamma_{\mathrm{a}}} (\alpha_{\mathrm{a}} -
\frac{\alpha_{\mathrm{a}}}{\gamma_{\mathrm{a}}})$. -/
theorem tendsto_kBuoyancySq_atTop :
    Filter.Tendsto B.kBuoyancySq Filter.atTop
      (nhds ((B.alpha_a / B.gamma_a) * (B.alpha_a - B.alpha_a / B.gamma_a))) := by
  have hev : B.kBuoyancySq =ᶠ[Filter.atTop]
      fun r ↦ deriv B.phi0Deriv r / B.c_a ^ 2 +
        (B.alpha_a / B.gamma_a) * (B.alpha_a - B.alpha_a / B.gamma_a) := by
    filter_upwards [Filter.eventually_gt_atTop B.ra] with r hr
    have hconst : (fun t ↦ invScaleHeight B.p0 t / B.gamma t) =ᶠ[nhds r]
        fun _ ↦ B.alpha_a / B.gamma_a := by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      rw [B.invScaleHeight_p0_atmo ht, B.gamma_atmo t (le_of_lt ht)]
    rw [B.kBuoyancySq_eq (lt_trans B.ra_pos hr), B.c0_atmo r (le_of_lt hr),
      hconst.deriv_eq, deriv_const, sub_zero, B.invScaleHeight_p0_atmo hr,
      B.gamma_atmo r (le_of_lt hr), B.invScaleHeight_gamma_p0_atmo hr]
  rw [Filter.tendsto_congr' hev]
  simpa using (B.tendsto_deriv_phi0Deriv_atTop.div_const (B.c_a ^ 2)).add_const _

private theorem kAtmoSq_ne_zero {ω : ℝ} (hω : 0 < ω) (hΓ : 0 < B.Gamma_a ω) :
    B.kAtmoSq ω ≠ 0 := by
  intro h
  have him : 0 < (B.ksfAtmoSq ω).im := B.im_ksfAtmoSq_pos hω hΓ
  rw [B.ksfAtmoSq_def, h, zero_sub, Complex.neg_im, Complex.ofReal_im, neg_zero] at him
  exact lt_irrefl 0 him

private theorem deriv_F0_atmo (ω : ℝ) {r : ℝ} (hr : B.ra < r) :
    deriv (B.F0 ω) r = 2 * B.kAtmoSq ω * (r : ℂ) + ((B.alpha_a / B.gamma_a : ℝ) : ℂ) -
      (((4 * Real.pi * B.G * B.Rsun ^ 2 * r * B.rho0 r - B.phi0Deriv r) /
        B.c_a ^ 2 : ℝ) : ℂ) := by
  have hrpos : 0 < r := lt_trans B.ra_pos hr
  have hev : B.F0 ω =ᶠ[nhds r] fun t : ℝ ↦
      B.kAtmoSq ω * (t : ℂ) ^ 2 + ((B.alpha_a / B.gamma_a : ℝ) : ℂ) * (t : ℂ) -
        (((t * B.phi0Deriv t) / B.c_a ^ 2 : ℝ) : ℂ) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    rw [B.F0_def, B.k0Sq_atmo ω (le_of_lt ht), B.Ehe_atmo ht]
    push_cast; ring
  have hd_quad : HasDerivAt (fun t : ℝ ↦ B.kAtmoSq ω * (t : ℂ) ^ 2)
      (2 * B.kAtmoSq ω * (r : ℂ)) r := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (((Complex.ofRealCLM.hasDerivAt (x := r)).pow 2).const_mul (B.kAtmoSq ω))
  have hd_lin : HasDerivAt (fun t : ℝ ↦ ((B.alpha_a / B.gamma_a : ℝ) : ℂ) * (t : ℂ))
      ((B.alpha_a / B.gamma_a : ℝ) : ℂ) r := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul
      ((B.alpha_a / B.gamma_a : ℝ) : ℂ)
  have hd_grav_real : HasDerivAt (fun t : ℝ ↦ (t * B.phi0Deriv t) / B.c_a ^ 2)
      ((4 * Real.pi * B.G * B.Rsun ^ 2 * r * B.rho0 r - B.phi0Deriv r) / B.c_a ^ 2) r := by
    have hp := (hasDerivAt_id r).mul (B.differentiableAt_phi0Deriv hrpos).hasDerivAt
    rw [B.deriv_phi0Deriv hrpos] at hp
    refine (hp.div_const (B.c_a ^ 2)).congr_deriv ?_
    simp only [id_eq]
    have hr0 : r ≠ 0 := ne_of_gt hrpos
    field_simp [hr0]; ring
  rw [hev.deriv_eq]
  exact ((hd_quad.add hd_lin).sub hd_grav_real.ofReal_comp).deriv

private theorem tendsto_deriv_F0_div_atTop (ω : ℝ) :
    Filter.Tendsto (fun r : ℝ ↦ deriv (B.F0 ω) r / (r : ℂ)) Filter.atTop
      (nhds (2 * B.kAtmoSq ω)) := by
  have hev : (fun r : ℝ ↦ deriv (B.F0 ω) r / (r : ℂ)) =ᶠ[Filter.atTop]
      fun r : ℝ ↦ 2 * B.kAtmoSq ω + ((B.alpha_a / B.gamma_a * r⁻¹ : ℝ) : ℂ) -
        (((4 * Real.pi * B.G * B.Rsun ^ 2 * (r ^ 0 * B.rho0 r) -
          r⁻¹ * B.phi0Deriv r) / B.c_a ^ 2 : ℝ) : ℂ) := by
    filter_upwards [Filter.eventually_gt_atTop B.ra] with r hr
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans B.ra_pos hr))
    rw [B.deriv_F0_atmo ω hr, pow_zero, one_mul]
    push_cast; field_simp [hr0]
  rw [Filter.tendsto_congr' hev]
  have h1 : Filter.Tendsto (fun r : ℝ ↦ ((B.alpha_a / B.gamma_a * r⁻¹ : ℝ) : ℂ))
      Filter.atTop (nhds 0) :=
    tendsto_ofReal_zero (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul _)
  have h2 : Filter.Tendsto (fun r : ℝ ↦ (((4 * Real.pi * B.G * B.Rsun ^ 2 * (r ^ 0 * B.rho0 r) -
      r⁻¹ * B.phi0Deriv r) / B.c_a ^ 2 : ℝ) : ℂ)) Filter.atTop (nhds 0) :=
    tendsto_ofReal_zero (by
      simpa using (((B.tendsto_pow_mul_rho0_atTop 0).const_mul _).sub
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul B.tendsto_phi0Deriv_atTop)).div_const (B.c_a ^ 2))
  simpa using (tendsto_const_nhds.add h1).sub h2

private theorem tendsto_deriv2_F0_atTop (ω : ℝ) :
    Filter.Tendsto (deriv (deriv (B.F0 ω))) Filter.atTop (nhds (2 * B.kAtmoSq ω)) := by
  have hev : deriv (deriv (B.F0 ω)) =ᶠ[Filter.atTop]
      fun r : ℝ ↦ 2 * B.kAtmoSq ω +
        (((4 * Real.pi * B.G * B.Rsun ^ 2 * B.alpha_a * (r ^ 1 * B.rho0 r) -
          2 * (r⁻¹ * B.phi0Deriv r)) / B.c_a ^ 2 : ℝ) : ℂ) := by
    filter_upwards [Filter.eventually_gt_atTop B.ra] with r hr
    have hrpos : 0 < r := lt_trans B.ra_pos hr
    have hev_d : deriv (B.F0 ω) =ᶠ[nhds r] fun t : ℝ ↦
        2 * B.kAtmoSq ω * (t : ℂ) + ((B.alpha_a / B.gamma_a : ℝ) : ℂ) -
          (((4 * Real.pi * B.G * B.Rsun ^ 2 *
            (t * (B.rho0 B.ra * Real.exp (-B.alpha_a * (t - B.ra)))) -
            B.phi0Deriv t) / B.c_a ^ 2 : ℝ) : ℂ) := by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      rw [B.deriv_F0_atmo ω ht, B.rho0_atmo t (le_of_lt ht)]
      push_cast; ring
    have hd_lin : HasDerivAt (fun t : ℝ ↦ 2 * B.kAtmoSq ω * (t : ℂ) +
        ((B.alpha_a / B.gamma_a : ℝ) : ℂ)) (2 * B.kAtmoSq ω) r := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := r)).const_mul
        (2 * B.kAtmoSq ω)).add_const ((B.alpha_a / B.gamma_a : ℝ) : ℂ)
    have hd_exp : HasDerivAt
        (fun t : ℝ ↦ t * (B.rho0 B.ra * Real.exp (-B.alpha_a * (t - B.ra))))
        ((1 - B.alpha_a * r) * B.rho0 r) r := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -B.alpha_a * (t - B.ra)) (-B.alpha_a) r := by
        simpa using ((hasDerivAt_id r).sub_const B.ra).const_mul (-B.alpha_a)
      have h2 := (hasDerivAt_id r).mul (h1.exp.const_mul (B.rho0 B.ra))
      refine h2.congr_deriv ?_
      simp only [id_eq, B.rho0_atmo r (le_of_lt hr)]; ring
    have hd_phi : HasDerivAt B.phi0Deriv
        (4 * Real.pi * B.G * B.Rsun ^ 2 * B.rho0 r - 2 / r * B.phi0Deriv r) r := by
      rw [← B.deriv_phi0Deriv hrpos]
      exact (B.differentiableAt_phi0Deriv hrpos).hasDerivAt
    have hd_sub := ((hd_exp.const_mul (4 * Real.pi * B.G * B.Rsun ^ 2)).sub hd_phi).div_const
      (B.c_a ^ 2)
    have hd_all : HasDerivAt (fun t : ℝ ↦ 2 * B.kAtmoSq ω * (t : ℂ) +
        ((B.alpha_a / B.gamma_a : ℝ) : ℂ) -
        (((4 * Real.pi * B.G * B.Rsun ^ 2 *
          (t * (B.rho0 B.ra * Real.exp (-B.alpha_a * (t - B.ra)))) -
          B.phi0Deriv t) / B.c_a ^ 2 : ℝ) : ℂ))
        (2 * B.kAtmoSq ω -
          (((4 * Real.pi * B.G * B.Rsun ^ 2 * ((1 - B.alpha_a * r) * B.rho0 r) -
            (4 * Real.pi * B.G * B.Rsun ^ 2 * B.rho0 r - 2 / r * B.phi0Deriv r)) /
            B.c_a ^ 2 : ℝ) : ℂ)) r := hd_lin.sub hd_sub.ofReal_comp
    rw [hev_d.deriv_eq, hd_all.deriv, pow_one]
    push_cast
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrpos)
    have hc0 : (B.c_a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt B.c_a_pos)
    field_simp [hr0, hc0]; ring
  rw [Filter.tendsto_congr' hev]
  have hrem : Filter.Tendsto
      (fun r : ℝ ↦ (((4 * Real.pi * B.G * B.Rsun ^ 2 * B.alpha_a * (r ^ 1 * B.rho0 r) -
        2 * (r⁻¹ * B.phi0Deriv r)) / B.c_a ^ 2 : ℝ) : ℂ)) Filter.atTop (nhds 0) :=
    tendsto_ofReal_zero (by
      simpa using (((B.tendsto_pow_mul_rho0_atTop 1).const_mul _).sub
        (((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul B.tendsto_phi0Deriv_atTop).const_mul 2)).div_const
        (B.c_a ^ 2))
  simpa using tendsto_const_nhds.add hrem

private theorem tendsto_cube_mul_frakT_atTop {ω : ℝ} (ℓ : ℕ) (hω : 0 < ω)
    (hΓ : 0 < B.Gamma_a ω) :
    Filter.Tendsto (fun r : ℝ ↦ (r : ℂ) ^ 3 * B.frakT ω ℓ r) Filter.atTop
      (nhds (2 / B.kAtmoSq ω)) := by
  have hk0 : B.kAtmoSq ω ≠ 0 := B.kAtmoSq_ne_zero hω hΓ
  have hev : (fun r : ℝ ↦ (r : ℂ) ^ 3 * B.frakT ω ℓ r) =ᶠ[Filter.atTop]
      fun r : ℝ ↦ (deriv (B.F0 ω) r / (r : ℂ)) /
        ((B.Fell ω ℓ r / (r : ℂ) ^ 2) * (B.F0 ω r / (r : ℂ) ^ 2)) := by
    filter_upwards [Filter.eventually_gt_atTop B.ra] with r hr
    have hrpos : 0 < r := lt_trans B.ra_pos hr
    have hΓr : 0 < B.Gamma ω r := by rw [B.Gamma_atmo ω r (le_of_lt hr)]; exact hΓ
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrpos)
    have hF0 := B.F0_ne_zero_of_pos hω hrpos hΓr
    have hFell := B.Fell_ne_zero_of_pos (ℓ := ℓ) hω hrpos hΓr
    rw [B.frakT_def]; field_simp [hr0, hF0, hFell]
  rw [Filter.tendsto_congr' hev]
  have hlim := (B.tendsto_deriv_F0_div_atTop ω).div
    ((B.tendsto_Fell_div_sq_atTop ω ℓ).mul (B.tendsto_F0_div_sq_atTop ω))
    (mul_ne_zero hk0 hk0)
  convert hlim using 2
  field_simp [hk0]

/-- Asymptotic limit $\lim_{r \to \infty} r \mathfrak{t}_\ell(r) = 0$ under positive atmospheric
attenuation. -/
theorem tendsto_mul_frakT_atTop {ω : ℝ} (ℓ : ℕ) (hω : 0 < ω) (hΓ : 0 < B.Gamma_a ω) :
    Filter.Tendsto (fun r : ℝ ↦ (r : ℂ) * B.frakT ω ℓ r) Filter.atTop (nhds 0) := by
  have hev : (fun r : ℝ ↦ (r : ℂ) * B.frakT ω ℓ r) =ᶠ[Filter.atTop]
      fun r : ℝ ↦ ((r : ℂ) ^ 3 * B.frakT ω ℓ r) * (((r ^ 2)⁻¹ : ℝ) : ℂ) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with r hr
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
    push_cast; field_simp [hr0]
  rw [Filter.tendsto_congr' hev]
  have hinv2 : Filter.Tendsto (fun r : ℝ ↦ (((r ^ 2)⁻¹ : ℝ) : ℂ)) Filter.atTop (nhds 0) :=
    tendsto_ofReal_zero (by simpa [inv_pow] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2)
  simpa using (B.tendsto_cube_mul_frakT_atTop ℓ hω hΓ).mul hinv2

/-- Asymptotic limit $\lim_{r \to \infty} r^2 \mathfrak{t}_\ell'(r) = 0$ under positive
atmospheric attenuation. -/
theorem tendsto_mul_sq_deriv_frakT_atTop {ω : ℝ} (ℓ : ℕ) (hω : 0 < ω) (hΓ : 0 < B.Gamma_a ω) :
    Filter.Tendsto (fun r : ℝ ↦ (r : ℂ) ^ 2 * deriv (B.frakT ω ℓ) r) Filter.atTop (nhds 0) := by
  have hk0 : B.kAtmoSq ω ≠ 0 := B.kAtmoSq_ne_zero hω hΓ
  have hev : (fun r : ℝ ↦ (r : ℂ) ^ 2 * deriv (B.frakT ω ℓ) r) =ᶠ[Filter.atTop]
      fun r : ℝ ↦ (((deriv (deriv (B.F0 ω)) r *
            (B.Fell ω ℓ r / (r : ℂ) ^ 2) * (B.F0 ω r / (r : ℂ) ^ 2) -
          (deriv (B.F0 ω) r / (r : ℂ)) ^ 2 *
            (B.Fell ω ℓ r / (r : ℂ) ^ 2 + B.F0 ω r / (r : ℂ) ^ 2)) /
        ((B.Fell ω ℓ r / (r : ℂ) ^ 2) * (B.F0 ω r / (r : ℂ) ^ 2)) ^ 2)) *
        (((r ^ 2)⁻¹ : ℝ) : ℂ) := by
    filter_upwards [Filter.eventually_gt_atTop B.ra] with r hr
    have hrpos : 0 < r := lt_trans B.ra_pos hr
    have hΓr : 0 < B.Gamma ω r := by rw [B.Gamma_atmo ω r (le_of_lt hr)]; exact hΓ
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrpos)
    have hF0_ne := B.F0_ne_zero_of_pos hω hrpos hΓr
    have hFell_ne := B.Fell_ne_zero_of_pos (ℓ := ℓ) hω hrpos hΓr
    have hF0c := B.contDiffAt_F0 ω hrpos
    have hF0_d : DifferentiableAt ℝ (B.F0 ω) r := hF0c.differentiableAt (by norm_num)
    have hF0'_d : DifferentiableAt ℝ (deriv (B.F0 ω)) r :=
      (hF0c.derivWithin (by norm_num)).differentiableAt one_ne_zero
    have hFell_d : HasDerivAt (B.Fell ω ℓ) (deriv (B.F0 ω) r) r := by
      have hf : B.Fell ω ℓ = fun t ↦ B.F0 ω t - ((ℓ * (ℓ + 1) : ℕ) : ℂ) :=
        funext fun t ↦ B.Fell_eq_F0_sub ω ℓ t
      rw [hf]; exact hF0_d.hasDerivAt.sub_const _
    have hprod_d : HasDerivAt (fun t ↦ B.Fell ω ℓ t * B.F0 ω t)
        (deriv (B.F0 ω) r * (B.Fell ω ℓ r + B.F0 ω r)) r := by
      convert hFell_d.mul hF0_d.hasDerivAt using 1; ring
    have hfun : B.frakT ω ℓ = fun t ↦ deriv (B.F0 ω) t / (B.Fell ω ℓ t * B.F0 ω t) :=
      funext fun t ↦ B.frakT_def ω ℓ t
    have hdiv_d : HasDerivAt (fun t ↦ deriv (B.F0 ω) t / (B.Fell ω ℓ t * B.F0 ω t)) _ r :=
      hF0'_d.hasDerivAt.div hprod_d (mul_ne_zero hFell_ne hF0_ne)
    rw [hfun, hdiv_d.deriv]
    push_cast; field_simp [hr0, hF0_ne, hFell_ne]
  rw [Filter.tendsto_congr' hev]
  have hnum := ((B.tendsto_deriv2_F0_atTop ω).mul (B.tendsto_Fell_div_sq_atTop ω ℓ) |>.mul
    (B.tendsto_F0_div_sq_atTop ω)).sub
    (((B.tendsto_deriv_F0_div_atTop ω).pow 2).mul
      ((B.tendsto_Fell_div_sq_atTop ω ℓ).add (B.tendsto_F0_div_sq_atTop ω)))
  have hden := ((B.tendsto_Fell_div_sq_atTop ω ℓ).mul (B.tendsto_F0_div_sq_atTop ω)).pow 2
  have hden_ne : (B.kAtmoSq ω * B.kAtmoSq ω) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hk0 hk0)
  have hinv2 : Filter.Tendsto (fun r : ℝ ↦ (((r ^ 2)⁻¹ : ℝ) : ℂ)) Filter.atTop (nhds 0) :=
    tendsto_ofReal_zero (by simpa [inv_pow] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2)
  simpa using (hnum.div hden hden_ne).mul hinv2

/-- Asymptotic limit $\lim_{r \to \infty} (\nu_\ell^2(r) - 1/4) = \mu_\ell^2 - 1/4$ for every
harmonic degree $\ell \ge 0$ under positive atmospheric attenuation. -/
theorem tendsto_nuSq_sub_quarter_atTop {ω : ℝ} (ℓ : ℕ) (hω : 0 < ω) (hΓ : 0 < B.Gamma_a ω) :
    Filter.Tendsto (fun r : ℝ ↦ B.nuSq ω ℓ r - 1 / 4) Filter.atTop
      (nhds (B.muSqSubQuarter ω ℓ)) := by
  by_cases hℓ : ℓ = 0
  · subst hℓ
    have heq : (fun r : ℝ ↦ B.nuSq ω 0 r - 1 / 4) = fun _ ↦ B.muSqSubQuarter ω 0 := by
      ext r; rw [B.nuSq_zero, B.muSqSubQuarter_def]; norm_num
    rw [heq]; exact tendsto_const_nhds
  · have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero hℓ
    set L : ℂ := ((ℓ * (ℓ + 1) : ℕ) : ℂ)
    have hL : L ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero hℓ (Nat.succ_ne_zero ℓ))
    have hk0 : B.kAtmoSq ω ≠ 0 := B.kAtmoSq_ne_zero hω hΓ
    have hinv : Filter.Tendsto (fun r : ℝ ↦ ((r⁻¹ : ℝ) : ℂ)) Filter.atTop (nhds 0) :=
      tendsto_ofReal_zero (tendsto_inv_atTop_zero (𝕜 := ℝ))
    have hsq_t : Filter.Tendsto (fun r : ℝ ↦ (r : ℂ) ^ 2 * B.frakT ω ℓ r)
        Filter.atTop (nhds 0) := by
      have he : (fun r : ℝ ↦ (r : ℂ) ^ 2 * B.frakT ω ℓ r) =ᶠ[Filter.atTop]
          fun r : ℝ ↦ ((r : ℂ) ^ 3 * B.frakT ω ℓ r) * ((r⁻¹ : ℝ) : ℂ) := by
        filter_upwards [Filter.eventually_gt_atTop 0] with r hr
        have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
        push_cast; field_simp [hr0]
      rw [Filter.tendsto_congr' he]
      simpa using (B.tendsto_cube_mul_frakT_atTop ℓ hω hΓ).mul hinv
    have hFell_inv_r : Filter.Tendsto (fun r : ℝ ↦ (r : ℂ) / B.Fell ω ℓ r)
        Filter.atTop (nhds 0) := by
      have he : (fun r : ℝ ↦ (r : ℂ) / B.Fell ω ℓ r) =ᶠ[Filter.atTop]
          fun r : ℝ ↦ ((r⁻¹ : ℝ) : ℂ) / (B.Fell ω ℓ r / (r : ℂ) ^ 2) := by
        filter_upwards [Filter.eventually_gt_atTop 0] with r hr
        have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
        push_cast; field_simp [hr0]
      rw [Filter.tendsto_congr' he]
      simpa [Pi.div_def] using hinv.div (B.tendsto_Fell_div_sq_atTop ω ℓ) hk0
    have hFell_inv : Filter.Tendsto (fun r : ℝ ↦ 2 / B.Fell ω ℓ r) Filter.atTop (nhds 0) := by
      have he : (fun r : ℝ ↦ 2 / B.Fell ω ℓ r) =ᶠ[Filter.atTop]
          fun r : ℝ ↦ (2 * ((r : ℂ) / B.Fell ω ℓ r)) * ((r⁻¹ : ℝ) : ℂ) := by
        filter_upwards [Filter.eventually_gt_atTop 0] with r hr
        have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
        push_cast; field_simp [hr0]
      rw [Filter.tendsto_congr' he]
      simpa using (hFell_inv_r.const_mul 2).mul hinv
    have hev : (fun r : ℝ ↦ B.nuSq ω ℓ r - 1 / 4) =ᶠ[Filter.atTop]
        fun r : ℝ ↦ L * (B.kAtmoSq ω - (B.kBuoyancySq r : ℂ)) / (B.F0 ω r / (r : ℂ) ^ 2) +
          2 * (B.F0 ω r / (r : ℂ) ^ 2) / (B.Fell ω ℓ r / (r : ℂ) ^ 2) +
          L * ((r : ℂ) * B.frakT ω ℓ r - 2 / B.Fell ω ℓ r -
            (B.etaAtmo : ℂ) / 2 * ((r : ℂ) ^ 2 * B.frakT ω ℓ r) +
            (B.etaAtmo : ℂ) * ((r : ℂ) / B.Fell ω ℓ r) -
            (r : ℂ) ^ 2 * deriv (B.frakT ω ℓ) r / 2) -
          (B.etaAtmo : ℂ) * L * ((r : ℂ) / B.Fell ω ℓ r) +
          (L * ((r : ℂ) * B.frakT ω ℓ r) / 2) ^ 2 := by
      filter_upwards [Filter.eventually_gt_atTop B.ra] with r hr
      have hrpos : 0 < r := lt_trans B.ra_pos hr
      have hΓr : 0 < B.Gamma ω r := by rw [B.Gamma_atmo ω r (le_of_lt hr)]; exact hΓ
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrpos)
      have hF0_ne := B.F0_ne_zero_of_pos hω hrpos hΓr
      have hFell_ne := B.Fell_ne_zero_of_pos (ℓ := ℓ) hω hrpos hΓr
      rw [B.nuSq_of_pos ω hℓpos, B.frakW_def, B.k0Sq_atmo ω (le_of_lt hr), B.etaCoeff_atmo hr]
      have hdiff : B.F0 ω r / B.Fell ω ℓ r - 1 = L / B.Fell ω ℓ r := by
        rw [div_sub_one hFell_ne, B.Fell_eq_F0_sub]; ring
      rw [hdiff]
      dsimp only [L]
      field_simp [hr0, hL, hF0_ne, hFell_ne]; ring
    rw [Filter.tendsto_congr' hev]
    have ht1 := (((tendsto_const_nhds (α := ℝ) (x := B.kAtmoSq ω)).sub
      (tendsto_ofReal_atTop B.tendsto_kBuoyancySq_atTop)).const_mul
      L).div (B.tendsto_F0_div_sq_atTop ω) hk0
    have ht2 := ((B.tendsto_F0_div_sq_atTop ω).const_mul 2).div
      (B.tendsto_Fell_div_sq_atTop ω ℓ) hk0
    have ht3 := (((((B.tendsto_mul_frakT_atTop ℓ hω hΓ).sub hFell_inv).sub
      (hsq_t.const_mul ((B.etaAtmo : ℂ) / 2))).add
      (hFell_inv_r.const_mul (B.etaAtmo : ℂ))).sub
      ((B.tendsto_mul_sq_deriv_frakT_atTop ℓ hω hΓ).div_const 2)).const_mul L
    have ht4 := hFell_inv_r.const_mul ((B.etaAtmo : ℂ) * L)
    have ht5 := (((B.tendsto_mul_frakT_atTop ℓ hω hΓ).const_mul L).div_const 2).pow 2
    convert (((ht1.add ht2).add ht3).sub ht4).add ht5 using 2
    rw [B.muSqSubQuarter_def]
    dsimp only [L]
    push_cast; field_simp [hk0]; ring

/-- Asymptotic limit $\lim_{r \to \infty} (-V_\ell(r)) = \mathsf{k}_{\mathrm{a}}^2(\omega)$ for
every harmonic degree $\ell \ge 0$ under positive atmospheric attenuation. -/
theorem tendsto_neg_potentialV_atTop {ω : ℝ} (ℓ : ℕ) (hω : 0 < ω) (hΓ : 0 < B.Gamma_a ω) :
    Filter.Tendsto (fun r : ℝ ↦ -B.potentialV ω ℓ r) Filter.atTop (nhds (B.ksfAtmoSq ω)) := by
  have hev : (fun r : ℝ ↦ -B.potentialV ω ℓ r) =ᶠ[Filter.atTop]
      fun r : ℝ ↦ B.ksfAtmoSq ω - ((deriv B.phi0Deriv r / B.c_a ^ 2 : ℝ) : ℂ) +
        ((B.etaAtmo * r⁻¹ : ℝ) : ℂ) -
        (B.nuSq ω ℓ r - 1 / 4) * (((r ^ 2)⁻¹ : ℝ) : ℂ) := by
    filter_upwards [Filter.eventually_gt_atTop B.ra] with r hr
    have hrpos : 0 < r := lt_trans B.ra_pos hr
    have hΓr : 0 < B.Gamma ω r := by rw [B.Gamma_atmo ω r (le_of_lt hr)]; exact hΓ
    rw [B.potentialV_atmo ω ℓ hr (B.F0_ne_zero_of_pos hω hrpos hΓr)
      (B.Fell_ne_zero_of_pos (ℓ := ℓ) hω hrpos hΓr)]
    push_cast; ring
  rw [Filter.tendsto_congr' hev]
  have hg : Filter.Tendsto (fun r : ℝ ↦ ((deriv B.phi0Deriv r / B.c_a ^ 2 : ℝ) : ℂ))
      Filter.atTop (nhds 0) :=
    tendsto_ofReal_zero (by simpa using B.tendsto_deriv_phi0Deriv_atTop.div_const (B.c_a ^ 2))
  have heta : Filter.Tendsto (fun r : ℝ ↦ ((B.etaAtmo * r⁻¹ : ℝ) : ℂ))
      Filter.atTop (nhds 0) :=
    tendsto_ofReal_zero (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul B.etaAtmo)
  have hinv2 : Filter.Tendsto (fun r : ℝ ↦ (((r ^ 2)⁻¹ : ℝ) : ℂ)) Filter.atTop (nhds 0) :=
    tendsto_ofReal_zero (by simpa [inv_pow] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2)
  simpa using ((tendsto_const_nhds.sub hg).add heta).sub
    ((B.tendsto_nuSq_sub_quarter_atTop ℓ hω hΓ).mul hinv2)

/-- High-atmosphere $o(r^{-2})$ accuracy of $Q_\ell^{\mathrm{G}}$:
$\lim_{r \to \infty} r^2 ((-V_\ell(r)) - Q_\ell^{\mathrm{G}}(r)) = 0$ for all $\ell \ge 0$. -/
theorem tendsto_mul_sq_neg_potentialV_sub_potQG_atTop {ω : ℝ} (ℓ : ℕ)
    (hω : 0 < ω) (hΓ : 0 < B.Gamma_a ω) :
    Filter.Tendsto (fun r : ℝ ↦ (r : ℂ) ^ 2 * ((-B.potentialV ω ℓ r) - B.potQG ω ℓ r))
      Filter.atTop (nhds 0) := by
  have hev : (fun r : ℝ ↦ (r : ℂ) ^ 2 * ((-B.potentialV ω ℓ r) - B.potQG ω ℓ r)) =ᶠ[Filter.atTop]
      fun r : ℝ ↦ -(((4 * Real.pi * B.G * B.Rsun ^ 2 / B.c_a ^ 2) * (r ^ 2 * B.rho0 r) +
          (8 * Real.pi * B.Rsun ^ 2 * B.G / B.c_a ^ 2) *
            (r⁻¹ * ∫ s in Set.Ioi r, s ^ 2 * B.rho0 s) : ℝ) : ℂ) -
        ((B.nuSq ω ℓ r - 1 / 4) - B.muSqSubQuarter ω ℓ) := by
    filter_upwards [Filter.eventually_gt_atTop B.ra] with r hr
    have hrpos : 0 < r := lt_trans B.ra_pos hr
    have hΓr : 0 < B.Gamma ω r := by rw [B.Gamma_atmo ω r (le_of_lt hr)]; exact hΓ
    have hr0 : r ≠ 0 := ne_of_gt hrpos
    have hrc0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
    have hc0 : B.c_a ≠ 0 := ne_of_gt B.c_a_pos
    rw [B.potentialV_atmo ω ℓ hr (B.F0_ne_zero_of_pos hω hrpos hΓr)
      (B.Fell_ne_zero_of_pos (ℓ := ℓ) hω hrpos hΓr), B.potQG_def]
    have hgrav := B.neg_deriv_phi0Deriv_div_c_a_sq_eq hr
    have hdiff_real : -(deriv B.phi0Deriv r / B.c_a ^ 2) -
        2 * B.Rsun ^ 2 * B.G * B.totalSolarMass / (B.c_a ^ 2 * r ^ 3) =
        -(4 * Real.pi * B.G * B.Rsun ^ 2 * B.rho0 r / B.c_a ^ 2 +
          (2 * B.Rsun ^ 2 * B.G / (B.c_a ^ 2 * r ^ 3)) *
            (4 * Real.pi * ∫ s in Set.Ioi r, s ^ 2 * B.rho0 s)) := by linarith
    have hmul_real : r ^ 2 * (-(deriv B.phi0Deriv r / B.c_a ^ 2) -
        2 * B.Rsun ^ 2 * B.G * B.totalSolarMass / (B.c_a ^ 2 * r ^ 3)) =
        -((4 * Real.pi * B.G * B.Rsun ^ 2 / B.c_a ^ 2) * (r ^ 2 * B.rho0 r) +
          (8 * Real.pi * B.Rsun ^ 2 * B.G / B.c_a ^ 2) *
            (r⁻¹ * ∫ s in Set.Ioi r, s ^ 2 * B.rho0 s)) := by
      rw [hdiff_real]; field_simp [hr0, hc0]; ring
    have hmul_c : (r : ℂ) ^ 2 * (-((deriv B.phi0Deriv r / B.c_a ^ 2 : ℝ) : ℂ) -
        ((2 * B.Rsun ^ 2 * B.G * B.totalSolarMass / (B.c_a ^ 2 * r ^ 3) : ℝ) : ℂ)) =
        -(((4 * Real.pi * B.G * B.Rsun ^ 2 / B.c_a ^ 2) * (r ^ 2 * B.rho0 r) +
          (8 * Real.pi * B.Rsun ^ 2 * B.G / B.c_a ^ 2) *
            (r⁻¹ * ∫ s in Set.Ioi r, s ^ 2 * B.rho0 s) : ℝ) : ℂ) := by
      simpa [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_pow] using
        congrArg (fun x : ℝ ↦ (x : ℂ)) hmul_real
    have halg : (r : ℂ) ^ 2 *
        (-(-B.ksfAtmoSq ω + ((deriv B.phi0Deriv r / B.c_a ^ 2 : ℝ) : ℂ) -
            ((B.etaAtmo / r : ℝ) : ℂ) + (B.nuSq ω ℓ r - 1 / 4) / (r : ℂ) ^ 2) -
          (B.ksfAtmoSq ω + ((B.etaAtmo / r : ℝ) : ℂ) +
            ((2 * B.Rsun ^ 2 * B.G * B.totalSolarMass / (B.c_a ^ 2 * r ^ 3) : ℝ) : ℂ) -
            B.muSqSubQuarter ω ℓ / (r : ℂ) ^ 2)) =
        (r : ℂ) ^ 2 * (-((deriv B.phi0Deriv r / B.c_a ^ 2 : ℝ) : ℂ) -
          ((2 * B.Rsun ^ 2 * B.G * B.totalSolarMass / (B.c_a ^ 2 * r ^ 3) : ℝ) : ℂ)) -
          ((B.nuSq ω ℓ r - 1 / 4) - B.muSqSubQuarter ω ℓ) := by
      field_simp [hrc0]; ring
    rw [halg, hmul_c]
  rw [Filter.tendsto_congr' hev]
  have h1 : Filter.Tendsto
      (fun r : ℝ ↦ (((4 * Real.pi * B.G * B.Rsun ^ 2 / B.c_a ^ 2) * (r ^ 2 * B.rho0 r) +
        (8 * Real.pi * B.Rsun ^ 2 * B.G / B.c_a ^ 2) *
          (r⁻¹ * ∫ s in Set.Ioi r, s ^ 2 * B.rho0 s) : ℝ) : ℂ)) Filter.atTop (nhds 0) :=
    tendsto_ofReal_zero (by
      simpa using (((B.tendsto_pow_mul_rho0_atTop 2).const_mul _).add
        (((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul
          B.tendsto_integral_Ioi_sq_mul_rho0_atTop).const_mul _)))
  have h2 : Filter.Tendsto (fun r : ℝ ↦ (B.nuSq ω ℓ r - 1 / 4) - B.muSqSubQuarter ω ℓ)
      Filter.atTop (nhds 0) := by
    simpa using (B.tendsto_nuSq_sub_quarter_atTop ℓ hω hΓ).sub_const (B.muSqSubQuarter ω ℓ)
  simpa using h1.neg.sub h2

/-- Brunt–Väisälä buoyancy frequency $N(r) = \sqrt{N^2(r)}$. -/
def buoyancyFreq (r : ℝ) : ℝ := Real.sqrt (B.buoyancyFreqSq r)

theorem buoyancyFreq_def (r : ℝ) : B.buoyancyFreq r = Real.sqrt (B.buoyancyFreqSq r) := by rfl

theorem buoyancyFreq_nonneg (r : ℝ) : 0 ≤ B.buoyancyFreq r := Real.sqrt_nonneg _

/-- Maximum radiative-zone buoyancy frequency
$N_{\mathrm{rad}} := \sup_{r \in [0, 0.7]} N(r)$ up to the solar tachocline. -/
def buoyancyFreqRad : ℝ := sSup (B.buoyancyFreq '' Set.Icc 0 (7 / 10))

theorem buoyancyFreqRad_def :
    B.buoyancyFreqRad = sSup (B.buoyancyFreq '' Set.Icc 0 (7 / 10)) := by rfl

/-- Boundedness above of the buoyancy frequency $N(r)$ on the radiative zone $[0, 0.7]$. -/
theorem bddAbove_buoyancyFreq_Icc : BddAbove (B.buoyancyFreq '' Set.Icc 0 (7 / 10)) := by
  set K : Set ℝ := Set.Icc 0 (7 / 10)
  have hsub : K ⊆ Set.Ici 0 := fun _ hx ↦ hx.1
  have hρ_cont : ContinuousOn B.rho0 K := B.contDiff_rho0.continuousOn.mono hsub
  obtain ⟨Mρ, hMρ⟩ := isCompact_Icc.bddAbove_image hρ_cont.abs
  have hMρ_nn : 0 ≤ Mρ := le_trans (abs_nonneg (B.rho0 0))
    (hMρ ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩)
  set hscale : ℝ → ℝ := fun r ↦
    (-derivWithin B.rho0 (Set.Ici 0) r / B.rho0 r) -
      (-derivWithin B.p0 (Set.Ici 0) r / B.p0 r) / B.gamma r
  have hdρ : ContinuousOn (derivWithin B.rho0 (Set.Ici 0)) K :=
    (B.contDiff_rho0.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by norm_num)).mono hsub
  have hdp : ContinuousOn (derivWithin B.p0 (Set.Ici 0)) K :=
    (B.contDiff_p0.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by norm_num)).mono hsub
  have hh_cont : ContinuousOn hscale K :=
    (hdρ.neg.div hρ_cont fun r hr ↦ ne_of_gt (B.rho0_pos r hr.1)).sub
      ((hdp.neg.div (B.contDiff_p0.continuousOn.mono hsub)
        fun r hr ↦ ne_of_gt (B.p0_pos r hr.1)).div
        (B.contDiff_gamma.continuousOn.mono hsub) fun r hr ↦ ne_of_gt (B.gamma_pos hr.1))
  obtain ⟨Mh, hMh⟩ := isCompact_Icc.bddAbove_image hh_cont.abs
  have hMh_nn : 0 ≤ Mh := le_trans (abs_nonneg (hscale 0))
    (hMh ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩)
  refine ⟨max (B.buoyancyFreq 0) (Real.sqrt (4 * Real.pi * B.G * Mρ * Mh)), ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hrpos
  · exact le_max_left _ _
  · refine le_trans ?_ (le_max_right _ _)
    rw [B.buoyancyFreq_def]
    apply Real.sqrt_le_sqrt
    have hphi_le : B.phi0Deriv r / B.Rsun ^ 2 ≤ 4 * Real.pi * B.G * Mρ := by
      rw [B.phi0Deriv_def, gravPotentialDeriv_def]
      have hint_le : ∫ s in (0 : ℝ)..r, B.rho0 s * s ^ 2 ≤ ∫ s in (0 : ℝ)..r, Mρ * r ^ 2 := by
        apply intervalIntegral.integral_mono_on (le_of_lt hrpos)
        · exact ((B.contDiff_rho0.continuousOn.mono fun s hs ↦ by
            rw [Set.uIcc_of_le (le_of_lt hrpos)] at hs; exact hs.1).mul
            (continuousOn_pow 2)).intervalIntegrable
        · exact intervalIntegrable_const
        · intro s hs
          have hsK : s ∈ K := ⟨hs.1, le_trans hs.2 hr.2⟩
          have hρs : B.rho0 s ≤ Mρ := le_trans (le_abs_self _) (hMρ ⟨s, hsK, rfl⟩)
          have hsq : s ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [hs.1]) hs.2
          exact mul_le_mul hρs hsq (sq_nonneg s) hMρ_nn
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
      have hRsun0 : B.Rsun ≠ 0 := ne_of_gt B.Rsun_pos
      have hr0 : r ≠ 0 := ne_of_gt hrpos
      have hnonneg_fac : 0 ≤ 4 * Real.pi * B.G * B.Rsun ^ 2 / r ^ 2 := by
        have := B.G_nonneg; positivity
      have h1 : (4 * Real.pi * B.G * B.Rsun ^ 2 / r ^ 2) *
          (∫ s in (0 : ℝ)..r, B.rho0 s * s ^ 2) / B.Rsun ^ 2 ≤
          (4 * Real.pi * B.G * B.Rsun ^ 2 / r ^ 2) * (r * (Mρ * r ^ 2)) / B.Rsun ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hint_le hnonneg_fac) (sq_nonneg _)
      have h2 : (4 * Real.pi * B.G * B.Rsun ^ 2 / r ^ 2) * (r * (Mρ * r ^ 2)) / B.Rsun ^ 2 =
          4 * Real.pi * B.G * Mρ * r := by field_simp [hRsun0, hr0]
      rw [h2] at h1
      have hr1 : r ≤ 1 := by linarith [hr.2]
      have hGM : 0 ≤ 4 * Real.pi * B.G * Mρ := by have := B.G_nonneg; positivity
      nlinarith
    have hphi_nn : 0 ≤ B.phi0Deriv r / B.Rsun ^ 2 :=
      div_nonneg (gravPotentialDeriv_nonneg B.G_nonneg (le_of_lt hrpos) fun s hs ↦
        le_of_lt (B.rho0_pos s hs.1)) (sq_nonneg _)
    have hsh_eq : invScaleHeight B.rho0 r - invScaleHeight B.p0 r / B.gamma r = hscale r := by
      rw [invScaleHeight_def, invScaleHeight_def,
        ← derivWithin_of_mem_nhds (Ici_mem_nhds hrpos),
        ← derivWithin_of_mem_nhds (Ici_mem_nhds hrpos)]
    have hsh_le : invScaleHeight B.rho0 r - invScaleHeight B.p0 r / B.gamma r ≤ Mh := by
      rw [hsh_eq]; exact le_trans (le_abs_self _) (hMh ⟨r, hr, rfl⟩)
    rw [B.buoyancyFreqSq_def]
    exact le_trans (le_abs_self _) (by
      rw [abs_mul, abs_of_nonneg hphi_nn, hsh_eq]
      exact mul_le_mul hphi_le (hMh ⟨r, hr, rfl⟩) (abs_nonneg _)
        (by have := B.G_nonneg; positivity))

/-- Every radiative-zone buoyancy frequency $N(r)$ for $r \in [0, 0.7]$ is bounded above by
$N_{\mathrm{rad}}$. -/
theorem le_buoyancyFreqRad {r : ℝ} (hr : r ∈ Set.Icc 0 (7 / 10)) :
    B.buoyancyFreq r ≤ B.buoyancyFreqRad :=
  le_csSup B.bddAbove_buoyancyFreq_Icc ⟨r, hr, rfl⟩

theorem buoyancyFreqRad_nonneg : 0 ≤ B.buoyancyFreqRad :=
  le_trans (B.buoyancyFreq_nonneg 0) (B.le_buoyancyFreqRad ⟨le_rfl, by norm_num⟩)

/-! ### Regularized ODE coefficients, first-order system, and ABC conjugation -/

/-- Regularized leading coefficient $q_1(r; \omega, \ell)$ in cleared-denominator polynomial form
($-1$ for $\ell = 0$ and $-\mathsf{F}_0(r)\mathsf{F}_\ell(r) / r^2$ for $\ell > 0$), avoiding
division by $\mathsf{F}_\ell(r)$ across Lamb singularities. -/
def qReg1 (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  if ℓ = 0 then -1 else -(B.F0 ω r * B.Fell ω ℓ r) / (r : ℂ) ^ 2

theorem qReg1_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.qReg1 ω ℓ r =
      if ℓ = 0 then -1 else -(B.F0 ω r * B.Fell ω ℓ r) / (r : ℂ) ^ 2 := by rfl

/-- Regularized first-order coefficient $q_2(r; \omega, \ell)$ in cleared-denominator polynomial
form, avoiding division by $\mathsf{F}_\ell(r)$ across Lamb singularities. -/
def qReg2 (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  if ℓ = 0 then (r : ℂ) * (invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) - 1
  else ((r : ℂ) * (invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) - 1) *
      (B.F0 ω r * B.Fell ω ℓ r / (r : ℂ) ^ 2) +
    ((ℓ * (ℓ + 1) : ℕ) : ℂ) * deriv (B.F0 ω) r / (r : ℂ)

theorem qReg2_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.qReg2 ω ℓ r =
      if ℓ = 0 then (r : ℂ) * (invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) - 1
      else ((r : ℂ) * (invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) - 1) *
          (B.F0 ω r * B.Fell ω ℓ r / (r : ℂ) ^ 2) +
        ((ℓ * (ℓ + 1) : ℕ) : ℂ) * deriv (B.F0 ω) r / (r : ℂ) := by rfl

/-- Regularized zero-order coefficient $q_3(r; \omega, \ell)$ in cleared-denominator polynomial
form, avoiding division by $\mathsf{F}_\ell(r)$ across Lamb singularities. -/
def qReg3 (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  if ℓ = 0 then
    (-B.k0Sq ω r + ((deriv B.phi0Deriv r / B.c0 r ^ 2 : ℝ) : ℂ)) * (r : ℂ) ^ 2 + 2 +
      2 * (r : ℂ) * ((invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) -
        (invScaleHeight B.p0 r : ℂ) / (B.gamma r : ℂ))
  else
    B.qHat3Base ω r * B.F0 ω r * B.Fell ω ℓ r +
      (2 / (r : ℂ) - (invScaleHeight B.p0 r : ℂ) / (B.gamma r : ℂ)) *
        (((ℓ * (ℓ + 1) : ℕ) : ℂ) * deriv (B.F0 ω) r) +
      ((ℓ * (ℓ + 1) : ℕ) : ℂ) * (B.k0Sq ω r - (B.kBuoyancySq r : ℂ)) * B.Fell ω ℓ r

theorem qReg3_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.qReg3 ω ℓ r =
      if ℓ = 0 then
        (-B.k0Sq ω r + ((deriv B.phi0Deriv r / B.c0 r ^ 2 : ℝ) : ℂ)) * (r : ℂ) ^ 2 + 2 +
          2 * (r : ℂ) * ((invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) -
            (invScaleHeight B.p0 r : ℂ) / (B.gamma r : ℂ))
      else
        B.qHat3Base ω r * B.F0 ω r * B.Fell ω ℓ r +
          (2 / (r : ℂ) - (invScaleHeight B.p0 r : ℂ) / (B.gamma r : ℂ)) *
            (((ℓ * (ℓ + 1) : ℕ) : ℂ) * deriv (B.F0 ω) r) +
          ((ℓ * (ℓ + 1) : ℕ) : ℂ) * (B.k0Sq ω r - (B.kBuoyancySq r : ℂ)) * B.Fell ω ℓ r := by rfl

@[simp]
theorem qReg1_zero (ω r : ℝ) : B.qReg1 ω 0 r = -1 := by simp [qReg1_def]

@[simp]
theorem qReg2_zero (ω r : ℝ) :
    B.qReg2 ω 0 r = (r : ℂ) * (invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) - 1 := by
  simp [qReg2_def]

theorem qReg3_zero (ω : ℝ) {r : ℝ} (hr : r ≠ 0) :
    B.qReg3 ω 0 r = (r : ℂ) ^ 2 * B.qHat3Base ω r := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  simp only [qReg3_def, ↓reduceIte, B.qHat3Base_def, ← div_div]
  set α : ℂ := (invScaleHeight B.p0 r : ℂ) / (B.gamma r : ℂ)
  field_simp [hr']

theorem qReg1_of_pos_eq (ω : ℝ) {ℓ : ℕ} (hℓ : 0 < ℓ) (r : ℝ) :
    B.qReg1 ω ℓ r = -(B.F0 ω r * B.Fell ω ℓ r) / (r : ℂ) ^ 2 := by
  simp [qReg1_def, Nat.ne_of_gt hℓ]

theorem qReg2_of_pos_eq (ω : ℝ) {ℓ : ℕ} (hℓ : 0 < ℓ) (r : ℝ) :
    B.qReg2 ω ℓ r =
      ((r : ℂ) * (invScaleHeight (fun t ↦ B.gamma t * B.p0 t) r : ℂ) - 1) *
          (B.F0 ω r * B.Fell ω ℓ r / (r : ℂ) ^ 2) +
        ((ℓ * (ℓ + 1) : ℕ) : ℂ) * deriv (B.F0 ω) r / (r : ℂ) := by
  simp [qReg2_def, Nat.ne_of_gt hℓ]

theorem qReg3_of_pos_eq (ω : ℝ) {ℓ : ℕ} (hℓ : 0 < ℓ) (r : ℝ) :
    B.qReg3 ω ℓ r =
      B.qHat3Base ω r * B.F0 ω r * B.Fell ω ℓ r +
        (2 / (r : ℂ) - (invScaleHeight B.p0 r : ℂ) / (B.gamma r : ℂ)) *
          (((ℓ * (ℓ + 1) : ℕ) : ℂ) * deriv (B.F0 ω) r) +
        ((ℓ * (ℓ + 1) : ℕ) : ℂ) * (B.k0Sq ω r - (B.kBuoyancySq r : ℂ)) * B.Fell ω ℓ r := by
  simp [qReg3_def, Nat.ne_of_gt hℓ]

/-- Away from $r = 0$, $q_1(r; \omega, 0) = r^2 \hat{q}_1(r; \omega, 0)$. -/
theorem qReg1_eq_sq_mul_qHat1_zero (ω : ℝ) {r : ℝ} (hr : r ≠ 0) :
    B.qReg1 ω 0 r = (r : ℂ) ^ 2 * B.qHat1 ω 0 r := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [qReg1_zero, B.qHat1_zero]; field_simp [hr']

/-- Away from $r = 0$, $q_2(r; \omega, 0) = r^2 \hat{q}_2(r; \omega, 0)$. -/
theorem qReg2_eq_sq_mul_qHat2_zero (ω : ℝ) {r : ℝ} (hr : r ≠ 0) :
    B.qReg2 ω 0 r = (r : ℂ) ^ 2 * B.qHat2 ω 0 r := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [qReg2_zero, B.qHat2_zero]; field_simp [hr']

/-- Away from $r = 0$, $q_3(r; \omega, 0) = r^2 \hat{q}_3(r; \omega, 0)$. -/
theorem qReg3_eq_sq_mul_qHat3_zero (ω : ℝ) {r : ℝ} (hr : r ≠ 0) :
    B.qReg3 ω 0 r = (r : ℂ) ^ 2 * B.qHat3 ω 0 r := by
  rw [B.qReg3_zero ω hr, B.qHat3_zero]

/-- Away from Lamb singularities $\mathsf{F}_\ell(r) = 0$, $q_1(r; \omega, \ell) =
\mathsf{F}_\ell(r)^2 \hat{q}_1(r; \omega, \ell)$ for $\ell > 0$. -/
theorem qReg1_eq_sq_mul_qHat1_of_pos (ω : ℝ) {ℓ : ℕ} (hℓ : 0 < ℓ) {r : ℝ}
    (hFell : B.Fell ω ℓ r ≠ 0) :
    B.qReg1 ω ℓ r = B.Fell ω ℓ r ^ 2 * B.qHat1 ω ℓ r := by
  rw [B.qReg1_of_pos_eq ω hℓ, B.qHat1_of_pos ω hℓ]
  by_cases hr : (r : ℂ) = 0
  · simp [hr]
  · field_simp [hr, hFell]

/-- Away from Lamb singularities $\mathsf{F}_\ell(r) = 0$, $q_2(r; \omega, \ell) =
\mathsf{F}_\ell(r)^2 \hat{q}_2(r; \omega, \ell)$ for $\ell > 0$. -/
theorem qReg2_eq_sq_mul_qHat2_of_pos (ω : ℝ) {ℓ : ℕ} (hℓ : 0 < ℓ) {r : ℝ}
    (hFell : B.Fell ω ℓ r ≠ 0) :
    B.qReg2 ω ℓ r = B.Fell ω ℓ r ^ 2 * B.qHat2 ω ℓ r := by
  rw [B.qReg2_of_pos_eq ω hℓ, B.qHat2_of_pos ω hℓ]
  by_cases hr : (r : ℂ) = 0
  · simp [hr]
  · field_simp [hr, hFell]

/-- Away from Lamb singularities $\mathsf{F}_\ell(r) = 0$, $q_3(r; \omega, \ell) =
\mathsf{F}_\ell(r)^2 \hat{q}_3(r; \omega, \ell)$ for $\ell > 0$. -/
theorem qReg3_eq_sq_mul_qHat3_of_pos (ω : ℝ) {ℓ : ℕ} (hℓ : 0 < ℓ) {r : ℝ}
    (hFell : B.Fell ω ℓ r ≠ 0) :
    B.qReg3 ω ℓ r = B.Fell ω ℓ r ^ 2 * B.qHat3 ω ℓ r := by
  rw [B.qReg3_of_pos_eq ω hℓ, B.qHat3_of_pos ω hℓ]
  field_simp [hFell]

/-- First-order homogeneous ODE system $r q_1 v' + q_2 v + q_3 w = 0$ and $r w' - v = 0$ solved by
the Green's-kernel assembling algorithm. -/
def FirstOrderHomogeneous (ω : ℝ) (ℓ : ℕ) (w v : ℝ → ℂ) (r : ℝ) : Prop :=
  (r : ℂ) * B.qReg1 ω ℓ r * deriv v r + B.qReg2 ω ℓ r * v r + B.qReg3 ω ℓ r * w r = 0 ∧
    (r : ℂ) * deriv w r - v r = 0

@[simp]
theorem firstOrderHomogeneous_iff (ω : ℝ) (ℓ : ℕ) (w v : ℝ → ℂ) (r : ℝ) :
    B.FirstOrderHomogeneous ω ℓ w v r ↔
      (r : ℂ) * B.qReg1 ω ℓ r * deriv v r + B.qReg2 ω ℓ r * v r + B.qReg3 ω ℓ r * w r = 0 ∧
        (r : ℂ) * deriv w r - v r = 0 := by
  rfl

/-- Linearity of the first-order homogeneous system under scalar multiplication. -/
theorem FirstOrderHomogeneous.const_mul {ω : ℝ} {ℓ : ℕ} {w v : ℝ → ℂ} {r : ℝ}
    (h : B.FirstOrderHomogeneous ω ℓ w v r) (c : ℂ) :
    B.FirstOrderHomogeneous ω ℓ (fun t ↦ c * w t) (fun t ↦ c * v t) r := by
  rcases h with ⟨h1, h2⟩
  rw [firstOrderHomogeneous_iff, deriv_const_mul_field, deriv_const_mul_field]
  exact ⟨by linear_combination c * h1, by linear_combination c * h2⟩

/-- Pointwise equivalence between the first-order homogeneous system with $v(t) = t w'(t)$ and
$\mathfrak{L}_\ell w(r) = 0$ away from Lamb singularities. -/
theorem firstOrderHomogeneous_mul_deriv_iff_Lorigin (ω : ℝ) (ℓ : ℕ) (w : ℝ → ℂ) {r : ℝ}
    (hr : 0 < r) (hreg : ℓ = 0 ∨ B.Fell ω ℓ r ≠ 0) :
    B.FirstOrderHomogeneous ω ℓ w (fun t : ℝ ↦ (t : ℂ) * deriv w t) r ↔
      B.Lorigin ω ℓ w r = 0 := by
  rw [firstOrderHomogeneous_iff, sub_self, eq_self, and_true, B.Lorigin_def]
  have hr0 : r ≠ 0 := ne_of_gt hr
  by_cases hℓ : ℓ = 0
  · subst hℓ
    rw [B.qReg1_eq_sq_mul_qHat1_zero ω hr0, B.qReg2_eq_sq_mul_qHat2_zero ω hr0,
      B.qReg3_eq_sq_mul_qHat3_zero ω hr0]
    have hsq : (r : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr0)
    have hfac : (r : ℂ) * ((r : ℂ) ^ 2 * B.qHat1 ω 0 r) *
          deriv (fun t : ℝ ↦ (t : ℂ) * deriv w t) r +
        (r : ℂ) ^ 2 * B.qHat2 ω 0 r * ((r : ℂ) * deriv w r) +
        (r : ℂ) ^ 2 * B.qHat3 ω 0 r * w r =
        (r : ℂ) ^ 2 * (B.qHat1 ω 0 r * ((r : ℂ) * deriv (fun t : ℝ ↦ (t : ℂ) * deriv w t) r) +
          B.qHat2 ω 0 r * ((r : ℂ) * deriv w r) + B.qHat3 ω 0 r * w r) := by ring
    rw [hfac, mul_eq_zero, or_iff_right hsq]
  · have hℓp : 0 < ℓ := Nat.pos_of_ne_zero hℓ
    have hFell : B.Fell ω ℓ r ≠ 0 := hreg.resolve_left hℓ
    rw [B.qReg1_eq_sq_mul_qHat1_of_pos ω hℓp hFell,
      B.qReg2_eq_sq_mul_qHat2_of_pos ω hℓp hFell,
      B.qReg3_eq_sq_mul_qHat3_of_pos ω hℓp hFell]
    have hsq : B.Fell ω ℓ r ^ 2 ≠ 0 := pow_ne_zero 2 hFell
    have hfac : (r : ℂ) * (B.Fell ω ℓ r ^ 2 * B.qHat1 ω ℓ r) *
          deriv (fun t : ℝ ↦ (t : ℂ) * deriv w t) r +
        B.Fell ω ℓ r ^ 2 * B.qHat2 ω ℓ r * ((r : ℂ) * deriv w r) +
        B.Fell ω ℓ r ^ 2 * B.qHat3 ω ℓ r * w r =
        B.Fell ω ℓ r ^ 2 *
          (B.qHat1 ω ℓ r * ((r : ℂ) * deriv (fun t : ℝ ↦ (t : ℂ) * deriv w t) r) +
            B.qHat2 ω ℓ r * ((r : ℂ) * deriv w r) + B.qHat3 ω ℓ r * w r) := by ring
    rw [hfac, mul_eq_zero, or_iff_right hsq]

/-- Local equivalence in a neighborhood of $r > 0$ (away from Lamb singularities) between the
first-order homogeneous system for $(w, v)$ and $v(t) = t w'(t)$ with $\mathfrak{L}_\ell w = 0$.
-/
theorem firstOrderHomogeneous_iff_Lorigin (ω : ℝ) (ℓ : ℕ) {w v : ℝ → ℂ} {r : ℝ}
    (hr : 0 < r) (hreg : ℓ = 0 ∨ B.Fell ω ℓ r ≠ 0) :
    (∀ᶠ t in nhds r, B.FirstOrderHomogeneous ω ℓ w v t) ↔
      (v =ᶠ[nhds r] fun t ↦ (t : ℂ) * deriv w t) ∧
        (∀ᶠ t in nhds r, B.Lorigin ω ℓ w t = 0) := by
  have hreg_ev : ∀ᶠ t in nhds r, ℓ = 0 ∨ B.Fell ω ℓ t ≠ 0 := by
    rcases hreg with rfl | hFell
    · exact Filter.Eventually.of_forall fun _ ↦ Or.inl rfl
    · exact ((B.contDiffAt_Fell ω ℓ hr).continuousAt.eventually_ne hFell).mono
        fun _ ht ↦ Or.inr ht
  constructor
  · intro h
    have hv_eq : v =ᶠ[nhds r] fun t : ℝ ↦ (t : ℂ) * deriv w t :=
      h.mono fun t ht ↦ (sub_eq_zero.mp ht.2).symm
    refine ⟨hv_eq, ?_⟩
    filter_upwards [h, Ioi_mem_nhds hr, hreg_ev, hv_eq.eventuallyEq_nhds] with t ht htp htreg hvt
    rw [← B.firstOrderHomogeneous_mul_deriv_iff_Lorigin ω ℓ w htp htreg,
      firstOrderHomogeneous_iff]
    rw [firstOrderHomogeneous_iff, hvt.deriv_eq, hvt.eq_of_nhds] at ht
    exact ht
  · rintro ⟨hv_eq, hL⟩
    filter_upwards [hL, Ioi_mem_nhds hr, hreg_ev, hv_eq.eventuallyEq_nhds] with t htL htp
      htreg hvt
    have hpt := (B.firstOrderHomogeneous_mul_deriv_iff_Lorigin ω ℓ w htp htreg).mpr htL
    rw [firstOrderHomogeneous_iff] at hpt ⊢
    rwa [hvt.deriv_eq, hvt.eq_of_nhds]

/-- Original-variable absorbing boundary coefficient
$\mathcal{N}_{\mathrm{abc}}(r) := \mathcal{Z}_{\mathrm{abc}} \mathfrak{I}_\ell(r) +
\mathfrak{I}_\ell'(r)$. -/
def origABCCoeff (ω : ℝ) (ℓ : ℕ) (zAbc : ℂ) (r : ℝ) : ℂ :=
  zAbc * B.liouvilleFactor ω ℓ r + deriv (B.liouvilleFactor ω ℓ) r

theorem origABCCoeff_def (ω : ℝ) (ℓ : ℕ) (zAbc : ℂ) (r : ℝ) :
    B.origABCCoeff ω ℓ zAbc r =
      zAbc * B.liouvilleFactor ω ℓ r + deriv (B.liouvilleFactor ω ℓ) r := by rfl

/-- Repaired absorbing boundary condition conjugation: for $u = \mathfrak{I}_\ell \tilde{u}$ with
$r > 0$ and $\mathfrak{I}_\ell(r) \ne 0$, the Schrödinger ABC $\tilde{u}'(r) =
\mathcal{Z}_{\mathrm{abc}} \tilde{u}(r)$ is equivalent to $\mathfrak{I}_\ell(r) (r u'(r)) =
r \mathcal{N}_{\mathrm{abc}}(r) u(r)$. -/
theorem abc_conjugation_iff (ω : ℝ) (ℓ : ℕ) (zAbc : ℂ) {uTilde : ℝ → ℂ} {r : ℝ}
    (hr : 0 < r) (hI_diff : DifferentiableAt ℝ (B.liouvilleFactor ω ℓ) r)
    (hu_diff : DifferentiableAt ℝ uTilde r) (hI_ne : B.liouvilleFactor ω ℓ r ≠ 0) :
    deriv uTilde r = zAbc * uTilde r ↔
      B.liouvilleFactor ω ℓ r *
          ((r : ℂ) * deriv (fun t ↦ B.liouvilleFactor ω ℓ t * uTilde t) r) =
        (r : ℂ) * B.origABCCoeff ω ℓ zAbc r * (B.liouvilleFactor ω ℓ r * uTilde r) := by
  rw [deriv_fun_mul hI_diff hu_diff, origABCCoeff_def]
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  have hfac : (r : ℂ) * B.liouvilleFactor ω ℓ r ^ 2 ≠ 0 :=
    mul_ne_zero hr0 (pow_ne_zero 2 hI_ne)
  rw [← sub_eq_zero (a := deriv uTilde r),
    ← sub_eq_zero (a := B.liouvilleFactor ω ℓ r * _)]
  have hid : B.liouvilleFactor ω ℓ r *
        ((r : ℂ) * (deriv (B.liouvilleFactor ω ℓ) r * uTilde r +
          B.liouvilleFactor ω ℓ r * deriv uTilde r)) -
      (r : ℂ) * (zAbc * B.liouvilleFactor ω ℓ r + deriv (B.liouvilleFactor ω ℓ) r) *
        (B.liouvilleFactor ω ℓ r * uTilde r) =
      ((r : ℂ) * B.liouvilleFactor ω ℓ r ^ 2) * (deriv uTilde r - zAbc * uTilde r) := by ring
  rw [hid, mul_eq_zero, or_iff_right hfac]

/-- First-order Algorithm 1 boundary condition form: for $u = \mathfrak{I}_\ell \tilde{u}$ and
$v(r) = r u'(r)$, $\mathfrak{I}_\ell(r) v(r) - r \mathcal{N}_{\mathrm{abc}}(r) u(r) = 0$ holds if
and only if $\tilde{u}'(r) = \mathcal{Z}_{\mathrm{abc}} \tilde{u}(r)$. -/
theorem abc_firstOrder_bc_iff (ω : ℝ) (ℓ : ℕ) (zAbc : ℂ) {uTilde v : ℝ → ℂ} {r : ℝ}
    (hr : 0 < r) (hI_diff : DifferentiableAt ℝ (B.liouvilleFactor ω ℓ) r)
    (hu_diff : DifferentiableAt ℝ uTilde r) (hI_ne : B.liouvilleFactor ω ℓ r ≠ 0)
    (hv : v r = (r : ℂ) * deriv (fun t ↦ B.liouvilleFactor ω ℓ t * uTilde t) r) :
    B.liouvilleFactor ω ℓ r * v r -
        (r : ℂ) * B.origABCCoeff ω ℓ zAbc r * (B.liouvilleFactor ω ℓ r * uTilde r) = 0 ↔
      deriv uTilde r = zAbc * uTilde r := by
  rw [hv, sub_eq_zero, (B.abc_conjugation_iff ω ℓ zAbc hr hI_diff hu_diff hI_ne).symm]

/-! ### Zero-gravity approximation and 3D radial Galbrun-to-modal-ODE reduction -/

/-- Under $E_{\mathrm{he}}(r) = 0$, $\mathsf{F}_0(r; \omega) = k_0^2(r) r^2$. -/
theorem F0_of_Ehe_eq_zero (ω : ℝ) {r : ℝ} (hE : B.Ehe r = 0) :
    B.F0 ω r = B.k0Sq ω r * (r : ℂ) ^ 2 := by
  rw [B.F0_def, hE]; simp

/-- Under $E_{\mathrm{he}}(r) = 0$, $\mathsf{F}_\ell(r; \omega) = k_0^2(r) r^2 - \ell(\ell + 1)$.
-/
theorem Fell_of_Ehe_eq_zero (ω : ℝ) (ℓ : ℕ) {r : ℝ} (hE : B.Ehe r = 0) :
    B.Fell ω ℓ r = B.k0Sq ω r * (r : ℂ) ^ 2 - ((ℓ * (ℓ + 1) : ℕ) : ℂ) := by
  rw [B.Fell_def, hE]; simp

/-- Under $E_{\mathrm{he}}(r) = 0$, the generalized Lamb frequency coincides with the standard
Lamb frequency: $\mathcal{S}_\ell^2(r) = S_\ell^2(r)$. -/
theorem genLambFreqSq_of_Ehe_eq_zero (ℓ : ℕ) {r : ℝ} (hE : B.Ehe r = 0) :
    B.genLambFreqSq ℓ r = B.lambFreqSq ℓ r := by
  rw [B.genLambFreqSq_def, hE]; simp

/-- Under $\phi_0'(r) = 0$, the Brunt–Väisälä buoyancy frequency vanishes: $N^2(r) = 0$. -/
theorem buoyancyFreqSq_of_phi0Deriv_eq_zero {r : ℝ} (hφ : B.phi0Deriv r = 0) :
    B.buoyancyFreqSq r = 0 := by
  rw [B.buoyancyFreqSq_def, hφ]; simp

/-- Under the zero-gravity approximation $\phi_0'(r) = 0$ and $E_{\mathrm{he}} = 0$ near $r$, the
generalized buoyancy frequency vanishes: $\mathcal{N}^2(r) = 0$. -/
theorem genBuoyancyFreqSq_of_zero_gravity {r : ℝ} (hφ : B.phi0Deriv r = 0)
    (hE : B.Ehe =ᶠ[nhds r] 0) : B.genBuoyancyFreqSq r = 0 := by
  have hEr : B.Ehe r = 0 := hE.eq_of_nhds
  have hdE : deriv B.Ehe r = 0 := by rw [hE.deriv_eq]; exact deriv_const r (0 : ℝ)
  rw [B.genBuoyancyFreqSq_def, B.buoyancyFreqSq_of_phi0Deriv_eq_zero hφ, hEr, hdE]; simp

/-- Under the zero-gravity approximation $\phi_0'(r) = 0$ and $E_{\mathrm{he}} = 0$ near $r$, the
buoyancy wavenumber vanishes: $k_{\mathcal{N}}^2(r) = 0$. -/
theorem kBuoyancySq_of_zero_gravity {r : ℝ} (hφ : B.phi0Deriv r = 0)
    (hE : B.Ehe =ᶠ[nhds r] 0) : B.kBuoyancySq r = 0 := by
  rw [B.kBuoyancySq_def, B.genBuoyancyFreqSq_of_zero_gravity hφ hE, zero_div, mul_zero]

/-- Zero-gravity Galbrun operator reduction: when $G = 0$ and the background pressure $p_0$ is
locally constant in a neighborhood of $x$, only the first two terms of the 3D time-harmonic
Galbrun operator remain. -/
theorem galbrunOp_zero_gravity (ω : ℝ) (ξ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} {c : ℝ} (hG : B.G = 0)
    (hp : ∀ᶠ y in nhds x, B.p0 ‖y‖ = c) :
    B.galbrunOp ω ξ x =
      (-((B.rho0 ‖x‖ : ℂ) * ((B.Rsun ^ 2 : ℝ) : ℂ) * B.sigmaSq ω ‖x‖)) • ξ x -
        grad3 (fun y ↦ ((B.gamma ‖y‖ * B.p0 ‖y‖ : ℝ) : ℂ) * div3 ξ y) x := by
  set fp : EuclideanSpace ℝ (Fin 3) → ℂ := fun y ↦ (B.p0 ‖y‖ : ℂ)
  have hfp_ev : fp =ᶠ[nhds x] fun _ ↦ (c : ℂ) := hp.mono fun _ hy ↦ congrArg Complex.ofReal hy
  have hfderiv_ev : ∀ᶠ y in nhds x, fderiv ℝ fp y = 0 := by
    filter_upwards [hfp_ev.eventuallyEq_nhds] with y hy
    rw [hy.fderiv_eq]; exact fderiv_const_apply (c : ℂ)
  have hgrad_ev : grad3 fp =ᶠ[nhds x] 0 := by
    filter_upwards [hfderiv_ev] with y hy
    ext i; simp [grad3_def, hy]
  have hdir_ev : dirDeriv3 ξ fp =ᶠ[nhds x] 0 := by
    filter_upwards [hfderiv_ev] with y hy
    simp [dirDeriv3_def, hy]
  have hphi_zero : B.gradPhi0 = 0 := by
    ext y i
    simp [B.gradPhi0_def, B.phi0Deriv_def, gravPotentialDeriv_def, hG]
  have hd_grad : dirDerivVec3 ξ (grad3 fp) x = 0 := by
    rw [dirDerivVec3_def, hgrad_ev.fderiv_eq]; simp
  have hd_phi : dirDerivVec3 ξ B.gradPhi0 x = 0 := by
    rw [dirDerivVec3_def, hphi_zero]; simp
  rw [B.galbrunOp_def, hgrad_ev.eq_of_nhds, grad3_congr_nhds hdir_ev, hd_grad, hd_phi]
  have hg0 : grad3 (0 : EuclideanSpace ℝ (Fin 3) → ℂ) x = 0 := by
    ext i; simp [grad3_def]
  rw [hg0]; simp

end SolarBackground

/-- Purely radial complex 3D displacement field $\boldsymbol{\xi}(\mathbf{x}) =
a(\|\mathbf{x}\|) \frac{\mathbf{x}}{\|\mathbf{x}\|}$. -/
def radialField3 (a : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  (a ‖x‖ / (‖x‖ : ℂ)) • WithLp.toLp 2 (fun i : Fin 3 ↦ (x i : ℂ))

theorem radialField3_def (a : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    radialField3 a x = (a ‖x‖ / (‖x‖ : ℂ)) • WithLp.toLp 2 (fun i : Fin 3 ↦ (x i : ℂ)) := by rfl

private def embedC3 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℂ (Fin 3) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 ↦ Complex.ofRealCLM.comp (EuclideanSpace.proj i))

private theorem embedC3_apply (x : EuclideanSpace ℝ (Fin 3)) :
    embedC3 x = WithLp.toLp 2 (fun i : Fin 3 ↦ (x i : ℂ)) := by rfl

private def unitRad3 (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  (1 / (‖x‖ : ℂ)) • WithLp.toLp 2 (fun i : Fin 3 ↦ (x i : ℂ))

private theorem radialField3_eq_smul_unitRad3 (a : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    radialField3 a x = a ‖x‖ • unitRad3 x := by
  rw [radialField3_def, unitRad3, smul_smul, div_eq_mul_one_div]

private theorem sum_fin3_ofReal_sq (x : EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin 3, (x i : ℂ) ^ 2) = (‖x‖ : ℂ) ^ 2 := by
  have hreal : (∑ i : Fin 3, x i ^ 2) = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ (Real.norm_eq_abs (x i) ▸ sq_abs (x i)).symm
  simpa [Complex.ofReal_sum, Complex.ofReal_pow] using congrArg (fun r : ℝ ↦ (r : ℂ)) hreal

private theorem hasFDerivAt_norm_of_ne_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hcomp := (Real.hasDerivAt_sqrt (ne_of_gt (sq_pos_of_pos hx0))).comp_hasFDerivAt x hsq
  have hfn : (Real.sqrt ∘ fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) = fun y ↦ ‖y‖ := by
    ext y; exact Real.sqrt_sq (norm_nonneg y)
  rw [hfn] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Real.sqrt_sq (le_of_lt hx0)]
  field_simp [ne_of_gt hx0]

private theorem fderiv_norm_stdBasis3 {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (i : Fin 3) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x (stdBasis3 i) = x i / ‖x‖ := by
  have hf := hasFDerivAt_norm_of_ne_zero hx
  rw [hf.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inv_eq_one_div]
  have hinner : inner ℝ x (stdBasis3 i) = x i := by
    rw [stdBasis3_def, PiLp.inner_apply]; simp [Pi.single_apply]
  rw [hinner]; ring

private theorem fderiv_radial_scalar_stdBasis3 {g : ℝ → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) (hg : DifferentiableAt ℝ g ‖x‖) (i : Fin 3) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖) x (stdBasis3 i) =
      deriv g ‖x‖ * ((x i : ℂ) / (‖x‖ : ℂ)) := by
  have hnorm := hasFDerivAt_norm_of_ne_zero hx
  have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv g ‖x‖)).comp (‖x‖⁻¹ • innerSL ℝ x)) x :=
    hg.hasDerivAt.hasFDerivAt.comp x hnorm
  rw [hf.fderiv, ContinuousLinearMap.comp_apply, ← hnorm.fderiv, fderiv_norm_stdBasis3 hx i,
    ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul]
  push_cast; ring

private theorem grad3_radial_scalar {g : ℝ → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) (hg : DifferentiableAt ℝ g ‖x‖) :
    grad3 (fun y ↦ g ‖y‖) x = deriv g ‖x‖ • unitRad3 x := by
  ext i
  simp only [grad3_def, unitRad3, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
    fderiv_radial_scalar_stdBasis3 hx hg i]
  ring

private theorem dirDeriv3_radialField3_radial {a g : ℝ → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) (hg : DifferentiableAt ℝ g ‖x‖) :
    dirDeriv3 (radialField3 a) (fun y ↦ g ‖y‖) x = a ‖x‖ * deriv g ‖x‖ := by
  have hn0 : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  rw [dirDeriv3_def]
  have hsum : (∑ i : Fin 3, radialField3 a x i *
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖) x (stdBasis3 i)) =
      (a ‖x‖ * deriv g ‖x‖ / (‖x‖ : ℂ) ^ 2) * ∑ i : Fin 3, (x i : ℂ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [radialField3_def, PiLp.smul_apply, smul_eq_mul,
      fderiv_radial_scalar_stdBasis3 hx hg i]
    ring
  rw [hsum, sum_fin3_ofReal_sq, div_mul_cancel₀ _ (pow_ne_zero 2 hn0)]

private theorem fderiv_radialField3_coord {h : ℝ → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) (hh : DifferentiableAt ℝ h ‖x‖) (i j : Fin 3) :
    (fderiv ℝ (radialField3 h) x (stdBasis3 i)) j =
      ((deriv h ‖x‖ * (‖x‖ : ℂ) - h ‖x‖) / (‖x‖ : ℂ) ^ 3) * (x i : ℂ) * (x j : ℂ) +
        (h ‖x‖ / (‖x‖ : ℂ)) * (((stdBasis3 i) j : ℝ) : ℂ) := by
  have hrpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hn0 : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrpos)
  set q : ℝ → ℂ := fun r ↦ h r / (r : ℂ)
  have hd_id : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 ‖x‖ := Complex.ofRealCLM.hasDerivAt
  have hqd : HasDerivAt q ((deriv h ‖x‖ * (‖x‖ : ℂ) - h ‖x‖) / (‖x‖ : ℂ) ^ 2) ‖x‖ := by
    simpa [q, Pi.div_def] using hh.hasDerivAt.div hd_id hn0
  have hnorm := hasFDerivAt_norm_of_ne_zero hx
  have hq_comp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ q ‖y‖)
      ((ContinuousLinearMap.toSpanSingleton ℝ
        ((deriv h ‖x‖ * (‖x‖ : ℂ) - h ‖x‖) / (‖x‖ : ℂ) ^ 2)).comp (‖x‖⁻¹ • innerSL ℝ x)) x :=
    hqd.hasFDerivAt.comp x hnorm
  have hsmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ q ‖y‖ • embedC3 y) _ x :=
    hq_comp.smul embedC3.hasFDerivAt
  have hfun : radialField3 h = fun y ↦ q ‖y‖ • embedC3 y := by
    ext y k; simp [radialField3_def, embedC3_apply, q]
  rw [hfun, hsmul.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    ← hnorm.fderiv, fderiv_norm_stdBasis3 hx i, ContinuousLinearMap.toSpanSingleton_apply,
    Complex.real_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, embedC3_apply, q]
  push_cast; field_simp [hn0]; ring

private theorem div3_radialField3 {a : ℝ → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) (ha : DifferentiableAt ℝ a ‖x‖) :
    div3 (radialField3 a) x = deriv a ‖x‖ + (2 / (‖x‖ : ℂ)) * a ‖x‖ := by
  have hn0 : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  rw [div3_def]
  have hdiag (i : Fin 3) : (((stdBasis3 i) i : ℝ) : ℂ) = 1 := by
    simp [stdBasis3_def]
  have hsum : (∑ i : Fin 3, (fderiv ℝ (radialField3 a) x (stdBasis3 i)) i) =
      ((deriv a ‖x‖ * (‖x‖ : ℂ) - a ‖x‖) / (‖x‖ : ℂ) ^ 3) * (∑ i : Fin 3, (x i : ℂ) ^ 2) +
        3 * (a ‖x‖ / (‖x‖ : ℂ)) := by
    trans ∑ i : Fin 3, (((deriv a ‖x‖ * (‖x‖ : ℂ) - a ‖x‖) / (‖x‖ : ℂ) ^ 3) * (x i : ℂ) ^ 2 +
      a ‖x‖ / (‖x‖ : ℂ))
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [fderiv_radialField3_coord hx ha i i, hdiag i]; ring
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
  rw [hsum, sum_fin3_ofReal_sq]
  field_simp [hn0]; ring

private theorem dirDerivVec3_radialField3 {a h : ℝ → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) (hh : DifferentiableAt ℝ h ‖x‖) :
    dirDerivVec3 (radialField3 a) (radialField3 h) x = (a ‖x‖ * deriv h ‖x‖) • unitRad3 x := by
  have hn0 : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  ext j
  rw [dirDerivVec3_def]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, unitRad3]
  have hterm (i : Fin 3) : radialField3 a x i * (fderiv ℝ (radialField3 h) x (stdBasis3 i)) j =
      (a ‖x‖ * (deriv h ‖x‖ * (‖x‖ : ℂ) - h ‖x‖) * (x j : ℂ) / (‖x‖ : ℂ) ^ 4) * (x i : ℂ) ^ 2 +
        (a ‖x‖ * h ‖x‖ / (‖x‖ : ℂ) ^ 2) * (x i : ℂ) * (((stdBasis3 i) j : ℝ) : ℂ) := by
    rw [fderiv_radialField3_coord hx hh i j]
    simp only [radialField3_def, PiLp.smul_apply, smul_eq_mul]
    field_simp [hn0]
  have hsum_delta : (∑ i : Fin 3, (x i : ℂ) * (((stdBasis3 i) j : ℝ) : ℂ)) = (x j : ℂ) := by
    rw [Fin.sum_univ_three]
    fin_cases j <;> simp [stdBasis3_def]
  have hsum : (∑ i : Fin 3, radialField3 a x i * (fderiv ℝ (radialField3 h) x (stdBasis3 i)) j) =
      (a ‖x‖ * (deriv h ‖x‖ * (‖x‖ : ℂ) - h ‖x‖) * (x j : ℂ) / (‖x‖ : ℂ) ^ 4) *
        (∑ i : Fin 3, (x i : ℂ) ^ 2) +
      (a ‖x‖ * h ‖x‖ / (‖x‖ : ℂ) ^ 2) *
        (∑ i : Fin 3, (x i : ℂ) * (((stdBasis3 i) j : ℝ) : ℂ)) := by
    trans ∑ i : Fin 3,
      ((a ‖x‖ * (deriv h ‖x‖ * (‖x‖ : ℂ) - h ‖x‖) * (x j : ℂ) / (‖x‖ : ℂ) ^ 4) * (x i : ℂ) ^ 2 +
        (a ‖x‖ * h ‖x‖ / (‖x‖ : ℂ) ^ 2) * ((x i : ℂ) * (((stdBasis3 i) j : ℝ) : ℂ)))
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [hterm i]; ring
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum, sum_fin3_ofReal_sq, hsum_delta]
  field_simp [hn0]; ring

namespace SolarBackground

variable (B : SolarBackground)

/-- Exact 3D PDE-to-modal-ODE reduction for radial modes: for any $C^2$ radial displacement
profile $a$ at $\mathbf{x} \ne \mathbf{0}$, applying the 3D time-harmonic Galbrun operator to
$a(\|\mathbf{x}\|) \frac{\mathbf{x}}{\|\mathbf{x}\|}$ yields
$\gamma(\|\mathbf{x}\|) p_0(\|\mathbf{x}\|) (\mathfrak{L}_0 a)(\|\mathbf{x}\|)
\frac{\mathbf{x}}{\|\mathbf{x}\|}$. -/
theorem galbrunOp_radial_eq_Lorigin_zero (ω : ℝ) {a : ℝ → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) (ha : ContDiffAt ℝ 2 a ‖x‖) :
    B.galbrunOp ω (radialField3 a) x =
      (((B.gamma ‖x‖ * B.p0 ‖x‖ : ℝ) : ℂ) * B.Lorigin ω 0 a ‖x‖) •
        ((1 / (‖x‖ : ℂ)) • WithLp.toLp 2 (fun i : Fin 3 ↦ (x i : ℂ))) := by
  set r : ℝ := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hr0 : 0 ≤ r := le_of_lt hr
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  have ha_diff : DifferentiableAt ℝ a r := ha.differentiableAt (by norm_num)
  have ha'_diff : DifferentiableAt ℝ (deriv a) r :=
    (ha.derivWithin (by norm_num)).differentiableAt one_ne_zero
  have ha_ev_r : ∀ᶠ s in nhds r, DifferentiableAt ℝ a s :=
    ((ha.of_le (by norm_num)).eventually (by norm_num)).mono fun _ hs ↦
      hs.differentiableAt one_ne_zero
  have ha_ev_x : ∀ᶠ y in nhds x, DifferentiableAt ℝ a ‖y‖ :=
    continuous_norm.continuousAt.eventually ha_ev_r
  have hne_ev : ∀ᶠ y in nhds x, y ≠ 0 := isOpen_ne.mem_nhds hx
  set D : ℝ → ℂ := fun s ↦ deriv a s + (2 / (s : ℂ)) * a s
  have hdiv_ev : (fun y ↦ ((B.gamma ‖y‖ * B.p0 ‖y‖ : ℝ) : ℂ) * div3 (radialField3 a) y) =ᶠ[nhds x]
      fun y ↦ ((B.gamma ‖y‖ * B.p0 ‖y‖ : ℝ) : ℂ) * D ‖y‖ := by
    filter_upwards [hne_ev, ha_ev_x] with y hy hay
    rw [div3_radialField3 hy hay]
  have hgp_d : HasDerivAt (fun s : ℝ ↦ ((B.gamma s * B.p0 s : ℝ) : ℂ))
      ((deriv (fun s ↦ B.gamma s * B.p0 s) r : ℝ) : ℂ) r :=
    ((B.differentiableAt_gamma hr).mul (B.differentiableAt_p0 hr)).hasDerivAt.ofReal_comp
  have hD_d : HasDerivAt D
      (deriv (deriv a) r + (-(2 : ℂ) / (r : ℂ) ^ 2) * a r + (2 / (r : ℂ)) * deriv a r) r := by
    have hd_id : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
    have hinv_d : HasDerivAt (fun s : ℝ ↦ (2 : ℂ) / (s : ℂ)) (-(2 : ℂ) / (r : ℂ) ^ 2) r := by
      simpa [Pi.div_def, neg_div] using (hasDerivAt_const r (2 : ℂ)).div hd_id hr_ne
    exact (ha'_diff.hasDerivAt.add (hinv_d.mul ha_diff.hasDerivAt)).congr_deriv (by ring)
  have hGD_d : HasDerivAt (fun s : ℝ ↦ ((B.gamma s * B.p0 s : ℝ) : ℂ) * D s) _ r :=
    hgp_d.mul hD_d
  have hterm2 : grad3 (fun y ↦ ((B.gamma ‖y‖ * B.p0 ‖y‖ : ℝ) : ℂ) * div3 (radialField3 a) y) x =
      (deriv (fun s ↦ ((B.gamma s * B.p0 s : ℝ) : ℂ) * D s) r) • unitRad3 x := by
    rw [grad3_congr_nhds hdiv_ev]
    exact grad3_radial_scalar hx hGD_d.differentiableAt
  have hp0_c : ContDiffAt ℝ 3 B.p0 r := B.contDiff_p0.contDiffAt (Ici_mem_nhds hr)
  have hp0_ev_x : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun s ↦ (B.p0 s : ℂ)) ‖y‖ := by
    refine continuous_norm.continuousAt.eventually ?_
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact (B.differentiableAt_p0 hs).hasDerivAt.ofReal_comp.differentiableAt
  have hp0_d : HasDerivAt (fun s : ℝ ↦ (B.p0 s : ℂ)) ((deriv B.p0 r : ℝ) : ℂ) r :=
    (B.differentiableAt_p0 hr).hasDerivAt.ofReal_comp
  have hp0'_d : HasDerivAt (fun s : ℝ ↦ ((deriv B.p0 s : ℝ) : ℂ))
      ((deriv (deriv B.p0) r : ℝ) : ℂ) r :=
    ((hp0_c.derivWithin (by norm_num)).differentiableAt one_ne_zero).hasDerivAt.ofReal_comp
  have hterm3 : grad3 (fun y ↦ (B.p0 ‖y‖ : ℂ)) x = ((deriv B.p0 r : ℝ) : ℂ) • unitRad3 x := by
    rw [grad3_radial_scalar hx hp0_d.differentiableAt, hp0_d.deriv]
  have hdir_p0_ev : (fun y ↦ dirDeriv3 (radialField3 a) (fun z ↦ (B.p0 ‖z‖ : ℂ)) y) =ᶠ[nhds x]
      fun y ↦ a ‖y‖ * ((deriv B.p0 ‖y‖ : ℝ) : ℂ) := by
    filter_upwards [hne_ev, hp0_ev_x] with y hy hpy
    rw [dirDeriv3_radialField3_radial hy hpy]
    have hd : deriv (fun s : ℝ ↦ (B.p0 s : ℂ)) ‖y‖ = ((deriv B.p0 ‖y‖ : ℝ) : ℂ) :=
      ((B.differentiableAt_p0 (norm_pos_iff.mpr hy)).hasDerivAt.ofReal_comp).deriv
    rw [hd]
  have hterm4 : grad3 (fun y ↦ dirDeriv3 (radialField3 a) (fun z ↦ (B.p0 ‖z‖ : ℂ)) y) x =
      (deriv a r * ((deriv B.p0 r : ℝ) : ℂ) +
        a r * ((deriv (deriv B.p0) r : ℝ) : ℂ)) • unitRad3 x := by
    rw [grad3_congr_nhds hdir_p0_ev]
    have hap_d : HasDerivAt (fun s : ℝ ↦ a s * ((deriv B.p0 s : ℝ) : ℂ))
        (deriv a r * ((deriv B.p0 r : ℝ) : ℂ) +
          a r * ((deriv (deriv B.p0) r : ℝ) : ℂ)) r := ha_diff.hasDerivAt.mul hp0'_d
    rw [grad3_radial_scalar hx hap_d.differentiableAt, hap_d.deriv]
  have hgrad_p0_ev : grad3 (fun y ↦ (B.p0 ‖y‖ : ℂ)) =ᶠ[nhds x]
      radialField3 (fun s ↦ ((deriv B.p0 s : ℝ) : ℂ)) := by
    filter_upwards [hne_ev] with y hy
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hdy : HasDerivAt (fun s : ℝ ↦ (B.p0 s : ℂ)) ((deriv B.p0 ‖y‖ : ℝ) : ℂ) ‖y‖ :=
      (B.differentiableAt_p0 hypos).hasDerivAt.ofReal_comp
    rw [grad3_radial_scalar hy hdy.differentiableAt, hdy.deriv, radialField3_eq_smul_unitRad3]
  have hterm5 : dirDerivVec3 (radialField3 a) (grad3 (fun y ↦ (B.p0 ‖y‖ : ℂ))) x =
      (a r * ((deriv (deriv B.p0) r : ℝ) : ℂ)) • unitRad3 x := by
    rw [dirDerivVec3_def, hgrad_p0_ev.fderiv_eq, ← dirDerivVec3_def,
      dirDerivVec3_radialField3 hx hp0'_d.differentiableAt, hp0'_d.deriv]
  have hphi_eq : B.gradPhi0 = radialField3 (fun s ↦ (B.phi0Deriv s : ℂ)) := by
    ext y i; simp [B.gradPhi0_def, radialField3_def]
  have hphi_d : HasDerivAt (fun s : ℝ ↦ (B.phi0Deriv s : ℂ)) ((deriv B.phi0Deriv r : ℝ) : ℂ) r :=
    (B.differentiableAt_phi0Deriv hr).hasDerivAt.ofReal_comp
  have hterm6 : dirDerivVec3 (radialField3 a) B.gradPhi0 x =
      (a r * ((deriv B.phi0Deriv r : ℝ) : ℂ)) • unitRad3 x := by
    rw [hphi_eq, dirDerivVec3_radialField3 hx hphi_d.differentiableAt, hphi_d.deriv]
  change B.galbrunOp ω (radialField3 a) x =
    (((B.gamma r * B.p0 r : ℝ) : ℂ) * B.Lorigin ω 0 a r) • unitRad3 x
  rw [B.galbrunOp_def, radialField3_eq_smul_unitRad3 a x, div3_radialField3 hx ha_diff,
    hterm2, hGD_d.deriv, hterm3, hterm4, hterm5, hterm6,
    B.Lorigin_eq_LoriginStd ω 0 hr ha'_diff, B.LoriginStd_def, B.qTilde1_zero, B.qTilde2_zero,
    B.qTilde3_def, B.qHat3_zero, B.qHat3Base_def, B.k0Sq_def]
  simp only [← add_smul, ← sub_smul, smul_smul]
  congr 1
  have hadiab : B.c0 r ^ 2 * B.rho0 r = B.gamma r * B.p0 r := B.adiabatic r hr0
  have hc0_ne : (B.c0 r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (B.c0_pos r hr0))
  have hγ_ne : (B.gamma r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (B.gamma_pos hr0))
  have hp0_ne : (B.p0 r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (B.p0_pos r hr0))
  have hsh_gp : ((deriv (fun s ↦ B.gamma s * B.p0 s) r : ℝ) : ℂ) =
      -(invScaleHeight (fun s ↦ B.gamma s * B.p0 s) r : ℂ) * ((B.gamma r * B.p0 r : ℝ) : ℂ) := by
    rw [invScaleHeight_def]; push_cast; field_simp [hγ_ne, hp0_ne]
  have hsh_p : ((deriv B.p0 r : ℝ) : ℂ) = -(invScaleHeight B.p0 r : ℂ) * (B.p0 r : ℂ) := by
    rw [invScaleHeight_def]; push_cast; field_simp [hp0_ne]
  have hadiab_c : ((B.c0 r : ℂ) ^ 2) * (B.rho0 r : ℂ) = (B.gamma r : ℂ) * (B.p0 r : ℂ) := by
    simpa [Complex.ofReal_mul, Complex.ofReal_pow] using congrArg Complex.ofReal hadiab
  have hxr : ‖x‖ = r := rfl
  rw [hxr]
  dsimp only [D]
  rw [hsh_gp, hsh_p]
  push_cast
  field_simp [hr_ne, hc0_ne, hγ_ne]
  linear_combination
    -(a r * (r : ℂ) ^ 2 *
      ((B.Rsun : ℂ) ^ 2 * B.sigmaSq ω r - ((deriv B.phi0Deriv r : ℝ) : ℂ))) * hadiab_c

end SolarBackground

end Papers.arxiv_2401_17080
