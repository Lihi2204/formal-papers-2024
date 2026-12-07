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
public import Papers.arxiv_2401_17080.BackgroundWitness
public import Papers.arxiv_2401_17080.ModalODE

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Global Modal ODE Fundamental Solutions, Joint ABC Non-Vacuity, and Source Discrepancies

Constructs global $C^2$ fundamental solutions of both the conjugated Schrödinger modal ODE
$\mathcal{L}_\ell u = 0$ and the original modal ODE $\mathfrak{L}_\ell a = 0$ on $(0, \infty)$ with
nonvanishing Wronskian via the Dyson-series propagator, establishes joint intended-domain
non-vacuity of the absorbing boundary condition (ABC) Taylor error estimates on
`canonicalSolarBackground`, and provides compiling genuine-carrier counterexamples for five
printed formula discrepancies in `sections/3.forward.tex` of Ha Pham, Florian Faucher, Damien
Fournier, Hélène Barucq, and Laurent Gizon, *Assembling algorithm for Green's tensors and
absorbing boundary conditions for Galbrun's equation in radial symmetry* (`arXiv:2401.17080v2`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_17080.SolarBackground.continuousOn_potentialV`: Continuity of the modal
  Schrödinger potential $V_\ell$ on $(0, \infty)$ for every `SolarBackground` when $\omega > 0$
  and $\Gamma(\omega, r) > 0$.
- `Papers.arxiv_2401_17080.SolarBackground.conjFundSol1`, `conjFundSol2`,
  `wronskian_conjFundSol_eq_one`, `origFundSol1`, `origFundSol2`, `wronskian_origFundSol_ne_zero`:
  Global $C^2$ fundamental bases of $\mathcal{L}_\ell u = 0$ and $\mathfrak{L}_\ell a = 0$ on
  $(0, \infty)$ with nonvanishing Wronskian, instantiated on `canonicalSolarBackground`.
- `Papers.arxiv_2401_17080.canonicalSolarBackground_abc_joint_nonvacuous`,
  `canonicalSolarBackground_abc_taylor_bounds_instantiated`: Simultaneous verification of all
  hypotheses and error bounds for $\mathcal{Z}_{\mathrm{HFG2}}$, $\mathcal{Z}_{\mathrm{SAIG1}}$,
  $\mathcal{Z}_{\mathrm{SAIG2}}$, and $\mathcal{Z}_{\mathrm{HFG1}}$ at $(\omega, \ell, r) =
  (100, 2, 6)$ on `canonicalSolarBackground`.
- `Papers.arxiv_2401_17080.errata_qHat3_zero_spurious_r_sq`,
  `errata_conjmodalODErhs_sign`, `errata_abc_conjugation_missing_tilde`,
  `errata_sqrt_polar_modulus_missing_half`, `errata_im_sqrtUpper_not_pos_on_pos_real`,
  `errata_im_ksfAtmoSq_formula`: Genuine-carrier counterexamples for the five source
  discrepancies in `sections/3.forward.tex`.

## Source correspondence

- `sections/3.forward.tex`: Equations `coeffq::def` ($\ell = 0$ line), `conjmodalODErhs`,
  `eq:rbc-equivalent:origin-conj`, `sqrt::def`, `signatt::def`, `NLBC::def`, and the local ABC
  Taylor error bounds of Section 3.5.

## Formalization Notes

Documents and constructs genuine-carrier counterexamples for five typographical discrepancies in
`sections/3.forward.tex` of `arXiv:2401.17080v2`:
1. The $\ell = 0$ coefficient line prints $r^2 \hat{q}_3 = \dots$ instead of $\hat{q}_3 = \dots$.
2. Equation `conjmodalODErhs` prints a minus sign on the right-hand side instead of a plus sign.
3. Equation `eq:rbc-equivalent:origin-conj` omits the tilde on the left-hand side
   ($u' = \mathcal{Z}_{\mathrm{abc}} u$ instead of $\tilde{u}' = \mathcal{Z}_{\mathrm{abc}}
   \tilde{u}$).
4. Equation `sqrt::def` omits the exponent $1/2$ on $|z|$ in the polar square-root formulas, and
   the text asserts $\mathrm{Im}\,\sqrt{z} > 0$ on $\mathbb{C} \setminus \{0\}$ rather than on
   $\mathbb{C} \setminus [0, \infty)$.
5. Equation `signatt::def` prints $\mathrm{Im}\,\mathsf{k}_{\mathrm{a}}^2 = 2\mathrm{i}\omega\Gamma$
   instead of $2 R_{\mathrm{S}}^2 \omega \Gamma_{\mathrm{a}}(\omega) / c_{\mathrm{a}}^2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_17080

open scoped Real Topology

/-! ### Global $C^2$ fundamental solutions of `Lconjug` and `Lorigin` on $(0, \infty)$ -/

namespace SolarBackground

variable (B : SolarBackground)

private theorem contDiffAt_div_complex_local {f g : ℝ → ℂ} {r : ℝ}
    (hf : ContDiffAt ℝ 1 f r) (hg : ContDiffAt ℝ 1 g r) (hg0 : g r ≠ 0) :
    ContDiffAt ℝ 1 (fun t ↦ f t / g t) r := by
  have hinv : ContDiffAt ℝ 1 (fun t ↦ (g t)⁻¹) r :=
    ((contDiffAt_inv (𝕜 := ℂ) hg0).restrict_scalars ℝ).comp r hg
  simpa only [div_eq_mul_inv] using hf.mul hinv

private theorem contDiffAt_invScaleHeight_gamma_p0 {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 1 (invScaleHeight (fun t ↦ B.gamma t * B.p0 t)) r := by
  have hgp : ContDiffAt ℝ 2 (fun t ↦ B.gamma t * B.p0 t) r :=
    (B.contDiff_gamma.contDiffAt (Ici_mem_nhds hr)).mul
      ((B.contDiff_p0.of_le (by norm_num)).contDiffAt (Ici_mem_nhds hr))
  have hfun : invScaleHeight (fun t ↦ B.gamma t * B.p0 t) =
      fun t ↦ -(deriv (fun s ↦ B.gamma s * B.p0 s) t) / (B.gamma t * B.p0 t) :=
    funext fun t ↦ invScaleHeight_def (fun s ↦ B.gamma s * B.p0 s) t
  rw [hfun]
  exact (hgp.derivWithin (by norm_num)).neg.div (hgp.of_le (by norm_num))
    (mul_ne_zero (ne_of_gt (B.gamma_pos (le_of_lt hr))) (ne_of_gt (B.p0_pos r (le_of_lt hr))))

private theorem contDiffAt_invScaleHeight_p0_div_gamma {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 1 (fun t ↦ invScaleHeight B.p0 t / B.gamma t) r := by
  have hp3 : ContDiffAt ℝ 3 B.p0 r := B.contDiff_p0.contDiffAt (Ici_mem_nhds hr)
  have hsh : ContDiffAt ℝ 2 (invScaleHeight B.p0) r := by
    have hfun : invScaleHeight B.p0 = fun t ↦ -(deriv B.p0 t) / B.p0 t :=
      funext fun t ↦ invScaleHeight_def B.p0 t
    rw [hfun]
    exact (hp3.derivWithin (by norm_num)).neg.div (hp3.of_le (by norm_num))
      (ne_of_gt (B.p0_pos r (le_of_lt hr)))
  exact (hsh.of_le (by norm_num)).div
    ((B.contDiff_gamma.contDiffAt (Ici_mem_nhds hr)).of_le (by norm_num))
    (ne_of_gt (B.gamma_pos (le_of_lt hr)))

private theorem contDiffAt_etaCoeff {r : ℝ} (hr : 0 < r) : ContDiffAt ℝ 1 B.etaCoeff r := by
  have hfun : B.etaCoeff = fun t ↦
      2 * (invScaleHeight B.p0 t / B.gamma t) -
        invScaleHeight (fun s ↦ B.gamma s * B.p0 s) t :=
    funext fun t ↦ B.etaCoeff_def t
  rw [hfun]
  exact (contDiffAt_const.mul (B.contDiffAt_invScaleHeight_p0_div_gamma hr)).sub
    (B.contDiffAt_invScaleHeight_gamma_p0 hr)

private theorem contDiffOn_phi0Deriv_local : ContDiffOn ℝ 2 B.phi0Deriv (Set.Ioi 0) := by
  have hdiff : DifferentiableOn ℝ B.phi0Deriv (Set.Ioi 0) :=
    fun _ ht ↦ (B.differentiableAt_phi0Deriv ht).differentiableWithinAt
  have hρ : ContDiffOn ℝ 2 B.rho0 (Set.Ioi 0) := B.contDiff_rho0.mono Set.Ioi_subset_Ici_self
  have hinv : ContDiffOn ℝ 2 (fun t : ℝ ↦ (2 : ℝ) / t) (Set.Ioi 0) :=
    contDiffOn_const.div contDiffOn_id fun _ ht ↦ ne_of_gt ht
  have hd_eq : Set.EqOn (deriv B.phi0Deriv)
      (fun t ↦ 4 * Real.pi * B.G * B.Rsun ^ 2 * B.rho0 t - (2 / t) * B.phi0Deriv t)
      (Set.Ioi 0) := fun _ ht ↦ B.deriv_phi0Deriv ht
  have h1 : ContDiffOn ℝ 1 B.phi0Deriv (Set.Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨hdiff, by simp, ((contDiffOn_const.mul (hρ.of_le (by norm_num))).sub
      ((hinv.of_le (by norm_num)).mul (contDiffOn_zero.mpr hdiff.continuousOn))).congr hd_eq⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨hdiff, by simp, ((contDiffOn_const.mul (hρ.of_le (by norm_num))).sub
    ((hinv.of_le (by norm_num)).mul h1)).congr hd_eq⟩

private theorem contDiffAt_Ehe_local {r : ℝ} (hr : 0 < r) : ContDiffAt ℝ 2 B.Ehe r := by
  have hp3 : ContDiffAt ℝ 3 B.p0 r := B.contDiff_p0.contDiffAt (Ici_mem_nhds hr)
  have hsh_p0 : ContDiffAt ℝ 2 (invScaleHeight B.p0) r := by
    have hsh : invScaleHeight B.p0 = fun t ↦ -(deriv B.p0 t) / B.p0 t :=
      funext fun t ↦ invScaleHeight_def B.p0 t
    rw [hsh]
    exact (hp3.derivWithin (by norm_num)).neg.div (hp3.of_le (by norm_num))
      (ne_of_gt (B.p0_pos r (le_of_lt hr)))
  have hfun : B.Ehe = fun t ↦ B.phi0Deriv t / B.c0 t ^ 2 - invScaleHeight B.p0 t / B.gamma t := by
    ext t; rw [B.Ehe_def, hydrostaticDeviation_def, B.phi0Deriv_def]
  rw [hfun]
  exact ((B.contDiffOn_phi0Deriv_local.contDiffAt (Ioi_mem_nhds hr)).div
      (B.contDiffOn_c0_sq.contDiffAt (Ici_mem_nhds hr))
      (pow_ne_zero 2 (ne_of_gt (B.c0_pos r (le_of_lt hr))))).sub
    (hsh_p0.div (B.contDiff_gamma.contDiffAt (Ici_mem_nhds hr))
      (ne_of_gt (B.gamma_pos (le_of_lt hr))))

private theorem contDiffAt_kBuoyancySq {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 1 B.kBuoyancySq r := by
  have hev : B.kBuoyancySq =ᶠ[nhds r] fun t ↦
      deriv B.phi0Deriv t / B.c0 t ^ 2 -
        deriv (fun s ↦ invScaleHeight B.p0 s / B.gamma s) t +
        (invScaleHeight B.p0 t / B.gamma t) *
          (invScaleHeight (fun s ↦ B.gamma s * B.p0 s) t -
            invScaleHeight B.p0 t / B.gamma t) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact B.kBuoyancySq_eq ht
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hphi2 : ContDiffAt ℝ 2 B.phi0Deriv r :=
    B.contDiffOn_phi0Deriv_local.contDiffAt (Ioi_mem_nhds hr)
  have hc0sq : ContDiffAt ℝ 1 (fun t ↦ B.c0 t ^ 2) r :=
    (B.contDiffOn_c0_sq.contDiffAt (Ici_mem_nhds hr)).of_le (by norm_num)
  have hsh_p0_γ : ContDiffAt ℝ 2 (fun t ↦ invScaleHeight B.p0 t / B.gamma t) r := by
    have hp3 : ContDiffAt ℝ 3 B.p0 r := B.contDiff_p0.contDiffAt (Ici_mem_nhds hr)
    have hsh : ContDiffAt ℝ 2 (invScaleHeight B.p0) r := by
      have hfun : invScaleHeight B.p0 = fun t ↦ -(deriv B.p0 t) / B.p0 t :=
        funext fun t ↦ invScaleHeight_def B.p0 t
      rw [hfun]
      exact (hp3.derivWithin (by norm_num)).neg.div (hp3.of_le (by norm_num))
        (ne_of_gt (B.p0_pos r (le_of_lt hr)))
    exact hsh.div (B.contDiff_gamma.contDiffAt (Ici_mem_nhds hr))
      (ne_of_gt (B.gamma_pos (le_of_lt hr)))
  have h1 : ContDiffAt ℝ 1 (fun t ↦ deriv B.phi0Deriv t / B.c0 t ^ 2) r :=
    (hphi2.derivWithin (m := 1) (by norm_num)).div hc0sq
      (pow_ne_zero 2 (ne_of_gt (B.c0_pos r (le_of_lt hr))))
  have h2 : ContDiffAt ℝ 1 (deriv (fun s ↦ invScaleHeight B.p0 s / B.gamma s)) r :=
    hsh_p0_γ.derivWithin (m := 1) (by norm_num)
  have h3 : ContDiffAt ℝ 1 (fun t ↦ (invScaleHeight B.p0 t / B.gamma t) *
      (invScaleHeight (fun s ↦ B.gamma s * B.p0 s) t - invScaleHeight B.p0 t / B.gamma t)) r :=
    (hsh_p0_γ.of_le (by norm_num)).mul
      ((B.contDiffAt_invScaleHeight_gamma_p0 hr).sub (hsh_p0_γ.of_le (by norm_num)))
  exact (h1.sub h2).add h3

private theorem contDiffAt_frakT (ω : ℝ) (ℓ : ℕ) {r : ℝ} (hr : 0 < r)
    (hF0 : B.F0 ω r ≠ 0) (hFell : B.Fell ω ℓ r ≠ 0) :
    ContDiffAt ℝ 1 (B.frakT ω ℓ) r := by
  have hF0c := B.contDiffAt_F0 ω hr
  have hfun : B.frakT ω ℓ = fun t ↦ deriv (B.F0 ω) t / (B.Fell ω ℓ t * B.F0 ω t) :=
    funext fun t ↦ B.frakT_def ω ℓ t
  rw [hfun]
  exact contDiffAt_div_complex_local (hF0c.derivWithin (by norm_num))
    (((B.contDiffAt_Fell ω ℓ hr).of_le (by norm_num)).mul (hF0c.of_le (by norm_num)))
    (mul_ne_zero hFell hF0)

private theorem continuousAt_potentialV0 (ω : ℝ) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (B.potentialV0 ω) r := by
  have hr0 : 0 ≤ r := le_of_lt hr
  have hσ : ContinuousAt (B.sigmaSq ω) r := by
    have hfun : B.sigmaSq ω = fun t ↦
        ((ω ^ 2 : ℝ) : ℂ) + 2 * Complex.I * (ω : ℂ) * (B.Gamma ω t : ℂ) :=
      funext fun t ↦ B.sigmaSq_def ω t
    rw [hfun]
    exact continuousAt_const.add (continuousAt_const.mul
      (Complex.continuous_ofReal.continuousAt.comp
        ((B.contDiff_Gamma ω).continuousOn.continuousAt (Ici_mem_nhds hr))))
  have hcut : ContinuousAt B.cutoffFreqSq r := by
    have hfun : B.cutoffFreqSq = fun t : ℝ ↦
        (B.c0 t ^ 2 / B.Rsun ^ 2) *
          (invScaleHeight (fun s ↦ B.gamma s * B.p0 s) t ^ 2 / 4 -
            deriv (invScaleHeight (fun s ↦ B.gamma s * B.p0 s)) t / 2 +
            deriv B.phi0Deriv t / B.c0 t ^ 2 -
            B.etaCoeff t / t + 2 / t ^ 2) :=
      funext fun t ↦ B.cutoffFreqSq_def t
    rw [hfun]
    have hsh1 := B.contDiffAt_invScaleHeight_gamma_p0 hr
    have hphi2 : ContDiffAt ℝ 2 B.phi0Deriv r :=
      B.contDiffOn_phi0Deriv_local.contDiffAt (Ioi_mem_nhds hr)
    have hc0sq : ContinuousAt (fun t ↦ B.c0 t ^ 2) r :=
      B.contDiffOn_c0_sq.continuousOn.continuousAt (Ici_mem_nhds hr)
    have hrne : r ≠ 0 := ne_of_gt hr
    have ht1 : ContinuousAt (fun t ↦ invScaleHeight (fun s ↦ B.gamma s * B.p0 s) t ^ 2 / 4) r :=
      (hsh1.continuousAt.pow 2).div_const 4
    have ht2 : ContinuousAt (fun t ↦ deriv (invScaleHeight (fun s ↦ B.gamma s * B.p0 s)) t / 2)
        r := ((hsh1.derivWithin (m := 0) le_rfl).continuousAt).div_const 2
    have ht3 : ContinuousAt (fun t ↦ deriv B.phi0Deriv t / B.c0 t ^ 2) r :=
      ((hphi2.derivWithin (m := 1) (by norm_num)).continuousAt).div hc0sq
        (pow_ne_zero 2 (ne_of_gt (B.c0_pos r hr0)))
    have ht4 : ContinuousAt (fun t : ℝ ↦ B.etaCoeff t / t) r :=
      (B.contDiffAt_etaCoeff hr).continuousAt.div continuousAt_id hrne
    have ht5 : ContinuousAt (fun t : ℝ ↦ (2 : ℝ) / t ^ 2) r :=
      continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hrne)
    exact (hc0sq.div_const _).mul ((((ht1.sub ht2).add ht3).sub ht4).add ht5)
  have hc0sqC : ContinuousAt (fun t ↦ ((B.c0 t ^ 2 : ℝ) : ℂ)) r :=
    Complex.continuous_ofReal.continuousAt.comp
      (B.contDiffOn_c0_sq.continuousOn.continuousAt (Ici_mem_nhds hr))
  have hfun : B.potentialV0 ω = fun t ↦
      -((B.sigmaSq ω t - (B.cutoffFreqSq t : ℂ)) * ((B.Rsun ^ 2 : ℝ) : ℂ)) /
        ((B.c0 t ^ 2 : ℝ) : ℂ) :=
    funext fun t ↦ B.potentialV0_def ω t
  rw [hfun]
  have hnum : ContinuousAt (fun t ↦
      -((B.sigmaSq ω t - (B.cutoffFreqSq t : ℂ)) * ((B.Rsun ^ 2 : ℝ) : ℂ))) r :=
    ((hσ.sub (Complex.continuous_ofReal.continuousAt.comp hcut)).mul continuousAt_const).neg
  exact hnum.div hc0sqC
    (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (ne_of_gt (B.c0_pos r hr0))))

private theorem continuousAt_horizWavenumberSq (ω : ℝ) (ℓ : ℕ) {r : ℝ} (hr : 0 < r)
    (hF0 : B.F0 ω r ≠ 0) (hFell : B.Fell ω ℓ r ≠ 0) :
    ContinuousAt (B.horizWavenumberSq ω ℓ) r := by
  have hid : ContDiffAt ℝ 1 (fun t : ℝ ↦ (t : ℂ)) r := Complex.ofRealCLM.contDiff.contDiffAt
  have hF0_1 : ContDiffAt ℝ 1 (B.F0 ω) r := (B.contDiffAt_F0 ω hr).of_le (by norm_num)
  have hEhe_1 : ContDiffAt ℝ 1 (fun t ↦ (B.Ehe t : ℂ)) r :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp r ((B.contDiffAt_Ehe_local hr).of_le (by norm_num))
  have hkB_1 : ContDiffAt ℝ 1 (fun t ↦ (B.kBuoyancySq t : ℂ)) r :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp r (B.contDiffAt_kBuoyancySq hr)
  have heta_1 : ContDiffAt ℝ 1 (fun t ↦ (B.etaCoeff t : ℂ)) r :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp r (B.contDiffAt_etaCoeff hr)
  have hT_1 : ContDiffAt ℝ 1 (B.frakT ω ℓ) r := B.contDiffAt_frakT ω ℓ hr hF0 hFell
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  have hfun : B.horizWavenumberSq ω ℓ = fun t : ℝ ↦
      (((ℓ * (ℓ + 1) : ℕ) : ℂ) / (t : ℂ) ^ 2) *
        (1 + ((t : ℂ) * (B.Ehe t : ℂ) - (t : ℂ) ^ 2 * (B.kBuoyancySq t : ℂ)) / B.F0 ω t -
          (t : ℂ) ^ 2 * (B.etaCoeff t : ℂ) * B.frakT ω ℓ t / 2 +
          (t : ℂ) * B.frakT ω ℓ t -
          (t : ℂ) ^ 2 * deriv (B.frakT ω ℓ) t / 2 +
          ((ℓ * (ℓ + 1) : ℕ) : ℂ) * ((t : ℂ) * B.frakT ω ℓ t) ^ 2 / 4) :=
    funext fun t ↦ B.horizWavenumberSq_def ω ℓ t
  rw [hfun]
  have hpref : ContinuousAt (fun t : ℝ ↦ (((ℓ * (ℓ + 1) : ℕ) : ℂ) / (t : ℂ) ^ 2)) r :=
    (contDiffAt_div_complex_local contDiffAt_const (hid.pow 2) (pow_ne_zero 2 hrne)).continuousAt
  have hterm1 : ContinuousAt (fun t : ℝ ↦
      1 + ((t : ℂ) * (B.Ehe t : ℂ) - (t : ℂ) ^ 2 * (B.kBuoyancySq t : ℂ)) / B.F0 ω t) r :=
    (contDiffAt_const.add (contDiffAt_div_complex_local
      ((hid.mul hEhe_1).sub ((hid.pow 2).mul hkB_1)) hF0_1 hF0)).continuousAt
  have hterm2 : ContinuousAt (fun t : ℝ ↦
      (t : ℂ) ^ 2 * (B.etaCoeff t : ℂ) * B.frakT ω ℓ t / 2) r :=
    ((((hid.pow 2).mul heta_1).mul hT_1).div_const 2).continuousAt
  have hterm3 : ContinuousAt (fun t : ℝ ↦ (t : ℂ) * B.frakT ω ℓ t) r :=
    (hid.mul hT_1).continuousAt
  have hterm4 : ContinuousAt (fun t : ℝ ↦ (t : ℂ) ^ 2 * deriv (B.frakT ω ℓ) t / 2) r :=
    (((hid.pow 2).continuousAt.mul (hT_1.derivWithin (m := 0) le_rfl).continuousAt).div_const 2)
  have hterm5 : ContinuousAt (fun t : ℝ ↦
      ((ℓ * (ℓ + 1) : ℕ) : ℂ) * ((t : ℂ) * B.frakT ω ℓ t) ^ 2 / 4) r :=
    ((contDiffAt_const.mul ((hid.mul hT_1).pow 2)).div_const 4).continuousAt
  exact hpref.mul (((((hterm1.sub hterm2).add hterm3).sub hterm4).add hterm5))

/-- Continuity of the modal Schrödinger potential $V_\ell(r)$ on $(0, \infty)$ whenever
$\omega > 0$ and $\Gamma(\omega, r) > 0$. -/
theorem continuousOn_potentialV (ω : ℝ) (ℓ : ℕ) (hω : 0 < ω) (hΓ : ∀ r > 0, 0 < B.Gamma ω r) :
    ContinuousOn (B.potentialV ω ℓ) (Set.Ioi 0) := by
  intro r hr
  have hV0 : ContinuousAt (B.potentialV0 ω) r := B.continuousAt_potentialV0 ω hr
  by_cases hℓ : ℓ = 0
  · subst hℓ
    have hfun : B.potentialV ω 0 = B.potentialV0 ω := funext fun t ↦ B.potentialV_zero ω t
    rw [hfun]
    exact hV0.continuousWithinAt
  · have hℓp : 0 < ℓ := Nat.pos_of_ne_zero hℓ
    have hfun : B.potentialV ω ℓ = fun t ↦ B.potentialV0 ω t + B.horizWavenumberSq ω ℓ t :=
      funext fun t ↦ B.potentialV_of_pos ω hℓp t
    rw [hfun]
    exact (hV0.add (B.continuousAt_horizWavenumberSq ω ℓ hr
      (B.F0_ne_zero_of_pos hω hr (hΓ r hr))
      (B.Fell_ne_zero_of_pos (ℓ := ℓ) hω hr (hΓ r hr)))).continuousWithinAt

private def mulLeftRealCLM (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ z).restrictScalars ℝ

private theorem mulLeftRealCLM_apply (z w : ℂ) : mulLeftRealCLM z w = z * w := rfl

private theorem continuous_mulLeftRealCLM : Continuous mulLeftRealCLM := by
  refine Metric.continuous_iff.mpr fun z ε hε ↦ ⟨ε, hε, fun z' hz' ↦ ?_⟩
  rw [dist_eq_norm] at hz' ⊢
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_) hz'
  change ‖z' * w - z * w‖ ≤ ‖z' - z‖ * ‖w‖
  rw [← sub_mul, norm_mul]

private def schrodingerLogOp (ω : ℝ) (ℓ : ℕ) (t : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  ContinuousLinearMap.prodL ℝ
    ((mulLeftRealCLM (Real.exp t : ℂ)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ),
     (mulLeftRealCLM ((Real.exp t : ℂ) * B.potentialV ω ℓ (Real.exp t))).comp
       (ContinuousLinearMap.fst ℝ ℂ ℂ))

private theorem schrodingerLogOp_apply (ω : ℝ) (ℓ : ℕ) (t : ℝ) (p : ℂ × ℂ) :
    B.schrodingerLogOp ω ℓ t p =
      ((Real.exp t : ℂ) * p.2, (Real.exp t : ℂ) * B.potentialV ω ℓ (Real.exp t) * p.1) := rfl

private theorem continuous_schrodingerLogOp (ω : ℝ) (ℓ : ℕ) (hω : 0 < ω)
    (hΓ : ∀ r > 0, 0 < B.Gamma ω r) : Continuous (B.schrodingerLogOp ω ℓ) := by
  have hexp : Continuous fun t : ℝ ↦ (Real.exp t : ℂ) :=
    Complex.continuous_ofReal.comp Real.continuous_exp
  have hV : Continuous fun t : ℝ ↦ B.potentialV ω ℓ (Real.exp t) :=
    (B.continuousOn_potentialV ω ℓ hω hΓ).comp_continuous Real.continuous_exp Real.exp_pos
  have h1 : Continuous fun t : ℝ ↦
      (mulLeftRealCLM (Real.exp t : ℂ)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ) :=
    (continuous_mulLeftRealCLM.comp hexp).clm_comp_const _
  have h2 : Continuous fun t : ℝ ↦
      (mulLeftRealCLM ((Real.exp t : ℂ) * B.potentialV ω ℓ (Real.exp t))).comp
        (ContinuousLinearMap.fst ℝ ℂ ℂ) :=
    (continuous_mulLeftRealCLM.comp (hexp.mul hV)).clm_comp_const _
  exact (ContinuousLinearMap.prodL ℝ).continuous.comp (h1.prodMk h2)

private def conjPropagator (ω : ℝ) (ℓ : ℕ) (x : ℂ × ℂ) (r : ℝ) : ℂ :=
  (TauCeti.dysonSeriesLeft (B.schrodingerLogOp ω ℓ) (Real.log r) x).1

private theorem hasDerivAt_conjPropagator (ω : ℝ) (ℓ : ℕ) (x : ℂ × ℂ) {r : ℝ} (hr : 0 < r)
    (hM : Continuous (B.schrodingerLogOp ω ℓ)) :
    HasDerivAt (B.conjPropagator ω ℓ x)
      (TauCeti.dysonSeriesLeft (B.schrodingerLogOp ω ℓ) (Real.log r) x).2 r := by
  have hlog : HasDerivAt Real.log r⁻¹ r := Real.hasDerivAt_log (ne_of_gt hr)
  have hdys := (TauCeti.hasDerivAt_dysonSeriesLeft hM (Real.log r)).clm_apply (hasDerivAt_const _ x)
  have hcomp := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r (hdys.scomp r hlog)
  refine hcomp.congr_deriv ?_
  simp only [ContinuousLinearMap.coe_fst', map_zero, add_zero, Prod.smul_fst, Complex.real_smul]
  have hmul : ((B.schrodingerLogOp ω ℓ (Real.log r) *
        TauCeti.dysonSeriesLeft (B.schrodingerLogOp ω ℓ) (Real.log r)) x).1 =
      (r : ℂ) * (TauCeti.dysonSeriesLeft (B.schrodingerLogOp ω ℓ) (Real.log r) x).2 := by
    change (B.schrodingerLogOp ω ℓ (Real.log r)
      (TauCeti.dysonSeriesLeft (B.schrodingerLogOp ω ℓ) (Real.log r) x)).1 = _
    rw [schrodingerLogOp_apply, Real.exp_log hr]
  rw [hmul]
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  push_cast; field_simp [hr0]

private theorem deriv_conjPropagator_eventuallyEq (ω : ℝ) (ℓ : ℕ) (x : ℂ × ℂ) {r : ℝ} (hr : 0 < r)
    (hM : Continuous (B.schrodingerLogOp ω ℓ)) :
    deriv (B.conjPropagator ω ℓ x) =ᶠ[nhds r]
      fun t ↦ (TauCeti.dysonSeriesLeft (B.schrodingerLogOp ω ℓ) (Real.log t) x).2 := by
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact (B.hasDerivAt_conjPropagator ω ℓ x ht hM).deriv

private theorem hasDerivAt_deriv_conjPropagator (ω : ℝ) (ℓ : ℕ) (x : ℂ × ℂ) {r : ℝ} (hr : 0 < r)
    (hM : Continuous (B.schrodingerLogOp ω ℓ)) :
    HasDerivAt (deriv (B.conjPropagator ω ℓ x))
      (B.potentialV ω ℓ r * B.conjPropagator ω ℓ x r) r := by
  have hlog : HasDerivAt Real.log r⁻¹ r := Real.hasDerivAt_log (ne_of_gt hr)
  have hdys := (TauCeti.hasDerivAt_dysonSeriesLeft hM (Real.log r)).clm_apply (hasDerivAt_const _ x)
  have hcomp := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r (hdys.scomp r hlog)
  refine (hcomp.congr_of_eventuallyEq (B.deriv_conjPropagator_eventuallyEq ω ℓ x hr hM)).congr_deriv
    ?_
  simp only [ContinuousLinearMap.coe_snd', map_zero, add_zero, Prod.smul_snd, Complex.real_smul,
    conjPropagator]
  have hmul : ((B.schrodingerLogOp ω ℓ (Real.log r) *
        TauCeti.dysonSeriesLeft (B.schrodingerLogOp ω ℓ) (Real.log r)) x).2 =
      (r : ℂ) * B.potentialV ω ℓ r *
        (TauCeti.dysonSeriesLeft (B.schrodingerLogOp ω ℓ) (Real.log r) x).1 := by
    change (B.schrodingerLogOp ω ℓ (Real.log r)
      (TauCeti.dysonSeriesLeft (B.schrodingerLogOp ω ℓ) (Real.log r) x)).2 = _
    rw [schrodingerLogOp_apply, Real.exp_log hr]
  rw [hmul]
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  push_cast; field_simp [hr0]

private theorem contDiffOn_conjPropagator (ω : ℝ) (ℓ : ℕ) (x : ℂ × ℂ) (hω : 0 < ω)
    (hΓ : ∀ r > 0, 0 < B.Gamma ω r) :
    ContDiffOn ℝ 2 (B.conjPropagator ω ℓ x) (Set.Ioi 0) := by
  have hM := B.continuous_schrodingerLogOp ω ℓ hω hΓ
  have hV := B.continuousOn_potentialV ω ℓ hω hΓ
  have hd0 : DifferentiableOn ℝ (B.conjPropagator ω ℓ x) (Set.Ioi 0) :=
    fun _ ht ↦ (B.hasDerivAt_conjPropagator ω ℓ x ht hM).differentiableAt.differentiableWithinAt
  have hd1 : DifferentiableOn ℝ (deriv (B.conjPropagator ω ℓ x)) (Set.Ioi 0) :=
    fun _ ht ↦
      (B.hasDerivAt_deriv_conjPropagator ω ℓ x ht hM).differentiableAt.differentiableWithinAt
  have h1 : ContDiffOn ℝ 1 (deriv (B.conjPropagator ω ℓ x)) (Set.Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨hd1, by simp, ?_⟩
    have heq : Set.EqOn (deriv (deriv (B.conjPropagator ω ℓ x)))
        (fun t ↦ B.potentialV ω ℓ t * B.conjPropagator ω ℓ x t) (Set.Ioi 0) :=
      fun _ ht ↦ (B.hasDerivAt_deriv_conjPropagator ω ℓ x ht hM).deriv
    exact (contDiffOn_zero.mpr (hV.mul hd0.continuousOn)).congr heq
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨hd0, by simp, h1⟩

private theorem Lconjug_conjPropagator_eq_zero (ω : ℝ) (ℓ : ℕ) (x : ℂ × ℂ) {r : ℝ} (hr : 0 < r)
    (hM : Continuous (B.schrodingerLogOp ω ℓ)) :
    B.Lconjug ω ℓ (B.conjPropagator ω ℓ x) r = 0 := by
  rw [B.Lconjug_def, (B.hasDerivAt_deriv_conjPropagator ω ℓ x hr hM).deriv]
  ring

/-- First canonical fundamental solution $u_1(r)$ of $\mathcal{L}_\ell u = 0$ on $(0, \infty)$ with
$u_1(1) = 1$ and $u_1'(1) = 0$, constructed via the Dyson-series propagator in log-radius. -/
def conjFundSol1 (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  B.conjPropagator ω ℓ (1, 0) r

private theorem conjFundSol1_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.conjFundSol1 ω ℓ r = B.conjPropagator ω ℓ (1, 0) r := rfl

/-- Second canonical fundamental solution $u_2(r)$ of $\mathcal{L}_\ell u = 0$ on $(0, \infty)$ with
$u_2(1) = 0$ and $u_2'(1) = 1$, constructed via the Dyson-series propagator in log-radius. -/
def conjFundSol2 (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  B.conjPropagator ω ℓ (0, 1) r

private theorem conjFundSol2_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.conjFundSol2 ω ℓ r = B.conjPropagator ω ℓ (0, 1) r := rfl

/-- Initial value $u_1(1) = 1$ of `conjFundSol1`. -/
@[simp] theorem conjFundSol1_one (ω : ℝ) (ℓ : ℕ) : B.conjFundSol1 ω ℓ 1 = 1 := by
  simp [conjFundSol1_def, conjPropagator, Real.log_one, TauCeti.dysonSeriesLeft_zero]

/-- Initial derivative $u_1'(1) = 0$ of `conjFundSol1`. -/
theorem deriv_conjFundSol1_one (ω : ℝ) (ℓ : ℕ) (hω : 0 < ω)
    (hΓ : ∀ t > 0, 0 < B.Gamma ω t) : deriv (B.conjFundSol1 ω ℓ) 1 = 0 := by
  have hd := (B.hasDerivAt_conjPropagator ω ℓ (1, 0) zero_lt_one
    (B.continuous_schrodingerLogOp ω ℓ hω hΓ)).deriv
  have hfun : B.conjFundSol1 ω ℓ = B.conjPropagator ω ℓ (1, 0) :=
    funext fun t ↦ B.conjFundSol1_def ω ℓ t
  rw [hfun]
  simpa [Real.log_one, TauCeti.dysonSeriesLeft_zero] using hd

/-- Initial value $u_2(1) = 0$ of `conjFundSol2`. -/
@[simp] theorem conjFundSol2_one (ω : ℝ) (ℓ : ℕ) : B.conjFundSol2 ω ℓ 1 = 0 := by
  simp [conjFundSol2_def, conjPropagator, Real.log_one, TauCeti.dysonSeriesLeft_zero]

/-- Initial derivative $u_2'(1) = 1$ of `conjFundSol2`. -/
theorem deriv_conjFundSol2_one (ω : ℝ) (ℓ : ℕ) (hω : 0 < ω)
    (hΓ : ∀ t > 0, 0 < B.Gamma ω t) : deriv (B.conjFundSol2 ω ℓ) 1 = 1 := by
  have hd := (B.hasDerivAt_conjPropagator ω ℓ (0, 1) zero_lt_one
    (B.continuous_schrodingerLogOp ω ℓ hω hΓ)).deriv
  have hfun : B.conjFundSol2 ω ℓ = B.conjPropagator ω ℓ (0, 1) :=
    funext fun t ↦ B.conjFundSol2_def ω ℓ t
  rw [hfun]
  simpa [Real.log_one, TauCeti.dysonSeriesLeft_zero] using hd

/-- Global $C^2$ regularity of `conjFundSol1` on $(0, \infty)$. -/
theorem contDiffOn_conjFundSol1 (ω : ℝ) (ℓ : ℕ) (hω : 0 < ω) (hΓ : ∀ r > 0, 0 < B.Gamma ω r) :
    ContDiffOn ℝ 2 (B.conjFundSol1 ω ℓ) (Set.Ioi 0) :=
  B.contDiffOn_conjPropagator ω ℓ (1, 0) hω hΓ

/-- Global $C^2$ regularity of `conjFundSol2` on $(0, \infty)$. -/
theorem contDiffOn_conjFundSol2 (ω : ℝ) (ℓ : ℕ) (hω : 0 < ω) (hΓ : ∀ r > 0, 0 < B.Gamma ω r) :
    ContDiffOn ℝ 2 (B.conjFundSol2 ω ℓ) (Set.Ioi 0) :=
  B.contDiffOn_conjPropagator ω ℓ (0, 1) hω hΓ

/-- `conjFundSol1` solves the conjugated modal ODE $\mathcal{L}_\ell u_1(r) = 0$ for all $r > 0$.
-/
theorem Lconjug_conjFundSol1_eq_zero (ω : ℝ) (ℓ : ℕ) {r : ℝ} (hr : 0 < r)
    (hω : 0 < ω) (hΓ : ∀ t > 0, 0 < B.Gamma ω t) :
    B.Lconjug ω ℓ (B.conjFundSol1 ω ℓ) r = 0 :=
  B.Lconjug_conjPropagator_eq_zero ω ℓ (1, 0) hr (B.continuous_schrodingerLogOp ω ℓ hω hΓ)

/-- `conjFundSol2` solves the conjugated modal ODE $\mathcal{L}_\ell u_2(r) = 0$ for all $r > 0$.
-/
theorem Lconjug_conjFundSol2_eq_zero (ω : ℝ) (ℓ : ℕ) {r : ℝ} (hr : 0 < r)
    (hω : 0 < ω) (hΓ : ∀ t > 0, 0 < B.Gamma ω t) :
    B.Lconjug ω ℓ (B.conjFundSol2 ω ℓ) r = 0 :=
  B.Lconjug_conjPropagator_eq_zero ω ℓ (0, 1) hr (B.continuous_schrodingerLogOp ω ℓ hω hΓ)

/-- Normalization of the Wronskian $\mathcal{W}\{u_1, u_2\}(1) = 1$ at $r = 1$. -/
theorem wronskian_conjFundSol_at_one (ω : ℝ) (ℓ : ℕ) (hω : 0 < ω)
    (hΓ : ∀ t > 0, 0 < B.Gamma ω t) :
    wronskian (B.conjFundSol1 ω ℓ) (B.conjFundSol2 ω ℓ) 1 = 1 := by
  rw [wronskian_def, B.conjFundSol1_one, B.conjFundSol2_one,
    B.deriv_conjFundSol1_one ω ℓ hω hΓ, B.deriv_conjFundSol2_one ω ℓ hω hΓ]
  ring

/-- Global constancy of the Wronskian $\mathcal{W}\{u_1, u_2\}(r) = 1$ for all $r > 0$. -/
theorem wronskian_conjFundSol_eq_one (ω : ℝ) (ℓ : ℕ) {r : ℝ} (hr : 0 < r)
    (hω : 0 < ω) (hΓ : ∀ t > 0, 0 < B.Gamma ω t) :
    wronskian (B.conjFundSol1 ω ℓ) (B.conjFundSol2 ω ℓ) r = 1 := by
  have hM := B.continuous_schrodingerLogOp ω ℓ hω hΓ
  have hdiff : DifferentiableOn ℝ (wronskian (B.conjFundSol1 ω ℓ) (B.conjFundSol2 ω ℓ))
      (Set.Ioi 0) := by
    intro t ht
    have h1 := (B.hasDerivAt_conjPropagator ω ℓ (1, 0) ht hM).differentiableAt
    have h1' := (B.hasDerivAt_deriv_conjPropagator ω ℓ (1, 0) ht hM).differentiableAt
    have h2 := (B.hasDerivAt_conjPropagator ω ℓ (0, 1) ht hM).differentiableAt
    have h2' := (B.hasDerivAt_deriv_conjPropagator ω ℓ (0, 1) ht hM).differentiableAt
    have hfun : wronskian (B.conjFundSol1 ω ℓ) (B.conjFundSol2 ω ℓ) =
        fun s ↦ B.conjFundSol1 ω ℓ s * deriv (B.conjFundSol2 ω ℓ) s -
          deriv (B.conjFundSol1 ω ℓ) s * B.conjFundSol2 ω ℓ s :=
      funext fun s ↦ wronskian_def _ _ s
    rw [hfun]
    exact ((h1.fun_mul h2').fun_sub (h1'.fun_mul h2)).differentiableWithinAt
  have hderiv : Set.EqOn (deriv (wronskian (B.conjFundSol1 ω ℓ) (B.conjFundSol2 ω ℓ))) 0
      (Set.Ioi 0) := by
    intro t ht
    exact B.deriv_wronskian_Lconjug ω ℓ
      (B.hasDerivAt_conjPropagator ω ℓ (1, 0) ht hM).differentiableAt
      (B.hasDerivAt_deriv_conjPropagator ω ℓ (1, 0) ht hM).differentiableAt
      (B.hasDerivAt_conjPropagator ω ℓ (0, 1) ht hM).differentiableAt
      (B.hasDerivAt_deriv_conjPropagator ω ℓ (0, 1) ht hM).differentiableAt
      (B.Lconjug_conjFundSol1_eq_zero ω ℓ ht hω hΓ)
      (B.Lconjug_conjFundSol2_eq_zero ω ℓ ht hω hΓ)
  rw [isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected hdiff hderiv hr
    (Set.mem_Ioi.mpr zero_lt_one), B.wronskian_conjFundSol_at_one ω ℓ hω hΓ]

/-- First fundamental solution $\phi_1(r) = \mathfrak{I}_\ell(r) u_1(r)$ of the original modal
ODE $\mathfrak{L}_\ell \phi_1 = 0$ on $(0, \infty)$. -/
def origFundSol1 (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  B.liouvilleFactor ω ℓ r * B.conjFundSol1 ω ℓ r

theorem origFundSol1_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.origFundSol1 ω ℓ r = B.liouvilleFactor ω ℓ r * B.conjFundSol1 ω ℓ r := by rfl

/-- Second fundamental solution $\phi_2(r) = \mathfrak{I}_\ell(r) u_2(r)$ of the original modal
ODE $\mathfrak{L}_\ell \phi_2 = 0$ on $(0, \infty)$. -/
def origFundSol2 (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  B.liouvilleFactor ω ℓ r * B.conjFundSol2 ω ℓ r

theorem origFundSol2_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.origFundSol2 ω ℓ r = B.liouvilleFactor ω ℓ r * B.conjFundSol2 ω ℓ r := by rfl

private theorem contDiffOn_liouvilleFactor_Ioi (ω : ℝ) (ℓ : ℕ) (hω : 0 < ω)
    (hΓ : ∀ r > 0, 0 < B.Gamma ω r) :
    ContDiffOn ℝ 2 (B.liouvilleFactor ω ℓ) (Set.Ioi 0) :=
  fun r hr ↦ (B.contDiffAt_liouvilleFactor ω ℓ hr
    (B.F0_mem_slitPlane_of_pos hω hr (hΓ r hr))
    (B.Fell_mem_slitPlane_of_pos ℓ hω hr (hΓ r hr))).contDiffWithinAt

/-- Global $C^2$ regularity of `origFundSol1` on $(0, \infty)$. -/
theorem contDiffOn_origFundSol1 (ω : ℝ) (ℓ : ℕ) (hω : 0 < ω) (hΓ : ∀ r > 0, 0 < B.Gamma ω r) :
    ContDiffOn ℝ 2 (B.origFundSol1 ω ℓ) (Set.Ioi 0) := by
  have hfun : B.origFundSol1 ω ℓ = fun r ↦ B.liouvilleFactor ω ℓ r * B.conjFundSol1 ω ℓ r :=
    funext fun r ↦ B.origFundSol1_def ω ℓ r
  rw [hfun]
  exact (B.contDiffOn_liouvilleFactor_Ioi ω ℓ hω hΓ).mul (B.contDiffOn_conjFundSol1 ω ℓ hω hΓ)

/-- Global $C^2$ regularity of `origFundSol2` on $(0, \infty)$. -/
theorem contDiffOn_origFundSol2 (ω : ℝ) (ℓ : ℕ) (hω : 0 < ω) (hΓ : ∀ r > 0, 0 < B.Gamma ω r) :
    ContDiffOn ℝ 2 (B.origFundSol2 ω ℓ) (Set.Ioi 0) := by
  have hfun : B.origFundSol2 ω ℓ = fun r ↦ B.liouvilleFactor ω ℓ r * B.conjFundSol2 ω ℓ r :=
    funext fun r ↦ B.origFundSol2_def ω ℓ r
  rw [hfun]
  exact (B.contDiffOn_liouvilleFactor_Ioi ω ℓ hω hΓ).mul (B.contDiffOn_conjFundSol2 ω ℓ hω hΓ)

/-- `origFundSol1` solves the original modal ODE $\mathfrak{L}_\ell \phi_1(r) = 0$ for all
$r > 0$. -/
theorem Lorigin_origFundSol1_eq_zero (ω : ℝ) (ℓ : ℕ) {r : ℝ} (hr : 0 < r)
    (hω : 0 < ω) (hΓ : ∀ t > 0, 0 < B.Gamma ω t) :
    B.Lorigin ω ℓ (B.origFundSol1 ω ℓ) r = 0 := by
  have hM := B.continuous_schrodingerLogOp ω ℓ hω hΓ
  have hfun : B.origFundSol1 ω ℓ = fun t ↦ B.liouvilleFactor ω ℓ t * B.conjFundSol1 ω ℓ t :=
    funext fun t ↦ B.origFundSol1_def ω ℓ t
  have hev : ∀ᶠ t in nhds r, DifferentiableAt ℝ (B.conjFundSol1 ω ℓ) t := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (B.hasDerivAt_conjPropagator ω ℓ (1, 0) ht hM).differentiableAt
  rw [hfun, B.Lorigin_mul_liouvilleFactor_of_pos ℓ hω hr (hΓ r hr) hev
    (B.hasDerivAt_deriv_conjPropagator ω ℓ (1, 0) hr hM).differentiableAt,
    B.Lconjug_conjFundSol1_eq_zero ω ℓ hr hω hΓ, mul_zero]

/-- `origFundSol2` solves the original modal ODE $\mathfrak{L}_\ell \phi_2(r) = 0$ for all
$r > 0$. -/
theorem Lorigin_origFundSol2_eq_zero (ω : ℝ) (ℓ : ℕ) {r : ℝ} (hr : 0 < r)
    (hω : 0 < ω) (hΓ : ∀ t > 0, 0 < B.Gamma ω t) :
    B.Lorigin ω ℓ (B.origFundSol2 ω ℓ) r = 0 := by
  have hM := B.continuous_schrodingerLogOp ω ℓ hω hΓ
  have hfun : B.origFundSol2 ω ℓ = fun t ↦ B.liouvilleFactor ω ℓ t * B.conjFundSol2 ω ℓ t :=
    funext fun t ↦ B.origFundSol2_def ω ℓ t
  have hev : ∀ᶠ t in nhds r, DifferentiableAt ℝ (B.conjFundSol2 ω ℓ) t := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (B.hasDerivAt_conjPropagator ω ℓ (0, 1) ht hM).differentiableAt
  rw [hfun, B.Lorigin_mul_liouvilleFactor_of_pos ℓ hω hr (hΓ r hr) hev
    (B.hasDerivAt_deriv_conjPropagator ω ℓ (0, 1) hr hM).differentiableAt,
    B.Lconjug_conjFundSol2_eq_zero ω ℓ hr hω hΓ, mul_zero]

/-- Exact Wronskian $\mathcal{W}\{\phi_1, \phi_2\}(r) = \mathfrak{I}_\ell(r)^2$ of the original
fundamental solutions for all $r > 0$. -/
theorem wronskian_origFundSol_eq (ω : ℝ) (ℓ : ℕ) {r : ℝ} (hr : 0 < r)
    (hω : 0 < ω) (hΓ : ∀ t > 0, 0 < B.Gamma ω t) :
    wronskian (B.origFundSol1 ω ℓ) (B.origFundSol2 ω ℓ) r = B.liouvilleFactor ω ℓ r ^ 2 := by
  have hM := B.continuous_schrodingerLogOp ω ℓ hω hΓ
  have hI : DifferentiableAt ℝ (B.liouvilleFactor ω ℓ) r :=
    ((B.contDiffAt_liouvilleFactor ω ℓ hr
      (B.F0_mem_slitPlane_of_pos hω hr (hΓ r hr))
      (B.Fell_mem_slitPlane_of_pos ℓ hω hr (hΓ r hr))).differentiableAt (by norm_num))
  have h1 : DifferentiableAt ℝ (B.conjFundSol1 ω ℓ) r :=
    (B.hasDerivAt_conjPropagator ω ℓ (1, 0) hr hM).differentiableAt
  have h2 : DifferentiableAt ℝ (B.conjFundSol2 ω ℓ) r :=
    (B.hasDerivAt_conjPropagator ω ℓ (0, 1) hr hM).differentiableAt
  have hfun1 : B.origFundSol1 ω ℓ = fun t ↦ B.liouvilleFactor ω ℓ t * B.conjFundSol1 ω ℓ t :=
    funext fun t ↦ B.origFundSol1_def ω ℓ t
  have hfun2 : B.origFundSol2 ω ℓ = fun t ↦ B.liouvilleFactor ω ℓ t * B.conjFundSol2 ω ℓ t :=
    funext fun t ↦ B.origFundSol2_def ω ℓ t
  rw [hfun1, hfun2, wronskian_mul_scale hI h1 h2,
    B.wronskian_conjFundSol_eq_one ω ℓ hr hω hΓ, mul_one]

/-- Nonvanishing Wronskian $\mathcal{W}\{\phi_1, \phi_2\}(r) \ne 0$ of the original fundamental
solutions for all $r > 0$. -/
theorem wronskian_origFundSol_ne_zero (ω : ℝ) (ℓ : ℕ) {r : ℝ} (hr : 0 < r)
    (hω : 0 < ω) (hΓ : ∀ t > 0, 0 < B.Gamma ω t) :
    wronskian (B.origFundSol1 ω ℓ) (B.origFundSol2 ω ℓ) r ≠ 0 := by
  rw [B.wronskian_origFundSol_eq ω ℓ hr hω hΓ]
  exact pow_ne_zero 2 (B.liouvilleFactor_ne_zero ω ℓ hr
    (B.F0_ne_zero_of_pos hω hr (hΓ r hr))
    (B.Fell_ne_zero_of_pos (ℓ := ℓ) hω hr (hΓ r hr)))

end SolarBackground

/-- Concrete instantiation of the global $C^2$ fundamental solutions of both $\mathcal{L}_\ell$
and $\mathfrak{L}_\ell$ with nonvanishing Wronskians on $(0, \infty)$ for the self-gravitating
`canonicalSolarBackground`. -/
theorem canonicalSolarBackground_fundSol_properties (ω : ℝ) (ℓ : ℕ) (hω : 0 < ω) :
    ContDiffOn ℝ 2 (canonicalSolarBackground.conjFundSol1 ω ℓ) (Set.Ioi 0) ∧
    ContDiffOn ℝ 2 (canonicalSolarBackground.conjFundSol2 ω ℓ) (Set.Ioi 0) ∧
    ContDiffOn ℝ 2 (canonicalSolarBackground.origFundSol1 ω ℓ) (Set.Ioi 0) ∧
    ContDiffOn ℝ 2 (canonicalSolarBackground.origFundSol2 ω ℓ) (Set.Ioi 0) ∧
    ∀ r > 0,
      canonicalSolarBackground.Lconjug ω ℓ (canonicalSolarBackground.conjFundSol1 ω ℓ) r = 0 ∧
      canonicalSolarBackground.Lconjug ω ℓ (canonicalSolarBackground.conjFundSol2 ω ℓ) r = 0 ∧
      wronskian (canonicalSolarBackground.conjFundSol1 ω ℓ)
        (canonicalSolarBackground.conjFundSol2 ω ℓ) r = 1 ∧
      canonicalSolarBackground.Lorigin ω ℓ (canonicalSolarBackground.origFundSol1 ω ℓ) r = 0 ∧
      canonicalSolarBackground.Lorigin ω ℓ (canonicalSolarBackground.origFundSol2 ω ℓ) r = 0 ∧
      wronskian (canonicalSolarBackground.origFundSol1 ω ℓ)
        (canonicalSolarBackground.origFundSol2 ω ℓ) r ≠ 0 := by
  have hΓ : ∀ r > 0, 0 < canonicalSolarBackground.Gamma ω r := fun _ _ ↦ by
    change (0 : ℝ) < 1; norm_num
  exact ⟨canonicalSolarBackground.contDiffOn_conjFundSol1 ω ℓ hω hΓ,
    canonicalSolarBackground.contDiffOn_conjFundSol2 ω ℓ hω hΓ,
    canonicalSolarBackground.contDiffOn_origFundSol1 ω ℓ hω hΓ,
    canonicalSolarBackground.contDiffOn_origFundSol2 ω ℓ hω hΓ,
    fun r hr ↦ ⟨canonicalSolarBackground.Lconjug_conjFundSol1_eq_zero ω ℓ hr hω hΓ,
      canonicalSolarBackground.Lconjug_conjFundSol2_eq_zero ω ℓ hr hω hΓ,
      canonicalSolarBackground.wronskian_conjFundSol_eq_one ω ℓ hr hω hΓ,
      canonicalSolarBackground.Lorigin_origFundSol1_eq_zero ω ℓ hr hω hΓ,
      canonicalSolarBackground.Lorigin_origFundSol2_eq_zero ω ℓ hr hω hΓ,
      canonicalSolarBackground.wronskian_origFundSol_ne_zero ω ℓ hr hω hΓ⟩⟩

/-! ### Joint intended-domain non-vacuity of ABC Taylor error bounds -/

private theorem integral_sq_mul_exp_neg_five :
    ∫ s in (0 : ℝ)..(5 : ℝ), s ^ 2 * Real.exp (-s) = 2 - 37 * Real.exp (-5) := by
  let F : ℝ → ℝ := fun s ↦ -(Real.exp (-s) * (s ^ 2 + 2 * s + 2))
  have hF : ∀ s ∈ Set.uIcc (0 : ℝ) 5, HasDerivAt F (s ^ 2 * Real.exp (-s)) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-s) * (-1)) s := by
      simpa using (hasDerivAt_id s).fun_neg.exp
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 2 * t + 2) (2 * s + 2) s := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      have hl : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by
        simpa using (hasDerivAt_id s).const_mul 2
      simpa using (hp.add hl).add_const 2
    convert (h1.fun_mul h2).fun_neg using 1; ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * Real.exp (-s)) MeasureTheory.volume 0 5 :=
    ((continuous_pow 2).mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 5
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [F, neg_zero, Real.exp_zero]; ring

private theorem cSB_totalSolarMass :
    canonicalSolarBackground.totalSolarMass = 8 * Real.pi := by
  rw [SolarBackground.totalSolarMass_def]
  change 4 * Real.pi * (∫ s in (0 : ℝ)..(5 : ℝ), s ^ 2 * Real.exp (-s)) +
    4 * Real.pi * Real.exp (-5) * ((1 * 5) ^ 2 + 2 * 1 * 5 + 2) / 1 ^ 3 = 8 * Real.pi
  rw [integral_sq_mul_exp_neg_five]; ring

private theorem cSB_ca_sq : canonicalSolarBackground.c_a ^ 2 = 3 / 20 := by
  change Real.sqrt (3 / 20) ^ 2 = 3 / 20
  exact Real.sq_sqrt (by norm_num)

private theorem cSB_grav_coeff :
    2 * canonicalSolarBackground.Rsun ^ 2 * canonicalSolarBackground.G *
      canonicalSolarBackground.totalSolarMass / canonicalSolarBackground.c_a ^ 2 = 80 / 3 := by
  rw [cSB_totalSolarMass, cSB_ca_sq]
  change 2 * (1 : ℝ) ^ 2 * (1 / (4 * Real.pi)) * (8 * Real.pi) / (3 / 20) = 80 / 3
  field_simp [Real.pi_ne_zero]; norm_num

private theorem cSB_etaAtmo : canonicalSolarBackground.etaAtmo = 1 / 3 := by
  rw [SolarBackground.etaAtmo_def]
  change ((1 : ℝ) / (3 / 2)) * (2 - 3 / 2) = 1 / 3; norm_num

private theorem cSB_etaAtmoG_six : canonicalSolarBackground.etaAtmoG 6 = 29 / 27 := by
  rw [SolarBackground.etaAtmoG_def, cSB_etaAtmo,
    show 2 * canonicalSolarBackground.Rsun ^ 2 * canonicalSolarBackground.G *
      canonicalSolarBackground.totalSolarMass / (canonicalSolarBackground.c_a ^ 2 * 6 ^ 2) =
      (2 * canonicalSolarBackground.Rsun ^ 2 * canonicalSolarBackground.G *
        canonicalSolarBackground.totalSolarMass / canonicalSolarBackground.c_a ^ 2) / 36 by ring,
    cSB_grav_coeff]
  norm_num

private theorem cSB_kAtmoSq_100 :
    canonicalSolarBackground.kAtmoSq 100 =
      ((200000 / 3 : ℝ) : ℂ) + ((4000 / 3 : ℝ) : ℂ) * Complex.I := by
  rw [SolarBackground.kAtmoSq_def, cSB_ca_sq]
  change ((1 ^ 2 : ℝ) : ℂ) *
    ((((100 ^ 2 : ℝ) : ℂ) + 2 * Complex.I * (100 : ℂ) * (1 : ℂ)) / ((3 / 20 : ℝ) : ℂ)) = _
  push_cast; ring

private theorem cSB_ksfAtmoSq_100 :
    canonicalSolarBackground.ksfAtmoSq 100 =
      ((799997 / 12 : ℝ) : ℂ) + ((4000 / 3 : ℝ) : ℂ) * Complex.I := by
  rw [SolarBackground.ksfAtmoSq_def, cSB_kAtmoSq_100]
  change ((200000 / 3 : ℝ) : ℂ) + ((4000 / 3 : ℝ) : ℂ) * Complex.I -
    (((1 : ℝ) ^ 2 / 4 : ℝ) : ℂ) = _
  push_cast; ring

private theorem cSB_norm_kAtmoSq_100_gt :
    (60000 : ℝ) < ‖canonicalSolarBackground.kAtmoSq 100‖ := by
  have hre : (canonicalSolarBackground.kAtmoSq 100).re = 200000 / 3 := by
    rw [cSB_kAtmoSq_100]; simp
  have hle := Complex.abs_re_le_norm (canonicalSolarBackground.kAtmoSq 100)
  rw [hre] at hle
  linarith [le_abs_self (200000 / 3 : ℝ)]

private theorem cSB_norm_ksfAtmoSq_100_gt :
    (60000 : ℝ) < ‖canonicalSolarBackground.ksfAtmoSq 100‖ := by
  have hre := canonicalSolarBackground.re_ksfAtmoSq_eq 100
  rw [cSB_ca_sq] at hre
  change (canonicalSolarBackground.ksfAtmoSq 100).re =
    1 ^ 2 * 100 ^ 2 / (3 / 20) - 1 ^ 2 / 4 at hre
  have hle := Complex.abs_re_le_norm (canonicalSolarBackground.ksfAtmoSq 100)
  rw [hre] at hle
  linarith [le_abs_self (1 ^ 2 * 100 ^ 2 / (3 / 20) - 1 ^ 2 / 4 : ℝ)]

private theorem cSB_muSqSubQuarter_100_2_eq :
    canonicalSolarBackground.muSqSubQuarter 100 2 =
      8 - ((4 / 3 : ℝ) : ℂ) / canonicalSolarBackground.kAtmoSq 100 := by
  rw [SolarBackground.muSqSubQuarter_def]
  change 2 + ((2 * (2 + 1) : ℕ) : ℂ) +
    (((2 * (2 + 1) : ℕ) : ℂ) / canonicalSolarBackground.kAtmoSq 100) *
      ((1 / (3 / 2) : ℝ) : ℂ) * ((1 / (3 / 2) - 1 : ℝ) : ℂ) = _
  push_cast; ring

private theorem cSB_norm_muSqSubQuarter_100_2_lt :
    ‖canonicalSolarBackground.muSqSubQuarter 100 2‖ < 9 := by
  rw [cSB_muSqSubQuarter_100_2_eq]
  have hk := cSB_norm_kAtmoSq_100_gt
  have hdiv : ‖((4 / 3 : ℝ) : ℂ) / canonicalSolarBackground.kAtmoSq 100‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    rw [div_lt_one (by linarith)]
    linarith
  calc ‖(8 : ℂ) - ((4 / 3 : ℝ) : ℂ) / canonicalSolarBackground.kAtmoSq 100‖
      ≤ ‖(8 : ℂ)‖ + ‖((4 / 3 : ℝ) : ℂ) / canonicalSolarBackground.kAtmoSq 100‖ := norm_sub_le _ _
    _ = 8 + ‖((4 / 3 : ℝ) : ℂ) / canonicalSolarBackground.kAtmoSq 100‖ := by
        rw [show (8 : ℂ) = ((8 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num)]
    _ < 9 := by linarith

private theorem cSB_norm_muGSqSubQuarter_100_2_6_lt :
    ‖canonicalSolarBackground.muGSqSubQuarter 100 2 6‖ < 14 := by
  rw [SolarBackground.muGSqSubQuarter_def,
    show 2 * canonicalSolarBackground.Rsun ^ 2 * canonicalSolarBackground.G *
      canonicalSolarBackground.totalSolarMass / (canonicalSolarBackground.c_a ^ 2 * 6) =
      (2 * canonicalSolarBackground.Rsun ^ 2 * canonicalSolarBackground.G *
        canonicalSolarBackground.totalSolarMass / canonicalSolarBackground.c_a ^ 2) / 6 by ring,
    cSB_grav_coeff]
  calc ‖canonicalSolarBackground.muSqSubQuarter 100 2 - (((80 / 3) / 6 : ℝ) : ℂ)‖
      ≤ ‖canonicalSolarBackground.muSqSubQuarter 100 2‖ + ‖(((80 / 3) / 6 : ℝ) : ℂ)‖ :=
        norm_sub_le _ _
    _ = ‖canonicalSolarBackground.muSqSubQuarter 100 2‖ + 40 / 9 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num
    _ < 14 := by linarith [cSB_norm_muSqSubQuarter_100_2_lt]

/-- Joint intended-domain non-vacuity on `canonicalSolarBackground` ($G = (4\pi)^{-1} > 0$) at
non-radial mode $\ell = 2$, atmospheric radius $r = 6 > r_{\mathrm{a}}$, and propagative
frequency $\omega = 100 > \omega_t$: all hypotheses of the four ABC Taylor error bounds hold
simultaneously. -/
theorem canonicalSolarBackground_abc_joint_nonvacuous :
    0 < (6 : ℝ) ∧ 0 < (100 : ℝ) ∧ 0 < canonicalSolarBackground.Gamma_a 100 ∧
    canonicalSolarBackground.cutoffFreqAtmo < 100 ∧
    0 < (canonicalSolarBackground.ksfAtmoSq 100).re ∧
    0 ≤ (canonicalSolarBackground.potQG 100 2 6).im ∧
    ‖canonicalSolarBackground.epsHFG 100 2 6‖ < 1 ∧
    ‖canonicalSolarBackground.epsSAIG1 100 2 6‖ < 1 ∧
    ‖canonicalSolarBackground.epsSAIG2 100 2 6‖ < 1 ∧
    ‖(canonicalSolarBackground.etaAtmoG 6 : ℂ) /
      ((6 : ℂ) * canonicalSolarBackground.ksfAtmoSq 100)‖ < 1 := by
  have hΓ : 0 < canonicalSolarBackground.Gamma_a 100 := by change (0 : ℝ) < 1; norm_num
  have hre : 0 < (canonicalSolarBackground.ksfAtmoSq 100).re := by
    rw [cSB_ksfAtmoSq_100]; simp
  have hωt : canonicalSolarBackground.cutoffFreqAtmo < 100 :=
    (canonicalSolarBackground.re_ksfAtmoSq_pos_iff (by norm_num)).mp hre
  have hk_gt := cSB_norm_ksfAtmoSq_100_gt
  have hmu_lt := cSB_norm_muSqSubQuarter_100_2_lt
  have hmuG_lt := cSB_norm_muGSqSubQuarter_100_2_6_lt
  have him_potQG : 0 ≤ (canonicalSolarBackground.potQG 100 2 6).im := by
    rw [SolarBackground.potQG_def]
    have h1 : (((canonicalSolarBackground.etaAtmo / 6 : ℝ) : ℂ)).im = 0 := Complex.ofReal_im _
    have h2 : (((2 * canonicalSolarBackground.Rsun ^ 2 * canonicalSolarBackground.G *
        canonicalSolarBackground.totalSolarMass /
          (canonicalSolarBackground.c_a ^ 2 * 6 ^ 3) : ℝ) : ℂ)).im = 0 := Complex.ofReal_im _
    have h3 : (canonicalSolarBackground.muSqSubQuarter 100 2 / ((6 : ℝ) : ℂ) ^ 2).im =
        (canonicalSolarBackground.muSqSubQuarter 100 2).im / 36 := by
      rw [show ((6 : ℝ) : ℂ) ^ 2 = ((36 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
    have h4 : (canonicalSolarBackground.ksfAtmoSq 100).im = 4000 / 3 := by
      rw [cSB_ksfAtmoSq_100]; simp
    have h5 : (canonicalSolarBackground.muSqSubQuarter 100 2).im ≤ 9 :=
      le_trans (le_abs_self _) (le_trans (Complex.abs_im_le_norm _) (le_of_lt hmu_lt))
    rw [Complex.sub_im, Complex.add_im, Complex.add_im, h1, h2, h3, h4]
    linarith
  have h_eta_ratio :
      ‖(canonicalSolarBackground.etaAtmoG 6 : ℂ) /
        ((6 : ℂ) * canonicalSolarBackground.ksfAtmoSq 100)‖ < 1 := by
    rw [cSB_etaAtmoG_six, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num),
      show (6 : ℂ) = ((6 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    rw [div_lt_one (by linarith)]
    linarith
  have h_epsHFG : ‖canonicalSolarBackground.epsHFG 100 2 6‖ < 1 := by
    rw [SolarBackground.epsHFG_def]
    have hterm2 : ‖-canonicalSolarBackground.muSqSubQuarter 100 2 /
        (((6 : ℝ) : ℂ) ^ 2 * canonicalSolarBackground.ksfAtmoSq 100)‖ < 1 / 2 := by
      rw [norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc ‖(canonicalSolarBackground.etaAtmoG 6 : ℂ) /
            (((6 : ℝ) : ℂ) * canonicalSolarBackground.ksfAtmoSq 100) +
          -canonicalSolarBackground.muSqSubQuarter 100 2 /
            (((6 : ℝ) : ℂ) ^ 2 * canonicalSolarBackground.ksfAtmoSq 100)‖
        ≤ ‖(canonicalSolarBackground.etaAtmoG 6 : ℂ) /
            (((6 : ℝ) : ℂ) * canonicalSolarBackground.ksfAtmoSq 100)‖ +
          ‖-canonicalSolarBackground.muSqSubQuarter 100 2 /
            (((6 : ℝ) : ℂ) ^ 2 * canonicalSolarBackground.ksfAtmoSq 100)‖ := norm_add_le _ _
      _ < 1 := by
          have hterm1 : ‖(canonicalSolarBackground.etaAtmoG 6 : ℂ) /
              (((6 : ℝ) : ℂ) * canonicalSolarBackground.ksfAtmoSq 100)‖ < 1 / 2 := by
            rw [cSB_etaAtmoG_six, norm_div, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (by norm_num), Complex.norm_real,
              Real.norm_of_nonneg (by norm_num)]
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
            linarith
          linarith
  have h_epsSAIG1 : ‖canonicalSolarBackground.epsSAIG1 100 2 6‖ < 1 := by
    rw [SolarBackground.epsSAIG1_def, cSB_etaAtmoG_six, norm_div, norm_neg]
    have hden_gt : (1000000 : ℝ) <
        ‖canonicalSolarBackground.ksfAtmoSq 100 * ((6 : ℝ) : ℂ) ^ 2 +
          ((6 : ℝ) : ℂ) * ((29 / 27 : ℝ) : ℂ)‖ := by
      have hre_den : (canonicalSolarBackground.ksfAtmoSq 100 * ((6 : ℝ) : ℂ) ^ 2 +
          ((6 : ℝ) : ℂ) * ((29 / 27 : ℝ) : ℂ)).re = 799997 / 12 * 36 + 6 * (29 / 27) := by
        rw [cSB_ksfAtmoSq_100]; simp [sq]; ring
      have hle := Complex.abs_re_le_norm (canonicalSolarBackground.ksfAtmoSq 100 *
        ((6 : ℝ) : ℂ) ^ 2 + ((6 : ℝ) : ℂ) * ((29 / 27 : ℝ) : ℂ))
      rw [hre_den] at hle
      linarith [le_abs_self (799997 / 12 * 36 + 6 * (29 / 27) : ℝ)]
    rw [div_lt_one (by linarith)]
    linarith
  have h_epsSAIG2 : ‖canonicalSolarBackground.epsSAIG2 100 2 6‖ < 1 := by
    rw [SolarBackground.epsSAIG2_def, cSB_etaAtmo, norm_div, norm_neg]
    have hden_gt : (1000000 : ℝ) <
        ‖canonicalSolarBackground.ksfAtmoSq 100 * ((6 : ℝ) : ℂ) ^ 2 +
          ((6 : ℝ) : ℂ) * ((1 / 3 : ℝ) : ℂ)‖ := by
      have hre_den : (canonicalSolarBackground.ksfAtmoSq 100 * ((6 : ℝ) : ℂ) ^ 2 +
          ((6 : ℝ) : ℂ) * ((1 / 3 : ℝ) : ℂ)).re = 799997 / 12 * 36 + 2 := by
        rw [cSB_ksfAtmoSq_100]; simp [sq]; ring
      have hle := Complex.abs_re_le_norm (canonicalSolarBackground.ksfAtmoSq 100 *
        ((6 : ℝ) : ℂ) ^ 2 + ((6 : ℝ) : ℂ) * ((1 / 3 : ℝ) : ℂ))
      rw [hre_den] at hle
      linarith [le_abs_self (799997 / 12 * 36 + 2 : ℝ)]
    rw [div_lt_one (by linarith)]
    linarith
  exact ⟨by norm_num, by norm_num, hΓ, hωt, hre, him_potQG,
    h_epsHFG, h_epsSAIG1, h_epsSAIG2, h_eta_ratio⟩

/-- Joint instantiation of all four quantitative ABC Taylor error bounds on
`canonicalSolarBackground` at $(\omega, \ell, r) = (100, 2, 6)$. -/
theorem canonicalSolarBackground_abc_taylor_bounds_instantiated :
    ‖canonicalSolarBackground.zApproxNonlocalG 100 2 6 -
        canonicalSolarBackground.zHFG2 100 2 6‖ ≤
      ‖canonicalSolarBackground.ksfAtmo 100‖ *
        (‖canonicalSolarBackground.epsHFG 100 2 6‖ ^ 2 /
          (4 * (1 - ‖canonicalSolarBackground.epsHFG 100 2 6‖ / 2))) ∧
    ‖canonicalSolarBackground.zApproxNonlocalG 100 2 6 -
        canonicalSolarBackground.zSAIG1 100 2 6‖ ≤
      ‖canonicalSolarBackground.zSAIG0 100 6‖ *
        (‖canonicalSolarBackground.epsSAIG1 100 2 6‖ ^ 2 /
          (4 * (1 - ‖canonicalSolarBackground.epsSAIG1 100 2 6‖ / 2))) ∧
    ‖canonicalSolarBackground.zApproxNonlocalG 100 2 6 -
        canonicalSolarBackground.zSAIG2 100 2 6‖ ≤
      ‖canonicalSolarBackground.zSAI0 100 6‖ *
        (‖canonicalSolarBackground.epsSAIG2 100 2 6‖ ^ 2 /
          (4 * (1 - ‖canonicalSolarBackground.epsSAIG2 100 2 6‖ / 2))) ∧
    ‖canonicalSolarBackground.zSAIG0 100 6 - canonicalSolarBackground.zHFG1 100 6‖ ≤
      ‖canonicalSolarBackground.ksfAtmo 100‖ *
        (‖(canonicalSolarBackground.etaAtmoG 6 : ℂ) /
            ((6 : ℂ) * canonicalSolarBackground.ksfAtmoSq 100)‖ ^ 2 /
          (4 * (1 - ‖(canonicalSolarBackground.etaAtmoG 6 : ℂ) /
            ((6 : ℂ) * canonicalSolarBackground.ksfAtmoSq 100)‖ / 2))) := by
  obtain ⟨hr, hω, hΓ, _, _, him, hHFG, hSAIG1, hSAIG2, heta⟩ :=
    canonicalSolarBackground_abc_joint_nonvacuous
  exact ⟨canonicalSolarBackground.norm_zApproxNonlocalG_sub_zHFG2_le hr hω hΓ him hHFG,
    canonicalSolarBackground.norm_zApproxNonlocalG_sub_zSAIG1_le hr hω hΓ him hSAIG1,
    canonicalSolarBackground.norm_zApproxNonlocalG_sub_zSAIG2_le hr hω hΓ him hSAIG2,
    canonicalSolarBackground.norm_zSAIG0_sub_zHFG1_le heta⟩

/-! ### Genuine-carrier counterexamples for source discrepancies -/

private theorem cSB_qHat3Base_one_two_ne_zero :
    canonicalSolarBackground.qHat3Base 1 2 ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  rw [SolarBackground.qHat3Base_def, Complex.zero_im, Complex.add_im, Complex.add_im,
    Complex.add_im, Complex.neg_im, canonicalSolarBackground.k0Sq_im] at him
  have hreal1 : (((deriv canonicalSolarBackground.phi0Deriv 2 /
      canonicalSolarBackground.c0 2 ^ 2 : ℝ) : ℂ)).im = 0 := Complex.ofReal_im _
  have hreal2 : ((2 : ℂ) / ((2 : ℝ) : ℂ) ^ 2).im = 0 := by
    rw [show (2 : ℂ) / ((2 : ℝ) : ℂ) ^ 2 = ((1 / 2 : ℝ) : ℂ) by norm_num]; exact Complex.ofReal_im _
  have hreal3 : (2 * ((invScaleHeight (fun t ↦ canonicalSolarBackground.gamma t *
      canonicalSolarBackground.p0 t) 2 : ℂ) / ((2 : ℝ) : ℂ) -
      (invScaleHeight canonicalSolarBackground.p0 2 : ℂ) /
        ((canonicalSolarBackground.gamma 2 : ℂ) * ((2 : ℝ) : ℂ)))).im = 0 := by
    rw [show 2 * ((invScaleHeight (fun t ↦ canonicalSolarBackground.gamma t *
        canonicalSolarBackground.p0 t) 2 : ℂ) / ((2 : ℝ) : ℂ) -
        (invScaleHeight canonicalSolarBackground.p0 2 : ℂ) /
          ((canonicalSolarBackground.gamma 2 : ℂ) * ((2 : ℝ) : ℂ))) =
        ((2 * (invScaleHeight (fun t ↦ canonicalSolarBackground.gamma t *
          canonicalSolarBackground.p0 t) 2 / 2 -
          invScaleHeight canonicalSolarBackground.p0 2 /
            (canonicalSolarBackground.gamma 2 * 2)) : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_im _
  rw [hreal1, hreal2, hreal3, add_zero, add_zero, add_zero, neg_eq_zero] at him
  have hpos : 0 < canonicalSolarBackground.Rsun ^ 2 *
      (2 * 1 * canonicalSolarBackground.Gamma 1 2) / canonicalSolarBackground.c0 2 ^ 2 := by
    have hRsun : 0 < canonicalSolarBackground.Rsun := canonicalSolarBackground.Rsun_pos
    have hc0 : 0 < canonicalSolarBackground.c0 2 := canonicalSolarBackground.c0_pos 2 (by norm_num)
    have hΓ : 0 < canonicalSolarBackground.Gamma 1 2 := by change (0 : ℝ) < 1; norm_num
    positivity
  linarith

/-- Discrepancy 1 (`sections/3.forward.tex`, $\ell = 0$ line after `coeffq::def`): if $\hat{q}_3$ at
$\ell = 0$ were defined with a spurious $r^2$ factor on the left-hand side
($\hat{q}_3^{\mathrm{lit}} = \hat{q}_{3,\mathrm{base}} / r^2$), Liouville conjugation would fail
for $u \equiv 1$ at $(\omega, r) = (1, 2)$ on `canonicalSolarBackground`. -/
theorem errata_qHat3_zero_spurious_r_sq :
    let u : ℝ → ℂ := fun _ ↦ 1
    let a : ℝ → ℂ := fun t ↦ canonicalSolarBackground.liouvilleFactor 1 0 t * u t
    let LoriginSpurious : ℂ :=
      canonicalSolarBackground.qHat1 1 0 2 * ((2 : ℂ) * deriv (fun t : ℝ ↦ (t : ℂ) * deriv a t) 2) +
        canonicalSolarBackground.qHat2 1 0 2 * ((2 : ℂ) * deriv a 2) +
        (canonicalSolarBackground.qHat3Base 1 2 / (2 : ℂ) ^ 2) * a 2
    LoriginSpurious ≠
      (canonicalSolarBackground.F0 1 2 / canonicalSolarBackground.Fell 1 0 2) *
        canonicalSolarBackground.liouvilleFactor 1 0 2 *
        canonicalSolarBackground.Lconjug 1 0 u 2 := by
  intro u a LoriginSpurious h
  have hΓ : 0 < canonicalSolarBackground.Gamma 1 2 := by change (0 : ℝ) < 1; norm_num
  have htrue := canonicalSolarBackground.Lorigin_mul_liouvilleFactor_of_pos 0
    (u := u) (by norm_num) (by norm_num) hΓ
    (Filter.Eventually.of_forall fun _ ↦ differentiableAt_const _)
    (by simp [u])
  have hdiff : LoriginSpurious - canonicalSolarBackground.Lorigin 1 0 a 2 = 0 := by
    rw [h, htrue, sub_self]
  rw [SolarBackground.Lorigin_def, SolarBackground.qHat3_zero] at hdiff
  dsimp only [LoriginSpurious] at hdiff
  have h2 : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
  rw [h2] at hdiff
  have hfac : (canonicalSolarBackground.qHat3Base 1 2 / (2 : ℂ) ^ 2 -
      canonicalSolarBackground.qHat3Base 1 2) * a 2 = 0 := by
    linear_combination hdiff
  have ha2 : a 2 ≠ 0 := by
    dsimp only [a, u]
    rw [mul_one]
    exact canonicalSolarBackground.liouvilleFactor_ne_zero 1 0 (by norm_num)
      (canonicalSolarBackground.F0_ne_zero_of_pos (by norm_num) (by norm_num) hΓ)
      (canonicalSolarBackground.Fell_ne_zero_of_pos (ℓ := 0) (by norm_num) (by norm_num) hΓ)
  rcases mul_eq_zero.mp hfac with hq | ha
  · apply cSB_qHat3Base_one_two_ne_zero
    linear_combination -(4 / 3 : ℂ) * hq
  · exact ha2 ha

/-- Discrepancy 2 (`sections/3.forward.tex`, `conjmodalODErhs`): for
$\tilde{u}(r) = (r - 2)^2 / 2$ at $(\omega, \ell, r) = (1, 2, 2)$ on `canonicalSolarBackground`,
setting $a = \mathfrak{I}_2 \tilde{u}$ and $f = \mathfrak{L}_2 a(2)$ gives
$\mathcal{L}_2 \tilde{u}(2) = +\frac{\mathsf{F}_2}{\mathfrak{I}_2 \mathsf{F}_0} f = -1$,
which differs from the printed minus-sign right-hand side
$-\frac{\mathsf{F}_2}{\mathfrak{I}_2 \mathsf{F}_0} f = +1$. -/
theorem errata_conjmodalODErhs_sign :
    let uTilde : ℝ → ℂ := fun t ↦ (((t - 2 : ℝ) : ℂ) ^ 2) / 2
    let a : ℝ → ℂ := fun t ↦ canonicalSolarBackground.liouvilleFactor 1 2 t * uTilde t
    let f : ℂ := canonicalSolarBackground.Lorigin 1 2 a 2
    canonicalSolarBackground.Lconjug 1 2 uTilde 2 =
        (canonicalSolarBackground.Fell 1 2 2 /
          (canonicalSolarBackground.liouvilleFactor 1 2 2 * canonicalSolarBackground.F0 1 2)) *
          f ∧
      canonicalSolarBackground.Lconjug 1 2 uTilde 2 ≠
        -(canonicalSolarBackground.Fell 1 2 2 /
          (canonicalSolarBackground.liouvilleFactor 1 2 2 * canonicalSolarBackground.F0 1 2)) *
          f := by
  intro uTilde a f
  have hΓ : 0 < canonicalSolarBackground.Gamma 1 2 := by change (0 : ℝ) < 1; norm_num
  have hu1 : ∀ t : ℝ, HasDerivAt uTilde ((t - 2 : ℝ) : ℂ) t := by
    intro t
    have hsub : HasDerivAt (fun s : ℝ ↦ ((s - 2 : ℝ) : ℂ)) 1 t :=
      ((hasDerivAt_id t).sub_const 2).ofReal_comp
    convert (hsub.pow 2).div_const 2 using 1
    simp only [Nat.cast_ofNat, mul_one]; ring
  have hu_ev : ∀ᶠ t in nhds (2 : ℝ), DifferentiableAt ℝ uTilde t :=
    Filter.Eventually.of_forall fun t ↦ (hu1 t).differentiableAt
  have hdu_eq : deriv uTilde = fun t : ℝ ↦ ((t - 2 : ℝ) : ℂ) :=
    funext fun t ↦ (hu1 t).deriv
  have hu2 : HasDerivAt (deriv uTilde) 1 2 := by
    rw [hdu_eq]
    exact ((hasDerivAt_id (2 : ℝ)).sub_const 2).ofReal_comp
  have hpos : canonicalSolarBackground.Lconjug 1 2 uTilde 2 =
      (canonicalSolarBackground.Fell 1 2 2 /
        (canonicalSolarBackground.liouvilleFactor 1 2 2 * canonicalSolarBackground.F0 1 2)) * f :=
    (canonicalSolarBackground.Lorigin_eq_iff_Lconjug_eq_of_pos 2
      (by norm_num) (by norm_num) hΓ hu_ev hu2.differentiableAt).mp rfl
  have hLval : canonicalSolarBackground.Lconjug 1 2 uTilde 2 = -1 := by
    rw [SolarBackground.Lconjug_def, hu2.deriv]
    simp [uTilde]
  refine ⟨hpos, fun hneg ↦ ?_⟩
  have hzero : (2 : ℂ) * canonicalSolarBackground.Lconjug 1 2 uTilde 2 = 0 := by
    linear_combination hpos + hneg
  rw [hLval] at hzero
  norm_num at hzero

/-- Discrepancy 3 (`sections/3.forward.tex`, `eq:rbc-equivalent:origin-conj`): the printed
left-hand side $u' = \mathcal{Z}_{\mathrm{abc}} u$ omits the tilde on the conjugated unknown
$\tilde{u} = u / \mathfrak{I}_\ell$. On `canonicalSolarBackground` at $(\omega, \ell, r) =
(100, 0, 6)$ with $\mathcal{Z}_{\mathrm{abc}} = \mathcal{Z}_{\mathrm{NL},0}(6)$, the smooth
function $u(t) = \exp(\mathcal{Z}_{\mathrm{abc}} (t - 6))$ satisfies $u'(6) =
\mathcal{Z}_{\mathrm{abc}} u(6)$ while violating
$\mathfrak{I}_0(6) \cdot 6 u'(6) = 6 (\mathcal{Z}_{\mathrm{abc}} \mathfrak{I}_0(6) +
\mathfrak{I}_0'(6)) u(6)$. -/
theorem errata_abc_conjugation_missing_tilde :
    let zAbc : ℂ := canonicalSolarBackground.zNonlocal 100 0 6
    let u : ℝ → ℂ := fun t ↦ Complex.exp (zAbc * ((t - 6 : ℝ) : ℂ))
    let NAbc : ℂ := zAbc * canonicalSolarBackground.liouvilleFactor 100 0 6 +
      deriv (canonicalSolarBackground.liouvilleFactor 100 0) 6
    deriv u 6 = zAbc * u 6 ∧
      canonicalSolarBackground.liouvilleFactor 100 0 6 * ((6 : ℂ) * deriv u 6) ≠
        (6 : ℂ) * NAbc * u 6 := by
  intro zAbc u NAbc
  have hΓ : 0 < canonicalSolarBackground.Gamma 100 6 := by change (0 : ℝ) < 1; norm_num
  have hu_deriv : HasDerivAt u zAbc 6 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ zAbc * ((t - 6 : ℝ) : ℂ)) zAbc 6 := by
      simpa using (((hasDerivAt_id (6 : ℝ)).sub_const 6).ofReal_comp).const_mul zAbc
    have hexp := hlin.cexp
    simpa [u] using hexp
  have hu6 : u 6 = 1 := by simp [u]
  have hprinted_lhs : deriv u 6 = zAbc * u 6 := by
    rw [hu_deriv.deriv, hu6, mul_one]
  refine ⟨hprinted_lhs, fun heq ↦ ?_⟩
  rw [hprinted_lhs, hu6, mul_one] at heq
  dsimp only [NAbc] at heq
  have hdI_zero : deriv (canonicalSolarBackground.liouvilleFactor 100 0) 6 = 0 := by
    have h6 : (6 : ℂ) * deriv (canonicalSolarBackground.liouvilleFactor 100 0) 6 = 0 := by
      linear_combination -heq
    exact (mul_eq_zero.mp h6).resolve_left (by norm_num)
  have hlog := canonicalSolarBackground.deriv_liouvilleFactor_div 100 0 (r := 6) (by norm_num)
    (canonicalSolarBackground.F0_mem_slitPlane_of_pos (by norm_num) (by norm_num) hΓ)
    (canonicalSolarBackground.Fell_mem_slitPlane_of_pos 0 (by norm_num) (by norm_num) hΓ)
  have hsh : invScaleHeight (fun t ↦ canonicalSolarBackground.gamma t *
      canonicalSolarBackground.p0 t) 6 = 1 := by
    rw [canonicalSolarBackground.invScaleHeight_gamma_p0_atmo (by change (5 : ℝ) < 6; norm_num)]
    rfl
  rw [hdI_zero, zero_div, hsh] at hlog
  norm_num at hlog

/-- Discrepancy 4a (`sections/3.forward.tex`, `sqrt::def`): omitting the exponent $1/2$ on $|z|$ in
the polar formulas produces expressions whose squares fail to equal $z$ whenever $|z| \ne 0, 1$,
witnessed at $z = 4\mathrm{i}$ where the canonical square roots satisfy
$\sqrt{z}^2 = (z)^{1/2\,2} = z$. -/
theorem errata_sqrt_polar_modulus_missing_half :
    let z : ℂ := (4 : ℂ) * Complex.I
    let literalUpper : ℂ := (‖z‖ : ℂ) * Complex.exp (Complex.I * ((argUpper z / 2 : ℝ) : ℂ))
    let literalPrincipal : ℂ := (‖z‖ : ℂ) * Complex.exp (Complex.I * ((Complex.arg z / 2 : ℝ) : ℂ))
    z ≠ 0 ∧ literalUpper ^ 2 ≠ z ∧ literalPrincipal ^ 2 ≠ z ∧
      sqrtUpper z ^ 2 = z ∧ sqrtPrincipal z ^ 2 = z := by
  intro z literalUpper literalPrincipal
  have hz_norm : ‖z‖ = 4 := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_I, mul_one, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hz_ne : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz_norm; norm_num at hz_norm
  have hnorm_lit : ∀ θ : ℝ, ‖(‖z‖ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = 4 := fun θ ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z), hz_norm,
      mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨hz_ne, fun h ↦ ?_, fun h ↦ ?_, sqrtUpper_sq z, sqrtPrincipal_sq z⟩
  · have hn := congrArg norm h
    rw [norm_pow, hnorm_lit (argUpper z / 2), hz_norm] at hn
    norm_num at hn
  · have hn := congrArg norm h
    rw [norm_pow, hnorm_lit (Complex.arg z / 2), hz_norm] at hn
    norm_num at hn

/-- Discrepancy 4b (`sections/3.forward.tex`, sentence after `NLBC::def`): the claim
$\mathrm{Im}\,\sqrt{z} > 0$ for all $z \in \mathbb{C} \setminus \{0\}$ fails on the positive real
ray $(0, \infty)$, witnessed at $z = 4 \in \mathbb{C} \setminus \{0\}$ where
$\mathrm{Im}\,\sqrt{4} = 0$, whereas $\mathrm{Im}\,\sqrt{z} > 0$ holds sharply on
$\mathbb{C} \setminus [0, \infty)$. -/
theorem errata_im_sqrtUpper_not_pos_on_pos_real :
    (4 : ℂ) ≠ 0 ∧ ¬(0 < (sqrtUpper (4 : ℂ)).im) ∧
      ∀ z : ℂ, ¬(0 ≤ z.re ∧ z.im = 0) → 0 < (sqrtUpper z).im := by
  refine ⟨by norm_num, ?_, fun _ hz ↦ im_sqrtUpper_pos hz⟩
  have h4 : sqrtUpper (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by
    rw [sqrtUpper_eq_sqrtPrincipal_of_im_nonneg (by simp),
      show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, sqrtPrincipal_ofReal_of_nonneg (by norm_num)]
  rw [h4, Complex.ofReal_im]
  exact lt_irrefl 0

/-- Discrepancy 5 (`sections/3.forward.tex`, `signatt::def`): the printed identity
$\mathrm{Im}\,\mathsf{k}_{\mathrm{a}}^2 = 2\mathrm{i}\omega\Gamma$ both includes an extraneous
factor of $\mathrm{i}$ and omits the dimensionless ratio $R_{\mathrm{S}}^2 / c_{\mathrm{a}}^2$.
On `canonicalSolarBackground` at $\omega = 1$, $\mathrm{Im}\,\mathsf{k}_{\mathrm{a}}^2(1) =
40 / 3$, which disagrees with both $2\mathrm{i}\omega\Gamma_{\mathrm{a}}(1)$ and
$2\omega\Gamma_{\mathrm{a}}(1)$. -/
theorem errata_im_ksfAtmoSq_formula :
    0 < canonicalSolarBackground.Gamma_a 1 ∧
      (canonicalSolarBackground.ksfAtmoSq 1).im =
        2 * canonicalSolarBackground.Rsun ^ 2 * 1 * canonicalSolarBackground.Gamma_a 1 /
          canonicalSolarBackground.c_a ^ 2 ∧
      ((canonicalSolarBackground.ksfAtmoSq 1).im : ℂ) ≠
        2 * Complex.I * (1 : ℂ) * (canonicalSolarBackground.Gamma_a 1 : ℂ) ∧
      (canonicalSolarBackground.ksfAtmoSq 1).im ≠
        2 * 1 * canonicalSolarBackground.Gamma_a 1 := by
  have hΓ : canonicalSolarBackground.Gamma_a 1 = 1 := rfl
  have hexact := canonicalSolarBackground.im_ksfAtmoSq_eq 1
  have hval : (canonicalSolarBackground.ksfAtmoSq 1).im = 40 / 3 := by
    rw [hexact, cSB_ca_sq, hΓ]
    change 2 * (1 : ℝ) ^ 2 * 1 * 1 / (3 / 20) = 40 / 3
    norm_num
  refine ⟨by rw [hΓ]; norm_num, hexact, ?_, ?_⟩
  · intro h
    have him := congrArg Complex.im h
    rw [Complex.ofReal_im, hΓ] at him
    simp at him
  · rw [hval, hΓ]
    norm_num

end Papers.arxiv_2401_17080
