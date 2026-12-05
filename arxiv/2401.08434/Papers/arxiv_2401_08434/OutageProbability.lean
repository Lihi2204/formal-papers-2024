module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
L. Yashvanth and Chandra R. Murthy, "Distributed IRSs Always Benefit Every Mobile Operator",
arXiv:2401.08434 (v1), https://arxiv.org/abs/2401.08434, published in IEEE Wireless
Communications Letters (DOI: 10.1109/LWC.2024.3429201). Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Papers.arxiv_2401_08434.ArrayBeamforming

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Outage Probability Analysis for Out-of-Band User Equipments

This module formalizes Section IV of `Yashvanth_WCL2024_1108.tex`, analyzing the instantaneous
channel outage probability at an out-of-band (OOB) user equipment (UE) in the presence of $S$
distributed intelligent reflecting surfaces (IRSs) randomly configured from the OOB UE's viewpoint.

## Main declarations

- `DistributedIRS.IsInOutage`: the instantaneous channel outage predicate $\|h\|^2 \le \rho$
  (`DistributedIRS.isInOutage_def`, `DistributedIRS.isInOutage_apply`,
  `DistributedIRS.isInOutage_iff`, `DistributedIRS.isInOutage_effectiveChannel_multipath_iff`).
- `DistributedIRS.directOutageProb`: the Rayleigh-fading direct-link outage probability
  $1 - e^{-\rho / \beta_d}$ (`DistributedIRS.directOutageProb_def`,
  `DistributedIRS.directOutageProb_apply`, `DistributedIRS.integral_exp_directOutageProb`,
  `DistributedIRS.directOutageProb_pos`, `DistributedIRS.directOutageProb_lt_one`).
- `DistributedIRS.outageIntegral`: the improper integral
  $\mathcal{I}_0(x; c_1, c_2) = \int_{c_1}^{\infty} \exp(-(x / t + t / c_2))\,\mathrm{d}t$
  (`DistributedIRS.outageIntegral_def`, `DistributedIRS.outageIntegral_apply`,
  `DistributedIRS.integrableOn_outageIntegral`, `DistributedIRS.outageIntegral_zero`,
  `DistributedIRS.outageIntegral_ge`, `DistributedIRS.outageIntegral_le`,
  `DistributedIRS.outageIntegral_gt`, `DistributedIRS.outageIntegral_lt`,
  `DistributedIRS.outageIntegral_antitone`, `DistributedIRS.alignedSingleIRSOutage_eq_integral`).
- `DistributedIRS.effectivePaths`, `DistributedIRS.alignedSingleIRSOutageProb`,
  `DistributedIRS.singleIRSOutageFactor`: the effective aligned path count
  $\bar{L} = \min\{L, M\}$, the conditional single-IRS aligned outage probability, and the
  single-IRS outage factor $\mathrm{P}_0$ (`DistributedIRS.singleIRSOutageFactor_eq_totalProb`,
  `DistributedIRS.alignedSingleIRSOutageProb_pos`,
  `DistributedIRS.alignedSingleIRSOutageProb_lt_directOutageProb`,
  `DistributedIRS.singleIRSOutageFactor_pos`,
  `DistributedIRS.singleIRSOutageFactor_lt_directOutageProb`,
  `DistributedIRS.singleIRSOutageFactor_lt_one`).
- `DistributedIRS.outageProbPaper`, `DistributedIRS.independentBranchOutageProb`: the multi-IRS
  outage formula $(1 - e^{-\rho / \beta_d})\mathrm{P}_0^S$ from Eq. `(21)` and the $S$-branch
  diversity product $\mathrm{P}_0^S$, together with strict positivity, upper bound $< 1$, strict
  exponential decrease in $S$, and convergence to $0$ as $S \to \infty$
  (`DistributedIRS.outageProbPaper_pos`, `DistributedIRS.outageProbPaper_lt_one`,
  `DistributedIRS.outageProbPaper_strictAnti`, `DistributedIRS.tendsto_outageProbPaper_atTop`,
  `DistributedIRS.independentBranchOutageProb_strictAnti`,
  `DistributedIRS.tendsto_independentBranchOutageProb_atTop`).
- `DistributedIRS.alignedMultiIRSOutageProb`, `DistributedIRS.exactBinomialOutageProb`,
  `DistributedIRS.erratum_thm2_eq21_single_IRS_ne`,
  `DistributedIRS.erratum_thm2_eq22_no_alignment_lower_bound`: the exact binomial total-probability
  outage law over $B \sim \mathrm{Bin}(S, \bar{L}/M)$ and formal verification of the discrepancy
  between Eqs. `(21)`--`(22)` and Eq. `(23)`.

## Source correspondence

- Specification file: `Yashvanth_WCL2024_1108.tex`
- Eq. `(20)` (Section IV, lines 263--268): `DistributedIRS.IsInOutage`,
  `DistributedIRS.isInOutage_effectiveChannel_multipath_iff`.
- Theorem 2 (`\label{thm_outage_prob_OOB_UE}`), Eq. `(21)` (`\label{eqn_outage_prob_OOB_UE}`), and
  lines 280--283: `DistributedIRS.outageIntegral`, `DistributedIRS.effectivePaths`,
  `DistributedIRS.alignedSingleIRSOutageProb`, `DistributedIRS.singleIRSOutageFactor`,
  `DistributedIRS.outageProbPaper`, `DistributedIRS.independentBranchOutageProb`,
  `DistributedIRS.outageProbPaper_pos`, `DistributedIRS.outageProbPaper_lt_one`,
  `DistributedIRS.outageProbPaper_strictAnti`, `DistributedIRS.tendsto_outageProbPaper_atTop`.
- Proof of Theorem 2, Eq. `(24)` (`\label{eq_outage_prob_template_eqn}`), Eq. `(25)` (lines
  296--300), and line 301: `DistributedIRS.directOutageProb`,
  `DistributedIRS.integral_exp_directOutageProb`,
  `DistributedIRS.alignedSingleIRSOutage_eq_integral`,
  `DistributedIRS.alignedSingleIRSOutageProb_eq_integral`,
  `DistributedIRS.singleIRSOutageFactor_eq_totalProb`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2401_08434

namespace DistributedIRS

/-! ### Outage Event and Direct-Link Exponential Outage Probability -/

/-- The instantaneous channel outage event $\|h\|^2 \le \rho$ for a complex baseband scalar
effective channel $h \in \mathbb{C}$ at power threshold $\rho \in \mathbb{R}$. -/
def IsInOutage (h : ℂ) (ρ : ℝ) : Prop := ‖h‖ ^ 2 ≤ ρ

/-- Definitional unfolding of `DistributedIRS.IsInOutage`. -/
theorem isInOutage_def (h : ℂ) (ρ : ℝ) : IsInOutage h ρ = (‖h‖ ^ 2 ≤ ρ) := rfl

@[simp]
theorem isInOutage_apply (h : ℂ) (ρ : ℝ) : IsInOutage h ρ ↔ ‖h‖ ^ 2 ≤ ρ := Iff.rfl

/-- Characterization of `DistributedIRS.IsInOutage` as the squared-norm threshold inequality
$\|h\|^2 \le \rho$. -/
theorem isInOutage_iff (h : ℂ) (ρ : ℝ) : IsInOutage h ρ ↔ ‖h‖ ^ 2 ≤ ρ := Iff.rfl

/-- For the multipath out-of-band cascaded effective channel, the outage event
`DistributedIRS.IsInOutage` unfolds to the exact multipath outage condition of Eq. `(20)`. -/
theorem isInOutage_effectiveChannel_multipath_iff (hd : ℂ) (ρ : ℝ) {S M L₁ L₂ : ℕ}
    (hM : 0 < M) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (γ₁ : Fin S → Fin L₁ → ℂ) (γ₂ : Fin S → Fin L₂ → ℂ)
    (φ : Fin S → Fin L₁ → ℝ) (ψ : Fin S → Fin L₂ → ℝ) (θ : Fin S → Fin M → ℂ) :
    IsInOutage
      (effectiveChannel hd
        (fun s ↦ svChannel M L₁ (γ₁ s) (φ s))
        (fun s ↦ svChannel M L₂ (γ₂ s) (ψ s)) θ) ρ ↔
      ‖hd + ((M : ℂ) / Real.sqrt (L₁ * L₂ : ℕ)) *
        ∑ s : Fin S, ∑ p : Fin L₁ × Fin L₂,
          γ₁ s p.1 * γ₂ s p.2 * (star (normArrayVec M (φ s p.1 + ψ s p.2)) ⬝ᵥ θ s)‖ ^ 2 ≤ ρ := by
  rw [isInOutage_apply, effectiveChannel_multipath hd hM hL₁ hL₂]

/-- The direct-link outage probability $\mathsf{Pr}(|h_{d,q}|^2 \le \rho) = 1 - e^{-\rho / \beta_d}$
for a Rayleigh-fading direct channel $h_{d,q} \sim \mathcal{CN}(0, \beta_d)$ whose squared magnitude
$|h_{d,q}|^2$ is exponentially distributed with mean $\beta_d$. -/
noncomputable def directOutageProb (ρ βd : ℝ) : ℝ := 1 - Real.exp (-ρ / βd)

/-- Definitional unfolding of `DistributedIRS.directOutageProb`. -/
theorem directOutageProb_def (ρ βd : ℝ) : directOutageProb ρ βd = 1 - Real.exp (-ρ / βd) := rfl

@[simp]
theorem directOutageProb_apply (ρ βd : ℝ) : directOutageProb ρ βd = 1 - Real.exp (-ρ / βd) := rfl

/-- At threshold $\rho = 0$, the direct-link outage probability vanishes. -/
theorem directOutageProb_zero (βd : ℝ) : directOutageProb 0 βd = 0 := by simp

/-- The integral of the exponential probability density $\beta_d^{-1} e^{-x / \beta_d}$ over
$(0, \rho]$ equals `DistributedIRS.directOutageProb ρ βd` when $0 \le \rho$. -/
theorem integral_exp_directOutageProb {ρ βd : ℝ} (hρ : 0 ≤ ρ) :
    ∫ x in Set.Ioc (0 : ℝ) ρ, βd⁻¹ * Real.exp (-x / βd) = directOutageProb ρ βd := by
  rw [← intervalIntegral.integral_of_le hρ]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) ρ,
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-t / βd)) (βd⁻¹ * Real.exp (-x / βd)) x := fun x _ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ -t / βd) (-βd⁻¹) x := by
      simpa [neg_div, div_eq_inv_mul] using (hasDerivAt_id x).neg.div_const βd
    convert hd.exp.neg using 1; ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ βd⁻¹ * Real.exp (-x / βd)) volume 0 ρ :=
    Continuous.intervalIntegrable (by fun_prop) 0 ρ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [directOutageProb_apply, sub_eq_add_neg, add_comm]

/-- For $0 \le \rho$ and $0 < \beta_d$, the direct-link outage probability is non-negative. -/
theorem directOutageProb_nonneg {ρ βd : ℝ} (hρ : 0 ≤ ρ) (hβd : 0 < βd) :
    0 ≤ directOutageProb ρ βd := by
  rw [directOutageProb_apply, sub_nonneg, Real.exp_le_one_iff, div_le_iff₀ hβd, zero_mul,
    neg_nonpos]
  exact hρ

/-- For $0 < \rho$ and $0 < \beta_d$, the direct-link outage probability is strictly positive. -/
theorem directOutageProb_pos {ρ βd : ℝ} (hρ : 0 < ρ) (hβd : 0 < βd) :
    0 < directOutageProb ρ βd := by
  rw [directOutageProb_apply, sub_pos, Real.exp_lt_one_iff, div_lt_iff₀ hβd, zero_mul, neg_lt_zero]
  exact hρ

/-- For all real parameters $\rho$ and $\beta_d$, the direct-link outage probability is strictly
less than $1$. -/
theorem directOutageProb_lt_one (ρ βd : ℝ) : directOutageProb ρ βd < 1 := by
  rw [directOutageProb_apply, sub_lt_self_iff]; exact Real.exp_pos _

/-- The direct-link outage probability is monotone increasing in the outage threshold $\rho$ for
$0 < \beta_d$. -/
theorem directOutageProb_mono {ρ₁ ρ₂ βd : ℝ} (hρ : ρ₁ ≤ ρ₂) (hβd : 0 < βd) :
    directOutageProb ρ₁ βd ≤ directOutageProb ρ₂ βd := by
  rw [directOutageProb_apply, directOutageProb_apply]; gcongr

/-! ### The Outage Integral $\mathcal{I}_0(x; c_1, c_2)$ -/

/-- The outage integral
$\mathcal{I}_0(x; c_1, c_2) = \int_{c_1}^{\infty} \exp(-(x / t + t / c_2))\,\mathrm{d}t$
appearing in Theorem 2. -/
noncomputable def outageIntegral (x c₁ c₂ : ℝ) : ℝ :=
  ∫ t in Set.Ioi c₁, Real.exp (-(x / t + t / c₂))

/-- Definitional unfolding of `DistributedIRS.outageIntegral`. -/
theorem outageIntegral_def (x c₁ c₂ : ℝ) :
    outageIntegral x c₁ c₂ = ∫ t in Set.Ioi c₁, Real.exp (-(x / t + t / c₂)) := rfl

@[simp]
theorem outageIntegral_apply (x c₁ c₂ : ℝ) :
    outageIntegral x c₁ c₂ = ∫ t in Set.Ioi c₁, Real.exp (-(x / t + t / c₂)) := rfl

private lemma integrableOn_exp_neg_div_Ioi (c₁ : ℝ) {c₂ : ℝ} (hc₂ : 0 < c₂) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t / c₂)) (Set.Ioi c₁) volume := by
  have heq : (fun t : ℝ ↦ Real.exp (-t / c₂)) = (fun t : ℝ ↦ Real.exp (-c₂⁻¹ * t)) := by
    ext t; congr 1; ring
  rw [heq]
  exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hc₂)) c₁

private lemma integral_exp_neg_div_Ioi (c₁ : ℝ) {c₂ : ℝ} (hc₂ : 0 < c₂) :
    ∫ t in Set.Ioi c₁, Real.exp (-t / c₂) = c₂ * Real.exp (-c₁ / c₂) := by
  have heq : (fun t : ℝ ↦ Real.exp (-t / c₂)) = (fun t : ℝ ↦ Real.exp (-c₂⁻¹ * t)) := by
    ext t; congr 1; ring
  rw [heq, integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hc₂)) c₁]
  have harg : -c₂⁻¹ * c₁ = -c₁ / c₂ := by ring
  rw [harg, neg_div_neg_eq, div_inv_eq_mul, mul_comm]

/-- For $0 \le x$, $0 < c_1$, and $0 < c_2$, the integrand
$t \mapsto \exp(-(x / t + t / c_2))$ is Bochner integrable on $(c_1, \infty)$. -/
theorem integrableOn_outageIntegral {x c₁ c₂ : ℝ} (hx : 0 ≤ x) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(x / t + t / c₂))) (Set.Ioi c₁) volume := by
  refine (integrableOn_exp_neg_div_Ioi c₁ hc₂).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _)), Real.exp_le_exp, neg_div]
  linarith [div_nonneg hx (le_of_lt (hc₁.trans ht))]

/-- At $x = 0$, the outage integral evaluates explicitly to
$\mathcal{I}_0(0; c_1, c_2) = c_2 e^{-c_1 / c_2}$ for $0 < c_2$. -/
theorem outageIntegral_zero (c₁ : ℝ) {c₂ : ℝ} (hc₂ : 0 < c₂) :
    outageIntegral 0 c₁ c₂ = c₂ * Real.exp (-c₁ / c₂) := by
  rw [outageIntegral_apply]
  have heq : (fun t : ℝ ↦ Real.exp (-(0 / t + t / c₂))) = (fun t : ℝ ↦ Real.exp (-t / c₂)) := by
    ext t; congr 1; ring
  rw [heq, integral_exp_neg_div_Ioi c₁ hc₂]

/-- Upper bound on the outage integral: for $0 \le x$, $0 < c_1$, and $0 < c_2$,
$\mathcal{I}_0(x; c_1, c_2) \le c_2 e^{-c_1 / c_2}$. -/
theorem outageIntegral_le {x c₁ c₂ : ℝ} (hx : 0 ≤ x) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    outageIntegral x c₁ c₂ ≤ c₂ * Real.exp (-c₁ / c₂) := by
  rw [outageIntegral_apply, ← integral_exp_neg_div_Ioi c₁ hc₂]
  refine setIntegral_mono_on (integrableOn_outageIntegral hx hc₁ hc₂)
    (integrableOn_exp_neg_div_Ioi c₁ hc₂) measurableSet_Ioi fun t ht ↦ ?_
  rw [Real.exp_le_exp, neg_div]
  linarith [div_nonneg hx (le_of_lt (hc₁.trans ht))]

/-- Lower bound on the outage integral: for $0 \le x$, $0 < c_1$, and $0 < c_2$,
$c_2 e^{-c_1 / c_2} e^{-x / c_1} \le \mathcal{I}_0(x; c_1, c_2)$. -/
theorem outageIntegral_ge {x c₁ c₂ : ℝ} (hx : 0 ≤ x) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    c₂ * Real.exp (-c₁ / c₂) * Real.exp (-x / c₁) ≤ outageIntegral x c₁ c₂ := by
  rw [outageIntegral_apply, mul_comm (c₂ * Real.exp (-c₁ / c₂)),
    ← integral_exp_neg_div_Ioi c₁ hc₂, ← integral_const_mul]
  refine setIntegral_mono_on ((integrableOn_exp_neg_div_Ioi c₁ hc₂).const_mul _)
    (integrableOn_outageIntegral hx hc₁ hc₂) measurableSet_Ioi fun t ht ↦ ?_
  rw [← Real.exp_add, Real.exp_le_exp, neg_div, neg_div]
  linarith [div_le_div_of_nonneg_left hx hc₁ (le_of_lt ht)]

/-- For $0 \le x$, $0 < c_1$, and $0 < c_2$, the outage integral $\mathcal{I}_0(x; c_1, c_2)$ is
strictly positive. -/
theorem outageIntegral_pos {x c₁ c₂ : ℝ} (hx : 0 ≤ x) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    0 < outageIntegral x c₁ c₂ :=
  lt_of_lt_of_le (by positivity) (outageIntegral_ge hx hc₁ hc₂)

/-- The outage integral $\mathcal{I}_0(x; c_1, c_2)$ is antitone in $x$ on $[0, \infty)$ for
$0 < c_1$ and $0 < c_2$. -/
theorem outageIntegral_antitone {x₁ x₂ c₁ c₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    outageIntegral x₂ c₁ c₂ ≤ outageIntegral x₁ c₁ c₂ := by
  rw [outageIntegral_apply, outageIntegral_apply]
  refine setIntegral_mono_on (integrableOn_outageIntegral (hx₁.trans hx) hc₁ hc₂)
    (integrableOn_outageIntegral hx₁ hc₁ hc₂) measurableSet_Ioi fun t ht ↦ ?_
  rw [Real.exp_le_exp]
  linarith [div_le_div_of_nonneg_right hx (le_of_lt (hc₁.trans ht))]

/-- Strict lower bound on the outage integral: for $0 < x$, $0 < c_1$, and $0 < c_2$,
$c_2 e^{-c_1 / c_2} e^{-x / c_1} < \mathcal{I}_0(x; c_1, c_2)$. -/
theorem outageIntegral_gt {x c₁ c₂ : ℝ} (hx : 0 < x) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    c₂ * Real.exp (-c₁ / c₂) * Real.exp (-x / c₁) < outageIntegral x c₁ c₂ := by
  let a : ℝ := c₁ + c₂
  have hca : c₁ < a := lt_add_of_pos_right c₁ hc₂
  have ha_pos : 0 < a := hc₁.trans hca
  have hunion : Set.Ioi c₁ = Set.Ioc c₁ a ∪ Set.Ioi a := (Set.Ioc_union_Ioi_eq_Ioi hca.le).symm
  have hdisj : Disjoint (Set.Ioc c₁ a) (Set.Ioi a) := Set.Ioc_disjoint_Ioi le_rfl
  let f : ℝ → ℝ := fun t ↦ Real.exp (-x / c₁) * Real.exp (-t / c₂)
  let g : ℝ → ℝ := fun t ↦ Real.exp (-(x / t + t / c₂))
  have hf_int : IntegrableOn f (Set.Ioi c₁) volume :=
    (integrableOn_exp_neg_div_Ioi c₁ hc₂).const_mul _
  have hg_int : IntegrableOn g (Set.Ioi c₁) volume := integrableOn_outageIntegral hx.le hc₁ hc₂
  have hf_split : ∫ t in Set.Ioi c₁, f t =
      (∫ t in Set.Ioc c₁ a, f t) + ∫ t in Set.Ioi a, f t := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hf_int.mono_set Set.Ioc_subset_Ioi_self) (hf_int.mono_set (Set.Ioi_subset_Ioi hca.le))]
  have hg_split : outageIntegral x c₁ c₂ =
      (∫ t in Set.Ioc c₁ a, g t) + ∫ t in Set.Ioi a, g t := by
    rw [outageIntegral_apply, hunion, setIntegral_union hdisj measurableSet_Ioi
      (hg_int.mono_set Set.Ioc_subset_Ioi_self) (hg_int.mono_set (Set.Ioi_subset_Ioi hca.le))]
  have h_lhs : c₂ * Real.exp (-c₁ / c₂) * Real.exp (-x / c₁) = ∫ t in Set.Ioi c₁, f t := by
    dsimp [f]; rw [integral_const_mul, integral_exp_neg_div_Ioi c₁ hc₂, mul_comm]
  have h_Ioc : ∫ t in Set.Ioc c₁ a, f t ≤ ∫ t in Set.Ioc c₁ a, g t := by
    refine setIntegral_mono_on (hf_int.mono_set Set.Ioc_subset_Ioi_self)
      (hg_int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht ↦ ?_
    dsimp [f, g]; rw [← Real.exp_add, Real.exp_le_exp, neg_div, neg_div]
    linarith [div_le_div_of_nonneg_left hx.le hc₁ (le_of_lt ht.1)]
  have h_Ioi : ∫ t in Set.Ioi a, f t < ∫ t in Set.Ioi a, g t := by
    have hf_a : ∫ t in Set.Ioi a, f t = Real.exp (-x / c₁) * (c₂ * Real.exp (-a / c₂)) := by
      dsimp [f]; rw [integral_const_mul, integral_exp_neg_div_Ioi a hc₂]
    have hg_a : Real.exp (-x / a) * (c₂ * Real.exp (-a / c₂)) ≤ ∫ t in Set.Ioi a, g t := by
      rw [← integral_exp_neg_div_Ioi a hc₂, ← integral_const_mul]
      refine setIntegral_mono_on ((integrableOn_exp_neg_div_Ioi a hc₂).const_mul _)
        (hg_int.mono_set (Set.Ioi_subset_Ioi hca.le)) measurableSet_Ioi fun t ht ↦ ?_
      dsimp [g]; rw [← Real.exp_add, Real.exp_le_exp, neg_div, neg_div]
      linarith [div_le_div_of_nonneg_left hx.le ha_pos (le_of_lt (Set.mem_Ioi.mp ht))]
    have hlt_exp : Real.exp (-x / c₁) < Real.exp (-x / a) := by
      rw [Real.exp_lt_exp, neg_div, neg_div, neg_lt_neg_iff]
      exact div_lt_div_of_pos_left hx hc₁ hca
    exact lt_of_lt_of_le
      (by rw [hf_a]; exact mul_lt_mul_of_pos_right hlt_exp (mul_pos hc₂ (Real.exp_pos _))) hg_a
  rw [h_lhs, hf_split, hg_split]
  exact add_lt_add_of_le_of_lt h_Ioc h_Ioi

/-- Strict upper bound on the outage integral: for $0 < x$, $0 < c_1$, and $0 < c_2$,
$\mathcal{I}_0(x; c_1, c_2) < c_2 e^{-c_1 / c_2}$. -/
theorem outageIntegral_lt {x c₁ c₂ : ℝ} (hx : 0 < x) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    outageIntegral x c₁ c₂ < c₂ * Real.exp (-c₁ / c₂) := by
  let a : ℝ := c₁ + c₂
  have hca : c₁ < a := lt_add_of_pos_right c₁ hc₂
  have ha_pos : 0 < a := hc₁.trans hca
  have hunion : Set.Ioi c₁ = Set.Ioc c₁ a ∪ Set.Ioi a := (Set.Ioc_union_Ioi_eq_Ioi hca.le).symm
  have hdisj : Disjoint (Set.Ioc c₁ a) (Set.Ioi a) := Set.Ioc_disjoint_Ioi le_rfl
  let g : ℝ → ℝ := fun t ↦ Real.exp (-(x / t + t / c₂))
  let h : ℝ → ℝ := fun t ↦ Real.exp (-t / c₂)
  have hg_int : IntegrableOn g (Set.Ioi c₁) volume := integrableOn_outageIntegral hx.le hc₁ hc₂
  have hh_int : IntegrableOn h (Set.Ioi c₁) volume := integrableOn_exp_neg_div_Ioi c₁ hc₂
  have hg_split : outageIntegral x c₁ c₂ =
      (∫ t in Set.Ioc c₁ a, g t) + ∫ t in Set.Ioi a, g t := by
    rw [outageIntegral_apply, hunion, setIntegral_union hdisj measurableSet_Ioi
      (hg_int.mono_set Set.Ioc_subset_Ioi_self) (hg_int.mono_set (Set.Ioi_subset_Ioi hca.le))]
  have hh_split : c₂ * Real.exp (-c₁ / c₂) =
      (∫ t in Set.Ioc c₁ a, h t) + ∫ t in Set.Ioi a, h t := by
    rw [← integral_exp_neg_div_Ioi c₁ hc₂, hunion, setIntegral_union hdisj measurableSet_Ioi
      (hh_int.mono_set Set.Ioc_subset_Ioi_self) (hh_int.mono_set (Set.Ioi_subset_Ioi hca.le))]
  have h_Ioi : ∫ t in Set.Ioi a, g t ≤ ∫ t in Set.Ioi a, h t := by
    refine setIntegral_mono_on (hg_int.mono_set (Set.Ioi_subset_Ioi hca.le))
      (hh_int.mono_set (Set.Ioi_subset_Ioi hca.le)) measurableSet_Ioi fun t ht ↦ ?_
    dsimp [g, h]; rw [Real.exp_le_exp, neg_div]
    linarith [div_nonneg hx.le (le_of_lt (ha_pos.trans ht))]
  have h_Ioc_pos : 0 < ∫ t in Set.Ioc c₁ a, h t := by
    have hsub : ∫ t in Set.Ioc c₁ a, h t =
        c₂ * Real.exp (-c₁ / c₂) - c₂ * Real.exp (-a / c₂) := by
      linarith [hh_split, integral_exp_neg_div_Ioi a hc₂]
    rw [hsub, sub_pos]
    refine mul_lt_mul_of_pos_left ?_ hc₂
    rw [Real.exp_lt_exp, neg_div, neg_div, neg_lt_neg_iff]
    exact (div_lt_div_iff_of_pos_right hc₂).mpr hca
  have h_Ioc : ∫ t in Set.Ioc c₁ a, g t < ∫ t in Set.Ioc c₁ a, h t := by
    have hle : ∫ t in Set.Ioc c₁ a, g t ≤ Real.exp (-x / a) * ∫ t in Set.Ioc c₁ a, h t := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hg_int.mono_set Set.Ioc_subset_Ioi_self)
        ((hh_int.mono_set Set.Ioc_subset_Ioi_self).const_mul _) measurableSet_Ioc fun t ht ↦ ?_
      dsimp [g, h]; rw [← Real.exp_add, Real.exp_le_exp, neg_div, neg_div]
      linarith [div_le_div_of_nonneg_left hx.le (hc₁.trans ht.1) ht.2]
    have hexp_lt : Real.exp (-x / a) < 1 := by
      rw [Real.exp_lt_one_iff, div_lt_iff₀ ha_pos, zero_mul, neg_lt_zero]; exact hx
    exact lt_of_le_of_lt hle (by simpa using mul_lt_mul_of_pos_right hexp_lt h_Ioc_pos)
  rw [hg_split, hh_split]
  exact add_lt_add_of_lt_of_le h_Ioc h_Ioi

private lemma integral_comp_add_left_Ioi (g : ℝ → ℝ) (a c : ℝ) :
    ∫ x in Set.Ioi a, g (c + x) = ∫ x in Set.Ioi (c + a), g x := by
  have hA : MeasurableEmbedding fun x : ℝ ↦ c + x :=
    (Homeomorph.addLeft c).isClosedEmbedding.measurableEmbedding
  have h := hA.setIntegral_map (μ := volume) g (Set.Ioi (c + a))
  rw [map_add_left_eq_self] at h
  simpa [Set.preimage_const_add_Ioi] using h.symm

private lemma integral_comp_add_mul_Ioi (g : ℝ → ℝ) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : 0 < c₂) :
    ∫ x in Set.Ioi (0 : ℝ), g (c₁ + c₂ * x) = c₂⁻¹ * ∫ t in Set.Ioi c₁, g t := by
  rw [integral_comp_mul_left_Ioi (fun u ↦ g (c₁ + u)) 0 hc₂, mul_zero, smul_eq_mul,
    integral_comp_add_left_Ioi g 0 c₁, add_zero]

/-- Conditional Rayleigh-mixture integral identity (from [12, Appendix C], cited on line 301):
for $0 \le \rho$, $0 < c_1$, and $0 < c_2$, averaging the conditional outage probability
$1 - \exp(-\rho / (c_1 + c_2 g))$ against the unit-mean exponential density $e^{-g}$ on
$(0, \infty)$ yields $1 - \frac{e^{c_1 / c_2}}{c_2} \mathcal{I}_0(\rho; c_1, c_2)$. -/
theorem alignedSingleIRSOutage_eq_integral {ρ c₁ c₂ : ℝ}
    (hρ : 0 ≤ ρ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∫ g in Set.Ioi (0 : ℝ), (1 - Real.exp (-ρ / (c₁ + c₂ * g))) * Real.exp (-g) =
      1 - (Real.exp (c₁ / c₂) / c₂) * outageIntegral ρ c₁ c₂ := by
  have hint1 : IntegrableOn (fun g : ℝ ↦ Real.exp (-g)) (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_exp_neg_Ioi 0
  have hint2 : IntegrableOn (fun g : ℝ ↦ Real.exp (-ρ / (c₁ + c₂ * g)) * Real.exp (-g))
      (Set.Ioi (0 : ℝ)) volume := by
    refine hint1.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
    have hdenom : 0 < c₁ + c₂ * g := add_pos hc₁ (mul_pos hc₂ hg)
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp_le : Real.exp (-ρ / (c₁ + c₂ * g)) ≤ 1 := by
      rw [Real.exp_le_one_iff, div_le_iff₀ hdenom, zero_mul, neg_nonpos]; exact hρ
    exact mul_le_of_le_one_left (le_of_lt (Real.exp_pos _)) hexp_le
  have hsub_eq : (fun g : ℝ ↦ (1 - Real.exp (-ρ / (c₁ + c₂ * g))) * Real.exp (-g)) =
      (fun g : ℝ ↦ Real.exp (-g) - Real.exp (-ρ / (c₁ + c₂ * g)) * Real.exp (-g)) := by
    ext g; ring
  rw [hsub_eq, integral_sub hint1 hint2, integral_exp_neg_Ioi_zero]
  congr 1
  have hrew : ∀ g : ℝ, Real.exp (-ρ / (c₁ + c₂ * g)) * Real.exp (-g) =
      Real.exp (c₁ / c₂) * Real.exp (-(ρ / (c₁ + c₂ * g) + (c₁ + c₂ * g) / c₂)) := fun g ↦ by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    rw [add_div, mul_div_cancel_left₀ g (ne_of_gt hc₂), neg_div]; ring
  simp_rw [hrew]
  rw [integral_const_mul,
    integral_comp_add_mul_Ioi (fun t ↦ Real.exp (-(ρ / t + t / c₂))) c₁ hc₂,
    outageIntegral_apply]
  ring

/-! ### Single-IRS Aligned Outage Probability and Single-IRS Factor $\mathrm{P}_0$ -/

/-- The effective number of resolvable paths $\bar{L} \triangleq \min\{L, M\}$ that can align with
an $M$-element IRS. -/
def effectivePaths (L M : ℕ) : ℕ := min L M

/-- Definitional unfolding of `DistributedIRS.effectivePaths`. -/
theorem effectivePaths_def (L M : ℕ) : effectivePaths L M = min L M := rfl

@[simp]
theorem effectivePaths_apply (L M : ℕ) : effectivePaths L M = min L M := rfl

/-- When $0 < L$ and $0 < M$, the effective path count $\bar{L} = \min\{L, M\}$ is positive. -/
theorem effectivePaths_pos {L M : ℕ} (hL : 0 < L) (hM : 0 < M) : 0 < effectivePaths L M :=
  lt_min hL hM

/-- The effective path count $\bar{L}$ is at most $L$. -/
theorem effectivePaths_le_left (L M : ℕ) : effectivePaths L M ≤ L := min_le_left L M

/-- The effective path count $\bar{L}$ is at most $M$. -/
theorem effectivePaths_le_right (L M : ℕ) : effectivePaths L M ≤ M := min_le_right L M

/-- When $M \le L$, the effective path count equals $M$. -/
theorem effectivePaths_eq_right {L M : ℕ} (hML : M ≤ L) : effectivePaths L M = M :=
  min_eq_right hML

/-- The conditional outage probability
$\mathsf{Pr}(|h_{d,q} + (M / \sqrt{\bar{L}})\gamma^{\ell^*}_{Y,1,q}|^2 \le \rho) =
1 - \frac{\bar{L} e^{\bar{L}\beta_d / (M^2\beta_r)}}{M^2\beta_r}
\mathcal{I}_0(\rho; \beta_d, \frac{M^2}{\bar{L}}\beta_r)$
at an out-of-band UE when a single IRS aligns with one of its paths. -/
noncomputable def alignedSingleIRSOutageProb (L M : ℕ) (ρ βd βr : ℝ) : ℝ :=
  let Lbar : ℝ := effectivePaths L M
  1 - (Lbar * Real.exp (Lbar * βd / ((M : ℝ) ^ 2 * βr)) / ((M : ℝ) ^ 2 * βr)) *
    outageIntegral ρ βd ((M : ℝ) ^ 2 / Lbar * βr)

/-- Definitional unfolding of `DistributedIRS.alignedSingleIRSOutageProb`. -/
theorem alignedSingleIRSOutageProb_def (L M : ℕ) (ρ βd βr : ℝ) :
    alignedSingleIRSOutageProb L M ρ βd βr =
      1 - ((effectivePaths L M : ℝ) *
        Real.exp ((effectivePaths L M : ℝ) * βd / ((M : ℝ) ^ 2 * βr)) /
          ((M : ℝ) ^ 2 * βr)) *
        outageIntegral ρ βd ((M : ℝ) ^ 2 / (effectivePaths L M : ℝ) * βr) := rfl

@[simp]
theorem alignedSingleIRSOutageProb_apply (L M : ℕ) (ρ βd βr : ℝ) :
    alignedSingleIRSOutageProb L M ρ βd βr =
      1 - ((effectivePaths L M : ℝ) *
        Real.exp ((effectivePaths L M : ℝ) * βd / ((M : ℝ) ^ 2 * βr)) /
          ((M : ℝ) ^ 2 * βr)) *
        outageIntegral ρ βd ((M : ℝ) ^ 2 / (effectivePaths L M : ℝ) * βr) := rfl

private lemma alignedSingleIRSOutageProb_coeff_eq {L M : ℕ} {βd βr : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hβr : 0 < βr) :
    (effectivePaths L M : ℝ) * Real.exp ((effectivePaths L M : ℝ) * βd / ((M : ℝ) ^ 2 * βr)) /
      ((M : ℝ) ^ 2 * βr) =
    Real.exp (βd / ((M : ℝ) ^ 2 / (effectivePaths L M : ℝ) * βr)) /
      ((M : ℝ) ^ 2 / (effectivePaths L M : ℝ) * βr) := by
  have hLbar : (0 : ℝ) < effectivePaths L M := Nat.cast_pos.mpr (effectivePaths_pos hL hM)
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have harg : (effectivePaths L M : ℝ) * βd / ((M : ℝ) ^ 2 * βr) =
      βd / ((M : ℝ) ^ 2 / (effectivePaths L M : ℝ) * βr) := by field_simp
  rw [harg]
  field_simp

/-- Integral representation of `DistributedIRS.alignedSingleIRSOutageProb` as the exponential
mixture of conditional Rayleigh outage probabilities with reflected path scale
$c_2 = (M^2 / \bar{L})\beta_r$. -/
theorem alignedSingleIRSOutageProb_eq_integral {L M : ℕ} {ρ βd βr : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hρ : 0 ≤ ρ) (hβd : 0 < βd) (hβr : 0 < βr) :
    alignedSingleIRSOutageProb L M ρ βd βr =
      ∫ g in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-ρ / (βd + ((M : ℝ) ^ 2 / (effectivePaths L M : ℝ) * βr) * g))) *
          Real.exp (-g) := by
  have hLbar : (0 : ℝ) < effectivePaths L M := Nat.cast_pos.mpr (effectivePaths_pos hL hM)
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hc₂ : 0 < (M : ℝ) ^ 2 / (effectivePaths L M : ℝ) * βr := by positivity
  rw [alignedSingleIRSOutage_eq_integral hρ hβd hc₂, alignedSingleIRSOutageProb_apply,
    alignedSingleIRSOutageProb_coeff_eq hL hM hβr]

/-- For $0 < L$, $0 < M$, $0 < \rho$, $0 < \beta_d$, and $0 < \beta_r$, the aligned single-IRS
outage probability is strictly positive. -/
theorem alignedSingleIRSOutageProb_pos {L M : ℕ} {ρ βd βr : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hρ : 0 < ρ) (hβd : 0 < βd) (hβr : 0 < βr) :
    0 < alignedSingleIRSOutageProb L M ρ βd βr := by
  have hLbar : (0 : ℝ) < effectivePaths L M := Nat.cast_pos.mpr (effectivePaths_pos hL hM)
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let c₂ : ℝ := (M : ℝ) ^ 2 / (effectivePaths L M : ℝ) * βr
  have hc₂ : 0 < c₂ := by positivity
  have hlt := outageIntegral_lt hρ hβd hc₂
  rw [alignedSingleIRSOutageProb_apply, sub_pos, alignedSingleIRSOutageProb_coeff_eq hL hM hβr]
  change (Real.exp (βd / c₂) / c₂) * outageIntegral ρ βd c₂ < 1
  have hpos_coeff : 0 < Real.exp (βd / c₂) / c₂ := by positivity
  calc
    (Real.exp (βd / c₂) / c₂) * outageIntegral ρ βd c₂
      < (Real.exp (βd / c₂) / c₂) * (c₂ * Real.exp (-βd / c₂)) :=
        mul_lt_mul_of_pos_left hlt hpos_coeff
    _ = (c₂⁻¹ * c₂) * (Real.exp (βd / c₂) * Real.exp (-βd / c₂)) := by ring
    _ = 1 := by
        rw [inv_mul_cancel₀ (ne_of_gt hc₂), one_mul, neg_div, ← Real.exp_add, add_neg_cancel,
          Real.exp_zero]

/-- An aligned IRS strictly reduces the outage probability compared to the direct link alone:
for $0 < L$, $0 < M$, $0 < \rho$, $0 < \beta_d$, and $0 < \beta_r$,
`alignedSingleIRSOutageProb L M ρ βd βr < directOutageProb ρ βd`. -/
theorem alignedSingleIRSOutageProb_lt_directOutageProb {L M : ℕ} {ρ βd βr : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hρ : 0 < ρ) (hβd : 0 < βd) (hβr : 0 < βr) :
    alignedSingleIRSOutageProb L M ρ βd βr < directOutageProb ρ βd := by
  have hLbar : (0 : ℝ) < effectivePaths L M := Nat.cast_pos.mpr (effectivePaths_pos hL hM)
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let c₂ : ℝ := (M : ℝ) ^ 2 / (effectivePaths L M : ℝ) * βr
  have hc₂ : 0 < c₂ := by positivity
  have hgt := outageIntegral_gt hρ hβd hc₂
  rw [alignedSingleIRSOutageProb_apply, directOutageProb_apply, sub_lt_sub_iff_left,
    alignedSingleIRSOutageProb_coeff_eq hL hM hβr]
  change Real.exp (-ρ / βd) < (Real.exp (βd / c₂) / c₂) * outageIntegral ρ βd c₂
  have hpos_coeff : 0 < Real.exp (βd / c₂) / c₂ := by positivity
  calc
    Real.exp (-ρ / βd)
      = (c₂⁻¹ * c₂) * (Real.exp (βd / c₂) * Real.exp (-βd / c₂)) * Real.exp (-ρ / βd) := by
        rw [inv_mul_cancel₀ (ne_of_gt hc₂), one_mul, neg_div c₂ βd, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, one_mul]
    _ = (Real.exp (βd / c₂) / c₂) * (c₂ * Real.exp (-βd / c₂) * Real.exp (-ρ / βd)) := by ring
    _ < (Real.exp (βd / c₂) / c₂) * outageIntegral ρ βd c₂ :=
        mul_lt_mul_of_pos_left hgt hpos_coeff

/-- For $0 < L$, $0 < M$, $0 < \rho$, $0 < \beta_d$, and $0 < \beta_r$, the aligned single-IRS
outage probability is strictly less than $1$. -/
theorem alignedSingleIRSOutageProb_lt_one {L M : ℕ} {ρ βd βr : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hρ : 0 < ρ) (hβd : 0 < βd) (hβr : 0 < βr) :
    alignedSingleIRSOutageProb L M ρ βd βr < 1 :=
  (alignedSingleIRSOutageProb_lt_directOutageProb hL hM hρ hβd hβr).trans
    (directOutageProb_lt_one ρ βd)

/-- The single-IRS outage factor $\mathrm{P}_0$ defined in Theorem 2 (line 280):
$\mathrm{P}_0 = 1 - \frac{\bar{L}}{M}\left(\frac{\bar{L}e^{\bar{L}\beta_d / (M^2\beta_r)}}
{M^2\beta_r}\mathcal{I}_0(\rho; \beta_d, \frac{M^2}{\bar{L}}\beta_r) - e^{-\rho / \beta_d}\right)
- e^{-\rho / \beta_d}$. -/
noncomputable def singleIRSOutageFactor (L M : ℕ) (ρ βd βr : ℝ) : ℝ :=
  let Lbar : ℝ := effectivePaths L M
  1 - (Lbar / M) *
    ((Lbar * Real.exp (Lbar * βd / ((M : ℝ) ^ 2 * βr)) / ((M : ℝ) ^ 2 * βr)) *
      outageIntegral ρ βd ((M : ℝ) ^ 2 / Lbar * βr) - Real.exp (-ρ / βd)) -
    Real.exp (-ρ / βd)

/-- Definitional unfolding of `DistributedIRS.singleIRSOutageFactor`. -/
theorem singleIRSOutageFactor_def (L M : ℕ) (ρ βd βr : ℝ) :
    singleIRSOutageFactor L M ρ βd βr =
      1 - ((effectivePaths L M : ℝ) / M) *
        (((effectivePaths L M : ℝ) *
          Real.exp ((effectivePaths L M : ℝ) * βd / ((M : ℝ) ^ 2 * βr)) /
            ((M : ℝ) ^ 2 * βr)) *
          outageIntegral ρ βd ((M : ℝ) ^ 2 / (effectivePaths L M : ℝ) * βr) -
            Real.exp (-ρ / βd)) -
        Real.exp (-ρ / βd) := rfl

@[simp]
theorem singleIRSOutageFactor_apply (L M : ℕ) (ρ βd βr : ℝ) :
    singleIRSOutageFactor L M ρ βd βr =
      1 - ((effectivePaths L M : ℝ) / M) *
        (((effectivePaths L M : ℝ) *
          Real.exp ((effectivePaths L M : ℝ) * βd / ((M : ℝ) ^ 2 * βr)) /
            ((M : ℝ) ^ 2 * βr)) *
          outageIntegral ρ βd ((M : ℝ) ^ 2 / (effectivePaths L M : ℝ) * βr) -
            Real.exp (-ρ / βd)) -
        Real.exp (-ρ / βd) := rfl

/-- Total-probability decomposition of $\mathrm{P}_0$ (Eq. `(23)`, lines 298--301): $\mathrm{P}_0$
is the Bernoulli convex combination of the direct-link outage probability (with non-alignment
probability $1 - \bar{L}/M$) and the aligned single-IRS outage probability (with alignment
probability $\bar{L}/M$). -/
theorem singleIRSOutageFactor_eq_totalProb (L M : ℕ) (ρ βd βr : ℝ) :
    singleIRSOutageFactor L M ρ βd βr =
      (1 - (effectivePaths L M : ℝ) / M) * directOutageProb ρ βd +
        ((effectivePaths L M : ℝ) / M) * alignedSingleIRSOutageProb L M ρ βd βr := by
  rw [singleIRSOutageFactor_apply, directOutageProb_apply, alignedSingleIRSOutageProb_apply]
  ring

/-- When $M \le L$, the alignment probability $\bar{L}/M$ equals $1$ and the single-IRS outage
factor $\mathrm{P}_0$ reduces to `DistributedIRS.alignedSingleIRSOutageProb`. -/
theorem singleIRSOutageFactor_eq_aligned_of_ge {L M : ℕ} (hM : 0 < M) (hML : M ≤ L)
    (ρ βd βr : ℝ) :
    singleIRSOutageFactor L M ρ βd βr = alignedSingleIRSOutageProb L M ρ βd βr := by
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  rw [singleIRSOutageFactor_eq_totalProb, effectivePaths_eq_right hML, div_self hMR, sub_self,
    zero_mul, one_mul, zero_add]

/-- The aligned single-IRS outage probability is at most the unconditional single-IRS outage factor
$\mathrm{P}_0$ for $0 < L$, $0 < M$, $0 < \rho$, $0 < \beta_d$, and $0 < \beta_r$. -/
theorem alignedSingleIRSOutageProb_le_singleIRSOutageFactor {L M : ℕ} {ρ βd βr : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hρ : 0 < ρ) (hβd : 0 < βd) (hβr : 0 < βr) :
    alignedSingleIRSOutageProb L M ρ βd βr ≤ singleIRSOutageFactor L M ρ βd βr := by
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hle : (effectivePaths L M : ℝ) ≤ M := Nat.cast_le.mpr (effectivePaths_le_right L M)
  have hprob_le : (effectivePaths L M : ℝ) / M ≤ 1 := (div_le_one hMR).mpr hle
  have hlt := alignedSingleIRSOutageProb_lt_directOutageProb hL hM hρ hβd hβr
  rw [singleIRSOutageFactor_eq_totalProb]
  linarith [mul_nonneg (sub_nonneg.mpr hprob_le) (le_of_lt (sub_pos.mpr hlt))]

/-- For $0 < L$, $0 < M$, $0 < \rho$, $0 < \beta_d$, and $0 < \beta_r$, the single-IRS outage
factor $\mathrm{P}_0$ is strictly positive. -/
theorem singleIRSOutageFactor_pos {L M : ℕ} {ρ βd βr : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hρ : 0 < ρ) (hβd : 0 < βd) (hβr : 0 < βr) :
    0 < singleIRSOutageFactor L M ρ βd βr :=
  lt_of_lt_of_le (alignedSingleIRSOutageProb_pos hL hM hρ hβd hβr)
    (alignedSingleIRSOutageProb_le_singleIRSOutageFactor hL hM hρ hβd hβr)

/-- A randomly configured single IRS strictly reduces the outage probability compared to the direct
link alone: for $0 < L$, $0 < M$, $0 < \rho$, $0 < \beta_d$, and $0 < \beta_r$,
$\mathrm{P}_0 < 1 - e^{-\rho / \beta_d}$. -/
theorem singleIRSOutageFactor_lt_directOutageProb {L M : ℕ} {ρ βd βr : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hρ : 0 < ρ) (hβd : 0 < βd) (hβr : 0 < βr) :
    singleIRSOutageFactor L M ρ βd βr < directOutageProb ρ βd := by
  have hLbar : (0 : ℝ) < effectivePaths L M := Nat.cast_pos.mpr (effectivePaths_pos hL hM)
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hp_pos : 0 < (effectivePaths L M : ℝ) / M := div_pos hLbar hMR
  have hlt := alignedSingleIRSOutageProb_lt_directOutageProb hL hM hρ hβd hβr
  rw [singleIRSOutageFactor_eq_totalProb]
  have hdiff :
      (1 - (effectivePaths L M : ℝ) / M) * directOutageProb ρ βd +
        ((effectivePaths L M : ℝ) / M) * alignedSingleIRSOutageProb L M ρ βd βr -
        directOutageProb ρ βd =
      ((effectivePaths L M : ℝ) / M) *
        (alignedSingleIRSOutageProb L M ρ βd βr - directOutageProb ρ βd) := by ring
  linarith [mul_neg_of_pos_of_neg hp_pos (sub_neg.mpr hlt)]

/-- For $0 < L$, $0 < M$, $0 < \rho$, $0 < \beta_d$, and $0 < \beta_r$, the single-IRS outage
factor $\mathrm{P}_0$ lies strictly below $1$. -/
theorem singleIRSOutageFactor_lt_one {L M : ℕ} {ρ βd βr : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hρ : 0 < ρ) (hβd : 0 < βd) (hβr : 0 < βr) :
    singleIRSOutageFactor L M ρ βd βr < 1 :=
  (singleIRSOutageFactor_lt_directOutageProb hL hM hρ hβd hβr).trans (directOutageProb_lt_one ρ βd)

/-! ### Multi-IRS Outage Probability and Exponential Decay in $S$ (Theorem 2) -/

/-- The multi-IRS outage probability expression
$P_{\mathrm{out},q}^\rho = (1 - e^{-\rho / \beta_d})\mathrm{P}_0^S$ stated in Theorem 2,
Eq. `(21)` (`\label{eqn_outage_prob_OOB_UE}`). -/
noncomputable def outageProbPaper (S L M : ℕ) (ρ βd βr : ℝ) : ℝ :=
  (1 - Real.exp (-ρ / βd)) * (singleIRSOutageFactor L M ρ βd βr) ^ S

/-- Definitional unfolding of `DistributedIRS.outageProbPaper`. -/
theorem outageProbPaper_def (S L M : ℕ) (ρ βd βr : ℝ) :
    outageProbPaper S L M ρ βd βr =
      (1 - Real.exp (-ρ / βd)) * (singleIRSOutageFactor L M ρ βd βr) ^ S := rfl

@[simp]
theorem outageProbPaper_apply (S L M : ℕ) (ρ βd βr : ℝ) :
    outageProbPaper S L M ρ βd βr =
      (1 - Real.exp (-ρ / βd)) * (singleIRSOutageFactor L M ρ βd βr) ^ S := rfl

/-- The $S$-branch independent diversity product $\mathrm{P}_0^S$. -/
noncomputable def independentBranchOutageProb (S L M : ℕ) (ρ βd βr : ℝ) : ℝ :=
  (singleIRSOutageFactor L M ρ βd βr) ^ S

/-- Definitional unfolding of `DistributedIRS.independentBranchOutageProb`. -/
theorem independentBranchOutageProb_def (S L M : ℕ) (ρ βd βr : ℝ) :
    independentBranchOutageProb S L M ρ βd βr = (singleIRSOutageFactor L M ρ βd βr) ^ S := rfl

@[simp]
theorem independentBranchOutageProb_apply (S L M : ℕ) (ρ βd βr : ℝ) :
    independentBranchOutageProb S L M ρ βd βr = (singleIRSOutageFactor L M ρ βd βr) ^ S := rfl

/-- Factorization of `DistributedIRS.outageProbPaper` (Eq. `(22)`,
`\label{eq_outage_prob_template_eqn}`) as the product of `DistributedIRS.directOutageProb` and
`DistributedIRS.independentBranchOutageProb`. -/
theorem outageProbPaper_eq_direct_mul_independentBranch (S L M : ℕ) (ρ βd βr : ℝ) :
    outageProbPaper S L M ρ βd βr =
      directOutageProb ρ βd * independentBranchOutageProb S L M ρ βd βr := rfl

/-- At $S = 0$ (no IRSs), both `DistributedIRS.outageProbPaper` and the direct link have outage
probability `DistributedIRS.directOutageProb ρ βd`. -/
theorem outageProbPaper_zero (L M : ℕ) (ρ βd βr : ℝ) :
    outageProbPaper 0 L M ρ βd βr = directOutageProb ρ βd := by simp

/-- For $0 < L$, $0 < M$, $0 < \rho$, $0 < \beta_d$, and $0 < \beta_r$, the $S$-branch diversity
product $\mathrm{P}_0^S$ is strictly positive. -/
theorem independentBranchOutageProb_pos (S : ℕ) {L M : ℕ} {ρ βd βr : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hρ : 0 < ρ) (hβd : 0 < βd) (hβr : 0 < βr) :
    0 < independentBranchOutageProb S L M ρ βd βr := by
  rw [independentBranchOutageProb_apply]
  exact pow_pos (singleIRSOutageFactor_pos hL hM hρ hβd hβr) S

/-- For $0 < S$, $0 < L$, $0 < M$, $0 < \rho$, $0 < \beta_d$, and $0 < \beta_r$, the $S$-branch
diversity product $\mathrm{P}_0^S$ is strictly less than $1$. -/
theorem independentBranchOutageProb_lt_one {S L M : ℕ} {ρ βd βr : ℝ}
    (hS : 0 < S) (hL : 0 < L) (hM : 0 < M) (hρ : 0 < ρ) (hβd : 0 < βd) (hβr : 0 < βr) :
    independentBranchOutageProb S L M ρ βd βr < 1 := by
  rw [independentBranchOutageProb_apply]
  exact pow_lt_one₀ (le_of_lt (singleIRSOutageFactor_pos hL hM hρ hβd hβr))
    (singleIRSOutageFactor_lt_one hL hM hρ hβd hβr) (Nat.pos_iff_ne_zero.mp hS)

/-- For any $S$ and $0 < L$, $0 < M$, $0 < \rho$, $0 < \beta_d$, $0 < \beta_r$, Eq. `(21)` is
strictly positive. -/
theorem outageProbPaper_pos (S : ℕ) {L M : ℕ} {ρ βd βr : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hρ : 0 < ρ) (hβd : 0 < βd) (hβr : 0 < βr) :
    0 < outageProbPaper S L M ρ βd βr := by
  rw [outageProbPaper_eq_direct_mul_independentBranch]
  exact mul_pos (directOutageProb_pos hρ hβd)
    (independentBranchOutageProb_pos S hL hM hρ hβd hβr)

/-- For any $S$ and $0 < L$, $0 < M$, $0 < \rho$, $0 < \beta_d$, $0 < \beta_r$, Eq. `(21)` is
strictly less than $1$. -/
theorem outageProbPaper_lt_one (S : ℕ) {L M : ℕ} {ρ βd βr : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hρ : 0 < ρ) (hβd : 0 < βd) (hβr : 0 < βr) :
    outageProbPaper S L M ρ βd βr < 1 := by
  rw [outageProbPaper_apply]
  have h1 : 1 - Real.exp (-ρ / βd) < 1 := directOutageProb_lt_one ρ βd
  have h2 : (singleIRSOutageFactor L M ρ βd βr) ^ S ≤ 1 :=
    pow_le_one₀ (le_of_lt (singleIRSOutageFactor_pos hL hM hρ hβd hβr))
      (le_of_lt (singleIRSOutageFactor_lt_one hL hM hρ hβd hβr))
  calc
    (1 - Real.exp (-ρ / βd)) * (singleIRSOutageFactor L M ρ βd βr) ^ S
      ≤ (1 - Real.exp (-ρ / βd)) * 1 :=
        mul_le_mul_of_nonneg_left h2 (le_of_lt (directOutageProb_pos hρ hβd))
    _ < 1 := by linarith

/-- The $S$-branch diversity product $\mathrm{P}_0^S$ decreases strictly exponentially as the number
of distributed IRSs $S$ increases ($S_1 < S_2$). -/
theorem independentBranchOutageProb_strictAnti {S₁ S₂ L M : ℕ} {ρ βd βr : ℝ}
    (hS : S₁ < S₂) (hL : 0 < L) (hM : 0 < M) (hρ : 0 < ρ) (hβd : 0 < βd) (hβr : 0 < βr) :
    independentBranchOutageProb S₂ L M ρ βd βr <
      independentBranchOutageProb S₁ L M ρ βd βr := by
  rw [independentBranchOutageProb_apply, independentBranchOutageProb_apply]
  exact pow_lt_pow_right_of_lt_one₀ (singleIRSOutageFactor_pos hL hM hρ hβd hβr)
    (singleIRSOutageFactor_lt_one hL hM hρ hβd hβr) hS

/-- Theorem 2 qualitative conclusion (line 304): the outage probability in Eq. `(21)` decreases
strictly exponentially as the number of distributed IRSs $S$ increases ($S_1 < S_2$). -/
theorem outageProbPaper_strictAnti {S₁ S₂ L M : ℕ} {ρ βd βr : ℝ}
    (hS : S₁ < S₂) (hL : 0 < L) (hM : 0 < M) (hρ : 0 < ρ) (hβd : 0 < βd) (hβr : 0 < βr) :
    outageProbPaper S₂ L M ρ βd βr < outageProbPaper S₁ L M ρ βd βr := by
  rw [outageProbPaper_eq_direct_mul_independentBranch,
    outageProbPaper_eq_direct_mul_independentBranch]
  exact mul_lt_mul_of_pos_left (independentBranchOutageProb_strictAnti hS hL hM hρ hβd hβr)
    (directOutageProb_pos hρ hβd)

/-- As the number of distributed IRSs $S \to \infty$, the $S$-branch diversity product
$\mathrm{P}_0^S$ converges exponentially to $0$. -/
theorem tendsto_independentBranchOutageProb_atTop {L M : ℕ} {ρ βd βr : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hρ : 0 < ρ) (hβd : 0 < βd) (hβr : 0 < βr) :
    Tendsto (fun S ↦ independentBranchOutageProb S L M ρ βd βr) atTop (𝓝 0) := by
  simp only [independentBranchOutageProb_apply]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one
    (le_of_lt (singleIRSOutageFactor_pos hL hM hρ hβd hβr))
    (singleIRSOutageFactor_lt_one hL hM hρ hβd hβr)

/-- As the number of distributed IRSs $S \to \infty$, the outage probability in Eq. `(21)` converges
exponentially to $0$. -/
theorem tendsto_outageProbPaper_atTop {L M : ℕ} {ρ βd βr : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hρ : 0 < ρ) (hβd : 0 < βd) (hβr : 0 < βr) :
    Tendsto (fun S ↦ outageProbPaper S L M ρ βd βr) atTop (𝓝 0) := by
  simp only [outageProbPaper_eq_direct_mul_independentBranch]
  simpa using (tendsto_independentBranchOutageProb_atTop hL hM hρ hβd hβr).const_mul
    (directOutageProb ρ βd)

/-! ### Exact Binomial Total-Probability Outage Law and Source Discrepancies Verification -/

/-- The conditional outage probability $\mathsf{Pr}(|h_q|^2 \le \rho \mid B = \mathfrak{s})$ when
exactly $\mathfrak{s}$ out of $S$ distributed IRSs align with the out-of-band UE's channel in the
shared-direct-link model Eq. `(20)` (cf. line 230): for $\mathfrak{s} = 0$ it is the direct-link
outage probability $1 - e^{-\rho / \beta_d}$, and for $\mathfrak{s} \ge 1$ it has reflected path
scale $\frac{\mathfrak{s} M^2}{\bar{L}}\beta_r$. -/
noncomputable def alignedMultiIRSOutageProb (s L M : ℕ) (ρ βd βr : ℝ) : ℝ :=
  if s = 0 then directOutageProb ρ βd else alignedSingleIRSOutageProb L M ρ βd ((s : ℝ) * βr)

/-- Definitional unfolding of `DistributedIRS.alignedMultiIRSOutageProb`. -/
theorem alignedMultiIRSOutageProb_def (s L M : ℕ) (ρ βd βr : ℝ) :
    alignedMultiIRSOutageProb s L M ρ βd βr =
      if s = 0 then directOutageProb ρ βd
      else alignedSingleIRSOutageProb L M ρ βd ((s : ℝ) * βr) := rfl

@[simp]
theorem alignedMultiIRSOutageProb_apply (s L M : ℕ) (ρ βd βr : ℝ) :
    alignedMultiIRSOutageProb s L M ρ βd βr =
      if s = 0 then directOutageProb ρ βd
      else alignedSingleIRSOutageProb L M ρ βd ((s : ℝ) * βr) := rfl

/-- When $\mathfrak{s} = 0$ IRSs align, `DistributedIRS.alignedMultiIRSOutageProb` reduces to the
direct-link outage probability. -/
theorem alignedMultiIRSOutageProb_zero (L M : ℕ) (ρ βd βr : ℝ) :
    alignedMultiIRSOutageProb 0 L M ρ βd βr = directOutageProb ρ βd := by simp

/-- When $\mathfrak{s} = 1$ IRS aligns, `DistributedIRS.alignedMultiIRSOutageProb` reduces to
`DistributedIRS.alignedSingleIRSOutageProb`. -/
theorem alignedMultiIRSOutageProb_one (L M : ℕ) (ρ βd βr : ℝ) :
    alignedMultiIRSOutageProb 1 L M ρ βd βr = alignedSingleIRSOutageProb L M ρ βd βr := by simp

/-- For every $\mathfrak{s} \in \mathbb{N}$ and $0 < L, 0 < M, 0 < \rho, 0 < \beta_d, 0 < \beta_r$,
the conditional outage probability `DistributedIRS.alignedMultiIRSOutageProb` is strictly positive.
-/
theorem alignedMultiIRSOutageProb_pos (s : ℕ) {L M : ℕ} {ρ βd βr : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hρ : 0 < ρ) (hβd : 0 < βd) (hβr : 0 < βr) :
    0 < alignedMultiIRSOutageProb s L M ρ βd βr := by
  rw [alignedMultiIRSOutageProb_apply]; split_ifs with hs
  · exact directOutageProb_pos hρ hβd
  · exact alignedSingleIRSOutageProb_pos hL hM hρ hβd
      (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)) hβr)

/-- The exact law-of-total-probability outage formula over the binomial alignment count
$B \sim \mathrm{Bin}(S, \bar{L}/M)$:
$\sum_{\mathfrak{s}=0}^S \binom{S}{\mathfrak{s}} (\bar{L}/M)^{\mathfrak{s}}
(1 - \bar{L}/M)^{S - \mathfrak{s}} \mathsf{Pr}(|h_q|^2 \le \rho \mid B = \mathfrak{s})$. -/
noncomputable def exactBinomialOutageProb (S L M : ℕ) (ρ βd βr : ℝ) : ℝ :=
  let p : ℝ := (effectivePaths L M : ℝ) / M
  ∑ s ∈ Finset.range (S + 1),
    (Nat.choose S s : ℝ) * p ^ s * (1 - p) ^ (S - s) * alignedMultiIRSOutageProb s L M ρ βd βr

/-- Definitional unfolding of `DistributedIRS.exactBinomialOutageProb`. -/
theorem exactBinomialOutageProb_def (S L M : ℕ) (ρ βd βr : ℝ) :
    exactBinomialOutageProb S L M ρ βd βr =
      ∑ s ∈ Finset.range (S + 1),
        (Nat.choose S s : ℝ) * ((effectivePaths L M : ℝ) / M) ^ s *
          (1 - (effectivePaths L M : ℝ) / M) ^ (S - s) *
          alignedMultiIRSOutageProb s L M ρ βd βr := rfl

@[simp]
theorem exactBinomialOutageProb_apply (S L M : ℕ) (ρ βd βr : ℝ) :
    exactBinomialOutageProb S L M ρ βd βr =
      ∑ s ∈ Finset.range (S + 1),
        (Nat.choose S s : ℝ) * ((effectivePaths L M : ℝ) / M) ^ s *
          (1 - (effectivePaths L M : ℝ) / M) ^ (S - s) *
          alignedMultiIRSOutageProb s L M ρ βd βr := rfl

/-- For a single IRS ($S = 1$), the exact binomial total-probability outage formula equals the
single-IRS factor $\mathrm{P}_0$ derived in Eq. `(23)`. -/
theorem exactBinomialOutageProb_one (L M : ℕ) (ρ βd βr : ℝ) :
    exactBinomialOutageProb 1 L M ρ βd βr = singleIRSOutageFactor L M ρ βd βr := by
  rw [exactBinomialOutageProb_apply, Finset.sum_range_succ, Finset.sum_range_one,
    alignedMultiIRSOutageProb_zero, alignedMultiIRSOutageProb_one,
    singleIRSOutageFactor_eq_totalProb]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero, pow_one,
    Nat.choose_self, Nat.sub_self]
  ring

/-- When $M \le L$ ($\bar{L} = M$), all $S$ IRSs align with probability $1$ ($B = S$ almost surely)
and `DistributedIRS.exactBinomialOutageProb` reduces to the $\mathfrak{s} = S$ conditional outage
probability. -/
theorem exactBinomialOutageProb_of_ge (S : ℕ) {L M : ℕ} (hM : 0 < M) (hML : M ≤ L)
    (ρ βd βr : ℝ) :
    exactBinomialOutageProb S L M ρ βd βr = alignedMultiIRSOutageProb S L M ρ βd βr := by
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  rw [exactBinomialOutageProb_apply, effectivePaths_eq_right hML, div_self hMR, sub_self,
    Finset.sum_range_succ]
  have hzero : ∑ s ∈ Finset.range S,
      (Nat.choose S s : ℝ) * (1 : ℝ) ^ s * (0 : ℝ) ^ (S - s) *
        alignedMultiIRSOutageProb s L M ρ βd βr = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hs)), mul_zero, zero_mul]
  rw [hzero, zero_add, Nat.choose_self, Nat.cast_one, one_pow, Nat.sub_self, pow_zero,
    mul_one, mul_one, one_mul]

/-- The $B = 0$ (no-IRS-alignment) contribution $(1 - \bar{L}/M)^S (1 - e^{-\rho/\beta_d})$ is a
lower bound on the exact binomial total-probability outage probability. -/
theorem noAlignment_le_exactBinomialOutageProb (S : ℕ) {L M : ℕ} {ρ βd βr : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hρ : 0 < ρ) (hβd : 0 < βd) (hβr : 0 < βr) :
    (1 - (effectivePaths L M : ℝ) / M) ^ S * directOutageProb ρ βd ≤
      exactBinomialOutageProb S L M ρ βd βr := by
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hLbar : (0 : ℝ) < effectivePaths L M := Nat.cast_pos.mpr (effectivePaths_pos hL hM)
  have hp_pos : 0 ≤ (effectivePaths L M : ℝ) / M := le_of_lt (div_pos hLbar hMR)
  have hq_nonneg : 0 ≤ 1 - (effectivePaths L M : ℝ) / M :=
    sub_nonneg.mpr ((div_le_one hMR).mpr (Nat.cast_le.mpr (effectivePaths_le_right L M)))
  rw [exactBinomialOutageProb_apply]
  have h0_mem : (0 : ℕ) ∈ Finset.range (S + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ S)
  let term : ℕ → ℝ := fun s ↦
    (Nat.choose S s : ℝ) * ((effectivePaths L M : ℝ) / M) ^ s *
      (1 - (effectivePaths L M : ℝ) / M) ^ (S - s) * alignedMultiIRSOutageProb s L M ρ βd βr
  have h0_eq : term 0 = (1 - (effectivePaths L M : ℝ) / M) ^ S * directOutageProb ρ βd := by
    dsimp [term]; simp
  rw [← h0_eq]
  refine Finset.single_le_sum (f := term) (fun s _ ↦ ?_) h0_mem
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp_pos s))
    (pow_nonneg hq_nonneg (S - s))) (le_of_lt (alignedMultiIRSOutageProb_pos s hL hM hρ hβd hβr))

/-- Erratum verification for Theorem 2, Eq. `(21)` at $S = 1$: for any physical parameters
$0 < L, 0 < M, 0 < \rho, 0 < \beta_d, 0 < \beta_r$, Eq. `(21)` evaluates at $S = 1$ to
$(1 - e^{-\rho / \beta_d})\mathrm{P}_0$, which is strictly smaller than (and hence unequal to)
the single-IRS outage probability $\mathrm{P}_0 = \mathrm{exactBinomialOutageProb}\ 1\ L\ M\ \rho\
\beta_d\ \beta_r$ derived in Eq. `(23)` by conditioning on
$\mathbbm{1}_{\{\mathcal{E}_1\}} \sim \mathrm{Ber}(\bar{L}/M)$. -/
theorem erratum_thm2_eq21_single_IRS_ne {L M : ℕ} {ρ βd βr : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hρ : 0 < ρ) (hβd : 0 < βd) (hβr : 0 < βr) :
    outageProbPaper 1 L M ρ βd βr < singleIRSOutageFactor L M ρ βd βr ∧
      outageProbPaper 1 L M ρ βd βr ≠ exactBinomialOutageProb 1 L M ρ βd βr := by
  have hlt : outageProbPaper 1 L M ρ βd βr < singleIRSOutageFactor L M ρ βd βr := by
    rw [outageProbPaper_apply, pow_one]
    exact mul_lt_of_lt_one_left (singleIRSOutageFactor_pos hL hM hρ hβd hβr)
      (directOutageProb_lt_one ρ βd)
  exact ⟨hlt, by rw [exactBinomialOutageProb_one]; exact ne_of_lt hlt⟩

private lemma outageIntegral_one_one_four_ge :
    7 * Real.exp (-5 / 4) ≤ outageIntegral 1 1 4 := by
  have hc₂ : (0 : ℝ) < 4 := by norm_num
  have h14 : (1 : ℝ) < 4 := by norm_num
  have hunion : Set.Ioi (1 : ℝ) = Set.Ioc 1 4 ∪ Set.Ioi 4 :=
    (Set.Ioc_union_Ioi_eq_Ioi h14.le).symm
  let g : ℝ → ℝ := fun t ↦ Real.exp (-(1 / t + t / 4))
  have hg_int : IntegrableOn g (Set.Ioi 1) volume :=
    integrableOn_outageIntegral zero_le_one zero_lt_one hc₂
  have hsplit : outageIntegral 1 1 4 = (∫ t in Set.Ioc 1 4, g t) + ∫ t in Set.Ioi 4, g t := by
    rw [outageIntegral_apply, hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hg_int.mono_set Set.Ioc_subset_Ioi_self)
      (hg_int.mono_set (Set.Ioi_subset_Ioi h14.le))]
  have h_Ioc : 3 * Real.exp (-5 / 4) ≤ ∫ t in Set.Ioc 1 4, g t := by
    have hconst : ∫ _t in Set.Ioc (1 : ℝ) 4, Real.exp (-5 / 4) = 3 * Real.exp (-5 / 4) := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le h14.le, smul_eq_mul]; ring
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hg_int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht ↦ ?_
    dsimp [g]; rw [Real.exp_le_exp]
    have ht_pos : 0 < t := zero_lt_one.trans ht.1
    have hquad : 1 / t + t / 4 ≤ 5 / 4 := by
      rw [div_add_div _ _ (ne_of_gt ht_pos) (by norm_num), div_le_iff₀ (by positivity)]
      nlinarith [ht.1, ht.2]
    linarith
  have h_Ioi : 4 * Real.exp (-5 / 4) ≤ ∫ t in Set.Ioi 4, g t := by
    have htail : 4 * Real.exp (-5 / 4) =
        ∫ t in Set.Ioi (4 : ℝ), Real.exp (-1 / 4) * Real.exp (-t / 4) := by
      rw [integral_const_mul, integral_exp_neg_div_Ioi 4 hc₂]
      calc
        4 * Real.exp (-5 / 4) = 4 * (Real.exp (-1 / 4) * Real.exp (-4 / 4)) := by
          rw [← Real.exp_add]; congr 2; norm_num
        _ = Real.exp (-1 / 4) * (4 * Real.exp (-4 / 4)) := by ring
    rw [htail]
    refine setIntegral_mono_on ((integrableOn_exp_neg_div_Ioi 4 hc₂).const_mul _)
      (hg_int.mono_set (Set.Ioi_subset_Ioi h14.le)) measurableSet_Ioi fun t ht ↦ ?_
    dsimp [g]; rw [← Real.exp_add, Real.exp_le_exp, neg_div, neg_div]
    linarith [one_div_le_one_div_of_le (by norm_num) (Set.mem_Ioi.mp ht).le]
  linarith

/-- Erratum verification for Theorem 2, Eqs. `(21)`--`(22)` on the concrete system configuration
$S = 1, L = 1, M = 2, \rho = 1, \beta_d = 1, \beta_r = 1$: the single-IRS outage factor satisfies
$\mathrm{P}_0 < 1/2 = 1 - \bar{L}/M$, so the contribution
$(1 - \bar{L}/M)^S (1 - e^{-\rho/\beta_d})$ of the no-alignment event $B = 0$ alone to the total
outage probability is strictly greater than the entire value $(1 - e^{-\rho/\beta_d})\mathrm{P}_0^S$
given by Eq. `(21)` (and consequently Eq. `(21)` is strictly smaller than
`DistributedIRS.exactBinomialOutageProb`). -/
theorem erratum_thm2_eq22_no_alignment_lower_bound :
    singleIRSOutageFactor 1 2 1 1 1 < 1 - (effectivePaths 1 2 : ℝ) / 2 ∧
      outageProbPaper 1 1 2 1 1 1 <
        (1 - (effectivePaths 1 2 : ℝ) / 2) ^ 1 * directOutageProb 1 1 ∧
      outageProbPaper 1 1 2 1 1 1 < exactBinomialOutageProb 1 1 2 1 1 1 := by
  have heff : (effectivePaths 1 2 : ℝ) = 1 := by simp [effectivePaths]
  have hP0_lt : singleIRSOutageFactor 1 2 1 1 1 < 1 / 2 := by
    rw [singleIRSOutageFactor_apply, heff]
    have hnorm : ((2 : ℕ) : ℝ) ^ 2 / 1 * 1 = 4 ∧ ((2 : ℕ) : ℝ) ^ 2 * 1 = 4 := by norm_num
    have hnorm3 : (1 : ℝ) * 1 / 4 = 1 / 4 ∧ -(1 : ℝ) / 1 = -1 := by norm_num
    rw [hnorm.1, hnorm.2, hnorm3.1, hnorm3.2]
    have hexp_prod :
        (1 * Real.exp (1 / 4) / 4) * (7 * Real.exp (-5 / 4)) = (7 / 4 : ℝ) * Real.exp (-1) := by
      calc
        (1 * Real.exp (1 / 4) / 4) * (7 * Real.exp (-5 / 4))
          = (7 / 4 : ℝ) * (Real.exp (1 / 4) * Real.exp (-5 / 4)) := by ring
        _ = (7 / 4 : ℝ) * Real.exp (-1) := by rw [← Real.exp_add]; congr 2; norm_num
    have hterm_ge : (7 / 4 : ℝ) * Real.exp (-1) ≤
        (1 * Real.exp (1 / 4) / 4) * outageIntegral 1 1 4 := by
      rw [← hexp_prod]
      exact mul_le_mul_of_nonneg_left outageIntegral_one_one_four_ge (by positivity)
    have he_inv_gt : (4 / 11 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
      linarith [Real.exp_one_lt_d9]
    have h2cast : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2cast]; linarith
  have h1 : singleIRSOutageFactor 1 2 1 1 1 < 1 - (effectivePaths 1 2 : ℝ) / 2 := by
    rw [heff]; linarith
  have h2 : outageProbPaper 1 1 2 1 1 1 <
      (1 - (effectivePaths 1 2 : ℝ) / 2) ^ 1 * directOutageProb 1 1 := by
    rw [outageProbPaper_eq_direct_mul_independentBranch, independentBranchOutageProb_apply,
      pow_one, pow_one, mul_comm (directOutageProb 1 1)]
    exact mul_lt_mul_of_pos_right h1 (directOutageProb_pos zero_lt_one zero_lt_one)
  refine ⟨h1, h2, lt_of_lt_of_le h2 (noAlignment_le_exactBinomialOutageProb 1 zero_lt_one
    (by decide) zero_lt_one zero_lt_one zero_lt_one)⟩

end DistributedIRS

end Papers.arxiv_2401_08434
