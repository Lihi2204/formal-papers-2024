module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanlin Qu, Ravi Kant, Yan Chen, Brendan
   Kitts, San Gultekin, Aaron Flores, Jose Blanchet, "Double Distributionally Robust Bid Shading
   for First Price Auctions", arXiv:2410.14864 (v1), https://arxiv.org/abs/2410.14864. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LogMeanInverse
public import Papers.arxiv_2410_14864.ProblemSetup

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Double Distributionally Robust Bid Shading: Analytical Solution

This module establishes the main analytical solution and global optimality theorem for double
distributionally robust bid shading (DRBS) under log-concave competitor minimum-winning-price
cumulative distribution functions:

* Definition of the likelihood-ratio multiplier $\eta(b) = h^{-1}(L(b))$ via
  `Real.logMeanOneInv`, the auxiliary denominator $J(b) = F(b) + \eta(b) - F(b)\eta(b)$, and the
  characteristic root-finding function
  $g(b) = \log \eta(b) - \log J(b) - \frac{F(b)\log \eta(b)}{J(b)}$.
* Strict monotonicity and continuity of $g$ on $[\underline{v}, \bar{v})$, with boundary value
  $g(\underline{v}) = 0$ and left limit $\lim_{b \to \bar{v}^-} g(b) = -\log(1 - F(\bar{v}))$.
* Existence and uniqueness of the DRBS optimal bid $b^* \in (\underline{v}, \bar{v})$ solving
  $g(b) = \delta_X$ on $[\underline{v}, \bar{v}]$.
* Global optimality and uniqueness of $b^*$ for the max-min expected surplus problem
  $\max_{b \ge 0} \inf_{P \in \mathcal{P}(\delta_V),\, Q \in \mathcal{Q}(\delta_X)}
  \mathbb{E}_{P \otimes Q}[(V - b)\mathbf{1}_{X \le b}]$, together with strict positivity of
  the optimal worst-case surplus.

## Main declarations

* `Papers.«arxiv-2410.14864».drbsEta`, `Papers.«arxiv-2410.14864».drbsCharJ`,
  `Papers.«arxiv-2410.14864».drbsCharG`: likelihood-ratio multiplier and characteristic equation.
* `Papers.«arxiv-2410.14864».drbsOptimalBidForValue`, `Papers.«arxiv-2410.14864».drbsOptimalBid`:
  the DRBS optimal bid price.
* `Papers.«arxiv-2410.14864».strictMonoOn_drbsCharG`,
  `Papers.«arxiv-2410.14864».continuousOn_drbsCharG`,
  `Papers.«arxiv-2410.14864».tendsto_drbsCharG_nhdsLT`: monotonicity, continuity, and boundary
  asymptotics of $g$.
* `Papers.«arxiv-2410.14864».existsUnique_drbsCharG_eq`,
  `Papers.«arxiv-2410.14864».drbsOptimalBid_mem_Ioo`,
  `Papers.«arxiv-2410.14864».drbsOptimalBid_isMaxOn`,
  `Papers.«arxiv-2410.14864».eq_drbsOptimalBid_of_isMaxOn`: existence, uniqueness, and global
  saddle-point optimality of the DRBS bid.

## Source correspondence

* Section 2.2 (`Computable solution`, main theorem) and Section 6 (`Proofs`, proof of main
  theorem) of Qu et al., *Double Distributionally Robust Bid Shading for First Price Auctions*
  (`arXiv:2410.14864v1`).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_14864

/-! ### Characteristic equation and DRBS bid definition -/

/-- Likelihood-ratio multiplier $\eta(b) = h^{-1}(L(b))$ associated with baseline shading ratio
$L(b) = \frac{\mathrm{cdf}\ \bar{Q}\ b}{(\bar{v} - b) f(b)}$. -/
@[expose] def drbsEta (Qbar : Measure ℝ) (f : ℝ → ℝ) (vbar b : ℝ) : ℝ :=
  Real.logMeanOneInv (baselineShadeRatio Qbar f vbar b)

/-- Defining formula for `drbsEta`. -/
theorem drbsEta_def (Qbar : Measure ℝ) (f : ℝ → ℝ) (vbar b : ℝ) :
    drbsEta Qbar f vbar b = Real.logMeanOneInv (baselineShadeRatio Qbar f vbar b) := rfl

/-- Auxiliary denominator $J(b) = F(b) + \eta(b) - F(b)\eta(b)$ in the DRBS optimality equation.
-/
@[expose] def drbsCharJ (Qbar : Measure ℝ) (f : ℝ → ℝ) (vbar b : ℝ) : ℝ :=
  cdf Qbar b + drbsEta Qbar f vbar b - cdf Qbar b * drbsEta Qbar f vbar b

/-- Defining formula for `drbsCharJ`. -/
theorem drbsCharJ_def (Qbar : Measure ℝ) (f : ℝ → ℝ) (vbar b : ℝ) :
    drbsCharJ Qbar f vbar b =
      cdf Qbar b + drbsEta Qbar f vbar b - cdf Qbar b * drbsEta Qbar f vbar b := rfl

/-- Characteristic function
$g(b) = \log \eta(b) - \log J(b) - \frac{F(b)\log \eta(b)}{J(b)}$
whose root on $[\underline{v}, \bar{v}]$ determines the DRBS bid price. -/
@[expose] def drbsCharG (Qbar : Measure ℝ) (f : ℝ → ℝ) (vbar b : ℝ) : ℝ :=
  Real.log (drbsEta Qbar f vbar b) - Real.log (drbsCharJ Qbar f vbar b) -
    (cdf Qbar b * Real.log (drbsEta Qbar f vbar b)) / drbsCharJ Qbar f vbar b

/-- Defining formula for `drbsCharG`. -/
theorem drbsCharG_def (Qbar : Measure ℝ) (f : ℝ → ℝ) (vbar b : ℝ) :
    drbsCharG Qbar f vbar b =
      Real.log (drbsEta Qbar f vbar b) - Real.log (drbsCharJ Qbar f vbar b) -
        (cdf Qbar b * Real.log (drbsEta Qbar f vbar b)) / drbsCharJ Qbar f vbar b := rfl

/-- DRBS bid price as a function of the worst-case value $\bar{v}$ and competitor KL radius
$\delta_X$. -/
@[expose] def drbsOptimalBidForValue (Qbar : Measure ℝ) (f : ℝ → ℝ) (vbar deltaX : ℝ) : ℝ :=
  sSup {b ∈ Set.Ico (baselineOptimalBid Qbar f vbar) vbar | drbsCharG Qbar f vbar b ≤ deltaX}

/-- Defining formula for `drbsOptimalBidForValue`. -/
theorem drbsOptimalBidForValue_def (Qbar : Measure ℝ) (f : ℝ → ℝ) (vbar deltaX : ℝ) :
    drbsOptimalBidForValue Qbar f vbar deltaX =
      sSup {b ∈ Set.Ico (baselineOptimalBid Qbar f vbar) vbar |
        drbsCharG Qbar f vbar b ≤ deltaX} := rfl

/-- DRBS optimal bid price $b^*(a, \bar{p}, \delta_V, \delta_X)$ for an ad opportunity. -/
@[expose] def drbsOptimalBid (Qbar : Measure ℝ) (f : ℝ → ℝ) (a pbar deltaV deltaX : ℝ) : ℝ :=
  drbsOptimalBidForValue Qbar f (drbsWorstCaseValue a pbar deltaV) deltaX

/-- Defining formula for `drbsOptimalBid`. -/
theorem drbsOptimalBid_def (Qbar : Measure ℝ) (f : ℝ → ℝ) (a pbar deltaV deltaX : ℝ) :
    drbsOptimalBid Qbar f a pbar deltaV deltaX =
      drbsOptimalBidForValue Qbar f (drbsWorstCaseValue a pbar deltaV) deltaX := rfl

@[simp]
theorem drbsOptimalBidForValue_of_le {Qbar : Measure ℝ} {f : ℝ → ℝ}
    (hF0 : cdf Qbar 0 = 0) {vbar : ℝ} (hvbar : vbar ≤ 0) (deltaX : ℝ) :
    drbsOptimalBidForValue Qbar f vbar deltaX = 0 := by
  have hc : vbar ≤ cdfPosThreshold Qbar := hvbar.trans (cdfPosThreshold_nonneg hF0)
  rw [drbsOptimalBidForValue_def, baselineOptimalBid_of_le hc]
  have hempty :
      {b ∈ Set.Ico (0 : ℝ) vbar | drbsCharG Qbar f vbar b ≤ deltaX} = ∅ := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_empty_iff_false, iff_false, not_and]
    intro hb
    linarith
  rw [hempty, Real.sSup_empty]

@[simp]
theorem drbsOptimalBid_of_worstCaseValue_eq_zero {Qbar : Measure ℝ} {f : ℝ → ℝ}
    (hF0 : cdf Qbar 0 = 0) {a pbar deltaV : ℝ}
    (hv : drbsWorstCaseValue a pbar deltaV = 0) (deltaX : ℝ) :
    drbsOptimalBid Qbar f a pbar deltaV deltaX = 0 := by
  rw [drbsOptimalBid_def, hv]
  exact drbsOptimalBidForValue_of_le hF0 le_rfl deltaX

/-! ### Two-variable kernel $G(p, \eta)$ and calculus on log-concave CDF supports -/

/-- Auxiliary two-variable kernel
$G(p, \eta) = \log \eta - \log(p + \eta - p\eta) - \frac{p \log \eta}{p + \eta - p\eta}$. -/
@[expose] def drbsKernelG (p η : ℝ) : ℝ :=
  Real.log η - Real.log (p + η - p * η) - (p * Real.log η) / (p + η - p * η)

/-- Defining formula for `drbsKernelG`. -/
theorem drbsKernelG_def (p η : ℝ) :
    drbsKernelG p η =
      Real.log η - Real.log (p + η - p * η) - (p * Real.log η) / (p + η - p * η) := rfl

/-- Decomposition $g(b) = G(F(b), \eta(b))$ of the characteristic function. -/
theorem drbsCharG_eq_kernelG (Qbar : Measure ℝ) (f : ℝ → ℝ) (vbar b : ℝ) :
    drbsCharG Qbar f vbar b = drbsKernelG (cdf Qbar b) (drbsEta Qbar f vbar b) := rfl

/-- Evaluating `drbsKernelG` at multiplier `η = 1` yields `0`. -/
@[simp, grind =]
theorem drbsKernelG_one (p : ℝ) : drbsKernelG p 1 = 0 := by
  simp [drbsKernelG]

private lemma drbsKernelG_J_pos {p η : ℝ} (hp1 : p < 1) (hη : 1 ≤ η) :
    0 < p + η - p * η := by
  have hid : p + η - p * η = 1 + (1 - p) * (η - 1) := by ring
  rw [hid]
  have h1 : 0 ≤ (1 - p) * (η - 1) := mul_nonneg (sub_nonneg.mpr hp1.le) (sub_nonneg.mpr hη)
  linarith

private lemma drbsKernelG_eq_valueKLRate {p η : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hη : 1 ≤ η) :
    let J := p + η - p * η
    let q := p / J
    0 < q ∧ q ≤ p ∧ q < 1 ∧ drbsKernelG p η = valueKLRate p q := by
  intro J q
  have hJ_ge : 1 ≤ J := by
    have hid : J = 1 + (1 - p) * (η - 1) := by dsimp [J]; ring
    rw [hid]
    have h1 : 0 ≤ (1 - p) * (η - 1) := mul_nonneg (sub_nonneg.mpr hp1.le) (sub_nonneg.mpr hη)
    linarith
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ_ge
  have hη0 : 0 < η := zero_lt_one.trans_le hη
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hq0 : 0 < q := div_pos hp0 hJ0
  have hqp : q ≤ p := div_le_self hp0.le hJ_ge
  have hq1 : q < 1 := hqp.trans_lt hp1
  refine ⟨hq0, hqp, hq1, ?_⟩
  have hq_div_p : q / p = J⁻¹ := by
    dsimp [q]
    field_simp [hp0.ne', hJ0.ne']
  have h1q_div : (1 - q) / (1 - p) = η / J := by
    rw [div_eq_div_iff h1p.ne' hJ0.ne']
    have hqJ : q * J = p := div_mul_cancel₀ p hJ0.ne'
    dsimp [J]
    linear_combination -hqJ
  rw [valueKLRate_def, hq_div_p, h1q_div, Real.log_inv, Real.log_div hη0.ne' hJ0.ne',
    drbsKernelG]
  change Real.log η - Real.log J - (p * Real.log η) / J =
    q * (-Real.log J) + (1 - q) * (Real.log η - Real.log J)
  dsimp [q]
  field_simp [hJ0.ne']
  ring

private lemma drbsKernelG_primal_eq {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hqp : q < p) :
    let η := ((1 - q) * p) / (q * (1 - p))
    1 < η ∧ p / (p + η - p * η) = q ∧ drbsKernelG p η = valueKLRate p q := by
  intro η
  have hq1 : q < 1 := hqp.trans hp1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hden : 0 < q * (1 - p) := mul_pos hq0 h1p
  have hη : 1 < η := by
    dsimp [η]
    rw [one_lt_div hden]
    nlinarith
  have hq_eq : p / (p + η - p * η) = q := by
    have hJ_eq : p + η - p * η = p / q := by
      dsimp [η]
      field_simp [hp0.ne', h1p.ne', hq0.ne', h1q.ne']
      ring
    rw [hJ_eq, div_div_eq_mul_div, mul_div_cancel_left₀ q hp0.ne']
  refine ⟨hη, hq_eq, ?_⟩
  have hkl := (drbsKernelG_eq_valueKLRate hp0 hp1 hη.le).2.2.2
  simpa only [hq_eq] using hkl

/-- Strict monotonicity of the two-variable kernel $G(p, \eta)$ with respect to $\eta \ge 1$
for fixed $p \in (0, 1)$. -/
theorem strictMonoOn_drbsKernelG_right {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictMonoOn (drbsKernelG p) (Set.Ici 1) := by
  intro η₁ hη₁ η₂ hη₂ hlt
  have h1 := drbsKernelG_eq_valueKLRate hp0 hp1 hη₁
  have h2 := drbsKernelG_eq_valueKLRate hp0 hp1 hη₂
  set J₁ := p + η₁ - p * η₁
  set J₂ := p + η₂ - p * η₂
  set q₁ := p / J₁
  set q₂ := p / J₂
  have hJ₁0 : 0 < J₁ := drbsKernelG_J_pos hp1 hη₁
  have hJ_lt : J₁ < J₂ := by
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    dsimp [J₁, J₂]
    nlinarith
  have hq_lt : q₂ < q₁ := div_lt_div_of_pos_left hp0 hJ₁0 hJ_lt
  rw [h1.2.2.2, h2.2.2.2]
  exact strictAntiOn_valueKLRate hp0 hp1 ⟨h2.1.le, h2.2.1⟩ ⟨h1.1.le, h1.2.1⟩ hq_lt

private lemma mul_log_lt_half_sq_sub_one {η : ℝ} (hη : 1 < η) :
    η * Real.log η < (η ^ 2 - 1) / 2 := by
  have hη0 : 0 < η := zero_lt_one.trans hη
  let φ : ℝ → ℝ := fun x ↦ (x - x⁻¹) / 2 - Real.log x
  have hcont : ContinuousOn φ (Set.Icc 1 η) := by
    have hsub : Set.Icc 1 η ⊆ {0}ᶜ := fun x hx ↦ (zero_lt_one.trans_le hx.1).ne'
    exact ((continuousOn_id.sub (continuousOn_inv₀.mono hsub)).div_const 2).sub
      (Real.continuousOn_log.mono hsub)
  have hderiv : ∀ x ∈ interior (Set.Icc 1 η),
      HasDerivWithinAt φ ((x - 1) ^ 2 / (2 * x ^ 2)) (interior (Set.Icc 1 η)) x := by
    rw [interior_Icc]
    intro x hx
    have hx0 : 0 < x := zero_lt_one.trans hx.1
    have hd1 : HasDerivAt (fun t : ℝ ↦ (t - t⁻¹) / 2) ((1 - (-x ^ (-2 : ℤ))) / 2) x :=
      ((hasDerivAt_id x).sub (hasDerivAt_inv hx0.ne')).div_const 2
    have hd : HasDerivAt φ ((1 - (-x ^ (-2 : ℤ))) / 2 - x⁻¹) x :=
      hd1.sub (Real.hasDerivAt_log hx0.ne')
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    rw [zpow_neg, zpow_two]
    field_simp [hx0.ne']
    ring
  have hmono : StrictMonoOn φ (Set.Icc 1 η) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 1 η) hcont hderiv fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx0 : 0 < x := zero_lt_one.trans hx.1
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.1.ne')) (by positivity)
  have h0_lt : φ 1 < φ η := hmono ⟨le_rfl, hη.le⟩ ⟨hη.le, le_rfl⟩ hη
  have hφ1 : φ 1 = 0 := by simp [φ]
  rw [hφ1] at h0_lt
  have hmul : 0 < η * φ η := mul_pos hη0 h0_lt
  have hid : η * φ η = (η ^ 2 - 1) / 2 - η * Real.log η := by
    dsimp [φ]
    field_simp [hη0.ne']
  linarith

private lemma strictMonoOn_drbsKernelG_left {η : ℝ} (hη : 1 < η) :
    StrictMonoOn (fun p ↦ drbsKernelG p η) (Set.Icc 0 (1 / 2)) := by
  have hJ_pos : ∀ p ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < p + η - p * η := fun p hp ↦
    drbsKernelG_J_pos (hp.2.trans_lt (by norm_num)) hη.le
  have hcont : ContinuousOn (fun p ↦ drbsKernelG p η) (Set.Icc 0 (1 / 2)) := by
    refine ContinuousOn.sub (continuousOn_const.sub ?_) ?_
    · refine ContinuousOn.log ?_ fun p hp ↦ (hJ_pos p hp).ne'
      fun_prop
    · refine ContinuousOn.div (continuousOn_id.mul continuousOn_const) ?_
        fun p hp ↦ (hJ_pos p hp).ne'
      fun_prop
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2)) hcont fun p hp ↦ ?_
  rw [interior_Icc] at hp
  set J : ℝ := p + η - p * η
  have hJ0 : 0 < J := hJ_pos p ⟨hp.1.le, hp.2.le⟩
  have hdJ : HasDerivAt (fun x : ℝ ↦ x + η - x * η) (1 - η) p := by
    have h1 := ((hasDerivAt_id p).add_const η).sub ((hasDerivAt_id p).mul_const η)
    exact h1.congr_deriv (by ring)
  have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log (x + η - x * η)) ((1 - η) / J) p :=
    hdJ.log hJ0.ne'
  have hd_div : HasDerivAt (fun x : ℝ ↦ (x * Real.log η) / (x + η - x * η))
      ((1 * Real.log η * J - p * Real.log η * (1 - η)) / J ^ 2) p :=
    ((hasDerivAt_id' p).mul_const (Real.log η)).fun_div hdJ hJ0.ne'
  have hJ2_ne : J ^ 2 ≠ 0 := pow_ne_zero 2 hJ0.ne'
  have hd_sub : HasDerivAt (fun x : ℝ ↦ Real.log η - Real.log (x + η - x * η))
      (-(1 - η) / J) p := by
    refine ((hasDerivAt_const p (Real.log η)).fun_sub hd_log).congr_deriv ?_
    ring
  have hd : HasDerivAt (fun x : ℝ ↦ drbsKernelG x η)
      (((η - 1) * J - η * Real.log η) / J ^ 2) p := by
    refine (hd_sub.fun_sub hd_div).congr_deriv ?_
    rw [div_sub_div _ _ hJ0.ne' hJ2_ne, div_eq_div_iff (mul_ne_zero hJ0.ne' hJ2_ne) hJ2_ne]
    dsimp [J]
    ring
  rw [hd.deriv]
  have hJ_gt : (η + 1) / 2 < J := by
    have h12p : 0 < 1 - 2 * p := by linarith [hp.2]
    have hη1 : 0 < η - 1 := sub_pos.mpr hη
    have hdiff : J - (η + 1) / 2 = (1 - 2 * p) * (η - 1) / 2 := by
      dsimp [J]
      ring
    linarith [div_pos (mul_pos h12p hη1) zero_lt_two]
  have hprod : (η ^ 2 - 1) / 2 < (η - 1) * J := by
    have hid : (η ^ 2 - 1) / 2 = (η - 1) * ((η + 1) / 2) := by ring
    rw [hid]
    exact mul_lt_mul_of_pos_left hJ_gt (sub_pos.mpr hη)
  have hnum_pos : 0 < (η - 1) * J - η * Real.log η := by
    linarith [mul_log_lt_half_sq_sub_one hη]
  exact div_pos hnum_pos (sq_pos_of_ne_zero hJ0.ne')

private lemma hasDerivAt_cdf_of_gt_of_cdf_lt_one {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {x : ℝ} (hx : cdfPosThreshold Qbar < x) (hx1 : cdf Qbar x < 1) :
    HasDerivAt (cdf Qbar) (f x) x := by
  have hx0 : 0 < x := (cdfPosThreshold_nonneg hF0).trans_lt hx
  have hfx : 0 < f x := pdf_pos_of_gt_of_cdf_lt_one hQbar hf_meas hf_cont hF_lc hF0 hx hx1
  let f_pos : ℝ → ℝ := fun t ↦ max (f t) 0
  have hQbar' : Qbar = volume.withDensity (fun t ↦ ENNReal.ofReal (f_pos t)) := by
    rw [hQbar]
    congr 1
    funext t
    rcases le_total (f t) 0 with ht | ht
    · simp [f_pos, max_eq_right ht, ENNReal.ofReal_of_nonpos ht]
    · simp [f_pos, max_eq_left ht]
  have hf_pos_meas : AEMeasurable f_pos := hf_meas.sup aemeasurable_const
  have hf_pos_nn : 0 ≤ᵐ[volume] f_pos := ae_of_all _ fun t ↦ le_max_right _ _
  have hf_pos_cont : ContinuousAt f_pos x :=
    (hf_cont.sup continuousOn_const).continuousAt (Ioi_mem_nhds hx0)
  simpa [f_pos, max_eq_left hfx.le] using
    TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hQbar' hf_pos_meas hf_pos_nn hf_pos_cont

private lemma continuous_cdf_of_withDensity {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    Continuous (cdf Qbar) := by
  have : NullSingletonClass Qbar := by rw [hQbar]; infer_instance
  exact Measure.continuous_cdf_of_noAtoms Qbar

private lemma strictMonoOn_cdf_Icc {Qbar : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar : ℝ} (hF_lt : cdf Qbar vbar < 1) :
    StrictMonoOn (cdf Qbar) (Set.Icc (cdfPosThreshold Qbar) vbar) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (cdfPosThreshold Qbar) vbar)
    (continuous_cdf_of_withDensity hQbar).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hx1 : cdf Qbar x < 1 := (monotone_cdf Qbar hx.2.le).trans_lt hF_lt
  rw [(hasDerivAt_cdf_of_gt_of_cdf_lt_one hQbar hf_meas hf_cont hF_lc hF0 hx.1 hx1).deriv]
  exact pdf_pos_of_gt_of_cdf_lt_one hQbar hf_meas hf_cont hF_lc hF0 hx.1 hx1

/-! ### Monotonicity, continuity, and boundary limits of $g$ -/

/-- Strict monotonicity of the characteristic function $g$ on $[\underline{v}, \bar{v})$ when the
CDF $F$ is log-concave with $F(0) = 0$ and $0 < F(\bar{v}) < 1 / 2$. -/
theorem strictMonoOn_drbsCharG {Qbar : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar : ℝ} (hvbar : 0 < vbar)
    (hF_pos : 0 < cdf Qbar vbar) (hF_half : cdf Qbar vbar < 1 / 2) :
    StrictMonoOn (drbsCharG Qbar f vbar) (Set.Ico (baselineOptimalBid Qbar f vbar) vbar) := by
  have hF_lt1 : cdf Qbar vbar < 1 := hF_half.trans (by norm_num)
  have hunder_mem :=
    baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt1
  have hrat_eq :=
    baselineShadeRatio_baselineOptimalBid hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt1
  have hmono_L :=
    strictMonoOn_baselineShadeRatio hQbar hf_meas hf_cont hF_lc hF0 hF_lt1
  have hmono_F := strictMonoOn_cdf_Icc hQbar hf_meas hf_cont hF_lc hF0 hF_lt1
  intro b₁ hb₁ b₂ hb₂ hlt
  have hb₁_mem : b₁ ∈ Set.Ioo (cdfPosThreshold Qbar) vbar :=
    ⟨hunder_mem.1.trans_le hb₁.1, hb₁.2⟩
  have hb₂_mem : b₂ ∈ Set.Ioo (cdfPosThreshold Qbar) vbar :=
    ⟨hunder_mem.1.trans_le hb₂.1, hb₂.2⟩
  have hL₁ : 1 ≤ baselineShadeRatio Qbar f vbar b₁ := by
    rw [← hrat_eq]
    exact hmono_L.monotoneOn hunder_mem hb₁_mem hb₁.1
  have hL_lt : baselineShadeRatio Qbar f vbar b₁ < baselineShadeRatio Qbar f vbar b₂ :=
    hmono_L hb₁_mem hb₂_mem hlt
  have hη₁ : 1 ≤ drbsEta Qbar f vbar b₁ := Real.one_le_logMeanOneInv hL₁
  have hη_lt : drbsEta Qbar f vbar b₁ < drbsEta Qbar f vbar b₂ :=
    Real.strictMonoOn_logMeanOneInv hL₁ (hL₁.trans hL_lt.le) hL_lt
  have hη₂_gt : 1 < drbsEta Qbar f vbar b₂ := hη₁.trans_lt hη_lt
  have hFb₁_pos : 0 < cdf Qbar b₁ := cdf_pos_of_gt_cdfPosThreshold hb₁_mem.1
  have hFb₁_lt1 : cdf Qbar b₁ < 1 := (monotone_cdf Qbar hb₁.2.le).trans_lt hF_lt1
  have hFb_lt : cdf Qbar b₁ < cdf Qbar b₂ :=
    hmono_F ⟨hb₁_mem.1.le, hb₁.2.le⟩ ⟨hb₂_mem.1.le, hb₂.2.le⟩ hlt
  have hFb₂_half : cdf Qbar b₂ ≤ 1 / 2 := (monotone_cdf Qbar hb₂.2.le).trans hF_half.le
  rw [drbsCharG_eq_kernelG, drbsCharG_eq_kernelG]
  have hstep1 : drbsKernelG (cdf Qbar b₁) (drbsEta Qbar f vbar b₁) <
      drbsKernelG (cdf Qbar b₁) (drbsEta Qbar f vbar b₂) :=
    strictMonoOn_drbsKernelG_right hFb₁_pos hFb₁_lt1 hη₁ hη₂_gt.le hη_lt
  have hstep2 : drbsKernelG (cdf Qbar b₁) (drbsEta Qbar f vbar b₂) <
      drbsKernelG (cdf Qbar b₂) (drbsEta Qbar f vbar b₂) :=
    strictMonoOn_drbsKernelG_left hη₂_gt
      ⟨(cdf_nonneg Qbar b₁), (monotone_cdf Qbar hb₁.2.le).trans hF_half.le⟩
      ⟨(cdf_nonneg Qbar b₂), hFb₂_half⟩ hFb_lt
  exact hstep1.trans hstep2

/-- Continuity of the characteristic function $g$ on $[\underline{v}, \bar{v})$. -/
theorem continuousOn_drbsCharG {Qbar : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar : ℝ} (hvbar : 0 < vbar)
    (hF_pos : 0 < cdf Qbar vbar) (hF_lt : cdf Qbar vbar < 1) :
    ContinuousOn (drbsCharG Qbar f vbar) (Set.Ico (baselineOptimalBid Qbar f vbar) vbar) := by
  have hunder_mem :=
    baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt
  have hrat_eq :=
    baselineShadeRatio_baselineOptimalBid hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt
  have hmono_L := strictMonoOn_baselineShadeRatio hQbar hf_meas hf_cont hF_lc hF0 hF_lt
  have hcont_L := continuousOn_baselineShadeRatio hQbar hf_meas hf_cont hF_lc hF0 hF_lt
  have hsub_Ioo : Set.Ico (baselineOptimalBid Qbar f vbar) vbar ⊆
      Set.Ioo (cdfPosThreshold Qbar) vbar :=
    fun b hb ↦ ⟨hunder_mem.1.trans_le hb.1, hb.2⟩
  have hcont_η : ContinuousOn (drbsEta Qbar f vbar)
      (Set.Ico (baselineOptimalBid Qbar f vbar) vbar) := by
    refine Real.continuousOn_logMeanOneInv.comp (hcont_L.mono hsub_Ioo) fun b hb ↦ ?_
    change 1 ≤ baselineShadeRatio Qbar f vbar b
    rw [← hrat_eq]
    exact hmono_L.monotoneOn hunder_mem (hsub_Ioo hb) hb.1
  have hcont_F : ContinuousOn (cdf Qbar) (Set.Ico (baselineOptimalBid Qbar f vbar) vbar) :=
    (continuous_cdf_of_withDensity hQbar).continuousOn
  have hcont_J : ContinuousOn (drbsCharJ Qbar f vbar)
      (Set.Ico (baselineOptimalBid Qbar f vbar) vbar) := by
    change ContinuousOn
      (fun b ↦ cdf Qbar b + drbsEta Qbar f vbar b - cdf Qbar b * drbsEta Qbar f vbar b)
      (Set.Ico (baselineOptimalBid Qbar f vbar) vbar)
    exact (hcont_F.add hcont_η).sub (hcont_F.mul hcont_η)
  have hη_pos : ∀ b ∈ Set.Ico (baselineOptimalBid Qbar f vbar) vbar,
      0 < drbsEta Qbar f vbar b := fun b _ ↦ Real.logMeanOneInv_pos _
  have hJ_pos : ∀ b ∈ Set.Ico (baselineOptimalBid Qbar f vbar) vbar,
      0 < drbsCharJ Qbar f vbar b := by
    intro b hb
    have hL1 : 1 ≤ baselineShadeRatio Qbar f vbar b := by
      rw [← hrat_eq]
      exact hmono_L.monotoneOn hunder_mem (hsub_Ioo hb) hb.1
    exact drbsKernelG_J_pos ((monotone_cdf Qbar hb.2.le).trans_lt hF_lt)
      (Real.one_le_logMeanOneInv hL1)
  change ContinuousOn
    (fun b ↦ Real.log (drbsEta Qbar f vbar b) - Real.log (drbsCharJ Qbar f vbar b) -
      (cdf Qbar b * Real.log (drbsEta Qbar f vbar b)) / drbsCharJ Qbar f vbar b)
    (Set.Ico (baselineOptimalBid Qbar f vbar) vbar)
  exact ((hcont_η.log fun b hb ↦ (hη_pos b hb).ne').sub
    (hcont_J.log fun b hb ↦ (hJ_pos b hb).ne')).sub
    ((hcont_F.mul (hcont_η.log fun b hb ↦ (hη_pos b hb).ne')).div hcont_J
      fun b hb ↦ (hJ_pos b hb).ne')

/-- Value at the lower endpoint: $g(\underline{v}) = 0$. -/
theorem drbsCharG_baselineOptimalBid_eq_zero {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar : ℝ} (hvbar : 0 < vbar)
    (hF_pos : 0 < cdf Qbar vbar) (hF_lt : cdf Qbar vbar < 1) :
    drbsCharG Qbar f vbar (baselineOptimalBid Qbar f vbar) = 0 := by
  have hrat :=
    baselineShadeRatio_baselineOptimalBid hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt
  rw [drbsCharG_eq_kernelG, drbsEta_def, hrat, Real.logMeanOneInv_one, drbsKernelG_one]

/-- Left limit of the characteristic function at the upper endpoint:
$\lim_{b \to \bar{v}^-} g(b) = -\log(1 - F(\bar{v}))$. -/
theorem tendsto_drbsCharG_nhdsLT {Qbar : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar : ℝ} (hvbar : 0 < vbar)
    (hF_pos : 0 < cdf Qbar vbar) (hF_lt : cdf Qbar vbar < 1) :
    Filter.Tendsto (drbsCharG Qbar f vbar) (𝓝[<] vbar) (𝓝 (-Real.log (1 - cdf Qbar vbar))) := by
  have hcv : cdfPosThreshold Qbar < vbar := cdfPosThreshold_lt hQbar hF0 hF_pos
  have hL_lim :=
    tendsto_baselineShadeRatio_nhdsLT hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt
  have hη_lim : Tendsto (drbsEta Qbar f vbar) (𝓝[<] vbar) atTop :=
    Real.tendsto_logMeanOneInv_atTop.comp hL_lim
  have hF_lim : Tendsto (cdf Qbar) (𝓝[<] vbar) (𝓝 (cdf Qbar vbar)) :=
    (continuous_cdf_of_withDensity hQbar).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hF_inv_η : Tendsto (fun b ↦ cdf Qbar b / drbsEta Qbar f vbar b) (𝓝[<] vbar) (𝓝 0) :=
    hF_lim.div_atTop hη_lim
  have harg_lim : Tendsto (fun b ↦ 1 - cdf Qbar b + cdf Qbar b / drbsEta Qbar f vbar b)
      (𝓝[<] vbar) (𝓝 (1 - cdf Qbar vbar)) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hF_lim).add hF_inv_η
    simpa only [add_zero] using h1
  have h1F_pos : 0 < 1 - cdf Qbar vbar := sub_pos.mpr hF_lt
  have hterm1 : Tendsto
      (fun b ↦ -Real.log (1 - cdf Qbar b + cdf Qbar b / drbsEta Qbar f vbar b))
      (𝓝[<] vbar) (𝓝 (-Real.log (1 - cdf Qbar vbar))) :=
    (Real.continuousAt_log h1F_pos.ne').neg.tendsto.comp harg_lim
  have hlog_div : Tendsto (fun b ↦ Real.log (drbsEta Qbar f vbar b) / drbsEta Qbar f vbar b)
      (𝓝[<] vbar) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hη_lim
  have hratio_lim : Tendsto
      (fun b ↦ cdf Qbar b / (1 - cdf Qbar b + cdf Qbar b / drbsEta Qbar f vbar b))
      (𝓝[<] vbar) (𝓝 (cdf Qbar vbar / (1 - cdf Qbar vbar))) :=
    hF_lim.div harg_lim h1F_pos.ne'
  have hterm2 : Tendsto
      (fun b ↦ (cdf Qbar b * Real.log (drbsEta Qbar f vbar b)) / drbsCharJ Qbar f vbar b)
      (𝓝[<] vbar) (𝓝 0) := by
    have hmul : Tendsto
        (fun b ↦ (cdf Qbar b / (1 - cdf Qbar b + cdf Qbar b / drbsEta Qbar f vbar b)) *
          (Real.log (drbsEta Qbar f vbar b) / drbsEta Qbar f vbar b))
        (𝓝[<] vbar) (𝓝 ((cdf Qbar vbar / (1 - cdf Qbar vbar)) * 0)) :=
      hratio_lim.mul hlog_div
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [hη_lim.eventually_gt_atTop 1] with b hηb
    have hη_ne : drbsEta Qbar f vbar b ≠ 0 := (zero_lt_one.trans hηb).ne'
    rw [drbsCharJ_def]
    field_simp [hη_ne]
    ring
  have hcomb : Tendsto
      (fun b ↦ -Real.log (1 - cdf Qbar b + cdf Qbar b / drbsEta Qbar f vbar b) -
        (cdf Qbar b * Real.log (drbsEta Qbar f vbar b)) / drbsCharJ Qbar f vbar b)
      (𝓝[<] vbar) (𝓝 (-Real.log (1 - cdf Qbar vbar) - 0)) :=
    hterm1.sub hterm2
  rw [sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hη_lim.eventually_gt_atTop 1, Ioo_mem_nhdsLT hcv] with b hηb hb_Ioo
  have hη0 : 0 < drbsEta Qbar f vbar b := zero_lt_one.trans hηb
  have hFb_lt1 : cdf Qbar b < 1 := (monotone_cdf Qbar hb_Ioo.2.le).trans_lt hF_lt
  have harg_pos : 0 < 1 - cdf Qbar b + cdf Qbar b / drbsEta Qbar f vbar b := by
    have h1Fb : 0 < 1 - cdf Qbar b := sub_pos.mpr hFb_lt1
    have hdiv_nn : 0 ≤ cdf Qbar b / drbsEta Qbar f vbar b :=
      div_nonneg (cdf_nonneg Qbar b) hη0.le
    linarith
  have hJ_eq : drbsCharJ Qbar f vbar b =
      drbsEta Qbar f vbar b * (1 - cdf Qbar b + cdf Qbar b / drbsEta Qbar f vbar b) := by
    rw [drbsCharJ_def]
    field_simp [hη0.ne']
    ring
  rw [drbsCharG_def, hJ_eq, Real.log_mul hη0.ne' harg_pos.ne']
  ring

/-! ### Existence and uniqueness of the root $g(b) = \delta_X$ -/

/-- Existence and uniqueness of the solution to $g(b) = \delta_X$ on $[\underline{v}, \bar{v})$ for
every $0 \le \delta_X < -\log(1 - F(\bar{v}))$. -/
theorem existsUnique_drbsCharG_eq_of_nonneg {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar deltaX : ℝ} (hvbar : 0 < vbar)
    (hF_pos : 0 < cdf Qbar vbar) (hF_half : cdf Qbar vbar < 1 / 2)
    (hδX0 : 0 ≤ deltaX) (hδX_lt : deltaX < -Real.log (1 - cdf Qbar vbar)) :
    ∃! b ∈ Set.Ico (baselineOptimalBid Qbar f vbar) vbar, drbsCharG Qbar f vbar b = deltaX := by
  have hF_lt1 : cdf Qbar vbar < 1 := hF_half.trans (by norm_num)
  set vunder := baselineOptimalBid Qbar f vbar
  have hunder_mem :=
    baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt1
  have hmono :=
    strictMonoOn_drbsCharG hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_half
  have hcont :=
    continuousOn_drbsCharG hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt1
  have hg0 :=
    drbsCharG_baselineOptimalBid_eq_zero hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt1
  have hlim :=
    tendsto_drbsCharG_nhdsLT hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt1
  obtain ⟨b₂, hb₂_gt, hb₂_mem⟩ :=
    ((hlim.eventually (eventually_gt_nhds hδX_lt)).and (Ioo_mem_nhdsLT hunder_mem.2)).exists
  have hsub : Set.Icc vunder b₂ ⊆ Set.Ico vunder vbar :=
    fun b hb ↦ ⟨hb.1, hb.2.trans_lt hb₂_mem.2⟩
  obtain ⟨b, hb_icc, hgb⟩ :=
    intermediate_value_Icc hb₂_mem.1.le (hcont.mono hsub) ⟨hg0.symm ▸ hδX0, hb₂_gt.le⟩
  refine ⟨b, ⟨hsub hb_icc, hgb⟩, fun b' ⟨hb'_mem, hgb'⟩ ↦ ?_⟩
  exact hmono.injOn hb'_mem (hsub hb_icc) (hgb'.trans hgb.symm)

private lemma drbsOptimalBidForValue_eq_of_mem_Ico {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar deltaX b₀ : ℝ} (hvbar : 0 < vbar)
    (hF_pos : 0 < cdf Qbar vbar) (hF_half : cdf Qbar vbar < 1 / 2)
    (hb₀_mem : b₀ ∈ Set.Ico (baselineOptimalBid Qbar f vbar) vbar)
    (hb₀_eq : drbsCharG Qbar f vbar b₀ = deltaX) :
    drbsOptimalBidForValue Qbar f vbar deltaX = b₀ := by
  have hmono :=
    strictMonoOn_drbsCharG hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_half
  rw [drbsOptimalBidForValue_def]
  have hub : ∀ b ∈ {b ∈ Set.Ico (baselineOptimalBid Qbar f vbar) vbar |
      drbsCharG Qbar f vbar b ≤ deltaX}, b ≤ b₀ := by
    intro b hb
    by_contra! hlt
    have hgt := hmono hb₀_mem hb.1 hlt
    linarith [hb.2]
  exact le_antisymm (csSup_le ⟨b₀, hb₀_mem, hb₀_eq.le⟩ hub)
    (le_csSup ⟨b₀, hub⟩ ⟨hb₀_mem, hb₀_eq.le⟩)

/-- Membership of `drbsOptimalBidForValue` in $[\underline{v}, \bar{v})$ and satisfaction of the
characteristic equation $g(b^*) = \delta_X$ for $0 \le \delta_X < -\log(1 - F(\bar{v}))$. -/
theorem drbsOptimalBidForValue_spec {Qbar : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar deltaX : ℝ} (hvbar : 0 < vbar)
    (hF_pos : 0 < cdf Qbar vbar) (hF_half : cdf Qbar vbar < 1 / 2)
    (hδX0 : 0 ≤ deltaX) (hδX_lt : deltaX < -Real.log (1 - cdf Qbar vbar)) :
    drbsOptimalBidForValue Qbar f vbar deltaX ∈ Set.Ico (baselineOptimalBid Qbar f vbar) vbar ∧
      drbsCharG Qbar f vbar (drbsOptimalBidForValue Qbar f vbar deltaX) = deltaX := by
  obtain ⟨b₀, ⟨hb₀_mem, hb₀_eq⟩, _⟩ :=
    existsUnique_drbsCharG_eq_of_nonneg hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_half
      hδX0 hδX_lt
  have heq := drbsOptimalBidForValue_eq_of_mem_Ico hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos
    hF_half hb₀_mem hb₀_eq
  simpa only [heq] using ⟨hb₀_mem, hb₀_eq⟩

/-- For $0 < \delta_X < -\log(1 - F(\bar{v}))$, `drbsOptimalBidForValue` lies strictly inside
$(\underline{v}, \bar{v})$. -/
theorem drbsOptimalBidForValue_mem_Ioo {Qbar : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar deltaX : ℝ} (hvbar : 0 < vbar)
    (hF_pos : 0 < cdf Qbar vbar) (hF_half : cdf Qbar vbar < 1 / 2)
    (hδX0 : 0 < deltaX) (hδX_lt : deltaX < -Real.log (1 - cdf Qbar vbar)) :
    drbsOptimalBidForValue Qbar f vbar deltaX ∈ Set.Ioo (baselineOptimalBid Qbar f vbar) vbar := by
  have hspec := drbsOptimalBidForValue_spec hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_half
    hδX0.le hδX_lt
  have hg0 := drbsCharG_baselineOptimalBid_eq_zero hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos
    (hF_half.trans (by norm_num))
  refine ⟨lt_of_le_of_ne hspec.1.1 fun heq ↦ ?_, hspec.1.2⟩
  rw [← heq, hg0] at hspec
  linarith

/-- At $\delta_X = 0$, the DRBS optimal bid reduces to the baseline optimal bid at $\bar{v}$. -/
theorem drbsOptimalBidForValue_zero_right {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar : ℝ} (hvbar : 0 < vbar)
    (hF_pos : 0 < cdf Qbar vbar) (hF_half : cdf Qbar vbar < 1 / 2) :
    drbsOptimalBidForValue Qbar f vbar 0 = baselineOptimalBid Qbar f vbar := by
  have hF_lt1 : cdf Qbar vbar < 1 := hF_half.trans (by norm_num)
  have hunder_mem :=
    baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt1
  have hg0 :=
    drbsCharG_baselineOptimalBid_eq_zero hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt1
  exact drbsOptimalBidForValue_eq_of_mem_Ico hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos
    hF_half ⟨le_rfl, hunder_mem.2⟩ hg0

/-- Existence and uniqueness of the root of $g(b) = \delta_X$ in the closed interval
$[\underline{v}, \bar{v}]$ for $0 < \delta_X < -\log(1 - F(\bar{v}))$ and
$0 < F(\bar{v}) < 1 / 2$. -/
theorem existsUnique_drbsCharG_eq {Qbar : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar deltaX : ℝ} (hvbar : 0 < vbar)
    (hF_pos : 0 < cdf Qbar vbar) (hF_half : cdf Qbar vbar < 1 / 2)
    (hδX0 : 0 < deltaX) (hδX_lt : deltaX < -Real.log (1 - cdf Qbar vbar)) :
    ∃! b ∈ Set.Icc (baselineOptimalBid Qbar f vbar) vbar, drbsCharG Qbar f vbar b = deltaX := by
  obtain ⟨b, hb_mem, hb_uniq⟩ := existsUnique_drbsCharG_eq_of_nonneg hQbar hf_meas hf_cont hF_lc
    hF0 hvbar hF_pos hF_half hδX0.le hδX_lt
  refine ⟨b, ⟨⟨hb_mem.1.1, hb_mem.1.2.le⟩, hb_mem.2⟩, fun b' ⟨hb'_icc, hgb'⟩ ↦ ?_⟩
  rcases hb'_icc.2.eq_or_lt with hb'_eq | hb'_lt
  · rw [hb'_eq] at hgb'
    have hrat_self : baselineShadeRatio Qbar f vbar vbar = 0 :=
      baselineShadeRatio_self Qbar f vbar
    have hg_self : drbsCharG Qbar f vbar vbar = 0 := by
      rw [drbsCharG_eq_kernelG, drbsEta_def, hrat_self, Real.logMeanOneInv_of_le_one zero_le_one,
        drbsKernelG_one]
    linarith
  · exact hb_uniq b' ⟨⟨hb'_icc.1, hb'_lt⟩, hgb'⟩

/-! ### Global optimality of the DRBS bid for the max-min expected surplus problem -/

private lemma cdf_pos_of_lt_neg_log {Qbar : Measure ℝ} {vbar deltaX : ℝ}
    (hδX0 : 0 < deltaX) (hδX_lt : deltaX < -Real.log (1 - cdf Qbar vbar)) :
    0 < cdf Qbar vbar := by
  by_contra! hle
  have h0 : cdf Qbar vbar = 0 := le_antisymm hle (cdf_nonneg Qbar vbar)
  rw [h0, sub_zero, Real.log_one, neg_zero] at hδX_lt
  linarith

private lemma neg_log_one_sub_le_of_cdf_le {Qbar : Measure ℝ} {b b_min deltaX : ℝ}
    (hb_le : cdf Qbar b ≤ cdf Qbar b_min) (hb_lt1 : cdf Qbar b < 1)
    (hmin : cdf Qbar b_min = 1 - Real.exp (-deltaX)) :
    -Real.log (1 - cdf Qbar b) ≤ deltaX := by
  have h1Fb : 0 < 1 - cdf Qbar b := sub_pos.mpr hb_lt1
  have hexp : Real.exp (-deltaX) ≤ 1 - cdf Qbar b := by linarith
  have hlog : -deltaX ≤ Real.log (1 - cdf Qbar b) := by
    rw [← Real.log_exp (-deltaX)]
    exact Real.log_le_log (Real.exp_pos _) hexp
  linarith

private lemma drbsSurplusFun_lt_of_ne {Qbar : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {vbar deltaX : ℝ} (hvbar : 0 < vbar)
    (hδX0 : 0 < deltaX) (hδX_lt : deltaX < -Real.log (1 - cdf Qbar vbar))
    (hF_half : cdf Qbar vbar < 1 / 2)
    {b : ℝ} (hbv : b ≤ vbar)
    (hbb : b ≠ drbsOptimalBidForValue Qbar f vbar deltaX) :
    (vbar - b) * InformationTheory.binaryKLMin (cdf Qbar b) deltaX <
      (vbar - drbsOptimalBidForValue Qbar f vbar deltaX) *
        InformationTheory.binaryKLMin (cdf Qbar (drbsOptimalBidForValue Qbar f vbar deltaX))
          deltaX := by
  have hF_pos : 0 < cdf Qbar vbar := cdf_pos_of_lt_neg_log hδX0 hδX_lt
  have hF_lt1 : cdf Qbar vbar < 1 := hF_half.trans (by norm_num)
  set c := cdfPosThreshold Qbar
  set vunder := baselineOptimalBid Qbar f vbar
  set b_star := drbsOptimalBidForValue Qbar f vbar deltaX
  set D : ℝ → ℝ := fun x ↦ (vbar - x) * InformationTheory.binaryKLMin (cdf Qbar x) deltaX
  have hcv : c < vbar := cdfPosThreshold_lt hQbar hF0 hF_pos
  have hunder_mem :=
    baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt1
  have hb_star_mem := drbsOptimalBidForValue_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0
    hvbar hF_pos hF_half hδX0 hδX_lt
  have hgb_star : drbsCharG Qbar f vbar b_star = deltaX :=
    (drbsOptimalBidForValue_spec hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_half
      hδX0.le hδX_lt).2
  have hb_star_c : c < b_star := hunder_mem.1.trans hb_star_mem.1
  have hp_star_pos : 0 < cdf Qbar b_star := cdf_pos_of_gt_cdfPosThreshold hb_star_c
  have hp_star_lt1 : cdf Qbar b_star < 1 :=
    (monotone_cdf Qbar hb_star_mem.2.le).trans_lt hF_lt1
  have hrat_eq :=
    baselineShadeRatio_baselineOptimalBid hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_lt1
  have hmono_L :=
    strictMonoOn_baselineShadeRatio hQbar hf_meas hf_cont hF_lc hF0 hF_lt1
  have hL_star : 1 < baselineShadeRatio Qbar f vbar b_star := by
    rw [← hrat_eq]
    exact hmono_L hunder_mem ⟨hb_star_c, hb_star_mem.2⟩ hb_star_mem.1
  have hη_star : 1 < drbsEta Qbar f vbar b_star := Real.one_lt_logMeanOneInv hL_star
  have hKL_star := drbsKernelG_eq_valueKLRate hp_star_pos hp_star_lt1 hη_star.le
  set q_star := cdf Qbar b_star / (cdf Qbar b_star + drbsEta Qbar f vbar b_star -
    cdf Qbar b_star * drbsEta Qbar f vbar b_star)
  have hq_star_pos : 0 < q_star := hKL_star.1
  have hq_star_le : q_star ≤ cdf Qbar b_star := hKL_star.2.1
  have hq_star_lt1 : q_star < 1 := hKL_star.2.2.1
  have hrate_star : valueKLRate (cdf Qbar b_star) q_star = deltaX := by
    rw [← hKL_star.2.2.2]
    exact hgb_star
  have hδX_star_lt : deltaX < -Real.log (1 - cdf Qbar b_star) := by
    have hanti := strictAntiOn_valueKLRate hp_star_pos hp_star_lt1
      ⟨le_rfl, hp_star_pos.le⟩ ⟨hq_star_pos.le, hq_star_le⟩ hq_star_pos
    rw [valueKLRate_zero, hrate_star] at hanti
    exact hanti
  have hmin_star_eq : InformationTheory.binaryKLMin (cdf Qbar b_star) deltaX = q_star := by
    obtain ⟨q₀, ⟨hq₀_icc, hkl₀⟩, huniq⟩ :=
      InformationTheory.existsUnique_binaryKL_eq_of_lt_neg_log hp_star_pos hp_star_lt1
        hδX0.le hδX_star_lt
    have hq_star_icc : q_star ∈ Set.Icc (0 : ℝ) (cdf Qbar b_star) := ⟨hq_star_pos.le, hq_star_le⟩
    have hkl_qstar : InformationTheory.binaryKL ⟨q_star, hq_star_pos.le, hq_star_lt1.le⟩
        ⟨cdf Qbar b_star, hp_star_pos.le, hp_star_lt1.le⟩ = ENNReal.ofReal deltaX := by
      have h1 : ENNReal.ofReal (valueKLRate (cdf Qbar b_star) q_star) =
          InformationTheory.binaryKL ⟨q_star, hq_star_pos.le, hq_star_lt1.le⟩
            ⟨cdf Qbar b_star, hp_star_pos.le, hp_star_lt1.le⟩ := by
        -- Use `valueKLRate` identity via `drbsKernelG`
        have h1p : 0 < 1 - cdf Qbar b_star := sub_pos.mpr hp_star_lt1
        have h1q : 0 < 1 - q_star := sub_pos.mpr hq_star_lt1
        rw [InformationTheory.binaryKL_of_pos_of_lt_one
          ⟨q_star, hq_star_pos.le, hq_star_lt1.le⟩ hp_star_pos hp_star_lt1, valueKLRate_def]
      rw [← h1, hrate_star]
    have hkl_bmin := InformationTheory.binaryKL_binaryKLMin_eq hp_star_pos hp_star_lt1
      hδX0.le hδX_star_lt
    have hbmin_icc : InformationTheory.binaryKLMin (cdf Qbar b_star) deltaX ∈
        Set.Icc (0 : ℝ) (cdf Qbar b_star) :=
      ⟨InformationTheory.binaryKLMin_nonneg _ _,
        InformationTheory.binaryKLMin_le_self hp_star_pos.le hp_star_lt1.le⟩
    exact (huniq _ ⟨hbmin_icc, hkl_bmin⟩).trans (huniq q_star ⟨hq_star_icc, hkl_qstar⟩).symm
  have hD_star_pos : 0 < D b_star := by
    dsimp [D]
    rw [hmin_star_eq]
    exact mul_pos (sub_pos.mpr hb_star_mem.2) hq_star_pos
  have hp_thr_pos : 0 < 1 - Real.exp (-deltaX) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδX0))
  have hp_thr_lt : 1 - Real.exp (-deltaX) < cdf Qbar vbar := by
    have h1F : 0 < 1 - cdf Qbar vbar := sub_pos.mpr hF_lt1
    have hlog : Real.log (1 - cdf Qbar vbar) < -deltaX := by linarith
    have hexp : 1 - cdf Qbar vbar < Real.exp (-deltaX) := by
      rw [← Real.log_exp (-deltaX)] at hlog
      exact (Real.log_lt_log_iff h1F (Real.exp_pos _)).mp hlog
    linarith
  have hivt : 1 - Real.exp (-deltaX) ∈ Set.Icc (cdf Qbar c) (cdf Qbar vbar) := by
    rw [cdf_cdfPosThreshold_eq_zero hQbar hF0]
    exact ⟨hp_thr_pos.le, hp_thr_lt.le⟩
  obtain ⟨b_min, hb_min_icc, hb_min_eq⟩ := intermediate_value_Icc hcv.le
    (continuous_cdf_of_withDensity hQbar).continuousOn hivt
  have hmono_F := strictMonoOn_cdf_Icc hQbar hf_meas hf_cont hF_lc hF0 hF_lt1
  have hb_min_lt_star : b_min < b_star := by
    by_contra! hle
    have hF_le : cdf Qbar b_star ≤ cdf Qbar b_min :=
      hmono_F.monotoneOn ⟨hb_star_c.le, hb_star_mem.2.le⟩ hb_min_icc hle
    have hlog_le := neg_log_one_sub_le_of_cdf_le hF_le hp_star_lt1 hb_min_eq
    linarith
  rcases le_or_gt b b_min with hbb_min | hb_min_b
  · have hFb_le : cdf Qbar b ≤ cdf Qbar b_min := monotone_cdf Qbar hbb_min
    have hFb_lt1 : cdf Qbar b < 1 := (monotone_cdf Qbar hbv).trans_lt hF_lt1
    have hlog_le := neg_log_one_sub_le_of_cdf_le hFb_le hFb_lt1 hb_min_eq
    have hzero : InformationTheory.binaryKLMin (cdf Qbar b) deltaX = 0 :=
      InformationTheory.binaryKLMin_eq_zero_of_neg_log_le (cdf_nonneg Qbar b) hFb_lt1 hlog_le
    rw [hzero, mul_zero]
    exact hD_star_pos
  · have hb_min_c : c < b_min := by
      refine lt_of_le_of_ne hb_min_icc.1 fun heq ↦ ?_
      rw [← heq, cdf_cdfPosThreshold_eq_zero hQbar hF0] at hb_min_eq
      linarith
    have hcont_D : ContinuousOn D (Set.Icc b_min vbar) := by
      refine (continuousOn_const.sub continuousOn_id).mul ?_
      refine (InformationTheory.continuousOn_binaryKLMin_left hδX0.le).comp
        (continuous_cdf_of_withDensity hQbar).continuousOn fun x hx ↦ ?_
      exact ⟨cdf_nonneg Qbar x, (monotone_cdf Qbar hx.2).trans_lt hF_lt1⟩
    have hderiv_D : ∀ x ∈ Set.Ioo b_min vbar, ∃ η_p : ℝ,
        1 < η_p ∧
        drbsKernelG (cdf Qbar x) η_p = deltaX ∧
        0 < InformationTheory.binaryKLMin (cdf Qbar x) deltaX ∧
        HasDerivAt D
          (InformationTheory.binaryKLMin (cdf Qbar x) deltaX *
            (Real.logMean η_p 1 / baselineShadeRatio Qbar f vbar x - 1)) x := by
      intro x hx
      have hxc : c < x := hb_min_c.trans hx.1
      have hx_mem : x ∈ Set.Ioo c vbar := ⟨hxc, hx.2⟩
      have hpx_gt : 1 - Real.exp (-deltaX) < cdf Qbar x := by
        rw [← hb_min_eq]
        exact hmono_F hb_min_icc ⟨hxc.le, hx.2.le⟩ hx.1
      have hpx_pos : 0 < cdf Qbar x := hp_thr_pos.trans hpx_gt
      have hpx_lt1 : cdf Qbar x < 1 := (monotone_cdf Qbar hx.2.le).trans_lt hF_lt1
      have hδX_x : deltaX < -Real.log (1 - cdf Qbar x) := by
        have h1F : 0 < 1 - cdf Qbar x := sub_pos.mpr hpx_lt1
        have hexp : 1 - cdf Qbar x < Real.exp (-deltaX) := by linarith
        have hlog : Real.log (1 - cdf Qbar x) < -deltaX := by
          rw [← Real.log_exp (-deltaX)]
          exact Real.log_lt_log h1F hexp
        linarith
      set p := cdf Qbar x
      set q := InformationTheory.binaryKLMin p deltaX
      have hq_pos : 0 < q := InformationTheory.binaryKLMin_pos hpx_pos hpx_lt1 hδX0.le hδX_x
      have hqp : q < p := InformationTheory.binaryKLMin_lt_self hpx_pos hpx_lt1 hδX0
      have hq1 : q < 1 := hqp.trans hpx_lt1
      have hprimal := drbsKernelG_primal_eq hpx_pos hpx_lt1 hq_pos hqp
      set η_p := ((1 - q) * p) / (q * (1 - p))
      have hη_p : 1 < η_p := hprimal.1
      have hkl_x : valueKLRate p q = deltaX := by
        have hkl := InformationTheory.binaryKL_binaryKLMin_eq hpx_pos hpx_lt1 hδX0.le hδX_x
        have h1 : ENNReal.ofReal (valueKLRate p q) =
            InformationTheory.binaryKL ⟨q, hq_pos.le, hq1.le⟩
              ⟨p, hpx_pos.le, hpx_lt1.le⟩ := by
          rw [InformationTheory.binaryKL_of_pos_of_lt_one ⟨q, hq_pos.le, hq1.le⟩ hpx_pos hpx_lt1,
            valueKLRate_def]
        have hkl' : ENNReal.ofReal (valueKLRate p q) = ENNReal.ofReal deltaX := h1.trans hkl
        have hrate_nn : 0 ≤ valueKLRate p q := by
          have hanti := (strictAntiOn_valueKLRate hpx_pos hpx_lt1).antitoneOn
            ⟨hq_pos.le, hqp.le⟩ ⟨hpx_pos.le, le_rfl⟩ hqp.le
          rwa [valueKLRate_self hpx_pos.ne' (sub_pos.mpr hpx_lt1).ne'] at hanti
        exact (ENNReal.ofReal_eq_ofReal_iff hrate_nn hδX0.le).mp hkl'
      have hG_eq : drbsKernelG p η_p = deltaX := hprimal.2.2.trans hkl_x
      have hdF : HasDerivAt (cdf Qbar) (f x) x :=
        hasDerivAt_cdf_of_gt_of_cdf_lt_one hQbar hf_meas hf_cont hF_lc hF0 hxc hpx_lt1
      have hdq : HasDerivAt (fun t ↦ InformationTheory.binaryKLMin t deltaX)
          ((p - q) / (p * (1 - p) * Real.log η_p)) p :=
        InformationTheory.hasDerivAt_binaryKLMin_left hδX0 hpx_gt hpx_lt1
      have hdqb : HasDerivAt (fun t ↦ InformationTheory.binaryKLMin (cdf Qbar t) deltaX)
          (((p - q) / (p * (1 - p) * Real.log η_p)) * f x) x :=
        hdq.comp x hdF
      have hdsub : HasDerivAt (fun t : ℝ ↦ vbar - t) (-1) x := by
        simpa using (hasDerivAt_id' x).const_sub vbar
      have hdD := hdsub.fun_mul hdqb
      refine ⟨η_p, hη_p, hG_eq, hq_pos, hdD.congr_deriv ?_⟩
      have hfx : 0 < f x := pdf_pos_of_gt_of_cdf_lt_one hQbar hf_meas hf_cont hF_lc hF0 hxc hpx_lt1
      have hvx : 0 < vbar - x := sub_pos.mpr hx.2
      have hlog_ne : Real.log η_p ≠ 0 := (Real.log_pos hη_p).ne'
      have h1p_ne : 1 - p ≠ 0 := (sub_pos.mpr hpx_lt1).ne'
      have h1q_ne : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
      rw [Real.logMean_one_left hη_p.ne', baselineShadeRatio_def]
      change (-1) * q + (vbar - x) * (((p - q) / (p * (1 - p) * Real.log η_p)) * f x) =
        q * (((((1 - q) * p) / (q * (1 - p)) - 1) / Real.log η_p) /
          (p / ((vbar - x) * f x)) - 1)
      field_simp [hpx_pos.ne', h1p_ne, hq_pos.ne', h1q_ne, hlog_ne, hvx.ne', hfx.ne']
      ring
    rcases lt_or_gt_of_ne hbb with hlt | hgt
    · have hstrict : StrictMonoOn D (Set.Icc b_min b_star) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc b_min b_star) (f' := deriv D)
          (hcont_D.mono (Set.Icc_subset_Icc_right hb_star_mem.2.le)) (fun x hx ↦ ?_)
          (fun x hx ↦ ?_)
        · rw [interior_Icc] at hx
          obtain ⟨η_p, _, _, _, hdD⟩ := hderiv_D x ⟨hx.1, hx.2.trans hb_star_mem.2⟩
          rw [hdD.deriv]
          exact hdD.hasDerivWithinAt
        · rw [interior_Icc] at hx
          have hx_mem : x ∈ Set.Ioo b_min vbar := ⟨hx.1, hx.2.trans hb_star_mem.2⟩
          obtain ⟨η_p, hη_p, hG_eq, hq_pos, hdD⟩ := hderiv_D x hx_mem
          rw [hdD.deriv]
          have hxc : c < x := hb_min_c.trans hx.1
          have hpx_pos : 0 < cdf Qbar x := cdf_pos_of_gt_cdfPosThreshold hxc
          have hpx_lt1 : cdf Qbar x < 1 := (monotone_cdf Qbar hx_mem.2.le).trans_lt hF_lt1
          have hfx : 0 < f x :=
            pdf_pos_of_gt_of_cdf_lt_one hQbar hf_meas hf_cont hF_lc hF0 hxc hpx_lt1
          have hLx_pos : 0 < baselineShadeRatio Qbar f vbar x := by
            rw [baselineShadeRatio_def]
            exact div_pos hpx_pos (mul_pos (sub_pos.mpr hx_mem.2) hfx)
          have hLx_lt_lm : baselineShadeRatio Qbar f vbar x < Real.logMean η_p 1 := by
            rcases le_or_gt x vunder with hxv | hvx
            · have hLx_le : baselineShadeRatio Qbar f vbar x ≤ 1 := by
                rw [← hrat_eq]
                exact hmono_L.monotoneOn ⟨hxc, hx_mem.2⟩ hunder_mem hxv
              have h1_lt : (1 : ℝ) < Real.logMean η_p 1 := by
                simpa using Real.strictMonoOn_logMean_left zero_lt_one zero_lt_one
                  (zero_lt_one.trans hη_p) hη_p
              exact hLx_le.trans_lt h1_lt
            · have hLx_ge : 1 ≤ baselineShadeRatio Qbar f vbar x := by
                rw [← hrat_eq]
                exact hmono_L.monotoneOn hunder_mem ⟨hxc, hx_mem.2⟩ hvx.le
              have hηx_ge : 1 ≤ drbsEta Qbar f vbar x := Real.one_le_logMeanOneInv hLx_ge
              have hg_lt : drbsCharG Qbar f vbar x < drbsCharG Qbar f vbar b_star :=
                strictMonoOn_drbsCharG hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_half
                  ⟨hvx.le, hx_mem.2⟩ ⟨hb_star_mem.1.le, hb_star_mem.2⟩ hx.2
              rw [drbsCharG_eq_kernelG, hgb_star, ← hG_eq] at hg_lt
              have hη_lt : drbsEta Qbar f vbar x < η_p :=
                (strictMonoOn_drbsKernelG_right hpx_pos hpx_lt1).lt_iff_lt
                  hηx_ge hη_p.le |>.mp hg_lt
              have hlm_lt := Real.strictMonoOn_logMean_left zero_lt_one
                (zero_lt_one.trans_le hηx_ge) (zero_lt_one.trans hη_p) hη_lt
              simpa [drbsEta_def, Real.logMean_logMeanOneInv hLx_ge] using hlm_lt
          have hdiv_gt : 1 < Real.logMean η_p 1 / baselineShadeRatio Qbar f vbar x :=
            (one_lt_div hLx_pos).mpr hLx_lt_lm
          exact mul_pos hq_pos (sub_pos.mpr hdiv_gt)
      exact hstrict ⟨hb_min_b.le, hlt.le⟩ ⟨hb_min_lt_star.le, le_rfl⟩ hlt
    · have hstrict : StrictAntiOn D (Set.Icc b_star vbar) := by
        refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc b_star vbar) (f' := deriv D)
          (hcont_D.mono (Set.Icc_subset_Icc_left hb_min_lt_star.le)) (fun x hx ↦ ?_)
          (fun x hx ↦ ?_)
        · rw [interior_Icc] at hx
          obtain ⟨η_p, _, _, _, hdD⟩ := hderiv_D x ⟨hb_min_lt_star.trans hx.1, hx.2⟩
          rw [hdD.deriv]
          exact hdD.hasDerivWithinAt
        · rw [interior_Icc] at hx
          have hx_mem : x ∈ Set.Ioo b_min vbar := ⟨hb_min_lt_star.trans hx.1, hx.2⟩
          obtain ⟨η_p, hη_p, hG_eq, hq_pos, hdD⟩ := hderiv_D x hx_mem
          rw [hdD.deriv]
          have hxc : c < x := hb_min_c.trans hx_mem.1
          have hpx_pos : 0 < cdf Qbar x := cdf_pos_of_gt_cdfPosThreshold hxc
          have hpx_lt1 : cdf Qbar x < 1 := (monotone_cdf Qbar hx.2.le).trans_lt hF_lt1
          have hfx : 0 < f x :=
            pdf_pos_of_gt_of_cdf_lt_one hQbar hf_meas hf_cont hF_lc hF0 hxc hpx_lt1
          have hLx_pos : 0 < baselineShadeRatio Qbar f vbar x := by
            rw [baselineShadeRatio_def]
            exact div_pos hpx_pos (mul_pos (sub_pos.mpr hx.2) hfx)
          have hvx : vunder < x := hb_star_mem.1.trans hx.1
          have hLx_ge : 1 ≤ baselineShadeRatio Qbar f vbar x := by
            rw [← hrat_eq]
            exact hmono_L.monotoneOn hunder_mem ⟨hxc, hx.2⟩ hvx.le
          have hηx_ge : 1 ≤ drbsEta Qbar f vbar x := Real.one_le_logMeanOneInv hLx_ge
          have hg_gt : drbsCharG Qbar f vbar b_star < drbsCharG Qbar f vbar x :=
            strictMonoOn_drbsCharG hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_half
              ⟨hb_star_mem.1.le, hb_star_mem.2⟩ ⟨hvx.le, hx.2⟩ hx.1
          rw [hgb_star, drbsCharG_eq_kernelG, ← hG_eq] at hg_gt
          have hη_gt : η_p < drbsEta Qbar f vbar x :=
            (strictMonoOn_drbsKernelG_right hpx_pos hpx_lt1).lt_iff_lt
              hη_p.le hηx_ge |>.mp hg_gt
          have hlm_lt := Real.strictMonoOn_logMean_left zero_lt_one
            (zero_lt_one.trans hη_p) (zero_lt_one.trans_le hηx_ge) hη_gt
          have hlm_lt' : Real.logMean η_p 1 < baselineShadeRatio Qbar f vbar x := by
            simpa [drbsEta_def, Real.logMean_logMeanOneInv hLx_ge] using hlm_lt
          have hdiv_lt : Real.logMean η_p 1 / baselineShadeRatio Qbar f vbar x < 1 :=
            (div_lt_one hLx_pos).mpr hlm_lt'
          exact mul_neg_of_pos_of_neg hq_pos (sub_neg.mpr hdiv_lt)
      exact hstrict ⟨le_rfl, hb_star_mem.2.le⟩ ⟨hgt.le, hbv⟩ hgt

/-- Strict positivity of the optimal worst-case DRBS expected surplus when
$0 \le \delta_V < -\log(1 - \bar{p})$, $0 < \delta_X < -\log(1 - F(\bar{v}))$, $F$ is
log-concave with $F(0) = 0$, and $F(\bar{v}) < 1 / 2$. -/
theorem drbsWorstCaseSurplus_drbsOptimalBid_pos {Qbar : Measure ℝ} {f : ℝ → ℝ}
    [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {a pbar deltaV deltaX : ℝ} (ha : 0 < a) (hp0 : 0 < pbar)
    (hp1 : pbar < 1) (hδV0 : 0 ≤ deltaV) (hδV_lt : deltaV < -Real.log (1 - pbar))
    (hδX0 : 0 < deltaX)
    (hδX_lt : deltaX < -Real.log (1 - cdf Qbar (drbsWorstCaseValue a pbar deltaV)))
    (hF_half : cdf Qbar (drbsWorstCaseValue a pbar deltaV) < 1 / 2) :
    0 < drbsWorstCaseSurplus Qbar a pbar deltaV deltaX
      (drbsOptimalBid Qbar f a pbar deltaV deltaX) := by
  set vbar := drbsWorstCaseValue a pbar deltaV
  set b_star := drbsOptimalBid Qbar f a pbar deltaV deltaX
  have hvbar : 0 < vbar := drbsWorstCaseValue_pos ha hp0 hp1 hδV0 hδV_lt
  have hF_pos : 0 < cdf Qbar vbar := cdf_pos_of_lt_neg_log hδX0 hδX_lt
  have hb_star_mem : b_star ∈ Set.Ioo (baselineOptimalBid Qbar f vbar) vbar :=
    drbsOptimalBidForValue_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_half
      hδX0 hδX_lt
  have hb0_mem := baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos
    (hF_half.trans (by norm_num))
  have hb_zero_ne : (0 : ℝ) ≠ b_star := by
    have hpos : 0 < b_star := (cdfPosThreshold_nonneg hF0).trans_lt (hb0_mem.1.trans hb_star_mem.1)
    exact hpos.ne
  have hlt := drbsSurplusFun_lt_of_ne hQbar hf_meas hf_cont hF_lc hF0 hvbar hδX0 hδX_lt hF_half
    hvbar.le hb_zero_ne
  have hzero : (vbar - 0) * InformationTheory.binaryKLMin (cdf Qbar 0) deltaX = 0 := by
    rw [hF0, InformationTheory.binaryKLMin_eq_zero_of_le_zero le_rfl, mul_zero]
  have hlt' : 0 < (vbar - b_star) * InformationTheory.binaryKLMin (cdf Qbar b_star) deltaX := by
    simpa only [b_star, drbsOptimalBid_def, hzero] using hlt
  change 0 < drbsWorstCaseSurplus Qbar a pbar deltaV deltaX b_star
  rw [drbsWorstCaseSurplus_eq_of_le_vbar ha hp0 hp1 hδV0 hδX0.le (hb_star_mem.2.le : b_star ≤ vbar)]
  exact hlt'

/-- **Global optimality of the DRBS optimal bid**: when $0 \le \delta_V < -\log(1 - \bar{p})$,
$0 < \delta_X < -\log(1 - F(\bar{v}))$, $F$ is log-concave with $F(0) = 0$, and
$F(\bar{v}) < 1 / 2$, `drbsOptimalBid` maximizes the worst-case expected surplus over all
nonnegative bids $b \in [0, \infty)$. -/
theorem drbsOptimalBid_isMaxOn {Qbar : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {a pbar deltaV deltaX : ℝ} (ha : 0 < a) (hp0 : 0 < pbar)
    (hp1 : pbar < 1) (hδV0 : 0 ≤ deltaV) (hδV_lt : deltaV < -Real.log (1 - pbar))
    (hδX0 : 0 < deltaX)
    (hδX_lt : deltaX < -Real.log (1 - cdf Qbar (drbsWorstCaseValue a pbar deltaV)))
    (hF_half : cdf Qbar (drbsWorstCaseValue a pbar deltaV) < 1 / 2) :
    IsMaxOn (drbsWorstCaseSurplus Qbar a pbar deltaV deltaX) (Set.Ici 0)
      (drbsOptimalBid Qbar f a pbar deltaV deltaX) := by
  set vbar := drbsWorstCaseValue a pbar deltaV
  set b_star := drbsOptimalBid Qbar f a pbar deltaV deltaX
  have hvbar : 0 < vbar := drbsWorstCaseValue_pos ha hp0 hp1 hδV0 hδV_lt
  have hF_pos : 0 < cdf Qbar vbar := cdf_pos_of_lt_neg_log hδX0 hδX_lt
  have hb_star_mem := drbsOptimalBidForValue_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0
    hvbar hF_pos hF_half hδX0 hδX_lt
  have hb_star_le : b_star ≤ vbar := hb_star_mem.2.le
  have hpos_opt : 0 < drbsWorstCaseSurplus Qbar a pbar deltaV deltaX b_star :=
    drbsWorstCaseSurplus_drbsOptimalBid_pos hQbar hf_meas hf_cont hF_lc hF0
      ha hp0 hp1 hδV0 hδV_lt hδX0 hδX_lt hF_half
  intro b (hb0 : 0 ≤ b)
  change drbsWorstCaseSurplus Qbar a pbar deltaV deltaX b ≤
    drbsWorstCaseSurplus Qbar a pbar deltaV deltaX b_star
  rcases eq_or_ne b b_star with rfl | hne
  · exact le_rfl
  · rcases le_or_gt b vbar with hbv | hvb
    · rw [drbsWorstCaseSurplus_eq_of_le_vbar ha hp0 hp1 hδV0 hδX0.le hbv,
        drbsWorstCaseSurplus_eq_of_le_vbar ha hp0 hp1 hδV0 hδX0.le hb_star_le]
      exact (drbsSurplusFun_lt_of_ne hQbar hf_meas hf_cont hF_lc hF0 hvbar hδX0 hδX_lt hF_half
        hbv hne).le
    · exact (drbsWorstCaseSurplus_nonpos_of_vbar_le ha hp0 hp1 hδV0 hb0 hvb.le).trans hpos_opt.le

/-- **Uniqueness of the DRBS optimal bid**: when $0 \le \delta_V < -\log(1 - \bar{p})$,
$0 < \delta_X < -\log(1 - F(\bar{v}))$, $F$ is log-concave with $F(0) = 0$, and
$F(\bar{v}) < 1 / 2$, any nonnegative global maximizer of the worst-case DRBS expected surplus
equals `drbsOptimalBid`. -/
theorem eq_drbsOptimalBid_of_isMaxOn {Qbar : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {a pbar deltaV deltaX : ℝ} (ha : 0 < a) (hp0 : 0 < pbar)
    (hp1 : pbar < 1) (hδV0 : 0 ≤ deltaV) (hδV_lt : deltaV < -Real.log (1 - pbar))
    (hδX0 : 0 < deltaX)
    (hδX_lt : deltaX < -Real.log (1 - cdf Qbar (drbsWorstCaseValue a pbar deltaV)))
    (hF_half : cdf Qbar (drbsWorstCaseValue a pbar deltaV) < 1 / 2)
    {b : ℝ} (hb0 : 0 ≤ b)
    (hmax : IsMaxOn (drbsWorstCaseSurplus Qbar a pbar deltaV deltaX) (Set.Ici 0) b) :
    b = drbsOptimalBid Qbar f a pbar deltaV deltaX := by
  by_contra hne
  set vbar := drbsWorstCaseValue a pbar deltaV
  set b_star := drbsOptimalBid Qbar f a pbar deltaV deltaX
  have hvbar : 0 < vbar := drbsWorstCaseValue_pos ha hp0 hp1 hδV0 hδV_lt
  have hF_pos : 0 < cdf Qbar vbar := cdf_pos_of_lt_neg_log hδX0 hδX_lt
  have hb_star_mem := drbsOptimalBidForValue_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0
    hvbar hF_pos hF_half hδX0 hδX_lt
  have hb_star_le : b_star ≤ vbar := hb_star_mem.2.le
  have hb0_mem := baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos
    (hF_half.trans (by norm_num))
  have hb_star_nonneg : 0 ≤ b_star :=
    (cdfPosThreshold_nonneg hF0).trans (hb0_mem.1.trans hb_star_mem.1).le
  have hpos_opt : 0 < drbsWorstCaseSurplus Qbar a pbar deltaV deltaX b_star :=
    drbsWorstCaseSurplus_drbsOptimalBid_pos hQbar hf_meas hf_cont hF_lc hF0
      ha hp0 hp1 hδV0 hδV_lt hδX0 hδX_lt hF_half
  have hopt_le : drbsWorstCaseSurplus Qbar a pbar deltaV deltaX b_star ≤
      drbsWorstCaseSurplus Qbar a pbar deltaV deltaX b := hmax hb_star_nonneg
  rcases le_or_gt b vbar with hbv | hvb
  · rw [drbsWorstCaseSurplus_eq_of_le_vbar ha hp0 hp1 hδV0 hδX0.le hbv,
      drbsWorstCaseSurplus_eq_of_le_vbar ha hp0 hp1 hδV0 hδX0.le hb_star_le] at hopt_le
    have hlt := drbsSurplusFun_lt_of_ne hQbar hf_meas hf_cont hF_lc hF0 hvbar hδX0 hδX_lt hF_half
      hbv hne
    have hlt' : (vbar - b) * InformationTheory.binaryKLMin (cdf Qbar b) deltaX <
        (vbar - b_star) * InformationTheory.binaryKLMin (cdf Qbar b_star) deltaX := by
      simpa only [b_star, drbsOptimalBid_def] using hlt
    exact hopt_le.not_gt hlt'
  · have hnonpos : drbsWorstCaseSurplus Qbar a pbar deltaV deltaX b ≤ 0 :=
      drbsWorstCaseSurplus_nonpos_of_vbar_le ha hp0 hp1 hδV0 hb0 hvb.le
    linarith

/-- **Main analytical solution of double distributionally robust bid shading**: when
$0 \le \delta_V < -\log(1 - \bar{p})$, $0 < \delta_X < -\log(1 - F(\bar{v}))$,
$F = \mathrm{cdf}\ \bar{Q}$ is log-concave with $F(0) = 0$, and $F(\bar{v}) < 1 / 2$, the
characteristic function $g$ is strictly increasing on $[\underline{v}, \bar{v})$,
$b^* = \mathrm{drbsOptimalBid}\ \bar{Q}\ f\ a\ \bar{p}\ \delta_V\ \delta_X$ is the unique root of
$g(b) = \delta_X$ in $[\underline{v}, \bar{v}]$ (lying strictly inside
$(\underline{v}, \bar{v})$), and $b^*$ is the unique global maximizer of the worst-case DRBS
expected surplus over $[0, \infty)$. -/
theorem drbs_main_theorem {Qbar : Measure ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure Qbar]
    (hQbar : Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : AEMeasurable f) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hF_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)))
    (hF0 : cdf Qbar 0 = 0) {a pbar deltaV deltaX : ℝ} (ha : 0 < a) (hp0 : 0 < pbar)
    (hp1 : pbar < 1) (hδV0 : 0 ≤ deltaV) (hδV_lt : deltaV < -Real.log (1 - pbar))
    (hδX0 : 0 < deltaX)
    (hδX_lt : deltaX < -Real.log (1 - cdf Qbar (drbsWorstCaseValue a pbar deltaV)))
    (hF_half : cdf Qbar (drbsWorstCaseValue a pbar deltaV) < 1 / 2) :
    let vbar := drbsWorstCaseValue a pbar deltaV
    let vunder := baselineOptimalBid Qbar f vbar
    let b_star := drbsOptimalBid Qbar f a pbar deltaV deltaX
    StrictMonoOn (drbsCharG Qbar f vbar) (Set.Ico vunder vbar) ∧
      (∃! b ∈ Set.Icc vunder vbar, drbsCharG Qbar f vbar b = deltaX) ∧
      b_star ∈ Set.Ioo vunder vbar ∧
      drbsCharG Qbar f vbar b_star = deltaX ∧
      IsMaxOn (drbsWorstCaseSurplus Qbar a pbar deltaV deltaX) (Set.Ici 0) b_star ∧
      (∀ b : ℝ, 0 ≤ b → IsMaxOn (drbsWorstCaseSurplus Qbar a pbar deltaV deltaX) (Set.Ici 0) b →
        b = b_star) := by
  dsimp only
  set vbar := drbsWorstCaseValue a pbar deltaV
  have hvbar : 0 < vbar := drbsWorstCaseValue_pos ha hp0 hp1 hδV0 hδV_lt
  have hF_pos : 0 < cdf Qbar vbar := cdf_pos_of_lt_neg_log hδX0 hδX_lt
  refine ⟨strictMonoOn_drbsCharG hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_half,
    existsUnique_drbsCharG_eq hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_half hδX0 hδX_lt,
    drbsOptimalBidForValue_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_half
      hδX0 hδX_lt,
    (drbsOptimalBidForValue_spec hQbar hf_meas hf_cont hF_lc hF0 hvbar hF_pos hF_half
      hδX0.le hδX_lt).2,
    drbsOptimalBid_isMaxOn hQbar hf_meas hf_cont hF_lc hF0 ha hp0 hp1 hδV0 hδV_lt
      hδX0 hδX_lt hF_half,
    fun b hb0 hmax ↦ eq_drbsOptimalBid_of_isMaxOn hQbar hf_meas hf_cont hF_lc hF0
      ha hp0 hp1 hδV0 hδV_lt hδX0 hδX_lt hF_half hb0 hmax⟩

end Papers.arxiv_2410_14864

end

end
