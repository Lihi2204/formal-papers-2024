module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Brown, Jeffrey S. Rosenthal, "Upper
   and lower bounds on the subgeometric convergence of adaptive Markov chain Monte Carlo",
   arXiv:2411.17084, https://arxiv.org/abs/2411.17084. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Kernel.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Subgeometric Rate Calculus and Supporting Drift Lemmas

This module develops the real-analytic rate calculus and supporting drift inequalities for
subgeometric convergence of adaptive Markov chain Monte Carlo under standard Lean axioms.

Given a positive concave growth/drift function $\phi : (0, \infty) \to (0, \infty)$ and initial
threshold $w_0 > 0$, the subgeometric rate integral
$$H_{w_0, \phi}(w) = \int_{w_0}^w \frac{dv}{\phi(v)}$$
defines a continuous, strictly increasing bijection $[w_0, \infty) \to [0, \infty)$ whose inverse
$H_{w_0, \phi}^{-1}$ governs both the lower-bound moment growth and the Douc–Fort–Moulines–Soulier
upper-bound comparison shifts.

## Main declarations

* `Papers.arxiv_2411_17084.subgeomRateIntegral`: the rate integral
  $H_{w_0, \phi}(w) = \int_{w_0}^w \phi(v)^{-1}\,dv$.
* `Papers.arxiv_2411_17084.lemma_H_properties` and
  `Papers.arxiv_2411_17084.lemma_H_one_properties`: monotonicity of $\phi$ and strict
  monotonicity, continuity, and divergence of $H_{w_0, \phi}$ and $H_{1, \phi}$.
* `Papers.arxiv_2411_17084.subgeomRateInv`: the inverse rate function
  $H_{w_0, \phi}^{-1}(t) = \inf \{w \ge w_0 : H_{w_0, \phi}(w) \ge t\}$, together with its
  bijection, derivative, convexity, discrete lower-step, and exponential upper-step properties.
* `Papers.arxiv_2411_17084.subgeomRateDeriv` and `Papers.arxiv_2411_17084.dfmsShift`: the
  Douc–Fort–Moulines–Soulier rate derivative $r(s) = \psi(H_{1, \psi}^{-1}(s))$ (with
  log-concavity and submultiplicativity) and shift $G_2(s, w) = H_{1, \psi}^{-1}(H_{1, \psi}(w)+s)$
  (with concavity and tangent upper bound).
* `Papers.arxiv_2411_17084.genInv`, `Papers.arxiv_2411_17084.invDecayStep`, and
  `Papers.arxiv_2411_17084.lemma_simult_subgeo_drift`: generalized inverses and the simultaneous
  subgeometric drift small-set reduction.
* `Papers.arxiv_2411_17084.subgeomRateInv_const_mul_rpow`,
  `Papers.arxiv_2411_17084.concaveOn_Ioi_const_mul_rpow`,
  `Papers.arxiv_2411_17084.strictMonoOn_const_mul_rpow`,
  `Papers.arxiv_2411_17084.tendsto_const_mul_rpow_atTop`,
  `Papers.arxiv_2411_17084.tendsto_const_mul_rpow_div_self_atTop`, and
  `Papers.arxiv_2411_17084.logSubgeomPhi`: closed-form rate inverses and drift conditions for
  polynomial and log-subgeometric drift functions.

## Source correspondence

* Section 2, eq. (1) and proof of Theorem 1 / Theorem 4 (`subgeometric_adaptive_mcmc.tex`,
  lines 186–194, 251–265, 286–318, 465–476): `subgeomRateIntegral`, `subgeomRateInv`,
  `subgeomRateInv_add_apply_le`, `exists_subgeomRateInv_add_one_le_exp_mul`,
  `concaveOn_Ici_const_mul_rpow`, `concaveOn_Ioi_const_mul_rpow`, `strictMonoOn_const_mul_rpow`,
  `tendsto_const_mul_rpow_atTop`, `tendsto_const_mul_rpow_div_self_atTop`,
  `subgeomRateInv_const_mul_rpow`, `logSubgeomPhi`, `subgeomRateInv_logSubgeomPhi_le`.
* Section 3, eq. (8) and proof of Theorem 3 (`subgeometric_adaptive_mcmc.tex`, lines 548, 567–571,
  713–798): `genInv`, `invDecayStep`, `subadditive_of_concaveOn_nonneg`, `subgeomRateDeriv`,
  `concaveOn_log_subgeomRateDeriv`, `subgeomRateDeriv_add_le`, `dfmsShift`,
  `dfmsShift_add_one_le_tangent`, `dfmsShift_add_one_sub_le`.
* Section 6 (`subgeometric_adaptive_mcmc.tex`, lines 1161–1164, 1309–1315): `logSubgeomPhi` for
  arbitrary $\beta > 0$.
* Appendix, Lemma 12 (`\label{lemma:H_properties}`, lines 1433–1450): `lemma_H_properties`,
  `lemma_H_one_properties`, `monotoneOn_of_concaveOn_pos`.
* Appendix, Lemma 13 (`\label{lemma:simult_subgeo_drift}`, lines 1454–1478):
  `lemma_simult_subgeo_drift`, `lemma_simult_subgeo_drift_family`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2411_17084

/-! ### Concavity preliminaries and subgeometric rate integral $H_{w_0, \phi}$ -/

/-- The subgeometric rate integral $H_{w_0, \phi}(w) = \int_{w_0}^w \phi(v)^{-1}\,dv$. -/
def subgeomRateIntegral (w₀ : ℝ) (φ : ℝ → ℝ) (w : ℝ) : ℝ :=
  ∫ v in w₀..w, (φ v)⁻¹

/-- Unfolding identity for `subgeomRateIntegral`. -/
theorem subgeomRateIntegral_def (w₀ : ℝ) (φ : ℝ → ℝ) (w : ℝ) :
    subgeomRateIntegral w₀ φ w = ∫ v in w₀..w, (φ v)⁻¹ :=
  rfl

/-- At the base point $w_0$, the subgeometric rate integral vanishes. -/
@[simp, grind =]
theorem subgeomRateIntegral_self (w₀ : ℝ) (φ : ℝ → ℝ) :
    subgeomRateIntegral w₀ φ w₀ = 0 :=
  intervalIntegral.integral_same

/-- A positive concave function on $(0, \infty)$ is nondecreasing on $(0, \infty)$. -/
theorem monotoneOn_of_concaveOn_pos {φ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v) :
    MonotoneOn φ (Ioi 0) := by
  intro u hu v hv huv
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  · by_contra! hvu
    let s : ℝ := (φ v - φ u) / (v - u)
    have hs_neg : s < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hvu) (sub_pos.mpr hlt)
    have hns_pos : 0 < -s := neg_pos.mpr hs_neg
    have hφv_pos : 0 < φ v := hpos v hv
    let v' : ℝ := v + (φ v + 1) / (-s)
    have hvv' : v < v' := lt_add_of_pos_right v (by positivity)
    have hv'_pos : (0 : ℝ) < v' := lt_trans hv hvv'
    have hslope := hconc.slope_anti_adjacent hu hv'_pos hlt hvv'
    have hbound : φ v' - φ v ≤ s * (v' - v) := (div_le_iff₀ (sub_pos.mpr hvv')).mp hslope
    have hprod : s * (v' - v) = -(φ v + 1) := by
      have hv'v_eq : v' - v = (φ v + 1) / (-s) := add_sub_cancel_left v _
      rw [hv'v_eq]
      field_simp [hs_neg.ne]
    linarith [hpos v' hv'_pos]

/-- Any concave function on $(0, \infty)$ is continuous on $(0, \infty)$. -/
theorem continuousOn_of_concaveOn_Ioi {φ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ioi 0) φ) :
    ContinuousOn φ (Ioi 0) :=
  hconc.continuousOn isOpen_Ioi

/-- If $\phi : (0, \infty) \to (0, \infty)$ is concave and positive, then $v \mapsto \phi(v)^{-1}$
is continuous on $(0, \infty)$. -/
theorem continuousOn_inv_of_concaveOn_pos {φ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v) :
    ContinuousOn (fun v ↦ (φ v)⁻¹) (Ioi 0) :=
  (continuousOn_of_concaveOn_Ioi hconc).inv₀ fun v hv ↦ (hpos v hv).ne'

/-- A positive concave function on $(0, \infty)$ admits a positive linear upper bound on
$[w_0, \infty)$ for every $w_0 > 0$. -/
theorem exists_linear_upper_bound_of_concaveOn_pos {w₀ : ℝ} {φ : ℝ → ℝ}
    (hw₀ : 0 < w₀) (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v) :
    ∃ m > 0, ∀ w ≥ w₀, φ w ≤ m * w := by
  have hφw₀ : 0 < φ w₀ := hpos w₀ hw₀
  refine ⟨2 * φ w₀ / w₀, by positivity, fun w hw ↦ ?_⟩
  rcases eq_or_lt_of_le hw with rfl | hlt
  · linarith [div_mul_cancel₀ (2 * φ w₀) hw₀.ne']
  · let u : ℝ := w₀ / 2
    have hu_pos : (0 : ℝ) < u := by positivity
    have hslope := hconc.slope_anti_adjacent hu_pos (lt_trans hw₀ hlt) (half_lt_self hw₀) hlt
    have hφu : 0 < φ u := hpos u hu_pos
    have hslope_le : (φ w₀ - φ u) / (w₀ - u) ≤ 2 * φ w₀ / w₀ := by
      have hwu_eq : w₀ - u = w₀ / 2 := sub_half w₀
      have h1 : (φ w₀ - φ u) / (w₀ / 2) = 2 * (φ w₀ - φ u) / w₀ := by ring
      rw [hwu_eq, h1]
      exact div_le_div_of_nonneg_right (by linarith) hw₀.le
    have hstep := (div_le_iff₀ (sub_pos.mpr hlt)).mp (hslope.trans hslope_le)
    nlinarith [div_mul_cancel₀ (2 * φ w₀) hw₀.ne']

private theorem intervalIntegrable_inv_of_pos {a b : ℝ} {φ : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v) :
    IntervalIntegrable (fun v ↦ (φ v)⁻¹) volume a b :=
  ContinuousOn.intervalIntegrable <|
    (continuousOn_inv_of_concaveOn_pos hconc hpos).mono fun _ hv ↦
      lt_of_lt_of_le (lt_min ha hb) hv.1

/-- Fundamental theorem of calculus for `subgeomRateIntegral`: for $w_0 > 0$ and every $w > 0$,
$H_{w_0, \phi}$ has two-sided derivative $\phi(w)^{-1}$ at $w$. -/
theorem hasDerivAt_subgeomRateIntegral {w₀ w : ℝ} {φ : ℝ → ℝ}
    (hw₀ : 0 < w₀) (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v) (hw : 0 < w) :
    HasDerivAt (subgeomRateIntegral w₀ φ) (φ w)⁻¹ w := by
  have hcont := continuousOn_inv_of_concaveOn_pos hconc hpos
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_inv_of_pos hw₀ hw hconc hpos)
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi w hw)
    (hcont.continuousAt (Ioi_mem_nhds hw))

/-- `subgeomRateIntegral` is continuous on $(0, \infty)$. -/
theorem continuousOn_Ioi_subgeomRateIntegral {w₀ : ℝ} {φ : ℝ → ℝ}
    (hw₀ : 0 < w₀) (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v) :
    ContinuousOn (subgeomRateIntegral w₀ φ) (Ioi 0) := fun _ hw ↦
  (hasDerivAt_subgeomRateIntegral hw₀ hconc hpos hw).continuousAt.continuousWithinAt

/-- `subgeomRateIntegral` is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_Ioi_subgeomRateIntegral {w₀ : ℝ} {φ : ℝ → ℝ}
    (hw₀ : 0 < w₀) (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v) :
    StrictMonoOn (subgeomRateIntegral w₀ φ) (Ioi 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun w ↦ (φ w)⁻¹) (convex_Ioi 0)
    (continuousOn_Ioi_subgeomRateIntegral hw₀ hconc hpos) ?_ ?_
  · intro w hw
    rw [interior_Ioi] at hw ⊢
    exact (hasDerivAt_subgeomRateIntegral hw₀ hconc hpos hw).hasDerivWithinAt
  · intro w hw
    rw [interior_Ioi] at hw
    exact inv_pos.mpr (hpos w hw)

/-- Additivity of `subgeomRateIntegral` across intermediate positive points. -/
theorem subgeomRateIntegral_sub_subgeomRateIntegral {w₀ a b : ℝ} {φ : ℝ → ℝ}
    (hw₀ : 0 < w₀) (ha : 0 < a) (hb : 0 < b)
    (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v) :
    subgeomRateIntegral w₀ φ b - subgeomRateIntegral w₀ φ a = ∫ v in a..b, (φ v)⁻¹ := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_of_pos hw₀ ha hconc hpos)
    (intervalIntegrable_inv_of_pos ha hb hconc hpos)
  change subgeomRateIntegral w₀ φ a + ∫ v in a..b, (φ v)⁻¹ = subgeomRateIntegral w₀ φ b at hadd
  linarith

private theorem integral_inv_const_mul_eq_log {m a b : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hab : a ≤ b) :
    ∫ v in a..b, (m * v)⁻¹ = m⁻¹ * (Real.log b - Real.log a) := by
  have hderiv : ∀ v ∈ uIcc a b, HasDerivAt (fun x ↦ m⁻¹ * Real.log x) ((m * v)⁻¹) v := by
    intro v hv
    rw [uIcc_of_le hab] at hv
    have hv_pos : 0 < v := lt_of_lt_of_le ha hv.1
    simpa [mul_inv_rev, mul_comm] using (Real.hasDerivAt_log hv_pos.ne').const_mul m⁻¹
  have hint : IntervalIntegrable (fun v ↦ (m * v)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (continuousOn_const.mul continuousOn_id).inv₀ fun v hv ↦
      (mul_pos hm (lt_of_lt_of_le ha hv.1)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- For $w_0 > 0$ and concave positive $\phi$, the rate integral $H_{w_0, \phi}(w)$ diverges to
$+\infty$ as $w \to +\infty$. -/
theorem tendsto_subgeomRateIntegral_atTop {w₀ : ℝ} {φ : ℝ → ℝ}
    (hw₀ : 0 < w₀) (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v) :
    Tendsto (subgeomRateIntegral w₀ φ) atTop atTop := by
  obtain ⟨m, hm_pos, hm_bound⟩ := exists_linear_upper_bound_of_concaveOn_pos hw₀ hconc hpos
  have hlog : Tendsto (fun w ↦ m⁻¹ * (Real.log w - Real.log w₀)) atTop atTop :=
    Tendsto.const_mul_atTop (inv_pos.mpr hm_pos)
      (Tendsto.atTop_add Real.tendsto_log_atTop tendsto_const_nhds)
  refine tendsto_atTop_mono' atTop ?_ hlog
  filter_upwards [eventually_ge_atTop w₀] with w hw
  have hint_lin : IntervalIntegrable (fun v ↦ (m * v)⁻¹) volume w₀ w := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hw]
    exact (continuousOn_const.mul continuousOn_id).inv₀ fun v hv ↦
      (mul_pos hm_pos (lt_of_lt_of_le hw₀ hv.1)).ne'
  have hmono : ∫ v in w₀..w, (m * v)⁻¹ ≤ subgeomRateIntegral w₀ φ w :=
    intervalIntegral.integral_mono_on hw hint_lin
      (intervalIntegrable_inv_of_pos hw₀ (lt_of_lt_of_le hw₀ hw) hconc hpos)
      fun v hv ↦ inv_anti₀ (hpos v (lt_of_lt_of_le hw₀ hv.1)) (hm_bound v hv.1)
  linarith [integral_inv_const_mul_eq_log hm_pos hw₀ hw]

/-- Structural properties of $\phi$ and $H_{w_0, \phi}$ for $w_0 > 0$: $\phi$ is nondecreasing on
$(0, \infty)$, and $H_{w_0, \phi}$ is strictly increasing and continuous on $[w_0, \infty)$,
vanishes at $w_0$, and diverges to $+\infty$. -/
theorem lemma_H_properties {w₀ : ℝ} {φ : ℝ → ℝ}
    (hw₀ : 0 < w₀) (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v) :
    MonotoneOn φ (Ioi 0) ∧
      StrictMonoOn (subgeomRateIntegral w₀ φ) (Ici w₀) ∧
      ContinuousOn (subgeomRateIntegral w₀ φ) (Ici w₀) ∧
      subgeomRateIntegral w₀ φ w₀ = 0 ∧
      Tendsto (subgeomRateIntegral w₀ φ) atTop atTop := by
  have hsub : Ici w₀ ⊆ Ioi (0 : ℝ) := fun _ hv ↦ lt_of_lt_of_le hw₀ hv
  exact ⟨monotoneOn_of_concaveOn_pos hconc hpos,
    (strictMonoOn_Ioi_subgeomRateIntegral hw₀ hconc hpos).mono hsub,
    (continuousOn_Ioi_subgeomRateIntegral hw₀ hconc hpos).mono hsub,
    subgeomRateIntegral_self w₀ φ,
    tendsto_subgeomRateIntegral_atTop hw₀ hconc hpos⟩

/-- Specialization of `lemma_H_properties` at base point $w_0 = 1$: $\phi$ is nondecreasing on
$(0, \infty)$ and $H_{1, \phi}$ is strictly increasing and continuous on $[1, \infty)$, vanishes at
$1$, and diverges to $+\infty$. -/
theorem lemma_H_one_properties {φ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v) :
    MonotoneOn φ (Ioi 0) ∧
      StrictMonoOn (subgeomRateIntegral 1 φ) (Ici 1) ∧
      ContinuousOn (subgeomRateIntegral 1 φ) (Ici 1) ∧
      subgeomRateIntegral 1 φ 1 = 0 ∧
      Tendsto (subgeomRateIntegral 1 φ) atTop atTop :=
  lemma_H_properties one_pos hconc hpos

/-! ### Inverse subgeometric rate function $H_{w_0, \phi}^{-1}$ -/

/-- The inverse subgeometric rate function
$H_{w_0, \phi}^{-1}(t) = \inf \{w \ge w_0 : H_{w_0, \phi}(w) \ge t\}$. -/
def subgeomRateInv (w₀ : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf {w : ℝ | w₀ ≤ w ∧ t ≤ subgeomRateIntegral w₀ φ w}

/-- Unfolding identity for `subgeomRateInv`. -/
theorem subgeomRateInv_def (w₀ : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    subgeomRateInv w₀ φ t = sInf {w : ℝ | w₀ ≤ w ∧ t ≤ subgeomRateIntegral w₀ φ w} :=
  rfl

/-- For $t \le 0$, $H_{w_0, \phi}^{-1}(t) = w_0$. -/
theorem subgeomRateInv_of_nonpos (w₀ : ℝ) (φ : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    subgeomRateInv w₀ φ t = w₀ :=
  IsLeast.csInf_eq ⟨⟨le_rfl, by simpa using ht⟩, fun _ hw ↦ hw.1⟩

/-- At $t = 0$, $H_{w_0, \phi}^{-1}(0) = w_0$. -/
@[simp, grind =]
theorem subgeomRateInv_zero (w₀ : ℝ) (φ : ℝ → ℝ) :
    subgeomRateInv w₀ φ 0 = w₀ :=
  subgeomRateInv_of_nonpos w₀ φ le_rfl

private theorem nonempty_subgeomRateInv_set {w₀ : ℝ} {φ : ℝ → ℝ}
    (hw₀ : 0 < w₀) (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v) (t : ℝ) :
    {w : ℝ | w₀ ≤ w ∧ t ≤ subgeomRateIntegral w₀ φ w}.Nonempty := by
  obtain ⟨W, hW⟩ := (tendsto_atTop.mp (tendsto_subgeomRateIntegral_atTop hw₀ hconc hpos) t)
    |>.exists_forall_of_atTop
  exact ⟨max w₀ W, le_max_left _ _, hW _ (le_max_right _ _)⟩

/-- Lower bound $w_0 \le H_{w_0, \phi}^{-1}(t)$ for all $t \in \mathbb{R}$. -/
theorem le_subgeomRateInv {w₀ : ℝ} {φ : ℝ → ℝ}
    (hw₀ : 0 < w₀) (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v) (t : ℝ) :
    w₀ ≤ subgeomRateInv w₀ φ t :=
  le_csInf (nonempty_subgeomRateInv_set hw₀ hconc hpos t) fun _ hw ↦ hw.1

/-- Left-inverse identity $H_{w_0, \phi}^{-1}(H_{w_0, \phi}(w)) = w$ for $w \ge w_0$. -/
@[simp, grind =]
theorem subgeomRateInv_subgeomRateIntegral {w₀ w : ℝ} {φ : ℝ → ℝ}
    (hw₀ : 0 < w₀) (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v) (hw : w₀ ≤ w) :
    subgeomRateInv w₀ φ (subgeomRateIntegral w₀ φ w) = w := by
  have hstrict := (lemma_H_properties hw₀ hconc hpos).2.1
  exact IsLeast.csInf_eq ⟨⟨hw, le_rfl⟩, fun _ hu ↦ (hstrict.le_iff_le hw hu.1).mp hu.2⟩

/-- Right-inverse identity $H_{w_0, \phi}(H_{w_0, \phi}^{-1}(t)) = t$ for $t \ge 0$. -/
@[simp, grind =]
theorem subgeomRateIntegral_subgeomRateInv {w₀ t : ℝ} {φ : ℝ → ℝ}
    (hw₀ : 0 < w₀) (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v) (ht : 0 ≤ t) :
    subgeomRateIntegral w₀ φ (subgeomRateInv w₀ φ t) = t := by
  obtain ⟨w₁, hw₁_ge, hw₁_le⟩ := nonempty_subgeomRateInv_set hw₀ hconc hpos t
  have hcont : ContinuousOn (subgeomRateIntegral w₀ φ) (Icc w₀ w₁) :=
    (lemma_H_properties hw₀ hconc hpos).2.2.1.mono fun _ hx ↦ hx.1
  have hitv : t ∈ Icc (subgeomRateIntegral w₀ φ w₀) (subgeomRateIntegral w₀ φ w₁) := by
    rw [subgeomRateIntegral_self]
    exact ⟨ht, hw₁_le⟩
  obtain ⟨w, hw_mem, rfl⟩ := intermediate_value_Icc hw₁_ge hcont hitv
  rw [subgeomRateInv_subgeomRateIntegral hw₀ hconc hpos hw_mem.1]

/-- Positivity of $H_{w_0, \phi}^{-1}(t)$ whenever $w_0 > 0$. -/
theorem subgeomRateInv_pos {w₀ : ℝ} {φ : ℝ → ℝ}
    (hw₀ : 0 < w₀) (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v) (t : ℝ) :
    0 < subgeomRateInv w₀ φ t :=
  lt_of_lt_of_le hw₀ (le_subgeomRateInv hw₀ hconc hpos t)

/-- `subgeomRateInv` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_subgeomRateInv {w₀ : ℝ} {φ : ℝ → ℝ}
    (hw₀ : 0 < w₀) (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v) :
    StrictMonoOn (subgeomRateInv w₀ φ) (Ici 0) := by
  intro s hs t ht hst
  have hmono := (lemma_H_properties hw₀ hconc hpos).2.1.monotoneOn
  by_contra! hle
  have himg := hmono (le_subgeomRateInv hw₀ hconc hpos t) (le_subgeomRateInv hw₀ hconc hpos s) hle
  rw [subgeomRateIntegral_subgeomRateInv hw₀ hconc hpos ht,
    subgeomRateIntegral_subgeomRateInv hw₀ hconc hpos hs] at himg
  linarith

/-- `subgeomRateInv` is monotone on all of $\mathbb{R}$. -/
theorem monotone_subgeomRateInv {w₀ : ℝ} {φ : ℝ → ℝ}
    (hw₀ : 0 < w₀) (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v) :
    Monotone (subgeomRateInv w₀ φ) := fun _ t hst ↦
  csInf_le_csInf ⟨w₀, fun _ hw ↦ hw.1⟩ (nonempty_subgeomRateInv_set hw₀ hconc hpos t)
    fun _ hw ↦ ⟨hw.1, hst.trans hw.2⟩

/-- `subgeomRateInv` diverges to $+\infty$ as $t \to +\infty$. -/
theorem tendsto_subgeomRateInv_atTop {w₀ : ℝ} {φ : ℝ → ℝ}
    (hw₀ : 0 < w₀) (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v) :
    Tendsto (subgeomRateInv w₀ φ) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  let B : ℝ := max w₀ b
  refine ⟨max 0 (subgeomRateIntegral w₀ φ B), fun t ht ↦ ?_⟩
  have hinv := (subgeomRateInv_subgeomRateIntegral hw₀ hconc hpos (le_max_left w₀ b)).symm
  exact (le_max_right w₀ b).trans <|
    hinv.le.trans (monotone_subgeomRateInv hw₀ hconc hpos (le_trans (le_max_right _ _) ht))

/-- `subgeomRateInv` is continuous on $[0, \infty)$. -/
theorem continuousOn_subgeomRateInv {w₀ : ℝ} {φ : ℝ → ℝ}
    (hw₀ : 0 < w₀) (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v) :
    ContinuousOn (subgeomRateInv w₀ φ) (Ici 0) := by
  intro t ht
  have ht0 : 0 ≤ t := ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let w : ℝ := subgeomRateInv w₀ φ t
  have hw : w₀ ≤ w := le_subgeomRateInv hw₀ hconc hpos t
  have hHw : subgeomRateIntegral w₀ φ w = t :=
    subgeomRateIntegral_subgeomRateInv hw₀ hconc hpos ht
  have hstrict := (lemma_H_properties hw₀ hconc hpos).2.1
  have hw_add_ge : w₀ ≤ w + ε := by linarith
  have h_upper_pos : 0 < subgeomRateIntegral w₀ φ (w + ε) - t := by
    rw [← hHw]
    exact sub_pos.mpr (hstrict hw hw_add_ge (by linarith))
  have h_upper_nonneg : 0 ≤ subgeomRateIntegral w₀ φ (w + ε) := by linarith
  by_cases hlow : w - ε < w₀
  · refine ⟨subgeomRateIntegral w₀ φ (w + ε) - t, h_upper_pos, fun s hs hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hs_lt : s < subgeomRateIntegral w₀ φ (w + ε) := by linarith [(abs_lt.mp hdist).2]
    have h1 := strictMonoOn_subgeomRateInv hw₀ hconc hpos hs h_upper_nonneg hs_lt
    rw [subgeomRateInv_subgeomRateIntegral hw₀ hconc hpos hw_add_ge] at h1
    have hinv_ge := le_subgeomRateInv hw₀ hconc hpos s
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · push Not at hlow
    have h_lower_pos : 0 < t - subgeomRateIntegral w₀ φ (w - ε) := by
      rw [← hHw]
      exact sub_pos.mpr (hstrict hlow hw (by linarith))
    refine ⟨min (subgeomRateIntegral w₀ φ (w + ε) - t)
      (t - subgeomRateIntegral w₀ φ (w - ε)), lt_min h_upper_pos h_lower_pos, fun s hs hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hlt_min := abs_lt.mp hdist
    have hs_lt : s < subgeomRateIntegral w₀ φ (w + ε) := by
      linarith [lt_of_lt_of_le hlt_min.2 (min_le_left _ _)]
    have hs_gt : subgeomRateIntegral w₀ φ (w - ε) < s := by
      linarith [lt_of_lt_of_le (neg_lt.mp hlt_min.1) (min_le_right _ _)]
    have h1 := strictMonoOn_subgeomRateInv hw₀ hconc hpos hs h_upper_nonneg hs_lt
    rw [subgeomRateInv_subgeomRateIntegral hw₀ hconc hpos hw_add_ge] at h1
    have hnonneg_low : 0 ≤ subgeomRateIntegral w₀ φ (w - ε) := by
      rw [← subgeomRateIntegral_self w₀ φ]
      exact hstrict.monotoneOn le_rfl hlow hlow
    have h2 := strictMonoOn_subgeomRateInv hw₀ hconc hpos hnonneg_low hs hs_gt
    rw [subgeomRateInv_subgeomRateIntegral hw₀ hconc hpos hlow] at h2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Derivative of `subgeomRateInv` within $[0, \infty)$: for every $s \ge 0$,
$\frac{d}{ds} H_{w_0, \phi}^{-1}(s) = \phi(H_{w_0, \phi}^{-1}(s))$ within $[0, \infty)$. -/
theorem hasDerivWithinAt_subgeomRateInv {w₀ s : ℝ} {φ : ℝ → ℝ}
    (hw₀ : 0 < w₀) (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v) (hs : 0 ≤ s) :
    HasDerivWithinAt (subgeomRateInv w₀ φ) (φ (subgeomRateInv w₀ φ s)) (Ici 0) s := by
  let w : ℝ := subgeomRateInv w₀ φ s
  have hw_pos : 0 < w := subgeomRateInv_pos hw₀ hconc hpos s
  have hHw : subgeomRateIntegral w₀ φ w = s :=
    subgeomRateIntegral_subgeomRateInv hw₀ hconc hpos hs
  have hderiv_H := (hasDerivAt_iff_tendsto_slope.mp
    (hasDerivAt_subgeomRateIntegral hw₀ hconc hpos hw_pos)).inv₀ (inv_ne_zero (hpos w hw_pos).ne')
  rw [inv_inv] at hderiv_H
  have htendsto_ne : Tendsto (subgeomRateInv w₀ φ) (𝓝[Ici 0 \ {s}] s) (𝓝[≠] w) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨((continuousOn_subgeomRateInv hw₀ hconc hpos) s hs).mono sdiff_subset,
      eventually_nhdsWithin_of_forall fun u hu heq ↦ ?_⟩
    have hu_eq := subgeomRateIntegral_subgeomRateInv hw₀ hconc hpos hu.1
    rw [heq, hHw] at hu_eq
    exact hu.2 hu_eq.symm
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine (hderiv_H.comp htendsto_ne).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [Function.comp_apply, slope_def_field,
    subgeomRateIntegral_subgeomRateInv hw₀ hconc hpos hu.1, hHw, inv_div, w]

/-- Two-sided derivative of `subgeomRateInv` on $(0, \infty)$: for every $s > 0$,
$H_{w_0, \phi}^{-1}$ has derivative $\phi(H_{w_0, \phi}^{-1}(s))$ at $s$. -/
theorem hasDerivAt_subgeomRateInv {w₀ s : ℝ} {φ : ℝ → ℝ}
    (hw₀ : 0 < w₀) (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v) (hs : 0 < s) :
    HasDerivAt (subgeomRateInv w₀ φ) (φ (subgeomRateInv w₀ φ s)) s :=
  (hasDerivWithinAt_subgeomRateInv hw₀ hconc hpos hs.le).hasDerivAt (Ici_mem_nhds hs)

/-- Integral representation of increments of `subgeomRateInv` on $[0, \infty)$:
$H_{w_0, \phi}^{-1}(b) - H_{w_0, \phi}^{-1}(a) = \int_a^b \phi(H_{w_0, \phi}^{-1}(s))\,ds$. -/
theorem subgeomRateInv_sub_eq_integral {w₀ a b : ℝ} {φ : ℝ → ℝ}
    (hw₀ : 0 < w₀) (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    subgeomRateInv w₀ φ b - subgeomRateInv w₀ φ a =
      ∫ s in a..b, φ (subgeomRateInv w₀ φ s) := by
  have hcont_inv : ContinuousOn (subgeomRateInv w₀ φ) (Icc a b) :=
    (continuousOn_subgeomRateInv hw₀ hconc hpos).mono fun _ hs ↦ le_trans ha hs.1
  have hcont_comp : ContinuousOn (fun s ↦ φ (subgeomRateInv w₀ φ s)) (Icc a b) :=
    (continuousOn_of_concaveOn_Ioi hconc).comp hcont_inv fun s _ ↦
      subgeomRateInv_pos hw₀ hconc hpos s
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont_inv
    (fun _ hs ↦ hasDerivAt_subgeomRateInv hw₀ hconc hpos (lt_of_le_of_lt ha hs.1))
    (hcont_comp.intervalIntegrable_of_Icc hab)

/-- Discrete lower growth step: for $t \ge 0$,
$H_{w_0, \phi}^{-1}(t) + \phi(H_{w_0, \phi}^{-1}(t)) \le H_{w_0, \phi}^{-1}(t + 1)$. -/
theorem subgeomRateInv_add_apply_le {w₀ t : ℝ} {φ : ℝ → ℝ}
    (hw₀ : 0 < w₀) (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v) (ht : 0 ≤ t) :
    subgeomRateInv w₀ φ t + φ (subgeomRateInv w₀ φ t) ≤ subgeomRateInv w₀ φ (t + 1) := by
  have hftc := subgeomRateInv_sub_eq_integral hw₀ hconc hpos ht (by linarith : t ≤ t + 1)
  have hcont_comp : ContinuousOn (fun s ↦ φ (subgeomRateInv w₀ φ s)) (Icc t (t + 1)) :=
    (continuousOn_of_concaveOn_Ioi hconc).comp
      ((continuousOn_subgeomRateInv hw₀ hconc hpos).mono fun _ hs ↦ le_trans ht hs.1)
      fun s _ ↦ subgeomRateInv_pos hw₀ hconc hpos s
  have hconst_int : ∫ _ in t..(t + 1), φ (subgeomRateInv w₀ φ t) = φ (subgeomRateInv w₀ φ t) := by
    simp [intervalIntegral.integral_const]
  have hle : ∫ _ in t..(t + 1), φ (subgeomRateInv w₀ φ t) ≤
      ∫ s in t..(t + 1), φ (subgeomRateInv w₀ φ s) :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hcont_comp.intervalIntegrable_of_Icc (by linarith)) fun s hs ↦
        monotoneOn_of_concaveOn_pos hconc hpos (subgeomRateInv_pos hw₀ hconc hpos t)
          (subgeomRateInv_pos hw₀ hconc hpos s) (monotone_subgeomRateInv hw₀ hconc hpos hs.1)
  linarith

/-- Discrete exponential upper step: there exists $m > 0$ such that for all $t \ge 0$,
$H_{w_0, \phi}^{-1}(t + 1) \le e^m H_{w_0, \phi}^{-1}(t)$. -/
theorem exists_subgeomRateInv_add_one_le_exp_mul {w₀ : ℝ} {φ : ℝ → ℝ}
    (hw₀ : 0 < w₀) (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v) :
    ∃ m > 0, ∀ t ≥ 0, subgeomRateInv w₀ φ (t + 1) ≤ Real.exp m * subgeomRateInv w₀ φ t := by
  obtain ⟨m, hm_pos, hm_bound⟩ := exists_linear_upper_bound_of_concaveOn_pos hw₀ hconc hpos
  refine ⟨m, hm_pos, fun t ht ↦ ?_⟩
  let w₁ : ℝ := subgeomRateInv w₀ φ t
  let w₂ : ℝ := subgeomRateInv w₀ φ (t + 1)
  have hw₁_ge : w₀ ≤ w₁ := le_subgeomRateInv hw₀ hconc hpos t
  have hw₁_pos : 0 < w₁ := lt_of_lt_of_le hw₀ hw₁_ge
  have hw₁₂ : w₁ ≤ w₂ := monotone_subgeomRateInv hw₀ hconc hpos (by linarith)
  have hw₂_pos : 0 < w₂ := lt_of_lt_of_le hw₁_pos hw₁₂
  have hdiff : ∫ v in w₁..w₂, (φ v)⁻¹ = 1 := by
    rw [← subgeomRateIntegral_sub_subgeomRateIntegral hw₀ hw₁_pos hw₂_pos hconc hpos,
      subgeomRateIntegral_subgeomRateInv hw₀ hconc hpos (by linarith : 0 ≤ t + 1),
      subgeomRateIntegral_subgeomRateInv hw₀ hconc hpos ht]
    ring
  have hint_lin : IntervalIntegrable (fun v ↦ (m * v)⁻¹) volume w₁ w₂ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hw₁₂]
    exact (continuousOn_const.mul continuousOn_id).inv₀ fun v hv ↦
      (mul_pos hm_pos (lt_of_lt_of_le hw₁_pos hv.1)).ne'
  have hmono : ∫ v in w₁..w₂, (m * v)⁻¹ ≤ ∫ v in w₁..w₂, (φ v)⁻¹ :=
    intervalIntegral.integral_mono_on hw₁₂ hint_lin
      (intervalIntegrable_inv_of_pos hw₁_pos hw₂_pos hconc hpos) fun v hv ↦
        inv_anti₀ (hpos v (lt_of_lt_of_le hw₁_pos hv.1)) (hm_bound v (le_trans hw₁_ge hv.1))
  rw [integral_inv_const_mul_eq_log hm_pos hw₁_pos hw₁₂, hdiff] at hmono
  have hlog_le : Real.log w₂ ≤ m + Real.log w₁ := by
    have hmul := mul_le_mul_of_nonneg_left hmono hm_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul, mul_one] at hmul
    linarith
  calc
    w₂ = Real.exp (Real.log w₂) := (Real.exp_log hw₂_pos).symm
    _ ≤ Real.exp (m + Real.log w₁) := Real.exp_le_exp.mpr hlog_le
    _ = Real.exp m * w₁ := by rw [Real.exp_add, Real.exp_log hw₁_pos]

/-- Convexity of `subgeomRateInv` on $[0, \infty)$. -/
theorem convexOn_subgeomRateInv {w₀ : ℝ} {φ : ℝ → ℝ}
    (hw₀ : 0 < w₀) (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v) :
    ConvexOn ℝ (Ici 0) (subgeomRateInv w₀ φ) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ici 0) (continuousOn_subgeomRateInv hw₀ hconc hpos)
  · rw [interior_Ici]
    exact fun _ hs ↦ (hasDerivAt_subgeomRateInv hw₀ hconc hpos hs).differentiableAt
      |>.differentiableWithinAt
  · rw [interior_Ici]
    intro s hs t ht hst
    rw [(hasDerivAt_subgeomRateInv hw₀ hconc hpos hs).deriv,
      (hasDerivAt_subgeomRateInv hw₀ hconc hpos ht).deriv]
    exact monotoneOn_of_concaveOn_pos hconc hpos
      (subgeomRateInv_pos hw₀ hconc hpos s) (subgeomRateInv_pos hw₀ hconc hpos t)
      (monotone_subgeomRateInv hw₀ hconc hpos hst)

/-! ### Concave subadditivity and Douc–Fort–Moulines–Soulier rate calculus -/

/-- For any concave function $f$ on $[0, \infty)$ and $a, b \ge 0$,
$f(a + b) + f(0) \le f(a) + f(b)$. -/
theorem add_apply_zero_le_of_concaveOn {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Ici 0) f) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    f (a + b) + f 0 ≤ f a + f b := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by linarith, by linarith⟩
    simp
  · have hsum_wt : b / (a + b) + a / (a + b) = 1 := by field_simp [hab_pos.ne']; ring
    have h1 := hf.2 (le_rfl : (0 : ℝ) ∈ Ici 0) (hab_pos.le : a + b ∈ Ici 0)
      (div_nonneg hb hab_pos.le) (div_nonneg ha hab_pos.le) hsum_wt
    have h2 := hf.2 (le_rfl : (0 : ℝ) ∈ Ici 0) (hab_pos.le : a + b ∈ Ici 0)
      (div_nonneg ha hab_pos.le) (div_nonneg hb hab_pos.le) (by linarith)
    simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hab_pos.ne'] at h1 h2
    have hsum : b / (a + b) * f 0 + a / (a + b) * f (a + b) +
        (a / (a + b) * f 0 + b / (a + b) * f (a + b)) = f (a + b) + f 0 := by
      field_simp [hab_pos.ne']
      ring
    linarith

/-- Subadditivity of concave functions on $[0, \infty)$ with nonnegative value at $0$:
if $f$ is concave on $[0, \infty)$ and $0 \le f(0)$, then $f(a + b) \le f(a) + f(b)$ for all
$a, b \ge 0$. -/
theorem subadditive_of_concaveOn_nonneg {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Ici 0) f) (hf0 : 0 ≤ f 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    f (a + b) ≤ f a + f b := by
  linarith [add_apply_zero_le_of_concaveOn hf ha hb]

/-- Scaling a concave positive function on $(0, \infty)$ by $\delta > 0$ preserves concavity and
positivity. -/
theorem concaveOn_and_pos_const_mul {φ : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hconc : ConcaveOn ℝ (Ioi 0) φ) (hpos : ∀ v > 0, 0 < φ v) :
    ConcaveOn ℝ (Ioi 0) (fun v ↦ δ * φ v) ∧ ∀ v > 0, 0 < δ * φ v :=
  ⟨hconc.smul hδ.le, fun v hv ↦ mul_pos hδ (hpos v hv)⟩

/-- The Douc–Fort–Moulines–Soulier rate derivative $r(s) = \psi(H_{1, \psi}^{-1}(s))$. -/
def subgeomRateDeriv (ψ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ψ (subgeomRateInv 1 ψ s)

/-- Unfolding identity for `subgeomRateDeriv`. -/
theorem subgeomRateDeriv_def (ψ : ℝ → ℝ) (s : ℝ) :
    subgeomRateDeriv ψ s = ψ (subgeomRateInv 1 ψ s) :=
  rfl

/-- At $s = 0$, $r(0) = \psi(1)$. -/
@[simp, grind =]
theorem subgeomRateDeriv_zero (ψ : ℝ → ℝ) :
    subgeomRateDeriv ψ 0 = ψ 1 := by
  simp [subgeomRateDeriv]

/-- Positivity of `subgeomRateDeriv` for concave positive $\psi$. -/
theorem subgeomRateDeriv_pos {ψ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) ψ) (hpos : ∀ v > 0, 0 < ψ v) (s : ℝ) :
    0 < subgeomRateDeriv ψ s :=
  hpos _ (subgeomRateInv_pos one_pos hconc hpos s)

/-- `subgeomRateDeriv` is nondecreasing on $[0, \infty)$. -/
theorem monotoneOn_subgeomRateDeriv {ψ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) ψ) (hpos : ∀ v > 0, 0 < ψ v) :
    MonotoneOn (subgeomRateDeriv ψ) (Ici 0) := fun s _ t _ hst ↦
  monotoneOn_of_concaveOn_pos hconc hpos
    (subgeomRateInv_pos one_pos hconc hpos s) (subgeomRateInv_pos one_pos hconc hpos t)
    (monotone_subgeomRateInv one_pos hconc hpos hst)

/-- Lower bound $1 \le r(1) / r(0)$ for `subgeomRateDeriv`. -/
theorem one_le_subgeomRateDeriv_one_div_zero {ψ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) ψ) (hpos : ∀ v > 0, 0 < ψ v) :
    1 ≤ subgeomRateDeriv ψ 1 / subgeomRateDeriv ψ 0 := by
  rw [one_le_div (subgeomRateDeriv_pos hconc hpos 0)]
  exact monotoneOn_subgeomRateDeriv hconc hpos (le_rfl : (0 : ℝ) ∈ Ici 0)
    (zero_le_one : (1 : ℝ) ∈ Ici 0) zero_le_one

private theorem integral_inv_affine_eq_log {y₀ c a b : ℝ}
    (hy₀ : 0 < y₀) (hc : 0 < c) (hab : a ≤ b) :
    ∫ v in a..b, (y₀ + c * (v - a))⁻¹ =
      c⁻¹ * (Real.log (y₀ + c * (b - a)) - Real.log y₀) := by
  have hderiv : ∀ v ∈ uIcc a b,
      HasDerivAt (fun x ↦ c⁻¹ * Real.log (y₀ + c * (x - a))) ((y₀ + c * (v - a))⁻¹) v := by
    intro v hv
    rw [uIcc_of_le hab] at hv
    have hlin_pos : 0 < y₀ + c * (v - a) :=
      add_pos_of_pos_of_nonneg hy₀ (mul_nonneg hc.le (sub_nonneg.mpr hv.1))
    have hd_in : HasDerivAt (fun x ↦ y₀ + c * (x - a)) c v := by
      simpa using ((hasDerivAt_id v).sub_const a).const_mul c |>.const_add y₀
    have hd_log : HasDerivAt (fun x ↦ Real.log (y₀ + c * (x - a)))
        ((y₀ + c * (v - a))⁻¹ * c) v :=
      HasDerivAt.comp v (Real.hasDerivAt_log hlin_pos.ne') hd_in
    refine (hd_log.const_mul c⁻¹).congr_deriv ?_
    field_simp [hc.ne', hlin_pos.ne']
  have hint : IntervalIntegrable (fun v ↦ (y₀ + c * (v - a))⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (continuousOn_const.add (continuousOn_const.mul
      (continuousOn_id.sub continuousOn_const))).inv₀ fun v hv ↦
        (add_pos_of_pos_of_nonneg hy₀ (mul_nonneg hc.le (sub_nonneg.mpr hv.1))).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [sub_self, mul_zero, add_zero]
  ring

private theorem log_subgeomRateDeriv_combo_le_of_lt {ψ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) ψ) (hpos : ∀ v > 0, 0 < ψ v)
    {u₁ u₂ θ₁ θ₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hlt : u₁ < u₂)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hθsum : θ₁ + θ₂ = 1) :
    θ₁ * Real.log (subgeomRateDeriv ψ u₁) + θ₂ * Real.log (subgeomRateDeriv ψ u₂) ≤
      Real.log (subgeomRateDeriv ψ (θ₁ * u₁ + θ₂ * u₂)) := by
  let u : ℝ := θ₁ * u₁ + θ₂ * u₂
  have hu_nonneg : 0 ≤ u := by change 0 ≤ θ₁ * u₁ + θ₂ * u₂; positivity
  have hdiff1 : u - u₁ = θ₂ * (u₂ - u₁) := by
    calc θ₁ * u₁ + θ₂ * u₂ - u₁ = (θ₁ + θ₂ - 1) * u₁ + θ₂ * (u₂ - u₁) := by ring
      _ = θ₂ * (u₂ - u₁) := by rw [hθsum]; ring
  have hdiff2 : u₂ - u = θ₁ * (u₂ - u₁) := by
    calc u₂ - (θ₁ * u₁ + θ₂ * u₂) = (1 - (θ₁ + θ₂)) * u₂ + θ₁ * (u₂ - u₁) := by ring
      _ = θ₁ * (u₂ - u₁) := by rw [hθsum]; ring
  have hu₁_lt_u : u₁ < u := by
    have : 0 < θ₂ * (u₂ - u₁) := mul_pos hθ₂ (sub_pos.mpr hlt)
    linarith
  have hu_lt_u₂ : u < u₂ := by
    have : 0 < θ₁ * (u₂ - u₁) := mul_pos hθ₁ (sub_pos.mpr hlt)
    linarith
  let a : ℝ := subgeomRateInv 1 ψ u₁
  let m : ℝ := subgeomRateInv 1 ψ u
  let b : ℝ := subgeomRateInv 1 ψ u₂
  have ha_pos : 0 < a := subgeomRateInv_pos one_pos hconc hpos u₁
  have hm_pos : 0 < m := subgeomRateInv_pos one_pos hconc hpos u
  have hb_pos : 0 < b := subgeomRateInv_pos one_pos hconc hpos u₂
  have ham : a < m := strictMonoOn_subgeomRateInv one_pos hconc hpos hu₁ hu_nonneg hu₁_lt_u
  have hmb : m < b := strictMonoOn_subgeomRateInv one_pos hconc hpos hu_nonneg hu₂ hu_lt_u₂
  have hψ_mono := monotoneOn_of_concaveOn_pos hconc hpos
  rcases eq_or_lt_of_le (hψ_mono ha_pos hm_pos ham.le) with hψ_eq | hψ_lt
  · have hslope := hconc.slope_anti_adjacent ha_pos hb_pos ham hmb
    rw [← hψ_eq, sub_self, zero_div] at hslope
    have hbm_le : ψ b ≤ ψ a := by
      have := (div_nonpos_iff.mp hslope).resolve_left
        (not_and_of_not_right _ (not_le_of_gt (sub_pos.mpr hmb)))
      linarith
    have hψ_eq_b : ψ b = ψ m := le_antisymm (by linarith) (hψ_mono hm_pos hb_pos hmb.le)
    change θ₁ * Real.log (ψ a) + θ₂ * Real.log (ψ b) ≤ Real.log (ψ m)
    rw [hψ_eq, hψ_eq_b]
    calc θ₁ * Real.log (ψ m) + θ₂ * Real.log (ψ m)
        = (θ₁ + θ₂) * Real.log (ψ m) := by ring
      _ = Real.log (ψ m) := by rw [hθsum, one_mul]
      _ ≤ Real.log (ψ m) := le_rfl
  · let c₁ : ℝ := (ψ m - ψ a) / (m - a)
    have hma_pos : 0 < m - a := sub_pos.mpr ham
    have hc₁_pos : 0 < c₁ := div_pos (sub_pos.mpr hψ_lt) hma_pos
    have hψa_pos : 0 < ψ a := hpos a ha_pos
    have hψm_pos : 0 < ψ m := hpos m hm_pos
    have hψb_pos : 0 < ψ b := hpos b hb_pos
    -- Upper bound on u - u₁ = ∫_a^m (ψ v)⁻¹ dv via secant lower bound on [a, m]
    have hint1_val : ∫ v in a..m, (ψ v)⁻¹ = u - u₁ := by
      rw [← subgeomRateIntegral_sub_subgeomRateIntegral one_pos ha_pos hm_pos hconc hpos,
        subgeomRateIntegral_subgeomRateInv one_pos hconc hpos hu_nonneg,
        subgeomRateIntegral_subgeomRateInv one_pos hconc hpos hu₁]
    have hsec_lower : ∀ v ∈ Icc a m, ψ a + c₁ * (v - a) ≤ ψ v := by
      intro v hv
      have hcomb := hconc.2 ha_pos hm_pos
        (div_nonneg (sub_nonneg.mpr hv.2) hma_pos.le)
        (div_nonneg (sub_nonneg.mpr hv.1) hma_pos.le)
        (by field_simp [hma_pos.ne']; ring)
      have hv_eq : ((m - v) / (m - a)) • a + ((v - a) / (m - a)) • m = v := by
        simp only [smul_eq_mul]; field_simp [hma_pos.ne']; ring
      rw [hv_eq] at hcomb
      simp only [smul_eq_mul] at hcomb
      have hrhs : (m - v) / (m - a) * ψ a + (v - a) / (m - a) * ψ m = ψ a + c₁ * (v - a) := by
        change _ = ψ a + (ψ m - ψ a) / (m - a) * (v - a)
        field_simp [hma_pos.ne']; ring
      linarith
    have hint_lin1 : IntervalIntegrable (fun v ↦ (ψ a + c₁ * (v - a))⁻¹) volume a m := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ham.le]
      exact (continuousOn_const.add (continuousOn_const.mul
        (continuousOn_id.sub continuousOn_const))).inv₀ fun v hv ↦
          (add_pos_of_pos_of_nonneg hψa_pos (mul_nonneg hc₁_pos.le (sub_nonneg.mpr hv.1))).ne'
    have hm_aff : ψ a + c₁ * (m - a) = ψ m := by
      change ψ a + (ψ m - ψ a) / (m - a) * (m - a) = ψ m
      rw [div_mul_cancel₀ _ hma_pos.ne']; ring
    have hub1 : u - u₁ ≤ c₁⁻¹ * (Real.log (ψ m) - Real.log (ψ a)) := by
      have hmono1 := intervalIntegral.integral_mono_on ham.le
        (intervalIntegrable_inv_of_pos ha_pos hm_pos hconc hpos) hint_lin1 fun v hv ↦
          inv_anti₀ (add_pos_of_pos_of_nonneg hψa_pos
            (mul_nonneg hc₁_pos.le (sub_nonneg.mpr hv.1))) (hsec_lower v hv)
      rw [hint1_val, integral_inv_affine_eq_log hψa_pos hc₁_pos ham.le, hm_aff] at hmono1
      exact hmono1
    -- Lower bound on u₂ - u = ∫_m^b (ψ v)⁻¹ dv via secant-slope upper bound on [m, b]
    have hint2_val : ∫ v in m..b, (ψ v)⁻¹ = u₂ - u := by
      rw [← subgeomRateIntegral_sub_subgeomRateIntegral one_pos hm_pos hb_pos hconc hpos,
        subgeomRateIntegral_subgeomRateInv one_pos hconc hpos hu₂,
        subgeomRateIntegral_subgeomRateInv one_pos hconc hpos hu_nonneg]
    have htan_upper : ∀ v ≥ m, ψ v ≤ ψ m + c₁ * (v - m) := by
      intro v hv
      rcases eq_or_lt_of_le hv with rfl | hmv
      · simp
      · have hslope := hconc.slope_anti_adjacent ha_pos (lt_trans hm_pos hmv) ham hmv
        have := (div_le_iff₀ (sub_pos.mpr hmv)).mp hslope
        change ψ v - ψ m ≤ c₁ * (v - m) at this
        linarith
    have hint_lin2 : IntervalIntegrable (fun v ↦ (ψ m + c₁ * (v - m))⁻¹) volume m b := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hmb.le]
      exact (continuousOn_const.add (continuousOn_const.mul
        (continuousOn_id.sub continuousOn_const))).inv₀ fun v hv ↦
          (add_pos_of_pos_of_nonneg hψm_pos (mul_nonneg hc₁_pos.le (sub_nonneg.mpr hv.1))).ne'
    have hlb2 : c₁⁻¹ * (Real.log (ψ b) - Real.log (ψ m)) ≤ u₂ - u := by
      have hmono2 := intervalIntegral.integral_mono_on hmb.le hint_lin2
        (intervalIntegrable_inv_of_pos hm_pos hb_pos hconc hpos) fun v hv ↦
          inv_anti₀ (hpos v (lt_of_lt_of_le hm_pos hv.1)) (htan_upper v hv.1)
      rw [integral_inv_affine_eq_log hψm_pos hc₁_pos hmb.le, hint2_val] at hmono2
      have hlog_b := Real.log_le_log hψb_pos (htan_upper b hmb.le)
      have hstep := mul_le_mul_of_nonneg_left
        (sub_le_sub_right hlog_b (Real.log (ψ m))) (inv_nonneg.mpr hc₁_pos.le)
      exact hstep.trans hmono2
    -- Combine weighted inequalities
    have hrel : θ₁ * (u - u₁) = θ₂ * (u₂ - u) := by rw [hdiff1, hdiff2]; ring
    have hcomb1 := mul_le_mul_of_nonneg_left hlb2 hθ₂.le
    have hcomb2 := mul_le_mul_of_nonneg_left hub1 hθ₁.le
    have hineq_scaled : c₁⁻¹ * (θ₂ * (Real.log (ψ b) - Real.log (ψ m))) ≤
        c₁⁻¹ * (θ₁ * (Real.log (ψ m) - Real.log (ψ a))) := by linarith
    have hineq := le_of_mul_le_mul_left hineq_scaled (inv_pos.mpr hc₁_pos)
    change θ₁ * Real.log (ψ a) + θ₂ * Real.log (ψ b) ≤ Real.log (ψ m)
    have hsplit : Real.log (ψ m) = (θ₁ + θ₂) * Real.log (ψ m) := by rw [hθsum, one_mul]
    linarith

/-- Log-concavity of the Douc–Fort–Moulines–Soulier rate derivative:
$s \mapsto \log(\psi(H_{1, \psi}^{-1}(s)))$ is concave on $[0, \infty)$. -/
theorem concaveOn_log_subgeomRateDeriv {ψ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) ψ) (hpos : ∀ v > 0, 0 < ψ v) :
    ConcaveOn ℝ (Ici 0) (fun s ↦ Real.log (subgeomRateDeriv ψ s)) := by
  rw [concaveOn_iff_pairwise_pos]
  refine ⟨convex_Ici 0, fun u₁ hu₁ u₂ hu₂ hne θ₁ θ₂ hθ₁ hθ₂ hθsum ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact log_subgeomRateDeriv_combo_le_of_lt hconc hpos hu₁ hu₂ hlt hθ₁ hθ₂ hθsum
  · have hswap := log_subgeomRateDeriv_combo_le_of_lt hconc hpos hu₂ hu₁ hgt hθ₂ hθ₁
      (by linarith)
    simpa only [add_comm] using hswap

/-- Submultiplicativity of `subgeomRateDeriv`: for all $s, t \ge 0$,
$r(s + t) \le r(s) r(t) / r(0)$. -/
theorem subgeomRateDeriv_add_le {ψ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) ψ) (hpos : ∀ v > 0, 0 < ψ v)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    subgeomRateDeriv ψ (s + t) ≤
      subgeomRateDeriv ψ s * subgeomRateDeriv ψ t / subgeomRateDeriv ψ 0 := by
  have hlog := add_apply_zero_le_of_concaveOn (concaveOn_log_subgeomRateDeriv hconc hpos) hs ht
  have hrs := subgeomRateDeriv_pos hconc hpos s
  have hrt := subgeomRateDeriv_pos hconc hpos t
  have hr0 := subgeomRateDeriv_pos hconc hpos 0
  have hrst := subgeomRateDeriv_pos hconc hpos (s + t)
  rw [← Real.log_mul hrst.ne' hr0.ne', ← Real.log_mul hrs.ne' hrt.ne',
    Real.log_le_log_iff (mul_pos hrst hr0) (mul_pos hrs hrt)] at hlog
  exact (le_div_iff₀ hr0).mpr hlog

/-- The Douc–Fort–Moulines–Soulier comparison shift
$G_2(s, w) = H_{1, \psi}^{-1}(H_{1, \psi}(w) + s)$. -/
def dfmsShift (ψ : ℝ → ℝ) (s w : ℝ) : ℝ :=
  subgeomRateInv 1 ψ (subgeomRateIntegral 1 ψ w + s)

/-- Unfolding identity for `dfmsShift`. -/
theorem dfmsShift_def (ψ : ℝ → ℝ) (s w : ℝ) :
    dfmsShift ψ s w = subgeomRateInv 1 ψ (subgeomRateIntegral 1 ψ w + s) :=
  rfl

/-- At shift $s = 0$ and $w \ge 1$, $G_2(0, w) = w$. -/
@[simp, grind =]
theorem dfmsShift_zero {ψ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) ψ) (hpos : ∀ v > 0, 0 < ψ v) {w : ℝ} (hw : 1 ≤ w) :
    dfmsShift ψ 0 w = w := by
  simp [dfmsShift, subgeomRateInv_subgeomRateIntegral one_pos hconc hpos hw]

/-- Lower bound $H_{1, \psi}^{-1}(s) \le G_2(s, w)$ for every $s \in \mathbb{R}$ and $w \ge 1$. -/
theorem subgeomRateInv_le_dfmsShift {ψ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) ψ) (hpos : ∀ v > 0, 0 < ψ v)
    (s : ℝ) {w : ℝ} (hw : 1 ≤ w) :
    subgeomRateInv 1 ψ s ≤ dfmsShift ψ s w := by
  have hH_nonneg : 0 ≤ subgeomRateIntegral 1 ψ w := by
    rw [← subgeomRateIntegral_self 1 ψ]
    exact (lemma_H_one_properties hconc hpos).2.1.monotoneOn le_rfl hw hw
  exact monotone_subgeomRateInv one_pos hconc hpos (by linarith)

private theorem antitoneOn_log_sub_shift {L : ℝ → ℝ}
    (hL : ConcaveOn ℝ (Ici 0) L) {s : ℝ} (hs : 0 ≤ s) :
    AntitoneOn (fun u ↦ L (u + s) - L u) (Ici 0) := by
  intro u₁ hu₁ u₂ hu₂ hu₁₂
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  · rcases eq_or_lt_of_le hu₁₂ with rfl | hlt
    · exact le_rfl
    · have hD_pos : 0 < u₂ + s - u₁ := by linarith
      have hu₂s_mem : u₂ + s ∈ Ici (0 : ℝ) := by
        change 0 ≤ u₂ + s; have : 0 ≤ u₂ := hu₂; linarith
      have hsum1 : (u₂ - u₁) / (u₂ + s - u₁) + s / (u₂ + s - u₁) = 1 := by
        rw [← add_div, div_eq_iff hD_pos.ne']; ring
      have hc1 := hL.2 hu₁ hu₂s_mem (div_nonneg (sub_nonneg.mpr hlt.le) hD_pos.le)
        (div_nonneg hs_pos.le hD_pos.le) hsum1
      have hc2 := hL.2 hu₁ hu₂s_mem (div_nonneg hs_pos.le hD_pos.le)
        (div_nonneg (sub_nonneg.mpr hlt.le) hD_pos.le) (by linarith)
      simp only [smul_eq_mul] at hc1 hc2
      have hp1 : (u₂ - u₁) / (u₂ + s - u₁) * u₁ + s / (u₂ + s - u₁) * (u₂ + s) = u₁ + s := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD_pos.ne']; ring
      have hp2 : s / (u₂ + s - u₁) * u₁ + (u₂ - u₁) / (u₂ + s - u₁) * (u₂ + s) = u₂ := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD_pos.ne']; ring
      rw [hp1] at hc1
      rw [hp2] at hc2
      have hsum : (u₂ - u₁) / (u₂ + s - u₁) * L u₁ + s / (u₂ + s - u₁) * L (u₂ + s) +
          (s / (u₂ + s - u₁) * L u₁ + (u₂ - u₁) / (u₂ + s - u₁) * L (u₂ + s)) =
          L u₁ + L (u₂ + s) := by
        calc _ = ((u₂ - u₁) / (u₂ + s - u₁) + s / (u₂ + s - u₁)) * (L u₁ + L (u₂ + s)) := by ring
          _ = L u₁ + L (u₂ + s) := by rw [hsum1, one_mul]
      linarith

/-- Two-sided derivative of $w \mapsto G_2(s, w)$ whenever $w > 0$ and
$H_{1, \psi}(w) + s > 0$. -/
theorem hasDerivAt_dfmsShift {ψ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) ψ) (hpos : ∀ v > 0, 0 < ψ v)
    {s w : ℝ} (hw : 0 < w) (hsum : 0 < subgeomRateIntegral 1 ψ w + s) :
    HasDerivAt (dfmsShift ψ s) (subgeomRateDeriv ψ (subgeomRateIntegral 1 ψ w + s) / ψ w) w := by
  have hd_inner : HasDerivAt (fun x ↦ subgeomRateIntegral 1 ψ x + s) (ψ w)⁻¹ w :=
    (hasDerivAt_subgeomRateIntegral one_pos hconc hpos hw).add_const s
  have hcomp := (hasDerivAt_subgeomRateInv one_pos hconc hpos hsum).comp w hd_inner
  change HasDerivAt (subgeomRateInv 1 ψ ∘ fun x ↦ subgeomRateIntegral 1 ψ x + s) _ w
  exact hcomp.congr_deriv (by rw [subgeomRateDeriv_def, div_eq_mul_inv])

/-- Concavity of $w \mapsto G_2(s, w)$ on $[1, \infty)$ for every $s \ge 0$. -/
theorem concaveOn_dfmsShift {ψ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) ψ) (hpos : ∀ v > 0, 0 < ψ v) {s : ℝ} (hs : 0 ≤ s) :
    ConcaveOn ℝ (Ici 1) (dfmsShift ψ s) := by
  have hH_props := lemma_H_one_properties hconc hpos
  have hcont_dfms : ContinuousOn (dfmsShift ψ s) (Ici 1) := by
    refine (continuousOn_subgeomRateInv one_pos hconc hpos).comp
      (hH_props.2.2.1.add continuousOn_const) fun w hw ↦ add_nonneg ?_ hs
    rw [← subgeomRateIntegral_self 1 ψ]
    exact hH_props.2.1.monotoneOn le_rfl hw hw
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici 1) hcont_dfms
  · rw [interior_Ici]
    intro w hw
    have hH_pos : 0 < subgeomRateIntegral 1 ψ w := by
      rw [← subgeomRateIntegral_self 1 ψ]
      exact hH_props.2.1 (le_rfl : (1 : ℝ) ∈ Ici 1) hw.le hw
    exact (hasDerivAt_dfmsShift hconc hpos (lt_trans zero_lt_one hw) (by linarith))
      |>.differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro w₁ hw₁ w₂ hw₂ hw₁₂
    have hH₁_pos : 0 < subgeomRateIntegral 1 ψ w₁ := by
      rw [← subgeomRateIntegral_self 1 ψ]; exact hH_props.2.1 le_rfl hw₁.le hw₁
    have hH₂_pos : 0 < subgeomRateIntegral 1 ψ w₂ := by
      rw [← subgeomRateIntegral_self 1 ψ]; exact hH_props.2.1 le_rfl hw₂.le hw₂
    rw [(hasDerivAt_dfmsShift hconc hpos (lt_trans zero_lt_one hw₁) (by linarith)).deriv,
      (hasDerivAt_dfmsShift hconc hpos (lt_trans zero_lt_one hw₂) (by linarith)).deriv]
    let u₁ : ℝ := subgeomRateIntegral 1 ψ w₁
    let u₂ : ℝ := subgeomRateIntegral 1 ψ w₂
    have hanti := antitoneOn_log_sub_shift (concaveOn_log_subgeomRateDeriv hconc hpos) hs
      hH₁_pos.le hH₂_pos.le (hH_props.2.1.monotoneOn hw₁.le hw₂.le hw₁₂)
    have hψw₁ : ψ w₁ = subgeomRateDeriv ψ u₁ := by
      simp [subgeomRateDeriv, u₁, subgeomRateInv_subgeomRateIntegral one_pos hconc hpos hw₁.le]
    have hψw₂ : ψ w₂ = subgeomRateDeriv ψ u₂ := by
      simp [subgeomRateDeriv, u₂, subgeomRateInv_subgeomRateIntegral one_pos hconc hpos hw₂.le]
    rw [hψw₁, hψw₂]
    have hexp := Real.exp_le_exp.mpr hanti
    rwa [Real.exp_sub, Real.exp_sub,
      Real.exp_log (subgeomRateDeriv_pos hconc hpos (u₂ + s)),
      Real.exp_log (subgeomRateDeriv_pos hconc hpos u₂),
      Real.exp_log (subgeomRateDeriv_pos hconc hpos (u₁ + s)),
      Real.exp_log (subgeomRateDeriv_pos hconc hpos u₁)] at hexp

/-- Tangent upper bound for $G_2(s + 1, \cdot)$ on $[1, \infty)$: for $s \ge 0$ and
$w, w' \ge 1$,
$$G_2(s + 1, w') \le G_2(s + 1, w) +
  \frac{r(H_{1, \psi}(w) + s + 1)}{\psi(w)} (w' - w).$$ -/
theorem dfmsShift_add_one_le_tangent {ψ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) ψ) (hpos : ∀ v > 0, 0 < ψ v)
    {s w w' : ℝ} (hs : 0 ≤ s) (hw : 1 ≤ w) (hw' : 1 ≤ w') :
    dfmsShift ψ (s + 1) w' ≤
      dfmsShift ψ (s + 1) w +
        (subgeomRateDeriv ψ (subgeomRateIntegral 1 ψ w + s + 1) / ψ w) * (w' - w) := by
  have hconc_shift := concaveOn_dfmsShift hconc hpos (by linarith : 0 ≤ s + 1)
  have hH_nonneg : 0 ≤ subgeomRateIntegral 1 ψ w := by
    rw [← subgeomRateIntegral_self 1 ψ]
    exact (lemma_H_one_properties hconc hpos).2.1.monotoneOn le_rfl hw hw
  have hd : HasDerivAt (dfmsShift ψ (s + 1))
      (subgeomRateDeriv ψ (subgeomRateIntegral 1 ψ w + s + 1) / ψ w) w := by
    simpa [add_assoc] using hasDerivAt_dfmsShift hconc hpos (lt_of_lt_of_le zero_lt_one hw)
      (by linarith : 0 < subgeomRateIntegral 1 ψ w + (s + 1))
  rcases lt_trichotomy w' w with hlt | rfl | hgt
  · have hslope := hconc_shift.le_slope_of_hasDerivAt hw' hw hlt hd
    rw [slope_def_field] at hslope
    linarith [(le_div_iff₀ (sub_pos.mpr hlt)).mp hslope]
  · simp
  · have hslope := hconc_shift.slope_le_of_hasDerivAt hw hw' hgt hd
    rw [slope_def_field] at hslope
    linarith [(div_le_iff₀ (sub_pos.mpr hgt)).mp hslope]

/-- Backward step inequality for `dfmsShift`: for $s \ge 0$ and $w \ge 1$,
$G_2(s + 1, w) - r(H_{1, \psi}(w) + s + 1) \le G_2(s, w)$. -/
theorem dfmsShift_add_one_sub_le {ψ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioi 0) ψ) (hpos : ∀ v > 0, 0 < ψ v)
    {s w : ℝ} (hs : 0 ≤ s) (hw : 1 ≤ w) :
    dfmsShift ψ (s + 1) w - subgeomRateDeriv ψ (subgeomRateIntegral 1 ψ w + s + 1) ≤
      dfmsShift ψ s w := by
  let u : ℝ := subgeomRateIntegral 1 ψ w + s
  have hH_nonneg : 0 ≤ subgeomRateIntegral 1 ψ w := by
    rw [← subgeomRateIntegral_self 1 ψ]
    exact (lemma_H_one_properties hconc hpos).2.1.monotoneOn le_rfl hw hw
  have hu : 0 ≤ u := add_nonneg hH_nonneg hs
  have hftc := subgeomRateInv_sub_eq_integral one_pos hconc hpos hu (by linarith : u ≤ u + 1)
  have hcont_comp : ContinuousOn (subgeomRateDeriv ψ) (Icc u (u + 1)) :=
    (continuousOn_of_concaveOn_Ioi hconc).comp
      ((continuousOn_subgeomRateInv one_pos hconc hpos).mono fun _ hτ ↦ le_trans hu hτ.1)
      fun τ _ ↦ subgeomRateInv_pos one_pos hconc hpos τ
  have hub : ∫ τ in u..(u + 1), ψ (subgeomRateInv 1 ψ τ) ≤ subgeomRateDeriv ψ (u + 1) := by
    have hconst : ∫ _ in u..(u + 1), subgeomRateDeriv ψ (u + 1) = subgeomRateDeriv ψ (u + 1) := by
      simp [intervalIntegral.integral_const]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on (by linarith)
      (hcont_comp.intervalIntegrable_of_Icc (by linarith)) intervalIntegrable_const fun τ hτ ↦
        monotoneOn_subgeomRateDeriv hconc hpos (le_trans hu hτ.1)
          (le_trans hu (by linarith : u ≤ u + 1)) hτ.2
  have heq1 : dfmsShift ψ (s + 1) w = subgeomRateInv 1 ψ (u + 1) := by
    simp [dfmsShift, u, add_assoc]
  rw [heq1]
  change subgeomRateInv 1 ψ (u + 1) - subgeomRateDeriv ψ (u + 1) ≤ subgeomRateInv 1 ψ u
  linarith

/-! ### Generalized inverses and simultaneous subgeometric drift reduction -/

/-- Generalized inverse on $[0, \infty)$: $F^{-1}(y) = \inf \{x \ge 0 : F(x) \ge y\}$. -/
def genInv (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  sInf {x : ℝ | 0 ≤ x ∧ y ≤ F x}

/-- Unfolding identity for `genInv`. -/
theorem genInv_def (F : ℝ → ℝ) (y : ℝ) :
    genInv F y = sInf {x : ℝ | 0 ≤ x ∧ y ≤ F x} :=
  rfl

/-- Nonnegativity of `genInv` whenever the upper level set in $[0, \infty)$ is nonempty. -/
theorem genInv_nonneg {F : ℝ → ℝ} {y : ℝ}
    (hne : {x : ℝ | 0 ≤ x ∧ y ≤ F x}.Nonempty) :
    0 ≤ genInv F y :=
  le_csInf hne fun _ hx ↦ hx.1

/-- Nonemptiness of $\{x \ge 0 : y \le F(x)\}$ whenever $F(x) \to +\infty$ as $x \to +\infty$. -/
theorem nonempty_genInv_set_of_tendsto_atTop {F : ℝ → ℝ}
    (hF : Tendsto F atTop atTop) (y : ℝ) :
    {x : ℝ | 0 ≤ x ∧ y ≤ F x}.Nonempty := by
  obtain ⟨X, hX⟩ := (tendsto_atTop.mp hF y).exists_forall_of_atTop
  exact ⟨max 0 X, le_max_left _ _, hX _ (le_max_right _ _)⟩

/-- If $F$ is strictly increasing on $[0, \infty)$, $v \ge 0$, and $F(v) < y$, then
$v \le F^{-1}(y)$ whenever $\{x \ge 0 : y \le F(x)\}$ is nonempty. -/
theorem le_genInv_of_apply_lt {F : ℝ → ℝ} {v y : ℝ}
    (hmono : StrictMonoOn F (Ici 0)) (hne : {x : ℝ | 0 ≤ x ∧ y ≤ F x}.Nonempty)
    (hv : 0 ≤ v) (hlt : F v < y) :
    v ≤ genInv F y := by
  refine le_csInf hne fun x hx ↦ ?_
  by_contra! hxv
  exact not_le_of_gt (lt_of_lt_of_le hlt hx.2) (hmono.monotoneOn hx.1 hv hxv.le)

/-- Measurability of the sublevel set $\{x : V(x) \le F^{-1}(y)\}$ for measurable $V$. -/
theorem measurableSet_le_genInv {X : Type*} [MeasurableSpace X] {V : X → ℝ}
    (hV : Measurable V) (F : ℝ → ℝ) (y : ℝ) :
    MeasurableSet {x : X | V x ≤ genInv F y} :=
  hV measurableSet_Iic

/-- Minimal step index at which $1 / G(n) \ge y$, i.e., $(1 / G)^{-1}(y)$ on $\mathbb{N}$. -/
def invDecayStep (G : ℕ → ℝ) (y : ℝ) : ℕ :=
  sInf {n : ℕ | y ≤ 1 / G n}

/-- Unfolding identity for `invDecayStep`. -/
theorem invDecayStep_def (G : ℕ → ℝ) (y : ℝ) :
    invDecayStep G y = sInf {n : ℕ | y ≤ 1 / G n} :=
  rfl

/-- Equivalence between `Nat.ceil` of the real infimum over cast indices and `invDecayStep` when
the threshold set is nonempty. -/
theorem ceil_sInf_cast_eq_invDecayStep {G : ℕ → ℝ} {y : ℝ}
    (hne : {n : ℕ | y ≤ 1 / G n}.Nonempty) :
    ⌈sInf ((Nat.cast : ℕ → ℝ) '' {n : ℕ | y ≤ 1 / G n})⌉₊ = invDecayStep G y := by
  have hleast : IsLeast ((Nat.cast : ℕ → ℝ) '' {n : ℕ | y ≤ 1 / G n}) (invDecayStep G y : ℝ) :=
    ⟨⟨invDecayStep G y, Nat.sInf_mem hne, rfl⟩, fun _ ⟨_, hn, hcast⟩ ↦
      hcast ▸ Nat.cast_le.mpr (Nat.sInf_le hn)⟩
  rw [hleast.csInf_eq, Nat.ceil_natCast]

/-- If $G : \mathbb{N} \to (0, \infty)$ tends to $0$, then $\{n : y \le 1 / G(n)\}$ is nonempty for
every $y \in \mathbb{R}$. -/
theorem nonempty_invDecayStep_set {G : ℕ → ℝ}
    (hG_pos : ∀ n, 0 < G n) (hG_zero : Tendsto G atTop (𝓝 0)) (y : ℝ) :
    {n : ℕ | y ≤ 1 / G n}.Nonempty := by
  have hnhds : Tendsto G atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hG_zero, Eventually.of_forall hG_pos⟩
  have hinv : Tendsto (fun n ↦ 1 / G n) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp hnhds).congr fun n ↦ (one_div (G n)).symm
  exact (tendsto_atTop.mp hinv y).exists

/-- Tail decay guarantee past `invDecayStep`: if $G : \mathbb{N} \to (0, \infty)$ is strictly
decreasing to $0$, then for every $y > 0$ and every $T \ge \mathrm{invDecayStep}(G, y)$,
$G(T) \le 1 / y$. -/
theorem le_one_div_of_invDecayStep_le {G : ℕ → ℝ}
    (hG_pos : ∀ n, 0 < G n) (hG_zero : Tendsto G atTop (𝓝 0)) (hG_anti : StrictAnti G)
    {y : ℝ} {T : ℕ} (hT : invDecayStep G y ≤ T) (hy : 0 < y) :
    G T ≤ 1 / y := by
  have hmem : y ≤ 1 / G (invDecayStep G y) :=
    Nat.sInf_mem (nonempty_invDecayStep_set hG_pos hG_zero y)
  have hGT_pos : 0 < G T := hG_pos T
  have hy_le : y ≤ 1 / G T := hmem.trans (one_div_le_one_div_of_le hGT_pos (hG_anti.antitone hT))
  exact (le_div_iff₀ hy).mpr (by simpa [mul_comm] using (le_div_iff₀ hGT_pos).mp hy_le)

private theorem simult_subgeo_drift_step {X : Type*} {V : X → ℝ} {φ : ℝ → ℝ} {K δ Iv : ℝ} {x : X}
    (hV : 1 ≤ V x) (hφ_mono : StrictMonoOn φ (Ici 0)) (hφ_nonneg : ∀ v ≥ 0, 0 ≤ φ v)
    (hφ_top : Tendsto φ atTop atTop) (hK : 0 ≤ K) (hδ : δ ∈ Ioo 0 1)
    (hdrift : Iv - V x ≤ -φ (V x) + K) :
    Iv - V x ≤ -δ * φ (V x) + K * {x' : X | V x' ≤ genInv φ (K / (1 - δ))}.indicator 1 x := by
  have hVx_nonneg : 0 ≤ V x := le_trans zero_le_one hV
  have hφVx_nonneg : 0 ≤ φ (V x) := hφ_nonneg (V x) hVx_nonneg
  let Cδ : Set X := {x' : X | V x' ≤ genInv φ (K / (1 - δ))}
  by_cases hlarge : K / (1 - δ) ≤ φ (V x)
  · have hK_le : K ≤ φ (V x) * (1 - δ) := (div_le_iff₀ (sub_pos.mpr hδ.2)).mp hlarge
    have hind_nonneg : 0 ≤ K * Cδ.indicator 1 x :=
      mul_nonneg hK (indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    linarith
  · push Not at hlarge
    have hx_mem : x ∈ Cδ :=
      le_genInv_of_apply_lt hφ_mono (nonempty_genInv_set_of_tendsto_atTop hφ_top _)
        hVx_nonneg hlarge
    change Iv - V x ≤ -δ * φ (V x) + K * Cδ.indicator 1 x
    rw [indicator_of_mem hx_mem 1, Pi.one_apply, mul_one]
    nlinarith [hδ.2]

/-- Simultaneous subgeometric drift small-set reduction for a Markov kernel $P$ on $(Y \times X)$:
if $\int V(y)\,P((\gamma, x), dy) - V(x) \le -\phi(V(x)) + K$ for all $(\gamma, x)$, then with
$C_\delta = \{x : V(x) \le \phi^{-1}(K / (1 - \delta))\}$ one has
$\int V(y)\,P((\gamma, x), dy) - V(x) \le -\delta \phi(V(x)) + K \mathbf{1}_{C_\delta}(x)$. -/
theorem lemma_simult_subgeo_drift {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Kernel (Y × X) X) {V : X → ℝ} {φ : ℝ → ℝ} {K δ : ℝ}
    (hV : ∀ x, 1 ≤ V x) (hφ_mono : StrictMonoOn φ (Ici 0))
    (hφ_nonneg : ∀ v ≥ 0, 0 ≤ φ v) (hφ_top : Tendsto φ atTop atTop)
    (hK : 0 ≤ K) (hδ : δ ∈ Ioo 0 1)
    (hdrift : ∀ (γ : Y) (x : X),
      Integrable V (P (γ, x)) ∧ ∫ y, V y ∂P (γ, x) - V x ≤ -φ (V x) + K) :
    ∀ (x : X) (γ : Y),
      ∫ y, V y ∂P (γ, x) - V x ≤
        -δ * φ (V x) + K * {x' : X | V x' ≤ genInv φ (K / (1 - δ))}.indicator 1 x := fun x γ ↦
  simult_subgeo_drift_step (hV x) hφ_mono hφ_nonneg hφ_top hK hδ (hdrift γ x).2

/-- Indexed-family form of `lemma_simult_subgeo_drift` for $P : Y \to \mathrm{Kernel}\ X\ X$. -/
theorem lemma_simult_subgeo_drift_family {X Y : Type*} [MeasurableSpace X]
    (P : Y → Kernel X X) {V : X → ℝ} {φ : ℝ → ℝ} {K δ : ℝ}
    (hV : ∀ x, 1 ≤ V x) (hφ_mono : StrictMonoOn φ (Ici 0))
    (hφ_nonneg : ∀ v ≥ 0, 0 ≤ φ v) (hφ_top : Tendsto φ atTop atTop)
    (hK : 0 ≤ K) (hδ : δ ∈ Ioo 0 1)
    (hdrift : ∀ (γ : Y) (x : X),
      Integrable V (P γ x) ∧ ∫ y, V y ∂P γ x - V x ≤ -φ (V x) + K) :
    ∀ (x : X) (γ : Y),
      ∫ y, V y ∂P γ x - V x ≤
        -δ * φ (V x) + K * {x' : X | V x' ≤ genInv φ (K / (1 - δ))}.indicator 1 x := fun x γ ↦
  simult_subgeo_drift_step (hV x) hφ_mono hφ_nonneg hφ_top hK hδ (hdrift γ x).2

/-! ### Explicit polynomial rate calculus: $\phi(w) = c w^\beta$ -/

/-- Concavity of $w \mapsto c w^\beta$ on $[0, \infty)$ for $c > 0$ and $\beta \in (0, 1)$. -/
theorem concaveOn_Ici_const_mul_rpow {c β : ℝ} (hc : 0 < c) (hβ : β ∈ Ioo 0 1) :
    ConcaveOn ℝ (Ici 0) (fun w : ℝ ↦ c * w ^ β) :=
  (Real.concaveOn_rpow hβ.1.le hβ.2.le).smul hc.le

/-- Concavity of $w \mapsto c w^\beta$ on $(0, \infty)$ for $c > 0$ and $\beta \in (0, 1)$. -/
theorem concaveOn_Ioi_const_mul_rpow {c β : ℝ} (hc : 0 < c) (hβ : β ∈ Ioo 0 1) :
    ConcaveOn ℝ (Ioi 0) (fun w : ℝ ↦ c * w ^ β) :=
  (concaveOn_Ici_const_mul_rpow hc hβ).subset Ioi_subset_Ici_self (convex_Ioi 0)

/-- Strict monotonicity of $w \mapsto c w^\beta$ on $[0, \infty)$ for $c > 0$ and $\beta > 0$. -/
theorem strictMonoOn_const_mul_rpow {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    StrictMonoOn (fun w : ℝ ↦ c * w ^ β) (Ici 0) := fun _ hu _ _ huv ↦
  mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hu huv hβ) hc

/-- Divergence of $w \mapsto c w^\beta$ to $+\infty$ as $w \to +\infty$ for $c > 0$, $\beta > 0$. -/
theorem tendsto_const_mul_rpow_atTop {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    Tendsto (fun w : ℝ ↦ c * w ^ β) atTop atTop :=
  Tendsto.const_mul_atTop hc (tendsto_rpow_atTop hβ)

/-- Sublinearity $\lim_{w \to \infty} c w^\beta / w = 0$ for $\beta < 1$. -/
theorem tendsto_const_mul_rpow_div_self_atTop (c : ℝ) {β : ℝ} (hβ : β < 1) :
    Tendsto (fun w : ℝ ↦ c * w ^ β / w) atTop (𝓝 0) := by
  have hlim : Tendsto (fun w : ℝ ↦ c * w ^ (-(1 - β))) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.mpr hβ)).const_mul c
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  have h1 : w ^ (-(1 - β)) = w ^ (β - 1) := by ring_nf
  rw [h1, Real.rpow_sub hw, Real.rpow_one]
  ring

/-- Closed form for `subgeomRateIntegral` with polynomial drift $\phi(w) = c w^\beta$. -/
theorem subgeomRateIntegral_const_mul_rpow {w₀ w c β : ℝ}
    (hw₀ : 0 < w₀) (hw : 0 < w) (hc : 0 < c) (hβ : β ∈ Ioo 0 1) :
    subgeomRateIntegral w₀ (fun v ↦ c * v ^ β) w =
      (w ^ (1 - β) - w₀ ^ (1 - β)) / ((1 - β) * c) := by
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ.2
  have hderiv : ∀ v ∈ uIcc w₀ w,
      HasDerivAt (fun x ↦ x ^ (1 - β) / ((1 - β) * c)) ((c * v ^ β)⁻¹) v := by
    intro v hv
    have hv_pos : 0 < v := lt_of_lt_of_le (lt_min hw₀ hw) hv.1
    have hd := (Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl hv_pos.ne')).div_const ((1 - β) * c)
    refine hd.congr_deriv ?_
    have hexp : 1 - β - 1 = -β := by ring
    rw [hexp, Real.rpow_neg hv_pos.le]
    field_simp [h1mβ.ne', hc.ne']
  have hint : IntervalIntegrable (fun v ↦ (c * v ^ β)⁻¹) volume w₀ w :=
    intervalIntegrable_inv_of_pos hw₀ hw (concaveOn_Ioi_const_mul_rpow hc hβ)
      fun v hv ↦ mul_pos hc (Real.rpow_pos_of_pos hv β)
  rw [subgeomRateIntegral_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

/-- Closed form for `subgeomRateInv` with polynomial drift $\phi(w) = c w^\beta$:
$$H_{w_0, c (\cdot)^\beta}^{-1}(t) =
  \left((1 - \beta) c t + w_0^{1 - \beta}\right)^{1 / (1 - \beta)}.$$ -/
theorem subgeomRateInv_const_mul_rpow {w₀ c β t : ℝ}
    (hw₀ : 0 < w₀) (hc : 0 < c) (hβ : β ∈ Ioo 0 1) (ht : 0 ≤ t) :
    subgeomRateInv w₀ (fun v ↦ c * v ^ β) t =
      ((1 - β) * c * t + w₀ ^ (1 - β)) ^ (1 / (1 - β)) := by
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ.2
  let B : ℝ := (1 - β) * c * t + w₀ ^ (1 - β)
  let w : ℝ := B ^ (1 / (1 - β))
  have hw₀_pow_pos : 0 < w₀ ^ (1 - β) := Real.rpow_pos_of_pos hw₀ (1 - β)
  have hB_ge : w₀ ^ (1 - β) ≤ B :=
    le_add_of_nonneg_left (by positivity : 0 ≤ (1 - β) * c * t)
  have hB_pos : 0 < B := lt_of_lt_of_le hw₀_pow_pos hB_ge
  have hw_ge : w₀ ≤ w := by
    have hpow := Real.rpow_le_rpow hw₀_pow_pos.le hB_ge (by positivity : 0 ≤ 1 / (1 - β))
    rwa [← Real.rpow_mul hw₀.le, mul_one_div_cancel h1mβ.ne', Real.rpow_one] at hpow
  have hHw : subgeomRateIntegral w₀ (fun v ↦ c * v ^ β) w = t := by
    rw [subgeomRateIntegral_const_mul_rpow hw₀ (lt_of_lt_of_le hw₀ hw_ge) hc hβ]
    have hw_pow : w ^ (1 - β) = B := by
      change (B ^ (1 / (1 - β))) ^ (1 - β) = B
      rw [← Real.rpow_mul hB_pos.le, one_div_mul_cancel h1mβ.ne', Real.rpow_one]
    rw [hw_pow]
    have hnum : B - w₀ ^ (1 - β) = (1 - β) * c * t := add_sub_cancel_right _ _
    rw [hnum, mul_div_cancel_left₀ t (mul_ne_zero h1mβ.ne' hc.ne')]
  have hinv := subgeomRateInv_subgeomRateIntegral hw₀ (concaveOn_Ioi_const_mul_rpow hc hβ)
    (fun v hv ↦ mul_pos hc (Real.rpow_pos_of_pos hv β)) hw_ge
  rwa [hHw] at hinv

/-! ### Explicit log-subgeometric rate calculus: $\phi(w) = c (w + K) / \log(w + K)^\beta$ -/

/-- The log-subgeometric drift/growth function
$\phi(w) = \frac{c (w + K)}{(\log(w + K))^\beta}$. -/
def logSubgeomPhi (c K β : ℝ) (w : ℝ) : ℝ :=
  c * (w + K) / (Real.log (w + K)) ^ β

/-- Unfolding identity for `logSubgeomPhi`. -/
theorem logSubgeomPhi_def (c K β w : ℝ) :
    logSubgeomPhi c K β w = c * (w + K) / (Real.log (w + K)) ^ β :=
  rfl

private theorem add_K_gt_one {K β w : ℝ} (hβ : 0 < β) (hK : Real.exp (β + 1) ≤ K) (hw : 0 ≤ w) :
    1 < w + K := by
  linarith [Real.one_lt_exp_iff.mpr (by linarith : 0 < β + 1)]

private theorem log_add_K_ge {K β w : ℝ}
    (hK : Real.exp (β + 1) ≤ K) (hw : 0 ≤ w) :
    β + 1 ≤ Real.log (w + K) := by
  have h2 := Real.log_le_log (Real.exp_pos _) (by linarith : Real.exp (β + 1) ≤ w + K)
  rwa [Real.log_exp] at h2

private theorem log_add_K_gt {K β w : ℝ}
    (hK : Real.exp (β + 1) ≤ K) (hw : 0 < w) :
    β + 1 < Real.log (w + K) := by
  have h2 := Real.log_lt_log (Real.exp_pos _) (by linarith : Real.exp (β + 1) < w + K)
  rwa [Real.log_exp] at h2

/-- Positivity of `logSubgeomPhi` on $[0, \infty)$ for $c > 0$, $\beta > 0$, and
$K \ge e^{\beta + 1}$. -/
theorem logSubgeomPhi_pos {c K β w : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hK : Real.exp (β + 1) ≤ K) (hw : 0 ≤ w) :
    0 < logSubgeomPhi c K β w := by
  have h1 : 0 < w + K := lt_trans zero_lt_one (add_K_gt_one hβ hK hw)
  have hlog : 0 < Real.log (w + K) := lt_of_lt_of_le (by positivity) (log_add_K_ge hK hw)
  exact div_pos (mul_pos hc h1) (Real.rpow_pos_of_pos hlog β)

/-- Continuity of `logSubgeomPhi` on $[0, \infty)$. -/
theorem continuousOn_logSubgeomPhi {c K β : ℝ}
    (hβ : 0 < β) (hK : Real.exp (β + 1) ≤ K) :
    ContinuousOn (logSubgeomPhi c K β) (Ici 0) := by
  have hshift : ContinuousOn (fun w : ℝ ↦ w + K) (Ici 0) :=
    continuousOn_id.add continuousOn_const
  have hlog : ContinuousOn (fun w : ℝ ↦ Real.log (w + K)) (Ici 0) :=
    Real.continuousOn_log.comp hshift fun _ hw ↦
      (lt_trans zero_lt_one (add_K_gt_one hβ hK hw)).ne'
  have hrpow : ContinuousOn (fun w : ℝ ↦ (Real.log (w + K)) ^ β) (Ici 0) :=
    hlog.rpow_const fun _ hw ↦ Or.inl
      (lt_of_lt_of_le (by positivity) (log_add_K_ge hK hw)).ne'
  exact (continuousOn_const.mul hshift).div hrpow fun _ hw ↦
    (Real.rpow_pos_of_pos (lt_of_lt_of_le (by positivity) (log_add_K_ge hK hw)) β).ne'

private theorem hasDerivAt_log_shift_rpow {K p w : ℝ}
    (hu_pos : 0 < w + K) (hL_pos : 0 < Real.log (w + K)) :
    HasDerivAt (fun x ↦ (Real.log (x + K)) ^ p)
      (p * (Real.log (w + K)) ^ (p - 1) * (w + K)⁻¹) w := by
  have hd_u : HasDerivAt (fun x ↦ x + K) 1 w := (hasDerivAt_id w).add_const K
  have hd_L : HasDerivAt (fun x ↦ Real.log (x + K)) ((w + K)⁻¹) w :=
    (HasDerivAt.comp w (Real.hasDerivAt_log hu_pos.ne') hd_u).congr_deriv (mul_one _)
  have hd_p : HasDerivAt (fun x ↦ (Real.log (x + K)) ^ p)
      ((p * (Real.log (w + K)) ^ (p - 1)) * (w + K)⁻¹) w :=
    HasDerivAt.comp w (Real.hasDerivAt_rpow_const (p := p) (Or.inl hL_pos.ne')) hd_L
  exact hd_p

private theorem hasDerivAt_logSubgeomPhi {c K β w : ℝ}
    (hβ : 0 < β) (hK : Real.exp (β + 1) ≤ K) (hw : 0 ≤ w) :
    HasDerivAt (logSubgeomPhi c K β)
      (c * ((Real.log (w + K)) ^ (-β) - β * (Real.log (w + K)) ^ (-β - 1))) w := by
  have hu_pos : 0 < w + K := lt_trans zero_lt_one (add_K_gt_one hβ hK hw)
  have hL_pos : 0 < Real.log (w + K) := lt_of_lt_of_le (by positivity) (log_add_K_ge hK hw)
  have hd_num : HasDerivAt (fun x ↦ c * (x + K)) (c * 1) w :=
    ((hasDerivAt_id w).add_const K).const_mul c
  have hd_den := hasDerivAt_log_shift_rpow (p := β) hu_pos hL_pos
  have hden_pos : 0 < (Real.log (w + K)) ^ β := Real.rpow_pos_of_pos hL_pos β
  have hd_div : HasDerivAt (logSubgeomPhi c K β) _ w := hd_num.div hd_den hden_pos.ne'
  refine hd_div.congr_deriv ?_
  let L : ℝ := Real.log (w + K)
  have h1 : L ^ β * L ^ (-β) = 1 := by
    rw [← Real.rpow_add hL_pos, add_neg_cancel, Real.rpow_zero]
  have h2 : L ^ (β - 1) = L ^ β * L ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hL_pos]; ring_nf; rfl
  have h3 : L ^ (-β - 1) = L ^ (-β) * L ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hL_pos]; ring_nf; rfl
  change (c * 1 * L ^ β - c * (w + K) * (β * L ^ (β - 1) * (w + K)⁻¹)) / (L ^ β) ^ 2 =
    c * (L ^ (-β) - β * L ^ (-β - 1))
  rw [div_eq_iff (pow_pos hden_pos 2).ne', h2, h3]
  calc c * 1 * L ^ β - c * (w + K) * (β * (L ^ β * L ^ (-1 : ℝ)) * (w + K)⁻¹)
      = c * L ^ β - c * β * L ^ β * L ^ (-1 : ℝ) * ((w + K) * (w + K)⁻¹) := by ring
    _ = c * L ^ β - c * β * L ^ β * L ^ (-1 : ℝ) := by rw [mul_inv_cancel₀ hu_pos.ne', mul_one]
    _ = c * (L ^ (-β) * L ^ β - β * (L ^ (-β) * L ^ β) * L ^ (-1 : ℝ)) * L ^ β := by
        rw [mul_comm (L ^ (-β)) (L ^ β), h1]; ring
    _ = c * (L ^ (-β) - β * (L ^ (-β) * L ^ (-1 : ℝ))) * (L ^ β) ^ 2 := by ring

/-- Strict monotonicity of `logSubgeomPhi` on $[0, \infty)$ for $c > 0$, $\beta > 0$, and
$K \ge e^{\beta + 1}$. -/
theorem strictMonoOn_logSubgeomPhi {c K β : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hK : Real.exp (β + 1) ≤ K) :
    StrictMonoOn (logSubgeomPhi c K β) (Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos
    (f' := fun w ↦ c * ((Real.log (w + K)) ^ (-β) - β * (Real.log (w + K)) ^ (-β - 1)))
    (convex_Ici 0) (continuousOn_logSubgeomPhi hβ hK) ?_ ?_
  · intro w hw
    rw [interior_Ici] at hw ⊢
    exact (hasDerivAt_logSubgeomPhi hβ hK hw.le).hasDerivWithinAt
  · intro w hw
    rw [interior_Ici] at hw
    let L : ℝ := Real.log (w + K)
    have hL_ge : β + 1 ≤ L := log_add_K_ge hK hw.le
    have hL_pos : 0 < L := by linarith
    have hrew : L ^ (-β) - β * L ^ (-β - 1) = L ^ (-β - 1) * (L - β) := by
      have h1 : L ^ (-β) = L ^ (-β - 1 + 1) := by ring_nf
      rw [h1, Real.rpow_add_one hL_pos.ne']; ring
    change 0 < c * (L ^ (-β) - β * L ^ (-β - 1))
    rw [hrew]
    have hpow_pos : 0 < L ^ (-β - 1) := Real.rpow_pos_of_pos hL_pos _
    have hsub_pos : 0 < L - β := by linarith
    positivity

/-- Concavity of `logSubgeomPhi` on $[0, \infty)$ for $c > 0$, $\beta > 0$, and
$K \ge e^{\beta + 1}$. -/
theorem concaveOn_Ici_logSubgeomPhi {c K β : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hK : Real.exp (β + 1) ≤ K) :
    ConcaveOn ℝ (Ici 0) (logSubgeomPhi c K β) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos
    (f' := fun w ↦ c * ((Real.log (w + K)) ^ (-β) - β * (Real.log (w + K)) ^ (-β - 1)))
    (f'' := fun w ↦ c * ((-β) * (Real.log (w + K)) ^ (-β - 1) -
      β * (-β - 1) * (Real.log (w + K)) ^ (-β - 2)) * (w + K)⁻¹)
    (convex_Ici 0) (continuousOn_logSubgeomPhi hβ hK) ?_ ?_ ?_
  · intro w hw
    rw [interior_Ici] at hw ⊢
    exact (hasDerivAt_logSubgeomPhi hβ hK hw.le).hasDerivWithinAt
  · intro w hw
    rw [interior_Ici] at hw ⊢
    have hu_pos : 0 < w + K := lt_trans zero_lt_one (add_K_gt_one hβ hK hw.le)
    have hL_pos : 0 < Real.log (w + K) := lt_of_lt_of_le (by positivity) (log_add_K_ge hK hw.le)
    have hd_p1 := hasDerivAt_log_shift_rpow (p := -β) hu_pos hL_pos
    have hd_p2 : HasDerivAt (fun x ↦ β * (Real.log (x + K)) ^ (-β - 1))
        (β * ((-β - 1) * (Real.log (w + K)) ^ (-β - 1 - 1) * (w + K)⁻¹)) w :=
      (hasDerivAt_log_shift_rpow (p := -β - 1) hu_pos hL_pos).const_mul β
    have hd_sub : HasDerivAt
        (fun x ↦ (Real.log (x + K)) ^ (-β) - β * (Real.log (x + K)) ^ (-β - 1)) _ w :=
      hd_p1.sub hd_p2
    have hd2 : HasDerivAt
        (fun x ↦ c * ((Real.log (x + K)) ^ (-β) - β * (Real.log (x + K)) ^ (-β - 1))) _ w :=
      hd_sub.const_mul c
    refine (hd2.congr_deriv ?_).hasDerivWithinAt
    have hexp : -β - 1 - 1 = -β - 2 := by ring
    rw [hexp]
    ring
  · intro w hw
    rw [interior_Ici] at hw
    let L : ℝ := Real.log (w + K)
    have hu_pos : 0 < w + K := lt_trans zero_lt_one (add_K_gt_one hβ hK hw.le)
    have hL_gt : β + 1 < L := log_add_K_gt hK hw
    have hL_pos : 0 < L := by linarith
    have hrew : (-β) * L ^ (-β - 1) - β * (-β - 1) * L ^ (-β - 2) =
        -(β * L ^ (-β - 2) * (L - (β + 1))) := by
      have h1 : L ^ (-β - 1) = L ^ (-β - 2 + 1) := by ring_nf
      rw [h1, Real.rpow_add_one hL_pos.ne']; ring
    change c * ((-β) * L ^ (-β - 1) - β * (-β - 1) * L ^ (-β - 2)) * (w + K)⁻¹ ≤ 0
    rw [hrew]
    have hpow_pos : 0 < L ^ (-β - 2) := Real.rpow_pos_of_pos hL_pos _
    have hsub_pos : 0 < L - (β + 1) := by linarith
    have hprod_pos : 0 < c * (β * L ^ (-β - 2) * (L - (β + 1))) * (w + K)⁻¹ := by positivity
    linarith

/-- Concavity of `logSubgeomPhi` on $(0, \infty)$ for $c > 0$, $\beta > 0$, and
$K \ge e^{\beta + 1}$. -/
theorem concaveOn_Ioi_logSubgeomPhi {c K β : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hK : Real.exp (β + 1) ≤ K) :
    ConcaveOn ℝ (Ioi 0) (logSubgeomPhi c K β) :=
  (concaveOn_Ici_logSubgeomPhi hc hβ hK).subset Ioi_subset_Ici_self (convex_Ioi 0)

/-- Divergence of `logSubgeomPhi` to $+\infty$ as $w \to +\infty$. -/
theorem tendsto_logSubgeomPhi_atTop {c K β : ℝ} (hc : 0 < c) :
    Tendsto (logSubgeomPhi c K β) atTop atTop := by
  have hlog_top : Tendsto (fun w : ℝ ↦ Real.log (w + K)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop K tendsto_id)
  have hmul_top : Tendsto (fun w : ℝ ↦ c * (Real.exp (Real.log (w + K)) / (Real.log (w + K)) ^ β))
      atTop atTop :=
    Tendsto.const_mul_atTop hc ((tendsto_exp_div_rpow_atTop β).comp hlog_top)
  refine hmul_top.congr' ?_
  filter_upwards [eventually_gt_atTop (-K)] with w hw
  rw [logSubgeomPhi_def, Real.exp_log (by linarith : 0 < w + K), mul_div_assoc]

/-- Sublinearity $\lim_{w \to \infty} \mathrm{logSubgeomPhi}(c, K, \beta, w) / w = 0$ for
$\beta > 0$. -/
theorem tendsto_logSubgeomPhi_div_self_atTop (c K : ℝ) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun w : ℝ ↦ logSubgeomPhi c K β w / w) atTop (𝓝 0) := by
  have h1 : Tendsto (fun w : ℝ ↦ c * (1 + K / w)) atTop (𝓝 (c * (1 + 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id))
  have hlog_top : Tendsto (fun w : ℝ ↦ Real.log (w + K)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop K tendsto_id)
  have h2 : Tendsto (fun w : ℝ ↦ ((Real.log (w + K)) ^ β)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hβ).comp hlog_top)
  have hprod : Tendsto (fun w : ℝ ↦ c * (1 + K / w) * ((Real.log (w + K)) ^ β)⁻¹) atTop (𝓝 0) := by
    simpa using h1.mul h2
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (1 - K))] with w hw
  have hw_pos : 0 < w := lt_of_le_of_lt (le_max_left _ _) hw
  rw [logSubgeomPhi_def]
  field_simp [hw_pos.ne']

/-- Closed form for `subgeomRateIntegral` with `logSubgeomPhi`. -/
theorem subgeomRateIntegral_logSubgeomPhi {w₀ w c K β : ℝ}
    (hw₀ : 0 < w₀) (hw : 0 < w) (hc : 0 < c) (hβ : 0 < β) (hK : Real.exp (β + 1) ≤ K) :
    subgeomRateIntegral w₀ (logSubgeomPhi c K β) w =
      ((Real.log (w + K)) ^ (1 + β) - (Real.log (w₀ + K)) ^ (1 + β)) / ((1 + β) * c) := by
  have h1β : 0 < 1 + β := by positivity
  have hderiv : ∀ v ∈ uIcc w₀ w,
      HasDerivAt (fun x ↦ (Real.log (x + K)) ^ (1 + β) / ((1 + β) * c))
        ((logSubgeomPhi c K β v)⁻¹) v := by
    intro v hv
    have hv_pos : 0 < v := lt_of_lt_of_le (lt_min hw₀ hw) hv.1
    have hu_pos : 0 < v + K := lt_trans zero_lt_one (add_K_gt_one hβ hK hv_pos.le)
    have hL_pos : 0 < Real.log (v + K) :=
      lt_of_lt_of_le (by positivity) (log_add_K_ge hK hv_pos.le)
    have hd_pow := (hasDerivAt_log_shift_rpow (p := 1 + β) hu_pos hL_pos).div_const ((1 + β) * c)
    refine hd_pow.congr_deriv ?_
    have hexp : 1 + β - 1 = β := by ring
    rw [hexp, logSubgeomPhi_def]
    field_simp [h1β.ne', hc.ne', hu_pos.ne', (Real.rpow_pos_of_pos hL_pos β).ne']
  have hint : IntervalIntegrable (fun v ↦ (logSubgeomPhi c K β v)⁻¹) volume w₀ w :=
    intervalIntegrable_inv_of_pos hw₀ hw (concaveOn_Ioi_logSubgeomPhi hc hβ hK)
      fun _ hv ↦ logSubgeomPhi_pos hc hβ hK hv.le
  rw [subgeomRateIntegral_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

/-- Exact closed form for `subgeomRateInv` with `logSubgeomPhi`: for $w_0 > 0$ and $t \ge 0$,
$$H_{w_0, \phi}^{-1}(t) =
  \exp\left(\left((\log(w_0 + K))^{1 + \beta} + (1 + \beta) c t\right)^{1 / (1 + \beta)}\right)
  - K.$$ -/
theorem subgeomRateInv_logSubgeomPhi {w₀ c K β t : ℝ}
    (hw₀ : 0 < w₀) (hc : 0 < c) (hβ : 0 < β) (hK : Real.exp (β + 1) ≤ K) (ht : 0 ≤ t) :
    subgeomRateInv w₀ (logSubgeomPhi c K β) t =
      Real.exp (((Real.log (w₀ + K)) ^ (1 + β) + (1 + β) * c * t) ^ (1 / (1 + β))) - K := by
  have h1β : 0 < 1 + β := by positivity
  let L₀ : ℝ := Real.log (w₀ + K)
  have hw₀K_pos : 0 < w₀ + K := lt_trans zero_lt_one (add_K_gt_one hβ hK hw₀.le)
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le (by positivity) (log_add_K_ge hK hw₀.le)
  let A : ℝ := L₀ ^ (1 + β) + (1 + β) * c * t
  let w : ℝ := Real.exp (A ^ (1 / (1 + β))) - K
  have hL₀_pow_pos : 0 < L₀ ^ (1 + β) := Real.rpow_pos_of_pos hL₀_pos _
  have hA_ge : L₀ ^ (1 + β) ≤ A :=
    le_add_of_nonneg_right (by positivity : 0 ≤ (1 + β) * c * t)
  have hA_pos : 0 < A := lt_of_lt_of_le hL₀_pow_pos hA_ge
  have hpow_ge : L₀ ≤ A ^ (1 / (1 + β)) := by
    have hp := Real.rpow_le_rpow hL₀_pow_pos.le hA_ge (by positivity : 0 ≤ 1 / (1 + β))
    rwa [← Real.rpow_mul hL₀_pos.le, mul_one_div_cancel h1β.ne', Real.rpow_one] at hp
  have hw_ge : w₀ ≤ w := by
    have hexp_ge := Real.exp_le_exp.mpr hpow_ge
    rw [Real.exp_log hw₀K_pos] at hexp_ge
    change w₀ ≤ Real.exp (A ^ (1 / (1 + β))) - K
    linarith
  have hHw : subgeomRateIntegral w₀ (logSubgeomPhi c K β) w = t := by
    rw [subgeomRateIntegral_logSubgeomPhi hw₀ (lt_of_lt_of_le hw₀ hw_ge) hc hβ hK]
    have hwK_eq : w + K = Real.exp (A ^ (1 / (1 + β))) := sub_add_cancel _ _
    rw [hwK_eq, Real.log_exp, ← Real.rpow_mul hA_pos.le, one_div_mul_cancel h1β.ne', Real.rpow_one]
    have hnum : A - L₀ ^ (1 + β) = (1 + β) * c * t := add_sub_cancel_left _ _
    rw [hnum, mul_div_cancel_left₀ t (mul_ne_zero h1β.ne' hc.ne')]
  have hinv := subgeomRateInv_subgeomRateIntegral hw₀ (concaveOn_Ioi_logSubgeomPhi hc hβ hK)
    (fun _ hv ↦ logSubgeomPhi_pos hc hβ hK hv.le) hw_ge
  rwa [hHw] at hinv

/-- Upper bound for `subgeomRateInv` with `logSubgeomPhi`: for $w_0 > 0$, $\beta > 0$,
$K \ge e^{\beta + 1}$, and $t \ge 0$,
$$H_{w_0, \phi}^{-1}(t) \le (w_0 + K) \exp\left(((1 + \beta) c t)^{1 / (1 + \beta)}\right).$$ -/
theorem subgeomRateInv_logSubgeomPhi_le {w₀ c K β t : ℝ}
    (hw₀ : 0 < w₀) (hc : 0 < c) (hβ : 0 < β) (hK : Real.exp (β + 1) ≤ K) (ht : 0 ≤ t) :
    subgeomRateInv w₀ (logSubgeomPhi c K β) t ≤
      (w₀ + K) * Real.exp (((1 + β) * c * t) ^ (1 / (1 + β))) := by
  rw [subgeomRateInv_logSubgeomPhi hw₀ hc hβ hK ht]
  have h1β : 0 < 1 + β := by positivity
  let p : ℝ := 1 / (1 + β)
  have hconc_p : ConcaveOn ℝ (Ici 0) (fun x : ℝ ↦ x ^ p) :=
    Real.concaveOn_rpow (by positivity) (div_le_one_of_le₀ (by linarith) h1β.le)
  let L₀ : ℝ := Real.log (w₀ + K)
  have hw₀K_pos : 0 < w₀ + K := lt_trans zero_lt_one (add_K_gt_one hβ hK hw₀.le)
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le (by positivity) (log_add_K_ge hK hw₀.le)
  have hsub := subadditive_of_concaveOn_nonneg hconc_p (Real.rpow_nonneg le_rfl p)
    (Real.rpow_nonneg hL₀_pos.le (1 + β)) (by positivity : 0 ≤ (1 + β) * c * t)
  have hL₀_cancel : (L₀ ^ (1 + β)) ^ p = L₀ := by
    rw [← Real.rpow_mul hL₀_pos.le, mul_one_div_cancel h1β.ne', Real.rpow_one]
  rw [hL₀_cancel] at hsub
  have hexp_le := Real.exp_le_exp.mpr hsub
  rw [Real.exp_add, Real.exp_log hw₀K_pos] at hexp_le
  linarith [lt_of_lt_of_le (Real.exp_pos _) hK]

end Papers.arxiv_2411_17084
