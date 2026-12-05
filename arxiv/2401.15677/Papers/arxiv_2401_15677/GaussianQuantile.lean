module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "A probabilistic analysis on
   general probabilistic scheduling problems", arXiv:2401.15677 (v1),
   https://arxiv.org/abs/2401.15677, DOI: https://doi.org/10.1109/ISIT57864.2024.10619582.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.QuantileConvergence
public import Papers.arxiv_2401_15677.BerryEsseen
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Upper-Tail Quantiles, Standard Normal Lipschitz Stability, and Berry–Esseen Quantile Bounds

This module defines the nonnegative upper-tail quantile `upperTailQuantile` for real-valued random
variables, proves local Lipschitz continuity of `ProbabilityTheory.stdNormalQuantile` on compact
subintervals of `(0, 1)`, and establishes finite-sample Berry–Esseen upper-tail probability and
quantile bounds for sums of nonnegative i.i.d. random variables.

## Main declarations

* `Papers.«arxiv-2401.15677».upperTailQuantile`,
  `Papers.«arxiv-2401.15677».upperTailQuantile_def`,
  `Papers.«arxiv-2401.15677».upperTailQuantile_nonneg`,
  `Papers.«arxiv-2401.15677».upperTailQuantile_le_of_prob_le`,
  `Papers.«arxiv-2401.15677».le_upperTailQuantile_of_forall`,
  `Papers.«arxiv-2401.15677».nonempty_upperTailQuantile_set`,
  `Papers.«arxiv-2401.15677».upperTailQuantile_pos_homog`,
  `Papers.«arxiv-2401.15677».upperTailQuantile_ae_const`,
  `Papers.«arxiv-2401.15677».upperTailQuantile_const`: upper-tail quantile definition, order
  characterization, Markov nonemptiness, positive homogeneity, and almost-sure constant evaluation.
* `Papers.«arxiv-2401.15677».stdNormalQuantile_lipschitzOn`: local Lipschitz continuity of
  `ProbabilityTheory.stdNormalQuantile` on `Set.Icc a b` for `0 < a ≤ b < 1`.
* `Papers.«arxiv-2401.15677».abs_measureReal_sum_gt_sub_cdf_gaussianReal_le`,
  `Papers.«arxiv-2401.15677».exists_abs_upperTailQuantile_sum_sub_le`: Berry–Esseen upper-tail
  deviation bound and uniform `O(1)` second-order quantile expansion for nonnegative i.i.d. sums.

## Source correspondence

Corresponds to `arXiv:2401.15677v1` Section 6 (`Second-order_asymptotics.tex`):
* Definition of the optimal threshold rate `R_n^+(ε)` in the second-order asymptotic analysis:
  `Papers.«arxiv-2401.15677».upperTailQuantile` and
  `Papers.«arxiv-2401.15677».upperTailQuantile_pos_homog`.
* Berry–Esseen upper-tail normal approximation and inverted two-sided tail bound:
  `Papers.«arxiv-2401.15677».abs_measureReal_sum_gt_sub_cdf_gaussianReal_le`.
* First-order mean-value stability of `Φ⁻¹` on compact interior intervals:
  `Papers.«arxiv-2401.15677».stdNormalQuantile_lipschitzOn`.
* Uniform `O(1)` second-order quantile expansion `n E[T(J)] - √(V(S_m) n) Φ⁻¹(ε) + O(1)`:
  `Papers.«arxiv-2401.15677».exists_abs_upperTailQuantile_sum_sub_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2401_15677

/-! ### 1. Upper-Tail Quantiles -/

/-- Upper-tail quantile `inf {t ≥ 0 | P(Z > t) ≤ ε}` of a real random variable `Z` under `P`
at tail level `ε`. -/
noncomputable def upperTailQuantile {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → ℝ) (ε : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ P.real {ω | t < Z ω} ≤ ε}

/-- Unfolding identity for `upperTailQuantile`. -/
theorem upperTailQuantile_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → ℝ) (ε : ℝ) :
    upperTailQuantile P Z ε = sInf {t : ℝ | 0 ≤ t ∧ P.real {ω | t < Z ω} ≤ ε} := by rfl

/-- `upperTailQuantile` is always nonnegative. -/
theorem upperTailQuantile_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → ℝ) (ε : ℝ) : 0 ≤ upperTailQuantile P Z ε :=
  Real.sInf_nonneg fun _ ht ↦ ht.1

/-- Any nonnegative threshold `t` with `P.real {ω | t < Z ω} ≤ ε` bounds `upperTailQuantile`
from above. -/
theorem upperTailQuantile_le_of_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {ε t : ℝ} (ht : 0 ≤ t) (hprob : P.real {ω | t < Z ω} ≤ ε) :
    upperTailQuantile P Z ε ≤ t :=
  csInf_le ⟨0, fun _ hs ↦ hs.1⟩ ⟨ht, hprob⟩

/-- Any lower bound `r` on all nonnegative thresholds `t` with `P.real {ω | t < Z ω} ≤ ε`
bounds `upperTailQuantile` from below when the threshold set is nonempty. -/
theorem le_upperTailQuantile_of_forall {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {ε r : ℝ} (hne : {t : ℝ | 0 ≤ t ∧ P.real {ω | t < Z ω} ≤ ε}.Nonempty)
    (h : ∀ t : ℝ, 0 ≤ t → P.real {ω | t < Z ω} ≤ ε → r ≤ t) :
    r ≤ upperTailQuantile P Z ε :=
  le_csInf hne fun t ht ↦ h t ht.1 ht.2

/-- Markov nonemptiness: for an integrable random variable `Z` on a probability space and any
`ε > 0`, the upper-tail threshold set `{t ≥ 0 | P.real {ω | t < Z ω} ≤ ε}` is nonempty. -/
theorem nonempty_upperTailQuantile_set {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Integrable Z P) {ε : ℝ} (hε : 0 < ε) :
    {t : ℝ | 0 ≤ t ∧ P.real {ω | t < Z ω} ≤ ε}.Nonempty := by
  let M : ℝ := ∫ ω, |Z ω| ∂P
  have hM_nn : 0 ≤ M := integral_nonneg fun ω ↦ abs_nonneg (Z ω)
  let t : ℝ := M / ε + 1
  have ht_pos : 0 < t := by positivity
  refine ⟨t, ht_pos.le, ?_⟩
  have hmarkov : t * P.real {ω | t ≤ |Z ω|} ≤ M :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦ abs_nonneg (Z ω)) hZ.abs t
  have hsub : {ω | t < Z ω} ⊆ {ω | t ≤ |Z ω|} :=
    fun ω (hω : t < Z ω) ↦ hω.le.trans (le_abs_self (Z ω))
  have hle_div : P.real {ω | t < Z ω} ≤ M / t :=
    (measureReal_mono hsub).trans ((le_div_iff₀' ht_pos).mpr hmarkov)
  refine hle_div.trans ((div_le_iff₀ ht_pos).mpr ?_)
  have heps : ε * t = M + ε := by
    dsimp [t]
    rw [mul_add, mul_div_cancel₀ M hε.ne', mul_one]
  linarith

/-- Positive scaling of the threshold variable rescales `upperTailQuantile` by `c⁻¹`. -/
theorem upperTailQuantile_pos_homog {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {ε c : ℝ} (hc : 0 < c)
    (hne : {t : ℝ | 0 ≤ t ∧ P.real {ω | t < Z ω} ≤ ε}.Nonempty) :
    sInf {α : ℝ | 0 ≤ α ∧ P.real {ω | c * α < Z ω} ≤ ε} =
      c⁻¹ * upperTailQuantile P Z ε := by
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ P.real {ω | t < Z ω} ≤ ε}
  let S' : Set ℝ := {α : ℝ | 0 ≤ α ∧ P.real {ω | c * α < Z ω} ≤ ε}
  have hmap_to : ∀ {t : ℝ}, t ∈ S → c⁻¹ * t ∈ S' := by
    rintro t ⟨ht0, htp⟩
    refine ⟨mul_nonneg (inv_nonneg.mpr hc.le) ht0, ?_⟩
    simpa only [mul_inv_cancel_left₀ hc.ne'] using htp
  have hmap_from : ∀ {α : ℝ}, α ∈ S' → c * α ∈ S :=
    fun ⟨hα0, hαp⟩ ↦ ⟨mul_nonneg hc.le hα0, hαp⟩
  have hne' : S'.Nonempty := by
    obtain ⟨t, ht⟩ := hne
    exact ⟨c⁻¹ * t, hmap_to ht⟩
  have hbdd' : BddBelow S' := ⟨0, fun _ hα ↦ hα.1⟩
  have hbdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
  rw [upperTailQuantile_def]
  refine le_antisymm ?_ ?_
  · rw [← mul_le_mul_iff_right₀ hc, mul_inv_cancel_left₀ hc.ne']
    refine le_csInf hne fun t ht ↦ ?_
    calc c * sInf S' ≤ c * (c⁻¹ * t) :=
          mul_le_mul_of_nonneg_left (csInf_le hbdd' (hmap_to ht)) hc.le
      _ = t := mul_inv_cancel_left₀ hc.ne' t
  · refine le_csInf hne' fun α hα ↦ ?_
    rw [inv_mul_le_iff₀ hc]
    exact csInf_le hbdd (hmap_from hα)

/-- On a probability space, a random variable almost surely equal to `c ≥ 0` has
`upperTailQuantile` equal to `c` for any `ε ∈ (0, 1)`. -/
theorem upperTailQuantile_ae_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {c ε : ℝ} (hc : 0 ≤ c) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hZ : ∀ᵐ ω ∂P, Z ω = c) : upperTailQuantile P Z ε = c := by
  have hprob_c : P.real {ω | c < Z ω} ≤ ε := by
    have hae : ({ω | c < Z ω} : Set Ω) =ᵐ[P] (∅ : Set Ω) := by
      filter_upwards [hZ] with ω hω
      simp [hω]
    rw [measureReal_congr hae, measureReal_empty]
    exact hε0.le
  refine le_antisymm (upperTailQuantile_le_of_prob_le hc hprob_c) ?_
  refine le_upperTailQuantile_of_forall ⟨c, hc, hprob_c⟩ fun t _ htp ↦ ?_
  by_contra! htc
  have hae : ({ω | t < Z ω} : Set Ω) =ᵐ[P] (Set.univ : Set Ω) := by
    filter_upwards [hZ] with ω hω
    simp [hω, htc]
  rw [measureReal_congr hae, probReal_univ] at htp
  linarith

/-- On a probability space, a constant random variable `c ≥ 0` has `upperTailQuantile` equal to `c`
for any `ε ∈ (0, 1)`. -/
theorem upperTailQuantile_const {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {c ε : ℝ} (hc : 0 ≤ c) (hε0 : 0 < ε) (hε1 : ε < 1) :
    upperTailQuantile P (fun _ ↦ c) ε = c :=
  upperTailQuantile_ae_const hc hε0 hε1 (Eventually.of_forall fun _ ↦ rfl)

/-! ### 2. Standard Normal Quantile Local Lipschitz Continuity -/

/-- `ProbabilityTheory.stdNormalQuantile` is Lipschitz continuous on every compact interval
`Set.Icc a b` with `0 < a ≤ b < 1`. -/
theorem stdNormalQuantile_lipschitzOn {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      |ProbabilityTheory.stdNormalQuantile x - ProbabilityTheory.stdNormalQuantile y| ≤
        K * |x - y| := by
  let Φ : ℝ → ℝ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
  let xa : ℝ := ProbabilityTheory.stdNormalQuantile a
  let xb : ℝ := ProbabilityTheory.stdNormalQuantile b
  let M : ℝ := max (xa ^ 2) (xb ^ 2)
  let cmin : ℝ := (√(2 * Real.pi))⁻¹ * Real.exp (-(M / 2))
  have hcmin_pos : 0 < cmin := by positivity
  have hderiv : ∀ u : ℝ, HasDerivAt Φ (ProbabilityTheory.gaussianPDFReal 0 1 u) u :=
    fun u ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero u
  have hdiff : Differentiable ℝ Φ := fun u ↦ (hderiv u).differentiableAt
  have hderiv_ge : ∀ u ∈ interior (Set.Icc xa xb), cmin ≤ deriv Φ u := by
    intro u hu
    have hu_icc : u ∈ Set.Icc xa xb := interior_subset hu
    rw [(hderiv u).deriv, TauCeti.Probability.gaussianPDFReal_zero_one u]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq_le : u ^ 2 ≤ M := by
      rcases le_or_gt 0 u with hu0 | hu0
      · exact (pow_le_pow_left₀ hu0 hu_icc.2 2).trans (le_max_right _ _)
      · have hxa_u : xa ≤ u := hu_icc.1
        have hsq : u ^ 2 ≤ xa ^ 2 := by nlinarith
        exact hsq.trans (le_max_left _ _)
    linarith
  have hmvt := (convex_Icc xa xb).mul_sub_le_image_sub_of_le_deriv
    hdiff.continuous.continuousOn hdiff.differentiableOn hderiv_ge
  have hmono : MonotoneOn ProbabilityTheory.stdNormalQuantile (Set.Ioo 0 1) :=
    ProbabilityTheory.strictMonoOn_stdNormalQuantile.monotoneOn
  have ha_oo : a ∈ Set.Ioo 0 1 := ⟨ha, hab.trans_lt hb⟩
  have hb_oo : b ∈ Set.Ioo 0 1 := ⟨ha.trans_le hab, hb⟩
  have hmem_q : ∀ z ∈ Set.Icc a b, ProbabilityTheory.stdNormalQuantile z ∈ Set.Icc xa xb := by
    intro z hz
    have hz_oo : z ∈ Set.Ioo 0 1 := ⟨ha.trans_le hz.1, hz.2.trans_lt hb⟩
    exact ⟨hmono ha_oo hz_oo hz.1, hmono hz_oo hb_oo hz.2⟩
  refine ⟨cmin⁻¹, inv_pos.mpr hcmin_pos, ?_⟩
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · simpa only [abs_sub_comm] using this y hy x hx (le_of_not_ge hxy)
  have hx_oo : x ∈ Set.Ioo 0 1 := ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  have hy_oo : y ∈ Set.Ioo 0 1 := ⟨ha.trans_le hy.1, hy.2.trans_lt hb⟩
  have hq_le : ProbabilityTheory.stdNormalQuantile x ≤ ProbabilityTheory.stdNormalQuantile y :=
    hmono hx_oo hy_oo hxy
  have hstep := hmvt (ProbabilityTheory.stdNormalQuantile x) (hmem_q x hx)
    (ProbabilityTheory.stdNormalQuantile y) (hmem_q y hy) hq_le
  have hcdf_x : Φ (ProbabilityTheory.stdNormalQuantile x) = x :=
    ProbabilityTheory.cdf_gaussianReal_stdNormalQuantile hx_oo.1 hx_oo.2
  have hcdf_y : Φ (ProbabilityTheory.stdNormalQuantile y) = y :=
    ProbabilityTheory.cdf_gaussianReal_stdNormalQuantile hy_oo.1 hy_oo.2
  rw [hcdf_x, hcdf_y] at hstep
  rw [abs_sub_comm (ProbabilityTheory.stdNormalQuantile x),
    abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hq_le), abs_of_nonneg (sub_nonneg.mpr hxy)]
  exact (le_inv_mul_iff₀ hcmin_pos).mpr hstep

/-! ### 3. Berry–Esseen Upper-Tail Bound and Quantile Expansion -/

/-- Upper-tail Berry–Esseen inequality for i.i.d. sums: for mutually independent, identically
distributed measurable real random variables `Y : ℕ → Ω → ℝ` with finite third absolute moment,
positive variance `0 < Var[Y 0; P]`, and `1 ≤ n`, the upper-tail probability `P(∑_{j < n} Y_j > t)`
approximates `Φ((n P[Y 0] - t) / (√Var[Y 0; P] * √n))` within
`E[|Y 0 - P[Y 0]| ^ 3] / ((√Var[Y 0; P]) ^ 3 * √n)`. -/
theorem abs_measureReal_sum_gt_sub_cdf_gaussianReal_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} {n : ℕ} (hind : ProbabilityTheory.iIndepFun Y P)
    (hident : ∀ j, ProbabilityTheory.IdentDistrib (Y j) (Y 0) P P)
    (hmeas : ∀ j, Measurable (Y j)) (hint3 : Integrable (fun ω ↦ |Y 0 ω| ^ 3) P)
    (hvar : 0 < Var[Y 0; P]) (hn : 1 ≤ n) (t : ℝ) :
    |P.real {ω | t < ∑ j ∈ Finset.range n, Y j ω} -
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          (((n : ℝ) * P[Y 0] - t) / (√Var[Y 0; P] * √(n : ℝ)))| ≤
      (∫ ω, |Y 0 ω - P[Y 0]| ^ 3 ∂P) / ((√Var[Y 0; P]) ^ 3 * √(n : ℝ)) := by
  let μ : ℝ := P[Y 0]
  let sn : ℝ := √Var[Y 0; P] * √(n : ℝ)
  have hsn_pos : 0 < sn :=
    mul_pos (Real.sqrt_pos.mpr hvar) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  let x : ℝ := (t - (n : ℝ) * μ) / sn
  have hsum_meas : Measurable (fun ω ↦ ∑ j ∈ Finset.range n, Y j ω) :=
    Finset.measurable_sum (Finset.range n) fun j _ ↦ hmeas j
  have hle_meas : MeasurableSet {ω | ∑ j ∈ Finset.range n, Y j ω ≤ t} :=
    measurableSet_Iic.preimage hsum_meas
  have hcompl : {ω | t < ∑ j ∈ Finset.range n, Y j ω} =
      {ω | ∑ j ∈ Finset.range n, Y j ω ≤ t}ᶜ := by
    ext ω
    simp [not_le]
  have hset_eq : {ω | ∑ j ∈ Finset.range n, Y j ω ≤ t} =
      {ω | sn⁻¹ * ∑ j ∈ Finset.range n, (Y j ω - μ) ≤ x} := by
    ext ω
    simp only [mem_ofPred_eq]
    have hsum_sub : ∑ j ∈ Finset.range n, (Y j ω - μ) =
        (∑ j ∈ Finset.range n, Y j ω) - (n : ℝ) * μ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum_sub, inv_mul_eq_div]
    dsimp [x]
    rw [div_le_div_iff_of_pos_right hsn_pos, sub_le_sub_iff_right]
  have hneg_arg : ((n : ℝ) * μ - t) / sn = -x := by
    dsimp [x]
    ring
  have hcdf_neg : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
      (((n : ℝ) * μ - t) / sn) =
      1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by
    rw [hneg_arg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  have hprob_gt : P.real {ω | t < ∑ j ∈ Finset.range n, Y j ω} =
      1 - P.real {ω | sn⁻¹ * ∑ j ∈ Finset.range n, (Y j ω - μ) ≤ x} := by
    rw [hcompl, probReal_compl_eq_one_sub hle_meas, hset_eq]
  have habs_eq : |P.real {ω | t < ∑ j ∈ Finset.range n, Y j ω} -
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          (((n : ℝ) * P[Y 0] - t) / (√Var[Y 0; P] * √(n : ℝ)))| =
      |P.real {ω | sn⁻¹ * ∑ j ∈ Finset.range n, (Y j ω - P[Y 0]) ≤ x} -
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x| := by
    change |P.real {ω | t < ∑ j ∈ Finset.range n, Y j ω} -
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (((n : ℝ) * μ - t) / sn)| = _
    rw [hprob_gt, hcdf_neg]
    rw [show (1 - P.real {ω | sn⁻¹ * ∑ j ∈ Finset.range n, (Y j ω - μ) ≤ x}) -
        (1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x) =
      -(P.real {ω | sn⁻¹ * ∑ j ∈ Finset.range n, (Y j ω - μ) ≤ x} -
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x) by ring, abs_neg]
  rw [habs_eq]
  exact abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_one hind hident hint3 hvar hn x

private lemma integrable_and_memLp_two_of_integrable_abs_cube {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    (hint3 : Integrable (fun ω ↦ |f ω| ^ 3) P) : Integrable f P ∧ MemLp f 2 P := by
  have hint1 : Integrable f P := by
    refine ((integrable_const (1 : ℝ)).add hint3).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rcases le_or_gt |f ω| 1 with hle | hgt
    · linarith [pow_nonneg (abs_nonneg (f ω)) 3]
    · linarith [pow_le_pow_right₀ hgt.le (by omega : 1 ≤ 3)]
  have hint2 : Integrable (fun ω ↦ f ω ^ 2) P := by
    refine ((integrable_const (1 : ℝ)).add hint3).mono' (hf.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_pow]
    rcases le_or_gt |f ω| 1 with hle | hgt
    · have hsq : |f ω| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (f ω)]
      linarith [pow_nonneg (abs_nonneg (f ω)) 3]
    · linarith [pow_le_pow_right₀ hgt.le (by omega : 2 ≤ 3)]
  exact ⟨hint1, (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hint2⟩

private lemma exists_abs_upperTailQuantile_sum_sub_le_of_var_eq_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hident : ∀ j, ProbabilityTheory.IdentDistrib (Y j) (Y 0) P P)
    (hmeas : ∀ j, Measurable (Y j)) (hnonneg : ∀ j ω, 0 ≤ Y j ω)
    (hint3 : Integrable (fun ω ↦ |Y 0 ω| ^ 3) P) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hvar0 : Var[Y 0; P] = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |upperTailQuantile P (fun ω ↦ ∑ j ∈ Finset.range n, Y j ω) ε -
        ((n : ℝ) * P[Y 0] -
          √(Var[Y 0; P] * (n : ℝ)) * ProbabilityTheory.stdNormalQuantile ε)| ≤ C := by
  have hmem2 : MemLp (Y 0) 2 P :=
    (integrable_and_memLp_two_of_integrable_abs_cube (hmeas 0) hint3).2
  have hY0_ae : ∀ᵐ ω ∂P, Y 0 ω = P[Y 0] := ae_eq_integral_of_variance_eq_zero hmem2 hvar0
  have hYj_ae : ∀ j : ℕ, ∀ᵐ ω ∂P, Y j ω = P[Y 0] := fun j ↦
    (hident j).symm.ae_snd (measurableSet_singleton (P[Y 0])) hY0_ae
  have hall_ae : ∀ᵐ ω ∂P, ∀ j : ℕ, Y j ω = P[Y 0] := ae_all_iff.mpr hYj_ae
  have hμ_nn : 0 ≤ P[Y 0] := integral_nonneg (hnonneg 0)
  refine ⟨0, le_rfl, fun n _ ↦ ?_⟩
  have hsum_ae : ∀ᵐ ω ∂P, ∑ j ∈ Finset.range n, Y j ω = (n : ℝ) * P[Y 0] := by
    filter_upwards [hall_ae] with ω hω
    rw [Finset.sum_congr rfl fun j _ ↦ hω j, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [upperTailQuantile_ae_const (mul_nonneg (Nat.cast_nonneg n) hμ_nn) hε0 hε1 hsum_ae,
    hvar0, zero_mul, Real.sqrt_zero, zero_mul, sub_zero, sub_self, abs_zero]

private lemma exists_abs_upperTailQuantile_sum_sub_le_of_var_pos {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hind : ProbabilityTheory.iIndepFun Y P)
    (hident : ∀ j, ProbabilityTheory.IdentDistrib (Y j) (Y 0) P P)
    (hmeas : ∀ j, Measurable (Y j)) (hnonneg : ∀ j ω, 0 ≤ Y j ω)
    (hint3 : Integrable (fun ω ↦ |Y 0 ω| ^ 3) P) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hvar : 0 < Var[Y 0; P]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |upperTailQuantile P (fun ω ↦ ∑ j ∈ Finset.range n, Y j ω) ε -
        ((n : ℝ) * P[Y 0] -
          √(Var[Y 0; P] * (n : ℝ)) * ProbabilityTheory.stdNormalQuantile ε)| ≤ C := by
  have hY0_int1 : Integrable (Y 0) P :=
    (integrable_and_memLp_two_of_integrable_abs_cube (hmeas 0) hint3).1
  let μ : ℝ := P[Y 0]
  have hμ_pos : 0 < μ := by
    rcases (integral_nonneg (hnonneg 0) : 0 ≤ μ).eq_or_lt with hμ0 | hμp
    · exfalso
      have hae0 : Y 0 =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg (hnonneg 0) hY0_int1).mp hμ0.symm
      have hv0 : Var[Y 0; P] = 0 := by rw [variance_congr hae0, variance_zero]
      exact hvar.ne' hv0
    · exact hμp
  let σ : ℝ := √Var[Y 0; P]
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  let CBE : ℝ := (∫ ω, |Y 0 ω - P[Y 0]| ^ 3 ∂P) / σ ^ 3
  have hCBE_nn : 0 ≤ CBE :=
    div_nonneg (integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) 3) (pow_nonneg hσ_pos.le 3)
  obtain ⟨K, hK_pos, hK⟩ := stdNormalQuantile_lipschitzOn
    (by linarith : 0 < ε / 2) (by linarith : ε / 2 ≤ (1 + ε) / 2) (by linarith : (1 + ε) / 2 < 1)
  let δ : ℝ := min (ε / 2) ((1 - ε) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  let Mq : ℝ := max 0 (ProbabilityTheory.stdNormalQuantile ((1 + ε) / 2))
  have hMq_nn : 0 ≤ Mq := le_max_left 0 _
  let R : ℝ := max 1 (max (CBE / δ) (σ * Mq / μ))
  have hR_ge_one : 1 ≤ R := le_max_left 1 _
  have hR_nn : 0 ≤ R := zero_le_one.trans hR_ge_one
  let N₀ : ℕ := ⌈R ^ 2⌉₊ + 1
  have hN₀_pos : 0 < N₀ := Nat.succ_pos _
  let Ctail : ℝ := σ * K * CBE
  have hCtail_nn : 0 ≤ Ctail := mul_nonneg (mul_nonneg hσ_pos.le hK_pos.le) hCBE_nn
  let f : ℕ → ℝ := fun n ↦
    |upperTailQuantile P (fun ω ↦ ∑ j ∈ Finset.range n, Y j ω) ε -
      ((n : ℝ) * P[Y 0] - √(Var[Y 0; P] * (n : ℝ)) * ProbabilityTheory.stdNormalQuantile ε)|
  have htail_bound : ∀ n : ℕ, N₀ ≤ n → f n ≤ Ctail := by
    intro n hn_ge
    have hn1 : 1 ≤ n := (Nat.succ_le_iff.mpr hN₀_pos).trans hn_ge
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsqrtn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsn_pos : 0 < σ * √(n : ℝ) := mul_pos hσ_pos hsqrtn_pos
    have hR_le_sqrtn : R ≤ √(n : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hceil : R ^ 2 ≤ (⌈R ^ 2⌉₊ : ℝ) := Nat.le_ceil (R ^ 2)
      have hcast : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_ge
      have hN0_cast : (N₀ : ℝ) = (⌈R ^ 2⌉₊ : ℝ) + 1 := by simp [N₀]
      linarith
    let Bn : ℝ := CBE / √(n : ℝ)
    have hBn_nn : 0 ≤ Bn := div_nonneg hCBE_nn hsqrtn_pos.le
    have hBn_le_δ : Bn ≤ δ := by
      have h1 : CBE / δ ≤ √(n : ℝ) :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hR_le_sqrtn
      exact (div_le_iff₀ hsqrtn_pos).mpr (((div_le_iff₀ hδ_pos).mp h1).trans_eq (mul_comm _ _))
    have hBn_le_eps : Bn ≤ ε / 2 := hBn_le_δ.trans (min_le_left _ _)
    have hBn_le_one : Bn ≤ (1 - ε) / 2 := hBn_le_δ.trans (min_le_right _ _)
    have hqm_mem : ε - Bn ∈ Set.Icc (ε / 2) ((1 + ε) / 2) := ⟨by linarith, by linarith⟩
    have hqp_mem : ε + Bn ∈ Set.Icc (ε / 2) ((1 + ε) / 2) := ⟨by linarith, by linarith⟩
    have hq0_mem : ε ∈ Set.Icc (ε / 2) ((1 + ε) / 2) := ⟨by linarith, by linarith⟩
    have hqm_oo : ε - Bn ∈ Set.Ioo 0 1 := ⟨by linarith, by linarith⟩
    have hqp_oo : ε + Bn ∈ Set.Ioo 0 1 := ⟨by linarith, by linarith⟩
    let qm : ℝ := ProbabilityTheory.stdNormalQuantile (ε - Bn)
    let qp : ℝ := ProbabilityTheory.stdNormalQuantile (ε + Bn)
    let q0 : ℝ := ProbabilityTheory.stdNormalQuantile ε
    have hcdf_qm : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) qm = ε - Bn :=
      ProbabilityTheory.cdf_gaussianReal_stdNormalQuantile hqm_oo.1 hqm_oo.2
    have hcdf_qp : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) qp = ε + Bn :=
      ProbabilityTheory.cdf_gaussianReal_stdNormalQuantile hqp_oo.1 hqp_oo.2
    let Sn : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, Y j ω
    have hSn_int : Integrable Sn P :=
      integrable_finsetSum (Finset.range n) fun j _ ↦ (hident j).integrable_iff.mpr hY0_int1
    have hne_Sn : {t : ℝ | 0 ≤ t ∧ P.real {ω | t < Sn ω} ≤ ε}.Nonempty :=
      nonempty_upperTailQuantile_set hSn_int hε0
    have hbe_rate : (∫ ω, |Y 0 ω - P[Y 0]| ^ 3 ∂P) / ((√Var[Y 0; P]) ^ 3 * √(n : ℝ)) = Bn := by
      dsimp [Bn, CBE, σ]
      rw [div_div]
    have hqm_le_Mq : qm ≤ Mq := by
      have hmid_oo : (1 + ε) / 2 ∈ Set.Ioo 0 1 := ⟨by linarith, by linarith⟩
      exact (ProbabilityTheory.strictMonoOn_stdNormalQuantile.monotoneOn hqm_oo hmid_oo
        hqm_mem.2).trans (le_max_right 0 _)
    have hthi_nn : 0 ≤ (n : ℝ) * μ - σ * √(n : ℝ) * qm := by
      have h1 : σ * Mq ≤ √(n : ℝ) * μ :=
        (div_le_iff₀ hμ_pos).mp (((le_max_right _ _).trans (le_max_right _ _)).trans hR_le_sqrtn)
      have h2 : σ * √(n : ℝ) * qm ≤ σ * √(n : ℝ) * Mq :=
        mul_le_mul_of_nonneg_left hqm_le_Mq hsn_pos.le
      have h3 : σ * √(n : ℝ) * Mq = √(n : ℝ) * (σ * Mq) := by ring
      have h4 : √(n : ℝ) * (σ * Mq) ≤ √(n : ℝ) * (√(n : ℝ) * μ) :=
        mul_le_mul_of_nonneg_left h1 hsqrtn_pos.le
      have h5 : √(n : ℝ) * (√(n : ℝ) * μ) = (n : ℝ) * μ := by
        rw [← mul_assoc, ← sq, Real.sq_sqrt hn_pos.le]
      linarith
    have hquant_le : upperTailQuantile P Sn ε ≤ (n : ℝ) * μ - σ * √(n : ℝ) * qm := by
      let thi : ℝ := (n : ℝ) * μ - σ * √(n : ℝ) * qm
      refine upperTailQuantile_le_of_prob_le hthi_nn ?_
      have hbe :=
        abs_measureReal_sum_gt_sub_cdf_gaussianReal_le hind hident hmeas hint3 hvar hn1 thi
      rw [hbe_rate] at hbe
      have harg : ((n : ℝ) * P[Y 0] - thi) / (√Var[Y 0; P] * √(n : ℝ)) = qm := by
        change ((n : ℝ) * μ - ((n : ℝ) * μ - σ * √(n : ℝ) * qm)) / (σ * √(n : ℝ)) = qm
        field_simp [hsn_pos.ne']
        ring
      change |P.real {ω | thi < Sn ω} -
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          (((n : ℝ) * P[Y 0] - thi) / (√Var[Y 0; P] * √(n : ℝ)))| ≤ Bn at hbe
      rw [harg, hcdf_qm] at hbe
      linarith [(abs_le.mp hbe).2]
    have hle_quant : (n : ℝ) * μ - σ * √(n : ℝ) * qp ≤ upperTailQuantile P Sn ε := by
      refine le_upperTailQuantile_of_forall hne_Sn fun t _ htp ↦ ?_
      have hbe :=
        abs_measureReal_sum_gt_sub_cdf_gaussianReal_le hind hident hmeas hint3 hvar hn1 t
      rw [hbe_rate] at hbe
      change |P.real {ω | t < Sn ω} -
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          (((n : ℝ) * μ - t) / (σ * √(n : ℝ)))| ≤ Bn at hbe
      have hcdf_le : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          (((n : ℝ) * μ - t) / (σ * √(n : ℝ))) ≤
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) qp := by
        rw [hcdf_qp]
        linarith [(abs_le.mp hbe).1]
      have harg_le : ((n : ℝ) * μ - t) / (σ * √(n : ℝ)) ≤ qp :=
        (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le.mp hcdf_le
      have hmul := (div_le_iff₀ hsn_pos).mp harg_le
      linarith
    have hlip_p : qp - q0 ≤ K * Bn := by
      have hp := hK (ε + Bn) hqp_mem ε hq0_mem
      have habs : |(ε + Bn) - ε| = Bn := by rw [add_sub_cancel_left, abs_of_nonneg hBn_nn]
      rw [habs] at hp
      exact (le_abs_self _).trans hp
    have hlip_m : q0 - qm ≤ K * Bn := by
      have hm := hK ε hq0_mem (ε - Bn) hqm_mem
      have habs : |ε - (ε - Bn)| = Bn := by rw [sub_sub_cancel, abs_of_nonneg hBn_nn]
      rw [habs] at hm
      exact (le_abs_self _).trans hm
    have hprod_eq : σ * √(n : ℝ) * (K * Bn) = Ctail := by
      dsimp [Ctail, Bn]
      field_simp [hsqrtn_pos.ne']
    have hsqrt_var : √(Var[Y 0; P] * (n : ℝ)) = σ * √(n : ℝ) :=
      Real.sqrt_mul hvar.le (n : ℝ)
    dsimp [f]
    change |upperTailQuantile P Sn ε - ((n : ℝ) * μ - √(Var[Y 0; P] * (n : ℝ)) * q0)| ≤ Ctail
    rw [hsqrt_var]
    refine abs_le.mpr ⟨?_, ?_⟩
    · nlinarith
    · nlinarith
  let hne_range : (Finset.range N₀).Nonempty := ⟨0, Finset.mem_range.mpr hN₀_pos⟩
  refine ⟨max Ctail ((Finset.range N₀).sup' hne_range f), hCtail_nn.trans (le_max_left _ _), ?_⟩
  intro n _
  rcases le_or_gt N₀ n with hge | hlt
  · exact (htail_bound n hge).trans (le_max_left _ _)
  · exact (Finset.le_sup' f (Finset.mem_range.mpr hlt)).trans (le_max_right _ _)

/-- Second-order quantile asymptotic bound for nonnegative i.i.d. sums: for mutually independent,
identically distributed measurable nonnegative random variables `Y : ℕ → Ω → ℝ` with finite third
absolute moment and any `ε ∈ (0, 1)`, there exists a constant `C ≥ 0` independent of `n` such that
for all `n ≥ 1`,
`|upperTailQuantile P (fun ω ↦ ∑ j ∈ Finset.range n, Y j ω) ε -`
`(n * P[Y 0] - √(Var[Y 0; P] * n) * Φ⁻¹(ε))| ≤ C`. -/
theorem exists_abs_upperTailQuantile_sum_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hind : ProbabilityTheory.iIndepFun Y P)
    (hident : ∀ j, ProbabilityTheory.IdentDistrib (Y j) (Y 0) P P)
    (hmeas : ∀ j, Measurable (Y j)) (hnonneg : ∀ j ω, 0 ≤ Y j ω)
    (hint3 : Integrable (fun ω ↦ |Y 0 ω| ^ 3) P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |upperTailQuantile P (fun ω ↦ ∑ j ∈ Finset.range n, Y j ω) ε -
        ((n : ℝ) * P[Y 0] -
          √(Var[Y 0; P] * (n : ℝ)) * ProbabilityTheory.stdNormalQuantile ε)| ≤ C := by
  rcases (variance_nonneg (Y 0) P).eq_or_lt with hvar0 | hvar
  · exact exists_abs_upperTailQuantile_sum_sub_le_of_var_eq_zero hident hmeas hnonneg hint3 hε0 hε1
      hvar0.symm
  · exact exists_abs_upperTailQuantile_sum_sub_le_of_var_pos hind hident hmeas hnonneg hint3 hε0 hε1
      hvar

end Papers.arxiv_2401_15677
