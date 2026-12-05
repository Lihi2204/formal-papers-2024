module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "The hanging chain problem
   with respect to a circle", arXiv:2405.12947 (v1), https://arxiv.org/abs/2405.12947. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2405_12947.MaximalSolutions
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence
/-!
# Positive-Power Circle Catenaries: Exterior Radial Graphs and Interior Periodic Solutions
Classification of positive-power circle catenaries ($\alpha > 0$) on $(0, 1)$ and $(1, \infty)$
(`arXiv:2405.12947v1`, Theorems `\label{t1}`, and `\label{t3}`):
- **Exterior ($\alpha > 0$, $1 < r_0$)**: `strictConvexOn_maxPowerSol_of_one_lt`,
  `deriv_maxPowerSol_eq_zero_iff_of_one_lt`, `not_isGlobalPowerIVP_of_one_lt`,
  `maxPowerHalfSpan_le_pi_div_two_of_one_lt`, `nonparamCurve_mem_unitCircleRight_of_one_lt`,
  `tendsto_maxPowerSol_atTop_nhdsLT_of_one_lt`, `tendsto_deriv_maxPowerSol_atTop_nhdsLT_of_one_lt`,
  and `tendsto_infDist_nonparamCurve_rayFromOrigin_of_one_lt`.
- **Interior ($\alpha > 0$, $0 < r_0 < 1$, $r_0 \ne 1 / (1 + \alpha)$)**:
  `isGlobalPowerIVP_of_mem_Ioo_zero_one`, `conjugateRadius` (`exists_unique_conjugateRadius`,
  `conjugateRadius_one`), `exists_halfPeriod_and_periodic_of_mem_Ioo`,
  `catenary_halfPeriod_conjugate_shift`, `tendsto_catenaryHalfPeriod_zero_and_one`, and
  `catenary_boundary_segment_convergence`.
## Source correspondence & errata
Corresponds to `arXiv:2405.12947v1`, Sections `\label{s2}` and
`\label{s3}`. In Theorem `\label{t1}`(2) (lines 246 and 261), the proof sets
$\bar{r}(s) = r(s + T)$ instead of $\bar{r}(s) = r(s + s_1) = r(s + T / 2)$, stating
$r(s; 1 - r_0) = r(s + T; r_0)$ at $T$ rather than $T / 2$; the conjugate shift
$r(s + T / 2; r_0) = r(s; 1 - r_0)$ holds at $T / 2$ (`catenary_halfPeriod_conjugate_shift`). -/
public section
noncomputable section
open Filter MeasureTheory Metric MinimalSurface Set Topology
namespace Papers.arxiv_2405_12947
private lemma contDiffOn_one_deriv_of_two {f : ℝ → ℝ} {D : Set ℝ} (hD : IsOpen D)
    (hc2 : ContDiffOn ℝ 2 f D) : ContDiffOn ℝ 1 (deriv f) D :=
  ((contDiffOn_succ_iff_deriv_of_isOpen hD).mp hc2).2.2
private lemma hasDerivAt_of_contDiffOn_univ {f : ℝ → ℝ} {n : WithTop ℕ∞}
    (hc : ContDiffOn ℝ n f univ) (hn : (n : WithTop ℕ∞) ≠ 0) (s : ℝ) : HasDerivAt f (deriv f s) s :=
  ((hc.differentiableOn hn s (mem_univ s)).differentiableAt univ_mem).hasDerivAt
private lemma strictMonoOn_Icc_of_deriv_pos {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ s ∈ Ioo a b, 0 < deriv f s) : StrictMonoOn f (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) hc fun _ hs ↦ hd _ (interior_Icc (a := a) ▸ hs)
private lemma contDiffOn_maxPowerSol {α r₀ : ℝ} (hr0 : 0 < r₀) (hne : r₀ ≠ 1) :
    ContDiffOn ℝ 2 (maxPowerSol α r₀) (maxPowerDomain α r₀) :=
  (isPowerCatenaryODE_iff.mp (isPowerCatenaryIVP_iff.mp
    (isPowerCatenaryIVP_maxPowerSol hr0 hne)).2.1).1
private lemma deriv_maxPowerSol_zero {α r₀ : ℝ} (hr0 : 0 < r₀) (hne : r₀ ≠ 1) :
    deriv (maxPowerSol α r₀) 0 = 0 :=
  (isPowerCatenaryIVP_iff.mp (isPowerCatenaryIVP_maxPowerSol hr0 hne)).2.2.2.1
private lemma maxCatenarySol_zero (r₀ : ℝ) : maxCatenarySol r₀ 0 = r₀ := by
  rw [maxCatenarySol_eq, maxPowerSol_zero]
private lemma rpow_two_mul {x : ℝ} (hx : 0 ≤ x) (α : ℝ) : (x ^ α) ^ 2 = x ^ (2 * α) := by
  rw [← Real.rpow_natCast (x ^ α) 2, ← Real.rpow_mul hx, Nat.cast_ofNat, mul_comm α 2]
private lemma abs_sub_one_rpow_two (x : ℝ) : |x - 1| ^ (2 * (1 : ℝ)) = (x - 1) ^ 2 := by
  rw [mul_one, Real.rpow_two, sq_abs]
private lemma interiorWeight_sq {α u : ℝ} (hu : u ∈ Ioo 0 1) :
    u ^ 2 * |u - 1| ^ (2 * α) = (u * (1 - u) ^ α) ^ 2 := by
  rw [abs_of_neg (sub_neg.mpr hu.2), neg_sub, mul_pow, rpow_two_mul (sub_pos.mpr hu.2).le]
private lemma mul_sqrt_le_sqrt {a b c : ℝ} (ha : 0 ≤ a) (h : a ^ 2 * b ≤ c) : a * √b ≤ √c :=
  Real.sqrt_sq ha ▸ (Real.sqrt_mul (sq_nonneg a) b).symm.trans_le (Real.sqrt_le_sqrt h)
private lemma sqrt_r0_lt_quarter {r₀ : ℝ} (hr0 : 0 < r₀) (hs : r₀ < 1 / 16) : √r₀ < 1 / 4 :=
  (Real.sqrt_lt_sqrt hr0.le (by linarith : r₀ < (1 / 4 : ℝ) ^ 2)).trans_eq
    (Real.sqrt_sq (by norm_num))
private lemma continuousOn_inv_sq {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun u : ℝ ↦ (1 : ℝ) / u ^ 2) (Icc a b) := fun _ hu ↦
  (continuousAt_const.div (continuousAt_id.pow 2)
    (pow_ne_zero 2 (ha.trans_le hu.1).ne')).continuousWithinAt
private lemma integral_one_div_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ u in a..b, (1 : ℝ) / u ^ 2) = a⁻¹ - b⁻¹ :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ -u⁻¹) (fun _ hu ↦
    ((hasDerivAt_inv (ha.trans_le (uIcc_of_le hab ▸ hu).1).ne').neg).congr_deriv
      (by field_simp [(ha.trans_le (uIcc_of_le hab ▸ hu).1).ne']))
    ((continuousOn_inv_sq ha).intervalIntegrable_of_Icc hab)).trans (by ring)
private lemma continuousOn_inv_mul_sqrt_sub_sq {r₀ a b : ℝ} (hr0 : 0 < r₀) (ha : r₀ < a) :
    ContinuousOn (fun u : ℝ ↦ 1 / (u * √(u ^ 2 - r₀ ^ 2))) (Icc a b) := fun _ hu ↦
  (continuousAt_const.div (continuousAt_id.mul (((continuousAt_id.pow 2).sub
    continuousAt_const).sqrt)) (mul_ne_zero (hr0.trans (ha.trans_le hu.1)).ne'
      (Real.sqrt_pos.mpr (by dsimp; nlinarith [ha.trans_le hu.1])).ne')).continuousWithinAt
private def extIntegrand (α r₀ u : ℝ) : ℝ :=
  1 / (u * √(u ^ 2 * |u - 1| ^ (2 * α) - r₀ ^ 2 * |r₀ - 1| ^ (2 * α)))
private lemma continuousOn_extIntegrand {α r₀ a b : ℝ} (hα : 0 < α) (hr1 : 1 < r₀) (ha : r₀ < a) :
    ContinuousOn (extIntegrand α r₀) (Icc a b) := fun u hu ↦ by
  have hu1 : 1 < u := hr1.trans (ha.trans_le hu.1); have hsub1 : 0 < r₀ - 1 := sub_pos.mpr hr1
  have hrad_pos : 0 < u ^ 2 * |u - 1| ^ (2 * α) - r₀ ^ 2 * |r₀ - 1| ^ (2 * α) := by
    rw [abs_of_pos (sub_pos.mpr hu1), abs_of_pos hsub1]
    have := Real.rpow_le_rpow hsub1.le (by linarith [hu.1] : r₀ - 1 ≤ u - 1) (by positivity : 0 ≤ 2
      * α)
    have : r₀ ^ 2 < u ^ 2 := by nlinarith [zero_lt_one.trans hr1, ha.trans_le hu.1]
    nlinarith [sq_pos_of_pos (zero_lt_one.trans hu1), Real.rpow_pos_of_pos hsub1 (2 * α)]
  exact (continuousAt_const.div (continuousAt_id.mul ((((continuousAt_id.pow 2).mul
    (((continuousAt_id.sub continuousAt_const).abs).rpow_const (Or.inl (abs_ne_zero.mpr
    (sub_ne_zero.mpr hu1.ne'))))).sub continuousAt_const).sqrt)) (mul_ne_zero (zero_lt_one.trans
    hu1).ne' (Real.sqrt_pos.mpr hrad_pos).ne')).continuousWithinAt
private lemma one_div_mul_le_prod {u s c d : ℝ} (hu : 0 < u) (hc : 0 < c) (hd : 0 < d)
    (h : c * d ≤ s) : 1 / (u * s) ≤ (1 / c) * (1 / (u * d)) := by
  rw [one_div_mul_one_div]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
private lemma integral_extIntegrand_le {α r₀ a b C : ℝ} {f : ℝ → ℝ} (hα : 0 < α) (hr1 : 1 < r₀)
    (ha : r₀ < a) (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hpt : ∀ u ∈ Icc a b, extIntegrand α r₀ u ≤ C * f u) :
    (∫ u in a..b, extIntegrand α r₀ u) ≤ C * ∫ u in a..b, f u :=
  (intervalIntegral.integral_mono_on hab ((continuousOn_extIntegrand hα hr1
    ha).intervalIntegrable_of_Icc hab) ((continuousOn_const.mul hf).intervalIntegrable_of_Icc hab)
    hpt).trans_eq (intervalIntegral.integral_const_mul C f)
/-- **Strict second derivative in the exterior regime** (`α > 0`, `1 < r₀`). -/
theorem deriv2_maxPowerSol_pos_of_one_lt {α r₀ : ℝ} (hα : 0 < α) (hr1 : 1 < r₀)
    {s : ℝ} (hs : s ∈ maxPowerDomain α r₀) : 0 < deriv (deriv (maxPowerSol α r₀)) s := by
  have hrs1 := one_lt_maxPowerSol hr1 hs
  exact pos_of_mul_pos_right (((isPowerCatenaryODE_iff.mp (isPowerCatenaryIVP_iff.mp
    (isPowerCatenaryIVP_maxPowerSol (zero_lt_one.trans hr1) hr1.ne')).2.1).2 s hs) ▸
    add_pos_of_nonneg_of_pos (mul_nonneg (by nlinarith) (sq_nonneg _)) (mul_pos (by nlinarith)
    (sq_pos_of_pos (zero_lt_one.trans hrs1)))) (mul_pos (zero_lt_one.trans hrs1) (sub_pos.mpr
    hrs1)).le
/-- **Strict convexity in the exterior regime** (Theorems `\label{t2}`(2) and `\label{t3}`(2)). -/
theorem strictConvexOn_maxPowerSol_of_one_lt {α r₀ : ℝ} (hα : 0 < α) (hr1 : 1 < r₀) :
    StrictConvexOn ℝ (maxPowerDomain α r₀) (maxPowerSol α r₀) :=
  strictConvexOn_of_deriv2_pos' (isPreconnected_maxPowerDomain α r₀).convex
    (contDiffOn_maxPowerSol (zero_lt_one.trans hr1) hr1.ne').continuousOn
    fun _ hs ↦ deriv2_maxPowerSol_pos_of_one_lt hα hr1 hs
/-- Specialization of `strictConvexOn_maxPowerSol_of_one_lt` to the circle catenary $\alpha = 1$. -/
theorem strictConvexOn_maxCatenarySol_of_one_lt {r₀ : ℝ} (hr1 : 1 < r₀) :
    StrictConvexOn ℝ (maxCatenaryDomain r₀) (maxCatenarySol r₀) := by
  simpa [maxCatenaryDomain_eq, maxCatenarySol_eq] using strictConvexOn_maxPowerSol_of_one_lt
    zero_lt_one hr1
private lemma strictMonoOn_deriv_maxPowerSol_of_one_lt {α r₀ : ℝ} (hα : 0 < α) (hr1 : 1 < r₀) :
    StrictMonoOn (deriv (maxPowerSol α r₀)) (maxPowerDomain α r₀) :=
  strictMonoOn_of_deriv_pos (isPreconnected_maxPowerDomain α r₀).convex
    (contDiffOn_one_deriv_of_two (isOpen_maxPowerDomain α r₀)
      (contDiffOn_maxPowerSol (zero_lt_one.trans hr1) hr1.ne')).continuousOn
    fun _ hs ↦ deriv2_maxPowerSol_pos_of_one_lt hα hr1 ((isOpen_maxPowerDomain α r₀).interior_eq ▸
      hs)
/-- For $\alpha > 0$ and $1 < r_0$, `deriv (maxPowerSol α r₀) s > 0` for $s > 0$ in the domain. -/
theorem deriv_maxPowerSol_pos_of_one_lt {α r₀ : ℝ} (hα : 0 < α) (hr1 : 1 < r₀)
    {s : ℝ} (hs : s ∈ maxPowerDomain α r₀) (hs0 : 0 < s) : 0 < deriv (maxPowerSol α r₀) s := by
  simpa [deriv_maxPowerSol_zero (zero_lt_one.trans hr1) hr1.ne'] using
    strictMonoOn_deriv_maxPowerSol_of_one_lt hα hr1
      (zero_mem_maxPowerDomain (zero_lt_one.trans hr1) hr1.ne') hs hs0
/-- For $\alpha > 0$ and $1 < r_0$, `deriv (maxPowerSol α r₀) s < 0` for $s < 0$ in the domain. -/
theorem deriv_maxPowerSol_neg_of_one_lt {α r₀ : ℝ} (hα : 0 < α) (hr1 : 1 < r₀)
    {s : ℝ} (hs : s ∈ maxPowerDomain α r₀) (hs0 : s < 0) : deriv (maxPowerSol α r₀) s < 0 := by
  simpa [deriv_maxPowerSol_zero (zero_lt_one.trans hr1) hr1.ne'] using
    strictMonoOn_deriv_maxPowerSol_of_one_lt hα hr1 hs
      (zero_mem_maxPowerDomain (zero_lt_one.trans hr1) hr1.ne') hs0
/-- **Unique critical point at $s = 0$** (Theorems `\label{t2}`(1) and `\label{t3}`(2)). -/
theorem deriv_maxPowerSol_eq_zero_iff_of_one_lt {α r₀ : ℝ} (hα : 0 < α) (hr1 : 1 < r₀)
    {s : ℝ} (hs : s ∈ maxPowerDomain α r₀) : deriv (maxPowerSol α r₀) s = 0 ↔ s = 0 := by
  rcases lt_trichotomy s 0 with h | rfl | h
  · exact ⟨fun hd ↦ ((deriv_maxPowerSol_neg_of_one_lt hα hr1 hs h).ne hd).elim, (h.ne · |>.elim)⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ deriv_maxPowerSol_zero (zero_lt_one.trans hr1) hr1.ne'⟩
  · exact ⟨fun hd ↦ ((deriv_maxPowerSol_pos_of_one_lt hα hr1 hs h).ne' hd).elim, (h.ne' · |>.elim)⟩
/-- Strict monotonicity of `maxPowerSol α r₀` on `maxPowerDomain α r₀ ∩ Set.Ici 0`. -/
theorem strictMonoOn_maxPowerSol_Ici_of_one_lt {α r₀ : ℝ} (hα : 0 < α) (hr1 : 1 < r₀) :
    StrictMonoOn (maxPowerSol α r₀) (maxPowerDomain α r₀ ∩ Set.Ici 0) :=
  strictMonoOn_of_deriv_pos ((isPreconnected_maxPowerDomain α r₀).convex.inter (convex_Ici 0))
    ((contDiffOn_maxPowerSol (zero_lt_one.trans hr1) hr1.ne').continuousOn.mono inter_subset_left)
    fun _ hs ↦ deriv_maxPowerSol_pos_of_one_lt hα hr1 (interior_subset hs).1
      (by have h0 := interior_mono inter_subset_right hs; rwa [interior_Ici] at h0)
/-- Strict antitonicity of `maxPowerSol α r₀` on `maxPowerDomain α r₀ ∩ Set.Iic 0`. -/
theorem strictAntiOn_maxPowerSol_Iic_of_one_lt {α r₀ : ℝ} (hα : 0 < α) (hr1 : 1 < r₀) :
    StrictAntiOn (maxPowerSol α r₀) (maxPowerDomain α r₀ ∩ Set.Iic 0) := fun a ha b hb hab ↦
  maxPowerSol_neg α r₀ a ▸ maxPowerSol_neg α r₀ b ▸ strictMonoOn_maxPowerSol_Ici_of_one_lt hα hr1
    ⟨(neg_mem_maxPowerDomain_iff α r₀ b).mpr hb.1, neg_nonneg.mpr hb.2⟩
    ⟨(neg_mem_maxPowerDomain_iff α r₀ a).mpr ha.1, neg_nonneg.mpr ha.2⟩ (neg_lt_neg hab)
/-- Global strict minimum at $s = 0$: $r_0 < \text{maxPowerSol}\ \alpha\ r_0\ s$ for $s \ne 0$. -/
theorem maxPowerSol_gt_of_one_lt {α r₀ : ℝ} (hα : 0 < α) (hr1 : 1 < r₀)
    {s : ℝ} (hs : s ∈ maxPowerDomain α r₀) (hs0 : s ≠ 0) : r₀ < maxPowerSol α r₀ s := by
  have h0D := zero_mem_maxPowerDomain (α := α) (zero_lt_one.trans hr1) hr1.ne'
  conv_lhs => rw [← maxPowerSol_zero α r₀]
  rcases lt_or_gt_of_ne hs0 with hneg | hpos
  · exact strictAntiOn_maxPowerSol_Iic_of_one_lt hα hr1 ⟨hs, hneg.le⟩ ⟨h0D, le_rfl⟩ hneg
  · exact strictMonoOn_maxPowerSol_Ici_of_one_lt hα hr1 ⟨h0D, le_rfl⟩ ⟨hs, hpos.le⟩ hpos
private lemma hasDerivAt_inv_mul_arctan_sqrt {r₀ u : ℝ} (hr0 : 0 < r₀) (hu : r₀ < u) :
    HasDerivAt (fun w : ℝ ↦ r₀⁻¹ * Real.arctan (√(w ^ 2 - r₀ ^ 2) / r₀))
      (1 / (u * √(u ^ 2 - r₀ ^ 2))) u := by
  have hdiff : 0 < u ^ 2 - r₀ ^ 2 := (by nlinarith)
  have hsqrt : HasDerivAt (fun w : ℝ ↦ √(w ^ 2 - r₀ ^ 2)) (u / √(u ^ 2 - r₀ ^ 2)) u :=
    (((hasDerivAt_pow 2 u).sub_const (r₀ ^ 2)).sqrt hdiff.ne').congr_deriv
      (by norm_num; field_simp [(Real.sqrt_pos.mpr hdiff).ne'])
  refine (((Real.hasDerivAt_arctan _).comp u (hsqrt.div_const r₀)).const_mul r₀⁻¹).congr_deriv ?_
  rw [show 1 + (√(u ^ 2 - r₀ ^ 2) / r₀) ^ 2 = u ^ 2 / r₀ ^ 2 by
    rw [div_pow, Real.sq_sqrt hdiff.le]; field_simp [hr0.ne']; ring]
  field_simp [hr0.ne', (hr0.trans hu).ne', (Real.sqrt_pos.mpr hdiff).ne']
private lemma integral_one_div_mul_sqrt_sub_sq {r₀ a b : ℝ} (hr0 : 0 < r₀) (ha : r₀ < a)
    (hab : a ≤ b) : (∫ u in a..b, 1 / (u * √(u ^ 2 - r₀ ^ 2))) =
      r₀⁻¹ * Real.arctan (√(b ^ 2 - r₀ ^ 2) / r₀) - r₀⁻¹ * Real.arctan (√(a ^ 2 - r₀ ^ 2) / r₀) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hu ↦ hasDerivAt_inv_mul_arctan_sqrt hr0 (ha.trans_le (uIcc_of_le hab ▸ hu).1))
    ((continuousOn_inv_mul_sqrt_sub_sq hr0 ha).intervalIntegrable_of_Icc hab)
private lemma power_quadrature_exterior {α r₀ s₁ s₂ : ℝ} (hα : 0 < α) (hr1 : 1 < r₀)
    (hs₁ : s₁ ∈ maxPowerDomain α r₀) (hs₂ : s₂ ∈ maxPowerDomain α r₀)
    (hs₁0 : 0 < s₁) (h12 : s₁ ≤ s₂) : (s₂ - s₁) / (r₀ * (r₀ - 1) ^ α) =
      ∫ u in maxPowerSol α r₀ s₁..maxPowerSol α r₀ s₂, extIntegrand α r₀ u := by
  have hIcc := (isPreconnected_maxPowerDomain α r₀).ordConnected.out hs₁ hs₂
  simpa [extIntegrand, abs_of_pos (sub_pos.mpr hr1)] using (power_quadrature_of_deriv_pos
    (isOpen_maxPowerDomain α r₀) (isPreconnected_maxPowerDomain α r₀)
    (isPowerCatenaryIVP_maxPowerSol (zero_lt_one.trans hr1) hr1.ne') h12 hIcc fun _ hτ ↦
      deriv_maxPowerSol_pos_of_one_lt hα hr1 (hIcc (Ioo_subset_Icc_self hτ))
        (hs₁0.trans hτ.1)).symm
private lemma mem_maxPowerDomain_lt_pi_div_two_of_one_lt {α r₀ : ℝ} (hα : 0 < α) (hr1 : 1 < r₀)
    {s : ℝ} (hs : s ∈ maxPowerDomain α r₀) : s < Real.pi / 2 := by
  rcases le_or_gt s 0 with hs0 | hs0
  · exact hs0.trans_lt (half_pos Real.pi_pos)
  · have hr0 := zero_lt_one.trans hr1; have hsub1 : 0 < r₀ - 1 := sub_pos.mpr hr1
    set C := Real.arctan (√(maxPowerSol α r₀ s ^ 2 - r₀ ^ 2) / r₀); refine (not_lt.mp fun hgt ↦
      ?_).trans_lt
      (Real.arctan_lt_pi_div_two (√(maxPowerSol α r₀ s ^ 2 - r₀ ^ 2) / r₀))
    set ε := min (s / 2) ((s - C) / 2); have hε : ε ∈ Ioo 0 s :=
      ⟨lt_min (half_pos hs0) (half_pos (sub_pos.mpr hgt)), (min_le_left _ _).trans_lt (half_lt_self
        hs0)⟩
    have hεD : ε ∈ maxPowerDomain α r₀ := (isPreconnected_maxPowerDomain α r₀).ordConnected.out
      (zero_mem_maxPowerDomain hr0 hr1.ne') hs ⟨hε.1.le, hε.2.le⟩
    have hr0_lt_a := maxPowerSol_gt_of_one_lt hα hr1 hεD hε.1.ne'
    have hab : maxPowerSol α r₀ ε ≤ maxPowerSol α r₀ s := (strictMonoOn_maxPowerSol_Ici_of_one_lt hα
      hr1 ⟨hεD, hε.1.le⟩ ⟨hs, hs0.le⟩ hε.2).le
    set a := maxPowerSol α r₀ ε; set b := maxPowerSol α r₀ s
    have hint_le : (∫ u in a..b, extIntegrand α r₀ u) ≤ (r₀ - 1) ^ (-α) * (r₀⁻¹ * C) := by
      refine (integral_extIntegrand_le (C := (r₀ - 1) ^ (-α)) hα hr1 hr0_lt_a hab
        (continuousOn_inv_mul_sqrt_sub_sq hr0 hr0_lt_a) fun u hu ↦ ?_).trans ?_
      · have hu1 : 1 < u := hr1.trans (hr0_lt_a.trans_le hu.1)
        have := Real.rpow_le_rpow hsub1.le (by linarith [hu.1] : r₀ - 1 ≤ u - 1)
          (by positivity : 0 ≤ 2 * α)
        have hsqrt_ge : (r₀ - 1) ^ α * √(u ^ 2 - r₀ ^ 2) ≤
            √(u ^ 2 * |u - 1| ^ (2 * α) - r₀ ^ 2 * |r₀ - 1| ^ (2 * α)) :=
          mul_sqrt_le_sqrt (c := u ^ 2 * |u - 1| ^ (2 * α) - r₀ ^ 2 * |r₀ - 1| ^ (2 * α))
            (Real.rpow_nonneg hsub1.le _) (by
              rw [rpow_two_mul hsub1.le, abs_of_pos (sub_pos.mpr hu1), abs_of_pos hsub1]
              nlinarith [Real.rpow_pos_of_pos hsub1 (2 * α), sq_pos_of_pos (zero_lt_one.trans hu1)])
        exact (one_div_mul_le_prod (zero_lt_one.trans hu1) (Real.rpow_pos_of_pos hsub1 _)
          (Real.sqrt_pos.mpr (by nlinarith [hr0_lt_a.trans_le hu.1])) hsqrt_ge).trans_eq
          (by rw [Real.rpow_neg hsub1.le]; ring)
      · rw [integral_one_div_mul_sqrt_sub_sq hr0 hr0_lt_a hab]
        have : 0 ≤ r₀⁻¹ * Real.arctan (√(a ^ 2 - r₀ ^ 2) / r₀) := mul_nonneg (inv_nonneg.mpr hr0.le)
          (Real.arctan_zero ▸ Real.arctan_mono (div_nonneg (Real.sqrt_nonneg _) hr0.le))
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hsub1.le _)
    have hsub_le : s - ε ≤ C := ((div_le_iff₀ (mul_pos hr0 (Real.rpow_pos_of_pos hsub1 _))).mp
      ((power_quadrature_exterior hα hr1 hεD hs hε.1 hε.2.le).le.trans hint_le)).trans_eq (by
        rw [show (r₀ - 1) ^ (-α) * (r₀⁻¹ * C) * (r₀ * (r₀ - 1) ^ α) =
          ((r₀ - 1) ^ (-α) * (r₀ - 1) ^ α) * (r₀⁻¹ * r₀) * C by ring,
          ← Real.rpow_add hsub1, neg_add_cancel, Real.rpow_zero, inv_mul_cancel₀ hr0.ne']; ring)
    linarith [min_le_right (s / 2) ((s - C) / 2)]
/-- **Finite blow-up domain in the exterior regime** (Theorems `\label{t2}`(3) and `\label{t3}`(2)):
`¬ IsGlobalPowerIVP α r₀` and `maxPowerDomain α r₀ = Ioo (-s₁) s₁` with `s₁ = maxPowerHalfSpan`. -/
theorem not_isGlobalPowerIVP_of_one_lt {α r₀ : ℝ} (hα : 0 < α) (hr1 : 1 < r₀) :
    ¬ IsGlobalPowerIVP α r₀ ∧ 0 < maxPowerHalfSpan α r₀ ∧
      maxPowerDomain α r₀ = Ioo (-maxPowerHalfSpan α r₀) (maxPowerHalfSpan α r₀) :=
  have hng : ¬ IsGlobalPowerIVP α r₀ := fun hg ↦ (mem_maxPowerDomain_lt_pi_div_two_of_one_lt hα hr1
    (by rw [maxPowerDomain_eq_univ hg]; exact mem_univ _)).false
  ⟨hng, (maxPowerHalfSpan_pos_of_not_isGlobalPowerIVP (zero_lt_one.trans hr1) hr1.ne' hng).1,
    maxPowerDomain_eq_Ioo hng⟩
/-- **Half-span bound $s_1 \le \pi / 2$** (Theorems `\label{t2}`(3) and `\label{t3}`(2)). -/
theorem maxPowerHalfSpan_le_pi_div_two_of_one_lt {α r₀ : ℝ} (hα : 0 < α) (hr1 : 1 < r₀) :
    maxPowerHalfSpan α r₀ ≤ Real.pi / 2 :=
  not_lt.mp fun hgt ↦ (mem_maxPowerDomain_lt_pi_div_two_of_one_lt hα hr1
    (by rw [(not_isGlobalPowerIVP_of_one_lt hα hr1).2.2]; exact ⟨by linarith [Real.pi_pos],
      hgt⟩)).false
/-- Specialization of `not_isGlobalPowerIVP_of_one_lt` to $\alpha = n \in \mathbb{N}_{>0}$. -/
theorem not_isGlobalPowerIVP_nat_of_one_lt {n : ℕ} (hn : 0 < n) {r₀ : ℝ} (hr1 : 1 < r₀) :
    ¬ IsGlobalPowerIVP (n : ℝ) r₀ ∧ 0 < maxPowerHalfSpan (n : ℝ) r₀ ∧ maxPowerDomain (n : ℝ) r₀ =
      Ioo (-maxPowerHalfSpan (n : ℝ) r₀) (maxPowerHalfSpan (n : ℝ) r₀) :=
  not_isGlobalPowerIVP_of_one_lt (Nat.cast_pos.mpr hn) hr1
/-- Specialization of `maxPowerHalfSpan_le_pi_div_two_of_one_lt` to $\alpha = n > 0$. -/
theorem maxPowerHalfSpan_nat_le_pi_div_two_of_one_lt {n : ℕ} (hn : 0 < n) {r₀ : ℝ} (hr1 : 1 < r₀) :
    maxPowerHalfSpan (n : ℝ) r₀ ≤ Real.pi / 2 :=
  maxPowerHalfSpan_le_pi_div_two_of_one_lt (Nat.cast_pos.mpr hn) hr1
/-- Specialization of `not_isGlobalPowerIVP_of_one_lt` to $\alpha = 1$ (Theorem `\label{t2}`(3)). -/
theorem not_isGlobalCatenaryIVP_of_one_lt {r₀ : ℝ} (hr1 : 1 < r₀) :
    ¬ IsGlobalCatenaryIVP r₀ ∧ 0 < maxCatenaryHalfSpan r₀ ∧
      maxCatenaryDomain r₀ = Ioo (-maxCatenaryHalfSpan r₀) (maxCatenaryHalfSpan r₀) := by
  simpa [isGlobalCatenaryIVP_iff, maxCatenaryHalfSpan_eq, maxCatenaryDomain_eq] using
    not_isGlobalPowerIVP_of_one_lt zero_lt_one hr1
/-- Specialization of `maxPowerHalfSpan_le_pi_div_two_of_one_lt` to $\alpha = 1$. -/
theorem maxCatenaryHalfSpan_le_pi_div_two_of_one_lt {r₀ : ℝ} (hr1 : 1 < r₀) :
    maxCatenaryHalfSpan r₀ ≤ Real.pi / 2 :=
  (maxCatenaryHalfSpan_eq r₀).symm ▸ maxPowerHalfSpan_le_pi_div_two_of_one_lt zero_lt_one hr1
/-! ### 2. Exterior Radial Graph and Asymptotic Blow-Up Toward Rays -/
/-- **Radial graph over a sub-arc of $\mathbb{S}^1_+$** (Theorems `\label{t2}`(3), `\label{t3}`(2)):
`polarCoords 1 s ∈ unitCircleRight` and `nonparamCurve (maxPowerSol α r₀)` is injective. -/
theorem nonparamCurve_mem_unitCircleRight_of_one_lt {α r₀ : ℝ} (hα : 0 < α) (hr1 : 1 < r₀) :
    (∀ s ∈ maxPowerDomain α r₀,
      s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ polarCoords 1 s ∈ unitCircleRight) ∧
      InjOn (nonparamCurve (maxPowerSol α r₀)) (maxPowerDomain α r₀) := by
  obtain ⟨_, _, hdom⟩ := not_isGlobalPowerIVP_of_one_lt hα hr1
  have hs1_le := maxPowerHalfSpan_le_pi_div_two_of_one_lt hα hr1
  refine ⟨fun s hs ↦ ?_, fun s₁ hs₁ s₂ hs₂ heq ↦ ?_⟩
  · rw [hdom, mem_Ioo] at hs
    exact ⟨⟨by linarith, by linarith⟩, polarCoords_mem_unitCircleRight ⟨by linarith, by linarith⟩⟩
  · rw [nonparamCurve_apply, nonparamCurve_apply, polarCoords_eq_iff
      (zero_lt_one.trans (one_lt_maxPowerSol hr1 hs₁))
      (zero_lt_one.trans (one_lt_maxPowerSol hr1 hs₂))] at heq
    obtain ⟨_, k, hk⟩ := heq; rw [hdom, mem_Ioo] at hs₁ hs₂
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · have : (k : ℝ) ≤ -1 := (by exact_mod_cast Int.le_sub_one_of_lt hk0); nlinarith [Real.pi_pos]
    · simp at hk; linarith
    · have : (1 : ℝ) ≤ k := (by exact_mod_cast hk0); nlinarith [Real.pi_pos]
/-- **Radial blow-up at the right endpoint** (Theorems `\label{t2}`(3) and `\label{t3}`(2)). -/
theorem tendsto_maxPowerSol_atTop_nhdsLT_of_one_lt {α r₀ : ℝ} (hα : 0 < α) (hr1 : 1 < r₀) :
    Tendsto (maxPowerSol α r₀) (𝓝[<] (maxPowerHalfSpan α r₀)) atTop := by
  have hr0 := zero_lt_one.trans hr1; obtain ⟨hng, hT_pos, hdom⟩ := not_isGlobalPowerIVP_of_one_lt hα
    hr1
  set s₁ := maxPowerHalfSpan α r₀; let r := maxPowerSol α r₀; rw [Filter.tendsto_atTop]; intro M
  have hex : ∃ t ∈ Ioo 0 s₁, M < r t := by
    by_contra hnot; push Not at hnot
    set B := max M (r₀ + 1); have hsub1 : 0 < r₀ - 1 := sub_pos.mpr hr1
    set k₀ := r₀ * (r₀ - 1) ^ α; have hk₀ : 0 < k₀ := (by positivity)
    set M' := B ^ 2 * (B - 1) ^ α / k₀
    obtain ⟨_, _, hexit⟩ := eventually_not_mem_compact_maxPowerSol hr0 hr1.ne' hng
    have hmem : ∀ᶠ s in 𝓝[<] s₁, (r s, deriv r s) ∈ Icc r₀ B ×ˢ Icc (-M') M' := by
      filter_upwards [Ioo_mem_nhdsLT hT_pos] with s hs
      have hsD : s ∈ maxPowerDomain α r₀ := by rw [hdom]; exact ⟨by linarith [hs.1], hs.2⟩
      have hrs_ge : r₀ ≤ r s := (maxPowerSol_gt_of_one_lt hα hr1 hsD hs.1.ne').le
      have hrs_le : r s ≤ B := (hnot s hs).trans (le_max_left _ _)
      have hfi := power_first_integral (isOpen_maxPowerDomain α r₀)
        (isPreconnected_maxPowerDomain α r₀) (isPowerCatenaryIVP_maxPowerSol hr0 hr1.ne') hsD
      rw [abs_of_pos hsub1, abs_of_pos (sub_pos.mpr (hr1.trans_le hrs_ge))] at hfi
      have h2 : r s ^ 4 * (r s - 1) ^ (2 * α) ≤ (M' * k₀) ^ 2 := by
        have hsub_nn : 0 ≤ r s - 1 := sub_nonneg.mpr (hr1.trans_le hrs_ge).le
        refine (mul_le_mul (pow_le_pow_left₀ (hr0.trans_le hrs_ge).le hrs_le 4)
          (Real.rpow_le_rpow (y := B - 1) hsub_nn (by linarith [hrs_le])
            (mul_nonneg zero_le_two hα.le))
          (Real.rpow_nonneg hsub_nn _) (by positivity)).trans_eq ?_
        dsimp [M']; rw [div_mul_cancel₀ _ hk₀.ne', mul_pow, ← pow_mul,
          rpow_two_mul (by linarith [le_max_right M (r₀ + 1)] : 0 ≤ B - 1)]
      have hM'_nn : 0 ≤ M' := div_nonneg (mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (by linarith [le_max_right M (r₀ + 1)]) _)) hk₀.le
      have h5 : deriv r s ≤ M' := (mul_le_mul_iff_of_pos_right hk₀).mp
        ((sq_le_sq₀ (mul_nonneg (deriv_maxPowerSol_pos_of_one_lt hα hr1 hsD hs.1).le hk₀.le)
          (mul_nonneg hM'_nn hk₀.le)).mp (by
            dsimp [M', k₀] at h2 ⊢; rw [div_mul_cancel₀ _ hk₀.ne'] at h2 ⊢
            rw [mul_pow, mul_pow, rpow_two_mul hsub1.le]
            have hfi' : deriv r s ^ 2 * (r₀ ^ 2 * (r₀ - 1) ^ (2 * α)) =
                r s ^ 4 * (r s - 1) ^ (2 * α) - r s ^ 2 * (r₀ ^ 2 * (r₀ - 1) ^ (2 * α)) := by
              rw [hfi]; ring
            dsimp only [r] at h2 hfi' ⊢
            have : 0 ≤ maxPowerSol α r₀ s ^ 2 * (r₀ ^ 2 * (r₀ - 1) ^ (2 * α)) := (by positivity)
            linarith))
      exact ⟨⟨hrs_ge, hrs_le⟩,
        ⟨by linarith [(deriv_maxPowerSol_pos_of_one_lt hα hr1 hsD hs.1).le], h5⟩⟩
    exact (nhdsLT_neBot_of_exists_lt ⟨0, hT_pos⟩).ne (Filter.empty_mem_iff_bot.mp
      ((hexit (Icc r₀ B ×ˢ Icc (-M') M') (isCompact_Icc.prod isCompact_Icc) fun _ ⟨hu, _⟩ ↦
        mem_phaseDomain_iff.mpr ⟨hr0.trans_le hu.1, (hr1.trans_le hu.1).ne'⟩).and
          hmem |>.mono fun _ ⟨h1, h2⟩ ↦ h1 h2))
  obtain ⟨t, ht, hMt⟩ := hex; filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
  exact hMt.le.trans (strictMonoOn_maxPowerSol_Ici_of_one_lt hα hr1
    ⟨by rw [hdom]; exact ⟨by linarith [ht.1], ht.2⟩, ht.1.le⟩
    ⟨by rw [hdom]; exact ⟨by linarith [ht.1, hs.1], hs.2⟩, (ht.1.trans hs.1).le⟩ hs.1).le
/-- **Radial blow-up at the left endpoint**: $\lim_{s \to (-s_1)^+} r(s) = +\infty$. -/
theorem tendsto_maxPowerSol_atTop_nhdsGT_of_one_lt {α r₀ : ℝ} (hα : 0 < α) (hr1 : 1 < r₀) :
    Tendsto (maxPowerSol α r₀) (𝓝[>] (-maxPowerHalfSpan α r₀)) atTop := by
  simpa [Function.comp_def, maxPowerSol_neg, neg_neg] using
    (tendsto_maxPowerSol_atTop_nhdsLT_of_one_lt hα hr1).comp
      ((tendsto_neg_nhdsGT (a := -maxPowerHalfSpan α r₀)).trans_eq (by simp [neg_neg]))
/-- **Slope blow-up at the right endpoint** (Theorems `\label{t2}`(3) and `\label{t3}`(2)). -/
theorem tendsto_deriv_maxPowerSol_atTop_nhdsLT_of_one_lt {α r₀ : ℝ} (hα : 0 < α) (hr1 : 1 < r₀) :
    Tendsto (deriv (maxPowerSol α r₀)) (𝓝[<] (maxPowerHalfSpan α r₀)) atTop := by
  have hr0 := zero_lt_one.trans hr1; obtain ⟨_, hT_pos, hdom⟩ := not_isGlobalPowerIVP_of_one_lt hα
    hr1
  have hsub1 : 0 < r₀ - 1 := sub_pos.mpr hr1; let r := maxPowerSol α r₀
  set k₀ := r₀ * (r₀ - 1) ^ α; have hk₀ : 0 < k₀ := (by positivity)
  have hk₀_sq : k₀ ^ 2 = r₀ ^ 2 * (r₀ - 1) ^ (2 * α) := by dsimp [k₀]; rw [mul_pow, rpow_two_mul
    hsub1.le]
  rw [Filter.tendsto_atTop]; intro M; set R := max 2 (max (2 * r₀) M)
  filter_upwards [(Filter.tendsto_atTop.mp (tendsto_maxPowerSol_atTop_nhdsLT_of_one_lt hα hr1)) R,
    Ioo_mem_nhdsLT hT_pos] with s hrs hs
  have hsD : s ∈ maxPowerDomain α r₀ := by rw [hdom]; exact ⟨by linarith [hs.1], hs.2⟩
  have hfi := power_first_integral (isOpen_maxPowerDomain α r₀)
    (isPreconnected_maxPowerDomain α r₀) (isPowerCatenaryIVP_maxPowerSol hr0 hr1.ne') hsD
  have hrs1 : 1 < r s := (by linarith [le_max_left 2 (max (2 * r₀) M)] : 1 < R).trans_le hrs
  rw [abs_of_pos hsub1, abs_of_pos (sub_pos.mpr hrs1)] at hfi
  have h2r0 : 2 * r₀ ≤ r s := ((le_max_left _ _).trans (le_max_right _ _)).trans hrs
  have h4k0 : 4 * k₀ ^ 2 ≤ r s ^ 2 * (r s - 1) ^ (2 * α) := by
    rw [hk₀_sq, ← mul_assoc]; exact mul_le_mul (by nlinarith)
      (Real.rpow_le_rpow hsub1.le (by linarith) (by positivity))
      (Real.rpow_nonneg hsub1.le _) (by positivity)
  have hsq_le : (r s * k₀) ^ 2 ≤ (deriv r s * k₀) ^ 2 := by
    rw [mul_pow (r s) k₀, mul_pow (deriv r s) k₀, hk₀_sq, hfi]
    exact mul_le_mul_of_nonneg_left (by rw [← hk₀_sq]; nlinarith [sq_nonneg k₀]) (sq_nonneg _)
  exact ((le_max_right _ _).trans (le_max_right _ _)).trans (hrs.trans (le_of_mul_le_mul_right
    ((sq_le_sq₀ (by positivity) (mul_nonneg (deriv_maxPowerSol_pos_of_one_lt hα hr1 hsD hs.1).le
      hk₀.le)).mp hsq_le) hk₀))
/-- **Slope blow-down at the left endpoint**: $\lim_{s \to (-s_1)^+} r'(s) = -\infty$. -/
theorem tendsto_deriv_maxPowerSol_atBot_nhdsGT_of_one_lt {α r₀ : ℝ} (hα : 0 < α) (hr1 : 1 < r₀) :
    Tendsto (deriv (maxPowerSol α r₀)) (𝓝[>] (-maxPowerHalfSpan α r₀)) atBot := by
  have hr0 := zero_lt_one.trans hr1; obtain ⟨_, hT_pos, hdom⟩ := not_isGlobalPowerIVP_of_one_lt hα
    hr1
  set s₁ := maxPowerHalfSpan α r₀; refine ((tendsto_neg_atTop_atBot.comp
    (tendsto_deriv_maxPowerSol_atTop_nhdsLT_of_one_lt hα hr1)).comp
    (by simpa [neg_neg] using tendsto_neg_nhdsGT (a := -s₁) :
      Tendsto Neg.neg (𝓝[>] (-s₁)) (𝓝[<] s₁))).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (neg_lt_zero.mpr hT_pos)] with s hs
  have hnsD : -s ∈ maxPowerDomain α r₀ := by
    rw [hdom]; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hchain : HasDerivAt (fun t ↦ maxPowerSol α r₀ (-t)) (-deriv (maxPowerSol α r₀) (-s)) s :=
    ((((contDiffOn_maxPowerSol hr0 hr1.ne').differentiableOn two_ne_zero (-s) hnsD).differentiableAt
      ((isOpen_maxPowerDomain α r₀).mem_nhds hnsD)).hasDerivAt.comp s
        (hasDerivAt_id s).neg).congr_deriv (by ring)
  rw [show (fun t ↦ maxPowerSol α r₀ (-t)) = maxPowerSol α r₀ from funext (maxPowerSol_neg α r₀)]
    at hchain; dsimp [Function.comp_def]; linarith [hchain.deriv]
/-- **Asymptotic convergence to the bounding ray $\theta = s_1$** as $s \to s_1^-$
(Theorems `\label{t2}`(3) and `\label{t3}`(2)). -/
theorem tendsto_infDist_nonparamCurve_rayFromOrigin_of_one_lt
    {α r₀ : ℝ} (hα : 0 < α) (hr1 : 1 < r₀) :
    Tendsto (fun s ↦ Metric.infDist (nonparamCurve (maxPowerSol α r₀) s)
      (rayFromOrigin (maxPowerHalfSpan α r₀))) (𝓝[<] (maxPowerHalfSpan α r₀)) (𝓝 0) := by
  have hr0 := zero_lt_one.trans hr1
  obtain ⟨_, hT_pos, hdom⟩ := not_isGlobalPowerIVP_of_one_lt hα hr1
  have hs1_le := maxPowerHalfSpan_le_pi_div_two_of_one_lt hα hr1
  set s₁ := maxPowerHalfSpan α r₀; have hsub1 : 0 < r₀ - 1 := sub_pos.mpr hr1
  let r := maxPowerSol α r₀; set C := 2 * r₀ * (r₀ - 1) ^ α
  have hr_tend := tendsto_maxPowerSol_atTop_nhdsLT_of_one_lt hα hr1
  have hbound : ∀ᶠ s in 𝓝[<] s₁, 0 ≤ Metric.infDist (nonparamCurve r s) (rayFromOrigin s₁) ∧
        Metric.infDist (nonparamCurve r s) (rayFromOrigin s₁) ≤ C / (r s - 1) ^ α := by
    filter_upwards [(Filter.tendsto_atTop.mp hr_tend) (2 * r₀), Ioo_mem_nhdsLT hT_pos] with s hrs hs
    have hsD : s ∈ maxPowerDomain α r₀ := by rw [hdom]; exact ⟨by linarith [hs.1], hs.2⟩
    have hrs1 : 1 < r s := one_lt_maxPowerSol hr1 hsD; have hrs_pos : 0 ≤ r s := (zero_lt_one.trans
      hrs1).le
    rw [nonparamCurve_apply, infDist_polarCoords_rayFromOrigin hrs_pos
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1, hs1_le], by linarith [hs.2, hs1_le]⟩)]
    refine ⟨mul_nonneg hrs_pos (abs_nonneg _), ?_⟩
    set B := C / ((r s - 1) ^ α * r s); have hs1_sub_le : s₁ - s ≤ B := not_lt.mp fun hgt ↦ by
      set t := max ((s + s₁) / 2) (s₁ - (s₁ - s - B) / 2)
      have ht : t ∈ Ioo s s₁ := ⟨lt_of_lt_of_le (by linarith [hs.2]) (le_max_left _ _),
        max_lt (by linarith [hs.2]) (by linarith)⟩
      have htD : t ∈ maxPowerDomain α r₀ := by rw [hdom]; exact ⟨by linarith [hs.1, ht.1], ht.2⟩
      set a := r s; set b := r t; have ha1 : 0 < a - 1 := sub_pos.mpr hrs1
      have hab : a ≤ b := (strictMonoOn_maxPowerSol_Ici_of_one_lt hα hr1
        ⟨hsD, hs.1.le⟩ ⟨htD, (hs.1.trans ht.1).le⟩ ht.1).le
      have hint_le : (∫ u in a..b, extIntegrand α r₀ u) ≤ 2 * (a - 1) ^ (-α) * a⁻¹ :=
        (integral_extIntegrand_le (C := 2 * (a - 1) ^ (-α)) hα hr1 (by linarith) hab
          (continuousOn_inv_sq (zero_lt_one.trans hrs1)) fun u hu ↦ by
            have hu1 : 1 < u := hrs1.trans_le hu.1
            have := Real.rpow_le_rpow ha1.le (by linarith [hu.1] : a - 1 ≤ u - 1) (by positivity : 0
              ≤ 2 * α)
            have := Real.rpow_le_rpow hsub1.le (by linarith [hrs, hu.1] : r₀ - 1 ≤ u - 1) (by
              positivity : 0 ≤ 2 * α)
            have hs_ge : (1 / 2 : ℝ) * (a - 1) ^ α * u ≤
                √(u ^ 2 * |u - 1| ^ (2 * α) - r₀ ^ 2 * |r₀ - 1| ^ (2 * α)) :=
              Real.le_sqrt_of_sq_le (by
                rw [mul_pow, mul_pow, rpow_two_mul ha1.le, abs_of_pos (sub_pos.mpr hu1), abs_of_pos
                  hsub1]
                have h2r : 2 * r₀ ≤ u := hrs.trans hu.1; have : 4 * r₀ ^ 2 ≤ u ^ 2 := (by nlinarith)
                nlinarith [sq_nonneg u, Real.rpow_nonneg ha1.le (2 * α), Real.rpow_nonneg hsub1.le
                  (2 * α)])
            refine (one_div_mul_le_prod (zero_lt_one.trans hu1) (by positivity)
              (zero_lt_one.trans hu1) hs_ge).trans_eq ?_
            rw [Real.rpow_neg ha1.le]; field_simp [(Real.rpow_pos_of_pos ha1 α).ne',
              (zero_lt_one.trans hu1).ne']).trans (by
          rw [integral_one_div_sq (zero_lt_one.trans hrs1) hab]; exact mul_le_mul_of_nonneg_left
            (by linarith [inv_pos.mpr ((zero_lt_one.trans hrs1).trans_le hab)]) (by positivity))
      have hgap : t - s ≤ B := ((div_le_iff₀ (mul_pos hr0 (Real.rpow_pos_of_pos hsub1 _))).mp
        ((power_quadrature_exterior hα hr1 hsD htD hs.1 ht.1.le).le.trans hint_le)).trans_eq (by
          dsimp [B, C, a]; rw [Real.rpow_neg (sub_pos.mpr hrs1).le]; dsimp only [a]
          field_simp [(Real.rpow_pos_of_pos (sub_pos.mpr hrs1) α).ne', (zero_lt_one.trans
            hrs1).ne'])
      linarith [le_max_right ((s + s₁) / 2) (s₁ - (s₁ - s - B) / 2)]
    have hsin_le : |Real.sin (s - s₁)| ≤ s₁ - s := by
      have := Real.abs_sin_le_abs (x := s - s₁); rwa [abs_of_neg (sub_neg.mpr hs.2), neg_sub] at
        this
    refine (mul_le_mul_of_nonneg_left (hsin_le.trans hs1_sub_le) hrs_pos).trans_eq ?_
    dsimp [B]; field_simp [(zero_lt_one.trans hrs1).ne', (Real.rpow_pos_of_pos (sub_pos.mpr hrs1)
      α).ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop hα).comp (tendsto_atTop_add_const_right _ (-1) hr_tend)))
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
/-- **Asymptotic convergence to the bounding ray $\theta = -s_1$** as $s \to (-s_1)^+$. -/
theorem tendsto_infDist_nonparamCurve_rayFromOrigin_nhdsGT_of_one_lt
    {α r₀ : ℝ} (hα : 0 < α) (hr1 : 1 < r₀) :
    Tendsto (fun s ↦ Metric.infDist (nonparamCurve (maxPowerSol α r₀) s)
      (rayFromOrigin (-maxPowerHalfSpan α r₀))) (𝓝[>] (-maxPowerHalfSpan α r₀)) (𝓝 0) := by
  obtain ⟨_, hT_pos, hdom⟩ := not_isGlobalPowerIVP_of_one_lt hα hr1
  have hs1_le := maxPowerHalfSpan_le_pi_div_two_of_one_lt hα hr1; set s₁ := maxPowerHalfSpan α r₀
  refine ((tendsto_infDist_nonparamCurve_rayFromOrigin_of_one_lt hα hr1).comp
    (by simpa [neg_neg] using tendsto_neg_nhdsGT (a := -s₁) :
      Tendsto Neg.neg (𝓝[>] (-s₁)) (𝓝[<] s₁))).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (neg_lt_zero.mpr hT_pos)] with s hs
  have hsD : s ∈ maxPowerDomain α r₀ := by rw [hdom]; exact ⟨hs.1, by linarith [hs.2]⟩
  have hrs_pos : 0 ≤ maxPowerSol α r₀ s := (zero_lt_one.trans (one_lt_maxPowerSol hr1 hsD)).le
  have hc1 : 0 ≤ Real.cos (-s - s₁) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [hs.1, hs.2, hs1_le], by linarith [hs.1, hs.2, hs1_le]⟩
  have hc2 : 0 ≤ Real.cos (s - -s₁) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [hs.1, hs.2, hs1_le], by linarith [hs.1, hs.2, hs1_le]⟩
  dsimp [Function.comp_def]; rw [nonparamCurve_apply, nonparamCurve_apply, maxPowerSol_neg,
    infDist_polarCoords_rayFromOrigin hrs_pos hc1, infDist_polarCoords_rayFromOrigin hrs_pos hc2]
  congr 1; rw [show -s - s₁ = -(s - (-s₁)) by ring, Real.sin_neg, abs_neg]
/-- Specialization of `tendsto_maxPowerSol_atTop_nhdsLT_of_one_lt` to $\alpha = 1$. -/
theorem tendsto_maxCatenarySol_atTop_nhdsLT_of_one_lt {r₀ : ℝ} (hr1 : 1 < r₀) :
    Tendsto (maxCatenarySol r₀) (𝓝[<] (maxCatenaryHalfSpan r₀)) atTop := by
  simpa [maxCatenarySol_eq, maxCatenaryHalfSpan_eq] using tendsto_maxPowerSol_atTop_nhdsLT_of_one_lt
    zero_lt_one hr1
/-- Specialization of `tendsto_deriv_maxPowerSol_atTop_nhdsLT_of_one_lt` to $\alpha = 1$. -/
theorem tendsto_deriv_maxCatenarySol_atTop_nhdsLT_of_one_lt {r₀ : ℝ} (hr1 : 1 < r₀) :
    Tendsto (deriv (maxCatenarySol r₀)) (𝓝[<] (maxCatenaryHalfSpan r₀)) atTop := by
  simpa [maxCatenarySol_eq, maxCatenaryHalfSpan_eq] using
    tendsto_deriv_maxPowerSol_atTop_nhdsLT_of_one_lt zero_lt_one hr1
/-- Specialization of `tendsto_infDist_nonparamCurve_rayFromOrigin_of_one_lt` to $\alpha = 1$. -/
theorem tendsto_infDist_nonparamCurve_maxCatenarySol_rayFromOrigin_of_one_lt
    {r₀ : ℝ} (hr1 : 1 < r₀) :
    Tendsto (fun s ↦ Metric.infDist (nonparamCurve (maxCatenarySol r₀) s)
      (rayFromOrigin (maxCatenaryHalfSpan r₀))) (𝓝[<] (maxCatenaryHalfSpan r₀)) (𝓝 0) := by
  simpa [maxCatenarySol_eq, maxCatenaryHalfSpan_eq] using
    tendsto_infDist_nonparamCurve_rayFromOrigin_of_one_lt zero_lt_one hr1
/-! ### 3. Interior Regime ($\alpha > 0$, $0 < r_0 < 1$): Global Existence and Conjugate Radius -/
/-- **Global existence in $(0, 1)$** (Theorems `\label{t1}`(1) and `\label{t3}`(1)). -/
theorem isGlobalPowerIVP_of_mem_Ioo_zero_one {α r₀} (hα : 0 < α) (hr0 : 0 < r₀) (hr1 : r₀ < 1) :
    IsGlobalPowerIVP α r₀ ∧ maxPowerDomain α r₀ = Set.univ := by
  have hsub0 : 0 < 1 - r₀ := sub_pos.mpr hr1
  set k₀ : ℝ := r₀ * (1 - r₀) ^ α; have hk₀ : 0 < k₀ := (by positivity)
  refine isGlobalPowerIVP_of_compact_bounds (a := k₀) (b := 1 - k₀ ^ α⁻¹) (M := k₀⁻¹) hr0 hr1.ne hk₀
    (fun h ↦ (by linarith [Real.rpow_pos_of_pos hk₀ α⁻¹] : 1 - k₀ ^ α⁻¹ < 1).not_ge h.2)
    fun I r hI_open hI_conn hivp s hs ↦ ?_
  obtain ⟨h0I, hode, hr0_eq, _, hdom⟩ := isPowerCatenaryIVP_iff.mp hivp
  rw [isPowerCatenaryODE_iff] at hode; have hrs_pos := (hdom s hs).1; have hrs_lt1 : r s < 1 := by
    by_contra hge; push Not at hge; have hgt : 1 < r s := lt_of_le_of_ne hge (hdom s hs).2.symm
    obtain ⟨t, ht_u, ht1⟩ := intermediate_value_uIcc
      (hode.1.continuousOn.mono (hI_conn.ordConnected.uIcc_subset h0I hs))
      (by rw [hr0_eq, uIcc_of_le (hr1.le.trans hgt.le)]; exact ⟨hr1.le, hgt.le⟩)
    exact (hdom t (hI_conn.ordConnected.uIcc_subset h0I hs ht_u)).2 ht1
  have hsub_s : 0 < 1 - r s := sub_pos.mpr hrs_lt1
  have hfi := power_first_integral hI_open hI_conn hivp hs
  rw [abs_of_neg (sub_neg.mpr hr1), neg_sub, abs_of_neg (sub_neg.mpr hrs_lt1), neg_sub] at hfi
  have hk₀_sq : k₀ ^ 2 = r₀ ^ 2 * (1 - r₀) ^ (2 * α) := by dsimp [k₀]; rw [mul_pow, rpow_two_mul
    hsub0.le]
  have hprod_ge : k₀ ≤ r s * (1 - r s) ^ α := (sq_le_sq₀ hk₀.le (by positivity)).mp (by
    rw [hk₀_sq, mul_pow, rpow_two_mul hsub_s.le]
    nlinarith [sq_nonneg (deriv r s), sq_pos_of_pos hrs_pos, Real.rpow_pos_of_pos hsub0 (2 * α)])
  refine ⟨⟨hprod_ge.trans (mul_le_of_le_one_right hrs_pos.le
      (Real.rpow_le_one hsub_s.le (by linarith) hα.le)), ?_⟩, ?_⟩
  · have h2 := Real.rpow_le_rpow hk₀.le
      (hprod_ge.trans (mul_le_of_le_one_left (Real.rpow_nonneg hsub_s.le _) hrs_lt1.le))
      (inv_nonneg.mpr hα.le)
    rw [← Real.rpow_mul hsub_s.le, mul_inv_cancel₀ hα.ne', Real.rpow_one] at h2; linarith
  · have h1 : deriv r s ^ 2 * k₀ ^ 2 ≤ r s ^ 4 * (1 - r s) ^ (2 * α) := by
      rw [hk₀_sq]; nlinarith [sq_nonneg (r s), Real.rpow_nonneg hsub0.le (2 * α)]
    have h2 : r s ^ 4 * (1 - r s) ^ (2 * α) ≤ 1 := by
      have hp1 : r s ^ 4 ≤ 1 := pow_le_one₀ hrs_pos.le hrs_lt1.le
      have hp2 : (1 - r s) ^ (2 * α) ≤ 1 := Real.rpow_le_one hsub_s.le (by linarith) (by positivity)
      nlinarith [pow_nonneg hrs_pos.le 4, Real.rpow_nonneg hsub_s.le (2 * α)]
    rw [inv_eq_one_div]; exact (le_div_iff₀ hk₀).mpr
      ((sq_le_sq₀ (by positivity) zero_le_one).mp (by rw [mul_pow, sq_abs]; linarith))
/-- Specialization of `isGlobalPowerIVP_of_mem_Ioo_zero_one` to $\alpha = 1$. -/
theorem isGlobalCatenaryIVP_of_mem_Ioo_zero_one {r₀ : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ < 1) :
    IsGlobalCatenaryIVP r₀ ∧ maxCatenaryDomain r₀ = Set.univ := by
  simpa [isGlobalCatenaryIVP_iff, maxCatenaryDomain_eq] using
    isGlobalPowerIVP_of_mem_Ioo_zero_one zero_lt_one hr0 hr1
private lemma hasDerivAt_interiorWeight {α u : ℝ} (hu1 : u < 1) :
    HasDerivAt (fun w : ℝ ↦ w * (1 - w) ^ α) ((1 - u) ^ (α - 1) * (1 - (1 + α) * u)) u := by
  have hsub : 0 < 1 - u := sub_pos.mpr hu1; refine ((hasDerivAt_id u).mul
    ((((hasDerivAt_id u).const_sub (1 : ℝ)).rpow_const
      (Or.inl hsub.ne')).congr_deriv (by dsimp))).congr_deriv ?_
  have hsplit : (1 - u) ^ α = (1 - u) ^ (α - 1) * (1 - u) := by
    conv_lhs => rw [show α = (α - 1) + 1 by ring]; rw [Real.rpow_add hsub, Real.rpow_one]
  simp only [id_eq]; rw [hsplit]; ring
private lemma continuousOn_interiorWeight {α : ℝ} (hα : 0 < α) (s : Set ℝ) :
    ContinuousOn (fun u : ℝ ↦ u * (1 - u) ^ α) s := fun _ _ ↦ (continuousAt_id.mul
    ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hα.le))).continuousWithinAt
private lemma strictMonoOn_interiorWeight {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (fun u : ℝ ↦ u * (1 - u) ^ α) (Icc 0 (1 / (1 + α))) := by
  have h1α : 0 < 1 + α := (by linarith)
  refine strictMonoOn_Icc_of_deriv_pos (continuousOn_interiorWeight hα _) fun u hu ↦ ?_
  have hu1 : u < 1 := hu.2.trans ((div_lt_one h1α).mpr (by linarith))
  rw [(hasDerivAt_interiorWeight hu1).deriv]
  exact mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hu1) _)
    (by linarith [(lt_div_iff₀' h1α).mp hu.2])
private lemma strictAntiOn_interiorWeight {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (fun u : ℝ ↦ u * (1 - u) ^ α) (Icc (1 / (1 + α)) 1) := by
  have h1α : 0 < 1 + α := (by linarith); refine strictAntiOn_of_deriv_neg
    (convex_Icc (1 / (1 + α)) 1) (continuousOn_interiorWeight hα _) fun u hu ↦ ?_
  rw [interior_Icc] at hu; rw [(hasDerivAt_interiorWeight hu.2).deriv]; exact mul_neg_of_pos_of_neg
    (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _) (by linarith [(div_lt_iff₀' h1α).mp hu.1])
/-- **Existence and uniqueness of conjugate radius** (Theorems `\label{t1}`(2), `\label{t3}`(1)). -/
theorem exists_unique_conjugateRadius {α r₀ : ℝ} (hα : 0 < α) (hr0 : 0 < r₀) (hr1 : r₀ < 1)
    (hne : r₀ ≠ 1 / (1 + α)) :
    ∃! r₁ : ℝ, r₁ ∈ Ioo 0 1 ∧ r₁ ≠ 1 / (1 + α) ∧ (r₀ - 1 / (1 + α)) * (r₁ - 1 / (1 + α)) < 0 ∧
      r₁ ^ 2 * |r₁ - 1| ^ (2 * α) = r₀ ^ 2 * |r₀ - 1| ^ (2 * α) := by
  set u₀ := 1 / (1 + α); have h1α : 0 < 1 + α := (by linarith)
  have hu₀_pos : 0 < u₀ := one_div_pos.mpr h1α; have hu₀_lt1 : u₀ < 1 := (div_lt_one h1α).mpr (by
    linarith)
  let φ : ℝ → ℝ := fun u ↦ u * (1 - u) ^ α; have hφ_pos : ∀ u ∈ Ioo 0 1, 0 < φ u :=
    fun _ hu ↦ mul_pos hu.1 (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _)
  have hφ_eq_of : ∀ {x y : ℝ}, x ∈ Ioo 0 1 → y ∈ Ioo 0 1 →
      x ^ 2 * |x - 1| ^ (2 * α) = y ^ 2 * |y - 1| ^ (2 * α) → φ x = φ y := fun hx hy h ↦
    (sq_eq_sq₀ (hφ_pos _ hx).le (hφ_pos _ hy).le).mp
      (by rw [← interiorWeight_sq hx, ← interiorWeight_sq hy, h])
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hφ_lt := strictMonoOn_interiorWeight hα ⟨hr0.le, hlt.le⟩ ⟨hu₀_pos.le, le_rfl⟩ hlt
    obtain ⟨r₁, hr₁_m, hφ_eq⟩ := intermediate_value_Icc' hu₀_lt1.le (continuousOn_interiorWeight hα
      _)
      ⟨by simp only [sub_self, Real.zero_rpow hα.ne', mul_zero]; exact (hφ_pos r₀ ⟨hr0, hr1⟩).le,
        hφ_lt.le⟩
    have hr₁_gt : u₀ < r₁ := lt_of_le_of_ne hr₁_m.1 fun h ↦ by subst h; exact hφ_lt.ne hφ_eq.symm
    have hr₁_lt1 : r₁ < 1 := lt_of_le_of_ne hr₁_m.2 fun h ↦ by
      subst h; simp only [sub_self, Real.zero_rpow hα.ne', mul_zero] at hφ_eq
      rcases mul_eq_zero.mp hφ_eq.symm with h0 | h1
      · linarith
      · exact (Real.rpow_pos_of_pos (sub_pos.mpr hr1) α).ne' h1
    refine ⟨r₁, ⟨⟨hu₀_pos.trans hr₁_gt, hr₁_lt1⟩, hr₁_gt.ne',
      mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr hr₁_gt),
      by rw [interiorWeight_sq ⟨hu₀_pos.trans hr₁_gt, hr₁_lt1⟩, interiorWeight_sq ⟨hr0, hr1⟩]
         exact congrArg (· ^ 2) hφ_eq⟩, fun y ⟨hy_ioo, _, hy_opp, hy_eq⟩ ↦ ?_⟩
    have hy_gt : u₀ < y := not_le.mp fun hle ↦
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le) (sub_nonpos.mpr hle)).not_gt hy_opp
    exact (strictAntiOn_interiorWeight hα).injOn ⟨hy_gt.le, hy_ioo.2.le⟩ ⟨hr₁_gt.le, hr₁_lt1.le⟩
      ((hφ_eq_of hy_ioo ⟨hr0, hr1⟩ hy_eq).trans hφ_eq.symm)
  · have hφ_lt := strictAntiOn_interiorWeight hα ⟨le_rfl, hu₀_lt1.le⟩ ⟨hgt.le, hr1.le⟩ hgt
    obtain ⟨r₁, hr₁_m, hφ_eq⟩ := intermediate_value_Icc hu₀_pos.le
      (continuousOn_interiorWeight hα _) ⟨by linarith [hφ_pos r₀ ⟨hr0, hr1⟩], hφ_lt.le⟩
    have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁_m.1 fun h ↦ by
      subst h; simp only [zero_mul] at hφ_eq
      rcases mul_eq_zero.mp hφ_eq.symm with h0 | h1
      · linarith
      · exact (Real.rpow_pos_of_pos (sub_pos.mpr hr1) α).ne' h1
    have hr₁_lt : r₁ < u₀ := lt_of_le_of_ne hr₁_m.2 fun h ↦ by subst h; exact hφ_lt.ne hφ_eq.symm
    refine ⟨r₁, ⟨⟨hr₁_pos, hr₁_lt.trans hu₀_lt1⟩, hr₁_lt.ne,
      mul_neg_of_pos_of_neg (sub_pos.mpr hgt) (sub_neg.mpr hr₁_lt),
      by rw [interiorWeight_sq ⟨hr₁_pos, hr₁_lt.trans hu₀_lt1⟩, interiorWeight_sq ⟨hr0, hr1⟩]
         exact congrArg (· ^ 2) hφ_eq⟩, fun y ⟨hy_ioo, _, hy_opp, hy_eq⟩ ↦ ?_⟩
    have hy_lt : y < u₀ := not_le.mp fun hge ↦
      (mul_nonneg (sub_nonneg.mpr hgt.le) (sub_nonneg.mpr hge)).not_gt hy_opp
    exact (strictMonoOn_interiorWeight hα).injOn ⟨hy_ioo.1.le, hy_lt.le⟩ ⟨hr₁_pos.le, hr₁_lt.le⟩
      ((hφ_eq_of hy_ioo ⟨hr0, hr1⟩ hy_eq).trans hφ_eq.symm)
/-- Canonical conjugate radius `conjugateRadius α r₀ ∈ (0, 1)` across $1 / (1 + \alpha)$. -/
noncomputable def conjugateRadius (α r₀ : ℝ) : ℝ :=
  let := Classical.dec (0 < α ∧ 0 < r₀ ∧ r₀ < 1 ∧ r₀ ≠ 1 / (1 + α))
  if h : 0 < α ∧ 0 < r₀ ∧ r₀ < 1 ∧ r₀ ≠ 1 / (1 + α) then
    Classical.choose (exists_unique_conjugateRadius h.1 h.2.1 h.2.2.1 h.2.2.2).exists else 1 - r₀
/-- Defining properties of `conjugateRadius α r₀`. -/
theorem conjugateRadius_spec {α r₀ : ℝ}
    (hα : 0 < α) (hr0 : 0 < r₀) (hr1 : r₀ < 1) (hne : r₀ ≠ 1 / (1 + α)) :
    conjugateRadius α r₀ ∈ Ioo 0 1 ∧ conjugateRadius α r₀ ≠ 1 / (1 + α) ∧
      (r₀ - 1 / (1 + α)) * (conjugateRadius α r₀ - 1 / (1 + α)) < 0 ∧
      conjugateRadius α r₀ ^ 2 * |conjugateRadius α r₀ - 1| ^ (2 * α) =
        r₀ ^ 2 * |r₀ - 1| ^ (2 * α) := by
  dsimp [conjugateRadius]; rw [dite_eq_left ⟨hα, hr0, hr1, hne⟩]
  exact Classical.choose_spec (exists_unique_conjugateRadius hα hr0 hr1 hne).exists
/-- Involution property `conjugateRadius α (conjugateRadius α r₀) = r₀`. -/
theorem conjugateRadius_involutive {α r₀ : ℝ}
    (hα : 0 < α) (hr0 : 0 < r₀) (hr1 : r₀ < 1) (hne : r₀ ≠ 1 / (1 + α)) :
    conjugateRadius α (conjugateRadius α r₀) = r₀ := by
  obtain ⟨hr₁_ioo, hr₁_ne, _, heq⟩ := conjugateRadius_spec hα hr0 hr1 hne
  exact (exists_unique_conjugateRadius hα hr₁_ioo.1 hr₁_ioo.2 hr₁_ne).unique
    (conjugateRadius_spec hα hr₁_ioo.1 hr₁_ioo.2 hr₁_ne) ⟨⟨hr0, hr1⟩, hne,
      by linarith [mul_comm (r₀ - 1 / (1 + α)) (conjugateRadius α r₀ - 1 / (1 + α))], heq.symm⟩
/-- At $\alpha = 1$, `conjugateRadius 1 r₀ = 1 - r₀` on $(0, 1) \setminus \{1 / 2\}$. -/
theorem conjugateRadius_one {r₀ : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ < 1) (hne : r₀ ≠ 1 / 2) :
    conjugateRadius 1 r₀ = 1 - r₀ := by
  have hne' : r₀ ≠ 1 / (1 + (1 : ℝ)) := by norm_num; exact hne
  refine (exists_unique_conjugateRadius zero_lt_one hr0 hr1 hne').unique (conjugateRadius_spec
    zero_lt_one hr0 hr1 hne') ⟨⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · intro heq; norm_num at heq; exact hne (by linarith)
  · have : 0 < (r₀ - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne); norm_num; nlinarith
  · rw [abs_sub_one_rpow_two, abs_sub_one_rpow_two]; ring
/-! ### 4. Interior Periodicity, Half-Period Conjugate Shift, and Extremal Structure -/
private lemma hasDerivAt_comp_add_const {f : ℝ → ℝ} {n : WithTop ℕ∞} (hc : ContDiffOn ℝ n f univ)
    (hn : (n : WithTop ℕ∞) ≠ 0) (c s : ℝ) : HasDerivAt (fun t ↦ f (t + c)) (deriv f (s + c)) s := by
  simpa only [Function.comp_def, id_eq] using
    (((hasDerivAt_of_contDiffOn_univ hc hn (s + c)).comp s
      ((hasDerivAt_id s).add_const c)).congr_deriv (by ring))
private lemma not_pos_of_tendsto_deriv_neg {f : ℝ → ℝ} {c : ℝ}
    (hc1 : ContDiffOn ℝ 1 f univ) (htend : Tendsto (deriv f) atTop (𝓝 c))
    (hc_neg : c < 0) (hpos : ∀ s > 0, 0 < f s) : False := by
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds (by linarith : c < c / 2)))
  set S₁ := max S₀ 1; have hanti : AntitoneOn (fun s ↦ f s - (c / 2) * s) (Ici S₁) :=
    antitoneOn_of_deriv_nonpos (convex_Ici S₁)
      (((contDiffOn_univ.mp hc1).continuous).sub (continuous_const.mul continuous_id)).continuousOn
      (fun s _ ↦ ((hasDerivAt_of_contDiffOn_univ hc1 one_ne_zero s).sub
        (differentiableAt_id.const_mul (c / 2)).hasDerivAt).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        have hd := ((hasDerivAt_of_contDiffOn_univ hc1 one_ne_zero s).sub
          ((hasDerivAt_id s).const_mul (c / 2))).deriv
        change deriv (fun s ↦ f s - c / 2 * s) s = _ at hd
        rw [hd]; linarith [hS₀ s ((le_max_left S₀ 1).trans (interior_subset hs))]
  set T_bad := S₁ + 2 * f S₁ / (-c) + 1; have hT_ge : S₁ ≤ T_bad := by
    have : 0 ≤ 2 * f S₁ / (-c) :=
      div_nonneg (by linarith [hpos S₁ (by linarith [le_max_right S₀ 1])]) (by linarith)
    dsimp [T_bad]; linarith
  have hbad := hanti le_rfl hT_ge hT_ge
  have hstep : (c / 2) * (S₁ + 2 * f S₁ / (-c) + 1 - S₁) = -f S₁ + c / 2 := by
    field_simp [hc_neg.ne, neg_ne_zero.mpr hc_neg.ne]; ring
  exact (show f T_bad < 0 by dsimp [T_bad] at hbad ⊢; linarith).not_gt
    (hpos T_bad (by linarith [le_max_right S₀ 1]))
private lemma exists_halfPeriod_of_lt_eq {α r₀ : ℝ}
    (hα : 0 < α) (hr0 : 0 < r₀) (hlt : r₀ < 1 / (1 + α)) :
    let r₁ := conjugateRadius α r₀
    ∃ s₁ : ℝ, 0 < s₁ ∧ (∀ s ∈ Ioo 0 s₁, 0 < deriv (maxPowerSol α r₀) s) ∧
      maxPowerSol α r₀ s₁ = r₁ ∧ deriv (maxPowerSol α r₀) s₁ = 0 ∧
      (∀ s : ℝ, maxPowerSol α r₀ (s + s₁) = maxPowerSol α r₁ s) ∧
      Function.Periodic (maxPowerSol α r₀) (2 * s₁) := by
  intro r₁; set u₀ := 1 / (1 + α); have h1α : 0 < 1 + α := by linarith
  have hr1 : r₀ < 1 := hlt.trans ((div_lt_one h1α).mpr (by linarith))
  obtain ⟨hr₁_ioo, _, hopp, heq_fi⟩ := conjugateRadius_spec hα hr0 hr1 hlt.ne
  have hr₁_gt : u₀ < r₁ := not_le.mp fun hle ↦
    (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le) (sub_nonpos.mpr hle)).not_gt hopp
  obtain ⟨_, hdom_univ⟩ := isGlobalPowerIVP_of_mem_Ioo_zero_one hα hr0 hr1
  have hivp := isPowerCatenaryIVP_maxPowerSol (α := α) hr0 hr1.ne; rw [hdom_univ] at hivp
  have hode := (isPowerCatenaryIVP_iff.mp hivp).2.1; have hc2 := (isPowerCatenaryODE_iff.mp hode).1
  let r := maxPowerSol α r₀; let φ : ℝ → ℝ := fun u ↦ u * (1 - u) ^ α
  have hφ_pos : ∀ u ∈ Ioo 0 1, 0 < φ u := fun _ hu ↦ mul_pos hu.1 (Real.rpow_pos_of_pos (sub_pos.mpr
    hu.2) _)
  have hp0 := hφ_pos r₀ ⟨hr0, hr1⟩
  have hφ_eq1 : φ r₁ = φ r₀ := (sq_eq_sq₀ (hφ_pos r₁ hr₁_ioo).le hp0.le).mp
    (by rw [← interiorWeight_sq hr₁_ioo, ← interiorWeight_sq ⟨hr0, hr1⟩, heq_fi])
  have hmem : ∀ s : ℝ, r s ∈ Ioo 0 1 := fun s ↦ maxPowerSol_mem_Ioo_zero_one hr0 hr1 (hdom_univ ▸
    mem_univ s)
  have hfi_s : ∀ s : ℝ, deriv r s ^ 2 * φ r₀ ^ 2 = r s ^ 2 * (φ (r s) ^ 2 - φ r₀ ^ 2) := fun s ↦ by
    have hfi := power_first_integral isOpen_univ isPreconnected_univ hivp (mem_univ s)
    rwa [interiorWeight_sq (hmem s), interiorWeight_sq ⟨hr0, hr1⟩] at hfi
  have hφ_ge : ∀ s : ℝ, φ r₀ ≤ φ (r s) := fun s ↦ (sq_le_sq₀ hp0.le (hφ_pos _ (hmem s)).le).mp
    (by have := hfi_s s; nlinarith [sq_nonneg (deriv r s), sq_pos_of_pos (hmem s).1])
  have hr_bnd : ∀ s : ℝ, r s ∈ Icc r₀ r₁ := fun s ↦ ⟨not_lt.mp fun hlt_s ↦
      (strictMonoOn_interiorWeight hα ⟨(hmem s).1.le, (hlt_s.trans hlt).le⟩ ⟨hr0.le, hlt.le⟩
        hlt_s).not_ge (hφ_ge s), not_lt.mp fun hgt_s ↦ by
      have hφ_lt := strictAntiOn_interiorWeight hα
        ⟨hr₁_gt.le, hr₁_ioo.2.le⟩ ⟨(hr₁_gt.trans hgt_s).le, (hmem s).2.le⟩ hgt_s
      change φ (r s) < φ r₁ at hφ_lt; rw [hφ_eq1] at hφ_lt; exact hφ_lt.not_ge (hφ_ge s)⟩
  have hcrit : ∀ s : ℝ, deriv r s = 0 ↔ r s = r₀ ∨ r s = r₁ := fun s ↦ by
    have hms := hmem s; have hfi := hfi_s s; refine ⟨fun hd0 ↦ ?_, fun hor ↦ ?_⟩
    · rw [hd0, zero_pow two_ne_zero, zero_mul, eq_comm, mul_eq_zero, sub_eq_zero] at hfi
      have hφ_eq : φ (r s) = φ r₀ :=
        (sq_eq_sq₀ (hφ_pos _ hms).le hp0.le).mp (hfi.resolve_left (pow_ne_zero 2 hms.1.ne'))
      rcases le_or_gt (r s) u₀ with hle_u | hgt_u
      · exact Or.inl ((eq_or_lt_of_le (hr_bnd s).1).resolve_right fun hgt' ↦
          (strictMonoOn_interiorWeight hα ⟨hr0.le, hlt.le⟩ ⟨hms.1.le, hle_u⟩ hgt').ne' hφ_eq).symm
      · exact Or.inr ((eq_or_lt_of_le (hr_bnd s).2).resolve_right fun hlt' ↦
          (strictAntiOn_interiorWeight hα ⟨hgt_u.le, hms.2.le⟩ ⟨hr₁_gt.le, hr₁_ioo.2.le⟩ hlt').ne
            (hφ_eq.trans hφ_eq1.symm).symm)
    · have hφ_s : φ (r s) = φ r₀ := by rcases hor with h | h <;> simp [h, hφ_eq1]
      rw [hφ_s, sub_self, mul_zero] at hfi
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hfi).resolve_right (pow_ne_zero 2 hp0.ne'))
  have hc1 := contDiffOn_one_deriv_of_two isOpen_univ hc2
  have hdr_cont : Continuous (deriv r) := (contDiffOn_univ.mp hc1).continuous
  obtain ⟨δ, hδ_pos, hδ_pos_deriv⟩ : ∃ δ > 0, ∀ s ∈ Ioo 0 δ, 0 < deriv r s := by
    have hd2_0 : 0 < deriv (deriv r) 0 := by
      have heq0 := (isPowerCatenaryODE_iff.mp hode).2 0 (mem_univ 0)
      rw [maxPowerSol_zero, deriv_maxPowerSol_zero hr0 hr1.ne] at heq0
      have : (1 + α) * r₀ < 1 := (lt_div_iff₀' h1α).mp hlt
      exact pos_of_mul_neg_right (heq0 ▸ by nlinarith [sq_pos_of_pos hr0])
        (mul_neg_of_pos_of_neg hr0 (sub_neg.mpr hr1)).le
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      ((hasDerivAt_iff_tendsto_slope.mp
        (hasDerivAt_of_contDiffOn_univ hc1 one_ne_zero 0)).eventually (lt_mem_nhds hd2_0)))
    refine ⟨δ, hδ, fun s hs ↦ ?_⟩
    have hsl := hδ_prop (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2) hs.1.ne'
    rw [slope_def_field, deriv_maxPowerSol_zero hr0 hr1.ne, sub_zero, sub_zero] at hsl
    exact (div_pos_iff_of_pos_right hs.1).mp hsl
  have hpos_up : ∀ {B : ℝ}, (∀ s ∈ Ico δ B, deriv r s ≠ 0) → ∀ s ∈ Ioo 0 B, 0 < deriv r s :=
    fun {B} hno s hs ↦ by
      rcases lt_or_ge s δ with hlt_d | hge_d
      · exact hδ_pos_deriv s ⟨hs.1, hlt_d⟩
      · by_contra hle0; push Not at hle0
        obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' (by linarith : δ / 2 ≤ s)
          hdr_cont.continuousOn ⟨(lt_of_le_of_ne hle0 (hno s ⟨hge_d, hs.2⟩)).le,
            (hδ_pos_deriv (δ / 2) ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩).le⟩
        rcases lt_or_ge c δ with hlt_c | hge_c
        · exact ((hδ_pos_deriv c ⟨by linarith [hc.1], hlt_c⟩).ne' hc0).elim
        · exact hno c ⟨hge_c, hc.2.trans_lt hs.2⟩ hc0
  have hex_crit : ∃ s ≥ δ, deriv r s = 0 := by
    by_contra hno; push Not at hno; have hall_pos : ∀ s > 0, 0 < deriv r s :=
      fun s hs ↦ hpos_up (B := s + 1) (fun t ht ↦ hno t ht.1) s ⟨hs, lt_add_one s⟩
    have hr_mono : StrictMonoOn r (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0)
      (hc2.continuousOn.mono (subset_univ _)) fun s hs ↦ hall_pos s (by rwa [interior_Ici] at hs)
    have hbdd : BddAbove (range (fun s : ℝ ↦ r (max s 0))) :=
      ⟨r₁, by rintro _ ⟨s, rfl⟩; exact (hr_bnd (max s 0)).2⟩
    have hr_mon : Monotone (fun s : ℝ ↦ r (max s 0)) := fun a b hab ↦
      hr_mono.monotoneOn (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 hab)
    set L := ⨆ s : ℝ, r (max s 0)
    have hL_tend : Tendsto r atTop (𝓝 L) := (tendsto_atTop_ciSup hr_mon hbdd).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ by simp [max_eq_left hs])
    have hL_gt_r0 : r₀ < L := by
      have h1 : r 0 < r 1 := by simpa using hr_mono le_rfl zero_le_one zero_lt_one
      dsimp only [r] at h1; rw [maxPowerSol_zero] at h1
      exact h1.trans_le (by simpa [max_eq_left zero_le_one] using le_ciSup hbdd 1)
    have hφ_cont : Continuous φ :=
      continuous_id.mul ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hα.le)
    rcases eq_or_lt_of_le (ciSup_le fun s ↦ (hr_bnd (max s 0)).2 : L ≤ r₁) with hL_eq | hL_lt
    · rw [show L = r₁ from hL_eq] at hL_tend
      have : 1 < (1 + α) * r₁ := (div_lt_iff₀' h1α).mp (show 1 / (1 + α) < r₁ from hr₁_gt)
      have hdsq0 : Tendsto (fun s ↦ r s ^ 2 * ((φ ∘ r) s ^ 2 - φ r₀ ^ 2) / φ r₀ ^ 2) atTop (𝓝 0) :=
        (((hL_tend.pow 2).mul ((((hφ_cont.tendsto r₁).comp hL_tend).pow 2).sub
          tendsto_const_nhds)).div_const (φ r₀ ^ 2)).trans_eq (by
            rw [hφ_eq1, sub_self, mul_zero, zero_div])
      have hdsq_tend : Tendsto (fun s ↦ deriv r s ^ 2) atTop (𝓝 0) := hdsq0.congr fun s ↦ by
        dsimp [Function.comp_def]; rw [← hfi_s s, mul_div_cancel_right₀ _ (pow_ne_zero 2 hp0.ne')]
      have hd2_0 : Tendsto (fun s ↦ (((α + 2) * r s - 2) * deriv r s ^ 2 +
          ((α + 1) * r s - 1) * r s ^ 2) / (r s * (r s - 1))) atTop
          (𝓝 ((((α + 1) * r₁ - 1) * r₁ ^ 2) / (r₁ * (r₁ - 1)))) :=
        ((((((tendsto_const_nhds (x := α + 2)).mul hL_tend).sub
          (tendsto_const_nhds (x := (2 : ℝ)))).mul
          hdsq_tend).add ((((tendsto_const_nhds (x := α + 1)).mul hL_tend).sub
          (tendsto_const_nhds (x := (1 : ℝ)))).mul (hL_tend.pow 2))).div (hL_tend.mul
          (hL_tend.sub (tendsto_const_nhds (x := (1 : ℝ))))) (mul_ne_zero hr₁_ioo.1.ne'
          (sub_ne_zero.mpr hr₁_ioo.2.ne))).trans_eq (by congr 1; ring)
      have hd2_tend : Tendsto (deriv (deriv r)) atTop
          (𝓝 ((((α + 1) * r₁ - 1) * r₁ ^ 2) / (r₁ * (r₁ - 1)))) := hd2_0.congr fun s ↦ by
        have hms := hmem s
        rw [div_eq_iff (mul_ne_zero hms.1.ne' (sub_ne_zero.mpr hms.2.ne)),
          mul_comm (deriv (deriv r) s)]
        linarith [(isPowerCatenaryODE_iff.mp hode).2 s (mem_univ _)]
      exact not_pos_of_tendsto_deriv_neg hc1 hd2_tend (div_neg_of_pos_of_neg
        (by nlinarith [sq_pos_of_pos hr₁_ioo.1])
        (mul_neg_of_pos_of_neg hr₁_ioo.1 (sub_neg.mpr hr₁_ioo.2))) hall_pos
    · have hL_ioo : L ∈ Ioo 0 1 := ⟨hr0.trans hL_gt_r0, hL_lt.trans hr₁_ioo.2⟩
      have hφL_gt : φ r₀ < φ L := by
        rcases le_or_gt L u₀ with hle_u | hgt_u
        · exact strictMonoOn_interiorWeight hα ⟨hr0.le, hlt.le⟩ ⟨hL_ioo.1.le, hle_u⟩ hL_gt_r0
        · rw [← hφ_eq1]; exact strictAntiOn_interiorWeight hα ⟨hgt_u.le, hL_ioo.2.le⟩
            ⟨hr₁_gt.le, hr₁_ioo.2.le⟩ hL_lt
      have hdiff : 0 < φ L ^ 2 - φ r₀ ^ 2 := sub_pos.mpr ((sq_lt_sq₀ hp0.le (hφ_pos L
        hL_ioo).le).mpr hφL_gt)
      set η := L * √(φ L ^ 2 - φ r₀ ^ 2) / φ r₀
      have hη_pos : 0 < η := div_pos (mul_pos (hr0.trans hL_gt_r0) (Real.sqrt_pos.mpr hdiff)) hp0
      have hη_sq : η ^ 2 = L ^ 2 * (φ L ^ 2 - φ r₀ ^ 2) / φ r₀ ^ 2 := by
        dsimp only [η]; rw [div_pow, mul_pow, Real.sq_sqrt hdiff.le]
      have hd0 : Tendsto (fun s ↦ √(r s ^ 2 * ((φ ∘ r) s ^ 2 - φ r₀ ^ 2) / φ r₀ ^ 2))
          atTop (𝓝 η) :=
        (Filter.Tendsto.sqrt (((hL_tend.pow 2).mul ((((hφ_cont.tendsto L).comp hL_tend).pow 2).sub
          tendsto_const_nhds)).div_const (φ r₀ ^ 2))).trans_eq (by
            rw [← hη_sq, Real.sqrt_sq hη_pos.le])
      have hd_tend : Tendsto (deriv r) atTop (𝓝 η) :=
        hd0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs0 ↦ by
          have hsq' : deriv r s ^ 2 = r s ^ 2 * (φ (r s) ^ 2 - φ r₀ ^ 2) / φ r₀ ^ 2 := by
            field_simp [hp0.ne']; exact hfi_s s
          dsimp [Function.comp_def]; rw [← hsq', Real.sqrt_sq (hall_pos s hs0).le])
      exact not_pos_of_tendsto_deriv_neg (contDiffOn_const.sub (hc2.of_le one_le_two))
        (hd_tend.neg.congr fun s ↦ (((hasDerivAt_const s (r₁ + 1)).sub
          (hasDerivAt_of_contDiffOn_univ hc2 two_ne_zero s)).deriv.trans (zero_sub _)).symm)
        (neg_lt_zero.mpr hη_pos) fun s _ ↦ by change 0 < (r₁ + 1) - r s; linarith [(hr_bnd s).2]
  let E : Set ℝ := {s ∈ Ici δ | deriv r s = 0}; have hE_bdd : BddBelow E := ⟨δ, fun _ hs ↦ hs.1⟩
  set s₁ := sInf E; have hs₁_mem : s₁ ∈ E := (isClosed_Ici.inter (isClosed_eq hdr_cont
    continuous_const)).csInf_mem hex_crit hE_bdd
  have hs₁_pos : 0 < s₁ := hδ_pos.trans_le hs₁_mem.1
  have hpos_on : ∀ s ∈ Ioo 0 s₁, 0 < deriv r s := hpos_up fun c hc h0 ↦ hc.2.not_ge (csInf_le hE_bdd
    ⟨hc.1, h0⟩)
  have hrs₁_eq_r1 : r s₁ = r₁ := by
    have hlt_s1 := strictMonoOn_Icc_of_deriv_pos (hc2.continuousOn.mono (subset_univ _)) hpos_on
      ⟨le_rfl, hs₁_pos.le⟩ ⟨hs₁_pos.le, le_rfl⟩ hs₁_pos
    rw [maxPowerSol_zero] at hlt_s1; exact ((hcrit s₁).mp hs₁_mem.2).resolve_left hlt_s1.ne'
  have hshift_ivp : IsPowerCatenaryIVP α r₁ univ (fun s ↦ r (s + s₁)) := by
    rw [isPowerCatenaryIVP_iff, isPowerCatenaryODE_iff]
    have hd1 : ∀ s : ℝ, deriv (fun t ↦ r (t + s₁)) s = deriv r (s + s₁) :=
      fun s ↦ (hasDerivAt_comp_add_const hc2 two_ne_zero s₁ s).deriv
    refine ⟨mem_univ 0,
      ⟨hc2.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ _ ↦ mem_univ _),
      fun s _ ↦ ?_⟩, by simp [hrs₁_eq_r1], by rw [hd1 0, zero_add]; exact hs₁_mem.2,
      fun s _ ↦ ⟨(hmem (s + s₁)).1, (hmem (s + s₁)).2.ne⟩⟩
    rw [show deriv (fun t ↦ r (t + s₁)) = fun t ↦ deriv r (t + s₁) from funext hd1,
      (hasDerivAt_comp_add_const hc1 one_ne_zero s₁ s).deriv]
    exact (isPowerCatenaryODE_iff.mp hode).2 (s + s₁) (mem_univ _)
  have hshift_eq : ∀ s : ℝ, r (s + s₁) = maxPowerSol α r₁ s := fun s ↦
    eqOn_of_isPowerCatenaryIVP isOpen_univ isPreconnected_univ hshift_ivp
      ((isGlobalPowerIVP_of_mem_Ioo_zero_one hα hr₁_ioo.1 hr₁_ioo.2).2 ▸
        isPowerCatenaryIVP_maxPowerSol (α := α) hr₁_ioo.1 hr₁_ioo.2.ne) (mem_univ s)
  exact ⟨s₁, hs₁_pos, hpos_on, hrs₁_eq_r1, hs₁_mem.2, hshift_eq, fun s ↦ by
    dsimp only [r] at hshift_eq; rw [show s + 2 * s₁ = (s + s₁) + s₁ by ring, hshift_eq,
      ← maxPowerSol_neg, ← hshift_eq, show -(s + s₁) + s₁ = -s by ring, maxPowerSol_neg]⟩
private lemma strictAntiOn_reflect_of_even_periodic {f : ℝ → ℝ} {T : ℝ}
    (hper : Function.Periodic f T) (heven : ∀ x : ℝ, f (-x) = f x)
    (hmono : StrictMonoOn f (Icc 0 (T / 2))) : StrictAntiOn f (Icc (T / 2) T) :=
  fun a ha b hb _ ↦ by
    have hsym : ∀ x : ℝ, f (T - x) = f x := fun x ↦ by rw [sub_eq_neg_add, hper (-x), heven]
    rw [← hsym a, ← hsym b]; exact hmono ⟨by linarith [hb.2], by linarith [hb.1]⟩
      ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)
private lemma periodic_extremal_structure_of_mono_anti {f : ℝ → ℝ} {T u₀ : ℝ}
    (hT : 0 < T) (hper : Function.Periodic f T)
    (hmono : StrictMonoOn f (Icc 0 (T / 2))) (hanti : StrictAntiOn f (Icc (T / 2) T))
    (h0 : f 0 < u₀) (hhalf : u₀ < f (T / 2)) :
    (∀ T' : ℝ, 0 < T' → T' < T → ¬ Function.Periodic f T') ∧
      (∃! s_min ∈ Ico 0 T, f s_min < u₀ ∧ ∀ s ∈ Ico 0 T, f s_min ≤ f s) ∧
      (∃! s_max ∈ Ico 0 T, u₀ < f s_max ∧ ∀ s ∈ Ico 0 T, f s ≤ f s_max) := by
  have hh0 : 0 < T / 2 := half_pos hT; have hfT : f T = f 0 := by simpa [zero_add] using hper 0
  refine ⟨fun T' hT'0 hT'T hper' ↦ ?_,
    ⟨0, ⟨⟨le_rfl, hT⟩, h0, fun s hs ↦ ?_⟩, fun y ⟨hy, _, hy_min⟩ ↦ ?_⟩,
    ⟨T / 2, ⟨⟨hh0.le, by linarith⟩, hhalf, fun s hs ↦ ?_⟩, fun y ⟨hy, _, hy_max⟩ ↦ ?_⟩⟩
  · have heq : f T' = f 0 := by simpa [zero_add] using hper' 0
    rcases le_total T' (T / 2) with hle | hge
    · exact (hmono ⟨le_rfl, hh0.le⟩ ⟨hT'0.le, hle⟩ hT'0).ne heq.symm
    · exact (hanti ⟨hge, hT'T.le⟩ ⟨by linarith, le_rfl⟩ hT'T).ne (hfT.trans heq.symm)
  · rcases le_total s (T / 2) with hle | hge
    · exact hmono.monotoneOn ⟨le_rfl, hh0.le⟩ ⟨hs.1, hle⟩ hs.1
    · exact hfT ▸ hanti.antitoneOn ⟨hge, hs.2.le⟩ ⟨by linarith, le_rfl⟩ hs.2.le
  · by_contra hy0; have hy_pos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
    rcases le_total y (T / 2) with hle | hge
    · linarith [hmono ⟨le_rfl, hh0.le⟩ ⟨hy_pos.le, hle⟩ hy_pos, hy_min 0 ⟨le_rfl, hT⟩]
    · have := hfT ▸ hanti ⟨hge, hy.2.le⟩ ⟨by linarith, le_rfl⟩ hy.2
      linarith [hy_min 0 ⟨le_rfl, hT⟩]
  · rcases le_total s (T / 2) with hle | hge
    · exact hmono.monotoneOn ⟨hs.1, hle⟩ ⟨hh0.le, le_rfl⟩ hle
    · exact hanti.antitoneOn ⟨le_rfl, by linarith⟩ ⟨hge, hs.2.le⟩ hge
  · by_contra hy_ne; rcases lt_or_gt_of_ne hy_ne with hlt' | hgt'
    · linarith [hmono ⟨hy.1, hlt'.le⟩ ⟨hh0.le, le_rfl⟩ hlt', hy_max (T / 2) ⟨hh0.le, by linarith⟩]
    · linarith [hanti ⟨le_rfl, by linarith⟩ ⟨hgt'.le, hy.2.le⟩ hgt',
        hy_max (T / 2) ⟨hh0.le, by linarith⟩]
private lemma periodic_extremal_structure_of_anti_mono {f : ℝ → ℝ} {T u₀ : ℝ}
    (hT : 0 < T) (hper : Function.Periodic f T)
    (hanti : StrictAntiOn f (Icc 0 (T / 2))) (hmono : StrictMonoOn f (Icc (T / 2) T))
    (h0 : u₀ < f 0) (hhalf : f (T / 2) < u₀) :
    (∀ T' : ℝ, 0 < T' → T' < T → ¬ Function.Periodic f T') ∧
      (∃! s_min ∈ Ico 0 T, f s_min < u₀ ∧ ∀ s ∈ Ico 0 T, f s_min ≤ f s) ∧
      (∃! s_max ∈ Ico 0 T, u₀ < f s_max ∧ ∀ s ∈ Ico 0 T, f s ≤ f s_max) := by
  obtain ⟨hmp, ⟨s_max, hmx1, hmx2⟩, ⟨s_min, hmn1, hmn2⟩⟩ := periodic_extremal_structure_of_mono_anti
    (f := fun s ↦ -f s) (u₀ := -u₀) hT (fun s ↦ congrArg Neg.neg (hper s))
    (fun _ ha _ hb h ↦ neg_lt_neg (hanti ha hb h)) (fun _ ha _ hb h ↦ neg_lt_neg (hmono ha hb h))
    (neg_lt_neg h0) (neg_lt_neg hhalf)
  exact ⟨fun T' h1 h2 hp ↦ hmp T' h1 h2 fun s ↦ congrArg Neg.neg (hp s),
    ⟨s_min, ⟨hmn1.1, by linarith [hmn1.2.1], fun s hs ↦ by linarith [hmn1.2.2 s hs]⟩,
      fun y ⟨h1, h2, h3⟩ ↦ hmn2 y ⟨h1, by linarith, fun s hs ↦ by linarith [h3 s hs]⟩⟩,
    ⟨s_max, ⟨hmx1.1, by linarith [hmx1.2.1], fun s hs ↦ by linarith [hmx1.2.2 s hs]⟩,
      fun y ⟨h1, h2, h3⟩ ↦ hmx2 y ⟨h1, by linarith, fun s hs ↦ by linarith [h3 s hs]⟩⟩⟩
/-- **Periodicity, half-period conjugate shift, and extremal structure**
(Theorems `\label{t1}`(1)--(2) and `\label{t3}`(1)). -/
theorem exists_halfPeriod_and_periodic_of_mem_Ioo {α r₀ : ℝ}
    (hα : 0 < α) (hr0 : 0 < r₀) (hr1 : r₀ < 1) (hne : r₀ ≠ 1 / (1 + α)) :
    let r₁ := conjugateRadius α r₀
    ∃ T : ℝ, 0 < T ∧ Function.Periodic (maxPowerSol α r₀) T ∧
      (∀ T' : ℝ, 0 < T' → T' < T → ¬ Function.Periodic (maxPowerSol α r₀) T') ∧
      (∀ s : ℝ, maxPowerSol α r₀ (s + T / 2) = maxPowerSol α r₁ s) ∧
      (∃! s_min ∈ Ico 0 T, maxPowerSol α r₀ s_min < 1 / (1 + α) ∧
        ∀ s ∈ Ico 0 T, maxPowerSol α r₀ s_min ≤ maxPowerSol α r₀ s) ∧
      (∃! s_max ∈ Ico 0 T, 1 / (1 + α) < maxPowerSol α r₀ s_max ∧
        ∀ s ∈ Ico 0 T, maxPowerSol α r₀ s ≤ maxPowerSol α r₀ s_max) ∧
      ((r₀ < 1 / (1 + α) ∧ StrictMonoOn (maxPowerSol α r₀) (Icc 0 (T / 2)) ∧
          StrictAntiOn (maxPowerSol α r₀) (Icc (T / 2) T)) ∨
        (1 / (1 + α) < r₀ ∧ StrictAntiOn (maxPowerSol α r₀) (Icc 0 (T / 2)) ∧
          StrictMonoOn (maxPowerSol α r₀) (Icc (T / 2) T))) := by
  intro r₁; set u₀ := 1 / (1 + α)
  obtain ⟨hr₁_ioo, _, hopp, _⟩ := conjugateRadius_spec hα hr0 hr1 hne
  have hmono_of : ∀ {x s₁ : ℝ}, 0 < x → x < 1 → (∀ s ∈ Ioo 0 s₁, 0 < deriv (maxPowerSol α x) s) →
      StrictMonoOn (maxPowerSol α x) (Icc 0 s₁) := fun {x s₁} hx0 hx1 hpos ↦
    strictMonoOn_Icc_of_deriv_pos (((isGlobalPowerIVP_of_mem_Ioo_zero_one hα hx0 hx1).2 ▸
      (contDiffOn_maxPowerSol (α := α) hx0 hx1.ne).continuousOn).mono (subset_univ _)) hpos
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hr₁_gt : u₀ < r₁ := not_le.mp fun hle ↦
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le) (sub_nonpos.mpr hle)).not_gt hopp
    obtain ⟨s₁, _, hpos_on, hrs₁_eq, _, hshift, hper⟩ := exists_halfPeriod_of_lt_eq hα hr0 hlt
    set T := 2 * s₁; have hhalf : T / 2 = s₁ := by dsimp [T]; ring
    have hmono1 := hhalf ▸ hmono_of hr0 hr1 hpos_on
    have hanti2 := strictAntiOn_reflect_of_even_periodic hper (maxPowerSol_neg α r₀) hmono1
    obtain ⟨hmin_per, hmin, hmax⟩ := periodic_extremal_structure_of_mono_anti (by linarith : 0 < T)
      hper hmono1 hanti2 (by rw [maxPowerSol_zero]; exact hlt)
      (by rw [hhalf, hrs₁_eq]; exact hr₁_gt)
    exact ⟨T, by linarith, hper, hmin_per, fun s ↦ by rw [hhalf]; exact hshift s,
      hmin, hmax, Or.inl ⟨hlt, hmono1, hanti2⟩⟩
  · have hr₁_lt : r₁ < u₀ := not_le.mp fun hge ↦
      (mul_nonneg (sub_nonneg.mpr hgt.le) (sub_nonneg.mpr hge)).not_gt hopp
    obtain ⟨s₁, _, hpos_on₁, _, _, hshift₁, hper₁⟩ := exists_halfPeriod_of_lt_eq hα hr₁_ioo.1 hr₁_lt
    rw [conjugateRadius_involutive hα hr0 hr1 hne] at hshift₁
    set T := 2 * s₁; have hhalf : T / 2 = s₁ := by dsimp [T]; ring
    have hr0_eq : ∀ s : ℝ, maxPowerSol α r₀ s = maxPowerSol α r₁ (s + s₁) := fun s ↦ (hshift₁
      s).symm
    have hper : Function.Periodic (maxPowerSol α r₀) T := fun s ↦ by
      rw [hr0_eq (s + T), hr0_eq s, show s + T + s₁ = (s + s₁) + T by ring]; exact hper₁ (s + s₁)
    have hshift : ∀ s : ℝ, maxPowerSol α r₀ (s + T / 2) = maxPowerSol α r₁ s := fun s ↦ by
      rw [hhalf, hr0_eq (s + s₁), show s + s₁ + s₁ = s + T by dsimp [T]; ring]; exact hper₁ s
    have hmono1_r1 := hhalf ▸ hmono_of hr₁_ioo.1 hr₁_ioo.2 hpos_on₁
    have hanti2_r1 := strictAntiOn_reflect_of_even_periodic hper₁ (maxPowerSol_neg α r₁) hmono1_r1
    have hanti1 : StrictAntiOn (maxPowerSol α r₀) (Icc 0 (T / 2)) := fun a ha b hb _ ↦ by
      rw [hr0_eq a, hr0_eq b, ← hhalf]; exact hanti2_r1 ⟨by linarith [ha.1], by linarith [ha.2]⟩
        ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)
    have hmono2 : StrictMonoOn (maxPowerSol α r₀) (Icc (T / 2) T) := fun a ha b hb _ ↦ by
      rw [show a = (a - T / 2) + T / 2 by ring, show b = (b - T / 2) + T / 2 by ring,
        hshift, hshift]
      exact hmono1_r1 ⟨by linarith [ha.1], by linarith [ha.2]⟩
        ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)
    obtain ⟨hmin_per, hmin, hmax⟩ := periodic_extremal_structure_of_anti_mono (by linarith : 0 < T)
      hper hanti1 hmono2 (by rw [maxPowerSol_zero]; exact hgt)
      (by rw [← zero_add (T / 2), hshift, maxPowerSol_zero]; exact hr₁_lt)
    exact ⟨T, by linarith, hper, hmin_per, hshift, hmin, hmax, Or.inr ⟨hgt, hanti1, hmono2⟩⟩
/-- **Circle-catenary half-period conjugate shift** ($\alpha = 1$, Theorem `\label{t1}`(2)). -/
theorem catenary_halfPeriod_conjugate_shift {r₀ : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ < 1)
    (hne : r₀ ≠ 1 / 2) :
    ∃ T : ℝ, 0 < T ∧ Function.Periodic (maxCatenarySol r₀) T ∧
      (∀ T' : ℝ, 0 < T' → T' < T → ¬ Function.Periodic (maxCatenarySol r₀) T') ∧
      ∀ s : ℝ, maxCatenarySol r₀ (s + T / 2) = maxCatenarySol (1 - r₀) s := by
  have hne' : r₀ ≠ 1 / (1 + (1 : ℝ)) := by norm_num; exact hne
  obtain ⟨T, hT_pos, hper, hmin_per, hshift, _, _, _⟩ :=
    exists_halfPeriod_and_periodic_of_mem_Ioo zero_lt_one hr0 hr1 hne'
  rw [conjugateRadius_one hr0 hr1 hne] at hshift
  exact ⟨T, hT_pos, by simpa [maxCatenarySol_eq] using hper,
    by simpa [maxCatenarySol_eq] using hmin_per,
    fun s ↦ by simpa [maxCatenarySol_eq] using hshift s⟩
/-- Canonical minimal period `catenaryPeriod r₀` on $(0, 1) \setminus \{1 / 2\}$ (else $\pi$). -/
noncomputable def catenaryPeriod (r₀ : ℝ) : ℝ :=
  let := Classical.dec (0 < r₀ ∧ r₀ < 1 ∧ r₀ ≠ 1 / 2); if h : 0 < r₀ ∧ r₀ < 1 ∧ r₀ ≠ 1 / 2 then
    Classical.choose (catenary_halfPeriod_conjugate_shift h.1 h.2.1 h.2.2) else Real.pi
/-- Canonical half-period `catenaryHalfPeriod r₀ = catenaryPeriod r₀ / 2`. -/
noncomputable def catenaryHalfPeriod (r₀ : ℝ) : ℝ := catenaryPeriod r₀ / 2
/-- Properties of `catenaryPeriod` and `catenaryHalfPeriod` on $(0, 1) \setminus \{1 / 2\}$. -/
theorem catenaryPeriod_spec {r₀ : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ < 1) (hne : r₀ ≠ 1 / 2) :
    0 < catenaryHalfPeriod r₀ ∧ catenaryPeriod r₀ = 2 * catenaryHalfPeriod r₀ ∧
      Function.Periodic (maxCatenarySol r₀) (catenaryPeriod r₀) ∧
      (∀ T' : ℝ, 0 < T' → T' < catenaryPeriod r₀ → ¬ Function.Periodic (maxCatenarySol r₀) T') ∧
      ∀ s : ℝ, maxCatenarySol r₀ (s + catenaryHalfPeriod r₀) = maxCatenarySol (1 - r₀) s := by
  obtain ⟨hT_pos, hper, hmin, hshift⟩ :=
    Classical.choose_spec (catenary_halfPeriod_conjugate_shift hr0 hr1 hne)
  have hdef : catenaryPeriod r₀ =
      Classical.choose (catenary_halfPeriod_conjugate_shift hr0 hr1 hne) := by
    dsimp [catenaryPeriod]; rw [dite_eq_left ⟨hr0, hr1, hne⟩]
  rw [← hdef] at hT_pos hper hmin hshift
  exact ⟨half_pos hT_pos, by dsimp [catenaryHalfPeriod]; ring, hper, hmin, hshift⟩
/-- Symmetry of `catenaryHalfPeriod` and `catenaryPeriod` under $r_0 \mapsto 1 - r_0$. -/
theorem catenaryHalfPeriod_symm {r₀ : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ < 1) (hne : r₀ ≠ 1 / 2) :
    catenaryHalfPeriod (1 - r₀) = catenaryHalfPeriod r₀ ∧
      catenaryPeriod (1 - r₀) = catenaryPeriod r₀ := by
  obtain ⟨_, _, hper0, hmin0, hshift0⟩ := catenaryPeriod_spec hr0 hr1 hne
  obtain ⟨_, _, hper1, hmin1, hshift1⟩ :=
    catenaryPeriod_spec (r₀ := 1 - r₀) (by linarith) (by linarith) fun h ↦ hne (by linarith)
  have hper_imp : ∀ x y : ℝ, Function.Periodic (maxCatenarySol x) (catenaryPeriod x) →
      (∀ s : ℝ, maxCatenarySol x (s + catenaryHalfPeriod x) = maxCatenarySol y s) →
      Function.Periodic (maxCatenarySol y) (catenaryPeriod x) := fun x y hp hs s ↦ by
    rw [← hs (s + catenaryPeriod x), ← hs s, show s + catenaryPeriod x + catenaryHalfPeriod x =
        (s + catenaryHalfPeriod x) + catenaryPeriod x by ring]; exact hp (s + catenaryHalfPeriod x)
  have hpeq := le_antisymm
    (not_lt.mp fun hgt ↦ hmin1 _ (by linarith) hgt (hper_imp r₀ (1 - r₀) hper0 hshift0))
    (not_lt.mp fun hgt ↦ hmin0 _ (by linarith) hgt
      (hper_imp (1 - r₀) r₀ hper1 fun s ↦ by simpa [sub_sub_cancel] using hshift1 s))
  exact ⟨by dsimp [catenaryHalfPeriod]; rw [hpeq], hpeq⟩
/-! ### 5. Circle-Catenary Boundary Limits as $r_0 \to 0^+$ and $r_0 \to 1^-$ ($\alpha = 1$) -/
private lemma continuous_maxCatenarySol_of_mem_Ioo {r₀ : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ < 1) :
    Continuous (maxCatenarySol r₀) := by
  have hc := contDiffOn_maxPowerSol (α := 1) hr0 hr1.ne
  rw [(isGlobalPowerIVP_of_mem_Ioo_zero_one zero_lt_one hr0 hr1).2] at hc
  simpa [maxCatenarySol_eq] using (contDiffOn_univ.mp hc).continuous
private lemma catenary_interior_deriv_pos_on_halfPeriod {r₀ : ℝ} (hr0 : 0 < r₀) (hlt : r₀ < 1 / 2) :
    ∀ s ∈ Ioo 0 (catenaryHalfPeriod r₀), 0 < deriv (maxCatenarySol r₀) s := by
  obtain ⟨hpos_half, _, _, hmin_per, hshift⟩ := catenaryPeriod_spec hr0 (by linarith) hlt.ne
  obtain ⟨s₁, hs₁_pos, hpos_on, _, _, hshift', hper_2s1⟩ :=
    exists_halfPeriod_of_lt_eq zero_lt_one hr0 (by norm_num; exact hlt)
  rw [conjugateRadius_one hr0 (by linarith) hlt.ne] at hshift'
  have hT_eq : catenaryPeriod r₀ = 2 * s₁ := le_antisymm
    (not_lt.mp fun hgt ↦
      hmin_per (2 * s₁) (by linarith) hgt (by simpa [maxCatenarySol_eq] using hper_2s1))
    (not_lt.mp fun hgt ↦ by
      have hlt_s1 : catenaryHalfPeriod r₀ < s₁ := by dsimp [catenaryHalfPeriod] at *; linarith
      have hlt_v := strictMonoOn_Icc_of_deriv_pos (continuous_maxCatenarySol_of_mem_Ioo hr0
        (by linarith)).continuousOn (fun t ht ↦ by rw [maxCatenarySol_eq]; exact hpos_on t ht)
        ⟨hpos_half.le, hlt_s1.le⟩ ⟨hs₁_pos.le, le_rfl⟩ hlt_s1
      have h1 : maxCatenarySol r₀ (catenaryHalfPeriod r₀) = 1 - r₀ := by
        simpa [maxCatenarySol_zero] using hshift 0
      have h2 : maxCatenarySol r₀ s₁ = 1 - r₀ := by
        simpa [maxCatenarySol_eq, maxPowerSol_zero] using hshift' 0
      linarith)
  rw [show catenaryHalfPeriod r₀ = s₁ by dsimp [catenaryHalfPeriod]; rw [hT_eq]; ring]
  intro s hs; rw [maxCatenarySol_eq]; exact hpos_on s hs
private lemma strictMonoOn_catenary_halfPeriod {r₀ : ℝ} (hr0 : 0 < r₀) (hlt : r₀ < 1 / 2) :
    StrictMonoOn (maxCatenarySol r₀) (Icc 0 (catenaryHalfPeriod r₀)) :=
  strictMonoOn_Icc_of_deriv_pos
    (continuous_maxCatenarySol_of_mem_Ioo hr0 (by linarith)).continuousOn
    (catenary_interior_deriv_pos_on_halfPeriod hr0 hlt)
private lemma poly_factor_catenary (u r₀ : ℝ) : u ^ 2 * (u - 1) ^ 2 - r₀ ^ 2 * (r₀ - 1) ^ 2 =
    (u - r₀) * (1 - u - r₀) * (u * (1 - u) + r₀ * (1 - r₀)) := by ring
private lemma catenary_rad_pos {r₀ u : ℝ} (hr0 : 0 < r₀) (hlo : r₀ < u) (hhi : u < 1 - r₀) :
    0 < u ^ 2 * (u - 1) ^ 2 - r₀ ^ 2 * (r₀ - 1) ^ 2 := by
  rw [poly_factor_catenary]; exact mul_pos (mul_pos (sub_pos.mpr hlo) (by linarith)) (by nlinarith)
private def catIntegrand (r₀ u : ℝ) : ℝ :=
  1 / (u * √(u ^ 2 * (u - 1) ^ 2 - r₀ ^ 2 * (r₀ - 1) ^ 2))
private lemma continuousOn_catIntegrand {r₀ a b : ℝ} (hr0 : 0 < r₀) (ha : r₀ < a)
    (hb : b < 1 - r₀) : ContinuousOn (catIntegrand r₀) (Icc a b) := fun _ hu ↦
  (continuousAt_const.div (continuousAt_id.mul (((continuousAt_id.pow 2).mul
    ((continuousAt_id.sub continuousAt_const).pow 2)).sub continuousAt_const).sqrt)
    (mul_ne_zero (hr0.trans (ha.trans_le hu.1)).ne' (Real.sqrt_pos.mpr
      (catenary_rad_pos hr0 (ha.trans_le hu.1) (hu.2.trans_lt hb))).ne')).continuousWithinAt
private lemma continuousOn_inv_sqrt_const_sub {c a b : ℝ} (hb : b < c) :
    ContinuousOn (fun u : ℝ ↦ 1 / √(c - u)) (Icc a b) := fun _ hu ↦
  (continuousAt_const.div ((continuousAt_const.sub continuousAt_id).sqrt)
    (Real.sqrt_pos.mpr (sub_pos.mpr (hu.2.trans_lt hb))).ne').continuousWithinAt
private lemma integral_one_div_sqrt_const_sub {c a b : ℝ} (hb : b < c) (hab : a ≤ b) :
    (∫ u in a..b, 1 / √(c - u)) = 2 * √(c - a) - 2 * √(c - b) := by
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun w ↦ -2 * √(c - w))
    (fun u hu ↦ ?_) ((continuousOn_inv_sqrt_const_sub hb).intervalIntegrable_of_Icc hab)).trans
      (by ring)
  have hdiff : 0 < c - u := sub_pos.mpr ((uIcc_of_le hab ▸ hu).2.trans_lt hb)
  exact ((((hasDerivAt_const u c).sub (hasDerivAt_id u)).sqrt hdiff.ne').const_mul (-2)).congr_deriv
    (by dsimp; field_simp [(Real.sqrt_pos.mpr hdiff).ne']; ring)
private lemma catenary_g_le_left {r₀ u : ℝ} (hr0 : 0 < r₀) (hr0_small : r₀ < 1 / 16)
    (hlo : r₀ < u) (hu_sq : u ≤ √r₀) :
    catIntegrand r₀ u ≤ (1 / √((1 - √r₀ - r₀) * (1 - √r₀))) * (1 / (u * √(u ^ 2 - r₀ ^ 2))) := by
  have hsq_q := sqrt_r0_lt_quarter hr0 hr0_small
  have hc_pos : 0 < (1 - √r₀ - r₀) * (1 - √r₀) := (by nlinarith); dsimp only [catIntegrand]
  exact one_div_mul_le_prod (hr0.trans hlo) (Real.sqrt_pos.mpr hc_pos)
    (Real.sqrt_pos.mpr (by nlinarith : 0 < u ^ 2 - r₀ ^ 2))
    (mul_sqrt_le_sqrt (Real.sqrt_nonneg _) (by
      rw [Real.sq_sqrt hc_pos.le, poly_factor_catenary]
      have := mul_le_mul (by linarith : 1 - √r₀ - r₀ ≤ 1 - u - r₀)
        (by nlinarith [Real.mul_self_sqrt hr0.le, sq_nonneg (√r₀ - u)] :
          (1 - √r₀) * (u + r₀) ≤ u * (1 - u) + r₀ * (1 - r₀))
        (mul_nonneg (by linarith) (by linarith)) (by linarith)
      nlinarith [sub_pos.mpr hlo]))
private lemma catenary_g_le_right {r₀ u : ℝ} (hr0 : 0 < r₀) (hr0_small : r₀ < 1 / 16)
    (hu_ge_sq : √r₀ ≤ u) (hhi : u < 1 - r₀) :
    catIntegrand r₀ u ≤ (4 / √(1 - 2 * r₀)) * (1 / u ^ 2) +
      (8 / (√(1 - 2 * r₀) * √r₀)) * (1 / √(1 - r₀ - u)) := by
  have h12r : 0 < 1 - 2 * r₀ := (by linarith); have hsq_q := sqrt_r0_lt_quarter hr0 hr0_small
  have hdc : 0 < 1 - r₀ - u := sub_pos.mpr hhi
  have hu_pos : 0 < u := (Real.sqrt_pos.mpr hr0).trans_le hu_ge_sq
  set B := √(1 - 2 * r₀); dsimp only [catIntegrand]
  rcases le_or_gt u (1 / 2) with hu_half | hu_gt_half
  · have : 2 * r₀ ≤ u := (by nlinarith [Real.mul_self_sqrt hr0.le, Real.sqrt_nonneg r₀])
    have : 4 * r₀ ^ 2 ≤ u ^ 2 := (by nlinarith)
    have hquad_u : (1 / 2 : ℝ) * (u + r₀) ≤ u * (1 - u) + r₀ * (1 - r₀) := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 / 2 - u) hu_pos.le,
        mul_nonneg (by linarith : 0 ≤ 1 / 2 - r₀) hr0.le]
    have hs : (1 / 4 : ℝ) * B * u ≤ √(u ^ 2 * (u - 1) ^ 2 - r₀ ^ 2 * (r₀ - 1) ^ 2) :=
      Real.le_sqrt_of_sq_le (by
        dsimp [B]; rw [mul_pow, mul_pow, Real.sq_sqrt h12r.le, poly_factor_catenary]
        have h1 := mul_le_mul (by linarith : (1 - 2 * r₀) / 2 ≤ 1 - u - r₀) hquad_u
          (by positivity) (by linarith)
        nlinarith [h1, sq_nonneg u, sq_nonneg r₀])
    exact le_add_of_le_of_nonneg ((one_div_mul_le_prod hu_pos
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr h12r)) hu_pos hs).trans_eq
      (by dsimp [B]; simp only [sq, one_div, mul_inv, inv_inv]; ring)) (by positivity)
  · have hs := mul_sqrt_le_sqrt (a := (1 / 4 : ℝ) * B * √r₀) (b := 1 - r₀ - u)
      (c := u ^ 2 * (u - 1) ^ 2 - r₀ ^ 2 * (r₀ - 1) ^ 2) (by positivity) (by
        dsimp [B]; rw [mul_pow, mul_pow, Real.sq_sqrt h12r.le, Real.sq_sqrt hr0.le,
          poly_factor_catenary]
        have h1 := mul_le_mul (by linarith : (1 - 2 * r₀) / 2 ≤ u - r₀)
          (by nlinarith : (1 / 2 : ℝ) * r₀ ≤ u * (1 - u) + r₀ * (1 - r₀))
          (by positivity) (by linarith)
        nlinarith [h1, mul_nonneg h12r.le (mul_nonneg hr0.le hdc.le)])
    exact le_add_of_nonneg_of_le (by positivity) ((one_div_le_one_div_of_le (by positivity)
      ((show (1 / 8 : ℝ) * B * √r₀ * √(1 - r₀ - u) ≤
        (1 / 2) * ((1 / 4 : ℝ) * B * √r₀ * √(1 - r₀ - u)) by linarith).trans
        (mul_le_mul hu_gt_half.le hs (by positivity) hu_pos.le))).trans_eq
      (by dsimp [B]; simp only [one_div, mul_inv, inv_inv]; ring))
private def catenaryLowerBound (r₀ : ℝ) : ℝ := (1 - r₀) * Real.arctan (√(r₀ - r₀ ^ 2) / r₀)
private def catenaryUpperBound (r₀ : ℝ) : ℝ :=
  (1 - r₀) / √((1 - √r₀ - r₀) * (1 - √r₀)) * (Real.pi / 2) + 20 * (1 - r₀) * √r₀ / √(1 - 2 * r₀)
private lemma catenary_upper_integral_bound {r₀ a b' : ℝ} (hr0 : 0 < r₀) (hr0_small : r₀ < 1 / 16)
    (hr0_lt_a : r₀ < a) (ha_lt_b' : a < b') (hb'_lt : b' < 1 - r₀) :
    (∫ u in a..b', catIntegrand r₀ u) ≤
      (1 / √((1 - √r₀ - r₀) * (1 - √r₀))) * (r₀⁻¹ * (Real.pi / 2)) +
        20 / (√(1 - 2 * r₀) * √r₀) := by
  have h12r : 0 < 1 - 2 * r₀ := (by linarith); set c₁ := 1 / √((1 - √r₀ - r₀) * (1 - √r₀))
  set c₂ := 4 / √(1 - 2 * r₀); set c₃ := 8 / (√(1 - 2 * r₀) * √r₀)
  let f₁ : ℝ → ℝ := fun u ↦ 1 / (u * √(u ^ 2 - r₀ ^ 2))
  let f₂ : ℝ → ℝ := fun u ↦ 1 / u ^ 2; let f₃ : ℝ → ℝ := fun u ↦ 1 / √(1 - r₀ - u)
  let ii : ∀ {x y : ℝ} {f : ℝ → ℝ}, x ≤ y → ContinuousOn f (Icc x y) →
      IntervalIntegrable f volume x y := fun hxy hf ↦ hf.intervalIntegrable_of_Icc hxy
  set m := min b' (max a (√r₀))
  have ham : a ≤ m := le_min ha_lt_b'.le (le_max_left _ _); have hmb : m ≤ b' := min_le_left _ _
  have cg1 := continuousOn_catIntegrand hr0 hr0_lt_a (hmb.trans_lt hb'_lt)
  have cg2 := continuousOn_catIntegrand hr0 (hr0_lt_a.trans_le ham) hb'_lt
  have cf1 := continuousOn_inv_mul_sqrt_sub_sq (b := b') hr0 hr0_lt_a
  have cf3 := continuousOn_inv_sqrt_const_sub (a := a) (c := 1 - r₀) hb'_lt
  have hint_am : (∫ u in a..m, catIntegrand r₀ u) ≤ c₁ * (∫ u in a..m, f₁ u) := by
    rcases lt_or_ge a (√r₀) with ha_sq | ha_ge_sq
    · rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on ham (ii ham cg1)
        ((ii ham (cf1.mono (Icc_subset_Icc_right hmb))).const_mul c₁) fun u hu ↦
          catenary_g_le_left hr0 hr0_small (hr0_lt_a.trans_le hu.1)
            (hu.2.trans ((min_le_right b' (max a (√r₀))).trans_eq (max_eq_right ha_sq.le)))
    · have ham_eq : a = m :=
        le_antisymm ham ((min_le_right b' (max a (√r₀))).trans_eq (max_eq_left ha_ge_sq))
      rw [← ham_eq, intervalIntegral.integral_same, intervalIntegral.integral_same, mul_zero]
  have hint_mb : (∫ u in m..b', catIntegrand r₀ u) ≤ c₂ * (√r₀)⁻¹ + c₃ * (∫ u in m..b', f₃ u) := by
    rcases le_or_gt b' (√r₀) with hb'_sq | hb'_gt_sq
    · have hmb_eq : m = b' := min_eq_left (hb'_sq.trans (le_max_right a (√r₀)))
      rw [hmb_eq, intervalIntegral.integral_same, intervalIntegral.integral_same, mul_zero]
      positivity
    · have cf2 := continuousOn_inv_sq (b := b') (hr0.trans (hr0_lt_a.trans_le ham))
      have cf3b := cf3.mono (Icc_subset_Icc_left ham)
      have hsq_le_m : √r₀ ≤ m := le_min hb'_gt_sq.le (le_max_right a (√r₀))
      have hmono_mb : (∫ u in m..b', catIntegrand r₀ u) ≤
          c₂ * (∫ u in m..b', f₂ u) + c₃ * (∫ u in m..b', f₃ u) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add ((ii hmb cf2).const_mul c₂) ((ii hmb cf3b).const_mul c₃)]
        exact intervalIntegral.integral_mono_on hmb (ii hmb cg2)
          (((ii hmb cf2).const_mul c₂).add ((ii hmb cf3b).const_mul c₃)) fun u hu ↦
            catenary_g_le_right hr0 hr0_small (hsq_le_m.trans hu.1) (hu.2.trans_lt hb'_lt)
      have hftc2 : (∫ u in m..b', f₂ u) ≤ (√r₀)⁻¹ := by
        rw [integral_one_div_sq (hr0.trans (hr0_lt_a.trans_le ham)) hmb]
        linarith [inv_anti₀ (Real.sqrt_pos.mpr hr0) hsq_le_m,
          inv_pos.mpr (hr0.trans (hr0_lt_a.trans ha_lt_b'))]
      have : 0 ≤ c₂ := (by positivity); nlinarith
  have hftc1 : (∫ u in a..b', f₁ u) ≤ r₀⁻¹ * (Real.pi / 2) := by
    rw [integral_one_div_mul_sqrt_sub_sq hr0 hr0_lt_a ha_lt_b'.le]
    have := (Real.arctan_lt_pi_div_two (√(b' ^ 2 - r₀ ^ 2) / r₀)).le
    have : 0 ≤ Real.arctan (√(a ^ 2 - r₀ ^ 2) / r₀) :=
      Real.arctan_zero ▸ Real.arctan_mono (div_nonneg (Real.sqrt_nonneg _) hr0.le)
    nlinarith [inv_nonneg.mpr hr0.le]
  have hftc3 : (∫ u in a..b', f₃ u) ≤ 2 := by
    rw [integral_one_div_sqrt_const_sub hb'_lt ha_lt_b'.le]
    have : √(1 - r₀ - a) ≤ 1 := (Real.sqrt_le_sqrt (by linarith)).trans_eq Real.sqrt_one
    linarith [Real.sqrt_nonneg (1 - r₀ - b')]
  have hcomb : c₂ * (√r₀)⁻¹ + c₃ * 2 = 20 / (√(1 - 2 * r₀) * √r₀) := by
    dsimp [c₂, c₃]; field_simp [(Real.sqrt_pos.mpr h12r).ne', (Real.sqrt_pos.mpr hr0).ne']; ring
  have hadd_g := intervalIntegral.integral_add_adjacent_intervals (ii ham cg1) (ii hmb cg2)
  have hadd_f1 := intervalIntegral.integral_add_adjacent_intervals
    (ii ham (cf1.mono (Icc_subset_Icc_right hmb))) (ii hmb (cf1.mono (Icc_subset_Icc_left ham)))
  have hadd_f3 := intervalIntegral.integral_add_adjacent_intervals
    (ii ham (cf3.mono (Icc_subset_Icc_right hmb))) (ii hmb (cf3.mono (Icc_subset_Icc_left ham)))
  have hc1 : 0 ≤ c₁ := (by positivity); have hc3 : 0 ≤ c₃ := (by positivity)
  nlinarith [show (0 : ℝ) ≤ ∫ u in a..m, f₃ u from
      intervalIntegral.integral_nonneg ham fun x hx ↦ by
        have : 0 ≤ 1 - r₀ - x := by linarith [hx.2, hmb, hb'_lt]
        dsimp [f₃]; positivity,
    show (0 : ℝ) ≤ ∫ u in m..b', f₁ u from intervalIntegral.integral_nonneg hmb fun u hu ↦ by
      have : 0 < u := hr0.trans (hr0_lt_a.trans_le (ham.trans hu.1))
      have : 0 < u ^ 2 - r₀ ^ 2 := (by nlinarith [hr0_lt_a.trans_le (ham.trans hu.1)])
      dsimp [f₁]; positivity]
private lemma catenary_passage_time_bounds {r₀ s b : ℝ} (hr0 : 0 < r₀) (hr0_small : r₀ < 1 / 16)
    (hs_mem : s ∈ Ioc 0 (catenaryHalfPeriod r₀)) (hb_eq : maxCatenarySol r₀ s = b)
    (hb_ge : √r₀ ≤ b) (hb_le : b ≤ 1 - r₀) :
    catenaryLowerBound r₀ ≤ s ∧ s ≤ catenaryUpperBound r₀ := by
  have hr0_half : r₀ < 1 / 2 := (by linarith); have hsq_q := sqrt_r0_lt_quarter hr0 hr0_small
  have hr0_lt_sqrt : r₀ < √r₀ :=
    (Real.sqrt_sq hr0.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg r₀) (by nlinarith))
  have hcont := continuous_maxCatenarySol_of_mem_Ioo hr0 (by linarith)
  have hmono := strictMonoOn_catenary_halfPeriod hr0 hr0_half
  obtain ⟨hhs_pos, _, _, _, _⟩ := catenaryPeriod_spec hr0 (by linarith) hr0_half.ne
  have hquad_sub : ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → ε₁ < ε₂ → ε₂ ≤ catenaryHalfPeriod r₀ →
      (ε₂ - ε₁) / (r₀ * (1 - r₀)) =
        ∫ u in maxCatenarySol r₀ ε₁..maxCatenarySol r₀ ε₂, catIntegrand r₀ u :=
    fun ε₁ ε₂ hε₁ h12 h2h ↦ by
      have hivp := isCatenaryIVP_maxCatenarySol hr0 (by linarith); rw [maxCatenaryDomain_eq,
        (isGlobalPowerIVP_of_mem_Ioo_zero_one zero_lt_one hr0 (by linarith)).2] at hivp
      have hq := (power_quadrature_of_deriv_pos isOpen_univ isPreconnected_univ
        (isPowerCatenaryIVP_one_iff.mpr hivp) h12.le (subset_univ _) fun t ht ↦
          catenary_interior_deriv_pos_on_halfPeriod hr0 hr0_half t
            ⟨hε₁.trans ht.1, ht.2.trans_le h2h⟩).symm
      rw [Real.rpow_one, abs_of_neg (sub_neg.mpr (by linarith : r₀ < 1)), neg_sub] at hq
      have hsq_eq : (1 - r₀) ^ (2 * (1 : ℝ)) = (r₀ - 1) ^ 2 := by rw [mul_one, Real.rpow_two]; ring
      simpa only [catIntegrand, abs_sub_one_rpow_two, hsq_eq] using hq
  have hscale : 0 < r₀ * (1 - r₀) := mul_pos hr0 (by linarith)
  have hid0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds
  have hr0_lt : ∀ {ε : ℝ}, 0 < ε → ε < s → r₀ < maxCatenarySol r₀ ε := fun hε1 hε2 ↦ by
    simpa only [maxCatenarySol_zero] using
      hmono ⟨le_rfl, hhs_pos.le⟩ ⟨hε1.le, hε2.le.trans hs_mem.2⟩ hε1
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht_icc, ht_eq⟩ := intermediate_value_Icc hs_mem.1.le hcont.continuousOn
      (by rw [maxCatenarySol_zero, hb_eq]; exact ⟨hr0_lt_sqrt.le, hb_ge⟩)
    have ht_pos : 0 < t :=
      lt_of_le_of_ne ht_icc.1 fun h ↦ by rw [← h, maxCatenarySol_zero] at ht_eq; linarith
    have hr_tend : Tendsto (maxCatenarySol r₀) (𝓝[>] (0 : ℝ)) (𝓝 r₀) := by
      have h0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [maxCatenarySol_zero] at h0
    refine le_trans (le_of_tendsto_of_tendsto (by
      have harg0 : Tendsto (fun x : ℝ ↦ √(maxCatenarySol r₀ x ^ 2 - r₀ ^ 2) / r₀)
          (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        ((((hr_tend.pow 2).sub (tendsto_const_nhds (x := r₀ ^ 2))).sqrt).div_const r₀).trans_eq
          (congrArg 𝓝 (by simp))
      simpa only [catenaryLowerBound, Function.comp_def, sub_self, Real.sqrt_zero, zero_div,
        Real.arctan_zero, sub_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.sub
          ((Real.continuous_arctan.tendsto 0).comp harg0)))
      (((tendsto_const_nhds (x := t)).sub hid0).trans_eq (by rw [sub_zero])) ?_) ht_icc.2
    filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε hε
    have hr0_lt_a := hr0_lt hε.1 (hε.2.trans_le ht_icc.2); set a := maxCatenarySol r₀ ε
    have ha_lt_sqrt : a < √r₀ := by
      simpa only [ht_eq] using hmono
        ⟨hε.1.le, hε.2.le.trans (ht_icc.2.trans hs_mem.2)⟩ ⟨ht_icc.1, ht_icc.2.trans hs_mem.2⟩ hε.2
    have h4 := (le_div_iff₀ hscale).mp ((intervalIntegral.integral_mono_on ha_lt_sqrt.le
      ((continuousOn_inv_mul_sqrt_sub_sq hr0 hr0_lt_a).intervalIntegrable_of_Icc ha_lt_sqrt.le)
      ((continuousOn_catIntegrand hr0 hr0_lt_a (by linarith)).intervalIntegrable_of_Icc
        ha_lt_sqrt.le) fun u hu ↦ one_div_le_one_div_of_le (mul_pos (hr0.trans
        (hr0_lt_a.trans_le hu.1)) (Real.sqrt_pos.mpr (catenary_rad_pos hr0 (hr0_lt_a.trans_le hu.1)
        (by linarith [hu.2])))) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
          have hu_gt := hr0_lt_a.trans_le hu.1; rw [poly_factor_catenary]
          have := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : 1 - u - r₀ ≤ 1)
            (sub_nonneg.mpr hu_gt.le)) (by nlinarith : u * (1 - u) + r₀ * (1 - r₀) ≤ u + r₀)
            (by nlinarith [hu_gt, hu.2] : 0 ≤ u * (1 - u) + r₀ * (1 - r₀))
            (mul_nonneg (sub_nonneg.mpr hu_gt.le) zero_le_one)
          linarith [show (u - r₀) * 1 * (u + r₀) = u ^ 2 - r₀ ^ 2 by ring]))
        (hr0.trans (hr0_lt_a.trans_le hu.1)).le)).trans_eq
      ((ht_eq ▸ hquad_sub ε t hε.1 hε.2 (ht_icc.2.trans hs_mem.2)).symm))
    rw [integral_one_div_mul_sqrt_sub_sq hr0 hr0_lt_a ha_lt_sqrt.le, Real.sq_sqrt hr0.le,
      ← mul_sub, mul_comm (r₀⁻¹), mul_assoc (Real.arctan _ - _), ← mul_assoc r₀⁻¹ r₀,
      inv_mul_cancel₀ hr0.ne', one_mul] at h4
    linarith
  · refine le_of_tendsto_of_tendsto (((tendsto_const_nhds (x := s)).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hid0)).trans_eq (by simp)) tendsto_const_nhds ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hs_mem.1)] with ε hε
    have hε_s : ε < s := hε.2.trans (half_lt_self hs_mem.1)
    have hb'_lt : maxCatenarySol r₀ (s - ε) < 1 - r₀ := ((hb_eq ▸ hmono (a := s - ε) (b := s)
      ⟨by linarith [hε.1], by linarith [hε.1, hs_mem.2]⟩ ⟨hs_mem.1.le, hs_mem.2⟩
      (by linarith [hε.1]) : maxCatenarySol r₀ (s - ε) < b)).trans_le hb_le
    have hmul := (div_le_iff₀ hscale).mp (((show s - 2 * ε = s - ε - ε by ring) ▸
      hquad_sub ε (s - ε) hε.1 (by linarith [hε.2]) (by linarith [hε.1, hs_mem.2])).le.trans
      (catenary_upper_integral_bound hr0 hr0_small (hr0_lt hε.1 (by linarith [hε.2]))
        (hmono ⟨hε.1.le, by linarith [hε_s, hs_mem.2]⟩
          ⟨by linarith [hε_s], by linarith [hε.1, hs_mem.2]⟩ (by linarith [hε.2])) hb'_lt))
    have hub_eq : ((1 / √((1 - √r₀ - r₀) * (1 - √r₀))) * (r₀⁻¹ * (Real.pi / 2)) +
        20 / (√(1 - 2 * r₀) * √r₀)) * (r₀ * (1 - r₀)) = catenaryUpperBound r₀ := by
      unfold catenaryUpperBound; rw [add_mul]; congr 1
      · field_simp [hr0.ne']
      · have hsq1 : (√r₀) ^ 2 = r₀ := Real.sq_sqrt hr0.le
        field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < 1 - 2 * r₀)).ne',
          (Real.sqrt_pos.mpr hr0).ne']
        nlinarith
    linarith
private lemma tendsto_catenary_passage_bounds_zero :
    Tendsto catenaryLowerBound (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) ∧
      Tendsto catenaryUpperBound (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) := by
  have hid0 : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsqrt0 : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (Real.sqrt_zero ▸ (Real.continuous_sqrt.tendsto 0)).mono_left nhdsWithin_le_nhds
  have h1r : Tendsto (fun r₀ : ℝ ↦ 1 - r₀) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hid0).trans_eq (by norm_num)
  have hsub1 : Tendsto (fun r₀ : ℝ ↦ 1 - √r₀) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hsqrt0).trans_eq (by norm_num)
  have harg : Tendsto (fun r₀ : ℝ ↦ √(r₀ - r₀ ^ 2) / r₀) (𝓝[>] (0 : ℝ)) atTop :=
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_atTop_add_const_right _ (-1) tendsto_inv_nhdsGT_zero)).congr'
      (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun r₀ hr0 ↦ by
        dsimp [Function.comp_def]; rw [← sub_eq_add_neg, ← Real.sqrt_eq_rpow,
          show r₀ - r₀ ^ 2 = r₀ ^ 2 * (r₀⁻¹ - 1) by field_simp [hr0.1.ne'],
          Real.sqrt_mul (sq_nonneg r₀), Real.sqrt_sq hr0.1.le]; field_simp [hr0.1.ne']))
  have hden1 : Tendsto (fun r₀ : ℝ ↦ √((1 - √r₀ - r₀) * (1 - √r₀))) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    ((Real.continuous_sqrt.tendsto 1).comp
      (((hsub1.sub hid0).mul hsub1).trans_eq (by norm_num))).trans_eq (congrArg 𝓝 Real.sqrt_one)
  have hden2 : Tendsto (fun r₀ : ℝ ↦ √(1 - 2 * r₀)) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    ((Real.continuous_sqrt.tendsto 1).comp (((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hid0)).trans_eq (by norm_num))).trans_eq
        (congrArg 𝓝 Real.sqrt_one)
  refine ⟨by unfold catenaryLowerBound; simpa only [Function.comp_def, one_mul] using
      h1r.mul ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg),
    by unfold catenaryUpperBound; simpa only [Pi.div_apply, Pi.mul_apply, Pi.add_apply,
      div_one, one_mul, mul_zero, zero_div, add_zero] using
        ((h1r.div hden1 one_ne_zero).mul_const (Real.pi / 2)).add
          ((((tendsto_const_nhds (x := (20 : ℝ))).mul h1r).mul hsqrt0).div hden2 one_ne_zero)⟩
private lemma tendsto_one_sub_nhdsLT_one :
    Tendsto (fun r₀ : ℝ ↦ 1 - r₀) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr
  ⟨((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_id : Tendsto id (𝓝 (1 : ℝ)) (𝓝 1)).mono_left
      nhdsWithin_le_nhds)).trans_eq (by norm_num),
    Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun _ hr0 ↦ sub_pos.mpr hr0.2⟩
/-- **Asymptotic half-period and period limits at the boundary** (Theorem `\label{t1}`(3)). -/
theorem tendsto_catenaryHalfPeriod_zero_and_one :
    Tendsto catenaryHalfPeriod (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) ∧
      Tendsto catenaryPeriod (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) ∧
      Tendsto catenaryHalfPeriod (𝓝[<] (1 : ℝ)) (𝓝 (Real.pi / 2)) ∧
      Tendsto catenaryPeriod (𝓝[<] (1 : ℝ)) (𝓝 Real.pi) := by
  obtain ⟨hlow_tend, hup_tend⟩ := tendsto_catenary_passage_bounds_zero
  have hbnds : ∀ᶠ r₀ in 𝓝[>] (0 : ℝ), catenaryLowerBound r₀ ≤ catenaryHalfPeriod r₀ ∧
        catenaryHalfPeriod r₀ ≤ catenaryUpperBound r₀ := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16)] with r₀ hr0
    obtain ⟨hhs_pos, _, _, _, hshift⟩ :=
      catenaryPeriod_spec hr0.1 (by linarith [hr0.2]) (by linarith [hr0.2])
    exact catenary_passage_time_bounds hr0.1 hr0.2 ⟨hhs_pos, le_rfl⟩
      (by simpa [maxCatenarySol_zero] using hshift 0)
      (by linarith [sqrt_r0_lt_quarter hr0.1 hr0.2, hr0.2]) le_rfl
  have hhalf_zero := tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend hup_tend
    (hbnds.mono fun _ h ↦ h.1) (hbnds.mono fun _ h ↦ h.2)
  have hper_of : ∀ {f : Filter ℝ}, Tendsto catenaryHalfPeriod f (𝓝 (Real.pi / 2)) →
      Tendsto catenaryPeriod f (𝓝 Real.pi) := fun h ↦ by
    simpa [catenaryHalfPeriod, mul_div_cancel₀ _ (two_ne_zero' ℝ)] using h.const_mul 2
  have hhalf_one : Tendsto catenaryHalfPeriod (𝓝[<] (1 : ℝ)) (𝓝 (Real.pi / 2)) :=
    (hhalf_zero.comp tendsto_one_sub_nhdsLT_one).congr'
      (Filter.Eventually.mono (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)) fun _ hr0 ↦
        (catenaryHalfPeriod_symm (by linarith [hr0.1]) hr0.2 (by linarith [hr0.1])).1)
  exact ⟨hhalf_zero, hper_of hhalf_zero, hhalf_one, hper_of hhalf_one⟩
private lemma exists_catenary_branch_zero {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ s₁ : ℝ → ℝ, (∀ᶠ r₀ in 𝓝[>] (0 : ℝ),
        s₁ r₀ ∈ Ioo 0 (catenaryHalfPeriod r₀) ∧ maxCatenarySol r₀ (s₁ r₀) = u) ∧
      Tendsto s₁ (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) := by
  obtain ⟨hlow_tend, hup_tend⟩ := tendsto_catenary_passage_bounds_zero
  let P : ℝ → ℝ → Prop := fun r₀ s ↦ s ∈ Ioo 0 (catenaryHalfPeriod r₀) ∧ maxCatenarySol r₀ s = u
  let s₁ : ℝ → ℝ := fun r₀ ↦ let := Classical.dec (∃ s, P r₀ s)
    if h : ∃ s, P r₀ s then Classical.choose h else Real.pi / 2
  have hs₁_spec : ∀ᶠ r₀ in 𝓝[>] (0 : ℝ), P r₀ (s₁ r₀) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hu.1 (sub_pos.mpr hu.2))] with r₀ hr0
    have hr0_u : r₀ < u := hr0.2.trans_le (min_le_left _ _)
    have hr0_1u : r₀ < 1 - u := hr0.2.trans_le (min_le_right _ _)
    obtain ⟨hhs_pos, _, _, _, hshift⟩ :=
      catenaryPeriod_spec hr0.1 (by linarith [hu.2]) (by linarith [hu.1])
    have h1 : maxCatenarySol r₀ (catenaryHalfPeriod r₀) = 1 - r₀ := by
      simpa [maxCatenarySol_zero] using hshift 0
    obtain ⟨s, hs_icc, hs_eq⟩ := intermediate_value_Icc hhs_pos.le
      (continuous_maxCatenarySol_of_mem_Ioo hr0.1 (by linarith [hu.2])).continuousOn
      (by rw [maxCatenarySol_zero, h1]; exact ⟨hr0_u.le, by linarith⟩)
    have hex : ∃ s, P r₀ s := ⟨s, ⟨⟨lt_of_le_of_ne hs_icc.1 fun h ↦ by
        rw [← h, maxCatenarySol_zero] at hs_eq; linarith,
      lt_of_le_of_ne hs_icc.2 fun h ↦ by rw [h, h1] at hs_eq; linarith⟩, hs_eq⟩⟩
    dsimp [s₁]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
  have hb : ∀ᶠ r₀ in 𝓝[>] (0 : ℝ),
      catenaryLowerBound r₀ ≤ s₁ r₀ ∧ s₁ r₀ ≤ catenaryUpperBound r₀ := by
    filter_upwards [hs₁_spec, Ioo_mem_nhdsGT (lt_min (sq_pos_of_pos hu.1)
      (lt_min (sub_pos.mpr hu.2) (by norm_num : (0 : ℝ) < 1 / 16)))] with r₀ hP hr0
    exact catenary_passage_time_bounds hr0.1
      (hr0.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))) ⟨hP.1.1, hP.1.2.le⟩ hP.2
      ((Real.sqrt_le_sqrt (hr0.2.trans_le (min_le_left _ _)).le).trans_eq (Real.sqrt_sq hu.1.le))
      (by linarith [hr0.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))])
  exact ⟨s₁, hs₁_spec, tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend hup_tend
    (hb.mono fun _ h ↦ h.1) (hb.mono fun _ h ↦ h.2)⟩
/-- **Boundary double-covering convergence of circle catenaries** (Theorem `\label{t1}`(3)). -/
theorem catenary_boundary_segment_convergence :
    (∀ a b : ℝ, Icc a b ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2) →
      ∀ ε > 0, ∀ᶠ r₀ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc a b, |maxCatenarySol r₀ s| < ε) ∧
    (∀ u ∈ Ioo (0 : ℝ) 1, ∃ s₁ s₂ : ℝ → ℝ,
      (∀ᶠ r₀ in 𝓝[>] (0 : ℝ), s₁ r₀ ∈ Ioo 0 (catenaryHalfPeriod r₀) ∧
        s₂ r₀ ∈ Ioo (catenaryHalfPeriod r₀) (catenaryPeriod r₀) ∧
        maxCatenarySol r₀ (s₁ r₀) = u ∧ maxCatenarySol r₀ (s₂ r₀) = u) ∧
      Tendsto s₁ (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) ∧ Tendsto s₂ (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) ∧
      Tendsto (fun r₀ ↦ nonparamCurve (maxCatenarySol r₀) (s₁ r₀))
        (𝓝[>] (0 : ℝ)) (𝓝 (polarCoords u (Real.pi / 2))) ∧
      Tendsto (fun r₀ ↦ nonparamCurve (maxCatenarySol r₀) (s₂ r₀))
        (𝓝[>] (0 : ℝ)) (𝓝 (polarCoords u (Real.pi / 2))) ∧
      Tendsto (fun r₀ ↦ nonparamCurve (maxCatenarySol r₀) (-s₁ r₀))
        (𝓝[>] (0 : ℝ)) (𝓝 (polarCoords u (-(Real.pi / 2)))) ∧
      Tendsto (fun r₀ ↦ nonparamCurve (maxCatenarySol r₀) (-s₂ r₀))
        (𝓝[>] (0 : ℝ)) (𝓝 (polarCoords u (-(Real.pi / 2))))) ∧
    (∀ u ∈ Ioo (0 : ℝ) 1, ∃ t₁ t₂ : ℝ → ℝ,
      (∀ᶠ r₀ in 𝓝[<] (1 : ℝ), t₁ r₀ ∈ Ioo 0 (catenaryHalfPeriod r₀) ∧
        t₂ r₀ ∈ Ioo (catenaryHalfPeriod r₀) (catenaryPeriod r₀) ∧
        maxCatenarySol r₀ (t₁ r₀) = u ∧ maxCatenarySol r₀ (t₂ r₀) = u) ∧
      Tendsto t₁ (𝓝[<] (1 : ℝ)) (𝓝 0) ∧ Tendsto t₂ (𝓝[<] (1 : ℝ)) (𝓝 Real.pi) ∧
      Tendsto (fun r₀ ↦ nonparamCurve (maxCatenarySol r₀) (t₁ r₀))
        (𝓝[<] (1 : ℝ)) (𝓝 (polarCoords u 0)) ∧
      Tendsto (fun r₀ ↦ nonparamCurve (maxCatenarySol r₀) (-t₁ r₀))
        (𝓝[<] (1 : ℝ)) (𝓝 (polarCoords u 0)) ∧
      Tendsto (fun r₀ ↦ nonparamCurve (maxCatenarySol r₀) (t₂ r₀))
        (𝓝[<] (1 : ℝ)) (𝓝 (polarCoords u Real.pi)) ∧
      Tendsto (fun r₀ ↦ nonparamCurve (maxCatenarySol r₀) (-t₂ r₀))
        (𝓝[<] (1 : ℝ)) (𝓝 (polarCoords u Real.pi))) := by
  obtain ⟨_, hper0, hhalf1, _⟩ := tendsto_catenaryHalfPeriod_zero_and_one
  have hcurve : ∀ {f : Filter ℝ} {g : ℝ → ℝ} {u θ : ℝ},
      (∀ᶠ r₀ in f, maxCatenarySol r₀ (g r₀) = u) → Tendsto g f (𝓝 θ) →
      Tendsto (fun r₀ ↦ nonparamCurve (maxCatenarySol r₀) (g r₀)) f (𝓝 (polarCoords u θ)) ∧
        Tendsto (fun r₀ ↦ nonparamCurve (maxCatenarySol r₀) (-g r₀)) f
          (𝓝 (polarCoords u (-θ))) := fun {f g u θ} hev hgt ↦
    ⟨by simpa only [Function.comp_def, polarMap_apply, nonparamCurve_apply] using
        (continuous_polarMap.tendsto (u, θ)).comp (((tendsto_const_nhds.congr'
          (hev.mono fun _ h ↦ h.symm)).prodMk hgt).trans_eq nhds_prod_eq.symm),
     by simpa only [Function.comp_def, polarMap_apply, nonparamCurve_apply] using
        (continuous_polarMap.tendsto (u, -θ)).comp (((tendsto_const_nhds.congr'
          (hev.mono fun _ h ↦ by
            rw [maxCatenarySol_eq, maxPowerSol_neg, ← maxCatenarySol_eq, h])).prodMk
              hgt.neg).trans_eq nhds_prod_eq.symm)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab ε hε; rcases lt_or_ge b a with hba | hab_le
    · exact Filter.Eventually.of_forall fun _ s hs ↦ False.elim (hba.not_ge (hs.1.trans hs.2))
    · obtain ⟨s₁, hs₁_spec, hs₁_tend⟩ := exists_catenary_branch_zero (u := min (ε / 2) (1 / 4))
        ⟨lt_min (half_pos hε) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
      filter_upwards [hs₁_spec, hs₁_tend.eventually (lt_mem_nhds
        (max_lt (abs_lt.mpr (hab ⟨le_rfl, hab_le⟩)) (abs_lt.mpr (hab ⟨hab_le, le_rfl⟩)))),
        Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with r₀ hP hM_lt hr0 s hs
      have habs_le : |s| ≤ s₁ r₀ := (abs_le.mpr
        ⟨by linarith [hs.1, neg_abs_le a, le_max_left (|a|) (|b|)],
         by linarith [hs.2, le_abs_self b, le_max_right (|a|) (|b|)]⟩).trans hM_lt.le
      have habs_eq : maxCatenarySol r₀ |s| = maxCatenarySol r₀ s := by
        simp only [maxCatenarySol_eq]
        rcases le_total 0 s with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, maxPowerSol_neg, h]
      have hpos_val : 0 < maxCatenarySol r₀ s := by
        rw [maxCatenarySol_eq]; exact (maxPowerSol_mem_Ioo_zero_one (α := 1) hr0.1
          (by linarith [hr0.2]) ((isGlobalPowerIVP_of_mem_Ioo_zero_one zero_lt_one hr0.1
            (by linarith [hr0.2])).2 ▸ mem_univ s)).1
      rw [abs_of_pos hpos_val, ← habs_eq]
      exact (((strictMonoOn_catenary_halfPeriod hr0.1 (by linarith [hr0.2])).monotoneOn
        ⟨abs_nonneg s, habs_le.trans hP.1.2.le⟩ ⟨hP.1.1.le, hP.1.2.le⟩ habs_le).trans_eq
        hP.2).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
  · intro u hu; obtain ⟨s₁, hs₁_spec, hs₁_tend⟩ := exists_catenary_branch_zero hu
    let s₂ : ℝ → ℝ := fun r₀ ↦ catenaryPeriod r₀ - s₁ r₀
    have hs₂_spec : ∀ᶠ r₀ in 𝓝[>] (0 : ℝ), s₁ r₀ ∈ Ioo 0 (catenaryHalfPeriod r₀) ∧
        s₂ r₀ ∈ Ioo (catenaryHalfPeriod r₀) (catenaryPeriod r₀) ∧
        maxCatenarySol r₀ (s₁ r₀) = u ∧ maxCatenarySol r₀ (s₂ r₀) = u := by
      filter_upwards [hs₁_spec, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with r₀ hP hr0
      obtain ⟨_, _, hper, _, _⟩ :=
        catenaryPeriod_spec hr0.1 (by linarith [hr0.2]) (by linarith [hr0.2])
      exact ⟨hP.1, ⟨by dsimp [s₂]; linarith [hP.1.2], by dsimp [s₂]; linarith [hP.1.1]⟩, hP.2,
        by dsimp [s₂]; rw [sub_eq_neg_add, hper (-s₁ r₀), maxCatenarySol_eq, maxPowerSol_neg,
          ← maxCatenarySol_eq, hP.2]⟩
    have hs₂_tend := (hper0.sub hs₁_tend).trans_eq
      (congrArg 𝓝 (show Real.pi - Real.pi / 2 = Real.pi / 2 by ring))
    obtain ⟨hc1a, hc1b⟩ := hcurve (hs₁_spec.mono fun _ h ↦ h.2) hs₁_tend
    obtain ⟨hc2a, hc2b⟩ := hcurve (hs₂_spec.mono fun _ h ↦ h.2.2.2) hs₂_tend
    exact ⟨s₁, s₂, hs₂_spec, hs₁_tend, hs₂_tend, hc1a, hc2a, hc1b, hc2b⟩
  · intro u hu; obtain ⟨s₁, hs₁_spec, hs₁_tend⟩ := exists_catenary_branch_zero hu
    let t₁ : ℝ → ℝ := fun r₀ ↦ catenaryHalfPeriod r₀ - s₁ (1 - r₀)
    let t₂ : ℝ → ℝ := fun r₀ ↦ catenaryHalfPeriod r₀ + s₁ (1 - r₀)
    have ht_spec : ∀ᶠ r₀ in 𝓝[<] (1 : ℝ), t₁ r₀ ∈ Ioo 0 (catenaryHalfPeriod r₀) ∧
        t₂ r₀ ∈ Ioo (catenaryHalfPeriod r₀) (catenaryPeriod r₀) ∧
        maxCatenarySol r₀ (t₁ r₀) = u ∧ maxCatenarySol r₀ (t₂ r₀) = u := by
      filter_upwards [tendsto_one_sub_nhdsLT_one.eventually hs₁_spec,
        Ioo_mem_nhdsLT (by norm_num : (3 / 4 : ℝ) < 1)] with r₀ hP hr0
      have hne : r₀ ≠ 1 / 2 := (by linarith [hr0.1])
      obtain ⟨_, hper_eq, _, _, hshift⟩ := catenaryPeriod_spec (by linarith [hr0.1]) hr0.2 hne
      obtain ⟨hhalf_eq, _⟩ := catenaryHalfPeriod_symm (by linarith [hr0.1]) hr0.2 hne
      have h1' := hshift (-s₁ (1 - r₀)); conv_rhs at h1' =>
        rw [maxCatenarySol_eq, maxPowerSol_neg, ← maxCatenarySol_eq]
      rw [show -s₁ (1 - r₀) + catenaryHalfPeriod r₀ = t₁ r₀ by dsimp [t₁]; ring, hP.2] at h1'
      exact ⟨⟨by dsimp [t₁]; linarith [hP.1.2, hhalf_eq], by dsimp [t₁]; linarith [hP.1.1]⟩,
        ⟨by dsimp [t₂]; linarith [hP.1.1], by dsimp [t₂]; linarith [hP.1.2, hhalf_eq, hper_eq]⟩,
        h1', by dsimp [t₂]; rw [add_comm, hshift]; exact hP.2⟩
    have hs₁_comp := hs₁_tend.comp tendsto_one_sub_nhdsLT_one
    have ht₁_tend := (hhalf1.sub hs₁_comp).trans_eq (congrArg 𝓝 (sub_self _))
    have ht₂_tend := (hhalf1.add hs₁_comp).trans_eq
      (congrArg 𝓝 (show Real.pi / 2 + Real.pi / 2 = Real.pi by ring))
    obtain ⟨hc1a, hc1b⟩ := hcurve (ht_spec.mono fun _ h ↦ h.2.2.1) ht₁_tend
    obtain ⟨hc2a, hc2b⟩ := hcurve (ht_spec.mono fun _ h ↦ h.2.2.2) ht₂_tend
    have hpi_eq : polarCoords u (-Real.pi) = polarCoords u Real.pi :=
      (polarCoords_eq_iff hu.1 hu.1).mpr ⟨rfl, (1 : ℤ), by push_cast; ring⟩
    exact ⟨t₁, t₂, ht_spec, ht₁_tend, ht₂_tend, hc1a, by simpa using hc1b, hc2a, hpi_eq ▸ hc2b⟩
end Papers.arxiv_2405_12947
