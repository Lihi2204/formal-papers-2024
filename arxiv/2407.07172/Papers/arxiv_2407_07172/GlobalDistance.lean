module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Z. Ali, Yu. L. Sachkov, "Lorentzian
   anti-de Sitter plane", arXiv:2407.07172v1, https://arxiv.org/abs/2407.07172v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07172.KillingAndIsometry
public import Papers.arxiv_2407_07172.OptimalSynthesis

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Global Lorentzian Distance Classification, Upper Boundary, and Erratum 4

Formalization of Sections 1.14–1.15 and 2.14–2.15 of A. Z. Ali and Yu. L. Sachkov,
"Lorentzian anti-de Sitter plane" (`arXiv:2407.07172v1`, Russian original), together with
the counterexample and sharp repair for the negative-`θ₁` above-upper-boundary length formula
(Erratum 4), the complete 5-region Lorentzian distance classification from `(0, 0)` and
between arbitrary points `(q₀, q₁)`, the repaired §1.10 optimal-existence characterization for
arbitrary `q₀`, and lower-boundary trajectory confinement (§1.11). All results are proved under
standard Lean axioms only.

## Main declarations

* Above upper boundary `φ₁ > π - arctan (sinh |θ₁|)` and Erratum 4 (§§1.14, 2.14):
  `Papers.arxiv_2407_07172.aboveUpperLength`, `aboveUpperEndTime`, `aboveUpperCurve`,
  `isLipFutureCausalCurveOn_aboveUpperCurve`, `curveELength_aboveUpperCurve`,
  `tendsto_aboveUpperLength_atTop`, `dist_eq_top_of_above_upperBoundary`,
  `curveELength_lt_top_of_isLipFutureCausalCurveOn`,
  `not_exists_optimal_curve_above_upperBoundary`, `paperAboveUpperLength`,
  `erratum_aboveUpper_neg_theta_length`
* Upper boundary `∂_+ C'` (§§1.15, 2.15):
  `Papers.arxiv_2407_07172.dist_eq_pi_of_upperBoundary`, `optimal_continuum_zero_pi`,
  `not_exists_pmpExtremal_upperBoundary_ne_zero`, `not_exists_optimal_curve_upperBoundary_ne_zero`
* Complete 5-region distance classification from `(0, 0)` and arbitrary `(q₀, q₁)` (§§1.9–1.18):
  `Papers.arxiv_2407_07172.cosh_fst_mul_cos_snd_adsBoost`,
  `cosh_fst_mul_cos_snd_adsReduceToOrigin`, `adsReduceToOrigin_conjugate`,
  `dist_conjugate_point`, `optimal_continuum_conjugate`,
  `dist_eq_zero_of_not_mem_reachableSet0`, `dist_ads_classification_origin`,
  `dist_ads_classification`
* Repaired §1.10 optimal-existence characterization and §1.11 lower-boundary confinement:
  `Papers.arxiv_2407_07172.adsReduceToOrigin_mem_expImage_iff`,
  `adsReduceToOrigin_mem_optimalExistenceSet_iff`, `exists_optimal_curve_origin_iff`,
  `exists_optimal_curve_iff_mem_optimalExistenceSet`,
  `erratum_paperOptimalSet_optimal_curve_counterexample`,
  `trajectory_mem_lowerBoundarySet_of_endpoint`

## Source correspondence

* `variantAli.tex`:
  - §§1.10, 2.10 (`L310–314, L1448–1495`): `adsReduceToOrigin_mem_expImage_iff`,
    `adsReduceToOrigin_mem_optimalExistenceSet_iff`, `exists_optimal_curve_origin_iff`,
    `exists_optimal_curve_iff_mem_optimalExistenceSet`,
    `erratum_paperOptimalSet_optimal_curve_counterexample`.
  - §§1.11, 2.11 (`L315–327, L1496–1522`): `trajectory_mem_lowerBoundarySet_of_endpoint`.
  - §§1.14, 2.14 (`L413–415, L1594–1712`): `aboveUpperCurve`, `aboveUpperLength`,
    `dist_eq_top_of_above_upperBoundary`, `not_exists_optimal_curve_above_upperBoundary`,
    and `erratum_aboveUpper_neg_theta_length`.
  - §§1.15, 2.15 (`L417–420, L1713–1740`): `dist_eq_pi_of_upperBoundary`,
    `optimal_continuum_zero_pi`, `not_exists_pmpExtremal_upperBoundary_ne_zero`,
    `not_exists_optimal_curve_upperBoundary_ne_zero`.
  - §§1.9–1.18 (`L301–479`): `dist_ads_classification_origin`, `dist_ads_classification`.

## Formalization Notes

* Erratum 4 (`variantAli.tex`, §2.14 `L1652, L1661–1673`): for `θ₁ < 0`, the second vertical
  segment at `L1652` writes `φ(t) = t / cosh(-α) + α / cosh(-α) - arctan(sinh(-α))`, which does
  not match `φ(α) = arctan(sinh α)` at `t = α` (off by `2 α / cosh α`), propagating an extra
  `-2 α / cosh α` term into `t₂ - t₁` at `L1668, L1673`. We disprove the literal formula at
  `q₁ = (-1 / 2, 4), α = 1` and establish the repaired `θ₁ < 0` length identity
  (`erratum_aboveUpper_neg_theta_length`).
-/

public section

open Filter Manifold MeasureTheory Set Topology TauCeti.Manifold
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

namespace Papers.arxiv_2407_07172

/-! ### 0. Auxiliary Calculus and Shift Helpers -/

private theorem strictMono_arctan_sinh : StrictMono (fun θ : ℝ ↦ Real.arctan (Real.sinh θ)) :=
  Real.arctan_strictMono.comp Real.sinh_strictMono

private theorem arctan_sinh_abs (θ : ℝ) :
    Real.arctan (Real.sinh |θ|) = |Real.arctan (Real.sinh θ)| := by
  rcases le_total 0 θ with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg]
    simpa only [Real.sinh_zero, Real.arctan_zero] using strictMono_arctan_sinh.monotone h
  · rw [abs_of_nonpos h, Real.sinh_neg, Real.arctan_neg, abs_of_nonpos]
    simpa only [Real.sinh_zero, Real.arctan_zero] using strictMono_arctan_sinh.monotone h

private theorem curveELength_eq_lintegral' {q u : ℝ → ℝ × ℝ} {t₀ t₁ : ℝ}
    (h : IsAdmissibleControlOn q u t₀ t₁) :
    Lorentzian.curveELength adsMetric q t₀ t₁ =
      ∫⁻ t in Icc t₀ t₁, ENNReal.ofReal (Real.sqrt ((u t).1 ^ 2 - (u t).2 ^ 2)) := by
  rw [Lorentzian.curveELength_def]
  refine lintegral_congr_ae ?_
  filter_upwards [((isAdmissibleControlOn_iff q u t₀ t₁).mp h).2.2] with t ⟨hd, _⟩
  have hv : curveVelocity 𝓘(ℝ, ℝ × ℝ) q t =
      (NormedSpace.fromTangentSpace (q t)).symm (controlField (u t) (q t)) :=
    (NormedSpace.fromTangentSpace (q t)).injective (by
      rw [NormedSpace.fromTangentSpace_apply, ContinuousLinearEquiv.apply_symm_apply,
        curveVelocity_eq_deriv, hd.deriv])
  rw [hv, adsMetric_controlField_self_neg]

private theorem ae_shift_add_const {P : ℝ → Prop} {t₀ t₁ : ℝ}
    (h : ∀ᵐ s ∂(volume.restrict (Icc t₀ t₁)), P s) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 (t₁ - t₀))), P (t + t₀) := by
  rw [ae_iff] at h ⊢
  rw [Measure.restrict_apply₀'] at h ⊢
  · have hpre : (fun t : ℝ ↦ t + t₀) ⁻¹' ({s | ¬ P s} ∩ Icc t₀ t₁) =
        {t | ¬ P (t + t₀)} ∩ Icc 0 (t₁ - t₀) := by
      ext t
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
    rw [← hpre, (measurePreserving_add_right (volume : Measure ℝ) t₀).measure_preimage
      (NullMeasurableSet.of_null h), h]
  · exact measurableSet_Icc.nullMeasurableSet
  · exact measurableSet_Icc.nullMeasurableSet

/-! ### 1. Points Above `∂_+ C'` and Erratum 4 (§§1.14, 2.14) -/

/-- Exact proper-time length `L(α) = (-2 arctan(sinh α) + φ₁ + arctan(sinh |θ₁|)) * cosh α`
of the 3-segment piecewise causal curve from `(0, 0)` to `q₁ = (θ₁, φ₁)` (§§1.14, 2.14). -/
def aboveUpperLength (q₁ : ℝ × ℝ) (α : ℝ) : ℝ :=
  (-2 * Real.arctan (Real.sinh α) + q₁.2 + Real.arctan (Real.sinh |q₁.1|)) * Real.cosh α

theorem aboveUpperLength_def : aboveUpperLength = fun q₁ α ↦
    (-2 * Real.arctan (Real.sinh α) + q₁.2 + Real.arctan (Real.sinh |q₁.1|)) *
      Real.cosh α := by rfl

@[simp] theorem aboveUpperLength_apply (q₁ : ℝ × ℝ) (α : ℝ) : aboveUpperLength q₁ α =
    (-2 * Real.arctan (Real.sinh α) + q₁.2 + Real.arctan (Real.sinh |q₁.1|)) *
      Real.cosh α := by rfl

/-- Total parameter duration `t₃(α) = α + L(α) + (α - |θ₁|)` of `aboveUpperCurve q₁ α`. -/
def aboveUpperEndTime (q₁ : ℝ × ℝ) (α : ℝ) : ℝ :=
  α + aboveUpperLength q₁ α + (α - |q₁.1|)

theorem aboveUpperEndTime_def : aboveUpperEndTime = fun q₁ α ↦
    α + aboveUpperLength q₁ α + (α - |q₁.1|) := by rfl

@[simp] theorem aboveUpperEndTime_apply (q₁ : ℝ × ℝ) (α : ℝ) :
    aboveUpperEndTime q₁ α = α + aboveUpperLength q₁ α + (α - |q₁.1|) := by rfl

/-- Three-segment piecewise admissible causal curve from `(0, 0)` to `q₁ = (θ₁, φ₁)` parameterized
by `α > |θ₁|` (§2.14, `L1596–1711`). -/
def aboveUpperCurve (q₁ : ℝ × ℝ) (α t : ℝ) : ℝ × ℝ :=
  let s : ℝ := if 0 ≤ q₁.1 then 1 else -1
  let t₂ : ℝ := α + aboveUpperLength q₁ α
  if t ≤ α then constControlCurve (0, 0) (1, s) t
  else if t ≤ t₂ then
    constControlCurve (s * α, Real.arctan (Real.sinh α)) (1, 0) (t - α)
  else
    constControlCurve
      (s * α, q₁.2 + Real.arctan (Real.sinh |q₁.1|) - Real.arctan (Real.sinh α)) (1, -s) (t - t₂)

theorem aboveUpperCurve_def (q₁ : ℝ × ℝ) (α : ℝ) : aboveUpperCurve q₁ α = fun t ↦
    let s : ℝ := if 0 ≤ q₁.1 then 1 else -1
    let t₂ : ℝ := α + aboveUpperLength q₁ α
    if t ≤ α then constControlCurve (0, 0) (1, s) t
    else if t ≤ t₂ then
      constControlCurve (s * α, Real.arctan (Real.sinh α)) (1, 0) (t - α)
    else constControlCurve
      (s * α, q₁.2 + Real.arctan (Real.sinh |q₁.1|) - Real.arctan (Real.sinh α))
      (1, -s) (t - t₂) := by rfl

@[simp] theorem aboveUpperCurve_apply (q₁ : ℝ × ℝ) (α t : ℝ) : aboveUpperCurve q₁ α t =
    (let s : ℝ := if 0 ≤ q₁.1 then 1 else -1
    let t₂ : ℝ := α + aboveUpperLength q₁ α
    if t ≤ α then constControlCurve (0, 0) (1, s) t
    else if t ≤ t₂ then
      constControlCurve (s * α, Real.arctan (Real.sinh α)) (1, 0) (t - α)
    else constControlCurve
      (s * α, q₁.2 + Real.arctan (Real.sinh |q₁.1|) - Real.arctan (Real.sinh α))
      (1, -s) (t - t₂)) := by rfl

private theorem aboveUpperLength_pos {q₁ : ℝ × ℝ} {α : ℝ}
    (hq : Real.pi - Real.arctan (Real.sinh |q₁.1|) < q₁.2) :
    0 < aboveUpperLength q₁ α := by
  have hat : Real.arctan (Real.sinh α) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  rw [aboveUpperLength_apply]
  exact mul_pos (by linarith) (Real.cosh_pos α)

theorem aboveUpperCurve_zero {q₁ : ℝ × ℝ} {α : ℝ} (hα : 0 ≤ α) :
    aboveUpperCurve q₁ α 0 = (0, 0) := by
  simp [aboveUpperCurve_apply, hα]

theorem aboveUpperCurve_endpoint {q₁ : ℝ × ℝ} {α : ℝ}
    (hq : Real.pi - Real.arctan (Real.sinh |q₁.1|) < q₁.2) (hα : |q₁.1| < α) :
    aboveUpperCurve q₁ α (aboveUpperEndTime q₁ α) = q₁ := by
  have hlen_pos : 0 < aboveUpperLength q₁ α := aboveUpperLength_pos (α := α) hq
  have hd3_pos : 0 < α - |q₁.1| := sub_pos.mpr hα
  set s : ℝ := if 0 ≤ q₁.1 then 1 else -1
  have hs_ne : (-s : ℝ) ≠ 0 := by dsimp [s]; split_ifs <;> norm_num
  have hnot1 : ¬ aboveUpperEndTime q₁ α ≤ α := by
    rw [aboveUpperEndTime_apply]; linarith
  have hnot2 : ¬ aboveUpperEndTime q₁ α ≤ α + aboveUpperLength q₁ α := by
    rw [aboveUpperEndTime_apply]; linarith
  rw [aboveUpperCurve_apply]; dsimp only
  simp only [hnot1, hnot2, ↓reduceIte]
  rw [aboveUpperEndTime_apply, add_sub_cancel_left]
  rw [constControlCurve_of_ne_zero (show ((1, -s) : ℝ × ℝ).2 ≠ 0 from hs_ne)]
  have hs_val : s * α + (-s) * (α - |q₁.1|) = q₁.1 := by
    dsimp [s]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have harc_val : Real.arctan (Real.sinh q₁.1) - Real.arctan (Real.sinh (s * α)) =
      s * (Real.arctan (Real.sinh |q₁.1|) - Real.arctan (Real.sinh α)) := by
    dsimp [s]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul, one_mul]
    · rw [abs_of_neg (lt_of_not_ge h), neg_one_mul, Real.sinh_neg, Real.arctan_neg,
        neg_one_mul, Real.sinh_neg, Real.arctan_neg]; ring
  refine Prod.ext hs_val ?_
  rw [hs_val, show (1 : ℝ) / (-s) = -s by dsimp [s]; split_ifs <;> norm_num, harc_val]
  have hs_sq : (-s) * s = -1 := by dsimp [s]; split_ifs <;> norm_num
  calc q₁.2 + Real.arctan (Real.sinh |q₁.1|) - Real.arctan (Real.sinh α) +
        (-s) * (s * (Real.arctan (Real.sinh |q₁.1|) - Real.arctan (Real.sinh α)))
      = q₁.2 + Real.arctan (Real.sinh |q₁.1|) - Real.arctan (Real.sinh α) +
        ((-s) * s) * (Real.arctan (Real.sinh |q₁.1|) - Real.arctan (Real.sinh α)) := by ring
    _ = q₁.2 := by rw [hs_sq]; ring

private theorem aboveUpperCurve_seg1_eq {q₁ : ℝ × ℝ} (α : ℝ) :
    EqOn (aboveUpperCurve q₁ α)
      (constControlCurve (0, 0) (1, if 0 ≤ q₁.1 then 1 else -1)) (Icc 0 α) := fun t ht ↦ by
  simp [aboveUpperCurve_apply, ht.2]

private theorem aboveUpperCurve_seg2_eq {q₁ : ℝ × ℝ} {α : ℝ} :
    let s : ℝ := if 0 ≤ q₁.1 then 1 else -1
    let t₂ : ℝ := α + aboveUpperLength q₁ α
    EqOn (aboveUpperCurve q₁ α)
      (fun t ↦ constControlCurve (s * α, Real.arctan (Real.sinh α)) (1, 0) (t + (-α)))
      (Icc α t₂) := by
  dsimp only
  intro t ht
  rw [aboveUpperCurve_apply]; dsimp only
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · have hs_ne : ((1, if 0 ≤ q₁.1 then (1 : ℝ) else -1) : ℝ × ℝ).2 ≠ 0 := by
      dsimp only; split_ifs <;> norm_num
    simp only [le_rfl, ↓reduceIte, add_neg_cancel, constControlCurve_at_zero]
    rw [constControlCurve_of_ne_zero hs_ne]
    refine Prod.ext (by ring) ?_
    split_ifs <;> simp [Real.sinh_neg, Real.arctan_neg]
  · simp only [not_le_of_gt hlt, ht.2, ↓reduceIte, sub_eq_add_neg]

private theorem aboveUpperCurve_seg3_eq {q₁ : ℝ × ℝ} {α : ℝ}
    (hq : Real.pi - Real.arctan (Real.sinh |q₁.1|) < q₁.2) :
    let s : ℝ := if 0 ≤ q₁.1 then 1 else -1
    let t₂ : ℝ := α + aboveUpperLength q₁ α
    EqOn (aboveUpperCurve q₁ α)
      (fun t ↦ constControlCurve
        (s * α, q₁.2 + Real.arctan (Real.sinh |q₁.1|) - Real.arctan (Real.sinh α))
        (1, -s) (t + (-t₂))) (Icc t₂ (aboveUpperEndTime q₁ α)) := by
  dsimp only
  intro t ht
  have hlen_pos := aboveUpperLength_pos (α := α) hq
  rw [aboveUpperCurve_apply]; dsimp only
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · have hnot : ¬ α + aboveUpperLength q₁ α ≤ α := not_le_of_gt (by linarith)
    simp only [hnot, le_rfl, ↓reduceIte, add_neg_cancel, constControlCurve_at_zero]
    rw [constControlCurve_of_eq_zero rfl]
    have hch : Real.cosh ((if 0 ≤ q₁.1 then (1 : ℝ) else -1) * α) = Real.cosh α := by
      split_ifs <;> simp
    refine Prod.ext rfl ?_
    dsimp only; rw [hch, add_sub_cancel_left, aboveUpperLength_apply]
    field_simp [(Real.cosh_pos α).ne']; ring
  · have hnot1 : ¬ t ≤ α := not_le_of_gt (lt_trans (by linarith) hlt)
    have hnot2 : ¬ t ≤ α + aboveUpperLength q₁ α := not_le_of_gt hlt
    simp only [hnot1, hnot2, ↓reduceIte, sub_eq_add_neg]

theorem isLipFutureCausalCurveOn_aboveUpperCurve {q₁ : ℝ × ℝ} {α : ℝ}
    (hq : Real.pi - Real.arctan (Real.sinh |q₁.1|) < q₁.2) (hα : |q₁.1| < α) :
    IsLipFutureCausalCurveOn adsTimeOrientation (aboveUpperCurve q₁ α)
      0 (aboveUpperEndTime q₁ α) := by
  have hlen_pos := aboveUpperLength_pos (α := α) hq
  have hα_pos : 0 < α := (abs_nonneg q₁.1).trans_lt hα
  have hd3_pos : 0 < α - |q₁.1| := sub_pos.mpr hα
  set s : ℝ := if 0 ≤ q₁.1 then 1 else -1
  set t₂ : ℝ := α + aboveUpperLength q₁ α
  have hs_mem : (1, s) ∈ controlSet := by
    rw [mem_controlSet_iff]; dsimp [s]; split_ifs <;> norm_num
  have h0_mem : ((1 : ℝ), (0 : ℝ)) ∈ controlSet := by rw [mem_controlSet_iff]; norm_num
  have hns_mem : (1, -s) ∈ controlSet := by
    rw [mem_controlSet_iff]; dsimp [s]; split_ifs <;> norm_num
  have h1 : IsLipFutureCausalCurveOn adsTimeOrientation (aboveUpperCurve q₁ α) 0 α :=
    ((isAdmissibleControlOn_constControlCurve hs_mem hα_pos).isLipFutureCausalCurveOn).congr
      (aboveUpperCurve_seg1_eq α)
  have h2_raw :=
    (isAdmissibleControlOn_constControlCurve (q₀ := (s * α, Real.arctan (Real.sinh α)))
      h0_mem hlen_pos).isLipFutureCausalCurveOn.comp_add_const (c := -α)
  rw [sub_neg_eq_add, zero_add, sub_neg_eq_add, add_comm (aboveUpperLength q₁ α) α] at h2_raw
  have h2 : IsLipFutureCausalCurveOn adsTimeOrientation (aboveUpperCurve q₁ α) α t₂ :=
    h2_raw.congr aboveUpperCurve_seg2_eq
  have h3_raw :=
    (isAdmissibleControlOn_constControlCurve
      (q₀ := (s * α, q₁.2 + Real.arctan (Real.sinh |q₁.1|) - Real.arctan (Real.sinh α)))
      hns_mem hd3_pos).isLipFutureCausalCurveOn.comp_add_const (c := -t₂)
  rw [sub_neg_eq_add, zero_add, sub_neg_eq_add, add_comm (α - |q₁.1|) t₂] at h3_raw
  have h3 : IsLipFutureCausalCurveOn adsTimeOrientation (aboveUpperCurve q₁ α)
      t₂ (aboveUpperEndTime q₁ α) :=
    h3_raw.congr (aboveUpperCurve_seg3_eq hq)
  exact h1.trans (h2.trans h3)

theorem curveELength_aboveUpperCurve {q₁ : ℝ × ℝ} {α : ℝ}
    (hq : Real.pi - Real.arctan (Real.sinh |q₁.1|) < q₁.2) (hα : |q₁.1| < α) :
    Lorentzian.curveELength adsMetric (aboveUpperCurve q₁ α) 0 (aboveUpperEndTime q₁ α) =
      ENNReal.ofReal (aboveUpperLength q₁ α) := by
  have hlen_pos := aboveUpperLength_pos (α := α) hq
  have hα_pos : 0 < α := (abs_nonneg q₁.1).trans_lt hα
  have hd3_pos : 0 < α - |q₁.1| := sub_pos.mpr hα
  set s : ℝ := if 0 ≤ q₁.1 then 1 else -1
  set t₂ : ℝ := α + aboveUpperLength q₁ α
  have hs_mem : (1, s) ∈ controlSet := by
    rw [mem_controlSet_iff]; dsimp [s]; split_ifs <;> norm_num
  have h0_mem : ((1 : ℝ), (0 : ℝ)) ∈ controlSet := by rw [mem_controlSet_iff]; norm_num
  have hns_mem : (1, -s) ∈ controlSet := by
    rw [mem_controlSet_iff]; dsimp [s]; split_ifs <;> norm_num
  have hl1 : Lorentzian.curveELength adsMetric (aboveUpperCurve q₁ α) 0 α = 0 := by
    rw [Lorentzian.curveELength_congr (aboveUpperCurve_seg1_eq α),
      curveELength_eq_lintegral' (isAdmissibleControlOn_constControlCurve hs_mem hα_pos)]
    have hsq : (1 : ℝ) ^ 2 - s ^ 2 = 0 := by dsimp [s]; split_ifs <;> norm_num
    simp_rw [hsq]; simp
  have hl2 : Lorentzian.curveELength adsMetric (aboveUpperCurve q₁ α) α t₂ =
      ENNReal.ofReal (aboveUpperLength q₁ α) := by
    rw [Lorentzian.curveELength_congr aboveUpperCurve_seg2_eq]
    have hc := Lorentzian.curveELength_comp_add_const adsMetric
      (constControlCurve (s * α, Real.arctan (Real.sinh α)) (1, 0)) 0 (aboveUpperLength q₁ α) (-α)
    rw [sub_neg_eq_add, zero_add, sub_neg_eq_add, add_comm (aboveUpperLength q₁ α) α] at hc
    rw [hc, curveELength_eq_lintegral' (isAdmissibleControlOn_constControlCurve h0_mem hlen_pos)]
    simp [Real.volume_Icc]
  have hl3 : Lorentzian.curveELength adsMetric (aboveUpperCurve q₁ α)
      t₂ (aboveUpperEndTime q₁ α) = 0 := by
    rw [Lorentzian.curveELength_congr (aboveUpperCurve_seg3_eq hq)]
    have hc := Lorentzian.curveELength_comp_add_const adsMetric
      (constControlCurve
        (s * α, q₁.2 + Real.arctan (Real.sinh |q₁.1|) - Real.arctan (Real.sinh α)) (1, -s))
      0 (α - |q₁.1|) (-t₂)
    rw [sub_neg_eq_add, zero_add, sub_neg_eq_add, add_comm (α - |q₁.1|) t₂] at hc
    have heq_end : aboveUpperEndTime q₁ α = t₂ + (α - |q₁.1|) := by
      rw [aboveUpperEndTime_apply]
    rw [heq_end]
    change Lorentzian.curveELength adsMetric
      (fun t ↦ constControlCurve
        (s * α, q₁.2 + Real.arctan (Real.sinh |q₁.1|) - Real.arctan (Real.sinh α))
        (1, -s) (t + -t₂)) t₂ (t₂ + (α - |q₁.1|)) = 0
    rw [hc, curveELength_eq_lintegral' (isAdmissibleControlOn_constControlCurve hns_mem hd3_pos)]
    have hsq : (1 : ℝ) ^ 2 - (-s) ^ 2 = 0 := by dsimp [s]; split_ifs <;> norm_num
    simp_rw [hsq]; simp
  rw [← Lorentzian.curveELength_add_of_mem_Icc adsMetric (aboveUpperCurve q₁ α)
      (a := 0) (b := aboveUpperEndTime q₁ α) (c := t₂) (by dsimp [t₂]; linarith)
      (by rw [aboveUpperEndTime_apply]; dsimp [t₂]; linarith),
    ← Lorentzian.curveELength_add_of_mem_Icc adsMetric (aboveUpperCurve q₁ α)
      (a := 0) (b := t₂) (c := α) hα_pos.le (by dsimp [t₂]; linarith),
    hl1, hl2, hl3, zero_add, add_zero]

theorem tendsto_aboveUpperLength_atTop {q₁ : ℝ × ℝ}
    (hq : Real.pi - Real.arctan (Real.sinh |q₁.1|) < q₁.2) :
    Tendsto (aboveUpperLength q₁) atTop atTop := by
  let δ : ℝ := q₁.2 + Real.arctan (Real.sinh |q₁.1|) - Real.pi
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hbound : ∀ α : ℝ, (δ / 2) * Real.exp α ≤ aboveUpperLength q₁ α := fun α ↦ by
    have hat := Real.arctan_lt_pi_div_two (Real.sinh α)
    have hch : Real.exp α / 2 ≤ Real.cosh α := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-α)]
    have h1 : δ * (Real.exp α / 2) ≤ δ * Real.cosh α :=
      mul_le_mul_of_nonneg_left hch hδ.le
    have h2 : δ * Real.cosh α ≤ aboveUpperLength q₁ α := by
      rw [aboveUpperLength_apply]
      exact mul_le_mul_of_nonneg_right (by dsimp [δ]; linarith) (Real.cosh_pos α).le
    linarith
  exact tendsto_atTop_mono hbound (Real.tendsto_exp_atTop.const_mul_atTop (half_pos hδ))

/-- For every point `q₁ = (θ₁, φ₁)` strictly above `∂_+ C'`,
`Lorentzian.dist adsTimeOrientation (0, 0) q₁ = ⊤` (§§1.14, 2.14). -/
theorem dist_eq_top_of_above_upperBoundary {q₁ : ℝ × ℝ}
    (hq : Real.pi - Real.arctan (Real.sinh |q₁.1|) < q₁.2) :
    Lorentzian.dist adsTimeOrientation (0, 0) q₁ = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun b hb ↦ ?_
  lift b to ℝ≥0 using hb.ne
  obtain ⟨A, hA⟩ := tendsto_atTop_atTop.mp (tendsto_aboveUpperLength_atTop hq) ((b : ℝ) + 1)
  let α : ℝ := max A (|q₁.1| + 1)
  have hα : |q₁.1| < α := by dsimp [α]; linarith [le_max_right A (|q₁.1| + 1)]
  have hlen := hA α (le_max_left _ _)
  have hd := Lorentzian.curveELength_le_dist (isLipFutureCausalCurveOn_aboveUpperCurve hq hα)
  rw [aboveUpperCurve_zero ((abs_nonneg q₁.1).trans_lt hα).le,
    aboveUpperCurve_endpoint hq hα, curveELength_aboveUpperCurve hq hα] at hd
  have hpos : 0 < aboveUpperLength q₁ α := aboveUpperLength_pos (α := α) hq
  have hlt : (b : ℝ) < aboveUpperLength q₁ α := by linarith
  exact (ENNReal.ofReal_coe_nnreal ▸ (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt).trans_le
    (by simpa using hd)

/-- Every locally Lipschitz future-pointing causal curve on a compact interval `[a, b]` has
finite Lorentzian proper-time length (`< ⊤`). -/
theorem curveELength_lt_top_of_isLipFutureCausalCurveOn {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hγ : IsLipFutureCausalCurveOn adsTimeOrientation γ a b) :
    Lorentzian.curveELength adsMetric γ a b < ⊤ := by
  obtain ⟨u, hadm⟩ := (isLipFutureCausalCurveOn_iff_exists_admissibleControl γ a b).mp hγ
  have hφ_ac : AbsolutelyContinuousOnInterval (Prod.snd ∘ γ) a b :=
    hγ.isLocalLipschitzCurveOn.absolutelyContinuousOnInterval_comp hγ.lt.le contDiff_snd.contMDiff
  let S : Set ℝ := (fun t ↦ Real.cosh (γ t).1) '' Icc a b
  have hS_bdd : BddAbove S :=
    (isCompact_Icc.image_of_continuousOn
      (Real.continuous_cosh.comp_continuousOn (continuous_fst.comp_continuousOn hγ.continuousOn))
    ).bddAbove
  let M : ℝ := max 1 (sSup S)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_ge : ∀ t ∈ Icc a b, Real.cosh (γ t).1 ≤ M := fun t ht ↦
    (le_csSup hS_bdd ⟨t, ht, rfl⟩).trans (le_max_right _ _)
  have hadm_ae := ((isAdmissibleControlOn_iff γ u a b).mp hadm).2.2
  have hae_le : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      ENNReal.ofReal (Real.sqrt ((u t).1 ^ 2 - (u t).2 ^ 2)) ≤
        ENNReal.ofReal (M * deriv (Prod.snd ∘ γ) t) := by
    filter_upwards [hadm_ae, ae_restrict_mem measurableSet_Icc] with t ⟨hd, hu⟩ ht
    have hd2 : HasDerivAt (Prod.snd ∘ γ) ((u t).1 / Real.cosh (γ t).1) t := by
      rw [controlField_apply] at hd
      simpa only [Function.comp_def, ContinuousLinearMap.coe_snd'] using
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    have hu1 : 0 < (u t).1 := ((mem_controlSet_iff _).mp hu).2
    have hsqrt_le : Real.sqrt ((u t).1 ^ 2 - (u t).2 ^ 2) ≤ (u t).1 := by
      calc Real.sqrt ((u t).1 ^ 2 - (u t).2 ^ 2)
          ≤ Real.sqrt ((u t).1 ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u t).2])
        _ = (u t).1 := Real.sqrt_sq hu1.le
    have hu_eq : (u t).1 = Real.cosh (γ t).1 * deriv (Prod.snd ∘ γ) t := by
      rw [hd2.deriv]; field_simp [(Real.cosh_pos (γ t).1).ne']
    have hder_nn : 0 ≤ deriv (Prod.snd ∘ γ) t := by
      rw [hd2.deriv]; exact div_nonneg hu1.le (Real.cosh_pos _).le
    exact ENNReal.ofReal_le_ofReal
      (hsqrt_le.trans (hu_eq ▸ mul_le_mul_of_nonneg_right (hM_ge t ht) hder_nn))
  have hae_nn : ∀ᵐ t ∂(volume.restrict (Icc a b)), 0 ≤ M * deriv (Prod.snd ∘ γ) t := by
    filter_upwards [hadm_ae] with t ⟨hd, hu⟩
    have hd2 : HasDerivAt (Prod.snd ∘ γ) ((u t).1 / Real.cosh (γ t).1) t := by
      rw [controlField_apply] at hd
      simpa only [Function.comp_def, ContinuousLinearMap.coe_snd'] using
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    rw [hd2.deriv]
    exact mul_nonneg hM_pos.le (div_nonneg ((mem_controlSet_iff _).mp hu).2.le (Real.cosh_pos _).le)
  have hle_int : Lorentzian.curveELength adsMetric γ a b ≤
      ENNReal.ofReal (M * ((γ b).2 - (γ a).2)) := by
    rw [curveELength_eq_lintegral' hadm]
    calc ∫⁻ t in Icc a b, ENNReal.ofReal (Real.sqrt ((u t).1 ^ 2 - (u t).2 ^ 2))
        ≤ ∫⁻ t in Icc a b, ENNReal.ofReal (M * deriv (Prod.snd ∘ γ) t) :=
          lintegral_mono_ae hae_le
      _ = ENNReal.ofReal (M * ((γ b).2 - (γ a).2)) := by
          rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
            ← ofReal_integral_eq_lintegral_ofReal (hφ_ac.integrableOn_deriv_Ioc.const_mul M)
              (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hae_nn),
            ← intervalIntegral.integral_of_le hγ.lt.le, intervalIntegral.integral_const_mul,
            hφ_ac.integral_deriv_eq_sub_of_finiteDimensional]
          rfl
  exact lt_of_le_of_lt hle_int ENNReal.ofReal_lt_top

/-- No optimal causal curve attains `Lorentzian.dist adsTimeOrientation (0, 0) q₁ = ⊤` for `q₁`
strictly above `∂_+ C'` (§§1.14, 2.14). -/
theorem not_exists_optimal_curve_above_upperBoundary {q₁ : ℝ × ℝ}
    (hq : Real.pi - Real.arctan (Real.sinh |q₁.1|) < q₁.2) :
    ¬ ∃ (γ : ℝ → ℝ × ℝ) (a b : ℝ),
      IsLipFutureCausalCurveOn adsTimeOrientation γ a b ∧ γ a = (0, 0) ∧ γ b = q₁ ∧
        Lorentzian.curveELength adsMetric γ a b = Lorentzian.dist adsTimeOrientation (0, 0) q₁ := by
  rintro ⟨γ, a, b, hγ, -, -, hlen⟩
  rw [dist_eq_top_of_above_upperBoundary hq] at hlen
  exact (curveELength_lt_top_of_isLipFutureCausalCurveOn hγ).ne hlen

/-- Literal negative-`θ₁` length formula `L(α)` from `variantAli.tex` §2.14 (`L1668, L1673`). -/
def paperAboveUpperLength (q₁ : ℝ × ℝ) (α : ℝ) : ℝ :=
  (-2 * α / Real.cosh α - 2 * Real.arctan (Real.sinh α) + q₁.2 -
    Real.arctan (Real.sinh q₁.1)) * Real.cosh α

theorem paperAboveUpperLength_def : paperAboveUpperLength = fun q₁ α ↦
    (-2 * α / Real.cosh α - 2 * Real.arctan (Real.sinh α) + q₁.2 -
      Real.arctan (Real.sinh q₁.1)) * Real.cosh α := by rfl

@[simp] theorem paperAboveUpperLength_apply (q₁ : ℝ × ℝ) (α : ℝ) :
    paperAboveUpperLength q₁ α =
      (-2 * α / Real.cosh α - 2 * Real.arctan (Real.sinh α) + q₁.2 -
        Real.arctan (Real.sinh q₁.1)) * Real.cosh α := by rfl

/-- **Erratum 4**: disproof of the negative-`θ₁` length formula in `variantAli.tex` §2.14
(`L1652, L1661–1673`), together with the repaired identity for all `θ₁ < 0`. At `q₁ = (-1 / 2, 4)`
and `α = 1`, the `L1652` second segment fails continuity at `t = α` by `2 / cosh 1 ≠ 0`, and
`paperAboveUpperLength (-1 / 2, 4) 1 = aboveUpperLength (-1 / 2, 4) 1 - 2`, strictly less than the
true Lorentzian length `aboveUpperLength (-1 / 2, 4) 1` of `aboveUpperCurve (-1 / 2, 4) 1`. -/
theorem erratum_aboveUpper_neg_theta_length :
    let q₁ : ℝ × ℝ := (-1 / 2, 4)
    let α : ℝ := 1
    Real.pi - Real.arctan (Real.sinh |q₁.1|) < q₁.2 ∧
      |q₁.1| < α ∧
      (α / Real.cosh (-α) + α / Real.cosh (-α) - Real.arctan (Real.sinh (-α))) ≠
        -Real.arctan (Real.sinh (-α)) ∧
      paperAboveUpperLength q₁ α < aboveUpperLength q₁ α ∧
      ENNReal.ofReal (paperAboveUpperLength q₁ α) ≠
        Lorentzian.curveELength adsMetric (aboveUpperCurve q₁ α) 0 (aboveUpperEndTime q₁ α) ∧
      ∀ {q : ℝ × ℝ} {a : ℝ}, q.1 < 0 →
        aboveUpperLength q a =
          (-2 * Real.arctan (Real.sinh a) + q.2 - Real.arctan (Real.sinh q.1)) * Real.cosh a := by
  intro q₁ α
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hq : Real.pi - Real.arctan (Real.sinh |q₁.1|) < q₁.2 := by
    have hat0 : 0 ≤ Real.arctan (Real.sinh |q₁.1|) := by
      rw [← Real.arctan_zero]
      exact Real.arctan_strictMono.monotone (Real.sinh_nonneg_iff.mpr (abs_nonneg _))
    dsimp [q₁] at hat0 ⊢; linarith
  have hα : |q₁.1| < α := by dsimp [q₁, α]; norm_num
  have hdisc : (α / Real.cosh (-α) + α / Real.cosh (-α) - Real.arctan (Real.sinh (-α))) ≠
      -Real.arctan (Real.sinh (-α)) := by
    have hch : 0 < Real.cosh (-α) := Real.cosh_pos (-α)
    have hlt : -Real.arctan (Real.sinh (-α)) <
        α / Real.cosh (-α) + α / Real.cosh (-α) - Real.arctan (Real.sinh (-α)) := by
      have hpos : 0 < α / Real.cosh (-α) := div_pos (by dsimp [α]; norm_num) hch
      linarith
    exact hlt.ne'
  have hdiff : paperAboveUpperLength q₁ α = aboveUpperLength q₁ α - 2 := by
    rw [paperAboveUpperLength_apply, aboveUpperLength_apply]
    have hq1_neg : q₁.1 < 0 := by dsimp [q₁]; norm_num
    rw [abs_of_neg hq1_neg, Real.sinh_neg, Real.arctan_neg]
    have hch_ne : Real.cosh α ≠ 0 := (Real.cosh_pos α).ne'
    dsimp [α]; field_simp [hch_ne]; ring
  have hlt_len : paperAboveUpperLength q₁ α < aboveUpperLength q₁ α := by linarith
  have hne_elen : ENNReal.ofReal (paperAboveUpperLength q₁ α) ≠
      Lorentzian.curveELength adsMetric (aboveUpperCurve q₁ α) 0 (aboveUpperEndTime q₁ α) := by
    rw [curveELength_aboveUpperCurve hq hα]
    intro heq
    have hpos := aboveUpperLength_pos hq (α := α)
    exact ((ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt_len).ne heq
  refine ⟨hq, hα, hdisc, hlt_len, hne_elen, fun {q} {a} hqn ↦ ?_⟩
  rw [aboveUpperLength_apply, abs_of_neg hqn, Real.sinh_neg, Real.arctan_neg]; ring

/-! ### 2. Upper Boundary `∂_+ C'`, Continuum at `(0, π)`, and Non-Existence (§§1.15, 2.15) -/

/-- Exact Lorentzian distance on the upper boundary `∂_+ C'` (§§1.15, 2.15): for every
`q₁ ∈ upperBoundarySet`, `Lorentzian.dist adsTimeOrientation (0, 0) q₁ = ENNReal.ofReal π`. -/
theorem dist_eq_pi_of_upperBoundary {q₁ : ℝ × ℝ} (hq : q₁ ∈ upperBoundarySet) :
    Lorentzian.dist adsTimeOrientation (0, 0) q₁ = ENNReal.ofReal Real.pi := by
  have hup : Lorentzian.dist adsTimeOrientation (0, 0) q₁ ≤ ENNReal.ofReal Real.pi := by
    have h1 := dist_le_of_le_upperBoundary ((mem_upperBoundarySet_iff _).mp hq).le
    rwa [adsExpInvTime_eq_pi_of_mem_upperBoundarySet hq] at h1
  refine le_antisymm hup ?_
  have hat_lt : Real.arctan (Real.sinh |q₁.1|) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hgap : 0 < Real.pi - 2 * Real.arctan (Real.sinh |q₁.1|) := by linarith
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hgap
  let qₙ : ℕ → ℝ × ℝ := fun n ↦ (q₁.1, q₁.2 - 1 / ((n : ℝ) + n₀ + 1))
  have hmem_n : ∀ n : ℕ, qₙ n ∈ expImage := fun n ↦ by
    rw [mem_expImage_iff]
    have hstep : 1 / ((n : ℝ) + n₀ + 1) ≤ 1 / ((n₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h1 : 1 / ((n : ℝ) + n₀ + 1) < Real.pi - 2 * Real.arctan (Real.sinh |q₁.1|) :=
      hstep.trans_lt (by simpa [add_assoc] using hn₀)
    have hpos : 0 < 1 / ((n : ℝ) + n₀ + 1) := by positivity
    have hq2 := (mem_upperBoundarySet_iff _).mp hq
    dsimp [qₙ]; exact ⟨by linarith, by linarith⟩
  have hdist_le : ∀ n : ℕ,
      Lorentzian.dist adsTimeOrientation (0, 0) (qₙ n) ≤
        Lorentzian.dist adsTimeOrientation (0, 0) q₁ := fun n ↦ by
    have h0n : LipCausalLe adsTimeOrientation (0, 0) (qₙ n) :=
      (lipCausalLe_iff _ _ _).mpr (Or.inr ⟨optCurve (qₙ n), 0, optTime (qₙ n),
        (isAdmissibleControlOn_optCurve (hmem_n n)).isLipFutureCausalCurveOn,
        optCurve_zero _, optCurve_endpoint (hmem_n n)⟩)
    have hdur : 0 < Real.cosh q₁.1 / ((n : ℝ) + n₀ + 1) :=
      div_pos (Real.cosh_pos q₁.1) (by positivity)
    have hnq : LipCausalLe adsTimeOrientation (qₙ n) q₁ := by
      refine (lipCausalLe_iff _ _ _).mpr (Or.inr
        ⟨constControlCurve (qₙ n) (1, 0), 0, Real.cosh q₁.1 / ((n : ℝ) + n₀ + 1),
          (isAdmissibleControlOn_constControlCurve (by rw [mem_controlSet_iff]; norm_num) hdur
          ).isLipFutureCausalCurveOn, constControlCurve_at_zero _ _, ?_⟩)
      rw [constControlCurve_of_eq_zero rfl]
      dsimp [qₙ]; ext <;> [rfl; (field_simp [(Real.cosh_pos q₁.1).ne']; ring)]
    exact le_self_add.trans (Lorentzian.dist_triangle h0n hnq)
  have hlim_q : Tendsto qₙ atTop (𝓝 q₁) := by
    have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + n₀ + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
    simpa [qₙ] using
      (tendsto_const_nhds (x := q₁.1)).prodMk_nhds ((tendsto_const_nhds (x := q₁.2)).sub hdiv)
  have hlim_T : Tendsto (fun n : ℕ ↦ optTime (qₙ n)) atTop (𝓝 Real.pi) := by
    have hcont : Continuous (fun q : ℝ × ℝ ↦ Real.arccos (Real.cosh q.1 * Real.cos q.2)) :=
      Real.continuous_arccos.comp
        ((Real.continuous_cosh.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd))
    have hlim := (hcont.tendsto q₁).comp hlim_q
    have hpi : Real.arccos (Real.cosh q₁.1 * Real.cos q₁.2) = Real.pi := by
      simpa [adsExpInvTime_apply] using adsExpInvTime_eq_pi_of_mem_upperBoundarySet hq
    have hT_eq : (fun n : ℕ ↦ optTime (qₙ n)) =
        fun n : ℕ ↦ Real.arccos (Real.cosh (qₙ n).1 * Real.cos (qₙ n).2) := by
      ext n; simp [optTime_apply, adsExpInvTime_apply]
    rw [hT_eq]
    rwa [hpi] at hlim
  have hlim_e : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (optTime (qₙ n))) atTop
      (𝓝 (ENNReal.ofReal Real.pi)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_T
  refine le_of_tendsto hlim_e (Eventually.of_forall fun n ↦ ?_)
  rw [← dist_eq_of_mem_expImage (hmem_n n)]
  exact hdist_le n

/-- Continuum of optimal trajectories joining `(0, 0)` to `(0, π)`: for every `ψ₀ : ℝ`,
`t ↦ adsExp (ψ₀, t)` on `[0, π]` is an injective-in-`ψ₀` family of unit-speed admissible normal
PMP extremals attaining `Lorentzian.dist adsTimeOrientation (0, 0) (0, Real.pi) = ENNReal.ofReal π`
(§§1.15, 2.15). -/
theorem optimal_continuum_zero_pi :
    Function.Injective (fun ψ₀ : ℝ ↦ (fun t ↦ adsExp (ψ₀, t) : ℝ → ℝ × ℝ)) ∧
      ∀ ψ₀ : ℝ,
        IsAdmissibleControlOn (fun t ↦ adsExp (ψ₀, t)) (normalControl ψ₀) 0 Real.pi ∧
        IsPMPExtremalOn (-1) (fun t ↦ adsExp (ψ₀, t)) (normalCostate ψ₀) (normalControl ψ₀)
          0 Real.pi ∧
        adsExp (ψ₀, 0) = (0, 0) ∧
        adsExp (ψ₀, Real.pi) = (0, Real.pi) ∧
        Lorentzian.curveELength adsMetric (fun t ↦ adsExp (ψ₀, t)) 0 Real.pi =
          ENNReal.ofReal Real.pi ∧
        ENNReal.ofReal Real.pi = Lorentzian.dist adsTimeOrientation (0, 0) (0, Real.pi) := by
  have hinj : Function.Injective (fun ψ₀ : ℝ ↦ (fun t ↦ adsExp (ψ₀, t) : ℝ → ℝ × ℝ)) := by
    intro a b hab
    have hev := congrArg (fun f : ℝ → ℝ × ℝ ↦ (f (Real.pi / 2)).1) hab
    dsimp only at hev
    rw [adsExp_at_half_pi, adsExp_at_half_pi] at hev
    exact hev
  have hdist : ENNReal.ofReal Real.pi = Lorentzian.dist adsTimeOrientation (0, 0) (0, Real.pi) :=
    (dist_eq_pi_of_upperBoundary (by simp [mem_upperBoundarySet_iff])).symm
  refine ⟨hinj, fun ψ₀ ↦ ?_⟩
  simp only [adsExp_apply]
  have hn := isAdmissibleControlOn_normalCurve ψ₀ Real.pi_pos
  have hlen : Lorentzian.curveELength adsMetric (normalCurve ψ₀) 0 Real.pi =
      ENNReal.ofReal Real.pi := by
    rw [curveELength_eq_objectiveELength hn.1, hn.2.2.2]
  exact ⟨hn.1, isPMPExtremalOn_normalCurve ψ₀ Real.pi_pos, normalCurve_zero ψ₀,
    Prod.ext (by simp [normalCurve_apply, normalTheta_apply]) (by simp [normalPhi_pi]),
    hlen, hdist⟩

private theorem isAdmissible_isPMP_shift {ν : ℝ} {q ξ u : ℝ → ℝ × ℝ} {t₀ t₁ : ℝ}
    (hadm : IsAdmissibleControlOn q u t₀ t₁) (hp : IsPMPExtremalOn ν q ξ u t₀ t₁) :
    IsAdmissibleControlOn (fun t ↦ q (t + t₀)) (fun t ↦ u (t + t₀)) 0 (t₁ - t₀) ∧
      IsPMPExtremalOn ν (fun t ↦ q (t + t₀)) (fun t ↦ ξ (t + t₀)) (fun t ↦ u (t + t₀))
        0 (t₁ - t₀) := by
  rcases (isAdmissibleControlOn_iff q u t₀ t₁).mp hadm with ⟨ht, hlip, hadm_ae⟩
  rcases (isPMPExtremalOn_iff ν q ξ u t₀ t₁).mp hp with ⟨hν, _, hpt⟩
  have hadm' : IsAdmissibleControlOn (fun t ↦ q (t + t₀)) (fun t ↦ u (t + t₀)) 0 (t₁ - t₀) := by
    refine (isAdmissibleControlOn_iff _ _ _ _).mpr ⟨sub_pos.mpr ht, ?_, ?_⟩
    · exact (hlip.comp_add_const t₀).mono fun t hmem ↦ ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    · filter_upwards [ae_shift_add_const hadm_ae] with t ⟨hd, hu⟩
      refine ⟨?_, hu⟩
      simpa only [Function.comp_def, one_smul] using hd.scomp t ((hasDerivAt_id' t).add_const t₀)
  have hmaps : MapsTo (fun τ : ℝ ↦ τ + t₀) (Icc 0 (t₁ - t₀)) (Icc t₀ t₁) := fun τ hτ ↦
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hp' : IsPMPExtremalOn ν (fun t ↦ q (t + t₀)) (fun t ↦ ξ (t + t₀))
      (fun t ↦ u (t + t₀)) 0 (t₁ - t₀) := by
    rw [isPMPExtremalOn_iff]
    refine ⟨hν, sub_pos.mpr ht, fun t ht' ↦ ?_⟩
    obtain ⟨hu, hnt, hdξ1, hdξ2, hdq1, hdq2, hmax⟩ := hpt (t + t₀) (hmaps ht')
    have hshift_der : HasDerivWithinAt (fun τ ↦ τ + t₀) 1 (Icc 0 (t₁ - t₀)) t :=
      ((hasDerivAt_id' t).add_const t₀).hasDerivWithinAt
    refine ⟨hu, hnt, ?_, ?_, ?_, ?_, hmax⟩
    · simpa only [Function.comp_def, smul_eq_mul, mul_one] using
        hdξ1.comp t hshift_der hmaps
    · simpa only [Function.comp_def, smul_eq_mul, mul_one] using
        hdξ2.comp t hshift_der hmaps
    · simpa only [Function.comp_def, smul_eq_mul, mul_one] using
        hdq1.comp t hshift_der hmaps
    · simpa only [Function.comp_def, smul_eq_mul, mul_one] using
        hdq2.comp t hshift_der hmaps
  exact ⟨hadm', hp'⟩

/-- No PMP extremal `(q, ξ, u)` joins `(0, 0)` to any point `q₁ ∈ ∂_+ C' \ {(0, π)}`
(§§1.15, 2.15, `L1715–1726`). -/
theorem not_exists_pmpExtremal_upperBoundary_ne_zero {q₁ : ℝ × ℝ}
    (hq : q₁ ∈ upperBoundarySet) (hne : q₁.1 ≠ 0) :
    ¬ ∃ (ν : ℝ) (q ξ u : ℝ → ℝ × ℝ) (t₀ t₁ : ℝ),
      IsAdmissibleControlOn q u t₀ t₁ ∧ IsPMPExtremalOn ν q ξ u t₀ t₁ ∧
        q t₀ = (0, 0) ∧ q t₁ = q₁ := by
  rintro ⟨ν, q, ξ, u, t₀, t₁, hadm, hp, hq0, hq1⟩
  obtain ⟨hadm', hp'⟩ := isAdmissible_isPMP_shift hadm hp
  let T₁ : ℝ := t₁ - t₀
  have hq0' : q (0 + t₀) = (0, 0) := by simpa using hq0
  have hq1' : q (T₁ + t₀) = q₁ := by simpa [T₁] using hq1
  have hT_pos : 0 < T₁ := ((isPMPExtremalOn_iff _ _ _ _ _ _).mp hp').2.1
  rcases ((isPMPExtremalOn_iff _ _ _ _ _ _).mp hp').1 with rfl | rfl
  · obtain ⟨ψ₀, _, h_end, hs_pos⟩ := normal_extremal_unique_reparam hadm' hp' hq0'
    rw [hq1'] at h_end
    set s₁ : ℝ := objectiveJ (fun t ↦ u (t + t₀)) 0 T₁
    rcases lt_trichotomy s₁ Real.pi with hlt | heq | hgt
    · have hmem : q₁ ∈ expImage := by
        rw [h_end, ← adsExp_apply (ψ₀, s₁)]
        exact adsExp_mapsTo ((mem_expParamDomain_iff _).mpr ⟨hs_pos, hlt⟩)
      have hlt_ub := ((mem_expImage_iff q₁).mp hmem).2
      have heq_ub := (mem_upperBoundarySet_iff q₁).mp hq
      linarith
    · rw [heq, normalCurve_apply] at h_end
      have hθ0 : q₁.1 = 0 := by
        rw [h_end]; simp [normalTheta_apply]
      exact hne hθ0
    · have hmono : StrictMono (normalPhi ψ₀) :=
        strictMono_of_deriv_pos fun τ ↦ by
          rw [(hasDerivAt_normalPhi ψ₀ τ).deriv]
          exact div_pos (Real.cosh_pos _) (Real.cosh_pos _)
      have hlt_pi : Real.pi < q₁.2 := by
        calc Real.pi = normalPhi ψ₀ Real.pi := (normalPhi_pi ψ₀).symm
          _ < normalPhi ψ₀ s₁ := hmono hgt
          _ = q₁.2 := by rw [h_end, normalCurve_apply]
      have hq2 := (mem_upperBoundarySet_iff q₁).mp hq
      have h0 : 0 ≤ Real.arctan (Real.sinh |q₁.1|) := by
        rw [← Real.arctan_zero]
        exact Real.arctan_strictMono.monotone (Real.sinh_nonneg_iff.mpr (abs_nonneg _))
      linarith
  · have hcls := (abnormal_extremal_classification hp').2.2.2.2
    have heq_ub := (mem_upperBoundarySet_iff q₁).mp hq
    have hat_lt := Real.arctan_lt_pi_div_two (Real.sinh |q₁.1|)
    have hle_at : q₁.2 ≤ Real.arctan (Real.sinh |q₁.1|) := by
      rw [arctan_sinh_abs]
      rcases hcls with hbr | hbr
      · have h := (hbr T₁ (right_mem_Icc.mpr hT_pos.le)).2.2
        rw [hq0', hq1'] at h
        simp only [Real.sinh_zero, Real.arctan_zero, sub_zero] at h
        have hq2 : q₁.2 = -Real.arctan (Real.sinh q₁.1) := by linarith
        rw [hq2]; exact neg_le_abs _
      · have h := (hbr T₁ (right_mem_Icc.mpr hT_pos.le)).2.2
        rw [hq0', hq1'] at h
        simp only [Real.sinh_zero, Real.arctan_zero, sub_zero] at h
        have hq2 : q₁.2 = Real.arctan (Real.sinh q₁.1) := by linarith
        rw [hq2]; exact le_abs_self _
    linarith

/-- No locally Lipschitz future-pointing causal curve attains `Lorentzian.dist = ENNReal.ofReal π`
between `(0, 0)` and `q₁ ∈ ∂_+ C' \ {(0, π)}` (§§1.15, 2.15). -/
theorem not_exists_optimal_curve_upperBoundary_ne_zero {q₁ : ℝ × ℝ}
    (hq : q₁ ∈ upperBoundarySet) (hne : q₁.1 ≠ 0) :
    ¬ ∃ (γ : ℝ → ℝ × ℝ) (a b : ℝ),
      IsLipFutureCausalCurveOn adsTimeOrientation γ a b ∧ γ a = (0, 0) ∧ γ b = q₁ ∧
        Lorentzian.curveELength adsMetric γ a b = Lorentzian.dist adsTimeOrientation (0, 0) q₁ := by
  rintro ⟨γ, a, b, hγ, ha, hb, hlen⟩
  rw [dist_eq_pi_of_upperBoundary hq] at hlen
  have hT_b : adsExpInvTime (γ b) = Real.pi := by
    rw [hb]; exact adsExpInvTime_eq_pi_of_mem_upperBoundarySet hq
  have hle_ub : (γ b).2 ≤ Real.pi - Real.arctan (Real.sinh |(γ b).1|) := by
    rw [hb]; exact ((mem_upperBoundarySet_iff q₁).mp hq).le
  obtain ⟨t_star, t_up, c, ha_ts, hts_tu, htu_b, _, _, _, hT_tu, hIoo⟩ :=
    exists_subinterval_const_sinh_div_sin_of_curveELength_eq hγ ha hle_ub
      (by rw [hT_b]; exact Real.pi_pos) (by rw [hT_b]; exact hlen)
  let rₙ : ℕ → ℝ := fun n ↦ t_up - (t_up - t_star) / (n + 2 : ℝ)
  have hrₙ_oo : ∀ n : ℕ, rₙ n ∈ Ioo t_star t_up := fun n ↦ by
    have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by norm_cast; omega
    have hpos : 0 < (t_up - t_star) / ((n : ℝ) + 2) :=
      div_pos (sub_pos.mpr hts_tu) (by positivity)
    have hlt : (t_up - t_star) / ((n : ℝ) + 2) < t_up - t_star :=
      div_lt_self (sub_pos.mpr hts_tu) hn2
    exact ⟨by dsimp [rₙ]; linarith, by dsimp [rₙ]; linarith⟩
  have hlim_r : Tendsto rₙ atTop (𝓝[Icc a b] t_up) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
      simpa [rₙ] using (tendsto_const_nhds (x := t_up)).sub
        ((tendsto_const_nhds (x := t_up - t_star)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))))
      (Eventually.of_forall fun n ↦
        ⟨ha_ts.trans (hrₙ_oo n).1.le, (hrₙ_oo n).2.le.trans htu_b⟩)
  have hlim_γ : Tendsto (fun n ↦ γ (rₙ n)) atTop (𝓝 (γ t_up)) :=
    (hγ.continuousOn t_up ⟨ha_ts.trans hts_tu.le, htu_b⟩).tendsto.comp hlim_r
  have hlim_sh : Tendsto (fun n ↦ Real.sinh (γ (rₙ n)).1) atTop (𝓝 (Real.sinh (γ t_up).1)) :=
    (Real.continuous_sinh.comp continuous_fst).continuousAt.tendsto.comp hlim_γ
  have hlim_sin : Tendsto (fun n ↦ c * Real.sin (adsExpInvTime (γ (rₙ n)))) atTop
      (𝓝 (c * Real.sin (adsExpInvTime (γ t_up)))) := by
    have hcont : Continuous (fun q : ℝ × ℝ ↦ c * Real.sin (adsExpInvTime q)) := by
      have heq : (fun q : ℝ × ℝ ↦ c * Real.sin (adsExpInvTime q)) =
          fun q ↦ c * Real.sin (Real.arccos (Real.cosh q.1 * Real.cos q.2)) := by
        ext q; rw [adsExpInvTime_apply]
      rw [heq]
      exact continuous_const.mul (Real.continuous_sin.comp
        (Real.continuous_arccos.comp
          ((Real.continuous_cosh.comp continuous_fst).mul
            (Real.continuous_cos.comp continuous_snd))))
    exact (hcont.tendsto (γ t_up)).comp hlim_γ
  have hsh_eq : Real.sinh (γ t_up).1 = c * Real.sin (adsExpInvTime (γ t_up)) :=
    tendsto_nhds_unique hlim_sh
      (hlim_sin.congr' (Eventually.of_forall fun n ↦ (hIoo (rₙ n) (hrₙ_oo n)).2.symm))
  have hθ_tu : (γ t_up).1 = 0 := by
    apply Real.sinh_injective
    rw [hsh_eq, hT_tu, hT_b, Real.sin_pi, mul_zero, Real.sinh_zero]
  have hbd_tu := mem_Icc_boundaries_of_isLipFutureCausalCurveOn hγ ha hle_ub
    ⟨ha_ts.trans hts_tu.le, htu_b⟩
  rw [hθ_tu, abs_zero, Real.sinh_zero, Real.arctan_zero, sub_zero] at hbd_tu
  have hT_tu_pi : Real.arccos (Real.cos (γ t_up).2) = Real.pi := by
    have h1 := hT_tu.trans hT_b
    simpa [adsExpInvTime_apply, hθ_tu] using h1
  have hφ_tu : (γ t_up).2 = Real.pi := by
    have hcos := congrArg Real.cos hT_tu_pi
    rw [Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)] at hcos
    exact Real.injOn_cos hbd_tu ⟨Real.pi_pos.le, le_rfl⟩ hcos
  have hsub := monotoneOn_sub_arctan_sinh_of_isLipFutureCausalCurveOn hγ
    ⟨ha_ts.trans hts_tu.le, htu_b⟩ (right_mem_Icc.mpr hγ.lt.le) htu_b
  have hadd := monotoneOn_add_arctan_sinh_of_isLipFutureCausalCurveOn hγ
    ⟨ha_ts.trans hts_tu.le, htu_b⟩ (right_mem_Icc.mpr hγ.lt.le) htu_b
  dsimp only at hsub hadd
  rw [hθ_tu, hφ_tu, hb, Real.sinh_zero, Real.arctan_zero, sub_zero] at hsub
  rw [hθ_tu, hφ_tu, hb, Real.sinh_zero, Real.arctan_zero, add_zero] at hadd
  have hq_ub := (mem_upperBoundarySet_iff q₁).mp hq
  rw [arctan_sinh_abs] at hq_ub
  have hzero_at : Real.arctan (Real.sinh q₁.1) = 0 :=
    abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
  have hq1_zero : q₁.1 = 0 := by
    apply Real.sinh_injective
    rw [Real.sinh_zero]
    exact Real.arctan_strictMono.injective (by simpa using hzero_at)
  exact hne hq1_zero

/-! ### 3. Complete 5-Region Distance Classification from `(0, 0)` and Arbitrary `(q₀, q₁)` -/

private theorem adsBoost_hyperboloid_coords (q : ℝ × ℝ) (s : ℝ) :
    Real.cosh (adsBoost s q).1 * Real.cos (adsBoost s q).2 =
      Real.cosh s * (Real.cosh q.1 * Real.cos q.2) + Real.sinh s * Real.sinh q.1 ∧
    Real.cosh (adsBoost s q).1 * Real.sin (adsBoost s q).2 = Real.cosh q.1 * Real.sin q.2 ∧
    Real.sinh (adsBoost s q).1 =
      Real.sinh s * (Real.cosh q.1 * Real.cos q.2) + Real.cosh s * Real.sinh q.1 := by
  let p : ℝ → ℝ × ℝ := fun t ↦ adsBoost t q
  let f₁ : ℝ → ℝ := fun t ↦ Real.cosh (p t).1 * Real.cos (p t).2
  let f₂ : ℝ → ℝ := fun t ↦ Real.cosh (p t).1 * Real.sin (p t).2
  let f₃ : ℝ → ℝ := fun t ↦ Real.sinh (p t).1
  have hd1 (t : ℝ) : HasDerivAt (fun τ ↦ (p τ).1) (Real.cos (p t).2) t := by
    have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_adsBoost q t)
    simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', p, killingX3_apply] using h
  have hd2 (t : ℝ) :
      HasDerivAt (fun τ ↦ (p τ).2) (-Real.tanh (p t).1 * Real.sin (p t).2) t := by
    have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_adsBoost q t)
    simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', p, killingX3_apply] using h
  have hf1 (t : ℝ) : HasDerivAt f₁ (f₃ t) t := by
    have h := ((Real.hasDerivAt_cosh (p t).1).comp t (hd1 t)).mul
      ((Real.hasDerivAt_cos (p t).2).comp t (hd2 t))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq EventuallyEq.rfl
    simp only [Function.comp_apply]; dsimp only [f₃]
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos (p t).1).ne']
    linear_combination Real.sinh (p t).1 * Real.cos_sq_add_sin_sq (p t).2
  have hf2 (t : ℝ) : HasDerivAt f₂ 0 t := by
    have h := ((Real.hasDerivAt_cosh (p t).1).comp t (hd1 t)).mul
      ((Real.hasDerivAt_sin (p t).2).comp t (hd2 t))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq EventuallyEq.rfl
    simp only [Function.comp_apply]
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos (p t).1).ne']; ring
  have hf3 (t : ℝ) : HasDerivAt f₃ (f₁ t) t := by
    have h := (Real.hasDerivAt_sinh (p t).1).comp t (hd1 t)
    simpa only [Function.comp_def, f₁] using h
  have hf2_eq : f₂ s = f₂ 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hf2 t).differentiableAt) (fun t ↦ (hf2 t).deriv) s 0
  let gp : ℝ → ℝ := fun t ↦ (f₁ t + f₃ t) * Real.exp (-t)
  let gm : ℝ → ℝ := fun t ↦ (f₁ t - f₃ t) * Real.exp t
  have hgp : gp s = gp 0 := by
    have hder (t : ℝ) : HasDerivAt gp 0 t := by
      have h := ((hf1 t).add (hf3 t)).mul
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg)
      change HasDerivAt ((f₁ + f₃) * (Real.exp ∘ Neg.neg)) 0 t
      exact h.congr_deriv (by simp only [Function.comp_apply, Pi.add_apply]; ring)
    exact is_const_of_deriv_eq_zero (fun t ↦ (hder t).differentiableAt)
      (fun t ↦ (hder t).deriv) s 0
  have hgm : gm s = gm 0 := by
    have hder (t : ℝ) : HasDerivAt gm 0 t := by
      have h := ((hf1 t).sub (hf3 t)).mul (Real.hasDerivAt_exp t)
      change HasDerivAt ((f₁ - f₃) * Real.exp) 0 t
      exact h.congr_deriv (by simp only [Pi.sub_apply]; ring)
    exact is_const_of_deriv_eq_zero (fun t ↦ (hder t).differentiableAt)
      (fun t ↦ (hder t).deriv) s 0
  have hsum : f₁ s + f₃ s = Real.exp s * (f₁ 0 + f₃ 0) := by
    have h := congrArg (· * Real.exp s) hgp
    dsimp only [gp] at h
    have h' : f₁ s + f₃ s = (f₁ 0 + f₃ 0) * Real.exp s := by
      simpa [mul_assoc, ← Real.exp_add, Real.exp_zero] using h
    linarith
  have hdiff : f₁ s - f₃ s = Real.exp (-s) * (f₁ 0 - f₃ 0) := by
    have h := congrArg (· * Real.exp (-s)) hgm
    dsimp only [gm] at h
    have h' : f₁ s - f₃ s = (f₁ 0 - f₃ 0) * Real.exp (-s) := by
      simpa [mul_assoc, ← Real.exp_add, Real.exp_zero] using h
    linarith
  have hp0 : p 0 = q := adsBoost_zero q
  have hf1_0 : f₁ 0 = Real.cosh q.1 * Real.cos q.2 := by simp [f₁, hp0]
  have hf2_0 : f₂ 0 = Real.cosh q.1 * Real.sin q.2 := by simp [f₂, hp0]
  have hf3_0 : f₃ 0 = Real.sinh q.1 := by simp [f₃, hp0]
  have h1 : f₁ s = Real.cosh s * f₁ 0 + Real.sinh s * f₃ 0 := by
    rw [Real.cosh_eq, Real.sinh_eq]; linarith
  have h3 : f₃ s = Real.sinh s * f₁ 0 + Real.cosh s * f₃ 0 := by
    rw [Real.cosh_eq, Real.sinh_eq]; linarith
  exact ⟨by simpa [f₁, p, hf1_0, hf3_0] using h1,
    by simpa [f₂, p, hf2_0] using hf2_eq,
    by simpa [f₃, p, hf1_0, hf3_0] using h3⟩

theorem cosh_fst_mul_cos_snd_adsBoost (s : ℝ) (q : ℝ × ℝ) :
    Real.cosh (adsBoost s q).1 * Real.cos (adsBoost s q).2 =
      Real.cosh s * (Real.cosh q.1 * Real.cos q.2) + Real.sinh s * Real.sinh q.1 :=
  (adsBoost_hyperboloid_coords q s).1

theorem cosh_fst_mul_sin_snd_adsBoost (s : ℝ) (q : ℝ × ℝ) :
    Real.cosh (adsBoost s q).1 * Real.sin (adsBoost s q).2 = Real.cosh q.1 * Real.sin q.2 :=
  (adsBoost_hyperboloid_coords q s).2.1

theorem sinh_fst_adsBoost (s : ℝ) (q : ℝ × ℝ) :
    Real.sinh (adsBoost s q).1 =
      Real.sinh s * (Real.cosh q.1 * Real.cos q.2) + Real.cosh s * Real.sinh q.1 :=
  (adsBoost_hyperboloid_coords q s).2.2

/-- Hyperboloid Lorentz inner pairing for `adsReduceToOrigin q₀ q₁`:
`cosh θ' cos φ' = cosh θ₀ cosh θ₁ cos(φ₁ - φ₀) - sinh θ₀ sinh θ₁`. -/
theorem cosh_fst_mul_cos_snd_adsReduceToOrigin (q₀ q₁ : ℝ × ℝ) :
    Real.cosh (adsReduceToOrigin q₀ q₁).1 * Real.cos (adsReduceToOrigin q₀ q₁).2 =
      Real.cosh q₀.1 * Real.cosh q₁.1 * Real.cos (q₁.2 - q₀.2) -
        Real.sinh q₀.1 * Real.sinh q₁.1 := by
  rw [adsReduceToOrigin_apply, cosh_fst_mul_cos_snd_adsBoost, Real.cosh_neg, Real.sinh_neg]
  ring

/-- `adsReduceToOrigin q₀` maps the conjugate point `(-θ₀, φ₀ + π)` to `(0, π)`. -/
theorem adsReduceToOrigin_conjugate (q₀ : ℝ × ℝ) :
    adsReduceToOrigin q₀ (-q₀.1, q₀.2 + Real.pi) = (0, Real.pi) := by
  rw [adsReduceToOrigin_apply, show q₀.2 + Real.pi - q₀.2 = Real.pi by ring]
  have h1 : (adsBoost (-q₀.1) (-q₀.1, Real.pi)).1 = 0 := by
    apply Real.sinh_injective
    rw [sinh_fst_adsBoost, Real.sinh_neg, Real.cosh_neg, Real.cos_pi, Real.sinh_zero]
    ring
  have h2 : (adsBoost (-q₀.1) (-q₀.1, Real.pi)).2 = Real.pi := by
    have hconst : (adsBoost (-q₀.1) (-q₀.1, Real.pi)).2 =
        (adsBoost 0 (-q₀.1, Real.pi)).2 :=
      is_const_of_deriv_eq_zero
        (fun t ↦ ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_adsBoost (-q₀.1, Real.pi) t)).differentiableAt)
        (fun t ↦ by
          have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
            (hasDerivAt_adsBoost (-q₀.1, Real.pi) t)
          have hsin : Real.sin (adsBoost t (-q₀.1, Real.pi)).2 = 0 := by
            have h0 := cosh_fst_mul_sin_snd_adsBoost t (-q₀.1, Real.pi)
            rw [Real.sin_pi, mul_zero] at h0
            exact (mul_eq_zero.mp h0).resolve_left (Real.cosh_pos _).ne'
          rw [hd.deriv]; simp [killingX3_apply, hsin])
        (-q₀.1) 0
    simpa [adsBoost_zero] using hconst
  exact Prod.ext h1 h2

/-- Lorentzian distance from `q₀ = (θ₀, φ₀)` to its conjugate point `(-θ₀, φ₀ + π)` equals
`ENNReal.ofReal π` (§§1.15, 2.15). -/
theorem dist_conjugate_point (q₀ : ℝ × ℝ) :
    Lorentzian.dist adsTimeOrientation q₀ (-q₀.1, q₀.2 + Real.pi) = ENNReal.ofReal Real.pi := by
  rw [dist_eq_dist_origin_adsReduceToOrigin, adsReduceToOrigin_conjugate]
  exact dist_eq_pi_of_upperBoundary (by simp [mem_upperBoundarySet_iff])

/-- Continuum of optimal trajectories joining an arbitrary `q₀ = (θ₀, φ₀)` to its conjugate
point `(-θ₀, φ₀ + π)` (§§1.15, 2.15). -/
theorem optimal_continuum_conjugate (q₀ : ℝ × ℝ) :
    let Φ := adsReduceToOrigin q₀
    Function.Injective (fun ψ₀ : ℝ ↦ (fun t ↦ Φ.symm (adsExp (ψ₀, t)) : ℝ → ℝ × ℝ)) ∧
      ∀ ψ₀ : ℝ,
        IsLipFutureCausalCurveOn adsTimeOrientation (fun t ↦ Φ.symm (adsExp (ψ₀, t))) 0 Real.pi ∧
        Φ.symm (adsExp (ψ₀, 0)) = q₀ ∧
        Φ.symm (adsExp (ψ₀, Real.pi)) = (-q₀.1, q₀.2 + Real.pi) ∧
        Lorentzian.curveELength adsMetric (fun t ↦ Φ.symm (adsExp (ψ₀, t))) 0 Real.pi =
          ENNReal.ofReal Real.pi := by
  intro Φ
  obtain ⟨hinj0, hcont0⟩ := optimal_continuum_zero_pi
  refine ⟨fun a b hab ↦ hinj0 (funext fun t ↦ Φ.symm.injective (congrFun hab t)), fun ψ₀ ↦ ?_⟩
  obtain ⟨hadm, _, h0, hpi, hlen, _⟩ := hcont0 ψ₀
  refine ⟨Φ.symm.isLipFutureCausalCurveOn_comp hadm.isLipFutureCausalCurveOn, ?_, ?_, ?_⟩
  · rw [h0, ← adsReduceToOrigin_self q₀, Φ.symm_apply_apply]
  · rw [hpi, ← adsReduceToOrigin_conjugate q₀, Φ.symm_apply_apply]
  · rw [show (fun t ↦ Φ.symm (adsExp (ψ₀, t))) = Φ.symm ∘ (fun t ↦ adsExp (ψ₀, t)) from rfl,
      Φ.symm.curveELength_eq, hlen]

/-- Outside the reachable set `reachableSet0`, the Lorentzian distance from `(0, 0)` vanishes. -/
theorem dist_eq_zero_of_not_mem_reachableSet0 {q₁ : ℝ × ℝ} (hq : q₁ ∉ reachableSet0) :
    Lorentzian.dist adsTimeOrientation (0, 0) q₁ = 0 :=
  Lorentzian.dist_eq_zero_of_not_lipCausalLe adsTimeOrientation
    (fun hle ↦ hq ((lipCausalLe_zero_iff_mem_reachableSet0 q₁).mp hle))

/-- **Complete 5-region Lorentzian distance classification from `(0, 0)`** (§§1.9–1.15):
for every `q₁ = (θ₁, φ₁) ∈ ℝ × ℝ`, exactly one of five regions applies:
1. Unreachable (`φ₁ < arctan (sinh |θ₁|)`): `dist = 0`;
2. Lower boundary `∂_- C'` (`φ₁ = arctan (sinh |θ₁|)`): `dist = 0`, attained by abnormal curves;
3. Interior `C'` (`arctan (sinh |θ₁|) < φ₁ < π - arctan (sinh |θ₁|)`):
   `dist = ENNReal.ofReal (arccos (cosh θ₁ * cos φ₁))`, uniquely attained (at unit speed) by
   `optCurve q₁`;
4. Upper boundary `∂_+ C'` (`φ₁ = π - arctan (sinh |θ₁|)`): `dist = ENNReal.ofReal π`, attained
   iff `θ₁ = 0` (by a continuum of normal geodesics);
5. Above upper boundary (`π - arctan (sinh |θ₁|) < φ₁`): `dist = ⊤`, unattained. -/
theorem dist_ads_classification_origin (q₁ : ℝ × ℝ) :
    (q₁.2 < Real.arctan (Real.sinh |q₁.1|) →
      Lorentzian.dist adsTimeOrientation (0, 0) q₁ = 0) ∧
    (q₁ ∈ lowerBoundarySet →
      Lorentzian.dist adsTimeOrientation (0, 0) q₁ = 0) ∧
    (q₁ ∈ expImage →
      Lorentzian.dist adsTimeOrientation (0, 0) q₁ =
        ENNReal.ofReal (Real.arccos (Real.cosh q₁.1 * Real.cos q₁.2))) ∧
    (q₁ ∈ upperBoundarySet →
      Lorentzian.dist adsTimeOrientation (0, 0) q₁ = ENNReal.ofReal Real.pi) ∧
    (Real.pi - Real.arctan (Real.sinh |q₁.1|) < q₁.2 →
      Lorentzian.dist adsTimeOrientation (0, 0) q₁ = ⊤) :=
  ⟨fun hlt ↦ dist_eq_zero_of_not_mem_reachableSet0 (by simpa [mem_reachableSet0_iff] using hlt),
   fun hlb ↦ (dist_lowerBoundary hlb).2,
   fun hexp ↦ by simpa [optTime_apply, adsExpInvTime_apply] using dist_eq_of_mem_expImage hexp,
   fun hub ↦ dist_eq_pi_of_upperBoundary hub,
   fun hab ↦ dist_eq_top_of_above_upperBoundary hab⟩

/-- **Complete 5-region Lorentzian distance classification between arbitrary points `(q₀, q₁)`**
(§§1.9–1.18): reducing `q₀` to `(0, 0)` via `q := adsReduceToOrigin q₀ q₁` determines
`Lorentzian.dist adsTimeOrientation q₀ q₁` across all five regions, with the interior `C'`
distance given in closed form by
`ENNReal.ofReal (arccos (cosh θ₀ cosh θ₁ cos(φ₁ - φ₀) - sinh θ₀ sinh θ₁))`. -/
theorem dist_ads_classification (q₀ q₁ : ℝ × ℝ) :
    let q : ℝ × ℝ := adsReduceToOrigin q₀ q₁
    Lorentzian.dist adsTimeOrientation q₀ q₁ = Lorentzian.dist adsTimeOrientation (0, 0) q ∧
      (LipCausalLe adsTimeOrientation q₀ q₁ ↔ q ∈ reachableSet0) ∧
      (q.2 < Real.arctan (Real.sinh |q.1|) →
        Lorentzian.dist adsTimeOrientation q₀ q₁ = 0) ∧
      (q ∈ lowerBoundarySet →
        Lorentzian.dist adsTimeOrientation q₀ q₁ = 0) ∧
      (q ∈ expImage →
        Lorentzian.dist adsTimeOrientation q₀ q₁ =
          ENNReal.ofReal (Real.arccos
            (Real.cosh q₀.1 * Real.cosh q₁.1 * Real.cos (q₁.2 - q₀.2) -
              Real.sinh q₀.1 * Real.sinh q₁.1))) ∧
      (q ∈ upperBoundarySet →
        Lorentzian.dist adsTimeOrientation q₀ q₁ = ENNReal.ofReal Real.pi) ∧
      (Real.pi - Real.arctan (Real.sinh |q.1|) < q.2 →
        Lorentzian.dist adsTimeOrientation q₀ q₁ = ⊤) := by
  intro q
  have hd : Lorentzian.dist adsTimeOrientation q₀ q₁ =
      Lorentzian.dist adsTimeOrientation (0, 0) q := dist_eq_dist_origin_adsReduceToOrigin q₀ q₁
  have hle : LipCausalLe adsTimeOrientation q₀ q₁ ↔ q ∈ reachableSet0 := by
    rw [← (adsReduceToOrigin q₀).lipCausalLe_iff q₀ q₁, adsReduceToOrigin_self,
      lipCausalLe_zero_iff_mem_reachableSet0]
  have hcls := dist_ads_classification_origin q
  refine ⟨hd, hle, fun h ↦ hd.trans (hcls.1 h), fun h ↦ hd.trans (hcls.2.1 h), fun h ↦ ?_,
    fun h ↦ hd.trans (hcls.2.2.2.1 h), fun h ↦ hd.trans (hcls.2.2.2.2 h)⟩
  rw [hd, hcls.2.2.1 h, cosh_fst_mul_cos_snd_adsReduceToOrigin]

/-! ### 4. Repaired §1.10 Optimal Existence Domain & §1.11 Lower-Boundary Confinement -/

private theorem abs_arctan_sinh (x : ℝ) :
    |Real.arctan (Real.sinh x)| = Real.arctan (Real.sinh |x|) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.arctan_nonneg.mpr (Real.sinh_nonneg_iff.mpr h))]
  · have hle : Real.arctan (Real.sinh x) ≤ 0 := by
      rw [← Real.arctan_zero]
      exact Real.arctan_strictMono.monotone (Real.sinh_nonpos_iff.mpr h)
    rw [abs_of_nonpos h, Real.sinh_neg, Real.arctan_neg, abs_of_nonpos hle]

private theorem interior_reachableSet (q₀ : ℝ × ℝ) :
    interior (reachableSet q₀) =
      {q : ℝ × ℝ | |Real.arctan (Real.sinh q.1) - Real.arctan (Real.sinh q₀.1)| < q.2 - q₀.2} := by
  refine subset_antisymm ?_ ?_
  · intro q hq
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
    have hmem : (q.1, q.2 - ε / 2) ∈ reachableSet q₀ := by
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
      rw [show q.2 - ε / 2 - q.2 = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
      exact max_lt hε (by linarith)
    rw [mem_reachableSet_iff] at hmem
    change |Real.arctan (Real.sinh q.1) - Real.arctan (Real.sinh q₀.1)| < q.2 - q₀.2
    linarith
  · refine interior_maximal (fun q hq ↦ (mem_reachableSet_iff q₀ q).mpr (le_of_lt hq)) ?_
    have hcont : Continuous (fun q : ℝ × ℝ ↦
        (q.2 - q₀.2) - |Real.arctan (Real.sinh q.1) - Real.arctan (Real.sinh q₀.1)|) :=
      (continuous_snd.sub continuous_const).sub
        (((Real.continuous_arctan.comp Real.continuous_sinh).comp continuous_fst).sub
          continuous_const).abs
    have hset : {q : ℝ × ℝ | |Real.arctan (Real.sinh q.1) - Real.arctan (Real.sinh q₀.1)| <
        q.2 - q₀.2} = (fun q : ℝ × ℝ ↦
          (q.2 - q₀.2) - |Real.arctan (Real.sinh q.1) - Real.arctan (Real.sinh q₀.1)|) ⁻¹'
            Ioi 0 := by
      ext q; simp [sub_pos]
    rw [hset]; exact isOpen_Ioi.preimage hcont

private theorem interior_pastReachableSet (q₁ : ℝ × ℝ) :
    interior (pastReachableSet q₁) =
      {q : ℝ × ℝ | |Real.arctan (Real.sinh q₁.1) - Real.arctan (Real.sinh q.1)| < q₁.2 - q.2} := by
  refine subset_antisymm ?_ ?_
  · intro q hq
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
    have hmem : (q.1, q.2 + ε / 2) ∈ pastReachableSet q₁ := by
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
      rw [show q.2 + ε / 2 - q.2 = ε / 2 by ring, abs_of_pos (by linarith)]
      exact max_lt hε (by linarith)
    rw [mem_pastReachableSet_iff] at hmem
    change |Real.arctan (Real.sinh q₁.1) - Real.arctan (Real.sinh q.1)| < q₁.2 - q.2
    linarith
  · refine interior_maximal (fun q hq ↦ (mem_pastReachableSet_iff q₁ q).mpr (le_of_lt hq)) ?_
    have hcont : Continuous (fun q : ℝ × ℝ ↦
        (q₁.2 - q.2) - |Real.arctan (Real.sinh q₁.1) - Real.arctan (Real.sinh q.1)|) :=
      (continuous_const.sub continuous_snd).sub
        (continuous_const.sub
          ((Real.continuous_arctan.comp Real.continuous_sinh).comp continuous_fst)).abs
    have hset : {q : ℝ × ℝ | |Real.arctan (Real.sinh q₁.1) - Real.arctan (Real.sinh q.1)| <
        q₁.2 - q.2} = (fun q : ℝ × ℝ ↦
          (q₁.2 - q.2) - |Real.arctan (Real.sinh q₁.1) - Real.arctan (Real.sinh q.1)|) ⁻¹'
            Ioi 0 := by
      ext q; simp [sub_pos]
    rw [hset]; exact isOpen_Ioi.preimage hcont

private theorem adsReduceToOrigin_lt_upper_iff (q₀ q₁ : ℝ × ℝ) :
    (adsReduceToOrigin q₀ q₁).2 < Real.pi - Real.arctan (Real.sinh |(adsReduceToOrigin q₀ q₁).1|) ↔
      q₁.2 < q₀.2 + Real.pi -
        |Real.arctan (Real.sinh q₁.1) + Real.arctan (Real.sinh q₀.1)| := by
  let Φ := adsReduceToOrigin q₀
  let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toEquiv := Φ.toEquiv
      continuous_toFun := Φ.continuous
      continuous_invFun := Φ.symm.continuous }
  have hpre : e ⁻¹' pastReachableSet (0, Real.pi) = pastReachableSet (-q₀.1, q₀.2 + Real.pi) := by
    ext q
    change Φ q ∈ pastReachableSet (0, Real.pi) ↔ q ∈ pastReachableSet (-q₀.1, q₀.2 + Real.pi)
    rw [mem_pastReachableSet_iff_lipCausalLe, mem_pastReachableSet_iff_lipCausalLe,
      ← adsReduceToOrigin_conjugate q₀, Φ.lipCausalLe_iff]
  have hint := eq_iff_iff.mp
    (congrArg (fun s ↦ q₁ ∈ s) (e.preimage_interior (pastReachableSet (0, Real.pi))))
  rw [hpre, interior_pastReachableSet, interior_pastReachableSet] at hint
  have h1 : |Real.arctan (Real.sinh (0 : ℝ)) - Real.arctan (Real.sinh (Φ q₁).1)| =
      Real.arctan (Real.sinh |(Φ q₁).1|) := by
    rw [Real.sinh_zero, Real.arctan_zero, zero_sub, abs_neg, abs_arctan_sinh]
  have h2 : |Real.arctan (Real.sinh (-q₀.1)) - Real.arctan (Real.sinh q₁.1)| =
      |Real.arctan (Real.sinh q₁.1) + Real.arctan (Real.sinh q₀.1)| := by
    rw [Real.sinh_neg, Real.arctan_neg,
      show -Real.arctan (Real.sinh q₀.1) - Real.arctan (Real.sinh q₁.1) =
        -(Real.arctan (Real.sinh q₁.1) + Real.arctan (Real.sinh q₀.1)) by ring, abs_neg]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hint
  change |Real.arctan (Real.sinh (0 : ℝ)) - Real.arctan (Real.sinh (Φ q₁).1)| <
      Real.pi - (Φ q₁).2 ↔
    |Real.arctan (Real.sinh (-q₀.1)) - Real.arctan (Real.sinh q₁.1)| <
      q₀.2 + Real.pi - q₁.2 at hint
  rw [h1, h2] at hint
  constructor
  · intro h; have h' := hint.mp (by dsimp only [Φ]; linarith); linarith
  · intro h; have h' := hint.mpr (by linarith); dsimp only [Φ] at h'; linarith

private theorem adsReduceToOrigin_gt_lower_iff (q₀ q₁ : ℝ × ℝ) :
    Real.arctan (Real.sinh |(adsReduceToOrigin q₀ q₁).1|) < (adsReduceToOrigin q₀ q₁).2 ↔
      |Real.arctan (Real.sinh q₁.1) - Real.arctan (Real.sinh q₀.1)| < q₁.2 - q₀.2 := by
  let Φ := adsReduceToOrigin q₀
  let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toEquiv := Φ.toEquiv
      continuous_toFun := Φ.continuous
      continuous_invFun := Φ.symm.continuous }
  have hpre : e ⁻¹' reachableSet (0, 0) = reachableSet q₀ := by
    ext q
    change Φ q ∈ reachableSet (0, 0) ↔ q ∈ reachableSet q₀
    rw [mem_reachableSet_iff_lipCausalLe, mem_reachableSet_iff_lipCausalLe,
      ← adsReduceToOrigin_self q₀, Φ.lipCausalLe_iff]
  have hint := eq_iff_iff.mp
    (congrArg (fun s ↦ q₁ ∈ s) (e.preimage_interior (reachableSet (0, 0))))
  rw [hpre, interior_reachableSet, interior_reachableSet] at hint
  have h1 : |Real.arctan (Real.sinh (Φ q₁).1) - Real.arctan (Real.sinh (0 : ℝ))| =
      Real.arctan (Real.sinh |(Φ q₁).1|) := by
    rw [Real.sinh_zero, Real.arctan_zero, sub_zero, abs_arctan_sinh]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hint
  change |Real.arctan (Real.sinh (Φ q₁).1) - Real.arctan (Real.sinh (0 : ℝ))| <
      (Φ q₁).2 - 0 ↔
    |Real.arctan (Real.sinh q₁.1) - Real.arctan (Real.sinh q₀.1)| < q₁.2 - q₀.2 at hint
  rw [h1, sub_zero] at hint
  exact hint

/-- Isometry invariance of the open exponential image: `adsReduceToOrigin q₀ q₁ ∈ expImage`
iff `q₁ ∈ strictOptimalRegion q₀` (§§1.10, 1.18). -/
theorem adsReduceToOrigin_mem_expImage_iff (q₀ q₁ : ℝ × ℝ) :
    adsReduceToOrigin q₀ q₁ ∈ expImage ↔ q₁ ∈ strictOptimalRegion q₀ := by
  rw [mem_expImage_iff, mem_strictOptimalRegion_iff,
    adsReduceToOrigin_gt_lower_iff, adsReduceToOrigin_lt_upper_iff]

/-- Isometry invariance of the optimal existence domain:
`adsReduceToOrigin q₀ q₁ ∈ optimalExistenceSet (0, 0)` iff `q₁ ∈ optimalExistenceSet q₀`
(§§1.10, 1.18). -/
theorem adsReduceToOrigin_mem_optimalExistenceSet_iff (q₀ q₁ : ℝ × ℝ) :
    adsReduceToOrigin q₀ q₁ ∈ optimalExistenceSet (0, 0) ↔ q₁ ∈ optimalExistenceSet q₀ := by
  let Φ := adsReduceToOrigin q₀
  have hreach : Φ q₁ ∈ reachableSet0 ↔ q₁ ∈ reachableSet q₀ := by
    rw [← lipCausalLe_zero_iff_mem_reachableSet0, mem_reachableSet_iff_lipCausalLe,
      ← adsReduceToOrigin_self q₀, Φ.lipCausalLe_iff]
  have hconj : Φ q₁ = (0, Real.pi) ↔ q₁ = (-q₀.1, q₀.2 + Real.pi) := by
    rw [← adsReduceToOrigin_conjugate q₀]
    exact ⟨fun h ↦ Φ.toEquiv.injective h, congrArg Φ⟩
  have h1 : |Real.arctan (Real.sinh (Φ q₁).1) - Real.arctan (Real.sinh (0 : ℝ))| =
      Real.arctan (Real.sinh |(Φ q₁).1|) := by
    rw [Real.sinh_zero, Real.arctan_zero, sub_zero, abs_arctan_sinh]
  have h2 : |Real.arctan (Real.sinh (Φ q₁).1) + Real.arctan (Real.sinh (0 : ℝ))| =
      Real.arctan (Real.sinh |(Φ q₁).1|) := by
    rw [Real.sinh_zero, Real.arctan_zero, add_zero, abs_arctan_sinh]
  rw [mem_optimalExistenceSet_iff, mem_optimalExistenceSet_iff, h1, h2, sub_zero, zero_add,
    neg_zero]
  rw [mem_reachableSet0_iff, mem_reachableSet_iff] at hreach
  rw [hreach, adsReduceToOrigin_lt_upper_iff, hconj]

/-- **Repaired §1.10 characterization at the origin**: for `q₁ ≠ (0, 0)`, an optimal locally
Lipschitz future-pointing causal curve from `(0, 0)` to `q₁` exists iff
`q₁ ∈ optimalExistenceSet (0, 0)`. -/
theorem exists_optimal_curve_origin_iff (q₁ : ℝ × ℝ) (hne : q₁ ≠ (0, 0)) :
    (∃ (γ : ℝ → ℝ × ℝ) (a b : ℝ),
        IsLipFutureCausalCurveOn adsTimeOrientation γ a b ∧
        γ a = (0, 0) ∧ γ b = q₁ ∧
        Lorentzian.curveELength adsMetric γ a b =
          Lorentzian.dist adsTimeOrientation (0, 0) q₁) ↔
      q₁ ∈ optimalExistenceSet (0, 0) := by
  have hopt_iff : q₁ ∈ optimalExistenceSet (0, 0) ↔
      q₁ ∈ lowerBoundarySet ∨ q₁ ∈ expImage ∨ q₁ = (0, Real.pi) := by
    rw [mem_optimalExistenceSet_iff, mem_lowerBoundarySet_iff, mem_expImage_iff]
    have h0 : |Real.arctan (Real.sinh q₁.1) - Real.arctan (Real.sinh (0 : ℝ))| =
        Real.arctan (Real.sinh |q₁.1|) := by
      rw [Real.sinh_zero, Real.arctan_zero, sub_zero, abs_arctan_sinh]
    have h0' : |Real.arctan (Real.sinh q₁.1) + Real.arctan (Real.sinh (0 : ℝ))| =
        Real.arctan (Real.sinh |q₁.1|) := by
      rw [Real.sinh_zero, Real.arctan_zero, add_zero, abs_arctan_sinh]
    rw [h0, h0', sub_zero, zero_add, neg_zero]
    constructor
    · rintro ⟨hle, hlt | rfl⟩
      · rcases hle.eq_or_lt with heq | hgt
        · exact Or.inl heq.symm
        · exact Or.inr (Or.inl ⟨hgt, hlt⟩)
      · exact Or.inr (Or.inr rfl)
    · rintro (heq | ⟨h1, h2⟩ | rfl)
      · refine ⟨heq.ge, Or.inl ?_⟩
        rw [heq]
        have := Real.arctan_lt_pi_div_two (Real.sinh |q₁.1|)
        linarith
      · exact ⟨h1.le, Or.inl h2⟩
      · simp [Real.pi_pos.le]
  rw [hopt_iff]
  constructor
  · rintro ⟨γ, a, b, hγ, ha, hb, hlen⟩
    have hreach : q₁ ∈ reachableSet0 :=
      (lipCausalLe_zero_iff_mem_reachableSet0 q₁).mp
        ((lipCausalLe_iff _ _ _).mpr (Or.inr ⟨γ, a, b, hγ, ha, hb⟩))
    rw [mem_reachableSet0_iff] at hreach
    rcases lt_trichotomy q₁.2 (Real.pi - Real.arctan (Real.sinh |q₁.1|)) with hlt | heq | hgt
    · rcases hreach.eq_or_lt with hlb | hgt_lb
      · exact Or.inl ((mem_lowerBoundarySet_iff q₁).mpr hlb.symm)
      · exact Or.inr (Or.inl ((mem_expImage_iff q₁).mpr ⟨hgt_lb, hlt⟩))
    · by_cases hθ : q₁.1 = 0
      · refine Or.inr (Or.inr (Prod.ext hθ ?_))
        rw [heq, hθ, abs_zero, Real.sinh_zero, Real.arctan_zero, sub_zero]
      · exfalso
        have hub : q₁ ∈ upperBoundarySet := (mem_upperBoundarySet_iff q₁).mpr heq
        exact not_exists_optimal_curve_upperBoundary_ne_zero hub hθ ⟨γ, a, b, hγ, ha, hb, hlen⟩
    · exfalso
      exact not_exists_optimal_curve_above_upperBoundary hgt ⟨γ, a, b, hγ, ha, hb, hlen⟩
  · rintro (hlb | hexp | rfl)
    · have hθ : q₁.1 ≠ 0 := by
        intro h0
        apply hne
        rw [mem_lowerBoundarySet_iff] at hlb
        exact Prod.ext h0 (by simpa [h0] using hlb)
      obtain ⟨γ, u, ξ, t₁, _, hadm, _, h0, h1, hlen⟩ := exists_abnormal_lowerBoundary hlb hθ
      refine ⟨γ, 0, t₁, hadm.isLipFutureCausalCurveOn, h0, h1, ?_⟩
      rw [hlen, (dist_lowerBoundary hlb).2]
    · refine ⟨optCurve q₁, 0, optTime q₁,
        (isAdmissibleControlOn_optCurve hexp).isLipFutureCausalCurveOn,
        optCurve_zero q₁, optCurve_endpoint hexp, ?_⟩
      rw [curveELength_optCurve hexp, dist_eq_of_mem_expImage hexp]
    · obtain ⟨hadm, _, h0, hpi, hlen, hdist⟩ := optimal_continuum_zero_pi.2 0
      exact ⟨fun t ↦ adsExp (0, t), 0, Real.pi, hadm.isLipFutureCausalCurveOn, h0, hpi,
        hlen.trans hdist⟩

/-- **Repaired §1.10 headline theorem for arbitrary initial point `q₀`**: for any `q₀, q₁ ∈ ℝ²`
with `q₁ ≠ q₀`, an optimal locally Lipschitz future-pointing causal trajectory joining `q₀` to
`q₁` exists if and only if `q₁ ∈ optimalExistenceSet q₀`. -/
theorem exists_optimal_curve_iff_mem_optimalExistenceSet (q₀ q₁ : ℝ × ℝ) (hne : q₁ ≠ q₀) :
    (∃ (γ : ℝ → ℝ × ℝ) (a b : ℝ),
        IsLipFutureCausalCurveOn adsTimeOrientation γ a b ∧
        γ a = q₀ ∧ γ b = q₁ ∧
        Lorentzian.curveELength adsMetric γ a b =
          Lorentzian.dist adsTimeOrientation q₀ q₁) ↔
      q₁ ∈ optimalExistenceSet q₀ := by
  let Φ := adsReduceToOrigin q₀
  have hne' : Φ q₁ ≠ (0, 0) := by
    intro h0; apply hne
    exact Φ.toEquiv.injective (h0.trans (adsReduceToOrigin_self q₀).symm)
  rw [← adsReduceToOrigin_mem_optimalExistenceSet_iff q₀ q₁,
    ← exists_optimal_curve_origin_iff (Φ q₁) hne']
  constructor
  · rintro ⟨γ, a, b, hγ, ha, hb, hlen⟩
    refine ⟨Φ ∘ γ, a, b, Φ.isLipFutureCausalCurveOn_comp hγ, ?_, by simp [hb], ?_⟩
    · change Φ (γ a) = (0, 0); rw [ha]; exact adsReduceToOrigin_self q₀
    · rw [Φ.curveELength_eq, hlen, dist_eq_dist_origin_adsReduceToOrigin]
  · rintro ⟨δ, a, b, hδ, ha, hb, hlen⟩
    refine ⟨Φ.symm ∘ δ, a, b, Φ.symm.isLipFutureCausalCurveOn_comp hδ, ?_, ?_, ?_⟩
    · change Φ.symm (δ a) = q₀
      rw [ha, ← adsReduceToOrigin_self q₀, Φ.symm_apply_apply]
    · change Φ.symm (δ b) = q₁; rw [hb, Φ.symm_apply_apply]
    · rw [Φ.symm.curveELength_eq, hlen, ← dist_eq_dist_origin_adsReduceToOrigin]

/-- Direct optimal-trajectory counterexample to the literal §1.10 formula `paperOptimalSet`
(`variantAli.tex:312, 1473`, Erratum 2):
1. At `q₀ = (1, 0)`, `q₁ = (2, arctan(sinh 2) - arctan(sinh 1))` lies outside
   `paperOptimalSet (1, 0)` yet admits an optimal trajectory from `(1, 0)`;
2. At `q₀ = (1, 0)`, `q₂ = (-1, arctan(sinh 2))` lies in `paperOptimalSet (1, 0)` yet admits NO
   optimal trajectory from `(1, 0)`;
3. At `q₀ = (0, 0)`, `(0, π)` lies outside `paperOptimalSet (0, 0)` yet admits an optimal
   trajectory from `(0, 0)`. -/
theorem erratum_paperOptimalSet_optimal_curve_counterexample :
    let q₁ : ℝ × ℝ := (2, Real.arctan (Real.sinh 2) - Real.arctan (Real.sinh 1))
    let q₂ : ℝ × ℝ := (-1, Real.arctan (Real.sinh 2))
    (q₁ ∉ paperOptimalSet (1, 0) ∧
      ∃ (γ : ℝ → ℝ × ℝ) (a b : ℝ),
        IsLipFutureCausalCurveOn adsTimeOrientation γ a b ∧
        γ a = (1, 0) ∧ γ b = q₁ ∧
        Lorentzian.curveELength adsMetric γ a b =
          Lorentzian.dist adsTimeOrientation (1, 0) q₁) ∧
    (q₂ ∈ paperOptimalSet (1, 0) ∧
      ¬ ∃ (γ : ℝ → ℝ × ℝ) (a b : ℝ),
        IsLipFutureCausalCurveOn adsTimeOrientation γ a b ∧
        γ a = (1, 0) ∧ γ b = q₂ ∧
        Lorentzian.curveELength adsMetric γ a b =
          Lorentzian.dist adsTimeOrientation (1, 0) q₂) ∧
    ((0, Real.pi) ∉ paperOptimalSet (0, 0) ∧
      ∃ (γ : ℝ → ℝ × ℝ) (a b : ℝ),
        IsLipFutureCausalCurveOn adsTimeOrientation γ a b ∧
        γ a = (0, 0) ∧ γ b = (0, Real.pi) ∧
        Lorentzian.curveELength adsMetric γ a b =
          Lorentzian.dist adsTimeOrientation (0, 0) (0, Real.pi)) := by
  intro q₁ q₂
  have hce := erratum_paperReachableSet_counterexample
  dsimp only at hce
  have h1_not : q₁ ∉ paperOptimalSet (1, 0) := by
    intro hmem; exact hce.1.2 ((mem_paperReachableSet_iff _ _).mpr
      ((mem_paperOptimalSet_iff _ _).mp hmem).1)
  have h1_mem : q₁ ∈ optimalExistenceSet (1, 0) := by
    rw [mem_optimalExistenceSet_iff]
    have hlt2 : Real.arctan (Real.sinh 2) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have hpos1 : 0 < Real.arctan (Real.sinh 1) :=
      Real.arctan_pos.mpr (Real.sinh_pos_iff.mpr zero_lt_one)
    have hmono : Real.arctan (Real.sinh 1) < Real.arctan (Real.sinh 2) :=
      Real.arctan_strictMono (Real.sinh_strictMono (by norm_num))
    refine ⟨?_, Or.inl ?_⟩
    · rw [abs_of_pos (by linarith)]; dsimp only [q₁]; linarith
    · rw [abs_of_pos (by linarith)]; dsimp only [q₁]; linarith
  have h1_ne : q₁ ≠ (1, 0) := fun h ↦ by
    have := congrArg Prod.fst h; dsimp only [q₁] at this; norm_num at this
  have h2_mem : q₂ ∈ paperOptimalSet (1, 0) := by
    rw [mem_paperOptimalSet_iff]
    have hlt2 : Real.arctan (Real.sinh 2) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have habs : |(-1 : ℝ) - 1| = 2 := by norm_num
    refine ⟨?_, ?_⟩ <;> dsimp only [q₂] <;> rw [habs] <;> linarith
  have h2_not : q₂ ∉ optimalExistenceSet (1, 0) := by
    intro hmem
    exact hce.2.2 ((mem_reachableSet_iff_lipCausalLe (1, 0) q₂).mp
      (optimalExistenceSet_subset_reachableSet (1, 0) hmem))
  have h2_ne : q₂ ≠ (1, 0) := fun h ↦ by
    have := congrArg Prod.fst h; dsimp only [q₂] at this; norm_num at this
  have hpi_not : (0, Real.pi) ∉ paperOptimalSet (0, 0) :=
    erratum_paperOptimalSet_omits_conj_and_shifted.1.2
  have hpi_mem : (0, Real.pi) ∈ optimalExistenceSet (0, 0) :=
    erratum_paperOptimalSet_omits_conj_and_shifted.1.1
  have hpi_ne : ((0 : ℝ), Real.pi) ≠ (0, 0) := fun h ↦ Real.pi_pos.ne' (congrArg Prod.snd h)
  exact ⟨⟨h1_not, (exists_optimal_curve_iff_mem_optimalExistenceSet (1, 0) q₁ h1_ne).mpr h1_mem⟩,
    ⟨h2_mem, fun hex ↦ h2_not ((exists_optimal_curve_iff_mem_optimalExistenceSet (1, 0) q₂ h2_ne).mp
      hex)⟩,
    ⟨hpi_not, (exists_optimal_curve_origin_iff (0, Real.pi) hpi_ne).mpr hpi_mem⟩⟩

/-- Every locally Lipschitz future-pointing causal trajectory joining `(0, 0)` to a point on the
lower boundary `∂_- C'` stays entirely on `∂_- C'` (§1.11: *"one can only move along the
boundary"*). -/
theorem trajectory_mem_lowerBoundarySet_of_endpoint {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hγ : IsLipFutureCausalCurveOn adsTimeOrientation γ a b)
    (ha : γ a = (0, 0)) (hb : γ b ∈ lowerBoundarySet) :
    ∀ t ∈ Icc a b, γ t ∈ lowerBoundarySet := by
  have hmono_sub := monotoneOn_sub_arctan_sinh_of_isLipFutureCausalCurveOn hγ
  have hmono_add := monotoneOn_add_arctan_sinh_of_isLipFutureCausalCurveOn hγ
  rw [mem_lowerBoundarySet_iff] at hb
  intro t ht
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hγ.lt.le
  have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hγ.lt.le
  have hsub_ge : 0 ≤ (γ t).2 - Real.arctan (Real.sinh (γ t).1) := by
    have := hmono_sub ha_mem ht ht.1
    simpa [ha] using this
  have hadd_ge : 0 ≤ (γ t).2 + Real.arctan (Real.sinh (γ t).1) := by
    have := hmono_add ha_mem ht ht.1
    simpa [ha] using this
  have hsub_le : (γ t).2 - Real.arctan (Real.sinh (γ t).1) ≤
      (γ b).2 - Real.arctan (Real.sinh (γ b).1) := hmono_sub ht hb_mem ht.2
  have hadd_le : (γ t).2 + Real.arctan (Real.sinh (γ t).1) ≤
      (γ b).2 + Real.arctan (Real.sinh (γ b).1) := hmono_add ht hb_mem ht.2
  rw [mem_lowerBoundarySet_iff]
  rcases le_total 0 (γ b).1 with hb0 | hb0
  · rw [abs_of_nonneg hb0] at hb
    have hsub0 : (γ t).2 - Real.arctan (Real.sinh (γ t).1) = 0 := by linarith
    have ht0 : 0 ≤ (γ t).1 := by
      by_contra hneg; push Not at hneg
      have hsh : Real.arctan (Real.sinh (γ t).1) < 0 := by
        rw [← Real.arctan_zero]
        exact Real.arctan_strictMono (Real.sinh_neg_iff.mpr hneg)
      linarith
    rw [abs_of_nonneg ht0]; linarith
  · rw [abs_of_nonpos hb0, Real.sinh_neg, Real.arctan_neg] at hb
    have hadd0 : (γ t).2 + Real.arctan (Real.sinh (γ t).1) = 0 := by linarith
    have ht0 : (γ t).1 ≤ 0 := by
      by_contra hpos; push Not at hpos
      have hsh : 0 < Real.arctan (Real.sinh (γ t).1) :=
        Real.arctan_pos.mpr (Real.sinh_pos_iff.mpr hpos)
      linarith
    rw [abs_of_nonpos ht0, Real.sinh_neg, Real.arctan_neg]; linarith

end Papers.arxiv_2407_07172

end
