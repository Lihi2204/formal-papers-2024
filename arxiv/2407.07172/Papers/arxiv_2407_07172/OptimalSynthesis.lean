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

public import Papers.arxiv_2407_07172.ExponentialMap
public import Papers.arxiv_2407_07172.Reachability

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Lower-Boundary Synthesis, Reverse Cauchy–Schwarz Barrier, and Optimal Synthesis in `C'`

Formalization of Sections 1.11–1.13 and 2.11–2.13 of A. Z. Ali and Yu. L. Sachkov,
"Lorentzian anti-de Sitter plane" (`arXiv:2407.07172v1`, Russian original), together with
the counterexample and sharp repair for the lower-boundary formula (Erratum 3) and the
global reverse Cauchy–Schwarz barrier `T(θ, φ) = arccos (cosh θ * cos φ)` on `C' ∪ ∂_+ C'`.
All results are proved under standard Lean axioms only.

## Main declarations

* Lower boundary `∂_- C'` and Erratum 3 (§§1.11, 2.11):
  `Papers.arxiv_2407_07172.lowerBoundarySet`, `upperBoundarySet`,
  `lowerBoundaryCurvePos`, `lowerBoundaryCurveNeg`,
  `curveELength_eq_zero_of_mem_lowerBoundarySet`, `dist_lowerBoundary`,
  `exists_abnormal_lowerBoundary`, `erratum_lowerBoundary_arcsin_false`
* Reverse Cauchy–Schwarz barrier `T(θ, φ) = arccos (cosh θ * cos φ)` on `C' ∪ ∂_+ C'`:
  `Papers.arxiv_2407_07172.mem_Icc_boundaries_of_isLipFutureCausalCurveOn`,
  `reverse_cauchy_schwarz_minkowski`, `curveELength_le_of_le_upperBoundary`,
  `dist_le_of_le_upperBoundary`, `exists_subinterval_const_sinh_div_sin_of_curveELength_eq`
* Optimal synthesis, Mathematica correspondence, and uniqueness in `C'` (§§1.12–1.13, 2.12–2.13):
  `Papers.arxiv_2407_07172.optTime`, `optPsi`, `optCurve`, `optControl`, `optCostate`,
  `isAdmissibleControlOn_optCurve`, `isPMPExtremalOn_optCurve`, `curveELength_optCurve`,
  `dist_eq_of_mem_expImage`, `paperSynthesisTime`, `paperSynthesisPsi`,
  `paperSynthesisCurve`, `mathPsi`, `mathTau1`, `mathTau2`, `mathPh1`, `mathPh2`, `mathTh`,
  `optCurve_eq_paperSynthesisCurve`, `math_formulas_eq_optCurve`, `optCurve_unique_unit_speed`

## Source correspondence

* `variantAli.tex`:
  - §§1.11, 2.11 (`L315–328, L1495–1498`): `lowerBoundaryCurvePos`, `lowerBoundaryCurveNeg`,
    `dist_lowerBoundary`, `exists_abnormal_lowerBoundary`, and `erratum_lowerBoundary_arcsin_false`.
  - §§1.12, 2.12 (`L329–384, L1499–1555`): `optTime`, `optPsi`, `optCurve`,
    `dist_eq_of_mem_expImage`, `paperSynthesisTime`, `paperSynthesisCurve`,
    `optCurve_eq_paperSynthesisCurve`, `optCurve_unique_unit_speed`.
  - §§1.13, 2.13 (`L385–412, L1556–1593`): `mathPsi`, `mathTau1`, `mathTau2`, `mathPh1`,
    `mathPh2`, `mathTh`, `math_formulas_eq_optCurve`.

## Formalization Notes

* Erratum 3 (`variantAli.tex`, §1.11 `L317, L320, L324, L327`): the compiled source writes
  `arcsin (sinh θ)` instead of `arctan (sinh θ)` for the lower boundary `∂_- C'` and its null
  geodesics. At `θ₁ = 1 / 2`, `φ₁ = Real.arcsin (Real.sinh (1 / 2))` lies strictly inside `C'`
  (`expImage`) with strictly positive Lorentzian distance (`erratum_lowerBoundary_arcsin_false`).
-/

public section

open Filter Manifold MeasureTheory Set Topology TauCeti.Manifold
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

namespace Papers.arxiv_2407_07172

/-! ### 0. Auxiliary Boundary, Calculus, and AC Helpers -/

private theorem strictMono_arctan_sinh : StrictMono (fun θ : ℝ ↦ Real.arctan (Real.sinh θ)) :=
  Real.arctan_strictMono.comp Real.sinh_strictMono

private theorem arctan_sinh_abs (θ : ℝ) :
    Real.arctan (Real.sinh |θ|) = |Real.arctan (Real.sinh θ)| := by
  rcases le_total 0 θ with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg]
    simpa only [Real.sinh_zero, Real.arctan_zero] using strictMono_arctan_sinh.monotone h
  · rw [abs_of_nonpos h, Real.sinh_neg, Real.arctan_neg, abs_of_nonpos]
    simpa only [Real.sinh_zero, Real.arctan_zero] using strictMono_arctan_sinh.monotone h

private theorem arctan_sinh_abs_nonneg (θ : ℝ) : 0 ≤ Real.arctan (Real.sinh |θ|) := by
  rw [arctan_sinh_abs]
  exact abs_nonneg _

private theorem arctan_sinh_abs_lt_pi_div_two (θ : ℝ) :
    Real.arctan (Real.sinh |θ|) < Real.pi / 2 :=
  Real.arctan_lt_pi_div_two _

private theorem ac_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : ℝ → E} {g : ℝ → F} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ (f t, g t)) a b := by
  have hadd := Filter.Tendsto.add hf hg
  rw [add_zero] at hadd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) fun x ↦ ?_
  dsimp only; rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦
    max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)

private theorem isLocalLipschitzCurveOn_to_ac {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hab : a ≤ b) (hγ : IsLocalLipschitzCurveOn 𝓘(ℝ, ℝ × ℝ) γ (Icc a b)) :
    AbsolutelyContinuousOnInterval γ a b :=
  ac_prodMk (hγ.absolutelyContinuousOnInterval_comp hab contDiff_fst.contMDiff)
    (hγ.absolutelyContinuousOnInterval_comp hab contDiff_snd.contMDiff)

private theorem curveELength_eq_lintegral {q u : ℝ → ℝ × ℝ} {t₀ t₁ : ℝ}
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

private theorem curveELength_eq_zero_of_const_barrier {γ : ℝ → ℝ × ℝ} {u v : ℝ} (s : ℝ)
    (hγ : IsLipFutureCausalCurveOn adsTimeOrientation γ u v)
    (hconst : ∀ t ∈ Icc u v,
      (γ t).2 + s * Real.arctan (Real.sinh (γ t).1) =
        (γ u).2 + s * Real.arctan (Real.sinh (γ u).1)) (hs : s = 1 ∨ s = -1) :
    Lorentzian.curveELength adsMetric γ u v = 0 := by
  obtain ⟨ctrl, hadm⟩ := (isLipFutureCausalCurveOn_iff_exists_admissibleControl γ u v).mp hγ
  rw [curveELength_eq_lintegral hadm, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
    ← lintegral_zero (μ := volume.restrict (Ioo u v))]
  refine lintegral_congr_ae ?_
  have hae := ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
    ((isAdmissibleControlOn_iff γ ctrl u v).mp hadm).2.2
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ⟨hd, _⟩ ht
  rw [controlField_apply] at hd
  have hd1 : HasDerivAt (fun τ ↦ (γ τ).1) (ctrl t).2 t := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_fst'] using
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have hd2 : HasDerivAt (fun τ ↦ (γ τ).2) ((ctrl t).1 / Real.cosh (γ t).1) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_snd'] using
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have hat := ((hasDerivAt_arctan_sinh (γ t).1).comp t hd1).const_mul s
  have hcomp : HasDerivAt (fun τ ↦ (γ τ).2 + s * Real.arctan (Real.sinh (γ τ).1))
      ((ctrl t).1 / Real.cosh (γ t).1 + s * (1 / Real.cosh (γ t).1 * (ctrl t).2)) t :=
    hd2.add hat
  have hev : (fun τ ↦ (γ τ).2 + s * Real.arctan (Real.sinh (γ τ).1)) =ᶠ[𝓝 t]
      fun _ ↦ (γ u).2 + s * Real.arctan (Real.sinh (γ u).1) :=
    eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) hconst
  have hzero : (ctrl t).1 / Real.cosh (γ t).1 + s * (1 / Real.cosh (γ t).1 * (ctrl t).2) = 0 :=
    hcomp.unique ((hasDerivAt_const t _).congr_of_eventuallyEq hev)
  have hch : 0 < Real.cosh (γ t).1 := Real.cosh_pos (γ t).1
  have hlin : (ctrl t).1 + s * (ctrl t).2 = 0 := by
    have hm := congrArg (· * Real.cosh (γ t).1) hzero
    field_simp [hch.ne'] at hm
    linarith
  have hsq : (ctrl t).1 ^ 2 - (ctrl t).2 ^ 2 = 0 := by
    rcases hs with rfl | rfl
    · rw [show (ctrl t).1 = -(ctrl t).2 by linarith]; ring
    · rw [show (ctrl t).1 = (ctrl t).2 by linarith]; ring
  rw [hsq, Real.sqrt_zero, ENNReal.ofReal_zero]

/-! ### 1. Lower Boundary `∂_- C'`, Upper Boundary `∂_+ C'`, and Erratum 3 (§§1.11, 2.11) -/

/-- Lower boundary `∂_- C' = {(θ, φ) | φ = arctan (sinh |θ|)}` of the exponential image `C'`. -/
def lowerBoundarySet : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.2 = Real.arctan (Real.sinh |q.1|)}

theorem lowerBoundarySet_def :
    lowerBoundarySet = {q : ℝ × ℝ | q.2 = Real.arctan (Real.sinh |q.1|)} := by rfl

@[simp] theorem mem_lowerBoundarySet_iff (q : ℝ × ℝ) :
    q ∈ lowerBoundarySet ↔ q.2 = Real.arctan (Real.sinh |q.1|) := by rfl

/-- Upper boundary `∂_+ C' = {(θ, φ) | φ = π - arctan (sinh |θ|)}` of `C'`. -/
def upperBoundarySet : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.2 = Real.pi - Real.arctan (Real.sinh |q.1|)}

theorem upperBoundarySet_def :
    upperBoundarySet = {q : ℝ × ℝ | q.2 = Real.pi - Real.arctan (Real.sinh |q.1|)} := by rfl

@[simp] theorem mem_upperBoundarySet_iff (q : ℝ × ℝ) :
    q ∈ upperBoundarySet ↔ q.2 = Real.pi - Real.arctan (Real.sinh |q.1|) := by rfl

/-- Abnormal null trajectory tracing the right branch (`θ ≥ 0`) of `∂_- C'` (§1.11). -/
def lowerBoundaryCurvePos (t : ℝ) : ℝ × ℝ := (t, Real.arctan (Real.sinh t))

/-- Abnormal null trajectory tracing the left branch (`θ ≤ 0`) of `∂_- C'` (§1.11). -/
def lowerBoundaryCurveNeg (t : ℝ) : ℝ × ℝ := (-t, -Real.arctan (Real.sinh (-t)))

theorem lowerBoundaryCurvePos_def :
    lowerBoundaryCurvePos = fun t : ℝ ↦ (t, Real.arctan (Real.sinh t)) := by rfl
theorem lowerBoundaryCurveNeg_def :
    lowerBoundaryCurveNeg = fun t : ℝ ↦ (-t, -Real.arctan (Real.sinh (-t))) := by rfl
@[simp] theorem lowerBoundaryCurvePos_apply (t : ℝ) :
    lowerBoundaryCurvePos t = (t, Real.arctan (Real.sinh t)) := by rfl
@[simp] theorem lowerBoundaryCurveNeg_apply (t : ℝ) :
    lowerBoundaryCurveNeg t = (-t, -Real.arctan (Real.sinh (-t))) := by rfl

theorem lowerBoundaryCurvePos_zero : lowerBoundaryCurvePos 0 = (0, 0) := by simp
theorem lowerBoundaryCurveNeg_zero : lowerBoundaryCurveNeg 0 = (0, 0) := by simp

theorem lowerBoundaryCurvePos_eq_abnormalCurvePos (t : ℝ) :
    lowerBoundaryCurvePos t = abnormalCurvePos (0, 0) t := by simp [abnormalCurvePos_apply]

theorem lowerBoundaryCurveNeg_eq_abnormalCurveNeg (t : ℝ) :
    lowerBoundaryCurveNeg t = abnormalCurveNeg (0, 0) t := by simp [abnormalCurveNeg_apply]

private theorem lowerBoundaryCurvePos_eq : lowerBoundaryCurvePos = abnormalCurvePos (0, 0) :=
  funext lowerBoundaryCurvePos_eq_abnormalCurvePos

private theorem lowerBoundaryCurveNeg_eq : lowerBoundaryCurveNeg = abnormalCurveNeg (0, 0) :=
  funext lowerBoundaryCurveNeg_eq_abnormalCurveNeg

theorem isAdmissibleControlOn_lowerBoundaryCurvePos {t₁ : ℝ} (ht : 0 < t₁) :
    IsAdmissibleControlOn lowerBoundaryCurvePos (fun _ ↦ (1, 1)) 0 t₁ := by
  rw [lowerBoundaryCurvePos_eq]; exact (isAdmissibleControlOn_abnormalCurvePos (0, 0) ht).1

theorem isAdmissibleControlOn_lowerBoundaryCurveNeg {t₁ : ℝ} (ht : 0 < t₁) :
    IsAdmissibleControlOn lowerBoundaryCurveNeg (fun _ ↦ (1, -1)) 0 t₁ := by
  rw [lowerBoundaryCurveNeg_eq]; exact (isAdmissibleControlOn_abnormalCurveNeg (0, 0) ht).1

theorem isPMPExtremalOn_lowerBoundaryCurvePos {t₁ : ℝ} (ht : 0 < t₁) :
    IsPMPExtremalOn 0 lowerBoundaryCurvePos
      (fun t ↦ ((Real.cosh t)⁻¹, -1)) (fun _ ↦ (1, 1)) 0 t₁ := by
  rw [lowerBoundaryCurvePos_eq]; simpa using isPMPExtremalOn_abnormalCurvePos (0, 0) ht

theorem isPMPExtremalOn_lowerBoundaryCurveNeg {t₁ : ℝ} (ht : 0 < t₁) :
    IsPMPExtremalOn 0 lowerBoundaryCurveNeg
      (fun t ↦ (-(Real.cosh (-t))⁻¹, -1)) (fun _ ↦ (1, -1)) 0 t₁ := by
  rw [lowerBoundaryCurveNeg_eq]; simpa using isPMPExtremalOn_abnormalCurveNeg (0, 0) ht

theorem curveELength_lowerBoundaryCurvePos {t₁ : ℝ} (ht : 0 < t₁) :
    Lorentzian.curveELength adsMetric lowerBoundaryCurvePos 0 t₁ = 0 := by
  rw [lowerBoundaryCurvePos_eq,
    curveELength_eq_objectiveELength (isAdmissibleControlOn_abnormalCurvePos (0, 0) ht).1]
  exact (isAdmissibleControlOn_abnormalCurvePos (0, 0) ht).2.1

theorem curveELength_lowerBoundaryCurveNeg {t₁ : ℝ} (ht : 0 < t₁) :
    Lorentzian.curveELength adsMetric lowerBoundaryCurveNeg 0 t₁ = 0 := by
  rw [lowerBoundaryCurveNeg_eq,
    curveELength_eq_objectiveELength (isAdmissibleControlOn_abnormalCurveNeg (0, 0) ht).1]
  exact (isAdmissibleControlOn_abnormalCurveNeg (0, 0) ht).2.1

/-- Every locally Lipschitz future-pointing causal curve starting at `(0, 0)` and ending on
`∂_- C'` has zero Lorentzian proper-time length (§§1.11, 2.11). -/
theorem curveELength_eq_zero_of_mem_lowerBoundarySet {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hγ : IsLipFutureCausalCurveOn adsTimeOrientation γ a b)
    (ha : γ a = (0, 0)) (hb : γ b ∈ lowerBoundarySet) :
    Lorentzian.curveELength adsMetric γ a b = 0 := by
  rw [mem_lowerBoundarySet_iff] at hb
  have hsub := monotoneOn_sub_arctan_sinh_of_isLipFutureCausalCurveOn hγ
  have hadd := monotoneOn_add_arctan_sinh_of_isLipFutureCausalCurveOn hγ
  rcases le_total 0 (γ b).1 with hpos | hneg
  · refine curveELength_eq_zero_of_const_barrier (-1) hγ (fun t ht ↦ ?_) (Or.inr rfl)
    have h1 := hsub (left_mem_Icc.mpr hγ.lt.le) ht ht.1
    have h2 := hsub ht (right_mem_Icc.mpr hγ.lt.le) ht.2
    dsimp only at h1 h2; rw [ha, hb, abs_of_nonneg hpos] at *; simp only [Real.sinh_zero,
      Real.arctan_zero, sub_self] at *; linarith
  · refine curveELength_eq_zero_of_const_barrier 1 hγ (fun t ht ↦ ?_) (Or.inl rfl)
    have h1 := hadd (left_mem_Icc.mpr hγ.lt.le) ht ht.1
    have h2 := hadd ht (right_mem_Icc.mpr hγ.lt.le) ht.2
    dsimp only at h1 h2; rw [ha, hb, abs_of_nonpos hneg, Real.sinh_neg, Real.arctan_neg] at *
    simp only [Real.sinh_zero, Real.arctan_zero] at *; linarith

/-- Lorentzian distance from `(0, 0)` to every point on `∂_- C'` vanishes, and every admissible
causal curve reaching `q₁ ∈ ∂_- C'` has zero Lorentzian length (§§1.11, 2.11). -/
theorem dist_lowerBoundary {q₁ : ℝ × ℝ} (hq : q₁ ∈ lowerBoundarySet) :
    (∀ (γ : ℝ → ℝ × ℝ) (a b : ℝ),
      IsLipFutureCausalCurveOn adsTimeOrientation γ a b → γ a = (0, 0) → γ b = q₁ →
      Lorentzian.curveELength adsMetric γ a b = 0) ∧
      Lorentzian.dist adsTimeOrientation (0, 0) q₁ = 0 := by
  have hzero : ∀ (γ : ℝ → ℝ × ℝ) (a b : ℝ),
      IsLipFutureCausalCurveOn adsTimeOrientation γ a b → γ a = (0, 0) → γ b = q₁ →
      Lorentzian.curveELength adsMetric γ a b = 0 := fun γ a b hγ ha hb ↦
    curveELength_eq_zero_of_mem_lowerBoundarySet hγ ha (hb ▸ hq)
  refine ⟨hzero, le_antisymm ?_ bot_le⟩
  rw [Lorentzian.dist_def]
  exact iSup_le fun γ ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun ⟨hγ, ha, hb⟩ ↦
    (hzero γ a b hγ ha hb).le

/-- Every point `q₁ ∈ ∂_- C' \ {(0, 0)}` is joined to `(0, 0)` by an abnormal PMP extremal of
zero Lorentzian length (`lowerBoundaryCurvePos` for `θ₁ > 0`, `lowerBoundaryCurveNeg` for
`θ₁ < 0`). -/
theorem exists_abnormal_lowerBoundary {q₁ : ℝ × ℝ} (hq : q₁ ∈ lowerBoundarySet)
    (hne : q₁.1 ≠ 0) :
    ∃ (q u ξ : ℝ → ℝ × ℝ) (t₁ : ℝ), 0 < t₁ ∧
      IsAdmissibleControlOn q u 0 t₁ ∧ IsPMPExtremalOn 0 q ξ u 0 t₁ ∧
      q 0 = (0, 0) ∧ q t₁ = q₁ ∧ Lorentzian.curveELength adsMetric q 0 t₁ = 0 := by
  rw [mem_lowerBoundarySet_iff] at hq
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨lowerBoundaryCurveNeg, fun _ ↦ (1, -1), fun t ↦ (-(Real.cosh (-t))⁻¹, -1),
      -q₁.1, neg_pos.mpr hneg, isAdmissibleControlOn_lowerBoundaryCurveNeg (neg_pos.mpr hneg),
      isPMPExtremalOn_lowerBoundaryCurveNeg (neg_pos.mpr hneg), lowerBoundaryCurveNeg_zero,
      Prod.ext (by simp) (by simp [hq, abs_of_neg hneg]),
      curveELength_lowerBoundaryCurveNeg (neg_pos.mpr hneg)⟩
  · refine ⟨lowerBoundaryCurvePos, fun _ ↦ (1, 1), fun t ↦ ((Real.cosh t)⁻¹, -1),
      q₁.1, hpos, isAdmissibleControlOn_lowerBoundaryCurvePos hpos,
      isPMPExtremalOn_lowerBoundaryCurvePos hpos, lowerBoundaryCurvePos_zero,
      Prod.ext rfl (by simp [hq, abs_of_pos hpos]), curveELength_lowerBoundaryCurvePos hpos⟩

private theorem sinh_half_lt_one : Real.sinh (1 / 2 : ℝ) < 1 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
  have hexp_lt : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp_neg : 1 / 2 < Real.exp (-(1 / 2 : ℝ)) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]; simpa using hexp_lt
  rw [Real.sinh_eq]; linarith

private theorem arctan_lt_arcsin_of_pos_of_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.arctan x < Real.arcsin x := by
  have hden : 1 < Real.sqrt (1 + x ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + x ^ 2) := Real.sqrt_lt_sqrt zero_le_one (by nlinarith [sq_pos_of_pos hx0])
  have hsin_lt : Real.sin (Real.arctan x) < Real.sin (Real.arcsin x) := by
    rw [Real.sin_arctan, Real.sin_arcsin (by linarith) hx1.le]
    exact div_lt_self hx0 hden
  have hat_mem : Real.arctan x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩
  have has_mem : Real.arcsin x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.neg_pi_div_two_le_arcsin x], Real.arcsin_le_pi_div_two x⟩
  by_contra hle
  exact (not_le_of_gt hsin_lt) (Real.strictMonoOn_sin.monotoneOn has_mem hat_mem (not_lt.mp hle))

/-- **Erratum 3**: disproof of the literal §1.11 lower-boundary formula `φ = arcsin (sinh θ)`
(`variantAli.tex` L317, L320, L324, L327). At `θ₁ = 1 / 2`, `φ₁ = Real.arcsin (Real.sinh (1 / 2))`
lies strictly above `∂_- C'`, belongs to the interior `C'` (`expImage`), and has strictly positive
Lorentzian distance from `(0, 0)`, while the literal curve `t ↦ (t, arcsin (sinh t))` on
`[0, 1 / 2]` has strictly positive Lorentzian length. -/
theorem erratum_lowerBoundary_arcsin_false :
    let q₁ : ℝ × ℝ := (1 / 2, Real.arcsin (Real.sinh (1 / 2)))
    Real.arctan (Real.sinh |(1 / 2 : ℝ)|) < q₁.2 ∧
      q₁ ∉ lowerBoundarySet ∧
      q₁ ∈ expImage ∧
      0 < Lorentzian.dist adsTimeOrientation (0, 0) q₁ ∧
      0 < Lorentzian.curveELength adsMetric (fun t ↦ (t, Real.arcsin (Real.sinh t))) 0 (1 / 2) := by
  have hsh0 : 0 < Real.sinh (1 / 2 : ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  have hsh1 : Real.sinh (1 / 2 : ℝ) < 1 := sinh_half_lt_one
  have hlt_lb : Real.arctan (Real.sinh |(1 / 2 : ℝ)|) < Real.arcsin (Real.sinh (1 / 2)) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact arctan_lt_arcsin_of_pos_of_lt_one hsh0 hsh1
  have hlt_ub : Real.arcsin (Real.sinh (1 / 2 : ℝ)) <
      Real.pi - Real.arctan (Real.sinh |(1 / 2 : ℝ)|) := by
    linarith [Real.arcsin_lt_pi_div_two.mpr hsh1,
      Real.arctan_lt_pi_div_two (Real.sinh |(1 / 2 : ℝ)|)]
  have hmem : ((1 / 2 : ℝ), Real.arcsin (Real.sinh (1 / 2))) ∈ expImage :=
    (mem_expImage_iff _).mpr ⟨hlt_lb, hlt_ub⟩
  have hpos_dist :
      0 < Lorentzian.dist adsTimeOrientation (0, 0) (1 / 2, Real.arcsin (Real.sinh (1 / 2))) := by
    have hp := (mem_expParamDomain_iff _).mp (adsExpInv_mapsTo hmem)
    rw [adsExpInv_apply] at hp
    have hn := isAdmissibleControlOn_normalCurve
      (adsExpInvPsi (1 / 2, Real.arcsin (Real.sinh (1 / 2)))) hp.1
    have hle := Lorentzian.curveELength_le_dist hn.1.isLipFutureCausalCurveOn
    have hend : normalCurve (adsExpInvPsi (1 / 2, Real.arcsin (Real.sinh (1 / 2))))
        (adsExpInvTime (1 / 2, Real.arcsin (Real.sinh (1 / 2)))) =
        (1 / 2, Real.arcsin (Real.sinh (1 / 2))) := by
      simpa [adsExp_apply, adsExpInv_apply] using adsExp_adsExpInv hmem
    rw [normalCurve_zero, hend, curveELength_eq_objectiveELength hn.1, hn.2.2.2] at hle
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hp.1) hle
  have hpos_curve :
      0 < Lorentzian.curveELength adsMetric (fun t ↦ (t, Real.arcsin (Real.sinh t))) 0 (1 / 2) := by
    let γ : ℝ → ℝ × ℝ := fun t ↦ (t, Real.arcsin (Real.sinh t))
    let u : ℝ → ℝ × ℝ := fun t ↦ (Real.cosh t ^ 2 / Real.sqrt (1 - Real.sinh t ^ 2), 1)
    have hsh_abs : ∀ t ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ Real.sinh t ∧ Real.sinh t < 1 := fun t ht ↦
      ⟨Real.sinh_nonneg_iff.mpr ht.1, (Real.sinh_le_sinh.mpr ht.2).trans_lt hsh1⟩
    have hγ_cd : ContDiffOn ℝ 1 γ (Icc (0 : ℝ) (1 / 2)) := fun t ht ↦
      ((contDiffAt_id).prodMk ((Real.contDiffAt_arcsin (by linarith [(hsh_abs t ht).1])
        (hsh_abs t ht).2.ne).comp t Real.contDiff_sinh.contDiffAt)).contDiffWithinAt
    have hch4 (t : ℝ) : (Real.cosh t ^ 2) ^ 2 - (1 - Real.sinh t ^ 2) =
        Real.sinh t ^ 2 * (Real.cosh t ^ 2 + 2) := by
      linear_combination (Real.cosh t ^ 2 + 1) * Real.cosh_sq_sub_sinh_sq t
    have hadm : IsAdmissibleControlOn γ u 0 (1 / 2) := by
      refine (isAdmissibleControlOn_iff _ _ _ _).mpr
        ⟨by norm_num, hγ_cd.contMDiffOn.isLocalLipschitzCurveOn (convex_Icc 0 (1 / 2)), ?_⟩
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hht := hsh_abs t (Ioo_subset_Icc_self ht)
      have h1sub : 0 < 1 - Real.sinh t ^ 2 := by nlinarith
      have hdsin := (Real.hasDerivAt_arcsin (by linarith [hht.1]) hht.2.ne).comp t
        (Real.hasDerivAt_sinh t)
      have hcf : controlField (u t) (γ t) =
          (1, 1 / Real.sqrt (1 - Real.sinh t ^ 2) * Real.cosh t) := by
        rw [controlField_apply]
        ext <;> [rfl; (dsimp only [u, γ]; field_simp [(Real.cosh_pos t).ne'])]
      refine ⟨hcf.symm ▸ (hasDerivAt_id t).prodMk hdsin, (mem_controlSet_iff (u t)).mpr ⟨?_, ?_⟩⟩
      · dsimp only [u]; rw [div_pow, Real.sq_sqrt h1sub.le, one_pow, sub_nonneg, one_le_div h1sub]
        have hnn : 0 ≤ Real.sinh t ^ 2 * (Real.cosh t ^ 2 + 2) := by positivity
        linarith [hch4 t]
      · exact div_pos (sq_pos_of_pos (Real.cosh_pos t)) (Real.sqrt_pos.mpr h1sub)
    rw [curveELength_eq_lintegral hadm]
    let c : ℝ := Real.sqrt (3 * Real.sinh (1 / 4 : ℝ) ^ 2)
    have hsh14 : 0 < Real.sinh (1 / 4 : ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hlow : ∀ t ∈ Ioo (1 / 4 : ℝ) (1 / 2),
        ENNReal.ofReal c ≤ ENNReal.ofReal (Real.sqrt ((u t).1 ^ 2 - (u t).2 ^ 2)) := fun t ht ↦ by
      refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
      have hht := hsh_abs t ⟨by linarith [ht.1], ht.2.le⟩
      have h1sub : 0 < 1 - Real.sinh t ^ 2 := by nlinarith
      dsimp only [u]; rw [div_pow, Real.sq_sqrt h1sub.le, one_pow, div_sub_one h1sub.ne', hch4]
      have hsq_sh : Real.sinh (1 / 4 : ℝ) ^ 2 ≤ Real.sinh t ^ 2 := by
        have := Real.sinh_le_sinh.mpr ht.1.le; nlinarith
      have hch2 : (3 : ℝ) ≤ Real.cosh t ^ 2 + 2 := by nlinarith [Real.one_le_cosh t]
      exact (by nlinarith [sq_nonneg (Real.sinh (1 / 4 : ℝ))] :
        3 * Real.sinh (1 / 4 : ℝ) ^ 2 ≤ Real.sinh t ^ 2 * (Real.cosh t ^ 2 + 2)).trans
        (le_div_self (by positivity) h1sub (by nlinarith [sq_nonneg (Real.sinh t)]))
    calc (0 : ℝ≥0∞) < ENNReal.ofReal c * volume (Ioo (1 / 4 : ℝ) (1 / 2)) := by
          rw [Real.volume_Ioo]
          exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne'
            (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      _ = ∫⁻ _ in Ioo (1 / 4 : ℝ) (1 / 2), ENNReal.ofReal c := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ t in Ioo (1 / 4 : ℝ) (1 / 2), ENNReal.ofReal (Real.sqrt ((u t).1 ^ 2 - (u t).2 ^ 2)) :=
          setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hlow)
      _ ≤ ∫⁻ t in Icc (0 : ℝ) (1 / 2), ENNReal.ofReal (Real.sqrt ((u t).1 ^ 2 - (u t).2 ^ 2)) :=
          lintegral_mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num)))
  exact ⟨hlt_lb, by rw [mem_lowerBoundarySet_iff]; exact hlt_lb.ne', hmem, hpos_dist, hpos_curve⟩

/-! ### 2. Reverse Cauchy–Schwarz Barrier `T(θ, φ) = arccos (cosh θ * cos φ)` on `C' ∪ ∂_+ C'` -/

/-- Any locally Lipschitz future-pointing causal curve starting at `(0, 0)` and ending with
`φ_b ≤ π - arctan (sinh |θ_b|)` remains between the boundaries `∂_- C'` and `∂_+ C'` on the
entire interval `[a, b]`. -/
theorem mem_Icc_boundaries_of_isLipFutureCausalCurveOn {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hγ : IsLipFutureCausalCurveOn adsTimeOrientation γ a b)
    (ha : γ a = (0, 0)) (hb : (γ b).2 ≤ Real.pi - Real.arctan (Real.sinh |(γ b).1|))
    {t : ℝ} (ht : t ∈ Icc a b) :
    Real.arctan (Real.sinh |(γ t).1|) ≤ (γ t).2 ∧
      (γ t).2 ≤ Real.pi - Real.arctan (Real.sinh |(γ t).1|) := by
  have hsub_a := monotoneOn_sub_arctan_sinh_of_isLipFutureCausalCurveOn hγ
    (left_mem_Icc.mpr hγ.lt.le) ht ht.1
  have hadd_a := monotoneOn_add_arctan_sinh_of_isLipFutureCausalCurveOn hγ
    (left_mem_Icc.mpr hγ.lt.le) ht ht.1
  have hsub_b := monotoneOn_sub_arctan_sinh_of_isLipFutureCausalCurveOn hγ
    ht (right_mem_Icc.mpr hγ.lt.le) ht.2
  have hadd_b := monotoneOn_add_arctan_sinh_of_isLipFutureCausalCurveOn hγ
    ht (right_mem_Icc.mpr hγ.lt.le) ht.2
  dsimp only at hsub_a hadd_a hsub_b hadd_b
  rw [ha] at hsub_a hadd_a
  simp only [Real.sinh_zero, Real.arctan_zero, sub_zero, add_zero] at hsub_a hadd_a
  rw [arctan_sinh_abs] at hb ⊢
  have hb_abs := abs_le.mp (show |Real.arctan (Real.sinh (γ b).1)| ≤ Real.pi - (γ b).2 by linarith)
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
    by linarith [abs_le.mpr (show -(Real.pi - (γ t).2) ≤ Real.arctan (Real.sinh (γ t).1) ∧
      Real.arctan (Real.sinh (γ t).1) ≤ Real.pi - (γ t).2 from ⟨by linarith, by linarith⟩)]⟩

/-- Between the lower and upper boundaries `∂_- C'` and `∂_+ C'`, `|cosh θ * cos φ| ≤ 1` and
`0 ≤ φ ≤ π`. -/
theorem abs_cosh_mul_cos_le_one_of_between_boundaries {q : ℝ × ℝ}
    (hlo : Real.arctan (Real.sinh |q.1|) ≤ q.2)
    (hhi : q.2 ≤ Real.pi - Real.arctan (Real.sinh |q.1|)) :
    |Real.cosh q.1 * Real.cos q.2| ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ Real.pi := by
  set a : ℝ := Real.arctan (Real.sinh |q.1|)
  have ha_nn : 0 ≤ a := arctan_sinh_abs_nonneg q.1
  have ha_lt : a < Real.pi / 2 := arctan_sinh_abs_lt_pi_div_two q.1
  have hφ_nn : 0 ≤ q.2 := ha_nn.trans hlo
  have hφ_le : q.2 ≤ Real.pi := hhi.trans (by linarith)
  have hch_pos : 0 < Real.cosh q.1 := Real.cosh_pos q.1
  have hcos_a : Real.cos a = (Real.cosh q.1)⁻¹ := by
    rw [show a = Real.arctan (Real.sinh |q.1|) from rfl, Real.cos_arctan,
      show 1 + Real.sinh |q.1| ^ 2 = Real.cosh q.1 ^ 2 by rw [← Real.cosh_sq', Real.cosh_abs],
      Real.sqrt_sq hch_pos.le, one_div]
  have hc1 : Real.cos q.2 ≤ (Real.cosh q.1)⁻¹ := hcos_a ▸
    Real.strictAntiOn_cos.antitoneOn ⟨ha_nn, by linarith [Real.pi_pos]⟩ ⟨hφ_nn, hφ_le⟩ hlo
  have hc2 : -(Real.cosh q.1)⁻¹ ≤ Real.cos q.2 := by
    have hc2' :=
      Real.strictAntiOn_cos.antitoneOn ⟨hφ_nn, hφ_le⟩ ⟨by linarith [Real.pi_pos], by linarith⟩ hhi
    rwa [Real.cos_pi_sub, hcos_a] at hc2'
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, hφ_nn, hφ_le⟩
  · have h := mul_le_mul_of_nonneg_left hc2 hch_pos.le
    rwa [mul_neg, mul_inv_cancel₀ hch_pos.ne'] at h
  · have h := mul_le_mul_of_nonneg_left hc1 hch_pos.le; rwa [mul_inv_cancel₀ hch_pos.ne'] at h

/-- On `∂_- C'`, the barrier time function `T(θ, φ) = arccos (cosh θ * cos φ)` vanishes. -/
theorem adsExpInvTime_eq_zero_of_mem_lowerBoundarySet {q : ℝ × ℝ} (hq : q ∈ lowerBoundarySet) :
    adsExpInvTime q = 0 := by
  rw [mem_lowerBoundarySet_iff] at hq
  rw [adsExpInvTime_apply, hq, Real.cos_arctan, ← Real.cosh_sq', Real.cosh_abs,
    Real.sqrt_sq (Real.cosh_pos q.1).le, mul_one_div_cancel (Real.cosh_pos q.1).ne',
    Real.arccos_one]

/-- On `∂_+ C'`, the barrier time function `T(θ, φ) = arccos (cosh θ * cos φ)` equals `π`. -/
theorem adsExpInvTime_eq_pi_of_mem_upperBoundarySet {q : ℝ × ℝ} (hq : q ∈ upperBoundarySet) :
    adsExpInvTime q = Real.pi := by
  rw [mem_upperBoundarySet_iff] at hq
  rw [adsExpInvTime_apply, hq, Real.cos_pi_sub, Real.cos_arctan, ← Real.cosh_sq', Real.cosh_abs,
    Real.sqrt_sq (Real.cosh_pos q.1).le, mul_neg, mul_one_div_cancel (Real.cosh_pos q.1).ne',
    Real.arccos_neg_one]

/-- **2D Minkowski Reverse Cauchy–Schwarz inequality** on `C'` (`expImage`):
for `q = (θ, φ) ∈ expImage` and `u = (u₁, u₂) ∈ controlSet`,
`√(u₁² - u₂²) ≤ (u₁ sin φ - u₂ sinh θ cos φ) / √(1 - (cosh θ cos φ)²)`,
with equality if and only if `u₁ sinh θ cos φ = u₂ sin φ`. -/
theorem reverse_cauchy_schwarz_minkowski {q u : ℝ × ℝ}
    (hq : q ∈ expImage) (hu : u ∈ controlSet) :
    let A : ℝ := Real.sin q.2
    let B : ℝ := Real.sinh q.1 * Real.cos q.2
    let D : ℝ := Real.sqrt (1 - (Real.cosh q.1 * Real.cos q.2) ^ 2)
    0 < D ∧ A ^ 2 - B ^ 2 = D ^ 2 ∧ 0 < u.1 * A - u.2 * B ∧
      Real.sqrt (u.1 ^ 2 - u.2 ^ 2) ≤ (u.1 * A - u.2 * B) / D ∧
      (Real.sqrt (u.1 ^ 2 - u.2 ^ 2) = (u.1 * A - u.2 * B) / D ↔ u.1 * B = u.2 * A) := by
  intro A B D
  rcases (mem_expImage_iff_cosh_cos q).mp hq with ⟨habs, hφ0, hφpi⟩
  rcases (mem_controlSet_iff_abs u).mp hu with ⟨hu_abs, hu1⟩
  have h1sub : 0 < 1 - (Real.cosh q.1 * Real.cos q.2) ^ 2 := by
    have hsq : (Real.cosh q.1 * Real.cos q.2) ^ 2 < 1 := by
      simpa [sq_abs] using sq_lt_sq' (abs_lt.mp habs).1 (abs_lt.mp habs).2
    linarith
  have hD_pos : 0 < D := Real.sqrt_pos.mpr h1sub
  have hAB : A ^ 2 - B ^ 2 = D ^ 2 := by
    rw [Real.sq_sqrt h1sub.le]; dsimp only [A, B]
    linear_combination Real.cos_sq_add_sin_sq q.2 + Real.cos q.2 ^ 2 * Real.cosh_sq_sub_sinh_sq q.1
  have hB_lt : |B| < A :=
    abs_lt.mpr (abs_lt_of_sq_lt_sq' (by linarith [sq_pos_of_pos hD_pos])
      (Real.sin_pos_of_pos_of_lt_pi hφ0 hφpi).le)
  have hpos_num : 0 < u.1 * A - u.2 * B := by
    have h1 : u.2 * B ≤ |u.2| * |B| := (le_abs_self _).trans_eq (abs_mul _ _)
    have h2 : |u.2| * |B| ≤ u.1 * |B| := mul_le_mul_of_nonneg_right hu_abs (abs_nonneg _)
    linarith [mul_lt_mul_of_pos_left hB_lt hu1]
  have hid : (u.1 * A - u.2 * B) ^ 2 - (u.1 ^ 2 - u.2 ^ 2) * D ^ 2 = (u.1 * B - u.2 * A) ^ 2 := by
    rw [← hAB]; ring
  have hu_sq : 0 ≤ u.1 ^ 2 - u.2 ^ 2 := ((mem_controlSet_iff u).mp hu).1
  have hsq_le : (Real.sqrt (u.1 ^ 2 - u.2 ^ 2) * D) ^ 2 ≤ (u.1 * A - u.2 * B) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hu_sq]; linarith [sq_nonneg (u.1 * B - u.2 * A)]
  have hmul_le : Real.sqrt (u.1 ^ 2 - u.2 ^ 2) * D ≤ u.1 * A - u.2 * B := by
    nlinarith [Real.sqrt_nonneg (u.1 ^ 2 - u.2 ^ 2)]
  refine ⟨hD_pos, hAB, hpos_num, (le_div_iff₀ hD_pos).mpr hmul_le, ?_⟩
  rw [eq_comm, div_eq_iff hD_pos.ne']
  constructor
  · intro heq
    have hsq : (u.1 * A - u.2 * B) ^ 2 = (u.1 ^ 2 - u.2 ^ 2) * D ^ 2 := by
      rw [heq, mul_pow, Real.sq_sqrt hu_sq]
    linarith [sq_eq_zero_iff.mp (by linarith : (u.1 * B - u.2 * A) ^ 2 = 0)]
  · intro heq
    have hz : (u.1 * B - u.2 * A) ^ 2 = 0 := by rw [heq, sub_self, zero_pow two_ne_zero]
    have hsq : (Real.sqrt (u.1 ^ 2 - u.2 ^ 2) * D) ^ 2 = (u.1 * A - u.2 * B) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hu_sq]; linarith
    nlinarith [mul_nonneg (Real.sqrt_nonneg (u.1 ^ 2 - u.2 ^ 2)) hD_pos.le]

private theorem hasFDerivAt_adsExpInvTime {q : ℝ × ℝ} (hq : q ∈ expImage) :
    let D : ℝ := Real.sqrt (1 - (Real.cosh q.1 * Real.cos q.2) ^ 2)
    HasFDerivAt adsExpInvTime
      ((-(Real.sinh q.1 * Real.cos q.2 / D)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.cosh q.1 * Real.sin q.2 / D) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  intro D
  rcases (mem_expImage_iff_cosh_cos q).mp hq with ⟨habs, _, _⟩
  rcases abs_lt.mp habs with ⟨hlo, hhi⟩
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.cosh p.1)
      ((Real.sinh q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (Real.hasDerivAt_cosh q.1).comp_hasFDerivAt q hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.cos p.2)
      ((-Real.sin q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (Real.hasDerivAt_cos q.2).comp_hasFDerivAt q hasFDerivAt_snd
  have harc := (Real.hasDerivAt_arccos hlo.ne' hhi.ne).comp_hasFDerivAt q (h1.mul h2)
  convert harc using 1
  · ext p; simp [adsExpInvTime_apply]
  · refine ContinuousLinearMap.ext fun v ↦ ?_; simp [D]; ring

private theorem contDiffAt_adsExpInvTime {q : ℝ × ℝ} (hq : q ∈ expImage) :
    ContDiffAt ℝ 1 adsExpInvTime q := by
  have hcd := (contDiffOn_adsExpInv.contDiffAt (isOpen_expImage.mem_nhds hq)).snd
  have heq : (fun p : ℝ × ℝ ↦ (adsExpInv p).2) = adsExpInvTime := by
    ext p; rw [adsExpInv_apply]
  rw [heq] at hcd
  exact hcd.of_le (by simp)

private theorem ratio_deriv_alg {θ φ u₁ u₂ D : ℝ} (hD_ne : D ≠ 0)
    (hAB : Real.sin φ ^ 2 - (Real.sinh θ * Real.cos φ) ^ 2 = D ^ 2)
    (hABeq : u₁ * (Real.sinh θ * Real.cos φ) = u₂ * Real.sin φ) :
    (Real.cosh θ * u₂ * D - Real.sinh θ * (Real.cosh θ * Real.cos φ *
      ((u₁ * Real.sin φ - u₂ * (Real.sinh θ * Real.cos φ)) / D))) / D ^ 2 = 0 := by
  rw [div_eq_zero_iff]; left
  apply mul_right_cancel₀ hD_ne
  rw [zero_mul, sub_mul, mul_assoc (Real.sinh θ), mul_assoc (Real.cosh θ * Real.cos φ),
    div_mul_cancel₀ _ hD_ne]
  have h1 : Real.cosh θ * u₂ * D * D -
      Real.sinh θ * (Real.cosh θ * Real.cos φ *
        (u₁ * Real.sin φ - u₂ * (Real.sinh θ * Real.cos φ))) =
      Real.cosh θ * u₂ * D ^ 2 - Real.cosh θ * (Real.sinh θ * Real.cos φ) *
        (u₁ * Real.sin φ - u₂ * (Real.sinh θ * Real.cos φ)) := by ring
  rw [h1, ← hAB]
  calc Real.cosh θ * u₂ * (Real.sin φ ^ 2 - (Real.sinh θ * Real.cos φ) ^ 2) -
        Real.cosh θ * (Real.sinh θ * Real.cos φ) *
          (u₁ * Real.sin φ - u₂ * (Real.sinh θ * Real.cos φ))
      = Real.cosh θ * Real.sin φ * (u₂ * Real.sin φ - u₁ * (Real.sinh θ * Real.cos φ)) := by ring
    _ = 0 := by rw [hABeq, sub_self, mul_zero]

private theorem curveELength_Icc_expImage_le_and_deriv {γ : ℝ → ℝ × ℝ} {s r : ℝ}
    (hsr : s < r) (hγ : IsLipFutureCausalCurveOn adsTimeOrientation γ s r)
    (hmap : ∀ t ∈ Icc s r, γ t ∈ expImage) :
    AbsolutelyContinuousOnInterval (adsExpInvTime ∘ γ) s r ∧
      (∀ t ∈ Icc s r, ∀ u ∈ Icc s r, t ≤ u → adsExpInvTime (γ t) ≤ adsExpInvTime (γ u)) ∧
      Lorentzian.curveELength adsMetric γ s r ≤
        ENNReal.ofReal (adsExpInvTime (γ r) - adsExpInvTime (γ s)) ∧
      (Lorentzian.curveELength adsMetric γ s r =
        ENNReal.ofReal (adsExpInvTime (γ r) - adsExpInvTime (γ s)) →
        ∀ t ∈ Icc s r,
          Real.sinh (γ t).1 / Real.sin (adsExpInvTime (γ t)) =
            Real.sinh (γ s).1 / Real.sin (adsExpInvTime (γ s))) := by
  obtain ⟨ctrl, hadm⟩ := (isLipFutureCausalCurveOn_iff_exists_admissibleControl γ s r).mp hγ
  have hT_ac : AbsolutelyContinuousOnInterval (adsExpInvTime ∘ γ) s r := by
    refine (isLocalLipschitzCurveOn_to_ac hsr.le hγ.isLocalLipschitzCurveOn).comp_of_contDiffAt ?_
    rintro x ⟨t, ht, rfl⟩; rw [uIcc_of_le hsr.le] at ht
    exact contDiffAt_adsExpInvTime (hmap t ht)
  have hadm_ae := ((isAdmissibleControlOn_iff γ ctrl s r).mp hadm).2.2
  have hae_deriv : ∀ᵐ t ∂(volume.restrict (Icc s r)),
      HasDerivAt γ (controlField (ctrl t) (γ t)) t ∧ ctrl t ∈ controlSet ∧
        HasDerivAt (adsExpInvTime ∘ γ)
          (((ctrl t).1 * Real.sin (γ t).2 -
            (ctrl t).2 * (Real.sinh (γ t).1 * Real.cos (γ t).2)) /
            Real.sqrt (1 - (Real.cosh (γ t).1 * Real.cos (γ t).2) ^ 2)) t ∧
        0 ≤ Real.sqrt ((ctrl t).1 ^ 2 - (ctrl t).2 ^ 2) ∧
        Real.sqrt ((ctrl t).1 ^ 2 - (ctrl t).2 ^ 2) ≤ deriv (adsExpInvTime ∘ γ) t := by
    filter_upwards [hadm_ae, ae_restrict_mem measurableSet_Icc] with t ⟨hd, hu⟩ ht
    have hq : γ t ∈ expImage := hmap t ht
    have hval : (-(Real.sinh (γ t).1 * Real.cos (γ t).2 /
          Real.sqrt (1 - (Real.cosh (γ t).1 * Real.cos (γ t).2) ^ 2)) *
          (controlField (ctrl t) (γ t)).1 +
        (Real.cosh (γ t).1 * Real.sin (γ t).2 /
          Real.sqrt (1 - (Real.cosh (γ t).1 * Real.cos (γ t).2) ^ 2)) *
          (controlField (ctrl t) (γ t)).2) =
        ((ctrl t).1 * Real.sin (γ t).2 -
          (ctrl t).2 * (Real.sinh (γ t).1 * Real.cos (γ t).2)) /
          Real.sqrt (1 - (Real.cosh (γ t).1 * Real.cos (γ t).2) ^ 2) := by
      rw [controlField_apply]; field_simp [(Real.cosh_pos (γ t).1).ne']; ring
    have hTder : HasDerivAt (adsExpInvTime ∘ γ)
        (((ctrl t).1 * Real.sin (γ t).2 -
          (ctrl t).2 * (Real.sinh (γ t).1 * Real.cos (γ t).2)) /
          Real.sqrt (1 - (Real.cosh (γ t).1 * Real.cos (γ t).2) ^ 2)) t := by
      simpa only [Function.comp_def, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, hval] using
        (hasFDerivAt_adsExpInvTime hq).comp_hasDerivAt t hd
    rw [hTder.deriv]
    exact ⟨hd, hu, hTder, Real.sqrt_nonneg _, (reverse_cauchy_schwarz_minkowski hq hu).2.2.2.1⟩
  have hae_nonneg : ∀ᵐ t ∂(volume.restrict (Icc s r)), 0 ≤ deriv (adsExpInvTime ∘ γ) t :=
    hae_deriv.mono fun _ ht ↦ ht.2.2.2.1.trans ht.2.2.2.2
  have hmono : ∀ t ∈ Icc s r, ∀ u ∈ Icc s r, t ≤ u →
      adsExpInvTime (γ t) ≤ adsExpInvTime (γ u) := fun t ht u hu htu ↦ by
    have hftc := (hT_ac.mono (by
      rw [uIcc_of_le htu, uIcc_of_le hsr.le]
      exact Icc_subset_Icc ht.1 hu.2)).integral_deriv_eq_sub_of_finiteDimensional
    dsimp only [Function.comp_apply] at hftc
    have hint_nn : 0 ≤ ∫ τ in t..u, deriv (adsExpInvTime ∘ γ) τ := by
      rw [intervalIntegral.integral_of_le htu]
      exact setIntegral_nonneg_of_ae_restrict (ae_mono
        (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht.1 hu.2)) le_rfl)
        hae_nonneg)
    linarith
  have hT_int : ∫⁻ t in Icc s r, ENNReal.ofReal (deriv (adsExpInvTime ∘ γ) t) =
      ENNReal.ofReal (adsExpInvTime (γ r) - adsExpInvTime (γ s)) := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← ofReal_integral_eq_lintegral_ofReal hT_ac.integrableOn_deriv_Ioc
        (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hae_nonneg),
      ← intervalIntegral.integral_of_le hsr.le, hT_ac.integral_deriv_eq_sub_of_finiteDimensional]
    rfl
  have hle : Lorentzian.curveELength adsMetric γ s r ≤
      ENNReal.ofReal (adsExpInvTime (γ r) - adsExpInvTime (γ s)) := by
    rw [curveELength_eq_lintegral hadm, ← hT_int]
    exact lintegral_mono_ae (hae_deriv.mono fun _ ht ↦ ENNReal.ofReal_le_ofReal ht.2.2.2.2)
  refine ⟨hT_ac, hmono, hle, fun heq ↦ ?_⟩
  let f : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal
    (Real.sqrt (-adsMetric (γ t) (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t) (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t)))
  let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (deriv (adsExpInvTime ∘ γ) t)
  have hf_eq_ctrl : f =ᵐ[volume.restrict (Icc s r)]
      fun t ↦ ENNReal.ofReal (Real.sqrt ((ctrl t).1 ^ 2 - (ctrl t).2 ^ 2)) := by
    filter_upwards [hadm_ae] with t ⟨hd, _⟩
    have hv : curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t =
        (NormedSpace.fromTangentSpace (γ t)).symm (controlField (ctrl t) (γ t)) :=
      (NormedSpace.fromTangentSpace (γ t)).injective (by
        rw [NormedSpace.fromTangentSpace_apply, ContinuousLinearEquiv.apply_symm_apply,
          curveVelocity_eq_deriv, hd.deriv])
    dsimp only [f]; rw [hv, adsMetric_controlField_self_neg]
  have hf_eq_deriv : f =ᵐ[volume.restrict (Icc s r)] fun t ↦ ENNReal.ofReal
      (Real.sqrt (Real.cosh (γ t).1 ^ 2 * (deriv γ t).2 ^ 2 - (deriv γ t).1 ^ 2)) := by
    filter_upwards [hadm_ae] with t _
    have hv : curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t =
        (NormedSpace.fromTangentSpace (γ t)).symm (deriv γ t) :=
      (NormedSpace.fromTangentSpace (γ t)).injective (by
        rw [NormedSpace.fromTangentSpace_apply, ContinuousLinearEquiv.apply_symm_apply,
          curveVelocity_eq_deriv])
    dsimp only [f]; rw [hv, adsMetric_apply, ContinuousLinearEquiv.apply_symm_apply]
    congr 2; ring
  have hf_meas : AEMeasurable f (volume.restrict (Icc s r)) := by
    refine AEMeasurable.congr ?_ hf_eq_deriv.symm
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (Real.continuous_sqrt.measurable.comp_aemeasurable
        (((((Real.continuous_cosh.comp continuous_fst).pow 2).measurable.comp_aemeasurable
          (hγ.continuousOn.aemeasurable measurableSet_Icc)).mul
          ((continuous_snd.pow 2).measurable.comp (measurable_deriv γ)).aemeasurable).sub
          ((continuous_fst.pow 2).measurable.comp (measurable_deriv γ)).aemeasurable))
  have hf_le_g : f ≤ᵐ[volume.restrict (Icc s r)] g := by
    filter_upwards [hf_eq_ctrl, hae_deriv] with t hft ht
    rw [hft]; exact ENNReal.ofReal_le_ofReal ht.2.2.2.2
  have hfin : ∫⁻ t in Icc s r, f t ≠ ⊤ := by
    change Lorentzian.curveELength adsMetric γ s r ≠ ⊤; rw [heq]; exact ENNReal.ofReal_ne_top
  have hsub_zero : ∫⁻ t in Icc s r, (g t - f t) = 0 := by
    rw [lintegral_sub' hf_meas hfin hf_le_g, hT_int,
      show ∫⁻ t in Icc s r, f t = ENNReal.ofReal (adsExpInvTime (γ r) - adsExpInvTime (γ s)) from
        heq, tsub_self]
  have hgf_ae : g - f =ᵐ[volume.restrict (Icc s r)] 0 := (lintegral_eq_zero_iff'
    (((ENNReal.continuous_ofReal.measurable.comp (measurable_deriv _)).aemeasurable).sub
      hf_meas)).mp hsub_zero
  have hae_eq_real : ∀ᵐ t ∂(volume.restrict (Icc s r)),
      (ctrl t).1 * (Real.sinh (γ t).1 * Real.cos (γ t).2) = (ctrl t).2 * Real.sin (γ t).2 := by
    filter_upwards [hf_eq_ctrl, hae_deriv, hgf_ae, hf_le_g, ae_restrict_mem measurableSet_Icc] with
        t hft ht hgf hle_t ht_mem
    have hfg : f t = g t := le_antisymm hle_t (tsub_eq_zero_iff_le.mp hgf)
    rw [hft] at hfg
    have hreal : Real.sqrt ((ctrl t).1 ^ 2 - (ctrl t).2 ^ 2) = deriv (adsExpInvTime ∘ γ) t :=
      (ENNReal.ofReal_eq_ofReal_iff (Real.sqrt_nonneg _)
        ((Real.sqrt_nonneg _).trans ht.2.2.2.2)).mp hfg
    rw [ht.2.2.1.deriv] at hreal
    exact (reverse_cauchy_schwarz_minkowski (hmap t ht_mem) ht.2.1).2.2.2.2.mp hreal
  let qRatio : ℝ → ℝ := fun t ↦ Real.sinh (γ t).1 / Real.sin (adsExpInvTime (γ t))
  have hsin_pos : ∀ t ∈ Icc s r, 0 < Real.sin (adsExpInvTime (γ t)) := fun t ht ↦ by
    have hp := (mem_expParamDomain_iff _).mp (adsExpInv_mapsTo (hmap t ht))
    rw [adsExpInv_apply] at hp; exact Real.sin_pos_of_pos_of_lt_pi hp.1 hp.2
  have hRatio_ac : AbsolutelyContinuousOnInterval qRatio s r :=
    (hγ.isLocalLipschitzCurveOn.absolutelyContinuousOnInterval_comp hsr.le
      (Real.contDiff_sinh.comp contDiff_fst).contMDiff).div
      (hT_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_sin.contDiffAt) fun t ht ↦ by
        rw [uIcc_of_le hsr.le] at ht; exact (hsin_pos t ht).ne'
  have hae_ratio_zero : ∀ᵐ t ∂(volume.restrict (Icc s r)), deriv qRatio t = 0 := by
    filter_upwards [hae_deriv, hae_eq_real, ae_restrict_mem measurableSet_Icc] with
        t ⟨hd, hu, hTder, _⟩ hABeq ht_mem
    have hq : γ t ∈ expImage := hmap t ht_mem
    have hcs := reverse_cauchy_schwarz_minkowski hq hu; dsimp only at hcs
    rcases (mem_expImage_iff_cosh_cos (γ t)).mp hq with ⟨habs, _, _⟩
    have hsinT : Real.sin (adsExpInvTime (γ t)) =
        Real.sqrt (1 - (Real.cosh (γ t).1 * Real.cos (γ t).2) ^ 2) := by
      rw [adsExpInvTime_apply, Real.sin_arccos]
    have hcosT : Real.cos (adsExpInvTime (γ t)) = Real.cosh (γ t).1 * Real.cos (γ t).2 := by
      rw [adsExpInvTime_apply, Real.cos_arccos (abs_lt.mp habs).1.le (abs_lt.mp habs).2.le]
    have hd1 : HasDerivAt (fun τ ↦ (γ τ).1) (ctrl t).2 t := by
      rw [controlField_apply] at hd
      simpa only [Function.comp_def, ContinuousLinearMap.coe_fst'] using
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    have hdiv := ((Real.hasDerivAt_sinh (γ t).1).comp t hd1).div
      ((Real.hasDerivAt_sin (adsExpInvTime (γ t))).comp t hTder)
      (by simpa only [Function.comp_apply] using (hsin_pos t ht_mem).ne')
    have hdiv' : HasDerivAt qRatio _ t := hdiv
    rw [hdiv'.deriv]
    dsimp only [Function.comp_apply]
    rw [hsinT, hcosT]
    exact ratio_deriv_alg hcs.1.ne' hcs.2.1 hABeq
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hst
  · rfl
  · have hftc := (hRatio_ac.mono (by
      rw [uIcc_of_le hst.le, uIcc_of_le hsr.le]
      exact Icc_subset_Icc_right ht.2)).integral_deriv_eq_sub_of_finiteDimensional
    have hint0 : ∫ τ in s..t, deriv qRatio τ = 0 := by
      rw [intervalIntegral.integral_of_le hst.le]
      exact integral_eq_zero_of_ae (ae_mono
        (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) le_rfl)
        hae_ratio_zero)
    exact sub_eq_zero.mp (hftc.symm.trans hint0)

private theorem monotoneOn_Icc_of_Ioo_continuousOn {f : ℝ → ℝ} {u v : ℝ} (_huv : u < v)
    (hcont : ContinuousOn f (Icc u v)) (hmono : MonotoneOn f (Ioo u v)) :
    MonotoneOn f (Icc u v) := by
  intro s hs r hr hsr
  rcases eq_or_lt_of_le hsr with rfl | hlt; · rfl
  let sₙ : ℕ → ℝ := fun n ↦ s + (r - s) / (n + 3 : ℝ)
  let rₙ : ℕ → ℝ := fun n ↦ r - (r - s) / (n + 3 : ℝ)
  have hsr_n : ∀ n : ℕ, s < sₙ n ∧ sₙ n < rₙ n ∧ rₙ n < r := fun n ↦ by
    have hpos : 0 < (r - s) / (n + 3 : ℝ) := div_pos (sub_pos.mpr hlt) (by positivity)
    have h3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith
    have hlt2 : 2 * ((r - s) / (n + 3 : ℝ)) < r - s := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [sub_pos.mpr hlt]
    exact ⟨by dsimp [sₙ]; linarith, by dsimp [sₙ, rₙ]; linarith, by dsimp [rₙ]; linarith⟩
  have hdiv : Tendsto (fun n : ℕ ↦ (r - s) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (3 : ℝ))))
  have hlim_s : Tendsto (fun n ↦ f (sₙ n)) atTop (𝓝 (f s)) := (hcont s hs).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
      simpa [sₙ] using (tendsto_const_nhds (x := s)).add hdiv) (Eventually.of_forall fun n ↦
        ⟨(hs.1.trans_lt (hsr_n n).1).le, ((hsr_n n).2.1.trans (hsr_n n).2.2).le.trans hr.2⟩))
  have hlim_r : Tendsto (fun n ↦ f (rₙ n)) atTop (𝓝 (f r)) := (hcont r hr).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
      simpa [rₙ] using (tendsto_const_nhds (x := r)).sub hdiv) (Eventually.of_forall fun n ↦
        ⟨hs.1.trans ((hsr_n n).1.trans (hsr_n n).2.1).le, (hsr_n n).2.2.le.trans hr.2⟩))
  exact le_of_tendsto_of_tendsto' hlim_s hlim_r fun n ↦ hmono
    ⟨hs.1.trans_lt (hsr_n n).1, ((hsr_n n).2.1.trans (hsr_n n).2.2).trans_le hr.2⟩
    ⟨hs.1.trans_lt ((hsr_n n).1.trans (hsr_n n).2.1), (hsr_n n).2.2.trans_le hr.2⟩
    (hsr_n n).2.1.le

private theorem curveELength_Icc_le_of_Ioo_expImage {γ : ℝ → ℝ × ℝ} {u v : ℝ}
    (huv : u < v) (hγ : IsLipFutureCausalCurveOn adsTimeOrientation γ u v)
    (hIoo : ∀ t ∈ Ioo u v, γ t ∈ expImage) :
    MonotoneOn (adsExpInvTime ∘ γ) (Icc u v) ∧
      Lorentzian.curveELength adsMetric γ u v ≤
        ENNReal.ofReal (adsExpInvTime (γ v) - adsExpInvTime (γ u)) := by
  have hT_cont : ContinuousOn (adsExpInvTime ∘ γ) (Icc u v) := by
    have hT_eq : adsExpInvTime ∘ γ =
        fun t ↦ Real.arccos (Real.cosh (γ t).1 * Real.cos (γ t).2) := by
      ext t; rw [Function.comp_apply, adsExpInvTime_apply]
    rw [hT_eq]
    exact Real.continuous_arccos.comp_continuousOn
      (((Real.continuous_cosh.comp continuous_fst).mul
        (Real.continuous_cos.comp continuous_snd)).comp_continuousOn hγ.continuousOn)
  have hmono_Ioo : MonotoneOn (adsExpInvTime ∘ γ) (Ioo u v) := fun s hs r hr hsr ↦ by
    rcases eq_or_lt_of_le hsr with rfl | hlt
    · rfl
    · exact (curveELength_Icc_expImage_le_and_deriv hlt (hγ.mono hs.1.le hlt hr.2.le)
        fun t ht ↦ hIoo t ⟨hs.1.trans_le ht.1, ht.2.trans_lt hr.2⟩).2.1 s
        (left_mem_Icc.mpr hlt.le) r (right_mem_Icc.mpr hlt.le) hlt.le
  have hmono_Icc : MonotoneOn (adsExpInvTime ∘ γ) (Icc u v) :=
    monotoneOn_Icc_of_Ioo_continuousOn huv hT_cont hmono_Ioo
  refine ⟨hmono_Icc, ?_⟩
  let sₙ : ℕ → ℝ := fun n ↦ u + (v - u) / (2 * (n + 2 : ℝ))
  let rₙ : ℕ → ℝ := fun n ↦ v - (v - u) / (2 * (n + 2 : ℝ))
  have hsr_n : ∀ n : ℕ, u < sₙ n ∧ sₙ n < rₙ n ∧ rₙ n < v := fun n ↦ by
    have hpos : 0 < (v - u) / (2 * (n + 2 : ℝ)) := div_pos (sub_pos.mpr huv) (by positivity)
    have h4 : (4 : ℝ) ≤ 2 * (n + 2 : ℝ) := by norm_cast; omega
    have hlt : 2 * ((v - u) / (2 * (n + 2 : ℝ))) < v - u := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [sub_pos.mpr huv]
    exact ⟨by dsimp [sₙ]; linarith, by dsimp [sₙ, rₙ]; linarith, by dsimp [rₙ]; linarith⟩
  have hIoo_eq : Ioo u v = ⋃ n : ℕ, Icc (sₙ n) (rₙ n) := by
    ext t; simp only [mem_Ioo, mem_iUnion, mem_Icc]
    constructor
    · rintro ⟨hut, htv⟩
      obtain ⟨n, hn⟩ := exists_nat_gt ((v - u) / (2 * min (t - u) (v - t)))
      have hmin_pos : 0 < min (t - u) (v - t) := lt_min (sub_pos.mpr hut) (sub_pos.mpr htv)
      have h1 := (div_lt_iff₀ (by positivity)).mp hn
      have hdiv : (v - u) / (2 * (n + 2 : ℝ)) < min (t - u) (v - t) := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      exact ⟨n, by dsimp [sₙ]; linarith [min_le_left (t - u) (v - t)],
        by dsimp [rₙ]; linarith [min_le_right (t - u) (v - t)]⟩
    · rintro ⟨n, h1, h2⟩
      exact ⟨(hsr_n n).1.trans_le h1, h2.trans_lt (hsr_n n).2.2⟩
  have hstep_le : ∀ m n : ℕ, m ≤ n →
      (v - u) / (2 * (n + 2 : ℝ)) ≤ (v - u) / (2 * (m + 2 : ℝ)) := fun m n hmn ↦
    div_le_div_of_nonneg_left (sub_pos.mpr huv).le (by positivity)
      (mul_le_mul_of_nonneg_left (add_le_add_left (Nat.cast_le.mpr hmn) 2) two_pos.le)
  have hdir : Directed (· ⊆ ·) (fun n : ℕ ↦ Icc (sₙ n) (rₙ n)) := fun m n ↦
    ⟨max m n,
      Icc_subset_Icc (add_le_add_right (hstep_le m (max m n) (le_max_left m n)) u)
        (sub_le_sub_left (hstep_le m (max m n) (le_max_left m n)) v),
      Icc_subset_Icc (add_le_add_right (hstep_le n (max m n) (le_max_right m n)) u)
        (sub_le_sub_left (hstep_le n (max m n) (le_max_right m n)) v)⟩
  rw [Lorentzian.curveELength_def, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, hIoo_eq,
    setLIntegral_iUnion_of_directed _ hdir]
  refine iSup_le fun n ↦ ?_
  rcases hsr_n n with ⟨hus, hsr, hrv⟩
  have hn_le := (curveELength_Icc_expImage_le_and_deriv hsr (hγ.mono hus.le hsr hrv.le)
    fun t ht ↦ hIoo t ⟨hus.trans_le ht.1, ht.2.trans_lt hrv⟩).2.2.1
  rw [Lorentzian.curveELength_def] at hn_le
  refine hn_le.trans (ENNReal.ofReal_le_ofReal ?_)
  exact sub_le_sub (hmono_Icc ⟨(hus.trans hsr).le, hrv.le⟩ (right_mem_Icc.mpr huv.le) hrv.le)
    (hmono_Icc (left_mem_Icc.mpr huv.le) ⟨hus.le, (hsr.trans hrv).le⟩ hus.le)

private theorem barrier_interval_partition {γ : ℝ → ℝ × ℝ} {a b s : ℝ}
    (hγ : IsLipFutureCausalCurveOn adsTimeOrientation γ a b)
    (hs : s = 1 ∨ s = -1)
    (ha0 : (γ a).2 + s * Real.arctan (Real.sinh (γ a).1) = 0)
    (hb_pos : 0 < (γ b).2 + s * Real.arctan (Real.sinh (γ b).1))
    (hb_le : (γ b).2 + s * Real.arctan (Real.sinh (γ b).1) ≤ Real.pi) :
    let g : ℝ → ℝ := fun t ↦ (γ t).2 + s * Real.arctan (Real.sinh (γ t).1)
    ∃ t_s u_s : ℝ, a ≤ t_s ∧ t_s < b ∧ a < u_s ∧ u_s ≤ b ∧
      g t_s = 0 ∧ (∀ t ∈ Icc a t_s, g t = 0) ∧
      Lorentzian.curveELength adsMetric γ a t_s = 0 ∧
      (∀ t ∈ Ioc t_s b, 0 < g t) ∧ (∀ t ∈ Ico a u_s, g t < Real.pi) ∧
      (u_s < b → ∀ t ∈ Icc u_s b, g t = Real.pi) ∧
      (u_s < b → Lorentzian.curveELength adsMetric γ u_s b = 0) := by
  intro g
  have hg_mono : MonotoneOn g (Icc a b) := by
    rcases hs with rfl | rfl
    · simpa [g] using monotoneOn_add_arctan_sinh_of_isLipFutureCausalCurveOn hγ
    · convert monotoneOn_sub_arctan_sinh_of_isLipFutureCausalCurveOn hγ using 2; ring
  have hg_cont : ContinuousOn g (Icc a b) :=
    (continuous_snd.comp_continuousOn hγ.continuousOn).add
      (continuousOn_const.mul ((Real.continuous_arctan.comp Real.continuous_sinh).comp
        continuous_fst |>.comp_continuousOn hγ.continuousOn))
  have hg_bdd : ∀ t ∈ Icc a b, 0 ≤ g t ∧ g t ≤ Real.pi := fun t ht ↦
    ⟨ha0 ▸ hg_mono (left_mem_Icc.mpr hγ.lt.le) ht ht.1,
      (hg_mono ht (right_mem_Icc.mpr hγ.lt.le) ht.2).trans hb_le⟩
  let S : Set ℝ := {t ∈ Icc a b | g t = 0}
  have hS_closed : IsClosed S := by
    rw [show S = Icc a b ∩ (Icc a b ∩ g ⁻¹' {0}) by ext t; simp [S]]
    exact isClosed_Icc.inter (hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
  have hS_bdd : BddAbove S := ⟨b, fun _ ht ↦ ht.1.2⟩
  let t_s : ℝ := sSup S
  have ht_mem : t_s ∈ S := hS_closed.csSup_mem ⟨a, left_mem_Icc.mpr hγ.lt.le, ha0⟩ hS_bdd
  have ht_lt_b : t_s < b := lt_of_le_of_ne ht_mem.1.2 fun h ↦
    hb_pos.ne' (h ▸ ht_mem.2)
  have hg_zero_Icc : ∀ t ∈ Icc a t_s, g t = 0 := fun t ht ↦
    le_antisymm ((hg_mono ⟨ht.1, ht.2.trans ht_mem.1.2⟩ ht_mem.1 ht.2).trans_eq ht_mem.2)
      (hg_bdd t ⟨ht.1, ht.2.trans ht_mem.1.2⟩).1
  have hlen_a : Lorentzian.curveELength adsMetric γ a t_s = 0 := by
    rcases eq_or_lt_of_le ht_mem.1.1 with heq | hlt
    · rw [← heq, Lorentzian.curveELength_self]
    · exact curveELength_eq_zero_of_const_barrier s (hγ.mono le_rfl hlt ht_lt_b.le)
        (fun t ht ↦ show g t = g a by rw [hg_zero_Icc t ht, hg_zero_Icc a ⟨le_rfl, ht_mem.1.1⟩]) hs
  have hg_pos_Ioc : ∀ t ∈ Ioc t_s b, 0 < g t := fun t ht ↦ by
    have ht_Icc : t ∈ Icc a b := ⟨ht_mem.1.1.trans ht.1.le, ht.2⟩
    exact lt_of_le_of_ne (hg_bdd t ht_Icc).1 fun h ↦
      (not_le_of_gt ht.1) (le_csSup hS_bdd ⟨ht_Icc, h.symm⟩)
  let U : Set ℝ := {t ∈ Icc a b | g t = Real.pi}
  have hU_closed : IsClosed U := by
    rw [show U = Icc a b ∩ (Icc a b ∩ g ⁻¹' {Real.pi}) by ext t; simp [U]]
    exact isClosed_Icc.inter (hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
  classical
  let u_s : ℝ := if U.Nonempty then sInf U else b
  have hu_gt : a < u_s ∧ u_s ≤ b ∧ (u_s < b → u_s ∈ U) := by
    by_cases hne : U.Nonempty
    · have hm : sInf U ∈ U := hU_closed.csInf_mem hne ⟨a, fun _ ht ↦ ht.1.1⟩
      have hne_a : a ≠ sInf U := fun h ↦ by
        have hm2 : g a = Real.pi := h ▸ hm.2
        dsimp only [g] at hm2; linarith [Real.pi_pos]
      simp only [u_s, hne, ↓reduceIte]
      exact ⟨lt_of_le_of_ne hm.1.1 hne_a, hm.1.2, fun _ ↦ hm⟩
    · simp only [u_s, hne, ↓reduceIte]
      exact ⟨hγ.lt, le_rfl, fun h ↦ absurd h (lt_irrefl b)⟩
  have hg_lt_pi : ∀ t ∈ Ico a u_s, g t < Real.pi := fun t ht ↦ by
    have ht_Icc : t ∈ Icc a b := ⟨ht.1, ht.2.le.trans hu_gt.2.1⟩
    refine lt_of_le_of_ne (hg_bdd t ht_Icc).2 fun h ↦ ?_
    have hne_u : U.Nonempty := ⟨t, ht_Icc, h⟩
    have hle : u_s ≤ t := by
      simp only [u_s, hne_u, ↓reduceIte]; exact csInf_le ⟨a, fun _ hx ↦ hx.1.1⟩ ⟨ht_Icc, h⟩
    exact not_le_of_gt ht.2 hle
  have hg_pi_Icc : u_s < b → ∀ t ∈ Icc u_s b, g t = Real.pi := fun hlt t ht ↦
    le_antisymm (hg_bdd t ⟨hu_gt.1.le.trans ht.1, ht.2⟩).2
      ((hu_gt.2.2 hlt).2 ▸ hg_mono (hu_gt.2.2 hlt).1 ⟨hu_gt.1.le.trans ht.1, ht.2⟩ ht.1)
  have hlen_u : u_s < b → Lorentzian.curveELength adsMetric γ u_s b = 0 := fun hlt ↦
    curveELength_eq_zero_of_const_barrier s (hγ.mono hu_gt.1.le hlt le_rfl)
      (fun t ht ↦ show g t = g u_s by
        rw [hg_pi_Icc hlt t ht, hg_pi_Icc hlt u_s ⟨le_rfl, hlt.le⟩]) hs
  exact ⟨t_s, u_s, ht_mem.1.1, ht_lt_b, hu_gt.1, hu_gt.2.1, ht_mem.2, hg_zero_Icc, hlen_a,
    hg_pos_Ioc, hg_lt_pi, hg_pi_Icc, hlen_u⟩

private theorem boundary_partition_exists {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hγ : IsLipFutureCausalCurveOn adsTimeOrientation γ a b)
    (ha : γ a = (0, 0)) (hb : (γ b).2 ≤ Real.pi - Real.arctan (Real.sinh |(γ b).1|))
    (hnot : γ b ∉ lowerBoundarySet) :
    ∃ t_star t_up : ℝ, a ≤ t_star ∧ t_star < t_up ∧ t_up ≤ b ∧
      Lorentzian.curveELength adsMetric γ a t_star = 0 ∧
      Lorentzian.curveELength adsMetric γ t_up b = 0 ∧
      adsExpInvTime (γ t_star) = 0 ∧ adsExpInvTime (γ t_up) = adsExpInvTime (γ b) ∧
      (∀ t ∈ Ioo t_star t_up, γ t ∈ expImage) := by
  have hmem_bd : ∀ t ∈ Icc a b,
      Real.arctan (Real.sinh |(γ t).1|) ≤ (γ t).2 ∧
        (γ t).2 ≤ Real.pi - Real.arctan (Real.sinh |(γ t).1|) :=
    fun t ht ↦ mem_Icc_boundaries_of_isLipFutureCausalCurveOn hγ ha hb ht
  have hga : ∀ s : ℝ, (γ a).2 + s * Real.arctan (Real.sinh (γ a).1) = 0 := fun _ ↦ by simp [ha]
  have hgb : ∀ s : ℝ, s = 1 ∨ s = -1 →
      0 < (γ b).2 + s * Real.arctan (Real.sinh (γ b).1) ∧
        (γ b).2 + s * Real.arctan (Real.sinh (γ b).1) ≤ Real.pi := fun s hs ↦ by
    obtain ⟨hlo, hhi⟩ := hmem_bd b (right_mem_Icc.mpr hγ.lt.le)
    have hlt := lt_of_le_of_ne hlo (Ne.symm ((mem_lowerBoundarySet_iff _).mp.mt hnot))
    rw [arctan_sinh_abs] at hlo hlt hhi
    rcases hs with rfl | rfl <;> exact ⟨by linarith [abs_lt.mp hlt], by
      linarith [abs_le.mp (show |Real.arctan (Real.sinh (γ b).1)| ≤ Real.pi - (γ b).2 by linarith)]⟩
  obtain ⟨t₁, u₁, ha_t1, ht1_b, ha_u1, hu1_b, ht1_0, hg1_0, hlen1, hg1_pos, hg1_lt, hg1_pi,
      hlen_u1⟩ :=
    barrier_interval_partition hγ (Or.inr rfl) (hga (-1)) (hgb (-1) (Or.inr rfl)).1
      (hgb (-1) (Or.inr rfl)).2
  obtain ⟨t₂, u₂, ha_t2, ht2_b, ha_u2, hu2_b, ht2_0, hg2_0, hlen2, hg2_pos, hg2_lt, hg2_pi,
      hlen_u2⟩ :=
    barrier_interval_partition hγ (Or.inl rfl) (hga 1) (hgb 1 (Or.inl rfl)).1
      (hgb 1 (Or.inl rfl)).2
  let t_star : ℝ := max t₁ t₂
  let t_up : ℝ := min u₁ u₂
  have ha_ts : a ≤ t_star := le_max_of_le_left ha_t1
  have hts_b : t_star < b := max_lt ht1_b ht2_b
  have ha_tu : a < t_up := lt_min ha_u1 ha_u2
  have htu_b : t_up ≤ b := min_le_of_left_le hu1_b
  have mem_lb_of_eq : ∀ {t : ℝ}, t ∈ Icc a b →
      ((γ t).2 + (-1) * Real.arctan (Real.sinh (γ t).1) = 0 ∨
        (γ t).2 + 1 * Real.arctan (Real.sinh (γ t).1) = 0) → γ t ∈ lowerBoundarySet := by
    intro t ht hor
    have hlo := (hmem_bd t ht).1
    rw [arctan_sinh_abs] at hlo; rw [mem_lowerBoundarySet_iff, arctan_sinh_abs]
    rcases hor with h | h
    · exact le_antisymm
        ((le_abs_self (Real.arctan (Real.sinh (γ t).1))).trans_eq' (by linarith)) hlo
    · refine le_antisymm ?_ hlo
      rw [show (γ t).2 = -Real.arctan (Real.sinh (γ t).1) by linarith, ← abs_neg]
      exact le_abs_self _
  have mem_ub_of_eq : ∀ {t : ℝ}, t ∈ Icc a b →
      ((γ t).2 + (-1) * Real.arctan (Real.sinh (γ t).1) = Real.pi ∨
        (γ t).2 + 1 * Real.arctan (Real.sinh (γ t).1) = Real.pi) → γ t ∈ upperBoundarySet := by
    intro t ht hor
    have hhi := (hmem_bd t ht).2
    rw [arctan_sinh_abs] at hhi; rw [mem_upperBoundarySet_iff, arctan_sinh_abs]
    have hnn : 0 ≤ Real.pi - (γ t).2 := by
      linarith [abs_nonneg (Real.arctan (Real.sinh (γ t).1))]
    rcases hor with h | h
    · rw [show Real.arctan (Real.sinh (γ t).1) = -(Real.pi - (γ t).2) by linarith,
        abs_neg, abs_of_nonneg hnn]; ring
    · rw [show Real.arctan (Real.sinh (γ t).1) = Real.pi - (γ t).2 by linarith,
        abs_of_nonneg hnn]; ring
  have hts_lb : γ t_star ∈ lowerBoundarySet := by
    refine mem_lb_of_eq ⟨ha_ts, hts_b.le⟩ ?_
    rcases le_total t₁ t₂ with hle | hle
    · right; simpa only [t_star, max_eq_right hle] using ht2_0
    · left; simpa only [t_star, max_eq_left hle] using ht1_0
  have hlen_ts : Lorentzian.curveELength adsMetric γ a t_star = 0 := by
    rcases le_total t₁ t₂ with hle | hle
    · simpa only [t_star, max_eq_right hle] using hlen2
    · simpa only [t_star, max_eq_left hle] using hlen1
  have hlen_tu : Lorentzian.curveELength adsMetric γ t_up b = 0 := by
    rcases le_total u₁ u₂ with hle | hle
    · rw [show t_up = u₁ from min_eq_left hle]
      rcases eq_or_lt_of_le hu1_b with heq | hlt <;>
        [rw [heq, Lorentzian.curveELength_self]; exact hlen_u1 hlt]
    · rw [show t_up = u₂ from min_eq_right hle]
      rcases eq_or_lt_of_le hu2_b with heq | hlt <;>
        [rw [heq, Lorentzian.curveELength_self]; exact hlen_u2 hlt]
  have htu_ub : ∀ t ∈ Icc t_up b, t_up < b → γ t ∈ upperBoundarySet := fun t ht hlt ↦ by
    refine mem_ub_of_eq ⟨ha_tu.le.trans ht.1, ht.2⟩ ?_
    rcases le_total u₁ u₂ with hle | hle
    · left; exact hg1_pi ((min_eq_left hle).symm ▸ hlt) t ((min_eq_left hle).symm ▸ ht)
    · right; exact hg2_pi ((min_eq_right hle).symm ▸ hlt) t ((min_eq_right hle).symm ▸ ht)
  have hT_tu : adsExpInvTime (γ t_up) = adsExpInvTime (γ b) := by
    rcases eq_or_lt_of_le htu_b with heq | hlt
    · rw [heq]
    · rw [adsExpInvTime_eq_pi_of_mem_upperBoundarySet (htu_ub t_up ⟨le_rfl, hlt.le⟩ hlt),
        adsExpInvTime_eq_pi_of_mem_upperBoundarySet (htu_ub b ⟨hlt.le, le_rfl⟩ hlt)]
  have hts_lt_tu : t_star < t_up := by
    by_contra hle
    have htu_le : t_up ≤ t_star := not_lt.mp hle
    have hlt_b : t_up < b := htu_le.trans_lt hts_b
    have hpi := adsExpInvTime_eq_pi_of_mem_upperBoundarySet (htu_ub t_up ⟨le_rfl, hlt_b.le⟩ hlt_b)
    have htu_lb : γ t_up ∈ lowerBoundarySet := by
      refine mem_lb_of_eq ⟨ha_tu.le, htu_b⟩ ?_
      rcases le_total t₁ t₂ with hle' | hle'
      · right; exact hg2_0 t_up ⟨ha_tu.le, htu_le.trans_eq (max_eq_right hle')⟩
      · left; exact hg1_0 t_up ⟨ha_tu.le, htu_le.trans_eq (max_eq_left hle')⟩
    linarith [adsExpInvTime_eq_zero_of_mem_lowerBoundarySet htu_lb, Real.pi_pos]
  refine ⟨t_star, t_up, ha_ts, hts_lt_tu, htu_b, hlen_ts, hlen_tu,
    adsExpInvTime_eq_zero_of_mem_lowerBoundarySet hts_lb, hT_tu, fun t ht ↦ ?_⟩
  have h1 := hg1_pos t ⟨(le_max_left t₁ t₂).trans_lt ht.1, ht.2.le.trans htu_b⟩
  have h2 := hg2_pos t ⟨(le_max_right t₁ t₂).trans_lt ht.1, ht.2.le.trans htu_b⟩
  have h3 := hg1_lt t ⟨ha_ts.trans ht.1.le, ht.2.trans_le (min_le_left u₁ u₂)⟩
  have h4 := hg2_lt t ⟨ha_ts.trans ht.1.le, ht.2.trans_le (min_le_right u₁ u₂)⟩
  rw [mem_expImage_iff, arctan_sinh_abs]
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
    by linarith [abs_lt.mpr (show -(Real.pi - (γ t).2) < Real.arctan (Real.sinh (γ t).1) ∧
      Real.arctan (Real.sinh (γ t).1) < Real.pi - (γ t).2 from ⟨by linarith, by linarith⟩)]⟩

/-- **Global reverse Cauchy–Schwarz barrier**: for ANY `q₁` with
`q₁.2 ≤ π - arctan (sinh |q₁.1|)` (covering both `C'` and `∂_+ C'`), every locally Lipschitz
future-pointing causal curve from `(0, 0)` to `q₁` has Lorentzian proper-time length at most
`arccos (cosh q₁.1 * cos q₁.2)`. -/
theorem curveELength_le_of_le_upperBoundary {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hγ : IsLipFutureCausalCurveOn adsTimeOrientation γ a b)
    (ha : γ a = (0, 0)) (hb : (γ b).2 ≤ Real.pi - Real.arctan (Real.sinh |(γ b).1|)) :
    Lorentzian.curveELength adsMetric γ a b ≤ ENNReal.ofReal (adsExpInvTime (γ b)) := by
  by_cases hnot : γ b ∈ lowerBoundarySet
  · rw [curveELength_eq_zero_of_mem_lowerBoundarySet hγ ha hnot]
    exact bot_le
  · obtain ⟨t_star, t_up, ha_ts, hts_tu, htu_b, hlen0, hlen1, hT0, hT1, hIoo⟩ :=
      boundary_partition_exists hγ ha hb hnot
    have hsplit : Lorentzian.curveELength adsMetric γ a t_star +
        Lorentzian.curveELength adsMetric γ t_star t_up +
        Lorentzian.curveELength adsMetric γ t_up b =
        Lorentzian.curveELength adsMetric γ a b := by
      rw [add_assoc, Lorentzian.curveELength_add_of_mem_Icc adsMetric γ hts_tu.le htu_b,
        Lorentzian.curveELength_add_of_mem_Icc adsMetric γ ha_ts (hts_tu.le.trans htu_b)]
    rw [← hsplit, hlen0, hlen1, zero_add, add_zero]
    have hmid := (curveELength_Icc_le_of_Ioo_expImage hts_tu (hγ.mono ha_ts hts_tu htu_b) hIoo).2
    rwa [hT0, hT1, sub_zero] at hmid

/-- Global Lorentzian distance upper bound on `{q | q.2 ≤ π - arctan (sinh |q.1|)}`. -/
theorem dist_le_of_le_upperBoundary {q₁ : ℝ × ℝ}
    (hq : q₁.2 ≤ Real.pi - Real.arctan (Real.sinh |q₁.1|)) :
    Lorentzian.dist adsTimeOrientation (0, 0) q₁ ≤ ENNReal.ofReal (adsExpInvTime q₁) := by
  rw [Lorentzian.dist_def]
  exact iSup_le fun γ ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun ⟨hγ, ha, hb⟩ ↦
    hb ▸ curveELength_le_of_le_upperBoundary hγ ha (hb ▸ hq)

private theorem ennreal_eq_mid_of_add3_eq {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ≥0∞}
    (h1 : x₁ ≤ y₁) (h2 : x₂ ≤ y₂) (h3 : x₃ ≤ y₃) (hy1 : y₁ ≠ ⊤) (hy3 : y₃ ≠ ⊤)
    (hsum : x₁ + x₂ + x₃ = y₁ + y₂ + y₃) : x₂ = y₂ := by
  by_contra hne
  have hx1 : x₁ ≠ ⊤ := ne_top_of_le_ne_top hy1 h1
  have hx3 : x₃ ≠ ⊤ := ne_top_of_le_ne_top hy3 h3
  have h12 : x₁ + x₂ < y₁ + y₂ := ENNReal.add_lt_add_of_le_of_lt hx1 h1 (lt_of_le_of_ne h2 hne)
  exact (ENNReal.add_lt_add_of_lt_of_le hx3 h12 h3).ne hsum

/-- Rigidity of the reverse Cauchy–Schwarz barrier: whenever a locally Lipschitz future-pointing
causal curve from `(0, 0)` to `q₁` (with `q₁.2 ≤ π - arctan (sinh |q₁.1|)` and
`0 < adsExpInvTime q₁`) attains `Lorentzian.curveELength adsMetric γ a b = ENNReal.ofReal (T q₁)`,
there is an interior subinterval `(t_star, t_up) ⊆ [a, b]` containing all positive proper time on
which `γ t ∈ C'` and `sinh (γ t).1 = c * sin (adsExpInvTime (γ t))` for a constant `c : ℝ`. -/
theorem exists_subinterval_const_sinh_div_sin_of_curveELength_eq {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hγ : IsLipFutureCausalCurveOn adsTimeOrientation γ a b)
    (ha : γ a = (0, 0)) (hb : (γ b).2 ≤ Real.pi - Real.arctan (Real.sinh |(γ b).1|))
    (hT_pos : 0 < adsExpInvTime (γ b))
    (hlen : Lorentzian.curveELength adsMetric γ a b = ENNReal.ofReal (adsExpInvTime (γ b))) :
    ∃ (t_star t_up c : ℝ), a ≤ t_star ∧ t_star < t_up ∧ t_up ≤ b ∧
      Lorentzian.curveELength adsMetric γ a t_star = 0 ∧
      Lorentzian.curveELength adsMetric γ t_up b = 0 ∧
      adsExpInvTime (γ t_star) = 0 ∧ adsExpInvTime (γ t_up) = adsExpInvTime (γ b) ∧
      (∀ t ∈ Ioo t_star t_up, γ t ∈ expImage ∧
        Real.sinh (γ t).1 = c * Real.sin (adsExpInvTime (γ t))) := by
  have hnot : γ b ∉ lowerBoundarySet := fun hmem ↦
    hT_pos.ne' (adsExpInvTime_eq_zero_of_mem_lowerBoundarySet hmem)
  obtain ⟨t_star, t_up, ha_ts, hts_tu, htu_b, hlen0, hlen1, hT0, hT1, hIoo⟩ :=
    boundary_partition_exists hγ ha hb hnot
  have hmid_γ := hγ.mono ha_ts hts_tu htu_b
  obtain ⟨hT_mono, _⟩ := curveELength_Icc_le_of_Ioo_expImage hts_tu hmid_γ hIoo
  have hlen_mid : Lorentzian.curveELength adsMetric γ t_star t_up =
      ENNReal.ofReal (adsExpInvTime (γ b)) := by
    have hsplit : Lorentzian.curveELength adsMetric γ a t_star +
        Lorentzian.curveELength adsMetric γ t_star t_up +
        Lorentzian.curveELength adsMetric γ t_up b =
        Lorentzian.curveELength adsMetric γ a b := by
      rw [add_assoc, Lorentzian.curveELength_add_of_mem_Icc adsMetric γ hts_tu.le htu_b,
        Lorentzian.curveELength_add_of_mem_Icc adsMetric γ ha_ts (hts_tu.le.trans htu_b)]
    rwa [← hsplit, hlen0, hlen1, zero_add, add_zero] at hlen
  let t₀ : ℝ := (t_star + t_up) / 2
  have ht₀_oo : t₀ ∈ Ioo t_star t_up := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  let c : ℝ := Real.sinh (γ t₀).1 / Real.sin (adsExpInvTime (γ t₀))
  have hratio_eq : ∀ s r : ℝ, t_star < s → s < r → r < t_up →
      ∀ t ∈ Icc s r,
        Real.sinh (γ t).1 / Real.sin (adsExpInvTime (γ t)) =
          Real.sinh (γ s).1 / Real.sin (adsExpInvTime (γ s)) := by
    intro s r hts hsr hru
    have hsub1 := curveELength_Icc_le_of_Ioo_expImage hts
      (hmid_γ.mono le_rfl hts (hsr.le.trans hru.le))
      fun t ht ↦ hIoo t ⟨ht.1, ht.2.trans (hsr.trans hru)⟩
    have hsub2 := curveELength_Icc_le_of_Ioo_expImage hsr
      (hmid_γ.mono hts.le hsr hru.le)
      fun t ht ↦ hIoo t ⟨hts.trans ht.1, ht.2.trans hru⟩
    have hsub3 := curveELength_Icc_le_of_Ioo_expImage hru
      (hmid_γ.mono (hts.le.trans hsr.le) hru le_rfl)
      fun t ht ↦ hIoo t ⟨(hts.trans hsr).trans ht.1, ht.2⟩
    have hT_le_s := hT_mono (left_mem_Icc.mpr hts_tu.le) ⟨hts.le, (hsr.trans hru).le⟩ hts.le
    have hT_s_r := hT_mono ⟨hts.le, (hsr.trans hru).le⟩ ⟨(hts.trans hsr).le, hru.le⟩ hsr.le
    have hT_r_tu := hT_mono ⟨(hts.trans hsr).le, hru.le⟩ (right_mem_Icc.mpr hts_tu.le) hru.le
    dsimp only [Function.comp_apply] at hT_le_s hT_s_r hT_r_tu
    have hsum_len : Lorentzian.curveELength adsMetric γ t_star s +
        Lorentzian.curveELength adsMetric γ s r +
        Lorentzian.curveELength adsMetric γ r t_up =
        ENNReal.ofReal (adsExpInvTime (γ s) - adsExpInvTime (γ t_star)) +
        ENNReal.ofReal (adsExpInvTime (γ r) - adsExpInvTime (γ s)) +
        ENNReal.ofReal (adsExpInvTime (γ t_up) - adsExpInvTime (γ r)) := by
      rw [add_assoc, Lorentzian.curveELength_add_of_mem_Icc adsMetric γ hsr.le hru.le,
        Lorentzian.curveELength_add_of_mem_Icc adsMetric γ hts.le (hsr.le.trans hru.le),
        hlen_mid, ← ENNReal.ofReal_add (sub_nonneg.mpr hT_le_s) (sub_nonneg.mpr hT_s_r),
        ← ENNReal.ofReal_add (add_nonneg (sub_nonneg.mpr hT_le_s) (sub_nonneg.mpr hT_s_r))
          (sub_nonneg.mpr hT_r_tu), eq_comm]
      congr 1; rw [hT0, hT1]; ring
    have heq_sr := ennreal_eq_mid_of_add3_eq hsub1.2 hsub2.2 hsub3.2
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hsum_len
    exact (curveELength_Icc_expImage_le_and_deriv hsr (hmid_γ.mono hts.le hsr hru.le)
      (fun t ht ↦ hIoo t ⟨hts.trans_le ht.1, ht.2.trans_lt hru⟩)).2.2.2 heq_sr
  refine ⟨t_star, t_up, c, ha_ts, hts_tu, htu_b, hlen0, hlen1, hT0, hT1, fun t ht ↦ ⟨hIoo t ht, ?_⟩⟩
  have hp := (mem_expParamDomain_iff _).mp (adsExpInv_mapsTo (hIoo t ht))
  rw [adsExpInv_apply] at hp
  have hsin_pos : 0 < Real.sin (adsExpInvTime (γ t)) := Real.sin_pos_of_pos_of_lt_pi hp.1 hp.2
  have hrat : Real.sinh (γ t).1 / Real.sin (adsExpInvTime (γ t)) = c := by
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · exact (hratio_eq t t₀ ht.1 hlt ht₀_oo.2 t₀ ⟨hlt.le, le_rfl⟩).symm
    · rfl
    · exact hratio_eq t₀ t ht₀_oo.1 hgt ht.2 t ⟨hgt.le, le_rfl⟩
  rw [← hrat, div_mul_cancel₀ _ hsin_pos.ne']

/-! ### 3. Optimal Synthesis in `C'`, Mathematica Equivalence, and Uniqueness -/

/-- Optimal proper-time arrival `t_{q₁} = arccos (cosh θ₁ cos φ₁)` for `q₁ ∈ C'`. -/
def optTime (q : ℝ × ℝ) : ℝ := adsExpInvTime q

/-- Optimal initial angle `ψ_{q₁}` for `q₁ ∈ C'`. -/
def optPsi (q : ℝ × ℝ) : ℝ := adsExpInvPsi q

/-- Optimal unit-speed normal geodesic joining `(0, 0)` to `q₁ ∈ C'` on `[0, optTime q₁]`. -/
def optCurve (q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := adsExp (optPsi q, t)

/-- Optimal control associated with `optCurve q`. -/
def optControl (q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := normalControl (optPsi q) t

/-- Optimal normal costate associated with `optCurve q`. -/
def optCostate (q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := normalCostate (optPsi q) t

theorem optTime_def : optTime = adsExpInvTime := by rfl
theorem optPsi_def : optPsi = adsExpInvPsi := by rfl
theorem optCurve_def (q : ℝ × ℝ) : optCurve q = fun t ↦ adsExp (optPsi q, t) := by rfl
theorem optControl_def (q : ℝ × ℝ) : optControl q = normalControl (optPsi q) := by rfl
theorem optCostate_def (q : ℝ × ℝ) : optCostate q = normalCostate (optPsi q) := by rfl

@[simp] theorem optTime_apply (q : ℝ × ℝ) : optTime q = adsExpInvTime q := by rfl
@[simp] theorem optPsi_apply (q : ℝ × ℝ) : optPsi q = adsExpInvPsi q := by rfl
@[simp] theorem optCurve_apply (q : ℝ × ℝ) (t : ℝ) : optCurve q t = adsExp (optPsi q, t) := by rfl
@[simp] theorem optControl_apply (q : ℝ × ℝ) (t : ℝ) :
    optControl q t = normalControl (optPsi q) t := by rfl
@[simp] theorem optCostate_apply (q : ℝ × ℝ) (t : ℝ) :
    optCostate q t = normalCostate (optPsi q) t := by rfl

theorem optTime_pos {q₁ : ℝ × ℝ} (hq : q₁ ∈ expImage) : 0 < optTime q₁ := by
  simpa [optTime_apply, adsExpInv_apply] using
    ((mem_expParamDomain_iff _).mp (adsExpInv_mapsTo hq)).1

theorem optTime_lt_pi {q₁ : ℝ × ℝ} (hq : q₁ ∈ expImage) : optTime q₁ < Real.pi := by
  simpa [optTime_apply, adsExpInv_apply] using
    ((mem_expParamDomain_iff _).mp (adsExpInv_mapsTo hq)).2

theorem optCurve_zero (q : ℝ × ℝ) : optCurve q 0 = (0, 0) := by
  rw [optCurve_apply, adsExp_apply, normalCurve_zero]

theorem optCurve_endpoint {q₁ : ℝ × ℝ} (hq : q₁ ∈ expImage) : optCurve q₁ (optTime q₁) = q₁ := by
  simpa [optCurve_apply, optPsi_apply, optTime_apply, adsExpInv_apply] using adsExp_adsExpInv hq

theorem contDiff_optCurve (q : ℝ × ℝ) : ContDiff ℝ ∞ (optCurve q) := by
  rw [optCurve_def]; exact contDiff_adsExp.comp (contDiff_const.prodMk contDiff_id)

theorem isAdmissibleControlOn_optCurve {q₁ : ℝ × ℝ} (hq : q₁ ∈ expImage) :
    IsAdmissibleControlOn (optCurve q₁) (optControl q₁) 0 (optTime q₁) := by
  have heq : optCurve q₁ = normalCurve (optPsi q₁) := by ext t <;> rw [optCurve_apply, adsExp_apply]
  rw [heq, optControl_def]; exact (isAdmissibleControlOn_normalCurve (optPsi q₁) (optTime_pos hq)).1

theorem isPMPExtremalOn_optCurve {q₁ : ℝ × ℝ} (hq : q₁ ∈ expImage) :
    IsPMPExtremalOn (-1) (optCurve q₁) (optCostate q₁) (optControl q₁) 0 (optTime q₁) := by
  have heq : optCurve q₁ = normalCurve (optPsi q₁) := by ext t <;> rw [optCurve_apply, adsExp_apply]
  rw [heq, optCostate_def, optControl_def]
  exact isPMPExtremalOn_normalCurve (optPsi q₁) (optTime_pos hq)

theorem curveELength_optCurve {q₁ : ℝ × ℝ} (hq : q₁ ∈ expImage) :
    Lorentzian.curveELength adsMetric (optCurve q₁) 0 (optTime q₁) =
      ENNReal.ofReal (optTime q₁) := by
  rw [curveELength_eq_objectiveELength (isAdmissibleControlOn_optCurve hq), optControl_def]
  exact (isAdmissibleControlOn_normalCurve (optPsi q₁) (optTime_pos hq)).2.2.2

/-- Exact Lorentzian distance in `C'` (`expImage`):
`Lorentzian.dist adsTimeOrientation (0, 0) q₁ = ENNReal.ofReal (optTime q₁)` (§§1.12, 2.12). -/
theorem dist_eq_of_mem_expImage {q₁ : ℝ × ℝ} (hq : q₁ ∈ expImage) :
    Lorentzian.dist adsTimeOrientation (0, 0) q₁ = ENNReal.ofReal (optTime q₁) := by
  have hup := dist_le_of_le_upperBoundary ((mem_expImage_iff q₁).mp hq).2.le
  have hlo :=
    Lorentzian.curveELength_le_dist (isAdmissibleControlOn_optCurve hq).isLipFutureCausalCurveOn
  rw [optCurve_zero, optCurve_endpoint hq, curveELength_optCurve hq] at hlo
  exact le_antisymm hup hlo

/-- Exact 3-branch arrival time formula `t_{q₁}` from §§1.12, 2.12 (`L333–339, L1507–1513`). -/
def paperSynthesisTime (q : ℝ × ℝ) : ℝ :=
  if q.2 < Real.pi / 2 then
    Real.arcsin (Real.sqrt ((Real.tan q.2 ^ 2 - Real.sinh q.1 ^ 2) / (1 + Real.tan q.2 ^ 2)))
  else if q.2 = Real.pi / 2 then Real.pi / 2
  else Real.pi -
    Real.arcsin (Real.sqrt ((Real.tan q.2 ^ 2 - Real.sinh q.1 ^ 2) / (1 + Real.tan q.2 ^ 2)))

/-- Exact `tan`-radical formula for `ψ_{q₁}` from §§1.12, 2.12 (`L380, L1503`). -/
def paperSynthesisPsi (q : ℝ × ℝ) : ℝ :=
  Real.arsinh (Real.sinh q.1 *
    Real.sqrt ((1 + Real.tan q.2 ^ 2) / (Real.tan q.2 ^ 2 - Real.sinh q.1 ^ 2)))

/-- Exact 3-branch trajectory formula from §§1.12, 2.12 (`L345–376, L1519–1554`). -/
def paperSynthesisBranch (ψ t₁ t : ℝ) : ℝ × ℝ :=
  (Real.arsinh (Real.sinh ψ * Real.sin t),
    if t₁ < Real.pi / 2 then Real.arctan (Real.cosh ψ * Real.tan t)
    else if t₁ = Real.pi / 2 then
      if t < t₁ then Real.arctan (Real.cosh ψ * Real.tan t) else Real.pi / 2
    else
      if t < Real.pi / 2 then Real.arctan (Real.cosh ψ * Real.tan t)
      else if t = Real.pi / 2 then Real.pi / 2
      else Real.pi - Real.arctan (Real.cosh ψ * Real.tan (Real.pi - t)))

/-- Literal synthesis curve
`(q, t) ↦ paperSynthesisBranch (paperSynthesisPsi q) (paperSynthesisTime q) t`. -/
def paperSynthesisCurve (q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  paperSynthesisBranch (paperSynthesisPsi q) (paperSynthesisTime q) t

theorem paperSynthesisTime_def : paperSynthesisTime = fun q ↦
    if q.2 < Real.pi / 2 then
      Real.arcsin (Real.sqrt ((Real.tan q.2 ^ 2 - Real.sinh q.1 ^ 2) / (1 + Real.tan q.2 ^ 2)))
    else if q.2 = Real.pi / 2 then Real.pi / 2
    else Real.pi - Real.arcsin
      (Real.sqrt ((Real.tan q.2 ^ 2 - Real.sinh q.1 ^ 2) / (1 + Real.tan q.2 ^ 2))) := by rfl

theorem paperSynthesisPsi_def : paperSynthesisPsi = fun q ↦ Real.arsinh (Real.sinh q.1 *
    Real.sqrt ((1 + Real.tan q.2 ^ 2) / (Real.tan q.2 ^ 2 - Real.sinh q.1 ^ 2))) := by rfl

theorem paperSynthesisCurve_def (q : ℝ × ℝ) : paperSynthesisCurve q =
    fun t ↦ paperSynthesisBranch (paperSynthesisPsi q) (paperSynthesisTime q) t := by rfl

theorem optTime_eq_paperSynthesisTime {q : ℝ × ℝ} (hq : q ∈ expImage) :
    optTime q = paperSynthesisTime q := by
  rw [optTime_apply, paperSynthesisTime]
  split_ifs with h1 h2
  · exact adsExpInvTime_eq_arcsin_of_lt_half_pi hq h1
  · simp [adsExpInvTime_apply, h2, Real.cos_pi_div_two]
  · exact adsExpInvTime_eq_pi_sub_arcsin_of_gt_half_pi hq
      (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2))

theorem optPsi_eq_paperSynthesisPsi {q : ℝ × ℝ} (hq : q ∈ expImage) (hφ : q.2 ≠ Real.pi / 2) :
    optPsi q = paperSynthesisPsi q :=
  adsExpInvPsi_eq_arsinh_tan_of_ne_half_pi hq hφ

theorem optCurve_eq_paperSynthesisBranch {q : ℝ × ℝ} (hq : q ∈ expImage)
    {t : ℝ} (ht : t ∈ Icc 0 (optTime q)) :
    optCurve q t = paperSynthesisBranch (optPsi q) (optTime q) t := by
  have ht_lt_pi : t < Real.pi := ht.2.trans_lt (optTime_lt_pi hq)
  rw [optCurve_apply, paperSynthesisBranch]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp only [adsExp_apply, normalCurve_zero, Real.sin_zero, mul_zero, Real.arsinh_zero,
      Real.tan_zero, Real.arctan_zero]
    refine Prod.ext rfl ?_
    split_ifs <;> first | rfl | linarith [Real.pi_div_two_pos, optTime_pos hq]
  · rw [adsExp_eq_piecewise ((mem_expParamDomain_iff _).mpr ⟨ht0, ht_lt_pi⟩)]
    refine Prod.ext rfl ?_
    rcases lt_trichotomy (optTime q) (Real.pi / 2) with h1 | h1 | h1
    · simp only [h1, ↓reduceIte, ht.2.trans_lt h1]
    · rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · rw [h1]; simp only [lt_irrefl, ↓reduceIte]
      · have hlt' : t < Real.pi / 2 := h1 ▸ hlt; rw [h1]; simp only [lt_irrefl, hlt', ↓reduceIte]
    · simp only [not_lt_of_gt h1, ne_of_gt h1, ↓reduceIte]

theorem optCurve_eq_paperSynthesisCurve {q : ℝ × ℝ} (hq : q ∈ expImage)
    (hφ : q.2 ≠ Real.pi / 2) {t : ℝ} (ht : t ∈ Icc 0 (optTime q)) :
    optCurve q t = paperSynthesisCurve q t := by
  rw [paperSynthesisCurve, ← optPsi_eq_paperSynthesisPsi hq hφ, ← optTime_eq_paperSynthesisTime hq]
  exact optCurve_eq_paperSynthesisBranch hq ht

/-- Mathematica `\[Psi]` function (`§2.13, L1559–1561`). -/
def mathPsi (θ φ : ℝ) : ℝ := paperSynthesisPsi (θ, φ)

/-- Mathematica `\[Tau]1` function (`§2.13, L1562–1563`). -/
def mathTau1 (θ φ : ℝ) : ℝ :=
  Real.arcsin (Real.sqrt ((Real.tan φ ^ 2 - Real.sinh θ ^ 2) / (1 + Real.tan φ ^ 2)))

/-- Mathematica `\[Tau]2` function (`§2.13, L1564–1566`). -/
def mathTau2 (θ φ : ℝ) : ℝ :=
  Real.pi - Real.arcsin (Real.sqrt ((Real.tan φ ^ 2 - Real.sinh θ ^ 2) / (1 + Real.tan φ ^ 2)))

/-- Mathematica `Ph1` function (`§2.13, L1567`). -/
def mathPh1 (t ps : ℝ) : ℝ := Real.arctan (Real.cosh ps * Real.tan t)

/-- Mathematica `Ph2` function (`§2.13, L1568`). -/
def mathPh2 (t ps : ℝ) : ℝ := Real.pi - Real.arctan (Real.cosh ps * Real.tan (Real.pi - t))

/-- Mathematica `Th` function (`§2.13, L1569`). -/
def mathTh (t ps : ℝ) : ℝ := Real.arsinh (Real.sinh ps * Real.sin t)

/-- Equivalence of the Wolfram Mathematica synthesis functions (`§2.13, L1558–1592`) with
`optPsi`, `optTime`, and `optCurve` on `C'`. -/
theorem math_formulas_eq_optCurve {q : ℝ × ℝ} (hq : q ∈ expImage) (hφ : q.2 ≠ Real.pi / 2) :
    (q.2 < Real.pi / 2 → mathTau1 q.1 q.2 = optTime q) ∧
      (Real.pi / 2 < q.2 → mathTau2 q.1 q.2 = optTime q) ∧
      mathPsi q.1 q.2 = optPsi q ∧
      ∀ t ∈ Icc 0 (optTime q), t ≠ Real.pi / 2 →
        optCurve q t = (mathTh t (mathPsi q.1 q.2),
          if t < Real.pi / 2 then mathPh1 t (mathPsi q.1 q.2)
          else mathPh2 t (mathPsi q.1 q.2)) := by
  have hpsi : mathPsi q.1 q.2 = optPsi q := (optPsi_eq_paperSynthesisPsi hq hφ).symm
  refine ⟨fun hlt ↦ (adsExpInvTime_eq_arcsin_of_lt_half_pi hq hlt).symm,
    fun hgt ↦ (adsExpInvTime_eq_pi_sub_arcsin_of_gt_half_pi hq hgt).symm, hpsi, fun t ht htne ↦ ?_⟩
  rw [hpsi, optCurve_eq_paperSynthesisBranch hq ht, paperSynthesisBranch, mathTh, mathPh1, mathPh2]
  refine Prod.ext rfl ?_
  rcases lt_trichotomy (optTime q) (Real.pi / 2) with h1 | h1 | h1
  · simp only [h1, ht.2.trans_lt h1, ↓reduceIte]
  · have htlt : t < Real.pi / 2 := lt_of_le_of_ne (h1 ▸ ht.2) htne
    simp only [h1, lt_irrefl, htlt, ↓reduceIte]
  · simp only [not_lt_of_gt h1, ne_of_gt h1, ↓reduceIte]
    rcases lt_or_gt_of_ne htne with htlt | htgt
    · simp only [htlt, ↓reduceIte]
    · simp only [not_lt_of_gt htgt, htne, ↓reduceIte]

/-- **Uniqueness of unit-speed optimal curves in `C'`** (§§1.12, 2.12): every unit-speed locally
Lipschitz future-pointing causal curve on `[0, optTime q₁]` joining `(0, 0)` to `q₁ ∈ C'`
coincides pointwise with `optCurve q₁`. -/
theorem optCurve_unique_unit_speed {q₁ : ℝ × ℝ} (hq : q₁ ∈ expImage)
    {γ : ℝ → ℝ × ℝ} (hγ : IsLipFutureCausalCurveOn adsTimeOrientation γ 0 (optTime q₁))
    (h0 : γ 0 = (0, 0)) (h1 : γ (optTime q₁) = q₁)
    (hunit : ∀ᵐ t ∂(volume.restrict (Icc 0 (optTime q₁))),
      -adsMetric (γ t) (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t) (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t) = 1) :
    ∀ t ∈ Icc 0 (optTime q₁), γ t = optCurve q₁ t := by
  let t₁ : ℝ := optTime q₁
  have ht1_pos : 0 < t₁ := optTime_pos hq
  have ht1_pi : t₁ < Real.pi := optTime_lt_pi hq
  have hlen_sub : ∀ t ∈ Icc 0 t₁, Lorentzian.curveELength adsMetric γ 0 t = ENNReal.ofReal t := by
    intro t ht; rw [Lorentzian.curveELength_def]
    have hae : (fun τ ↦ ENNReal.ofReal (Real.sqrt (-adsMetric (γ τ)
        (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ τ) (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ τ)))) =ᵐ[volume.restrict
        (Icc 0 t)] fun _ ↦ 1 := by
      filter_upwards [ae_mono (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl) hunit]
        with τ hτ; rw [hτ, Real.sqrt_one, ENNReal.ofReal_one]
    rw [lintegral_congr_ae hae, setLIntegral_one, Real.volume_Icc, sub_zero]
  have hlen_tot :
      Lorentzian.curveELength adsMetric γ 0 t₁ = ENNReal.ofReal (adsExpInvTime (γ t₁)) := by
    rw [hlen_sub t₁ (right_mem_Icc.mpr ht1_pos.le), h1]; rfl
  have hq_ub : (γ t₁).2 ≤ Real.pi - Real.arctan (Real.sinh |(γ t₁).1|) := by
    rw [h1]; exact ((mem_expImage_iff q₁).mp hq).2.le
  obtain ⟨t_star, t_up, c, ha_ts, hts_tu, htu_b, hlen0, hlen1, _, _, hIoo⟩ :=
    exists_subinterval_const_sinh_div_sin_of_curveELength_eq hγ h0 hq_ub
      (by rw [h1]; exact ht1_pos) hlen_tot
  have hts0 : t_star = 0 := by
    have h0' := hlen_sub t_star ⟨ha_ts, hts_tu.le.trans htu_b⟩
    rw [hlen0] at h0'; exact (ENNReal.ofReal_eq_zero.mp h0'.symm).antisymm ha_ts
  have htu1 : t_up = t₁ := by
    have hadd := Lorentzian.curveELength_add_of_mem_Icc adsMetric γ (ha_ts.trans hts_tu.le) htu_b
    rw [hlen1, add_zero, hlen_sub t_up ⟨ha_ts.trans hts_tu.le, htu_b⟩,
      hlen_sub t₁ (right_mem_Icc.mpr ht1_pos.le)] at hadd
    exact (ENNReal.ofReal_eq_ofReal_iff (ha_ts.trans hts_tu.le) ht1_pos.le).mp hadd
  subst hts0; subst htu1
  have hT_eq : ∀ t ∈ Ioo 0 t₁, adsExpInvTime (γ t) = t := fun t ht ↦ by
    have hmem_t : γ t ∈ expImage := (hIoo t ht).1
    have h1' : t ≤ adsExpInvTime (γ t) := (ENNReal.ofReal_le_ofReal_iff (optTime_pos hmem_t).le).mp
      (by rw [← hlen_sub t (Ioo_subset_Icc_self ht)]
          exact curveELength_le_of_le_upperBoundary (hγ.mono le_rfl ht.1 ht.2.le) h0
            ((mem_expImage_iff _).mp hmem_t).2.le)
    have hadd := Lorentzian.curveELength_add_of_mem_Icc adsMetric γ ht.1.le ht.2.le
    rw [hlen_sub t (Ioo_subset_Icc_self ht), hlen_sub t₁ (right_mem_Icc.mpr ht1_pos.le)] at hadd
    have hlen_rem : Lorentzian.curveELength adsMetric γ t t₁ = ENNReal.ofReal (t₁ - t) := by
      have hrw : ENNReal.ofReal t₁ = ENNReal.ofReal t + ENNReal.ofReal (t₁ - t) := by
        rw [← ENNReal.ofReal_add ht.1.le (sub_nonneg.mpr ht.2.le), add_sub_cancel]
      rw [hrw] at hadd; exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hadd
    have hsub := curveELength_Icc_le_of_Ioo_expImage ht.2 (hγ.mono ht.1.le ht.2 le_rfl)
      fun τ hτ ↦ (hIoo τ ⟨ht.1.trans hτ.1, hτ.2⟩).1
    have hle2 := hsub.2; rw [hlen_rem, h1] at hle2
    have hmono_t := hsub.1 (left_mem_Icc.mpr ht.2.le) (right_mem_Icc.mpr ht.2.le) ht.2.le
    dsimp only [Function.comp_apply] at hmono_t; rw [h1] at hmono_t
    have h2' := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hmono_t)).mp hle2
    have ht1_eq : adsExpInvTime q₁ = t₁ := rfl
    linarith
  have hc_eq : c = Real.sinh (optPsi q₁) := by
    let rₙ : ℕ → ℝ := fun n ↦ t₁ - t₁ / (n + 2 : ℝ)
    have hrₙ_oo : ∀ n : ℕ, rₙ n ∈ Ioo 0 t₁ := fun n ↦
      ⟨sub_pos.mpr (div_lt_self ht1_pos (by norm_cast; omega)),
        sub_lt_self t₁ (div_pos ht1_pos (by positivity))⟩
    have hlim_r : Tendsto rₙ atTop (𝓝[Icc 0 t₁] t₁) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
        simpa [rₙ] using (tendsto_const_nhds (x := t₁)).sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))))
        (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hrₙ_oo n))
    have hlim_sh : Tendsto (fun n ↦ Real.sinh (γ (rₙ n)).1) atTop (𝓝 (Real.sinh q₁.1)) :=
      (Real.continuous_sinh.comp continuous_fst).continuousAt.tendsto.comp
        ((h1 ▸ (hγ.continuousOn t₁ (right_mem_Icc.mpr ht1_pos.le)).tendsto).comp hlim_r)
    have hlim_sin : Tendsto (fun n ↦ c * Real.sin (rₙ n)) atTop (𝓝 (c * Real.sin t₁)) :=
      ((continuous_const.mul Real.continuous_sin).tendsto t₁).comp
        (hlim_r.mono_right nhdsWithin_le_nhds)
    have hlim_eq : Real.sinh q₁.1 = c * Real.sin t₁ := tendsto_nhds_unique hlim_sh
      (hlim_sin.congr' (Eventually.of_forall fun n ↦ by
        symm; have h2 := (hIoo (rₙ n) (hrₙ_oo n)).2; rwa [hT_eq (rₙ n) (hrₙ_oo n)] at h2))
    have hsin_t1 : Real.sin t₁ = Real.sqrt (1 - (Real.cosh q₁.1 * Real.cos q₁.2) ^ 2) := by
      dsimp [t₁]; rw [optTime_apply, adsExpInvTime_apply, Real.sin_arccos]
    rw [eq_comm, optPsi_apply, adsExpInvPsi_apply, Real.sinh_arsinh, ← hsin_t1, hlim_eq,
      mul_div_cancel_right₀ _ (Real.sin_pos_of_pos_of_lt_pi ht1_pos ht1_pi).ne']
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0; · rw [h0, optCurve_zero]
  rcases eq_or_lt_of_le ht.2 with rfl | htb; · rw [h1, optCurve_endpoint hq]
  have ht_oo : t ∈ Ioo 0 t₁ := ⟨ht0, htb⟩
  have hθ : (γ t).1 = normalTheta (optPsi q₁) t := by
    apply Real.sinh_injective; rw [sinh_normalTheta, ← hc_eq, (hIoo t ht_oo).2, hT_eq t ht_oo]
  have hmem_t := (mem_expImage_iff_cosh_cos (γ t)).mp (hIoo t ht_oo).1
  have hcos_γ : Real.cosh (γ t).1 * Real.cos (γ t).2 = Real.cos t := by
    have heq := congrArg Real.cos (by simpa [adsExpInvTime_apply] using hT_eq t ht_oo)
    rwa [Real.cos_arccos (abs_lt.mp hmem_t.1).1.le (abs_lt.mp hmem_t.1).2.le] at heq
  have hcos_opt := cosh_normalTheta_mul_cos_normalPhi (optPsi q₁) ⟨ht0.le, htb.le.trans ht1_pi.le⟩
  have hcos_eq : Real.cos (γ t).2 = Real.cos (normalPhi (optPsi q₁) t) :=
    mul_left_cancel₀ (Real.cosh_pos (γ t).1).ne' (by rw [hcos_γ, ← hcos_opt, hθ])
  have hφ2 : normalPhi (optPsi q₁) t ∈ Icc 0 Real.pi := by
    rw [normalPhi_eq_arccos _ ⟨ht0.le, htb.le.trans ht1_pi.le⟩]
    exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  rw [optCurve_apply, adsExp_apply, normalCurve_apply]
  exact Prod.ext hθ (Real.injOn_cos ⟨hmem_t.2.1.le, hmem_t.2.2.le⟩ hφ2 hcos_eq)

/-- Uniqueness of unit-speed admissible optimal controls in `C'` (§§1.12, 2.12). -/
theorem optCurve_unique_unit_speed_of_control {q₁ : ℝ × ℝ} (hq : q₁ ∈ expImage)
    {γ u : ℝ → ℝ × ℝ} (hadm : IsAdmissibleControlOn γ u 0 (optTime q₁))
    (h0 : γ 0 = (0, 0)) (h1 : γ (optTime q₁) = q₁)
    (hunit : ∀ᵐ t ∂(volume.restrict (Icc 0 (optTime q₁))), (u t).1 ^ 2 - (u t).2 ^ 2 = 1) :
    ∀ t ∈ Icc 0 (optTime q₁), γ t = optCurve q₁ t := by
  refine optCurve_unique_unit_speed hq hadm.isLipFutureCausalCurveOn h0 h1 ?_
  filter_upwards [((isAdmissibleControlOn_iff γ u 0 (optTime q₁)).mp hadm).2.2, hunit] with
      t ⟨hd, _⟩ hu
  have hv : curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t =
      (NormedSpace.fromTangentSpace (γ t)).symm (controlField (u t) (γ t)) :=
    (NormedSpace.fromTangentSpace (γ t)).injective (by
      rw [NormedSpace.fromTangentSpace_apply, ContinuousLinearEquiv.apply_symm_apply,
        curveVelocity_eq_deriv, hd.deriv])
  rw [hv, adsMetric_controlField_self_neg, hu]

end Papers.arxiv_2407_07172

end
