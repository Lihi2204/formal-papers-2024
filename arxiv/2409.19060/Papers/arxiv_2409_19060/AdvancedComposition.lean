module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Payel Bhattacharjee, Ravi Tandon, "CURATE:
   Scaling-up Differentially Private Causal Graph Discovery", arXiv:2409.19060 (v1),
   https://arxiv.org/abs/2409.19060. Original paper copyright (c) 2024 Payel Bhattacharjee,
   Ravi Tandon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.ApproxComposition
public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import Papers.arxiv_2409_19060.Defs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace Papers.arxiv_2409_19060

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

public section

/-!
# Adaptive Advanced Composition for Pure Differential Privacy

Formalizes the per-order Advanced Composition privacy budget formula (Dwork–Rothblum–Vadhan 2010;
Dwork–Roth 2014, Theorem 3.20; Bhattacharjee and Tandon 2024, Section 3.1, `main.tex:228–229`) and
proves:
1. The single-step pure-`ε` log-likelihood ratio moment-generating function bound
   `∫ y, exp(t * llr P Q y) ∂P ≤ exp(t * (t + 1) * ε² / 2)` for `t ≥ 0`.
2. Adaptive multi-order Basic Composition (`adaptive_multiOrder_basic_composition`) across
   `m + 1` sequential orders `0, ..., m`, together with the `k`-step pure-`ε` basic bound
   `composeAdaptiveK_isPureDP`.
-/

section OrderCurateFormulas

/-- Per-order privacy leakage `ε_curate^{(i)} = t * ε² + √(2 * log(1 / δ') * t * ε²)` via
Advanced Composition for `t` tests each satisfying `(ε, δ)`-DP (Section 3.1, main.tex:228). -/
noncomputable def orderCurateEps (t ε δ' : ℝ) : ℝ :=
  t * ε ^ 2 + Real.sqrt (2 * Real.log (1 / δ') * t * ε ^ 2)

lemma orderCurateEps_def (t ε δ' : ℝ) :
    orderCurateEps t ε δ' = t * ε ^ 2 + Real.sqrt (2 * Real.log (1 / δ') * t * ε ^ 2) := by rfl

/-- Equivalent factored expression `t * ε² + ε * √(2 * t * log(1 / δ'))` used in the remaining
budget update (Section 3.1, main.tex:271, 305) for `t ≥ 0`, `ε ≥ 0`, and `0 < δ' ≤ 1`. -/
theorem orderCurateEps_eq_mul_sqrt {t ε δ' : ℝ}
    (ht : 0 ≤ t) (hε : 0 ≤ ε) (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1) :
    orderCurateEps t ε δ' = t * ε ^ 2 + ε * Real.sqrt (2 * t * Real.log (1 / δ')) := by
  rw [orderCurateEps_def]
  have hlog : 0 ≤ Real.log (1 / δ') := Real.log_nonneg (one_le_one_div hδ'0 hδ'1)
  have hnonneg : 0 ≤ 2 * t * Real.log (1 / δ') := by positivity
  have hmul : 2 * Real.log (1 / δ') * t * ε ^ 2 = ε ^ 2 * (2 * t * Real.log (1 / δ')) := by
    ring
  rw [hmul, Real.sqrt_mul (sq_nonneg ε) _, Real.sqrt_sq hε]

/-- Per-order privacy leakage is nonnegative whenever `0 ≤ t`. -/
theorem orderCurateEps_nonneg {t ε δ' : ℝ} (ht : 0 ≤ t) :
    0 ≤ orderCurateEps t ε δ' := by
  rw [orderCurateEps_def]
  exact add_nonneg (mul_nonneg ht (sq_nonneg ε)) (Real.sqrt_nonneg _)

/-- At zero per-test budget `ε = 0`, per-order leakage vanishes. -/
@[simp]
theorem orderCurateEps_zero (t δ' : ℝ) :
    orderCurateEps t 0 δ' = 0 := by
  rw [orderCurateEps_def]
  simp

/-- At zero tests `t = 0`, per-order leakage vanishes. -/
@[simp]
theorem orderCurateEps_zero_steps (ε δ' : ℝ) :
    orderCurateEps 0 ε δ' = 0 := by
  rw [orderCurateEps_def]
  simp

/-- Per-order failure probability `δ_curate^{(i)} = δ' + t * δ` under Advanced Composition
(Section 3.1, main.tex:228, 307). -/
def orderCurateDelta (t δ δ' : ℝ) : ℝ :=
  δ' + t * δ

lemma orderCurateDelta_def (t δ δ' : ℝ) :
    orderCurateDelta t δ δ' = δ' + t * δ := by rfl

/-- Per-order failure probability is nonnegative when `0 ≤ t`, `0 ≤ δ`, and `0 ≤ δ'`. -/
theorem orderCurateDelta_nonneg {t δ δ' : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') :
    0 ≤ orderCurateDelta t δ δ' := by
  rw [orderCurateDelta_def]
  exact add_nonneg hδ' (mul_nonneg ht hδ)

/-- For pure-`ε` mechanisms (`δ = 0`), per-order failure probability reduces to `δ'`. -/
@[simp]
theorem orderCurateDelta_zero (t δ' : ℝ) :
    orderCurateDelta t 0 δ' = δ' := by
  rw [orderCurateDelta_def]
  simp

end OrderCurateFormulas

section SingleStepMGF

private lemma sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) :
    Real.sinh u ≤ u * Real.cosh u := by
  let h : ℝ → ℝ := fun x ↦ x * Real.cosh x - Real.sinh x
  have hderiv : ∀ x : ℝ, HasDerivAt h (x * Real.sinh x) x := by
    intro x
    have hd1 : HasDerivAt (fun x : ℝ ↦ x * Real.cosh x)
        (1 * Real.cosh x + x * Real.sinh x) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)
    have hd2 := hd1.sub (Real.hasDerivAt_sinh x)
    convert hd2 using 1
    ring
  have hmono : MonotoneOn h (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hderiv x).deriv]
    have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
    exact mul_nonneg hx0 (Real.sinh_nonneg_iff.mpr hx0)
  have h0 : h 0 ≤ h u := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hu hu
  dsimp [h] at h0
  simp only [zero_mul, Real.sinh_zero, sub_self] at h0
  linarith

private lemma log_cosh_sub_half_sq_antitoneOn :
    AntitoneOn (fun u : ℝ ↦ Real.log (Real.cosh u) - u ^ 2 / 2) (Set.Ici 0) := by
  let g : ℝ → ℝ := fun u ↦ Real.log (Real.cosh u) - u ^ 2 / 2
  have hderiv : ∀ u : ℝ, HasDerivAt g (Real.sinh u / Real.cosh u - u) u := by
    intro u
    have hcosh_ne : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (Real.cosh x))
        (Real.sinh u / Real.cosh u) u :=
      (Real.hasDerivAt_cosh u).log hcosh_ne
    have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) u u := by
      simpa using ((hasDerivAt_id u).pow 2).div_const (2 : ℝ)
    exact hd1.sub hd2
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt) ?_
  intro u hu
  rw [(hderiv u).deriv]
  have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
  have hle : Real.sinh u / Real.cosh u ≤ u :=
    (div_le_iff₀ (Real.cosh_pos u)).mpr (sinh_le_mul_cosh hu0)
  linarith

private lemma cosh_div_cosh_le_exp {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε) :
    Real.cosh ((t + 1 / 2) * ε) / Real.cosh (ε / 2) ≤
      Real.exp (t * (t + 1) * ε ^ 2 / 2) := by
  have hu1 : 0 ≤ ε / 2 := by linarith
  have hu2 : ε / 2 ≤ (t + 1 / 2) * ε := by nlinarith
  have hant := log_cosh_sub_half_sq_antitoneOn hu1 (hu1.trans hu2) hu2
  dsimp only at hant
  have hlog_div :
      Real.log (Real.cosh ((t + 1 / 2) * ε) / Real.cosh (ε / 2)) ≤
        t * (t + 1) * ε ^ 2 / 2 := by
    rw [Real.log_div (Real.cosh_pos _).ne' (Real.cosh_pos _).ne']
    have hsq : ((t + 1 / 2) * ε) ^ 2 / 2 - (ε / 2) ^ 2 / 2 =
        t * (t + 1) * ε ^ 2 / 2 := by ring
    linarith
  have hpos : 0 < Real.cosh ((t + 1 / 2) * ε) / Real.cosh (ε / 2) :=
    div_pos (Real.cosh_pos _) (Real.cosh_pos _)
  calc
    Real.cosh ((t + 1 / 2) * ε) / Real.cosh (ε / 2)
      = Real.exp (Real.log (Real.cosh ((t + 1 / 2) * ε) / Real.cosh (ε / 2))) :=
        (Real.exp_log hpos).symm
    _ ≤ Real.exp (t * (t + 1) * ε ^ 2 / 2) := Real.exp_le_exp.mpr hlog_div

private lemma convexOn_rpow_neg_Ioi {t : ℝ} (ht : 0 ≤ t) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun v : ℝ ↦ v ^ (-t)) := by
  let f : ℝ → ℝ := fun v ↦ v ^ (-t)
  have hd1 : ∀ v ∈ Set.Ioi (0 : ℝ), HasDerivAt f ((-t) * v ^ (-t - 1)) v :=
    fun v hv ↦ Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hv))
  have hd2 : ∀ v ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ (-t) * x ^ (-t - 1)) ((-t) * ((-t - 1) * v ^ (-t - 1 - 1))) v :=
    fun v hv ↦ (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hv))).const_mul (-t)
  refine convexOn_of_deriv2_nonneg (convex_Ioi 0)
    (fun v hv ↦ (hd1 v hv).continuousAt.continuousWithinAt)
    (fun v hv ↦ (hd1 v (interior_subset hv)).differentiableAt.differentiableWithinAt) ?_ ?_
  · rw [interior_Ioi]
    intro v hv
    have hcongr : Set.EqOn (deriv f) (fun x : ℝ ↦ (-t) * x ^ (-t - 1)) (Set.Ioi 0) :=
      fun x hx ↦ (hd1 x hx).deriv
    exact ((hd2 v hv).differentiableAt.differentiableWithinAt).congr_of_eventuallyEq
      (hcongr.eventuallyEq_of_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hv))) (hcongr hv)
  · rw [interior_Ioi]
    intro v hv
    have hcongr : Set.EqOn (deriv f) (fun x : ℝ ↦ (-t) * x ^ (-t - 1)) (Set.Ioi 0) :=
      fun x hx ↦ (hd1 x hx).deriv
    have hd2' : deriv (deriv f) v = (-t) * ((-t - 1) * v ^ (-t - 1 - 1)) := by
      rw [Filter.EventuallyEq.deriv_eq (hcongr.eventuallyEq_of_mem (Ioi_mem_nhds hv))]
      exact (hd2 v hv).deriv
    rw [Function.iterate_succ_apply', Function.iterate_one, hd2']
    have hvpos : 0 ≤ v ^ (-t - 1 - 1) := Real.rpow_nonneg (le_of_lt hv) _
    have hcoeff : 0 ≤ (-t) * (-t - 1) := by nlinarith
    calc
      0 ≤ ((-t) * (-t - 1)) * v ^ (-t - 1 - 1) := mul_nonneg hcoeff hvpos
      _ = (-t) * ((-t - 1) * v ^ (-t - 1 - 1)) := by ring

private lemma rpow_neg_secant_le {t ε v : ℝ} (ht : 0 ≤ t) (hε : 0 < ε)
    (hv : v ∈ Set.Icc (Real.exp (-ε)) (Real.exp ε)) :
    v ^ (-t) ≤
      ((Real.exp ε - v) * Real.exp (t * ε) +
        (v - Real.exp (-ε)) * Real.exp (-t * ε)) /
        (Real.exp ε - Real.exp (-ε)) := by
  let a : ℝ := Real.exp (-ε)
  let b : ℝ := Real.exp ε
  have ha : 0 < a := Real.exp_pos (-ε)
  have hab : a < b := Real.exp_lt_exp.mpr (by linarith)
  have hba : 0 < b - a := sub_pos.mpr hab
  let θ : ℝ := (v - a) / (b - a)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hv.1) hba.le
  have hθ1 : 0 ≤ 1 - θ := by
    dsimp [θ]
    rw [sub_nonneg, div_le_one hba]
    linarith [hv.2]
  have hθsum : (1 - θ) + θ = 1 := by ring
  have hv_eq : (1 - θ) * a + θ * b = v := by
    dsimp [θ]
    field_simp [hba.ne']
    ring
  have hconv := (convexOn_rpow_neg_Ioi ht).2 ha (ha.trans hab) hθ1 hθ0 hθsum
  simp only [smul_eq_mul] at hconv
  rw [hv_eq] at hconv
  have hfa : a ^ (-t) = Real.exp (t * ε) := by
    dsimp [a]
    rw [← Real.exp_mul]
    ring_nf
  have hfb : b ^ (-t) = Real.exp (-t * ε) := by
    dsimp [b]
    rw [← Real.exp_mul]
    ring_nf
  rw [hfa, hfb] at hconv
  have hlin :
      (1 - θ) * Real.exp (t * ε) + θ * Real.exp (-t * ε) =
        ((b - v) * Real.exp (t * ε) + (v - a) * Real.exp (-t * ε)) / (b - a) := by
    dsimp [θ]
    field_simp [hba.ne']
    ring
  exact hconv.trans_eq hlin

private lemma secant_at_one_eq_cosh_div_cosh {t ε : ℝ} (hε : 0 < ε) :
    ((Real.exp ε - 1) * Real.exp (t * ε) +
        (1 - Real.exp (-ε)) * Real.exp (-t * ε)) /
      (Real.exp ε - Real.exp (-ε)) =
      Real.cosh ((t + 1 / 2) * ε) / Real.cosh (ε / 2) := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have he1 : Real.exp ((t + 1 / 2) * ε) = Real.exp (t * ε + ε / 2) := by
    congr 1; ring
  have he2 : Real.exp (-((t + 1 / 2) * ε)) = Real.exp (-t * ε - ε / 2) := by
    congr 1; ring
  rw [he1, he2, Real.exp_add, Real.exp_sub, Real.exp_neg]
  let u : ℝ := Real.exp (ε / 2)
  let w : ℝ := Real.exp (t * ε)
  have hu : u ≠ 0 := (Real.exp_pos _).ne'
  have hw : w ≠ 0 := (Real.exp_pos _).ne'
  have hneg_half : Real.exp (-(ε / 2)) = u⁻¹ := Real.exp_neg (ε / 2)
  have hneg_teps : Real.exp (-t * ε) = w⁻¹ := by
    rw [show -t * ε = -(t * ε) by ring, Real.exp_neg]
  have hsq_half : Real.exp ε = u ^ 2 := by
    dsimp [u]
    rw [← Real.exp_nat_mul]
    congr 1; ring
  have hneg_eps : Real.exp (-ε) = (u ^ 2)⁻¹ := by
    rw [Real.exp_neg, hsq_half]
  have hdiff : u ^ 2 - (u ^ 2)⁻¹ ≠ 0 := by
    intro hzero
    have h1 : u ^ 2 = (u ^ 2)⁻¹ := sub_eq_zero.mp hzero
    have h2 : u ^ 4 = 1 := by
      calc
        u ^ 4 = u ^ 2 * u ^ 2 := by ring
        _ = u ^ 2 * (u ^ 2)⁻¹ := by rw [← h1]
        _ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hu)
    have h3 : Real.exp (2 * ε) = 1 := by
      have : Real.exp (2 * ε) = u ^ 4 := by
        dsimp [u]
        rw [← Real.exp_nat_mul]
        congr 1; ring
      linarith
    rw [Real.exp_eq_one_iff] at h3
    linarith
  have hsum : u + u⁻¹ ≠ 0 := by
    have : 0 < u + u⁻¹ := add_pos (Real.exp_pos _) (inv_pos.mpr (Real.exp_pos _))
    exact this.ne'
  have hu4 : -1 + u ^ 4 ≠ 0 := by
    intro hzero
    apply hdiff
    calc
      u ^ 2 - (u ^ 2)⁻¹ = (-1 + u ^ 4) / u ^ 2 := by
        field_simp [hu]
        ring
      _ = 0 := by rw [hzero, zero_div]
  rw [hsq_half, hneg_half, hneg_teps]
  change ((u ^ 2 - 1) * w + (1 - (u ^ 2)⁻¹) * w⁻¹) / (u ^ 2 - (u ^ 2)⁻¹) =
    ((w * u + w⁻¹ * u⁻¹) / 2) / ((u + u⁻¹) / 2)
  field_simp [hu, hw, hu4, hsum]
  rw [div_eq_one_iff_eq (by intro h; apply hu4; linarith)]
  ring

/-- **Single-Step Pure-`ε` Log-Likelihood Ratio MGF Bound** (Dwork–Rothblum–Vadhan 2010;
Dwork–Roth 2014, Lemma 3.17): if probability measures `P, Q` satisfy
`IsApproxIndistinguishable ε 0 P Q`, then for every `t ≥ 0`,
`∫ y, exp(t * llr P Q y) ∂P ≤ exp(t * (t + 1) * ε² / 2)`. -/
theorem IsApproxIndistinguishable.integral_exp_mul_llr_le
    {Y : Type*} [MeasurableSpace Y] {ε t : ℝ} {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : IsApproxIndistinguishable ε 0 P Q) (ht : 0 ≤ t) :
    ∫ y, Real.exp (t * MeasureTheory.llr P Q y) ∂P ≤
      Real.exp (t * (t + 1) * ε ^ 2 / 2) := by
  rcases eq_or_lt_of_le hPQ.nonneg_of_zero with rfl | hε
  · obtain rfl := hPQ.eq_of_zero_zero
    have hae : (fun y ↦ Real.exp (t * MeasureTheory.llr P P y)) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [P.rnDeriv_self] with y hy
      simp [MeasureTheory.llr_def, hy]
    rw [integral_congr_ae hae]
    simp
  · let a : ℝ := Real.exp (-ε)
    let b : ℝ := Real.exp ε
    have hab : a < b := Real.exp_lt_exp.mpr (by linarith)
    have hba : 0 < b - a := sub_pos.mpr hab
    let v : Y → ℝ := fun y ↦ (Q.rnDeriv P y).toReal
    have hv_mem : ∀ᵐ y ∂P, v y ∈ Set.Icc a b :=
      hPQ.absolutelyContinuous hPQ.symm.ae_toReal_rnDeriv_mem_Icc
    have hv_eq : ∀ᵐ y ∂P, Real.exp (t * MeasureTheory.llr P Q y) = (v y) ^ (-t) := by
      filter_upwards [hPQ.ae_toReal_rnDeriv_mem_Icc,
        Measure.inv_rnDeriv' hPQ.absolutelyContinuous,
        hPQ.absolutelyContinuous (Measure.rnDeriv_lt_top P Q)] with y hu hinv hlt
      have hu_pos : 0 < (P.rnDeriv Q y).toReal := (Real.exp_pos (-ε)).trans_le hu.1
      have hinv' : Q.rnDeriv P y = (P.rnDeriv Q y)⁻¹ := inv_eq_iff_eq_inv.mp hinv
      have hv_def : v y = ((P.rnDeriv Q y).toReal)⁻¹ := by
        dsimp [v]
        rw [hinv', ENNReal.toReal_inv]
      have hv_pos : 0 < v y := hv_def ▸ inv_pos.mpr hu_pos
      dsimp [MeasureTheory.llr]
      rw [← inv_inv ((P.rnDeriv Q y).toReal), Real.log_inv, ← hv_def,
        Real.rpow_def_of_pos hv_pos]
      ring_nf
    let A : ℝ := (Real.exp (-t * ε) - Real.exp (t * ε)) / (b - a)
    let B : ℝ := (b * Real.exp (t * ε) - a * Real.exp (-t * ε)) / (b - a)
    have hpoint : ∀ᵐ y ∂P, Real.exp (t * MeasureTheory.llr P Q y) ≤ A * v y + B := by
      filter_upwards [hv_mem, hv_eq] with y hvy heq
      rw [heq]
      have hsec := rpow_neg_secant_le ht hε hvy
      have hlin :
          ((b - v y) * Real.exp (t * ε) + (v y - a) * Real.exp (-t * ε)) / (b - a) =
            A * v y + B := by
        dsimp [A, B]
        ring
      exact hsec.trans_eq hlin
    have hint_lhs : Integrable (fun y ↦ Real.exp (t * MeasureTheory.llr P Q y)) P := by
      refine (integrable_const (Real.exp (t * ε))).mono'
        ((MeasureTheory.measurable_llr P Q).const_mul t).exp.aestronglyMeasurable ?_
      filter_upwards [hPQ.ae_abs_llr_le] with y hy
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (abs_le.mp hy).2 ht
    have hint_v : Integrable v P := Measure.integrable_toReal_rnDeriv
    have hint_rhs : Integrable (fun y ↦ A * v y + B) P :=
      (hint_v.const_mul A).add (integrable_const B)
    have hint_v_eq : ∫ y, v y ∂P = 1 := by
      rw [Measure.integral_toReal_rnDeriv hPQ.symm.absolutelyContinuous, probReal_univ]
    have hcalc : ∫ y, (A * v y + B) ∂P =
        ((Real.exp ε - 1) * Real.exp (t * ε) +
          (1 - Real.exp (-ε)) * Real.exp (-t * ε)) / (Real.exp ε - Real.exp (-ε)) := by
      rw [integral_add (hint_v.const_mul A) (integrable_const B), integral_const_mul,
        hint_v_eq, integral_const, probReal_univ]
      simp only [smul_eq_mul, mul_one]
      dsimp [A, B, a, b]
      ring
    calc
      ∫ y, Real.exp (t * MeasureTheory.llr P Q y) ∂P
        ≤ ∫ y, (A * v y + B) ∂P := integral_mono_ae hint_lhs hint_rhs hpoint
      _ = ((Real.exp ε - 1) * Real.exp (t * ε) +
            (1 - Real.exp (-ε)) * Real.exp (-t * ε)) / (Real.exp ε - Real.exp (-ε)) := hcalc
      _ = Real.cosh ((t + 1 / 2) * ε) / Real.cosh (ε / 2) :=
          secant_at_one_eq_cosh_div_cosh hε
      _ ≤ Real.exp (t * (t + 1) * ε ^ 2 / 2) := cosh_div_cosh_le_exp ht hε.le

end SingleStepMGF

section AdaptiveComposition

/-- Dependent tuple of outputs across sequential steps `0, 1, ..., k - 1`. -/
abbrev OrderHistory (Y : ℕ → Type*) (k : ℕ) :=
  ∀ r : Fin k, Y r.1

/-- Sequential `k`-step adaptive kernel composition on dependent output spaces `Y j`:
at step `j`, `M j D prev` produces a distribution on `Y j` given the dataset `D` and the
previously realized trajectory `prev : OrderHistory Y j`. -/
@[expose]
noncomputable def composeAdaptiveOrders {Z : Type*} {n : ℕ}
    (Y : ℕ → Type*) [∀ j, MeasurableSpace (Y j)] (k : ℕ)
    (M : (j : ℕ) → (Fin n → Z) → OrderHistory Y j → Measure (Y j))
    (D : Fin n → Z) : Measure (OrderHistory Y k) :=
  match k with
  | 0 => Measure.dirac (fun r : Fin 0 ↦ Fin.elim0 r)
  | k + 1 =>
    (composeAdaptiveOrders Y k M D).bind fun prev ↦
      (M k D prev).map (Fin.snoc (α := fun r : Fin (k + 1) ↦ Y r.1) prev)

/-- Sequential `k`-step adaptive kernel composition on a homogeneous output space `Y`. -/
@[expose]
noncomputable def composeAdaptiveK {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}
    (k : ℕ) (K : (j : ℕ) → (Fin n → Z) → (Fin j → Y) → Measure Y)
    (D : Fin n → Z) : Measure (Fin k → Y) :=
  composeAdaptiveOrders (fun _ ↦ Y) k K D

lemma composeAdaptiveOrders_zero {Z : Type*} {n : ℕ}
    (Y : ℕ → Type*) [∀ j, MeasurableSpace (Y j)]
    (M : (j : ℕ) → (Fin n → Z) → OrderHistory Y j → Measure (Y j))
    (D : Fin n → Z) :
    composeAdaptiveOrders Y 0 M D = Measure.dirac (fun r : Fin 0 ↦ Fin.elim0 r) := by rfl

lemma composeAdaptiveOrders_succ {Z : Type*} {n : ℕ}
    (Y : ℕ → Type*) [∀ j, MeasurableSpace (Y j)] (k : ℕ)
    (M : (j : ℕ) → (Fin n → Z) → OrderHistory Y j → Measure (Y j))
    (D : Fin n → Z) :
    composeAdaptiveOrders Y (k + 1) M D =
      (composeAdaptiveOrders Y k M D).bind fun prev ↦
        (M k D prev).map (Fin.snoc (α := fun r : Fin (k + 1) ↦ Y r.1) prev) := by rfl

private lemma measurable_finSnoc_right {Y : ℕ → Type*} [∀ j, MeasurableSpace (Y j)]
    {k : ℕ} (prev : OrderHistory Y k) :
    Measurable (fun y : Y k ↦
      (Fin.snoc (α := fun r : Fin (k + 1) ↦ Y r.1) prev y : OrderHistory Y (k + 1))) := by
  refine measurable_pi_iff.mpr fun r ↦ ?_
  refine Fin.lastCases ?_ ?_ r
  · simp only [Fin.snoc_last]
    exact measurable_id
  · intro j
    simp only [Fin.snoc_castSucc]
    exact measurable_const

private lemma measurable_finSnoc {Y : ℕ → Type*} [∀ j, MeasurableSpace (Y j)] {k : ℕ} :
    Measurable (fun p : OrderHistory Y k × Y k ↦
      (Fin.snoc (α := fun r : Fin (k + 1) ↦ Y r.1) p.1 p.2 : OrderHistory Y (k + 1))) := by
  refine measurable_pi_iff.mpr fun r ↦ ?_
  refine Fin.lastCases ?_ ?_ r
  · simp only [Fin.snoc_last]
    exact measurable_snd
  · intro j
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

private lemma measurable_map_prodMk {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {κ : α → Measure γ} (hκ : Measurable κ) (hProb : ∀ a, IsProbabilityMeasure (κ a)) :
    Measurable (fun a : α ↦ (κ a).map (Prod.mk a)) := by
  let K : Kernel α γ := ⟨κ, hκ⟩
  have _ : IsMarkovKernel K := ⟨fun a ↦ hProb a⟩
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
  have heq :
      (fun a : α ↦ ((κ a).map (Prod.mk a)) E) =
        fun a : α ↦ ∫⁻ y : γ, E.indicator (1 : α × γ → ℝ≥0∞) (a, y) ∂(K a) := by
    ext a
    rw [Measure.map_apply measurable_prodMk_left hE]
    have hind :
        (fun y : γ ↦ E.indicator (1 : α × γ → ℝ≥0∞) (a, y)) =
          (Prod.mk a ⁻¹' E).indicator 1 := by
      ext y; by_cases hy : (a, y) ∈ E <;> simp [hy]
    rw [hind, lintegral_indicator (measurable_prodMk_left hE)]
    simp [K]
  rw [heq]
  have hm :
      Measurable (Function.uncurry (fun x z ↦ E.indicator (1 : α × γ → ℝ≥0∞) (x, z))) :=
    measurable_const.indicator hE
  exact hm.lintegral_kernel_prod_right

/-- Each step's induced map `prev ↦ (M k D prev).map (Fin.snoc prev)` is measurable whenever
`M k D` is measurable and probability-valued. -/
lemma measurable_map_finSnoc {Y : ℕ → Type*} [∀ j, MeasurableSpace (Y j)] {k : ℕ}
    {κ : OrderHistory Y k → Measure (Y k)} (hκ : Measurable κ)
    (hProb : ∀ prev, IsProbabilityMeasure (κ prev)) :
    Measurable (fun prev : OrderHistory Y k ↦
      (κ prev).map (Fin.snoc (α := fun r : Fin (k + 1) ↦ Y r.1) prev)) := by
  have heq :
      (fun prev : OrderHistory Y k ↦
        (κ prev).map (Fin.snoc (α := fun r : Fin (k + 1) ↦ Y r.1) prev)) =
      fun prev : OrderHistory Y k ↦
        ((κ prev).map (Prod.mk prev)).map
          (fun p : OrderHistory Y k × Y k ↦
            (Fin.snoc (α := fun r : Fin (k + 1) ↦ Y r.1) p.1 p.2 :
              OrderHistory Y (k + 1))) := by
    ext prev
    rw [Measure.map_map (measurable_finSnoc (Y := Y) (k := k)) measurable_prodMk_left]
    rfl
  rw [heq]
  exact (Measure.measurable_map _ (measurable_finSnoc (Y := Y) (k := k))).comp
    (measurable_map_prodMk hκ hProb)

/-- Sequential adaptive composition of probability kernels yields a probability measure at every
horizon `k`. -/
theorem isProbabilityMeasure_composeAdaptiveOrders {Z : Type*} {n : ℕ}
    (Y : ℕ → Type*) [∀ j, MeasurableSpace (Y j)] (k : ℕ)
    (M : (j : ℕ) → (Fin n → Z) → OrderHistory Y j → Measure (Y j))
    (hMm : ∀ j < k, ∀ D, Measurable (M j D))
    (hProb : ∀ j < k, ∀ D prev, IsProbabilityMeasure (M j D prev))
    (D : Fin n → Z) :
    IsProbabilityMeasure (composeAdaptiveOrders Y k M D) := by
  induction k with
  | zero =>
    rw [composeAdaptiveOrders_zero]
    infer_instance
  | succ k ih =>
    rw [composeAdaptiveOrders_succ]
    have _ : IsProbabilityMeasure (composeAdaptiveOrders Y k M D) :=
      ih (fun j hj ↦ hMm j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hProb j (Nat.lt_succ_of_lt hj))
    have hm := measurable_map_finSnoc (hMm k (Nat.lt_succ_self k) D)
      (hProb k (Nat.lt_succ_self k) D)
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ hm.aemeasurable]
    have huniv : ∀ prev : OrderHistory Y k,
        ((M k D prev).map (Fin.snoc (α := fun r : Fin (k + 1) ↦ Y r.1) prev)) Set.univ = 1 := by
      intro prev
      have _ := hProb k (Nat.lt_succ_self k) D prev
      rw [Measure.map_apply (measurable_finSnoc_right prev) MeasurableSet.univ]
      simp
    simp [huniv]

/-- Homogeneous specialization of `isProbabilityMeasure_composeAdaptiveOrders`. -/
theorem isProbabilityMeasure_composeAdaptiveK {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}
    (k : ℕ) (K : (j : ℕ) → (Fin n → Z) → (Fin j → Y) → Measure Y)
    (hKm : ∀ j < k, ∀ D, Measurable (K j D))
    (hProb : ∀ j < k, ∀ D prev, IsProbabilityMeasure (K j D prev))
    (D : Fin n → Z) :
    IsProbabilityMeasure (composeAdaptiveK k K D) :=
  isProbabilityMeasure_composeAdaptiveOrders (fun _ ↦ Y) k K hKm hProb D

private theorem composeAdaptiveOrders_range_dp {Z : Type*} {n : ℕ}
    (Y : ℕ → Type*) [∀ j, MeasurableSpace (Y j)] (k : ℕ)
    (M : (j : ℕ) → (Fin n → Z) → OrderHistory Y j → Measure (Y j))
    {εOrder δOrder : ℕ → ℝ}
    (hMm : ∀ j < k, ∀ D, Measurable (M j D))
    (hProb : ∀ j < k, ∀ D prev, IsProbabilityMeasure (M j D prev))
    (hDP : ∀ j < k, ∀ prev, IsApproxDPMechanism (fun D ↦ M j D prev) (εOrder j) (δOrder j)) :
    IsApproxDPMechanism (composeAdaptiveOrders Y k M)
      (∑ j ∈ Finset.range k, εOrder j) (∑ j ∈ Finset.range k, δOrder j) := by
  induction k with
  | zero =>
    rw [isApproxDPMechanism_iff, isDifferentiallyPrivate_iff]
    intro D D' _
    simp only [Finset.range_zero, Finset.sum_empty, composeAdaptiveOrders_zero]
    exact isApproxIndistinguishable_zero_zero_refl _
  | succ k ih =>
    have ih' := ih (fun j hj ↦ hMm j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hProb j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hDP j (Nat.lt_succ_of_lt hj))
    have hP₁ : ∀ D, IsProbabilityMeasure (composeAdaptiveOrders Y k M D) :=
      isProbabilityMeasure_composeAdaptiveOrders Y k M
        (fun j hj ↦ hMm j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hProb j (Nat.lt_succ_of_lt hj))
    have hbind := IsDifferentiallyPrivate.bindProd_of_isProbabilityMeasure
      hP₁
      (fun D ↦ (hMm k (Nat.lt_succ_self k) D).aemeasurable)
      (fun D prev ↦ hProb k (Nat.lt_succ_self k) D prev)
      ((isApproxDPMechanism_iff _ _ _).mp ih')
      (fun prev ↦ (isApproxDPMechanism_iff _ _ _).mp (hDP k (Nat.lt_succ_self k) prev))
    have hmap := hbind.map (measurable_finSnoc (Y := Y) (k := k))
    have heq : (fun D ↦ ((composeAdaptiveOrders Y k M D).bind fun prev ↦
        (M k D prev).map (Prod.mk prev)).map
          (fun p : OrderHistory Y k × Y k ↦
            (Fin.snoc (α := fun r : Fin (k + 1) ↦ Y r.1) p.1 p.2 : OrderHistory Y (k + 1)))) =
        composeAdaptiveOrders Y (k + 1) M := by
      funext D
      have hm_prod : Measurable (fun prev : OrderHistory Y k ↦ (M k D prev).map (Prod.mk prev)) :=
        measurable_map_prodMk (hMm k (Nat.lt_succ_self k) D) (hProb k (Nat.lt_succ_self k) D)
      rw [composeAdaptiveOrders_succ,
        Measure.map_bind hm_prod.aemeasurable (measurable_finSnoc (Y := Y) (k := k)).aemeasurable]
      congr 1
      funext prev
      rw [Measure.map_map (measurable_finSnoc (Y := Y) (k := k)) measurable_prodMk_left]
      rfl
    rw [heq] at hmap
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (isApproxDPMechanism_iff _ _ _).mpr hmap

/-- **Adaptive Multi-Order Basic Composition**: if `m + 1` adaptive order mechanisms
`M_0, ..., M_m` satisfy `(εOrder j, δOrder j)`-DP conditioned on any previous history, then
their sequential joint execution `composeAdaptiveOrders Y (m + 1) M` satisfies
`(∑ j ∈ Finset.Icc 0 m, εOrder j, ∑ j ∈ Finset.Icc 0 m, δOrder j)`-DP. -/
theorem adaptive_multiOrder_basic_composition {Z : Type*} {n m : ℕ}
    (Y : ℕ → Type*) [∀ j, MeasurableSpace (Y j)]
    (M : (j : ℕ) → (Fin n → Z) → OrderHistory Y j → Measure (Y j))
    {εOrder δOrder : ℕ → ℝ}
    (hMm : ∀ j ∈ Finset.Icc 0 m, ∀ D, Measurable (M j D))
    (hProb : ∀ j ∈ Finset.Icc 0 m, ∀ D prev, IsProbabilityMeasure (M j D prev))
    (hDP : ∀ j ∈ Finset.Icc 0 m, ∀ prev,
      IsApproxDPMechanism (fun D ↦ M j D prev) (εOrder j) (δOrder j)) :
    IsApproxDPMechanism (composeAdaptiveOrders Y (m + 1) M)
      (∑ j ∈ Finset.Icc 0 m, εOrder j) (∑ j ∈ Finset.Icc 0 m, δOrder j) := by
  have hrange : Finset.range (m + 1) = Finset.Icc 0 m := by
    ext j
    simp
  rw [← hrange]
  refine composeAdaptiveOrders_range_dp Y (m + 1) M ?_ ?_ ?_
  · intro j hj
    exact hMm j (hrange ▸ Finset.mem_range.mpr hj)
  · intro j hj
    exact hProb j (hrange ▸ Finset.mem_range.mpr hj)
  · intro j hj
    exact hDP j (hrange ▸ Finset.mem_range.mpr hj)

/-- Pure-`ε` basic bound for `k`-step adaptive composition:
`IsPureDPMechanism (composeAdaptiveK k K) ((k : ℝ) * ε)`. -/
theorem composeAdaptiveK_isPureDP {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}
    (k : ℕ) (K : (j : ℕ) → (Fin n → Z) → (Fin j → Y) → Measure Y) {ε : ℝ}
    (hKm : ∀ j < k, ∀ D, Measurable (K j D))
    (hProb : ∀ j < k, ∀ D prev, IsProbabilityMeasure (K j D prev))
    (hDP : ∀ j < k, ∀ prev, IsPureDPMechanism (fun D ↦ K j D prev) ε) :
    IsPureDPMechanism (composeAdaptiveK k K) ((k : ℝ) * ε) := by
  have h := composeAdaptiveOrders_range_dp (fun _ ↦ Y) k K
    (εOrder := fun _ ↦ ε) (δOrder := fun _ ↦ 0) hKm hProb
    (fun j hj prev ↦ (isApproxDPMechanism_iff _ _ _).mpr
      ((isPureDPMechanism_iff _ _).mp (hDP j hj prev)))
  simpa [composeAdaptiveK, isPureDPMechanism_iff, isApproxDPMechanism_iff] using h

end AdaptiveComposition

end

end Papers.arxiv_2409_19060
