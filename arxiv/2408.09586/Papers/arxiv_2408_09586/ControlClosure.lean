module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua M. Siktar, "Existence of Solutions
   for Fractional Optimal Control Problems with Superlinear-subcritical Controls",
   arXiv:2408.09586, https://arxiv.org/abs/2408.09586. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.NemytskiiPotential
public import PaperLib.Analysis.Sobolev.CylinderMorrey
public import Papers.arxiv_2408_09586.StateExistence
public import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Admissible Control Sets and Sequential Closedness of Admissible Pairs (Section 3)

Formalization of Section 3 (Subsection 3.1 nonemptiness, convexity, and closedness Lemmas 3.1–3.2;
Subsection 3.2 sequential closedness Lemmas 3.3–3.4 of admissible state–control pairs) of Joshua M.
Siktar, *Existence of Solutions for Fractional Optimal Control Problems with Superlinear-subcritical
Controls* (`arXiv:2408.09586v2`), under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_09586

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Interval NNReal Topology

/-! ### 3. Construction, Convexity, and Closedness of Admissible Controls (Lemmas 3.1–3.2) -/

section ControlSetProperties

variable {n : ℕ}

/-- Prototypical superlinear-subcritical control `g(x, t) = a(x) |t|^{q - 2} t` on `Ω × ℝ`. -/
@[expose]
def protoControl (a : EuclideanSpace ℝ (Fin n) → ℝ) (q : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  a x * |t| ^ (q - 2) * t

theorem protoControl_def (a : EuclideanSpace ℝ (Fin n) → ℝ) (q : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    protoControl a q x t = a x * |t| ^ (q - 2) * t := rfl

@[simp, grind =]
theorem protoControl_apply (a : EuclideanSpace ℝ (Fin n) → ℝ) (q : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    protoControl a q x t = a x * |t| ^ (q - 2) * t := rfl

theorem protoControl_zero_right (a : EuclideanSpace ℝ (Fin n) → ℝ) (q : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    protoControl a q x 0 = 0 := by simp [protoControl]

private lemma hasDerivAt_rpow_signed_aux {q : ℝ} (hq : 1 < q) (u : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ |τ| ^ q / q) (|u| ^ (q - 2) * u) u := by
  have hq0 : q ≠ 0 := by linarith
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hd : HasDerivAt (fun τ : ℝ ↦ (-τ) ^ q / q) ((-u) ^ (q - 2) * u) u := by
      convert ((Real.hasDerivAt_rpow_const (p := q) (Or.inl (neg_pos.mpr hu).ne')).comp u
        (hasDerivAt_neg u)).mul_const q⁻¹ using 1
      · ext τ; exact div_eq_mul_inv _ _
      · have hpow : (-u) ^ (q - 1) = (-u) ^ (q - 2) * (-u) := by
          rw [← Real.rpow_add_one (neg_pos.mpr hu).ne']; congr 1; ring
        rw [hpow]; field_simp [hq0]
    refine (hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Iio_mem_nhds hu) fun τ hτ ↦ by
      rw [abs_of_neg hτ])).congr_deriv ?_
    rw [abs_of_neg hu]
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, abs_zero, Real.zero_rpow hq0, zero_div, sub_zero, smul_eq_mul, mul_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    have hc0 : ContinuousAt (fun τ : ℝ ↦ |τ| ^ (q - 1) / q) 0 :=
      (((Real.continuous_rpow_const (by linarith)).comp continuous_abs).div_const q).continuousAt
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hc0 c hc
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with τ hτ
    have hτ' := hδ_ball (Metric.mem_ball.mp hτ)
    rw [abs_zero, Real.zero_rpow (by linarith : q - 1 ≠ 0), zero_div, dist_zero_right,
      Real.norm_eq_abs, abs_of_nonneg
        (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by linarith))] at hτ'
    rw [Real.norm_eq_abs, abs_of_nonneg
      (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by linarith)), Real.norm_eq_abs]
    have hpow : |τ| ^ q / q = (|τ| ^ (q - 1) / q) * |τ| := by
      by_cases hτ0 : τ = 0
      · simp [hτ0, Real.zero_rpow hq0]
      · rw [div_mul_eq_mul_div, ← Real.rpow_add_one (abs_pos.mpr hτ0).ne', sub_add_cancel]
    rw [hpow]; exact mul_le_mul_of_nonneg_right hτ'.le (abs_nonneg _)
  · have hd : HasDerivAt (fun τ : ℝ ↦ τ ^ q / q) (u ^ (q - 2) * u) u := by
      convert (Real.hasDerivAt_rpow_const (p := q) (Or.inl hu.ne')).mul_const q⁻¹ using 1
      · ext τ; exact div_eq_mul_inv _ _
      · have hpow : u ^ (q - 1) = u ^ (q - 2) * u := by
          rw [← Real.rpow_add_one hu.ne']; congr 1; ring
        rw [hpow]; field_simp [hq0]
    refine (hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hu) fun τ hτ ↦ by
      rw [abs_of_pos hτ])).congr_deriv ?_
    rw [abs_of_pos hu]

private lemma hasDerivAt_rpow_signed {q : ℝ} (hq : 2 < q) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ |u| ^ (q - 2) * u) ((q - 1) * |t| ^ (q - 2)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hd : HasDerivAt (fun u : ℝ ↦ -((-u) ^ (q - 1))) ((q - 1) * (-t) ^ (q - 2)) t := by
      convert ((Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl (neg_pos.mpr ht).ne')).comp t
        (hasDerivAt_neg t)).neg using 1
      · rfl
      · ring_nf
    refine (hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Iio_mem_nhds ht) fun u hu ↦ by
      rw [abs_of_neg hu]
      calc (-u) ^ (q - 2) * u = -((-u) ^ (q - 2) * (-u)) := by ring
        _ = -((-u) ^ ((q - 2) + 1)) := by rw [Real.rpow_add_one (neg_pos.mpr hu).ne']
        _ = -((-u) ^ (q - 1)) := by congr 2; ring)).congr_deriv ?_
    rw [abs_of_neg ht]
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, abs_zero, Real.zero_rpow (by linarith : q - 2 ≠ 0), sub_zero,
      smul_eq_mul, mul_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    have hc0 : ContinuousAt (fun u : ℝ ↦ |u| ^ (q - 2)) 0 :=
      ((Real.continuous_rpow_const (by linarith)).comp continuous_abs).continuousAt
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hc0 c hc
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with u hu
    have hu' := hδ_ball (Metric.mem_ball.mp hu)
    rw [abs_zero, Real.zero_rpow (by linarith : q - 2 ≠ 0), dist_zero_right,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at hu'
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hu'.le (abs_nonneg _)
  · have hd : HasDerivAt (fun u : ℝ ↦ u ^ (q - 1)) ((q - 1) * t ^ (q - 2)) t := by
      convert Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl ht.ne') using 2; ring_nf
    refine (hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun u hu ↦ by
      rw [abs_of_pos hu, ← Real.rpow_add_one hu.ne']; congr 1; ring)).congr_deriv ?_
    rw [abs_of_pos ht]

private lemma contDiff_rpow_signed {q : ℝ} (hq : 2 < q) :
    ContDiff ℝ 1 (fun t : ℝ ↦ |t| ^ (q - 2) * t) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_rpow_signed hq t).differentiableAt, ?_⟩
  have hderiv_eq : (deriv fun t : ℝ ↦ |t| ^ (q - 2) * t) = fun t ↦ (q - 1) * |t| ^ (q - 2) :=
    funext fun t ↦ (hasDerivAt_rpow_signed hq t).deriv
  rw [hderiv_eq]
  exact continuous_const.mul ((Real.continuous_rpow_const (by linarith)).comp continuous_abs)

/-- Any `C^1` spatial coefficient `a` with `2 < q` yields a `W^{1,r}(Ω × (-M, M))` representative
for `protoControl a q`. -/
theorem exists_w1p_cylinder_protoControl {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {a : EuclideanSpace ℝ (Fin n) → ℝ} (ha : ContDiff ℝ 1 a)
    {q r : ℝ} (hq : 2 < q) [Fact (1 ≤ ENNReal.ofReal r)] (M : ℝ) :
    ∃ w : W1p volume (MeasureTheory.cylinderOpen Ω M) (ENNReal.ofReal r),
      W1p.value w =ᵐ[volume.restrict (MeasureTheory.cylinderOpen Ω M : Set _)]
        fun z ↦ protoControl a q z.fst z.snd := by
  let p2 := WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  let π₁ : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp p2.toContinuousLinearMap
  let π₂ : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp p2.toContinuousLinearMap
  have hg_eq : (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ↦
      a (π₁ z) * (|π₂ z| ^ (q - 2) * π₂ z)) =
      (fun z ↦ protoControl a q z.fst z.snd) :=
    funext fun z ↦ by dsimp only [π₁, π₂]; rw [protoControl_def, mul_assoc]; rfl
  have hg : ContDiff ℝ 1
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ↦ protoControl a q z.fst z.snd) := by
    rw [← hg_eq]; exact (ha.comp π₁.contDiff).mul ((contDiff_rpow_signed hq).comp π₂.contDiff)
  exact MeasureTheory.exists_w1p_cylinder_of_contDiff
    (g := fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ protoControl a q p.1 p.2) hΩ hg

/-- Exact primitive `antiderivG (protoControl a q) x t = a x * (|t| ^ q / q)` for `2 < q`. -/
theorem antiderivG_protoControl {q : ℝ} (hq : 2 < q)
    (a : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    antiderivG (protoControl a q) x t = a x * (|t| ^ q / q) := by
  rw [antiderivG_def]; simp_rw [protoControl_def, mul_assoc (a x)]
  rw [intervalIntegral.integral_const_mul]; congr 1
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_rpow_signed_aux (by linarith) u)
    ((contDiff_rpow_signed hq).continuous.intervalIntegrable 0 t)
  simpa [Real.zero_rpow (by linarith : q ≠ 0)] using hint

private lemma protoControl_small_t_modulus {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_nn : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ a x)
    {a₂ q : ℝ} (ha₂ : 0 < a₂)
    (ha_le : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), a x ≤ a₂)
    (hq : 2 < q) {ε : ℝ} (hε : 0 < ε) :
    0 < (ε / (a₂ + 1)) ^ (1 / (q - 2)) ∧
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ,
        t ≠ 0 → |t| < (ε / (a₂ + 1)) ^ (1 / (q - 2)) → |protoControl a q x t / t| < ε := by
  refine ⟨Real.rpow_pos_of_pos (by positivity) _, fun x hx t ht0 ht ↦ ?_⟩
  have hdiv : |protoControl a q x t / t| = a x * |t| ^ (q - 2) := by
    rw [protoControl_def, mul_div_cancel_right₀ _ ht0, abs_mul, abs_of_nonneg (ha_nn x hx),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hpow : |t| ^ (q - 2) ≤ ε / (a₂ + 1) :=
    (Real.rpow_le_rpow (abs_nonneg _) ht.le (by linarith)).trans_eq
      (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one])
  rw [hdiv]
  calc a x * |t| ^ (q - 2) ≤ a₂ * (ε / (a₂ + 1)) :=
        mul_le_mul (ha_le x hx) hpow (Real.rpow_nonneg (abs_nonneg _) _) ha₂.le
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith

private lemma protoControl_isControlCore {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → ℝ} (ha_cd : ContDiff ℝ 1 a)
    (ha_nn : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ a x)
    {a₁ a₂ μ r q : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (ha_le : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), a x ≤ a₂)
    (hμ : 2 < μ) (hr : (n : ℝ) + 1 < r) (hq : 2 < q)
    {C : ℝ → ℝ} (hC_pos : ∀ M > 0, 0 < C M)
    (hC_w1p : ∀ hr1 : 1 ≤ r, HasCylinderW1rBound Ω r hr1 C (protoControl a q)) :
    IsControlCore Ω a₁ a₂ μ r q C (protoControl a q) := by
  refine ⟨ha₁, ha₂, hμ, hr, hq, hC_pos, ?_, hC_w1p, fun x hx t ↦ ?_, fun ε hε ↦ ?_⟩
  · exact (((ha_cd.continuous.comp continuous_fst).mul
      (((Real.continuous_rpow_const (by linarith)).comp continuous_abs).comp continuous_snd)).mul
      continuous_snd).continuousOn
  · have habs : |protoControl a q x t| = a x * |t| ^ (q - 1) := by
      rw [protoControl_def, abs_mul, abs_mul, abs_of_nonneg (ha_nn x hx),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_assoc]
      by_cases ht0 : t = 0
      · simp [ht0, Real.zero_rpow (by linarith : q - 2 ≠ 0),
          Real.zero_rpow (by linarith : q - 1 ≠ 0)]
      · rw [← Real.rpow_add_one (abs_pos.mpr ht0).ne']; congr 2; ring
    rw [habs]; nlinarith [ha_le x hx, Real.rpow_nonneg (abs_nonneg t) (q - 1)]
  · obtain ⟨hδ, hbound⟩ := protoControl_small_t_modulus ha_nn ha₂ ha_le hq hε
    exact ⟨(ε / (a₂ + 1)) ^ (1 / (q - 2)), hδ, hbound⟩

private lemma protoControl_ar_bounds {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → ℝ} {a_min μ q ω₀ c₀ : ℝ} (ha_min_pos : 0 < a_min)
    (ha_min : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), a_min ≤ a x)
    (hμ : 2 < μ) (hμq : μ ≤ q) (hq : 2 < q) (hω : 0 < ω₀)
    (hc₀_le : c₀ ≤ μ * a_min * (ω₀ ^ q / q))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {t : ℝ} (ht : ω₀ ≤ |t|) :
    c₀ ≤ μ * antiderivG (protoControl a q) x t ∧
      μ * antiderivG (protoControl a q) x t ≤ t * protoControl a q x t := by
  have ht_pos : 0 < |t| := lt_of_lt_of_le hω ht
  have ha_pos : 0 < a x := lt_of_lt_of_le ha_min_pos (ha_min x hx)
  rw [antiderivG_protoControl hq]
  refine ⟨?_, ?_⟩
  · have hpow : ω₀ ^ q / q ≤ |t| ^ q / q :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow hω.le ht (by linarith)) (by linarith)
    calc c₀ ≤ (μ * a_min) * (ω₀ ^ q / q) := hc₀_le
      _ ≤ (μ * a x) * (|t| ^ q / q) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (ha_min x hx) (by linarith)) hpow
            (div_nonneg (Real.rpow_nonneg hω.le _) (by linarith))
            (mul_nonneg (by linarith) ha_pos.le)
      _ = μ * (a x * (|t| ^ q / q)) := mul_assoc _ _ _
  · have hpow_eq : t * protoControl a q x t = a x * |t| ^ q := by
      rw [protoControl_def]
      calc t * (a x * |t| ^ (q - 2) * t) = a x * (|t| ^ (q - 2) * t ^ 2) := by ring
        _ = a x * (|t| ^ (q - 2) * |t| ^ (2 : ℝ)) := by
            rw [← sq_abs t, ← Real.rpow_natCast |t| 2]; norm_num
        _ = a x * |t| ^ q := by rw [← Real.rpow_add ht_pos]; ring_nf
    rw [hpow_eq]
    have hratio : μ / q ≤ 1 := (div_le_one (by linarith)).mpr hμq
    calc μ * (a x * (|t| ^ q / q)) = (μ / q) * (a x * |t| ^ q) := by ring
      _ ≤ 1 * (a x * |t| ^ q) :=
          mul_le_mul_of_nonneg_right hratio
            (mul_nonneg ha_pos.le (Real.rpow_nonneg (abs_nonneg _) _))
      _ = a x * |t| ^ q := one_mul _

/-- Prototypical control `a(x) |t|^{q - 2} t` belongs to `IsAdmissibleControlRepaired`
whenever `0 < a_min ≤ a(x) ≤ a_max ≤ a₂` and `μ ≤ q`. -/
theorem protoControl_isAdmissibleControlRepaired {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → ℝ} (ha_cd : ContDiff ℝ 1 a)
    {a_min a_max a₁ a₂ μ r q s ω₀ c₀ : ℝ}
    (ha_min_pos : 0 < a_min) (ha_min : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), a_min ≤ a x)
    (ha_max : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), a x ≤ a_max)
    (ha_max_le : a_max ≤ a₂) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hμ : 2 < μ) (hμq : μ ≤ q)
    (hr : (n : ℝ) + 1 < r) (hq : 2 < q) (hqs : q < sobolevCritFrac n s)
    (hω : 0 < ω₀) (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ μ * a_min * (ω₀ ^ q / q))
    {C : ℝ → ℝ} (hC_pos : ∀ M > 0, 0 < C M)
    (hC_w1p : ∀ hr1 : 1 ≤ r, HasCylinderW1rBound Ω r hr1 C (protoControl a q)) :
    IsAdmissibleControlRepaired Ω s a₁ a₂ μ r q ω₀ c₀
      (fun ε ↦ (ε / (a₂ + 1)) ^ (1 / (q - 2))) C (protoControl a q) :=
  ⟨hqs, hω, hc₀, protoControl_isControlCore ha_cd (fun x hx ↦ ha_min_pos.le.trans (ha_min x hx))
    ha₁ ha₂ (fun x hx ↦ (ha_max x hx).trans ha_max_le) hμ hr hq hC_pos hC_w1p,
    fun _ hε ↦
      let hm := protoControl_small_t_modulus (fun x hx ↦ ha_min_pos.le.trans (ha_min x hx)) ha₂
        (fun x hx ↦ (ha_max x hx).trans ha_max_le) hq hε
      ⟨hm.1, fun x hx t ht0 ht ↦ (hm.2 x hx t ht0 ht).le⟩,
    fun _ hx _ ht ↦ protoControl_ar_bounds ha_min_pos ha_min hμ hμq hq hω hc₀_le hx ht⟩

/-- Prototypical control `a(x) |t|^{q - 2} t` belongs to `IsLocalAdmissibleControlRepaired`
whenever `0 < a_min ≤ a(x) ≤ a_max ≤ a₂` and `μ ≤ q`. -/
theorem protoControl_isLocalAdmissibleControlRepaired {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → ℝ} (ha_cd : ContDiff ℝ 1 a)
    {a_min a_max a₁ a₂ μ r q ω₀ c₀ : ℝ}
    (ha_min_pos : 0 < a_min) (ha_min : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), a_min ≤ a x)
    (ha_max : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), a x ≤ a_max)
    (ha_max_le : a_max ≤ a₂) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hμ : 2 < μ) (hμq : μ ≤ q)
    (hr : (n : ℝ) + 1 < r) (hq : 2 < q) (hql : q < sobolevCritLoc n)
    (hω : 0 < ω₀) (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ μ * a_min * (ω₀ ^ q / q))
    {C : ℝ → ℝ} (hC_pos : ∀ M > 0, 0 < C M)
    (hC_w1p : ∀ hr1 : 1 ≤ r, HasCylinderW1rBound Ω r hr1 C (protoControl a q)) :
    IsLocalAdmissibleControlRepaired Ω a₁ a₂ μ r q ω₀ c₀
      (fun ε ↦ (ε / (a₂ + 1)) ^ (1 / (q - 2))) C (protoControl a q) :=
  ⟨hql, hω, hc₀, protoControl_isControlCore ha_cd (fun x hx ↦ ha_min_pos.le.trans (ha_min x hx))
    ha₁ ha₂ (fun x hx ↦ (ha_max x hx).trans ha_max_le) hμ hr hq hC_pos hC_w1p,
    fun _ hε ↦
      let hm := protoControl_small_t_modulus (fun x hx ↦ ha_min_pos.le.trans (ha_min x hx)) ha₂
        (fun x hx ↦ (ha_max x hx).trans ha_max_le) hq hε
      ⟨hm.1, fun x hx t ht0 ht ↦ (hm.2 x hx t ht0 ht).le⟩,
    fun _ hx _ ht ↦ protoControl_ar_bounds ha_min_pos ha_min hμ hμq hq hω hc₀_le hx ht⟩

private lemma exists_cylinderBound_protoOne {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {r q : ℝ} (hr : (n : ℝ) + 1 < r) (hq : 2 < q) :
    ∃ C : ℝ → ℝ, (∀ M > 0, 0 < C M) ∧
      ∀ hr1 : 1 ≤ r, HasCylinderW1rBound Ω r hr1 C (protoControl (fun _ ↦ 1) q) := by
  have hfact : Fact (1 ≤ ENNReal.ofReal r) :=
    ⟨ENNReal.one_le_ofReal.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hex : ∀ M : ℝ, ∃ w : W1p volume (MeasureTheory.cylinderOpen Ω M) (ENNReal.ofReal r),
      W1p.value w =ᵐ[volume.restrict (MeasureTheory.cylinderOpen Ω M : Set _)]
        fun z ↦ protoControl (fun _ ↦ 1) q z.fst z.snd :=
    fun M ↦ @exists_w1p_cylinder_protoControl _ Ω hΩ _ contDiff_const q r hq hfact M
  refine ⟨fun M ↦ ‖(hex M).choose‖ + 1,
    fun _ _ ↦ add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one, fun hr1 M _ ↦ ?_⟩
  convert (⟨(hex M).choose, le_add_of_nonneg_right zero_le_one, (hex M).choose_spec⟩ :
    ∃ w : W1p volume (MeasureTheory.cylinderOpen Ω M) (ENNReal.ofReal r),
      ‖w‖ ≤ ‖(hex M).choose‖ + 1 ∧
      W1p.value w =ᵐ[volume.restrict (MeasureTheory.cylinderOpen Ω M : Set _)]
        fun z ↦ protoControl (fun _ ↦ 1) q z.fst z.snd)

/-- Non-emptiness of the repaired nonlocal admissible control set `Z_{ad}`. -/
theorem nonempty_isAdmissibleControlRepaired {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {s μ r q : ℝ} (hμ : 2 < μ) (hμq : μ ≤ q)
    (hr : (n : ℝ) + 1 < r) (hq : 2 < q) (hqs : q < sobolevCritFrac n s) :
    ∃ (a₁ a₂ ω₀ c₀ : ℝ) (δ C : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      IsAdmissibleControlRepaired Ω s a₁ a₂ μ r q ω₀ c₀ δ C g := by
  obtain ⟨C, hC_pos, hC_w1p⟩ := exists_cylinderBound_protoOne hΩ hr hq
  refine ⟨1, 1, 1, μ / q, fun ε ↦ (ε / (1 + 1)) ^ (1 / (q - 2)), C,
    protoControl (fun _ ↦ 1) q,
    protoControl_isAdmissibleControlRepaired contDiff_const zero_lt_one (fun _ _ ↦ le_rfl)
      (fun _ _ ↦ le_rfl) le_rfl zero_lt_one zero_lt_one hμ hμq hr hq hqs zero_lt_one
      (by positivity) (by simp [div_eq_mul_inv]) hC_pos hC_w1p⟩

/-- Non-emptiness of the repaired local admissible control set `Z^{loc}_{ad}`. -/
theorem nonempty_isLocalAdmissibleControlRepaired {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {μ r q : ℝ} (hμ : 2 < μ) (hμq : μ ≤ q)
    (hr : (n : ℝ) + 1 < r) (hq : 2 < q) (hql : q < sobolevCritLoc n) :
    ∃ (a₁ a₂ ω₀ c₀ : ℝ) (δ C : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      IsLocalAdmissibleControlRepaired Ω a₁ a₂ μ r q ω₀ c₀ δ C g := by
  obtain ⟨C, hC_pos, hC_w1p⟩ := exists_cylinderBound_protoOne hΩ hr hq
  refine ⟨1, 1, 1, μ / q, fun ε ↦ (ε / (1 + 1)) ^ (1 / (q - 2)), C,
    protoControl (fun _ ↦ 1) q,
    protoControl_isLocalAdmissibleControlRepaired contDiff_const zero_lt_one (fun _ _ ↦ le_rfl)
      (fun _ _ ↦ le_rfl) le_rfl zero_lt_one zero_lt_one hμ hμq hr hq hql zero_lt_one
      (by positivity) (by simp [div_eq_mul_inv]) hC_pos hC_w1p⟩

/-- Non-emptiness of the nonlocal admissible state-control pair set `\mathcal{A}`. -/
theorem nonempty_nonlocalAdmissiblePairs {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → ℝ}
    [hfact : Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    {s μ r q : ℝ} (hμ : 2 < μ) (hμq : μ ≤ q)
    (hr : (n : ℝ) + 1 < r) (hq : 2 < q) (hqs : q < sobolevCritFrac n s) :
    ∃ (a₁ a₂ ω₀ c₀ : ℝ) (δ C : ℝ → ℝ),
      (NonlocalAdmissiblePairs Ω K s a₁ a₂ μ r q ω₀ c₀ δ C).Nonempty := by
  obtain ⟨a₁, a₂, ω₀, c₀, δ, C, g, hg⟩ :=
    nonempty_isAdmissibleControlRepaired hfact.out.2.2.1 hμ hμq hr hq hqs
  exact ⟨a₁, a₂, ω₀, c₀, δ, C, ⟨0, g⟩, zero_mem_nonlocalAdmissiblePairs hg⟩

/-- Non-emptiness of the local admissible state-control pair set `\mathcal{A}^{loc}`. -/
theorem nonempty_localAdmissiblePairs {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {μ r q : ℝ} (hμ : 2 < μ) (hμq : μ ≤ q)
    (hr : (n : ℝ) + 1 < r) (hq : 2 < q) (hql : q < sobolevCritLoc n) :
    ∃ (a₁ a₂ ω₀ c₀ : ℝ) (δ C : ℝ → ℝ),
      (LocalAdmissiblePairs Ω a₁ a₂ μ r q ω₀ c₀ δ C).Nonempty := by
  obtain ⟨a₁, a₂, ω₀, c₀, δ, C, g, hg⟩ :=
    nonempty_isLocalAdmissibleControlRepaired hΩ hμ hμq hr hq hql
  exact ⟨a₁, a₂, ω₀, c₀, δ, C, ⟨0, g⟩, zero_mem_localAdmissiblePairs hg⟩

private lemma isControlCore_convex_ar {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {a₁ a₂ μ r q ω₀ c₀ : ℝ} {δ C : ℝ → ℝ} {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hc₁ : IsControlCore Ω a₁ a₂ μ r q C g₁) (hc₂ : IsControlCore Ω a₁ a₂ μ r q C g₂)
    (hδ₁ : ∀ ε : ℝ, 0 < ε → 0 < δ ε ∧
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, t ≠ 0 → |t| < δ ε → |g₁ x t / t| ≤ ε)
    (hδ₂ : ∀ ε : ℝ, 0 < ε → 0 < δ ε ∧
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, t ≠ 0 → |t| < δ ε → |g₂ x t / t| ≤ ε)
    (har₁ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, ω₀ ≤ |t| →
      c₀ ≤ μ * antiderivG g₁ x t ∧ μ * antiderivG g₁ x t ≤ t * g₁ x t)
    (har₂ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, ω₀ ≤ |t| →
      c₀ ≤ μ * antiderivG g₂ x t ∧ μ * antiderivG g₂ x t ≤ t * g₂ x t)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hθ : θ₁ + θ₂ = 1) :
    IsControlCore Ω a₁ a₂ μ r q C (θ₁ • g₁ + θ₂ • g₂) ∧
      (∀ ε : ℝ, 0 < ε → 0 < δ ε ∧
        ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ,
          t ≠ 0 → |t| < δ ε → |(θ₁ • g₁ + θ₂ • g₂) x t / t| ≤ ε) ∧
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, ω₀ ≤ |t| →
        c₀ ≤ μ * antiderivG (θ₁ • g₁ + θ₂ • g₂) x t ∧
          μ * antiderivG (θ₁ • g₁ + θ₂ • g₂) x t ≤ t * (θ₁ • g₁ + θ₂ • g₂) x t := by
  rcases hc₁ with ⟨ha₁, ha₂, hμ, hr, hq, hC_pos, hcont₁, hw1p₁, hgr₁, hsm₁⟩
  rcases hc₂ with ⟨_, _, _, _, _, _, hcont₂, hw1p₂, hgr₂, hsm₂⟩
  refine ⟨⟨ha₁, ha₂, hμ, hr, hq, hC_pos,
    (continuousOn_const.mul hcont₁).add (continuousOn_const.mul hcont₂),
    ?_, fun x hx t ↦ ?_, fun ε hε ↦ ?_⟩, fun ε hε ↦ ?_, fun x hx t ht ↦ ?_⟩
  · intro hr1 M hM
    have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr hr1⟩
    obtain ⟨w₁, hw₁_norm, hw₁_ae⟩ := hw1p₁ hr1 M hM
    obtain ⟨w₂, hw₂_norm, hw₂_ae⟩ := hw1p₂ hr1 M hM
    refine ⟨θ₁ • w₁ + θ₂ • w₂, ?_, ?_⟩
    · calc ‖θ₁ • w₁ + θ₂ • w₂‖ ≤ ‖θ₁ • w₁‖ + ‖θ₂ • w₂‖ := norm_add_le _ _
        _ = θ₁ * ‖w₁‖ + θ₂ * ‖w₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ₁, Real.norm_of_nonneg hθ₂]
        _ ≤ θ₁ * C M + θ₂ * C M :=
            add_le_add (mul_le_mul_of_nonneg_left hw₁_norm hθ₁)
              (mul_le_mul_of_nonneg_left hw₂_norm hθ₂)
        _ = C M := by linear_combination C M * hθ
    · have hval : W1p.value (θ₁ • w₁ + θ₂ • w₂) = θ₁ • W1p.value w₁ + θ₂ • W1p.value w₂ := by
        rw [← W1p.valueL_apply, map_add, map_smul, map_smul, W1p.valueL_apply, W1p.valueL_apply]
      rw [hval]
      filter_upwards [hw₁_ae, hw₂_ae,
        Lp.coeFn_add (θ₁ • W1p.value w₁) (θ₂ • W1p.value w₂),
        Lp.coeFn_smul θ₁ (W1p.value w₁), Lp.coeFn_smul θ₂ (W1p.value w₂)]
        with z hz1 hz2 hadd hsm1 hsm2
      rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        hz1, hz2]; rfl
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |θ₁ * g₁ x t + θ₂ * g₂ x t| ≤ |θ₁ * g₁ x t| + |θ₂ * g₂ x t| := abs_add_le _ _
      _ = θ₁ * |g₁ x t| + θ₂ * |g₂ x t| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hθ₁, abs_of_nonneg hθ₂]
      _ ≤ θ₁ * (a₁ + a₂ * |t| ^ (q - 1)) + θ₂ * (a₁ + a₂ * |t| ^ (q - 1)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hgr₁ x hx t) hθ₁)
            (mul_le_mul_of_nonneg_left (hgr₂ x hx t) hθ₂)
      _ = a₁ + a₂ * |t| ^ (q - 1) := by linear_combination (a₁ + a₂ * |t| ^ (q - 1)) * hθ
  · obtain ⟨δ₁, hδ₁', h1⟩ := hsm₁ ε hε
    obtain ⟨δ₂, hδ₂', h2⟩ := hsm₂ ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁' hδ₂', fun x hx t ht0 ht ↦ ?_⟩
    have h1' := h1 x hx t ht0 (ht.trans_le (min_le_left _ _))
    have h2' := h2 x hx t ht0 (ht.trans_le (min_le_right _ _))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [add_div, mul_div_assoc, mul_div_assoc]
    have hstrict : θ₁ * |g₁ x t / t| + θ₂ * |g₂ x t / t| < θ₁ * ε + θ₂ * ε := by
      rcases eq_or_lt_of_le hθ₁ with rfl | hθ₁_pos
      · simp only [zero_mul, zero_add] at hθ ⊢; subst hθ; simpa using h2'
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1' hθ₁_pos)
          (mul_le_mul_of_nonneg_left h2'.le hθ₂)
    calc |θ₁ * (g₁ x t / t) + θ₂ * (g₂ x t / t)|
        ≤ |θ₁ * (g₁ x t / t)| + |θ₂ * (g₂ x t / t)| := abs_add_le _ _
      _ = θ₁ * |g₁ x t / t| + θ₂ * |g₂ x t / t| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hθ₁, abs_of_nonneg hθ₂]
      _ < θ₁ * ε + θ₂ * ε := hstrict
      _ = ε := by linear_combination ε * hθ
  · refine ⟨(hδ₁ ε hε).1, fun x hx t ht0 ht ↦ ?_⟩
    have h1' := (hδ₁ ε hε).2 x hx t ht0 ht
    have h2' := (hδ₂ ε hε).2 x hx t ht0 ht
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [add_div, mul_div_assoc, mul_div_assoc]
    calc |θ₁ * (g₁ x t / t) + θ₂ * (g₂ x t / t)|
        ≤ |θ₁ * (g₁ x t / t)| + |θ₂ * (g₂ x t / t)| := abs_add_le _ _
      _ = θ₁ * |g₁ x t / t| + θ₂ * |g₂ x t / t| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hθ₁, abs_of_nonneg hθ₂]
      _ ≤ θ₁ * ε + θ₂ * ε :=
          add_le_add (mul_le_mul_of_nonneg_left h1' hθ₁) (mul_le_mul_of_nonneg_left h2' hθ₂)
      _ = ε := by linear_combination ε * hθ
  · have hi₁ : IntervalIntegrable (fun τ ↦ g₁ x τ) volume 0 t :=
      (hcont₁.comp_continuous (continuous_const.prodMk continuous_id)
        fun τ ↦ ⟨hx, mem_univ τ⟩).intervalIntegrable 0 t
    have hi₂ : IntervalIntegrable (fun τ ↦ g₂ x τ) volume 0 t :=
      (hcont₂.comp_continuous (continuous_const.prodMk continuous_id)
        fun τ ↦ ⟨hx, mem_univ τ⟩).intervalIntegrable 0 t
    have hG_lin : antiderivG (θ₁ • g₁ + θ₂ • g₂) x t =
        θ₁ * antiderivG g₁ x t + θ₂ * antiderivG g₂ x t := by
      simp only [antiderivG_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [intervalIntegral.integral_add (hi₁.const_mul θ₁) (hi₂.const_mul θ₂),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hG_lin]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · calc c₀ = θ₁ * c₀ + θ₂ * c₀ := by linear_combination -c₀ * hθ
        _ ≤ θ₁ * (μ * antiderivG g₁ x t) + θ₂ * (μ * antiderivG g₂ x t) :=
            add_le_add (mul_le_mul_of_nonneg_left (har₁ x hx t ht).1 hθ₁)
              (mul_le_mul_of_nonneg_left (har₂ x hx t ht).1 hθ₂)
        _ = μ * (θ₁ * antiderivG g₁ x t + θ₂ * antiderivG g₂ x t) := by ring
    · calc μ * (θ₁ * antiderivG g₁ x t + θ₂ * antiderivG g₂ x t)
          = θ₁ * (μ * antiderivG g₁ x t) + θ₂ * (μ * antiderivG g₂ x t) := by ring
        _ ≤ θ₁ * (t * g₁ x t) + θ₂ * (t * g₂ x t) :=
            add_le_add (mul_le_mul_of_nonneg_left (har₁ x hx t ht).2 hθ₁)
              (mul_le_mul_of_nonneg_left (har₂ x hx t ht).2 hθ₂)
        _ = t * (θ₁ * g₁ x t + θ₂ * g₂ x t) := by ring

/-- **Lemma 3.1 (Convexity)**: the repaired nonlocal admissible control set `Z_{ad}` is convex. -/
theorem isAdmissibleControlRepaired_convex {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {s a₁ a₂ μ r q ω₀ c₀ : ℝ} {δ C : ℝ → ℝ} :
    Convex ℝ {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ |
      IsAdmissibleControlRepaired Ω s a₁ a₂ μ r q ω₀ c₀ δ C g} := by
  intro g₁ hg₁ g₂ hg₂ θ₁ θ₂ hθ₁ hθ₂ hθ
  rcases hg₁ with ⟨hqs, hω, hc₀, hc₁, hδ₁, har₁⟩
  rcases hg₂ with ⟨_, _, _, hc₂, hδ₂, har₂⟩
  obtain ⟨hc, hδ, har⟩ := isControlCore_convex_ar hc₁ hc₂ hδ₁ hδ₂ har₁ har₂ hθ₁ hθ₂ hθ
  exact ⟨hqs, hω, hc₀, hc, hδ, har⟩

/-- **Lemma 3.2 (Convexity)**: the repaired local admissible control set `Z^{loc}_{ad}` is
convex. -/
theorem isLocalAdmissibleControlRepaired_convex {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {a₁ a₂ μ r q ω₀ c₀ : ℝ} {δ C : ℝ → ℝ} :
    Convex ℝ {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ |
      IsLocalAdmissibleControlRepaired Ω a₁ a₂ μ r q ω₀ c₀ δ C g} := by
  intro g₁ hg₁ g₂ hg₂ θ₁ θ₂ hθ₁ hθ₂ hθ
  rcases hg₁ with ⟨hql, hω, hc₀, hc₁, hδ₁, har₁⟩
  rcases hg₂ with ⟨_, _, _, hc₂, hδ₂, har₂⟩
  obtain ⟨hc, hδ, har⟩ := isControlCore_convex_ar hc₁ hc₂ hδ₁ hδ₂ har₁ har₂ hθ₁ hθ₂ hθ
  exact ⟨hql, hω, hc₀, hc, hδ, har⟩

private lemma isControlCore_closed_uniform_ar (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {a₁ a₂ μ r q ω₀ c₀ : ℝ} {δ C : ℝ → ℝ}
    {gseq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hc_seq : ∀ k, IsControlCore Ω a₁ a₂ μ r q C (gseq k))
    (hδ_seq : ∀ k, ∀ ε : ℝ, 0 < ε → 0 < δ ε ∧
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, t ≠ 0 → |t| < δ ε → |gseq k x t / t| ≤ ε)
    (har_seq : ∀ k, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, ω₀ ≤ |t| →
      c₀ ≤ μ * antiderivG (gseq k) x t ∧ μ * antiderivG (gseq k) x t ≤ t * gseq k x t)
    (hunif : ∀ M > 0, TendstoUniformlyOn
      (fun k (p : EuclideanSpace ℝ (Fin n) × ℝ) ↦ gseq k p.1 p.2)
      (fun p ↦ g p.1 p.2) atTop ((Ω : Set _) ×ˢ Set.Ioo (-M) M)) :
    IsControlCore Ω a₁ a₂ μ r q C g ∧
      (∀ ε : ℝ, 0 < ε → 0 < δ ε ∧
        ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, t ≠ 0 → |t| < δ ε → |g x t / t| ≤ ε) ∧
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, ω₀ ≤ |t| →
        c₀ ≤ μ * antiderivG g x t ∧ μ * antiderivG g x t ≤ t * g x t := by
  obtain ⟨ha₁, ha₂, hμ, hr, hq, hC_pos, _, _, _, _⟩ := hc_seq 0
  have hpoint : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ,
      Tendsto (fun k ↦ gseq k x t) atTop (𝓝 (g x t)) := fun x hx t ↦
    (hunif (|t| + 1) (by positivity)).tendsto_at
      (Set.mk_mem_prod hx
        (Set.mem_Ioo.mpr ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩))
  have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g p.1 p.2)
      ((Ω : Set _) ×ˢ univ) := by
    intro p hp
    let M := |p.2| + 1
    have hc_on : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ g q.1 q.2)
        ((Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Set.Ioo (-M) M) :=
      (hunif M (by positivity)).continuousOn (Filter.Frequently.of_forall fun k ↦
        (hc_seq k).2.2.2.2.2.2.1.mono
          (Set.prod_mono_right (s := (Ω : Set (EuclideanSpace ℝ (Fin n))))
            (t₁ := Set.Ioo (-M) M) (t₂ := univ) fun _ _ ↦ mem_univ _))
    exact (hc_on.continuousAt ((Ω.isOpen.prod isOpen_Ioo).mem_nhds ⟨hp.1, Set.mem_Ioo.mpr
      ⟨by linarith [neg_abs_le p.2], by linarith [le_abs_self p.2]⟩⟩)).continuousWithinAt
  have hδ_lim : ∀ ε : ℝ, 0 < ε → 0 < δ ε ∧
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ,
        t ≠ 0 → |t| < δ ε → |g x t / t| ≤ ε := fun ε hε ↦
    ⟨(hδ_seq 0 ε hε).1, fun x hx t ht0 ht ↦ le_of_tendsto (((hpoint x hx t).div_const t).norm)
      (Filter.Eventually.of_forall fun k ↦ (hδ_seq k ε hε).2 x hx t ht0 ht)⟩
  refine ⟨⟨ha₁, ha₂, hμ, hr, hq, hC_pos, hcont, ?_, fun x hx t ↦ ?_, fun ε hε ↦ ?_⟩,
    hδ_lim, fun x hx t ht ↦ ?_⟩
  · intro hr1 M hM
    have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr hr1⟩
    choose wseq hw_norm hw_val using fun k ↦ (hc_seq k).2.2.2.2.2.2.2.1 hr1 M hM
    exact (MeasureTheory.exists_w1p_cylinder_of_tendstoUniformlyOn hn hΩ hM hr hw_norm
      (fun k ↦ (hc_seq k).2.2.2.2.2.2.1.mono (Set.prod_mono_right fun _ _ ↦ mem_univ _))
      hw_val (hunif M hM)).2
  · exact le_of_tendsto ((hpoint x hx t).norm)
      (Filter.Eventually.of_forall fun k ↦ (hc_seq k).2.2.2.2.2.2.2.2.1 x hx t)
  · refine ⟨δ (ε / 2), (hδ_lim (ε / 2) (half_pos hε)).1, fun x hx t ht0 ht ↦ ?_⟩
    exact ((hδ_lim (ε / 2) (half_pos hε)).2 x hx t ht0 ht).trans_lt (half_lt_self hε)
  · have hG_lim : Tendsto (fun k ↦ antiderivG (gseq k) x t) atTop (𝓝 (antiderivG g x t)) := by
      let M := |t| + 1
      rw [Metric.tendsto_atTop]; intro ε hε
      let δ₀ := ε / (|t| + 1)
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp (hunif M (by positivity)) δ₀ (by positivity))
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [antiderivG_def, antiderivG_def, Real.dist_eq, ← intervalIntegral.integral_sub]
      · have hbound : ∀ τ ∈ uIcc (0 : ℝ) t, ‖gseq k x τ - g x τ‖ ≤ δ₀ := by
          intro τ hτ
          have hτ_le : |τ| ≤ |t| := by
            rcases le_total 0 t with ht0 | ht0
            · rw [uIcc_of_le ht0] at hτ
              rw [abs_of_nonneg hτ.1, abs_of_nonneg ht0]; exact hτ.2
            · rw [uIcc_of_ge ht0] at hτ
              rw [abs_of_nonpos hτ.2, abs_of_nonpos ht0]; linarith [hτ.1]
          rw [Real.norm_eq_abs, abs_sub_comm]
          exact (hN k hk (x, τ) ⟨hx, Set.mem_Ioo.mpr
            ⟨by linarith [neg_abs_le τ], by linarith [le_abs_self τ]⟩⟩).le
        calc ‖∫ τ in (0 : ℝ)..t, (gseq k x τ - g x τ)‖
            ≤ δ₀ * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const
              fun τ hτ ↦ hbound τ (Set.uIoc_subset_uIcc hτ)
          _ = ε * (|t| / (|t| + 1)) := by simp [δ₀]; ring
          _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hε
          _ = ε := mul_one ε
      · exact ((hc_seq k).2.2.2.2.2.2.1.comp_continuous (continuous_const.prodMk continuous_id)
          fun τ ↦ ⟨hx, mem_univ τ⟩).intervalIntegrable 0 t
      · exact (hcont.comp_continuous (continuous_const.prodMk continuous_id)
          fun τ ↦ ⟨hx, mem_univ τ⟩).intervalIntegrable 0 t
    refine ⟨ge_of_tendsto' (hG_lim.const_mul μ) fun k ↦ (har_seq k x hx t ht).1,
      sub_nonpos.mp (le_of_tendsto' ((hG_lim.const_mul μ).sub ((hpoint x hx t).const_mul t))
        fun k ↦ sub_nonpos.mpr (har_seq k x hx t ht).2)⟩

/-- **Lemma 3.1 (Locally uniform closedness)**: `IsAdmissibleControlRepaired` is closed under
uniform convergence on `Ω × (-M, M)` for all `M > 0`. -/
theorem isAdmissibleControlRepaired_closed_uniform (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {s a₁ a₂ μ r q ω₀ c₀ : ℝ} {δ C : ℝ → ℝ}
    {gseq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hgseq : ∀ k, IsAdmissibleControlRepaired Ω s a₁ a₂ μ r q ω₀ c₀ δ C (gseq k))
    (hunif : ∀ M > 0, TendstoUniformlyOn
      (fun k (p : EuclideanSpace ℝ (Fin n) × ℝ) ↦ gseq k p.1 p.2)
      (fun p ↦ g p.1 p.2) atTop ((Ω : Set _) ×ˢ Set.Ioo (-M) M)) :
    IsAdmissibleControlRepaired Ω s a₁ a₂ μ r q ω₀ c₀ δ C g := by
  obtain ⟨hqs, hω, hc₀, _, _, _⟩ := hgseq 0
  obtain ⟨hc, hδ, har⟩ := isControlCore_closed_uniform_ar hn hΩ (fun k ↦ (hgseq k).2.2.2.1)
    (fun k ↦ (hgseq k).2.2.2.2.1) (fun k ↦ (hgseq k).2.2.2.2.2) hunif
  exact ⟨hqs, hω, hc₀, hc, hδ, har⟩

/-- **Lemma 3.2 (Locally uniform closedness)**: `IsLocalAdmissibleControlRepaired` is closed
under uniform convergence on `Ω × (-M, M)` for all `M > 0`. -/
theorem isLocalAdmissibleControlRepaired_closed_uniform (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {a₁ a₂ μ r q ω₀ c₀ : ℝ} {δ C : ℝ → ℝ}
    {gseq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hgseq : ∀ k, IsLocalAdmissibleControlRepaired Ω a₁ a₂ μ r q ω₀ c₀ δ C (gseq k))
    (hunif : ∀ M > 0, TendstoUniformlyOn
      (fun k (p : EuclideanSpace ℝ (Fin n) × ℝ) ↦ gseq k p.1 p.2)
      (fun p ↦ g p.1 p.2) atTop ((Ω : Set _) ×ˢ Set.Ioo (-M) M)) :
    IsLocalAdmissibleControlRepaired Ω a₁ a₂ μ r q ω₀ c₀ δ C g := by
  obtain ⟨hql, hω, hc₀, _, _, _⟩ := hgseq 0
  obtain ⟨hc, hδ, har⟩ := isControlCore_closed_uniform_ar hn hΩ (fun k ↦ (hgseq k).2.2.2.1)
    (fun k ↦ (hgseq k).2.2.2.2.1) (fun k ↦ (hgseq k).2.2.2.2.2) hunif
  exact ⟨hql, hω, hc₀, hc, hδ, har⟩

private lemma isControlCore_tendstoUniformlyOn_of_weak (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {a₁ a₂ μ r q : ℝ} {C : ℝ → ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    {gseq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hc_seq : ∀ k, IsControlCore Ω a₁ a₂ μ r q C (gseq k))
    (hg_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g p.1 p.2)
      ((Ω : Set _) ×ˢ univ))
    {wseq : ∀ M > 0, ℕ → W1p volume (MeasureTheory.cylinderOpen Ω M) (ENNReal.ofReal r)}
    {wlim : ∀ M > 0, W1p volume (MeasureTheory.cylinderOpen Ω M) (ENNReal.ofReal r)}
    (hw_weak : ∀ M (hM : 0 < M), Tendsto
      (fun k ↦ toWeakSpace ℝ (W1p volume (MeasureTheory.cylinderOpen Ω M) (ENNReal.ofReal r))
        (wseq M hM k))
      atTop (𝓝 (toWeakSpace ℝ _ (wlim M hM))))
    (hwseq_val : ∀ M (hM : 0 < M) k,
      W1p.value (wseq M hM k) =ᵐ[volume.restrict (MeasureTheory.cylinderOpen Ω M : Set _)]
        fun z ↦ gseq k z.fst z.snd)
    (hwlim_val : ∀ M (hM : 0 < M),
      W1p.value (wlim M hM) =ᵐ[volume.restrict (MeasureTheory.cylinderOpen Ω M : Set _)]
        fun z ↦ g z.fst z.snd)
    {M : ℝ} (hM : 0 < M) :
    TendstoUniformlyOn (fun k (p : EuclideanSpace ℝ (Fin n) × ℝ) ↦ gseq k p.1 p.2)
      (fun p ↦ g p.1 p.2) atTop ((Ω : Set _) ×ˢ Set.Ioo (-M) M) :=
  MeasureTheory.tendstoUniformlyOn_of_weak_w1p_cylinder hn hΩ hM
    (hc_seq 0).2.2.2.1 (hw_weak M hM)
    (fun k ↦ (hc_seq k).2.2.2.2.2.2.1.mono (Set.prod_mono_right fun _ _ ↦ mem_univ _))
    (hg_cont.mono (Set.prod_mono_right fun _ _ ↦ mem_univ _))
    (hwseq_val M hM) (hwlim_val M hM)

/-- **Lemma 3.1 (Weak `W^{1,r}` closedness)**: `IsAdmissibleControlRepaired` is weakly closed in
`W^{1,r}(Ω × (-M, M))` via Morrey's compact embedding (`P2`). -/
theorem isAdmissibleControlRepaired_closed_weak (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {s a₁ a₂ μ r q ω₀ c₀ : ℝ} {δ C : ℝ → ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    {gseq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hgseq : ∀ k, IsAdmissibleControlRepaired Ω s a₁ a₂ μ r q ω₀ c₀ δ C (gseq k))
    (hg_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g p.1 p.2)
      ((Ω : Set _) ×ˢ univ))
    (wseq : ∀ M > 0, ℕ → W1p volume (MeasureTheory.cylinderOpen Ω M) (ENNReal.ofReal r))
    (wlim : ∀ M > 0, W1p volume (MeasureTheory.cylinderOpen Ω M) (ENNReal.ofReal r))
    (hw_weak : ∀ M (hM : 0 < M), Tendsto
      (fun k ↦ toWeakSpace ℝ (W1p volume (MeasureTheory.cylinderOpen Ω M) (ENNReal.ofReal r))
        (wseq M hM k))
      atTop (𝓝 (toWeakSpace ℝ _ (wlim M hM))))
    (hwseq_val : ∀ M (hM : 0 < M) k,
      W1p.value (wseq M hM k) =ᵐ[volume.restrict (MeasureTheory.cylinderOpen Ω M : Set _)]
        fun z ↦ gseq k z.fst z.snd)
    (hwlim_val : ∀ M (hM : 0 < M),
      W1p.value (wlim M hM) =ᵐ[volume.restrict (MeasureTheory.cylinderOpen Ω M : Set _)]
        fun z ↦ g z.fst z.snd) :
    IsAdmissibleControlRepaired Ω s a₁ a₂ μ r q ω₀ c₀ δ C g :=
  isAdmissibleControlRepaired_closed_uniform hn hΩ hgseq
    (fun _ hM ↦ isControlCore_tendstoUniformlyOn_of_weak hn hΩ
      (fun k ↦ (hgseq k).2.2.2.1) hg_cont hw_weak hwseq_val hwlim_val hM)

/-- **Lemma 3.2 (Weak `W^{1,r}` closedness)**: `IsLocalAdmissibleControlRepaired` is weakly
closed in `W^{1,r}(Ω × (-M, M))` via Morrey's compact embedding (`P2`). -/
theorem isLocalAdmissibleControlRepaired_closed_weak (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {a₁ a₂ μ r q ω₀ c₀ : ℝ} {δ C : ℝ → ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    {gseq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hgseq : ∀ k, IsLocalAdmissibleControlRepaired Ω a₁ a₂ μ r q ω₀ c₀ δ C (gseq k))
    (hg_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g p.1 p.2)
      ((Ω : Set _) ×ˢ univ))
    (wseq : ∀ M > 0, ℕ → W1p volume (MeasureTheory.cylinderOpen Ω M) (ENNReal.ofReal r))
    (wlim : ∀ M > 0, W1p volume (MeasureTheory.cylinderOpen Ω M) (ENNReal.ofReal r))
    (hw_weak : ∀ M (hM : 0 < M), Tendsto
      (fun k ↦ toWeakSpace ℝ (W1p volume (MeasureTheory.cylinderOpen Ω M) (ENNReal.ofReal r))
        (wseq M hM k))
      atTop (𝓝 (toWeakSpace ℝ _ (wlim M hM))))
    (hwseq_val : ∀ M (hM : 0 < M) k,
      W1p.value (wseq M hM k) =ᵐ[volume.restrict (MeasureTheory.cylinderOpen Ω M : Set _)]
        fun z ↦ gseq k z.fst z.snd)
    (hwlim_val : ∀ M (hM : 0 < M),
      W1p.value (wlim M hM) =ᵐ[volume.restrict (MeasureTheory.cylinderOpen Ω M : Set _)]
        fun z ↦ g z.fst z.snd) :
    IsLocalAdmissibleControlRepaired Ω a₁ a₂ μ r q ω₀ c₀ δ C g :=
  isLocalAdmissibleControlRepaired_closed_uniform hn hΩ hgseq
    (fun _ hM ↦ isControlCore_tendstoUniformlyOn_of_weak hn hΩ
      (fun k ↦ (hgseq k).2.2.2.1) hg_cont hw_weak hwseq_val hwlim_val hM)

end ControlSetProperties

/-! ### 4. Sequential Closedness of Admissible State–Control Pairs (Lemmas 3.3–3.4) -/

section AdmissiblePairClosedness

variable {n : ℕ}

private lemma tendsto_nemytskii_paired_of_weak {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {a₁ a₂ μ r q : ℝ} {C : ℝ → ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (ι : V →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hι : IsCompactOperator ι)
    {g_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hc_k : ∀ k, IsControlCore Ω a₁ a₂ μ r q C (g_k k))
    (hc : IsControlCore Ω a₁ a₂ μ r q C g)
    (hunif : ∀ M > 0, TendstoUniformlyOn
      (fun k (p : EuclideanSpace ℝ (Fin n) × ℝ) ↦ g_k k p.1 p.2)
      (fun p ↦ g p.1 p.2) atTop ((Ω : Set _) ×ˢ Set.Ioo (-M) M))
    {u_k : ℕ → V} {u : V}
    (hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ V (u_k k)) atTop (𝓝 (toWeakSpace ℝ V u)))
    {val_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {val_u val_v : EuclideanSpace ℝ (Fin n) → ℝ}
    (v : V)
    (hval_k : ∀ k, (ι (u_k k) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      val_k k)
    (hval_u : (ι u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] val_u)
    (hval_v : (ι v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] val_v) :
    Tendsto (fun k ↦ ∫ x in (Ω : Set _), g_k k x (val_k k x) * val_v x)
      atTop (𝓝 (∫ x in (Ω : Set _), g x (val_u x) * val_v x)) := by
  classical
  have hnem := (MeasureTheory.PDE.tendsto_nemytskii_of_weak_of_tendstoUniformlyOn
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top ι hι
    (fun k ↦ isCaratheodoryNemytskii_extendZero (hc_k k))
    (isCaratheodoryNemytskii_extendZero hc)
    (fun M hM ↦ Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      (Metric.tendstoUniformlyOn_iff.mp (hunif M hM) ε hε).mono fun k hk p hp ↦ by
        simp only [hp.1, ↓reduceIte]; exact hk p hp)
    hu_weak).1 v
  have hlim_eq : (∫ x in (Ω : Set _),
      (if x ∈ (Ω : Set _) then g x ((ι u) x) else 0) * (ι v) x) =
      ∫ x in (Ω : Set _), g x (val_u x) * val_v x := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hval_u, hval_v] with x hx hxu hxv
    simp only [hx, ↓reduceIte]; rw [hxu, hxv]
  rw [hlim_eq] at hnem
  refine hnem.congr' (Filter.Eventually.of_forall fun k ↦ integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hval_k k, hval_v] with x hx hxu hxv
  simp only [hx, ↓reduceIte]; rw [hxu, hxv]

/-- **Lemma 3.3**: if `g_k ∈ Z_{ad}` converges uniformly on `Ω × (-M, M)` for all `M > 0` to `g`,
`(u_k, g_k) ∈ \mathcal{A}`, and `u_k ⇀ u` weakly in `\widetilde{X}(ℝ^n)`, then
`(u, g) ∈ \mathcal{A}`. -/
theorem nonlocalAdmissiblePairs_closed_of_tendstoUniformlyOn_of_weak
    (hn : 2 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {K : EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsAdmissibleKernel n s K)
    [Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    {a₁ a₂ μ r q ω₀ c₀ : ℝ} {δ C : ℝ → ℝ}
    {g_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {u_k : ℕ → XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K}
    {u : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K}
    (hpair_k : ∀ k, (u_k k, g_k k) ∈ NonlocalAdmissiblePairs Ω K s a₁ a₂ μ r q ω₀ c₀ δ C)
    (hunif : ∀ M > 0, TendstoUniformlyOn
      (fun k (p : EuclideanSpace ℝ (Fin n) × ℝ) ↦ g_k k p.1 p.2)
      (fun p ↦ g p.1 p.2) atTop ((Ω : Set _) ×ˢ Set.Ioo (-M) M))
    (hu_weak : Tendsto
      (fun k ↦ toWeakSpace ℝ (XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K) (u_k k))
      atTop (𝓝 (toWeakSpace ℝ _ u))) :
    (u, g) ∈ NonlocalAdmissiblePairs Ω K s a₁ a₂ μ r q ω₀ c₀ δ C := by
  have hg_rep : IsAdmissibleControlRepaired Ω s a₁ a₂ μ r q ω₀ c₀ δ C g :=
    isAdmissibleControlRepaired_closed_uniform (by omega) hΩ (fun k ↦ (hpair_k k).1) hunif
  refine ⟨hg_rep, fun v ↦ ?_⟩
  have hq2 : 2 < q := hg_rep.2.2.2.1.2.2.2.2.1
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  let hq_mem : q ∈ Set.Ico 1 (sobolevCritFrac n s) := ⟨by linarith, hg_rep.1⟩
  have hnem_eq := tendsto_nemytskii_paired_of_weak hΩ
    (xZeroToLpCLM hn hs0 hs1 hΩ hK hq_mem)
    (isCompactOperator_xZeroToLpCLM hn hs0 hs1 hΩ hK hq_mem)
    (fun k ↦ (hpair_k k).1.2.2.2.1) hg_rep.2.2.2.1 hunif hu_weak v
    (fun k ↦ xZeroToLpCLM_apply_ae hn hs0 hs1 hΩ hK hq_mem (u_k k))
    (xZeroToLpCLM_apply_ae hn hs0 hs1 hΩ hK hq_mem u)
    (xZeroToLpCLM_apply_ae hn hs0 hs1 hΩ hK hq_mem v)
  have hinner_lim : Tendsto (fun k ↦ inner ℝ (u_k k) v) atTop (𝓝 (inner ℝ u v)) := by
    have h1 := ((WeakBilin.eval_continuous
      (topDualPairing ℝ (XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K)).flip
      (innerSL ℝ v)).tendsto
      (toWeakSpace ℝ (XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K) u)).comp hu_weak
    change Tendsto (fun k ↦ inner ℝ v (u_k k)) atTop (𝓝 (inner ℝ v u)) at h1
    simpa only [real_inner_comm v] using h1
  have hk_eq : ∀ k, inner ℝ (u_k k) v -
      ∫ x in (Ω : Set _), g_k k x ((u_k k).val x) * v.val x = 0 := fun k ↦ by
    simpa [nonlocalEnergyFrechet_def] using (hpair_k k).2 v
  rw [nonlocalEnergyFrechet_def]
  exact (tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hk_eq k).symm)
    (hinner_lim.sub hnem_eq)).symm

/-- **Repaired Lemma 3.4**: if `g_k ∈ Z^{loc}_{ad}` converges uniformly on `Ω × (-M, M)` for all
`M > 0` to `g`, `(u_k, g_k) ∈ \mathcal{A}^{loc}`, and `u_k ⇀ u` weakly in `H_0^1(Ω)`, then
`(u, g) ∈ \mathcal{A}^{loc}`. -/
theorem localAdmissiblePairs_closed_of_tendstoUniformlyOn_of_weak
    (hn : 2 < n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {a₁ a₂ μ r q ω₀ c₀ : ℝ} {δ C : ℝ → ℝ}
    {g_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {u_k : ℕ → H1ZeroSpace Ω} {u : H1ZeroSpace Ω}
    (hpair_k : ∀ k, (u_k k, g_k k) ∈ LocalAdmissiblePairs Ω a₁ a₂ μ r q ω₀ c₀ δ C)
    (hunif : ∀ M > 0, TendstoUniformlyOn
      (fun k (p : EuclideanSpace ℝ (Fin n) × ℝ) ↦ g_k k p.1 p.2)
      (fun p ↦ g p.1 p.2) atTop ((Ω : Set _) ×ˢ Set.Ioo (-M) M))
    (hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ (H1ZeroSpace Ω) (u_k k))
      atTop (𝓝 (toWeakSpace ℝ _ u))) :
    (u, g) ∈ LocalAdmissiblePairs Ω a₁ a₂ μ r q ω₀ c₀ δ C := by
  have hg_rep : IsLocalAdmissibleControlRepaired Ω a₁ a₂ μ r q ω₀ c₀ δ C g :=
    isLocalAdmissibleControlRepaired_closed_uniform (by omega) hΩ (fun k ↦ (hpair_k k).1) hunif
  refine ⟨hg_rep, fun v ↦ ?_⟩
  have hq2 : 2 < q := hg_rep.2.2.2.1.2.2.2.2.1
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  let hq_mem : q ∈ Set.Ico 1 (sobolevCritLoc n) := ⟨by linarith, hg_rep.1⟩
  have hnem_eq := tendsto_nemytskii_paired_of_weak hΩ
    (h1ZeroToLpCLM hn hΩ hq_mem) (isCompactOperator_h1ZeroToLpCLM hn hΩ hq_mem)
    (fun k ↦ (hpair_k k).1.2.2.2.1) hg_rep.2.2.2.1 hunif hu_weak v
    (fun k ↦ h1ZeroToLpCLM_apply_ae hn hΩ hq_mem (u_k k))
    (h1ZeroToLpCLM_apply_ae hn hΩ hq_mem u)
    (h1ZeroToLpCLM_apply_ae hn hΩ hq_mem v)
  let gradEval : H1ZeroSpace Ω →L[ℝ] ℝ :=
    (innerSL ℝ (W1p.gradient (v : H1Space Ω))).comp
      ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).comp
        (TauCeti.w1p0Submodule volume Ω 2).subtypeL)
  have hinner_lim : Tendsto
      (fun k ↦ inner ℝ (W1p.gradient (u_k k : H1Space Ω)) (W1p.gradient (v : H1Space Ω)))
      atTop (𝓝 (inner ℝ (W1p.gradient (u : H1Space Ω)) (W1p.gradient (v : H1Space Ω)))) := by
    have h1 := ((WeakBilin.eval_continuous (topDualPairing ℝ (H1ZeroSpace Ω)).flip gradEval).tendsto
      (toWeakSpace ℝ (H1ZeroSpace Ω) u)).comp hu_weak
    change Tendsto (fun k ↦ gradEval (u_k k)) atTop (𝓝 (gradEval u)) at h1
    simp only [gradEval, ContinuousLinearMap.comp_apply, innerSL_apply_apply, W1p.gradientL_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype] at h1
    simpa only [real_inner_comm (W1p.gradient (v : H1Space Ω))] using h1
  have hk_eq : ∀ k, inner ℝ (W1p.gradient (u_k k : H1Space Ω)) (W1p.gradient (v : H1Space Ω)) -
      ∫ x in (Ω : Set _), g_k k x (W1p.value (u_k k : H1Space Ω) x) *
        W1p.value (v : H1Space Ω) x = 0 := fun k ↦ by
    simpa [localEnergyFrechet_def] using (hpair_k k).2 v
  rw [localEnergyFrechet_def]
  exact (tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hk_eq k).symm)
    (hinner_lim.sub hnem_eq)).symm

end AdmissiblePairClosedness

end Papers.arxiv_2408_09586

end
