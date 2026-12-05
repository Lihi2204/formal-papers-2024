module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suliang Si, "Increasing stability in the
   n-dimensional inverse source problem with multi-frequencies", arXiv:2402.15976 (v1),
   https://arxiv.org/abs/2402.15976v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15976.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Entire Holomorphy and Exponential-Type Growth of Low-Frequency Energy

This module proves that for any compactly supported $L^2$ source $f$ in $B_R \subset \mathbb{R}^n$,
the complex low-frequency energy extension `analyticLowFreqIntegral f` is an entire holomorphic
function on $\mathbb{C}$ satisfying the exponential-type growth bound
$$\|I_1(s)\| \le C\,\|s\|^n e^{2 R |\mathrm{Im}\,s|}\,M^2,$$
where $C = \mathrm{fourierGeomConst}\;n\;R = |\mathbb{S}^{n-1}|\,|B_R| > 0$ depends only on $n$
and $R$.

## Main declarations

* `Papers.arxiv_2402_15976.fourierGeomConst`: explicit geometric constant
  $|\mathbb{S}^{n-1}|\,|B_R| > 0$ depending only on $n$ and $R$.
* `Papers.arxiv_2402_15976.differentiable_analyticLowFreqIntegral`: entire complex
  differentiability of `analyticLowFreqIntegral f` on $\mathbb{C}$.
* `Papers.arxiv_2402_15976.lowFreqIntegral_analytic_bound`: exponential-type growth bound on
  `analyticLowFreqIntegral f s` across all $s \in \mathbb{C}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.15976v1`):
* `\label{right}` entire analyticity (`main.tex:251-261`) —
  `differentiable_analyticLowFreqIntegral`.
* Lemma 3.1, `\label{I1}` and `\label{LI}` (`main.tex:263-293`) —
  `lowFreqIntegral_analytic_bound`.

## Formalization Notes

In `main.tex:267`, $|I_1(s)| \le C s^n e^{2R|s_2|} M^2$ writes $s^n$ for complex
$s = s_1 + i s_2 \in \mathbb{C}$ where $\|s\|^n$ is intended, and tacitly uses the standing
support condition $\mathrm{supp}(f) \subset B_R$ (`main.tex:122`).
See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_15976

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Real Topology

/-- Explicit geometric constant $|\mathbb{S}^{n-1}|\,|B_R|$ depending only on dimension $n$ and
radius $R$. -/
def fourierGeomConst (n : ℕ) (R : ℝ) : ℝ :=
  ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ) *
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 R)

theorem fourierGeomConst_def (n : ℕ) (R : ℝ) :
    fourierGeomConst n R =
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ) *
        (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 R) := by
  rfl

/-- Positivity of `fourierGeomConst n R` for $n \ge 1$ and $R > 0$. -/
theorem fourierGeomConst_pos {n : ℕ} [NeZero n] {R : ℝ} (hR : 0 < R) :
    0 < fourierGeomConst n R := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := by
    have hn : 0 < n := NeZero.pos n
    exact ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
      have := congrArg (fun v : E ↦ v ⟨0, hn⟩) h; simp at this⟩
  rw [fourierGeomConst_def, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hb1 : 0 < (volume : Measure E).real (Metric.ball 0 1) :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
      measure_ball_lt_top.ne
  have hbR : 0 < (volume : Measure E).real (Metric.ball 0 R) :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hR⟩).ne'
      measure_ball_lt_top.ne
  positivity

/-! ### Bounded-Support Cauchy–Schwarz and Entire Holomorphy of `analyticLowFreqIntegral` -/

private lemma integrable_of_tsupport_subset_ball {n : ℕ} {R : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hsupp : tsupport f ⊆ Metric.ball 0 R)
    (hf_lp : MemLp f 2 volume) :
    Integrable f volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have hcb : Metric.ball (0 : E) R ⊆ Metric.closedBall 0 R := Metric.ball_subset_closedBall
  have hfin_cb : volume (Metric.closedBall (0 : E) R) < ⊤ :=
    (isCompact_closedBall (0 : E) R).measure_lt_top
  have : Fact (volume (Metric.closedBall (0 : E) R) < ⊤) := ⟨hfin_cb⟩
  have hint_on : IntegrableOn f (Metric.closedBall 0 R) volume :=
    (hf_lp.restrict (Metric.closedBall 0 R)).integrable one_le_two
  have hind : (Metric.closedBall (0 : E) R).indicator f = f := by
    ext x
    by_cases hx : x ∈ Metric.closedBall (0 : E) R
    · exact Set.indicator_of_mem hx f
    · rw [Set.indicator_of_notMem hx]
      exact (image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hcb (hsupp hm))).symm
  rw [← hind, integrable_indicator_iff measurableSet_closedBall]
  exact hint_on

/-- Bounded-domain Cauchy–Schwarz inequality on the Euclidean ball $B_R \subset \mathbb{R}^n$. -/
theorem sq_setIntegral_ball_le {n : ℕ} {R : ℝ} (hR : 0 < R)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lp : MemLp g 2 (volume.restrict (Metric.ball 0 R))) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, g x) ^ 2 ≤
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 R)) *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, g x ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  let μb : Measure E := (volume : Measure E).restrict (Metric.ball 0 R)
  have hfin : volume (Metric.ball (0 : E) R) < ⊤ := measure_ball_lt_top
  have : Fact (volume (Metric.ball (0 : E) R) < ⊤) := ⟨hfin⟩
  have : IsFiniteMeasure μb := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  let V : ℝ := (volume : Measure E).real (Metric.ball 0 R)
  have hV_eq : μb.real Set.univ = V := by
    rw [Measure.real, Measure.restrict_apply_univ]; rfl
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hR⟩).ne'
      measure_ball_lt_top.ne
  have hg_int : Integrable g μb := hg_lp.integrable one_le_two
  have hg2_int : Integrable (fun x ↦ g x ^ 2) μb := hg_lp.integrable_sq
  let c : ℝ := V⁻¹ * ∫ x, g x ∂μb
  have hnonneg : 0 ≤ ∫ x, (g x - c) ^ 2 ∂μb := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∀ x : E, (g x - c) ^ 2 = (g x ^ 2 - 2 * c * g x) + c ^ 2 := fun _ ↦ by ring
  simp_rw [hexp] at hnonneg
  have hsub_int : Integrable (fun x ↦ g x ^ 2 - 2 * c * g x) μb :=
    hg2_int.sub (hg_int.const_mul (2 * c))
  rw [integral_add hsub_int (integrable_const _),
    integral_sub hg2_int (hg_int.const_mul (2 * c)), integral_const_mul,
    MeasureTheory.integral_const, hV_eq, smul_eq_mul] at hnonneg
  have hcalc : V * (-2 * c * (∫ x, g x ∂μb) + V * c ^ 2) = -(∫ x, g x ∂μb) ^ 2 := by
    dsimp only [c]
    field_simp [hV_pos.ne']
    ring
  change (∫ x, g x ∂μb) ^ 2 ≤ V * ∫ x, g x ^ 2 ∂μb
  nlinarith [hnonneg, hcalc]

private lemma laplaceFourierFactor_hasDerivAt {n : ℕ} {R : ℝ} (hR : 0 < R)
    {h : EuclideanSpace ℝ (Fin n) → ℂ}
    (hsupp : tsupport h ⊆ Metric.ball 0 R)
    (hh_int : Integrable h volume)
    (sgn : ℂ) (hsgn : ‖sgn‖ = 1)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (s₀ : ℂ) :
    HasDerivAt
      (fun s : ℂ ↦ ∫ x : EuclideanSpace ℝ (Fin n),
        h x * Complex.exp (sgn * s * (t : ℂ) * (⟪(θ : EuclideanSpace ℝ (Fin n)), x⟫_ℝ : ℂ)))
      (∫ x : EuclideanSpace ℝ (Fin n),
        h x * (sgn * (t : ℂ) * (⟪(θ : EuclideanSpace ℝ (Fin n)), x⟫_ℝ : ℂ)) *
          Complex.exp (sgn * s₀ * (t : ℂ) * (⟪(θ : EuclideanSpace ℝ (Fin n)), x⟫_ℝ : ℂ)))
      s₀ := by
  let E := EuclideanSpace ℝ (Fin n)
  let c : E → ℂ := fun x ↦ sgn * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)
  have hc_meas : Measurable c := by
    refine (measurable_const.mul (Complex.continuous_ofReal.measurable.comp ?_))
    exact (continuous_const.inner continuous_id).measurable
  have hc_bound : ∀ x ∈ Metric.ball (0 : E) R, ‖c x‖ ≤ R := by
    intro x hx
    dsimp only [c]
    rw [norm_mul, norm_mul, hsgn, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ht.1, Real.norm_eq_abs]
    have hinn : |⟪(θ : E), x⟫_ℝ| ≤ R := by
      calc
        |⟪(θ : E), x⟫_ℝ| ≤ ‖(θ : E)‖ * ‖x‖ := abs_real_inner_le_norm _ _
        _ = ‖x‖ := by rw [mem_sphere_zero_iff_norm.mp θ.2, one_mul]
        _ ≤ R := (mem_ball_zero_iff.mp hx).le
    nlinarith [ht.2, abs_nonneg ⟪(θ : E), x⟫_ℝ]
  let bound : E → ℝ := fun x ↦ R * Real.exp (R * (‖s₀‖ + 1)) * ‖h x‖
  have hbound_int : Integrable bound volume := hh_int.norm.const_mul _
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable
      (fun x : E ↦ h x * Complex.exp (sgn * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))) volume := by
    refine Eventually.of_forall fun s ↦ hh_int.aestronglyMeasurable.mul ?_
    have heq : (fun x : E ↦ Complex.exp (sgn * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))) =
        fun x ↦ Complex.exp (s * c x) := by ext x; dsimp [c]; ring_nf
    rw [heq]
    exact (Complex.continuous_exp.measurable.comp
      (measurable_const.mul hc_meas)).aestronglyMeasurable
  have hF_int : Integrable
      (fun x : E ↦ h x * Complex.exp (sgn * s₀ * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))) volume := by
    refine Integrable.mono' (hh_int.norm.const_mul (Real.exp (R * ‖s₀‖))) ?_ ?_
    · have heq : (fun x : E ↦ Complex.exp (sgn * s₀ * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))) =
          fun x ↦ Complex.exp (s₀ * c x) := by ext x; dsimp [c]; ring_nf
      refine hh_int.aestronglyMeasurable.mul ?_
      rw [heq]
      exact (Complex.continuous_exp.measurable.comp
        (measurable_const.mul hc_meas)).aestronglyMeasurable
    · refine ae_of_all _ fun x ↦ ?_
      by_cases hxb : x ∈ Metric.ball (0 : E) R
      · rw [norm_mul, Complex.norm_exp]
        have hre : (sgn * s₀ * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)).re ≤ R * ‖s₀‖ := by
          calc
            (sgn * s₀ * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)).re ≤
                ‖sgn * s₀ * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)‖ := Complex.re_le_norm _
            _ = ‖s₀‖ * ‖c x‖ := by
              have hr : sgn * s₀ * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ) = s₀ * c x := by
                dsimp [c]; ring
              rw [hr, norm_mul]
            _ ≤ R * ‖s₀‖ := by nlinarith [hc_bound x hxb, norm_nonneg s₀]
        nlinarith [Real.exp_le_exp.mpr hre, norm_nonneg (h x)]
      · have hh0 : h x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxb (hsupp hm)
        simp [hh0]
  have hF'_meas : AEStronglyMeasurable
      (fun x : E ↦ h x * c x *
        Complex.exp (sgn * s₀ * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))) volume := by
    have heq : (fun x : E ↦ h x * c x *
          Complex.exp (sgn * s₀ * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))) =
        fun x ↦ c x * (h x * Complex.exp (sgn * s₀ * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))) := by
      ext x; ring
    rw [heq]
    exact hc_meas.aestronglyMeasurable.mul hF_int.aestronglyMeasurable
  have h_bound : ∀ᵐ x : E ∂volume, ∀ s ∈ Metric.ball s₀ 1,
      ‖h x * c x * Complex.exp (sgn * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))‖ ≤ bound x := by
    refine ae_of_all _ fun x s hs ↦ ?_
    by_cases hxb : x ∈ Metric.ball (0 : E) R
    · rw [norm_mul, norm_mul, Complex.norm_exp]
      have hs_norm : ‖s‖ ≤ ‖s₀‖ + 1 := by
        have hd : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
        linarith [norm_sub_norm_le s s₀]
      have hre : (sgn * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)).re ≤ R * (‖s₀‖ + 1) := by
        calc
          (sgn * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)).re ≤
              ‖sgn * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)‖ := Complex.re_le_norm _
          _ = ‖s‖ * ‖c x‖ := by
            have hr : sgn * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ) = s * c x := by
              dsimp [c]; ring
            rw [hr, norm_mul]
          _ ≤ R * (‖s₀‖ + 1) := by nlinarith [hc_bound x hxb, norm_nonneg s, hR]
      have hexp_le : Real.exp (sgn * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)).re ≤
          Real.exp (R * (‖s₀‖ + 1)) := Real.exp_le_exp.mpr hre
      dsimp only [bound]
      have h1 : ‖c x‖ * Real.exp (sgn * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)).re ≤
          R * Real.exp (R * (‖s₀‖ + 1)) :=
        mul_le_mul (hc_bound x hxb) hexp_le (Real.exp_pos _).le hR.le
      nlinarith [norm_nonneg (h x), h1]
    · have hh0 : h x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxb (hsupp hm)
      dsimp only [bound]
      simp [hh0]
  have h_diff : ∀ᵐ x : E ∂volume, ∀ s ∈ Metric.ball s₀ 1,
      HasDerivAt
        (fun z : ℂ ↦ h x * Complex.exp (sgn * z * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)))
        (h x * c x * Complex.exp (sgn * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))) s := by
    refine ae_of_all _ fun x s _ ↦ ?_
    have hlin : HasDerivAt
        (fun z : ℂ ↦ sgn * z * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)) (c x) s := by
      have heq : (fun z : ℂ ↦ sgn * z * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)) =
          fun z ↦ z * c x := by ext z; dsimp [c]; ring
      rw [heq]
      simpa using (hasDerivAt_id s).mul_const (c x)
    have hexp := hlin.cexp
    have hmul := hexp.const_mul (h x)
    refine hmul.congr_deriv ?_
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s₀ zero_lt_one) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2

/-- Entire complex differentiability of `analyticLowFreqIntegral f` on $\mathbb{C}$ for every
$L^2$ source $f$ supported inside $B_R$ ($R > 0$). -/
theorem differentiable_analyticLowFreqIntegral {n : ℕ} {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hsupp : tsupport f ⊆ Metric.ball 0 R)
    (hf_lp : MemLp f 2 volume) :
    Differentiable ℂ (analyticLowFreqIntegral f) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hf_int : Integrable f volume := integrable_of_tsupport_subset_ball hsupp hf_lp
  let fc : E → ℂ := fun x ↦ starRingEnd ℂ (f x)
  have hfc_supp : tsupport fc ⊆ Metric.ball 0 R := by
    have hsup : Function.support fc = Function.support f := by ext x; simp [fc]
    simpa [tsupport, hsup] using hsupp
  have hfc_int : Integrable fc volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hf_int
  let Aminus : ℂ → ℝ → Metric.sphere (0 : E) 1 → ℂ := fun s t θ ↦
    ∫ x : E, f x * Complex.exp (-Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))
  let Aplus : ℂ → ℝ → Metric.sphere (0 : E) 1 → ℂ := fun s t θ ↦
    ∫ x : E, fc x * Complex.exp (Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))
  let Dminus : ℂ → ℝ → Metric.sphere (0 : E) 1 → ℂ := fun s t θ ↦
    ∫ x : E, f x * (-Complex.I * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)) *
      Complex.exp (-Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))
  let Dplus : ℂ → ℝ → Metric.sphere (0 : E) 1 → ℂ := fun s t θ ↦
    ∫ x : E, fc x * (Complex.I * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)) *
      Complex.exp (Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))
  -- Joint continuity of `Aminus`, `Aplus`, `Dminus`, `Dplus` on `ℂ × Icc 0 1 × sphere 0 1`
  -- follows from `continuous_parametric_integral_of_continuous` on compact balls around points,
  -- or directly for fixed `s` on `Icc 0 1 × sphere 0 1`.
  have hcont_param : ∀ (g : E → ℂ) (hg_supp : tsupport g ⊆ Metric.ball 0 R)
      (hg_int : Integrable g volume) (sgn : ℂ) (s : ℂ),
      Continuous (fun p : ℝ × Metric.sphere (0 : E) 1 ↦
        ∫ x : E, g x * Complex.exp (sgn * s * (p.1 : ℂ) * (⟪(p.2 : E), x⟫_ℝ : ℂ))) := by
    intro g hg_supp hg_int sgn s
    rw [continuous_iff_continuousAt]
    intro p₀
    let T₀ : ℝ := |p₀.1| + 1
    have hT₀_pos : 0 < T₀ := by dsimp [T₀]; positivity
    let bound_p : E → ℝ := fun x ↦ Real.exp (‖sgn‖ * ‖s‖ * T₀ * R) * ‖g x‖
    refine continuousAt_of_dominated
      (bound := bound_p) ?_ ?_ (hg_int.norm.const_mul _) ?_
    · refine Eventually.of_forall fun p ↦ hg_int.aestronglyMeasurable.mul ?_
      exact (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds p₀ zero_lt_one] with p hp
      refine ae_of_all _ fun x ↦ ?_
      by_cases hxb : x ∈ Metric.ball (0 : E) R
      · rw [norm_mul, Complex.norm_exp]
        have hp1 : |p.1| ≤ T₀ := by
          have hdist : dist p p₀ < 1 := Metric.mem_ball.mp hp
          rw [Prod.dist_eq] at hdist
          have hd : |p.1 - p₀.1| < 1 := by
            rw [← Real.dist_eq]
            exact (le_max_left _ _).trans_lt hdist
          dsimp [T₀]
          linarith [abs_sub_abs_le_abs_sub p.1 p₀.1]
        have hinn : |⟪(p.2 : E), x⟫_ℝ| ≤ R := by
          calc
            |⟪(p.2 : E), x⟫_ℝ| ≤ ‖(p.2 : E)‖ * ‖x‖ := abs_real_inner_le_norm _ _
            _ = ‖x‖ := by rw [mem_sphere_zero_iff_norm.mp p.2.2, one_mul]
            _ ≤ R := (mem_ball_zero_iff.mp hxb).le
        have hre : (sgn * s * (p.1 : ℂ) * (⟪(p.2 : E), x⟫_ℝ : ℂ)).re ≤
            ‖sgn‖ * ‖s‖ * T₀ * R := by
          calc
            (sgn * s * (p.1 : ℂ) * (⟪(p.2 : E), x⟫_ℝ : ℂ)).re ≤
                ‖sgn * s * (p.1 : ℂ) * (⟪(p.2 : E), x⟫_ℝ : ℂ)‖ := Complex.re_le_norm _
            _ = ‖sgn‖ * ‖s‖ * |p.1| * |⟪(p.2 : E), x⟫_ℝ| := by
              rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
            _ ≤ ‖sgn‖ * ‖s‖ * T₀ * R := by
              have h1 : |p.1| * |⟪(p.2 : E), x⟫_ℝ| ≤ T₀ * R :=
                mul_le_mul hp1 hinn (abs_nonneg _) hT₀_pos.le
              have hnn : 0 ≤ ‖sgn‖ * ‖s‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
              nlinarith
        dsimp only [bound_p]
        nlinarith [Real.exp_le_exp.mpr hre, norm_nonneg (g x)]
      · have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxb (hg_supp hm)
        dsimp only [bound_p]; simp [hg0]
    · refine ae_of_all _ fun x ↦ ?_
      refine Continuous.continuousAt ?_
      exact continuous_const.mul (Complex.continuous_exp.comp
        (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
          (Complex.continuous_ofReal.comp
            ((continuous_subtype_val.comp continuous_snd).inner continuous_const)))))
  -- Uniform norm bounds for `Aminus`, `Aplus`, `Dminus`, `Dplus` on `s ∈ ball s₀ 1`, `t ∈ [0, 1]`.
  let L1 : ℝ := ∫ x : E, ‖f x‖
  have hL1_nn : 0 ≤ L1 := integral_nonneg fun _ ↦ norm_nonneg _
  have hnorm_fc : ∀ x : E, ‖fc x‖ = ‖f x‖ := fun x ↦ Complex.norm_conj (f x)
  have hL1_fc : ∫ x : E, ‖fc x‖ = L1 := by simp_rw [hnorm_fc]; rfl
  have hA_bound : ∀ (s₀ s : ℂ), s ∈ Metric.ball s₀ 1 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ θ : Metric.sphere (0 : E) 1,
        ‖Aminus s t θ‖ ≤ Real.exp (R * (‖s₀‖ + 1)) * L1 ∧
        ‖Aplus s t θ‖ ≤ Real.exp (R * (‖s₀‖ + 1)) * L1 ∧
        ‖Dminus s t θ‖ ≤ R * Real.exp (R * (‖s₀‖ + 1)) * L1 ∧
        ‖Dplus s t θ‖ ≤ R * Real.exp (R * (‖s₀‖ + 1)) * L1 := by
    intro s₀ s hs t ht θ
    have hs_le : ‖s‖ ≤ ‖s₀‖ + 1 := by
      have hd : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
      linarith [norm_sub_norm_le s s₀]
    have hpt_exp : ∀ (sgn : ℂ), ‖sgn‖ = 1 → ∀ x ∈ Metric.ball (0 : E) R,
        ‖Complex.exp (sgn * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))‖ ≤
          Real.exp (R * (‖s₀‖ + 1)) := by
      intro sgn hsgn x hxb
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hinn : |⟪(θ : E), x⟫_ℝ| ≤ R := by
        calc
          |⟪(θ : E), x⟫_ℝ| ≤ ‖(θ : E)‖ * ‖x‖ := abs_real_inner_le_norm _ _
          _ = ‖x‖ := by rw [mem_sphere_zero_iff_norm.mp θ.2, one_mul]
          _ ≤ R := (mem_ball_zero_iff.mp hxb).le
      calc
        (sgn * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)).re ≤
            ‖sgn * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)‖ := Complex.re_le_norm _
        _ = ‖s‖ * t * |⟪(θ : E), x⟫_ℝ| := by
          rw [norm_mul, norm_mul, norm_mul, hsgn, one_mul, Complex.norm_real,
            Real.norm_of_nonneg ht.1, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ R * (‖s₀‖ + 1) := by
          have h1 : t * |⟪(θ : E), x⟫_ℝ| ≤ R := by nlinarith [ht.1, ht.2, abs_nonneg ⟪(θ : E), x⟫_ℝ]
          nlinarith [norm_nonneg s, h1, hs_le, hR]
    have hb_int : ∀ (g : E → ℂ) (hg_supp : tsupport g ⊆ Metric.ball 0 R)
        (hg_int : Integrable g volume) (sgn : ℂ) (hsgn : ‖sgn‖ = 1),
        ‖∫ x : E, g x * Complex.exp (sgn * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))‖ ≤
          Real.exp (R * (‖s₀‖ + 1)) * ∫ x : E, ‖g x‖ ∧
        ‖∫ x : E, g x * (sgn * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)) *
            Complex.exp (sgn * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))‖ ≤
          R * Real.exp (R * (‖s₀‖ + 1)) * ∫ x : E, ‖g x‖ := by
      intro g hg_supp hg_int sgn hsgn
      refine ⟨?_, ?_⟩
      · calc
          ‖∫ x : E, g x * Complex.exp (sgn * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))‖ ≤
              ∫ x : E, ‖g x * Complex.exp (sgn * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))‖ :=
            norm_integral_le_integral_norm _
          _ ≤ ∫ x : E, Real.exp (R * (‖s₀‖ + 1)) * ‖g x‖ := by
            refine integral_mono ?_ (hg_int.norm.const_mul _) fun x ↦ ?_
            · refine Integrable.mono' (hg_int.norm.const_mul (Real.exp (R * (‖s₀‖ + 1)))) ?_ ?_
              · exact (hg_int.aestronglyMeasurable.mul
                  (Complex.continuous_exp.comp
                    (continuous_const.mul (Complex.continuous_ofReal.comp
                      (continuous_const.inner continuous_id)))).aestronglyMeasurable).norm
              · refine ae_of_all _ fun y ↦ ?_
                rw [Real.norm_of_nonneg (norm_nonneg _)]
                by_cases hy : y ∈ Metric.ball (0 : E) R
                · rw [norm_mul]
                  nlinarith [hpt_exp sgn hsgn y hy, norm_nonneg (g y)]
                · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hg_supp hm)]
            · by_cases hx : x ∈ Metric.ball (0 : E) R
              · rw [norm_mul]
                nlinarith [hpt_exp sgn hsgn x hx, norm_nonneg (g x)]
              · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hg_supp hm)]
          _ = Real.exp (R * (‖s₀‖ + 1)) * ∫ x : E, ‖g x‖ := integral_const_mul _ _
      · calc
          ‖∫ x : E, g x * (sgn * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)) *
              Complex.exp (sgn * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))‖ ≤
              ∫ x : E, ‖g x * (sgn * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)) *
                Complex.exp (sgn * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))‖ :=
            norm_integral_le_integral_norm _
          _ ≤ ∫ x : E, (R * Real.exp (R * (‖s₀‖ + 1))) * ‖g x‖ := by
            have hpt_d : ∀ y : E,
                ‖g y * (sgn * (t : ℂ) * (⟪(θ : E), y⟫_ℝ : ℂ)) *
                  Complex.exp (sgn * s * (t : ℂ) * (⟪(θ : E), y⟫_ℝ : ℂ))‖ ≤
                  (R * Real.exp (R * (‖s₀‖ + 1))) * ‖g y‖ := by
              intro y
              by_cases hy : y ∈ Metric.ball (0 : E) R
              · rw [norm_mul, norm_mul, norm_mul, norm_mul, hsgn, one_mul,
                  Complex.norm_real, Real.norm_of_nonneg ht.1, Complex.norm_real, Real.norm_eq_abs]
                have hinn : |⟪(θ : E), y⟫_ℝ| ≤ R := by
                  calc
                    |⟪(θ : E), y⟫_ℝ| ≤ ‖(θ : E)‖ * ‖y‖ := abs_real_inner_le_norm _ _
                    _ = ‖y‖ := by rw [mem_sphere_zero_iff_norm.mp θ.2, one_mul]
                    _ ≤ R := (mem_ball_zero_iff.mp hy).le
                have htr : t * |⟪(θ : E), y⟫_ℝ| ≤ R := by
                  nlinarith [ht.1, ht.2, abs_nonneg ⟪(θ : E), y⟫_ℝ]
                have hprod : (t * |⟪(θ : E), y⟫_ℝ|) *
                    ‖Complex.exp (sgn * s * (t : ℂ) * (⟪(θ : E), y⟫_ℝ : ℂ))‖ ≤
                    R * Real.exp (R * (‖s₀‖ + 1)) :=
                  mul_le_mul htr (hpt_exp sgn hsgn y hy) (norm_nonneg _) hR.le
                nlinarith [norm_nonneg (g y), hprod]
              · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hg_supp hm)]
            refine integral_mono ?_ (hg_int.norm.const_mul _) hpt_d
            refine Integrable.mono' (hg_int.norm.const_mul (R * Real.exp (R * (‖s₀‖ + 1)))) ?_
              (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_d y)
            exact ((hg_int.aestronglyMeasurable.mul
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_const.inner continuous_id))).aestronglyMeasurable).mul
              (Complex.continuous_exp.comp
                (continuous_const.mul (Complex.continuous_ofReal.comp
                  (continuous_const.inner continuous_id)))).aestronglyMeasurable).norm
          _ = R * Real.exp (R * (‖s₀‖ + 1)) * ∫ x : E, ‖g x‖ := integral_const_mul _ _
    obtain ⟨hm1, hm2⟩ := hb_int f hsupp hf_int (-Complex.I) (by simp)
    obtain ⟨hp1, hp2⟩ := hb_int fc hfc_supp hfc_int Complex.I Complex.norm_I
    rw [hL1_fc] at hp1 hp2
    exact ⟨hm1, hp1, hm2, hp2⟩
  -- Differentiate under the outer `θ` and middle `t` integrals at any `s₀ : ℂ`.
  intro s₀
  let K : ℂ → ℝ → Metric.sphere (0 : E) 1 → ℂ := fun s t θ ↦
    s ^ n * ((t : ℂ) ^ (n - 1)) * Aminus s t θ * Aplus s t θ
  let DK : ℂ → ℝ → Metric.sphere (0 : E) 1 → ℂ := fun s t θ ↦
    (((n : ℂ) * s ^ (n - 1)) * ((t : ℂ) ^ (n - 1)) * Aminus s t θ * Aplus s t θ) +
      (s ^ n * ((t : ℂ) ^ (n - 1)) * Dminus s t θ * Aplus s t θ) +
      (s ^ n * ((t : ℂ) ^ (n - 1)) * Aminus s t θ * Dplus s t θ)
  let B₀ : ℝ :=
    ((n : ℝ) * (‖s₀‖ + 1) ^ (n - 1) + 2 * (‖s₀‖ + 1) ^ n * R) *
      Real.exp (2 * R * (‖s₀‖ + 1)) * L1 ^ 2
  have hB₀_nn : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hK_cont : ∀ s : ℂ, ContinuousOn (fun p : ℝ × Metric.sphere (0 : E) 1 ↦ K s p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
    intro s
    refine Continuous.continuousOn ?_
    dsimp only [K, Aminus, Aplus]
    have hc1 := hcont_param f hsupp hf_int (-Complex.I) s
    have hc2 := hcont_param fc hfc_supp hfc_int Complex.I s
    exact (((continuous_const.mul ((Complex.continuous_ofReal.comp continuous_fst).pow (n - 1))).mul
      hc1).mul hc2)
  have hK_hasDeriv : ∀ s ∈ Metric.ball s₀ 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∀ θ : Metric.sphere (0 : E) 1,
        HasDerivAt (fun z ↦ K z t θ) (DK s t θ) s ∧ ‖DK s t θ‖ ≤ B₀ := by
    intro s hs t ht θ
    have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hd_Am := laplaceFourierFactor_hasDerivAt hR hsupp hf_int (-Complex.I) (by simp) t ht_cc θ s
    have hd_Ap := laplaceFourierFactor_hasDerivAt hR hfc_supp hfc_int Complex.I Complex.norm_I
      t ht_cc θ s
    have hd_pow : HasDerivAt (fun z : ℂ ↦ z ^ n * ((t : ℂ) ^ (n - 1)))
        (((n : ℂ) * s ^ (n - 1)) * ((t : ℂ) ^ (n - 1))) s := by
      simpa using (hasDerivAt_pow n s).mul_const ((t : ℂ) ^ (n - 1))
    have hd_prod : HasDerivAt (fun z ↦ K z t θ) (DK s t θ) s := by
      have h0 := (hd_pow.fun_mul hd_Am).fun_mul hd_Ap
      refine h0.congr_deriv ?_
      dsimp only [DK, Aminus, Aplus, Dminus, Dplus]
      ring
    refine ⟨hd_prod, ?_⟩
    obtain ⟨hb_Am, hb_Ap, hb_Dm, hb_Dp⟩ := hA_bound s₀ s hs t ht_cc θ
    have hs_le : ‖s‖ ≤ ‖s₀‖ + 1 := by
      have hd : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
      linarith [norm_sub_norm_le s s₀]
    have ht_pow_le : ‖(t : ℂ) ^ (n - 1)‖ ≤ 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      exact pow_le_one₀ ht.1.le ht.2.le
    have hs_pow_le : ‖s‖ ^ n ≤ (‖s₀‖ + 1) ^ n := pow_le_pow_left₀ (norm_nonneg s) hs_le n
    have hs_pow1_le : ‖s‖ ^ (n - 1) ≤ (‖s₀‖ + 1) ^ (n - 1) :=
      pow_le_pow_left₀ (norm_nonneg s) hs_le (n - 1)
    have hexp_mul : Real.exp (R * (‖s₀‖ + 1)) * Real.exp (R * (‖s₀‖ + 1)) =
        Real.exp (2 * R * (‖s₀‖ + 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    have ht1 : ‖((n : ℂ) * s ^ (n - 1)) * ((t : ℂ) ^ (n - 1)) * Aminus s t θ * Aplus s t θ‖ ≤
        (n : ℝ) * (‖s₀‖ + 1) ^ (n - 1) * Real.exp (2 * R * (‖s₀‖ + 1)) * L1 ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      have hAB : ‖Aminus s t θ‖ * ‖Aplus s t θ‖ ≤ Real.exp (2 * R * (‖s₀‖ + 1)) * L1 ^ 2 := by
        calc
          ‖Aminus s t θ‖ * ‖Aplus s t θ‖ ≤
              (Real.exp (R * (‖s₀‖ + 1)) * L1) * (Real.exp (R * (‖s₀‖ + 1)) * L1) :=
            mul_le_mul hb_Am hb_Ap (norm_nonneg _) (by positivity)
          _ = (Real.exp (R * (‖s₀‖ + 1)) * Real.exp (R * (‖s₀‖ + 1))) * L1 ^ 2 := by ring
          _ = Real.exp (2 * R * (‖s₀‖ + 1)) * L1 ^ 2 := by rw [hexp_mul]
      have h1 : ‖s‖ ^ (n - 1) * ‖(t : ℂ) ^ (n - 1)‖ ≤ (‖s₀‖ + 1) ^ (n - 1) := by
        calc
          ‖s‖ ^ (n - 1) * ‖(t : ℂ) ^ (n - 1)‖ ≤ ‖s‖ ^ (n - 1) * 1 :=
            mul_le_mul_of_nonneg_left ht_pow_le (by positivity)
          _ ≤ (‖s₀‖ + 1) ^ (n - 1) := by linarith
      have h2 := mul_le_mul h1 hAB (by positivity) (by positivity)
      have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)
      linarith
    have ht2 : ‖s ^ n * ((t : ℂ) ^ (n - 1)) * Dminus s t θ * Aplus s t θ‖ ≤
        (‖s₀‖ + 1) ^ n * R * Real.exp (2 * R * (‖s₀‖ + 1)) * L1 ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow]
      have hDB : ‖Dminus s t θ‖ * ‖Aplus s t θ‖ ≤
          R * Real.exp (2 * R * (‖s₀‖ + 1)) * L1 ^ 2 := by
        calc
          ‖Dminus s t θ‖ * ‖Aplus s t θ‖ ≤
              (R * Real.exp (R * (‖s₀‖ + 1)) * L1) * (Real.exp (R * (‖s₀‖ + 1)) * L1) :=
            mul_le_mul hb_Dm hb_Ap (norm_nonneg _) (by positivity)
          _ = R * (Real.exp (R * (‖s₀‖ + 1)) * Real.exp (R * (‖s₀‖ + 1))) * L1 ^ 2 := by ring
          _ = R * Real.exp (2 * R * (‖s₀‖ + 1)) * L1 ^ 2 := by rw [hexp_mul]
      have h1 : ‖s‖ ^ n * ‖(t : ℂ) ^ (n - 1)‖ ≤ (‖s₀‖ + 1) ^ n := by
        calc
          ‖s‖ ^ n * ‖(t : ℂ) ^ (n - 1)‖ ≤ ‖s‖ ^ n * 1 :=
            mul_le_mul_of_nonneg_left ht_pow_le (by positivity)
          _ ≤ (‖s₀‖ + 1) ^ n := by linarith
      have h2 := mul_le_mul h1 hDB (by positivity) (by positivity)
      linarith
    have ht3 : ‖s ^ n * ((t : ℂ) ^ (n - 1)) * Aminus s t θ * Dplus s t θ‖ ≤
        (‖s₀‖ + 1) ^ n * R * Real.exp (2 * R * (‖s₀‖ + 1)) * L1 ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow]
      have hBD : ‖Aminus s t θ‖ * ‖Dplus s t θ‖ ≤
          R * Real.exp (2 * R * (‖s₀‖ + 1)) * L1 ^ 2 := by
        calc
          ‖Aminus s t θ‖ * ‖Dplus s t θ‖ ≤
              (Real.exp (R * (‖s₀‖ + 1)) * L1) * (R * Real.exp (R * (‖s₀‖ + 1)) * L1) :=
            mul_le_mul hb_Am hb_Dp (norm_nonneg _) (by positivity)
          _ = R * (Real.exp (R * (‖s₀‖ + 1)) * Real.exp (R * (‖s₀‖ + 1))) * L1 ^ 2 := by ring
          _ = R * Real.exp (2 * R * (‖s₀‖ + 1)) * L1 ^ 2 := by rw [hexp_mul]
      have h1 : ‖s‖ ^ n * ‖(t : ℂ) ^ (n - 1)‖ ≤ (‖s₀‖ + 1) ^ n := by
        calc
          ‖s‖ ^ n * ‖(t : ℂ) ^ (n - 1)‖ ≤ ‖s‖ ^ n * 1 :=
            mul_le_mul_of_nonneg_left ht_pow_le (by positivity)
          _ ≤ (‖s₀‖ + 1) ^ n := by linarith
      have h2 := mul_le_mul h1 hBD (by positivity) (by positivity)
      linarith
    calc
      ‖DK s t θ‖ ≤
          ‖((n : ℂ) * s ^ (n - 1)) * ((t : ℂ) ^ (n - 1)) * Aminus s t θ * Aplus s t θ‖ +
            ‖s ^ n * ((t : ℂ) ^ (n - 1)) * Dminus s t θ * Aplus s t θ‖ +
            ‖s ^ n * ((t : ℂ) ^ (n - 1)) * Aminus s t θ * Dplus s t θ‖ := by
        dsimp only [DK]
        have htri1 := norm_add_le
          (((n : ℂ) * s ^ (n - 1)) * ((t : ℂ) ^ (n - 1)) * Aminus s t θ * Aplus s t θ +
            s ^ n * ((t : ℂ) ^ (n - 1)) * Dminus s t θ * Aplus s t θ)
          (s ^ n * ((t : ℂ) ^ (n - 1)) * Aminus s t θ * Dplus s t θ)
        have htri2 := norm_add_le
          (((n : ℂ) * s ^ (n - 1)) * ((t : ℂ) ^ (n - 1)) * Aminus s t θ * Aplus s t θ)
          (s ^ n * ((t : ℂ) ^ (n - 1)) * Dminus s t θ * Aplus s t θ)
        linarith
      _ ≤ B₀ := by dsimp only [B₀]; linarith
  -- Continuity of `DK s` in `(t, θ)` as well, for measurability.
  have hDK_cont : ∀ s : ℂ, Continuous (fun p : ℝ × Metric.sphere (0 : E) 1 ↦ DK s p.1 p.2) := by
    intro s
    have hc_Am := hcont_param f hsupp hf_int (-Complex.I) s
    have hc_Ap := hcont_param fc hfc_supp hfc_int Complex.I s
    have hc_Dm : Continuous (fun p : ℝ × Metric.sphere (0 : E) 1 ↦ Dminus s p.1 p.2) := by
      have heq : (fun p : ℝ × Metric.sphere (0 : E) 1 ↦ Dminus s p.1 p.2) =
          fun p ↦ (-Complex.I * (p.1 : ℂ)) * ∑ j : Fin n, (((p.2 : E) j : ℝ) : ℂ) *
            ∫ x : E, (f x * (x j : ℂ)) *
              Complex.exp (-Complex.I * s * (p.1 : ℂ) * (⟪(p.2 : E), x⟫_ℝ : ℂ)) := by
        ext p
        dsimp only [Dminus]
        have hsum_int : ∀ j : Fin n, Integrable (fun x : E ↦
            (((p.2 : E) j : ℝ) : ℂ) * ((f x * (x j : ℂ)) *
              Complex.exp (-Complex.I * s * (p.1 : ℂ) * (⟪(p.2 : E), x⟫_ℝ : ℂ)))) volume := by
          intro j
          let gj : E → ℂ := fun x ↦ f x * (x j : ℂ)
          have hgj_supp : tsupport gj ⊆ Metric.ball 0 R :=
            subset_trans (tsupport_mul_subset_left (f := f) (g := fun x : E ↦ (x j : ℂ))) hsupp
          have hgj_int : Integrable gj volume := by
            refine Integrable.mono' (hf_int.norm.const_mul R) ?_ ?_
            · exact hf_int.aestronglyMeasurable.mul
                (Complex.continuous_ofReal.comp
                  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) j).continuous).aestronglyMeasurable
            · refine ae_of_all _ fun x ↦ ?_
              by_cases hxb : x ∈ Metric.ball (0 : E) R
              · dsimp only [gj]
                rw [norm_mul, Complex.norm_real]
                have hxj : ‖x j‖ ≤ R :=
                  (PiLp.norm_apply_le x j).trans (mem_ball_zero_iff.mp hxb).le
                nlinarith [norm_nonneg (f x)]
              · dsimp only [gj]
                simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hxb (hsupp hm)]
          -- Bound exponential on `ball 0 R` by `exp (‖s‖ * |p.1| * R)`.
          refine Integrable.const_mul ?_ _
          refine Integrable.mono' (hgj_int.norm.const_mul (Real.exp (‖s‖ * |p.1| * R))) ?_ ?_
          · exact hgj_int.aestronglyMeasurable.mul
              (Complex.continuous_exp.comp
                (continuous_const.mul (Complex.continuous_ofReal.comp
                  (continuous_const.inner continuous_id)))).aestronglyMeasurable
          · refine ae_of_all _ fun x ↦ ?_
            by_cases hxb : x ∈ Metric.ball (0 : E) R
            · rw [norm_mul, Complex.norm_exp]
              have hinn : |⟪(p.2 : E), x⟫_ℝ| ≤ R :=
                (abs_real_inner_le_norm _ _).trans
                  (by rw [mem_sphere_zero_iff_norm.mp p.2.2, one_mul]
                      exact (mem_ball_zero_iff.mp hxb).le)
              have hre : (-Complex.I * s * (p.1 : ℂ) * (⟪(p.2 : E), x⟫_ℝ : ℂ)).re ≤
                  ‖s‖ * |p.1| * R := by
                calc
                  (-Complex.I * s * (p.1 : ℂ) * (⟪(p.2 : E), x⟫_ℝ : ℂ)).re ≤
                      ‖-Complex.I * s * (p.1 : ℂ) * (⟪(p.2 : E), x⟫_ℝ : ℂ)‖ :=
                    Complex.re_le_norm _
                  _ = ‖s‖ * |p.1| * |⟪(p.2 : E), x⟫_ℝ| := by
                    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
                      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
                  _ ≤ ‖s‖ * |p.1| * R := by
                    have hnn : 0 ≤ ‖s‖ * |p.1| := mul_nonneg (norm_nonneg _) (abs_nonneg _)
                    nlinarith
              nlinarith [Real.exp_le_exp.mpr hre, norm_nonneg (gj x)]
            · dsimp only [gj]
              simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hxb (hsupp hm)]
        simp_rw [← integral_const_mul]
        rw [← integral_finsetSum Finset.univ fun j _ ↦ hsum_int j, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [Finset.mul_sum (a := -Complex.I * (p.1 : ℂ))]
        rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        simp only [RCLike.inner_apply, conj_trivial]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast
        ring
      rw [heq]
      refine (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
        (continuous_finsetSum Finset.univ fun j _ ↦ ?_)
      let gj : E → ℂ := fun x ↦ f x * (x j : ℂ)
      have hgj_supp : tsupport gj ⊆ Metric.ball 0 R :=
        subset_trans (tsupport_mul_subset_left (f := f) (g := fun x : E ↦ (x j : ℂ))) hsupp
      have hgj_int : Integrable gj volume := by
        refine Integrable.mono' (hf_int.norm.const_mul R)
          (hf_int.aestronglyMeasurable.mul
            (Complex.continuous_ofReal.comp
              (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) j).continuous).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ ?_)
        by_cases hxb : x ∈ Metric.ball (0 : E) R
        · dsimp only [gj]
          rw [norm_mul, Complex.norm_real]
          have hxj : ‖x j‖ ≤ R :=
            (PiLp.norm_apply_le x j).trans (mem_ball_zero_iff.mp hxb).le
          nlinarith [norm_nonneg (f x)]
        · dsimp only [gj]
          simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hxb (hsupp hm)]
      exact (Complex.continuous_ofReal.comp
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) j).continuous.comp
          (continuous_subtype_val.comp continuous_snd))).mul
        (hcont_param gj hgj_supp hgj_int (-Complex.I) s)
    -- Symmetrically for `Dplus s`.
    have hc_Dp : Continuous (fun p : ℝ × Metric.sphere (0 : E) 1 ↦ Dplus s p.1 p.2) := by
      have heq : (fun p : ℝ × Metric.sphere (0 : E) 1 ↦ Dplus s p.1 p.2) =
          fun p ↦ (Complex.I * (p.1 : ℂ)) * ∑ j : Fin n, (((p.2 : E) j : ℝ) : ℂ) *
            ∫ x : E, (fc x * (x j : ℂ)) *
              Complex.exp (Complex.I * s * (p.1 : ℂ) * (⟪(p.2 : E), x⟫_ℝ : ℂ)) := by
        ext p
        dsimp only [Dplus]
        have hsum_int : ∀ j : Fin n, Integrable (fun x : E ↦
            (((p.2 : E) j : ℝ) : ℂ) * ((fc x * (x j : ℂ)) *
              Complex.exp (Complex.I * s * (p.1 : ℂ) * (⟪(p.2 : E), x⟫_ℝ : ℂ)))) volume := by
          intro j
          let gj : E → ℂ := fun x ↦ fc x * (x j : ℂ)
          have hgj_supp : tsupport gj ⊆ Metric.ball 0 R :=
            subset_trans (tsupport_mul_subset_left (f := fc) (g := fun x : E ↦ (x j : ℂ))) hfc_supp
          have hgj_int : Integrable gj volume := by
            refine Integrable.mono' (hfc_int.norm.const_mul R)
              (hfc_int.aestronglyMeasurable.mul
                (Complex.continuous_ofReal.comp
                  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) j).continuous).aestronglyMeasurable)
              (ae_of_all _ fun x ↦ ?_)
            by_cases hxb : x ∈ Metric.ball (0 : E) R
            · dsimp only [gj]
              rw [norm_mul, Complex.norm_real]
              have hxj : ‖x j‖ ≤ R :=
                (PiLp.norm_apply_le x j).trans (mem_ball_zero_iff.mp hxb).le
              nlinarith [norm_nonneg (fc x)]
            · dsimp only [gj]
              simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hxb (hfc_supp hm)]
          refine Integrable.const_mul ?_ _
          refine Integrable.mono' (hgj_int.norm.const_mul (Real.exp (‖s‖ * |p.1| * R))) ?_ ?_
          · exact hgj_int.aestronglyMeasurable.mul
              (Complex.continuous_exp.comp
                (continuous_const.mul (Complex.continuous_ofReal.comp
                  (continuous_const.inner continuous_id)))).aestronglyMeasurable
          · refine ae_of_all _ fun x ↦ ?_
            by_cases hxb : x ∈ Metric.ball (0 : E) R
            · rw [norm_mul, Complex.norm_exp]
              have hinn : |⟪(p.2 : E), x⟫_ℝ| ≤ R :=
                (abs_real_inner_le_norm _ _).trans
                  (by rw [mem_sphere_zero_iff_norm.mp p.2.2, one_mul]
                      exact (mem_ball_zero_iff.mp hxb).le)
              have hre : (Complex.I * s * (p.1 : ℂ) * (⟪(p.2 : E), x⟫_ℝ : ℂ)).re ≤
                  ‖s‖ * |p.1| * R := by
                calc
                  (Complex.I * s * (p.1 : ℂ) * (⟪(p.2 : E), x⟫_ℝ : ℂ)).re ≤
                      ‖Complex.I * s * (p.1 : ℂ) * (⟪(p.2 : E), x⟫_ℝ : ℂ)‖ :=
                    Complex.re_le_norm _
                  _ = ‖s‖ * |p.1| * |⟪(p.2 : E), x⟫_ℝ| := by
                    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
                      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
                  _ ≤ ‖s‖ * |p.1| * R := by
                    have hnn : 0 ≤ ‖s‖ * |p.1| := mul_nonneg (norm_nonneg _) (abs_nonneg _)
                    nlinarith
              nlinarith [Real.exp_le_exp.mpr hre, norm_nonneg (gj x)]
            · dsimp only [gj]
              simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hxb (hfc_supp hm)]
        simp_rw [← integral_const_mul]
        rw [← integral_finsetSum Finset.univ fun j _ ↦ hsum_int j, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [Finset.mul_sum (a := Complex.I * (p.1 : ℂ))]
        rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        simp only [RCLike.inner_apply, conj_trivial]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast
        ring
      rw [heq]
      refine (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
        (continuous_finsetSum Finset.univ fun j _ ↦ ?_)
      let gj : E → ℂ := fun x ↦ fc x * (x j : ℂ)
      have hgj_supp : tsupport gj ⊆ Metric.ball 0 R :=
        subset_trans (tsupport_mul_subset_left (f := fc) (g := fun x : E ↦ (x j : ℂ))) hfc_supp
      have hgj_int : Integrable gj volume := by
        refine Integrable.mono' (hfc_int.norm.const_mul R)
          (hfc_int.aestronglyMeasurable.mul
            (Complex.continuous_ofReal.comp
              (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) j).continuous).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ ?_)
        by_cases hxb : x ∈ Metric.ball (0 : E) R
        · dsimp only [gj]
          rw [norm_mul, Complex.norm_real]
          have hxj : ‖x j‖ ≤ R :=
            (PiLp.norm_apply_le x j).trans (mem_ball_zero_iff.mp hxb).le
          nlinarith [norm_nonneg (fc x)]
        · dsimp only [gj]
          simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hxb (hfc_supp hm)]
      exact (Complex.continuous_ofReal.comp
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) j).continuous.comp
          (continuous_subtype_val.comp continuous_snd))).mul
        (hcont_param gj hgj_supp hgj_int Complex.I s)
    dsimp only [DK]
    have htp : Continuous (fun p : ℝ × Metric.sphere (0 : E) 1 ↦ (p.1 : ℂ) ^ (n - 1)) :=
      (Complex.continuous_ofReal.comp continuous_fst).pow (n - 1)
    exact ((((continuous_const.mul htp).mul hc_Am).mul hc_Ap).add
      (((continuous_const.mul htp).mul hc_Dm).mul hc_Ap)).add
      (((continuous_const.mul htp).mul hc_Am).mul hc_Dp)
  -- Differentiate `t`-integral on `Ioo 0 1` for each `s ∈ ball s₀ 1` and `θ : sphere 0 1`.
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  have hd_inner : ∀ s ∈ Metric.ball s₀ 1, ∀ θ : Metric.sphere (0 : E) 1,
      HasDerivAt (fun z ↦ ∫ t in Set.Ioo (0 : ℝ) 1, K z t θ)
        (∫ t in Set.Ioo (0 : ℝ) 1, DK s t θ) s ∧
        ‖∫ t in Set.Ioo (0 : ℝ) 1, DK s t θ‖ ≤ B₀ := by
    intro s hs θ
    have hd_s : HasDerivAt (fun z ↦ ∫ t in Set.Ioo (0 : ℝ) 1, K z t θ)
        (∫ t in Set.Ioo (0 : ℝ) 1, DK s t θ) s := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun z t ↦ K z t θ) (F' := fun z t ↦ DK z t θ)
        (Metric.isOpen_ball.mem_nhds hs) ?_ ?_ ?_ ?_ (integrable_const B₀) ?_).2
      · refine Eventually.of_forall fun z ↦ ?_
        have hc : ContinuousOn (fun t : ℝ ↦ K z t θ) (Set.Icc 0 1) :=
          (hK_cont z).comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, trivial⟩
        exact (hc.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
      · have hc : ContinuousOn (fun t : ℝ ↦ K s t θ) (Set.Icc 0 1) :=
          (hK_cont s).comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, trivial⟩
        exact (hc.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
      · exact ((hDK_cont s).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      · refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht z hz ↦ ?_
        exact (hK_hasDeriv z hz t ht θ).2
      · refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht z hz ↦ ?_
        exact (hK_hasDeriv z hz t ht θ).1
    refine ⟨hd_s, ?_⟩
    calc
      ‖∫ t in Set.Ioo (0 : ℝ) 1, DK s t θ‖ ≤
          ∫ t in Set.Ioo (0 : ℝ) 1, ‖DK s t θ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Ioo (0 : ℝ) 1, B₀ := by
        have hc_dk : Continuous (fun t : ℝ ↦ ‖DK s t θ‖) :=
          ((hDK_cont s).comp (continuous_id.prodMk continuous_const)).norm
        refine setIntegral_mono_on (hc_dk.continuousOn.integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self) (integrable_const B₀) measurableSet_Ioo fun t ht ↦ ?_
        exact (hK_hasDeriv s hs t ht θ).2
      _ = B₀ := by
        rw [MeasureTheory.integral_const, Measure.real, Measure.restrict_apply_univ,
          Real.volume_Ioo]
        simp
  -- Differentiate outer `θ`-integral on `sphere 0 1` at `s₀`.
  let σ := (volume : Measure E).toSphere
  have hd_outer : HasDerivAt (analyticLowFreqIntegral f)
      (∫ θ : Metric.sphere (0 : E) 1, (∫ t in Set.Ioo (0 : ℝ) 1, DK s₀ t θ) ∂σ) s₀ := by
    change HasDerivAt (fun s ↦ analyticLowFreqIntegral f s) _ s₀
    simp_rw [analyticLowFreqIntegral_def]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z (θ : Metric.sphere (0 : E) 1) ↦ ∫ t in Set.Ioo (0 : ℝ) 1, K z t θ)
      (F' := fun z (θ : Metric.sphere (0 : E) 1) ↦ ∫ t in Set.Ioo (0 : ℝ) 1, DK z t θ)
      (Metric.ball_mem_nhds s₀ zero_lt_one) ?_ ?_ ?_ ?_ (integrable_const B₀) ?_).2
    · refine Eventually.of_forall fun z ↦ ?_
      have heq_z : (fun θ : Metric.sphere (0 : E) 1 ↦ ∫ t in Set.Ioo (0 : ℝ) 1, K z t θ) =
          fun θ ↦ ∫ t in (0 : ℝ)..1,
            K z (max 0 (min 1 t)) θ := by
        ext θ
        rw [intervalIntegral.integral_of_le zero_le_one,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        rw [min_eq_right ht.2.le, max_eq_right ht.1.le]
      have hc_clamp : Continuous (fun θ : Metric.sphere (0 : E) 1 ↦
          ∫ t in (0 : ℝ)..1, K z (max 0 (min 1 t)) θ) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (θ : Metric.sphere (0 : E) 1) (t : ℝ) ↦ K z (max 0 (min 1 t)) θ)
          ((hK_cont z).comp_continuous
            ((continuous_const.max (continuous_const.min continuous_snd)).prodMk continuous_fst)
            fun _ ↦ ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, trivial⟩) 0 1
      rw [heq_z]
      exact hc_clamp.aestronglyMeasurable
    · have hc_clamp : Continuous (fun θ : Metric.sphere (0 : E) 1 ↦
          ∫ t in (0 : ℝ)..1, K s₀ (max 0 (min 1 t)) θ) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (θ : Metric.sphere (0 : E) 1) (t : ℝ) ↦ K s₀ (max 0 (min 1 t)) θ)
          ((hK_cont s₀).comp_continuous
            ((continuous_const.max (continuous_const.min continuous_snd)).prodMk continuous_fst)
            fun _ ↦ ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, trivial⟩) 0 1
      obtain ⟨Bk, hBk⟩ := isCompact_univ.bddAbove_image hc_clamp.norm.continuousOn
      have hint_c : Integrable (fun θ : Metric.sphere (0 : E) 1 ↦
          ∫ t in (0 : ℝ)..1, K s₀ (max 0 (min 1 t)) θ) σ :=
        Integrable.of_bound hc_clamp.aestronglyMeasurable Bk
          (ae_of_all _ fun θ ↦ hBk ⟨θ, trivial, rfl⟩)
      refine hint_c.congr (ae_of_all _ fun θ ↦ ?_)
      dsimp only
      rw [intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [min_eq_right ht.2.le, max_eq_right ht.1.le]
    · have hc_dk_θ : Continuous (fun θ : Metric.sphere (0 : E) 1 ↦
          ∫ t in (0 : ℝ)..1, DK s₀ t θ) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (θ : Metric.sphere (0 : E) 1) (t : ℝ) ↦ DK s₀ t θ)
          ((hDK_cont s₀).comp (continuous_snd.prodMk continuous_fst)) 0 1
      have heq_dk : (fun θ : Metric.sphere (0 : E) 1 ↦ ∫ t in Set.Ioo (0 : ℝ) 1, DK s₀ t θ) =
          fun θ ↦ ∫ t in (0 : ℝ)..1, DK s₀ t θ := by
        ext θ
        rw [intervalIntegral.integral_of_le zero_le_one,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
      rw [heq_dk]
      exact hc_dk_θ.aestronglyMeasurable
    · exact ae_of_all _ fun θ s hs ↦ (hd_inner s hs θ).2
    · exact ae_of_all _ fun θ s hs ↦ (hd_inner s hs θ).1
  exact hd_outer.differentiableAt

/-! ### Exponential-Type Bound on `analyticLowFreqIntegral` -/

/-- Exponential-type upper bound on the entire low-frequency energy extension $I_1(s)$ across all
$s \in \mathbb{C}$: for any $L^2$ source $f$ supported in $B_R$ ($R > 0$) with
$\int_{\mathbb{R}^n} \|f(x)\|^2\,dx \le M^2$,
$$\|I_1(s)\| \le C\,\|s\|^n e^{2 R |\mathrm{Im}\,s|}\,M^2,$$
where $C = \mathrm{fourierGeomConst}\;n\;R = |\mathbb{S}^{n-1}|\,|B_R| \ge 0$ ($> 0$ for
$n \ge 1$) depends only on $n$ and $R$. -/
theorem lowFreqIntegral_analytic_bound {n : ℕ} {R M : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hsupp : tsupport f ⊆ Metric.ball 0 R)
    (hf_lp : MemLp f 2 volume)
    (hM : ∫ x, ‖f x‖ ^ 2 ≤ M ^ 2) (s : ℂ) :
    ‖analyticLowFreqIntegral f s‖ ≤
      fourierGeomConst n R * ‖s‖ ^ n * Real.exp (2 * R * |s.im|) * M ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hf_int : Integrable f volume := integrable_of_tsupport_subset_ball hsupp hf_lp
  let V : ℝ := (volume : Measure E).real (Metric.ball 0 R)
  let S_area : ℝ := (volume : Measure E).toSphere.real Set.univ
  -- Bound `∫_E ‖f x‖` by `√(V * M ^ 2)` via Cauchy–Schwarz on `ball 0 R`.
  have hsupp_zero : ∀ x ∉ Metric.ball (0 : E) R, ‖f x‖ = 0 := fun x hx ↦ by
    simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsupp hm)]
  have hL1_sq : (∫ x : E, ‖f x‖) ^ 2 ≤ V * M ^ 2 := by
    have heq : ∫ x : E, ‖f x‖ = ∫ x in Metric.ball (0 : E) R, ‖f x‖ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_zero).symm
    rw [heq]
    have hcs := sq_setIntegral_ball_le hR (hf_lp.norm.restrict (Metric.ball 0 R))
    have hsq_le : ∫ x in Metric.ball (0 : E) R, ‖f x‖ ^ 2 ≤ M ^ 2 := by
      have heq2 : ∫ x in Metric.ball (0 : E) R, ‖f x‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hsupp_zero x hx]
      rwa [heq2]
    have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
    nlinarith [hcs, mul_le_mul_of_nonneg_left hsq_le hV_nn]
  -- Pointwise bound on the inner integrand for `θ : sphere 0 1` and `t ∈ Ioo 0 1`.
  have h_integrand_le : ∀ (θ : Metric.sphere (0 : E) 1), ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ‖s ^ n * ((t : ℂ) ^ (n - 1)) *
        (∫ x : E, f x * Complex.exp (-Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))) *
        (∫ x : E, starRingEnd ℂ (f x) *
          Complex.exp (Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)))‖ ≤
        V * ‖s‖ ^ n * Real.exp (2 * R * |s.im|) * M ^ 2 := by
    intro θ t ht
    have hfac1 : ‖∫ x : E,
          f x * Complex.exp (-Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))‖ ≤
        Real.exp (R * |s.im|) * ∫ x : E, ‖f x‖ := by
      calc
        ‖∫ x : E, f x * Complex.exp (-Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))‖ ≤
            ∫ x : E, ‖f x * Complex.exp (-Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ x : E, Real.exp (R * |s.im|) * ‖f x‖ := by
          have hpt : ∀ x : E,
              ‖f x * Complex.exp (-Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))‖ ≤
                Real.exp (R * |s.im|) * ‖f x‖ := by
            intro x
            by_cases hxb : x ∈ Metric.ball (0 : E) R
            · rw [norm_mul, Complex.norm_exp]
              have hinn : |⟪(θ : E), x⟫_ℝ| ≤ R := by
                calc
                  |⟪(θ : E), x⟫_ℝ| ≤ ‖(θ : E)‖ * ‖x‖ := abs_real_inner_le_norm _ _
                  _ = ‖x‖ := by rw [mem_sphere_zero_iff_norm.mp θ.2, one_mul]
                  _ ≤ R := (mem_ball_zero_iff.mp hxb).le
              have hre : (-Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)).re ≤ R * |s.im| := by
                have hre_eq : (-Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)).re =
                    s.im * t * ⟪(θ : E), x⟫_ℝ := by
                  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
                    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
                  ring
                rw [hre_eq]
                calc
                  s.im * t * ⟪(θ : E), x⟫_ℝ ≤ |s.im * t * ⟪(θ : E), x⟫_ℝ| := le_abs_self _
                  _ = |s.im| * t * |⟪(θ : E), x⟫_ℝ| := by
                    rw [abs_mul, abs_mul, abs_of_pos ht.1]
                  _ ≤ R * |s.im| := by
                    have htr : t * |⟪(θ : E), x⟫_ℝ| ≤ R := by
                      nlinarith [ht.1, ht.2, abs_nonneg ⟪(θ : E), x⟫_ℝ]
                    nlinarith [abs_nonneg s.im, htr]
              nlinarith [Real.exp_le_exp.mpr hre, norm_nonneg (f x)]
            · simp [hsupp_zero x hxb]
          refine integral_mono ?_ (hf_int.norm.const_mul _) hpt
          refine Integrable.mono' (hf_int.norm.const_mul (Real.exp (R * |s.im|))) ?_
            (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt x)
          exact (hf_int.aestronglyMeasurable.mul
            (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_const.inner continuous_id)))).aestronglyMeasurable).norm
        _ = Real.exp (R * |s.im|) * ∫ x : E, ‖f x‖ := integral_const_mul _ _
    have hfac2 : ‖∫ x : E, starRingEnd ℂ (f x) *
          Complex.exp (Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))‖ ≤
        Real.exp (R * |s.im|) * ∫ x : E, ‖f x‖ := by
      have hfc_int : Integrable (fun x ↦ starRingEnd ℂ (f x)) volume :=
        Complex.conjCLE.toContinuousLinearMap.integrable_comp hf_int
      calc
        ‖∫ x : E, starRingEnd ℂ (f x) *
            Complex.exp (Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))‖ ≤
            ∫ x : E, ‖starRingEnd ℂ (f x) *
              Complex.exp (Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ x : E, Real.exp (R * |s.im|) * ‖f x‖ := by
          have hpt : ∀ x : E,
              ‖starRingEnd ℂ (f x) *
                Complex.exp (Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))‖ ≤
                Real.exp (R * |s.im|) * ‖f x‖ := by
            intro x
            by_cases hxb : x ∈ Metric.ball (0 : E) R
            · rw [norm_mul, Complex.norm_conj, Complex.norm_exp]
              have hinn : |⟪(θ : E), x⟫_ℝ| ≤ R := by
                calc
                  |⟪(θ : E), x⟫_ℝ| ≤ ‖(θ : E)‖ * ‖x‖ := abs_real_inner_le_norm _ _
                  _ = ‖x‖ := by rw [mem_sphere_zero_iff_norm.mp θ.2, one_mul]
                  _ ≤ R := (mem_ball_zero_iff.mp hxb).le
              have hre : (Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)).re ≤ R * |s.im| := by
                have hre_eq : (Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)).re =
                    -(s.im * t * ⟪(θ : E), x⟫_ℝ) := by
                  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
                    Complex.ofReal_re, Complex.ofReal_im]
                  ring
                rw [hre_eq]
                calc
                  -(s.im * t * ⟪(θ : E), x⟫_ℝ) ≤ |-(s.im * t * ⟪(θ : E), x⟫_ℝ)| := le_abs_self _
                  _ = |s.im| * t * |⟪(θ : E), x⟫_ℝ| := by
                    rw [abs_neg, abs_mul, abs_mul, abs_of_pos ht.1]
                  _ ≤ R * |s.im| := by
                    have htr : t * |⟪(θ : E), x⟫_ℝ| ≤ R := by
                      nlinarith [ht.1, ht.2, abs_nonneg ⟪(θ : E), x⟫_ℝ]
                    nlinarith [abs_nonneg s.im, htr]
              nlinarith [Real.exp_le_exp.mpr hre, norm_nonneg (f x)]
            · rw [norm_mul, Complex.norm_conj, hsupp_zero x hxb, zero_mul, mul_zero]
          refine integral_mono ?_ (hf_int.norm.const_mul _) hpt
          refine Integrable.mono' (hf_int.norm.const_mul (Real.exp (R * |s.im|))) ?_
            (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt x)
          exact (hfc_int.aestronglyMeasurable.mul
            (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_const.inner continuous_id)))).aestronglyMeasurable).norm
        _ = Real.exp (R * |s.im|) * ∫ x : E, ‖f x‖ := integral_const_mul _ _
    have ht_le1 : ‖(t : ℂ) ^ (n - 1)‖ ≤ 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      exact pow_le_one₀ ht.1.le ht.2.le
    have hprod_A :
        ‖∫ x : E, f x * Complex.exp (-Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))‖ *
          ‖∫ x : E, starRingEnd ℂ (f x) *
            Complex.exp (Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))‖ ≤
          Real.exp (2 * R * |s.im|) * V * M ^ 2 := by
      have hm := mul_le_mul hfac1 hfac2 (norm_nonneg _) (by positivity)
      have hexp : Real.exp (R * |s.im|) * Real.exp (R * |s.im|) = Real.exp (2 * R * |s.im|) := by
        rw [← Real.exp_add]; congr 1; ring
      have hsq : (Real.exp (R * |s.im|) * ∫ x : E, ‖f x‖) *
          (Real.exp (R * |s.im|) * ∫ x : E, ‖f x‖) =
          Real.exp (2 * R * |s.im|) * (∫ x : E, ‖f x‖) ^ 2 := by
        calc
          (Real.exp (R * |s.im|) * ∫ x : E, ‖f x‖) *
              (Real.exp (R * |s.im|) * ∫ x : E, ‖f x‖) =
              (Real.exp (R * |s.im|) * Real.exp (R * |s.im|)) * (∫ x : E, ‖f x‖) ^ 2 := by ring
          _ = Real.exp (2 * R * |s.im|) * (∫ x : E, ‖f x‖) ^ 2 := by rw [hexp]
      have h2 := mul_le_mul_of_nonneg_left hL1_sq (Real.exp_pos (2 * R * |s.im|)).le
      nlinarith [hm, hsq, h2]
    rw [norm_mul, norm_mul, norm_mul, norm_pow]
    have hst : ‖s‖ ^ n * ‖(t : ℂ) ^ (n - 1)‖ ≤ ‖s‖ ^ n := by
      calc
        ‖s‖ ^ n * ‖(t : ℂ) ^ (n - 1)‖ ≤ ‖s‖ ^ n * 1 :=
          mul_le_mul_of_nonneg_left ht_le1 (by positivity)
        _ = ‖s‖ ^ n := mul_one _
    have hall := mul_le_mul hst hprod_A (by positivity) (by positivity)
    linarith [show ‖s‖ ^ n * (Real.exp (2 * R * |s.im|) * V * M ^ 2) =
      V * ‖s‖ ^ n * Real.exp (2 * R * |s.im|) * M ^ 2 by ring]
  -- Integrate the bound over `t ∈ Ioo 0 1` and `θ : sphere 0 1`.
  let C_inner : ℝ := V * ‖s‖ ^ n * Real.exp (2 * R * |s.im|) * M ^ 2
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  rw [analyticLowFreqIntegral_def, fourierGeomConst_def]
  calc
        ‖∫ θ : Metric.sphere (0 : E) 1,
          (∫ t in Set.Ioo (0 : ℝ) 1,
            s ^ n * ((t : ℂ) ^ (n - 1)) *
              (∫ x : E, f x * Complex.exp (-Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))) *
              (∫ x : E, starRingEnd ℂ (f x) *
                Complex.exp (Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))))
          ∂(volume : Measure E).toSphere‖ ≤
        ∫ θ : Metric.sphere (0 : E) 1,
          ‖∫ t in Set.Ioo (0 : ℝ) 1,
            s ^ n * ((t : ℂ) ^ (n - 1)) *
              (∫ x : E, f x * Complex.exp (-Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))) *
              (∫ x : E, starRingEnd ℂ (f x) *
                Complex.exp (Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)))‖
          ∂(volume : Measure E).toSphere := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Metric.sphere (0 : E) 1, C_inner ∂(volume : Measure E).toSphere := by
      -- Note: if the LHS function is not integrable on `toSphere`, `integral` is `0 ≤ ...`;
      -- better yet, use `integral_mono_of_nonneg` which only needs `Integrable` of the RHS `const`!
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrable_const C_inner) (ae_of_all _ fun θ ↦ ?_)
      dsimp only
      calc
        ‖∫ t in Set.Ioo (0 : ℝ) 1,
            s ^ n * ((t : ℂ) ^ (n - 1)) *
              (∫ x : E, f x * Complex.exp (-Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))) *
              (∫ x : E, starRingEnd ℂ (f x) *
                Complex.exp (Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)))‖ ≤
            ∫ t in Set.Ioo (0 : ℝ) 1,
              ‖s ^ n * ((t : ℂ) ^ (n - 1)) *
                (∫ x : E, f x * Complex.exp (-Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))) *
                (∫ x : E, starRingEnd ℂ (f x) *
                  Complex.exp (Complex.I * s * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ)))‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Set.Ioo (0 : ℝ) 1, C_inner := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrable_const C_inner) ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
          exact h_integrand_le θ t ht
        _ = C_inner := by
          rw [MeasureTheory.integral_const, Measure.real, Measure.restrict_apply_univ,
            Real.volume_Ioo]
          simp
    _ = S_area * V * ‖s‖ ^ n * Real.exp (2 * R * |s.im|) * M ^ 2 := by
      rw [MeasureTheory.integral_const, smul_eq_mul]
      dsimp only [S_area, V, C_inner]
      ring

end Papers.arxiv_2402_15976
