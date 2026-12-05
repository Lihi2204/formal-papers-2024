module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiong Hu, Xuebing Hao, Baode Li, "Endpoint
   estimates of discrete fractional operators on discrete weighted Lebesgue spaces",
   arXiv:2412.19402, https://arxiv.org/abs/2412.19402. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.FractionalMaximal.Basic
public import PaperLib.Analysis.HarmonicAnalysis.FractionalMaximal.Bounds
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.SelfImprovement

/-!
# Continuous Endpoint Interpolation (`arXiv:2412.19402`, Corollary 4.2)

This module formalizes Corollary 4.2 (`\label{c4.2}`, `main.tex:602-616`) of Xiong Hu, Xuebing Hao,
and Baode Li, *Endpoint estimates of discrete fractional operators on discrete weighted Lebesgue
spaces* (`arXiv:2412.19402`), under standard Lean axioms:

- `IsContinuousA1q`, `IsContinuousApq`: continuous two-weight Muckenhoupt classes
  $\mathcal{A}(1, q)(\mathbb{R}^n)$ and $\mathcal{A}(p, q)(\mathbb{R}^n)$ on
  `EuclideanSpace ℝ (Fin n)` with Lebesgue `volume`.
- `isContinuousA1q_iff_isMuckenhouptOne`: equivalence $\omega \in \mathcal{A}(1, q)(\mathbb{R}^n)
  \iff \omega^q \in A_1(\mathbb{R}^n)$.
- `corollary_4_2_continuous_A1q_interp`: open-ended interpolation stability of
  $\mathcal{A}(1, q_0)(\mathbb{R}^n)$ into $\mathcal{A}(p, q)(\mathbb{R}^n)$.
- `continuousFractionalMaximal_weighted_strong_pq` and
  `corollary_4_2_continuous_fractionalMaximal_interp`: weighted strong-type
  $L^p_{\omega^p}(\mathbb{R}^n) \to L^q_{\omega^q}(\mathbb{R}^n)$ boundedness of
  `fractionalMaximalFunction` along the open-ended interpolation segment $t \in [0, 1)$.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory Metric Set

namespace Papers.arxiv_2412_19402

public section

private lemma ennreal_rpow_one_div_rpow (a : ℝ≥0∞) {p : ℝ} (hp : p ≠ 0) :
    (a ^ (1 / p)) ^ p = a := by
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp, ENNReal.rpow_one]

private lemma ennreal_rpow_rpow_one_div (a : ℝ≥0∞) {p : ℝ} (hp : p ≠ 0) :
    (a ^ p) ^ (1 / p) = a := by
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp, ENNReal.rpow_one]

/-- Continuous Muckenhoupt class $\mathcal{A}(1, q)(\mathbb{R}^n)$ on Euclidean balls:
almost-everywhere positive finite weight $\omega : \mathbb{R}^n \to \mathbb{R}_{\ge 0\infty}$
($1 < q$) with uniform ball bound
`sup_{B} (⨍⁻ y in B, ω(y)^q)^{1/q} * essSup_{x ∈ B} ω(x)⁻¹ < ∞`. -/
@[expose] def IsContinuousA1q (n : ℕ) (q : ℝ) (ω : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : Prop :=
  AEMeasurable ω (volume : Measure (EuclideanSpace ℝ (Fin n))) ∧
    (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), 0 < ω x ∧ ω x < ∞) ∧
    1 < q ∧
    ∃ C : ℝ≥0, ∀ (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
      ∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball c r)),
        (⨍⁻ y in ball c r, ω y ^ q ∂(volume : Measure (EuclideanSpace ℝ (Fin n)))) ^ (1 / q) *
          (ω x)⁻¹ ≤ C

/-- Continuous two-weight Muckenhoupt class $\mathcal{A}(p, q)(\mathbb{R}^n)$ ($1 < p, q < \infty$),
expressed via $\omega^q \in A_{1 + q / p'}(\mathbb{R}^n)$. -/
@[expose] def IsContinuousApq (n : ℕ) (p q : ℝ) (ω : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : Prop :=
  AEMeasurable ω (volume : Measure (EuclideanSpace ℝ (Fin n))) ∧
    (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), 0 < ω x ∧ ω x < ∞) ∧
    1 < p ∧ 1 < q ∧
    IsMuckenhouptWeight (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (1 + q / (p / (p - 1))) (fun x ↦ ω x ^ q)

theorem isContinuousA1q_def (n : ℕ) (q : ℝ) (ω : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    IsContinuousA1q n q ω =
      (AEMeasurable ω (volume : Measure (EuclideanSpace ℝ (Fin n))) ∧
        (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), 0 < ω x ∧ ω x < ∞) ∧
        1 < q ∧
        ∃ C : ℝ≥0, ∀ (c : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
          ∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (ball c r)),
            (⨍⁻ y in ball c r, ω y ^ q ∂(volume : Measure (EuclideanSpace ℝ (Fin n)))) ^ (1 / q) *
              (ω x)⁻¹ ≤ C) := rfl

theorem isContinuousApq_def (n : ℕ) (p q : ℝ) (ω : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    IsContinuousApq n p q ω =
      (AEMeasurable ω (volume : Measure (EuclideanSpace ℝ (Fin n))) ∧
        (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), 0 < ω x ∧ ω x < ∞) ∧
        1 < p ∧ 1 < q ∧
        IsMuckenhouptWeight (volume : Measure (EuclideanSpace ℝ (Fin n)))
          (1 + q / (p / (p - 1))) (fun x ↦ ω x ^ q)) := rfl

private lemma isMuckenhouptOne_congr_ae {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {w₁ w₂ : X → ℝ≥0∞} (h : IsMuckenhouptOne μ w₁) (heq : w₁ =ᵐ[μ] w₂) :
    IsMuckenhouptOne μ w₂ := by
  rw [isMuckenhouptOne_iff] at h ⊢
  refine ⟨h.1.congr heq, h.2.1.congr (heq.mono fun _ h ↦ by simp [h]), ?_⟩
  obtain ⟨C, hC⟩ := h.2.2; refine ⟨C, ?_⟩
  filter_upwards [hC, heq] with x hCx hxeq
  rwa [← hxeq, ← TauCeti.uncenteredMaximalFunction_congr_ae (f := w₁) (g := w₂)
    (heq.mono fun _ h ↦ by simpa [eNorm_eq_self] using h)]

/-- Equivalence between $\omega \in \mathcal{A}(1, q)(\mathbb{R}^n)$ and
$\omega^q \in A_1(\mathbb{R}^n)$ (`IsMuckenhouptOne`). -/
theorem isContinuousA1q_iff_isMuckenhouptOne {n : ℕ} {q : ℝ} (hq : 1 < q)
    {ω : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hω_meas : AEMeasurable ω (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hω_pos : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), 0 < ω x ∧ ω x < ∞) :
    IsContinuousA1q n q ω ↔
      IsMuckenhouptOne (volume : Measure (EuclideanSpace ℝ (Fin n))) (fun x ↦ ω x ^ q) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hv_meas : AEMeasurable (fun x ↦ ω x ^ q) μ := hω_meas.pow_const q
  have hv_pos : ∀ᵐ x ∂μ, 0 < ω x ^ q ∧ ω x ^ q < ∞ := hω_pos.mono fun x ⟨h0, htop⟩ ↦
    ⟨ENNReal.rpow_pos h0 htop.ne, ENNReal.rpow_lt_top_of_nonneg hq0.le htop.ne⟩
  constructor
  · rintro ⟨_, _, _, C, hC⟩
    rw [isMuckenhouptOne_iff]; refine ⟨hv_meas, hv_pos, ?_⟩
    obtain ⟨D, hD_count, hD_dense⟩ :=
      TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin n))
    have hae_rat : ∀ᵐ x ∂μ, ∀ c ∈ D, ∀ r : ℚ, 0 < r → x ∈ ball c (r : ℝ) →
        (⨍⁻ y in ball c (r : ℝ), ω y ^ q ∂μ) ^ (1 / q) * (ω x)⁻¹ ≤ C := by
      rw [ae_ball_iff hD_count]; intro c _; rw [ae_all_iff]; intro r
      by_cases hr : 0 < r
      · exact ((ae_restrict_iff' measurableSet_ball).mp (hC c (Rat.cast_pos.mpr hr))).mono
          fun _ hx _ hxin ↦ hx hxin
      · exact Filter.Eventually.of_forall fun _ hpos _ ↦ absurd hpos hr
    refine ⟨(2 : ℝ≥0) ^ n * C ^ q, ?_⟩
    filter_upwards [hω_pos, hae_rat] with x ⟨hx0, hxtop⟩ hrat
    refine TauCeti.uncenteredMaximalFunction_le fun c' r' hx_in ↦ ?_
    have hr' : 0 < r' := pos_of_mem_ball hx_in; rw [Metric.mem_ball] at hx_in
    obtain ⟨c, hcc', hcD⟩ := Metric.dense_iff.mp hD_dense c' _
      (lt_min (half_pos (sub_pos.mpr hx_in)) (half_pos hr'))
    have hcc'_lt1 : dist c c' < (r' - dist x c') / 2 := lt_of_lt_of_le hcc' (min_le_left _ _)
    have hcc'_lt2 : dist c c' < r' / 2 := lt_of_lt_of_le hcc' (min_le_right _ _)
    obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn (show r' + dist c c' < 2 * r' by linarith)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith [dist_nonneg (x := c) (y := c')]
    have hsub : ball c' r' ⊆ ball c (r : ℝ) := fun y hy ↦ by
      rw [Metric.mem_ball] at hy ⊢; linarith [dist_triangle y c' c, dist_comm c' c]
    have hpow_rat : ⨍⁻ y in ball c (r : ℝ), ω y ^ q ∂μ ≤ (C : ℝ≥0∞) ^ q * ω x ^ q := by
      have hmul : (⨍⁻ y in ball c (r : ℝ), ω y ^ q ∂μ) ^ (1 / q) ≤ (C : ℝ≥0∞) * ω x := by
        calc (⨍⁻ y in ball c (r : ℝ), ω y ^ q ∂μ) ^ (1 / q)
            = ((⨍⁻ y in ball c (r : ℝ), ω y ^ q ∂μ) ^ (1 / q) * (ω x)⁻¹) * ω x := by
                rw [mul_assoc, ENNReal.inv_mul_cancel hx0.ne' hxtop.ne, mul_one]
          _ ≤ (C : ℝ≥0∞) * ω x := mul_le_mul_left
              (hrat c hcD r (Rat.cast_pos.mp hr_pos) (hsub (Metric.mem_ball.mpr hx_in))) _
      have hp := ENNReal.rpow_le_rpow hmul hq0.le
      rwa [ennreal_rpow_one_div_rpow _ hq0.ne', ENNReal.mul_rpow_of_nonneg _ _ hq0.le] at hp
    have hvol_ratio : μ (ball c (r : ℝ)) ≤ (2 : ℝ≥0∞) ^ n * μ (ball c' r') := by
      by_cases hn0_eq : n = 0
      · subst hn0_eq; simpa using measure_mono (μ := μ)
          (fun y _ ↦ by rw [Subsingleton.elim y x]; exact Metric.mem_ball.mpr hx_in :
            ball c (r : ℝ) ⊆ ball c' r')
      · have : NeZero n := ⟨hn0_eq⟩
        rw [Measure.addHaar_ball μ c hr_pos.le, Measure.addHaar_ball μ c' hr'.le]
        simp only [μ, finrank_euclideanSpace_fin, ← mul_assoc]
        refine mul_le_mul_left (α := ℝ≥0∞) ?_ _
        calc ENNReal.ofReal ((r : ℝ) ^ n) ≤ ENNReal.ofReal ((2 * r') ^ n) :=
              ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr_pos.le hr_hi.le n)
          _ = (2 : ℝ≥0∞) ^ n * ENNReal.ofReal (r' ^ n) := by
              rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg zero_le_two n),
                ENNReal.ofReal_pow zero_le_two]; norm_num
    have havg_le : ⨍⁻ y in ball c' r', ω y ^ q ∂μ ≤
        (2 : ℝ≥0∞) ^ n * ⨍⁻ y in ball c (r : ℝ), ω y ^ q ∂μ := by
      rw [setLAverage_eq]
      refine (ENNReal.div_le_div_right (lintegral_mono_set hsub) _).trans ?_
      rw [← measure_mul_setLAverage _ measure_ball_lt_top.ne]
      exact (ENNReal.div_le_div_right (mul_le_mul_left hvol_ratio _) _).trans_eq (by
        rw [mul_assoc, mul_comm (μ (ball c' r')) _, ← mul_assoc, ENNReal.mul_div_cancel_right
          (measure_ball_pos μ c' hr').ne' measure_ball_lt_top.ne])
    calc ⨍⁻ y in ball c' r', ‖ω y ^ q‖ₑ ∂μ
        = ⨍⁻ y in ball c' r', ω y ^ q ∂μ := by simp [eNorm_eq_self]
      _ ≤ (2 : ℝ≥0∞) ^ n * ((C : ℝ≥0∞) ^ q * ω x ^ q) :=
          havg_le.trans (mul_le_mul_right hpow_rat _)
      _ = (((2 : ℝ≥0) ^ n * C ^ q : ℝ≥0) : ℝ≥0∞) * ω x ^ q := by
          push_cast [ENNReal.coe_rpow_of_nonneg _ hq0.le]; ring
  · intro hM1; obtain ⟨_, _, C, hC⟩ := isMuckenhouptOne_iff.mp hM1
    refine ⟨hω_meas, hω_pos, hq, C ^ (1 / q), fun c r hr ↦ ?_⟩
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hω_pos, hC] with x ⟨hx0, hxtop⟩ hMx hxin
    have havg_le : ⨍⁻ y in ball c r, ω y ^ q ∂μ ≤ (C : ℝ≥0∞) * ω x ^ q := by
      simpa [eNorm_eq_self] using
        (TauCeti.setLAverage_le_uncenteredMaximalFunction μ (fun y ↦ ω y ^ q) hxin).trans hMx
    have hrpow := ENNReal.rpow_le_rpow havg_le (one_div_nonneg.mpr hq0.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le),
      ennreal_rpow_rpow_one_div _ hq0.ne'] at hrpow
    calc (⨍⁻ y in ball c r, ω y ^ q ∂μ) ^ (1 / q) * (ω x)⁻¹
        ≤ ((C : ℝ≥0∞) ^ (1 / q) * ω x) * (ω x)⁻¹ := mul_le_mul_left hrpow _
      _ = ((C ^ (1 / q) : ℝ≥0) : ℝ≥0∞) := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hx0.ne' hxtop.ne, mul_one,
            ENNReal.coe_rpow_of_nonneg _ (one_div_nonneg.mpr hq0.le)]

/-- **Corollary 4.2 (Continuous $\mathcal{A}(1, q_0)$ Open-Ended Interpolation)**
(`main.tex:602-616`): for $0 < \alpha < n$, $1/q_0 = 1 - \alpha / n$, and
$\omega \in \mathcal{A}(1, q_0)(\mathbb{R}^n)$, there exist $q_1 > q_0$ and
$1 < p_1 < n / \alpha$ with $1/q_1 = 1/p_1 - \alpha / n$ and
$\omega \in \mathcal{A}(p_1, q_1)(\mathbb{R}^n)$ such that for all $t \in [0, 1)$,
$1/p = t + (1 - t)/p_1$, $1/q = t/q_0 + (1 - t)/q_1$, we have
$\omega \in \mathcal{A}(p, q)(\mathbb{R}^n)$. -/
theorem corollary_4_2_continuous_A1q_interp
    {n : ℕ} {α q₀ : ℝ} (hα0 : 0 < α) (hαn : α < n) (hq₀ : 1 / q₀ = 1 - α / n)
    {ω : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hA : IsContinuousA1q n q₀ ω) :
    ∃ (p₁ q₁ : ℝ),
      1 < p₁ ∧ p₁ < (n : ℝ) / α ∧ q₀ < q₁ ∧ 1 / q₁ = 1 / p₁ - α / n ∧
      IsContinuousApq n p₁ q₁ ω ∧
      ∀ {t p q : ℝ}, 0 ≤ t → t < 1 →
        1 / p = t + (1 - t) / p₁ → 1 / q = t / q₀ + (1 - t) / q₁ →
        IsContinuousApq n p q ω := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  obtain ⟨hω_meas, hω_pos, hq₀_gt, hC₀⟩ := hA
  have hn0 : (0 : ℝ) < (n : ℝ) := hα0.trans hαn
  have hq₀0 : 0 < q₀ := zero_lt_one.trans hq₀_gt
  have hM1 : IsMuckenhouptOne μ (fun x ↦ ω x ^ q₀) :=
    (isContinuousA1q_iff_isMuckenhouptOne hq₀_gt hω_meas hω_pos).mp
      ⟨hω_meas, hω_pos, hq₀_gt, hC₀⟩
  obtain ⟨ε, hε, hM1_eps⟩ := hM1.exists_rpow_isMuckenhouptOne
  set q₁ : ℝ := q₀ * (1 + ε)
  have hq₁_gt_q₀ : q₀ < q₁ := lt_mul_of_one_lt_right hq₀0 (by linarith)
  have hq₁0 : 0 < q₁ := hq₀0.trans hq₁_gt_q₀
  have h1q₁_lt : 1 / q₁ < 1 / q₀ := by
    rw [one_div, one_div]; exact inv_strictAnti₀ hq₀0 hq₁_gt_q₀
  set p₁ : ℝ := 1 / (1 / q₁ + α / n)
  have h1p₁ : 1 / p₁ = 1 / q₁ + α / n := one_div_one_div _
  have h1q₁ : 1 / q₁ = 1 / p₁ - α / n := by linarith
  have hp₁_gt : 1 < p₁ := one_lt_one_div (by positivity) (by linarith)
  have hp₁0 : 0 < p₁ := zero_lt_one.trans hp₁_gt
  have hp₁_lt : p₁ < (n : ℝ) / α := by
    have hαp₁ : α / n < 1 / p₁ := by rw [h1p₁]; linarith [one_div_pos.mpr hq₁0]
    rw [lt_div_iff₀ hα0, mul_comm]; have := (div_lt_div_iff₀ hn0 hp₁0).mp hαp₁; linarith
  have hM1_q₁ : IsMuckenhouptOne μ (fun x ↦ ω x ^ q₁) :=
    isMuckenhouptOne_congr_ae hM1_eps
      (.of_forall fun x ↦ (ENNReal.rpow_mul (ω x) q₀ (1 + ε)).symm)
  have hInterp : ∀ {t p q : ℝ}, 0 ≤ t → t < 1 →
      1 / p = t + (1 - t) / p₁ → 1 / q = t / q₀ + (1 - t) / q₁ →
      IsContinuousApq n p q ω := by
    intro t p q ht0 ht1 h1p h1q
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hp₁_inv_lt : 1 / p₁ < 1 := by rw [one_div]; exact inv_lt_one_of_one_lt₀ hp₁_gt
    have h1p_lt : 1 / p < 1 := by
      have := mul_lt_mul_of_pos_left hp₁_inv_lt h1t
      linarith [show 1 / p = t + (1 - t) * (1 / p₁) by rw [h1p]; ring]
    have h1p_pos : 0 < 1 / p := by
      rw [h1p]; exact add_pos_of_nonneg_of_pos ht0 (div_pos h1t hp₁0)
    have hp_gt : 1 < p := by rw [← one_div_one_div p]; exact one_lt_one_div h1p_pos h1p_lt
    have h1q₀_lt : 1 / q₀ < 1 := by linarith [div_pos hα0 hn0]
    have h1q_lt : 1 / q < 1 := by
      have := mul_le_mul_of_nonneg_left h1q₀_lt.le ht0
      have := mul_lt_mul_of_pos_left (h1q₁_lt.trans h1q₀_lt) h1t
      linarith [show 1 / q = t * (1 / q₀) + (1 - t) * (1 / q₁) by rw [h1q]; ring]
    have h1q_pos : 0 < 1 / q := by
      rw [h1q]; exact add_pos_of_nonneg_of_pos (div_nonneg ht0 hq₀0.le) (div_pos h1t hq₁0)
    have hq_gt : 1 < q := by rw [← one_div_one_div q]; exact one_lt_one_div h1q_pos h1q_lt
    have hq0 : 0 < q := zero_lt_one.trans hq_gt
    have hs_gt : 1 < 1 + q / (p / (p - 1)) := by
      have : 0 < q / (p / (p - 1)) :=
        div_pos hq0 (div_pos (zero_lt_one.trans hp_gt) (sub_pos.mpr hp_gt))
      linarith
    set θ : ℝ := t * q / q₀
    have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
    have h1θ_eq : 1 - θ = (1 - t) * q / q₁ := by
      have h1 : 1 = q * (t / q₀ + (1 - t) / q₁) := by rw [← h1q, mul_one_div_cancel hq0.ne']
      dsimp [θ]
      linarith [show q * (t / q₀ + (1 - t) / q₁) = t * q / q₀ + (1 - t) * q / q₁ by ring]
    have hθ1 : θ ≤ 1 := by
      have hnonneg : 0 ≤ 1 - θ := by
        rw [h1θ_eq]
        exact div_nonneg (mul_nonneg h1t.le hq0.le) hq₁0.le
      linarith
    refine ⟨hω_meas, hω_pos, hp_gt, hq_gt,
      ((hM1.isMuckenhouptWeight hs_gt).rpow_mul_rpow
        (hM1_q₁.isMuckenhouptWeight hs_gt) hs_gt hθ0 hθ1).congr_ae
        (hω_pos.mono fun x ⟨hx0, hxtop⟩ ↦ ?_)⟩
    dsimp only; rw [← ENNReal.rpow_mul (ω x) q₀ θ, ← ENNReal.rpow_mul (ω x) q₁ (1 - θ),
      ← ENNReal.rpow_add _ _ hx0.ne' hxtop.ne]; congr 1
    have h1 : q * (t / q₀ + (1 - t) / q₁) = 1 := by rw [← h1q, mul_one_div_cancel hq0.ne']
    rw [h1θ_eq]; dsimp [θ]
    linarith [show q₀ * (t * q / q₀) = t * q by field_simp [hq₀0.ne'],
      show q₁ * ((1 - t) * q / q₁) = (1 - t) * q by field_simp [hq₁0.ne'],
      show q * (t / q₀ + (1 - t) / q₁) = t * q / q₀ + (1 - t) * q / q₁ by ring]
  exact ⟨p₁, q₁, hp₁_gt, hp₁_lt, hq₁_gt_q₀, h1q₁,
    hInterp (le_refl 0) zero_lt_one (by simp) (by simp), @hInterp⟩

/-- Weighted strong-type `(p, q)` boundedness of `fractionalMaximalFunction` on $\mathbb{R}^n$
for $\omega \in \mathcal{A}(p, q)(\mathbb{R}^n)$ ($0 < \alpha < n$, $1 < p < n / \alpha$,
$1/q = 1/p - \alpha / n$), proved via Hedberg–Muckenhoupt–Wheeden domination and
`IsDoublingMeasureWith.lintegral_rpow_uncenteredMaximalFunction_ennreal_le`. -/
theorem continuousFractionalMaximal_weighted_strong_pq
    {n : ℕ} {α p q : ℝ} (hα0 : 0 < α) (hαn : α < n) (hp1 : 1 < p) (hpα : p < (n : ℝ) / α)
    (hq : 1 / q = 1 / p - α / n) {ω : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hA : IsContinuousApq n p q ω) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      eLpNorm (fractionalMaximalFunction (volume : Measure (EuclideanSpace ℝ (Fin n))) α f)
        (ENNReal.ofReal q)
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity (fun x ↦ ω x ^ q)) ≤
      C * eLpNorm f (ENNReal.ofReal p)
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity (fun x ↦ ω x ^ p)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := volume
  obtain ⟨hω_meas, hω_pos, _, hq1, hv_Ap⟩ := hA
  have hn0 : (0 : ℝ) < (n : ℝ) := hα0.trans hαn
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hαn_pos : 0 < α / n := div_pos hα0 hn0
  have hαn_eq : α / n = 1 / p - 1 / q := by linarith
  let v : E → ℝ≥0∞ := fun x ↦ ω x ^ q
  have hv_meas : AEMeasurable v μ := hω_meas.pow_const q
  let ν : Measure E := μ.withDensity v
  let s : ℝ := 1 + q / (p / (p - 1))
  have hs1 : 1 < s := by
    have : 0 < q / (p / (p - 1)) := div_pos hq0 (div_pos hp0 (sub_pos.mpr hp1))
    dsimp [s]; linarith
  obtain ⟨s₀, hs₀1, hs₀_lt, hv_s₀⟩ := hv_Ap.exists_lt_isMuckenhouptWeight hs1
  let δ : ℝ := min ((p - 1) / 2) ((s - s₀) * (p - 1) / (q * (1 + q)))
  have hδ_pos : 0 < δ := by positivity
  set r : ℝ := 1 + δ
  have hr1 : 1 < r := by linarith
  have hr_lt_p : r < p := by have : δ ≤ (p - 1) / 2 := min_le_left _ _; linarith
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hpr_pos : 0 < p - r := sub_pos.mpr hr_lt_p
  let s_r : ℝ := 1 + q * (p - r) / (p + q * (r - 1))
  have hs_r_ge : s₀ ≤ s_r := by
    have h1 : s - s_r = q * (p + p * q - q) * δ / (p * (p + q * δ)) := by
      dsimp [s, s_r, r]; rw [div_div_eq_mul_div, show 1 + δ - 1 = δ by ring]
      field_simp [hp0.ne', (by positivity : p + q * δ ≠ 0)]; ring
    have h2 : q * (p + p * q - q) * δ / (p * (p + q * δ)) ≤
        q * (p * (1 + q)) * δ / (p * (p - 1)) := div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hq0.le) hδ_pos.le)
      (by positivity) (mul_le_mul_of_nonneg_left (by linarith [mul_pos hq0 hδ_pos]) hp0.le)
    have h3 : q * (p * (1 + q)) * δ / (p * (p - 1)) ≤ s - s₀ := by
      rw [show q * (p * (1 + q)) * δ / (p * (p - 1)) = q * (1 + q) * δ / (p - 1) by
        field_simp [hp0.ne', (sub_pos.mpr hp1).ne'], div_le_iff₀ (sub_pos.mpr hp1)]
      have hmin : δ ≤ (s - s₀) * (p - 1) / (q * (1 + q)) := min_le_right _ _
      have hq1q : 0 < q * (1 + q) := by positivity
      have hmul := (le_div_iff₀ hq1q).mp hmin
      linarith
    linarith
  have hs_r1 : 1 < s_r := hs₀1.trans_le hs_r_ge
  have hv_sr : IsMuckenhouptWeight μ s_r v := hv_s₀.mono_exponent hs₀1 hs_r_ge
  set κ : ℝ≥0 := (muckenhouptConst μ s_r v).toNNReal
  have hκ_ge : muckenhouptConst μ s_r v ≤ κ := by rw [ENNReal.coe_toNNReal hv_sr.2.2.ne]
  have hD_μ : IsDoublingMeasureWith ((2 : ℝ≥0) ^ n) μ := fun x ρ hρ ↦ by
    have : NeZero n := ⟨by rintro rfl; norm_num at hn0⟩
    rw [Measure.addHaar_closedBall μ x (by positivity : 0 ≤ 2 * ρ),
      Measure.addHaar_closedBall μ x hρ.le]
    simp only [μ, E, finrank_euclideanSpace_fin]
    have heq : ENNReal.ofReal ((2 * ρ) ^ n) * volume (ball (0 : E) 1) =
        (((2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) *
          (ENNReal.ofReal (ρ ^ n) * volume (ball (0 : E) 1)) := by
      rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg zero_le_two n), ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat]; push_cast; ring
    exact heq.le
  have hball_μ : ∀ (x : E) {ρ : ℝ}, 0 < ρ → 0 < μ (ball x ρ) ∧ μ (ball x ρ) < ∞ :=
    fun x {ρ} hρ ↦ ⟨measure_ball_pos μ x hρ, measure_ball_lt_top⟩
  have hD_ν : IsDoublingMeasureWith
      ((muckenhouptConst μ s₀ v).toNNReal * ((2 : ℝ≥0) ^ n) ^ (3 * s₀)) ν :=
    hv_s₀.isDoublingMeasureWith_withDensity hD_μ hball_μ hs₀1
  have hball_ν : ∀ (x : E) {ρ : ℝ}, 0 < ρ → 0 < ν (ball x ρ) ∧ ν (ball x ρ) < ∞ :=
    fun x {ρ} hρ ↦ ⟨hv_s₀.withDensity_ball_pos (measure_ball_pos μ x hρ),
      hv_s₀.withDensity_ball_lt_top hs₀1 hρ measure_ball_lt_top⟩
  obtain ⟨K_ν, _, _, hK_ν⟩ :=
    exists_lintegral_rpow_uncenteredMaximalFunction_withDensity_le (F := ℝ≥0∞) hD_ν hball_ν hr1
  have hK_ν_bound : ∀ g : E → ℝ≥0∞, AEMeasurable g ν →
      ∫⁻ x, TauCeti.uncenteredMaximalFunction ν g x ^ r ∂ν ≤
        (K_ν 1 : ℝ≥0∞) ^ r * ∫⁻ x, g x ^ r ∂ν := by
    intro g hg
    have hk1 : muckenhouptConst ν r (fun _ : E ↦ (1 : ℝ≥0∞)) ≤ (1 : ℝ≥0) := by
      rw [muckenhouptConst_le_iff]; intro c ρ hρ
      simp [setLAverage_eq, ENNReal.div_self (hball_ν c hρ).1.ne' (hball_ν c hρ).2.ne]
    simpa [withDensity_one] using hK_ν
      (isMuckenhouptWeight_const ν hr1 zero_lt_one ENNReal.one_lt_top)
      hk1 (f := g) (by simpa [eNorm_eq_self] using hg)
  let c_ball : ℝ≥0∞ := (μ (ball (0 : E) 1)) ^ (-(α / n))
  have hc_ball_top : c_ball ≠ ∞ := by
    dsimp [c_ball]; rw [ENNReal.rpow_neg]
    exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos (measure_ball_pos μ 0 one_pos)
      measure_ball_lt_top.ne).ne'
  let C_pt : ℝ≥0∞ := c_ball * (κ : ℝ≥0∞) ^ (r / q + 1)
  have hC_pt_top : C_pt ≠ ∞ := ENNReal.mul_ne_top hc_ball_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
  let C_tot : ℝ≥0∞ := C_pt * (K_ν 1 : ℝ≥0∞) ^ (r / q) + 1
  have hC_tot_top : C_tot ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top hC_pt_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top), ENNReal.one_ne_top⟩
  refine ⟨C_tot.toNNReal,
    ENNReal.toNNReal_pos (zero_lt_one.trans_le le_add_self).ne' hC_tot_top, fun f ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hC_tot_top]
  by_cases hfm : AEStronglyMeasurable f (μ.withDensity (fun x ↦ ω x ^ p))
  · have hfm_μ : AEStronglyMeasurable f μ := hfm.mono_ac <| Measure.AbsolutelyContinuous.mk
      fun S hSm hS0 ↦ by
        rw [withDensity_apply _ hSm,
          lintegral_eq_zero_iff' ((hω_meas.pow_const p).restrict)] at hS0
        have h0_S : ∀ᵐ x ∂μ.restrict S, False := by
          filter_upwards [hS0, ae_restrict_of_ae hω_pos] with x hx0 ⟨hx0', hxtop⟩
          exact (ENNReal.rpow_pos hx0' hxtop.ne).ne' hx0
        simpa [Measure.restrict_apply_univ] using h0_S
    let g : E → ℝ≥0∞ := fun y ↦ ‖f y‖ₑ ^ (p / r) * ω y ^ ((p - q) / r)
    have hg_meas_ν : AEMeasurable g ν :=
      ((hfm_μ.eNorm.pow_const _).mul (hω_meas.pow_const _)).mono_ac
        (withDensity_absolutelyContinuous μ v)
    let LpP : ℝ≥0∞ := ∫⁻ y, ‖f y‖ₑ ^ p * ω y ^ p ∂μ
    have hg_r_eq : ∫⁻ y, g y ^ r ∂ν = LpP := by
      rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hv_meas
        (hv_Ap.2.1.mono fun _ s ↦ s.2)]
      refine lintegral_congr_ae (hω_pos.mono fun y ⟨hy0, hytop⟩ ↦ ?_); dsimp [g, v]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        div_mul_cancel₀ _ hr0.ne', div_mul_cancel₀ _ hr0.ne', mul_comm (ω y ^ q) _, mul_assoc,
        ← ENNReal.rpow_add _ _ hy0.ne' hytop.ne, sub_add_cancel]
    have hLp_norm : eLpNorm f (ENNReal.ofReal p) (μ.withDensity (fun x ↦ ω x ^ p)) =
        LpP ^ (1 / p) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
          (ENNReal.ofReal_eq_zero.not.mpr (not_le_of_gt hp0)) ENNReal.ofReal_ne_top hfm,
        ENNReal.toReal_ofReal hp0.le,
        lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ (hω_meas.pow_const p)
          (hω_pos.mono fun _ s ↦ ENNReal.rpow_lt_top_of_nonneg hp0.le s.2.ne)]
      congr 1; exact lintegral_congr_ae (.of_forall fun y ↦ by simp [mul_comm])
    have hpt : ∀ x : E, fractionalMaximalFunction μ α f x ≤
        C_pt * LpP ^ (α / n) * TauCeti.uncenteredMaximalFunction ν g x ^ (r / q) := by
      intro x; refine fractionalMaximalFunction_le fun ρ hρ ↦ ?_
      let B : Set E := ball x ρ
      have hB_pos : 0 < μ B := measure_ball_pos μ x hρ
      have hB_top : μ B < ∞ := measure_ball_lt_top
      have hνB_pos : 0 < ν B := (hball_ν x hρ).1
      have hνB_top : ν B < ∞ := (hball_ν x hρ).2
      let ptilde : ℝ := p / r
      let qtilde : ℝ := p / (p - r)
      have hpt_conj : ptilde.HolderConjugate qtilde := by
        rw [Real.holderConjugate_iff]; refine ⟨(one_lt_div hr0).mpr hr_lt_p, ?_⟩
        dsimp [ptilde, qtilde]; field_simp [hp0.ne', hr0.ne', hpr_pos.ne']; ring
      let ϕ₁ : E → ℝ≥0∞ := fun y ↦ (g y * v y) ^ (r / p)
      let ϕ₂ : E → ℝ≥0∞ := fun y ↦ ω y ^ (-(p + q * (r - 1)) / p)
      have hf_eq : ∀ᵐ y ∂(μ.restrict B), ‖f y‖ₑ = ϕ₁ y * ϕ₂ y := by
        refine (ae_restrict_of_ae hω_pos).mono fun y ⟨hy0, hytop⟩ ↦ ?_
        calc ‖f y‖ₑ = ‖f y‖ₑ ^ (1 : ℝ) * ω y ^ (0 : ℝ) := by
              rw [ENNReal.rpow_one, ENNReal.rpow_zero, mul_one]
          _ = ‖f y‖ₑ ^ (p / r * (r / p)) * (ω y ^ ((p - q) / r * (r / p)) *
                (ω y ^ (q * (r / p)) * ω y ^ (-(p + q * (r - 1)) / p))) := by
              rw [← ENNReal.rpow_add _ _ hy0.ne' hytop.ne,
                ← ENNReal.rpow_add _ _ hy0.ne' hytop.ne]
              congr 2 <;> field_simp [hr0.ne', hp0.ne']; ring
          _ = ϕ₁ y * ϕ₂ y := by
              dsimp [ϕ₁, ϕ₂, g, v]
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; ring
      have hholder : ∫⁻ y in B, ‖f y‖ₑ ∂μ ≤
          (∫⁻ y in B, ϕ₁ y ^ ptilde ∂μ) ^ (1 / ptilde) *
            (∫⁻ y in B, ϕ₂ y ^ qtilde ∂μ) ^ (1 / qtilde) := by
        rw [lintegral_congr_ae hf_eq]
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict B) hpt_conj
          ((((hfm_μ.eNorm.pow_const _).mul (hω_meas.pow_const _)).restrict.mul
            hv_meas.restrict).pow_const _) ((hω_meas.restrict).pow_const _)
      have hI₁ : ∫⁻ y in B, ϕ₁ y ^ ptilde ∂μ = ∫⁻ y in B, g y ∂ν := by
        dsimp [B]; symm
        rw [← lintegral_indicator measurableSet_ball,
          lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hv_meas
            (hv_Ap.2.1.mono fun _ s ↦ s.2),
          show ∫⁻ a, (v * (ball x ρ).indicator g) a ∂μ =
              ∫⁻ a, (ball x ρ).indicator (fun y ↦ g y * v y) a ∂μ from lintegral_congr_ae
            (.of_forall fun y ↦ by
              simp only [Pi.mul_apply]; by_cases hy : y ∈ ball x ρ <;> simp [hy, mul_comm]),
          lintegral_indicator measurableSet_ball]
        refine setLIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
        dsimp [ϕ₁, ptilde]
        rw [← ENNReal.rpow_mul, show r / p * (p / r) = 1 by field_simp [hr0.ne', hp0.ne'],
          ENNReal.rpow_one, mul_comm]
      have hI₂ : ∫⁻ y in B, ϕ₂ y ^ qtilde ∂μ = ∫⁻ y in B, v y ^ (-(1 / (s_r - 1))) ∂μ := by
        refine setLIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
        dsimp [ϕ₂, qtilde, v]; rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; congr 1
        have hs_sub : s_r - 1 = q * (p - r) / (p + q * (r - 1)) := by dsimp [s_r]; ring
        have hden_ne : p + q * (r - 1) ≠ 0 := by positivity
        rw [hs_sub]; field_simp [hp0.ne', hpr_pos.ne', hq0.ne', hden_ne]
      rw [hI₁, hI₂, show (1 / ptilde : ℝ) = r / p by dsimp [ptilde]; field_simp [hp0.ne', hr0.ne'],
        show (1 / qtilde : ℝ) = 1 - r / p by
          dsimp [qtilde]; field_simp [hp0.ne', hpr_pos.ne']] at hholder
      have hgB_le_LpP : ∫⁻ y in B, g y ∂ν ≤ LpP ^ (1 / r) * ν B ^ (1 - 1 / r) := by
        have hr_conj : r.HolderConjugate (r / (r - 1)) :=
          (Real.holderConjugate_iff_eq_conjExponent hr1).mpr rfl
        have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (ν.restrict B) hr_conj
          (hg_meas_ν.restrict) (aemeasurable_const : AEMeasurable (fun _ : E ↦ (1 : ℝ≥0∞)) _)
        simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, setLIntegral_one] at hh
        have hinv : (r / (r - 1))⁻¹ = 1 - 1 / r := by
          have := hr_conj.inv_add_inv_eq_one; rw [one_div]; linarith
        rw [one_div (r / (r - 1)), hinv] at hh
        exact hh.trans (mul_le_mul_left
          (ENNReal.rpow_le_rpow ((setLIntegral_le_lintegral B _).trans_eq hg_r_eq)
            (by positivity)) _)
      let β : ℝ := (1 - r / p) / (s_r - 1)
      have hβ_eq : β = (r - 1) * (α / n) + r / q := by
        have hs_sub : s_r - 1 = q * (p - r) / (p + q * (r - 1)) := by dsimp [s_r]; ring
        have hden_ne : p + q * (r - 1) ≠ 0 := by positivity
        dsimp [β]; rw [hs_sub, hαn_eq]; field_simp [hp0.ne', hq0.ne', hpr_pos.ne', hden_ne]; ring
      have hβ_pos : 0 < β := by rw [hβ_eq]; positivity
      have hsplit_g : (∫⁻ y in B, g y ∂ν) ^ (r / p) ≤
          LpP ^ (α / n) * ν B ^ β * TauCeti.uncenteredMaximalFunction ν g x ^ (r / q) := by
        have hexp_split : r / p = r * (α / n) + r / q := by
          have : r / p - r / q = r * (1 / p - 1 / q) := by ring
          rw [← hαn_eq] at this; linarith
        have havg_g : ∫⁻ y in B, g y ∂ν ≤ ν B * TauCeti.uncenteredMaximalFunction ν g x := by
          rw [← measure_mul_setLAverage g hνB_top.ne]
          have hmem : x ∈ ball x ρ := Metric.mem_ball_self hρ
          have havg_le : ⨍⁻ z in ball x ρ, g z ∂ν ≤ TauCeti.uncenteredMaximalFunction ν g x := by
            simpa [eNorm_eq_self] using
              TauCeti.setLAverage_le_uncenteredMaximalFunction (x := x) (y := x) (r := ρ) ν g hmem
          exact mul_le_mul_right havg_le _
        have h1 : (∫⁻ y in B, g y ∂ν) ^ (r * (α / n)) ≤
            LpP ^ (α / n) * ν B ^ ((r - 1) * (α / n)) :=
          (ENNReal.rpow_le_rpow hgB_le_LpP (by positivity)).trans_eq (by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
              show (1 / r) * (r * (α / n)) = α / n by field_simp [hr0.ne'],
              show (1 - 1 / r) * (r * (α / n)) = (r - 1) * (α / n) by field_simp [hr0.ne']])
        have h2 : (∫⁻ y in B, g y ∂ν) ^ (r / q) ≤
            ν B ^ (r / q) * TauCeti.uncenteredMaximalFunction ν g x ^ (r / q) :=
          (ENNReal.rpow_le_rpow havg_g (by positivity)).trans_eq
            (ENNReal.mul_rpow_of_nonneg _ _ (by positivity))
        calc (∫⁻ y in B, g y ∂ν) ^ (r / p)
            = (∫⁻ y in B, g y ∂ν) ^ (r * (α / n)) * (∫⁻ y in B, g y ∂ν) ^ (r / q) := by
              rw [hexp_split, ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
          _ ≤ (LpP ^ (α / n) * ν B ^ ((r - 1) * (α / n))) *
                (ν B ^ (r / q) * TauCeti.uncenteredMaximalFunction ν g x ^ (r / q)) :=
              mul_le_mul' h1 h2
          _ = LpP ^ (α / n) * ν B ^ β * TauCeti.uncenteredMaximalFunction ν g x ^ (r / q) := by
              rw [show (LpP ^ (α / n) * ν B ^ ((r - 1) * (α / n))) *
                  (ν B ^ (r / q) * TauCeti.uncenteredMaximalFunction ν g x ^ (r / q)) =
                  LpP ^ (α / n) * (ν B ^ ((r - 1) * (α / n)) * ν B ^ (r / q)) *
                  TauCeti.uncenteredMaximalFunction ν g x ^ (r / q) by ring,
                ← ENNReal.rpow_add _ _ hνB_pos.ne' hνB_top.ne, ← hβ_eq]
      have hAp_pow : (ν B / μ B) ^ β *
          ((∫⁻ y in B, v y ^ (-(1 / (s_r - 1))) ∂μ) / μ B) ^ (1 - r / p) ≤
          (κ : ℝ≥0∞) ^ (r / q + 1) := by
        rw [show (ν B / μ B) ^ β *
            ((∫⁻ y in B, v y ^ (-(1 / (s_r - 1))) ∂μ) / μ B) ^ (1 - r / p) =
            ((⨍⁻ y in B, v y ∂μ) *
              (⨍⁻ y in B, v y ^ (-(1 / (s_r - 1))) ∂μ) ^ (s_r - 1)) ^ β by
          rw [setLAverage_eq, setLAverage_eq, withDensity_apply v measurableSet_ball,
            ENNReal.mul_rpow_of_nonneg _ _ hβ_pos.le, ← ENNReal.rpow_mul,
            show (s_r - 1) * β = 1 - r / p by
              dsimp [β]; exact mul_div_cancel₀ _ (sub_pos.mpr hs_r1).ne']]
        have hβ_le : β ≤ r / q + 1 := by
          have : (r - 1) * (α / n) ≤ p * (1 / p) :=
            mul_le_mul (by linarith) (by linarith [one_div_pos.mpr hq0]) hαn_pos.le hp0.le
          rw [mul_one_div_cancel hp0.ne'] at this; linarith [hβ_eq]
        have hκ1 : (1 : ℝ≥0∞) ≤ κ := by
          rw [← ENNReal.coe_one, ENNReal.coe_le_coe]
          simpa [κ] using (ENNReal.toNNReal_le_toNNReal ENNReal.one_ne_top hv_sr.2.2.ne).mpr
            (one_le_muckenhouptConst hs_r1 hv_meas hρ hB_pos hB_top
              (ae_restrict_of_ae hv_Ap.2.1))
        exact (ENNReal.rpow_le_rpow
          ((mul_rpow_setLAverage_le_muckenhouptConst μ s_r v x hρ).trans hκ_ge)
          hβ_pos.le).trans (ENNReal.rpow_le_rpow_of_exponent_le hκ1 hβ_le)
      have hρ_eq : ENNReal.ofReal (ρ ^ α) = c_ball * μ B ^ (α / n) := by
        have : NeZero n := ⟨by rintro rfl; norm_num at hn0⟩
        have hvB : μ B = μ (ball (0 : E) 1) * ENNReal.ofReal (ρ ^ n) := by
          simpa [B, μ, E, mul_comm] using Measure.addHaar_ball μ x hρ.le
        have hpow : ρ ^ α = (ρ ^ n) ^ (α / n) := by
          rw [← Real.rpow_natCast ρ n, ← Real.rpow_mul hρ.le]; congr 1; field_simp [hn0.ne']
        rw [hvB, ENNReal.mul_rpow_of_nonneg _ _ hαn_pos.le, ← mul_assoc,
          ← ENNReal.rpow_add _ _ (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne,
          neg_add_cancel, ENNReal.rpow_zero, one_mul, hpow,
          ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hρ.le n) hαn_pos.le]
      have hμ_cancel : μ B ^ (α / n) * (μ B)⁻¹ * μ B ^ β * μ B ^ (1 - r / p) = 1 := by
        rw [← ENNReal.rpow_neg_one (μ B), ← ENNReal.rpow_add _ _ hB_pos.ne' hB_top.ne,
          ← ENNReal.rpow_add _ _ hB_pos.ne' hB_top.ne, ← ENNReal.rpow_add _ _ hB_pos.ne' hB_top.ne,
          show α / n + (-1) + β + (1 - r / p) = 0 by rw [hβ_eq, hαn_eq]; ring, ENNReal.rpow_zero]
      have hdiv_pow : ∀ {a : ℝ≥0∞} {e : ℝ}, 0 ≤ e → a ^ e = (a / μ B) ^ e * μ B ^ e := fun he ↦ by
        rw [ENNReal.div_eq_inv_mul, mul_comm (μ B)⁻¹, ENNReal.mul_rpow_of_nonneg _ _ he,
          ENNReal.inv_rpow, ← ENNReal.rpow_neg, mul_assoc,
          ← ENNReal.rpow_add _ _ hB_pos.ne' hB_top.ne, neg_add_cancel, ENNReal.rpow_zero, mul_one]
      have h1rp_nonneg : 0 ≤ 1 - r / p := by
        have : r / p ≤ 1 := (div_le_one hp0).mpr hr_lt_p.le; linarith
      rw [setLAverage_eq, ENNReal.div_eq_inv_mul, hρ_eq]
      calc (c_ball * μ B ^ (α / n)) * ((μ B)⁻¹ * ∫⁻ y in B, ‖f y‖ₑ ∂μ)
          ≤ (c_ball * μ B ^ (α / n)) * ((μ B)⁻¹ *
              ((LpP ^ (α / n) * ν B ^ β * TauCeti.uncenteredMaximalFunction ν g x ^ (r / q)) *
                (∫⁻ y in B, v y ^ (-(1 / (s_r - 1))) ∂μ) ^ (1 - r / p))) :=
            mul_le_mul_right (mul_le_mul_right (hholder.trans (mul_le_mul_left hsplit_g _)) _) _
        _ = c_ball * (μ B ^ (α / n) * (μ B)⁻¹ * μ B ^ β * μ B ^ (1 - r / p)) *
              ((ν B / μ B) ^ β * ((∫⁻ y in B, v y ^ (-(1 / (s_r - 1))) ∂μ) / μ B) ^ (1 - r / p)) *
              LpP ^ (α / n) * TauCeti.uncenteredMaximalFunction ν g x ^ (r / q) := by
            rw [hdiv_pow hβ_pos.le, hdiv_pow h1rp_nonneg]; ring
        _ ≤ C_pt * LpP ^ (α / n) * TauCeti.uncenteredMaximalFunction ν g x ^ (r / q) := by
            rw [hμ_cancel, mul_one]
            exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_right hAp_pow _) _) _
    have hq_int : ∫⁻ x, fractionalMaximalFunction μ α f x ^ q ∂ν ≤ (C_tot * LpP ^ (1 / p)) ^ q := by
      by_cases htop : LpP = ∞
      · rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0),
          ENNReal.mul_top (zero_lt_one.trans_le le_add_self).ne', ENNReal.top_rpow_of_pos hq0]
        exact le_top
      have h1 : ∀ x : E, fractionalMaximalFunction μ α f x ^ q ≤
          (C_pt ^ q * LpP ^ (q * (α / n))) * TauCeti.uncenteredMaximalFunction ν g x ^ r :=
        fun x ↦ (ENNReal.rpow_le_rpow (hpt x) hq0.le).trans_eq (by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm (α / n) q,
            div_mul_cancel₀ _ hq0.ne'])
      calc ∫⁻ x, fractionalMaximalFunction μ α f x ^ q ∂ν
          ≤ (C_pt ^ q * LpP ^ (q * (α / n))) *
              ∫⁻ x, TauCeti.uncenteredMaximalFunction ν g x ^ r ∂ν :=
            (lintegral_mono h1).trans_eq (lintegral_const_mul' _ _
              (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le hC_pt_top)
                (ENNReal.rpow_ne_top_of_nonneg (by positivity) htop)))
        _ ≤ (C_pt ^ q * LpP ^ (q * (α / n))) * ((K_ν 1 : ℝ≥0∞) ^ r * LpP) :=
            mul_le_mul_right ((hK_ν_bound g hg_meas_ν).trans_eq (by rw [hg_r_eq])) _
        _ ≤ (C_tot * LpP ^ (1 / p)) ^ q := by
            rcases eq_or_ne LpP 0 with h0 | h0
            · simp [h0, ENNReal.zero_rpow_of_pos (mul_pos hq0 hαn_pos)]
            · have hexp_qp : q * (α / n) + 1 = q / p := by
                rw [hαn_eq]; field_simp [hq0.ne', hp0.ne']; ring
              have hC_pow : (C_pt * (K_ν 1 : ℝ≥0∞) ^ (r / q)) ^ q =
                  C_pt ^ q * (K_ν 1 : ℝ≥0∞) ^ r := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
                  div_mul_cancel₀ _ hq0.ne']
              have hpow_lp : LpP ^ (q * (α / n)) * LpP = LpP ^ (q / p) := by
                rw [show LpP ^ (q * (α / n)) * LpP = LpP ^ (q * (α / n)) * LpP ^ (1 : ℝ) by
                    rw [ENNReal.rpow_one],
                  ← ENNReal.rpow_add _ _ h0 htop, hexp_qp]
              calc (C_pt ^ q * LpP ^ (q * (α / n))) * ((K_ν 1 : ℝ≥0∞) ^ r * LpP)
                  = (C_pt * (K_ν 1 : ℝ≥0∞) ^ (r / q)) ^ q *
                      (LpP ^ (q * (α / n)) * LpP) := by rw [hC_pow]; ring
                _ ≤ C_tot ^ q * LpP ^ (q / p) := by
                    rw [hpow_lp]; exact mul_le_mul_left (ENNReal.rpow_le_rpow le_self_add hq0.le) _
                _ = (C_tot * LpP ^ (1 / p)) ^ q := by
                    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
                      show (1 / p) * q = q / p by ring]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_eq_zero.not.mpr (not_le_of_gt hq0))
        ENNReal.ofReal_ne_top
        (measurable_fractionalMaximalFunction μ α f).aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le, hLp_norm]
    have hrpow := ENNReal.rpow_le_rpow hq_int (one_div_nonneg.mpr hq0.le)
    rwa [ennreal_rpow_rpow_one_div _ hq0.ne'] at hrpow
  · rw [eLpNorm_of_not_aestronglyMeasurable hfm,
      ENNReal.mul_top (zero_lt_one.trans_le le_add_self).ne']; exact le_top

/-- **Corollary 4.2 (Continuous Fractional Maximal Interpolation)**
(`main.tex:602-616`): for $0 < \alpha < n$, $1/q_0 = 1 - \alpha / n$, and
$\omega \in \mathcal{A}(1, q_0)(\mathbb{R}^n)$, there exist $q_1 > q_0$ and
$1 < p_1 < n / \alpha$ with $1/q_1 = 1/p_1 - \alpha / n$ and
$\omega \in \mathcal{A}(p_1, q_1)(\mathbb{R}^n)$ such that for every $t \in [0, 1)$, setting
$1/p = t + (1 - t)/p_1$ and $1/q = t/q_0 + (1 - t)/q_1$, `fractionalMaximalFunction` is bounded
from $L^p_{\omega^p}(\mathbb{R}^n)$ to $L^q_{\omega^q}(\mathbb{R}^n)$. Note that the constant
$C > 0$ depends on $(t, p, q)$ (diverging as $t \to 1^-$ where $p \to 1^+$). -/
theorem corollary_4_2_continuous_fractionalMaximal_interp
    {n : ℕ} {α q₀ : ℝ} (hα0 : 0 < α) (hαn : α < n) (hq₀ : 1 / q₀ = 1 - α / n)
    {ω : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hA : IsContinuousA1q n q₀ ω) :
    ∃ (p₁ q₁ : ℝ),
      1 < p₁ ∧ p₁ < (n : ℝ) / α ∧ q₀ < q₁ ∧ 1 / q₁ = 1 / p₁ - α / n ∧
      IsContinuousApq n p₁ q₁ ω ∧
      ∀ {t p q : ℝ}, 0 ≤ t → t < 1 →
        1 / p = t + (1 - t) / p₁ → 1 / q = t / q₀ + (1 - t) / q₁ →
        ∃ C : ℝ≥0, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
          eLpNorm (fractionalMaximalFunction (volume : Measure (EuclideanSpace ℝ (Fin n))) α f)
            (ENNReal.ofReal q)
            ((volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity (fun x ↦ ω x ^ q)) ≤
          C * eLpNorm f (ENNReal.ofReal p)
            ((volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity (fun x ↦ ω x ^ p)) := by
  obtain ⟨p₁, q₁, hp₁_gt, hp₁_lt, hq₁_gt, h1q₁, hApq₁, hInterp⟩ :=
    corollary_4_2_continuous_A1q_interp hα0 hαn hq₀ hA
  refine ⟨p₁, q₁, hp₁_gt, hp₁_lt, hq₁_gt, h1q₁, hApq₁, fun {t p q} ht0 ht1 h1p h1q ↦ ?_⟩
  have hApq := hInterp ht0 ht1 h1p h1q
  have hp1 : 1 < p := hApq.2.2.1
  have hn0 : (0 : ℝ) < (n : ℝ) := hα0.trans hαn
  have hp₁_inv_gt : α / n < 1 / p₁ := by
    rw [div_lt_div_iff₀ hn0 (zero_lt_one.trans hp₁_gt)]
    have := (lt_div_iff₀ hα0).mp hp₁_lt
    linarith
  have h1p_gt : α / n < 1 / p := by
    have := mul_le_mul_of_nonneg_left ((div_lt_one hn0).mpr hαn).le ht0
    have := mul_lt_mul_of_pos_left hp₁_inv_gt (sub_pos.mpr ht1)
    linarith [show α / n = t * (α / n) + (1 - t) * (α / n) by ring,
      show 1 / p = t * 1 + (1 - t) * (1 / p₁) by rw [h1p]; ring]
  have hpα : p < (n : ℝ) / α := by
    rw [lt_div_iff₀ hα0]; have := (div_lt_div_iff₀ hn0 (zero_lt_one.trans hp1)).mp h1p_gt; linarith
  have hq : 1 / q = 1 / p - α / n := by
    rw [h1q, show t / q₀ = t * (1 / q₀) by ring, hq₀,
      show (1 - t) / q₁ = (1 - t) * (1 / q₁) by ring, h1q₁, h1p]; ring
  exact continuousFractionalMaximal_weighted_strong_pq hα0 hαn hp1 hpα hq hApq

end

end Papers.arxiv_2412_19402
