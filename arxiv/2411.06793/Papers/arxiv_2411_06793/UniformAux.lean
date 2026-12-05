module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijian Lu, Xin Weng, Li Xiao, "Service
   Deployment in the On-Demand Economy: Employees, Contractors, or Both?", arXiv:2411.06793,
   https://arxiv.org/abs/2411.06793. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2411.06793/README.md.
-/

public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Uniform `[0, 1]` Probability, Expectation, and Core Service Quantities

Defines `unifProb` and `unifIntegral` backed by `TauCeti.Probability.uniformMeasure 0 1`, proves
interval probability and truncated-moment evaluations, and introduces core queueing quantities
(`customerUtility`, `leadTime`, `arrivalRateS`).

## Main declarations

- `unifProb`, `unifIntegral`: uniform `[0, 1]` probability and expectation.
- `unifProb_Iic`, `unifProb_Iio`, `unifProb_Ici`, `unifProb_Ioc`, `unifProb_Icc`, `unifProb_Ico`:
  exact interval probability formulas.
- `unifIntegral_id_le`, `unifIntegral_const_le`, `unifIntegral_sub_posPart`: truncated uniform
  moments used in consumer surplus and labor welfare.
- `customerUtility`, `leadTime`, `arrivalRateS`: Section 2 customer utility, $M/M/1$ lead time,
  and single-channel arrival rate.

## Source correspondence

- Section 2 (`sec-model`, `main.tex` lines 313–330) of
  Lu, Weng, and Xiao (`arXiv:2411.06793`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_06793

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### Uniform `[0, 1]` Probability and Expectation -/

/-- Probability of a set under the standard uniform distribution on `[0, 1]`. -/
def unifProb (s : Set ℝ) : ℝ := (TauCeti.Probability.uniformMeasure 0 1).real s
/-- Unfolding lemma for `unifProb`. -/
theorem unifProb_def (s : Set ℝ) :
    unifProb s = (TauCeti.Probability.uniformMeasure 0 1).real s := rfl
/-- Expectation of a real-valued function under the standard uniform distribution on `[0, 1]`. -/
def unifIntegral (f : ℝ → ℝ) : ℝ := ∫ x, f x ∂(TauCeti.Probability.uniformMeasure 0 1)
/-- Unfolding lemma for `unifIntegral`. -/
theorem unifIntegral_def (f : ℝ → ℝ) :
    unifIntegral f = ∫ x, f x ∂(TauCeti.Probability.uniformMeasure 0 1) := rfl

private lemma unifProb_eq_volume_real (s : Set ℝ) :
    unifProb s = (volume (s ∩ Ioc (0 : ℝ) 1)).toReal := by
  rw [unifProb, Measure.real, TauCeti.Probability.uniformMeasure_apply]; norm_num

private lemma unifProb_eq_of_diff_subset_singleton {s t : Set ℝ} (c : ℝ)
    (hts : t ⊆ s) (hst : s \ t ⊆ {c}) : unifProb s = unifProb t := by
  classical
  rw [unifProb_eq_volume_real, unifProb_eq_volume_real]; congr 1
  refine le_antisymm ?_ (measure_mono (inter_subset_inter_left _ hts))
  have hsub : s ∩ Ioc (0 : ℝ) 1 ⊆ (t ∩ Ioc (0 : ℝ) 1) ∪ {c} := fun x hx ↦
    if hxt : x ∈ t then Or.inl ⟨hxt, hx.2⟩ else Or.inr (hst ⟨hx.1, hxt⟩)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by simp))

/-- `unifProb` is non-negative on every set. -/
theorem unifProb_nonneg (s : Set ℝ) : 0 ≤ unifProb s := by
  rw [unifProb]; exact ENNReal.toReal_nonneg
/-- `unifProb` is bounded above by `1`. -/
theorem unifProb_le_one (s : Set ℝ) : unifProb s ≤ 1 := by
  rw [unifProb]; exact (measureReal_mono (subset_univ s)).trans_eq (by simp [Measure.real])
/-- The uniform probability of the empty set is `0`. -/
@[simp] theorem unifProb_empty : unifProb ∅ = 0 := by rw [unifProb]; simp
/-- The uniform probability of `Set.univ` is `1`. -/
@[simp] theorem unifProb_univ : unifProb Set.univ = 1 := by rw [unifProb]; simp
/-- Uniform probability of two disjoint sets is additive when the second is measurable. -/
theorem unifProb_union_of_disjoint {s t : Set ℝ} (ht : MeasurableSet t) (hd : Disjoint s t) :
    unifProb (s ∪ t) = unifProb s + unifProb t := by
  rw [unifProb, unifProb, unifProb]; exact measureReal_union hd ht
/-- Sets that agree a.e. under `uniformMeasure 0 1` have the same `unifProb`. -/
theorem unifProb_congr_ae {s t : Set ℝ}
    (h : s =ᵐ[TauCeti.Probability.uniformMeasure 0 1] t) : unifProb s = unifProb t := by
  rw [unifProb, unifProb]; exact measureReal_congr h
/-- A set of strictly positive uniform probability intersects `Set.Ioc 0 1`. -/
theorem exists_mem_Ioc_of_unifProb_pos {s : Set ℝ} (hs : 0 < unifProb s) :
    ∃ x ∈ s, x ∈ Ioc (0 : ℝ) 1 := by
  by_contra hne; push Not at hne
  have hinter : s ∩ Ioc (0 : ℝ) 1 = ∅ := by ext x; exact ⟨fun h ↦ hne x h.1 h.2, False.elim⟩
  linarith [show unifProb s = 0 from by rw [unifProb_eq_volume_real, hinter]; simp]

/-- Monotonicity of `unifProb` under set inclusion. -/
theorem unifProb_mono {s t : Set ℝ} (h : s ⊆ t) : unifProb s ≤ unifProb t := by
  rw [unifProb, unifProb]; exact measureReal_mono h

/-- Lower bound: if `s ⊆ Iic b` with `0 ≤ b` or general `b`, bound via intersection; in particular
if `unifProb s = a` then `unifProb (s ∩ Ici t) ≥ a - t` for `0 ≤ t`. -/
theorem exists_mem_Icc_ge_of_unifProb {s : Set ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht : t < unifProb s) :
    ∃ x ∈ s, x ∈ Icc t 1 := by
  have hinter : 0 < unifProb (s ∩ Ioc t 1) := by
    by_contra hcon
    have h0 : unifProb (s ∩ Ioc t 1) = 0 :=
      le_antisymm (not_lt.mp hcon) (unifProb_nonneg _)
    have hsub : s ∩ Ioc (0 : ℝ) 1 ⊆ Ioc 0 t ∪ (s ∩ Ioc t 1) := by
      intro x ⟨hx, hx0, hx1⟩
      rcases le_or_gt x t with hxt | hxt
      · exact Or.inl ⟨hx0, hxt⟩
      · exact Or.inr ⟨hx, hxt, hx1⟩
    have hm1 : (volume (Ioc (0 : ℝ) t)).toReal ≤ t := by
      rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht0]
    have hm2 : unifProb s = unifProb (s ∩ Ioc (0 : ℝ) 1) := by
      rw [unifProb_eq_volume_real, unifProb_eq_volume_real, inter_assoc, inter_self]
    have hm3 : unifProb (Ioc (0 : ℝ) t ∪ (s ∩ Ioc t 1)) ≤
        (volume (Ioc (0 : ℝ) t)).toReal + (volume (s ∩ Ioc t 1 ∩ Ioc (0 : ℝ) 1)).toReal := by
      rw [unifProb_eq_volume_real]
      have hsub2 : (Ioc (0 : ℝ) t ∪ (s ∩ Ioc t 1)) ∩ Ioc (0 : ℝ) 1 ⊆
          Ioc (0 : ℝ) t ∪ (s ∩ Ioc t 1 ∩ Ioc (0 : ℝ) 1) := by
        intro x ⟨hx1, hx2⟩
        rcases hx1 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr ⟨h2, hx2⟩
      have hfin1 : volume (Ioc (0 : ℝ) t) ≠ ⊤ := by simp
      have hfin2 : volume (s ∩ Ioc t 1 ∩ Ioc (0 : ℝ) 1) ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp) (measure_mono inter_subset_right)
      exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)
        ((measure_mono hsub2).trans (measure_union_le _ _))).trans_eq
        (ENNReal.toReal_add hfin1 hfin2)
    have h4 : unifProb (s ∩ Ioc t 1) = (volume (s ∩ Ioc t 1 ∩ Ioc (0 : ℝ) 1)).toReal :=
      unifProb_eq_volume_real _
    have h5 : unifProb s ≤ t := by
      linarith [hm2, unifProb_mono hsub, hm3, hm1, h4, h0]
    linarith
  obtain ⟨x, ⟨hxs, hxt, hx1⟩, _⟩ := exists_mem_Ioc_of_unifProb_pos hinter
  exact ⟨x, hxs, hxt.le, hx1⟩

/-- Uniform probability of a closed lower tail `Set.Iic x`. -/
@[simp] theorem unifProb_Iic (x : ℝ) : unifProb (Iic x) = max 0 (min x 1) := by
  rw [unifProb_eq_volume_real, show Iic x ∩ Ioc (0 : ℝ) 1 = Ioc 0 (min x 1) from by
    ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]; tauto,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal', max_comm]
/-- Uniform probability of an open lower tail `Set.Iio x`. -/
@[simp] theorem unifProb_Iio (x : ℝ) : unifProb (Iio x) = max 0 (min x 1) :=
  (unifProb_eq_of_diff_subset_singleton x Iio_subset_Iic_self fun _ ht ↦
    mem_singleton_iff.mpr (le_antisymm ht.1 (not_lt.mp ht.2))).symm.trans (unifProb_Iic x)
/-- For `0 ≤ x`, the uniform probability of `{r | r ≤ x}` is at most `x`. -/
theorem unifProb_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) : unifProb {r | r ≤ x} ≤ x := by
  change unifProb (Iic x) ≤ x; rw [unifProb_Iic]; exact max_le hx (min_le_left x 1)
/-- Uniform probability of a closed upper tail `Set.Ici x`. -/
@[simp] theorem unifProb_Ici (x : ℝ) : unifProb (Ici x) = 1 - max 0 (min x 1) := by
  rw [← unifProb_Iio x, unifProb, unifProb, ← Set.compl_Iio (a := x)]
  simpa [Measure.real] using measureReal_compl (μ := TauCeti.Probability.uniformMeasure 0 1)
    measurableSet_Iio
/-- Uniform probability of a half-open interval `Set.Ioc a b`. -/
@[simp] theorem unifProb_Ioc (a b : ℝ) : unifProb (Ioc a b) = max 0 (min b 1 - max 0 a) := by
  rw [unifProb_eq_volume_real, show Ioc a b ∩ Ioc (0 : ℝ) 1 = Ioc (max 0 a) (min b 1) from by
    ext t; simp only [mem_inter_iff, mem_Ioc, max_lt_iff, le_min_iff]; tauto,
    Real.volume_Ioc, ENNReal.toReal_ofReal', max_comm]
/-- Uniform probability of a closed interval `Set.Icc a b`. -/
@[simp] theorem unifProb_Icc (a b : ℝ) : unifProb (Icc a b) = max 0 (min b 1 - max 0 a) := by
  rw [← unifProb_Ioc a b]
  exact unifProb_eq_of_diff_subset_singleton a Ioc_subset_Icc_self fun _ ht ↦
    mem_singleton_iff.mpr (le_antisymm (not_lt.mp fun h ↦ ht.2 ⟨h, ht.1.2⟩) ht.1.1)
/-- Uniform probability of a half-open interval `Set.Ico a b`. -/
@[simp] theorem unifProb_Ico (a b : ℝ) : unifProb (Ico a b) = max 0 (min b 1 - max 0 a) := by
  rw [← unifProb_Ioc a b]
  have h1 := unifProb_eq_of_diff_subset_singleton a
    (show Ioo a b ⊆ Ico a b from Ioo_subset_Ico_self) fun _ ht ↦
    mem_singleton_iff.mpr (le_antisymm (not_lt.mp fun h ↦ ht.2 ⟨h, ht.1.2⟩) ht.1.1)
  have h2 := unifProb_eq_of_diff_subset_singleton b
    (show Ioo a b ⊆ Ioc a b from Ioo_subset_Ioc_self) fun _ ht ↦
    mem_singleton_iff.mpr (le_antisymm ht.1.2 (not_lt.mp fun h ↦ ht.2 ⟨ht.1.1, h⟩))
  exact h1.trans h2.symm

/-- `unifIntegral` coincides with the Lebesgue interval integral over `[0, 1]`. -/
theorem unifIntegral_eq_intervalIntegral (f : ℝ → ℝ) :
    unifIntegral f = ∫ x in (0 : ℝ)..1, f x := by
  rw [unifIntegral, TauCeti.Probability.integral_uniformMeasure zero_le_one]; norm_num
/-- Two functions that agree a.e. under `uniformMeasure 0 1` have the same `unifIntegral`. -/
theorem unifIntegral_congr_ae {f g : ℝ → ℝ}
    (h : f =ᵐ[TauCeti.Probability.uniformMeasure 0 1] g) : unifIntegral f = unifIntegral g := by
  rw [unifIntegral, unifIntegral]; exact integral_congr_ae h

/-- Integrability of an affine function restricted to a measurable set under `uniformMeasure 0 1`.
-/
theorem integrable_unif_indicator_affine (s : Set ℝ) (hs : MeasurableSet s) (a b : ℝ) :
    Integrable (s.indicator fun θ ↦ a - b * θ) (TauCeti.Probability.uniformMeasure 0 1) := by
  have hm : Measurable (s.indicator fun θ : ℝ ↦ a - b * θ) :=
    (measurable_const.sub (measurable_const.mul measurable_id)).indicator hs
  refine ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := |a| + |b|) ?_⟩
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with θ hθ
  by_cases hmem : θ ∈ s
  · rw [indicator_of_mem hmem, Real.norm_eq_abs]
    have hθ1 : |θ| ≤ 1 := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
    calc |a - b * θ| ≤ |a| + |b| * |θ| := by rw [← abs_mul]; exact abs_sub _ _
      _ ≤ |a| + |b| := by nlinarith [abs_nonneg b]
  · rw [indicator_of_notMem hmem, norm_zero]; positivity

/-- Expectation of `r * 1_{r ≤ x}` under the uniform `[0, 1]` law. -/
theorem unifIntegral_id_le (x : ℝ) :
    unifIntegral (fun r ↦ if r ≤ x then r else 0) = (max 0 (min x 1)) ^ 2 / 2 := by
  let u := max 0 (min x 1)
  have hae : (fun r ↦ if r ≤ x then r else 0) =ᵐ[TauCeti.Probability.uniformMeasure 0 1]
      (Ioc 0 u).indicator (fun r ↦ r) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with r hr
    have hm : r ≤ x ↔ r ≤ u := ⟨fun h ↦ le_max_of_le_right (le_min h hr.2),
      fun h ↦ (le_min_iff.mp ((le_max_iff.mp h).resolve_left (by linarith [hr.1]))).1⟩
    simp [Set.indicator_apply, hr.1, hm]
  rw [unifIntegral_congr_ae hae, unifIntegral, TauCeti.Probability.uniformMeasure_eq_smul]
  norm_num
  change ∫ r in Ioc (0 : ℝ) 1, (Ioc 0 u).indicator (fun r ↦ r) r = _
  rw [setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc le_rfl (max_le zero_le_one (min_le_right x 1))),
    ← intervalIntegral.integral_of_le (le_max_left 0 _), integral_id]; ring

/-- Expectation of `c * 1_{r ≤ x}` under the uniform `[0, 1]` law. -/
theorem unifIntegral_const_le (c x : ℝ) :
    unifIntegral (fun r ↦ if r ≤ x then c else 0) = c * max 0 (min x 1) := by
  rw [show (fun r ↦ if r ≤ x then c else 0) = (Iic x).indicator fun _ ↦ c from by
    ext r; simp [Set.indicator_apply], unifIntegral_def, integral_indicator measurableSet_Iic,
    setIntegral_const, smul_eq_mul, ← unifProb_def, unifProb_Iic, mul_comm]

/-- Expectation of `(x - r)^+` under the uniform `[0, 1]` law. -/
theorem unifIntegral_sub_posPart (x : ℝ) :
    unifIntegral (fun r ↦ max (x - r) 0) = x * max 0 (min x 1) - (max 0 (min x 1)) ^ 2 / 2 := by
  have hi1 : Integrable ((Iic x).indicator fun _ ↦ x) (TauCeti.Probability.uniformMeasure 0 1) := by
    simpa using integrable_unif_indicator_affine (Iic x) measurableSet_Iic x 0
  have hi2 : Integrable ((Iic x).indicator fun r ↦ r) (TauCeti.Probability.uniformMeasure 0 1) := by
    rw [show ((Iic x).indicator fun r : ℝ ↦ r) = (Iic x).indicator fun r ↦ 0 - (-1) * r from by
      ext r; simp [Set.indicator_apply]]
    exact integrable_unif_indicator_affine (Iic x) measurableSet_Iic 0 (-1)
  have hfun : (fun r ↦ max (x - r) 0) =
      fun r ↦ (Iic x).indicator (fun _ ↦ x) r - (Iic x).indicator (fun r ↦ r) r := by
    ext r; by_cases h : r ≤ x
    · simp [h, sub_nonneg.mpr h]
    · simp [h, (not_le.mp h).le]
  rw [hfun, unifIntegral_def, integral_sub hi1 hi2, ← unifIntegral_def, ← unifIntegral_def,
    show ((Iic x).indicator fun _ ↦ x) = fun r ↦ if r ≤ x then x else 0 from by
      ext r; simp [Set.indicator_apply],
    show ((Iic x).indicator fun r ↦ r) = fun r ↦ if r ≤ x then r else 0 from by
      ext r; simp [Set.indicator_apply],
    unifIntegral_const_le x x, unifIntegral_id_le x]

/-- Simplified expectation of `(x - r)^+` when `x ∈ Set.Icc 0 1`. -/
theorem unifIntegral_sub_posPart_of_mem_Icc {x : ℝ} (hx : x ∈ Icc 0 1) :
    unifIntegral (fun r ↦ max (x - r) 0) = x ^ 2 / 2 := by
  rw [unifIntegral_sub_posPart, min_eq_left hx.2, max_eq_right hx.1]; ring

/-! ### Core Customer Utility and Queueing Quantities -/

/-- Customer utility for price `p`, lead time `W`, value `V`, and waiting sensitivity `θ`. -/
def customerUtility (V p W θ : ℝ) : ℝ := V - p - θ * W
/-- Unfolding lemma for `customerUtility`. -/
theorem customerUtility_def (V p W θ : ℝ) : customerUtility V p W θ = V - p - θ * W := rfl
/-- $M/M/1$ expected lead time `(k * μ - lam)⁻¹`. -/
def leadTime (k μ lam : ℝ) : ℝ := (k * μ - lam)⁻¹
/-- Unfolding lemma for `leadTime`. -/
theorem leadTime_def (k μ lam : ℝ) : leadTime k μ lam = (k * μ - lam)⁻¹ := rfl
/-- Positivity of `leadTime` when `lam < k * μ`. -/
theorem leadTime_pos {k μ lam : ℝ} (h : lam < k * μ) : 0 < leadTime k μ lam := by
  rw [leadTime_def]; exact inv_pos.mpr (sub_pos.mpr h)
/-- Effective customer arrival rate in a single-channel service with price `p` and lead time `W`. -/
def arrivalRateS (V Λ p W : ℝ) : ℝ := Λ * unifProb {θ | 0 ≤ customerUtility V p W θ}
/-- Unfolding lemma for `arrivalRateS`. -/
theorem arrivalRateS_def (V Λ p W : ℝ) :
    arrivalRateS V Λ p W = Λ * unifProb {θ | 0 ≤ customerUtility V p W θ} := rfl
/-- Closed-form single-service arrival rate when `0 < W`. -/
theorem arrivalRateS_eq_of_pos {V Λ p W : ℝ} (hW : 0 < W) :
    arrivalRateS V Λ p W = Λ * max 0 (min ((V - p) / W) 1) := by
  have hset : {θ | 0 ≤ customerUtility V p W θ} = Iic ((V - p) / W) := by
    ext θ; rw [mem_ofPred_eq, mem_Iic, customerUtility_def, le_div_iff₀ hW]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [arrivalRateS_def, hset, unifProb_Iic]
/-- Non-negativity of `arrivalRateS` when `0 ≤ Λ`. -/
theorem arrivalRateS_nonneg {V Λ p W : ℝ} (hΛ : 0 ≤ Λ) : 0 ≤ arrivalRateS V Λ p W := by
  rw [arrivalRateS_def]; exact mul_nonneg hΛ (unifProb_nonneg _)
/-- Upper bound `arrivalRateS ≤ Λ` when `0 ≤ Λ`. -/
theorem arrivalRateS_le {V Λ p W : ℝ} (hΛ : 0 ≤ Λ) : arrivalRateS V Λ p W ≤ Λ := by
  rw [arrivalRateS_def]; exact mul_le_of_le_one_right hΛ (unifProb_le_one _)

end Papers.arxiv_2411_06793
