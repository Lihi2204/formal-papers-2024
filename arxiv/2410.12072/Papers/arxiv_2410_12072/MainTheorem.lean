module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Tanganelli Castrillón, "An improved
   stability result for Grünbaum's inequality", arXiv:2410.12072,
   https://arxiv.org/abs/2410.12072, DOI: https://doi.org/10.1007/s12220-025-02079-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12072.Aconicity
public import Papers.arxiv_2410_12072.ComparisonCone
public import Papers.arxiv_2410_12072.EndpointBound

/-!
# Quantitative Stability for Grünbaum's Inequality and Groemer's Estimate

Completion of the main quantitative stability theorem for Grünbaum's inequality in Section 3 and
Section 1 of Luca Tanganelli Castrillón, *An improved stability result for Grünbaum's inequality*
(`arXiv:2410.12072`), proved in Lean with standard Lean axioms:

1. **Profile difference bound (`Proposition \ref{intcsbound}`)**:
   `∫ x, |modelRad e K x ^ (n - 1) - comparisonRad e K β x ^ (n - 1)| ≤`
   `64 * 3 ^ (n + 2) * n ^ (n + 2) * d ^ (1 / (2 * n))`.
2. **Normalized and general stability (`Theorem \ref{maintheo}`)**:
   for any compact convex body `K ⊆ E` of positive volume in dimension `n ≥ 2` and any nonzero
   normal `v : E`,
   `aconicity K ≤ 3 ^ (n + 7) * n ^ (n + 2) * (|K ∩ H^+| / |K| - q_n) ^ (1 / (2 * n))`,
   together with its opposite-halfspace version, its `EuclideanSpace ℝ (Fin n)` specialization,
   and the trivial dimension-`1` case `aconicity K = 0`.
3. **Groemer's stability theorem (`Theorem \ref{groe_theo}`)**: deduced immediately from
   `grunbaum_stability` with `D(n) = 3 ^ (n + 7) * n ^ (n + 2)` since the Grünbaum excess lies in
   `[0, 1)`.
4. **Intended-domain sanity checks**: concrete instantiations on `symmHalfCube2` (positive excess
   `1 / 18`) and `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` (a compact convex non-cone
   body).

## Main declarations (inside `Papers.arxiv_2410_12072`)

- **Model vs. cone profile estimate**:
  `IsNormalizedBody.integral_abs_modelRad_pow_sub_comparisonRad_pow_le`.
- **Main stability theorems**: `IsNormalizedBody.aconicity_le`, `grunbaum_stability`,
  `grunbaum_stability_nonpos`, `grunbaum_stability_euclidean`, `groemer_stability`,
  `aconicity_le_of_finrank_eq_one`.
- **Concrete witnesses**: `grunbaum_stability_symmHalfCube2`,
  `grunbaum_stability_closedBall_two`.

## Source correspondence

`main.tex` (`arXiv:2410.12072`):
- Theorem `\ref{groe_theo}` (lines 122–125): `groemer_stability`.
- Theorem `\ref{maintheo}` (lines 129–132, 533–547): `IsNormalizedBody.aconicity_le`,
  `grunbaum_stability`, `grunbaum_stability_nonpos`, `grunbaum_stability_euclidean`.
- Dimension-`1` remark (line 134): `aconicity_le_of_finrank_eq_one`.
- Proposition `\ref{intcsbound}` and equations `\eqref{scbound}`, `\eqref{sbound}`, `\eqref{lasteq}`
  (lines 498–530): `IsNormalizedBody.integral_abs_modelRad_pow_sub_comparisonRad_pow_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_12072

open Convex MeasureTheory Set
open scoped RealInnerProductSpace symmDiff

section ProfileComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma modelRad_le_comparisonRad_of_nonpos {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) (β : (ℝ ∙ e)ᗮ)
    {x : ℝ} (hx : x ≤ 0) :
    modelRad e K x ≤ comparisonRad e K β x := by
  by_cases hxa' : modelLeft e K ≤ x
  · have hmem' : x ∈ Icc (modelLeft e K) (modelRight e K) :=
      ⟨hxa', hx.trans (hK.modelRight_pos hd).le⟩
    have hmem : x ∈ Icc (modelLeft e K) (supportMax e K) :=
      ⟨hxa', hx.trans hK.zero_lt_supportMax.le⟩
    rw [modelRad_of_mem hmem', hK.comparisonRad_of_mem hd β hmem]
    have hb : 0 < supportMax e K := hK.zero_lt_supportMax
    have hb' : 0 < modelRight e K := hK.modelRight_pos hd
    have hbb' : supportMax e K ≤ modelRight e K := hK.supportMax_le_modelRight hd
    have h1 : (modelRight e K - x) / modelRight e K = 1 - x / modelRight e K := by
      field_simp [hb'.ne']
    have h2 : (supportMax e K - x) / supportMax e K = 1 - x / supportMax e K := by
      field_simp [hb.ne']
    rw [mul_div_assoc, mul_div_assoc, h1, h2]
    refine mul_le_mul_of_nonneg_left ?_ (sectionRad_nonneg e K 0)
    have hneg_le : -x / modelRight e K ≤ -x / supportMax e K :=
      div_le_div_of_nonneg_left (by linarith) hb hbb'
    rw [neg_div, neg_div] at hneg_le
    linarith
  · have hnot : x ∉ Icc (modelLeft e K) (modelRight e K) := fun hm ↦ hxa' hm.1
    rw [modelRad_of_notMem hnot]
    exact comparisonRad_nonneg e K β x

private lemma comparisonRad_le_modelRad_of_nonneg {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) (β : (ℝ ∙ e)ᗮ)
    {x : ℝ} (hx : 0 ≤ x) :
    comparisonRad e K β x ≤ modelRad e K x := by
  by_cases hxb : x ≤ supportMax e K
  · have hmem : x ∈ Icc (modelLeft e K) (supportMax e K) :=
      ⟨(hK.modelLeft_lt_zero hd).le.trans hx, hxb⟩
    have hmem' : x ∈ Icc (modelLeft e K) (modelRight e K) :=
      ⟨(hK.modelLeft_lt_zero hd).le.trans hx, hxb.trans (hK.supportMax_le_modelRight hd)⟩
    rw [hK.comparisonRad_of_mem hd β hmem, modelRad_of_mem hmem']
    have hb : 0 < supportMax e K := hK.zero_lt_supportMax
    have hb' : 0 < modelRight e K := hK.modelRight_pos hd
    have hbb' : supportMax e K ≤ modelRight e K := hK.supportMax_le_modelRight hd
    have h1 : (supportMax e K - x) / supportMax e K = 1 - x / supportMax e K := by
      field_simp [hb.ne']
    have h2 : (modelRight e K - x) / modelRight e K = 1 - x / modelRight e K := by
      field_simp [hb'.ne']
    rw [mul_div_assoc, mul_div_assoc, h1, h2]
    refine mul_le_mul_of_nonneg_left ?_ (sectionRad_nonneg e K 0)
    have hx_le : x / modelRight e K ≤ x / supportMax e K :=
      div_le_div_of_nonneg_left hx hb hbb'
    linarith
  · have hnot : x ∉ Icc (modelLeft e K) (supportMax e K) := fun hm ↦ hxb hm.2
    rw [hK.comparisonRad_of_notMem hd β hnot]
    exact modelRad_nonneg e K x

private lemma setIntegral_Icc_comparisonRad_pow {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) (β : (ℝ ∙ e)ᗮ)
    {u : ℝ} (hau : modelLeft e K ≤ u) (hub : u ≤ supportMax e K) :
    ∫ x in Icc u (supportMax e K), comparisonRad e K β x ^ (Module.finrank ℝ E - 1) =
      sectionVol e K 0 * supportMax e K / (Module.finrank ℝ E : ℝ) *
        (1 - u / supportMax e K) ^ Module.finrank ℝ E := by
  have hb : 0 < supportMax e K := hK.zero_lt_supportMax
  have hcongr : ∫ x in Icc u (supportMax e K), comparisonRad e K β x ^ (Module.finrank ℝ E - 1) =
      ∫ x in Icc u (supportMax e K),
        (sectionRad e K 0 * (1 - x / supportMax e K)) ^ (Module.finrank ℝ E - 1) := by
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    rw [hK.comparisonRad_of_mem hd β ⟨hau.trans hx.1, hx.2⟩]
    congr 1
    field_simp [hb.ne']
  rw [hcongr, integral_one_sub_div_pow_right hb hub, sectionRad_pow_eq hd K 0,
    Nat.sub_add_cancel (by omega : 1 ≤ Module.finrank ℝ E),
    Nat.cast_sub (by omega : 1 ≤ Module.finrank ℝ E), Nat.cast_one, sub_add_cancel]

private lemma comparisonRad_left_sub_modelRad_left_le {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) (β : (ℝ ∙ e)ᗮ) :
    0 ≤ comparisonRad e K β (modelLeft e K) - modelRad e K (modelLeft e K) ∧
      comparisonRad e K β (modelLeft e K) - modelRad e K (modelLeft e K) ≤
        2592 * (Module.finrank ℝ E : ℝ) ^ 3 *
          (excessRoot e K) ^ (1 / (2 * (Module.finrank ℝ E : ℝ))) := by
  set n := Module.finrank ℝ E
  set a' := modelLeft e K
  set b := supportMax e K
  set b' := modelRight e K
  set d := excessRoot e K
  have ha' : a' < 0 := hK.modelLeft_lt_zero hd
  have hb : 0 < b := hK.zero_lt_supportMax
  have hb' : 0 < b' := hK.modelRight_pos hd
  have hbb' : b ≤ b' := hK.supportMax_le_modelRight hd
  have hmem : a' ∈ Icc a' b := ⟨le_rfl, ha'.le.trans hb.le⟩
  have hmem' : a' ∈ Icc a' b' := ⟨le_rfl, ha'.le.trans hb'.le⟩
  have hdiff_eq : comparisonRad e K β a' - modelRad e K a' =
      sectionRad e K 0 * (-a') * ((b' - b) / (b * b')) := by
    rw [hK.comparisonRad_of_mem hd β hmem, modelRad_of_mem hmem']
    dsimp only [a', b, b'] at hb hb' ⊢
    field_simp [hb.ne', hb'.ne']
    ring
  have hg0_nn : 0 ≤ sectionRad e K 0 := sectionRad_nonneg e K 0
  have hg0_le : sectionRad e K 0 ≤ 1 := hK.sectionRad_zero_le_one
  have ha'_nn : 0 ≤ -a' := by linarith
  have hfrac_nn : 0 ≤ (b' - b) / (b * b') :=
    div_nonneg (sub_nonneg.mpr hbb') (mul_nonneg hb.le hb'.le)
  refine ⟨by rw [hdiff_eq]; exact mul_nonneg (mul_nonneg hg0_nn ha'_nn) hfrac_nn, ?_⟩
  have hna : -a' ≤ (n : ℝ) := by
    linarith [hK.supportMin_le_modelLeft hd, hK.neg_finrank_lt_supportMin hd]
  have hinv_bb' : (b * b')⁻¹ ≤ 9 := by
    have h1 : (1 : ℝ) / 3 < b := hK.one_div_three_lt_supportMax hd
    have h2 : (1 : ℝ) / 3 < b' := hK.one_div_three_lt_modelRight hd
    have hprod : (9 : ℝ)⁻¹ ≤ b * b' := by nlinarith
    calc (b * b')⁻¹ ≤ (9 : ℝ)⁻¹⁻¹ := inv_anti₀ (by norm_num) hprod
      _ = 9 := inv_inv 9
  have hfrac_le : (b' - b) / (b * b') ≤ 9 * (b' - b) := by
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right hinv_bb' (sub_nonneg.mpr hbb')
  have hb'b : b' - b ≤ 288 * (n : ℝ) ^ 2 * d ^ (1 / (2 * (n : ℝ))) :=
    hK.modelRight_sub_supportMax_le hd
  have hbound1 : sectionRad e K 0 * (-a') ≤ (n : ℝ) := by nlinarith
  calc comparisonRad e K β a' - modelRad e K a'
      = (sectionRad e K 0 * (-a')) * ((b' - b) / (b * b')) := hdiff_eq
    _ ≤ (n : ℝ) * (9 * (b' - b)) := mul_le_mul hbound1 hfrac_le hfrac_nn (by positivity)
    _ ≤ (n : ℝ) * (9 * (288 * (n : ℝ) ^ 2 * d ^ (1 / (2 * (n : ℝ))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb'b (by norm_num)) (by positivity)
    _ = 2592 * (n : ℝ) ^ 3 * d ^ (1 / (2 * (n : ℝ))) := by ring

private lemma comparisonRad_left_le_three_mul_finrank {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) (β : (ℝ ∙ e)ᗮ) :
    comparisonRad e K β (modelLeft e K) ≤ 3 * (Module.finrank ℝ E : ℝ) := by
  set n := Module.finrank ℝ E
  set b := supportMax e K
  set a' := modelLeft e K
  have ha' : a' < 0 := hK.modelLeft_lt_zero hd
  have hb : 0 < b := hK.zero_lt_supportMax
  have hb_gt : (1 : ℝ) / 3 < b := hK.one_div_three_lt_supportMax hd
  have hmem : a' ∈ Icc a' b := ⟨le_rfl, ha'.le.trans hb.le⟩
  rw [hK.comparisonRad_of_mem hd β hmem]
  have hg0_le : sectionRad e K 0 ≤ 1 := hK.sectionRad_zero_le_one
  have hba' : b - a' ≤ (n : ℝ) := by
    linarith [hK.supportMin_le_modelLeft hd, hK.supportMax_sub_supportMin_le hd]
  have hba'_nn : 0 ≤ b - a' := by linarith
  have hstep1 : sectionRad e K 0 * (b - a') / b ≤ (b - a') / b := by
    refine div_le_div_of_nonneg_right ?_ hb.le
    exact mul_le_of_le_one_left hba'_nn hg0_le
  have hinv_b : b⁻¹ ≤ 3 := by
    have h := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 3) hb_gt
    norm_num at h
    exact h.le
  calc sectionRad e K 0 * (b - a') / b ≤ (b - a') / b := hstep1
    _ = (b - a') * b⁻¹ := div_eq_mul_inv _ _
    _ ≤ (n : ℝ) * 3 := mul_le_mul hba' hinv_b (by positivity) (by positivity)
    _ = 3 * (n : ℝ) := by ring

private lemma sub_mul_sum_pow_eq (u v : ℝ) (k : ℕ) :
    (u - v) * ∑ i ∈ Finset.range (k + 1), u ^ i * v ^ (k - i) = u ^ (k + 1) - v ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_add]
    have hpull : ∑ i ∈ Finset.range (k + 1), u ^ i * v ^ (k + 1 - i) =
        v * ∑ i ∈ Finset.range (k + 1), u ^ i * v ^ (k - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ]
      ring
    rw [hpull, ← mul_assoc, mul_comm (u - v) v, mul_assoc, ih]
    ring

/-- $L^1$ comparison bound between the linear model profile and the comparison cone profile:
`∫ x, |modelRad e K x ^ (n - 1) - comparisonRad e K β x ^ (n - 1)| ≤`
`64 * 3 ^ (n + 2) * n ^ (n + 2) * (excessRoot e K) ^ (1 / (2 * n))`. -/
theorem IsNormalizedBody.integral_abs_modelRad_pow_sub_comparisonRad_pow_le
    {e : E} {K : Set E} (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K)
    (β : (ℝ ∙ e)ᗮ) :
    ∫ x, |modelRad e K x ^ (Module.finrank ℝ E - 1) -
        comparisonRad e K β x ^ (Module.finrank ℝ E - 1)| ≤
      64 * 3 ^ (Module.finrank ℝ E + 2) *
          (Module.finrank ℝ E : ℝ) ^ (Module.finrank ℝ E + 2) *
        (excessRoot e K) ^ (1 / (2 * (Module.finrank ℝ E : ℝ))) := by
  set n := Module.finrank ℝ E
  set a := supportMin e K
  set b := supportMax e K
  set a' := modelLeft e K
  set b' := modelRight e K
  set d := excessRoot e K
  have ha' : a' < 0 := hK.modelLeft_lt_zero hd
  have hb : 0 < b := hK.zero_lt_supportMax
  have hb' : 0 < b' := hK.modelRight_pos hd
  have hbb' : b ≤ b' := hK.supportMax_le_modelRight hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let c : ℝ → ℝ := fun x ↦ modelRad e K x ^ (n - 1)
  let s : ℝ → ℝ := fun x ↦ comparisonRad e K β x ^ (n - 1)
  have hc_int : Integrable c := integrable_modelRad_pow e K hd
  have hs_int : Integrable s := hK.integrable_comparisonRad_pow hd β
  have hcs_split : ∫ x, |c x - s x| =
      (∫ x in Iio (0 : ℝ), |c x - s x|) + ∫ x in Ici (0 : ℝ), |c x - s x| := by
    have hint_cs : Integrable (fun x ↦ |c x - s x|) := (hc_int.sub hs_int).abs
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ici,
      ← integral_add (hint_cs.indicator measurableSet_Iio) (hint_cs.indicator measurableSet_Ici)]
    congr 1
    ext x
    by_cases hx : x < 0
    · simp [hx, not_le.mpr hx]
    · simp [hx, not_lt.mp hx]
  have hleft_eq : ∫ x in Iio (0 : ℝ), |c x - s x| =
      (∫ x in Icc a' (0 : ℝ), s x) - ∫ x in Icc a' (0 : ℝ), c x := by
    have hcongr : ∫ x in Iio (0 : ℝ), |c x - s x| = ∫ x in Iio (0 : ℝ), (s x - c x) := by
      refine setIntegral_congr_fun measurableSet_Iio fun x hx ↦ ?_
      have hle : c x ≤ s x :=
        pow_le_pow_left₀ (modelRad_nonneg e K x)
          (modelRad_le_comparisonRad_of_nonpos hd hK β hx.le) (n - 1)
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    have hs_left : ∫ x in Iio (0 : ℝ), s x = ∫ x in Icc a' (0 : ℝ), s x := by
      rw [setIntegral_congr_set Iio_ae_eq_Iic, ← integral_indicator measurableSet_Iic,
        ← integral_indicator measurableSet_Icc]
      congr 1; ext x
      by_cases hx0 : x ≤ 0
      · by_cases hxa' : a' ≤ x
        · simp [hx0, hxa']
        · have hnot : x ∉ Icc a' b := fun hm ↦ hxa' hm.1
          simp [s, hx0, hxa', hK.comparisonRad_of_notMem hd β hnot,
            zero_pow (by omega : n - 1 ≠ 0)]
      · simp [hx0]
    have hc_left : ∫ x in Iio (0 : ℝ), c x = ∫ x in Icc a' (0 : ℝ), c x := by
      rw [setIntegral_congr_set Iio_ae_eq_Iic, ← integral_indicator measurableSet_Iic,
        ← integral_indicator measurableSet_Icc]
      congr 1; ext x
      by_cases hx0 : x ≤ 0
      · by_cases hxa' : a' ≤ x
        · simp [hx0, hxa']
        · have hnot : x ∉ Icc a' b' := fun hm ↦ hxa' hm.1
          simp [c, hx0, hxa', modelRad_of_notMem hnot, zero_pow (by omega : n - 1 ≠ 0)]
      · simp [hx0]
    rw [hcongr, integral_sub hs_int.integrableOn hc_int.integrableOn, hs_left, hc_left]
  have hright_eq : ∫ x in Ici (0 : ℝ), |c x - s x| =
      (∫ x in Icc (0 : ℝ) b', c x) - ∫ x in Icc (0 : ℝ) b, s x := by
    have hcongr : ∫ x in Ici (0 : ℝ), |c x - s x| = ∫ x in Ici (0 : ℝ), (c x - s x) := by
      refine setIntegral_congr_fun measurableSet_Ici fun x hx ↦ ?_
      have hle : s x ≤ c x :=
        pow_le_pow_left₀ (comparisonRad_nonneg e K β x)
          (comparisonRad_le_modelRad_of_nonneg hd hK β hx) (n - 1)
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have hc_right : ∫ x in Ici (0 : ℝ), c x = ∫ x in Icc (0 : ℝ) b', c x := by
      rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Icc]
      congr 1; ext x
      by_cases hx0 : 0 ≤ x
      · by_cases hxb' : x ≤ b'
        · simp [hx0, hxb']
        · have hnot : x ∉ Icc a' b' := fun hm ↦ hxb' hm.2
          simp [c, hx0, hxb', modelRad_of_notMem hnot, zero_pow (by omega : n - 1 ≠ 0)]
      · simp [hx0]
    have hs_right : ∫ x in Ici (0 : ℝ), s x = ∫ x in Icc (0 : ℝ) b, s x := by
      rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Icc]
      congr 1; ext x
      by_cases hx0 : 0 ≤ x
      · by_cases hxb : x ≤ b
        · simp [hx0, hxb]
        · have hnot : x ∉ Icc a' b := fun hm ↦ hxb hm.2
          simp [s, hx0, hxb, hK.comparisonRad_of_notMem hd β hnot,
            zero_pow (by omega : n - 1 ≠ 0)]
      · simp [hx0]
    rw [hcongr, integral_sub hc_int.integrableOn hs_int.integrableOn, hc_right, hs_right]
  have hs_tot : (∫ x in Icc a' (0 : ℝ), s x) + ∫ x in Icc (0 : ℝ) b, s x =
      s a' * (b - a') / (n : ℝ) := by
    have hsplit : (∫ x in Icc a' (0 : ℝ), s x) + ∫ x in Icc (0 : ℝ) b, s x =
        ∫ x in Icc a' b, s x := by
      rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le ha'.le, ← intervalIntegral.integral_of_le hb.le,
        ← intervalIntegral.integral_of_le (ha'.trans hb).le]
      exact intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha'.le).mpr
          (hs_int.integrableOn.mono_set Ioc_subset_Icc_self))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
          (hs_int.integrableOn.mono_set Ioc_subset_Icc_self))
    rw [hsplit, setIntegral_Icc_comparisonRad_pow hd hK β le_rfl (ha'.le.trans hb.le)]
    have hsa' : s a' = sectionVol e K 0 * ((b - a') / b) ^ (n - 1) := by
      dsimp only [s]
      rw [hK.comparisonRad_of_mem hd β ⟨le_rfl, ha'.le.trans hb.le⟩,
        show sectionRad e K 0 * (b - a') / b = sectionRad e K 0 * ((b - a') / b) by ring,
        mul_pow, sectionRad_pow_eq hd K 0]
    dsimp only [a', b, n] at hb hn_pos hsa' ⊢
    have hpow_split :
        ((supportMax e K - modelLeft e K) / supportMax e K) ^ Module.finrank ℝ E =
          ((supportMax e K - modelLeft e K) / supportMax e K) ^ (Module.finrank ℝ E - 1) *
            ((supportMax e K - modelLeft e K) / supportMax e K) := by
      nth_rw 1 [show Module.finrank ℝ E = (Module.finrank ℝ E - 1) + 1 by omega, pow_succ]
    rw [hsa', show 1 - modelLeft e K / supportMax e K = (supportMax e K - modelLeft e K) /
      supportMax e K by field_simp [hb.ne'], hpow_split]
    field_simp [hb.ne', hn_pos.ne']
  have hc_tot : (∫ x in Icc a' (0 : ℝ), c x) + ∫ x in Icc (0 : ℝ) b', c x =
      c a' * (b' - a') / (n : ℝ) := by
    have hsplit : (∫ x in Icc a' (0 : ℝ), c x) + ∫ x in Icc (0 : ℝ) b', c x =
        ∫ x in Icc a' b', c x := by
      rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le ha'.le, ← intervalIntegral.integral_of_le hb'.le,
        ← intervalIntegral.integral_of_le (ha'.trans hb').le]
      exact intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha'.le).mpr
          (hc_int.integrableOn.mono_set Ioc_subset_Icc_self))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb'.le).mpr
          (hc_int.integrableOn.mono_set Ioc_subset_Icc_self))
    rw [hsplit, hK.setIntegral_Icc_modelRad_pow hd le_rfl (ha'.le.trans hb'.le)]
    have hca' : c a' = sectionVol e K 0 * ((b' - a') / b') ^ (n - 1) := by
      dsimp only [c]
      rw [modelRad_of_mem ⟨le_rfl, ha'.le.trans hb'.le⟩,
        show sectionRad e K 0 * (b' - a') / b' = sectionRad e K 0 * ((b' - a') / b') by ring,
        mul_pow, sectionRad_pow_eq hd K 0]
    dsimp only [a', b', n] at hb' hn_pos hca' ⊢
    have hpow_split :
        ((modelRight e K - modelLeft e K) / modelRight e K) ^ Module.finrank ℝ E =
          ((modelRight e K - modelLeft e K) / modelRight e K) ^ (Module.finrank ℝ E - 1) *
            ((modelRight e K - modelLeft e K) / modelRight e K) := by
      nth_rw 1 [show Module.finrank ℝ E = (Module.finrank ℝ E - 1) + 1 by omega, pow_succ]
    rw [hca', show 1 - modelLeft e K / modelRight e K = (modelRight e K - modelLeft e K) /
      modelRight e K by field_simp [hb'.ne'], hpow_split]
    field_simp [hb'.ne', hn_pos.ne']
  have hc_right_eval : ∫ x in Icc (0 : ℝ) b', c x = sectionVol e K 0 * b' / (n : ℝ) := by
    rw [hK.setIntegral_Icc_modelRad_pow hd ha'.le hb'.le, zero_div, sub_zero, one_pow, mul_one]
  have hs_right_eval : ∫ x in Icc (0 : ℝ) b, s x = sectionVol e K 0 * b / (n : ℝ) := by
    rw [setIntegral_Icc_comparisonRad_pow hd hK β ha'.le hb.le, zero_div, sub_zero, one_pow,
      mul_one]
  have hlasteq : ∫ x, |c x - s x| =
      (b - a') / (n : ℝ) * (s a' - c a') +
        (b' - b) / (n : ℝ) * (2 * sectionVol e K 0 - c a') := by
    rw [hcs_split, hleft_eq, hright_eq]
    have hs_left : ∫ x in Icc a' (0 : ℝ), s x =
        s a' * (b - a') / (n : ℝ) - ∫ x in Icc (0 : ℝ) b, s x := by
      linarith [hs_tot]
    have hc_left : ∫ x in Icc a' (0 : ℝ), c x =
        c a' * (b' - a') / (n : ℝ) - ∫ x in Icc (0 : ℝ) b', c x := by
      linarith [hc_tot]
    rw [hs_left, hc_left, hc_right_eval, hs_right_eval]
    ring
  obtain ⟨hdiff_nn, hdiff_le⟩ := comparisonRad_left_sub_modelRad_left_le hd hK β
  have hsa'_le : comparisonRad e K β a' ≤ 3 * (n : ℝ) :=
    comparisonRad_left_le_three_mul_finrank hd hK β
  have hsa'_nn : 0 ≤ comparisonRad e K β a' := comparisonRad_nonneg e K β a'
  have hca'_nn : 0 ≤ modelRad e K a' := modelRad_nonneg e K a'
  have hca'_le : modelRad e K a' ≤ comparisonRad e K β a' :=
    sub_nonneg.mp hdiff_nn
  have hd_nn : 0 ≤ d := hK.excessRoot_nonneg hd
  have hpow_diff_le : s a' - c a' ≤
      32 * 3 ^ (n + 2) * (n : ℝ) ^ (n + 2) * d ^ (1 / (2 * (n : ℝ))) := by
    have hfactor : s a' - c a' =
        (comparisonRad e K β a' - modelRad e K a') *
          ∑ i ∈ Finset.range (n - 1),
            comparisonRad e K β a' ^ i * modelRad e K a' ^ (n - 2 - i) := by
      have hsum_eq := sub_mul_sum_pow_eq (comparisonRad e K β a') (modelRad e K a') (n - 2)
      have hn1 : n - 2 + 1 = n - 1 := by omega
      rw [hn1] at hsum_eq
      dsimp only [s, c]
      rw [← hsum_eq]
    have hsum_le : ∑ i ∈ Finset.range (n - 1),
        comparisonRad e K β a' ^ i * modelRad e K a' ^ (n - 2 - i) ≤
        (n : ℝ) * (3 * (n : ℝ)) ^ (n - 2) := by
      have hterm : ∀ i ∈ Finset.range (n - 1),
          comparisonRad e K β a' ^ i * modelRad e K a' ^ (n - 2 - i) ≤
            (3 * (n : ℝ)) ^ (n - 2) := fun i hi ↦ by
        have hi_lt : i < n - 1 := Finset.mem_range.mp hi
        have h1 : comparisonRad e K β a' ^ i ≤ (3 * (n : ℝ)) ^ i :=
          pow_le_pow_left₀ hsa'_nn hsa'_le i
        have h2 : modelRad e K a' ^ (n - 2 - i) ≤ (3 * (n : ℝ)) ^ (n - 2 - i) :=
          pow_le_pow_left₀ hca'_nn (hca'_le.trans hsa'_le) (n - 2 - i)
        have hprod : comparisonRad e K β a' ^ i * modelRad e K a' ^ (n - 2 - i) ≤
            (3 * (n : ℝ)) ^ i * (3 * (n : ℝ)) ^ (n - 2 - i) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        have hexp : i + (n - 2 - i) = n - 2 := by omega
        rwa [← pow_add, hexp] at hprod
      have hsum1 := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum1
      have hcard : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      exact hsum1.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (n - 1),
        comparisonRad e K β a' ^ i * modelRad e K a' ^ (n - 2 - i) :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    have hcoeff_eq :
        2592 * (n : ℝ) ^ 3 * d ^ (1 / (2 * (n : ℝ))) * ((n : ℝ) * (3 * (n : ℝ)) ^ (n - 2)) =
          32 * 3 ^ (n + 2) * (n : ℝ) ^ (n + 2) * d ^ (1 / (2 * (n : ℝ))) := by
      have h3split : (3 : ℝ) ^ (n + 2) = 3 ^ 4 * (3 : ℝ) ^ (n - 2) := by
        rw [← pow_add]
        congr 1
        omega
      have hnsplit : (n : ℝ) ^ (n + 2) = (n : ℝ) ^ 4 * (n : ℝ) ^ (n - 2) := by
        rw [← pow_add]
        congr 1
        omega
      rw [mul_pow, h3split, hnsplit]
      ring
    rw [hfactor]
    calc (comparisonRad e K β a' - modelRad e K a') *
            ∑ i ∈ Finset.range (n - 1),
              comparisonRad e K β a' ^ i * modelRad e K a' ^ (n - 2 - i)
        ≤ (2592 * (n : ℝ) ^ 3 * d ^ (1 / (2 * (n : ℝ)))) * ((n : ℝ) * (3 * (n : ℝ)) ^ (n - 2)) :=
          mul_le_mul hdiff_le hsum_le hsum_nn (by positivity)
      _ = 32 * 3 ^ (n + 2) * (n : ℝ) ^ (n + 2) * d ^ (1 / (2 * (n : ℝ))) := hcoeff_eq
  have hba'_le_one : (b - a') / (n : ℝ) ≤ 1 := by
    have hba' : b - a' ≤ (n : ℝ) := by
      linarith [hK.supportMin_le_modelLeft hd, hK.supportMax_sub_supportMin_le hd]
    exact (div_le_one hn_pos).mpr hba'
  have hterm1 : (b - a') / (n : ℝ) * (s a' - c a') ≤
      32 * 3 ^ (n + 2) * (n : ℝ) ^ (n + 2) * d ^ (1 / (2 * (n : ℝ))) := by
    have hs_ca'_nn : 0 ≤ s a' - c a' := by
      dsimp only [s, c]
      exact sub_nonneg.mpr (pow_le_pow_left₀ hca'_nn hca'_le _)
    calc (b - a') / (n : ℝ) * (s a' - c a')
        ≤ 1 * (s a' - c a') := mul_le_mul_of_nonneg_right hba'_le_one hs_ca'_nn
      _ = s a' - c a' := one_mul _
      _ ≤ 32 * 3 ^ (n + 2) * (n : ℝ) ^ (n + 2) * d ^ (1 / (2 * (n : ℝ))) := hpow_diff_le
  have hsec_sub_le : 2 * sectionVol e K 0 - c a' ≤ 3 ^ n * (n : ℝ) ^ (n - 1) := by
    have hk0_le : sectionVol e K 0 ≤ 1 := hK.sectionVol_le_one 0
    have hca'_nn_pow : 0 ≤ c a' := pow_nonneg hca'_nn _
    have h3n_ge2 : 1 ≤ 3 ^ (n - 1) * (n : ℝ) ^ (n - 1) := by
      have h1 : (1 : ℝ) ≤ 3 ^ (n - 1) := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (n - 1) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
      nlinarith
    have h3split : (3 : ℝ) ^ n = 3 * (3 : ℝ) ^ (n - 1) := by
      have hn1 : n = 1 + (n - 1) := by omega
      nth_rw 1 [hn1, pow_add, pow_one]
    calc 2 * sectionVol e K 0 - c a' ≤ 2 * 1 - 0 := sub_le_sub (by linarith) hca'_nn_pow
      _ = 2 := by ring
      _ ≤ 3 * (3 ^ (n - 1) * (n : ℝ) ^ (n - 1)) := by linarith
      _ = 3 ^ n * (n : ℝ) ^ (n - 1) := by rw [h3split]; ring
  have hterm2 : (b' - b) / (n : ℝ) * (2 * sectionVol e K 0 - c a') ≤
      32 * 3 ^ (n + 2) * (n : ℝ) ^ (n + 2) * d ^ (1 / (2 * (n : ℝ))) := by
    have hb'b_nn : 0 ≤ (b' - b) / (n : ℝ) := div_nonneg (sub_nonneg.mpr hbb') hn_pos.le
    have hb'b_div : (b' - b) / (n : ℝ) ≤ 288 * (n : ℝ) * d ^ (1 / (2 * (n : ℝ))) := by
      calc (b' - b) / (n : ℝ)
          ≤ (288 * (n : ℝ) ^ 2 * d ^ (1 / (2 * (n : ℝ)))) / (n : ℝ) :=
            div_le_div_of_nonneg_right (hK.modelRight_sub_supportMax_le hd) hn_pos.le
        _ = 288 * (n : ℝ) * d ^ (1 / (2 * (n : ℝ))) := by
            field_simp [hn_pos.ne']
    have hcoeff_le :
        288 * (n : ℝ) * d ^ (1 / (2 * (n : ℝ))) * (3 ^ n * (n : ℝ) ^ (n - 1)) ≤
          32 * 3 ^ (n + 2) * (n : ℝ) ^ (n + 2) * d ^ (1 / (2 * (n : ℝ))) := by
      have hn_pow : (n : ℝ) * (n : ℝ) ^ (n - 1) = (n : ℝ) ^ n := by
        nth_rw 1 [← pow_one (n : ℝ)]
        rw [← pow_add, show 1 + (n - 1) = n by omega]
      have hnpow_le : (n : ℝ) ^ n ≤ (n : ℝ) ^ (n + 2) :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega)
      have hd_rpow_nn : 0 ≤ d ^ (1 / (2 * (n : ℝ))) :=
        Real.rpow_nonneg hd_nn _
      calc 288 * (n : ℝ) * d ^ (1 / (2 * (n : ℝ))) * (3 ^ n * (n : ℝ) ^ (n - 1))
          = 32 * 3 ^ (n + 2) * ((n : ℝ) * (n : ℝ) ^ (n - 1)) * d ^ (1 / (2 * (n : ℝ))) := by
              rw [pow_add]; ring
        _ = 32 * 3 ^ (n + 2) * (n : ℝ) ^ n * d ^ (1 / (2 * (n : ℝ))) := by rw [hn_pow]
        _ ≤ 32 * 3 ^ (n + 2) * (n : ℝ) ^ (n + 2) * d ^ (1 / (2 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnpow_le (by positivity))
              hd_rpow_nn
    calc (b' - b) / (n : ℝ) * (2 * sectionVol e K 0 - c a')
        ≤ (b' - b) / (n : ℝ) * (3 ^ n * (n : ℝ) ^ (n - 1)) :=
          mul_le_mul_of_nonneg_left hsec_sub_le hb'b_nn
      _ ≤ 288 * (n : ℝ) * d ^ (1 / (2 * (n : ℝ))) * (3 ^ n * (n : ℝ) ^ (n - 1)) :=
          mul_le_mul_of_nonneg_right hb'b_div (by positivity)
      _ ≤ 32 * 3 ^ (n + 2) * (n : ℝ) ^ (n + 2) * d ^ (1 / (2 * (n : ℝ))) := hcoeff_le
  rw [hlasteq]
  linarith

end ProfileComparison

/-! ### Main stability theorems (`Theorem \ref{maintheo}` and `Theorem \ref{groe_theo}`) -/

section MainStability

private lemma sqrt_le_rpow_one_div_two_mul {d : ℝ} (hd_nn : 0 ≤ d) (hd_le : d ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt d ≤ d ^ (1 / (2 * (n : ℝ))) := by
  rw [Real.sqrt_eq_rpow]
  rcases eq_or_lt_of_le hd_nn with rfl | hd_pos
  · have h12 : (1 / 2 : ℝ) ≠ 0 := by norm_num
    have h2n : (1 / (2 * (n : ℝ))) ≠ 0 := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      positivity
    rw [Real.zero_rpow h12, Real.zero_rpow h2n]
  · have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hexp : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le hexp

/-- Quantitative Grünbaum stability for a normalized body:
`aconicity K ≤ 3 ^ (n + 7) * n ^ (n + 2) * (|K ∩ H^+| - q_n) ^ (1 / (2 * n))`. -/
theorem IsNormalizedBody.aconicity_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {e : E} {K : Set E} (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    aconicity K ≤
      3 ^ (Module.finrank ℝ E + 7) * (Module.finrank ℝ E : ℝ) ^ (Module.finrank ℝ E + 2) *
        (volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} - grunbaumConst (Module.finrank ℝ E)) ^
          (1 / (2 * (Module.finrank ℝ E : ℝ))) := by
  set n := Module.finrank ℝ E
  set d := excessRoot e K
  have hd_nn : 0 ≤ d := hK.excessRoot_nonneg hd
  have hd_le1 : d ≤ 1 := hK.excessRoot_le_one hd
  obtain ⟨β, hβ⟩ :=
    exists_mem_hyperplaneSlice_supportMax hK.isCompact hK.nonempty hK.norm_eq_one
  set C := comparisonCone e K β
  have hC_cone : IsCone C := hK.isCone_comparisonCone β
  have hac_le : aconicity K ≤ volume.real (K ∆ C) := by
    have h := aconicity_le_div_of_isCone (K := K) hC_cone
    rwa [hK.volumeReal_eq_one, div_one] at h
  have hsd_eq : volume.real (K ∆ C) =
      ∫ x, |sectionRad e K x ^ (n - 1) - comparisonRad e K β x ^ (n - 1)| :=
    hK.volumeReal_symmDiff_comparisonCone hd hβ
  have hg_int : Integrable (sectionVol e K) :=
    integrable_sectionVol hK.isCompact hK.norm_eq_one
  have hc_int : Integrable (fun x ↦ modelRad e K x ^ (n - 1)) :=
    integrable_modelRad_pow e K hd
  have hs_int : Integrable (fun x ↦ comparisonRad e K β x ^ (n - 1)) :=
    hK.integrable_comparisonRad_pow hd β
  have htri_pt : ∀ x : ℝ,
      |sectionRad e K x ^ (n - 1) - comparisonRad e K β x ^ (n - 1)| ≤
        |modelRad e K x ^ (n - 1) - sectionVol e K x| +
          |modelRad e K x ^ (n - 1) - comparisonRad e K β x ^ (n - 1)| := fun x ↦ by
    rw [sectionRad_pow_eq hd K x, abs_sub_comm (modelRad e K x ^ (n - 1)) (sectionVol e K x)]
    exact abs_sub_le _ _ _
  have hgs_int : Integrable
      (fun x ↦ |sectionRad e K x ^ (n - 1) - comparisonRad e K β x ^ (n - 1)|) := by
    have heq : (fun x ↦ |sectionRad e K x ^ (n - 1) - comparisonRad e K β x ^ (n - 1)|) =
        fun x ↦ |sectionVol e K x - comparisonRad e K β x ^ (n - 1)| :=
      funext fun x ↦ by rw [sectionRad_pow_eq hd K x]
    rw [heq]
    exact (hg_int.sub hs_int).abs
  have hcg_int : Integrable (fun x ↦ |modelRad e K x ^ (n - 1) - sectionVol e K x|) :=
    (hc_int.sub hg_int).abs
  have hcs_int : Integrable
      (fun x ↦ |modelRad e K x ^ (n - 1) - comparisonRad e K β x ^ (n - 1)|) :=
    (hc_int.sub hs_int).abs
  have htri_int :
      ∫ x, |sectionRad e K x ^ (n - 1) - comparisonRad e K β x ^ (n - 1)| ≤
        (∫ x, |modelRad e K x ^ (n - 1) - sectionVol e K x|) +
          ∫ x, |modelRad e K x ^ (n - 1) - comparisonRad e K β x ^ (n - 1)| := by
    rw [← integral_add hcg_int hcs_int]
    exact integral_mono hgs_int (hcg_int.add hcs_int) htri_pt
  have h1 := hK.integral_abs_modelRad_pow_sub_sectionVol_le hd
  have h2 := hK.integral_abs_modelRad_pow_sub_comparisonRad_pow_le hd β
  have hsqrt : Real.sqrt d ≤ d ^ (1 / (2 * (n : ℝ))) :=
    sqrt_le_rpow_one_div_two_mul hd_nn hd_le1 hd
  have h16_le : 16 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt d ≤
      16 * 3 ^ (n + 2) * (n : ℝ) ^ (n + 2) * d ^ (1 / (2 * (n : ℝ))) := by
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hpow_le : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ ((n + 2 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hd
        push_cast
        linarith)
    rw [Real.rpow_natCast] at hpow_le
    have h3pos : (1 : ℝ) ≤ 3 ^ (n + 2) := one_le_pow₀ (by norm_num)
    have hcoeff : 16 * (n : ℝ) ^ (3 / 2 : ℝ) ≤ 16 * 3 ^ (n + 2) * (n : ℝ) ^ (n + 2) := by
      calc 16 * (n : ℝ) ^ (3 / 2 : ℝ)
          ≤ 16 * 1 * (n : ℝ) ^ (n + 2) := by linarith
        _ ≤ 16 * 3 ^ (n + 2) * (n : ℝ) ^ (n + 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3pos (by norm_num)) (by positivity)
    exact mul_le_mul hcoeff hsqrt (Real.sqrt_nonneg d) (by positivity)
  have h80_le : 80 * 3 ^ (n + 2) * (n : ℝ) ^ (n + 2) * d ^ (1 / (2 * (n : ℝ))) ≤
      3 ^ (n + 6) * (n : ℝ) ^ (n + 2) * d ^ (1 / (2 * (n : ℝ))) := by
    have hpow : (3 : ℝ) ^ (n + 6) = 81 * (3 : ℝ) ^ (n + 2) := by
      rw [show n + 6 = 4 + (n + 2) by omega, pow_add]
      norm_num
    have hnn : 0 ≤ (n : ℝ) ^ (n + 2) * d ^ (1 / (2 * (n : ℝ))) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hd_nn _)
    calc 80 * 3 ^ (n + 2) * (n : ℝ) ^ (n + 2) * d ^ (1 / (2 * (n : ℝ)))
        = (80 * 3 ^ (n + 2)) * ((n : ℝ) ^ (n + 2) * d ^ (1 / (2 * (n : ℝ)))) := by ring
      _ ≤ (81 * 3 ^ (n + 2)) * ((n : ℝ) ^ (n + 2) * d ^ (1 / (2 * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ 3 ^ (n + 2) by positivity]) hnn
      _ = 3 ^ (n + 6) * (n : ℝ) ^ (n + 2) * d ^ (1 / (2 * (n : ℝ))) := by rw [← hpow]; ring
  have hd_rpow_le :
      d ^ (1 / (2 * (n : ℝ))) ≤
        3 * (volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} - grunbaumConst n) ^ (1 / (2 * (n : ℝ))) := by
    have hr := Real.rpow_le_rpow hd_nn (hK.excessRoot_le_three_mul hd) (by positivity :
      (0 : ℝ) ≤ 1 / (2 * (n : ℝ)))
    have hdiff_nn : 0 ≤ volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} - grunbaumConst n :=
      sub_nonneg.mpr (hK.grunbaumConst_le_halfspace_nonneg hd)
    rw [Real.mul_rpow (by norm_num) hdiff_nn] at hr
    have h3_le : (3 : ℝ) ^ (1 / (2 * (n : ℝ))) ≤ 3 := by
      have hexp : 1 / (2 * (n : ℝ)) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hd])
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hexp
    exact hr.trans (mul_le_mul_of_nonneg_right h3_le (Real.rpow_nonneg hdiff_nn _))
  have hfinal_eq :
      3 ^ (n + 6) * (n : ℝ) ^ (n + 2) *
          (3 * (volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} - grunbaumConst n) ^ (1 / (2 * (n : ℝ)))) =
        3 ^ (n + 7) * (n : ℝ) ^ (n + 2) *
          (volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} - grunbaumConst n) ^ (1 / (2 * (n : ℝ))) := by
    rw [show n + 7 = (n + 6) + 1 by omega, pow_succ]
    ring
  calc aconicity K ≤ volume.real (K ∆ C) := hac_le
    _ = ∫ x, |sectionRad e K x ^ (n - 1) - comparisonRad e K β x ^ (n - 1)| := hsd_eq
    _ ≤ (∫ x, |modelRad e K x ^ (n - 1) - sectionVol e K x|) +
          ∫ x, |modelRad e K x ^ (n - 1) - comparisonRad e K β x ^ (n - 1)| := htri_int
    _ ≤ 16 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt d +
          64 * 3 ^ (n + 2) * (n : ℝ) ^ (n + 2) * d ^ (1 / (2 * (n : ℝ))) := add_le_add h1 h2
    _ ≤ 80 * 3 ^ (n + 2) * (n : ℝ) ^ (n + 2) * d ^ (1 / (2 * (n : ℝ))) := by linarith
    _ ≤ 3 ^ (n + 6) * (n : ℝ) ^ (n + 2) * d ^ (1 / (2 * (n : ℝ))) := h80_le
    _ ≤ 3 ^ (n + 6) * (n : ℝ) ^ (n + 2) *
          (3 * (volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} - grunbaumConst n) ^ (1 / (2 * (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left hd_rpow_le (by positivity)
    _ = 3 ^ (n + 7) * (n : ℝ) ^ (n + 2) *
          (volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} - grunbaumConst n) ^ (1 / (2 * (n : ℝ))) := hfinal_eq

/-- **Main stability theorem for Grünbaum's inequality**:
for every compact convex body `K` of positive volume in a finite-dimensional real inner product
space `E` of dimension `n = Module.finrank ℝ E ≥ 2` and every nonzero vector `v`,
`aconicity K ≤ 3 ^ (n + 7) * n ^ (n + 2) * (volume.real {x ∈ K | 0 ≤ ⟪v, x - barycenter K⟫} /`
`volume.real K - q_n) ^ (1 / (2 * n))`. -/
theorem grunbaum_stability {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E) {K : Set E} (hK_conv : Convex ℝ K)
    (hK_comp : IsCompact K) (hK_vol : 0 < volume.real K) {v : E} (hv : v ≠ 0) :
    aconicity K ≤
      3 ^ (Module.finrank ℝ E + 7) * (Module.finrank ℝ E : ℝ) ^ (Module.finrank ℝ E + 2) *
        (volume.real {x ∈ K | 0 ≤ ⟪v, x - barycenter K⟫} / volume.real K -
          grunbaumConst (Module.finrank ℝ E)) ^ (1 / (2 * (Module.finrank ℝ E : ℝ))) := by
  obtain ⟨f, hf_norm, hf_half⟩ := exists_affineEquiv_isNormalizedBody hd hK_conv hK_comp hK_vol hv
  rw [← aconicity_image_affineEquiv f K, ← hf_half]
  exact hf_norm.aconicity_le hd

/-- Symmetric opposite-halfspace form of `grunbaum_stability` for
`{x ∈ K | ⟪v, x - barycenter K⟫ ≤ 0}`. -/
theorem grunbaum_stability_nonpos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E) {K : Set E} (hK_conv : Convex ℝ K)
    (hK_comp : IsCompact K) (hK_vol : 0 < volume.real K) {v : E} (hv : v ≠ 0) :
    aconicity K ≤
      3 ^ (Module.finrank ℝ E + 7) * (Module.finrank ℝ E : ℝ) ^ (Module.finrank ℝ E + 2) *
        (volume.real {x ∈ K | ⟪v, x - barycenter K⟫ ≤ 0} / volume.real K -
          grunbaumConst (Module.finrank ℝ E)) ^ (1 / (2 * (Module.finrank ℝ E : ℝ))) := by
  have h := grunbaum_stability hd hK_conv hK_comp hK_vol (v := -v) (neg_ne_zero.mpr hv)
  have hset : {x ∈ K | 0 ≤ ⟪-v, x - barycenter K⟫} = {x ∈ K | ⟪v, x - barycenter K⟫ ≤ 0} := by
    ext x
    simp [inner_neg_left]
  rwa [hset] at h

/-- Specialization of `grunbaum_stability` to `EuclideanSpace ℝ (Fin n)` for `n ≥ 2`. -/
theorem grunbaum_stability_euclidean {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK_vol : 0 < volume.real K) {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    aconicity K ≤
      3 ^ (n + 7) * (n : ℝ) ^ (n + 2) *
        (volume.real {x ∈ K | 0 ≤ ⟪v, x - barycenter K⟫} / volume.real K - grunbaumConst n) ^
          (1 / (2 * (n : ℝ))) := by
  have h := grunbaum_stability (E := EuclideanSpace ℝ (Fin n)) (by simpa using hn) hK_conv
    hK_comp hK_vol hv
  simpa [finrank_euclideanSpace_fin] using h

/-- **Groemer's stability estimate**: deduced from `grunbaum_stability` with
`D(n) = 3 ^ (n + 7) * n ^ (n + 2)` (for `n ≥ 2`) since the Grünbaum excess lies in `[0, 1]`.
Substituting `-v` gives the opposite closed halfspace. -/
theorem groemer_stability :
    ∃ D : ℕ → ℝ, (∀ n : ℕ, 0 < D n) ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E],
        2 ≤ Module.finrank ℝ E →
          ∀ {K : Set E}, Convex ℝ K → IsCompact K → 0 < volume.real K →
            ∀ {v : E}, v ≠ 0 →
              aconicity K ≤ D (Module.finrank ℝ E) *
                (volume.real {x ∈ K | 0 ≤ ⟪v, x - barycenter K⟫} / volume.real K -
                  grunbaumConst (Module.finrank ℝ E)) ^
                    (1 / (2 * (Module.finrank ℝ E : ℝ) ^ 2)) := by
  refine ⟨fun n ↦ if n = 0 then 1 else 3 ^ (n + 7) * (n : ℝ) ^ (n + 2), fun n ↦ ?_, ?_⟩
  · by_cases hn : n = 0
    · simp [hn]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [hn, ↓reduceIte]
      positivity
  · intro E _ _ _ _ _ hd K hK_conv hK_comp hK_vol v hv
    set n := Module.finrank ℝ E
    have hn0 : n ≠ 0 := by omega
    simp only [hn0, ↓reduceIte]
    have hgrun := grunbaum_halfspace_volume (by omega : 1 ≤ n) hK_conv hK_comp hK_vol hv
    rw [← grunbaumConst_def] at hgrun
    set δ : ℝ :=
      volume.real {x ∈ K | 0 ≤ ⟪v, x - barycenter K⟫} / volume.real K - grunbaumConst n
    have hδ_nn : 0 ≤ δ := sub_nonneg.mpr ((le_div_iff₀ hK_vol).mpr hgrun)
    have hhalf_le : volume.real {x ∈ K | 0 ≤ ⟪v, x - barycenter K⟫} ≤ volume.real K :=
      measureReal_mono (sep_subset K _) hK_comp.measure_lt_top.ne
    have hdiv_le : volume.real {x ∈ K | 0 ≤ ⟪v, x - barycenter K⟫} / volume.real K ≤ 1 :=
      (div_le_one hK_vol).mpr hhalf_le
    have hδ_le : δ ≤ 1 := by
      have hq_nn : 0 ≤ grunbaumConst n := (grunbaumConst_pos (by omega)).le
      dsimp only [δ]
      linarith
    have hrpow_le : δ ^ (1 / (2 * (n : ℝ))) ≤ δ ^ (1 / (2 * (n : ℝ) ^ 2)) := by
      rcases eq_or_lt_of_le hδ_nn with h0 | hpos
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have h1 : (1 / (2 * (n : ℝ))) ≠ 0 := by positivity
        have h2 : (1 / (2 * (n : ℝ) ^ 2)) ≠ 0 := by positivity
        rw [← h0, Real.zero_rpow h1, Real.zero_rpow h2]
      · have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
        have h2n2_le : 2 * (n : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
        have hexp : 1 / (2 * (n : ℝ) ^ 2) ≤ 1 / (2 * (n : ℝ)) :=
          one_div_le_one_div_of_le h2n_pos h2n2_le
        exact Real.rpow_le_rpow_of_exponent_ge hpos hδ_le hexp
    have hstab := grunbaum_stability hd hK_conv hK_comp hK_vol hv
    exact hstab.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity))

/-- When `Module.finrank ℝ E = 1`, `aconicity K = 0` so the Grünbaum stability inequality holds
trivially. -/
theorem aconicity_le_of_finrank_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : Module.finrank ℝ E = 1) {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK_vol : 0 < volume.real K) {v : E} :
    aconicity K ≤
      3 ^ (Module.finrank ℝ E + 7) * (Module.finrank ℝ E : ℝ) ^ (Module.finrank ℝ E + 2) *
        (volume.real {x ∈ K | 0 ≤ ⟪v, x - barycenter K⟫} / volume.real K -
          grunbaumConst (Module.finrank ℝ E)) ^ (1 / (2 * (Module.finrank ℝ E : ℝ))) := by
  have hK_ne : K.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hK_vol
  rw [aconicity_eq_zero_of_finrank_eq_one hd hK_conv hK_comp hK_ne]
  have hdiff_nn : 0 ≤ volume.real {x ∈ K | 0 ≤ ⟪v, x - barycenter K⟫} / volume.real K -
      grunbaumConst (Module.finrank ℝ E) := by
    rcases eq_or_ne v 0 with rfl | hv
    · have hset : {x ∈ K | 0 ≤ ⟪(0 : E), x - barycenter K⟫} = K := by
        ext x
        simp
      rw [hset, div_self hK_vol.ne', hd, grunbaumConst_one]
      norm_num
    · have hgrun := grunbaum_halfspace_volume (by omega : 1 ≤ Module.finrank ℝ E) hK_conv
        hK_comp hK_vol hv
      rw [← grunbaumConst_def] at hgrun
      exact sub_nonneg.mpr ((le_div_iff₀ hK_vol).mpr hgrun)
  exact mul_nonneg (by positivity) (Real.rpow_nonneg hdiff_nn _)

end MainStability

/-! ### Concrete non-vacuity witnesses -/

section ConcreteWitnesses

/-- Concrete intended-domain witness on `symmHalfCube2 = [-1/2, 1/2]^2`: satisfies all
hypotheses of `grunbaum_stability_euclidean` (and `IsNormalizedBody`) with positive Grünbaum
excess `1 / 2 - 4 / 9 = 1 / 18`. -/
theorem grunbaum_stability_symmHalfCube2 :
    aconicity symmHalfCube2 ≤
      3 ^ 9 * (2 : ℝ) ^ 4 * ((1 / 18 : ℝ) ^ (1 / 4 : ℝ)) := by
  have he_ne : e₀Two ≠ 0 := norm_ne_zero_iff.mp (norm_e₀Two ▸ one_ne_zero)
  have h := grunbaum_stability_euclidean (n := 2) le_rfl convex_symmHalfCube2
    isCompact_symmHalfCube2 (by rw [volumeReal_symmHalfCube2]; norm_num) he_ne
  rw [barycenter_symmHalfCube2, volumeReal_symmHalfCube2, div_one, grunbaumConst_def] at h
  simp only [sub_zero] at h
  rw [volumeReal_halfspace_symmHalfCube2] at h
  norm_num at h ⊢
  exact h

/-- Concrete strictly-convex non-cone witness on the closed unit disk
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1`: proves all hypotheses of
`grunbaum_stability_euclidean` together with `¬ IsCone`. -/
theorem grunbaum_stability_closedBall_two {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    Convex ℝ K ∧ IsCompact K ∧ 0 < volume.real K ∧ ¬ IsCone K ∧
      aconicity K ≤
        3 ^ 9 * (2 : ℝ) ^ 4 *
          (volume.real {x ∈ K | 0 ≤ ⟪v, x - barycenter K⟫} / volume.real K -
            grunbaumConst 2) ^ (1 / 4 : ℝ) := by
  intro K
  have hconv : Convex ℝ K := convex_closedBall 0 1
  have hcomp : IsCompact K := isCompact_closedBall 0 1
  have hvol : 0 < volume.real K := by
    have hopen : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
    exact ENNReal.toReal_pos
      (lt_of_lt_of_le hopen (measure_mono Metric.ball_subset_closedBall)).ne'
      hcomp.measure_lt_top.ne
  have hnc : ¬ IsCone K :=
    not_isCone_closedBall (by simp : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
  have hstab := grunbaum_stability_euclidean (n := 2) le_rfl hconv hcomp hvol hv
  norm_num only at hstab ⊢
  exact ⟨hconv, hcomp, hvol, hnc, hstab⟩

end ConcreteWitnesses

end Papers.arxiv_2410_12072
