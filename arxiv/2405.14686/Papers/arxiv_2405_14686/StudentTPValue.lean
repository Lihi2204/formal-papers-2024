module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Harary, "Efficient algorithms for the
   sensitivities of the Pearson correlation coefficient and its statistical significance to
   online data", arXiv:2405.14686 (v3), https://arxiv.org/abs/2405.14686. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14686.SampleDomain
public import TauCeti.Probability.Distributions.StudentT.Cdf

/-!
# Student's t-Test and P-Value Monotonicity for the Pearson Correlation Coefficient

Formalizes the two-sided Student's t-test for the Pearson correlation coefficient (`r`) with
degrees of freedom `ν = |D| - 2`, its equivalence to the regularized incomplete beta function,
strict anti-monotonicity in `|r|`, and continuity on `[-1, 1]`.

## Main declarations

* `Papers.«arxiv-2405.14686».tStat`: the Student's t-statistic
  `r * Real.sqrt (ν / (1 - r ^ 2))`.
* `Papers.«arxiv-2405.14686».corrPValue`: two-sided Student's t p-value guarded at `1 ≤ |r|`
  where `p = 0`.
* `Papers.«arxiv-2405.14686».corrPValue_eq_regularizedIncompleteBeta`: exact identity
  `corrPValue ν r = TauCeti.regularizedIncompleteBeta (ν / 2) (1 / 2) (1 - r ^ 2)` for
  `0 < ν` and `|r| ≤ 1`.
* `Papers.«arxiv-2405.14686».corrPValue_strictAnti_abs`,
  `Papers.«arxiv-2405.14686».corrPValue_anti_abs`: strict and weak anti-monotonicity of the
  p-value in `|r|`.
* `Papers.«arxiv-2405.14686».continuousOn_corrPValue`: continuity on `Set.Icc (-1) 1`.
* `Papers.«arxiv-2405.14686».datasetPValue`, `Papers.«arxiv-2405.14686».pNext`,
  `Papers.«arxiv-2405.14686».pNextK`: dataset, single-point updated, and `k`-ary p-values.

## Source correspondence

From `main.tex` (`arXiv:2405.14686v3`):

* `\label{thm:ttest}`: `tStat`, `corrPValue`, `datasetPValue`,
  `datasetPValue_eq_two_mul_tail`, `corrPValue_eq_two_sided_tail`,
  `corrPValue_eq_regularizedIncompleteBeta`.
* `\label{cor:mono}`: `corrPValue_strictAntiOn_Icc`, `corrPValue_strictAnti_abs`,
  `corrPValue_anti_abs`, `datasetPValue_lt_iff_abs_gt`, `datasetPValue_le_iff_abs_ge`.
* `p_n`, `p(D ∪ D')`: `pNext`, `pNextK`, `pNext_eq_datasetPValue_appendOne`,
  `pNextK_one_eq_pNext`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set

namespace Papers.arxiv_2405_14686

/-! ### 1. Student's t-Statistic for Pearson Correlation -/

section TStat

/-- Student's t-statistic `r * Real.sqrt (ν / (1 - r ^ 2))` for Pearson correlation `r` with
`ν` degrees of freedom. Meaningful for `0 < ν` and `|r| < 1`. -/
def tStat (ν r : ℝ) : ℝ :=
  r * Real.sqrt (ν / (1 - r ^ 2))

lemma tStat_def (ν r : ℝ) :
    tStat ν r = r * Real.sqrt (ν / (1 - r ^ 2)) := by rfl

@[simp, grind =]
lemma tStat_zero (ν : ℝ) : tStat ν 0 = 0 := by
  rw [tStat_def, zero_mul]

@[simp, grind =]
lemma tStat_neg (ν r : ℝ) : tStat ν (-r) = -tStat ν r := by
  rw [tStat_def, tStat_def, neg_sq, neg_mul]

lemma abs_tStat (ν r : ℝ) : |tStat ν r| = |r| * Real.sqrt (ν / (1 - r ^ 2)) := by
  rw [tStat_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

lemma sq_tStat {ν r : ℝ} (hν : 0 ≤ ν) (hr : |r| < 1) :
    tStat ν r ^ 2 = r ^ 2 * ν / (1 - r ^ 2) := by
  have hr2 : r ^ 2 < 1 := by
    have := abs_lt.mp hr
    nlinarith
  have hden : 0 < 1 - r ^ 2 := sub_pos.mpr hr2
  rw [tStat_def, mul_pow, Real.sq_sqrt (div_nonneg hν hden.le), mul_div_assoc']

/-- Strict monotonicity of `tStat ν` on `(-1, 1)` when `0 < ν`. -/
theorem strictMonoOn_tStat {ν : ℝ} (hν : 0 < ν) :
    StrictMonoOn (tStat ν) (Set.Ioo (-1) 1) := by
  have hnonneg : StrictMonoOn (tStat ν) (Set.Ico 0 1) := by
    intro a ha b hb hab
    have ha_sq : a ^ 2 < 1 := by nlinarith [ha.1, ha.2]
    have hb_sq : b ^ 2 < 1 := by nlinarith [hb.1, hb.2]
    have hden_b : 0 < 1 - b ^ 2 := sub_pos.mpr hb_sq
    have hden_a : 0 < 1 - a ^ 2 := sub_pos.mpr ha_sq
    have hdiv_lt : ν / (1 - a ^ 2) < ν / (1 - b ^ 2) :=
      div_lt_div_of_pos_left hν hden_b (by nlinarith [ha.1, hab])
    have hsqrt_lt : Real.sqrt (ν / (1 - a ^ 2)) < Real.sqrt (ν / (1 - b ^ 2)) :=
      Real.sqrt_lt_sqrt (div_nonneg hν.le hden_a.le) hdiv_lt
    have hsqrt_b_pos : 0 < Real.sqrt (ν / (1 - b ^ 2)) :=
      Real.sqrt_pos.mpr (div_pos hν hden_b)
    rcases ha.1.eq_or_lt with rfl | ha_pos
    · rw [tStat_zero, tStat_def]
      exact mul_pos hab hsqrt_b_pos
    · rw [tStat_def, tStat_def]
      exact mul_lt_mul hab hsqrt_lt.le (Real.sqrt_pos.mpr (div_pos hν hden_a)) hb.1
  intro a ha b hb hab
  rcases le_or_gt 0 a with ha0 | ha0
  · exact hnonneg ⟨ha0, ha.2⟩ ⟨ha0.trans hab.le, hb.2⟩ hab
  · rcases le_or_gt 0 b with hb0 | hb0
    · have h1 : tStat ν a < 0 := by
        rw [← neg_neg a, tStat_neg, neg_lt_zero]
        have hpos := hnonneg ⟨le_rfl, by norm_num⟩ ⟨(neg_pos.mpr ha0).le, by linarith [ha.1]⟩
          (neg_pos.mpr ha0)
        simpa [tStat_zero] using hpos
      have h2 : 0 ≤ tStat ν b := by
        rcases hb0.eq_or_lt with rfl | hb_pos
        · simp
        · have hpos := hnonneg ⟨le_rfl, by norm_num⟩ ⟨hb0, hb.2⟩ hb_pos
          exact (by simpa [tStat_zero] using hpos : 0 < tStat ν b).le
      exact h1.trans_le h2
    · have hlt := hnonneg ⟨(neg_pos.mpr hb0).le, by linarith [hb.1]⟩
        ⟨(neg_pos.mpr ha0).le, by linarith [ha.1]⟩ (neg_lt_neg hab)
      rw [tStat_neg, tStat_neg] at hlt
      linarith

end TStat

/-! ### 2. Two-Sided Student's t P-Value and Incomplete Beta Identity -/

section CorrPValue

/-- Two-sided Student's t p-value `p = 2 (1 - F_t(|t|, ν))` for Pearson correlation `r` with `ν`
degrees of freedom, guarded to `0` on `1 ≤ |r|`. -/
def corrPValue (ν r : ℝ) : ℝ :=
  if 1 ≤ |r| then 0 else 2 * (1 - cdf (studentTMeasure ν) |tStat ν r|)

lemma corrPValue_def (ν r : ℝ) :
    corrPValue ν r =
      if 1 ≤ |r| then 0 else 2 * (1 - cdf (studentTMeasure ν) |tStat ν r|) := by
  rfl

lemma corrPValue_of_one_le_abs (ν : ℝ) {r : ℝ} (h : 1 ≤ |r|) :
    corrPValue ν r = 0 := by
  rw [corrPValue_def, ite_eq_left h]

lemma corrPValue_of_abs_lt_one (ν : ℝ) {r : ℝ} (h : |r| < 1) :
    corrPValue ν r = 2 * (1 - cdf (studentTMeasure ν) |tStat ν r|) := by
  rw [corrPValue_def, ite_eq_right (not_le.mpr h)]

/-- Equivalence between `corrPValue` and the upper tail of `|T|` under `studentTMeasure ν`. -/
theorem corrPValue_eq_two_sided_tail {ν r : ℝ} (hν : 0 < ν) (hr : |r| < 1) :
    corrPValue ν r = 1 - cdf ((studentTMeasure ν).map (|·|)) |tStat ν r| := by
  have : IsProbabilityMeasure (studentTMeasure ν) := isProbabilityMeasure_studentTMeasure hν
  rw [corrPValue_of_abs_lt_one ν hr,
    Measure.cdf_map_abs_of_isNegInvariant (studentTMeasure ν) (abs_nonneg _)]
  ring

/-- Fundamental identity relating the two-sided Pearson correlation p-value to the regularized
incomplete beta function: `corrPValue ν r = I_{1 - r^2}(ν / 2, 1 / 2)` for `0 < ν` and
`|r| ≤ 1`. -/
theorem corrPValue_eq_regularizedIncompleteBeta {ν r : ℝ} (hν : 0 < ν) (hr : |r| ≤ 1) :
    corrPValue ν r = regularizedIncompleteBeta (ν / 2) (1 / 2) (1 - r ^ 2) := by
  rcases eq_or_lt_of_le hr with hr1 | hrlt
  · have hr_sq : 1 - r ^ 2 = 0 := by
      have : r ^ 2 = 1 := by rw [← sq_abs, hr1, one_pow]
      linarith
    rw [corrPValue_of_one_le_abs ν hr1.ge, hr_sq,
      regularizedIncompleteBeta_eq_zero_of_nonpos (by linarith) (1 / 2) le_rfl]
  · have hcdf := cdf_studentTMeasure_eq hν |tStat ν r|
    rw [ite_eq_right (not_lt.mpr (abs_nonneg _))] at hcdf
    have hsq : |tStat ν r| ^ 2 = r ^ 2 * ν / (1 - r ^ 2) := by
      rw [sq_abs, sq_tStat hν.le hrlt]
    have hr2 : r ^ 2 < 1 := by
      have := abs_lt.mp hrlt
      nlinarith
    have hden : 0 < 1 - r ^ 2 := sub_pos.mpr hr2
    have harg : ν / (ν + |tStat ν r| ^ 2) = 1 - r ^ 2 := by
      rw [hsq]
      field_simp [hν.ne', hden.ne']
      ring
    rw [corrPValue_of_abs_lt_one ν hrlt, hcdf, harg]
    ring

@[simp, grind =]
lemma corrPValue_neg (ν r : ℝ) : corrPValue ν (-r) = corrPValue ν r := by
  simp only [corrPValue_def, abs_neg, tStat_neg]

@[simp, grind =]
lemma corrPValue_abs (ν r : ℝ) : corrPValue ν |r| = corrPValue ν r := by
  rw [corrPValue_def, corrPValue_def, abs_abs]
  simp only [abs_tStat, abs_abs, sq_abs]

/-- At correlation `r = 0`, the two-sided p-value equals `1` whenever `0 < ν`. -/
@[simp]
theorem corrPValue_zero {ν : ℝ} (hν : 0 < ν) : corrPValue ν 0 = 1 := by
  rw [corrPValue_eq_regularizedIncompleteBeta hν (by norm_num)]
  norm_num
  exact regularizedIncompleteBeta_eq_one_of_one_le (by linarith) (by positivity) le_rfl

@[simp]
lemma corrPValue_one (ν : ℝ) : corrPValue ν 1 = 0 :=
  corrPValue_of_one_le_abs ν (by norm_num)

lemma corrPValue_neg_one (ν : ℝ) : corrPValue ν (-1) = 0 :=
  corrPValue_of_one_le_abs ν (by norm_num)

/-- The two-sided p-value `corrPValue ν r` is nonnegative whenever `0 < ν`. -/
theorem corrPValue_nonneg {ν : ℝ} (hν : 0 < ν) (r : ℝ) : 0 ≤ corrPValue ν r := by
  by_cases h : |r| ≤ 1
  · rw [corrPValue_eq_regularizedIncompleteBeta hν h]
    exact regularizedIncompleteBeta_nonneg _ _ _
  · rw [corrPValue_of_one_le_abs ν (not_le.mp h).le]

/-- The two-sided p-value `corrPValue ν r` is at most `1` whenever `0 < ν`. -/
theorem corrPValue_le_one {ν : ℝ} (hν : 0 < ν) (r : ℝ) : corrPValue ν r ≤ 1 := by
  by_cases h : |r| ≤ 1
  · rw [corrPValue_eq_regularizedIncompleteBeta hν h]
    exact regularizedIncompleteBeta_le_one _ _ _
  · rw [corrPValue_of_one_le_abs ν (not_le.mp h).le]
    exact zero_le_one

/-- The two-sided p-value `corrPValue ν r` lies in `[0, 1]` whenever `0 < ν`. -/
theorem corrPValue_mem_Icc {ν : ℝ} (hν : 0 < ν) (r : ℝ) : corrPValue ν r ∈ Set.Icc 0 1 :=
  ⟨corrPValue_nonneg hν r, corrPValue_le_one hν r⟩

/-- Strict anti-monotonicity of `corrPValue ν` on `[0, 1]`. -/
theorem corrPValue_strictAntiOn_Icc {ν : ℝ} (hν : 0 < ν) :
    StrictAntiOn (corrPValue ν) (Set.Icc 0 1) := by
  intro a ha b hb hab
  have ha_abs : |a| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1], ha.2⟩
  have hb_abs : |b| ≤ 1 := abs_le.mpr ⟨by linarith [hb.1], hb.2⟩
  rw [corrPValue_eq_regularizedIncompleteBeta hν ha_abs,
    corrPValue_eq_regularizedIncompleteBeta hν hb_abs]
  have h1 : 1 - b ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hb.1, hb.2], by nlinarith [hb.1]⟩
  have h2 : 1 - a ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [ha.1, ha.2], by nlinarith [ha.1]⟩
  have hlt : 1 - b ^ 2 < 1 - a ^ 2 := by nlinarith [ha.1]
  exact strictMonoOn_regularizedIncompleteBeta (by positivity) (by positivity) h1 h2 hlt

/-- Two-sided p-value decreases strictly as `|r|` increases on `[-1, 1]`. -/
theorem corrPValue_strictAnti_abs {ν r₁ r₂ : ℝ} (hν : 0 < ν) (hr₁ : |r₁| ≤ 1) (hr₂ : |r₂| ≤ 1)
    (hlt : |r₁| < |r₂|) :
    corrPValue ν r₂ < corrPValue ν r₁ := by
  rw [← corrPValue_abs ν r₁, ← corrPValue_abs ν r₂]
  exact corrPValue_strictAntiOn_Icc hν ⟨abs_nonneg r₁, hr₁⟩ ⟨abs_nonneg r₂, hr₂⟩ hlt

/-- Weak anti-monotonicity of `corrPValue ν` in `|r|` on `[-1, 1]`. -/
theorem corrPValue_anti_abs {ν r₁ r₂ : ℝ} (hν : 0 < ν) (hr₂ : |r₂| ≤ 1) (hle : |r₁| ≤ |r₂|) :
    corrPValue ν r₂ ≤ corrPValue ν r₁ := by
  rcases hle.eq_or_lt with heq | hlt
  · rw [← corrPValue_abs ν r₁, ← corrPValue_abs ν r₂, heq]
  · exact (corrPValue_strictAnti_abs hν (hle.trans hr₂) hr₂ hlt).le

/-- Within `[-1, 1]`, `corrPValue ν r = 1` iff `r = 0`. -/
theorem corrPValue_eq_one_iff {ν r : ℝ} (hν : 0 < ν) (hr : |r| ≤ 1) :
    corrPValue ν r = 1 ↔ r = 0 := by
  constructor
  · intro h
    by_contra hr0
    have hlt : corrPValue ν r < corrPValue ν 0 :=
      corrPValue_strictAnti_abs hν (by norm_num) hr (by simpa using abs_pos.mpr hr0)
    rw [corrPValue_zero hν, h] at hlt
    exact lt_irfl_helper hlt
  · rintro rfl
    exact corrPValue_zero hν
where
  lt_irfl_helper {a : ℝ} (h : a < a) : False := lt_irrefl a h

/-- Within `[-1, 1]`, `corrPValue ν r = 0` iff `|r| = 1`. -/
theorem corrPValue_eq_zero_iff {ν r : ℝ} (hν : 0 < ν) (hr : |r| ≤ 1) :
    corrPValue ν r = 0 ↔ |r| = 1 := by
  constructor
  · intro h
    by_contra hr1
    have hlt : |r| < 1 := lt_of_le_of_ne hr hr1
    have hgt : corrPValue ν 1 < corrPValue ν r :=
      corrPValue_strictAnti_abs hν hr (by norm_num) (by simpa using hlt)
    rw [corrPValue_one, h] at hgt
    exact lt_irrefl (0 : ℝ) hgt
  · intro h
    exact corrPValue_of_one_le_abs ν h.ge

/-- Continuity of `corrPValue ν` on `[-1, 1]` when `0 < ν`. -/
theorem continuousOn_corrPValue {ν : ℝ} (hν : 0 < ν) :
    ContinuousOn (corrPValue ν) (Set.Icc (-1) 1) := by
  have hbeta : Continuous (regularizedIncompleteBeta (ν / 2) (1 / 2)) :=
    continuous_regularizedIncompleteBeta (by positivity) (1 / 2)
  have hcont : ContinuousOn (fun r : ℝ ↦ regularizedIncompleteBeta (ν / 2) (1 / 2) (1 - r ^ 2))
      (Set.Icc (-1) 1) :=
    (hbeta.comp (by fun_prop : Continuous fun r : ℝ ↦ 1 - r ^ 2)).continuousOn
  refine hcont.congr fun r hr ↦ ?_
  exact corrPValue_eq_regularizedIncompleteBeta hν (abs_le.mpr hr)

/-- Composition of `corrPValue ν` with a continuous `[-1, 1]`-valued map is continuous. -/
theorem continuous_corrPValue_comp {α : Type*} [TopologicalSpace α] {ν : ℝ} (hν : 0 < ν)
    {f : α → ℝ} (hf : Continuous f) (hb : ∀ a, f a ∈ Set.Icc (-1) 1) :
    Continuous (fun a ↦ corrPValue ν (f a)) :=
  (continuousOn_corrPValue hν).comp_continuous hf hb

end CorrPValue

/-! ### 3. Dataset, Updated, and k-ary P-Values -/

section DatasetPValue

variable {ι : Type*} [Fintype ι]

/-- Two-sided Student's t p-value `p(D)` for the dataset `(x, y)` with `df = |D| - 2`. -/
def datasetPValue (x y : ι → ℝ) : ℝ :=
  corrPValue ((Fintype.card ι : ℝ) - 2) (empiricalCorrelation x y)

lemma datasetPValue_def (x y : ι → ℝ) :
    datasetPValue x y = corrPValue ((Fintype.card ι : ℝ) - 2) (empiricalCorrelation x y) := by
  rfl

/-- Updated p-value `p_n(x_n, y_n) = p(D ∪ {(x_n, y_n)})` with `df = |D| - 1`. -/
def pNext (x y : ι → ℝ) (q : ℝ × ℝ) : ℝ :=
  corrPValue ((Fintype.card ι : ℝ) - 1) (rNext x y q)

lemma pNext_def (x y : ι → ℝ) (q : ℝ × ℝ) :
    pNext x y q = corrPValue ((Fintype.card ι : ℝ) - 1) (rNext x y q) := by
  rfl

/-- Updated `k`-ary p-value `p(D ∪ D')` after appending `k` points `D' : Fin k → ℝ × ℝ`. -/
def pNextK (k : ℕ) (x y : ι → ℝ) (D' : Fin k → ℝ × ℝ) : ℝ :=
  corrPValue ((Fintype.card ι : ℝ) + (k : ℝ) - 2) (rNextK k x y D')

lemma pNextK_def (k : ℕ) (x y : ι → ℝ) (D' : Fin k → ℝ × ℝ) :
    pNextK k x y D' = corrPValue ((Fintype.card ι : ℝ) + (k : ℝ) - 2) (rNextK k x y D') := by
  rfl

/-- `pNext` coincides with `datasetPValue` evaluated on the `appendOne` extension. -/
theorem pNext_eq_datasetPValue_appendOne (x y : ι → ℝ) (q : ℝ × ℝ) :
    pNext x y q = datasetPValue (appendOne x q.1) (appendOne y q.2) := by
  rw [pNext_def, datasetPValue_def, rNext_def, Fintype.card_option, Nat.cast_add, Nat.cast_one]
  ring_nf

/-- `pNextK` coincides with `datasetPValue` evaluated on the `appendMany` extension. -/
theorem pNextK_eq_datasetPValue_appendMany (k : ℕ) (x y : ι → ℝ) (D' : Fin k → ℝ × ℝ) :
    pNextK k x y D' =
      datasetPValue (appendMany x (fun j ↦ (D' j).1)) (appendMany y (fun j ↦ (D' j).2)) := by
  rw [pNextK_def, datasetPValue_def, rNextK_def, Fintype.card_sum, Fintype.card_fin, Nat.cast_add]

/-- Adding a single `k = 1` tuple recovers `pNext`. -/
theorem pNextK_one_eq_pNext (x y : ι → ℝ) (q : ℝ × ℝ) :
    pNextK 1 x y (fun _ ↦ q) = pNext x y q := by
  rw [pNextK_def, pNext_def, rNextK_one_eq_rNext, Nat.cast_one]
  ring_nf

/-- Two-sided Student's t CDF formula for `datasetPValue` when `|r(D)| < 1`. -/
theorem datasetPValue_eq_two_mul_tail {x y : ι → ℝ} (hr : |empiricalCorrelation x y| < 1) :
    datasetPValue x y =
      2 * (1 - cdf (studentTMeasure ((Fintype.card ι : ℝ) - 2))
        |tStat ((Fintype.card ι : ℝ) - 2) (empiricalCorrelation x y)|) :=
  corrPValue_of_abs_lt_one _ hr

/-- Two-sided Student's t tail-probability formula for `datasetPValue` when `|D| ≥ 3` and
`|r(D)| < 1`. -/
theorem datasetPValue_eq_two_sided_tail (hcard : 3 ≤ Fintype.card ι) {x y : ι → ℝ}
    (hr : |empiricalCorrelation x y| < 1) :
    datasetPValue x y =
      1 - cdf ((studentTMeasure ((Fintype.card ι : ℝ) - 2)).map (|·|))
        |tStat ((Fintype.card ι : ℝ) - 2) (empiricalCorrelation x y)| := by
  have hν : (0 : ℝ) < (Fintype.card ι : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  exact corrPValue_eq_two_sided_tail hν hr

/-- When `3 ≤ |D|`, `datasetPValue x y` lies in `[0, 1]`. -/
theorem datasetPValue_mem_Icc (hcard : 3 ≤ Fintype.card ι) (x y : ι → ℝ) :
    datasetPValue x y ∈ Set.Icc 0 1 := by
  have hν : (0 : ℝ) < (Fintype.card ι : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  exact corrPValue_mem_Icc hν _

/-- When `2 ≤ |D|`, `pNext x y q` lies in `[0, 1]`. -/
theorem pNext_mem_Icc (hcard : 2 ≤ Fintype.card ι) (x y : ι → ℝ) (q : ℝ × ℝ) :
    pNext x y q ∈ Set.Icc 0 1 := by
  have hν : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  exact corrPValue_mem_Icc hν _

/-- When `2 ≤ |D|`, `pNext x y q = 1` holds if and only if `rNext x y q = 0`. -/
theorem pNext_eq_one_iff (hcard : 2 ≤ Fintype.card ι) {x y : ι → ℝ} {q : ℝ × ℝ} :
    pNext x y q = 1 ↔ rNext x y q = 0 := by
  have hν : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  exact corrPValue_eq_one_iff hν (abs_rNext_le_one x y q)

/-- Strict anti-monotonicity equivalence for `pNext` in terms of `|rNext|` when `2 ≤ |D|`. -/
theorem pNext_lt_iff_abs_gt (hcard : 2 ≤ Fintype.card ι) {x y : ι → ℝ} {q₁ q₂ : ℝ × ℝ} :
    pNext x y q₂ < pNext x y q₁ ↔ |rNext x y q₁| < |rNext x y q₂| := by
  have hν : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  constructor
  · intro hlt
    by_contra hle
    exact (corrPValue_anti_abs hν (abs_rNext_le_one x y q₁) (not_lt.mp hle)).not_gt hlt
  · intro hlt
    exact corrPValue_strictAnti_abs hν (abs_rNext_le_one x y q₁) (abs_rNext_le_one x y q₂) hlt

/-- Weak anti-monotonicity equivalence for `pNext` in terms of `|rNext|` when `2 ≤ |D|`. -/
theorem pNext_le_iff_abs_ge (hcard : 2 ≤ Fintype.card ι) {x y : ι → ℝ} {q₁ q₂ : ℝ × ℝ} :
    pNext x y q₂ ≤ pNext x y q₁ ↔ |rNext x y q₁| ≤ |rNext x y q₂| := by
  have hν : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  constructor
  · intro hle
    by_contra hlt
    exact (corrPValue_strictAnti_abs hν (abs_rNext_le_one x y q₂) (abs_rNext_le_one x y q₁)
      (not_le.mp hlt)).not_ge hle
  · intro hle
    exact corrPValue_anti_abs hν (abs_rNext_le_one x y q₂) hle

/-- Strict anti-monotonicity equivalence for `datasetPValue` in terms of `|r(D)|` when `3 ≤ |D|`. -/
theorem datasetPValue_lt_iff_abs_gt (hcard : 3 ≤ Fintype.card ι) {x₁ y₁ x₂ y₂ : ι → ℝ} :
    datasetPValue x₂ y₂ < datasetPValue x₁ y₁ ↔
      |empiricalCorrelation x₁ y₁| < |empiricalCorrelation x₂ y₂| := by
  have hν : (0 : ℝ) < (Fintype.card ι : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  constructor
  · intro hlt
    by_contra hle
    exact (corrPValue_anti_abs hν (abs_empiricalCorrelation_le_one x₁ y₁)
      (not_lt.mp hle)).not_gt hlt
  · intro hlt
    exact corrPValue_strictAnti_abs hν (abs_empiricalCorrelation_le_one x₁ y₁)
      (abs_empiricalCorrelation_le_one x₂ y₂) hlt

/-- Weak anti-monotonicity equivalence for `datasetPValue` in terms of `|r(D)|` when `3 ≤ |D|`. -/
theorem datasetPValue_le_iff_abs_ge (hcard : 3 ≤ Fintype.card ι) {x₁ y₁ x₂ y₂ : ι → ℝ} :
    datasetPValue x₂ y₂ ≤ datasetPValue x₁ y₁ ↔
      |empiricalCorrelation x₁ y₁| ≤ |empiricalCorrelation x₂ y₂| := by
  have hν : (0 : ℝ) < (Fintype.card ι : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  constructor
  · intro hle
    by_contra hlt
    exact (corrPValue_strictAnti_abs hν (abs_empiricalCorrelation_le_one x₂ y₂)
      (abs_empiricalCorrelation_le_one x₁ y₁) (not_le.mp hlt)).not_ge hle
  · intro hle
    exact corrPValue_anti_abs hν (abs_empiricalCorrelation_le_one x₂ y₂) hle

/-- Reindexing `(x, y)` by a bijection leaves `pNext` unchanged. -/
theorem pNext_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (x y : ι → ℝ) (q : ℝ × ℝ) :
    pNext (x ∘ e) (y ∘ e) q = pNext x y q := by
  rw [pNext_def, pNext_def, Fintype.card_congr e, rNext_comp_equiv]

end DatasetPValue

end Papers.arxiv_2405_14686
