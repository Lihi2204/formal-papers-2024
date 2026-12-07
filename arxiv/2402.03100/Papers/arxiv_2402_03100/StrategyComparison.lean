module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Bezborodov, Tyll Krueger, Cornelia
   Pokalyuk, Piotr Szymański, Aurélien Velleret, "Inter-city infections and the role of size
   heterogeneity in containment strategies", arXiv:2402.03100 (v4),
   https://arxiv.org/abs/2402.03100v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03100.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Strategy Efficiency and Basic Reproduction Threshold Comparisons

Comparisons between `(U)` and `(P)` in `arXiv:2402.03100v4`: non-Dirac measures, covariance,
rank-one profiles (`a = b + 1`), monotonicity, `γ > 0` existence, efficiency, and `R_0` bounds.

## Main declarations

* `Papers.arxiv_2402_03100.IsNonDirac`, `Papers.arxiv_2402_03100.rankOneProfile`,
  `Papers.arxiv_2402_03100.mul_integral_lt_integral_mul_of_strictMonoOn`,
  `Papers.arxiv_2402_03100.existsUnique_pos_gamma_of_supercriticalP`,
  `Papers.arxiv_2402_03100.expectedInfected_comparison_of_eq_expectedIsolated`,
  `Papers.arxiv_2402_03100.expectedIsolated_comparison_of_eq_expectedInfected`,
  `Papers.arxiv_2402_03100.transmissionMatrix_uniform_entries`,
  `Papers.arxiv_2402_03100.transmissionMatrix_proportional_entries`,
  `Papers.arxiv_2402_03100.cityMomentENNReal_mul_le`,
  `Papers.arxiv_2402_03100.cityMoment_mul_reproFactorU_le_of_nonneg`,
  `Papers.arxiv_2402_03100.pVee_le_of_eq_basicRepro`,
  `Papers.arxiv_2402_03100.pVee_eq_of_eq_basicRepro_rankOne`

## Source correspondence & errata

* `arXiv:2402.03100v4`, `JTB_ELS_Main_content.tex`: `\label{sec_comp}`;
  `JTB_Supplementary_material.tex`:
  `\label{sec_ineq}`,
  `\label{morass2}`. Errata: none in this module.
-/
public section
namespace Papers.arxiv_2402_03100
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
noncomputable section

/-- A measure on `ℝ` is non-Dirac if it does not equal any point mass `Measure.dirac c`. -/
def IsNonDirac (β : Measure ℝ) : Prop := ∀ c : ℝ, β ≠ Measure.dirac c
@[simp] lemma isNonDirac_iff (β : Measure ℝ) : IsNonDirac β ↔ ∀ c : ℝ, β ≠ Measure.dirac c := by rfl
private lemma ae_pos {μ : Measure ℝ} (h0 : μ (Set.Iic 0) = 0) : ∀ᵐ x ∂μ, 0 < x := by
  rw [ae_iff, show {x : ℝ | ¬ 0 < x} = Set.Iic 0 by ext x; simp]; exact h0
/-- Moment integrability interpolation on `[u, v]` for a measure supported on `(0, ∞)`. -/
theorem integrable_rpow_of_mem_Icc {β : Measure ℝ} (hβ0 : β (Set.Iic 0) = 0) {u v s : ℝ}
    (hu : Integrable (fun y ↦ y ^ u) β) (hv : Integrable (fun y ↦ y ^ v) β)
    (hs : s ∈ Set.Icc u v) : Integrable (fun y ↦ y ^ s) β := by
  refine (hu.add hv).mono' (measurable_id.pow_const s).aestronglyMeasurable ?_
  filter_upwards [ae_pos hβ0] with y hy
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hy s), Pi.add_apply]
  exact (le_total y 1).elim
    (fun h ↦ by linarith [Real.rpow_le_rpow_of_exponent_ge hy h hs.1, Real.rpow_pos_of_pos hy v])
    (fun h ↦ by linarith [Real.rpow_le_rpow_of_exponent_le h hs.2, Real.rpow_pos_of_pos hy u])
/-- Moment integrability on `[0, v]` from integrability of `y ^ v` on `(0, ∞)`. -/
theorem integrable_rpow_of_mem_Icc_zero {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ0 : β (Set.Iic 0) = 0) {v s : ℝ} (hv : Integrable (fun y ↦ y ^ v) β)
    (hs : s ∈ Set.Icc 0 v) : Integrable (fun y ↦ y ^ s) β :=
  integrable_rpow_of_mem_Icc hβ0 (by simp) hv hs
/-- A Borel probability measure on `ℝ` is non-Dirac iff the off-diagonal has nonzero square. -/
theorem isNonDirac_iff_prod_ne_zero (β : Measure ℝ) [IsProbabilityMeasure β] :
    IsNonDirac β ↔ (β.prod β) {p : ℝ × ℝ | p.1 ≠ p.2} ≠ 0 := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
    (isOpen_ne_fun continuous_fst continuous_snd).measurableSet
  refine ⟨fun hND h0 ↦ ?_, fun hne c hd ↦
    hne (by simp [hd, Measure.dirac_prod_dirac, Measure.dirac_apply' (c, c) hs])⟩
  rw [Measure.prod_apply hs, lintegral_eq_zero_iff (measurable_measure_prodMk_left hs)] at h0
  rcases h0.exists with ⟨c, hc⟩
  have hc0 : β ({c}ᶜ) = 0 := by simpa [Set.preimage, Set.compl_def, eq_comm] using hc
  refine hND c (Measure.ext fun E hEm ↦ ?_); rw [Measure.dirac_apply' c hEm]
  by_cases hm : c ∈ E
  · have h := measure_add_measure_compl (μ := β) hEm
    rw [measure_mono_null (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hm)) hc0,
      add_zero, measure_univ] at h; simp [hm, h]
  · simp [hm, measure_mono_null (Set.subset_compl_singleton_iff.mpr hm) hc0]
/-- A Borel probability measure on `ℝ` is non-Dirac iff some set has measure in `(0, 1)`. -/
theorem isNonDirac_iff_exists_measurableSet (β : Measure ℝ) [IsProbabilityMeasure β] :
    IsNonDirac β ↔ ∃ A : Set ℝ, MeasurableSet A ∧ 0 < β A ∧ β A < 1 := by
  refine ⟨fun hND ↦ ?_, fun ⟨A, hAm, hA0, hA1⟩ c hd ↦ by
    rw [hd, Measure.dirac_apply' c hAm] at hA0 hA1; by_cases hc : c ∈ A <;> simp [hc] at hA0 hA1⟩
  by_contra! h01; refine (isNonDirac_iff_prod_ne_zero β).mp hND (measure_mono_null
    (t := ⋃ q : ℚ, Set.Iio (q : ℝ) ×ˢ Set.Ioi (q : ℝ) ∪ Set.Ioi (q : ℝ) ×ˢ Set.Iio (q : ℝ))
    (fun _ hp ↦ Set.mem_iUnion.mpr <| (lt_or_gt_of_ne hp).elim
      (fun h ↦ let ⟨q, h1, h2⟩ := exists_rat_btwn h; ⟨q, Or.inl ⟨h1, h2⟩⟩)
      (fun h ↦ let ⟨q, h1, h2⟩ := exists_rat_btwn h; ⟨q, Or.inr ⟨h2, h1⟩⟩))
    (measure_iUnion_null fun q ↦ by
      have hm : β (Set.Iio (q : ℝ)) * β (Set.Ioi (q : ℝ)) = 0 := by
        by_contra hne
        have hl := (measure_mono (μ := β) (show Set.Iio (q : ℝ) ⊆ (Set.Ioi (q : ℝ))ᶜ
          from fun _ hx hy ↦ lt_asymm hx hy)).trans_eq (prob_compl_eq_one_sub measurableSet_Ioi)
        exact not_lt_of_ge (h01 _ measurableSet_Iio (pos_iff_ne_zero.mpr (left_ne_zero_of_mul hne)))
          (hl.trans_lt (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
            (right_ne_zero_of_mul hne)))
      exact measure_union_null (by simp [Measure.prod_prod, hm])
        (by simp [Measure.prod_prod, mul_comm, hm])))
private lemma w_cov {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Set.Iic 0) = 0)
    (hND : IsNonDirac μ) {f g w : ℝ → ℝ} (hwp : ∀ x > 0, 0 < w x) (hfm : StrictMonoOn f (Set.Ioi 0))
    (hgm : StrictMonoOn g (Set.Ioi 0)) (hw : Integrable w μ)
    (hfw : Integrable (fun x ↦ f x * w x) μ) (hgw : Integrable (fun x ↦ g x * w x) μ)
    (hfgw : Integrable (fun x ↦ f x * g x * w x) μ) :
    (∫ x, f x * w x ∂μ) * (∫ x, g x * w x ∂μ) < (∫ x, w x ∂μ) * (∫ x, f x * g x * w x ∂μ) := by
  let A : ℝ × ℝ → ℝ := fun p ↦ f p.1 * g p.1 * w p.1 * w p.2 + w p.1 * (f p.2 * g p.2 * w p.2)
  let B : ℝ × ℝ → ℝ := fun p ↦ f p.1 * w p.1 * (g p.2 * w p.2) + g p.1 * w p.1 * (f p.2 * w p.2)
  let H : ℝ × ℝ → ℝ := fun p ↦ w p.1 * w p.2 * ((f p.1 - f p.2) * (g p.1 - g p.2))
  have hAB : H = fun p ↦ A p - B p := by ext p; dsimp [H, A, B]; ring
  have hA : Integrable A (μ.prod μ) := (hfgw.mul_prod hw).add (hw.mul_prod hfgw)
  have hB : Integrable B (μ.prod μ) := (hfw.mul_prod hgw).add (hgw.mul_prod hfw)
  have hnull : (μ.prod μ) (Set.Iic 0 ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Iic 0) = 0 :=
    measure_union_null (by simp [Measure.prod_prod, h0]) (by simp [Measure.prod_prod, h0])
  have hpos : ∀ {x y}, 0 < x → 0 < y → x ≠ y → 0 < H (x, y) := fun hx hy hn ↦
    mul_pos (mul_pos (hwp _ hx) (hwp _ hy)) <| hn.lt_or_gt.elim
      (fun h ↦ mul_pos_of_neg_of_neg (sub_neg.mpr (hfm hx hy h)) (sub_neg.mpr (hgm hx hy h)))
      (fun h ↦ mul_pos (sub_pos.mpr (hfm hy hx h)) (sub_pos.mpr (hgm hy hx h)))
  have hpi : 0 < ∫ p, H p ∂μ.prod μ := (integral_pos_iff_support_of_nonneg_ae (by
    filter_upwards [ae_iff.mpr <| measure_mono_null (fun _ hp ↦ (not_and_or.mp hp).imp
      (fun h ↦ ⟨not_lt.mp h, trivial⟩) fun h ↦ ⟨trivial, not_lt.mp h⟩) hnull] with ⟨x, y⟩ ⟨hx, hy⟩
    exact if hxy : x = y then by simp [H, hxy] else (hpos hx hy hxy).le) (hAB ▸ hA.sub hB)).mpr <|
      lt_of_lt_of_le (show 0 < (μ.prod μ) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ≠ p.2} by
        by_contra! hl; exact (isNonDirac_iff_prod_ne_zero μ).mp hND (measure_mono_null (fun p hp ↦
          if h1 : 0 < p.1 then if h2 : 0 < p.2 then Or.inl ⟨h1, h2, hp⟩ else
            Or.inr (Or.inr ⟨trivial, not_lt.mp h2⟩) else Or.inr (Or.inl ⟨not_lt.mp h1, trivial⟩))
          (measure_union_null (nonpos_iff_eq_zero.mp hl) hnull)))
        (measure_mono fun _ ⟨h1, h2, hn⟩ ↦ (hpos h1 h2 hn).ne')
  rw [hAB, integral_sub hA hB] at hpi; dsimp [A, B] at hpi
  rw [integral_add (hfgw.mul_prod hw) (hw.mul_prod hfgw), integral_add (hfw.mul_prod hgw)
    (hgw.mul_prod hfw), integral_prod_mul (fun x ↦ f x * g x * w x) w,
    integral_prod_mul w (fun x ↦ f x * g x * w x), integral_prod_mul (fun x ↦ f x * w x)
    (fun x ↦ g x * w x), integral_prod_mul (fun x ↦ g x * w x) (fun x ↦ f x * w x)] at hpi
  linarith
/-- Strict positive covariance on `(0, ∞)` for a non-Dirac probability measure on `(0, ∞)`. -/
theorem mul_integral_lt_integral_mul_of_strictMonoOn {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iic 0) = 0) (hND : IsNonDirac μ) {f g : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ioi 0)) (hg_mono : StrictMonoOn g (Set.Ioi 0))
    (hf : Integrable f μ) (hg : Integrable g μ) (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) < ∫ x, f x * g x ∂μ := by
  simpa using w_cov hμ0 hND (w := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ one_pos) hf_mono hg_mono
    (integrable_const 1) (by simpa using hf) (by simpa using hg) (by simpa using hfg)
/-- Strict negative covariance on `(0, ∞)` when `f` increases and `g` decreases on `(0, ∞)`. -/
theorem integral_mul_lt_mul_integral_of_strictMonoOn_strictAntiOn {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ0 : μ (Set.Iic 0) = 0) (hND : IsNonDirac μ) {f g : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ioi 0)) (hg_anti : StrictAntiOn g (Set.Ioi 0))
    (hf : Integrable f μ) (hg : Integrable g μ) (hfg : Integrable (fun x ↦ f x * g x) μ) :
    ∫ x, f x * g x ∂μ < (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  have h := mul_integral_lt_integral_mul_of_strictMonoOn hμ0 hND hf_mono
    (fun _ hx _ hy hxy ↦ neg_lt_neg (hg_anti hx hy hxy)) hf hg.neg
    (by simpa [mul_neg] using hfg.neg)
  simp only [integral_neg, mul_neg] at h; linarith

/-! ### Rank-one profiles, shifted moments, monotonicity, and strategy efficiency comparison -/

/-- Parametric rank-one infection probability profile `\pi_\gamma(x) = 1 - \exp(-\gamma x^a)`. -/
def rankOneProfile (a γ x : ℝ) : ℝ := 1 - Real.exp (-γ * x ^ a)
lemma rankOneProfile_def (a γ : ℝ) :
    rankOneProfile a γ = fun x ↦ 1 - Real.exp (-γ * x ^ a) := by rfl
@[simp] lemma rankOneProfile_apply (a γ x : ℝ) :
    rankOneProfile a γ x = 1 - Real.exp (-γ * x ^ a) := by rfl
/-- Shifted profile moment `\mathcal{Z}^\star_\zeta = \int x^\zeta \pi_\gamma(x) \beta(dx)`. -/
def shiftedMomentStar (β : Measure ℝ) (a γ ζ : ℝ) : ℝ := ∫ x, x ^ ζ * rankOneProfile a γ x ∂β
lemma shiftedMomentStar_def (β : Measure ℝ) (a γ ζ : ℝ) :
    shiftedMomentStar β a γ ζ = ∫ x, x ^ ζ * rankOneProfile a γ x ∂β := by rfl
/-- Auxiliary shifted moment `\mathcal{Z}^\ltimes_\zeta = \int x^\zeta x^{a-1} \pi_\gamma`. -/
def shiftedMomentLtimes (β : Measure ℝ) (a γ ζ : ℝ) : ℝ :=
  ∫ x, x ^ ζ * x ^ (a - 1) * rankOneProfile a γ x ∂β
lemma shiftedMomentLtimes_def (β : Measure ℝ) (a γ ζ : ℝ) :
    shiftedMomentLtimes β a γ ζ = ∫ x, x ^ ζ * x ^ (a - 1) * rankOneProfile a γ x ∂β := by rfl
private lemma rop_pos {a γ x : ℝ} (hγ : 0 < γ) (hx : 0 < x) : 0 < rankOneProfile a γ x := by
  rw [rankOneProfile_apply, sub_pos, Real.exp_lt_one_iff]; nlinarith [Real.rpow_pos_of_pos hx a]
private lemma int_mul_rop {β : Measure ℝ} (h0 : β (Set.Iic 0) = 0) {h : ℝ → ℝ} (hh : Integrable h β)
    (a : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) : Integrable (fun x ↦ h x * rankOneProfile a γ x) β := by
  refine hh.mono (hh.aestronglyMeasurable.mul (measurable_const.sub (measurable_const.mul
    (measurable_id.pow_const a)).exp).aestronglyMeasurable) ?_
  filter_upwards [ae_pos h0] with x hx
  rw [norm_mul, Real.norm_eq_abs (rankOneProfile a γ x), abs_of_nonneg (by
    rw [rankOneProfile_apply, sub_nonneg, Real.exp_le_one_iff]
    nlinarith [Real.rpow_pos_of_pos hx a])]
  exact mul_le_of_le_one_right (norm_nonneg (h x))
    (by rw [rankOneProfile_apply]; linarith [Real.exp_pos (-γ * x ^ a)])
private lemma int_pos_Ioi {β : Measure ℝ} [IsProbabilityMeasure β] (h0 : β (Set.Iic 0) = 0)
    {F : ℝ → ℝ} (hF : Integrable F β) (hp : ∀ x > 0, 0 < F x) : 0 < ∫ x, F x ∂β :=
  (integral_pos_iff_support_of_nonneg_ae (by filter_upwards [ae_pos h0] with x h; exact (hp x h).le)
    hF).mpr (((by rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, h0, tsub_zero] :
      β (Set.Ioi 0) = 1) ▸ one_pos).trans_le (measure_mono fun x hx ↦ (hp x hx).ne'))
private lemma int_mul_rop_pos {β : Measure ℝ} [IsProbabilityMeasure β] (h0 : β (Set.Iic 0) = 0)
    {h : ℝ → ℝ} (hh : Integrable h β) (hp : ∀ x > 0, 0 < h x) (a : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    0 < ∫ x, h x * rankOneProfile a γ x ∂β :=
  int_pos_Ioi h0 (int_mul_rop h0 hh a hγ.le) fun x hx ↦ mul_pos (hp x hx) (rop_pos hγ hx)
/-- Identity connecting `shiftedMomentLtimes` and `shiftedMomentStar` on `(0, ∞)`. -/
theorem shiftedMomentLtimes_eq_shiftedMomentStar {β : Measure ℝ} (hβ0 : β (Set.Iic 0) = 0)
    (a γ ζ : ℝ) : shiftedMomentLtimes β a γ ζ = shiftedMomentStar β a γ (ζ + a - 1) :=
  integral_congr_ae (by filter_upwards [ae_pos hβ0] with x h; rw [← Real.rpow_add h, add_sub_assoc])
private lemma zStar_cov {β : Measure ℝ} [IsProbabilityMeasure β] (h0 : β (Set.Iic 0) = 0)
    (hND : IsNonDirac β) {a γ : ℝ} (hγ : 0 < γ) (h1 : Integrable (fun x ↦ x) β) {g : ℝ → ℝ}
    (hgm : StrictMonoOn g (Set.Ioi 0)) (hg : Integrable g β)
    (hfg : Integrable (fun x ↦ x * g x * rankOneProfile a γ x) β) :
    shiftedMomentStar β a γ 1 * (∫ x, g x * rankOneProfile a γ x ∂β) <
      shiftedMomentStar β a γ 0 * ∫ x, x * g x * rankOneProfile a γ x ∂β := by
  rw [show shiftedMomentStar β a γ 0 = ∫ x, rankOneProfile a γ x ∂β by
      simp [shiftedMomentStar_def, -rankOneProfile_apply],
    show shiftedMomentStar β a γ 1 = ∫ x, x * rankOneProfile a γ x ∂β from
      integral_congr_ae (by filter_upwards [ae_pos h0] with x _; rw [Real.rpow_one])]
  exact w_cov (f := fun x ↦ x) h0 hND (fun _ hx ↦ rop_pos hγ hx) (fun _ _ _ _ h ↦ h) hgm
    (by simpa [-rankOneProfile_apply] using int_mul_rop h0 (integrable_const (1 : ℝ)) a hγ.le)
    (int_mul_rop h0 h1 a hγ.le) (int_mul_rop h0 hg a hγ.le) hfg
/-- Strict shifted-moment inequality when `1 < a` and `γ > 0` for a non-Dirac `β`. -/
theorem shiftedMomentStar_mul_lt_of_one_lt {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ0 : β (Set.Iic 0) = 0) (hND : IsNonDirac β) {a γ : ℝ} (ha : 1 < a) (hγ : 0 < γ)
    (hInt1 : Integrable (fun x ↦ x) β) (hInt_a : Integrable (fun x ↦ x ^ a) β)
    (hInt_am1 : Integrable (fun x ↦ x ^ (a - 1)) β) :
    shiftedMomentStar β a γ 1 * shiftedMomentStar β a γ (a - 1) <
      shiftedMomentStar β a γ 0 * shiftedMomentStar β a γ a := by
  have hfg : (fun x ↦ x * x ^ (a - 1) * rankOneProfile a γ x) =ᵐ[β]
      fun x ↦ x ^ a * rankOneProfile a γ x := by filter_upwards [ae_pos hβ0] with x hx; rw [
    ← Real.rpow_one_add' hx.le (by linarith), add_sub_cancel]
  simpa [shiftedMomentStar_def, integral_congr_ae hfg, -rankOneProfile_apply] using
    zStar_cov hβ0 hND hγ hInt1 (fun _ hx _ _ h ↦ Real.rpow_lt_rpow hx.le h (sub_pos.mpr ha))
      hInt_am1 ((int_mul_rop hβ0 hInt_a a hγ.le).congr hfg.symm)
/-- Strict auxiliary shifted-moment inequality when `a < 1` and `γ > 0` for a non-Dirac `β`. -/
theorem shiftedMomentLtimes_mul_lt_of_lt_one {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ0 : β (Set.Iic 0) = 0) (hND : IsNonDirac β) {a γ : ℝ} (ha : a < 1) (hγ : 0 < γ)
    (hInt1 : Integrable (fun x ↦ x) β) (hInt_a : Integrable (fun x ↦ x ^ a) β)
    (hInt_am1 : Integrable (fun x ↦ x ^ (a - 1)) β) :
    shiftedMomentLtimes β a γ (1 - a) * shiftedMomentLtimes β a γ 1 <
      shiftedMomentLtimes β a γ 0 * shiftedMomentLtimes β a γ (2 - a) := by
  have hfg : (fun x ↦ x * (-x ^ (a - 1)) * rankOneProfile a γ x) =ᵐ[β]
      fun x ↦ -(x ^ a * rankOneProfile a γ x) := by
    filter_upwards [ae_pos hβ0] with x hx
    rw [mul_neg, neg_mul, show x * x ^ (a - 1) = x ^ a by
      conv_rhs => rw [show a = 1 + (a - 1) by ring, Real.rpow_add hx, Real.rpow_one]]
  have hc := zStar_cov hβ0 hND hγ hInt1
    (fun _ hx _ _ h ↦ neg_lt_neg (Real.rpow_lt_rpow_of_neg hx h (by linarith)))
    hInt_am1.neg ((int_mul_rop hβ0 hInt_a a hγ.le).neg.congr hfg.symm)
  rw [integral_congr_ae hfg, integral_neg, show (∫ x, -x ^ (a - 1) * rankOneProfile a γ x ∂β) =
      -shiftedMomentStar β a γ (a - 1) by simp [shiftedMomentStar_def, neg_mul, integral_neg,
        -rankOneProfile_apply], ← shiftedMomentStar_def] at hc
  simp_rw [shiftedMomentLtimes_eq_shiftedMomentStar hβ0]; ring_nf at hc ⊢; linarith
private lemma rop_fp_aux {β : Measure ℝ} (h0 : β (Set.Iic 0) = 0) {c q a : ℝ} {π : ℝ → ℝ}
    (hpt : ∀ x > 0, π x = rankOneProfile a (c * ∫ y, y ^ q * π y ∂β) x) :
    (∀ x > 0, π x = rankOneProfile a (c * ∫ y, y ^ q * π y ∂β) x) ∧
      c * ∫ y, y ^ q * π y ∂β =
        c * ∫ y, y ^ q * rankOneProfile a (c * ∫ y, y ^ q * π y ∂β) y ∂β :=
  ⟨hpt, congrArg (c * ·)
    (integral_congr_ae <| by filter_upwards [ae_pos h0] with y h; rw [hpt y h])⟩
/-- Rank-one fixed-point reduction under strategy `(P)` when `a = b + 1`. -/
theorem eq_rankOneProfile_of_infectionOpP {kB pVee a b : ℝ} {β : Measure ℝ}
    (hβ0 : β (Set.Iic 0) = 0) (hab : a = b + 1) {πP : ℝ → ℝ}
    (hfp : ∀ x > 0, πP x = infectionOpP kB pVee a b β πP x) :
    let γP := 2 * kB * pVee * ∫ y, y ^ a * πP y ∂β
    (∀ x > 0, πP x = rankOneProfile a γP x) ∧
      γP = 2 * kB * pVee * ∫ y, y ^ a * rankOneProfile a γP y ∂β :=
  rop_fp_aux hβ0 fun x hx ↦ by
    rw [hfp x hx, infectionOpP_apply, ← hab, rankOneProfile_apply]; ring_nf
/-- Rank-one fixed-point reduction under strategy `(U)` when `a = b + 1`. -/
theorem eq_rankOneProfile_of_infectionOpU {kB lVee a b : ℝ} {β : Measure ℝ}
    (hβ0 : β (Set.Iic 0) = 0) (hab : a = b + 1) {πU : ℝ → ℝ}
    (hfp : ∀ x > 0, πU x = infectionOpU kB lVee a b β πU x) :
    let γU := 2 * kB * lVee * ∫ y, y ^ (a - 1) * πU y ∂β
    (∀ x > 0, πU x = rankOneProfile a γU x) ∧
      γU = 2 * kB * lVee * ∫ y, y ^ (a - 1) * rankOneProfile a γU y ∂β :=
  rop_fp_aux hβ0 fun x hx ↦ by
    have hb : b = a - 1 := by linarith
    rw [hfp x hx, infectionOpU_apply, ← hab, hb, rankOneProfile_apply]; ring_nf
/-- Proportional threshold value `pVee` calibrated to a rank-one parameter `γ`. -/
def pVeeOfGamma (kB a : ℝ) (β : Measure ℝ) (γ : ℝ) : ℝ :=
  γ / (2 * kB * ∫ y, y ^ a * rankOneProfile a γ y ∂β)
lemma pVeeOfGamma_def (kB a : ℝ) (β : Measure ℝ) :
    pVeeOfGamma kB a β = fun γ ↦ γ / (2 * kB * ∫ y, y ^ a * rankOneProfile a γ y ∂β) := by rfl
@[simp] lemma pVeeOfGamma_apply (kB a : ℝ) (β : Measure ℝ) (γ : ℝ) :
    pVeeOfGamma kB a β γ = γ / (2 * kB * ∫ y, y ^ a * rankOneProfile a γ y ∂β) := by rfl
/-- Uniform threshold value `lVee` calibrated to a rank-one parameter `γ`. -/
def lVeeOfGamma (kB a : ℝ) (β : Measure ℝ) (γ : ℝ) : ℝ :=
  γ / (2 * kB * ∫ y, y ^ (a - 1) * rankOneProfile a γ y ∂β)
lemma lVeeOfGamma_def (kB a : ℝ) (β : Measure ℝ) :
    lVeeOfGamma kB a β = fun γ ↦ γ / (2 * kB * ∫ y, y ^ (a - 1) * rankOneProfile a γ y ∂β) := by rfl
@[simp] lemma lVeeOfGamma_apply (kB a : ℝ) (β : Measure ℝ) (γ : ℝ) :
    lVeeOfGamma kB a β γ = γ / (2 * kB * ∫ y, y ^ (a - 1) * rankOneProfile a γ y ∂β) := by rfl
private lemma anti_div_gamma {β : Measure ℝ} [IsProbabilityMeasure β] (h0 : β (Set.Iic 0) = 0)
    {w : ℝ → ℝ} (hw : Integrable w β) (hwp : ∀ y > 0, 0 < w y) (a : ℝ) :
    StrictAntiOn (fun γ ↦ ∫ y, w y * (rankOneProfile a γ y / γ) ∂β) (Set.Ioi 0) := by
  have haux : StrictAntiOn (fun t : ℝ ↦ (1 - Real.exp (-t)) / t) (Set.Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0) ((continuousOn_const.sub
      (Real.continuous_exp.comp continuous_neg).continuousOn).div continuousOn_id
        fun _ ht ↦ ht.ne') fun t ht ↦ by
      rw [interior_Ioi] at ht
      have hd : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-s)) / s)
          (((0 - Real.exp (-t) * -1) * t - (1 - Real.exp (-t)) * 1) / t ^ 2) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_neg t).exp).div (hasDerivAt_id t) ht.ne'
      have heq : deriv (fun s : ℝ ↦ (1 - Real.exp (-s)) / s) t =
          Real.exp (-t) * (t + 1 - Real.exp t) / t ^ 2 := by
        have : Real.exp (-t) * Real.exp t = 1 := by simp [← Real.exp_add]
        rw [hd.deriv]; congr 1; linarith
      exact heq ▸ div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos _)
        (sub_neg.mpr (Real.add_one_lt_exp ht.ne'))) (sq_pos_of_pos ht)
  intro γ₁ hγ₁ γ₂ hγ₂ h12
  have hd : ∀ {γ : ℝ}, 0 < γ → Integrable (fun y ↦ w y * (rankOneProfile a γ y / γ)) β :=
    fun {γ} hγ ↦ by
      simpa [mul_div_assoc, -rankOneProfile_apply] using (int_mul_rop h0 hw a hγ.le).div_const γ
  rw [← sub_pos, ← integral_sub (hd hγ₁) (hd hγ₂)]
  refine int_pos_Ioi h0 ((hd hγ₁).sub (hd hγ₂)) fun y hy ↦ ?_
  have hya := Real.rpow_pos_of_pos hy a
  have heq : ∀ {γ : ℝ}, 0 < γ →
      rankOneProfile a γ y / γ = y ^ a * ((1 - Real.exp (-(γ * y ^ a))) / (γ * y ^ a)) :=
    fun hγ ↦ by rw [rankOneProfile_apply, neg_mul]; field_simp [hya.ne', hγ.ne']
  rw [heq hγ₁, heq hγ₂, ← mul_sub, ← mul_sub]; exact mul_pos (hwp y hy) (mul_pos hya
    (sub_pos.mpr (haux (mul_pos hγ₁ hya) (mul_pos hγ₂ hya) (mul_lt_mul_of_pos_right h12 hya))))
private lemma mono_mul_rop {β : Measure ℝ} [IsProbabilityMeasure β] (h0 : β (Set.Iic 0) = 0)
    {w : ℝ → ℝ} (hw : Integrable w β) (hp : ∀ y > 0, 0 < w y) (a : ℝ) :
    StrictMonoOn (fun γ ↦ ∫ y, w y * rankOneProfile a γ y ∂β) (Set.Ioi 0) :=
  fun γ₁ hγ₁ γ₂ hγ₂ h12 ↦ by
  have h₁ := int_mul_rop h0 hw a hγ₁.le; have h₂ := int_mul_rop h0 hw a hγ₂.le
  rw [← sub_pos, ← integral_sub h₂ h₁]; refine int_pos_Ioi h0 (h₂.sub h₁) fun y hy ↦ ?_
  rw [← mul_sub, rankOneProfile_apply, rankOneProfile_apply, sub_sub_sub_cancel_left]
  exact mul_pos (hp y hy)
    (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith [Real.rpow_pos_of_pos hy a])))
private lemma mono_gamma_div {kB a q : ℝ} {β : Measure ℝ} [IsProbabilityMeasure β]
    (h0 : β (Set.Iic 0) = 0) (hkB : 0 < kB) (hq : Integrable (fun y ↦ y ^ q) β) :
    (∀ γ > 0, 0 < γ / (2 * kB * ∫ y, y ^ q * rankOneProfile a γ y ∂β)) ∧
      StrictMonoOn (fun γ ↦ γ / (2 * kB * ∫ y, y ^ q * rankOneProfile a γ y ∂β)) (Set.Ioi 0) := by
  have hp : ∀ γ > 0, 0 < ∫ y, y ^ q * rankOneProfile a γ y ∂β := fun γ hγ ↦
    int_mul_rop_pos h0 hq (fun y hy ↦ Real.rpow_pos_of_pos hy q) a hγ
  refine ⟨fun γ hγ ↦ div_pos hγ (by positivity [hp γ hγ]), fun γ₁ hγ₁ γ₂ hγ₂ h12 ↦ ?_⟩
  have eqi : ∀ {γ : ℝ}, 0 < γ → γ / (2 * kB * ∫ y, y ^ q * rankOneProfile a γ y ∂β) =
      (2 * kB * ∫ y, y ^ q * (rankOneProfile a γ y / γ) ∂β)⁻¹ := fun {γ} hγ ↦ by
    simp_rw [← mul_div_assoc, integral_div]; field_simp [hγ.ne', hkB.ne', (hp γ hγ).ne']
  have hpos : ∀ {γ : ℝ}, 0 < γ → 0 < 2 * kB * ∫ y, y ^ q * (rankOneProfile a γ y / γ) ∂β :=
    fun {γ} hγ ↦ by simp_rw [← mul_div_assoc, integral_div]; positivity [hp γ hγ]
  dsimp only; rw [eqi hγ₁, eqi hγ₂]
  exact inv_strictAnti₀ (hpos hγ₂) <| mul_lt_mul_of_pos_left
    (anti_div_gamma h0 hq (fun y hy ↦ Real.rpow_pos_of_pos hy q) a hγ₁ hγ₂ h12) (by positivity)
/-- Positivity and strict monotonicity of `pVeeOfGamma kB a β` on `(0, ∞)`. -/
theorem strictMonoOn_pVeeOfGamma {kB a : ℝ} {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ0 : β (Set.Iic 0) = 0) (hkB : 0 < kB) (hInt_a : Integrable (fun y ↦ y ^ a) β) :
    (∀ γ > 0, 0 < pVeeOfGamma kB a β γ) ∧ StrictMonoOn (pVeeOfGamma kB a β) (Set.Ioi 0) :=
  mono_gamma_div hβ0 hkB hInt_a
/-- Positivity and strict monotonicity of `lVeeOfGamma kB a β` on `(0, ∞)`. -/
theorem strictMonoOn_lVeeOfGamma {kB a : ℝ} {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ0 : β (Set.Iic 0) = 0) (hkB : 0 < kB) (hInt_am1 : Integrable (fun y ↦ y ^ (a - 1)) β) :
    (∀ γ > 0, 0 < lVeeOfGamma kB a β γ) ∧ StrictMonoOn (lVeeOfGamma kB a β) (Set.Ioi 0) :=
  mono_gamma_div hβ0 hkB hInt_am1
/-- Strict monotonicity of `γ ↦ expectedIsolated (rankOneProfile a γ) β` on `(0, ∞)`. -/
theorem strictMonoOn_expectedIsolated_rankOneProfile {a : ℝ} {β : Measure ℝ}
    [IsProbabilityMeasure β] (hβ0 : β (Set.Iic 0) = 0) (hInt1 : Integrable (fun x ↦ x) β) :
    StrictMonoOn (fun γ ↦ expectedIsolated (rankOneProfile a γ) β) (Set.Ioi 0) := by
  simp_rw [expectedIsolated_def]; exact mono_mul_rop hβ0 hInt1 (fun _ hy ↦ hy) a
/-- Strict monotonicity of `expectedInfectedP` along the calibrated rank-one family on `(0, ∞)`. -/
theorem strictMonoOn_expectedInfectedP_rankOneProfile {kB a : ℝ} {β : Measure ℝ}
    [IsProbabilityMeasure β] (hβ0 : β (Set.Iic 0) = 0) (hkB : 0 < kB)
    (hInt1 : Integrable (fun x ↦ x) β) (hInt_a : Integrable (fun y ↦ y ^ a) β) :
    StrictMonoOn (fun γ ↦ expectedInfectedP (pVeeOfGamma kB a β γ) (rankOneProfile a γ) β)
      (Set.Ioi 0) := by
  rcases strictMonoOn_pVeeOfGamma hβ0 hkB hInt_a with ⟨hp_pos, hp_mono⟩
  intro γ₁ hγ₁ γ₂ hγ₂ h12
  simp_rw [expectedInfectedP_def, mul_assoc, integral_const_mul, ← expectedIsolated_def]
  exact mul_lt_mul'' (hp_mono hγ₁ hγ₂ h12)
    (strictMonoOn_expectedIsolated_rankOneProfile hβ0 hInt1 hγ₁ hγ₂ h12) (hp_pos γ₁ hγ₁).le
    (by rw [expectedIsolated_def]; exact (int_mul_rop_pos hβ0 hInt1 (fun _ hy ↦ hy) a hγ₁).le)
/-- Strict monotonicity of `expectedInfectedU` along the calibrated rank-one family on `(0, ∞)`. -/
theorem strictMonoOn_expectedInfectedU_rankOneProfile {kB a : ℝ} {β : Measure ℝ}
    [IsProbabilityMeasure β] (hβ0 : β (Set.Iic 0) = 0) (hkB : 0 < kB)
    (hInt_am1 : Integrable (fun y ↦ y ^ (a - 1)) β) :
    StrictMonoOn (fun γ ↦ expectedInfectedU (lVeeOfGamma kB a β γ) (rankOneProfile a γ) β)
      (Set.Ioi 0) := by
  rcases strictMonoOn_lVeeOfGamma hβ0 hkB hInt_am1 with ⟨hl_pos, hl_mono⟩
  intro γ₁ hγ₁ γ₂ hγ₂ h12
  have heq : ∀ γ, expectedInfectedU (lVeeOfGamma kB a β γ) (rankOneProfile a γ) β =
      lVeeOfGamma kB a β γ * ∫ x, (1 : ℝ) * rankOneProfile a γ x ∂β :=
    fun _ ↦ by simp [expectedInfectedU_def, integral_const_mul, -rankOneProfile_apply]
  dsimp only; rw [heq γ₁, heq γ₂]
  exact mul_lt_mul'' (hl_mono hγ₁ hγ₂ h12) (mono_mul_rop hβ0 (integrable_const (1 : ℝ))
    (fun _ _ ↦ one_pos) a hγ₁ hγ₂ h12) (hl_pos γ₁ hγ₁).le
    (int_mul_rop_pos hβ0 (integrable_const (1 : ℝ)) (fun _ _ ↦ one_pos) a hγ₁).le
/-- Existence and uniqueness of `γ > 0` in the supercritical rank-one `(P)` regime. -/
theorem existsUnique_pos_gamma_of_supercriticalP {kB pVee a : ℝ} {β : Measure ℝ}
    [IsProbabilityMeasure β] (hβ0 : β (Set.Iic 0) = 0) (hkB : 0 < kB) (hpVee : 0 < pVee)
    (hInt2a : Integrable (fun y ↦ y ^ (2 * a)) β)
    (hsuper : 1 < 2 * kB * pVee * cityMoment β (2 * a)) :
    ∃! γ : ℝ, 0 < γ ∧ γ = 2 * kB * pVee * ∫ y, y ^ a * rankOneProfile a γ y ∂β := by
  have hIa : Integrable (fun y ↦ y ^ a) β := (le_total 0 a).elim
    (fun ha ↦ integrable_rpow_of_mem_Icc_zero hβ0 hInt2a ⟨ha, by linarith⟩)
    (fun ha ↦ integrable_rpow_of_mem_Icc hβ0 hInt2a (by simp) ⟨by linarith, ha⟩)
  let g : ℝ → ℝ := fun γ ↦ ∫ y, y ^ a * (rankOneProfile a γ y / γ) ∂β
  have hiff : ∀ {γ : ℝ}, 0 < γ → (γ = 2 * kB * pVee * ∫ y, y ^ a * rankOneProfile a γ y ∂β ↔
      g γ = 1 / (2 * kB * pVee)) := fun {γ} hγ ↦ by
    rw [show g γ = (∫ y, y ^ a * rankOneProfile a γ y ∂β) / γ by
      dsimp [g]; simp_rw [← mul_div_assoc, integral_div]]
    constructor <;> intro h <;> field_simp [hγ.ne', hkB.ne', hpVee.ne'] at h ⊢ <;> linarith
  have hm : ∀ γ, AEStronglyMeasurable (fun y ↦ y ^ a * (rankOneProfile a γ y / γ)) β := fun γ ↦
    ((measurable_id.pow_const a).mul ((measurable_const.sub (measurable_const.mul
      (measurable_id.pow_const a)).exp).div_const γ)).aestronglyMeasurable
  have hd : ∀ γ > 0, ∀ᵐ y ∂β, ‖y ^ a * (rankOneProfile a γ y / γ)‖ ≤ y ^ (2 * a) := fun γ hγ ↦ by
    filter_upwards [ae_pos hβ0] with y hy; have hya := Real.rpow_pos_of_pos hy a
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hya (div_pos (rop_pos hγ hy) hγ)),
      ← show y ^ a * y ^ a = y ^ (2 * a) by rw [← Real.rpow_add hy]; ring_nf]
    exact mul_le_mul_of_nonneg_left (by
      rw [rankOneProfile_apply, div_le_iff₀ hγ]; linarith [Real.add_one_le_exp (-γ * y ^ a)]) hya.le
  have hseq : Tendsto (fun n : ℕ ↦ g (1 / ((n : ℝ) + 1))) atTop (𝓝 (cityMoment β (2 * a))) := by
    rw [cityMoment_def]; refine tendsto_integral_of_dominated_convergence (fun y ↦ y ^ (2 * a))
      (fun _ ↦ hm _) hInt2a (fun _ ↦ hd _ (by positivity)) ?_
    filter_upwards [ae_pos hβ0] with y hy
    have hlim : Tendsto (fun γ : ℝ ↦ rankOneProfile a γ y / γ) (𝓝[≠] 0) (𝓝 (y ^ a)) := by
      simpa [rankOneProfile_apply, div_eq_inv_mul, smul_eq_mul, sub_eq_add_neg, add_comm] using
        ((hasDerivAt_neg (0 : ℝ)).mul_const (y ^ a)).exp.neg.tendsto_slope_zero
    rw [← show y ^ a * y ^ a = y ^ (2 * a) by rw [← Real.rpow_add hy]; ring_nf]
    exact tendsto_const_nhds.mul (hlim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun _ ↦ one_div_ne_zero
        (by positivity))))
  rcases (hseq.eventually (lt_mem_nhds ((div_lt_iff₀' (by positivity)).mpr hsuper))).exists with
    ⟨n₁, hn₁⟩
  let γ₁ : ℝ := 1 / ((n₁ : ℝ) + 1); have hγ₁ : 0 < γ₁ := by positivity
  let γ₂ : ℝ := max γ₁ ((∫ y, y ^ a ∂β) * (2 * kB * pVee) + 1)
  have hg₂ : g γ₂ < 1 / (2 * kB * pVee) := by
    have hγ₂ : 0 < γ₂ := hγ₁.trans_le (le_max_left _ _)
    refine (integral_mono_ae (by simpa [mul_div_assoc, -rankOneProfile_apply] using
      (int_mul_rop hβ0 hIa a hγ₂.le).div_const γ₂) (hIa.div_const γ₂) ?_).trans_lt ?_
    · filter_upwards [ae_pos hβ0] with y hy; rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (Real.rpow_pos_of_pos hy a).le
        (by rw [rankOneProfile_apply]; linarith [Real.exp_pos (-γ₂ * y ^ a)])) hγ₂.le
    · rw [integral_div]; exact (div_lt_div_iff₀ hγ₂ (by positivity)).mpr
        (by linarith [le_max_right γ₁ ((∫ y, y ^ a ∂β) * (2 * kB * pVee) + 1)])
  have hgc : ContinuousOn g (Set.Ioi 0) := continuousOn_of_dominated (fun γ _ ↦ hm γ) hd hInt2a
    (by filter_upwards [ae_pos hβ0] with y _; exact continuousOn_const.mul ((continuousOn_const.sub
      (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousOn).div
      continuousOn_id fun _ hγ ↦ ne_of_gt hγ))
  rcases intermediate_value_Icc' (le_max_left _ _) (hgc.mono fun _ hx ↦ hγ₁.trans_le hx.1)
    ⟨hg₂.le, hn₁.le⟩ with ⟨γ, hγI, hgγ⟩
  exact ⟨γ, ⟨hγ₁.trans_le hγI.1, (hiff (hγ₁.trans_le hγI.1)).mpr hgγ⟩, fun γ' ⟨hp, he⟩ ↦
    (anti_div_gamma hβ0 hIa (fun y hy ↦ Real.rpow_pos_of_pos hy a) a).injOn hp
      (hγ₁.trans_le hγI.1) (((hiff hp).mp he).trans hgγ.symm)⟩
/-- Invariance of `infectionOpP`, `infectionOpU`, and `I_P / I_U` under rescaling `kB`. -/
theorem expectedInfected_ratio_indep_of_kB {kB₁ kB₂ pVee₁ pVee₂ lVee₁ lVee₂ a b : ℝ}
    {β : Measure ℝ} {πP πU : ℝ → ℝ} (hkB₁ : kB₁ ≠ 0) (hkB₂ : kB₂ ≠ 0)
    (hmP : kB₁ * pVee₁ = kB₂ * pVee₂) (hmL : kB₁ * lVee₁ = kB₂ * lVee₂) :
    infectionOpP kB₁ pVee₁ a b β πP = infectionOpP kB₂ pVee₂ a b β πP ∧
      infectionOpU kB₁ lVee₁ a b β πU = infectionOpU kB₂ lVee₂ a b β πU ∧
      expectedInfectedP pVee₁ πP β / expectedInfectedU lVee₁ πU β =
        expectedInfectedP pVee₂ πP β / expectedInfectedU lVee₂ πU β := by
  refine ⟨by ext x; simp only [infectionOpP_apply, neg_mul]; rw [hmP],
    by ext x; simp only [infectionOpU_apply, neg_mul]; rw [hmL], ?_⟩
  have hp : pVee₁ = (kB₂ / kB₁) * pVee₂ := by field_simp [hkB₁]; linarith
  have hl : lVee₁ = (kB₂ / kB₁) * lVee₂ := by field_simp [hkB₁]; linarith
  simp_rw [expectedInfectedP_def, mul_assoc, integral_const_mul, expectedInfectedU_def,
    integral_const_mul, hp, hl, mul_assoc]; exact mul_div_mul_left _ _ (div_ne_zero hkB₂ hkB₁)
private lemma cmp_at_gamma {kB a : ℝ} {β : Measure ℝ} [IsProbabilityMeasure β]
    (h0 : β (Set.Iic 0) = 0) (hND : IsNonDirac β) (hkB : 0 < kB) {γ : ℝ} (hγ : 0 < γ)
    (h1 : Integrable (fun x ↦ x) β) (ha : Integrable (fun y ↦ y ^ a) β)
    (ham : Integrable (fun y ↦ y ^ (a - 1)) β) :
    let iU := expectedInfectedU (lVeeOfGamma kB a β γ) (rankOneProfile a γ) β
    let iP := expectedInfectedP (pVeeOfGamma kB a β γ) (rankOneProfile a γ) β
    (a = 1 → iU = iP) ∧ (a < 1 → iU < iP) ∧ (1 < a → iP < iU) := by
  intro iU iP
  have hZa := int_mul_rop_pos h0 ha (fun y hy ↦ Real.rpow_pos_of_pos hy a) a hγ
  have hZam := int_mul_rop_pos h0 ham (fun y hy ↦ Real.rpow_pos_of_pos hy (a - 1)) a hγ
  rw [← shiftedMomentStar_def] at hZa hZam
  have hiU : iU = (γ / (2 * kB)) * (shiftedMomentStar β a γ 0 / shiftedMomentStar β a γ (a - 1)) :=
    by dsimp [iU]; rw [expectedInfectedU_def, integral_const_mul, lVeeOfGamma_apply,
      ← shiftedMomentStar_def, show shiftedMomentStar β a γ 0 = ∫ x, rankOneProfile a γ x ∂β by
        simp [shiftedMomentStar_def, -rankOneProfile_apply]]; ring
  have hiP : iP = (γ / (2 * kB)) * (shiftedMomentStar β a γ 1 / shiftedMomentStar β a γ a) := by
    dsimp [iP]; simp_rw [expectedInfectedP_def, mul_assoc, integral_const_mul]
    rw [← show shiftedMomentStar β a γ 1 = ∫ x, x * rankOneProfile a γ x ∂β from
      integral_congr_ae (by filter_upwards [ae_pos h0] with x _; rw [Real.rpow_one]),
      pVeeOfGamma_apply, ← shiftedMomentStar_def]; ring
  have hc : 0 < γ / (2 * kB) := div_pos hγ (by positivity)
  refine ⟨fun h ↦ by subst h; rw [sub_self] at hiU hZam; rw [hiU, hiP, div_self hZam.ne',
    div_self hZa.ne'], fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hiU, hiP]; refine mul_lt_mul_of_pos_left ((div_lt_div_iff₀ hZam hZa).mpr ?_) hc
    have hlt := shiftedMomentLtimes_mul_lt_of_lt_one h0 hND h hγ h1 ha ham
    simp_rw [shiftedMomentLtimes_eq_shiftedMomentStar h0] at hlt; ring_nf at hlt ⊢; linarith
  · rw [hiU, hiP]; exact mul_lt_mul_of_pos_left
      ((div_lt_div_iff₀ hZa hZam).mpr (shiftedMomentStar_mul_lt_of_one_lt h0 hND h hγ h1 ha ham)) hc
private lemma pair_rop {kB pVee lVee a b : ℝ} {β : Measure ℝ} [IsProbabilityMeasure β]
    (h0 : β (Set.Iic 0) = 0) (hab : a = b + 1) (hkB : 0 < kB) (hpV : 0 < pVee) (hlV : 0 < lVee)
    (ha : Integrable (fun y ↦ y ^ a) β) (ham : Integrable (fun y ↦ y ^ (a - 1)) β) {πP πU : ℝ → ℝ}
    (hPn : ∀ x > 0, 0 ≤ πP x) (hUn : ∀ x > 0, 0 ≤ πU x)
    (hP : ∀ x > 0, πP x = infectionOpP kB pVee a b β πP x)
    (hU : ∀ x > 0, πU x = infectionOpU kB lVee a b β πU x)
    (hnP : expectedIsolated πP β ≠ 0 ∨ expectedInfectedP pVee πP β ≠ 0)
    (hnU : expectedIsolated πU β ≠ 0 ∨ expectedInfectedU lVee πU β ≠ 0) :
    (∃ γP > 0, expectedIsolated πP β = expectedIsolated (rankOneProfile a γP) β ∧
      expectedInfectedP pVee πP β =
        expectedInfectedP (pVeeOfGamma kB a β γP) (rankOneProfile a γP) β) ∧
    (∃ γU > 0, expectedIsolated πU β = expectedIsolated (rankOneProfile a γU) β ∧
      expectedInfectedU lVee πU β =
        expectedInfectedU (lVeeOfGamma kB a β γU) (rankOneProfile a γU) β) := by
  have cal : ∀ {v q : ℝ}, 0 < v → Integrable (fun y ↦ y ^ q) β → ∀ {π : ℝ → ℝ}, (∀ x > 0, 0 ≤ π x) →
      (w : ℝ → ℝ) → (∀ x > 0, π x = rankOneProfile a (2 * kB * v * ∫ y, y ^ q * π y ∂β) x) →
      (2 * kB * v * ∫ y, y ^ q * π y ∂β =
        2 * kB * v * ∫ y, y ^ q * rankOneProfile a (2 * kB * v * ∫ z, z ^ q * π z ∂β) y ∂β) →
      (expectedIsolated π β ≠ 0 ∨ (∫ x, w x * π x ∂β) ≠ 0) →
      ∃ γ > 0, expectedIsolated π β = expectedIsolated (rankOneProfile a γ) β ∧
        (∫ x, w x * π x ∂β) = (∫ x, w x * rankOneProfile a γ x ∂β) ∧
        v = γ / (2 * kB * ∫ y, y ^ q * rankOneProfile a γ y ∂β) := by
    intro v q hv hq π hnn w hpt hfp hn0; let γ := 2 * kB * v * ∫ y, y ^ q * π y ∂β
    have hQ : expectedIsolated π β = expectedIsolated (rankOneProfile a γ) β := by
      rw [expectedIsolated_def, expectedIsolated_def]
      exact integral_congr_ae (by filter_upwards [ae_pos h0] with x hx; rw [hpt x hx])
    have hI : (∫ x, w x * π x ∂β) = ∫ x, w x * rankOneProfile a γ x ∂β :=
      integral_congr_ae (by filter_upwards [ae_pos h0] with x hx; rw [hpt x hx])
    have hp : 0 < γ := (mul_nonneg (by positivity) (integral_nonneg_of_ae <| by
      filter_upwards [ae_pos h0] with y hy
      exact mul_nonneg (Real.rpow_pos_of_pos hy q).le (hnn y hy))).lt_of_ne' fun hz ↦ hn0.elim
      (fun hQ0 ↦ hQ0 (by rw [hQ]; dsimp [γ]; rw [hz]; simp [expectedIsolated_def]))
      (fun hI0 ↦ hI0 (by rw [hI]; dsimp [γ]; rw [hz]; simp [rankOneProfile_apply]))
    have hz := int_mul_rop_pos h0 hq (fun y hy ↦ Real.rpow_pos_of_pos hy q) a hp
    exact ⟨γ, hp, hQ, hI, by
      rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hkB.ne') hz.ne')]
      linear_combination -hfp⟩
  rcases eq_rankOneProfile_of_infectionOpP h0 hab hP with ⟨hptP, hfpP⟩
  rcases eq_rankOneProfile_of_infectionOpU h0 hab hU with ⟨hptU, hfpU⟩
  rcases cal hpV ha hPn (fun x ↦ pVee * x) hptP hfpP
    (by simpa [expectedInfectedP_def, mul_assoc] using hnP) with ⟨γP, hγP, hQP, hIP, hp⟩
  rcases cal hlV ham hUn (fun _ ↦ lVee) hptU hfpU
    (by simpa [expectedInfectedU_def] using hnU) with ⟨γU, hγU, hQU, hIU, hl⟩
  refine ⟨⟨γP, hγP, hQP, ?_⟩, ⟨γU, hγU, hQU, ?_⟩⟩
  · rw [expectedInfectedP_def, expectedInfectedP_def, pVeeOfGamma_apply, ← hp]
    simpa [mul_assoc] using hIP
  · rw [expectedInfectedU_def, expectedInfectedU_def, lVeeOfGamma_apply, ← hl]; exact hIU
/-- Fixed-isolation comparison when `a = b + 1` and `Q_U = Q_P = qStar > 0`. -/
theorem expectedInfected_comparison_of_eq_expectedIsolated {kB pVee lVee a b qStar : ℝ}
    {β : Measure ℝ} [IsProbabilityMeasure β] (hβ0 : β (Set.Iic 0) = 0) (hND : IsNonDirac β)
    (hab : a = b + 1) (hkB : 0 < kB) (hpVee : 0 < pVee) (hlVee : 0 < lVee) (hqStar : 0 < qStar)
    (hInt1 : Integrable (fun x ↦ x) β) (hInt_a : Integrable (fun y ↦ y ^ a) β)
    (hInt_am1 : Integrable (fun y ↦ y ^ (a - 1)) β) {πP πU : ℝ → ℝ}
    (hπP_nonneg : ∀ x > 0, 0 ≤ πP x) (hπU_nonneg : ∀ x > 0, 0 ≤ πU x)
    (hπP_fp : ∀ x > 0, πP x = infectionOpP kB pVee a b β πP x)
    (hπU_fp : ∀ x > 0, πU x = infectionOpU kB lVee a b β πU x)
    (hQU : expectedIsolated πU β = qStar) (hQP : expectedIsolated πP β = qStar) :
    (a = 1 → expectedInfectedU lVee πU β = expectedInfectedP pVee πP β) ∧
      (a < 1 → expectedInfectedU lVee πU β < expectedInfectedP pVee πP β) ∧
      (1 < a → expectedInfectedP pVee πP β < expectedInfectedU lVee πU β) := by
  rcases pair_rop hβ0 hab hkB hpVee hlVee hInt_a hInt_am1 hπP_nonneg hπU_nonneg hπP_fp hπU_fp
    (Or.inl (hQP ▸ hqStar.ne')) (Or.inl (hQU ▸ hqStar.ne')) with
    ⟨⟨γP, hγP, hQP_eq, hIP_eq⟩, ⟨γU, hγU, hQU_eq, hIU_eq⟩⟩
  have hγ : γU = γP := (strictMonoOn_expectedIsolated_rankOneProfile hβ0 hInt1).injOn hγU hγP
    (hQU_eq.symm.trans (hQU.trans (hQP.symm.trans hQP_eq)))
  rw [hIP_eq, hIU_eq, hγ]; exact cmp_at_gamma hβ0 hND hkB hγP hInt1 hInt_a hInt_am1
/-- Fixed-infection strategy efficiency comparison when `a = b + 1` and `I_U = I_P = iStar > 0`. -/
theorem expectedIsolated_comparison_of_eq_expectedInfected {kB pVee lVee a b iStar : ℝ}
    {β : Measure ℝ} [IsProbabilityMeasure β] (hβ0 : β (Set.Iic 0) = 0) (hND : IsNonDirac β)
    (hab : a = b + 1) (hkB : 0 < kB) (hpVee : 0 < pVee) (hlVee : 0 < lVee) (hiStar : 0 < iStar)
    (hInt1 : Integrable (fun x ↦ x) β) (hInt_a : Integrable (fun y ↦ y ^ a) β)
    (hInt_am1 : Integrable (fun y ↦ y ^ (a - 1)) β) {πP πU : ℝ → ℝ}
    (hπP_nonneg : ∀ x > 0, 0 ≤ πP x) (hπU_nonneg : ∀ x > 0, 0 ≤ πU x)
    (hπP_fp : ∀ x > 0, πP x = infectionOpP kB pVee a b β πP x)
    (hπU_fp : ∀ x > 0, πU x = infectionOpU kB lVee a b β πU x)
    (hIU : expectedInfectedU lVee πU β = iStar) (hIP : expectedInfectedP pVee πP β = iStar) :
    (a = 1 → expectedIsolated πU β = expectedIsolated πP β) ∧
      (a < 1 → expectedIsolated πP β < expectedIsolated πU β) ∧
      (1 < a → expectedIsolated πU β < expectedIsolated πP β) := by
  rcases pair_rop hβ0 hab hkB hpVee hlVee hInt_a hInt_am1 hπP_nonneg hπU_nonneg hπP_fp hπU_fp
    (Or.inr (hIP ▸ hiStar.ne')) (Or.inr (hIU ▸ hiStar.ne')) with
    ⟨⟨γP, hγP, hQP, hIP_eq⟩, ⟨γU, hγU, hQU, hIU_eq⟩⟩
  have heq : expectedInfectedU (lVeeOfGamma kB a β γU) (rankOneProfile a γU) β =
      expectedInfectedP (pVeeOfGamma kB a β γP) (rankOneProfile a γP) β := by
    rw [← hIU_eq, ← hIP_eq, hIU, hIP]
  have hUm := strictMonoOn_expectedInfectedU_rankOneProfile hβ0 hkB hInt_am1
  have hQm := strictMonoOn_expectedIsolated_rankOneProfile (a := a) hβ0 hInt1
  rcases cmp_at_gamma hβ0 hND hkB hγP hInt1 hInt_a hInt_am1 with ⟨heq_at, hlt_at, hgt_at⟩
  rw [hQP, hQU]
  exact ⟨fun h ↦ by rw [hUm.injOn hγU hγP (heq.trans (heq_at h).symm)],
    fun h ↦ hQm hγP hγU ((hUm.lt_iff_lt hγP hγU).mp ((hlt_at h).trans_eq heq.symm)),
    fun h ↦ hQm hγU hγP ((hUm.lt_iff_lt hγU hγP).mp (heq.trans_lt (hgt_at h)))⟩

/-! ### Transmission matrix entries, Hölder moment-ratio inequality, and `R_0` calibration -/

private lemma cm_nn {β : Measure ℝ} (h0 : β (Set.Iic 0) = 0) (s : ℝ) : 0 ≤ cityMoment β s := by
  rw [cityMoment_def]
  exact integral_nonneg_of_ae (by filter_upwards [ae_pos h0] with y h; exact (by positivity))
private lemma cm_pos {β : Measure ℝ} [IsProbabilityMeasure β] (h0 : β (Set.Iic 0) = 0)
    {q : ℝ} (hq : Integrable (fun y ↦ y ^ q) β) : 0 < cityMoment β q := by
  rw [cityMoment_def]; exact int_pos_Ioi h0 hq fun y hy ↦ Real.rpow_pos_of_pos hy q
private lemma cm_ofReal {β : Measure ℝ} (h0 : β (Set.Iic 0) = 0) {s : ℝ}
    (hs : Integrable (fun y ↦ y ^ s) β) :
    ENNReal.ofReal (cityMoment β s) = cityMomentENNReal β s := by
  rw [cityMoment_def, cityMomentENNReal_def, ← ofReal_integral_eq_lintegral_ofReal hs]
  filter_upwards [ae_pos h0] with y hy; exact (Real.rpow_pos_of_pos hy s).le
private lemma cm_mem {β : Measure ℝ} (h0 : β (Set.Iic 0) = 0) {u v s : ℝ}
    (hu : Integrable (fun y ↦ y ^ u) β) (hv : Integrable (fun y ↦ y ^ v) β) (hus : u ≤ s)
    (hsv : s ≤ v) : ENNReal.ofReal (cityMoment β s) = cityMomentENNReal β s :=
  cm_ofReal h0 (integrable_rpow_of_mem_Icc h0 hu hv ⟨hus, hsv⟩)
private lemma pb_congr {β : Measure ℝ} [IsProbabilityMeasure β] (h0 : β (Set.Iic 0) = 0)
    {q r c : ℝ} {F : ℝ → ℝ} (hq : Integrable (fun y ↦ y ^ q) β)
    (hqr : Integrable (fun y ↦ y ^ (q + r)) β) (hF : ∀ x > 0, F x = c * x ^ r) :
    0 < cityMoment β q ∧ IsProbabilityMeasure (β.powerBias q) ∧ Integrable F (β.powerBias q) ∧
      ∫ x, F x ∂β.powerBias q = c * (cityMoment β (q + r) / cityMoment β q) := by
  have hpos := ae_pos h0
  have hm := cm_pos h0 hq
  have hZ := Measure.lintegral_powerBiasWeight_eq_of_integrable (hpos.mono fun _ hy ↦ hy.le) hq
  have hfin : ∫⁻ x, (Real.toNNReal (x ^ q) : ℝ≥0∞) ∂β ≠ ⊤ := by
    rw [hZ]; exact ENNReal.ofReal_ne_top
  have hprob : IsProbabilityMeasure (β.powerBias q) :=
    Measure.isProbabilityMeasure_powerBias
      (by rw [hZ, ← cityMoment_def]; exact ENNReal.ofReal_pos.mpr hm) hfin
  have hae : F =ᵐ[β.powerBias q] fun x ↦ c * x ^ r := by
    rw [Measure.powerBias_def]
    filter_upwards [Measure.weighted_absolutelyContinuous hpos] with x hx; exact hF x hx
  have hir := (((Measure.integrable_rpow_powerBias_iff hpos hfin).mpr hqr).const_mul c).congr
    hae.symm
  refine ⟨hm, hprob, hir, ?_⟩
  rw [integral_congr_ae hae, integral_const_mul, Measure.integral_rpow_powerBias hpos,
    ← cityMoment_def, ← cityMoment_def]
private lemma tm_entries_of (kB a b : ℝ) {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ0 : β (Set.Iic 0) = 0) (ha : Integrable (fun y ↦ y ^ a) β)
    (hb : Integrable (fun y ↦ y ^ (1 + b)) β) {L : ℝ → ℝ} {cO cI rO rI : ℝ}
    (haO : Integrable (fun y ↦ y ^ (a + rO)) β) (haI : Integrable (fun y ↦ y ^ (a + rI)) β)
    (hbO : Integrable (fun y ↦ y ^ (1 + b + rO)) β)
    (hbI : Integrable (fun y ↦ y ^ (1 + b + rI)) β)
    (hO : ∀ x > 0, fwdOutsideRate kB L a b β x = cO * x ^ rO)
    (hI : ∀ x > 0, fwdInsideRate kB L a b β x = cI * x ^ rI) :
    let K := fwdRate kB L a b β; let ν := fwdMeasure β a b
    let W := transmissionMatrix K ν
    (∀ m₁ m₂, Integrable (K m₂) (ν m₁)) ∧
      W .outside .outside = cO * (cityMoment β (a + rO) / cityMoment β a) ∧
      W .outside .inside = cI * (cityMoment β (a + rI) / cityMoment β a) ∧
      W .inside .outside = cO * (cityMoment β (1 + b + rO) / cityMoment β (1 + b)) ∧
      W .inside .inside = cI * (cityMoment β (1 + b + rI) / cityMoment β (1 + b)) := by
  rcases pb_congr hβ0 ha haO hO with ⟨-, -, hiOO, hOO⟩
  rcases pb_congr hβ0 ha haI hI with ⟨-, -, hiOI, hOI⟩
  rcases pb_congr hβ0 hb hbO hO with ⟨-, -, hiIO, hIO⟩
  rcases pb_congr hβ0 hb hbI hI with ⟨-, -, hiII, hII⟩
  refine ⟨fun m₁ m₂ ↦ by
      cases m₁ <;> cases m₂ <;> simp only [fwdMeasure_inside, fwdMeasure_outside,
        fwdInsideMeasure_def, fwdOutsideMeasure_def, fwdRate_inside, fwdRate_outside] <;>
        assumption,
    ?_, ?_, ?_, ?_⟩
  all_goals simp only [transmissionMatrix_apply, fwdMeasure_outside, fwdMeasure_inside,
    fwdOutsideMeasure_def, fwdInsideMeasure_def, fwdRate_outside, fwdRate_inside]; assumption
/-- Closed-form entries of `transmissionMatrix` under uniform containment `(U)`. -/
theorem transmissionMatrix_uniform_entries {kB lVee a b : ℝ} {β : Measure ℝ}
    [IsProbabilityMeasure β] (hβ0 : β (Set.Iic 0) = 0) (ha : Integrable (fun y ↦ y ^ a) β)
    (hb : Integrable (fun y ↦ y ^ (1 + b)) β) (hab : Integrable (fun y ↦ y ^ (a + b)) β)
    (h2b : Integrable (fun y ↦ y ^ (1 + 2 * b)) β)
    (h2a : Integrable (fun y ↦ y ^ (2 * a - 1)) β) :
    let K := fwdRate kB (uniformThreshold lVee) a b β; let ν := fwdMeasure β a b
    let W := transmissionMatrix K ν
    (∀ m₁ m₂, Integrable (K m₂) (ν m₁)) ∧
      W .outside .outside = kB * lVee * cityMoment β (a + b) ∧ W .outside .inside =
        kB * lVee * cityMoment β (2 * a - 1) * cityMoment β (1 + b) / cityMoment β a ∧
      W .inside .outside =
        kB * lVee * cityMoment β a * cityMoment β (1 + 2 * b) / cityMoment β (1 + b) ∧
      W .inside .inside = kB * lVee * cityMoment β (a + b) := by
  have hO : ∀ x > 0, fwdOutsideRate kB (uniformThreshold lVee) a b β x =
      kB * lVee * cityMoment β a * x ^ b := fun _ _ ↦ by
    rw [fwdOutsideRate_apply, uniformThreshold_apply]; ring
  have hI : ∀ x > 0, fwdInsideRate kB (uniformThreshold lVee) a b β x =
      kB * lVee * cityMoment β (1 + b) * x ^ (a - 1) := fun _ hx ↦ by
    rw [fwdInsideRate_apply, uniformThreshold_apply, Real.rpow_sub hx, Real.rpow_one]; ring
  rcases tm_entries_of kB a b hβ0 ha hb hab
      (by simpa [show a + (a - 1) = 2 * a - 1 by ring] using h2a)
      (by simpa [show 1 + b + b = 1 + 2 * b by ring] using h2b)
      (by simpa [show 1 + b + (a - 1) = a + b by ring] using hab) hO hI with
    ⟨hint, hOO, hOI, hIO, hII⟩
  exact ⟨hint, hOO.trans (by field_simp [(cm_pos hβ0 ha).ne']),
    hOI.trans (by rw [show a + (a - 1) = 2 * a - 1 by ring]; ring),
    hIO.trans (by rw [show 1 + b + b = 1 + 2 * b by ring]; ring),
    hII.trans (by rw [show 1 + b + (a - 1) = a + b by ring]; field_simp [(cm_pos hβ0 hb).ne'])⟩
/-- Closed-form entries of `transmissionMatrix` under proportional containment `(P)`. -/
theorem transmissionMatrix_proportional_entries {kB pVee a b : ℝ} {β : Measure ℝ}
    [IsProbabilityMeasure β] (hβ0 : β (Set.Iic 0) = 0) (ha : Integrable (fun y ↦ y ^ a) β)
    (hb : Integrable (fun y ↦ y ^ (1 + b)) β) (h1ab : Integrable (fun y ↦ y ^ (1 + a + b)) β)
    (h2b : Integrable (fun y ↦ y ^ (2 + 2 * b)) β) (h2a : Integrable (fun y ↦ y ^ (2 * a)) β) :
    let K := fwdRate kB (proportionalThreshold pVee) a b β; let ν := fwdMeasure β a b
    let W := transmissionMatrix K ν
    (∀ m₁ m₂, Integrable (K m₂) (ν m₁)) ∧
      W .outside .outside = kB * pVee * cityMoment β (1 + a + b) ∧ W .outside .inside =
        kB * pVee * cityMoment β (2 * a) * cityMoment β (1 + b) / cityMoment β a ∧
      W .inside .outside =
        kB * pVee * cityMoment β a * cityMoment β (2 + 2 * b) / cityMoment β (1 + b) ∧
      W .inside .inside = kB * pVee * cityMoment β (1 + a + b) := by
  have hO : ∀ x > 0, fwdOutsideRate kB (proportionalThreshold pVee) a b β x =
      kB * pVee * cityMoment β a * x ^ (1 + b) := fun _ hx ↦ by
    rw [fwdOutsideRate_apply, proportionalThreshold_apply, Real.rpow_add hx, Real.rpow_one]; ring
  have hI : ∀ x > 0, fwdInsideRate kB (proportionalThreshold pVee) a b β x =
      kB * pVee * cityMoment β (1 + b) * x ^ a := fun _ hx ↦ by
    rw [fwdInsideRate_apply, proportionalThreshold_apply, mul_div_cancel_right₀ pVee hx.ne']; ring
  rcases tm_entries_of kB a b hβ0 ha hb
      (by simpa [show a + (1 + b) = 1 + a + b by ring] using h1ab)
      (by simpa [show a + a = 2 * a by ring] using h2a)
      (by simpa [show 1 + b + (1 + b) = 2 + 2 * b by ring] using h2b)
      (by simpa [show 1 + b + a = 1 + a + b by ring] using h1ab) hO hI with
    ⟨hint, hOO, hOI, hIO, hII⟩
  exact ⟨hint, hOO.trans (by
      rw [show a + (1 + b) = 1 + a + b by ring]; field_simp [(cm_pos hβ0 ha).ne']),
    hOI.trans (by rw [show a + a = 2 * a by ring]; ring),
    hIO.trans (by rw [show 1 + b + (1 + b) = 2 + 2 * b by ring]; ring),
    hII.trans (by rw [show 1 + b + a = 1 + a + b by ring]; field_simp [(cm_pos hβ0 hb).ne'])⟩
/-- Hölder moment-ratio inequality in `ℝ≥0∞` for `δ ≤ γ` on `(0, ∞)`. -/
theorem cityMomentENNReal_mul_le {β : Measure ℝ} (hβ0 : β (Set.Iic 0) = 0) {δ γ : ℝ} (hδγ : δ ≤ γ) :
    cityMomentENNReal β γ * cityMomentENNReal β (δ + 1) ≤
      cityMomentENNReal β δ * cityMomentENNReal β (γ + 1) := by
  rcases hδγ.eq_or_lt with rfl | hlt; · exact le_rfl
  let Z := cityMomentENNReal β; let q : ℝ := γ - δ + 1; let p : ℝ := q / (q - 1)
  have hq : 0 < q := by dsimp [q]; linarith
  have hqm : 0 < q - 1 := by dsimp [q]; linarith
  have hp : 0 < p := div_pos hq hqm
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr
    ⟨(one_lt_div hqm).mpr (by linarith), by dsimp [p]; field_simp [hq.ne', hqm.ne']; ring⟩
  have hh : ∀ u v : ℝ, Z (u / p + v / q) ≤ Z u ^ (1 / p) * Z v ^ (1 / q) := fun u v ↦ by
    have hl : Z (u / p + v / q) = ∫⁻ y, ENNReal.ofReal (y ^ (u / p)) *
        ENNReal.ofReal (y ^ (v / q)) ∂β := by
      rw [show Z (u / p + v / q) = cityMomentENNReal β (u / p + v / q) from rfl,
        cityMomentENNReal_def]
      refine lintegral_congr_ae ?_; filter_upwards [ae_pos hβ0] with y hy
      rw [Real.rpow_add hy, ENNReal.ofReal_mul (Real.rpow_pos_of_pos hy _).le]
    have hr : ∀ w r : ℝ, 0 < r → (∫⁻ y, ENNReal.ofReal (y ^ (w / r)) ^ r ∂β) = Z w := fun w r h ↦ by
      rw [show Z w = cityMomentENNReal β w from rfl, cityMomentENNReal_def]
      refine lintegral_congr_ae ?_; filter_upwards [ae_pos hβ0] with y hy
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hy _), ← Real.rpow_mul hy.le,
        div_mul_cancel₀ w h.ne']
    rw [hl, ← hr u p hp, ← hr v q hq]; exact ENNReal.lintegral_mul_le_Lp_mul_Lq β hpq
      ((measurable_id.pow_const _).ennreal_ofReal).aemeasurable
      ((measurable_id.pow_const _).ennreal_ofReal).aemeasurable
  have h1 := (show δ / p + (γ + 1) / q = δ + 1 by
    dsimp [p, q]; field_simp [hq.ne', hqm.ne']; ring) ▸ hh δ (γ + 1)
  have h2 := (show (γ + 1) / p + δ / q = γ by
    dsimp [p, q]; field_simp [hq.ne', hqm.ne']; ring) ▸ hh (γ + 1) δ
  have hpow : ∀ x : ℝ≥0∞, x ^ (1 / p) * x ^ (1 / q) = x := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx0; · simp [hp]
    rcases eq_or_ne x ⊤ with rfl | hxt; · simp [hp, hq]
    rw [← ENNReal.rpow_add _ _ hx0 hxt, show 1 / p + 1 / q = 1 by
      simpa [one_div] using hpq.inv_add_inv_eq_one, ENNReal.rpow_one]
  exact (mul_le_mul' h2 h1).trans_eq <| by
    calc (Z (γ + 1) ^ (1 / p) * Z δ ^ (1 / q)) * (Z δ ^ (1 / p) * Z (γ + 1) ^ (1 / q))
        = (Z δ ^ (1 / p) * Z δ ^ (1 / q)) * (Z (γ + 1) ^ (1 / p) * Z (γ + 1) ^ (1 / q)) := by ring
      _ = Z δ * Z (γ + 1) := by rw [hpow, hpow]
/-- Real-valued Hölder moment-ratio inequality for integrable endpoint moments on `(0, ∞)`. -/
theorem cityMoment_mul_le {β : Measure ℝ} (hβ0 : β (Set.Iic 0) = 0) {δ γ : ℝ} (hδγ : δ ≤ γ)
    (hδ : Integrable (fun y ↦ y ^ δ) β) (hγ1 : Integrable (fun y ↦ y ^ (γ + 1)) β) :
    cityMoment β γ * cityMoment β (δ + 1) ≤ cityMoment β δ * cityMoment β (γ + 1) := by
  have henn := cityMomentENNReal_mul_le hβ0 hδγ
  rw [← cm_mem hβ0 hδ hγ1 hδγ (by linarith), ← cm_mem hβ0 hδ hγ1 (by linarith) (by linarith),
    ← cm_ofReal hβ0 hδ, ← cm_ofReal hβ0 hγ1, ← ENNReal.ofReal_mul (cm_nn hβ0 γ),
    ← ENNReal.ofReal_mul (cm_nn hβ0 δ)] at henn
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (cm_nn hβ0 δ) (cm_nn hβ0 (γ + 1)))).mp henn
/-- Extended non-negative normalized reproduction factor under strategy `(U)`. -/
def reproFactorUENNReal (β : Measure ℝ) (a b : ℝ) : ℝ≥0∞ :=
  cityMomentENNReal β (a + b) +
    (cityMomentENNReal β (2 * a - 1) * cityMomentENNReal β (2 * b + 1)) ^ (1 / 2 : ℝ)
lemma reproFactorUENNReal_def (β : Measure ℝ) (a b : ℝ) :
    reproFactorUENNReal β a b = cityMomentENNReal β (a + b) +
      (cityMomentENNReal β (2 * a - 1) * cityMomentENNReal β (2 * b + 1)) ^ (1 / 2 : ℝ) := by rfl
/-- Extended non-negative normalized reproduction factor under strategy `(P)`. -/
def reproFactorPENNReal (β : Measure ℝ) (a b : ℝ) : ℝ≥0∞ :=
  cityMomentENNReal β (1 + a + b) +
    (cityMomentENNReal β (2 * a) * cityMomentENNReal β (2 + 2 * b)) ^ (1 / 2 : ℝ)
lemma reproFactorPENNReal_def (β : Measure ℝ) (a b : ℝ) :
    reproFactorPENNReal β a b = cityMomentENNReal β (1 + a + b) +
      (cityMomentENNReal β (2 * a) * cityMomentENNReal β (2 + 2 * b)) ^ (1 / 2 : ℝ) := by rfl
/-- Unconditional `ℝ≥0∞` reproduction-factor inequality for `δ ≤ (2 * a - 1) ⊓ (2 * b + 1)`. -/
theorem cityMomentENNReal_mul_reproFactorUENNReal_le {β : Measure ℝ} (hβ0 : β (Set.Iic 0) = 0)
    {a b δ : ℝ} (hδ : δ ≤ (2 * a - 1) ⊓ (2 * b + 1)) :
    cityMomentENNReal β (δ + 1) * reproFactorUENNReal β a b ≤
      cityMomentENNReal β δ * reproFactorPENNReal β a b := by
  let Z := cityMomentENNReal β; rcases le_min_iff.mp hδ with ⟨hδa, hδb⟩
  rw [reproFactorUENNReal_def, reproFactorPENNReal_def, mul_add, mul_add]; refine add_le_add ?_ ?_
  · rw [show 1 + a + b = a + b + 1 by ring, mul_comm (Z (δ + 1))]
    exact cityMomentENNReal_mul_le hβ0 (by linarith)
  · have h1 := cityMomentENNReal_mul_le hβ0 hδa; have h2 := cityMomentENNReal_mul_le hβ0 hδb
    rw [show 2 * a - 1 + 1 = 2 * a by ring] at h1; rw [show 2 * b + 1 + 1 = 2 + 2 * b by ring] at h2
    have hsq : ∀ x : ℝ≥0∞, (x ^ 2) ^ (1 / 2 : ℝ) = x := fun x ↦ by
      rw [← ENNReal.rpow_natCast x 2, ← ENNReal.rpow_mul,
        show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
    have hr := ENNReal.rpow_le_rpow (((mul_le_mul' h1 h2).trans_eq' (by ring)).trans_eq (by ring) :
      Z (δ + 1) ^ 2 * (Z (2 * a - 1) * Z (2 * b + 1)) ≤ Z δ ^ 2 * (Z (2 * a) * Z (2 + 2 * b)))
      (by positivity : (0 : ℝ) ≤ 1 / 2)
    rwa [ENNReal.mul_rpow_of_nonneg (Z (δ + 1) ^ 2) _ (by positivity),
      ENNReal.mul_rpow_of_nonneg (Z δ ^ 2) _ (by positivity), hsq, hsq] at hr
/-- Real-valued reproduction-factor inequality for `δ ≤ (2 * a - 1) ⊓ (2 * b + 1)`. -/
theorem cityMoment_mul_reproFactorU_le {β : Measure ℝ} (hβ0 : β (Set.Iic 0) = 0)
    {a b δ : ℝ} (hδ : δ ≤ (2 * a - 1) ⊓ (2 * b + 1)) (hIntδ : Integrable (fun y ↦ y ^ δ) β)
    (hIntMax : Integrable (fun y ↦ y ^ ((2 * a) ⊔ (2 + 2 * b))) β) :
    cityMoment β (δ + 1) * reproFactorU β a b ≤ cityMoment β δ * reproFactorP β a b := by
  rcases le_min_iff.mp hδ with ⟨hδa, hδb⟩
  have h2a := le_max_left (2 * a) (2 + 2 * b); have h2b := le_max_right (2 * a) (2 + 2 * b)
  have henn := cityMomentENNReal_mul_reproFactorUENNReal_le hβ0 hδ
  have hrf : ∀ {s u v : ℝ}, δ ≤ s → s ≤ (2 * a) ⊔ (2 + 2 * b) → δ ≤ u → u ≤ (2 * a) ⊔ (2 + 2 * b) →
      δ ≤ v → v ≤ (2 * a) ⊔ (2 + 2 * b) →
      ENNReal.ofReal (cityMoment β s + Real.sqrt (cityMoment β u * cityMoment β v)) =
        cityMomentENNReal β s + (cityMomentENNReal β u * cityMomentENNReal β v) ^ (1 / 2 : ℝ) :=
    fun hs₁ hs₂ hu₁ hu₂ hv₁ hv₂ ↦ by
      rw [ENNReal.ofReal_add (cm_nn hβ0 _) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (cm_nn hβ0 _) (cm_nn hβ0 _)) (by norm_num),
        ENNReal.ofReal_mul (cm_nn hβ0 _), cm_mem hβ0 hIntδ hIntMax hs₁ hs₂,
        cm_mem hβ0 hIntδ hIntMax hu₁ hu₂, cm_mem hβ0 hIntδ hIntMax hv₁ hv₂]
  rw [← cm_mem hβ0 hIntδ hIntMax (by linarith) (by linarith),
    ← cm_mem hβ0 hIntδ hIntMax le_rfl (by linarith), reproFactorUENNReal_def,
    reproFactorPENNReal_def, ← hrf (by linarith) (by linarith) hδa (by linarith) hδb (by linarith),
    ← hrf (by linarith) (by linarith) (by linarith) h2a (by linarith) h2b,
    ← reproFactorU_def, ← reproFactorP_def,
    ← ENNReal.ofReal_mul (cm_nn hβ0 _), ← ENNReal.ofReal_mul (cm_nn hβ0 _)] at henn
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (cm_nn hβ0 _) (by
    rw [reproFactorP_def]; exact add_nonneg (cm_nn hβ0 _) (Real.sqrt_nonneg _)))).mp henn
/-- Real-valued reproduction-factor inequality for `0 ≤ δ ≤ (2 * a - 1) ⊓ (2 * b + 1)`. -/
theorem cityMoment_mul_reproFactorU_le_of_nonneg {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ0 : β (Set.Iic 0) = 0) {a b δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ (2 * a - 1) ⊓ (2 * b + 1))
    (hIntMax : Integrable (fun y ↦ y ^ ((2 * a) ⊔ (2 + 2 * b))) β) :
    cityMoment β (δ + 1) * reproFactorU β a b ≤ cityMoment β δ * reproFactorP β a b :=
  cityMoment_mul_reproFactorU_le hβ0 hδ (integrable_rpow_of_mem_Icc_zero hβ0 hIntMax
    ⟨hδ0, by linarith [le_min_iff.mp hδ |>.1, le_max_left (2 * a) (2 + 2 * b)]⟩) hIntMax
/-- Upper bound `pVee ≤ lVee * cityMoment β δ / cityMoment β (δ + 1)` at equal `R_0`. -/
theorem pVee_le_of_eq_basicRepro {kB lVee pVee a b δ rStar : ℝ} {β : Measure ℝ}
    [IsProbabilityMeasure β] (hβ0 : β (Set.Iic 0) = 0) (hkB : 0 < kB) (hlVee : 0 ≤ lVee)
    (hδ : δ ≤ (2 * a - 1) ⊓ (2 * b + 1)) (hIntδ : Integrable (fun y ↦ y ^ δ) β)
    (hIntMax : Integrable (fun y ↦ y ^ ((2 * a) ⊔ (2 + 2 * b))) β)
    (hRU : basicReproU kB lVee β a b = rStar) (hRP : basicReproP kB pVee β a b = rStar) :
    pVee ≤ lVee * cityMoment β δ / cityMoment β (δ + 1) := by
  have hZδ1 := cm_pos hβ0 (integrable_rpow_of_mem_Icc (s := δ + 1) hβ0 hIntδ hIntMax
    ⟨by linarith, by linarith [le_min_iff.mp hδ |>.1, le_max_left (2 * a) (2 + 2 * b)]⟩)
  have hrP : 0 < reproFactorP β a b := by
    rw [reproFactorP_def]; exact add_pos_of_pos_of_nonneg (cm_pos hβ0 (integrable_rpow_of_mem_Icc
      (s := 1 + a + b) hβ0 hIntδ hIntMax
      ⟨by linarith [le_min_iff.mp hδ |>.1, le_min_iff.mp hδ |>.2],
        by linarith [le_max_left (2 * a) (2 + 2 * b), le_max_right (2 * a) (2 + 2 * b)]⟩))
      (Real.sqrt_nonneg _)
  have heq : pVee * reproFactorP β a b = lVee * reproFactorU β a b := by
    have h := hRP.trans hRU.symm; rw [basicReproP_def, basicReproU_def, mul_assoc, mul_assoc] at h
    exact mul_left_cancel₀ hkB.ne' h
  rw [le_div_iff₀ hZδ1]; refine le_of_mul_le_mul_right ?_ hrP
  calc pVee * cityMoment β (δ + 1) * reproFactorP β a b
      = lVee * (cityMoment β (δ + 1) * reproFactorU β a b) := by
        linear_combination cityMoment β (δ + 1) * heq
    _ ≤ lVee * (cityMoment β δ * reproFactorP β a b) :=
        mul_le_mul_of_nonneg_left (cityMoment_mul_reproFactorU_le hβ0 hδ hIntδ hIntMax) hlVee
    _ = lVee * cityMoment β δ * reproFactorP β a b := by ring
/-- Upper bound `pVee ≤ lVee / cityMoment β 1` at equal `R_0` when `1 / 2 ≤ a` and `-1 / 2 ≤ b`. -/
theorem pVee_le_div_cityMoment_one {kB lVee pVee a b rStar : ℝ} {β : Measure ℝ}
    [IsProbabilityMeasure β] (hβ0 : β (Set.Iic 0) = 0) (hkB : 0 < kB) (hlVee : 0 ≤ lVee)
    (ha : 1 / 2 ≤ a) (hb : -1 / 2 ≤ b)
    (hIntMax : Integrable (fun y ↦ y ^ ((2 * a) ⊔ (2 + 2 * b))) β)
    (hRU : basicReproU kB lVee β a b = rStar) (hRP : basicReproP kB pVee β a b = rStar) :
    pVee ≤ lVee / cityMoment β 1 := by
  simpa [cityMoment_zero] using pVee_le_of_eq_basicRepro hβ0 hkB hlVee (δ := 0)
    (le_min (by linarith) (by linarith)) (by simp) hIntMax hRU hRP
/-- Upper bound `pVee ≤ lVee * cityMoment β 1 / cityMoment β 2` when `1 ≤ a` and `0 ≤ b`. -/
theorem pVee_le_mul_cityMoment_one_div_two {kB lVee pVee a b rStar : ℝ} {β : Measure ℝ}
    [IsProbabilityMeasure β] (hβ0 : β (Set.Iic 0) = 0) (hkB : 0 < kB) (hlVee : 0 ≤ lVee)
    (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hIntMax : Integrable (fun y ↦ y ^ ((2 * a) ⊔ (2 + 2 * b))) β)
    (hRU : basicReproU kB lVee β a b = rStar) (hRP : basicReproP kB pVee β a b = rStar) :
    pVee ≤ lVee * cityMoment β 1 / cityMoment β 2 := by
  have h := pVee_le_of_eq_basicRepro hβ0 hkB hlVee (δ := 1) (le_min (by linarith) (by linarith))
    (integrable_rpow_of_mem_Icc_zero hβ0 hIntMax
      ⟨zero_le_one, by linarith [le_max_left (2 * a) (2 + 2 * b)]⟩) hIntMax hRU hRP
  norm_num at h; exact h
/-- Size-biased individual interpretation of `pVee * (cityMoment β 2 / cityMoment β 1)`. -/
theorem sizeBiased_threshold_eq {β : Measure ℝ} [IsProbabilityMeasure β]
    (hβ0 : β (Set.Iic 0) = 0) (h1 : Integrable (fun x : ℝ ↦ x) β)
    (h2 : Integrable (fun x : ℝ ↦ x ^ (2 : ℝ)) β) (pVee : ℝ) :
    0 < cityMoment β 1 ∧ IsProbabilityMeasure (β.powerBias 1) ∧
      Integrable (proportionalThreshold pVee) (β.powerBias 1) ∧
      Integrable (fun x ↦ (x / cityMoment β 1) * (x * pVee)) β ∧
      pVee * (cityMoment β 2 / cityMoment β 1) =
        ∫ x, proportionalThreshold pVee x ∂β.powerBias 1 ∧
      pVee * (cityMoment β 2 / cityMoment β 1) = ∫ x, (x / cityMoment β 1) * (x * pVee) ∂β := by
  have h1r : Integrable (fun y : ℝ ↦ y ^ (1 : ℝ)) β := by simpa [Real.rpow_one] using h1
  have h2r : Integrable (fun y : ℝ ↦ y ^ (1 + 1 : ℝ)) β := by
    rw [show (1 + 1 : ℝ) = (2 : ℝ) by norm_num]; exact h2
  rcases pb_congr (F := proportionalThreshold pVee) (c := pVee) (r := 1) hβ0 h1r h2r
      fun x _ ↦ by rw [proportionalThreshold_apply, Real.rpow_one, mul_comm] with
    ⟨hm1_pos, hpb_prob, hpb_int, hpb_eq⟩
  have hae : (fun x : ℝ ↦ (x / cityMoment β 1) * (x * pVee)) =ᵐ[β]
      fun x ↦ (pVee / cityMoment β 1) * x ^ (2 : ℝ) := by
    filter_upwards [ae_pos hβ0] with x _; rw [Real.rpow_two]; ring
  refine ⟨hm1_pos, hpb_prob, hpb_int, (h2.const_mul (pVee / cityMoment β 1)).congr hae.symm,
    by rw [hpb_eq, show (1 : ℝ) + 1 = 2 by norm_num],
    by rw [integral_congr_ae hae, integral_const_mul, ← cityMoment_def]; ring⟩
/-- Positivity of reproduction factors and threshold identity at equal `R_0` for `a = 1 + b`. -/
theorem pVee_eq_of_eq_basicRepro_rankOne {kB lVee pVee a b : ℝ} {β : Measure ℝ}
    [IsProbabilityMeasure β] (hβ0 : β (Set.Iic 0) = 0) (hab : a = 1 + b) (hkB : 0 < kB)
    (hInt1 : Integrable (fun y ↦ y ^ (1 + 2 * b)) β)
    (hInt2 : Integrable (fun y ↦ y ^ (2 + 2 * b)) β)
    (hR : basicReproU kB lVee β a b = basicReproP kB pVee β a b) :
    0 < reproFactorU β a b ∧ 0 < reproFactorP β a b ∧
      pVee = lVee * cityMoment β (1 + 2 * b) / cityMoment β (2 + 2 * b) := by
  have hrU : reproFactorU β a b = 2 * cityMoment β (1 + 2 * b) := by
    rw [reproFactorU_def, hab, show 1 + b + b = 1 + 2 * b by ring,
      show 2 * (1 + b) - 1 = 1 + 2 * b by ring, show 2 * b + 1 = 1 + 2 * b by ring,
      Real.sqrt_mul_self (cm_nn hβ0 _)]; ring
  have hrP : reproFactorP β a b = 2 * cityMoment β (2 + 2 * b) := by
    rw [reproFactorP_def, hab, show 1 + (1 + b) + b = 2 + 2 * b by ring,
      show 2 * (1 + b) = 2 + 2 * b by ring, Real.sqrt_mul_self (cm_nn hβ0 _)]; ring
  have hZ1 := cm_pos hβ0 hInt1; have hZ2 := cm_pos hβ0 hInt2
  refine ⟨by rw [hrU]; positivity, by rw [hrP]; positivity, ?_⟩
  rw [basicReproU_def, basicReproP_def, hrU, hrP, mul_assoc, mul_assoc] at hR
  rw [eq_div_iff hZ2.ne']; linarith [mul_left_cancel₀ hkB.ne' hR]
end
end Papers.arxiv_2402_03100
