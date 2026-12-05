module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Classification and Regression Error Bounds for Inhomogenous Data With
Applications to Wireless Networks", arXiv:2404.02262 (v1), https://arxiv.org/abs/2404.02262.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_02262.ClassificationRatios

/-!
# Universal Classification Consistency (`arXiv:2404.02262v1`)

Formalizes Lemma 3.1 (`\label{aux_lem}`) and Theorem 3.1 (`\label{thm_ax}`) of Ghurumuruhan
Ganesan (`arXiv:2404.02262v1`, Section 3, lines 225–267 & 353–420).

## Main declarations

- `defaultRadiusSeq`, `isAdmissibleRadiusSeq_defaultRadiusSeq`: dimension-uniform admissible
  radius schedule valid for all `d : ℕ`.
- `marginBallClassifier`, `bayesBoundaryMass`, `tendsto_bayesBoundaryMass_nhdsGT_zero`,
  `limsup_classAvgError_marginBallClassifier_le`, `exists_universal_classifier_limsup_le`,
  `universalClassErrorInf_le_bayesClassError`: $\zeta$-margin local ball majority rule and
  Lemma 3.1 (`\label{aux_lem}`, `\label{gn_def_ax}`, lines 246–266 & 353–388).
- `universalInhomClassifier`, `optimalClassErrorInf_eq_bayesClassError`,
  `universalClassErrorInf_eq_bayesClassError`,
  `universalClassErrorInf_eq_bayesClassError_of_subset`,
  `tendsto_classAvgError_universalInhomClassifier`,
  `isUniversallyConsistentClassifier_universalInhomClassifier`,
  `exists_universallyConsistentClassifier`: Theorem 3.1 (`\label{thm_ax}`, `\label{gn_def_ax2}`,
  lines 226–236 & 390–420), proving `E^* = U^* = L^*` and universal consistency.

## Formalization notes

Uses deterministic boundary tie-breaking in Eq. (3.10) and `0`-indexed streams.
-/

public section

namespace Papers.arxiv_2404_02262

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

local notation "ℝ^" d:max => EuclideanSpace ℝ (Fin d)
local notation "ℙstream" => inhomDataStreamMeasure

/-! ### 1. Margin majority rule and Lemma 3.1 (`\label{aux_lem}`) -/

section MarginBallClassifierAndUpperBound

/-- Dimension-uniform canonical radius schedule `r_n` equal to `canonicalRadiusSeq 1` in
dimension `0` and `canonicalRadiusSeq d` for `d > 0`. -/
noncomputable def defaultRadiusSeq (d : ℕ) : ℕ → ℝ :=
  if d = 0 then canonicalRadiusSeq 1 else canonicalRadiusSeq d

/-- Definitional expansion of `defaultRadiusSeq`. -/
theorem defaultRadiusSeq_def (d : ℕ) :
    defaultRadiusSeq d = if d = 0 then canonicalRadiusSeq 1 else canonicalRadiusSeq d := by rfl

/-- `defaultRadiusSeq d` satisfies `IsAdmissibleRadiusSeq d` in every dimension `d : ℕ`. -/
theorem isAdmissibleRadiusSeq_defaultRadiusSeq (d : ℕ) :
    IsAdmissibleRadiusSeq d (defaultRadiusSeq d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hr1 := isAdmissibleRadiusSeq_canonicalRadiusSeq zero_lt_one
    rw [defaultRadiusSeq_def, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    refine isAdmissibleRadiusSeq_iff.mpr ⟨hr1.pos, hr1.tendsto_zero, ?_⟩
    refine tendsto_atTop_mono' atTop ?_ hr1.tendsto_mul_pow_div_log_atTop
    filter_upwards [(tendsto_order.mp hr1.tendsto_zero).2 1 zero_lt_one,
      eventually_gt_atTop 1] with n hr_lt1 hn1
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
    rw [pow_one, pow_zero, mul_one]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (Nat.cast_nonneg n) hr_lt1.le) hlog_pos.le
  · rw [defaultRadiusSeq_def, ite_eq_right_iff.mpr fun h ↦ (hd.ne' h).elim]
    exact isAdmissibleRadiusSeq_canonicalRadiusSeq hd

private theorem tendsto_measureReal_atTop_one_of_ae_eventually
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : ℕ → Set Ω} (hs : ∀ n, MeasurableSet (s n)) (hae : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ s n) :
    Tendsto (fun n ↦ P.real (s n)) atTop (𝓝 1) := by
  have h_eq : (fun n ↦ P.real (s n)) = fun n ↦ ∫ ω, (s n).indicator (1 : Ω → ℝ) ω ∂P := by
    ext n; exact (integral_indicator_one (hs n)).symm
  have h_one : (1 : ℝ) = ∫ _ : Ω, (1 : ℝ) ∂P := by simp [probReal_univ]
  rw [h_eq, h_one]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (measurable_const.indicator (hs n)).aestronglyMeasurable) (integrable_const 1)
    (fun n ↦ ae_of_all _ fun ω ↦ by by_cases h : ω ∈ s n <;> simp [h]) ?_
  filter_upwards [hae] with ω hω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hω] with n hn; exact (indicator_of_mem hn (1 : Ω → ℝ)).symm

/-- **The $\zeta$-margin local ball majority classification rule** `g_n(x)`: predicts `1` when
`N₁ - N₀ > ζ * N_tot` and `0` otherwise. -/
noncomputable def marginBallClassifier {d : ℕ} (r : ℕ → ℝ) (ζ : ℝ) : ClassifierRule d where
  predict n u x :=
    if ζ * (sampleBallLabelCount 0 (r n) n u x + sampleBallLabelCount 1 (r n) n u x) <
        sampleBallLabelCount 1 (r n) n u x - sampleBallLabelCount 0 (r n) n u x then 1 else 0
  measurable_predict n := by
    have hm0 := measurable_uncurry_sampleBallLabelCount (d := d) 0 (r n) n
    have hm1 := measurable_uncurry_sampleBallLabelCount (d := d) 1 (r n) n
    exact Measurable.ite (measurableSet_lt ((hm0.add hm1).const_mul ζ) (hm1.sub hm0))
      measurable_const measurable_const

/-- Pointwise evaluation of `(marginBallClassifier r ζ).predict n u x`. -/
@[simp, grind =]
theorem marginBallClassifier_predict {d : ℕ} (r : ℕ → ℝ) (ζ : ℝ) (n : ℕ)
    (u : Fin n → ℝ^d × Fin 2) (x : ℝ^d) :
    (marginBallClassifier r ζ).predict n u x =
      if ζ * (sampleBallLabelCount 0 (r n) n u x + sampleBallLabelCount 1 (r n) n u x) <
          sampleBallLabelCount 1 (r n) n u x - sampleBallLabelCount 0 (r n) n u x then
        1 else 0 := by rfl

/-- Stream-prefix evaluation of `marginBallClassifier r ζ` in terms of `ballTotalCount` and
`ballLabelCount`. -/
theorem marginBallClassifier_predict_streamPrefix {d : ℕ} (r : ℕ → ℝ) (ζ : ℝ) (n : ℕ)
    (x : ℝ^d) (ω : ℕ → ℝ^d × Fin 2) :
    (marginBallClassifier r ζ).predict n (streamPrefix n ω) x =
      if ζ * ballTotalCount r n x ω <
          ballLabelCount 1 r n x ω - ballLabelCount 0 r n x ω then 1 else 0 := by
  rw [marginBallClassifier_predict, sampleBallLabelCount_streamPrefix,
    sampleBallLabelCount_streamPrefix, ballLabelCount_zero_add_one]

private abbrev bayesBoundarySet {d : ℕ} (hLim : ℝ^d → ℝ) (ζ : ℝ) : Set (ℝ^d) :=
  {x | hLim x ∈ Ico (1 / 2 - ζ) (1 / 2) ∪ Ioc (1 / 2) (1 / 2 + ζ)}

/-- **Punctured boundary probability mass**
`b(ζ) := ℙ(hLim(X) ∈ [1 / 2 - ζ, 1 / 2) ∪ (1 / 2, 1 / 2 + ζ])`. -/
noncomputable def bayesBoundaryMass {d : ℕ} (μ : Measure (ℝ^d)) (hLim : ℝ^d → ℝ) (ζ : ℝ) : ℝ :=
  μ.real {x | hLim x ∈ Ico (1 / 2 - ζ) (1 / 2) ∪ Ioc (1 / 2) (1 / 2 + ζ)}

/-- Definitional expansion of `bayesBoundaryMass`. -/
theorem bayesBoundaryMass_def {d : ℕ} (μ : Measure (ℝ^d)) (hLim : ℝ^d → ℝ) :
    bayesBoundaryMass μ hLim = fun ζ : ℝ ↦
      μ.real {x | hLim x ∈ Ico (1 / 2 - ζ) (1 / 2) ∪ Ioc (1 / 2) (1 / 2 + ζ)} := by rfl

/-- Pointwise evaluation of `bayesBoundaryMass μ hLim ζ`. -/
@[simp, grind =]
theorem bayesBoundaryMass_apply {d : ℕ} (μ : Measure (ℝ^d)) (hLim : ℝ^d → ℝ) (ζ : ℝ) :
    bayesBoundaryMass μ hLim ζ =
      μ.real {x | hLim x ∈ Ico (1 / 2 - ζ) (1 / 2) ∪ Ioc (1 / 2) (1 / 2 + ζ)} := by rfl

/-- `bayesBoundaryMass μ hLim ζ → 0` as `ζ → 0⁺`. -/
theorem tendsto_bayesBoundaryMass_nhdsGT_zero {d : ℕ} (μ : Measure (ℝ^d)) [IsProbabilityMeasure μ]
    {hLim : ℝ^d → ℝ} (hhLim_meas : Measurable hLim) :
    Tendsto (bayesBoundaryMass μ hLim) (𝓝[>] 0) (𝓝 0) := by
  have hm : ∀ ζ : ℝ, MeasurableSet (bayesBoundarySet hLim ζ) :=
    fun _ ↦ hhLim_meas (measurableSet_Ico.union measurableSet_Ioc)
  have h_eq : bayesBoundaryMass μ hLim = fun ζ : ℝ ↦
      ∫ x, (bayesBoundarySet hLim ζ).indicator (1 : ℝ^d → ℝ) x ∂μ := by
    ext ζ; rw [bayesBoundaryMass_apply, integral_indicator_one (hm ζ)]
  rw [h_eq]
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝[>] (0 : ℝ))
    (F := fun ζ x ↦ (bayesBoundarySet hLim ζ).indicator (1 : ℝ^d → ℝ) x)
    (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun ζ ↦ (measurable_const.indicator (hm ζ)).aestronglyMeasurable)
    (Eventually.of_forall fun ζ ↦ ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ bayesBoundarySet hLim ζ <;> simp [hx])
    (integrable_const 1)
    (ae_of_all _ fun x ↦ by
      by_cases hhalf : hLim x = 1 / 2
      · refine tendsto_const_nhds.congr fun ζ ↦ ?_
        have hnot : x ∉ bayesBoundarySet hLim ζ := by simp [bayesBoundarySet, hhalf]
        simp [hnot]
      · have hpos : 0 < |hLim x - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hhalf)
        refine tendsto_const_nhds.congr' ?_; filter_upwards [Ioo_mem_nhdsGT hpos] with ζ hζ
        have hlt := hζ.2; have hnot : x ∉ bayesBoundarySet hLim ζ := by
          simp only [bayesBoundarySet, mem_ofPred_eq, mem_union, mem_Ico, mem_Ioc, not_or, not_and]
          rcases lt_or_gt_of_ne hhalf with hlt' | hgt'
          · rw [abs_of_neg (by linarith)] at hlt
            exact ⟨fun hle _ ↦ by linarith, fun hgt _ ↦ by linarith⟩
          · rw [abs_of_pos (by linarith)] at hlt
            exact ⟨fun _ hlt'' ↦ by linarith, fun _ hle ↦ by linarith⟩
        simp [hnot])
  simpa using hlim

private theorem le_bayesClassError_of_eventually_le_add_bayesBoundaryMass {d : ℕ}
    (μ : Measure (ℝ^d)) [IsProbabilityMeasure μ] {hLim : ℝ^d → ℝ} (hhLim_meas : Measurable hLim)
    {c : ℝ} (hle : ∀ᶠ ζ : ℝ in 𝓝[>] 0, c ≤ bayesClassError μ hLim + bayesBoundaryMass μ hLim ζ) :
    c ≤ bayesClassError μ hLim := by
  have hlim : Tendsto (fun ζ ↦ bayesClassError μ hLim + bayesBoundaryMass μ hLim ζ)
      (𝓝[>] 0) (𝓝 (bayesClassError μ hLim)) := by
    simpa using tendsto_const_nhds.add (tendsto_bayesBoundaryMass_nhdsGT_zero μ hhLim_meas)
  exact ge_of_tendsto hlim hle

variable {d : ℕ} (μ : Measure (ℝ^d)) [IsProbabilityMeasure μ]
  {h : ℕ → ℝ^d → ℝ} (hh_meas : ∀ i, Measurable (h i)) (hh_mem : ∀ i x, h i x ∈ Icc (0 : ℝ) 1)
include hh_meas hh_mem

private theorem inhomCesaroMean_classPointwiseError_le_one (g : ClassifierRule d) (n : ℕ)
    (x : ℝ^d) : inhomCesaroMean (fun i ↦ classPointwiseError μ h g i x) n ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · exact (inhomCesaroMean_le_of_forall_le fun i _ ↦
      (classPointwiseError_mem_Icc μ hh_meas hh_mem g i x).2).trans (inhomCesaroMean_const hn0).le

private theorem integrable_inhomCesaroMean_classPointwiseError (g : ClassifierRule d) (n : ℕ) :
    Integrable (fun x ↦ inhomCesaroMean (fun i ↦ classPointwiseError μ h g i x) n) μ := by
  simp only [inhomCesaroMean_apply]
  exact (integrable_finsetSum _ fun i _ ↦
    integrable_classPointwiseError μ hh_meas hh_mem g i).const_mul _

private theorem isCoboundedUnder_ge_classAvgError (g : ClassifierRule d) :
    IsCoboundedUnder (· ≥ ·) atTop (classAvgError μ h g) :=
  IsBoundedUnder.isCoboundedUnder_ge ⟨1, eventually_map.mpr (Eventually.of_forall fun n ↦
    (classAvgError_mem_Icc μ hh_meas hh_mem g n).2)⟩

private theorem bddBelow_limsup_classAvgError_range {α : Type*} (f : α → ClassifierRule d) :
    BddBelow (Set.range fun u : α ↦ limsup (classAvgError μ h (f u)) atTop) :=
  ⟨0, by
    rintro _ ⟨u, rfl⟩
    exact (le_liminf_of_le (isCoboundedUnder_ge_classAvgError μ hh_meas hh_mem (f u))
      (Eventually.of_forall fun n ↦ (classAvgError_mem_Icc μ hh_meas hh_mem (f u) n).1)).trans
      (liminf_le_limsup_classAvgError μ hh_meas hh_mem (f u))⟩

private theorem tendsto_classPredProb_compl {g : ClassifierRule d} {x : ℝ^d} {b : Fin 2}
    (hb : Tendsto (fun n ↦ classPredProb μ h g n b x) atTop (𝓝 1)) :
    Tendsto (fun n ↦ classPredProb μ h g n (1 - b) x) atTop (𝓝 0) := by
  have hsub : Tendsto (fun n ↦ 1 - classPredProb μ h g n b x) atTop (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub hb
  rw [sub_self] at hsub; refine hsub.congr fun n ↦ ?_
  have hsum := classPredProb_zero_add_one μ hh_meas hh_mem g n x
  fin_cases b <;> simp_all <;> linarith

variable {hLim : ℝ^d → ℝ} (hunif : HasUniformCesaroConvergence h hLim)
include hunif

/-- **Prediction probability convergence above the Bayes boundary**: when `ζ < 2 h(x) - 1`, the
margin classifier predicts `1` with probability tending to `1` at every Besicovitch-regular
point `x`. -/
theorem tendsto_classPredProb_marginBallClassifier_of_gt
    {x : ℝ^d} (hx : IsBesicovitchRegularPoint μ hLim x)
    {r : ℕ → ℝ} (hr : IsAdmissibleRadiusSeq d r) {ζ : ℝ} (hζ : ζ < 2 * hLim x - 1) :
    Tendsto (fun n ↦ classPredProb μ h (marginBallClassifier r ζ) n 1 x) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ classPredProb μ h (marginBallClassifier r ζ) n 0 x) atTop (𝓝 0) := by
  have := isProbabilityMeasure_inhomDataStreamMeasure (h := h) μ hh_meas hh_mem
  have hhLim_meas := measurable_of_hasUniformCesaroConvergence hh_meas hunif
  have hhLim_mem := mem_Icc_of_hasUniformCesaroConvergence hh_mem hunif
  have h1 : Tendsto (fun n ↦ classPredProb μ h (marginBallClassifier r ζ) n 1 x) atTop (𝓝 1) := by
    simp_rw [classPredProb_apply]
    refine tendsto_measureReal_atTop_one_of_ae_eventually (P := ℙstream μ h)
      (fun n ↦ (((marginBallClassifier r ζ).measurable_predict_left n x).comp
        (measurable_streamPrefix n)) (measurableSet_singleton 1)) ?_
    filter_upwards [ae_tendsto_ballLabelDiff_div_ballTotalCount_of_regular μ hh_meas hh_mem
        hhLim_meas hhLim_mem hunif hx hr,
      ae_eventually_ballTotalCount_pos μ hh_meas hh_mem hx hr] with ω hlim hpos
    filter_upwards [(tendsto_order.mp hlim).1 ζ hζ, hpos] with n hgt hn_pos
    simp only [marginBallClassifier_predict_streamPrefix]
    exact ite_eq_left_iff.mpr fun hnot ↦ (hnot ((lt_div_iff₀ hn_pos).mp hgt)).elim
  exact ⟨h1, tendsto_classPredProb_compl μ hh_meas hh_mem (b := 1) h1⟩

/-- **Prediction probability convergence below the Bayes boundary**: when `2 h(x) - 1 < ζ`, the
margin classifier predicts `0` with probability tending to `1` at every Besicovitch-regular
point `x`. -/
theorem tendsto_classPredProb_marginBallClassifier_of_lt
    {x : ℝ^d} (hx : IsBesicovitchRegularPoint μ hLim x)
    {r : ℕ → ℝ} (hr : IsAdmissibleRadiusSeq d r) {ζ : ℝ} (hζ : 2 * hLim x - 1 < ζ) :
    Tendsto (fun n ↦ classPredProb μ h (marginBallClassifier r ζ) n 0 x) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ classPredProb μ h (marginBallClassifier r ζ) n 1 x) atTop (𝓝 0) := by
  have := isProbabilityMeasure_inhomDataStreamMeasure (h := h) μ hh_meas hh_mem
  have hhLim_meas := measurable_of_hasUniformCesaroConvergence hh_meas hunif
  have hhLim_mem := mem_Icc_of_hasUniformCesaroConvergence hh_mem hunif
  have h0 : Tendsto (fun n ↦ classPredProb μ h (marginBallClassifier r ζ) n 0 x) atTop (𝓝 1) := by
    simp_rw [classPredProb_apply]
    refine tendsto_measureReal_atTop_one_of_ae_eventually (P := ℙstream μ h)
      (fun n ↦ (((marginBallClassifier r ζ).measurable_predict_left n x).comp
        (measurable_streamPrefix n)) (measurableSet_singleton 0)) ?_
    filter_upwards [ae_tendsto_ballLabelDiff_div_ballTotalCount_of_regular μ hh_meas hh_mem
        hhLim_meas hhLim_mem hunif hx hr,
      ae_eventually_ballTotalCount_pos μ hh_meas hh_mem hx hr] with ω hlim hpos
    filter_upwards [(tendsto_order.mp hlim).2 ζ hζ, hpos] with n hlt hn_pos
    simp only [marginBallClassifier_predict_streamPrefix]
    exact ite_eq_right_iff.mpr fun hlt' ↦ (not_lt.mpr ((div_lt_iff₀ hn_pos).mp hlt).le hlt').elim
  exact ⟨h0, tendsto_classPredProb_compl μ hh_meas hh_mem (b := 0) h0⟩

private theorem tendsto_inhomCesaroMean_classPointwiseError_of_tendsto_classPredProb
    {g : ClassifierRule d} {x : ℝ^d} {c0 c1 : ℝ}
    (h0 : Tendsto (fun n ↦ classPredProb μ h g n 0 x) atTop (𝓝 c0))
    (h1 : Tendsto (fun n ↦ classPredProb μ h g n 1 x) atTop (𝓝 c1)) :
    Tendsto (fun n ↦ inhomCesaroMean (fun i ↦ classPointwiseError μ h g i x) n)
      atTop (𝓝 (c0 * hLim x + c1 * (1 - hLim x))) := by
  have _ : IsProbabilityMeasure μ := inferInstance; have _ := hh_meas
  have hb : ∃ M : ℝ, ∀ i, |h i x| ≤ M :=
    ⟨1, fun i ↦ by rw [abs_of_nonneg (hh_mem i x).1]; exact (hh_mem i x).2⟩
  have hb1 : ∃ M : ℝ, ∀ i, |1 - h i x| ≤ M :=
    ⟨1, fun i ↦ by rw [abs_of_nonneg (sub_nonneg.mpr (hh_mem i x).2)]; linarith [(hh_mem i x).1]⟩
  have hces_h := hunif.tendsto_at x
  have hces_1h : Tendsto (fun n ↦ inhomCesaroMean (fun i ↦ 1 - h i x) n)
      atTop (𝓝 (1 - hLim x)) := by
    refine (tendsto_const_nhds.sub hces_h).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn0
    rw [inhomCesaroMean_sub, inhomCesaroMean_const hn0]
  have hsum := (tendsto_inhomCesaroMean_mul_of_tendsto h0 hces_h hb).add
    (tendsto_inhomCesaroMean_mul_of_tendsto h1 hces_1h hb1)
  refine hsum.congr fun n ↦ ?_; rw [← inhomCesaroMean_add]
  refine congrArg (fun f : ℕ → ℝ ↦ inhomCesaroMean f n) ?_
  ext i; simp [classPointwiseError_apply, mul_comm]

/-- Pointwise Cesàro error convergence `n⁻¹ ∑_{i < n} θ_i(x) → 1 - h(x)` when `ζ < 2 h(x) - 1`. -/
theorem tendsto_inhomCesaroMean_classPointwiseError_marginBallClassifier_of_gt
    {x : ℝ^d} (hx : IsBesicovitchRegularPoint μ hLim x)
    {r : ℕ → ℝ} (hr : IsAdmissibleRadiusSeq d r) {ζ : ℝ} (hζ : ζ < 2 * hLim x - 1) :
    Tendsto (fun n ↦
      inhomCesaroMean (fun i ↦ classPointwiseError μ h (marginBallClassifier r ζ) i x) n)
      atTop (𝓝 (1 - hLim x)) := by
  obtain ⟨h1, h0⟩ :=
    tendsto_classPredProb_marginBallClassifier_of_gt μ hh_meas hh_mem hunif hx hr hζ
  simpa using tendsto_inhomCesaroMean_classPointwiseError_of_tendsto_classPredProb
    μ hh_meas hh_mem hunif h0 h1

/-- Pointwise Cesàro error convergence `n⁻¹ ∑_{i < n} θ_i(x) → h(x)` when `2 h(x) - 1 < ζ`. -/
theorem tendsto_inhomCesaroMean_classPointwiseError_marginBallClassifier_of_lt
    {x : ℝ^d} (hx : IsBesicovitchRegularPoint μ hLim x)
    {r : ℕ → ℝ} (hr : IsAdmissibleRadiusSeq d r) {ζ : ℝ} (hζ : 2 * hLim x - 1 < ζ) :
    Tendsto (fun n ↦
      inhomCesaroMean (fun i ↦ classPointwiseError μ h (marginBallClassifier r ζ) i x) n)
      atTop (𝓝 (hLim x)) := by
  obtain ⟨h0, h1⟩ :=
    tendsto_classPredProb_marginBallClassifier_of_lt μ hh_meas hh_mem hunif hx hr hζ
  simpa using tendsto_inhomCesaroMean_classPointwiseError_of_tendsto_classPredProb
    μ hh_meas hh_mem hunif h0 h1

/-- **Asymptotic risk bound for the $\zeta$-margin ball majority classifier**: for every
admissible radius schedule `r` and margin `ζ > 0`, `limsup_{n → ∞} T_n(marginBallClassifier
r ζ) ≤ L^* + b(ζ)`. -/
theorem limsup_classAvgError_marginBallClassifier_le
    {r : ℕ → ℝ} (hr : IsAdmissibleRadiusSeq d r) {ζ : ℝ} (hζ : 0 < ζ) :
    limsup (classAvgError μ h (marginBallClassifier r ζ)) atTop ≤
      bayesClassError μ hLim + bayesBoundaryMass μ hLim ζ := by
  have hhLim_meas := measurable_of_hasUniformCesaroConvergence hh_meas hunif
  have hhLim_mem := mem_Icc_of_hasUniformCesaroConvergence hh_mem hunif
  let g : ClassifierRule d := marginBallClassifier r ζ
  let B : Set (ℝ^d) := bayesBoundarySet hLim ζ
  have hB : MeasurableSet B := hhLim_meas (measurableSet_Ico.union measurableSet_Ioc)
  let F : ℕ → ℝ^d → ℝ := fun n x ↦
    max 0 (inhomCesaroMean (fun i ↦ classPointwiseError μ h g i x) n -
      min (hLim x) (1 - hLim x) - B.indicator (1 : ℝ^d → ℝ) x)
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) μ := fun n ↦ by
    refine (measurable_const.max ?_).aestronglyMeasurable
    have hm1 : Measurable (fun x ↦ inhomCesaroMean (fun i ↦ classPointwiseError μ h g i x) n) := by
      simp only [inhomCesaroMean_apply]; exact (Finset.measurable_sum _ fun i _ ↦
        measurable_classPointwiseError μ hh_meas hh_mem g i).const_mul _
    exact (hm1.sub (hhLim_meas.min (measurable_const.sub hhLim_meas))).sub
      (measurable_const.indicator hB)
  have hF_bdd : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ 1 := fun n ↦ ae_of_all _ fun x ↦ by
    have hces_le := inhomCesaroMean_classPointwiseError_le_one μ hh_meas hh_mem g n x
    have hmin_nn := le_min (hhLim_mem x).1 (sub_nonneg.mpr (hhLim_mem x).2)
    have hind_nn : 0 ≤ B.indicator (1 : ℝ^d → ℝ) x := by by_cases hx : x ∈ B <;> simp [hx]
    rw [norm_of_nonneg (le_max_left 0 _)]; exact max_le zero_le_one (by linarith)
  have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 0) := by
    filter_upwards [ae_isBesicovitchRegularPoint μ hhLim_meas hhLim_mem] with x hx
    by_cases hxB : x ∈ B
    · refine tendsto_const_nhds.congr fun n ↦ ?_
      have hces_le := inhomCesaroMean_classPointwiseError_le_one μ hh_meas hh_mem g n x
      have hmin_nn := le_min (hhLim_mem x).1 (sub_nonneg.mpr (hhLim_mem x).2)
      dsimp only [F]; rw [indicator_of_mem hxB, Pi.one_apply, max_eq_left (by linarith)]
    · have hces_lim : Tendsto (fun n ↦ inhomCesaroMean (fun i ↦ classPointwiseError μ h g i x) n)
          atTop (𝓝 (min (hLim x) (1 - hLim x))) := by
        rcases le_or_gt (hLim x) (1 / 2) with hle | hgt
        · rw [min_eq_left (by linarith)]
          exact tendsto_inhomCesaroMean_classPointwiseError_marginBallClassifier_of_lt
            μ hh_meas hh_mem hunif hx hr (by linarith)
        · have hgt' : 1 / 2 + ζ < hLim x := by
            by_contra hnot; exact hxB (Or.inr ⟨hgt, not_lt.mp hnot⟩)
          rw [min_eq_right (by linarith)]
          exact tendsto_inhomCesaroMean_classPointwiseError_marginBallClassifier_of_gt
            μ hh_meas hh_mem hunif hx hr (by linarith)
      have hsub : Tendsto (fun n ↦ inhomCesaroMean (fun i ↦ classPointwiseError μ h g i x) n -
            min (hLim x) (1 - hLim x) - B.indicator (1 : ℝ^d → ℝ) x)
          atTop (𝓝 (min (hLim x) (1 - hLim x) - min (hLim x) (1 - hLim x))) := by
        simpa [indicator_of_notMem hxB] using
          hces_lim.sub (tendsto_const_nhds (x := min (hLim x) (1 - hLim x)))
      rw [sub_self] at hsub; simpa [F] using (tendsto_const_nhds (x := (0 : ℝ))).max hsub
  have hint_F : Tendsto (fun n ↦ ∫ x, F n x ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      hF_meas (integrable_const 1) hF_bdd hF_lim
  have h_le : ∀ n, classAvgError μ h g n ≤
      bayesClassError μ hLim + bayesBoundaryMass μ hLim ζ + ∫ x, F n x ∂μ := fun n ↦ by
    rw [classAvgError_eq_integral_inhomCesaroMean μ hh_meas hh_mem g n,
      bayesClassError_def, bayesBoundaryMass_apply, ← integral_indicator_one hB]
    have hint_min : Integrable (fun x ↦ min (hLim x) (1 - hLim x)) μ :=
      Integrable.of_mem_Icc 0 1 (hhLim_meas.min (measurable_const.sub hhLim_meas)).aemeasurable
        (ae_of_all _ fun x ↦ ⟨le_min (hhLim_mem x).1 (sub_nonneg.mpr (hhLim_mem x).2),
          (min_le_left _ _).trans (hhLim_mem x).2⟩)
    have hint_B : Integrable (B.indicator (1 : ℝ^d → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hB
    have hint_sum : Integrable (fun x ↦ min (hLim x) (1 - hLim x) +
        B.indicator (1 : ℝ^d → ℝ) x) μ := hint_min.add hint_B
    have hint_Fn : Integrable (F n) μ := Integrable.of_bound (hF_meas n) 1 (hF_bdd n)
    rw [← integral_add hint_min hint_B, ← integral_add hint_sum hint_Fn]
    refine integral_mono (integrable_inhomCesaroMean_classPointwiseError μ hh_meas hh_mem g n)
      (hint_sum.add hint_Fn) fun x ↦ ?_
    have hmax := le_max_right (0 : ℝ) (inhomCesaroMean (fun i ↦ classPointwiseError μ h g i x) n -
      min (hLim x) (1 - hLim x) - B.indicator (1 : ℝ^d → ℝ) x)
    dsimp only [F]; linarith
  have hrhs_lim : Tendsto (fun n ↦
      bayesClassError μ hLim + bayesBoundaryMass μ hLim ζ + ∫ x, F n x ∂μ)
      atTop (𝓝 (bayesClassError μ hLim + bayesBoundaryMass μ hLim ζ)) := by
    simpa using tendsto_const_nhds.add hint_F
  rw [← hrhs_lim.limsup_eq]
  refine limsup_le_limsup (Eventually.of_forall h_le) ?_ hrhs_lim.isBoundedUnder_le
  exact IsBoundedUnder.isCoboundedUnder_le ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦
    (classAvgError_mem_Icc μ hh_meas hh_mem g n).1)⟩

/-- Upper bound `U^* ≤ L^*` under uniform Cesàro convergence. -/
theorem universalClassErrorInf_le_bayesClassError :
    universalClassErrorInf μ h ≤ bayesClassError μ hLim := by
  refine le_bayesClassError_of_eventually_le_add_bayesBoundaryMass μ
    (measurable_of_hasUniformCesaroConvergence hh_meas hunif) ?_
  filter_upwards [self_mem_nhdsWithin] with ζ hζ; rw [universalClassErrorInf_def]
  exact (ciInf_le (bddBelow_limsup_classAvgError_range μ hh_meas hh_mem id)
    (marginBallClassifier (defaultRadiusSeq d) ζ)).trans
    (limsup_classAvgError_marginBallClassifier_le μ hh_meas hh_mem hunif
      (isAdmissibleRadiusSeq_defaultRadiusSeq d) hζ)

end MarginBallClassifierAndUpperBound

section ExistentialLemma31

/-- **Existential universal-classifier asymptotic risk bound**:
for every dimension `d : ℕ` and margin `ζ > 0`, there exists a single universal classifier
`g : ClassifierRule d` independent of `μ`, `h`, and `hLim` such that
`limsup_{n → ∞} T_n(g) ≤ L^* + b(ζ)` whenever `HasUniformCesaroConvergence h hLim` holds. -/
theorem exists_universal_classifier_limsup_le (d : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ g : ClassifierRule d, ∀ (μ : Measure (ℝ^d)) [IsProbabilityMeasure μ]
      {h : ℕ → ℝ^d → ℝ} (_ : ∀ i, Measurable (h i)) (_ : ∀ i x, h i x ∈ Icc (0 : ℝ) 1)
      {hLim : ℝ^d → ℝ}, HasUniformCesaroConvergence h hLim →
        limsup (classAvgError μ h g) atTop ≤
          bayesClassError μ hLim + bayesBoundaryMass μ hLim ζ :=
  ⟨marginBallClassifier (defaultRadiusSeq d) ζ, fun μ _ _ hh_meas hh_mem _ hunif ↦
    limsup_classAvgError_marginBallClassifier_le μ hh_meas hh_mem hunif
      (isAdmissibleRadiusSeq_defaultRadiusSeq d) hζ⟩

end ExistentialLemma31

/-! ### 2. Theorem 3.1 (`\label{thm_ax}`): Optimality $E^* = U^* = L^*$ and universal consistency -/

section Theorem31AndUniversalConsistency

/-- Pointwise Cesàro convergence of Bayes error integrands
`n⁻¹ ∑_{i < n} min(h_i(x), 1 - h_i(x)) → min(h(x), 1 - h(x))`. -/
theorem tendsto_inhomCesaroMean_min_self_one_sub {d : ℕ} {h : ℕ → ℝ^d → ℝ} {hLim : ℝ^d → ℝ}
    (hab : HasUniformCesaroAbsConvergence h hLim) (x : ℝ^d) :
    Tendsto (fun n ↦ inhomCesaroMean (fun i ↦ min (h i x) (1 - h i x)) n)
      atTop (𝓝 (min (hLim x) (1 - hLim x))) := by
  have hab' := hab; rw [hasUniformCesaroAbsConvergence_def] at hab'
  have hdiff : Tendsto (fun n ↦
      inhomCesaroMean (fun i ↦ min (h i x) (1 - h i x)) n - min (hLim x) (1 - hLim x))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (TendstoUniformly.tendsto_at hab' x)
    filter_upwards [eventually_ne_atTop 0] with n hn0
    rw [norm_eq_abs, ← inhomCesaroMean_const (c := min (hLim x) (1 - hLim x)) hn0,
      ← inhomCesaroMean_sub]
    refine (abs_inhomCesaroMean_le _ n).trans (inhomCesaroMean_le_of_forall_le fun i _ ↦ ?_)
    rw [min_self_one_sub_eq_half_sub_abs (h i x), min_self_one_sub_eq_half_sub_abs (hLim x),
      show (1 / 2 - |h i x - 1 / 2|) - (1 / 2 - |hLim x - 1 / 2|) =
        -(|h i x - 1 / 2| - |hLim x - 1 / 2|) by ring, abs_neg]
    exact (abs_abs_sub_abs_le_abs_sub (h i x - 1 / 2) (hLim x - 1 / 2)).trans (by ring_nf; rfl)
  simpa using hdiff.add (tendsto_const_nhds (x := min (hLim x) (1 - hLim x)))

/-- **The universal local-ball majority classification rule** `u_n(x)`: outputs `1` iff `N₁ >
N₀` (equivalently `N₁ > N_tot / 2`). -/
noncomputable def universalInhomClassifier {d : ℕ} (r : ℕ → ℝ) : ClassifierRule d :=
  marginBallClassifier r 0

/-- Definitional expansion of `universalInhomClassifier`. -/
theorem universalInhomClassifier_def {d : ℕ} (r : ℕ → ℝ) :
    universalInhomClassifier (d := d) r = marginBallClassifier r 0 := by rfl

/-- Pointwise evaluation of `(universalInhomClassifier r).predict n u x`. -/
theorem universalInhomClassifier_predict {d : ℕ} (r : ℕ → ℝ) (n : ℕ)
    (u : Fin n → ℝ^d × Fin 2) (x : ℝ^d) :
    (universalInhomClassifier r).predict n u x =
      if 0 < sampleBallLabelCount 1 (r n) n u x - sampleBallLabelCount 0 (r n) n u x then
        1 else 0 := by simp [universalInhomClassifier_def]

/-- Stream-prefix evaluation of `universalInhomClassifier r` in half-total-count form. -/
theorem universalInhomClassifier_predict_streamPrefix_eq_ite_div_two {d : ℕ} (r : ℕ → ℝ) (n : ℕ)
    (x : ℝ^d) (ω : ℕ → ℝ^d × Fin 2) :
    (universalInhomClassifier r).predict n (streamPrefix n ω) x =
      if ballLabelCount 1 r n x ω ≤ ballTotalCount r n x ω / 2 then 0 else 1 := by
  rw [universalInhomClassifier_def, marginBallClassifier_predict_streamPrefix, zero_mul]
  have hsum := ballLabelCount_zero_add_one r n x ω
  split_ifs with h1 h2 <;> first | rfl | (exfalso; linarith)

variable {d : ℕ} (μ : Measure (ℝ^d)) [IsProbabilityMeasure μ]
  {h : ℕ → ℝ^d → ℝ} (hh_meas : ∀ i, Measurable (h i))
  (hh_mem : ∀ i x, h i x ∈ Icc (0 : ℝ) 1) {hLim : ℝ^d → ℝ}
include hh_meas hh_mem

/-- **Convergence of integrated Cesàro pointwise Bayes risks**: convergence of integrated Cesàro
Bayes error bounds `∫ x, (n⁻¹ ∑_{i < n} min(h_i(x), 1 - h_i(x))) ∂μ → L^*`. -/
theorem tendsto_integral_inhomCesaroMean_min (hab : HasUniformCesaroAbsConvergence h hLim) :
    Tendsto (fun n ↦ ∫ x, inhomCesaroMean (fun i ↦ min (h i x) (1 - h i x)) n ∂μ)
      atTop (𝓝 (bayesClassError μ hLim)) := by
  rw [bayesClassError_def]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun n ↦ by
      simp only [inhomCesaroMean_apply]; exact ((Finset.measurable_sum _ fun i _ ↦
        (hh_meas i).min (measurable_const.sub (hh_meas i))).const_mul _).aestronglyMeasurable)
    (integrable_const 1)
    (fun n ↦ ae_of_all _ fun x ↦ by
      have hnn := inhomCesaroMean_nonneg fun i (_ : i < n) ↦
        le_min (hh_mem i x).1 (sub_nonneg.mpr (hh_mem i x).2)
      rw [norm_of_nonneg hnn]; rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · exact (inhomCesaroMean_le_of_forall_le fun i _ ↦
          (min_le_left _ _).trans (hh_mem i x).2).trans (inhomCesaroMean_const hn0).le)
    (ae_of_all _ (tendsto_inhomCesaroMean_min_self_one_sub hab))

/-- Bayes lower bound `L^* ≤ liminf_{n → ∞} T_n(g)` for every classifier `g`. -/
theorem bayesClassError_le_liminf_classAvgError (hab : HasUniformCesaroAbsConvergence h hLim)
    (g : ClassifierRule d) : bayesClassError μ hLim ≤ liminf (classAvgError μ h g) atTop := by
  have hlim := tendsto_integral_inhomCesaroMean_min μ hh_meas hh_mem hab; rw [← hlim.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_) hlim.isBoundedUnder_ge
    (isCoboundedUnder_ge_classAvgError μ hh_meas hh_mem g)
  rw [classAvgError_eq_integral_inhomCesaroMean μ hh_meas hh_mem g n]
  have hint_min : Integrable (fun x ↦ inhomCesaroMean (fun i ↦ min (h i x) (1 - h i x)) n) μ := by
    simp only [inhomCesaroMean_apply]; refine (integrable_finsetSum _ fun i _ ↦ ?_).const_mul _
    exact Integrable.of_mem_Icc 0 1
      ((hh_meas i).min (measurable_const.sub (hh_meas i))).aemeasurable
      (ae_of_all _ fun x ↦ ⟨le_min (hh_mem i x).1 (sub_nonneg.mpr (hh_mem i x).2),
        (min_le_left _ _).trans (hh_mem i x).2⟩)
  exact integral_mono hint_min
    (integrable_inhomCesaroMean_classPointwiseError μ hh_meas hh_mem g n) fun x ↦
    inhomCesaroMean_le_of_forall_le fun i _ ↦ min_le_classPointwiseError μ hh_meas hh_mem g i x

/-- Bayes lower bound `L^* ≤ E^*`. -/
theorem bayesClassError_le_optimalClassErrorInf (hab : HasUniformCesaroAbsConvergence h hLim) :
    bayesClassError μ hLim ≤ optimalClassErrorInf μ h := by
  rw [optimalClassErrorInf_def]
  exact le_ciInf (bayesClassError_le_liminf_classAvgError μ hh_meas hh_mem hab)

/-- **Optimality of the Bayes classification error for $E^*$**: `E^* = L^*`. -/
theorem optimalClassErrorInf_eq_bayesClassError (hab : HasUniformCesaroAbsConvergence h hLim) :
    optimalClassErrorInf μ h = bayesClassError μ hLim :=
  le_antisymm
    ((optimalClassErrorInf_le_universalClassErrorInf μ hh_meas hh_mem).trans
      (universalClassErrorInf_le_bayesClassError μ hh_meas hh_mem hab.hasUniformCesaroConvergence))
    (bayesClassError_le_optimalClassErrorInf μ hh_meas hh_mem hab)

/-- **Optimality of the Bayes classification error for $U^*$**: `U^* = L^*`. -/
theorem universalClassErrorInf_eq_bayesClassError (hab : HasUniformCesaroAbsConvergence h hLim) :
    universalClassErrorInf μ h = bayesClassError μ hLim :=
  le_antisymm
    (universalClassErrorInf_le_bayesClassError μ hh_meas hh_mem hab.hasUniformCesaroConvergence)
    ((bayesClassError_le_optimalClassErrorInf μ hh_meas hh_mem hab).trans
      (optimalClassErrorInf_le_universalClassErrorInf μ hh_meas hh_mem))

/-- Subset-infimum optimality of the Bayes classification error: for any family `U : Set
(ClassifierRule d)` containing `marginBallClassifier (defaultRadiusSeq d) ζ` for all `ζ >
0`, the infimum over `U` of `limsup_{n → ∞} T_n(u)` equals the Bayes error `L^*`. -/
theorem universalClassErrorInf_eq_bayesClassError_of_subset {U : Set (ClassifierRule d)}
    (hU : ∀ {ζ : ℝ}, 0 < ζ → marginBallClassifier (defaultRadiusSeq d) ζ ∈ U)
    (hab : HasUniformCesaroAbsConvergence h hLim) :
    (⨅ u : U, limsup (classAvgError μ h u.1) atTop) = bayesClassError μ hLim := by
  have hunif := hab.hasUniformCesaroConvergence
  have : Nonempty U := ⟨⟨marginBallClassifier (defaultRadiusSeq d) 1, hU zero_lt_one⟩⟩
  refine le_antisymm ?_
    (le_ciInf fun u ↦ (bayesClassError_le_liminf_classAvgError μ hh_meas hh_mem hab u.1).trans
      (liminf_le_limsup_classAvgError μ hh_meas hh_mem u.1))
  refine le_bayesClassError_of_eventually_le_add_bayesBoundaryMass μ
    (measurable_of_hasUniformCesaroConvergence hh_meas hunif) ?_
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  exact (ciInf_le (bddBelow_limsup_classAvgError_range μ hh_meas hh_mem Subtype.val)
    ⟨marginBallClassifier (defaultRadiusSeq d) ζ, hU hζ⟩).trans
    (limsup_classAvgError_marginBallClassifier_le μ hh_meas hh_mem hunif
      (isAdmissibleRadiusSeq_defaultRadiusSeq d) hζ)

/-- **Pointwise Cesàro error convergence away from the tie boundary**: at every
Besicovitch-regular point `x` with `h(x) ≠ 1 / 2`, `n⁻¹ ∑_{i < n} θ_i(x) → min(h(x), 1 -
h(x))`. -/
theorem tendsto_inhomCesaroMean_classPointwiseError_universalInhomClassifier_of_ne_half
    (hunif : HasUniformCesaroConvergence h hLim) {x : ℝ^d} (hx : IsBesicovitchRegularPoint μ hLim x)
    (hne : hLim x ≠ 1 / 2) {r : ℕ → ℝ} (hr : IsAdmissibleRadiusSeq d r) :
    Tendsto (fun n ↦
      inhomCesaroMean (fun i ↦ classPointwiseError μ h (universalInhomClassifier r) i x) n)
      atTop (𝓝 (min (hLim x) (1 - hLim x))) := by
  rw [universalInhomClassifier_def]; rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left (by linarith)]
    exact tendsto_inhomCesaroMean_classPointwiseError_marginBallClassifier_of_lt
      μ hh_meas hh_mem hunif hx hr (by linarith)
  · rw [min_eq_right (by linarith)]
    exact tendsto_inhomCesaroMean_classPointwiseError_marginBallClassifier_of_gt
      μ hh_meas hh_mem hunif hx hr (by linarith)

/-- Convergence of the average classification error `T_n(universalInhomClassifier r) → L^*`
when `ℙ(h(X) = 1 / 2) = 0`. -/
theorem tendsto_classAvgError_universalInhomClassifier
    (hunif : HasUniformCesaroConvergence h hLim) (h_no_tie : μ {x | hLim x = 1 / 2} = 0)
    {r : ℕ → ℝ} (hr : IsAdmissibleRadiusSeq d r) :
    Tendsto (classAvgError μ h (universalInhomClassifier r)) atTop
      (𝓝 (bayesClassError μ hLim)) := by
  have hhLim_meas := measurable_of_hasUniformCesaroConvergence hh_meas hunif
  have hhLim_mem := mem_Icc_of_hasUniformCesaroConvergence hh_mem hunif
  let u : ClassifierRule d := universalInhomClassifier r
  have h_eq : classAvgError μ h u =
      fun n ↦ ∫ x, inhomCesaroMean (fun i ↦ classPointwiseError μ h u i x) n ∂μ := by
    ext n; exact classAvgError_eq_integral_inhomCesaroMean μ hh_meas hh_mem u n
  rw [h_eq, bayesClassError_def]
  have hae_ne : ∀ᵐ x ∂μ, hLim x ≠ 1 / 2 := by rw [ae_iff]; simpa only [not_ne_iff] using h_no_tie
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun n ↦ by
      simp only [inhomCesaroMean_apply]; exact ((Finset.measurable_sum _ fun i _ ↦
        measurable_classPointwiseError μ hh_meas hh_mem u i).const_mul _).aestronglyMeasurable)
    (integrable_const 1)
    (fun n ↦ ae_of_all _ fun x ↦ by
      have hnn := inhomCesaroMean_nonneg fun i (_ : i < n) ↦
        (classPointwiseError_mem_Icc μ hh_meas hh_mem u i x).1
      rw [norm_of_nonneg hnn]
      exact inhomCesaroMean_classPointwiseError_le_one μ hh_meas hh_mem u n x) ?_
  filter_upwards [ae_isBesicovitchRegularPoint μ hhLim_meas hhLim_mem, hae_ne] with x hx hne
  exact tendsto_inhomCesaroMean_classPointwiseError_universalInhomClassifier_of_ne_half
    μ hh_meas hh_mem hunif hx hne hr

/-- **Universal consistency of `universalInhomClassifier`**: `universalInhomClassifier r` is
universally consistent whenever `HasUniformCesaroAbsConvergence h hLim` and
`ℙ(h(X) = 1 / 2) = 0`. -/
theorem isUniversallyConsistentClassifier_universalInhomClassifier
    (hab : HasUniformCesaroAbsConvergence h hLim) (h_no_tie : μ {x | hLim x = 1 / 2} = 0)
    {r : ℕ → ℝ} (hr : IsAdmissibleRadiusSeq d r) :
    IsUniversallyConsistentClassifier μ h (universalInhomClassifier r) := by
  rw [isUniversallyConsistentClassifier_iff,
    (tendsto_classAvgError_universalInhomClassifier μ hh_meas hh_mem
      hab.hasUniformCesaroConvergence h_no_tie hr).limsup_eq,
    universalClassErrorInf_eq_bayesClassError μ hh_meas hh_mem hab]

end Theorem31AndUniversalConsistency

section ExistentialTheorem31

/-- **Existential universal classification consistency**: in every dimension `d : ℕ`, there
exists a single universal classifier `u : ClassifierRule d` independent of `μ`, `h`, and
`hLim` whose average error converges to `L^*` and which is universally consistent for all
`(μ, h, hLim)` satisfying `HasUniformCesaroAbsConvergence h hLim` and `μ {x | hLim x = 1 /
2} = 0`. -/
theorem exists_universallyConsistentClassifier (d : ℕ) :
    ∃ u : ClassifierRule d, ∀ (μ : Measure (ℝ^d)) [IsProbabilityMeasure μ]
      {h : ℕ → ℝ^d → ℝ} (_ : ∀ i, Measurable (h i)) (_ : ∀ i x, h i x ∈ Icc (0 : ℝ) 1)
      {hLim : ℝ^d → ℝ}, HasUniformCesaroAbsConvergence h hLim →
        μ {x | hLim x = 1 / 2} = 0 →
          Tendsto (classAvgError μ h u) atTop (𝓝 (bayesClassError μ hLim)) ∧
            IsUniversallyConsistentClassifier μ h u :=
  ⟨universalInhomClassifier (defaultRadiusSeq d), fun μ _ _ hh_meas hh_mem _ hab h_no_tie ↦
    ⟨tendsto_classAvgError_universalInhomClassifier μ hh_meas hh_mem
        hab.hasUniformCesaroConvergence h_no_tie (isAdmissibleRadiusSeq_defaultRadiusSeq d),
      isUniversallyConsistentClassifier_universalInhomClassifier μ hh_meas hh_mem
        hab h_no_tie (isAdmissibleRadiusSeq_defaultRadiusSeq d)⟩⟩

end ExistentialTheorem31

end Papers.arxiv_2404_02262
