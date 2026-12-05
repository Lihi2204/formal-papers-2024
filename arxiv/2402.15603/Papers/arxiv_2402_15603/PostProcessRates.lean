module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hrad Ghoukasian, Shahab Asoodeh,
   "Differentially Private Fair Binary Classifications", arXiv:2402.15603 (v2),
   https://arxiv.org/abs/2402.15603v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15603.AlgorithmDefs

/-!
# Exact Subgroup Acceptance and Disagreement Rates for Post-Processing

Formalizes the $U(0, 1)$ threshold probability identities, `[0, 1]` threshold bounds, general
two-threshold fair post-processing primitive `gammaFairOfGe` (used in the exact $\mathrm{err}^*$
attainment construction), and the exact closed-form acceptance and disagreement probabilities for
`postProcessFair` across both ordering regimes ($\tilde{\beta} \le \tilde{\alpha}$ and
$\tilde{\alpha} < \tilde{\beta}$) in Hrad Ghoukasian and Shahab Asoodeh, *Differentially Private
Fair Binary Classifications* (`arXiv:2402.15603v2`, `second_version_arXiv_new_template.tex`,
Appendix A lines 993–1025, 1044–1054, and 1124–1129).

## Main declarations

- `Papers.arxiv_2402_15603.measureReal_Iic_uniformMeasure_zero_one`,
  `Papers.arxiv_2402_15603.measureReal_Ioi_uniformMeasure_zero_one`: exact $U(0, 1)$ interval
  probabilities on $[0, 1]$.
- `Papers.arxiv_2402_15603.div_two_mul_left_mem_Icc`,
  `Papers.arxiv_2402_15603.sub_div_two_mul_one_sub_mem_Icc`,
  `Papers.arxiv_2402_15603.sub_div_two_mul_one_sub_mem_Icc_unit`: unit-interval containment for
  the Algorithm 1 and Algorithm 2 randomization thresholds.
- `Papers.arxiv_2402_15603.gammaFairOfGe`,
  `Papers.arxiv_2402_15603.measurable_gammaFairOfGe`: two-threshold randomized post-processing
  rule and joint measurability on $(X \times \mathrm{Bool}) \times \mathbb{R}$.
- `Papers.arxiv_2402_15603.randGroupPosProb_postProcessFair_false_of_le`,
  `Papers.arxiv_2402_15603.randGroupPosProb_postProcessFair_true_of_le`,
  `Papers.arxiv_2402_15603.randSubDisagreeProb_postProcessFair_false_of_le`,
  `Papers.arxiv_2402_15603.randSubDisagreeProb_postProcessFair_true_of_le`,
  `Papers.arxiv_2402_15603.randGroupPosProb_postProcessFair_false_eq`,
  `Papers.arxiv_2402_15603.randGroupPosProb_postProcessFair_true_eq`,
  `Papers.arxiv_2402_15603.randSubDisagreeProb_postProcessFair_false_eq`,
  `Papers.arxiv_2402_15603.randSubDisagreeProb_postProcessFair_true_eq`: exact acceptance and
  disagreement formulas for `postProcessFair`.

## Source correspondence

- `second_version_arXiv_new_template.tex`:
  - Appendix A (lines 993–1025, 1044–1054, and 1124–1129).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2402_15603

section PostProcessFairRates

/-- For $t \in [0, 1]$, the standard uniform measure `TauCeti.Probability.uniformMeasure 0 1`
assigns mass $t$ to the lower interval $(-\infty, t]$. -/
lemma measureReal_Iic_uniformMeasure_zero_one {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (TauCeti.Probability.uniformMeasure 0 1).real (Set.Iic t) = t := by
  rcases ht with ⟨ht0, ht1⟩
  have hcdf := TauCeti.Probability.cdf_uniformMeasure zero_lt_one t
  rw [ProbabilityTheory.cdf_eq_real] at hcdf
  rw [hcdf]
  split_ifs with h1 h2
  · linarith
  · linarith
  · ring

/-- For $t \in [0, 1]$, the standard uniform measure `TauCeti.Probability.uniformMeasure 0 1`
assigns mass $1 - t$ to the upper interval $(t, \infty)$. -/
lemma measureReal_Ioi_uniformMeasure_zero_one {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (TauCeti.Probability.uniformMeasure 0 1).real (Set.Ioi t) = 1 - t := by
  have hcompl : (Set.Ioi t : Set ℝ) = (Set.Iic t)ᶜ := Set.compl_Iic.symm
  rw [hcompl, measureReal_compl measurableSet_Iic, probReal_univ,
    measureReal_Iic_uniformMeasure_zero_one ht]

/-- When $0 \le \tilde{\beta} \le \tilde{\alpha}$, the threshold
$\frac{\tilde{\alpha} + \tilde{\beta}}{2 \tilde{\alpha}}$ lies in $[0, 1]$ (including at
$\tilde{\alpha} = 0$, where Lean's $0 / 0 = 0$ evaluates to $0 \in [0, 1]$). -/
lemma div_two_mul_left_mem_Icc {αTilde βTilde : ℝ} (hβ0 : 0 ≤ βTilde) (hβα : βTilde ≤ αTilde) :
    (αTilde + βTilde) / (2 * αTilde) ∈ Set.Icc 0 1 := by
  rcases eq_or_lt_of_le (hβ0.trans hβα) with hα0 | hαpos
  · subst hα0; simp
  · refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
    rw [div_le_one (by linarith)]
    linarith

/-- When $\tilde{\beta} \le \tilde{\alpha} \le 1$, the threshold
$\frac{\tilde{\alpha} - \tilde{\beta}}{2 (1 - \tilde{\beta})}$ lies in $[0, 1 / 2] \subseteq
[0, 1]$ (including at $\tilde{\beta} = 1$, where $0 / 0 = 0 \in [0, 1 / 2]$). -/
lemma sub_div_two_mul_one_sub_mem_Icc {αTilde βTilde : ℝ} (hβα : βTilde ≤ αTilde)
    (hα1 : αTilde ≤ 1) :
    (αTilde - βTilde) / (2 * (1 - βTilde)) ∈ Set.Icc 0 (1 / 2) := by
  rcases eq_or_lt_of_le (hβα.trans hα1) with hβ1 | hβlt1
  · subst hβ1; norm_num
  · refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith

/-- Corollary: when $\tilde{\beta} \le \tilde{\alpha} \le 1$,
$\frac{\tilde{\alpha} - \tilde{\beta}}{2 (1 - \tilde{\beta})} \in [0, 1]$. -/
lemma sub_div_two_mul_one_sub_mem_Icc_unit {αTilde βTilde : ℝ} (hβα : βTilde ≤ αTilde)
    (hα1 : αTilde ≤ 1) :
    (αTilde - βTilde) / (2 * (1 - βTilde)) ∈ Set.Icc 0 1 := by
  have h := sub_div_two_mul_one_sub_mem_Icc hβα hα1
  exact ⟨h.1, h.2.trans (by norm_num)⟩

variable {X : Type*}

/-- Two-threshold randomized post-processing template matching the $\tilde{\alpha} \ge
\tilde{\beta}$ branch of `postProcessFair`: accepts $(x, 0)$ with probability $p_0$ when
$h_0(x) = 1$, and accepts $(x, 1)$ with probability $p_1$ when $h_1(x) = 0$. -/
noncomputable def gammaFairOfGe (h₀ h₁ : X → Bool) (p₀ p₁ : ℝ) : ℝ → X × Bool → Bool :=
  fun s xa ↦
    if xa.2 then h₁ xa.1 || (!h₁ xa.1 && decide (s ≤ p₁))
    else h₀ xa.1 && decide (s ≤ p₀)

/-- Unfolding formula for `gammaFairOfGe`. -/
lemma gammaFairOfGe_def (h₀ h₁ : X → Bool) (p₀ p₁ : ℝ) (s : ℝ) (xa : X × Bool) :
    gammaFairOfGe h₀ h₁ p₀ p₁ s xa =
      if xa.2 then h₁ xa.1 || (!h₁ xa.1 && decide (s ≤ p₁))
      else h₀ xa.1 && decide (s ≤ p₀) := by
  rfl

private lemma measurable_bool_and {α : Type*} [MeasurableSpace α] {f g : α → Bool}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x ↦ f x && g x) := by
  refine measurable_to_countable' fun b ↦ ?_
  cases b
  · have hset : (fun x ↦ f x && g x) ⁻¹' {false} =
        f ⁻¹' {false} ∪ g ⁻¹' {false} := by
      ext x; cases hfx : f x <;> cases hgx : g x <;> simp [hfx, hgx]
    rw [hset]
    exact (hf (MeasurableSet.singleton false)).union (hg (MeasurableSet.singleton false))
  · have hset : (fun x ↦ f x && g x) ⁻¹' {true} =
        f ⁻¹' {true} ∩ g ⁻¹' {true} := by
      ext x; cases hfx : f x <;> cases hgx : g x <;> simp [hfx, hgx]
    rw [hset]
    exact (hf (MeasurableSet.singleton true)).inter (hg (MeasurableSet.singleton true))

private lemma measurable_bool_or {α : Type*} [MeasurableSpace α] {f g : α → Bool}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x ↦ f x || g x) := by
  refine measurable_to_countable' fun b ↦ ?_
  cases b
  · have hset : (fun x ↦ f x || g x) ⁻¹' {false} =
        f ⁻¹' {false} ∩ g ⁻¹' {false} := by
      ext x; cases hfx : f x <;> cases hgx : g x <;> simp [hfx, hgx]
    rw [hset]
    exact (hf (MeasurableSet.singleton false)).inter (hg (MeasurableSet.singleton false))
  · have hset : (fun x ↦ f x || g x) ⁻¹' {true} =
        f ⁻¹' {true} ∪ g ⁻¹' {true} := by
      ext x; cases hfx : f x <;> cases hgx : g x <;> simp [hfx, hgx]
    rw [hset]
    exact (hf (MeasurableSet.singleton true)).union (hg (MeasurableSet.singleton true))

private lemma measurable_bool_not {α : Type*} [MeasurableSpace α] {f : α → Bool}
    (hf : Measurable f) : Measurable (fun x ↦ !f x) :=
  measurable_from_top.comp hf

variable [MeasurableSpace X]

private lemma measurable_decide_snd_le (p₀ : ℝ) :
    Measurable (fun q : (X × Bool) × ℝ ↦ decide (q.2 ≤ p₀)) := by
  refine measurable_to_countable' fun b ↦ ?_
  cases b
  · have hset : (fun q : (X × Bool) × ℝ ↦ decide (q.2 ≤ p₀)) ⁻¹' {false} =
        Set.univ ×ˢ Set.Ioi p₀ := by
      ext ⟨⟨x, a⟩, s⟩; simp
    rw [hset]
    exact MeasurableSet.univ.prod measurableSet_Ioi
  · have hset : (fun q : (X × Bool) × ℝ ↦ decide (q.2 ≤ p₀)) ⁻¹' {true} =
        Set.univ ×ˢ Set.Iic p₀ := by
      ext ⟨⟨x, a⟩, s⟩; simp
    rw [hset]
    exact MeasurableSet.univ.prod measurableSet_Iic

/-- Joint measurability of `gammaFairOfGe` on `(X × Bool) × ℝ` whenever `h₀, h₁ : X → Bool` are
measurable. -/
lemma measurable_gammaFairOfGe {h₀ h₁ : X → Bool} (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    (p₀ p₁ : ℝ) :
    Measurable (fun q : (X × Bool) × ℝ ↦ gammaFairOfGe h₀ h₁ p₀ p₁ q.2 q.1) := by
  have hx : Measurable (fun q : (X × Bool) × ℝ ↦ q.1.1) :=
    measurable_fst.comp measurable_fst
  have ha : Measurable (fun q : (X × Bool) × ℝ ↦ q.1.2) :=
    measurable_snd.comp measurable_fst
  have hS : MeasurableSet {q : (X × Bool) × ℝ | q.1.2 = true} :=
    ha (MeasurableSet.singleton true)
  have hh₀q : Measurable (fun q : (X × Bool) × ℝ ↦ h₀ q.1.1) := hh₀.comp hx
  have hh₁q : Measurable (fun q : (X × Bool) × ℝ ↦ h₁ q.1.1) := hh₁.comp hx
  simp_rw [gammaFairOfGe_def]
  exact Measurable.ite hS
    (measurable_bool_or hh₁q
      (measurable_bool_and (measurable_bool_not hh₁q) (measurable_decide_snd_le p₁)))
    (measurable_bool_and hh₀q (measurable_decide_snd_le p₀))

/-- Positive-prediction rate of `gammaFairOfGe h₀ h₁ p₀ p₁` on subgroup $A = 0$ (`false`). -/
lemma randGroupPosProb_gammaFairOfGe_false (μ₀ : Measure X)
    (h₀ h₁ : X → Bool) {p₀ p₁ : ℝ} (hp₀ : p₀ ∈ Set.Icc 0 1) :
    randGroupPosProb μ₀ (gammaFairOfGe h₀ h₁ p₀ p₁) false = subPosProb μ₀ h₀ * p₀ := by
  rw [randGroupPosProb_def, subPosProb_def]
  have hset : {p : X × ℝ | gammaFairOfGe h₀ h₁ p₀ p₁ p.2 (p.1, false) = true} =
      {x : X | h₀ x = true} ×ˢ Set.Iic p₀ := by
    ext ⟨x, s⟩
    simp [gammaFairOfGe]
  rw [hset, MeasureTheory.measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
    ← MeasureTheory.measureReal_def, ← MeasureTheory.measureReal_def,
    measureReal_Iic_uniformMeasure_zero_one hp₀]

/-- Prediction-change rate of `gammaFairOfGe h₀ h₁ p₀ p₁` on subgroup $A = 0$ (`false`). -/
lemma randSubDisagreeProb_gammaFairOfGe_false (μ₀ : Measure X)
    (h₀ h₁ : X → Bool) {p₀ p₁ : ℝ} (hp₀ : p₀ ∈ Set.Icc 0 1) :
    randSubDisagreeProb μ₀ (gammaFairOfGe h₀ h₁ p₀ p₁) h₀ false =
      subPosProb μ₀ h₀ * (1 - p₀) := by
  rw [randSubDisagreeProb_def, subPosProb_def]
  have hset : {p : X × ℝ | gammaFairOfGe h₀ h₁ p₀ p₁ p.2 (p.1, false) ≠ h₀ p.1} =
      {x : X | h₀ x = true} ×ˢ Set.Ioi p₀ := by
    ext ⟨x, s⟩
    simp only [Set.mem_ofPred_eq, gammaFairOfGe, Set.mem_prod, Set.mem_Ioi]
    cases hh₀ : h₀ x <;> simp
  rw [hset, MeasureTheory.measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
    ← MeasureTheory.measureReal_def, ← MeasureTheory.measureReal_def,
    measureReal_Ioi_uniformMeasure_zero_one hp₀]

/-- Prediction-change rate of `gammaFairOfGe h₀ h₁ p₀ p₁` on subgroup $A = 1$ (`true`). -/
lemma randSubDisagreeProb_gammaFairOfGe_true (μ₁ : Measure X) [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) (hh₁ : Measurable h₁) {p₀ p₁ : ℝ} (hp₁ : p₁ ∈ Set.Icc 0 1) :
    randSubDisagreeProb μ₁ (gammaFairOfGe h₀ h₁ p₀ p₁) h₁ true =
      (1 - subPosProb μ₁ h₁) * p₁ := by
  rw [randSubDisagreeProb_def, subPosProb_def]
  have hset : {p : X × ℝ | gammaFairOfGe h₀ h₁ p₀ p₁ p.2 (p.1, true) ≠ h₁ p.1} =
      {x : X | h₁ x = true}ᶜ ×ˢ Set.Iic p₁ := by
    ext ⟨x, s⟩
    simp only [Set.mem_ofPred_eq, gammaFairOfGe, ↓reduceIte, Set.mem_prod,
      Set.mem_compl_iff, Set.mem_Iic]
    cases hh₁x : h₁ x <;> simp
  have hmeas₁ : MeasurableSet {x : X | h₁ x = true} := hh₁ (MeasurableSet.singleton true)
  rw [hset, MeasureTheory.measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
    ← MeasureTheory.measureReal_def, ← MeasureTheory.measureReal_def,
    measureReal_compl hmeas₁, probReal_univ,
    measureReal_Iic_uniformMeasure_zero_one hp₁]

/-- Positive-prediction rate of `gammaFairOfGe h₀ h₁ p₀ p₁` on subgroup $A = 1$ (`true`). -/
lemma randGroupPosProb_gammaFairOfGe_true (μ₁ : Measure X) [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) (hh₁ : Measurable h₁) {p₀ p₁ : ℝ} (hp₁ : p₁ ∈ Set.Icc 0 1) :
    randGroupPosProb μ₁ (gammaFairOfGe h₀ h₁ p₀ p₁) true =
      subPosProb μ₁ h₁ + (1 - subPosProb μ₁ h₁) * p₁ := by
  rw [randGroupPosProb_def, subPosProb_def]
  have hset : {p : X × ℝ | gammaFairOfGe h₀ h₁ p₀ p₁ p.2 (p.1, true) = true} =
      ({x : X | h₁ x = true}ᶜ ×ˢ Set.Ioi p₁)ᶜ := by
    ext ⟨x, s⟩
    simp only [Set.mem_ofPred_eq, gammaFairOfGe, ↓reduceIte, Set.mem_compl_iff,
      Set.mem_prod, Set.mem_Ioi]
    cases hh₁x : h₁ x <;> simp
  have hmeas₁ : MeasurableSet {x : X | h₁ x = true} := hh₁ (MeasurableSet.singleton true)
  have hmeas_prod : MeasurableSet ({x : X | h₁ x = true}ᶜ ×ˢ Set.Ioi p₁) :=
    hmeas₁.compl.prod measurableSet_Ioi
  rw [hset, measureReal_compl hmeas_prod, probReal_univ, MeasureTheory.measureReal_def,
    Measure.prod_prod, ENNReal.toReal_mul, ← MeasureTheory.measureReal_def,
    ← MeasureTheory.measureReal_def, measureReal_compl hmeas₁, probReal_univ,
    measureReal_Ioi_uniformMeasure_zero_one hp₁]
  ring

/-- Positive-prediction rate of `postProcessFair h₀ h₁ αTilde βTilde` on subgroup $A = 0$ (`false`)
when $0 \le \tilde{\beta} \le \tilde{\alpha}$:
$$\mathbb{P}_{\mu^X_0}(h_{\mathrm{Fair}}(X, 0) = 1) =
  \alpha \cdot \frac{\tilde{\alpha} + \tilde{\beta}}{2 \tilde{\alpha}}$$
(Appendix A, line 998 and line 1046). -/
theorem randGroupPosProb_postProcessFair_false_of_le (μ₀ : Measure X)
    (h₀ h₁ : X → Bool) {αTilde βTilde : ℝ} (hβ0 : 0 ≤ βTilde) (hβα : βTilde ≤ αTilde) :
    randGroupPosProb μ₀ (postProcessFair h₀ h₁ αTilde βTilde) false =
      subPosProb μ₀ h₀ * ((αTilde + βTilde) / (2 * αTilde)) := by
  have heq :
      randGroupPosProb μ₀ (postProcessFair h₀ h₁ αTilde βTilde) false =
        randGroupPosProb μ₀
          (gammaFairOfGe h₀ h₁ ((αTilde + βTilde) / (2 * αTilde))
            ((αTilde - βTilde) / (2 * (1 - βTilde)))) false := by
    rw [randGroupPosProb_def, randGroupPosProb_def]
    congr 1; ext ⟨x, s⟩
    simp [postProcessFair_false_of_le h₀ h₁ hβα, gammaFairOfGe]
  rw [heq]
  exact randGroupPosProb_gammaFairOfGe_false μ₀ h₀ h₁ (div_two_mul_left_mem_Icc hβ0 hβα)

/-- Prediction-change rate of `postProcessFair h₀ h₁ αTilde βTilde` on subgroup $A = 0$ (`false`)
when $0 \le \tilde{\beta} \le \tilde{\alpha}$:
$$\mathbb{P}_{\mu^X_0}(h_{\mathrm{Fair}}(X, 0) \neq h_0(X)) =
  \alpha \cdot \Bigl(1 - \frac{\tilde{\alpha} + \tilde{\beta}}{2 \tilde{\alpha}}\Bigr)$$
(Appendix A, line 1012 and line 1127). -/
theorem randSubDisagreeProb_postProcessFair_false_of_le (μ₀ : Measure X)
    (h₀ h₁ : X → Bool) {αTilde βTilde : ℝ} (hβ0 : 0 ≤ βTilde) (hβα : βTilde ≤ αTilde) :
    randSubDisagreeProb μ₀ (postProcessFair h₀ h₁ αTilde βTilde) h₀ false =
      subPosProb μ₀ h₀ * (1 - (αTilde + βTilde) / (2 * αTilde)) := by
  have heq :
      randSubDisagreeProb μ₀ (postProcessFair h₀ h₁ αTilde βTilde) h₀ false =
        randSubDisagreeProb μ₀
          (gammaFairOfGe h₀ h₁ ((αTilde + βTilde) / (2 * αTilde))
            ((αTilde - βTilde) / (2 * (1 - βTilde)))) h₀ false := by
    rw [randSubDisagreeProb_def, randSubDisagreeProb_def]
    congr 1; ext ⟨x, s⟩
    simp [postProcessFair_false_of_le h₀ h₁ hβα, gammaFairOfGe]
  rw [heq]
  exact randSubDisagreeProb_gammaFairOfGe_false μ₀ h₀ h₁ (div_two_mul_left_mem_Icc hβ0 hβα)

/-- Prediction-change rate of `postProcessFair h₀ h₁ αTilde βTilde` on subgroup $A = 1$ (`true`)
when $\tilde{\beta} \le \tilde{\alpha} \le 1$:
$$\mathbb{P}_{\mu^X_1}(h_{\mathrm{Fair}}(X, 1) \neq h_1(X)) =
  (1 - \beta) \cdot \frac{\tilde{\alpha} - \tilde{\beta}}{2 (1 - \tilde{\beta})}$$
(Appendix A, line 1015 and line 1127). -/
theorem randSubDisagreeProb_postProcessFair_true_of_le (μ₁ : Measure X) [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) (hh₁ : Measurable h₁) {αTilde βTilde : ℝ}
    (hβα : βTilde ≤ αTilde) (hα1 : αTilde ≤ 1) :
    randSubDisagreeProb μ₁ (postProcessFair h₀ h₁ αTilde βTilde) h₁ true =
      (1 - subPosProb μ₁ h₁) * ((αTilde - βTilde) / (2 * (1 - βTilde))) := by
  have heq :
      randSubDisagreeProb μ₁ (postProcessFair h₀ h₁ αTilde βTilde) h₁ true =
        randSubDisagreeProb μ₁
          (gammaFairOfGe h₀ h₁ ((αTilde + βTilde) / (2 * αTilde))
            ((αTilde - βTilde) / (2 * (1 - βTilde)))) h₁ true := by
    rw [randSubDisagreeProb_def, randSubDisagreeProb_def]
    congr 1; ext ⟨x, s⟩
    simp [postProcessFair_true_of_le h₀ h₁ hβα, gammaFairOfGe]
  rw [heq]
  exact randSubDisagreeProb_gammaFairOfGe_true μ₁ h₀ h₁ hh₁
    (sub_div_two_mul_one_sub_mem_Icc_unit hβα hα1)

/-- Positive-prediction rate of `postProcessFair h₀ h₁ αTilde βTilde` on subgroup $A = 1$ (`true`)
when $\tilde{\beta} \le \tilde{\alpha} \le 1$:
$$\mathbb{P}_{\mu^X_1}(h_{\mathrm{Fair}}(X, 1) = 1) =
  \beta + (1 - \beta) \cdot \frac{\tilde{\alpha} - \tilde{\beta}}{2 (1 - \tilde{\beta})}$$
(Appendix A, lines 1001–1005 and lines 1052–1053). -/
theorem randGroupPosProb_postProcessFair_true_of_le (μ₁ : Measure X) [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) (hh₁ : Measurable h₁) {αTilde βTilde : ℝ}
    (hβα : βTilde ≤ αTilde) (hα1 : αTilde ≤ 1) :
    randGroupPosProb μ₁ (postProcessFair h₀ h₁ αTilde βTilde) true =
      subPosProb μ₁ h₁ + (1 - subPosProb μ₁ h₁) * ((αTilde - βTilde) / (2 * (1 - βTilde))) := by
  have heq :
      randGroupPosProb μ₁ (postProcessFair h₀ h₁ αTilde βTilde) true =
        randGroupPosProb μ₁
          (gammaFairOfGe h₀ h₁ ((αTilde + βTilde) / (2 * αTilde))
            ((αTilde - βTilde) / (2 * (1 - βTilde)))) true := by
    rw [randGroupPosProb_def, randGroupPosProb_def]
    congr 1; ext ⟨x, s⟩
    simp [postProcessFair_true_of_le h₀ h₁ hβα, gammaFairOfGe]
  rw [heq]
  exact randGroupPosProb_gammaFairOfGe_true μ₁ h₀ h₁ hh₁
    (sub_div_two_mul_one_sub_mem_Icc_unit hβα hα1)

/-- Positive-prediction rate of `postProcessFair h₀ h₁ αTilde βTilde` on subgroup $A = 1$ (`true`)
in the symmetric regime $0 \le \tilde{\alpha} < \tilde{\beta}$. -/
theorem randGroupPosProb_postProcessFair_true_of_lt (μ₁ : Measure X)
    (h₀ h₁ : X → Bool) {αTilde βTilde : ℝ} (hα0 : 0 ≤ αTilde) (hαβ : αTilde < βTilde) :
    randGroupPosProb μ₁ (postProcessFair h₀ h₁ αTilde βTilde) true =
      subPosProb μ₁ h₁ * ((αTilde + βTilde) / (2 * βTilde)) := by
  have hswap :
      randGroupPosProb μ₁ (postProcessFair h₀ h₁ αTilde βTilde) true =
        randGroupPosProb μ₁ (postProcessFair h₁ h₀ βTilde αTilde) false := by
    rw [randGroupPosProb_def, randGroupPosProb_def]
    congr 1; ext ⟨x, s⟩
    simp only [Set.mem_ofPred_eq, postProcessFair_swap h₀ h₁ hαβ.ne s x true, Bool.not_true]
  rw [hswap, randGroupPosProb_postProcessFair_false_of_le μ₁ h₁ h₀ hα0 hαβ.le,
    add_comm βTilde αTilde]

/-- Prediction-change rate of `postProcessFair h₀ h₁ αTilde βTilde` on subgroup $A = 1$ (`true`)
in the symmetric regime $0 \le \tilde{\alpha} < \tilde{\beta}$. -/
theorem randSubDisagreeProb_postProcessFair_true_of_lt (μ₁ : Measure X)
    (h₀ h₁ : X → Bool) {αTilde βTilde : ℝ} (hα0 : 0 ≤ αTilde) (hαβ : αTilde < βTilde) :
    randSubDisagreeProb μ₁ (postProcessFair h₀ h₁ αTilde βTilde) h₁ true =
      subPosProb μ₁ h₁ * (1 - (αTilde + βTilde) / (2 * βTilde)) := by
  have hswap :
      randSubDisagreeProb μ₁ (postProcessFair h₀ h₁ αTilde βTilde) h₁ true =
        randSubDisagreeProb μ₁ (postProcessFair h₁ h₀ βTilde αTilde) h₁ false := by
    rw [randSubDisagreeProb_def, randSubDisagreeProb_def]
    congr 1; ext ⟨x, s⟩
    simp only [Set.mem_ofPred_eq, postProcessFair_swap h₀ h₁ hαβ.ne s x true, Bool.not_true]
  rw [hswap, randSubDisagreeProb_postProcessFair_false_of_le μ₁ h₁ h₀ hα0 hαβ.le,
    add_comm βTilde αTilde]

/-- Positive-prediction rate of `postProcessFair h₀ h₁ αTilde βTilde` on subgroup $A = 0$ (`false`)
in the symmetric regime $\tilde{\alpha} < \tilde{\beta} \le 1$. -/
theorem randGroupPosProb_postProcessFair_false_of_lt (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) {αTilde βTilde : ℝ}
    (hαβ : αTilde < βTilde) (hβ1 : βTilde ≤ 1) :
    randGroupPosProb μ₀ (postProcessFair h₀ h₁ αTilde βTilde) false =
      subPosProb μ₀ h₀ + (1 - subPosProb μ₀ h₀) * ((βTilde - αTilde) / (2 * (1 - αTilde))) := by
  have hswap :
      randGroupPosProb μ₀ (postProcessFair h₀ h₁ αTilde βTilde) false =
        randGroupPosProb μ₀ (postProcessFair h₁ h₀ βTilde αTilde) true := by
    rw [randGroupPosProb_def, randGroupPosProb_def]
    congr 1; ext ⟨x, s⟩
    simp only [Set.mem_ofPred_eq, postProcessFair_swap h₀ h₁ hαβ.ne s x false, Bool.not_false]
  rw [hswap, randGroupPosProb_postProcessFair_true_of_le μ₀ h₁ h₀ hh₀ hαβ.le hβ1]

/-- Prediction-change rate of `postProcessFair h₀ h₁ αTilde βTilde` on subgroup $A = 0$ (`false`)
in the symmetric regime $\tilde{\alpha} < \tilde{\beta} \le 1$. -/
theorem randSubDisagreeProb_postProcessFair_false_of_lt (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) {αTilde βTilde : ℝ}
    (hαβ : αTilde < βTilde) (hβ1 : βTilde ≤ 1) :
    randSubDisagreeProb μ₀ (postProcessFair h₀ h₁ αTilde βTilde) h₀ false =
      (1 - subPosProb μ₀ h₀) * ((βTilde - αTilde) / (2 * (1 - αTilde))) := by
  have hswap :
      randSubDisagreeProb μ₀ (postProcessFair h₀ h₁ αTilde βTilde) h₀ false =
        randSubDisagreeProb μ₀ (postProcessFair h₁ h₀ βTilde αTilde) h₀ true := by
    rw [randSubDisagreeProb_def, randSubDisagreeProb_def]
    congr 1; ext ⟨x, s⟩
    simp only [Set.mem_ofPred_eq, postProcessFair_swap h₀ h₁ hαβ.ne s x false, Bool.not_false]
  rw [hswap, randSubDisagreeProb_postProcessFair_true_of_le μ₀ h₁ h₀ hh₀ hαβ.le hβ1]

/-- Closed-form piecewise formula for
`randGroupPosProb μ₀ (postProcessFair h₀ h₁ αTilde βTilde) false` when $\tilde{\beta} \in
[0, 1]$. -/
lemma randGroupPosProb_postProcessFair_false_eq (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀)
    {αTilde βTilde : ℝ} (hβT : βTilde ∈ Set.Icc 0 1) :
    randGroupPosProb μ₀ (postProcessFair h₀ h₁ αTilde βTilde) false =
      if βTilde ≤ αTilde then
        subPosProb μ₀ h₀ * ((αTilde + βTilde) / (2 * αTilde))
      else
        subPosProb μ₀ h₀ +
          (1 - subPosProb μ₀ h₀) * ((βTilde - αTilde) / (2 * (1 - αTilde))) := by
  split_ifs with hβα
  · exact randGroupPosProb_postProcessFair_false_of_le μ₀ h₀ h₁ hβT.1 hβα
  · exact randGroupPosProb_postProcessFair_false_of_lt μ₀ h₀ h₁ hh₀ (not_le.mp hβα) hβT.2

/-- Closed-form piecewise formula for
`randGroupPosProb μ₁ (postProcessFair h₀ h₁ αTilde βTilde) true` when $\tilde{\alpha} \in
[0, 1]$. -/
lemma randGroupPosProb_postProcessFair_true_eq (μ₁ : Measure X) [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) (hh₁ : Measurable h₁)
    {αTilde βTilde : ℝ} (hαT : αTilde ∈ Set.Icc 0 1) :
    randGroupPosProb μ₁ (postProcessFair h₀ h₁ αTilde βTilde) true =
      if βTilde ≤ αTilde then
        subPosProb μ₁ h₁ +
          (1 - subPosProb μ₁ h₁) * ((αTilde - βTilde) / (2 * (1 - βTilde)))
      else
        subPosProb μ₁ h₁ * ((αTilde + βTilde) / (2 * βTilde)) := by
  split_ifs with hβα
  · exact randGroupPosProb_postProcessFair_true_of_le μ₁ h₀ h₁ hh₁ hβα hαT.2
  · exact randGroupPosProb_postProcessFair_true_of_lt μ₁ h₀ h₁ hαT.1 (not_le.mp hβα)

/-- Closed-form piecewise formula for
`randSubDisagreeProb μ₀ (postProcessFair h₀ h₁ αTilde βTilde) h₀ false` when
$\tilde{\beta} \in [0, 1]$. -/
lemma randSubDisagreeProb_postProcessFair_false_eq (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀)
    {αTilde βTilde : ℝ} (hβT : βTilde ∈ Set.Icc 0 1) :
    randSubDisagreeProb μ₀ (postProcessFair h₀ h₁ αTilde βTilde) h₀ false =
      if βTilde ≤ αTilde then
        subPosProb μ₀ h₀ * (1 - (αTilde + βTilde) / (2 * αTilde))
      else
        (1 - subPosProb μ₀ h₀) * ((βTilde - αTilde) / (2 * (1 - αTilde))) := by
  split_ifs with hβα
  · exact randSubDisagreeProb_postProcessFair_false_of_le μ₀ h₀ h₁ hβT.1 hβα
  · exact randSubDisagreeProb_postProcessFair_false_of_lt μ₀ h₀ h₁ hh₀ (not_le.mp hβα) hβT.2

/-- Closed-form piecewise formula for
`randSubDisagreeProb μ₁ (postProcessFair h₀ h₁ αTilde βTilde) h₁ true` when
$\tilde{\alpha} \in [0, 1]$. -/
lemma randSubDisagreeProb_postProcessFair_true_eq (μ₁ : Measure X) [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) (hh₁ : Measurable h₁)
    {αTilde βTilde : ℝ} (hαT : αTilde ∈ Set.Icc 0 1) :
    randSubDisagreeProb μ₁ (postProcessFair h₀ h₁ αTilde βTilde) h₁ true =
      if βTilde ≤ αTilde then
        (1 - subPosProb μ₁ h₁) * ((αTilde - βTilde) / (2 * (1 - βTilde)))
      else
        subPosProb μ₁ h₁ * (1 - (αTilde + βTilde) / (2 * βTilde)) := by
  split_ifs with hβα
  · exact randSubDisagreeProb_postProcessFair_true_of_le μ₁ h₀ h₁ hh₁ hβα hαT.2
  · exact randSubDisagreeProb_postProcessFair_true_of_lt μ₁ h₀ h₁ hαT.1 (not_le.mp hβα)

end PostProcessFairRates

end Papers.arxiv_2402_15603
