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

public import Papers.arxiv_2402_15603.PostProcessRates
public import Papers.arxiv_2402_15603.Proposition1

/-!
# Fair Binary Classification Post-Processing Without Privacy

Formalizes Section III-A (`\label{fair_post-proc_no_privacy}`, Algorithm 1 `\label{algorithm1}`,
and Theorem 2 `\label{algorithm1guarantees}`), Equation (1), and Appendix A
(`lines 993–1025` and `1160`) of Hrad Ghoukasian and Shahab Asoodeh, *Differentially Private Fair
Binary Classifications* (`arXiv:2402.15603v2`):

1. **Guarantees of Algorithm 1 (Theorem 2)**:
   - Perfect statistical parity $\Delta_{SP}(h^*_{\mathrm{Fair}}) = 0$ and exact attainment of the
     Proposition 1 utility lower bound $|\alpha - \beta|$ across all randomized classifiers over any
     probability space $(\Omega, \nu)$ (`algorithm1_guarantees_of_measure`), uniform-seed
     classifiers (`algorithm1_guarantees`), under $\alpha \ge \beta$
     (`algorithm1_guarantees_of_ge`), and on joint-conditioned distributions
     (`algorithm1_guarantees_joint`), together with measurability of `optimalFairClassifier`.
2. **Exact characterization of the minimum prediction-change benchmark $\mathrm{err}^*$
   (Equation (1))**:
   - Exact closed-form evaluation $\mathrm{err}^*(h_0^*, h_1^*, \gamma) =
     \max(0, |\alpha - \beta| - \gamma)$ (`errStar_eq_max_zero_sub`), existence of an explicit
     jointly measurable attaining classifier (`exists_measurable_isRandStatParity_eq_errStar`,
     `errStar_eq_sInf_measurable`), and invariance across arbitrary probability spaces
     $(\Omega, \nu)$ (`errStar_le_of_isRandStatParityOf`).

## Main declarations

- `Papers.arxiv_2402_15603.randStatParityGap_optimalFairClassifier`,
  `Papers.arxiv_2402_15603.randTotalDisagreeProb_optimalFairClassifier`,
  `Papers.arxiv_2402_15603.measurable_optimalFairClassifier`,
  `Papers.arxiv_2402_15603.algorithm1_guarantees_of_measure`,
  `Papers.arxiv_2402_15603.algorithm1_guarantees`,
  `Papers.arxiv_2402_15603.algorithm1_guarantees_of_ge`,
  `Papers.arxiv_2402_15603.algorithm1_guarantees_joint`: Theorem 2.
- `Papers.arxiv_2402_15603.sub_le_errStar`, `Papers.arxiv_2402_15603.errStar_eq_max_zero_sub`,
  `Papers.arxiv_2402_15603.exists_measurable_isRandStatParity_eq_errStar`,
  `Papers.arxiv_2402_15603.exists_isRandStatParity_eq_errStar`,
  `Papers.arxiv_2402_15603.errStar_eq_sInf_measurable`,
  `Papers.arxiv_2402_15603.errStar_le_of_isRandStatParityOf`,
  `Papers.arxiv_2402_15603.errStar_zero_eq`: exact characterization of $\mathrm{err}^*$.

## Source correspondence

- `second_version_arXiv_new_template.tex`:
  - Section III-A, Theorem 2 (`\label{algorithm1guarantees}`, lines 331–338) and Appendix A proof
    (lines 993–1025): `randGroupPosProb_optimalFairClassifier_false`,
    `randGroupPosProb_optimalFairClassifier_true`,
    `randSubDisagreeProb_optimalFairClassifier_false`,
    `randSubDisagreeProb_optimalFairClassifier_true`,
    `randStatParityGap_optimalFairClassifier`, `randTotalDisagreeProb_optimalFairClassifier`,
    `algorithm1_guarantees_of_measure`, `algorithm1_guarantees`, `algorithm1_guarantees_of_ge`,
    `algorithm1_guarantees_joint`.
  - Section III-B, Equation (1) (`\label{Def:err}`, lines 453–462) and Appendix A line 1160:
    `sub_le_errStar`, `max_zero_sub_le_errStar`, `errStar_eq_max_zero_sub`,
    `exists_measurable_isRandStatParity_eq_errStar`, `exists_isRandStatParity_eq_errStar`,
    `errStar_eq_sInf_measurable`, `errStar_le_of_isRandStatParityOf`, `errStar_zero_eq`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2402_15603

/-! ### Theorem 2: Statistical parity and utility optimality of Algorithm 1 -/

section Algorithm1Guarantees

variable {X : Type*} [MeasurableSpace X]

/-- For a probability measure $\mu_a$ on $\mathcal{X}$, `subPosProb μa ha` lies in $[0, 1]$. -/
lemma subPosProb_mem_Icc (μa : Measure X) [IsProbabilityMeasure μa] (ha : X → Bool) :
    subPosProb μa ha ∈ Set.Icc 0 1 := by
  rw [subPosProb_def]
  exact ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩

/-- Joint measurability of `postProcessFair h₀ h₁ αTilde βTilde` as a map `(X × Bool) × ℝ → Bool`
whenever `h₀, h₁ : X → Bool` are measurable. -/
lemma measurable_postProcessFair_eval {h₀ h₁ : X → Bool} (hh₀ : Measurable h₀)
    (hh₁ : Measurable h₁) (αTilde βTilde : ℝ) :
    Measurable (fun q : (X × Bool) × ℝ ↦
      postProcessFair h₀ h₁ αTilde βTilde q.2 q.1) := by
  by_cases hβα : βTilde ≤ αTilde
  · have hEq :
        (fun q : (X × Bool) × ℝ ↦ postProcessFair h₀ h₁ αTilde βTilde q.2 q.1) =
          fun q : (X × Bool) × ℝ ↦
            gammaFairOfGe h₀ h₁ ((αTilde + βTilde) / (2 * αTilde))
              ((αTilde - βTilde) / (2 * (1 - βTilde))) q.2 q.1 := by
      ext ⟨⟨x, a⟩, s⟩
      cases a <;> simp [postProcessFair_def, gammaFairOfGe_def, hβα]
    rw [hEq]
    exact measurable_gammaFairOfGe hh₀ hh₁ _ _
  · have hEq :
        (fun q : (X × Bool) × ℝ ↦ postProcessFair h₀ h₁ αTilde βTilde q.2 q.1) =
          fun q : (X × Bool) × ℝ ↦
            gammaFairOfGe h₁ h₀ ((αTilde + βTilde) / (2 * βTilde))
              ((βTilde - αTilde) / (2 * (1 - αTilde))) q.2 (q.1.1, !q.1.2) := by
      ext ⟨⟨x, a⟩, s⟩
      cases a <;> simp [postProcessFair_def, gammaFairOfGe_def, hβα]
    rw [hEq]
    have hperm : Measurable (fun q : (X × Bool) × ℝ ↦ ((q.1.1, !q.1.2), q.2)) :=
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_from_top.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd
    exact (measurable_gammaFairOfGe hh₁ hh₀ _ _).comp hperm

/-- Joint measurability of `optimalFairClassifier μ₀ μ₁ h₀ h₁` on `(X × Bool) × ℝ` whenever
`h₀, h₁` are measurable. -/
lemma measurable_optimalFairClassifier (μ₀ μ₁ : Measure X) {h₀ h₁ : X → Bool}
    (hh₀ : Measurable h₀) (hh₁ : Measurable h₁) :
    Measurable (fun q : (X × Bool) × ℝ ↦ optimalFairClassifier μ₀ μ₁ h₀ h₁ q.2 q.1) := by
  rw [optimalFairClassifier_def]
  exact measurable_postProcessFair_eval hh₀ hh₁ _ _

private lemma mul_div_two_mul_self_of_le {α β : ℝ} (hβ0 : 0 ≤ β) (hβα : β ≤ α) :
    α * ((α + β) / (2 * α)) = (α + β) / 2 := by
  rcases eq_or_lt_of_le (hβ0.trans hβα) with hα0 | hαpos
  · have hβ : β = 0 := le_antisymm (hβα.trans hα0.symm.le) hβ0
    subst hα0; subst hβ; ring
  · have hne : α ≠ 0 := hαpos.ne'
    field_simp [hne]

private lemma mul_one_sub_div_two_mul_self_of_le {α β : ℝ} (hβ0 : 0 ≤ β) (hβα : β ≤ α) :
    α * (1 - (α + β) / (2 * α)) = (α - β) / 2 := by
  rcases eq_or_lt_of_le (hβ0.trans hβα) with hα0 | hαpos
  · have hβ : β = 0 := le_antisymm (hβα.trans hα0.symm.le) hβ0
    subst hα0; subst hβ; ring
  · have hne : α ≠ 0 := hαpos.ne'
    field_simp [hne]; ring

private lemma one_sub_mul_sub_div_two_mul_one_sub_of_le {α β : ℝ} (hβα : β ≤ α) (hα1 : α ≤ 1) :
    (1 - β) * ((α - β) / (2 * (1 - β))) = (α - β) / 2 := by
  rcases eq_or_lt_of_le (hβα.trans hα1) with hβ1 | hβlt1
  · have hα : α = 1 := le_antisymm hα1 (hβ1.symm.le.trans hβα)
    subst hβ1; subst hα; ring
  · have hne : 1 - β ≠ 0 := sub_ne_zero.mpr hβlt1.ne'
    field_simp [hne]

/-- Subgroup $A = 0$ positive-prediction rate of Algorithm 1's classifier $h^*_{\mathrm{Fair}}$:
$$\mathbb{P}_{\mu^X_0}(h^*_{\mathrm{Fair}}(X, 0) = 1) = \frac{\alpha + \beta}{2}$$
(Appendix A, proof of Theorem 2, line 998). -/
theorem randGroupPosProb_optimalFairClassifier_false (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) :
    randGroupPosProb μ₀ (optimalFairClassifier μ₀ μ₁ h₀ h₁) false =
      (subPosProb μ₀ h₀ + subPosProb μ₁ h₁) / 2 := by
  have hα := subPosProb_mem_Icc μ₀ h₀
  have hβ := subPosProb_mem_Icc μ₁ h₁
  rw [optimalFairClassifier_def]
  rcases le_or_gt (subPosProb μ₁ h₁) (subPosProb μ₀ h₀) with hβα | hαβ
  · rw [randGroupPosProb_postProcessFair_false_of_le μ₀ h₀ h₁ hβ.1 hβα]
    exact mul_div_two_mul_self_of_le hβ.1 hβα
  · rw [randGroupPosProb_postProcessFair_false_of_lt μ₀ h₀ h₁ hh₀ hαβ hβ.2,
      one_sub_mul_sub_div_two_mul_one_sub_of_le hαβ.le hβ.2]
    ring

/-- Subgroup $A = 1$ positive-prediction rate of Algorithm 1's classifier $h^*_{\mathrm{Fair}}$:
$$\mathbb{P}_{\mu^X_1}(h^*_{\mathrm{Fair}}(X, 1) = 1) = \frac{\alpha + \beta}{2}$$
(Appendix A, proof of Theorem 2, lines 1001–1005). -/
theorem randGroupPosProb_optimalFairClassifier_true (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) (hh₁ : Measurable h₁) :
    randGroupPosProb μ₁ (optimalFairClassifier μ₀ μ₁ h₀ h₁) true =
      (subPosProb μ₀ h₀ + subPosProb μ₁ h₁) / 2 := by
  have hα := subPosProb_mem_Icc μ₀ h₀
  have hβ := subPosProb_mem_Icc μ₁ h₁
  rw [optimalFairClassifier_def]
  rcases le_or_gt (subPosProb μ₁ h₁) (subPosProb μ₀ h₀) with hβα | hαβ
  · rw [randGroupPosProb_postProcessFair_true_of_le μ₁ h₀ h₁ hh₁ hβα hα.2,
      one_sub_mul_sub_div_two_mul_one_sub_of_le hβα hα.2]
    ring
  · rw [randGroupPosProb_postProcessFair_true_of_lt μ₁ h₀ h₁ hα.1 hαβ,
      add_comm (subPosProb μ₀ h₀) (subPosProb μ₁ h₁),
      mul_div_two_mul_self_of_le hα.1 hαβ.le, add_comm]

/-- Subgroup $A = 0$ prediction-change probability of Algorithm 1's classifier
$h^*_{\mathrm{Fair}}$:
$$\mathbb{P}_{\mu^X_0}({h^*_{\mathrm{Fair}}}_0(X) \neq h_0^*(X)) = \frac{|\alpha - \beta|}{2}$$
(Appendix A, proof of Theorem 2, line 1012). -/
theorem randSubDisagreeProb_optimalFairClassifier_false (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) :
    randSubDisagreeProb μ₀ (optimalFairClassifier μ₀ μ₁ h₀ h₁) h₀ false =
      |subPosProb μ₀ h₀ - subPosProb μ₁ h₁| / 2 := by
  have hα := subPosProb_mem_Icc μ₀ h₀
  have hβ := subPosProb_mem_Icc μ₁ h₁
  rw [optimalFairClassifier_def]
  rcases le_or_gt (subPosProb μ₁ h₁) (subPosProb μ₀ h₀) with hβα | hαβ
  · rw [randSubDisagreeProb_postProcessFair_false_of_le μ₀ h₀ h₁ hβ.1 hβα,
      mul_one_sub_div_two_mul_self_of_le hβ.1 hβα, abs_of_nonneg (sub_nonneg.mpr hβα)]
  · rw [randSubDisagreeProb_postProcessFair_false_of_lt μ₀ h₀ h₁ hh₀ hαβ hβ.2,
      one_sub_mul_sub_div_two_mul_one_sub_of_le hαβ.le hβ.2,
      abs_of_neg (sub_neg.mpr hαβ)]
    ring

/-- Subgroup $A = 1$ prediction-change probability of Algorithm 1's classifier
$h^*_{\mathrm{Fair}}$:
$$\mathbb{P}_{\mu^X_1}({h^*_{\mathrm{Fair}}}_1(X) \neq h_1^*(X)) = \frac{|\alpha - \beta|}{2}$$
(Appendix A, proof of Theorem 2, line 1015). -/
theorem randSubDisagreeProb_optimalFairClassifier_true (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) (hh₁ : Measurable h₁) :
    randSubDisagreeProb μ₁ (optimalFairClassifier μ₀ μ₁ h₀ h₁) h₁ true =
      |subPosProb μ₀ h₀ - subPosProb μ₁ h₁| / 2 := by
  have hα := subPosProb_mem_Icc μ₀ h₀
  have hβ := subPosProb_mem_Icc μ₁ h₁
  rw [optimalFairClassifier_def]
  rcases le_or_gt (subPosProb μ₁ h₁) (subPosProb μ₀ h₀) with hβα | hαβ
  · rw [randSubDisagreeProb_postProcessFair_true_of_le μ₁ h₀ h₁ hh₁ hβα hα.2,
      one_sub_mul_sub_div_two_mul_one_sub_of_le hβα hα.2,
      abs_of_nonneg (sub_nonneg.mpr hβα)]
  · rw [randSubDisagreeProb_postProcessFair_true_of_lt μ₁ h₀ h₁ hα.1 hαβ,
      add_comm (subPosProb μ₀ h₀) (subPosProb μ₁ h₁),
      mul_one_sub_div_two_mul_self_of_le hα.1 hαβ.le,
      abs_of_neg (sub_neg.mpr hαβ)]
    ring

/-- **Theorem 2, Part 1** (`\label{algorithm1guarantees}`, lines 331–332, proof lines 997–1009):
the classifier $h^*_{\mathrm{Fair}}$ constructed by Algorithm 1 satisfies perfect statistical
parity, $\Delta_{SP}(h^*_{\mathrm{Fair}}) = 0$. -/
theorem randStatParityGap_optimalFairClassifier (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁) :
    randStatParityGap μ₀ μ₁ (optimalFairClassifier μ₀ μ₁ h₀ h₁) = 0 := by
  rw [randStatParityGap_def, randGroupPosProb_optimalFairClassifier_false μ₀ μ₁ h₀ h₁ hh₀,
    randGroupPosProb_optimalFairClassifier_true μ₀ μ₁ h₀ h₁ hh₁, sub_self, abs_zero]

/-- Algorithm 1's classifier $h^*_{\mathrm{Fair}}$ satisfies $0$-statistical parity. -/
theorem isRandStatParity_optimalFairClassifier_zero (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁) :
    IsRandStatParity μ₀ μ₁ (optimalFairClassifier μ₀ μ₁ h₀ h₁) 0 := by
  rw [isRandStatParity_iff, randStatParityGap_optimalFairClassifier μ₀ μ₁ h₀ h₁ hh₀ hh₁]

/-- **Theorem 2, Part 2** (`\label{algorithm1guarantees}`, lines 332–337, proof lines 1011–1024):
the sum of subgroup prediction changes of Algorithm 1's classifier $h^*_{\mathrm{Fair}}$ equals the
subgroup positive-rate difference of $(h_0^*, h_1^*)$:
$$\mathbb{P}_{\mu^X_0}({h^*_{\mathrm{Fair}}}_0(X) \neq h_0^*(X)) +
  \mathbb{P}_{\mu^X_1}({h^*_{\mathrm{Fair}}}_1(X) \neq h_1^*(X)) =
  \bigl|\mathbb{P}_{\mu^X_0}(h_0^*(X) = 1) - \mathbb{P}_{\mu^X_1}(h_1^*(X) = 1)\bigr|.$$ -/
theorem randTotalDisagreeProb_optimalFairClassifier (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁) :
    randTotalDisagreeProb μ₀ μ₁ (optimalFairClassifier μ₀ μ₁ h₀ h₁) h₀ h₁ =
      |subPosProb μ₀ h₀ - subPosProb μ₁ h₁| := by
  rw [randTotalDisagreeProb_def,
    randSubDisagreeProb_optimalFairClassifier_false μ₀ μ₁ h₀ h₁ hh₀,
    randSubDisagreeProb_optimalFairClassifier_true μ₀ μ₁ h₀ h₁ hh₁, add_halves]

/-- **Theorem 2** (`\label{algorithm1guarantees}`, lines 331–338) over arbitrary randomness laws:
Algorithm 1's classifier $h^*_{\mathrm{Fair}}$ satisfies $\Delta_{SP}(h^*_{\mathrm{Fair}}) = 0$,
attains total prediction change $|\alpha - \beta|$, and minimizes total prediction change among
all randomized classifiers $\hat{h} : \Omega \to \mathcal{X} \times \mathrm{Bool} \to
\mathrm{Bool}$ over any probability space $(\Omega, \nu)$ satisfying $0$-statistical parity. -/
theorem algorithm1_guarantees_of_measure
    (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁) :
    randStatParityGap μ₀ μ₁ (optimalFairClassifier μ₀ μ₁ h₀ h₁) = 0 ∧
      randTotalDisagreeProb μ₀ μ₁ (optimalFairClassifier μ₀ μ₁ h₀ h₁) h₀ h₁ =
        |subPosProb μ₀ h₀ - subPosProb μ₁ h₁| ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
        (h : Ω → X × Bool → Bool), IsRandStatParityOf ν μ₀ μ₁ h 0 →
          randTotalDisagreeProb μ₀ μ₁ (optimalFairClassifier μ₀ μ₁ h₀ h₁) h₀ h₁ ≤
            randTotalDisagreeProbOf ν μ₀ μ₁ h h₀ h₁ := by
  refine ⟨randStatParityGap_optimalFairClassifier μ₀ μ₁ h₀ h₁ hh₀ hh₁,
    randTotalDisagreeProb_optimalFairClassifier μ₀ μ₁ h₀ h₁ hh₀ hh₁,
    fun ν _ h hSP ↦ ?_⟩
  rw [randTotalDisagreeProb_optimalFairClassifier μ₀ μ₁ h₀ h₁ hh₀ hh₁]
  simpa using proposition1_of_measure ν h₀ h₁ h hSP

/-- **Theorem 2** (`\label{algorithm1guarantees}`, lines 331–338): complete statement of the
guarantees of Algorithm 1 on uniform-seed randomized classifiers. -/
theorem algorithm1_guarantees (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁) :
    randStatParityGap μ₀ μ₁ (optimalFairClassifier μ₀ μ₁ h₀ h₁) = 0 ∧
      randTotalDisagreeProb μ₀ μ₁ (optimalFairClassifier μ₀ μ₁ h₀ h₁) h₀ h₁ =
        |subPosProb μ₀ h₀ - subPosProb μ₁ h₁| ∧
      ∀ h : ℝ → X × Bool → Bool, IsRandStatParity μ₀ μ₁ h 0 →
        randTotalDisagreeProb μ₀ μ₁ (optimalFairClassifier μ₀ μ₁ h₀ h₁) h₀ h₁ ≤
          randTotalDisagreeProb μ₀ μ₁ h h₀ h₁ := by
  have hgen := algorithm1_guarantees_of_measure μ₀ μ₁ h₀ h₁ hh₀ hh₁
  refine ⟨hgen.1, hgen.2.1, fun h hSP ↦ ?_⟩
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  rw [isRandStatParity_iff, randStatParityGap_eq_of, ← isRandStatParityOf_iff] at hSP
  rw [randTotalDisagreeProb_eq_of (h := h)]
  exact hgen.2.2 (TauCeti.Probability.uniformMeasure 0 1) h hSP

/-- **Theorem 2** under the $\alpha \ge \beta$ ordering
hypothesis of Algorithm 1, Line 1 (`subPosProb μ₁ h₁ ≤ subPosProb μ₀ h₀`): in this regime the
$a = 0$ branch only requires measurability of $h_1^*$ (`hh₁ : Measurable h₁`). -/
theorem algorithm1_guarantees_of_ge (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) (hh₁ : Measurable h₁) (hβα : subPosProb μ₁ h₁ ≤ subPosProb μ₀ h₀) :
    randStatParityGap μ₀ μ₁ (optimalFairClassifier μ₀ μ₁ h₀ h₁) = 0 ∧
      randTotalDisagreeProb μ₀ μ₁ (optimalFairClassifier μ₀ μ₁ h₀ h₁) h₀ h₁ =
        |subPosProb μ₀ h₀ - subPosProb μ₁ h₁| := by
  have hα := subPosProb_mem_Icc μ₀ h₀
  have hβ := subPosProb_mem_Icc μ₁ h₁
  have hpos₀ : randGroupPosProb μ₀ (optimalFairClassifier μ₀ μ₁ h₀ h₁) false =
      (subPosProb μ₀ h₀ + subPosProb μ₁ h₁) / 2 := by
    rw [optimalFairClassifier_def, randGroupPosProb_postProcessFair_false_of_le μ₀ h₀ h₁ hβ.1 hβα]
    exact mul_div_two_mul_self_of_le hβ.1 hβα
  have hdis₀ : randSubDisagreeProb μ₀ (optimalFairClassifier μ₀ μ₁ h₀ h₁) h₀ false =
      |subPosProb μ₀ h₀ - subPosProb μ₁ h₁| / 2 := by
    rw [optimalFairClassifier_def,
      randSubDisagreeProb_postProcessFair_false_of_le μ₀ h₀ h₁ hβ.1 hβα,
      mul_one_sub_div_two_mul_self_of_le hβ.1 hβα, abs_of_nonneg (sub_nonneg.mpr hβα)]
  refine ⟨?_, ?_⟩
  · rw [randStatParityGap_def, hpos₀,
      randGroupPosProb_optimalFairClassifier_true μ₀ μ₁ h₀ h₁ hh₁, sub_self, abs_zero]
  · rw [randTotalDisagreeProb_def, hdis₀,
      randSubDisagreeProb_optimalFairClassifier_true μ₀ μ₁ h₀ h₁ hh₁, add_halves]

/-- **Theorem 2** specialized directly to the conditional feature
marginals $\mu^X_0 = \mathrm{condFeatureMarginal}\,\mu\,\mathrm{false}$ and
$\mu^X_1 = \mathrm{condFeatureMarginal}\,\mu\,\mathrm{true}$ of a joint probability distribution
$\mu$ with non-null demographic subgroups. -/
theorem algorithm1_guarantees_joint (μ : Measure (X × Bool × Bool)) [IsProbabilityMeasure μ]
    (hA₀ : μ (subgroupEvent (X := X) false) ≠ 0)
    (hA₁ : μ (subgroupEvent (X := X) true) ≠ 0)
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁) :
    randStatParityGap (condFeatureMarginal μ false) (condFeatureMarginal μ true)
        (optimalFairClassifier (condFeatureMarginal μ false) (condFeatureMarginal μ true) h₀ h₁) =
        0 ∧
      randTotalDisagreeProb (condFeatureMarginal μ false) (condFeatureMarginal μ true)
        (optimalFairClassifier (condFeatureMarginal μ false) (condFeatureMarginal μ true) h₀ h₁)
        h₀ h₁ =
        |subPosProb (condFeatureMarginal μ false) h₀ -
          subPosProb (condFeatureMarginal μ true) h₁| := by
  have _ := isProbabilityMeasure_condFeatureMarginal μ hA₀
  have _ := isProbabilityMeasure_condFeatureMarginal μ hA₁
  have h := algorithm1_guarantees (condFeatureMarginal μ false) (condFeatureMarginal μ true)
    h₀ h₁ hh₀ hh₁
  exact ⟨h.1, h.2.1⟩

end Algorithm1Guarantees

/-! ### Exact characterization and properties of $\mathrm{err}^*$ (Equation (1)) -/

section ErrStarProperties

variable {X : Type*} [MeasurableSpace X]

/-- The constant-$0$ (`false`) classifier always has statistical parity gap $0$. -/
@[simp]
lemma randStatParityGap_const_false (μ₀ μ₁ : Measure X) :
    randStatParityGap μ₀ μ₁ (fun _ _ ↦ false) = 0 := by
  simp [randStatParityGap_def, randGroupPosProb_def]

/-- For every $\gamma \ge 0$, the constraint set $\{h \mid \Delta_{SP}(h) \le \gamma\}$ of
$\gamma$-fair randomized classifiers is nonempty (witnessed by the constant-$0$ classifier). -/
lemma nonempty_isRandStatParity (μ₀ μ₁ : Measure X) {γ : ℝ} (hγ : 0 ≤ γ) :
    {h : ℝ → X × Bool → Bool | IsRandStatParity μ₀ μ₁ h γ}.Nonempty :=
  ⟨fun _ _ ↦ false, by simp [isRandStatParity_iff, hγ]⟩

/-- The total prediction-change metric `randTotalDisagreeProb` is always nonnegative. -/
lemma randTotalDisagreeProb_nonneg (μ₀ μ₁ : Measure X) (h : ℝ → X × Bool → Bool)
    (h₀ h₁ : X → Bool) :
    0 ≤ randTotalDisagreeProb μ₀ μ₁ h h₀ h₁ := by
  rw [randTotalDisagreeProb_def, randSubDisagreeProb_def, randSubDisagreeProb_def]
  exact add_nonneg measureReal_nonneg measureReal_nonneg

/-- The set of achievable total prediction-change values under $\gamma$-statistical parity is
bounded below by $0$. -/
lemma bddBelow_image_isRandStatParity (μ₀ μ₁ : Measure X) (h₀ h₁ : X → Bool) (γ : ℝ) :
    BddBelow ((fun h : ℝ → X × Bool → Bool ↦ randTotalDisagreeProb μ₀ μ₁ h h₀ h₁) ''
      {h | IsRandStatParity μ₀ μ₁ h γ}) := by
  refine ⟨0, ?_⟩
  rintro y ⟨h, _, hy⟩
  rw [← hy]
  exact randTotalDisagreeProb_nonneg μ₀ μ₁ h h₀ h₁

/-- The minimum prediction-change benchmark $\mathrm{err}^*(h_0^*, h_1^*, \gamma)$ is always
nonnegative. -/
lemma errStar_nonneg (μ₀ μ₁ : Measure X) (h₀ h₁ : X → Bool) (γ : ℝ) :
    0 ≤ errStar μ₀ μ₁ h₀ h₁ γ := by
  rw [errStar_def]
  refine Real.sInf_nonneg ?_
  rintro y ⟨h, _, hy⟩
  rw [← hy]
  exact randTotalDisagreeProb_nonneg μ₀ μ₁ h h₀ h₁

/-- Every $\gamma$-fair classifier $\hat{h}$ has total prediction change at least
$\mathrm{err}^*(h_0^*, h_1^*, \gamma)$. -/
theorem errStar_le_of_isRandStatParity (μ₀ μ₁ : Measure X) (h₀ h₁ : X → Bool)
    {h : ℝ → X × Bool → Bool} {γ : ℝ} (hSP : IsRandStatParity μ₀ μ₁ h γ) :
    errStar μ₀ μ₁ h₀ h₁ γ ≤ randTotalDisagreeProb μ₀ μ₁ h h₀ h₁ := by
  rw [errStar_def]
  exact csInf_le (bddBelow_image_isRandStatParity μ₀ μ₁ h₀ h₁ γ) ⟨h, hSP, rfl⟩

/-- **Lower bound on $\mathrm{err}^*$** (Appendix A, proof of Theorem 3, line 1160): for any
$\gamma \ge 0$ and finite subgroup measures $\mu_0, \mu_1$,
$$\mathrm{err}^*(h_0^*, h_1^*, \gamma) \ge
  \bigl|\mathbb{P}_{\mu^X_0}(h_0^*(X) = 1) - \mathbb{P}_{\mu^X_1}(h_1^*(X) = 1)\bigr| - \gamma.$$ -/
theorem sub_le_errStar (μ₀ μ₁ : Measure X) [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    (h₀ h₁ : X → Bool) {γ : ℝ} (hγ : 0 ≤ γ) :
    |subPosProb μ₀ h₀ - subPosProb μ₁ h₁| - γ ≤ errStar μ₀ μ₁ h₀ h₁ γ := by
  rw [errStar_def]
  refine le_csInf ((nonempty_isRandStatParity μ₀ μ₁ hγ).image _) ?_
  rintro y ⟨h, hSP, hy⟩
  rw [← hy]
  exact proposition1 h₀ h₁ h hSP

/-- Combined nonnegativity and Proposition 1 lower bound on $\mathrm{err}^*$: for every
$\gamma \ge 0$, $\max(0, |\alpha - \beta| - \gamma) \le \mathrm{err}^*(h_0^*, h_1^*, \gamma)$. -/
theorem max_zero_sub_le_errStar (μ₀ μ₁ : Measure X) [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    (h₀ h₁ : X → Bool) {γ : ℝ} (hγ : 0 ≤ γ) :
    max 0 (|subPosProb μ₀ h₀ - subPosProb μ₁ h₁| - γ) ≤ errStar μ₀ μ₁ h₀ h₁ γ :=
  max_le (errStar_nonneg μ₀ μ₁ h₀ h₁ γ) (sub_le_errStar μ₀ μ₁ h₀ h₁ hγ)

private lemma exists_gammaFair_of_ge {μ₀ μ₁ : Measure X}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {h₀ h₁ : X → Bool} (hh₀ : Measurable h₀) (hh₁ : Measurable h₁) {γ : ℝ} (hγ : 0 ≤ γ)
    (hlt : γ < subPosProb μ₀ h₀ - subPosProb μ₁ h₁) :
    ∃ h : ℝ → X × Bool → Bool,
      Measurable (fun q : (X × Bool) × ℝ ↦ h q.2 q.1) ∧
        IsRandStatParity μ₀ μ₁ h γ ∧
        randTotalDisagreeProb μ₀ μ₁ h h₀ h₁ = subPosProb μ₀ h₀ - subPosProb μ₁ h₁ - γ := by
  let α := subPosProb μ₀ h₀
  let β := subPosProb μ₁ h₁
  have hα := subPosProb_mem_Icc μ₀ h₀
  have hβ := subPosProb_mem_Icc μ₁ h₁
  have hαpos : 0 < α := by linarith [hβ.1]
  have hβlt1 : β < 1 := by linarith [hα.2]
  let p₀ := (α + β + γ) / (2 * α)
  let p₁ := (α - β - γ) / (2 * (1 - β))
  have hp₀ : p₀ ∈ Set.Icc 0 1 := by
    refine ⟨div_nonneg (by linarith [hα.1, hβ.1]) (by linarith), ?_⟩
    rw [div_le_one (by linarith)]
    linarith
  have hp₁ : p₁ ∈ Set.Icc 0 1 := by
    refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
    rw [div_le_one (by linarith)]
    linarith [hα.2]
  let h := gammaFairOfGe h₀ h₁ p₀ p₁
  have hm : Measurable (fun q : (X × Bool) × ℝ ↦ h q.2 q.1) :=
    measurable_gammaFairOfGe hh₀ hh₁ p₀ p₁
  have hpos₀ : randGroupPosProb μ₀ h false = (α + β + γ) / 2 := by
    rw [randGroupPosProb_gammaFairOfGe_false μ₀ h₀ h₁ hp₀]
    change α * ((α + β + γ) / (2 * α)) = (α + β + γ) / 2
    field_simp [hαpos.ne']
  have hpos₁ : randGroupPosProb μ₁ h true = (α + β - γ) / 2 := by
    rw [randGroupPosProb_gammaFairOfGe_true μ₁ h₀ h₁ hh₁ hp₁]
    change β + (1 - β) * ((α - β - γ) / (2 * (1 - β))) = (α + β - γ) / 2
    have hne : 1 - β ≠ 0 := sub_ne_zero.mpr hβlt1.ne'
    field_simp [hne]; ring
  have hdis₀ : randSubDisagreeProb μ₀ h h₀ false = (α - β - γ) / 2 := by
    rw [randSubDisagreeProb_gammaFairOfGe_false μ₀ h₀ h₁ hp₀]
    change α * (1 - (α + β + γ) / (2 * α)) = (α - β - γ) / 2
    field_simp [hαpos.ne']; ring
  have hdis₁ : randSubDisagreeProb μ₁ h h₁ true = (α - β - γ) / 2 := by
    rw [randSubDisagreeProb_gammaFairOfGe_true μ₁ h₀ h₁ hh₁ hp₁]
    change (1 - β) * ((α - β - γ) / (2 * (1 - β))) = (α - β - γ) / 2
    have hne : 1 - β ≠ 0 := sub_ne_zero.mpr hβlt1.ne'
    field_simp [hne]
  refine ⟨h, hm, ?_, ?_⟩
  · rw [isRandStatParity_iff, randStatParityGap_def, hpos₀, hpos₁]
    have hdiff : (α + β + γ) / 2 - (α + β - γ) / 2 = γ := by ring
    rw [hdiff, abs_of_nonneg hγ]
  · rw [randTotalDisagreeProb_def, hdis₀, hdis₁, add_halves]

/-- Explicit jointly measurable randomized classifier attaining $\max(0, |\alpha - \beta| - \gamma)$
under the $\gamma$-statistical parity constraint for every $\gamma \ge 0$. -/
theorem exists_measurable_isRandStatParity_eq_max_zero_sub (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ h : ℝ → X × Bool → Bool,
      Measurable (fun q : (X × Bool) × ℝ ↦ h q.2 q.1) ∧
        IsRandStatParity μ₀ μ₁ h γ ∧
        randTotalDisagreeProb μ₀ μ₁ h h₀ h₁ =
          max 0 (|subPosProb μ₀ h₀ - subPosProb μ₁ h₁| - γ) := by
  let α := subPosProb μ₀ h₀
  let β := subPosProb μ₁ h₁
  by_cases hle : |α - β| ≤ γ
  · have hmax : max 0 (|α - β| - γ) = 0 := max_eq_left (sub_nonpos.mpr hle)
    refine ⟨ofDetClassifier (combineDecoupled h₀ h₁), ?_, ?_, ?_⟩
    · have hm : Measurable (fun q : (X × Bool) × ℝ ↦
          if q.1.2 then h₁ q.1.1 else h₀ q.1.1) :=
        Measurable.ite
          ((measurable_snd.comp measurable_fst) (MeasurableSet.singleton true))
          (hh₁.comp (measurable_fst.comp measurable_fst))
          (hh₀.comp (measurable_fst.comp measurable_fst))
      simpa only [ofDetClassifier_apply, combineDecoupled_def] using hm
    · rw [isRandStatParity_iff, randStatParityGap_ofDetClassifier, statParityGap_def,
        groupPosProb_combineDecoupled_false, groupPosProb_combineDecoupled_true]
      exact hle
    · rw [hmax, randTotalDisagreeProb_ofDetClassifier, totalDisagreeProb_def,
        restrictGroup_combineDecoupled_false, restrictGroup_combineDecoupled_true]
      simp [subDisagreeProb_def]
  · have hlt : γ < |α - β| := not_le.mp hle
    have hmax : max 0 (|α - β| - γ) = |α - β| - γ := max_eq_right (sub_nonneg.mpr hlt.le)
    rw [hmax]
    rcases le_or_gt β α with hβα | hαβ
    · have hlt' : γ < α - β := by rwa [abs_of_nonneg (sub_nonneg.mpr hβα)] at hlt
      obtain ⟨h, hm, hSP, hDis⟩ := exists_gammaFair_of_ge hh₀ hh₁ hγ hlt'
      rw [abs_of_nonneg (sub_nonneg.mpr hβα)]
      exact ⟨h, hm, hSP, hDis⟩
    · have hlt' : γ < β - α := by rwa [abs_of_neg (sub_neg.mpr hαβ), neg_sub] at hlt
      obtain ⟨h', hm', hSP', hDis'⟩ :=
        exists_gammaFair_of_ge (μ₀ := μ₁) (μ₁ := μ₀) hh₁ hh₀ hγ hlt'
      let h : ℝ → X × Bool → Bool := fun s xa ↦ h' s (xa.1, !xa.2)
      have hm : Measurable (fun q : (X × Bool) × ℝ ↦ h q.2 q.1) := by
        have hperm : Measurable (fun q : (X × Bool) × ℝ ↦ ((q.1.1, !q.1.2), q.2)) :=
          ((measurable_fst.comp measurable_fst).prodMk
            (measurable_from_top.comp (measurable_snd.comp measurable_fst))).prodMk
              measurable_snd
        exact hm'.comp hperm
      have hpos₀ : randGroupPosProb μ₀ h false = randGroupPosProb μ₀ h' true := by
        rw [randGroupPosProb_def, randGroupPosProb_def]; rfl
      have hpos₁ : randGroupPosProb μ₁ h true = randGroupPosProb μ₁ h' false := by
        rw [randGroupPosProb_def, randGroupPosProb_def]; rfl
      have hdis₀ : randSubDisagreeProb μ₀ h h₀ false = randSubDisagreeProb μ₀ h' h₀ true := by
        rw [randSubDisagreeProb_def, randSubDisagreeProb_def]; rfl
      have hdis₁ : randSubDisagreeProb μ₁ h h₁ true = randSubDisagreeProb μ₁ h' h₁ false := by
        rw [randSubDisagreeProb_def, randSubDisagreeProb_def]; rfl
      refine ⟨h, hm, ?_, ?_⟩
      · rw [isRandStatParity_iff, randStatParityGap_def, hpos₀, hpos₁, abs_sub_comm]
        rw [isRandStatParity_iff, randStatParityGap_def] at hSP'
        exact hSP'
      · rw [randTotalDisagreeProb_def, hdis₀, hdis₁, add_comm]
        rw [randTotalDisagreeProb_def] at hDis'
        rw [abs_of_neg (sub_neg.mpr hαβ), neg_sub]
        exact hDis'

/-- Explicit randomized classifier attaining the optimal benchmark $\max(0, |\alpha - \beta| -
\gamma)$ under the $\gamma$-statistical parity constraint for every $\gamma \ge 0$. -/
theorem exists_isRandStatParity_eq_max_zero_sub (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ h : ℝ → X × Bool → Bool,
      IsRandStatParity μ₀ μ₁ h γ ∧
        randTotalDisagreeProb μ₀ μ₁ h h₀ h₁ =
          max 0 (|subPosProb μ₀ h₀ - subPosProb μ₁ h₁| - γ) := by
  obtain ⟨h, _, hSP, hDis⟩ :=
    exists_measurable_isRandStatParity_eq_max_zero_sub μ₀ μ₁ h₀ h₁ hh₀ hh₁ hγ
  exact ⟨h, hSP, hDis⟩

/-- **Exact closed-form evaluation of $\mathrm{err}^*$** (Equation (1) `\label{Def:err}`): for
probability measures $\mu_0, \mu_1$, measurable classifiers $h_0, h_1$, and tolerance $\gamma \ge
0$,
$$\mathrm{err}^*(h_0, h_1, \gamma) = \max\bigl(0, |\mathbb{P}_{\mu^X_0}(h_0(X) = 1) -
  \mathbb{P}_{\mu^X_1}(h_1(X) = 1)| - \gamma\bigr).$$ -/
theorem errStar_eq_max_zero_sub (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    errStar μ₀ μ₁ h₀ h₁ γ = max 0 (|subPosProb μ₀ h₀ - subPosProb μ₁ h₁| - γ) := by
  refine le_antisymm ?_ (max_zero_sub_le_errStar μ₀ μ₁ h₀ h₁ hγ)
  obtain ⟨h, hSP, hDis⟩ := exists_isRandStatParity_eq_max_zero_sub μ₀ μ₁ h₀ h₁ hh₀ hh₁ hγ
  exact (errStar_le_of_isRandStatParity μ₀ μ₁ h₀ h₁ hSP).trans_eq hDis

/-- The infimum defining $\mathrm{err}^*(h_0, h_1, \gamma)$ in Equation (1) is
attained as a minimum by a jointly measurable randomized classifier whenever $\gamma \ge 0$. -/
theorem exists_measurable_isRandStatParity_eq_errStar (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ h : ℝ → X × Bool → Bool,
      Measurable (fun q : (X × Bool) × ℝ ↦ h q.2 q.1) ∧
        IsRandStatParity μ₀ μ₁ h γ ∧
        randTotalDisagreeProb μ₀ μ₁ h h₀ h₁ = errStar μ₀ μ₁ h₀ h₁ γ := by
  obtain ⟨h, hm, hSP, hDis⟩ :=
    exists_measurable_isRandStatParity_eq_max_zero_sub μ₀ μ₁ h₀ h₁ hh₀ hh₁ hγ
  exact ⟨h, hm, hSP, hDis.trans (errStar_eq_max_zero_sub μ₀ μ₁ h₀ h₁ hh₀ hh₁ hγ).symm⟩

/-- The infimum defining $\mathrm{err}^*(h_0, h_1, \gamma)$ in Equation (1) is
attained as a minimum whenever $\gamma \ge 0$. -/
theorem exists_isRandStatParity_eq_errStar (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ h : ℝ → X × Bool → Bool,
      IsRandStatParity μ₀ μ₁ h γ ∧ randTotalDisagreeProb μ₀ μ₁ h h₀ h₁ = errStar μ₀ μ₁ h₀ h₁ γ := by
  obtain ⟨h, _, hSP, hDis⟩ :=
    exists_measurable_isRandStatParity_eq_errStar μ₀ μ₁ h₀ h₁ hh₀ hh₁ hγ
  exact ⟨h, hSP, hDis⟩

/-- Restricting the infimum in Equation (1) to jointly measurable
$(X \times \mathrm{Bool}) \times \mathbb{R} \to \mathrm{Bool}$ classifiers leaves
$\mathrm{err}^*(h_0, h_1, \gamma)$ unchanged. -/
theorem errStar_eq_sInf_measurable (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    sInf ((fun h : ℝ → X × Bool → Bool ↦ randTotalDisagreeProb μ₀ μ₁ h h₀ h₁) ''
        {h | Measurable (fun q : (X × Bool) × ℝ ↦ h q.2 q.1) ∧
          IsRandStatParity μ₀ μ₁ h γ}) =
      errStar μ₀ μ₁ h₀ h₁ γ := by
  obtain ⟨hStar, hmStar, hSPStar, hDisStar⟩ :=
    exists_measurable_isRandStatParity_eq_errStar μ₀ μ₁ h₀ h₁ hh₀ hh₁ hγ
  refine le_antisymm ?_ ?_
  · have hbdd : BddBelow ((fun h : ℝ → X × Bool → Bool ↦
        randTotalDisagreeProb μ₀ μ₁ h h₀ h₁) ''
        {h | Measurable (fun q : (X × Bool) × ℝ ↦ h q.2 q.1) ∧
          IsRandStatParity μ₀ μ₁ h γ}) := by
      refine ⟨0, ?_⟩
      rintro y ⟨h, _, rfl⟩
      exact randTotalDisagreeProb_nonneg μ₀ μ₁ h h₀ h₁
    exact (csInf_le hbdd ⟨hStar, ⟨hmStar, hSPStar⟩, rfl⟩).trans_eq hDisStar
  · rw [errStar_def]
    refine csInf_le_csInf (bddBelow_image_isRandStatParity μ₀ μ₁ h₀ h₁ γ)
      ⟨_, ⟨hStar, ⟨hmStar, hSPStar⟩, rfl⟩⟩ (Set.image_mono fun _ h ↦ h.2)

/-- Universality of $\mathrm{err}^*$: every $\gamma$-fair randomized classifier over an arbitrary
probability space $(\Omega, \nu)$ has total prediction change at least
$\mathrm{err}^*(h_0, h_1, \gamma)$. -/
theorem errStar_le_of_isRandStatParityOf {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁)
    {h : Ω → X × Bool → Bool} {γ : ℝ} (hSP : IsRandStatParityOf ν μ₀ μ₁ h γ) :
    errStar μ₀ μ₁ h₀ h₁ γ ≤ randTotalDisagreeProbOf ν μ₀ μ₁ h h₀ h₁ := by
  have hγ : 0 ≤ γ :=
    (randStatParityGapOf_nonneg ν μ₀ μ₁ h).trans ((isRandStatParityOf_iff ν μ₀ μ₁ h γ).mp hSP)
  have hdis_nn : 0 ≤ randTotalDisagreeProbOf ν μ₀ μ₁ h h₀ h₁ := by
    rw [randTotalDisagreeProbOf_def, randSubDisagreeProbOf_def, randSubDisagreeProbOf_def]
    exact add_nonneg measureReal_nonneg measureReal_nonneg
  rw [errStar_eq_max_zero_sub μ₀ μ₁ h₀ h₁ hh₀ hh₁ hγ]
  exact max_le hdis_nn (proposition1_of_measure ν h₀ h₁ h hSP)

/-- At $\gamma = 0$, the minimum prediction-change benchmark $\mathrm{err}^*(h_0^*, h_1^*, 0)$
is attained by Algorithm 1's classifier $h^*_{\mathrm{Fair}}$ and equals
$|\mathbb{P}_{\mu^X_0}(h_0^*(X) = 1) - \mathbb{P}_{\mu^X_1}(h_1^*(X) = 1)|$. -/
theorem errStar_zero_eq (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (h₀ h₁ : X → Bool) (hh₀ : Measurable h₀) (hh₁ : Measurable h₁) :
    errStar μ₀ μ₁ h₀ h₁ 0 = |subPosProb μ₀ h₀ - subPosProb μ₁ h₁| := by
  rw [errStar_eq_max_zero_sub μ₀ μ₁ h₀ h₁ hh₀ hh₁ le_rfl, sub_zero]
  exact max_eq_right (abs_nonneg _)

end ErrStarProperties

end Papers.arxiv_2402_15603
