module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megha Pandey, Mrinal Kanti Roychowdhury,
   "Constrained quantization for the Cantor distribution with a family of constraints",
   arXiv:2401.01958, https://arxiv.org/abs/2401.01958. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Megha Pandey, Mrinal Kanti Roychowdhury,
"Constrained quantization for the Cantor distribution with a family of constraints",
arXiv:2401.01958, https://arxiv.org/abs/2401.01958. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2401_01958/README.md.
-/

public import Papers.arxiv_2401_01958.DyadicConvexity

/-!
# Optimal Sets and Constrained Quantization Errors for the Cantor Distribution

Characterization of the unconstrained Graf--Luschgy optimal sets $U_n(\alpha_n(I))$ and the
constrained optimal sets $\alpha_n(I)$ of $n$-points, together with the exact $n$th constrained
quantization errors $V_n(P)$ for all positive integers $n \ge 1$ and the closed-form dyadic-power
error $V_{2^k}(P) = \frac{1}{16}(2^{3-2k} + 2^{3-k} + 9^{-k} + 3)$.

## Main declarations

- `unconstrainedQuantizationError_eq_cantorDyadicFormula`,
  `isUnconstrainedOptimalSet_cantorUnconstrainedCodebook`
- `isConstrainedOptimalSet_cantorConstrainedCodebook`,
  `constrainedQuantizationError_eq_add_cantorOffsetTerm`,
  `constrainedQuantizationError_eq_cantorDyadicFormula_add`,
  `isConstrainedOptimalSet_two_pow`, `constrainedQuantizationError_two_pow`

## Source correspondence

- Section 3 (`arXiv:2401.01958`): Proposition 3.2, Theorem 3.4, and Proposition 3.5.
-/

@[expose] public section

namespace Papers.arxiv_2401_01958

open Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology

/-! ### Unconstrained and Constrained Optimal Sets for All $n \ge 1$ -/

section UnconstrainedAndConstrainedOptimalSets

private lemma realDistortion_singleton_ge_variance (b : ℝ) :
    cantorVariance ≤ realDistortion cantorProbMeasure {b} := by
  rw [realDistortion_singleton, integral_sub_sq_cantorProbMeasure]
  linarith [sq_nonneg (b - 1 / 2)]

private lemma inf'_const_mul_nonneg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (c : ℝ)
    (hc : 0 ≤ c) (g : ι → ℝ) : s.inf' hs (fun b ↦ c * g b) = c * s.inf' hs g := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t _ ht ih =>
    rw [Finset.inf'_cons ht, Finset.inf'_cons ht, ih, mul_min_of_nonneg _ _ hc]

private lemma realDistortion_image_one_sub (β : Finset ℝ) (hβ : β.Nonempty) :
    realDistortion cantorProbMeasure (β.image (fun a ↦ 1 - a)) =
      realDistortion cantorProbMeasure β := by
  rw [realDistortion_of_nonempty _ (hβ.image _), realDistortion_of_nonempty _ hβ]
  conv_rhs => rw [← cantorProbMeasure_map_one_sub]
  rw [integral_map (by fun_prop)
    (by
      rw [cantorProbMeasure_map_one_sub]
      exact (integrable_finset_inf'_sq β hβ).aestronglyMeasurable)]
  congr 1; funext x
  rw [Finset.inf'_image]
  congr 1; funext a; simp only [Function.comp_apply]; ring

private lemma continuous_finset_inf'_sq (γ : Finset ℝ) (hγ : γ.Nonempty) :
    Continuous (fun y : ℝ ↦ γ.inf' hγ fun d ↦ (y - d) ^ 2) := by
  induction hγ using Finset.Nonempty.cons_induction with
  | singleton a =>
    have heq : (fun y : ℝ ↦ ({a} : Finset ℝ).inf' (Finset.singleton_nonempty a)
        fun d ↦ (y - d) ^ 2) = fun y ↦ (y - a) ^ 2 := funext fun _ ↦ Finset.inf'_singleton _
    rw [heq]; fun_prop
  | cons a s ha hs ih =>
    have heq : (fun y : ℝ ↦ (Finset.cons a s ha).inf' (Finset.cons_nonempty ha)
        fun d ↦ (y - d) ^ 2) = fun y ↦ min ((y - a) ^ 2) (s.inf' hs fun d ↦ (y - d) ^ 2) :=
      funext fun _ ↦ Finset.inf'_cons hs _
    rw [heq]; exact ((continuous_id.sub continuous_const).pow 2).min ih

private lemma realDistortion_level1_split_bounds {γ : Finset ℝ} (hγ : γ.Nonempty)
    {c₁ c₂ : ℝ} (_hc₁ : 0 ≤ c₁) (_hc₂ : 0 ≤ c₂)
    (h1 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 3), ∀ d ∈ γ, c₁ ≤ (x - d) ^ 2)
    (h2 : ∀ x ∈ Set.Icc (2 / 3 : ℝ) 1, ∀ d ∈ γ, c₂ ≤ (x - d) ^ 2) :
    (1 / 2 : ℝ) * c₁ + (1 / 2 : ℝ) * c₂ ≤ realDistortion cantorProbMeasure γ := by
  rw [realDistortion_of_nonempty _ hγ,
    integral_cantorProbMeasure_eq_sum 1 (integrable_finset_inf'_sq γ hγ),
    cantorWordsOfLen_succ, cantorWordsOfLen_zero, Finset.sum_union (by simp), Finset.sum_map,
    Finset.sum_map, Finset.sum_singleton, Finset.sum_singleton, pow_one]
  simp only [Function.Embedding.coeFn_mk, cantorWordMap_cons_false, cantorWordMap_cons_true,
    cantorWordMap_nil, cantorSim₁_apply, cantorSim₂_apply]
  have hint₁ : c₁ ≤ ∫ x, γ.inf' hγ (fun d ↦ (x / 3 - d) ^ 2) ∂cantorProbMeasure := by
    have hconst : c₁ = ∫ _ : ℝ, c₁ ∂cantorProbMeasure := by
      rw [integral_const, probReal_univ, one_smul]
    rw [hconst]
    refine integral_mono_ae (integrable_const c₁)
      (integrable_cantorProbMeasure_of_continuous
        ((continuous_finset_inf'_sq γ hγ).comp (continuous_id.div_const 3))) ?_
    refine ae_iff.mpr <| measure_mono_null (t := cantorSetᶜ)
      (fun x hx hmem ↦ hx ?_) cantorProbMeasure_compl_cantorSet
    have hx_icc := cantorSet_subset_unitInterval hmem
    refine (Finset.le_inf'_iff hγ _).mpr fun d hd ↦ h1 (x / 3) ?_ d hd
    exact ⟨by linarith [hx_icc.1], by linarith [hx_icc.2]⟩
  have hint₂ : c₂ ≤ ∫ x, γ.inf' hγ (fun d ↦ (x / 3 + 2 / 3 - d) ^ 2) ∂cantorProbMeasure := by
    have hconst : c₂ = ∫ _ : ℝ, c₂ ∂cantorProbMeasure := by
      rw [integral_const, probReal_univ, one_smul]
    rw [hconst]
    refine integral_mono_ae (integrable_const c₂)
      (integrable_cantorProbMeasure_of_continuous
        ((continuous_finset_inf'_sq γ hγ).comp
          ((continuous_id.div_const 3).add continuous_const))) ?_
    refine ae_iff.mpr <| measure_mono_null (t := cantorSetᶜ)
      (fun x hx hmem ↦ hx ?_) cantorProbMeasure_compl_cantorSet
    have hx_icc := cantorSet_subset_unitInterval hmem
    refine (Finset.le_inf'_iff hγ _).mpr fun d hd ↦ h2 (x / 3 + 2 / 3) ?_ d hd
    exact ⟨by linarith [hx_icc.1], by linarith [hx_icc.2]⟩
  linarith

private lemma realDistortion_pair_ge_ten_of_ge_three_halves {b c₁ : ℝ} (hb_lo : 3 / 2 ≤ b)
    (hc₁ : c₁ ≤ 2 - b) :
    10 / 144 ≤ realDistortion cantorProbMeasure ({c₁, b} : Finset ℝ) := by
  have hne : ({c₁, b} : Finset ℝ).Nonempty := by simp
  rw [realDistortion_of_nonempty _ hne,
    integral_cantorProbMeasure_eq_sum 1 (integrable_finset_inf'_sq _ hne),
    cantorWordsOfLen_succ, cantorWordsOfLen_zero, Finset.sum_union (by simp), Finset.sum_map,
    Finset.sum_map, Finset.sum_singleton, Finset.sum_singleton, pow_one]
  simp only [Function.Embedding.coeFn_mk, cantorWordMap_cons_false, cantorWordMap_cons_true,
    cantorWordMap_nil, cantorSim₁_apply, cantorSim₂_apply]
  have hinf_eq : ∀ y : ℝ, ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (y - d) ^ 2) =
      min ((y - c₁) ^ 2) ((y - b) ^ 2) := by
    intro y; by_cases hcb : c₁ = b <;> simp [hcb, Finset.inf'_insert]
  have h1 : (∫ x, ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x / 3 - d) ^ 2) ∂cantorProbMeasure) =
      (2 : ℝ) * ∫ x in cantorBasicInterval [false],
        ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure := by
    rw [setIntegral_cantorBasicInterval [false] (integrable_finset_inf'_sq _ hne).integrableOn]
    simp only [cantorWordMap_cons_false, cantorWordMap_nil, cantorSim₁_apply,
      List.length_singleton]; ring
  have h2 : (∫ x, ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x / 3 + 2 / 3 - d) ^ 2)
        ∂cantorProbMeasure) =
      (2 : ℝ) * ∫ x in cantorBasicInterval [true],
        ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure := by
    rw [setIntegral_cantorBasicInterval [true] (integrable_finset_inf'_sq _ hne).integrableOn]
    simp only [cantorWordMap_cons_true, cantorWordMap_nil, cantorSim₂_apply,
      List.length_singleton]; ring
  rw [h1, h2]
  have hsimp :
      2⁻¹ * ((2 : ℝ) * ∫ x in cantorBasicInterval [false],
        ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure) +
      2⁻¹ * ((2 : ℝ) * ∫ x in cantorBasicInterval [true],
        ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure) =
      (∫ x in cantorBasicInterval [false],
        ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure) +
      (∫ x in cantorBasicInterval [true],
        ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure) := by ring
  rw [hsimp]
  have hJ₂_var : 1 / 144 ≤ ∫ x in cantorBasicInterval [true],
      ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure := by
    have hV2 : 1 / 144 = ∫ _ in cantorBasicInterval [true],
        (1 / 72 : ℝ) ∂cantorProbMeasure := by
      rw [setIntegral_const, Measure.real, cantorProbMeasure_cantorBasicInterval]
      simp; norm_num
    rw [hV2]
    refine setIntegral_mono_on (integrableOn_const (by simp))
      (integrable_finset_inf'_sq _ hne).integrableOn
      (measurableSet_cantorBasicInterval [true]) ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [hinf_eq, le_min_iff, cantorWordMap_cons_true, cantorWordMap_nil, cantorSim₂_apply]
    exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  rcases le_total (-5 / 6 : ℝ) c₁ with hc₁_ge | hc₁_le
  · have hcongr₁ : Set.EqOn
        (fun x ↦ ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2))
        (fun x ↦ (x - c₁) ^ 2) (cantorBasicInterval [false]) := by
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      rw [hinf_eq, cantorWordMap_cons_false, cantorWordMap_nil, cantorSim₁_apply, min_eq_left]
      have hdiff : 0 ≤ (b - c₁) * (b + c₁ - 2 * (t / 3)) :=
        mul_nonneg (by linarith [hb_lo, hc₁]) (by linarith [hb_lo, hc₁_ge, ht.2])
      linarith
    have hJ₁_eq : (∫ x in cantorBasicInterval [false],
          ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure) =
        1 / 144 + (1 / 2) * (1 / 6 - c₁) ^ 2 := by
      rw [setIntegral_congr_fun (measurableSet_cantorBasicInterval [false]) hcongr₁,
        setIntegral_sub_sq_cantorBasicInterval [false] c₁, cantorWordMean_eq,
        cantorWordMap_cons_false, cantorWordMap_nil, cantorSim₁_apply, cantorVariance_eq]
      simp only [List.length_singleton]; ring
    rcases le_total c₁ (1 / 6 : ℝ) with hc₁_16 | hc₁_16
    · have hJ₂_18 : 18 / 144 ≤ ∫ x in cantorBasicInterval [true],
          ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure := by
        have hV2 : (18 / 144 : ℝ) = ∫ _ in cantorBasicInterval [true],
            (1 / 4 : ℝ) ∂cantorProbMeasure := by
          rw [setIntegral_const, Measure.real, cantorProbMeasure_cantorBasicInterval]
          simp; norm_num
        rw [hV2]
        refine setIntegral_mono_on (integrableOn_const (by simp))
          (integrable_finset_inf'_sq _ hne).integrableOn
          (measurableSet_cantorBasicInterval [true]) ?_
        rintro _ ⟨t, ht, rfl⟩
        rw [hinf_eq, le_min_iff, cantorWordMap_cons_true, cantorWordMap_nil, cantorSim₂_apply]
        exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
      have hsq : 0 ≤ (1 / 6 - c₁) ^ 2 := sq_nonneg _
      linarith
    · have hJ₂_c1 : (1 / 2 : ℝ) * (2 / 3 - c₁) ^ 2 ≤ ∫ x in cantorBasicInterval [true],
          ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure := by
        have hV2 : (1 / 2 : ℝ) * (2 / 3 - c₁) ^ 2 = ∫ _ in cantorBasicInterval [true],
            (2 / 3 - c₁) ^ 2 ∂cantorProbMeasure := by
          rw [setIntegral_const, Measure.real, cantorProbMeasure_cantorBasicInterval]
          simp
        rw [hV2]
        refine setIntegral_mono_on (integrableOn_const (by simp))
          (integrable_finset_inf'_sq _ hne).integrableOn
          (measurableSet_cantorBasicInterval [true]) ?_
        rintro _ ⟨t, ht, rfl⟩
        rw [hinf_eq, le_min_iff, cantorWordMap_cons_true, cantorWordMap_nil, cantorSim₂_apply]
        exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
      have hquad : 1 / 8 ≤ (1 / 6 - c₁) ^ 2 + (2 / 3 - c₁) ^ 2 := by
        nlinarith [sq_nonneg (c₁ - 5 / 12)]
      linarith
  · have hJ₁_25 : 25 / 72 ≤ ∫ x in cantorBasicInterval [false],
        ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure := by
      have hV1 : (25 / 72 : ℝ) = ∫ _ in cantorBasicInterval [false],
          (25 / 36 : ℝ) ∂cantorProbMeasure := by
        rw [setIntegral_const, Measure.real, cantorProbMeasure_cantorBasicInterval]
        simp; norm_num
      rw [hV1]
      refine setIntegral_mono_on (integrableOn_const (by simp))
        (integrable_finset_inf'_sq _ hne).integrableOn
        (measurableSet_cantorBasicInterval [false]) ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [hinf_eq, le_min_iff, cantorWordMap_cons_false, cantorWordMap_nil, cantorSim₁_apply]
      exact ⟨by nlinarith [ht.1, hc₁_le], by nlinarith [ht.2, hb_lo]⟩
    linarith

private lemma realDistortion_ge_seven_div_144_of_ge_seven_sixths {b c₁ : ℝ}
    (hb_lo : 7 / 6 ≤ b) (_hb_hi : b ≤ 3 / 2) (hc₁ : c₁ ≤ 2 - b) :
    7 / 144 ≤ realDistortion cantorProbMeasure ({c₁, b} : Finset ℝ) := by
  have hne : ({c₁, b} : Finset ℝ).Nonempty := by simp
  rw [realDistortion_of_nonempty _ hne,
    integral_cantorProbMeasure_eq_sum 1 (integrable_finset_inf'_sq _ hne),
    cantorWordsOfLen_succ, cantorWordsOfLen_zero, Finset.sum_union (by simp), Finset.sum_map,
    Finset.sum_map, Finset.sum_singleton, Finset.sum_singleton, pow_one]
  simp only [Function.Embedding.coeFn_mk, cantorWordMap_cons_false, cantorWordMap_cons_true,
    cantorWordMap_nil, cantorSim₁_apply, cantorSim₂_apply]
  have hinf_eq : ∀ y : ℝ, ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (y - d) ^ 2) =
      min ((y - c₁) ^ 2) ((y - b) ^ 2) := by
    intro y; by_cases hcb : c₁ = b <;> simp [hcb, Finset.inf'_insert]
  have h1 : (∫ x, ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x / 3 - d) ^ 2) ∂cantorProbMeasure) =
      (2 : ℝ) * ∫ x in cantorBasicInterval [false],
        ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure := by
    rw [setIntegral_cantorBasicInterval [false] (integrable_finset_inf'_sq _ hne).integrableOn]
    simp only [cantorWordMap_cons_false, cantorWordMap_nil, cantorSim₁_apply,
      List.length_singleton]; ring
  have h2 : (∫ x, ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x / 3 + 2 / 3 - d) ^ 2)
        ∂cantorProbMeasure) =
      (2 : ℝ) * ∫ x in cantorBasicInterval [true],
        ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure := by
    rw [setIntegral_cantorBasicInterval [true] (integrable_finset_inf'_sq _ hne).integrableOn]
    simp only [cantorWordMap_cons_true, cantorWordMap_nil, cantorSim₂_apply,
      List.length_singleton]; ring
  rw [h1, h2]
  have hsimp :
      2⁻¹ * ((2 : ℝ) * ∫ x in cantorBasicInterval [false],
        ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure) +
      2⁻¹ * ((2 : ℝ) * ∫ x in cantorBasicInterval [true],
        ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure) =
      (∫ x in cantorBasicInterval [false],
        ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure) +
      (∫ x in cantorBasicInterval [true],
        ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure) := by ring
  rw [hsimp]
  have hJ₁_nonneg : 0 ≤ ∫ x in cantorBasicInterval [false],
      ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure :=
    integral_nonneg fun _ ↦ Finset.le_inf'_iff _ _ |>.mpr fun _ _ ↦ sq_nonneg _
  have hJ₂_nonneg : 0 ≤ ∫ x in cantorBasicInterval [true],
      ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure :=
    integral_nonneg fun _ ↦ Finset.le_inf'_iff _ _ |>.mpr fun _ _ ↦ sq_nonneg _
  have htrue_split : (∫ x in cantorBasicInterval [true],
        ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure) =
      (∫ x in cantorBasicInterval [true, false],
        ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure) +
      (∫ x in cantorBasicInterval [true, true],
        ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure) := by
    have h1 := setIntegral_cantorBasicInterval [true]
      (integrable_finset_inf'_sq _ hne).integrableOn
    have h2 := setIntegral_cantorBasicInterval [true, false]
      (integrable_finset_inf'_sq _ hne).integrableOn
    have h3 := setIntegral_cantorBasicInterval [true, true]
      (integrable_finset_inf'_sq _ hne).integrableOn
    have hsum := integral_cantorProbMeasure_eq_sum 1
      (integrable_cantorProbMeasure_of_continuous
        ((continuous_finset_inf'_sq _ hne).comp (continuous_cantorWordMap [true])))
    rw [cantorWordsOfLen_succ, cantorWordsOfLen_zero, Finset.sum_union (by simp),
      Finset.sum_map, Finset.sum_map, Finset.sum_singleton, Finset.sum_singleton, pow_one] at hsum
    simp only [Function.Embedding.coeFn_mk, Function.comp_apply, List.length_cons,
      List.length_nil] at h1 h2 h3 hsum
    have hcomp_f : (fun x ↦ ({c₁, b} : Finset ℝ).inf' hne
        (fun d ↦ (cantorWordMap [true] (cantorWordMap [false] x) - d) ^ 2)) =
        fun x ↦ ({c₁, b} : Finset ℝ).inf' hne
          (fun d ↦ (cantorWordMap [true, false] x - d) ^ 2) := by
      funext x; simp [cantorWordMap_cons_true, cantorWordMap_cons_false, cantorWordMap_nil]
    have hcomp_t : (fun x ↦ ({c₁, b} : Finset ℝ).inf' hne
        (fun d ↦ (cantorWordMap [true] (cantorWordMap [true] x) - d) ^ 2)) =
        fun x ↦ ({c₁, b} : Finset ℝ).inf' hne
          (fun d ↦ (cantorWordMap [true, true] x - d) ^ 2) := by
      funext x; simp [cantorWordMap_cons_true, cantorWordMap_nil]
    rw [hcomp_f, hcomp_t] at hsum
    norm_num at h1 h2 h3 hsum
    simp only [hinf_eq]
    linarith
  rcases le_total (1 / 3 : ℝ) c₁ with hc₁_ge3 | hc₁_le3
  · have hcongr₁ : Set.EqOn
        (fun x ↦ ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2))
        (fun x ↦ (x - c₁) ^ 2) (cantorBasicInterval [false]) := by
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      rw [hinf_eq, cantorWordMap_cons_false, cantorWordMap_nil, cantorSim₁_apply, min_eq_left]
      have hdiff : 0 ≤ (b - c₁) * (b + c₁ - 2 * (t / 3)) :=
        mul_nonneg (by linarith [hb_lo, hc₁]) (by linarith [hb_lo, hc₁_ge3, ht.2])
      linarith
    have hJ₁_eq : (∫ x in cantorBasicInterval [false],
          ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure) =
        1 / 144 + (1 / 2) * (1 / 6 - c₁) ^ 2 := by
      rw [setIntegral_congr_fun (measurableSet_cantorBasicInterval [false]) hcongr₁,
        setIntegral_sub_sq_cantorBasicInterval [false] c₁, cantorWordMean_eq,
        cantorWordMap_cons_false, cantorWordMap_nil, cantorSim₁_apply, cantorVariance_eq]
      simp only [List.length_singleton]; ring
    rcases le_total (1 / 2 : ℝ) c₁ with hc₁_half | hc₁_half
    · have hsq : 1 / 9 ≤ (1 / 6 - c₁) ^ 2 := by nlinarith
      linarith
    · have hJ20 : (1 / 4 : ℝ) * (2 / 3 - c₁) ^ 2 ≤ ∫ x in cantorBasicInterval [true, false],
          ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure := by
        have hV : (1 / 4 : ℝ) * (2 / 3 - c₁) ^ 2 = ∫ _ in cantorBasicInterval [true, false],
            (2 / 3 - c₁) ^ 2 ∂cantorProbMeasure := by
          rw [setIntegral_const, Measure.real, cantorProbMeasure_cantorBasicInterval]
          simp only [List.length_cons, List.length_nil, ENNReal.toReal_inv, ENNReal.toReal_pow,
            ENNReal.toReal_ofNat, smul_eq_mul]; ring
        rw [hV]
        refine setIntegral_mono_on (integrableOn_const (by simp))
          (integrable_finset_inf'_sq _ hne).integrableOn
          (measurableSet_cantorBasicInterval _) ?_
        rintro _ ⟨t, ht, rfl⟩
        rw [hinf_eq, le_min_iff]
        simp only [cantorWordMap_cons_true, cantorWordMap_cons_false, cantorWordMap_nil,
          cantorSim₂_apply, cantorSim₁_apply]
        have hb1 : (2 / 3 - c₁) ^ 2 ≤ (t / 3 / 3 + 2 / 3 - c₁) ^ 2 := by
          nlinarith only [ht.1, hc₁_half]
        have hb2 : (2 / 3 - c₁) ^ 2 ≤ (t / 3 / 3 + 2 / 3 - b) ^ 2 := by
          nlinarith only [ht.1, ht.2, hb_lo, hc₁_ge3, hc₁_half]
        exact ⟨hb1, hb2⟩
      have hJ21 : 1 / 144 ≤ ∫ x in cantorBasicInterval [true, true],
          ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure := by
        have hV : (1 / 144 : ℝ) = ∫ _ in cantorBasicInterval [true, true],
            (1 / 36 : ℝ) ∂cantorProbMeasure := by
          rw [setIntegral_const, Measure.real, cantorProbMeasure_cantorBasicInterval]
          simp; norm_num
        rw [hV]
        refine setIntegral_mono_on (integrableOn_const (by simp))
          (integrable_finset_inf'_sq _ hne).integrableOn
          (measurableSet_cantorBasicInterval _) ?_
        rintro _ ⟨t, ht, rfl⟩
        rw [hinf_eq, le_min_iff]
        simp only [cantorWordMap_cons_true, cantorWordMap_nil, cantorSim₂_apply]
        have hb1 : 1 / 36 ≤ ((t / 3 + 2 / 3) / 3 + 2 / 3 - c₁) ^ 2 := by
          nlinarith only [ht.1, hc₁_half]
        have hb2 : 1 / 36 ≤ ((t / 3 + 2 / 3) / 3 + 2 / 3 - b) ^ 2 := by
          nlinarith only [ht.1, ht.2, hb_lo]
        exact ⟨hb1, hb2⟩
      have hquad : 1 / 24 ≤
          (1 / 2 : ℝ) * (1 / 6 - c₁) ^ 2 + (1 / 4) * (2 / 3 - c₁) ^ 2 := by
        nlinarith [sq_nonneg (c₁ - 1 / 3)]
      linarith
  · rcases le_total (4 / 3 : ℝ) b with hb43 | hb43
    · have hJ₂_8 : 8 / 144 ≤ ∫ x in cantorBasicInterval [true],
          ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure := by
        have hV2 : (8 / 144 : ℝ) = ∫ _ in cantorBasicInterval [true],
            (1 / 9 : ℝ) ∂cantorProbMeasure := by
          rw [setIntegral_const, Measure.real, cantorProbMeasure_cantorBasicInterval]
          simp; norm_num
        rw [hV2]
        refine setIntegral_mono_on (integrableOn_const (by simp))
          (integrable_finset_inf'_sq _ hne).integrableOn
          (measurableSet_cantorBasicInterval [true]) ?_
        rintro _ ⟨t, ht, rfl⟩
        rw [hinf_eq, le_min_iff, cantorWordMap_cons_true, cantorWordMap_nil, cantorSim₂_apply]
        have hb1 : 1 / 9 ≤ (t / 3 + 2 / 3 - c₁) ^ 2 := by nlinarith only [ht.1, hc₁_le3]
        have hb2 : 1 / 9 ≤ (t / 3 + 2 / 3 - b) ^ 2 := by nlinarith only [ht.2, hb43]
        exact ⟨hb1, hb2⟩
      linarith
    · rcases le_total (c₁ + b) (4 / 3 : ℝ) with hcb | hcb
      · have hcongr₂ : Set.EqOn
            (fun x ↦ ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2))
            (fun x ↦ (x - b) ^ 2) (cantorBasicInterval [true]) := by
          rintro _ ⟨t, ht, rfl⟩
          dsimp only
          rw [hinf_eq, cantorWordMap_cons_true, cantorWordMap_nil, cantorSim₂_apply, min_eq_right]
          have hdiff : 0 ≤ (b - c₁) * (2 * (t / 3 + 2 / 3) - (c₁ + b)) :=
            mul_nonneg (by linarith [hb_lo, hc₁_le3]) (by linarith [ht.1, hcb])
          linarith
        have hJ₂_eq : (∫ x in cantorBasicInterval [true],
              ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure) =
            1 / 144 + (1 / 2) * (5 / 6 - b) ^ 2 := by
          rw [setIntegral_congr_fun (measurableSet_cantorBasicInterval [true]) hcongr₂,
            setIntegral_sub_sq_cantorBasicInterval [true] b, cantorWordMean_eq,
            cantorWordMap_cons_true, cantorWordMap_nil, cantorSim₂_apply, cantorVariance_eq]
          simp only [List.length_singleton]; ring
        have hsqb : 1 / 9 ≤ (5 / 6 - b) ^ 2 := by nlinarith
        linarith
      · have hJ21_eq : (∫ x in cantorBasicInterval [true, true],
              ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure) =
            1 / 2592 + (1 / 4) * (17 / 18 - b) ^ 2 := by
          have hcongr : Set.EqOn
              (fun x ↦ ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2))
              (fun x ↦ (x - b) ^ 2) (cantorBasicInterval [true, true]) := by
            rintro _ ⟨t, ht, rfl⟩
            dsimp only
            rw [hinf_eq, min_eq_right]
            simp only [cantorWordMap_cons_true, cantorWordMap_nil, cantorSim₂_apply]
            have hdiff : 0 ≤ (b - c₁) * (2 * ((t / 3 + 2 / 3) / 3 + 2 / 3) - (c₁ + b)) :=
              mul_nonneg (by linarith [hb_lo, hc₁_le3]) (by linarith [ht.1, hb43, hc₁_le3])
            linarith
          rw [setIntegral_congr_fun (measurableSet_cantorBasicInterval _) hcongr,
            setIntegral_sub_sq_cantorBasicInterval [true, true] b, cantorWordMean_eq]
          simp only [cantorWordMap_cons_true, cantorWordMap_nil, cantorSim₂_apply,
            cantorVariance_eq, List.length_cons, List.length_nil]; ring
        have hsqb2 : 16 / 324 ≤ (17 / 18 - b) ^ 2 := by nlinarith
        rcases le_total c₁ (5 / 18 : ℝ) with hc₁_518 | hc₁_518
        · have hJ20 : 49 / 1296 ≤ ∫ x in cantorBasicInterval [true, false],
              ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure := by
            have hV : (49 / 1296 : ℝ) = ∫ _ in cantorBasicInterval [true, false],
                (49 / 324 : ℝ) ∂cantorProbMeasure := by
              rw [setIntegral_const, Measure.real, cantorProbMeasure_cantorBasicInterval]
              simp; norm_num
            rw [hV]
            refine setIntegral_mono_on (integrableOn_const (by simp))
              (integrable_finset_inf'_sq _ hne).integrableOn
              (measurableSet_cantorBasicInterval _) ?_
            rintro _ ⟨t, ht, rfl⟩
            rw [hinf_eq, le_min_iff]
            simp only [cantorWordMap_cons_true, cantorWordMap_cons_false, cantorWordMap_nil,
              cantorSim₂_apply, cantorSim₁_apply]
            have hb1 : 49 / 324 ≤ (t / 3 / 3 + 2 / 3 - c₁) ^ 2 := by
              nlinarith only [ht.1, hc₁_518]
            have hb2 : 49 / 324 ≤ (t / 3 / 3 + 2 / 3 - b) ^ 2 := by
              nlinarith only [ht.2, hb_lo]
            exact ⟨hb1, hb2⟩
          linarith
        · have hJ20 : 36 / 1296 ≤ ∫ x in cantorBasicInterval [true, false],
              ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure := by
            have hV : (36 / 1296 : ℝ) = ∫ _ in cantorBasicInterval [true, false],
                (1 / 9 : ℝ) ∂cantorProbMeasure := by
              rw [setIntegral_const, Measure.real, cantorProbMeasure_cantorBasicInterval]
              simp; norm_num
            rw [hV]
            refine setIntegral_mono_on (integrableOn_const (by simp))
              (integrable_finset_inf'_sq _ hne).integrableOn
              (measurableSet_cantorBasicInterval _) ?_
            rintro _ ⟨t, ht, rfl⟩
            rw [hinf_eq, le_min_iff]
            simp only [cantorWordMap_cons_true, cantorWordMap_cons_false, cantorWordMap_nil,
              cantorSim₂_apply, cantorSim₁_apply]
            have hb1 : 1 / 9 ≤ (t / 3 / 3 + 2 / 3 - c₁) ^ 2 := by
              nlinarith only [ht.1, hc₁_le3]
            have hb2 : 1 / 9 ≤ (t / 3 / 3 + 2 / 3 - b) ^ 2 := by
              nlinarith only [ht.2, hb_lo]
            exact ⟨hb1, hb2⟩
          have hcongr₁ : Set.EqOn
              (fun x ↦ ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2))
              (fun x ↦ (x - c₁) ^ 2) (cantorBasicInterval [false]) := by
            rintro _ ⟨t, ht, rfl⟩
            dsimp only
            rw [hinf_eq, cantorWordMap_cons_false, cantorWordMap_nil, cantorSim₁_apply, min_eq_left]
            have hdiff : 0 ≤ (b - c₁) * (b + c₁ - 2 * (t / 3)) :=
              mul_nonneg (by linarith [hb_lo, hc₁_le3]) (by linarith [hb_lo, hc₁_518, ht.2])
            linarith
          have hJ₁_eq : (∫ x in cantorBasicInterval [false],
                ({c₁, b} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure) =
              1 / 144 + (1 / 2) * (1 / 6 - c₁) ^ 2 := by
            rw [setIntegral_congr_fun (measurableSet_cantorBasicInterval [false]) hcongr₁,
              setIntegral_sub_sq_cantorBasicInterval [false] c₁, cantorWordMean_eq,
              cantorWordMap_cons_false, cantorWordMap_nil, cantorSim₁_apply, cantorVariance_eq]
            simp only [List.length_singleton]; ring
          have hsqc₁ : 1 / 81 ≤ (1 / 6 - c₁) ^ 2 := by nlinarith only [hc₁_518]
          linarith

private lemma realDistortion_mirror_pair_ge_eighteen {u v : ℝ} (hu16 : u ≤ 1 / 6)
    (hv32 : 3 / 2 ≤ v) :
    18 / 144 ≤ realDistortion cantorProbMeasure ({u, v} : Finset ℝ) := by
  have hsplit := realDistortion_level1_split_bounds
    (γ := ({u, v} : Finset ℝ)) (by simp)
    (c₁ := (0 : ℝ)) (c₂ := 1 / 4) le_rfl (by norm_num)
    (fun x _ d _ ↦ sq_nonneg (x - d))
    (fun x hx d hd ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · nlinarith [hx.1]
      · nlinarith [hx.2])
  linarith

private lemma realDistortion_mirror_pair_ge_thirteen {u v : ℝ} (hu_lo : 1 / 6 ≤ u)
    (hu_hi : u ≤ 1 / 2) (hv32 : 3 / 2 ≤ v) :
    13 / 144 ≤ realDistortion cantorProbMeasure ({u, v} : Finset ℝ) := by
  have hne : ({u, v} : Finset ℝ).Nonempty := by simp
  rw [realDistortion_of_nonempty _ hne,
    integral_cantorProbMeasure_eq_sum 2 (integrable_finset_inf'_sq _ hne)]
  have hwords2 : cantorWordsOfLen 2 =
      {[false, false], [false, true], [true, false], [true, true]} := by
    rw [cantorWordsOfLen_succ, cantorWordsOfLen_succ, cantorWordsOfLen_zero]
    ext w; simp [or_left_comm]
  rw [hwords2, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  have hinf_eq : ∀ y : ℝ, ({u, v} : Finset ℝ).inf' hne (fun d ↦ (y - d) ^ 2) =
      min ((y - u) ^ 2) ((y - v) ^ 2) := by
    intro y; by_cases huv : u = v <;> simp [huv, Finset.inf'_insert]
  have hconv : ∀ ω : List Bool, ω.length = 2 →
      (((2 : ℝ) ^ 2)⁻¹ * ∫ x, ({u, v} : Finset ℝ).inf' hne
        (fun d ↦ (cantorWordMap ω x - d) ^ 2) ∂cantorProbMeasure) =
      ∫ x in cantorBasicInterval ω,
        ({u, v} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure := by
    intro ω hlen
    rw [setIntegral_cantorBasicInterval ω (integrable_finset_inf'_sq _ hne).integrableOn, hlen]
  rw [hconv [false, false] rfl, hconv [false, true] rfl,
    hconv [true, false] rfl, hconv [true, true] rfl]
  have hJ0_eq : (∫ x in cantorBasicInterval [false, false],
        ({u, v} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure) =
      1 / 2592 + (1 / 4) * (1 / 18 - u) ^ 2 := by
    have hcongr : Set.EqOn
        (fun x ↦ ({u, v} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2))
        (fun x ↦ (x - u) ^ 2) (cantorBasicInterval [false, false]) := by
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      rw [hinf_eq, min_eq_left]
      simp only [cantorWordMap_cons_false, cantorWordMap_nil, cantorSim₁_apply]
      nlinarith [ht.1, ht.2]
    rw [setIntegral_congr_fun (measurableSet_cantorBasicInterval _) hcongr,
      setIntegral_sub_sq_cantorBasicInterval [false, false] u, cantorWordMean_eq]
    simp only [cantorWordMap_cons_false, cantorWordMap_nil, cantorSim₁_apply,
      cantorVariance_eq, List.length_cons, List.length_nil]; ring
  have hJ1_eq : (∫ x in cantorBasicInterval [false, true],
        ({u, v} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure) =
      1 / 2592 + (1 / 4) * (5 / 18 - u) ^ 2 := by
    have hcongr : Set.EqOn
        (fun x ↦ ({u, v} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2))
        (fun x ↦ (x - u) ^ 2) (cantorBasicInterval [false, true]) := by
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      rw [hinf_eq, min_eq_left]
      simp only [cantorWordMap_cons_false, cantorWordMap_cons_true, cantorWordMap_nil,
        cantorSim₁_apply, cantorSim₂_apply]
      nlinarith [ht.1, ht.2]
    rw [setIntegral_congr_fun (measurableSet_cantorBasicInterval _) hcongr,
      setIntegral_sub_sq_cantorBasicInterval [false, true] u, cantorWordMean_eq]
    simp only [cantorWordMap_cons_false, cantorWordMap_cons_true, cantorWordMap_nil,
      cantorSim₁_apply, cantorSim₂_apply, cantorVariance_eq, List.length_cons, List.length_nil]
    ring
  have hJ20_eq : (∫ x in cantorBasicInterval [true, false],
        ({u, v} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure) =
      1 / 2592 + (1 / 4) * (13 / 18 - u) ^ 2 := by
    have hcongr : Set.EqOn
        (fun x ↦ ({u, v} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2))
        (fun x ↦ (x - u) ^ 2) (cantorBasicInterval [true, false]) := by
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      rw [hinf_eq, min_eq_left]
      simp only [cantorWordMap_cons_true, cantorWordMap_cons_false, cantorWordMap_nil,
        cantorSim₂_apply, cantorSim₁_apply]
      nlinarith [ht.1, ht.2]
    rw [setIntegral_congr_fun (measurableSet_cantorBasicInterval _) hcongr,
      setIntegral_sub_sq_cantorBasicInterval [true, false] u, cantorWordMean_eq]
    simp only [cantorWordMap_cons_true, cantorWordMap_cons_false, cantorWordMap_nil,
      cantorSim₂_apply, cantorSim₁_apply, cantorVariance_eq, List.length_cons, List.length_nil]
    ring
  have hJ21_ge : 49 / 1296 ≤ ∫ x in cantorBasicInterval [true, true],
      ({u, v} : Finset ℝ).inf' hne (fun d ↦ (x - d) ^ 2) ∂cantorProbMeasure := by
    have hV : (49 / 1296 : ℝ) = ∫ _ in cantorBasicInterval [true, true],
        (49 / 324 : ℝ) ∂cantorProbMeasure := by
      rw [setIntegral_const, Measure.real, cantorProbMeasure_cantorBasicInterval]
      simp; norm_num
    rw [hV]
    refine setIntegral_mono_on (integrableOn_const (by simp))
      (integrable_finset_inf'_sq _ hne).integrableOn
      (measurableSet_cantorBasicInterval _) ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [hinf_eq, le_min_iff]
    simp only [cantorWordMap_cons_true, cantorWordMap_nil, cantorSim₂_apply]
    exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  have hquad : 25 / 486 ≤
      (1 / 4 : ℝ) * (1 / 18 - u) ^ 2 + (1 / 4 : ℝ) * (5 / 18 - u) ^ 2 +
        (1 / 4 : ℝ) * (13 / 18 - u) ^ 2 := by
    nlinarith [sq_nonneg (u - 19 / 54)]
  linarith

private lemma realDistortion_self_similar_split (β : Finset ℝ) (hβ : β.Nonempty) :
    realDistortion cantorProbMeasure β =
      (1 / 18 : ℝ) *
        (realDistortion cantorProbMeasure (β.image (fun b ↦ 3 * b)) +
          realDistortion cantorProbMeasure (β.image (fun b ↦ 3 * b - 2))) := by
  have himg₁ : (β.image (fun b ↦ 3 * b)).Nonempty := hβ.image _
  have himg₂ : (β.image (fun b ↦ 3 * b - 2)).Nonempty := hβ.image _
  rw [realDistortion_of_nonempty _ hβ, realDistortion_of_nonempty _ himg₁,
    realDistortion_of_nonempty _ himg₂]
  rw [integral_cantorProbMeasure_eq_sum 1 (integrable_finset_inf'_sq β hβ),
    cantorWordsOfLen_succ, cantorWordsOfLen_zero, Finset.sum_union (by simp), Finset.sum_map,
    Finset.sum_map, Finset.sum_singleton, Finset.sum_singleton, pow_one]
  simp only [Function.Embedding.coeFn_mk, cantorWordMap_cons_false, cantorWordMap_cons_true,
    cantorWordMap_nil, cantorSim₁_apply, cantorSim₂_apply]
  have h1 : (fun x : ℝ ↦ β.inf' hβ fun b ↦ (x / 3 - b) ^ 2) =
      fun x : ℝ ↦ (1 / 9 : ℝ) * (β.image (fun b ↦ 3 * b)).inf' himg₁ fun c ↦ (x - c) ^ 2 := by
    funext x; rw [Finset.inf'_image]
    have hpt : (fun b : ℝ ↦ (x / 3 - b) ^ 2) = fun b ↦ (1 / 9 : ℝ) * (x - 3 * b) ^ 2 := by
      funext b; ring
    rw [hpt, inf'_const_mul_nonneg β hβ (1 / 9) (by norm_num)]; rfl
  have h2 : (fun x : ℝ ↦ β.inf' hβ fun b ↦ (x / 3 + 2 / 3 - b) ^ 2) =
      fun x : ℝ ↦ (1 / 9 : ℝ) * (β.image (fun b ↦ 3 * b - 2)).inf' himg₂ fun c ↦ (x - c) ^ 2 := by
    funext x; rw [Finset.inf'_image]
    have hpt : (fun b : ℝ ↦ (x / 3 + 2 / 3 - b) ^ 2) =
        fun b ↦ (1 / 9 : ℝ) * (x - (3 * b - 2)) ^ 2 := by
      funext b; ring
    rw [hpt, inf'_const_mul_nonneg β hβ (1 / 9) (by norm_num)]; rfl
  rw [h1, h2, integral_const_mul, integral_const_mul]; ring

private lemma cantorDyadicFormula_le_realDistortion_le_half {n : ℕ}
    (ih : ∀ m < n, 1 ≤ m → ∀ {β : Finset ℝ}, β ∈ unconstrainedAdmissible m →
      cantorDyadicFormula m ≤ realDistortion cantorProbMeasure β)
    (hn2 : 1 < n) {γ γ₁ γ₂ : Finset ℝ} {c : ℝ}
    (hγ : γ ∈ unconstrainedAdmissible n) (hγ_ne : γ.Nonempty)
    (hγ₁_ne : γ₁.Nonempty) (hγ₂_ne : γ₂.Nonempty)
    (h1' : 1 ≤ γ₁.card) (h2' : 1 ≤ γ₂.card) (hcsum : γ₁.card + γ₂.card ≤ n + 1)
    (hc₁ : c ∈ γ₁) (hc₂ : c ∈ γ₂) (hc_le : c ≤ 1 / 2)
    (hγ₁_sub : ∀ a ∈ γ₁, a ∈ γ) (hγ₂_sub : ∀ a ∈ γ₂, a ∈ γ)
    (hγ₁_min : ∀ a ∈ γ₁, ∃ x ∈ Set.Icc (0 : ℝ) (1 / 3), ∀ d ∈ γ, |x - a| ≤ |x - d|)
    (hγ₂_min : ∀ a ∈ γ₂, ∃ x ∈ Set.Icc (2 / 3 : ℝ) 1, ∀ d ∈ γ, |x - a| ≤ |x - d|)
    (hres₁ : realDistortion cantorProbMeasure (γ₁.image (fun a ↦ 3 * a)) ≤
      realDistortion cantorProbMeasure (γ.image (fun a ↦ 3 * a)))
    (hres₂ : realDistortion cantorProbMeasure (γ₂.image (fun a ↦ 3 * a - 2)) ≤
      realDistortion cantorProbMeasure (γ.image (fun a ↦ 3 * a - 2))) :
    cantorDyadicFormula n ≤ realDistortion cantorProbMeasure γ := by
  classical
  have hle_two := cantorDyadicFormula_le_two hn2
  by_contra hlt
  push Not at hlt
  rw [realDistortion_self_similar_split γ hγ_ne] at hlt
  rcases Nat.eq_or_lt_of_le h2' with h2_eq | h2_gt
  · obtain ⟨d, hd⟩ := Finset.card_eq_one.mp h2_eq.symm
    have hc_eq : c = d := Finset.mem_singleton.mp (hd ▸ hc₂)
    have himg₂_eq : γ₂.image (fun a ↦ 3 * a - 2) = {3 * c - 2} := by
      rw [hd, hc_eq, Finset.image_singleton]
    have hdist₂ : 9 / 8 ≤ realDistortion cantorProbMeasure (γ₂.image (fun a ↦ 3 * a - 2)) := by
      rw [himg₂_eq, realDistortion_singleton, integral_sub_sq_cantorProbMeasure,
        cantorVariance_eq]
      nlinarith
    have hdist₁ : 0 ≤ realDistortion cantorProbMeasure (γ₁.image (fun a ↦ 3 * a)) :=
      realDistortion_nonneg _ _
    linarith
  · rcases Nat.eq_or_lt_of_le h1' with h1_eq | h1_gt
    · obtain ⟨d, hd⟩ := Finset.card_eq_one.mp h1_eq.symm
      have hc_eq : c = d := Finset.mem_singleton.mp (hd ▸ hc₁)
      have himg₁_eq : γ₁.image (fun a ↦ 3 * a) = {3 * c} := by
        rw [hd, hc_eq, Finset.image_singleton]
      have hdist₁_eq : realDistortion cantorProbMeasure (γ₁.image (fun a ↦ 3 * a)) =
          1 / 8 + (3 * c - 1 / 2) ^ 2 := by
        rw [himg₁_eq, realDistortion_singleton, integral_sub_sq_cantorProbMeasure,
          cantorVariance_eq]
      rcases le_total (1 / 3 : ℝ) c with hc_ge3 | hc_le3
      · have hdist₂ : 0 ≤ realDistortion cantorProbMeasure (γ₂.image (fun a ↦ 3 * a - 2)) :=
          realDistortion_nonneg _ _
        nlinarith
      · set γ₂' : Finset ℝ := γ₂.erase c
        have hγ₂'_card : γ₂'.card = γ₂.card - 1 := Finset.card_erase_of_mem hc₂
        have hγ₂'_ne : γ₂'.Nonempty := Finset.card_pos.mp (by omega)
        by_cases hred₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ d ∈ γ₂',
            |x - (3 * d - 2)| ≤ |x - (3 * c - 2)|
        · have hdist_erase : realDistortion cantorProbMeasure (γ₂'.image (fun a ↦ 3 * a - 2)) ≤
              realDistortion cantorProbMeasure (γ₂.image (fun a ↦ 3 * a - 2)) := by
            rw [realDistortion_of_nonempty _ (hγ₂'_ne.image _),
              realDistortion_of_nonempty _ (hγ₂_ne.image _)]
            refine integral_mono_ae (integrable_finset_inf'_sq _ _)
              (integrable_finset_inf'_sq _ _) ?_
            refine ae_iff.mpr <| measure_mono_null (t := cantorSetᶜ)
              (fun x hx hmem ↦ hx ?_) cantorProbMeasure_compl_cantorSet
            refine (Finset.le_inf'_iff (hγ₂_ne.image _) _).mpr fun d hd ↦ ?_
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
            by_cases hac : a = c
            · rw [hac]
              obtain ⟨d₀, hd₀, hd₀le⟩ := hred₂ x (cantorSet_subset_unitInterval hmem)
              exact (Finset.inf'_le _ (Finset.mem_image_of_mem _ hd₀)).trans (sq_le_sq.mpr hd₀le)
            · exact Finset.inf'_le _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hac, ha⟩))
          have himg₂'_adm : γ₂'.image (fun a ↦ 3 * a - 2) ∈ unconstrainedAdmissible γ₂'.card :=
            ⟨Finset.card_pos.mpr (hγ₂'_ne.image _), Finset.card_image_le⟩
          have hih₂ := ih γ₂'.card (by omega) (by omega) himg₂'_adm
          have hdist₁_ge : 1 / 8 ≤ realDistortion cantorProbMeasure (γ₁.image (fun a ↦ 3 * a)) := by
            linarith [sq_nonneg (3 * c - 1 / 2)]
          rcases le_or_gt 4 n with hn4 | hn3
          · have hfour := cantorDyadicFormula_le_four hn4
            have hanti₂ := cantorDyadicFormula_anti (by dsimp only [γ₂'] at *; omega : 1 ≤ γ₂'.card)
              (by dsimp only [γ₂'] at *; omega : γ₂'.card ≤ n)
            linarith
          · interval_cases n
            · have hγ₂'_eq1 : γ₂'.card = 1 := by dsimp only [γ₂'] at *; omega
              have hf1 : cantorDyadicFormula γ₂'.card = 1 / 8 := by
                rw [hγ₂'_eq1, cantorDyadicFormula_def, cantorVariance_eq,
                  show cantorDyadicLevel 1 = 0 from cantorDyadicLevel_two_pow 0]
                norm_num
              have hf2 : cantorDyadicFormula 2 = 1 / 72 := by
                rw [cantorDyadicFormula_def, cantorVariance_eq,
                  show cantorDyadicLevel 2 = 1 from cantorDyadicLevel_two_pow 1]
                norm_num
              have hsum_dist : 1 / 8 + 1 / 8 ≤
                  realDistortion cantorProbMeasure (γ.image (fun b ↦ 3 * b)) +
                    realDistortion cantorProbMeasure (γ.image (fun b ↦ 3 * b - 2)) := by
                linarith
              have hmul : (1 / 18 : ℝ) * (1 / 8 + 1 / 8) ≤
                  (1 / 18 : ℝ) *
                    (realDistortion cantorProbMeasure (γ.image (fun b ↦ 3 * b)) +
                      realDistortion cantorProbMeasure (γ.image (fun b ↦ 3 * b - 2))) :=
                mul_le_mul_of_nonneg_left hsum_dist (by norm_num)
              linarith
            · have hγ₂'_le2 : γ₂'.card ≤ 2 := by dsimp only [γ₂'] at *; omega
              have hanti₂ : cantorDyadicFormula 2 ≤ cantorDyadicFormula γ₂'.card :=
                cantorDyadicFormula_anti (by dsimp only [γ₂'] at *; omega : 1 ≤ γ₂'.card) hγ₂'_le2
              have hf2 : cantorDyadicFormula 2 = 1 / 72 := by
                rw [cantorDyadicFormula_def, cantorVariance_eq,
                  show cantorDyadicLevel 2 = 1 from cantorDyadicLevel_two_pow 1]
                norm_num
              have hf3 : cantorDyadicFormula 3 = 5 / 648 := by
                rw [cantorDyadicFormula_def, cantorVariance_eq,
                  show cantorDyadicLevel 3 = 1 by
                    rw [cantorDyadicLevel_def]
                    exact le_antisymm
                      (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by norm_num)))
                      (Nat.le_log_of_pow_le Nat.one_lt_two (by norm_num))]
                norm_num
              have hsum_dist : 1 / 8 + 1 / 72 ≤
                  realDistortion cantorProbMeasure (γ.image (fun b ↦ 3 * b)) +
                    realDistortion cantorProbMeasure (γ.image (fun b ↦ 3 * b - 2)) := by
                linarith
              have hmul : (1 / 18 : ℝ) * (1 / 8 + 1 / 72) ≤
                  (1 / 18 : ℝ) *
                    (realDistortion cantorProbMeasure (γ.image (fun b ↦ 3 * b)) +
                      realDistortion cantorProbMeasure (γ.image (fun b ↦ 3 * b - 2))) :=
                mul_le_mul_of_nonneg_left hsum_dist (by norm_num)
              linarith
        · push Not at hred₂
          obtain ⟨x₀, hx₀_icc, hx₀_lt⟩ := hred₂
          have hdist₂ : 2 / 9 ≤
              realDistortion cantorProbMeasure (γ₂.image (fun a ↦ 3 * a - 2)) := by
            have hsplit := realDistortion_level1_split_bounds
              (γ := γ₂.image (fun a ↦ 3 * a - 2)) (hγ₂_ne.image _)
              (c₁ := 4 / 9) (c₂ := 0) (by norm_num) le_rfl
              (fun x hx d hd ↦ by
                obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
                by_cases hac : a = c
                · subst hac; nlinarith [hx.1]
                · have hlt := hx₀_lt a (Finset.mem_erase.mpr ⟨hac, ha⟩)
                  have hc_left : 3 * c - 2 ≤ x₀ := by linarith [hx₀_icc.1]
                  rw [abs_of_nonneg (sub_nonneg.mpr hc_left)] at hlt
                  rcases le_total x₀ (3 * a - 2) with hxa | hax
                  · rw [abs_of_nonpos (sub_nonpos.mpr hxa)] at hlt
                    nlinarith [hx₀_icc.1, hx.2]
                  · rw [abs_of_nonneg (sub_nonneg.mpr hax)] at hlt
                    nlinarith [hx.1])
              (fun _ _ _ _ ↦ sq_nonneg _)
            linarith
          nlinarith [sq_nonneg (3 * c - 1 / 2)]
    · set γ₂' : Finset ℝ := γ₂.erase c
      have hγ₂'_card : γ₂'.card = γ₂.card - 1 := Finset.card_erase_of_mem hc₂
      have hγ₂'_ne : γ₂'.Nonempty := Finset.card_pos.mp (by omega)
      by_cases hred₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ d ∈ γ₂',
          |x - (3 * d - 2)| ≤ |x - (3 * c - 2)|
      · have hdist_erase : realDistortion cantorProbMeasure (γ₂'.image (fun a ↦ 3 * a - 2)) ≤
            realDistortion cantorProbMeasure (γ₂.image (fun a ↦ 3 * a - 2)) := by
          rw [realDistortion_of_nonempty _ (hγ₂'_ne.image _),
            realDistortion_of_nonempty _ (hγ₂_ne.image _)]
          refine integral_mono_ae (integrable_finset_inf'_sq _ _)
            (integrable_finset_inf'_sq _ _) ?_
          refine ae_iff.mpr <| measure_mono_null (t := cantorSetᶜ)
            (fun x hx hmem ↦ hx ?_) cantorProbMeasure_compl_cantorSet
          refine (Finset.le_inf'_iff (hγ₂_ne.image _) _).mpr fun d hd ↦ ?_
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
          by_cases hac : a = c
          · rw [hac]
            obtain ⟨d₀, hd₀, hd₀le⟩ := hred₂ x (cantorSet_subset_unitInterval hmem)
            exact (Finset.inf'_le _ (Finset.mem_image_of_mem _ hd₀)).trans (sq_le_sq.mpr hd₀le)
          · exact Finset.inf'_le _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hac, ha⟩))
        have himg₁_adm : γ₁.image (fun a ↦ 3 * a) ∈ unconstrainedAdmissible γ₁.card :=
          ⟨Finset.card_pos.mpr (hγ₁_ne.image _), Finset.card_image_le⟩
        have himg₂'_adm : γ₂'.image (fun a ↦ 3 * a - 2) ∈ unconstrainedAdmissible γ₂'.card :=
          ⟨Finset.card_pos.mpr (hγ₂'_ne.image _), Finset.card_image_le⟩
        have hih₁ := ih γ₁.card (by omega) h1' himg₁_adm
        have hih₂ := ih γ₂'.card (by omega) (by omega) himg₂'_adm
        have hmono_n := cantorDyadicFormula_anti (by omega : 1 ≤ γ₁.card + γ₂'.card)
          (by omega : γ₁.card + γ₂'.card ≤ n)
        linarith [eighteen_mul_cantorDyadicFormula_add_le h1' (by omega : 1 ≤ γ₂'.card)]
      · set γ₁' : Finset ℝ := γ₁.erase c
        have hγ₁'_card : γ₁'.card = γ₁.card - 1 := Finset.card_erase_of_mem hc₁
        have hγ₁'_ne : γ₁'.Nonempty := Finset.card_pos.mp (by omega)
        by_cases hred₁ : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ d ∈ γ₁', |x - 3 * d| ≤ |x - 3 * c|
        · have hdist_erase : realDistortion cantorProbMeasure (γ₁'.image (fun a ↦ 3 * a)) ≤
              realDistortion cantorProbMeasure (γ₁.image (fun a ↦ 3 * a)) := by
            rw [realDistortion_of_nonempty _ (hγ₁'_ne.image _),
              realDistortion_of_nonempty _ (hγ₁_ne.image _)]
            refine integral_mono_ae (integrable_finset_inf'_sq _ _)
              (integrable_finset_inf'_sq _ _) ?_
            refine ae_iff.mpr <| measure_mono_null (t := cantorSetᶜ)
              (fun x hx hmem ↦ hx ?_) cantorProbMeasure_compl_cantorSet
            refine (Finset.le_inf'_iff (hγ₁_ne.image _) _).mpr fun d hd ↦ ?_
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
            by_cases hac : a = c
            · rw [hac]
              obtain ⟨d₀, hd₀, hd₀le⟩ := hred₁ x (cantorSet_subset_unitInterval hmem)
              exact (Finset.inf'_le _ (Finset.mem_image_of_mem _ hd₀)).trans (sq_le_sq.mpr hd₀le)
            · exact Finset.inf'_le _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hac, ha⟩))
          have himg₁'_adm : γ₁'.image (fun a ↦ 3 * a) ∈ unconstrainedAdmissible γ₁'.card :=
            ⟨Finset.card_pos.mpr (hγ₁'_ne.image _), Finset.card_image_le⟩
          have himg₂_adm : γ₂.image (fun a ↦ 3 * a - 2) ∈ unconstrainedAdmissible γ₂.card :=
            ⟨Finset.card_pos.mpr (hγ₂_ne.image _), Finset.card_image_le⟩
          have hih₁ := ih γ₁'.card (by omega) (by omega) himg₁'_adm
          have hih₂ := ih γ₂.card (by omega) h2' himg₂_adm
          have hmono_n := cantorDyadicFormula_anti (by omega : 1 ≤ γ₁'.card + γ₂.card)
            (by omega : γ₁'.card + γ₂.card ≤ n)
          linarith [eighteen_mul_cantorDyadicFormula_add_le (by omega : 1 ≤ γ₁'.card) h2']
        · push Not at hred₂ hred₁
          obtain ⟨x₀, hx₀_icc, hx₀_lt⟩ := hred₂
          obtain ⟨y₀, hy₀_icc, hy₀_lt⟩ := hred₁
          have hγ₂_sep : ∀ a ∈ γ₂', 3 * a - 2 ≤ 3 * c - 2 ∨ 2 - 3 * c ≤ 3 * a - 2 := by
            intro a ha'
            have hlt := hx₀_lt a ha'
            have hc_left : 3 * c - 2 ≤ x₀ := by linarith [hx₀_icc.1]
            rw [abs_of_nonneg (sub_nonneg.mpr hc_left)] at hlt
            rcases le_total x₀ (3 * a - 2) with hxa | hax
            · rw [abs_of_nonpos (sub_nonpos.mpr hxa)] at hlt
              right; linarith [hx₀_icc.1]
            · rw [abs_of_nonneg (sub_nonneg.mpr hax)] at hlt
              left; linarith
          rcases le_total c (1 / 3 : ℝ) with hc_third | hc_ge_third
          · have hdist₂ : 2 / 9 ≤
                realDistortion cantorProbMeasure (γ₂.image (fun a ↦ 3 * a - 2)) := by
              have hsplit := realDistortion_level1_split_bounds
                (γ := γ₂.image (fun a ↦ 3 * a - 2)) (hγ₂_ne.image _)
                (c₁ := 4 / 9) (c₂ := 0) (by norm_num) le_rfl
                (fun x hx d hd ↦ by
                  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
                  by_cases hac : a = c
                  · subst hac; nlinarith [hx.1]
                  · rcases hγ₂_sep a (Finset.mem_erase.mpr ⟨hac, ha⟩) with hle | hge
                    · nlinarith [hx.1]
                    · nlinarith [hx.2])
                (fun _ _ _ _ ↦ sq_nonneg _)
              linarith
            have himg₁_adm : γ₁.image (fun a ↦ 3 * a) ∈ unconstrainedAdmissible γ₁.card :=
              ⟨Finset.card_pos.mpr (hγ₁_ne.image _), Finset.card_image_le⟩
            have hih₁ := ih γ₁.card (by omega) h1' himg₁_adm
            have hanti₁ := cantorDyadicFormula_anti (by omega : 1 ≤ γ₁.card)
              (by omega : γ₁.card ≤ n)
            have hf3_le : cantorDyadicFormula n ≤ 5 / 648 := by
              have h3 : cantorDyadicFormula n ≤ cantorDyadicFormula 3 :=
                cantorDyadicFormula_anti (by omega) (by omega)
              have hf3 : cantorDyadicFormula 3 = 5 / 648 := by
                rw [cantorDyadicFormula_def, cantorVariance_eq,
                  show cantorDyadicLevel 3 = 1 by
                    rw [cantorDyadicLevel_def]
                    exact le_antisymm
                      (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by norm_num)))
                      (Nat.le_log_of_pow_le Nat.one_lt_two (by norm_num))]
                norm_num
              linarith
            linarith
          · have hγ₁_lt : ∀ a ∈ γ₁', a < c := by
              intro a ha'
              obtain ⟨hac, ha⟩ := Finset.mem_erase.mp ha'
              obtain ⟨x₁, hx₁_icc, hx₁_min⟩ := hγ₁_min a ha
              by_contra hnotlt
              have hca : c < a := lt_of_le_of_ne (not_lt.mp hnotlt) (Ne.symm hac)
              have hle := hx₁_min c (hγ₁_sub c hc₁)
              rw [abs_of_nonpos (sub_nonpos.mpr (by linarith [hx₁_icc.2])),
                abs_of_nonpos (sub_nonpos.mpr (by linarith [hx₁_icc.2]))] at hle
              linarith
            have hγ₁_sep : ∀ a ∈ γ₁', 3 * a ≤ 2 - 3 * c := by
              intro a ha'
              have hlt := hy₀_lt a ha'
              have hac := hγ₁_lt a ha'
              have hc_right : y₀ ≤ 3 * c := by linarith [hy₀_icc.2]
              rw [abs_of_nonpos (sub_nonpos.mpr hc_right)] at hlt
              rcases le_total (3 * a) y₀ with hay | hya
              · rw [abs_of_nonneg (sub_nonneg.mpr hay)] at hlt
                linarith [hy₀_icc.2]
              · rw [abs_of_nonpos (sub_nonpos.mpr hya)] at hlt
                linarith
            set t : ℝ := 3 * c
            rcases le_or_gt 4 n with hn4 | hn3
            · have hdist₂_gen : (1 / 2) * (5 / 3 - t) ^ 2 ≤
                  realDistortion cantorProbMeasure (γ₂.image (fun a ↦ 3 * a - 2)) := by
                have hsplit := realDistortion_level1_split_bounds
                  (γ := γ₂.image (fun a ↦ 3 * a - 2)) (hγ₂_ne.image _)
                  (c₁ := (5 / 3 - t) ^ 2) (c₂ := 0) (sq_nonneg _) le_rfl
                  (fun x hx d hd ↦ by
                    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
                    by_cases hac : a = c
                    · subst hac; nlinarith [hx.1]
                    · rcases hγ₂_sep a (Finset.mem_erase.mpr ⟨hac, ha⟩) with hle | hge
                      · nlinarith [hx.1]
                      · nlinarith [hx.2])
                  (fun _ _ _ _ ↦ sq_nonneg _)
                linarith
              have hdist₁_gen : (1 / 2) * (max 0 (t - 4 / 3)) ^ 2 ≤
                  realDistortion cantorProbMeasure (γ₁.image (fun a ↦ 3 * a)) := by
                have hsplit := realDistortion_level1_split_bounds
                  (γ := γ₁.image (fun a ↦ 3 * a)) (hγ₁_ne.image _)
                  (c₁ := (0 : ℝ)) (c₂ := (max 0 (t - 4 / 3)) ^ 2) le_rfl (sq_nonneg _)
                  (fun x _ d _ ↦ sq_nonneg (x - d))
                  (fun x hx d hd ↦ by
                    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
                    rcases le_total (t - 4 / 3) 0 with ht4 | ht4
                    · rw [max_eq_left ht4]
                      calc (0 : ℝ) ^ 2 = 0 := by norm_num
                        _ ≤ (x - 3 * a) ^ 2 := sq_nonneg _
                    · rw [max_eq_right ht4]
                      by_cases hac : a = c
                      · subst hac; nlinarith [hx.2]
                      · have hle := hγ₁_sep a (Finset.mem_erase.mpr ⟨hac, ha⟩)
                        nlinarith [hx.1])
                linarith
              have hfour := cantorDyadicFormula_le_four hn4
              have hquad : 1 / 18 ≤ (5 / 3 - t) ^ 2 + (max 0 (t - 4 / 3)) ^ 2 := by
                rcases le_total t (4 / 3 : ℝ) with ht4 | ht4
                · rw [max_eq_left (sub_nonpos.mpr ht4)]
                  nlinarith [sq_nonneg (t - 4 / 3)]
                · rw [max_eq_right (sub_nonneg.mpr ht4)]
                  nlinarith [sq_nonneg (t - 3 / 2)]
              linarith
            · have hn_eq3 : n = 3 := by omega
              rw [hn_eq3] at hcsum hlt
              have hcard₁2 : γ₁.card = 2 := by omega
              have hcard₂2 : γ₂.card = 2 := by omega
              obtain ⟨a₁, ha₁_mem⟩ := hγ₁'_ne
              obtain ⟨a₂, ha₂_mem⟩ := hγ₂'_ne
              have hγ₁_eq : γ₁ = {a₁, c} := by
                refine Finset.eq_of_subset_of_card_le ?_
                  (by rw [hcard₁2]; exact Finset.card_insert_le a₁ {c})
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton]
                by_cases hzc : z = c
                · exact Or.inr hzc
                · left
                  have hz' : z ∈ γ₁' := Finset.mem_erase.mpr ⟨hzc, hz⟩
                  have hcard1 : γ₁'.card = 1 := by omega
                  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
                  exact (Finset.mem_singleton.mp (hw ▸ hz')).trans
                    (Finset.mem_singleton.mp (hw ▸ ha₁_mem)).symm
              have hγ₂_eq : γ₂ = {c, a₂} := by
                refine Finset.eq_of_subset_of_card_le ?_
                  (by rw [hcard₂2]; exact Finset.card_insert_le c {a₂})
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton]
                by_cases hzc : z = c
                · exact Or.inl hzc
                · right
                  have hz' : z ∈ γ₂' := Finset.mem_erase.mpr ⟨hzc, hz⟩
                  have hcard1 : γ₂'.card = 1 := by omega
                  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
                  exact (Finset.mem_singleton.mp (hw ▸ hz')).trans
                    (Finset.mem_singleton.mp (hw ▸ ha₂_mem)).symm
              have himg₁_pair : γ₁.image (fun a ↦ 3 * a) = {3 * a₁, t} := by
                rw [hγ₁_eq]; ext z; simp [t, or_comm]
              have himg₂_mirror :
                  (γ₂.image (fun a ↦ 3 * a - 2)).image (fun z ↦ 1 - z) =
                    {3 - 3 * a₂, 3 - t} := by
                rw [hγ₂_eq]; ext z
                simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, t]
                constructor
                · rintro ⟨_, ⟨a, rfl | rfl, rfl⟩, rfl⟩
                  · right; ring
                  · left; ring
                · rintro (rfl | rfl)
                  · exact ⟨3 * a₂ - 2, ⟨a₂, Or.inr rfl, rfl⟩, by ring⟩
                  · exact ⟨3 * c - 2, ⟨c, Or.inl rfl, rfl⟩, by ring⟩
              have hca₂ : c < a₂ := by
                obtain ⟨ha₂c, ha₂⟩ := Finset.mem_erase.mp ha₂_mem
                obtain ⟨y₂, hy₂_icc, hy₂_min⟩ := hγ₂_min a₂ ha₂
                by_contra hnotlt
                have ha₂c_lt : a₂ < c := lt_of_le_of_ne (not_lt.mp hnotlt) ha₂c
                have hle := hy₂_min c (hγ₂_sub c hc₂)
                rw [abs_of_nonneg (sub_nonneg.mpr (by linarith [hy₂_icc.1])),
                  abs_of_nonneg (sub_nonneg.mpr (by linarith [hy₂_icc.1]))] at hle
                linarith
              have hdist₂_10 : 10 / 144 ≤
                  realDistortion cantorProbMeasure (γ₂.image (fun a ↦ 3 * a - 2)) := by
                rw [← realDistortion_image_one_sub _ (hγ₂_ne.image _), himg₂_mirror]
                rcases hγ₂_sep a₂ ha₂_mem with hle | hge
                · exfalso; linarith only [hle, hca₂]
                · refine realDistortion_pair_ge_ten_of_ge_three_halves (by linarith only [hc_le]) ?_
                  linarith only [hge]
              have hdist₂_quad : (1 / 2) * (5 / 3 - t) ^ 2 ≤
                  realDistortion cantorProbMeasure (γ₂.image (fun a ↦ 3 * a - 2)) := by
                have hsplit := realDistortion_level1_split_bounds
                  (γ := γ₂.image (fun a ↦ 3 * a - 2)) (hγ₂_ne.image _)
                  (c₁ := (5 / 3 - t) ^ 2) (c₂ := 0) (sq_nonneg _) le_rfl
                  (fun x hx d hd ↦ by
                    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
                    by_cases hac : a = c
                    · subst hac; nlinarith [hx.1]
                    · rcases hγ₂_sep a (Finset.mem_erase.mpr ⟨hac, ha⟩) with hle | hge
                      · nlinarith [hx.1]
                      · nlinarith [hx.2])
                  (fun _ _ _ _ ↦ sq_nonneg _)
                linarith
              have hf3 : cantorDyadicFormula 3 = 5 / 648 := by
                rw [cantorDyadicFormula_def, cantorVariance_eq,
                  show cantorDyadicLevel 3 = 1 by
                    rw [cantorDyadicLevel_def]
                    exact le_antisymm
                      (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by norm_num)))
                      (Nat.le_log_of_pow_le Nat.one_lt_two (by norm_num))]
                norm_num
              have hdist₂_full : 10 / 144 ≤
                  realDistortion cantorProbMeasure (γ₂.image (fun a ↦ 3 * a - 2)) := hdist₂_10
              have hdist₂_u :
                  3 - 3 * a₂ ≤ 1 / 6 → 18 / 144 ≤
                    realDistortion cantorProbMeasure (γ₂.image (fun a ↦ 3 * a - 2)) := by
                intro hu16
                rw [← realDistortion_image_one_sub _ (hγ₂_ne.image _), himg₂_mirror]
                exact realDistortion_mirror_pair_ge_eighteen hu16 (by linarith only [hc_le])
              set u : ℝ := 3 - 3 * a₂
              have hu_le_t : u ≤ t - 1 := by
                rcases hγ₂_sep a₂ ha₂_mem with hle | hge
                · exfalso; linarith only [hle, hca₂]
                · dsimp only [u]; linarith only [hge]
              rcases le_total u (1 / 6 : ℝ) with hu16 | hu16
              · have h18 := hdist₂_u hu16
                have himg₁_adm : γ₁.image (fun a ↦ 3 * a) ∈ unconstrainedAdmissible 2 :=
                  ⟨Finset.card_pos.mpr (hγ₁_ne.image _), Finset.card_image_le.trans hcard₁2.le⟩
                have hih₁ := ih 2 (by omega) (by omega) himg₁_adm
                have hf2 : cantorDyadicFormula 2 = 1 / 72 := by
                  rw [cantorDyadicFormula_def, cantorVariance_eq,
                    show cantorDyadicLevel 2 = 1 from cantorDyadicLevel_two_pow 1]
                  norm_num
                have hsum18 : 1 / 72 + 18 / 144 ≤
                    realDistortion cantorProbMeasure (γ.image (fun b ↦ 3 * b)) +
                      realDistortion cantorProbMeasure (γ.image (fun b ↦ 3 * b - 2)) :=
                  add_le_add (hf2 ▸ hih₁.trans hres₁) (h18.trans hres₂)
                have hmul18 : (1 / 18 : ℝ) * (1 / 72 + 18 / 144) ≤
                    (1 / 18 : ℝ) *
                      (realDistortion cantorProbMeasure (γ.image (fun b ↦ 3 * b)) +
                        realDistortion cantorProbMeasure (γ.image (fun b ↦ 3 * b - 2))) :=
                  mul_le_mul_of_nonneg_left hsum18 (by norm_num)
                linarith only [hmul18, hf3, hlt]
              · have ht_le_32 : t ≤ 3 / 2 := by dsimp only [t]; linarith only [hc_le]
                have ht_ge_76 : 7 / 6 ≤ t := by linarith only [hu16, hu_le_t]
                have hu_hi : u ≤ 1 / 2 := by linarith only [hu_le_t, ht_le_32]
                have h13 : 13 / 144 ≤
                    realDistortion cantorProbMeasure (γ₂.image (fun a ↦ 3 * a - 2)) := by
                  rw [← realDistortion_image_one_sub _ (hγ₂_ne.image _), himg₂_mirror]
                  exact realDistortion_mirror_pair_ge_thirteen hu16 hu_hi
                    (by linarith only [ht_le_32])
                have h7 : 7 / 144 ≤
                    realDistortion cantorProbMeasure (γ₁.image (fun a ↦ 3 * a)) := by
                  rw [himg₁_pair]
                  exact realDistortion_ge_seven_div_144_of_ge_seven_sixths ht_ge_76 ht_le_32
                    (hγ₁_sep a₁ ha₁_mem)
                have hsum20 : 7 / 144 + 13 / 144 ≤
                    realDistortion cantorProbMeasure (γ.image (fun b ↦ 3 * b)) +
                      realDistortion cantorProbMeasure (γ.image (fun b ↦ 3 * b - 2)) :=
                  add_le_add (h7.trans hres₁) (h13.trans hres₂)
                have hmul20 : (1 / 18 : ℝ) * (7 / 144 + 13 / 144) ≤
                    (1 / 18 : ℝ) *
                      (realDistortion cantorProbMeasure (γ.image (fun b ↦ 3 * b)) +
                        realDistortion cantorProbMeasure (γ.image (fun b ↦ 3 * b - 2))) :=
                  mul_le_mul_of_nonneg_left hsum20 (by norm_num)
                linarith only [hmul20, hf3, hlt]

private lemma cantorDyadicFormula_le_realDistortion_strong :
    ∀ n : ℕ, 1 ≤ n → ∀ {β : Finset ℝ}, β ∈ unconstrainedAdmissible n →
      cantorDyadicFormula n ≤ realDistortion cantorProbMeasure β := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn β hβ
    classical
    rcases hn.eq_or_lt with rfl | hn2
    · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hβ.2 hβ.1)
      rw [cantorDyadicFormula_def, show cantorDyadicLevel 1 = 0 from cantorDyadicLevel_two_pow 0]
      have h1 := realDistortion_singleton_ge_variance b
      norm_num at h1 ⊢; linarith
    · have hβ_ne : β.Nonempty := nonempty_of_mem_unconstrainedAdmissible hβ
      let β₁ : Finset ℝ := β.filter fun b ↦ ∃ x ∈ cantorBasicInterval [false],
        ∀ a ∈ β, |x - b| ≤ |x - a|
      let β₂ : Finset ℝ := β.filter fun b ↦ ∃ x ∈ cantorBasicInterval [true],
        ∀ a ∈ β, |x - b| ≤ |x - a|
      have hβ₁_ne : β₁.Nonempty := by
        have hx0 : cantorWordMean [false] ∈ cantorBasicInterval [false] :=
          cantorWordMean_mem_cantorBasicInterval [false]
        obtain ⟨b, hb, hbmin⟩ := Finset.exists_mem_eq_inf' hβ_ne
          fun a ↦ |cantorWordMean [false] - a|
        refine ⟨b, Finset.mem_filter.mpr ⟨hb, cantorWordMean [false], hx0, fun a ha ↦ ?_⟩⟩
        rw [← hbmin]; exact Finset.inf'_le _ ha
      have hβ₂_ne : β₂.Nonempty := by
        have hx0 : cantorWordMean [true] ∈ cantorBasicInterval [true] :=
          cantorWordMean_mem_cantorBasicInterval [true]
        obtain ⟨b, hb, hbmin⟩ := Finset.exists_mem_eq_inf' hβ_ne
          fun a ↦ |cantorWordMean [true] - a|
        refine ⟨b, Finset.mem_filter.mpr ⟨hb, cantorWordMean [true], hx0, fun a ha ↦ ?_⟩⟩
        rw [← hbmin]; exact Finset.inf'_le _ ha
      have hJ₁_sub : ∀ x ∈ cantorBasicInterval [false], x ∈ Set.Icc (0 : ℝ) (1 / 3) := by
        rintro _ ⟨t, ht, rfl⟩
        simp only [cantorWordMap_cons_false, cantorWordMap_nil, cantorSim₁_apply,
          Set.mem_Icc] at ht ⊢
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hJ₂_sub : ∀ x ∈ cantorBasicInterval [true], x ∈ Set.Icc (2 / 3 : ℝ) 1 := by
        rintro _ ⟨t, ht, rfl⟩
        simp only [cantorWordMap_cons_true, cantorWordMap_nil, cantorSim₂_apply,
          Set.mem_Icc] at ht ⊢
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hrestrict₁ : realDistortion cantorProbMeasure (β₁.image (fun b ↦ 3 * b)) ≤
          realDistortion cantorProbMeasure (β.image (fun b ↦ 3 * b)) := by
        rw [realDistortion_of_nonempty _ (hβ₁_ne.image _),
          realDistortion_of_nonempty _ (hβ_ne.image _)]
        refine integral_mono_ae (integrable_finset_inf'_sq _ _) (integrable_finset_inf'_sq _ _) ?_
        refine ae_iff.mpr <| measure_mono_null (t := cantorSetᶜ)
          (fun x hx hmem ↦ hx ?_) cantorProbMeasure_compl_cantorSet
        have hxJ₁ : x / 3 ∈ cantorBasicInterval [false] :=
          cantorBasicInterval_def [false] ▸
            Set.mem_image_of_mem _ (cantorSet_subset_unitInterval hmem)
        obtain ⟨b₀, hb₀, hb₀min⟩ := Finset.exists_mem_eq_inf' hβ_ne fun a ↦ |x / 3 - a|
        have hb₀_mem₁ : b₀ ∈ β₁ := Finset.mem_filter.mpr
          ⟨hb₀, x / 3, hxJ₁, fun a ha ↦ hb₀min ▸ Finset.inf'_le _ ha⟩
        have hle_b₀ : (β₁.image (fun b ↦ 3 * b)).inf' (hβ₁_ne.image _)
            (fun c ↦ (x - c) ^ 2) ≤ (x - 3 * b₀) ^ 2 :=
          Finset.inf'_le _ (Finset.mem_image_of_mem _ hb₀_mem₁)
        refine hle_b₀.trans ((Finset.le_inf'_iff (hβ_ne.image _) _).mpr fun c hc ↦ ?_)
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
        have habs : |x / 3 - b₀| ≤ |x / 3 - a| := hb₀min ▸ Finset.inf'_le _ ha
        have hsq := sq_le_sq.mpr habs
        have h1 : (x - 3 * b₀) ^ 2 = 9 * (x / 3 - b₀) ^ 2 := by ring
        have h2 : (x - 3 * a) ^ 2 = 9 * (x / 3 - a) ^ 2 := by ring
        linarith
      have hrestrict₂ : realDistortion cantorProbMeasure (β₂.image (fun b ↦ 3 * b - 2)) ≤
          realDistortion cantorProbMeasure (β.image (fun b ↦ 3 * b - 2)) := by
        rw [realDistortion_of_nonempty _ (hβ₂_ne.image _),
          realDistortion_of_nonempty _ (hβ_ne.image _)]
        refine integral_mono_ae (integrable_finset_inf'_sq _ _) (integrable_finset_inf'_sq _ _) ?_
        refine ae_iff.mpr <| measure_mono_null (t := cantorSetᶜ)
          (fun x hx hmem ↦ hx ?_) cantorProbMeasure_compl_cantorSet
        have hxJ₂ : x / 3 + 2 / 3 ∈ cantorBasicInterval [true] :=
          cantorBasicInterval_def [true] ▸
            Set.mem_image_of_mem _ (cantorSet_subset_unitInterval hmem)
        obtain ⟨b₀, hb₀, hb₀min⟩ := Finset.exists_mem_eq_inf' hβ_ne
          fun a ↦ |x / 3 + 2 / 3 - a|
        have hb₀_mem₂ : b₀ ∈ β₂ := Finset.mem_filter.mpr
          ⟨hb₀, x / 3 + 2 / 3, hxJ₂, fun a ha ↦ hb₀min ▸ Finset.inf'_le _ ha⟩
        have hle_b₀ : (β₂.image (fun b ↦ 3 * b - 2)).inf' (hβ₂_ne.image _)
            (fun c ↦ (x - c) ^ 2) ≤ (x - (3 * b₀ - 2)) ^ 2 :=
          Finset.inf'_le _ (Finset.mem_image_of_mem _ hb₀_mem₂)
        refine hle_b₀.trans ((Finset.le_inf'_iff (hβ_ne.image _) _).mpr fun c hc ↦ ?_)
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
        have habs : |x / 3 + 2 / 3 - b₀| ≤ |x / 3 + 2 / 3 - a| :=
          hb₀min ▸ Finset.inf'_le _ ha
        have hsq := sq_le_sq.mpr habs
        have h1 : (x - (3 * b₀ - 2)) ^ 2 = 9 * (x / 3 + 2 / 3 - b₀) ^ 2 := by ring
        have h2 : (x - (3 * a - 2)) ^ 2 = 9 * (x / 3 + 2 / 3 - a) ^ 2 := by ring
        linarith
      by_cases hdisj : Disjoint β₁ β₂
      · have hcard_sum : β₁.card + β₂.card ≤ n := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
            (Finset.filter_subset _ _))).trans hβ.2
        have h1 : 1 ≤ β₁.card := Finset.card_pos.mpr hβ₁_ne
        have h2 : 1 ≤ β₂.card := Finset.card_pos.mpr hβ₂_ne
        have himg₁_adm : β₁.image (fun b ↦ 3 * b) ∈ unconstrainedAdmissible β₁.card :=
          ⟨Finset.card_pos.mpr (hβ₁_ne.image _), Finset.card_image_le⟩
        have himg₂_adm : β₂.image (fun b ↦ 3 * b - 2) ∈ unconstrainedAdmissible β₂.card :=
          ⟨Finset.card_pos.mpr (hβ₂_ne.image _), Finset.card_image_le⟩
        have hih₁ := ih β₁.card (by omega) h1 himg₁_adm
        have hih₂ := ih β₂.card (by omega) h2 himg₂_adm
        have hmono_n : cantorDyadicFormula n ≤ cantorDyadicFormula (β₁.card + β₂.card) :=
          cantorDyadicFormula_anti (by omega) hcard_sum
        rw [realDistortion_self_similar_split β hβ_ne]
        linarith [eighteen_mul_cantorDyadicFormula_add_le h1 h2]
      · rw [Finset.not_disjoint_iff] at hdisj
        obtain ⟨b, hb₁, hb₂⟩ := hdisj
        have hinter_sub : β₁ ∩ β₂ ⊆ {b} := by
          intro a ha
          rw [Finset.mem_singleton]
          by_contra hab_ne
          have ha₁ := (Finset.mem_inter.mp ha).1
          have ha₂ := (Finset.mem_inter.mp ha).2
          have hpair : ∀ {u v : ℝ}, u ∈ β₁ → v ∈ β₂ → u ≠ v → ¬ (u < v) → False := by
            intro u v hu hv huv_ne hnotlt
            obtain ⟨_, x₁, hx₁J, hx₁min⟩ := Finset.mem_filter.mp hu
            obtain ⟨_, x₂, hx₂J, hx₂min⟩ := Finset.mem_filter.mp hv
            obtain ⟨hx₁_lo, hx₁_hi⟩ := hJ₁_sub x₁ hx₁J
            obtain ⟨hx₂_lo, hx₂_hi⟩ := hJ₂_sub x₂ hx₂J
            have huv : v < u := lt_of_le_of_ne (not_lt.mp hnotlt) (Ne.symm huv_ne)
            have hx₁_ge : (v + u) / 2 ≤ x₁ := by
              have h1 : u - x₁ ≤ |x₁ - u| := neg_sub x₁ u ▸ neg_le_abs (x₁ - u)
              have h2 : |x₁ - u| ≤ |x₁ - v| := hx₁min v (Finset.filter_subset _ _ hv)
              rcases le_total v x₁ with hvx | hxv
              · have h3 : |x₁ - v| = x₁ - v := abs_of_nonneg (sub_nonneg.mpr hvx)
                linarith
              · have h3 : |x₁ - v| = v - x₁ :=
                  neg_sub x₁ v ▸ abs_of_nonpos (sub_nonpos.mpr hxv)
                linarith
            have hx₂_le : x₂ ≤ (v + u) / 2 := by
              have h1 : x₂ - v ≤ |x₂ - v| := le_abs_self (x₂ - v)
              have h2 : |x₂ - v| ≤ |x₂ - u| := hx₂min u (Finset.filter_subset _ _ hu)
              rcases le_total x₂ u with hxu | hux
              · have h3 : |x₂ - u| = u - x₂ :=
                  neg_sub x₂ u ▸ abs_of_nonpos (sub_nonpos.mpr hxu)
                linarith
              · have h3 : |x₂ - u| = x₂ - u := abs_of_nonneg (sub_nonneg.mpr hux)
                linarith
            linarith
          rcases lt_or_gt_of_ne hab_ne with hab | hba
          · exact hpair hb₁ ha₂ (Ne.symm hab_ne) (not_lt.mpr hab.le)
          · exact hpair ha₁ hb₂ hab_ne (not_lt.mpr hba.le)
        have hinter_eq : β₁ ∩ β₂ = {b} :=
          Finset.Subset.antisymm hinter_sub
            (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hb₁, hb₂⟩))
        have hcard_sum1 : β₁.card + β₂.card ≤ n + 1 := by
          have hunion := Finset.card_union_add_card_inter β₁ β₂
          rw [hinter_eq, Finset.card_singleton] at hunion
          have hsub_u : (β₁ ∪ β₂).card ≤ n :=
            (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
              (Finset.filter_subset _ _))).trans hβ.2
          omega
        have h1 : 1 ≤ β₁.card := Finset.card_pos.mpr hβ₁_ne
        have h2 : 1 ≤ β₂.card := Finset.card_pos.mpr hβ₂_ne
        rcases le_total b (1 / 2 : ℝ) with hb_le | hb_ge
        · exact cantorDyadicFormula_le_realDistortion_le_half ih hn2 hβ hβ_ne
            hβ₁_ne hβ₂_ne h1 h2 hcard_sum1 hb₁ hb₂ hb_le
            (fun _ ha ↦ (Finset.mem_filter.mp ha).1) (fun _ ha ↦ (Finset.mem_filter.mp ha).1)
            (fun a ha ↦ by
              obtain ⟨_, x, hxJ, hmin⟩ := Finset.mem_filter.mp ha
              exact ⟨x, hJ₁_sub x hxJ, hmin⟩)
            (fun a ha ↦ by
              obtain ⟨_, x, hxJ, hmin⟩ := Finset.mem_filter.mp ha
              exact ⟨x, hJ₂_sub x hxJ, hmin⟩)
            hrestrict₁ hrestrict₂
        · let γ : Finset ℝ := β.image (fun a ↦ 1 - a)
          have hγ_adm : γ ∈ unconstrainedAdmissible n :=
            ⟨Finset.card_pos.mpr (hβ_ne.image _), Finset.card_image_le.trans hβ.2⟩
          let γ₁ : Finset ℝ := β₂.image (fun a ↦ 1 - a)
          let γ₂ : Finset ℝ := β₁.image (fun a ↦ 1 - a)
          have hinj : Function.Injective (fun a : ℝ ↦ 1 - a) := fun x y h ↦ by linarith
          have hγ₁_card : γ₁.card = β₂.card := Finset.card_image_of_injective _ hinj
          have hγ₂_card : γ₂.card = β₁.card := Finset.card_image_of_injective _ hinj
          rw [← realDistortion_image_one_sub β hβ_ne]
          refine cantorDyadicFormula_le_realDistortion_le_half ih hn2
            (γ := γ) (γ₁ := γ₁) (γ₂ := γ₂) (c := 1 - b)
            hγ_adm (hβ_ne.image _) (hβ₂_ne.image _) (hβ₁_ne.image _)
            (by omega) (by omega) (by omega)
            (Finset.mem_image_of_mem _ hb₂) (Finset.mem_image_of_mem _ hb₁) (by linarith)
            (fun _ ha ↦ by
              obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp ha
              exact Finset.mem_image_of_mem _ (Finset.filter_subset _ _ ha'))
            (fun _ ha ↦ by
              obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp ha
              exact Finset.mem_image_of_mem _ (Finset.filter_subset _ _ ha'))
            (fun _ ha ↦ by
              obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp ha
              obtain ⟨_, x, hxJ, hmin⟩ := Finset.mem_filter.mp ha'
              obtain ⟨hx_lo, hx_hi⟩ := hJ₂_sub x hxJ
              refine ⟨1 - x, ⟨by linarith, by linarith⟩, fun d hd ↦ ?_⟩
              obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
              have heq1 : |(1 - x) - (1 - a)| = |x - a| := by
                rw [show (1 - x) - (1 - a) = -(x - a) by ring, abs_neg]
              have heq2 : |(1 - x) - (1 - e)| = |x - e| := by
                rw [show (1 - x) - (1 - e) = -(x - e) by ring, abs_neg]
              rw [heq1, heq2]; exact hmin e he)
            (fun _ ha ↦ by
              obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp ha
              obtain ⟨_, x, hxJ, hmin⟩ := Finset.mem_filter.mp ha'
              obtain ⟨hx_lo, hx_hi⟩ := hJ₁_sub x hxJ
              refine ⟨1 - x, ⟨by linarith, by linarith⟩, fun d hd ↦ ?_⟩
              obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
              have heq1 : |(1 - x) - (1 - a)| = |x - a| := by
                rw [show (1 - x) - (1 - a) = -(x - a) by ring, abs_neg]
              have heq2 : |(1 - x) - (1 - e)| = |x - e| := by
                rw [show (1 - x) - (1 - e) = -(x - e) by ring, abs_neg]
              rw [heq1, heq2]; exact hmin e he)
            ?_ ?_
          · have himg_eq1 : γ₁.image (fun a ↦ 3 * a) =
                (β₂.image (fun a ↦ 3 * a - 2)).image (fun z ↦ 1 - z) := by
              ext z; simp only [γ₁, Finset.mem_image]
              constructor
              · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨3 * a - 2, ⟨a, ha, rfl⟩, by ring⟩
              · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨1 - a, ⟨a, ha, rfl⟩, by ring⟩
            have himg_eq2 : γ.image (fun a ↦ 3 * a) =
                (β.image (fun a ↦ 3 * a - 2)).image (fun z ↦ 1 - z) := by
              ext z; simp only [γ, Finset.mem_image]
              constructor
              · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨3 * a - 2, ⟨a, ha, rfl⟩, by ring⟩
              · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨1 - a, ⟨a, ha, rfl⟩, by ring⟩
            rw [himg_eq1, himg_eq2, realDistortion_image_one_sub _ (hβ₂_ne.image _),
              realDistortion_image_one_sub _ (hβ_ne.image _)]
            exact hrestrict₂
          · have himg_eq1 : γ₂.image (fun a ↦ 3 * a - 2) =
                (β₁.image (fun a ↦ 3 * a)).image (fun z ↦ 1 - z) := by
              ext z; simp only [γ₂, Finset.mem_image]
              constructor
              · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨3 * a, ⟨a, ha, rfl⟩, by ring⟩
              · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨1 - a, ⟨a, ha, rfl⟩, by ring⟩
            have himg_eq2 : γ.image (fun a ↦ 3 * a - 2) =
                (β.image (fun a ↦ 3 * a)).image (fun z ↦ 1 - z) := by
              ext z; simp only [γ, Finset.mem_image]
              constructor
              · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨3 * a, ⟨a, ha, rfl⟩, by ring⟩
              · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨1 - a, ⟨a, ha, rfl⟩, by ring⟩
            rw [himg_eq1, himg_eq2, realDistortion_image_one_sub _ (hβ₁_ne.image _),
              realDistortion_image_one_sub _ (hβ_ne.image _)]
            exact hrestrict₁

/-- Closed-form $n$th unconstrained quantization error of the Cantor probability distribution for
all $n \ge 1$. -/
theorem unconstrainedQuantizationError_eq_cantorDyadicFormula {n : ℕ} (hn : 1 ≤ n) :
    unconstrainedQuantizationError cantorProbMeasure n = cantorDyadicFormula n := by
  refine le_antisymm ?_ (le_unconstrainedQuantizationError hn
    fun _ hβ ↦ cantorDyadicFormula_le_realDistortion_strong n hn hβ)
  have hcard_pos : 0 < (cantorDyadicRefinements n).card := by
    rw [card_cantorDyadicRefinements]
    have hb := two_pow_cantorDyadicLevel_le_and_lt hn
    rw [pow_succ'] at hb
    exact Nat.choose_pos (by omega)
  obtain ⟨I, hI_ref⟩ := Finset.card_pos.mp hcard_pos
  have hβ_adm : cantorUnconstrainedCodebook n I ∈ unconstrainedAdmissible n := by
    rw [mem_unconstrainedAdmissible_iff, card_cantorUnconstrainedCodebook hn hI_ref]
    exact ⟨hn, le_rfl⟩
  calc unconstrainedQuantizationError cantorProbMeasure n
      ≤ realDistortion cantorProbMeasure (cantorUnconstrainedCodebook n I) :=
        unconstrainedQuantizationError_le_of_mem cantorProbMeasure hβ_adm
    _ = cantorDyadicFormula n := realDistortion_cantorUnconstrainedCodebook hn hI_ref

/-- For every $n \ge 1$ and $I \in \mathrm{cantorDyadicRefinements}\;n$, the dyadic refinement
codebook $U_n(\alpha_n(I))$ is an unconstrained optimal set of $n$-means for the Cantor
distribution. -/
theorem isUnconstrainedOptimalSet_cantorUnconstrainedCodebook {n : ℕ} (hn : 1 ≤ n)
    {I : Finset (List Bool)} (hI : I ∈ cantorDyadicRefinements n) :
    IsUnconstrainedOptimalSet cantorProbMeasure n (cantorUnconstrainedCodebook n I) := by
  rw [isUnconstrainedOptimalSet_iff, mem_unconstrainedAdmissible_iff,
    card_cantorUnconstrainedCodebook hn hI, realDistortion_cantorUnconstrainedCodebook hn hI,
    unconstrainedQuantizationError_eq_cantorDyadicFormula hn]
  exact ⟨⟨hn, le_rfl⟩, rfl⟩

/-- For every $n \ge 1$ and $I \in \mathrm{cantorDyadicRefinements}\;n$, the dyadic refinement
codebook $\alpha_n(I)$ is a constrained optimal set of $n$-points for the Cantor distribution
with respect to $(S_j)_{j \ge 1}$. -/
theorem isConstrainedOptimalSet_cantorConstrainedCodebook {n : ℕ} (hn : 1 ≤ n)
    {I : Finset (List Bool)} (hI : I ∈ cantorDyadicRefinements n) :
    IsConstrainedOptimalSet planarCantorMeasure cantorConstraintSeg n
      (cantorConstrainedCodebook n I) := by
  have hβ_sub : (↑(cantorUnconstrainedCodebook n I) : Set ℝ) ⊆ Set.Icc 0 1 := by
    intro y hy
    simp only [Finset.mem_coe, cantorUnconstrainedCodebook_def, Finset.mem_union,
      Finset.mem_image] at hy
    rcases hy with (⟨σ, _, rfl⟩ | ⟨σ, _, rfl⟩) | ⟨σ, _, rfl⟩ <;> exact cantorWordMean_mem_Icc _
  rw [cantorConstrainedCodebook_def, isConstrainedOptimalSet_image_inv_iff hn hβ_sub]
  exact isUnconstrainedOptimalSet_cantorUnconstrainedCodebook hn hI

/-- Exact additive decomposition $V_n(P) = V_n^{\mathrm{unconstrained}}(P) + A$ of the $n$th
constrained quantization error for every $n \ge 1$ and
$I \in \mathrm{cantorDyadicRefinements}\;n$. -/
theorem constrainedQuantizationError_eq_add_cantorOffsetTerm {n : ℕ} (hn : 1 ≤ n)
    {I : Finset (List Bool)} (hI : I ∈ cantorDyadicRefinements n) :
    constrainedQuantizationError planarCantorMeasure cantorConstraintSeg n =
      unconstrainedQuantizationError cantorProbMeasure n + cantorOffsetTerm n I := by
  rw [← (isConstrainedOptimalSet_cantorConstrainedCodebook hn hI).2,
    planarDistortion_cantorConstrainedCodebook hn hI,
    unconstrainedQuantizationError_eq_cantorDyadicFormula hn]

/-- Closed-form $n$th constrained quantization error
$V_n(P) = \mathrm{cantorDyadicFormula}(n) + A$ for every $n \ge 1$ and
$I \in \mathrm{cantorDyadicRefinements}\;n$. -/
theorem constrainedQuantizationError_eq_cantorDyadicFormula_add {n : ℕ} (hn : 1 ≤ n)
    {I : Finset (List Bool)} (hI : I ∈ cantorDyadicRefinements n) :
    constrainedQuantizationError planarCantorMeasure cantorConstraintSeg n =
      cantorDyadicFormula n + cantorOffsetTerm n I := by
  rw [constrainedQuantizationError_eq_add_cantorOffsetTerm hn hI,
    unconstrainedQuantizationError_eq_cantorDyadicFormula hn]

/-- At dyadic levels $n = 2^k$ ($k \in \mathbb{N}$),
$\alpha_{2^k}(\emptyset) = \{ U_{2^k}^{-1}(a(\sigma)) : \sigma \in \{0, 1\}^k \}$ is a constrained
optimal set of $2^k$-points. -/
theorem isConstrainedOptimalSet_two_pow (k : ℕ) :
    IsConstrainedOptimalSet planarCantorMeasure cantorConstraintSeg (2 ^ k)
      (cantorConstrainedCodebook (2 ^ k) ∅) :=
  isConstrainedOptimalSet_cantorConstrainedCodebook Nat.one_le_two_pow
    (mem_cantorDyadicRefinements_iff.mpr ⟨Finset.empty_subset _, by simp⟩)

/-- Closed-form $2^k$-th constrained quantization error for all $k \in \mathbb{N}$:
$V_{2^k}(P) = \frac{1}{16}\left(2^{3 - 2k} + 2^{3 - k} + 9^{-k} + 3\right)$. -/
theorem constrainedQuantizationError_two_pow (k : ℕ) :
    constrainedQuantizationError planarCantorMeasure cantorConstraintSeg (2 ^ k) =
      (1 / 16 : ℝ) *
        ((2 : ℝ) ^ (3 - 2 * (k : ℤ)) + (2 : ℝ) ^ (3 - (k : ℤ)) + (9 : ℝ) ^ (-(k : ℤ)) + 3) := by
  have hI : (∅ : Finset (List Bool)) ∈ cantorDyadicRefinements (2 ^ k) :=
    mem_cantorDyadicRefinements_iff.mpr ⟨Finset.empty_subset _, by simp⟩
  rw [constrainedQuantizationError_eq_cantorDyadicFormula_add Nat.one_le_two_pow hI,
    cantorDyadicFormula_def, cantorDyadicLevel_two_pow, cantorVariance_eq,
    cantorOffsetTerm_two_pow k]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h9pos : (0 : ℝ) < (9 : ℝ) ^ k := by positivity
  have h4eq : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h18eq : (18 : ℝ) ^ k = (2 : ℝ) ^ k * (9 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have hz1 : (2 : ℝ) ^ (3 - 2 * (k : ℤ)) = 8 / ((2 : ℝ) ^ k) ^ 2 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast,
      show (2 : ℤ) * (k : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      mul_comm 2 k, pow_mul]; norm_num
  have hz2 : (2 : ℝ) ^ (3 - (k : ℤ)) = 8 / (2 : ℝ) ^ k := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast,
      zpow_natCast]; norm_num
  have hz3 : (9 : ℝ) ^ (-(k : ℤ)) = 1 / (9 : ℝ) ^ k := by
    rw [zpow_neg, zpow_natCast, one_div]
  rw [hz1, hz2, hz3, h4eq, h18eq]
  push_cast; field_simp [h2pos.ne', h9pos.ne']; simp only [← pow_mul, mul_comm k 2]; ring

end UnconstrainedAndConstrainedOptimalSets

end Papers.arxiv_2401_01958
