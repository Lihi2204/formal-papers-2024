module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Tracking the Mean of
   a Piecewise Stationary Sequence", arXiv:2404.02266, https://arxiv.org/abs/2404.02266.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Notation
public import Papers.arxiv_2404_02266.Defs

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Probability.Moments.SubGaussian

/-!
# Concentration Inequalities and Conditioning Helpers

This module establishes the two concentration inequalities of Lemma 1 and
finite-partition conditioning lemmas for independent reward and sampling sequences:

- `Papers.arxiv_2404_02266.lemma1a_finset` and `Papers.arxiv_2404_02266.lemma1a`:
  two-sided multiplicative Chernoff inequality (Eq. (2.3)) for sums of independent
  Bernoulli random variables.
- `Papers.arxiv_2404_02266.lemma1b`: relative Hoeffding deviation bound (Eq. (2.4))
  for positively weighted sums of independent `[0, 1]`-valued random variables.
- `Papers.arxiv_2404_02266.measurableSet_samplingSet_eq` and
  `Papers.arxiv_2404_02266.cond_samplingSet_spec`: conditioning on a fixed realization
  `\mathcal{E}(t) = S` preserves mutual independence and marginal expectations of `{X_j}` while
  fixing `samplingTime` almost surely.

## Source correspondence

- `mean_track_sub.tex` (`arXiv:2404.02266v1`):
  - Section 2, Lemma 1, parts (a) (Eq. (2.3)) and (b) (Eq. (2.4)).
  - Section 3: conditional probability measure `\mathbb{P}_\omega` given the
    sampling realization.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2404_02266

/-! ### Lemma 1: Multiplicative Chernoff and Relative Hoeffding Inequalities -/

section Lemma1

/-- Subset-indexed multiplicative Chernoff inequality (`\ref{conc_est_f}`): for mutually
independent Bernoulli random variables `{W_j}_{j ∈ I}` and `0 < ε ≤ 1 / 2`,
`ℙ(|∑_{j ∈ I} W_j - 𝔼[∑_{j ∈ I} W_j]| ≥ ε 𝔼[∑_{j ∈ I} W_j]) ≤
  2 exp(-(ε^2 / 4) 𝔼[∑_{j ∈ I} W_j])`. -/
theorem lemma1a_finset {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {I : Finset ℕ} {W : ℕ → Ω → ℝ}
    (hW_meas : ∀ j ∈ I, Measurable (W j))
    (hW_indep : iIndepFun (fun j : I ↦ W j.1) ℙ)
    (hW_bern : ∀ j ∈ I, ∀ ω, W j ω = 0 ∨ W j ω = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    (ℙ : Measure Ω).real {ω | ε * (∫ ω', ∑ j ∈ I, W j ω' ∂ℙ) ≤
        |(∑ j ∈ I, W j ω) - (∫ ω', ∑ j ∈ I, W j ω' ∂ℙ)|} ≤
      2 * Real.exp (-(ε ^ 2 / 4) * (∫ ω', ∑ j ∈ I, W j ω' ∂ℙ)) := by
  let X' : I → Ω → ℝ := fun j ω ↦ W j.1 ω
  have hX : ∀ j ∈ (Finset.univ : Finset I), AEMeasurable (X' j) ℙ :=
    fun j _ ↦ (hW_meas j.1 j.2).aemeasurable
  have h01 : ∀ j ∈ (Finset.univ : Finset I), ∀ᵐ ω ∂ℙ, X' j ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro j _
    refine ae_of_all _ fun ω ↦ ?_
    rcases hW_bern j.1 j.2 ω with h0 | h1
    · simp [X', h0]
    · simp [X', h1]
  have hint_each : ∀ j ∈ (Finset.univ : Finset I), Integrable (X' j) ℙ :=
    fun j hj ↦ Integrable.of_mem_Icc 0 1 (hX j hj) (h01 j hj)
  set m : ℝ := ∑ j : I, ℙ[X' j]
  have hm_eq : (∫ ω', ∑ j ∈ I, W j ω' ∂ℙ) = m := by
    have hcongr : (fun ω' ↦ ∑ j ∈ I, W j ω') = (fun ω' ↦ ∑ j : I, X' j ω') := by
      ext ω'
      exact (Finset.sum_coe_sort I (fun j ↦ W j ω')).symm
    rw [hcongr, integral_finsetSum Finset.univ hint_each]
  have hm_nn : 0 ≤ m := by
    refine Finset.sum_nonneg fun j _ ↦ integral_nonneg_of_ae ?_
    exact (h01 j (Finset.mem_univ j)).mono fun _ hω ↦ hω.1
  have h_upper : (ℙ : Measure Ω).real {ω | (1 + ε) * m ≤ ∑ j : I, X' j ω} ≤
      Real.exp (-(ε ^ 2 / 4) * m) := by
    have h1 := hW_indep.measureReal_sum_ge_one_add_mul_le_exp_div_three hX h01 hε0.le (by linarith)
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hnonneg : 0 ≤ m * ε ^ 2 := by positivity
    linarith
  have h_lower : (ℙ : Measure Ω).real {ω | ∑ j : I, X' j ω ≤ (1 - ε) * m} ≤
      Real.exp (-(ε ^ 2 / 4) * m) := by
    have h1 := hW_indep.measureReal_sum_le_one_sub_mul_le_exp hX h01 hε0.le
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hnonneg : 0 ≤ m * ε ^ 2 := by positivity
    linarith
  have hsub : {ω | ε * m ≤ |(∑ j : I, X' j ω) - m|} ⊆
      {ω | (1 + ε) * m ≤ ∑ j : I, X' j ω} ∪ {ω | ∑ j : I, X' j ω ≤ (1 - ε) * m} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs'.mp hω with hneg | hpos
    · right; linarith
    · left; linarith
  have hsum_eq : ∀ ω, (∑ j ∈ I, W j ω) = (∑ j : I, X' j ω) :=
    fun ω ↦ (Finset.sum_coe_sort I (fun j ↦ W j ω)).symm
  simp_rw [hm_eq, hsum_eq]
  calc
    (ℙ : Measure Ω).real {ω | ε * m ≤ |(∑ j : I, X' j ω) - m|}
      ≤ (ℙ : Measure Ω).real ({ω | (1 + ε) * m ≤ ∑ j : I, X' j ω} ∪
          {ω | ∑ j : I, X' j ω ≤ (1 - ε) * m}) := measureReal_mono hsub
    _ ≤ (ℙ : Measure Ω).real {ω | (1 + ε) * m ≤ ∑ j : I, X' j ω} +
          (ℙ : Measure Ω).real {ω | ∑ j : I, X' j ω ≤ (1 - ε) * m} := measureReal_union_le _ _
    _ ≤ Real.exp (-(ε ^ 2 / 4) * m) + Real.exp (-(ε ^ 2 / 4) * m) := add_le_add h_upper h_lower
    _ = 2 * Real.exp (-(ε ^ 2 / 4) * m) := by ring

/-- Lemma 1(a) (`\label{lemmax}(a)`, `\ref{conc_est_f}`): for independent Bernoulli random
variables `{W_j}_{1 ≤ j ≤ r}` with `ℙ(W_j = 1) = 1 - ℙ(W_j = 0) > 0` and `0 < ε ≤ 1 / 2`,
`ℙ(|S_r - 𝔼S_r| ≥ ε 𝔼S_r) ≤ 2 exp(-(ε^2 / 4) 𝔼S_r)`. -/
theorem lemma1a {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (r : ℕ) {W : ℕ → Ω → ℝ}
    (hW_meas : ∀ j ∈ Finset.Icc 1 r, Measurable (W j))
    (hW_indep : iIndepFun (fun j : Fin r ↦ W (j.1 + 1)) ℙ)
    (hW_bern : ∀ j ∈ Finset.Icc 1 r, ∀ ω, W j ω = 0 ∨ W j ω = 1)
    (_hW_pos : ∀ j ∈ Finset.Icc 1 r, 0 < (ℙ : Measure Ω).real {ω | W j ω = 1})
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    (ℙ : Measure Ω).real {ω | ε * (∫ ω', ∑ j ∈ Finset.Icc 1 r, W j ω' ∂ℙ) ≤
        |(∑ j ∈ Finset.Icc 1 r, W j ω) - (∫ ω', ∑ j ∈ Finset.Icc 1 r, W j ω' ∂ℙ)|} ≤
      2 * Real.exp (-(ε ^ 2 / 4) * (∫ ω', ∑ j ∈ Finset.Icc 1 r, W j ω' ∂ℙ)) := by
  let f : Finset.Icc 1 r → Fin r := fun j ↦
    ⟨j.1 - 1, by have hj := Finset.mem_Icc.mp j.2; omega⟩
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    have h1 := Finset.mem_Icc.mp j₁.2
    have h2 := Finset.mem_Icc.mp j₂.2
    have hval : j₁.1 - 1 = j₂.1 - 1 := Fin.mk.inj_iff.mp heq
    exact Subtype.ext (by omega)
  have hcomp : (fun j : Fin r ↦ W (j.1 + 1)) ∘ f = fun j : Finset.Icc 1 r ↦ W j.1 := by
    ext j
    have hj := Finset.mem_Icc.mp j.2
    simp only [Function.comp_apply, f]
    congr 1
    omega
  have hindep_Icc : iIndepFun (fun j : Finset.Icc 1 r ↦ W j.1) ℙ := by
    rw [← hcomp]
    exact iIndepFun.precomp (g := f) hf_inj hW_indep
  exact lemma1a_finset hW_meas hindep_Icc hW_bern hε0 hε1

/-- Subset-indexed relative Hoeffding deviation bound (`\ref{conc_mom_f}`): for independent
random variables `{U_j}_{j ∈ I}` with `0 ≤ U_j ≤ 1` and weights `λ_j > 0`, setting
`V_I = ∑_{j ∈ I} λ_j U_j`, for every `ε > 0` we have
`ℙ(|V_I - 𝔼V_I| ≥ ε 𝔼V_I) ≤ 2 exp(-(ε^2 (𝔼V_I)^2) / ∑_{j ∈ I} λ_j^2)`. -/
theorem lemma1b_finset {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {I : Finset ℕ} {U : ℕ → Ω → ℝ} {lam : ℕ → ℝ}
    (hU_meas : ∀ j ∈ I, Measurable (U j))
    (hU_indep : iIndepFun (fun j : I ↦ U j.1) ℙ)
    (hU_bounds : ∀ j ∈ I, ∀ ω, 0 ≤ U j ω ∧ U j ω ≤ 1)
    (hlam : ∀ j ∈ I, 0 < lam j)
    {ε : ℝ} (hε : 0 < ε) :
    (ℙ : Measure Ω).real {ω | ε * (∫ ω', ∑ j ∈ I, lam j * U j ω' ∂ℙ) ≤
        |(∑ j ∈ I, lam j * U j ω) -
          (∫ ω', ∑ j ∈ I, lam j * U j ω' ∂ℙ)|} ≤
      2 * Real.exp (-(ε ^ 2 * (∫ ω', ∑ j ∈ I, lam j * U j ω' ∂ℙ) ^ 2) /
        ∑ j ∈ I, lam j ^ 2) := by
  let Z' : I → Ω → ℝ := fun j ω ↦
    lam j.1 * U j.1 ω - ℙ[fun ω' ↦ lam j.1 * U j.1 ω']
  let c : I → ℝ≥0 := fun j ↦ (⟨lam j.1 ^ 2 / 4, by positivity⟩ : ℝ≥0)
  have hZ_indep : iIndepFun Z' ℙ := by
    convert hU_indep.comp (fun j u ↦ lam j.1 * u - ℙ[fun ω' ↦ lam j.1 * U j.1 ω'])
      (fun j ↦ (measurable_const.mul measurable_id).sub measurable_const)
    funext ω
    rfl
  have hZ_subG : ∀ j ∈ (Finset.univ : Finset I), HasSubgaussianMGF (Z' j) (c j) ℙ := by
    intro j _
    have hmem : ∀ᵐ ω ∂ℙ, lam j.1 * U j.1 ω ∈ Set.Icc (0 : ℝ) (lam j.1) := by
      refine ae_of_all _ fun ω ↦ ?_
      obtain ⟨h0, h1⟩ := hU_bounds j.1 j.2 ω
      have hl := (hlam j.1 j.2).le
      exact ⟨mul_nonneg hl h0, mul_le_of_le_one_right hl h1⟩
    have hsg := hasSubgaussianMGF_of_mem_Icc
      ((hU_meas j.1 j.2).const_mul (lam j.1)).aemeasurable hmem
    have hc_eq : (‖lam j.1 - 0‖₊ / 2) ^ 2 = c j := by
      ext
      have hc_val : NNReal.toReal (c j) = lam j.1 ^ 2 / 4 := rfl
      rw [hc_val]
      simp only [sub_zero, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat]
      rw [Real.norm_of_nonneg (hlam j.1 j.2).le]
      ring
    rwa [hc_eq] at hsg
  have hZ_neg_indep : iIndepFun (fun j : I ↦ -Z' j) ℙ := by
    convert hZ_indep.comp (fun _ u ↦ -u) (fun _ ↦ measurable_neg)
    funext ω
    rfl
  have hZ_neg_subG : ∀ j ∈ (Finset.univ : Finset I), HasSubgaussianMGF (-Z' j) (c j) ℙ :=
    fun j hj ↦ (hZ_subG j hj).neg
  have hint_each : ∀ j : I, Integrable (fun ω' ↦ lam j.1 * U j.1 ω') ℙ := by
    intro j
    refine Integrable.of_mem_Icc 0 (lam j.1)
      ((hU_meas j.1 j.2).const_mul (lam j.1)).aemeasurable (ae_of_all _ fun ω ↦ ?_)
    obtain ⟨h0, h1⟩ := hU_bounds j.1 j.2 ω
    exact ⟨mul_nonneg (hlam j.1 j.2).le h0, mul_le_of_le_one_right (hlam j.1 j.2).le h1⟩
  set μV : ℝ := ∫ ω', ∑ j ∈ I, lam j * U j ω' ∂ℙ
  have hμV_eq : μV = ∑ j : I, ℙ[fun ω' ↦ lam j.1 * U j.1 ω'] := by
    have hcongr : (fun ω' ↦ ∑ j ∈ I, lam j * U j ω') =
        (fun ω' ↦ ∑ j ∈ I.attach, lam j.1 * U j.1 ω') := by
      ext ω'
      exact (Finset.sum_attach I (fun j ↦ lam j * U j ω')).symm
    calc
      μV = ∫ ω', ∑ j ∈ I.attach, lam j.1 * U j.1 ω' ∂ℙ := by dsimp [μV]; rw [hcongr]
      _ = ∑ j ∈ I.attach, ℙ[fun ω' ↦ lam j.1 * U j.1 ω'] :=
        integral_finsetSum I.attach (fun j _ ↦ hint_each j)
      _ = ∑ j : I, ℙ[fun ω' ↦ lam j.1 * U j.1 ω'] := by
        dsimp only
        exact (Finset.sum_attach I (fun j ↦ ∫ x : Ω, lam j * U j x ∂ℙ)).trans
          (Finset.sum_coe_sort I (fun j ↦ ∫ x : Ω, lam j * U j x ∂ℙ)).symm
  have hμV_nn : 0 ≤ μV := by
    refine integral_nonneg fun ω' ↦ Finset.sum_nonneg fun j hj ↦ ?_
    exact mul_nonneg (hlam j hj).le (hU_bounds j hj ω').1
  have hsum_Z : ∀ ω, (∑ j : I, Z' j ω) = (∑ j ∈ I, lam j * U j ω) - μV := by
    intro ω
    simp only [Z', Finset.sum_sub_distrib, ← hμV_eq]
    rw [Finset.sum_coe_sort I (fun j ↦ lam j * U j ω)]
  have hsum_neg_Z : ∀ ω, (∑ j : I, (-Z' j) ω) = -((∑ j ∈ I, lam j * U j ω) - μV) := by
    intro ω
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, hsum_Z ω]
  have hden_eq : (2 * ((∑ j ∈ (Finset.univ : Finset I), c j : ℝ≥0) : ℝ)) =
      (1 / 2) * ∑ j ∈ I, lam j ^ 2 := by
    have hsum_c : ((∑ j ∈ (Finset.univ : Finset I), c j : ℝ≥0) : ℝ) =
        (1 / 4) * ∑ j ∈ I, lam j ^ 2 := by
      rw [NNReal.coe_sum]
      trans ∑ j : I, lam j.1 ^ 2 / 4
      · exact Finset.sum_congr rfl fun j _ ↦ rfl
      · rw [← Finset.sum_div, Finset.sum_coe_sort I (fun j ↦ lam j ^ 2)]
        ring
    rw [hsum_c]
    ring
  have hrate_le : -(ε * μV) ^ 2 / (2 * ((∑ j ∈ (Finset.univ : Finset I), c j : ℝ≥0) : ℝ)) ≤
      -(ε ^ 2 * μV ^ 2) / ∑ j ∈ I, lam j ^ 2 := by
    rw [hden_eq]
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun j _ ↦ sq_nonneg (lam j)) with hS0 | hS_pos
    · rw [← hS0]
      simp
    · have hhalf_pos : 0 < (1 / 2 : ℝ) * ∑ j ∈ I, lam j ^ 2 := by positivity
      rw [div_le_div_iff₀ hhalf_pos hS_pos]
      have hnonneg : 0 ≤ ε ^ 2 * μV ^ 2 * ∑ j ∈ I, lam j ^ 2 := by positivity
      linarith
  have h_pos_tail : (ℙ : Measure Ω).real {ω | ε * μV ≤ (∑ j ∈ I, lam j * U j ω) - μV} ≤
      Real.exp (-(ε ^ 2 * μV ^ 2) / ∑ j ∈ I, lam j ^ 2) := by
    have h1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_indep hZ_subG
      (mul_nonneg hε.le hμV_nn)
    simp_rw [hsum_Z] at h1
    exact h1.trans (Real.exp_le_exp.mpr hrate_le)
  have h_neg_tail : (ℙ : Measure Ω).real {ω | ε * μV ≤ -((∑ j ∈ I, lam j * U j ω) - μV)} ≤
      Real.exp (-(ε ^ 2 * μV ^ 2) / ∑ j ∈ I, lam j ^ 2) := by
    have h1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_neg_indep hZ_neg_subG
      (mul_nonneg hε.le hμV_nn)
    simp_rw [hsum_neg_Z] at h1
    exact h1.trans (Real.exp_le_exp.mpr hrate_le)
  have hsub : {ω | ε * μV ≤ |(∑ j ∈ I, lam j * U j ω) - μV|} ⊆
      {ω | ε * μV ≤ (∑ j ∈ I, lam j * U j ω) - μV} ∪
        {ω | ε * μV ≤ -((∑ j ∈ I, lam j * U j ω) - μV)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs'.mp hω with hneg | hpos
    · right; linarith
    · left; linarith
  calc
    (ℙ : Measure Ω).real {ω | ε * μV ≤ |(∑ j ∈ I, lam j * U j ω) - μV|}
      ≤ (ℙ : Measure Ω).real ({ω | ε * μV ≤ (∑ j ∈ I, lam j * U j ω) - μV} ∪
          {ω | ε * μV ≤ -((∑ j ∈ I, lam j * U j ω) - μV)}) := measureReal_mono hsub
    _ ≤ (ℙ : Measure Ω).real {ω | ε * μV ≤ (∑ j ∈ I, lam j * U j ω) - μV} +
          (ℙ : Measure Ω).real {ω | ε * μV ≤ -((∑ j ∈ I, lam j * U j ω) - μV)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-(ε ^ 2 * μV ^ 2) / ∑ j ∈ I, lam j ^ 2) +
          Real.exp (-(ε ^ 2 * μV ^ 2) / ∑ j ∈ I, lam j ^ 2) :=
        add_le_add h_pos_tail h_neg_tail
    _ = 2 * Real.exp (-(ε ^ 2 * μV ^ 2) / ∑ j ∈ I, lam j ^ 2) := by ring

/-- Lemma 1(b) (`\label{lemmax}(b)`, `\ref{conc_mom_f}`): for independent random variables
`{U_j}_{1 ≤ j ≤ r}` with `0 ≤ U_j ≤ 1` and weights `λ_j > 0`, setting `V_r = ∑_{j=1}^r λ_j U_j`,
for every `ε > 0` we have
`ℙ(|V_r - 𝔼V_r| ≥ ε 𝔼V_r) ≤ 2 exp(-(ε^2 (𝔼V_r)^2) / ∑_{j=1}^r λ_j^2)`. -/
theorem lemma1b {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (r : ℕ) {U : ℕ → Ω → ℝ} {lam : ℕ → ℝ}
    (hU_meas : ∀ j ∈ Finset.Icc 1 r, Measurable (U j))
    (hU_indep : iIndepFun (fun j : Fin r ↦ U (j.1 + 1)) ℙ)
    (hU_bounds : ∀ j ∈ Finset.Icc 1 r, ∀ ω, 0 ≤ U j ω ∧ U j ω ≤ 1)
    (hlam : ∀ j ∈ Finset.Icc 1 r, 0 < lam j)
    {ε : ℝ} (hε : 0 < ε) :
    (ℙ : Measure Ω).real {ω | ε * (∫ ω', ∑ j ∈ Finset.Icc 1 r, lam j * U j ω' ∂ℙ) ≤
        |(∑ j ∈ Finset.Icc 1 r, lam j * U j ω) -
          (∫ ω', ∑ j ∈ Finset.Icc 1 r, lam j * U j ω' ∂ℙ)|} ≤
      2 * Real.exp (-(ε ^ 2 * (∫ ω', ∑ j ∈ Finset.Icc 1 r, lam j * U j ω' ∂ℙ) ^ 2) /
        ∑ j ∈ Finset.Icc 1 r, lam j ^ 2) := by
  let f : Finset.Icc 1 r → Fin r := fun j ↦
    ⟨j.1 - 1, by have hj := Finset.mem_Icc.mp j.2; omega⟩
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    have h1 := Finset.mem_Icc.mp j₁.2
    have h2 := Finset.mem_Icc.mp j₂.2
    have hval : j₁.1 - 1 = j₂.1 - 1 := Fin.mk.inj_iff.mp heq
    exact Subtype.ext (by omega)
  have hcomp : (fun j : Fin r ↦ U (j.1 + 1)) ∘ f = fun j : Finset.Icc 1 r ↦ U j.1 := by
    ext j
    have hj := Finset.mem_Icc.mp j.2
    simp only [Function.comp_apply, f]
    congr 1
    omega
  have hindep_Icc : iIndepFun (fun j : Finset.Icc 1 r ↦ U j.1) ℙ := by
    rw [← hcomp]
    exact iIndepFun.precomp (g := f) hf_inj hU_indep
  exact lemma1b_finset hU_meas hindep_Icc hU_bounds hlam hε

end Lemma1

/-! ### Conditioning on the Sampling Realization -/

section Conditioning

/-- For any finite subset `S`, the event `{ω | samplingSet t Z ω = S}` is measurable with
respect to `MeasurableSpace.comap (fun ω (j : Fin t) ↦ Z (j.1 + 1) ω) inferInstance`. -/
theorem measurableSet_comap_samplingSet_eq (t : ℕ) {Ω : Type*}
    (Z : ℕ → Ω → ℝ) (S : Finset ℕ) :
    MeasurableSet[MeasurableSpace.comap (fun ω (j : Fin t) ↦ Z (j.1 + 1) ω) inferInstance]
      {ω | samplingSet t Z ω = S} := by
  let Φ : Ω → (Fin t → ℝ) := fun ω j ↦ Z (j.1 + 1) ω
  have hΦ : Measurable[MeasurableSpace.comap Φ inferInstance] Φ := comap_measurable Φ
  by_cases hsub : S ⊆ Finset.Icc 1 t
  · have heq : {ω | samplingSet t Z ω = S} =
        Φ ⁻¹' (⋂ j : Fin t, if j.1 + 1 ∈ S then {z : Fin t → ℝ | z j = 1}
          else {z : Fin t → ℝ | z j ≠ 1}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iInter, Finset.ext_iff,
        mem_samplingSet]
      constructor
      · intro h j
        obtain ⟨hj1, hjt⟩ := Finset.mem_Icc.mp (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ :
          j.1 + 1 ∈ Finset.Icc 1 t)
        by_cases hjS : j.1 + 1 ∈ S
        · rw [ite_eq_left hjS]
          exact ((h (j.1 + 1)).mpr hjS).2.2
        · rw [ite_eq_right hjS]
          intro h1
          exact hjS ((h (j.1 + 1)).mp ⟨hj1, hjt, h1⟩)
      · intro h k
        constructor
        · rintro ⟨hk1, hkt, hkZ⟩
          have hk_lt : k - 1 < t := by omega
          have hk' := h ⟨k - 1, hk_lt⟩
          have hk_eq : (⟨k - 1, hk_lt⟩ : Fin t).1 + 1 = k := by simp; omega
          have hΦ_eq : Φ ω ⟨k - 1, hk_lt⟩ = Z k ω := by simp [Φ, hk_eq]
          rw [← hΦ_eq] at hkZ
          rw [hk_eq] at hk'
          by_contra hkS
          rw [ite_eq_right hkS] at hk'
          exact hk' hkZ
        · intro hkS
          obtain ⟨hk1, hkt⟩ := Finset.mem_Icc.mp (hsub hkS)
          have hk_lt : k - 1 < t := by omega
          have hk' := h ⟨k - 1, hk_lt⟩
          have hk_eq : (⟨k - 1, hk_lt⟩ : Fin t).1 + 1 = k := by simp; omega
          have hΦ_eq : Φ ω ⟨k - 1, hk_lt⟩ = Z k ω := by simp [Φ, hk_eq]
          rw [hk_eq, ite_eq_left hkS] at hk'
          exact ⟨hk1, hkt, hΦ_eq ▸ hk'⟩
    rw [heq]
    refine hΦ (MeasurableSet.iInter fun j ↦ ?_)
    by_cases hjS : j.1 + 1 ∈ S
    · rw [ite_eq_left hjS]
      exact (measurable_pi_apply j) (measurableSet_singleton 1)
    · rw [ite_eq_right hjS]
      exact ((measurable_pi_apply j) (measurableSet_singleton 1)).compl
  · have hempty : {ω | samplingSet t Z ω = S} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      apply hsub
      rw [← h]
      exact samplingSet_subset
    rw [hempty]
    exact @MeasurableSet.empty Ω (MeasurableSpace.comap Φ inferInstance)

theorem measurableSet_samplingSet_eq (t : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ j ∈ Finset.Icc 1 t, Measurable (Z j)) (S : Finset ℕ) :
    MeasurableSet {ω | samplingSet t Z ω = S} := by
  have hle : MeasurableSpace.comap (fun ω (j : Fin t) ↦ Z (j.1 + 1) ω) inferInstance ≤
      (inferInstance : MeasurableSpace Ω) := by
    refine Measurable.comap_le (measurable_pi_iff.mpr fun j ↦ ?_)
    exact hZ_meas (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  exact hle _ (measurableSet_comap_samplingSet_eq t Z S)

/-- Conditioning on `A = {ω | samplingSet t Z ω = S}` (when `ℙ A ≠ 0`) produces a probability
measure `ℙ[| A]` under which:
1. `{X_j}_{1 ≤ j ≤ t}` remains mutually independent;
2. `∫ ω, X j ω ∂(ℙ[| A]) = ∫ ω, X j ω ∂ℙ` for all `1 ≤ j ≤ t`;
3. `samplingSet t Z ω = S` holds `ℙ[| A]`-almost everywhere. -/
theorem cond_samplingSet_spec {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (t : ℕ) {X Z : ℕ → Ω → ℝ}
    (hX_meas : ∀ j ∈ Finset.Icc 1 t, Measurable (X j))
    (hZ_meas : ∀ j ∈ Finset.Icc 1 t, Measurable (Z j))
    (hXZ_indep : iIndepFun
      (Sum.elim (fun j : Fin t ↦ X (j.1 + 1)) (fun j : Fin t ↦ Z (j.1 + 1))) ℙ)
    (S : Finset ℕ) (hA_pos : (ℙ : Measure Ω) {ω | samplingSet t Z ω = S} ≠ 0) :
    let A := {ω | samplingSet t Z ω = S}
    let μS := (ℙ : Measure Ω)[| A]
    IsProbabilityMeasure μS ∧
      iIndepFun (fun j : Fin t ↦ X (j.1 + 1)) μS ∧
      (∀ j ∈ Finset.Icc 1 t, ∫ ω, X j ω ∂μS = ∫ ω, X j ω ∂ℙ) ∧
      (∀ᵐ ω ∂μS, samplingSet t Z ω = S) := by
  intro A μS
  have hprob : IsProbabilityMeasure μS := cond_isProbabilityMeasure hA_pos
  have hA_meas : MeasurableSet A := measurableSet_samplingSet_eq t hZ_meas S
  let ΦX : Ω → (Fin t → ℝ) := fun ω j ↦ X (j.1 + 1) ω
  let ΦZ : Ω → (Fin t → ℝ) := fun ω j ↦ Z (j.1 + 1) ω
  have hindep_mXZ : Indep (MeasurableSpace.comap ΦX inferInstance)
      (MeasurableSpace.comap ΦZ inferInstance) ℙ := by
    let fXZ : Fin t ⊕ Fin t → Ω → ℝ :=
      Sum.elim (fun j : Fin t ↦ X (j.1 + 1)) (fun j : Fin t ↦ Z (j.1 + 1))
    have hfXZ_meas : ∀ i : Fin t ⊕ Fin t, Measurable (fXZ i) := by
      rintro (j | j)
      · exact hX_meas (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      · exact hZ_meas (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    let SX : Finset (Fin t ⊕ Fin t) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    let SZ : Finset (Fin t ⊕ Fin t) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    have hdisj : Disjoint SX SZ := by
      rw [Finset.disjoint_left]
      simp [SX, SZ]
    have hind_fun : IndepFun (fun ω (i : SX) ↦ fXZ i ω) (fun ω (i : SZ) ↦ fXZ i ω) ℙ :=
      hXZ_indep.indepFun_finset SX SZ hdisj hfXZ_meas
    let gX : (SX → ℝ) → (Fin t → ℝ) := fun u j ↦
      u ⟨Sum.inl j, Finset.mem_map_of_mem _ (Finset.mem_univ j)⟩
    let gZ : (SZ → ℝ) → (Fin t → ℝ) := fun u j ↦
      u ⟨Sum.inr j, Finset.mem_map_of_mem _ (Finset.mem_univ j)⟩
    have hgX : Measurable gX := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _
    have hgZ : Measurable gZ := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _
    exact hind_fun.comp hgX hgZ
  have hA_mZ : MeasurableSet[MeasurableSpace.comap ΦZ inferInstance] A :=
    measurableSet_comap_samplingSet_eq t Z S
  have hμS_eq : ∀ B : Set Ω, MeasurableSet[MeasurableSpace.comap ΦX inferInstance] B →
      μS B = (ℙ : Measure Ω) B := by
    intro B hB
    have hBA : (ℙ : Measure Ω) (B ∩ A) = (ℙ : Measure Ω) B * (ℙ : Measure Ω) A := by
      simpa using hindep_mXZ B A hB hA_mZ
    rw [cond_apply hA_meas, Set.inter_comm, hBA, mul_comm ((ℙ : Measure Ω) B) ((ℙ : Measure Ω) A),
      ← mul_assoc, ENNReal.inv_mul_cancel hA_pos (measure_ne_top ℙ A), one_mul]
  refine ⟨hprob, ?_, ?_, ?_⟩
  · rw [iIndepFun_iff]
    intro s sets hsets
    have hX_orig : iIndepFun (fun j : Fin t ↦ X (j.1 + 1)) ℙ :=
      iIndepFun.precomp (g := Sum.inl) Sum.inl_injective hXZ_indep
    rw [iIndepFun_iff] at hX_orig
    have hmX_mem : ∀ j ∈ s, MeasurableSet[MeasurableSpace.comap ΦX inferInstance] (sets j) := by
      intro j hj
      rcases hsets j hj with ⟨E, hE, hEq⟩
      exact ⟨(fun f : Fin t → ℝ ↦ f j) ⁻¹' E, (measurable_pi_apply j) hE, hEq⟩
    have hmX_inter : MeasurableSet[MeasurableSpace.comap ΦX inferInstance] (⋂ j ∈ s, sets j) :=
      MeasurableSet.biInter (Finset.countable_toSet s) hmX_mem
    rw [hμS_eq _ hmX_inter]
    rw [Finset.prod_congr rfl fun j hj ↦ hμS_eq _ (hmX_mem j hj)]
    exact hX_orig s hsets
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjt⟩
    have hj_lt : j - 1 < t := by omega
    have hj_eq : (⟨j - 1, hj_lt⟩ : Fin t).1 + 1 = j := by simp; omega
    have hmap_eq : μS.map (X j) = (ℙ : Measure Ω).map (X j) := by
      ext E hE
      rw [Measure.map_apply (hX_meas j hj) hE, Measure.map_apply (hX_meas j hj) hE]
      refine hμS_eq _ ?_
      refine ⟨(fun f : Fin t → ℝ ↦ f ⟨j - 1, hj_lt⟩) ⁻¹' E,
        (measurable_pi_apply _) hE, ?_⟩
      ext ω
      simp [ΦX, hj_eq]
    change ∫ ω, id (X j ω) ∂μS = ∫ ω, id (X j ω) ∂ℙ
    rw [← integral_map (hX_meas j hj).aemeasurable aestronglyMeasurable_id,
      ← integral_map (hX_meas j hj).aemeasurable aestronglyMeasurable_id, hmap_eq]
  · have hinter : A ∩ {a | ¬samplingSet t Z a = S} = ∅ := by
      ext ω
      simp [A]
    rw [ae_iff, cond_apply hA_meas, hinter, measure_empty, mul_zero]

theorem integral_eq_measureReal_of_zero_or_one {Ω : Type*} [MeasureSpace Ω]
    {W : Ω → ℝ} (hW_meas : Measurable W) (hW_bern : ∀ ω, W ω = 0 ∨ W ω = 1) :
    ∫ ω, W ω ∂(ℙ : Measure Ω) = (ℙ : Measure Ω).real {ω | W ω = 1} := by
  have hset : MeasurableSet {ω | W ω = 1} := hW_meas (measurableSet_singleton 1)
  have hind : W = Set.indicator {ω | W ω = 1} 1 := by
    ext ω
    by_cases h1 : W ω = 1
    · simp [h1]
    · have h0 : W ω = 0 := (hW_bern ω).resolve_right h1
      simp [h0]
  conv_lhs => rw [hind]
  exact integral_indicator_one hset

theorem integral_sum_eq_of_zero_or_one {Ω : Type*} [MeasureSpace Ω]
    [IsFiniteMeasure (ℙ : Measure Ω)] {I : Finset ℕ} {W : ℕ → Ω → ℝ}
    (hW_meas : ∀ j ∈ I, Measurable (W j))
    (hW_bern : ∀ j ∈ I, ∀ ω, W j ω = 0 ∨ W j ω = 1) :
    ∫ ω, ∑ j ∈ I, W j ω ∂(ℙ : Measure Ω) =
      ∑ j ∈ I, (ℙ : Measure Ω).real {ω | W j ω = 1} := by
  have hint : ∀ j ∈ I, Integrable (W j) (ℙ : Measure Ω) := by
    intro j hj
    refine Integrable.of_mem_Icc 0 1 (hW_meas j hj).aemeasurable (ae_of_all _ fun ω ↦ ?_)
    rcases hW_bern j hj ω with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [integral_finsetSum I hint]
  exact Finset.sum_congr rfl fun j hj ↦
    integral_eq_measureReal_of_zero_or_one (hW_meas j hj) (hW_bern j hj)

private lemma measureReal_biUnion_finset_le {Ω : Type*} [MeasureSpace Ω]
    (μ : Measure Ω) (ℱ : Finset (Finset ℕ)) (f : Finset ℕ → Set Ω) :
    μ.real (⋃ S ∈ ℱ, f S) ≤ ∑ S ∈ ℱ, μ.real (f S) := by
  classical
  induction ℱ using Finset.induction_on with
  | empty => simp
  | insert S ℱ hS ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hS]
    exact (measureReal_union_le _ _).trans (add_le_add_right ih _)

private lemma sum_measureReal_disjoint_biUnion_le {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] (ℱ : Finset (Finset ℕ)) (A : Finset ℕ → Set Ω)
    (hA_meas : ∀ S ∈ ℱ, MeasurableSet (A S))
    (hA_disj : ∀ S₁ ∈ ℱ, ∀ S₂ ∈ ℱ, S₁ ≠ S₂ → Disjoint (A S₁) (A S₂)) :
    ∑ S ∈ ℱ, (ℙ : Measure Ω).real (A S) ≤ 1 := by
  classical
  have hsum : ∑ S ∈ ℱ, (ℙ : Measure Ω).real (A S) =
      (ℙ : Measure Ω).real (⋃ S ∈ ℱ, A S) := by
    induction ℱ using Finset.induction_on with
    | empty => simp
    | insert S ℱ hS ih =>
      have hdisj : Disjoint (A S) (⋃ S' ∈ ℱ, A S') := by
        rw [Set.disjoint_iUnion₂_right]
        intro S' hS'
        exact hA_disj S (Finset.mem_insert_self S ℱ) S'
          (Finset.mem_insert_of_mem hS') (fun heq ↦ hS (heq ▸ hS'))
      have hunion_meas : MeasurableSet (⋃ S' ∈ ℱ, A S') :=
        MeasurableSet.biUnion (Finset.countable_toSet ℱ)
          fun S' hS' ↦ hA_meas S' (Finset.mem_insert_of_mem hS')
      rw [Finset.sum_insert hS, Finset.set_biUnion_insert,
        measureReal_union hdisj hunion_meas (measure_ne_top _ _) (measure_ne_top _ _),
        ih (fun S' hS' ↦ hA_meas S' (Finset.mem_insert_of_mem hS'))
          (fun S₁ h₁ S₂ h₂ hne ↦
            hA_disj S₁ (Finset.mem_insert_of_mem h₁) S₂ (Finset.mem_insert_of_mem h₂) hne)]
  rw [hsum]
  exact measureReal_le_one

/-- Conditioning bound over finite sampling realizations: if `P_nice (samplingSet t Z ω)` fails
with probability `≤ δ_samp`, and for every `S ⊆ Icc 1 t` satisfying `P_nice S` (with positive
probability) the conditional probability of `Gᶜ` given `samplingSet t Z ω = S` is `≤ δ_cond`,
then `ℙ(Gᶜ) ≤ δ_samp + δ_cond`. -/
theorem measureReal_compl_le_of_partition {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] (t : ℕ) (Z : ℕ → Ω → ℝ)
    (hZ_meas : ∀ j ∈ Finset.Icc 1 t, Measurable (Z j))
    (G : Set Ω) (P_nice : Finset ℕ → Prop) {δ_samp δ_cond : ℝ} (hδ_cond : 0 ≤ δ_cond)
    (h_samp : (ℙ : Measure Ω).real {ω | ¬ P_nice (samplingSet t Z ω)} ≤ δ_samp)
    (h_cond : ∀ S ∈ (Finset.Icc 1 t).powerset, P_nice S →
      (ℙ : Measure Ω) {ω | samplingSet t Z ω = S} ≠ 0 →
      ((ℙ : Measure Ω)[|{ω | samplingSet t Z ω = S}]).real Gᶜ ≤ δ_cond) :
    (ℙ : Measure Ω).real Gᶜ ≤ δ_samp + δ_cond := by
  classical
  let A : Finset ℕ → Set Ω := fun S ↦ {ω | samplingSet t Z ω = S}
  let ℱ : Finset (Finset ℕ) := (Finset.Icc 1 t).powerset.filter P_nice
  have hsub : Gᶜ ⊆ {ω | ¬ P_nice (samplingSet t Z ω)} ∪ ⋃ S ∈ ℱ, (Gᶜ ∩ A S) := by
    intro ω hω
    by_cases hP : P_nice (samplingSet t Z ω)
    · right
      refine Set.mem_biUnion ?_ ⟨hω, rfl⟩
      dsimp [ℱ]
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨samplingSet_subset, hP⟩
    · left
      exact hP
  have hterm : ∀ S ∈ ℱ, (ℙ : Measure Ω).real (Gᶜ ∩ A S) ≤ δ_cond * (ℙ : Measure Ω).real (A S) := by
    intro S hS
    rw [Finset.mem_filter] at hS
    by_cases hA0 : (ℙ : Measure Ω) (A S) = 0
    · have hle0 : (ℙ : Measure Ω).real (Gᶜ ∩ A S) ≤ 0 := by
        calc
          (ℙ : Measure Ω).real (Gᶜ ∩ A S) ≤ (ℙ : Measure Ω).real (A S) :=
            measureReal_mono Set.inter_subset_right
          _ = 0 := by simp [Measure.real, hA0]
      have hrhs_nn : 0 ≤ δ_cond * (ℙ : Measure Ω).real (A S) :=
        mul_nonneg hδ_cond ENNReal.toReal_nonneg
      linarith
    · have hA_meas : MeasurableSet (A S) := measurableSet_samplingSet_eq t hZ_meas S
      have hcond_S := h_cond S hS.1 hS.2 hA0
      have hA_top : (ℙ : Measure Ω) (A S) ≠ ⊤ := measure_ne_top ℙ (A S)
      have hGA_top : (ℙ : Measure Ω) (A S ∩ Gᶜ) ≠ ⊤ := measure_ne_top ℙ (A S ∩ Gᶜ)
      have hA_pos_real : 0 < (ℙ : Measure Ω).real (A S) :=
        ENNReal.toReal_pos hA0 hA_top
      have hcond_eq : ((ℙ : Measure Ω)[|A S]).real Gᶜ =
          ((ℙ : Measure Ω).real (A S))⁻¹ * (ℙ : Measure Ω).real (Gᶜ ∩ A S) := by
        rw [Measure.real, cond_apply hA_meas,
          ENNReal.toReal_mul, ENNReal.toReal_inv, Set.inter_comm]
        rfl
      rw [hcond_eq] at hcond_S
      calc
        (ℙ : Measure Ω).real (Gᶜ ∩ A S)
          = (ℙ : Measure Ω).real (A S) *
              (((ℙ : Measure Ω).real (A S))⁻¹ * (ℙ : Measure Ω).real (Gᶜ ∩ A S)) := by
            field_simp [hA_pos_real.ne']
        _ ≤ (ℙ : Measure Ω).real (A S) * δ_cond := by gcongr
        _ = δ_cond * (ℙ : Measure Ω).real (A S) := mul_comm _ _
  have hsum_A : ∑ S ∈ ℱ, (ℙ : Measure Ω).real (A S) ≤ 1 := by
    refine sum_measureReal_disjoint_biUnion_le ℱ A
      (fun S _ ↦ measurableSet_samplingSet_eq t hZ_meas S) ?_
    intro S₁ _ S₂ _ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.symm.trans h2)
  have h_union : (ℙ : Measure Ω).real (⋃ S ∈ ℱ, (Gᶜ ∩ A S)) ≤ δ_cond := by
    calc
      (ℙ : Measure Ω).real (⋃ S ∈ ℱ, (Gᶜ ∩ A S))
        ≤ ∑ S ∈ ℱ, (ℙ : Measure Ω).real (Gᶜ ∩ A S) :=
          measureReal_biUnion_finset_le ℙ ℱ (fun S ↦ Gᶜ ∩ A S)
      _ ≤ ∑ S ∈ ℱ, δ_cond * (ℙ : Measure Ω).real (A S) := Finset.sum_le_sum hterm
      _ = δ_cond * ∑ S ∈ ℱ, (ℙ : Measure Ω).real (A S) := (Finset.mul_sum _ _ _).symm
      _ ≤ δ_cond * 1 := by gcongr
      _ = δ_cond := mul_one _
  calc
    (ℙ : Measure Ω).real Gᶜ
      ≤ (ℙ : Measure Ω).real ({ω | ¬ P_nice (samplingSet t Z ω)} ∪
          ⋃ S ∈ ℱ, (Gᶜ ∩ A S)) := measureReal_mono hsub
    _ ≤ (ℙ : Measure Ω).real {ω | ¬ P_nice (samplingSet t Z ω)} +
          (ℙ : Measure Ω).real (⋃ S ∈ ℱ, (Gᶜ ∩ A S)) := measureReal_union_le _ _
    _ ≤ δ_samp + δ_cond := add_le_add h_samp h_union

end Conditioning

end Papers.arxiv_2404_02266
