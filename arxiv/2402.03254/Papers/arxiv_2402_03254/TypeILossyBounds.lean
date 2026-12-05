module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Minimum Description Length and Generalization Guarantees for Representation
   Learning", arXiv:2402.03254 (v1), https://arxiv.org/abs/2402.03254. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2402_03254.Defs
public import Papers.arxiv_2402_03254.TypeIBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Lossy Type-I Generalization Bounds and Unscaled-Bound Counterexample

This module formalizes under standard Lean axioms the lossy Type-I in-expectation and
high-probability generalization bounds (`\label{th:labelExpLossy}` and `\label{th:labelTailLossy}`
of `main.tex`), together with the finite-carrier counterexample
refuting the unscaled `1 / n` radical in `arXiv:2402.03254v1` and a non-degenerate witness for
lossless/lossy compressibility and the lossy tail bound.

## Main declarations

* `Papers.arxiv_2402_03254.integral_genError_sub_compProd_eq`,
  `Papers.arxiv_2402_03254.label_gen_bound_lossy_typeI`,
  `Papers.arxiv_2402_03254.label_gen_bound_lossy_typeI_condMutualInfoJ`,
  `Papers.arxiv_2402_03254.label_gen_bound_lossy_typeI_iInf`,
  `Papers.arxiv_2402_03254.label_gen_bound_lossy_typeI_unscaled_counterexample`: sharp lossy
  in-expectation Type-I generalization bounds (with factor `2 / n` inside the square root, both
  for a fixed compressed kernel and as a double infimum over `algHat` and `typeIPriorSet`) and
  finite-carrier counterexample refuting the unscaled `1 / n` radical in both the
  `condMutualInfoJ` and full double-infimum formulations.
* `Papers.arxiv_2402_03254.label_tail_bound_lossy_typeI_iInf`,
  `Papers.arxiv_2402_03254.label_tail_bound_lossy_typeI`: lossy high-probability generalization
  bounds over ghost and training samples (both in infimum form over `algHat` and for a fixed
  `algHat`).
* `Papers.arxiv_2402_03254.exists_lossless_and_lossy_achievable_rate`: unconditional
  non-degenerate witness for `IsLosslessAchievableRate`, `IsLossyAchievableRate`, and
  `label_tail_bound_lossy_typeI`.

## Source correspondence

* `\label{th:labelExpLossy}` in `main.tex`:
  `integral_genError_sub_compProd_eq`, `label_gen_bound_lossy_typeI`,
  `label_gen_bound_lossy_typeI_condMutualInfoJ`, `label_gen_bound_lossy_typeI_iInf`,
  `label_gen_bound_lossy_typeI_unscaled_counterexample`.
* `\label{th:labelTailLossy}` and `\label{pr:labelTailLossy}` in
  `main.tex`: `label_tail_bound_lossy_typeI_iInf`,
  `label_tail_bound_lossy_typeI`.
* `\label{sec:compFrame}`, and `\label{th:labelTailLossy}`:
  `exists_lossless_and_lossy_achievable_rate`.

## Formalization notes

* In `arXiv:2402.03254v1`, `\label{th:labelExpLossy}` (`main.tex`, line 228) omits the factor of
  `2` inside the square root, writing $\sqrt{\frac{1}{n} \mathbb{E}[D_{\mathrm{KL}}(\dots)]} +
  \epsilon$ instead of $\sqrt{\frac{2}{n} \mathbb{E}[D_{\mathrm{KL}}(\dots)]} + \epsilon$ when
  applying `\label{th:labelExpI}` to the compressed model $\hat{W}$. At $\epsilon = 0$ on a
  uniform 8-class classification task (`n = 1`, `K = 8`, `X = Unit`), the true expected
  generalization gap equals `7 / 8`, whereas both $\sqrt{I(\mathbf{J}; \hat{Y}^{2n} \mid Y^{2n})
  / 1}$ and the double infimum over `algHat` and `typeIPriorSet` are at most $\sqrt{\log 2} < 7 /
  8$ (`label_gen_bound_lossy_typeI_unscaled_counterexample`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real
open scoped ENNReal NNReal MeasureTheory Topology

namespace Papers.arxiv_2402_03254

private lemma ennreal_rpow_half_eq_ofReal_sqrt {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.ofReal x) ^ (1 / 2 : ℝ) = ENNReal.ofReal (√x) := by
  rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hx (by norm_num)]

private lemma ereal_coe_le_add_coe_of_sub_le {a ε : ℝ} {y : EReal}
    (h : ((a - ε : ℝ) : EReal) ≤ y) : (a : EReal) ≤ y + (ε : EReal) := by
  induction y using EReal.rec with
  | bot => exact ((lt_of_le_of_lt h (EReal.bot_lt_coe (a - ε))).false).elim
  | coe r => rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith [EReal.coe_le_coe_iff.mp h]
  | top => rw [EReal.top_add_coe]; exact le_top

private lemma ereal_coe_le_coe_add_of_sub_le {x a : ℝ} {y : EReal}
    (h : ((x - a : ℝ) : EReal) ≤ y) : (x : EReal) ≤ (a : EReal) + y := by
  induction y using EReal.rec with
  | bot => exact ((lt_of_le_of_lt h (EReal.bot_lt_coe (x - a))).false).elim
  | coe r => rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith [EReal.coe_le_coe_iff.mp h]
  | top => rw [EReal.coe_add_top]; exact le_top

/-! ### 4. Lossy Type-I Bounds and Unscaled-Bound Counterexample -/

section LossyTypeIBounds
variable {X W WHat : Type*} {n K : ℕ} [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace WHat]

/-- Coupling identity: under `P_{S, W} ⊗ P_{WHat | S}`, the expected generalization-error gap
`E[gen(S, W) - gen(S, WHat)]` equals `E_{S, W}[gen(S, W)] - E_{S, WHat}[gen(S, WHat)]`. -/
theorem integral_genError_sub_compProd_eq (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred]
    (algHat : Kernel (Fin n → X × Fin K) WHat) [IsMarkovKernel algHat]
    (predHat : Kernel (X × WHat) (Fin K)) [IsMarkovKernel predHat] :
    ∫ p, (genError μ pred p.1.1 p.1.2 - genError μ predHat p.1.1 p.2)
        ∂((trainModelMeasure μ alg) ⊗ₘ (algHat.comap Prod.fst measurable_fst)) =
      ∫ sw, genError μ pred sw.1 sw.2 ∂(trainModelMeasure μ alg) -
        ∫ swHat, genError μ predHat swHat.1 swHat.2 ∂(trainModelMeasure μ algHat) := by
  let κHat : Kernel ((Fin n → X × Fin K) × W) WHat := algHat.comap Prod.fst measurable_fst
  have : IsMarkovKernel κHat := ⟨fun _ ↦ by rw [Kernel.comap_apply]; infer_instance⟩
  let M_c := (trainModelMeasure μ alg) ⊗ₘ κHat
  have hi1 : Integrable (fun p : ((Fin n → X × Fin K) × W) × WHat ↦
      genError μ pred p.1.1 p.1.2) M_c :=
    integrable_genError μ pred measurable_fst.fst measurable_fst.snd
  have hi2 : Integrable (fun p : ((Fin n → X × Fin K) × W) × WHat ↦
      genError μ predHat p.1.1 p.2) M_c :=
    integrable_genError μ predHat measurable_fst.fst measurable_snd
  have h1 : ∫ p, genError μ pred p.1.1 p.1.2 ∂M_c =
      ∫ sw, genError μ pred sw.1 sw.2 ∂(trainModelMeasure μ alg) := by
    have hfst : M_c.map Prod.fst = trainModelMeasure μ alg := Measure.fst_compProd _ _
    rw [← hfst]
    exact (integral_map measurable_fst.aemeasurable
      (integrable_genError μ pred measurable_fst measurable_snd).aestronglyMeasurable).symm
  have h2 : ∫ p, genError μ predHat p.1.1 p.2 ∂M_c =
      ∫ swHat, genError μ predHat swHat.1 swHat.2 ∂(trainModelMeasure μ algHat) := by
    have hswHat : Integrable (fun swHat : (Fin n → X × Fin K) × WHat ↦
        genError μ predHat swHat.1 swHat.2) (sampleMeasure μ n ⊗ₘ algHat) := by
      rw [← trainModelMeasure_def]
      exact integrable_genError μ predHat measurable_fst measurable_snd
    let gS : (Fin n → X × Fin K) → ℝ := fun s ↦ ∫ wHat, genError μ predHat s wHat ∂(algHat s)
    have hgS_meas : Measurable gS :=
      (measurable_genError μ predHat).stronglyMeasurable.integral_kernel_prod_right'.measurable
    have hfst_alg : (trainModelMeasure μ alg).map Prod.fst = sampleMeasure μ n := by
      rw [trainModelMeasure_def, ← Measure.fst, Measure.fst_compProd]
    rw [Measure.integral_compProd hi2]
    change ∫ sw, gS sw.1 ∂(trainModelMeasure μ alg) = _
    rw [← integral_map measurable_fst.aemeasurable hgS_meas.aestronglyMeasurable, hfst_alg,
      trainModelMeasure_def, Measure.integral_compProd hswHat]
  change ∫ p, (genError μ pred p.1.1 p.1.2 - genError μ predHat p.1.1 p.2) ∂M_c = _
  rw [integral_sub hi1 hi2, h1, h2]

/-- **Lossy Type-I in-expectation generalization bound**: for any compressed model Markov kernel
`algHat : Kernel (Fin n → X × Fin K) WHat`, decoder predictor `predHat : Kernel (X × WHat) (Fin K)`,
and `ε : ℝ`, if the expected generalization-error distortion satisfies
$\mathbb{E}_{(S, W) \sim \mu^{\otimes n} \otimes P_{W|S}, \hat{W} \sim P_{\hat{W}|S}}
[\mathrm{gen}(S, W) - \mathrm{gen}(S, \hat{W})] \le \varepsilon$, then
$\mathbb{E}_{S, W}[\mathrm{gen}(S, W)] \le \sqrt{\frac{2}{n} \mathbb{E}_{Y^{2n}}[D_{\mathrm{KL}}
(P_{\hat{Y}^{2n}|Y^{2n}}(\cdot|\hat{W}) \Vert Q)]} + \varepsilon$ for any Type-I symmetric `Q`.
(This proves the sharp `2 / n` version of `\label{th:labelExpLossy}`, correcting the missing
factor `2` inside the square root in `arXiv:2402.03254v1`.) -/
theorem label_gen_bound_lossy_typeI (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] (hn : 0 < n)
    (algHat : Kernel (Fin n → X × Fin K) WHat) [IsMarkovKernel algHat]
    (predHat : Kernel (X × WHat) (Fin K)) [IsMarkovKernel predHat]
    (Q : Kernel (Fin (2 * n) → Fin K) (Fin (2 * n) → Fin K)) [IsMarkovKernel Q]
    (hQ : IsTypeISymmetric Q) (hfin : expectedLabelKL μ algHat predHat Q ≠ ⊤)
    {ε : ℝ}
    (hdist : ∫ p, (genError μ pred p.1.1 p.1.2 - genError μ predHat p.1.1 p.2)
      ∂((trainModelMeasure μ alg) ⊗ₘ (algHat.comap Prod.fst measurable_fst)) ≤ ε) :
    ∫ sw, genError μ pred sw.1 sw.2 ∂(trainModelMeasure μ alg) ≤
      √(2 * (expectedLabelKL μ algHat predHat Q).toReal / (n : ℝ)) + ε := by
  rw [integral_genError_sub_compProd_eq] at hdist
  have hbound := genError_expectation_le_of_isTypeISymmetric μ algHat predHat hn Q hQ hfin
  linarith

/-- Symmetric `condMutualInfoJ` infimum form of `label_gen_bound_lossy_typeI`. -/
theorem label_gen_bound_lossy_typeI_condMutualInfoJ (μ : Measure (X × Fin K))
    [IsProbabilityMeasure μ] (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] (hn : 0 < n)
    (algHat : Kernel (Fin n → X × Fin K) WHat) [IsMarkovKernel algHat]
    (predHat : Kernel (X × WHat) (Fin K)) [IsMarkovKernel predHat] {ε : ℝ}
    (hdist : ∫ p, (genError μ pred p.1.1 p.1.2 - genError μ predHat p.1.1 p.2)
      ∂((trainModelMeasure μ alg) ⊗ₘ (algHat.comap Prod.fst measurable_fst)) ≤ ε) :
    ∫ sw, genError μ pred sw.1 sw.2 ∂(trainModelMeasure μ alg) ≤
      √(2 * (condMutualInfoJ μ algHat predHat).toReal / (n : ℝ)) + ε := by
  rw [integral_genError_sub_compProd_eq] at hdist
  linarith [label_gen_bound_typeI μ algHat predHat hn]

/-- Double-infimum form of the lossy Type-I in-expectation generalization bound
(`\label{th:labelExpLossy}` with repaired `2 / n` factor): for any `ε : ℝ`, expected
generalization error is bounded in `EReal` by `ε` plus the infimum over compressed model Markov
kernels `algHat` (satisfying the coupled distortion bound `E[gen(S, W) - gen(S, WHat)] ≤ ε`) and
Type-I symmetric conditional priors `Q ∈ typeIPriorSet` of `√(2 * expectedLabelKL / n)`. -/
theorem label_gen_bound_lossy_typeI_iInf (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] (hn : 0 < n)
    (predHat : Kernel (X × WHat) (Fin K)) [IsMarkovKernel predHat] (ε : ℝ) :
    ((∫ sw, genError μ pred sw.1 sw.2 ∂(trainModelMeasure μ alg) : ℝ) : EReal) ≤
      (⨅ (algHat : Kernel (Fin n → X × Fin K) WHat) (_ : IsMarkovKernel algHat)
        (_ : ∫ p, (genError μ pred p.1.1 p.1.2 - genError μ predHat p.1.1 p.2)
          ∂((trainModelMeasure μ alg) ⊗ₘ (algHat.comap Prod.fst measurable_fst)) ≤ ε)
        (Q ∈ typeIPriorSet n (Fin K) (Fin K)),
        (((ENNReal.ofReal (2 / (n : ℝ)) * expectedLabelKL μ algHat predHat Q) ^ (1 / 2 : ℝ) :
          ℝ≥0∞) : EReal)) + (ε : EReal) := by
  refine ereal_coe_le_add_coe_of_sub_le
    (le_iInf fun algHat ↦ le_iInf fun _ ↦ le_iInf fun hdist ↦ le_iInf fun Q ↦ le_iInf fun hQ ↦ ?_)
  rw [integral_genError_sub_compProd_eq] at hdist
  rw [mem_typeIPriorSet] at hQ
  rcases hQ with ⟨_, hQ_sym⟩
  exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans
    (ereal_genError_expectation_le_of_isTypeISymmetric μ algHat predHat hn Q hQ_sym)

/-- **Counterexample to unscaled bound (`arXiv:2402.03254v1`, line
228)**: with `n = 1`, `K = 8`, `X = Unit`, uniform label distribution `μ`, lossless
`WHat = W = Fin 8`, `alg s = dirac ((s 0).2)`, `pred (_, w) = dirac w`, and `ε = 0`, the true
expected generalization gap is `7 / 8`, whereas both the unscaled `1 / n` radical
$\sqrt{\frac{1}{n} I(\mathbf{J}; \hat{Y}^{2n} \mid Y^{2n})}$ and the literal double infimum over
`algHat` and `typeIPriorSet` of $\sqrt{\frac{1}{n} \mathbb{E}[D_{\mathrm{KL}}(\dots)]}$ are at
most $\sqrt{\log 2} < \frac{7}{8}$. -/
theorem label_gen_bound_lossy_typeI_unscaled_counterexample :
    ∃ (μ : Measure (Unit × Fin 8)) (_ : IsProbabilityMeasure μ)
      (alg : Kernel (Fin 1 → Unit × Fin 8) (Fin 8)) (_ : IsMarkovKernel alg)
      (pred : Kernel (Unit × Fin 8) (Fin 8)) (_ : IsMarkovKernel pred),
      √((condMutualInfoJ μ alg pred).toReal / 1) <
        ∫ sw, genError μ pred sw.1 sw.2 ∂(trainModelMeasure μ alg) ∧
      (⨅ (algHat : Kernel (Fin 1 → Unit × Fin 8) (Fin 8)) (_ : IsMarkovKernel algHat)
        (_ : ∫ p, (genError μ pred p.1.1 p.1.2 - genError μ pred p.1.1 p.2)
          ∂((trainModelMeasure μ alg) ⊗ₘ (algHat.comap Prod.fst measurable_fst)) ≤ 0)
        (Q ∈ typeIPriorSet 1 (Fin 8) (Fin 8)),
        (((ENNReal.ofReal (1 / (1 : ℝ)) * expectedLabelKL μ algHat pred Q) ^ (1 / 2 : ℝ) :
          ℝ≥0∞) : EReal)) + (0 : EReal) <
        ((∫ sw, genError μ pred sw.1 sw.2 ∂(trainModelMeasure μ alg) : ℝ) : EReal) := by
  let fpair : Fin 8 → Unit × Fin 8 := fun y ↦ ((), y)
  have hfpair : Measurable fpair := measurable_of_countable _
  let μ : Measure (Unit × Fin 8) := (ProbabilityTheory.uniformOn Set.univ).map fpair
  have : IsProbabilityMeasure μ := ⟨by
    rw [Measure.map_apply hfpair MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let alg : Kernel (Fin 1 → Unit × Fin 8) (Fin 8) :=
    Kernel.deterministic (fun s ↦ (s 0).2) (measurable_of_countable _)
  let pred : Kernel (Unit × Fin 8) (Fin 8) :=
    Kernel.deterministic Prod.snd (measurable_of_countable _)
  have hgen_pt : ∀ (s : Fin 1 → Unit × Fin 8) (w : Fin 8),
      genError μ pred s w = (7 / 8 : ℝ) - (if (s 0).2 ≠ w then (1 : ℝ) else 0) := by
    intro s w
    have hpop : populationRisk μ pred w = 7 / 8 := by
      rw [populationRisk_def]
      dsimp only [μ]
      rw [integral_map (f := fun z ↦ predLoss pred z w) hfpair.aemeasurable
          (measurable_of_countable _).aestronglyMeasurable,
        integral_fintype Integrable.of_finite]
      have hu : ∀ y : Fin 8,
          (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 8))).real {y} = 1 / 8 := fun y ↦ by
        rw [Measure.real, ProbabilityTheory.uniformOn_univ,
          Measure.count_singleton' (measurableSet_singleton y)]
        simp [Fintype.card_fin]
      simp only [smul_eq_mul, hu, fpair, predLoss_eq_measureReal_compl]
      have hp : ∀ y : Fin 8, (pred ((), w)).real ({y}ᶜ) = if y ≠ w then 1 else 0 := fun y ↦ by
        simp only [pred, Kernel.deterministic_apply, Measure.real,
          Measure.dirac_apply' _ (measurableSet_singleton y).compl,
          Set.indicator_apply, Pi.one_apply, Set.mem_compl_iff, Set.mem_singleton_iff]
        by_cases hy : y = w
        · simp [hy]
        · simp [hy, Ne.symm hy]
      simp_rw [hp, ← Finset.mul_sum]
      have hcard_ne : (∑ y : Fin 8, if y ≠ w then (1 : ℝ) else 0) = 7 := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
          mul_one, mul_zero, add_zero]
        have hf : (Finset.univ.filter (fun y : Fin 8 ↦ y ≠ w)).card = 7 := by
          rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ,
            Fintype.card_fin]
        exact_mod_cast hf
      rw [hcard_ne]; norm_num
    rw [genError_def, hpop, empiricalRisk_def, Fin.sum_univ_one]
    simp only [Nat.cast_one, inv_one, one_mul, predLoss_eq_measureReal_compl, pred,
      Kernel.deterministic_apply, Measure.real,
      Measure.dirac_apply' _ (measurableSet_singleton (s 0).2).compl]
    by_cases hw : (s 0).2 = w
    · simp [hw]
    · simp [hw, Ne.symm hw]
  have hgen_eq : ∫ sw, genError μ pred sw.1 sw.2 ∂(trainModelMeasure μ alg) = 7 / 8 := by
    have hsw_int : Integrable (fun sw : (Fin 1 → Unit × Fin 8) × Fin 8 ↦
        genError μ pred sw.1 sw.2) (sampleMeasure μ 1 ⊗ₘ alg) := by
      rw [← trainModelMeasure_def]
      exact integrable_genError μ pred measurable_fst measurable_snd
    rw [trainModelMeasure_def, Measure.integral_compProd hsw_int]
    have hinner : ∀ s : Fin 1 → Unit × Fin 8,
        ∫ w, genError μ pred s w ∂(alg s) = 7 / 8 := fun s ↦ by
      simp [alg, Kernel.deterministic_apply, hgen_pt]
    simp [hinner]
  have hcmi_le : (condMutualInfoJ μ alg pred).toReal ≤ Real.log 2 :=
    ENNReal.toReal_le_of_le_ofReal (Real.log_nonneg (by norm_num)) <| by
      simpa using condMutualInfoJ_le_mul_log_two μ alg pred
  have hsqrt_lt : √((condMutualInfoJ μ alg pred).toReal / 1) <
      ∫ sw, genError μ pred sw.1 sw.2 ∂(trainModelMeasure μ alg) := by
    rw [hgen_eq, div_one]
    refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    linarith [Real.log_two_lt_d9]
  refine ⟨μ, inferInstance, alg, inferInstance, pred, inferInstance, hsqrt_lt, ?_⟩
  have hdist₀ : ∫ p, (genError μ pred p.1.1 p.1.2 - genError μ pred p.1.1 p.2)
      ∂((trainModelMeasure μ alg) ⊗ₘ (alg.comap Prod.fst measurable_fst)) ≤ 0 := by
    rw [integral_genError_sub_compProd_eq, sub_self]
  let Q₀ := symmetrizeTypeI (condPredKernel μ alg pred)
  have hQ₀ : Q₀ ∈ typeIPriorSet 1 (Fin 8) (Fin 8) := by
    rw [mem_typeIPriorSet]
    exact ⟨inferInstance, isTypeISymmetric_symmetrizeTypeI _⟩
  have hinf_le : (⨅ (algHat : Kernel (Fin 1 → Unit × Fin 8) (Fin 8)) (_ : IsMarkovKernel algHat)
      (_ : ∫ p, (genError μ pred p.1.1 p.1.2 - genError μ pred p.1.1 p.2)
        ∂((trainModelMeasure μ alg) ⊗ₘ (algHat.comap Prod.fst measurable_fst)) ≤ 0)
      (Q ∈ typeIPriorSet 1 (Fin 8) (Fin 8)),
      (((ENNReal.ofReal (1 / (1 : ℝ)) * expectedLabelKL μ algHat pred Q) ^ (1 / 2 : ℝ) :
        ℝ≥0∞) : EReal)) ≤
      (((ENNReal.ofReal (1 / (1 : ℝ)) * expectedLabelKL μ alg pred Q₀) ^ (1 / 2 : ℝ) :
        ℝ≥0∞) : EReal) :=
    iInf_le_of_le alg <| iInf_le_of_le inferInstance <| iInf_le_of_le hdist₀ <|
      iInf_le_of_le Q₀ <| iInf_le _ hQ₀
  have hval : (((ENNReal.ofReal (1 / (1 : ℝ)) * expectedLabelKL μ alg pred Q₀) ^ (1 / 2 : ℝ) :
        ℝ≥0∞) : EReal) =
      ((√((condMutualInfoJ μ alg pred).toReal / 1) : ℝ) : EReal) := by
    dsimp [Q₀]
    rw [expectedLabelKL_symmetrizeTypeI_eq_condMutualInfoJ, div_one, div_one, ENNReal.ofReal_one,
      one_mul]
    conv_lhs => rw [← ENNReal.ofReal_toReal (condMutualInfoJ_ne_top μ alg pred)]
    rw [ennreal_rpow_half_eq_ofReal_sqrt ENNReal.toReal_nonneg,
      EReal.coe_ennreal_ofReal, max_eq_left (Real.sqrt_nonneg _)]
  calc (⨅ (algHat : Kernel (Fin 1 → Unit × Fin 8) (Fin 8)) (_ : IsMarkovKernel algHat)
        (_ : ∫ p, (genError μ pred p.1.1 p.1.2 - genError μ pred p.1.1 p.2)
          ∂((trainModelMeasure μ alg) ⊗ₘ (algHat.comap Prod.fst measurable_fst)) ≤ 0)
        (Q ∈ typeIPriorSet 1 (Fin 8) (Fin 8)),
        (((ENNReal.ofReal (1 / (1 : ℝ)) * expectedLabelKL μ algHat pred Q) ^ (1 / 2 : ℝ) :
          ℝ≥0∞) : EReal)) + (0 : EReal)
      ≤ (((ENNReal.ofReal (1 / (1 : ℝ)) * expectedLabelKL μ alg pred Q₀) ^ (1 / 2 : ℝ) :
          ℝ≥0∞) : EReal) + (0 : EReal) := add_le_add hinf_le le_rfl
    _ = ((√((condMutualInfoJ μ alg pred).toReal / 1) : ℝ) : EReal) := by rw [hval, add_zero]
    _ < ((∫ sw, genError μ pred sw.1 sw.2 ∂(trainModelMeasure μ alg) : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.mpr hsqrt_lt

/-- **Lossy Type-I high-probability generalization bound (infimum form)**: for any
data-dependent Type-I symmetric prior `Q`, predictor
`predHat`, `ε : ℝ`, and `δ > 0`, with probability at least `1 - δ` over
`(S, S') ~ sampleMeasure μ n × sampleMeasure μ n`,
$\mathbb{E}_{W \sim P_{W|S}}[\mathrm{gen}(S, W)]$ is upper bounded by
$\sqrt{\frac{\log(2/\delta)}{2n}}$ plus the infimum over all Markov kernels `algHat` satisfying
the `(S, S')`-empirical-gap distortion bound `\eqref{eq:labelTailDist3}` of
$\sqrt{\frac{4}{2n-1} (\mathbb{E}_{\hat{W} \sim P_{\hat{W}|S}}
[D_{\mathrm{KL}}(P_{\hat{Y}|X, \hat{W}}^{\otimes 2n} \Vert Q)]
+ \log(\sqrt{8n}/\delta)) + \epsilon}$. -/
theorem label_tail_bound_lossy_typeI_iInf (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] (hn : 0 < n)
    (predHat : Kernel (X × WHat) (Fin K)) [IsMarkovKernel predHat]
    (Q : Kernel (Fin (2 * n) → X × Fin K) (Fin (2 * n) → Fin K)) [IsMarkovKernel Q]
    (hQ : IsTypeISymmetric Q) (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ ((sampleMeasure μ n).prod (sampleMeasure μ n)).real
      {ss' | (((∫ w, genError μ pred ss'.1 w ∂(alg ss'.1) : ℝ) : EReal) ≤
        ↑(√(Real.log (2 / δ) / (2 * (n : ℝ)))) +
          ⨅ (algHat : Kernel (Fin n → X × Fin K) WHat) (_ : IsMarkovKernel algHat)
            (_ : ∫ w, (∫ wHat, |(empiricalRisk pred ss'.2 w - empiricalRisk pred ss'.1 w) -
                (empiricalRisk predHat ss'.2 wHat - empiricalRisk predHat ss'.1 wHat)|
              ∂(algHat ss'.1)) ∂(alg ss'.1) ≤ ε / 2),
            (((ENNReal.ofReal (4 / (2 * (n : ℝ) - 1)) *
              ((∫⁻ wHat, klDiv
                (predVecKernel predHat
                  (concatVec (fun i ↦ (ss'.1 i).1) (fun i ↦ (ss'.2 i).1), wHat))
                (Q (concatVec ss'.1 ss'.2)) ∂(algHat ss'.1)) +
                ENNReal.ofReal (Real.log (√(8 * (n : ℝ)) / δ))) +
              ENNReal.ofReal ε) ^ (1 / 2 : ℝ) : ℝ≥0∞) : EReal))} := by
  let Pss' := (sampleMeasure μ n).prod (sampleMeasure μ n)
  rcases le_or_gt 1 δ with hδ1 | hδ_lt1
  · exact (sub_nonpos.mpr hδ1).trans measureReal_nonneg
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
    have hden_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
    have hc_pos : 0 < 4 / (2 * (n : ℝ) - 1) := div_pos (by norm_num) hden_pos
    have h2δ_gt1 : 1 < 2 / δ := (one_lt_div hδ).mpr (by linarith)
    have hlog2δ_pos : 0 < Real.log (2 / δ) := Real.log_pos h2δ_gt1
    have hsqrt8n_gt1 : 1 < √(8 * (n : ℝ)) := by rw [Real.lt_sqrt zero_le_one]; linarith
    have hlog8n_pos : 0 < Real.log (√(8 * (n : ℝ)) / δ) :=
      Real.log_pos ((one_lt_div hδ).mpr (hδ_lt1.trans hsqrt8n_gt1))
    -- Step 1: One-sided Hoeffding bound on `S'` conditioned on `S`, giving mass ≤ δ / 2
    let fS : (Fin n → X × Fin K) → (X × Fin K) → ℝ := fun s z ↦
      ∫ w, predLoss pred z w ∂(alg s)
    have hfS_meas : ∀ s, Measurable (fS s) := fun s ↦
      (measurable_predLoss pred).stronglyMeasurable.integral_prod_right'.measurable
    have hfS_bdd : ∀ s z, fS s z ∈ Set.Icc (0 : ℝ) 1 := fun s z ↦
      ⟨integral_nonneg fun w ↦ predLoss_nonneg pred z w,
        (integral_mono (Integrable.of_bound ((measurable_predLoss pred).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun w ↦ by
            change ‖predLoss pred z w‖ ≤ 1
            rw [Real.norm_of_nonneg (predLoss_nonneg pred z w)]
            exact predLoss_le_one pred z w))
          (integrable_const (1 : ℝ)) fun w ↦ predLoss_le_one pred z w).trans_eq (by simp)⟩
    have hmean_fS : ∀ s, ∫ z, fS s z ∂μ = ∫ w, populationRisk μ pred w ∂(alg s) := fun s ↦ by
      have hint : Integrable (fun zw : (X × Fin K) × W ↦ predLoss pred zw.1 zw.2)
          (μ.prod (alg s)) :=
        Integrable.of_bound (measurable_predLoss pred).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun zw ↦ by
            rw [Real.norm_of_nonneg (predLoss_nonneg pred zw.1 zw.2)]
            exact predLoss_le_one pred zw.1 zw.2)
      rw [integral_integral_swap hint]
      simp_rw [populationRisk_def]
    have havg_fS : ∀ s s', (n : ℝ)⁻¹ * ∑ i : Fin n, fS s (s' i) =
        ∫ w, empiricalRisk pred s' w ∂(alg s) := fun s s' ↦ by
      have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          Integrable (fun w ↦ predLoss pred (s' i) w) (alg s) := fun i _ ↦
        Integrable.of_bound ((measurable_predLoss pred).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun w ↦ by
            rw [Real.norm_of_nonneg (predLoss_nonneg pred (s' i) w)]
            exact predLoss_le_one pred (s' i) w)
      simp_rw [empiricalRisk_def, integral_const_mul, integral_finsetSum Finset.univ hint_i]
      rfl
    let t_H : ℝ := √(Real.log (2 / δ) / (2 * (n : ℝ)))
    let E_hoef : Set ((Fin n → X × Fin K) × (Fin n → X × Fin K)) :=
      {ss' | t_H < ∫ w, (populationRisk μ pred w - empiricalRisk pred ss'.2 w) ∂(alg ss'.1)}
    have hm_E_hoef : MeasurableSet E_hoef := by
      have hm2 : Measurable fun p : ((Fin n → X × Fin K) × (Fin n → X × Fin K)) × W ↦
          populationRisk μ pred p.2 - empiricalRisk pred p.1.2 p.2 := by fun_prop
      have hm_int : Measurable fun ss' : (Fin n → X × Fin K) × (Fin n → X × Fin K) ↦
          ∫ w, (populationRisk μ pred w - empiricalRisk pred ss'.2 w)
            ∂(alg.comap Prod.fst measurable_fst ss') :=
        hm2.stronglyMeasurable.integral_kernel_prod_right'.measurable
      exact measurableSet_lt measurable_const hm_int
    have hhoef_slice : ∀ s : Fin n → X × Fin K,
        (sampleMeasure μ n).real {s' | t_H < ∫ w, (populationRisk μ pred w -
          empiricalRisk pred s' w) ∂(alg s)} ≤ δ / 2 := fun s ↦ by
      let Pn := sampleMeasure μ n
      let Z : Fin n → (Fin n → X × Fin K) → ℝ := fun i s' ↦ ∫ z, fS s z ∂μ - fS s (s' i)
      have hindep : iIndepFun Z Pn := by
        dsimp only [Pn]; rw [sampleMeasure_def]
        exact (iIndepFun_pi (μ := fun _ : Fin n ↦ μ) (fun _ ↦ aemeasurable_id)).comp
          (fun _ z ↦ ∫ z', fS s z' ∂μ - fS s z) fun _ ↦ measurable_const.sub (hfS_meas s)
      have hmap : ∀ i, Pn.map (fun s' : Fin n → X × Fin K ↦ s' i) = μ := fun i ↦ by
        dsimp only [Pn]; rw [sampleMeasure_def]
        exact (measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq
      let v0 : ℝ≥0 := (‖(1 : ℝ) - 0‖₊ / 2) ^ 2
      have hsubG : ∀ i : Fin n, HasSubgaussianMGF (Z i) v0 Pn := fun i ↦ by
        have hpi_i : Measurable fun s' : Fin n → X × Fin K ↦ s' i := measurable_pi_apply i
        have hbase := hasSubgaussianMGF_of_mem_Icc (μ := Pn) (a := (0 : ℝ)) (b := 1)
          ((hfS_meas s).comp hpi_i).aemeasurable
          (Filter.Eventually.of_forall fun s' ↦ hfS_bdd s (s' i))
        have hmean_i : ∫ s', fS s (s' i) ∂Pn = ∫ z, fS s z ∂μ := by
          rw [← integral_map hpi_i.aemeasurable (hfS_meas s).aestronglyMeasurable, hmap i]
        dsimp only [Function.comp_apply] at hbase
        rw [hmean_i] at hbase
        have hneg := hbase.neg
        rw [show (-fun ω ↦ fS s (ω i) - ∫ z, fS s z ∂μ) = Z i from
          funext fun s' ↦ neg_sub _ _] at hneg
        exact hneg
      have hsum_subG :=
        (HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) hindep fun i _ ↦ hsubG i).const_mul
          (n : ℝ)⁻¹
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hsub_eq : ∀ s' : Fin n → X × Fin K,
          (n : ℝ)⁻¹ * ∑ i : Fin n, Z i s' =
            ∫ w, (populationRisk μ pred w - empiricalRisk pred s' w) ∂(alg s) := fun s' ↦ by
        have hint_p : Integrable (populationRisk μ pred) (alg s) :=
          integrable_populationRisk μ pred measurable_id
        have hint_e : Integrable (empiricalRisk pred s') (alg s) :=
          integrable_empiricalRisk pred measurable_const measurable_id
        rw [integral_sub hint_p hint_e, ← hmean_fS s, ← havg_fS s s']
        simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
      have ht_nn : 0 ≤ t_H := Real.sqrt_nonneg _
      have hsum_subG' : HasSubgaussianMGF (fun ω ↦ (n : ℝ)⁻¹ * ∑ i, Z i ω)
          (NNReal.mk (((n : ℝ)⁻¹) ^ 2) (sq_nonneg _) * ∑ _ : Fin n, v0) Pn := hsum_subG
      have hv_val :
          ((NNReal.mk (((n : ℝ)⁻¹) ^ 2) (sq_nonneg _) * ∑ _ : Fin n, v0 : ℝ≥0) : ℝ) =
            1 / (4 * (n : ℝ)) := by
        have hv0 : (v0 : ℝ) = 1 / 4 := by dsimp [v0]; norm_num
        rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hv0]
        field_simp
      have hm_le : Pn.real {ω | t_H ≤ (n : ℝ)⁻¹ * ∑ i, Z i ω} ≤ δ / 2 :=
        (hsum_subG'.measure_ge_le ht_nn).trans_eq <| by
          rw [hv_val]
          have harg : -t_H ^ 2 / (2 * (1 / (4 * (n : ℝ)))) = -Real.log (2 / δ) := by
            dsimp [t_H]
            rw [Real.sq_sqrt (div_nonneg hlog2δ_pos.le (by positivity))]
            field_simp; ring
          rw [harg, Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ), inv_div]
      refine (measureReal_mono (μ := Pn) (s₂ := {ω | t_H ≤ (n : ℝ)⁻¹ * ∑ i, Z i ω})
        (fun s' hs' ↦ ?_) (measure_ne_top Pn _)).trans hm_le
      simp only [mem_ofPred_eq] at hs' ⊢
      rw [hsub_eq s']
      exact hs'.le
    have hE_hoef_le : Pss'.real E_hoef ≤ δ / 2 := by
      have hm_E : MeasurableSet E_hoef := hm_E_hoef
      rw [Measure.real, Measure.prod_apply hm_E]
      have hle_lint : (∫⁻ s : Fin n → X × Fin K,
          sampleMeasure μ n (Prod.mk s ⁻¹' E_hoef) ∂(sampleMeasure μ n)) ≤
          ENNReal.ofReal (δ / 2) := by
        refine (lintegral_mono fun s ↦ ?_).trans_eq
          (by rw [lintegral_const, measure_univ, mul_one])
        exact ENNReal.ofReal_toReal (measure_ne_top (sampleMeasure μ n) _) ▸
          ENNReal.ofReal_le_ofReal (hhoef_slice s)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_lint).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    -- Step 2: MGF bound on Q (measure ≤ δ / 2) using `quadRademacherMGF Q ss'.2 ss'.1`
    let E_mgf : Set ((Fin n → X × Fin K) × (Fin n → X × Fin K)) :=
      {ss' | √(8 * (n : ℝ)) / δ ≤ quadRademacherMGF Q ss'.2 ss'.1}
    have hE_mgf_meas : MeasurableSet E_mgf :=
      measurableSet_le measurable_const ((measurable_quadRademacherMGF Q).comp measurable_swap)
    have hE_mgf_le : Pss'.real E_mgf ≤ δ / 2 := by
      have h := measure_quadRademacherMGF_ge_le μ Q hQ hn (t := δ / 2) (by positivity)
      have hswap : Pss'.map Prod.swap = Pss' := Measure.prod_swap
      have hset : E_mgf =
          Prod.swap ⁻¹' {ss' | √(8 * (n : ℝ)) / δ ≤ quadRademacherMGF Q ss'.1 ss'.2} := rfl
      have hm0 : MeasurableSet {ss' : (Fin n → X × Fin K) × (Fin n → X × Fin K) |
          √(8 * (n : ℝ)) / δ ≤ quadRademacherMGF Q ss'.1 ss'.2} :=
        measurableSet_le measurable_const (measurable_quadRademacherMGF Q)
      rw [hset, Measure.real, ← Measure.map_apply measurable_swap hm0, hswap]
      refine h.trans_eq' ?_
      congr 1; ext ss'
      simp only [mem_ofPred_eq]
      have hsqrt_eq : √(2 * (n : ℝ)) / (δ / 2) = √(8 * (n : ℝ)) / δ := by
        calc √(2 * (n : ℝ)) / (δ / 2) = 2 * √(2 * (n : ℝ)) / δ := by ring
          _ = √(2 ^ 2) * √(2 * (n : ℝ)) / δ := by rw [Real.sqrt_sq (by norm_num)]
          _ = √(8 * (n : ℝ)) / δ := by rw [← Real.sqrt_mul (by norm_num)]; ring_nf
      rw [hsqrt_eq]
    -- Step 3: Union bound and pointwise Jensen + square-distortion + Donsker-Varadhan
    have hgood : 1 - δ ≤ Pss'.real (E_hoef ∪ E_mgf)ᶜ := by
      rw [probReal_compl_eq_one_sub (hm_E_hoef.union hE_mgf_meas)]
      linarith [measureReal_union_le (μ := Pss') E_hoef E_mgf]
    refine hgood.trans (measureReal_mono fun ss' hss' ↦ ?_)
    simp only [mem_compl_iff, mem_union, not_or, E_hoef, E_mgf, mem_ofPred_eq] at hss'
    have h_hoef : ∫ w, (populationRisk μ pred w - empiricalRisk pred ss'.2 w) ∂(alg ss'.1) ≤ t_H :=
      not_lt.mp hss'.1
    have h_mgf : quadRademacherMGF Q ss'.2 ss'.1 ≤ √(8 * (n : ℝ)) / δ :=
      (not_le.mp hss'.2).le
    refine ereal_coe_le_coe_add_of_sub_le
      (le_iInf fun algHat ↦ le_iInf fun _ ↦ le_iInf fun hdist_pt ↦ ?_)
    set Dbar := ∫⁻ wHat, klDiv (predVecKernel predHat
      (concatVec (fun i ↦ (ss'.1 i).1) (fun i ↦ (ss'.2 i).1), wHat))
      (Q (concatVec ss'.1 ss'.2)) ∂(algHat ss'.1)
    by_cases hD : Dbar = ⊤
    · rw [hD, top_add, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hc_pos), top_add,
        ENNReal.top_rpow_of_pos (by norm_num), EReal.coe_ennreal_top]
      exact le_top
    · have hint_pop_sub : Integrable (fun w ↦ populationRisk μ pred w -
          empiricalRisk pred ss'.2 w) (alg ss'.1) :=
        (integrable_populationRisk μ pred measurable_id).sub
          (integrable_empiricalRisk pred measurable_const measurable_id)
      have hint_gap : Integrable (fun w ↦ empiricalRisk pred ss'.2 w -
          empiricalRisk pred ss'.1 w) (alg ss'.1) :=
        (integrable_empiricalRisk pred measurable_const measurable_id).sub
          (integrable_empiricalRisk pred measurable_const measurable_id)
      have hsplit_gen : ∫ w, genError μ pred ss'.1 w ∂(alg ss'.1) =
          (∫ w, (populationRisk μ pred w - empiricalRisk pred ss'.2 w) ∂(alg ss'.1)) +
            (∫ w, (empiricalRisk pred ss'.2 w - empiricalRisk pred ss'.1 w) ∂(alg ss'.1)) := by
        rw [← integral_add hint_pop_sub hint_gap]
        exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by rw [genError_def]; ring)
      have hgap_sq_le : (∫ w, (empiricalRisk pred ss'.2 w - empiricalRisk pred ss'.1 w)
          ∂(alg ss'.1)) ^ 2 ≤
          ∫ w, (empiricalRisk pred ss'.2 w - empiricalRisk pred ss'.1 w) ^ 2 ∂(alg ss'.1) :=
        sq_integral_le_integral_sq (alg ss'.1) (by fun_prop) fun w ↦ by
          have h1 := empiricalRisk_nonneg pred ss'.2 w
          have h2 := empiricalRisk_le_one pred ss'.2 w
          have h3 := empiricalRisk_nonneg pred ss'.1 w
          have h4 := empiricalRisk_le_one pred ss'.1 w
          rw [abs_le]; constructor <;> linarith
      have hsq_dist : ∫ w, (empiricalRisk pred ss'.2 w - empiricalRisk pred ss'.1 w) ^ 2
            ∂(alg ss'.1) ≤
          (∫ wHat, (empiricalRisk predHat ss'.2 wHat - empiricalRisk predHat ss'.1 wHat) ^ 2
            ∂(algHat ss'.1)) + ε := by
        let gW : W → ℝ := fun w ↦ empiricalRisk pred ss'.2 w - empiricalRisk pred ss'.1 w
        let gH : WHat → ℝ :=
          fun wHat ↦ empiricalRisk predHat ss'.2 wHat - empiricalRisk predHat ss'.1 wHat
        have hgW_bdd : ∀ w, |gW w| ≤ 1 := fun w ↦ by
          have h1 := empiricalRisk_nonneg pred ss'.2 w
          have h2 := empiricalRisk_le_one pred ss'.2 w
          have h3 := empiricalRisk_nonneg pred ss'.1 w
          have h4 := empiricalRisk_le_one pred ss'.1 w
          rw [abs_le]; constructor <;> dsimp [gW] <;> linarith
        have hgH_bdd : ∀ wHat, |gH wHat| ≤ 1 := fun wHat ↦ by
          have h1 := empiricalRisk_nonneg predHat ss'.2 wHat
          have h2 := empiricalRisk_le_one predHat ss'.2 wHat
          have h3 := empiricalRisk_nonneg predHat ss'.1 wHat
          have h4 := empiricalRisk_le_one predHat ss'.1 wHat
          rw [abs_le]; constructor <;> dsimp [gH] <;> linarith
        have hpt_sq : ∀ w wHat, (gW w) ^ 2 - (gH wHat) ^ 2 ≤ 2 * |gW w - gH wHat| :=
          fun w wHat ↦ by
            have hfac : (gW w) ^ 2 - (gH wHat) ^ 2 = (gW w + gH wHat) * (gW w - gH wHat) := by
              ring
            rw [hfac]
            calc (gW w + gH wHat) * (gW w - gH wHat)
                ≤ |gW w + gH wHat| * |gW w - gH wHat| := le_abs_self _ |>.trans_eq (abs_mul _ _)
              _ ≤ 2 * |gW w - gH wHat| := by
                  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                  calc |gW w + gH wHat| ≤ |gW w| + |gH wHat| := abs_add_le _ _
                    _ ≤ 1 + 1 := add_le_add (hgW_bdd w) (hgH_bdd wHat)
                    _ = 2 := by norm_num
        have hint_gW2 : Integrable (fun w ↦ (gW w) ^ 2) (alg ss'.1) :=
          Integrable.of_bound
            ((by fun_prop : Measurable fun w ↦ (gW w) ^ 2)).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun w ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact (sq_le_one_iff_abs_le_one _).mpr (hgW_bdd w))
        have hint_gH2 : Integrable (fun wHat ↦ (gH wHat) ^ 2) (algHat ss'.1) :=
          Integrable.of_bound
            ((by fun_prop : Measurable fun wHat ↦ (gH wHat) ^ 2)).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun wHat ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact (sq_le_one_iff_abs_le_one _).mpr (hgH_bdd wHat))
        have hm_abs : Measurable fun ww : W × WHat ↦ |gW ww.1 - gH ww.2| := by fun_prop
        have hint_abs : Integrable (fun ww : W × WHat ↦ |gW ww.1 - gH ww.2|)
            ((alg ss'.1).prod (algHat ss'.1)) :=
          Integrable.of_bound hm_abs.aestronglyMeasurable
            2 (Filter.Eventually.of_forall fun ww ↦ by
              rw [Real.norm_of_nonneg (abs_nonneg _)]
              exact (abs_sub _ _).trans (by linarith [hgW_bdd ww.1, hgH_bdd ww.2]))
        have hdiff_int :
            (∫ w, (gW w) ^ 2 ∂(alg ss'.1)) - (∫ wHat, (gH wHat) ^ 2 ∂(algHat ss'.1)) ≤
              2 * ∫ w, (∫ wHat, |gW w - gH wHat| ∂(algHat ss'.1)) ∂(alg ss'.1) := by
          let F : W × WHat → ℝ := fun ww ↦ (gW ww.1) ^ 2 - (gH ww.2) ^ 2
          have hint_F : Integrable F ((alg ss'.1).prod (algHat ss'.1)) :=
            Integrable.of_bound ((by fun_prop : Measurable F)).aestronglyMeasurable 2
              (Filter.Eventually.of_forall fun ww ↦ by
                rw [Real.norm_eq_abs]
                calc |(gW ww.1) ^ 2 - (gH ww.2) ^ 2|
                    ≤ |(gW ww.1) ^ 2| + |(gH ww.2) ^ 2| := abs_sub _ _
                  _ ≤ 1 + 1 := add_le_add
                      (by rw [abs_of_nonneg (sq_nonneg _)]
                          exact (sq_le_one_iff_abs_le_one _).mpr (hgW_bdd _))
                      (by rw [abs_of_nonneg (sq_nonneg _)]
                          exact (sq_le_one_iff_abs_le_one _).mpr (hgH_bdd _))
                  _ = 2 := by norm_num)
          have hLHS_eq :
              (∫ w, (gW w) ^ 2 ∂(alg ss'.1)) - (∫ wHat, (gH wHat) ^ 2 ∂(algHat ss'.1)) =
                ∫ w, (∫ wHat, F (w, wHat) ∂(algHat ss'.1)) ∂(alg ss'.1) := by
            have hinner : ∀ w : W, (∫ wHat, F (w, wHat) ∂(algHat ss'.1)) =
                (gW w) ^ 2 - ∫ wHat, (gH wHat) ^ 2 ∂(algHat ss'.1) := fun w ↦ by
              dsimp only [F]
              rw [integral_sub (integrable_const _) hint_gH2, integral_const, probReal_univ,
                smul_eq_mul, one_mul]
            simp_rw [hinner]
            rw [integral_sub hint_gW2 (integrable_const _), integral_const, probReal_univ,
              smul_eq_mul, one_mul]
          rw [hLHS_eq, ← integral_const_mul]
          refine integral_mono hint_F.integral_prod_left (hint_abs.integral_prod_left.const_mul 2)
            fun w ↦ ?_
          rw [← integral_const_mul]
          have hint_abs_w : Integrable (fun wHat ↦ |gW w - gH wHat|) (algHat ss'.1) :=
            Integrable.of_bound
              ((by fun_prop : Measurable fun wHat ↦ |gW w - gH wHat|)).aestronglyMeasurable 2
              (Filter.Eventually.of_forall fun wHat ↦ by
                rw [Real.norm_of_nonneg (abs_nonneg _)]
                exact (abs_sub _ _).trans (by linarith [hgW_bdd w, hgH_bdd wHat]))
          exact integral_mono ((integrable_const (gW w ^ 2)).sub hint_gH2)
            (hint_abs_w.const_mul 2) fun wHat ↦ hpt_sq w wHat
        linarith [hdist_pt]
      let κP_hat : Kernel WHat (Fin (2 * n) → Fin K) :=
        (predVecKernel predHat).comap
          (fun wHat ↦ (concatVec (fun i ↦ (ss'.1 i).1) (fun i ↦ (ss'.2 i).1), wHat)) (by fun_prop)
      have : IsMarkovKernel κP_hat := ⟨fun _ ↦ by rw [Kernel.comap_apply]; infer_instance⟩
      let κ₁ : WHat → Measure (Fin (2 * n) → Fin K) := fun wHat ↦
        predVecKernel predHat (concatVec (fun i ↦ (ss'.1 i).1) (fun i ↦ (ss'.2 i).1), wHat)
      let μ₂ : Measure (Fin (2 * n) → Fin K) := Q (concatVec ss'.1 ss'.2)
      have hm_kl : Measurable fun wHat : WHat ↦ klDiv (κ₁ wHat) μ₂ :=
        Kernel.measurable_klDiv κP_hat (Kernel.const WHat μ₂)
      have hae_fin : ∀ᵐ wHat ∂(algHat ss'.1), klDiv (κ₁ wHat) μ₂ ≠ ⊤ :=
        (ae_lt_top hm_kl hD).mono fun _ h ↦ h.ne
      have hint_kl : Integrable (fun wHat ↦ (klDiv (κ₁ wHat) μ₂).toReal) (algHat ss'.1) :=
        integrable_toReal_of_lintegral_ne_top hm_kl.aemeasurable hD
      have hint_gH2 : Integrable (fun wHat ↦
          (empiricalRisk predHat ss'.2 wHat - empiricalRisk predHat ss'.1 wHat) ^ 2)
          (algHat ss'.1) :=
        Integrable.of_bound ((by fun_prop : Measurable fun wHat ↦
          (empiricalRisk predHat ss'.2 wHat -
            empiricalRisk predHat ss'.1 wHat) ^ 2)).aestronglyMeasurable
          1 (Filter.Eventually.of_forall fun wHat ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one, abs_le]
            have h1 := empiricalRisk_nonneg predHat ss'.2 wHat
            have h2 := empiricalRisk_le_one predHat ss'.2 wHat
            have h3 := empiricalRisk_nonneg predHat ss'.1 wHat
            have h4 := empiricalRisk_le_one predHat ss'.1 wHat
            constructor <;> linarith)
      have hpt_hat : ∀ᵐ wHat ∂(algHat ss'.1),
          ((2 * (n : ℝ) - 1) / 4) *
              (empiricalRisk predHat ss'.2 wHat - empiricalRisk predHat ss'.1 wHat) ^ 2 ≤
            (klDiv (κ₁ wHat) μ₂).toReal + Real.log (quadRademacherMGF Q ss'.2 ss'.1) :=
        hae_fin.mono fun wHat hw ↦
          empiricalRisk_sub_sq_le_klDiv_add_log predHat Q hn ss'.2 ss'.1 wHat hw
      have hint_hat_le := integral_mono_ae (hint_gH2.const_mul _)
        (hint_kl.add (integrable_const _)) hpt_hat
      change ∫ wHat, ((2 * (n : ℝ) - 1) / 4) *
          (empiricalRisk predHat ss'.2 wHat - empiricalRisk predHat ss'.1 wHat) ^ 2
            ∂(algHat ss'.1) ≤
        ∫ wHat, ((klDiv (κ₁ wHat) μ₂).toReal + Real.log (quadRademacherMGF Q ss'.2 ss'.1))
          ∂(algHat ss'.1) at hint_hat_le
      rw [integral_const_mul, integral_add hint_kl (integrable_const _), integral_const,
        probReal_univ, smul_eq_mul, one_mul] at hint_hat_le
      have hD_toReal : ∫ wHat, (klDiv (κ₁ wHat) μ₂).toReal ∂(algHat ss'.1) = Dbar.toReal :=
        MeasureTheory.integral_toReal hm_kl.aemeasurable (hae_fin.mono fun _ h ↦ h.lt_top)
      have hlog_le : Real.log (quadRademacherMGF Q ss'.2 ss'.1) ≤
          Real.log (√(8 * (n : ℝ)) / δ) :=
        Real.log_le_log (zero_lt_one.trans_le (one_le_quadRademacherMGF Q hn ss'.2 ss'.1)) h_mgf
      have hgap_hat_sq : ∫ wHat, (empiricalRisk predHat ss'.2 wHat -
          empiricalRisk predHat ss'.1 wHat) ^ 2 ∂(algHat ss'.1) ≤
          (4 / (2 * (n : ℝ) - 1)) * (Dbar.toReal + Real.log (√(8 * (n : ℝ)) / δ)) := by
        have hstep : ((2 * (n : ℝ) - 1) / 4) * ∫ wHat, (empiricalRisk predHat ss'.2 wHat -
            empiricalRisk predHat ss'.1 wHat) ^ 2 ∂(algHat ss'.1) ≤
            Dbar.toReal + Real.log (√(8 * (n : ℝ)) / δ) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hstep hc_pos.le
        have hcancel : (4 / (2 * (n : ℝ) - 1)) * (((2 * (n : ℝ) - 1) / 4) *
            ∫ wHat, (empiricalRisk predHat ss'.2 wHat -
              empiricalRisk predHat ss'.1 wHat) ^ 2 ∂(algHat ss'.1)) =
            ∫ wHat, (empiricalRisk predHat ss'.2 wHat -
              empiricalRisk predHat ss'.1 wHat) ^ 2 ∂(algHat ss'.1) := by field_simp
        linarith
      have hε_nn : 0 ≤ ε := by
        have hint_nn : 0 ≤ ∫ w, (∫ wHat,
            |(empiricalRisk pred ss'.2 w - empiricalRisk pred ss'.1 w) -
              (empiricalRisk predHat ss'.2 wHat - empiricalRisk predHat ss'.1 wHat)|
            ∂(algHat ss'.1)) ∂(alg ss'.1) :=
          integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
        linarith [hdist_pt]
      have hgap_le_sqrt :
          ∫ w, (empiricalRisk pred ss'.2 w - empiricalRisk pred ss'.1 w) ∂(alg ss'.1) ≤
            √((4 / (2 * (n : ℝ) - 1)) *
              (Dbar.toReal + Real.log (√(8 * (n : ℝ)) / δ)) + ε) :=
        (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
      have hrew : ((ENNReal.ofReal (4 / (2 * (n : ℝ) - 1)) *
          (Dbar + ENNReal.ofReal (Real.log (√(8 * (n : ℝ)) / δ))) +
          ENNReal.ofReal ε) ^ (1 / 2 : ℝ) : ℝ≥0∞) =
          ENNReal.ofReal (√((4 / (2 * (n : ℝ) - 1)) *
            (Dbar.toReal + Real.log (√(8 * (n : ℝ)) / δ)) + ε)) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hD]
        rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg hlog8n_pos.le,
          ← ENNReal.ofReal_mul hc_pos.le,
          ← ENNReal.ofReal_add (by positivity) hε_nn,
          ennreal_rpow_half_eq_ofReal_sqrt (by positivity)]
      rw [hrew, EReal.coe_ennreal_ofReal, max_eq_left (Real.sqrt_nonneg _), EReal.coe_le_coe_iff]
      linarith

/-- **Lossy Type-I high-probability generalization bound** (`\label{th:labelTailLossy}` specialized
to any fixed compressed Markov kernel `algHat` satisfying the empirical-gap distortion bound):
with probability at least `1 - δ` over `(S, S') ~ sampleMeasure μ n × sampleMeasure μ n`,
$\mathbb{E}_{W \sim P_{W|S}}[\mathrm{gen}(S, W)] \le \sqrt{\frac{\log(2/\delta)}{2n}} +
\sqrt{\frac{4}{2n-1} (\mathbb{E}_{\hat{W} \sim P_{\hat{W}|S}}[D_{\mathrm{KL}}(P_{\hat{Y}|X,
\hat{W}}^{\otimes 2n} \Vert Q)] + \log(\sqrt{8n}/\delta)) + \epsilon}$. -/
theorem label_tail_bound_lossy_typeI (μ : Measure (X × Fin K)) [IsProbabilityMeasure μ]
    (alg : Kernel (Fin n → X × Fin K) W) [IsMarkovKernel alg]
    (pred : Kernel (X × W) (Fin K)) [IsMarkovKernel pred] (hn : 0 < n)
    (algHat : Kernel (Fin n → X × Fin K) WHat) [IsMarkovKernel algHat]
    (predHat : Kernel (X × WHat) (Fin K)) [IsMarkovKernel predHat]
    (Q : Kernel (Fin (2 * n) → X × Fin K) (Fin (2 * n) → Fin K)) [IsMarkovKernel Q]
    (hQ : IsTypeISymmetric Q) {ε δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ s s' : Fin n → X × Fin K,
      ∫ w, (∫ wHat, |(empiricalRisk pred s' w - empiricalRisk pred s w) -
          (empiricalRisk predHat s' wHat - empiricalRisk predHat s wHat)| ∂(algHat s))
        ∂(alg s) ≤ ε / 2) :
    1 - δ ≤ ((sampleMeasure μ n).prod (sampleMeasure μ n)).real
      {ss' | (((∫ w, genError μ pred ss'.1 w ∂(alg ss'.1) : ℝ) : EReal) ≤
        ↑(√(Real.log (2 / δ) / (2 * (n : ℝ)))) +
          (((ENNReal.ofReal (4 / (2 * (n : ℝ) - 1)) *
            ((∫⁻ wHat, klDiv
              (predVecKernel predHat
                (concatVec (fun i ↦ (ss'.1 i).1) (fun i ↦ (ss'.2 i).1), wHat))
              (Q (concatVec ss'.1 ss'.2)) ∂(algHat ss'.1)) +
              ENNReal.ofReal (Real.log (√(8 * (n : ℝ)) / δ))) +
            ENNReal.ofReal ε) ^ (1 / 2 : ℝ) : ℝ≥0∞) : EReal))} := by
  refine (label_tail_bound_lossy_typeI_iInf μ alg pred hn predHat Q hQ ε hδ).trans
    (measureReal_mono fun ss' hss' ↦ ?_)
  dsimp only [Set.mem_ofPred_eq] at hss' ⊢
  exact hss'.trans (add_le_add le_rfl
    (iInf_le_of_le algHat (iInf_le_of_le (inferInstance : IsMarkovKernel algHat)
      (iInf_le _ (hdist ss'.1 ss'.2)))))

end LossyTypeIBounds

/-- **Non-degenerate lossless/lossy achievable-rate and tail-bound witness**: for `n = 1`, `K = 2`,
`X = W = Fin 2`, uniform product distribution `μ` on `Fin 2 × Fin 2` (with uniform label marginal),
non-trivial stochastic sample-dependent `alg`, non-trivial feature-and-hypothesis predictor `pred`,
uniform Type-I rearrangement `typeIRearrPMF 1`, and Type-I symmetric uniform i.i.d. prior
`Q = constPiPrior 1 _ (ProbabilityTheory.uniformOn Set.univ)`, rate `R = 2 * Real.log 2` is both
losslessly achievable and lossily achievable at distortion `ε = 1 / 4` (via the full `Finset.univ`
codebook of size `4 ^ m = exp (m * R)` and `δ m = 0`), and `label_tail_bound_lossy_typeI` holds for
all `δ > 0` with `algHat = alg`. -/
theorem exists_lossless_and_lossy_achievable_rate :
    ∃ (μ : Measure (Fin 2 × Fin 2)) (_ : IsProbabilityMeasure μ)
      (alg : Kernel (Fin 1 → Fin 2 × Fin 2) (Fin 2)) (_ : IsMarkovKernel alg)
      (pred : Kernel (Fin 2 × Fin 2) (Fin 2)) (_ : IsMarkovKernel pred)
      (Q : Kernel (Fin (2 * 1) → Fin 2 × Fin 2) (Fin (2 * 1) → Fin 2)) (_ : IsMarkovKernel Q),
      labelMarginal μ = ProbabilityTheory.uniformOn Set.univ ∧
      alg (fun _ ↦ (0, 0)) ≠ alg (fun _ ↦ (0, 1)) ∧
      pred (0, 0) ≠ pred (0, 1) ∧
      pred (0, 0) ≠ pred (1, 0) ∧
      IsTypeISymmetric Q ∧
      IsLosslessAchievableRate μ alg pred (typeIRearrPMF 1) (2 * Real.log 2) ∧
      IsLossyAchievableRate μ alg pred (typeIRearrPMF 1) (1 / 4) (2 * Real.log 2) ∧
      (∀ {δ : ℝ}, 0 < δ →
        1 - δ ≤ ((sampleMeasure μ 1).prod (sampleMeasure μ 1)).real
          {ss' | (((∫ w, genError μ pred ss'.1 w ∂(alg ss'.1) : ℝ) : EReal) ≤
            ↑(√(Real.log (2 / δ) / (2 * (1 : ℝ)))) +
              (((ENNReal.ofReal (4 / (2 * (1 : ℝ) - 1)) *
                ((∫⁻ wHat, klDiv
                  (predVecKernel pred
                    (concatVec (fun i ↦ (ss'.1 i).1) (fun i ↦ (ss'.2 i).1), wHat))
                  (Q (concatVec ss'.1 ss'.2)) ∂(alg ss'.1)) +
                  ENNReal.ofReal (Real.log (√(8 * (1 : ℝ)) / δ))) +
                ENNReal.ofReal (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) : ℝ≥0∞) : EReal))}) := by
  let u2 : Measure (Fin 2) := ProbabilityTheory.uniformOn Set.univ
  let μ : Measure (Fin 2 × Fin 2) := u2.prod u2
  have hμ_lbl : labelMarginal μ = u2 := by
    rw [labelMarginal_def]
    exact Measure.snd_prod
  let alg : Kernel (Fin 1 → Fin 2 × Fin 2) (Fin 2) :=
    ⟨fun s ↦ (31 / 32 : ℝ≥0) • Measure.dirac ((s 0).1 + (s 0).2) +
      (1 / 32 : ℝ≥0) • Measure.dirac (1 + ((s 0).1 + (s 0).2)), measurable_of_countable _⟩
  have halg_markov : IsMarkovKernel alg := ⟨fun s ↦ ⟨by
    change ((31 / 32 : ℝ≥0) • Measure.dirac ((s 0).1 + (s 0).2) +
      (1 / 32 : ℝ≥0) • Measure.dirac (1 + ((s 0).1 + (s 0).2))) Set.univ = 1
    simp only [add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one,
      ← ENNReal.coe_add]
    norm_num⟩⟩
  have halg_nontriv : alg (fun _ ↦ (0, 0)) ≠ alg (fun _ ↦ (0, 1)) := by
    intro heq
    have h0 := congrArg (fun m : Measure (Fin 2) ↦ m.real {(0 : Fin 2)}) heq
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h11 : (1 + (1 : Fin 2)) = 0 := by decide
    simp only [alg, Kernel.coe_mk, add_zero, zero_add, Measure.real, add_apply,
      Measure.coe_nnreal_smul_apply, Measure.dirac_apply' _ (measurableSet_singleton (0 : Fin 2)),
      Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, ite_true, h10, h11, ite_false,
      mul_one, mul_zero, add_zero, zero_add, ENNReal.coe_toReal] at h0
    norm_num at h0
  let pred : Kernel (Fin 2 × Fin 2) (Fin 2) :=
    Kernel.deterministic (fun xw : Fin 2 × Fin 2 ↦ xw.1 + xw.2) (measurable_of_countable _)
  have hpred_nontriv₁ : pred (0, 0) ≠ pred (0, 1) := by
    intro heq
    have h0 := congrArg (fun m : Measure (Fin 2) ↦ m {(0 : Fin 2)}) heq
    simp [pred, Kernel.deterministic_apply] at h0
  have hpred_nontriv₂ : pred (0, 0) ≠ pred (1, 0) := by
    intro heq
    have h0 := congrArg (fun m : Measure (Fin 2) ↦ m {(0 : Fin 2)}) heq
    simp [pred, Kernel.deterministic_apply] at h0
  let Q : Kernel (Fin (2 * 1) → Fin 2 × Fin 2) (Fin (2 * 1) → Fin 2) :=
    constPiPrior 1 (Fin 2 × Fin 2) u2
  have hQ_sym : IsTypeISymmetric Q := (isTypeIISymmetric_constPiPrior u2).isTypeISymmetric
  have hlossless : IsLosslessAchievableRate μ alg pred (typeIRearrPMF 1) (2 * Real.log 2) := by
    rw [isLosslessAchievableRate_def]
    refine ⟨mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)),
      fun _ ↦ Finset.univ, fun _ ↦ 0, fun m _ ↦ ?_, tendsto_const_nhds, fun m _ ↦ ?_⟩
    · have hcard : ((Finset.univ : Finset (Fin m → Fin (2 * 1) → Fin 2)).card : ℝ) =
          (4 : ℝ) ^ m := by
        simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
          Finset.prod_const, Nat.cast_pow, Nat.cast_ofNat]
        norm_num
      have hexp2 : Real.exp (2 * Real.log 2) = 4 := by
        rw [show (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) by
              rw [Real.log_pow]; norm_num,
          Real.exp_log (by norm_num)]
        norm_num
      rw [hcard, Real.exp_nat_mul, hexp2]
    · have huniv : {ω : Fin m → BlockOutcome 1 2 | (fun b ↦ (ω b).2.1) ∈
          (Finset.univ : Finset (Fin m → Fin (2 * 1) → Fin 2))} = Set.univ := by
        ext ω; simp
      rw [huniv, probReal_univ]; norm_num
  have hlossy : IsLossyAchievableRate μ alg pred (typeIRearrPMF 1) (1 / 4) (2 * Real.log 2) :=
    hlossless.isLossyAchievableRate (by norm_num)
  have hdist : ∀ s s' : Fin 1 → Fin 2 × Fin 2,
      ∫ w, (∫ wHat, |(empiricalRisk pred s' w - empiricalRisk pred s w) -
          (empiricalRisk pred s' wHat - empiricalRisk pred s wHat)| ∂(alg s))
        ∂(alg s) ≤ (1 / 4 : ℝ) / 2 := fun s s' ↦ by
    let g : Fin 2 → ℝ := fun w ↦ empiricalRisk pred s' w - empiricalRisk pred s w
    have hg_bdd : ∀ w : Fin 2, |g w| ≤ 1 := fun w ↦ by
      rw [abs_le]
      exact ⟨by linarith [empiricalRisk_nonneg pred s' w, empiricalRisk_le_one pred s w],
        by linarith [empiricalRisk_le_one pred s' w, empiricalRisk_nonneg pred s w]⟩
    have hdiff_bdd : ∀ w wHat : Fin 2, |g w - g wHat| ≤ 2 := fun w wHat ↦
      (abs_sub _ _).trans (by linarith [hg_bdd w, hg_bdd wHat])
    let a : Fin 2 := (s 0).1 + (s 0).2
    let b : Fin 2 := 1 + a
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦
      match x with
      | ⟨0, _⟩ => Or.inl rfl
      | ⟨1, _⟩ => Or.inr rfl
    have hab : a ≠ b := by
      rcases hfin2 a with ha | ha <;> simp [b, ha]
    have huniv : (Finset.univ : Finset (Fin 2)) = {a, b} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases hfin2 x with rfl | rfl <;> rcases hfin2 a with ha | ha <;> simp [b, ha]
    have ha_real : (alg s).real {a} = 31 / 32 := by
      change ((31 / 32 : ℝ≥0) • Measure.dirac a + (1 / 32 : ℝ≥0) • Measure.dirac b).real {a} = _
      rw [Measure.real, add_apply, Measure.coe_nnreal_smul_apply,
        Measure.coe_nnreal_smul_apply,
        Measure.dirac_apply' a (measurableSet_singleton a),
        Set.indicator_of_mem (Set.mem_singleton a),
        Measure.dirac_apply' b (measurableSet_singleton a),
        Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hab.symm),
        Pi.one_apply, mul_one, mul_zero, add_zero, ENNReal.coe_toReal]
      norm_num
    have hb_real : (alg s).real {b} = 1 / 32 := by
      change ((31 / 32 : ℝ≥0) • Measure.dirac a + (1 / 32 : ℝ≥0) • Measure.dirac b).real {b} = _
      rw [Measure.real, add_apply, Measure.coe_nnreal_smul_apply,
        Measure.coe_nnreal_smul_apply,
        Measure.dirac_apply' a (measurableSet_singleton b),
        Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hab),
        Measure.dirac_apply' b (measurableSet_singleton b),
        Set.indicator_of_mem (Set.mem_singleton b),
        Pi.one_apply, mul_zero, mul_one, zero_add, ENNReal.coe_toReal]
      norm_num
    have hint_inner : ∀ w : Fin 2,
        (∫ wHat, |g w - g wHat| ∂(alg s)) =
          (31 / 32 : ℝ) * |g w - g a| + (1 / 32 : ℝ) * |g w - g b| := fun w ↦ by
      rw [integral_fintype Integrable.of_finite]
      simp_rw [smul_eq_mul]
      rw [huniv, Finset.sum_pair hab, ha_real, hb_real]
    have hint_outer :
        (∫ w, (∫ wHat, |g w - g wHat| ∂(alg s)) ∂(alg s)) =
          (31 / 32 : ℝ) * ((1 / 32 : ℝ) * |g a - g b|) +
            (1 / 32 : ℝ) * ((31 / 32 : ℝ) * |g b - g a|) := by
      simp_rw [hint_inner]
      rw [integral_fintype Integrable.of_finite]
      simp_rw [smul_eq_mul]
      rw [huniv, Finset.sum_pair hab, ha_real, hb_real]
      simp only [sub_self, abs_zero, mul_zero, zero_add, add_zero]
    change ∫ w, (∫ wHat, |g w - g wHat| ∂(alg s)) ∂(alg s) ≤ (1 / 4 : ℝ) / 2
    rw [hint_outer]
    have h1 := hdiff_bdd a b
    have h2 := hdiff_bdd b a
    linarith
  refine ⟨μ, inferInstance, alg, halg_markov, pred, inferInstance, Q, inferInstance,
    hμ_lbl, halg_nontriv, hpred_nontriv₁, hpred_nontriv₂, hQ_sym, hlossless, hlossy, ?_⟩
  intro δ hδ
  have htail := label_tail_bound_lossy_typeI μ alg pred zero_lt_one alg pred Q hQ_sym
    (ε := 1 / 4) hδ hdist
  rw [Nat.cast_one] at htail
  exact htail

end Papers.arxiv_2402_03254
