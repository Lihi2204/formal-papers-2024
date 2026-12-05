module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Minimal Communication-Cost Statistical Learning", arXiv:2406.08193 (v1),
   https://arxiv.org/abs/2406.08193v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08193.PACBayesBound
public import Papers.arxiv_2406_08193.StreamORCGeneralization

/-!
# In-Expectation Performance: Remark 4, Combined Theorem 1, and Non-Vacuous Witness

This module re-exports the PAC-Bayes exponential moment and Theorem 1 Part ii generalization bounds
from `PACBayesBound` and `StreamORCGeneralization`, and proves repaired Remark 4 Eq. (7)
(`remark_original_genError_expectation`), its Case-1 counterexample
(`errata_remark4_counterexample`), the combined Theorem 1 (`theorem_expectation`, lines
127–164), and the joint non-vacuous witness
(`exists_nonvacuous_in_expectation_witness`) of `arXiv:2406.08193v1`.

## Main declarations

* `Papers.arxiv_2406_08193.condKLMean`
* `Papers.arxiv_2406_08193.condRateParam`
* `Papers.arxiv_2406_08193.remark_original_genError_expectation`
* `Papers.arxiv_2406_08193.errata_remark4_counterexample`
* `Papers.arxiv_2406_08193.theorem_expectation`
* `Papers.arxiv_2406_08193.exists_nonvacuous_in_expectation_witness`

## Source correspondence

* `main.tex`, Section III (`\label{th:expectation}`, lines 127–188,
  Eqs. (5)–(7)) and Section V (`\label{pr:expectation}`, lines 295–329).

## Formalization notes

* The stream ORC scheme uses variable codebook size $M_w = \lceil e^{L_w + t} \rceil$
  (`orcStreamSize`), adding $\log 2 / (2n - 1)$ inside the square root in `thm1_part_ii_genError`
  and `thm1_part_ii_genError_noPrecision` via $\log \lceil e^{L_w + t} \rceil \le L_w + t + \log 2$.
* Theorem 1 Part ii (`thm1_part_ii_genError`) and Remark 4 Eq. (7)
  (`remark_original_genError_expectation`) retain the mean quantization distance terms
  $+ 4 \mathfrak{L} \sup_{\nu_W \in \mathcal{G}_\delta(W)} \mathbb{E}_{\nu_W}[\mathfrak{I}(W)]$
  and $+ 4 \mathfrak{L} \mathbb{E}_{P_{W|S}}[\mathfrak{I}(W)]$ whenever $\mathfrak{I}(W) > 0$;
  `errata_remark4_counterexample` proves that the unshifted Eq. (7) fails on an explicit finite
  example with $\mathfrak{I}(W) = 1 > 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_08193

open MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Papers.arxiv_2406_08193

/-! ### 3. Remark 4 and Case-1 Counterexample -/

section Remark4AndCounterexample

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] [NormedAddCommGroup W]
  [OpensMeasurableSpace W]

/-- Sample-conditioned expected KL divergence $C_S$ from Remark 4 (`main.tex`, line 179). -/
def condKLMean {n : ℕ} (P_W_S : Kernel (Fin n → Z) W) (P : Kernel W W) (Q : Measure W)
    (s : Fin n → Z) : ℝ := ∫ w, pointwiseKL P Q w ∂(P_W_S s)

omit [NormedAddCommGroup W] [OpensMeasurableSpace W] in
/-- Definitional unfolding of `condKLMean`. -/
theorem condKLMean_def {n : ℕ} (P_W_S : Kernel (Fin n → Z) W) (P : Kernel W W) (Q : Measure W)
    (s : Fin n → Z) : condKLMean P_W_S P Q s = ∫ w, pointwiseKL P Q w ∂(P_W_S s) := by rfl

omit [NormedAddCommGroup W] [OpensMeasurableSpace W] in
/-- `condKLMean` is nonnegative everywhere. -/
theorem condKLMean_nonneg {n : ℕ} (P_W_S : Kernel (Fin n → Z) W) (P : Kernel W W) (Q : Measure W)
    (s : Fin n → Z) : 0 ≤ condKLMean P_W_S P Q s :=
  integral_nonneg fun w ↦ pointwiseKL_nonneg P Q w

/-- Sample-conditioned rate parameter $t_S \coloneqq \min(t, \log(C_S + 1) + 4)$ (`main.tex`,
line 180). -/
def condRateParam {n : ℕ} (P_W_S : Kernel (Fin n → Z) W) (P : Kernel W W) (Q : Measure W) (t : ℝ)
    (s : Fin n → Z) : ℝ := min t (Real.log (condKLMean P_W_S P Q s + 1) + 4)

omit [NormedAddCommGroup W] [OpensMeasurableSpace W] in
/-- Definitional unfolding of `condRateParam`. -/
theorem condRateParam_def {n : ℕ} (P_W_S : Kernel (Fin n → Z) W) (P : Kernel W W) (Q : Measure W)
    (t : ℝ) (s : Fin n → Z) :
    condRateParam P_W_S P Q t s = min t (Real.log (condKLMean P_W_S P Q s + 1) + 4) := by rfl

omit [NormedAddCommGroup W] [OpensMeasurableSpace W] in
/-- For $t \ge 0$, `condRateParam` is nonnegative. -/
theorem condRateParam_nonneg {n : ℕ} (P_W_S : Kernel (Fin n → Z) W) (P : Kernel W W) (Q : Measure W)
    {t : ℝ} (ht : 0 ≤ t) (s : Fin n → Z) : 0 ≤ condRateParam P_W_S P Q t s := by
  rw [condRateParam_def, le_min_iff]
  exact ⟨ht, by linarith [Real.log_nonneg (by linarith [condKLMean_nonneg P_W_S P Q s] :
    1 ≤ condKLMean P_W_S P Q s + 1)]⟩

/-- **Repaired Remark 4 (Conditional Generalization Bound for the Original Model, Eq. (7))**
(`main.tex`, lines 172–183):
retains the mean quantization distance term $+ 4\mathfrak{L}\mathbb{E}_{P_{W|S}}[\mathfrak{I}(W)]$.
-/
theorem remark_original_genError_expectation (μ : Measure Z) [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 1 ≤ n) (P_W_S : Kernel (Fin n → Z) W) [IsMarkovKernel P_W_S] (P : Kernel W W)
    [IsMarkovKernel P] (Q : Measure W) [IsProbabilityMeasure Q] {ℓ : Z → W → ℝ} {L : ℝ}
    (hℓ : IsUnitBoundedLoss ℓ) (hL : IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L)
    (hℓ_meas : Measurable (Function.uncurry ℓ)) {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ)
    (hkl : ∀ w, klDiv (P w) Q ≠ ⊤) (hKL_int : ∀ s, Integrable (pointwiseKL P Q) (P_W_S s))
    (hI_int : ∀ s, Integrable (quantizationMeanDist P) (P_W_S s))
    (hI_dist : ∀ s, ∀ᵐ w ∂(P_W_S s), Integrable (fun x ↦ ‖w - x‖) (P w)) :
    1 - δ ≤ (sampleMeasure μ n).real {s : Fin n → Z |
      ∫ w, genError μ ℓ s w ∂(P_W_S s) ≤
        Real.sqrt ((condKLMean P_W_S P Q s + condRateParam P_W_S P Q t s +
          Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) / (2 * (n : ℝ) - 1) +
          4 * L * ∫ w, quantizationMeanDist P w ∂(P_W_S s))} := by
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have ha_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
  refine prob_compl_pacBayes_ge μ hn Q hℓ hL hL_nn hℓ_meas hδ fun s hs ↦ ?_
  have hgen_meas : Measurable (fun w : W ↦ genError μ ℓ s w) :=
    (measurable_genErr μ hℓ hL hL_nn hℓ_meas).comp (measurable_const.prodMk measurable_id)
  have hℓ_int : ∀ w' : W, Integrable (fun z ↦ ℓ z w') μ := fun w' ↦ hℓ.integrable
    (hℓ_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hgen_sq_Icc : ∀ w', genError μ ℓ s w' ^ 2 ∈ Icc (0 : ℝ) 1 := fun w' ↦ ⟨sq_nonneg _, by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (hℓ.abs_genError_le_one (μ := μ) s w') 2⟩
  have hgen_sq_int : Integrable (fun w : W ↦ genError μ ℓ s w ^ 2) (P_W_S s) :=
    Integrable.of_mem_Icc 0 1 (hgen_meas.pow_const 2).aemeasurable (ae_of_all _ hgen_sq_Icc)
  have hgen2 : MemLp (fun w : W ↦ genError μ ℓ s w) 2 (P_W_S s) :=
    (memLp_two_iff_integrable_sq hgen_meas.aestronglyMeasurable).mpr hgen_sq_int
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hgen2
    (memLp_const (1 : ℝ) (μ := P_W_S s))
  simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs
  have hae : ∀ᵐ w ∂(P_W_S s), genError μ ℓ s w ^ 2 ≤
      (pointwiseKL P Q w + Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) / (2 * (n : ℝ) - 1) +
        4 * L * quantizationMeanDist P w := by
    refine (hI_dist s).mono fun w hw_dist ↦ ?_
    have hPw_sq_int : Integrable (fun w' : W ↦ genError μ ℓ s w' ^ 2) (P w) :=
      Integrable.of_mem_Icc 0 1 (hgen_meas.pow_const 2).aemeasurable (ae_of_all _ hgen_sq_Icc)
    have hpt_lip : ∀ w' : W,
        genError μ ℓ s w ^ 2 ≤ genError μ ℓ s w' ^ 2 + 4 * L * ‖w - w'‖ := fun w' ↦ by
      have hsub := sq_genError_decodeModel_sub_sq_le hℓ hL hL_nn s (fun _ : Fin 1 ↦ w') 0
        (w - w') (hℓ_int _) (hℓ_int _)
      simp only [decodeModel_def, add_sub_cancel] at hsub; linarith
    have hint_w : genError μ ℓ s w ^ 2 ≤
        (∫ w', genError μ ℓ s w' ^ 2 ∂(P w)) + 4 * L * quantizationMeanDist P w := by
      have hmono := integral_mono (integrable_const (genError μ ℓ s w ^ 2))
        (hPw_sq_int.fun_add (hw_dist.const_mul (4 * L))) hpt_lip
      rw [integral_const, probReal_univ, one_smul,
        integral_add hPw_sq_int (hw_dist.const_mul (4 * L)), integral_const_mul] at hmono
      exact hmono
    have hdv := integral_sq_genError_le_of_pacBayesExpMoment_le μ hn Q (P w) hℓ hL hL_nn hℓ_meas s
      (not_lt.mp hs) (hkl w)
    have hkl_le : (klDiv (P w) Q).toReal ≤ pointwiseKL P Q w := le_rfl
    have hdiv_le : ((klDiv (P w) Q).toReal + Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) /
          (2 * (n : ℝ) - 1) ≤
        (pointwiseKL P Q w + Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) / (2 * (n : ℝ) - 1) :=
      div_le_div_of_nonneg_right (add_le_add hkl_le le_rfl) ha_pos.le
    linarith
  have hrhs_int : Integrable (fun w ↦
      (pointwiseKL P Q w + Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) / (2 * (n : ℝ) - 1) +
        4 * L * quantizationMeanDist P w) (P_W_S s) :=
    (((hKL_int s).fun_add (integrable_const _)).div_const _).fun_add ((hI_int s).const_mul _)
  have hint_le := (integral_mono_ae hgen_sq_int hrhs_int hae).trans_eq (by
    rw [integral_add (((hKL_int s).fun_add (integrable_const _)).div_const _)
        ((hI_int s).const_mul (4 * L)),
      integral_div, integral_add (hKL_int s) (integrable_const _), integral_const, probReal_univ,
      one_smul, ← condKLMean_def, integral_const_mul])
  have ht_S_nn := condRateParam_nonneg P_W_S P Q ht s
  have hdiv_le : (condKLMean P_W_S P Q s + Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) /
        (2 * (n : ℝ) - 1) ≤
      (condKLMean P_W_S P Q s + condRateParam P_W_S P Q t s +
        Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) / (2 * (n : ℝ) - 1) :=
    div_le_div_of_nonneg_right (by linarith) ha_pos.le
  simp only [mem_ofPred_eq]; exact Real.le_sqrt_of_sq_le (by linarith)

private lemma card_sdiff_image_ge_40 (s : Fin 10 → Fin 50) :
    40 ≤ ((Finset.univ : Finset (Fin 50)) \ Finset.univ.image s).card := by
  have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 50)) (Finset.univ.image s)
  have h2 := Finset.card_le_card (Finset.inter_subset_right :
    Finset.univ ∩ Finset.univ.image s ⊆ Finset.univ.image s)
  have h3 : (Finset.univ.image s).card ≤ 10 := Finset.card_image_le.trans (by simp)
  have h4 : (Finset.univ : Finset (Fin 50)).card = 50 := by simp
  omega

private lemma cex_harg_lt : Real.sqrt (2 * (10 : ℝ)) / (1 / 2 : ℝ) < 9 := by
  rw [one_div, div_inv_eq_mul, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]
  have hsq : (Real.sqrt (2 * (10 : ℝ)) * 2) ^ 2 = 80 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (2 * (10 : ℝ)) * 2), hsq]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma cex_rhs_lt_four_fifths (C R M V J : ℝ) (hC : C = 0) (hR : R = 4)
    (hM : M = Real.exp (-10)) (hV : V = Real.exp (-10)) (hJ : J = 1) :
    Real.sqrt ((C + R + Real.log (Real.sqrt (2 * (10 : ℝ)) / (1 / 2 : ℝ))) / (2 * (10 : ℝ) - 1) +
      (2 * M + 8 * Real.sqrt (1 * J * V))) < 4 / 5 := by
  have hexp_gt : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog_nn : 0 ≤ Real.log (Real.sqrt (2 * (10 : ℝ)) / (1 / 2 : ℝ)) := by
    refine Real.log_nonneg ?_
    rw [one_div, div_inv_eq_mul]
    nlinarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2 * 10)]
  have hlog_lt : Real.log (Real.sqrt (2 * (10 : ℝ)) / (1 / 2 : ℝ)) < 3 := by
    have h9_exp : (9 : ℝ) < Real.exp 3 := by
      have hp : (5 / 2 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
        pow_lt_pow_left₀ hexp_gt (by norm_num) (by decide)
      rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
    exact (Real.log_lt_log (by positivity) cex_harg_lt).trans
      ((Real.log_lt_iff_lt_exp (by norm_num)).mpr h9_exp)
  have hexp10_lt : Real.exp (-10) < (2 / 5 : ℝ) ^ 10 := by
    rw [show Real.exp (-10) = (Real.exp 1)⁻¹ ^ (10 : ℕ) by
      rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg]; norm_num]
    exact pow_lt_pow_left₀ (inv_lt_of_inv_lt₀ (by norm_num) (by linarith))
      (inv_nonneg.mpr (Real.exp_pos 1).le) (by decide)
  have hsqrt_exp10 : Real.sqrt (1 * 1 * Real.exp (-10)) < (2 / 5 : ℝ) ^ 5 := by
    rw [one_mul, one_mul, show (-10 : ℝ) = -5 + -5 by norm_num, Real.exp_add, ← sq,
      Real.sqrt_sq (Real.exp_pos _).le, show Real.exp (-5) = (Real.exp 1)⁻¹ ^ (5 : ℕ) by
        rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg]; norm_num]
    exact pow_lt_pow_left₀ (inv_lt_of_inv_lt₀ (by norm_num) (by linarith))
      (inv_nonneg.mpr (Real.exp_pos 1).le) (by decide)
  rw [hC, hR, hM, hV, hJ, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  norm_num at hexp10_lt hsqrt_exp10
  exact Real.sqrt_lt_sqrt (by positivity) (by norm_num at hlog_lt ⊢; linarith)

/-- **Case-1 Counterexample to Unshifted Remark 4 Eq. (7) (`main.tex`, line 175)** when
$\mathfrak{I}(W) > 0$: with $Z = \mathrm{Fin}\, 50$, uniform $\mu$, $n = 10$, $W = \mathrm{Fin}\, 50
\to \mathbb{R}$, $\ell(z, w) = \max(0, \min(1, w_z))$, $P_{W\mid S}(s) = \delta_{\mathbf{1}_{z
\notin
\mathrm{range}(s)}}$, $P = \mathrm{const}(\delta_0)$, $Q = \delta_0$, $t = 40$, and $\delta = 1/2$,
all standing hypotheses hold, $\mathbb{E}_{P_{W|S}}[\mathfrak{I}(W)] = 1 > 0$, yet the unshifted
Eq. (7) event has measure $0 < 1 - \delta = 1/2$. -/
theorem errata_remark4_counterexample :
    let μ : Measure (Fin 50) := (50 : ℝ≥0∞)⁻¹ • Measure.count
    let ℓ : Fin 50 → (Fin 50 → ℝ) → ℝ := fun z w ↦ max 0 (min 1 (w z))
    let w_of : (Fin 10 → Fin 50) → (Fin 50 → ℝ) := fun s z ↦ if z ∈ Set.range s then 0 else 1
    let hw_meas : Measurable w_of := measurable_pi_iff.mpr fun z ↦ by
      have hset : {s : Fin 10 → Fin 50 | z ∈ Set.range s} = ⋃ i : Fin 10, {s | s i = z} := by
        ext s; simp [Set.mem_range]
      exact Measurable.ite (hset ▸ MeasurableSet.iUnion fun i ↦
        measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
        measurable_const measurable_const
    let P_W_S : Kernel (Fin 10 → Fin 50) (Fin 50 → ℝ) := Kernel.deterministic w_of hw_meas
    let Q : Measure (Fin 50 → ℝ) := Measure.dirac 0
    let P : Kernel (Fin 50 → ℝ) (Fin 50 → ℝ) := Kernel.const (Fin 50 → ℝ) Q
    let t : ℝ := 40
    let δ : ℝ := 1 / 2
    IsProbabilityMeasure μ ∧ IsUnitBoundedLoss ℓ ∧ IsHypothesisLipschitzLoss ℓ 1 ∧
      Measurable (Function.uncurry ℓ) ∧ (∀ w, klDiv (P w) Q ≠ ⊤) ∧
      (∀ s, Integrable (pointwiseKL P Q) (P_W_S s)) ∧
      (∀ s, Integrable (quantizationMeanDist P) (P_W_S s)) ∧
      (∀ s, ∀ᵐ w ∂(P_W_S s), Integrable (fun x ↦ ‖w - x‖) (P w)) ∧
      (∀ s, ∫ w, quantizationMeanDist P w ∂(P_W_S s) = 1) ∧
      (sampleMeasure μ 10).real {s : Fin 10 → Fin 50 |
        ∫ w, genError μ ℓ s w ∂(P_W_S s) ≤
          Real.sqrt ((condKLMean P_W_S P Q s + condRateParam P_W_S P Q t s +
            Real.log (Real.sqrt (2 * (10 : ℝ)) / δ)) / (2 * (10 : ℝ) - 1) +
            (2 * ∫ w, orcErrorParam P Q t w ∂(P_W_S s) +
              8 * Real.sqrt (1 * jointQuantizationRMS P (P_W_S s) *
                ∫ w, orcErrorParam P Q t w ∂(P_W_S s))))} = 0 := by
  dsimp only
  set μ : Measure (Fin 50) := (50 : ℝ≥0∞)⁻¹ • Measure.count
  set ℓ : Fin 50 → (Fin 50 → ℝ) → ℝ := fun z w ↦ max 0 (min 1 (w z))
  set w_of : (Fin 10 → Fin 50) → (Fin 50 → ℝ) := fun s z ↦ if z ∈ Set.range s then 0 else 1
  have hw_meas : Measurable w_of := measurable_pi_iff.mpr fun z ↦ by
    have hset : {s : Fin 10 → Fin 50 | z ∈ Set.range s} = ⋃ i : Fin 10, {s | s i = z} := by
      ext s; simp [Set.mem_range]
    exact Measurable.ite (hset ▸ MeasurableSet.iUnion fun i ↦
      measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const
  set P_W_S : Kernel (Fin 10 → Fin 50) (Fin 50 → ℝ) := Kernel.deterministic w_of hw_meas
  set Q : Measure (Fin 50 → ℝ) := Measure.dirac 0
  set P : Kernel (Fin 50 → ℝ) (Fin 50 → ℝ) := Kernel.const (Fin 50 → ℝ) Q
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [show μ Set.univ = (50 : ℝ≥0∞)⁻¹ * Measure.count (Set.univ : Set (Fin 50)) from rfl,
      ← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hℓ : IsUnitBoundedLoss ℓ := fun z w ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  have hL : IsHypothesisLipschitzLoss ℓ 1 := fun z w w' ↦ by
    have hnorm := abs_le.mp (show |w z - w' z| ≤ ‖w - w'‖ from norm_le_pi_norm (w - w') z)
    dsimp [ℓ]; simp only [one_mul, max_def, min_def]; split_ifs <;>
      simp only [abs_le] <;> constructor <;> linarith
  have hℓ_meas : Measurable (Function.uncurry ℓ) := by
    have heval : Measurable (fun p : Fin 50 × (Fin 50 → ℝ) ↦ p.2 p.1) := by
      intro A hA
      have hpre : (fun p : Fin 50 × (Fin 50 → ℝ) ↦ p.2 p.1) ⁻¹' A =
          ⋃ z : Fin 50, ({z} ×ˢ univ) ∩ {p : Fin 50 × (Fin 50 → ℝ) | p.2 z ∈ A} := by
        ext p; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_prod, mem_singleton_iff,
          mem_univ, and_true, mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨p.1, rfl, h⟩, fun ⟨_, hz, h⟩ ↦ hz ▸ h⟩
      rw [hpre]
      exact MeasurableSet.iUnion fun z ↦ ((measurableSet_singleton z).prod MeasurableSet.univ).inter
        (((measurable_pi_apply z).comp measurable_snd) hA)
    exact measurable_const.max (measurable_const.min heval)
  have hPW : ∀ w, P w = Q := fun w ↦ Kernel.const_apply Q w
  have hKL : ∀ w, pointwiseKL P Q w = 0 := fun w ↦ by
    have h : pointwiseKL P Q w = (klDiv (P w) Q).toReal := rfl
    rw [h, hPW, klDiv_self, ENNReal.toReal_zero]
  have hrn0 : ∀ w, rnDensity P Q w 0 = 1 := fun w ↦ by
    have h : rnDensity P Q w 0 = ((P w).rnDeriv Q 0).toReal := rfl
    rw [h, hPW]
    have hself := Measure.rnDeriv_self Q
    simp only [Q, Filter.EventuallyEq, ae_dirac_eq, Filter.eventually_pure] at hself
    rw [hself, ENNReal.toReal_one]
  have hb_eq : ∀ w, orcErrorParam P Q 40 w = Real.exp (-10) := fun w ↦ by
    have htail : (P w).real {x | pointwiseKL P Q w + (40 : ℝ) / 2 <
        Real.log (rnDensity P Q w x)} = 0 := by
      rw [hPW, measureReal_def, Measure.dirac_apply, indicator_of_notMem, ENNReal.toReal_zero]
      simp only [mem_ofPred_eq, hrn0 w, hKL w, Real.log_one, zero_add, not_lt]; positivity
    have h : orcErrorParam P Q 40 w = Real.exp (-(40 : ℝ) / 4) + 2 * Real.sqrt ((P w).real
        {x | pointwiseKL P Q w + (40 : ℝ) / 2 < Real.log (rnDensity P Q w x)}) := rfl
    rw [h, htail, Real.sqrt_zero, mul_zero, add_zero]; norm_num
  have hnorm_w : ∀ s : Fin 10 → Fin 50, ‖w_of s‖ = 1 := fun s ↦ by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun z ↦ by
      dsimp [w_of]; split_ifs <;> norm_num) ?_
    obtain ⟨z₀, -, hz₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt Finset.card_image_le (by simp : (Finset.univ : Finset (Fin 10)).card <
        (Finset.univ : Finset (Fin 50)).card))
    have hz₀' : z₀ ∉ Set.range s := fun ⟨i, hi⟩ ↦
      hz₀ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    have h1 : ‖w_of s z₀‖ = 1 := by
      rw [show w_of s z₀ = 1 from ite_eq_right_iff.mpr fun h ↦ absurd h hz₀']; exact norm_one
    exact h1 ▸ norm_le_pi_norm (w_of s) z₀
  have hI_val : ∀ s : Fin 10 → Fin 50, quantizationMeanDist P (w_of s) = 1 := fun s ↦ by
    have h : quantizationMeanDist P (w_of s) = ∫ x, ‖w_of s - x‖ ∂(P (w_of s)) := rfl
    rw [h, hPW, integral_dirac, sub_zero, hnorm_w s]
  have hRMS_val : ∀ s : Fin 10 → Fin 50, quantizationRMS P (w_of s) = 1 := fun s ↦ by
    have h : quantizationRMS P (w_of s) = Real.sqrt (∫ x, ‖w_of s - x‖ ^ 2 ∂(P (w_of s))) := rfl
    rw [h, hPW, integral_dirac, sub_zero, hnorm_w s, one_pow, Real.sqrt_one]
  have hPWS_apply : ∀ s, P_W_S s = Measure.dirac (w_of s) := fun s ↦
    Kernel.deterministic_apply hw_meas s
  refine ⟨hμ_prob, hℓ, hL, hℓ_meas, fun w ↦ by rw [hPW, klDiv_self]; exact ENNReal.zero_ne_top,
    fun s ↦ by rw [show pointwiseKL P Q = 0 from funext hKL]; exact integrable_zero _ _ _,
    fun s ↦ by rw [hPWS_apply]; exact integrable_dirac eNorm_lt_top,
    fun s ↦ ae_of_all _ fun w ↦ by rw [hPW]; exact integrable_dirac eNorm_lt_top,
    fun s ↦ by rw [hPWS_apply, integral_dirac, hI_val s], ?_⟩
  have hgen_ge : ∀ s : Fin 10 → Fin 50, 4 / 5 ≤ ∫ w, genError μ ℓ s w ∂(P_W_S s) := fun s ↦ by
    rw [hPWS_apply, integral_dirac, genError_def]
    have hemp : empiricalRisk ℓ s (w_of s) = 0 := by
      rw [empiricalRisk_def]
      exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ by simp [ℓ, w_of])
    have hpop : 4 / 5 ≤ populationRisk μ ℓ (w_of s) := by
      rw [populationRisk_def]; dsimp only [μ]
      rw [integral_smul_measure, integral_count, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
        smul_eq_mul]
      set U := (Finset.univ : Finset (Fin 50)) \ Finset.univ.image s
      have hsum_ge : (40 : ℝ) ≤ ∑ z : Fin 50, ℓ z (w_of s) := calc
        (40 : ℝ) ≤ (U.card : ℝ) := Nat.cast_le.mpr (card_sdiff_image_ge_40 s)
        _ = ∑ _z ∈ U, (1 : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = ∑ z ∈ U, ℓ z (w_of s) := Finset.sum_congr rfl fun z hz ↦ by
            have hz' : z ∉ Set.range s := fun ⟨i, hi⟩ ↦
              (Finset.mem_sdiff.mp hz).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
            dsimp [ℓ, w_of]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz']; norm_num
        _ ≤ ∑ z : Fin 50, ℓ z (w_of s) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun z _ _ ↦ (hℓ z _).1
      linarith
    linarith
  have hrhs_lt : ∀ s : Fin 10 → Fin 50,
      Real.sqrt ((condKLMean P_W_S P Q s + condRateParam P_W_S P Q 40 s +
        Real.log (Real.sqrt (2 * (10 : ℝ)) / (1 / 2 : ℝ))) / (2 * (10 : ℝ) - 1) +
        (2 * ∫ w, orcErrorParam P Q 40 w ∂(P_W_S s) +
          8 * Real.sqrt (1 * jointQuantizationRMS P (P_W_S s) *
            ∫ w, orcErrorParam P Q 40 w ∂(P_W_S s)))) < 4 / 5 := fun s ↦ by
    have hC0 : condKLMean P_W_S P Q s = 0 := by simp [condKLMean_def, hKL]
    have ht4 : condRateParam P_W_S P Q 40 s = 4 := by simp [condRateParam_def, hC0]; norm_num
    have hIerr : ∫ w, orcErrorParam P Q 40 w ∂(P_W_S s) = Real.exp (-10) := by
      rw [show orcErrorParam P Q 40 = _ from funext hb_eq, hPWS_apply, integral_dirac]
    have hJRMS : jointQuantizationRMS P (P_W_S s) = 1 := by
      have h : jointQuantizationRMS P (P_W_S s) =
          Real.sqrt (∫ w, quantizationRMS P w ^ 2 ∂(P_W_S s)) := rfl
      rw [h, hPWS_apply, integral_dirac, hRMS_val s, one_pow, Real.sqrt_one]
    exact cex_rhs_lt_four_fifths (condKLMean P_W_S P Q s) (condRateParam P_W_S P Q 40 s)
      (∫ w, orcErrorParam P Q 40 w ∂(P_W_S s)) (∫ w, orcErrorParam P Q 40 w ∂(P_W_S s))
      (jointQuantizationRMS P (P_W_S s)) hC0 ht4 hIerr hIerr hJRMS
  have hemp_set : {s : Fin 10 → Fin 50 |
      ∫ w, genError μ ℓ s w ∂(P_W_S s) ≤
        Real.sqrt ((condKLMean P_W_S P Q s + condRateParam P_W_S P Q 40 s +
          Real.log (Real.sqrt (2 * (10 : ℝ)) / (1 / 2 : ℝ))) / (2 * (10 : ℝ) - 1) +
          (2 * ∫ w, orcErrorParam P Q 40 w ∂(P_W_S s) +
            8 * Real.sqrt (1 * jointQuantizationRMS P (P_W_S s) *
              ∫ w, orcErrorParam P Q 40 w ∂(P_W_S s))))} = ∅ := by
    ext s; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact (hrhs_lt s).trans_le (hgen_ge s)
  rw [hemp_set, measureReal_empty]

end Remark4AndCounterexample

/-! ### 4. Unified Stream-ORC Theorem 1 and Non-Degenerate Witness -/

section CombinedTheorem1

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] [NormedAddCommGroup W]
  [OpensMeasurableSpace W]

omit [MeasurableSpace Z] [NormedAddCommGroup W] [OpensMeasurableSpace W] in
private theorem aemeasurable_orcStreamSize (P : Kernel W W) (Q : Measure W) (t : ℝ)
    (ν : Measure W) (hKL_int : Integrable (pointwiseKL P Q) ν) :
    AEMeasurable (orcStreamSize P Q t) ν := by
  let g : ℝ → ℕ := fun x ↦ ⌈Real.exp (x + t)⌉₊
  have hg_meas : Measurable g := measurable_to_countable' fun k ↦ by
    rcases k with _ | m
    · have h0 : g ⁻¹' {0} = ∅ := by
        ext x; simp only [mem_preimage, mem_singleton_iff, g, Nat.ceil_eq_zero,
          mem_empty_iff_false, iff_false, not_le]; exact Real.exp_pos _
      rw [h0]; exact MeasurableSet.empty
    · rw [show g ⁻¹' {m + 1} = (fun x ↦ Real.exp (x + t)) ⁻¹' Ioc (m : ℝ) (m + 1 : ℝ) from by
        ext x; simp [g, Nat.ceil_eq_iff (Nat.succ_ne_zero m)]]
      exact (Real.measurable_exp.comp (measurable_id.add measurable_const)) measurableSet_Ioc
  exact hg_meas.comp_aemeasurable hKL_int.aemeasurable

/-- **Combined Theorem 1 (`\label{th:expectation}`, `main.tex`, lines 127–164)**:
unifies Parts i, ii, and iii under the single $P_{W|S}$-agnostic stream ORC encoder using
`streamCodebookMeasure Q`, codebook prefix length `orcStreamSize P Q t w`, `orcEncoder`, and the
constructive universal binary prefix-free code `natZetaBinaryCode`. -/
theorem theorem_expectation [MeasurableSpace.CountableOrCountablyGenerated W W]
    (μ : Measure Z) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    (P_W_S : Kernel (Fin n → Z) W) [IsMarkovKernel P_W_S] (P : Kernel W W) [IsMarkovKernel P]
    (Q : Measure W) [IsProbabilityMeasure Q] {ℓ : Z → W → ℝ} {L : ℝ} (hℓ : IsUnitBoundedLoss ℓ)
    (hL : IsHypothesisLipschitzLoss ℓ L) (hL_pos : 0 < L)
    (hℓ_meas : Measurable (Function.uncurry ℓ)) {W_e : ∀ m : ℕ, W → (Fin m → W) → Fin m → W}
    (hW_eps : ∀ m, IsValidPrecision (W_e m)) (hW_perm : IsPermEquivariantPrecision W_e)
    (hW_dec : ∀ (m : ℕ) (w : W) (k : Fin m),
      Measurable (fun c' : Fin m → W ↦ decodeModel c' k (W_e m w c' k)))
    (hW_norm : ∀ (m : ℕ) (w : W) (k : Fin m),
      Measurable (fun c' : Fin m → W ↦ ‖W_e m w c' k‖))
    {t δ : ℝ} (ht : 0 ≤ t) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hkl : ∀ w, klDiv (P w) Q ≠ ⊤)
    (hac : ∀ ν_W ∈ klBall (marginalModelMeasure μ n P_W_S) δ, ∀ᵐ w ∂ν_W, P w ≪ Q)
    (h2 : ∀ ν_W ∈ klBall (marginalModelMeasure μ n P_W_S) δ,
      ∀ᵐ w ∂ν_W, MemLp (fun x ↦ ‖w - x‖) 2 (P w))
    (hB_int : ∀ ν_W ∈ klBall (marginalModelMeasure μ n P_W_S) δ,
      Integrable (orcStreamDistortionBound P Q L t W_e (orcBalancingThreshold P Q L t)) ν_W)
    (hb_int : ∀ ν_W ∈ klBall (marginalModelMeasure μ n P_W_S) δ,
      Integrable (orcErrorParam P Q t) ν_W)
    (hσ2 : ∀ ν_W ∈ klBall (marginalModelMeasure μ n P_W_S) δ, MemLp (quantizationRMS P) 2 ν_W)
    (hI_int : ∀ ν_W ∈ klBall (marginalModelMeasure μ n P_W_S) δ,
      Integrable (quantizationMeanDist P) ν_W)
    (hD_bdd : BddAbove (orcDistortionTerm P Q L t '' klBall (marginalModelMeasure μ n P_W_S) δ))
    (hI_bdd : BddAbove ((fun ν_W ↦ ∫ w, quantizationMeanDist P w ∂ν_W) ''
      klBall (marginalModelMeasure μ n P_W_S) δ))
    (hKL_int : Integrable (pointwiseKL P Q) (marginalModelMeasure μ n P_W_S)) :
    let P_W := marginalModelMeasure μ n P_W_S
    let C := ∫ w, pointwiseKL P Q w ∂P_W
    let c_bin := natZetaBinaryCode (C + (1 + Real.exp (-1)))
    (∀ (s : Fin n → Z) (w : W), P w ≪ Q → orcErrorParam P Q t w < 1 →
      MemLp (fun x ↦ ‖w - x‖) 2 (P w) →
      (1 - 2 * Real.sqrt (orcErrorParam P Q t w) ≤
        (streamCodebookMeasure Q).real {c : ℕ → W |
          let M_w := orcStreamSize P Q t w
          let c' := streamPrefix M_w c
          mrcExpectation P Q w c'
            (fun k ↦ empiricalRisk ℓ s (decodeModel c' k (W_e M_w w c' k))) ≤
            empiricalRisk ℓ s w + L * quantizationMeanDist P w +
              2 * L * quantizationRMS P w * Real.sqrt (orcErrorParam P Q t w) /
                (1 - Real.sqrt (orcErrorParam P Q t w)) -
              L * mrcExpectation P Q w c'
                (fun k ↦ precisionGain w c' k (W_e M_w w c' k))}) ∧
      (let M_w := orcStreamSize P Q t w
       have : NeZero M_w := ⟨Nat.ne_of_gt (one_le_orcStreamSize P Q t w)⟩
       ∫ p : (ℕ → W) × (Fin M_w → ℝ),
         empiricalRisk ℓ s
           (decodeModel (streamPrefix M_w p.1)
             (orcEncoder P Q w (streamPrefix M_w p.1) p.2)
             (W_e M_w w (streamPrefix M_w p.1)
               (orcEncoder P Q w (streamPrefix M_w p.1) p.2)))
         ∂((streamCodebookMeasure Q).prod (orcGumbelTupleLaw M_w)) =
       ∫ c' : Fin M_w → W,
         orcExpectation P Q w c'
           (fun k ↦ empiricalRisk ℓ s (decodeModel c' k (W_e M_w w c' k)))
         ∂(codebookMeasure Q M_w))) ∧
    (1 - δ ≤ (jointSampleModelMeasure μ n P_W_S).real {p : (Fin n → Z) × W |
      orcStreamGenError μ ℓ P Q t W_e p.1 p.2 ≤
        Real.sqrt ((pointwiseKL P Q p.2 + t + Real.log 2 +
            Real.log (Real.sqrt (2 * (n : ℝ)) / δ)) / (2 * (n : ℝ) - 1) +
          (orcDistortionEnvelope P Q P_W L t δ +
            4 * L * sSup ((fun ν_W ↦ ∫ w, quantizationMeanDist P w ∂ν_W) '' klBall P_W δ)))}) ∧
    (InformationTheory.IsPrefixFreeCode c_bin ∧
      Real.log 2 * ∫ w,
        (let M_w := orcStreamSize P Q t w
         have : NeZero M_w := ⟨Nat.ne_of_gt (one_le_orcStreamSize P Q t w)⟩
         ∫ p : (ℕ → W) × (Fin M_w → ℝ),
           ((c_bin (orcEncoder P Q w (streamPrefix M_w p.1) p.2 : ℕ)).length : ℝ)
           ∂((streamCodebookMeasure Q).prod (orcGumbelTupleLaw M_w))) ∂P_W ≤
        commRateBound C) := by
  refine ⟨fun s w hw_ac hb hm2 ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · set M_w := orcStreamSize P Q t w
    have hpart1 := thm1_part_i_empiricalRisk (one_le_orcStreamSize P Q t w) hL hL_pos.le P Q ht s
      w (W_e M_w) hw_ac (orcCodebookScale_le_orcStreamSize P Q t w) hb hm2
    let G' : Set (Fin M_w → W) := {c' | mrcExpectation P Q w c'
      (fun k ↦ empiricalRisk ℓ s (decodeModel c' k (W_e M_w w c' k))) ≤
        empiricalRisk ℓ s w + L * quantizationMeanDist P w +
          2 * L * quantizationRMS P w * Real.sqrt (orcErrorParam P Q t w) /
            (1 - Real.sqrt (orcErrorParam P Q t w)) -
          L * mrcExpectation P Q w c' (fun k ↦ precisionGain w c' k (W_e M_w w c' k))}
    have hemp_m : Measurable (fun w' : W ↦ empiricalRisk ℓ s w') := by
      simp_rw [empiricalRisk_def]
      exact (Finset.measurable_sum Finset.univ fun i _ ↦
        hℓ_meas.comp (measurable_const.prodMk measurable_id)).const_mul _
    have hgain_m : ∀ k : Fin M_w,
        Measurable (fun c' : Fin M_w → W ↦ precisionGain w c' k (W_e M_w w c' k)) := fun k ↦ by
      simp_rw [precisionGain_def]
      exact ((continuous_const.sub continuous_id).norm.measurable.comp (measurable_pi_apply k)).sub
        ((continuous_const.sub continuous_id).norm.measurable.comp (hW_dec M_w w k))
    have hlhs_m : Measurable (fun c' : Fin M_w → W ↦ mrcExpectation P Q w c'
        (fun k ↦ empiricalRisk ℓ s (decodeModel c' k (W_e M_w w c' k)))) :=
      (Finset.measurable_sum Finset.univ fun k _ ↦
        (hemp_m.comp (hW_dec M_w w k)).mul
          ((measurable_rnDensity P Q w).comp (measurable_pi_apply k))).div
        (measurable_sum_rnDensity P Q w)
    have hrhs_m : Measurable (fun c' : Fin M_w → W ↦
        empiricalRisk ℓ s w + L * quantizationMeanDist P w +
          2 * L * quantizationRMS P w * Real.sqrt (orcErrorParam P Q t w) /
            (1 - Real.sqrt (orcErrorParam P Q t w)) -
          L * mrcExpectation P Q w c' (fun k ↦ precisionGain w c' k (W_e M_w w c' k))) :=
      measurable_const.sub (measurable_const.mul ((Finset.measurable_sum Finset.univ fun k _ ↦
        (hgain_m k).mul ((measurable_rnDensity P Q w).comp (measurable_pi_apply k))).div
        (measurable_sum_rnDensity P Q w)))
    have hG'_meas : MeasurableSet G' := measurableSet_le hlhs_m hrhs_m
    have hpres := measurePreserving_streamPrefix (W := W) M_w Q
    change 1 - 2 * Real.sqrt (orcErrorParam P Q t w) ≤
      (streamCodebookMeasure Q).real (streamPrefix M_w ⁻¹' G')
    rw [measureReal_def, hpres.measure_preimage hG'_meas.nullMeasurableSet, ← measureReal_def]
    exact hpart1
  · set M_w := orcStreamSize P Q t w
    have : NeZero M_w := ⟨Nat.ne_of_gt (one_le_orcStreamSize P Q t w)⟩
    have hemp_m : Measurable (fun w' : W ↦ empiricalRisk ℓ s w') := by
      simp_rw [empiricalRisk_def]
      exact (Finset.measurable_sum Finset.univ fun i _ ↦
        hℓ_meas.comp (measurable_const.prodMk measurable_id)).const_mul _
    exact integral_streamOrcEncoder_permEquiv_eq_orcExpectation P Q w
      (F := fun c' k ↦ empiricalRisk ℓ s (decodeModel c' k (W_e M_w w c' k)))
      (fun k ↦ hemp_m.comp (hW_dec M_w w k))
      ⟨1, fun c' k ↦ by
        have hm := hℓ.empiricalRisk_mem_Icc s (decodeModel c' k (W_e M_w w c' k))
        exact abs_le.mpr ⟨by linarith [hm.1], hm.2⟩⟩
      (fun c' σ k ↦ by
        simp only [decodeModel_def, Function.comp_apply,
          (isPermEquivariantPrecision_iff W_e).mp hW_perm M_w w c' σ k])
  · exact thm1_part_ii_genError μ hn P_W_S P Q hℓ hL hL_pos hℓ_meas hW_eps hW_perm hW_dec
      hW_norm ht hδ₀ hδ₁ hkl hac h2 hB_int hb_int hσ2 hI_int hD_bdd hI_bdd
  · set P_W := marginalModelMeasure μ n P_W_S; set C := ∫ w, pointwiseKL P Q w ∂P_W
    set c_bin := natZetaBinaryCode (C + (1 + Real.exp (-1)))
    obtain ⟨hc_pf, hrate⟩ := thm1_part_iii_comm_rate_var P Q P_W (orcStreamSize P Q t)
      (one_le_orcStreamSize P Q t) (aemeasurable_orcStreamSize P Q t P_W hKL_int) hkl hKL_int
    refine ⟨hc_pf, ?_⟩
    have heq_w : ∀ w : W, (let M_w := orcStreamSize P Q t w
         have : NeZero M_w := ⟨Nat.ne_of_gt (one_le_orcStreamSize P Q t w)⟩
         ∫ p : (ℕ → W) × (Fin M_w → ℝ),
           ((c_bin (orcEncoder P Q w (streamPrefix M_w p.1) p.2 : ℕ)).length : ℝ)
           ∂((streamCodebookMeasure Q).prod (orcGumbelTupleLaw M_w))) =
        (let M_w := orcStreamSize P Q t w
         have : NeZero M_w := ⟨Nat.ne_of_gt (one_le_orcStreamSize P Q t w)⟩
         ∫ p' : (Fin M_w → W) × (Fin M_w → ℝ),
           ((c_bin (orcEncoder P Q w p'.1 p'.2 : ℕ)).length : ℝ)
           ∂((codebookMeasure Q M_w).prod (orcGumbelTupleLaw M_w))) := fun w ↦ by
      dsimp only; set M_w := orcStreamSize P Q t w
      have : NeZero M_w := ⟨Nat.ne_of_gt (one_le_orcStreamSize P Q t w)⟩
      have hpres := (measurePreserving_streamPrefix (W := W) M_w Q).prod
        (MeasurePreserving.id (orcGumbelTupleLaw M_w))
      have hm : Measurable (fun p' : (Fin M_w → W) × (Fin M_w → ℝ) ↦
          ((c_bin (orcEncoder P Q w p'.1 p'.2 : ℕ)).length : ℝ)) :=
        Measurable.comp (g := fun k : Fin M_w ↦ ((c_bin (k : ℕ)).length : ℝ))
          measurable_from_top (measurable_orcEncoder P Q w)
      rw [← hpres.map_eq, integral_map hpres.measurable.aemeasurable
        (by rw [hpres.map_eq]; exact hm.aestronglyMeasurable)]; rfl
    simpa only [integral_congr_ae (ae_of_all P_W heq_w)] using hrate

private theorem dirac_zero_eq_withDensity_twoPoint' :
    Measure.dirac (0 : ℝ) = twoPointMeasure.withDensity (Set.indicator {(0 : ℝ)} (fun _ ↦ 2)) := by
  ext s hs
  have hm : Measurable (s.indicator (Set.indicator {(0 : ℝ)} (fun _ : ℝ ↦ (2 : ℝ≥0∞)))) :=
    (measurable_const.indicator (measurableSet_singleton 0)).indicator hs
  rw [twoPointMeasure_def, withDensity_add_measure, withDensity_smul_measure,
    withDensity_smul_measure, add_apply, smul_apply, smul_apply,
    withDensity_apply _ hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    ← lintegral_indicator hs, lintegral_dirac' 0 hm, lintegral_dirac' 1 hm,
    Measure.dirac_apply' 0 hs]
  by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h1 : (1 : ℝ) ∈ s <;>
    simp [h0, h1, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

private theorem klDiv_dirac_zero_twoPoint :
    klDiv (Measure.dirac (0 : ℝ)) twoPointMeasure = ENNReal.ofReal (Real.log 2) ∧
      ((Measure.dirac (0 : ℝ)).rnDeriv twoPointMeasure 0).toReal = 2 := by
  let g : ℝ → ℝ≥0∞ := Set.indicator {(0 : ℝ)} (fun _ ↦ 2)
  have hg : Measurable g := measurable_const.indicator (measurableSet_singleton 0)
  have hac : Measure.dirac (0 : ℝ) ≪ twoPointMeasure := by
    rw [dirac_zero_eq_withDensity_twoPoint']; exact withDensity_absolutelyContinuous _ _
  have hae : (Measure.dirac (0 : ℝ)).rnDeriv twoPointMeasure =ᵐ[twoPointMeasure] g := by
    rw [dirac_zero_eq_withDensity_twoPoint']; exact Measure.rnDeriv_withDensity twoPointMeasure hg
  have h0_eq : (Measure.dirac (0 : ℝ)).rnDeriv twoPointMeasure 0 = g 0 := by
    by_contra hne
    have hzero : twoPointMeasure {(0 : ℝ)} = 0 := measure_mono_null (fun x hx ↦ by
      rwa [mem_singleton_iff.mp hx]) (ae_iff.mp hae)
    rw [twoPointMeasure_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' 0 (measurableSet_singleton 0),
      Measure.dirac_apply' 1 (measurableSet_singleton 0)] at hzero; simp at hzero
  refine ⟨?_, by rw [h0_eq]; simp [g]⟩
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  have hm_f : Measurable (fun x ↦ ENNReal.ofReal (klFun (g x).toReal)) :=
    (measurable_klFun.comp hg.ennreal_toReal).ennreal_ofReal
  rw [lintegral_congr_ae (hae.mono fun x hx ↦ congrArg (fun v : ℝ≥0∞ ↦
      ENNReal.ofReal (klFun v.toReal)) hx),
    twoPointMeasure_def, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' 0 hm_f, lintegral_dirac' 1 hm_f]
  have h2inv : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  have hkl2_nn : 0 ≤ klFun 2 := by
    rw [klFun_apply]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
      have hprod : Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [← Real.log_exp (1 / 2)]; exact Real.log_le_log (Real.exp_pos _)
        (by nlinarith [Real.exp_pos (1 / 2)])
    linarith
  have hkl0 : klFun 0 = 1 := by simp [klFun_apply]
  simp only [g, mem_singleton_iff, Set.indicator_of_mem, one_ne_zero, not_false_eq_true,
    Set.indicator_of_notMem, ENNReal.toReal_ofNat, ENNReal.toReal_zero, hkl0, smul_eq_mul, h2inv]
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hkl2_nn) (by norm_num)]
  congr 1; rw [klFun_apply]; ring

private theorem ae_marginal_twoPoint_mem_Icc' :
    ∀ᵐ w ∂marginalModelMeasure twoPointMeasure 2 sampleMeanKernel, w ∈ Icc (0 : ℝ) 1 := by
  have h2 : ∀ᵐ z ∂twoPointMeasure, z ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff, twoPointMeasure_def]
    change ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ))
      (Icc (0 : ℝ) 1)ᶜ = 0
    simp [add_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Icc.compl]
  have hcoord : ∀ i : Fin 2, ∀ᵐ s : Fin 2 → ℝ ∂sampleMeasure twoPointMeasure 2,
      s i ∈ Icc (0 : ℝ) 1 := fun i ↦ by
    rw [sampleMeasure_def]
    exact (MeasureTheory.measurePreserving_eval
      (fun _ : Fin 2 ↦ twoPointMeasure) i).quasiMeasurePreserving.ae h2
  have hs : ∀ᵐ s ∂sampleMeasure twoPointMeasure 2, sampleMeanKernel s (Icc (0 : ℝ) 1)ᶜ = 0 := by
    filter_upwards [hcoord 0, hcoord 1] with s hs0 hs1
    rw [sampleMeanKernel_apply, Measure.dirac_apply' _ measurableSet_Icc.compl,
      indicator_of_notMem (by rw [mem_compl_iff, not_not, mem_Icc]; exact
        ⟨by linarith [hs0.1, hs1.1], by linarith [hs0.2, hs1.2]⟩)]
  rw [ae_iff, marginalModelMeasure_def]
  change (sampleMeanKernel ∘ₘ sampleMeasure twoPointMeasure 2) (Icc (0 : ℝ) 1)ᶜ = 0
  rw [Measure.bind_apply measurableSet_Icc.compl (Kernel.aemeasurable _)]
  exact (lintegral_eq_zero_iff (Kernel.measurable_coe _ measurableSet_Icc.compl)).mpr hs

private abbrev witnessP : Kernel ℝ ℝ := Kernel.const ℝ (Measure.dirac 0)
private abbrev witnessT : ℝ := 8 * Real.log 10
private abbrev witnessWe (m : ℕ) : ℝ → (Fin m → ℝ) → Fin m → ℝ := noPrecision

/-- Concrete non-degenerate joint non-vacuity witness on $Z = \mathbb{R}$ and $W = \mathbb{R}$
verifying every hypothesis of the remediated `theorem_expectation` (including all `klBall`
hypotheses) with $n = 2 \ge 2$, non-Dirac `twoPointMeasure`, data-dependent `sampleMeanKernel`,
non-constant $1$-Lipschitz `clippedDistLoss`, `W_e = fun _ ↦ noPrecision`, $L_w = \log 2 > 0$,
$\sigma_{0,w} = 1/2 > 0$, $1 - 2\sqrt{b_w} = 4/5 > 0$, and $1 - \delta = 1/2 > 0$. -/
theorem exists_nonvacuous_in_expectation_witness :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (n : ℕ) (_ : 2 ≤ n)
      (P_W_S : Kernel (Fin n → ℝ) ℝ) (_ : IsMarkovKernel P_W_S)
      (P : Kernel ℝ ℝ) (_ : IsMarkovKernel P)
      (Q : Measure ℝ) (_ : IsProbabilityMeasure Q)
      (ℓ : ℝ → ℝ → ℝ) (W_e : ∀ m : ℕ, ℝ → (Fin m → ℝ) → Fin m → ℝ) (L t δ w : ℝ),
      (∀ a, μ ≠ Measure.dirac a) ∧ (∀ a, Q ≠ Measure.dirac a) ∧
      P_W_S (fun _ ↦ 0) ≠ P_W_S (fun _ ↦ 1) ∧
      IsUnitBoundedLoss ℓ ∧ IsHypothesisLipschitzLoss ℓ L ∧ ℓ 0 0 ≠ ℓ 0 1 ∧
      0 < L ∧ 0 < t ∧ 0 < δ ∧ δ ≤ 1 ∧ Measurable (Function.uncurry ℓ) ∧
      (∀ m, IsValidPrecision (W_e m)) ∧ IsPermEquivariantPrecision W_e ∧
      (∀ (m : ℕ) (w' : ℝ) (k : Fin m),
        Measurable (fun c' : Fin m → ℝ ↦ decodeModel c' k (W_e m w' c' k))) ∧
      (∀ (m : ℕ) (w' : ℝ) (k : Fin m),
        Measurable (fun c' : Fin m → ℝ ↦ ‖W_e m w' c' k‖)) ∧
      (∀ w', klDiv (P w') Q ≠ ⊤) ∧
      (∀ ν_W ∈ klBall (marginalModelMeasure μ n P_W_S) δ, ∀ᵐ w' ∂ν_W, P w' ≪ Q) ∧
      (∀ ν_W ∈ klBall (marginalModelMeasure μ n P_W_S) δ,
        ∀ᵐ w' ∂ν_W, MemLp (fun x ↦ ‖w' - x‖) 2 (P w')) ∧
      (∀ ν_W ∈ klBall (marginalModelMeasure μ n P_W_S) δ,
        Integrable (orcStreamDistortionBound P Q L t W_e (orcBalancingThreshold P Q L t)) ν_W) ∧
      (∀ ν_W ∈ klBall (marginalModelMeasure μ n P_W_S) δ,
        Integrable (orcErrorParam P Q t) ν_W) ∧
      (∀ ν_W ∈ klBall (marginalModelMeasure μ n P_W_S) δ,
        MemLp (quantizationRMS P) 2 ν_W) ∧
      (∀ ν_W ∈ klBall (marginalModelMeasure μ n P_W_S) δ,
        Integrable (quantizationMeanDist P) ν_W) ∧
      BddAbove (orcDistortionTerm P Q L t '' klBall (marginalModelMeasure μ n P_W_S) δ) ∧
      BddAbove ((fun ν_W ↦ ∫ w', quantizationMeanDist P w' ∂ν_W) ''
        klBall (marginalModelMeasure μ n P_W_S) δ) ∧
      Integrable (pointwiseKL P Q) (marginalModelMeasure μ n P_W_S) ∧
      0 < pointwiseKL P Q w ∧ 0 < quantizationRMS P w ∧
      0 < 1 - 2 * Real.sqrt (orcErrorParam P Q t w) ∧ 0 < 1 - δ ∧
      4 < commRateBound (∫ w', pointwiseKL P Q w' ∂marginalModelMeasure μ n P_W_S) := by
  set P_W := marginalModelMeasure twoPointMeasure 2 sampleMeanKernel
  have hac0 : Measure.dirac (0 : ℝ) ≪ twoPointMeasure := by
    rw [dirac_zero_eq_withDensity_twoPoint']; exact withDensity_absolutelyContinuous _ _
  obtain ⟨hkl_eq, hrn0⟩ := klDiv_dirac_zero_twoPoint
  have ht_pos : 0 < witnessT := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hKL : ∀ w' : ℝ, pointwiseKL witnessP twoPointMeasure w' = Real.log 2 := fun w' ↦ by
    change (klDiv (witnessP w') twoPointMeasure).toReal = Real.log 2
    rw [Kernel.const_apply, hkl_eq, ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]
  have hb_eq : ∀ w' : ℝ, orcErrorParam witnessP twoPointMeasure witnessT w' = 1 / 100 :=
    fun w' ↦ by
      have hPW' : witnessP w' = Measure.dirac 0 := Kernel.const_apply _ w'
      have hrn' : rnDensity witnessP twoPointMeasure w' 0 = 2 := by
        change ((witnessP w').rnDeriv twoPointMeasure 0).toReal = 2; rw [hPW']; exact hrn0
      have htail : (witnessP w').real {x | pointwiseKL witnessP twoPointMeasure w' + witnessT / 2 <
          Real.log (rnDensity witnessP twoPointMeasure w' x)} = 0 := by
        rw [hPW', measureReal_def, Measure.dirac_apply, indicator_of_notMem, ENNReal.toReal_zero]
        simp only [mem_ofPred_eq, hrn', hKL w', not_lt]; linarith [ht_pos]
      have h : orcErrorParam witnessP twoPointMeasure witnessT w' =
          Real.exp (-witnessT / 4) + 2 * Real.sqrt ((witnessP w').real {x |
            pointwiseKL witnessP twoPointMeasure w' + witnessT / 2 <
              Real.log (rnDensity witnessP twoPointMeasure w' x)}) := rfl
      rw [h, htail, Real.sqrt_zero, mul_zero, add_zero,
        show Real.exp (-witnessT / 4) = 1 / 100 by
          rw [show -witnessT / 4 = -((2 : ℕ) * Real.log 10) by dsimp [witnessT]; ring,
            Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_num]
  have hI_eq : ∀ w' : ℝ, quantizationMeanDist witnessP w' = |w'| := fun w' ↦ by
    have h : quantizationMeanDist witnessP w' = ∫ x, ‖w' - x‖ ∂(witnessP w') := rfl
    rw [h, Kernel.const_apply, integral_dirac, sub_zero, Real.norm_eq_abs]
  have hRMS_eq : ∀ w' : ℝ, quantizationRMS witnessP w' = |w'| := fun w' ↦ by
    have h : quantizationRMS witnessP w' = Real.sqrt (∫ x, ‖w' - x‖ ^ 2 ∂(witnessP w')) := rfl
    rw [h, Kernel.const_apply, integral_dirac, sub_zero, Real.norm_eq_abs,
      Real.sqrt_sq (abs_nonneg w')]
  have h_ae_Icc : ∀ ν_W ∈ klBall P_W (1 / 2 : ℝ), ∀ᵐ w' ∂ν_W, w' ∈ Icc (0 : ℝ) 1 := by
    intro ν_W hν; have : IsProbabilityMeasure ν_W := hν.1
    have hac_ν : ν_W ≪ P_W := by
      by_contra hnot
      exact (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hν.2)
        (InformationTheory.klDiv_eq_top_iff.mpr fun h ↦ absurd h hnot)
    exact ae_iff.mpr (hac_ν (ae_iff.mp ae_marginal_twoPoint_mem_Icc'))
  have hB_eq : ∀ w' : ℝ, orcStreamDistortionBound witnessP twoPointMeasure 1 witnessT witnessWe
        (orcBalancingThreshold witnessP twoPointMeasure 1 witnessT) w' =
      4 * orcBalancingThreshold witnessP twoPointMeasure 1 witnessT w' := fun w' ↦ by
    have : NeZero (orcStreamSize witnessP twoPointMeasure witnessT w') :=
      ⟨Nat.ne_of_gt (one_le_orcStreamSize _ _ _ _)⟩
    have hzero : {c' : Fin (orcStreamSize witnessP twoPointMeasure witnessT w') → ℝ |
        orcBalancingThreshold witnessP twoPointMeasure 1 witnessT w' <
          orcPrecisionNorm witnessP twoPointMeasure (witnessWe _) w' c'} = ∅ := by
      ext c'; simp only [mem_ofPred_eq, witnessWe, orcPrecisionNorm_noPrecision,
        mem_empty_iff_false, iff_false, not_lt]
      exact orcBalancingThreshold_nonneg _ _ _ _ _
    rw [orcStreamDistortionBound_def]; dsimp only; rw [hzero, measureReal_empty, zero_add, mul_one]
  have hB_fn : orcStreamDistortionBound witnessP twoPointMeasure 1 witnessT witnessWe
      (orcBalancingThreshold witnessP twoPointMeasure 1 witnessT) =
      fun w' ↦ 4 * (|w'| + 2 * |w'| * (Real.sqrt (1 / 100) / (Real.sqrt (1 / 100) +
        Real.sqrt (4 * 1 * |w'|))) / (1 - Real.sqrt (1 / 100) / (Real.sqrt (1 / 100) +
        Real.sqrt (4 * 1 * |w'|)))) := by
    ext w'; rw [hB_eq w']
    have hthr : orcBalancingThreshold witnessP twoPointMeasure 1 witnessT w' =
        quantizationMeanDist witnessP w' + 2 * quantizationRMS witnessP w' *
          orcBalancingEps witnessP twoPointMeasure 1 witnessT w' /
          (1 - orcBalancingEps witnessP twoPointMeasure 1 witnessT w') := rfl
    have heps : orcBalancingEps witnessP twoPointMeasure 1 witnessT w' =
        Real.sqrt (orcErrorParam witnessP twoPointMeasure witnessT w') /
          (Real.sqrt (orcErrorParam witnessP twoPointMeasure witnessT w') +
            Real.sqrt (4 * 1 * quantizationRMS witnessP w')) := rfl
    rw [hthr, heps, hI_eq, hRMS_eq, hb_eq]
  have hB_meas : Measurable (orcStreamDistortionBound witnessP twoPointMeasure 1 witnessT witnessWe
      (orcBalancingThreshold witnessP twoPointMeasure 1 witnessT)) := by
    rw [hB_fn]
    have hm_abs : Measurable (fun w' : ℝ ↦ |w'|) := continuous_abs.measurable
    have hm_eps : Measurable (fun w' : ℝ ↦
        Real.sqrt (1 / 100) / (Real.sqrt (1 / 100) + Real.sqrt (4 * 1 * |w'|))) :=
      measurable_const.div (measurable_const.add
        (Real.continuous_sqrt.measurable.comp (measurable_const.mul hm_abs)))
    exact measurable_const.mul (hm_abs.add (((measurable_const.mul hm_abs).mul hm_eps).div
      (measurable_const.sub hm_eps)))
  have hB_bound : ∀ w' ∈ Icc (0 : ℝ) 1,
      orcStreamDistortionBound witnessP twoPointMeasure 1 witnessT witnessWe
        (orcBalancingThreshold witnessP twoPointMeasure 1 witnessT) w' ∈ Icc (0 : ℝ) 5 :=
    fun w' hw' ↦ by
      refine ⟨by rw [hB_eq]; exact mul_nonneg zero_le_four (orcBalancingThreshold_nonneg _ _ _ _ _),
        ?_⟩
      rw [hB_fn]; dsimp only
      have hle1 : |w'| ≤ 1 := abs_le.mpr ⟨by linarith [hw'.1], hw'.2⟩
      rw [show Real.sqrt (1 / 100) = 1 / 10 by
        rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      by_cases hw0 : w' = 0
      · simp [hw0]
      · have hw_pos : 0 < |w'| := abs_pos.mpr hw0
        have hs_pos : 0 < Real.sqrt (4 * 1 * |w'|) := Real.sqrt_pos.mpr (by positivity)
        have hden : 1 - (1 / 10 : ℝ) / (1 / 10 + Real.sqrt (4 * 1 * |w'|)) =
            Real.sqrt (4 * 1 * |w'|) / (1 / 10 + Real.sqrt (4 * 1 * |w'|)) := by field_simp; ring
        have hsqrt4 : Real.sqrt (4 * 1 * |w'|) = 2 * Real.sqrt |w'| := by
          rw [show 4 * 1 * |w'| = (2 : ℝ) ^ 2 * |w'| by ring, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq zero_le_two]
        have hs_w : Real.sqrt |w'| ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
        have hterm : 2 * |w'| * ((1 / 10 : ℝ) / (1 / 10 + Real.sqrt (4 * 1 * |w'|))) /
            (1 - (1 / 10 : ℝ) / (1 / 10 + Real.sqrt (4 * 1 * |w'|))) =
            (1 / 10) * Real.sqrt |w'| := by
          rw [hden, hsqrt4]; nth_rw 1 [← Real.mul_self_sqrt hw_pos.le]; field_simp
        have hs_le : Real.sqrt |w'| ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hle1
        rw [hterm]; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨twoPointMeasure, inferInstance, 2, le_rfl, sampleMeanKernel, inferInstance,
    witnessP, inferInstance, twoPointMeasure, inferInstance, clippedDistLoss, witnessWe,
    1, witnessT, 1 / 2, 1 / 2,
    twoPointMeasure_ne_dirac, twoPointMeasure_ne_dirac, sampleMeanKernel_zero_ne_one,
    isUnitBoundedLoss_clippedDistLoss, isHypothesisLipschitzLoss_clippedDistLoss,
    clippedDistLoss_zero_zero_ne_zero_one, zero_lt_one, ht_pos, by norm_num, by norm_num,
    measurable_uncurry_clippedDistLoss_real,
    fun _ ↦ isValidPrecision_noPrecision, isPermEquivariantPrecision_noPrecision,
    fun m w' k ↦ by simpa [witnessWe, decodeModel_noPrecision] using measurable_pi_apply k,
    fun _ _ _ ↦ by simp [witnessWe],
    fun w' ↦ by rw [Kernel.const_apply, hkl_eq]; exact ENNReal.ofReal_ne_top,
    fun ν_W _ ↦ ae_of_all _ fun w' ↦ by rw [Kernel.const_apply]; exact hac0,
    fun ν_W _ ↦ ae_of_all _ fun w' ↦ (memLp_two_iff_integrable_sq
      (continuous_const.sub continuous_id).norm.aestronglyMeasurable).mpr
      (by rw [Kernel.const_apply]; exact integrable_dirac eNorm_lt_top),
    fun ν_W hν ↦ by
      have : IsProbabilityMeasure ν_W := hν.1
      exact Integrable.of_mem_Icc 0 5 hB_meas.aemeasurable ((h_ae_Icc ν_W hν).mono hB_bound),
    fun ν_W hν ↦ by
      have : IsProbabilityMeasure ν_W := hν.1
      rw [show orcErrorParam witnessP twoPointMeasure witnessT = _ from funext hb_eq]
      exact integrable_const _,
    fun ν_W hν ↦ by
      have : IsProbabilityMeasure ν_W := hν.1
      rw [show quantizationRMS witnessP = _ from funext hRMS_eq]
      exact (memLp_two_iff_integrable_sq continuous_abs.measurable.aestronglyMeasurable).mpr
        (Integrable.of_mem_Icc 0 1 (continuous_abs.measurable.pow_const 2).aemeasurable
          ((h_ae_Icc ν_W hν).mono fun w' hw' ↦ ⟨sq_nonneg _, by
            have := abs_le.mpr ⟨by linarith [hw'.1], hw'.2⟩; nlinarith [abs_nonneg w']⟩)),
    fun ν_W hν ↦ by
      have : IsProbabilityMeasure ν_W := hν.1
      rw [show quantizationMeanDist witnessP = _ from funext hI_eq]
      exact Integrable.of_mem_Icc 0 1 continuous_abs.measurable.aemeasurable
        ((h_ae_Icc ν_W hν).mono fun w' hw' ↦
          ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hw'.1], hw'.2⟩⟩),
    ⟨1, by
      rintro _ ⟨ν_W, hν, rfl⟩
      have : IsProbabilityMeasure ν_W := hν.1
      have hterm : orcDistortionTerm witnessP twoPointMeasure 1 witnessT ν_W =
          2 * ∫ w', orcErrorParam witnessP twoPointMeasure witnessT w' ∂ν_W +
            8 * Real.sqrt (1 * jointQuantizationRMS witnessP ν_W *
              ∫ w', orcErrorParam witnessP twoPointMeasure witnessT w' ∂ν_W) := rfl
      have hb_int_v : ∫ w', orcErrorParam witnessP twoPointMeasure witnessT w' ∂ν_W = 1 / 100 :=
        by rw [show orcErrorParam witnessP twoPointMeasure witnessT = _ from funext hb_eq]; simp
      have hj_le : jointQuantizationRMS witnessP ν_W ≤ 1 := by
        have hjdef : jointQuantizationRMS witnessP ν_W =
            Real.sqrt (∫ w', quantizationRMS witnessP w' ^ 2 ∂ν_W) := rfl
        rw [hjdef, ← Real.sqrt_one]; refine Real.sqrt_le_sqrt ?_
        have hint_le : ∫ w', quantizationRMS witnessP w' ^ 2 ∂ν_W ≤ ∫ _w' : ℝ, (1 : ℝ) ∂ν_W := by
          refine integral_mono_ae ?_ (integrable_const 1) ((h_ae_Icc ν_W hν).mono fun w' hw' ↦ ?_)
          · rw [show quantizationRMS witnessP = _ from funext hRMS_eq]
            exact Integrable.of_mem_Icc 0 1 (continuous_abs.measurable.pow_const 2).aemeasurable
              ((h_ae_Icc ν_W hν).mono fun x hx ↦ ⟨sq_nonneg _, by
                have := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩; nlinarith [abs_nonneg x]⟩)
          · dsimp only; rw [hRMS_eq]
            have := abs_le.mpr ⟨by linarith [hw'.1], hw'.2⟩; nlinarith [abs_nonneg w']
        simpa using hint_le
      rw [hterm, hb_int_v]
      have hsq_le : Real.sqrt (1 * jointQuantizationRMS witnessP ν_W * (1 / 100)) ≤ 1 / 10 := by
        rw [show (1 / 10 : ℝ) = Real.sqrt (1 * 1 * (1 / 100)) by
          rw [one_mul, one_mul, show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by nlinarith [jointQuantizationRMS_nonneg witnessP ν_W])
      linarith⟩,
    ⟨1, by
      rintro _ ⟨ν_W, hν, rfl⟩; have : IsProbabilityMeasure ν_W := hν.1
      have hint_le : ∫ w', quantizationMeanDist witnessP w' ∂ν_W ≤ ∫ _w' : ℝ, (1 : ℝ) ∂ν_W := by
        refine integral_mono_ae ?_ (integrable_const 1) ((h_ae_Icc ν_W hν).mono fun w' hw' ↦ ?_)
        · rw [show quantizationMeanDist witnessP = _ from funext hI_eq]
          exact Integrable.of_mem_Icc 0 1 continuous_abs.measurable.aemeasurable
            ((h_ae_Icc ν_W hν).mono fun x hx ↦
              ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hx.1], hx.2⟩⟩)
        · dsimp only; rw [hI_eq]; exact abs_le.mpr ⟨by linarith [hw'.1], hw'.2⟩
      simpa using hint_le⟩,
    by rw [show pointwiseKL witnessP twoPointMeasure = _ from funext hKL]; exact integrable_const _,
    by rw [hKL]; exact hlog2_pos, by rw [hRMS_eq]; norm_num,
    by rw [hb_eq, show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num,
    by norm_num, ?_⟩
  rw [show pointwiseKL witnessP twoPointMeasure = _ from funext hKL, integral_const, probReal_univ,
    one_smul, commRateBound_def]
  have hlog_nn : 0 ≤ Real.log (Real.log 2 + 1) := Real.log_nonneg (by linarith)
  linarith

end CombinedTheorem1

end Papers.arxiv_2406_08193
