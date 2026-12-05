module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Hu, Tianyi Chen, Na Li, Kai Wang, Bo
   Dai, "Primal-Dual Spectral Representation for Off-policy Evaluation", arXiv:2410.17538 (v1),
   https://arxiv.org/abs/2410.17538. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.BoundedMomentsMGF
public import PaperLib.Probability.Concentration.SubGamma
public import PaperLib.Statistics.Sequential.MartingaleMLE
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Technical Minimax, Concentration, and PAC Learning Lemmas

Formalizes the minimax difference lemma, Hoeffding and Bernstein inequalities, the fast-rate PAC
bound for bounded OLS, and conditional MLE PAC bounds from `arXiv:2410.17538v1`.

## Main declarations

* `min_max_diff_le_finite_one_sided`, `min_max_diff_le_finite`, `min_max_diff_le_set_one_sided`,
  `min_max_diff_le_set`, `hoeffding_concentration_tail`, `hoeffding_concentration_tail_gt`,
  `hoeffding_concentration`, `bernstein_concentration_upper`, `bernstein_concentration_lower`,
  `bernstein_concentration_two_sided`, `cRegOLS`, `cRegOLS_def`, `ols_expected_loss_decomp`,
  `pac_regression_excess_risk`, `pac_regression_fast_rate`,
  `pac_regression_fast_rate_deterministic`, `pac_mle_seq`, `pac_mle_seq_log`, `pac_mle_iid`,
  `pac_mle_iid_log`.

## Source correspondence

* `sections/A4-analysis.tex` and `sections/A5-technical.tex`.

## Formalization Notes

* `sections/A5-technical.tex` (`\label{thm:hoeffding_concentration}`, l. 43) and `A4-analysis.tex`
  (l. 104) write $\log(1 / (2\delta))$ instead of $\log(2 / \delta)$.
* `sections/A5-technical.tex` (`\label{thm:bernstein_concentration}`, l. 51) writes two-sided $\pm$
  with $\log(1 / \delta)$ instead of $\log(2 / \delta)$ (one-sided holds at $\log(1/\delta)$).
* `sections/A5-technical.tex` (proof of `\label{thm:PAC_regression_fast_rate}`, l. 102) claims
  $Z_i(f) \in [-(b - a), b - a]$ instead of $[-(b - a)^2, (b - a)^2]$; the bound with
  $C_{\mathrm{reg}} = 8(b - a)^2 + \frac{4}{3}(b - a)$ holds via Bernstein's inequality and
  Popoviciu's conditional variance bound (factor $\frac{16}{3}(b - a)^2$).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_17538

private lemma measureReal_Iic_add_lt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (f : Ω → ℝ) (hf : AEMeasurable f P) (q : ℝ) :
    P.real {ω | f ω ≤ q} + P.real {ω | q < f ω} = 1 := by
  rw [← show {ω | f ω ≤ q}ᶜ = {ω | q < f ω} from by ext; simp [not_le],
    measureReal_add_measureReal_compl₀
      (by simpa [Set.preimage] using hf.nullMeasurableSet_preimage measurableSet_Iic),
    probReal_univ]

private lemma measureReal_le_add_lt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (f : Ω → ℝ) (hf : AEMeasurable f P) (q : ℝ) :
    P.real {ω | q ≤ f ω} + P.real {ω | f ω < q} = 1 := by
  simpa only [Pi.neg_apply, neg_le_neg_iff, neg_lt_neg_iff] using
    measureReal_Iic_add_lt P (-f) hf.neg (-q)

private lemma measureReal_le_of_gt_exp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (f : Ω → ℝ) (hf : AEMeasurable f P) (q c δ : ℝ) (hc : 0 < c)
    (hδ : 0 < δ) (ht : P.real {ω | q < f ω} ≤ c * Real.exp (-Real.log (c / δ))) :
    1 - δ ≤ P.real {ω | f ω ≤ q} := by
  rw [Real.exp_neg, Real.exp_log (div_pos hc hδ), inv_div] at ht
  linarith [measureReal_Iic_add_lt P f hf q, show c * (δ / c) = δ by field_simp]

private lemma sq_sub_le_sq_of_mem_Icc {a b u v : ℝ} (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) :
    (u - v) ^ 2 ≤ (b - a) ^ 2 := by
  have h : |u - v| ≤ b - a := abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
  simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (u - v)]) h

/-! ### Minimax Difference Lemma -/

/-- **Finite minimax difference lemma (one-sided)**. -/
theorem min_max_diff_le_finite_one_sided {α β : Type*} {X : Finset α} {Y : Finset β}
    (hX : X.Nonempty) (hY : Y.Nonempty) (F₁ F₂ : α → β → ℝ) :
    (X.inf' hX fun x ↦ Y.sup' hY fun y ↦ F₁ x y) - (X.inf' hX fun x ↦ Y.sup' hY fun y ↦ F₂ x y) ≤
      (X.product Y).sup' (hX.product hY) fun xy ↦ |F₁ xy.1 xy.2 - F₂ xy.1 xy.2| := by
  set ε := (X.product Y).sup' (hX.product hY) fun xy ↦ |F₁ xy.1 xy.2 - F₂ xy.1 xy.2|
  have hsup : ∀ x ∈ X, (Y.sup' hY fun y ↦ F₁ x y) ≤ (Y.sup' hY fun y ↦ F₂ x y) + ε :=
    fun x hx ↦ Finset.sup'_le hY _ fun y hy ↦ by
      have hd : F₁ x y - F₂ x y ≤ ε := (le_abs_self _).trans (Finset.le_sup'
        (fun xy : α × β ↦ |F₁ xy.1 xy.2 - F₂ xy.1 xy.2|) (Finset.mk_mem_product hx hy))
      dsimp only [ε] at hd; linarith [Finset.le_sup' (fun y' ↦ F₂ x y') hy]
  refine sub_le_comm.mpr (Finset.le_inf' hX _ fun x hx ↦ ?_)
  linarith [Finset.inf'_le (fun x' ↦ Y.sup' hY fun y ↦ F₁ x' y) hx, hsup x hx]

/-- **Finite minimax difference lemma (two-sided)**. -/
theorem min_max_diff_le_finite {α β : Type*} {X : Finset α} {Y : Finset β}
    (hX : X.Nonempty) (hY : Y.Nonempty) (F₁ F₂ : α → β → ℝ) :
    |(X.inf' hX fun x ↦ Y.sup' hY fun y ↦ F₁ x y) - (X.inf' hX fun x ↦ Y.sup' hY fun y ↦ F₂ x y)|
      ≤ (X.product Y).sup' (hX.product hY) fun xy ↦ |F₁ xy.1 xy.2 - F₂ xy.1 xy.2| :=
  abs_sub_le_iff.mpr ⟨min_max_diff_le_finite_one_sided hX hY F₁ F₂,
    (min_max_diff_le_finite_one_sided hX hY F₂ F₁).trans_eq
      (Finset.sup'_congr (hX.product hY) rfl fun _ _ ↦ abs_sub_comm _ _)⟩

/-- **Set minimax difference lemma (one-sided)**. -/
theorem min_max_diff_le_set_one_sided {α β : Type*} {Θ : Set α} {Ω : Set β}
    (hΘ : Θ.Nonempty) (hΩ : Ω.Nonempty) (F₁ F₂ : α → β → ℝ)
    (hB₂ : ∀ x ∈ Θ, BddAbove (F₂ x '' Ω)) (hL₁ : BddBelow ((fun x ↦ sSup (F₁ x '' Ω)) '' Θ))
    {ε : ℝ} (hdiff : ∀ x ∈ Θ, ∀ y ∈ Ω, F₁ x y - F₂ x y ≤ ε) :
    sInf ((fun x ↦ sSup (F₁ x '' Ω)) '' Θ) - sInf ((fun x ↦ sSup (F₂ x '' Ω)) '' Θ) ≤ ε := by
  have hsup : ∀ x ∈ Θ, sSup (F₁ x '' Ω) ≤ sSup (F₂ x '' Ω) + ε := fun x hx ↦
    csSup_le (hΩ.image (F₁ x)) fun _ ⟨y, hy, hz⟩ ↦ by
      rw [← hz]; linarith [hdiff x hx y hy, le_csSup (hB₂ x hx) ⟨y, hy, rfl⟩]
  refine sub_le_comm.mpr (le_csInf (hΘ.image fun x ↦ sSup (F₂ x '' Ω)) fun _ ⟨x, hx, hz⟩ ↦ ?_)
  rw [← hz]; linarith [csInf_le hL₁ ⟨x, hx, rfl⟩, hsup x hx]

/-- **Set minimax difference lemma (two-sided)**. -/
theorem min_max_diff_le_set {α β : Type*} {Θ : Set α} {Ω : Set β}
    (hΘ : Θ.Nonempty) (hΩ : Ω.Nonempty) (F₁ F₂ : α → β → ℝ)
    (hB₁ : ∀ x ∈ Θ, BddAbove (F₁ x '' Ω)) (hB₂ : ∀ x ∈ Θ, BddAbove (F₂ x '' Ω))
    (hL₁ : BddBelow ((fun x ↦ sSup (F₁ x '' Ω)) '' Θ))
    (hL₂ : BddBelow ((fun x ↦ sSup (F₂ x '' Ω)) '' Θ))
    {ε : ℝ} (hdiff : ∀ x ∈ Θ, ∀ y ∈ Ω, |F₁ x y - F₂ x y| ≤ ε) :
    |sInf ((fun x ↦ sSup (F₁ x '' Ω)) '' Θ) - sInf ((fun x ↦ sSup (F₂ x '' Ω)) '' Θ)| ≤ ε :=
  abs_sub_le_iff.mpr ⟨min_max_diff_le_set_one_sided hΘ hΩ F₁ F₂ hB₂ hL₁ fun x hx y hy ↦
    (le_abs_self _).trans (hdiff x hx y hy), min_max_diff_le_set_one_sided hΘ hΩ F₂ F₁ hB₁ hL₂
    fun x hx y hy ↦ (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (hdiff x hx y hy))⟩

/-! ### Hoeffding's Inequality -/

private lemma subgaussian_avg_centered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → ℝ} (hindep : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {a b μ : ℝ} (hIcc : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc a b)
    (hmean : ∀ i, P[X i] = μ) : HasSubgaussianMGF (fun ω ↦ ((N : ℝ)⁻¹ * ∑ i : Fin N, X i ω) - μ)
      (Real.toNNReal ((b - a) ^ 2 / (4 * (N : ℝ)))) P := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hY : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasSubgaussianMGF (fun ω ↦ X i ω - μ) ((‖b - a‖₊ / 2) ^ 2) P := fun i _ ↦ by
    simpa only [hmean i] using hasSubgaussianMGF_of_mem_Icc (hX_meas i) (hIcc i)
  have hsc := (HasSubgaussianMGF.sum_of_iIndepFun (hindep.comp (fun _ x ↦ x - μ)
    fun _ ↦ measurable_id.sub measurable_const) hY).const_mul (N : ℝ)⁻¹
  refine (HasSubgaussianMGF.mk hsc.integrable_exp_mul fun t ↦ (hsc.mgf_le t).trans_eq ?_).congr
    (Eventually.of_forall fun _ ↦ by
      simp [Finset.sum_sub_distrib, Finset.card_univ, Fintype.card_fin, mul_sub, hNpos.ne'])
  congr 3; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.coe_toNNReal _ (by positivity : 0 ≤ (b - a) ^ 2 / (4 * (N : ℝ)))]
  change ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) * ((‖b - a‖₊ : ℝ) / 2) ^ 2) = (b - a) ^ 2 / (4 * (N : ℝ))
  rw [coe_nnNorm, Real.norm_eq_abs, div_pow, sq_abs]; field_simp; ring

private lemma measureReal_lt_abs_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : HasSubgaussianMGF f 0 P) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r < |f ω|} = 0 := by
  have hnull : P {ω | r < |f ω|} = 0 := measure_mono_null (fun ω hω ↦ by
    intro h0; simp only [Set.mem_ofPred_eq, Pi.zero_apply] at hω h0; rw [h0, abs_zero] at hω
    linarith) (ae_iff.mp hf.ae_eq_zero_of_hasSubgaussianMGF_zero)
  simp [Measure.real, hnull]

/-- **Hoeffding's inequality (two-sided tail form, weak inequality)**. -/
theorem hoeffding_concentration_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → ℝ} (hindep : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {a b μ : ℝ} (hIcc : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc a b)
    (hmean : ∀ i, P[X i] = μ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |((N : ℝ)⁻¹ * ∑ i : Fin N, X i ω) - μ|} ≤
      2 * Real.exp (-2 * (N : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  have hsubG := subgaussian_avg_centered hN hindep hX_meas hIcc hmean
  by_cases hba : b - a = 0
  · rw [show Real.toNNReal ((b - a) ^ 2 / (4 * (N : ℝ))) = 0 by simp [hba]] at hsubG
    rcases hε.eq_or_lt with rfl | hεpos
    · rw [hba]
      exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans (by norm_num)
    · exact ((measureReal_mono fun _ hω ↦ hεpos.trans_le hω).trans_eq
        (measureReal_lt_abs_eq_zero hsubG le_rfl)).trans (by positivity)
  · have hb := hsubG.measureReal_abs_ge_le_two_mul_exp hε
    rw [Real.coe_toNNReal _ (by positivity)] at hb
    exact hb.trans_eq (by congr 2; field_simp [hba, (Nat.cast_pos.mpr hN).ne']; ring)

/-- **Hoeffding's inequality (two-sided strict tail form)**. -/
theorem hoeffding_concentration_tail_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → ℝ} (hindep : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {a b μ : ℝ} (hIcc : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc a b)
    (hmean : ∀ i, P[X i] = μ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε < |((N : ℝ)⁻¹ * ∑ i : Fin N, X i ω) - μ|} ≤
      2 * Real.exp (-2 * (N : ℝ) * ε ^ 2 / (b - a) ^ 2) :=
  (measureReal_mono fun _ hω ↦ le_of_lt (by simpa only [Set.mem_ofPred_eq] using hω)).trans
    (hoeffding_concentration_tail hN hindep hX_meas hIcc hmean hε)

/-- **Hoeffding's inequality (high-probability quantile form)** with sharp $\log(2/\delta)$. -/
theorem hoeffding_concentration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → ℝ} (hindep : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {a b μ : ℝ} (hab : a ≤ b)
    (hIcc : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc a b) (hmean : ∀ i, P[X i] = μ) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | |((N : ℝ)⁻¹ * ∑ i : Fin N, X i ω) - μ| ≤
      (b - a) * Real.sqrt (Real.log (2 / δ) / (2 * (N : ℝ)))} := by
  by_cases hδ1 : 1 ≤ δ
  · exact (by linarith : 1 - δ ≤ 0).trans measureReal_nonneg
  · set r := (b - a) * Real.sqrt (Real.log (2 / δ) / (2 * (N : ℝ)))
    have hr0 : 0 ≤ r := mul_nonneg (sub_nonneg.mpr hab) (Real.sqrt_nonneg _)
    have hm : AEMeasurable (fun ω ↦ |((N : ℝ)⁻¹ * ∑ i : Fin N, X i ω) - μ|) P :=
      continuous_abs.measurable.comp_aemeasurable
        (((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hX_meas i).const_mul _).sub_const μ)
    by_cases hba : b - a = 0
    · have hsubG := subgaussian_avg_centered hN hindep hX_meas hIcc hmean
      rw [show Real.toNNReal ((b - a) ^ 2 / (4 * (N : ℝ))) = 0 by simp [hba]] at hsubG
      linarith [measureReal_Iic_add_lt P _ hm r, measureReal_lt_abs_eq_zero hsubG hr0]
    · have hlog_nn : 0 ≤ Real.log (2 / δ) :=
        (Real.log_pos (by rw [one_lt_div hδ]; linarith [lt_of_not_ge hδ1])).le
      refine measureReal_le_of_gt_exp P _ hm r 2 δ (by norm_num) hδ
        ((hoeffding_concentration_tail_gt hN hindep hX_meas hIcc hmean hr0).trans_eq ?_)
      congr 2; rw [show r ^ 2 = (b - a) ^ 2 * (Real.log (2 / δ) / (2 * (N : ℝ))) by
        dsimp [r]; rw [mul_pow, Real.sq_sqrt (by positivity)]]
      field_simp [hba, (Nat.cast_pos.mpr hN).ne']

/-! ### Bernstein's Inequality -/

private lemma bernstein_scaled_subgamma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → ℝ} (hindep : iIndepFun X P)
    {μ σ B : ℝ} (hL2 : ∀ i, MemLp (X i) 2 P) (hmean : ∀ i, P[X i] = μ)
    (hvar : ∀ i, ∫ ω, (X i ω - μ) ^ 2 ∂P ≤ σ ^ 2) (hB : ∀ i, ∀ᵐ ω ∂P, X i ω - μ ≤ B)
    (hB0 : 0 ≤ B) : HasSubGammaMGF (fun ω ↦ ((N : ℝ)⁻¹ * ∑ i : Fin N, X i ω) - μ)
      (Real.toNNReal (σ ^ 2 / (N : ℝ))) (Real.toNNReal (B / (3 * (N : ℝ)))) P := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hNonempty : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  set Y : Fin N → Ω → ℝ := fun i ω ↦ (N : ℝ)⁻¹ * (X i ω - μ)
  have hY_subG : ∀ i ∈ (Finset.univ : Finset (Fin N)), HasSubGammaMGF (Y i)
      (Real.toNNReal (σ ^ 2 / (N : ℝ) ^ 2)) (Real.toNNReal (B / (3 * (N : ℝ)))) P := fun i _ ↦ by
    have hYi_mean : P[Y i] = 0 := by simp [Y, integral_const_mul,
      integral_sub ((hL2 i).integrable one_le_two) (integrable_const μ), hmean i]
    have hYi_le : ∀ᵐ ω ∂P, Y i ω ≤ ((Real.toNNReal (B / (N : ℝ)) : ℝ≥0) : ℝ) :=
      (hB i).mono fun _ hω ↦ by rw [Real.coe_toNNReal _ (by positivity), div_eq_inv_mul]; exact
        mul_le_mul_of_nonneg_left hω (inv_nonneg.mpr (Nat.cast_nonneg N))
    refine (hasSubGammaMGF_of_memLp_of_ae_le (((hL2 i).sub (memLp_const μ)).const_smul (N : ℝ)⁻¹)
      hYi_mean hYi_le).mono (Real.toNNReal_le_toNNReal ?_) ?_
    · change ∫ ω, Y i ω ^ 2 ∂P ≤ σ ^ 2 / (N : ℝ) ^ 2
      rw [show (fun ω ↦ Y i ω ^ 2) = fun ω ↦ ((N : ℝ)⁻¹) ^ 2 * (X i ω - μ) ^ 2 from
        funext fun _ ↦ by simp [Y, mul_pow], integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (hvar i) (by positivity)).trans_eq (by ring)
    · rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_ofNat,
        Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]; ring_nf; rfl
  have hsum := HasSubGammaMGF.sum_of_iIndepFun (hindep.comp (fun _ x ↦ (N : ℝ)⁻¹ * (x - μ))
    fun _ ↦ measurable_const.mul (measurable_id.sub measurable_const)) hY_subG
  rw [show (∑ _i ∈ (Finset.univ : Finset (Fin N)), Real.toNNReal (σ ^ 2 / (N : ℝ) ^ 2)) =
    Real.toNNReal (σ ^ 2 / (N : ℝ)) from NNReal.coe_injective (by
      rw [NNReal.coe_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
      field_simp [hNpos.ne']), ← Finset.sup'_eq_sup Finset.univ_nonempty,
    Finset.sup'_const] at hsum
  exact hsum.congr (Eventually.of_forall fun _ ↦ by dsimp [Y]; simp [← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.card_univ, Fintype.card_fin, mul_sub, hNpos.ne'])

private lemma bernstein_scaled_subgamma_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → ℝ} (hindep : iIndepFun X P)
    {μ σ B : ℝ} (hL2 : ∀ i, MemLp (X i) 2 P) (hmean : ∀ i, P[X i] = μ)
    (hvar : ∀ i, ∫ ω, (X i ω - μ) ^ 2 ∂P ≤ σ ^ 2) (hB : ∀ i, ∀ᵐ ω ∂P, μ - X i ω ≤ B)
    (hB0 : 0 ≤ B) : HasSubGammaMGF (fun ω ↦ -(((N : ℝ)⁻¹ * ∑ i : Fin N, X i ω) - μ))
      (Real.toNNReal (σ ^ 2 / (N : ℝ))) (Real.toNNReal (B / (3 * (N : ℝ)))) P :=
  (bernstein_scaled_subgamma hN (hindep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg) (μ := -μ)
    (fun i ↦ (hL2 i).neg) (fun i ↦ by simp [integral_neg, hmean i]) (fun i ↦ (hvar i).trans_eq'
      (integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [Function.comp_apply]; ring)))
    (fun i ↦ (hB i).mono fun _ hω ↦ by dsimp; linarith) hB0).congr (Eventually.of_forall fun _ ↦ by
      simp [Finset.sum_neg_distrib, mul_neg, sub_neg_eq_add]; ring)

private lemma subgamma_quantile_eq (N : ℕ) {σ B s : ℝ} (hσ : 0 ≤ σ) (hB0 : 0 ≤ B) :
    Real.sqrt (2 * ((Real.toNNReal (σ ^ 2 / (N : ℝ)) : ℝ≥0) : ℝ) * s) +
        ((Real.toNNReal (B / (3 * (N : ℝ))) : ℝ≥0) : ℝ) * s =
      σ * Real.sqrt (2 * s / (N : ℝ)) + B * s / (3 * (N : ℝ)) := by
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), show
    2 * (σ ^ 2 / (N : ℝ)) * s = σ ^ 2 * (2 * s / (N : ℝ)) by ring, Real.sqrt_mul (sq_nonneg σ),
    Real.sqrt_sq hσ]; ring

private lemma bernstein_subgamma_quantile {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (N : ℕ) {σ B δ : ℝ} (f : Ω → ℝ) (hf : AEMeasurable f P)
    (hsg : HasSubGammaMGF f (Real.toNNReal (σ ^ 2 / (N : ℝ)))
      (Real.toNNReal (B / (3 * (N : ℝ)))) P) (hσ : 0 ≤ σ) (hB0 : 0 ≤ B) (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | f ω ≤ σ * Real.sqrt (2 * Real.log (1 / δ) / (N : ℝ)) +
      B * Real.log (1 / δ) / (3 * (N : ℝ))} := by
  by_cases hδ1 : 1 ≤ δ
  · exact (by linarith : 1 - δ ≤ 0).trans measureReal_nonneg
  · have htail := hsg.measureReal_gt_quantile_le (s := Real.log (1 / δ))
      (Real.log_pos (by rw [one_lt_div hδ]; exact lt_of_not_ge hδ1)).le
    rw [subgamma_quantile_eq N hσ hB0] at htail
    exact measureReal_le_of_gt_exp P f hf _ 1 δ zero_lt_one hδ (by rwa [one_mul])

/-- **Bernstein's inequality (one-sided upper tail)** at quantile $\log(1/\delta)$. -/
theorem bernstein_concentration_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → ℝ} (hindep : iIndepFun X P)
    {μ σ B : ℝ} (hL2 : ∀ i, MemLp (X i) 2 P) (hmean : ∀ i, P[X i] = μ)
    (hvar : ∀ i, ∫ ω, (X i ω - μ) ^ 2 ∂P ≤ σ ^ 2) (hB : ∀ i, ∀ᵐ ω ∂P, X i ω - μ ≤ B)
    (hσ : 0 ≤ σ) (hB0 : 0 ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | ((N : ℝ)⁻¹ * ∑ i : Fin N, X i ω) - μ ≤
      σ * Real.sqrt (2 * Real.log (1 / δ) / (N : ℝ)) + B * Real.log (1 / δ) / (3 * (N : ℝ))} :=
  bernstein_subgamma_quantile N _ (((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
    (hL2 i).aestronglyMeasurable.aemeasurable).const_mul (N : ℝ)⁻¹).sub_const μ)
    (bernstein_scaled_subgamma hN hindep hL2 hmean hvar hB hB0) hσ hB0 hδ

/-- **Bernstein's inequality (one-sided lower tail)** at quantile $\log(1/\delta)$. -/
theorem bernstein_concentration_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → ℝ} (hindep : iIndepFun X P)
    {μ σ B : ℝ} (hL2 : ∀ i, MemLp (X i) 2 P) (hmean : ∀ i, P[X i] = μ)
    (hvar : ∀ i, ∫ ω, (X i ω - μ) ^ 2 ∂P ≤ σ ^ 2) (hB : ∀ i, ∀ᵐ ω ∂P, μ - X i ω ≤ B)
    (hσ : 0 ≤ σ) (hB0 : 0 ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | -(σ * Real.sqrt (2 * Real.log (1 / δ) / (N : ℝ)) +
      B * Real.log (1 / δ) / (3 * (N : ℝ))) ≤ ((N : ℝ)⁻¹ * ∑ i : Fin N, X i ω) - μ} :=
  (bernstein_subgamma_quantile N _ ((((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
    (hL2 i).aestronglyMeasurable.aemeasurable).const_mul (N : ℝ)⁻¹).sub_const μ).neg)
    (bernstein_scaled_subgamma_neg hN hindep hL2 hmean hvar hB hB0) hσ hB0 hδ).trans_eq
    (by congr 1; ext ω; simp only [Set.mem_ofPred_eq, Pi.neg_apply, neg_le])

/-- **Bernstein's inequality (two-sided sharp quantile bound)** with $\log(2/\delta)$. -/
theorem bernstein_concentration_two_sided {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → ℝ} (hindep : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) {μ σ B : ℝ} (hmean : ∀ i, P[X i] = μ)
    (hvar : ∀ i, ∫ ω, (X i ω - μ) ^ 2 ∂P ≤ σ ^ 2) (hB : ∀ i, ∀ᵐ ω ∂P, |X i ω - μ| ≤ B)
    (hσ : 0 ≤ σ) (hB0 : 0 ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | |((N : ℝ)⁻¹ * ∑ i : Fin N, X i ω) - μ| ≤
      σ * Real.sqrt (2 * Real.log (2 / δ) / (N : ℝ)) + B * Real.log (2 / δ) / (3 * (N : ℝ))} := by
  by_cases hδ1 : 1 ≤ δ
  · exact (by linarith : 1 - δ ≤ 0).trans measureReal_nonneg
  · have hL2 : ∀ i, MemLp (X i) 2 P := fun i ↦ ((MemLp.of_bound
      ((hX_meas i).sub_const μ).aestronglyMeasurable B (by simpa [Real.norm_eq_abs] using hB i)).add
      (memLp_const μ)).ae_eq (Eventually.of_forall fun _ ↦ by simp)
    have h2sg : HasTwoSidedSubGammaMGF (fun ω ↦ ((N : ℝ)⁻¹ * ∑ i : Fin N, X i ω) - μ)
        (Real.toNNReal (σ ^ 2 / (N : ℝ))) (Real.toNNReal (B / (3 * (N : ℝ)))) P :=
      hasTwoSidedSubGammaMGF_iff.mpr ⟨bernstein_scaled_subgamma hN hindep hL2 hmean hvar
        (fun i ↦ (hB i).mono fun _ hω ↦ (le_abs_self _).trans hω) hB0,
        bernstein_scaled_subgamma_neg hN hindep hL2 hmean hvar
          (fun i ↦ (hB i).mono fun _ hω ↦ by linarith [(neg_le_abs (X i _ - μ)).trans hω]) hB0⟩
    have htail := h2sg.measureReal_abs_gt_quantile_le (s := Real.log (2 / δ))
      (Real.log_pos (by rw [one_lt_div hδ]; linarith [lt_of_not_ge hδ1])).le
    rw [subgamma_quantile_eq N hσ hB0] at htail
    exact measureReal_le_of_gt_exp P _ (continuous_abs.measurable.comp_aemeasurable
      (((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hX_meas i).const_mul _).sub_const μ))
      _ 2 δ (by norm_num) hδ htail

/-! ### Fast-Rate PAC Bound for OLS -/

/-- Universal constant $C_{\mathrm{reg}} = 8(b - a)^2 + \frac{4}{3}(b - a)$ in the fast-rate
PAC bound for bounded ordinary least squares regression on $[a, b]$. -/
noncomputable def cRegOLS (a b : ℝ) : ℝ := 8 * (b - a) ^ 2 + (4 / 3) * (b - a)

@[simp] lemma cRegOLS_def (a b : ℝ) : cRegOLS a b = 8 * (b - a) ^ 2 + (4 / 3) * (b - a) := by rfl

private lemma ae_snd_mem_Icc_compProd {X : Type*} [MeasurableSpace X] (μX : Measure X)
    [IsProbabilityMeasure μX] {κ : Kernel X ℝ} [IsMarkovKernel κ] {a b : ℝ}
    (hY : ∀ x, ∀ᵐ y ∂(κ x), y ∈ Set.Icc a b) : ∀ᵐ p ∂(μX ⊗ₘ κ), p.2 ∈ Set.Icc a b := by
  rw [ae_iff, show {p : X × ℝ | ¬p.2 ∈ Set.Icc a b} = Prod.snd ⁻¹' (Set.Icc a b)ᶜ from rfl,
    Measure.compProd_apply (measurableSet_Icc.compl.preimage measurable_snd),
    show (fun x ↦ κ x (Prod.mk x ⁻¹' (Prod.snd ⁻¹' (Set.Icc a b)ᶜ))) = fun _ ↦ 0 from
      funext fun x ↦ by simpa [Set.preimage] using ae_iff.mp (hY x), lintegral_zero]

private lemma integrable_sub_sq_compProd {X : Type*} [MeasurableSpace X] (μX : Measure X)
    [IsProbabilityMeasure μX] {κ : Kernel X ℝ} [IsMarkovKernel κ] {a b : ℝ}
    (hY : ∀ x, ∀ᵐ y ∂(κ x), y ∈ Set.Icc a b) {g : X → ℝ} (hg_m : Measurable g)
    (hg_Icc : ∀ x, g x ∈ Set.Icc a b) : Integrable (fun p : X × ℝ ↦ (g p.1 - p.2) ^ 2) (μX ⊗ₘ κ) :=
  Integrable.of_mem_Icc 0 ((b - a) ^ 2) (by fun_prop) ((ae_snd_mem_Icc_compProd μX hY).mono
    fun p hp ↦ ⟨sq_nonneg _, sq_sub_le_sq_of_mem_Icc (hg_Icc p.1) hp⟩)

private lemma integrable_sub_sq_kernel {κ0 : Measure ℝ} [IsProbabilityMeasure κ0] {a b m : ℝ}
    (hm : m ∈ Set.Icc a b) (hY : ∀ᵐ y ∂κ0, y ∈ Set.Icc a b) :
    Integrable (fun y : ℝ ↦ (m - y) ^ 2) κ0 :=
  Integrable.of_mem_Icc 0 ((b - a) ^ 2) (by fun_prop)
    (hY.mono fun _ hy ↦ ⟨sq_nonneg _, sq_sub_le_sq_of_mem_Icc hm hy⟩)

private lemma integral_sq_shift_zero_cross {κ0 : Measure ℝ} [IsProbabilityMeasure κ0]
    {a b m0 m1 : ℝ} (hm1 : m1 ∈ Set.Icc a b) (hY : ∀ᵐ y ∂κ0, y ∈ Set.Icc a b)
    (hmean : ∫ y, y ∂κ0 = m1) :
    ∫ y, (m0 - y) ^ 2 ∂κ0 = (∫ y, (m1 - y) ^ 2 ∂κ0) + (m0 - m1) ^ 2 := by
  have hy : Integrable (fun y ↦ y) κ0 := Integrable.of_mem_Icc a b measurable_id.aemeasurable hY
  have hm := integrable_sub_sq_kernel hm1 hY
  have hz : ∫ y, 2 * (m0 - m1) * (m1 - y) ∂κ0 = 0 := by
    rw [integral_const_mul, integral_sub (integrable_const m1) hy, integral_const, probReal_univ,
      smul_eq_mul, one_mul, hmean, sub_self, mul_zero]
  have ha1 := integral_add (hm.add (integrable_const ((m0 - m1) ^ 2)))
    (((integrable_const m1).sub hy).const_mul (2 * (m0 - m1)))
  have ha2 := integral_add hm (integrable_const ((m0 - m1) ^ 2))
  simp only [Pi.add_apply, Pi.sub_apply] at ha1 ha2
  rw [show (fun y : ℝ ↦ (m0 - y) ^ 2) = fun y ↦ (m1 - y) ^ 2 + (m0 - m1) ^ 2 + 2 * (m0 - m1) *
    (m1 - y) from funext fun _ ↦ by ring, ha1, hz, add_zero, ha2, integral_const, probReal_univ,
    smul_eq_mul, one_mul]

private lemma cond_var_le_quarter_sq_sub {κ0 : Measure ℝ} [IsProbabilityMeasure κ0] {a b m : ℝ}
    (hm : m ∈ Set.Icc a b) (hY : ∀ᵐ y ∂κ0, y ∈ Set.Icc a b) (hmean : ∫ y, y ∂κ0 = m) :
    ∫ y, (m - y) ^ 2 ∂κ0 ≤ (b - a) ^ 2 / 4 := by
  have hmid : (a + b) / 2 ∈ Set.Icc a b := ⟨by linarith [hm.1, hm.2], by linarith [hm.1, hm.2]⟩
  have h1 := integral_mono_ae (integrable_sub_sq_kernel hmid hY)
    (integrable_const ((b - a) ^ 2 / 4)) (hY.mono fun _ hy ↦ by nlinarith [hy.1, hy.2])
  have hmid_eq := integral_sq_shift_zero_cross (m0 := (a + b) / 2) hm hY hmean
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
  linarith [sq_nonneg ((a + b) / 2 - m)]

/-- **Expected squared-loss excess risk identity**. -/
theorem ols_expected_loss_decomp {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {κ : Kernel X ℝ} [IsMarkovKernel κ] {a b : ℝ}
    (hY_Icc : ∀ x, ∀ᵐ y ∂(κ x), y ∈ Set.Icc a b) {f fStar : X → ℝ} (hf_meas : Measurable f)
    (hf_Icc : ∀ x, f x ∈ Set.Icc a b) (hfStar_meas : Measurable fStar)
    (hfStar_Icc : ∀ x, fStar x ∈ Set.Icc a b) (hfStar_mean : ∀ x, ∫ y, y ∂(κ x) = fStar x) :
    ∫ p : X × ℝ, (f p.1 - p.2) ^ 2 ∂(μX ⊗ₘ κ) =
      ∫ p : X × ℝ, (fStar p.1 - p.2) ^ 2 ∂(μX ⊗ₘ κ) + ∫ x, (f x - fStar x) ^ 2 ∂μX := by
  have hfs := integrable_sub_sq_compProd μX hY_Icc hfStar_meas hfStar_Icc
  have herr : Integrable (fun x ↦ (f x - fStar x) ^ 2) μX := Integrable.of_mem_Icc 0 ((b - a) ^ 2)
    (by fun_prop) (Eventually.of_forall fun x ↦
      ⟨sq_nonneg _, sq_sub_le_sq_of_mem_Icc (hf_Icc x) (hfStar_Icc x)⟩)
  rw [Measure.integral_compProd (integrable_sub_sq_compProd μX hY_Icc hf_meas hf_Icc),
    Measure.integral_compProd hfs, show (fun x ↦ ∫ y, (f x - y) ^ 2 ∂(κ x)) = fun x ↦
      (∫ y, (fStar x - y) ^ 2 ∂(κ x)) + (f x - fStar x) ^ 2 from funext fun x ↦
        integral_sq_shift_zero_cross (hfStar_Icc x) (hY_Icc x) (hfStar_mean x)]
  exact integral_add hfs.integral_compProd herr

private lemma diff_sq_integral_le {X : Type*} [MeasurableSpace X] (μX : Measure X)
    [IsProbabilityMeasure μX] {κ : Kernel X ℝ} [IsMarkovKernel κ] {a b : ℝ}
    (hY_Icc : ∀ x, ∀ᵐ y ∂(κ x), y ∈ Set.Icc a b) {f fStar : X → ℝ} (hf_meas : Measurable f)
    (hf_Icc : ∀ x, f x ∈ Set.Icc a b) (hfStar_meas : Measurable fStar)
    (hfStar_Icc : ∀ x, fStar x ∈ Set.Icc a b) (hfStar_mean : ∀ x, ∫ y, y ∂(κ x) = fStar x) :
    ∫ p : X × ℝ, ((f p.1 - p.2) ^ 2 - (fStar p.1 - p.2) ^ 2) ^ 2 ∂(μX ⊗ₘ κ) ≤
      2 * (b - a) ^ 2 * ∫ x, (f x - fStar x) ^ 2 ∂μX := by
  let diff : X × ℝ → ℝ := fun p ↦ (f p.1 - p.2) ^ 2 - (fStar p.1 - p.2) ^ 2
  have hint_sq2 : Integrable (fun p ↦ diff p ^ 2) (μX ⊗ₘ κ) :=
    Integrable.of_mem_Icc 0 ((b - a) ^ 4) (by fun_prop)
      ((ae_snd_mem_Icc_compProd μX hY_Icc).mono fun p hp ↦ ⟨sq_nonneg _, by
        nlinarith [sq_sub_le_sq_of_mem_Icc (hf_Icc p.1) hp, sq_sub_le_sq_of_mem_Icc
          (hfStar_Icc p.1) hp, sq_nonneg (f p.1 - p.2), sq_nonneg (fStar p.1 - p.2)]⟩)
  have hint_rhs : Integrable (fun x ↦ 2 * (b - a) ^ 2 * (f x - fStar x) ^ 2) μX :=
    Integrable.of_mem_Icc 0 (2 * (b - a) ^ 4) (by fun_prop) (Eventually.of_forall fun x ↦
      ⟨by positivity, by
        nlinarith [sq_sub_le_sq_of_mem_Icc (hf_Icc x) (hfStar_Icc x), sq_nonneg (b - a)]⟩)
  have hinner (x : X) : ∫ y, diff (x, y) ^ 2 ∂(κ x) ≤ 2 * (b - a) ^ 2 * (f x - fStar x) ^ 2 := by
    have hvar_y := cond_var_le_quarter_sq_sub (hfStar_Icc x) (hY_Icc x) (hfStar_mean x)
    have hshift := integral_sq_shift_zero_cross (m0 := (f x + fStar x) / 2)
      (hfStar_Icc x) (hY_Icc x) (hfStar_mean x)
    have hmid : ((f x + fStar x) / 2 - fStar x) ^ 2 ≤ (b - a) ^ 2 / 4 := by
      nlinarith [sq_sub_le_sq_of_mem_Icc (hf_Icc x) (hfStar_Icc x)]
    rw [show (fun y ↦ diff (x, y) ^ 2) = fun y ↦ (4 * (f x - fStar x) ^ 2) *
        ((f x + fStar x) / 2 - y) ^ 2 from funext fun _ ↦ by dsimp [diff]; ring,
      integral_const_mul]; nlinarith [sq_nonneg (f x - fStar x)]
  rw [Measure.integral_compProd hint_sq2]; exact (integral_mono hint_sq2.integral_compProd
    hint_rhs hinner).trans_eq (integral_const_mul (2 * (b - a) ^ 2) _)

private lemma pac_regression_fixed_bound {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {μX : Measure X} [IsProbabilityMeasure μX]
    {κ : Kernel X ℝ} [IsMarkovKernel κ] {N : ℕ} (hN : 0 < N) {XYseq : Fin N → Ω → X × ℝ}
    (hXY_meas : ∀ i, Measurable (XYseq i)) (hindep : iIndepFun XYseq P)
    (hlaw : ∀ i, P.map (XYseq i) = μX ⊗ₘ κ) {a b : ℝ} (hab : a ≤ b)
    (hY_Icc : ∀ x, ∀ᵐ y ∂(κ x), y ∈ Set.Icc a b) {f fStar : X → ℝ} (hf_meas : Measurable f)
    (hf_Icc : ∀ x, f x ∈ Set.Icc a b) (hfStar_meas : Measurable fStar)
    (hfStar_Icc : ∀ x, fStar x ∈ Set.Icc a b) (hfStar_mean : ∀ x, ∫ y, y ∂(κ x) = fStar x)
    {δ' : ℝ} (hδ' : 0 < δ') (hδ'1 : δ' < 1) :
    P.real {ω | 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, (f (XYseq i ω).1 - (XYseq i ω).2) ^ 2 -
          (N : ℝ)⁻¹ * ∑ i : Fin N, (fStar (XYseq i ω).1 - (XYseq i ω).2) ^ 2) +
        cRegOLS a b * Real.log (1 / δ') / (N : ℝ) < ∫ x, (f x - fStar x) ^ 2 ∂μX} ≤ δ' := by
  let Err := ∫ x, (f x - fStar x) ^ 2 ∂μX
  have hErr_nn : 0 ≤ Err := integral_nonneg fun _ ↦ sq_nonneg _
  let diff : X × ℝ → ℝ := fun p ↦ (f p.1 - p.2) ^ 2 - (fStar p.1 - p.2) ^ 2
  have hdiff_m : Measurable diff := by fun_prop
  have hae_diff : ∀ᵐ p ∂(μX ⊗ₘ κ), diff p ∈ Set.Icc (-((b - a) ^ 2)) ((b - a) ^ 2) :=
    (ae_snd_mem_Icc_compProd μX hY_Icc).mono fun p hp ↦
      ⟨by nlinarith [sq_sub_le_sq_of_mem_Icc (hfStar_Icc p.1) hp, sq_nonneg (f p.1 - p.2)],
       by nlinarith [sq_sub_le_sq_of_mem_Icc (hf_Icc p.1) hp, sq_nonneg (fStar p.1 - p.2)]⟩
  have hint_diff := Integrable.of_mem_Icc (-(b - a) ^ 2) ((b - a) ^ 2) hdiff_m.aemeasurable hae_diff
  have hint_sq2 : Integrable (fun p ↦ diff p ^ 2) (μX ⊗ₘ κ) := Integrable.of_mem_Icc 0
    ((b - a) ^ 4) (hdiff_m.pow_const 2).aemeasurable
    (hae_diff.mono fun _ hp ↦ ⟨sq_nonneg _, by nlinarith [hp.1, hp.2]⟩)
  have hdiff_mean : ∫ p, diff p ∂(μX ⊗ₘ κ) = Err := by
    change ∫ p, ((f p.1 - p.2) ^ 2 - (fStar p.1 - p.2) ^ 2) ∂(μX ⊗ₘ κ) = Err
    rw [integral_sub (integrable_sub_sq_compProd μX hY_Icc hf_meas hf_Icc)
      (integrable_sub_sq_compProd μX hY_Icc hfStar_meas hfStar_Icc),
      ols_expected_loss_decomp hY_Icc hf_meas hf_Icc hfStar_meas hfStar_Icc hfStar_mean]; ring
  have hErr_le : Err ≤ (b - a) ^ 2 := by
    rw [← hdiff_mean]; exact (integral_mono_ae hint_diff (integrable_const ((b - a) ^ 2))
      (hae_diff.mono fun _ hp ↦ hp.2)).trans_eq (by simp [integral_const, probReal_univ])
  have hdiff_var : ∫ p, (diff p - Err) ^ 2 ∂(μX ⊗ₘ κ) ≤ 2 * (b - a) ^ 2 * Err := by
    have hadd1 := integral_add (hint_sq2.sub (hint_diff.const_mul (2 * Err)))
      (integrable_const (Err ^ 2))
    have hadd2 := integral_sub hint_sq2 (hint_diff.const_mul (2 * Err))
    simp only [Pi.sub_apply] at hadd1 hadd2
    rw [show (fun p ↦ (diff p - Err) ^ 2) = fun p ↦ diff p ^ 2 - 2 * Err * diff p + Err ^ 2 from
      funext fun _ ↦ by ring, hadd1, hadd2, integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, hdiff_mean]
    nlinarith [diff_sq_integral_le μX hY_Icc hf_meas hf_Icc hfStar_meas hfStar_Icc hfStar_mean,
      sq_nonneg Err]
  let Z : Fin N → Ω → ℝ := fun i ω ↦ -(diff (XYseq i ω))
  have hZ_Icc : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc (-((b - a) ^ 2)) ((b - a) ^ 2) := fun i ↦
    (ae_of_ae_map (hXY_meas i).aemeasurable (hlaw i ▸ hae_diff)).mono fun _ hω ↦
      ⟨by linarith [hω.2], by linarith [hω.1]⟩
  let σ := Real.sqrt (2 * (b - a) ^ 2 * Err)
  have hZ_var : ∀ i, ∫ ω, (Z i ω - -Err) ^ 2 ∂P ≤ σ ^ 2 := fun i ↦ by
    rw [show (fun ω ↦ (Z i ω - -Err) ^ 2) = fun ω ↦ (diff (XYseq i ω) - Err) ^ 2 from
      funext fun _ ↦ by dsimp [Z]; ring, ← integral_map (hXY_meas i).aemeasurable
      ((hdiff_m.sub_const Err).pow_const 2).aestronglyMeasurable, hlaw i,
      Real.sq_sqrt (by positivity)]; exact hdiff_var
  have hbern := bernstein_concentration_upper (B := 2 * (b - a) ^ 2) hN (hindep.comp
    (fun _ p ↦ -diff p) fun _ ↦ hdiff_m.neg) (fun i ↦ MemLp.of_bound (hdiff_m.neg.comp
      (hXY_meas i)).aestronglyMeasurable ((b - a) ^ 2) ((hZ_Icc i).mono fun _ hω ↦ by
        rw [Real.norm_eq_abs]; exact abs_le.mpr hω)) (fun i ↦ by dsimp [Z]; rw [integral_neg,
          ← integral_map (hXY_meas i).aemeasurable hdiff_m.aestronglyMeasurable, hlaw i,
          hdiff_mean]) hZ_var (fun i ↦ (hZ_Icc i).mono fun _ hω ↦ by
            dsimp; linarith [hω.2, hErr_le]) (Real.sqrt_nonneg _) (by positivity) hδ'
  set s := Real.log (1 / δ')
  have hs : 0 ≤ s := (Real.log_pos (by rw [one_lt_div hδ']; exact hδ'1)).le
  let g : Ω → ℝ := fun ω ↦ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, (f (XYseq i ω).1 - (XYseq i ω).2) ^ 2 -
    (N : ℝ)⁻¹ * ∑ i : Fin N, (fStar (XYseq i ω).1 - (XYseq i ω).2) ^ 2) + cRegOLS a b * s / (N : ℝ)
  have hgood_prob : 1 - δ' ≤ P.real {ω | Err ≤ g ω} := by
    refine hbern.trans (measureReal_mono fun ω hω ↦ ?_)
    simp only [Set.mem_ofPred_eq, Function.comp_apply, diff, sub_neg_eq_add, g] at hω ⊢
    rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, mul_neg, mul_sub] at hω
    have ham : σ * Real.sqrt (2 * s / (N : ℝ)) ≤ Err / 2 + 2 * (b - a) ^ 2 * s / (N : ℝ) :=
      (sq_le_sq₀ (by positivity) (by positivity)).mp (by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        linarith [sq_nonneg (Err / 2 - 2 * (b - a) ^ 2 * s / (N : ℝ)), show 2 * (b - a) ^ 2 * Err *
          (2 * s / (N : ℝ)) = (Err / 2 + 2 * (b - a) ^ 2 * s / (N : ℝ)) ^ 2 -
            (Err / 2 - 2 * (b - a) ^ 2 * s / (N : ℝ)) ^ 2 by ring])
    have hmul_c : (16 / 3) * (b - a) ^ 2 * s / (N : ℝ) ≤ cRegOLS a b * s / (N : ℝ) := by
      gcongr; rw [cRegOLS_def]; nlinarith [sq_nonneg (b - a), sub_nonneg.mpr hab]
    linarith [show 2 * (2 * (b - a) ^ 2 * s / (N : ℝ) + 2 * (b - a) ^ 2 * s / (3 * (N : ℝ))) =
      (16 / 3) * (b - a) ^ 2 * s / (N : ℝ) by ring]
  linarith [measureReal_le_add_lt P g (by dsimp [g]; fun_prop) Err]

/-- **Fast-rate PAC excess-risk bound for bounded OLS**. -/
theorem pac_regression_excess_risk {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {μX : Measure X} [IsProbabilityMeasure μX]
    {κ : Kernel X ℝ} [IsMarkovKernel κ] {N : ℕ} (hN : 0 < N) {XYseq : Fin N → Ω → X × ℝ}
    (hXY_meas : ∀ i, Measurable (XYseq i)) (hindep : iIndepFun XYseq P)
    (hlaw : ∀ i, P.map (XYseq i) = μX ⊗ₘ κ) {a b : ℝ} (hab : a ≤ b)
    (hY_Icc : ∀ x, ∀ᵐ y ∂(κ x), y ∈ Set.Icc a b) {fStar : X → ℝ}
    (hfStar_mean : ∀ x, ∫ y, y ∂(κ x) = fStar x) (hfStar_Icc : ∀ x, fStar x ∈ Set.Icc a b)
    (hfStar_meas : Measurable fStar) {F : Finset (X → ℝ)} (hF_mem : fStar ∈ F)
    (hF_meas : ∀ f ∈ F, Measurable f) (hF_Icc : ∀ f ∈ F, ∀ x, f x ∈ Set.Icc a b)
    {fHat : Ω → X → ℝ} (hfHat_mem : ∀ ω, fHat ω ∈ F) (herm : ∀ ω, ∀ f ∈ F,
      ((N : ℝ)⁻¹ * ∑ i : Fin N, (fHat ω (XYseq i ω).1 - (XYseq i ω).2) ^ 2) ≤
        ((N : ℝ)⁻¹ * ∑ i : Fin N, (f (XYseq i ω).1 - (XYseq i ω).2) ^ 2)) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | ∫ x, (fHat ω x - fStar x) ^ 2 ∂μX ≤
      cRegOLS a b * Real.log ((F.card : ℝ) / δ) / (N : ℝ)} := by
  by_cases hδ1 : 1 ≤ δ
  · exact (by linarith : 1 - δ ≤ 0).trans measureReal_nonneg
  · have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨fStar, hF_mem⟩)
    let δ' := δ / (F.card : ℝ); have hδ' : 0 < δ' := by positivity
    have hδ'1 : δ' < 1 := (div_lt_one hF_pos).mpr (by linarith [lt_of_not_ge hδ1,
      (show (1 : ℝ) ≤ F.card from by exact_mod_cast Finset.card_pos.mpr ⟨_, hF_mem⟩)])
    let bad : (X → ℝ) → Set Ω := fun f ↦ {ω | 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N,
      (f (XYseq i ω).1 - (XYseq i ω).2) ^ 2 - (N : ℝ)⁻¹ * ∑ i : Fin N,
        (fStar (XYseq i ω).1 - (XYseq i ω).2) ^ 2) + cRegOLS a b * Real.log (1 / δ') / (N : ℝ) <
      ∫ x, (f x - fStar x) ^ 2 ∂μX}
    have hunion_le : P.real (⋃ f ∈ F, bad f) ≤ δ := (measureReal_biUnion_finset_le F bad).trans
      ((Finset.sum_le_sum fun f hf ↦ pac_regression_fixed_bound hN hXY_meas hindep hlaw hab hY_Icc
        (hF_meas f hf) (hF_Icc f hf) hfStar_meas hfStar_Icc hfStar_mean hδ' hδ'1).trans_eq
        (by simp only [Finset.sum_const, nsmul_eq_mul, δ']; field_simp [hF_pos.ne']))
    have hgood_sub : (⋃ f ∈ F, bad f)ᶜ ⊆ {ω | ∫ x, (fHat ω x - fStar x) ^ 2 ∂μX ≤
        cRegOLS a b * Real.log ((F.card : ℝ) / δ) / (N : ℝ)} := fun ω hω ↦ by
      simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and, bad,
        Set.mem_ofPred_eq, not_lt] at hω ⊢
      have hbad_f := hω (fHat ω) (hfHat_mem ω)
      rw [show 1 / δ' = (F.card : ℝ) / δ by dsimp [δ']; rw [one_div, inv_div]] at hbad_f
      linarith [herm ω fStar hF_mem]
    have hmeas_union : NullMeasurableSet (⋃ f ∈ F, bad f) P :=
      NullMeasurableSet.biUnion F.countable_toSet fun f hf ↦
        (measurableSet_lt (by have := hF_meas f hf; fun_prop) measurable_const).nullMeasurableSet
    have hcompl_eq := (measureReal_add_measureReal_compl₀ hmeas_union).trans probReal_univ
    exact (by linarith : 1 - δ ≤ P.real (⋃ f ∈ F, bad f)ᶜ).trans (measureReal_mono hgood_sub)

/-- **Fast-rate PAC regret bound for bounded OLS (`thm:PAC_regression_fast_rate`)**. -/
theorem pac_regression_fast_rate {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {μX : Measure X} [IsProbabilityMeasure μX]
    {κ : Kernel X ℝ} [IsMarkovKernel κ] {N : ℕ} (hN : 0 < N) {XYseq : Fin N → Ω → X × ℝ}
    (hXY_meas : ∀ i, Measurable (XYseq i)) (hindep : iIndepFun XYseq P)
    (hlaw : ∀ i, P.map (XYseq i) = μX ⊗ₘ κ) {a b : ℝ} (hab : a ≤ b)
    (hY_Icc : ∀ x, ∀ᵐ y ∂(κ x), y ∈ Set.Icc a b) {fStar : X → ℝ}
    (hfStar_mean : ∀ x, ∫ y, y ∂(κ x) = fStar x) (hfStar_Icc : ∀ x, fStar x ∈ Set.Icc a b)
    (hfStar_meas : Measurable fStar) {F : Finset (X → ℝ)} (hF_mem : fStar ∈ F)
    (hF_meas : ∀ f ∈ F, Measurable f) (hF_Icc : ∀ f ∈ F, ∀ x, f x ∈ Set.Icc a b)
    {fHat : Ω → X → ℝ} (hfHat_mem : ∀ ω, fHat ω ∈ F) (herm : ∀ ω, ∀ f ∈ F,
      ((N : ℝ)⁻¹ * ∑ i : Fin N, (fHat ω (XYseq i ω).1 - (XYseq i ω).2) ^ 2) ≤
        ((N : ℝ)⁻¹ * ∑ i : Fin N, (f (XYseq i ω).1 - (XYseq i ω).2) ^ 2)) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | ∫ p : X × ℝ, (fHat ω p.1 - p.2) ^ 2 ∂(μX ⊗ₘ κ) ≤
      ∫ p : X × ℝ, (fStar p.1 - p.2) ^ 2 ∂(μX ⊗ₘ κ) +
        cRegOLS a b * Real.log ((F.card : ℝ) / δ) / (N : ℝ)} :=
  (pac_regression_excess_risk hN hXY_meas hindep hlaw hab hY_Icc hfStar_mean hfStar_Icc
    hfStar_meas hF_mem hF_meas hF_Icc hfHat_mem herm hδ).trans (measureReal_mono fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [ols_expected_loss_decomp hY_Icc (hF_meas (fHat ω) (hfHat_mem ω))
        (hF_Icc (fHat ω) (hfHat_mem ω)) hfStar_meas hfStar_Icc hfStar_mean]; linarith)

/-- **Fast-rate PAC bound for deterministic noiseless OLS (`thm:PAC_regression_fast_rate`, 2)**. -/
theorem pac_regression_fast_rate_deterministic {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {μX : Measure X}
    [IsProbabilityMeasure μX] {N : ℕ} (hN : 0 < N) {XYseq : Fin N → Ω → X × ℝ}
    (hXY_meas : ∀ i, Measurable (XYseq i)) (hindep : iIndepFun XYseq P)
    (hlawX : ∀ i, P.map (fun ω ↦ (XYseq i ω).1) = μX) {a b : ℝ} (hab : a ≤ b) {fStar : X → ℝ}
    (hfStar_meas : Measurable fStar) (hfStar_Icc : ∀ x, fStar x ∈ Set.Icc a b)
    (hdet : ∀ i, ∀ᵐ ω ∂P, (XYseq i ω).2 = fStar (XYseq i ω).1) {F : Finset (X → ℝ)}
    (hF_mem : fStar ∈ F) (hF_meas : ∀ f ∈ F, Measurable f)
    (hF_Icc : ∀ f ∈ F, ∀ x, f x ∈ Set.Icc a b) {fHat : Ω → X → ℝ} (hfHat_mem : ∀ ω, fHat ω ∈ F)
    (herm : ∀ ω, ∀ f ∈ F, ((N : ℝ)⁻¹ * ∑ i : Fin N, (fHat ω (XYseq i ω).1 - (XYseq i ω).2) ^ 2) ≤
      ((N : ℝ)⁻¹ * ∑ i : Fin N, (f (XYseq i ω).1 - (XYseq i ω).2) ^ 2)) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | ∫ x, (fHat ω x - fStar x) ^ 2 ∂μX ≤
      cRegOLS a b * Real.log ((F.card : ℝ) / δ) / (N : ℝ)} := by
  have hlaw : ∀ i, P.map (XYseq i) = μX ⊗ₘ Kernel.deterministic fStar hfStar_meas := fun i ↦
    calc P.map (XYseq i)
        = P.map ((fun a ↦ (a, fStar a)) ∘ (fun ω ↦ (XYseq i ω).1)) :=
          Measure.map_congr ((hdet i).mono fun _ hω ↦ Prod.ext rfl hω)
      _ = Measure.map (fun a ↦ (a, fStar a)) (P.map (fun ω ↦ (XYseq i ω).1)) :=
          (Measure.map_map (measurable_id.prodMk hfStar_meas)
            (measurable_fst.comp (hXY_meas i))).symm
      _ = μX ⊗ₘ Kernel.deterministic fStar hfStar_meas := by
          rw [hlawX i, Measure.compProd_deterministic hfStar_meas]
  refine pac_regression_excess_risk hN hXY_meas hindep hlaw hab (fun x ↦ ?_) (fun x ↦ ?_)
    hfStar_Icc hfStar_meas hF_mem hF_meas hF_Icc hfHat_mem herm hδ
  · rw [Kernel.deterministic_apply hfStar_meas x]
    exact (ae_dirac_iff measurableSet_Icc).mpr (hfStar_Icc x)
  · rw [Kernel.deterministic_apply hfStar_meas x, integral_dirac]

/-! ### Conditional MLE PAC Bounds -/

/-- **Sequential conditional-density `L¹` MLE PAC bound (`thm:PAC_MLE`, martingale form)**. -/
theorem pac_mle_seq {Ω X Y : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {ν : Measure Y} [SigmaFinite ν] {N : ℕ} {Xseq : ℕ → Ω → X} {Yseq : ℕ → Ω → Y}
    {D : ℕ → Ω → Measure X} {F : Finset (X → Y → ℝ)} {fStar : X → Y → ℝ} {fHat : Ω → X → Y → ℝ}
    {δ : ℝ} (hδ : 0 < δ) (hXY_meas : ∀ i < N, Measurable[ℱ (i + 1)] (fun ω ↦ (Xseq i ω, Yseq i ω)))
    (hD_prob : ∀ i < N, ∀ ω, IsProbabilityMeasure (D i ω))
    (hD_meas : ∀ i < N, ∀ s : Set X, MeasurableSet s → Measurable[ℱ i] (fun ω ↦ D i ω s))
    (hF_meas : ∀ f ∈ F, Measurable (uncurry f)) (hF_nn : ∀ f ∈ F, ∀ x y, 0 ≤ f x y)
    (hF_one : ∀ f ∈ F, ∀ x, ∫ y, f x y ∂ν = 1) (hfStar_mem : fStar ∈ F)
    (hcond : ∀ i < N, ∀ h : X × Y → ℝ, Measurable h → (∀ z, 0 ≤ h z) → (∃ B, ∀ z, h z ≤ B) →
      P[fun ω ↦ h (Xseq i ω, Yseq i ω) | ℱ i] =ᵐ[P]
        fun ω ↦ ∫ x, (∫ y, h (x, y) * fStar x y ∂ν) ∂(D i ω)) (hfHat_mem : ∀ ω, fHat ω ∈ F)
    (hmle : ∀ ω, ∀ f ∈ F, ∏ i ∈ Finset.range N, f (Xseq i ω) (Yseq i ω) ≤
      ∏ i ∈ Finset.range N, fHat ω (Xseq i ω) (Yseq i ω)) :
    1 - δ ≤ P.real {ω | ∑ i ∈ Finset.range N, ∫ x, condDensityL1Dist ν (fHat ω) fStar x ^ 2 ∂(D i ω)
      ≤ 8 * Real.log ((F.card : ℝ) / δ)} :=
  seq_condL1Sq_le_eight_mul_log_div_of_mle hδ hXY_meas hD_prob hD_meas hF_meas hF_nn hF_one
    hfStar_mem hcond hfHat_mem hmle

/-- **Sequential conditional-density `L¹` MLE PAC bound (additive log-likelihood form)**. -/
theorem pac_mle_seq_log {Ω X Y : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {ν : Measure Y} [SigmaFinite ν] {N : ℕ} {Xseq : ℕ → Ω → X} {Yseq : ℕ → Ω → Y}
    {D : ℕ → Ω → Measure X} {F : Finset (X → Y → ℝ)} {fStar : X → Y → ℝ} {fHat : Ω → X → Y → ℝ}
    {δ : ℝ} (hδ : 0 < δ) (hXY_meas : ∀ i < N, Measurable[ℱ (i + 1)] (fun ω ↦ (Xseq i ω, Yseq i ω)))
    (hD_prob : ∀ i < N, ∀ ω, IsProbabilityMeasure (D i ω))
    (hD_meas : ∀ i < N, ∀ s : Set X, MeasurableSet s → Measurable[ℱ i] (fun ω ↦ D i ω s))
    (hF_meas : ∀ f ∈ F, Measurable (uncurry f)) (hF_nn : ∀ f ∈ F, ∀ x y, 0 ≤ f x y)
    (hF_one : ∀ f ∈ F, ∀ x, ∫ y, f x y ∂ν = 1) (hfStar_meas : Measurable (uncurry fStar))
    (hfStar_nn : ∀ x y, 0 ≤ fStar x y) (hfStar_one : ∀ x, ∫ y, fStar x y ∂ν = 1)
    (hcond : ∀ i < N, ∀ h : X × Y → ℝ, Measurable h → (∀ z, 0 ≤ h z) → (∃ B, ∀ z, h z ≤ B) →
      P[fun ω ↦ h (Xseq i ω, Yseq i ω) | ℱ i] =ᵐ[P]
        fun ω ↦ ∫ x, (∫ y, h (x, y) * fStar x y ∂ν) ∂(D i ω)) (hfHat_mem : ∀ ω, fHat ω ∈ F)
    (hfHat_pos : ∀ᵐ ω ∂P, ∀ i < N, 0 < fHat ω (Xseq i ω) (Yseq i ω))
    (hlog_mle : ∀ᵐ ω ∂P, ∑ i ∈ Finset.range N, Real.log (fStar (Xseq i ω) (Yseq i ω)) ≤
      ∑ i ∈ Finset.range N, Real.log (fHat ω (Xseq i ω) (Yseq i ω))) :
    1 - δ ≤ P.real {ω | ∑ i ∈ Finset.range N, ∫ x, condDensityL1Dist ν (fHat ω) fStar x ^ 2 ∂(D i ω)
      ≤ 8 * Real.log ((F.card : ℝ) / δ)} :=
  seq_condL1Sq_le_eight_mul_log_div_of_log_likelihood_le hδ hXY_meas hD_prob hD_meas hF_meas hF_nn
    hF_one hfStar_meas hfStar_nn hfStar_one hcond hfHat_mem hfHat_pos hlog_mle

/-- **I.I.D. conditional-density `L¹` MLE PAC bound (`thm:PAC_MLE`, i.i.d. form)**. -/
theorem pac_mle_iid {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {μX : Measure X} [IsProbabilityMeasure μX]
    {ν : Measure Y} [SigmaFinite ν] {N : ℕ} (hN : 0 < N) {Xseq : ℕ → Ω → X} {Yseq : ℕ → Ω → Y}
    {F : Finset (X → Y → ℝ)} {fStar : X → Y → ℝ} {fHat : Ω → X → Y → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hXY_meas : ∀ i < N, Measurable (fun ω ↦ (Xseq i ω, Yseq i ω)))
    (hindep : iIndepFun (fun (i : Fin N) ω ↦ (Xseq i ω, Yseq i ω)) P)
    (hF_meas : ∀ f ∈ F, Measurable (uncurry f)) (hF_nn : ∀ f ∈ F, ∀ x y, 0 ≤ f x y)
    (hF_one : ∀ f ∈ F, ∀ x, ∫ y, f x y ∂ν = 1) (hfStar_mem : fStar ∈ F)
    (hlaw : ∀ i < N, ∀ h : X × Y → ℝ, Measurable h → (∀ z, 0 ≤ h z) → (∃ B, ∀ z, h z ≤ B) →
      ∫ ω, h (Xseq i ω, Yseq i ω) ∂P = ∫ x, (∫ y, h (x, y) * fStar x y ∂ν) ∂μX)
    (hfHat_mem : ∀ ω, fHat ω ∈ F) (hmle : ∀ ω, ∀ f ∈ F, ∏ i ∈ Finset.range N,
      f (Xseq i ω) (Yseq i ω) ≤ ∏ i ∈ Finset.range N, fHat ω (Xseq i ω) (Yseq i ω)) :
    1 - δ ≤ P.real {ω | ∫ x, condDensityL1Dist ν (fHat ω) fStar x ^ 2 ∂μX ≤
      8 * Real.log ((F.card : ℝ) / δ) / (N : ℝ)} :=
  iid_condL1Sq_le_eight_mul_log_div_of_mle hN hδ hXY_meas hindep hF_meas hF_nn hF_one hfStar_mem
    hlaw hfHat_mem hmle

/-- **I.I.D. conditional-density `L¹` MLE PAC bound (additive log-likelihood form)**. -/
theorem pac_mle_iid_log {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {μX : Measure X} [IsProbabilityMeasure μX]
    {ν : Measure Y} [SigmaFinite ν] {N : ℕ} (hN : 0 < N) {Xseq : ℕ → Ω → X} {Yseq : ℕ → Ω → Y}
    {F : Finset (X → Y → ℝ)} {fStar : X → Y → ℝ} {fHat : Ω → X → Y → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hXY_meas : ∀ i < N, Measurable (fun ω ↦ (Xseq i ω, Yseq i ω)))
    (hindep : iIndepFun (fun (i : Fin N) ω ↦ (Xseq i ω, Yseq i ω)) P)
    (hF_meas : ∀ f ∈ F, Measurable (uncurry f)) (hF_nn : ∀ f ∈ F, ∀ x y, 0 ≤ f x y)
    (hF_one : ∀ f ∈ F, ∀ x, ∫ y, f x y ∂ν = 1) (hfStar_meas : Measurable (uncurry fStar))
    (hfStar_nn : ∀ x y, 0 ≤ fStar x y) (hfStar_one : ∀ x, ∫ y, fStar x y ∂ν = 1)
    (hlaw : ∀ i < N, ∀ h : X × Y → ℝ, Measurable h → (∀ z, 0 ≤ h z) → (∃ B, ∀ z, h z ≤ B) →
      ∫ ω, h (Xseq i ω, Yseq i ω) ∂P = ∫ x, (∫ y, h (x, y) * fStar x y ∂ν) ∂μX)
    (hfHat_mem : ∀ ω, fHat ω ∈ F) (hfHat_pos : ∀ᵐ ω ∂P, ∀ i < N, 0 < fHat ω (Xseq i ω) (Yseq i ω))
    (hlog_mle : ∀ᵐ ω ∂P, ∑ i ∈ Finset.range N, Real.log (fStar (Xseq i ω) (Yseq i ω)) ≤
      ∑ i ∈ Finset.range N, Real.log (fHat ω (Xseq i ω) (Yseq i ω))) :
    1 - δ ≤ P.real {ω | ∫ x, condDensityL1Dist ν (fHat ω) fStar x ^ 2 ∂μX ≤
      8 * Real.log ((F.card : ℝ) / δ) / (N : ℝ)} :=
  iid_condL1Sq_le_eight_mul_log_div_of_log_likelihood_le hN hδ hXY_meas hindep hF_meas hF_nn
    hF_one hfStar_meas hfStar_nn hfStar_one hlaw hfHat_mem hfHat_pos hlog_mle

end Papers.arxiv_2410_17538
