module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tyurin, Kaja Gruntkowska, Peter
   Richtárik, "Freya PAGE: First Optimal Time Complexity for Large-Scale Nonconvex Finite-Sum
   Optimization with Heterogeneous Asynchronous Computations", arXiv:2405.15545,
   https://arxiv.org/abs/2405.15545. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_15545/README.md.
-/

public import Papers.arxiv_2405_15545.FreyaPAGEExec

/-!
# End-to-End Wall-Clock Time Complexity of Freya PAGE

End-to-end coupled optimization and wall-clock time-complexity theorems for `Freya PAGE`
(Theorems 4, 5, 6, 7, 12, 13, 16, and Section 2.3 dynamic worker speed bounds) proved directly on
the coupled stochastic execution traces `freyaPAGEDetDiffPMF` and `freyaPAGEAnyExecPMF` under
standard Lean axioms.

## Main declarations

* **Core `Freya PAGE` time complexity**:
  `Papers.arxiv_2405_15545.freyaPAGE_fixedLoop_time_complexity`,
  `Papers.arxiv_2405_15545.freyaPAGE_time_complexity`.
* **Optimal parameters & large-scale regimes**:
  `Papers.arxiv_2405_15545.largeScaleBatch`,
  `Papers.arxiv_2405_15545.largeScaleProb`,
  `Papers.arxiv_2405_15545.freyaPAGE_opt_params_time_complexity`,
  `Papers.arxiv_2405_15545.freyaPAGE_opt_params_global_time_complexity`,
  `Papers.arxiv_2405_15545.freyaPAGE_largeScale_time_complexity`,
  `Papers.arxiv_2405_15545.freyaPAGE_largeScale_time_complexity_ennreal`,
  `Papers.arxiv_2405_15545.freyaPAGE_largeScale_ratio_time_complexity`.
* **Nice sampling, importance sampling & dynamic worker bounds**:
  `Papers.arxiv_2405_15545.nicePageIterCount`,
  `Papers.arxiv_2405_15545.freyaPAGENiceAdaptiveIter`,
  `Papers.arxiv_2405_15545.freyaPAGE_nice_time_complexity`,
  `Papers.arxiv_2405_15545.freyaPAGE_importance_time_complexity`,
  `Papers.arxiv_2405_15545.freyaPAGE_dynamic_time_complexity`,
  `Papers.arxiv_2405_15545.freyaPAGE_dynamic_largeScale_time_complexity`.

## Source correspondence

From `neurips_2024.tex` (`arXiv:2405.15545v1`):
* Theorem 4: `freyaPAGE_fixedLoop_time_complexity`,
  `freyaPAGE_time_complexity`.
* Theorem 5 & Theorem 12:
  `freyaPAGE_opt_params_time_complexity`, `freyaPAGE_opt_params_global_time_complexity`.
* Theorem 6 & Corollary 1 (`\label{cor:nice_upper_bound}`, `\eqref{eq:time_comp}`):
  `freyaPAGE_largeScale_time_complexity`, `freyaPAGE_largeScale_time_complexity_ennreal`.
* Theorem 7 & Corollary 2:
  `freyaPAGE_largeScale_ratio_time_complexity`.
* Theorem 13 (`\label{thm:page_time_compl_nice}`, `\eqref{eq:compl_p_S_nice}`):
  `nicePageIterCount`, `freyaPAGENiceAdaptiveIter`, `freyaPAGE_nice_time_complexity`.
* Section `\label{sec:importance}` (`L1313`): `freyaPAGE_importance_time_complexity`.
* Theorem 16 & Section 2.3 (`\label{thm:page_time_compl_var}`, `\eqref{eq:compl_p_S_var}`,
  `\eqref{eq:QpDKSb}`): `freyaPAGE_dynamic_time_complexity`,
  `freyaPAGE_dynamic_largeScale_time_complexity`.

## Formalization Notes

* Section H.2, Assumption 5: indexes
  component smoothness over `[n]` instead of `[m]`; `freyaPAGE_importance_time_complexity` indexes
  over `Fin m` (`[m]`). See `README.md#formalization-notes`.
* Theorem 5: states $S^* \in \arg\min_{S \in \mathbb{N}} F(S)$ without
  requiring $L_- > 0$; when $L_- = 0 < L_\pm$, $F(S)$ is strictly decreasing over $\mathbb{N}$
  and attains its minimum on $\{1, \dots, m\}$ at $S^* = m$ rather than over all $\mathbb{N}$
  (`freyaPAGE_opt_params_time_complexity` vs. `freyaPAGE_opt_params_global_time_complexity`). See
  `README.md#formalization-notes`.
-/

public section

open Finset TauCeti
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_15545

section TimeComplexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma freyaPAGEExpectedTimeENN_le_pageTimeBoundENNReal_of_le_two_mul
    {n m S K : ℕ} (hn : 0 < n) (hm : 0 < m) (hlarge : IsLargeDataset m n)
    {L_minus L_pm p delta0 eps : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {w : (Fin S → Fin m) → ℝ} (hw_nn : ∀ σ, 0 ≤ w σ) (hw_sum : ∑ σ, w σ = 1)
    {τ : Fin n → ℝ≥0∞} {d_init : AsyncSchedule n} {d_grad d_diff : ℕ → AsyncSchedule n}
    (hd_init : ∀ i q, d_init i q ≤ τ i) (hd_grad : ∀ k i q, d_grad k i q ≤ τ i)
    (hd_diff : ∀ k i q, d_diff k i q ≤ 2 * τ i)
    (hK_le : (K : ℝ) ≤ 2 * pageIterCount delta0 eps L_minus L_pm p S) :
    freyaPAGEExpectedTimeENN K hn hm hp0.le hp1 hw_nn hw_sum d_init d_grad d_diff ≤
      pageTimeBoundENNReal hn (m : ℝ≥0∞) (S : ℝ≥0∞) p delta0 L_minus L_pm eps τ := by
  rw [freyaPAGEExpectedTimeENN_eq, pageTimeBoundENNReal_def, ENNReal.toReal_natCast]
  have hinit := computeGradient_expectedTimeENN_le_of_isLargeDataset hn hlarge hd_init
  have hstep : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      ENNReal.ofReal p * computeBatchAnyExpectedTimeENN hn (d_grad k.1) m +
        ENNReal.ofReal (1 - p) * batchFinishTime (d_diff k.1) S ≤
      12 * (ENNReal.ofReal p * equilTime hn (m : ℝ≥0∞) τ +
        ENNReal.ofReal (1 - p) * equilTime hn (S : ℝ≥0∞) τ) := fun k _ ↦ by
    have hg := mul_le_mul_of_nonneg_left (a := ENNReal.ofReal p)
      (computeGradient_expectedTimeENN_le_of_isLargeDataset hn hlarge (hd_grad k.1)) zero_le
    have hd := mul_le_mul_of_nonneg_left (a := ENNReal.ofReal (1 - p))
      ((computeBatchDiff_finishTime_le hn S (hd_diff k.1)).trans
        (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ≥0∞) ≤ 12) zero_le)) zero_le
    exact (add_le_add hg hd).trans_eq (by ring)
  have hsum : (∑ k : Fin K, (ENNReal.ofReal p * computeBatchAnyExpectedTimeENN hn (d_grad k.1) m +
        ENNReal.ofReal (1 - p) * batchFinishTime (d_diff k.1) S)) ≤
      (12 * (K : ℝ≥0∞)) * (ENNReal.ofReal p * equilTime hn (m : ℝ≥0∞) τ +
        ENNReal.ofReal (1 - p) * equilTime hn (S : ℝ≥0∞) τ) :=
    (Finset.sum_le_sum hstep).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  have h12K : 12 * (K : ℝ≥0∞) ≤ ENNReal.ofReal ((48 * delta0 / eps) *
      (L_minus + L_pm * Real.sqrt ((1 - p) / (p * (S : ℝ))))) := by
    rw [show 12 * (K : ℝ≥0∞) = ENNReal.ofReal (12 * (K : ℝ)) by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hK_le
      (by norm_num : (0 : ℝ) ≤ 12)).trans_eq (by rw [pageIterCount_def]; ring))
  exact add_le_add hinit (hsum.trans (mul_le_mul_of_nonneg_right h12K zero_le))

private lemma freyaPAGEExpectedTime_le_pageTimeBound_of_le_two_mul
    {n m S K : ℕ} (hn : 0 < n) (hm : 0 < m) (hlarge : IsLargeDataset m n)
    {L_minus L_pm p delta0 eps : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hd0 : 0 ≤ delta0)
    (hLm : 0 ≤ L_minus) (hLpm : 0 ≤ L_pm) (heps : 0 < eps)
    {w : (Fin S → Fin m) → ℝ} (hw_nn : ∀ σ, 0 ≤ w σ) (hw_sum : ∑ σ, w σ = 1)
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i)
    {d_init : AsyncSchedule n} {d_grad d_diff : ℕ → AsyncSchedule n}
    (hd_init : ∀ i q, d_init i q ≤ ENNReal.ofReal (τ i))
    (hd_grad : ∀ k i q, d_grad k i q ≤ ENNReal.ofReal (τ i))
    (hd_diff : ∀ k i q, d_diff k i q ≤ ENNReal.ofReal (2 * τ i))
    (hK_le : (K : ℝ) ≤ 2 * pageIterCount delta0 eps L_minus L_pm p S) :
    freyaPAGEExpectedTime K hn hm hp0.le hp1 hw_nn hw_sum d_init d_grad d_diff ≤
      pageTimeBound hn (m : ℝ) (S : ℝ) p delta0 L_minus L_pm eps τ := by
  have hd_diff' : ∀ k i q, d_diff k i q ≤ 2 * ENNReal.ofReal (τ i) := fun k i q ↦
    (hd_diff k i q).trans_eq (by rw [ENNReal.ofReal_mul (by norm_num),
      ← show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num])
  have henn := freyaPAGEExpectedTimeENN_le_pageTimeBoundENNReal_of_le_two_mul hn hm hlarge
    hp0 hp1 hw_nn hw_sum hd_init hd_grad hd_diff' hK_le
  rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_natCast S,
    pageTimeBoundENNReal_ofReal hn (Nat.cast_nonneg m) (Nat.cast_nonneg S) hp0 hp1 hd0 hLm hLpm
      heps hτ] at henn
  have hne : freyaPAGEExpectedTimeENN K hn hm hp0.le hp1 hw_nn hw_sum d_init d_grad d_diff ≠
      ⊤ := (lt_of_le_of_lt henn ENNReal.ofReal_lt_top).ne
  rw [← toReal_freyaPAGEExpectedTimeENN_eq K hn hm hp0.le hp1 hw_nn hw_sum d_init d_grad d_diff hne]
  have htb_nn : 0 ≤ pageTimeBound hn (m : ℝ) (S : ℝ) p delta0 L_minus L_pm eps τ := by
    rw [pageTimeBound_def]
    have htm := equilTimeReal_nonneg hn (Nat.cast_nonneg m) hτ
    have htS := equilTimeReal_nonneg hn (Nat.cast_nonneg S) hτ
    have hp_sub : 0 ≤ 1 - p := sub_nonneg.2 hp1
    positivity
  exact ((ENNReal.toReal_le_toReal hne ENNReal.ofReal_ne_top).2 henn).trans_eq
    (ENNReal.toReal_ofReal htb_nn)

/-- Theorem 4 (`\label{thm:page_time_compl}`, fixed loop `K = ⌈K_PAGE⌉` when `1 ≤ K_PAGE`):
end-to-end coupled expected stationarity and wall-clock time complexity of `Freya PAGE`. -/
theorem freyaPAGE_fixedLoop_time_complexity {n m S : ℕ} (hn : 0 < n) (hm : 0 < m) (hS : 0 < S)
    (hlarge : IsLargeDataset m n) {f : Fin m → E → ℝ} {L_minus f_star L_pm p delta0 eps : ℝ}
    {x0 : E} (hsmooth : IsSmoothLowerBounded f L_minus f_star)
    (hvar : IsHessianVarianceBounded f L_pm) (hp0 : 0 < p) (hp1 : p ≤ 1) (heps : 0 < eps)
    (hdelta0 : finiteSumObj f x0 - f_star ≤ delta0)
    (hK1 : 1 ≤ pageIterCount delta0 eps L_minus L_pm p S)
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i)
    {d_init : AsyncSchedule n} {d_grad d_diff : ℕ → AsyncSchedule n}
    (hd_init : ∀ i q, d_init i q ≤ ENNReal.ofReal (τ i))
    (hd_grad : ∀ k i q, d_grad k i q ≤ ENNReal.ofReal (τ i))
    (hd_diff : ∀ k i q, d_diff k i q ≤ ENNReal.ofReal (2 * τ i)) :
    let K := Nat.ceil (pageIterCount delta0 eps L_minus L_pm p S)
    let γ := pageStepsize L_minus L_pm p S
    let diffEst := fun x' x σ ↦ computeBatchDiffOut f S x' x σ
    freyaPAGEDetDiffGradSq K hn hm f diffEst hp0.le hp1
        (unifBatchWeight_nonneg m S) (sum_unifBatchWeight_eq_one hm) d_init d_grad γ x0 ≤ eps ∧
      freyaPAGEExpectedTime K hn hm hp0.le hp1
        (unifBatchWeight_nonneg m S) (sum_unifBatchWeight_eq_one hm) d_init d_grad d_diff ≤
        pageTimeBound hn (m : ℝ) (S : ℝ) p delta0 L_minus L_pm eps τ := by
  intro K γ diffEst
  obtain ⟨hlip, _⟩ := isSmoothLowerBounded_iff.1 hsmooth
  obtain ⟨hLpm, _, _⟩ := isHessianVarianceBounded_iff.1 hvar
  have hd0 := (hsmooth.sub_nonneg x0).trans hdelta0
  have hK_pos : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (zero_lt_one.trans_le hK1)).ne'
  have hK_le : (K : ℝ) ≤ 2 * pageIterCount delta0 eps L_minus L_pm p S := by
    have hlt := Nat.ceil_lt_add_one (zero_le_one.trans hK1)
    linarith
  refine ⟨?_, freyaPAGEExpectedTime_le_pageTimeBound_of_le_two_mul hn hm hlarge hp0 hp1 hd0
    hlip.nonneg hLpm heps (unifBatchWeight_nonneg m S) (sum_unifBatchWeight_eq_one hm) hτ
    hd_init hd_grad hd_diff hK_le⟩
  rw [freyaPAGEDetDiffGradSq_eq]
  obtain ⟨K', hK'⟩ := Nat.exists_eq_add_of_le' hK_pos
  have hK_ge : pageIterCount delta0 eps L_minus L_pm p S ≤ ((K' + 1 : ℕ) : ℝ) :=
    hK' ▸ Nat.le_ceil _
  have hrate := freyaPAGE_iter_complexity hm hS hsmooth hvar hp0 hp1 heps hdelta0 (by omega) hK_ge
  rw [hK', pageExpectedGradSq_succ]
  exact hrate

/-- Theorem 4 (`\label{thm:page_time_compl}`, adaptive loop `K = freyaPAGEAdaptiveIter ...`):
end-to-end coupled expected stationarity and wall-clock time complexity of `Freya PAGE`. -/
theorem freyaPAGE_time_complexity {n m S : ℕ} (hn : 0 < n) (hm : 0 < m) (hS : 0 < S)
    (hlarge : IsLargeDataset m n) {f : Fin m → E → ℝ} {L_minus f_star L_pm p delta0 eps : ℝ}
    {x0 : E} (hsmooth : IsSmoothLowerBounded f L_minus f_star)
    (hvar : IsHessianVarianceBounded f L_pm) (hp0 : 0 < p) (hp1 : p ≤ 1) (heps : 0 < eps)
    (hdelta0 : finiteSumObj f x0 - f_star ≤ delta0)
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i)
    {d_init : AsyncSchedule n} {d_grad d_diff : ℕ → AsyncSchedule n}
    (hd_init : ∀ i q, d_init i q ≤ ENNReal.ofReal (τ i))
    (hd_grad : ∀ k i q, d_grad k i q ≤ ENNReal.ofReal (τ i))
    (hd_diff : ∀ k i q, d_diff k i q ≤ ENNReal.ofReal (2 * τ i)) :
    let K := freyaPAGEAdaptiveIter delta0 eps L_minus L_pm p S
    let γ := pageStepsize L_minus L_pm p S
    let diffEst := fun x' x σ ↦ computeBatchDiffOut f S x' x σ
    freyaPAGEDetDiffGradSq K hn hm f diffEst hp0.le hp1
        (unifBatchWeight_nonneg m S) (sum_unifBatchWeight_eq_one hm) d_init d_grad γ x0 ≤ eps ∧
      freyaPAGEExpectedTime K hn hm hp0.le hp1
        (unifBatchWeight_nonneg m S) (sum_unifBatchWeight_eq_one hm) d_init d_grad d_diff ≤
        pageTimeBound hn (m : ℝ) (S : ℝ) p delta0 L_minus L_pm eps τ := by
  intro K γ diffEst
  obtain ⟨hlip, _⟩ := isSmoothLowerBounded_iff.1 hsmooth
  obtain ⟨hLpm, _, _⟩ := isHessianVarianceBounded_iff.1 hvar
  have hd0 := (hsmooth.sub_nonneg x0).trans hdelta0
  refine ⟨?_, freyaPAGEExpectedTime_le_pageTimeBound_of_le_two_mul hn hm hlarge hp0 hp1 hd0
    hlip.nonneg hLpm heps (unifBatchWeight_nonneg m S) (sum_unifBatchWeight_eq_one hm) hτ
    hd_init hd_grad hd_diff
    (adaptive_le_two_mul (pageIterCount_nonneg hd0 hlip.nonneg hLpm heps))⟩
  rw [freyaPAGEDetDiffGradSq_eq]
  exact freyaPAGE_adaptive_grad_sq_le hm hS hsmooth hvar hp0 hp1 heps hdelta0

/-- Theorem 5 / Theorem 12 (`\label{thm:opt_S_main}`, `\label{thm:opt_S}` over `S ∈ [1, m]`):
optimal minibatch size and sampling probability for `Freya PAGE` for all `L_- ≥ 0` (including
`L_- = 0`), achieving `≤ 96 * pageBestBound`. -/
theorem freyaPAGE_opt_params_time_complexity {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hlarge : IsLargeDataset m n) {f : Fin m → E → ℝ} {L_minus f_star L_pm delta0 eps : ℝ}
    {x0 : E} (hsmooth : IsSmoothLowerBounded f L_minus f_star)
    (hvar : IsHessianVarianceBounded f L_pm) (heps : 0 < eps)
    (hdelta0 : finiteSumObj f x0 - f_star ≤ delta0)
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i)
    {d_init : AsyncSchedule n} {d_grad d_diff : ℕ → AsyncSchedule n}
    (hd_init : ∀ i q, d_init i q ≤ ENNReal.ofReal (τ i))
    (hd_grad : ∀ k i q, d_grad k i q ≤ ENNReal.ofReal (τ i))
    (hd_diff : ∀ k i q, d_diff k i q ≤ ENNReal.ofReal (2 * τ i)) :
    (∀ S' : ℕ, 1 ≤ S' → ∀ p' : ℝ, 0 < p' → p' ≤ 1 →
      6 * pageBestBound hn hm delta0 L_minus L_pm eps τ ≤
        pageTimeBound hn (m : ℝ) (S' : ℝ) p' delta0 L_minus L_pm eps τ) ∧
    ∃ S_star : ℕ, ∃ hS_mem : S_star ∈ Finset.Icc 1 m,
      let p_star := optimalProb hn (m : ℝ) (S_star : ℝ) L_minus L_pm τ
      let K := freyaPAGEAdaptiveIter delta0 eps L_minus L_pm p_star S_star
      let γ := pageStepsize L_minus L_pm p_star S_star
      let diffEst := fun x' x σ ↦ computeBatchDiffOut f S_star x' x σ
      have hp0 := optimalProb_pos hn (Nat.cast_pos.2 hm)
        (Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.1 hS_mem).1))
        L_minus L_pm hτ
      have hp1 := optimalProb_le_one hn (Nat.cast_pos.2 hm)
        (Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.1 hS_mem).1))
        (isSmoothLowerBounded_iff.1 hsmooth).1.nonneg (isHessianVarianceBounded_iff.1 hvar).1 hτ
      freyaPAGEDetDiffGradSq K hn hm f diffEst hp0.le hp1
          (unifBatchWeight_nonneg m S_star) (sum_unifBatchWeight_eq_one hm) d_init d_grad γ x0 ≤
          eps ∧
        freyaPAGEExpectedTime K hn hm hp0.le hp1
          (unifBatchWeight_nonneg m S_star) (sum_unifBatchWeight_eq_one hm) d_init d_grad d_diff ≤
          96 * pageBestBound hn hm delta0 L_minus L_pm eps τ := by
  obtain ⟨hlip, _⟩ := isSmoothLowerBounded_iff.1 hsmooth
  obtain ⟨hLpm, _, _⟩ := isHessianVarianceBounded_iff.1 hvar
  have hd0 := (hsmooth.sub_nonneg x0).trans hdelta0
  refine ⟨fun S' hS' p' hp0' hp1' ↦ ?_, ?_⟩
  · linarith [half_mul_pageBestBound_le_pageNormTimeBound hn hm hS' hp0' hp1' hd0 hlip.nonneg
        hLpm heps hτ,
      twelve_mul_pageNormTimeBound_le_pageTimeBound hn (Nat.cast_nonneg m) (Nat.cast_nonneg S')
        hp0'.le hp1' hd0 hlip.nonneg hLpm heps hτ]
  · obtain ⟨S_star, hS_mem, hnorm_le⟩ :=
      exists_opt_S_in_Icc hn hm hd0 hlip.nonneg hLpm heps hτ
    have hS_pos : 0 < S_star := Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.1 hS_mem).1
    obtain ⟨hgrad, htime⟩ := freyaPAGE_time_complexity hn hm hS_pos hlarge hsmooth hvar
      (optimalProb_pos hn (Nat.cast_pos.2 hm) (Nat.cast_pos.2 hS_pos) L_minus L_pm hτ)
      (optimalProb_le_one hn (Nat.cast_pos.2 hm) (Nat.cast_pos.2 hS_pos) hlip.nonneg hLpm hτ)
      heps hdelta0 hτ hd_init hd_grad hd_diff
    refine ⟨S_star, hS_mem, hgrad, htime.trans ?_⟩
    linarith [pageTimeBound_le_fortyEight_mul_pageNormTimeBound hn (Nat.cast_nonneg m)
      (S_star : ℝ) (optimalProb hn (m : ℝ) (S_star : ℝ) L_minus L_pm τ)
      delta0 L_minus L_pm eps hτ, hnorm_le]
/-- Theorem 5 (`\label{thm:opt_S_main}` over all `S ≥ 1` when `0 < L_-`): global minimizer
`S_star ≥ 1` of `pageObjectiveF` over `ℕ`, achieving `≤ 96 * pageBestBound`. -/
theorem freyaPAGE_opt_params_global_time_complexity {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hlarge : IsLargeDataset m n) {f : Fin m → E → ℝ} {L_minus f_star L_pm delta0 eps : ℝ}
    {x0 : E} (hsmooth : IsSmoothLowerBounded f L_minus f_star) (hLm : 0 < L_minus)
    (hvar : IsHessianVarianceBounded f L_pm) (heps : 0 < eps)
    (hdelta0 : finiteSumObj f x0 - f_star ≤ delta0)
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i)
    {d_init : AsyncSchedule n} {d_grad d_diff : ℕ → AsyncSchedule n}
    (hd_init : ∀ i q, d_init i q ≤ ENNReal.ofReal (τ i))
    (hd_grad : ∀ k i q, d_grad k i q ≤ ENNReal.ofReal (τ i))
    (hd_diff : ∀ k i q, d_diff k i q ≤ ENNReal.ofReal (2 * τ i)) :
    ∃ S_star : ℕ, ∃ hS1 : 1 ≤ S_star,
      (∀ S : ℕ, 1 ≤ S → pageObjectiveF hn (m : ℝ) (S_star : ℝ) L_minus L_pm τ ≤
        pageObjectiveF hn (m : ℝ) (S : ℝ) L_minus L_pm τ) ∧
      let p_star := optimalProb hn (m : ℝ) (S_star : ℝ) L_minus L_pm τ
      let K := freyaPAGEAdaptiveIter delta0 eps L_minus L_pm p_star S_star
      let γ := pageStepsize L_minus L_pm p_star S_star
      let diffEst := fun x' x σ ↦ computeBatchDiffOut f S_star x' x σ
      have hp0 := optimalProb_pos hn (Nat.cast_pos.2 hm)
        (Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hS1)) L_minus L_pm hτ
      have hp1 := optimalProb_le_one hn (Nat.cast_pos.2 hm)
        (Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hS1))
        hLm.le (isHessianVarianceBounded_iff.1 hvar).1 hτ
      freyaPAGEDetDiffGradSq K hn hm f diffEst hp0.le hp1
          (unifBatchWeight_nonneg m S_star) (sum_unifBatchWeight_eq_one hm) d_init d_grad γ x0 ≤
          eps ∧
        freyaPAGEExpectedTime K hn hm hp0.le hp1
          (unifBatchWeight_nonneg m S_star) (sum_unifBatchWeight_eq_one hm) d_init d_grad d_diff ≤
          96 * pageBestBound hn hm delta0 L_minus L_pm eps τ := by
  obtain ⟨hLpm, _, _⟩ := isHessianVarianceBounded_iff.1 hvar
  have hd0 := (hsmooth.sub_nonneg x0).trans hdelta0
  obtain ⟨S_star, hS1, hglobal, hnorm_le⟩ :=
    exists_argmin_pageObjectiveF hn hm hd0 hLm hLpm heps hτ
  have hS_pos : 0 < S_star := Nat.lt_of_lt_of_le Nat.zero_lt_one hS1
  obtain ⟨hgrad, htime⟩ := freyaPAGE_time_complexity hn hm hS_pos hlarge hsmooth hvar
    (optimalProb_pos hn (Nat.cast_pos.2 hm) (Nat.cast_pos.2 hS_pos) L_minus L_pm hτ)
    (optimalProb_le_one hn (Nat.cast_pos.2 hm) (Nat.cast_pos.2 hS_pos) hLm.le hLpm hτ)
    heps hdelta0 hτ hd_init hd_grad hd_diff
  refine ⟨S_star, hS1, hglobal, hgrad, htime.trans ?_⟩
  linarith [pageTimeBound_le_fortyEight_mul_pageNormTimeBound hn (Nat.cast_nonneg m)
    (S_star : ℝ) (optimalProb hn (m : ℝ) (S_star : ℝ) L_minus L_pm τ)
    delta0 L_minus L_pm eps hτ, hnorm_le]

/-- Canonical large-scale minibatch size `⌈√m⌉` (`Theorem 6`). -/
@[expose] noncomputable def largeScaleBatch (m : ℕ) : ℕ := Nat.ceil (Real.sqrt (m : ℝ))
@[simp] theorem largeScaleBatch_def (m : ℕ) :
    largeScaleBatch m = Nat.ceil (Real.sqrt (m : ℝ)) := by rfl
/-- Canonical large-scale sampling probability `1 / √m` (`Theorem 6`). -/
@[expose] noncomputable def largeScaleProb (m : ℕ) : ℝ := 1 / Real.sqrt (m : ℝ)
@[simp] theorem largeScaleProb_def (m : ℕ) :
    largeScaleProb m = 1 / Real.sqrt (m : ℝ) := by rfl
/-- Positivity of `largeScaleProb m` for `0 < m`. -/
theorem largeScaleProb_pos {m : ℕ} (hm : 0 < m) : 0 < largeScaleProb m :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 hm))
/-- Upper bound `largeScaleProb m ≤ 1` for `0 < m`. -/
theorem largeScaleProb_le_one {m : ℕ} (hm : 0 < m) : largeScaleProb m ≤ 1 :=
  (div_le_one (Real.sqrt_pos.2 (Nat.cast_pos.2 hm))).2 (Real.one_le_sqrt.2 (Nat.one_le_cast.2 hm))

/-- Theorem 6 (`\label{cor:nice_upper_bound}`, `\eqref{eq:time_comp}` in `ℝ`): large-scale choice
`S = ⌈√m⌉`, `p = 1 / √m`. -/
theorem freyaPAGE_largeScale_time_complexity {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hlarge : IsLargeDataset m n) {f : Fin m → E → ℝ} {L_minus f_star L_pm delta0 eps : ℝ}
    {x0 : E} (hsmooth : IsSmoothLowerBounded f L_minus f_star)
    (hvar : IsHessianVarianceBounded f L_pm) (heps : 0 < eps)
    (hdelta0 : finiteSumObj f x0 - f_star ≤ delta0)
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i)
    {d_init : AsyncSchedule n} {d_grad d_diff : ℕ → AsyncSchedule n}
    (hd_init : ∀ i q, d_init i q ≤ ENNReal.ofReal (τ i))
    (hd_grad : ∀ k i q, d_grad k i q ≤ ENNReal.ofReal (τ i))
    (hd_diff : ∀ k i q, d_diff k i q ≤ ENNReal.ofReal (2 * τ i)) :
    let S := largeScaleBatch m; let p := largeScaleProb m
    let γ := pageStepsize L_minus L_pm p S
    let K := freyaPAGEAdaptiveIter delta0 eps L_minus L_pm p S
    freyaPAGEDetDiffGradSq K hn hm f (fun x' x σ ↦ computeBatchDiffOut f S x' x σ)
        (largeScaleProb_pos hm).le (largeScaleProb_le_one hm)
        (unifBatchWeight_nonneg m S) (sum_unifBatchWeight_eq_one hm) d_init d_grad γ x0 ≤ eps ∧
      freyaPAGEExpectedTime K hn hm (largeScaleProb_pos hm).le (largeScaleProb_le_one hm)
        (unifBatchWeight_nonneg m S) (sum_unifBatchWeight_eq_one hm) d_init d_grad d_diff ≤
        12 * equilTimeReal hn (m : ℝ) τ +
          (192 * delta0 * max L_minus L_pm / eps) * equilTimeReal hn (Real.sqrt (m : ℝ)) τ := by
  intro S p γ K
  obtain ⟨hLpm, _, _⟩ := isHessianVarianceBounded_iff.1 hvar
  have hd0 := (hsmooth.sub_nonneg x0).trans hdelta0
  have hS : 0 < S := Nat.ceil_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 hm))
  obtain ⟨hgrad, htime⟩ := freyaPAGE_time_complexity hn hm hS hlarge hsmooth hvar
    (largeScaleProb_pos hm) (largeScaleProb_le_one hm) heps hdelta0 hτ hd_init hd_grad hd_diff
  exact ⟨hgrad, htime.trans (pageTimeBound_largeScale_le hn hm L_minus hd0 hLpm heps hτ)⟩

/-- Theorem 6 (`\label{cor:nice_upper_bound}`, `\eqref{eq:time_comp}` in `ℝ≥0∞`): large-scale
expected completion time in `ℝ≥0∞` covering `τ_i = 0` and `τ_i = ⊤`. -/
theorem freyaPAGE_largeScale_time_complexity_ennreal {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hlarge : IsLargeDataset m n) {f : Fin m → E → ℝ} {L_minus f_star L_pm delta0 eps : ℝ}
    {x0 : E} (hsmooth : IsSmoothLowerBounded f L_minus f_star)
    (hvar : IsHessianVarianceBounded f L_pm) (heps : 0 < eps)
    (hdelta0 : finiteSumObj f x0 - f_star ≤ delta0)
    {τ : Fin n → ℝ≥0∞} {d_init : AsyncSchedule n} {d_grad d_diff : ℕ → AsyncSchedule n}
    (hd_init : ∀ i q, d_init i q ≤ τ i) (hd_grad : ∀ k i q, d_grad k i q ≤ τ i)
    (hd_diff : ∀ k i q, d_diff k i q ≤ 2 * τ i) :
    let S := largeScaleBatch m
    let p := largeScaleProb m
    let K := freyaPAGEAdaptiveIter delta0 eps L_minus L_pm p S
    let γ := pageStepsize L_minus L_pm p S
    freyaPAGEDetDiffGradSq K hn hm f (fun x' x σ ↦ computeBatchDiffOut f S x' x σ)
        (largeScaleProb_pos hm).le (largeScaleProb_le_one hm)
        (unifBatchWeight_nonneg m S) (sum_unifBatchWeight_eq_one hm) d_init d_grad γ x0 ≤ eps ∧
      freyaPAGEExpectedTimeENN K hn hm (largeScaleProb_pos hm).le (largeScaleProb_le_one hm)
        (unifBatchWeight_nonneg m S) (sum_unifBatchWeight_eq_one hm) d_init d_grad d_diff ≤
        largeScaleTimeBound hn m delta0 L_minus L_pm eps τ := by
  intro S p K γ
  obtain ⟨hlip, _⟩ := isSmoothLowerBounded_iff.1 hsmooth
  obtain ⟨hLpm, _, _⟩ := isHessianVarianceBounded_iff.1 hvar
  have hd0 := (hsmooth.sub_nonneg x0).trans hdelta0
  have hS : 0 < S := Nat.ceil_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 hm))
  refine ⟨?_, ?_⟩
  · rw [freyaPAGEDetDiffGradSq_eq]
    exact freyaPAGE_adaptive_grad_sq_le hm hS hsmooth hvar
      (largeScaleProb_pos hm) (largeScaleProb_le_one hm) heps hdelta0
  · exact (freyaPAGEExpectedTimeENN_le_pageTimeBoundENNReal_of_le_two_mul hn hm hlarge
      (largeScaleProb_pos hm) (largeScaleProb_le_one hm) (unifBatchWeight_nonneg m S)
      (sum_unifBatchWeight_eq_one hm) hd_init hd_grad hd_diff
      (adaptive_le_two_mul (pageIterCount_nonneg hd0 hlip.nonneg hLpm heps))).trans
      (pageTimeBoundENNReal_largeScale_le hn hm L_minus hd0 hLpm heps τ)

/-- Theorem 7: ratio-aware large-scale parameter choice
`S = min(max(⌈L_± √m / L_-⌉, 1), m)` and `p = S / m` when `0 < L_-`. -/
theorem freyaPAGE_largeScale_ratio_time_complexity {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hlarge : IsLargeDataset m n) {f : Fin m → E → ℝ} {L_minus f_star L_pm delta0 eps : ℝ}
    {x0 : E} (hsmooth : IsSmoothLowerBounded f L_minus f_star) (hLm : 0 < L_minus)
    (hvar : IsHessianVarianceBounded f L_pm) (heps : 0 < eps)
    (hdelta0 : finiteSumObj f x0 - f_star ≤ delta0)
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i)
    {d_init : AsyncSchedule n} {d_grad d_diff : ℕ → AsyncSchedule n}
    (hd_init : ∀ i q, d_init i q ≤ ENNReal.ofReal (τ i))
    (hd_grad : ∀ k i q, d_grad k i q ≤ ENNReal.ofReal (τ i))
    (hd_diff : ∀ k i q, d_diff k i q ≤ ENNReal.ofReal (2 * τ i)) :
    let S : ℕ := min (max (Nat.ceil (L_pm * Real.sqrt (m : ℝ) / L_minus)) 1) m
    let p : ℝ := (S : ℝ) / (m : ℝ)
    let K := freyaPAGEAdaptiveIter delta0 eps L_minus L_pm p S
    let γ := pageStepsize L_minus L_pm p S
    let diffEst := fun x' x σ ↦ computeBatchDiffOut f S x' x σ
    have hS : 0 < S := lt_min (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ 1)) hm
    have hp0 : 0 < p := div_pos (Nat.cast_pos.2 hS) (Nat.cast_pos.2 hm)
    have hp1 : p ≤ 1 := (div_le_one (Nat.cast_pos.2 hm)).2 (Nat.cast_le.2 (min_le_right _ m))
    freyaPAGEDetDiffGradSq K hn hm f diffEst hp0.le hp1
        (unifBatchWeight_nonneg m S) (sum_unifBatchWeight_eq_one hm) d_init d_grad γ x0 ≤ eps ∧
      freyaPAGEExpectedTime K hn hm hp0.le hp1
        (unifBatchWeight_nonneg m S) (sum_unifBatchWeight_eq_one hm) d_init d_grad d_diff ≤
        12 * equilTimeReal hn (m : ℝ) τ +
          (192 * delta0 * L_minus / eps) * equilTimeReal hn (S : ℝ) τ := by
  intro S p K γ diffEst hS hp0 hp1
  obtain ⟨hLpm, _, _⟩ := isHessianVarianceBounded_iff.1 hvar
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm.ne'
  have hd0 := (hsmooth.sub_nonneg x0).trans hdelta0
  obtain ⟨hgrad, htime⟩ := freyaPAGE_time_complexity hn hm hS hlarge hsmooth hvar
    hp0 hp1 heps hdelta0 hτ hd_init hd_grad hd_diff
  exact ⟨hgrad, htime.trans (pageTimeBound_largeScale_ratio_le hn hm1 hd0 hLm hLpm heps hτ)⟩

/-- Iteration threshold of `Freya PAGE` with uniform nice sampling over `S`-subsets. -/
@[expose] noncomputable def nicePageIterCount (delta0 eps L_minus L_pm p : ℝ) (m S : ℕ) : ℝ :=
  (2 * delta0 / eps) * (L_minus + L_pm *
    Real.sqrt (((1 - p) * ((m : ℝ) - S)) / (p * ((m : ℝ) - 1) * S)))

/-- Adaptive loop count of `Freya PAGE` with uniform nice sampling (`0` if `≤ 1`, else `⌈·⌉`). -/
@[expose] noncomputable def freyaPAGENiceAdaptiveIter (delta0 eps L_minus L_pm p : ℝ)
    (m S : ℕ) : ℕ :=
  if nicePageIterCount delta0 eps L_minus L_pm p m S ≤ 1 then 0
  else Nat.ceil (nicePageIterCount delta0 eps L_minus L_pm p m S)

private lemma freyaPAGEAnyExpectedTime_le_of_le_two_mul
    {α : Type*} [Fintype α] {n m S K : ℕ} (hn : 0 < n) (hm : 0 < m) (hS : 0 < S)
    (hlarge : IsLargeDataset m n) {L_minus C p delta0 eps : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hd0 : 0 ≤ delta0) (hLm : 0 ≤ L_minus) (hC : 0 ≤ C) (heps : 0 < eps)
    {w : α → ℝ} (hw_nn : ∀ s, 0 ≤ w s) (hw_sum : ∑ s, w s = 1)
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i)
    {d_init : AsyncSchedule n} {d_grad d_diff : ℕ → AsyncSchedule n}
    (hd_init : ∀ i q, d_init i q ≤ ENNReal.ofReal (τ i))
    (hd_grad : ∀ k i q, d_grad k i q ≤ ENNReal.ofReal (τ i))
    (hd_diff : ∀ k i q, d_diff k i q ≤ ENNReal.ofReal (2 * τ i))
    (hK_le : (K : ℝ) ≤ 2 * ((2 * delta0 / eps) * (L_minus + C))) :
    freyaPAGEAnyExpectedTime S K hn hm hS hp0.le hp1 hw_nn hw_sum d_init d_grad d_diff ≤
      12 * equilTimeReal hn (m : ℝ) τ +
        (96 * delta0 / eps) * (L_minus + C) *
          (p * equilTimeReal hn (m : ℝ) τ +
            (1 - p) * equilTimeReal hn
              ((S : ℝ) + ((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ)) τ) := by
  let τ_enn : Fin n → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (τ i)
  have hd_diff' : ∀ k i q, d_diff k i q ≤ 2 * τ_enn i := fun k i q ↦
    (hd_diff k i q).trans_eq (by rw [ENNReal.ofReal_mul (by norm_num),
      ← show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num])
  let W_S : ℝ := (S : ℝ) + ((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ)
  have hWS_nn : 0 ≤ W_S := add_nonneg (Nat.cast_nonneg S) (min_mul_log_min_nat_nonneg S n)
  have hWS_enn : (S : ℝ≥0∞) +
      ENNReal.ofReal (((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ)) =
      ENNReal.ofReal W_S := by
    rw [ENNReal.ofReal_add (Nat.cast_nonneg S) (min_mul_log_min_nat_nonneg S n),
      ENNReal.ofReal_natCast]
  have hinit := computeGradient_expectedTimeENN_le_of_isLargeDataset hn hlarge hd_init
  have hstep : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      ENNReal.ofReal p * computeBatchAnyExpectedTimeENN hn (d_grad k.1) m +
        ENNReal.ofReal (1 - p) * computeBatchAnyExpectedTimeENN hn (d_diff k.1) S ≤
      24 * (ENNReal.ofReal p * equilTime hn (m : ℝ≥0∞) τ_enn +
        ENNReal.ofReal (1 - p) * equilTime hn (ENNReal.ofReal W_S) τ_enn) := fun k _ ↦ by
    have hg := mul_le_mul_of_nonneg_left (a := ENNReal.ofReal p)
      ((computeGradient_expectedTimeENN_le_of_isLargeDataset hn hlarge (hd_grad k.1)).trans
        (mul_le_mul_of_nonneg_right (by norm_num : (12 : ℝ≥0∞) ≤ 24) zero_le)) zero_le
    have hd := mul_le_mul_of_nonneg_left (a := ENNReal.ofReal (1 - p))
      ((computeBatchDiffAny_expectedTimeENN_le hn (hd_diff' k.1) S).trans_eq
        (by rw [hWS_enn])) zero_le
    exact (add_le_add hg hd).trans_eq (by ring)
  have hsum : (∑ k : Fin K, (ENNReal.ofReal p * computeBatchAnyExpectedTimeENN hn (d_grad k.1) m +
        ENNReal.ofReal (1 - p) * computeBatchAnyExpectedTimeENN hn (d_diff k.1) S)) ≤
      (24 * (K : ℝ≥0∞)) * (ENNReal.ofReal p * equilTime hn (m : ℝ≥0∞) τ_enn +
        ENNReal.ofReal (1 - p) * equilTime hn (ENNReal.ofReal W_S) τ_enn) :=
    (Finset.sum_le_sum hstep).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  have h24K : 24 * (K : ℝ≥0∞) ≤ ENNReal.ofReal ((96 * delta0 / eps) * (L_minus + C)) := by
    rw [show 24 * (K : ℝ≥0∞) = ENNReal.ofReal (24 * (K : ℝ)) by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]]
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left hK_le (by norm_num : (0 : ℝ) ≤ 24)).trans_eq (by ring))
  have hrhs_eq : 12 * equilTime hn (m : ℝ≥0∞) τ_enn +
      ENNReal.ofReal ((96 * delta0 / eps) * (L_minus + C)) *
        (ENNReal.ofReal p * equilTime hn (m : ℝ≥0∞) τ_enn +
          ENNReal.ofReal (1 - p) * equilTime hn (ENNReal.ofReal W_S) τ_enn) =
      ENNReal.ofReal (12 * equilTimeReal hn (m : ℝ) τ +
        (96 * delta0 / eps) * (L_minus + C) *
          (p * equilTimeReal hn (m : ℝ) τ + (1 - p) * equilTimeReal hn W_S τ)) := by
    rw [← ENNReal.ofReal_natCast m, equilTime_ofReal hn (Nat.cast_nonneg m) hτ,
      equilTime_ofReal hn hWS_nn hτ]
    have htm := equilTimeReal_nonneg hn (Nat.cast_nonneg m) hτ
    have htW := equilTimeReal_nonneg hn hWS_nn hτ
    have hpref := mul_nonneg (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 96) hd0) heps.le)
      (add_nonneg hLm hC)
    rw [show (12 : ℝ≥0∞) * ENNReal.ofReal (equilTimeReal hn (m : ℝ) τ) =
        ENNReal.ofReal (12 * equilTimeReal hn (m : ℝ) τ) by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_mul (sub_nonneg.2 hp1),
      ← ENNReal.ofReal_add (mul_nonneg hp0.le htm) (mul_nonneg (sub_nonneg.2 hp1) htW),
      ← ENNReal.ofReal_mul hpref,
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) htm)
        (mul_nonneg hpref (add_nonneg (mul_nonneg hp0.le htm) (mul_nonneg (sub_nonneg.2 hp1) htW)))]
  have henn : freyaPAGEAnyExpectedTimeENN S K hn hm hS hp0.le hp1 hw_nn hw_sum d_init d_grad
      d_diff ≤
      ENNReal.ofReal (12 * equilTimeReal hn (m : ℝ) τ +
        (96 * delta0 / eps) * (L_minus + C) *
          (p * equilTimeReal hn (m : ℝ) τ + (1 - p) * equilTimeReal hn W_S τ)) := by
    rw [freyaPAGEAnyExpectedTimeENN_eq, ← hrhs_eq]
    exact add_le_add hinit (hsum.trans (mul_le_mul_of_nonneg_right h24K zero_le))
  have hne : freyaPAGEAnyExpectedTimeENN S K hn hm hS hp0.le hp1 hw_nn hw_sum d_init d_grad
      d_diff ≠ ⊤ := (lt_of_le_of_lt henn ENNReal.ofReal_lt_top).ne
  rw [← toReal_freyaPAGEAnyExpectedTimeENN_eq S K hn hm hS hp0.le hp1 hw_nn hw_sum
    d_init d_grad d_diff hne]
  have htm := equilTimeReal_nonneg hn (Nat.cast_nonneg m) hτ
  have htW := equilTimeReal_nonneg hn hWS_nn hτ
  have hrhs_nn : 0 ≤ 12 * equilTimeReal hn (m : ℝ) τ +
      (96 * delta0 / eps) * (L_minus + C) *
        (p * equilTimeReal hn (m : ℝ) τ + (1 - p) * equilTimeReal hn W_S τ) := by
    have hp_sub : 0 ≤ 1 - p := sub_nonneg.2 hp1
    positivity
  exact ((ENNReal.toReal_le_toReal hne ENNReal.ofReal_ne_top).2 henn).trans_eq
    (ENNReal.toReal_ofReal hrhs_nn)

/-- Theorem 13 (`\label{thm:page_time_compl_nice}`, `\eqref{eq:compl_p_S_nice}`): expected
stationarity and wall-clock time complexity of `Freya PAGE` with uniform nice sampling. -/
theorem freyaPAGE_nice_time_complexity {n m S : ℕ} (hn : 0 < n) (hS : 0 < S) (hSm : S ≤ m)
    (hlarge : IsLargeDataset m n) {f : Fin m → E → ℝ} {L_minus f_star L_pm p delta0 eps : ℝ}
    {x0 : E} (hsmooth : IsSmoothLowerBounded f L_minus f_star)
    (hvar : IsHessianVarianceBounded f L_pm) (hp0 : 0 < p) (hp1 : p ≤ 1) (heps : 0 < eps)
    (hdelta0 : finiteSumObj f x0 - f_star ≤ delta0)
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i)
    {d_init : AsyncSchedule n} {d_grad d_diff : ℕ → AsyncSchedule n}
    (hd_init : ∀ i q, d_init i q ≤ ENNReal.ofReal (τ i))
    (hd_grad : ∀ k i q, d_grad k i q ≤ ENNReal.ofReal (τ i))
    (hd_diff : ∀ k i q, d_diff k i q ≤ ENNReal.ofReal (2 * τ i)) :
    let hm : 0 < m := lt_of_lt_of_le hS hSm
    let K := freyaPAGENiceAdaptiveIter delta0 eps L_minus L_pm p m S
    let γ := (L_minus + L_pm * Real.sqrt (((1 - p) * ((m : ℝ) - S)) / (p * ((m : ℝ) - 1) * S)))⁻¹
    let diffEst := fun x' x (s : {s : Finset (Fin m) // s.card = S}) ↦
      (S : ℝ)⁻¹ • ∑ i ∈ s.1, (gradient (f i) x' - gradient (f i) x)
    freyaPAGEAnyGradSq S K hn hm hS f diffEst hp0.le hp1
        (niceBatchWeight_nonneg m S) (sum_niceBatchWeight_eq_one hSm)
        d_init d_grad d_diff γ x0 ≤ eps ∧
      freyaPAGEAnyExpectedTime S K hn hm hS hp0.le hp1
        (niceBatchWeight_nonneg m S) (sum_niceBatchWeight_eq_one hSm) d_init d_grad d_diff ≤
        12 * equilTimeReal hn (m : ℝ) τ +
          (96 * delta0 / eps) *
            (L_minus + L_pm * Real.sqrt (((1 - p) * ((m : ℝ) - S)) / (p * ((m : ℝ) - 1) * S))) *
            (p * equilTimeReal hn (m : ℝ) τ +
              (1 - p) * equilTimeReal hn
                ((S : ℝ) + ((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ)) τ) := by
  intro hm K γ diffEst
  obtain ⟨hlip, _⟩ := isSmoothLowerBounded_iff.1 hsmooth
  obtain ⟨hLpm, _, _⟩ := isHessianVarianceBounded_iff.1 hvar
  have hd0 := (hsmooth.sub_nonneg x0).trans hdelta0
  set C := L_pm * Real.sqrt (((1 - p) * ((m : ℝ) - S)) / (p * ((m : ℝ) - 1) * S))
  have hC : 0 ≤ C := mul_nonneg hLpm (Real.sqrt_nonneg _)
  refine ⟨?_, freyaPAGEAnyExpectedTime_le_of_le_two_mul hn hm hS hlarge hp0 hp1 hd0 hlip.nonneg
    hC heps (niceBatchWeight_nonneg m S) (sum_niceBatchWeight_eq_one hSm) hτ hd_init hd_grad
    hd_diff (adaptive_le_two_mul (by
      dsimp only [nicePageIterCount]; have hLm := hlip.nonneg; positivity))⟩
  rw [freyaPAGEAnyGradSq_eq]
  exact pageExpectedGradSq_adaptive_le hsmooth hC heps hdelta0 fun _ hK_pos hK ↦
    freyaPAGE_nice_iter_complexity hS hSm hsmooth hvar hp0 hp1 heps hdelta0 hK_pos hK
/-- Section `\label{sec:importance}` (`L1313`): expected stationarity and wall-clock time
complexity of `Freya PAGE` with component-smoothness importance sampling (`0 ≤ L i`,
`0 < ∑ i, L i`). -/
theorem freyaPAGE_importance_time_complexity {n m S : ℕ} (hn : 0 < n) (hm : 0 < m) (hS : 0 < S)
    (hlarge : IsLargeDataset m n) {f : Fin m → E → ℝ} {L : Fin m → ℝ}
    {L_minus f_star p delta0 eps : ℝ} {x0 : E}
    (hsmooth : IsSmoothLowerBounded f L_minus f_star) (hcomp : IsComponentSmooth f L)
    (hL_nn : ∀ i : Fin m, 0 ≤ L i) (hL_sum : 0 < ∑ i : Fin m, L i)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (heps : 0 < eps)
    (hdelta0 : finiteSumObj f x0 - f_star ≤ delta0)
    {τ : Fin n → ℝ} (hτ : ∀ i : Fin n, 0 < τ i)
    {d_init : AsyncSchedule n} {d_grad d_diff : ℕ → AsyncSchedule n}
    (hd_init : ∀ i q, d_init i q ≤ ENNReal.ofReal (τ i))
    (hd_grad : ∀ k i q, d_grad k i q ≤ ENNReal.ofReal (τ i))
    (hd_diff : ∀ k i q, d_diff k i q ≤ ENNReal.ofReal (2 * τ i)) :
    let L_bar := avgSmoothConst L
    let K := freyaPAGEAdaptiveIter delta0 eps L_minus L_bar p S
    let γ := pageStepsize L_minus L_bar p S
    let diffEst := fun x' x (σ : Fin S → Fin m) ↦
      importanceAvg L (fun i ↦ gradient (f i) x' - gradient (f i) x) σ
    freyaPAGEAnyGradSq S K hn hm hS f diffEst hp0.le hp1
        (importanceWeight_nonneg (S := S) hL_nn)
        (sum_importanceWeight_eq_one_of_nonneg (S := S) hL_sum)
        d_init d_grad d_diff γ x0 ≤ eps ∧
      freyaPAGEAnyExpectedTime S K hn hm hS hp0.le hp1
        (importanceWeight_nonneg (S := S) hL_nn)
        (sum_importanceWeight_eq_one_of_nonneg (S := S) hL_sum)
        d_init d_grad d_diff ≤
        12 * equilTimeReal hn (m : ℝ) τ +
          (96 * delta0 / eps) * (L_minus + L_bar * Real.sqrt ((1 - p) / (p * (S : ℝ)))) *
            (p * equilTimeReal hn (m : ℝ) τ +
              (1 - p) * equilTimeReal hn
                ((S : ℝ) + ((min S n : ℕ) : ℝ) * Real.log ((min S n : ℕ) : ℝ)) τ) := by
  intro L_bar K γ diffEst
  obtain ⟨hlip, _⟩ := isSmoothLowerBounded_iff.1 hsmooth
  have hd0 := (hsmooth.sub_nonneg x0).trans hdelta0
  have hLbar : 0 ≤ L_bar := avgSmoothConst_nonneg hL_nn
  set C := L_bar * Real.sqrt ((1 - p) / (p * (S : ℝ)))
  have hC : 0 ≤ C := mul_nonneg hLbar (Real.sqrt_nonneg _)
  have hconv : γ = (L_minus + C)⁻¹ := rfl
  have hK_eq : pageIterCount delta0 eps L_minus L_bar p S =
      (2 * delta0 / eps) * (L_minus + C) := rfl
  refine ⟨?_, freyaPAGEAnyExpectedTime_le_of_le_two_mul hn hm hS hlarge hp0 hp1 hd0 hlip.nonneg
    hC heps (importanceWeight_nonneg (S := S) hL_nn)
    (sum_importanceWeight_eq_one_of_nonneg (S := S) hL_sum) hτ hd_init hd_grad hd_diff
    (hK_eq ▸ adaptive_le_two_mul (pageIterCount_nonneg hd0 hlip.nonneg hLbar heps))⟩
  rw [freyaPAGEAnyGradSq_eq]
  rw [show K = if (2 * delta0 / eps) * (L_minus + C) ≤ 1 then 0
      else Nat.ceil ((2 * delta0 / eps) * (L_minus + C)) from by
    dsimp only [K]; rw [freyaPAGEAdaptiveIter_def, hK_eq], hconv]
  exact pageExpectedGradSq_adaptive_le hsmooth hC heps hdelta0 fun _ hK_pos hK ↦
    freyaPAGE_importance_iter_complexity hm hS hsmooth hcomp hL_nn hL_sum hp0 hp1 heps hdelta0
      hK_pos (by rw [pageIterCount_def]; exact hK)

private lemma batchFinishTime_comp_perm_schedule {n : ℕ} (d : AsyncSchedule n)
    (π : Equiv.Perm (Fin n)) (S : ℕ) :
    batchFinishTime (fun i q ↦ d (π i) q) S = batchFinishTime d S := by
  rw [batchFinishTime_def, batchFinishTime_def]
  congr 1; ext t; simp only [Set.mem_ofPred_eq, hasCompletedTasks_iff]
  constructor
  · rintro ⟨k, hsum, hle⟩
    refine ⟨k ∘ π.symm, ?_, fun i ↦ ?_⟩
    · rw [← hsum]; exact Equiv.sum_comp π.symm k
    · simpa [workerCompletionTime_def] using hle (π.symm i)
  · rintro ⟨k, hsum, hle⟩
    refine ⟨k ∘ π, ?_, fun i ↦ ?_⟩
    · rw [← hsum]; exact Equiv.sum_comp π k
    · simpa [workerCompletionTime_def] using hle (π i)

/-- Theorem 16 (`\label{thm:page_time_compl_var}`, `\eqref{eq:compl_p_S_var}`): dynamic worker
compute bounds `τ_init`, `τ_iter k` sorted by permutations `π_init`, `π_iter k`. -/
theorem freyaPAGE_dynamic_time_complexity {n m S : ℕ} (hn : 0 < n) (hm : 0 < m) (hS : 0 < S)
    (hlarge : IsLargeDataset m n) {f : Fin m → E → ℝ} {L_minus f_star L_pm p delta0 eps : ℝ}
    {x0 : E} (hsmooth : IsSmoothLowerBounded f L_minus f_star)
    (hvar : IsHessianVarianceBounded f L_pm) (hp0 : 0 < p) (hp1 : p ≤ 1) (heps : 0 < eps)
    (hdelta0 : finiteSumObj f x0 - f_star ≤ delta0)
    {τ_init : Fin n → ℝ≥0∞} (π_init : Equiv.Perm (Fin n)) (hπ_init : Monotone (τ_init ∘ π_init))
    {τ_iter : ℕ → Fin n → ℝ≥0∞} (π_iter : ℕ → Equiv.Perm (Fin n))
    (hπ_iter : ∀ k : ℕ, Monotone (τ_iter k ∘ π_iter k))
    {d_init : AsyncSchedule n} {d_grad d_diff : ℕ → AsyncSchedule n}
    (hd_init : ∀ i q, d_init i q ≤ τ_init i)
    (hd_grad : ∀ k i q, d_grad k i q ≤ τ_iter k i)
    (hd_diff : ∀ k i q, d_diff k i q ≤ 2 * τ_iter k i) :
    let K := freyaPAGEAdaptiveIter delta0 eps L_minus L_pm p S
    let γ := pageStepsize L_minus L_pm p S
    let diffEst := fun x' x σ ↦ computeBatchDiffOut f S x' x σ
    freyaPAGEDetDiffGradSq K hn hm f diffEst hp0.le hp1
        (unifBatchWeight_nonneg m S) (sum_unifBatchWeight_eq_one hm) d_init d_grad γ x0 ≤ eps ∧
      freyaPAGEExpectedTimeENN K hn hm hp0.le hp1
        (unifBatchWeight_nonneg m S) (sum_unifBatchWeight_eq_one hm) d_init d_grad d_diff ≤
        12 * equilTime hn (m : ℝ≥0∞) (τ_init ∘ π_init) +
          12 * ∑ k ∈ Finset.range K,
            (ENNReal.ofReal p * equilTime hn (m : ℝ≥0∞) (τ_iter k ∘ π_iter k) +
              ENNReal.ofReal (1 - p) * equilTime hn (S : ℝ≥0∞) (τ_iter k ∘ π_iter k)) := by
  intro K γ diffEst
  refine ⟨?_, ?_⟩
  · rw [freyaPAGEDetDiffGradSq_eq]
    exact freyaPAGE_adaptive_grad_sq_le hm hS hsmooth hvar hp0 hp1 heps hdelta0
  · rw [freyaPAGEExpectedTimeENN_eq, Finset.sum_fin_eq_sum_range]
    have hinit : computeBatchAnyExpectedTimeENN hn d_init m ≤
        12 * equilTime hn (m : ℝ≥0∞) (τ_init ∘ π_init) := by
      have h1 := computeGradient_expectedTimeENN_le_sort_of_isLargeDataset hn hlarge hd_init
      rwa [comp_perm_eq_of_monotone τ_init (Tuple.monotone_sort τ_init) hπ_init] at h1
    have hstep : ∀ k ∈ Finset.range K,
        (if hk : k < K then
          ENNReal.ofReal p * computeBatchAnyExpectedTimeENN hn (d_grad k) m +
            ENNReal.ofReal (1 - p) * batchFinishTime (d_diff k) S
        else 0) ≤
        12 * (ENNReal.ofReal p * equilTime hn (m : ℝ≥0∞) (τ_iter k ∘ π_iter k) +
          ENNReal.ofReal (1 - p) * equilTime hn (S : ℝ≥0∞) (τ_iter k ∘ π_iter k)) := fun k hk ↦ by
      rw [dite_eq_left (Finset.mem_range.1 hk)]
      have hg1 := computeGradient_expectedTimeENN_le_sort_of_isLargeDataset hn hlarge (hd_grad k)
      rw [comp_perm_eq_of_monotone (τ_iter k) (Tuple.monotone_sort (τ_iter k)) (hπ_iter k)] at hg1
      have hd1 : batchFinishTime (d_diff k) S ≤
          4 * equilTime hn (S : ℝ≥0∞) (τ_iter k ∘ π_iter k) := by
        rw [← batchFinishTime_comp_perm_schedule (d_diff k) (π_iter k) S]
        exact computeBatchDiff_finishTime_le hn S fun i q ↦ hd_diff k (π_iter k i) q
      have hd2 := hd1.trans (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ≥0∞) ≤ 12) zero_le)
      exact (add_le_add (mul_le_mul_of_nonneg_left hg1 zero_le)
        (mul_le_mul_of_nonneg_left hd2 zero_le)).trans_eq (by ring)
    exact add_le_add hinit ((Finset.sum_le_sum hstep).trans_eq (Finset.mul_sum _ _ _).symm)
/-- Dynamic large-scale time complexity (`\eqref{eq:QpDKSb}`): `S = ⌈√m⌉`, `p = 1 / √m` under
iteration-dependent worker compute bounds `τ_init`, `τ_iter k`. -/
theorem freyaPAGE_dynamic_largeScale_time_complexity {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hlarge : IsLargeDataset m n) {f : Fin m → E → ℝ} {L_minus f_star L_pm delta0 eps : ℝ}
    {x0 : E} (hsmooth : IsSmoothLowerBounded f L_minus f_star)
    (hvar : IsHessianVarianceBounded f L_pm) (heps : 0 < eps)
    (hdelta0 : finiteSumObj f x0 - f_star ≤ delta0)
    {τ_init : Fin n → ℝ≥0∞} (π_init : Equiv.Perm (Fin n)) (hπ_init : Monotone (τ_init ∘ π_init))
    {τ_iter : ℕ → Fin n → ℝ≥0∞} (π_iter : ℕ → Equiv.Perm (Fin n))
    (hπ_iter : ∀ k : ℕ, Monotone (τ_iter k ∘ π_iter k))
    {d_init : AsyncSchedule n} {d_grad d_diff : ℕ → AsyncSchedule n}
    (hd_init : ∀ i q, d_init i q ≤ τ_init i)
    (hd_grad : ∀ k i q, d_grad k i q ≤ τ_iter k i)
    (hd_diff : ∀ k i q, d_diff k i q ≤ 2 * τ_iter k i) :
    let S := largeScaleBatch m
    let p := largeScaleProb m
    let K := freyaPAGEAdaptiveIter delta0 eps L_minus L_pm p S
    let γ := pageStepsize L_minus L_pm p S
    freyaPAGEDetDiffGradSq K hn hm f (fun x' x σ ↦ computeBatchDiffOut f S x' x σ)
        (largeScaleProb_pos hm).le (largeScaleProb_le_one hm)
        (unifBatchWeight_nonneg m S) (sum_unifBatchWeight_eq_one hm) d_init d_grad γ x0 ≤ eps ∧
      freyaPAGEExpectedTimeENN K hn hm (largeScaleProb_pos hm).le (largeScaleProb_le_one hm)
        (unifBatchWeight_nonneg m S) (sum_unifBatchWeight_eq_one hm) d_init d_grad d_diff ≤
        12 * equilTime hn (m : ℝ≥0∞) (τ_init ∘ π_init) +
          ∑ k ∈ Finset.range (Nat.ceil (4 * delta0 * max L_minus L_pm / eps)),
            24 * equilTime hn (ENNReal.ofReal (Real.sqrt (m : ℝ))) (τ_iter k ∘ π_iter k) := by
  intro S p K γ
  obtain ⟨hlip, _⟩ := isSmoothLowerBounded_iff.1 hsmooth
  obtain ⟨hLpm, _, _⟩ := isHessianVarianceBounded_iff.1 hvar
  have hd0 := (hsmooth.sub_nonneg x0).trans hdelta0
  have hS : 0 < S := Nat.ceil_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 hm))
  have hp0 := largeScaleProb_pos hm; have hp1 := largeScaleProb_le_one hm
  obtain ⟨hgrad, hdyn⟩ := freyaPAGE_dynamic_time_complexity hn hm hS hlarge hsmooth hvar
    hp0 hp1 heps hdelta0 π_init hπ_init π_iter hπ_iter hd_init hd_grad hd_diff
  refine ⟨hgrad, hdyn.trans (add_le_add_right ?_ _)⟩
  have hK_le : K ≤ Nat.ceil (4 * delta0 * max L_minus L_pm / eps) := by
    dsimp only [K]; rw [freyaPAGEAdaptiveIter_def]; split_ifs
    · exact Nat.zero_le _
    · exact Nat.ceil_mono (pageIterBound_largeScale_le hm L_minus hd0 hLpm heps)
  have hterm : ∀ k : ℕ, 12 * (ENNReal.ofReal p * equilTime hn (m : ℝ≥0∞) (τ_iter k ∘ π_iter k) +
        ENNReal.ofReal (1 - p) * equilTime hn (S : ℝ≥0∞) (τ_iter k ∘ π_iter k)) ≤
      24 * equilTime hn (ENNReal.ofReal (Real.sqrt (m : ℝ))) (τ_iter k ∘ π_iter k) := fun k ↦ by
    set x := Real.sqrt (m : ℝ)
    have hx0 : 0 < x := Real.sqrt_pos.2 (Nat.cast_pos.2 hm)
    have hj_enn : ∀ j : Fin n, ((j.1 : ℝ≥0∞) + 1) = ENNReal.ofReal ((j.1 : ℝ) + 1) := fun j ↦ by
      rw [ENNReal.ofReal_add (Nat.cast_nonneg j.1) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
    have hpart1 : ENNReal.ofReal p * equilTime hn (m : ℝ≥0∞) (τ_iter k ∘ π_iter k) ≤
        equilTime hn (ENNReal.ofReal x) (τ_iter k ∘ π_iter k) := by
      rw [le_equilTime_iff]; intro j
      refine (mul_le_mul_of_nonneg_left
        (equilTime_le_equilTerm hn (m : ℝ≥0∞) (τ_iter k ∘ π_iter k) j) zero_le).trans ?_
      rw [equilTerm_apply, equilTerm_apply, ← mul_assoc, mul_comm (ENNReal.ofReal p), mul_assoc]
      have hsq : x * x = m := Real.mul_self_sqrt (Nat.cast_nonneg m)
      have h1 : p * (m : ℝ) = x := by
        dsimp [p, largeScaleProb]
        rw [one_div_mul_eq_div, div_eq_iff hx0.ne']; exact hsq.symm
      have henn_arg : ENNReal.ofReal p * ((m : ℝ≥0∞) + ((j.1 : ℝ≥0∞) + 1)) ≤
          ENNReal.ofReal x + ((j.1 : ℝ≥0∞) + 1) := by
        rw [hj_enn j, ← ENNReal.ofReal_natCast m,
          ← ENNReal.ofReal_add (Nat.cast_nonneg m) (by positivity),
          ← ENNReal.ofReal_add hx0.le (by positivity), ← ENNReal.ofReal_mul hp0.le]
        exact ENNReal.ofReal_le_ofReal (by
          linarith [mul_add p (m : ℝ) ((j.1 : ℝ) + 1),
            mul_le_of_le_one_left (by positivity : 0 ≤ (j.1 : ℝ) + 1) hp1])
      gcongr
    have hpart2 : ENNReal.ofReal (1 - p) * equilTime hn (S : ℝ≥0∞) (τ_iter k ∘ π_iter k) ≤
        equilTime hn (ENNReal.ofReal x) (τ_iter k ∘ π_iter k) := by
      rw [le_equilTime_iff]; intro j
      refine (mul_le_mul_of_nonneg_left
        (equilTime_le_equilTerm hn (S : ℝ≥0∞) (τ_iter k ∘ π_iter k) j) zero_le).trans ?_
      rw [equilTerm_apply, equilTerm_apply, ← mul_assoc,
        mul_comm (ENNReal.ofReal (1 - p)), mul_assoc]
      have harg_real : (1 - p) * ((S : ℝ) + ((j.1 : ℝ) + 1)) ≤ x + ((j.1 : ℝ) + 1) := by
        have hS_le : (S : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0.le).le
        have hj_ge1 : (1 : ℝ) ≤ (j.1 : ℝ) + 1 := by linarith [(Nat.cast_nonneg j.1 : (0 : ℝ) ≤ j.1)]
        have hp_mul : 1 ≤ p * (x + ((j.1 : ℝ) + 1)) := by
          dsimp [p, largeScaleProb]; rw [one_div_mul_eq_div, le_div_iff₀ hx0]; linarith
        nlinarith [mul_nonneg hp0.le (by positivity : 0 ≤ (j.1 : ℝ) + 1)]
      have henn_arg : ENNReal.ofReal (1 - p) * ((S : ℝ≥0∞) + ((j.1 : ℝ≥0∞) + 1)) ≤
          ENNReal.ofReal x + ((j.1 : ℝ≥0∞) + 1) := by
        rw [hj_enn j, ← ENNReal.ofReal_natCast S,
          ← ENNReal.ofReal_add (Nat.cast_nonneg S) (by positivity),
          ← ENNReal.ofReal_add hx0.le (by positivity), ← ENNReal.ofReal_mul (sub_nonneg.2 hp1)]
        exact ENNReal.ofReal_le_ofReal harg_real
      gcongr
    exact (mul_le_mul_of_nonneg_left ((add_le_add hpart1 hpart2).trans_eq (two_mul _).symm)
      zero_le).trans_eq (by ring)
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun k _ ↦ hterm k).trans
    (Finset.sum_le_sum_of_subset (Finset.range_mono hK_le))

end TimeComplexity

end Papers.arxiv_2405_15545
