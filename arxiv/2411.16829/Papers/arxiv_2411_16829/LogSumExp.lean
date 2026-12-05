module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charita Dellaporta, Patrick O'Hara,
   Theodoros Damoulas, "Decision Making under the Exponential Family: Distributionally Robust
   Optimisation with Bayesian Ambiguity Sets", arXiv:2411.16829 (v1),
   https://arxiv.org/abs/2411.16829. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2411_16829.Defs

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FinCases

/-!
# Discrete Bayesian DRO SAA Reformulation and Log-Sum-Exp Perspective Limits

This module formalizes the computational reformulation of two-stage Bayesian Distributionally
Robust Optimisation via Sample Average Approximation (SAA), epigraphical Log-Sum-Exp
($\mathrm{LSE}$) rewriting using `Finset.logSumExp` from
`PaperLib.Analysis.GibbsMeasuresAs.LogSumExp`, and perspective zero-temperature limits in
Appendix C of `arXiv:2411.16829v1` under standard Lean axioms:

1. **Log-Sum-Exp Perspective Bounds and Limits**:
   - Max-multiplicity limits `tendsto_sum_exp_sub_sup'_div_nhdsGT_zero` and
     `tendsto_logSumExp_sub_sup'_div_nhdsGT_zero`.
   - Perspective bounds for $\tau > 0$ (`sup'_le_mul_logSumExp_div`,
     `mul_logSumExp_div_le_sup'_add_mul_log_card`) and $\tau < 0$
     (`mul_logSumExp_div_le_inf'_of_lt_zero`,
     `inf'_add_mul_log_card_le_mul_logSumExp_div_of_lt_zero`), right-hand limit
     `tendsto_mul_logSumExp_div_nhdsGT_zero` to $\max_i y_i$, left-hand limit
     `tendsto_mul_logSumExp_div_nhdsLT_zero` to $\min_i y_i$, punctured-limit characterizations
     `tendsto_mul_logSumExp_div_nhdsNE_zero_iff` and
     `exists_tendsto_mul_logSumExp_div_nhdsNE_zero_iff`, and counterexamples
     `not_tendsto_mul_logSumExp_div_nhdsNE_zero_of_ne` and
     `not_tendsto_mul_logSumExp_div_nhdsNE_zero_fin_two`.
2. **Discrete Two-Stage Bayesian DRO SAA and Epigraphical Reformulation**:
   - Discrete SAA second-stage objective `saaSecondStageObj`, empirical-measure bridge
     `saaSecondStageObj_eq_klDualObj_empirical`, log-ratio LSE identity
     `saaSecondStageObj_eq_sub_log_add_mul_logSumExp`, Jensen lower bound
     `mul_add_mean_le_saaSecondStageObj`, `bddBelow_saaSecondStageObj_Ioi`, small-multiplier
     limit `tendsto_saaSecondStageObj_nhdsGT_zero`, and epigraphical reformulation
     `sInf_epigraph_logSumExp_eq_saaSecondStageObj`.
   - Finite-sample expectation-minimization interchange `avg_sInf_Ioi_eq_sInf_avg`, inner-SAA
     specialization `saaExpectedSecondStage_eq_sInf`, joint decision-multiplier program
     `sInf_saaFirstStage_eq_joint_sInf`, and full $N_\theta \times N_\xi$ epigraphical LSE
     program `sInf_saaFirstStage_eq_epigraph_sInf`.
   - Closed-form Gaussian MGF dual optimization `sInf_mul_add_div_two_eq` and posterior
     expectation decomposition `sInf_integral_linear_add_sqrt_two_eps_eq`.

## Main declarations

- `Papers.arxiv_2411_16829.tendsto_sum_exp_sub_sup'_div_nhdsGT_zero`,
  `Papers.arxiv_2411_16829.tendsto_logSumExp_sub_sup'_div_nhdsGT_zero`,
  `Papers.arxiv_2411_16829.tendsto_mul_logSumExp_div_nhdsGT_zero`,
  `Papers.arxiv_2411_16829.tendsto_mul_logSumExp_div_nhdsGT_zero_fin`,
  `Papers.arxiv_2411_16829.tendsto_mul_logSumExp_div_nhdsLT_zero`,
  `Papers.arxiv_2411_16829.tendsto_mul_logSumExp_div_nhdsNE_zero_iff`,
  `Papers.arxiv_2411_16829.exists_tendsto_mul_logSumExp_div_nhdsNE_zero_iff`,
  `Papers.arxiv_2411_16829.not_tendsto_mul_logSumExp_div_nhdsNE_zero_of_ne`,
  `Papers.arxiv_2411_16829.not_tendsto_mul_logSumExp_div_nhdsNE_zero_fin_two`.
- `Papers.arxiv_2411_16829.saaSecondStageObj`,
  `Papers.arxiv_2411_16829.saaSecondStageObj_eq_klDualObj_empirical`,
  `Papers.arxiv_2411_16829.saaSecondStageObj_eq_sub_log_add_mul_logSumExp`,
  `Papers.arxiv_2411_16829.bddBelow_saaSecondStageObj_Ioi`,
  `Papers.arxiv_2411_16829.sInf_epigraph_logSumExp_eq_saaSecondStageObj`,
  `Papers.arxiv_2411_16829.avg_sInf_Ioi_eq_sInf_avg`,
  `Papers.arxiv_2411_16829.saaExpectedSecondStage_eq_sInf`,
  `Papers.arxiv_2411_16829.sInf_saaFirstStage_eq_joint_sInf`,
  `Papers.arxiv_2411_16829.sInf_saaFirstStage_eq_epigraph_sInf`,
  `Papers.arxiv_2411_16829.sInf_mul_add_div_two_eq`,
  `Papers.arxiv_2411_16829.sInf_integral_linear_add_sqrt_two_eps_eq`.

## Source correspondence

- `\label{eq:first-stage}` (Eq. 23), `\label{eq:second-stage}` (Eq. 24), &
  `\label{eq:second-stage-saa}` (Eq. 25): `saaSecondStageObj`,
  `saaSecondStageObj_eq_klDualObj_empirical`, `mul_add_mean_le_saaSecondStageObj`,
  `bddBelow_saaSecondStageObj_Ioi`.
- `\label{eq:discrete-saa}` (Eq. 26): `avg_sInf_Ioi_eq_sInf_avg`,
  `saaExpectedSecondStage_eq_sInf`, `sInf_saaFirstStage_eq_joint_sInf`.
- `\label{eq:re-write}` (Eq. 27, with $-\lambda \ln N_\xi$ restored to $-\lambda_i \ln N_\xi$
  per line 1609): `saaSecondStageObj_eq_sub_log_add_mul_logSumExp`,
  `sInf_epigraph_logSumExp_eq_saaSecondStageObj`, `sInf_saaFirstStage_eq_epigraph_sInf`,
  `tendsto_saaSecondStageObj_nhdsGT_zero`.
- `\label{lem:log-sum-exp-limit}` (Lemma C.1, lines 1624–1647):
  `tendsto_sum_exp_sub_sup'_div_nhdsGT_zero`,
  `tendsto_logSumExp_sub_sup'_div_nhdsGT_zero`, `tendsto_mul_logSumExp_div_nhdsGT_zero`,
  `tendsto_mul_logSumExp_div_nhdsGT_zero_fin`, `tendsto_mul_logSumExp_div_nhdsLT_zero`,
  `tendsto_mul_logSumExp_div_nhdsNE_zero_iff`, `exists_tendsto_mul_logSumExp_div_nhdsNE_zero_iff`,
  `not_tendsto_mul_logSumExp_div_nhdsNE_zero_of_ne`,
  `not_tendsto_mul_logSumExp_div_nhdsNE_zero_fin_two`.
- Eq. 28 (lines 1649–1656): `sInf_mul_add_div_two_eq`,
  `sInf_integral_linear_add_sqrt_two_eps_eq`.

## Formalization Notes

- **Appendix C, Lemma C.1 (`\label{lem:log-sum-exp-limit}`, `dro_bas.tex`, line 1628 in
  `arXiv:2411.16829v1`)**: Lemma C.1 writes the perspective limit of $\mathrm{LSE}$ as an
  unrestricted limit $\lim_{\tau \to 0} \tau\,\mathrm{LSE}(y/\tau) = \max(y_1, \dots, y_n)$.
  In the epigraphical reformulation (`lines 1616–1621`), $\tau = \lambda_i > 0$, and the proof
  (`lines 1641–1645`) uses $(y_i - y^\star)/\tau \to -\infty$ for $y_i < y^\star$, requiring
  $\tau \to 0^+$. As $\tau \to 0^-$, $\tau\,\mathrm{LSE}(y/\tau)$ converges instead to
  $\min(y_1, \dots, y_n)$, so the two-sided punctured limit exists iff $y$ is constant
  (`tendsto_mul_logSumExp_div_nhdsGT_zero`, `tendsto_mul_logSumExp_div_nhdsLT_zero`,
  `exists_tendsto_mul_logSumExp_div_nhdsNE_zero_iff`,
  `not_tendsto_mul_logSumExp_div_nhdsNE_zero_of_ne`,
  `not_tendsto_mul_logSumExp_div_nhdsNE_zero_fin_two`).
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2411_16829

/-! ### 1. Log-Sum-Exp Perspective Bounds and Limits -/

section LogSumExp

variable {ι : Type*} [Fintype ι]

private lemma tendsto_sum_real {α : Type*} (s : Finset α) {f : α → ℝ → ℝ} {g : α → ℝ}
    {l : Filter ℝ} (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun x ↦ ∑ a ∈ s, f a x) l (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- As $\tau \to 0^+$, $\sum_{i \in \iota} \exp\bigl((y_i - \max_j y_j)/\tau\bigr)$ converges to
the number of indices attaining $\max_j y_j$. -/
theorem tendsto_sum_exp_sub_sup'_div_nhdsGT_zero [Nonempty ι] (y : ι → ℝ) :
    Tendsto
      (fun τ : ℝ ↦ ∑ i : ι, Real.exp ((y i - Finset.univ.sup' Finset.univ_nonempty y) / τ))
      (𝓝[>] 0)
      (𝓝 (Nat.card {i : ι // y i = Finset.univ.sup' Finset.univ_nonempty y} : ℝ)) := by
  classical
  set M := Finset.univ.sup' Finset.univ_nonempty y
  have hcard : (Nat.card {i : ι // y i = M} : ℝ) =
      ∑ i : ι, (if y i = M then (1 : ℝ) else 0) := by
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard]
  refine tendsto_sum_real Finset.univ fun i _ ↦ ?_
  by_cases hi : y i = M
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    have hlt : y i - M < 0 := sub_neg.mpr ((Finset.le_sup' y (Finset.mem_univ i)).lt_of_ne hi)
    have hbot : Tendsto (fun τ : ℝ ↦ (y i - M) * τ⁻¹) (𝓝[>] 0) atBot :=
      Tendsto.const_mul_atTop_of_neg hlt tendsto_inv_nhdsGT_zero
    simpa only [div_eq_mul_inv, Function.comp_def] using Real.tendsto_exp_atBot.comp hbot

/-- As $\tau \to 0^+$, `Finset.univ.logSumExp` of $(y - \max_j y_j)/\tau$ converges to the
logarithm of the multiplicity of $\max_j y_j$. -/
theorem tendsto_logSumExp_sub_sup'_div_nhdsGT_zero [Nonempty ι] (y : ι → ℝ) :
    Tendsto
      (fun τ : ℝ ↦ Finset.univ.logSumExp
        (fun i ↦ (y i - Finset.univ.sup' Finset.univ_nonempty y) / τ))
      (𝓝[>] 0)
      (𝓝 (Real.log (Nat.card {i : ι // y i = Finset.univ.sup' Finset.univ_nonempty y}))) := by
  set M := Finset.univ.sup' Finset.univ_nonempty y
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty y
  have hne_sub : Nonempty {i : ι // y i = M} := ⟨⟨i₀, hi₀.symm⟩⟩
  have hpos : (0 : ℝ) < Nat.card {i : ι // y i = M} := Nat.cast_pos.mpr Nat.card_pos
  simp_rw [Finset.logSumExp_def]
  exact (Real.continuousAt_log hpos.ne').tendsto.comp
    (tendsto_sum_exp_sub_sup'_div_nhdsGT_zero y)

/-- Lower bound for the perspective of `Finset.logSumExp` when $\tau > 0$:
$\max_{i \in \iota} y_i \le \tau\,\mathrm{logSumExp}(y/\tau)$. -/
theorem sup'_le_mul_logSumExp_div [Nonempty ι] (y : ι → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Finset.univ.sup' Finset.univ_nonempty y ≤
      τ * Finset.univ.logSumExp (fun i ↦ y i / τ) := by
  refine Finset.sup'_le _ _ fun i hi ↦ ?_
  have h := mul_le_mul_of_nonneg_left (Finset.le_logSumExp (fun j ↦ y j / τ) hi) hτ.le
  rwa [mul_div_cancel₀ (y i) hτ.ne'] at h

/-- Upper bound for the perspective of `Finset.logSumExp` when $\tau > 0$:
$\tau\,\mathrm{logSumExp}(y/\tau) \le \max_{i \in \iota} y_i + \tau \ln |\iota|$. -/
theorem mul_logSumExp_div_le_sup'_add_mul_log_card [Nonempty ι] (y : ι → ℝ) {τ : ℝ}
    (hτ : 0 < τ) :
    τ * Finset.univ.logSumExp (fun i ↦ y i / τ) ≤
      Finset.univ.sup' Finset.univ_nonempty y + τ * Real.log (Fintype.card ι) := by
  set M := Finset.univ.sup' Finset.univ_nonempty y
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i / τ) ≤ M / τ :=
    Finset.sup'_le _ _ fun i hi ↦ div_le_div_of_nonneg_right (Finset.le_sup' y hi) hτ.le
  have hlse : Finset.univ.logSumExp (fun i ↦ y i / τ) ≤ M / τ + Real.log (Fintype.card ι) :=
    (Finset.logSumExp_le_sup'_add_log_card Finset.univ_nonempty (fun i ↦ y i / τ)).trans
      (by rw [Finset.card_univ]; linarith)
  calc τ * Finset.univ.logSumExp (fun i ↦ y i / τ)
      ≤ τ * (M / τ + Real.log (Fintype.card ι)) := mul_le_mul_of_nonneg_left hlse hτ.le
    _ = M + τ * Real.log (Fintype.card ι) := by rw [mul_add, mul_div_cancel₀ M hτ.ne']

/-- Upper bound for the perspective of `Finset.logSumExp` when $\tau < 0$:
$\tau\,\mathrm{logSumExp}(y/\tau) \le \min_{i \in \iota} y_i$. -/
theorem mul_logSumExp_div_le_inf'_of_lt_zero [Nonempty ι] (y : ι → ℝ) {τ : ℝ} (hτ : τ < 0) :
    τ * Finset.univ.logSumExp (fun i ↦ y i / τ) ≤
      Finset.univ.inf' Finset.univ_nonempty y := by
  refine Finset.le_inf' _ _ fun i hi ↦ ?_
  have h := mul_le_mul_of_nonpos_left (Finset.le_logSumExp (fun j ↦ y j / τ) hi) hτ.le
  rwa [mul_div_cancel₀ (y i) hτ.ne] at h

/-- Lower bound for the perspective of `Finset.logSumExp` when $\tau < 0$:
$\min_{i \in \iota} y_i + \tau \ln |\iota| \le \tau\,\mathrm{logSumExp}(y/\tau)$. -/
theorem inf'_add_mul_log_card_le_mul_logSumExp_div_of_lt_zero [Nonempty ι] (y : ι → ℝ) {τ : ℝ}
    (hτ : τ < 0) :
    Finset.univ.inf' Finset.univ_nonempty y + τ * Real.log (Fintype.card ι) ≤
      τ * Finset.univ.logSumExp (fun i ↦ y i / τ) := by
  set m := Finset.univ.inf' Finset.univ_nonempty y
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i / τ) ≤ m / τ :=
    Finset.sup'_le _ _ fun i hi ↦ div_le_div_of_nonpos_of_le hτ.le (Finset.inf'_le y hi)
  have hlse : Finset.univ.logSumExp (fun i ↦ y i / τ) ≤ m / τ + Real.log (Fintype.card ι) :=
    (Finset.logSumExp_le_sup'_add_log_card Finset.univ_nonempty (fun i ↦ y i / τ)).trans
      (by rw [Finset.card_univ]; linarith)
  calc m + τ * Real.log (Fintype.card ι)
      = τ * (m / τ + Real.log (Fintype.card ι)) := by rw [mul_add, mul_div_cancel₀ m hτ.ne]
    _ ≤ τ * Finset.univ.logSumExp (fun i ↦ y i / τ) := mul_le_mul_of_nonpos_left hlse hτ.le

/-- **Right-hand perspective limit of Log-Sum-Exp**:
$\lim_{\tau \to 0^+} \tau\,\mathrm{logSumExp}(y/\tau) = \max_{i \in \iota} y_i$. -/
theorem tendsto_mul_logSumExp_div_nhdsGT_zero [Nonempty ι] (y : ι → ℝ) :
    Tendsto (fun τ : ℝ ↦ τ * Finset.univ.logSumExp (fun i ↦ y i / τ))
      (𝓝[>] 0) (𝓝 (Finset.univ.sup' Finset.univ_nonempty y)) := by
  set M := Finset.univ.sup' Finset.univ_nonempty y
  have hcont : Continuous (fun τ : ℝ ↦ M + τ * Real.log (Fintype.card ι)) := by fun_prop
  have h0 : Tendsto (fun τ : ℝ ↦ M + τ * Real.log (Fintype.card ι)) (𝓝 0) (𝓝 M) := by
    simpa using hcont.tendsto 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h0.mono_left nhdsWithin_le_nhds) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact sup'_le_mul_logSumExp_div y hτ
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact mul_logSumExp_div_le_sup'_add_mul_log_card y hτ

/-- `Fin (n + 1)` specialization of `tendsto_mul_logSumExp_div_nhdsGT_zero`. -/
theorem tendsto_mul_logSumExp_div_nhdsGT_zero_fin {n : ℕ} (y : Fin (n + 1) → ℝ) :
    Tendsto (fun τ : ℝ ↦ τ * Finset.univ.logSumExp (fun i ↦ y i / τ))
      (𝓝[>] 0) (𝓝 (Finset.univ.sup' Finset.univ_nonempty y)) :=
  tendsto_mul_logSumExp_div_nhdsGT_zero y

/-- **Left-hand perspective limit of Log-Sum-Exp**:
$\lim_{\tau \to 0^-} \tau\,\mathrm{logSumExp}(y/\tau) = \min_{i \in \iota} y_i$. -/
theorem tendsto_mul_logSumExp_div_nhdsLT_zero [Nonempty ι] (y : ι → ℝ) :
    Tendsto (fun τ : ℝ ↦ τ * Finset.univ.logSumExp (fun i ↦ y i / τ))
      (𝓝[<] 0) (𝓝 (Finset.univ.inf' Finset.univ_nonempty y)) := by
  set m := Finset.univ.inf' Finset.univ_nonempty y
  have hcont : Continuous (fun τ : ℝ ↦ m + τ * Real.log (Fintype.card ι)) := by fun_prop
  have h0 : Tendsto (fun τ : ℝ ↦ m + τ * Real.log (Fintype.card ι)) (𝓝 0) (𝓝 m) := by
    simpa using hcont.tendsto 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h0.mono_left nhdsWithin_le_nhds)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact inf'_add_mul_log_card_le_mul_logSumExp_div_of_lt_zero y hτ
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact mul_logSumExp_div_le_inf'_of_lt_zero y hτ

/-- **Non-existence of the two-sided punctured perspective limit for non-constant vectors**:
whenever $\max_{i \in \iota} y_i \ne \min_{i \in \iota} y_i$, the punctured limit
$\lim_{\tau \to 0, \tau \ne 0} \tau\,\mathrm{logSumExp}(y/\tau)$ does not converge to any $L$. -/
theorem not_tendsto_mul_logSumExp_div_nhdsNE_zero_of_ne [Nonempty ι] {y : ι → ℝ}
    (hne : Finset.univ.sup' Finset.univ_nonempty y ≠
      Finset.univ.inf' Finset.univ_nonempty y) (L : ℝ) :
    ¬ Tendsto (fun τ : ℝ ↦ τ * Finset.univ.logSumExp (fun i ↦ y i / τ)) (𝓝[≠] 0) (𝓝 L) := by
  intro hlim
  have hgt : Tendsto (fun τ : ℝ ↦ τ * Finset.univ.logSumExp (fun i ↦ y i / τ))
      (𝓝[>] 0) (𝓝 L) :=
    hlim.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)
  have hlt : Tendsto (fun τ : ℝ ↦ τ * Finset.univ.logSumExp (fun i ↦ y i / τ))
      (𝓝[<] 0) (𝓝 L) :=
    hlim.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_lt h)
  have hM := tendsto_nhds_unique (tendsto_mul_logSumExp_div_nhdsGT_zero y) hgt
  have hm := tendsto_nhds_unique (tendsto_mul_logSumExp_div_nhdsLT_zero y) hlt
  exact hne (hM.trans hm.symm)

/-- **Necessary and sufficient condition for two-sided punctured convergence to $L$**: on a
nonempty finite index type $\iota$, $\tau\,\mathrm{logSumExp}(y/\tau) \to L$ as $\tau \to 0$
($\tau \ne 0$) if and only if $y_i = L$ for every $i \in \iota$. -/
theorem tendsto_mul_logSumExp_div_nhdsNE_zero_iff [Nonempty ι] (y : ι → ℝ) (L : ℝ) :
    Tendsto (fun τ : ℝ ↦ τ * Finset.univ.logSumExp (fun i ↦ y i / τ)) (𝓝[≠] 0) (𝓝 L) ↔
      ∀ i : ι, y i = L := by
  refine ⟨fun hlim i ↦ ?_, fun hconst ↦ ?_⟩
  · have hgt : Tendsto (fun τ : ℝ ↦ τ * Finset.univ.logSumExp (fun j ↦ y j / τ))
        (𝓝[>] 0) (𝓝 L) :=
      hlim.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)
    have hlt : Tendsto (fun τ : ℝ ↦ τ * Finset.univ.logSumExp (fun j ↦ y j / τ))
        (𝓝[<] 0) (𝓝 L) :=
      hlim.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_lt h)
    have hM := tendsto_nhds_unique (tendsto_mul_logSumExp_div_nhdsGT_zero y) hgt
    have hm := tendsto_nhds_unique (tendsto_mul_logSumExp_div_nhdsLT_zero y) hlt
    exact le_antisymm ((Finset.le_sup' y (Finset.mem_univ i)).trans_eq hM)
      (hm.symm.trans_le (Finset.inf'_le y (Finset.mem_univ i)))
  · have hcont : Continuous (fun τ : ℝ ↦ L + τ * Real.log (Fintype.card ι)) := by fun_prop
    have h0 : Tendsto (fun τ : ℝ ↦ L + τ * Real.log (Fintype.card ι)) (𝓝[≠] 0) (𝓝 L) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hy : (fun i : ι ↦ y i / τ) = fun _ : ι ↦ L / τ := funext fun i ↦ by rw [hconst i]
    rw [Set.mem_compl_singleton_iff] at hτ
    rw [hy, Finset.logSumExp_const Finset.univ_nonempty, Finset.card_univ, mul_add,
      mul_div_cancel₀ L hτ]

/-- **Existence characterization of the two-sided punctured perspective limit**: the punctured
limit $\lim_{\tau \to 0, \tau \ne 0} \tau\,\mathrm{logSumExp}(y/\tau)$ exists in $\mathbb{R}$ if
and only if $\max_{i \in \iota} y_i = \min_{i \in \iota} y_i$. -/
theorem exists_tendsto_mul_logSumExp_div_nhdsNE_zero_iff [Nonempty ι] (y : ι → ℝ) :
    (∃ L : ℝ, Tendsto (fun τ : ℝ ↦ τ * Finset.univ.logSumExp (fun i ↦ y i / τ))
        (𝓝[≠] 0) (𝓝 L)) ↔
      Finset.univ.sup' Finset.univ_nonempty y =
        Finset.univ.inf' Finset.univ_nonempty y := by
  refine ⟨fun ⟨L, hL⟩ ↦ ?_, fun heq ↦ ⟨Finset.univ.sup' Finset.univ_nonempty y, ?_⟩⟩
  · by_contra hne
    exact not_tendsto_mul_logSumExp_div_nhdsNE_zero_of_ne hne L hL
  · rw [tendsto_mul_logSumExp_div_nhdsNE_zero_iff]
    exact fun i ↦ le_antisymm (Finset.le_sup' y (Finset.mem_univ i))
      (heq.trans_le (Finset.inf'_le y (Finset.mem_univ i)))

/-- **Concrete `Fin 2` counterexample for the two-sided punctured perspective limit**: for
$y = ![0, 1] : \mathrm{Fin}\,2 \to \mathbb{R}$, the right-hand limit is $1$, the left-hand limit
is $0$, and the two-sided punctured limit $\tau \to 0$ ($\tau \ne 0$) does not converge to $1$. -/
theorem not_tendsto_mul_logSumExp_div_nhdsNE_zero_fin_two :
    Tendsto (fun τ : ℝ ↦ τ * Finset.univ.logSumExp (fun i : Fin 2 ↦ (![0, 1] : Fin 2 → ℝ) i / τ))
        (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun τ : ℝ ↦
          τ * Finset.univ.logSumExp (fun i : Fin 2 ↦ (![0, 1] : Fin 2 → ℝ) i / τ))
        (𝓝[<] 0) (𝓝 0) ∧
      ¬ Tendsto (fun τ : ℝ ↦
          τ * Finset.univ.logSumExp (fun i : Fin 2 ↦ (![0, 1] : Fin 2 → ℝ) i / τ))
        (𝓝[≠] 0) (𝓝 1) := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty (![0, 1] : Fin 2 → ℝ) = 1 := by
    refine le_antisymm ?_ (Finset.le_sup' (f := (![0, 1] : Fin 2 → ℝ)) (Finset.mem_univ 1))
    rw [Finset.sup'_le_iff]
    intro i _
    fin_cases i <;> norm_num
  have hinf : Finset.univ.inf' Finset.univ_nonempty (![0, 1] : Fin 2 → ℝ) = 0 := by
    refine le_antisymm (Finset.inf'_le (f := (![0, 1] : Fin 2 → ℝ)) (Finset.mem_univ 0)) ?_
    rw [Finset.le_inf'_iff]
    intro i _
    fin_cases i <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · convert tendsto_mul_logSumExp_div_nhdsGT_zero (![0, 1] : Fin 2 → ℝ) using 2
    exact hsup.symm
  · convert tendsto_mul_logSumExp_div_nhdsLT_zero (![0, 1] : Fin 2 → ℝ) using 2
    exact hinf.symm
  · exact not_tendsto_mul_logSumExp_div_nhdsNE_zero_of_ne (by rw [hsup, hinf]; norm_num) 1

end LogSumExp

/-! ### 2. Discrete Two-Stage Bayesian DRO SAA and Epigraphical LSE Reformulation -/

section DiscreteSAA

/-- The **discrete SAA second-stage KL-DRO dual objective**
$\lambda \epsilon + \lambda \ln \bigl(N_\xi^{-1} \sum_{j=1}^{N_\xi} \exp(y_j / \lambda)\bigr)$
for tolerance $\epsilon \in \mathbb{R}$, inner-sample loss vector $y : \mathrm{Fin}\,N_\xi \to
\mathbb{R}$, and dual multiplier $\lambda \in \mathbb{R}$. -/
noncomputable def saaSecondStageObj (ε : ℝ) {N_ξ : ℕ} (y : Fin N_ξ → ℝ) (lam : ℝ) : ℝ :=
  lam * ε + lam * Real.log ((N_ξ : ℝ)⁻¹ * ∑ j : Fin N_ξ, Real.exp (y j / lam))

/-- Definitional unfolding of `saaSecondStageObj` as a function of the dual multiplier. -/
theorem saaSecondStageObj_def (ε : ℝ) {N_ξ : ℕ} (y : Fin N_ξ → ℝ) :
    saaSecondStageObj ε y =
      fun lam ↦ lam * ε + lam * Real.log ((N_ξ : ℝ)⁻¹ * ∑ j : Fin N_ξ, Real.exp (y j / lam)) := by
  rfl

@[simp, grind =]
theorem saaSecondStageObj_apply (ε : ℝ) {N_ξ : ℕ} (y : Fin N_ξ → ℝ) (lam : ℝ) :
    saaSecondStageObj ε y lam =
      lam * ε + lam * Real.log ((N_ξ : ℝ)⁻¹ * ∑ j : Fin N_ξ, Real.exp (y j / lam)) := by
  rfl

/-- **Identification of `saaSecondStageObj` with `klDualObj` on the empirical measure**: on a
measurable space with measurable singletons, evaluating `klDualObj` at the empirical measure
$N_\xi^{-1} \sum_{j=1}^{N_\xi} \delta_{\xi_j}$ yields `saaSecondStageObj`. -/
theorem saaSecondStageObj_eq_klDualObj_empirical {Ξ : Type*} [MeasurableSpace Ξ]
    [MeasurableSingletonClass Ξ] {N_ξ : ℕ} [NeZero N_ξ] (ε : ℝ) (ξ : Fin N_ξ → Ξ)
    (L : Ξ → ℝ) (lam : ℝ) :
    saaSecondStageObj ε (fun j ↦ L (ξ j)) lam =
      klDualObj ((N_ξ : ℝ≥0∞)⁻¹ • ∑ j : Fin N_ξ, Measure.dirac (ξ j)) ε L lam := by
  rw [klDualObj_apply, saaSecondStageObj_apply]
  have hc : ∀ _ : Fin N_ξ, (N_ξ : ℝ≥0∞)⁻¹ ≠ ∞ :=
    fun _ ↦ ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne N_ξ))
  have hmeas_eq : ((N_ξ : ℝ≥0∞)⁻¹ • ∑ j : Fin N_ξ, Measure.dirac (ξ j)) =
      Measure.sum (fun j : Fin N_ξ ↦ (N_ξ : ℝ≥0∞)⁻¹ • Measure.dirac (ξ j)) := by
    rw [Measure.sum_fintype, Finset.smul_sum]
  rw [hmeas_eq, integral_sum_dirac hc, tsum_fintype]
  simp [smul_eq_mul, Finset.mul_sum]

/-- **Log-ratio and `Finset.logSumExp` decomposition of `saaSecondStageObj`**: for $N_\xi > 0$,
$\mathrm{saaSecondStageObj}\,\epsilon\,y\,\lambda =
\lambda \epsilon - \lambda \ln N_\xi + \lambda\,\mathrm{logSumExp}(y / \lambda)$. -/
theorem saaSecondStageObj_eq_sub_log_add_mul_logSumExp {N_ξ : ℕ} [NeZero N_ξ]
    (ε : ℝ) (y : Fin N_ξ → ℝ) (lam : ℝ) :
    saaSecondStageObj ε y lam =
      lam * ε - lam * Real.log (N_ξ : ℝ) + lam * Finset.univ.logSumExp (fun j ↦ y j / lam) := by
  have hN : (0 : ℝ) < N_ξ := Nat.cast_pos.mpr (NeZero.pos N_ξ)
  have hsum_pos : 0 < ∑ j : Fin N_ξ, Real.exp (y j / lam) :=
    Finset.sum_exp_pos Finset.univ_nonempty (fun j ↦ y j / lam)
  rw [saaSecondStageObj_apply, Finset.logSumExp_def,
    Real.log_mul (inv_ne_zero hN.ne') hsum_pos.ne', Real.log_inv]
  ring

/-- **Jensen lower bound for `saaSecondStageObj`**: for $N_\xi > 0$ and $\lambda > 0$,
$\lambda \epsilon + N_\xi^{-1} \sum_{j=1}^{N_\xi} y_j \le
\mathrm{saaSecondStageObj}\,\epsilon\,y\,\lambda$. -/
theorem mul_add_mean_le_saaSecondStageObj {N_ξ : ℕ} [NeZero N_ξ] (ε : ℝ) (y : Fin N_ξ → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    lam * ε + (N_ξ : ℝ)⁻¹ * ∑ j : Fin N_ξ, y j ≤ saaSecondStageObj ε y lam := by
  set μ := (N_ξ : ℝ)⁻¹ * ∑ j : Fin N_ξ, y j
  have hN : (0 : ℝ) < N_ξ := Nat.cast_pos.mpr (NeZero.pos N_ξ)
  have hsum_y : (∑ j : Fin N_ξ, y j) = (N_ξ : ℝ) * μ := by simp [μ, mul_inv_cancel_left₀ hN.ne']
  have hlin : (N_ξ : ℝ) ≤ Real.exp (-μ / lam) * ∑ j : Fin N_ξ, Real.exp (y j / lam) := by
    calc (N_ξ : ℝ)
        = ∑ j : Fin N_ξ, (1 + (y j - μ) / lam) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_y, sub_self, zero_div,
            add_zero]
      _ ≤ ∑ j : Fin N_ξ, Real.exp ((y j - μ) / lam) :=
          Finset.sum_le_sum fun j _ ↦ add_comm (1 : ℝ) _ ▸ Real.add_one_le_exp _
      _ = Real.exp (-μ / lam) * ∑ j : Fin N_ξ, Real.exp (y j / lam) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [← Real.exp_add]; ring_nf
  have hexp : Real.exp (μ / lam) ≤ (N_ξ : ℝ)⁻¹ * ∑ j : Fin N_ξ, Real.exp (y j / lam) := by
    have hmul := mul_le_mul_of_nonneg_left hlin
      (mul_nonneg (inv_nonneg.mpr hN.le) (Real.exp_pos (μ / lam)).le)
    have hL : (N_ξ : ℝ)⁻¹ * Real.exp (μ / lam) * (N_ξ : ℝ) = Real.exp (μ / lam) := by
      field_simp [hN.ne']
    have hR : (N_ξ : ℝ)⁻¹ * Real.exp (μ / lam) *
        (Real.exp (-μ / lam) * ∑ j : Fin N_ξ, Real.exp (y j / lam)) =
        (N_ξ : ℝ)⁻¹ * ∑ j : Fin N_ξ, Real.exp (y j / lam) := by
      rw [show (N_ξ : ℝ)⁻¹ * Real.exp (μ / lam) *
          (Real.exp (-μ / lam) * ∑ j : Fin N_ξ, Real.exp (y j / lam)) =
        (N_ξ : ℝ)⁻¹ * (Real.exp (μ / lam) * Real.exp (-μ / lam)) *
          ∑ j : Fin N_ξ, Real.exp (y j / lam) by ring,
        ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, mul_one]
    rwa [hL, hR] at hmul
  have hlog : μ / lam ≤ Real.log ((N_ξ : ℝ)⁻¹ * ∑ j : Fin N_ξ, Real.exp (y j / lam)) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (μ / lam)) hexp
  have hμ : μ ≤ lam * Real.log ((N_ξ : ℝ)⁻¹ * ∑ j : Fin N_ξ, Real.exp (y j / lam)) := by
    simpa only [mul_div_cancel₀ μ hlam.ne'] using mul_le_mul_of_nonneg_left hlog hlam.le
  rw [saaSecondStageObj_apply]
  linarith

/-- For $\epsilon \ge 0$, $N_\xi > 0$, and $\lambda > 0$, `saaSecondStageObj ε y lam` bounds the
sample mean $N_\xi^{-1} \sum_{j=1}^{N_\xi} y_j$ from above. -/
theorem mean_le_saaSecondStageObj {N_ξ : ℕ} [NeZero N_ξ] {ε : ℝ} (hε : 0 ≤ ε)
    (y : Fin N_ξ → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (N_ξ : ℝ)⁻¹ * ∑ j : Fin N_ξ, y j ≤ saaSecondStageObj ε y lam :=
  (le_add_of_nonneg_left (mul_nonneg hlam.le hε)).trans
    (mul_add_mean_le_saaSecondStageObj ε y hlam)

/-- For $\epsilon \ge 0$ and $N_\xi > 0$, the image of $(0, \infty)$ under `saaSecondStageObj ε y`
is bounded below by the sample mean $N_\xi^{-1} \sum_{j=1}^{N_\xi} y_j$. -/
theorem bddBelow_saaSecondStageObj_Ioi {N_ξ : ℕ} [NeZero N_ξ] {ε : ℝ} (hε : 0 ≤ ε)
    (y : Fin N_ξ → ℝ) :
    BddBelow (saaSecondStageObj ε y '' Set.Ioi 0) :=
  ⟨(N_ξ : ℝ)⁻¹ * ∑ j : Fin N_ξ, y j, fun _ ⟨_, hlam, hy⟩ ↦
    hy ▸ mean_le_saaSecondStageObj hε y hlam⟩

/-- Upper bound for `saaSecondStageObj` when $N_\xi > 0$ and $\lambda > 0$:
$\mathrm{saaSecondStageObj}\,\epsilon\,y\,\lambda \le \lambda \epsilon + \max_j y_j$. -/
theorem saaSecondStageObj_le_mul_add_sup' {N_ξ : ℕ} [NeZero N_ξ] (ε : ℝ) (y : Fin N_ξ → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    saaSecondStageObj ε y lam ≤ lam * ε + Finset.univ.sup' Finset.univ_nonempty y := by
  have hlse := mul_logSumExp_div_le_sup'_add_mul_log_card y hlam
  rw [Fintype.card_fin] at hlse
  rw [saaSecondStageObj_eq_sub_log_add_mul_logSumExp]
  linarith

/-- As $\lambda \to 0^+$, `saaSecondStageObj ε y lam` converges to $\max_j y_j$. -/
theorem tendsto_saaSecondStageObj_nhdsGT_zero {N_ξ : ℕ} [NeZero N_ξ] (ε : ℝ)
    (y : Fin N_ξ → ℝ) :
    Tendsto (saaSecondStageObj ε y) (𝓝[>] 0)
      (𝓝 (Finset.univ.sup' Finset.univ_nonempty y)) := by
  have hlin_cont : Continuous (fun lam : ℝ ↦ lam * ε - lam * Real.log (N_ξ : ℝ)) := by fun_prop
  have hlin : Tendsto (fun lam : ℝ ↦ lam * ε - lam * Real.log (N_ξ : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hlin_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsum := hlin.add (tendsto_mul_logSumExp_div_nhdsGT_zero y)
  rw [zero_add] at hsum
  exact hsum.congr fun lam ↦ (saaSecondStageObj_eq_sub_log_add_mul_logSumExp ε y lam).symm

/-- **Epigraphical reformulation of `saaSecondStageObj`**: for $N_\xi > 0$ and $\lambda > 0$,
minimizing $\lambda \epsilon - \lambda \ln N_\xi + \lambda\,\mathrm{logSumExp}(t / \lambda)$ over
epigraphical vectors $t : \mathrm{Fin}\,N_\xi \to \mathbb{R}$ satisfying $y_j \le t_j$ for all $j$
recovers `saaSecondStageObj ε y lam` (attained at $t = y$). -/
theorem sInf_epigraph_logSumExp_eq_saaSecondStageObj {N_ξ : ℕ} [NeZero N_ξ] (ε : ℝ)
    (y : Fin N_ξ → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    sInf ((fun t : Fin N_ξ → ℝ ↦
        lam * ε - lam * Real.log (N_ξ : ℝ) + lam * Finset.univ.logSumExp (fun j ↦ t j / lam)) ''
      {t : Fin N_ξ → ℝ | ∀ j, y j ≤ t j}) = saaSecondStageObj ε y lam := by
  set φ : (Fin N_ξ → ℝ) → ℝ := fun t ↦
    lam * ε - lam * Real.log (N_ξ : ℝ) + lam * Finset.univ.logSumExp (fun j ↦ t j / lam)
  set S : Set (Fin N_ξ → ℝ) := {t | ∀ j, y j ≤ t j}
  have hy_mem : y ∈ S := fun _ ↦ le_rfl
  have hlb : ∀ t ∈ S, φ y ≤ φ t := fun t ht ↦ by
    have hmono := Finset.logSumExp_mono (ι := Fin N_ξ) Finset.univ_nonempty fun j _ ↦
      div_le_div_of_nonneg_right (ht j) hlam.le
    dsimp only [φ]
    linarith [mul_le_mul_of_nonneg_left hmono hlam.le]
  have hbdd : BddBelow (φ '' S) := ⟨φ y, fun _ ⟨t, ht, hφt⟩ ↦ hφt ▸ hlb t ht⟩
  exact (le_antisymm (csInf_le hbdd ⟨y, hy_mem, rfl⟩)
    (le_csInf ⟨φ y, y, hy_mem, rfl⟩ fun _ ⟨t, ht, hφt⟩ ↦ hφt ▸ hlb t ht)).trans
    (saaSecondStageObj_eq_sub_log_add_mul_logSumExp ε y lam).symm

/-- **Finite-sample expectation-minimization interchange**: for $N_\theta > 0$ and any family of
functions $g : \mathrm{Fin}\,N_\theta \to \mathbb{R} \to \mathbb{R}$ each bounded below on
$(0, \infty)$, the outer average of pointwise infima equals the joint infimum of the average over
multiplier vectors $\lambda : \mathrm{Fin}\,N_\theta \to \mathbb{R}$ with $\lambda_i > 0$. -/
theorem avg_sInf_Ioi_eq_sInf_avg {N_θ : ℕ} [NeZero N_θ] (g : Fin N_θ → ℝ → ℝ)
    (hbdd : ∀ i : Fin N_θ, BddBelow (g i '' Set.Ioi 0)) :
    (N_θ : ℝ)⁻¹ * (∑ i : Fin N_θ, sInf (g i '' Set.Ioi 0)) =
      sInf ((fun lam : Fin N_θ → ℝ ↦ (N_θ : ℝ)⁻¹ * ∑ i : Fin N_θ, g i (lam i)) ''
        {lam : Fin N_θ → ℝ | ∀ i, 0 < lam i}) := by
  set LHS := (N_θ : ℝ)⁻¹ * ∑ i : Fin N_θ, sInf (g i '' Set.Ioi 0)
  set Φ : (Fin N_θ → ℝ) → ℝ := fun lam ↦ (N_θ : ℝ)⁻¹ * ∑ i : Fin N_θ, g i (lam i)
  set Ω : Set (Fin N_θ → ℝ) := {lam | ∀ i, 0 < lam i}
  have hN : (0 : ℝ) < N_θ := Nat.cast_pos.mpr (NeZero.pos N_θ)
  have hΩ_ne : Ω.Nonempty := ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩
  have hlb : ∀ lam ∈ Ω, LHS ≤ Φ lam := fun lam hlam ↦
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ csInf_le (hbdd i) ⟨lam i, hlam i, rfl⟩)
      (inv_nonneg.mpr hN.le)
  have hbdd_Φ : BddBelow (Φ '' Ω) := ⟨LHS, fun _ ⟨lam, hlam, hΦ⟩ ↦ hΦ ▸ hlb lam hlam⟩
  refine le_antisymm (le_csInf (hΩ_ne.image Φ) fun _ ⟨lam, hlam, hΦ⟩ ↦ hΦ ▸ hlb lam hlam)
    (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
  have hex : ∀ i : Fin N_θ, ∃ l : ℝ, 0 < l ∧ g i l < sInf (g i '' Set.Ioi 0) + δ := fun i ↦ by
    obtain ⟨_, ⟨l, hl, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
      (Set.nonempty_Ioi.image (g i)) (lt_add_of_pos_right (sInf (g i '' Set.Ioi 0)) hδ)
    exact ⟨l, hl, hlt⟩
  choose lam hlam_pos hlam_lt using hex
  have hsum_le : (∑ i : Fin N_θ, g i (lam i)) ≤
      (∑ i : Fin N_θ, sInf (g i '' Set.Ioi 0)) + (N_θ : ℝ) * δ :=
    (Finset.sum_le_sum fun i _ ↦ (hlam_lt i).le).trans_eq (by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul])
  have hΦ_le : Φ lam ≤ LHS + δ :=
    (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN.le)).trans_eq
      (by rw [mul_add, inv_mul_cancel_left₀ hN.ne'])
  exact (csInf_le hbdd_Φ ⟨lam, hlam_pos, rfl⟩).trans hΦ_le

/-- **Discrete BDRO SAA expectation-minimization interchange for a fixed decision $x$**: when
$\epsilon \ge 0$, $N_\theta > 0$, and $N_\xi > 0$, the outer sample average of the second-stage
SAA infima equals the joint infimum over $\lambda_1, \dots, \lambda_{N_\theta} > 0$. -/
theorem saaExpectedSecondStage_eq_sInf {X Ξ : Type*} {N_θ N_ξ : ℕ} [NeZero N_θ] [NeZero N_ξ]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Ξ → ℝ) (ξ : Fin N_θ → Fin N_ξ → Ξ) (x : X) :
    (N_θ : ℝ)⁻¹ * (∑ i : Fin N_θ,
        sInf (saaSecondStageObj ε (fun j ↦ f x (ξ i j)) '' Set.Ioi 0)) =
      sInf ((fun lam : Fin N_θ → ℝ ↦
          (N_θ : ℝ)⁻¹ * ∑ i : Fin N_θ, saaSecondStageObj ε (fun j ↦ f x (ξ i j)) (lam i)) ''
        {lam : Fin N_θ → ℝ | ∀ i, 0 < lam i}) :=
  avg_sInf_Ioi_eq_sInf_avg (fun i ↦ saaSecondStageObj ε (fun j ↦ f x (ξ i j)))
    (fun i ↦ bddBelow_saaSecondStageObj_Ioi hε (fun j ↦ f x (ξ i j)))

/-- **Joint two-stage discrete SAA minimization over decisions and dual multipliers**: for a
nonempty feasible decision set $\mathcal{X}$, $\epsilon \ge 0$, $N_\theta > 0$, and $N_\xi > 0$,
minimizing the outer-sample average of second-stage SAA values over $x \in \mathcal{X}$ equals the
joint infimum over $(x, \lambda)$ with $x \in \mathcal{X}$ and $\lambda_i > 0$. -/
theorem sInf_saaFirstStage_eq_joint_sInf {X Ξ : Type*} {N_θ N_ξ : ℕ} [NeZero N_θ] [NeZero N_ξ]
    {cX : Set X} (hcX : cX.Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    (f : X → Ξ → ℝ) (ξ : Fin N_θ → Fin N_ξ → Ξ)
    (hbdd : BddBelow ((fun p : X × (Fin N_θ → ℝ) ↦
        (N_θ : ℝ)⁻¹ * ∑ i : Fin N_θ, saaSecondStageObj ε (fun j ↦ f p.1 (ξ i j)) (p.2 i)) ''
      {p | p.1 ∈ cX ∧ ∀ i, 0 < p.2 i})) :
    sInf ((fun x : X ↦ (N_θ : ℝ)⁻¹ * ∑ i : Fin N_θ,
        sInf (saaSecondStageObj ε (fun j ↦ f x (ξ i j)) '' Set.Ioi 0)) '' cX) =
      sInf ((fun p : X × (Fin N_θ → ℝ) ↦
          (N_θ : ℝ)⁻¹ * ∑ i : Fin N_θ, saaSecondStageObj ε (fun j ↦ f p.1 (ξ i j)) (p.2 i)) ''
        {p | p.1 ∈ cX ∧ ∀ i, 0 < p.2 i}) := by
  set G : X → ℝ := fun x ↦ (N_θ : ℝ)⁻¹ * ∑ i : Fin N_θ,
    sInf (saaSecondStageObj ε (fun j ↦ f x (ξ i j)) '' Set.Ioi 0)
  set F : X × (Fin N_θ → ℝ) → ℝ := fun p ↦
    (N_θ : ℝ)⁻¹ * ∑ i : Fin N_θ, saaSecondStageObj ε (fun j ↦ f p.1 (ξ i j)) (p.2 i)
  set S : Set (X × (Fin N_θ → ℝ)) := {p | p.1 ∈ cX ∧ ∀ i, 0 < p.2 i}
  have ⟨m₀, hm₀⟩ := hbdd
  obtain ⟨x₀, hx₀⟩ := hcX
  have hS_ne : S.Nonempty := ⟨(x₀, fun _ ↦ 1), hx₀, fun _ ↦ zero_lt_one⟩
  have hcX' : cX.Nonempty := ⟨x₀, hx₀⟩
  have hG_eq : ∀ x : X,
      G x = sInf ((fun lam : Fin N_θ → ℝ ↦ F (x, lam)) '' {lam | ∀ i, 0 < lam i}) :=
    fun x ↦ saaExpectedSecondStage_eq_sInf hε f ξ x
  have hbdd_G : BddBelow (G '' cX) := by
    refine ⟨m₀, fun _ ⟨x, hx, hGx⟩ ↦ hGx ▸ (hG_eq x ▸ le_csInf
      ⟨F (x, fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ zero_lt_one), rfl⟩ ?_)⟩
    rintro _ ⟨lam, hlam, rfl⟩
    exact hm₀ ⟨(x, lam), ⟨hx, hlam⟩, rfl⟩
  refine le_antisymm (le_csInf (hS_ne.image F) ?_) (le_csInf (hcX'.image G) ?_)
  · rintro _ ⟨⟨x, lam⟩, ⟨hx, hlam⟩, rfl⟩
    refine (csInf_le hbdd_G ⟨x, hx, rfl⟩).trans ?_
    rw [hG_eq x]
    exact csInf_le ⟨m₀, fun _ ⟨l, hl, hFl⟩ ↦ hFl ▸ hm₀ ⟨(x, l), ⟨hx, hl⟩, rfl⟩⟩ ⟨lam, hlam, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hG_eq x]
    exact csInf_le_csInf hbdd ⟨F (x, fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ zero_lt_one), rfl⟩
      fun _ ⟨lam, hlam, hFl⟩ ↦ ⟨(x, lam), ⟨hx, hlam⟩, hFl⟩

/-- **Full joint epigraphical LSE reformulation of discrete two-stage BDRO**: for a nonempty
feasible decision set $\mathcal{X}$, $\epsilon \ge 0$, $N_\theta > 0$, and $N_\xi > 0$, minimizing
the two-stage discrete SAA objective over $x \in \mathcal{X}$ equals the joint infimum over
$(x, \lambda, t)$ of
$N_\theta^{-1} \sum_{i=1}^{N_\theta} \bigl(\lambda_i \epsilon - \lambda_i \ln N_\xi +
\lambda_i\,\mathrm{logSumExp}(t_i / \lambda_i)\bigr)$ subject to $x \in \mathcal{X}$,
$\lambda_i > 0$, and $f(x, \xi^{(i)}_j) \le t_{ij}$. -/
theorem sInf_saaFirstStage_eq_epigraph_sInf {X Ξ : Type*} {N_θ N_ξ : ℕ}
    [NeZero N_θ] [NeZero N_ξ] {cX : Set X} (hcX : cX.Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    (f : X → Ξ → ℝ) (ξ : Fin N_θ → Fin N_ξ → Ξ)
    (hbdd : BddBelow ((fun p : X × (Fin N_θ → ℝ) ↦
        (N_θ : ℝ)⁻¹ * ∑ i : Fin N_θ, saaSecondStageObj ε (fun j ↦ f p.1 (ξ i j)) (p.2 i)) ''
      {p | p.1 ∈ cX ∧ ∀ i, 0 < p.2 i})) :
    sInf ((fun x : X ↦ (N_θ : ℝ)⁻¹ * ∑ i : Fin N_θ,
        sInf (saaSecondStageObj ε (fun j ↦ f x (ξ i j)) '' Set.Ioi 0)) '' cX) =
      sInf ((fun q : X × (Fin N_θ → ℝ) × (Fin N_θ → Fin N_ξ → ℝ) ↦
          (N_θ : ℝ)⁻¹ * ∑ i : Fin N_θ,
            (q.2.1 i * ε - q.2.1 i * Real.log (N_ξ : ℝ) +
              q.2.1 i * Finset.univ.logSumExp (fun j ↦ q.2.2 i j / q.2.1 i))) ''
        {q | q.1 ∈ cX ∧ (∀ i, 0 < q.2.1 i) ∧ ∀ i j, f q.1 (ξ i j) ≤ q.2.2 i j}) := by
  rw [sInf_saaFirstStage_eq_joint_sInf hcX hε f ξ hbdd]
  set F : X × (Fin N_θ → ℝ) → ℝ := fun p ↦
    (N_θ : ℝ)⁻¹ * ∑ i : Fin N_θ, saaSecondStageObj ε (fun j ↦ f p.1 (ξ i j)) (p.2 i)
  set S : Set (X × (Fin N_θ → ℝ)) := {p | p.1 ∈ cX ∧ ∀ i, 0 < p.2 i}
  set E : X × (Fin N_θ → ℝ) × (Fin N_θ → Fin N_ξ → ℝ) → ℝ := fun q ↦
    (N_θ : ℝ)⁻¹ * ∑ i : Fin N_θ,
      (q.2.1 i * ε - q.2.1 i * Real.log (N_ξ : ℝ) +
        q.2.1 i * Finset.univ.logSumExp (fun j ↦ q.2.2 i j / q.2.1 i))
  set T : Set (X × (Fin N_θ → ℝ) × (Fin N_θ → Fin N_ξ → ℝ)) :=
    {q | q.1 ∈ cX ∧ (∀ i, 0 < q.2.1 i) ∧ ∀ i j, f q.1 (ξ i j) ≤ q.2.2 i j}
  have hN : (0 : ℝ) < N_θ := Nat.cast_pos.mpr (NeZero.pos N_θ)
  have ⟨m₀, hm₀⟩ := hbdd
  obtain ⟨x₀, hx₀⟩ := hcX
  have hS_ne : S.Nonempty := ⟨(x₀, fun _ ↦ 1), hx₀, fun _ ↦ zero_lt_one⟩
  have hT_ne : T.Nonempty :=
    ⟨(x₀, (fun _ ↦ 1), fun i j ↦ f x₀ (ξ i j)), hx₀, (fun _ ↦ zero_lt_one), fun _ _ ↦ le_rfl⟩
  have hFE : ∀ q ∈ T, F (q.1, q.2.1) ≤ E q := by
    rintro ⟨x, lam, t⟩ ⟨_, hlam, hft⟩
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hN.le)
    rw [saaSecondStageObj_eq_sub_log_add_mul_logSumExp]
    have hmono := Finset.logSumExp_mono (ι := Fin N_ξ) Finset.univ_nonempty fun j _ ↦
      div_le_div_of_nonneg_right (hft i j) (hlam i).le
    linarith [mul_le_mul_of_nonneg_left hmono (hlam i).le]
  have hbdd_E : BddBelow (E '' T) :=
    ⟨m₀, fun _ ⟨q, hq, hEq⟩ ↦ hEq ▸ (hm₀ ⟨(q.1, q.2.1), ⟨hq.1, hq.2.1⟩, rfl⟩).trans (hFE q hq)⟩
  refine le_antisymm (le_csInf (hT_ne.image E) fun _ ⟨q, hq, hEq⟩ ↦
    hEq ▸ (csInf_le hbdd ⟨(q.1, q.2.1), ⟨hq.1, hq.2.1⟩, rfl⟩).trans (hFE q hq))
    (le_csInf (hS_ne.image F) ?_)
  rintro _ ⟨⟨x, lam⟩, ⟨hx, hlam⟩, rfl⟩
  let q₀ : X × (Fin N_θ → ℝ) × (Fin N_θ → Fin N_ξ → ℝ) := (x, lam, fun i j ↦ f x (ξ i j))
  have heq : E q₀ = F (x, lam) := by
    dsimp only [E, F, q₀]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦
      (saaSecondStageObj_eq_sub_log_add_mul_logSumExp ε (fun j ↦ f x (ξ i j)) (lam i)).symm)
  exact heq ▸ csInf_le hbdd_E ⟨q₀, ⟨hx, hlam, fun _ _ ↦ le_rfl⟩, rfl⟩

/-- **Closed-form Gaussian MGF second-stage minimization**: for $\epsilon \ge 0$, mean term
$m \in \mathbb{R}$, and variance $v \ge 0$,
$\inf_{\lambda > 0} \bigl(\lambda \epsilon + m + \frac{v}{2\lambda}\bigr) =
m + \sqrt{2\epsilon}\,\sqrt{v}$. -/
theorem sInf_mul_add_div_two_eq {ε : ℝ} (hε : 0 ≤ ε) (m : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    sInf ((fun lam : ℝ ↦ lam * ε + m + v / (2 * lam)) '' Set.Ioi 0) =
      m + Real.sqrt (2 * ε) * Real.sqrt v := by
  set g : ℝ → ℝ := fun lam ↦ lam * ε + m + v / (2 * lam)
  have hident : ∀ {lam : ℝ}, lam ≠ 0 →
      g lam - (m + Real.sqrt (2 * ε) * Real.sqrt v) =
        (lam * Real.sqrt (2 * ε) - Real.sqrt v) ^ 2 / (2 * lam) := by
    intro lam hlam
    have hsq : (lam * Real.sqrt (2 * ε) - Real.sqrt v) ^ 2 =
        lam ^ 2 * (2 * ε) - 2 * lam * (Real.sqrt (2 * ε) * Real.sqrt v) + v := by
      rw [sub_sq, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * ε), Real.sq_sqrt hv]
      ring
    dsimp only [g]
    rw [hsq]
    field_simp [hlam]
    ring
  have hlb : ∀ lam : ℝ, 0 < lam → m + Real.sqrt (2 * ε) * Real.sqrt v ≤ g lam := fun lam hlam ↦ by
    have hnn : 0 ≤ (lam * Real.sqrt (2 * ε) - Real.sqrt v) ^ 2 / (2 * lam) :=
      div_nonneg (sq_nonneg _) (by positivity)
    linarith [hident hlam.ne']
  have hbdd : BddBelow (g '' Set.Ioi 0) :=
    ⟨m + Real.sqrt (2 * ε) * Real.sqrt v, fun _ ⟨lam, hlam, hg⟩ ↦ hg ▸ hlb lam hlam⟩
  refine le_antisymm ?_ (le_csInf (Set.nonempty_Ioi.image g)
    fun _ ⟨lam, hlam, hg⟩ ↦ hg ▸ hlb lam hlam)
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · simp only [mul_zero, Real.sqrt_zero, zero_mul, add_zero]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let lam₀ : ℝ := max 1 (v / (2 * δ) + 1)
    have hlam₀ : 0 < lam₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hv_le : v / (2 * lam₀) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      have hgt : v / (2 * δ) < lam₀ := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
      linarith [(div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp hgt]
    exact (csInf_le hbdd ⟨lam₀, hlam₀, rfl⟩).trans (by dsimp only [g]; linarith)
  · rcases eq_or_lt_of_le hv with rfl | hv_pos
    · simp only [Real.sqrt_zero, mul_zero, add_zero]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hlam₀ : 0 < δ / (2 * ε) := div_pos hδ (by positivity)
      have hle : g (δ / (2 * ε)) ≤ m + δ := by
        dsimp only [g]
        have : δ / (2 * ε) * ε = δ / 2 := by field_simp [hε_pos.ne']
        rw [zero_div, add_zero, this]
        linarith
      exact (csInf_le hbdd ⟨δ / (2 * ε), hlam₀, rfl⟩).trans hle
    · let lam_star : ℝ := Real.sqrt v / Real.sqrt (2 * ε)
      have hs2 : 0 < Real.sqrt (2 * ε) := Real.sqrt_pos.mpr (by positivity)
      have hlam_pos : 0 < lam_star := div_pos (Real.sqrt_pos.mpr hv_pos) hs2
      have hval : g lam_star = m + Real.sqrt (2 * ε) * Real.sqrt v := by
        have hsub : lam_star * Real.sqrt (2 * ε) - Real.sqrt v = 0 := by
          dsimp only [lam_star]
          rw [div_mul_cancel₀ _ hs2.ne', sub_self]
        have := hident hlam_pos.ne'
        rw [hsub, zero_pow two_ne_zero, zero_div] at this
        linarith
      exact hval ▸ csInf_le hbdd ⟨lam_star, hlam_pos, rfl⟩

/-- **Posterior expectation decomposition of the two-stage Gaussian linear BDRO dual**: for any
posterior measure $\rho$ and decision set $\mathcal{X}$ such that $\theta \mapsto \mu(\theta)(x)$
and $\theta \mapsto \sqrt{q(\theta, x)}$ are $\rho$-integrable for every $x \in \mathcal{X}$,
minimizing $\int_\Theta \bigl(\mu(\theta)(x) + \sqrt{2\epsilon}\,\sqrt{q(\theta, x)}\bigr)\,
d\rho(\theta)$ over $x \in \mathcal{X}$ decomposes into the sum of the posterior mean term and
$\sqrt{2\epsilon}$ times the posterior expectation of $\sqrt{q(\theta, x)}$. -/
theorem sInf_integral_linear_add_sqrt_two_eps_eq {Θ X : Type*} [MeasurableSpace Θ]
    (ρ : Measure Θ) (cX : Set X) (ε : ℝ) (μ : Θ → X → ℝ) (q : Θ → X → ℝ)
    (hμ : ∀ x ∈ cX, Integrable (fun θ ↦ μ θ x) ρ)
    (hq : ∀ x ∈ cX, Integrable (fun θ ↦ Real.sqrt (q θ x)) ρ) :
    sInf ((fun x : X ↦ ∫ θ, (μ θ x + Real.sqrt (2 * ε) * Real.sqrt (q θ x)) ∂ρ) '' cX) =
      sInf ((fun x : X ↦ (∫ θ, μ θ x ∂ρ) +
        Real.sqrt (2 * ε) * ∫ θ, Real.sqrt (q θ x) ∂ρ) '' cX) := by
  congr 1
  ext y
  simp only [mem_image]
  refine exists_congr fun x ↦ and_congr_right fun hx ↦ ?_
  rw [integral_add (hμ x hx) ((hq x hx).const_mul (Real.sqrt (2 * ε))), integral_const_mul]

end DiscreteSAA

end Papers.arxiv_2411_16829
