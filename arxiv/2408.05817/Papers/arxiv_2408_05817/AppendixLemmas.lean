module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Han Huang, Venugopal V. Veeravalli,
   "High Probability Latency Sequential Change Detection over an Unknown Finite Horizon",
   arXiv:2408.05817 (v2), https://arxiv.org/abs/2408.05817v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2408_05817.Model

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# Appendix Lemmas and Divergence of Optimal Latency for Finite-Horizon QCD

This module formalizes the supporting lemmas for the asymptotic information-theoretic lower bound
on high-probability detection latency from Yu-Han Huang and Venugopal V. Veeravalli, *High
Probability Latency Quickest Change Detection over a Finite Horizon* (`arXiv:2408.05817v2`), in
standard Lean axioms:

1. Windowed false-alarm pigeonhole bounds (`exists_window_false_alarm_le_zero` and the
   positive-change-point variant `exists_window_false_alarm_le_pos`).
2. The shifted post-change observation filtration `postObsFiltration` and the submartingale
   property `submartingale_subMartingaleSeq` of the cumulative post-change likelihood ratio
   `subMartingaleSeq`.
3. The finite-horizon lower-bound inequality relating detection-delay tolerance
   $\delta_{\mathrm{D}}$, false-alarm tolerance $\delta_{\mathrm{F}}$, latency $d$, and upper
   constant $C$ (`delta_D_ge_one_sub_delta_F_sub_of_feasible` and
   `delta_D_ge_one_sub_delta_F_sub_optLatency`).
4. Divergence of the optimal latency $d^*(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}}) \to \infty$
   as $T \to \infty$ whenever $\delta_{\mathrm{F}} + \delta_{\mathrm{D}} < 1$
   (`tendsto_optLatency_atTop`).

## Main declarations

- Windowed false-alarm bounds:
  `Papers.arxiv_2408_05817.exists_window_false_alarm_le_zero` and
  `Papers.arxiv_2408_05817.exists_window_false_alarm_le_pos`.
- Shifted filtration and likelihood-ratio submartingale:
  `Papers.arxiv_2408_05817.postObsFiltration`,
  `Papers.arxiv_2408_05817.postObsFiltration_def`,
  `Papers.arxiv_2408_05817.postObsFiltration_apply`,
  `Papers.arxiv_2408_05817.sigmaFiniteFiltration_postObsFiltration`,
  `Papers.arxiv_2408_05817.subMartingaleSeq`,
  `Papers.arxiv_2408_05817.subMartingaleSeq_def`,
  `Papers.arxiv_2408_05817.subMartingaleSeq_apply`,
  `Papers.arxiv_2408_05817.subMartingaleSeq_nonneg`, and
  `Papers.arxiv_2408_05817.submartingale_subMartingaleSeq`.
- Finite-horizon latency inequality and divergence:
  `Papers.arxiv_2408_05817.delta_D_ge_one_sub_delta_F_sub_of_feasible`,
  `Papers.arxiv_2408_05817.delta_D_ge_one_sub_delta_F_sub_optLatency`, and
  `Papers.arxiv_2408_05817.tendsto_optLatency_atTop`.

## Source correspondence

- `\label{sec:lem2}` and `\label{lem:LowBoundFA}` (`arXiv:2408.05817v2`, Appendix B): existence
  of a low-false-alarm window $[\tilde{\nu}, \tilde{\nu} + d)$ of length $d$, formalized via
  `exists_window_false_alarm_le_zero` and `exists_window_false_alarm_le_pos`.
- `\label{sec:lem3}` and `\label{lem:sub_martin}` (`arXiv:2408.05817v2`, Appendix C): nonnegative
  submartingale property of $\prod_{i=\nu+1}^{\nu+m+1} (f_1(X_i) / f_0(X_i))$ under
  $\mathbb{P}_\nu$, formalized via `postObsFiltration`, `subMartingaleSeq`, and
  `submartingale_subMartingaleSeq`.
- `\label{eq:thm_1_sketch_4}` (`arXiv:2408.05817v2`, Section IV): finite-horizon lower-bound
  inequality on $\delta_{\mathrm{D}}$, formalized via
  `delta_D_ge_one_sub_delta_F_sub_of_feasible` and `delta_D_ge_one_sub_delta_F_sub_optLatency`.
- `\label{sec:lem4}` and `\label{lem:d_inf}` (`arXiv:2408.05817v2`, Appendix D): divergence
  $d^*(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}}) \to \infty$ as $T \to \infty$, formalized via
  `tendsto_optLatency_atTop`.

## Formalization Notes

1. In `\label{lem:LowBoundFA}` (`arXiv:2408.05817v2`, Appendix B), the lemma establishes the
   existence of $\tilde{\nu} \in \{0, \dots, T - d\}$ with
   $\mathbb{P}_\infty(\tilde{\nu} \le \tau < \tilde{\nu} + d) \le
   \delta_{\mathrm{F}} / \lfloor T / d \rfloor$,
   partitioning $[0, d\lfloor T / d \rfloor)$ into $\lfloor T / d \rfloor$ blocks starting at $0$.
   In Section IV, the proof invokes this lemma to obtain
   $\tilde{\nu} \in \{1, \dots, T - d^*\}$ (excluding $\tilde{\nu} = 0$, as change-points in
   `\label{eq:QCD}` are restricted to $\{1, \dots, T - d^*\}$) with the same denominator
   $\lfloor T / d^* \rfloor$. When $d^* > T / 2$ (for instance $T = 3, d^* = 2$),
   $\lfloor T / d^* \rfloor = 1$ and the sole block $[0, 2)$ starts at $\tilde{\nu} = 0$. For
   $2d \le T$ (so $\lfloor T / d \rfloor \ge 2$), restricting to the $\lfloor T / d \rfloor - 1$
   positive-start blocks $[di, d(i+1))$ for $i = 1, \dots, \lfloor T / d \rfloor - 1$ yields
   $\tilde{\nu} \in \{1, \dots, T - d\}$ with denominator $\lfloor T / d \rfloor - 1$
   (`exists_window_false_alarm_le_pos`), and replacing $\lfloor T / d \rfloor - 1$ by
   $(T - 2d) / d$ requires $2d < T$ so the denominator $T - 2d$ is strictly positive.
2. In `\label{lem:sub_martin}` (`arXiv:2408.05817v2`, Appendix C), the proof
   displays $\le$ instead of $\ge$ at
   $e^C \prod_{i=\nu+1}^{\nu+m-1} \frac{f_1(X_i)}{f_0(X_i)} \ge
   e^0 \prod_{i=\nu+1}^{\nu+m-1} \frac{f_1(X_i)}{f_0(X_i)}$;
   since $C \ge \mathrm{kl}(f_1; f_0) \ge 0$, the inequality direction is $\ge$, which yields the
   submartingale property.
3. In `\label{lem:d_inf}` (`arXiv:2408.05817v2`, Appendix D), assuming
   $d^*(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}})$ is bounded above by $\bar{d}$ as
   $T \to \infty$, the proof substitutes $\bar{d}$ for $d^*$ in $-e^{-d^*(c - C)}$, writing
   $-e^{-\bar{d}(c - C)}$, which goes in the opposite direction since $c > C$ and $d^* \le \bar{d}$.
   Using $d^* \ge 1$ gives $-e^{-d^*(c - C)} \ge -e^{-(c - C)}$ for all $T \ge 1$, from which
   letting $T \to \infty$ and then $c \to \infty$ yields $\delta_{\mathrm{D}} \ge 1 -
   \delta_{\mathrm{F}}$, contradicting $\delta_{\mathrm{F}} + \delta_{\mathrm{D}} < 1$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_05817

section WindowFalseAlarm

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma isFiniteMeasure_preChangeMeasure (lam : Measure 𝒳) (f₀ : 𝒳 → ℝ) :
    IsFiniteMeasure (preChangeMeasure lam f₀) := by
  rw [preChangeMeasure_def]
  by_cases hprob : ∀ _ : ℕ, IsProbabilityMeasure (preStepMeasure lam f₀)
  · let _ : ∀ _ : ℕ, IsProbabilityMeasure (preStepMeasure lam f₀) := hprob
    infer_instance
  · have hzero : Measure.infinitePi (fun _ : ℕ ↦ preStepMeasure lam f₀) = 0 := by
      rw [Measure.infinitePi, dite_eq_right hprob]
    rw [hzero]
    infer_instance

private lemma measurableSet_stoppingTime_window {τ : (ℕ → 𝒳) → WithTop ℕ}
    (hτ : IsStoppingTime obsFiltration τ) (a b : ℕ) :
    MeasurableSet {ω | (a : WithTop ℕ) ≤ τ ω ∧ τ ω < (b : WithTop ℕ)} := by
  have heq : {ω | (a : WithTop ℕ) ≤ τ ω ∧ τ ω < (b : WithTop ℕ)} =
      {ω | τ ω < (b : WithTop ℕ)} \ {ω | τ ω < (a : WithTop ℕ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_lt]
    exact and_comm
  rw [heq]
  exact (obsFiltration.le b _ (hτ.measurableSet_lt_of_pred b)).diff
    (obsFiltration.le a _ (hτ.measurableSet_lt_of_pred a))

private lemma exists_block_false_alarm_le {lam : Measure 𝒳} {f₀ : 𝒳 → ℝ}
    {T d : ℕ} {δ_F : ℝ} {I : Finset ℕ} (hI : I.Nonempty)
    (hbound : ∀ i ∈ I, d * (i + 1) ≤ T)
    {τ : (ℕ → 𝒳) → WithTop ℕ} (hτ : IsStoppingTime obsFiltration τ)
    (hFA : (preChangeMeasure lam f₀).real {ω | τ ω ≤ (T : WithTop ℕ)} ≤ δ_F) :
    ∃ i ∈ I,
      (preChangeMeasure lam f₀).real
        {ω | ((d * i : ℕ) : WithTop ℕ) ≤ τ ω ∧ τ ω < ((d * (i + 1) : ℕ) : WithTop ℕ)} ≤
        δ_F / (I.card : ℝ) := by
  let P := preChangeMeasure lam f₀
  have hfin : IsFiniteMeasure P := isFiniteMeasure_preChangeMeasure lam f₀
  let B : ℕ → Set (ℕ → 𝒳) := fun i ↦
    {ω | ((d * i : ℕ) : WithTop ℕ) ≤ τ ω ∧ τ ω < ((d * (i + 1) : ℕ) : WithTop ℕ)}
  have hdisj : Set.PairwiseDisjoint (↑I : Set ℕ) B := by
    intro i _ j _ hij
    simp only [Function.onFun, Set.disjoint_left]
    intro ω hωi hωj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hle : ((d * (i + 1) : ℕ) : WithTop ℕ) ≤ ((d * j : ℕ) : WithTop ℕ) :=
        WithTop.coe_le_coe.mpr (Nat.mul_le_mul_left d (Nat.succ_le_of_lt hlt))
      exact not_lt_of_ge hωj.1 (lt_of_lt_of_le hωi.2 hle)
    · exact hij rfl
    · have hle : ((d * (j + 1) : ℕ) : WithTop ℕ) ≤ ((d * i : ℕ) : WithTop ℕ) :=
        WithTop.coe_le_coe.mpr (Nat.mul_le_mul_left d (Nat.succ_le_of_lt hgt))
      exact not_lt_of_ge hωi.1 (lt_of_lt_of_le hωj.2 hle)
  have hmeas : ∀ i ∈ I, MeasurableSet (B i) :=
    fun i _ ↦ measurableSet_stoppingTime_window hτ (d * i) (d * (i + 1))
  have hsub : (⋃ i ∈ I, B i) ⊆ {ω | τ ω ≤ (T : WithTop ℕ)} := by
    intro ω hω
    rw [Set.mem_iUnion₂] at hω
    obtain ⟨i, hi, hωi⟩ := hω
    exact le_trans hωi.2.le (WithTop.coe_le_coe.mpr (hbound i hi))
  have hsum_le : ∑ i ∈ I, P.real (B i) ≤ δ_F := by
    rw [← measureReal_biUnion_finset hdisj hmeas]
    exact (measureReal_mono hsub).trans hFA
  by_contra! hgt
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  have hlt := Finset.sum_lt_sum_of_nonempty hI hgt
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne'] at hlt
  linarith

/-- For any horizon `T`, window length `d ∈ {1, ..., T}`, and `obsFiltration`-stopping time `τ`
with `ℙ_∞(τ ≤ T) ≤ δ_F`, there exists `ν_tilde ∈ {0, ..., T - d}` such that
`ℙ_∞(ν_tilde ≤ τ < ν_tilde + d) ≤ δ_F / ⌊T / d⌋`. -/
theorem exists_window_false_alarm_le_zero {lam : Measure 𝒳} {f₀ : 𝒳 → ℝ}
    {T d : ℕ} {δ_F : ℝ} (hd : d ∈ Finset.Icc 1 T)
    {τ : (ℕ → 𝒳) → WithTop ℕ} (hτ : IsStoppingTime obsFiltration τ)
    (hFA : (preChangeMeasure lam f₀).real {ω | τ ω ≤ (T : WithTop ℕ)} ≤ δ_F) :
    ∃ ν_tilde ∈ Finset.Icc 0 (T - d),
      (preChangeMeasure lam f₀).real
        {ω | (ν_tilde : WithTop ℕ) ≤ τ ω ∧ τ ω < ((ν_tilde + d : ℕ) : WithTop ℕ)} ≤
        δ_F / ((T / d : ℕ) : ℝ) := by
  obtain ⟨hd1, hdT⟩ := Finset.mem_Icc.mp hd
  have hdiv_pos : 0 < T / d := Nat.div_pos hdT hd1
  let I := Finset.range (T / d)
  have hI : I.Nonempty := Finset.nonempty_range_iff.mpr hdiv_pos.ne'
  have hbound : ∀ i ∈ I, d * (i + 1) ≤ T := by
    intro i hi
    have hi_lt : i < T / d := Finset.mem_range.mp hi
    exact (Nat.mul_le_mul_left d (Nat.succ_le_of_lt hi_lt)).trans (Nat.mul_div_le T d)
  obtain ⟨i, hi, hle⟩ := exists_block_false_alarm_le hI hbound hτ hFA
  have hmul : d * (i + 1) = d * i + d := by ring
  refine ⟨d * i, Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, ?_⟩
  · have hb := hbound i hi
    omega
  · rw [hmul, Finset.card_range] at hle
    exact hle

/-- Positive-index window false-alarm bound: for `1 ≤ d`, `2 * d ≤ T`, and any
`obsFiltration`-stopping time `τ` with `ℙ_∞(τ ≤ T) ≤ δ_F`, there exists `ν_tilde ∈ {1, ..., T - d}`
such that `ℙ_∞(ν_tilde ≤ τ < ν_tilde + d) ≤ δ_F / (⌊T / d⌋ - 1)`. -/
theorem exists_window_false_alarm_le_pos {lam : Measure 𝒳} {f₀ : 𝒳 → ℝ}
    {T d : ℕ} {δ_F : ℝ} (hd : 1 ≤ d) (hdT : 2 * d ≤ T)
    {τ : (ℕ → 𝒳) → WithTop ℕ} (hτ : IsStoppingTime obsFiltration τ)
    (hFA : (preChangeMeasure lam f₀).real {ω | τ ω ≤ (T : WithTop ℕ)} ≤ δ_F) :
    ∃ ν_tilde ∈ Finset.Icc 1 (T - d),
      (preChangeMeasure lam f₀).real
        {ω | (ν_tilde : WithTop ℕ) ≤ τ ω ∧ τ ω < ((ν_tilde + d : ℕ) : WithTop ℕ)} ≤
        δ_F / (((T / d : ℕ) - 1 : ℕ) : ℝ) := by
  have hdiv_ge : 2 ≤ T / d := (Nat.le_div_iff_mul_le hd).mpr hdT
  let I := Finset.Icc 1 (T / d - 1)
  have hI : I.Nonempty := Finset.nonempty_Icc.mpr (by omega)
  have hbound : ∀ i ∈ I, d * (i + 1) ≤ T := by
    intro i hi
    have hi_le : i ≤ T / d - 1 := (Finset.mem_Icc.mp hi).2
    exact (Nat.mul_le_mul_left d (by omega)).trans (Nat.mul_div_le T d)
  obtain ⟨i, hi, hle⟩ := exists_block_false_alarm_le hI hbound hτ hFA
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hmul : d * (i + 1) = d * i + d := by ring
  refine ⟨d * i, Finset.mem_Icc.mpr ⟨Nat.mul_pos hd hi1, ?_⟩, ?_⟩
  · have hb := hbound i hi
    omega
  · have hcard : I.card = T / d - 1 := by
      simp [I, Nat.card_Icc]
    rw [hmul, hcard] at hle
    exact hle

end WindowFalseAlarm

section LikelihoodSubmartingale

/-- Shifted observation filtration `(ℱ_{ν + m + 1})_{m ≥ 0}` starting after change-point `ν`. -/
@[expose] noncomputable def postObsFiltration (𝒳 : Type*) [MeasurableSpace 𝒳] (ν : ℕ) :
    Filtration ℕ (@MeasurableSpace.pi ℕ (fun _ ↦ 𝒳) _) where
  seq m := obsFiltration (ν + m + 1)
  mono' _ _ hmn := by exact obsFiltration.mono (by omega)
  le' m := by exact obsFiltration.le (ν + m + 1)

theorem postObsFiltration_def (𝒳 : Type*) [MeasurableSpace 𝒳] (ν : ℕ) :
    ⇑(postObsFiltration 𝒳 ν) = fun m ↦ obsFiltration (ν + m + 1) :=
  rfl

@[simp, grind =]
theorem postObsFiltration_apply (𝒳 : Type*) [MeasurableSpace 𝒳] (ν m : ℕ) :
    postObsFiltration 𝒳 ν m = obsFiltration (ν + m + 1) :=
  rfl

/-- The shifted observation filtration is `σ`-finite with respect to `ℙ_ν`. -/
theorem sigmaFiniteFiltration_postObsFiltration {𝒳 : Type*} [MeasurableSpace 𝒳]
    {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1) (ν : ℕ) :
    SigmaFiniteFiltration (postChangeMeasure lam f₀ f₁ ν) (postObsFiltration 𝒳 ν) := by
  have := isProbabilityMeasure_postChangeMeasure hf₀_lint hf₁_lint ν
  infer_instance

/-- Cumulative post-change likelihood ratio product `∏_{i=ν+1}^{ν+m+1} (f₁(ω_i) / f₀(ω_i))`. -/
@[expose] noncomputable def subMartingaleSeq {𝒳 : Type*} (f₀ f₁ : 𝒳 → ℝ) (ν m : ℕ)
    (ω : ℕ → 𝒳) : ℝ :=
  ∏ i ∈ Finset.Icc (ν + 1) (ν + m + 1), lr f₀ f₁ (ω i)

theorem subMartingaleSeq_def {𝒳 : Type*} (f₀ f₁ : 𝒳 → ℝ) (ν : ℕ) :
    subMartingaleSeq (𝒳 := 𝒳) f₀ f₁ ν =
      fun m ω ↦ ∏ i ∈ Finset.Icc (ν + 1) (ν + m + 1), lr f₀ f₁ (ω i) :=
  rfl

@[simp, grind =]
theorem subMartingaleSeq_apply {𝒳 : Type*} (f₀ f₁ : 𝒳 → ℝ) (ν m : ℕ) (ω : ℕ → 𝒳) :
    subMartingaleSeq f₀ f₁ ν m ω = ∏ i ∈ Finset.Icc (ν + 1) (ν + m + 1), lr f₀ f₁ (ω i) :=
  rfl

/-- Every term of `subMartingaleSeq` is nonnegative when `f₀` and `f₁` are nonnegative. -/
theorem subMartingaleSeq_nonneg {𝒳 : Type*} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x) (ν m : ℕ) (ω : ℕ → 𝒳) :
    0 ≤ subMartingaleSeq f₀ f₁ ν m ω :=
  Finset.prod_nonneg fun i _ ↦ lr_nonneg hf₀_nn hf₁_nn (ω i)

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma one_le_integral_lr {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hlr_int : Integrable (lr f₀ f₁) (postStepMeasure lam f₁)) :
    1 ≤ ∫ x, lr f₀ f₁ x ∂postStepMeasure lam f₁ := by
  have := isProbabilityMeasure_postStepMeasure hf₁_lint
  have hP₁_ac : postStepMeasure lam f₁ ≪ lam := withDensity_absolutelyContinuous _ _
  have hinv_int : Integrable (fun x ↦ f₀ x / f₁ x) (postStepMeasure lam f₁) := by
    rw [integrable_postStepMeasure_iff hf₁_nn hf₁_meas]
    refine (integrable_density_of_lintegral_eq_one hf₀_nn hf₀_meas hf₀_lint).congr ?_
    filter_upwards [hf₁_pos] with x hx1
    exact (div_mul_cancel₀ _ hx1.ne').symm
  have hinv_integral : ∫ x, f₀ x / f₁ x ∂postStepMeasure lam f₁ = 1 := by
    rw [integral_postStepMeasure hf₁_nn hf₁_meas]
    have hae : (fun x ↦ f₁ x • (f₀ x / f₁ x)) =ᵐ[lam] f₀ := by
      filter_upwards [hf₁_pos] with x hx1
      rw [smul_eq_mul, mul_comm, div_mul_cancel₀ _ hx1.ne']
    rw [integral_congr_ae hae, integral_density_eq_one hf₀_nn hf₀_meas hf₀_lint]
  let lb : 𝒳 → ℝ := fun x ↦ 2 - f₀ x / f₁ x
  have hlb_int : Integrable lb (postStepMeasure lam f₁) :=
    (integrable_const (2 : ℝ)).sub hinv_int
  have hlb_integral : ∫ x, lb x ∂postStepMeasure lam f₁ = 1 := by
    dsimp only [lb]
    rw [integral_sub (integrable_const (2 : ℝ)) hinv_int, integral_const, hinv_integral]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    norm_num
  have h_ae_le : lb ≤ᵐ[postStepMeasure lam f₁] lr f₀ f₁ := by
    filter_upwards [hP₁_ac (hf₀_pos.and hf₁_pos)] with x ⟨hx0, hx1⟩
    dsimp only [lb]
    rw [lr_apply, sub_le_iff_le_add]
    have hsq : 0 ≤ (f₁ x - f₀ x) ^ 2 / (f₀ x * f₁ x) := by positivity
    have hid : (f₁ x - f₀ x) ^ 2 / (f₀ x * f₁ x) = f₁ x / f₀ x + f₀ x / f₁ x - 2 := by
      field_simp [hx0.ne', hx1.ne']
      ring
    linarith
  rw [← hlb_integral]
  exact integral_mono_ae hlb_int hlr_int h_ae_le

/-- Under `ℙ_ν`, the cumulative post-change likelihood ratio product `subMartingaleSeq f₀ f₁ ν`
is a submartingale with respect to `postObsFiltration 𝒳 ν`. -/
theorem submartingale_subMartingaleSeq {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hlr_int : Integrable (lr f₀ f₁) (postStepMeasure lam f₁))
    (ν : ℕ) :
    Submartingale (subMartingaleSeq f₀ f₁ ν) (postObsFiltration 𝒳 ν)
      (postChangeMeasure lam f₀ f₁ ν) := by
  let P := postChangeMeasure lam f₀ f₁ ν
  let ℱ := postObsFiltration 𝒳 ν
  let M := subMartingaleSeq (𝒳 := 𝒳) f₀ f₁ ν
  have hP_prob : IsProbabilityMeasure P :=
    isProbabilityMeasure_postChangeMeasure hf₀_lint hf₁_lint ν
  have h_meas_M : ∀ m : ℕ, Measurable[ℱ m] (M m) := by
    intro m
    have heq : M m = fun ω ↦ ∏ i ∈ Finset.Icc (ν + 1) (ν + m + 1), lr f₀ f₁ (obs i ω) := by
      ext ω
      simp [M]
    rw [heq, postObsFiltration_apply]
    refine Finset.measurable_prod _ fun i hi ↦ ?_
    have hi_mem : i ∈ Finset.Icc 1 (ν + m + 1) := by
      have hi' := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega, hi'.2⟩
    exact (measurable_lr hf₀_meas hf₁_meas).comp (measurable_obs_of_mem_Icc hi_mem)
  have hadp : StronglyAdapted ℱ M := fun m ↦ (h_meas_M m).stronglyMeasurable
  have h_step_int : ∀ k : ℕ, ν ≤ k → Integrable (fun ω ↦ lr f₀ f₁ (obs k ω)) P := by
    intro k hk
    exact (hasLaw_obs_postChangeMeasure_of_ge hf₀_lint hf₁_lint hk).integrable_fun_comp hlr_int
  have h_indep_step : ∀ m : ℕ,
      IndepFun (M m) (fun ω ↦ lr f₀ f₁ (obs (ν + m + 2) ω)) P := by
    intro m
    let S : Set ℕ := (Finset.Icc 1 (ν + m + 1) : Set ℕ)
    let T : Set ℕ := {ν + m + 2}
    have hZ_all : iIndepFun (obs (𝒳 := 𝒳)) P := iIndepFun_obs_postChangeMeasure hf₀_lint hf₁_lint ν
    have hZ_sub : iIndepFun (fun i : ↥(S ∪ T) ↦ obs (𝒳 := 𝒳) i.1) P :=
      hZ_all.precomp (g := ((↑) : ↥(S ∪ T) → ℕ)) Subtype.val_injective
    have hST : Disjoint S T := by
      rw [Set.disjoint_singleton_right]
      simp only [S, Finset.mem_coe, Finset.mem_Icc]
      omega
    have hU : Measurable[TauCeti.Probability.blockSigma (obs (𝒳 := 𝒳)) S] (M m) := by
      have hfilt : ℱ m = TauCeti.Probability.blockSigma (obs (𝒳 := 𝒳)) S := by
        rw [postObsFiltration_apply, obsFiltration_def]
        rfl
      rw [← hfilt]
      exact h_meas_M m
    have hV : Measurable[TauCeti.Probability.blockSigma (obs (𝒳 := 𝒳)) T]
        (fun ω ↦ lr f₀ f₁ (obs (ν + m + 2) ω)) :=
      (measurable_lr hf₀_meas hf₁_meas).comp
        (TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton (ν + m + 2)))
    exact TauCeti.Probability.indepFun_of_measurable_blockSigma hZ_sub
      (fun i _ ↦ measurable_obs i) hST hU hV
  have h_succ_eq : ∀ m : ℕ,
      M (m + 1) = M m * (fun ω ↦ lr f₀ f₁ (obs (ν + m + 2) ω)) := by
    intro m
    ext ω
    simp only [M, subMartingaleSeq_apply, Pi.mul_apply, obs_apply]
    have hIcc : Finset.Icc (ν + 1) (ν + (m + 1) + 1) =
        insert (ν + m + 2) (Finset.Icc (ν + 1) (ν + m + 1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem : ν + m + 2 ∉ Finset.Icc (ν + 1) (ν + m + 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.prod_insert hnotMem, mul_comm]
  have hint : ∀ m : ℕ, Integrable (M m) P := by
    intro m
    induction m with
    | zero =>
      have h0 : M 0 = fun ω ↦ lr f₀ f₁ (obs (ν + 1) ω) := by
        ext ω
        simp [M]
      rw [h0]
      exact h_step_int (ν + 1) (Nat.le_succ ν)
    | succ m ih =>
      rw [h_succ_eq m]
      exact (h_indep_step m).integrable_mul ih (h_step_int (ν + m + 2) (by omega))
  have h_one_le : 1 ≤ ∫ x, lr f₀ f₁ x ∂postStepMeasure lam f₁ :=
    one_le_integral_lr hf₀_meas hf₁_meas hf₀_nn hf₁_nn hf₀_pos hf₁_pos hf₀_lint hf₁_lint hlr_int
  refine submartingale_nat hadp hint fun m ↦ ?_
  let g : (ℕ → 𝒳) → ℝ := fun ω ↦ lr f₀ f₁ (obs (ν + m + 2) ω)
  have hg_int : Integrable g P := h_step_int (ν + m + 2) (by omega)
  have h_pull : P[M (m + 1) | ℱ m] =ᵐ[P] M m * P[g | ℱ m] := by
    have hprod_int : Integrable (M m * g) P := by
      rw [← h_succ_eq m]
      exact hint (m + 1)
    rw [h_succ_eq m]
    exact condExp_mul_of_stronglyMeasurable_left (hadp m) hprod_int hg_int
  have hm₁_le :
      TauCeti.Probability.blockSigma (obs (𝒳 := 𝒳)) ({ν + m + 2} : Set ℕ) ≤
        MeasurableSpace.pi :=
    TauCeti.Probability.blockSigma_le _ (fun i _ ↦ measurable_pi_apply i)
  have hg_m₁ :
      StronglyMeasurable[
        TauCeti.Probability.blockSigma (obs (𝒳 := 𝒳)) ({ν + m + 2} : Set ℕ)] g :=
    ((measurable_lr hf₀_meas hf₁_meas).comp
      (TauCeti.Probability.measurable_blockSigma_of_mem
        (Set.mem_singleton (ν + m + 2)))).stronglyMeasurable
  have hindep_m :
      Indep (TauCeti.Probability.blockSigma (obs (𝒳 := 𝒳)) ({ν + m + 2} : Set ℕ))
        (ℱ m) P := by
    have hdisj : Disjoint ({ν + m + 2} : Set ℕ) (Finset.Icc 1 (ν + m + 1) : Set ℕ) := by
      rw [Set.disjoint_singleton_left]
      simp only [Finset.mem_coe, Finset.mem_Icc]
      omega
    have hfilt : ℱ m = TauCeti.Probability.blockSigma (obs (𝒳 := 𝒳))
        (Finset.Icc 1 (ν + m + 1) : Set ℕ) := by
      rw [postObsFiltration_apply, obsFiltration_def]
      rfl
    rw [hfilt]
    exact TauCeti.Probability.indep_blockSigma_of_disjoint
      (iIndepFun_obs_postChangeMeasure hf₀_lint hf₁_lint ν) measurable_obs hdisj
  have hcond_g : P[g | ℱ m] =ᵐ[P] fun _ ↦ P[g] :=
    condExp_indep_eq hm₁_le ((ℱ).le m) hg_m₁ hindep_m
  have hPg_eq : P[g] = ∫ x, lr f₀ f₁ x ∂postStepMeasure lam f₁ := by
    have hlaw := hasLaw_obs_postChangeMeasure_of_ge hf₀_lint hf₁_lint (by omega : ν ≤ ν + m + 2)
    exact hlaw.integral_comp (measurable_lr hf₀_meas hf₁_meas).aestronglyMeasurable
  filter_upwards [h_pull, hcond_g] with ω hω1 hω2
  rw [hω1, Pi.mul_apply, hω2, hPg_eq]
  have hM_nn : 0 ≤ M m ω := subMartingaleSeq_nonneg hf₀_nn hf₁_nn ν m ω
  calc M m ω
    _ = M m ω * 1 := (mul_one _).symm
    _ ≤ M m ω * ∫ x, lr f₀ f₁ x ∂postStepMeasure lam f₁ :=
        mul_le_mul_of_nonneg_left h_one_le hM_nn

end LikelihoodSubmartingale

section FiniteHorizonBoundAndDivergence

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma integrable_finset_prod_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hY : iIndepFun Y μ) (hY_meas : ∀ i, Measurable (Y i))
    (s : Finset ℕ) (hY_int : ∀ i ∈ s, Integrable (Y i) μ) :
    Integrable (fun ω ↦ ∏ i ∈ s, Y i ω) μ := by
  classical
  have := hY.isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact integrable_const 1
  | insert i s hi ih =>
    have heq : (fun ω ↦ ∏ j ∈ insert i s, Y j ω) = Y i * (fun ω ↦ ∏ j ∈ s, Y j ω) := by
      ext ω
      simp [Finset.prod_insert hi]
    rw [heq]
    have hprod_fn : (∏ j ∈ s, Y j) = fun ω ↦ ∏ j ∈ s, Y j ω := by
      ext ω
      simp
    have hind : IndepFun (Y i) (fun ω ↦ ∏ j ∈ s, Y j ω) μ := by
      rw [← hprod_fn]
      exact (hY.indepFun_finsetProd_of_notMem hY_meas hi).symm
    exact hind.integrable_mul (hY_int i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hY_int j (Finset.mem_insert_of_mem hj))

/-- Key finite-horizon inequality: for any feasible stopping rule with latency `d` satisfying
`2 * d < T` and any `c : ℝ`,
`1 - δ_F - (d · exp(d · c) · δ_F) / (T - 2 d) - exp(-d · (c - C)) ≤ δ_D`. -/
theorem delta_D_ge_one_sub_delta_F_sub_of_feasible
    {lam : Measure 𝒳} [SigmaFinite lam] {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hlr_int : Integrable (lr f₀ f₁) (postStepMeasure lam f₁))
    {T d : ℕ} {δ_F δ_D : ℝ} (c : ℝ)
    (hδF : 0 < δ_F)
    (hfeas : IsQCDFeasible lam f₀ f₁ T δ_F δ_D d)
    (hdT : 2 * d < T) :
    1 - δ_F - ((d : ℝ) * Real.exp ((d : ℝ) * c) * δ_F) / ((T : ℝ) - 2 * (d : ℝ)) -
      Real.exp (-(d : ℝ) * (c - chi2UpperConst lam f₀ f₁)) ≤ δ_D := by
  obtain ⟨hd1, τ, hτ, hFA, hDD⟩ := (isQCDFeasible_def lam f₀ f₁ T δ_F δ_D d).mp hfeas
  obtain ⟨ν_tilde, hν_mem, hν_FA⟩ :=
    exists_window_false_alarm_le_pos hd1 hdT.le hτ hFA
  obtain ⟨hν1, hνT⟩ := Finset.mem_Icc.mp hν_mem
  let P := postChangeMeasure lam f₀ f₁ ν_tilde
  have hP_prob : IsProbabilityMeasure P :=
    isProbabilityMeasure_postChangeMeasure hf₀_lint hf₁_lint ν_tilde
  have hP₀_fin : IsFiniteMeasure (preChangeMeasure lam f₀) :=
    isFiniteMeasure_preChangeMeasure lam f₀
  let m : ℕ := ν_tilde + d - 1
  have hm_succ : m + 1 = ν_tilde + d := by omega
  let E_ge : Set (ℕ → 𝒳) := {ω | ((ν_tilde + d : ℕ) : WithTop ℕ) ≤ τ ω}
  let E_lt_end : Set (ℕ → 𝒳) := {ω | τ ω < ((ν_tilde + d : ℕ) : WithTop ℕ)}
  let E_lt_start : Set (ℕ → 𝒳) := {ω | τ ω < (ν_tilde : WithTop ℕ)}
  let W : Set (ℕ → 𝒳) :=
    {ω | (ν_tilde : WithTop ℕ) ≤ τ ω ∧ τ ω < ((ν_tilde + d : ℕ) : WithTop ℕ)}
  have hE_lt_end_meas : MeasurableSet E_lt_end :=
    obsFiltration.le (ν_tilde + d) _ (hτ.measurableSet_lt_of_pred (ν_tilde + d))
  have hE_lt_start_meas : MeasurableSet E_lt_start :=
    obsFiltration.le ν_tilde _ (hτ.measurableSet_lt_of_pred ν_tilde)
  have hW_eq : W = E_lt_end \ E_lt_start := by
    ext ω
    simp only [W, E_lt_end, E_lt_start, Set.mem_ofPred_eq, Set.mem_sdiff, not_lt]
    exact and_comm
  have hsub_lt : E_lt_start ⊆ E_lt_end := by
    intro ω hω
    exact lt_of_lt_of_le hω (WithTop.coe_le_coe.mpr (Nat.le_add_right ν_tilde d))
  have hE_ge_eq : E_ge = E_lt_endᶜ := by
    ext ω
    dsimp only [E_ge, E_lt_end]
    simp
  have hP_decomp : P.real E_ge = 1 - P.real E_lt_start - P.real W := by
    have hcompl := measureReal_add_measureReal_compl (μ := P) hE_lt_end_meas
    have huniv : P.real Set.univ = 1 := by simp [Measure.real]
    rw [huniv, ← hE_ge_eq] at hcompl
    have hsdiff := measureReal_sdiff (μ := P) hsub_lt hE_lt_start_meas
    rw [← hW_eq] at hsdiff
    linarith
  have hP_lt_start : P.real E_lt_start ≤ δ_F := by
    rw [postChangeMeasure_stoppingTime_lt_eq hf₀_lint hf₁_lint hν1 hτ]
    refine (measureReal_mono (μ := preChangeMeasure lam f₀) ?_).trans hFA
    intro ω hω
    have hlt : τ ω < (ν_tilde : WithTop ℕ) := hω
    exact le_trans hlt.le (WithTop.coe_le_coe.mpr (hνT.trans (Nat.sub_le T d)))
  let S_sum : (ℕ → 𝒳) → ℝ := fun ω ↦ ∑ i ∈ Finset.Icc ν_tilde m, llr f₀ f₁ (ω i)
  let A : Set (ℕ → 𝒳) := W ∩ {ω | (d : ℝ) * c ≤ S_sum ω}
  let B : Set (ℕ → 𝒳) := W ∩ {ω | S_sum ω < (d : ℝ) * c}
  have hW_union : W = A ∪ B := by
    ext ω
    simp only [A, B, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hω
      rcases le_or_gt ((d : ℝ) * c) (S_sum ω) with hle | hlt
      · exact Or.inl ⟨hω, hle⟩
      · exact Or.inr ⟨hω, hlt⟩
    · rintro (⟨hω, _⟩ | ⟨hω, _⟩) <;> exact hω
  have hPW_le : P.real W ≤ P.real A + P.real B := by
    rw [hW_union]
    exact measureReal_union_le A B
  have hB_filt : MeasurableSet[obsFiltration m] B := by
    have hE_lt_end_m : MeasurableSet[obsFiltration m] E_lt_end := by
      have heq : E_lt_end = {ω | τ ω ≤ (m : WithTop ℕ)} := by
        ext ω
        dsimp only [E_lt_end]
        rw [← hm_succ]
        simp only [Set.mem_ofPred_eq]
        cases τ ω with
        | top => simp
        | coe k =>
          change WithTop.some k < WithTop.some (m + 1) ↔ WithTop.some k ≤ WithTop.some m
          simp only [WithTop.coe_lt_coe, WithTop.coe_le_coe]
          exact Nat.lt_succ_iff
      rw [heq]
      exact hτ.measurableSet_le m
    have hE_lt_start_m : MeasurableSet[obsFiltration m] E_lt_start :=
      obsFiltration.mono (by omega : ν_tilde ≤ m) _ (hτ.measurableSet_lt_of_pred ν_tilde)
    have hW_m : MeasurableSet[obsFiltration m] W := by
      rw [hW_eq]
      exact hE_lt_end_m.diff hE_lt_start_m
    have hS_meas : Measurable[obsFiltration m] S_sum := by
      have heq : S_sum = fun ω ↦ ∑ i ∈ Finset.Icc ν_tilde m, llr f₀ f₁ (obs i ω) := by
        ext ω
        simp [S_sum]
      rw [heq]
      refine Finset.measurable_sum _ fun i hi ↦ ?_
      have hi' := Finset.mem_Icc.mp hi
      exact (measurable_llr hf₀_meas hf₁_meas).comp
        (measurable_obs_of_mem_Icc (Finset.mem_Icc.mpr ⟨by omega, hi'.2⟩))
    exact hW_m.inter (measurableSet_lt hS_meas measurable_const)
  have hB_prod : ∀ ω ∈ B, ∏ i ∈ Finset.Icc ν_tilde m, lr f₀ f₁ (ω i) ≤ Real.exp ((d : ℝ) * c) := by
    intro ω hω
    calc ∏ i ∈ Finset.Icc ν_tilde m, lr f₀ f₁ (ω i)
      _ ≤ ∏ i ∈ Finset.Icc ν_tilde m, Real.exp (llr f₀ f₁ (ω i)) := by
          gcongr with i _
          · intro j _
            exact lr_nonneg hf₀_nn hf₁_nn (ω j)
          · have hnn : 0 ≤ f₁ (ω i) / f₀ (ω i) := div_nonneg (hf₁_nn _) (hf₀_nn _)
            rcases eq_or_lt_of_le hnn with heq | hpos
            · rw [lr_apply, ← heq]
              exact (Real.exp_pos _).le
            · rw [llr_apply, Real.exp_log hpos, lr_apply]
      _ = Real.exp (S_sum ω) := by
          dsimp only [S_sum]
          rw [Real.exp_sum]
      _ ≤ Real.exp ((d : ℝ) * c) := Real.exp_le_exp.mpr hω.2.le
  have hPB_le : P.real B ≤
      ((d : ℝ) * Real.exp ((d : ℝ) * c) * δ_F) / ((T : ℝ) - 2 * (d : ℝ)) := by
    have h1 := postChangeMeasure_real_le_mul_preChangeMeasure hf₀_meas hf₁_meas hf₀_nn hf₁_nn
      hf₀_pos hf₀_lint hf₁_lint hν1 hB_filt (Real.exp_nonneg _) hB_prod
    have h2 : (preChangeMeasure lam f₀).real B ≤ δ_F / (((T / d : ℕ) - 1 : ℕ) : ℝ) :=
      (measureReal_mono Set.inter_subset_left).trans hν_FA
    have h3 : P.real B ≤ (Real.exp ((d : ℝ) * c) * δ_F) / (((T / d : ℕ) - 1 : ℕ) : ℝ) := by
      calc P.real B
        _ ≤ Real.exp ((d : ℝ) * c) * (preChangeMeasure lam f₀).real B := h1
        _ ≤ Real.exp ((d : ℝ) * c) * (δ_F / (((T / d : ℕ) - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
        _ = (Real.exp ((d : ℝ) * c) * δ_F) / (((T / d : ℕ) - 1 : ℕ) : ℝ) := by ring
    have hq_ge : 2 ≤ T / d := (Nat.le_div_iff_mul_le hd1).mpr hdT.le
    have hden1_pos : (0 : ℝ) < (((T / d : ℕ) - 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    have hden2_pos : (0 : ℝ) < (T : ℝ) - 2 * (d : ℝ) := by
      have : ((2 * d : ℕ) : ℝ) < (T : ℝ) := Nat.cast_lt.mpr hdT
      push_cast at this
      linarith
    have hmod_lt : ((T % d : ℕ) : ℝ) < (d : ℝ) := Nat.cast_lt.mpr (Nat.mod_lt T hd1)
    have hdiv_mod : (T : ℝ) = (d : ℝ) * ((T / d : ℕ) : ℝ) + ((T % d : ℕ) : ℝ) := by
      have hnat := Nat.div_add_mod T d
      have hcast : ((d * (T / d) + T % d : ℕ) : ℝ) = (T : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      linarith
    have hcast_sub : (((T / d : ℕ) - 1 : ℕ) : ℝ) = ((T / d : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ T / d), Nat.cast_one]
    have hden_ineq : (T : ℝ) - 2 * (d : ℝ) < (d : ℝ) * (((T / d : ℕ) - 1 : ℕ) : ℝ) := by
      rw [hcast_sub]
      nlinarith
    have hinv_le : 1 / (((T / d : ℕ) - 1 : ℕ) : ℝ) ≤ (d : ℝ) / ((T : ℝ) - 2 * (d : ℝ)) := by
      rw [div_le_div_iff₀ hden1_pos hden2_pos]
      nlinarith
    have hnum_nn : 0 ≤ Real.exp ((d : ℝ) * c) * δ_F := by positivity
    calc P.real B
      _ ≤ (Real.exp ((d : ℝ) * c) * δ_F) * (1 / (((T / d : ℕ) - 1 : ℕ) : ℝ)) := by
          rw [← mul_div_assoc, mul_one]
          exact h3
      _ ≤ (Real.exp ((d : ℝ) * c) * δ_F) * ((d : ℝ) / ((T : ℝ) - 2 * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv_le hnum_nn
      _ = ((d : ℝ) * Real.exp ((d : ℝ) * c) * δ_F) / ((T : ℝ) - 2 * (d : ℝ)) := by ring
  have hPA_le : P.real A ≤ Real.exp (-(d : ℝ) * (c - chi2UpperConst lam f₀ f₁)) := by
    let G : Set (ℕ → 𝒳) := {ω | ∀ n : ℕ, 0 < f₀ (ω n) ∧ 0 < f₁ (ω n)}
    have hGc_null : P Gᶜ = 0 :=
      ae_iff.mp (ae_forall_pos_postChangeMeasure hf₀_pos hf₁_pos ν_tilde)
    have hGc_real : P.real Gᶜ = 0 := by
      rw [measureReal_def, hGc_null, ENNReal.toReal_zero]
    have hPA_AG : P.real A ≤ P.real (A ∩ G) := by
      have hsubA : A ⊆ (A ∩ G) ∪ Gᶜ := by
        intro ω hω
        by_cases hG : ω ∈ G
        · exact Or.inl ⟨hω, hG⟩
        · exact Or.inr hG
      calc P.real A
        _ ≤ P.real ((A ∩ G) ∪ Gᶜ) := measureReal_mono hsubA
        _ ≤ P.real (A ∩ G) + P.real Gᶜ := measureReal_union_le _ _
        _ = P.real (A ∩ G) := by rw [hGc_real, add_zero]
    let L_prod : (ℕ → 𝒳) → ℝ := fun ω ↦ ∏ i ∈ Finset.Icc ν_tilde m, lr f₀ f₁ (ω i)
    have hAG_sub : A ∩ G ⊆ {ω | Real.exp ((d : ℝ) * c) ≤ L_prod ω} := by
      intro ω ⟨hωA, hωG⟩
      simp only [Set.mem_ofPred_eq]
      calc Real.exp ((d : ℝ) * c)
        _ ≤ Real.exp (S_sum ω) := Real.exp_le_exp.mpr hωA.2
        _ = ∏ i ∈ Finset.Icc ν_tilde m, Real.exp (llr f₀ f₁ (ω i)) := by
            dsimp only [S_sum]
            rw [Real.exp_sum]
        _ = L_prod ω := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            obtain ⟨hx0, hx1⟩ := hωG i
            rw [llr_apply, Real.exp_log (div_pos hx1 hx0), lr_apply]
    have hZ_indep : iIndepFun (fun n ω ↦ lr f₀ f₁ (obs n ω)) P := by
      have h0 := iIndepFun_obs_postChangeMeasure (𝒳 := 𝒳) hf₀_lint hf₁_lint ν_tilde
      exact h0.comp (fun _ ↦ lr f₀ f₁) (fun _ ↦ measurable_lr hf₀_meas hf₁_meas)
    have hL_int : Integrable L_prod P := by
      refine integrable_finset_prod_of_iIndepFun hZ_indep
        (fun n ↦ (measurable_lr hf₀_meas hf₁_meas).comp (measurable_obs n))
        (Finset.Icc ν_tilde m) fun i hi ↦ ?_
      have hi_ge : ν_tilde ≤ i := (Finset.mem_Icc.mp hi).1
      exact (hasLaw_obs_postChangeMeasure_of_ge hf₀_lint hf₁_lint hi_ge).integrable_fun_comp
        hlr_int
    have hL_nn : 0 ≤ᵐ[P] L_prod :=
      ae_of_all _ fun ω ↦ Finset.prod_nonneg fun i _ ↦ lr_nonneg hf₀_nn hf₁_nn (ω i)
    have hmarkov : Real.exp ((d : ℝ) * c) * P.real {ω | Real.exp ((d : ℝ) * c) ≤ L_prod ω} ≤
        ∫ ω, L_prod ω ∂P :=
      mul_meas_ge_le_integral_of_nonneg hL_nn hL_int (Real.exp ((d : ℝ) * c))
    have hL_integral : ∫ ω, L_prod ω ∂P =
        Real.exp ((d : ℝ) * chi2UpperConst lam f₀ f₁) := by
      let S := Finset.Icc ν_tilde m
      have hprod_eq : ∫ ω, L_prod ω ∂P = ∏ i ∈ S, ∫ ω, lr f₀ f₁ (obs i ω) ∂P := by
        have hS_ind := (iIndepFun_obs_postChangeMeasure hf₀_lint hf₁_lint ν_tilde).restrict S
        have h_coe : ∫ ω, (∏ i : S, lr f₀ f₁ (obs (i : ℕ) ω)) ∂P =
            ∏ i : S, ∫ ω, lr f₀ f₁ (obs (i : ℕ) ω) ∂P :=
          hS_ind.integral_fun_prod_comp
            (fun i ↦ (measurable_obs (i : ℕ)).aemeasurable)
            (fun _ ↦ (measurable_lr hf₀_meas hf₁_meas).aestronglyMeasurable)
        change ∫ ω, (∏ i ∈ S, lr f₀ f₁ (ω i)) ∂P = ∏ i ∈ S, ∫ ω, lr f₀ f₁ (obs i ω) ∂P
        simp_rw [← Finset.prod_coe_sort S]
        simpa only [obs_apply] using h_coe
      have h_each : ∀ i ∈ S, ∫ ω, lr f₀ f₁ (obs i ω) ∂P =
          Real.exp (chi2UpperConst lam f₀ f₁) := by
        intro i hi
        have hi_ge : ν_tilde ≤ i := (Finset.mem_Icc.mp hi).1
        have hlaw := hasLaw_obs_postChangeMeasure_of_ge hf₀_lint hf₁_lint hi_ge
        have hint_eq : ∫ ω, lr f₀ f₁ (obs i ω) ∂P =
            ∫ x, lr f₀ f₁ x ∂postStepMeasure lam f₁ :=
          hlaw.integral_comp (measurable_lr hf₀_meas hf₁_meas).aestronglyMeasurable
        have h_ge_one : 1 ≤ ∫ x, lr f₀ f₁ x ∂postStepMeasure lam f₁ :=
          one_le_integral_lr hf₀_meas hf₁_meas hf₀_nn hf₁_nn hf₀_pos hf₁_pos
            hf₀_lint hf₁_lint hlr_int
        rw [hint_eq, chi2UpperConst_def, Real.exp_log (lt_of_lt_of_le zero_lt_one h_ge_one)]
      have hcard : S.card = d := by
        simp only [S, Nat.card_Icc]
        omega
      rw [hprod_eq, Finset.prod_congr rfl h_each, Finset.prod_const, hcard,
        ← Real.exp_nat_mul, mul_comm]
    calc P.real A
      _ ≤ P.real (A ∩ G) := hPA_AG
      _ ≤ P.real {ω | Real.exp ((d : ℝ) * c) ≤ L_prod ω} := measureReal_mono hAG_sub
      _ = Real.exp (-((d : ℝ) * c)) *
            (Real.exp ((d : ℝ) * c) * P.real {ω | Real.exp ((d : ℝ) * c) ≤ L_prod ω}) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-((d : ℝ) * c)) * ∫ ω, L_prod ω ∂P :=
          mul_le_mul_of_nonneg_left hmarkov (Real.exp_nonneg _)
      _ = Real.exp (-((d : ℝ) * c)) * Real.exp ((d : ℝ) * chi2UpperConst lam f₀ f₁) := by
          rw [hL_integral]
      _ = Real.exp (-(d : ℝ) * (c - chi2UpperConst lam f₀ f₁)) := by
          rw [← Real.exp_add]
          congr 1
          ring
  have hDD_nu : P.real E_ge ≤ δ_D := hDD ν_tilde hν_mem
  linarith

/-- Specialization of `delta_D_ge_one_sub_delta_F_sub_of_feasible` to the optimal latency
`d*(T, δ_F, δ_D)`. -/
theorem delta_D_ge_one_sub_delta_F_sub_optLatency
    {lam : Measure 𝒳} [SigmaFinite lam] {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hlr_int : Integrable (lr f₀ f₁) (postStepMeasure lam f₁))
    {T : ℕ} {δ_F δ_D : ℝ} (c : ℝ)
    (hT : 1 ≤ T) (hδF : 0 < δ_F)
    (hdT : 2 * optLatency lam f₀ f₁ T δ_F δ_D < T) :
    1 - δ_F -
      ((optLatency lam f₀ f₁ T δ_F δ_D : ℝ) *
        Real.exp ((optLatency lam f₀ f₁ T δ_F δ_D : ℝ) * c) * δ_F) /
        ((T : ℝ) - 2 * (optLatency lam f₀ f₁ T δ_F δ_D : ℝ)) -
      Real.exp (-(optLatency lam f₀ f₁ T δ_F δ_D : ℝ) * (c - chi2UpperConst lam f₀ f₁)) ≤ δ_D :=
  delta_D_ge_one_sub_delta_F_sub_of_feasible hf₀_meas hf₁_meas hf₀_nn hf₁_nn hf₀_pos hf₁_pos
    hf₀_lint hf₁_lint hlr_int c hδF (exists_isQCDFeasible_optLatency hT hδF.le) hdT

/-- Whenever `δ_F ∈ (0, 1)` and `δ_F + δ_D < 1`, the optimal high-probability latency
`d*(T, δ_F, δ_D)` diverges to `∞` as `T → ∞`. -/
theorem tendsto_optLatency_atTop
    {lam : Measure 𝒳} [SigmaFinite lam] {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hlr_int : Integrable (lr f₀ f₁) (postStepMeasure lam f₁))
    {δ_F δ_D : ℝ} (hδF : δ_F ∈ Set.Ioo 0 1)
    (hsum : δ_F + δ_D < 1) :
    Tendsto (fun T : ℕ ↦ optLatency lam f₀ f₁ T δ_F δ_D) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  by_contra! hnot
  obtain ⟨B, hB⟩ := hnot
  have hd_bdd : ∀ T : ℕ, optLatency lam f₀ f₁ T δ_F δ_D ≤ B := by
    intro T
    obtain ⟨T', hTT', hT'B⟩ := hB T
    exact (optLatency_mono_horizon hTT').trans hT'B.le
  have hC_nn : 0 ≤ chi2UpperConst lam f₀ f₁ := by
    rw [chi2UpperConst_def]
    exact Real.log_nonneg (one_le_integral_lr hf₀_meas hf₁_meas hf₀_nn hf₁_nn hf₀_pos hf₁_pos
      hf₀_lint hf₁_lint hlr_int)
  let ε : ℝ := (1 - δ_F - δ_D) / 2
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    linarith
  let c : ℝ := chi2UpperConst lam f₀ f₁ + max 1 (-Real.log ε)
  have hc_gt : chi2UpperConst lam f₀ f₁ < c := by
    have h1 : (1 : ℝ) ≤ max 1 (-Real.log ε) := le_max_left 1 _
    dsimp only [c]
    linarith
  have hc_pos : 0 < c := lt_of_le_of_lt hC_nn hc_gt
  have hexp_c : Real.exp (-(c - chi2UpperConst lam f₀ f₁)) ≤ ε := by
    have hlog : -Real.log ε ≤ c - chi2UpperConst lam f₀ f₁ := by
      dsimp only [c]
      linarith [le_max_right (1 : ℝ) (-Real.log ε)]
    calc Real.exp (-(c - chi2UpperConst lam f₀ f₁))
      _ ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (by linarith)
      _ = ε := Real.exp_log hε_pos
  let K : ℝ := (B : ℝ) * Real.exp ((B : ℝ) * c) * δ_F
  have hK_nn : 0 ≤ K := by
    dsimp only [K]
    have := hδF.1.le
    positivity
  let T : ℕ := max (2 * B + 1) (Nat.ceil (K / ε) + 2 * B + 1)
  have hT_ge1 : 1 ≤ T := le_trans (by omega : 1 ≤ 2 * B + 1) (le_max_left _ _)
  have hT_gt2B : 2 * B < T := lt_of_lt_of_le (by omega : 2 * B < 2 * B + 1) (le_max_left _ _)
  let d : ℕ := optLatency lam f₀ f₁ T δ_F δ_D
  have hd_le_B : d ≤ B := hd_bdd T
  have hd_ge_1 : 1 ≤ d := one_le_optLatency hT_ge1 hδF.1.le
  have hdT : 2 * d < T := lt_of_le_of_lt (Nat.mul_le_mul_left 2 hd_le_B) hT_gt2B
  have hbound := delta_D_ge_one_sub_delta_F_sub_optLatency hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hlr_int c hT_ge1 hδF.1 hdT
  change 1 - δ_F - ((d : ℝ) * Real.exp ((d : ℝ) * c) * δ_F) / ((T : ℝ) - 2 * (d : ℝ)) -
    Real.exp (-(d : ℝ) * (c - chi2UpperConst lam f₀ f₁)) ≤ δ_D at hbound
  have hexp_d : Real.exp (-(d : ℝ) * (c - chi2UpperConst lam f₀ f₁)) ≤ ε := by
    have hd1_real : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd_ge_1
    have hdiff_pos : 0 < c - chi2UpperConst lam f₀ f₁ := sub_pos.mpr hc_gt
    have hle : -(d : ℝ) * (c - chi2UpperConst lam f₀ f₁) ≤ -(c - chi2UpperConst lam f₀ f₁) := by
      nlinarith
    exact (Real.exp_le_exp.mpr hle).trans hexp_c
  have hTB_pos : (0 : ℝ) < (T : ℝ) - 2 * (B : ℝ) := by
    have : ((2 * B : ℕ) : ℝ) < (T : ℝ) := Nat.cast_lt.mpr hT_gt2B
    push_cast at this
    linarith
  have hTd_ge_TB : (T : ℝ) - 2 * (B : ℝ) ≤ (T : ℝ) - 2 * (d : ℝ) := by
    have : (d : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hd_le_B
    linarith
  have hnum_le_K : (d : ℝ) * Real.exp ((d : ℝ) * c) * δ_F ≤ K := by
    have hdB_real : (d : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hd_le_B
    have hexp_le : Real.exp ((d : ℝ) * c) ≤ Real.exp ((B : ℝ) * c) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hdB_real hc_pos.le)
    dsimp only [K]
    have hmul1 : (d : ℝ) * Real.exp ((d : ℝ) * c) ≤ (B : ℝ) * Real.exp ((B : ℝ) * c) :=
      mul_le_mul hdB_real hexp_le (Real.exp_nonneg _) (Nat.cast_nonneg B)
    exact mul_le_mul_of_nonneg_right hmul1 hδF.1.le
  have hfrac_lt_eps : ((d : ℝ) * Real.exp ((d : ℝ) * c) * δ_F) / ((T : ℝ) - 2 * (d : ℝ)) < ε := by
    have h1 : ((d : ℝ) * Real.exp ((d : ℝ) * c) * δ_F) / ((T : ℝ) - 2 * (d : ℝ)) ≤
        K / ((T : ℝ) - 2 * (B : ℝ)) :=
      div_le_div₀ hK_nn hnum_le_K hTB_pos hTd_ge_TB
    have hceil : K / ε < (T : ℝ) - 2 * (B : ℝ) := by
      have hT_ge_ceil : Nat.ceil (K / ε) + 2 * B + 1 ≤ T := le_max_right _ _
      have hcast : ((Nat.ceil (K / ε) + 2 * B + 1 : ℕ) : ℝ) ≤ (T : ℝ) :=
        Nat.cast_le.mpr hT_ge_ceil
      push_cast at hcast
      have hle_ceil : K / ε ≤ (Nat.ceil (K / ε) : ℝ) := Nat.le_ceil (K / ε)
      linarith
    have h2 : K / ((T : ℝ) - 2 * (B : ℝ)) < ε := by
      rw [div_lt_iff₀ hTB_pos]
      rw [div_lt_iff₀ hε_pos] at hceil
      linarith
    exact lt_of_le_of_lt h1 h2
  dsimp only [ε] at hfrac_lt_eps hexp_d
  linarith

end FiniteHorizonBoundAndDivergence

end Papers.arxiv_2408_05817
