module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritra Mitra,
   "A Simple Finite-Time Analysis of TD Learning with Linear Function Approximation",
   arXiv:2403.02476 (v2), https://arxiv.org/abs/2403.02476. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02476.Convergence

/-!
# Exponentially Weighted Iterate Averaging for TD(0)

This module formalizes Theorem `\ref{thm:avgiterate}` (`\eqref{eqn:avgiteratebnd}`) and its
Appendix A proof in Aritra Mitra, *"A Simple Finite-Time Analysis of TD Learning with Linear
Function Approximation"* (`arXiv:2403.02476v2`):

1. **Exponentially weighted averaging scheme (`main.tex` lines 353--365)**:
   effective decay rate $A \triangleq \frac{1}{2}\omega(1 - \gamma)$ (`tdAvgRate`), unnormalized
   weights $\bar{w}_t \triangleq (1 - \alpha A)^{-(t + 1)}$ (`tdAvgRawWeight`), normalization
   $W_T \triangleq \sum_{t=0}^T \bar{w}_t$ (`tdAvgWeightSum`), normalized weights
   $w_t \triangleq \bar{w}_t / W_T$ (`tdAvgWeight`), and averaged iterate
   $\bar{\theta}_T \triangleq \sum_{t=0}^T w_t \theta_t$ (`tdAvgIterate`).
2. **Stagewise value-function recursion (`\eqref{eqn:stage_bnd}`)**:
   pre-mixing disturbance bound $e_t \le 8B$ for $t < \tau_\alpha$ (`tdDisturbance_le_of_lt`) and
   stagewise recursion `tdSqErr_succ_avgStage_le` with explicit constant $c = 330$.
3. **Geometric telescoping bound (`\eqref{eqn:finalbndavg}`)**:
   `weighted_sum_approxValue_err_le` proves
   $\sum_{t=0}^T w_t s_t \le \frac{990 B}{\alpha A^2} \exp(-\alpha A (T + 1)) +
   \frac{330 \alpha \tau_\alpha B}{A}$.
4. **Horizon-tuned constant step-size and final rate (Theorem `\ref{thm:avgiterate}`)**:
   discrete fixed-point existence of a constant step-size $\alpha > 0$ satisfying
   `\eqref{eqn:step-size}` (`exists_avgStepSize`) and value-function error bound
   `tdAvgIterate_approxValue_err_le` (`\eqref{eqn:avgiteratebnd}`).

## Main declarations

- `Papers.«arxiv-2403.02476».tdAvgRate`,
  `Papers.«arxiv-2403.02476».tdAvgRawWeight`,
  `Papers.«arxiv-2403.02476».tdAvgWeightSum`,
  `Papers.«arxiv-2403.02476».tdAvgWeight`,
  `Papers.«arxiv-2403.02476».tdAvgIterate`,
  `Papers.«arxiv-2403.02476».tdApproxErr`,
  `Papers.«arxiv-2403.02476».tdDisturbance_le_of_lt`,
  `Papers.«arxiv-2403.02476».tdSqErr_succ_avgStage_le`,
  `Papers.«arxiv-2403.02476».weighted_sum_approxValue_err_le`,
  `Papers.«arxiv-2403.02476».tdAvgIterate_approxValue_err_le`.

## Source correspondence

- `main.tex` (Section 3, Theorem `\ref{thm:avgiterate}`,
  lines 351--368; Appendix A, lines 492--553).
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology
open Filter Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

namespace Papers.arxiv_2403_02476

section IterateAveraging

variable {S A : Type*} [Fintype S] [Fintype A]
  (M : FiniteMDP S A) (μ : S → A) {K : ℕ} (F : LinearFeatureMap S K)

private lemma integrable_finset_sum_avg {α E ι : Type*} [NormedAddCommGroup E]
    {m₀ : MeasurableSpace α} {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfun : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_avg {α E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m₀ : MeasurableSpace α} {μ : Measure α} (s : Finset ι)
    {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfun : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hfun, integral_add (hf i (Finset.mem_insert_self i s))
        (integrable_finset_sum_avg s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hi, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Effective decay rate $A \triangleq \frac{1}{2} \omega (1 - \gamma)$ in Theorem
`\ref{thm:avgiterate}`. -/
noncomputable def tdAvgRate [DecidableEq S] (π : S → ℝ) [NeZero K] : ℝ :=
  (1 / 2 : ℝ) * F.minEig π * (1 - M.discount)

lemma tdAvgRate_def [DecidableEq S] (π : S → ℝ) [NeZero K] :
    tdAvgRate M F π = (1 / 2 : ℝ) * F.minEig π * (1 - M.discount) := rfl

lemma tdAvgRate_pos [DecidableEq S] {π : S → ℝ} (hπ_pos : ∀ s : S, 0 < π s) [NeZero K] :
    0 < tdAvgRate M F π := by
  have hω := F.minEig_pos hπ_pos
  have hγ : 0 < 1 - M.discount := sub_pos.mpr M.discount_lt_one
  rw [tdAvgRate_def]
  positivity

lemma tdAvgRate_le_half [DecidableEq S] {π : S → ℝ} (hπ : IsProbDist π) [NeZero K] :
    tdAvgRate M F π ≤ 1 / 2 := by
  have hω := F.minEig_le_one hπ
  have hγ : 0 ≤ 1 - M.discount := sub_nonneg.mpr M.discount_lt_one.le
  have hγ1 : 1 - M.discount ≤ 1 := by linarith [M.discount_pos]
  rw [tdAvgRate_def]
  nlinarith

/-- Unnormalized geometric weight $\bar{w}_t \triangleq (1 - \alpha A)^{-(t + 1)}$ (`main.tex` line
354). -/
noncomputable def tdAvgRawWeight (α r : ℝ) (t : ℕ) : ℝ :=
  ((1 - α * r) ^ (t + 1))⁻¹

lemma tdAvgRawWeight_def (α r : ℝ) (t : ℕ) :
    tdAvgRawWeight α r t = ((1 - α * r) ^ (t + 1))⁻¹ := rfl

lemma tdAvgRawWeight_pos {α r : ℝ} (h : α * r < 1) (t : ℕ) :
    0 < tdAvgRawWeight α r t := by
  rw [tdAvgRawWeight_def]
  exact inv_pos.mpr (pow_pos (sub_pos.mpr h) (t + 1))

/-- Normalization sum $W_T \triangleq \sum_{t=0}^T \bar{w}_t$ (`main.tex` line 354). -/
noncomputable def tdAvgWeightSum (α r : ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (T + 1), tdAvgRawWeight α r t

lemma tdAvgWeightSum_def (α r : ℝ) (T : ℕ) :
    tdAvgWeightSum α r T = ∑ t ∈ Finset.range (T + 1), tdAvgRawWeight α r t := rfl

lemma tdAvgWeightSum_pos {α r : ℝ} (h : α * r < 1) (T : ℕ) :
    0 < tdAvgWeightSum α r T :=
  Finset.sum_pos (fun t _ ↦ tdAvgRawWeight_pos h t)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos T)⟩

lemma tdAvgRawWeight_le_tdAvgWeightSum {α r : ℝ} (h : α * r < 1) {T t : ℕ} (ht : t ≤ T) :
    tdAvgRawWeight α r t ≤ tdAvgWeightSum α r T :=
  Finset.single_le_sum (fun k _ ↦ (tdAvgRawWeight_pos h k).le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))

/-- Normalized averaging weight $w_t \triangleq \bar{w}_t / W_T$ (`main.tex` line 354). -/
noncomputable def tdAvgWeight (α r : ℝ) (T t : ℕ) : ℝ :=
  tdAvgRawWeight α r t / tdAvgWeightSum α r T

lemma tdAvgWeight_def (α r : ℝ) (T t : ℕ) :
    tdAvgWeight α r T t = tdAvgRawWeight α r t / tdAvgWeightSum α r T := rfl

lemma tdAvgWeight_nonneg {α r : ℝ} (h : α * r < 1) (T t : ℕ) :
    0 ≤ tdAvgWeight α r T t :=
  div_nonneg (tdAvgRawWeight_pos h t).le (tdAvgWeightSum_pos h T).le

lemma sum_tdAvgWeight {α r : ℝ} (h : α * r < 1) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), tdAvgWeight α r T t = 1 := by
  simp_rw [tdAvgWeight_def, ← Finset.sum_div, ← tdAvgWeightSum_def]
  exact div_self (tdAvgWeightSum_pos h T).ne'

/-- Exponentially weighted averaged TD(0) iterate
$\bar{\theta}_T \triangleq \sum_{t=0}^T w_t \theta_t$ (`main.tex` line 362). -/
noncomputable def tdAvgIterate (α r : ℝ) (θ₀ : EuclideanSpace ℝ (Fin K)) (T : ℕ)
    (ω : ℕ → S) : EuclideanSpace ℝ (Fin K) :=
  ∑ t ∈ Finset.range (T + 1), tdAvgWeight α r T t • tdIterate M μ F α θ₀ t ω

lemma tdAvgIterate_def (α r : ℝ) (θ₀ : EuclideanSpace ℝ (Fin K)) (T : ℕ) (ω : ℕ → S) :
    tdAvgIterate M μ F α r θ₀ T ω =
      ∑ t ∈ Finset.range (T + 1), tdAvgWeight α r T t • tdIterate M μ F α θ₀ t ω := rfl

/-- Mean-squared value-function error $s_t \triangleq \mathbb{E}[\|\hat{V}_{\theta_t} -
\hat{V}_{\theta^*}\|_D^2]$ (`main.tex` line 510). -/
noncomputable def tdApproxErr [MeasurableSpace S] (P_path : Measure (ℕ → S)) (π : S → ℝ)
    (α : ℝ) (θ₀ θStar : EuclideanSpace ℝ (Fin K)) (t : ℕ) : ℝ :=
  ∫ ω : ℕ → S,
    LinearFeatureMap.dNormSq π
      (F.approxValue (tdIterate M μ F α θ₀ t ω) - F.approxValue θStar) ∂P_path

lemma tdApproxErr_def [MeasurableSpace S] (P_path : Measure (ℕ → S)) (π : S → ℝ)
    (α : ℝ) (θ₀ θStar : EuclideanSpace ℝ (Fin K)) (t : ℕ) :
    tdApproxErr M μ F P_path π α θ₀ θStar t =
      ∫ ω : ℕ → S,
        LinearFeatureMap.dNormSq π
          (F.approxValue (tdIterate M μ F α θ₀ t ω) - F.approxValue θStar) ∂P_path := rfl

lemma tdApproxErr_nonneg [MeasurableSpace S] (P_path : Measure (ℕ → S)) {π : S → ℝ}
    (hπ : ∀ s : S, 0 ≤ π s) (α : ℝ) (θ₀ θStar : EuclideanSpace ℝ (Fin K)) (t : ℕ) :
    0 ≤ tdApproxErr M μ F P_path π α θ₀ θStar t :=
  integral_nonneg fun _ ↦ LinearFeatureMap.dNormSq_nonneg hπ _

private lemma one_sub_mul_le_pow_nat {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hmul : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)]

private lemma sum_range_pow_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, q ^ j ≤ 1 / (1 - q) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ n ih =>
    have hsplit : ∑ j ∈ Finset.range (n + 1), q ^ j = q * ∑ j ∈ Finset.range n, q ^ j + 1 := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      simp_rw [← pow_succ']
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have hmul : q * ∑ j ∈ Finset.range n, q ^ j ≤ q * (1 / (1 - q)) :=
      mul_le_mul_of_nonneg_left ih hq0
    have heq : q * (1 / (1 - q)) + 1 = 1 / (1 - q) := by
      have hne : 1 - q ≠ 0 := h1q.ne'
      field_simp
      ring
    linarith

private lemma one_sub_pow_le_exp_neg {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    (1 - x) ^ n ≤ Real.exp (-(n : ℝ) * x) := by
  have hexp : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  calc (1 - x) ^ n ≤ (Real.exp (-x)) ^ n := pow_le_pow_left₀ (sub_nonneg.mpr hx1) hexp n
    _ = Real.exp ((n : ℝ) * (-x)) := (Real.exp_nat_mul (-x) n).symm
    _ = Real.exp (-(n : ℝ) * x) := by ring_nf

/-- Pre-mixing disturbance bound (`main.tex` lines 496--505): for $t < \tau_\alpha$,
$e_t \le 8 B$. -/
lemma tdDisturbance_le_of_lt [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (ν : Measure S) [IsProbabilityMeasure ν] {π : S → ℝ} (hπ : IsProbDist π)
    {rBar : ℝ} (hR : ∀ u : S, |M.policyReward μ u| ≤ rBar)
    {θStar : EuclideanSpace ℝ (Fin K)} (hStar : steadyTdDirection M μ F π θStar = 0)
    {α : ℝ} (hα : 0 ≤ α) {τ : ℕ} (hstep : 8 * α * (τ : ℝ) ≤ 1)
    (θ₀ : EuclideanSpace ℝ (Fin K)) {t : ℕ} (ht : t < τ) :
    tdDisturbance M μ F (markovChainLaw ν (M.policyKernel μ)) π α θ₀ θStar t ≤
      8 * tdBound θ₀ θStar rBar := by
  set P_path : Measure (ℕ → S) := markovChainLaw ν (M.policyKernel μ)
  have hP_prob : IsProbabilityMeasure P_path := inferInstance
  set B : ℝ := tdBound θ₀ θStar rBar
  set σ : ℝ := tdSigma rBar θStar
  have hprob : P_path.real Set.univ = 1 := by
    rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
  have hpt : ∀ ω : ℕ → S,
      ⟪tdIterate M μ F α θ₀ t ω - θStar,
        tdDirection M μ F (tdIterate M μ F α θ₀ t ω) (ω t) (ω (t + 1)) -
          steadyTdDirection M μ F π (tdIterate M μ F α θ₀ t ω)⟫ ≤ 8 * B := by
    intro ω
    set θ := tdIterate M μ F α θ₀ t ω
    have hcs : ⟪θ - θStar, tdDirection M μ F θ (ω t) (ω (t + 1)) - steadyTdDirection M μ F π θ⟫ ≤
        ‖θ - θStar‖ * ‖tdDirection M μ F θ (ω t) (ω (t + 1)) - steadyTdDirection M μ F π θ‖ :=
      real_inner_le_norm _ _
    have htri : ‖tdDirection M μ F θ (ω t) (ω (t + 1)) - steadyTdDirection M μ F π θ‖ ≤
        4 * ‖θ - θStar‖ + 4 * σ := by
      have h1 := norm_sub_le (tdDirection M μ F θ (ω t) (ω (t + 1))) (steadyTdDirection M μ F π θ)
      have h2 := norm_tdDirection_le_sub_sigma M μ F hR θStar θ (ω t) (ω (t + 1))
      have h3 := norm_steadyTdDirection_le M μ F hπ hStar θ
      linarith
    have hprod : ‖θ - θStar‖ *
        ‖tdDirection M μ F θ (ω t) (ω (t + 1)) - steadyTdDirection M μ F π θ‖ ≤
        6 * ‖θ - θStar‖ ^ 2 + 2 * σ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left htri (norm_nonneg (θ - θStar))
      nlinarith [sq_nonneg (‖θ - θStar‖ - σ)]
    have hτ_pos : 1 ≤ τ := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le t) ht)
    have hbase := norm_tdIterate_sub_sq_le_of_le M μ F hR hα hτ_pos hstep θ₀ θStar ht.le ω
    have hσ_le : σ ^ 2 ≤ B := tdSigma_sq_le_tdBound θ₀ θStar rBar
    linarith
  have hint : Integrable (fun ω ↦
      ⟪tdIterate M μ F α θ₀ t ω - θStar,
        tdDirection M μ F (tdIterate M μ F α θ₀ t ω) (ω t) (ω (t + 1)) -
          steadyTdDirection M μ F π (tdIterate M μ F α θ₀ t ω)⟫) P_path :=
    (factorsThroughPrefix_comp3
      (factorsThroughPrefix_mono (Nat.le_succ t) (factorsThroughPrefix_tdIterate M μ F α θ₀ t))
      (factorsThroughPrefix_eval (Nat.le_succ t))
      (factorsThroughPrefix_eval le_rfl)
      fun θ s s' ↦ ⟪θ - θStar, tdDirection M μ F θ s s' - steadyTdDirection M μ F π θ⟫).integrable
  have hle := integral_mono hint (integrable_const (8 * B)) hpt
  rw [integral_const, smul_eq_mul, hprob, one_mul] at hle
  exact hle

/-- Refined strong monotonicity retaining both parameter error and value-function error
(`main.tex` lines 484--487, 510):
$\langle \theta - \theta^*, \bar{g}(\theta) \rangle \le
-A \|\theta - \theta^*\|^2 - A \|\hat{V}_\theta - \hat{V}_{\theta^*}\|_D^2$. -/
private lemma inner_sub_steadyTdDirection_le_rate_add [DecidableEq S]
    {π : S → ℝ} (hπ : IsProbDist π) (hstat : IsStationaryMeasure (M.policyMatrix μ) π)
    [NeZero K] {θStar : EuclideanSpace ℝ (Fin K)}
    (hStar : steadyTdDirection M μ F π θStar = 0) (θ : EuclideanSpace ℝ (Fin K)) :
    ⟪θ - θStar, steadyTdDirection M μ F π θ⟫ ≤
      -tdAvgRate M F π * ‖θ - θStar‖ ^ 2 -
        tdAvgRate M F π * LinearFeatureMap.dNormSq π (F.approxValue θ - F.approxValue θStar) := by
  have hsub : steadyTdDirection M μ F π θ = steadyTdLinearMap M μ F π (θ - θStar) := by
    have h1 := steadyTdDirection_eq_affine M μ F π θ
    have h2 := steadyTdDirection_eq_affine M μ F π θStar
    rw [hStar] at h2
    have hb : (- ∑ s : S, (π s * M.policyReward μ s) • F.phi s) =
        steadyTdLinearMap M μ F π θStar := (sub_eq_zero.mp h2.symm).symm
    rw [h1, hb, ← map_sub]
  have hneg := inner_self_steadyTdLinearMap_le M μ F hπ.nonneg hstat (θ - θStar)
  have hV : F.approxValue (θ - θStar) = F.approxValue θ - F.approxValue θStar :=
    F.approxValueLinear.map_sub θ θStar
  have heig := F.minEig_mul_norm_sq_le_dNormSq π (θ - θStar)
  have hω_le : F.minEig π ≤ 1 := F.minEig_le_one hπ
  have hdisc : 0 ≤ 1 - M.discount := sub_nonneg.mpr M.discount_lt_one.le
  have hd_nn : 0 ≤ LinearFeatureMap.dNormSq π (F.approxValue θ - F.approxValue θStar) :=
    LinearFeatureMap.dNormSq_nonneg hπ.nonneg _
  have hneg' : ⟪θ - θStar, steadyTdDirection M μ F π θ⟫ ≤
      -(1 - M.discount) * LinearFeatureMap.dNormSq π (F.approxValue θ - F.approxValue θStar) := by
    simpa [hsub, hV] using hneg
  rw [hV] at heig
  have h1 : tdAvgRate M F π * ‖θ - θStar‖ ^ 2 ≤
      ((1 / 2 : ℝ) * (1 - M.discount)) *
        LinearFeatureMap.dNormSq π (F.approxValue θ - F.approxValue θStar) := by
    rw [tdAvgRate_def]
    have hmul := mul_le_mul_of_nonneg_left heig
      (by positivity : 0 ≤ (1 / 2 : ℝ) * (1 - M.discount))
    linarith
  have h2 : tdAvgRate M F π * LinearFeatureMap.dNormSq π (F.approxValue θ - F.approxValue θStar) ≤
      ((1 / 2 : ℝ) * (1 - M.discount)) *
        LinearFeatureMap.dNormSq π (F.approxValue θ - F.approxValue θStar) := by
    rw [tdAvgRate_def]
    have hcoeff : (1 / 2 : ℝ) * F.minEig π * (1 - M.discount) ≤
        (1 / 2 : ℝ) * (1 - M.discount) := by
      nlinarith
    exact mul_le_mul_of_nonneg_right hcoeff hd_nn
  linarith

/-- One-step recursion splitting out $-\alpha A s_t$ before bounding $e_t$ (`main.tex` lines
506--518). -/
private lemma tdSqErr_succ_split_approxErr [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (ν : Measure S) [IsProbabilityMeasure ν] {π : S → ℝ} (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure (M.policyMatrix μ) π) [NeZero K]
    {rBar : ℝ} (hR : ∀ u : S, |M.policyReward μ u| ≤ rBar)
    {θStar : EuclideanSpace ℝ (Fin K)} (hStar : steadyTdDirection M μ F π θStar = 0)
    {α : ℝ} (hα : 0 < α)
    (hstep : α ≤ F.minEig π * (1 - M.discount) / (338 * (mixingTimeTD M μ F π α : ℝ)))
    (hne : {m : ℕ | 1 ≤ m ∧ ∀ k ≥ m, ∀ θ : EuclideanSpace ℝ (Fin K), ∀ s₁ : S,
      ‖(∑ s : S, (M.policyMatrix μ ^ (k - 1)) s₁ s • stateTdDirection M μ F θ s) -
        steadyTdDirection M μ F π θ‖ ≤ α * (‖θ‖ + 1)}.Nonempty)
    (θ₀ : EuclideanSpace ℝ (Fin K)) (t : ℕ) :
    tdSqErr M μ F (markovChainLaw ν (M.policyKernel μ)) α θ₀ θStar (t + 1) ≤
      (1 - α * tdAvgRate M F π) *
          tdSqErr M μ F (markovChainLaw ν (M.policyKernel μ)) α θ₀ θStar t -
        α * tdAvgRate M F π *
          tdApproxErr M μ F (markovChainLaw ν (M.policyKernel μ)) π α θ₀ θStar t +
        32 * α ^ 2 * tdSigma rBar θStar ^ 2 +
        2 * α * tdDisturbance M μ F (markovChainLaw ν (M.policyKernel μ)) π α θ₀ θStar t := by
  set P_path : Measure (ℕ → S) := markovChainLaw ν (M.policyKernel μ)
  have hP_prob : IsProbabilityMeasure P_path := inferInstance
  set r : ℝ := tdAvgRate M F π
  set τ : ℕ := mixingTimeTD M μ F π α
  have hτ_pos : 1 ≤ τ := one_le_mixingTimeTD M μ F hne
  have h1_le_τ : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ_pos
  have hstep338 : 338 * α * (τ : ℝ) ≤ F.minEig π * (1 - M.discount) := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 338 * (τ : ℝ))).mp hstep
    linarith
  have h8α_le_r : 8 * α ≤ r := by
    have h1 : 8 * α ≤ 8 * α * (τ : ℝ) := le_mul_of_one_le_right (by positivity) h1_le_τ
    have h2 : 169 * α * (τ : ℝ) ≤ r := by
      dsimp only [r]; rw [tdAvgRate_def]; linarith
    have h3 : 8 * α * (τ : ℝ) ≤ 169 * α * (τ : ℝ) := by nlinarith
    linarith
  have hpt : ∀ ω : ℕ → S,
      ‖tdIterate M μ F α θ₀ (t + 1) ω - θStar‖ ^ 2 ≤
        (1 - α * r) * ‖tdIterate M μ F α θ₀ t ω - θStar‖ ^ 2 -
          α * r * LinearFeatureMap.dNormSq π
            (F.approxValue (tdIterate M μ F α θ₀ t ω) - F.approxValue θStar) +
          32 * α ^ 2 * tdSigma rBar θStar ^ 2 +
          2 * α * ⟪tdIterate M μ F α θ₀ t ω - θStar,
            tdDirection M μ F (tdIterate M μ F α θ₀ t ω) (ω t) (ω (t + 1)) -
              steadyTdDirection M μ F π (tdIterate M μ F α θ₀ t ω)⟫ := by
    intro ω
    set θ := tdIterate M μ F α θ₀ t ω
    set g := tdDirection M μ F θ (ω t) (ω (t + 1))
    set gBar := steadyTdDirection M μ F π θ
    have hexp : ‖tdIterate M μ F α θ₀ (t + 1) ω - θStar‖ ^ 2 =
        ‖θ - θStar‖ ^ 2 + 2 * α * ⟪θ - θStar, gBar⟫ + α ^ 2 * ‖g‖ ^ 2 +
          2 * α * ⟪θ - θStar, g - gBar⟫ := by
      have hsub : tdIterate M μ F α θ₀ (t + 1) ω - θStar = (θ - θStar) + α • g := by
        simp [tdIterate_succ, θ, g]; module
      rw [hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, inner_sub_right]
      ring
    have hconv := inner_sub_steadyTdDirection_le_rate_add M μ F hπ hstat hStar θ
    have h2conv : 2 * α * ⟪θ - θStar, gBar⟫ ≤
        -2 * α * r * ‖θ - θStar‖ ^ 2 -
          2 * α * r * LinearFeatureMap.dNormSq π (F.approxValue θ - F.approxValue θStar) := by
      have hmul := mul_le_mul_of_nonneg_left hconv (by positivity : 0 ≤ 2 * α)
      linarith
    have hnrm := norm_tdDirection_le_sub_sigma M μ F hR θStar θ (ω t) (ω (t + 1))
    have hgnorm_sq : ‖g‖ ^ 2 ≤ 8 * ‖θ - θStar‖ ^ 2 + 32 * tdSigma rBar θStar ^ 2 := by
      have h1 : ‖g‖ ^ 2 ≤ (2 * ‖θ - θStar‖ + 4 * tdSigma rBar θStar) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg g) hnrm 2
      have h2 : (2 * ‖θ - θStar‖ + 4 * tdSigma rBar θStar) ^ 2 ≤
          8 * ‖θ - θStar‖ ^ 2 + 32 * tdSigma rBar θStar ^ 2 := by
        nlinarith [sq_nonneg (2 * ‖θ - θStar‖ - 4 * tdSigma rBar θStar)]
      exact h1.trans h2
    have hagnorm_sq : α ^ 2 * ‖g‖ ^ 2 ≤
        8 * α ^ 2 * ‖θ - θStar‖ ^ 2 + 32 * α ^ 2 * tdSigma rBar θStar ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hgnorm_sq (sq_nonneg α)
      linarith
    have h1 : (1 - 2 * α * r + 8 * α ^ 2) * ‖θ - θStar‖ ^ 2 ≤
        (1 - α * r) * ‖θ - θStar‖ ^ 2 := by
      have hcoeff : 1 - 2 * α * r + 8 * α ^ 2 ≤ 1 - α * r := by nlinarith
      exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    have hd_nn : 0 ≤ LinearFeatureMap.dNormSq π (F.approxValue θ - F.approxValue θStar) :=
      LinearFeatureMap.dNormSq_nonneg hπ.nonneg _
    have hr_nn : 0 ≤ α * r := by
      have hω_nn : 0 ≤ F.minEig π := by
        obtain ⟨i₀, hi₀⟩ := F.exists_eigenvalue_eq_minEig π
        set b := (F.isHermitian_featureCov π).eigenvectorBasis
        have hquad := F.dotProduct_featureCov_mulVec π (b i₀)
        have heig : (F.featureCov π) *ᵥ (fun k : Fin K ↦ b i₀ k) =
            (F.isHermitian_featureCov π).eigenvalues i₀ • (fun k : Fin K ↦ b i₀ k) := by
          simpa using (F.isHermitian_featureCov π).mulVec_eigenvectorBasis i₀
        rw [heig, dotProduct_smul, smul_eq_mul] at hquad
        have hdot : (fun k : Fin K ↦ b i₀ k) ⬝ᵥ (fun k : Fin K ↦ b i₀ k) = 1 := by
          change ⟪b i₀, b i₀⟫ = 1
          rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i₀, one_pow]
        have h0 : 0 ≤ LinearFeatureMap.dNormSq π (F.approxValue (b i₀)) :=
          LinearFeatureMap.dNormSq_nonneg hπ.nonneg _
        rw [hdot, mul_one, hi₀] at hquad
        linarith
      have hγ_nn : 0 ≤ 1 - M.discount := sub_nonneg.mpr M.discount_lt_one.le
      dsimp only [r]
      rw [tdAvgRate_def]
      positivity
    have h2 : α * r * LinearFeatureMap.dNormSq π (F.approxValue θ - F.approxValue θStar) ≤
        2 * α * r * LinearFeatureMap.dNormSq π (F.approxValue θ - F.approxValue θStar) := by
      nlinarith
    linarith
  let f_lhs : (ℕ → S) → ℝ := fun ω ↦ ‖tdIterate M μ F α θ₀ (t + 1) ω - θStar‖ ^ 2
  let f_sq : (ℕ → S) → ℝ := fun ω ↦ ‖tdIterate M μ F α θ₀ t ω - θStar‖ ^ 2
  let f_app : (ℕ → S) → ℝ := fun ω ↦
    LinearFeatureMap.dNormSq π (F.approxValue (tdIterate M μ F α θ₀ t ω) - F.approxValue θStar)
  let f_dist : (ℕ → S) → ℝ := fun ω ↦
    ⟪tdIterate M μ F α θ₀ t ω - θStar,
      tdDirection M μ F (tdIterate M μ F α θ₀ t ω) (ω t) (ω (t + 1)) -
        steadyTdDirection M μ F π (tdIterate M μ F α θ₀ t ω)⟫
  have hf_lhs_int : Integrable f_lhs P_path :=
    (factorsThroughPrefix_comp (factorsThroughPrefix_tdIterate M μ F α θ₀ (t + 1))
      fun θ ↦ ‖θ - θStar‖ ^ 2).integrable
  have hf_sq_int : Integrable f_sq P_path :=
    (factorsThroughPrefix_comp (factorsThroughPrefix_tdIterate M μ F α θ₀ t)
      fun θ ↦ ‖θ - θStar‖ ^ 2).integrable
  have hf_app_int : Integrable f_app P_path :=
    (factorsThroughPrefix_comp (factorsThroughPrefix_tdIterate M μ F α θ₀ t)
      fun θ ↦ LinearFeatureMap.dNormSq π (F.approxValue θ - F.approxValue θStar)).integrable
  have hf_dist_int : Integrable f_dist P_path :=
    (factorsThroughPrefix_comp3
      (factorsThroughPrefix_mono (Nat.le_succ t) (factorsThroughPrefix_tdIterate M μ F α θ₀ t))
      (factorsThroughPrefix_eval (Nat.le_succ t))
      (factorsThroughPrefix_eval le_rfl)
      fun θ s s' ↦
        ⟪θ - θStar, tdDirection M μ F θ s s' - steadyTdDirection M μ F π θ⟫).integrable
  set c₂ : ℝ := 32 * α ^ 2 * tdSigma rBar θStar ^ 2
  have hrhs_int : Integrable (fun ω ↦
      ((1 - α * r) * f_sq ω - α * r * f_app ω) + c₂ + 2 * α * f_dist ω) P_path :=
    (((hf_sq_int.const_mul (1 - α * r)).sub (hf_app_int.const_mul (α * r))).add
      (integrable_const c₂)).add (hf_dist_int.const_mul (2 * α))
  have hmono := integral_mono hf_lhs_int hrhs_int hpt
  have hprob : P_path.real Set.univ = 1 := by
    rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
  have h1 := integral_add
    (((hf_sq_int.const_mul (1 - α * r)).sub (hf_app_int.const_mul (α * r))).add
      (integrable_const c₂))
    (hf_dist_int.const_mul (2 * α))
  have h2 := integral_add
    ((hf_sq_int.const_mul (1 - α * r)).sub (hf_app_int.const_mul (α * r)))
    (integrable_const c₂)
  have h3 := integral_sub (hf_sq_int.const_mul (1 - α * r)) (hf_app_int.const_mul (α * r))
  simp only [Pi.add_apply, Pi.sub_apply, integral_const_mul, integral_const, smul_eq_mul,
    hprob, one_mul] at h1 h2 h3
  change ∫ ω, f_lhs ω ∂P_path ≤
    (1 - α * r) * (∫ ω, f_sq ω ∂P_path) - α * r * (∫ ω, f_app ω ∂P_path) +
      c₂ + 2 * α * (∫ ω, f_dist ω ∂P_path)
  linarith

/-- **Stagewise recursion `\eqref{eqn:stage_bnd}` with $c = 330$:**
for all $t \ge 0$,
$$d_{t+1} \le (1 - \alpha A) d_t - \alpha A s_t +
\begin{cases} 330 \alpha B, & t < \tau_\alpha, \\ 330 \alpha^2 \tau_\alpha B, & t \ge \tau_\alpha.
\end{cases}$$ -/
theorem tdSqErr_succ_avgStage_le [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (ν : Measure S) [IsProbabilityMeasure ν] {π : S → ℝ} (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure (M.policyMatrix μ) π) [NeZero K]
    {rBar : ℝ} (hR : ∀ u : S, |M.policyReward μ u| ≤ rBar)
    {θStar : EuclideanSpace ℝ (Fin K)} (hStar : steadyTdDirection M μ F π θStar = 0)
    {α : ℝ} (hα : 0 < α)
    (hstep : α ≤ F.minEig π * (1 - M.discount) / (338 * (mixingTimeTD M μ F π α : ℝ)))
    (hne : {m : ℕ | 1 ≤ m ∧ ∀ k ≥ m, ∀ θ : EuclideanSpace ℝ (Fin K), ∀ s₁ : S,
      ‖(∑ s : S, (M.policyMatrix μ ^ (k - 1)) s₁ s • stateTdDirection M μ F θ s) -
        steadyTdDirection M μ F π θ‖ ≤ α * (‖θ‖ + 1)}.Nonempty)
    (θ₀ : EuclideanSpace ℝ (Fin K)) (t : ℕ) :
    tdSqErr M μ F (markovChainLaw ν (M.policyKernel μ)) α θ₀ θStar (t + 1) ≤
      (1 - α * tdAvgRate M F π) *
          tdSqErr M μ F (markovChainLaw ν (M.policyKernel μ)) α θ₀ θStar t -
        α * tdAvgRate M F π *
          tdApproxErr M μ F (markovChainLaw ν (M.policyKernel μ)) π α θ₀ θStar t +
        if t < mixingTimeTD M μ F π α then 330 * α * tdBound θ₀ θStar rBar
        else 330 * α ^ 2 * (mixingTimeTD M μ F π α : ℝ) * tdBound θ₀ θStar rBar := by
  set P_path : Measure (ℕ → S) := markovChainLaw ν (M.policyKernel μ)
  set τ : ℕ := mixingTimeTD M μ F π α
  set B : ℝ := tdBound θ₀ θStar rBar
  have hτ_pos : 1 ≤ τ := one_le_mixingTimeTD M μ F hne
  have h1_le_τ : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ_pos
  have hstep338 : 338 * α * (τ : ℝ) ≤ F.minEig π * (1 - M.discount) := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 338 * (τ : ℝ))).mp hstep
    linarith
  have hprod_le : F.minEig π * (1 - M.discount) ≤ 1 := by
    have hω_le : F.minEig π ≤ 1 := F.minEig_le_one hπ
    have h1mγ_pos : 0 < 1 - M.discount := sub_pos.mpr M.discount_lt_one
    have h1mγ_le : 1 - M.discount ≤ 1 := by linarith [M.discount_pos]
    by_cases hω0 : 0 ≤ F.minEig π
    · exact (mul_le_mul hω_le h1mγ_le h1mγ_pos.le zero_le_one).trans_eq (mul_one 1)
    · push Not at hω0
      nlinarith
  have hstep8 : 8 * α * (τ : ℝ) ≤ 1 := by linarith
  have hα_le_one : α ≤ 1 := by nlinarith
  have hσ_le : tdSigma rBar θStar ^ 2 ≤ B := tdSigma_sq_le_tdBound θ₀ θStar rBar
  have hB_nn : 0 ≤ B := (tdBound_pos θ₀ θStar rBar).le
  have hsplit := tdSqErr_succ_split_approxErr M μ F ν hπ hstat hR hStar hα hstep hne θ₀ t
  split_ifs with ht
  · have hdist := tdDisturbance_le_of_lt M μ F ν hπ hR hStar hα.le hstep8 θ₀ ht
    have h32 : 32 * α ^ 2 * tdSigma rBar θStar ^ 2 ≤ 32 * α * B := by
      have hαsq : α ^ 2 ≤ α := by nlinarith
      have h1 : 32 * α ^ 2 * tdSigma rBar θStar ^ 2 ≤ 32 * α ^ 2 * B := by gcongr
      have h2 : 32 * α ^ 2 * B ≤ 32 * α * B := by nlinarith
      linarith
    have h2dist : 2 * α * tdDisturbance M μ F P_path π α θ₀ θStar t ≤ 16 * α * B := by
      have hmul := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 2 * α)
      linarith
    have hαB : 0 ≤ α * B := mul_nonneg hα.le hB_nn
    linarith
  · push Not at ht
    have hdk : ∀ k ≤ t, tdSqErr M μ F P_path α θ₀ θStar k ≤ B :=
      fun k _ ↦ tdSqErr_le_of_stepSize M μ F ν hπ hstat hR hStar hα hstep hne θ₀ k
    have hdist := tdDisturbance_le M μ F ν hπ hR hStar hα θ₀ ht hne hdk
    have h32 : 32 * α ^ 2 * tdSigma rBar θStar ^ 2 ≤ 32 * α ^ 2 * (τ : ℝ) * B := by
      have h1 : 32 * α ^ 2 * tdSigma rBar θStar ^ 2 ≤ 32 * α ^ 2 * B := by gcongr
      have h2 : 32 * α ^ 2 * B ≤ 32 * α ^ 2 * B * (τ : ℝ) :=
        le_mul_of_one_le_right (by positivity) h1_le_τ
      linarith
    have h2dist : 2 * α * tdDisturbance M μ F P_path π α θ₀ θStar t ≤
        298 * α ^ 2 * (τ : ℝ) * B := by
      have hmul := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 2 * α)
      linarith
    linarith

/-- **Weighted value-error bound `\eqref{eqn:finalbndavg}` (`main.tex` line 533):**
for any $T \ge 0$ and any $\alpha \in (0, \frac{\omega(1-\gamma)}{338 \tau_\alpha}]$,
$$\sum_{t=0}^T w_t s_t \le \frac{990 \, B}{\alpha A^2} \exp\big(-\alpha A (T + 1)\big) +
\frac{330 \, \alpha \tau_\alpha B}{A}.$$ -/
theorem weighted_sum_approxValue_err_le [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (ν : Measure S) [IsProbabilityMeasure ν] {π : S → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ s : S, 0 < π s)
    (hstat : IsStationaryMeasure (M.policyMatrix μ) π) [NeZero K]
    {rBar : ℝ} (hR : ∀ u : S, |M.policyReward μ u| ≤ rBar)
    {θStar : EuclideanSpace ℝ (Fin K)} (hStar : steadyTdDirection M μ F π θStar = 0)
    {α : ℝ} (hα : 0 < α)
    (hstep : α ≤ F.minEig π * (1 - M.discount) / (338 * (mixingTimeTD M μ F π α : ℝ)))
    (hne : {m : ℕ | 1 ≤ m ∧ ∀ k ≥ m, ∀ θ : EuclideanSpace ℝ (Fin K), ∀ s₁ : S,
      ‖(∑ s : S, (M.policyMatrix μ ^ (k - 1)) s₁ s • stateTdDirection M μ F θ s) -
        steadyTdDirection M μ F π θ‖ ≤ α * (‖θ‖ + 1)}.Nonempty)
    (θ₀ : EuclideanSpace ℝ (Fin K)) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1),
        tdAvgWeight α (tdAvgRate M F π) T t *
          tdApproxErr M μ F (markovChainLaw ν (M.policyKernel μ)) π α θ₀ θStar t ≤
      (990 * tdBound θ₀ θStar rBar / (α * tdAvgRate M F π ^ 2)) *
          Real.exp (-α * tdAvgRate M F π * ((T + 1 : ℕ) : ℝ)) +
        330 * α * (mixingTimeTD M μ F π α : ℝ) * tdBound θ₀ θStar rBar / tdAvgRate M F π := by
  set P_path : Measure (ℕ → S) := markovChainLaw ν (M.policyKernel μ)
  set τ : ℕ := mixingTimeTD M μ F π α
  set B : ℝ := tdBound θ₀ θStar rBar
  set r : ℝ := tdAvgRate M F π
  set q : ℝ := 1 - α * r
  let d : ℕ → ℝ := tdSqErr M μ F P_path α θ₀ θStar
  let s : ℕ → ℝ := tdApproxErr M μ F P_path π α θ₀ θStar
  let wBar : ℕ → ℝ := tdAvgRawWeight α r
  set W : ℝ := tdAvgWeightSum α r T
  have hτ_pos : 1 ≤ τ := one_le_mixingTimeTD M μ F hne
  have h1_le_τ : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ_pos
  have hr_pos : 0 < r := tdAvgRate_pos M F hπ_pos
  have hr_le_half : r ≤ 1 / 2 := tdAvgRate_le_half M F hπ
  have hr_le_one : r ≤ 1 := by linarith
  have hstep338 : 338 * α * (τ : ℝ) ≤ 2 * r := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 338 * (τ : ℝ))).mp hstep
    dsimp only [r]; rw [tdAvgRate_def]; linarith
  have hαrτ_le : α * r * (τ : ℝ) ≤ 1 / 2 := by nlinarith
  have hαr_le : α * r ≤ 1 / 2 := by nlinarith
  have hαr_lt : α * r < 1 := by linarith
  have hq_pos : 0 < q := sub_pos.mpr hαr_lt
  have hq_lt_one : q < 1 := sub_lt_self 1 (mul_pos hα hr_pos)
  have hB_nn : 0 ≤ B := (tdBound_pos θ₀ θStar rBar).le
  have hW_pos : 0 < W := tdAvgWeightSum_pos hαr_lt T
  have hq_tau_inv : (q ^ τ)⁻¹ ≤ 2 := by
    have hbern : 1 - (τ : ℝ) * (α * r) ≤ q ^ τ :=
      one_sub_mul_le_pow_nat (mul_pos hα hr_pos).le (by linarith) τ
    have hhalf : (1 / 2 : ℝ) ≤ q ^ τ := by linarith
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hhalf
  have hterm : ∀ t : ℕ,
      α * r * (wBar t * s t) ≤
        ((q ^ t)⁻¹ * d t - (q ^ (t + 1))⁻¹ * d (t + 1)) +
          (if t < τ then 330 * α * B * wBar t else 0) +
          330 * α ^ 2 * (τ : ℝ) * B * wBar t := by
    intro t
    have hst := tdSqErr_succ_avgStage_le M μ F ν hπ hstat hR hStar hα hstep hne θ₀ t
    have hw_pos : 0 < wBar t := tdAvgRawWeight_pos hαr_lt t
    have hqt1_ne : q ^ (t + 1) ≠ 0 := (pow_pos hq_pos (t + 1)).ne'
    have hqt_ne : q ^ t ≠ 0 := (pow_pos hq_pos t).ne'
    have hw_eq : wBar t = (q ^ (t + 1))⁻¹ := rfl
    have hmul_q : wBar t * q = (q ^ t)⁻¹ := by
      rw [hw_eq, pow_succ]; field_simp
    have hrearr : α * r * s t ≤ (q * d t - d (t + 1)) +
        ((if t < τ then 330 * α * B else 0) + 330 * α ^ 2 * (τ : ℝ) * B) := by
      split_ifs at hst ⊢ with ht
      · have h330 : 0 ≤ 330 * α ^ 2 * (τ : ℝ) * B := by positivity
        linarith
      · linarith
    have hmul_w := mul_le_mul_of_nonneg_left hrearr hw_pos.le
    calc α * r * (wBar t * s t)
        = wBar t * (α * r * s t) := by ring
      _ ≤ wBar t * ((q * d t - d (t + 1)) +
            ((if t < τ then 330 * α * B else 0) + 330 * α ^ 2 * (τ : ℝ) * B)) := hmul_w
      _ = ((wBar t * q) * d t - wBar t * d (t + 1)) +
            wBar t * (if t < τ then 330 * α * B else 0) +
            330 * α ^ 2 * (τ : ℝ) * B * wBar t := by ring
      _ = ((q ^ t)⁻¹ * d t - (q ^ (t + 1))⁻¹ * d (t + 1)) +
            (if t < τ then 330 * α * B * wBar t else 0) +
            330 * α ^ 2 * (τ : ℝ) * B * wBar t := by
          rw [hmul_q, hw_eq]
          by_cases ht : t < τ <;> simp [ht, mul_comm]
  have hsum_all :
      α * r * ∑ t ∈ Finset.range (T + 1), wBar t * s t ≤
        (∑ t ∈ Finset.range (T + 1), ((q ^ t)⁻¹ * d t - (q ^ (t + 1))⁻¹ * d (t + 1))) +
          (∑ t ∈ Finset.range (T + 1), (if t < τ then 330 * α * B * wBar t else 0)) +
          (∑ t ∈ Finset.range (T + 1), 330 * α ^ 2 * (τ : ℝ) * B * wBar t) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ ↦ hterm t
  have htele :
      ∑ t ∈ Finset.range (T + 1), ((q ^ t)⁻¹ * d t - (q ^ (t + 1))⁻¹ * d (t + 1)) ≤ B := by
    rw [Finset.sum_range_sub' (fun t ↦ (q ^ t)⁻¹ * d t) (T + 1), pow_zero, inv_one, one_mul]
    have hd0 : d 0 ≤ B :=
      tdSqErr_le_of_stepSize M μ F ν hπ hstat hR hStar hα hstep hne θ₀ 0
    have hdT1 : 0 ≤ (q ^ (T + 1))⁻¹ * d (T + 1) :=
      mul_nonneg (inv_nonneg.mpr (pow_pos hq_pos (T + 1)).le)
        (tdSqErr_nonneg M μ F P_path α θ₀ θStar (T + 1))
    linarith
  have htran :
      ∑ t ∈ Finset.range (T + 1), (if t < τ then 330 * α * B * wBar t else 0) ≤
        660 * B / r := by
    have hfilt :
        ∑ t ∈ Finset.range (T + 1), (if t < τ then 330 * α * B * wBar t else 0) =
          ∑ t ∈ (Finset.range (T + 1)).filter (· < τ), 330 * α * B * wBar t := by
      rw [Finset.sum_filter]
    have hsub_sum :
        ∑ t ∈ (Finset.range (T + 1)).filter (· < τ), 330 * α * B * wBar t ≤
          ∑ t ∈ Finset.range τ, 330 * α * B * wBar t := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ ↦
        mul_nonneg (by positivity) (tdAvgRawWeight_pos hαr_lt t).le
      intro t ht
      exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
    have hw_sum_le : ∑ t ∈ Finset.range τ, wBar t ≤ 2 / (α * r) := by
      have hrefl : ∑ t ∈ Finset.range τ, wBar t =
          (q ^ τ)⁻¹ * ∑ j ∈ Finset.range τ, q ^ j := by
        have hrew : ∑ t ∈ Finset.range τ, wBar t =
            ∑ t ∈ Finset.range τ, (q ^ τ)⁻¹ * q ^ (τ - 1 - t) := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have ht_lt : t < τ := Finset.mem_range.mp ht
          have hexp : τ = (t + 1) + (τ - 1 - t) := by omega
          dsimp only [wBar, q]
          rw [tdAvgRawWeight_def]
          calc ((1 - α * r) ^ (t + 1))⁻¹
              = ((1 - α * r) ^ (t + 1) * (1 - α * r) ^ (τ - 1 - t))⁻¹ *
                  (1 - α * r) ^ (τ - 1 - t) := by
                have h1 : (1 - α * r) ^ (t + 1) ≠ 0 := (pow_pos hq_pos (t + 1)).ne'
                have h2 : (1 - α * r) ^ (τ - 1 - t) ≠ 0 :=
                  (pow_pos hq_pos (τ - 1 - t)).ne'
                field_simp
            _ = ((1 - α * r) ^ τ)⁻¹ * (1 - α * r) ^ (τ - 1 - t) := by
                rw [← pow_add, ← hexp]
        rw [hrew, ← Finset.mul_sum, Finset.sum_range_reflect (fun j ↦ q ^ j) τ]
      have hgeom : ∑ j ∈ Finset.range τ, q ^ j ≤ 1 / (α * r) := by
        have h1q : 1 - q = α * r := by ring
        simpa [h1q] using sum_range_pow_le_inv_one_sub hq_pos.le hq_lt_one τ
      calc ∑ t ∈ Finset.range τ, wBar t
          = (q ^ τ)⁻¹ * ∑ j ∈ Finset.range τ, q ^ j := hrefl
        _ ≤ 2 * (1 / (α * r)) :=
            mul_le_mul hq_tau_inv hgeom (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq_pos.le _)
              (by norm_num)
        _ = 2 / (α * r) := by ring
    calc ∑ t ∈ Finset.range (T + 1), (if t < τ then 330 * α * B * wBar t else 0)
        ≤ ∑ t ∈ Finset.range τ, 330 * α * B * wBar t := hfilt ▸ hsub_sum
      _ = (330 * α * B) * ∑ t ∈ Finset.range τ, wBar t := by rw [← Finset.mul_sum]
      _ ≤ (330 * α * B) * (2 / (α * r)) :=
          mul_le_mul_of_nonneg_left hw_sum_le (by positivity)
      _ = 660 * B / r := by
          have hα0 : α ≠ 0 := hα.ne'
          have hr0 : r ≠ 0 := hr_pos.ne'
          field_simp; ring
  have hsteady :
      ∑ t ∈ Finset.range (T + 1), 330 * α ^ 2 * (τ : ℝ) * B * wBar t =
        330 * α ^ 2 * (τ : ℝ) * B * W := by
    rw [← Finset.mul_sum]; rfl
  have h1_le_inv_r : 1 ≤ r⁻¹ := (one_le_inv₀ hr_pos).mpr hr_le_one
  have hB_le_tran : B ≤ 330 * B / r := by
    have hBr : B ≤ B * r⁻¹ := le_mul_of_one_le_right hB_nn h1_le_inv_r
    rw [← div_eq_mul_inv] at hBr
    have hnonneg : 0 ≤ B / r := div_nonneg hB_nn hr_pos.le
    have h330 : 330 * B / r = 330 * (B / r) := by ring
    linarith
  have hcomb : α * r * ∑ t ∈ Finset.range (T + 1), wBar t * s t ≤
      990 * B / r + 330 * α ^ 2 * (τ : ℝ) * B * W := by
    have hsplit990 : 990 * B / r = 330 * B / r + 660 * B / r := by ring
    linarith
  have hW_inv_le : W⁻¹ ≤ q ^ (T + 1) := by
    have hwT : (q ^ (T + 1))⁻¹ ≤ W := tdAvgRawWeight_le_tdAvgWeightSum hαr_lt le_rfl
    simpa using inv_anti₀ (inv_pos.mpr (pow_pos hq_pos (T + 1))) hwT
  have hq_exp : q ^ (T + 1) ≤ Real.exp (-α * r * ((T + 1 : ℕ) : ℝ)) := by
    have h1 := one_sub_pow_le_exp_neg hαr_lt.le (T + 1)
    have heq : (-(T + 1 : ℕ) : ℝ) * (α * r) = -α * r * ((T + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [← heq]; exact h1
  have hdiv_pos : 0 < α * r * W := mul_pos (mul_pos hα hr_pos) hW_pos
  have hsum_eq :
      ∑ t ∈ Finset.range (T + 1), tdAvgWeight α r T t * s t =
        (∑ t ∈ Finset.range (T + 1), wBar t * s t) / W := by
    dsimp only [wBar, W]
    simp_rw [tdAvgWeight_def, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [hsum_eq]
  have hdiv_le : (∑ t ∈ Finset.range (T + 1), wBar t * s t) / W ≤
      (990 * B / r + 330 * α ^ 2 * (τ : ℝ) * B * W) / (α * r * W) := by
    rw [div_le_div_iff₀ hW_pos hdiv_pos]
    have hmul := mul_le_mul_of_nonneg_right hcomb hW_pos.le
    calc (∑ t ∈ Finset.range (T + 1), wBar t * s t) * (α * r * W)
        = (α * r * ∑ t ∈ Finset.range (T + 1), wBar t * s t) * W := by ring
      _ ≤ (990 * B / r + 330 * α ^ 2 * (τ : ℝ) * B * W) * W := hmul
  have hsplit_div : (990 * B / r + 330 * α ^ 2 * (τ : ℝ) * B * W) / (α * r * W) =
      (990 * B / (α * r ^ 2)) * W⁻¹ + 330 * α * (τ : ℝ) * B / r := by
    have hα0 : α ≠ 0 := hα.ne'
    have hr0 : r ≠ 0 := hr_pos.ne'
    have hW0 : W ≠ 0 := hW_pos.ne'
    field_simp
  have hfirst_le : (990 * B / (α * r ^ 2)) * W⁻¹ ≤
      (990 * B / (α * r ^ 2)) * Real.exp (-α * r * ((T + 1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left (hW_inv_le.trans hq_exp) (by positivity)
  linarith

/-- Step-size map $\Phi(\tau) \triangleq \min\big\{\frac{\ln \max\{e, A(T+1)^2 / \tau\}}{A(T+1)},
\frac{\omega(1-\gamma)}{C \tau}\big\}$ from `main.tex` lines 537--545. -/
private noncomputable def avgStepMap [DecidableEq S] [NeZero K]
    (π : S → ℝ) (T : ℕ) (C : ℝ) (τ : ℕ) : ℝ :=
  min
    (Real.log (max (Real.exp 1) (tdAvgRate M F π * ((T + 1 : ℕ) : ℝ) ^ 2 / (τ : ℝ))) /
      (tdAvgRate M F π * ((T + 1 : ℕ) : ℝ)))
    (F.minEig π * (1 - M.discount) / (C * (τ : ℝ)))

private lemma avgStepMap_pos [DecidableEq S] [NeZero K] {π : S → ℝ} (hπ_pos : ∀ s : S, 0 < π s)
    (T : ℕ) {C : ℝ} (hC : 0 < C) {τ : ℕ} (hτ : 1 ≤ τ) :
    0 < avgStepMap M F π T C τ := by
  have hr_pos : 0 < tdAvgRate M F π := tdAvgRate_pos M F hπ_pos
  have hω_pos : 0 < F.minEig π := F.minEig_pos hπ_pos
  have hγ_pos : 0 < 1 - M.discount := sub_pos.mpr M.discount_lt_one
  have hT_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := by exact_mod_cast hτ
  have hlog_ge : 1 ≤ Real.log (max (Real.exp 1)
      (tdAvgRate M F π * ((T + 1 : ℕ) : ℝ) ^ 2 / (τ : ℝ))) := by
    have hmax : Real.exp 1 ≤ max (Real.exp 1)
        (tdAvgRate M F π * ((T + 1 : ℕ) : ℝ) ^ 2 / (τ : ℝ)) := le_max_left _ _
    simpa using Real.log_le_log (Real.exp_pos 1) hmax
  rw [avgStepMap]
  exact lt_min (div_pos (by linarith) (mul_pos hr_pos hT_pos))
    (div_pos (mul_pos hω_pos hγ_pos) (mul_pos hC hτ_pos))

private lemma avgStepMap_antitone [DecidableEq S] [NeZero K] {π : S → ℝ}
    (hπ_pos : ∀ s : S, 0 < π s) (T : ℕ) {C : ℝ} (hC : 0 < C)
    {τ₁ τ₂ : ℕ} (hτ₁ : 1 ≤ τ₁) (hle : τ₁ ≤ τ₂) :
    avgStepMap M F π T C τ₂ ≤ avgStepMap M F π T C τ₁ := by
  have hr_pos : 0 < tdAvgRate M F π := tdAvgRate_pos M F hπ_pos
  have hω_pos : 0 < F.minEig π := F.minEig_pos hπ_pos
  have hγ_pos : 0 < 1 - M.discount := sub_pos.mpr M.discount_lt_one
  have hT_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
  have hτ₁_pos : (0 : ℝ) < (τ₁ : ℝ) := by exact_mod_cast hτ₁
  have hτ₁₂ : (τ₁ : ℝ) ≤ (τ₂ : ℝ) := Nat.cast_le.mpr hle
  rw [avgStepMap, avgStepMap]
  refine min_le_min ?_ ?_
  · refine div_le_div_of_nonneg_right ?_ (mul_pos hr_pos hT_pos).le
    refine Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 1) (le_max_left _ _)) ?_
    refine max_le (le_max_left _ _) ?_
    refine le_trans ?_ (le_max_right _ _)
    exact div_le_div_of_nonneg_left (by positivity) hτ₁_pos hτ₁₂
  · exact div_le_div_of_nonneg_left (mul_pos hω_pos hγ_pos).le
      (mul_pos hC hτ₁_pos) (mul_le_mul_of_nonneg_left hτ₁₂ hC.le)

/-- Discrete fixed-point existence for the mixing-time-dependent step-size rule (`main.tex` lines
537--545). -/
private lemma exists_avgStepSize [DecidableEq S] [Nonempty S]
    (hIrr : (M.policyMatrix μ).IsIrreducible) (hAp : (M.policyMatrix μ).IsAperiodic)
    {π : S → ℝ} (hπ_stat : IsStationaryMeasure (M.policyMatrix μ) π)
    (hπ_prob : IsProbDist π) (hπ_pos : ∀ s : S, 0 < π s) [NeZero K]
    (T : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ α : ℝ, 0 < α ∧ α = avgStepMap M F π T C (mixingTimeTD M μ F π α) := by
  obtain ⟨hne, Kmix, hKmix_pos, hKmix⟩ :=
    exists_mixingTimeTD_le_mul_log M μ F hIrr hAp hπ_stat hπ_prob
  set r : ℝ := tdAvgRate M F π
  set c : ℝ := F.minEig π * (1 - M.discount) / C
  have hr_pos : 0 < r := tdAvgRate_pos M F hπ_pos
  have hc_pos : 0 < c := by
    have hω := F.minEig_pos hπ_pos
    have hγ : 0 < 1 - M.discount := sub_pos.mpr M.discount_lt_one
    positivity
  set Mmax : ℕ :=
    Nat.ceil (c * r * ((T + 1 : ℕ) : ℝ)) + Nat.ceil (2 * c) +
      Nat.ceil ((2 * Kmix) ^ 2 / c) + 1
  have hMmax_pos : 1 ≤ Mmax := by omega
  have hMmax_real_pos : (0 : ℝ) < (Mmax : ℝ) := by exact_mod_cast hMmax_pos
  have hMmax_ge1 : c * r * ((T + 1 : ℕ) : ℝ) ≤ (Mmax : ℝ) := by
    have h1 := Nat.le_ceil (c * r * ((T + 1 : ℕ) : ℝ))
    have h2 : (Nat.ceil (c * r * ((T + 1 : ℕ) : ℝ)) : ℝ) ≤ (Mmax : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (c * r * ((T + 1 : ℕ) : ℝ)) ≤ Mmax)
    exact h1.trans h2
  have hMmax_ge2 : 2 * c ≤ (Mmax : ℝ) := by
    have h1 := Nat.le_ceil (2 * c)
    have h2 : (Nat.ceil (2 * c) : ℝ) ≤ (Mmax : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (2 * c) ≤ Mmax)
    exact h1.trans h2
  have hMmax_ge3 : (2 * Kmix) ^ 2 / c ≤ (Mmax : ℝ) := by
    have h1 := Nat.le_ceil ((2 * Kmix) ^ 2 / c)
    have h2 : (Nat.ceil ((2 * Kmix) ^ 2 / c) : ℝ) ≤ (Mmax : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil ((2 * Kmix) ^ 2 / c) ≤ Mmax)
    exact h1.trans h2
  set αM : ℝ := avgStepMap M F π T C Mmax
  have hαM_eq : αM = c / (Mmax : ℝ) := by
    have hlog_ge : 1 ≤ Real.log (max (Real.exp 1)
        (r * ((T + 1 : ℕ) : ℝ) ^ 2 / (Mmax : ℝ))) := by
      have hmax : Real.exp 1 ≤ max (Real.exp 1)
          (r * ((T + 1 : ℕ) : ℝ) ^ 2 / (Mmax : ℝ)) := le_max_left _ _
      simpa using Real.log_le_log (Real.exp_pos 1) hmax
    have hbranch : c / (Mmax : ℝ) ≤
        Real.log (max (Real.exp 1) (r * ((T + 1 : ℕ) : ℝ) ^ 2 / (Mmax : ℝ))) /
          (r * ((T + 1 : ℕ) : ℝ)) := by
      have hrT_pos : 0 < r * ((T + 1 : ℕ) : ℝ) := by positivity
      have hdiv1 : c / (Mmax : ℝ) ≤ 1 / (r * ((T + 1 : ℕ) : ℝ)) := by
        rw [div_le_div_iff₀ hMmax_real_pos hrT_pos]; linarith
      have hdiv2 : 1 / (r * ((T + 1 : ℕ) : ℝ)) ≤
          Real.log (max (Real.exp 1) (r * ((T + 1 : ℕ) : ℝ) ^ 2 / (Mmax : ℝ))) /
            (r * ((T + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right hlog_ge hrT_pos.le
      exact hdiv1.trans hdiv2
    have hrhs : F.minEig π * (1 - M.discount) / (C * (Mmax : ℝ)) = c / (Mmax : ℝ) := by
      rw [div_div]
    dsimp only [αM]
    rw [avgStepMap, hrhs]
    exact min_eq_right hbranch
  have hαM_pos : 0 < αM := avgStepMap_pos M F hπ_pos T hC hMmax_pos
  have hαM_half : αM ≤ 1 / 2 := by
    rw [hαM_eq, div_le_iff₀ hMmax_real_pos]; linarith
  have htauM_le : mixingTimeTD M μ F π αM ≤ Mmax := by
    have hlog_bound : Kmix * Real.log (1 / αM) ≤ (Mmax : ℝ) := by
      have hinv : 1 / αM = (Mmax : ℝ) / c := by rw [hαM_eq, one_div_div]
      have hu_pos : 0 < (Mmax : ℝ) / c := div_pos hMmax_real_pos hc_pos
      have hsqrt_pos : 0 < √((Mmax : ℝ) / c) := Real.sqrt_pos.mpr hu_pos
      have hlog_sqrt : Real.log ((Mmax : ℝ) / c) ≤ 2 * √((Mmax : ℝ) / c) := by
        have hsq : (√((Mmax : ℝ) / c)) ^ 2 = (Mmax : ℝ) / c := Real.sq_sqrt hu_pos.le
        have h1 : Real.log ((Mmax : ℝ) / c) = (2 : ℕ) * Real.log (√((Mmax : ℝ) / c)) := by
          conv_lhs => rw [← hsq]
          exact Real.log_pow (√((Mmax : ℝ) / c)) 2
        have h2 : Real.log (√((Mmax : ℝ) / c)) ≤ √((Mmax : ℝ) / c) - 1 :=
          Real.log_le_sub_one_of_pos hsqrt_pos
        linarith
      have hmul_le : Kmix * (2 * √((Mmax : ℝ) / c)) ≤ (Mmax : ℝ) := by
        have hsq_le : (2 * Kmix * √((Mmax : ℝ) / c)) ^ 2 ≤ (Mmax : ℝ) ^ 2 := by
          have h4 : (2 * Kmix) ^ 2 ≤ c * (Mmax : ℝ) := by
            linarith [(div_le_iff₀ hc_pos).mp hMmax_ge3]
          calc (2 * Kmix * √((Mmax : ℝ) / c)) ^ 2
              = (2 * Kmix) ^ 2 * (√((Mmax : ℝ) / c)) ^ 2 := by ring
            _ = (2 * Kmix) ^ 2 * ((Mmax : ℝ) / c) := by rw [Real.sq_sqrt hu_pos.le]
            _ ≤ (c * (Mmax : ℝ)) * ((Mmax : ℝ) / c) :=
                mul_le_mul_of_nonneg_right h4 hu_pos.le
            _ = (Mmax : ℝ) ^ 2 := by
                have hc0 : c ≠ 0 := hc_pos.ne'
                field_simp
        have habs := abs_le_of_sq_le_sq' hsq_le hMmax_real_pos.le
        linarith [habs.2]
      rw [hinv]
      exact (mul_le_mul_of_nonneg_left hlog_sqrt hKmix_pos.le).trans hmul_le
    exact Nat.cast_le.mp ((hKmix hαM_pos hαM_half).trans hlog_bound)
  let seq : ℕ → ℕ :=
    Nat.rec 1 fun _ prev ↦ mixingTimeTD M μ F π (avgStepMap M F π T C prev)
  have hseq_bounds : ∀ n : ℕ, 1 ≤ seq n ∧ seq n ≤ Mmax := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, hMmax_pos⟩
    | succ n ih =>
      have hαn : 0 < avgStepMap M F π T C (seq n) := avgStepMap_pos M F hπ_pos T hC ih.1
      have h1 : 1 ≤ seq (n + 1) := one_le_mixingTimeTD M μ F (hne hαn)
      have hanti : avgStepMap M F π T C Mmax ≤ avgStepMap M F π T C (seq n) :=
        avgStepMap_antitone M F hπ_pos T hC ih.1 ih.2
      have htau_anti : seq (n + 1) ≤ mixingTimeTD M μ F π αM :=
        mixingTimeTD_antitone M μ F hanti (hne hαM_pos)
      exact ⟨h1, htau_anti.trans htauM_le⟩
  have hseq_mono : ∀ n : ℕ, seq n ≤ seq (n + 1) := by
    intro n
    induction n with
    | zero => exact (hseq_bounds 1).1
    | succ n ih =>
      have hα_succ : 0 < avgStepMap M F π T C (seq (n + 1)) :=
        avgStepMap_pos M F hπ_pos T hC (hseq_bounds (n + 1)).1
      have hanti : avgStepMap M F π T C (seq (n + 1)) ≤ avgStepMap M F π T C (seq n) :=
        avgStepMap_antitone M F hπ_pos T hC (hseq_bounds n).1 ih
      exact mixingTimeTD_antitone M μ F hanti (hne hα_succ)
  have hex_eq : ∃ n ≤ Mmax, seq (n + 1) = seq n := by
    by_contra! hne_eq
    have hlt : ∀ n ≤ Mmax, seq n + 1 ≤ seq (n + 1) := by
      intro n hn
      have hle := hseq_mono n
      have hne' := hne_eq n hn
      omega
    have hgrow : ∀ n ≤ Mmax + 1, n + 1 ≤ seq n := by
      intro n
      induction n with
      | zero => intro _; exact (hseq_bounds 0).1
      | succ n ih =>
        intro hn
        have hn' : n ≤ Mmax := by omega
        have h1 := ih (by omega)
        have h2 := hlt n hn'
        omega
    have hcontra := hgrow Mmax (Nat.le_succ Mmax)
    have hbd := (hseq_bounds Mmax).2
    omega
  obtain ⟨n, _, hn_eq⟩ := hex_eq
  refine ⟨avgStepMap M F π T C (seq n), avgStepMap_pos M F hπ_pos T hC (hseq_bounds n).1, ?_⟩
  change avgStepMap M F π T C (seq n) = avgStepMap M F π T C (seq (n + 1))
  rw [hn_eq]

/-- **Theorem `\ref{thm:avgiterate}` (`\eqref{eqn:avgiteratebnd}`, Iterate-averaged value-function
convergence):**
for any horizon $T \ge 0$, there exists a constant step-size $\alpha > 0$ satisfying
$\alpha \le \frac{\omega (1 - \gamma)}{338 \, \tau_\alpha}$ (`\eqref{eqn:step-size}` with the
universal constant $C = 338$ from Theorem `\ref{thm:ind_main}`) such that
$$\mathbb{E}\big[\|\hat{V}_{\bar{\theta}_T} - \hat{V}_{\theta^*}\|_D^2\big] \le
\frac{1338480 \, B \, \tau_\alpha}{\omega^3 (1 - \gamma)^3}
\exp\!\left(-\frac{\omega^2 (1 - \gamma)^2 (T + 1)}{676 \, \tau_\alpha}\right) +
\frac{9240 \, \tau_\alpha B \ln \max\big\{e, \tfrac{1}{2}\omega(1-\gamma)(T+1)^2\big\}}
{\omega^2 (1 - \gamma)^2 (T + 1)}.$$ -/
theorem tdAvgIterate_approxValue_err_le [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (ν : Measure S) [IsProbabilityMeasure ν]
    (hIrr : (M.policyMatrix μ).IsIrreducible) (hAp : (M.policyMatrix μ).IsAperiodic)
    {π : S → ℝ} (hπ_stat : IsStationaryMeasure (M.policyMatrix μ) π)
    (hπ_prob : IsProbDist π) (hπ_pos : ∀ s : S, 0 < π s) [NeZero K]
    {rBar : ℝ} (hR : ∀ u : S, |M.policyReward μ u| ≤ rBar)
    {θStar : EuclideanSpace ℝ (Fin K)} (hStar : steadyTdDirection M μ F π θStar = 0)
    (θ₀ : EuclideanSpace ℝ (Fin K)) (T : ℕ) :
    ∃ α : ℝ, 0 < α ∧
      α ≤ F.minEig π * (1 - M.discount) / (338 * (mixingTimeTD M μ F π α : ℝ)) ∧
      (∫ ω : ℕ → S, LinearFeatureMap.dNormSq π
          (F.approxValue (tdAvgIterate M μ F α (tdAvgRate M F π) θ₀ T ω) -
            F.approxValue θStar) ∂markovChainLaw ν (M.policyKernel μ)) ≤
        (3960 * 338 * tdBound θ₀ θStar rBar * (mixingTimeTD M μ F π α : ℝ) /
            (F.minEig π * (1 - M.discount)) ^ 3) *
          Real.exp (-(F.minEig π ^ 2 * (1 - M.discount) ^ 2 * ((T + 1 : ℕ) : ℝ)) /
            (2 * 338 * (mixingTimeTD M μ F π α : ℝ))) +
        9240 * (mixingTimeTD M μ F π α : ℝ) * tdBound θ₀ θStar rBar *
          Real.log (max (Real.exp 1) (tdAvgRate M F π * ((T + 1 : ℕ) : ℝ) ^ 2)) /
          (F.minEig π ^ 2 * (1 - M.discount) ^ 2 * ((T + 1 : ℕ) : ℝ)) := by
  obtain ⟨α, hα_pos, hα_eq⟩ :=
    exists_avgStepSize M μ F hIrr hAp hπ_stat hπ_prob hπ_pos T (by norm_num : (0 : ℝ) < 338)
  set P_path : Measure (ℕ → S) := markovChainLaw ν (M.policyKernel μ)
  have hP_prob : IsProbabilityMeasure P_path := inferInstance
  set τ : ℕ := mixingTimeTD M μ F π α
  set ω_min : ℝ := F.minEig π
  set γ : ℝ := M.discount
  set B : ℝ := tdBound θ₀ θStar rBar
  set r : ℝ := tdAvgRate M F π
  have hne := mixingTimeTD_nonempty M μ F hIrr hAp hπ_stat hπ_prob hα_pos
  have hτ_pos : 1 ≤ τ := one_le_mixingTimeTD M μ F hne
  have hτ_real_pos : (0 : ℝ) < (τ : ℝ) := by exact_mod_cast hτ_pos
  have h1_le_τ : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ_pos
  have hω_pos : 0 < ω_min := F.minEig_pos hπ_pos
  have hγ_pos : 0 < 1 - γ := sub_pos.mpr M.discount_lt_one
  have hr_pos : 0 < r := tdAvgRate_pos M F hπ_pos
  have hωγ_pos : 0 < ω_min * (1 - γ) := mul_pos hω_pos hγ_pos
  have hT_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
  have hstep : α ≤ ω_min * (1 - γ) / (338 * (τ : ℝ)) := by
    rw [hα_eq, avgStepMap]; exact min_le_right _ _
  refine ⟨α, hα_pos, hstep, ?_⟩
  have hstep338 : 338 * α * (τ : ℝ) ≤ 2 * r := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 338 * (τ : ℝ))).mp hstep
    dsimp only [r]; rw [tdAvgRate_def]; linarith
  have hr_le_half : r ≤ 1 / 2 := tdAvgRate_le_half M F hπ_prob
  have hαr_lt : α * r < 1 := by nlinarith
  have hjensen_pt : ∀ path : ℕ → S,
      LinearFeatureMap.dNormSq π
          (F.approxValue (tdAvgIterate M μ F α r θ₀ T path) - F.approxValue θStar) ≤
        ∑ t ∈ Finset.range (T + 1),
          tdAvgWeight α r T t *
            LinearFeatureMap.dNormSq π
              (F.approxValue (tdIterate M μ F α θ₀ t path) - F.approxValue θStar) := by
    intro path
    have hV_sum : F.approxValue (tdAvgIterate M μ F α r θ₀ T path) =
        ∑ t ∈ Finset.range (T + 1),
          tdAvgWeight α r T t • F.approxValue (tdIterate M μ F α θ₀ t path) := by
      rw [tdAvgIterate_def, ← F.approxValueLinear_apply, map_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [LinearMap.map_smul, F.approxValueLinear_apply]
    rw [hV_sum]
    exact LinearFeatureMap.dNormSq_sum_sub_le (Finset.range (T + 1)) hπ_prob.nonneg
      (fun t _ ↦ tdAvgWeight_nonneg hαr_lt T t) (sum_tdAvgWeight hαr_lt T)
      (fun t ↦ F.approxValue (tdIterate M μ F α θ₀ t path)) (F.approxValue θStar)
  have hlhs_int : Integrable (fun path : ℕ → S ↦
      LinearFeatureMap.dNormSq π
        (F.approxValue (tdAvgIterate M μ F α r θ₀ T path) - F.approxValue θStar)) P_path := by
    have hfac : FactorsThroughPrefix T (fun path : ℕ → S ↦
        LinearFeatureMap.dNormSq π
          (F.approxValue (tdAvgIterate M μ F α r θ₀ T path) - F.approxValue θStar)) := by
      refine factorsThroughPrefix_comp ?_
        fun θ ↦ LinearFeatureMap.dNormSq π (F.approxValue θ - F.approxValue θStar)
      refine factorsThroughPrefix_sum (Finset.range (T + 1)) fun t ht ↦ ?_
      have ht_le : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      exact factorsThroughPrefix_comp
        (factorsThroughPrefix_mono ht_le (factorsThroughPrefix_tdIterate M μ F α θ₀ t))
        (tdAvgWeight α r T t • ·)
    exact hfac.integrable
  have hterm_int : ∀ t ∈ Finset.range (T + 1), Integrable (fun path : ℕ → S ↦
      tdAvgWeight α r T t *
        LinearFeatureMap.dNormSq π
          (F.approxValue (tdIterate M μ F α θ₀ t path) - F.approxValue θStar)) P_path :=
    fun t _ ↦
      (factorsThroughPrefix_comp (factorsThroughPrefix_tdIterate M μ F α θ₀ t)
        fun θ ↦ LinearFeatureMap.dNormSq π
          (F.approxValue θ - F.approxValue θStar)).integrable.const_mul
        (tdAvgWeight α r T t)
  have hrhs_int : Integrable (fun path : ℕ → S ↦ ∑ t ∈ Finset.range (T + 1),
      tdAvgWeight α r T t *
        LinearFeatureMap.dNormSq π
          (F.approxValue (tdIterate M μ F α θ₀ t path) - F.approxValue θStar)) P_path :=
    integrable_finset_sum_avg (Finset.range (T + 1)) hterm_int
  have hexp_jensen :
      (∫ path : ℕ → S, LinearFeatureMap.dNormSq π
          (F.approxValue (tdAvgIterate M μ F α r θ₀ T path) - F.approxValue θStar) ∂P_path) ≤
        ∑ t ∈ Finset.range (T + 1),
          tdAvgWeight α r T t * tdApproxErr M μ F P_path π α θ₀ θStar t := by
    have hmono := integral_mono hlhs_int hrhs_int hjensen_pt
    have hsum_int := integral_finset_sum_avg (Finset.range (T + 1)) hterm_int
    have hpull : ∀ t : ℕ,
        (∫ path : ℕ → S, tdAvgWeight α r T t *
          LinearFeatureMap.dNormSq π
            (F.approxValue (tdIterate M μ F α θ₀ t path) - F.approxValue θStar) ∂P_path) =
          tdAvgWeight α r T t * tdApproxErr M μ F P_path π α θ₀ θStar t := fun t ↦ by
      rw [integral_const_mul, tdApproxErr_def]
    rw [hsum_int] at hmono
    simpa [hpull] using hmono
  have hwsum := weighted_sum_approxValue_err_le M μ F ν hπ_prob hπ_pos hπ_stat hR hStar
    hα_pos hstep hne θ₀ T
  set lam : ℝ := max (Real.exp 1) (r * ((T + 1 : ℕ) : ℝ) ^ 2 / (τ : ℝ))
  set Llog : ℝ := Real.log (max (Real.exp 1) (r * ((T + 1 : ℕ) : ℝ) ^ 2))
  have hlam_ge_e : Real.exp 1 ≤ lam := le_max_left _ _
  have hlog_lam_ge : 1 ≤ Real.log lam := by
    simpa using Real.log_le_log (Real.exp_pos 1) hlam_ge_e
  have hlog_lam_le : Real.log lam ≤ Llog := by
    refine Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 1) hlam_ge_e) ?_
    refine max_le (le_max_left _ _) ?_
    refine le_trans ?_ (le_max_right _ _)
    exact div_le_self (by positivity) h1_le_τ
  have hLlog_pos : 1 ≤ Llog := hlog_lam_ge.trans hlog_lam_le
  have hr_sq_eq : r ^ 2 = ω_min ^ 2 * (1 - γ) ^ 2 / 4 := by
    dsimp only [r]; rw [tdAvgRate_def]; ring
  have hsecond_le : 330 * α * (τ : ℝ) * B / r ≤
      5280 * (τ : ℝ) * B * Llog / (ω_min ^ 2 * (1 - γ) ^ 2 * ((T + 1 : ℕ) : ℝ)) := by
    have hα_le_log : α ≤ Real.log lam / (r * ((T + 1 : ℕ) : ℝ)) := by
      rw [hα_eq, avgStepMap]; exact min_le_left _ _
    have hB_nn : 0 ≤ B := (tdBound_pos θ₀ θStar rBar).le
    have h1 : 330 * α * (τ : ℝ) * B / r ≤
        330 * (Real.log lam / (r * ((T + 1 : ℕ) : ℝ))) * (τ : ℝ) * B / r := by gcongr
    have h2 : 330 * (Real.log lam / (r * ((T + 1 : ℕ) : ℝ))) * (τ : ℝ) * B / r =
        1320 * (τ : ℝ) * B * Real.log lam / (ω_min ^ 2 * (1 - γ) ^ 2 * ((T + 1 : ℕ) : ℝ)) := by
      have hr0 : r ≠ 0 := hr_pos.ne'
      have hω0 : ω_min ≠ 0 := hω_pos.ne'
      have hγ0 : 1 - γ ≠ 0 := hγ_pos.ne'
      have hT0 : ((T + 1 : ℕ) : ℝ) ≠ 0 := hT_pos.ne'
      have hr2 : r * r = ω_min ^ 2 * (1 - γ) ^ 2 / 4 := by rw [← sq, hr_sq_eq]
      calc 330 * (Real.log lam / (r * ((T + 1 : ℕ) : ℝ))) * (τ : ℝ) * B / r
          = 330 * (τ : ℝ) * B * Real.log lam / ((r * r) * ((T + 1 : ℕ) : ℝ)) := by
              field_simp
        _ = 1320 * (τ : ℝ) * B * Real.log lam /
              (ω_min ^ 2 * (1 - γ) ^ 2 * ((T + 1 : ℕ) : ℝ)) := by
              rw [hr2]; field_simp; ring
    have h3 : 1320 * (τ : ℝ) * B * Real.log lam /
          (ω_min ^ 2 * (1 - γ) ^ 2 * ((T + 1 : ℕ) : ℝ)) ≤
        1320 * (τ : ℝ) * B * Llog / (ω_min ^ 2 * (1 - γ) ^ 2 * ((T + 1 : ℕ) : ℝ)) := by gcongr
    have h4 : 1320 * (τ : ℝ) * B * Llog / (ω_min ^ 2 * (1 - γ) ^ 2 * ((T + 1 : ℕ) : ℝ)) ≤
        5280 * (τ : ℝ) * B * Llog / (ω_min ^ 2 * (1 - γ) ^ 2 * ((T + 1 : ℕ) : ℝ)) := by
      have hnonneg :
          0 ≤ (τ : ℝ) * B * Llog / (ω_min ^ 2 * (1 - γ) ^ 2 * ((T + 1 : ℕ) : ℝ)) := by
        positivity
      have hrew : ∀ c : ℝ,
          c * (τ : ℝ) * B * Llog / (ω_min ^ 2 * (1 - γ) ^ 2 * ((T + 1 : ℕ) : ℝ)) =
            c * ((τ : ℝ) * B * Llog /
              (ω_min ^ 2 * (1 - γ) ^ 2 * ((T + 1 : ℕ) : ℝ))) := fun c ↦ by ring
      rw [hrew 1320, hrew 5280]; linarith
    exact (h1.trans_eq h2).trans (h3.trans h4)
  set C₁ : ℝ := 3960 * 338 * B * (τ : ℝ) / (ω_min * (1 - γ)) ^ 3
  set E_exp : ℝ := Real.exp (-(ω_min ^ 2 * (1 - γ) ^ 2 * ((T + 1 : ℕ) : ℝ)) /
    (2 * 338 * (τ : ℝ)))
  have hfirst_le :
      (990 * B / (α * r ^ 2)) * Real.exp (-α * r * ((T + 1 : ℕ) : ℝ)) ≤
        C₁ * E_exp +
          3960 * (τ : ℝ) * B * Llog / (ω_min ^ 2 * (1 - γ) ^ 2 * ((T + 1 : ℕ) : ℝ)) := by
    have hB_nn : 0 ≤ B := (tdBound_pos θ₀ θStar rBar).le
    rcases le_or_gt (Real.log lam / (r * ((T + 1 : ℕ) : ℝ)))
        (ω_min * (1 - γ) / (338 * (τ : ℝ))) with hcase1 | hcase2
    · have hα_c1 : α = Real.log lam / (r * ((T + 1 : ℕ) : ℝ)) := by
        rw [hα_eq, avgStepMap]; exact min_eq_left hcase1
      have hexp_eq : Real.exp (-α * r * ((T + 1 : ℕ) : ℝ)) = lam⁻¹ := by
        have hr0 : r ≠ 0 := hr_pos.ne'
        have hT0 : ((T + 1 : ℕ) : ℝ) ≠ 0 := hT_pos.ne'
        have harg : -α * r * ((T + 1 : ℕ) : ℝ) = -Real.log lam := by
          rw [hα_c1]; field_simp
        rw [harg, Real.exp_neg, Real.exp_log (lt_of_lt_of_le (Real.exp_pos 1) hlam_ge_e)]
      have hlam_inv_le : lam⁻¹ ≤ (τ : ℝ) / (r * ((T + 1 : ℕ) : ℝ) ^ 2) := by
        have hle_lam : r * ((T + 1 : ℕ) : ℝ) ^ 2 / (τ : ℝ) ≤ lam := le_max_right _ _
        have hpos_rhs : 0 < r * ((T + 1 : ℕ) : ℝ) ^ 2 / (τ : ℝ) := by positivity
        simpa [inv_div] using inv_anti₀ hpos_rhs hle_lam
      have hα_inv_le : (α * r ^ 2)⁻¹ ≤ ((T + 1 : ℕ) : ℝ) / r := by
        rw [hα_c1]
        have hr0 : r ≠ 0 := hr_pos.ne'
        have hT0 : ((T + 1 : ℕ) : ℝ) ≠ 0 := hT_pos.ne'
        have heq : (Real.log lam / (r * ((T + 1 : ℕ) : ℝ)) * r ^ 2)⁻¹ =
            ((T + 1 : ℕ) : ℝ) / (r * Real.log lam) := by field_simp
        rw [heq]
        exact div_le_div_of_nonneg_left hT_pos.le hr_pos
          (le_mul_of_one_le_right hr_pos.le hlog_lam_ge)
      have hc1_bound :
          (990 * B / (α * r ^ 2)) * Real.exp (-α * r * ((T + 1 : ℕ) : ℝ)) ≤
            3960 * (τ : ℝ) * B * Llog / (ω_min ^ 2 * (1 - γ) ^ 2 * ((T + 1 : ℕ) : ℝ)) := by
        rw [hexp_eq, div_eq_mul_inv (990 * B)]
        have hmul : (990 * B) * (α * r ^ 2)⁻¹ * lam⁻¹ ≤
            (990 * B) * (((T + 1 : ℕ) : ℝ) / r) * ((τ : ℝ) / (r * ((T + 1 : ℕ) : ℝ) ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hα_inv_le (by positivity))
            hlam_inv_le (inv_nonneg.mpr (lt_of_lt_of_le (Real.exp_pos 1) hlam_ge_e).le)
            (by positivity)
        have heq_alg :
            (990 * B) * (((T + 1 : ℕ) : ℝ) / r) * ((τ : ℝ) / (r * ((T + 1 : ℕ) : ℝ) ^ 2)) =
              3960 * (τ : ℝ) * B / (ω_min ^ 2 * (1 - γ) ^ 2 * ((T + 1 : ℕ) : ℝ)) := by
          have hr0 : r ≠ 0 := hr_pos.ne'
          have hT0 : ((T + 1 : ℕ) : ℝ) ≠ 0 := hT_pos.ne'
          have hr2 : r * r = ω_min ^ 2 * (1 - γ) ^ 2 / 4 := by rw [← sq, hr_sq_eq]
          calc (990 * B) * (((T + 1 : ℕ) : ℝ) / r) * ((τ : ℝ) / (r * ((T + 1 : ℕ) : ℝ) ^ 2))
              = 990 * (τ : ℝ) * B / ((r * r) * ((T + 1 : ℕ) : ℝ)) := by field_simp
            _ = 3960 * (τ : ℝ) * B / (ω_min ^ 2 * (1 - γ) ^ 2 * ((T + 1 : ℕ) : ℝ)) := by
                  rw [hr2]; field_simp; ring
        have hle_log :
            3960 * (τ : ℝ) * B / (ω_min ^ 2 * (1 - γ) ^ 2 * ((T + 1 : ℕ) : ℝ)) ≤
              3960 * (τ : ℝ) * B * Llog / (ω_min ^ 2 * (1 - γ) ^ 2 * ((T + 1 : ℕ) : ℝ)) := by
          have h1 : 3960 * (τ : ℝ) * B ≤ 3960 * (τ : ℝ) * B * Llog :=
            le_mul_of_one_le_right (by positivity) hLlog_pos
          exact div_le_div_of_nonneg_right h1 (by positivity)
        exact (hmul.trans_eq heq_alg).trans hle_log
      have hC1_nn : 0 ≤ C₁ * E_exp := by positivity
      linarith
    · have hα_c2 : α = ω_min * (1 - γ) / (338 * (τ : ℝ)) := by
        rw [hα_eq, avgStepMap]; exact min_eq_right hcase2.le
      have hexp_c2 : Real.exp (-α * r * ((T + 1 : ℕ) : ℝ)) = E_exp := by
        congr 1; rw [hα_c2]; dsimp only [r]; rw [tdAvgRate_def]; ring
      have hcoeff_c2 : 990 * B / (α * r ^ 2) = C₁ := by
        have hω0 : ω_min ≠ 0 := hω_pos.ne'
        have hγ0 : 1 - γ ≠ 0 := hγ_pos.ne'
        have hτ0 : (τ : ℝ) ≠ 0 := hτ_real_pos.ne'
        rw [hα_c2, hr_sq_eq,
          show C₁ = 3960 * 338 * B * (τ : ℝ) / (ω_min * (1 - γ)) ^ 3 from rfl]
        field_simp; ring
      rw [hexp_c2, hcoeff_c2]
      have hrem_nn : 0 ≤
          3960 * (τ : ℝ) * B * Llog / (ω_min ^ 2 * (1 - γ) ^ 2 * ((T + 1 : ℕ) : ℝ)) := by
        positivity
      linarith
  have hcombine_tail :
      3960 * (τ : ℝ) * B * Llog / (ω_min ^ 2 * (1 - γ) ^ 2 * ((T + 1 : ℕ) : ℝ)) +
          5280 * (τ : ℝ) * B * Llog / (ω_min ^ 2 * (1 - γ) ^ 2 * ((T + 1 : ℕ) : ℝ)) =
        9240 * (τ : ℝ) * B * Llog / (ω_min ^ 2 * (1 - γ) ^ 2 * ((T + 1 : ℕ) : ℝ)) := by ring
  calc (∫ path : ℕ → S, LinearFeatureMap.dNormSq π
          (F.approxValue (tdAvgIterate M μ F α r θ₀ T path) - F.approxValue θStar) ∂P_path)
      ≤ ∑ t ∈ Finset.range (T + 1),
          tdAvgWeight α r T t * tdApproxErr M μ F P_path π α θ₀ θStar t := hexp_jensen
    _ ≤ (990 * B / (α * r ^ 2)) * Real.exp (-α * r * ((T + 1 : ℕ) : ℝ)) +
          330 * α * (τ : ℝ) * B / r := hwsum
    _ ≤ (C₁ * E_exp +
            3960 * (τ : ℝ) * B * Llog / (ω_min ^ 2 * (1 - γ) ^ 2 * ((T + 1 : ℕ) : ℝ))) +
          5280 * (τ : ℝ) * B * Llog / (ω_min ^ 2 * (1 - γ) ^ 2 * ((T + 1 : ℕ) : ℝ)) :=
        add_le_add hfirst_le hsecond_le
    _ = C₁ * E_exp +
          9240 * (τ : ℝ) * B * Llog / (ω_min ^ 2 * (1 - γ) ^ 2 * ((T + 1 : ℕ) : ℝ)) := by
        rw [add_assoc, hcombine_tail]

end IterateAveraging

end Papers.arxiv_2403_02476
