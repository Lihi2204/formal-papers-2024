module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artavazd Maranjyan, Omar Shaikh Omar, Peter
   Richtárik, "MindFlayer SGD: Efficient Parallel SGD in the Presence of Heterogeneous and Random
   Worker Compute Times", arXiv:2410.04285, https://arxiv.org/abs/2410.04285. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04285.MindFlayerSGD

/-!
# Practical Adaptive MindFlayer SGD and Appendix A Quadratic Non-Vacuity Witness

Formalization of Section 6 (`Practical MindFlayer SGD`, Robbins–Monro threshold adaptation,
Algorithm `Adaptive-MindFlayer SGD`) and Appendix A (`Experimental details` tridiagonal quadratic
witness) of `arXiv:2410.04285v2` (*MindFlayer SGD: Efficient Parallel SGD in the Presence of
Heterogeneous and Random Worker Compute Times*).

## Main declarations

* `Papers.arxiv_2410_04285.robbinsMonroStep`,
  `Papers.arxiv_2410_04285.robbinsMonroStepSize`,
  `Papers.arxiv_2410_04285.robbinsMonroIterates`,
  `Papers.arxiv_2410_04285.integral_robbinsMonroStep`,
  `Papers.arxiv_2410_04285.robbinsMonroProb_mono`,
  `Papers.arxiv_2410_04285.variance_robbinsMonroSignal_le`,
  `Papers.arxiv_2410_04285.variance_robbinsMonroStep_le`: Robbins–Monro threshold update,
  square-integrability, unbiased expectation drift `t - α * (P(τ + η ≤ t) - p)`, monotonicity in
  `t`, and Popoviciu variance bounds.
* `Papers.arxiv_2410_04285.adaptiveMindFlayerTrialStep`,
  `Papers.arxiv_2410_04285.adaptiveMindFlayerRoundAux`,
  `Papers.arxiv_2410_04285.adaptiveMindFlayerRound`,
  `Papers.arxiv_2410_04285.adaptiveMindFlayerIterates`,
  `Papers.arxiv_2410_04285.adaptiveMindFlayerIterates_count_sum`: state transition and
  update-count conservation for Algorithm `Adaptive-MindFlayer SGD`.
* `Papers.arxiv_2410_04285.quadWitnessVar`,
  `Papers.arxiv_2410_04285.quadWitnessDelayMeasure`,
  `Papers.arxiv_2410_04285.quad_mindflayer_time_complexity_witness`: concrete `1000`-dimensional
  tridiagonal quadratic witness satisfying all hypotheses of `theorem_mindflayer_time_complexity`.

## Source correspondence

From `paper.tex`:

* Eq. (7): `robbinsMonroStep`, `robbinsMonroStepSize`, `robbinsMonroIterates`,
  `integral_robbinsMonroStep`, `robbinsMonroProb_mono`, `variance_robbinsMonroSignal_le`,
  `variance_robbinsMonroStep_le`.
* Algorithm 2 (`Adaptive-MindFlayer SGD`): `adaptiveMindFlayerTrialStep`,
  `adaptiveMindFlayerRoundAux`, `adaptiveMindFlayerRound`, `adaptiveMindFlayerIterates`,
  `adaptiveMindFlayerIterates_count_sum`.
* Eq. (8) (Appendix A): `quadWitnessVar`, `quadWitnessDelayMeasure`,
  `quad_mindflayer_time_complexity_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_04285

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

/-! ### Practical MindFlayer SGD: Robbins–Monro threshold adaptation -/

section PracticalMindFlayer

/-- Single Robbins–Monro threshold update `t - α * (I(τ + η ≤ t) - p)`. -/
def robbinsMonroStep (τ t p α η : ℝ) : ℝ := t - α * ((if τ + η ≤ t then (1 : ℝ) else 0) - p)

/-- Evaluation formula for `robbinsMonroStep`. -/
@[simp]
theorem robbinsMonroStep_apply (τ t p α η : ℝ) :
    robbinsMonroStep τ t p α η = t - α * ((if τ + η ≤ t then (1 : ℝ) else 0) - p) := by rfl

/-- Robbins–Monro stepsize `α^r = α₀ / (r + 1)` for zero-based update index `r : ℕ`. -/
def robbinsMonroStepSize (α₀ : ℝ) (r : ℕ) : ℝ := α₀ / ((r : ℝ) + 1)

/-- Evaluation formula for `robbinsMonroStepSize`. -/
@[simp]
theorem robbinsMonroStepSize_apply (α₀ : ℝ) (r : ℕ) :
    robbinsMonroStepSize α₀ r = α₀ / ((r : ℝ) + 1) := by rfl

/-- Sequence of Robbins–Monro threshold iterates driven by delay sequence `η` and stepsizes `α`. -/
def robbinsMonroIterates (τ t₀ p : ℝ) (α η : ℕ → ℝ) : ℕ → ℝ
  | 0 => t₀
  | r + 1 => robbinsMonroStep τ (robbinsMonroIterates τ t₀ p α η r) p (α r) (η r)

/-- Initial threshold `robbinsMonroIterates ... 0 = t₀`. -/
@[simp]
theorem robbinsMonroIterates_zero (τ t₀ p : ℝ) (α η : ℕ → ℝ) :
    robbinsMonroIterates τ t₀ p α η 0 = t₀ := by rfl

/-- Inductive step of `robbinsMonroIterates`. -/
@[simp]
theorem robbinsMonroIterates_succ (τ t₀ p : ℝ) (α η : ℕ → ℝ) (r : ℕ) :
    robbinsMonroIterates τ t₀ p α η (r + 1) =
      robbinsMonroStep τ (robbinsMonroIterates τ t₀ p α η r) p (α r) (η r) := by rfl

/-- Measurability of `robbinsMonroStep τ t p α`. -/
theorem measurable_robbinsMonroStep (τ t p α : ℝ) :
    Measurable (robbinsMonroStep τ t p α) := by
  have hind : Measurable (fun η : ℝ ↦ if τ + η ≤ t then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_Iic.preimage (measurable_const.add measurable_id))
      measurable_const measurable_const
  exact measurable_const.sub (measurable_const.mul (hind.sub measurable_const))

/-- Square-integrability (`MemLp 2`) of `robbinsMonroStep τ t p α` under any finite measure. -/
theorem memLp_robbinsMonroStep {μ : Measure ℝ} [IsFiniteMeasure μ] (τ t p α : ℝ) :
    MemLp (robbinsMonroStep τ t p α) 2 μ := by
  refine MemLp.of_bound (measurable_robbinsMonroStep τ t p α).aestronglyMeasurable
    (|t| + |α| * (1 + |p|)) (Filter.Eventually.of_forall fun η ↦ ?_)
  rw [Real.norm_eq_abs, robbinsMonroStep_apply]
  have h1 : |(if τ + η ≤ t then (1 : ℝ) else 0) - p| ≤ 1 + |p| :=
    (abs_sub _ _).trans (by gcongr; split_ifs <;> norm_num)
  exact ((abs_sub _ _).trans_eq (by rw [abs_mul])).trans (by gcongr)

/-- Integrability of `robbinsMonroStep τ t p α` under any finite measure. -/
theorem integrable_robbinsMonroStep {μ : Measure ℝ} [IsFiniteMeasure μ] (τ t p α : ℝ) :
    Integrable (robbinsMonroStep τ t p α) μ :=
  (memLp_robbinsMonroStep τ t p α).integrable one_le_two

/-- Expectation identity `E[robbinsMonroStep τ t p α η] = t - α * (P(τ + η ≤ t) - p)`. -/
theorem integral_robbinsMonroStep {μ : Measure ℝ} [IsProbabilityMeasure μ] (τ t p α : ℝ) :
    ∫ η, robbinsMonroStep τ t p α η ∂μ = t - α * (μ.real (Set.Iic (t - τ)) - p) := by
  have heq : (fun η : ℝ ↦ if τ + η ≤ t then (1 : ℝ) else 0) =
      (Set.Iic (t - τ)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext η; simp only [Set.indicator, Set.mem_Iic, le_sub_iff_add_le']
  have hind_int : Integrable (fun η : ℝ ↦ if τ + η ≤ t then (1 : ℝ) else 0) μ := by
    rw [heq, integrable_indicator_iff measurableSet_Iic]
    exact integrableOn_const (hs := measure_ne_top μ _)
  have hind_val : ∫ η, (if τ + η ≤ t then (1 : ℝ) else 0) ∂μ = μ.real (Set.Iic (t - τ)) := by
    rw [heq, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
  have hsub_int : Integrable (fun η : ℝ ↦ (if τ + η ≤ t then (1 : ℝ) else 0) - p) μ :=
    hind_int.sub (integrable_const p)
  simp only [robbinsMonroStep_apply]
  rw [integral_sub (integrable_const t) (hsub_int.const_mul α), integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_sub hind_int (integrable_const p), hind_val,
    integral_const, probReal_univ, one_smul]

/-- Monotonicity of the thresholded completion probability `t ↦ P(τ + η ≤ t)`. -/
theorem robbinsMonroProb_mono {μ : Measure ℝ} [IsFiniteMeasure μ] (τ : ℝ) {t₁ t₂ : ℝ}
    (hle : t₁ ≤ t₂) : μ.real (Set.Iic (t₁ - τ)) ≤ μ.real (Set.Iic (t₂ - τ)) :=
  measureReal_mono (Set.Iic_subset_Iic.2 (sub_le_sub_right hle τ))

/-- Fixed-point characterization of `robbinsMonroStep`: for `α ≠ 0`, the expected threshold update
leaves `t` unchanged if and only if `P(τ + η ≤ t) = p`. -/
theorem integral_robbinsMonroStep_eq_self_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ t p α : ℝ} (hα : α ≠ 0) :
    ∫ η, robbinsMonroStep τ t p α η ∂μ = t ↔ μ.real (Set.Iic (t - τ)) = p := by
  rw [integral_robbinsMonroStep, sub_eq_self, mul_eq_zero, or_iff_right hα, sub_eq_zero]

/-- Monotone root-finding drift: relative to any threshold `tStar` satisfying
`P(τ + η ≤ tStar) = p`, `(t - tStar) * (P(τ + η ≤ t) - p) ≥ 0` for all `t`. -/
theorem robbinsMonro_drift_nonneg {μ : Measure ℝ} [IsFiniteMeasure μ] {τ t tStar p : ℝ}
    (hp : μ.real (Set.Iic (tStar - τ)) = p) :
    0 ≤ (t - tStar) * (μ.real (Set.Iic (t - τ)) - p) := by
  rcases le_total tStar t with hle | hle
  · exact mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 (hp ▸ robbinsMonroProb_mono τ hle))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hle)
      (sub_nonpos.2 (hp ▸ robbinsMonroProb_mono τ hle))

/-- Stochastic Fejér contraction inequality for one Robbins–Monro threshold update (`0 ≤ p ≤ 1`):
`E[(t^{r+1} - tStar)²] ≤ (t - tStar)² - 2 α (t - tStar) (P(τ + η ≤ t) - p) + α²`. -/
theorem integral_robbinsMonroStep_sub_sq_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (τ t tStar α : ℝ) :
    ∫ η, (robbinsMonroStep τ t p α η - tStar) ^ 2 ∂μ ≤
      (t - tStar) ^ 2 - 2 * α * (t - tStar) * (μ.real (Set.Iic (t - τ)) - p) + α ^ 2 := by
  have hL2 : MemLp (fun η : ℝ ↦ robbinsMonroStep τ t p α η - tStar) 2 μ :=
    (memLp_robbinsMonroStep τ t p α).sub (memLp_const tStar)
  have hsq_int : Integrable (fun η : ℝ ↦ (robbinsMonroStep τ t p α η - tStar) ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using hL2.integrable_norm_pow (by norm_num)
  let rhs : ℝ → ℝ := fun η ↦
    (t - tStar) ^ 2 + 2 * (t - tStar) * (robbinsMonroStep τ t p α η - t) + α ^ 2
  have hrhs_int : Integrable rhs μ :=
    ((integrable_const ((t - tStar) ^ 2)).add
      (((integrable_robbinsMonroStep τ t p α).sub (integrable_const t)).const_mul
        (2 * (t - tStar)))).add (integrable_const (α ^ 2))
  have hpt : ∀ η : ℝ, (robbinsMonroStep τ t p α η - tStar) ^ 2 ≤ rhs η := fun η ↦ by
    dsimp [rhs]
    rw [robbinsMonroStep_apply]
    have hsig : ((if τ + η ≤ t then (1 : ℝ) else 0) - p) ^ 2 ≤ 1 := by
      split_ifs <;> nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsig (sq_nonneg α)]
  refine (integral_mono hsq_int hrhs_int hpt).trans_eq ?_
  dsimp [rhs]
  have hsub_int : Integrable (fun η : ℝ ↦ robbinsMonroStep τ t p α η - t) μ :=
    (integrable_robbinsMonroStep τ t p α).sub (integrable_const t)
  have h12_int : Integrable
      (fun η : ℝ ↦ (t - tStar) ^ 2 + 2 * (t - tStar) * (robbinsMonroStep τ t p α η - t)) μ :=
    (integrable_const _).add (hsub_int.const_mul _)
  rw [integral_add h12_int (integrable_const _),
    integral_add (integrable_const _) (hsub_int.const_mul _),
    integral_const_mul,
    integral_sub (integrable_robbinsMonroStep τ t p α) (integrable_const t),
    integral_robbinsMonroStep]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- Popoviciu variance bound `Var[I(τ + η ≤ t) - p] ≤ 1 / 4` for the Bernoulli signal. -/
theorem variance_robbinsMonroSignal_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (τ t p : ℝ) :
    Var[fun η : ℝ ↦ (if τ + η ≤ t then (1 : ℝ) else 0) - p; μ] ≤ 1 / 4 := by
  have hmeas : Measurable (fun η : ℝ ↦ if τ + η ≤ t then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_Iic.preimage (measurable_const.add measurable_id))
      measurable_const measurable_const
  rw [variance_sub_const hmeas.aestronglyMeasurable p]
  have hpop := variance_le_sq_of_bounded (μ := μ) (a := 0) (b := 1)
    (Filter.Eventually.of_forall fun η ↦ by split_ifs <;> simp) hmeas.aemeasurable
  norm_num at hpop; exact hpop

/-- Variance bound `Var[robbinsMonroStep τ t p α] ≤ α² / 4` for one Robbins–Monro step. -/
theorem variance_robbinsMonroStep_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (τ t p α : ℝ) :
    Var[robbinsMonroStep τ t p α; μ] ≤ α ^ 2 / 4 := by
  have hmeas : Measurable (fun η : ℝ ↦ α * ((if τ + η ≤ t then (1 : ℝ) else 0) - p)) :=
    measurable_const.mul ((Measurable.ite
      (measurableSet_Iic.preimage (measurable_const.add measurable_id))
      measurable_const measurable_const).sub measurable_const)
  rw [show robbinsMonroStep τ t p α =
      fun η ↦ t - α * ((if τ + η ≤ t then (1 : ℝ) else 0) - p) from rfl,
    variance_const_sub hmeas.aestronglyMeasurable t, variance_const_mul]
  have hmul :=
    mul_le_mul_of_nonneg_left (variance_robbinsMonroSignal_le (μ := μ) τ t p) (sq_nonneg α)
  linarith

/-- Single arrival step in the inner loop of `Adaptive-MindFlayer SGD`. -/
noncomputable def adaptiveMindFlayerTrialStep {E Ωg : Type*} [Add E] [Zero E] {n : ℕ}
    (g : E → Ωg → E) (τ : Fin n → ℝ) (p : ℝ) (α₀ : Fin n → ℝ) (x : E)
    (acc : E × (Fin n → ℝ) × (Fin n → ℕ)) (arrival : Fin n × Ωg × ℝ) :
    E × (Fin n → ℝ) × (Fin n → ℕ) :=
  let i := arrival.1
  (acc.1 + (if τ i + arrival.2.2 ≤ acc.2.1 i then g x arrival.2.1 else 0),
    Function.update acc.2.1 i (robbinsMonroStep (τ i) (acc.2.1 i) p
      (robbinsMonroStepSize (α₀ i) (acc.2.2 i)) arrival.2.2),
    Function.update acc.2.2 i (acc.2.2 i + 1))

/-- Evaluation formula for `adaptiveMindFlayerTrialStep`. -/
@[simp] theorem adaptiveMindFlayerTrialStep_apply {E Ωg : Type*} [Add E] [Zero E] {n : ℕ}
    (g : E → Ωg → E) (τ : Fin n → ℝ) (p : ℝ) (α₀ : Fin n → ℝ) (x : E)
    (acc : E × (Fin n → ℝ) × (Fin n → ℕ)) (arrival : Fin n × Ωg × ℝ) :
    adaptiveMindFlayerTrialStep g τ p α₀ x acc arrival =
      (acc.1 + (if τ arrival.1 + arrival.2.2 ≤ acc.2.1 arrival.1 then g x arrival.2.1 else 0),
        Function.update acc.2.1 arrival.1 (robbinsMonroStep (τ arrival.1) (acc.2.1 arrival.1) p
          (robbinsMonroStepSize (α₀ arrival.1) (acc.2.2 arrival.1)) arrival.2.2),
        Function.update acc.2.2 arrival.1 (acc.2.2 arrival.1 + 1)) := by rfl

/-- Prefix recursion over `b` trials in one outer iteration of `Adaptive-MindFlayer SGD`. -/
noncomputable def adaptiveMindFlayerRoundAux {E Ωg : Type*} [Add E] [Zero E] {n : ℕ}
    (g : E → Ωg → E) (τ : Fin n → ℝ) (p : ℝ) (α₀ : Fin n → ℝ) (x : E) (t : Fin n → ℝ)
    (r : Fin n → ℕ) {B : ℕ} (arrivals : Fin B → Fin n × Ωg × ℝ) :
    (b : ℕ) → b ≤ B → E × (Fin n → ℝ) × (Fin n → ℕ)
  | 0, _ => (0, t, r)
  | b + 1, hb => adaptiveMindFlayerTrialStep g τ p α₀ x
      (adaptiveMindFlayerRoundAux g τ p α₀ x t r arrivals b (Nat.le_of_succ_le hb))
      (arrivals ⟨b, hb⟩)

/-- Base case (`b = 0`) of `adaptiveMindFlayerRoundAux`. -/
@[simp] theorem adaptiveMindFlayerRoundAux_zero {E Ωg : Type*} [Add E] [Zero E] {n : ℕ}
    (g : E → Ωg → E) (τ : Fin n → ℝ) (p : ℝ) (α₀ : Fin n → ℝ) (x : E) (t : Fin n → ℝ)
    (r : Fin n → ℕ) {B : ℕ} (arrivals : Fin B → Fin n × Ωg × ℝ) (h0 : 0 ≤ B) :
    adaptiveMindFlayerRoundAux g τ p α₀ x t r arrivals 0 h0 = (0, t, r) := by rfl

/-- Inductive step of `adaptiveMindFlayerRoundAux`. -/
@[simp] theorem adaptiveMindFlayerRoundAux_succ {E Ωg : Type*} [Add E] [Zero E] {n : ℕ}
    (g : E → Ωg → E) (τ : Fin n → ℝ) (p : ℝ) (α₀ : Fin n → ℝ) (x : E) (t : Fin n → ℝ)
    (r : Fin n → ℕ) {B : ℕ} (arrivals : Fin B → Fin n × Ωg × ℝ) (b : ℕ) (hb : b + 1 ≤ B) :
    adaptiveMindFlayerRoundAux g τ p α₀ x t r arrivals (b + 1) hb =
      adaptiveMindFlayerTrialStep g τ p α₀ x
        (adaptiveMindFlayerRoundAux g τ p α₀ x t r arrivals b (Nat.le_of_succ_le hb))
        (arrivals ⟨b, hb⟩) := by rfl

/-- One outer iteration of `Adaptive-MindFlayer SGD`, collecting `B` fastest-worker arrivals and
updating `x^{k+1} = x^k - (γ / (p * B)) • g^k`. -/
noncomputable def adaptiveMindFlayerRound {E Ωg : Type*} [AddCommMonoid E] [Sub E] [SMul ℝ E]
    {n : ℕ} (g : E → Ωg → E) (τ : Fin n → ℝ) (p γ : ℝ) (α₀ : Fin n → ℝ) (B : ℕ)
    (state : E × (Fin n → ℝ) × (Fin n → ℕ)) (arrivals : Fin B → Fin n × Ωg × ℝ) :
    E × (Fin n → ℝ) × (Fin n → ℕ) :=
  let res := adaptiveMindFlayerRoundAux g τ p α₀ state.1 state.2.1 state.2.2 arrivals B le_rfl
  (state.1 - (γ / (p * (B : ℝ))) • res.1, res.2.1, res.2.2)

/-- Evaluation formula for `adaptiveMindFlayerRound`. -/
@[simp] theorem adaptiveMindFlayerRound_apply {E Ωg : Type*} [AddCommMonoid E] [Sub E] [SMul ℝ E]
    {n : ℕ} (g : E → Ωg → E) (τ : Fin n → ℝ) (p γ : ℝ) (α₀ : Fin n → ℝ) (B : ℕ)
    (state : E × (Fin n → ℝ) × (Fin n → ℕ)) (arrivals : Fin B → Fin n × Ωg × ℝ) :
    adaptiveMindFlayerRound g τ p γ α₀ B state arrivals =
      let res := adaptiveMindFlayerRoundAux g τ p α₀ state.1 state.2.1 state.2.2 arrivals B le_rfl
      (state.1 - (γ / (p * (B : ℝ))) • res.1, res.2.1, res.2.2) := by rfl

/-- Full iterate sequence `(x^k, t^k, r^k)` of `Adaptive-MindFlayer SGD`. -/
noncomputable def adaptiveMindFlayerIterates {E Ωg : Type*} [AddCommMonoid E] [Sub E] [SMul ℝ E]
    {n : ℕ} (x₀ : E) (t₀ : Fin n → ℝ) (g : E → Ωg → E) (τ : Fin n → ℝ) (p γ : ℝ) (α₀ : Fin n → ℝ)
    (B : ℕ) (stream : ℕ → Fin B → Fin n × Ωg × ℝ) : ℕ → E × (Fin n → ℝ) × (Fin n → ℕ)
  | 0 => (x₀, t₀, fun _ ↦ 0)
  | k + 1 => adaptiveMindFlayerRound g τ p γ α₀ B
      (adaptiveMindFlayerIterates x₀ t₀ g τ p γ α₀ B stream k) (stream k)

/-- Initial iterate of `adaptiveMindFlayerIterates`. -/
@[simp] theorem adaptiveMindFlayerIterates_zero {E Ωg : Type*} [AddCommMonoid E] [Sub E] [SMul ℝ E]
    {n : ℕ} (x₀ : E) (t₀ : Fin n → ℝ) (g : E → Ωg → E) (τ : Fin n → ℝ) (p γ : ℝ) (α₀ : Fin n → ℝ)
    (B : ℕ) (stream : ℕ → Fin B → Fin n × Ωg × ℝ) :
    adaptiveMindFlayerIterates x₀ t₀ g τ p γ α₀ B stream 0 = (x₀, t₀, fun _ ↦ 0) := by rfl

/-- Inductive step of `adaptiveMindFlayerIterates`. -/
@[simp] theorem adaptiveMindFlayerIterates_succ {E Ωg : Type*} [AddCommMonoid E] [Sub E] [SMul ℝ E]
    {n : ℕ} (x₀ : E) (t₀ : Fin n → ℝ) (g : E → Ωg → E) (τ : Fin n → ℝ) (p γ : ℝ) (α₀ : Fin n → ℝ)
    (B : ℕ) (stream : ℕ → Fin B → Fin n × Ωg × ℝ) (k : ℕ) :
    adaptiveMindFlayerIterates x₀ t₀ g τ p γ α₀ B stream (k + 1) =
      adaptiveMindFlayerRound g τ p γ α₀ B
        (adaptiveMindFlayerIterates x₀ t₀ g τ p γ α₀ B stream k) (stream k) := by rfl

/-- Each trial step increments the total Robbins–Monro update count across workers by `1`. -/
theorem adaptiveMindFlayerTrialStep_count_sum {E Ωg : Type*} [Add E] [Zero E] {n : ℕ}
    (g : E → Ωg → E) (τ : Fin n → ℝ) (p : ℝ) (α₀ : Fin n → ℝ) (x : E)
    (acc : E × (Fin n → ℝ) × (Fin n → ℕ)) (arrival : Fin n × Ωg × ℝ) :
    ∑ i : Fin n, (adaptiveMindFlayerTrialStep g τ p α₀ x acc arrival).2.2 i =
      (∑ i : Fin n, acc.2.2 i) + 1 := by
  classical
  simp only [adaptiveMindFlayerTrialStep_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ arrival.1),
    ← Finset.add_sum_erase Finset.univ acc.2.2 (Finset.mem_univ arrival.1), Function.update_self,
    Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]
  omega

/-- After `k` outer rounds of `B` trials, total Robbins–Monro updates across workers equal
`k * B`. -/
theorem adaptiveMindFlayerIterates_count_sum {E Ωg : Type*} [AddCommMonoid E] [Sub E] [SMul ℝ E]
    {n : ℕ} (x₀ : E) (t₀ : Fin n → ℝ) (g : E → Ωg → E) (τ : Fin n → ℝ) (p γ : ℝ) (α₀ : Fin n → ℝ)
    (B : ℕ) (stream : ℕ → Fin B → Fin n × Ωg × ℝ) (k : ℕ) :
    ∑ i : Fin n, (adaptiveMindFlayerIterates x₀ t₀ g τ p γ α₀ B stream k).2.2 i = k * B := by
  have haux : ∀ (x : E) (t : Fin n → ℝ) (r : Fin n → ℕ) (arrivals : Fin B → Fin n × Ωg × ℝ)
      (b : ℕ) (hb : b ≤ B),
      ∑ i : Fin n, (adaptiveMindFlayerRoundAux g τ p α₀ x t r arrivals b hb).2.2 i =
        (∑ i : Fin n, r i) + b := fun x t r arrivals b hb ↦ by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [adaptiveMindFlayerRoundAux_succ, adaptiveMindFlayerTrialStep_count_sum,
        ih (Nat.le_of_succ_le hb)]; omega
  induction k with
  | zero => simp
  | succ k ih =>
    rw [adaptiveMindFlayerIterates_succ, adaptiveMindFlayerRound_apply]
    dsimp only; rw [haux _ _ _ _ B le_rfl, ih]; ring

end PracticalMindFlayer

/-! ### Appendix A tridiagonal quadratic witness -/

section QuadraticWitness

/-- Per-coordinate Gaussian gradient-noise variance `v = 0.0003²` (`(3e-4)²`). -/
def quadWitnessVar : NNReal := ((3 : ℝ≥0) / 10000) ^ 2

/-- Definitional expansion of `quadWitnessVar`. -/
theorem quadWitnessVar_def : quadWitnessVar = ((3 : ℝ≥0) / 10000) ^ 2 := by rfl

/-- Nonzero positivity of `quadWitnessVar`. -/
theorem quadWitnessVar_pos : (0 : ℝ) < (quadWitnessVar : ℝ) := by rw [quadWitnessVar_def]; norm_num

/-- Non-degenerate two-point compute-delay distribution `(1/2) δ₀ + (1/2) δ₂` with positive
completion probability `1/2 < 1` at threshold `t = 1`. -/
noncomputable def quadWitnessDelayMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2

/-- Definitional expansion of `quadWitnessDelayMeasure`. -/
theorem quadWitnessDelayMeasure_def : quadWitnessDelayMeasure =
    (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2 := by rfl

instance instIsProbabilityMeasureQuadWitnessDelay :
    IsProbabilityMeasure quadWitnessDelayMeasure := by
  rw [quadWitnessDelayMeasure_def]
  exact ⟨by simp [add_apply, smul_apply, ENNReal.inv_two_add_inv_two]⟩

/-- Exact completion probability `P(η ≤ 1) = 1 / 2` under `quadWitnessDelayMeasure`. -/
theorem quadWitnessDelayMeasure_prob_one :
    quadWitnessDelayMeasure.real (Set.Iic (1 : ℝ)) = 1 / 2 := by
  rw [quadWitnessDelayMeasure_def, Measure.real, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic]
  simp [Set.indicator, (by norm_num : (0 : ℝ) ∈ Set.Iic (1 : ℝ)),
    (by norm_num : (2 : ℝ) ∉ Set.Iic (1 : ℝ))]

/-- Tridiagonal quadratic non-vacuity witness: all hypotheses of
`theorem_mindflayer_time_complexity` hold jointly on the `1000`-dimensional tridiagonal quadratic
problem (`L = 1`, `v = 0.0003²`, `ε = 10⁻⁴`, `x₀ = 0`, `4` heterogeneous workers with base times
`τ_i = i + 1`, thresholds `t_i = 1`, and random delays `quadWitnessDelayMeasure`), establishing
convergence, positive active batch sizes, non-stationarity `quadGrad 1000 0 ≠ 0`, and nontrivial
stochastic timeouts `0 < p_i < 1`. -/
theorem quad_mindflayer_time_complexity_witness :
    let d : ℕ := 1000
    let n : ℕ := 4
    let ν : Measure (Fin d → ℝ) := quadNoiseMeasure d quadWitnessVar
    let μTime : Fin n → Measure ℝ := fun _ ↦ quadWitnessDelayMeasure
    let τ : Fin n → ℝ := fun i ↦ (i.1 : ℝ) + 1
    let t : Fin n → ℝ := fun _ ↦ 1
    let ε : ℝ := 1e-4
    let x₀ : EuclideanSpace ℝ (Fin d) := 0
    let p := mindFlayerProb μTime t
    let S := max 1 (((d : ℝ) * (quadWitnessVar : ℝ)) / ε)
    let mStar := mindFlayerOptSize p τ t S
    let B := mindFlayerOptBatch p τ t S
    let pEff := mindFlayerEffBatch B p
    let hval := mindFlayerValidSizes_nonempty (by omega : 0 < n) (mindFlayerProb_nonneg μTime t)
      ⟨0, by simp [mindFlayerProb_apply, μTime, t, quadWitnessDelayMeasure_prob_one]⟩
    let minAvg := (mindFlayerValidSizes p).inf' hval (mindFlayerTimeAvgObj p τ t S)
    let K := max 1 (Nat.ceil (8 * 1 * initialGap (quadObj d) (quadObj d (quadMinimizer d)) x₀ / ε))
    quadGrad d x₀ ≠ 0 ∧ 0 < initialGap (quadObj d) (quadObj d (quadMinimizer d)) x₀ ∧
      0 < (d : ℝ) * (quadWitnessVar : ℝ) ∧ (∀ i : Fin n, 0 < p i ∧ p i < 1) ∧
      (∀ i : Fin n, i.1 < mStar → 0 < mindFlayerOptRealBatch p τ t S i) ∧ (S ≤ pEff ∧ 1 ≤ pEff) ∧
      ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω : ℕ → MindFlayerSample B (Fin d → ℝ),
        ‖quadGrad d (mindFlayerIterates (fun _ ↦ x₀) (quadStochGrad d) t B pEff
          (mindFlayerStepSize 1 ((d : ℝ) * (quadWitnessVar : ℝ)) pEff ε)
          (fun m ω ↦ ω m) k ω)‖ ^ 2
          ∂(Measure.infinitePi fun _ ↦ mindFlayerStepMeasure ν μTime B) ≤ ε) ∧
      (∀ ω : ℕ → MindFlayerSample B (Fin d → ℝ),
        mindFlayerTotalTime (by omega : 0 < n) τ t B K ω ≤ (K : ℝ) * minAvg) := by
  intro d n ν μTime τ t ε x₀ p S mStar B pEff hval minAvg K
  have hp_bounds : ∀ i : Fin n, 0 < p i ∧ p i < 1 := fun i ↦ by
    rw [show p i = 1 / 2 by simp [p, mindFlayerProb_apply, μTime, t,
      quadWitnessDelayMeasure_prob_one]]; constructor <;> norm_num
  have hmain := theorem_mindflayer_time_complexity (by omega : 0 < n)
    (quadObj_hasLipschitzGrad d) (quadMinimizer_isMin d)
    (quadStochGrad_isUnbiasedVarianceBounded d quadWitnessVar)
    (quadStochGrad_stronglyMeasurable d) zero_lt_one (by norm_num [ε] : 0 < ε)
    τ t (fun i ↦ by dsimp [τ, t]; positivity)
    (fun i j hij ↦ by dsimp [τ, t]; have : (i.1 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_le.2 hij; linarith)
    ⟨0, (hp_bounds 0).1⟩ x₀
  exact ⟨quadGrad_zero_ne_zero (by omega : 0 < d),
    by dsimp [x₀]; rw [initialGap_quadObj_zero]; positivity,
    mul_pos (by norm_num [d]) quadWitnessVar_pos, hp_bounds,
    hmain.1, hmain.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2⟩

/-- Joint-hypothesis non-vacuity witness for `theorem_mindflayer_time_complexity` and
`theorem_mindflayer_time_complexity_exact` on the `1000`-dimensional tridiagonal quadratic problem
with Gaussian gradient noise and positive timeout probabilities `0 < p_i < 1`, establishing both
ergodic convergence and the exact ceiling-free `(8 * Δ * L / ε) * minAvg` wall-clock bound. -/
theorem nonvacuity_mindflayer_time_complexity :
    let d : ℕ := 1000
    let n : ℕ := 4
    let ν : Measure (Fin d → ℝ) := quadNoiseMeasure d quadWitnessVar
    let μTime : Fin n → Measure ℝ := fun _ ↦ quadWitnessDelayMeasure
    let τ : Fin n → ℝ := fun i ↦ (i.1 : ℝ) + 1
    let t : Fin n → ℝ := fun _ ↦ 1
    let ε : ℝ := 1e-4
    let x₀ : EuclideanSpace ℝ (Fin d) := 0
    let p := mindFlayerProb μTime t
    let S := max 1 (((d : ℝ) * (quadWitnessVar : ℝ)) / ε)
    let B := mindFlayerOptBatch p τ t S
    let pEff := mindFlayerEffBatch B p
    let Δ := initialGap (quadObj d) (quadObj d (quadMinimizer d)) x₀
    let hval := mindFlayerValidSizes_nonempty (by omega : 0 < n) (mindFlayerProb_nonneg μTime t)
      ⟨0, by simp [mindFlayerProb_apply, μTime, t, quadWitnessDelayMeasure_prob_one]⟩
    let minAvg := (mindFlayerValidSizes p).inf' hval (mindFlayerTimeAvgObj p τ t S)
    let K := Nat.ceil (8 * 1 * Δ / ε)
    quadGrad d x₀ ≠ 0 ∧ 0 < Δ ∧ 0 < (d : ℝ) * (quadWitnessVar : ℝ) ∧
      (∀ i : Fin n, 0 < p i ∧ p i < 1) ∧ (S ≤ pEff ∧ 1 ≤ pEff) ∧
      ∃ k ≤ K,
        (∫ ω : ℕ → MindFlayerSample B (Fin d → ℝ),
          ‖quadGrad d (mindFlayerIterates (fun _ ↦ x₀) (quadStochGrad d) t B pEff
            (mindFlayerStepSize 1 ((d : ℝ) * (quadWitnessVar : ℝ)) pEff ε)
            (fun m ω ↦ ω m) k ω)‖ ^ 2
            ∂(Measure.infinitePi fun _ ↦ mindFlayerStepMeasure ν μTime B) ≤ ε) ∧
        (∀ ω : ℕ → MindFlayerSample B (Fin d → ℝ),
          mindFlayerTotalTime (by omega : 0 < n) τ t B k ω ≤ (8 * Δ * 1 / ε) * minAvg) := by
  intro d n ν μTime τ t ε x₀ p S B pEff Δ hval minAvg K
  have hw := quad_mindflayer_time_complexity_witness
  dsimp only at hw
  have hexact := theorem_mindflayer_time_complexity_exact (by omega : 0 < n)
    (quadObj_hasLipschitzGrad d) (quadMinimizer_isMin d)
    (quadStochGrad_isUnbiasedVarianceBounded d quadWitnessVar)
    (quadStochGrad_stronglyMeasurable d) zero_lt_one (by norm_num [ε] : 0 < ε)
    τ t (fun i ↦ by dsimp [τ, t]; positivity)
    (fun i j hij ↦ by dsimp [τ, t]; have : (i.1 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_le.2 hij; linarith)
    ⟨0, (hw.2.2.2.1 0).1⟩ x₀
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.1, hexact⟩

end QuadraticWitness

end Papers.arxiv_2410_04285

end
