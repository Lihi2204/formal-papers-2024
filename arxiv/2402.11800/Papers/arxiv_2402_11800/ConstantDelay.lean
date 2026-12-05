module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Adibi, Nicolo Dal Fabbro, Luca
   Schenato, Sanjeev Kulkarni, H. Vincent Poor, George J. Pappas, Hamed Hassani, Aritra Mitra,
   "Stochastic Approximation with Delayed Updates: Finite-Time Rates under Markovian Sampling",
   arXiv:2402.11800 (v1), https://arxiv.org/abs/2402.11800v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11800.MarkovMixing

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Constant-Delay Stochastic Approximation: Virtual Iterates and Mixing Bounds

Auxiliary sequences, adaptedness, $L^2$ integrability, and perturbation bounds for stochastic
approximation with constant delay `τ` under Markovian sampling (`arXiv:2402.11800v1`,
Section 3 and Appendix B.1):

1. `constDelaySeq`, `virtualIterate`, `constDelayGap`, `weightSeq`, and `weightSum`.
2. Adaptedness (`stronglyMeasurable_constDelaySeq`, `stronglyMeasurable_virtualIterate`,
   `stronglyMeasurable_virtualIterate_pred`) and $L^2$ integrability
   (`integrable_constDelaySeq_norm_sq`, `integrable_virtualIterate_norm_sq`,
   `integrable_constDelayGap_norm_sq`, `integrable_virtualIterate_dist_sq`,
   `integrable_constDelaySeq_dist_sq`, `integrable_inner_mixing_virtualIterate`).
3. Weight stability (`weightSeq_le_two_mul`, `sum_range_weightSeq_le_two_mul`) and delay-gap
   bounds (`constDelayGap_norm_le`, `constDelayGap_norm_sq_le`,
   `weighted_constDelayGap_norm_sq_sum_le`).
4. Multi-step drift (`virtualIterate_sub_norm_le`, `virtualIterate_sub_norm_sq_le`).
5. Operator, delay-error, and mixing bounds (`norm_op_sq_le_virtualIterate`,
   `inner_sub_op_virtualIterate_le`, `expect_inner_mixing_virtualIterate_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.Probability
open scoped BigOperators NNReal ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2402_11800

/-! ### 1. Constant-delay recursion, virtual iterate, and exponential weights -/

section Sequences

section Defs

variable {E O : Type*} [Add E] [SMul ℝ E]

/-- Constant-delay SA iterate sequence (`eq:SA_constD`). -/
def constDelaySeq (α : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ) (o : ℕ → O) : ℕ → E
  | 0 => θ₀
  | t + 1 =>
    if t < τ then θ₀
    else constDelaySeq α g θ₀ τ o t + α • g (constDelaySeq α g θ₀ τ o (t - τ)) (o (t - τ))

/-- Initial value of `constDelaySeq` at `t = 0`. -/
@[simp] theorem constDelaySeq_zero (α : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ) (o : ℕ → O) :
    constDelaySeq α g θ₀ τ o 0 = θ₀ := by simp [constDelaySeq]

/-- Step equation of `constDelaySeq`. -/
theorem constDelaySeq_succ (α : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ) (o : ℕ → O) (t : ℕ) :
    constDelaySeq α g θ₀ τ o (t + 1) = if t < τ then θ₀
      else constDelaySeq α g θ₀ τ o t + α • g (constDelaySeq α g θ₀ τ o (t - τ)) (o (t - τ)) := by
  simp [constDelaySeq]

/-- Constant-delay iterate remains at `θ₀` whenever `t < τ`. -/
theorem constDelaySeq_succ_lt (α : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ) (o : ℕ → O) {t : ℕ}
    (ht : t < τ) : constDelaySeq α g θ₀ τ o (t + 1) = θ₀ := by simp [constDelaySeq_succ, ht]

/-- Constant-delay update step when `τ ≤ t`. -/
theorem constDelaySeq_succ_ge (α : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ) (o : ℕ → O) {t : ℕ}
    (ht : τ ≤ t) :
    constDelaySeq α g θ₀ τ o (t + 1) =
      constDelaySeq α g θ₀ τ o t + α • g (constDelaySeq α g θ₀ τ o (t - τ)) (o (t - τ)) := by
  simp [constDelaySeq_succ, Nat.not_lt.mpr ht]

/-- Constant-delay iterate equals `θ₀` for every `t ≤ τ`. -/
theorem constDelaySeq_eq_init (α : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ) (o : ℕ → O) {t : ℕ}
    (ht : t ≤ τ) : constDelaySeq α g θ₀ τ o t = θ₀ := by
  cases t with
  | zero => simp
  | succ k => exact constDelaySeq_succ_lt α g θ₀ τ o (Nat.lt_of_succ_le ht)

/-- Virtual undelayed iterate sequence driven by `g(θ_t, o_t)` (`eq:thTilde`). -/
def virtualIterate (α : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ) (o : ℕ → O) : ℕ → E
  | 0 => θ₀
  | t + 1 => virtualIterate α g θ₀ τ o t + α • g (constDelaySeq α g θ₀ τ o t) (o t)

/-- Initial value of `virtualIterate` at `t = 0`. -/
@[simp] theorem virtualIterate_zero (α : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ) (o : ℕ → O) :
    virtualIterate α g θ₀ τ o 0 = θ₀ := by simp [virtualIterate]

/-- Step equation of `virtualIterate`. -/
theorem virtualIterate_succ (α : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ) (o : ℕ → O) (t : ℕ) :
    virtualIterate α g θ₀ τ o (t + 1) =
      virtualIterate α g θ₀ τ o t + α • g (constDelaySeq α g θ₀ τ o t) (o t) := by
  simp [virtualIterate]

/-- Gap between virtual and constant-delay iterates (`eq:defRecursions`). -/
def constDelayGap [Sub E] (α : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ) (o : ℕ → O) (t : ℕ) : E :=
  virtualIterate α g θ₀ τ o t - constDelaySeq α g θ₀ τ o t

/-- Definitional equation for `constDelayGap`. -/
theorem constDelayGap_def [Sub E] (α : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ) (o : ℕ → O) (t : ℕ) :
    constDelayGap α g θ₀ τ o t = virtualIterate α g θ₀ τ o t - constDelaySeq α g θ₀ τ o t := rfl

end Defs

section Algebraic

variable {E O : Type*} [AddCommGroup E] [Module ℝ E]

/-- Initial delay gap vanishes at `t = 0`. -/
@[simp] theorem constDelayGap_zero (α : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ) (o : ℕ → O) :
    constDelayGap α g θ₀ τ o 0 = 0 := by simp [constDelayGap_def]

/-- Exact sum representation of the constant-delay gap (`eq:etdefExt`). -/
theorem constDelayGap_eq_sum (α : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ) (o : ℕ → O) (t : ℕ) :
    constDelayGap α g θ₀ τ o t =
      α • ∑ l ∈ Finset.Ico (t - τ) t, g (constDelaySeq α g θ₀ τ o l) (o l) := by
  induction t with
  | zero => simp
  | succ t ih =>
    let f : ℕ → E := fun l => g (constDelaySeq α g θ₀ τ o l) (o l)
    by_cases ht : t < τ
    · have hθt := constDelaySeq_eq_init α g θ₀ τ o ht.le
      have hgap_t : virtualIterate α g θ₀ τ o t - θ₀ = α • ∑ l ∈ Finset.Ico 0 t, f l := by
        simpa [constDelayGap_def, hθt, Nat.sub_eq_zero_of_le ht.le, f] using ih
      rw [constDelayGap_def, virtualIterate_succ, constDelaySeq_succ_lt _ _ _ _ _ ht,
        show virtualIterate α g θ₀ τ o t + α • f t - θ₀ =
          (virtualIterate α g θ₀ τ o t - θ₀) + α • f t by abel,
        hgap_t, ← smul_add, Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt ht),
        ← Finset.sum_Ico_succ_top (Nat.zero_le t) f]
    · have hge := Nat.not_lt.mp ht; have hle_t := Nat.sub_le t τ
      have hsum : ∑ l ∈ Finset.Ico (t - τ) t, f l + f t - f (t - τ) =
          ∑ l ∈ Finset.Ico (t + 1 - τ) (t + 1), f l := by
        rw [← Finset.sum_Ico_succ_top hle_t f,
          Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hle_t) f,
          show t + 1 - τ = (t - τ) + 1 by omega]; abel
      calc constDelayGap α g θ₀ τ o (t + 1)
          = constDelayGap α g θ₀ τ o t + α • f t - α • f (t - τ) := by
            rw [constDelayGap_def, virtualIterate_succ, constDelaySeq_succ_ge _ _ _ _ _ hge,
              constDelayGap_def]; abel
        _ = α • (∑ l ∈ Finset.Ico (t - τ) t, f l + f t - f (t - τ)) := by
          rw [ih, smul_sub, smul_add]
        _ = α • ∑ l ∈ Finset.Ico (t + 1 - τ) (t + 1), f l := by rw [hsum]

/-- Multi-step virtual iterate increment over `Ico s (s + k)`. -/
theorem virtualIterate_sub_eq_sum (α : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ) (o : ℕ → O)
    (s k : ℕ) :
    virtualIterate α g θ₀ τ o (s + k) - virtualIterate α g θ₀ τ o s =
      α • ∑ l ∈ Finset.Ico s (s + k), g (constDelaySeq α g θ₀ τ o l) (o l) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let f : ℕ → E := fun l => g (constDelaySeq α g θ₀ τ o l) (o l)
    rw [← Nat.add_assoc, virtualIterate_succ,
      show virtualIterate α g θ₀ τ o (s + k) + α • f (s + k) - virtualIterate α g θ₀ τ o s =
        (virtualIterate α g θ₀ τ o (s + k) - virtualIterate α g θ₀ τ o s) + α • f (s + k) by abel,
      ih, ← smul_add, Finset.sum_Ico_succ_top (Nat.le_add_right s k)]

end Algebraic

section Weights

/-- Exponential weighting sequence `(1 - 0.5 * α * μ)⁻¹ ^ (t + 1)`. -/
noncomputable def weightSeq (μ α : ℝ) (t : ℕ) : ℝ := (1 - 0.5 * α * μ)⁻¹ ^ (t + 1)

/-- Definitional equation for `weightSeq`. -/
theorem weightSeq_def (μ α : ℝ) (t : ℕ) : weightSeq μ α t = (1 - 0.5 * α * μ)⁻¹ ^ (t + 1) := rfl

/-- Positivity of `weightSeq` when `0.5 * α * μ < 1`. -/
theorem weightSeq_pos {μ α : ℝ} (h : 0.5 * α * μ < 1) (t : ℕ) : 0 < weightSeq μ α t := by
  rw [weightSeq_def]; exact pow_pos (inv_pos.mpr (sub_pos.mpr h)) (t + 1)

/-- Nonnegativity of `weightSeq` when `0.5 * α * μ ≤ 1`. -/
theorem weightSeq_nonneg {μ α : ℝ} (h : 0.5 * α * μ ≤ 1) (t : ℕ) : 0 ≤ weightSeq μ α t := by
  rw [weightSeq_def]; exact pow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr h)) (t + 1)

/-- Recurrence `weightSeq μ α (t + 1) = (1 - 0.5 * α * μ)⁻¹ * weightSeq μ α t`. -/
theorem weightSeq_succ (μ α : ℝ) (t : ℕ) :
    weightSeq μ α (t + 1) = (1 - 0.5 * α * μ)⁻¹ * weightSeq μ α t := by
  rw [weightSeq_def, weightSeq_def, pow_succ']

/-- Cumulative weight sum `∑ t ∈ range (T + 1), w_t`. -/
noncomputable def weightSum (μ α : ℝ) (T : ℕ) : ℝ := ∑ t ∈ Finset.range (T + 1), weightSeq μ α t

/-- Definitional equation for `weightSum`. -/
theorem weightSum_def (μ α : ℝ) (T : ℕ) :
    weightSum μ α T = ∑ t ∈ Finset.range (T + 1), weightSeq μ α t := rfl

/-- Positivity of `weightSum` when `0.5 * α * μ < 1`. -/
theorem weightSum_pos {μ α : ℝ} (h : 0.5 * α * μ < 1) (T : ℕ) : 0 < weightSum μ α T := by
  rw [weightSum_def]
  exact Finset.sum_pos (fun t _ => weightSeq_pos h t) ⟨0, Finset.mem_range.mpr (Nat.succ_pos T)⟩

end Weights

end Sequences

/-! ### 2. Adaptedness and $L^2$ integrability -/

section MeasurabilityAndIntegrability

variable {E Ω O : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} [MeasurableSpace O]

private lemma norm_sub_sq_le_two_add {x y : E} : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have hsq : ‖x - y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by
    have h := norm_sub_le x y; nlinarith [norm_nonneg (x - y), norm_nonneg x, norm_nonneg y]
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private lemma integrable_sub_sq {P : Measure Ω} {X Y : Ω → E}
    (hXm : StronglyMeasurable X) (hYm : StronglyMeasurable Y)
    (hX : Integrable (fun ω => ‖X ω‖ ^ 2) P) (hY : Integrable (fun ω => ‖Y ω‖ ^ 2) P) :
    Integrable (fun ω => ‖X ω - Y ω‖ ^ 2) P := by
  refine Integrable.mono' ((hX.const_mul 2).add (hY.const_mul 2))
    ((hXm.sub hYm).norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_sub_sq_le_two_add

section NormedSpaceMeas

variable [NormedSpace ℝ E]

private lemma norm_meanOp_sq_le {g : E → O → E} {L σ : ℝ} (hg : IsLipschitzGrowth g L σ)
    {π : Measure O} [IsProbabilityMeasure π] (v : E) :
    ‖meanOp g π v‖ ^ 2 ≤ 2 * L ^ 2 * (‖v‖ ^ 2 + σ ^ 2) := by
  have hm := norm_meanOp_le hg (π := π) v
  have hsq : ‖meanOp g π v‖ ^ 2 ≤ (L * (‖v‖ + σ)) ^ 2 := by nlinarith [norm_nonneg (meanOp g π v)]
  nlinarith [sq_nonneg (‖v‖ - σ), sq_nonneg L]

/-- Constant-delay iterates are adapted to the filtration `ℱ`. -/
theorem stronglyMeasurable_constDelaySeq {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O}
    (ho : Adapted ℱ o) {g : E → O → E} {L σ : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) (α : ℝ) (θ₀ : E) (τ : ℕ) :
    ∀ t : ℕ, StronglyMeasurable[ℱ t] (fun ω => constDelaySeq α g θ₀ τ (fun k => o k ω) t) := by
  intro t; induction t using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | k
    · simp only [constDelaySeq_zero]; exact stronglyMeasurable_const
    · by_cases hk : k < τ
      · simp only [constDelaySeq_succ_lt α g θ₀ τ _ hk]; exact stronglyMeasurable_const
      · have hge := Nat.not_lt.mp hk
        have h1 := (ih k (Nat.lt_succ_self k)).mono (ℱ.mono (Nat.le_succ k))
        have h2 := stronglyMeasurable_comp_op ho hg hg_meas (s := k - τ) (t := k - τ)
          (ih (k - τ) (Nat.lt_succ_of_le (Nat.sub_le k τ)))
        rw [max_self] at h2
        have heq : (fun ω => constDelaySeq α g θ₀ τ (fun k => o k ω) (k + 1)) =
            fun ω => constDelaySeq α g θ₀ τ (fun k => o k ω) k +
              α • g (constDelaySeq α g θ₀ τ (fun k => o k ω) (k - τ)) (o (k - τ) ω) :=
          funext fun ω => constDelaySeq_succ_ge α g θ₀ τ _ hge
        rw [heq]
        exact h1.add ((h2.mono (ℱ.mono (Nat.le_succ_of_le (Nat.sub_le k τ)))).const_smul α)

/-- Virtual iterates are adapted to the filtration `ℱ`. -/
theorem stronglyMeasurable_virtualIterate {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O}
    (ho : Adapted ℱ o) {g : E → O → E} {L σ : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) (α : ℝ) (θ₀ : E) (τ : ℕ) :
    ∀ t : ℕ, StronglyMeasurable[ℱ t] (fun ω => virtualIterate α g θ₀ τ (fun k => o k ω) t)
  | 0 => by simp only [virtualIterate_zero]; exact stronglyMeasurable_const
  | t + 1 => by
    have ih := (stronglyMeasurable_virtualIterate ho hg hg_meas α θ₀ τ t).mono
      (ℱ.mono (Nat.le_succ t))
    have hg_t := stronglyMeasurable_comp_op ho hg hg_meas (s := t) (t := t)
      (stronglyMeasurable_constDelaySeq ho hg hg_meas α θ₀ τ t)
    rw [max_self] at hg_t
    have heq : (fun ω => virtualIterate α g θ₀ τ (fun k => o k ω) (t + 1)) =
        fun ω => virtualIterate α g θ₀ τ (fun k => o k ω) t +
          α • g (constDelaySeq α g θ₀ τ (fun k => o k ω) t) (o t ω) :=
      funext fun ω => virtualIterate_succ α g θ₀ τ _ t
    rw [heq]; exact ih.add ((hg_t.mono (ℱ.mono (Nat.le_succ t))).const_smul α)

/-- For `1 ≤ t`, the virtual iterate at `t` is strongly `ℱ (t - 1)`-measurable. -/
theorem stronglyMeasurable_virtualIterate_pred {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O}
    (ho : Adapted ℱ o) {g : E → O → E} {L σ : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) (α : ℝ) (θ₀ : E) (τ : ℕ) {t : ℕ}
    (ht : 1 ≤ t) :
    StronglyMeasurable[ℱ (t - 1)] (fun ω => virtualIterate α g θ₀ τ (fun k => o k ω) t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp ht)
  have ih := stronglyMeasurable_virtualIterate ho hg hg_meas α θ₀ τ k
  have hg_k := stronglyMeasurable_comp_op ho hg hg_meas (s := k) (t := k)
    (stronglyMeasurable_constDelaySeq ho hg hg_meas α θ₀ τ k)
  rw [max_self] at hg_k; rw [Nat.succ_sub_one]
  have heq : (fun ω => virtualIterate α g θ₀ τ (fun k => o k ω) (k + 1)) =
      fun ω => virtualIterate α g θ₀ τ (fun k => o k ω) k +
        α • g (constDelaySeq α g θ₀ τ (fun k => o k ω) k) (o k ω) :=
    funext fun ω => virtualIterate_succ α g θ₀ τ _ k
  rw [heq]; exact ih.add (hg_k.const_smul α)

/-- Constant-delay iterates have square-integrable norms at every step `t`. -/
theorem integrable_constDelaySeq_norm_sq {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} (ho : Adapted ℱ o) {g : E → O → E} {L σ : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    (α : ℝ) (θ₀ : E) (τ : ℕ) :
    ∀ t : ℕ, Integrable (fun ω => ‖constDelaySeq α g θ₀ τ (fun k => o k ω) t‖ ^ 2) P := by
  intro t; induction t using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | k
    · simp only [constDelaySeq_zero]; exact integrable_const (‖θ₀‖ ^ 2)
    · by_cases hk : k < τ
      · simp only [constDelaySeq_succ_lt α g θ₀ τ _ hk]; exact integrable_const (‖θ₀‖ ^ 2)
      · have hge := Nat.not_lt.mp hk
        have h1m := (stronglyMeasurable_constDelaySeq ho hg hg_meas α θ₀ τ k).mono (ℱ.le _)
        have h2sm := stronglyMeasurable_constDelaySeq ho hg hg_meas α θ₀ τ (k - τ)
        have h2m := (stronglyMeasurable_comp_op ho hg hg_meas (s := k - τ) (t := k - τ)
          h2sm).mono (ℱ.le _)
        have h2i := integrable_op_norm_sq (P := P) ho hg hg_meas (t := k - τ) h2sm
          (ih (k - τ) (Nat.lt_succ_of_le (Nat.sub_le k τ)))
        simpa only [constDelaySeq_succ_ge α g θ₀ τ _ hge] using
          integrable_add_smul_norm_sq h1m h2m (ih k (Nat.lt_succ_self k)) h2i

/-- Virtual iterates have square-integrable norms at every step `t`. -/
theorem integrable_virtualIterate_norm_sq {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} (ho : Adapted ℱ o) {g : E → O → E} {L σ : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    (α : ℝ) (θ₀ : E) (τ : ℕ) :
    ∀ t : ℕ, Integrable (fun ω => ‖virtualIterate α g θ₀ τ (fun k => o k ω) t‖ ^ 2) P
  | 0 => by simp only [virtualIterate_zero]; exact integrable_const (‖θ₀‖ ^ 2)
  | t + 1 => by
    have ih := integrable_virtualIterate_norm_sq (P := P) ho hg hg_meas α θ₀ τ t
    have h1m := (stronglyMeasurable_virtualIterate ho hg hg_meas α θ₀ τ t).mono (ℱ.le _)
    have hθsm := stronglyMeasurable_constDelaySeq ho hg hg_meas α θ₀ τ t
    have h2m := (stronglyMeasurable_comp_op ho hg hg_meas (s := t) (t := t) hθsm).mono (ℱ.le _)
    have h2i := integrable_op_norm_sq (P := P) ho hg hg_meas (t := t) hθsm
      (integrable_constDelaySeq_norm_sq (P := P) ho hg hg_meas α θ₀ τ t)
    simpa only [virtualIterate_succ] using integrable_add_smul_norm_sq h1m h2m ih h2i

/-- The constant-delay gap has square-integrable norm at every step `t`. -/
theorem integrable_constDelayGap_norm_sq {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} (ho : Adapted ℱ o) {g : E → O → E} {L σ : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    (α : ℝ) (θ₀ : E) (τ t : ℕ) :
    Integrable (fun ω => ‖constDelayGap α g θ₀ τ (fun k => o k ω) t‖ ^ 2) P :=
  integrable_sub_sq ((stronglyMeasurable_virtualIterate ho hg hg_meas α θ₀ τ t).mono (ℱ.le _))
    ((stronglyMeasurable_constDelaySeq ho hg hg_meas α θ₀ τ t).mono (ℱ.le _))
    (integrable_virtualIterate_norm_sq (P := P) ho hg hg_meas α θ₀ τ t)
    (integrable_constDelaySeq_norm_sq (P := P) ho hg hg_meas α θ₀ τ t)

/-- Squared virtual-iterate distance to `θStar` is integrable at every step `t`. -/
theorem integrable_virtualIterate_dist_sq {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} (ho : Adapted ℱ o) {g : E → O → E} {L σ : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    (α : ℝ) (θ₀ θStar : E) (τ t : ℕ) :
    Integrable (fun ω => ‖virtualIterate α g θ₀ τ (fun k => o k ω) t - θStar‖ ^ 2) P :=
  integrable_sub_sq ((stronglyMeasurable_virtualIterate ho hg hg_meas α θ₀ τ t).mono (ℱ.le _))
    stronglyMeasurable_const (integrable_virtualIterate_norm_sq (P := P) ho hg hg_meas α θ₀ τ t)
    (integrable_const (‖θStar‖ ^ 2))

/-- Squared constant-delay iterate distance to `θStar` is integrable at every step `t`. -/
theorem integrable_constDelaySeq_dist_sq {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} (ho : Adapted ℱ o) {g : E → O → E} {L σ : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    (α : ℝ) (θ₀ θStar : E) (τ t : ℕ) :
    Integrable (fun ω => ‖constDelaySeq α g θ₀ τ (fun k => o k ω) t - θStar‖ ^ 2) P :=
  integrable_sub_sq ((stronglyMeasurable_constDelaySeq ho hg hg_meas α θ₀ τ t).mono (ℱ.le _))
    stronglyMeasurable_const (integrable_constDelaySeq_norm_sq (P := P) ho hg hg_meas α θ₀ τ t)
    (integrable_const (‖θStar‖ ^ 2))

end NormedSpaceMeas

/-- The Markov mixing inner product against `virtualIterate` is integrable at every step `t`. -/
theorem integrable_inner_mixing_virtualIterate [InnerProductSpace ℝ E] {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} (ho : Adapted ℱ o)
    {g : E → O → E} {L σ : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) {π : Measure O} [IsProbabilityMeasure π]
    (α : ℝ) (θ₀ θStar : E) (τ t : ℕ) :
    Integrable (fun ω => ⟪virtualIterate α g θ₀ τ (fun k => o k ω) t - θStar,
      g (virtualIterate α g θ₀ τ (fun k => o k ω) t) (o t ω) -
        meanOp g π (virtualIterate α g θ₀ τ (fun k => o k ω) t)⟫_ℝ) P := by
  have hv_sm := stronglyMeasurable_virtualIterate ho hg hg_meas α θ₀ τ t
  have hcomp := stronglyMeasurable_comp_op ho hg hg_meas (s := t) (t := t) hv_sm
  rw [max_self] at hcomp
  have h2 := (hcomp.mono (ℱ.le _)).sub
    ((stronglyMeasurable_comp_meanOp hg hg_meas (π := π) hv_sm).mono (ℱ.le _))
  have hr := (integrable_virtualIterate_dist_sq (P := P) ho hg hg_meas α θ₀ θStar τ t).const_mul
    (1 / 2)
  have hv := (integrable_virtualIterate_norm_sq (P := P) ho hg hg_meas α θ₀ τ t).const_mul
    (4 * L ^ 2)
  refine Integrable.mono' (hr.add (hv.add (integrable_const (4 * L ^ 2 * σ ^ 2))))
    (StronglyMeasurable.inner ((hv_sm.mono (ℱ.le _)).sub stronglyMeasurable_const)
      h2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  set v := virtualIterate α g θ₀ τ (fun k => o k ω) t
  have hdiff : ‖g v (o t ω) - meanOp g π v‖ ^ 2 ≤
      2 * ‖g v (o t ω)‖ ^ 2 + 2 * ‖meanOp g π v‖ ^ 2 := norm_sub_sq_le_two_add
  have hg1 := norm_op_sq_le hg v (o t ω); have hg2 := norm_meanOp_sq_le hg (π := π) v
  have hcs := abs_real_inner_le_norm (v - θStar) (g v (o t ω) - meanOp g π v)
  have hy : ‖v - θStar‖ * ‖g v (o t ω) - meanOp g π v‖ ≤
      (1 / 2) * ‖v - θStar‖ ^ 2 + (1 / 2) * ‖g v (o t ω) - meanOp g π v‖ ^ 2 := by
    nlinarith [sq_nonneg (‖v - θStar‖ - ‖g v (o t ω) - meanOp g π v‖)]
  rw [Real.norm_eq_abs]; dsimp; linarith

end MeasurabilityAndIntegrability

/-! ### 3. Delay-gap and weight stability bounds (`th:thm1_l1`, `lem:weights`) -/

section GapAndWeights

private lemma exp_2_3_lt_two : Real.exp (2 / 3 : ℝ) < 2 := by
  have heq : (Real.exp (2 / 3 : ℝ)) ^ 3 = (Real.exp 1) ^ 2 := by
    calc (Real.exp (2 / 3 : ℝ)) ^ 3 = Real.exp ((3 : ℕ) * (2 / 3 : ℝ)) :=
          (Real.exp_nat_mul (2 / 3) 3).symm
      _ = Real.exp ((2 : ℕ) * (1 : ℝ)) := by norm_num
      _ = (Real.exp 1) ^ 2 := Real.exp_nat_mul 1 2
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : (Real.exp 1) ^ 2 < 2.72 ^ 2 := by nlinarith [Real.exp_pos (1 : ℝ)]
  exact lt_of_pow_lt_pow_left₀ 3 (by norm_num)
    (by rw [heq]; linarith [show (2.72 : ℝ) ^ 2 < 8 by norm_num])

private lemma inv_one_sub_half_mul_pow_le_two {μ α : ℝ} {τBar k : ℕ}
    (hμ : 0 < μ) (hα : 0 ≤ α) (hτ : 1 ≤ τBar)
    (hαμ : α * μ ≤ 1 / (2 * (τBar : ℝ))) (hk : k ≤ 2 * τBar) :
    (1 - 0.5 * α * μ)⁻¹ ^ k ≤ 2 := by
  have hτ_pos : (0 : ℝ) < τBar := Nat.cast_pos.mpr hτ
  have hτ1 : (1 : ℝ) ≤ τBar := Nat.one_le_cast.mpr hτ
  have hx_τ : 0.5 * α * μ ≤ 1 / (4 * (τBar : ℝ)) := calc
    0.5 * α * μ = 0.5 * (α * μ) := by ring
    _ ≤ 0.5 * (1 / (2 * (τBar : ℝ))) := by gcongr
    _ = 1 / (4 * (τBar : ℝ)) := by ring
  have h14 : 1 / (4 * (τBar : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hpos : 0 < 1 - 0.5 * α * μ := by linarith
  have hinv_ge : 1 ≤ (1 - 0.5 * α * μ)⁻¹ := (one_le_inv₀ hpos).mpr (by nlinarith)
  have hlin : (1 - 0.5 * α * μ)⁻¹ ≤ 1 + 1 / (3 * (τBar : ℝ)) := calc
    (1 - 0.5 * α * μ)⁻¹ ≤ 1 + (4 / 3) * (0.5 * α * μ) :=
      one_sub_inv_le_one_add_four_thirds_mul (by positivity) (hx_τ.trans h14)
    _ ≤ 1 + (4 / 3) * (1 / (4 * (τBar : ℝ))) := by gcongr
    _ = 1 + 1 / (3 * (τBar : ℝ)) := by ring
  calc (1 - 0.5 * α * μ)⁻¹ ^ k ≤ (1 - 0.5 * α * μ)⁻¹ ^ (2 * τBar) := pow_right_mono₀ hinv_ge hk
    _ ≤ (1 + 1 / (3 * (τBar : ℝ))) ^ (2 * τBar) := pow_le_pow_left₀ (by positivity) hlin _
    _ ≤ Real.exp (1 / (3 * (τBar : ℝ)) * ((2 * τBar : ℕ) : ℝ)) :=
        one_add_pow_le_exp (by positivity) _
    _ = Real.exp (2 / 3 : ℝ) := by congr 1; push_cast; field_simp
    _ ≤ 2 := exp_2_3_lt_two.le

/-- Weight stability (`lem:weights`): for `α * μ ≤ 1 / (2 * τBar)` and `i ≤ 2 * τBar`,
`w_t ≤ 2 * w_{t - i}`. -/
theorem weightSeq_le_two_mul {μ α : ℝ} {τBar i : ℕ} (hμ : 0 < μ) (hα : 0 ≤ α)
    (hτ : 1 ≤ τBar) (hαμ : α * μ ≤ 1 / (2 * (τBar : ℝ))) (hi : i ≤ 2 * τBar) (t : ℕ) :
    weightSeq μ α t ≤ 2 * weightSeq μ α (t - i) := by
  have h1 : (1 : ℝ) ≤ τBar := Nat.one_le_cast.mpr hτ
  have hhalf : 0.5 * α * μ < 1 := by
    have h2 : (1 : ℝ) / (2 * (τBar : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hp := inv_one_sub_half_mul_pow_le_two hμ hα hτ hαμ (by omega : t - (t - i) ≤ 2 * τBar)
  have hw0 := (weightSeq_pos hhalf (t - i)).le
  calc weightSeq μ α t
      = weightSeq μ α (t - i) * (1 - 0.5 * α * μ)⁻¹ ^ (t - (t - i)) := by
        rw [weightSeq_def, weightSeq_def, show t + 1 = (t - i + 1) + (t - (t - i)) by omega,
          pow_add]
    _ ≤ weightSeq μ α (t - i) * 2 := mul_le_mul_of_nonneg_left hp hw0
    _ = 2 * weightSeq μ α (t - i) := by ring

/-- Weight stability under `μ ≤ 1` and `α ≤ μ / (C * τBar)` with `C ≥ 2` (`lem:weights`). -/
theorem weightSeq_le_two_mul_of_mu_le_one {μ α C : ℝ} {τBar i : ℕ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hα : 0 ≤ α) (hτ : 1 ≤ τBar) (hC : 2 ≤ C)
    (hstep : α ≤ μ / (C * (τBar : ℝ))) (hi : i ≤ 2 * τBar) (t : ℕ) :
    weightSeq μ α t ≤ 2 * weightSeq μ α (t - i) := by
  have hτ_pos : (0 : ℝ) < τBar := Nat.cast_pos.mpr hτ
  have hαμ : α * μ ≤ 1 / (2 * (τBar : ℝ)) := calc
    α * μ ≤ (μ / (C * (τBar : ℝ))) * μ := mul_le_mul_of_nonneg_right hstep hμ.le
    _ = μ ^ 2 / (C * (τBar : ℝ)) := by ring
    _ ≤ 1 / (C * (τBar : ℝ)) := by gcongr; nlinarith
    _ ≤ 1 / (2 * (τBar : ℝ)) := by gcongr
  exact weightSeq_le_two_mul hμ hα hτ hαμ hi t

/-- Weight stability under `μ ≤ L`, `1 ≤ L`, and `α ≤ μ / (C * L² * τBar)` (`C ≥ 2`). -/
theorem weightSeq_le_two_mul_of_mu_le_L {μ L α C : ℝ} {τBar i : ℕ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hL : 1 ≤ L) (hα : 0 ≤ α) (hτ : 1 ≤ τBar) (hC : 2 ≤ C)
    (hstep : α ≤ μ / (C * L ^ 2 * (τBar : ℝ))) (hi : i ≤ 2 * τBar) (t : ℕ) :
    weightSeq μ α t ≤ 2 * weightSeq μ α (t - i) := by
  have hτ_pos : (0 : ℝ) < τBar := Nat.cast_pos.mpr hτ
  have hL0 : L ≠ 0 := (lt_of_lt_of_le zero_lt_one hL).ne'
  have hαμ : α * μ ≤ 1 / (2 * (τBar : ℝ)) := calc
    α * μ ≤ (μ / (C * L ^ 2 * (τBar : ℝ))) * μ := mul_le_mul_of_nonneg_right hstep hμ.le
    _ = μ ^ 2 / (C * L ^ 2 * (τBar : ℝ)) := by ring
    _ ≤ L ^ 2 / (C * L ^ 2 * (τBar : ℝ)) := by gcongr
    _ = 1 / (C * (τBar : ℝ)) := by field_simp
    _ ≤ 1 / (2 * (τBar : ℝ)) := by gcongr
  exact weightSeq_le_two_mul hμ hα hτ hαμ hi t

/-- Initial weight sum bound `∑ t ∈ range τMix, w_t ≤ 2 * τMix` when `τMix ≤ 2 * τBar`. -/
theorem sum_range_weightSeq_le_two_mul {μ α : ℝ} {τBar τMix : ℕ} (hμ : 0 < μ) (hα : 0 ≤ α)
    (hτ : 1 ≤ τBar) (hαμ : α * μ ≤ 1 / (2 * (τBar : ℝ))) (hle : τMix ≤ 2 * τBar) :
    ∑ t ∈ Finset.range τMix, weightSeq μ α t ≤ 2 * (τMix : ℝ) := calc
  ∑ t ∈ Finset.range τMix, weightSeq μ α t ≤ ∑ _ ∈ Finset.range τMix, (2 : ℝ) :=
    Finset.sum_le_sum fun t ht => by
      rw [weightSeq_def]
      exact inv_one_sub_half_mul_pow_le_two hμ hα hτ hαμ ((Finset.mem_range.mp ht).trans_le hle)
  _ = 2 * (τMix : ℝ) := by simp [mul_comm]

/-- Delay-window sum-swap bound for nonnegative sequences. -/
theorem sum_range_sum_Ico_sub_le {f : ℕ → ℝ} (hf : ∀ l, 0 ≤ f l) (T τ : ℕ) :
    ∑ t ∈ Finset.range (T + 1), ∑ l ∈ Finset.Ico (t - τ) t, f l ≤
      (τ : ℝ) * ∑ l ∈ Finset.range (T + 1), f l := by
  have hrew : ∀ t ∈ Finset.range (T + 1), ∑ l ∈ Finset.Ico (t - τ) t, f l =
      ∑ l ∈ Finset.range (T + 1), if l ∈ Finset.Ico (t - τ) t then f l else 0 := fun t ht => by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
    ext l; rw [Finset.mem_range] at ht
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; constructor <;> omega
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  calc ∑ l ∈ Finset.range (T + 1),
        ∑ t ∈ Finset.range (T + 1), (if l ∈ Finset.Ico (t - τ) t then f l else 0)
      = ∑ l ∈ Finset.range (T + 1),
          ((Finset.range (T + 1)).filter (fun t => l ∈ Finset.Ico (t - τ) t)).card * f l :=
        Finset.sum_congr rfl fun l _ => by simp [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ l ∈ Finset.range (T + 1), (τ : ℝ) * f l := Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr <|
          (Finset.card_le_card (fun t ht => by
            simp only [Finset.mem_filter, Finset.mem_Ico] at ht ⊢; omega :
            (Finset.range (T + 1)).filter (fun t => l ∈ Finset.Ico (t - τ) t) ⊆
              Finset.Ico (l + 1) (l + τ + 1))).trans_eq (by rw [Nat.card_Ico]; omega)) (hf l)
    _ = (τ : ℝ) * ∑ l ∈ Finset.range (T + 1), f l := by rw [Finset.mul_sum]

/-- Norm bound on the constant-delay gap (`th:thm1_l1` (i)). -/
theorem constDelayGap_norm_le {E O : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → O → E} {L σ α : ℝ} (hg : IsLipschitzGrowth g L σ) (hα : 0 ≤ α)
    (θ₀ : E) (τ : ℕ) (o : ℕ → O) (t : ℕ) :
    ‖constDelayGap α g θ₀ τ o t‖ ≤
      α * (τ : ℝ) * L * σ + α * L * ∑ l ∈ Finset.Ico (t - τ) t, ‖constDelaySeq α g θ₀ τ o l‖ := by
  rw [constDelayGap_eq_sum, norm_smul, Real.norm_of_nonneg hα]
  have hsum := (norm_sum_le (Finset.Ico (t - τ) t)
    (fun l => g (constDelaySeq α g θ₀ τ o l) (o l))).trans
    (Finset.sum_le_sum fun l _ => hg.2.2.2 (constDelaySeq α g θ₀ τ o l) (o l))
  have hcard : ((Finset.Ico (t - τ) t).card : ℝ) ≤ (τ : ℝ) :=
    Nat.cast_le.mpr (by rw [Nat.card_Ico]; omega)
  have hcalc : ∑ l ∈ Finset.Ico (t - τ) t, L * (‖constDelaySeq α g θ₀ τ o l‖ + σ) ≤
      (τ : ℝ) * L * σ + L * ∑ l ∈ Finset.Ico (t - τ) t, ‖constDelaySeq α g θ₀ τ o l‖ := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_right hcard (mul_nonneg hg.1.le hg.2.1.le)]
  exact (mul_le_mul_of_nonneg_left (hsum.trans hcalc) hα).trans_eq (by ring)

/-- Squared norm bound on the constant-delay gap (`th:thm1_l1` (ii)). -/
theorem constDelayGap_norm_sq_le {E O : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → O → E} {L σ : ℝ} (hg : IsLipschitzGrowth g L σ) (α : ℝ)
    (θ₀ : E) (τ : ℕ) (o : ℕ → O) (t : ℕ) :
    ‖constDelayGap α g θ₀ τ o t‖ ^ 2 ≤
      2 * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * σ ^ 2 +
        2 * α ^ 2 * (τ : ℝ) * L ^ 2 *
          ∑ l ∈ Finset.Ico (t - τ) t, ‖constDelaySeq α g θ₀ τ o l‖ ^ 2 := by
  rw [constDelayGap_eq_sum, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hcard : ((Finset.Ico (t - τ) t).card : ℝ) ≤ (τ : ℝ) :=
    Nat.cast_le.mpr (by rw [Nat.card_Ico]; omega)
  have h1 := norm_sum_sq_le (Finset.Ico (t - τ) t) (fun l => g (constDelaySeq α g θ₀ τ o l) (o l))
  have h2 : ∑ l ∈ Finset.Ico (t - τ) t, ‖g (constDelaySeq α g θ₀ τ o l) (o l)‖ ^ 2 ≤
      2 * L ^ 2 * (∑ l ∈ Finset.Ico (t - τ) t, ‖constDelaySeq α g θ₀ τ o l‖ ^ 2 +
        (τ : ℝ) * σ ^ 2) := by
    calc ∑ l ∈ Finset.Ico (t - τ) t, ‖g (constDelaySeq α g θ₀ τ o l) (o l)‖ ^ 2
        ≤ ∑ l ∈ Finset.Ico (t - τ) t, (2 * L ^ 2 * (‖constDelaySeq α g θ₀ τ o l‖ ^ 2 + σ ^ 2)) :=
          Finset.sum_le_sum fun l _ => norm_op_sq_le hg _ _
      _ = 2 * L ^ 2 * (∑ l ∈ Finset.Ico (t - τ) t, ‖constDelaySeq α g θ₀ τ o l‖ ^ 2 +
          ((Finset.Ico (t - τ) t).card : ℝ) * σ ^ 2) := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  linarith [mul_le_mul_of_nonneg_left
    (h1.trans (mul_le_mul hcard h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg τ)))
    (sq_nonneg α)]

/-- Weighted cumulative delay-gap bound (`th:thm1_l1` (iii)), guarding `τ = 0` via
`α * τ * L ≤ 1 / 4`. -/
theorem weighted_constDelayGap_norm_sq_sum_le {E O : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → O → E} {L σ μ α : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hμ : 0 < μ) (hα : 0 ≤ α) {τ τBar : ℕ} (hτBar : 1 ≤ τBar) (hτle : τ ≤ 2 * τBar)
    (hαμ : α * μ ≤ 1 / (2 * (τBar : ℝ))) (hstep : α * (τ : ℝ) * L ≤ 1 / 4)
    (θ₀ : E) (o : ℕ → O) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * ‖constDelayGap α g θ₀ τ o t‖ ^ 2 ≤
      4 * weightSum μ α T * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * σ ^ 2 +
        16 * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 *
          ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * ‖virtualIterate α g θ₀ τ o t‖ ^ 2 := by
  have h1τ : (1 : ℝ) ≤ τBar := Nat.one_le_cast.mpr hτBar
  have hhalf : 0.5 * α * μ < 1 := by
    have h2 : (1 : ℝ) / (2 * (τBar : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hw_nn : ∀ t, 0 ≤ weightSeq μ α t := fun t => (weightSeq_pos hhalf t).le
  have h1 : ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * ‖constDelayGap α g θ₀ τ o t‖ ^ 2 ≤
      2 * weightSum μ α T * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * σ ^ 2 +
        2 * α ^ 2 * (τ : ℝ) * L ^ 2 * ∑ t ∈ Finset.range (T + 1), ∑ l ∈ Finset.Ico (t - τ) t,
          weightSeq μ α t * ‖constDelaySeq α g θ₀ τ o l‖ ^ 2 := by
    calc ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * ‖constDelayGap α g θ₀ τ o t‖ ^ 2
        ≤ ∑ t ∈ Finset.range (T + 1), (weightSeq μ α t * (2 * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * σ ^ 2) +
              2 * α ^ 2 * (τ : ℝ) * L ^ 2 * ∑ l ∈ Finset.Ico (t - τ) t,
                weightSeq μ α t * ‖constDelaySeq α g θ₀ τ o l‖ ^ 2) :=
          Finset.sum_le_sum fun t _ => by
            refine (mul_le_mul_of_nonneg_left (constDelayGap_norm_sq_le hg α θ₀ τ o t)
              (hw_nn t)).trans_eq ?_
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]
            simp only [Finset.mul_sum]
            exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun l _ => by ring)
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← weightSum_def, ← Finset.mul_sum]; ring
  have h2 : ∑ t ∈ Finset.range (T + 1), ∑ l ∈ Finset.Ico (t - τ) t,
      weightSeq μ α t * ‖constDelaySeq α g θ₀ τ o l‖ ^ 2 ≤
      2 * (τ : ℝ) * ∑ t ∈ Finset.range (T + 1),
        weightSeq μ α t * ‖constDelaySeq α g θ₀ τ o t‖ ^ 2 := by
    calc ∑ t ∈ Finset.range (T + 1), ∑ l ∈ Finset.Ico (t - τ) t,
          weightSeq μ α t * ‖constDelaySeq α g θ₀ τ o l‖ ^ 2
        ≤ ∑ t ∈ Finset.range (T + 1), ∑ l ∈ Finset.Ico (t - τ) t,
            2 * (weightSeq μ α l * ‖constDelaySeq α g θ₀ τ o l‖ ^ 2) :=
          Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun l hl => by
            rw [Finset.mem_Ico] at hl
            have hw := weightSeq_le_two_mul hμ hα hτBar hαμ ((by omega : t - l ≤ τ).trans hτle) t
            rw [show t - (t - l) = l by omega] at hw
            exact (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans_eq (by ring)
      _ = 2 * ∑ t ∈ Finset.range (T + 1), ∑ l ∈ Finset.Ico (t - τ) t,
            weightSeq μ α l * ‖constDelaySeq α g θ₀ τ o l‖ ^ 2 := by simp only [← Finset.mul_sum]
      _ ≤ 2 * ((τ : ℝ) * ∑ t ∈ Finset.range (T + 1),
            weightSeq μ α t * ‖constDelaySeq α g θ₀ τ o t‖ ^ 2) := by
          gcongr; exact sum_range_sum_Ico_sub_le (fun l => mul_nonneg (hw_nn l) (sq_nonneg _)) T τ
      _ = _ := by ring
  have h3 : ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * ‖constDelaySeq α g θ₀ τ o t‖ ^ 2 ≤
      2 * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * ‖virtualIterate α g θ₀ τ o t‖ ^ 2 +
        2 * ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * ‖constDelayGap α g θ₀ τ o t‖ ^ 2 := by
    calc ∑ t ∈ Finset.range (T + 1), weightSeq μ α t * ‖constDelaySeq α g θ₀ τ o t‖ ^ 2
        ≤ ∑ t ∈ Finset.range (T + 1), (2 * (weightSeq μ α t * ‖virtualIterate α g θ₀ τ o t‖ ^ 2) +
              2 * (weightSeq μ α t * ‖constDelayGap α g θ₀ τ o t‖ ^ 2)) :=
          Finset.sum_le_sum fun t _ => by
            have hsub : constDelaySeq α g θ₀ τ o t =
                virtualIterate α g θ₀ τ o t - constDelayGap α g θ₀ τ o t := by
              rw [constDelayGap_def]; abel
            have hsq : ‖constDelaySeq α g θ₀ τ o t‖ ^ 2 ≤
                2 * ‖virtualIterate α g θ₀ τ o t‖ ^ 2 + 2 * ‖constDelayGap α g θ₀ τ o t‖ ^ 2 := by
              rw [hsub]; exact norm_sub_sq_le_two_add
            linarith [mul_le_mul_of_nonneg_left hsq (hw_nn t)]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hhalf_sq : 8 * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 ≤ 1 / 2 := by
    have h0 : 0 ≤ α * (τ : ℝ) * L :=
      mul_nonneg (mul_nonneg hα (Nat.cast_nonneg τ)) hg.1.le
    nlinarith
  have hsum_d_nn := Finset.sum_nonneg fun t (_ : t ∈ Finset.range (T + 1)) =>
    mul_nonneg (hw_nn t) (sq_nonneg ‖constDelayGap α g θ₀ τ o t‖)
  have h2' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * α ^ 2 * (τ : ℝ) * L ^ 2 by positivity)
  have h3' := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * α ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 by positivity)
  linarith [mul_le_mul_of_nonneg_right hhalf_sq hsum_d_nn]

end GapAndWeights

/-! ### 4. Multi-step virtual-iterate drift (`th:thm1_l3`) -/

section VirtualDrift

variable {E O : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Multi-step drift bound on `‖θ̃_{t - τMix} - θ̃_t‖` (`th:thm1_l3` (i)). -/
theorem virtualIterate_sub_norm_le {g : E → O → E} {L σ α : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hα : 0 ≤ α) (θ₀ : E) (τ : ℕ) (o : ℕ → O) {t τMix : ℕ} (ht : τMix ≤ t) :
    ‖virtualIterate α g θ₀ τ o (t - τMix) - virtualIterate α g θ₀ τ o t‖ ≤
      L * α * σ * (τMix : ℝ) +
        L * α * ∑ l ∈ Finset.Ico (t - τMix) t, ‖constDelaySeq α g θ₀ τ o l‖ := by
  have hv := virtualIterate_sub_eq_sum α g θ₀ τ o (t - τMix) τMix
  rw [Nat.sub_add_cancel ht] at hv; rw [norm_sub_rev, hv, norm_smul, Real.norm_of_nonneg hα]
  have hsum := (norm_sum_le (Finset.Ico (t - τMix) t)
    (fun l => g (constDelaySeq α g θ₀ τ o l) (o l))).trans
    (Finset.sum_le_sum fun l _ => hg.2.2.2 (constDelaySeq α g θ₀ τ o l) (o l))
  have hcard : (Finset.Ico (t - τMix) t).card = τMix := by rw [Nat.card_Ico]; omega
  refine (mul_le_mul_of_nonneg_left hsum hα).trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, hcard]; ring

/-- Squared multi-step drift bound on `‖θ̃_{t - τMix} - θ̃_t‖²` (`th:thm1_l3` (ii)). -/
theorem virtualIterate_sub_norm_sq_le {g : E → O → E} {L σ α : ℝ} (hg : IsLipschitzGrowth g L σ)
    (θ₀ : E) (τ : ℕ) (o : ℕ → O) {t τMix : ℕ} (ht : τMix ≤ t) :
    ‖virtualIterate α g θ₀ τ o (t - τMix) - virtualIterate α g θ₀ τ o t‖ ^ 2 ≤
      2 * L ^ 2 * α ^ 2 * (τMix : ℝ) ^ 2 * σ ^ 2 +
        2 * L ^ 2 * α ^ 2 * (τMix : ℝ) *
          ∑ l ∈ Finset.Ico (t - τMix) t, ‖constDelaySeq α g θ₀ τ o l‖ ^ 2 := by
  have hv := virtualIterate_sub_eq_sum α g θ₀ τ o (t - τMix) τMix; rw [Nat.sub_add_cancel ht] at hv
  rw [norm_sub_rev, hv, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hcard : (Finset.Ico (t - τMix) t).card = τMix := by rw [Nat.card_Ico]; omega
  have h1 := norm_sum_sq_le (Finset.Ico (t - τMix) t)
    (fun l => g (constDelaySeq α g θ₀ τ o l) (o l))
  have h2 : ∑ l ∈ Finset.Ico (t - τMix) t, ‖g (constDelaySeq α g θ₀ τ o l) (o l)‖ ^ 2 ≤
      2 * L ^ 2 * (∑ l ∈ Finset.Ico (t - τMix) t, ‖constDelaySeq α g θ₀ τ o l‖ ^ 2 +
        (τMix : ℝ) * σ ^ 2) := (Finset.sum_le_sum fun l _ => norm_op_sq_le hg _ _).trans_eq
    (by simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard])
  rw [hcard] at h1
  linarith [mul_le_mul_of_nonneg_left
    (h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))) (sq_nonneg α)]

end VirtualDrift

/-! ### 5. Operator, delay-error, and Markov mixing bounds (`th:thm1_l4`) -/

section MixingBounds

variable {E O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_constDelaySeq_sq_le {g : E → O → E} {σ : ℝ} {θStar : E} (hstar : ‖θStar‖ ≤ σ)
    (α : ℝ) (θ₀ : E) (τ : ℕ) (o : ℕ → O) (l : ℕ) :
    ‖constDelaySeq α g θ₀ τ o l‖ ^ 2 ≤
      2 * ‖constDelayGap α g θ₀ τ o l‖ ^ 2 +
        4 * ‖virtualIterate α g θ₀ τ o l - θStar‖ ^ 2 + 4 * σ ^ 2 := by
  have hsub : constDelaySeq α g θ₀ τ o l =
      virtualIterate α g θ₀ τ o l - constDelayGap α g θ₀ τ o l := by rw [constDelayGap_def]; abel
  have h1 : ‖constDelaySeq α g θ₀ τ o l‖ ^ 2 ≤
      2 * ‖virtualIterate α g θ₀ τ o l‖ ^ 2 + 2 * ‖constDelayGap α g θ₀ τ o l‖ ^ 2 := by
    rw [hsub]; exact norm_sub_sq_le_two_add
  have h2 := norm_sq_le_two_sub_sq_add (θ := virtualIterate α g θ₀ τ o l) (θStar := θStar)
  have hst : ‖θStar‖ ^ 2 ≤ σ ^ 2 := by nlinarith [norm_nonneg θStar]
  linarith

/-- Squared operator norm bound in terms of delay gap and virtual distance (`th:thm1_l4` (i)). -/
theorem norm_op_sq_le_virtualIterate {g : E → O → E} {L σ : ℝ} (hg : IsLipschitzGrowth g L σ)
    {θStar : E} (hstar : ‖θStar‖ ≤ σ) (α : ℝ) (θ₀ : E) (τ : ℕ) (o : ℕ → O) (t : ℕ) :
    ‖g (constDelaySeq α g θ₀ τ o t) (o t)‖ ^ 2 ≤
      4 * L ^ 2 * ‖constDelayGap α g θ₀ τ o t‖ ^ 2 +
        8 * L ^ 2 * ‖virtualIterate α g θ₀ τ o t - θStar‖ ^ 2 + 10 * L ^ 2 * σ ^ 2 := by
  have h1 := norm_op_sq_le hg (constDelaySeq α g θ₀ τ o t) (o t)
  have h2 := norm_constDelaySeq_sq_le hstar α θ₀ τ o t (g := g)
  nlinarith [sq_nonneg L]

/-- Delay-error inner product bound (`th:thm1_l4` (ii)). -/
theorem inner_sub_op_virtualIterate_le {g : E → O → E} {L σ α : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hα : 0 ≤ α) {θStar : E} (hstar : ‖θStar‖ ≤ σ) (θ₀ : E) (τ : ℕ) (o : ℕ → O) (t : ℕ) :
    ⟪g (constDelaySeq α g θ₀ τ o t) (o t) - g (virtualIterate α g θ₀ τ o t) (o t),
        virtualIterate α g θ₀ τ o t - θStar⟫_ℝ ≤
      6 * α * (τ : ℝ) * L ^ 2 * σ ^ 2 +
        3 * α * (τ : ℝ) * L ^ 2 * ‖virtualIterate α g θ₀ τ o t - θStar‖ ^ 2 +
        2 * α * L ^ 2 * ∑ l ∈ Finset.Ico (t - τ) t,
          (‖constDelayGap α g θ₀ τ o l‖ ^ 2 + 2 * ‖virtualIterate α g θ₀ τ o l - θStar‖ ^ 2) := by
  set th := constDelaySeq α g θ₀ τ o t; set thT := virtualIterate α g θ₀ τ o t
  have hcs : ⟪g th (o t) - g thT (o t), thT - θStar⟫_ℝ ≤
      L * ‖constDelayGap α g θ₀ τ o t‖ * ‖thT - θStar‖ := by
    have h0 := (le_abs_self _).trans
      (abs_real_inner_le_norm (g th (o t) - g thT (o t)) (thT - θStar))
    have hL := mul_le_mul_of_nonneg_right (hg.2.2.1 th thT (o t)) (norm_nonneg (thT - θStar))
    rw [constDelayGap_def, norm_sub_rev]; linarith
  have h1 : L * ‖constDelayGap α g θ₀ τ o t‖ * ‖thT - θStar‖ ≤
      α * (τ : ℝ) * L ^ 2 * (σ * ‖thT - θStar‖) +
        α * L ^ 2 * ∑ l ∈ Finset.Ico (t - τ) t, ‖constDelaySeq α g θ₀ τ o l‖ * ‖thT - θStar‖ := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (constDelayGap_norm_le hg hα θ₀ τ o t) hg.1.le)
      (norm_nonneg (thT - θStar))).trans_eq ?_
    simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun l _ => by ring)
  have hsr : σ * ‖thT - θStar‖ ≤ 2 * σ ^ 2 + 2 * ‖thT - θStar‖ ^ 2 := by
    nlinarith [sq_nonneg (σ - ‖thT - θStar‖), hg.2.1, norm_nonneg (thT - θStar)]
  have hcard : ((Finset.Ico (t - τ) t).card : ℝ) ≤ (τ : ℝ) :=
    Nat.cast_le.mpr (by rw [Nat.card_Ico]; omega)
  have hsum_prod :
      ∑ l ∈ Finset.Ico (t - τ) t, ‖constDelaySeq α g θ₀ τ o l‖ * ‖thT - θStar‖ ≤
        ∑ l ∈ Finset.Ico (t - τ) t, ‖constDelaySeq α g θ₀ τ o l‖ ^ 2 +
          (τ : ℝ) * ‖thT - θStar‖ ^ 2 := by
    have hs := Finset.sum_le_sum fun l (_ : l ∈ Finset.Ico (t - τ) t) =>
      show ‖constDelaySeq α g θ₀ τ o l‖ * ‖thT - θStar‖ ≤
          ‖constDelaySeq α g θ₀ τ o l‖ ^ 2 + ‖thT - θStar‖ ^ 2 by
        nlinarith [sq_nonneg (‖constDelaySeq α g θ₀ τ o l‖ - ‖thT - θStar‖)]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
    exact hs.trans (by gcongr)
  have hθ_sq : ∑ l ∈ Finset.Ico (t - τ) t, ‖constDelaySeq α g θ₀ τ o l‖ ^ 2 ≤
      2 * ∑ l ∈ Finset.Ico (t - τ) t,
        (‖constDelayGap α g θ₀ τ o l‖ ^ 2 + 2 * ‖virtualIterate α g θ₀ τ o l - θStar‖ ^ 2) +
        4 * (τ : ℝ) * σ ^ 2 := by
    have hs := Finset.sum_le_sum fun l (_ : l ∈ Finset.Ico (t - τ) t) =>
      norm_constDelaySeq_sq_le hstar α θ₀ τ o l (g := g)
    have h4 : ((Finset.Ico (t - τ) t).card : ℝ) * (4 * σ ^ 2) ≤ 4 * (τ : ℝ) * σ ^ 2 :=
      (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hs ⊢
    linarith
  have h2 : α * (τ : ℝ) * L ^ 2 * (σ * ‖thT - θStar‖) ≤
      2 * (α * (τ : ℝ) * L ^ 2 * σ ^ 2) + 2 * (α * (τ : ℝ) * L ^ 2 * ‖thT - θStar‖ ^ 2) :=
    (mul_le_mul_of_nonneg_left hsr (by positivity)).trans_eq (by ring)
  have h3 : α * L ^ 2 * ∑ l ∈ Finset.Ico (t - τ) t,
        ‖constDelaySeq α g θ₀ τ o l‖ * ‖thT - θStar‖ ≤
      2 * (α * L ^ 2 * ∑ l ∈ Finset.Ico (t - τ) t,
        (‖constDelayGap α g θ₀ τ o l‖ ^ 2 + 2 * ‖virtualIterate α g θ₀ τ o l - θStar‖ ^ 2)) +
        4 * (α * (τ : ℝ) * L ^ 2 * σ ^ 2) + α * (τ : ℝ) * L ^ 2 * ‖thT - θStar‖ ^ 2 := by
    have hsum_add : ∑ l ∈ Finset.Ico (t - τ) t, ‖constDelaySeq α g θ₀ τ o l‖ * ‖thT - θStar‖ ≤
        2 * ∑ l ∈ Finset.Ico (t - τ) t,
            (‖constDelayGap α g θ₀ τ o l‖ ^ 2 + 2 * ‖virtualIterate α g θ₀ τ o l - θStar‖ ^ 2) +
          4 * (τ : ℝ) * σ ^ 2 + (τ : ℝ) * ‖thT - θStar‖ ^ 2 := by linarith
    exact (mul_le_mul_of_nonneg_left hsum_add (by positivity : 0 ≤ α * L ^ 2)).trans_eq (by ring)
  have hgoal_eq :
      6 * α * (τ : ℝ) * L ^ 2 * σ ^ 2 + 3 * α * (τ : ℝ) * L ^ 2 * ‖thT - θStar‖ ^ 2 +
        2 * α * L ^ 2 * ∑ l ∈ Finset.Ico (t - τ) t,
          (‖constDelayGap α g θ₀ τ o l‖ ^ 2 + 2 * ‖virtualIterate α g θ₀ τ o l - θStar‖ ^ 2) =
      6 * (α * (τ : ℝ) * L ^ 2 * σ ^ 2) + 3 * (α * (τ : ℝ) * L ^ 2 * ‖thT - θStar‖ ^ 2) +
        2 * (α * L ^ 2 * ∑ l ∈ Finset.Ico (t - τ) t,
          (‖constDelayGap α g θ₀ τ o l‖ ^ 2 + 2 * ‖virtualIterate α g θ₀ τ o l - θStar‖ ^ 2)) := by
    ring
  dsimp only [th, thT] at *; linarith

private lemma norm_add_smul_sub_sq_le {α L : ℝ} (hα : 0 ≤ α) (hL : 0 < L) (hαL1 : α * L ≤ 1)
    (x y θStar : E) :
    ‖x + α • y - θStar‖ ^ 2 ≤ (1 + α * L) * ‖x - θStar‖ ^ 2 + 2 * (α / L) * ‖y‖ ^ 2 := by
  rw [add_sub_right_comm, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hα,
    real_inner_smul_right]
  have hyw : 2 * (‖x - θStar‖ * ‖y‖) ≤ L * ‖x - θStar‖ ^ 2 + ‖y‖ ^ 2 / L := by
    linarith [young_weighted (a := ‖x - θStar‖) (b := ‖y‖) hL]
  have hy := (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (abs_real_inner_le_norm _ _)) zero_le_two).trans hyw
  have heq1 : 2 * (α * ⟪x - θStar, y⟫_ℝ) = α * (2 * ⟪x - θStar, y⟫_ℝ) := by ring
  have heq2 : α * (L * ‖x - θStar‖ ^ 2 + ‖y‖ ^ 2 / L) =
      α * L * ‖x - θStar‖ ^ 2 + (α / L) * ‖y‖ ^ 2 := by ring
  have hyα : 2 * (α * ⟪x - θStar, y⟫_ℝ) ≤ α * L * ‖x - θStar‖ ^ 2 + (α / L) * ‖y‖ ^ 2 :=
    heq1.le.trans ((mul_le_mul_of_nonneg_left hy hα).trans heq2.le)
  have hα2L : α ^ 2 ≤ α / L := (le_div_iff₀ hL).mpr (by nlinarith)
  have hα2y := mul_le_mul_of_nonneg_right hα2L (sq_nonneg ‖y‖)
  have h2div : 2 * (α / L) * ‖y‖ ^ 2 = 2 * ((α / L) * ‖y‖ ^ 2) := by ring
  rw [mul_pow, add_mul, one_mul]; linarith

private lemma pow_one_add_le_inv {x y : ℝ} {τMix k : ℕ} (hx : 0 ≤ x) (hk : k ≤ τMix)
    (hxy : x * (τMix : ℝ) ≤ y) (hy : y < 1) : (1 + x) ^ k ≤ (1 - y)⁻¹ :=
  calc (1 + x) ^ k ≤ (1 + x) ^ τMix := pow_right_mono₀ (by linarith) hk
    _ ≤ Real.exp (x * (τMix : ℝ)) := one_add_pow_le_exp (by linarith) τMix
    _ ≤ Real.exp y := Real.exp_le_exp.mpr hxy
    _ ≤ (1 - y)⁻¹ := exp_le_inv_one_sub hy

/-- Pointwise bound `‖θ_k - θStar‖² ≤ 9 * σ²` for `k ≤ τMix` via `L`-weighted Young inequality. -/
theorem constDelaySeq_dist_sq_le_of_le {g : E → O → E} {L σ α : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hL : 1 ≤ L) {θ₀ θStar : E}
    (hθ₀ : ‖θ₀‖ ≤ σ) (hstar : ‖θStar‖ ≤ σ) (hα : 0 ≤ α) {τMix : ℕ} (hτMix : 1 ≤ τMix)
    (hstep : α ≤ 1 / (36 * L * (τMix : ℝ))) (τ : ℕ) (o : ℕ → O) {k : ℕ} (hk : k ≤ τMix) :
    ‖constDelaySeq α g θ₀ τ o k - θStar‖ ^ 2 ≤ 9 * σ ^ 2 := by
  have hLpos : 0 < L := hg.1; have hτpos : (0 : ℝ) < τMix := Nat.cast_pos.mpr hτMix
  have hαLτ : α * L * (τMix : ℝ) ≤ 1 / 36 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep hLpos.le) hτpos.le).trans_eq
      (by have hL0 := hLpos.ne'; have hτ0 := hτpos.ne'; field_simp)
  have hαL1 : α * L ≤ 1 := by
    have : 1 ≤ (τMix : ℝ) := Nat.one_le_cast.mpr hτMix; nlinarith [mul_nonneg hα hLpos.le]
  let ρ : ℝ := 1 + 9 * α * L; let β : ℝ := 12 * α * L * σ ^ 2
  have hρ1 : 1 ≤ ρ := by dsimp [ρ]; nlinarith [mul_nonneg hα hLpos.le]
  have hβ0 : 0 ≤ β := by dsimp [β]; positivity
  have hstep_r : ∀ n, ‖constDelaySeq α g θ₀ τ o (n + 1) - θStar‖ ^ 2 ≤
      (1 + α * L) * ‖constDelaySeq α g θ₀ τ o n - θStar‖ ^ 2 +
        8 * α * L * ‖constDelaySeq α g θ₀ τ o (n - τ) - θStar‖ ^ 2 + β := fun n => by
    by_cases hn : n < τ
    · rw [constDelaySeq_succ_lt _ _ _ _ _ hn, constDelaySeq_eq_init _ _ _ _ _ hn.le]
      nlinarith [sq_nonneg ‖constDelaySeq α g θ₀ τ o n - θStar‖,
        sq_nonneg ‖constDelaySeq α g θ₀ τ o (n - τ) - θStar‖, mul_nonneg hα hLpos.le, hβ0]
    · rw [constDelaySeq_succ_ge _ _ _ _ _ (Nat.not_lt.mp hn)]
      have hsub := norm_add_smul_sub_sq_le hα hLpos hαL1 (constDelaySeq α g θ₀ τ o n)
        (g (constDelaySeq α g θ₀ τ o (n - τ)) (o (n - τ))) θStar
      have hgn := mul_le_mul_of_nonneg_left
        (norm_op_sq_le_sub hg hstar (constDelaySeq α g θ₀ τ o (n - τ)) (o (n - τ)))
        (show 0 ≤ 2 * (α / L) by positivity)
      have heq : 2 * (α / L) * (4 * L ^ 2 * ‖constDelaySeq α g θ₀ τ o (n - τ) - θStar‖ ^ 2 +
          6 * L ^ 2 * σ ^ 2) = 8 * α * L * ‖constDelaySeq α g θ₀ τ o (n - τ) - θStar‖ ^ 2 + β := by
        dsimp [β]; have hL0 := hLpos.ne'; field_simp; ring
      linarith
  have hind : ∀ m s, s ≤ m →
      ‖constDelaySeq α g θ₀ τ o s - θStar‖ ^ 2 ≤ ρ ^ s * (‖θ₀ - θStar‖ ^ 2 + (s : ℝ) * β) := by
    intro m; induction m with
    | zero => intro s hs; obtain rfl := Nat.le_zero.mp hs; simp
    | succ m ih =>
      intro s hs; rcases Nat.lt_or_eq_of_le hs with hlt | rfl
      · exact ih s (Nat.lt_succ_iff.mp hlt)
      · have hle_m : m - τ ≤ m := Nat.sub_le m τ
        have hm1 := ih m le_rfl
        have hm2 : ‖constDelaySeq α g θ₀ τ o (m - τ) - θStar‖ ^ 2 ≤
            ρ ^ m * (‖θ₀ - θStar‖ ^ 2 + (m : ℝ) * β) := by
          have hpow := pow_right_mono₀ hρ1 hle_m
          have hcast : ((m - τ : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hle_m
          exact (ih (m - τ) hle_m).trans (by gcongr)
        have h1 := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ 1 + α * L)
        have h2 := mul_le_mul_of_nonneg_left hm2 (by positivity : 0 ≤ 8 * α * L)
        have hρ_pow1 : 1 ≤ ρ ^ (m + 1) := one_le_pow₀ hρ1
        calc ‖constDelaySeq α g θ₀ τ o (m + 1) - θStar‖ ^ 2
            ≤ (1 + α * L + 8 * α * L) * (ρ ^ m * (‖θ₀ - θStar‖ ^ 2 + (m : ℝ) * β)) + β := by
              rw [add_mul (1 + α * L) (8 * α * L)]; linarith [hstep_r m]
          _ = ρ ^ (m + 1) * (‖θ₀ - θStar‖ ^ 2 + (m : ℝ) * β) + β := by
              dsimp [ρ]; rw [pow_succ' (1 + 9 * α * L) m]; ring
          _ ≤ ρ ^ (m + 1) * (‖θ₀ - θStar‖ ^ 2 + (m : ℝ) * β) + ρ ^ (m + 1) * β := by nlinarith
          _ = ρ ^ (m + 1) * (‖θ₀ - θStar‖ ^ 2 + ((m + 1 : ℕ) : ℝ) * β) := by push_cast; ring
  have hρ_pow : ρ ^ k ≤ 2 :=
    (pow_one_add_le_inv (by positivity) hk (by linarith : 9 * α * L * (τMix : ℝ) ≤ 1 / 4)
      (by norm_num)).trans (by norm_num)
  have hr0 : ‖θ₀ - θStar‖ ^ 2 ≤ 4 * σ ^ 2 := by
    have := (norm_sub_le θ₀ θStar).trans (by linarith : ‖θ₀‖ + ‖θStar‖ ≤ 2 * σ)
    nlinarith [norm_nonneg (θ₀ - θStar)]
  have hkβ : (k : ℝ) * β ≤ (1 / 3) * σ ^ 2 := by
    have : (k : ℝ) * β ≤ (τMix : ℝ) * (12 * α * L * σ ^ 2) := by gcongr
    linarith [mul_le_mul_of_nonneg_right hαLτ (show 0 ≤ 12 * σ ^ 2 by positivity)]
  calc ‖constDelaySeq α g θ₀ τ o k - θStar‖ ^ 2
      ≤ ρ ^ k * (‖θ₀ - θStar‖ ^ 2 + (k : ℝ) * β) := hind k k le_rfl
    _ ≤ 2 * (4 * σ ^ 2 + (1 / 3) * σ ^ 2) :=
        mul_le_mul hρ_pow (add_le_add hr0 hkβ) (by positivity) (by norm_num)
    _ ≤ 9 * σ ^ 2 := by nlinarith [sq_nonneg σ]

/-- Pointwise bound `‖θ̃_k - θStar‖² ≤ 11 * σ²` for `k ≤ τMix` via `L`-weighted Young inequality. -/
theorem virtualIterate_dist_sq_le_of_le {g : E → O → E} {L σ α : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hL : 1 ≤ L) {θ₀ θStar : E}
    (hθ₀ : ‖θ₀‖ ≤ σ) (hstar : ‖θStar‖ ≤ σ) (hα : 0 ≤ α) {τMix : ℕ} (hτMix : 1 ≤ τMix)
    (hstep : α ≤ 1 / (36 * L * (τMix : ℝ))) (τ : ℕ) (o : ℕ → O) {k : ℕ} (hk : k ≤ τMix) :
    ‖virtualIterate α g θ₀ τ o k - θStar‖ ^ 2 ≤ 11 * σ ^ 2 := by
  have hLpos : 0 < L := hg.1; have hτpos : (0 : ℝ) < τMix := Nat.cast_pos.mpr hτMix
  have hαLτ : α * L * (τMix : ℝ) ≤ 1 / 36 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep hLpos.le) hτpos.le).trans_eq
      (by have hL0 := hLpos.ne'; have hτ0 := hτpos.ne'; field_simp)
  have hαL1 : α * L ≤ 1 := by
    have : 1 ≤ (τMix : ℝ) := Nat.one_le_cast.mpr hτMix; nlinarith [mul_nonneg hα hLpos.le]
  let β : ℝ := 84 * α * L * σ ^ 2
  have h1αL : 1 ≤ 1 + α * L := by linarith [mul_nonneg hα hLpos.le]
  have hind : ∀ n, n ≤ τMix → ‖virtualIterate α g θ₀ τ o n - θStar‖ ^ 2 ≤
      (1 + α * L) ^ n * (‖θ₀ - θStar‖ ^ 2 + (n : ℝ) * β) := fun n => by
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn1; have hn : n < τMix := Nat.lt_of_succ_le hn1
      have hθn := constDelaySeq_dist_sq_le_of_le hg hL hθ₀ hstar hα hτMix hstep τ o hn.le
      have hsub := norm_add_smul_sub_sq_le hα hLpos hαL1 (virtualIterate α g θ₀ τ o n)
        (g (constDelaySeq α g θ₀ τ o n) (o n)) θStar
      have hgn : 2 * (α / L) * ‖g (constDelaySeq α g θ₀ τ o n) (o n)‖ ^ 2 ≤ β := by
        have h1 := norm_op_sq_le_sub hg hstar (constDelaySeq α g θ₀ τ o n) (o n)
        have h2 : 4 * L ^ 2 * ‖constDelaySeq α g θ₀ τ o n - θStar‖ ^ 2 + 6 * L ^ 2 * σ ^ 2 ≤
            4 * L ^ 2 * (9 * σ ^ 2) + 6 * L ^ 2 * σ ^ 2 := by gcongr
        refine (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)).trans_eq ?_
        dsimp [β]; have hL0 := hLpos.ne'; field_simp; ring
      have hstep_v : ‖virtualIterate α g θ₀ τ o (n + 1) - θStar‖ ^ 2 ≤
          (1 + α * L) * ‖virtualIterate α g θ₀ τ o n - θStar‖ ^ 2 + β := by
        rw [virtualIterate_succ]; linarith
      have ihn := mul_le_mul_of_nonneg_left (ih hn.le) (by positivity : 0 ≤ 1 + α * L)
      have hpow1 : 1 ≤ (1 + α * L) ^ (n + 1) := one_le_pow₀ h1αL
      have hβ0 : 0 ≤ β := by dsimp [β]; positivity
      calc ‖virtualIterate α g θ₀ τ o (n + 1) - θStar‖ ^ 2
          ≤ (1 + α * L) ^ (n + 1) * (‖θ₀ - θStar‖ ^ 2 + (n : ℝ) * β) + β := by
            rw [pow_succ' (1 + α * L) n]; linarith
        _ ≤ (1 + α * L) ^ (n + 1) * (‖θ₀ - θStar‖ ^ 2 + (n : ℝ) * β) +
            (1 + α * L) ^ (n + 1) * β := by nlinarith
        _ = (1 + α * L) ^ (n + 1) * (‖θ₀ - θStar‖ ^ 2 + ((n + 1 : ℕ) : ℝ) * β) := by
            push_cast; ring
  have hpow_le : (1 + α * L) ^ k ≤ 36 / 35 :=
    (pow_one_add_le_inv (by positivity) hk hαLτ (by norm_num)).trans_eq (by norm_num)
  have hr0 : ‖θ₀ - θStar‖ ^ 2 ≤ 4 * σ ^ 2 := by
    have := (norm_sub_le θ₀ θStar).trans (by linarith : ‖θ₀‖ + ‖θStar‖ ≤ 2 * σ)
    nlinarith [norm_nonneg (θ₀ - θStar)]
  have hkβ : (k : ℝ) * β ≤ (7 / 3) * σ ^ 2 := by
    have : (k : ℝ) * β ≤ (τMix : ℝ) * (84 * α * L * σ ^ 2) := by gcongr
    linarith [mul_le_mul_of_nonneg_right hαLτ (show 0 ≤ 84 * σ ^ 2 by positivity)]
  calc ‖virtualIterate α g θ₀ τ o k - θStar‖ ^ 2
      ≤ (1 + α * L) ^ k * (‖θ₀ - θStar‖ ^ 2 + (k : ℝ) * β) := hind k hk
    _ ≤ (36 / 35) * (4 * σ ^ 2 + (7 / 3) * σ ^ 2) :=
        mul_le_mul hpow_le (add_le_add hr0 hkβ) (by positivity) (by norm_num)
    _ ≤ 11 * σ ^ 2 := by nlinarith [sq_nonneg σ]

/-- Expected mixing error bound for `t < τMix` (`th:thm1_l4` (iii), first branch). -/
theorem expect_inner_mixing_virtualIterate_le_of_lt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace O] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {o : ℕ → Ω → O} (ho : Adapted ℱ o) {g : E → O → E} {L σ α : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {π : Measure O} [IsProbabilityMeasure π] (hL : 1 ≤ L) {θ₀ θStar : E}
    (hθ₀ : ‖θ₀‖ ≤ σ) (hstar : ‖θStar‖ ≤ σ) (hα : 0 ≤ α) {τMix : ℕ} (hτMix : 1 ≤ τMix)
    (hstep : α ≤ 1 / (36 * L * (τMix : ℝ))) (τ : ℕ) {t : ℕ} (ht : t < τMix) :
    ∫ ω, ⟪virtualIterate α g θ₀ τ (fun k => o k ω) t - θStar,
        g (virtualIterate α g θ₀ τ (fun k => o k ω) t) (o t ω) -
          meanOp g π (virtualIterate α g θ₀ τ (fun k => o k ω) t)⟫_ℝ ∂P ≤
      111 * L ^ 2 * σ ^ 2 := by
  have hint := integrable_inner_mixing_virtualIterate (P := P) ho hg hg_meas (π := π) α θ₀ θStar τ t
  have hpt : ∀ ω, ⟪virtualIterate α g θ₀ τ (fun k => o k ω) t - θStar,
      g (virtualIterate α g θ₀ τ (fun k => o k ω) t) (o t ω) -
        meanOp g π (virtualIterate α g θ₀ τ (fun k => o k ω) t)⟫_ℝ ≤
      111 * L ^ 2 * σ ^ 2 := fun ω => by
    set thT := virtualIterate α g θ₀ τ (fun k => o k ω) t
    have hcs : ⟪thT - θStar, g thT (o t ω) - meanOp g π thT⟫_ℝ ≤
        (1 / 2) * ‖thT - θStar‖ ^ 2 + (1 / 2) * ‖g thT (o t ω) - meanOp g π thT‖ ^ 2 := by
      have := (le_abs_self _).trans
        (abs_real_inner_le_norm (thT - θStar) (g thT (o t ω) - meanOp g π thT))
      nlinarith [sq_nonneg (‖thT - θStar‖ - ‖g thT (o t ω) - meanOp g π thT‖)]
    have hdiff : ‖g thT (o t ω) - meanOp g π thT‖ ^ 2 ≤
        2 * ‖g thT (o t ω)‖ ^ 2 + 2 * ‖meanOp g π thT‖ ^ 2 := norm_sub_sq_le_two_add
    have hg1 := norm_op_sq_le hg thT (o t ω); have hg2 := norm_meanOp_sq_le hg (π := π) thT
    have hthT := norm_sq_le_two_sub_sq_add (θ := thT) (θStar := θStar)
    have hst : ‖θStar‖ ^ 2 ≤ σ ^ 2 := by nlinarith [norm_nonneg θStar, hg.2.1]
    have hL1 : 1 ≤ L ^ 2 := by nlinarith
    have hbd := virtualIterate_dist_sq_le_of_le hg hL hθ₀ hstar hα hτMix hstep τ
      (fun k => o k ω) ht.le
    nlinarith [sq_nonneg ‖thT - θStar‖, sq_nonneg L]
  exact (integral_mono hint (integrable_const _) hpt).trans_eq (by simp)

private lemma inner_T1_abs_le [MeasurableSpace O]
    {g : E → O → E} {L σ α : ℝ} (hg : IsLipschitzGrowth g L σ) (hα : 0 ≤ α)
    {π : Measure O} [IsProbabilityMeasure π] {θStar : E} (hstar : ‖θStar‖ ≤ σ) (θ₀ : E)
    (τ : ℕ) (o : ℕ → O) {t τMix : ℕ} (ht : τMix ≤ t) :
    |⟪virtualIterate α g θ₀ τ o t - virtualIterate α g θ₀ τ o (t - τMix),
        g (virtualIterate α g θ₀ τ o t) (o t) - meanOp g π (virtualIterate α g θ₀ τ o t)⟫_ℝ| ≤
      11 * α * L ^ 2 * (τMix : ℝ) * σ ^ 2 +
        6 * α * L ^ 2 * (τMix : ℝ) * ‖virtualIterate α g θ₀ τ o t - θStar‖ ^ 2 +
        α * L ^ 2 * ∑ l ∈ Finset.Ico (t - τMix) t, ‖constDelaySeq α g θ₀ τ o l‖ ^ 2 := by
  set thT := virtualIterate α g θ₀ τ o t; set thS := virtualIterate α g θ₀ τ o (t - τMix)
  have hg_sum : ‖g thT (o t) - meanOp g π thT‖ ≤ 2 * L * (‖thT‖ + σ) :=
    (norm_sub_le _ _).trans ((add_le_add (hg.2.2.2 _ _) (norm_meanOp_le hg _)).trans_eq (by ring))
  have hdrift := virtualIterate_sub_norm_le hg hα θ₀ τ o ht; rw [norm_sub_rev] at hdrift
  have hnn : 0 ≤ α * L ^ 2 := mul_nonneg hα (sq_nonneg L)
  have hnn_τ : 0 ≤ α * L ^ 2 * (τMix : ℝ) := mul_nonneg hnn (Nat.cast_nonneg τMix)
  have hcs : |⟪thT - thS, g thT (o t) - meanOp g π thT⟫_ℝ| ≤
      2 * α * L ^ 2 * (τMix : ℝ) * (σ * (‖thT‖ + σ)) +
        2 * α * L ^ 2 * ∑ l ∈ Finset.Ico (t - τMix) t,
          ‖constDelaySeq α g θ₀ τ o l‖ * (‖thT‖ + σ) := by
    refine ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hdrift hg_sum (norm_nonneg _) ((norm_nonneg _).trans hdrift))).trans_eq ?_
    simp only [add_mul, Finset.mul_sum, Finset.sum_mul]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun l _ => by ring)
  have hcard : (Finset.Ico (t - τMix) t).card = τMix := by rw [Nat.card_Ico]; omega
  have hterm1 : 2 * α * L ^ 2 * (τMix : ℝ) * (σ * (‖thT‖ + σ)) ≤
      3 * α * L ^ 2 * (τMix : ℝ) * σ ^ 2 + α * L ^ 2 * (τMix : ℝ) * ‖thT‖ ^ 2 := by
    have : 2 * (σ * (‖thT‖ + σ)) ≤ 3 * σ ^ 2 + ‖thT‖ ^ 2 := by nlinarith [sq_nonneg (σ - ‖thT‖)]
    linarith [mul_le_mul_of_nonneg_left this hnn_τ]
  have hterm2 : 2 * α * L ^ 2 * ∑ l ∈ Finset.Ico (t - τMix) t,
      ‖constDelaySeq α g θ₀ τ o l‖ * (‖thT‖ + σ) ≤
      α * L ^ 2 * ∑ l ∈ Finset.Ico (t - τMix) t, ‖constDelaySeq α g θ₀ τ o l‖ ^ 2 +
        2 * α * L ^ 2 * (τMix : ℝ) * ‖thT‖ ^ 2 + 2 * α * L ^ 2 * (τMix : ℝ) * σ ^ 2 := by
    have hsum := Finset.sum_le_sum fun l (_ : l ∈ Finset.Ico (t - τMix) t) =>
      show ‖constDelaySeq α g θ₀ τ o l‖ * (‖thT‖ + σ) ≤
          (1 / 2) * ‖constDelaySeq α g θ₀ τ o l‖ ^ 2 + ‖thT‖ ^ 2 + σ ^ 2 by
        nlinarith [sq_nonneg (‖constDelaySeq α g θ₀ τ o l‖ - (‖thT‖ + σ)), sq_nonneg (‖thT‖ - σ)]
    have hmul := mul_le_mul_of_nonneg_left hsum (mul_nonneg zero_le_two hnn)
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
      at hmul
    linarith
  have hthT := norm_sq_le_two_sub_sq_add (θ := thT) (θStar := θStar)
  have hst : ‖θStar‖ ^ 2 ≤ σ ^ 2 := by nlinarith [norm_nonneg θStar, hg.2.1]
  linarith [mul_le_mul_of_nonneg_left (show ‖thT‖ ^ 2 ≤ 2 * ‖thT - θStar‖ ^ 2 + 2 * σ ^ 2 by
    linarith) (show 0 ≤ 3 * α * L ^ 2 * (τMix : ℝ) by linarith)]

private lemma inner_T23_abs_le {g : E → O → E} {L σ α : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hα : 0 ≤ α) {τMix : ℕ} (hτMix : 1 ≤ τMix)
    (hstep : α ≤ 1 / (36 * L * (τMix : ℝ))) (θStar θ₀ : E) (τ : ℕ) (o : ℕ → O)
    {t : ℕ} (ht : τMix ≤ t) {Δ : E}
    (hΔ : ‖Δ‖ ≤ 2 * L * ‖virtualIterate α g θ₀ τ o (t - τMix) - virtualIterate α g θ₀ τ o t‖) :
    |⟪virtualIterate α g θ₀ τ o (t - τMix) - θStar, Δ⟫_ℝ| ≤
      2 * α * (τMix : ℝ) * L ^ 2 * σ ^ 2 +
        2 * α * (τMix : ℝ) * L ^ 2 * ‖virtualIterate α g θ₀ τ o t - θStar‖ ^ 2 +
        2 * α * L ^ 2 * ∑ l ∈ Finset.Ico (t - τMix) t, ‖constDelaySeq α g θ₀ τ o l‖ ^ 2 := by
  set thT := virtualIterate α g θ₀ τ o t; set thS := virtualIterate α g θ₀ τ o (t - τMix)
  set d := ‖thS - thT‖
  have htri : ‖thS - θStar‖ ≤ ‖thT - θStar‖ + d := by
    have heq : thS - θStar = (thT - θStar) + (thS - thT) := by abel
    exact (congrArg norm heq).trans_le (norm_add_le _ _)
  have h1 : |⟪thS - θStar, Δ⟫_ℝ| ≤ 2 * (L * ‖thT - θStar‖ * d + L * d ^ 2) :=
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul htri hΔ (norm_nonneg _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)))).trans_eq (by ring)
  have hcard : (Finset.Ico (t - τMix) t).card = τMix := by rw [Nat.card_Ico]; omega
  have ha1 : L * ‖thT - θStar‖ * d ≤
      (1 / 2) * α * (τMix : ℝ) * L ^ 2 * σ ^ 2 + α * (τMix : ℝ) * L ^ 2 * ‖thT - θStar‖ ^ 2 +
        (1 / 2) * α * L ^ 2 * ∑ l ∈ Finset.Ico (t - τMix) t, ‖constDelaySeq α g θ₀ τ o l‖ ^ 2 := by
    have hmul : L * ‖thT - θStar‖ * d ≤ α * (τMix : ℝ) * L ^ 2 * (σ * ‖thT - θStar‖) +
        α * L ^ 2 *
          ∑ l ∈ Finset.Ico (t - τMix) t, ‖constDelaySeq α g θ₀ τ o l‖ * ‖thT - θStar‖ := by
      refine (mul_le_mul_of_nonneg_left (virtualIterate_sub_norm_le hg hα θ₀ τ o ht)
        (mul_nonneg hg.1.le (norm_nonneg (thT - θStar)))).trans_eq ?_
      simp only [mul_add, Finset.mul_sum]
      exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun l _ => by ring)
    have hy1 : σ * ‖thT - θStar‖ ≤ (1 / 2) * (σ ^ 2 + ‖thT - θStar‖ ^ 2) := by
      nlinarith [sq_nonneg (σ - ‖thT - θStar‖)]
    have hy2 : ∑ l ∈ Finset.Ico (t - τMix) t, ‖constDelaySeq α g θ₀ τ o l‖ * ‖thT - θStar‖ ≤
        (1 / 2) * ∑ l ∈ Finset.Ico (t - τMix) t, ‖constDelaySeq α g θ₀ τ o l‖ ^ 2 +
          (1 / 2) * (τMix : ℝ) * ‖thT - θStar‖ ^ 2 := by
      have hs := Finset.sum_le_sum fun l (_ : l ∈ Finset.Ico (t - τMix) t) =>
        show ‖constDelaySeq α g θ₀ τ o l‖ * ‖thT - θStar‖ ≤
            (1 / 2) * ‖constDelaySeq α g θ₀ τ o l‖ ^ 2 + (1 / 2) * ‖thT - θStar‖ ^ 2 by
          nlinarith [sq_nonneg (‖constDelaySeq α g θ₀ τ o l‖ - ‖thT - θStar‖)]
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
        hcard] at hs
      linarith
    linarith [mul_le_mul_of_nonneg_left hy1 (show 0 ≤ α * (τMix : ℝ) * L ^ 2 by positivity),
      mul_le_mul_of_nonneg_left hy2 (show 0 ≤ α * L ^ 2 by positivity)]
  have hτpos : (0 : ℝ) < τMix := Nat.cast_pos.mpr hτMix
  have hαLτ : α * L * (τMix : ℝ) ≤ 1 / 4 := by
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep hg.1.le) hτpos.le
    have hL0 := hg.1.ne'; have hτ0 := hτpos.ne'
    have h36 : (1 / (36 * L * (τMix : ℝ))) * L * (τMix : ℝ) = 1 / 36 := by field_simp
    linarith
  have ha2 : L * d ^ 2 ≤ (1 / 2) * α * (τMix : ℝ) * L ^ 2 * σ ^ 2 +
      (1 / 2) * α * L ^ 2 * ∑ l ∈ Finset.Ico (t - τMix) t, ‖constDelaySeq α g θ₀ τ o l‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (virtualIterate_sub_norm_sq_le (α := α) hg θ₀ τ o ht)
      hg.1.le
    have h0 : 2 * (α * L * (τMix : ℝ)) ≤ 1 / 2 := by linarith
    have hc1 := mul_le_mul_of_nonneg_right h0 (show 0 ≤ α * (τMix : ℝ) * L ^ 2 * σ ^ 2 by
      positivity)
    have hsum_nn := Finset.sum_nonneg fun l (_ : l ∈ Finset.Ico (t - τMix) t) =>
      sq_nonneg ‖constDelaySeq α g θ₀ τ o l‖
    have hc2 :=
      mul_le_mul_of_nonneg_right h0 (mul_nonneg (show 0 ≤ α * L ^ 2 by positivity) hsum_nn)
    linarith
  linarith

private lemma integral_le_linear_Ico {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} {r θ : ℕ → Ω → ℝ} {s t : ℕ}
    (hf : Integrable f P) (hr : Integrable (r t) P) (hθ : ∀ l, Integrable (θ l) P)
    {c₁ c₂ c₃ : ℝ} (hpt : ∀ ω, f ω ≤ c₁ + c₂ * r t ω + c₃ * ∑ l ∈ Finset.Ico s t, θ l ω) :
    ∫ ω, f ω ∂P ≤ c₁ + c₂ * ∫ ω, r t ω ∂P + c₃ * ∑ l ∈ Finset.Ico s t, ∫ ω, θ l ω ∂P := by
  have hi : Integrable (fun ω => c₁ + c₂ * r t ω + c₃ * ∑ l ∈ Finset.Ico s t, θ l ω) P :=
    ((integrable_const c₁).add (hr.const_mul c₂)).add
      ((integrable_finsetSum _ fun l _ => hθ l).const_mul c₃)
  have hm := integral_mono hf hi hpt
  rw [integral_add (f := fun ω => c₁ + c₂ * r t ω)
      (g := fun ω => c₃ * ∑ l ∈ Finset.Ico s t, θ l ω)
      ((integrable_const c₁).add (hr.const_mul c₂))
      ((integrable_finsetSum _ fun l _ => hθ l).const_mul c₃),
    integral_add (f := fun _ => c₁) (g := fun ω => c₂ * r t ω)
      (integrable_const c₁) (hr.const_mul c₂),
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun l _ => hθ l] at hm
  simpa [Measure.real_def] using hm

omit [InnerProductSpace ℝ E] in
private lemma mixing_B1_mul_le {σ : ℝ} (hσ : 1 ≤ σ) {θStar : E} (hstar : ‖θStar‖ ≤ σ) (v : E) :
    ‖v - θStar‖ * (‖v‖ + 1) ≤ 2 * ‖v - θStar‖ ^ 2 + σ ^ 2 := by
  have htri : ‖v‖ ≤ ‖v - θStar‖ + ‖θStar‖ := by
    simpa [sub_add_cancel] using norm_add_le (v - θStar) θStar
  have hm := mul_le_mul_of_nonneg_left (show ‖v‖ + 1 ≤ ‖v - θStar‖ + 2 * σ by linarith)
    (norm_nonneg (v - θStar))
  nlinarith [sq_nonneg (‖v - θStar‖ - σ)]

private lemma mixing_B1_pt_le {g : E → O → E} {L σ α : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hL : 1 ≤ L) (hσ : 1 ≤ σ) {θStar : E} (hstar : ‖θStar‖ ≤ σ) (hα : 0 ≤ α)
    {τMix : ℕ} (hτMix : 1 ≤ τMix) (hstep : α ≤ 1 / (36 * L * (τMix : ℝ)))
    (θ₀ : E) (τ : ℕ) (o : ℕ → O) {t : ℕ} (ht : τMix ≤ t) :
    α * (‖virtualIterate α g θ₀ τ o (t - τMix) - θStar‖ *
        (‖virtualIterate α g θ₀ τ o (t - τMix)‖ + 1)) ≤
      2 * α * (τMix : ℝ) * L ^ 2 * σ ^ 2 +
        4 * α * (τMix : ℝ) * L ^ 2 * ‖virtualIterate α g θ₀ τ o t - θStar‖ ^ 2 +
        α * L ^ 2 * ∑ l ∈ Finset.Ico (t - τMix) t, ‖constDelaySeq α g θ₀ τ o l‖ ^ 2 := by
  set thT := virtualIterate α g θ₀ τ o t; set thS := virtualIterate α g θ₀ τ o (t - τMix)
  have hτpos : (0 : ℝ) < τMix := Nat.cast_pos.mpr hτMix
  have hτ1 : (1 : ℝ) ≤ τMix := Nat.one_le_cast.mpr hτMix
  have hL1 : 1 ≤ L ^ 2 := by nlinarith
  have hτL2 : 1 ≤ (τMix : ℝ) * L ^ 2 := by nlinarith
  have hα36 : α * L * (τMix : ℝ) ≤ 1 / 36 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep hg.1.le) hτpos.le).trans_eq
      (by have := hg.1.ne'; have := hτpos.ne'; field_simp)
  have h1 := mul_le_mul_of_nonneg_left (mixing_B1_mul_le hσ hstar thS) hα
  have hsq : ‖thS - θStar‖ ^ 2 ≤ 2 * ‖thT - θStar‖ ^ 2 + 2 * ‖thS - thT‖ ^ 2 := by
    have hsub : thS - θStar = (thT - θStar) - (thT - thS) := by abel
    rw [hsub, norm_sub_rev thS thT]; exact norm_sub_sq_le_two_add
  have h2 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * α by positivity)
  have h3 := mul_le_mul_of_nonneg_left (virtualIterate_sub_norm_sq_le (α := α) hg θ₀ τ o ht)
    (show 0 ≤ 4 * α by positivity)
  have hc1 : 4 * α * ‖thT - θStar‖ ^ 2 ≤ 4 * α * (τMix : ℝ) * L ^ 2 * ‖thT - θStar‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hτL2 (show 0 ≤ 4 * α by positivity)) (sq_nonneg ‖thT - θStar‖)
    linarith
  have hsq' : 8 * (α * L * (τMix : ℝ)) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hα (mul_nonneg hg.1.le hτpos.le)]
  have hc2a : 8 * L ^ 2 * α ^ 3 * (τMix : ℝ) ^ 2 * σ ^ 2 ≤ α * σ ^ 2 := by
    have heq : 8 * L ^ 2 * α ^ 3 * (τMix : ℝ) ^ 2 * σ ^ 2 =
        (8 * (α * L * (τMix : ℝ)) ^ 2) * (α * σ ^ 2) := by ring
    exact heq.le.trans ((mul_le_mul_of_nonneg_right hsq' (by positivity)).trans_eq (one_mul _))
  have hc2b : α * σ ^ 2 ≤ α * (τMix : ℝ) * L ^ 2 * σ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτL2 hα) (sq_nonneg σ)
    linarith
  have hsum_nn := Finset.sum_nonneg fun l (_ : l ∈ Finset.Ico (t - τMix) t) =>
    sq_nonneg ‖constDelaySeq α g θ₀ τ o l‖
  have hα1 : α ≤ 1 := hstep.trans (div_le_one_of_le₀ (by nlinarith) (by positivity))
  have hsmall : 8 * α ^ 2 * (τMix : ℝ) ≤ 1 := by
    have hL0 := hg.1.ne'
    calc 8 * α ^ 2 * (τMix : ℝ) = 8 * (α * L * (τMix : ℝ)) * (α / L) := by field_simp
      _ ≤ 8 * (1 / 36) * 1 := by gcongr; exact (div_le_one hg.1).mpr (hα1.trans hL)
      _ ≤ 1 := by norm_num
  have hc3 :=
    mul_le_mul_of_nonneg_right hsmall (mul_nonneg (show 0 ≤ α * L ^ 2 by positivity) hsum_nn)
  dsimp only [thT, thS] at *; linarith

/-- Expected mixing error bound for `τMix ≤ t` (`th:thm1_l4` (iii), second branch). -/
theorem expect_inner_mixing_virtualIterate_le_of_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace O] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {o : ℕ → Ω → O} {κ : Kernel O O} [IsMarkovKernel κ]
    (hMC : IsMarkovChain ℱ o κ P) {g : E → O → E} {L σ α : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {π : Measure O} [IsProbabilityMeasure π] {τMix : ℕ}
    (hMix : IsMixingTime g κ π α τMix) (hL : 1 ≤ L) (hσ : 1 ≤ σ) {θ₀ θStar : E}
    (hstar : ‖θStar‖ ≤ σ) (hα : 0 ≤ α) (hτMix : 1 ≤ τMix)
    (hstep : α ≤ 1 / (36 * L * (τMix : ℝ))) (τ : ℕ) {t : ℕ} (ht : τMix ≤ t)
    [CompleteSpace E] :
    ∫ ω, ⟪virtualIterate α g θ₀ τ (fun k => o k ω) t - θStar,
        g (virtualIterate α g θ₀ τ (fun k => o k ω) t) (o t ω) -
          meanOp g π (virtualIterate α g θ₀ τ (fun k => o k ω) t)⟫_ℝ ∂P ≤
      4 * α * (τMix : ℝ) * L ^ 2 *
          (8 * σ ^ 2 + 3 * ∫ ω, ‖virtualIterate α g θ₀ τ (fun k => o k ω) t - θStar‖ ^ 2 ∂P) +
        8 * α * L ^ 2 * ∑ l ∈ Finset.Ico (t - τMix) t,
          (∫ ω, ‖constDelayGap α g θ₀ τ (fun k => o k ω) l‖ ^ 2 ∂P +
            2 * ∫ ω, ‖virtualIterate α g θ₀ τ (fun k => o k ω) l - θStar‖ ^ 2 ∂P) := by
  let s := t - τMix
  let th := fun l ω => constDelaySeq α g θ₀ τ (fun k => o k ω) l
  let thT := fun l ω => virtualIterate α g θ₀ τ (fun k => o k ω) l
  let F : Ω → ℝ := fun ω => ⟪thT t ω - θStar, g (thT t ω) (o t ω) - meanOp g π (thT t ω)⟫_ℝ
  let B1 : Ω → ℝ := fun ω => ⟪thT s ω - θStar, g (thT s ω) (o t ω) - meanOp g π (thT s ω)⟫_ℝ
  have hthT_s_sm := stronglyMeasurable_virtualIterate hMC.adapted hg hg_meas α θ₀ τ s
  have hthT_s_sq := integrable_virtualIterate_norm_sq (P := P) hMC.adapted hg hg_meas α θ₀ τ s
  have hthT_t_rsq :=
    integrable_virtualIterate_dist_sq (P := P) hMC.adapted hg hg_meas α θ₀ θStar τ t
  have hr_s_sq := integrable_virtualIterate_dist_sq (P := P) hMC.adapted hg hg_meas α θ₀ θStar τ s
  have hθ_sq : ∀ l, Integrable (fun ω => ‖th l ω‖ ^ 2) P :=
    fun l => integrable_constDelaySeq_norm_sq hMC.adapted hg hg_meas α θ₀ τ l
  have hF_int := integrable_inner_mixing_virtualIterate (P := P) hMC.adapted hg hg_meas
    (π := π) α θ₀ θStar τ t
  have hsk : s + τMix = t := Nat.sub_add_cancel ht
  obtain ⟨hB1_int0, hB1_le0⟩ := markov_inner_mixing_le hMC hg hg_meas hMix (le_refl τMix)
    (hthT_s_sm.sub stronglyMeasurable_const) hthT_s_sm hr_s_sq hthT_s_sq
  have hB1_int : Integrable B1 P := by simpa only [B1, hsk, Pi.sub_apply] using hB1_int0
  have hB1_le : ∫ ω, B1 ω ∂P ≤ ∫ ω, α * (‖thT s ω - θStar‖ * (‖thT s ω‖ + 1)) ∂P := by
    rw [integral_const_mul]; simpa only [B1, hsk, Pi.sub_apply] using hB1_le0
  have hrem_pt : ∀ ω, (F - B1) ω ≤ 13 * α * (τMix : ℝ) * L ^ 2 * σ ^ 2 +
      8 * α * (τMix : ℝ) * L ^ 2 * ‖thT t ω - θStar‖ ^ 2 +
      3 * α * L ^ 2 * ∑ l ∈ Finset.Ico s t, ‖th l ω‖ ^ 2 := fun ω => by
    let Δ := (g (thT t ω) (o t ω) - g (thT s ω) (o t ω)) +
      (meanOp g π (thT s ω) - meanOp g π (thT t ω))
    have hsplit : (F - B1) ω =
        ⟪thT t ω - thT s ω, g (thT t ω) (o t ω) - meanOp g π (thT t ω)⟫_ℝ +
          ⟪thT s ω - θStar, Δ⟫_ℝ := by
      change F ω - B1 ω = _; dsimp [F, B1]
      have h1 : thT t ω - θStar = (thT t ω - thT s ω) + (thT s ω - θStar) := by abel
      have h2 : g (thT t ω) (o t ω) - meanOp g π (thT t ω) =
          (g (thT s ω) (o t ω) - meanOp g π (thT s ω)) + Δ := by dsimp [Δ]; abel
      rw [h1, inner_add_left, h2]; simp only [inner_add_right]; ring
    have hΔ : ‖Δ‖ ≤ 2 * L * ‖thT s ω - thT t ω‖ := by
      calc ‖Δ‖ ≤ ‖g (thT t ω) (o t ω) - g (thT s ω) (o t ω)‖ +
            ‖meanOp g π (thT s ω) - meanOp g π (thT t ω)‖ := norm_add_le _ _
        _ ≤ L * ‖thT t ω - thT s ω‖ + L * ‖thT s ω - thT t ω‖ :=
            add_le_add (hg.2.2.1 _ _ _) (norm_meanOp_sub_le hg hg_meas _ _)
        _ = 2 * L * ‖thT s ω - thT t ω‖ := by rw [norm_sub_rev (thT t ω) (thT s ω)]; ring
    have ht1 := (le_abs_self _).trans
      (inner_T1_abs_le hg hα (π := π) hstar θ₀ τ (fun k => o k ω) ht)
    have ht23 := (le_abs_self _).trans
      (inner_T23_abs_le hg hα hτMix hstep θStar θ₀ τ (fun k => o k ω) ht hΔ)
    rw [hsplit]; linarith
  have hrem_bound := integral_le_linear_Ico (hF_int.sub hB1_int) hthT_t_rsq hθ_sq (s := s) (t := t)
    (r := fun l ω => ‖thT l ω - θStar‖ ^ 2) (θ := fun l ω => ‖th l ω‖ ^ 2) hrem_pt
  have hint_lhs : Integrable (fun ω => α * (‖thT s ω - θStar‖ * (‖thT s ω‖ + 1))) P := by
    refine (Integrable.mono' ((hr_s_sq.const_mul 2).add (integrable_const (σ ^ 2)))
      (((hthT_s_sm.mono (ℱ.le _)).sub stronglyMeasurable_const).norm.mul
        ((hthT_s_sm.mono (ℱ.le _)).norm.add stronglyMeasurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)).const_mul α
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))]
    exact mixing_B1_mul_le hσ hstar (thT s ω)
  have hB1_bound := hB1_le.trans (integral_le_linear_Ico hint_lhs hthT_t_rsq hθ_sq (s := s) (t := t)
    (r := fun l ω => ‖thT l ω - θStar‖ ^ 2) (θ := fun l ω => ‖th l ω‖ ^ 2)
    fun ω => mixing_B1_pt_le hg hL hσ hstar hα hτMix hstep θ₀ τ (fun k => o k ω) ht)
  have hθ_sum_le : ∑ l ∈ Finset.Ico s t, ∫ ω, ‖th l ω‖ ^ 2 ∂P ≤
      2 * ∑ l ∈ Finset.Ico s t, (∫ ω, ‖constDelayGap α g θ₀ τ (fun k => o k ω) l‖ ^ 2 ∂P +
        2 * ∫ ω, ‖thT l ω - θStar‖ ^ 2 ∂P) + 4 * (τMix : ℝ) * σ ^ 2 := by
    have hcard : (Finset.Ico s t).card = τMix := by rw [Nat.card_Ico]; omega
    calc ∑ l ∈ Finset.Ico s t, ∫ ω, ‖th l ω‖ ^ 2 ∂P
        ≤ ∑ l ∈ Finset.Ico s t, (2 * (∫ ω, ‖constDelayGap α g θ₀ τ (fun k => o k ω) l‖ ^ 2 ∂P +
            2 * ∫ ω, ‖thT l ω - θStar‖ ^ 2 ∂P) + 4 * σ ^ 2) :=
          Finset.sum_le_sum fun l _ => by
            have hd_int := integrable_constDelayGap_norm_sq (P := P) hMC.adapted hg hg_meas α θ₀ τ l
            have hr_int := integrable_virtualIterate_dist_sq (P := P) hMC.adapted hg hg_meas
              α θ₀ θStar τ l
            have h12 : Integrable (fun ω =>
                2 * ‖constDelayGap α g θ₀ τ (fun k => o k ω) l‖ ^ 2 +
                  4 * ‖thT l ω - θStar‖ ^ 2) P :=
              (hd_int.const_mul 2).add (hr_int.const_mul 4)
            have hi : Integrable (fun ω => 2 * ‖constDelayGap α g θ₀ τ (fun k => o k ω) l‖ ^ 2 +
                4 * ‖thT l ω - θStar‖ ^ 2 + 4 * σ ^ 2) P :=
              h12.add (integrable_const (4 * σ ^ 2))
            have hm := integral_mono (hθ_sq l) hi
              fun ω => norm_constDelaySeq_sq_le hstar α θ₀ τ (fun k => o k ω) l (g := g)
            rw [integral_add h12 (integrable_const (4 * σ ^ 2)),
              integral_add (hd_int.const_mul 2) (hr_int.const_mul 4), integral_const_mul,
              integral_const_mul] at hm
            simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
              smul_eq_mul, one_mul] at hm
            linarith
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
            hcard]
          ring
  have hsub_int : ∫ ω, F ω ∂P - ∫ ω, B1 ω ∂P = ∫ ω, (F - B1) ω ∂P :=
    (integral_sub hF_int hB1_int).symm
  have hsum_combine : ∫ ω, F ω ∂P ≤
      15 * (α * (τMix : ℝ) * L ^ 2 * σ ^ 2) +
        12 * (α * (τMix : ℝ) * L ^ 2 * ∫ ω, ‖thT t ω - θStar‖ ^ 2 ∂P) +
        4 * (α * L ^ 2 * ∑ l ∈ Finset.Ico s t, ∫ ω, ‖th l ω‖ ^ 2 ∂P) := by
    have h1 : 13 * α * (τMix : ℝ) * L ^ 2 * σ ^ 2 + 2 * α * (τMix : ℝ) * L ^ 2 * σ ^ 2 =
        15 * (α * (τMix : ℝ) * L ^ 2 * σ ^ 2) := by ring
    have h2 : 8 * α * (τMix : ℝ) * L ^ 2 * ∫ ω, ‖thT t ω - θStar‖ ^ 2 ∂P +
        4 * α * (τMix : ℝ) * L ^ 2 * ∫ ω, ‖thT t ω - θStar‖ ^ 2 ∂P =
        12 * (α * (τMix : ℝ) * L ^ 2 * ∫ ω, ‖thT t ω - θStar‖ ^ 2 ∂P) := by ring
    have h3 : 3 * α * L ^ 2 * ∑ l ∈ Finset.Ico s t, ∫ ω, ‖th l ω‖ ^ 2 ∂P +
        α * L ^ 2 * ∑ l ∈ Finset.Ico s t, ∫ ω, ‖th l ω‖ ^ 2 ∂P =
        4 * (α * L ^ 2 * ∑ l ∈ Finset.Ico s t, ∫ ω, ‖th l ω‖ ^ 2 ∂P) := by ring
    dsimp only [F, thT, th, s] at *; linarith
  have h4θ : 4 * (α * L ^ 2 * ∑ l ∈ Finset.Ico s t, ∫ ω, ‖th l ω‖ ^ 2 ∂P) ≤
      8 * α * L ^ 2 * ∑ l ∈ Finset.Ico s t,
          (∫ ω, ‖constDelayGap α g θ₀ τ (fun k => o k ω) l‖ ^ 2 ∂P +
            2 * ∫ ω, ‖thT l ω - θStar‖ ^ 2 ∂P) +
        16 * (α * (τMix : ℝ) * L ^ 2 * σ ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hθ_sum_le (show 0 ≤ 4 * α * L ^ 2 by positivity)
    have h4L : 4 * α * L ^ 2 * ∑ l ∈ Finset.Ico s t, ∫ ω, ‖th l ω‖ ^ 2 ∂P =
        4 * (α * L ^ 2 * ∑ l ∈ Finset.Ico s t, ∫ ω, ‖th l ω‖ ^ 2 ∂P) := by ring
    linarith
  have hgoal_eq :
      4 * α * (τMix : ℝ) * L ^ 2 * (8 * σ ^ 2 + 3 * ∫ ω, ‖thT t ω - θStar‖ ^ 2 ∂P) =
        32 * (α * (τMix : ℝ) * L ^ 2 * σ ^ 2) +
          12 * (α * (τMix : ℝ) * L ^ 2 * ∫ ω, ‖thT t ω - θStar‖ ^ 2 ∂P) := by ring
  have hcσ : 0 ≤ α * (τMix : ℝ) * L ^ 2 * σ ^ 2 := by positivity
  dsimp only [s, th, thT, F] at *; linarith

/-- Combined expected mixing error bound for all `t : ℕ` (`th:thm1_l4` (iii)). -/
theorem expect_inner_mixing_virtualIterate_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace O] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {o : ℕ → Ω → O} {κ : Kernel O O} [IsMarkovKernel κ]
    (hMC : IsMarkovChain ℱ o κ P) {g : E → O → E} {L σ α : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {π : Measure O} [IsProbabilityMeasure π] {τMix : ℕ}
    (hMix : IsMixingTime g κ π α τMix) (hL : 1 ≤ L) (hσ : 1 ≤ σ) {θ₀ θStar : E}
    (hθ₀ : ‖θ₀‖ ≤ σ) (hstar : ‖θStar‖ ≤ σ) (hα : 0 ≤ α) (hτMix : 1 ≤ τMix)
    (hstep : α ≤ 1 / (36 * L * (τMix : ℝ))) (τ t : ℕ) [CompleteSpace E] :
    ∫ ω, ⟪virtualIterate α g θ₀ τ (fun k => o k ω) t - θStar,
        g (virtualIterate α g θ₀ τ (fun k => o k ω) t) (o t ω) -
          meanOp g π (virtualIterate α g θ₀ τ (fun k => o k ω) t)⟫_ℝ ∂P ≤
      4 * α * (τMix : ℝ) * L ^ 2 *
          (8 * σ ^ 2 + 3 * ∫ ω, ‖virtualIterate α g θ₀ τ (fun k => o k ω) t - θStar‖ ^ 2 ∂P) +
        8 * α * L ^ 2 * ∑ l ∈ Finset.Ico (t - τMix) t,
          (∫ ω, ‖constDelayGap α g θ₀ τ (fun k => o k ω) l‖ ^ 2 ∂P +
            2 * ∫ ω, ‖virtualIterate α g θ₀ τ (fun k => o k ω) l - θStar‖ ^ 2 ∂P) +
        (if t < τMix then 111 * L ^ 2 * σ ^ 2 else 0) := by
  by_cases ht : t < τMix
  · simp only [ht, ↓reduceIte]
    have hlt := expect_inner_mixing_virtualIterate_le_of_lt (P := P) hMC.adapted hg hg_meas
      (π := π) hL hθ₀ hstar hα hτMix hstep τ ht
    have hq0 : 0 ≤ 4 * α * (τMix : ℝ) * L ^ 2 *
        (8 * σ ^ 2 + 3 * ∫ ω, ‖virtualIterate α g θ₀ τ (fun k => o k ω) t - θStar‖ ^ 2 ∂P) +
        8 * α * L ^ 2 * ∑ l ∈ Finset.Ico (t - τMix) t,
          (∫ ω, ‖constDelayGap α g θ₀ τ (fun k => o k ω) l‖ ^ 2 ∂P +
            2 * ∫ ω, ‖virtualIterate α g θ₀ τ (fun k => o k ω) l - θStar‖ ^ 2 ∂P) :=
      add_nonneg (mul_nonneg (by positivity) (add_nonneg (by positivity) (mul_nonneg (by norm_num)
          (integral_nonneg fun _ => sq_nonneg _))))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => add_nonneg
          (integral_nonneg fun _ => sq_nonneg _)
          (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))))
    linarith
  · simp only [ht, ↓reduceIte, add_zero]
    exact expect_inner_mixing_virtualIterate_le_of_ge hMC hg hg_meas hMix hL hσ hstar
      hα hτMix hstep τ (Nat.not_lt.mp ht)

end MixingBounds

end Papers.arxiv_2402_11800
