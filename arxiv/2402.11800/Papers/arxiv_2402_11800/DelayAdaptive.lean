module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Adibi, Nicolo Dal Fabbro, Luca
   Schenato, Sanjeev Kulkarni, H. Vincent Poor, George J. Pappas, Hamed Hassani, Aritra Mitra,
   "Stochastic Approximation with Delayed Updates: Finite-Time Rates under Markovian Sampling",
   arXiv:2402.11800 (v3), https://arxiv.org/abs/2402.11800v3. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11800.MarkovMixing

/-!
# Delay-Adaptive Stochastic Approximation: Algorithm, Drift, and Update Count

Core algorithm, error decomposition, measurability/`L²` integrability, pathwise drift bounds,
and update-count lower bound for delay-adaptive stochastic approximation (`arXiv:2402.11800v3`,
Section 5 and Appendix B.3):

1. **Algorithm, update gate, and decomposition** (`eq:algo`, `eq:analTauavg`):
   `delayAdaptiveSeq`, `updateGate`, `updateCount`, `avgDelay`, `adaptErr`, `adaptJ1`–`adaptJ3`,
   `delayAdaptive_dist_sq_succ`, `stronglyMeasurable_delayAdaptiveSeq`,
   `integrable_delayAdaptiveSeq_norm_sq`, `integrable_delayAdaptiveSeq_dist_sq`.
2. **Drift bound and update count** (`lemma:lemmaSrikantOurs`, `th:lemmaAtleast`):
   `delayAdaptive_step_norm_le`, `delayAdaptive_drift_norm_le_norm`,
   `delayAdaptive_drift_norm_le`, `delayAdaptive_drift_norm_sq_le`, `delayAdaptive_updateCount_ge`.

## Formalization Notes

Under `Definition 1` and `Assumptions 1–4`, `lemma:lemmaSrikantOurs` omits the step-size condition
`α * τ * L ≤ 1 / 4` and states `β = L * ε + L * σ` in place of `ε + σ`; see
`README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.Probability
open scoped BigOperators NNReal ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2402_11800

/-! ### 1. Algorithm definition, indicators, and decomposition (`eq:algo`, `eq:analTauavg`) -/

section AlgoDefs

variable {E O : Type*} [NormedAddCommGroup E] [SMul ℝ E]

/-- Delay-adaptive stochastic approximation recursion (`eq:algo`). -/
noncomputable def delayAdaptiveSeq (α ε : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ → ℕ)
    (o : ℕ → O) : ℕ → E
  | 0 => θ₀
  | t + 1 =>
      let θt := delayAdaptiveSeq α ε g θ₀ τ o t
      let θdel := delayAdaptiveSeq α ε g θ₀ τ o (t - τ t)
      if ‖θt - θdel‖ ≤ ε then θt + α • g θdel (o (t - τ t)) else θt

@[simp] theorem delayAdaptiveSeq_zero (α ε : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ → ℕ)
    (o : ℕ → O) : delayAdaptiveSeq α ε g θ₀ τ o 0 = θ₀ := by rw [delayAdaptiveSeq]

theorem delayAdaptiveSeq_succ (α ε : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ → ℕ) (o : ℕ → O)
    (t : ℕ) :
    delayAdaptiveSeq α ε g θ₀ τ o (t + 1) =
      if ‖delayAdaptiveSeq α ε g θ₀ τ o t -
          delayAdaptiveSeq α ε g θ₀ τ o (t - τ t)‖ ≤ ε then
        delayAdaptiveSeq α ε g θ₀ τ o t +
          α • g (delayAdaptiveSeq α ε g θ₀ τ o (t - τ t)) (o (t - τ t))
      else delayAdaptiveSeq α ε g θ₀ τ o t := by rw [delayAdaptiveSeq]

/-- Update-gate indicator event `I_t = 1`, i.e., `‖θ_t - θ_{t - τ t}‖ ≤ ε`. -/
def updateGate (α ε : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ → ℕ) (o : ℕ → O) (t : ℕ) : Prop :=
  ‖delayAdaptiveSeq α ε g θ₀ τ o t - delayAdaptiveSeq α ε g θ₀ τ o (t - τ t)‖ ≤ ε

@[simp] theorem updateGate_iff (α ε : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ → ℕ) (o : ℕ → O)
    (t : ℕ) :
    updateGate α ε g θ₀ τ o t ↔
      ‖delayAdaptiveSeq α ε g θ₀ τ o t - delayAdaptiveSeq α ε g θ₀ τ o (t - τ t)‖ ≤ ε :=
  Iff.rfl

/-- Number of updates executed in the first `T` iterations `t ∈ {0, ..., T - 1}`. -/
noncomputable def updateCount (α ε : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ → ℕ) (o : ℕ → O)
    (T : ℕ) : ℕ :=
  #{t ∈ Finset.range T |
    ‖delayAdaptiveSeq α ε g θ₀ τ o t - delayAdaptiveSeq α ε g θ₀ τ o (t - τ t)‖ ≤ ε}

theorem updateCount_def (α ε : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ → ℕ) (o : ℕ → O) (T : ℕ) :
    updateCount α ε g θ₀ τ o T =
      #{t ∈ Finset.range T |
        ‖delayAdaptiveSeq α ε g θ₀ τ o t - delayAdaptiveSeq α ε g θ₀ τ o (t - τ t)‖ ≤ ε} := rfl

@[simp] theorem updateCount_zero (α ε : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ → ℕ)
    (o : ℕ → O) : updateCount α ε g θ₀ τ o 0 = 0 := by simp [updateCount_def]

theorem updateCount_succ_of_gate {α ε : ℝ} {g : E → O → E} {θ₀ : E} {τ : ℕ → ℕ} {o : ℕ → O}
    {t : ℕ} (h : updateGate α ε g θ₀ τ o t) :
    updateCount α ε g θ₀ τ o (t + 1) = updateCount α ε g θ₀ τ o t + 1 := by
  classical
  have hg := (updateGate_iff ..).mp h
  simp only [updateCount_def, Finset.range_add_one, Finset.filter_insert, hg, ↓reduceIte]
  exact Finset.card_insert_of_notMem (by simp)

theorem updateCount_succ_of_not_gate {α ε : ℝ} {g : E → O → E} {θ₀ : E} {τ : ℕ → ℕ}
    {o : ℕ → O} {t : ℕ} (h : ¬ updateGate α ε g θ₀ τ o t) :
    updateCount α ε g θ₀ τ o (t + 1) = updateCount α ε g θ₀ τ o t := by
  classical
  have hg : ¬ ‖delayAdaptiveSeq α ε g θ₀ τ o t -
      delayAdaptiveSeq α ε g θ₀ τ o (t - τ t)‖ ≤ ε := mt (updateGate_iff ..).mpr h
  simp [updateCount_def, Finset.range_add_one, Finset.filter_insert, hg]

/-- Average delay `τ_avg = (1 / T) ∑_{t = 1}^T τ_t`. -/
noncomputable def avgDelay (τ : ℕ → ℕ) (T : ℕ) : ℝ := (∑ t ∈ Finset.Icc 1 T, (τ t : ℝ)) / T

theorem avgDelay_def (τ : ℕ → ℕ) (T : ℕ) :
    avgDelay τ T = (∑ t ∈ Finset.Icc 1 T, (τ t : ℝ)) / T := rfl

theorem avgDelay_nonneg (τ : ℕ → ℕ) (T : ℕ) : 0 ≤ avgDelay τ T :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

end AlgoDefs

section Decomposition

variable {E O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Delay-induced operator discrepancy `e_t = g(θ_t, o_t) - g(θ_{t - τ t}, o_{t - τ t})`. -/
noncomputable def adaptErr (α ε : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ → ℕ) (o : ℕ → O)
    (t : ℕ) : E :=
  g (delayAdaptiveSeq α ε g θ₀ τ o t) (o t) -
    g (delayAdaptiveSeq α ε g θ₀ τ o (t - τ t)) (o (t - τ t))

theorem adaptErr_def (α ε : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ → ℕ) (o : ℕ → O) (t : ℕ) :
    adaptErr α ε g θ₀ τ o t =
      g (delayAdaptiveSeq α ε g θ₀ τ o t) (o t) -
        g (delayAdaptiveSeq α ε g θ₀ τ o (t - τ t)) (o (t - τ t)) := rfl

/-- Non-delayed progress term `K_{t,1} = ‖θ_t - θStar + α • g(θ_t, o_t)‖²`. -/
noncomputable def adaptJ1 (α ε : ℝ) (g : E → O → E) (θ₀ θStar : E) (τ : ℕ → ℕ)
    (o : ℕ → O) (t : ℕ) : ℝ :=
  ‖delayAdaptiveSeq α ε g θ₀ τ o t - θStar + α • g (delayAdaptiveSeq α ε g θ₀ τ o t) (o t)‖ ^ 2

theorem adaptJ1_def (α ε : ℝ) (g : E → O → E) (θ₀ θStar : E) (τ : ℕ → ℕ) (o : ℕ → O) (t : ℕ) :
    adaptJ1 α ε g θ₀ θStar τ o t =
      ‖delayAdaptiveSeq α ε g θ₀ τ o t - θStar +
        α • g (delayAdaptiveSeq α ε g θ₀ τ o t) (o t)‖ ^ 2 := rfl

/-- Squared delay error `K_{t,2} = ‖e_t‖²`. -/
noncomputable def adaptJ2 (α ε : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ → ℕ) (o : ℕ → O)
    (t : ℕ) : ℝ := ‖adaptErr α ε g θ₀ τ o t‖ ^ 2

theorem adaptJ2_def (α ε : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ → ℕ) (o : ℕ → O) (t : ℕ) :
    adaptJ2 α ε g θ₀ τ o t = ‖adaptErr α ε g θ₀ τ o t‖ ^ 2 := rfl

/-- Cross inner-product term `K_{t,3} = ⟪e_t, θ_t - θStar + α • g(θ_t, o_t)⟫_ℝ`. -/
noncomputable def adaptJ3 (α ε : ℝ) (g : E → O → E) (θ₀ θStar : E) (τ : ℕ → ℕ)
    (o : ℕ → O) (t : ℕ) : ℝ :=
  ⟪adaptErr α ε g θ₀ τ o t,
    delayAdaptiveSeq α ε g θ₀ τ o t - θStar + α • g (delayAdaptiveSeq α ε g θ₀ τ o t) (o t)⟫_ℝ

theorem adaptJ3_def (α ε : ℝ) (g : E → O → E) (θ₀ θStar : E) (τ : ℕ → ℕ) (o : ℕ → O) (t : ℕ) :
    adaptJ3 α ε g θ₀ θStar τ o t =
      ⟪adaptErr α ε g θ₀ τ o t,
        delayAdaptiveSeq α ε g θ₀ τ o t - θStar +
          α • g (delayAdaptiveSeq α ε g θ₀ τ o t) (o t)⟫_ℝ := rfl

/-- One-step squared-distance identity (`eq:analTauavg`) on the update gate `updateGate t`. -/
theorem delayAdaptive_dist_sq_succ (α ε : ℝ) (g : E → O → E) (θ₀ θStar : E) (τ : ℕ → ℕ)
    (o : ℕ → O) {t : ℕ} (h : updateGate α ε g θ₀ τ o t) :
    ‖delayAdaptiveSeq α ε g θ₀ τ o (t + 1) - θStar‖ ^ 2 =
      adaptJ1 α ε g θ₀ θStar τ o t + α ^ 2 * adaptJ2 α ε g θ₀ τ o t -
        2 * α * adaptJ3 α ε g θ₀ θStar τ o t := by
  have hg := (updateGate_iff ..).mp h
  rw [delayAdaptiveSeq_succ]; simp only [hg, ↓reduceIte]
  set θt := delayAdaptiveSeq α ε g θ₀ τ o t
  set et := adaptErr α ε g θ₀ τ o t
  set v := θt - θStar + α • g θt (o t)
  have hvec : θt + α • g (delayAdaptiveSeq α ε g θ₀ τ o (t - τ t)) (o (t - τ t)) - θStar =
      v - α • et := by simp only [v, et, adaptErr_def, smul_sub]; abel
  have hinn : ⟪v, α • et⟫_ℝ = α * ⟪et, v⟫_ℝ := by
    rw [real_inner_comm, inner_smul_left]; simp
  rw [hvec, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hinn]
  simp only [adaptJ1_def, adaptJ2_def, adaptJ3_def, v, et]; ring

/-- One-step squared-distance identity off the update gate (`¬ updateGate t`). -/
theorem delayAdaptive_dist_sq_succ_idle (α ε : ℝ) (g : E → O → E) (θ₀ θStar : E)
    (τ : ℕ → ℕ) (o : ℕ → O) {t : ℕ} (h : ¬ updateGate α ε g θ₀ τ o t) :
    ‖delayAdaptiveSeq α ε g θ₀ τ o (t + 1) - θStar‖ ^ 2 =
      ‖delayAdaptiveSeq α ε g θ₀ τ o t - θStar‖ ^ 2 := by
  have hg : ¬ ‖delayAdaptiveSeq α ε g θ₀ τ o t -
      delayAdaptiveSeq α ε g θ₀ τ o (t - τ t)‖ ≤ ε := mt (updateGate_iff ..).mpr h
  rw [delayAdaptiveSeq_succ]; simp only [hg, ↓reduceIte]

end Decomposition

section MeasurabilityBase

variable {E Ω O : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} [MeasurableSpace O]

/-- Difference of two `L²` strongly measurable random vectors is `L²`. -/
theorem delayAdaptive_integrable_sub_sq {P : Measure Ω} {X Y : Ω → E}
    (hXm : StronglyMeasurable X) (hYm : StronglyMeasurable Y)
    (hX : Integrable (fun ω => ‖X ω‖ ^ 2) P) (hY : Integrable (fun ω => ‖Y ω‖ ^ 2) P) :
    Integrable (fun ω => ‖X ω - Y ω‖ ^ 2) P := by
  refine Integrable.mono' ((hX.const_mul 2).add (hY.const_mul 2))
    ((hXm.sub hYm).norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  have := norm_sub_le (X ω) (Y ω)
  nlinarith [norm_nonneg (X ω - Y ω), sq_nonneg (‖X ω‖ - ‖Y ω‖)]

/-- Shifting an `L²` strongly measurable random vector by a constant preserves `L²`. -/
theorem delayAdaptive_integrable_sub_const_sq {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E}
    (hXm : StronglyMeasurable X) (hX : Integrable (fun ω => ‖X ω‖ ^ 2) P) (c : E) :
    Integrable (fun ω => ‖X ω - c‖ ^ 2) P :=
  delayAdaptive_integrable_sub_sq hXm stronglyMeasurable_const hX (integrable_const _)

/-- `(‖X ω‖ + σ)^2` is integrable when `X` is `L²` on a finite measure space. -/
theorem delayAdaptive_integrable_norm_add_sq {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E}
    (hXm : StronglyMeasurable X) (hX : Integrable (fun ω => ‖X ω‖ ^ 2) P) (σ : ℝ) :
    Integrable (fun ω => (‖X ω‖ + σ) ^ 2) P := by
  refine Integrable.mono' ((hX.const_mul 2).add (integrable_const (2 * σ ^ 2)))
    ((hXm.norm.add stronglyMeasurable_const).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖X ω‖ - σ)]

/-- Second moment bound `𝔼[(‖X‖ + σ)^2] ≤ 4 𝔼[‖X - θStar‖^2] + 6 σ^2` when `‖θStar‖ ≤ σ`. -/
theorem delayAdaptive_integral_norm_add_sq_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E} {θStar : E} (hXm : StronglyMeasurable X) (hX : Integrable (fun ω => ‖X ω‖ ^ 2) P)
    (hdist : Integrable (fun ω => ‖X ω - θStar‖ ^ 2) P) {σ : ℝ} (hstar : ‖θStar‖ ≤ σ) :
    ∫ ω, (‖X ω‖ + σ) ^ 2 ∂P ≤ 4 * ∫ ω, ‖X ω - θStar‖ ^ 2 ∂P + 6 * σ ^ 2 := by
  have hmσ := delayAdaptive_integrable_norm_add_sq hXm hX σ
  exact (integral_mono hmσ ((hdist.const_mul 4).add (integrable_const (6 * σ ^ 2))) fun ω => by
    simp only [Pi.add_apply]
    have h1 := norm_sq_le_two_sub_sq_add (θ := X ω) (θStar := θStar)
    have h2 : ‖θStar‖ ^ 2 ≤ σ ^ 2 := by nlinarith [norm_nonneg θStar]
    nlinarith [sq_nonneg (‖X ω‖ - σ)]).trans_eq
    (by rw [integral_add' (hdist.const_mul 4) (integrable_const (6 * σ ^ 2)), integral_const_mul,
      integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul])

/-- Mixing-envelope bound `𝔼[‖X - θStar‖ (‖X‖ + 1)] ≤ 2 𝔼[‖X - θStar‖^2] + σ^2`. -/
theorem delayAdaptive_integral_sub_mul_norm_add_one_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E} {θStar : E} (hXm : StronglyMeasurable X)
    (hdist : Integrable (fun ω => ‖X ω - θStar‖ ^ 2) P) {σ : ℝ} (hσ : 1 ≤ σ)
    (hstar : ‖θStar‖ ≤ σ) :
    ∫ ω, ‖X ω - θStar‖ * (‖X ω‖ + 1) ∂P ≤ 2 * ∫ ω, ‖X ω - θStar‖ ^ 2 ∂P + σ ^ 2 := by
  have hpt : ∀ ω, ‖X ω - θStar‖ * (‖X ω‖ + 1) ≤ 2 * ‖X ω - θStar‖ ^ 2 + σ ^ 2 := fun ω => by
    have h1 := norm_le_norm_sub_add (X ω) θStar
    have h2 := mul_le_mul_of_nonneg_left (show ‖X ω‖ + 1 ≤ ‖X ω - θStar‖ + 2 * σ by linarith)
      (norm_nonneg (X ω - θStar))
    nlinarith [sq_nonneg (‖X ω - θStar‖ - σ)]
  have hconst1 : StronglyMeasurable (fun _ : Ω => (1 : ℝ)) := stronglyMeasurable_const
  have hm := Integrable.mono' ((hdist.const_mul 2).add (integrable_const (σ ^ 2)))
    (((hXm.sub (stronglyMeasurable_const : StronglyMeasurable (fun _ : Ω => θStar))).norm.mul
      (hXm.norm.add hconst1)).aestronglyMeasurable)
    (Eventually.of_forall fun ω => by
      change ‖‖X ω - θStar‖ * (‖X ω‖ + 1)‖ ≤ 2 * ‖X ω - θStar‖ ^ 2 + σ ^ 2
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))]; exact hpt ω)
  exact (integral_mono hm ((hdist.const_mul 2).add (integrable_const (σ ^ 2))) hpt).trans_eq
    (by rw [integral_add' (hdist.const_mul 2) (integrable_const (σ ^ 2)), integral_const_mul,
      integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul])

end MeasurabilityBase

section Measurability

variable {E Ω O : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {mΩ : MeasurableSpace Ω} [MeasurableSpace O]


/-- Delay-adaptive iterates are strongly `ℱ t`-measurable when `o` is `ℱ`-adapted. -/
theorem stronglyMeasurable_delayAdaptiveSeq {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O}
    (ho : Adapted ℱ o) {g : E → O → E} {L σ : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) (α ε : ℝ) (θ₀ : E) (τ : ℕ → ℕ) :
    ∀ t : ℕ, StronglyMeasurable[ℱ t]
      (fun ω => delayAdaptiveSeq α ε g θ₀ τ (fun s => o s ω) t)
  | 0 => by simp only [delayAdaptiveSeq_zero]; exact stronglyMeasurable_const
  | t + 1 => by
      have h_le : ∀ s ≤ t, StronglyMeasurable[ℱ t]
          (fun ω => delayAdaptiveSeq α ε g θ₀ τ (fun k => o k ω) s) := fun s hs =>
        (stronglyMeasurable_delayAdaptiveSeq ho hg hg_meas α ε θ₀ τ s).mono (ℱ.mono hs)
      have hθt := h_le t le_rfl
      let s : Set Ω := {ω | ‖delayAdaptiveSeq α ε g θ₀ τ (fun k => o k ω) t -
        delayAdaptiveSeq α ε g θ₀ τ (fun k => o k ω) (t - τ t)‖ ≤ ε}
      have hset : MeasurableSet[ℱ t] s :=
        (hθt.sub (h_le _ (Nat.sub_le t (τ t)))).norm.measurable measurableSet_Iic
      have hop : StronglyMeasurable[ℱ t]
          (fun ω => g (delayAdaptiveSeq α ε g θ₀ τ (fun k => o k ω) (t - τ t))
            (o (t - τ t) ω)) :=
        (stronglyMeasurable_comp_op (t := t - τ t) ho hg hg_meas
          (stronglyMeasurable_delayAdaptiveSeq ho hg hg_meas α ε θ₀ τ (t - τ t))).mono
          (ℱ.mono (max_le (Nat.sub_le t (τ t)) (Nat.sub_le t (τ t))))
      have hupd : StronglyMeasurable[ℱ t]
          (fun ω => delayAdaptiveSeq α ε g θ₀ τ (fun k => o k ω) (t + 1)) := by
        have hsm_ind := ((hθt.add (hop.const_smul α)).indicator hset).add
          (hθt.indicator hset.compl)
        have heq : (fun ω => delayAdaptiveSeq α ε g θ₀ τ (fun k => o k ω) (t + 1)) =
            s.indicator (fun ω => delayAdaptiveSeq α ε g θ₀ τ (fun k => o k ω) t +
              α • g (delayAdaptiveSeq α ε g θ₀ τ (fun k => o k ω) (t - τ t)) (o (t - τ t) ω)) +
              sᶜ.indicator (fun ω => delayAdaptiveSeq α ε g θ₀ τ (fun k => o k ω) t) := by
          ext ω
          simp only [delayAdaptiveSeq_succ, Pi.add_apply]
          by_cases h : ω ∈ s
          · have h' : ‖delayAdaptiveSeq α ε g θ₀ τ (fun k => o k ω) t -
                delayAdaptiveSeq α ε g θ₀ τ (fun k => o k ω) (t - τ t)‖ ≤ ε := h
            simp only [Set.indicator_of_mem h, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h),
              add_zero, h', ↓reduceIte]
          · have h' : ¬ ‖delayAdaptiveSeq α ε g θ₀ τ (fun k => o k ω) t -
                delayAdaptiveSeq α ε g θ₀ τ (fun k => o k ω) (t - τ t)‖ ≤ ε := h
            simp only [Set.indicator_of_notMem h, Set.indicator_of_mem (Set.mem_compl h), zero_add,
              h', ↓reduceIte]
        exact heq ▸ hsm_ind
      exact hupd.mono (ℱ.mono (Nat.le_succ t))

/-- Squared norms of delay-adaptive iterates are `P`-integrable on finite measure spaces. -/
theorem integrable_delayAdaptiveSeq_norm_sq {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} (ho : Adapted ℱ o) {g : E → O → E} {L σ : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    (α ε : ℝ) (θ₀ : E) (τ : ℕ → ℕ) :
    ∀ t : ℕ, Integrable
      (fun ω => ‖delayAdaptiveSeq α ε g θ₀ τ (fun s => o s ω) t‖ ^ 2) P := by
  intro t; induction t using Nat.strong_induction_on with | ind t ih =>
    rcases t with _ | t
    · simp [delayAdaptiveSeq_zero]
    · have hθt := ih t (Nat.lt_succ_self t)
      have hm_t := (stronglyMeasurable_delayAdaptiveSeq ho hg hg_meas α ε θ₀ τ t).mono (ℱ.le t)
      have hm_n := (stronglyMeasurable_delayAdaptiveSeq ho hg hg_meas α ε θ₀ τ (t + 1)).mono
        (ℱ.le (t + 1))
      have hm_op := (stronglyMeasurable_comp_op (t := t - τ t) ho hg hg_meas
        (stronglyMeasurable_delayAdaptiveSeq ho hg hg_meas α ε θ₀ τ (t - τ t))).mono (ℱ.le _)
      have hop_sq := integrable_op_norm_sq (P := P) (t := t - τ t) ho hg hg_meas
        (stronglyMeasurable_delayAdaptiveSeq ho hg hg_meas α ε θ₀ τ (t - τ t))
        (ih (t - τ t) (Nat.lt_succ_of_le (Nat.sub_le t (τ t))))
      refine Integrable.mono' ((integrable_add_smul_norm_sq hm_t hm_op hθt hop_sq (α := α)).add
        hθt) (hm_n.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      simp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _), delayAdaptiveSeq_succ]; split_ifs
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)

/-- Squared distances to `θStar` are `P`-integrable on finite measure spaces. -/
theorem integrable_delayAdaptiveSeq_dist_sq {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} (ho : Adapted ℱ o) {g : E → O → E} {L σ : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    (α ε : ℝ) (θ₀ θStar : E) (τ : ℕ → ℕ) (t : ℕ) :
    Integrable (fun ω => ‖delayAdaptiveSeq α ε g θ₀ τ (fun s => o s ω) t - θStar‖ ^ 2) P :=
  delayAdaptive_integrable_sub_const_sq
    ((stronglyMeasurable_delayAdaptiveSeq ho hg hg_meas α ε θ₀ τ t).mono (ℱ.le t))
    (integrable_delayAdaptiveSeq_norm_sq ho hg hg_meas α ε θ₀ τ t) θStar

end Measurability

/-! ### 2. Drift bound (`lemma:lemmaSrikantOurs`) and update count (`th:lemmaAtleast`) -/

section DriftAndCount

variable {E O : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One-step iterate increment bound: `‖θ_{t+1} - θ_t‖ ≤ α L (‖θ_t‖ + ε + σ)`. -/
theorem delayAdaptive_step_norm_le {g : E → O → E} {L σ α ε : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hα : 0 ≤ α) (hε : 0 ≤ ε) (θ₀ : E) (τ : ℕ → ℕ)
    (o : ℕ → O) (t : ℕ) :
    ‖delayAdaptiveSeq α ε g θ₀ τ o (t + 1) - delayAdaptiveSeq α ε g θ₀ τ o t‖ ≤
      α * L * (‖delayAdaptiveSeq α ε g θ₀ τ o t‖ + ε + σ) := by
  rw [delayAdaptiveSeq_succ]; split_ifs with h
  · simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
    have htri := norm_le_norm_add_norm_sub'
      (delayAdaptiveSeq α ε g θ₀ τ o (t - τ t)) (delayAdaptiveSeq α ε g θ₀ τ o t)
    rw [norm_sub_rev] at htri
    have h1 : ‖delayAdaptiveSeq α ε g θ₀ τ o (t - τ t)‖ + σ ≤
        ‖delayAdaptiveSeq α ε g θ₀ τ o t‖ + ε + σ := by linarith
    exact (mul_le_mul_of_nonneg_left ((hg.2.2.2 (delayAdaptiveSeq α ε g θ₀ τ o (t - τ t))
      (o (t - τ t))).trans (mul_le_mul_of_nonneg_left h1 hg.1.le)) hα).trans_eq (by ring)
  · rw [sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg hα hg.1.le)
      (by linarith [norm_nonneg (delayAdaptiveSeq α ε g θ₀ τ o t), hg.2.1])

private lemma delayAdaptive_window_norm_le {g : E → O → E} {L σ α ε : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (θ₀ : E) (τ : ℕ → ℕ) (o : ℕ → O) (s k : ℕ) :
    ‖delayAdaptiveSeq α ε g θ₀ τ o (s + k)‖ ≤
      (1 + α * L) ^ k * ‖delayAdaptiveSeq α ε g θ₀ τ o s‖ +
        α * L * (ε + σ) * ∑ j ∈ Finset.range k, (1 + α * L) ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep := delayAdaptive_step_norm_le hg hα hε θ₀ τ o (s + k)
      have htri := norm_le_norm_add_norm_sub'
        (delayAdaptiveSeq α ε g θ₀ τ o (s + k + 1)) (delayAdaptiveSeq α ε g θ₀ τ o (s + k))
      have h1a : 0 ≤ 1 + α * L := by linarith [mul_nonneg hα hg.1.le]
      have hrec : ‖delayAdaptiveSeq α ε g θ₀ τ o (s + (k + 1))‖ ≤
          (1 + α * L) * ‖delayAdaptiveSeq α ε g θ₀ τ o (s + k)‖ + α * L * (ε + σ) := by
        rw [← Nat.add_assoc]
        linarith [htri, hstep]
      have hmul := mul_le_mul_of_nonneg_left ih h1a
      have hsum_eq : (1 + α * L) * ∑ j ∈ Finset.range k, (1 + α * L) ^ j + 1 =
          ∑ j ∈ Finset.range (k + 1), (1 + α * L) ^ j := by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => (pow_succ' (1 + α * L) j).symm
      rw [pow_succ' (1 + α * L) k]
      calc ‖delayAdaptiveSeq α ε g θ₀ τ o (s + (k + 1))‖
          ≤ (1 + α * L) * ((1 + α * L) ^ k * ‖delayAdaptiveSeq α ε g θ₀ τ o s‖ +
              α * L * (ε + σ) * ∑ j ∈ Finset.range k, (1 + α * L) ^ j) + α * L * (ε + σ) := by
            linarith [hrec, hmul]
        _ = (1 + α * L) * (1 + α * L) ^ k * ‖delayAdaptiveSeq α ε g θ₀ τ o s‖ +
              α * L * (ε + σ) * ((1 + α * L) * ∑ j ∈ Finset.range k, (1 + α * L) ^ j + 1) := by
            ring
        _ = (1 + α * L) * (1 + α * L) ^ k * ‖delayAdaptiveSeq α ε g θ₀ τ o s‖ +
              α * L * (ε + σ) * ∑ j ∈ Finset.range (k + 1), (1 + α * L) ^ j := by
            rw [hsum_eq]


/-- Norm-based drift bound (`lemma:lemmaSrikantOurs`, with repaired `α * τ * L ≤ 1 / 4`):
`‖θ_t - θ_{t - τ}‖ ≤ 4 α τ L (‖θ_t‖ + ε + σ)`. -/
theorem delayAdaptive_drift_norm_le_norm {g : E → O → E} {L σ α ε : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hα : 0 ≤ α) (hε : 0 ≤ ε) (τ : ℕ)
    (hstep : α * τ * L ≤ 1 / 4) (θ₀ : E) (τseq : ℕ → ℕ) (o : ℕ → O) (t : ℕ) :
    ‖delayAdaptiveSeq α ε g θ₀ τseq o t - delayAdaptiveSeq α ε g θ₀ τseq o (t - τ)‖ ≤
      4 * α * τ * L * (‖delayAdaptiveSeq α ε g θ₀ τseq o t‖ + ε + σ) := by
  let θ := delayAdaptiveSeq α ε g θ₀ τseq o; let s := t - τ; let d := t - s
  have hd_le : d ≤ τ := by omega
  have hexp_d : (1 + α * L) ^ d ≤ 2 := calc
    (1 + α * L) ^ d ≤ (1 + α * L) ^ τ :=
      pow_le_pow_right₀ (by linarith [mul_nonneg hα hg.1.le]) hd_le
    _ ≤ Real.exp (α * L * τ) := one_add_pow_le_exp (by linarith [mul_nonneg hα hg.1.le]) τ
    _ ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ (1 - (1 / 4 : ℝ))⁻¹ := exp_le_inv_one_sub (by norm_num)
    _ ≤ 2 := by norm_num
  have hdiff : θ t - θ s = ∑ j ∈ Finset.range d, (θ (s + j + 1) - θ (s + j)) := by
    rw [show t = s + d by omega]; generalize hd' : d = d'; clear hd' hexp_d hd_le
    induction d' with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ← ih, ← Nat.add_assoc]; abel
  have hsum_bd : ‖θ t - θ s‖ ≤
      (d : ℝ) * (α * L * (2 * ‖θ s‖ + 2 * α * L * τ * (ε + σ) + (ε + σ))) := by
    rw [hdiff]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj => ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
    have hj_lt : j < d := Finset.mem_range.mp hj
    have hwin := delayAdaptive_window_norm_le hg hα hε θ₀ τseq o s j
    have hj_pow : (1 + α * L) ^ j ≤ 2 :=
      (pow_le_pow_right₀ (by linarith [mul_nonneg hα hg.1.le]) hj_lt.le).trans hexp_d
    have hsum_pow : ∑ m ∈ Finset.range j, (1 + α * L) ^ m ≤ 2 * (τ : ℝ) := by
      have h1 := (Finset.sum_le_sum fun m hm => (pow_le_pow_right₀
        (by linarith [mul_nonneg hα hg.1.le]) ((Finset.mem_range.mp hm).le.trans hj_lt.le)).trans
        hexp_d).trans_eq (by simp : (∑ _m ∈ Finset.range j, (2 : ℝ)) = j * 2)
      have hjτ : (j : ℝ) ≤ τ := Nat.cast_le.mpr (hj_lt.le.trans hd_le); linarith
    have hnn : 0 ≤ α * L * (ε + σ) := mul_nonneg (mul_nonneg hα hg.1.le) (by linarith [hg.2.1])
    have hθj : ‖θ (s + j)‖ ≤ 2 * ‖θ s‖ + 2 * α * L * τ * (ε + σ) := by nlinarith [norm_nonneg (θ s)]
    exact (delayAdaptive_step_norm_le hg hα hε θ₀ τseq o (s + j)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hα hg.1.le))
  have hinner_nn : 0 ≤ α * L * (2 * ‖θ s‖ + 2 * α * L * τ * (ε + σ) + (ε + σ)) :=
    mul_nonneg (mul_nonneg hα hg.1.le) (by positivity [norm_nonneg (θ s), hg.1.le, hg.2.1])
  have h1 := hsum_bd.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd_le) hinner_nn)
  have h2 : 2 * α * L * (τ : ℝ) * (ε + σ) ≤ (ε + σ) := by nlinarith [hg.2.1]
  have h3 : ‖θ t - θ s‖ ≤ 2 * α * τ * L * ‖θ s‖ + 2 * α * τ * L * (ε + σ) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg τ) (mul_nonneg hα hg.1.le)]
  have htri : ‖θ s‖ ≤ ‖θ t‖ + ‖θ t - θ s‖ := by
    simpa only [norm_sub_rev] using norm_le_norm_add_norm_sub' (θ s) (θ t)
  nlinarith [mul_nonneg hα (mul_nonneg (Nat.cast_nonneg τ) hg.1.le), norm_nonneg (θ t - θ s)]

/-- Distance-to-root drift bound (`lemma:lemmaSrikantOurs`) when `‖θStar‖ ≤ σ`. -/
theorem delayAdaptive_drift_norm_le {g : E → O → E} {L σ α ε : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hα : 0 ≤ α) (hε : 0 ≤ ε) (τ : ℕ)
    (hstep : α * τ * L ≤ 1 / 4) (θ₀ θStar : E) (hstar : ‖θStar‖ ≤ σ)
    (τseq : ℕ → ℕ) (o : ℕ → O) (t : ℕ) :
    ‖delayAdaptiveSeq α ε g θ₀ τseq o t - delayAdaptiveSeq α ε g θ₀ τseq o (t - τ)‖ ≤
      4 * α * τ * L * (‖delayAdaptiveSeq α ε g θ₀ τseq o t - θStar‖ + 2 * (ε + σ)) := by
  have h1 := delayAdaptive_drift_norm_le_norm hg hα hε τ hstep θ₀ τseq o t
  have h2 := norm_le_norm_sub_add (delayAdaptiveSeq α ε g θ₀ τseq o t) θStar
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity [hg.1.le]))

/-- Squared drift bound (`eq:4delta`, `lemma:lemmaSrikantOurs`) when `‖θStar‖ ≤ σ`. -/
theorem delayAdaptive_drift_norm_sq_le {g : E → O → E} {L σ α ε : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hα : 0 ≤ α) (hε : 0 ≤ ε) (τ : ℕ)
    (hstep : α * τ * L ≤ 1 / 4) (θ₀ θStar : E) (hstar : ‖θStar‖ ≤ σ)
    (τseq : ℕ → ℕ) (o : ℕ → O) (t : ℕ) :
    ‖delayAdaptiveSeq α ε g θ₀ τseq o t - delayAdaptiveSeq α ε g θ₀ τseq o (t - τ)‖ ^ 2 ≤
      32 * α ^ 2 * τ ^ 2 * L ^ 2 *
        (‖delayAdaptiveSeq α ε g θ₀ τseq o t - θStar‖ ^ 2 + 4 * (ε + σ) ^ 2) := by
  have h1 := delayAdaptive_drift_norm_le hg hα hε τ hstep θ₀ θStar hstar τseq o t
  have hsq1 : ‖delayAdaptiveSeq α ε g θ₀ τseq o t - delayAdaptiveSeq α ε g θ₀ τseq o (t - τ)‖ ^ 2 ≤
      (4 * α * τ * L * (‖delayAdaptiveSeq α ε g θ₀ τseq o t - θStar‖ + 2 * (ε + σ))) ^ 2 := by
    nlinarith [norm_nonneg
      (delayAdaptiveSeq α ε g θ₀ τseq o t - delayAdaptiveSeq α ε g θ₀ τseq o (t - τ))]
  nlinarith [sq_nonneg (‖delayAdaptiveSeq α ε g θ₀ τseq o t - θStar‖ - 2 * (ε + σ)),
    sq_nonneg (α * (τ : ℝ) * L)]

/-- Lower bound on the number of adaptive updates (`th:lemmaAtleast`): for any causal delay
sequence `τ t ≤ t` and `T ≥ 1`, `T / (4 * avgDelay τ T + 4) ≤ updateCount ... T`. -/
theorem delayAdaptive_updateCount_ge (α ε : ℝ) (g : E → O → E) (θ₀ : E) (τ : ℕ → ℕ)
    (o : ℕ → O) (hτ : ∀ t, τ t ≤ t) (hε : 0 ≤ ε) {T : ℕ} (hT : 1 ≤ T) :
    (T : ℝ) / (4 * avgDelay τ T + 4) ≤ (updateCount α ε g θ₀ τ o T : ℝ) := by
  classical
  let θ := delayAdaptiveSeq α ε g θ₀ τ o
  let S : Finset ℕ := (Finset.range T).filter (fun t => ‖θ t - θ (t - τ t)‖ ≤ ε)
  change (T : ℝ) / (4 * avgDelay τ T + 4) ≤ (S.card : ℝ)
  have h0_mem : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hT, by simpa only [Nat.zero_sub, sub_self, norm_zero] using hε⟩
  have havg_nn := avgDelay_nonneg τ T; have hden_pos : 0 < 4 * avgDelay τ T + 4 := by linarith
  by_cases havg0 : avgDelay τ T = 0
  · have hsum0 : ∑ t ∈ Finset.Icc 1 T, (τ t : ℝ) = 0 := by
      have hd := havg0; rw [avgDelay_def, div_eq_zero_iff] at hd
      exact hd.resolve_right (Nat.cast_ne_zero.mpr (by omega))
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.cast_nonneg _] at hsum0
    have hS_eq : S = Finset.range T := by
      ext t; simp only [S, Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]; intro ht
      have hτt : τ t = 0 := by
        rcases Nat.eq_zero_or_pos t with rfl | htpos
        · exact Nat.le_zero.mp (hτ 0)
        · exact Nat.cast_eq_zero.mp (hsum0 t (Finset.mem_Icc.mpr ⟨htpos, ht.le⟩))
      simp [hτt, hε]
    rw [hS_eq, Finset.card_range, havg0]; norm_num
    exact div_le_self (Nat.cast_nonneg T) (by norm_num)
  · have havg_pos : 0 < avgDelay τ T := lt_of_le_of_ne havg_nn (Ne.symm havg0)
    let U : Finset ℕ := (Finset.Icc 1 T).filter (fun t => 2 * avgDelay τ T ≤ (τ t : ℝ))
    have hU_card : (U.card : ℝ) ≤ (T : ℝ) / 2 := by
      have h1 : (U.card : ℝ) * (2 * avgDelay τ T) ≤ ∑ t ∈ U, (τ t : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun t ht => (Finset.mem_filter.mp ht).2
      have h2 : ∑ t ∈ U, (τ t : ℝ) ≤ ∑ t ∈ Finset.Icc 1 T, (τ t : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => Nat.cast_nonneg _
      have h3 : ∑ t ∈ Finset.Icc 1 T, (τ t : ℝ) = (T : ℝ) * avgDelay τ T := by
        rw [avgDelay_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
      nlinarith
    let R : Finset ℕ := (Finset.range T).filter (fun t => t ∉ U)
    have hR_card : (T : ℝ) / 2 ≤ (R.card : ℝ) := by
      have hpart : ((Finset.range T).filter (fun t => t ∈ U)).card + R.card = T := by
        simpa [R, Finset.card_range] using
          (Finset.range T).card_filter_add_card_filter_not (fun t => t ∈ U)
      have hsub : (((Finset.range T).filter (fun t => t ∈ U)).card : ℝ) ≤ (U.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card fun _ ht => (Finset.mem_filter.mp ht).2)
      have hpartR : (T : ℝ) =
          (((Finset.range T).filter (fun t => t ∈ U)).card : ℝ) + (R.card : ℝ) := by
        exact_mod_cast hpart.symm
      linarith
    let lastUpd : ℕ → ℕ := fun t => (S.filter (· ≤ t)).max' ⟨0, Finset.mem_filter.mpr
      ⟨h0_mem, Nat.zero_le t⟩⟩
    have hlast_mem : ∀ t, lastUpd t ∈ S ∧ lastUpd t ≤ t := fun t =>
      Finset.mem_filter.mp (Finset.max'_mem _ _)
    have hlast_max : ∀ t s, s ∈ S → s ≤ t → s ≤ lastUpd t := fun t s hs hst =>
      Finset.le_max' _ s (Finset.mem_filter.mpr ⟨hs, hst⟩)
    have hconst : ∀ t ∈ Finset.range T, ∀ j, lastUpd t + 1 ≤ j → j ≤ t →
        θ j = θ (lastUpd t + 1) := by
      intro t ht j hj1 hj2; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj1; clear hj1
      induction m with
      | zero => rfl
      | succ m ihm =>
          have hjm : lastUpd t + 1 + m < t := by omega
          have hng : ¬ ‖θ (lastUpd t + 1 + m) -
              θ (lastUpd t + 1 + m - τ (lastUpd t + 1 + m))‖ ≤ ε := fun hg => by
            have := hlast_max t (lastUpd t + 1 + m) (Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (hjm.trans (Finset.mem_range.mp ht)), hg⟩) hjm.le; omega
          have heq : θ (lastUpd t + 1 + m + 1) = θ (lastUpd t + 1 + m) := by
            simp only [θ, delayAdaptiveSeq_succ, hng, ↓reduceIte]
          rw [← Nat.add_assoc, heq]; exact ihm (by omega)
    let N : ℕ := Nat.floor (2 * avgDelay τ T)
    have hinj : R.card ≤ (S ×ˢ Finset.range (N + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun t => (lastUpd t, t - lastUpd t))
        (fun t ht => ?_) (fun t₁ _ t₂ _ heq => ?_)
      · rcases Finset.mem_filter.mp ht with ⟨ht_range, ht_notU⟩
        have hlt := (hlast_mem t).2
        refine Finset.mem_product.mpr ⟨(hlast_mem t).1, Finset.mem_range.mpr ?_⟩
        by_cases heq : t = lastUpd t
        · dsimp; rw [← heq, Nat.sub_self]; exact Nat.succ_pos N
        · have ht_pos : 1 ≤ t := by
            by_contra h0; have : t = 0 := by omega
            subst this; exact heq (Nat.le_zero.mp hlt).symm
          have hτ_lt : (τ t : ℝ) < 2 * avgDelay τ T := by
            by_contra hge; push Not at hge
            exact ht_notU (Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨ht_pos, (Finset.mem_range.mp ht_range).le⟩, hge⟩)
          have hgap : t - lastUpd t ≤ τ t := by
            by_contra hgt; push Not at hgt
            have heq_θ : θ t = θ (t - τ t) := (hconst t ht_range t (by omega) le_rfl).trans
              (hconst t ht_range (t - τ t) (by omega) (Nat.sub_le t (τ t))).symm
            exact (fun hm => heq (le_antisymm (hlast_max t t hm le_rfl) hlt))
              (Finset.mem_filter.mpr ⟨ht_range, by rw [heq_θ, sub_self, norm_zero]; exact hε⟩)
          have hcast : ((t - lastUpd t : ℕ) : ℝ) < (N : ℝ) + 1 :=
            ((Nat.cast_le.mpr hgap).trans_lt hτ_lt).trans (Nat.lt_floor_add_one (2 * avgDelay τ T))
          exact_mod_cast hcast
      · have h1 := (hlast_mem t₁).2; have h2 := (hlast_mem t₂).2
        have hf := congrArg Prod.fst heq; have hs := congrArg Prod.snd heq; dsimp at hf hs; omega
    rw [Finset.card_product, Finset.card_range] at hinj
    have hN : (N + 1 : ℝ) ≤ 2 * avgDelay τ T + 1 := by
      linarith [Nat.floor_le (by linarith : 0 ≤ 2 * avgDelay τ T)]
    have hR_bound : (R.card : ℝ) ≤ (S.card : ℝ) * (2 * avgDelay τ T + 1) :=
      ((Nat.cast_le (α := ℝ).mpr hinj).trans_eq (by push_cast; ring)).trans
        (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _))
    rw [div_le_iff₀ hden_pos]; nlinarith

end DriftAndCount

end Papers.arxiv_2402_11800
