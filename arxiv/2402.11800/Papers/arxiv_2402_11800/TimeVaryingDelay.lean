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

/-!
# Stochastic Approximation with Time-Varying Delays: Drift and Cross-Term Bounds

Core recursion, decomposition, measurability, $L^2$ integrability, drift bounds (`th:thm2_l1`),
and expectation bounds for `tvJ1`, `tvJ2`, and `-tvJ3` (`th:thm2_l2`) for stochastic
approximation with arbitrary bounded time-varying delays under Markovian sampling
(`arXiv:2402.11800v1`, Section 4 and Appendix B.2).

## Main declarations

* `timeVaryingDelaySeq`, `tvDelayError`, `tvJ1`, `tvJ2`, `tvJ3`, `tv_dist_sq_succ`, `tvWindowSup`.
* `stronglyMeasurable_timeVaryingDelaySeq`, `integrable_timeVaryingDelaySeq_norm_sq`,
  `integrable_timeVaryingDelaySeq_dist_sq`, `integrable_tvDelayError_norm_sq`,
  `integrable_tvJ1`, `integrable_tvJ2`, `integrable_tvJ3`.
* `tv_drift_window_norm_sq_le`, `tv_drift_mix_norm_sq_le`, `tv_drift_delay_norm_sq_le`.
* `expect_tvJ2_le`, `expect_tvJ1_le`, `expect_neg_tvJ3_le`.

## Source correspondence

* `main.tex` (`arXiv:2402.11800v1`):
  * `\label{eq:delayedSA}`, `\label{eqdelaymain}`: `timeVaryingDelaySeq`.
  * `\label{eq:analTauMax}`, `\label{eq:3TsVanilla}`: `tvDelayError`, `tvJ1`, `tvJ2`, `tvJ3`,
    `tv_dist_sq_succ`.
  * `\label{th:thm2_l1}`: `tv_drift_mix_norm_sq_le`, `tv_drift_delay_norm_sq_le`.
  * `\label{th:thm2_l2}`: `expect_tvJ1_le`, `expect_tvJ2_le`, `expect_neg_tvJ3_le`.

## Formalization Notes

None for the theorem statements; Appendix B.2 contains minor arithmetic slips in intermediate
bounds for Lemma 2 (`28`/`34` in `J_{t,1}` and `28` in `-J_{t,3}`), whereas Section 4 states
those bounds with `O(·)` constants. We prove explicit valid constants (`28`/`40` for `tvJ1` and
`40` for `-tvJ3`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.Probability
open scoped BigOperators NNReal ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2402_11800

/-! ### 1. Delayed SA recursion, error decomposition, and windowed supremum -/

section Sequence

/-- Stochastic approximation iterate sequence with time-varying delays `τ` (`eq:delayedSA`,
`eqdelaymain`): `θ_{t+1} = θ_t + α • g(θ_{t - τ t}, o_{t - τ t})`. -/
def timeVaryingDelaySeq {E O : Type*} [Add E] [SMul ℝ E] (α : ℝ) (g : E → O → E)
    (θ₀ : E) (τ : ℕ → ℕ) (o : ℕ → O) : ℕ → E
  | 0 => θ₀
  | t + 1 =>
      timeVaryingDelaySeq α g θ₀ τ o t +
        α • g (timeVaryingDelaySeq α g θ₀ τ o (t - τ t)) (o (t - τ t))

/-- Initial value of `timeVaryingDelaySeq`. -/
@[simp] theorem timeVaryingDelaySeq_zero {E O : Type*} [Add E] [SMul ℝ E] (α : ℝ)
    (g : E → O → E) (θ₀ : E) (τ : ℕ → ℕ) (o : ℕ → O) :
    timeVaryingDelaySeq α g θ₀ τ o 0 = θ₀ := by
  simp [timeVaryingDelaySeq]

/-- One-step recurrence of `timeVaryingDelaySeq`. -/
@[simp] theorem timeVaryingDelaySeq_succ {E O : Type*} [Add E] [SMul ℝ E] (α : ℝ)
    (g : E → O → E) (θ₀ : E) (τ : ℕ → ℕ) (o : ℕ → O) (t : ℕ) :
    timeVaryingDelaySeq α g θ₀ τ o (t + 1) =
      timeVaryingDelaySeq α g θ₀ τ o t +
        α • g (timeVaryingDelaySeq α g θ₀ τ o (t - τ t)) (o (t - τ t)) := by
  simp [timeVaryingDelaySeq]

/-- Delay error `e_t = g(θ_t, o_t) - g(θ_{t - τ_t}, o_{t - τ_t})` (`eq:newExpressxkp`). -/
def tvDelayError {E O : Type*} [Add E] [Sub E] [SMul ℝ E] (α : ℝ) (g : E → O → E)
    (θ₀ : E) (τ : ℕ → ℕ) (o : ℕ → O) (t : ℕ) : E :=
  let θ := timeVaryingDelaySeq α g θ₀ τ o
  g (θ t) (o t) - g (θ (t - τ t)) (o (t - τ t))

/-- Definitional equation for `tvDelayError`. -/
theorem tvDelayError_def {E O : Type*} [Add E] [Sub E] [SMul ℝ E] (α : ℝ) (g : E → O → E)
    (θ₀ : E) (τ : ℕ → ℕ) (o : ℕ → O) (t : ℕ) :
    tvDelayError α g θ₀ τ o t =
      g (timeVaryingDelaySeq α g θ₀ τ o t) (o t) -
        g (timeVaryingDelaySeq α g θ₀ τ o (t - τ t)) (o (t - τ t)) := rfl

/-- First decomposition term `J_{t,1} = ‖θ_t - θStar + α g(θ_t, o_t)‖²` (`eq:3TsVanilla`). -/
noncomputable def tvJ1 {E O : Type*} [NormedAddCommGroup E] [SMul ℝ E] (α : ℝ)
    (g : E → O → E) (θ₀ θStar : E) (τ : ℕ → ℕ) (o : ℕ → O) (t : ℕ) : ℝ :=
  ‖timeVaryingDelaySeq α g θ₀ τ o t - θStar +
    α • g (timeVaryingDelaySeq α g θ₀ τ o t) (o t)‖ ^ 2

/-- Definitional equation for `tvJ1`. -/
theorem tvJ1_def {E O : Type*} [NormedAddCommGroup E] [SMul ℝ E] (α : ℝ) (g : E → O → E)
    (θ₀ θStar : E) (τ : ℕ → ℕ) (o : ℕ → O) (t : ℕ) :
    tvJ1 α g θ₀ θStar τ o t =
      ‖timeVaryingDelaySeq α g θ₀ τ o t - θStar +
        α • g (timeVaryingDelaySeq α g θ₀ τ o t) (o t)‖ ^ 2 := rfl

/-- Second decomposition term `J_{t,2} = ‖e_t‖²` (`eq:3TsVanilla`). -/
noncomputable def tvJ2 {E O : Type*} [NormedAddCommGroup E] [SMul ℝ E] (α : ℝ)
    (g : E → O → E) (θ₀ : E) (τ : ℕ → ℕ) (o : ℕ → O) (t : ℕ) : ℝ :=
  ‖tvDelayError α g θ₀ τ o t‖ ^ 2

/-- Definitional equation for `tvJ2`. -/
theorem tvJ2_def {E O : Type*} [NormedAddCommGroup E] [SMul ℝ E] (α : ℝ) (g : E → O → E)
    (θ₀ : E) (τ : ℕ → ℕ) (o : ℕ → O) (t : ℕ) :
    tvJ2 α g θ₀ τ o t = ‖tvDelayError α g θ₀ τ o t‖ ^ 2 := rfl

/-- Third decomposition term `J_{t,3} = ⟪e_t, θ_t - θStar + α g(θ_t, o_t)⟫` (`eq:3TsVanilla`). -/
noncomputable def tvJ3 {E O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : ℝ) (g : E → O → E) (θ₀ θStar : E) (τ : ℕ → ℕ) (o : ℕ → O) (t : ℕ) : ℝ :=
  ⟪tvDelayError α g θ₀ τ o t,
    timeVaryingDelaySeq α g θ₀ τ o t - θStar +
      α • g (timeVaryingDelaySeq α g θ₀ τ o t) (o t)⟫_ℝ

/-- Definitional equation for `tvJ3`. -/
theorem tvJ3_def {E O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : ℝ) (g : E → O → E) (θ₀ θStar : E) (τ : ℕ → ℕ) (o : ℕ → O) (t : ℕ) :
    tvJ3 α g θ₀ θStar τ o t =
      ⟪tvDelayError α g θ₀ τ o t,
        timeVaryingDelaySeq α g θ₀ τ o t - θStar +
          α • g (timeVaryingDelaySeq α g θ₀ τ o t) (o t)⟫_ℝ := rfl

/-- Exact squared-error decomposition `‖θ_{t+1} - θStar‖² = J_{t,1} + α² J_{t,2} - 2 α J_{t,3}`
(`eq:analTauMax`). -/
theorem tv_dist_sq_succ {E O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : ℝ) (g : E → O → E) (θ₀ θStar : E) (τ : ℕ → ℕ) (o : ℕ → O) (t : ℕ) :
    ‖timeVaryingDelaySeq α g θ₀ τ o (t + 1) - θStar‖ ^ 2 =
      tvJ1 α g θ₀ θStar τ o t + α ^ 2 * tvJ2 α g θ₀ τ o t -
        2 * α * tvJ3 α g θ₀ θStar τ o t := by
  let θ := timeVaryingDelaySeq α g θ₀ τ o
  let u := θ t - θStar + α • g (θ t) (o t)
  let e := tvDelayError α g θ₀ τ o t
  have hsplit : θ (t + 1) - θStar = u - α • e := by
    simp only [θ, u, e, timeVaryingDelaySeq_succ, tvDelayError_def, smul_sub]; abel
  rw [show timeVaryingDelaySeq α g θ₀ τ o (t + 1) = θ (t + 1) from rfl, hsplit,
    norm_sub_sq_real, tvJ1_def, tvJ2_def, tvJ3_def]
  have hnorm : ‖α • e‖ ^ 2 = α ^ 2 * ‖e‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hinn : ⟪u, α • e⟫_ℝ = α * ⟪e, u⟫_ℝ := by
    rw [real_inner_comm, inner_smul_left]; simp
  rw [hnorm, hinn]
  change ‖u‖ ^ 2 - 2 * (α * ⟪e, u⟫_ℝ) + α ^ 2 * ‖e‖ ^ 2 =
    ‖u‖ ^ 2 + α ^ 2 * ‖e‖ ^ 2 - 2 * α * ⟪e, u⟫_ℝ
  ring

/-- Windowed maximum expected squared error `r_{t,2} = max_{t - (2 τMax + τMix) ≤ l ≤ t} 𝔼[r_l²]`
(Section 4.2). -/
noncomputable def tvWindowSup {E Ω O : Type*} [NormedAddCommGroup E] [SMul ℝ E]
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) (α : ℝ) (g : E → O → E) (θ₀ θStar : E)
    (τ : ℕ → ℕ) (o : ℕ → Ω → O) (τMax τMix t : ℕ) : ℝ :=
  let τ' := 2 * τMax + τMix
  (Finset.Icc (t - τ') t).sup' ⟨t, Finset.mem_Icc.mpr ⟨Nat.sub_le t τ', le_rfl⟩⟩ fun l =>
    ∫ ω, ‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) l - θStar‖ ^ 2 ∂P

/-- Definitional equation for `tvWindowSup`. -/
theorem tvWindowSup_def {E Ω O : Type*} [NormedAddCommGroup E] [SMul ℝ E]
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) (α : ℝ) (g : E → O → E) (θ₀ θStar : E)
    (τ : ℕ → ℕ) (o : ℕ → Ω → O) (τMax τMix t : ℕ) :
    tvWindowSup P α g θ₀ θStar τ o τMax τMix t =
      (Finset.Icc (t - (2 * τMax + τMix)) t).sup'
        ⟨t, Finset.mem_Icc.mpr ⟨Nat.sub_le t (2 * τMax + τMix), le_rfl⟩⟩ fun l =>
        ∫ ω, ‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) l - θStar‖ ^ 2 ∂P := rfl

/-- Any index in `[t - (2 τMax + τMix), t]` has expected squared error bounded by
`tvWindowSup`. -/
theorem tvWindowSup_le {E Ω O : Type*} [NormedAddCommGroup E] [SMul ℝ E]
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) (α : ℝ) (g : E → O → E) (θ₀ θStar : E)
    (τ : ℕ → ℕ) (o : ℕ → Ω → O) (τMax τMix t l : ℕ)
    (hl : l ∈ Finset.Icc (t - (2 * τMax + τMix)) t) :
    ∫ ω, ‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) l - θStar‖ ^ 2 ∂P ≤
      tvWindowSup P α g θ₀ θStar τ o τMax τMix t :=
  Finset.le_sup' (f := fun j =>
    ∫ ω, ‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) j - θStar‖ ^ 2 ∂P) hl

/-- `tvWindowSup` is nonnegative. -/
theorem tvWindowSup_nonneg {E Ω O : Type*} [NormedAddCommGroup E] [SMul ℝ E]
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) (α : ℝ) (g : E → O → E) (θ₀ θStar : E)
    (τ : ℕ → ℕ) (o : ℕ → Ω → O) (τMax τMix t : ℕ) :
    0 ≤ tvWindowSup P α g θ₀ θStar τ o τMax τMix t :=
  le_trans (integral_nonneg fun _ => sq_nonneg _)
    (tvWindowSup_le P α g θ₀ θStar τ o τMax τMix t t
      (Finset.mem_Icc.mpr ⟨Nat.sub_le t (2 * τMax + τMix), le_rfl⟩))

end Sequence

/-! ### 2. Adaptedness and $L^2$ integrability -/

section Measurability

variable {E Ω O : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {mΩ : MeasurableSpace Ω} [MeasurableSpace O]

private lemma integral_mono_add {P : Measure Ω} {f g h : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (hh : Integrable h P)
    (hle : ∀ ω, f ω ≤ g ω + h ω) :
    ∫ ω, f ω ∂P ≤ ∫ ω, g ω ∂P + ∫ ω, h ω ∂P :=
  (integral_mono hf (hg.add hh) hle).trans_eq (integral_add' hg hh)

private lemma int_sub_norm_sq {P : Measure Ω} {A B : Ω → E}
    (hAm : StronglyMeasurable A) (hBm : StronglyMeasurable B)
    (hA : Integrable (fun ω => ‖A ω‖ ^ 2) P) (hB : Integrable (fun ω => ‖B ω‖ ^ 2) P) :
    Integrable (fun ω => ‖A ω - B ω‖ ^ 2) P :=
  (integrable_add_smul_norm_sq (α := (-1 : ℝ)) hAm hBm hA hB).congr
    (Eventually.of_forall fun _ => by simp [sub_eq_add_neg])

private lemma int_inner_of_sq {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    {P : Measure Ω} {A B : Ω → E'} (hAm : StronglyMeasurable A) (hBm : StronglyMeasurable B)
    (hA : Integrable (fun ω => ‖A ω‖ ^ 2) P) (hB : Integrable (fun ω => ‖B ω‖ ^ 2) P) :
    Integrable (fun ω => ⟪A ω, B ω⟫_ℝ) P := by
  refine Integrable.mono' ((hA.add hB).div_const 2)
    (StronglyMeasurable.inner hAm hBm).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  nlinarith [abs_real_inner_le_norm (A ω) (B ω), sq_nonneg (‖A ω‖ - ‖B ω‖)]

/-- `timeVaryingDelaySeq ... t` is strongly `ℱ t`-measurable for every `t : ℕ`. -/
theorem stronglyMeasurable_timeVaryingDelaySeq {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O}
    (ho : Adapted ℱ o) (α : ℝ) {g : E → O → E} {L σ : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) (θ₀ : E) (τ : ℕ → ℕ) (t : ℕ) :
    StronglyMeasurable[ℱ t] (fun ω => timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) t) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => simp only [timeVaryingDelaySeq_zero]; exact stronglyMeasurable_const
    | succ t =>
      simp only [timeVaryingDelaySeq_succ]
      have hcur := (ih t (Nat.lt_succ_self t)).mono (ℱ.mono (Nat.le_succ t))
      have hdel : t - τ t ≤ t := Nat.sub_le t (τ t)
      have hcomp := stronglyMeasurable_comp_op (t := t - τ t) ho hg hg_meas
        (ih (t - τ t) (Nat.lt_succ_of_le hdel))
      rw [max_self] at hcomp
      exact hcur.add ((hcomp.mono (ℱ.mono (Nat.le_succ_of_le hdel))).const_smul α)

private lemma sm_op_seq {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} (ho : Adapted ℱ o) (α : ℝ)
    {g : E → O → E} {L σ : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) (θ₀ : E) (τ : ℕ → ℕ) (j idx : ℕ) :
    StronglyMeasurable
      (fun ω => g (timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) j) (o idx ω)) :=
  (stronglyMeasurable_comp_op (t := idx) ho hg hg_meas
    (stronglyMeasurable_timeVaryingDelaySeq ho α hg hg_meas θ₀ τ j)).mono (ℱ.le _)

/-- `‖θ_t‖²` is Bochner integrable for all `t : ℕ` on a finite measure space. -/
theorem integrable_timeVaryingDelaySeq_norm_sq {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} (ho : Adapted ℱ o) (α : ℝ) {g : E → O → E}
    {L σ : ℝ} (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    (θ₀ : E) (τ : ℕ → ℕ) (t : ℕ) :
    Integrable (fun ω => ‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) t‖ ^ 2) P := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => simp only [timeVaryingDelaySeq_zero]; exact integrable_const _
    | succ t =>
      simp only [timeVaryingDelaySeq_succ]
      exact integrable_add_smul_norm_sq
        ((stronglyMeasurable_timeVaryingDelaySeq ho α hg hg_meas θ₀ τ t).mono (ℱ.le t))
        (sm_op_seq ho α hg hg_meas θ₀ τ (t - τ t) (t - τ t))
        (ih t (Nat.lt_succ_self t))
        (integrable_op_norm_sq (t := t - τ t) ho hg hg_meas
          (stronglyMeasurable_timeVaryingDelaySeq ho α hg hg_meas θ₀ τ (t - τ t))
          (ih (t - τ t) (Nat.lt_succ_of_le (Nat.sub_le t (τ t)))))

/-- `‖θ_t - θStar‖²` is Bochner integrable for all `t : ℕ`. -/
theorem integrable_timeVaryingDelaySeq_dist_sq {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} (ho : Adapted ℱ o) (α : ℝ) {g : E → O → E}
    {L σ : ℝ} (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    (θ₀ θStar : E) (τ : ℕ → ℕ) (t : ℕ) :
    Integrable (fun ω =>
      ‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) t - θStar‖ ^ 2) P :=
  int_sub_norm_sq
    ((stronglyMeasurable_timeVaryingDelaySeq ho α hg hg_meas θ₀ τ t).mono (ℱ.le t))
    stronglyMeasurable_const
    (integrable_timeVaryingDelaySeq_norm_sq (P := P) ho α hg hg_meas θ₀ τ t) (integrable_const _)

/-- `‖tvDelayError ... t‖²` is Bochner integrable for all `t : ℕ`. -/
theorem integrable_tvDelayError_norm_sq {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} (ho : Adapted ℱ o) (α : ℝ) {g : E → O → E}
    {L σ : ℝ} (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    (θ₀ : E) (τ : ℕ → ℕ) (t : ℕ) :
    Integrable (fun ω => ‖tvDelayError α g θ₀ τ (fun k => o k ω) t‖ ^ 2) P := by
  simp only [tvDelayError_def]
  exact int_sub_norm_sq (sm_op_seq ho α hg hg_meas θ₀ τ t t)
    (sm_op_seq ho α hg hg_meas θ₀ τ (t - τ t) (t - τ t))
    (integrable_op_norm_sq (t := t) ho hg hg_meas
      (stronglyMeasurable_timeVaryingDelaySeq ho α hg hg_meas θ₀ τ t)
      (integrable_timeVaryingDelaySeq_norm_sq (P := P) ho α hg hg_meas θ₀ τ t))
    (integrable_op_norm_sq (t := t - τ t) ho hg hg_meas
      (stronglyMeasurable_timeVaryingDelaySeq ho α hg hg_meas θ₀ τ (t - τ t))
      (integrable_timeVaryingDelaySeq_norm_sq (P := P) ho α hg hg_meas θ₀ τ (t - τ t)))

/-- `tvJ1` is Bochner integrable for all `t : ℕ`. -/
theorem integrable_tvJ1 {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {o : ℕ → Ω → O} (ho : Adapted ℱ o) (α : ℝ) {g : E → O → E} {L σ : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    (θ₀ θStar : E) (τ : ℕ → ℕ) (t : ℕ) :
    Integrable (fun ω => tvJ1 α g θ₀ θStar τ (fun k => o k ω) t) P := by
  have ht_sm := stronglyMeasurable_timeVaryingDelaySeq ho α hg hg_meas θ₀ τ t
  simpa only [tvJ1_def, Pi.sub_apply] using integrable_add_smul_norm_sq
    ((ht_sm.mono (ℱ.le _)).sub stronglyMeasurable_const) (sm_op_seq ho α hg hg_meas θ₀ τ t t)
    (integrable_timeVaryingDelaySeq_dist_sq (P := P) ho α hg hg_meas θ₀ θStar τ t)
    (integrable_op_norm_sq (t := t) ho hg hg_meas ht_sm
      (integrable_timeVaryingDelaySeq_norm_sq (P := P) ho α hg hg_meas θ₀ τ t))

/-- `tvJ2` is Bochner integrable for all `t : ℕ`. -/
theorem integrable_tvJ2 {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {o : ℕ → Ω → O} (ho : Adapted ℱ o) (α : ℝ) {g : E → O → E} {L σ : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    (θ₀ : E) (τ : ℕ → ℕ) (t : ℕ) :
    Integrable (fun ω => tvJ2 α g θ₀ τ (fun k => o k ω) t) P := by
  simpa only [tvJ2_def] using integrable_tvDelayError_norm_sq (P := P) ho α hg hg_meas θ₀ τ t

end Measurability

section MeasurabilityJ3

variable {E Ω O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {mΩ : MeasurableSpace Ω} [MeasurableSpace O]

/-- `tvJ3` is Bochner integrable for all `t : ℕ`. -/
theorem integrable_tvJ3 {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {o : ℕ → Ω → O} (ho : Adapted ℱ o) (α : ℝ) {g : E → O → E} {L σ : ℝ}
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    (θ₀ θStar : E) (τ : ℕ → ℕ) (t : ℕ) :
    Integrable (fun ω => tvJ3 α g θ₀ θStar τ (fun k => o k ω) t) P := by
  have he_sm : StronglyMeasurable (fun ω => tvDelayError α g θ₀ τ (fun k => o k ω) t) := by
    simp only [tvDelayError_def]
    exact (sm_op_seq ho α hg hg_meas θ₀ τ t t).sub
      (sm_op_seq ho α hg hg_meas θ₀ τ (t - τ t) (t - τ t))
  have hu_sm : StronglyMeasurable (fun ω =>
      timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) t - θStar +
        α • g (timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) t) (o t ω)) :=
    (((stronglyMeasurable_timeVaryingDelaySeq ho α hg hg_meas θ₀ τ t).mono (ℱ.le t)).sub
      stronglyMeasurable_const).add ((sm_op_seq ho α hg hg_meas θ₀ τ t t).const_smul α)
  simpa only [tvJ3_def] using int_inner_of_sq he_sm hu_sm
    (integrable_tvDelayError_norm_sq (P := P) ho α hg hg_meas θ₀ τ t)
    (by simpa only [tvJ1_def] using integrable_tvJ1 (P := P) ho α hg hg_meas θ₀ θStar τ t)

end MeasurabilityJ3

/-! ### 3. Drift bounds (Lemma 1) -/

section Drift

variable {E Ω O : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {mΩ : MeasurableSpace Ω} [MeasurableSpace O]

private lemma sum_Ico_sub_eq {G : Type*} [AddCommGroup G] (f : ℕ → G) {s u : ℕ} (hsu : s ≤ u) :
    ∑ l ∈ Finset.Ico s u, (f (l + 1) - f l) = f u - f s := by
  induction u, hsu using Nat.le_induction with
  | base => simp
  | succ u hsu ih => rw [Finset.sum_Ico_succ_top hsu, ih]; abel

/-- General windowed drift bound (`th:thm2_l1`): for `s ≤ u ≤ t` with `u - s ≤ k` and
`t ≤ s + τMax + τMix`, `𝔼[‖θ_u - θ_s‖²] ≤ 2 α² k² L² (2 r_{t,2} + 3 σ²)`. -/
theorem tv_drift_window_norm_sq_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} (ho : Adapted ℱ o) (α : ℝ) {g : E → O → E}
    {L σ : ℝ} (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {θ₀ θStar : E} (hstar : ‖θStar‖ ≤ σ) {τ : ℕ → ℕ} {τMax : ℕ}
    (hτ : IsBoundedDelay τ τMax) (τMix s u t k : ℕ) (hsu : s ≤ u) (hut : u ≤ t)
    (hgap : u - s ≤ k) (hlow : t ≤ s + τMax + τMix) :
    ∫ ω, ‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) u -
      timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) s‖ ^ 2 ∂P ≤
      2 * α ^ 2 * (k : ℝ) ^ 2 * L ^ 2 *
        (2 * tvWindowSup P α g θ₀ θStar τ o τMax τMix t + 3 * σ ^ 2) := by
  let θ : ℕ → Ω → E := fun j ω => timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) j
  let r2 := tvWindowSup P α g θ₀ θStar τ o τMax τMix t
  have hr2_nonneg : 0 ≤ r2 := tvWindowSup_nonneg P α g θ₀ θStar τ o τMax τMix t
  have hpt : ∀ ω : Ω, ‖θ u ω - θ s ω‖ ^ 2 ≤
      ((Finset.Ico s u).card : ℝ) * ∑ l ∈ Finset.Ico s u,
        α ^ 2 * (4 * L ^ 2 * ‖θ (l - τ l) ω - θStar‖ ^ 2 + 6 * L ^ 2 * σ ^ 2) := fun ω => by
    have htele : θ u ω - θ s ω = ∑ l ∈ Finset.Ico s u, (θ (l + 1) ω - θ l ω) :=
      (sum_Ico_sub_eq (fun l => θ l ω) hsu).symm
    refine (htele ▸ norm_sum_sq_le _ _).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun l _ => ?_) (Nat.cast_nonneg _))
    have hstep : θ (l + 1) ω - θ l ω = α • g (θ (l - τ l) ω) (o (l - τ l) ω) := by
      simp only [θ, timeVaryingDelaySeq_succ, add_sub_cancel_left]
    rw [hstep, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left
      (norm_op_sq_le_sub hg hstar (θ (l - τ l) ω) (o (l - τ l) ω)) (sq_nonneg α)
  have hint_L : Integrable (fun ω => ‖θ u ω - θ s ω‖ ^ 2) P := int_sub_norm_sq
    ((stronglyMeasurable_timeVaryingDelaySeq ho α hg hg_meas θ₀ τ u).mono (ℱ.le u))
    ((stronglyMeasurable_timeVaryingDelaySeq ho α hg hg_meas θ₀ τ s).mono (ℱ.le s))
    (integrable_timeVaryingDelaySeq_norm_sq (P := P) ho α hg hg_meas θ₀ τ u)
    (integrable_timeVaryingDelaySeq_norm_sq (P := P) ho α hg hg_meas θ₀ τ s)
  have hint_term : ∀ l : ℕ, Integrable (fun ω =>
      α ^ 2 * (4 * L ^ 2 * ‖θ (l - τ l) ω - θStar‖ ^ 2 + 6 * L ^ 2 * σ ^ 2)) P := fun l =>
    ((integrable_timeVaryingDelaySeq_dist_sq (P := P) ho α hg hg_meas θ₀ θStar τ
      (l - τ l)).const_mul (4 * L ^ 2) |>.add (integrable_const _)).const_mul (α ^ 2)
  have hint_mono := integral_mono hint_L
    ((integrable_finsetSum (Finset.Ico s u) fun l _ => hint_term l).const_mul
      ((Finset.Ico s u).card : ℝ)) hpt
  rw [integral_const_mul, integral_finsetSum (Finset.Ico s u) fun l _ => hint_term l] at hint_mono
  have hterm_le : ∀ l ∈ Finset.Ico s u,
      ∫ ω, α ^ 2 * (4 * L ^ 2 * ‖θ (l - τ l) ω - θStar‖ ^ 2 + 6 * L ^ 2 * σ ^ 2) ∂P ≤
        2 * α ^ 2 * L ^ 2 * (2 * r2 + 3 * σ ^ 2) := fun l hl => by
    rw [Finset.mem_Ico] at hl
    have hτl : τ l ≤ τMax := ((isBoundedDelay_iff τ τMax).mp hτ l).2
    have hwin_le := tvWindowSup_le P α g θ₀ θStar τ o τMax τMix t (l - τ l)
      (Finset.mem_Icc.mpr ⟨by omega, (Nat.sub_le l (τ l)).trans (hl.2.le.trans hut)⟩)
    have hint_l := (integrable_timeVaryingDelaySeq_dist_sq (P := P) ho α hg hg_meas θ₀ θStar τ
      (l - τ l)).const_mul (4 * L ^ 2)
    rw [integral_const_mul, integral_add hint_l (integrable_const _), integral_const_mul,
      integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    calc α ^ 2 * (4 * L ^ 2 * ∫ ω, ‖θ (l - τ l) ω - θStar‖ ^ 2 ∂P + 6 * L ^ 2 * σ ^ 2)
        ≤ α ^ 2 * (4 * L ^ 2 * r2 + 6 * L ^ 2 * σ ^ 2) := by gcongr
      _ = 2 * α ^ 2 * L ^ 2 * (2 * r2 + 3 * σ ^ 2) := by ring
  have hsum_le : ∑ l ∈ Finset.Ico s u,
      ∫ ω, α ^ 2 * (4 * L ^ 2 * ‖θ (l - τ l) ω - θStar‖ ^ 2 + 6 * L ^ 2 * σ ^ 2) ∂P ≤
      ((Finset.Ico s u).card : ℝ) * (2 * α ^ 2 * L ^ 2 * (2 * r2 + 3 * σ ^ 2)) :=
    (Finset.sum_le_sum hterm_le).trans_eq (by simp)
  have hcard : ((Finset.Ico s u).card : ℝ) ≤ (k : ℝ) := by
    rw [Nat.card_Ico]; exact Nat.cast_le.mpr hgap
  have hnonneg : 0 ≤ 2 * α ^ 2 * L ^ 2 * (2 * r2 + 3 * σ ^ 2) := by positivity [hr2_nonneg]
  calc ∫ ω, ‖θ u ω - θ s ω‖ ^ 2 ∂P
      ≤ ((Finset.Ico s u).card : ℝ) * ∑ l ∈ Finset.Ico s u,
          ∫ ω, α ^ 2 * (4 * L ^ 2 * ‖θ (l - τ l) ω - θStar‖ ^ 2 + 6 * L ^ 2 * σ ^ 2) ∂P :=
        hint_mono
    _ ≤ (k : ℝ) * ((k : ℝ) * (2 * α ^ 2 * L ^ 2 * (2 * r2 + 3 * σ ^ 2))) := by
        gcongr; exact hsum_le.trans (mul_le_mul_of_nonneg_right hcard hnonneg)
    _ = 2 * α ^ 2 * (k : ℝ) ^ 2 * L ^ 2 * (2 * r2 + 3 * σ ^ 2) := by ring

/-- Mixing-horizon drift bound (`th:thm2_l1`(i)): for `τMix ≤ t`,
`𝔼[‖θ_t - θ_{t - τMix}‖²] ≤ 2 α² τMix² L² (2 r_{t,2} + 3 σ²)`. -/
theorem tv_drift_mix_norm_sq_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} (ho : Adapted ℱ o) {α : ℝ} {g : E → O → E}
    {L σ : ℝ} (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {θ₀ θStar : E} (hstar : ‖θStar‖ ≤ σ) {τ : ℕ → ℕ} {τMax : ℕ}
    (hτ : IsBoundedDelay τ τMax) {τMix t : ℕ} (ht : τMix ≤ t) :
    ∫ ω, ‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) t -
      timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) (t - τMix)‖ ^ 2 ∂P ≤
      2 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 *
        (2 * tvWindowSup P α g θ₀ θStar τ o τMax τMix t + 3 * σ ^ 2) :=
  tv_drift_window_norm_sq_le ho α hg hg_meas hstar hτ τMix (t - τMix) t t τMix
    (Nat.sub_le t τMix) le_rfl (by omega) (by omega)

/-- Delay-horizon drift bound (`th:thm2_l1`(ii)): for all `t : ℕ`,
`𝔼[‖θ_t - θ_{t - τ_t}‖²] ≤ 2 α² τMax² L² (2 r_{t,2} + 3 σ²)`. -/
theorem tv_drift_delay_norm_sq_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} (ho : Adapted ℱ o) {α : ℝ} {g : E → O → E}
    {L σ : ℝ} (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {θ₀ θStar : E} (hstar : ‖θStar‖ ≤ σ) {τ : ℕ → ℕ} {τMax : ℕ}
    (hτ : IsBoundedDelay τ τMax) (τMix t : ℕ) :
    ∫ ω, ‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) t -
      timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) (t - τ t)‖ ^ 2 ∂P ≤
      2 * α ^ 2 * (τMax : ℝ) ^ 2 * L ^ 2 *
        (2 * tvWindowSup P α g θ₀ θStar τ o τMax τMix t + 3 * σ ^ 2) := by
  have hτt := (isBoundedDelay_iff τ τMax).mp hτ t
  exact tv_drift_window_norm_sq_le ho α hg hg_meas hstar hτ τMix (t - τ t) t t τMax
    (Nat.sub_le t (τ t)) le_rfl (by omega) (by omega)

end Drift

/-! ### 4. Expectation bounds on `tvJ1`, `tvJ2`, and `-tvJ3` (Lemma 2) -/

section Lemma2

private lemma int_meanOp_sq_seq {E Ω O : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace O] {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} (ho : Adapted ℱ o) (α : ℝ) {g : E → O → E}
    {L σ : ℝ} (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {π : Measure O} [IsProbabilityMeasure π] (θ₀ : E) (τ : ℕ → ℕ) (j : ℕ) :
    Integrable (fun ω =>
      ‖meanOp g π (timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) j)‖ ^ 2) P := by
  have hsm := (stronglyMeasurable_comp_meanOp hg hg_meas (π := π)
    (stronglyMeasurable_timeVaryingDelaySeq ho α hg hg_meas θ₀ τ j)).mono (ℱ.le j)
  refine Integrable.mono'
    (((integrable_timeVaryingDelaySeq_norm_sq (P := P) ho α hg hg_meas θ₀ τ j).const_mul
      (2 * L ^ 2)).add (integrable_const (2 * L ^ 2 * σ ^ 2)))
    (hsm.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := norm_meanOp_le hg (π := π) (timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) j)
      have h2 : (‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) j‖ + σ) ^ 2 ≤
          2 * (‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) j‖ ^ 2 + σ ^ 2) := by
        nlinarith [sq_nonneg (‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) j‖ - σ)]
      simp only [Pi.add_apply]
      nlinarith [norm_nonneg (meanOp g π (timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) j)), hg.1])

private lemma norm_add_sigma_sq_le {E : Type*} [NormedAddCommGroup E] {θ θStar : E} {σ p q : ℝ}
    (hstar : ‖θStar‖ ≤ σ) (hpq : ∀ r : ℝ, 0 ≤ r → (r + 2 * σ) ^ 2 ≤ p * r ^ 2 + q * σ ^ 2) :
    (‖θ‖ + σ) ^ 2 ≤ p * ‖θ - θStar‖ ^ 2 + q * σ ^ 2 := by
  have htri : ‖θ‖ ≤ ‖θ - θStar‖ + ‖θStar‖ := by
    simpa [sub_add_cancel] using norm_add_le (θ - θStar) θStar
  have h0 : 0 ≤ ‖θ‖ + σ := add_nonneg (norm_nonneg θ) (le_trans (norm_nonneg θStar) hstar)
  have h1 : ‖θ‖ + σ ≤ ‖θ - θStar‖ + 2 * σ := by linarith
  exact (by nlinarith : (‖θ‖ + σ) ^ 2 ≤ (‖θ - θStar‖ + 2 * σ) ^ 2).trans
    (hpq _ (norm_nonneg _))

private lemma integral_lip_drift_inner_le {E Ω O : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {mΩ : MeasurableSpace Ω} [MeasurableSpace O] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} (ho : Adapted ℱ o)
    (α : ℝ) (hα : 0 < α) {g : E → O → E} {L σ : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) {θ₀ θStar : E} (hstar : ‖θStar‖ ≤ σ)
    {τ : ℕ → ℕ} {τMax : ℕ} (hτ : IsBoundedDelay τ τMax) (τMix s u t k v : ℕ)
    (hsu : s ≤ u) (hut : u ≤ t) (hgap : u - s ≤ k) (hlow : t ≤ s + τMax + τMix)
    (hv : v ∈ Finset.Icc (t - (2 * τMax + τMix)) t) {h : Ω → ℝ} (hh_int : Integrable h P)
    (hh_le : ∀ ω, h ω ≤ L * ‖timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) u -
        timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) s‖ *
      ‖timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) v - θStar‖) :
    ∫ ω, h ω ∂P ≤
      2 * α * (k : ℝ) * L ^ 2 * tvWindowSup P α g θ₀ θStar τ o τMax τMix t +
        (3 / 2) * α * (k : ℝ) * L ^ 2 * σ ^ 2 := by
  let θ : ℕ → Ω → E := fun j ω => timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) j
  let r2 := tvWindowSup P α g θ₀ θStar τ o τMax τMix t
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hus : u = s := by omega
    have hh0 : ∀ ω, h ω ≤ 0 := fun ω => by
      have := hh_le ω; simp only [hus, sub_self, norm_zero, mul_zero, zero_mul] at this; exact this
    simpa using integral_mono hh_int (integrable_zero _ _ _) hh0
  · let c : ℝ := 2 * α * (k : ℝ) * L ^ 2
    have hcpos : 0 < c := by positivity [hg.1]
    have hL0 : L ≠ 0 := hg.1.ne'
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hα0 : α ≠ 0 := hα.ne'
    have hint1 := (integrable_timeVaryingDelaySeq_dist_sq (P := P)
      ho α hg hg_meas θ₀ θStar τ v).const_mul (c / 2)
    have hint2 := (int_sub_norm_sq
      ((stronglyMeasurable_timeVaryingDelaySeq ho α hg hg_meas θ₀ τ u).mono (ℱ.le u))
      ((stronglyMeasurable_timeVaryingDelaySeq ho α hg hg_meas θ₀ τ s).mono (ℱ.le s))
      (integrable_timeVaryingDelaySeq_norm_sq (P := P) ho α hg hg_meas θ₀ τ u)
      (integrable_timeVaryingDelaySeq_norm_sq (P := P) ho α hg hg_meas θ₀ τ s)).const_mul
      (1 / (4 * α * (k : ℝ)))
    have hm := integral_mono_add hh_int hint1 hint2 fun ω => by
      have hy := young_weighted (a := ‖θ v ω - θStar‖) (b := L * ‖θ u ω - θ s ω‖) hcpos
      have hdiv2 : (L * ‖θ u ω - θ s ω‖) ^ 2 / c =
          2 * ((L * ‖θ u ω - θ s ω‖) ^ 2 / (2 * c)) := by ring
      have heq : (L * ‖θ u ω - θ s ω‖) ^ 2 / (2 * c) =
          (1 / (4 * α * (k : ℝ))) * ‖θ u ω - θ s ω‖ ^ 2 := by dsimp [c]; field_simp; ring
      have hcomm : L * ‖θ u ω - θ s ω‖ * ‖θ v ω - θStar‖ =
          ‖θ v ω - θStar‖ * (L * ‖θ u ω - θ s ω‖) := by ring
      have := hh_le ω; linarith
    rw [integral_const_mul, integral_const_mul] at hm
    have hv_le := mul_le_mul_of_nonneg_left (tvWindowSup_le P α g θ₀ θStar τ o τMax τMix t v hv)
      (by positivity : 0 ≤ c / 2)
    have hd_le := mul_le_mul_of_nonneg_left
      (tv_drift_window_norm_sq_le (P := P) (θ₀ := θ₀) ho α hg hg_meas hstar hτ τMix s u t k
        hsu hut hgap hlow)
      (by positivity : 0 ≤ 1 / (4 * α * (k : ℝ)))
    have hsimpl : (c / 2) * r2 +
        (1 / (4 * α * (k : ℝ))) * (2 * α ^ 2 * (k : ℝ) ^ 2 * L ^ 2 * (2 * r2 + 3 * σ ^ 2)) =
        2 * α * (k : ℝ) * L ^ 2 * r2 + (3 / 2) * α * (k : ℝ) * L ^ 2 * σ ^ 2 := by
      dsimp [c]; field_simp; ring
    linarith

private lemma int_op_drift_inner_le {E Ω O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace O] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} (ho : Adapted ℱ o) (α : ℝ) (hα : 0 < α)
    {g : E → O → E} {L σ : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) {θ₀ θStar : E} (hstar : ‖θStar‖ ≤ σ)
    {τ : ℕ → ℕ} {τMax : ℕ} (hτ : IsBoundedDelay τ τMax) (τMix s u t k v idx : ℕ)
    (hsu : s ≤ u) (hut : u ≤ t) (hgap : u - s ≤ k) (hlow : t ≤ s + τMax + τMix)
    (hv : v ∈ Finset.Icc (t - (2 * τMax + τMix)) t) (sgn : ℝ) (hsgn : |sgn| = 1) :
    Integrable (fun ω => sgn * ⟪g (timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) u) (o idx ω) -
        g (timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) s) (o idx ω),
      timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) v - θStar⟫_ℝ) P ∧
      ∫ ω, sgn * ⟪g (timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) u) (o idx ω) -
          g (timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) s) (o idx ω),
        timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) v - θStar⟫_ℝ ∂P ≤
        2 * α * (k : ℝ) * L ^ 2 * tvWindowSup P α g θ₀ θStar τ o τMax τMix t +
          (3 / 2) * α * (k : ℝ) * L ^ 2 * σ ^ 2 := by
  let θ : ℕ → Ω → E := fun j ω => timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) j
  have hint := (int_inner_of_sq ((sm_op_seq ho α hg hg_meas θ₀ τ u idx).sub
      (sm_op_seq ho α hg hg_meas θ₀ τ s idx))
    ((stronglyMeasurable_timeVaryingDelaySeq ho α hg hg_meas θ₀ τ v).mono (ℱ.le v) |>.sub
      stronglyMeasurable_const)
    (int_sub_norm_sq (sm_op_seq ho α hg hg_meas θ₀ τ u idx)
      (sm_op_seq ho α hg hg_meas θ₀ τ s idx)
      (integrable_op_norm_sq (t := idx) ho hg hg_meas
        (stronglyMeasurable_timeVaryingDelaySeq ho α hg hg_meas θ₀ τ u)
        (integrable_timeVaryingDelaySeq_norm_sq (P := P) ho α hg hg_meas θ₀ τ u))
      (integrable_op_norm_sq (t := idx) ho hg hg_meas
        (stronglyMeasurable_timeVaryingDelaySeq ho α hg hg_meas θ₀ τ s)
        (integrable_timeVaryingDelaySeq_norm_sq (P := P) ho α hg hg_meas θ₀ τ s)))
    (integrable_timeVaryingDelaySeq_dist_sq (P := P) ho α hg hg_meas θ₀ θStar τ v)).const_mul sgn
  refine ⟨hint, integral_lip_drift_inner_le ho α hα hg hg_meas hstar hτ τMix s u t k v
    hsu hut hgap hlow hv hint fun ω => ?_⟩
  have h1 : sgn * ⟪g (θ u ω) (o idx ω) - g (θ s ω) (o idx ω), θ v ω - θStar⟫_ℝ ≤
      |sgn| * |⟪g (θ u ω) (o idx ω) - g (θ s ω) (o idx ω), θ v ω - θStar⟫_ℝ| :=
    (le_abs_self _).trans (by rw [abs_mul])
  rw [hsgn, one_mul] at h1
  exact h1.trans ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (hg.2.2.1 (θ u ω) (θ s ω) (o idx ω)) (norm_nonneg _)))

private lemma int_meanOp_drift_inner_le {E Ω O : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {mΩ : MeasurableSpace Ω} [MeasurableSpace O] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} (ho : Adapted ℱ o)
    (α : ℝ) (hα : 0 < α) {g : E → O → E} {L σ : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) {π : Measure O} [IsProbabilityMeasure π]
    {θ₀ θStar : E} (hstar : ‖θStar‖ ≤ σ) {τ : ℕ → ℕ} {τMax : ℕ}
    (hτ : IsBoundedDelay τ τMax) (τMix s u t k v : ℕ) (hsu : s ≤ u) (hut : u ≤ t)
    (hgap : u - s ≤ k) (hlow : t ≤ s + τMax + τMix)
    (hv : v ∈ Finset.Icc (t - (2 * τMax + τMix)) t) (sgn : ℝ) (hsgn : |sgn| = 1) :
    Integrable (fun ω => sgn * ⟪meanOp g π (timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) u) -
        meanOp g π (timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) s),
      timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) v - θStar⟫_ℝ) P ∧
      ∫ ω, sgn * ⟪meanOp g π (timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) u) -
          meanOp g π (timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) s),
        timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) v - θStar⟫_ℝ ∂P ≤
        2 * α * (k : ℝ) * L ^ 2 * tvWindowSup P α g θ₀ θStar τ o τMax τMix t +
          (3 / 2) * α * (k : ℝ) * L ^ 2 * σ ^ 2 := by
  let θ : ℕ → Ω → E := fun j ω => timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) j
  have hm_sm : ∀ j, StronglyMeasurable (fun ω => meanOp g π (θ j ω)) := fun j =>
    (stronglyMeasurable_comp_meanOp hg hg_meas (π := π)
      (stronglyMeasurable_timeVaryingDelaySeq ho α hg hg_meas θ₀ τ j)).mono (ℱ.le j)
  have hint := (int_inner_of_sq ((hm_sm u).sub (hm_sm s))
    ((stronglyMeasurable_timeVaryingDelaySeq ho α hg hg_meas θ₀ τ v).mono (ℱ.le v) |>.sub
      stronglyMeasurable_const)
    (int_sub_norm_sq (hm_sm u) (hm_sm s)
      (int_meanOp_sq_seq ho α hg hg_meas (π := π) θ₀ τ u)
      (int_meanOp_sq_seq ho α hg hg_meas (π := π) θ₀ τ s))
    (integrable_timeVaryingDelaySeq_dist_sq (P := P) ho α hg hg_meas θ₀ θStar τ v)).const_mul sgn
  refine ⟨hint, integral_lip_drift_inner_le ho α hα hg hg_meas hstar hτ τMix s u t k v
    hsu hut hgap hlow hv hint fun ω => ?_⟩
  have h1 : sgn * ⟪meanOp g π (θ u ω) - meanOp g π (θ s ω), θ v ω - θStar⟫_ℝ ≤
      |sgn| * |⟪meanOp g π (θ u ω) - meanOp g π (θ s ω), θ v ω - θStar⟫_ℝ| :=
    (le_abs_self _).trans (by rw [abs_mul])
  rw [hsgn, one_mul] at h1
  exact h1.trans ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (norm_meanOp_sub_le hg hg_meas (θ u ω) (θ s ω)) (norm_nonneg _)))

private lemma integral_mixing_err_base_le {E Ω O : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {mΩ : MeasurableSpace Ω} [MeasurableSpace O]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O}
    {κ : Kernel O O} [IsMarkovKernel κ] (hMC : IsMarkovChain ℱ o κ P) (α : ℝ) (hα : 0 < α)
    {g : E → O → E} {L σ : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) {π : Measure O} [IsProbabilityMeasure π]
    {τMix : ℕ} (hMix : IsMixingTime g κ π α τMix) (θ₀ : E) {θStar : E}
    (hstar : ‖θStar‖ ≤ σ) (hσ1 : 1 ≤ σ) (τ : ℕ → ℕ) (τMax t s k : ℕ) (hk : τMix ≤ k)
    (hs : s ∈ Finset.Icc (t - (2 * τMax + τMix)) t) (sgn a b : ℝ) (hsgn : |sgn| = 1)
    (ha : 0 ≤ a) (hab : ∀ r : ℝ, 0 ≤ r → r * (r + 2 * σ) ≤ a * r ^ 2 + b * σ ^ 2) :
    Integrable (fun ω => ⟪sgn • (timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) s - θStar),
        g (timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) s) (o (s + k) ω) -
          meanOp g π (timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) s)⟫_ℝ) P ∧
      ∫ ω, ⟪sgn • (timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) s - θStar),
          g (timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) s) (o (s + k) ω) -
            meanOp g π (timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) s)⟫_ℝ ∂P ≤
        α * (a * tvWindowSup P α g θ₀ θStar τ o τMax τMix t + b * σ ^ 2) := by
  let θ : ℕ → Ω → E := fun j ω => timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) j
  let V : Ω → E := fun ω => sgn • (θ s ω - θStar)
  have hθs_sm := stronglyMeasurable_timeVaryingDelaySeq hMC.adapted α hg hg_meas θ₀ τ s
  have hV_sm : StronglyMeasurable[ℱ s] V := (hθs_sm.sub stronglyMeasurable_const).const_smul sgn
  have hθs_sq := integrable_timeVaryingDelaySeq_norm_sq (P := P) hMC.adapted α hg hg_meas θ₀ τ s
  have hdist_sq := integrable_timeVaryingDelaySeq_dist_sq (P := P)
    hMC.adapted α hg hg_meas θ₀ θStar τ s
  have hV_sq : Integrable (fun ω => ‖V ω‖ ^ 2) P :=
    hdist_sq.congr (Eventually.of_forall fun ω => by
      simp [V, θ, norm_smul, Real.norm_eq_abs, hsgn])
  obtain ⟨hint, hmix⟩ := markov_inner_mixing_le hMC hg hg_meas hMix hk hV_sm hθs_sm hV_sq hθs_sq
  refine ⟨hint, ?_⟩
  have hint_L : Integrable (fun ω => ‖V ω‖ * (‖θ s ω‖ + 1)) P :=
    Integrable.mono' ((hV_sq.add hθs_sq).add (integrable_const (1 : ℝ)))
      (((hV_sm.mono (ℱ.le s)).norm).mul
        ((hθs_sm.mono (ℱ.le s)).norm.add stronglyMeasurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))]
        simp only [Pi.add_apply]
        nlinarith [sq_nonneg (‖V ω‖ - (‖θ s ω‖ + 1)), sq_nonneg (‖θ s ω‖ - 1)])
  have hm := integral_mono_add hint_L (hdist_sq.const_mul a) (integrable_const (b * σ ^ 2))
    fun ω => by
      have hVn : ‖V ω‖ = ‖θ s ω - θStar‖ := by simp [V, norm_smul, Real.norm_eq_abs, hsgn]
      have hsub : ‖θ s ω‖ ≤ ‖θ s ω - θStar‖ + ‖θStar‖ := by
        simpa [sub_add_cancel] using norm_add_le (θ s ω - θStar) θStar
      rw [hVn]
      exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)).trans (hab _ (norm_nonneg _))
  rw [integral_const_mul, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
    smul_eq_mul, one_mul] at hm
  have hwin := tvWindowSup_le P α g θ₀ θStar τ o τMax τMix t s hs
  exact hmix.trans (mul_le_mul_of_nonneg_left (by nlinarith) hα.le)

private lemma integral_op_diff_drift_le {E Ω O : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {mΩ : MeasurableSpace Ω} [MeasurableSpace O] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} (ho : Adapted ℱ o)
    (α : ℝ) (hα : 0 < α) {g : E → O → E} {L σ : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) {π : Measure O} [IsProbabilityMeasure π]
    {θ₀ θStar : E} (hstar : ‖θStar‖ ≤ σ) {τ : ℕ → ℕ} {τMax : ℕ}
    (hτ : IsBoundedDelay τ τMax) (τMix sg oidx s u t m : ℕ) (hm_pos : 1 ≤ m)
    (hsu : s ≤ u) (hut : u ≤ t) (hgap : u - s ≤ m) (hlow : t ≤ s + τMax + τMix)
    (hsg : sg ∈ Finset.Icc (t - (2 * τMax + τMix)) t) (p q : ℝ) (hp : 0 ≤ p)
    (hpq : ∀ θ : E, (‖θ‖ + σ) ^ 2 ≤ p * ‖θ - θStar‖ ^ 2 + q * σ ^ 2) :
    Integrable (fun ω => ‖g (timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) sg) (o oidx ω) -
        meanOp g π (timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) sg)‖ *
      ‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) u -
        timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) s‖) P ∧
      ∫ ω, ‖g (timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) sg) (o oidx ω) -
          meanOp g π (timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) sg)‖ *
        ‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) u -
          timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) s‖ ∂P ≤
        α * (m : ℝ) * L ^ 2 *
          ((4 + p) * tvWindowSup P α g θ₀ θStar τ o τMax τMix t + (6 + q) * σ ^ 2) := by
  let θ : ℕ → Ω → E := fun j ω => timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) j
  let diff : Ω → E := fun ω => g (θ sg ω) (o oidx ω) - meanOp g π (θ sg ω)
  let drift : Ω → E := fun ω => θ u ω - θ s ω
  have hdiff_sm : StronglyMeasurable diff := (sm_op_seq ho α hg hg_meas θ₀ τ sg oidx).sub
    ((stronglyMeasurable_comp_meanOp hg hg_meas (π := π)
      (stronglyMeasurable_timeVaryingDelaySeq ho α hg hg_meas θ₀ τ sg)).mono (ℱ.le sg))
  have hdrift_sm : StronglyMeasurable drift :=
    ((stronglyMeasurable_timeVaryingDelaySeq ho α hg hg_meas θ₀ τ u).mono (ℱ.le u)).sub
      ((stronglyMeasurable_timeVaryingDelaySeq ho α hg hg_meas θ₀ τ s).mono (ℱ.le s))
  have hsg_sq := integrable_timeVaryingDelaySeq_dist_sq (P := P) ho α hg hg_meas θ₀ θStar τ sg
  have hdrift_sq : Integrable (fun ω => ‖drift ω‖ ^ 2) P := int_sub_norm_sq
    ((stronglyMeasurable_timeVaryingDelaySeq ho α hg hg_meas θ₀ τ u).mono (ℱ.le u))
    ((stronglyMeasurable_timeVaryingDelaySeq ho α hg hg_meas θ₀ τ s).mono (ℱ.le s))
    (integrable_timeVaryingDelaySeq_norm_sq (P := P) ho α hg hg_meas θ₀ τ u)
    (integrable_timeVaryingDelaySeq_norm_sq (P := P) ho α hg hg_meas θ₀ τ s)
  let A := α * (m : ℝ) * L ^ 2
  have hpt : ∀ ω, ‖diff ω‖ * ‖drift ω‖ ≤
      (1 / (α * (m : ℝ))) * ‖drift ω‖ ^ 2 + (A * p * ‖θ sg ω - θStar‖ ^ 2 + A * q * σ ^ 2) :=
    fun ω => by
      have hmo := norm_meanOp_le hg (π := π) (θ sg ω)
      have hdiff_pt : ‖diff ω‖ ≤ 2 * L * (‖θ sg ω‖ + σ) :=
        (norm_sub_le _ _).trans (by linarith [hg.2.2.2 (θ sg ω) (o oidx ω), hmo])
      have h1 : ‖diff ω‖ * ‖drift ω‖ ≤ 2 * ‖drift ω‖ * (L * (‖θ sg ω‖ + σ)) := by
        have := mul_le_mul_of_nonneg_right hdiff_pt (norm_nonneg (drift ω)); linarith
      have hy := young_weighted (a := ‖drift ω‖) (b := L * (‖θ sg ω‖ + σ))
        (by positivity : 0 < 1 / (α * (m : ℝ)))
      have heq : (L * (‖θ sg ω‖ + σ)) ^ 2 / (1 / (α * (m : ℝ))) = A * (‖θ sg ω‖ + σ) ^ 2 := by
        dsimp [A]; field_simp
      rw [heq] at hy
      have := mul_le_mul_of_nonneg_left (hpq (θ sg ω)) (by positivity : 0 ≤ A)
      linarith
  have hint_R1 := hdrift_sq.const_mul (1 / (α * (m : ℝ)))
  have hint_R2 := hsg_sq.const_mul (A * p)
  have hint_R3 : Integrable (fun _ : Ω => A * q * σ ^ 2) P := integrable_const _
  have hint : Integrable (fun ω => ‖diff ω‖ * ‖drift ω‖) P := Integrable.mono'
    (hint_R1.add (hint_R2.add hint_R3)) (hdiff_sm.norm.mul hdrift_sm.norm).aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]; exact hpt ω)
  refine ⟨hint, ?_⟩
  have hm := (integral_mono_add hint hint_R1 (hint_R2.add hint_R3) hpt).trans_eq
    (by rw [integral_add' hint_R2 hint_R3, integral_const_mul, integral_const_mul, integral_const,
      Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul])
  have h1 := mul_le_mul_of_nonneg_left
    (tv_drift_window_norm_sq_le (P := P) (θ₀ := θ₀) ho α hg hg_meas hstar hτ τMix s u t m
      hsu hut hgap hlow)
    (by positivity : 0 ≤ 1 / (α * (m : ℝ)))
  have h2 := mul_le_mul_of_nonneg_left
    (tvWindowSup_le P α g θ₀ θStar τ o τMax τMix t sg hsg) (by positivity : 0 ≤ A * p)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα_ne : α ≠ 0 := hα.ne'
  have hcomb : (1 / (α * (m : ℝ))) * (2 * α ^ 2 * (m : ℝ) ^ 2 * L ^ 2 *
        (2 * tvWindowSup P α g θ₀ θStar τ o τMax τMix t + 3 * σ ^ 2)) +
      (A * p * tvWindowSup P α g θ₀ θStar τ o τMax τMix t + A * q * σ ^ 2) =
      A * ((4 + p) * tvWindowSup P α g θ₀ θStar τ o τMax τMix t + (6 + q) * σ ^ 2) := by
    dsimp [A]; field_simp; ring
  linarith

private lemma integral_mixing_drift_pair_le {E Ω O : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {mΩ : MeasurableSpace Ω} [MeasurableSpace O]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O}
    {κ : Kernel O O} [IsMarkovKernel κ] (hMC : IsMarkovChain ℱ o κ P) (α : ℝ) (hα : 0 < α)
    {g : E → O → E} {L σ : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) {π : Measure O} [IsProbabilityMeasure π]
    {τMix : ℕ} (hMix : IsMixingTime g κ π α τMix) (θ₀ : E) {θStar : E}
    (hstar : ‖θStar‖ ≤ σ) (hσ1 : 1 ≤ σ) {τ : ℕ → ℕ} {τMax : ℕ}
    (hτ : IsBoundedDelay τ τMax) (s t m : ℕ) (hm_pos : 1 ≤ m) (hst : s ≤ t)
    (hgap : t - s ≤ m) (hlow : t ≤ s + τMax + τMix) (_hτm : τMix ≤ m)
    (hs : s ∈ Finset.Icc (t - (2 * τMax + τMix)) t) (sgn : ℝ) (hsgn : |sgn| = 1) :
    Integrable (fun ω => sgn * ⟪g (timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) s)
        (o (s + τMix) ω) - meanOp g π (timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) s),
      timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) t - θStar⟫_ℝ) P ∧
      ∫ ω, sgn * ⟪g (timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) s) (o (s + τMix) ω) -
          meanOp g π (timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) s),
        timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) t - θStar⟫_ℝ ∂P ≤
        α * (2 * tvWindowSup P α g θ₀ θStar τ o τMax τMix t + σ ^ 2) +
          α * (m : ℝ) * L ^ 2 *
            (9 * tvWindowSup P α g θ₀ θStar τ o τMax τMix t + 11 * σ ^ 2) := by
  let θ : ℕ → Ω → E := fun j ω => timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) j
  let diff : Ω → E := fun ω => g (θ s ω) (o (s + τMix) ω) - meanOp g π (θ s ω)
  have hθ_sm : ∀ j, StronglyMeasurable (θ j) := fun j =>
    (stronglyMeasurable_timeVaryingDelaySeq hMC.adapted α hg hg_meas θ₀ τ j).mono (ℱ.le j)
  have hm_s := (stronglyMeasurable_comp_meanOp hg hg_meas (π := π)
    (stronglyMeasurable_timeVaryingDelaySeq hMC.adapted α hg hg_meas θ₀ τ s)).mono (ℱ.le s)
  have hdiff_sm : StronglyMeasurable diff :=
    (sm_op_seq hMC.adapted α hg hg_meas θ₀ τ s (s + τMix)).sub hm_s
  have hdiff_sq : Integrable (fun ω => ‖diff ω‖ ^ 2) P := int_sub_norm_sq
    (sm_op_seq hMC.adapted α hg hg_meas θ₀ τ s (s + τMix)) hm_s
    (integrable_op_norm_sq (t := s + τMix) hMC.adapted hg hg_meas
      (stronglyMeasurable_timeVaryingDelaySeq hMC.adapted α hg hg_meas θ₀ τ s)
      (integrable_timeVaryingDelaySeq_norm_sq (P := P) hMC.adapted α hg hg_meas θ₀ τ s))
    (int_meanOp_sq_seq hMC.adapted α hg hg_meas θ₀ τ s)
  have hint_all : Integrable (fun ω => sgn * ⟪diff ω, θ t ω - θStar⟫_ℝ) P :=
    (int_inner_of_sq hdiff_sm ((hθ_sm t).sub stronglyMeasurable_const) hdiff_sq
      (integrable_timeVaryingDelaySeq_dist_sq (P := P)
        hMC.adapted α hg hg_meas θ₀ θStar τ t)).const_mul sgn
  refine ⟨hint_all, ?_⟩
  have hbase := integral_mixing_err_base_le hMC α hα hg hg_meas hMix θ₀ hstar hσ1 τ τMax t s
    τMix le_rfl hs sgn 2 1 hsgn (by norm_num) fun r _ => by nlinarith [sq_nonneg (r - σ)]
  have hcross := integral_op_diff_drift_le (P := P) (θ₀ := θ₀) hMC.adapted α hα hg hg_meas
    (π := π) hstar hτ τMix s (s + τMix) s t t m hm_pos hst le_rfl hgap hlow hs 5 5 (by norm_num)
    fun θ' =>
      norm_add_sigma_sq_le (p := 5) (q := 5) hstar fun r _ => by nlinarith [sq_nonneg (2 * r - σ)]
  have hcross_int : Integrable (fun ω => sgn * ⟪diff ω, θ t ω - θ s ω⟫_ℝ) P :=
    (int_inner_of_sq hdiff_sm ((hθ_sm t).sub (hθ_sm s)) hdiff_sq
      (int_sub_norm_sq (hθ_sm t) (hθ_sm s)
        (integrable_timeVaryingDelaySeq_norm_sq (P := P) hMC.adapted α hg hg_meas θ₀ τ t)
        (integrable_timeVaryingDelaySeq_norm_sq (P := P)
          hMC.adapted α hg hg_meas θ₀ τ s))).const_mul sgn
  have hm := integral_mono_add hint_all hbase.1 hcross_int fun ω => by
    have hv : θ t ω - θStar = (θ s ω - θStar) + (θ t ω - θ s ω) := by abel
    have hflip : sgn * ⟪diff ω, θ s ω - θStar⟫_ℝ = ⟪sgn • (θ s ω - θStar), diff ω⟫_ℝ := by
      rw [real_inner_comm, inner_smul_left]; simp
    rw [hv, inner_add_right, mul_add, hflip]
  have hcross_le := (integral_mono hcross_int hcross.1 fun ω => by
    have h1 : sgn * ⟪diff ω, θ t ω - θ s ω⟫_ℝ ≤ |sgn| * |⟪diff ω, θ t ω - θ s ω⟫_ℝ| :=
      (le_abs_self _).trans (by rw [abs_mul])
    rw [hsgn, one_mul] at h1
    exact h1.trans (abs_real_inner_le_norm _ _)).trans hcross.2
  dsimp only [θ, diff] at hm hcross_le
  norm_num at hbase hcross_le
  linarith [hm, hbase.2, hcross_le]

/-- Bound on `𝔼[tvJ2]` (`th:thm2_l2`(ii)):
`𝔼[‖e_t‖²] ≤ 8 L² (2 r_{t,2} + 3 σ²)`. -/
theorem expect_tvJ2_le {E Ω O : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace O] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} (ho : Adapted ℱ o) (α : ℝ) {g : E → O → E}
    {L σ : ℝ} (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {θ₀ θStar : E} (hstar : ‖θStar‖ ≤ σ) {τ : ℕ → ℕ} {τMax : ℕ}
    (hτ : IsBoundedDelay τ τMax) (τMix t : ℕ) :
    ∫ ω, tvJ2 α g θ₀ τ (fun k => o k ω) t ∂P ≤
      8 * L ^ 2 * (2 * tvWindowSup P α g θ₀ θStar τ o τMax τMix t + 3 * σ ^ 2) := by
  let θ : ℕ → Ω → E := fun j ω => timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) j
  have hint_t := (integrable_timeVaryingDelaySeq_dist_sq (P := P)
    ho α hg hg_meas θ₀ θStar τ t).const_mul (8 * L ^ 2)
  have hint_d := (integrable_timeVaryingDelaySeq_dist_sq (P := P)
    ho α hg hg_meas θ₀ θStar τ (t - τ t)).const_mul (8 * L ^ 2)
  have hint_c : Integrable (fun _ : Ω => 24 * L ^ 2 * σ ^ 2) P := integrable_const _
  have hm := integral_mono_add (integrable_tvJ2 (P := P) ho α hg hg_meas θ₀ τ t) hint_t
    (hint_d.add hint_c) fun ω => by
      rw [tvJ2_def, tvDelayError_def]
      have htri := norm_sub_le (g (θ t ω) (o t ω)) (g (θ (t - τ t) ω) (o (t - τ t) ω))
      have hsq : ‖g (θ t ω) (o t ω) - g (θ (t - τ t) ω) (o (t - τ t) ω)‖ ^ 2 ≤
          2 * ‖g (θ t ω) (o t ω)‖ ^ 2 + 2 * ‖g (θ (t - τ t) ω) (o (t - τ t) ω)‖ ^ 2 := by
        nlinarith [norm_nonneg (g (θ t ω) (o t ω) - g (θ (t - τ t) ω) (o (t - τ t) ω)),
          norm_nonneg (g (θ t ω) (o t ω)), norm_nonneg (g (θ (t - τ t) ω) (o (t - τ t) ω)),
          sq_nonneg (‖g (θ t ω) (o t ω)‖ - ‖g (θ (t - τ t) ω) (o (t - τ t) ω)‖)]
      simp only [Pi.add_apply]
      linarith [norm_op_sq_le_sub hg hstar (θ t ω) (o t ω),
        norm_op_sq_le_sub hg hstar (θ (t - τ t) ω) (o (t - τ t) ω)]
  rw [integral_add' hint_d hint_c, integral_const_mul, integral_const_mul, integral_const,
    Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hm
  have hτt := ((isBoundedDelay_iff τ τMax).mp hτ t).2
  have ht_le := mul_le_mul_of_nonneg_left (tvWindowSup_le P α g θ₀ θStar τ o τMax τMix t t
    (Finset.mem_Icc.mpr ⟨Nat.sub_le t _, le_rfl⟩)) (by positivity : 0 ≤ 8 * L ^ 2)
  have hd_le := mul_le_mul_of_nonneg_left (tvWindowSup_le P α g θ₀ θStar τ o τMax τMix t
    (t - τ t) (Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le t _⟩)) (by positivity : 0 ≤ 8 * L ^ 2)
  linarith

/-- Bound on `𝔼[tvJ1]` (`th:thm2_l2`(i)):
`𝔼[J_{t,1}] ≤ (1 - 2 α μ) 𝔼[r_t²] + 28 α² τMix L² r_{t,2} + 40 α² τMix L² σ²`. -/
theorem expect_tvJ1_le {E Ω O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {mΩ : MeasurableSpace Ω} [MeasurableSpace O] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} {κ : Kernel O O}
    [IsMarkovKernel κ] (hMC : IsMarkovChain ℱ o κ P) (α : ℝ) (hα : 0 < α)
    {g : E → O → E} {L σ : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) {π : Measure O} [IsProbabilityMeasure π]
    {τMix : ℕ} (hMix : IsMixingTime g κ π α τMix) {θ₀ θStar : E} {μ : ℝ}
    (hroot : IsSARoot g π θStar) (hmono : IsStronglyMonotone g π θStar μ)
    (hL1 : 1 ≤ L) (hσ1 : 1 ≤ σ) (hstar : ‖θStar‖ ≤ σ) (hτMix : 1 ≤ τMix)
    {τ : ℕ → ℕ} {τMax : ℕ} (hτ : IsBoundedDelay τ τMax) {t : ℕ}
    (ht : 2 * τMax + τMix ≤ t) :
    ∫ ω, tvJ1 α g θ₀ θStar τ (fun k => o k ω) t ∂P ≤
      (1 - 2 * α * μ) *
          ∫ ω, ‖timeVaryingDelaySeq α g θ₀ τ (fun k => o k ω) t - θStar‖ ^ 2 ∂P +
        28 * α ^ 2 * (τMix : ℝ) * L ^ 2 *
          tvWindowSup P α g θ₀ θStar τ o τMax τMix t +
        40 * α ^ 2 * (τMix : ℝ) * L ^ 2 * σ ^ 2 := by
  let θ : ℕ → Ω → E := fun j ω => timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) j
  let r2 := tvWindowSup P α g θ₀ θStar τ o τMax τMix t
  have hr2_nonneg : 0 ≤ r2 := tvWindowSup_nonneg P α g θ₀ θStar τ o τMax τMix t
  let s := t - τMix
  have hs_add : s + τMix = t := Nat.sub_add_cancel (by omega)
  have ht_mem : t ∈ Finset.Icc (t - (2 * τMax + τMix)) t :=
    Finset.mem_Icc.mpr ⟨Nat.sub_le t _, le_rfl⟩
  have hs_mem : s ∈ Finset.Icc (t - (2 * τMax + τMix)) t :=
    Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le t _⟩
  let A1 : Ω → ℝ := fun ω => ‖θ t ω - θStar‖ ^ 2
  let A2 : Ω → ℝ := fun ω => ‖g (θ t ω) (o t ω)‖ ^ 2
  let T11 : Ω → ℝ := fun ω => ⟪θ t ω - θ s ω, g (θ t ω) (o t ω) - meanOp g π (θ t ω)⟫_ℝ
  let Tb1 : Ω → ℝ := fun ω => ⟪θ s ω - θStar, g (θ s ω) (o t ω) - meanOp g π (θ s ω)⟫_ℝ
  let Tb2 : Ω → ℝ := fun ω => ⟪θ s ω - θStar, g (θ t ω) (o t ω) - g (θ s ω) (o t ω)⟫_ℝ
  let Tb3 : Ω → ℝ := fun ω => ⟪θ s ω - θStar, meanOp g π (θ s ω) - meanOp g π (θ t ω)⟫_ℝ
  have hθ_sm : ∀ j, StronglyMeasurable (θ j) := fun j =>
    (stronglyMeasurable_timeVaryingDelaySeq hMC.adapted α hg hg_meas θ₀ τ j).mono (ℱ.le j)
  have hg_sq := fun j idx => integrable_op_norm_sq (P := P) (t := idx) hMC.adapted hg hg_meas
    (stronglyMeasurable_timeVaryingDelaySeq hMC.adapted α hg hg_meas θ₀ τ j)
    (integrable_timeVaryingDelaySeq_norm_sq (P := P) hMC.adapted α hg hg_meas θ₀ τ j)
  have hA1_int := integrable_timeVaryingDelaySeq_dist_sq (P := P)
    hMC.adapted α hg hg_meas θ₀ θStar τ t
  have hm_t := (stronglyMeasurable_comp_meanOp hg hg_meas (π := π)
    (stronglyMeasurable_timeVaryingDelaySeq hMC.adapted α hg hg_meas θ₀ τ t)).mono (ℱ.le t)
  have hT11_int : Integrable T11 P := int_inner_of_sq ((hθ_sm t).sub (hθ_sm s))
    ((sm_op_seq hMC.adapted α hg hg_meas θ₀ τ t t).sub hm_t)
    (int_sub_norm_sq (hθ_sm t) (hθ_sm s)
      (integrable_timeVaryingDelaySeq_norm_sq (P := P) hMC.adapted α hg hg_meas θ₀ τ t)
      (integrable_timeVaryingDelaySeq_norm_sq (P := P) hMC.adapted α hg hg_meas θ₀ τ s))
    (int_sub_norm_sq (sm_op_seq hMC.adapted α hg hg_meas θ₀ τ t t) hm_t (hg_sq t t)
      (int_meanOp_sq_seq hMC.adapted α hg hg_meas θ₀ τ t))
  have hTb1_pack := integral_mixing_err_base_le hMC α hα hg hg_meas hMix θ₀ hstar hσ1 τ τMax t s
    τMix le_rfl hs_mem 1 (3 / 2) 2 (by norm_num) (by norm_num) fun r _ => by
      nlinarith [sq_nonneg (r - 2 * σ)]
  have hTb1_int : Integrable Tb1 P := by simpa only [Tb1, one_smul, hs_add] using hTb1_pack.1
  have hTb1_le : ∫ ω, Tb1 ω ∂P ≤ α * ((3 / 2) * r2 + 2 * σ ^ 2) := by
    simpa only [Tb1, one_smul, hs_add, r2] using hTb1_pack.2
  have hTb2_pack := int_op_drift_inner_le (P := P) (θ₀ := θ₀) hMC.adapted α hα hg hg_meas hstar hτ
    τMix s t t τMix s t (Nat.sub_le t _) le_rfl (by omega) (by omega) hs_mem 1 (by norm_num)
  have hTb2_int : Integrable Tb2 P := hTb2_pack.1.congr (Eventually.of_forall fun ω => by
    dsimp [Tb2]; rw [one_mul, real_inner_comm])
  have hTb3_pack := int_meanOp_drift_inner_le (P := P) (π := π) (θ₀ := θ₀) hMC.adapted α hα hg
    hg_meas hstar hτ τMix s t t τMix s (Nat.sub_le t _) le_rfl (by omega) (by omega) hs_mem (-1)
    (by norm_num)
  have hTb3_int : Integrable Tb3 P := hTb3_pack.1.congr (Eventually.of_forall fun ω => by
    dsimp [Tb3]
    rw [real_inner_comm, ← neg_sub (meanOp g π (θ t ω)), inner_neg_right, neg_one_mul])
  have hpt : ∀ ω, tvJ1 α g θ₀ θStar τ (fun k => o k ω) t ≤
      (1 - 2 * α * μ) * A1 ω + (α ^ 2 * A2 ω +
        (2 * α * T11 ω + (2 * α * Tb1 ω + (2 * α * Tb2 ω + 2 * α * Tb3 ω)))) := fun ω => by
    have hnorm : tvJ1 α g θ₀ θStar τ (fun k => o k ω) t =
        A1 ω + 2 * α * ⟪θ t ω - θStar, g (θ t ω) (o t ω)⟫_ℝ + α ^ 2 * A2 ω := by
      rw [tvJ1_def, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs]; ring
    have hmono_pt : ⟪θ t ω - θStar, g (θ t ω) (o t ω)⟫_ℝ ≤
        -μ * A1 ω + (T11 ω + Tb1 ω + Tb2 ω + Tb3 ω) := by
      have hge := inner_sub_meanOp_ge hroot hmono (θ t ω)
      rw [norm_sub_rev] at hge
      have hneg : ⟪θ t ω - θStar, meanOp g π (θ t ω)⟫_ℝ =
          -⟪θStar - θ t ω, meanOp g π (θ t ω)⟫_ℝ := by
        rw [← neg_sub θStar (θ t ω), inner_neg_left]
      have hsplit : ⟪θ t ω - θStar, g (θ t ω) (o t ω) - meanOp g π (θ t ω)⟫_ℝ =
          T11 ω + Tb1 ω + Tb2 ω + Tb3 ω := by
        dsimp [T11, Tb1, Tb2, Tb3]
        have h1 : θ t ω - θStar = (θ t ω - θ s ω) + (θ s ω - θStar) := by abel
        have h2 : g (θ t ω) (o t ω) - meanOp g π (θ t ω) =
            (g (θ s ω) (o t ω) - meanOp g π (θ s ω)) + (g (θ t ω) (o t ω) - g (θ s ω) (o t ω)) +
              (meanOp g π (θ s ω) - meanOp g π (θ t ω)) := by abel
        rw [h1, inner_add_left]; nth_rw 2 [h2]; simp only [inner_add_right]; ring
      have hsub : ⟪θ t ω - θStar, g (θ t ω) (o t ω)⟫_ℝ =
          ⟪θ t ω - θStar, meanOp g π (θ t ω)⟫_ℝ +
            ⟪θ t ω - θStar, g (θ t ω) (o t ω) - meanOp g π (θ t ω)⟫_ℝ := by
        rw [← inner_add_right]; simp
      rw [hsub, hneg, hsplit]; linarith
    rw [hnorm]; have := mul_le_mul_of_nonneg_left hmono_pt (by positivity : 0 ≤ 2 * α); linarith
  have hm := (integral_mono (integrable_tvJ1 (P := P) hMC.adapted α hg hg_meas θ₀ θStar τ t)
    ((hA1_int.const_mul (1 - 2 * α * μ)).add ((hg_sq t t |>.const_mul (α ^ 2)).add
      ((hT11_int.const_mul (2 * α)).add ((hTb1_int.const_mul (2 * α)).add
        ((hTb2_int.const_mul (2 * α)).add (hTb3_int.const_mul (2 * α))))))) hpt).trans_eq (by
    rw [integral_add' (hA1_int.const_mul _) ((hg_sq t t |>.const_mul _).add
        ((hT11_int.const_mul _).add ((hTb1_int.const_mul _).add
          ((hTb2_int.const_mul _).add (hTb3_int.const_mul _))))),
      integral_add' ((hg_sq t t).const_mul _) ((hT11_int.const_mul _).add
        ((hTb1_int.const_mul _).add ((hTb2_int.const_mul _).add (hTb3_int.const_mul _)))),
      integral_add' (hT11_int.const_mul _)
        ((hTb1_int.const_mul _).add ((hTb2_int.const_mul _).add (hTb3_int.const_mul _))),
      integral_add' (hTb1_int.const_mul _) ((hTb2_int.const_mul _).add (hTb3_int.const_mul _)),
      integral_add' (hTb2_int.const_mul _) (hTb3_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul])
  have hA2_le : ∫ ω, A2 ω ∂P ≤ 3 * L ^ 2 * r2 + 6 * L ^ 2 * σ ^ 2 := by
    have hm2 := integral_mono_add (hg_sq t t) (hA1_int.const_mul (3 * L ^ 2))
      (integrable_const (6 * L ^ 2 * σ ^ 2)) fun ω => by
        have h1 := hg.2.2.2 (θ t ω) (o t ω)
        have h2 : ‖g (θ t ω) (o t ω)‖ ^ 2 ≤ L ^ 2 * (‖θ t ω‖ + σ) ^ 2 := by
          nlinarith [norm_nonneg (g (θ t ω) (o t ω)), hg.1,
            add_nonneg (norm_nonneg (θ t ω)) (le_trans (norm_nonneg θStar) hstar)]
        have h3 := norm_add_sigma_sq_le (θ := θ t ω) (p := 3) (q := 6) hstar fun r _ => by
          nlinarith [sq_nonneg (r - σ)]
        nlinarith [sq_nonneg L]
    rw [integral_const_mul, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, one_mul] at hm2
    have hwin := tvWindowSup_le P α g θ₀ θStar τ o τMax τMix t t ht_mem
    linarith [mul_le_mul_of_nonneg_left hwin (by positivity : 0 ≤ 3 * L ^ 2)]
  have hT11_pack := integral_op_diff_drift_le (P := P) (θ₀ := θ₀) hMC.adapted α hα hg hg_meas
    (π := π) hstar hτ τMix t t s t t τMix hτMix (Nat.sub_le t _) le_rfl (by omega) (by omega)
    ht_mem 3 6 (by norm_num) fun θ' =>
      norm_add_sigma_sq_le (p := 3) (q := 6) hstar fun r _ => by nlinarith [sq_nonneg (r - σ)]
  have hT11_le : ∫ ω, T11 ω ∂P ≤ α * (τMix : ℝ) * L ^ 2 * (7 * r2 + 12 * σ ^ 2) := by
    have hle := (integral_mono hT11_int hT11_pack.1 fun ω => by
      dsimp [T11]
      exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans_eq
        (mul_comm _ _)).trans hT11_pack.2
    norm_num at hle; exact hle
  have hTb2_le : ∫ ω, Tb2 ω ∂P ≤
      2 * α * (τMix : ℝ) * L ^ 2 * r2 + (3 / 2) * α * (τMix : ℝ) * L ^ 2 * σ ^ 2 := by
    dsimp [Tb2]; rw [show (fun ω => ⟪θ s ω - θStar, g (θ t ω) (o t ω) - g (θ s ω) (o t ω)⟫_ℝ) =
      (fun ω => (1 : ℝ) * ⟪g (θ t ω) (o t ω) - g (θ s ω) (o t ω), θ s ω - θStar⟫_ℝ) from
      funext fun ω => by rw [one_mul, real_inner_comm]]
    exact hTb2_pack.2
  have hTb3_le : ∫ ω, Tb3 ω ∂P ≤
      2 * α * (τMix : ℝ) * L ^ 2 * r2 + (3 / 2) * α * (τMix : ℝ) * L ^ 2 * σ ^ 2 := by
    have heq : (fun ω => Tb3 ω) = (fun ω => (-1 : ℝ) * ⟪meanOp g π (θ t ω) - meanOp g π (θ s ω),
        θ s ω - θStar⟫_ℝ) := funext fun ω => by
      dsimp [Tb3]
      rw [real_inner_comm, ← neg_sub (meanOp g π (θ t ω)), inner_neg_left, neg_one_mul]
    rw [heq]; exact hTb3_pack.2
  have hτMix_r : (1 : ℝ) ≤ (τMix : ℝ) := Nat.one_le_cast.mpr hτMix
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  have h1TL : 1 ≤ (τMix : ℝ) * L ^ 2 := by nlinarith
  have hαTL : α ≤ α * (τMix : ℝ) * L ^ 2 := by nlinarith
  have hscale1 : α * ((3 / 2) * r2 + 2 * σ ^ 2) ≤
      α * (τMix : ℝ) * L ^ 2 * ((3 / 2) * r2 + 2 * σ ^ 2) :=
    mul_le_mul_of_nonneg_right hαTL (by positivity [hr2_nonneg])
  have hscale2 : 3 * L ^ 2 * r2 + 6 * L ^ 2 * σ ^ 2 ≤
      (τMix : ℝ) * L ^ 2 * (3 * r2 + 6 * σ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (sq_nonneg L) hτMix_r)
      (by positivity [hr2_nonneg] : 0 ≤ 3 * r2 + 6 * σ ^ 2)
    linarith [show L ^ 2 * (3 * r2 + 6 * σ ^ 2) = 3 * L ^ 2 * r2 + 6 * L ^ 2 * σ ^ 2 by ring]
  have hA2_mul := mul_le_mul_of_nonneg_left (hA2_le.trans hscale2) (sq_nonneg α)
  have hT11_mul := mul_le_mul_of_nonneg_left hT11_le (by positivity : 0 ≤ 2 * α)
  have hTb1_mul := mul_le_mul_of_nonneg_left (hTb1_le.trans hscale1) (by positivity : 0 ≤ 2 * α)
  have hTb2_mul := mul_le_mul_of_nonneg_left hTb2_le (by positivity : 0 ≤ 2 * α)
  have hTb3_mul := mul_le_mul_of_nonneg_left hTb3_le (by positivity : 0 ≤ 2 * α)
  have hcomb_eq : α ^ 2 * ((τMix : ℝ) * L ^ 2 * (3 * r2 + 6 * σ ^ 2)) +
      (2 * α * (α * (τMix : ℝ) * L ^ 2 * (7 * r2 + 12 * σ ^ 2)) +
      (2 * α * (α * (τMix : ℝ) * L ^ 2 * ((3 / 2) * r2 + 2 * σ ^ 2)) +
      (2 * α * (2 * α * (τMix : ℝ) * L ^ 2 * r2 + (3 / 2) * α * (τMix : ℝ) * L ^ 2 * σ ^ 2) +
       2 * α * (2 * α * (τMix : ℝ) * L ^ 2 * r2 + (3 / 2) * α * (τMix : ℝ) * L ^ 2 * σ ^ 2)))) =
      28 * α ^ 2 * (τMix : ℝ) * L ^ 2 * r2 + 40 * α ^ 2 * (τMix : ℝ) * L ^ 2 * σ ^ 2 := by ring
  dsimp only [A1, A2, θ, r2] at hm hA2_mul hT11_mul hTb1_mul hTb2_mul hTb3_mul hcomb_eq
  linarith

/-- Bound on `𝔼[-tvJ3]` (`th:thm2_l2`(iii)) with explicit valid constant `40`:
`𝔼[-J_{t,3}] ≤ 40 α L² (τMix + τMax) (r_{t,2} + σ²)`. -/
theorem expect_neg_tvJ3_le {E Ω O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {mΩ : MeasurableSpace Ω} [MeasurableSpace O] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {o : ℕ → Ω → O} {κ : Kernel O O}
    [IsMarkovKernel κ] (hMC : IsMarkovChain ℱ o κ P) (α : ℝ) (hα : 0 < α)
    {g : E → O → E} {L σ : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) {π : Measure O} [IsProbabilityMeasure π]
    {τMix : ℕ} (hMix : IsMixingTime g κ π α τMix) {θ₀ θStar : E} (hL1 : 1 ≤ L)
    (hσ1 : 1 ≤ σ) (hstar : ‖θStar‖ ≤ σ) (hτMix : 1 ≤ τMix) {τ : ℕ → ℕ} {τMax : ℕ}
    (hτ : IsBoundedDelay τ τMax) {t : ℕ} (ht : 2 * τMax + τMix ≤ t) :
    ∫ ω, (-tvJ3 α g θ₀ θStar τ (fun k => o k ω) t) ∂P ≤
      40 * α * L ^ 2 * ((τMix : ℝ) + (τMax : ℝ)) *
        (tvWindowSup P α g θ₀ θStar τ o τMax τMix t + σ ^ 2) := by
  let θ : ℕ → Ω → E := fun j ω => timeVaryingDelaySeq α g θ₀ τ (fun m => o m ω) j
  let r2 := tvWindowSup P α g θ₀ θStar τ o τMax τMix t
  have hr2_nonneg : 0 ≤ r2 := tvWindowSup_nonneg P α g θ₀ θStar τ o τMax τMix t
  have hτt := (isBoundedDelay_iff τ τMax).mp hτ t
  let s1 := t - τMix; let s2 := t - τ t - τMix; let d := t - τ t
  have hs1_add : s1 + τMix = t := Nat.sub_add_cancel (by omega)
  have hs2_add : s2 + τMix = d := by dsimp [s2, d]; omega
  have ht_mem : t ∈ Finset.Icc (t - (2 * τMax + τMix)) t :=
    Finset.mem_Icc.mpr ⟨Nat.sub_le t _, le_rfl⟩
  have hs1_mem : s1 ∈ Finset.Icc (t - (2 * τMax + τMix)) t :=
    Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le t _⟩
  have hs2_mem : s2 ∈ Finset.Icc (t - (2 * τMax + τMix)) t :=
    Finset.mem_Icc.mpr ⟨by omega, (Nat.sub_le _ _).trans (Nat.sub_le _ _)⟩
  let Dbar : Ω → ℝ := fun ω => α * ⟪-tvDelayError α g θ₀ τ (fun k => o k ω) t, g (θ t ω) (o t ω)⟫_ℝ
  let T1 : Ω → ℝ := fun ω => ⟪g (θ s1 ω) (o t ω) - g (θ t ω) (o t ω), θ t ω - θStar⟫_ℝ
  let T2 : Ω → ℝ := fun ω =>
    (-1 : ℝ) * ⟪g (θ s1 ω) (o (s1 + τMix) ω) - meanOp g π (θ s1 ω), θ t ω - θStar⟫_ℝ
  let T3 : Ω → ℝ := fun ω => ⟪meanOp g π (θ s2 ω) - meanOp g π (θ s1 ω), θ t ω - θStar⟫_ℝ
  let T4 : Ω → ℝ := fun ω =>
    (1 : ℝ) * ⟪g (θ s2 ω) (o (s2 + τMix) ω) - meanOp g π (θ s2 ω), θ t ω - θStar⟫_ℝ
  let T5 : Ω → ℝ := fun ω => ⟪g (θ d ω) (o d ω) - g (θ s2 ω) (o d ω), θ t ω - θStar⟫_ℝ
  have hg_sq := fun j idx => integrable_op_norm_sq (P := P) (t := idx) hMC.adapted hg hg_meas
    (stronglyMeasurable_timeVaryingDelaySeq hMC.adapted α hg hg_meas θ₀ τ j)
    (integrable_timeVaryingDelaySeq_norm_sq (P := P) hMC.adapted α hg hg_meas θ₀ τ j)
  have hdist_t := integrable_timeVaryingDelaySeq_dist_sq (P := P)
    hMC.adapted α hg hg_meas θ₀ θStar τ t
  have he_sm : StronglyMeasurable (fun ω => tvDelayError α g θ₀ τ (fun k => o k ω) t) := by
    simp only [tvDelayError_def]
    exact (sm_op_seq hMC.adapted α hg hg_meas θ₀ τ t t).sub
      (sm_op_seq hMC.adapted α hg hg_meas θ₀ τ d d)
  have he_sq : Integrable (fun ω => ‖-tvDelayError α g θ₀ τ (fun k => o k ω) t‖ ^ 2) P := by
    simpa only [norm_neg] using
      integrable_tvDelayError_norm_sq (P := P) hMC.adapted α hg hg_meas θ₀ τ t
  have hDbar_int : Integrable Dbar P := (int_inner_of_sq (P := P) he_sm.neg
    (sm_op_seq hMC.adapted α hg hg_meas θ₀ τ t t) he_sq (hg_sq t t)).const_mul α
  have hT1_pack := int_op_drift_inner_le (P := P) (θ₀ := θ₀) hMC.adapted α hα hg hg_meas hstar hτ
    τMix s1 t t τMix t t (Nat.sub_le t _) le_rfl (by omega) (by omega) ht_mem (-1) (by norm_num)
  have hT1_int : Integrable T1 P := hT1_pack.1.congr (Eventually.of_forall fun ω => by
    simp only [T1]; rw [← neg_sub, inner_neg_left, neg_one_mul, neg_neg])
  have hT2_pack := integral_mixing_drift_pair_le hMC α hα hg hg_meas hMix θ₀ hstar hσ1 hτ s1 t
    τMix hτMix (Nat.sub_le t _) (by omega) (by omega) le_rfl hs1_mem (-1) (by norm_num)
  have hT3_pack := int_meanOp_drift_inner_le (P := P) (π := π) (θ₀ := θ₀) hMC.adapted α hα hg
    hg_meas hstar hτ τMix s2 s1 t τMax t (by omega) (Nat.sub_le t _) (by omega) (by omega) ht_mem
    (-1) (by norm_num)
  have hT3_int : Integrable T3 P := hT3_pack.1.congr (Eventually.of_forall fun ω => by
    simp only [T3]; rw [← neg_sub, inner_neg_left, neg_one_mul, neg_neg])
  have hT4_pack := integral_mixing_drift_pair_le hMC α hα hg hg_meas hMix θ₀ hstar hσ1 hτ s2 t
    (τMix + τMax) (by omega) (by omega) (by omega) (by omega) (by omega) hs2_mem 1 (by norm_num)
  have hT5_pack := int_op_drift_inner_le (P := P) (θ₀ := θ₀) hMC.adapted α hα hg hg_meas hstar hτ
    τMix s2 d t τMix t d (by omega) (Nat.sub_le t _) (by omega) (by omega) ht_mem 1 (by norm_num)
  have hT5_int : Integrable T5 P := by simpa only [T5, one_mul] using hT5_pack.1
  have h45 := hT4_pack.1.add hT5_int
  have h345 := hT3_int.add h45
  have h2345 := hT2_pack.1.add h345
  have h12345 := hT1_int.add h2345
  have hm := (integral_mono
    (integrable_tvJ3 (P := P) hMC.adapted α hg hg_meas θ₀ θStar τ t).neg
    (hDbar_int.add h12345) fun ω => by
      simp only [Pi.neg_apply, Pi.add_apply]
      have hsplit : -tvDelayError α g θ₀ τ (fun k => o k ω) t =
          (g (θ s1 ω) (o t ω) - g (θ t ω) (o t ω)) + (meanOp g π (θ s1 ω) - g (θ s1 ω) (o t ω)) +
            (meanOp g π (θ s2 ω) - meanOp g π (θ s1 ω)) +
            (g (θ s2 ω) (o d ω) - meanOp g π (θ s2 ω)) +
            (g (θ d ω) (o d ω) - g (θ s2 ω) (o d ω)) := by
        simp only [tvDelayError_def, d]; abel
      rw [tvJ3_def, ← inner_neg_left, inner_add_right, inner_smul_right]
      change ⟪-tvDelayError α g θ₀ τ (fun k => o k ω) t, θ t ω - θStar⟫_ℝ + Dbar ω ≤ _
      rw [hsplit]; simp only [inner_add_left]
      dsimp [T1, T2, T3, T4, T5]
      rw [hs1_add, hs2_add, ← neg_sub (g (θ s1 ω) (o t ω)) (meanOp g π (θ s1 ω)), inner_neg_left]
      linarith).trans_eq (by
    rw [integral_add' hDbar_int h12345, integral_add' hT1_int h2345,
      integral_add' hT2_pack.1 h345, integral_add' hT3_int h45,
      integral_add' hT4_pack.1 hT5_int])
  have hDbar_le : ∫ ω, Dbar ω ∂P ≤ 8 * α * L ^ 2 * r2 + 12 * α * L ^ 2 * σ ^ 2 := by
    have hint1 := (integrable_tvJ2 (P := P) hMC.adapted α hg hg_meas θ₀ τ t).const_mul (α / 4)
    have hint2 := (hdist_t.const_mul (4 * L ^ 2)).const_mul α
    have hint3 : Integrable (fun _ : Ω => α * (6 * L ^ 2 * σ ^ 2)) P := integrable_const _
    have hmd := integral_mono_add hDbar_int hint1 (hint2.add hint3) fun ω => by
      have hcs : ⟪-tvDelayError α g θ₀ τ (fun k => o k ω) t, g (θ t ω) (o t ω)⟫_ℝ ≤
          ‖tvDelayError α g θ₀ τ (fun k => o k ω) t‖ * ‖g (θ t ω) (o t ω)‖ := by
        simpa [norm_neg] using (le_abs_self _).trans
          (abs_real_inner_le_norm (-tvDelayError α g θ₀ τ (fun k => o k ω) t) (g (θ t ω) (o t ω)))
      have hy := young_weighted (a := ‖tvDelayError α g θ₀ τ (fun k => o k ω) t‖)
        (b := ‖g (θ t ω) (o t ω)‖) (c := (1 / 2 : ℝ)) (by norm_num)
      have hg_b := norm_op_sq_le_sub hg hstar (θ t ω) (o t ω)
      rw [tvJ2_def]; dsimp [Dbar]; nlinarith
    rw [integral_add' hint2 hint3, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, one_mul] at hmd
    have hJ2 := mul_le_mul_of_nonneg_left
      (expect_tvJ2_le (P := P) (θ₀ := θ₀) hMC.adapted α hg hg_meas hstar hτ τMix t)
      (by positivity : 0 ≤ α / 4)
    have hrt := mul_le_mul_of_nonneg_left
      (tvWindowSup_le P α g θ₀ θStar τ o τMax τMix t t ht_mem)
      (by positivity : 0 ≤ α * (4 * L ^ 2))
    dsimp only [Dbar, θ, r2] at *
    rw [integral_const_mul]
    linarith
  have hT1_le : ∫ ω, T1 ω ∂P ≤
      2 * α * (τMix : ℝ) * L ^ 2 * r2 + (3 / 2) * α * (τMix : ℝ) * L ^ 2 * σ ^ 2 := by
    have heq : (fun ω => T1 ω) = (fun ω => (-1 : ℝ) * ⟪g (θ t ω) (o t ω) - g (θ s1 ω) (o t ω),
        θ t ω - θStar⟫_ℝ) := funext fun ω => by
      simp only [T1]; rw [← neg_sub, inner_neg_left, neg_one_mul]
    rw [heq]; exact hT1_pack.2
  have hT3_le : ∫ ω, T3 ω ∂P ≤
      2 * α * (τMax : ℝ) * L ^ 2 * r2 + (3 / 2) * α * (τMax : ℝ) * L ^ 2 * σ ^ 2 := by
    have heq : (fun ω => T3 ω) = (fun ω => (-1 : ℝ) * ⟪meanOp g π (θ s1 ω) - meanOp g π (θ s2 ω),
        θ t ω - θStar⟫_ℝ) := funext fun ω => by
      simp only [T3]; rw [← neg_sub, inner_neg_left, neg_one_mul]
    rw [heq]; exact hT3_pack.2
  have hT5_le : ∫ ω, T5 ω ∂P ≤
      2 * α * (τMix : ℝ) * L ^ 2 * r2 + (3 / 2) * α * (τMix : ℝ) * L ^ 2 * σ ^ 2 := by
    simpa only [T5, one_mul] using hT5_pack.2
  have hT2_le := hT2_pack.2
  have hT4_le := hT4_pack.2
  push_cast at hT4_le
  have hτMix_r : (1 : ℝ) ≤ (τMix : ℝ) := Nat.one_le_cast.mpr hτMix
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  have hτMax_r : (0 : ℝ) ≤ (τMax : ℝ) := Nat.cast_nonneg τMax
  have hr_mono := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show 12 + 22 * (τMix : ℝ) + 11 * (τMax : ℝ) ≤
      40 * ((τMix : ℝ) + (τMax : ℝ)) by linarith) (by positivity : 0 ≤ α * L ^ 2)) hr2_nonneg
  have hs_mono := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show 14 + 25 * (τMix : ℝ) + (25 / 2) * (τMax : ℝ) ≤
      40 * ((τMix : ℝ) + (τMax : ℝ)) by linarith) (by positivity : 0 ≤ α * L ^ 2)) (sq_nonneg σ)
  have hLscale1 : α * (2 * r2 + σ ^ 2) ≤ α * L ^ 2 * (2 * r2 + σ ^ 2) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hα.le hL2) (by positivity [hr2_nonneg])
  simp only [Pi.neg_apply] at hm
  dsimp only [θ, r2] at hm hDbar_le hT1_le hT3_le hT5_le hr_mono hs_mono hLscale1
  linarith

end Lemma2

end Papers.arxiv_2402_11800
