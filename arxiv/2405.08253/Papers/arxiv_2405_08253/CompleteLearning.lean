module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Adelman, Cagla Keceli, Alba V.
   Olivares-Nadal, "Thompson Sampling for Infinite-Horizon Discounted Decision Processes",
   arXiv:2405.08253 (v1), https://arxiv.org/abs/2405.08253. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08253.PosteriorErrorBound
public import Papers.arxiv_2405_08253.RegretDecomposition

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Exponential Residual Regret Decay, Complete Learning, and Probabilistic Residual Regret

This module formalizes Section 5 (Proposition 5.3) and Section 6 (Complete Learning,
probabilistic residual regret, and Corollary 6.2) of `arXiv:2405.08253v4` under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2405.08253».proposition1`,
  `Papers.«arxiv-2405.08253».vanishingExpectedResidualRegret_thompsonPolicy`,
  `Papers.«arxiv-2405.08253».isAsymptoticallyDiscountOptimal_thompsonPolicy`: exponential expected
  residual regret decay and asymptotic discount optimality of Thompson sampling.
* `Papers.«arxiv-2405.08253».HasLimitPosterior`,
  `Papers.«arxiv-2405.08253».contradictionLemma`,
  `Papers.«arxiv-2405.08253».completeLearning_of_hasLimitPosterior`,
  `Papers.«arxiv-2405.08253».completeLearning`,
  `Papers.«arxiv-2405.08253».hasLimitPosterior_of_isUniformlyIdentifiable`: conditional and
  unconditional almost-sure complete learning (`π_t(θ | H_t) → 1`).
* `Papers.«arxiv-2405.08253».probResidualRegret`, `Papers.«arxiv-2405.08253».hybridPolicy`,
  `Papers.«arxiv-2405.08253».probResidualRegret_tendsto_zero_of_hasLimit`,
  `Papers.«arxiv-2405.08253».probResidualRegret_tendsto_zero`: probabilistic residual regret, its
  three equivalent representations, and conditional/unconditional almost-sure convergence to `0`.
* `Papers.«arxiv-2405.08253».exists_nondegenerate_completeLearning_witness`: joint non-vacuity
  witness on `Bool`.

## Source correspondence

* `TS_DIH_20260921_noformat.tex` (`arXiv:2405.08253v4`):
  Section 5 (Proposition 5.3), Section 6.1 (Assumption 3, Lemma 6.1, Theorem 1), Section 6.2
  (probabilistic residual regret, Assumption 4, Corollary 6.2), and Section 3 (residual regret
  identities).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2405_08253

private lemma integrable_bd {α : Type*} [MeasurableSpace α] {Q : Measure α}
    [IsFiniteMeasure Q] {f : α → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    Integrable f Q :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

private lemma integral_const_prob {α : Type*} [MeasurableSpace α] (Q : Measure α)
    [IsProbabilityMeasure Q] (c : ℝ) : ∫ _, c ∂Q = c := by
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma tendsto_exp_neg_mul_nat {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦ Real.exp (-b * (n : ℝ))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hb))

private lemma ae_tendsto_zero_of_integral_exp_bound {α : Type*} [MeasurableSpace α]
    {Q : Measure α} (f : ℕ → α → ℝ) (hf_meas : ∀ t, Measurable (f t))
    (hf_nn : ∀ t x, 0 ≤ f t x) (hf_int : ∀ t, Integrable (f t) Q)
    {C b : ℝ} (hb : 0 < b) (hbd : ∀ t, ∫ x, f t x ∂Q ≤ C * Real.exp (-b * (t : ℝ))) :
    ∀ᵐ x ∂Q, Tendsto (fun t ↦ f t x) atTop (𝓝 0) := by
  let g (t : ℕ) (x : α) : ℝ≥0∞ := ENNReal.ofReal (f t x)
  have hg_meas (t : ℕ) : Measurable (g t) := ENNReal.measurable_ofReal.comp (hf_meas t)
  have hsum_exp : Summable (fun t : ℕ ↦ max C 0 * Real.exp (-b * (t : ℝ))) := by
    have hlt : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)
    have hgeom := (summable_geometric_of_lt_one (Real.exp_pos (-b)).le hlt).mul_left (max C 0)
    refine hgeom.congr fun t ↦ ?_
    rw [← Real.exp_nat_mul, mul_comm (t : ℝ) (-b)]
  have hlint_lt_top : ∫⁻ x, ∑' t : ℕ, g t x ∂Q < ∞ := by
    rw [lintegral_tsum fun t ↦ (hg_meas t).aemeasurable]
    have hterm (t : ℕ) :
        ∫⁻ x, g t x ∂Q ≤ ENNReal.ofReal (max C 0 * Real.exp (-b * (t : ℝ))) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hf_int t) (ae_of_all _ (hf_nn t))]
      exact ENNReal.ofReal_le_ofReal ((hbd t).trans
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le))
    calc ∑' t : ℕ, ∫⁻ x, g t x ∂Q
        ≤ ∑' t : ℕ, ENNReal.ofReal (max C 0 * Real.exp (-b * (t : ℝ))) :=
          Summable.tsum_le_tsum hterm CompleteLattice.summable CompleteLattice.summable
      _ = ENNReal.ofReal (∑' t : ℕ, max C 0 * Real.exp (-b * (t : ℝ))) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun t ↦ mul_nonneg (le_max_right C 0) (Real.exp_pos _).le) hsum_exp).symm
      _ < ∞ := ENNReal.ofReal_lt_top
  have hae_lt : ∀ᵐ x ∂Q, ∑' t : ℕ, g t x < ∞ :=
    ae_lt_top (Measurable.tsum hg_meas) hlint_lt_top.ne
  filter_upwards [hae_lt] with x hx
  let u (t : ℕ) : ℝ≥0 := ⟨f t x, hf_nn t x⟩
  have hsum_u : Summable u := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    have heq : (fun t ↦ (u t : ℝ≥0∞)) = fun t ↦ g t x := by
      ext t; exact (ENNReal.ofReal_eq_coe_nnreal (hf_nn t x)).symm
    rw [heq]; exact hx.ne
  have hsum_r : Summable (fun t ↦ f t x) := NNReal.summable_coe.mpr hsum_u
  exact hsum_r.tendsto_atTop_zero

section MainBody

variable {𝒳 𝒰 P : Type*}
  [TopologicalSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  [TopologicalSpace 𝒰] [MeasurableSpace 𝒰] [BorelSpace 𝒰] [StandardBorelSpace 𝒰]
  [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P] [Nonempty P]
  (M : ParametricMDP 𝒳 𝒰 P)

/-! ### Section 6.3: Exponential Decay of Expected Residual Regret (`Proposition 1`) -/

section Proposition1

/-- Exponential decay of expected residual regret under Thompson sampling with respect to any
uniform bound `B` on `|M.expectedReward γ x u|`. -/
theorem expectedResidualRegret_thompsonPolicy_le_of_bound (π₀ : Kernel 𝒳 P) [IsMarkovKernel π₀]
    {β B : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (hB0 : 0 ≤ B)
    (hB : ∀ γ x u, |M.expectedReward γ x u| ≤ B) {θ : P} (h_id : M.IsUniformlyIdentifiable θ)
    (x₀ : 𝒳) (hπ₀ : 0 < (π₀ x₀).real {θ}) :
    ∃ a_θ > 0, ∃ b_θ > 0, ∀ n : ℕ,
      expectedResidualRegret M (bayesPosterior M π₀) (thompsonPolicy M hopt) θ β ν x₀ n ≤
        2 * B * (1 + β) * a_θ * Real.exp (-b_θ * (n : ℝ)) / (1 - β) ^ 2 := by
  let π := bayesPosterior M π₀
  let τ := thompsonPolicy M hopt
  let Q := trajMeasure M π τ θ x₀
  obtain ⟨a_θ, ha_θ, b_θ, hb_θ, hprob⟩ := kim_paramVar_ne_prob_bound M π₀ hopt h_id x₀ hπ₀
  refine ⟨a_θ, ha_θ, b_θ, hb_θ, fun n ↦ ?_⟩
  let d (t : ℕ) : ℝ := -∫ ω, M.tdError θ β ν (stateVar t ω) (controlVar t ω) ∂Q
  let C_n : ℝ := 2 * B * ((1 + β) / (1 - β)) * a_θ * Real.exp (-b_θ * (n : ℝ))
  have hd_nn (t : ℕ) : 0 ≤ d t := by
    have hle := integral_mono_ae
      ((integrable_const (2 * M.rewardBound / (1 - β))).mono'
        ((measurable_tdError M θ β (hopt.ν_measurable θ)).comp
          ((measurable_stateVar t).prodMk (measurable_controlVar t))).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ by
          rw [Real.norm_eq_abs]; exact abs_tdError_le M hβ0 hβ1 hopt θ _ _))
      (integrable_const 0) (ae_tdError_nonpos M π τ hopt θ x₀ t)
    rw [integral_const, smul_zero] at hle
    exact neg_nonneg.mpr hle
  have hd_le (t : ℕ) :
      d t ≤ 2 * B * ((1 + β) / (1 - β)) * (a_θ * Real.exp (-b_θ * (t : ℝ))) := by
    have htd := neg_integral_tdError_stationaryOptimal_le M π hβ0 hβ1 hopt hB0 hB θ x₀ t
    rw [← thompsonPolicy_def M hopt] at htd
    refine htd.trans (mul_le_mul_of_nonneg_left (hprob t) ?_)
    exact mul_nonneg (mul_nonneg zero_le_two hB0)
      (div_nonneg (by linarith : 0 ≤ 1 + β) (sub_pos.mpr hβ1).le)
  have hd_tail (k : ℕ) : d (k + n) ≤ C_n := by
    have hexp : Real.exp (-b_θ * ((k + n : ℕ) : ℝ)) ≤ Real.exp (-b_θ * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by
        have hk : (n : ℝ) ≤ ((k + n : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_add_left n k)
        nlinarith)
    refine (hd_le (k + n)).trans ?_
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp ha_θ.le)
      (mul_nonneg (mul_nonneg zero_le_two hB0)
        (div_nonneg (by linarith : 0 ≤ 1 + β) (sub_pos.mpr hβ1).le))
    simpa [C_n, mul_assoc] using hmul
  have hsum_d : Summable (fun k : ℕ ↦ β ^ k * d (k + n)) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg hβ0 k) (hd_nn _))
      (fun k ↦ mul_le_mul_of_nonneg_left (hd_tail k) (pow_nonneg hβ0 k))
      ((summable_geometric_of_lt_one hβ0 hβ1).mul_right C_n)
  have hrep : expectedResidualRegret M π τ θ β ν x₀ n = ∑' k : ℕ, β ^ k * d (k + n) := by
    rw [expectedResidualRegret_eq_neg_tsum_tdError M π τ hβ0 hβ1 hopt θ x₀ n, ← tsum_neg]
    exact tsum_congr fun k ↦ by dsimp only [d]; ring
  have h1β : 1 - β ≠ 0 := (sub_pos.mpr hβ1).ne'
  calc expectedResidualRegret M π τ θ β ν x₀ n
      = ∑' k : ℕ, β ^ k * d (k + n) := hrep
    _ ≤ ∑' k : ℕ, β ^ k * C_n :=
        hsum_d.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left (hd_tail k) (pow_nonneg hβ0 k))
          ((summable_geometric_of_lt_one hβ0 hβ1).mul_right C_n)
    _ = (1 - β)⁻¹ * C_n := by rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]
    _ = 2 * B * (1 + β) * a_θ * Real.exp (-b_θ * (n : ℝ)) / (1 - β) ^ 2 := by
        dsimp only [C_n]; field_simp [h1β]

/-- Exponential decay of expected residual regret under uniform identifiability and positive prior
weight `0 < (π₀ x₀).real {θ}`. -/
theorem proposition1 (π₀ : Kernel 𝒳 P) [IsMarkovKernel π₀]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) {θ : P} (h_id : M.IsUniformlyIdentifiable θ)
    (x₀ : 𝒳) (hπ₀ : 0 < (π₀ x₀).real {θ}) :
    ∃ a_θ > 0, ∃ b_θ > 0, ∀ n : ℕ,
      expectedResidualRegret M (bayesPosterior M π₀) (thompsonPolicy M hopt) θ β ν x₀ n ≤
        2 * M.rewardBound * (1 + β) * a_θ * Real.exp (-b_θ * (n : ℝ)) / (1 - β) ^ 2 :=
  expectedResidualRegret_thompsonPolicy_le_of_bound M π₀ hβ0 hβ1 hopt
    M.rewardBound_nonneg M.abs_expectedReward_le_rewardBound h_id x₀ hπ₀

/-- Pointwise vanishing of expected residual regret for Thompson sampling at an initial state `x₀`
with positive prior weight on `θ`. -/
theorem tendsto_expectedResidualRegret_thompsonPolicy_zero (π₀ : Kernel 𝒳 P) [IsMarkovKernel π₀]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) {θ : P} (h_id : M.IsUniformlyIdentifiable θ)
    (x₀ : 𝒳) (hπ₀ : 0 < (π₀ x₀).real {θ}) :
    Tendsto (expectedResidualRegret M (bayesPosterior M π₀) (thompsonPolicy M hopt) θ β ν x₀)
      atTop (𝓝 0) := by
  obtain ⟨a_θ, _, b_θ, hb_θ, hbd⟩ := proposition1 M π₀ hβ0 hβ1 hopt h_id x₀ hπ₀
  let C : ℝ := 2 * M.rewardBound * (1 + β) * a_θ / (1 - β) ^ 2
  have hlim : Tendsto (fun n : ℕ ↦ C * Real.exp (-b_θ * (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_exp_neg_mul_nat hb_θ).const_mul C
  refine squeeze_zero
    (fun n ↦ expectedResidualRegret_nonneg M (bayesPosterior M π₀) (thompsonPolicy M hopt)
      θ hβ0 hβ1 hopt x₀ n)
    (fun n ↦ (hbd n).trans_eq (by dsimp only [C]; ring)) hlim

/-- Under uniform identifiability and everywhere-positive prior weight on `θ`, Thompson sampling
has vanishing expected residual regret. -/
theorem vanishingExpectedResidualRegret_thompsonPolicy (π₀ : Kernel 𝒳 P) [IsMarkovKernel π₀]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) {θ : P} (h_id : M.IsUniformlyIdentifiable θ)
    (hπ₀ : ∀ x₀ : 𝒳, 0 < (π₀ x₀).real {θ}) :
    VanishingExpectedResidualRegret M (bayesPosterior M π₀) (thompsonPolicy M hopt) θ β ν := by
  rw [vanishingExpectedResidualRegret_def]
  exact fun x₀ ↦ tendsto_expectedResidualRegret_thompsonPolicy_zero M π₀ hβ0 hβ1 hopt h_id x₀
    (hπ₀ x₀)

/-- Under uniform identifiability and everywhere-positive prior weight on `θ`, Thompson sampling
is `θ`-asymptotically discount optimal (ADO). -/
theorem isAsymptoticallyDiscountOptimal_thompsonPolicy (π₀ : Kernel 𝒳 P) [IsMarkovKernel π₀]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) {θ : P} (h_id : M.IsUniformlyIdentifiable θ)
    (hπ₀ : ∀ x₀ : 𝒳, 0 < (π₀ x₀).real {θ}) :
    IsAsymptoticallyDiscountOptimal M (bayesPosterior M π₀) (thompsonPolicy M hopt) θ β ν :=
  (isAsymptoticallyDiscountOptimal_iff_vanishingExpectedResidualRegret M
    (bayesPosterior M π₀) (thompsonPolicy M hopt) hβ0 hβ1 hopt θ).mpr
    (vanishingExpectedResidualRegret_thompsonPolicy M π₀ hβ0 hβ1 hopt h_id hπ₀)

end Proposition1

/-! ### Section 7.1: Complete Learning -/

section CompleteLearning

/-- Almost-sure convergence hypothesis asserting that `\pi_t(\theta \mid H_t)` admits a limit
under `trajMeasure M π μ θ x₀`. -/
def HasLimitPosterior (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P) (x₀ : 𝒳) : Prop :=
  ∀ᵐ ω ∂trajMeasure M π μ θ x₀,
    ∃ L : ℝ, Tendsto (fun t ↦ (π.kernel t (historyProj t ω)).real {θ}) atTop (𝓝 L)

/-- Definitional characterization of `HasLimitPosterior`. -/
theorem hasLimitPosterior_def (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P) (x₀ : 𝒳) :
    HasLimitPosterior M π μ θ x₀ ↔
      ∀ᵐ ω ∂trajMeasure M π μ θ x₀,
        ∃ L : ℝ, Tendsto (fun t ↦ (π.kernel t (historyProj t ω)).real {θ}) atTop (𝓝 L) := by
  rfl

/-- General countable-union characterization for positive measure of
`{x | ∃ L < 1, f t x → L}`. -/
theorem measureReal_exists_limit_lt_one_pos_iff {α : Type*} [MeasurableSpace α]
    (Q : Measure α) [IsFiniteMeasure Q] (f : ℕ → α → ℝ) :
    0 < Q.real {x | ∃ L < 1, Tendsto (fun t ↦ f t x) atTop (𝓝 L)} ↔
      ∃ n : ℕ, 1 ≤ n ∧
        0 < Q.real {x | ∃ L < 1 - 1 / (n : ℝ), Tendsto (fun t ↦ f t x) atTop (𝓝 L)} := by
  let S : Set α := {x | ∃ L < 1, Tendsto (fun t ↦ f t x) atTop (𝓝 L)}
  let A (n : ℕ) : Set α := {x | ∃ L < 1 - 1 / (n : ℝ), Tendsto (fun t ↦ f t x) atTop (𝓝 L)}
  have hsub (n : ℕ) (hn : 1 ≤ n) : A n ⊆ S := by
    rintro x ⟨L, hL, hlim⟩
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact ⟨L, by linarith [one_div_pos.mpr hnpos], hlim⟩
  have hunion : S = ⋃ k : ℕ, A (k + 1) := by
    ext x
    constructor
    · rintro ⟨L, hL, hlim⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hL)
      refine Set.mem_iUnion.mpr ⟨k, L, ?_, hlim⟩
      linarith [show 1 / ((k + 1 : ℕ) : ℝ) < 1 - L by
        simpa [Nat.cast_add, Nat.cast_one] using hk]
    · intro hx
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
      exact hsub (k + 1) (Nat.succ_pos k) hxk
  constructor
  · intro hS_pos
    by_contra hnone
    push Not at hnone
    have hzero (k : ℕ) : Q (A (k + 1)) = 0 := by
      have h0 : Q.real (A (k + 1)) ≤ 0 := hnone (k + 1) (Nat.succ_pos k)
      have hle0 : Q.real (A (k + 1)) = 0 := le_antisymm h0 measureReal_nonneg
      rw [measureReal_def] at hle0
      rcases (ENNReal.toReal_eq_zero_iff (Q (A (k + 1)))).mp hle0 with hq0 | htop
      · exact hq0
      · exact ((measure_lt_top Q (A (k + 1))).ne htop).elim
    have hQS : Q S = 0 := by
      rw [hunion]
      exact measure_iUnion_null hzero
    have hQS_real : Q.real S = 0 := by simp [measureReal_def, hQS]
    linarith
  · rintro ⟨n, hn, hA_pos⟩
    exact hA_pos.trans_le (measureReal_mono (hsub n hn))

/-- Positive-measure equivalence characterizing when the posterior limit is below `1` with positive
probability. -/
theorem contradictionLemma_iff (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P) (x₀ : 𝒳) :
    0 < (trajMeasure M π μ θ x₀).real
        {ω | ∃ L < 1, Tendsto (fun t ↦ (π.kernel t (historyProj t ω)).real {θ}) atTop (𝓝 L)} ↔
      ∃ n : ℕ, 1 ≤ n ∧ 0 < (trajMeasure M π μ θ x₀).real
        {ω | ∃ L < 1 - 1 / (n : ℝ),
          Tendsto (fun t ↦ (π.kernel t (historyProj t ω)).real {θ}) atTop (𝓝 L)} :=
  measureReal_exists_limit_lt_one_pos_iff (trajMeasure M π μ θ x₀)
    (fun t ω ↦ (π.kernel t (historyProj t ω)).real {θ})

/-- If the posterior limit is strictly below `1` almost surely, then for some `n ≥ 1` the event
`{lim < 1 - 1 / n}` has strictly positive probability. -/
theorem contradictionLemma (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P) (x₀ : 𝒳)
    (hlt : ∀ᵐ ω ∂trajMeasure M π μ θ x₀,
      ∃ L < 1, Tendsto (fun t ↦ (π.kernel t (historyProj t ω)).real {θ}) atTop (𝓝 L)) :
    ∃ n : ℕ, 1 ≤ n ∧ 0 < (trajMeasure M π μ θ x₀).real
      {ω | ∃ L < 1 - 1 / (n : ℝ),
        Tendsto (fun t ↦ (π.kernel t (historyProj t ω)).real {θ}) atTop (𝓝 L)} := by
  let Q := trajMeasure M π μ θ x₀
  let S : Set (SampleSpace 𝒳 𝒰 P M.Rset) :=
    {ω | ∃ L < 1, Tendsto (fun t ↦ (π.kernel t (historyProj t ω)).real {θ}) atTop (𝓝 L)}
  have hQ_compl : Q Sᶜ = 0 := ae_iff.mp hlt
  have hQ_pos : 0 < Q S := by
    by_contra h0
    have hQS0 : Q S = 0 := le_antisymm (not_lt.mp h0) bot_le
    have huniv : Q Set.univ ≤ Q S + Q Sᶜ := by
      rw [← Set.union_compl_self S]
      exact measure_union_le S Sᶜ
    rw [measure_univ, hQS0, hQ_compl, add_zero] at huniv
    exact one_ne_zero (le_antisymm huniv bot_le)
  have hS_pos : 0 < Q.real S := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hQ_pos.ne' (measure_lt_top Q S).ne
  exact (contradictionLemma_iff M π μ θ x₀).mp hS_pos

/-- Almost-sure posterior convergence (`\pi_t(\theta \mid H_t) → 1`) under uniform
identifiability, positive prior `0 < (π₀ x₀).real {θ}`, and `HasLimitPosterior`. -/
theorem completeLearning_of_hasLimitPosterior (π₀ : Kernel 𝒳 P) [IsMarkovKernel π₀]
    {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt)
    {θ : P} (h_id : M.IsUniformlyIdentifiable θ) (x₀ : 𝒳) (hπ₀ : 0 < (π₀ x₀).real {θ})
    (hlim : HasLimitPosterior M (bayesPosterior M π₀) (thompsonPolicy M hopt) θ x₀) :
    ∀ᵐ ω ∂trajMeasure M (bayesPosterior M π₀) (thompsonPolicy M hopt) θ x₀,
      Tendsto (fun t ↦ ((bayesPosterior M π₀).kernel t (historyProj t ω)).real {θ})
        atTop (𝓝 1) := by
  let π := bayesPosterior M π₀
  let τ := thompsonPolicy M hopt
  let Q := trajMeasure M π τ θ x₀
  let p (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) : ℝ := (π.kernel t (historyProj t ω)).real {θ}
  have hp_meas (t : ℕ) : Measurable (p t) := by
    simp_rw [p, measureReal_def]
    exact ENNReal.measurable_toReal.comp
      ((Kernel.measurable_coe (π.kernel t) (measurableSet_singleton θ)).comp
        (measurable_historyProj t))
  have hp_nn (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) : 0 ≤ p t ω := measureReal_nonneg
  have hp_le (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) : p t ω ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hp_int (t : ℕ) : Integrable (p t) Q :=
    integrable_bd (hp_meas t) 1 fun ω ↦ by
      rw [abs_of_nonneg (hp_nn t ω)]; exact hp_le t ω
  obtain ⟨a_θ, _, b_θ, hb_θ, hkim⟩ := kim_posterior_error_bound M π₀ hopt h_id x₀ hπ₀
  have hint_tend : Tendsto (fun t ↦ ∫ ω, p t ω ∂Q) atTop (𝓝 1) := by
    have hsub_tend : Tendsto (fun t ↦ 1 - ∫ ω, p t ω ∂Q) atTop (𝓝 0) := by
      have hsub_nn (t : ℕ) : 0 ≤ 1 - ∫ ω, p t ω ∂Q := by
        rw [← integral_const_prob Q 1, ← integral_sub (integrable_const 1) (hp_int t)]
        exact integral_nonneg fun ω ↦ sub_nonneg.mpr (hp_le t ω)
      have hsub_le (t : ℕ) : 1 - ∫ ω, p t ω ∂Q ≤ a_θ * Real.exp (-b_θ * (t : ℝ)) := by
        rw [← integral_const_prob Q 1, ← integral_sub (integrable_const 1) (hp_int t)]
        exact hkim t
      exact squeeze_zero hsub_nn hsub_le (by
        simpa only [mul_zero] using (tendsto_exp_neg_mul_nat hb_θ).const_mul a_θ)
    simpa only [sub_sub_cancel, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub hsub_tend
  let L : SampleSpace 𝒳 𝒰 P M.Rset → ℝ := fun ω ↦ Filter.limUnder atTop (fun t ↦ p t ω)
  have hL_tend : ∀ᵐ ω ∂Q, Tendsto (fun t ↦ p t ω) atTop (𝓝 (L ω)) :=
    ((hasLimitPosterior_def M π τ θ x₀).mp hlim).mono fun ω ⟨l, hl⟩ ↦ by
      rw [show L ω = l from hl.limUnder_eq]; exact hl
  have hL_dct : Tendsto (fun t ↦ ∫ ω, p t ω ∂Q) atTop (𝓝 (∫ ω, L ω ∂Q)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun t ↦ (hp_meas t).aestronglyMeasurable) (integrable_const 1)
      (fun t ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hp_nn t ω)]; exact hp_le t ω)
      hL_tend
  have hL_int_eq : ∫ ω, L ω ∂Q = 1 := tendsto_nhds_unique hL_dct hint_tend
  have hL_le : ∀ᵐ ω ∂Q, L ω ≤ 1 :=
    hL_tend.mono fun ω hω ↦ le_of_tendsto hω (Eventually.of_forall fun t ↦ hp_le t ω)
  have hL_nn : ∀ᵐ ω ∂Q, 0 ≤ L ω :=
    hL_tend.mono fun ω hω ↦ ge_of_tendsto hω (Eventually.of_forall fun t ↦ hp_nn t ω)
  have hL_aesm : AEStronglyMeasurable L Q :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun t ↦ (hp_meas t).aestronglyMeasurable) hL_tend
  let L₁ : SampleSpace 𝒳 𝒰 P M.Rset → ℝ := fun ω ↦ min (max (hL_aesm.mk L ω) 0) 1
  have hL₁_meas : Measurable L₁ :=
    ((hL_aesm.stronglyMeasurable_mk.measurable.max measurable_const).min measurable_const)
  have hL₁_ae : L =ᵐ[Q] L₁ := by
    filter_upwards [hL_aesm.ae_eq_mk, hL_nn, hL_le] with ω hmk h0 h1
    dsimp only [L₁]
    rw [← hmk, max_eq_left h0, min_eq_left h1]
  have hL₁_le (ω : SampleSpace 𝒳 𝒰 P M.Rset) : L₁ ω ≤ 1 := min_le_right _ _
  have hL₁_nn (ω : SampleSpace 𝒳 𝒰 P M.Rset) : 0 ≤ L₁ ω :=
    le_min (le_max_right _ _) zero_le_one
  have hL₁_int_eq : ∫ ω, L₁ ω ∂Q = 1 := (integral_congr_ae hL₁_ae).symm.trans hL_int_eq
  by_contra hnot
  let S : Set (SampleSpace 𝒳 𝒰 P M.Rset) := {ω | ∃ l < 1, Tendsto (fun t ↦ p t ω) atTop (𝓝 l)}
  have hS_pos : 0 < Q.real S := by
    have hsub_null : Q {ω | ¬ Tendsto (fun t ↦ p t ω) atTop (𝓝 1)} ≤ Q S := by
      have hbad : {ω | ¬ Tendsto (fun t ↦ p t ω) atTop (𝓝 1)} ⊆
          S ∪ {ω | ¬ (Tendsto (fun t ↦ p t ω) atTop (𝓝 (L ω)) ∧ L ω ≤ 1)} := by
        intro ω hω
        by_cases hgood : Tendsto (fun t ↦ p t ω) atTop (𝓝 (L ω)) ∧ L ω ≤ 1
        · left
          refine ⟨L ω, lt_of_le_of_ne hgood.2 ?_, hgood.1⟩
          intro h1
          exact hω (h1 ▸ hgood.1)
        · right; exact hgood
      have hnull : Q {ω | ¬ (Tendsto (fun t ↦ p t ω) atTop (𝓝 (L ω)) ∧ L ω ≤ 1)} = 0 :=
        ae_iff.mp (hL_tend.and hL_le)
      calc Q {ω | ¬ Tendsto (fun t ↦ p t ω) atTop (𝓝 1)}
          ≤ Q (S ∪ {ω | ¬ (Tendsto (fun t ↦ p t ω) atTop (𝓝 (L ω)) ∧ L ω ≤ 1)}) :=
            measure_mono hbad
        _ ≤ Q S + Q {ω | ¬ (Tendsto (fun t ↦ p t ω) atTop (𝓝 (L ω)) ∧ L ω ≤ 1)} :=
            measure_union_le _ _
        _ = Q S := by rw [hnull, add_zero]
    have hnot0 : Q {ω | ¬ Tendsto (fun t ↦ p t ω) atTop (𝓝 1)} ≠ 0 :=
      fun h0 ↦ hnot (ae_iff.mpr h0)
    have hQS_pos : 0 < Q S := lt_of_lt_of_le (pos_iff_ne_zero.mpr hnot0) hsub_null
    rw [measureReal_def]
    exact ENNReal.toReal_pos hQS_pos.ne' (measure_lt_top Q S).ne
  obtain ⟨n, hn, hAn_pos⟩ := (contradictionLemma_iff M π τ θ x₀).mp hS_pos
  let A_n : Set (SampleSpace 𝒳 𝒰 P M.Rset) :=
    {ω | ∃ l < 1 - 1 / (n : ℝ), Tendsto (fun t ↦ p t ω) atTop (𝓝 l)}
  let B_n : Set (SampleSpace 𝒳 𝒰 P M.Rset) := {ω | L₁ ω < 1 - 1 / (n : ℝ)}
  have hB_meas : MeasurableSet B_n := measurableSet_lt hL₁_meas measurable_const
  have hAB_ae : A_n =ᵐ[Q] B_n := by
    have hae : ∀ᵐ ω ∂Q, Tendsto (fun t ↦ p t ω) atTop (𝓝 (L₁ ω)) := by
      filter_upwards [hL_tend, hL₁_ae] with ω hω heq
      rwa [← heq]
    filter_upwards [hae] with ω hω
    refine ⟨fun hx ↦ ?_, fun hx ↦ ⟨L₁ ω, hx, hω⟩⟩
    rcases hx with ⟨l, hl, hlim'⟩
    have heq : L₁ ω = l := tendsto_nhds_unique hω hlim'
    change L₁ ω < 1 - 1 / (n : ℝ)
    rwa [heq]
  have hB_pos : 0 < Q.real B_n := by
    rw [measureReal_def, ← measure_congr hAB_ae]
    exact hAn_pos
  have hpt (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
      L₁ ω ≤ (1 - 1 / (n : ℝ)) * B_n.indicator (1 : SampleSpace 𝒳 𝒰 P M.Rset → ℝ) ω +
        B_nᶜ.indicator (1 : SampleSpace 𝒳 𝒰 P M.Rset → ℝ) ω := by
    by_cases hm : ω ∈ B_n
    · rw [Set.indicator_of_mem hm, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hm),
        Pi.one_apply, mul_one, add_zero]
      exact (hm : L₁ ω < 1 - 1 / (n : ℝ)).le
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_mem (Set.mem_compl hm),
        Pi.one_apply, mul_zero, zero_add]
      exact hL₁_le ω
  have hL₁_int : Integrable L₁ Q :=
    integrable_bd hL₁_meas 1 fun ω ↦ by rw [abs_of_nonneg (hL₁_nn ω)]; exact hL₁_le ω
  have hint_B : Integrable (B_n.indicator (1 : SampleSpace 𝒳 𝒰 P M.Rset → ℝ)) Q :=
    (integrable_const (1 : ℝ)).indicator hB_meas
  have hint_Bc : Integrable (B_nᶜ.indicator (1 : SampleSpace 𝒳 𝒰 P M.Rset → ℝ)) Q :=
    (integrable_const (1 : ℝ)).indicator hB_meas.compl
  have hint_le := integral_mono hL₁_int ((hint_B.const_mul (1 - 1 / (n : ℝ))).add hint_Bc) hpt
  rw [hL₁_int_eq] at hint_le
  change 1 ≤ ∫ ω, (1 - 1 / (n : ℝ)) * B_n.indicator (1 : SampleSpace 𝒳 𝒰 P M.Rset → ℝ) ω +
    B_nᶜ.indicator (1 : SampleSpace 𝒳 𝒰 P M.Rset → ℝ) ω ∂Q at hint_le
  rw [integral_add (hint_B.const_mul (1 - 1 / (n : ℝ))) hint_Bc,
    integral_const_mul, integral_indicator_one hB_meas, integral_indicator_one hB_meas.compl]
    at hint_le
  have hcompl : Q.real B_nᶜ = 1 - Q.real B_n := by
    have hsum := measureReal_add_measureReal_compl (μ := Q) hB_meas
    rw [probReal_univ] at hsum; linarith
  rw [hcompl] at hint_le
  have hn_pos : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  have hlt : 1 - (1 / (n : ℝ)) * Q.real B_n < 1 := by
    nlinarith [mul_pos hn_pos hB_pos]
  linarith

/-- Unconditional almost-sure complete learning (`\pi_t(\theta \mid H_t) \to 1` a.s.) under
uniform identifiability and `0 < (π₀ x₀).real {θ}`, without assuming `HasLimitPosterior`. -/
theorem completeLearning (π₀ : Kernel 𝒳 P) [IsMarkovKernel π₀]
    {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt)
    {θ : P} (h_id : M.IsUniformlyIdentifiable θ) (x₀ : 𝒳) (hπ₀ : 0 < (π₀ x₀).real {θ}) :
    ∀ᵐ ω ∂trajMeasure M (bayesPosterior M π₀) (thompsonPolicy M hopt) θ x₀,
      Tendsto (fun t ↦ ((bayesPosterior M π₀).kernel t (historyProj t ω)).real {θ})
        atTop (𝓝 1) := by
  let π := bayesPosterior M π₀
  let τ := thompsonPolicy M hopt
  let Q := trajMeasure M π τ θ x₀
  let e (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) : ℝ := 1 - (π.kernel t (historyProj t ω)).real {θ}
  have he_meas (t : ℕ) : Measurable (e t) := by
    refine measurable_const.sub ?_
    simp_rw [measureReal_def]
    exact ENNReal.measurable_toReal.comp
      ((Kernel.measurable_coe (π.kernel t) (measurableSet_singleton θ)).comp
        (measurable_historyProj t))
  have he_nn (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) : 0 ≤ e t ω :=
    sub_nonneg.mpr ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have he_int (t : ℕ) : Integrable (e t) Q :=
    integrable_bd (he_meas t) 1 fun ω ↦ by
      rw [abs_of_nonneg (he_nn t ω)]
      dsimp only [e]
      linarith [measureReal_nonneg (μ := π.kernel t (historyProj t ω)) (s := {θ})]
  obtain ⟨a_θ, _, b_θ, hb_θ, hkim⟩ := kim_posterior_error_bound M π₀ hopt h_id x₀ hπ₀
  have hae := ae_tendsto_zero_of_integral_exp_bound e he_meas he_nn he_int hb_θ hkim
  filter_upwards [hae] with ω hω
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hω
  simpa [e] using h1

/-- `HasLimitPosterior` holds automatically under uniform identifiability and
`0 < (π₀ x₀).real {θ}`. -/
theorem hasLimitPosterior_of_isUniformlyIdentifiable (π₀ : Kernel 𝒳 P) [IsMarkovKernel π₀]
    {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt)
    {θ : P} (h_id : M.IsUniformlyIdentifiable θ) (x₀ : 𝒳) (hπ₀ : 0 < (π₀ x₀).real {θ}) :
    HasLimitPosterior M (bayesPosterior M π₀) (thompsonPolicy M hopt) θ x₀ :=
  (completeLearning M π₀ hopt h_id x₀ hπ₀).mono fun _ hω ↦ ⟨1, hω⟩

end CompleteLearning

/-! ### Probabilistic residual regret and almost-sure convergence -/

section ProbabilisticResidualRegret

/-- Probabilistic residual regret at period `n`:
`\mathbb{R}_{x_0}^{\mu,\theta}(n)(\omega) = \nu^\theta(X_n(\omega)) - V(n \mid H_n(\omega))`. -/
noncomputable def probResidualRegret (π : PosteriorRule M) (μ : RandomizedPolicy M)
    (θ : P) (β : ℝ) (ν : P → 𝒳 → ℝ) (n : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) : ℝ :=
  ν θ (stateVar n ω) - condValueFrom M π μ θ β n (historyProj n ω)

/-- Definitional formula for `probResidualRegret`. -/
theorem probResidualRegret_def (π : PosteriorRule M) (μ : RandomizedPolicy M)
    (θ : P) (β : ℝ) (ν : P → 𝒳 → ℝ) (n : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    probResidualRegret M π μ θ β ν n ω =
      ν θ (stateVar n ω) - condValueFrom M π μ θ β n (historyProj n ω) := by
  rfl

/-- Measurability of `probResidualRegret M π μ θ β ν n`. -/
@[fun_prop] theorem measurable_probResidualRegret (π : PosteriorRule M) (μ : RandomizedPolicy M)
    (θ : P) (β : ℝ) {ν : P → 𝒳 → ℝ} (hν : Measurable (ν θ)) (n : ℕ) :
    Measurable (probResidualRegret M π μ θ β ν n) :=
  (hν.comp (measurable_stateVar n)).sub
    ((measurable_condValueFrom M π μ θ β n).comp (measurable_historyProj n))

/-- Pathwise nonnegativity of `probResidualRegret` for `0 ≤ β < 1` under `IsBellmanOptimal`. -/
theorem probResidualRegret_nonneg (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (n : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    0 ≤ probResidualRegret M π μ θ β ν n ω := by
  rw [probResidualRegret_def, sub_nonneg, ← historyProj_eq_snd n ω]
  exact condValueFrom_le_optimalValue M π μ θ hβ0 hβ1 hopt n (historyProj n ω)

/-- Uniform upper bound `M.rewardBound / (1 - β)` on `probResidualRegret` for `0 ≤ β < 1`. -/
theorem probResidualRegret_le (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (n : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    probResidualRegret M π μ θ β ν n ω ≤ M.rewardBound / (1 - β) := by
  rw [probResidualRegret_def]
  have h1 : ν θ (stateVar n ω) ≤ M.rewardBound / (1 - β) :=
    (le_abs_self _).trans (hopt.abs_value_le hβ0 hβ1 θ _)
  have h2 : 0 ≤ condValueFrom M π μ θ β n (historyProj n ω) :=
    condValueFrom_nonneg M π μ θ hβ0 n (historyProj n ω)
  linarith

/-- Almost-sure conditional-expectation representation `ν θ (X_n) - E[tail | H_n]` of
`probResidualRegret`. -/
theorem probResidualRegret_ae_eq_sub_condExp (π : PosteriorRule M) (μ : RandomizedPolicy M)
    (θ : P) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (ν : P → 𝒳 → ℝ) (x₀ : 𝒳) (n : ℕ) :
    (fun ω ↦ probResidualRegret M π μ θ β ν n ω) =ᵐ[trajMeasure M π μ θ x₀]
      fun ω ↦ ν θ (stateVar n ω) -
        (trajMeasure M π μ θ x₀)[discountedTail M β n | historyFiltration n] ω := by
  filter_upwards [condExp_historyFiltration_trajMeasure M π μ θ x₀ n
    (integrable_discountedTail M hβ0 hβ1 n)] with ω hω
  rw [probResidualRegret_def, hω, condValueFrom_def]

/-- Supremum characterization of `ν θ h.2` via `condValueFrom` over all randomized policies. -/
theorem optimalValue_eq_iSup_condValueFrom (π : PosteriorRule M) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt)
    (θ : P) (n : ℕ) (h : History 𝒳 𝒰 P M.Rset n) :
    ν θ h.2 = ⨆ μ' : RandomizedPolicy M, condValueFrom M π μ' θ β n h := by
  let μ_θ := oraclePolicy M hopt θ
  have : Nonempty (RandomizedPolicy M) := ⟨μ_θ⟩
  have hbdd : BddAbove (Set.range fun μ' : RandomizedPolicy M ↦ condValueFrom M π μ' θ β n h) :=
    ⟨ν θ h.2, by
      rintro _ ⟨μ', rfl⟩; exact condValueFrom_le_optimalValue M π μ' θ hβ0 hβ1 hopt n h⟩
  refine le_antisymm ?_
    (ciSup_le fun μ' ↦ condValueFrom_le_optimalValue M π μ' θ hβ0 hβ1 hopt n h)
  have heq : condValueFrom M π μ_θ θ β n h = ν θ h.2 := by
    rw [show μ_θ = stationaryPolicy M (fun _ x ↦ μ_opt θ x) (fun _ ↦ hopt.μ_measurable θ)
      (fun _ x ↦ hopt.μ_admissible θ x) from oraclePolicy_def M hopt θ]
    exact condValueFrom_eq_optimalValue_of_constOptimal M π hβ0 hβ1 hopt θ n h
  rw [← heq]
  exact le_ciSup hbdd μ_θ

/-- Supremum-of-continuation-values representation of `probResidualRegret` over all randomized
policies. -/
theorem probResidualRegret_eq_iSup_condValueFrom_sub (π : PosteriorRule M)
    (μ : RandomizedPolicy M) (θ : P) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt)
    (n : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    probResidualRegret M π μ θ β ν n ω =
      (⨆ μ' : RandomizedPolicy M, condValueFrom M π μ' θ β n (historyProj n ω)) -
        condValueFrom M π μ θ β n (historyProj n ω) := by
  rw [probResidualRegret_def, ← historyProj_eq_snd n ω,
    optimalValue_eq_iSup_condValueFrom M π hβ0 hβ1 hopt θ n (historyProj n ω)]

/-- Representation of `probResidualRegret` as the difference between the oracle policy's
conditional continuation value and that of `μ`. -/
theorem probResidualRegret_eq_oracle_condValueFrom_sub (π : PosteriorRule M)
    (μ : RandomizedPolicy M) (θ : P) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt)
    (n : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    probResidualRegret M π μ θ β ν n ω =
      condValueFrom M π (oraclePolicy M hopt θ) θ β n (historyProj n ω) -
        condValueFrom M π μ θ β n (historyProj n ω) := by
  have heq : condValueFrom M π (oraclePolicy M hopt θ) θ β n (historyProj n ω) =
      ν θ (stateVar n ω) := by
    rw [oraclePolicy_def, ← historyProj_eq_snd n ω]
    exact condValueFrom_eq_optimalValue_of_constOptimal M π hβ0 hβ1 hopt θ n (historyProj n ω)
  rw [probResidualRegret_def, heq]

/-- Hybrid policy following `μ` for `t < n` and switching to the `θ`-optimal oracle policy for
`t ≥ n`. -/
noncomputable def hybridPolicy (μ : RandomizedPolicy M) {β : ℝ} {ν : P → 𝒳 → ℝ}
    {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (n : ℕ) :
    RandomizedPolicy M where
  kernel t := if t < n then μ.kernel t else (oraclePolicy M hopt θ).kernel t
  isMarkovKernel t := by split_ifs <;> infer_instance
  admissible_ae t h γ := by
    split_ifs
    · exact μ.admissible_ae t h γ
    · exact (oraclePolicy M hopt θ).admissible_ae t h γ

/-- Definitional formula for `hybridPolicy`. -/
theorem hybridPolicy_def (μ : RandomizedPolicy M) {β : ℝ} {ν : P → 𝒳 → ℝ}
    {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (n : ℕ) :
    hybridPolicy M μ hopt θ n =
      { kernel := fun t ↦ if t < n then μ.kernel t else (oraclePolicy M hopt θ).kernel t
        isMarkovKernel := fun t ↦ by split_ifs <;> infer_instance
        admissible_ae := fun t h γ ↦ by
          split_ifs
          · exact μ.admissible_ae t h γ
          · exact (oraclePolicy M hopt θ).admissible_ae t h γ } := by
  rfl

/-- Evaluation of `hybridPolicy` at period `t`. -/
@[simp, grind =] theorem hybridPolicy_kernel_apply (μ : RandomizedPolicy M) {β : ℝ}
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt)
    (θ : P) (n t : ℕ) :
    (hybridPolicy M μ hopt θ n).kernel t =
      if t < n then μ.kernel t else (oraclePolicy M hopt θ).kernel t := by
  rfl

private lemma measurable_snocStep (k : ℕ) :
    Measurable (fun p : History 𝒳 𝒰 P M.Rset k × (P × 𝒰 × ↥M.Rset × 𝒳) ↦
      ((Fin.snoc p.1.1 (p.1.2, p.2.1, p.2.2.1, p.2.2.2.1), p.2.2.2.2) :
        History 𝒳 𝒰 P M.Rset (k + 1))) := by
  refine (Measurable.of_eval fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j).prodMk
    measurable_snd.snd.snd.snd
  · simp only [Fin.snoc_last]
    exact measurable_fst.snd.prodMk (measurable_snd.fst.prodMk
      (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd.fst))
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply i).comp measurable_fst.fst

private lemma map_historyProj_eq_of_kernel_lt (π : PosteriorRule M) (μ₁ μ₂ : RandomizedPolicy M)
    (θ : P) (x₀ : 𝒳) (n : ℕ) (hker : ∀ t < n, μ₁.kernel t = μ₂.kernel t) :
    ∀ k ≤ n, (trajMeasure M π μ₁ θ x₀).map (historyProj k) =
      (trajMeasure M π μ₂ θ x₀).map (historyProj k) := by
  intro k hk
  induction k with
  | zero =>
    have h0 (μ' : RandomizedPolicy M) :
        (trajMeasure M π μ' θ x₀).map (historyProj 0) = Measure.dirac (Fin.elim0, x₀) := by
      ext s hs
      rw [Measure.map_apply (measurable_historyProj 0) hs, Measure.dirac_apply' _ hs]
      have hae : ∀ᵐ ω ∂trajMeasure M π μ' θ x₀, historyProj 0 ω = (Fin.elim0, x₀) :=
        (ae_stateVar_zero M π μ' θ x₀).mono fun ω hω ↦ by rw [historyProj_zero, hω]
      by_cases hm : (Fin.elim0, x₀) ∈ s
      · rw [Set.indicator_of_mem hm, Pi.one_apply]
        refine (prob_compl_eq_zero_iff ((measurable_historyProj 0) hs)).mp ?_
        exact measure_mono_null
          (fun ω hω ↦ show ¬ historyProj 0 ω = (Fin.elim0, x₀) from
            fun h0' ↦ hω (by change historyProj 0 ω ∈ s; rwa [h0']))
          (ae_iff.mp hae)
      · rw [Set.indicator_of_notMem hm]
        exact measure_mono_null
          (fun ω hω ↦ show ¬ historyProj 0 ω = (Fin.elim0, x₀) from
            fun h0' ↦ hm (by change historyProj 0 ω ∈ s at hω; rwa [← h0']))
          (ae_iff.mp hae)
    rw [h0 μ₁, h0 μ₂]
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    have hk_lt : k < n := hk
    let snoc : History 𝒳 𝒰 P M.Rset k × (P × 𝒰 × ↥M.Rset × 𝒳) →
        History 𝒳 𝒰 P M.Rset (k + 1) :=
      fun p ↦ (Fin.snoc p.1.1 (p.1.2, p.2.1, p.2.2.1, p.2.2.2.1), p.2.2.2.2)
    have hsnoc : Measurable snoc := measurable_snocStep M k
    have hcomp (μ' : RandomizedPolicy M) :
        (trajMeasure M π μ' θ x₀).map (historyProj (k + 1)) =
          ((trajMeasure M π μ' θ x₀).map (historyProj k) ⊗ₘ
            periodKernel M π μ' θ k).map snoc := by
      have hfun : historyProj (k + 1) = snoc ∘ fun ω ↦
          (historyProj k ω, paramVar k ω, controlVar k ω, rewardVar k ω, stateVar (k + 1) ω) := by
        ext1 ω
        simp only [Function.comp_apply, snoc, historyProj_succ, historyProj_eq_snd,
          stateVar_apply, paramVar_apply, controlVar_apply, rewardVar_apply]
      rw [hfun, ← Measure.map_map hsnoc (by fun_prop), map_historyProj_step_trajMeasure]
    have hper : periodKernel M π μ₁ θ k = periodKernel M π μ₂ θ k := by
      rw [periodKernel_def, periodKernel_def, hker k hk_lt]
    rw [hcomp μ₁, hcomp μ₂, ih hk_le, hper]

/-- The period-`n` history distribution under `hybridPolicy M μ hopt θ n` equals that of `μ`. -/
theorem map_historyProj_hybridPolicy (π : PosteriorRule M) (μ : RandomizedPolicy M) {β : ℝ}
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt)
    (θ : P) (x₀ : 𝒳) (n : ℕ) :
    (trajMeasure M π (hybridPolicy M μ hopt θ n) θ x₀).map (historyProj n) =
      (trajMeasure M π μ θ x₀).map (historyProj n) :=
  map_historyProj_eq_of_kernel_lt M π (hybridPolicy M μ hopt θ n) μ θ x₀ n
    (fun t ht ↦ by simp [ht]) n le_rfl

private lemma optimalValue_sub_geom_le_condValueFrom_hybrid (π : PosteriorRule M)
    (μ : RandomizedPolicy M) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt)
    (θ : P) (n : ℕ) :
    ∀ (K k : ℕ), n ≤ k → ∀ (h : History 𝒳 𝒰 P M.Rset k),
      ν θ h.2 - β ^ K * (M.rewardBound / (1 - β)) ≤
        condValueFrom M π (hybridPolicy M μ hopt θ n) θ β k h := by
  let μ_hyb := hybridPolicy M μ hopt θ n
  intro K
  induction K with
  | zero =>
    intro k _ h
    rw [pow_zero, one_mul]
    linarith [condValueFrom_nonneg M π μ_hyb θ hβ0 k h,
      hopt.abs_value_le hβ0 hβ1 θ h.2, le_abs_self (ν θ h.2)]
  | succ K ih =>
    intro k hk h
    rw [condValueFrom_eq_integral_periodKernel M π μ_hyb θ hβ0 hβ1 k h]
    let g : P × 𝒰 × ↥M.Rset × 𝒳 → ℝ := fun z ↦
      (z.2.2.1 : ℝ) + β * condValueFrom M π μ_hyb θ β (k + 1)
        (Fin.snoc h.1 (h.2, z.1, z.2.1, z.2.2.1), z.2.2.2)
    have hsnoc : Measurable (fun z : P × 𝒰 × ↥M.Rset × 𝒳 ↦
        ((Fin.snoc h.1 (h.2, z.1, z.2.1, z.2.2.1), z.2.2.2) : History 𝒳 𝒰 P M.Rset (k + 1))) :=
      (measurable_snocStep M k).comp (measurable_const.prodMk measurable_id)
    have hg_meas : Measurable g :=
      (continuous_subtype_val.measurable.comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))).add
        (measurable_const.mul ((measurable_condValueFrom M π μ_hyb θ β (k + 1)).comp hsnoc))
    have hg_bdd : ∃ C : ℝ, ∀ z, |g z| ≤ C := by
      refine ⟨M.rewardBound + β * (M.rewardBound / (1 - β)), fun z ↦ ?_⟩
      have h0 : 0 ≤ g z := add_nonneg (M.Rset_nonneg _ z.2.2.1.2)
        (mul_nonneg hβ0 (condValueFrom_nonneg M π μ_hyb θ hβ0 _ _))
      rw [abs_of_nonneg h0]
      exact add_le_add (M.coe_le_rewardBound z.2.2.1)
        (mul_le_mul_of_nonneg_left (condValueFrom_le M π μ_hyb θ hβ0 hβ1 _ _) hβ0)
    rw [integral_periodKernel_real M π μ_hyb θ k h hg_meas hg_bdd]
    have h_inner : ∀ γ : P,
        ν θ h.2 - β ^ (K + 1) * (M.rewardBound / (1 - β)) ≤
          ∫ r : ↥M.Rset, ∫ x' : 𝒳,
            ((r : ℝ) + β * condValueFrom M π μ_hyb θ β (k + 1)
              (Fin.snoc h.1 (h.2, γ, μ_opt θ h.2, r), x'))
            ∂M.transitionKernel θ (h.2, μ_opt θ h.2) ∂M.rewardKernel θ (h.2, μ_opt θ h.2) := by
      intro γ
      let u := μ_opt θ h.2
      let T := M.transitionKernel θ (h.2, u)
      let R := M.rewardKernel θ (h.2, u)
      have h_int_ν : Integrable (ν θ) T := by
        obtain ⟨C, hC⟩ := hopt.ν_bdd θ
        exact integrable_bd (hopt.ν_measurable θ) C hC
      have h_step_x (r : ↥M.Rset) :
          (r : ℝ) + β * (∫ x', ν θ x' ∂T) - β ^ (K + 1) * (M.rewardBound / (1 - β)) ≤
            ∫ x' : 𝒳, ((r : ℝ) + β * condValueFrom M π μ_hyb θ β (k + 1)
              (Fin.snoc h.1 (h.2, γ, u, r), x')) ∂T := by
        have h_int_cv : Integrable (fun x' ↦
            condValueFrom M π μ_hyb θ β (k + 1) (Fin.snoc h.1 (h.2, γ, u, r), x')) T :=
          integrable_bd ((measurable_condValueFrom M π μ_hyb θ β (k + 1)).comp
            (measurable_const.prodMk measurable_id)) (M.rewardBound / (1 - β)) fun x' ↦ by
              rw [abs_of_nonneg (condValueFrom_nonneg M π μ_hyb θ hβ0 _ _)]
              exact condValueFrom_le M π μ_hyb θ hβ0 hβ1 _ _
        rw [integral_add (integrable_const _) (h_int_cv.const_mul β),
          integral_const_prob, integral_const_mul]
        have h_mono : (∫ x', ν θ x' ∂T) - β ^ K * (M.rewardBound / (1 - β)) ≤
            ∫ x', condValueFrom M π μ_hyb θ β (k + 1)
              (Fin.snoc h.1 (h.2, γ, u, r), x') ∂T := by
          have h1 := integral_mono (f := fun x' : 𝒳 ↦ ν θ x' - β ^ K * (M.rewardBound / (1 - β)))
            (h_int_ν.sub (integrable_const _)) h_int_cv
            fun x' ↦ ih (k + 1) (Nat.le_succ_of_le hk) (Fin.snoc h.1 (h.2, γ, u, r), x')
          rwa [integral_sub (f := ν θ) (g := fun _ : 𝒳 ↦ β ^ K * (M.rewardBound / (1 - β)))
            h_int_ν (integrable_const _), integral_const_prob] at h1
        calc (r : ℝ) + β * (∫ x', ν θ x' ∂T) - β ^ (K + 1) * (M.rewardBound / (1 - β))
            = (r : ℝ) + β * ((∫ x', ν θ x' ∂T) - β ^ K * (M.rewardBound / (1 - β))) := by
              rw [pow_succ']; ring
          _ ≤ (r : ℝ) + β * ∫ x', condValueFrom M π μ_hyb θ β (k + 1)
                (Fin.snoc h.1 (h.2, γ, u, r), x') ∂T :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left h_mono hβ0)
      have h_int_r : Integrable (fun r : ↥M.Rset ↦
          ∫ x' : 𝒳, ((r : ℝ) + β * condValueFrom M π μ_hyb θ β (k + 1)
            (Fin.snoc h.1 (h.2, γ, u, r), x')) ∂T) R := by
        have hsnoc_r : Measurable (fun p : ↥M.Rset × 𝒳 ↦
            ((Fin.snoc h.1 (h.2, γ, u, p.1), p.2) : History 𝒳 𝒰 P M.Rset (k + 1))) :=
          (measurable_snocStep M k).comp
            (measurable_const.prodMk (measurable_const.prodMk
              (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))))
        have hunc : Measurable (Function.uncurry fun (r : ↥M.Rset) (x' : 𝒳) ↦
            (r : ℝ) + β * condValueFrom M π μ_hyb θ β (k + 1)
              (Fin.snoc h.1 (h.2, γ, u, r), x')) :=
          (continuous_subtype_val.measurable.comp measurable_fst).add
            (measurable_const.mul ((measurable_condValueFrom M π μ_hyb θ β (k + 1)).comp hsnoc_r))
        refine integrable_bd (hunc.stronglyMeasurable.integral_kernel_prod_right
          (κ := Kernel.const ↥M.Rset T)).measurable
          (M.rewardBound + β * (M.rewardBound / (1 - β))) fun r ↦ ?_
        rw [abs_of_nonneg (integral_nonneg fun x' ↦
          add_nonneg (M.Rset_nonneg _ r.2)
            (mul_nonneg hβ0 (condValueFrom_nonneg M π μ_hyb θ hβ0 _ _)))]
        have hint_x : Integrable (fun x' ↦ (r : ℝ) + β * condValueFrom M π μ_hyb θ β (k + 1)
            (Fin.snoc h.1 (h.2, γ, u, r), x')) T :=
          integrable_bd (measurable_const.add (measurable_const.mul
            ((measurable_condValueFrom M π μ_hyb θ β (k + 1)).comp
              (measurable_const.prodMk measurable_id))))
            (M.rewardBound + β * (M.rewardBound / (1 - β))) fun x' ↦ by
              rw [abs_of_nonneg (add_nonneg (M.Rset_nonneg _ r.2)
                (mul_nonneg hβ0 (condValueFrom_nonneg M π μ_hyb θ hβ0 _ _)))]
              exact add_le_add (M.coe_le_rewardBound r)
                (mul_le_mul_of_nonneg_left (condValueFrom_le M π μ_hyb θ hβ0 hβ1 _ _) hβ0)
        calc ∫ x', ((r : ℝ) + β * condValueFrom M π μ_hyb θ β (k + 1)
                (Fin.snoc h.1 (h.2, γ, u, r), x')) ∂T
            ≤ ∫ _ : 𝒳, (M.rewardBound + β * (M.rewardBound / (1 - β))) ∂T :=
              integral_mono hint_x (integrable_const _) fun x' ↦
                add_le_add (M.coe_le_rewardBound r)
                  (mul_le_mul_of_nonneg_left (condValueFrom_le M π μ_hyb θ hβ0 hβ1 _ _) hβ0)
          _ = M.rewardBound + β * (M.rewardBound / (1 - β)) := integral_const_prob T _
      have h_int_val : Integrable (fun r : ↥M.Rset ↦ (r : ℝ)) R :=
        integrable_bd continuous_subtype_val.measurable M.rewardBound M.abs_coe_le_rewardBound
      calc ν θ h.2 - β ^ (K + 1) * (M.rewardBound / (1 - β))
          = M.expectedReward θ h.2 u + β * (∫ x', ν θ x' ∂T) -
              β ^ (K + 1) * (M.rewardBound / (1 - β)) := by
            rw [← M.bellmanEval_def, hopt.bellman_attain θ h.2]
        _ = ∫ r : ↥M.Rset, ((r : ℝ) + β * (∫ x', ν θ x' ∂T) -
              β ^ (K + 1) * (M.rewardBound / (1 - β))) ∂R := by
            rw [integral_sub (f := fun r : ↥M.Rset ↦ (r : ℝ) + β * ∫ x', ν θ x' ∂T)
                (g := fun _ : ↥M.Rset ↦ β ^ (K + 1) * (M.rewardBound / (1 - β)))
                (h_int_val.add (integrable_const _)) (integrable_const _),
              integral_add (f := fun r : ↥M.Rset ↦ (r : ℝ))
                (g := fun _ : ↥M.Rset ↦ β * ∫ x', ν θ x' ∂T)
                h_int_val (integrable_const _),
              integral_const_prob, integral_const_prob,
              ← M.expectedReward_eq_integral_rewardKernel θ h.2 u]
        _ ≤ ∫ r : ↥M.Rset, ∫ x' : 𝒳, ((r : ℝ) + β * condValueFrom M π μ_hyb θ β (k + 1)
              (Fin.snoc h.1 (h.2, γ, u, r), x')) ∂T ∂R :=
            integral_mono ((h_int_val.add (integrable_const _)).sub (integrable_const _))
              h_int_r h_step_x
    have h_outer : ∀ γ : P,
        ν θ h.2 - β ^ (K + 1) * (M.rewardBound / (1 - β)) ≤
          ∫ u, ∫ r : ↥M.Rset, ∫ x' : 𝒳,
            ((r : ℝ) + β * condValueFrom M π μ_hyb θ β (k + 1)
              (Fin.snoc h.1 (h.2, γ, u, r), x'))
            ∂M.transitionKernel θ (h.2, u) ∂M.rewardKernel θ (h.2, u) ∂μ_hyb.kernel k (h, γ) := by
      intro γ
      have hnot : ¬ k < n := not_lt.mpr hk
      rw [show μ_hyb.kernel k (h, γ) = Measure.dirac (μ_opt θ h.2) by
        simp [μ_hyb, hnot], integral_dirac]
      exact h_inner γ
    have h_fin := integral_mono (μ := π.kernel k h) (integrable_const _)
      (Integrable.of_finite) h_outer
    rw [integral_const_prob] at h_fin
    exact h_fin

/-- Conditional continuation value of `hybridPolicy M μ hopt θ n` from period `n` equals
`ν θ h.2`. -/
theorem condValueFrom_hybridPolicy_eq_optimalValue (π : PosteriorRule M) (μ : RandomizedPolicy M)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (n : ℕ) (h : History 𝒳 𝒰 P M.Rset n) :
    condValueFrom M π (hybridPolicy M μ hopt θ n) θ β n h = ν θ h.2 := by
  refine le_antisymm
    (condValueFrom_le_optimalValue M π (hybridPolicy M μ hopt θ n) θ hβ0 hβ1 hopt n h) ?_
  refine le_of_tendsto_of_tendsto
    (f := fun K : ℕ ↦ ν θ h.2 - β ^ K * (M.rewardBound / (1 - β)))
    (g := fun _ : ℕ ↦ condValueFrom M π (hybridPolicy M μ hopt θ n) θ β n h)
    (b := (atTop : Filter ℕ)) ?_ (tendsto_const_nhds)
    (Eventually.of_forall fun K ↦
      optimalValue_sub_geom_le_condValueFrom_hybrid M π μ hβ0 hβ1 hopt θ n K n le_rfl h)
  simpa using (tendsto_const_nhds (x := ν θ h.2)).sub
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul
      (tendsto_const_nhds (x := M.rewardBound / (1 - β))))

/-- Conditional-expectation representation of `probResidualRegret` as the difference between the
hybrid policy (switching to the optimal oracle policy at period `n`) and `μ`. -/
theorem probResidualRegret_ae_eq_hybrid_condExp_sub_condExp (π : PosteriorRule M)
    (μ : RandomizedPolicy M) (θ : P) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt)
    (x₀ : 𝒳) (n : ℕ) :
    (fun ω ↦ probResidualRegret M π μ θ β ν n ω) =ᵐ[trajMeasure M π μ θ x₀]
      fun ω ↦
        (trajMeasure M π (hybridPolicy M μ hopt θ n) θ x₀)[discountedTail M β n |
          historyFiltration n] ω -
        (trajMeasure M π μ θ x₀)[discountedTail M β n | historyFiltration n] ω := by
  let Q := trajMeasure M π μ θ x₀
  let Q_hyb := trajMeasure M π (hybridPolicy M μ hopt θ n) θ x₀
  let g_hyb := Q_hyb[discountedTail M β n | historyFiltration n]
  have hae_hyb : g_hyb =ᵐ[Q_hyb] fun ω ↦ ν θ (stateVar n ω) := by
    filter_upwards [condExp_historyFiltration_trajMeasure M π (hybridPolicy M μ hopt θ n) θ x₀ n
      (integrable_discountedTail M hβ0 hβ1 n)] with ω hω
    dsimp only [g_hyb]
    rw [hω, ← condValueFrom_def,
      condValueFrom_hybridPolicy_eq_optimalValue M π μ hβ0 hβ1 hopt θ n (historyProj n ω),
      historyProj_eq_snd]
  let E : Set (SampleSpace 𝒳 𝒰 P M.Rset) := {ω | g_hyb ω ≠ ν θ (stateVar n ω)}
  have hE_meas : MeasurableSet[historyFiltration n] E := by
    have hg_meas : Measurable[historyFiltration n] g_hyb :=
      stronglyMeasurable_condExp.measurable
    have hν_meas : Measurable[historyFiltration n]
        (fun ω : SampleSpace 𝒳 𝒰 P M.Rset ↦ ν θ (stateVar n ω)) :=
      (hopt.ν_measurable θ).comp (measurable_stateVar_filtration (le_rfl : n ≤ n))
    exact (measurableSet_eq_fun hg_meas hν_meas).compl
  rw [historyFiltration_apply] at hE_meas
  obtain ⟨A, hA, hEA⟩ := hE_meas
  have hQE : Q E = 0 := by
    rw [← hEA, ← Measure.map_apply (measurable_historyProj n) hA,
      ← map_historyProj_hybridPolicy M π μ hopt θ x₀ n,
      Measure.map_apply (measurable_historyProj n) hA, hEA]
    exact ae_iff.mp hae_hyb
  have hae_Q : g_hyb =ᵐ[Q] fun ω ↦ ν θ (stateVar n ω) := ae_iff.mpr hQE
  filter_upwards [hae_Q, probResidualRegret_ae_eq_sub_condExp M π μ θ hβ0 hβ1 ν x₀ n]
    with ω h1 h2
  dsimp only [g_hyb] at h1
  rw [h2, ← h1]

/-- Expectation identity relating probabilistic and expected residual regret:
`𝔼_{x₀}^{μ,θ}[ℝ_{x₀}^{μ,θ}(n)] = ℛ_{x₀}^{μ,θ}(n)`. -/
theorem integral_probResidualRegret_eq_expectedResidualRegret (π : PosteriorRule M)
    (μ : RandomizedPolicy M) (θ : P) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt)
    (x₀ : 𝒳) (n : ℕ) :
    ∫ ω, probResidualRegret M π μ θ β ν n ω ∂trajMeasure M π μ θ x₀ =
      expectedResidualRegret M π μ θ β ν x₀ n := by
  let Q := trajMeasure M π μ θ x₀
  obtain ⟨C, hC⟩ := hopt.ν_bdd θ
  have hint_ν : Integrable (fun ω ↦ ν θ (stateVar n ω)) Q :=
    integrable_bd ((hopt.ν_measurable θ).comp (measurable_stateVar n)) C
      fun ω ↦ hC (stateVar n ω)
  have hint_cv : Integrable (fun ω ↦ condValueFrom M π μ θ β n (historyProj n ω)) Q :=
    integrable_bd ((measurable_condValueFrom M π μ θ β n).comp (measurable_historyProj n))
      (M.rewardBound / (1 - β)) fun ω ↦ by
        rw [abs_of_nonneg (condValueFrom_nonneg M π μ θ hβ0 _ _)]
        exact condValueFrom_le M π μ θ hβ0 hβ1 _ _
  simp_rw [probResidualRegret_def]
  rw [integral_sub hint_ν hint_cv, integral_condValueFrom_historyProj M π μ θ hβ0 hβ1 x₀ n,
    expectedResidualRegret_def]

/-- Almost-sure limit hypothesis for the probabilistic residual regret sequence as `n → ∞` under
`trajMeasure M π μ θ x₀`. -/
def HasLimitProbResidualRegret (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P)
    (β : ℝ) (ν : P → 𝒳 → ℝ) (x₀ : 𝒳) : Prop :=
  ∀ᵐ ω ∂trajMeasure M π μ θ x₀,
    ∃ L : ℝ, Tendsto (fun n ↦ probResidualRegret M π μ θ β ν n ω) atTop (𝓝 L)

/-- Definitional characterization of `HasLimitProbResidualRegret`. -/
theorem hasLimitProbResidualRegret_def (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P)
    (β : ℝ) (ν : P → 𝒳 → ℝ) (x₀ : 𝒳) :
    HasLimitProbResidualRegret M π μ θ β ν x₀ ↔
      ∀ᵐ ω ∂trajMeasure M π μ θ x₀,
        ∃ L : ℝ, Tendsto (fun n ↦ probResidualRegret M π μ θ β ν n ω) atTop (𝓝 L) := by
  rfl

/-- Almost-sure convergence of probabilistic residual regret to `0` under uniform identifiability
(`IsUniformlyIdentifiable θ`), positive prior `0 < (π₀ x₀).real {θ}`, and
`HasLimitProbResidualRegret`. -/
theorem probResidualRegret_tendsto_zero_of_hasLimit (π₀ : Kernel 𝒳 P) [IsMarkovKernel π₀]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) {θ : P} (h_id : M.IsUniformlyIdentifiable θ)
    (x₀ : 𝒳) (hπ₀ : 0 < (π₀ x₀).real {θ})
    (hlim : HasLimitProbResidualRegret M (bayesPosterior M π₀) (thompsonPolicy M hopt)
      θ β ν x₀) :
    ∀ᵐ ω ∂trajMeasure M (bayesPosterior M π₀) (thompsonPolicy M hopt) θ x₀,
      Tendsto (fun n ↦ probResidualRegret M (bayesPosterior M π₀) (thompsonPolicy M hopt)
        θ β ν n ω) atTop (𝓝 0) := by
  let π := bayesPosterior M π₀
  let τ := thompsonPolicy M hopt
  let Q := trajMeasure M π τ θ x₀
  let R (n : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) : ℝ := probResidualRegret M π τ θ β ν n ω
  let B : ℝ := M.rewardBound / (1 - β)
  have hR_meas (n : ℕ) : Measurable (R n) :=
    measurable_probResidualRegret M π τ θ β (hopt.ν_measurable θ) n
  have hR_nn (n : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) : 0 ≤ R n ω :=
    probResidualRegret_nonneg M π τ θ hβ0 hβ1 hopt n ω
  have hR_le (n : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) : R n ω ≤ B :=
    probResidualRegret_le M π τ θ hβ0 hβ1 hopt n ω
  have hint_tend : Tendsto (fun n ↦ ∫ ω, R n ω ∂Q) atTop (𝓝 0) := by
    have hR_int_eq (n : ℕ) : ∫ ω, R n ω ∂Q = expectedResidualRegret M π τ θ β ν x₀ n :=
      integral_probResidualRegret_eq_expectedResidualRegret M π τ θ hβ0 hβ1 hopt x₀ n
    simp_rw [hR_int_eq]
    exact tendsto_expectedResidualRegret_thompsonPolicy_zero M π₀ hβ0 hβ1 hopt h_id x₀ hπ₀
  let L : SampleSpace 𝒳 𝒰 P M.Rset → ℝ := fun ω ↦ Filter.limUnder atTop (fun n ↦ R n ω)
  have hL_tend : ∀ᵐ ω ∂Q, Tendsto (fun n ↦ R n ω) atTop (𝓝 (L ω)) :=
    ((hasLimitProbResidualRegret_def M π τ θ β ν x₀).mp hlim).mono fun ω ⟨l, hl⟩ ↦ by
      rw [show L ω = l from hl.limUnder_eq]; exact hl
  have hL_dct : Tendsto (fun n ↦ ∫ ω, R n ω ∂Q) atTop (𝓝 (∫ ω, L ω ∂Q)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun n ↦ (hR_meas n).aestronglyMeasurable) (integrable_const B)
      (fun n ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hR_nn n ω)]; exact hR_le n ω)
      hL_tend
  have hL_int_eq : ∫ ω, L ω ∂Q = 0 := tendsto_nhds_unique hL_dct hint_tend
  have hL_nn : ∀ᵐ ω ∂Q, 0 ≤ L ω :=
    hL_tend.mono fun ω hω ↦ ge_of_tendsto hω (Eventually.of_forall fun n ↦ hR_nn n ω)
  have hL_le : ∀ᵐ ω ∂Q, L ω ≤ B :=
    hL_tend.mono fun ω hω ↦ le_of_tendsto hω (Eventually.of_forall fun n ↦ hR_le n ω)
  have hL_aesm : AEStronglyMeasurable L Q :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hR_meas n).aestronglyMeasurable) hL_tend
  let L₁ : SampleSpace 𝒳 𝒰 P M.Rset → ℝ := fun ω ↦ min (max (hL_aesm.mk L ω) 0) B
  have hL₁_meas : Measurable L₁ :=
    ((hL_aesm.stronglyMeasurable_mk.measurable.max measurable_const).min measurable_const)
  have hL₁_ae : L =ᵐ[Q] L₁ := by
    filter_upwards [hL_aesm.ae_eq_mk, hL_nn, hL_le] with ω hmk h0 h1
    dsimp only [L₁]
    rw [← hmk, max_eq_left h0, min_eq_left h1]
  have hB_nn : 0 ≤ B := div_nonneg M.rewardBound_nonneg (sub_pos.mpr hβ1).le
  have hL₁_nn (ω : SampleSpace 𝒳 𝒰 P M.Rset) : 0 ≤ L₁ ω := le_min (le_max_right _ _) hB_nn
  have hL₁_le (ω : SampleSpace 𝒳 𝒰 P M.Rset) : L₁ ω ≤ B := min_le_right _ _
  have hL₁_int_eq : ∫ ω, L₁ ω ∂Q = 0 := (integral_congr_ae hL₁_ae).symm.trans hL_int_eq
  by_contra hnot
  have hbad_pos : 0 < Q {ω | 0 < L₁ ω} := by
    have hsub : {ω | ¬ Tendsto (fun n ↦ R n ω) atTop (𝓝 0)} ⊆
        {ω | 0 < L₁ ω} ∪ {ω | ¬ (Tendsto (fun n ↦ R n ω) atTop (𝓝 (L ω)) ∧ L ω = L₁ ω)} := by
      intro ω hω
      by_cases hgood : Tendsto (fun n ↦ R n ω) atTop (𝓝 (L ω)) ∧ L ω = L₁ ω
      · left
        refine lt_of_le_of_ne (hL₁_nn ω) (Ne.symm fun h0 ↦ ?_)
        apply hω
        rw [← h0, ← hgood.2]
        exact hgood.1
      · right; exact hgood
    have hnull : Q {ω | ¬ (Tendsto (fun n ↦ R n ω) atTop (𝓝 (L ω)) ∧ L ω = L₁ ω)} = 0 :=
      ae_iff.mp (hL_tend.and hL₁_ae)
    have hnot0 : Q {ω | ¬ Tendsto (fun n ↦ R n ω) atTop (𝓝 0)} ≠ 0 :=
      fun h0 ↦ hnot (ae_iff.mpr h0)
    have hle := (measure_mono (μ := Q) hsub).trans (measure_union_le (μ := Q) _ _)
    rw [hnull, add_zero] at hle
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hnot0) hle
  have hunion : {ω | 0 < L₁ ω} = ⋃ k : ℕ, {ω | 1 / ((k + 1 : ℕ) : ℝ) < L₁ ω} := by
    ext ω
    constructor
    · intro hω
      change 0 < L₁ ω at hω
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hω
      exact Set.mem_iUnion.mpr ⟨k, by simpa [Nat.cast_add, Nat.cast_one] using hk⟩
    · intro hω
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hω
      change 1 / ((k + 1 : ℕ) : ℝ) < L₁ ω at hk
      exact lt_trans (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))) hk
  have hex_k : ∃ k : ℕ, 0 < Q {ω | 1 / ((k + 1 : ℕ) : ℝ) < L₁ ω} := by
    by_contra hnone
    push Not at hnone
    have h0 : ∀ k, Q {ω | 1 / ((k + 1 : ℕ) : ℝ) < L₁ ω} = 0 :=
      fun k ↦ nonpos_iff_eq_zero.mp (hnone k)
    have hQ0 : Q {ω | 0 < L₁ ω} = 0 := by rw [hunion]; exact measure_iUnion_null h0
    exact hbad_pos.ne' hQ0
  obtain ⟨k, hk_pos⟩ := hex_k
  let δ : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
  let A_δ : Set (SampleSpace 𝒳 𝒰 P M.Rset) := {ω | δ < L₁ ω}
  have hδ_pos : 0 < δ := one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))
  have hA_meas : MeasurableSet A_δ := measurableSet_lt measurable_const hL₁_meas
  have hA_real_pos : 0 < Q.real A_δ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hk_pos.ne' (measure_lt_top Q A_δ).ne
  have hL₁_int : Integrable L₁ Q :=
    integrable_bd hL₁_meas B fun ω ↦ by rw [abs_of_nonneg (hL₁_nn ω)]; exact hL₁_le ω
  have hpt (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
      δ * A_δ.indicator (1 : SampleSpace 𝒳 𝒰 P M.Rset → ℝ) ω ≤ L₁ ω := by
    by_cases hm : ω ∈ A_δ
    · rw [Set.indicator_of_mem hm, Pi.one_apply, mul_one]
      exact (hm : δ < L₁ ω).le
    · rw [Set.indicator_of_notMem hm, mul_zero]
      exact hL₁_nn ω
  have hint_A : Integrable (A_δ.indicator (1 : SampleSpace 𝒳 𝒰 P M.Rset → ℝ)) Q :=
    (integrable_const (1 : ℝ)).indicator hA_meas
  have hint_le := integral_mono (hint_A.const_mul δ) hL₁_int hpt
  rw [integral_const_mul, integral_indicator_one hA_meas, hL₁_int_eq] at hint_le
  linarith [mul_pos hδ_pos hA_real_pos]

/-- Unconditional almost-sure vanishing of probabilistic residual regret under uniform
identifiability (`IsUniformlyIdentifiable θ`) and `0 < (π₀ x₀).real {θ}`, without assuming
`HasLimitProbResidualRegret`. -/
theorem probResidualRegret_tendsto_zero (π₀ : Kernel 𝒳 P) [IsMarkovKernel π₀]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) {θ : P} (h_id : M.IsUniformlyIdentifiable θ)
    (x₀ : 𝒳) (hπ₀ : 0 < (π₀ x₀).real {θ}) :
    ∀ᵐ ω ∂trajMeasure M (bayesPosterior M π₀) (thompsonPolicy M hopt) θ x₀,
      Tendsto (fun n ↦ probResidualRegret M (bayesPosterior M π₀) (thompsonPolicy M hopt)
        θ β ν n ω) atTop (𝓝 0) := by
  let π := bayesPosterior M π₀
  let τ := thompsonPolicy M hopt
  let Q := trajMeasure M π τ θ x₀
  let R (n : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) : ℝ := probResidualRegret M π τ θ β ν n ω
  have hR_meas (n : ℕ) : Measurable (R n) :=
    measurable_probResidualRegret M π τ θ β (hopt.ν_measurable θ) n
  have hR_nn (n : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) : 0 ≤ R n ω :=
    probResidualRegret_nonneg M π τ θ hβ0 hβ1 hopt n ω
  have hR_int (n : ℕ) : Integrable (R n) Q :=
    integrable_bd (hR_meas n) (M.rewardBound / (1 - β)) fun ω ↦ by
      rw [abs_of_nonneg (hR_nn n ω)]
      exact probResidualRegret_le M π τ θ hβ0 hβ1 hopt n ω
  obtain ⟨a_θ, _, b_θ, hb_θ, hprop⟩ := proposition1 M π₀ hβ0 hβ1 hopt h_id x₀ hπ₀
  have hbd (n : ℕ) : ∫ ω, R n ω ∂Q ≤
      (2 * M.rewardBound * (1 + β) * a_θ / (1 - β) ^ 2) * Real.exp (-b_θ * (n : ℝ)) := by
    rw [show ∫ ω, R n ω ∂Q = expectedResidualRegret M π τ θ β ν x₀ n from
      integral_probResidualRegret_eq_expectedResidualRegret M π τ θ hβ0 hβ1 hopt x₀ n]
    exact (hprop n).trans_eq (by ring)
  exact ae_tendsto_zero_of_integral_exp_bound R hR_meas hR_nn hR_int hb_θ hbd

/-- `HasLimitProbResidualRegret` holds automatically under uniform identifiability
(`IsUniformlyIdentifiable θ`) and `0 < (π₀ x₀).real {θ}`. -/
theorem hasLimitProbResidualRegret_of_isUniformlyIdentifiable (π₀ : Kernel 𝒳 P)
    [IsMarkovKernel π₀] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : P → 𝒳 → ℝ}
    {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt) {θ : P}
    (h_id : M.IsUniformlyIdentifiable θ) (x₀ : 𝒳) (hπ₀ : 0 < (π₀ x₀).real {θ}) :
    HasLimitProbResidualRegret M (bayesPosterior M π₀) (thompsonPolicy M hopt) θ β ν x₀ :=
  (probResidualRegret_tendsto_zero M π₀ hβ0 hβ1 hopt h_id x₀ hπ₀).mono fun _ hω ↦ ⟨0, hω⟩

end ProbabilisticResidualRegret

end MainBody

/-! ### Joint Non-Vacuity Witness -/

section Witness

/-- Joint non-vacuity witness on a two-state, two-control, two-parameter MDP (`Bool`) with
uniform prior `1 / 2`, simultaneously verifying `IsBellmanOptimal`, `IsUniformlyIdentifiable`,
positive prior, `HasLimitPosterior`, `HasLimitProbResidualRegret`, almost-sure posterior
convergence to `1`, almost-sure probabilistic residual regret convergence to `0`, and parameter
dependence of the optimal policy `μ false false ≠ μ true false`. -/
theorem exists_nondegenerate_completeLearning_witness :
    ∃ (M : ParametricMDP Bool Bool Bool) (π₀ : Kernel Bool Bool) (_ : IsMarkovKernel π₀)
      (ν : Bool → Bool → ℝ) (μ : Bool → Bool → Bool) (hopt : M.IsBellmanOptimal (1 / 2) ν μ),
      M.IsUniformlyIdentifiable false ∧
      (∀ x₀ : Bool, (π₀ x₀).real {false} = 1 / 2 ∧ 0 < (π₀ x₀).real {false}) ∧
      HasLimitPosterior M (bayesPosterior M π₀) (thompsonPolicy M hopt) false false ∧
      HasLimitProbResidualRegret M (bayesPosterior M π₀) (thompsonPolicy M hopt)
        false (1 / 2) ν false ∧
      (∀ᵐ ω ∂trajMeasure M (bayesPosterior M π₀) (thompsonPolicy M hopt) false false,
        Tendsto (fun t ↦ ((bayesPosterior M π₀).kernel t (historyProj t ω)).real {false})
          atTop (𝓝 1)) ∧
      (∀ᵐ ω ∂trajMeasure M (bayesPosterior M π₀) (thompsonPolicy M hopt) false false,
        Tendsto (fun n ↦ probResidualRegret M (bayesPosterior M π₀) (thompsonPolicy M hopt)
          false (1 / 2) ν n ω) atTop (𝓝 0)) ∧
      μ false false ≠ μ true false := by
  let Rset : Set ℝ := {(0 : ℝ), 1}
  have hRset_nonneg : ∀ r ∈ Rset, (0 : ℝ) ≤ r := fun r hr ↦ by
    rcases hr with rfl | rfl <;> norm_num
  have hRset_compact : IsCompact Rset := ((Set.finite_singleton (1 : ℝ)).insert 0).isCompact
  let r₀ : ↥Rset := ⟨0, by simp [Rset]⟩
  let r₁ : ↥Rset := ⟨1, by simp [Rset]⟩
  have hr₀_ne_r₁ : r₀ ≠ r₁ := fun h ↦ by
    have hv := congrArg Subtype.val h
    norm_num [r₀, r₁] at hv
  let lam : Measure ↥Rset := Measure.dirac r₀ + Measure.dirac r₁
  let eta : Measure Bool := Measure.dirac false + Measure.dirac true
  let f : Bool → Bool → Bool → ↥Rset → ℝ := fun γ _ u r ↦
    if γ == u then 1 / 4 + (1 / 2) * (r : ℝ) else 3 / 4 - (1 / 2) * (r : ℝ)
  let q : Bool → Bool → Bool → Bool → ℝ := fun _ _ u y ↦ if y == u then 3 / 4 else 1 / 4
  have hf_meas : ∀ γ, Measurable (fun p : (Bool × Bool) × ↥Rset ↦ f γ p.1.1 p.1.2 p.2) :=
    fun γ ↦ Measurable.ite ((measurableSet_singleton true).preimage
      (Measurable.of_discrete.comp measurable_fst.snd))
      (measurable_const.add (measurable_const.mul (continuous_subtype_val.measurable.comp
        measurable_snd)))
      (measurable_const.sub (measurable_const.mul (continuous_subtype_val.measurable.comp
        measurable_snd)))
  have hf_cont : ∀ γ x u, Continuous (f γ x u) := fun γ x u ↦ by
    dsimp [f]; split_ifs
    · exact continuous_const.add (continuous_const.mul continuous_subtype_val)
    · exact continuous_const.sub (continuous_const.mul continuous_subtype_val)
  have hf_lb : ∀ γ x u r, (1 / 4 : ℝ) ≤ f γ x u r := fun γ x u r ↦ by
    have hr := r.2
    simp only [Rset, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    dsimp [f]; rcases hr with hr | hr <;> split_ifs <;> norm_num [hr]
  have hf_nonneg : ∀ γ x u r, 0 ≤ f γ x u r := fun γ x u r ↦ by linarith [hf_lb γ x u r]
  have hf_lint : ∀ γ x u, ∫⁻ r, ENNReal.ofReal (f γ x u r) ∂lam = 1 := fun γ x u ↦ by
    rw [lintegral_add_measure, lintegral_dirac, lintegral_dirac]
    dsimp [f, r₀, r₁]
    split_ifs <;> · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hq_lb : ∀ γ x u y, (1 / 4 : ℝ) ≤ q γ x u y := fun γ x u y ↦ by
    dsimp [q]; split_ifs <;> norm_num
  have hq_nonneg : ∀ γ x u y, 0 ≤ q γ x u y := fun γ x u y ↦ by linarith [hq_lb γ x u y]
  have hq_lint : ∀ γ x u, ∫⁻ y, ENNReal.ofReal (q γ x u y) ∂eta = 1 := fun γ x u ↦ by
    rw [lintegral_add_measure, lintegral_dirac, lintegral_dirac]
    dsimp [q]; cases u
    · simp only [beq_self_eq_true, Bool.true_beq, ↓reduceIte]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    · simp only [Bool.false_beq, beq_self_eq_true, ↓reduceIte]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  let M : ParametricMDP Bool Bool Bool :=
    { Rset := Rset
      Rset_nonneg := hRset_nonneg
      isCompact_Rset := hRset_compact
      lam := lam
      sigmaFinite_lam := inferInstance
      eta := eta
      sigmaFinite_eta := inferInstance
      admissible := fun _ ↦ Set.univ
      isCompact_admissible := fun _ ↦ isCompact_univ
      admissible_nonempty := fun _ ↦ ⟨false, trivial⟩
      admissible_iUnion_eq_univ := by ext x; simp
      measurableSet_admissiblePairs := by
        rw [show {p : Bool × Bool | p.2 ∈ (Set.univ : Set Bool)} = Set.univ from by simp]
        exact MeasurableSet.univ
      f := f
      f_measurable := hf_meas
      f_continuous := hf_cont
      f_nonneg := hf_nonneg
      f_lintegral_eq_one := hf_lint
      q := q
      q_measurable := fun _ ↦ Measurable.of_discrete
      q_nonneg := hq_nonneg
      q_lintegral_eq_one := hq_lint }
  let ν : Bool → Bool → ℝ := fun _ _ ↦ 3 / 2
  let μ : Bool → Bool → Bool := fun γ _ ↦ γ
  have hbell : ∀ γ x u, M.bellmanEval γ (1 / 2) (ν γ) x u =
      (if γ == u then 3 / 4 else 1 / 4) + 3 / 4 := fun γ x u ↦ by
    rw [ParametricMDP.bellmanEval_def, ParametricMDP.expectedReward_def]
    have hr : ∫ r : ↥Rset, (r : ℝ) * M.f γ x u r ∂lam = if γ == u then 3 / 4 else 1 / 4 := by
      change ∫ r : ↥Rset, (r : ℝ) * f γ x u r ∂(Measure.dirac r₀ + Measure.dirac r₁) = _
      rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
        integral_dirac, integral_dirac]
      dsimp [f, r₀, r₁]; split_ifs <;> norm_num
    have hconst : ∫ y : Bool, ν γ y ∂M.transitionKernel γ (x, u) = 3 / 2 :=
      integral_const_prob _ _
    rw [hr, hconst]; ring
  have hopt : M.IsBellmanOptimal (1 / 2) ν μ :=
    { ν_measurable := fun _ ↦ measurable_const
      ν_bdd := fun _ ↦ ⟨3 / 2, fun _ ↦ by norm_num [ν]⟩
      μ_measurable := fun _ ↦ measurable_const
      μ_admissible := fun _ _ ↦ trivial
      bellman_le := fun γ x u _ ↦ by rw [hbell]; dsimp [ν]; split_ifs <;> norm_num
      bellman_attain := fun γ x ↦ by rw [hbell]; simp [μ, ν]; norm_num }
  have h_id : M.IsUniformlyIdentifiable false :=
    { f_inf_pos := fun γ ↦ by
        have hc : (0 : ℝ) < 1 / 4 := by norm_num
        exact lt_of_lt_of_le hc (le_csInf (Set.range_nonempty _)
          (by rintro _ ⟨p, rfl⟩; exact hf_lb γ p.1 p.2.1 p.2.2))
      q_inf_pos := fun γ ↦ by
        have hc : (0 : ℝ) < 1 / 4 := by norm_num
        exact lt_of_lt_of_le hc (le_csInf (Set.range_nonempty _)
          (by rintro _ ⟨p, rfl⟩; exact hq_lb γ p.1 p.2.1 p.2.2))
      kl_inf_pos := fun γ hγ ↦ by
        have hkl_pos (x u : Bool) : 0 < M.jointKL false γ x u := by
          rw [pos_iff_ne_zero, ne_eq, M.jointKL_eq_zero_iff]
          intro heq
          have hs := congrArg (fun m : Measure (↥Rset × Bool) ↦ m ({r₀} ×ˢ Set.univ)) heq
          rw [M.jointKernel_apply_prod, M.jointKernel_apply_prod,
            measure_univ, measure_univ, mul_one, mul_one,
            M.rewardKernel_apply', M.rewardKernel_apply',
            ← lintegral_indicator (measurableSet_singleton r₀),
            ← lintegral_indicator (measurableSet_singleton r₀)] at hs
          change ∫⁻ r, ({r₀} : Set ↥Rset).indicator (fun r ↦ ENNReal.ofReal (M.f false x u r)) r
              ∂(Measure.dirac r₀ + Measure.dirac r₁) =
            ∫⁻ r, ({r₀} : Set ↥Rset).indicator (fun r ↦ ENNReal.ofReal (M.f γ x u r)) r
              ∂(Measure.dirac r₀ + Measure.dirac r₁) at hs
          rw [lintegral_add_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac,
            lintegral_dirac, lintegral_dirac] at hs
          simp only [Set.mem_singleton_iff, Set.indicator_of_mem, hr₀_ne_r₁.symm,
            not_false_eq_true, Set.indicator_of_notMem, add_zero] at hs
          have hr := congrArg ENNReal.toReal hs
          have hgt : γ = true := by cases γ <;> simp_all
          subst hgt
          cases u <;> norm_num [M, f, r₀] at hr
        have hinner (x : Bool) : 0 < ⨅ u : Bool, M.jointKL false γ x u :=
          (lt_min (hkl_pos x false) (hkl_pos x true)).trans_le
            (le_iInf fun u ↦ by
              cases u with
              | false => exact min_le_left _ _
              | true => exact min_le_right _ _)
        exact (lt_min (hinner false) (hinner true)).trans_le
          (le_iInf fun x ↦ by
            cases x with
            | false => exact min_le_left _ _
            | true => exact min_le_right _ _) }
  let prior : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hprior : IsProbabilityMeasure prior := ⟨by
    simp only [prior, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]; exact ENNReal.add_halves 1⟩
  let π₀ : Kernel Bool Bool := Kernel.const Bool prior
  have hmk : IsMarkovKernel π₀ := inferInstance
  have hπ₀_val : ∀ x₀ : Bool, (π₀ x₀).real {false} = 1 / 2 ∧ 0 < (π₀ x₀).real {false} :=
    fun x₀ ↦ by
      have hhalf : (π₀ x₀).real {false} = 1 / 2 := by
        simp [π₀, prior, measureReal_def]
      exact ⟨hhalf, by rw [hhalf]; norm_num⟩
  refine ⟨M, π₀, hmk, ν, μ, hopt, h_id, hπ₀_val,
    hasLimitPosterior_of_isUniformlyIdentifiable M π₀ hopt h_id false (hπ₀_val false).2,
    hasLimitProbResidualRegret_of_isUniformlyIdentifiable M π₀ (by norm_num) (by norm_num)
      hopt h_id false (hπ₀_val false).2,
    completeLearning M π₀ hopt h_id false (hπ₀_val false).2,
    probResidualRegret_tendsto_zero M π₀ (by norm_num) (by norm_num) hopt h_id false
      (hπ₀_val false).2, ?_⟩
  simp [μ]

end Witness

end Papers.arxiv_2405_08253
