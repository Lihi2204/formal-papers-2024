module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stewart N. Ethier, "Variance reduction in
   Texas hold'em and in video poker", arXiv:2409.03607, https://arxiv.org/abs/2409.03607.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import TauCeti.Probability.Exchangeability.Basic

/-!
# Exchangeability and Conditional Variance Decomposition

This module formalizes the general probabilistic framework underlying Sections 2 and 3 of
Stewart N. Ethier, "Variance reduction in Texas hold'em and in video poker" (`arXiv:2409.03607`),
under standard Lean axioms.

## Main declarations

- `sampleMean`: arithmetic mean `(∑ i : Fin n, R i ω) / n` of `n` random variables.
- `IsExchangeable`: permutation invariance of the joint law of `R : Fin n → Ω → ℝ`, together with
  the bridge `isExchangeable_iff_exchangeableAt` to `TauCeti.Probability.ExchangeableAt`.
- `exchangeable_integral_sampleMean`, `exchangeable_variance_sampleMean`,
  `exchangeable_variance_sampleMean_le`, `exchangeable_variance_sampleMean_lt`: mean preservation,
  variance decomposition, and the nonpositive/negative-covariance bounds for exchangeable sequences.
- `vDeal`, `vDraw`, `variance_eq_vDeal_add_vDraw`: decomposition of `Var[X; μ]` into the
  variance explained by the conditioning σ-algebra (`Var[μ[X | m]; μ]`) and the expected
  conditional variance (`μ[Var[X; μ | m]]`).
- `IsCondIID`, `IsCondIID.of_iCondIndepFun`: conditionally identically distributed and pairwise
  conditionally uncorrelated sequences given a sub-σ-algebra `m ≤ m₀`, together with a bridge from
  Mathlib's `iCondIndepFun`.
- `condIID_integral_sampleMean`, `condIID_variance_sampleMean_one`,
  `condIID_variance_sampleMean_two`, `condIID_variance_sampleMean_three`,
  `condIID_variance_sampleMean_four`, `condIID_variance_sum_div_n`, `vDeal_eq_covariance`:
  all multi-play variance identities and the nonnegativity of pairwise covariance.

## Source correspondence

- `\eqref{samplemean-2}` and `\eqref{samplemean}`: `sampleMean`.
- `\eqref{mean-formula}`: `exchangeable_integral_sampleMean`.
- `\eqref{variance-formula}`: `exchangeable_variance_sampleMean` (and
  `exchangeable_variance_sampleMean_of_one_le`).
- `\eqref{bound}`: `exchangeable_variance_sampleMean_le` and `exchangeable_variance_sampleMean_lt`.
- `\eqref{totalvariance}`: `vDeal`, `vDraw`, and `variance_eq_vDeal_add_vDraw`.
- `\eqref{ERbar}`: `condIID_integral_sampleMean`.
- `\eqref{VarRbar-1}`: `condIID_variance_sampleMean_one`.
- `\eqref{VarRbar-2}`: `condIID_variance_sampleMean_two`.
- `\eqref{VarRbar-3}`: `condIID_variance_sampleMean_three`.
- `\eqref{VarRbar-4}`: `condIID_variance_sampleMean_four`.
- `\eqref{VarHannum}`: `condIID_variance_sum_div_n`, `condIID_variance_sum_div_n_cov`, and
  `condIID_variance_sum_div_n_mono`.
- `\eqref{identity}`: `vDeal_eq_covariance` and `covariance_nonneg_of_condIID`.

Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2409_03607

open MeasureTheory ProbabilityTheory Finset
open scoped MeasureTheory ProbabilityTheory ENNReal

section SampleMean

variable {Ω : Type*}

/-- The sample mean `(R 0 + ⋯ + R (n - 1)) / n` of `n` real-valued random variables. -/
noncomputable def sampleMean {n : ℕ} (R : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i : Fin n, R i ω) / (n : ℝ)

@[simp]
lemma sampleMean_apply {n : ℕ} (R : Fin n → Ω → ℝ) (ω : Ω) :
    sampleMean R ω = (∑ i : Fin n, R i ω) / (n : ℝ) := rfl

lemma sampleMean_eq_inv_mul_sum {n : ℕ} (R : Fin n → Ω → ℝ) :
    sampleMean R = fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, R i ω := by
  ext ω
  simp [sampleMean, div_eq_inv_mul]

variable [MeasurableSpace Ω] {μ : Measure Ω}

lemma measurable_sampleMean {n : ℕ} {R : Fin n → Ω → ℝ} (hR : ∀ i, Measurable (R i)) :
    Measurable (sampleMean R) :=
  (Finset.measurable_sum univ fun i _ ↦ hR i).div_const _

lemma aestronglyMeasurable_sampleMean {n : ℕ} {R : Fin n → Ω → ℝ}
    (hR : ∀ i, AEStronglyMeasurable (R i) μ) :
    AEStronglyMeasurable (sampleMean R) μ := by
  have hsum : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ (univ : Finset (Fin n)), R i ω) μ := by
    induction (univ : Finset (Fin n)) using Finset.induction with
    | empty => simpa using aestronglyMeasurable_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hR a).add ih
  rw [sampleMean_eq_inv_mul_sum]
  exact aestronglyMeasurable_const.mul hsum

lemma integrable_sampleMean {n : ℕ} {R : Fin n → Ω → ℝ} (hR : ∀ i, Integrable (R i) μ) :
    Integrable (sampleMean R) μ :=
  (integrable_finsetSum univ fun i _ ↦ hR i).div_const _

lemma memLp_sampleMean {n : ℕ} {R : Fin n → Ω → ℝ} {p : ℝ≥0∞} (hR : ∀ i, MemLp (R i) p μ) :
    MemLp (sampleMean R) p μ := by
  rw [sampleMean_eq_inv_mul_sum]
  simp_rw [← Finset.sum_apply]
  exact (memLp_finsetSum' univ fun i _ ↦ hR i).const_mul _

lemma integral_sampleMean {n : ℕ} {R : Fin n → Ω → ℝ} (hR : ∀ i, Integrable (R i) μ) :
    μ[sampleMean R] = (∑ i : Fin n, μ[R i]) / (n : ℝ) := by
  simp only [sampleMean, integral_div]
  rw [integral_finsetSum univ fun i _ ↦ hR i]

lemma variance_sampleMean [IsFiniteMeasure μ] {n : ℕ} {R : Fin n → Ω → ℝ}
    (hR : ∀ i, MemLp (R i) 2 μ) :
    Var[sampleMean R; μ] = (∑ i : Fin n, ∑ j : Fin n, cov[R i, R j; μ]) / (n : ℝ) ^ 2 := by
  rw [sampleMean_eq_inv_mul_sum, variance_const_mul, ← variance_fun_sum hR, inv_pow,
    div_eq_inv_mul]

end SampleMean

section Exchangeability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A finite sequence `R : Fin n → Ω → ℝ` is exchangeable under `μ` if every permutation of its
coordinates preserves its joint distribution. -/
def IsExchangeable {n : ℕ} (R : Fin n → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), IdentDistrib (fun ω i ↦ R (σ i) ω) (fun ω i ↦ R i ω) μ μ

namespace IsExchangeable

lemma aemeasurable {n : ℕ} {R : Fin n → Ω → ℝ} (h : IsExchangeable R μ) (i : Fin n) :
    AEMeasurable (R i) μ :=
  (measurable_pi_apply i).comp_aemeasurable (h (Equiv.refl _)).aemeasurable_snd

/-- Any two coordinates of an exchangeable sequence are identically distributed. -/
lemma identDistrib_coord {n : ℕ} {R : Fin n → Ω → ℝ} (h : IsExchangeable R μ) (i j : Fin n) :
    IdentDistrib (R i) (R j) μ μ := by
  have hperm := (h (Equiv.swap j i)).comp (measurable_pi_apply j)
  simpa [Function.comp_def, Equiv.swap_apply_left] using hperm

lemma integral_eq {n : ℕ} {R : Fin n → Ω → ℝ} (h : IsExchangeable R μ) (i j : Fin n) :
    μ[R i] = μ[R j] :=
  (h.identDistrib_coord i j).integral_eq

lemma integrable {n : ℕ} {R : Fin n → Ω → ℝ} (h : IsExchangeable R μ) {i : Fin n}
    (hi : Integrable (R i) μ) (j : Fin n) : Integrable (R j) μ :=
  (h.identDistrib_coord i j).integrable_snd hi

lemma memLp {n : ℕ} {R : Fin n → Ω → ℝ} {p : ℝ≥0∞} (h : IsExchangeable R μ) {i : Fin n}
    (hi : MemLp (R i) p μ) (j : Fin n) : MemLp (R j) p μ :=
  (h.identDistrib_coord i j).memLp_snd hi

lemma variance_eq {n : ℕ} {R : Fin n → Ω → ℝ} (h : IsExchangeable R μ) (i j : Fin n) :
    Var[R i; μ] = Var[R j; μ] :=
  (h.identDistrib_coord i j).variance_eq

/-- Any two ordered pairs of distinct coordinates in an exchangeable sequence have the same joint
distribution. -/
lemma identDistrib_pair {n : ℕ} {R : Fin n → Ω → ℝ} (h : IsExchangeable R μ)
    {i₁ j₁ i₂ j₂ : Fin n} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    IdentDistrib (fun ω ↦ (R i₁ ω, R j₁ ω)) (fun ω ↦ (R i₂ ω, R j₂ ω)) μ μ := by
  let τ₁ : Equiv.Perm (Fin n) := Equiv.swap i₂ i₁
  have hτ₁_ne : τ₁ j₂ ≠ i₁ := by
    intro h_eq
    have : τ₁ j₂ = τ₁ i₂ := h_eq.trans (Equiv.swap_apply_left i₂ i₁).symm
    exact h₂ (τ₁.injective this).symm
  let τ₂ : Equiv.Perm (Fin n) := Equiv.swap (τ₁ j₂) j₁
  let σ : Equiv.Perm (Fin n) := τ₁.trans τ₂
  have hσ_i : σ i₂ = i₁ := by
    have hsw : τ₂ i₁ = i₁ := Equiv.swap_apply_of_ne_of_ne hτ₁_ne.symm h₁
    simp [σ, τ₁, hsw]
  have hσ_j : σ j₂ = j₁ := by
    simp [σ, τ₂]
  have hcomp := (h σ).comp ((measurable_pi_apply i₂).prodMk (measurable_pi_apply j₂))
  simpa [Function.comp_def, hσ_i, hσ_j] using hcomp

/-- Any two distinct coordinates of an exchangeable sequence have the same covariance. -/
lemma covariance_eq {n : ℕ} {R : Fin n → Ω → ℝ} (h : IsExchangeable R μ)
    {i₁ j₁ i₂ j₂ : Fin n} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    cov[R i₁, R j₁; μ] = cov[R i₂, R j₂; μ] := by
  have hpair := h.identDistrib_pair h₁ h₂
  have hm₁ : μ[R i₁] = μ[R i₂] := h.integral_eq i₁ i₂
  have hm₂ : μ[R j₁] = μ[R j₂] := h.integral_eq j₁ j₂
  let φ : ℝ × ℝ → ℝ := fun p ↦ (p.1 - μ[R i₂]) * (p.2 - μ[R j₂])
  have hφ : Measurable φ := by fun_prop
  have hint := (hpair.comp hφ).integral_eq
  simpa [covariance, φ, hm₁, hm₂] using hint

end IsExchangeable

/-- Mean of the sample mean of an exchangeable sequence (`\eqref{mean-formula}`). -/
theorem exchangeable_integral_sampleMean {n : ℕ} (hn : 1 ≤ n) {R : Fin n → Ω → ℝ}
    (hEx : IsExchangeable R μ) (hR₀ : Integrable (R ⟨0, by omega⟩) μ) :
    μ[sampleMean R] = μ[R ⟨0, by omega⟩] := by
  have hR : ∀ i, Integrable (R i) μ := fun i ↦ hEx.integrable hR₀ i
  rw [integral_sampleMean hR]
  have hsum : ∑ i : Fin n, μ[R i] = (n : ℝ) * μ[R ⟨0, by omega⟩] := by
    simp_rw [hEx.integral_eq _ ⟨0, by omega⟩]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Variance of the sample mean of an exchangeable sequence for `1 ≤ n`, expressed using a
reference covariance parameter `c` equal to `cov[R 0, R 1; μ]` whenever `2 ≤ n`. -/
theorem exchangeable_variance_sampleMean_of_one_le [IsFiniteMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    {R : Fin n → Ω → ℝ} (hEx : IsExchangeable R μ) (hR₀ : MemLp (R ⟨0, by omega⟩) 2 μ)
    (c : ℝ) (hc : ∀ (_h2 : 2 ≤ n), c = cov[R ⟨0, by omega⟩, R ⟨1, by omega⟩; μ]) :
    Var[sampleMean R; μ] = Var[R ⟨0, by omega⟩; μ] / (n : ℝ) + (1 - 1 / (n : ℝ)) * c := by
  have hR : ∀ i, MemLp (R i) 2 μ := fun i ↦ hEx.memLp hR₀ i
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases Nat.eq_or_lt_of_le hn with rfl | h2
  · rw [variance_sampleMean hR, Fin.sum_univ_one, Fin.sum_univ_one,
      covariance_self (hR 0).aemeasurable]
    simp
  · have h2' : 2 ≤ n := h2
    rw [hc h2', variance_sampleMean hR]
    have hinner : ∀ i : Fin n,
        (∑ j : Fin n, cov[R i, R j; μ]) =
          Var[R ⟨0, by omega⟩; μ] + ((n : ℝ) - 1) * cov[R ⟨0, by omega⟩, R ⟨1, by omega⟩; μ] := by
      intro i
      rw [← Finset.add_sum_erase univ _ (Finset.mem_univ i)]
      have hdiag : cov[R i, R i; μ] = Var[R ⟨0, by omega⟩; μ] := by
        rw [covariance_self (hR i).aemeasurable, hEx.variance_eq i ⟨0, by omega⟩]
      have hoff : (∑ j ∈ univ.erase i, cov[R i, R j; μ]) =
          ((n : ℝ) - 1) * cov[R ⟨0, by omega⟩, R ⟨1, by omega⟩; μ] := by
        have hterm : ∀ j ∈ univ.erase i,
            cov[R i, R j; μ] = cov[R ⟨0, by omega⟩, R ⟨1, by omega⟩; μ] := by
          intro j hj
          have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          exact hEx.covariance_eq hij (by simp)
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
      rw [hdiag, hoff]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- Variance of the sample mean of an exchangeable sequence for `2 ≤ n`
(`\eqref{variance-formula}`). -/
theorem exchangeable_variance_sampleMean [IsFiniteMeasure μ] {n : ℕ} (hn : 2 ≤ n)
    {R : Fin n → Ω → ℝ} (hEx : IsExchangeable R μ) (hR₀ : MemLp (R ⟨0, by omega⟩) 2 μ) :
    Var[sampleMean R; μ] =
      Var[R ⟨0, by omega⟩; μ] / (n : ℝ) +
        (1 - 1 / (n : ℝ)) * cov[R ⟨0, by omega⟩, R ⟨1, by omega⟩; μ] :=
  exchangeable_variance_sampleMean_of_one_le (by omega) hEx hR₀ _ fun _ ↦ rfl

/-- When pairwise covariance is nonpositive, running it `n` times gives variance at most
`Var(R_1) / n` (`\eqref{bound}`). -/
theorem exchangeable_variance_sampleMean_le [IsFiniteMeasure μ] {n : ℕ} (hn : 2 ≤ n)
    {R : Fin n → Ω → ℝ} (hEx : IsExchangeable R μ) (hR₀ : MemLp (R ⟨0, by omega⟩) 2 μ)
    (hcov : cov[R ⟨0, by omega⟩, R ⟨1, by omega⟩; μ] ≤ 0) :
    Var[sampleMean R; μ] ≤ Var[R ⟨0, by omega⟩; μ] / (n : ℝ) := by
  rw [exchangeable_variance_sampleMean hn hEx hR₀]
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hfac : 0 ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn_pos]
    exact hn_ge
  linarith [mul_nonpos_of_nonneg_of_nonpos hfac hcov]

/-- When pairwise covariance is strictly negative and `2 ≤ n`, running it `n` times reduces
variance strictly below `Var(R_1) / n` (Section 2, `\eqref{variance-formula}`). -/
theorem exchangeable_variance_sampleMean_lt [IsFiniteMeasure μ] {n : ℕ} (hn : 2 ≤ n)
    {R : Fin n → Ω → ℝ} (hEx : IsExchangeable R μ) (hR₀ : MemLp (R ⟨0, by omega⟩) 2 μ)
    (hcov : cov[R ⟨0, by omega⟩, R ⟨1, by omega⟩; μ] < 0) :
    Var[sampleMean R; μ] < Var[R ⟨0, by omega⟩; μ] / (n : ℝ) := by
  rw [exchangeable_variance_sampleMean hn hEx hR₀]
  have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hfac : 0 < 1 - 1 / (n : ℝ) := by
    rw [sub_pos, div_lt_one hn_pos]
    exact hn_gt
  linarith [mul_neg_of_pos_of_neg hfac hcov]

/-- `IsExchangeable` on the first `n` coordinates agrees with `TauCeti.Probability.ExchangeableAt`
together with coordinatewise a.e.-measurability. -/
theorem isExchangeable_iff_exchangeableAt {n : ℕ} {R : ℕ → Ω → ℝ} :
    IsExchangeable (fun i : Fin n ↦ R i.val) μ ↔
      TauCeti.Probability.ExchangeableAt μ R n ∧ ∀ i : Fin n, AEMeasurable (R i.val) μ := by
  constructor
  · intro h
    refine ⟨fun σ ↦ ?_, fun i ↦ ?_⟩
    · rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.prefixLaw_def,
        TauCeti.Probability.blockLaw_def]
      exact (h σ).map_eq
    · exact (measurable_pi_apply i).comp_aemeasurable (h (Equiv.refl _)).aemeasurable_snd
  · rintro ⟨hEx, hMeas⟩ σ
    refine ⟨AEMeasurable.of_eval (fun i ↦ hMeas (σ i)), AEMeasurable.of_eval hMeas, ?_⟩
    have hσ := hEx σ
    rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.prefixLaw_def,
      TauCeti.Probability.blockLaw_def] at hσ
    exact hσ

end Exchangeability

section TotalVariance

variable {Ω : Type*} {m₀ m : MeasurableSpace Ω} {μ : Measure[m₀] Ω}

/-- Variance explained by the conditioning σ-algebra `m`: `V_deal = Var(E[X | m])`. -/
noncomputable def vDeal (m : MeasurableSpace Ω) (X : Ω → ℝ) (μ : Measure[m₀] Ω) : ℝ :=
  Var[μ[X | m]; μ]

lemma vDeal_def (m : MeasurableSpace Ω) (X : Ω → ℝ) (μ : Measure[m₀] Ω) :
    vDeal m X μ = Var[μ[X | m]; μ] :=
  rfl

/-- Expected residual variance given `m`: `V_draw = E[Var(X | m)]`. -/
noncomputable def vDraw (m : MeasurableSpace Ω) (X : Ω → ℝ) (μ : Measure[m₀] Ω) : ℝ :=
  μ[Var[X; μ | m]]

lemma vDraw_def (m : MeasurableSpace Ω) (X : Ω → ℝ) (μ : Measure[m₀] Ω) :
    vDraw m X μ = μ[Var[X; μ | m]] :=
  rfl

lemma vDeal_nonneg (m : MeasurableSpace Ω) (X : Ω → ℝ) (μ : Measure[m₀] Ω) :
    0 ≤ vDeal m X μ :=
  variance_nonneg _ _

lemma vDraw_nonneg (m : MeasurableSpace Ω) (X : Ω → ℝ) (μ : Measure[m₀] Ω) :
    0 ≤ vDraw m X μ := by
  refine integral_nonneg_of_ae ?_
  exact condExp_nonneg (ae_of_all μ fun _ ↦ sq_nonneg _)

/-- Law of total variance decomposing `Var(X)` into `V_deal + V_draw` (`\eqref{totalvariance}`). -/
theorem variance_eq_vDeal_add_vDraw (hm : m ≤ m₀) [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : MemLp X 2 μ) :
    Var[X; μ] = vDeal m X μ + vDraw m X μ := by
  rw [vDeal, vDraw, add_comm]
  exact (ProbabilityTheory.integral_condVar_add_variance_condExp hm hX).symm

end TotalVariance

section CondIID

variable {Ω : Type*} {m₀ m : MeasurableSpace Ω} {μ : Measure[m₀] Ω}

/-- A finite sequence `R : Fin n → Ω → ℝ` is conditionally identically distributed and pairwise
conditionally uncorrelated given a σ-algebra `m` under `μ`. -/
structure IsCondIID (m : MeasurableSpace Ω) {n : ℕ} (R : Fin n → Ω → ℝ) (μ : Measure[m₀] Ω) :
    Prop where
  measurable : ∀ i, Measurable[m₀] (R i)
  memLp_two : ∀ i, MemLp (R i) 2 μ
  condExp_eq : ∀ i j, μ[R i | m] =ᵐ[μ] μ[R j | m]
  condVar_eq : ∀ i j, Var[R i; μ | m] =ᵐ[μ] Var[R j; μ | m]
  condExp_mul_eq : ∀ i j, i ≠ j → μ[R i * R j | m] =ᵐ[μ] μ[R i | m] * μ[R j | m]

namespace IsCondIID

lemma integral_eq (hm : m ≤ m₀) [IsProbabilityMeasure μ] {n : ℕ} {R : Fin n → Ω → ℝ}
    (h : IsCondIID m R μ) (i j : Fin n) :
    μ[R i] = μ[R j] := by
  rw [← integral_condExp (m := m) (m₀ := m₀) hm, integral_congr_ae (μ := μ) (h.condExp_eq i j),
    integral_condExp (m := m) (m₀ := m₀) hm]

lemma variance_eq (hm : m ≤ m₀) [IsProbabilityMeasure μ] {n : ℕ} {R : Fin n → Ω → ℝ}
    (h : IsCondIID m R μ) (i j : Fin n) :
    Var[R i; μ] = Var[R j; μ] := by
  rw [variance_eq_vDeal_add_vDraw hm (h.memLp_two i),
    variance_eq_vDeal_add_vDraw hm (h.memLp_two j)]
  simp only [vDeal, vDraw]
  rw [variance_congr (h.condExp_eq i j), integral_congr_ae (h.condVar_eq i j)]

/-- For distinct indices in a conditionally i.i.d. sequence, the unconditional covariance equals
the variance explained by the conditioning σ-algebra (`\eqref{identity}`). -/
lemma covariance_eq_vDeal (hm : m ≤ m₀) [IsProbabilityMeasure μ] {n : ℕ} {R : Fin n → Ω → ℝ}
    (h : IsCondIID m R μ) {i j : Fin n} (hij : i ≠ j) :
    cov[R i, R j; μ] = vDeal m (R i) μ := by
  rw [covariance_eq_sub (h.memLp_two i) (h.memLp_two j), vDeal,
    variance_eq_sub ((h.memLp_two i).condExp one_le_two)]
  have hprod : μ[R i * R j] = μ[μ[R i | m] ^ 2] := by
    calc μ[R i * R j]
        = μ[μ[R i * R j | m]] := (integral_condExp (m := m) (m₀ := m₀) hm).symm
      _ = μ[μ[R i | m] ^ 2] := by
          refine integral_congr_ae ?_
          filter_upwards [h.condExp_mul_eq i j hij, h.condExp_eq j i] with ω hω₁ hω₂
          simp [hω₁, hω₂, sq]
  have hmean : μ[R i] * μ[R j] = μ[μ[R i | m]] ^ 2 := by
    rw [h.integral_eq hm j i, integral_condExp (m := m) (m₀ := m₀) hm, sq]
  rw [hprod, hmean]

end IsCondIID

/-- Identity `Var(E[R_1 | X]) = Cov(R_1, R_2)` (`\eqref{identity}`). -/
theorem vDeal_eq_covariance (hm : m ≤ m₀) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n)
    {R : Fin n → Ω → ℝ} (h : IsCondIID m R μ) :
    vDeal m (R ⟨0, by omega⟩) μ = cov[R ⟨0, by omega⟩, R ⟨1, by omega⟩; μ] :=
  (h.covariance_eq_vDeal hm (by simp)).symm

/-- Pairwise covariance of a conditionally i.i.d. sequence is nonnegative. -/
theorem covariance_nonneg_of_condIID (hm : m ≤ m₀) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n)
    {R : Fin n → Ω → ℝ} (h : IsCondIID m R μ) :
    0 ≤ cov[R ⟨0, by omega⟩, R ⟨1, by omega⟩; μ] := by
  rw [← vDeal_eq_covariance hm hn h]
  exact vDeal_nonneg m _ μ

/-- Mean of the sum of `n` conditionally i.i.d. returns. -/
theorem condIID_integral_sum (hm : m ≤ m₀) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    {R : Fin n → Ω → ℝ} (h : IsCondIID m R μ) :
    μ[∑ i : Fin n, R i] = (n : ℝ) * μ[R ⟨0, by omega⟩] := by
  simp_rw [Finset.sum_apply]
  rw [integral_finsetSum univ fun i _ ↦ (h.memLp_two i).integrable one_le_two]
  simp_rw [h.integral_eq hm _ ⟨0, by omega⟩]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Variance of the sum of `n` conditionally i.i.d. returns:
`Var(R_1 + ⋯ + R_n) = n^2 V_deal + n V_draw`. -/
theorem condIID_variance_sum (hm : m ≤ m₀) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    {R : Fin n → Ω → ℝ} (h : IsCondIID m R μ) :
    Var[∑ i : Fin n, R i; μ] =
      (n : ℝ) ^ 2 * vDeal m (R ⟨0, by omega⟩) μ + (n : ℝ) * vDraw m (R ⟨0, by omega⟩) μ := by
  rw [variance_sum fun i ↦ h.memLp_two i]
  have hinner : ∀ i : Fin n,
      (∑ j : Fin n, cov[R i, R j; μ]) =
        (n : ℝ) * vDeal m (R ⟨0, by omega⟩) μ + vDraw m (R ⟨0, by omega⟩) μ := by
    intro i
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ i)]
    have hdiag : cov[R i, R i; μ] =
        vDeal m (R ⟨0, by omega⟩) μ + vDraw m (R ⟨0, by omega⟩) μ := by
      rw [covariance_self (h.memLp_two i).aemeasurable, h.variance_eq hm i ⟨0, by omega⟩,
        variance_eq_vDeal_add_vDraw hm (h.memLp_two ⟨0, by omega⟩)]
    have hoff : (∑ j ∈ univ.erase i, cov[R i, R j; μ]) =
        ((n : ℝ) - 1) * vDeal m (R ⟨0, by omega⟩) μ := by
      have hterm : ∀ j ∈ univ.erase i, cov[R i, R j; μ] = vDeal m (R ⟨0, by omega⟩) μ := by
        intro j hj
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        rw [h.covariance_eq_vDeal hm hij]
        exact variance_congr (h.condExp_eq i ⟨0, by omega⟩)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
    rw [hdiag, hoff]
    ring
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Mean return per unit bet in `n`-play video poker (`\eqref{ERbar}`). -/
theorem condIID_integral_sampleMean (hm : m ≤ m₀) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    {R : Fin n → Ω → ℝ} (h : IsCondIID m R μ) :
    μ[sampleMean R] = μ[R ⟨0, by omega⟩] := by
  rw [@integral_sampleMean Ω m₀ μ n R fun i ↦ (h.memLp_two i).integrable one_le_two]
  simp_rw [h.integral_eq hm _ ⟨0, by omega⟩]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- First formula for the variance of the sample mean in `n`-play video poker
(`\eqref{VarRbar-1}`): `Var((R_1 + ⋯ + R_n) / n) = V_deal + V_draw / n`. -/
theorem condIID_variance_sampleMean_one (hm : m ≤ m₀) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    {R : Fin n → Ω → ℝ} (h : IsCondIID m R μ) :
    Var[sampleMean R; μ] =
      vDeal m (R ⟨0, by omega⟩) μ + vDraw m (R ⟨0, by omega⟩) μ / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_eq : (fun ω ↦ ∑ i : Fin n, R i ω) = ∑ i : Fin n, R i := by
    ext ω
    simp
  rw [sampleMean_eq_inv_mul_sum, variance_const_mul, hsum_eq, condIID_variance_sum hm hn h]
  field_simp

/-- Second formula for the variance of the sample mean in `n`-play video poker
(`\eqref{VarRbar-2}`): `Var((R_1 + ⋯ + R_n) / n) = Var(R_1) - (1 - 1 / n) V_draw`. -/
theorem condIID_variance_sampleMean_two (hm : m ≤ m₀) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    {R : Fin n → Ω → ℝ} (h : IsCondIID m R μ) :
    Var[sampleMean R; μ] =
      Var[R ⟨0, by omega⟩; μ] - (1 - 1 / (n : ℝ)) * vDraw m (R ⟨0, by omega⟩) μ := by
  rw [condIID_variance_sampleMean_one hm hn h,
    variance_eq_vDeal_add_vDraw hm (h.memLp_two ⟨0, by omega⟩)]
  ring

/-- Third formula for the variance of the sample mean in `n`-play video poker
(`\eqref{VarRbar-3}`): `Var((R_1 + ⋯ + R_n) / n) = Var(R_1) / n + (1 - 1 / n) V_deal`. -/
theorem condIID_variance_sampleMean_three (hm : m ≤ m₀) [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 1 ≤ n) {R : Fin n → Ω → ℝ} (h : IsCondIID m R μ) :
    Var[sampleMean R; μ] =
      Var[R ⟨0, by omega⟩; μ] / (n : ℝ) +
        (1 - 1 / (n : ℝ)) * vDeal m (R ⟨0, by omega⟩) μ := by
  rw [condIID_variance_sampleMean_one hm hn h,
    variance_eq_vDeal_add_vDraw hm (h.memLp_two ⟨0, by omega⟩)]
  ring

/-- Fourth formula for the variance of the sample mean in `n`-play video poker
(`\eqref{VarRbar-4}`): `Var((R_1 + ⋯ + R_n) / n) = Var(R_1) / n + (1 - 1 / n) Cov(R_1, R_2)`. -/
theorem condIID_variance_sampleMean_four (hm : m ≤ m₀) [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 2 ≤ n) {R : Fin n → Ω → ℝ} (h : IsCondIID m R μ) :
    Var[sampleMean R; μ] =
      Var[R ⟨0, by omega⟩; μ] / (n : ℝ) +
        (1 - 1 / (n : ℝ)) * cov[R ⟨0, by omega⟩, R ⟨1, by omega⟩; μ] := by
  rw [condIID_variance_sampleMean_three hm (by omega) h, vDeal_eq_covariance hm hn h]

/-- Variance of the sum divided by `n` (`\eqref{VarHannum}`, first equality):
`Var(R_1 + ⋯ + R_n) / n = Var(R_1) + (n - 1) V_deal`. -/
theorem condIID_variance_sum_div_n (hm : m ≤ m₀) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    {R : Fin n → Ω → ℝ} (h : IsCondIID m R μ) :
    Var[∑ i : Fin n, R i; μ] / (n : ℝ) =
      Var[R ⟨0, by omega⟩; μ] + ((n : ℝ) - 1) * vDeal m (R ⟨0, by omega⟩) μ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [condIID_variance_sum hm hn h, variance_eq_vDeal_add_vDraw hm (h.memLp_two ⟨0, by omega⟩)]
  field_simp
  ring

/-- Variance of the sum divided by `n` in terms of covariance (`\eqref{VarHannum}`, second
equality): `Var(R_1 + ⋯ + R_n) / n = Var(R_1) + (n - 1) Cov(R_1, R_2)`. -/
theorem condIID_variance_sum_div_n_cov (hm : m ≤ m₀) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n)
    {R : Fin n → Ω → ℝ} (h : IsCondIID m R μ) :
    Var[∑ i : Fin n, R i; μ] / (n : ℝ) =
      Var[R ⟨0, by omega⟩; μ] +
        ((n : ℝ) - 1) * cov[R ⟨0, by omega⟩, R ⟨1, by omega⟩; μ] := by
  rw [condIID_variance_sum_div_n hm (by omega) h, vDeal_eq_covariance hm hn h]

/-- Monotonicity of `Var(R_1 + ⋯ + R_n) / n` in `n` (`\eqref{VarHannum}`). -/
theorem condIID_variance_sum_div_n_mono (hm : m ≤ m₀) [IsProbabilityMeasure μ] {R : ℕ → Ω → ℝ}
    (h : ∀ n : ℕ, IsCondIID m (fun i : Fin n ↦ R i.val) μ)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₁₂ : n₁ ≤ n₂) :
    Var[∑ i : Fin n₁, R i.val; μ] / (n₁ : ℝ) ≤
      Var[∑ i : Fin n₂, R i.val; μ] / (n₂ : ℝ) := by
  rw [condIID_variance_sum_div_n hm hn₁ (h n₁),
    condIID_variance_sum_div_n hm (hn₁.trans hn₁₂) (h n₂)]
  have hle : (n₁ : ℝ) - 1 ≤ (n₂ : ℝ) - 1 := by
    have : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr hn₁₂
    linarith
  linarith [mul_le_mul_of_nonneg_right hle (vDeal_nonneg m (R 0) μ)]

end CondIID

section CondIIDBridge

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] [instSB : StandardBorelSpace Ω]

/-- Any conditionally independent sequence with identical conditional distributions given `m`
satisfies `IsCondIID`. -/
theorem IsCondIID.of_iCondIndepFun :
    ∀ {m : MeasurableSpace Ω} (hm : m ≤ m₀) {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
      {n : ℕ} {R : Fin n → Ω → ℝ},
      (∀ i, Measurable[m₀] (R i)) → (∀ i, MemLp (R i) 2 μ) →
      @iCondIndepFun Ω (Fin n) m m₀ instSB hm (fun _ ↦ ℝ)
        (fun _ ↦ inferInstance) R μ inferInstance →
      (∀ i j, (condExpKernel (mΩ := m₀) μ m).map (R i) =ᵐ[μ.trim hm]
        (condExpKernel (mΩ := m₀) μ m).map (R j)) →
      IsCondIID m R μ := by
  intro m hm μ _ n R hMeas hMemLp hIndep hLaw
  have : MeasurableSpace Ω := m₀
  refine ⟨hMeas, hMemLp, ?_, ?_, ?_⟩
  · intro i j
    have hLaw' := ae_of_ae_trim hm (hLaw i j)
    filter_upwards [condExp_ae_eq_integral_condExpKernel (mΩ := m₀) hm
        ((hMemLp i).integrable one_le_two),
      condExp_ae_eq_integral_condExpKernel (mΩ := m₀) hm
        ((hMemLp j).integrable one_le_two),
      hLaw'] with ω hi hj hω
    simp only [Kernel.map_apply _ (hMeas i), Kernel.map_apply _ (hMeas j)] at hω
    rw [hi, hj]
    change ∫ y, id (R i y) ∂(condExpKernel (mΩ := m₀) μ m ω) =
      ∫ y, id (R j y) ∂(condExpKernel (mΩ := m₀) μ m ω)
    rw [← integral_map (m := m₀) (hMeas i).aemeasurable aestronglyMeasurable_id,
      ← integral_map (m := m₀) (hMeas j).aemeasurable aestronglyMeasurable_id, hω]
  · intro i j
    have hLaw' := ae_of_ae_trim hm (hLaw i j)
    have hsq : μ[R i ^ 2 | m] =ᵐ[μ] μ[R j ^ 2 | m] := by
      filter_upwards [condExp_ae_eq_integral_condExpKernel (mΩ := m₀) hm (hMemLp i).integrable_sq,
        condExp_ae_eq_integral_condExpKernel (mΩ := m₀) hm (hMemLp j).integrable_sq,
        hLaw'] with ω hi hj hω
      simp only [Kernel.map_apply _ (hMeas i), Kernel.map_apply _ (hMeas j)] at hω
      change μ[R i ^ 2 | m] ω = _ at hi
      change μ[R j ^ 2 | m] ω = _ at hj
      rw [hi, hj]
      change ∫ y, (fun x : ℝ ↦ x ^ 2) (R i y) ∂(condExpKernel (mΩ := m₀) μ m ω) =
        ∫ y, (fun x : ℝ ↦ x ^ 2) (R j y) ∂(condExpKernel (mΩ := m₀) μ m ω)
      rw [← integral_map (m := m₀) (f := fun x : ℝ ↦ x ^ 2) (hMeas i).aemeasurable (by fun_prop),
        ← integral_map (m := m₀) (f := fun x : ℝ ↦ x ^ 2) (hMeas j).aemeasurable (by fun_prop), hω]
    have hce : μ[R i | m] =ᵐ[μ] μ[R j | m] := by
      filter_upwards [condExp_ae_eq_integral_condExpKernel (mΩ := m₀) hm
          ((hMemLp i).integrable one_le_two),
        condExp_ae_eq_integral_condExpKernel (mΩ := m₀) hm
          ((hMemLp j).integrable one_le_two),
        hLaw'] with ω hi hj hω
      simp only [Kernel.map_apply _ (hMeas i), Kernel.map_apply _ (hMeas j)] at hω
      rw [hi, hj]
      change ∫ y, id (R i y) ∂(condExpKernel (mΩ := m₀) μ m ω) =
        ∫ y, id (R j y) ∂(condExpKernel (mΩ := m₀) μ m ω)
      rw [← integral_map (m := m₀) (hMeas i).aemeasurable aestronglyMeasurable_id,
        ← integral_map (m := m₀) (hMeas j).aemeasurable aestronglyMeasurable_id, hω]
    filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp (m₀ := m₀) hm (hMemLp i),
      condVar_ae_eq_condExp_sq_sub_sq_condExp (m₀ := m₀) hm (hMemLp j),
      hsq, hce] with ω hvi hvj hsqω hceω
    simp [hvi, hvj, hsqω, hceω]
  · intro i j hij
    have hpair :
        Kernel.IndepFun (R i) (R j) (condExpKernel (mΩ := m₀) μ m) (μ.trim hm) :=
      Kernel.iIndepFun.indepFun hIndep hij
    have hrat : ∀ p : ℚ × ℚ, ∀ᵐ ω ∂(μ.trim hm),
        condExpKernel (mΩ := m₀) μ m ω
            (R i ⁻¹' Set.Iic (p.1 : ℝ) ∩ R j ⁻¹' Set.Iic (p.2 : ℝ)) =
          condExpKernel (mΩ := m₀) μ m ω (R i ⁻¹' Set.Iic (p.1 : ℝ)) *
            condExpKernel (mΩ := m₀) μ m ω (R j ⁻¹' Set.Iic (p.2 : ℝ)) := by
      intro p
      exact hpair.measure_inter_preimage_eq_mul _ _ measurableSet_Iic measurableSet_Iic
    have hall : ∀ᵐ ω ∂(μ.trim hm), ∀ p : ℚ × ℚ,
        condExpKernel (mΩ := m₀) μ m ω
            (R i ⁻¹' Set.Iic (p.1 : ℝ) ∩ R j ⁻¹' Set.Iic (p.2 : ℝ)) =
          condExpKernel (mΩ := m₀) μ m ω (R i ⁻¹' Set.Iic (p.1 : ℝ)) *
            condExpKernel (mΩ := m₀) μ m ω (R j ⁻¹' Set.Iic (p.2 : ℝ)) :=
      ae_all_iff.mpr hrat
    have h_indep_ae : ∀ᵐ ω ∂μ, R i ⟂ᵢ[condExpKernel (mΩ := m₀) μ m ω] R j := by
      filter_upwards [ae_of_ae_trim hm hall] with ω hω
      refine IndepSets.indep (_mΩ := m₀) (hMeas i).comap_le (hMeas j).comap_le
        (Real.isPiSystem_Iic_rat.comap (R i)) (Real.isPiSystem_Iic_rat.comap (R j)) ?_ ?_ ?_
      · change MeasurableSpace.comap (R i) (borel ℝ) = _
        rw [Real.borel_eq_generateFrom_Iic_rat, MeasurableSpace.comap_generateFrom]
        rfl
      · change MeasurableSpace.comap (R j) (borel ℝ) = _
        rw [Real.borel_eq_generateFrom_Iic_rat, MeasurableSpace.comap_generateFrom]
        rfl
      · rintro _ _ ⟨_, hq₁, rfl⟩ ⟨_, hq₂, rfl⟩
        simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hq₁ hq₂
        obtain ⟨q₁, rfl⟩ := hq₁
        obtain ⟨q₂, rfl⟩ := hq₂
        simpa using hω (q₁, q₂)
    have hmul_int : Integrable (R i * R j) μ := (hMemLp i).integrable_mul (hMemLp j)
    filter_upwards [condExp_ae_eq_integral_condExpKernel (mΩ := m₀) hm hmul_int,
      condExp_ae_eq_integral_condExpKernel (mΩ := m₀) hm ((hMemLp i).integrable one_le_two),
      condExp_ae_eq_integral_condExpKernel (mΩ := m₀) hm ((hMemLp j).integrable one_le_two),
      h_indep_ae] with ω hmij hmi hmj hind
    simp only [Pi.mul_apply] at hmij ⊢
    rw [hmij, hmi, hmj]
    exact hind.integral_fun_mul_eq_mul_integral
      (hMeas i).aestronglyMeasurable (hMeas j).aestronglyMeasurable

end CondIIDBridge

section NonVacuity

private abbrev TwoPlayOmega : Type := Bool × (Fin 2 → Bool)

private noncomputable def twoPlayPMF : PMF TwoPlayOmega :=
  PMF.ofFintype (fun _ : TwoPlayOmega ↦ (1 / 8 : ℝ≥0∞)) (by
    rw [Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card TwoPlayOmega = 8 := by decide
    rw [hcard, nsmul_eq_mul, Nat.cast_ofNat, one_div]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

private noncomputable def twoPlayMeasure : Measure TwoPlayOmega :=
  twoPlayPMF.toMeasure

private instance instIsProbabilityMeasureTwoPlay : IsProbabilityMeasure twoPlayMeasure :=
  PMF.toMeasure.isProbabilityMeasure twoPlayPMF

private abbrev twoPlayDealSigma : MeasurableSpace TwoPlayOmega :=
  MeasurableSpace.comap Prod.fst inferInstance

private def twoPlayReturn (i : Fin 2) (ω : TwoPlayOmega) : ℝ :=
  (if ω.1 then 1 else 0) + (if ω.2 i then 1 else 0)

private lemma twoPlay_integral (f : TwoPlayOmega → ℝ) :
    twoPlayMeasure[f] = (∑ ω : TwoPlayOmega, f ω) / 8 := by
  rw [twoPlayMeasure, PMF.integral_eq_sum]
  simp only [twoPlayPMF, PMF.ofFintype_apply, smul_eq_mul, ← Finset.sum_mul, div_eq_mul_inv,
    mul_comm]
  norm_num

private lemma twoPlay_memLp (f : TwoPlayOmega → ℝ) : MemLp f 2 twoPlayMeasure := by
  refine MemLp.of_bound (Measurable.aestronglyMeasurable (measurable_of_finite f))
    (∑ ω : TwoPlayOmega, ‖f ω‖) (ae_of_all _ fun ω ↦ ?_)
  exact Finset.single_le_sum (fun x _ ↦ norm_nonneg (f x)) (Finset.mem_univ ω)

private lemma twoPlay_sum_draw (g : (Fin 2 → Bool) → ℝ) :
    (∑ d : Fin 2 → Bool, g d) =
      g (fun _ ↦ false) + g (fun i ↦ if i = 0 then true else false) +
        g (fun i ↦ if i = 1 then true else false) + g (fun _ ↦ true) := by
  rw [← Fintype.sum_equiv (finTwoArrowEquiv Bool).symm
    (fun p ↦ g ((finTwoArrowEquiv Bool).symm p)) g (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have h00 : (finTwoArrowEquiv Bool).symm (false, false) = fun _ ↦ false := by
    ext i; fin_cases i <;> rfl
  have h10 : (finTwoArrowEquiv Bool).symm (true, false) =
      fun i ↦ if i = 0 then true else false := by
    ext i; fin_cases i <;> rfl
  have h01 : (finTwoArrowEquiv Bool).symm (false, true) =
      fun i ↦ if i = 1 then true else false := by
    ext i; fin_cases i <;> rfl
  have h11 : (finTwoArrowEquiv Bool).symm (true, true) = fun _ ↦ true := by
    ext i; fin_cases i <;> rfl
  rw [h00, h10, h01, h11]
  ring

private lemma twoPlay_condExp (f : TwoPlayOmega → ℝ) :
    twoPlayMeasure[f | twoPlayDealSigma] =ᵐ[twoPlayMeasure]
      fun ω ↦ (∑ d : Fin 2 → Bool, f (ω.1, d)) / 4 := by
  classical
  let g : TwoPlayOmega → ℝ := fun ω ↦ (∑ d : Fin 2 → Bool, f (ω.1, d)) / 4
  have hg_meas : StronglyMeasurable[twoPlayDealSigma] g := by
    have hcomp : g = (fun b : Bool ↦ (∑ d : Fin 2 → Bool, f (b, d)) / 4) ∘ Prod.fst := rfl
    rw [hcomp]
    exact Measurable.stronglyMeasurable (measurable_from_top.comp (comap_measurable Prod.fst))
  refine (ae_eq_condExp_of_forall_setIntegral_eq (measurable_fst.comap_le)
    (Integrable.of_finite) (fun s _ _ ↦ Integrable.of_finite.integrableOn) ?_
    hg_meas.aestronglyMeasurable).symm
  rintro s ⟨t, _, rfl⟩ _
  have hs_meas : MeasurableSet (Prod.fst ⁻¹' t : Set TwoPlayOmega) :=
    (measurable_of_finite Prod.fst) trivial
  rw [← integral_indicator hs_meas, ← integral_indicator hs_meas, twoPlay_integral,
    twoPlay_integral]
  congr 1
  simp only [Set.indicator, Set.mem_preimage, g]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only
  refine Finset.sum_congr (s₁ := univ) (s₂ := univ) rfl fun b _ ↦ ?_
  by_cases hb : b ∈ t
  · simp only [hb, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    norm_num
    ring
  · simp [hb]

private lemma twoPlay_isCondIID :
    IsCondIID twoPlayDealSigma twoPlayReturn twoPlayMeasure := by
  have hce0 : twoPlayMeasure[twoPlayReturn 0 | twoPlayDealSigma] =ᵐ[twoPlayMeasure]
      fun ω ↦ (if ω.1 then 1 else 0) + 1 / 2 := by
    filter_upwards [twoPlay_condExp (twoPlayReturn 0)] with ω hω
    rcases ω with ⟨b, d⟩
    rw [hω, twoPlay_sum_draw]
    cases b <;> simp [twoPlayReturn] <;> norm_num
  have hce1 : twoPlayMeasure[twoPlayReturn 1 | twoPlayDealSigma] =ᵐ[twoPlayMeasure]
      fun ω ↦ (if ω.1 then 1 else 0) + 1 / 2 := by
    filter_upwards [twoPlay_condExp (twoPlayReturn 1)] with ω hω
    rcases ω with ⟨b, d⟩
    rw [hω, twoPlay_sum_draw]
    cases b <;> simp [twoPlayReturn] <;> norm_num
  have hce_sq0 : twoPlayMeasure[twoPlayReturn 0 ^ 2 | twoPlayDealSigma] =ᵐ[twoPlayMeasure]
      fun ω ↦ (if ω.1 then 1 else 0) ^ 2 + (if ω.1 then 1 else 0) + 1 / 2 := by
    filter_upwards [twoPlay_condExp (twoPlayReturn 0 ^ 2)] with ω hω
    rcases ω with ⟨b, d⟩
    rw [hω, twoPlay_sum_draw]
    cases b <;> simp [twoPlayReturn] <;> norm_num
  have hce_sq1 : twoPlayMeasure[twoPlayReturn 1 ^ 2 | twoPlayDealSigma] =ᵐ[twoPlayMeasure]
      fun ω ↦ (if ω.1 then 1 else 0) ^ 2 + (if ω.1 then 1 else 0) + 1 / 2 := by
    filter_upwards [twoPlay_condExp (twoPlayReturn 1 ^ 2)] with ω hω
    rcases ω with ⟨b, d⟩
    rw [hω, twoPlay_sum_draw]
    cases b <;> simp [twoPlayReturn] <;> norm_num
  have hce_mul :
      twoPlayMeasure[twoPlayReturn 0 * twoPlayReturn 1 | twoPlayDealSigma] =ᵐ[twoPlayMeasure]
        fun ω ↦ ((if ω.1 then 1 else 0) + 1 / 2) ^ 2 := by
    filter_upwards [twoPlay_condExp (twoPlayReturn 0 * twoPlayReturn 1)] with ω hω
    rcases ω with ⟨b, d⟩
    rw [hω, twoPlay_sum_draw]
    cases b <;> simp [twoPlayReturn] <;> norm_num
  have hcv0 : Var[twoPlayReturn 0; twoPlayMeasure | twoPlayDealSigma] =ᵐ[twoPlayMeasure]
      fun _ ↦ 1 / 4 := by
    filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp measurable_fst.comap_le
      (twoPlay_memLp (twoPlayReturn 0)), hce_sq0, hce0] with ω hv hsq hc
    simp only [Pi.sub_apply, Pi.pow_apply] at hv
    rw [hv, hsq, hc]
    ring
  have hcv1 : Var[twoPlayReturn 1; twoPlayMeasure | twoPlayDealSigma] =ᵐ[twoPlayMeasure]
      fun _ ↦ 1 / 4 := by
    filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp measurable_fst.comap_le
      (twoPlay_memLp (twoPlayReturn 1)), hce_sq1, hce1] with ω hv hsq hc
    simp only [Pi.sub_apply, Pi.pow_apply] at hv
    rw [hv, hsq, hc]
    ring
  refine ⟨fun i ↦ measurable_of_finite (twoPlayReturn i),
    fun i ↦ twoPlay_memLp (twoPlayReturn i), ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact hce0.trans hce1.symm
    · exact hce1.trans hce0.symm
    · rfl
  · intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact hcv0.trans hcv1.symm
    · exact hcv1.trans hcv0.symm
    · rfl
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · filter_upwards [hce_mul, hce0, hce1] with ω hm hc0 hc1
      simp only [Fin.zero_eta, Fin.mk_one, Pi.mul_apply] at hm ⊢
      rw [hm, hc0, hc1]
      ring
    · have hcomm : twoPlayReturn 1 * twoPlayReturn 0 = twoPlayReturn 0 * twoPlayReturn 1 :=
        mul_comm _ _
      filter_upwards [hce_mul, hce0, hce1] with ω hm hc0 hc1
      simp only [Fin.zero_eta, Fin.mk_one, Pi.mul_apply, hcomm] at hm ⊢
      rw [hm, hc0, hc1]
      ring
    · exact absurd rfl hij

/-- Non-vacuity witness: on `Ω = Bool × (Fin 2 → Bool)` with the uniform probability measure,
the two-stage returns `R i ω = 1_{ω.1} + 1_{ω.2 i}` are both exchangeable and conditionally i.i.d.
given the initial deal `ω.1`, with strictly positive deal variance, draw variance, and variance
reduction under the sample mean. -/
theorem nonvacuity_exchangeable_and_condIID :
    ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (μ : @Measure Ω m₀) (_ : @IsProbabilityMeasure Ω m₀ μ)
      (m : MeasurableSpace Ω) (_ : m ≤ m₀) (R : Fin 2 → Ω → ℝ),
      @IsExchangeable Ω m₀ 2 R μ ∧ @IsCondIID Ω m₀ m 2 R μ ∧
        0 < @vDeal Ω m₀ m (R 0) μ ∧ 0 < @vDraw Ω m₀ m (R 0) μ ∧
        @variance Ω m₀ (sampleMean R) μ < @variance Ω m₀ (R 0) μ := by
  refine ⟨TwoPlayOmega, inferInstance, twoPlayMeasure, inferInstance,
    twoPlayDealSigma, measurable_fst.comap_le, twoPlayReturn, ?_, twoPlay_isCondIID, ?_⟩
  · intro σ
    let e : TwoPlayOmega ≃ TwoPlayOmega :=
      { toFun := fun ω ↦ (ω.1, fun i ↦ ω.2 (σ i))
        invFun := fun ω ↦ (ω.1, fun i ↦ ω.2 (σ.symm i))
        left_inv := fun ω ↦ by ext <;> simp
        right_inv := fun ω ↦ by ext <;> simp }
    have hmap : Measure.map e twoPlayMeasure = twoPlayMeasure := by
      have hpmf : twoPlayPMF.map e = twoPlayPMF := by
        ext ω
        simp only [twoPlayPMF, PMF.map_apply, PMF.ofFintype_apply]
        rw [tsum_eq_single (e.symm ω)]
        · simp
        · intro ω' hω'
          have hne : ω ≠ e ω' := fun h ↦ hω' (by simp [h])
          simp [hne]
      ext s hs
      rw [Measure.map_apply (measurable_of_finite e) hs, twoPlayMeasure,
        ← PMF.toMeasure_map_apply e twoPlayPMF s (measurable_of_finite e) hs, hpmf]
    let f : TwoPlayOmega → Fin 2 → ℝ := fun ω i ↦ twoPlayReturn i ω
    refine ⟨(measurable_of_finite (f ∘ e)).aemeasurable, (measurable_of_finite f).aemeasurable, ?_⟩
    have hcomp : (fun ω i ↦ twoPlayReturn (σ i) ω) = f ∘ e := by
      ext ω i
      simp [f, e, twoPlayReturn]
    rw [hcomp, ← Measure.map_map (measurable_of_finite f) (measurable_of_finite e), hmap]
  · have hce0 : twoPlayMeasure[twoPlayReturn 0 | twoPlayDealSigma] =ᵐ[twoPlayMeasure]
        fun ω ↦ (if ω.1 then 1 else 0) + 1 / 2 := by
      filter_upwards [twoPlay_condExp (twoPlayReturn 0)] with ω hω
      rcases ω with ⟨b, d⟩
      rw [hω, twoPlay_sum_draw]
      cases b <;> simp [twoPlayReturn] <;> norm_num
    have hcv0 : Var[twoPlayReturn 0; twoPlayMeasure | twoPlayDealSigma] =ᵐ[twoPlayMeasure]
        fun _ ↦ 1 / 4 := by
      have hce_sq0 : twoPlayMeasure[twoPlayReturn 0 ^ 2 | twoPlayDealSigma] =ᵐ[twoPlayMeasure]
          fun ω ↦ (if ω.1 then 1 else 0) ^ 2 + (if ω.1 then 1 else 0) + 1 / 2 := by
        filter_upwards [twoPlay_condExp (twoPlayReturn 0 ^ 2)] with ω hω
        rcases ω with ⟨b, d⟩
        rw [hω, twoPlay_sum_draw]
        cases b <;> simp [twoPlayReturn] <;> norm_num
      filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp measurable_fst.comap_le
        (twoPlay_memLp (twoPlayReturn 0)), hce_sq0, hce0] with ω hv hsq hc
      simp only [Pi.sub_apply, Pi.pow_apply] at hv
      rw [hv, hsq, hc]
      ring
    have hvdeal : vDeal twoPlayDealSigma (twoPlayReturn 0) twoPlayMeasure = 1 / 4 := by
      rw [vDeal, variance_congr hce0, variance_eq_sub (twoPlay_memLp _),
        twoPlay_integral, twoPlay_integral]
      simp [Fintype.sum_prod_type]
      norm_num
    have hvdraw : vDraw twoPlayDealSigma (twoPlayReturn 0) twoPlayMeasure = 1 / 4 := by
      rw [vDraw, integral_congr_ae hcv0, integral_const]
      simp
    have hvar0 : Var[twoPlayReturn 0; twoPlayMeasure] = 1 / 2 := by
      rw [variance_eq_vDeal_add_vDraw measurable_fst.comap_le (twoPlay_memLp (twoPlayReturn 0)),
        hvdeal, hvdraw]
      norm_num
    have hvsample : Var[sampleMean twoPlayReturn; twoPlayMeasure] = 3 / 8 := by
      have h1 :=
        condIID_variance_sampleMean_one measurable_fst.comap_le (by omega) twoPlay_isCondIID
      simp only [Fin.zero_eta] at h1
      rw [h1, hvdeal, hvdraw]
      norm_num
    refine ⟨?_, ?_, ?_⟩
    · rw [hvdeal]; norm_num
    · rw [hvdraw]; norm_num
    · exact lt_of_eq_of_lt hvsample (lt_of_lt_of_eq (by norm_num) hvar0.symm)

end NonVacuity

end Papers.arxiv_2409_03607
