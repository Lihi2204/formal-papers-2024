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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Irreducible
public import TauCeti.Probability.Kernel.Matrix.Invariance
public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import TauCeti.Probability.MarkovChain.Period
public import TauCeti.Probability.Process.MarkovChain
public import PaperLib.Probability.MarkovChain.FiniteMixing

import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Stochastic Approximation Formulation, Markov Mixing, and Exemplar Applications

Shared foundations for finite-time analysis of stochastic approximation (SA) with delayed updates
under Markovian sampling (`arXiv:2402.11800v1`, Section 2 and Appendix A):

1. **Problem formulation, Assumptions 1–4, and mixing time (Definition 1)**:
   mean SA operator `meanOp`, kernel conditional-expectation operator `condExpKernelOp`, root and
   strong-monotonicity predicates (`IsSARoot`, `IsStronglyMonotone`), uniform Lipschitz and linear
   growth (`IsLipschitzGrowth`), bounded delays (`IsBoundedDelay`), and mixing time
   (`IsMixingTime`), together with the strong-monotonicity vs Lipschitz comparison `mu_le_L`.
2. **Finite-state bridge from Assumption 1 to Definition 1**:
   equivalence between `Kernel.IsIrreducible Measure.count` and `Matrix.IsIrreducible` for
   finite row-stochastic matrices, and existence of a finite mixing time `τMix ≥ 1`
   (`exists_isMixingTime_of_isIrreducible_isAperiodic`) via `FiniteMixing`.
3. **Elementary algebraic and analytic inequalities** (Appendix A):
   inverse-factor linearization (`one_sub_inv_le_one_add_two_mul`,
   `one_sub_inv_le_one_add_four_thirds_mul`), exponential upper bounds (`one_add_pow_le_exp`,
   `exp_le_inv_one_sub`), weighted Young inequalities (`young_weighted`), and Cauchy–Schwarz
   finite-sum inequalities (`norm_sum_sq_le`).
4. **Exemplar applications and joint non-vacuity** (Section 2.2):
   TD learning (`tdOperator`), Q-learning (`qLearningOperator`), Markovian SGD (`sgdOperator`),
   and a concrete non-degenerate Markovian SA witness (`exists_nontrivial_SA_system`) on
   `EuclideanSpace ℝ (Fin 2)` driven by a uniform 2-state chain.

## Main declarations

* `meanOp`, `condExpKernelOp`, `IsSARoot`, `IsStronglyMonotone`, `IsLipschitzGrowth`,
  `IsBoundedDelay`, `IsMixingTime`, `mu_le_L`.
* `isIrreducible_toKernel_iff`, `exists_isMixingTime_of_isIrreducible_isAperiodic`.
* `one_sub_inv_le_one_add_two_mul`, `one_sub_inv_le_one_add_four_thirds_mul`,
  `one_add_pow_le_exp`, `exp_le_inv_one_sub`, `young_weighted`, `norm_sum_sq_le`.
* `tdOperator`, `qLearningOperator`, `sgdOperator`, `exists_nontrivial_SA_system`.

## Source correspondence

* `main.tex` (`arXiv:2402.11800v1`):
  * `\label{eq:SA_problem}`, Section 2.1: `meanOp`, `IsSARoot`.
  * `\label{sec:applications}`, `\label{eq:Qlearnig}`: `tdOperator`,
    `qLearningOperator`, `sgdOperator`.
  * `\label{assump:mixing}`, `\label{def:mix}`: `IsStronglyMonotone`, `IsLipschitzGrowth`,
    `IsBoundedDelay`, `IsMixingTime`.
  * Appendix A:
    `inner_sub_meanOp_ge`, `young_weighted`, `norm_sum_sq_le`.

## Formalization Notes

None for Section 2; Appendix A's remark that `L ≥ 1`, `σ ≥ max{‖θ₀‖, ‖θ*‖}`, and `μ < 1` are
without loss of generality is scale-sensitive under `Definition 1`; see
`README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.Probability
open scoped BigOperators NNReal ENNReal Matrix InnerProductSpace Topology

namespace Papers.arxiv_2402_11800

/-! ### 1. Problem formulation, Assumptions 1–4, and Definition 1 -/

section Formulation

/-- Uniform Lipschitz continuity and linear growth of `g(·, o)` with constants `L, σ > 0`
(`ass:Lipschitz`). -/
def IsLipschitzGrowth {E O : Type*} [NormedAddCommGroup E] (g : E → O → E)
    (L σ : ℝ) : Prop :=
  0 < L ∧ 0 < σ ∧
    (∀ θ₁ θ₂ : E, ∀ o : O, ‖g θ₁ o - g θ₂ o‖ ≤ L * ‖θ₁ - θ₂‖) ∧
    (∀ θ : E, ∀ o : O, ‖g θ o‖ ≤ L * (‖θ‖ + σ))

/-- Characterization of `IsLipschitzGrowth`. -/
@[simp] theorem isLipschitzGrowth_iff {E O : Type*} [NormedAddCommGroup E]
    (g : E → O → E) (L σ : ℝ) :
    IsLipschitzGrowth g L σ ↔
      0 < L ∧ 0 < σ ∧
        (∀ θ₁ θ₂ : E, ∀ o : O, ‖g θ₁ o - g θ₂ o‖ ≤ L * ‖θ₁ - θ₂‖) ∧
        (∀ θ : E, ∀ o : O, ‖g θ o‖ ≤ L * (‖θ‖ + σ)) := Iff.rfl

/-- Enlarging Lipschitz and linear-growth constants preserves `IsLipschitzGrowth`. -/
theorem IsLipschitzGrowth.mono {E O : Type*} [NormedAddCommGroup E]
    {g : E → O → E} {L σ L' σ' : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hL : L ≤ L') (hσ : σ ≤ σ') : IsLipschitzGrowth g L' σ' :=
  ⟨lt_of_lt_of_le hg.1 hL, lt_of_lt_of_le hg.2.1 hσ,
    fun θ₁ θ₂ o => (hg.2.2.1 θ₁ θ₂ o).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _)),
    fun θ o => (hg.2.2.2 θ o).trans
      (mul_le_mul hL (by linarith) (by positivity [hg.2.1]) (by linarith [hg.1]))⟩

/-- Bounded time-varying delay sequence `0 ≤ τ_t ≤ min t τMax` (`ass:delayBound`,
`eq:delayedSA`). -/
def IsBoundedDelay (τ : ℕ → ℕ) (τMax : ℕ) : Prop :=
  ∀ t : ℕ, τ t ≤ t ∧ τ t ≤ τMax

/-- Characterization of `IsBoundedDelay`. -/
@[simp] theorem isBoundedDelay_iff (τ : ℕ → ℕ) (τMax : ℕ) :
    IsBoundedDelay τ τMax ↔ ∀ t : ℕ, τ t ≤ t ∧ τ t ≤ τMax := Iff.rfl

section NormedSq

variable {E O : Type*} [NormedAddCommGroup E]

/-- Squared norm growth `‖g(θ, o)‖² ≤ 2 L² (‖θ‖² + σ²)` (`eq:boundGsquared`). -/
theorem norm_op_sq_le {g : E → O → E} {L σ : ℝ} (hg : IsLipschitzGrowth g L σ)
    (θ : E) (o : O) :
    ‖g θ o‖ ^ 2 ≤ 2 * L ^ 2 * (‖θ‖ ^ 2 + σ ^ 2) := by
  have h0 : ‖g θ o‖ ≤ L * (‖θ‖ + σ) := hg.2.2.2 θ o
  have hnonneg : 0 ≤ ‖g θ o‖ := norm_nonneg _
  have hsq : ‖g θ o‖ ^ 2 ≤ (L * (‖θ‖ + σ)) ^ 2 := by nlinarith
  have h2 : (‖θ‖ + σ) ^ 2 ≤ 2 * (‖θ‖ ^ 2 + σ ^ 2) := by nlinarith [sq_nonneg (‖θ‖ - σ)]
  nlinarith [sq_nonneg L]

/-- Distance-to-root squared expansion `‖θ‖² ≤ 2 ‖θ - θStar‖² + 2 ‖θStar‖²`. -/
theorem norm_sq_le_two_sub_sq_add {θ θStar : E} :
    ‖θ‖ ^ 2 ≤ 2 * ‖θ - θStar‖ ^ 2 + 2 * ‖θStar‖ ^ 2 := by
  have h : ‖θ‖ ≤ ‖θ - θStar‖ + ‖θStar‖ := by
    simpa [sub_add_cancel] using norm_add_le (θ - θStar) θStar
  have hsq : ‖θ‖ ^ 2 ≤ (‖θ - θStar‖ + ‖θStar‖) ^ 2 := by
    nlinarith [norm_nonneg θ, norm_nonneg (θ - θStar), norm_nonneg θStar]
  nlinarith [sq_nonneg (‖θ - θStar‖ - ‖θStar‖)]

/-- When `‖θStar‖ ≤ σ`, `‖g(θ, o)‖² ≤ 4 L² ‖θ - θStar‖² + 6 L² σ²`. -/
theorem norm_op_sq_le_sub {g : E → O → E} {L σ : ℝ} (hg : IsLipschitzGrowth g L σ)
    {θStar : E} (hstar : ‖θStar‖ ≤ σ) (θ : E) (o : O) :
    ‖g θ o‖ ^ 2 ≤ 4 * L ^ 2 * ‖θ - θStar‖ ^ 2 + 6 * L ^ 2 * σ ^ 2 := by
  have h1 := norm_op_sq_le hg θ o
  have h2 : ‖θ‖ ^ 2 ≤ 2 * ‖θ - θStar‖ ^ 2 + 2 * ‖θStar‖ ^ 2 := norm_sq_le_two_sub_sq_add
  have h3 : ‖θStar‖ ^ 2 ≤ σ ^ 2 := by nlinarith [norm_nonneg θStar, hg.2.1]
  nlinarith [sq_nonneg L]

end NormedSq

section Integrability

variable {E O : Type*} [NormedAddCommGroup E] [MeasurableSpace O]

/-- Integrability of `g θ` against any finite measure under `IsLipschitzGrowth` and strong
measurability. -/
theorem integrable_op {g : E → O → E} {L σ : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) (ν : Measure O) [IsFiniteMeasure ν]
    (θ : E) : Integrable (g θ) ν :=
  ⟨(hg_meas θ).aestronglyMeasurable,
    .of_bounded (Eventually.of_forall fun y => hg.2.2.2 θ y)⟩

end Integrability

section Operators

variable {E O : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace O]

/-- Steady-state operator `ḡ(θ) = 𝔼_{o ~ π}[g(θ, o)]` (`eq:SA_problem`). -/
noncomputable def meanOp (g : E → O → E) (π : Measure O) (θ : E) : E :=
  ∫ o, g θ o ∂π

/-- Definitional equation for `meanOp`. -/
theorem meanOp_def (g : E → O → E) (π : Measure O) (θ : E) :
    meanOp g π θ = ∫ o, g θ o ∂π := rfl

/-- `t`-step kernel conditional expectation `𝔼[g(θ, o_t) | o_0 = x]` for Markov kernel `κ`. -/
noncomputable def condExpKernelOp (g : E → O → E) (κ : Kernel O O) (t : ℕ) (θ : E)
    (x : O) : E :=
  ∫ y, g θ y ∂(κ ^ t) x

/-- Definitional equation for `condExpKernelOp`. -/
theorem condExpKernelOp_def (g : E → O → E) (κ : Kernel O O) (t : ℕ) (θ : E) (x : O) :
    condExpKernelOp g κ t θ x = ∫ y, g θ y ∂(κ ^ t) x := rfl

/-- `θStar` is a root of the steady-state operator `meanOp g π` (`eq:SA_problem`). -/
def IsSARoot (g : E → O → E) (π : Measure O) (θStar : E) : Prop :=
  meanOp g π θStar = 0

/-- Characterization of `IsSARoot`. -/
@[simp] theorem isSARoot_iff (g : E → O → E) (π : Measure O) (θStar : E) :
    IsSARoot g π θStar ↔ meanOp g π θStar = 0 := Iff.rfl

/-- Mixing time `τMix` of `κ` with stationary measure `π` relative to operator `g` at
precision `α` (`def:mix`, `eqn:mix`). -/
def IsMixingTime (g : E → O → E) (κ : Kernel O O) (π : Measure O) (α : ℝ)
    (τMix : ℕ) : Prop :=
  ∀ θ : E, ∀ x : O, ∀ t : ℕ, τMix ≤ t →
    ‖condExpKernelOp g κ t θ x - meanOp g π θ‖ ≤ α * (‖θ‖ + 1)

/-- Characterization of `IsMixingTime`. -/
@[simp] theorem isMixingTime_iff (g : E → O → E) (κ : Kernel O O) (π : Measure O) (α : ℝ)
    (τMix : ℕ) :
    IsMixingTime g κ π α τMix ↔
      ∀ θ : E, ∀ x : O, ∀ t : ℕ, τMix ≤ t →
        ‖condExpKernelOp g κ t θ x - meanOp g π θ‖ ≤ α * (‖θ‖ + 1) := Iff.rfl

/-- Enlarging the mixing time threshold preserves `IsMixingTime`. -/
theorem IsMixingTime.mono {g : E → O → E} {κ : Kernel O O} {π : Measure O} {α : ℝ}
    {τ₁ τ₂ : ℕ} (h : IsMixingTime g κ π α τ₁) (hle : τ₁ ≤ τ₂) :
    IsMixingTime g κ π α τ₂ :=
  fun θ x t ht => h θ x t (hle.trans ht)

/-- Norm bound `‖meanOp g π θ‖ ≤ L * (‖θ‖ + σ)` for probability measure `π`
(`eq:boundGradNorm`). -/
theorem norm_meanOp_le {g : E → O → E} {L σ : ℝ} (hg : IsLipschitzGrowth g L σ)
    {π : Measure O} [IsProbabilityMeasure π] (θ : E) :
    ‖meanOp g π θ‖ ≤ L * (‖θ‖ + σ) := by
  rw [meanOp_def]
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall fun y => hg.2.2.2 θ y)).trans_eq
    (by simp)

/-- Lipschitz bound `‖meanOp g π θ₁ - meanOp g π θ₂‖ ≤ L * ‖θ₁ - θ₂‖` (`eq:Lipschitz`). -/
theorem norm_meanOp_sub_le {g : E → O → E} {L σ : ℝ} (hg : IsLipschitzGrowth g L σ)
    (hg_meas : ∀ θ : E, StronglyMeasurable (g θ))
    {π : Measure O} [IsProbabilityMeasure π] (θ₁ θ₂ : E) :
    ‖meanOp g π θ₁ - meanOp g π θ₂‖ ≤ L * ‖θ₁ - θ₂‖ := by
  have hi₁ := integrable_op hg hg_meas π θ₁
  have hi₂ := integrable_op hg hg_meas π θ₂
  rw [meanOp_def, meanOp_def, ← integral_sub hi₁ hi₂]
  exact (norm_integral_le_of_norm_le_const
    (Eventually.of_forall fun y => hg.2.2.1 θ₁ θ₂ y)).trans_eq (by simp)

end Operators

section Monotonicity

variable {E O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace O]

/-- Strong monotonicity of `-meanOp g π` around `θStar` with parameter `μ > 0`
(`ass:strongconvex`). -/
def IsStronglyMonotone (g : E → O → E) (π : Measure O) (θStar : E) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ θ : E, ⟪θ - θStar, meanOp g π θ - meanOp g π θStar⟫_ℝ ≤ -μ * ‖θ - θStar‖ ^ 2

/-- Characterization of `IsStronglyMonotone`. -/
@[simp] theorem isStronglyMonotone_iff (g : E → O → E) (π : Measure O) (θStar : E)
    (μ : ℝ) :
    IsStronglyMonotone g π θStar μ ↔
      0 < μ ∧ ∀ θ : E, ⟪θ - θStar, meanOp g π θ - meanOp g π θStar⟫_ℝ ≤ -μ * ‖θ - θStar‖ ^ 2 :=
  Iff.rfl

/-- Monotonicity inner product inequality `⟪θStar - θ, ḡ(θ)⟫ ≥ μ ‖θStar - θ‖²`
(`lemma:bhand`). -/
theorem inner_sub_meanOp_ge {g : E → O → E} {π : Measure O} {θStar : E} {μ : ℝ}
    (hroot : IsSARoot g π θStar) (hmono : IsStronglyMonotone g π θStar μ) (θ : E) :
    μ * ‖θStar - θ‖ ^ 2 ≤ ⟪θStar - θ, meanOp g π θ⟫_ℝ := by
  have hr : meanOp g π θStar = 0 := (isSARoot_iff g π θStar).mp hroot
  have h := hmono.2 θ
  rw [hr, sub_zero] at h
  have hneg : ⟪θ - θStar, meanOp g π θ⟫_ℝ = -⟪θStar - θ, meanOp g π θ⟫_ℝ := by
    rw [← neg_sub θStar θ, inner_neg_left]
  rw [norm_sub_rev θStar θ]
  linarith

/-- On any nontrivial Hilbert space, strong monotonicity and Lipschitzness force `μ ≤ L`. -/
theorem mu_le_L [Nontrivial E] {g : E → O → E} {π : Measure O} [IsProbabilityMeasure π]
    {θStar : E} {μ L σ : ℝ} (hmono : IsStronglyMonotone g π θStar μ)
    (hg : IsLipschitzGrowth g L σ) (hg_meas : ∀ θ : E, StronglyMeasurable (g θ)) :
    μ ≤ L := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have h1 := hmono.2 (θStar + v)
  have h2 : -⟪v, meanOp g π (θStar + v) - meanOp g π θStar⟫_ℝ ≤ L * ‖v‖ ^ 2 := by
    calc -⟪v, meanOp g π (θStar + v) - meanOp g π θStar⟫_ℝ
        ≤ ‖v‖ * ‖meanOp g π (θStar + v) - meanOp g π θStar‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      _ ≤ ‖v‖ * (L * ‖(θStar + v) - θStar‖) := by
          gcongr
          exact norm_meanOp_sub_le hg hg_meas (θStar + v) θStar
      _ = L * ‖v‖ ^ 2 := by simp [sq]; ring
  simp only [add_sub_cancel_left] at h1
  nlinarith

end Monotonicity

end Formulation

/-! ### 2. Finite-state bridge from Assumption 1 to Definition 1 -/

section FiniteBridge

private lemma map_pow_toReal {O : Type*} [Fintype O] [DecidableEq O]
    (M : Matrix O O ℝ≥0) (k : ℕ) :
    (M.map NNReal.toReal) ^ k = (M ^ k).map NNReal.toReal := by
  induction k with
  | zero =>
    ext i j
    by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp [Matrix.mul_apply, NNReal.coe_sum, NNReal.coe_mul]

section KernelBridge

variable {O : Type*} [Fintype O] [DecidableEq O] [MeasurableSpace O] [MeasurableSingletonClass O]

/-- Kernel irreducibility with respect to counting measure is equivalent to matrix
irreducibility for finite row-stochastic matrices. -/
theorem isIrreducible_toKernel_iff (M : Matrix.rowStochastic ℝ≥0 O) :
    (Matrix.rowStochastic.toKernel M).IsIrreducible Measure.count ↔
      (M.val.map NNReal.toReal).IsIrreducible := by
  have hnonneg : ∀ i j, 0 ≤ (M.val.map NNReal.toReal) i j := fun i j => NNReal.coe_nonneg _
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnonneg]
  have hpow (k : ℕ) (x y : O) :
      ((Matrix.rowStochastic.toKernel M ^ k) x {y} : ℝ≥0∞) =
        (((M.val ^ k) x y : ℝ≥0) : ℝ≥0∞) := by
    rw [← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
      SubmonoidClass.coe_pow]
  constructor
  · intro h x y
    have hpos : 0 < Measure.count ({y} : Set O) := by simp
    obtain ⟨n, hn⟩ := h.irreducible (measurableSet_singleton y) hpos x
    rw [gt_iff_lt, hpow, ENNReal.coe_pos] at hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hxy : x = y := by
        by_contra hne
        simp [pow_zero, hne] at hn
      subst hxy
      rcases subsingleton_or_nontrivial O with hsub | hnt
      · refine ⟨1, one_pos, ?_⟩
        have hsum := Matrix.sum_row_of_mem_rowStochastic M.property x
        rw [Finset.sum_eq_single x (fun j _ hj => (hj (hsub.elim j x)).elim) (by simp)] at hsum
        rw [map_pow_toReal, Matrix.map_apply, pow_one, hsum]
        norm_num
      · obtain ⟨z, hzx⟩ := exists_ne x
        have hposz : 0 < Measure.count ({z} : Set O) := by simp
        obtain ⟨n₁, hn₁⟩ := h.irreducible (measurableSet_singleton z) hposz x
        obtain ⟨n₂, hn₂⟩ := h.irreducible (measurableSet_singleton x) hpos z
        rw [gt_iff_lt, hpow, ENNReal.coe_pos] at hn₁ hn₂
        have hn₁_pos : 0 < n₁ := Nat.pos_of_ne_zero fun h0 => by
          subst h0; simp [pow_zero, hzx.symm] at hn₁
        refine ⟨n₁ + n₂, Nat.add_pos_left hn₁_pos n₂, ?_⟩
        rw [map_pow_toReal, Matrix.map_apply, NNReal.coe_pos, pow_add, Matrix.mul_apply]
        have hterm : 0 < (M.val ^ n₁) x z * (M.val ^ n₂) z x := mul_pos hn₁ hn₂
        exact lt_of_lt_of_le hterm (Finset.single_le_sum
          (f := fun j => (M.val ^ n₁) x j * (M.val ^ n₂) j x)
          (fun _ _ => zero_le) (mem_univ z))
    · refine ⟨n, hn_pos, ?_⟩
      rw [map_pow_toReal, Matrix.map_apply, NNReal.coe_pos]
      exact hn
  · intro h
    refine ⟨fun A hA hcount x => ?_⟩
    obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero (ne_of_gt hcount)
    obtain ⟨n, _, hn⟩ := h x y
    rw [map_pow_toReal, Matrix.map_apply, NNReal.coe_pos] at hn
    refine ⟨n, lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hy))⟩
    rw [hpow, ENNReal.coe_pos]
    exact hn

/-- Under Assumption 1 (`IsIrreducible`, `IsAperiodic`, and stationary probability law `π`) on
a finite state space and Assumption 3 (`IsLipschitzGrowth`), there exists a finite mixing time
`τMix ≥ 1` satisfying Definition 1 (`IsMixingTime`) at any positive precision `α`. -/
theorem exists_isMixingTime_of_isIrreducible_isAperiodic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (M : Matrix.rowStochastic ℝ≥0 O) (π : PMF O)
    (hIrr : (Matrix.rowStochastic.toKernel M).IsIrreducible Measure.count)
    (hAp : (Matrix.rowStochastic.toKernel M).IsAperiodic)
    (hInv : (Matrix.rowStochastic.toKernel M).Invariant π.toMeasure)
    {g : E → O → E} {L σ α : ℝ} (hg : IsLipschitzGrowth g L σ) (hα : 0 < α) :
    ∃ τMix : ℕ, 1 ≤ τMix ∧
      IsMixingTime g (Matrix.rowStochastic.toKernel M) π.toMeasure α τMix := by
  classical
  let P : Matrix O O ℝ := M.val.map NNReal.toReal
  let πv : O → ℝ := fun y => (π y).toReal
  have hP_stoch : IsStochasticMatrix P := by
    refine ⟨fun i j => NNReal.coe_nonneg _, fun i => ?_⟩
    simpa [P, NNReal.coe_sum] using
      congrArg NNReal.toReal (Matrix.sum_row_of_mem_rowStochastic M.property i)
  have hP_irr : P.IsIrreducible := (isIrreducible_toKernel_iff M).mp hIrr
  have hM_ap : M.val.IsAperiodic := (Matrix.isAperiodic_iff_isAperiodic_toKernel M).mpr hAp
  have hP_ap : P.IsAperiodic := by
    rw [Matrix.isAperiodic_def]
    intro x
    obtain ⟨N, hN⟩ := hM_ap x
    refine ⟨N, fun k hk => ?_⟩
    rw [show P ^ k = (M.val ^ k).map NNReal.toReal from map_pow_toReal M.val k,
      Matrix.map_apply, NNReal.coe_pos]
    exact hN k hk
  have hP_prim : P.IsPrimitive :=
    (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr ⟨hP_irr, hP_ap⟩
  have hπ_prob : IsProbDist πv := by
    refine ⟨fun y => ENNReal.toReal_nonneg, ?_⟩
    have hsum := π.tsum_coe
    rw [tsum_fintype] at hsum
    have hfin : ∀ y : O, π y ≠ ⊤ := fun y => PMF.apply_ne_top π y
    rw [← ENNReal.toReal_sum (fun y _ => hfin y), hsum, ENNReal.toReal_one]
  have hπ_stat : IsStationaryMeasure P πv := by
    rw [Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul] at hInv
    ext y
    have hy := congrArg (fun f : O → ℝ≥0 => (f y : ℝ)) hInv
    simp only [Matrix.vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul] at hy
    simpa only [P, πv, Matrix.vecMul, dotProduct, Matrix.map_apply, ENNReal.toReal] using hy
  let Mσ : ℝ := max 1 σ
  have hMσ : 1 ≤ Mσ := le_max_left _ _
  have hσ_le : σ ≤ Mσ := le_max_right _ _
  let ε : ℝ := α / (2 * L * Mσ)
  have hε : 0 < ε := by positivity [hg.1]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hP_prim.tendsto_maxTvDist hP_stoch hπ_stat hπ_prob)
    ε hε
  refine ⟨max N 1, le_max_right N 1, fun θ x t ht => ?_⟩
  have htN : N ≤ t := (le_max_left N 1).trans ht
  have htv_lt : P.maxTvDist πv t < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (P.maxTvDist_nonneg πv t)] using hN t htN
  have htv_row : tvDistVec ((P ^ t) x) πv ≤ ε := by
    have hmem : Nonempty O := ⟨x⟩
    rw [P.maxTvDist_eq_sup'] at htv_lt
    exact (Finset.le_sup' (fun z : O => tvDistVec ((P ^ t) z) πv) (mem_univ x)).trans htv_lt.le
  have hpow (y : O) : ((Matrix.rowStochastic.toKernel M ^ t) x {y}).toReal = (P ^ t) x y := by
    rw [← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
      map_pow_toReal, Matrix.map_apply, SubmonoidClass.coe_pow]
    simp
  have hcond : condExpKernelOp g (Matrix.rowStochastic.toKernel M) t θ x =
      ∑ y : O, ((P ^ t) x y) • g θ y := by
    rw [condExpKernelOp_def, integral_fintype]
    · refine sum_congr rfl fun y _ => ?_
      rw [Measure.real_def, hpow]
    · exact Integrable.of_finite
  have hmean : meanOp g π.toMeasure θ = ∑ y : O, (πv y) • g θ y := by
    rw [meanOp_def, integral_fintype]
    · refine sum_congr rfl fun y _ => ?_
      rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
    · exact Integrable.of_finite
  rw [hcond, hmean, ← Finset.sum_sub_distrib]
  calc ‖∑ y : O, (((P ^ t) x y) • g θ y - πv y • g θ y)‖
      ≤ ∑ y : O, ‖((P ^ t) x y - πv y) • g θ y‖ := by
        simpa only [← sub_smul] using norm_sum_le _ _
    _ = ∑ y : O, |(P ^ t) x y - πv y| * ‖g θ y‖ := by
        refine sum_congr rfl fun y _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ y : O, |(P ^ t) x y - πv y| * (L * (‖θ‖ + σ)) := by
        gcongr with y
        exact hg.2.2.2 θ y
    _ = (2 * tvDistVec ((P ^ t) x) πv) * (L * (‖θ‖ + σ)) := by
        rw [← sum_mul, tvDistVec_apply]
        ring
    _ ≤ (2 * ε) * (L * (‖θ‖ + σ)) := by
        gcongr
        exact mul_nonneg hg.1.le (by positivity [hg.2.1])
    _ ≤ α * (‖θ‖ + 1) := by
        have h1 : 2 * ε * L = α / Mσ := by
          dsimp [ε]
          have hL0 : L ≠ 0 := hg.1.ne'
          have hM0 : Mσ ≠ 0 := by positivity
          field_simp
        rw [show (2 * ε) * (L * (‖θ‖ + σ)) = (2 * ε * L) * (‖θ‖ + σ) by ring, h1,
          div_mul_eq_mul_div, div_le_iff₀ (lt_of_lt_of_le zero_lt_one hMσ)]
        have hθ : ‖θ‖ ≤ ‖θ‖ * Mσ := le_mul_of_one_le_right (norm_nonneg θ) hMσ
        nlinarith [hα, hMσ, hσ_le]

end KernelBridge

end FiniteBridge

/-! ### 3. Elementary algebraic and analytic inequalities (Appendix A) -/

section Inequalities

/-- Inverse linearization `(1 - x)⁻¹ ≤ 1 + 2 * x` for `0 ≤ x ≤ 1 / 2` (`eq:ineqInv`). -/
theorem one_sub_inv_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ 1 + 2 * x := by
  have hpos : 0 < 1 - x := by linarith
  rw [inv_le_iff_one_le_mul₀ hpos]
  nlinarith [sq_nonneg x]

/-- Sharper inverse linearization `(1 - x)⁻¹ ≤ 1 + (4 / 3) * x` for `0 ≤ x ≤ 1 / 4`. -/
theorem one_sub_inv_le_one_add_four_thirds_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    (1 - x)⁻¹ ≤ 1 + (4 / 3) * x := by
  have hpos : 0 < 1 - x := by linarith
  rw [inv_le_iff_one_le_mul₀ hpos]
  nlinarith [sq_nonneg x]

/-- Exponential bound `(1 + x) ^ k ≤ Real.exp (x * k)` for `0 ≤ 1 + x`. -/
theorem one_add_pow_le_exp {x : ℝ} (hx : 0 ≤ 1 + x) (k : ℕ) :
    (1 + x) ^ k ≤ Real.exp (x * k) := by
  calc (1 + x) ^ k ≤ (Real.exp x) ^ k :=
        pow_le_pow_left₀ hx (by simpa [add_comm] using Real.add_one_le_exp x) k
    _ = Real.exp (k * x) := (Real.exp_nat_mul x k).symm
    _ = Real.exp (x * k) := by ring_nf

/-- Exponential inverse bound `Real.exp y ≤ (1 - y)⁻¹` for `y < 1`. -/
theorem exp_le_inv_one_sub {y : ℝ} (hy : y < 1) : Real.exp y ≤ (1 - y)⁻¹ := by
  have hpos : 0 < 1 - y := sub_pos.mpr hy
  have h1 : 1 - y ≤ Real.exp (-y) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-y)
  rw [show Real.exp y = (Real.exp (-y))⁻¹ by rw [Real.exp_neg, inv_inv]]
  exact inv_anti₀ hpos h1

/-- Weighted Young's inequality `2 * a * b ≤ c * a^2 + b^2 / c` for `0 < c`
(`eq:halfSq`, `eq:halfVar`). -/
theorem young_weighted {a b c : ℝ} (hc : 0 < c) :
    2 * a * b ≤ c * a ^ 2 + b ^ 2 / c := by
  have h : 0 ≤ c * a ^ 2 + b ^ 2 / c - 2 * a * b := by
    have heq : c * a ^ 2 + b ^ 2 / c - 2 * a * b =
        (Real.sqrt c * a - b / Real.sqrt c) ^ 2 := by
      have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
      have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
      field_simp
      rw [hsq]
      ring
    rw [heq]
    exact sq_nonneg _
  linarith

/-- Norm-squared sum Cauchy–Schwarz bound `‖∑ i ∈ s, f i‖² ≤ #s * ∑ i ∈ s, ‖f i‖²`
(`eq:sumSquared`). -/
theorem norm_sum_sq_le {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι) (f : ι → E) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le _ _
  have h2 : ‖∑ i ∈ s, f i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖) ^ 2 := by
    nlinarith [norm_nonneg (∑ i ∈ s, f i), sum_nonneg fun i (_ : i ∈ s) => norm_nonneg (f i)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  exact h2.trans hcs

end Inequalities

/-! ### 4. Exemplar applications (Section 2.2) and joint non-vacuity witness -/

section Applications

/-- Linear value approximation `V̂(s; θ) = ⟪θ, φ s⟫_ℝ` and TD(0) update direction (`eq:TD`):
`g(θ, (r, s, s')) = (r + γ ⟪θ, φ s'⟫ - ⟪θ, φ s⟫) • φ s`. -/
noncomputable def tdOperator {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : S → E) (γ : ℝ) (θ : E) (o : ℝ × S × S) : E :=
  (o.1 + γ * ⟪θ, φ o.2.2⟫_ℝ - ⟪θ, φ o.2.1⟫_ℝ) • φ o.2.1

/-- Definitional equation for `tdOperator`. -/
theorem tdOperator_def {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : S → E) (γ : ℝ) (θ : E) (o : ℝ × S × S) :
    tdOperator φ γ θ o = (o.1 + γ * ⟪θ, φ o.2.2⟫_ℝ - ⟪θ, φ o.2.1⟫_ℝ) • φ o.2.1 := rfl

/-- Bounded features and rewards yield uniform Lipschitzness and linear growth (`Assumption 3`)
for TD learning (`eq:TD`). -/
theorem isLipschitzGrowth_tdOperator {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : S → E) (γ Mφ Mr : ℝ) (hγ0 : 0 ≤ γ) (hM : 0 < Mφ) (hR : 0 < Mr)
    (hφ : ∀ s, ‖φ s‖ ≤ Mφ) {O : Type*} (obs : O → ℝ × S × S)
    (hobs : ∀ o, |(obs o).1| ≤ Mr) :
    IsLipschitzGrowth (fun θ o => tdOperator φ γ θ (obs o))
      ((γ + 1) * Mφ ^ 2) (Mr / ((γ + 1) * Mφ)) := by
  have hden : 0 < (γ + 1) * Mφ := by positivity
  refine ⟨by positivity, div_pos hR hden, fun θ₁ θ₂ o => ?_, fun θ o => ?_⟩
  · simp only [tdOperator_def, ← sub_smul]
    set s := (obs o).2.1
    set s' := (obs o).2.2
    have hdiff : (obs o).1 + γ * ⟪θ₁, φ s'⟫_ℝ - ⟪θ₁, φ s⟫_ℝ -
        ((obs o).1 + γ * ⟪θ₂, φ s'⟫_ℝ - ⟪θ₂, φ s⟫_ℝ) =
        γ * ⟪θ₁ - θ₂, φ s'⟫_ℝ - ⟪θ₁ - θ₂, φ s⟫_ℝ := by
      simp only [inner_sub_left]; ring
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    have h1 : |γ * ⟪θ₁ - θ₂, φ s'⟫_ℝ - ⟪θ₁ - θ₂, φ s⟫_ℝ| ≤ (γ + 1) * Mφ * ‖θ₁ - θ₂‖ := by
      calc |γ * ⟪θ₁ - θ₂, φ s'⟫_ℝ - ⟪θ₁ - θ₂, φ s⟫_ℝ|
          ≤ |γ * ⟪θ₁ - θ₂, φ s'⟫_ℝ| + |⟪θ₁ - θ₂, φ s⟫_ℝ| := abs_sub _ _
        _ = γ * |⟪θ₁ - θ₂, φ s'⟫_ℝ| + |⟪θ₁ - θ₂, φ s⟫_ℝ| := by
            rw [abs_mul, abs_of_nonneg hγ0]
        _ ≤ γ * (‖θ₁ - θ₂‖ * ‖φ s'‖) + ‖θ₁ - θ₂‖ * ‖φ s‖ :=
            add_le_add (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hγ0)
              (abs_real_inner_le_norm _ _)
        _ ≤ γ * (‖θ₁ - θ₂‖ * Mφ) + ‖θ₁ - θ₂‖ * Mφ :=
            add_le_add (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hφ s') (norm_nonneg _)) hγ0)
              (mul_le_mul_of_nonneg_left (hφ s) (norm_nonneg _))
        _ = (γ + 1) * Mφ * ‖θ₁ - θ₂‖ := by ring
    calc |γ * ⟪θ₁ - θ₂, φ s'⟫_ℝ - ⟪θ₁ - θ₂, φ s⟫_ℝ| * ‖φ s‖
        ≤ ((γ + 1) * Mφ * ‖θ₁ - θ₂‖) * Mφ :=
          mul_le_mul h1 (hφ s) (norm_nonneg _) (by positivity)
      _ = (γ + 1) * Mφ ^ 2 * ‖θ₁ - θ₂‖ := by ring
  · simp only [tdOperator_def, norm_smul, Real.norm_eq_abs]
    set s := (obs o).2.1
    set s' := (obs o).2.2
    have h1 : |(obs o).1 + γ * ⟪θ, φ s'⟫_ℝ - ⟪θ, φ s⟫_ℝ| ≤
        Mr + (γ + 1) * Mφ * ‖θ‖ := by
      have htri1 : |(obs o).1 + γ * ⟪θ, φ s'⟫_ℝ - ⟪θ, φ s⟫_ℝ| ≤
          |(obs o).1 + γ * ⟪θ, φ s'⟫_ℝ| + |⟪θ, φ s⟫_ℝ| := abs_sub _ _
      have htri2 : |(obs o).1 + γ * ⟪θ, φ s'⟫_ℝ| ≤ |(obs o).1| + |γ * ⟪θ, φ s'⟫_ℝ| :=
        abs_add_le _ _
      have hb1 : |γ * ⟪θ, φ s'⟫_ℝ| ≤ γ * (‖θ‖ * Mφ) := by
        rw [abs_mul, abs_of_nonneg hγ0]
        exact mul_le_mul_of_nonneg_left
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hφ s') (norm_nonneg _)))
          hγ0
      have hb2 : |⟪θ, φ s⟫_ℝ| ≤ ‖θ‖ * Mφ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hφ s) (norm_nonneg _))
      linarith [hobs o]
    calc |(obs o).1 + γ * ⟪θ, φ s'⟫_ℝ - ⟪θ, φ s⟫_ℝ| * ‖φ s‖
        ≤ (Mr + (γ + 1) * Mφ * ‖θ‖) * Mφ :=
          mul_le_mul h1 (hφ s) (norm_nonneg _) (by positivity)
      _ = (γ + 1) * Mφ ^ 2 * (‖θ‖ + Mr / ((γ + 1) * Mφ)) := by
          field_simp
          ring

/-- Q-learning update direction with linear function approximation (`eq:Qlearnig`):
`g(θ, (r, s, a, s')) = (r + γ max_{a'} ⟪θ, φ (s', a')⟫ - ⟪θ, φ (s, a)⟫) • φ (s, a)`
(using the standard Bellman residual `⟪θ, φ s a⟫_ℝ`; see `README.md#formalization-notes` §5.1). -/
noncomputable def qLearningOperator {E S A : Type*} [Fintype A] [Nonempty A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : S → A → E) (γ : ℝ) (θ : E) (o : ℝ × S × A × S) : E :=
  let r := o.1
  let s := o.2.1
  let a := o.2.2.1
  let s' := o.2.2.2
  (r + γ * (Finset.univ.sup' Finset.univ_nonempty fun a' : A => ⟪θ, φ s' a'⟫_ℝ) -
    ⟪θ, φ s a⟫_ℝ) • φ s a

/-- Definitional equation for `qLearningOperator`. -/
theorem qLearningOperator_def {E S A : Type*} [Fintype A] [Nonempty A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : S → A → E) (γ : ℝ) (θ : E) (o : ℝ × S × A × S) :
    qLearningOperator φ γ θ o =
      (o.1 + γ * (Finset.univ.sup' Finset.univ_nonempty fun a' : A => ⟪θ, φ o.2.2.2 a'⟫_ℝ) -
        ⟪θ, φ o.2.1 o.2.2.1⟫_ℝ) • φ o.2.1 o.2.2.1 := rfl

private lemma abs_sup'_sub_sup'_le {A : Type*} [Fintype A] [Nonempty A]
    (f₁ f₂ : A → ℝ) (B : ℝ) (hB : ∀ a : A, |f₁ a - f₂ a| ≤ B) :
    |Finset.univ.sup' Finset.univ_nonempty f₁ -
      Finset.univ.sup' Finset.univ_nonempty f₂| ≤ B := by
  have h1 :
      Finset.univ.sup' Finset.univ_nonempty f₁ ≤
        Finset.univ.sup' Finset.univ_nonempty f₂ + B :=
    Finset.sup'_le _ _ fun a ha => by
      have ha1 : f₁ a ≤ f₂ a + B := by linarith [(abs_le.mp (hB a)).2]
      exact ha1.trans (add_le_add (Finset.le_sup' f₂ ha) le_rfl)
  have h2 :
      Finset.univ.sup' Finset.univ_nonempty f₂ ≤
        Finset.univ.sup' Finset.univ_nonempty f₁ + B :=
    Finset.sup'_le _ _ fun a ha => by
      have ha2 : f₂ a ≤ f₁ a + B := by linarith [(abs_le.mp (hB a)).1]
      exact ha2.trans (add_le_add (Finset.le_sup' f₁ ha) le_rfl)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Bounded state-action features and rewards yield uniform Lipschitzness and linear growth
(`Assumption 3`) for linear Q-learning (`eq:Qlearnig`). -/
theorem isLipschitzGrowth_qLearningOperator {E S A : Type*} [Fintype A] [Nonempty A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : S → A → E) (γ Mφ Mr : ℝ) (hγ0 : 0 ≤ γ) (hM : 0 < Mφ) (hR : 0 < Mr)
    (hφ : ∀ s a, ‖φ s a‖ ≤ Mφ) {O : Type*} (obs : O → ℝ × S × A × S)
    (hobs : ∀ o, |(obs o).1| ≤ Mr) :
    IsLipschitzGrowth (fun θ o => qLearningOperator φ γ θ (obs o))
      ((γ + 1) * Mφ ^ 2) (Mr / ((γ + 1) * Mφ)) := by
  have hden : 0 < (γ + 1) * Mφ := by positivity
  refine ⟨by positivity, div_pos hR hden, fun θ₁ θ₂ o => ?_, fun θ o => ?_⟩
  · simp only [qLearningOperator_def, ← sub_smul, norm_smul, Real.norm_eq_abs]
    set s := (obs o).2.1
    set a := (obs o).2.2.1
    set s' := (obs o).2.2.2
    let m1 := Finset.univ.sup' Finset.univ_nonempty (fun a' : A => ⟪θ₁, φ s' a'⟫_ℝ)
    let m2 := Finset.univ.sup' Finset.univ_nonempty (fun a' : A => ⟪θ₂, φ s' a'⟫_ℝ)
    have hsup : |m1 - m2| ≤ Mφ * ‖θ₁ - θ₂‖ := by
      refine abs_sup'_sub_sup'_le _ _ (Mφ * ‖θ₁ - θ₂‖) fun a' => ?_
      rw [← inner_sub_left]
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hφ s' a') (norm_nonneg _)).trans_eq (mul_comm _ _))
    have h1 : |((obs o).1 + γ * m1 - ⟪θ₁, φ s a⟫_ℝ) -
          ((obs o).1 + γ * m2 - ⟪θ₂, φ s a⟫_ℝ)| ≤
        (γ + 1) * Mφ * ‖θ₁ - θ₂‖ := by
      have heq : ((obs o).1 + γ * m1 - ⟪θ₁, φ s a⟫_ℝ) -
            ((obs o).1 + γ * m2 - ⟪θ₂, φ s a⟫_ℝ) =
          γ * (m1 - m2) - ⟪θ₁ - θ₂, φ s a⟫_ℝ := by
        simp only [inner_sub_left]; ring
      rw [heq]
      have hb1 := mul_le_mul_of_nonneg_left hsup hγ0
      have hb2 : |⟪θ₁ - θ₂, φ s a⟫_ℝ| ≤ Mφ * ‖θ₁ - θ₂‖ :=
        (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left (hφ s a) (norm_nonneg _)).trans_eq (mul_comm _ _))
      have htri := abs_sub (γ * (m1 - m2)) ⟪θ₁ - θ₂, φ s a⟫_ℝ
      rw [abs_mul, abs_of_nonneg hγ0] at htri
      linarith
    calc |((obs o).1 + γ * m1 - ⟪θ₁, φ s a⟫_ℝ) - ((obs o).1 + γ * m2 - ⟪θ₂, φ s a⟫_ℝ)| *
          ‖φ s a‖
        ≤ ((γ + 1) * Mφ * ‖θ₁ - θ₂‖) * Mφ := mul_le_mul h1 (hφ s a) (norm_nonneg _) (by positivity)
      _ = (γ + 1) * Mφ ^ 2 * ‖θ₁ - θ₂‖ := by ring
  · simp only [qLearningOperator_def, norm_smul, Real.norm_eq_abs]
    set s := (obs o).2.1
    set a := (obs o).2.2.1
    set s' := (obs o).2.2.2
    let m := Finset.univ.sup' Finset.univ_nonempty (fun a' : A => ⟪θ, φ s' a'⟫_ℝ)
    have hsup : |m| ≤ Mφ * ‖θ‖ := by
      have ha₀ : A := Classical.arbitrary A
      have hmin : -(Mφ * ‖θ‖) ≤ m := by
        have hbd : |⟪θ, φ s' ha₀⟫_ℝ| ≤ Mφ * ‖θ‖ :=
          (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul_of_nonneg_left (hφ s' ha₀) (norm_nonneg _)).trans_eq (mul_comm _ _))
        exact le_trans (abs_le.mp hbd).1
          (Finset.le_sup' (fun a' : A => ⟪θ, φ s' a'⟫_ℝ) (Finset.mem_univ ha₀))
      have hmax : m ≤ Mφ * ‖θ‖ :=
        Finset.sup'_le _ _ fun a' _ =>
          (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
            ((mul_le_mul_of_nonneg_left (hφ s' a') (norm_nonneg _)).trans_eq (mul_comm _ _)))
      exact abs_le.mpr ⟨by linarith, hmax⟩
    have h1 : |(obs o).1 + γ * m - ⟪θ, φ s a⟫_ℝ| ≤ Mr + (γ + 1) * Mφ * ‖θ‖ := by
      have htri1 := abs_sub ((obs o).1 + γ * m) ⟪θ, φ s a⟫_ℝ
      have htri2 := abs_add_le (obs o).1 (γ * m)
      rw [abs_mul, abs_of_nonneg hγ0] at htri2
      have hb2 : |⟪θ, φ s a⟫_ℝ| ≤ Mφ * ‖θ‖ :=
        (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left (hφ s a) (norm_nonneg _)).trans_eq (mul_comm _ _))
      have hγsup := mul_le_mul_of_nonneg_left hsup hγ0
      linarith [hobs o]
    calc |(obs o).1 + γ * m - ⟪θ, φ s a⟫_ℝ| * ‖φ s a‖
        ≤ (Mr + (γ + 1) * Mφ * ‖θ‖) * Mφ := mul_le_mul h1 (hφ s a) (norm_nonneg _) (by positivity)
      _ = (γ + 1) * Mφ ^ 2 * (‖θ‖ + Mr / ((γ + 1) * Mφ)) := by field_simp; ring

/-- Markovian SGD update direction `g(θ, o) = -∇_θ f(θ, o)` (Section 2.2). -/
noncomputable def sgdOperator {E O : Type*} [Neg E] (gradF : E → O → E) (θ : E) (o : O) : E :=
  -gradF θ o

/-- Definitional equation for `sgdOperator`. -/
theorem sgdOperator_def {E O : Type*} [Neg E] (gradF : E → O → E) (θ : E) (o : O) :
    sgdOperator gradF θ o = -gradF θ o := rfl

/-- Uniform Lipschitz and linear-growth gradients satisfy `IsLipschitzGrowth` for
`sgdOperator gradF`. -/
theorem isLipschitzGrowth_sgdOperator {E O : Type*} [NormedAddCommGroup E]
    (gradF : E → O → E) {L σ : ℝ} (hgrad : IsLipschitzGrowth gradF L σ) :
    IsLipschitzGrowth (sgdOperator gradF) L σ :=
  ⟨hgrad.1, hgrad.2.1,
    fun θ₁ θ₂ o => by
      simpa only [sgdOperator_def, neg_sub_neg, norm_sub_rev] using hgrad.2.2.1 θ₁ θ₂ o,
    fun θ o => by simpa only [sgdOperator_def, norm_neg] using hgrad.2.2.2 θ o⟩


/-- Joint non-vacuity witness on genuine canonical carriers: on `EuclideanSpace ℝ (Fin 2)` and
the uniform 2-state Markov chain (`TauCeti.Probability.markovChainLaw`), Assumptions 1–3
(`IsIrreducible`, `IsAperiodic`, `IsMarkovChain`, `Invariant`, `IsSARoot`, `IsStronglyMonotone`,
`IsLipschitzGrowth`) and Definition 1 (`IsMixingTime` with `τMix ≥ 1`) are jointly satisfied on a
non-degenerate system with `Nontrivial` state space and non-zero operator. -/
theorem exists_nontrivial_SA_system (α : ℝ) (hα : 0 < α) :
    ∃ (M : Matrix.rowStochastic ℝ≥0 (Fin 2)) (π : PMF (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (θStar : EuclideanSpace ℝ (Fin 2)) (μ L σ : ℝ) (τMix : ℕ),
      let κ := Matrix.rowStochastic.toKernel M
      let P := markovChainLaw π.toMeasure κ
      let o : ℕ → (ℕ → Fin 2) → Fin 2 := fun n x => x n
      IsMarkovChain Filtration.piLE o κ P ∧
        κ.IsIrreducible Measure.count ∧ κ.IsAperiodic ∧ κ.Invariant π.toMeasure ∧
        IsSARoot g π.toMeasure θStar ∧ IsStronglyMonotone g π.toMeasure θStar μ ∧
        IsLipschitzGrowth g L σ ∧ 1 ≤ τMix ∧ IsMixingTime g κ π.toMeasure α τMix := by
  classical
  let m0 : Matrix (Fin 2) (Fin 2) ℝ≥0 := fun _ _ => (1 / 2 : ℝ≥0)
  have hm0 : m0 ∈ Matrix.rowStochastic ℝ≥0 (Fin 2) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ => zero_le, fun i => ?_⟩
    norm_num [m0, Fin.sum_univ_two]
  let M : Matrix.rowStochastic ℝ≥0 (Fin 2) := ⟨m0, hm0⟩
  let π : PMF (Fin 2) := PMF.ofFintype (fun _ : Fin 2 => (1 / 2 : ℝ≥0∞)) (by
    rw [Fin.sum_univ_two]
    simpa only [one_div] using ENNReal.add_halves 1)
  let b : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i =>
    WithLp.equiv 2 (Fin 2 → ℝ) |>.symm (fun j => if i = j then (1 : ℝ) else 0)
  let g : EuclideanSpace ℝ (Fin 2) → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun θ y =>
    -θ + (if y = 0 then b 0 else -b 0)
  have hIrr : (Matrix.rowStochastic.toKernel M).IsIrreducible Measure.count := by
    have hnonneg : ∀ i j, 0 ≤ (M.val.map NNReal.toReal) i j := fun _ _ => NNReal.coe_nonneg _
    rw [isIrreducible_toKernel_iff, Matrix.isIrreducible_iff_exists_pow_pos hnonneg]
    refine fun i j => ⟨1, one_pos, ?_⟩
    rw [pow_one]
    dsimp [M, m0]
    change (0 : ℝ) < ((1 / 2 : ℝ≥0) : ℝ)
    norm_num
  have hAp : (Matrix.rowStochastic.toKernel M).IsAperiodic := by
    rw [Kernel.isAperiodic_iff]
    intro x
    refine Kernel.period_eq_one_of_pos_apply ?_
    rw [Matrix.rowStochastic.toKernel_apply_singleton]
    simp [M, m0]
  have hInv : (Matrix.rowStochastic.toKernel M).Invariant π.toMeasure := by
    rw [Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
    ext y
    fin_cases y <;>
      simp [π, PMF.ofFintype_apply, Matrix.vecMul, dotProduct, M, m0,
        ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  have hnorm_b0 : ‖b 0‖ = 1 := by
    have hb : ‖b 0‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [b]
    nlinarith [norm_nonneg (b 0)]
  have hg : IsLipschitzGrowth g 1 1 := by
    refine ⟨one_pos, one_pos, fun θ₁ θ₂ y => ?_, fun θ y => ?_⟩
    · have hsub : g θ₁ y - g θ₂ y = -(θ₁ - θ₂) := by simp only [g]; abel
      rw [hsub, norm_neg, one_mul]
    · calc ‖g θ y‖ ≤ ‖-θ‖ + ‖if y = 0 then b 0 else -b 0‖ := norm_add_le _ _
        _ = ‖θ‖ + 1 := by
            rw [norm_neg]
            by_cases hy : y = 0 <;> simp [hy, hnorm_b0]
        _ = 1 * (‖θ‖ + 1) := (one_mul _).symm
  have hmean : ∀ θ, meanOp g π.toMeasure θ = -θ := by
    intro θ
    rw [meanOp_def, integral_fintype]
    · simp only [Fin.sum_univ_two, Measure.real_def,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), π, PMF.ofFintype_apply]
      norm_num [g]
      module
    · exact Integrable.of_finite
  have hroot : IsSARoot g π.toMeasure 0 := by
    rw [isSARoot_iff, hmean, neg_zero]
  have hmono : IsStronglyMonotone g π.toMeasure 0 1 := by
    refine ⟨one_pos, fun θ => ?_⟩
    rw [hmean, hmean, neg_zero, sub_zero, sub_zero, inner_neg_right, real_inner_self_eq_norm_sq]
    linarith
  obtain ⟨τ, hτ, hMix'⟩ :=
    exists_isMixingTime_of_isIrreducible_isAperiodic M π hIrr hAp hInv hg hα
  exact ⟨M, π, g, 0, 1, 1, 1, τ,
    isMarkovChain_markovChainLaw π.toMeasure (Matrix.rowStochastic.toKernel M),
    hIrr, hAp, hInv, hroot, hmono, hg, hτ, hMix'⟩

end Applications

end Papers.arxiv_2402_11800
