module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaan Ozkara, Can Karakus, Parameswaran
   Raman, Mingyi Hong, Shoham Sabach, Branislav Kveton, Volkan Cevher, "MADA: Meta-Adaptive
   Optimizers through hyper-gradient Descent", arXiv:2401.08893 (v3),
   https://arxiv.org/abs/2401.08893. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2401_08893.AVGradSoundness

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stochastic Trajectory of AVGrad with Momentum

This module defines the windowed multi-step conditional expectation operator, pathwise filtration
and bounded-measurability predicates, and the stochastic iterate and moment sequences of the AVGrad
optimizer with first-order momentum ($\beta_1 \in [0, 1)$) from Appendix B.2 of *MADA:
Meta-Adaptive Optimizers through hyper-gradient Descent* (`arXiv:2401.08893v3`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_08893.avgradMomCondExpAfter`,
  `Papers.arxiv_2401_08893.avgradMomExpect`,
  `Papers.arxiv_2401_08893.avgradMomCondExpAfter_add`: windowed multi-step conditional
  expectation $\mathbb{E}_s$ integrating out $m$ future minibatch draws $\xi_{s+1}, \dots,
  \xi_{s+m}$, total horizon-$T$ expectation $\mathbb{E}$, and the exact syntactic tower identity.
- `Papers.arxiv_2401_08893.avgradMomX`, `Papers.arxiv_2401_08893.avgradMomGrad`,
  `Papers.arxiv_2401_08893.avgradMomM`, `Papers.arxiv_2401_08893.avgradMomV`,
  `Papers.arxiv_2401_08893.avgradMomVSum`, `Papers.arxiv_2401_08893.avgradMomSmallU`,
  `Papers.arxiv_2401_08893.avgradMomBigU`, `Papers.arxiv_2401_08893.avgradMomVTildeSum`:
  stochastic trajectory of AVGrad with momentum $\beta_1 \in [0, 1)$, first- and second-moment
  moving averages $m_{t,i}$ and $v_{t,i}$, cumulative second moment $v_{t,i}^{(\mathrm{sum})}$,
  normalized moment and gradient vectors $u_t$ and $U_t$, and lag-$k$ conditional cumulative second
  moment $\tilde{v}_{t,k,i}^{(\mathrm{sum})}$.

## Source correspondence

- Appendix B.2: `avgradMomCondExpAfter`, `avgradMomExpect`, `avgradMomX`, `avgradMomGrad`,
  `avgradMomM`, `avgradMomV`, `avgradMomVSum`, `avgradMomSmallU`, `avgradMomBigU`,
  `avgradMomVTildeSum`, `avgradMomX_succ`.
-/

public section

namespace Papers.arxiv_2401_08893

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

/-! ### Windowed Multi-Step Conditional Expectation -/

private noncomputable def stepExp {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) (t : ℕ)
    (H : (ℕ → Ξ) → ℝ) (ξ : ℕ → Ξ) : ℝ :=
  ∫ ω : Ξ, H (Function.update ξ t ω) ∂μ

/-- Windowed multi-step conditional expectation $\mathbb{E}_s$, integrating out the $m$ coordinates
  $s + 1, \dots, s + m$ of a sample path $\xi : \mathbb{N} \to \Xi$ with respect to the minibatch
  distribution $\mu$. -/
noncomputable def avgradMomCondExpAfter {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) (s : ℕ) :
    ℕ → ((ℕ → Ξ) → ℝ) → ((ℕ → Ξ) → ℝ)
  | 0, H => H
  | m + 1, H =>
      avgradMomCondExpAfter μ s m (fun ξ ↦ ∫ ω : Ξ, H (Function.update ξ (s + m + 1) ω) ∂μ)

@[simp, grind =]
theorem avgradMomCondExpAfter_zero {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) (s : ℕ)
    (H : (ℕ → Ξ) → ℝ) : avgradMomCondExpAfter μ s 0 H = H := by rfl

@[simp, grind =]
theorem avgradMomCondExpAfter_succ {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) (s m : ℕ)
    (H : (ℕ → Ξ) → ℝ) :
    avgradMomCondExpAfter μ s (m + 1) H =
      avgradMomCondExpAfter μ s m
        (fun ξ ↦ ∫ ω : Ξ, H (Function.update ξ (s + m + 1) ω) ∂μ) := by rfl

/-- Total expectation over the first $T$ minibatch draws $\xi_1, \dots, \xi_T$. -/
@[expose] noncomputable def avgradMomExpect {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) (T : ℕ)
    (H : (ℕ → Ξ) → ℝ) (ξ : ℕ → Ξ) : ℝ :=
  avgradMomCondExpAfter μ 0 T H ξ

theorem avgradMomExpect_def {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) (T : ℕ)
    (H : (ℕ → Ξ) → ℝ) (ξ : ℕ → Ξ) :
    avgradMomExpect μ T H ξ = avgradMomCondExpAfter μ 0 T H ξ := by rfl

@[simp, grind =]
theorem avgradMomExpect_zero {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ)
    (H : (ℕ → Ξ) → ℝ) (ξ : ℕ → Ξ) : avgradMomExpect μ 0 H ξ = H ξ := by rfl

/-- Exact syntactic tower property for windowed multi-step conditional expectations:
  integrating out $b + m$ coordinates after $a$ equals integrating out $m$ coordinates after
  $a + b$ followed by $b$ coordinates after $a$. -/
theorem avgradMomCondExpAfter_add {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) (a b m : ℕ)
    (H : (ℕ → Ξ) → ℝ) :
    avgradMomCondExpAfter μ a (b + m) H =
      avgradMomCondExpAfter μ a b (avgradMomCondExpAfter μ (a + b) m H) := by
  induction m generalizing H with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, avgradMomCondExpAfter_succ, avgradMomCondExpAfter_succ, ← ih]
    simp only [Nat.add_assoc]

/-- Predicate stating that a real-valued functional on sample paths depends only on coordinates
  at most $s$. -/
def DependsUpTo {Ξ : Type*} (s : ℕ) (H : (ℕ → Ξ) → ℝ) : Prop :=
  ∀ ξ₁ ξ₂ : ℕ → Ξ, (∀ j ≤ s, ξ₁ j = ξ₂ j) → H ξ₁ = H ξ₂

/-- Monotonicity of `DependsUpTo` in the prefix horizon $s_1 \le s_2$. -/
theorem DependsUpTo.mono {Ξ : Type*} {s₁ s₂ : ℕ} {H : (ℕ → Ξ) → ℝ}
    (h : DependsUpTo s₁ H) (hs : s₁ ≤ s₂) : DependsUpTo s₂ H :=
  fun ξ₁ ξ₂ hξ ↦ h ξ₁ ξ₂ fun j hj ↦ hξ j (hj.trans hs)

/-- Constant functionals satisfy `DependsUpTo s` for every $s$. -/
theorem DependsUpTo.const {Ξ : Type*} (s : ℕ) (c : ℝ) :
    DependsUpTo s (fun _ : ℕ → Ξ ↦ c) := fun _ _ _ ↦ rfl

/-- Pointwise addition preserves `DependsUpTo s`. -/
theorem DependsUpTo.add {Ξ : Type*} {s : ℕ} {H₁ H₂ : (ℕ → Ξ) → ℝ}
    (h₁ : DependsUpTo s H₁) (h₂ : DependsUpTo s H₂) : DependsUpTo s (fun ξ ↦ H₁ ξ + H₂ ξ) :=
  fun ξ₁ ξ₂ hξ ↦ by dsimp; rw [h₁ ξ₁ ξ₂ hξ, h₂ ξ₁ ξ₂ hξ]

/-- Pointwise subtraction preserves `DependsUpTo s`. -/
theorem DependsUpTo.sub {Ξ : Type*} {s : ℕ} {H₁ H₂ : (ℕ → Ξ) → ℝ}
    (h₁ : DependsUpTo s H₁) (h₂ : DependsUpTo s H₂) : DependsUpTo s (fun ξ ↦ H₁ ξ - H₂ ξ) :=
  fun ξ₁ ξ₂ hξ ↦ by dsimp; rw [h₁ ξ₁ ξ₂ hξ, h₂ ξ₁ ξ₂ hξ]

/-- Pointwise multiplication preserves `DependsUpTo s`. -/
theorem DependsUpTo.mul {Ξ : Type*} {s : ℕ} {H₁ H₂ : (ℕ → Ξ) → ℝ}
    (h₁ : DependsUpTo s H₁) (h₂ : DependsUpTo s H₂) : DependsUpTo s (fun ξ ↦ H₁ ξ * H₂ ξ) :=
  fun ξ₁ ξ₂ hξ ↦ by dsimp; rw [h₁ ξ₁ ξ₂ hξ, h₂ ξ₁ ξ₂ hξ]

/-- Pointwise division preserves `DependsUpTo s`. -/
theorem DependsUpTo.div {Ξ : Type*} {s : ℕ} {H₁ H₂ : (ℕ → Ξ) → ℝ}
    (h₁ : DependsUpTo s H₁) (h₂ : DependsUpTo s H₂) : DependsUpTo s (fun ξ ↦ H₁ ξ / H₂ ξ) :=
  fun ξ₁ ξ₂ hξ ↦ by dsimp; rw [h₁ ξ₁ ξ₂ hξ, h₂ ξ₁ ξ₂ hξ]

/-- Post-composition with a unary function preserves `DependsUpTo s`. -/
theorem DependsUpTo.comp {Ξ : Type*} {s : ℕ} {H : (ℕ → Ξ) → ℝ} (f : ℝ → ℝ)
    (h : DependsUpTo s H) : DependsUpTo s (fun ξ ↦ f (H ξ)) :=
  fun ξ₁ ξ₂ hξ ↦ by dsimp; rw [h ξ₁ ξ₂ hξ]

/-- Finite summation preserves `DependsUpTo s`. -/
theorem DependsUpTo.sum {Ξ : Type*} {s : ℕ} {ι : Type*} (I : Finset ι)
    {F : ι → (ℕ → Ξ) → ℝ} (hF : ∀ i ∈ I, DependsUpTo s (F i)) :
    DependsUpTo s (fun ξ ↦ ∑ i ∈ I, F i ξ) :=
  fun ξ₁ ξ₂ hξ ↦ Finset.sum_congr rfl fun i hi ↦ hF i hi ξ₁ ξ₂ hξ

private theorem DependsUpTo.update_eq_of_lt {Ξ : Type*} {s t : ℕ} {H : (ℕ → Ξ) → ℝ}
    (h : DependsUpTo s H) (hst : s < t) (ξ : ℕ → Ξ) (ω : Ξ) :
    H (Function.update ξ t ω) = H ξ :=
  h _ _ fun j hj ↦ Function.update_of_ne (by omega) _ _

section MeasurableHelpers

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- Predicate stating that a functional $H : (\mathbb{N} \to \Xi) \to \mathbb{R}$ is measurable and
  uniformly bounded in absolute value. -/
def IsBddMeas (H : (ℕ → Ξ) → ℝ) : Prop :=
  Measurable H ∧ ∃ M : ℝ, ∀ ξ, |H ξ| ≤ M

/-- Measurability projection from `IsBddMeas`. -/
theorem IsBddMeas.measurable {H : (ℕ → Ξ) → ℝ} (h : IsBddMeas H) : Measurable H := h.1

private theorem measurable_update_prod (t : ℕ) :
    Measurable (fun p : (ℕ → Ξ) × Ξ ↦ Function.update p.1 t p.2) := by
  refine Measurable.of_eval fun n ↦ ?_
  by_cases h : n = t
  · subst h; simpa only [Function.update_self] using measurable_snd
  · have hne : (fun p : (ℕ → Ξ) × Ξ ↦ Function.update p.1 t p.2 n) =
        ((fun f : ℕ → Ξ ↦ f n) ∘ Prod.fst) := by ext p; exact Function.update_of_ne h _ _
    rw [hne]; exact (measurable_pi_apply n).comp measurable_fst

private theorem measurable_update_right (ξ : ℕ → Ξ) (t : ℕ) :
    Measurable (fun ω : Ξ ↦ Function.update ξ t ω) :=
  (measurable_update_prod t).comp (measurable_const.prodMk measurable_id)

private theorem IsBddMeas.integrable_update {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {H : (ℕ → Ξ) → ℝ} (hH : IsBddMeas H) (t : ℕ) (ξ : ℕ → Ξ) :
    Integrable (fun ω : Ξ ↦ H (Function.update ξ t ω)) μ := by
  rcases hH with ⟨hmeas, M, hM⟩
  refine Integrable.of_bound (hmeas.comp (measurable_update_right ξ t)).aestronglyMeasurable M ?_
  exact Filter.Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hM _

private theorem IsBddMeas.stepExp {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {H : (ℕ → Ξ) → ℝ} (hH : IsBddMeas H) (t : ℕ) : IsBddMeas (stepExp μ t H) := by
  rcases hH with ⟨hmeas, M, hM⟩
  have hcomp : StronglyMeasurable (fun p : (ℕ → Ξ) × Ξ ↦ H (Function.update p.1 t p.2)) :=
    (hmeas.comp (measurable_update_prod t)).stronglyMeasurable
  refine ⟨hcomp.integral_prod_right'.measurable, max M 0, fun ξ ↦ ?_⟩
  have hM' : ∀ ω, ‖H (Function.update ξ t ω)‖ ≤ max M 0 := fun ω ↦ by
    rw [Real.norm_eq_abs]; exact (hM _).trans (le_max_left M 0)
  have hle := norm_integral_le_of_norm_le (integrable_const (μ := μ) (max M 0))
    (Filter.Eventually.of_forall hM')
  change |∫ ω : Ξ, H (Function.update ξ t ω) ∂μ| ≤ max M 0
  rw [← Real.norm_eq_abs]; simpa using hle

/-- Windowed multi-step conditional expectation preserves bounded measurability. -/
theorem IsBddMeas.condExpAfter {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {H : (ℕ → Ξ) → ℝ} (hH : IsBddMeas H) (s m : ℕ) :
    IsBddMeas (avgradMomCondExpAfter μ s m H) := by
  induction m generalizing H with
  | zero => exact hH
  | succ m ih => exact ih (hH.stepExp (s + m + 1))

/-- Constant functionals are bounded and measurable. -/
theorem IsBddMeas.const (c : ℝ) : IsBddMeas (fun _ : ℕ → Ξ ↦ c) :=
  ⟨measurable_const, |c|, fun _ ↦ le_rfl⟩

/-- Pointwise sums of bounded measurable functionals are bounded and measurable. -/
theorem IsBddMeas.add {H₁ H₂ : (ℕ → Ξ) → ℝ} (h₁ : IsBddMeas H₁) (h₂ : IsBddMeas H₂) :
    IsBddMeas (fun ξ ↦ H₁ ξ + H₂ ξ) := by
  rcases h₁ with ⟨hm₁, M₁, hM₁⟩; rcases h₂ with ⟨hm₂, M₂, hM₂⟩
  exact ⟨hm₁.add hm₂, M₁ + M₂, fun ξ ↦ (abs_add_le _ _).trans (add_le_add (hM₁ ξ) (hM₂ ξ))⟩

/-- Pointwise differences of bounded measurable functionals are bounded and measurable. -/
theorem IsBddMeas.sub {H₁ H₂ : (ℕ → Ξ) → ℝ} (h₁ : IsBddMeas H₁) (h₂ : IsBddMeas H₂) :
    IsBddMeas (fun ξ ↦ H₁ ξ - H₂ ξ) := by
  rcases h₁ with ⟨hm₁, M₁, hM₁⟩; rcases h₂ with ⟨hm₂, M₂, hM₂⟩
  exact ⟨hm₁.sub hm₂, M₁ + M₂, fun ξ ↦ (abs_sub _ _).trans (add_le_add (hM₁ ξ) (hM₂ ξ))⟩

/-- Scalar multiples of bounded measurable functionals are bounded and measurable. -/
theorem IsBddMeas.const_mul {H : (ℕ → Ξ) → ℝ} (c : ℝ) (h : IsBddMeas H) :
    IsBddMeas (fun ξ ↦ c * H ξ) := by
  rcases h with ⟨hm, M, hM⟩
  refine ⟨measurable_const.mul hm, |c| * max M 0, fun ξ ↦ ?_⟩
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hM ξ).trans (le_max_left M 0)) (abs_nonneg c)

/-- Pointwise products of bounded measurable functionals are bounded and measurable. -/
theorem IsBddMeas.mul {H₁ H₂ : (ℕ → Ξ) → ℝ} (h₁ : IsBddMeas H₁) (h₂ : IsBddMeas H₂) :
    IsBddMeas (fun ξ ↦ H₁ ξ * H₂ ξ) := by
  rcases h₁ with ⟨hm₁, M₁, hM₁⟩; rcases h₂ with ⟨hm₂, M₂, hM₂⟩
  refine ⟨hm₁.mul hm₂, max M₁ 0 * max M₂ 0, fun ξ ↦ ?_⟩
  rw [abs_mul]
  exact mul_le_mul ((hM₁ ξ).trans (le_max_left M₁ 0)) ((hM₂ ξ).trans (le_max_left M₂ 0))
    (abs_nonneg _) (le_max_right M₁ 0)

/-- Pointwise squares of bounded measurable functionals are bounded and measurable. -/
theorem IsBddMeas.sq {H : (ℕ → Ξ) → ℝ} (h : IsBddMeas H) :
    IsBddMeas (fun ξ ↦ (H ξ) ^ 2) := by simpa only [pow_two] using h.mul h

/-- Finite sums of bounded measurable functionals are bounded and measurable. -/
theorem IsBddMeas.sum {ι : Type*} (I : Finset ι) {F : ι → (ℕ → Ξ) → ℝ}
    (hF : ∀ i ∈ I, IsBddMeas (F i)) : IsBddMeas (fun ξ ↦ ∑ i ∈ I, F i ξ) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using IsBddMeas.const 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Quotients of a bounded measurable functional by a measurable denominator bounded below by a
  positive constant are bounded and measurable. -/
theorem IsBddMeas.div_of_ge_pos {H D : (ℕ → Ξ) → ℝ} {c : ℝ}
    (hH : IsBddMeas H) (hD : Measurable D) (hc : 0 < c) (hle : ∀ ξ, c ≤ D ξ) :
    IsBddMeas (fun ξ ↦ H ξ / D ξ) := by
  rcases hH with ⟨hmH, M, hM⟩
  refine ⟨hmH.div hD, max M 0 / c, fun ξ ↦ ?_⟩
  rw [abs_div, abs_of_pos (hc.trans_le (hle ξ))]
  exact div_le_div₀ (le_max_right M 0) ((hM ξ).trans (le_max_left M 0)) hc (hle ξ)

private theorem stepExp_const (μ : Measure Ξ) [IsProbabilityMeasure μ] (t : ℕ) (c : ℝ) :
    stepExp μ t (fun _ ↦ c) = fun _ ↦ c := by ext ξ; simp [stepExp]

/-- Windowed conditional expectation on a probability space preserves constants. -/
theorem condExpAfter_const (μ : Measure Ξ) [IsProbabilityMeasure μ] (s m : ℕ) (c : ℝ) :
    avgradMomCondExpAfter μ s m (fun _ ↦ c) = fun _ ↦ c := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change avgradMomCondExpAfter μ s m (stepExp μ (s + m + 1) (fun _ ↦ c)) = fun _ ↦ c
    rw [stepExp_const, ih]

private theorem stepExp_add {μ : Measure Ξ} [IsProbabilityMeasure μ] (t : ℕ)
    {H₁ H₂ : (ℕ → Ξ) → ℝ} (h₁ : IsBddMeas H₁) (h₂ : IsBddMeas H₂) :
    stepExp μ t (fun ξ ↦ H₁ ξ + H₂ ξ) = fun ξ ↦ stepExp μ t H₁ ξ + stepExp μ t H₂ ξ := by
  ext ξ; exact integral_add (h₁.integrable_update t ξ) (h₂.integrable_update t ξ)

/-- Linearity of `avgradMomCondExpAfter` over addition of bounded measurable functionals. -/
theorem condExpAfter_add_fn {μ : Measure Ξ} [IsProbabilityMeasure μ] (s m : ℕ)
    {H₁ H₂ : (ℕ → Ξ) → ℝ} (h₁ : IsBddMeas H₁) (h₂ : IsBddMeas H₂) :
    avgradMomCondExpAfter μ s m (fun ξ ↦ H₁ ξ + H₂ ξ) =
      fun ξ ↦ avgradMomCondExpAfter μ s m H₁ ξ + avgradMomCondExpAfter μ s m H₂ ξ := by
  induction m generalizing H₁ H₂ with
  | zero => rfl
  | succ m ih =>
    change avgradMomCondExpAfter μ s m (stepExp μ (s + m + 1) (fun ξ ↦ H₁ ξ + H₂ ξ)) = _
    rw [stepExp_add (s + m + 1) h₁ h₂, ih (h₁.stepExp (s + m + 1)) (h₂.stepExp (s + m + 1))]; rfl

private theorem stepExp_sub {μ : Measure Ξ} [IsProbabilityMeasure μ] (t : ℕ)
    {H₁ H₂ : (ℕ → Ξ) → ℝ} (h₁ : IsBddMeas H₁) (h₂ : IsBddMeas H₂) :
    stepExp μ t (fun ξ ↦ H₁ ξ - H₂ ξ) = fun ξ ↦ stepExp μ t H₁ ξ - stepExp μ t H₂ ξ := by
  ext ξ; exact integral_sub (h₁.integrable_update t ξ) (h₂.integrable_update t ξ)

/-- Linearity of `avgradMomCondExpAfter` over subtraction of bounded measurable functionals. -/
theorem condExpAfter_sub_fn {μ : Measure Ξ} [IsProbabilityMeasure μ] (s m : ℕ)
    {H₁ H₂ : (ℕ → Ξ) → ℝ} (h₁ : IsBddMeas H₁) (h₂ : IsBddMeas H₂) :
    avgradMomCondExpAfter μ s m (fun ξ ↦ H₁ ξ - H₂ ξ) =
      fun ξ ↦ avgradMomCondExpAfter μ s m H₁ ξ - avgradMomCondExpAfter μ s m H₂ ξ := by
  induction m generalizing H₁ H₂ with
  | zero => rfl
  | succ m ih =>
    change avgradMomCondExpAfter μ s m (stepExp μ (s + m + 1) (fun ξ ↦ H₁ ξ - H₂ ξ)) = _
    rw [stepExp_sub (s + m + 1) h₁ h₂, ih (h₁.stepExp (s + m + 1)) (h₂.stepExp (s + m + 1))]; rfl

private theorem stepExp_const_mul (μ : Measure Ξ) (t : ℕ) (c : ℝ) (H : (ℕ → Ξ) → ℝ) :
    stepExp μ t (fun ξ ↦ c * H ξ) = fun ξ ↦ c * stepExp μ t H ξ := by
  ext ξ; exact integral_const_mul c _

/-- Homogeneity of `avgradMomCondExpAfter` under constant scalar multiplication. -/
theorem condExpAfter_const_mul (μ : Measure Ξ) (s m : ℕ) (c : ℝ) (H : (ℕ → Ξ) → ℝ) :
    avgradMomCondExpAfter μ s m (fun ξ ↦ c * H ξ) =
      fun ξ ↦ c * avgradMomCondExpAfter μ s m H ξ := by
  induction m generalizing H with
  | zero => rfl
  | succ m ih =>
    change avgradMomCondExpAfter μ s m (stepExp μ (s + m + 1) (fun ξ ↦ c * H ξ)) = _
    rw [stepExp_const_mul, ih]; rfl

/-- Linearity of `avgradMomCondExpAfter` over finite sums of bounded measurable functionals. -/
theorem condExpAfter_sum {μ : Measure Ξ} [IsProbabilityMeasure μ] (s m : ℕ)
    {ι : Type*} (I : Finset ι) {F : ι → (ℕ → Ξ) → ℝ} (hF : ∀ i ∈ I, IsBddMeas (F i)) :
    avgradMomCondExpAfter μ s m (fun ξ ↦ ∑ i ∈ I, F i ξ) =
      fun ξ ↦ ∑ i ∈ I, avgradMomCondExpAfter μ s m (F i) ξ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact condExpAfter_const μ s m (0 : ℝ)
  | @insert a J ha ih =>
    have hsum_eq : (fun ξ ↦ ∑ i ∈ insert a J, F i ξ) = fun ξ ↦ F a ξ + ∑ i ∈ J, F i ξ := by
      ext ξ; exact Finset.sum_insert ha
    rw [hsum_eq, condExpAfter_add_fn s m (hF a (Finset.mem_insert_self a J))
      (IsBddMeas.sum J fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]
    ext ξ; simp only [Finset.sum_insert ha]

private theorem stepExp_mono {μ : Measure Ξ} [IsProbabilityMeasure μ] (t : ℕ)
    {H₁ H₂ : (ℕ → Ξ) → ℝ} (h₁ : IsBddMeas H₁) (h₂ : IsBddMeas H₂) (hle : ∀ ξ, H₁ ξ ≤ H₂ ξ) :
    ∀ ξ, stepExp μ t H₁ ξ ≤ stepExp μ t H₂ ξ := fun ξ ↦
  integral_mono (h₁.integrable_update t ξ) (h₂.integrable_update t ξ) fun _ ↦ hle _

/-- Monotonicity of `avgradMomCondExpAfter` on bounded measurable functionals. -/
theorem condExpAfter_mono {μ : Measure Ξ} [IsProbabilityMeasure μ] (s m : ℕ)
    {H₁ H₂ : (ℕ → Ξ) → ℝ} (h₁ : IsBddMeas H₁) (h₂ : IsBddMeas H₂) (hle : ∀ ξ, H₁ ξ ≤ H₂ ξ) :
    ∀ ξ, avgradMomCondExpAfter μ s m H₁ ξ ≤ avgradMomCondExpAfter μ s m H₂ ξ := by
  induction m generalizing H₁ H₂ with
  | zero => exact hle
  | succ m ih =>
    exact ih (h₁.stepExp (s + m + 1)) (h₂.stepExp (s + m + 1))
      (stepExp_mono (s + m + 1) h₁ h₂ hle)

/-- Nonnegativity of `avgradMomCondExpAfter` on nonnegative bounded measurable functionals. -/
theorem condExpAfter_nonneg {μ : Measure Ξ} [IsProbabilityMeasure μ] (s m : ℕ)
    {H : (ℕ → Ξ) → ℝ} (hH : IsBddMeas H) (h0 : ∀ ξ, 0 ≤ H ξ) (ξ : ℕ → Ξ) :
    0 ≤ avgradMomCondExpAfter μ s m H ξ := by
  have hle := condExpAfter_mono (μ := μ) s m (IsBddMeas.const (Ξ := Ξ) 0) hH h0 ξ
  rwa [condExpAfter_const] at hle

private theorem DependsUpTo.stepExp_pred {r : ℕ} {H : (ℕ → Ξ) → ℝ}
    (h : DependsUpTo (r + 1) H) (μ : Measure Ξ) : DependsUpTo r (stepExp μ (r + 1) H) := by
  intro ξ₁ ξ₂ hξ; dsimp [stepExp]; congr 1; ext ω
  refine h _ _ fun j hj ↦ ?_
  by_cases hjr : j = r + 1
  · subst hjr; simp
  · simp [Function.update_of_ne hjr, hξ j (by omega)]

/-- Integrating out $m$ coordinates after step $s$ reduces dependence from $s + m$ to $s$. -/
theorem DependsUpTo.condExpAfter_reduce {s m : ℕ} {H : (ℕ → Ξ) → ℝ}
    (h : DependsUpTo (s + m) H) (μ : Measure Ξ) :
    DependsUpTo s (avgradMomCondExpAfter μ s m H) := by
  induction m generalizing H with
  | zero => simpa using h
  | succ m ih => exact ih (h.stepExp_pred μ)

private theorem DependsUpTo.stepExp_eq_self {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {s t : ℕ} {H : (ℕ → Ξ) → ℝ} (h : DependsUpTo s H) (hst : s < t) : stepExp μ t H = H := by
  ext ξ; dsimp [stepExp]; simp [h.update_eq_of_lt hst ξ]

/-- If $H$ depends only on coordinates $\le s$, integrating out coordinates after $s$ leaves $H$
  unchanged. -/
theorem DependsUpTo.condExpAfter_eq_self {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {s : ℕ} (m : ℕ) {H : (ℕ → Ξ) → ℝ} (h : DependsUpTo s H) :
    avgradMomCondExpAfter μ s m H = H := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change avgradMomCondExpAfter μ s m (stepExp μ (s + m + 1) H) = H
    rw [h.stepExp_eq_self (by omega), ih]

private theorem DependsUpTo.stepExp_mul_left {s t : ℕ} {G H : (ℕ → Ξ) → ℝ}
    (hG : DependsUpTo s G) (hst : s < t) (μ : Measure Ξ) :
    stepExp μ t (fun ξ ↦ G ξ * H ξ) = fun ξ ↦ G ξ * stepExp μ t H ξ := by
  ext ξ; dsimp [stepExp]; simp only [hG.update_eq_of_lt hst ξ]; exact integral_const_mul (G ξ) _

/-- Pull-out property for `avgradMomCondExpAfter` when the left factor depends only on coordinates
  $\le s$. -/
theorem DependsUpTo.condExpAfter_mul_left {s : ℕ} (m : ℕ) {G H : (ℕ → Ξ) → ℝ}
    (hG : DependsUpTo s G) (μ : Measure Ξ) :
    avgradMomCondExpAfter μ s m (fun ξ ↦ G ξ * H ξ) =
      fun ξ ↦ G ξ * avgradMomCondExpAfter μ s m H ξ := by
  induction m generalizing H with
  | zero => rfl
  | succ m ih =>
    change avgradMomCondExpAfter μ s m (stepExp μ (s + m + 1) (fun ξ ↦ G ξ * H ξ)) = _
    rw [hG.stepExp_mul_left (by omega), ih]; rfl

/-- If $H$ depends only on coordinates $\le t$ and $t \le T$, then `avgradMomExpect μ T H`
  coincides with `avgradMomExpect μ t H`. -/
theorem DependsUpTo.expect_eq_of_le {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {t T : ℕ} {H : (ℕ → Ξ) → ℝ} (h : DependsUpTo t H) (htT : t ≤ T) (ξ : ℕ → Ξ) :
    avgradMomExpect μ T H ξ = avgradMomExpect μ t H ξ := by
  rw [avgradMomExpect_def, avgradMomExpect_def, ← Nat.add_sub_of_le htT,
    avgradMomCondExpAfter_add μ 0 t (T - t), Nat.zero_add, h.condExpAfter_eq_self (T - t)]

end MeasurableHelpers

/-! ### Appendix B.2: AVGrad with Momentum ($\beta_1 \in [0, 1)$) Trajectory -/

/-- Parameter trajectory $x_t(\xi) \in \mathbb{R}^d$ of AVGrad with momentum $\beta_1 \in [0, 1)$
  and second-moment parameter $\beta_2 \in [0, 1)$, initialized at $x_0$ and updated by
  $x_{t+1,i} = x_{t,i} - \alpha \frac{m_{t+1,i}}{\sqrt{\epsilon + v_{t+1,i}^{(sum)}}}$. -/
noncomputable def avgradMomX {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (α ε β₁ β₂ : ℝ) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ξ : ℕ → Ξ) : EuclideanSpace ℝ (Fin d) :=
  (Nat.rec (motive := fun _ ↦
      EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ))
    (x₀, 0, 0, 0)
    (fun s st ↦
      let g : Fin d → ℝ := fun i ↦ gradf (ξ (s + 1)) st.1 i
      let m' : Fin d → ℝ := fun i ↦ β₁ * st.2.1 i + g i
      let v' : Fin d → ℝ := fun i ↦ β₂ * st.2.2.1 i + (g i) ^ 2
      let vSum' : Fin d → ℝ := fun i ↦ st.2.2.2 i + v' i
      let u' : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 (fun i ↦ m' i / Real.sqrt (ε + vSum' i))
      (st.1 - α • u', m', v', vSum'))
    t).1

@[simp, grind =]
theorem avgradMomX_zero {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₁ β₂ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ξ) :
    avgradMomX x₀ α ε β₁ β₂ gradf 0 ξ = x₀ := by rfl

/-- Stochastic gradient coordinate $g_{t,i}(\xi) = \nabla_i f_t(x_{t-1}(\xi))$ for $t \ge 1$
  (and $0$ at $t = 0$). -/
noncomputable def avgradMomGrad {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (α ε β₁ β₂ : ℝ) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) : ℝ :=
  if t = 0 then 0 else gradf (ξ t) (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ) i

@[simp, grind =]
theorem avgradMomGrad_zero {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₁ β₂ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Ξ) (i : Fin d) : avgradMomGrad x₀ α ε β₁ β₂ gradf 0 ξ i = 0 := by rfl

@[simp, grind =]
theorem avgradMomGrad_succ {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₁ β₂ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) :
    avgradMomGrad x₀ α ε β₁ β₂ gradf (t + 1) ξ i =
      gradf (ξ (t + 1)) (avgradMomX x₀ α ε β₁ β₂ gradf t ξ) i := by rfl

/-- Unnormalized first-moment moving average $m_{t,i} = \sum_{j=1}^t \beta_1^{t-j} g_{j,i}$
  satisfying $m_{t,i} = \beta_1 m_{t-1,i} + g_{t,i}$. -/
noncomputable def avgradMomM {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₁ β₂ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) : ℝ :=
  emaSum β₁ (fun j ↦ avgradMomGrad x₀ α ε β₁ β₂ gradf j ξ i) t

/-- Unnormalized second-moment moving average $v_{t,i} = \sum_{j=1}^t \beta_2^{t-j} g_{j,i}^2$
  satisfying $v_{t,i} = \beta_2 v_{t-1,i} + g_{t,i}^2$. -/
noncomputable def avgradMomV {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₁ β₂ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) : ℝ :=
  emaSum β₂ (fun j ↦ (avgradMomGrad x₀ α ε β₁ β₂ gradf j ξ i) ^ 2) t

/-- Cumulative second-moment sum
  $v_{t,i}^{(sum)} = \sum_{\tau=1}^t v_{\tau,i} =
  \sum_{\tau=1}^t \sum_{j=1}^\tau \beta_2^{\tau-j} g_{j,i}^2$. -/
noncomputable def avgradMomVSum {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₁ β₂ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) : ℝ :=
  cumEmaSum β₂ (fun j ↦ (avgradMomGrad x₀ α ε β₁ β₂ gradf j ξ i) ^ 2) t

/-- Normalized first-moment step vector $u_t(\xi) \in \mathbb{R}^d$ with coordinates
  $u_{t,i} = \frac{m_{t,i}}{\sqrt{\epsilon + v_{t,i}^{(sum)}}}$. -/
noncomputable def avgradMomSmallU {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (α ε β₁ β₂ : ℝ) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ξ : ℕ → Ξ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦
    avgradMomM x₀ α ε β₁ β₂ gradf t ξ i /
      Real.sqrt (ε + avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ i))

/-- Normalized current-gradient vector $U_t(\xi) \in \mathbb{R}^d$ with coordinates
  $U_{t,i} = \frac{g_{t,i}}{\sqrt{\epsilon + v_{t,i}^{(sum)}}}$. -/
noncomputable def avgradMomBigU {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (α ε β₁ β₂ : ℝ) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ξ : ℕ → Ξ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦
    avgradMomGrad x₀ α ε β₁ β₂ gradf t ξ i /
      Real.sqrt (ε + avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ i))

/-- Conditional cumulative second-moment sum $\tilde{v}_{t,k,i}^{(sum)}(\xi)$, defined by applying
  the $k$-step conditional expectation $\mathbb{E}_{t-k}$ after step $t - k$ to
  $v_{t,i}^{(sum)}$. -/
noncomputable def avgradMomVTildeSum {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₁ β₂ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t k : ℕ) (ξ : ℕ → Ξ) (i : Fin d) : ℝ :=
  avgradMomCondExpAfter μ (t - k) k
    (fun ξ' ↦ avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ' i) ξ

/-- Defining formula for `avgradMomGrad`. -/
theorem avgradMomGrad_def {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (α ε β₁ β₂ : ℝ) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) :
    avgradMomGrad x₀ α ε β₁ β₂ gradf t ξ i =
      if t = 0 then 0 else gradf (ξ t) (avgradMomX x₀ α ε β₁ β₂ gradf (t - 1) ξ) i := by rfl

/-- Defining formula for `avgradMomM` in terms of `emaSum`. -/
theorem avgradMomM_def {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₁ β₂ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) :
    avgradMomM x₀ α ε β₁ β₂ gradf t ξ i =
      emaSum β₁ (fun j ↦ avgradMomGrad x₀ α ε β₁ β₂ gradf j ξ i) t := by rfl

@[simp, grind =]
theorem avgradMomM_zero {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₁ β₂ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Ξ) (i : Fin d) : avgradMomM x₀ α ε β₁ β₂ gradf 0 ξ i = 0 := by
  simp [avgradMomM]

@[simp, grind =]
theorem avgradMomM_succ {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₁ β₂ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) :
    avgradMomM x₀ α ε β₁ β₂ gradf (t + 1) ξ i =
      β₁ * avgradMomM x₀ α ε β₁ β₂ gradf t ξ i +
        avgradMomGrad x₀ α ε β₁ β₂ gradf (t + 1) ξ i := by
  simp [avgradMomM, emaSum_succ]

/-- Defining formula for `avgradMomV` in terms of `emaSum`. -/
theorem avgradMomV_def {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₁ β₂ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) :
    avgradMomV x₀ α ε β₁ β₂ gradf t ξ i =
      emaSum β₂ (fun j ↦ (avgradMomGrad x₀ α ε β₁ β₂ gradf j ξ i) ^ 2) t := by rfl

@[simp, grind =]
theorem avgradMomV_zero {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₁ β₂ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Ξ) (i : Fin d) : avgradMomV x₀ α ε β₁ β₂ gradf 0 ξ i = 0 := by
  simp [avgradMomV]

@[simp, grind =]
theorem avgradMomV_succ {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₁ β₂ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) :
    avgradMomV x₀ α ε β₁ β₂ gradf (t + 1) ξ i =
      β₂ * avgradMomV x₀ α ε β₁ β₂ gradf t ξ i +
        (avgradMomGrad x₀ α ε β₁ β₂ gradf (t + 1) ξ i) ^ 2 := by
  simp [avgradMomV, emaSum_succ]

/-- Defining formula for `avgradMomVSum` in terms of `cumEmaSum`. -/
theorem avgradMomVSum_def {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₁ β₂ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) :
    avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ i =
      cumEmaSum β₂ (fun j ↦ (avgradMomGrad x₀ α ε β₁ β₂ gradf j ξ i) ^ 2) t := by rfl

@[simp, grind =]
theorem avgradMomVSum_zero {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₁ β₂ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Ξ) (i : Fin d) : avgradMomVSum x₀ α ε β₁ β₂ gradf 0 ξ i = 0 := by
  simp [avgradMomVSum]

@[simp, grind =]
theorem avgradMomVSum_succ {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₁ β₂ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) :
    avgradMomVSum x₀ α ε β₁ β₂ gradf (t + 1) ξ i =
      avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ i +
        avgradMomV x₀ α ε β₁ β₂ gradf (t + 1) ξ i := by
  simp [avgradMomVSum, avgradMomV, cumEmaSum_succ]

/-- Coordinate evaluation of `avgradMomSmallU`. -/
@[simp, grind =]
theorem avgradMomSmallU_apply {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (α ε β₁ β₂ : ℝ) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) :
    avgradMomSmallU x₀ α ε β₁ β₂ gradf t ξ i =
      avgradMomM x₀ α ε β₁ β₂ gradf t ξ i /
        Real.sqrt (ε + avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ i) := by rfl

/-- Coordinate evaluation of `avgradMomBigU`. -/
@[simp, grind =]
theorem avgradMomBigU_apply {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (α ε β₁ β₂ : ℝ) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) :
    avgradMomBigU x₀ α ε β₁ β₂ gradf t ξ i =
      avgradMomGrad x₀ α ε β₁ β₂ gradf t ξ i /
        Real.sqrt (ε + avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ i) := by rfl

/-- Defining formula for `avgradMomVTildeSum`. -/
theorem avgradMomVTildeSum_def {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₁ β₂ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t k : ℕ) (ξ : ℕ → Ξ) (i : Fin d) :
    avgradMomVTildeSum μ x₀ α ε β₁ β₂ gradf t k ξ i =
      avgradMomCondExpAfter μ (t - k) k
        (fun ξ' ↦ avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ' i) ξ := by rfl

private theorem avgradMomX_rec_snd {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (α ε β₁ β₂ : ℝ) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ξ : ℕ → Ξ) :
    (Nat.rec (motive := fun _ ↦
        EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ))
      (x₀, 0, 0, 0)
      (fun s st ↦
        let g : Fin d → ℝ := fun i ↦ gradf (ξ (s + 1)) st.1 i
        let m' : Fin d → ℝ := fun i ↦ β₁ * st.2.1 i + g i
        let v' : Fin d → ℝ := fun i ↦ β₂ * st.2.2.1 i + (g i) ^ 2
        let vSum' : Fin d → ℝ := fun i ↦ st.2.2.2 i + v' i
        let u' : EuclideanSpace ℝ (Fin d) :=
          WithLp.toLp 2 (fun i ↦ m' i / Real.sqrt (ε + vSum' i))
        (st.1 - α • u', m', v', vSum'))
      t).2 =
      (avgradMomM x₀ α ε β₁ β₂ gradf t ξ,
       avgradMomV x₀ α ε β₁ β₂ gradf t ξ,
       avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ) := by
  induction t with
  | zero => ext i <;> simp [avgradMomM, avgradMomV, avgradMomVSum]
  | succ t ih =>
    rcases Prod.ext_iff.mp ih with ⟨hm, ih2⟩
    rcases Prod.ext_iff.mp ih2 with ⟨hv, hvs⟩
    ext i
    · dsimp; rw [hm, avgradMomM, emaSum_succ]; rfl
    · dsimp; rw [hv, avgradMomV, emaSum_succ]; rfl
    · dsimp at hm hv hvs ⊢
      unfold avgradMomVSum at hvs ⊢
      rw [hvs, hv, avgradMomV, cumEmaSum_succ, emaSum_succ]; rfl

/-- One-step parameter recurrence
  $x_{t+1}(\xi) = x_t(\xi) - \alpha \cdot u_{t+1}(\xi)$ for AVGrad with momentum. -/
@[simp, grind =]
theorem avgradMomX_succ {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₁ β₂ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ξ : ℕ → Ξ) :
    avgradMomX x₀ α ε β₁ β₂ gradf (t + 1) ξ =
      avgradMomX x₀ α ε β₁ β₂ gradf t ξ - α • avgradMomSmallU x₀ α ε β₁ β₂ gradf (t + 1) ξ := by
  have hrec := avgradMomX_rec_snd x₀ α ε β₁ β₂ gradf (t + 1) ξ
  rcases Prod.ext_iff.mp hrec with ⟨hm, hrec2⟩
  rcases Prod.ext_iff.mp hrec2 with ⟨_, hvs⟩
  dsimp [avgradMomX, avgradMomSmallU] at hm hvs ⊢
  rw [← hm, ← hvs]

/-! ### Nonnegativity, Past-Dependence, and Bounded Measurability of the Trajectory -/

private theorem avgradMomV_nonneg {Ξ : Type*} {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {α ε β₁ β₂ : ℝ} {gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hβ₂₀ : 0 ≤ β₂) (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) :
    0 ≤ avgradMomV x₀ α ε β₁ β₂ gradf t ξ i :=
  emaSum_nonneg hβ₂₀ (fun _ ↦ sq_nonneg _) t

/-- Nonnegativity of the cumulative second-moment sum `avgradMomVSum` when $\beta_2 \ge 0$. -/
theorem avgradMomVSum_nonneg {Ξ : Type*} {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {α ε β₁ β₂ : ℝ} {gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hβ₂₀ : 0 ≤ β₂) (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) :
    0 ≤ avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ i :=
  cumEmaSum_nonneg hβ₂₀ (fun _ ↦ sq_nonneg _) t

/-- Monotonicity of `avgradMomVSum` in the step index $t$ when $\beta_2 \ge 0$. -/
theorem avgradMomVSum_mono {Ξ : Type*} {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {α ε β₁ β₂ : ℝ} {gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hβ₂₀ : 0 ≤ β₂) (ξ : ℕ → Ξ) (i : Fin d) :
    Monotone (fun t ↦ avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ i) :=
  cumEmaSum_mono hβ₂₀ (fun _ ↦ sq_nonneg _)

/-- Pathwise locality of `avgradMomX`: if two sample paths agree on indices $\le t$, their
  iterates at step $t$ coincide. -/
theorem avgradMomX_eq_of_agree {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (α ε β₁ β₂ : ℝ) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ∀ (t : ℕ) {ξ₁ ξ₂ : ℕ → Ξ}, (∀ j ≤ t, ξ₁ j = ξ₂ j) →
      avgradMomX x₀ α ε β₁ β₂ gradf t ξ₁ = avgradMomX x₀ α ε β₁ β₂ gradf t ξ₂ := by
  have hrec : ∀ (t : ℕ) {ξ₁ ξ₂ : ℕ → Ξ}, (∀ j ≤ t, ξ₁ j = ξ₂ j) →
      avgradMomX x₀ α ε β₁ β₂ gradf t ξ₁ = avgradMomX x₀ α ε β₁ β₂ gradf t ξ₂ ∧
      avgradMomM x₀ α ε β₁ β₂ gradf t ξ₁ = avgradMomM x₀ α ε β₁ β₂ gradf t ξ₂ ∧
      avgradMomV x₀ α ε β₁ β₂ gradf t ξ₁ = avgradMomV x₀ α ε β₁ β₂ gradf t ξ₂ ∧
      avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ₁ = avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ₂ := by
    intro t; induction t with
    | zero => intro _ _ _; refine ⟨rfl, ?_, ?_, ?_⟩ <;> ext i <;>
        simp [avgradMomM, avgradMomV, avgradMomVSum]
    | succ t ih =>
      intro ξ₁ ξ₂ hξ
      rcases ih (fun j hj ↦ hξ j (by omega)) with ⟨hx, hm, hv, hvs⟩
      have hg : ∀ i, avgradMomGrad x₀ α ε β₁ β₂ gradf (t + 1) ξ₁ i =
          avgradMomGrad x₀ α ε β₁ β₂ gradf (t + 1) ξ₂ i := fun i ↦ by
        simp [avgradMomGrad_succ, hx, hξ (t + 1) le_rfl]
      have hm' : avgradMomM x₀ α ε β₁ β₂ gradf (t + 1) ξ₁ =
          avgradMomM x₀ α ε β₁ β₂ gradf (t + 1) ξ₂ := by
        ext i; simp only [avgradMomM, emaSum_succ]
        exact congrArg₂ (· + ·) (congrArg (β₁ * ·) (congrFun hm i)) (hg i)
      have hv' : avgradMomV x₀ α ε β₁ β₂ gradf (t + 1) ξ₁ =
          avgradMomV x₀ α ε β₁ β₂ gradf (t + 1) ξ₂ := by
        ext i; simp only [avgradMomV, emaSum_succ]
        exact congrArg₂ (· + ·) (congrArg (β₂ * ·) (congrFun hv i)) (congrArg (· ^ 2) (hg i))
      have hvs' : avgradMomVSum x₀ α ε β₁ β₂ gradf (t + 1) ξ₁ =
          avgradMomVSum x₀ α ε β₁ β₂ gradf (t + 1) ξ₂ := by
        ext i; simp only [avgradMomVSum, cumEmaSum_succ]
        exact congrArg₂ (· + ·) (congrFun hvs i) (congrFun hv' i)
      exact ⟨by simp only [avgradMomX_succ, avgradMomSmallU, hx, hm', hvs'], hm', hv', hvs'⟩
  exact fun t _ _ hξ ↦ (hrec t hξ).1

/-- Coordinate $i$ of `avgradMomGrad` at step $t$ depends only on coordinates $\le t$. -/
theorem dependsUpTo_avgradMomGrad {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (α ε β₁ β₂ : ℝ) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin d) :
    DependsUpTo t (fun ξ ↦ avgradMomGrad x₀ α ε β₁ β₂ gradf t ξ i) := by
  cases t with
  | zero => exact DependsUpTo.const 0 0
  | succ t =>
    intro ξ₁ ξ₂ hξ; simp only [avgradMomGrad_succ]
    rw [hξ (t + 1) le_rfl,
      avgradMomX_eq_of_agree x₀ α ε β₁ β₂ gradf t (fun j hj ↦ hξ j (by omega))]

private theorem dependsUpTo_avgradMomM {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (α ε β₁ β₂ : ℝ) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin d) : DependsUpTo t (fun ξ ↦ avgradMomM x₀ α ε β₁ β₂ gradf t ξ i) :=
  DependsUpTo.sum (Finset.Icc 1 t) fun j hj ↦ (DependsUpTo.const t (β₁ ^ (t - j))).mul
    ((dependsUpTo_avgradMomGrad x₀ α ε β₁ β₂ gradf j i).mono (Finset.mem_Icc.mp hj).2)

private theorem dependsUpTo_avgradMomV {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (α ε β₁ β₂ : ℝ) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin d) : DependsUpTo t (fun ξ ↦ avgradMomV x₀ α ε β₁ β₂ gradf t ξ i) :=
  DependsUpTo.sum (Finset.Icc 1 t) fun j hj ↦ (DependsUpTo.const t (β₂ ^ (t - j))).mul
    (((dependsUpTo_avgradMomGrad x₀ α ε β₁ β₂ gradf j i).mono
      (Finset.mem_Icc.mp hj).2).comp (· ^ 2))

/-- Coordinate $i$ of `avgradMomVSum` at step $t$ depends only on coordinates $\le t$. -/
theorem dependsUpTo_avgradMomVSum {Ξ : Type*} {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (α ε β₁ β₂ : ℝ) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin d) : DependsUpTo t (fun ξ ↦ avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ i) :=
  DependsUpTo.sum (Finset.Icc 1 t) fun τ hτ ↦
    (dependsUpTo_avgradMomV x₀ α ε β₁ β₂ gradf τ i).mono (Finset.mem_Icc.mp hτ).2

/-- Coordinate $i$ of `avgradMomSmallU` at step $t$ depends only on coordinates $\le t$. -/
theorem dependsUpTo_avgradMomSmallU_apply {Ξ : Type*} {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₁ β₂ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    DependsUpTo t (fun ξ ↦ avgradMomSmallU x₀ α ε β₁ β₂ gradf t ξ i) :=
  (dependsUpTo_avgradMomM x₀ α ε β₁ β₂ gradf t i).div
    (((DependsUpTo.const t ε).add
      (dependsUpTo_avgradMomVSum x₀ α ε β₁ β₂ gradf t i)).comp Real.sqrt)

/-- Coordinate $i$ of `avgradMomBigU` at step $t$ depends only on coordinates $\le t$. -/
theorem dependsUpTo_avgradMomBigU_apply {Ξ : Type*} {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₁ β₂ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    DependsUpTo t (fun ξ ↦ avgradMomBigU x₀ α ε β₁ β₂ gradf t ξ i) :=
  (dependsUpTo_avgradMomGrad x₀ α ε β₁ β₂ gradf t i).div
    (((DependsUpTo.const t ε).add
      (dependsUpTo_avgradMomVSum x₀ α ε β₁ β₂ gradf t i)).comp Real.sqrt)

/-- Evaluating $F$ along `avgradMomX` at step $t$ depends only on coordinates $\le t$. -/
theorem dependsUpTo_F_avgradMomX {Ξ : Type*} {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₁ β₂ : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    DependsUpTo t (fun ξ ↦ F (avgradMomX x₀ α ε β₁ β₂ gradf t ξ)) :=
  fun _ _ hξ ↦ congrArg F (avgradMomX_eq_of_agree x₀ α ε β₁ β₂ gradf t hξ)

/-- Coordinate $i$ of $\nabla F(x_t(\xi))$ depends only on coordinates $\le t$. -/
theorem dependsUpTo_gradF_avgradMomX {Ξ : Type*} {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₁ β₂ : ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    DependsUpTo t (fun ξ ↦ gradF (avgradMomX x₀ α ε β₁ β₂ gradf t ξ) i) :=
  fun _ _ hξ ↦ congrFun
    (congrArg (WithLp.ofLp ∘ gradF) (avgradMomX_eq_of_agree x₀ α ε β₁ β₂ gradf t hξ)) i

section TrajectoryBddMeas

variable {Ξ : Type*} [MeasurableSpace Ξ]

private theorem continuous_toLp (d : ℕ) :
    Continuous (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
  PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)

/-- Bounded measurability of all coordinates of $(x_t, m_t, v_t, v_t^{(\mathrm{sum})})$ along
  the AVGrad-with-momentum trajectory. -/
theorem isBddMeas_avgradMomTraj {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (α : ℝ) {ε : ℝ} (β₁ : ℝ) {β₂ R : ℝ}
    {gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hε : 0 < ε) (hβ₂₀ : 0 ≤ β₂)
    (hgradf_meas : ∀ i, Measurable (fun p : Ξ × (Fin d → ℝ) ↦ gradf p.1 (WithLp.toLp 2 p.2) i))
    (hR : ∀ ω x i, |gradf ω x i| ≤ R) (t : ℕ) :
    (∀ i, IsBddMeas (fun ξ ↦ avgradMomX x₀ α ε β₁ β₂ gradf t ξ i)) ∧
    (∀ i, IsBddMeas (fun ξ ↦ avgradMomM x₀ α ε β₁ β₂ gradf t ξ i)) ∧
    (∀ i, IsBddMeas (fun ξ ↦ avgradMomV x₀ α ε β₁ β₂ gradf t ξ i)) ∧
    (∀ i, IsBddMeas (fun ξ ↦ avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ i)) := by
  induction t with
  | zero =>
    refine ⟨fun i ↦ IsBddMeas.const (x₀ i), fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
      simpa [avgradMomM, avgradMomV, avgradMomVSum] using IsBddMeas.const (Ξ := Ξ) 0
  | succ t ih =>
    rcases ih with ⟨hx, hm, hv, hvs⟩
    have hX_meas : Measurable (fun ξ ↦ WithLp.ofLp (avgradMomX x₀ α ε β₁ β₂ gradf t ξ)) :=
      Measurable.of_eval fun i ↦ (hx i).1
    have hg : ∀ i, IsBddMeas (fun ξ ↦ avgradMomGrad x₀ α ε β₁ β₂ gradf (t + 1) ξ i) := fun i ↦
      ⟨(hgradf_meas i).comp ((measurable_pi_apply (t + 1)).prodMk hX_meas), R,
        fun ξ ↦ hR (ξ (t + 1)) (avgradMomX x₀ α ε β₁ β₂ gradf t ξ) i⟩
    have hm' : ∀ i, IsBddMeas (fun ξ ↦ avgradMomM x₀ α ε β₁ β₂ gradf (t + 1) ξ i) := fun i ↦ by
      have : (fun ξ ↦ avgradMomM x₀ α ε β₁ β₂ gradf (t + 1) ξ i) =
          fun ξ ↦ β₁ * avgradMomM x₀ α ε β₁ β₂ gradf t ξ i +
            avgradMomGrad x₀ α ε β₁ β₂ gradf (t + 1) ξ i := by ext ξ; simp [avgradMomM, emaSum_succ]
      rw [this]; exact ((hm i).const_mul β₁).add (hg i)
    have hv' : ∀ i, IsBddMeas (fun ξ ↦ avgradMomV x₀ α ε β₁ β₂ gradf (t + 1) ξ i) := fun i ↦ by
      have : (fun ξ ↦ avgradMomV x₀ α ε β₁ β₂ gradf (t + 1) ξ i) =
          fun ξ ↦ β₂ * avgradMomV x₀ α ε β₁ β₂ gradf t ξ i +
            (avgradMomGrad x₀ α ε β₁ β₂ gradf (t + 1) ξ i) ^ 2 := by
        ext ξ; simp [avgradMomV, emaSum_succ]
      rw [this]; exact ((hv i).const_mul β₂).add (hg i).sq
    have hvs' : ∀ i, IsBddMeas (fun ξ ↦ avgradMomVSum x₀ α ε β₁ β₂ gradf (t + 1) ξ i) := fun i ↦ by
      have : (fun ξ ↦ avgradMomVSum x₀ α ε β₁ β₂ gradf (t + 1) ξ i) =
          fun ξ ↦ avgradMomVSum x₀ α ε β₁ β₂ gradf t ξ i +
            avgradMomV x₀ α ε β₁ β₂ gradf (t + 1) ξ i := by
        ext ξ; simp [avgradMomVSum, avgradMomV, cumEmaSum_succ]
      rw [this]; exact (hvs i).add (hv' i)
    have hu' : ∀ i, IsBddMeas (fun ξ ↦ avgradMomSmallU x₀ α ε β₁ β₂ gradf (t + 1) ξ i) := fun i ↦
      (hm' i).div_of_ge_pos (Real.continuous_sqrt.measurable.comp (measurable_const.add (hvs' i).1))
        (Real.sqrt_pos.mpr hε) fun ξ ↦
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (avgradMomVSum_nonneg hβ₂₀ (t + 1) ξ i))
    have hx' : ∀ i, IsBddMeas (fun ξ ↦ avgradMomX x₀ α ε β₁ β₂ gradf (t + 1) ξ i) := fun i ↦ by
      have : (fun ξ ↦ avgradMomX x₀ α ε β₁ β₂ gradf (t + 1) ξ i) =
          fun ξ ↦ avgradMomX x₀ α ε β₁ β₂ gradf t ξ i -
            α * avgradMomSmallU x₀ α ε β₁ β₂ gradf (t + 1) ξ i := by ext ξ; simp [avgradMomX_succ]
      rw [this]; exact (hx i).sub ((hu' i).const_mul α)
    exact ⟨hx', hm', hv', hvs'⟩

/-- Bounded measurability of `avgradMomGrad` at step $t$ and coordinate $i$. -/
theorem isBddMeas_avgradMomGrad {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (α : ℝ) {ε : ℝ} (β₁ : ℝ) {β₂ R : ℝ}
    {gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hε : 0 < ε) (hβ₂₀ : 0 ≤ β₂)
    (hgradf_meas : ∀ i, Measurable (fun p : Ξ × (Fin d → ℝ) ↦ gradf p.1 (WithLp.toLp 2 p.2) i))
    (hR : ∀ ω x i, |gradf ω x i| ≤ R) (t : ℕ) (i : Fin d) :
    IsBddMeas (fun ξ ↦ avgradMomGrad x₀ α ε β₁ β₂ gradf t ξ i) := by
  cases t with
  | zero => simpa using IsBddMeas.const (Ξ := Ξ) 0
  | succ t =>
    have hx := (isBddMeas_avgradMomTraj x₀ α β₁ hε hβ₂₀ hgradf_meas hR t).1
    exact ⟨(hgradf_meas i).comp ((measurable_pi_apply (t + 1)).prodMk
      (Measurable.of_eval fun j ↦ (hx j).1)), R,
      fun ξ ↦ hR (ξ (t + 1)) (avgradMomX x₀ α ε β₁ β₂ gradf t ξ) i⟩

/-- Bounded measurability of `avgradMomSmallU` at step $t$ and coordinate $i$. -/
theorem isBddMeas_avgradMomSmallU_apply {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (α : ℝ) {ε : ℝ} (β₁ : ℝ) {β₂ R : ℝ}
    {gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hε : 0 < ε) (hβ₂₀ : 0 ≤ β₂)
    (hgradf_meas : ∀ i, Measurable (fun p : Ξ × (Fin d → ℝ) ↦ gradf p.1 (WithLp.toLp 2 p.2) i))
    (hR : ∀ ω x i, |gradf ω x i| ≤ R) (t : ℕ) (i : Fin d) :
    IsBddMeas (fun ξ ↦ avgradMomSmallU x₀ α ε β₁ β₂ gradf t ξ i) := by
  rcases isBddMeas_avgradMomTraj x₀ α β₁ hε hβ₂₀ hgradf_meas hR t with ⟨_, hm, _, hvs⟩
  exact (hm i).div_of_ge_pos (Real.continuous_sqrt.measurable.comp (measurable_const.add (hvs i).1))
    (Real.sqrt_pos.mpr hε) fun ξ ↦
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (avgradMomVSum_nonneg hβ₂₀ t ξ i))

/-- Bounded measurability of `avgradMomBigU` at step $t$ and coordinate $i$. -/
theorem isBddMeas_avgradMomBigU_apply {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (α : ℝ) {ε : ℝ} (β₁ : ℝ) {β₂ R : ℝ}
    {gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hε : 0 < ε) (hβ₂₀ : 0 ≤ β₂)
    (hgradf_meas : ∀ i, Measurable (fun p : Ξ × (Fin d → ℝ) ↦ gradf p.1 (WithLp.toLp 2 p.2) i))
    (hR : ∀ ω x i, |gradf ω x i| ≤ R) (t : ℕ) (i : Fin d) :
    IsBddMeas (fun ξ ↦ avgradMomBigU x₀ α ε β₁ β₂ gradf t ξ i) := by
  have hg := isBddMeas_avgradMomGrad x₀ α β₁ hε hβ₂₀ hgradf_meas hR t i
  have hvs := (isBddMeas_avgradMomTraj x₀ α β₁ hε hβ₂₀ hgradf_meas hR t).2.2.2
  exact hg.div_of_ge_pos (Real.continuous_sqrt.measurable.comp (measurable_const.add (hvs i).1))
    (Real.sqrt_pos.mpr hε) fun ξ ↦
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (avgradMomVSum_nonneg hβ₂₀ t ξ i))

private theorem avgradMomX_meas_and_bound {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (α : ℝ) {ε : ℝ} (β₁ : ℝ) {β₂ R : ℝ}
    {gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hε : 0 < ε) (hβ₂₀ : 0 ≤ β₂)
    (hgradf_meas : ∀ i, Measurable (fun p : Ξ × (Fin d → ℝ) ↦ gradf p.1 (WithLp.toLp 2 p.2) i))
    (hR : ∀ ω x i, |gradf ω x i| ≤ R) (t : ℕ) :
    Measurable (fun ξ ↦ WithLp.ofLp (avgradMomX x₀ α ε β₁ β₂ gradf t ξ)) ∧
      ∃ B : ℝ, ∀ ξ, ‖avgradMomX x₀ α ε β₁ β₂ gradf t ξ‖ ≤ B := by
  have hx := (isBddMeas_avgradMomTraj x₀ α β₁ hε hβ₂₀ hgradf_meas hR t).1
  choose M hM using fun j ↦ (hx j).2
  refine ⟨Measurable.of_eval fun j ↦ (hx j).1,
    Real.sqrt (∑ j : Fin d, (max (M j) 0) ^ 2), fun ξ ↦ ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [Real.norm_eq_abs, sq, sq]
  exact mul_self_le_mul_self (abs_nonneg _) ((hM j ξ).trans (le_max_left (M j) 0))

/-- Bounded measurability of $\nabla_i F(x_t(\xi))$ under $L$-smoothness and bounded stochastic
  gradients. -/
theorem isBddMeas_gradF_avgradMomX {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (α : ℝ) {ε : ℝ} (β₁ : ℝ) {β₂ L R : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hL : TauCeti.HasLipschitzGrad L F gradF) (hε : 0 < ε) (hβ₂₀ : 0 ≤ β₂)
    (hgradf_meas : ∀ i, Measurable (fun p : Ξ × (Fin d → ℝ) ↦ gradf p.1 (WithLp.toLp 2 p.2) i))
    (hR : ∀ ω x i, |gradf ω x i| ≤ R) (t : ℕ) (i : Fin d) :
    IsBddMeas (fun ξ ↦ gradF (avgradMomX x₀ α ε β₁ β₂ gradf t ξ) i) := by
  rcases avgradMomX_meas_and_bound x₀ α β₁ hε hβ₂₀ hgradf_meas hR t with ⟨hX_meas, B, hX_bound⟩
  have hcont : Continuous (fun v : Fin d → ℝ ↦ gradF (WithLp.toLp 2 v) i) :=
    ((EuclideanSpace.proj i).continuous.comp hL.continuous_grad).comp (continuous_toLp d)
  refine ⟨hcont.measurable.comp hX_meas, ‖gradF 0‖ + L * B, fun ξ ↦ ?_⟩
  have hcoord : |gradF (avgradMomX x₀ α ε β₁ β₂ gradf t ξ) i| ≤
      ‖gradF (avgradMomX x₀ α ε β₁ β₂ gradf t ξ)‖ := by
    simpa only [Real.norm_eq_abs] using
      PiLp.norm_apply_le (p := 2) (gradF (avgradMomX x₀ α ε β₁ β₂ gradf t ξ)) i
  have hlip := hL.lipschitz (avgradMomX x₀ α ε β₁ β₂ gradf t ξ) 0
  rw [sub_zero] at hlip
  have hnorm : ‖gradF (avgradMomX x₀ α ε β₁ β₂ gradf t ξ)‖ ≤
      ‖gradF 0‖ + ‖gradF (avgradMomX x₀ α ε β₁ β₂ gradf t ξ) - gradF 0‖ := by
    simpa using norm_add_le (gradF 0) (gradF (avgradMomX x₀ α ε β₁ β₂ gradf t ξ) - gradF 0)
  exact hcoord.trans (hnorm.trans (by linarith [mul_le_mul_of_nonneg_left (hX_bound ξ) hL.nonneg]))

/-- Bounded measurability of $F(x_t(\xi))$ under $L$-smoothness and bounded stochastic gradients. -/
theorem isBddMeas_F_avgradMomX {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (α : ℝ) {ε : ℝ} (β₁ : ℝ) {β₂ L R : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hL : TauCeti.HasLipschitzGrad L F gradF) (hε : 0 < ε) (hβ₂₀ : 0 ≤ β₂)
    (hgradf_meas : ∀ i, Measurable (fun p : Ξ × (Fin d → ℝ) ↦ gradf p.1 (WithLp.toLp 2 p.2) i))
    (hR : ∀ ω x i, |gradf ω x i| ≤ R) (t : ℕ) :
    IsBddMeas (fun ξ ↦ F (avgradMomX x₀ α ε β₁ β₂ gradf t ξ)) := by
  rcases avgradMomX_meas_and_bound x₀ α β₁ hε hβ₂₀ hgradf_meas hR t with ⟨hX_meas, B, hX_bound⟩
  have hcont : Continuous (fun v : Fin d → ℝ ↦ F (WithLp.toLp 2 v)) :=
    hL.continuous.comp (continuous_toLp d)
  refine ⟨hcont.measurable.comp hX_meas,
    |F 0| + ‖gradF 0‖ * B + L / 2 * B ^ 2, fun ξ ↦ ?_⟩
  set x := avgradMomX x₀ α ε β₁ β₂ gradf t ξ
  have hquad := hL.abs_sub_sub_inner_le 0 x
  rw [sub_zero] at hquad
  have hcs : |⟪gradF 0, x⟫| ≤ ‖gradF 0‖ * B :=
    (abs_real_inner_le_norm (gradF 0) x).trans
      (mul_le_mul_of_nonneg_left (hX_bound ξ) (norm_nonneg _))
  have hLsq : L / 2 * ‖x‖ ^ 2 ≤ L / 2 * B ^ 2 :=
    mul_le_mul_of_nonneg_left
      (by rw [sq, sq]; exact mul_self_le_mul_self (norm_nonneg x) (hX_bound ξ))
      (div_nonneg hL.nonneg zero_le_two)
  have h1 := abs_add_le (F 0 + ⟪gradF 0, x⟫) (F x - F 0 - ⟪gradF 0, x⟫)
  have h2 := abs_add_le (F 0) ⟪gradF 0, x⟫
  rw [show F 0 + ⟪gradF 0, x⟫ + (F x - F 0 - ⟪gradF 0, x⟫) = F x by ring] at h1
  linarith

end TrajectoryBddMeas

/-! ### Two-Point Bernoulli Measure on `Bool` -/

/-- Two-point weighted Dirac measure $p \delta_{\mathrm{true}} + q \delta_{\mathrm{false}}$ on
  `Bool`. -/
noncomputable def bernoulliMeasure (p q : ℝ≥0∞) : Measure Bool :=
  p • Measure.dirac true + q • Measure.dirac false

/-- When $p + q = 1$, `bernoulliMeasure p q` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_bernoulliMeasure {p q : ℝ≥0∞} (hpq : p + q = 1) :
    IsProbabilityMeasure (bernoulliMeasure p q) := by
  constructor; simp [bernoulliMeasure, hpq]

/-- Bochner integral of a real-valued function on `Bool` with respect to `bernoulliMeasure p q`. -/
theorem integral_bernoulliMeasure (p q : ℝ≥0∞) (hp : p ≠ ∞) (hq : q ≠ ∞)
    (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂(bernoulliMeasure p q) = p.toReal * f true + q.toReal * f false := by
  have hint1 : Integrable f (p • Measure.dirac true) :=
    (Integrable.of_finite (μ := Measure.dirac true)).smul_measure hp
  have hint2 : Integrable f (q • Measure.dirac false) :=
    (Integrable.of_finite (μ := Measure.dirac false)).smul_measure hq
  dsimp [bernoulliMeasure]
  rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]


end Papers.arxiv_2401_08893
