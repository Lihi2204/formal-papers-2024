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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2401_08893.AVGradSoundness

/-!
# Convergence of the Interpolated Adam–AVGrad Optimizer and AVGrad Without Momentum
Stochastic non-convex convergence analysis of the interpolated Adam–AVGrad optimizer ($\beta_1 = 0$)
and pure AVGrad ($\rho = 0$) from *MADA: Meta-Adaptive Optimizers through hyper-gradient Descent*
(`arXiv:2401.08893v3`, Section 4.2, Appendix A, and Appendix B.1) under standard Lean axioms. See
`README.md` (`## Formalization Notes`) for notes on the explicit-constant forms of Theorems 1 and 2.
## Main declarations
- `condExpStep`, `expectPrefix`, `DependsOnlyOnFirst`: single-step conditional expectation
  $\mathbb{E}_{t-1}$, iterated prefix expectation $\mathbb{E}$, and prefix-adaptation lemmas.
- `interpX`, `interpGrad`, `interpV`, `interpVSum`, `interpPsiBar`, `interpPsiTilde`, `interpU`:
  trajectory and second-moment accumulators of interpolated Adam–AVGrad ($\beta_1 = 0$).
- `approx_descent_single_draw`, `thm3_lemma1_approx_descent`: approximate descent direction lemma.
- `thm3_precise_repaired`, `thm3_precise_of_sq_add_eps_le`, `interpScaleE`,
  `thm3_interp_convergence`: explicit and asymptotic-form interpolated convergence bounds.
- `thm1_avgrad_no_momentum_repaired`, `thm1_avgrad_no_momentum_of_sq_add_eps_le`: pure AVGrad
  convergence bounds without momentum ($\rho = 0$, $0 \le \beta_2 < 1$).
- `exists_thm1_thm3_large_eps_counterexample`: smooth 1D counterexample to the unadjusted prefactor
  $R$ when $\epsilon$ is large relative to $R^2 / (1 - \beta_2)$.
## Source correspondence
- Section 4.2 (Theorem 1): `interpScaleE`, `thm3_interp_convergence` (holds unconditionally for
  all $\epsilon > 0$).
- Appendix A (precise statement of Theorem 1, Lemma 1, and summed descent inequality):
  `condExpStep`, `expectPrefix`, `interpX`, `interpGrad`, `interpV`, `interpVSum`, `interpPsiBar`,
  `interpPsiTilde`, `interpU`, `approx_descent_single_draw`, `thm3_lemma1_approx_descent`,
  `thm3_precise_repaired`, `thm3_precise_of_sq_add_eps_le` (bounded on the expected pre-step
  gradient average $\frac{1}{T}\sum_{t=0}^{T-1}\mathbb{E}[\|\nabla F(x_t)\|^2]$).
- Appendix B / B.1 (Theorem 2):
  `thm1_avgrad_no_momentum_repaired`, `thm1_avgrad_no_momentum_of_sq_add_eps_le`.
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory Metric Set Topology WithLp
open scoped RealInnerProductSpace
namespace Papers.arxiv_2401_08893
variable {Ξ : Type*}
/-! ### Part 1: Stochastic Minibatch Setup and Iterated Conditional Expectation -/
/-- Single-step conditional expectation $\mathbb{E}_{t-1}[H](\xi) = \int \omega, H(\xi[t \mapsto
\omega])\,\mathrm{d}\mu(\omega)$, integrating out the $t$-th minibatch draw $\xi(t) \sim \mu$ while
holding all other coordinates of $\xi$ fixed. -/
noncomputable def condExpStep [MeasurableSpace Ξ] (μ : Measure Ξ) (t : ℕ) (H : (ℕ → Ξ) → ℝ) (ξ : ℕ →
    Ξ) : ℝ := ∫ ω : Ξ, H (Function.update ξ t ω) ∂μ
/-- Defining equation for `condExpStep`. -/
theorem condExpStep_def [MeasurableSpace Ξ] (μ : Measure Ξ) (t : ℕ) (H : (ℕ → Ξ) → ℝ) (ξ : ℕ → Ξ) :
    condExpStep μ t H ξ = ∫ ω : Ξ, H (Function.update ξ t ω) ∂μ := rfl
/-- Pointwise evaluation of `condExpStep`. -/
@[simp, grind =] theorem condExpStep_apply [MeasurableSpace Ξ] (μ : Measure Ξ) (t : ℕ) (H : (ℕ → Ξ)
    → ℝ) (ξ : ℕ → Ξ) : condExpStep μ t H ξ = ∫ ω : Ξ, H (Function.update ξ t ω) ∂μ := rfl
/-- Iterated prefix expectation $\mathbb{E}[H](\xi)$ over minibatch draws $1, \dots, T$, defined
recursively by $\mathrm{expectPrefix}(\mu, 0, H) = H$ and $\mathrm{expectPrefix}(\mu, t + 1, H) =
\mathrm{expectPrefix}(\mu, t, \mathrm{condExpStep}(\mu, t + 1, H))$. -/
noncomputable def expectPrefix [MeasurableSpace Ξ] (μ : Measure Ξ) : ℕ → ((ℕ → Ξ) → ℝ) → ((ℕ → Ξ) →
    ℝ)
  | 0, H => H
  | t + 1, H => expectPrefix μ t (condExpStep μ (t + 1) H)
/-- At horizon $0$, `expectPrefix` is the identity operator. -/
@[simp, grind =] theorem expectPrefix_zero [MeasurableSpace Ξ] (μ : Measure Ξ) (H : (ℕ → Ξ) → ℝ) :
    expectPrefix μ 0 H = H := rfl
/-- At horizon $t + 1$, `expectPrefix` applies `condExpStep μ (t + 1)` followed by `expectPrefix μ
t`. -/
@[simp, grind =]
theorem expectPrefix_succ [MeasurableSpace Ξ] (μ : Measure Ξ) (t : ℕ) (H : (ℕ → Ξ) → ℝ) :
    expectPrefix μ (t + 1) H = expectPrefix μ t (condExpStep μ (t + 1) H) := rfl
/-- Predicate stating that a functional $H : (\mathbb{N} \to \Xi) \to \alpha$ depends only on
coordinates $\le t$, so that updating any coordinate $s > t$ leaves $H$ unchanged. -/
def DependsOnlyOnFirst {α : Type*} (t : ℕ) (H : (ℕ → Ξ) → α) : Prop := ∀ (ξ : ℕ → Ξ) (s : ℕ) (ω :
    Ξ), t < s → H (Function.update ξ s ω) = H ξ
/-- Defining condition for `DependsOnlyOnFirst`. -/
theorem dependsOnlyOnFirst_def {α : Type*} (t : ℕ) (H : (ℕ → Ξ) → α) : DependsOnlyOnFirst t H = (∀
    (ξ : ℕ → Ξ) (s : ℕ) (ω : Ξ), t < s → H (Function.update ξ s ω) = H ξ) := rfl
/-- Characterization of `DependsOnlyOnFirst`. -/
@[simp, grind =] theorem dependsOnlyOnFirst_iff {α : Type*} {t : ℕ} {H : (ℕ → Ξ) → α} :
    DependsOnlyOnFirst t H ↔ ∀ (ξ : ℕ → Ξ) (s : ℕ) (ω : Ξ), t < s → H (Function.update ξ s ω) = H ξ
    := Iff.rfl
/-- Monotonicity of `DependsOnlyOnFirst` in the prefix index $t_1 \le t_2$. -/
theorem DependsOnlyOnFirst.mono {α : Type*} {t₁ t₂ : ℕ} {H : (ℕ → Ξ) → α} (h : DependsOnlyOnFirst t₁
    H) (ht : t₁ ≤ t₂) : DependsOnlyOnFirst t₂ H := fun ξ s ω hs ↦ h ξ s ω (lt_of_le_of_lt ht hs)
/-- A constant functional depends only on the first $t$ coordinates for every $t$. -/
theorem dependsOnlyOnFirst_const {α : Type*} (t : ℕ) (c : α) : DependsOnlyOnFirst (Ξ := Ξ) t (fun _
    ↦ c) := fun _ _ _ _ ↦ rfl
/-- Post-composing a `DependsOnlyOnFirst t` functional with any map preserves `DependsOnlyOnFirst
t`. -/
theorem DependsOnlyOnFirst.comp {α β : Type*} {t : ℕ} {H : (ℕ → Ξ) → α} (h : DependsOnlyOnFirst t H)
    (φ : α → β) : DependsOnlyOnFirst t (fun ξ ↦ φ (H ξ)) := fun ξ s ω hs ↦ congrArg φ (h ξ s ω hs)
/-- If $H$ depends only on the first $t$ coordinates, then `condExpStep μ s H = H` for every step $s
> t$ on a probability space. -/
theorem condExpStep_eq_self_of_dependsOnlyOnFirst [MeasurableSpace Ξ] (μ : Measure Ξ)
    [IsProbabilityMeasure μ] {t s : ℕ} {H : (ℕ → Ξ) → ℝ} (hH : DependsOnlyOnFirst t H) (hts : t < s)
    : condExpStep μ s H = H := by
  ext ξ; rw [condExpStep_apply, show (fun ω : Ξ ↦ H (Function.update ξ s ω)) = fun _ ↦ H ξ from
    funext fun ω ↦ hH ξ s ω hts, integral_const]; simp [Measure.real]
/-- Applying `condExpStep μ (t + 1)` to a functional depending on the first $t + 1$ coordinates
produces a functional depending on the first $t$ coordinates. -/
theorem DependsOnlyOnFirst.condExpStep [MeasurableSpace Ξ] (μ : Measure Ξ) {t : ℕ} {H : (ℕ → Ξ) → ℝ}
    (hH : DependsOnlyOnFirst (t + 1) H) : DependsOnlyOnFirst t (condExpStep μ (t + 1) H) := by
  intro ξ s ω hts; rw [condExpStep_apply, condExpStep_apply]
  refine integral_congr_ae (Eventually.of_forall fun ω' ↦ ?_); dsimp only
  by_cases hst : s = t + 1
  · subst hst; rw [Function.update_idem]
  · rw [Function.update_comm hst]
    exact hH (Function.update ξ (t + 1) ω') s ω (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hts) (Ne.symm
      hst))
/-- If $H$ depends only on the first $t$ coordinates and $t \le T$, then `expectPrefix μ T H`
coincides with `expectPrefix μ t H`. -/
theorem expectPrefix_eq_of_dependsOnlyOnFirst [MeasurableSpace Ξ] (μ : Measure Ξ)
    [IsProbabilityMeasure μ] {t T : ℕ} {H : (ℕ → Ξ) → ℝ} (hH : DependsOnlyOnFirst t H) (htT : t ≤ T)
    : expectPrefix μ T H = expectPrefix μ t H := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le htT; clear htT
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, expectPrefix_succ, condExpStep_eq_self_of_dependsOnlyOnFirst μ hH (by omega),
      ih]
/-- On a probability space, `expectPrefix μ T` preserves constant functions. -/
@[simp] theorem expectPrefix_const [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ] (T :
    ℕ) (c : ℝ) (ξ : ℕ → Ξ) : expectPrefix μ T (fun _ ↦ c) ξ = c :=
  congrFun (expectPrefix_eq_of_dependsOnlyOnFirst μ (dependsOnlyOnFirst_const 0 c) (Nat.zero_le T))
    ξ
private def IsBoundedMeasurable [MeasurableSpace Ξ] (H : (ℕ → Ξ) → ℝ) : Prop := Measurable H ∧ ∃ M :
    ℝ, ∀ ξ : ℕ → Ξ, |H ξ| ≤ M
private theorem measurable_update_prod [MeasurableSpace Ξ] (t : ℕ) : Measurable (fun p : (ℕ → Ξ) × Ξ
    ↦ Function.update p.1 t p.2) := by
  rw [measurable_pi_iff]; intro k
  by_cases hkt : k = t
  · subst hkt; simpa [Function.update_self] using measurable_snd
  · rw [show (fun p : (ℕ → Ξ) × Ξ ↦ Function.update p.1 t p.2 k) = fun p ↦ p.1 k from funext fun p ↦
    Function.update_of_ne hkt p.2 p.1]
    exact (measurable_pi_apply k).comp measurable_fst
private theorem measurable_update_right [MeasurableSpace Ξ] (ξ : ℕ → Ξ) (t : ℕ) : Measurable (fun ω
    : Ξ ↦ Function.update ξ t ω) := (measurable_update_prod t).comp (measurable_const.prodMk
    measurable_id)
private theorem IsBoundedMeasurable.integrable_update [MeasurableSpace Ξ] (μ : Measure Ξ)
    [IsProbabilityMeasure μ] {H : (ℕ → Ξ) → ℝ} (hH : IsBoundedMeasurable H) (t : ℕ) (ξ : ℕ → Ξ) :
    Integrable (fun ω : Ξ ↦ H (Function.update ξ t ω)) μ := by
  rcases hH with ⟨hmeas, M, hM⟩
  exact Integrable.of_bound ((hmeas.comp (measurable_update_right ξ t)).aestronglyMeasurable) M
    (Eventually.of_forall fun _ ↦ by simpa only [Real.norm_eq_abs] using hM _)
private theorem IsBoundedMeasurable.condExpStep [MeasurableSpace Ξ] (μ : Measure Ξ)
    [IsProbabilityMeasure μ] {H : (ℕ → Ξ) → ℝ} (hH : IsBoundedMeasurable H) (t : ℕ) :
    IsBoundedMeasurable (condExpStep μ t H) := by
  rcases hH with ⟨hmeas, M, hM⟩
  have hsm := (hmeas.comp (measurable_update_prod t)).stronglyMeasurable
  refine ⟨hsm.integral_prod_right'.measurable, M, fun ξ ↦ ?_⟩
  rw [condExpStep_apply, ← Real.norm_eq_abs]
  have hle := norm_integral_le_integral_norm (fun ω : Ξ ↦ H (Function.update ξ t ω)) (μ := μ)
  have hconst : ∫ ω : Ξ, ‖H (Function.update ξ t ω)‖ ∂μ ≤ ∫ _ : Ξ, M ∂μ := integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const M) (Eventually.of_forall fun _ ↦
    by simpa only [Real.norm_eq_abs] using hM _)
  have hint_M : ∫ _ : Ξ, M ∂μ = M := by rw [integral_const]; simp [Measure.real]
  linarith
private theorem isBoundedMeasurable_const [MeasurableSpace Ξ] (c : ℝ) : IsBoundedMeasurable (Ξ := Ξ)
    (fun _ ↦ c) := ⟨measurable_const, |c|, fun _ ↦ le_rfl⟩
private theorem IsBoundedMeasurable.add [MeasurableSpace Ξ] {H₁ H₂ : (ℕ → Ξ) → ℝ} (h₁ :
    IsBoundedMeasurable H₁) (h₂ : IsBoundedMeasurable H₂) : IsBoundedMeasurable (fun ξ ↦ H₁ ξ + H₂
    ξ) := by
  rcases h₁ with ⟨hm₁, M₁, hM₁⟩; rcases h₂ with ⟨hm₂, M₂, hM₂⟩
  exact ⟨hm₁.add hm₂, M₁ + M₂, fun ξ ↦ (abs_add_le _ _).trans (add_le_add (hM₁ ξ) (hM₂ ξ))⟩
private theorem IsBoundedMeasurable.sub [MeasurableSpace Ξ] {H₁ H₂ : (ℕ → Ξ) → ℝ} (h₁ :
    IsBoundedMeasurable H₁) (h₂ : IsBoundedMeasurable H₂) : IsBoundedMeasurable (fun ξ ↦ H₁ ξ - H₂
    ξ) := by
  rcases h₁ with ⟨hm₁, M₁, hM₁⟩; rcases h₂ with ⟨hm₂, M₂, hM₂⟩
  exact ⟨hm₁.sub hm₂, M₁ + M₂, fun ξ ↦ (abs_sub _ _).trans (add_le_add (hM₁ ξ) (hM₂ ξ))⟩
private theorem IsBoundedMeasurable.const_mul [MeasurableSpace Ξ] {H : (ℕ → Ξ) → ℝ} (c : ℝ) (h :
    IsBoundedMeasurable H) : IsBoundedMeasurable (fun ξ ↦ c * H ξ) := by
  rcases h with ⟨hm, M, hM⟩
  refine ⟨measurable_const.mul hm, |c| * max M 0, fun ξ ↦ ?_⟩
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hM ξ).trans (le_max_left M 0)) (abs_nonneg c)
private theorem IsBoundedMeasurable.finset_sum [MeasurableSpace Ξ] {ι : Type*} (s : Finset ι) {H : ι
    → (ℕ → Ξ) → ℝ} (h : ∀ i ∈ s, IsBoundedMeasurable (H i)) : IsBoundedMeasurable (fun ξ ↦ ∑ i ∈ s,
    H i ξ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBoundedMeasurable_const 0
  | @insert a s has ih =>
    have hadd := (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem
      hi))
    simpa only [Finset.sum_insert has] using hadd
private theorem condExpStep_add [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ] (t : ℕ)
    {H₁ H₂ : (ℕ → Ξ) → ℝ} (h₁ : IsBoundedMeasurable H₁) (h₂ : IsBoundedMeasurable H₂) : condExpStep
    μ t (fun ξ ↦ H₁ ξ + H₂ ξ) = fun ξ ↦ condExpStep μ t H₁ ξ + condExpStep μ t H₂ ξ := funext fun ξ
    ↦ integral_add (h₁.integrable_update μ t ξ) (h₂.integrable_update μ t ξ)
private theorem condExpStep_sub [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ] (t : ℕ)
    {H₁ H₂ : (ℕ → Ξ) → ℝ} (h₁ : IsBoundedMeasurable H₁) (h₂ : IsBoundedMeasurable H₂) : condExpStep
    μ t (fun ξ ↦ H₁ ξ - H₂ ξ) = fun ξ ↦ condExpStep μ t H₁ ξ - condExpStep μ t H₂ ξ := funext fun ξ
    ↦ integral_sub (h₁.integrable_update μ t ξ) (h₂.integrable_update μ t ξ)
private theorem condExpStep_const_mul [MeasurableSpace Ξ] (μ : Measure Ξ) (t : ℕ) (c : ℝ) (H : (ℕ →
    Ξ) → ℝ) : condExpStep μ t (fun ξ ↦ c * H ξ) = fun ξ ↦ c * condExpStep μ t H ξ := funext fun _ ↦
    integral_const_mul c _
private theorem condExpStep_mono [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ] (t :
    ℕ) {H₁ H₂ : (ℕ → Ξ) → ℝ} (h₁ : IsBoundedMeasurable H₁) (h₂ : IsBoundedMeasurable H₂) (hle : ∀ ξ,
    H₁ ξ ≤ H₂ ξ) (ξ : ℕ → Ξ) : condExpStep μ t H₁ ξ ≤ condExpStep μ t H₂ ξ :=
  integral_mono (h₁.integrable_update μ t ξ) (h₂.integrable_update μ t ξ)
    (fun ω ↦ hle (Function.update ξ t ω))
private theorem condExpStep_finset_sum [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (t : ℕ) {ι : Type*} (s : Finset ι) {H : ι → (ℕ → Ξ) → ℝ} (h : ∀ i ∈ s, IsBoundedMeasurable (H
    i)) (ξ : ℕ → Ξ) : condExpStep μ t (fun ξ' ↦ ∑ i ∈ s, H i ξ') ξ = ∑ i ∈ s, condExpStep μ t (H i)
    ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [condExpStep_apply]
  | @insert a s has ih =>
    have ha := h a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, IsBoundedMeasurable (H i) := fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have hrew : (fun ξ' ↦ ∑ i ∈ insert a s, H i ξ') = fun ξ' ↦ H a ξ' + ∑ i ∈ s, H i ξ' := funext
      fun _ ↦ Finset.sum_insert has
    rw [hrew, congrFun (condExpStep_add μ t ha (IsBoundedMeasurable.finset_sum s hs)) ξ, ih hs,
      Finset.sum_insert has]
private theorem expectPrefix_add [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ] (T :
    ℕ) {H₁ H₂ : (ℕ → Ξ) → ℝ} (h₁ : IsBoundedMeasurable H₁) (h₂ : IsBoundedMeasurable H₂) :
    expectPrefix μ T (fun ξ ↦ H₁ ξ + H₂ ξ) = fun ξ ↦ expectPrefix μ T H₁ ξ + expectPrefix μ T H₂ ξ
    := by
  induction T generalizing H₁ H₂ with
  | zero => rfl
  | succ T ih =>
    rw [expectPrefix_succ, condExpStep_add μ (T + 1) h₁ h₂, ih (h₁.condExpStep μ (T + 1))
      (h₂.condExpStep μ (T + 1)), expectPrefix_succ, expectPrefix_succ]
private theorem expectPrefix_sub [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ] (T :
    ℕ) {H₁ H₂ : (ℕ → Ξ) → ℝ} (h₁ : IsBoundedMeasurable H₁) (h₂ : IsBoundedMeasurable H₂) :
    expectPrefix μ T (fun ξ ↦ H₁ ξ - H₂ ξ) = fun ξ ↦ expectPrefix μ T H₁ ξ - expectPrefix μ T H₂ ξ
    := by
  induction T generalizing H₁ H₂ with
  | zero => rfl
  | succ T ih =>
    rw [expectPrefix_succ, condExpStep_sub μ (T + 1) h₁ h₂, ih (h₁.condExpStep μ (T + 1))
      (h₂.condExpStep μ (T + 1)), expectPrefix_succ, expectPrefix_succ]
private theorem expectPrefix_const_mul [MeasurableSpace Ξ] (μ : Measure Ξ) (T : ℕ) (c : ℝ) (H : (ℕ →
    Ξ) → ℝ) : expectPrefix μ T (fun ξ ↦ c * H ξ) = fun ξ ↦ c * expectPrefix μ T H ξ := by
  induction T generalizing H with
  | zero => rfl
  | succ T ih => rw [expectPrefix_succ, condExpStep_const_mul, ih, expectPrefix_succ]
private theorem expectPrefix_mono [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ] (T :
    ℕ) {H₁ H₂ : (ℕ → Ξ) → ℝ} (h₁ : IsBoundedMeasurable H₁) (h₂ : IsBoundedMeasurable H₂) (hle : ∀ ξ,
    H₁ ξ ≤ H₂ ξ) (ξ : ℕ → Ξ) : expectPrefix μ T H₁ ξ ≤ expectPrefix μ T H₂ ξ := by
  induction T generalizing H₁ H₂ with
  | zero => exact hle ξ
  | succ T ih =>
    rw [expectPrefix_succ, expectPrefix_succ]
    exact ih (h₁.condExpStep μ (T + 1)) (h₂.condExpStep μ (T + 1)) (condExpStep_mono μ (T + 1) h₁ h₂
      hle)
private theorem expectPrefix_finset_sum [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (T : ℕ) {ι : Type*} (s : Finset ι) {H : ι → (ℕ → Ξ) → ℝ} (h : ∀ i ∈ s, IsBoundedMeasurable (H
    i)) (ξ : ℕ → Ξ) : expectPrefix μ T (fun ξ' ↦ ∑ i ∈ s, H i ξ') ξ = ∑ i ∈ s, expectPrefix μ T (H
    i) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expectPrefix_const]
  | @insert a s has ih =>
    have ha := h a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, IsBoundedMeasurable (H i) := fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have hrew : (fun ξ' ↦ ∑ i ∈ insert a s, H i ξ') = fun ξ' ↦ H a ξ' + ∑ i ∈ s, H i ξ' := funext
      fun _ ↦ Finset.sum_insert has
    rw [hrew, congrFun (expectPrefix_add μ T ha (IsBoundedMeasurable.finset_sum s hs)) ξ, ih hs,
      Finset.sum_insert has]
/-! ### Part 2: Interpolated Adam–AVGrad Trajectory Without Momentum ($\beta_1 = 0$) -/
/-- Combined state $(x_t, v_t, v_t^{(\mathrm{sum})})$ of the unnormalized interpolated Adam–AVGrad
trajectory without momentum ($\beta_1 = 0$). -/
noncomputable def interpState {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf : Ξ →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℕ → (ℕ → Ξ) → EuclideanSpace ℝ (Fin d) ×
    (Fin d → ℝ) × (Fin d → ℝ)
  | 0, _ => (x₀, 0, 0)
  | t + 1, ξ =>
    let st := interpState x₀ α ε β₂ ρ gradf t ξ; let gt := gradf (ξ (t + 1)) st.1
    let vNext : Fin d → ℝ := fun i ↦ β₂ * st.2.1 i + (gt i) ^ 2
    let vSumNext : Fin d → ℝ := fun i ↦ st.2.2 i + vNext i
    let psiBarNext : Fin d → ℝ := fun i ↦ ρ * vNext i + (1 - ρ) * vSumNext i
    let uNext : EuclideanSpace ℝ (Fin d) := toLp 2 (fun i ↦ gt i / Real.sqrt (ε + psiBarNext i))
    (st.1 - α • uNext, vNext, vSumNext)
/-- Parameter iterate $x_t(\xi) \in \mathbb{R}^d$ of the unnormalized interpolated Adam–AVGrad
optimizer without momentum ($\beta_1 = 0$), initialized at $x_0(\xi) = x_0$. -/
noncomputable def interpX {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf : Ξ →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ξ : ℕ → Ξ) : EuclideanSpace ℝ (Fin
    d) := (interpState x₀ α ε β₂ ρ gradf t ξ).1
/-- At step $0$, `interpX` equals the initial parameter vector $x_0$. -/
@[simp, grind =] theorem interpX_zero {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf
    : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ξ) : interpX x₀ α ε β₂ ρ
    gradf 0 ξ = x₀ := rfl
/-- Coordinate $i$ of the stochastic gradient $g_{t,i}(\xi) = \nabla_i f_t(x_{t-1}(\xi))$ evaluated
along the interpolated trajectory (with $g_{0,i}(\xi) = 0$). -/
noncomputable def interpGrad {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf : Ξ →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) : ℝ := if t
    = 0 then 0 else gradf (ξ t) (interpX x₀ α ε β₂ ρ gradf (t - 1) ξ) i
/-- Defining formula for `interpGrad`. -/
theorem interpGrad_def {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf : Ξ →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) :
    interpGrad x₀ α ε β₂ ρ gradf t ξ i = if t = 0 then 0 else gradf (ξ t) (interpX x₀ α ε β₂ ρ gradf
    (t - 1) ξ) i := rfl
/-- At $t = 0$, `interpGrad` is zero. -/
@[simp, grind =] theorem interpGrad_zero {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ξ) (i : Fin d) :
    interpGrad x₀ α ε β₂ ρ gradf 0 ξ i = 0 := rfl
/-- At step $t + 1$, `interpGrad` evaluates the stochastic gradient oracle at $\xi(t + 1)$ and
$x_t(\xi)$. -/
@[simp, grind =] theorem interpGrad_succ {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ξ : ℕ → Ξ) (i : Fin
    d) : interpGrad x₀ α ε β₂ ρ gradf (t + 1) ξ i = gradf (ξ (t + 1)) (interpX x₀ α ε β₂ ρ gradf t
    ξ) i := rfl
/-- Unnormalized second-moment exponential moving average $v_{t,i}(\xi) = \sum_{j=1}^t \beta_2^{t-j}
g_{j,i}(\xi)^2$ along the interpolated trajectory. -/
noncomputable def interpV {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf : Ξ →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) : ℝ :=
    emaSum β₂ (fun j ↦ (interpGrad x₀ α ε β₂ ρ gradf j ξ i) ^ 2) t
/-- Defining formula for `interpV`. -/
theorem interpV_def {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf : Ξ →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) : interpV
    x₀ α ε β₂ ρ gradf t ξ i = emaSum β₂ (fun j ↦ (interpGrad x₀ α ε β₂ ρ gradf j ξ i) ^ 2) t := rfl
/-- At step $0$, `interpV` is zero. -/
@[simp, grind =] theorem interpV_zero {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf
    : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ξ) (i : Fin d) : interpV x₀
    α ε β₂ ρ gradf 0 ξ i = 0 := by simp [interpV]
/-- One-step recurrence $v_{t+1,i}(\xi) = \beta_2 v_{t,i}(\xi) + g_{t+1,i}(\xi)^2$. -/
@[simp, grind =] theorem interpV_succ {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf
    : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) :
    interpV x₀ α ε β₂ ρ gradf (t + 1) ξ i = β₂ * interpV x₀ α ε β₂ ρ gradf t ξ i + (interpGrad x₀ α
    ε β₂ ρ gradf (t + 1) ξ i) ^ 2 := by simp [interpV, emaSum_succ]
/-- Cumulative second-moment sum $v_{t,i}^{(\mathrm{sum})}(\xi) = \sum_{\tau=1}^t v_{\tau,i}(\xi)$
along the interpolated trajectory. -/
noncomputable def interpVSum {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf : Ξ →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) : ℝ :=
    cumEmaSum β₂ (fun j ↦ (interpGrad x₀ α ε β₂ ρ gradf j ξ i) ^ 2) t
/-- Defining formula for `interpVSum`. -/
theorem interpVSum_def {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf : Ξ →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) :
    interpVSum x₀ α ε β₂ ρ gradf t ξ i = cumEmaSum β₂ (fun j ↦ (interpGrad x₀ α ε β₂ ρ gradf j ξ i)
    ^ 2) t := rfl
/-- At step $0$, `interpVSum` is zero. -/
@[simp, grind =] theorem interpVSum_zero {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ξ) (i : Fin d) :
    interpVSum x₀ α ε β₂ ρ gradf 0 ξ i = 0 := by simp [interpVSum]
/-- One-step recurrence $v_{t+1,i}^{(\mathrm{sum})}(\xi) = v_{t,i}^{(\mathrm{sum})}(\xi) +
v_{t+1,i}(\xi)$. -/
@[simp, grind =] theorem interpVSum_succ {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ξ : ℕ → Ξ) (i : Fin
    d) : interpVSum x₀ α ε β₂ ρ gradf (t + 1) ξ i = interpVSum x₀ α ε β₂ ρ gradf t ξ i + interpV x₀
    α ε β₂ ρ gradf (t + 1) ξ i := by simp [interpVSum, interpV, cumEmaSum_succ]
/-- Interpolated second-order normalization sequence $\bar{\psi}_{t,i}(\xi) = \rho v_{t,i}(\xi) + (1
- \rho) v_{t,i}^{(\mathrm{sum})}(\xi)$. -/
noncomputable def interpPsiBar {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf : Ξ →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) : ℝ :=
    interpNormSeq ρ β₂ (fun j ↦ (interpGrad x₀ α ε β₂ ρ gradf j ξ i) ^ 2) t
/-- Defining formula for `interpPsiBar`. -/
theorem interpPsiBar_def {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf : Ξ →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) :
    interpPsiBar x₀ α ε β₂ ρ gradf t ξ i = interpNormSeq ρ β₂ (fun j ↦ (interpGrad x₀ α ε β₂ ρ gradf
    j ξ i) ^ 2) t := rfl
/-- Decomposition $\bar{\psi}_{t,i}(\xi) = \rho v_{t,i}(\xi) + (1 - \rho)
v_{t,i}^{(\mathrm{sum})}(\xi)$. -/
theorem interpPsiBar_eq {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf : Ξ →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) :
    interpPsiBar x₀ α ε β₂ ρ gradf t ξ i = ρ * interpV x₀ α ε β₂ ρ gradf t ξ i + (1 - ρ) *
    interpVSum x₀ α ε β₂ ρ gradf t ξ i := rfl
/-- Conditionally expected normalization term $\tilde{\psi}_{t,i}(\xi) = (1 - \rho)
v_{t-1,i}^{(\mathrm{sum})}(\xi) + \beta_2 v_{t-1,i}(\xi) + \mathbb{E}_{t-1}[\nabla_i
f_t(x_{t-1}(\xi))^2]$. -/
noncomputable def interpPsiTilde {d : ℕ} [MeasurableSpace Ξ] (μ : Measure Ξ) (x₀ : EuclideanSpace ℝ
    (Fin d)) (α ε β₂ ρ : ℝ) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t :
    ℕ) (ξ : ℕ → Ξ) (i : Fin d) : ℝ :=
  (1 - ρ) * interpVSum x₀ α ε β₂ ρ gradf (t - 1) ξ i +
    β₂ * interpV x₀ α ε β₂ ρ gradf (t - 1) ξ i +
    ∫ ω : Ξ, (gradf ω (interpX x₀ α ε β₂ ρ gradf (t - 1) ξ) i) ^ 2 ∂μ
/-- Defining formula for `interpPsiTilde`. -/
theorem interpPsiTilde_def {d : ℕ} [MeasurableSpace Ξ] (μ : Measure Ξ) (x₀ : EuclideanSpace ℝ (Fin
    d)) (α ε β₂ ρ : ℝ) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ξ
    : ℕ → Ξ) (i : Fin d) : interpPsiTilde μ x₀ α ε β₂ ρ gradf t ξ i = (1 - ρ) * interpVSum x₀ α ε β₂
    ρ gradf (t - 1) ξ i + β₂ * interpV x₀ α ε β₂ ρ gradf (t - 1) ξ i + ∫ ω : Ξ, (gradf ω (interpX x₀
    α ε β₂ ρ gradf (t - 1) ξ) i) ^ 2 ∂μ := rfl
/-- At step $t + 1$, `interpPsiTilde` replaces $g_{t+1,i}(\xi)^2$ by its conditional expectation
over $\omega \sim \mu$. -/
@[simp, grind =] theorem interpPsiTilde_succ {d : ℕ} [MeasurableSpace Ξ] (μ : Measure Ξ) (x₀ :
    EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace
    ℝ (Fin d)) (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) : interpPsiTilde μ x₀ α ε β₂ ρ gradf (t + 1) ξ i = (1
    - ρ) * interpVSum x₀ α ε β₂ ρ gradf t ξ i + β₂ * interpV x₀ α ε β₂ ρ gradf t ξ i + ∫ ω : Ξ,
    (gradf ω (interpX x₀ α ε β₂ ρ gradf t ξ) i) ^ 2 ∂μ := rfl
/-- Normalized update direction vector $u_t(\xi) \in \mathbb{R}^d$ with coordinates $u_{t,i}(\xi) =
\frac{g_{t,i}(\xi)}{\sqrt{\epsilon + \bar{\psi}_{t,i}(\xi)}}$. -/
noncomputable def interpU {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf : Ξ →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ξ : ℕ → Ξ) : EuclideanSpace ℝ (Fin
    d) :=
  toLp 2 (fun i ↦ interpGrad x₀ α ε β₂ ρ gradf t ξ i /
    Real.sqrt (ε + interpPsiBar x₀ α ε β₂ ρ gradf t ξ i))
/-- Defining formula for `interpU`. -/
theorem interpU_def {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf : Ξ →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ξ : ℕ → Ξ) : interpU x₀ α ε β₂ ρ
    gradf t ξ = toLp 2 (fun i ↦ interpGrad x₀ α ε β₂ ρ gradf t ξ i / Real.sqrt (ε + interpPsiBar x₀
    α ε β₂ ρ gradf t ξ i)) := rfl
/-- Coordinate evaluation of `interpU`. -/
@[simp, grind =] theorem interpU_apply {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf
    : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) :
    interpU x₀ α ε β₂ ρ gradf t ξ i = interpGrad x₀ α ε β₂ ρ gradf t ξ i / Real.sqrt (ε +
    interpPsiBar x₀ α ε β₂ ρ gradf t ξ i) := rfl
private theorem interpState_snd {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf : Ξ →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ξ : ℕ → Ξ) : (interpState x₀ α ε
    β₂ ρ gradf t ξ).2.1 = interpV x₀ α ε β₂ ρ gradf t ξ ∧ (interpState x₀ α ε β₂ ρ gradf t ξ).2.2 =
    interpVSum x₀ α ε β₂ ρ gradf t ξ := by
  induction t with
  | zero => constructor <;> (ext i; simp [interpState])
  | succ t ih =>
    rcases ih with ⟨ihV, ihVSum⟩
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · dsimp [interpState]; rw [ihV, interpV_succ, interpGrad_succ, interpX]
    · dsimp [interpState]; rw [ihVSum, ihV, interpVSum_succ, interpV_succ, interpGrad_succ, interpX]
/-- One-step parameter update $x_{t+1}(\xi) = x_t(\xi) - \alpha u_{t+1}(\xi)$ for the interpolated
Adam–AVGrad trajectory without momentum. -/
@[simp, grind =] theorem interpX_succ {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf
    : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ξ : ℕ → Ξ) : interpX x₀ α ε
    β₂ ρ gradf (t + 1) ξ = interpX x₀ α ε β₂ ρ gradf t ξ - α • interpU x₀ α ε β₂ ρ gradf (t + 1) ξ
    := by
  rcases interpState_snd x₀ α ε β₂ ρ gradf t ξ with ⟨hV, hVSum⟩
  dsimp [interpX, interpState, interpU]; congr 2; ext i; rw [hV, hVSum]
  simp only [interpGrad_succ, interpX, interpPsiBar_eq, interpV_succ, interpVSum_succ]
/-- Exact expansion of $\bar{\psi}_{t+1,i}(\xi)$ isolating the newest squared gradient
$g_{t+1,i}(\xi)^2$: $\bar{\psi}_{t+1,i}(\xi) = (1 - \rho) v_{t,i}^{(\mathrm{sum})}(\xi) + \beta_2
v_{t,i}(\xi) + g_{t+1,i}(\xi)^2$. -/
theorem interpPsiBar_succ_eq {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf : Ξ →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) :
    interpPsiBar x₀ α ε β₂ ρ gradf (t + 1) ξ i = (1 - ρ) * interpVSum x₀ α ε β₂ ρ gradf t ξ i + β₂ *
    interpV x₀ α ε β₂ ρ gradf t ξ i + (interpGrad x₀ α ε β₂ ρ gradf (t + 1) ξ i) ^ 2 := by
  have h := interpNormSeq_succ_sub ρ β₂ (fun j ↦ (interpGrad x₀ α ε β₂ ρ gradf j ξ i) ^ 2) t
  dsimp only [interpPsiBar, interpV, interpVSum]; linarith
/-- Exact difference identity between $\tilde{\psi}_{t+1,i}(\xi)$ and $\bar{\psi}_{t+1,i}(\xi)$:
$\tilde{\psi}_{t+1,i}(\xi) - \bar{\psi}_{t+1,i}(\xi) = \mathbb{E}_t[\nabla_i f_{t+1}(x_t(\xi))^2] -
g_{t+1,i}(\xi)^2$. -/
theorem interpPsiTilde_succ_sub_interpPsiBar_succ {d : ℕ} [MeasurableSpace Ξ] (μ : Measure Ξ) (x₀ :
    EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace
    ℝ (Fin d)) (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) : interpPsiTilde μ x₀ α ε β₂ ρ gradf (t + 1) ξ i -
    interpPsiBar x₀ α ε β₂ ρ gradf (t + 1) ξ i = (∫ ω : Ξ, (gradf ω (interpX x₀ α ε β₂ ρ gradf t ξ)
    i) ^ 2 ∂μ) - (interpGrad x₀ α ε β₂ ρ gradf (t + 1) ξ i) ^ 2 := by
  rw [interpPsiTilde_succ, interpPsiBar_succ_eq]; ring
/-- Nonnegativity of `interpV` when $\beta_2 \ge 0$. -/
theorem interpV_nonneg {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε : ℝ) {β₂ : ℝ} (hβ : 0 ≤ β₂) (ρ :
    ℝ) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ξ : ℕ → Ξ) (i :
    Fin d) : 0 ≤ interpV x₀ α ε β₂ ρ gradf t ξ i := emaSum_nonneg hβ (fun _ ↦ sq_nonneg _) t
/-- Nonnegativity of `interpVSum` when $\beta_2 \ge 0$. -/
theorem interpVSum_nonneg {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε : ℝ) {β₂ : ℝ} (hβ : 0 ≤ β₂)
    (ρ : ℝ) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ξ : ℕ → Ξ) (i
    : Fin d) : 0 ≤ interpVSum x₀ α ε β₂ ρ gradf t ξ i := cumEmaSum_nonneg hβ (fun _ ↦ sq_nonneg _) t
/-- Nonnegativity of `interpPsiBar` when $0 \le \rho \le 1$ and $\beta_2 \ge 0$. -/
theorem interpPsiBar_nonneg {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε : ℝ) {β₂ ρ : ℝ} (hρ₀ : 0 ≤
    ρ) (hρ₁ : ρ ≤ 1) (hβ : 0 ≤ β₂) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) : 0 ≤ interpPsiBar x₀ α ε β₂ ρ gradf t ξ i :=
    interpNormSeq_nonneg hρ₀ hρ₁ hβ (fun _ ↦ sq_nonneg _) t
private theorem dependsOnlyOnFirst_interpState {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ :
    ℝ) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    DependsOnlyOnFirst t (interpState x₀ α ε β₂ ρ gradf t) := by
  induction t with
  | zero => intro _ _ _ _; rfl
  | succ t ih =>
    intro ξ s ω hs; dsimp [interpState]
    rw [ih ξ s ω (Nat.lt_of_succ_lt hs), Function.update_of_ne (ne_of_lt hs)]
/-- The parameter iterate $x_t(\xi)$ depends only on the first $t$ minibatch draws $\xi(1), \dots,
\xi(t)$. -/
theorem dependsOnlyOnFirst_interpX {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf : Ξ
    → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) : DependsOnlyOnFirst t (interpX
    x₀ α ε β₂ ρ gradf t) := (dependsOnlyOnFirst_interpState x₀ α ε β₂ ρ gradf t).comp Prod.fst
/-- The stochastic gradient $g_{t,i}(\xi)$ depends only on the first $t$ minibatch draws. -/
theorem dependsOnlyOnFirst_interpGrad {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf
    : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    DependsOnlyOnFirst t (fun ξ ↦ interpGrad x₀ α ε β₂ ρ gradf t ξ i) := by
  cases t with
  | zero => intro _ _ _ _; rfl
  | succ t =>
    intro ξ s ω hs; simp only [interpGrad_succ]
    rw [Function.update_of_ne (ne_of_lt hs), dependsOnlyOnFirst_interpX x₀ α ε β₂ ρ gradf t ξ s ω
      (Nat.lt_of_succ_lt hs)]
/-- The second-moment accumulator $v_{t,i}(\xi)$ depends only on the first $t$ minibatch draws. -/
theorem dependsOnlyOnFirst_interpV {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf : Ξ
    → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) : DependsOnlyOnFirst
    t (fun ξ ↦ interpV x₀ α ε β₂ ρ gradf t ξ i) := by
  intro ξ s ω hs
  have h := (dependsOnlyOnFirst_interpState x₀ α ε β₂ ρ gradf t).comp (fun st ↦ st.2.1 i) ξ s ω hs
  simpa only [(interpState_snd x₀ α ε β₂ ρ gradf _ _).1] using h
/-- The cumulative second-moment sum $v_{t,i}^{(\mathrm{sum})}(\xi)$ depends only on the first $t$
minibatch draws. -/
theorem dependsOnlyOnFirst_interpVSum {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf
    : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    DependsOnlyOnFirst t (fun ξ ↦ interpVSum x₀ α ε β₂ ρ gradf t ξ i) := by
  intro ξ s ω hs
  have h := (dependsOnlyOnFirst_interpState x₀ α ε β₂ ρ gradf t).comp (fun st ↦ st.2.2 i) ξ s ω hs
  simpa only [(interpState_snd x₀ α ε β₂ ρ gradf _ _).2] using h
/-- The interpolated normalization term $\bar{\psi}_{t,i}(\xi)$ depends only on the first $t$
minibatch draws. -/
theorem dependsOnlyOnFirst_interpPsiBar {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    DependsOnlyOnFirst t (fun ξ ↦ interpPsiBar x₀ α ε β₂ ρ gradf t ξ i) := by
  intro ξ s ω hs; have hV := dependsOnlyOnFirst_interpV x₀ α ε β₂ ρ gradf t i ξ s ω hs
  have hVSum := dependsOnlyOnFirst_interpVSum x₀ α ε β₂ ρ gradf t i ξ s ω hs
  dsimp only at hV hVSum; simp only [interpPsiBar_eq, hV, hVSum]
/-- The update vector $u_t(\xi)$ depends only on the first $t$ minibatch draws. -/
theorem dependsOnlyOnFirst_interpU {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) (gradf : Ξ
    → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) : DependsOnlyOnFirst t (interpU
    x₀ α ε β₂ ρ gradf t) := by
  intro ξ s ω hs; ext i; have hG := dependsOnlyOnFirst_interpGrad x₀ α ε β₂ ρ gradf t i ξ s ω hs
  have hP := dependsOnlyOnFirst_interpPsiBar x₀ α ε β₂ ρ gradf t i ξ s ω hs
  dsimp only at hG hP; simp only [interpU_apply, hG, hP]
/-! ### Part 3: Lemma 1 (Updates Approximately Follow a Descent Direction) -/
private theorem approx_descent_pointwise {G S ε R Eg2 lam gω : ℝ} (hS : 0 ≤ S) (hε : 0 < ε) (hR : 0
    < R) (hEg₀ : 0 ≤ Eg2) (hEg_le : Eg2 ≤ R ^ 2) (hlam : 0 < lam) : G * (gω / Real.sqrt (ε + (S +
    Eg2))) - G ^ 2 / (4 * Real.sqrt (ε + (S + Eg2))) - (lam * G ^ 2 / (2 * (ε + (S + Eg2)))) * gω ^
    2 - (R + 1 / (2 * lam)) * (gω ^ 2 / (ε + S + gω ^ 2)) ≤ G * (gω / Real.sqrt (ε + S + gω ^ 2)) :=
    by
  set a := Real.sqrt (ε + S + gω ^ 2); set b := Real.sqrt (ε + (S + Eg2))
  have ha2 : a ^ 2 = ε + S + gω ^ 2 := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = ε + (S + Eg2) := Real.sq_sqrt (by positivity)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hdiff_id : G * (gω / b) - G * (gω / a) = G * gω * (gω ^ 2 - Eg2) / (a * b * (a + b)) := by
    have h1 : (G * (gω / b) - G * (gω / a)) * (a * b * (a + b)) = G * gω * (a ^ 2 - b ^ 2) := by
      field_simp; ring
    rw [ha2, hb2, show ε + S + gω ^ 2 - (ε + (S + Eg2)) = gω ^ 2 - Eg2 by ring] at h1
    exact (eq_div_iff (by positivity)).mpr h1
  have hab_le_abs : G * (gω / b) - G * (gω / a) ≤ |G| * |gω| * Eg2 / (a * b ^ 2) + |G| * |gω| * gω ^
      2 / (a ^ 2 * b) := by
    have hle1 : G * (gω / b) - G * (gω / a) ≤ |G * (gω / b) - G * (gω / a)| := le_abs_self _
    rw [hdiff_id, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < a * b * (a + b))]
      at hle1
    have htri : |gω ^ 2 - Eg2| ≤ Eg2 + gω ^ 2 := by
      have h3 := abs_sub (gω ^ 2) Eg2
      rwa [abs_of_nonneg (sq_nonneg gω), abs_of_nonneg hEg₀, add_comm] at h3
    have hle2 : |G| * |gω| * |gω ^ 2 - Eg2| / (a * b * (a + b)) ≤ |G| * |gω| * Eg2 / (a * b * (a +
        b)) + |G| * |gω| * gω ^ 2 / (a * b * (a + b)) := by
      rw [← add_div, ← mul_add]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htri (by positivity)) (by
        positivity)
    have hden1 : |G| * |gω| * Eg2 / (a * b * (a + b)) ≤ |G| * |gω| * Eg2 / (a * b ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have hden2 : |G| * |gω| * gω ^ 2 / (a * b * (a + b)) ≤ |G| * |gω| * gω ^ 2 / (a ^ 2 * b) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    linarith
  have hA1 : |G| * |gω| * Eg2 / (a * b ^ 2) ≤ G ^ 2 / (4 * b) + R * (gω ^ 2 / a ^ 2) := by
    have hyoung1 := mul_le_half_mul_sq_add_div (half_pos hb_pos) (|G| / b) (|gω| * Eg2 / (a * b))
    have hlhs1 : (|G| / b) * (|gω| * Eg2 / (a * b)) = |G| * |gω| * Eg2 / (a * b ^ 2) := by ring
    have hrhs1_1 : (b / 2) * (|G| / b) ^ 2 / 2 = G ^ 2 / (4 * b) := by
      rw [div_pow, sq_abs]; field_simp; ring
    have hrhs1_2 : (|gω| * Eg2 / (a * b)) ^ 2 / (2 * (b / 2)) = (Eg2 ^ 2 / b ^ 3) * (gω ^ 2 / a ^ 2)
      := by rw [div_pow, mul_pow, sq_abs]; field_simp
    rw [hlhs1, hrhs1_1, hrhs1_2] at hyoung1
    have hEg_b2 : Eg2 ≤ b ^ 2 := by linarith
    have hsqrt_R : Real.sqrt Eg2 ≤ R := by
      rw [← Real.sqrt_sq (le_of_lt hR)]; exact Real.sqrt_le_sqrt hEg_le
    have hEg_Rb : Eg2 ≤ R * b := by
      rw [← Real.mul_self_sqrt hEg₀]
      exact mul_le_mul hsqrt_R (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) (le_of_lt hR)
    have hEg2_le : Eg2 ^ 2 ≤ R * b ^ 3 := by
      rw [sq, show R * b ^ 3 = (R * b) * b ^ 2 by ring]
      exact mul_le_mul hEg_Rb hEg_b2 hEg₀ (by positivity)
    have hterm2 : (Eg2 ^ 2 / b ^ 3) * (gω ^ 2 / a ^ 2) ≤ R * (gω ^ 2 / a ^ 2) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hEg2_le) (by positivity)
    linarith
  have hA2 : |G| * |gω| * gω ^ 2 / (a ^ 2 * b) ≤ (lam * G ^ 2 / (2 * b ^ 2)) * gω ^ 2 + (1 / (2 *
      lam)) * (gω ^ 2 / a ^ 2) := by
    have hyoung2 := mul_le_half_mul_sq_add_div hlam (|G| * |gω| / b) (gω ^ 2 / a ^ 2)
    have hlhs2 : (|G| * |gω| / b) * (gω ^ 2 / a ^ 2) = |G| * |gω| * gω ^ 2 / (a ^ 2 * b) := by ring
    have hrhs2_1 : lam * (|G| * |gω| / b) ^ 2 / 2 = (lam * G ^ 2 / (2 * b ^ 2)) * gω ^ 2 := by
      rw [div_pow, mul_pow, sq_abs, sq_abs]; ring
    have hsq_frac : (gω ^ 2 / a ^ 2) ^ 2 ≤ gω ^ 2 / a ^ 2 := by
      rw [sq]
      exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
    have hrhs2_2 : (gω ^ 2 / a ^ 2) ^ 2 / (2 * lam) ≤ (1 / (2 * lam)) * (gω ^ 2 / a ^ 2) := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hsq_frac (by positivity)
    rw [hlhs2, hrhs2_1] at hyoung2; linarith
  rw [← ha2, ← hb2]; linarith
/-- Single-draw integral inequality underlying the approximate descent direction lemma: for any
measurable random gradient coordinate $g : \Xi \to \mathbb{R}$ on a probability space $(\Xi, \mu)$
with mean $\int \omega, g(\omega)\,\mathrm{d}\mu = G$ and uniform bound $|g(\omega)| \le R$, and any
$S \ge 0$, $\epsilon > 0$, $R > 0$, $$\int \omega, G \frac{g(\omega)}{\sqrt{\epsilon + S +
g(\omega)^2}}\,\mathrm{d}\mu \ge \frac{G^2}{2 \sqrt{\epsilon + S + \int \omega,
g(\omega)^2\,\mathrm{d}\mu}} - 2 R \int \omega, \frac{g(\omega)^2}{\epsilon + S +
g(\omega)^2}\,\mathrm{d}\mu.$$ -/
theorem approx_descent_single_draw [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ] {G S
    ε R : ℝ} (hS : 0 ≤ S) (hε : 0 < ε) (hR : 0 < R) {g : Ξ → ℝ} (hg_meas : Measurable g) (hg_mean :
    ∫ ω : Ξ, g ω ∂μ = G) (hg_bound : ∀ ω : Ξ, |g ω| ≤ R) : G ^ 2 / (2 * Real.sqrt (ε + (S + ∫ ω : Ξ,
    (g ω) ^ 2 ∂μ))) - 2 * R * (∫ ω : Ξ, (g ω) ^ 2 / (ε + S + (g ω) ^ 2) ∂μ) ≤ ∫ ω : Ξ, G * (g ω /
    Real.sqrt (ε + S + (g ω) ^ 2)) ∂μ := by
  set Eg2 : ℝ := ∫ ω : Ξ, (g ω) ^ 2 ∂μ; set b : ℝ := Real.sqrt (ε + (S + Eg2))
  have hEg₀ : 0 ≤ Eg2 := integral_nonneg fun ω ↦ sq_nonneg (g ω)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hg_int : Integrable g μ := Integrable.of_bound hg_meas.aestronglyMeasurable R
    (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hg_bound ω)
  have hg2_bound : ∀ ω : Ξ, (g ω) ^ 2 ≤ R ^ 2 := fun ω ↦ by
    rw [← sq_abs (g ω), sq, sq]; exact mul_self_le_mul_self (abs_nonneg (g ω)) (hg_bound ω)
  have hg2_int : Integrable (fun ω : Ξ ↦ (g ω) ^ 2) μ := Integrable.of_bound (hg_meas.pow_const
      2).aestronglyMeasurable (R ^ 2) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg (g ω))]; exact hg2_bound ω)
  have hEg_le : Eg2 ≤ R ^ 2 := by
    refine (integral_mono hg2_int (integrable_const (R ^ 2)) hg2_bound).trans_eq ?_
    rw [integral_const]; simp [Measure.real]
  have hquot_int : Integrable (fun ω : Ξ ↦ (g ω) ^ 2 / (ε + S + (g ω) ^ 2)) μ := by
    have hm : Measurable (fun ω : Ξ ↦ (g ω) ^ 2 / (ε + S + (g ω) ^ 2)) := (hg_meas.pow_const 2).div
      (measurable_const.add (hg_meas.pow_const 2))
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]; exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hrhs_int : Integrable (fun ω : Ξ ↦ G * (g ω / Real.sqrt (ε + S + (g ω) ^ 2))) μ := by
    have hmeas : Measurable (fun ω : Ξ ↦ G * (g ω / Real.sqrt (ε + S + (g ω) ^ 2))) :=
      measurable_const.mul (hg_meas.div ((measurable_const.add (hg_meas.pow_const 2)).sqrt))
    refine Integrable.of_bound hmeas.aestronglyMeasurable (|G| * (R / Real.sqrt ε))
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg G)
    exact (div_le_div_of_nonneg_right (hg_bound ω) (Real.sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left (le_of_lt hR) (Real.sqrt_pos.mpr hε) (Real.sqrt_le_sqrt (by
      linarith [sq_nonneg (g ω)])))
  have hmain_lam : ∀ {lam : ℝ}, 0 < lam → G ^ 2 / b - G ^ 2 / (4 * b) - (lam * G ^ 2 / (2 * (ε + (S
      + Eg2)))) * Eg2 - (R + 1 / (2 * lam)) * (∫ ω : Ξ, (g ω) ^ 2 / (ε + S + (g ω) ^ 2) ∂μ) ≤ ∫ ω :
      Ξ, G * (g ω / Real.sqrt (ε + S + (g ω) ^ 2)) ∂μ := by
    intro lam hlam; have h1 : Integrable (fun ω : Ξ ↦ (G / b) * g ω) μ := hg_int.const_mul (G / b)
    have h2 : Integrable (fun _ : Ξ ↦ G ^ 2 / (4 * b)) μ := integrable_const _
    have h3 : Integrable (fun ω : Ξ ↦ (lam * G ^ 2 / (2 * (ε + (S + Eg2)))) * (g ω) ^ 2) μ :=
      hg2_int.const_mul _
    have h4 : Integrable (fun ω : Ξ ↦ (R + 1 / (2 * lam)) * ((g ω) ^ 2 / (ε + S + (g ω) ^ 2))) μ :=
      hquot_int.const_mul _
    have h12 : Integrable (fun ω : Ξ ↦ (G / b) * g ω - G ^ 2 / (4 * b)) μ := h1.sub h2
    have h123 : Integrable (fun ω : Ξ ↦ (G / b) * g ω - G ^ 2 / (4 * b) - (lam * G ^ 2 / (2 * (ε +
      (S + Eg2)))) * (g ω) ^ 2) μ := h12.sub h3
    have h1234 : Integrable (fun ω : Ξ ↦ (G / b) * g ω - G ^ 2 / (4 * b) - (lam * G ^ 2 / (2 * (ε +
      (S + Eg2)))) * (g ω) ^ 2 - (R + 1 / (2 * lam)) * ((g ω) ^ 2 / (ε + S + (g ω) ^ 2))) μ :=
      h123.sub h4
    have hint_le := integral_mono h1234 hrhs_int fun ω ↦ by
      dsimp only; rw [show (G / b) * g ω = G * (g ω / b) by ring]
      exact approx_descent_pointwise hS hε hR hEg₀ hEg_le hlam
    have hs1 := integral_sub h123 h4; have hs2 := integral_sub h12 h3
    have hs3 := integral_sub h1 h2
    rw [hs1, hs2, hs3, integral_const_mul, hg_mean, integral_const, integral_const_mul,
      integral_const_mul] at hint_le
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hint_le
    rwa [show G / b * G = G ^ 2 / b by ring] at hint_le
  have hquot_nonneg : 0 ≤ ∫ ω : Ξ, (g ω) ^ 2 / (ε + S + (g ω) ^ 2) ∂μ := integral_nonneg fun ω ↦ by
    positivity
  rcases lt_or_eq_of_le hEg₀ with hEg_pos | hEg_zero
  · have hinst := hmain_lam (div_pos hb_pos (by positivity : 0 < 2 * Eg2))
    have hterm3 : (b / (2 * Eg2) * G ^ 2 / (2 * (ε + (S + Eg2)))) * Eg2 = G ^ 2 / (4 * b) := by
      have hb_sq : b ^ 2 = ε + (S + Eg2) := Real.sq_sqrt (by positivity)
      rw [← hb_sq]; field_simp; ring
    have h1_2lam : 1 / (2 * (b / (2 * Eg2))) = Eg2 / b := by field_simp
    have hsqrt_R : Real.sqrt Eg2 ≤ R := by
      rw [← Real.sqrt_sq (le_of_lt hR)]; exact Real.sqrt_le_sqrt hEg_le
    have hEg_div_b : Eg2 / b ≤ R := by
      rw [div_le_iff₀ hb_pos, ← Real.mul_self_sqrt hEg₀]
      exact mul_le_mul hsqrt_R (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) (le_of_lt hR)
    have hcoeff_le : (R + 1 / (2 * (b / (2 * Eg2)))) * (∫ ω : Ξ, (g ω) ^ 2 / (ε + S + (g ω) ^ 2) ∂μ)
        ≤ 2 * R * (∫ ω : Ξ, (g ω) ^ 2 / (ε + S + (g ω) ^ 2) ∂μ) := by
      rw [h1_2lam]; exact mul_le_mul_of_nonneg_right (by linarith) hquot_nonneg
    have halg : G ^ 2 / b - G ^ 2 / (4 * b) - G ^ 2 / (4 * b) = G ^ 2 / (2 * b) := by ring
    linarith
  · have hinst := hmain_lam (by positivity : 0 < 1 / (2 * R))
    rw [← hEg_zero, mul_zero, sub_zero, show 1 / (2 * (1 / (2 * R))) = R by field_simp] at hinst
    have hnonneg : 0 ≤ G ^ 2 / (4 * b) := by positivity
    have halg : G ^ 2 / b - G ^ 2 / (4 * b) - G ^ 2 / (4 * b) = G ^ 2 / (2 * b) := by ring
    linarith
/-- Approximate descent direction inequality for the interpolated Adam–AVGrad trajectory without
momentum: at every step $t + 1$ ($t \in \mathbb{N}$) and coordinate $i \in \mathrm{Fin}\, d$,
$$\mathbb{E}_t\left[\nabla_i F(x_t(\xi)) \frac{g_{t+1,i}(\xi)}{\sqrt{\epsilon +
\bar{\psi}_{t+1,i}(\xi)}}\right] \ge \frac{(\nabla_i F(x_t(\xi)))^2}{2 \sqrt{\epsilon +
\tilde{\psi}_{t+1,i}(\xi)}} - 2 R \, \mathbb{E}_t\left[\frac{g_{t+1,i}(\xi)^2}{\epsilon +
\bar{\psi}_{t+1,i}(\xi)}\right].$$ -/
theorem thm3_lemma1_approx_descent {d : ℕ} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure
    μ] (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℝ) {ε β₂ ρ R : ℝ} (hε : 0 < ε) (hR : 0 < R) (hβ₀ : 0 ≤
    β₂) (hρ₁ : ρ ≤ 1) (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (gradf : Ξ →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hgradf_meas : ∀ (x : EuclideanSpace ℝ (Fin
    d)) (i : Fin d), Measurable (fun ω : Ξ ↦ gradf ω x i)) (hgradf_unbiased : ∀ (x : EuclideanSpace
    ℝ (Fin d)) (i : Fin d), ∫ ω : Ξ, gradf ω x i ∂μ = gradF x i) (hgradf_bound : ∀ (ω : Ξ) (x :
    EuclideanSpace ℝ (Fin d)) (i : Fin d), |gradf ω x i| ≤ R) (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) :
    (gradF (interpX x₀ α ε β₂ ρ gradf t ξ) i) ^ 2 / (2 * Real.sqrt (ε + interpPsiTilde μ x₀ α ε β₂ ρ
    gradf (t + 1) ξ i)) - 2 * R * condExpStep μ (t + 1) (fun ξ' ↦ (interpGrad x₀ α ε β₂ ρ gradf (t +
    1) ξ' i) ^ 2 / (ε + interpPsiBar x₀ α ε β₂ ρ gradf (t + 1) ξ' i)) ξ ≤ condExpStep μ (t + 1) (fun
    ξ' ↦ gradF (interpX x₀ α ε β₂ ρ gradf t ξ') i * (interpGrad x₀ α ε β₂ ρ gradf (t + 1) ξ' i /
    Real.sqrt (ε + interpPsiBar x₀ α ε β₂ ρ gradf (t + 1) ξ' i))) ξ := by
  set xt := interpX x₀ α ε β₂ ρ gradf t ξ
  set S := (1 - ρ) * interpVSum x₀ α ε β₂ ρ gradf t ξ i + β₂ * interpV x₀ α ε β₂ ρ gradf t ξ i
  have hS : 0 ≤ S := by
    dsimp [S]; have := sub_nonneg.mpr hρ₁; have := interpVSum_nonneg x₀ α ε hβ₀ ρ gradf t ξ i
    have := interpV_nonneg x₀ α ε hβ₀ ρ gradf t ξ i; positivity
  have hupdate_xt : ∀ ω : Ξ, interpX x₀ α ε β₂ ρ gradf t (Function.update ξ (t + 1) ω) = xt := fun ω
    ↦ dependsOnlyOnFirst_interpX x₀ α ε β₂ ρ gradf t ξ (t + 1) ω (Nat.lt_succ_self t)
  have hupdate_g : ∀ ω : Ξ, interpGrad x₀ α ε β₂ ρ gradf (t + 1) (Function.update ξ (t + 1) ω) i =
    gradf ω xt i := fun ω ↦ by rw [interpGrad_succ, Function.update_self, hupdate_xt ω]
  have hupdate_psi : ∀ ω : Ξ, interpPsiBar x₀ α ε β₂ ρ gradf (t + 1) (Function.update ξ (t + 1) ω) i
      = S + (gradf ω xt i) ^ 2 := by
    intro ω
    have hVSum := dependsOnlyOnFirst_interpVSum x₀ α ε β₂ ρ gradf t i ξ (t + 1) ω (Nat.lt_succ_self
      t)
    have hV := dependsOnlyOnFirst_interpV x₀ α ε β₂ ρ gradf t i ξ (t + 1) ω (Nat.lt_succ_self t)
    dsimp only at hVSum hV; rw [interpPsiBar_succ_eq, hVSum, hV, hupdate_g ω]
  have hsingle := approx_descent_single_draw μ hS hε hR (hgradf_meas xt i) (hgradf_unbiased xt i)
    (fun ω ↦ hgradf_bound ω xt i)
  rw [condExpStep_apply, condExpStep_apply, show interpPsiTilde μ x₀ α ε β₂ ρ gradf (t + 1) ξ i = S
    + ∫ ω : Ξ, (gradf ω xt i) ^ 2 ∂μ from rfl]
  have hcongr1 : (∫ ω : Ξ, (interpGrad x₀ α ε β₂ ρ gradf (t + 1) (Function.update ξ (t + 1) ω) i) ^
      2 / (ε + interpPsiBar x₀ α ε β₂ ρ gradf (t + 1) (Function.update ξ (t + 1) ω) i) ∂μ) = ∫ ω :
      Ξ, (gradf ω xt i) ^ 2 / (ε + S + (gradf ω xt i) ^ 2) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [hupdate_g ω, hupdate_psi ω, ← add_assoc]
  have hcongr2 : (∫ ω : Ξ, gradF (interpX x₀ α ε β₂ ρ gradf t (Function.update ξ (t + 1) ω)) i *
      (interpGrad x₀ α ε β₂ ρ gradf (t + 1) (Function.update ξ (t + 1) ω) i / Real.sqrt (ε +
      interpPsiBar x₀ α ε β₂ ρ gradf (t + 1) (Function.update ξ (t + 1) ω) i)) ∂μ) = ∫ ω : Ξ, gradF
      xt i * (gradf ω xt i / Real.sqrt (ε + S + (gradf ω xt i) ^ 2)) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [hupdate_xt ω, hupdate_g ω, hupdate_psi ω, ← add_assoc]
  rw [hcongr1, hcongr2]; exact hsingle
/-! ### Part 4: Theorems 1 and 2 and Large-$\epsilon$ Counterexample -/
private theorem measurable_interpState_coords {d : ℕ} [MeasurableSpace Ξ] (x₀ : EuclideanSpace ℝ
    (Fin d)) (α ε β₂ ρ : ℝ) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hgradf_meas : ∀ i : Fin d, Measurable (fun p : Ξ × (Fin d → ℝ) ↦ gradf p.1 (toLp 2 p.2) i)) (t
    : ℕ) : (∀ i : Fin d, Measurable (fun ξ : ℕ → Ξ ↦ interpX x₀ α ε β₂ ρ gradf t ξ i)) ∧ (∀ i : Fin
    d, Measurable (fun ξ : ℕ → Ξ ↦ interpV x₀ α ε β₂ ρ gradf t ξ i)) ∧ (∀ i : Fin d, Measurable (fun
    ξ : ℕ → Ξ ↦ interpVSum x₀ α ε β₂ ρ gradf t ξ i)) := by
  induction t with
  | zero =>
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · simp only [interpX_zero]; exact measurable_const
    · simp only [interpV_zero]; exact measurable_const
    · simp only [interpVSum_zero]; exact measurable_const
  | succ t ih =>
    rcases ih with ⟨hX, hV, hVSum⟩
    have hX_pi : Measurable (fun ξ : ℕ → Ξ ↦ ofLp (interpX x₀ α ε β₂ ρ gradf t ξ)) :=
      measurable_pi_iff.mpr hX
    have hG : ∀ i : Fin d, Measurable (fun ξ : ℕ → Ξ ↦ interpGrad x₀ α ε β₂ ρ gradf (t + 1) ξ i) :=
        fun i ↦ by
      simp only [interpGrad_succ]
      exact (hgradf_meas i).comp ((measurable_pi_apply (t + 1)).prodMk hX_pi)
    have hV_next : ∀ i : Fin d, Measurable (fun ξ : ℕ → Ξ ↦ interpV x₀ α ε β₂ ρ gradf (t + 1) ξ i)
        := fun i ↦ by
      simp only [interpV_succ]; exact (measurable_const.mul (hV i)).add ((hG i).pow_const 2)
    have hVSum_next : ∀ i : Fin d, Measurable (fun ξ : ℕ → Ξ ↦ interpVSum x₀ α ε β₂ ρ gradf (t + 1)
      ξ i) := fun i ↦ by simp only [interpVSum_succ]; exact (hVSum i).add (hV_next i)
    have hPsi_next : ∀ i : Fin d, Measurable (fun ξ : ℕ → Ξ ↦ interpPsiBar x₀ α ε β₂ ρ gradf (t + 1)
        ξ i) := fun i ↦ by
      simp only [interpPsiBar_eq]
      exact (measurable_const.mul (hV_next i)).add (measurable_const.mul (hVSum_next i))
    have hU_next : ∀ i : Fin d, Measurable (fun ξ : ℕ → Ξ ↦ interpU x₀ α ε β₂ ρ gradf (t + 1) ξ i)
        := fun i ↦ by
      simp only [interpU_apply]; exact (hG i).div ((measurable_const.add (hPsi_next i)).sqrt)
    have hX_next : ∀ i : Fin d, Measurable (fun ξ : ℕ → Ξ ↦ interpX x₀ α ε β₂ ρ gradf (t + 1) ξ i)
        := fun i ↦ by
      simp only [interpX_succ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      exact (hX i).sub (measurable_const.mul (hU_next i))
    exact ⟨hX_next, hV_next, hVSum_next⟩
private theorem norm_interpU_sq_eq {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℝ) {ε β₂ ρ : ℝ} (hε
    : 0 < ε) (hβ₀ : 0 ≤ β₂) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (gradf : Ξ → EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)) (t : ℕ) (ξ : ℕ → Ξ) : ‖interpU x₀ α ε β₂ ρ gradf t ξ‖ ^ 2 = ∑ i : Fin
    d, (interpGrad x₀ α ε β₂ ρ gradf t ξ i) ^ 2 / (ε + interpPsiBar x₀ α ε β₂ ρ gradf t ξ i) := by
  rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpsi := interpPsiBar_nonneg x₀ α ε hρ₀ hρ₁ hβ₀ gradf t ξ i
  rw [Real.norm_eq_abs, sq_abs, interpU_apply, div_pow, Real.sq_sqrt (by positivity)]
private theorem interpGrad_sq_le {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (α ε β₂ ρ : ℝ) {R : ℝ}
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hgradf_bound : ∀ (ω : Ξ) (x :
    EuclideanSpace ℝ (Fin d)) (i : Fin d), |gradf ω x i| ≤ R) (t : ℕ) (ξ : ℕ → Ξ) (i : Fin d) :
    (interpGrad x₀ α ε β₂ ρ gradf t ξ i) ^ 2 ≤ R ^ 2 := by
  cases t with
  | zero => rw [interpGrad_zero, zero_pow (by decide)]; exact sq_nonneg R
  | succ t =>
    rw [interpGrad_succ, ← sq_abs (gradf _ _ _), sq, sq]
    exact mul_self_le_mul_self (abs_nonneg _) (hgradf_bound _ _ _)
private theorem isBoundedMeasurable_interp_terms {d : ℕ} [MeasurableSpace Ξ] (x₀ : EuclideanSpace ℝ
    (Fin d)) (α : ℝ) {ε β₂ ρ R L : ℝ} (hε : 0 < ε) (hR : 0 < R) (hβ₀ : 0 ≤ β₂) (hρ₀ : 0 ≤ ρ) (hρ₁ :
    ρ ≤ 1) {F : EuclideanSpace ℝ (Fin d) → ℝ} {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ
    (Fin d)} (hsmooth : TauCeti.HasLipschitzGrad L F gradF) (gradf : Ξ → EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)) (hgradf_meas : ∀ i : Fin d, Measurable (fun p : Ξ × (Fin d → ℝ) ↦
    gradf p.1 (toLp 2 p.2) i)) (hgradf_bound : ∀ (ω : Ξ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d),
    |gradf ω x i| ≤ R) (t : ℕ) : IsBoundedMeasurable (fun ξ : ℕ → Ξ ↦ F (interpX x₀ α ε β₂ ρ gradf t
    ξ)) ∧ IsBoundedMeasurable (fun ξ : ℕ → Ξ ↦ ‖gradF (interpX x₀ α ε β₂ ρ gradf t ξ)‖ ^ 2) ∧ (∀ i :
    Fin d, IsBoundedMeasurable (fun ξ : ℕ → Ξ ↦ (interpGrad x₀ α ε β₂ ρ gradf (t + 1) ξ i) ^ 2 / (ε
    + interpPsiBar x₀ α ε β₂ ρ gradf (t + 1) ξ i))) ∧ (∀ i : Fin d, IsBoundedMeasurable (fun ξ : ℕ →
    Ξ ↦ gradF (interpX x₀ α ε β₂ ρ gradf t ξ) i * (interpGrad x₀ α ε β₂ ρ gradf (t + 1) ξ i /
    Real.sqrt (ε + interpPsiBar x₀ α ε β₂ ρ gradf (t + 1) ξ i)))) ∧ IsBoundedMeasurable (fun ξ : ℕ →
    Ξ ↦ ‖interpU x₀ α ε β₂ ρ gradf (t + 1) ξ‖ ^ 2) := by
  have hX_meas : Measurable (fun ξ : ℕ → Ξ ↦ ofLp (interpX x₀ α ε β₂ ρ gradf t ξ)) :=
    measurable_pi_iff.mpr (measurable_interpState_coords x₀ α ε β₂ ρ gradf hgradf_meas t).1
  have hX_next_coords := measurable_interpState_coords x₀ α ε β₂ ρ gradf hgradf_meas (t + 1)
  have hG_next_meas : ∀ i : Fin d, Measurable (fun ξ : ℕ → Ξ ↦ interpGrad x₀ α ε β₂ ρ gradf (t + 1)
      ξ i) := fun i ↦ by
    simp only [interpGrad_succ]
    exact (hgradf_meas i).comp ((measurable_pi_apply (t + 1)).prodMk hX_meas)
  have hPsi_next_meas : ∀ i : Fin d, Measurable (fun ξ : ℕ → Ξ ↦ interpPsiBar x₀ α ε β₂ ρ gradf (t +
      1) ξ i) := fun i ↦ by
    simp only [interpPsiBar_eq]
    exact (measurable_const.mul (hX_next_coords.2.1 i)).add (measurable_const.mul
      (hX_next_coords.2.2 i))
  have hU_bound : ∀ (s : ℕ) (ξ : ℕ → Ξ), ‖interpU x₀ α ε β₂ ρ gradf (s + 1) ξ‖ ≤ Real.sqrt ((d : ℝ)
      * (R ^ 2 / ε)) := by
    intro s ξ; rw [← Real.sqrt_sq (norm_nonneg _)]; refine Real.sqrt_le_sqrt ?_
    rw [norm_interpU_sq_eq x₀ α hε hβ₀ hρ₀ hρ₁ gradf (s + 1) ξ]
    calc
      ∑ i : Fin d, (interpGrad x₀ α ε β₂ ρ gradf (s + 1) ξ i) ^ 2 /
          (ε + interpPsiBar x₀ α ε β₂ ρ gradf (s + 1) ξ i)
        ≤ ∑ _i : Fin d, (R ^ 2 / ε) := Finset.sum_le_sum fun i _ ↦ by
          have hpsi := interpPsiBar_nonneg x₀ α ε hρ₀ hρ₁ hβ₀ gradf (s + 1) ξ i
          exact (div_le_div_of_nonneg_right (interpGrad_sq_le x₀ α ε β₂ ρ gradf hgradf_bound (s + 1)
            ξ i) (by positivity)).trans (div_le_div_of_nonneg_left (sq_nonneg R) hε (by linarith))
      _ = (d : ℝ) * (R ^ 2 / ε) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hX_diff_bound : ∀ (s : ℕ) (ξ : ℕ → Ξ), ‖interpX x₀ α ε β₂ ρ gradf s ξ - x₀‖ ≤ (s : ℝ) * (|α|
      * Real.sqrt ((d : ℝ) * (R ^ 2 / ε))) := by
    intro s; induction s with
    | zero => simp
    | succ s ih =>
      intro ξ; rw [interpX_succ, sub_right_comm, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have htri := norm_sub_le (interpX x₀ α ε β₂ ρ gradf s ξ - x₀) (α • interpU x₀ α ε β₂ ρ gradf
        (s + 1) ξ)
      rw [norm_smul, Real.norm_eq_abs] at htri
      linarith [ih ξ, mul_le_mul_of_nonneg_left (hU_bound s ξ) (abs_nonneg α)]
  set Mx : ℝ := (t : ℝ) * (|α| * Real.sqrt ((d : ℝ) * (R ^ 2 / ε)))
  have hMx_nonneg : 0 ≤ Mx := by positivity
  have hgradF_norm_bound : ∀ ξ : ℕ → Ξ, ‖gradF (interpX x₀ α ε β₂ ρ gradf t ξ)‖ ≤ ‖gradF x₀‖ + L *
      Mx := fun ξ ↦ by
    have hlip := hsmooth.lipschitz (interpX x₀ α ε β₂ ρ gradf t ξ) x₀
    have htri := norm_le_norm_add_norm_sub' (gradF (interpX x₀ α ε β₂ ρ gradf t ξ)) (gradF x₀)
    linarith [mul_le_mul_of_nonneg_left (hX_diff_bound t ξ) hsmooth.nonneg]
  have hF_meas : Measurable (fun ξ : ℕ → Ξ ↦ F (interpX x₀ α ε β₂ ρ gradf t ξ)) :=
    (hsmooth.continuous.comp (PiLp.continuous_toLp 2 _)).measurable.comp hX_meas
  have hF_bound : ∀ ξ : ℕ → Ξ, |F (interpX x₀ α ε β₂ ρ gradf t ξ)| ≤ |F x₀| + ‖gradF x₀‖ * Mx + L /
      2 * Mx ^ 2 := fun ξ ↦ by
    set xt := interpX x₀ α ε β₂ ρ gradf t ξ; have hL0 : 0 ≤ L := hsmooth.nonneg
    have hsand := hsmooth.abs_sub_sub_inner_le x₀ xt
    have hcs : |⟪gradF x₀, xt - x₀⟫| ≤ ‖gradF x₀‖ * Mx := (abs_real_inner_le_norm (gradF x₀) (xt -
      x₀)).trans (mul_le_mul_of_nonneg_left (hX_diff_bound t ξ) (norm_nonneg _))
    have hsq : ‖xt - x₀‖ ^ 2 ≤ Mx ^ 2 := by
      rw [sq, sq]; exact mul_self_le_mul_self (norm_nonneg _) (hX_diff_bound t ξ)
    have hquad : L / 2 * ‖xt - x₀‖ ^ 2 ≤ L / 2 * Mx ^ 2 := mul_le_mul_of_nonneg_left hsq (by
      positivity)
    have h1 := abs_add_le (F x₀ + ⟪gradF x₀, xt - x₀⟫) (F xt - F x₀ - ⟪gradF x₀, xt - x₀⟫)
    have h2 := abs_add_le (F x₀) ⟪gradF x₀, xt - x₀⟫
    rw [show F x₀ + ⟪gradF x₀, xt - x₀⟫ + (F xt - F x₀ - ⟪gradF x₀, xt - x₀⟫) = F xt by ring] at h1
    linarith
  have hgradF_coord_meas : ∀ i : Fin d, Measurable (fun ξ : ℕ → Ξ ↦ gradF (interpX x₀ α ε β₂ ρ gradf
    t ξ) i) := fun i ↦ ((PiLp.continuous_apply 2 _ i).comp (hsmooth.continuous_grad.comp
    (PiLp.continuous_toLp 2 _))).measurable.comp hX_meas
  have hgradF_sq_meas : Measurable (fun ξ : ℕ → Ξ ↦ ‖gradF (interpX x₀ α ε β₂ ρ gradf t ξ)‖ ^ 2) :=
    ((continuous_norm.comp (hsmooth.continuous_grad.comp (PiLp.continuous_toLp 2 _))).pow
    2).measurable.comp hX_meas
  have hgradF_sq_bm : IsBoundedMeasurable (fun ξ : ℕ → Ξ ↦ ‖gradF (interpX x₀ α ε β₂ ρ gradf t ξ)‖ ^
      2) := by
    refine ⟨hgradF_sq_meas, (‖gradF x₀‖ + L * Mx) ^ 2, fun ξ ↦ ?_⟩
    dsimp only; rw [abs_of_nonneg (sq_nonneg _), sq, sq]
    exact mul_self_le_mul_self (norm_nonneg _) (hgradF_norm_bound ξ)
  have hquot_bm : ∀ i : Fin d, IsBoundedMeasurable (fun ξ : ℕ → Ξ ↦ (interpGrad x₀ α ε β₂ ρ gradf (t
      + 1) ξ i) ^ 2 / (ε + interpPsiBar x₀ α ε β₂ ρ gradf (t + 1) ξ i)) := fun i ↦ by
    refine ⟨((hG_next_meas i).pow_const 2).div (measurable_const.add (hPsi_next_meas i)), R ^ 2 / ε,
      fun ξ ↦ ?_⟩
    have hpsi := interpPsiBar_nonneg x₀ α ε hρ₀ hρ₁ hβ₀ gradf (t + 1) ξ i
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_right (interpGrad_sq_le x₀ α ε β₂ ρ gradf hgradf_bound (t + 1) ξ i)
      (by positivity)).trans (div_le_div_of_nonneg_left (sq_nonneg R) hε (by linarith))
  have hinner_bm : ∀ i : Fin d, IsBoundedMeasurable (fun ξ : ℕ → Ξ ↦ gradF (interpX x₀ α ε β₂ ρ
      gradf t ξ) i * (interpGrad x₀ α ε β₂ ρ gradf (t + 1) ξ i / Real.sqrt (ε + interpPsiBar x₀ α ε
      β₂ ρ gradf (t + 1) ξ i))) := fun i ↦ by
    refine ⟨(hgradF_coord_meas i).mul ((hG_next_meas i).div ((measurable_const.add (hPsi_next_meas
      i)).sqrt)), (‖gradF x₀‖ + L * Mx) * (R / Real.sqrt ε), fun ξ ↦ ?_⟩
    have hpsi := interpPsiBar_nonneg x₀ α ε hρ₀ hρ₁ hβ₀ gradf (t + 1) ξ i
    rw [abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    have hcoord_le : |gradF (interpX x₀ α ε β₂ ρ gradf t ξ) i| ≤ ‖gradF x₀‖ + L * Mx := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (gradF (interpX x₀ α ε β₂ ρ gradf t ξ)) i).trans (hgradF_norm_bound
        ξ)
    have hdiv_le : |interpGrad x₀ α ε β₂ ρ gradf (t + 1) ξ i| / Real.sqrt (ε + interpPsiBar x₀ α ε
        β₂ ρ gradf (t + 1) ξ i) ≤ R / Real.sqrt ε := by
      rw [interpGrad_succ]
      exact (div_le_div_of_nonneg_right (hgradf_bound _ _ _) (Real.sqrt_nonneg _)).trans
          (div_le_div_of_nonneg_left (le_of_lt hR) (Real.sqrt_pos.mpr hε) (Real.sqrt_le_sqrt (by
        linarith)))
    exact mul_le_mul hcoord_le hdiv_le (by positivity) (le_trans (abs_nonneg _) hcoord_le)
  have hU_sq_bm : IsBoundedMeasurable (fun ξ : ℕ → Ξ ↦ ‖interpU x₀ α ε β₂ ρ gradf (t + 1) ξ‖ ^ 2) :=
      by
    have hsum := IsBoundedMeasurable.finset_sum Finset.univ (fun i _ ↦ hquot_bm i)
    rwa [show (fun ξ : ℕ → Ξ ↦ ‖interpU x₀ α ε β₂ ρ gradf (t + 1) ξ‖ ^ 2) = fun ξ ↦ ∑ i : Fin d,
      (interpGrad x₀ α ε β₂ ρ gradf (t + 1) ξ i) ^ 2 / (ε + interpPsiBar x₀ α ε β₂ ρ gradf (t + 1) ξ
      i) from funext fun ξ ↦ norm_interpU_sq_eq x₀ α hε hβ₀ hρ₀ hρ₁ gradf (t + 1) ξ]
  exact ⟨⟨hF_meas, _, hF_bound⟩, hgradF_sq_bm, hquot_bm, hinner_bm, hU_sq_bm⟩
private theorem eps_add_interpPsiTilde_succ_le {d : ℕ} [MeasurableSpace Ξ] (μ : Measure Ξ)
    [IsProbabilityMeasure μ] (x₀ : EuclideanSpace ℝ (Fin d)) (α : ℝ) {ε β₂ ρ R R_tilde : ℝ} (hε : 0
    < ε) (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ < 1) (hρ₁ : ρ ≤ 1) (gradf : Ξ → EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)) (hgradf_meas : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d),
    Measurable (fun ω : Ξ ↦ gradf ω x i)) (hgradf_bound : ∀ (ω : Ξ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d), |gradf ω x i| ≤ R) (hsq_eps : ∀ (ω : Ξ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d),
    (gradf ω x i) ^ 2 + ε * (1 - β₂) ≤ R_tilde ^ 2) {t T : ℕ} (htT : t < T) (ξ : ℕ → Ξ) (i : Fin d)
    : ε + interpPsiTilde μ x₀ α ε β₂ ρ gradf (t + 1) ξ i ≤ R_tilde ^ 2 * (ρ + (1 - ρ) * (T : ℝ)) /
    (1 - β₂) := by
  have h1β : 0 < 1 - β₂ := sub_pos.mpr hβ₁; set R0_sq : ℝ := R_tilde ^ 2 - ε * (1 - β₂)
  have hR0_bound : ∀ (ω : Ξ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d), (gradf ω x j) ^ 2 ≤ R0_sq
    := fun ω x j ↦ by dsimp [R0_sq]; linarith [hsq_eps ω x j]
  have ha_le : ∀ j ∈ Finset.Icc 1 t, (interpGrad x₀ α ε β₂ ρ gradf j ξ i) ^ 2 ≤ R0_sq := fun j hj ↦
      by
    cases j with
    | zero => exfalso; exact Nat.not_succ_le_zero 0 (Finset.mem_Icc.mp hj).1
    | succ j' => rw [interpGrad_succ]; exact hR0_bound _ _ _
  have hR0_eq : (Real.sqrt R0_sq) ^ 2 = R0_sq := Real.sq_sqrt (le_trans (sq_nonneg (gradf (ξ 0) x₀
    i)) (hR0_bound (ξ 0) x₀ i))
  have hV_le : interpV x₀ α ε β₂ ρ gradf t ξ i ≤ R0_sq / (1 - β₂) := by
    rw [interpV_def, ← hR0_eq]
    exact emaSum_le_div hβ₀ hβ₁ t (fun j hj ↦ by rw [hR0_eq]; exact ha_le j hj)
  have hVSum_le : interpVSum x₀ α ε β₂ ρ gradf t ξ i ≤ R0_sq * (t : ℝ) / (1 - β₂) := by
    rw [interpVSum_def, ← hR0_eq]
    exact cumEmaSum_le_div hβ₀ hβ₁ t (fun j hj ↦ by rw [hR0_eq]; exact ha_le j hj)
  set xt := interpX x₀ α ε β₂ ρ gradf t ξ
  have hint_le : ∫ ω : Ξ, (gradf ω xt i) ^ 2 ∂μ ≤ R0_sq := by
    have hg2_int : Integrable (fun ω : Ξ ↦ (gradf ω xt i) ^ 2) μ := by
      refine Integrable.of_bound ((hgradf_meas xt i).pow_const 2).aestronglyMeasurable (R ^ 2)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (gradf ω xt i), sq, sq]
      exact mul_self_le_mul_self (abs_nonneg _) (hgradf_bound ω xt i)
    refine (integral_mono hg2_int (integrable_const R0_sq) (fun ω ↦ hR0_bound ω xt i)).trans_eq ?_
    rw [integral_const]; simp [Measure.real]
  have hpsi_le : interpPsiTilde μ x₀ α ε β₂ ρ gradf (t + 1) ξ i ≤ R0_sq * (ρ + (1 - ρ) * ((t : ℝ) +
      1)) / (1 - β₂) := by
    rw [interpPsiTilde_succ]; have h1 := mul_le_mul_of_nonneg_left hVSum_le (sub_nonneg.mpr hρ₁)
    have h2 := mul_le_mul_of_nonneg_left hV_le hβ₀
    have halg : (1 - ρ) * (R0_sq * (t : ℝ) / (1 - β₂)) + β₂ * (R0_sq / (1 - β₂)) + R0_sq = R0_sq *
      (ρ + (1 - ρ) * ((t : ℝ) + 1)) / (1 - β₂) := by field_simp; ring
    linarith
  have ht1_le_T : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast Nat.succ_le_of_lt htT
  have hfactor_ge_one : 1 ≤ ρ + (1 - ρ) * ((t : ℝ) + 1) := by
    have : 0 ≤ (1 - ρ) * (t : ℝ) := mul_nonneg (sub_nonneg.mpr hρ₁) (Nat.cast_nonneg t); linarith
  have hfactor_le_T : ρ + (1 - ρ) * ((t : ℝ) + 1) ≤ ρ + (1 - ρ) * (T : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left ht1_le_T (sub_nonneg.mpr hρ₁)]
  have heps_le : ε ≤ ε * (1 - β₂) * (ρ + (1 - ρ) * ((t : ℝ) + 1)) / (1 - β₂) := by
    rw [show ε * (1 - β₂) * (ρ + (1 - ρ) * ((t : ℝ) + 1)) / (1 - β₂) = ε * (ρ + (1 - ρ) * ((t : ℝ) +
      1)) by field_simp]
    exact le_mul_of_one_le_right (le_of_lt hε) hfactor_ge_one
  have hsum_le := add_le_add heps_le hpsi_le
  rw [show ε * (1 - β₂) * (ρ + (1 - ρ) * ((t : ℝ) + 1)) / (1 - β₂) + R0_sq * (ρ + (1 - ρ) *
    ((t : ℝ) + 1)) / (1 - β₂) = R_tilde ^ 2 * (ρ + (1 - ρ) * ((t : ℝ) + 1)) / (1 - β₂) by
    dsimp [R0_sq]; ring] at hsum_le
  exact hsum_le.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hfactor_le_T (sq_nonneg R_tilde)) (le_of_lt h1β))
private theorem sum_range_succ_eq_sum_Icc (f : ℕ → ℝ) (T : ℕ) : (∑ t ∈ Finset.range T, f (t + 1)) =
    ∑ t ∈ Finset.Icc 1 T, f t := by
  induction T with
  | zero => simp
  | succ T ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos T)]
private theorem interp_grad_sq_sum_le_of_u_sum_bound {d : ℕ} [MeasurableSpace Ξ] (μ : Measure Ξ)
    [IsProbabilityMeasure μ] (x₀ : EuclideanSpace ℝ (Fin d)) {α ε β₂ ρ R R_tilde L FStar B : ℝ} (hα
    : 0 < α) (hε : 0 < ε) (hR : 0 < R) (hR_tilde : 0 < R_tilde) (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ < 1) (hρ₀ :
    0 ≤ ρ) (hρ₁ : ρ ≤ 1) {T : ℕ} (hT : 1 ≤ T) {F : EuclideanSpace ℝ (Fin d) → ℝ} {gradF :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hsmooth : TauCeti.HasLipschitzGrad L F
    gradF) (hF_lower : ∀ x : EuclideanSpace ℝ (Fin d), FStar ≤ F x) (gradf : Ξ → EuclideanSpace ℝ
    (Fin d) → EuclideanSpace ℝ (Fin d)) (hgradf_meas : ∀ i : Fin d, Measurable (fun p : Ξ × (Fin d →
    ℝ) ↦ gradf p.1 (toLp 2 p.2) i)) (hgradf_unbiased : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d),
    ∫ ω : Ξ, gradf ω x i ∂μ = gradF x i) (hgradf_bound : ∀ (ω : Ξ) (x : EuclideanSpace ℝ (Fin d)) (i
    : Fin d), |gradf ω x i| ≤ R) (hsq_eps : ∀ (ω : Ξ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d),
    (gradf ω x i) ^ 2 + ε * (1 - β₂) ≤ R_tilde ^ 2) (hB_nonneg : 0 ≤ B) (hB_bound : ∀ (ξ : ℕ → Ξ) (i
    : Fin d), ∑ t ∈ Finset.Icc 1 T, (interpGrad x₀ α ε β₂ ρ gradf t ξ i) ^ 2 / (ε + interpPsiBar x₀
    α ε β₂ ρ gradf t ξ i) ≤ B) (ξ₀ : ℕ → Ξ) : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, expectPrefix μ T
    (fun ξ ↦ ‖gradF (interpX x₀ α ε β₂ ρ gradf t ξ)‖ ^ 2) ξ₀ ≤ 2 * R_tilde * Real.sqrt (ρ + (1 - ρ)
    * (T : ℝ)) * (F x₀ - FStar) / (α * (T : ℝ) * Real.sqrt (1 - β₂)) + 2 * R_tilde * Real.sqrt (ρ +
    (1 - ρ) * (T : ℝ)) * (d : ℝ) / (Real.sqrt (1 - β₂) * (T : ℝ)) * (2 * R + α * L) * B := by
  have h1β : 0 < 1 - β₂ := sub_pos.mpr hβ₁
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hρT_pos : 0 < ρ + (1 - ρ) * (T : ℝ) := by
    have : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
    have : 0 ≤ (1 - ρ) * ((T : ℝ) - 1) := mul_nonneg (sub_nonneg.mpr hρ₁) (by linarith); linarith
  have hgradf_meas_x : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d), Measurable (fun ω : Ξ ↦ gradf ω
    x i) := fun x i ↦ (hgradf_meas i).comp (measurable_id.prodMk measurable_const)
  set c : ℝ := α * Real.sqrt (1 - β₂) / (2 * R_tilde * Real.sqrt (ρ + (1 - ρ) * (T : ℝ)))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  set κ : ℝ := 2 * α * R + α ^ 2 * L / 2; have hL_nonneg : 0 ≤ L := hsmooth.nonneg
  have hκ_nonneg : 0 ≤ κ := by dsimp [κ]; positivity
  have hstep_expect : ∀ t ∈ Finset.range T, c * expectPrefix μ T (fun ξ ↦ ‖gradF (interpX x₀ α ε β₂
      ρ gradf t ξ)‖ ^ 2) ξ₀ ≤ expectPrefix μ T (fun ξ ↦ F (interpX x₀ α ε β₂ ρ gradf t ξ)) ξ₀ -
      expectPrefix μ T (fun ξ ↦ F (interpX x₀ α ε β₂ ρ gradf (t + 1) ξ)) ξ₀ + κ * expectPrefix μ T
      (fun ξ ↦ ‖interpU x₀ α ε β₂ ρ gradf (t + 1) ξ‖ ^ 2) ξ₀ := by
    intro t ht_mem; have htT : t < T := Finset.mem_range.mp ht_mem
    rcases isBoundedMeasurable_interp_terms x₀ α hε hR hβ₀ hρ₀ hρ₁ hsmooth gradf hgradf_meas
      hgradf_bound t with ⟨hF_t_bm, hgradF_t_bm, hquot_bm, hinner_bm, hU_sq_bm⟩
    rcases isBoundedMeasurable_interp_terms x₀ α hε hR hβ₀ hρ₀ hρ₁ hsmooth gradf hgradf_meas
      hgradf_bound (t + 1) with ⟨hF_succ_bm, -, -, -, -⟩
    have hpoint_cond : ∀ ξ : ℕ → Ξ, condExpStep μ (t + 1) (fun ξ' ↦ F (interpX x₀ α ε β₂ ρ gradf (t
        + 1) ξ')) ξ ≤ F (interpX x₀ α ε β₂ ρ gradf t ξ) - c * ‖gradF (interpX x₀ α ε β₂ ρ gradf t
        ξ)‖ ^ 2 + κ * condExpStep μ (t + 1) (fun ξ' ↦ ‖interpU x₀ α ε β₂ ρ gradf (t + 1) ξ'‖ ^ 2) ξ
        := by
      intro ξ
      have hdescent_pt : ∀ ξ' : ℕ → Ξ, F (interpX x₀ α ε β₂ ρ gradf (t + 1) ξ') ≤ F (interpX x₀ α ε
          β₂ ρ gradf t ξ') - α * (∑ i : Fin d, gradF (interpX x₀ α ε β₂ ρ gradf t ξ') i *
          (interpGrad x₀ α ε β₂ ρ gradf (t + 1) ξ' i / Real.sqrt (ε + interpPsiBar x₀ α ε β₂ ρ gradf
          (t + 1) ξ' i))) + (α ^ 2 * L / 2) * ‖interpU x₀ α ε β₂ ρ gradf (t + 1) ξ'‖ ^ 2 := fun ξ' ↦
          by
        have hd := hsmooth.apply_le_add_inner_add_div_norm_sq (interpX x₀ α ε β₂ ρ gradf t ξ')
          (interpX x₀ α ε β₂ ρ gradf (t + 1) ξ')
        have hdiff : interpX x₀ α ε β₂ ρ gradf (t + 1) ξ' - interpX x₀ α ε β₂ ρ gradf t ξ' = -(α •
          interpU x₀ α ε β₂ ρ gradf (t + 1) ξ') := by rw [interpX_succ, sub_sub_cancel_left]
        rw [hdiff, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs] at hd
        have hinner_eq : ⟪gradF (interpX x₀ α ε β₂ ρ gradf t ξ'), interpU x₀ α ε β₂ ρ gradf (t + 1)
            ξ'⟫ = ∑ i : Fin d, gradF (interpX x₀ α ε β₂ ρ gradf t ξ') i * (interpGrad x₀ α ε β₂ ρ
            gradf (t + 1) ξ' i / Real.sqrt (ε + interpPsiBar x₀ α ε β₂ ρ gradf (t + 1) ξ' i)) := by
          rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [RCLike.inner_apply, conj_trivial, interpU_apply, mul_comm]
        rw [hinner_eq] at hd; linarith
      have hsum_inner_bm := IsBoundedMeasurable.finset_sum Finset.univ (fun i _ ↦ hinner_bm i)
      have hrhs_bm := (hF_t_bm.sub (hsum_inner_bm.const_mul α)).add (hU_sq_bm.const_mul (α ^ 2 * L /
        2))
      have hcond_le := condExpStep_mono μ (t + 1) hF_succ_bm hrhs_bm hdescent_pt ξ
      rw [congrFun (condExpStep_add μ (t + 1) (hF_t_bm.sub (hsum_inner_bm.const_mul α))
        (hU_sq_bm.const_mul (α ^ 2 * L / 2))) ξ, congrFun (condExpStep_sub μ (t + 1) hF_t_bm
        (hsum_inner_bm.const_mul α)) ξ, congrFun (condExpStep_eq_self_of_dependsOnlyOnFirst μ
        ((dependsOnlyOnFirst_interpX x₀ α ε β₂ ρ gradf t).comp F) (Nat.lt_succ_self t)) ξ, congrFun
        (condExpStep_const_mul μ (t + 1) α _) ξ, congrFun (condExpStep_const_mul μ (t + 1) (α ^ 2 *
        L / 2) _) ξ, condExpStep_finset_sum μ (t + 1) Finset.univ (fun i _ ↦ hinner_bm i) ξ]
        at hcond_le
      have hlemma1_sum : ∑ i : Fin d, (c / α * (gradF (interpX x₀ α ε β₂ ρ gradf t ξ) i) ^ 2 - 2 * R
          * condExpStep μ (t + 1) (fun ξ' ↦ (interpGrad x₀ α ε β₂ ρ gradf (t + 1) ξ' i) ^ 2 / (ε +
          interpPsiBar x₀ α ε β₂ ρ gradf (t + 1) ξ' i)) ξ) ≤ ∑ i : Fin d, condExpStep μ (t + 1) (fun
          ξ' ↦ gradF (interpX x₀ α ε β₂ ρ gradf t ξ') i * (interpGrad x₀ α ε β₂ ρ gradf (t + 1) ξ' i
          / Real.sqrt (ε + interpPsiBar x₀ α ε β₂ ρ gradf (t + 1) ξ' i))) ξ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hlem1 := thm3_lemma1_approx_descent μ x₀ α hε hR hβ₀ hρ₁ gradF gradf hgradf_meas_x
          hgradf_unbiased hgradf_bound t ξ i
        have htilde := eps_add_interpPsiTilde_succ_le μ x₀ α hε hβ₀ hβ₁ hρ₁ gradf hgradf_meas_x
          hgradf_bound hsq_eps htT ξ i
        have hsqrt_le : Real.sqrt (ε + interpPsiTilde μ x₀ α ε β₂ ρ gradf (t + 1) ξ i) ≤ R_tilde *
            Real.sqrt (ρ + (1 - ρ) * (T : ℝ)) / Real.sqrt (1 - β₂) := by
          have h1 := Real.sqrt_le_sqrt htilde
          rwa [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg R_tilde), Real.sqrt_sq
            (le_of_lt hR_tilde)] at h1
        have h2sqrt : 2 * Real.sqrt (ε + interpPsiTilde μ x₀ α ε β₂ ρ gradf (t + 1) ξ i) ≤ α / c :=
            by
          rw [show α / c = 2 * (R_tilde * Real.sqrt (ρ + (1 - ρ) * (T : ℝ)) / Real.sqrt (1 - β₂)) by
            dsimp [c]; field_simp]
          linarith
        have htilde_nonneg : 0 ≤ interpPsiTilde μ x₀ α ε β₂ ρ gradf (t + 1) ξ i := by
          rw [interpPsiTilde_succ]; have := interpVSum_nonneg x₀ α ε hβ₀ ρ gradf t ξ i
          have := interpV_nonneg x₀ α ε hβ₀ ρ gradf t ξ i; have := sub_nonneg.mpr hρ₁
          have : 0 ≤ ∫ ω : Ξ, (gradf ω (interpX x₀ α ε β₂ ρ gradf t ξ) i) ^ 2 ∂μ := integral_nonneg
            fun _ ↦ sq_nonneg _
          positivity
        have hterm1 : c / α * (gradF (interpX x₀ α ε β₂ ρ gradf t ξ) i) ^ 2 ≤ (gradF (interpX x₀ α ε
            β₂ ρ gradf t ξ) i) ^ 2 / (2 * Real.sqrt (ε + interpPsiTilde μ x₀ α ε β₂ ρ gradf (t + 1)
            ξ i)) := by
          rw [show c / α * (gradF (interpX x₀ α ε β₂ ρ gradf t ξ) i) ^ 2 = (gradF (interpX x₀ α ε β₂
            ρ gradf t ξ) i) ^ 2 / (α / c) by field_simp]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h2sqrt
        linarith
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hlemma1_sum
      have hnorm_gradF : (∑ i : Fin d, (gradF (interpX x₀ α ε β₂ ρ gradf t ξ) i) ^ 2) = ‖gradF
          (interpX x₀ α ε β₂ ρ gradf t ξ)‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      have hnorm_u_cond : (∑ i : Fin d, condExpStep μ (t + 1) (fun ξ' ↦ (interpGrad x₀ α ε β₂ ρ
          gradf (t + 1) ξ' i) ^ 2 / (ε + interpPsiBar x₀ α ε β₂ ρ gradf (t + 1) ξ' i)) ξ) =
          condExpStep μ (t + 1) (fun ξ' ↦ ‖interpU x₀ α ε β₂ ρ gradf (t + 1) ξ'‖ ^ 2) ξ := by
        rw [← condExpStep_finset_sum μ (t + 1) Finset.univ (fun i _ ↦ hquot_bm i) ξ]
        congr 1; ext ξ'; exact (norm_interpU_sq_eq x₀ α hε hβ₀ hρ₀ hρ₁ gradf (t + 1) ξ').symm
      rw [hnorm_gradF, hnorm_u_cond] at hlemma1_sum
      have hmul_α := mul_le_mul_of_nonneg_left hlemma1_sum (le_of_lt hα)
      have hcancel_c : α * (c / α * ‖gradF (interpX x₀ α ε β₂ ρ gradf t ξ)‖ ^ 2 - 2 * R *
        condExpStep μ (t + 1) (fun ξ' ↦ ‖interpU x₀ α ε β₂ ρ gradf (t + 1) ξ'‖ ^ 2) ξ) = c * ‖gradF
        (interpX x₀ α ε β₂ ρ gradf t ξ)‖ ^ 2 - 2 * α * R * condExpStep μ (t + 1) (fun ξ' ↦ ‖interpU
        x₀ α ε β₂ ρ gradf (t + 1) ξ'‖ ^ 2) ξ := by field_simp
      rw [hcancel_c] at hmul_α; dsimp only [κ]; linarith
    have hcond_succ_bm := hF_succ_bm.condExpStep μ (t + 1)
    have hcond_U_bm := hU_sq_bm.condExpStep μ (t + 1)
    have hrhs_t_bm := (hF_t_bm.sub (hgradF_t_bm.const_mul c)).add (hcond_U_bm.const_mul κ)
    have hexp_t := expectPrefix_mono μ t hcond_succ_bm hrhs_t_bm hpoint_cond ξ₀
    rw [congrFun (expectPrefix_add μ t (hF_t_bm.sub (hgradF_t_bm.const_mul c)) (hcond_U_bm.const_mul
      κ)) ξ₀, congrFun (expectPrefix_sub μ t hF_t_bm (hgradF_t_bm.const_mul c)) ξ₀, congrFun
      (expectPrefix_const_mul μ t c _) ξ₀, congrFun (expectPrefix_const_mul μ t κ _) ξ₀] at hexp_t
    have heq1 : expectPrefix μ t (condExpStep μ (t + 1) (fun ξ' ↦ F (interpX x₀ α ε β₂ ρ gradf (t +
        1) ξ'))) = expectPrefix μ T (fun ξ' ↦ F (interpX x₀ α ε β₂ ρ gradf (t + 1) ξ')) := by
      rw [← expectPrefix_succ, ← expectPrefix_eq_of_dependsOnlyOnFirst μ
        ((dependsOnlyOnFirst_interpX x₀ α ε β₂ ρ gradf (t + 1)).comp F) (Nat.succ_le_of_lt htT)]
    have heq2 := (expectPrefix_eq_of_dependsOnlyOnFirst μ
      ((dependsOnlyOnFirst_interpX x₀ α ε β₂ ρ gradf t).comp F) (le_of_lt htT)).symm
    have heq3 := (expectPrefix_eq_of_dependsOnlyOnFirst μ ((dependsOnlyOnFirst_interpX x₀ α ε β₂ ρ
      gradf t).comp (fun x ↦ ‖gradF x‖ ^ 2)) (le_of_lt htT)).symm
    have heq4 : expectPrefix μ t (condExpStep μ (t + 1) (fun ξ' ↦ ‖interpU x₀ α ε β₂ ρ gradf (t + 1)
        ξ'‖ ^ 2)) = expectPrefix μ T (fun ξ' ↦ ‖interpU x₀ α ε β₂ ρ gradf (t + 1) ξ'‖ ^ 2) := by
      rw [← expectPrefix_succ, ← expectPrefix_eq_of_dependsOnlyOnFirst μ
        ((dependsOnlyOnFirst_interpU x₀ α ε β₂ ρ gradf (t + 1)).comp (fun u ↦ ‖u‖ ^ 2))
        (Nat.succ_le_of_lt htT)]
    rw [heq1, heq2, heq3, heq4] at hexp_t; linarith
  have hsum_steps := Finset.sum_le_sum hstep_expect
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub' (fun t ↦
    expectPrefix μ T (fun ξ ↦ F (interpX x₀ α ε β₂ ρ gradf t ξ)) ξ₀) T] at hsum_steps
  have hF0 : expectPrefix μ T (fun ξ ↦ F (interpX x₀ α ε β₂ ρ gradf 0 ξ)) ξ₀ = F x₀ := by
    simp [interpX_zero, expectPrefix_const]
  have hFT : FStar ≤ expectPrefix μ T (fun ξ ↦ F (interpX x₀ α ε β₂ ρ gradf T ξ)) ξ₀ := by
    rcases isBoundedMeasurable_interp_terms x₀ α hε hR hβ₀ hρ₀ hρ₁ hsmooth gradf hgradf_meas
      hgradf_bound T with ⟨hFT_bm, -, -, -, -⟩
    have h := expectPrefix_mono μ T (isBoundedMeasurable_const FStar) hFT_bm (fun ξ ↦ hF_lower
      (interpX x₀ α ε β₂ ρ gradf T ξ)) ξ₀
    rwa [expectPrefix_const] at h
  have hU_sum_le : (∑ t ∈ Finset.range T, expectPrefix μ T (fun ξ ↦ ‖interpU x₀ α ε β₂ ρ gradf (t +
      1) ξ‖ ^ 2) ξ₀) ≤ (d : ℝ) * B := by
    have hU_bm : ∀ t ∈ Finset.range T, IsBoundedMeasurable (fun ξ ↦ ‖interpU x₀ α ε β₂ ρ gradf (t +
      1) ξ‖ ^ 2) := fun t _ ↦ (isBoundedMeasurable_interp_terms x₀ α hε hR hβ₀ hρ₀ hρ₁ hsmooth gradf
      hgradf_meas hgradf_bound t).2.2.2.2
    rw [← expectPrefix_finset_sum μ T (Finset.range T) hU_bm ξ₀]
    have hpt_U : ∀ ξ : ℕ → Ξ, (∑ t ∈ Finset.range T, ‖interpU x₀ α ε β₂ ρ gradf (t + 1) ξ‖ ^ 2) ≤ (d
        : ℝ) * B := fun ξ ↦ by
        simp_rw [norm_interpU_sq_eq x₀ α hε hβ₀ hρ₀ hρ₁ gradf _ ξ]; rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun i _ ↦ sum_range_succ_eq_sum_Icc (fun t ↦ (interpGrad x₀ α
          ε β₂ ρ gradf t ξ i) ^ 2 / (ε + interpPsiBar x₀ α ε β₂ ρ gradf t ξ i)) T).trans_le ?_
        refine (Finset.sum_le_sum fun i _ ↦ hB_bound ξ i).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmono := expectPrefix_mono μ T (IsBoundedMeasurable.finset_sum (Finset.range T) hU_bm)
      (isBoundedMeasurable_const ((d : ℝ) * B)) hpt_U ξ₀
    rwa [expectPrefix_const] at hmono
  have hκ_le : κ * (∑ t ∈ Finset.range T, expectPrefix μ T (fun ξ ↦ ‖interpU x₀ α ε β₂ ρ gradf (t +
      1) ξ‖ ^ 2) ξ₀) ≤ α * (2 * R + α * L) * ((d : ℝ) * B) := by
    have h1 := mul_le_mul_of_nonneg_left hU_sum_le hκ_nonneg
    have h2 : κ ≤ α * (2 * R + α * L) := by
      dsimp [κ]; have : 0 ≤ α ^ 2 * L := by positivity
      linarith
    linarith [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (d : ℝ) * B)]
  have hcombined : c * (∑ t ∈ Finset.range T, expectPrefix μ T (fun ξ ↦ ‖gradF (interpX x₀ α ε β₂ ρ
    gradf t ξ)‖ ^ 2) ξ₀) ≤ (F x₀ - FStar) + α * (2 * R + α * L) * ((d : ℝ) * B) := by linarith
  have hdiv := div_le_div_of_nonneg_right hcombined (le_of_lt (mul_pos hc_pos hT_pos))
  have hlhs_eq : c * (∑ t ∈ Finset.range T, expectPrefix μ T (fun ξ ↦ ‖gradF (interpX x₀ α ε β₂ ρ
    gradf t ξ)‖ ^ 2) ξ₀) / (c * (T : ℝ)) = (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, expectPrefix μ T
    (fun ξ ↦ ‖gradF (interpX x₀ α ε β₂ ρ gradf t ξ)‖ ^ 2) ξ₀ := by field_simp
  have hrhs_eq : ((F x₀ - FStar) + α * (2 * R + α * L) * ((d : ℝ) * B)) / (c * (T : ℝ)) = 2 *
    R_tilde * Real.sqrt (ρ + (1 - ρ) * (T : ℝ)) * (F x₀ - FStar) / (α * (T : ℝ) * Real.sqrt (1 -
    β₂)) + 2 * R_tilde * Real.sqrt (ρ + (1 - ρ) * (T : ℝ)) * (d : ℝ) / (Real.sqrt (1 - β₂) * (T :
    ℝ)) * (2 * R + α * L) * B := by dsimp [c]; field_simp
  rwa [hlhs_eq, hrhs_eq] at hdiv
private theorem thm3_precise_master {d : ℕ} [MeasurableSpace Ξ] (μ : Measure Ξ)
    [IsProbabilityMeasure μ] (x₀ : EuclideanSpace ℝ (Fin d)) {α ε β₂ ρ R R_tilde L FStar : ℝ} (hα :
    0 < α) (hε : 0 < ε) (hR : 0 < R) (hR_tilde : 0 < R_tilde) (hβ₀ : 0 < β₂) (hβ₁ : β₂ < 1) (hρ₀ : 0
    ≤ ρ) (hρ₁ : ρ ≤ 1) {T : ℕ} (hT : 1 ≤ T) {F : EuclideanSpace ℝ (Fin d) → ℝ} {gradF :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hsmooth : TauCeti.HasLipschitzGrad L F
    gradF) (hF_lower : ∀ x : EuclideanSpace ℝ (Fin d), FStar ≤ F x) (gradf : Ξ → EuclideanSpace ℝ
    (Fin d) → EuclideanSpace ℝ (Fin d)) (hgradf_meas : ∀ i : Fin d, Measurable (fun p : Ξ × (Fin d →
    ℝ) ↦ gradf p.1 (toLp 2 p.2) i)) (hgradf_unbiased : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d),
    ∫ ω : Ξ, gradf ω x i ∂μ = gradF x i) (hgradf_bound : ∀ (ω : Ξ) (x : EuclideanSpace ℝ (Fin d)) (i
    : Fin d), |gradf ω x i| ≤ R) (hsq_eps : ∀ (ω : Ξ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d),
    (gradf ω x i) ^ 2 + ε * (1 - β₂) ≤ R_tilde ^ 2) (ξ₀ : ℕ → Ξ) : (1 / (T : ℝ)) * ∑ t ∈
    Finset.range T, expectPrefix μ T (fun ξ ↦ ‖gradF (interpX x₀ α ε β₂ ρ gradf t ξ)‖ ^ 2) ξ₀ ≤ 2 *
    R_tilde * Real.sqrt (ρ + (1 - ρ) * (T : ℝ)) * (F x₀ - FStar) / (α * (T : ℝ) * Real.sqrt (1 -
    β₂)) + 2 * R_tilde * Real.sqrt (ρ + (1 - ρ) * (T : ℝ)) * (d : ℝ) / (Real.sqrt (1 - β₂) * (T :
    ℝ)) * (2 * R + α * L) * (Real.log (1 + R ^ 2 * (ρ + (1 - ρ) * (T : ℝ)) / (ε * (1 - β₂))) + (T :
    ℝ) * posLog (ρ / β₂)) := by
  have h1β : 0 < 1 - β₂ := sub_pos.mpr hβ₁; have h1 : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ₁
  have h2 : 0 ≤ R ^ 2 * (ρ + (1 - ρ) * (T : ℝ)) / (ε * (1 - β₂)) := by positivity
  have hlog : 0 ≤ Real.log (1 + R ^ 2 * (ρ + (1 - ρ) * (T : ℝ)) / (ε * (1 - β₂))) := Real.log_nonneg
    (by linarith)
  have hpos := posLog_nonneg (ρ / β₂)
  refine interp_grad_sq_sum_le_of_u_sum_bound μ x₀ hα hε hR hR_tilde (le_of_lt hβ₀) hβ₁ hρ₀ hρ₁ hT
    hsmooth hF_lower gradf hgradf_meas hgradf_unbiased hgradf_bound hsq_eps (by positivity) (fun ξ i
    ↦ ?_) ξ₀
  exact thm3_lemma2 hε hβ₀ hβ₁ hρ₀ hρ₁ (fun j ↦ sq_nonneg _) (fun j ↦ interpGrad_sq_le x₀ α ε β₂ ρ
    gradf hgradf_bound j ξ i) T
/-- Repaired precise non-asymptotic convergence bound for the interpolated Adam–AVGrad optimizer
without momentum ($\beta_1 = 0$), valid unconditionally for all $\epsilon > 0$, $0 < \beta_2 < 1$,
$0 \le \rho \le 1$, and $T \ge 1$ with prefactor $R_\epsilon = \sqrt{R^2 + \epsilon(1 - \beta_2)}$.
-/
theorem thm3_precise_repaired {d : ℕ} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (x₀ : EuclideanSpace ℝ (Fin d)) {α ε β₂ ρ R L FStar : ℝ} (hα : 0 < α) (hε : 0 < ε) (hR : 0 < R)
    (hβ₀ : 0 < β₂) (hβ₁ : β₂ < 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {T : ℕ} (hT : 1 ≤ T) {F :
    EuclideanSpace ℝ (Fin d) → ℝ} {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF) (hF_lower : ∀ x : EuclideanSpace ℝ (Fin d), FStar
    ≤ F x) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hgradf_meas : ∀ i :
    Fin d, Measurable (fun p : Ξ × (Fin d → ℝ) ↦ gradf p.1 (toLp 2 p.2) i)) (hgradf_unbiased : ∀ (x
    : EuclideanSpace ℝ (Fin d)) (i : Fin d), ∫ ω : Ξ, gradf ω x i ∂μ = gradF x i) (hgradf_bound : ∀
    (ω : Ξ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d), |gradf ω x i| ≤ R) (ξ₀ : ℕ → Ξ) :
    let R_eps := Real.sqrt (R ^ 2 + ε * (1 - β₂)); (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
    expectPrefix μ T (fun ξ ↦ ‖gradF (interpX x₀ α ε β₂ ρ gradf t ξ)‖ ^ 2) ξ₀ ≤ 2 * R_eps *
    Real.sqrt (ρ + (1 - ρ) * (T : ℝ)) * (F x₀ - FStar) / (α * (T : ℝ) * Real.sqrt (1 - β₂)) + 2 *
    R_eps * Real.sqrt (ρ + (1 - ρ) * (T : ℝ)) * (d : ℝ) / (Real.sqrt (1 - β₂) * (T : ℝ)) * (2 * R +
    α * L) * (Real.log (1 + R ^ 2 * (ρ + (1 - ρ) * (T : ℝ)) / (ε * (1 - β₂))) + (T : ℝ) * posLog (ρ
    / β₂)) := by
  have h1β : 0 < 1 - β₂ := sub_pos.mpr hβ₁
  refine thm3_precise_master μ x₀ hα hε hR (Real.sqrt_pos.mpr (by positivity)) hβ₀ hβ₁ hρ₀ hρ₁ hT
    hsmooth hF_lower gradf hgradf_meas hgradf_unbiased hgradf_bound (fun ω x i ↦ ?_) ξ₀
  rw [Real.sq_sqrt (by positivity), ← sq_abs (gradf ω x i)]
  have hsq : |gradf ω x i| ^ 2 ≤ R ^ 2 := by
    rw [sq, sq]; exact mul_self_le_mul_self (abs_nonneg _) (hgradf_bound ω x i)
  linarith
/-- Literal-$R$ precise convergence bound for the interpolated Adam–AVGrad optimizer without
momentum under the strengthened gradient bound $(\mathrm{gradf}(\omega, x)_i)^2 + \epsilon(1 -
\beta_2) \le R^2$. -/
theorem thm3_precise_of_sq_add_eps_le {d : ℕ} [MeasurableSpace Ξ] (μ : Measure Ξ)
    [IsProbabilityMeasure μ] (x₀ : EuclideanSpace ℝ (Fin d)) {α ε β₂ ρ R L FStar : ℝ} (hα : 0 < α)
    (hε : 0 < ε) (hR : 0 < R) (hβ₀ : 0 < β₂) (hβ₁ : β₂ < 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {T : ℕ} (hT
    : 1 ≤ T) {F : EuclideanSpace ℝ (Fin d) → ℝ} {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ
    (Fin d)} (hsmooth : TauCeti.HasLipschitzGrad L F gradF) (hF_lower : ∀ x : EuclideanSpace ℝ (Fin
    d), FStar ≤ F x) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hgradf_meas
    : ∀ i : Fin d, Measurable (fun p : Ξ × (Fin d → ℝ) ↦ gradf p.1 (toLp 2 p.2) i)) (hgradf_unbiased
    : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d), ∫ ω : Ξ, gradf ω x i ∂μ = gradF x i) (hsq_eps :
    ∀ (ω : Ξ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d), (gradf ω x i) ^ 2 + ε * (1 - β₂) ≤ R ^ 2)
    (ξ₀ : ℕ → Ξ) : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, expectPrefix μ T (fun ξ ↦ ‖gradF (interpX
    x₀ α ε β₂ ρ gradf t ξ)‖ ^ 2) ξ₀ ≤ 2 * R * Real.sqrt (ρ + (1 - ρ) * (T : ℝ)) * (F x₀ - FStar) /
    (α * (T : ℝ) * Real.sqrt (1 - β₂)) + 2 * R * Real.sqrt (ρ + (1 - ρ) * (T : ℝ)) * (d : ℝ) /
    (Real.sqrt (1 - β₂) * (T : ℝ)) * (2 * R + α * L) * (Real.log (1 + R ^ 2 * (ρ + (1 - ρ) * (T :
    ℝ)) / (ε * (1 - β₂))) + (T : ℝ) * posLog (ρ / β₂)) := by
  have h1β : 0 < 1 - β₂ := sub_pos.mpr hβ₁
  refine thm3_precise_master μ x₀ hα hε hR hR hβ₀ hβ₁ hρ₀ hρ₁ hT hsmooth hF_lower gradf hgradf_meas
    hgradf_unbiased (fun ω x i ↦ ?_) hsq_eps ξ₀
  rw [← Real.sqrt_sq (le_of_lt hR), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [hsq_eps ω x i, mul_pos hε h1β])
/-- Scaling factor $E(\rho, \beta_2, T) = \frac{\sqrt{\rho + (1 - \rho) T}}{\sqrt{1 - \beta_2}}$
appearing in the main-text convergence bound for the interpolated Adam–AVGrad optimizer. -/
noncomputable def interpScaleE (ρ β₂ : ℝ) (T : ℕ) : ℝ := Real.sqrt (ρ + (1 - ρ) * (T : ℝ)) /
    Real.sqrt (1 - β₂)
/-- Defining formula for `interpScaleE`. -/
theorem interpScaleE_def (ρ β₂ : ℝ) (T : ℕ) : interpScaleE ρ β₂ T = Real.sqrt (ρ + (1 - ρ) * (T :
    ℝ)) / Real.sqrt (1 - β₂) := rfl
/-- For $\rho \le 1$, $0 \le \beta_2 < 1$, and $T \ge 1$, the scaling factor $E(\rho, \beta_2, T)$
is at least $1$. -/
theorem one_le_interpScaleE {ρ β₂ : ℝ} {T : ℕ} (hρ₁ : ρ ≤ 1) (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ < 1) (hT : 1 ≤
    T) : 1 ≤ interpScaleE ρ β₂ T := by
  rw [interpScaleE_def, one_le_div (Real.sqrt_pos.mpr (sub_pos.mpr hβ₁))]
  refine Real.sqrt_le_sqrt ?_
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have : 0 ≤ (1 - ρ) * ((T : ℝ) - 1) := mul_nonneg (sub_nonneg.mpr hρ₁) (by linarith); linarith
/-- Main-text convergence theorem for the interpolated Adam–AVGrad optimizer without momentum: there
exist nonnegative constants $C_1, C_2, C_3 \ge 0$ (independent of $T, \rho, \beta_2$) such that for
all $T \ge 1$, $0 \le \rho \le 1$, and $0 < \beta_2 < 1$, $$\frac{1}{T} \sum_{t=0}^{T-1}
\mathbb{E}[\|\nabla F(x_t)\|^2] \le E(\rho, \beta_2, T)\left(\frac{C_1}{T} + \frac{C_2 \ln E(\rho,
\beta_2, T)}{T} + C_3\,\mathrm{posLog}\left(\frac{\rho}{\beta_2}\right)\right).$$ -/
theorem thm3_interp_convergence {d : ℕ} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (x₀ : EuclideanSpace ℝ (Fin d)) {α ε R L FStar : ℝ} (hα : 0 < α) (hε : 0 < ε) (hR : 0 < R) {F :
    EuclideanSpace ℝ (Fin d) → ℝ} {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF) (hF_lower : ∀ x : EuclideanSpace ℝ (Fin d), FStar
    ≤ F x) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hgradf_meas : ∀ i :
    Fin d, Measurable (fun p : Ξ × (Fin d → ℝ) ↦ gradf p.1 (toLp 2 p.2) i)) (hgradf_unbiased : ∀ (x
    : EuclideanSpace ℝ (Fin d)) (i : Fin d), ∫ ω : Ξ, gradf ω x i ∂μ = gradF x i) (hgradf_bound : ∀
    (ω : Ξ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d), |gradf ω x i| ≤ R) : ∃ C₁ C₂ C₃ : ℝ, 0 ≤ C₁
    ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ ∀ (T : ℕ) (ρ β₂ : ℝ) (ξ₀ : ℕ → Ξ), 1 ≤ T → 0 ≤ ρ → ρ ≤ 1 → 0 < β₂ → β₂ < 1 →
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, expectPrefix μ T (fun ξ ↦ ‖gradF (interpX x₀ α ε β₂ ρ
    gradf t ξ)‖ ^ 2) ξ₀ ≤ interpScaleE ρ β₂ T * (C₁ / (T : ℝ) + C₂ * Real.log (interpScaleE ρ β₂ T)
    / (T : ℝ) + C₃ * posLog (ρ / β₂)) := by
  set R_max : ℝ := Real.sqrt (R ^ 2 + ε); set K : ℝ := 2 * R_max * (d : ℝ) * (2 * R + α * L)
  set C₁ : ℝ := 2 * R_max * (F x₀ - FStar) / α + K * Real.log (1 + R ^ 2 / ε)
  set C₂ : ℝ := 2 * K; set C₃ : ℝ := K; have hL : 0 ≤ L := hsmooth.nonneg
  have hF0_sub : 0 ≤ F x₀ - FStar := sub_nonneg.mpr (hF_lower x₀)
  have hR_max_pos : 0 < R_max := Real.sqrt_pos.mpr (by positivity)
  have hK_nonneg : 0 ≤ K := by dsimp [K]; positivity
  have hR2_eps_nonneg : 0 ≤ R ^ 2 / ε := by positivity
  have hlog_const_nonneg : 0 ≤ Real.log (1 + R ^ 2 / ε) := Real.log_nonneg (by linarith)
  refine ⟨C₁, C₂, C₃, by positivity, by positivity, hK_nonneg, ?_⟩
  intro T ρ β₂ ξ₀ hT hρ₀ hρ₁ hβ₀ hβ₁
  have hprec := thm3_precise_repaired μ x₀ hα hε hR hβ₀ hβ₁ hρ₀ hρ₁ hT hsmooth hF_lower gradf
    hgradf_meas hgradf_unbiased hgradf_bound ξ₀
  set R_eps : ℝ := Real.sqrt (R ^ 2 + ε * (1 - β₂))
  have hR_eps_le : R_eps ≤ R_max := by
    dsimp [R_eps, R_max]; refine Real.sqrt_le_sqrt ?_
    have : ε * (1 - β₂) ≤ ε * 1 := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hε); linarith
  set E : ℝ := interpScaleE ρ β₂ T
  have hE_ge_one : 1 ≤ E := one_le_interpScaleE hρ₁ (le_of_lt hβ₀) hβ₁ hT
  have hE_pos : 0 < E := lt_of_lt_of_le zero_lt_one hE_ge_one
  have h1β : 0 < 1 - β₂ := sub_pos.mpr hβ₁
  have hρT_pos : 0 < ρ + (1 - ρ) * (T : ℝ) := by
    have : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
    have : 0 ≤ (1 - ρ) * ((T : ℝ) - 1) := mul_nonneg (sub_nonneg.mpr hρ₁) (by linarith); linarith
  have hE_sq : E ^ 2 = (ρ + (1 - ρ) * (T : ℝ)) / (1 - β₂) := by
    dsimp [E, interpScaleE]
    rw [div_pow, Real.sq_sqrt (le_of_lt hρT_pos), Real.sq_sqrt (le_of_lt h1β)]
  have hlog_E : Real.log (1 + R ^ 2 * (ρ + (1 - ρ) * (T : ℝ)) / (ε * (1 - β₂))) ≤ Real.log (1 + R ^
      2 / ε) + 2 * Real.log E := by
    have hrew : 1 + R ^ 2 * (ρ + (1 - ρ) * (T : ℝ)) / (ε * (1 - β₂)) = 1 + (R ^ 2 / ε) * E ^ 2 := by
      rw [hE_sq]; field_simp
    rw [hrew]
    have hE2_ge_one : 1 ≤ E ^ 2 := by nlinarith
    have hlog_le := Real.log_le_log (by positivity) (by linarith : 1 + (R ^ 2 / ε) * E ^ 2 ≤ (1 + R
      ^ 2 / ε) * E ^ 2)
    rw [Real.log_mul (by positivity) (ne_of_gt (sq_pos_of_pos hE_pos)), Real.log_pow, Nat.cast_two]
      at hlog_le
    exact hlog_le
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprec_E : 2 * R_eps * Real.sqrt (ρ + (1 - ρ) * (T : ℝ)) * (F x₀ - FStar) / (α * (T : ℝ) *
      Real.sqrt (1 - β₂)) + 2 * R_eps * Real.sqrt (ρ + (1 - ρ) * (T : ℝ)) * (d : ℝ) / (Real.sqrt (1
      - β₂) * (T : ℝ)) * (2 * R + α * L) * (Real.log (1 + R ^ 2 * (ρ + (1 - ρ) * (T : ℝ)) / (ε * (1
      - β₂))) + (T : ℝ) * posLog (ρ / β₂)) = E * ((2 * R_eps * (F x₀ - FStar) / α) / (T : ℝ) + (2 *
      R_eps * (d : ℝ) * (2 * R + α * L)) * Real.log (1 + R ^ 2 * (ρ + (1 - ρ) * (T : ℝ)) / (ε * (1 -
      β₂))) / (T : ℝ) + (2 * R_eps * (d : ℝ) * (2 * R + α * L)) * posLog (ρ / β₂)) := by
    dsimp [E, interpScaleE]; field_simp; ring
  change _ ≤ _ at hprec; rw [hprec_E] at hprec
  refine hprec.trans (mul_le_mul_of_nonneg_left ?_ (le_of_lt hE_pos))
  have h1 : 2 * R_eps * (F x₀ - FStar) / α ≤ 2 * R_max * (F x₀ - FStar) / α :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hF0_sub) (le_of_lt hα)
  have h2 : 2 * R_eps * (d : ℝ) * (2 * R + α * L) ≤ K := by
    dsimp [K]; have : 0 ≤ (d : ℝ) * (2 * R + α * L) := by positivity
    nlinarith
  have harg_nonneg : 0 ≤ R ^ 2 * (ρ + (1 - ρ) * (T : ℝ)) / (ε * (1 - β₂)) := by positivity
  have h3 : (2 * R_eps * (d : ℝ) * (2 * R + α * L)) * Real.log (1 + R ^ 2 * (ρ + (1 - ρ) * (T : ℝ))
    / (ε * (1 - β₂))) ≤ K * (Real.log (1 + R ^ 2 / ε) + 2 * Real.log E) := mul_le_mul h2 hlog_E
    (Real.log_nonneg (by linarith)) hK_nonneg
  have h4 : (2 * R_eps * (d : ℝ) * (2 * R + α * L)) * posLog (ρ / β₂) ≤ C₃ * posLog (ρ / β₂) :=
    mul_le_mul_of_nonneg_right h2 (posLog_nonneg _)
  have h5 : (2 * R_eps * (F x₀ - FStar) / α) / (T : ℝ) + (2 * R_eps * (d : ℝ) * (2 * R + α * L)) *
      Real.log (1 + R ^ 2 * (ρ + (1 - ρ) * (T : ℝ)) / (ε * (1 - β₂))) / (T : ℝ) ≤ C₁ / (T : ℝ) + C₂
      * Real.log E / (T : ℝ) := by
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hT_pos)
    dsimp [C₁, C₂]; linarith
  linarith
private theorem thm1_avgrad_master {d : ℕ} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure
    μ] (x₀ : EuclideanSpace ℝ (Fin d)) {α ε β₂ R R_tilde L FStar : ℝ} (hα : 0 < α) (hε : 0 < ε) (hR
    : 0 < R) (hR_tilde : 0 < R_tilde) (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ < 1) {T : ℕ} (hT : 1 ≤ T) {F :
    EuclideanSpace ℝ (Fin d) → ℝ} {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF) (hF_lower : ∀ x : EuclideanSpace ℝ (Fin d), FStar
    ≤ F x) (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hgradf_meas : ∀ i :
    Fin d, Measurable (fun p : Ξ × (Fin d → ℝ) ↦ gradf p.1 (toLp 2 p.2) i)) (hgradf_unbiased : ∀ (x
    : EuclideanSpace ℝ (Fin d)) (i : Fin d), ∫ ω : Ξ, gradf ω x i ∂μ = gradF x i) (hgradf_bound : ∀
    (ω : Ξ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d), |gradf ω x i| ≤ R) (hsq_eps : ∀ (ω : Ξ) (x :
    EuclideanSpace ℝ (Fin d)) (i : Fin d), (gradf ω x i) ^ 2 + ε * (1 - β₂) ≤ R_tilde ^ 2) (ξ₀ : ℕ →
    Ξ) : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, expectPrefix μ T (fun ξ ↦ ‖gradF (interpX x₀ α ε β₂ 0
    gradf t ξ)‖ ^ 2) ξ₀ ≤ 2 * R_tilde * (F x₀ - FStar) / (α * Real.sqrt (T : ℝ) * Real.sqrt (1 -
    β₂)) + 2 * R_tilde * (d : ℝ) / (Real.sqrt (T : ℝ) * Real.sqrt (1 - β₂)) * (2 * R + α * L) *
    Real.log (1 + R ^ 2 * (T : ℝ) / ((1 - β₂) * ε)) := by
  have h1β : 0 < 1 - β₂ := sub_pos.mpr hβ₁
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have harg_nonneg : 0 ≤ R ^ 2 * (T : ℝ) / ((1 - β₂) * ε) := by positivity
  have hB_nonneg : 0 ≤ Real.log (1 + R ^ 2 * (T : ℝ) / ((1 - β₂) * ε)) := Real.log_nonneg (by
    linarith)
  have hmaster := interp_grad_sq_sum_le_of_u_sum_bound μ x₀ hα hε hR hR_tilde hβ₀ hβ₁ le_rfl
    zero_le_one hT hsmooth hF_lower gradf hgradf_meas hgradf_unbiased hgradf_bound hsq_eps hB_nonneg
    (fun ξ i ↦ ?_) ξ₀
  · have hsqrt_T : Real.sqrt (0 + (1 - 0) * (T : ℝ)) = Real.sqrt (T : ℝ) := by ring_nf
    rw [hsqrt_T] at hmaster
    have hT_sq : (T : ℝ) = Real.sqrt (T : ℝ) ^ 2 := (Real.sq_sqrt (le_of_lt hT_pos)).symm
    refine hmaster.trans_eq ?_
    set Llog := Real.log (1 + R ^ 2 * (T : ℝ) / ((1 - β₂) * ε))
    set s1β := Real.sqrt (1 - β₂); set sT := Real.sqrt (T : ℝ)
    have hsT_pos : 0 < sT := Real.sqrt_pos.mpr hT_pos
    have hs1β_pos : 0 < s1β := Real.sqrt_pos.mpr h1β; rw [hT_sq]; field_simp
  · simp_rw [interpPsiBar_def, interpNormSeq_zero_left, mul_comm (1 - β₂) ε]
    exact sum_div_add_cumEmaSum_le_log hε hβ₀ hβ₁ (fun j ↦ sq_nonneg _) (fun j ↦ interpGrad_sq_le x₀
      α ε β₂ 0 gradf hgradf_bound j ξ i) T
/-- Repaired non-asymptotic convergence bound for pure AVGrad without momentum ($\rho = 0$, $\beta_1
= 0$), valid for all $0 \le \beta_2 < 1$ (including $\beta_2 = 0$), $\epsilon > 0$, and $T \ge 1$
with prefactor $R_\epsilon = \sqrt{R^2 + \epsilon(1 - \beta_2)}$. -/
theorem thm1_avgrad_no_momentum_repaired {d : ℕ} [MeasurableSpace Ξ] (μ : Measure Ξ)
    [IsProbabilityMeasure μ] (x₀ : EuclideanSpace ℝ (Fin d)) {α ε β₂ R L FStar : ℝ} (hα : 0 < α) (hε
    : 0 < ε) (hR : 0 < R) (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ < 1) {T : ℕ} (hT : 1 ≤ T) {F : EuclideanSpace ℝ
    (Fin d) → ℝ} {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hsmooth :
    TauCeti.HasLipschitzGrad L F gradF) (hF_lower : ∀ x : EuclideanSpace ℝ (Fin d), FStar ≤ F x)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hgradf_meas : ∀ i : Fin d,
    Measurable (fun p : Ξ × (Fin d → ℝ) ↦ gradf p.1 (toLp 2 p.2) i)) (hgradf_unbiased : ∀ (x :
    EuclideanSpace ℝ (Fin d)) (i : Fin d), ∫ ω : Ξ, gradf ω x i ∂μ = gradF x i) (hgradf_bound : ∀ (ω
    : Ξ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d), |gradf ω x i| ≤ R) (ξ₀ : ℕ → Ξ) :
    let R_eps := Real.sqrt (R ^ 2 + ε * (1 - β₂)); (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
    expectPrefix μ T (fun ξ ↦ ‖gradF (interpX x₀ α ε β₂ 0 gradf t ξ)‖ ^ 2) ξ₀ ≤ 2 * R_eps * (F x₀ -
    FStar) / (α * Real.sqrt (T : ℝ) * Real.sqrt (1 - β₂)) + 2 * R_eps * (d : ℝ) / (Real.sqrt (T : ℝ)
    * Real.sqrt (1 - β₂)) * (2 * R + α * L) * Real.log (1 + R ^ 2 * (T : ℝ) / ((1 - β₂) * ε)) := by
  have h1β : 0 < 1 - β₂ := sub_pos.mpr hβ₁
  refine thm1_avgrad_master μ x₀ hα hε hR (Real.sqrt_pos.mpr (by positivity)) hβ₀ hβ₁ hT hsmooth
    hF_lower gradf hgradf_meas hgradf_unbiased hgradf_bound (fun ω x i ↦ ?_) ξ₀
  rw [Real.sq_sqrt (by positivity), ← sq_abs (gradf ω x i)]
  have hsq : |gradf ω x i| ^ 2 ≤ R ^ 2 := by
    rw [sq, sq]; exact mul_self_le_mul_self (abs_nonneg _) (hgradf_bound ω x i)
  linarith
/-- Literal-$R$ convergence bound for pure AVGrad without momentum ($\rho = 0$, $0 \le \beta_2 < 1$)
under the strengthened gradient bound $(\mathrm{gradf}(\omega, x)_i)^2 + \epsilon(1 - \beta_2) \le
R^2$. -/
theorem thm1_avgrad_no_momentum_of_sq_add_eps_le {d : ℕ} [MeasurableSpace Ξ] (μ : Measure Ξ)
    [IsProbabilityMeasure μ] (x₀ : EuclideanSpace ℝ (Fin d)) {α ε β₂ R L FStar : ℝ} (hα : 0 < α) (hε
    : 0 < ε) (hR : 0 < R) (hβ₀ : 0 ≤ β₂) (hβ₁ : β₂ < 1) {T : ℕ} (hT : 1 ≤ T) {F : EuclideanSpace ℝ
    (Fin d) → ℝ} {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hsmooth :
    TauCeti.HasLipschitzGrad L F gradF) (hF_lower : ∀ x : EuclideanSpace ℝ (Fin d), FStar ≤ F x)
    (gradf : Ξ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hgradf_meas : ∀ i : Fin d,
    Measurable (fun p : Ξ × (Fin d → ℝ) ↦ gradf p.1 (toLp 2 p.2) i)) (hgradf_unbiased : ∀ (x :
    EuclideanSpace ℝ (Fin d)) (i : Fin d), ∫ ω : Ξ, gradf ω x i ∂μ = gradF x i) (hsq_eps : ∀ (ω : Ξ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d), (gradf ω x i) ^ 2 + ε * (1 - β₂) ≤ R ^ 2) (ξ₀ : ℕ →
    Ξ) : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, expectPrefix μ T (fun ξ ↦ ‖gradF (interpX x₀ α ε β₂ 0
    gradf t ξ)‖ ^ 2) ξ₀ ≤ 2 * R * (F x₀ - FStar) / (α * Real.sqrt (T : ℝ) * Real.sqrt (1 - β₂)) + 2
    * R * (d : ℝ) / (Real.sqrt (T : ℝ) * Real.sqrt (1 - β₂)) * (2 * R + α * L) * Real.log (1 + R ^ 2
    * (T : ℝ) / ((1 - β₂) * ε)) := by
  have h1β : 0 < 1 - β₂ := sub_pos.mpr hβ₁
  refine thm1_avgrad_master μ x₀ hα hε hR hR hβ₀ hβ₁ hT hsmooth hF_lower gradf hgradf_meas
    hgradf_unbiased (fun ω x i ↦ ?_) hsq_eps ξ₀
  rw [← Real.sqrt_sq (le_of_lt hR), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [hsq_eps ω x i, mul_pos hε h1β])
/-! ### Smooth $1$-Dimensional Counterexample to the Unadjusted Prefactor $R$ -/
private noncomputable def ceF (x : EuclideanSpace ℝ (Fin 1)) : ℝ := 1 - Real.cos (x 0)
private noncomputable def ceGradF (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := toLp
    2 (fun _ ↦ Real.sin (x 0))
private theorem norm_fin_one (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
private theorem norm_sq_fin_one (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ ^ 2 = (v 0) ^ 2 := by
  rw [norm_fin_one, sq_abs]
private theorem hasLipschitzGrad_ceF : TauCeti.HasLipschitzGrad 1 ceF ceGradF := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · set e₀ : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 (0 : Fin 1) (1 : ℝ)
    have he₀ : ∀ y : EuclideanSpace ℝ (Fin 1), innerSL ℝ e₀ y = y 0 := fun y ↦ by
      simp [e₀, PiLp.inner_apply]
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) (innerSL ℝ e₀) x := by
      have h := (innerSL ℝ e₀).hasFDerivAt (x := x)
      rwa [show ⇑(innerSL ℝ e₀) = fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 from funext he₀] at h
    have htrig : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos s) (Real.sin (x 0)) (x 0) := by
      simpa using (Real.hasDerivAt_cos (x 0)).const_sub 1
    refine (htrig.comp_hasFDerivAt x hproj).congr_fderiv ?_
    ext v; simp [ceGradF, e₀, PiLp.inner_apply, mul_comm]
  · rw [one_mul, norm_fin_one, norm_fin_one]; change |Real.sin (x 0) - Real.sin (y 0)| ≤ |x 0 - y 0|
    rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |Real.sin ((x 0 - y 0) / 2)| ≤ |(x 0 - y 0) / 2| := Real.abs_sin_le_abs
    have h2 : |Real.cos ((x 0 + y 0) / 2)| ≤ 1 := Real.abs_cos_le_one _
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    nlinarith [abs_nonneg (Real.sin ((x 0 - y 0) / 2))]
/-- Concrete $1$-dimensional smooth non-convex counterexample showing that when the stabilization
constant $\epsilon > 0$ is large relative to $R^2 / (1 - \beta_2)$, with strict $0 < \beta_2 < 1$
and for every interpolation weight $\rho \in [0, \beta_2]$ simultaneously, the unadjusted prefactor
$R$ underestimates both the initial and first-step squared gradient norms, justifying the repaired
prefactor $R_\epsilon = \sqrt{R^2 + \epsilon(1 - \beta_2)}$. -/
theorem exists_thm1_thm3_large_eps_counterexample : ∃ (F : EuclideanSpace ℝ (Fin 1) → ℝ) (gradF :
    EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (x₀ : EuclideanSpace ℝ (Fin 1)) (FStar L R
    α β₂ ε : ℝ), 0 < α ∧ 0 < ε ∧ 0 < R ∧ 0 < β₂ ∧ β₂ < 1 ∧ TauCeti.HasLipschitzGrad L F gradF ∧
    (∀ x, FStar ≤ F x) ∧ (∀ x i, |gradF x i| ≤ R) ∧ (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ β₂ →
      2 * R * Real.sqrt (ρ + (1 - ρ) * (1 : ℝ)) * (F x₀ - FStar) / (α * (1 : ℝ) *
        Real.sqrt (1 - β₂)) + 2 * R * Real.sqrt (ρ + (1 - ρ) * (1 : ℝ)) * (1 : ℝ) /
        (Real.sqrt (1 - β₂) * (1 : ℝ)) * (2 * R + α * L) * (Real.log (1 + R ^ 2 *
        (ρ + (1 - ρ) * (1 : ℝ)) / (ε * (1 - β₂))) + (1 : ℝ) * posLog (ρ / β₂)) <
        ‖gradF (interpX (Ξ := Unit) x₀ α ε β₂ ρ (fun _ ↦ gradF) 1 (fun _ ↦ ()))‖ ^ 2 ∧
      ‖gradF (interpX (Ξ := Unit) x₀ α ε β₂ ρ (fun _ ↦ gradF) 1 (fun _ ↦ ()))‖ ^ 2 <
        ‖gradF (interpX (Ξ := Unit) x₀ α ε β₂ ρ (fun _ ↦ gradF) 0 (fun _ ↦ ()))‖ ^ 2) := by
  set x₀ : EuclideanSpace ℝ (Fin 1) := toLp 2 (fun _ ↦ Real.pi / 2)
  refine ⟨ceF, ceGradF, x₀, 0, 1, 1, 16, 3 / 4, 1600, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hasLipschitzGrad_ceF, fun x ↦ sub_nonneg.mpr (Real.cos_le_one (x 0)),
    fun x _ ↦ Real.abs_sin_le_one (x 0), fun ρ hρ₀ hρ_le ↦ ?_⟩
  have hx1 : interpX (Ξ := Unit) x₀ 16 1600 (3 / 4) ρ (fun _ ↦ ceGradF) 1 (fun _ ↦ ()) 0 =
      Real.pi / 2 - 16 / Real.sqrt 1601 := by
    rw [interpX_succ]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, interpX_zero,
      interpU_apply]
    have hpsi : interpPsiBar (Ξ := Unit) x₀ 16 1600 (3 / 4) ρ (fun _ ↦ ceGradF) 1 (fun _ ↦ ()) 0 =
        1 := by
      rw [interpPsiBar_def, interpNormSeq_def, cumEmaSum_def, Finset.Icc_self, Finset.sum_singleton,
        emaSum_def, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul,
        interpGrad_succ, interpX_zero]; dsimp [ceGradF, x₀]; rw [Real.sin_pi_div_two]; ring
    rw [hpsi, interpGrad_succ, interpX_zero]; dsimp [ceGradF, x₀]
    rw [Real.sin_pi_div_two]; norm_num; ring
  have hnorm_x1 : ‖ceGradF (interpX (Ξ := Unit) x₀ 16 1600 (3 / 4) ρ (fun _ ↦ ceGradF) 1
      (fun _ ↦ ()))‖ ^ 2 = (Real.cos (16 / Real.sqrt 1601)) ^ 2 := by
    rw [norm_sq_fin_one]; dsimp [ceGradF]; rw [hx1, Real.sin_pi_div_two_sub]
  constructor
  · have hFx0 : ceF x₀ = 1 := by dsimp [ceF, x₀]; rw [Real.cos_pi_div_two, sub_zero]
    have hρ1 : ρ + (1 - ρ) * (1 : ℝ) = 1 := by ring
    have hs1β : Real.sqrt (1 - (3 / 4 : ℝ)) = 1 / 2 := by
      rw [show (1 - (3 / 4 : ℝ)) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hpos_rho : posLog (ρ / (3 / 4 : ℝ)) = 0 :=
      posLog_of_le_one (by positivity) ((div_le_one (by norm_num)).mpr hρ_le)
    have hcos_ge : (1473 : ℝ) / 1601 ≤ Real.cos (16 / Real.sqrt 1601) := by
      have h := Real.one_sub_sq_div_two_le_cos (x := 16 / Real.sqrt 1601)
      rw [div_pow, Real.sq_sqrt (by norm_num)] at h; linarith
    have hcos_sq_ge : (1473 / 1601 : ℝ) ^ 2 ≤ (Real.cos (16 / Real.sqrt 1601)) ^ 2 := by
      rw [sq, sq]; exact mul_self_le_mul_self (by norm_num) hcos_ge
    have hlog_le : Real.log (1 + 1 ^ 2 * 1 / (1600 * (1 - (3 / 4 : ℝ)))) ≤ 1 / 400 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 400)
      ring_nf at h ⊢; linarith
    rw [hFx0, hρ1, Real.sqrt_one, hs1β, hpos_rho, hnorm_x1]; norm_num; linarith
  · have hx0 : ‖ceGradF (interpX (Ξ := Unit) x₀ 16 1600 (3 / 4) ρ (fun _ ↦ ceGradF) 0
        (fun _ ↦ ()))‖ ^ 2 = 1 := by
      rw [interpX_zero, norm_sq_fin_one]; dsimp [ceGradF, x₀]; rw [Real.sin_pi_div_two, one_pow]
    rw [hx0, hnorm_x1]
    have hsqrt1601 : (40 : ℝ) < Real.sqrt 1601 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 40)]; exact Real.sqrt_lt_sqrt (by norm_num)
        (by norm_num)
    have hstep_lt : 16 / Real.sqrt 1601 < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hsin_pos : 0 < Real.sin (16 / Real.sqrt 1601) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.two_le_pi])
    have hcs := Real.sin_sq_add_cos_sq (16 / Real.sqrt 1601); nlinarith [sq_pos_of_pos hsin_pos]
end Papers.arxiv_2401_08893
end
