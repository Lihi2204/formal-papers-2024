module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Stettner, "Stability of long run
   functionals with respect to stationary Markov controls", arXiv:2412.00587,
   https://arxiv.org/abs/2412.00587. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_2412_00587.Defs
public import Papers.arxiv_2412_00587.TotalVariation

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# Counterexamples to Discrepant Intermediate Claims in `arXiv:2412.00587`

Constructs three self-contained counterexamples on canonical carriers illustrating statement
discrepancies in Lukasz Stettner, *Stability of long run functionals with respect to stationary
Markov controls* (`arXiv:2412.00587`):

1. **Pointwise-only convergence in Lemma 1 (`main.tex` lines 141–159)**:
   On the compact metric state and action spaces `E = U = [0, 1]`, we construct a Feller
   controlled Markov kernel `P^a(x, ·) = (1/2) δ_0 + (1/2) δ_a` satisfying `(UE)` with `Δ = 1/2`.
   Hence EVERY continuous (indeed every measurable) control `v : E → U` has a unique invariant
   probability measure `π^v`. For the constant limit control `u ≡ 0` (`π^u = δ_0`) and continuous
   tent controls `u_n(x) = max 0 (1 - (n + 2) |x - 1/(n + 3)|)` converging pointwise `u_n(x) → 0`
   everywhere on `[0, 1]`, the unique invariant measures
   `π^{u_n} = (4/7) δ_0 + (2/7) δ_{1/(n+3)} + (1/7) δ_1` form a tight family, yet
   `∫ f dπ^{u_n} → 1/7 ≠ 0 = ∫ f dπ^u` for `f(x) = x`.
2. **Single-step span bound and contraction in Theorem 2 under `(ME)` with `m ≥ 2`
   (`main.tex` lines 275–280)**:
   On `E = Bool`, `U = Unit` with `f ≡ 0`, `α = 1`, we construct a controlled Markov kernel
   satisfying `(UE)` with `Δ = 1/2` and `(ME)` with `m = 2`, `K = 2` whose single-step
   risk-sensitive Bellman operator `Ψ^{u, 1}` maps `g_M(b) = (if b then 0 else M)` to functions
   of span norm `≥ M - log 2` and satisfies `spanNorm (Ψ^{u, 1} g_{M+1} - Ψ^{u, 1} g_M) → 1`
   while `spanNorm (g_{M+1} - g_M) = 1`, refuting both a `u`-independent uniform single-step span
   bound and single-step global span contractivity when `m = 2`.
3. **Domain of initial states `x ∈ R` vs. `x ∈ E` in Proposition 5 (`main.tex` lines 455–459)**:
   On `E = ℕ` (`PolishSpace ℕ`) and `U = [0, 1]` (`CompactSpace U`, `Nontrivial U`) with concentric
   open balls `R = Metric.ball (0 : ℕ) (1 / 2) = {0}` and
   `R₁ = Metric.ball (0 : ℕ) (3 / 2) = {0, 1}`, we construct a Markov kernel `P` satisfying `(EC)`
   (`M₂ = 4`), `(ER)` (`Δ_R = 0`), and almost surely finite (and integrable) return times
   everywhere, together with continuous controls `u_n ≡ 1 / (n + 2) → 0 ≡ u` satisfying `(m1)`.
   Yet at `x₀ = 3 ∉ R` with `f_n = f ≡ 1`, `E_3^{u_n}[∑_{i < τ_R} 1] = E_3^{u_n}[τ_R] = 2` for
   every `n`, while `E_3^u[∑_{i < τ_R} 1] = E_3^u[τ_R] = 1`, refuting unrestricted `x ∈ E`
   convergence.

## Main declarations

* `Papers.arxiv_2412_00587.fellerCounterexampleKernel`,
  `Papers.arxiv_2412_00587.fellerLimitControl`,
  `Papers.arxiv_2412_00587.fellerApproxControl`,
  `Papers.arxiv_2412_00587.fellerInvariantMeasure`: Feller kernel, controls, and unique
  invariant measures for Lemma 1.
* `Papers.arxiv_2412_00587.feller_pointwise_convergence_counterexample`: full refutation of
  weak convergence of invariant measures under pointwise-only convergence of continuous controls.
* `Papers.arxiv_2412_00587.twoStepMinorizationKernel`,
  `Papers.arxiv_2412_00587.twoStepMinorization_unbounded_single_step_span`: refutation of the
  single-step uniform span bound and global contractivity in Theorem 2 when `m = 2`.
* `Papers.arxiv_2412_00587.prop5InnerBall`, `Papers.arxiv_2412_00587.prop5OuterBall`,
  `Papers.arxiv_2412_00587.prop5CounterexampleKernel`,
  `Papers.arxiv_2412_00587.prop5ApproxControl`,
  `Papers.arxiv_2412_00587.prop5LimitControl`,
  `Papers.arxiv_2412_00587.prop5_out_of_R_counterexample`: concentric open balls, kernel,
  controls, and refutation of Proposition 5 at `x₀ = 3 ∉ R`.

## Source correspondence

`main.tex` (`arXiv:2412.00587`):
* Section 1, Lemma 1 (lines 141–159): `feller_pointwise_convergence_counterexample`.
* Section 3, Theorem 2 (lines 275–280): `twoStepMinorization_unbounded_single_step_span`.
* Section 4, Proposition 5 (lines 455–459): `prop5_out_of_R_counterexample`.

## Formalization Notes

Documents all three discrepancies in `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_00587

/-! ### Private Convex-Combination Kernel Builder -/

section ConvexKernel

private def convexKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (w : α → ℝ≥0∞) (hw : Measurable w) (κ₁ κ₂ : Kernel α β) : Kernel α β where
  toFun a := (1 - w a) • κ₁ a + w a • κ₂ a
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((measurable_const.sub hw).mul (κ₁.measurable_coe hs)).add
      (hw.mul (κ₂.measurable_coe hs))

private lemma convexKernel_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (w : α → ℝ≥0∞) (hw : Measurable w) (κ₁ κ₂ : Kernel α β) (a : α) :
    convexKernel w hw κ₁ κ₂ a = (1 - w a) • κ₁ a + w a • κ₂ a :=
  rfl

private lemma isMarkovKernel_convexKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {w : α → ℝ≥0∞} (hw : Measurable w) (hw₁ : ∀ a, w a ≤ 1)
    (κ₁ κ₂ : Kernel α β) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    IsMarkovKernel (convexKernel w hw κ₁ κ₂) where
  isProbabilityMeasure a := ⟨by
    rw [convexKernel_apply, add_apply, smul_apply, smul_apply,
      measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    exact tsub_add_cancel_of_le (hw₁ a)⟩

end ConvexKernel

/-! ### Counterexample 1: Pointwise-Only Convergence in Lemma 1 (`main.tex` lines 141–159) -/

section Lemma1Counterexample

/-- Left endpoint `0` of the unit interval `[0, 1]`. -/
def zeroIcc : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩

/-- Right endpoint `1` of the unit interval `[0, 1]`. -/
def oneIcc : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩

/-- Controlled Markov kernel `P^a(x, ·) = (1/2) δ_0 + (1/2) δ_a` on `E = U = [0, 1]`. -/
def fellerCounterexampleKernel :
    Kernel (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
  convexKernel
    (fun _ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ ENNReal.ofReal (1 / 2))
    measurable_const
    (Kernel.deterministic (fun _ ↦ zeroIcc) measurable_const)
    (Kernel.deterministic Prod.snd measurable_snd)

instance instIsMarkovKernelFellerCounterexampleKernel :
    IsMarkovKernel fellerCounterexampleKernel :=
  isMarkovKernel_convexKernel _ (fun _ ↦ ENNReal.ofReal_le_one.mpr (by norm_num)) _ _

theorem fellerCounterexampleKernel_apply (x a : Set.Icc (0 : ℝ) 1) :
    fellerCounterexampleKernel (x, a) =
      ENNReal.ofReal (1 / 2) • Measure.dirac zeroIcc +
        ENNReal.ofReal (1 / 2) • Measure.dirac a := by
  have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  rw [fellerCounterexampleKernel, convexKernel_apply, Kernel.deterministic_apply,
    Kernel.deterministic_apply, hsub]

/-- Explicit expectation formula `(x, a) ↦ ∫ f(y) P^a(x, dy)` for any real-valued `f`. -/
theorem integral_fellerCounterexampleKernel (f : Set.Icc (0 : ℝ) 1 → ℝ)
    (x a : Set.Icc (0 : ℝ) 1) :
    ∫ y, f y ∂(fellerCounterexampleKernel (x, a)) =
      (1 / 2 : ℝ) * f zeroIcc + (1 / 2 : ℝ) * f a := by
  have hint₁ : Integrable f (ENNReal.ofReal (1 / 2) • Measure.dirac zeroIcc) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint₂ : Integrable f (ENNReal.ofReal (1 / 2) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [fellerCounterexampleKernel_apply, integral_add_measure hint₁ hint₂,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul]

/-- Feller property: `(x, a) ↦ ∫ f(y) P^a(x, dy)` is continuous for every continuous `f`. -/
theorem continuous_integral_fellerCounterexampleKernel {f : Set.Icc (0 : ℝ) 1 → ℝ}
    (hf : Continuous f) :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
      ∫ y, f y ∂(fellerCounterexampleKernel p)) := by
  have heq : (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
      ∫ y, f y ∂(fellerCounterexampleKernel p)) =
      fun p ↦ (1 / 2 : ℝ) * f zeroIcc + (1 / 2 : ℝ) * f p.2 := by
    ext ⟨x, a⟩
    exact integral_fellerCounterexampleKernel f x a
  rw [heq]
  fun_prop

/-- `fellerCounterexampleKernel` satisfies `(UE)` with `Δ = 1 / 2 < 1`, so every measurable (in
particular every continuous) control has a unique invariant probability measure. -/
theorem uniformErgodic_fellerCounterexampleKernel :
    UniformErgodicKernel fellerCounterexampleKernel (1 / 2) := by
  refine uniformErgodicKernel_iff.mpr ⟨by norm_num, by norm_num, fun x x' a a' B _ ↦ ?_⟩
  simp only [constControlKernel_apply, Measure.real, fellerCounterexampleKernel_apply,
    add_apply, smul_apply, smul_eq_mul]
  by_cases h0 : zeroIcc ∈ B <;> by_cases ha : a ∈ B <;> by_cases ha' : a' ∈ B <;>
    simp [Measure.dirac_apply, h0, ha, ha', ENNReal.toReal_add]

/-- Unique invariant probability measure `π^v` on `[0, 1]` for any control `v : [0, 1] → [0, 1]`
(`0` if `v` is non-measurable). -/
def fellerInvariantMeasure (v : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) :
    Measure (Set.Icc (0 : ℝ) 1) :=
  @dite _ (Measurable v) (Classical.propDecidable _)
    (fun hv ↦ invariantMeasureUE fellerCounterexampleKernel v hv
      uniformErgodic_fellerCounterexampleKernel)
    (fun _ ↦ 0)

theorem fellerInvariantMeasure_eq_invariantMeasureUE
    {v : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1} (hv : Measurable v) :
    fellerInvariantMeasure v =
      invariantMeasureUE fellerCounterexampleKernel v hv
        uniformErgodic_fellerCounterexampleKernel := by
  dsimp only [fellerInvariantMeasure]
  split_ifs
  rfl

theorem isProbabilityMeasure_fellerInvariantMeasure
    {v : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1} (hv : Measurable v) :
    IsProbabilityMeasure (fellerInvariantMeasure v) := by
  rw [fellerInvariantMeasure_eq_invariantMeasureUE hv]
  infer_instance

theorem invariant_fellerInvariantMeasure
    {v : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1} (hv : Measurable v) :
    (controlledKernel fellerCounterexampleKernel v hv).Invariant (fellerInvariantMeasure v) := by
  rw [fellerInvariantMeasure_eq_invariantMeasureUE hv]
  exact invariant_invariantMeasureUE fellerCounterexampleKernel v hv
    uniformErgodic_fellerCounterexampleKernel

theorem unique_invariant_fellerInvariantMeasure
    {v : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1} (hv : Measurable v)
    (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ]
    (hinv : (controlledKernel fellerCounterexampleKernel v hv).Invariant μ) :
    μ = fellerInvariantMeasure v := by
  rw [fellerInvariantMeasure_eq_invariantMeasureUE hv]
  exact unique_invariantMeasureUE fellerCounterexampleKernel v hv
    uniformErgodic_fellerCounterexampleKernel hinv

/-- Constant zero limit control `u(x) = 0` on `[0, 1]`. -/
def fellerLimitControl (_ : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  zeroIcc

theorem continuous_fellerLimitControl : Continuous fellerLimitControl :=
  continuous_const

theorem fellerInvariantMeasure_limit :
    fellerInvariantMeasure fellerLimitControl = Measure.dirac zeroIcc := by
  have hinv : (controlledKernel fellerCounterexampleKernel fellerLimitControl
      continuous_fellerLimitControl.measurable).Invariant (Measure.dirac zeroIcc) := by
    change (⇑(controlledKernel fellerCounterexampleKernel fellerLimitControl
        continuous_fellerLimitControl.measurable) ∘ₘ Measure.dirac zeroIcc) =
      Measure.dirac zeroIcc
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_dirac' _ (Kernel.measurable_coe _ hs), controlledKernel_apply,
      fellerCounterexampleKernel_apply]
    by_cases h0 : zeroIcc ∈ s <;>
      simp [fellerLimitControl, h0, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hs, ENNReal.inv_two_add_inv_two]
  exact (unique_invariant_fellerInvariantMeasure continuous_fellerLimitControl.measurable
    (Measure.dirac zeroIcc) hinv).symm

/-- Moving peak `p_n = 1 / (n + 3)` in `[0, 1]`. -/
def fellerPeakPoint (n : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨1 / ((n : ℝ) + 3), ⟨by positivity, by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_le_one_of_le₀ hn (by positivity)⟩⟩

/-- Continuous tent control `u_n(x) = max 0 (1 - (n + 2) * |x - 1/(n + 3)|)` on `[0, 1]`. -/
def fellerApproxControl (n : ℕ) (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (1 - ((n : ℝ) + 2) * |x.1 - (fellerPeakPoint n).1|),
    ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩⟩

theorem continuous_fellerApproxControl (n : ℕ) : Continuous (fellerApproxControl n) := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

theorem fellerApproxControl_zero (n : ℕ) :
    fellerApproxControl n zeroIcc = fellerPeakPoint n := by
  ext
  have hnpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hval : 1 - ((n : ℝ) + 2) * |zeroIcc.1 - (fellerPeakPoint n).1| =
      1 / ((n : ℝ) + 3) := by
    simp only [zeroIcc, fellerPeakPoint, zero_sub, abs_neg,
      abs_of_pos (one_div_pos.mpr hnpos)]
    field_simp [hnpos.ne']
    ring
  dsimp only [fellerApproxControl]
  rw [hval]
  exact max_eq_right (by positivity)

theorem fellerApproxControl_peak (n : ℕ) :
    fellerApproxControl n (fellerPeakPoint n) = oneIcc := by
  ext
  simp [fellerApproxControl, oneIcc]

theorem fellerApproxControl_one (n : ℕ) :
    fellerApproxControl n oneIcc = zeroIcc := by
  ext
  have hnpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hdiff : 0 ≤ (1 : ℝ) - 1 / ((n : ℝ) + 3) := by
    have hle : (1 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : 1 / ((n : ℝ) + 3) ≤ 1 := div_le_one_of_le₀ hle hnpos.le
    linarith
  have hle0 : 1 - ((n : ℝ) + 2) * |oneIcc.1 - (fellerPeakPoint n).1| ≤ 0 := by
    simp only [oneIcc, fellerPeakPoint, abs_of_nonneg hdiff]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [sub_nonpos]
    have halg : ((n : ℝ) + 2) * (1 - 1 / ((n : ℝ) + 3)) =
        ((n : ℝ) + 2) ^ 2 / ((n : ℝ) + 3) := by
      field_simp [hnpos.ne']; ring
    rw [halg, one_le_div hnpos]
    nlinarith
  simp [fellerApproxControl, zeroIcc, hle0]

/-- Pointwise convergence `u_n(x) → u(x)` for every `x ∈ [0, 1]`. -/
theorem tendsto_fellerApproxControl_pointwise (x : Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n ↦ fellerApproxControl n x) atTop (𝓝 (fellerLimitControl x)) := by
  rw [tendsto_subtype_rng]
  by_cases hx0 : x.1 = 0
  · have hx_eq : x = zeroIcc := Subtype.ext hx0
    have hval : (fun n : ℕ ↦ (fellerApproxControl n x).1) =
        fun n : ℕ ↦ 1 / ((n : ℝ) + 3) := funext fun n ↦ by
      rw [hx_eq, fellerApproxControl_zero]; rfl
    rw [hval]
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop)
  · have hxpos : 0 < x.1 := lt_of_le_of_ne x.2.1 (Ne.symm hx0)
    have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) + 3) atTop atTop :=
      tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop
    have h1 : ∀ᶠ n : ℕ in atTop, 2 / x.1 ≤ (n : ℝ) + 3 := htend.eventually_ge_atTop (2 / x.1)
    have h2 : ∀ᶠ n : ℕ in atTop, 2 / x.1 + 1 ≤ (n : ℝ) + 3 :=
      htend.eventually_ge_atTop (2 / x.1 + 1)
    have hev : ∀ᶠ n : ℕ in atTop, (fellerApproxControl n x).1 = (fellerLimitControl x).1 := by
      filter_upwards [h1, h2] with n hn1 hn2
      have hnpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have hinv : 1 / ((n : ℝ) + 3) ≤ x.1 / 2 := by
        rw [div_le_div_iff₀ hnpos zero_lt_two]
        have hmul1 : 2 ≤ ((n : ℝ) + 3) * x.1 := (div_le_iff₀ hxpos).mp hn1
        linarith [mul_comm ((n : ℝ) + 3) x.1]
      have hge : x.1 / 2 ≤ |x.1 - (fellerPeakPoint n).1| := by
        have hpk : (fellerPeakPoint n).1 = 1 / ((n : ℝ) + 3) := rfl
        rw [hpk, abs_of_nonneg (by linarith)]
        linarith
      have hmul : 1 ≤ ((n : ℝ) + 2) * |x.1 - (fellerPeakPoint n).1| := by
        have hn2' : 2 / x.1 ≤ (n : ℝ) + 2 := by linarith
        have hmul2 : 2 ≤ ((n : ℝ) + 2) * x.1 := (div_le_iff₀ hxpos).mp hn2'
        have hn2_nonneg : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
        nlinarith
      simp only [fellerApproxControl, fellerLimitControl, zeroIcc, max_eq_left_iff]
      linarith
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Explicit invariant measure `(4/7) δ_0 + (2/7) δ_{p_n} + (1/7) δ_1` for `u_n`. -/
def fellerApproxInvariantMeasure (n : ℕ) : Measure (Set.Icc (0 : ℝ) 1) :=
  ENNReal.ofReal (4 / 7) • Measure.dirac zeroIcc +
    ENNReal.ofReal (2 / 7) • Measure.dirac (fellerPeakPoint n) +
    ENNReal.ofReal (1 / 7) • Measure.dirac oneIcc

theorem isProbabilityMeasure_fellerApproxInvariantMeasure (n : ℕ) :
    IsProbabilityMeasure (fellerApproxInvariantMeasure n) := ⟨by
  rw [fellerApproxInvariantMeasure, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩

theorem fellerInvariantMeasure_approx (n : ℕ) :
    fellerInvariantMeasure (fellerApproxControl n) = fellerApproxInvariantMeasure n := by
  have hinv : (controlledKernel fellerCounterexampleKernel (fellerApproxControl n)
      (continuous_fellerApproxControl n).measurable).Invariant
      (fellerApproxInvariantMeasure n) := by
    let κ := controlledKernel fellerCounterexampleKernel (fellerApproxControl n)
      (continuous_fellerApproxControl n).measurable
    change (⇑κ ∘ₘ fellerApproxInvariantMeasure n) = fellerApproxInvariantMeasure n
    ext s hs
    have hfin₁ : ENNReal.ofReal (4 / 7) ≠ ∞ := ENNReal.ofReal_ne_top
    have hfin₂ : ENNReal.ofReal (2 / 7) ≠ ∞ := ENNReal.ofReal_ne_top
    have hfin₃ : ENNReal.ofReal (1 / 7) ≠ ∞ := ENNReal.ofReal_ne_top
    have hκ : ∀ x, κ x s = ENNReal.ofReal (1 / 2) * Measure.dirac zeroIcc s +
        ENNReal.ofReal (1 / 2) * Measure.dirac (fellerApproxControl n x) s := fun x ↦ by
      rw [controlledKernel_apply, fellerCounterexampleKernel_apply, add_apply, smul_apply,
        smul_apply, smul_eq_mul, smul_eq_mul]
    rw [Measure.bind_apply hs (Kernel.aemeasurable _), fellerApproxInvariantMeasure,
      lintegral_add_measure, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (κ.measurable_coe hs),
      lintegral_dirac' _ (κ.measurable_coe hs),
      lintegral_dirac' _ (κ.measurable_coe hs)]
    classical
    simp only [hκ, fellerApproxControl_zero, fellerApproxControl_peak, fellerApproxControl_one,
      add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, Set.indicator_apply]
    have hm4 : ENNReal.ofReal (4 / 7) * ENNReal.ofReal (1 / 2) = ENNReal.ofReal (2 / 7) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    have hm2 : ENNReal.ofReal (2 / 7) * ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 7) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    have hm1 : ENNReal.ofReal (1 / 7) * ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 14) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    have hsum47 :
        ENNReal.ofReal (2 / 7) + ENNReal.ofReal (1 / 7) +
          (ENNReal.ofReal (1 / 14) + ENNReal.ofReal (1 / 14)) = ENNReal.ofReal (4 / 7) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have h47 : ENNReal.ofReal (4 / 7) * (ENNReal.ofReal (1 / 2) *
        (if zeroIcc ∈ s then (1 : ℝ≥0∞) else 0) +
        ENNReal.ofReal (1 / 2) * (if fellerPeakPoint n ∈ s then 1 else 0)) +
      ENNReal.ofReal (2 / 7) * (ENNReal.ofReal (1 / 2) *
        (if zeroIcc ∈ s then (1 : ℝ≥0∞) else 0) +
        ENNReal.ofReal (1 / 2) * (if oneIcc ∈ s then 1 else 0)) +
      ENNReal.ofReal (1 / 7) * (ENNReal.ofReal (1 / 2) *
        (if zeroIcc ∈ s then (1 : ℝ≥0∞) else 0) +
        ENNReal.ofReal (1 / 2) * (if zeroIcc ∈ s then 1 else 0)) =
      ENNReal.ofReal (4 / 7) * (if zeroIcc ∈ s then 1 else 0) +
        ENNReal.ofReal (2 / 7) * (if fellerPeakPoint n ∈ s then 1 else 0) +
        ENNReal.ofReal (1 / 7) * (if oneIcc ∈ s then 1 else 0) := by
      simp only [mul_add, ← mul_assoc, hm4, hm2, hm1]
      rw [← hsum47]
      ring
    simpa only [smul_eq_mul, Pi.one_apply] using h47
  have := isProbabilityMeasure_fellerApproxInvariantMeasure n
  exact (unique_invariant_fellerInvariantMeasure (continuous_fellerApproxControl n).measurable
    (fellerApproxInvariantMeasure n) hinv).symm

/-- Tightness of `{π^{u_n}}` on the compact space `[0, 1]`. -/
theorem isTightMeasureSet_fellerApproxInvariant :
    IsTightMeasureSet (Set.range fun n : ℕ ↦ fellerInvariantMeasure (fellerApproxControl n)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε _
  exact ⟨Set.univ, isCompact_univ, by simp⟩

/-- Complete counterexample to Lemma 1 (`main.tex` lines 141–159):
`P` is Feller, EVERY continuous `v : [0, 1] → [0, 1]` has a unique invariant probability measure
`π v`, `u_n` and `u` are continuous with `u_n(x) → u(x)` pointwise everywhere on `[0, 1]`,
`{π (u_n n)}` is tight, and `f(x) = x.1` is continuous with `|f x| ≤ 1`, yet
`∫ f dπ^{u_n} → 1/7 ≠ 0 = ∫ f dπ^u`. -/
theorem feller_pointwise_convergence_counterexample :
    (∀ {f : Set.Icc (0 : ℝ) 1 → ℝ}, Continuous f →
      Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
        ∫ y, f y ∂(fellerCounterexampleKernel p))) ∧
    (∀ (v : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) (hv : Continuous v),
      IsProbabilityMeasure (fellerInvariantMeasure v) ∧
      (controlledKernel fellerCounterexampleKernel v hv.measurable).Invariant
        (fellerInvariantMeasure v) ∧
      ∀ μ : Measure (Set.Icc (0 : ℝ) 1), IsProbabilityMeasure μ →
        (controlledKernel fellerCounterexampleKernel v hv.measurable).Invariant μ →
        μ = fellerInvariantMeasure v) ∧
    Continuous fellerLimitControl ∧
    (∀ n, Continuous (fellerApproxControl n)) ∧
    (∀ x, Tendsto (fun n ↦ fellerApproxControl n x) atTop (𝓝 (fellerLimitControl x))) ∧
    IsTightMeasureSet (Set.range fun n : ℕ ↦ fellerInvariantMeasure (fellerApproxControl n)) ∧
    ∃ f : Set.Icc (0 : ℝ) 1 → ℝ, Continuous f ∧ (∀ x, |f x| ≤ 1) ∧
      Tendsto (fun n ↦ ∫ y, f y ∂(fellerInvariantMeasure (fellerApproxControl n)))
        atTop (𝓝 (1 / 7)) ∧
      ∫ y, f y ∂(fellerInvariantMeasure fellerLimitControl) = 0 ∧
      (1 / 7 : ℝ) ≠ 0 := by
  refine ⟨fun hf ↦ continuous_integral_fellerCounterexampleKernel hf,
    fun v hv ↦ ⟨isProbabilityMeasure_fellerInvariantMeasure hv.measurable,
      invariant_fellerInvariantMeasure hv.measurable,
      fun μ _ hinv ↦ unique_invariant_fellerInvariantMeasure hv.measurable μ hinv⟩,
    continuous_fellerLimitControl, continuous_fellerApproxControl,
    tendsto_fellerApproxControl_pointwise, isTightMeasureSet_fellerApproxInvariant,
    fun x ↦ x.1, continuous_subtype_val, fun x ↦ by rw [abs_of_nonneg x.2.1]; exact x.2.2,
    ?_, ?_, by norm_num⟩
  · have hint : ∀ n,
        ∫ y : Set.Icc (0 : ℝ) 1, y.1 ∂(fellerInvariantMeasure (fellerApproxControl n)) =
          1 / 7 + 2 / 7 * (1 / ((n : ℝ) + 3)) := by
      intro n
      rw [fellerInvariantMeasure_approx n, fellerApproxInvariantMeasure]
      have hI1 : Integrable (fun y : Set.Icc (0 : ℝ) 1 ↦ y.1)
          (ENNReal.ofReal (4 / 7) • Measure.dirac zeroIcc) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      have hI2 : Integrable (fun y : Set.Icc (0 : ℝ) 1 ↦ y.1)
          (ENNReal.ofReal (2 / 7) • Measure.dirac (fellerPeakPoint n)) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      have hI3 : Integrable (fun y : Set.Icc (0 : ℝ) 1 ↦ y.1)
          (ENNReal.ofReal (1 / 7) • Measure.dirac oneIcc) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      rw [integral_add_measure (hI1.add_measure hI2) hI3, integral_add_measure hI1 hI2,
        integral_smul_measure, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac, integral_dirac,
        ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
        ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul, smul_eq_mul]
      simp [zeroIcc, oneIcc, fellerPeakPoint]
      ring
    simp_rw [hint]
    have htend : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds (x := (1 / 7 : ℝ))).add (htend.const_mul (2 / 7))
  · rw [fellerInvariantMeasure_limit, integral_dirac]
    rfl

end Lemma1Counterexample

/-! ### Counterexample 2: Theorem 2 Single-Step Span Bound when `(ME)` Holds with `m = 2` -/

section Theorem2Counterexample

/-- Two-state controlled Markov kernel on `E = Bool`, `U = Unit` with
`P(false, ·) = δ_true` and `P(true, ·) = (1/2) δ_false + (1/2) δ_true`. -/
def twoStepMinorizationKernel : Kernel (Bool × Unit) Bool :=
  convexKernel
    (fun p : Bool × Unit ↦ ENNReal.ofReal (if p.1 then 1 / 2 else 1))
    (measurable_of_countable _)
    (Kernel.deterministic (fun _ : Bool × Unit ↦ false) measurable_const)
    (Kernel.deterministic (fun _ : Bool × Unit ↦ true) measurable_const)

instance instIsMarkovKernelTwoStepMinorizationKernel :
    IsMarkovKernel twoStepMinorizationKernel :=
  isMarkovKernel_convexKernel _ (fun p ↦ by
    cases p.1 <;> simp) _ _

theorem twoStepMinorizationKernel_false (a : Unit) :
    twoStepMinorizationKernel (false, a) = Measure.dirac true := by
  simp [twoStepMinorizationKernel, convexKernel_apply, Kernel.deterministic_apply]

theorem twoStepMinorizationKernel_true (a : Unit) :
    twoStepMinorizationKernel (true, a) =
      ENNReal.ofReal (1 / 2) • Measure.dirac false +
        ENNReal.ofReal (1 / 2) • Measure.dirac true := by
  have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  simp [twoStepMinorizationKernel, convexKernel_apply, Kernel.deterministic_apply]

/-- `twoStepMinorizationKernel` satisfies uniform ergodicity `(UE)` with `Δ = 1 / 2 < 1`. -/
theorem uniformErgodic_twoStepMinorizationKernel :
    UniformErgodicKernel twoStepMinorizationKernel (1 / 2) := by
  refine uniformErgodicKernel_iff.mpr ⟨by norm_num, by norm_num, fun x x' a a' B _ ↦ ?_⟩
  simp only [constControlKernel_apply, Measure.real]
  cases x <;> cases x'
  · simp
  · rw [twoStepMinorizationKernel_false, twoStepMinorizationKernel_true]
    by_cases hF : false ∈ B <;> by_cases hT : true ∈ B <;>
      simp [hF, hT, ENNReal.toReal_add] <;> norm_num
  · rw [twoStepMinorizationKernel_false, twoStepMinorizationKernel_true]
    by_cases hF : false ∈ B <;> by_cases hT : true ∈ B <;>
      simp [hF, hT, ENNReal.toReal_add] ; norm_num
  · simp

private lemma controlled_twoStep_pow_two (u : Bool → Unit) (hu : Measurable u) (x : Bool) :
    (controlledKernel twoStepMinorizationKernel u hu ^ 2) x =
      if x then
        ENNReal.ofReal (1 / 4) • Measure.dirac false +
          ENNReal.ofReal (3 / 4) • Measure.dirac true
      else
        ENNReal.ofReal (1 / 2) • Measure.dirac false +
          ENNReal.ofReal (1 / 2) • Measure.dirac true := by
  set κ := controlledKernel twoStepMinorizationKernel u hu
  ext B hB
  rw [Kernel.pow_succ_apply_eq_lintegral _ 1 x hB, pow_one, lintegral_fintype]
  have hκF : κ false = Measure.dirac true := by
    simp [κ, controlledKernel_apply, twoStepMinorizationKernel_false]
  have hκT : κ true =
      ENNReal.ofReal (1 / 2) • Measure.dirac false +
        ENNReal.ofReal (1 / 2) • Measure.dirac true := by
    simp [κ, controlledKernel_apply, twoStepMinorizationKernel_true]
  have h34 : ENNReal.ofReal (3 / 4) = (3 : ℝ≥0∞) / 4 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  cases x
  · rw [hκF]
    by_cases hF : false ∈ B <;> by_cases hT : true ∈ B <;>
      simp [hκF, hκT, hF, hT]
  · rw [hκT]
    have h2mul : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ = 4⁻¹ := by
      rw [← sq, ← ENNReal.inv_pow]
      norm_num
    have h2add : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := ENNReal.inv_two_add_inv_two
    by_cases hF : false ∈ B <;> by_cases hT : true ∈ B
    · simp only [Fintype.univ_bool, one_div, Nat.ofNat_pos, ENNReal.ofReal_inv_of_pos,
        ENNReal.ofReal_ofNat, add_apply, smul_apply, MeasurableSpace.measurableSet_top,
        Measure.dirac_apply', indicator_singleton, Pi.one_apply, smul_eq_mul, Finset.mem_singleton,
        Bool.true_eq_false, not_false_eq_true, Finset.sum_insert, hκT, hF, indicator_of_mem,
        mul_one, hT, h2add, ne_eq, Bool.false_eq_true, Pi.single_eq_of_ne, mul_zero,
        Pi.single_eq_same, zero_add, one_mul, Finset.sum_singleton, hκF, add_zero, ↓reduceIte, h34]
      rw [← ENNReal.ofReal_one, show (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4) by simp,
        ← h34, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    · simp only [Fintype.univ_bool, one_div, Nat.ofNat_pos, ENNReal.ofReal_inv_of_pos,
        ENNReal.ofReal_ofNat, add_apply, smul_apply, MeasurableSpace.measurableSet_top,
        Measure.dirac_apply', indicator_singleton, Pi.one_apply, smul_eq_mul, Finset.mem_singleton,
        Bool.true_eq_false, not_false_eq_true, Finset.sum_insert, hκT, hF, indicator_of_mem,
        mul_one, hT, indicator_of_notMem, mul_zero, add_zero, ne_eq, Bool.false_eq_true,
        Pi.single_eq_of_ne, Pi.single_eq_same, zero_add, Finset.sum_singleton, hκF, h2mul,
        ↓reduceIte, h34]
      ring
    · simp only [Fintype.univ_bool, one_div, Nat.ofNat_pos, ENNReal.ofReal_inv_of_pos,
        ENNReal.ofReal_ofNat, add_apply, smul_apply, MeasurableSpace.measurableSet_top,
        Measure.dirac_apply', indicator_singleton, Pi.one_apply, smul_eq_mul, Finset.mem_singleton,
        Bool.true_eq_false, not_false_eq_true, Finset.sum_insert, hκT, hF, indicator_of_notMem,
        mul_zero, hT, indicator_of_mem, mul_one, zero_add, ne_eq, Bool.false_eq_true,
        Pi.single_eq_of_ne, Pi.single_eq_same, Finset.sum_singleton, hκF, h2mul, add_zero,
        ↓reduceIte, h34]
      rw [one_mul, show (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4) by simp,
        show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by simp,
        ← h34, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    · simp only [Fintype.univ_bool, one_div, Nat.ofNat_pos, ENNReal.ofReal_inv_of_pos,
        ENNReal.ofReal_ofNat, add_apply, smul_apply, MeasurableSpace.measurableSet_top,
        Measure.dirac_apply', indicator_singleton, Pi.one_apply, smul_eq_mul, Finset.mem_singleton,
        Bool.true_eq_false, not_false_eq_true, Finset.sum_insert, hκT, hF, indicator_of_notMem,
        mul_zero, hT, add_zero, Finset.sum_singleton, hκF, ↓reduceIte, h34]
      ring

/-- `twoStepMinorizationKernel` satisfies multiplicative minorization `(ME)` with `m = 2` and
`K = 2`. -/
theorem minorizationEquiv_twoStepMinorizationKernel :
    MinorizationEquivKernel twoStepMinorizationKernel 2 2 := by
  refine minorizationEquivKernel_iff.mpr ⟨by norm_num, by norm_num, fun u hu x x' B _ ↦ ?_⟩
  simp only [Measure.real, controlled_twoStep_pow_two]
  cases x <;> cases x' <;>
    by_cases hF : false ∈ B <;> by_cases hT : true ∈ B <;>
    simp [hF, hT, ENNReal.toReal_add] <;> norm_num

private lemma riskBellmanOp_twoStepMinorization_eval (M : ℝ) :
    riskBellmanOp twoStepMinorizationKernel 0 1 (fun _ ↦ ()) measurable_const
        (fun b ↦ if b then 0 else M) false = 0 ∧
      riskBellmanOp twoStepMinorizationKernel 0 1 (fun _ ↦ ()) measurable_const
        (fun b ↦ if b then 0 else M) true = Real.log ((Real.exp M + 1) / 2) := by
  set g : Bool → ℝ := fun b ↦ if b then 0 else M
  constructor
  · simp [riskBellmanOp_def, controlledKernel_apply, twoStepMinorizationKernel_false,
      integral_dirac, g]
  · have hint₁ : Integrable (fun y ↦ Real.exp (g y))
        (ENNReal.ofReal (1 / 2) • Measure.dirac false) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hint₂ : Integrable (fun y ↦ Real.exp (g y))
        (ENNReal.ofReal (1 / 2) • Measure.dirac true) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    simp only [riskBellmanOp_def, Pi.zero_apply, zero_add, one_div_one, one_mul,
      controlledKernel_apply, twoStepMinorizationKernel_true]
    rw [integral_add_measure hint₁ hint₂, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num),
      smul_eq_mul, smul_eq_mul]
    simp only [g, Bool.false_eq_true, ↓reduceIte, Real.exp_zero]
    ring_nf

/-- Explicit lower bound `spanNorm (Ψ^{u, 1} g_M) ≥ M - log 2` for
`g_M(b) = (if b then 0 else M)`. -/
theorem spanNorm_riskBellmanOp_twoStepMinorization_ge (M : ℝ) :
    M - Real.log 2 ≤
      spanNorm (riskBellmanOp twoStepMinorizationKernel 0 1 (fun _ ↦ ()) measurable_const
        (fun b ↦ if b then 0 else M)) := by
  set Ψg := riskBellmanOp twoStepMinorizationKernel 0 1 (fun _ ↦ ()) measurable_const
    (fun b ↦ if b then 0 else M)
  obtain ⟨hF, hT⟩ := riskBellmanOp_twoStepMinorization_eval M
  have hbdd : BddBelow (Set.range Ψg) ∧ BddAbove (Set.range Ψg) :=
    ⟨Set.Finite.bddBelow (Set.finite_range Ψg), Set.Finite.bddAbove (Set.finite_range Ψg)⟩
  have hspan : Ψg true - Ψg false ≤ spanNorm Ψg :=
    (abs_sub_le_iff.mp (abs_sub_le_spanNorm hbdd true false)).1
  have hlog : M - Real.log 2 ≤ Real.log ((Real.exp M + 1) / 2) := by
    have hpos : 0 < Real.exp M / 2 := by positivity
    have hle : Real.exp M / 2 ≤ (Real.exp M + 1) / 2 := by linarith
    have hmono := Real.log_le_log hpos hle
    rw [Real.log_div (Real.exp_ne_zero M) two_ne_zero, Real.log_exp] at hmono
    exact hmono
  linarith

/-- Complete counterexample to Theorem 2 (`main.tex` line 279) when `(ME)` holds with `m = 2`:
`(UE)` holds with `Δ = 1/2 < 1` and `(ME)` holds with `m = 2, K = 2`, yet neither a
`u`-independent uniform single-step span bound nor global single-step span contractivity holds for
`Ψ^{u, 1}`. -/
theorem twoStepMinorization_unbounded_single_step_span :
    UniformErgodicKernel twoStepMinorizationKernel (1 / 2) ∧
    MinorizationEquivKernel twoStepMinorizationKernel 2 2 ∧
    (¬ ∃ K_tilde : ℝ, ∀ (u : Bool → Unit) (hu : Measurable u) (g : Bool → ℝ),
      spanNorm (riskBellmanOp twoStepMinorizationKernel 0 1 u hu g) ≤ K_tilde) ∧
    ¬ ∃ γ : ℝ, γ < 1 ∧ ∀ (u : Bool → Unit) (hu : Measurable u) (g₁ g₂ : Bool → ℝ),
      spanNorm (fun x ↦
          riskBellmanOp twoStepMinorizationKernel 0 1 u hu g₁ x -
          riskBellmanOp twoStepMinorizationKernel 0 1 u hu g₂ x) ≤
        γ * spanNorm (fun x ↦ g₁ x - g₂ x) := by
  refine ⟨uniformErgodic_twoStepMinorizationKernel, minorizationEquiv_twoStepMinorizationKernel,
    ?_, ?_⟩
  · rintro ⟨K_tilde, hK⟩
    have h1 := hK (fun _ ↦ ()) measurable_const (fun b ↦ if b then 0 else K_tilde + Real.log 2 + 1)
    have h2 := spanNorm_riskBellmanOp_twoStepMinorization_ge (K_tilde + Real.log 2 + 1)
    linarith
  · rintro ⟨γ, hγ1, hγ⟩
    have hgap : 0 < Real.exp 1 - Real.exp γ := sub_pos.mpr (Real.exp_lt_exp.mpr hγ1)
    set M : ℝ := Real.log (Real.exp γ / (Real.exp 1 - Real.exp γ) + 1)
    let g₁ : Bool → ℝ := fun b ↦ if b then 0 else M
    let g₂ : Bool → ℝ := fun b ↦ if b then 0 else M + 1
    have hdiff_span : spanNorm (fun x ↦ g₂ x - g₁ x) = 1 := by
      have hfn : (fun x ↦ g₂ x - g₁ x) = fun b ↦ if b then 0 else (1 : ℝ) := by
        ext b; cases b <;> simp [g₁, g₂]
      rw [hfn]
      have hbdd : BddBelow (Set.range fun b : Bool ↦ if b then (0 : ℝ) else 1) ∧
          BddAbove (Set.range fun b : Bool ↦ if b then (0 : ℝ) else 1) :=
        ⟨Set.Finite.bddBelow (Set.finite_range _), Set.Finite.bddAbove (Set.finite_range _)⟩
      refine le_antisymm (spanNorm_le_of_forall_sub_le fun x y ↦ by
        cases x <;> cases y <;> norm_num) ?_
      have h := (abs_sub_le_iff.mp (abs_sub_le_spanNorm hbdd false true)).1
      simpa using h
    have hcontr := hγ (fun _ ↦ ()) measurable_const g₂ g₁
    rw [hdiff_span, mul_one] at hcontr
    obtain ⟨hF1, hT1⟩ := riskBellmanOp_twoStepMinorization_eval M
    obtain ⟨hF2, hT2⟩ := riskBellmanOp_twoStepMinorization_eval (M + 1)
    let d : Bool → ℝ := fun x ↦
      riskBellmanOp twoStepMinorizationKernel 0 1 (fun _ ↦ ()) measurable_const g₂ x -
      riskBellmanOp twoStepMinorizationKernel 0 1 (fun _ ↦ ()) measurable_const g₁ x
    have hbdd : BddBelow (Set.range d) ∧ BddAbove (Set.range d) :=
      ⟨Set.Finite.bddBelow (Set.finite_range d), Set.Finite.bddAbove (Set.finite_range d)⟩
    have hd_span : d true - d false ≤ spanNorm d :=
      (abs_sub_le_iff.mp (abs_sub_le_spanNorm hbdd true false)).1
    have hexpM : Real.exp γ / (Real.exp 1 - Real.exp γ) < Real.exp M := by
      have hpos : 0 < Real.exp γ / (Real.exp 1 - Real.exp γ) + 1 := by positivity
      dsimp [M]
      rw [Real.exp_log hpos]
      linarith
    have hmul : Real.exp γ < Real.exp M * (Real.exp 1 - Real.exp γ) :=
      (div_lt_iff₀ hgap).mp hexpM
    have hratio : Real.exp γ < (Real.exp (M + 1) + 1) / (Real.exp M + 1) := by
      rw [lt_div_iff₀ (by positivity), Real.exp_add]
      nlinarith [mul_comm (Real.exp M) (Real.exp 1)]
    have hlog_gt : γ < Real.log ((Real.exp (M + 1) + 1) / (Real.exp M + 1)) := by
      have h1 := Real.log_lt_log (Real.exp_pos γ) hratio
      rwa [Real.log_exp] at h1
    have hd_eq : d true - d false = Real.log ((Real.exp (M + 1) + 1) / (Real.exp M + 1)) := by
      dsimp [d]
      rw [hF1, hT1, hF2, hT2, sub_zero, sub_zero,
        ← Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp
    linarith

end Theorem2Counterexample

/-! ### Counterexample 3: Starting State `x ∉ R` in Proposition 5 -/

section Proposition5Counterexample

/-- Inner concentric open ball `R = Metric.ball (0 : ℕ) (1 / 2) = {0}`. -/
def prop5InnerBall : Set ℕ := Metric.ball (0 : ℕ) (1 / 2)

theorem prop5InnerBall_def : prop5InnerBall = Metric.ball (0 : ℕ) (1 / 2) := by rfl

theorem isOpen_prop5InnerBall : IsOpen prop5InnerBall := Metric.isOpen_ball

theorem measurableSet_prop5InnerBall : MeasurableSet prop5InnerBall :=
  isOpen_prop5InnerBall.measurableSet

@[simp]
theorem prop5InnerBall_eq : prop5InnerBall = {0} := by
  ext x
  simp only [prop5InnerBall_def, Metric.mem_ball, Nat.dist_eq, Nat.cast_zero, sub_zero,
    Set.mem_singleton_iff]
  rw [abs_of_nonneg (Nat.cast_nonneg x)]
  rcases x with _ | k
  · norm_num
  · have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    exact ⟨fun hx ↦ by linarith, fun hx ↦ by cases hx⟩

/-- Outer concentric open ball `R₁ = Metric.ball (0 : ℕ) (3 / 2) = {0, 1}`. -/
def prop5OuterBall : Set ℕ := Metric.ball (0 : ℕ) (3 / 2)

theorem prop5OuterBall_def : prop5OuterBall = Metric.ball (0 : ℕ) (3 / 2) := by rfl

theorem isOpen_prop5OuterBall : IsOpen prop5OuterBall := Metric.isOpen_ball

theorem measurableSet_prop5OuterBall : MeasurableSet prop5OuterBall :=
  isOpen_prop5OuterBall.measurableSet

@[simp]
theorem prop5OuterBall_eq : prop5OuterBall = {0, 1} := by
  ext x
  simp only [prop5OuterBall_def, Metric.mem_ball, Nat.dist_eq, Nat.cast_zero, sub_zero,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [abs_of_nonneg (Nat.cast_nonneg x)]
  rcases x with _ | _ | k
  · norm_num
  · norm_num
  · have h2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    exact ⟨fun hx ↦ by linarith, fun hx ↦ by rcases hx with h | h <;> cases h⟩

theorem prop5InnerBall_subset_outer : prop5InnerBall ⊆ prop5OuterBall := by
  simp [prop5InnerBall_eq, prop5OuterBall_eq]

theorem one_mem_prop5OuterBall_sdiff : (1 : ℕ) ∈ prop5OuterBall \ prop5InnerBall := by
  simp [prop5InnerBall_eq, prop5OuterBall_eq]

theorem three_notMem_prop5InnerBall : (3 : ℕ) ∉ prop5InnerBall := by
  simp [prop5InnerBall_eq]

theorem three_notMem_prop5OuterBall : (3 : ℕ) ∉ prop5OuterBall := by
  simp [prop5OuterBall_eq]

private def prop5NextDet : ℕ → ℕ
  | 0 => 2
  | 1 => 2
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | k + 5 => k + 4

private def prop5JumpTarget (a : Set.Icc (0 : ℝ) 1) : ℕ :=
  if a.1 = 0 then 0 else Nat.ceil (1 / a.1) + 3

private lemma measurable_prop5JumpTarget : Measurable prop5JumpTarget := by
  refine Measurable.ite ?_ measurable_const ?_
  · exact (measurableSet_singleton (0 : ℝ)).preimage continuous_subtype_val.measurable
  · exact ((Monotone.measurable fun _ _ h ↦ Nat.ceil_mono h).comp
      (measurable_const.div continuous_subtype_val.measurable)).add_const 3

/-- Controlled Markov kernel on `E = ℕ`, `U = [0, 1]` for the out-of-`R` counterexample:
`0, 1 ↦ δ_2`, `2, 4 ↦ δ_0`, `k + 5 ↦ δ_{k + 4}`, and
`3 ↦ (1 - a) δ_0 + a δ_{if a = 0 then 0 else ⌈1 / a⌉ + 3}`. -/
def prop5CounterexampleKernel : Kernel (ℕ × Set.Icc (0 : ℝ) 1) ℕ :=
  convexKernel
    (fun p : ℕ × Set.Icc (0 : ℝ) 1 ↦ if p.1 = 3 then ENNReal.ofReal p.2.1 else 0)
    (Measurable.ite ((measurableSet_singleton 3).preimage measurable_fst)
      (ENNReal.measurable_ofReal.comp (continuous_subtype_val.measurable.comp measurable_snd))
      measurable_const)
    (Kernel.deterministic (fun p ↦ prop5NextDet p.1)
      ((measurable_from_top : Measurable prop5NextDet).comp measurable_fst))
    (Kernel.deterministic (fun p ↦ prop5JumpTarget p.2)
      (measurable_prop5JumpTarget.comp measurable_snd))

instance instIsMarkovKernelProp5CounterexampleKernel :
    IsMarkovKernel prop5CounterexampleKernel :=
  isMarkovKernel_convexKernel _ (fun p ↦ by
    split_ifs
    · exact ENNReal.ofReal_le_one.mpr p.2.2.2
    · exact zero_le_one) _ _

private lemma prop5CounterexampleKernel_apply (x : ℕ) (a : Set.Icc (0 : ℝ) 1) :
    prop5CounterexampleKernel (x, a) =
      (1 - if x = 3 then ENNReal.ofReal a.1 else 0) • Measure.dirac (prop5NextDet x) +
        (if x = 3 then ENNReal.ofReal a.1 else 0) • Measure.dirac (prop5JumpTarget a) := by
  rw [prop5CounterexampleKernel, convexKernel_apply, Kernel.deterministic_apply,
    Kernel.deterministic_apply]

theorem prop5CounterexampleKernel_zero (a : Set.Icc (0 : ℝ) 1) :
    prop5CounterexampleKernel (0, a) = Measure.dirac 2 := by
  simp [prop5CounterexampleKernel_apply, prop5NextDet]

theorem prop5CounterexampleKernel_one (a : Set.Icc (0 : ℝ) 1) :
    prop5CounterexampleKernel (1, a) = Measure.dirac 2 := by
  simp [prop5CounterexampleKernel_apply, prop5NextDet]

theorem prop5CounterexampleKernel_two (a : Set.Icc (0 : ℝ) 1) :
    prop5CounterexampleKernel (2, a) = Measure.dirac 0 := by
  simp [prop5CounterexampleKernel_apply, prop5NextDet]

theorem prop5CounterexampleKernel_three (a : Set.Icc (0 : ℝ) 1) :
    prop5CounterexampleKernel (3, a) =
      ENNReal.ofReal (1 - a.1) • Measure.dirac 0 +
        ENNReal.ofReal a.1 • Measure.dirac (if a.1 = 0 then 0 else Nat.ceil (1 / a.1) + 3) := by
  have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal a.1 = ENNReal.ofReal (1 - a.1) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ a.2.1]
  simp [prop5CounterexampleKernel_apply, prop5NextDet, prop5JumpTarget, hsub]

theorem prop5CounterexampleKernel_four (a : Set.Icc (0 : ℝ) 1) :
    prop5CounterexampleKernel (4, a) = Measure.dirac 0 := by
  simp [prop5CounterexampleKernel_apply, prop5NextDet]

theorem prop5CounterexampleKernel_add_five (k : ℕ) (a : Set.Icc (0 : ℝ) 1) :
    prop5CounterexampleKernel (k + 5, a) = Measure.dirac (k + 4) := by
  have hne : k + 5 ≠ 3 := by omega
  simp [prop5CounterexampleKernel_apply, prop5NextDet, hne]

private lemma prop5CounterexampleKernel_eq_of_ne_three {x : ℕ} (hx : x ≠ 3)
    (a a' : Set.Icc (0 : ℝ) 1) :
    prop5CounterexampleKernel (x, a) = prop5CounterexampleKernel (x, a') := by
  simp [prop5CounterexampleKernel_apply, hx]

/-- Constant-in-state approximating controls `u_n(x) = 1 / (n + 2)` in `[0, 1]`. -/
def prop5ApproxControl (n : ℕ) (_ : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨1 / ((n : ℝ) + 2), ⟨by positivity, by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_le_one_of_le₀ hn (by positivity)⟩⟩

theorem prop5ApproxControl_apply (n x : ℕ) :
    (prop5ApproxControl n x).1 = 1 / ((n : ℝ) + 2) := by rfl

theorem continuous_prop5ApproxControl (n : ℕ) : Continuous (prop5ApproxControl n) :=
  continuous_const

/-- Constant zero limit control `u(x) = 0` in `[0, 1]`. -/
def prop5LimitControl (_ : ℕ) : Set.Icc (0 : ℝ) 1 := zeroIcc

theorem prop5LimitControl_apply (x : ℕ) : prop5LimitControl x = zeroIcc := by rfl

theorem continuous_prop5LimitControl : Continuous prop5LimitControl := continuous_const

/-- Pointwise convergence `prop5ApproxControl n x → prop5LimitControl x` for every `x : ℕ`. -/
theorem tendsto_prop5ApproxControl_pointwise (x : ℕ) :
    Tendsto (fun n ↦ prop5ApproxControl n x) atTop (𝓝 (prop5LimitControl x)) := by
  rw [tendsto_subtype_rng]
  have hval : (fun n : ℕ ↦ (prop5ApproxControl n x).1) = fun n : ℕ ↦ 1 / ((n : ℝ) + 2) := rfl
  rw [hval, prop5LimitControl_apply]
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)

private lemma prop5JumpTarget_approx (n x : ℕ) :
    prop5JumpTarget (prop5ApproxControl n x) = n + 5 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hn_ne : (1 / ((n : ℝ) + 2) : ℝ) ≠ 0 := one_div_ne_zero hn_pos.ne'
  rw [prop5JumpTarget, prop5ApproxControl_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hn_ne),
    one_div_one_div]
  have hcast : ((n : ℝ) + 2) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast, Nat.ceil_natCast]

private lemma prop5JumpTarget_limit (x : ℕ) :
    prop5JumpTarget (prop5LimitControl x) = 0 := by
  simp [prop5JumpTarget, prop5LimitControl_apply, zeroIcc]

/-- Condition `(m1)` holds for `prop5ApproxControl` and `prop5LimitControl`: the kernels agree
at every `x ≠ 3`, and at `x = 3` the half total-variation distance is at most `1 / (n + 2)`. -/
theorem controlKernelConverges_prop5CounterexampleKernel :
    ControlKernelConverges prop5CounterexampleKernel
      prop5ApproxControl (fun n ↦ (continuous_prop5ApproxControl n).measurable)
      prop5LimitControl continuous_prop5LimitControl.measurable := by
  refine controlKernelConverges_iff.mpr fun x ↦ ?_
  by_cases hx : x = 3
  · subst hx
    have hbound : ∀ n : ℕ,
        tvDist
          (controlledKernel prop5CounterexampleKernel (prop5ApproxControl n)
            (continuous_prop5ApproxControl n).measurable 3)
          (controlledKernel prop5CounterexampleKernel prop5LimitControl
            continuous_prop5LimitControl.measurable 3) / 2 ≤
          1 / ((n : ℝ) + 2) := by
      intro n
      rw [tvDist_eq_two_mul_iSup_abs_probReal, mul_div_cancel_left₀ _ two_ne_zero]
      refine ciSup_le fun B ↦ ?_
      have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
      have hsub : 0 ≤ (1 : ℝ) - 1 / ((n : ℝ) + 2) :=
        sub_nonneg.mpr (prop5ApproxControl n 3).2.2
      have hjump : (if (prop5ApproxControl n 3).1 = 0 then 0
          else Nat.ceil (1 / (prop5ApproxControl n 3).1) + 3) = n + 5 := by
        simpa [prop5JumpTarget] using prop5JumpTarget_approx n 3
      rw [controlledKernel_apply, controlledKernel_apply, prop5CounterexampleKernel_three,
        prop5CounterexampleKernel_three, hjump, prop5ApproxControl_apply, prop5LimitControl_apply]
      simp only [Measure.real, add_apply, smul_apply, smul_eq_mul, zeroIcc,
        ENNReal.toReal_add
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hsub, ENNReal.toReal_ofReal hpos]
      by_cases h0 : (0 : ℕ) ∈ B.1 <;> by_cases h5 : n + 5 ∈ B.1
      · simp [h0, h5, (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)]
      · simp [h0, h5, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)]
      · simp [h0, h5, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)]
      · simp [h0, h5, (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)]
    exact squeeze_zero (fun _ ↦ div_nonneg tvDist_nonneg zero_le_two) hbound
      (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop))
  · have heq : ∀ n : ℕ,
        controlledKernel prop5CounterexampleKernel (prop5ApproxControl n)
          (continuous_prop5ApproxControl n).measurable x =
        controlledKernel prop5CounterexampleKernel prop5LimitControl
          continuous_prop5LimitControl.measurable x := fun n ↦ by
      rw [controlledKernel_apply, controlledKernel_apply]
      exact prop5CounterexampleKernel_eq_of_ne_three hx _ _
    simp [heq]

private lemma ae_controlledChain_step_mem
    (v : ℕ → Set.Icc (0 : ℝ) 1) (hv : Measurable v) (x y : ℕ) {C : Set ℕ}
    (hzero : prop5CounterexampleKernel (y, v y) Cᶜ = 0) :
    ∀ᵐ ω ∂(controlledChainLaw prop5CounterexampleKernel v hv x),
      ∀ k : ℕ, ω k = y → ω (k + 1) ∈ C := by
  let μ := controlledChainLaw prop5CounterexampleKernel v hv x
  let κ := controlledKernel prop5CounterexampleKernel v hv
  have hnull : ∀ k : ℕ, μ {ω : ℕ → ℕ | ω k = y ∧ ω (k + 1) ∉ C} = 0 := by
    intro k
    let B : Set (ℕ → ℕ) := (fun ω : ℕ → ℕ ↦ ω k) ⁻¹' {y}
    have hB : MeasurableSet[MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℕ) k] B :=
      MeasureTheory.Filtration.adapted_piLE (X := fun _ : ℕ ↦ ℕ) k (measurableSet_singleton y)
    have heq : {ω : ℕ → ℕ | ω k = y ∧ ω (k + 1) ∉ C} =
        B ∩ (fun ω : ℕ → ℕ ↦ ω (k + 1)) ⁻¹' Cᶜ := by
      ext ω; simp [B]
    dsimp only [μ]
    rw [heq, controlledChainLaw_def,
      Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac x) κ k hB
        MeasurableSet.of_discrete]
    refine setLIntegral_eq_zero
      ((MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℕ)).le k B hB) ?_
    intro ω hω
    have hωy : ω k = y := by simpa [B] using hω
    dsimp only
    rw [show κ (ω k) Cᶜ = prop5CounterexampleKernel (y, v y) Cᶜ by
      rw [controlledKernel_apply, hωy]]
    exact hzero
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) (measure_iUnion_null hnull)
  push Not at hω
  obtain ⟨k, hky, hkC⟩ := hω
  exact Set.mem_iUnion.mpr ⟨k, hky, hkC⟩

private lemma ae_controlledChain_all_transitions
    (v : ℕ → Set.Icc (0 : ℝ) 1) (hv : Measurable v) (x : ℕ) :
    ∀ᵐ ω ∂(controlledChainLaw prop5CounterexampleKernel v hv x),
      ω 0 = x ∧
      (∀ k : ℕ, ω k = 0 → ω (k + 1) = 2) ∧
      (∀ k : ℕ, ω k = 1 → ω (k + 1) = 2) ∧
      (∀ k : ℕ, ω k = 2 → ω (k + 1) = 0) ∧
      (∀ k : ℕ, ω k = 3 → ω (k + 1) = 0 ∨ ω (k + 1) = prop5JumpTarget (v 3)) ∧
      (∀ k : ℕ, ω k = 4 → ω (k + 1) = 0) ∧
      (∀ k m : ℕ, ω k = m + 5 → ω (k + 1) = m + 4) := by
  let μ := controlledChainLaw prop5CounterexampleKernel v hv x
  have h0 : ∀ᵐ ω ∂μ, ω 0 = x := by
    have hnull : μ {ω : ℕ → ℕ | ω 0 ≠ x} = 0 := by
      have hmap : (μ.map (fun ω : ℕ → ℕ ↦ ω 0)) {x}ᶜ = μ {ω : ℕ → ℕ | ω 0 ≠ x} :=
        Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton x).compl
      dsimp only [μ] at hmap ⊢
      rw [← hmap, controlledChainLaw_def, TauCeti.Probability.markovChainLaw_map_eval_zero,
        Measure.dirac_apply' _ (measurableSet_singleton x).compl]
      simp
    rw [ae_iff]; simpa only [not_not] using hnull
  have hdirac : ∀ y z : ℕ, prop5CounterexampleKernel (y, v y) = Measure.dirac z →
      ∀ᵐ ω ∂μ, ∀ k : ℕ, ω k = y → ω (k + 1) = z := fun y z hyz ↦
    ae_controlledChain_step_mem v hv x y (C := {z}) (by
      rw [hyz, Measure.dirac_apply' _ (measurableSet_singleton z).compl]; simp)
  have hs3 : ∀ᵐ ω ∂μ, ∀ k : ℕ, ω k = 3 →
      ω (k + 1) = 0 ∨ ω (k + 1) = prop5JumpTarget (v 3) := by
    refine ae_controlledChain_step_mem v hv x 3 (C := {0, prop5JumpTarget (v 3)}) ?_
    rw [prop5CounterexampleKernel_three, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp [prop5JumpTarget]
  have hs5 : ∀ᵐ ω ∂μ, ∀ m k : ℕ, ω k = m + 5 → ω (k + 1) = m + 4 :=
    ae_all_iff.mpr fun m ↦ hdirac (m + 5) (m + 4) (prop5CounterexampleKernel_add_five m _)
  filter_upwards [h0, hdirac 0 2 (prop5CounterexampleKernel_zero _),
    hdirac 1 2 (prop5CounterexampleKernel_one _), hdirac 2 0 (prop5CounterexampleKernel_two _),
    hs3, hdirac 4 0 (prop5CounterexampleKernel_four _), hs5] with
    ω h0' h1' h2' h3' h4' h5' h6'
  exact ⟨h0', h1', h2', h3', h4', h5', fun k m ↦ h6' m k⟩

private lemma firstEntranceTime_eq_of_first {B : Set ℕ} {ω : ℕ → ℕ} {k : ℕ}
    (hnot : ∀ j < k, ω j ∉ B) (hk : ω k ∈ B) :
    firstEntranceTime B ω = (k : ℕ∞) := by
  refine le_antisymm
    (by rw [firstEntranceTime_def]; exact hittingAfter_le_of_mem (Nat.zero_le k) hk) ?_
  by_contra hlt
  rw [not_le, firstEntranceTime_def] at hlt
  obtain ⟨j, hj, hjB⟩ := hittingAfter_lt_iff.mp hlt
  exact hnot j hj.2 hjB

private lemma path_decrement_of_add_four {ω : ℕ → ℕ}
    (h4 : ∀ k : ℕ, ω k = 4 → ω (k + 1) = 0)
    (h5 : ∀ k m : ℕ, ω k = m + 5 → ω (k + 1) = m + 4) :
    ∀ m t : ℕ, ω t = m + 4 →
      (∀ j ≤ m, ω (t + j) = (m - j) + 4) ∧ ω (t + m + 1) = 0 := by
  intro m
  induction m with
  | zero =>
    intro t ht
    exact ⟨fun j hj ↦ by obtain rfl : j = 0 := Nat.le_zero.mp hj; simpa using ht,
      by simpa using h4 t ht⟩
  | succ m ih =>
    intro t ht
    obtain ⟨ih1, ih2⟩ := ih (t + 1) (h5 t m ht)
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · cases j with
      | zero => simpa using ht
      | succ j' =>
        have hrec := ih1 j' (Nat.le_of_succ_le_succ hj)
        rw [show t + (j' + 1) = t + 1 + j' by omega,
          show m + 1 - (j' + 1) = m - j' by omega]
        exact hrec
    · rw [show t + (m + 1) + 1 = t + 1 + m + 1 by omega]
      exact ih2

private lemma returnTimeAfterExit_of_mem_outerCompl {ω : ℕ → ℕ}
    (h0 : ω 0 ∉ prop5OuterBall) :
    returnTimeAfterExit prop5InnerBall prop5OuterBall ω = firstEntranceTime prop5InnerBall ω := by
  have hd1 : firstEntranceTime prop5OuterBallᶜ ω = 0 :=
    firstEntranceTime_eq_of_first (fun j hj ↦ absurd hj (Nat.not_lt_zero j)) (by simpa using h0)
  rw [returnTimeAfterExit_def]
  dsimp only
  rw [hd1, ite_eq_right_iff.mpr (fun h ↦ by simp at h), ENat.toNat_zero, zero_add]
  simp only [Nat.zero_add]

private lemma returnTimeAfterExit_three_zero {ω : ℕ → ℕ} (h0 : ω 0 = 3) (h1 : ω 1 = 0) :
    returnTimeAfterExit prop5InnerBall prop5OuterBall ω = 1 := by
  rw [returnTimeAfterExit_of_mem_outerCompl (by simp [prop5OuterBall_eq, h0])]
  refine firstEntranceTime_eq_of_first (fun j hj ↦ ?_) (by simp [prop5InnerBall_eq, h1])
  obtain rfl : j = 0 := by omega
  simp [prop5InnerBall_eq, h0]

private lemma returnTimeAfterExit_three_add_four {ω : ℕ → ℕ} {m : ℕ}
    (h0 : ω 0 = 3) (h1 : ω 1 = m + 4)
    (h4 : ∀ k : ℕ, ω k = 4 → ω (k + 1) = 0)
    (h5 : ∀ k m : ℕ, ω k = m + 5 → ω (k + 1) = m + 4) :
    returnTimeAfterExit prop5InnerBall prop5OuterBall ω = ((m + 2 : ℕ) : ℕ∞) := by
  obtain ⟨hdec, hhit⟩ := path_decrement_of_add_four h4 h5 m 1 h1
  rw [returnTimeAfterExit_of_mem_outerCompl (by simp [prop5OuterBall_eq, h0])]
  refine firstEntranceTime_eq_of_first (fun j hj ↦ ?_) ?_
  · cases j with
    | zero => simp [prop5InnerBall_eq, h0]
    | succ j' =>
      have hval := hdec j' (by omega)
      rw [Nat.add_comm 1 j'] at hval
      simp only [prop5InnerBall_eq, Set.mem_singleton_iff]
      omega
  · rw [show 1 + m + 1 = m + 2 by omega] at hhit
    simp [prop5InnerBall_eq, hhit]

private lemma ae_returnTimeAfterExit_formula_prop5
    (v : ℕ → Set.Icc (0 : ℝ) 1) (hv : Measurable v) (x : ℕ) :
    ∀ᵐ ω ∂(controlledChainLaw prop5CounterexampleKernel v hv x),
      returnTimeAfterExit prop5InnerBall prop5OuterBall ω ≠ ⊤ ∧
      ((x = 0 ∨ x = 1) → returnTimeAfterExit prop5InnerBall prop5OuterBall ω = 2) ∧
      ((x = 2 ∨ x = 4) → returnTimeAfterExit prop5InnerBall prop5OuterBall ω = 1) ∧
      (∀ m, x = m + 5 → returnTimeAfterExit prop5InnerBall prop5OuterBall ω = ((m + 2 : ℕ) : ℕ∞)) ∧
      (x = 3 → (ω 1 = 0 ∧ returnTimeAfterExit prop5InnerBall prop5OuterBall ω = 1) ∨
        (∃ m, prop5JumpTarget (v 3) = m + 4 ∧ ω 1 = m + 4 ∧
          returnTimeAfterExit prop5InnerBall prop5OuterBall ω = ((m + 2 : ℕ) : ℕ∞))) := by
  refine (ae_controlledChain_all_transitions v hv x).mono
    fun ω ⟨h0, hs0, hs1, hs2, hs3, hs4, hs5⟩ ↦ ?_
  have h01 : (x = 0 ∨ x = 1) → returnTimeAfterExit prop5InnerBall prop5OuterBall ω = 2 := by
    intro hx
    have h1 : ω 1 = 2 := by rcases hx with rfl | rfl <;> [exact hs0 0 h0; exact hs1 0 h0]
    have h2 : ω 2 = 0 := hs2 1 h1
    have hd1 : firstEntranceTime prop5OuterBallᶜ ω = 1 := by
      refine firstEntranceTime_eq_of_first (fun j hj ↦ ?_) (by simp [prop5OuterBall_eq, h1])
      obtain rfl : j = 0 := by omega
      rcases hx with rfl | rfl <;> simp [prop5OuterBall_eq, h0]
    have hd2 : firstEntranceTime prop5InnerBall (fun s ↦ ω (1 + s)) = 1 := by
      refine firstEntranceTime_eq_of_first (fun j hj ↦ ?_) (by simp [prop5InnerBall_eq, h2])
      obtain rfl : j = 0 := by omega
      simp [prop5InnerBall_eq, h1]
    rw [returnTimeAfterExit_def]
    dsimp only
    rw [hd1, ite_eq_right_iff.mpr (fun h ↦ by simp at h), ENat.toNat_one, hd2]
    norm_num
  have h24 : (x = 2 ∨ x = 4) → returnTimeAfterExit prop5InnerBall prop5OuterBall ω = 1 := by
    intro hx
    have h0_out : ω 0 ∉ prop5OuterBall := by
      rcases hx with rfl | rfl <;> simp [prop5OuterBall_eq, h0]
    have h1 : ω 1 = 0 := by rcases hx with rfl | rfl <;> [exact hs2 0 h0; exact hs4 0 h0]
    rw [returnTimeAfterExit_of_mem_outerCompl h0_out]
    refine firstEntranceTime_eq_of_first (fun j hj ↦ ?_) (by simp [prop5InnerBall_eq, h1])
    obtain rfl : j = 0 := by omega
    rcases hx with rfl | rfl <;> simp [prop5InnerBall_eq, h0]
  have h5x : ∀ m, x = m + 5 →
      returnTimeAfterExit prop5InnerBall prop5OuterBall ω = ((m + 2 : ℕ) : ℕ∞) := by
    rintro m rfl
    obtain ⟨hdec, hhit⟩ := path_decrement_of_add_four hs4 hs5 (m + 1) 0 (by simpa using h0)
    rw [returnTimeAfterExit_of_mem_outerCompl (by simp [prop5OuterBall_eq, h0])]
    refine firstEntranceTime_eq_of_first (fun j hj ↦ ?_) ?_
    · have hval := hdec j (by omega)
      rw [Nat.zero_add] at hval
      simp only [prop5InnerBall_eq, Set.mem_singleton_iff]; omega
    · rw [show 0 + (m + 1) + 1 = m + 2 by omega] at hhit
      simp [prop5InnerBall_eq, hhit]
  have h3x : x = 3 → (ω 1 = 0 ∧ returnTimeAfterExit prop5InnerBall prop5OuterBall ω = 1) ∨
      (∃ m, prop5JumpTarget (v 3) = m + 4 ∧ ω 1 = m + 4 ∧
        returnTimeAfterExit prop5InnerBall prop5OuterBall ω = ((m + 2 : ℕ) : ℕ∞)) := by
    rintro rfl
    rcases hs3 0 h0 with h1 | h1
    · exact Or.inl ⟨h1, returnTimeAfterExit_three_zero h0 h1⟩
    · by_cases hv0 : (v 3).1 = 0
      · have hjump : prop5JumpTarget (v 3) = 0 := by simp [prop5JumpTarget, hv0]
        rw [hjump] at h1
        exact Or.inl ⟨h1, returnTimeAfterExit_three_zero h0 h1⟩
      · have hv_pos : 0 < (v 3).1 := lt_of_le_of_ne (v 3).2.1 (Ne.symm hv0)
        have hceil_pos : 1 ≤ Nat.ceil (1 / (v 3).1) := Nat.ceil_pos.mpr (one_div_pos.mpr hv_pos)
        let m : ℕ := Nat.ceil (1 / (v 3).1) - 1
        have hm : prop5JumpTarget (v 3) = m + 4 := by
          simp only [prop5JumpTarget, hv0, ↓reduceIte, m]; omega
        rw [hm] at h1
        exact Or.inr ⟨m, hm, h1, returnTimeAfterExit_three_add_four h0 h1 hs4 hs5⟩
  have hfin : returnTimeAfterExit prop5InnerBall prop5OuterBall ω ≠ ⊤ := by
    rcases x with _ | _ | _ | _ | _ | m
    · rw [h01 (Or.inl rfl)]; simp
    · rw [h01 (Or.inr rfl)]; simp
    · rw [h24 (Or.inl rfl)]; simp
    · rcases h3x rfl with ⟨_, hτ⟩ | ⟨m, _, _, hτ⟩
      · rw [hτ]; simp
      · rw [hτ]; simp
    · rw [h24 (Or.inr rfl)]; simp
    · rw [h5x m rfl]; simp
  exact ⟨hfin, h01, h24, h5x, h3x⟩

/-- Condition `(EC)` holds with `M₂ = 4`: starting from `0 ∈ R`, the chain deterministically takes
`0 → 2 → 0`, giving `τ_R = 2` almost surely. -/
theorem embeddedCycleBound_prop5CounterexampleKernel :
    EmbeddedCycleBound prop5CounterexampleKernel prop5InnerBall prop5OuterBall 4 := by
  refine embeddedCycleBound_iff.mpr ⟨by norm_num, fun u hu x hx ↦ ?_⟩
  rw [prop5InnerBall_eq] at hx
  rcases hx with rfl
  have htau2 : ∀ᵐ ω ∂(controlledChainLaw prop5CounterexampleKernel u hu 0),
      ((returnTimeAfterExit prop5InnerBall prop5OuterBall ω : ℝ≥0∞) ^ 2) = 4 :=
    (ae_returnTimeAfterExit_formula_prop5 u hu 0).mono fun ω ⟨_, h01, _, _, _⟩ ↦ by
      rw [h01 (Or.inl rfl)]; norm_num
  rw [lintegral_congr_ae htau2, lintegral_const, measure_univ, mul_one]
  norm_num

/-- Condition `(ER)` holds with `Δ_R = 0` because `R = {0}` is a singleton. -/
theorem embeddedUniformErgodic_prop5CounterexampleKernel :
    EmbeddedUniformErgodic prop5CounterexampleKernel prop5InnerBall prop5OuterBall 0 := by
  refine embeddedUniformErgodic_iff.mpr ⟨le_rfl, zero_lt_one, fun u hu x x' B _ ↦ ?_⟩
  have hxx' : x = x' := Subtype.ext (by
    have hx := x.2
    have hx' := x'.2
    simp only [prop5InnerBall_eq, Set.mem_singleton_iff] at hx hx'
    exact hx.trans hx'.symm)
  rw [hxx', sub_self]

/-- For every measurable control `v : ℕ → [0, 1]` and every initial state `x : ℕ`, the return
time `τ_R` is almost surely finite. -/
theorem ae_returnTimeAfterExit_ne_top_prop5CounterexampleKernel
    (v : ℕ → Set.Icc (0 : ℝ) 1) (hv : Measurable v) (x : ℕ) :
    (controlledChainLaw prop5CounterexampleKernel v hv x)
      {ω | returnTimeAfterExit prop5InnerBall prop5OuterBall ω = ⊤} = 0 := by
  simpa only [ae_iff, not_not] using
    (ae_returnTimeAfterExit_formula_prop5 v hv x).mono fun _ h ↦ h.1

/-- For every measurable control `v : ℕ → [0, 1]` and every initial state `x : ℕ`, the cycle
length `(τ_R).toNat` is integrable under `controlledChainLaw prop5CounterexampleKernel v hv x`. -/
theorem integrable_cycleLength_prop5CounterexampleKernel
    (v : ℕ → Set.Icc (0 : ℝ) 1) (hv : Measurable v) (x : ℕ) :
    Integrable (fun ω ↦ ((returnTimeAfterExit prop5InnerBall prop5OuterBall ω).toNat : ℝ))
      (controlledChainLaw prop5CounterexampleKernel v hv x) := by
  have hae := ae_returnTimeAfterExit_formula_prop5 v hv x
  rcases x with _ | _ | _ | _ | _ | m
  · exact (integrable_const (2 : ℝ)).congr (hae.mono fun ω ⟨_, h01, _, _, _⟩ ↦ by
      dsimp only; rw [h01 (Or.inl rfl)]; norm_num)
  · exact (integrable_const (2 : ℝ)).congr (hae.mono fun ω ⟨_, h01, _, _, _⟩ ↦ by
      dsimp only; rw [h01 (Or.inr rfl)]; norm_num)
  · exact (integrable_const (1 : ℝ)).congr (hae.mono fun ω ⟨_, _, h24, _, _⟩ ↦ by
      dsimp only; rw [h24 (Or.inl rfl)]; norm_num)
  · let A₀ : Set (ℕ → ℕ) := {ω | ω 1 = 0}
    have hA₀ : MeasurableSet A₀ := (measurableSet_singleton 0).preimage (measurable_pi_apply 1)
    by_cases hv0 : (v 3).1 = 0
    · refine (integrable_const (1 : ℝ)).congr (hae.mono fun ω ⟨_, _, _, _, h3x⟩ ↦ ?_)
      rcases h3x rfl with ⟨_, hτ⟩ | ⟨m, hm, _, _⟩
      · dsimp only; rw [hτ]; norm_num
      · exfalso
        have hjump : prop5JumpTarget (v 3) = 0 := by simp [prop5JumpTarget, hv0]
        omega
    · have hv_pos : 0 < (v 3).1 := lt_of_le_of_ne (v 3).2.1 (Ne.symm hv0)
      have hceil_pos : 1 ≤ Nat.ceil (1 / (v 3).1) := Nat.ceil_pos.mpr (one_div_pos.mpr hv_pos)
      let m : ℕ := Nat.ceil (1 / (v 3).1) - 1
      have hm : prop5JumpTarget (v 3) = m + 4 := by
        simp only [prop5JumpTarget, hv0, ↓reduceIte, m]; omega
      refine (((integrable_const (1 : ℝ)).indicator hA₀).add
        ((integrable_const ((m + 2 : ℕ) : ℝ)).indicator hA₀.compl)).congr
        (hae.mono fun ω ⟨_, _, _, _, h3x⟩ ↦ ?_)
      rcases h3x rfl with ⟨h1, hτ⟩ | ⟨m', hm', h1, hτ⟩
      · have hmem : ω ∈ A₀ := h1
        dsimp only; rw [hτ, ENat.toNat_one]; simp [A₀, hmem]
      · obtain rfl : m' = m := by omega
        have hnmem : ω ∉ A₀ := by simp [A₀, h1]
        dsimp only; rw [hτ, ENat.toNat_natCast]; simp [A₀, hnmem]
  · exact (integrable_const (1 : ℝ)).congr (hae.mono fun ω ⟨_, _, h24, _, _⟩ ↦ by
      dsimp only; rw [h24 (Or.inr rfl)]; norm_num)
  · exact (integrable_const ((m + 2 : ℕ) : ℝ)).congr (hae.mono fun ω ⟨_, _, _, h5x, _⟩ ↦ by
      dsimp only; rw [h5x m rfl, ENat.toNat_natCast])

/-- Starting at `x₀ = 3 ∉ R`, the expected cycle length under `prop5LimitControl` equals `1`. -/
theorem integral_cycleLength_prop5LimitControl :
    ∫ ω, ((returnTimeAfterExit prop5InnerBall prop5OuterBall ω).toNat : ℝ)
      ∂(controlledChainLaw prop5CounterexampleKernel prop5LimitControl
        continuous_prop5LimitControl.measurable 3) = 1 := by
  let μ := controlledChainLaw prop5CounterexampleKernel prop5LimitControl
    continuous_prop5LimitControl.measurable 3
  have hae : ∀ᵐ ω ∂μ, ((returnTimeAfterExit prop5InnerBall prop5OuterBall ω).toNat : ℝ) = 1 := by
    refine (ae_returnTimeAfterExit_formula_prop5 prop5LimitControl
      continuous_prop5LimitControl.measurable 3).mono fun ω ⟨_, _, _, _, h3x⟩ ↦ ?_
    rcases h3x rfl with ⟨_, hτ⟩ | ⟨m, hm, _, _⟩
    · rw [hτ, ENat.toNat_one, Nat.cast_one]
    · exfalso; rw [prop5JumpTarget_limit] at hm; omega
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one]
  simp [Measure.real]

/-- Starting at `x₀ = 3 ∉ R`, the expected cycle length under `prop5ApproxControl n` equals `2`
for every `n : ℕ`. -/
theorem integral_cycleLength_prop5ApproxControl (n : ℕ) :
    ∫ ω, ((returnTimeAfterExit prop5InnerBall prop5OuterBall ω).toNat : ℝ)
      ∂(controlledChainLaw prop5CounterexampleKernel (prop5ApproxControl n)
        (continuous_prop5ApproxControl n).measurable 3) = 2 := by
  let u_n := prop5ApproxControl n
  let hu_n := (continuous_prop5ApproxControl n).measurable
  let μ := controlledChainLaw prop5CounterexampleKernel u_n hu_n 3
  let A₀ : Set (ℕ → ℕ) := {ω | ω 1 = 0}
  let A₁ : Set (ℕ → ℕ) := {ω | ω 1 = n + 5}
  have hA₀ : MeasurableSet A₀ := (measurableSet_singleton 0).preimage (measurable_pi_apply 1)
  have hA₁ : MeasurableSet A₁ := (measurableSet_singleton (n + 5)).preimage (measurable_pi_apply 1)
  have hae : ∀ᵐ ω ∂μ,
      ((returnTimeAfterExit prop5InnerBall prop5OuterBall ω).toNat : ℝ) =
        A₀.indicator (fun _ ↦ (1 : ℝ)) ω + A₁.indicator (fun _ ↦ ((n + 3 : ℕ) : ℝ)) ω := by
    refine (ae_returnTimeAfterExit_formula_prop5 u_n hu_n 3).mono fun ω ⟨_, _, _, _, h3x⟩ ↦ ?_
    rcases h3x rfl with ⟨h1, hτ⟩ | ⟨m, hm, h1, hτ⟩
    · have hm0 : ω ∈ A₀ := h1
      have hm1 : ω ∉ A₁ := by simp [A₁, h1]
      rw [hτ]; simp [hm0, hm1]
    · have hjump : prop5JumpTarget (u_n 3) = n + 5 := prop5JumpTarget_approx n 3
      obtain rfl : m = n + 1 := by omega
      have hm0 : ω ∉ A₀ := by simp [A₀, h1]
      have hm1 : ω ∈ A₁ := by simpa [A₁] using h1
      have hcast : ((n + 1 + 2 : ℕ) : ℝ) = ((n + 3 : ℕ) : ℝ) := by push_cast; ring
      rw [hτ, ENat.toNat_natCast, hcast]; simp [hm0, hm1]
  have hstep1 : ∀ y : ℕ, μ {ω | ω 1 = y} = prop5CounterexampleKernel (3, u_n 3) {y} := fun y ↦ by
    dsimp only [μ]
    rw [controlledChainLaw_def, Measure.markovChainLaw_setOf_apply_eq_comp, pow_one,
      Measure.dirac_bind (controlledKernel prop5CounterexampleKernel u_n hu_n).measurable,
      controlledKernel_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hsub : 0 ≤ (1 : ℝ) - 1 / ((n : ℝ) + 2) := sub_nonneg.mpr (prop5ApproxControl n 3).2.2
  have hjump : (if (u_n 3).1 = 0 then 0 else Nat.ceil (1 / (u_n 3).1) + 3) = n + 5 := by
    simpa [prop5JumpTarget] using prop5JumpTarget_approx n 3
  have hμA₀ : μ.real A₀ = 1 - 1 / ((n : ℝ) + 2) := by
    rw [Measure.real, show μ A₀ = prop5CounterexampleKernel (3, u_n 3) {0} from hstep1 0,
      prop5CounterexampleKernel_three, hjump, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, Measure.dirac_apply_of_mem rfl,
      Measure.dirac_apply' _ (measurableSet_singleton 0), Set.indicator_of_notMem (by simp),
      mul_one, mul_zero, add_zero, prop5ApproxControl_apply, ENNReal.toReal_ofReal hsub]
  have hμA₁ : μ.real A₁ = 1 / ((n : ℝ) + 2) := by
    rw [Measure.real, show μ A₁ = prop5CounterexampleKernel (3, u_n 3) {n + 5} from hstep1 (n + 5),
      prop5CounterexampleKernel_three, hjump, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton (n + 5)),
      Set.indicator_of_notMem (by simp), Measure.dirac_apply_of_mem rfl, mul_zero, zero_add,
      mul_one, prop5ApproxControl_apply, ENNReal.toReal_ofReal (by positivity)]
  rw [integral_congr_ae hae,
    integral_add ((integrable_const (1 : ℝ)).indicator hA₀)
      ((integrable_const ((n + 3 : ℕ) : ℝ)).indicator hA₁),
    integral_indicator hA₀, integral_indicator hA₁, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, hμA₀, hμA₁]
  push_cast
  field_simp [hn_pos.ne']
  ring

/-- Complete counterexample to Proposition 5 (`main.tex` lines 455–459) for initial
states outside the inner ball `R`: on the Polish space `E = ℕ` and compact nontrivial action space
`U = [0, 1]`, with concentric open balls `R = Metric.ball 0 (1 / 2) = {0} ⊂ R₁ = Metric.ball 0
(3 / 2) = {0, 1}`, all standing hypotheses `(EC)`, `(ER)`, `(m1)`, pointwise continuous
`u_n → u`, bounded continuous `f_n = f ≡ 1`, and a.s. finite (integrable) return times everywhere
hold, yet at `x₀ = 3 ∉ R`,
`E_3^{u_n}[∑_{i < τ_R} 1] = E_3^{u_n}[τ_R] = 2 → 2 ≠ 1 = E_3^u[τ_R] = E_3^u[∑_{i < τ_R} 1]`. -/
theorem prop5_out_of_R_counterexample :
    PolishSpace ℕ ∧
    CompactSpace (Set.Icc (0 : ℝ) 1) ∧
    Nontrivial (Set.Icc (0 : ℝ) 1) ∧
    IsOpen prop5InnerBall ∧
    IsOpen prop5OuterBall ∧
    MeasurableSet prop5InnerBall ∧
    MeasurableSet prop5OuterBall ∧
    prop5InnerBall = Metric.ball (0 : ℕ) (1 / 2) ∧
    prop5OuterBall = Metric.ball (0 : ℕ) (3 / 2) ∧
    prop5InnerBall = {0} ∧
    prop5OuterBall = {0, 1} ∧
    prop5InnerBall ⊆ prop5OuterBall ∧
    (1 : ℕ) ∈ prop5OuterBall \ prop5InnerBall ∧
    (3 : ℕ) ∉ prop5InnerBall ∧
    (3 : ℕ) ∉ prop5OuterBall ∧
    EmbeddedCycleBound prop5CounterexampleKernel prop5InnerBall prop5OuterBall 4 ∧
    EmbeddedUniformErgodic prop5CounterexampleKernel prop5InnerBall prop5OuterBall 0 ∧
    ControlKernelConverges prop5CounterexampleKernel
      prop5ApproxControl (fun n ↦ (continuous_prop5ApproxControl n).measurable)
      prop5LimitControl continuous_prop5LimitControl.measurable ∧
    Continuous prop5LimitControl ∧
    (∀ n, Continuous (prop5ApproxControl n)) ∧
    (∀ x, Tendsto (fun n ↦ prop5ApproxControl n x) atTop (𝓝 (prop5LimitControl x))) ∧
    (∀ (v : ℕ → Set.Icc (0 : ℝ) 1) (hv : Measurable v) (x : ℕ),
      (controlledChainLaw prop5CounterexampleKernel v hv x)
        {ω | returnTimeAfterExit prop5InnerBall prop5OuterBall ω = ⊤} = 0 ∧
      Integrable (fun ω ↦ ((returnTimeAfterExit prop5InnerBall prop5OuterBall ω).toNat : ℝ))
        (controlledChainLaw prop5CounterexampleKernel v hv x)) ∧
    Continuous (fun _ : ℕ ↦ (1 : ℝ)) ∧
    (∀ y : ℕ, |(fun _ : ℕ ↦ (1 : ℝ)) y| ≤ 1) ∧
    (∀ n,
      (∫ ω, ∑ _ ∈ Finset.range (returnTimeAfterExit prop5InnerBall prop5OuterBall ω).toNat,
          (1 : ℝ)
        ∂(controlledChainLaw prop5CounterexampleKernel (prop5ApproxControl n)
          (continuous_prop5ApproxControl n).measurable 3)) = 2) ∧
    (∫ ω, ∑ _ ∈ Finset.range (returnTimeAfterExit prop5InnerBall prop5OuterBall ω).toNat,
        (1 : ℝ)
      ∂(controlledChainLaw prop5CounterexampleKernel prop5LimitControl
        continuous_prop5LimitControl.measurable 3)) = 1 ∧
    Tendsto
      (fun n ↦ ∫ ω, ∑ _ ∈ Finset.range (returnTimeAfterExit prop5InnerBall prop5OuterBall ω).toNat,
          (1 : ℝ)
        ∂(controlledChainLaw prop5CounterexampleKernel (prop5ApproxControl n)
          (continuous_prop5ApproxControl n).measurable 3))
      atTop (𝓝 2) ∧
    Tendsto
      (fun n ↦ ∫ ω, ((returnTimeAfterExit prop5InnerBall prop5OuterBall ω).toNat : ℝ)
        ∂(controlledChainLaw prop5CounterexampleKernel (prop5ApproxControl n)
          (continuous_prop5ApproxControl n).measurable 3))
      atTop (𝓝 2) ∧
    (∫ ω, ((returnTimeAfterExit prop5InnerBall prop5OuterBall ω).toNat : ℝ)
      ∂(controlledChainLaw prop5CounterexampleKernel prop5LimitControl
        continuous_prop5LimitControl.measurable 3)) = 1 ∧
    (2 : ℝ) ≠ 1 ∧
    (¬ Tendsto
      (fun n ↦ ∫ ω, ∑ _ ∈ Finset.range (returnTimeAfterExit prop5InnerBall prop5OuterBall ω).toNat,
          (1 : ℝ)
        ∂(controlledChainLaw prop5CounterexampleKernel (prop5ApproxControl n)
          (continuous_prop5ApproxControl n).measurable 3))
      atTop
      (𝓝 (∫ ω, ∑ _ ∈ Finset.range (returnTimeAfterExit prop5InnerBall prop5OuterBall ω).toNat,
          (1 : ℝ)
        ∂(controlledChainLaw prop5CounterexampleKernel prop5LimitControl
          continuous_prop5LimitControl.measurable 3)))) ∧
    (¬ Tendsto
      (fun n ↦ ∫ ω, ((returnTimeAfterExit prop5InnerBall prop5OuterBall ω).toNat : ℝ)
        ∂(controlledChainLaw prop5CounterexampleKernel (prop5ApproxControl n)
          (continuous_prop5ApproxControl n).measurable 3))
      atTop
      (𝓝 (∫ ω, ((returnTimeAfterExit prop5InnerBall prop5OuterBall ω).toNat : ℝ)
        ∂(controlledChainLaw prop5CounterexampleKernel prop5LimitControl
          continuous_prop5LimitControl.measurable 3)))) := by
  have hsum_eq : ∀ (v : ℕ → Set.Icc (0 : ℝ) 1) (hv : Measurable v),
      ∫ ω, ∑ _ ∈ Finset.range (returnTimeAfterExit prop5InnerBall prop5OuterBall ω).toNat,
          (1 : ℝ) ∂(controlledChainLaw prop5CounterexampleKernel v hv 3) =
      ∫ ω, ((returnTimeAfterExit prop5InnerBall prop5OuterBall ω).toNat : ℝ)
        ∂(controlledChainLaw prop5CounterexampleKernel v hv 3) := fun v hv ↦ by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have htend_len : Tendsto
      (fun n ↦ ∫ ω, ((returnTimeAfterExit prop5InnerBall prop5OuterBall ω).toNat : ℝ)
        ∂(controlledChainLaw prop5CounterexampleKernel (prop5ApproxControl n)
          (continuous_prop5ApproxControl n).measurable 3)) atTop (𝓝 2) := by
    simp only [integral_cycleLength_prop5ApproxControl]; exact tendsto_const_nhds
  have htend_sum : Tendsto
      (fun n ↦ ∫ ω, ∑ _ ∈ Finset.range (returnTimeAfterExit prop5InnerBall prop5OuterBall ω).toNat,
          (1 : ℝ) ∂(controlledChainLaw prop5CounterexampleKernel (prop5ApproxControl n)
          (continuous_prop5ApproxControl n).measurable 3)) atTop (𝓝 2) := by
    simp only [hsum_eq, integral_cycleLength_prop5ApproxControl]; exact tendsto_const_nhds
  have hsum_lim :
      ∫ ω, ∑ _ ∈ Finset.range (returnTimeAfterExit prop5InnerBall prop5OuterBall ω).toNat,
          (1 : ℝ) ∂(controlledChainLaw prop5CounterexampleKernel prop5LimitControl
          continuous_prop5LimitControl.measurable 3) = 1 := by
    rw [hsum_eq, integral_cycleLength_prop5LimitControl]
  refine ⟨inferInstance, inferInstance, inferInstance,
    isOpen_prop5InnerBall, isOpen_prop5OuterBall,
    measurableSet_prop5InnerBall, measurableSet_prop5OuterBall,
    prop5InnerBall_def, prop5OuterBall_def, prop5InnerBall_eq, prop5OuterBall_eq,
    prop5InnerBall_subset_outer, one_mem_prop5OuterBall_sdiff,
    three_notMem_prop5InnerBall, three_notMem_prop5OuterBall,
    embeddedCycleBound_prop5CounterexampleKernel,
    embeddedUniformErgodic_prop5CounterexampleKernel,
    controlKernelConverges_prop5CounterexampleKernel,
    continuous_prop5LimitControl, continuous_prop5ApproxControl,
    tendsto_prop5ApproxControl_pointwise,
    fun v hv x ↦ ⟨ae_returnTimeAfterExit_ne_top_prop5CounterexampleKernel v hv x,
      integrable_cycleLength_prop5CounterexampleKernel v hv x⟩,
    continuous_const, fun _ ↦ by norm_num,
    fun n ↦ by rw [hsum_eq, integral_cycleLength_prop5ApproxControl n],
    hsum_lim, htend_sum, htend_len, integral_cycleLength_prop5LimitControl, by norm_num,
    fun hbad ↦ by
      rw [hsum_lim] at hbad
      exact absurd (tendsto_nhds_unique htend_sum hbad) (by norm_num),
    fun hbad ↦ by
      rw [integral_cycleLength_prop5LimitControl] at hbad
      exact absurd (tendsto_nhds_unique htend_len hbad) (by norm_num)⟩

end Proposition5Counterexample

end Papers.arxiv_2412_00587
