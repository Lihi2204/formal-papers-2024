module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Eslava, Sergio I. López, Marco L.
   Ortiz, "A degree-biased cutting process for random recursive trees", arXiv:2408.05168,
   https://arxiv.org/abs/2408.05168. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.BarrierWalk.CauchyLimit
public import PaperLib.Probability.RandomWalk.BarrierWalk.SlowlyVaryingMean
public import Papers.arxiv_2408_05168.Defs
public import Papers.arxiv_2408_05168.SplittingAndSize

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Barrier Random Walks and Uniform Random Cuts on Random Recursive Trees

Formalization of Section 2 (`\label{sec: Jumps}`) and Section 2.1 (`\label{sec: Xn}`) of Laura
Eslava, Sergio I. López, and Marco L. Ortiz, *A degree-biased cutting process for random recursive
trees*, `arXiv:2408.05168v2` (`arXiv:2408.05168`), under standard Lean axioms:

1. **Proposition 2.1 (`\label{prop: esp Mn}`)**: first-order expectation asymptotics
   $\mathbf{E}[M_n] \sim n / \ell(n)$ and weak law of large numbers $M_n / \mathbf{E}[M_n] \to 1$
   in probability for barrier walks with slowly varying truncated mean.
2. **Repaired Proposition 2.2 (`\label{prop: conv Mn}`) and literal counterexample**: Cauchy-domain
   distributional and characteristic-function convergence to the spectrally negative $1$-stable
   law under the restored second-order centering condition
   $(n - \varphi(b(n)) + \gamma c(b(n))) / c(b(n)) \to 0$, together with an everywhere-positive
   counterexample showing that the literal conditions (i)--(iii) alone are insufficient.
3. **Uniform random cuts (`\label{sec: Xn}`)**: single uniform edge-cut size $\xi^{(n)}$
   (`\eqref{eq: jump xi}`), uniform splitting of the remaining tree, conditional identification
   with the Cauchy-tail law $\mathbf{P}(\xi = k \mid \xi < n)$ (`\eqref{eq: z}`), sequential
   uniform cutting process $X_n$ with exact distributional equality $X_n \stackrel{d}{=} M_n$,
   and recovery of `\eqref{eq: esp Xn}` and `\eqref{eq: conv Xn}` for both $M_n$ and $X_n$.

## Main declarations

- Section 2 (`prop_esp_Mn`, `prop_conv_Mn_repaired`, `prop_conv_Mn_literal_counterexample`).
- Single uniform cut (`uniformCutSubtreeFinset`, `oneCutUniformSize`, `oneCutUniformRootSize`,
  `oneCutMeasure_uniformSize_eq`, `map_cond_oneCutMeasure_uniformRoot_eq_rrtMeasure`,
  `cauchyTailPMF_cond_Iio_eq_uniformSize`).

## Source correspondence

- `\label{prop: esp Mn}`, `\label{prop: conv Mn}`, `\label{eq: jump xi}`, `\label{eq: z}`,
  `\label{eq: esp Xn}`, `\label{eq: conv Xn}` in `Arxive2.tex`.
-/

public section

namespace Papers.arxiv_2408_05168

open Asymptotics Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Nat Topology

/-! ### 1. Proposition 2.1 (`\label{prop: esp Mn}`): Slowly Varying Mean and WLLN for $M_n$ -/

/-- **Proposition 2.1 (`\label{prop: esp Mn}`, expectation asymptotics)**: for i.i.d.
almost-surely positive integer steps `ξ` whose truncated mean sequence satisfies
`∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ ξ 0 ω} ~ ℓ(n)` with `ℓ` slowly varying,
`E[barrierJumpCount ξ n] ~ n / ℓ(n)` as `n → ∞`. -/
theorem prop_esp_Mn_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ P) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (hm : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ ξ 0 ω}) ~[atTop]
      (fun n : ℕ ↦ ℓ (n : ℝ))) :
    (fun n : ℕ ↦ ∫ ω, (barrierJumpCount ξ n ω : ℝ) ∂P) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) / ℓ (n : ℝ)) :=
  ProbabilityTheory.integral_barrierJumpCount_isEquivalent hmeas hindep hid hpos hℓ hm

/-- **Proposition 2.1 (`\label{prop: esp Mn}`, tail probability form)**: for every `ε > 0`,
`P(|barrierJumpCount ξ n / E[barrierJumpCount ξ n] - 1| ≥ ε) → 0` as `n → ∞`. -/
theorem prop_esp_Mn_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ P) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (hm : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ ξ 0 ω}) ~[atTop]
      (fun n : ℕ ↦ ℓ (n : ℝ))) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      |(barrierJumpCount ξ n ω : ℝ) / (∫ ω', (barrierJumpCount ξ n ω' : ℝ) ∂P) - 1|})
      atTop (𝓝 0) :=
  ProbabilityTheory.tendsto_measureReal_abs_barrierJumpCount_div_integral_sub_one
    hmeas hindep hid hpos hℓ hm hε

/-- **Proposition 2.1 (`\label{prop: esp Mn}`, convergence in probability)**:
`barrierJumpCount ξ n / E[barrierJumpCount ξ n] → 1` in probability (`TendstoInMeasure`). -/
theorem prop_esp_Mn_inMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ P) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (hm : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ ξ 0 ω}) ~[atTop]
      (fun n : ℕ ↦ ℓ (n : ℝ))) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (barrierJumpCount ξ n ω : ℝ) / ∫ ω', (barrierJumpCount ξ n ω' : ℝ) ∂P)
      atTop (fun _ ↦ (1 : ℝ)) :=
  ProbabilityTheory.tendstoInMeasure_barrierJumpCount_div_integral hmeas hindep hid hpos hℓ hm

/-- **Proposition 2.1 (`\label{prop: esp Mn}`)**: combined statement of
$\mathbf{E}[M_n] \sim n / \ell(n)$ and $M_n / \mathbf{E}[M_n] \stackrel{p}{\longrightarrow} 1$. -/
theorem prop_esp_Mn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ P) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (hm : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, P.real {ω | j ≤ ξ 0 ω}) ~[atTop]
      (fun n : ℕ ↦ ℓ (n : ℝ))) :
    ((fun n : ℕ ↦ ∫ ω, (barrierJumpCount ξ n ω : ℝ) ∂P) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) / ℓ (n : ℝ))) ∧
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (barrierJumpCount ξ n ω : ℝ) / ∫ ω', (barrierJumpCount ξ n ω' : ℝ) ∂P)
      atTop (fun _ ↦ (1 : ℝ)) :=
  ⟨prop_esp_Mn_expectation hmeas hindep hid hpos hℓ hm,
   prop_esp_Mn_inMeasure hmeas hindep hid hpos hℓ hm⟩

/-! ### 2. Repaired Proposition 2.2 (`\label{prop: conv Mn}`) and Literal Counterexample -/

/-- **Repaired Proposition 2.2 (`\label{prop: conv Mn}`, distributional limit)**: under i.i.d.
almost-surely positive integer steps with `P(ξ₀ ≥ n) ~ ℓ(n) / n`, `hb_pos`, `hc_lim`,
`φ(b(x)) ~ x`, `a(x) ~ x⁻¹ b(x) c(b(x))`, and the restored second-order centering condition
`(n - φ(b(n)) + γ c(b(n))) / c(b(n)) → 0`, the normalized barrier jump count
`(barrierJumpCount ξ n - b(n)) / a(n)` converges in distribution to `spectrallyNegOneStableMeasure`.
Note that `E[ξ₀] = ∞` and `b(φ(x)) ~ x` are not needed once `hb_phi` and `hcenter` hold, so they
are omitted here. -/
theorem prop_conv_Mn_repaired {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ P) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ ξ 0 ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {a b c : ℝ → ℝ} (hb_pos : ∀ᶠ x in atTop, 0 < b x)
    (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (ξ 0 ω : ℝ)}) atTop (𝓝 1))
    (hb_phi : (fun x : ℝ ↦ cauchyDrift P (ξ 0) c (b x)) ~[atTop] id)
    (ha_equiv : a ~[atTop] (fun x : ℝ ↦ x⁻¹ * b x * c (b x)))
    (hcenter : Tendsto (fun n : ℕ ↦ ((n : ℝ) - cauchyDrift P (ξ 0) c (b (n : ℝ)) +
      Real.eulerMascheroniConstant * c (b (n : ℝ))) / c (b (n : ℝ))) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦ ((barrierJumpCount ξ n ω : ℝ) - b (n : ℝ)) / a (n : ℝ))
      atTop id (fun _ ↦ P) spectrallyNegOneStableMeasure :=
  ProbabilityTheory.tendstoInDistribution_barrierJumpCount_cauchyDomain
    hmeas hindep hid hpos hℓ htail hb_pos hc_lim hb_phi ha_equiv hcenter

/-- **Repaired Proposition 2.2 (`\label{prop: conv Mn}`, characteristic-function limit)**: under
the hypotheses of `prop_conv_Mn_repaired`, the characteristic function of
`(barrierJumpCount ξ n - b(n)) / a(n)` converges pointwise to
`exp (i t log |t| - (π / 2) |t|)`. -/
theorem prop_conv_Mn_charFun_repaired {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ P) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hpos : ∀ᵐ ω ∂P, 1 ≤ ξ 0 ω) {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (htail : (fun n : ℕ ↦ P.real {ω | n ≤ ξ 0 ω}) ~[atTop] (fun n : ℕ ↦ ℓ (n : ℝ) / (n : ℝ)))
    {a b c : ℝ → ℝ} (hb_pos : ∀ᶠ x in atTop, 0 < b x)
    (hc_lim : Tendsto (fun x : ℝ ↦ x * P.real {ω | c x ≤ (ξ 0 ω : ℝ)}) atTop (𝓝 1))
    (hb_phi : (fun x : ℝ ↦ cauchyDrift P (ξ 0) c (b x)) ~[atTop] id)
    (ha_equiv : a ~[atTop] (fun x : ℝ ↦ x⁻¹ * b x * c (b x)))
    (hcenter : Tendsto (fun n : ℕ ↦ ((n : ℝ) - cauchyDrift P (ξ 0) c (b (n : ℝ)) +
      Real.eulerMascheroniConstant * c (b (n : ℝ))) / c (b (n : ℝ))) atTop (𝓝 0))
    (t : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun (P.map
        (fun ω ↦ ((barrierJumpCount ξ n ω : ℝ) - b (n : ℝ)) / a (n : ℝ))) t)
      atTop (𝓝 (Complex.exp (Complex.I * t * Real.log |t| - (Real.pi / 2 : ℝ) * |t|))) :=
  ProbabilityTheory.tendsto_charFun_barrierJumpCount_cauchyDomain
    hmeas hindep hid hpos hℓ htail hb_pos hc_lim hb_phi ha_equiv hcenter t

/-- Everywhere-positive auxiliary scale $c(x) = \max(x, 1)$. -/
noncomputable def c_bad (x : ℝ) : ℝ := max x 1
lemma c_bad_def : c_bad = fun x : ℝ ↦ max x 1 := by rfl
@[simp] lemma c_bad_apply (x : ℝ) : c_bad x = max x 1 := by rfl

/-- Everywhere-positive first-order shift $b(x) = \max(x / \ln \max(x, e^2), 1)$. -/
noncomputable def b_bad (x : ℝ) : ℝ := max (x / Real.log (max x (Real.exp 2))) 1
lemma b_bad_def : b_bad = fun x : ℝ ↦ max (x / Real.log (max x (Real.exp 2))) 1 := by rfl
@[simp] lemma b_bad_apply (x : ℝ) : b_bad x = max (x / Real.log (max x (Real.exp 2))) 1 := by rfl

/-- Everywhere-positive scale $a(x) = \max(x / (\ln \max(x, e^2))^2, 1)$. -/
noncomputable def a_bad (x : ℝ) : ℝ := max (x / (Real.log (max x (Real.exp 2))) ^ 2) 1
lemma a_bad_def : a_bad = fun x : ℝ ↦ max (x / (Real.log (max x (Real.exp 2))) ^ 2) 1 := by rfl
@[simp] lemma a_bad_apply (x : ℝ) :
    a_bad x = max (x / (Real.log (max x (Real.exp 2))) ^ 2) 1 := by rfl

private lemma exp_two_gt_one : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)

private lemma b_bad_eq_of_exp_two_le {x : ℝ} (hx : Real.exp 2 ≤ x) :
    b_bad x = x / Real.log x := by
  have hx1 := exp_two_gt_one.trans_le hx; have hlog := Real.log_pos hx1
  rw [b_bad_apply, max_eq_left hx, max_eq_left ((one_le_div hlog).mpr
    ((Real.log_le_sub_one_of_pos (zero_lt_one.trans hx1)).trans (by linarith)))]

private lemma a_bad_eq_of_exp_two_le {x : ℝ} (hx : Real.exp 2 ≤ x) :
    a_bad x = x / (Real.log x) ^ 2 := by
  have hx1 := exp_two_gt_one.trans_le hx
  have hlog := Real.log_pos hx1
  have hsum := Real.sum_le_exp_of_nonneg hlog.le 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, div_one,
    show (2 : ℕ)! = 2 by decide, show (3 : ℕ)! = 6 by decide] at hsum; push_cast at hsum
  have hsq : (Real.log x) ^ 2 ≤ x := by
    nlinarith [Real.exp_log (zero_lt_one.trans hx1),
      show 0 ≤ Real.log x * (Real.log x - 2) ^ 2 + (Real.log x) ^ 2 + 2 * Real.log x + 6 by
        positivity]
  rw [a_bad_apply, max_eq_left hx,
    max_eq_left ((one_le_div (sq_pos_of_pos hlog)).mpr hsq)]

private lemma cauchyTailIID_map_eval (i : ℕ) :
    cauchyTailIIDMeasure.map (fun ω : ℕ → ℕ ↦ ω i) = cauchyTailPMF.toMeasure := by
  rw [cauchyTailIIDMeasure_def, Measure.infinitePi_map_eval]

private lemma tendsto_x_div_log_atTop_local : Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop := by
  have h_inv : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  have h_pos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x / x :=
    (Real.tendsto_log_atTop.eventually_gt_atTop 0).mp
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx hL ↦ div_pos hL hx)
  exact (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨h_inv, h_pos⟩)).congr
    fun _ ↦ inv_div _ _

/-- **Everywhere-positive counterexample to literal Proposition 2.2 (`\label{prop: conv Mn}`)**:
on `(ℕ → ℕ, cauchyTailIIDMeasure)` with `ξ i ω = ω i`, the everywhere-positive functions `a_bad`,
`b_bad`, `c_bad` satisfy `P(ξ₀ ≥ n) = 1 / n`, `E[ξ₀] = ∞`, and all literal conditions (i)--(iii)
of Proposition 2.2, yet `(barrierJumpCount ξ n - b_bad n) / a_bad n` diverges to `+∞` in
probability and fails to converge in distribution to any probability law on `ℝ`. -/
theorem prop_conv_Mn_literal_counterexample :
    let ξ : ℕ → (ℕ → ℕ) → ℕ := fun i ω ↦ ω i
    let drift : ℝ → ℝ := cauchyDrift cauchyTailIIDMeasure (ξ 0) c_bad
    (∀ x : ℝ, 0 < a_bad x ∧ 0 < b_bad x ∧ 0 < c_bad x) ∧
    (¬ Integrable (fun ω ↦ (ξ 0 ω : ℝ)) cauchyTailIIDMeasure) ∧
    ((fun n : ℕ ↦ cauchyTailIIDMeasure.real {ω | n ≤ ξ 0 ω}) ~[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ))) ∧
    Tendsto (fun x : ℝ ↦ x * cauchyTailIIDMeasure.real {ω | c_bad x ≤ (ξ 0 ω : ℝ)})
      atTop (𝓝 1) ∧
    ((fun x : ℝ ↦ drift (b_bad x)) ~[atTop] id) ∧
    ((fun x : ℝ ↦ b_bad (drift x)) ~[atTop] id) ∧
    (a_bad ~[atTop] (fun x : ℝ ↦ x⁻¹ * b_bad x * c_bad (b_bad x))) ∧
    (∀ K : ℝ, Tendsto (fun n : ℕ ↦ cauchyTailIIDMeasure.real
      {ω | ((barrierJumpCount ξ n ω : ℝ) - b_bad (n : ℝ)) / a_bad (n : ℝ) ≤ K})
      atTop (𝓝 0)) ∧
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      (Z : Ω' → ℝ), ¬ TendstoInDistribution
        (fun (n : ℕ) (ω : ℕ → ℕ) ↦
          ((barrierJumpCount ξ n ω : ℝ) - b_bad (n : ℝ)) / a_bad (n : ℝ))
        atTop Z (fun _ ↦ cauchyTailIIDMeasure) P') := by
  intro ξ drift
  let b_raw : ℝ → ℝ := fun x ↦ x / Real.log x
  let a_raw : ℝ → ℝ := fun x ↦ x / (Real.log x) ^ 2
  let drift_raw : ℝ → ℝ := cauchyDrift cauchyTailIIDMeasure (ξ 0) id
  rcases ProbabilityTheory.not_tendstoInDistribution_cauchyTailIID_barrierJumpCount_unshifted with
    ⟨hc_raw, hφb_raw, hbφ_raw, ha_raw, hK_raw, hno_raw⟩
  have hc_eq : c_bad =ᶠ[atTop] id :=
    eventually_ge_atTop (Real.exp 2) |>.mono fun _ hx ↦ max_eq_left (exp_two_gt_one.le.trans hx)
  have hb_eq : b_bad =ᶠ[atTop] b_raw :=
    eventually_ge_atTop (Real.exp 2) |>.mono fun _ hx ↦ b_bad_eq_of_exp_two_le hx
  have ha_eq : a_bad =ᶠ[atTop] a_raw :=
    eventually_ge_atTop (Real.exp 2) |>.mono fun _ hx ↦ a_bad_eq_of_exp_two_le hx
  have hφ_eq : drift =ᶠ[atTop] drift_raw := eventually_ge_atTop (Real.exp 2) |>.mono fun x hx ↦ by
    dsimp only [drift, drift_raw]
    rw [cauchyDrift_apply, cauchyDrift_apply, c_bad_apply, max_eq_left (exp_two_gt_one.le.trans hx)]
    rfl
  have hb_top : Tendsto b_bad atTop atTop := tendsto_x_div_log_atTop_local.congr' hb_eq.symm
  have hφ_top : Tendsto drift_raw atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    have h_int : ∀ x : ℝ, ∫ y in (0 : ℝ)..x, cauchyTailIIDMeasure.real {ω | y < (ξ 0 ω : ℝ)} =
        ∫ y in (0 : ℝ)..x, cauchyTailPMF.toMeasure.real {k : ℕ | y < (k : ℝ)} := fun x ↦
      intervalIntegral.integral_congr fun y _ ↦ by
        rw [show {ω : ℕ → ℕ | y < (ξ 0 ω : ℝ)} = (fun ω ↦ ω 0) ⁻¹' {k : ℕ | y < (k : ℝ)} from rfl,
          ← map_measureReal_apply (measurable_pi_apply 0) MeasurableSet.of_discrete,
          cauchyTailIID_map_eval 0]
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      ProbabilityTheory.tendsto_truncatedMean_cauchyTailPMF_atTop.eventually_ge_atTop 1]
      with x hx h1
    dsimp only [drift_raw]; rw [cauchyDrift_apply]; dsimp only [id_eq]
    rw [h_int x]; change x ≤ x * _; nlinarith
  refine ⟨fun _ ↦ ⟨lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      lt_of_lt_of_le zero_lt_one (le_max_right _ _), lt_of_lt_of_le zero_lt_one (le_max_right _ _)⟩,
    ProbabilityTheory.not_integrable_cauchyTailIID_eval_zero,
    Asymptotics.IsEquivalent.refl.congr_left (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
      dsimp only
      rw [show {ω : ℕ → ℕ | n ≤ ξ 0 ω} = (fun ω ↦ ω 0) ⁻¹' Set.Ici n from rfl,
        ← map_measureReal_apply (measurable_pi_apply 0) measurableSet_Ici,
        cauchyTailIID_map_eval 0]
      exact (cauchyTailPMF_toMeasure_real_Ici hn).symm),
    hc_raw.congr' (hc_eq.mono fun x hx ↦
      congrArg (fun u : ℝ ↦ x * cauchyTailIIDMeasure.real {ω | u ≤ (ξ 0 ω : ℝ)}) hx.symm),
    hφb_raw.congr_left (hb_eq.mp (tendsto_x_div_log_atTop_local.eventually_ge_atTop (Real.exp 2)
      |>.mono fun x h2 hbx ↦ by
        dsimp only [drift, drift_raw]
        rw [hbx, cauchyDrift_apply, cauchyDrift_apply, c_bad_apply,
          max_eq_left (exp_two_gt_one.le.trans h2)])),
    hbφ_raw.congr_left (hφ_eq.mp (hφ_top.eventually_ge_atTop (Real.exp 2) |>.mono
      fun x htop hφx ↦ by
        change drift_raw x / Real.log (drift_raw x) = b_bad (drift x)
        rw [← hφx, ← b_bad_eq_of_exp_two_le (hφx ▸ htop)])),
    (ha_eq.symm.isEquivalent.symm.trans ha_raw).congr_right
      (hb_eq.mp (hb_top.eventually_ge_atTop (Real.exp 2) |>.mono fun x htop hbx ↦ by
        change x⁻¹ * b_raw x * b_raw x = x⁻¹ * b_bad x * c_bad (b_bad x)
        rw [← hbx, c_bad_apply, max_eq_left (exp_two_gt_one.le.trans htop)])),
    fun K ↦ (hK_raw K).congr' (tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 2)
      |>.mono fun n hn ↦ by
        dsimp only; rw [← b_bad_eq_of_exp_two_le hn, ← a_bad_eq_of_exp_two_le hn]),
    fun Z hconv ↦ hno_raw Z
      { forall_aemeasurable := fun n ↦
          ((((measurable_of_countable (f := (Nat.cast : ℕ → ℝ))).comp
            (measurable_barrierJumpCount measurable_pi_apply n)).sub_const _).div_const
              _).aemeasurable
        aemeasurable_limit := hconv.aemeasurable_limit
        tendsto := hconv.tendsto.congr'
          (tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 2) |>.mono fun n hn ↦ by
            ext : 1; congr 2; ext ω
            rw [b_bad_eq_of_exp_two_le hn, a_bad_eq_of_exp_two_le hn]) }⟩

/-! ### 3. Section 2.1 (`\label{sec: Xn}`): Single Uniform Cut and Splitting Property -/

/-- Vertex set of the subtree removed by a uniform cut along edge `e` in `t : RecursiveTree n`:
the descendant sector `cutSubtreeFinsetOfVertex t (cutUpperVertex e)` rooted at the upper endpoint
`v₂ = cutUpperVertex e`. -/
noncomputable def uniformCutSubtreeFinset {n : ℕ} (t : RecursiveTree n)
    (e : Sym2 (Set.Icc 1 n)) : Finset (Set.Icc 1 n) :=
  cutSubtreeFinsetOfVertex t (cutUpperVertex e)

lemma uniformCutSubtreeFinset_def {n : ℕ} :
    @uniformCutSubtreeFinset n =
      fun t e ↦ cutSubtreeFinsetOfVertex t (cutUpperVertex e) := by rfl

@[simp] lemma mem_uniformCutSubtreeFinset {n : ℕ} [Nonempty (Set.Icc 1 n)]
    (t : RecursiveTree n) (e : Sym2 (Set.Icc 1 n)) (x : Set.Icc 1 n) :
    x ∈ uniformCutSubtreeFinset t e ↔
      x ∈ t.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n)) (cutUpperVertex e) :=
  mem_cutSubtreeFinsetOfVertex t (cutUpperVertex e) x

/-- Number of vertices $\xi^{(n)}$ removed by a single uniform edge cut `ω : OneCutSpace n`. -/
noncomputable def oneCutUniformSize {n : ℕ} (ω : OneCutSpace n) : ℕ :=
  (uniformCutSubtreeFinset ω.1.1 ω.1.2).card

lemma oneCutUniformSize_def {n : ℕ} :
    @oneCutUniformSize n = fun ω ↦ (uniformCutSubtreeFinset ω.1.1 ω.1.2).card := by rfl

@[simp] lemma oneCutUniformSize_apply {n : ℕ} (ω : OneCutSpace n) :
    oneCutUniformSize ω = (cutSubtreeFinsetOfVertex ω.1.1 (cutUpperVertex ω.1.2)).card := by rfl

/-- Number of vertices remaining in the root subtree after a single uniform edge cut. -/
noncomputable def oneCutUniformRootSize {n : ℕ} (ω : OneCutSpace n) : ℕ :=
  n - oneCutUniformSize ω

lemma oneCutUniformRootSize_def {n : ℕ} :
    @oneCutUniformRootSize n = fun ω ↦ n - oneCutUniformSize ω := by rfl

@[simp] lemma oneCutUniformRootSize_apply {n : ℕ} (ω : OneCutSpace n) :
    oneCutUniformRootSize ω = n - oneCutUniformSize ω := by rfl

/-- Every uniform edge cut removes at least `1` vertex (`cutUpperVertex ω.1.2`). -/
theorem one_le_oneCutUniformSize {n : ℕ} (ω : OneCutSpace n) : 1 ≤ oneCutUniformSize ω := by
  let _inst : Nonempty (Set.Icc 1 n) := ω.1.1.2.nonempty
  exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨cutUpperVertex ω.1.2,
    (mem_cutSubtreeFinsetOfVertex _ _ _).mpr (ω.1.1.2.isTree.self_mem_sector _ _)⟩)

/-- Every uniform edge cut leaves the root vertex `1` untouched, so `oneCutUniformSize ω < n`. -/
theorem oneCutUniformSize_lt {n : ℕ} (ω : OneCutSpace n) : oneCutUniformSize ω < n := by
  let _inst : Nonempty (Set.Icc 1 n) := ω.1.1.2.nonempty
  have hr : SimpleGraph.minVertex (Set.Icc 1 n) ∉
      cutSubtreeFinsetOfVertex ω.1.1 (cutUpperVertex ω.1.2) := by
    rw [mem_cutSubtreeFinsetOfVertex]
    exact ω.1.1.2.isTree.root_mem_compl_sector
      (cutUpperVertex_ne_minVertex ((mem_treeEdgeFinset ω.1.1).mp ω.2))
  have hsub : cutSubtreeFinsetOfVertex ω.1.1 (cutUpperVertex ω.1.2) ⊂ Finset.univ :=
    Finset.ssubset_univ_iff.mpr fun huniv ↦ hr (huniv.symm ▸ Finset.mem_univ _)
  simpa [oneCutUniformSize_apply, card_vertexSet] using Finset.card_lt_card hsub

/-- Every uniform edge cut leaves at least `1` vertex in the root subtree. -/
theorem one_le_oneCutUniformRootSize {n : ℕ} (ω : OneCutSpace n) :
    1 ≤ oneCutUniformRootSize ω := by
  have hlt := oneCutUniformSize_lt ω; rw [oneCutUniformRootSize_apply]; omega

/-- Every uniform edge cut leaves strictly fewer than `n` vertices in the root subtree. -/
theorem oneCutUniformRootSize_lt {n : ℕ} (ω : OneCutSpace n) :
    oneCutUniformRootSize ω < n := by
  have h1 := one_le_oneCutUniformSize ω; have hlt := oneCutUniformSize_lt ω
  rw [oneCutUniformRootSize_apply]; omega

private noncomputable def oneCutEquivPointed {n : ℕ} (hn : 1 ≤ n) :
    OneCutSpace n ≃ {p : RecursiveTree n × Set.Icc 1 n // p.2 ≠ rootVertex n hn} :=
  let _inst : Nonempty (Set.Icc 1 n) := nonempty_vertexSet hn
  { toFun := fun ω ↦ ⟨(ω.1.1, cutUpperVertex ω.1.2), by
      rw [← minVertex_vertexSet_eq_rootVertex n hn]
      exact cutUpperVertex_ne_minVertex ((mem_treeEdgeFinset ω.1.1).mp ω.2)⟩
    invFun := fun p ↦
      let e := (edgeFinsetEquivNonRoot p.1.1).symm
        ⟨p.1.2, by rw [minVertex_vertexSet_eq_rootVertex n hn]; exact p.2⟩
      ⟨(p.1.1, e.1), e.2⟩
    left_inv := fun ω ↦ Subtype.ext (Prod.ext rfl (by
      have hw : (⟨cutUpperVertex ω.1.2,
          cutUpperVertex_ne_minVertex ((mem_treeEdgeFinset ω.1.1).mp ω.2)⟩ :
          {w : Set.Icc 1 n // w ≠ SimpleGraph.minVertex (Set.Icc 1 n)}) =
          edgeFinsetEquivNonRoot ω.1.1 ⟨ω.1.2, ω.2⟩ :=
        Subtype.ext (edgeFinsetEquivNonRoot_apply_val ω.1.1 ⟨ω.1.2, ω.2⟩).symm
      dsimp only; rw [hw]
      exact congrArg Subtype.val ((edgeFinsetEquivNonRoot ω.1.1).symm_apply_apply _)))
    right_inv := fun p ↦ Subtype.ext (Prod.ext rfl (by
      dsimp only
      let w : {w : Set.Icc 1 n // w ≠ SimpleGraph.minVertex (Set.Icc 1 n)} :=
        ⟨p.1.2, by rw [minVertex_vertexSet_eq_rootVertex n hn]; exact p.2⟩
      rw [← edgeFinsetEquivNonRoot_apply_val p.1.1 ((edgeFinsetEquivNonRoot p.1.1).symm w),
        (edgeFinsetEquivNonRoot p.1.1).apply_symm_apply w])) }

private lemma oneCutEquivPointed_apply_val {n : ℕ} (hn : 1 ≤ n) (ω : OneCutSpace n) :
    (oneCutEquivPointed hn ω).1 = (ω.1.1, cutUpperVertex ω.1.2) := by rfl

private noncomputable def oneCutUniformSizeEquiv {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    {ω : OneCutSpace n // oneCutUniformSize ω = k} ≃
      {S : Finset (Set.Icc 1 n) // S.card = k + 1} × RecursiveTree k × RecursiveTree (n - k) :=
  let hn : 1 ≤ n := by omega
  let e1 : {ω : OneCutSpace n // oneCutUniformSize ω = k} ≃
      {p : RecursiveTree n × Set.Icc 1 n //
        p.2 ≠ rootVertex n hn ∧ (cutSubtreeFinsetOfVertex p.1 p.2).card = k} :=
    { toFun := fun ω ↦ ⟨(oneCutEquivPointed hn ω.1).1, (oneCutEquivPointed hn ω.1).2, ω.2⟩
      invFun := fun p ↦ ⟨(oneCutEquivPointed hn).symm ⟨p.1, p.2.1⟩, by
        have happ := (oneCutEquivPointed_apply_val hn _).symm.trans
          (congrArg Subtype.val ((oneCutEquivPointed hn).apply_symm_apply ⟨p.1, p.2.1⟩))
        have h1 : ((oneCutEquivPointed hn).symm ⟨p.1, p.2.1⟩).1.1 = p.1.1 :=
          congrArg Prod.fst happ
        have h2 : cutUpperVertex ((oneCutEquivPointed hn).symm ⟨p.1, p.2.1⟩).1.2 = p.1.2 :=
          congrArg Prod.snd happ
        rw [oneCutUniformSize_apply, h1, h2]; exact p.2.2⟩
      left_inv := fun ω ↦ Subtype.ext ((oneCutEquivPointed hn).symm_apply_apply ω.1)
      right_inv := fun p ↦ Subtype.ext (congrArg
        (Subtype.val : {q : RecursiveTree n × Set.Icc 1 n // q.2 ≠ rootVertex n hn} → _)
        ((oneCutEquivPointed hn).apply_symm_apply ⟨p.1, p.2.1⟩)) }
  e1.trans (pointedIncreasingTreeEquiv hk1 hkn)

private lemma relabelToIccOfCardEq_comp {V : Type*} [Fintype V] [LinearOrder V] {m₁ m₂ : ℕ}
    (hm₁ : Fintype.card V = m₁) (hm₂ : Fintype.card (Set.Icc 1 m₁) = m₂)
    (T : SimpleGraph.IncreasingTree V) :
    relabelToIccOfCardEq hm₂ (relabelToIccOfCardEq hm₁ T) =
      relabelToIccOfCardEq (hm₁.trans ((card_vertexSet m₁).symm.trans hm₂)) T := by
  have heq : (orderIsoIccOfCardEq hm₂).trans (orderIsoIccOfCardEq hm₁) =
      orderIsoIccOfCardEq (hm₁.trans ((card_vertexSet m₁).symm.trans hm₂)) := orderIso_unique _ _
  ext u v; simp [← OrderIso.trans_apply, heq]

private lemma relabelToIccOfCardEq_irrel {V : Type*} [LinearOrder V] {inst₁ inst₂ : Fintype V}
    {m : ℕ} (h₁ : @Fintype.card V inst₁ = m) (h₂ : @Fintype.card V inst₂ = m)
    (T : SimpleGraph.IncreasingTree V) :
    @relabelToIccOfCardEq V inst₁ _ m h₁ T = @relabelToIccOfCardEq V inst₂ _ m h₂ T := by
  have hiso : @orderIsoIccOfCardEq V inst₁ _ m h₁ = @orderIsoIccOfCardEq V inst₂ _ m h₂ :=
    orderIso_unique _ _
  ext u v
  rw [@relabelToIccOfCardEq_apply_val V inst₁, @relabelToIccOfCardEq_apply_val V inst₂, hiso]

private noncomputable def uniformCutComplRelabeled {V : Type*} [Fintype V] [LinearOrder V]
    [Nonempty V] (t : SimpleGraph.IncreasingTree V) (v : V) (hv : v ≠ SimpleGraph.minVertex V) :
    RecursiveTree (Fintype.card V - (cutSubtreeFinsetOfVertex t v).card) := by
  let S := t.2.isTree.sector (SimpleGraph.minVertex V) v
  let _inst : Fintype ↥Sᶜ := Fintype.ofFinite ↥Sᶜ
  have hW : ∀ x, x ∈ (Finset.univ \ cutSubtreeFinsetOfVertex t v) ↔ x ∈ Sᶜ := fun x ↦ by simp [S]
  have hcard : Fintype.card ↥Sᶜ = Fintype.card V - (cutSubtreeFinsetOfVertex t v).card := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight hW).symm, Fintype.card_coe,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  exact relabelToIccOfCardEq hcard (t.induceComplSector hv)

private lemma uniformCutComplRelabeled_eq_relabelToIccOfCardEq {V : Type*} [Fintype V]
    [LinearOrder V] [Nonempty V] (t : SimpleGraph.IncreasingTree V) (v : V)
    (hv : v ≠ SimpleGraph.minVertex V)
    [inst : Fintype ↥(t.2.isTree.sector (SimpleGraph.minVertex V) v)ᶜ]
    (hcard : Fintype.card ↥(t.2.isTree.sector (SimpleGraph.minVertex V) v)ᶜ =
      Fintype.card V - (cutSubtreeFinsetOfVertex t v).card) :
    uniformCutComplRelabeled t v hv = relabelToIccOfCardEq hcard (t.induceComplSector hv) :=
  relabelToIccOfCardEq_irrel _ hcard (t.induceComplSector hv)

/-- Partial projection returning `some Φ(T_n^{\mathrm{root}})` in `RecursiveTree ℓ` after a single
uniform edge cut when `1 ≤ ℓ` and `oneCutUniformRootSize ω = ℓ`, and `none` otherwise. -/
noncomputable def oneCutUniformRootRelabeledOpt {n : ℕ} (ℓ : ℕ) (ω : OneCutSpace n) :
    Option (RecursiveTree ℓ) :=
  if h : 1 ≤ ℓ ∧ oneCutUniformRootSize ω = ℓ then
    let _inst : Nonempty (Set.Icc 1 n) := ω.1.1.2.nonempty
    have hv : cutUpperVertex ω.1.2 ≠ SimpleGraph.minVertex (Set.Icc 1 n) :=
      cutUpperVertex_ne_minVertex ((mem_treeEdgeFinset ω.1.1).mp ω.2)
    have hcard_u : Fintype.card (Set.Icc 1 (Fintype.card (Set.Icc 1 n) -
        (cutSubtreeFinsetOfVertex ω.1.1 (cutUpperVertex ω.1.2)).card)) = ℓ := by
      rw [card_vertexSet, card_vertexSet, ← oneCutUniformSize_apply,
        ← oneCutUniformRootSize_apply, h.2]
    some (relabelToIccOfCardEq hcard_u
      (uniformCutComplRelabeled ω.1.1 (cutUpperVertex ω.1.2) hv))
  else none

/-- Totalized canonical relabeling $\Phi(T_n^{\mathrm{root}}) \in I_\ell$ (`1 ≤ ℓ`) after a single
uniform edge cut on `OneCutSpace n`. -/
noncomputable def oneCutUniformRootRelabeledMap {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : OneCutSpace n) :
    RecursiveTree ℓ :=
  (oneCutUniformRootRelabeledOpt ℓ ω).getD (Classical.choice (nonempty_recursiveTree hℓ))

/-- When `oneCutUniformRootSize ω = ℓ` (`1 ≤ ℓ`), `oneCutUniformRootRelabeledOpt ℓ ω` equals
`some (oneCutUniformRootRelabeledMap hℓ ω)`. -/
theorem oneCutUniformRootRelabeledOpt_eq_some_map {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ω : OneCutSpace n}
    (hsz : oneCutUniformRootSize ω = ℓ) :
    oneCutUniformRootRelabeledOpt ℓ ω = some (oneCutUniformRootRelabeledMap hℓ ω) := by
  unfold oneCutUniformRootRelabeledMap oneCutUniformRootRelabeledOpt
  rw [dite_eq_left ⟨hℓ, hsz⟩]; rfl

/-- If `oneCutUniformRootRelabeledOpt ℓ ω = some t''`, then `oneCutUniformRootSize ω = ℓ` and
`oneCutUniformRootRelabeledMap hℓ ω = t''`. -/
theorem oneCutUniformRootSize_and_map_of_opt {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ω : OneCutSpace n}
    {t'' : RecursiveTree ℓ} (hopt : oneCutUniformRootRelabeledOpt ℓ ω = some t'') :
    oneCutUniformRootSize ω = ℓ ∧ oneCutUniformRootRelabeledMap hℓ ω = t'' := by
  have hsz : oneCutUniformRootSize ω = ℓ := by
    unfold oneCutUniformRootRelabeledOpt at hopt
    by_cases hh : 1 ≤ ℓ ∧ oneCutUniformRootSize ω = ℓ
    · exact hh.2
    · rw [dite_eq_right hh] at hopt; simp at hopt
  exact ⟨hsz, by unfold oneCutUniformRootRelabeledMap; rw [hopt]; rfl⟩

private lemma oneCutMeasure_real_eq_ncard_div {n : ℕ} (hn : 2 ≤ n) (A : Set (OneCutSpace n)) :
    (oneCutMeasure n).real A = (A.ncard : ℝ) / (((n - 1)! * (n - 1) : ℕ) : ℝ) := by
  classical
  let _instD : DiscreteMeasurableSpace (OneCutSpace n) := ⟨measurableSet_oneCutSpace⟩
  have hfin : A = ((Finset.univ.filter (· ∈ A)) : Set (OneCutSpace n)) := by ext ω; simp
  rw [Measure.real, oneCutMeasure_def, ProbabilityTheory.uniformOn_univ, hfin,
    Measure.count_apply_finset, Set.ncard_coe_finset, card_oneCutSpace (by omega),
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private lemma choose_mul_sub_one_factorial {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (n.choose (k + 1) : ℝ) * ((k - 1)! : ℝ) * ((n - k - 1)! : ℝ) /
        (((n - 1)! * (n - 1) : ℕ) : ℝ) =
      (n : ℝ) / (((n : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1)) := by
  have hnat : n.choose (k + 1) * (k + 1)! * (n - (k + 1))! = n ! :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  rw [show n - (k + 1) = n - k - 1 by omega, Nat.factorial_succ,
    ← Nat.mul_factorial_pred (by omega : k ≠ 0),
    (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm] at hnat
  have hreal : (n.choose (k + 1) : ℝ) * ((k : ℝ) + 1) * (k : ℝ) * ((k - 1)! : ℝ) *
      ((n - k - 1)! : ℝ) = (n : ℝ) * ((n - 1)! : ℝ) := by
    exact_mod_cast (by linear_combination hnat :
      n.choose (k + 1) * (k + 1) * k * (k - 1)! * (n - k - 1)! = n * (n - 1)!)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  have hfn_ne : ((n - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    div_eq_div_iff (mul_ne_zero hfn_ne hn1_ne)
      (mul_ne_zero (mul_ne_zero hn1_ne hk0) (by positivity))]
  linear_combination ((n : ℝ) - 1) * hreal

/-- Equation `\eqref{eq: jump xi}`: under a single uniform edge cut of $T_n$ (`2 ≤ n`),
the removed subtree size $\xi^{(n)} = \mathrm{oneCutUniformSize}$ has distribution
$\mathbf{P}(\xi^{(n)} = k) = \frac{n}{(n - 1) k (k + 1)}$ for $1 \le k < n$, and $0$ otherwise. -/
theorem oneCutMeasure_uniformSize_eq {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (oneCutMeasure n).real {ω : OneCutSpace n | oneCutUniformSize ω = k} =
      if 1 ≤ k ∧ k < n then
        (n : ℝ) / (((n : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1))
      else 0 := by
  classical
  split_ifs with hk
  · rcases hk with ⟨hk1, hkn⟩
    rw [oneCutMeasure_real_eq_ncard_div hn]
    have hcard_eq : ({ω : OneCutSpace n | oneCutUniformSize ω = k}).ncard =
        n.choose (k + 1) * (k - 1)! * (n - k - 1)! := by
      let e0 : ↥{ω : OneCutSpace n | oneCutUniformSize ω = k} ≃
          {ω : OneCutSpace n // oneCutUniformSize ω = k} :=
        Equiv.subtypeEquivRight fun _ ↦ Iff.rfl
      have heqv : {S : Finset (Set.Icc 1 n) // S.card = k + 1} ≃
          Finset.powersetCard (k + 1) (Finset.univ : Finset (Set.Icc 1 n)) :=
        Equiv.subtypeEquivRight fun S ↦ by simp [Finset.mem_powersetCard]
      rw [← Nat.card_coe_set_eq, Nat.card_congr (e0.trans (oneCutUniformSizeEquiv hk1 hkn)),
        Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod,
        SimpleGraph.fintypeCard_increasingTree_Icc k hk1,
        SimpleGraph.fintypeCard_increasingTree_Icc (n - k) (by omega),
        Fintype.card_congr heqv, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
        card_vertexSet, mul_assoc]
    rw [hcard_eq, Nat.cast_mul, Nat.cast_mul]; exact choose_mul_sub_one_factorial hk1 hkn
  · have hemp : {ω : OneCutSpace n | oneCutUniformSize ω = k} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; have := one_le_oneCutUniformSize ω; have := oneCutUniformSize_lt ω; omega
    rw [hemp, measureReal_empty]

private lemma mem_sector_iff_eq_or_rootParent_local {V : Type*} {G : SimpleGraph V}
    (hT : G.IsTree) {o u v : V} (hv : v ≠ o) :
    v ∈ hT.sector o u ↔ u = v ∨ hT.rootParent o v ∈ hT.sector o u := by
  have htp : hT.treeParent o v = hT.rootParent o v := (hT.treeParent_eq_iff hv).mpr
    (hT.isChild_iff_adj_and_dist_eq.mpr ⟨(hT.adj_rootParent_of_ne hv).symm,
      by rw [dist_comm (u := o), dist_comm (u := o), hT.dist_rootParent_add_one hv]⟩)
  rw [hT.mem_sector_iff, hT.isAncestor_iff_eq_or_isAncestor_treeParent hv, htp, hT.mem_sector_iff]

private lemma replaceComplTree_hcard {n ℓ : ℕ} [Nonempty (Set.Icc 1 n)] (t : RecursiveTree n)
    (v : Set.Icc 1 n) (hc : Fintype.card (Set.Icc 1 n) - (cutSubtreeFinsetOfVertex t v).card = ℓ) :
    @Fintype.card ↥(t.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n)) v)ᶜ
      (Fintype.ofFinite _) = ℓ := by
  classical
  let _inst : Fintype ↥(t.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n)) v)ᶜ :=
    Fintype.ofFinite _
  have hW : ∀ x, x ∈ Finset.univ \ cutSubtreeFinsetOfVertex t v ↔
      x ∈ (t.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n)) v)ᶜ := fun x ↦ by simp
  change Fintype.card _ = ℓ
  rw [Fintype.card_congr (Equiv.subtypeEquivRight hW).symm, Fintype.card_coe,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hc]

private noncomputable def replaceComplTree {n ℓ : ℕ} [Nonempty (Set.Icc 1 n)]
    (t : RecursiveTree n) (v : Set.Icc 1 n) (hv : v ≠ SimpleGraph.minVertex (Set.Icc 1 n))
    (hc : Fintype.card (Set.Icc 1 n) - (cutSubtreeFinsetOfVertex t v).card = ℓ)
    (t'' : RecursiveTree ℓ) : RecursiveTree n := by
  classical
  let S := t.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n)) v
  let _instSc : Fintype ↥Sᶜ := Fintype.ofFinite ↥Sᶜ
  let _instNe : Nonempty ↥Sᶜ := t.2.isTree.nonempty_compl_sector hv
  let T₂ := (relabelToIccOfCardEq (replaceComplTree_hcard t v hc)).symm t''
  have hminSc : SimpleGraph.minVertex ↥Sᶜ =
      ⟨SimpleGraph.minVertex (Set.Icc 1 n), t.2.isTree.root_mem_compl_sector hv⟩ :=
    (SimpleGraph.eq_minVertex_of_forall_le fun x : ↥Sᶜ ↦ SimpleGraph.minVertex_le x.1).symm
  refine (SimpleGraph.increasingTreeEquivParentMap (V := Set.Icc 1 n)).symm fun w ↦
    if hw : w.1 ∈ Sᶜ then
      ⟨(T₂.2.isTree.rootParent (SimpleGraph.minVertex ↥Sᶜ) ⟨w.1, hw⟩).1,
        T₂.2.rootParent_lt_of_ne T₂.2.isTree SimpleGraph.minVertex_le
          fun h ↦ w.2 (congrArg Subtype.val (h.trans hminSc))⟩
    else ⟨t.2.isTree.rootParent (SimpleGraph.minVertex (Set.Icc 1 n)) w.1,
      t.2.rootParent_lt_of_ne t.2.isTree SimpleGraph.minVertex_le w.2⟩

private lemma replaceComplTree_rootParent {n ℓ : ℕ} [Nonempty (Set.Icc 1 n)]
    (t : RecursiveTree n) (v : Set.Icc 1 n) (hv : v ≠ SimpleGraph.minVertex (Set.Icc 1 n))
    (hc : Fintype.card (Set.Icc 1 n) - (cutSubtreeFinsetOfVertex t v).card = ℓ)
    (t'' : RecursiveTree ℓ) {x : Set.Icc 1 n} (hxr : x ≠ SimpleGraph.minVertex (Set.Icc 1 n)) :
    (∀ hx : x ∈ (t.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n)) v)ᶜ,
      let _instSc : Fintype ↥(t.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n)) v)ᶜ :=
        Fintype.ofFinite _
      let _instNe : Nonempty ↥(t.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n)) v)ᶜ :=
        t.2.isTree.nonempty_compl_sector hv
      (replaceComplTree t v hv hc t'').2.isTree.rootParent (SimpleGraph.minVertex _) x =
        (((relabelToIccOfCardEq (replaceComplTree_hcard t v hc)).symm t'').2.isTree.rootParent
          (SimpleGraph.minVertex _) ⟨x, hx⟩).1) ∧
    (x ∉ (t.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n)) v)ᶜ →
      (replaceComplTree t v hv hc t'').2.isTree.rootParent (SimpleGraph.minVertex _) x =
        t.2.isTree.rootParent (SimpleGraph.minVertex _) x) := by
  classical
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩ <;> dsimp only [replaceComplTree] <;>
    rw [SimpleGraph.increasingTreeEquivParentMap_symm_apply_rootParent _ ⟨x, hxr⟩] <;> simp [hx]

private lemma replaceComplTree_sector {n ℓ : ℕ} [Nonempty (Set.Icc 1 n)]
    (t : RecursiveTree n) (v : Set.Icc 1 n) (hv : v ≠ SimpleGraph.minVertex (Set.Icc 1 n))
    (hc : Fintype.card (Set.Icc 1 n) - (cutSubtreeFinsetOfVertex t v).card = ℓ)
    (t'' : RecursiveTree ℓ) (x : Set.Icc 1 n) :
    x ∈ (replaceComplTree t v hv hc t'').2.isTree.sector
        (SimpleGraph.minVertex (Set.Icc 1 n)) v ↔
      x ∈ t.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n)) v := by
  classical
  let S := t.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n)) v
  let _instSc : Fintype ↥Sᶜ := Fintype.ofFinite ↥Sᶜ
  let _instNe : Nonempty ↥Sᶜ := t.2.isTree.nonempty_compl_sector hv
  let T₂ := (relabelToIccOfCardEq (replaceComplTree_hcard t v hc)).symm t''
  let t₁ := replaceComplTree t v hv hc t''
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases hxr : x = SimpleGraph.minVertex (Set.Icc 1 n)
    · subst hxr; exact ⟨fun h ↦ (t₁.2.isTree.root_mem_compl_sector hv h).elim,
        fun h ↦ (t.2.isTree.root_mem_compl_sector hv h).elim⟩
    · by_cases hxv : x = v
      · subst hxv; exact ⟨fun _ ↦ t.2.isTree.self_mem_sector _ _,
          fun _ ↦ t₁.2.isTree.self_mem_sector _ _⟩
      · rw [mem_sector_iff_eq_or_rootParent_local t₁.2.isTree hxr, or_iff_right (Ne.symm hxv)]
        refine (ih _ (t₁.2.rootParent_lt_of_ne t₁.2.isTree SimpleGraph.minVertex_le hxr)).trans ?_
        by_cases hxSc : x ∈ Sᶜ
        · rw [(replaceComplTree_rootParent t v hv hc t'' hxr).1 hxSc]
          exact iff_of_false
            (Subtype.coe_prop (T₂.2.isTree.rootParent (SimpleGraph.minVertex ↥Sᶜ) ⟨x, hxSc⟩)) hxSc
        · rw [(replaceComplTree_rootParent t v hv hc t'' hxr).2 hxSc]
          exact ((mem_sector_iff_eq_or_rootParent_local t.2.isTree hxr).trans
            (or_iff_right (Ne.symm hxv))).symm

private lemma replaceComplTree_compl_eq {n ℓ : ℕ} [Nonempty (Set.Icc 1 n)]
    (t : RecursiveTree n) (v : Set.Icc 1 n) (hv : v ≠ SimpleGraph.minVertex (Set.Icc 1 n))
    (hc : Fintype.card (Set.Icc 1 n) - (cutSubtreeFinsetOfVertex t v).card = ℓ)
    (t'' : RecursiveTree ℓ) :
    relabelToIccOfCardEq ((card_vertexSet _).trans (by
        have hsub : cutSubtreeFinsetOfVertex (replaceComplTree t v hv hc t'') v =
            cutSubtreeFinsetOfVertex t v := by
          ext x; simp only [mem_cutSubtreeFinsetOfVertex]
          exact replaceComplTree_sector t v hv hc t'' x
        rw [hsub, hc]))
      (uniformCutComplRelabeled (replaceComplTree t v hv hc t'') v hv) = t'' := by
  classical
  let t₁ := replaceComplTree t v hv hc t''
  let S := t.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n)) v
  let S₁ := t₁.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n)) v
  let _instSc : Fintype ↥Sᶜ := Fintype.ofFinite _; let _instSc₁ : Fintype ↥S₁ᶜ := Fintype.ofFinite _
  let _instNe : Nonempty ↥Sᶜ := t.2.isTree.nonempty_compl_sector hv
  let _instNe₁ : Nonempty ↥S₁ᶜ := t₁.2.isTree.nonempty_compl_sector hv
  have hcardSc := replaceComplTree_hcard t v hc
  let T₂ := (relabelToIccOfCardEq hcardSc).symm t''
  have hminSc : SimpleGraph.minVertex ↥Sᶜ =
      ⟨SimpleGraph.minVertex (Set.Icc 1 n), t.2.isTree.root_mem_compl_sector hv⟩ :=
    (SimpleGraph.eq_minVertex_of_forall_le fun y : ↥Sᶜ ↦ SimpleGraph.minVertex_le y.1).symm
  have hS_iff : ∀ y, y ∈ S₁ᶜ ↔ y ∈ Sᶜ := fun y ↦ not_congr (replaceComplTree_sector t v hv hc t'' y)
  let iso : ↥S₁ᶜ ≃o ↥Sᶜ := ⟨⟨fun y ↦ ⟨y.1, (hS_iff y.1).mp y.2⟩,
    fun y ↦ ⟨y.1, (hS_iff y.1).mpr y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  have hdir : ∀ x y : ↥S₁ᶜ, x.1 ≠ y.1 →
      (t₁.2.isTree.rootParent (SimpleGraph.minVertex (Set.Icc 1 n)) x.1 = y.1 ↔
        T₂.2.isTree.rootParent (SimpleGraph.minVertex ↥Sᶜ) (iso x) = iso y) := fun x y hxy ↦ by
    refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · have har : x.1 ≠ SimpleGraph.minVertex (Set.Icc 1 n) := fun h ↦ by
        rw [h, t₁.2.isTree.rootParent_self] at hp; exact hxy (h.trans hp)
      rw [(replaceComplTree_rootParent t v hv hc t'' har).1 ((hS_iff x.1).mp x.2)] at hp
      exact Subtype.ext hp
    · have har : x.1 ≠ SimpleGraph.minVertex (Set.Icc 1 n) := fun h ↦ by
        have hx0 : iso x = SimpleGraph.minVertex ↥Sᶜ :=
          Subtype.ext (h.trans (congrArg Subtype.val hminSc).symm)
        rw [hx0, T₂.2.isTree.rootParent_self] at hp
        exact hxy (congrArg Subtype.val (iso.injective (hx0.trans hp)))
      rw [(replaceComplTree_rootParent t v hv hc t'' har).1 ((hS_iff x.1).mp x.2)]
      exact congrArg Subtype.val hp
  have hind : t₁.induceComplSector hv = SimpleGraph.IncreasingTree.congrOrderIso iso.symm T₂ := by
    ext a b
    rw [SimpleGraph.IncreasingTree.induceComplSector_val, SimpleGraph.induce_adj,
      SimpleGraph.IncreasingTree.congrOrderIso_apply, SimpleGraph.comap_adj, OrderIso.symm_symm]
    change t₁.1.Adj a.1 b.1 ↔ T₂.1.Adj (iso a) (iso b)
    rw [t₁.2.isTree.adj_iff_rootParent (SimpleGraph.minVertex _) a.1 b.1,
      T₂.2.isTree.adj_iff_rootParent (SimpleGraph.minVertex ↥Sᶜ) (iso a) (iso b),
      show a.1 ≠ b.1 ↔ iso a ≠ iso b from not_congr
        ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg (fun y : ↥Sᶜ ↦ y.1) h⟩]
    exact and_congr_right fun hne ↦ or_congr (hdir a b (fun h ↦ hne (Subtype.ext h)))
      (hdir b a (fun h ↦ hne (Subtype.ext h.symm)))
  have hsub : cutSubtreeFinsetOfVertex t₁ v = cutSubtreeFinsetOfVertex t v := by
    ext x; simp only [mem_cutSubtreeFinsetOfVertex]; exact replaceComplTree_sector t v hv hc t'' x
  have hcardSc₁ : Fintype.card ↥S₁ᶜ =
      Fintype.card (Set.Icc 1 n) - (cutSubtreeFinsetOfVertex t₁ v).card := by
    rw [Fintype.card_congr iso.toEquiv, hcardSc, hsub, hc]
  rw [uniformCutComplRelabeled_eq_relabelToIccOfCardEq t₁ v hv hcardSc₁, relabelToIccOfCardEq_comp,
    hind, relabelToIccOfCardEq_congrOrderIso, relabelToIccOfCardEq_irrel _ hcardSc T₂]
  exact (relabelToIccOfCardEq hcardSc).apply_symm_apply t''

private lemma replaceComplTree_edge {n ℓ : ℕ} [Nonempty (Set.Icc 1 n)]
    (t : RecursiveTree n) (e : Sym2 (Set.Icc 1 n)) (he : e ∈ treeEdgeFinset t)
    (hv : cutUpperVertex e ≠ SimpleGraph.minVertex (Set.Icc 1 n))
    (hc : Fintype.card (Set.Icc 1 n) - (cutSubtreeFinsetOfVertex t (cutUpperVertex e)).card = ℓ)
    (t'' : RecursiveTree ℓ) :
    e ∈ treeEdgeFinset (replaceComplTree t (cutUpperVertex e) hv hc t'') := by
  classical
  let t₁ := replaceComplTree t (cutUpperVertex e) hv hc t''
  have hpar₁ : t₁.2.isTree.rootParent (SimpleGraph.minVertex (Set.Icc 1 n)) (cutUpperVertex e) =
      cutLowerVertex e := by
    rw [(replaceComplTree_rootParent t _ hv hc t'' hv).2
        (fun h ↦ h (t.2.isTree.self_mem_sector _ _)),
      rootParent_cutUpperVertex ((mem_treeEdgeFinset t).mp he)]
  have hedge : s(cutLowerVertex e, cutUpperVertex e) ∈ t₁.1.edgeSet := by
    rw [SimpleGraph.mem_edgeSet, ← hpar₁]; exact (t₁.2.isTree.adj_rootParent_of_ne hv).symm
  rw [sym2_cutLowerVertex_cutUpperVertex e] at hedge; exact (mem_treeEdgeFinset t₁).mpr hedge

private lemma replaceComplTree_self {n ℓ : ℕ} [Nonempty (Set.Icc 1 n)]
    (t : RecursiveTree n) (v : Set.Icc 1 n) (hv : v ≠ SimpleGraph.minVertex (Set.Icc 1 n))
    (hc : Fintype.card (Set.Icc 1 n) - (cutSubtreeFinsetOfVertex t v).card = ℓ)
    (t'' : RecursiveTree ℓ) (hc' : Fintype.card (Set.Icc 1 n) -
      (cutSubtreeFinsetOfVertex (replaceComplTree t v hv hc t'') v).card = ℓ)
    (hc0 : Fintype.card (Set.Icc 1 (Fintype.card (Set.Icc 1 n) -
      (cutSubtreeFinsetOfVertex t v).card)) = ℓ)
    (t₀ : RecursiveTree ℓ) (ht₀ : relabelToIccOfCardEq hc0 (uniformCutComplRelabeled t v hv) = t₀) :
    replaceComplTree (replaceComplTree t v hv hc t'') v hv hc' t₀ = t := by
  classical subst ht₀
  let t₁ := replaceComplTree t v hv hc t''
  let S := t.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n)) v
  let S₁ := t₁.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n)) v
  let _instSc : Fintype ↥Sᶜ := Fintype.ofFinite _; let _instSc₁ : Fintype ↥S₁ᶜ := Fintype.ofFinite _
  let _instNe : Nonempty ↥Sᶜ := t.2.isTree.nonempty_compl_sector hv
  let _instNe₁ : Nonempty ↥S₁ᶜ := t₁.2.isTree.nonempty_compl_sector hv
  have hS_iff : ∀ y, y ∈ S₁ᶜ ↔ y ∈ Sᶜ := fun y ↦ not_congr (replaceComplTree_sector t v hv hc t'' y)
  let iso : ↥S₁ᶜ ≃o ↥Sᶜ := ⟨⟨fun y ↦ ⟨y.1, (hS_iff y.1).mp y.2⟩,
    fun y ↦ ⟨y.1, (hS_iff y.1).mpr y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  have hcardSc₁ : Fintype.card ↥S₁ᶜ = ℓ := by
    rw [Fintype.card_congr iso.toEquiv, replaceComplTree_hcard t v hc]
  have hT0 : (relabelToIccOfCardEq hcardSc₁).symm
      (relabelToIccOfCardEq hc0 (uniformCutComplRelabeled t v hv)) =
      SimpleGraph.IncreasingTree.congrOrderIso iso.symm (t.induceComplSector hv) := by
    apply (relabelToIccOfCardEq hcardSc₁).injective
    rw [(relabelToIccOfCardEq hcardSc₁).apply_symm_apply,
      uniformCutComplRelabeled_eq_relabelToIccOfCardEq t v hv (replaceComplTree_hcard t v rfl),
      relabelToIccOfCardEq_comp, relabelToIccOfCardEq_congrOrderIso]
  apply SimpleGraph.increasingTreeEquivParentMap.injective; funext w; apply Subtype.ext
  rw [SimpleGraph.increasingTreeEquivParentMap_apply,
    SimpleGraph.increasingTreeEquivParentMap_apply]
  by_cases hw₁ : w.1 ∈ S₁ᶜ
  · rw [(replaceComplTree_rootParent t₁ v hv hc' _ w.2).1 hw₁]
    let T_c := SimpleGraph.IncreasingTree.congrOrderIso iso.symm (t.induceComplSector hv)
    let u := t.2.isTree.rootParent (SimpleGraph.minVertex (Set.Icc 1 n)) w.1
    have hu_sc₁ : u ∈ S₁ᶜ := (hS_iff u).mpr fun hu_s ↦ ((hS_iff w.1).mp hw₁)
      ((mem_sector_iff_eq_or_rootParent_local t.2.isTree w.2).mpr (Or.inr hu_s))
    have hadj : T_c.1.Adj ⟨u, hu_sc₁⟩ ⟨w.1, hw₁⟩ := by
      rw [SimpleGraph.IncreasingTree.congrOrderIso_apply, SimpleGraph.comap_adj,
        SimpleGraph.IncreasingTree.induceComplSector_val, SimpleGraph.induce_adj]
      exact (t.2.isTree.adj_rootParent_of_ne w.2).symm
    have hpar := T_c.2.rootParent_eq_of_adj_of_lt T_c.2.isTree SimpleGraph.minVertex_le
      (show (⟨u, hu_sc₁⟩ : ↥S₁ᶜ) < ⟨w.1, hw₁⟩ from
        t.2.rootParent_lt_of_ne t.2.isTree SimpleGraph.minVertex_le w.2) hadj
    exact (congrArg (fun T : SimpleGraph.IncreasingTree ↥S₁ᶜ ↦
      (T.2.isTree.rootParent (SimpleGraph.minVertex ↥S₁ᶜ) ⟨w.1, hw₁⟩).1) hT0).trans
        (congrArg Subtype.val hpar)
  · rw [(replaceComplTree_rootParent t₁ v hv hc' _ w.2).2 hw₁,
      (replaceComplTree_rootParent t v hv hc t'' w.2).2 (fun h ↦ hw₁ ((hS_iff _).mpr h))]

private noncomputable def replaceComplOneCut {n ℓ : ℕ} (t₂'' : RecursiveTree ℓ)
    (ω : OneCutSpace n) (hsz : oneCutUniformRootSize ω = ℓ) : OneCutSpace n :=
  let _inst : Nonempty (Set.Icc 1 n) := ω.1.1.2.nonempty
  have hv : cutUpperVertex ω.1.2 ≠ SimpleGraph.minVertex (Set.Icc 1 n) :=
    cutUpperVertex_ne_minVertex ((mem_treeEdgeFinset ω.1.1).mp ω.2)
  have hc : Fintype.card (Set.Icc 1 n) -
      (cutSubtreeFinsetOfVertex ω.1.1 (cutUpperVertex ω.1.2)).card = ℓ := by
    rw [card_vertexSet, ← oneCutUniformSize_apply, ← oneCutUniformRootSize_apply, hsz]
  ⟨(replaceComplTree ω.1.1 (cutUpperVertex ω.1.2) hv hc t₂'', ω.1.2),
    replaceComplTree_edge ω.1.1 ω.1.2 ω.2 hv hc t₂''⟩

private lemma replaceComplOneCut_opt {n ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (t₂'' : RecursiveTree ℓ)
    (ω : OneCutSpace n) (hsz : oneCutUniformRootSize ω = ℓ) :
    oneCutUniformRootRelabeledOpt ℓ (replaceComplOneCut t₂'' ω hsz) = some t₂'' := by
  let _inst : Nonempty (Set.Icc 1 n) := ω.1.1.2.nonempty
  have hsec : cutSubtreeFinsetOfVertex (replaceComplOneCut t₂'' ω hsz).1.1 (cutUpperVertex ω.1.2) =
      cutSubtreeFinsetOfVertex ω.1.1 (cutUpperVertex ω.1.2) := by
    dsimp only [replaceComplOneCut]; ext x; simp only [mem_cutSubtreeFinsetOfVertex]
    exact replaceComplTree_sector ω.1.1 (cutUpperVertex ω.1.2) _ _ t₂'' x
  have hsz' : oneCutUniformRootSize (replaceComplOneCut t₂'' ω hsz) = ℓ := by
    rw [oneCutUniformRootSize_apply, oneCutUniformSize_apply]
    change n - (cutSubtreeFinsetOfVertex (replaceComplOneCut t₂'' ω hsz).1.1
      (cutUpperVertex ω.1.2)).card = ℓ
    rw [hsec, ← oneCutUniformSize_apply, ← oneCutUniformRootSize_apply, hsz]
  unfold oneCutUniformRootRelabeledOpt; rw [dite_eq_left ⟨hℓ1, hsz'⟩, Option.some.injEq]
  dsimp only [replaceComplOneCut]
  exact replaceComplTree_compl_eq ω.1.1 (cutUpperVertex ω.1.2) _ _ t₂''

private lemma replaceComplOneCut_self {n ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) {t₁'' t₂'' : RecursiveTree ℓ}
    (ω : OneCutSpace n) (hω : oneCutUniformRootRelabeledOpt ℓ ω = some t₁'') :
    let hsz := (oneCutUniformRootSize_and_map_of_opt hℓ1 hω).1
    replaceComplOneCut t₁'' (replaceComplOneCut t₂'' ω hsz)
      (oneCutUniformRootSize_and_map_of_opt hℓ1 (replaceComplOneCut_opt hℓ1 t₂'' ω hsz)).1 = ω := by
  intro hsz; let _inst : Nonempty (Set.Icc 1 n) := ω.1.1.2.nonempty
  unfold oneCutUniformRootRelabeledOpt at hω; rw [dite_eq_left ⟨hℓ1, hsz⟩, Option.some.injEq] at hω
  refine Subtype.ext (Prod.ext ?_ rfl); dsimp only [replaceComplOneCut]
  exact replaceComplTree_self ω.1.1 (cutUpperVertex ω.1.2) _ _ t₂'' _ _ t₁'' hω

/-- Exact marginal distribution of the relabeled remaining subtree $\Phi(T_n^{\mathrm{root}})$
after a single uniform cut (`1 ≤ k < n`, `t'' : RecursiveTree (n - k)`):
$\mathbf{P}(\Phi(T_n^{\mathrm{root}}) = t'') = \frac{n}{(n - 1) k (k + 1) (n - k - 1)!}$. -/
theorem oneCutMeasure_uniformSize_relabeled_root_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (t'' : RecursiveTree (n - k)) :
    (oneCutMeasure n).real {ω : OneCutSpace n |
      oneCutUniformRootRelabeledOpt (n - k) ω = some t''} =
      (n : ℝ) / (((n : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1) * ((n - k - 1)! : ℝ)) := by
  classical
  have hn : 2 ≤ n := by omega
  let ℓ := n - k; have hℓ1 : 1 ≤ ℓ := by omega
  let A : RecursiveTree ℓ → Set (OneCutSpace n) :=
    fun t''' ↦ {ω : OneCutSpace n | oneCutUniformRootRelabeledOpt ℓ ω = some t'''}
  have heq_mass : ∀ t₁'' t₂'' : RecursiveTree ℓ,
      (oneCutMeasure n).real (A t₁'') = (oneCutMeasure n).real (A t₂'') := fun t₁'' t₂'' ↦ by
    rw [oneCutMeasure_real_eq_ncard_div hn, oneCutMeasure_real_eq_ncard_div hn]; congr 1
    let hbij : ↥(A t₁'') ≃ ↥(A t₂'') :=
      { toFun := fun ⟨ω, hω⟩ ↦
          ⟨replaceComplOneCut t₂'' ω (oneCutUniformRootSize_and_map_of_opt hℓ1 hω).1,
            replaceComplOneCut_opt hℓ1 t₂'' ω _⟩
        invFun := fun ⟨ω, hω⟩ ↦
          ⟨replaceComplOneCut t₁'' ω (oneCutUniformRootSize_and_map_of_opt hℓ1 hω).1,
            replaceComplOneCut_opt hℓ1 t₁'' ω _⟩
        left_inv := fun ⟨ω, hω⟩ ↦ Subtype.ext (replaceComplOneCut_self hℓ1 ω hω)
        right_inv := fun ⟨ω, hω⟩ ↦ Subtype.ext (replaceComplOneCut_self hℓ1 ω hω) }
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact congrArg Nat.cast (Nat.card_congr hbij)
  have hpart : {ω : OneCutSpace n | oneCutUniformSize ω = k} =
      ⋃ t''' ∈ (Finset.univ : Finset (RecursiveTree ℓ)), A t''' := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, A]
    refine ⟨fun hk ↦ ⟨oneCutUniformRootRelabeledMap hℓ1 ω,
        oneCutUniformRootRelabeledOpt_eq_some_map hℓ1 (by rw [oneCutUniformRootSize_apply, hk])⟩,
      fun ⟨t''', ht'''⟩ ↦ ?_⟩
    have hsz := (oneCutUniformRootSize_and_map_of_opt hℓ1 ht''').1
    have hlt := oneCutUniformSize_lt ω; rw [oneCutUniformRootSize_apply] at hsz; omega
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (RecursiveTree ℓ)) A := by
    intro t₁ _ t₂ _ hne; rw [Function.onFun, Set.disjoint_left]
    exact fun ω h1 h2 ↦ hne (Option.some.inj (h1.symm.trans h2))
  let _instP : IsProbabilityMeasure (oneCutMeasure n) := isProbabilityMeasure_oneCutMeasure hn
  have hsum : (oneCutMeasure n).real {ω : OneCutSpace n | oneCutUniformSize ω = k} =
      ((n - k - 1)! : ℝ) * (oneCutMeasure n).real (A t'') := by
    rw [hpart, measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_oneCutSpace _)]
    simp_rw [fun t''' ↦ heq_mass t''' t'']
    rw [Finset.sum_const, Finset.card_univ, SimpleGraph.fintypeCard_increasingTree_Icc ℓ hℓ1,
      nsmul_eq_mul]
  rw [oneCutMeasure_uniformSize_eq hn k, ite_eq_left ⟨hk1, hkn⟩] at hsum
  change (oneCutMeasure n).real (A t'') = _
  rw [← div_div, eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), mul_comm, hsum]

/-- For `2 ≤ n` and `1 ≤ ℓ ≤ n - 1`, `{oneCutUniformRootSize = ℓ}` has positive probability. -/
theorem oneCutMeasure_uniformRootSize_pos {n ℓ : ℕ} (hn : 2 ≤ n) (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n - 1) :
    0 < (oneCutMeasure n).real {ω : OneCutSpace n | oneCutUniformRootSize ω = ℓ} := by
  have heq : {ω : OneCutSpace n | oneCutUniformRootSize ω = ℓ} =
      {ω : OneCutSpace n | oneCutUniformSize ω = n - ℓ} := by
    ext ω; simp only [Set.mem_ofPred_eq, oneCutUniformRootSize_apply]
    have hle := (oneCutUniformSize_lt ω).le; omega
  rw [heq, oneCutMeasure_uniformSize_eq hn (n - ℓ), ite_eq_left ⟨by omega, by omega⟩]
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  have hnl0 : (0 : ℝ) < ((n - ℓ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

/-- Uniform splitting property (pointwise conditional form): for `2 ≤ n`, `1 ≤ ℓ ≤ n - 1`, and
any `t'' : RecursiveTree ℓ`, conditionally on `oneCutUniformRootSize = ℓ`, the event
`oneCutUniformRootRelabeledOpt ℓ = some t''` has uniform mass `((ℓ - 1)! : ℝ)⁻¹` equal to
`(rrtMeasure ℓ).real {t''}`. -/
theorem cond_oneCutMeasure_uniform_relabeled_root_eq {n ℓ : ℕ} (hn : 2 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (hℓn : ℓ ≤ n - 1) (t'' : RecursiveTree ℓ) :
    (ProbabilityTheory.cond (oneCutMeasure n)
      {ω : OneCutSpace n | oneCutUniformRootSize ω = ℓ}).real
        {ω : OneCutSpace n | oneCutUniformRootRelabeledOpt ℓ ω = some t''} =
      (rrtMeasure ℓ).real {t''} := by
  rw [ProbabilityTheory.cond_real_of_subset (measurableSet_oneCutSpace _)
    fun _ hω ↦ (oneCutUniformRootSize_and_map_of_opt hℓ1 hω).1]
  have heq_root : {ω : OneCutSpace n | oneCutUniformRootSize ω = ℓ} =
      {ω : OneCutSpace n | oneCutUniformSize ω = n - ℓ} := by
    ext ω; simp only [Set.mem_ofPred_eq, oneCutUniformRootSize_apply]
    have hle := (oneCutUniformSize_lt ω).le; omega
  have hk : 1 ≤ n - ℓ ∧ n - ℓ < n := ⟨by omega, by omega⟩
  have hmarg_aux : ∀ (ℓ' : ℕ), n - (n - ℓ) = ℓ' → ∀ t0 : RecursiveTree ℓ',
      (oneCutMeasure n).real {ω : OneCutSpace n |
        oneCutUniformRootRelabeledOpt ℓ' ω = some t0} =
      (n : ℝ) / (((n : ℝ) - 1) * ((n - ℓ : ℕ) : ℝ) *
        (((n - ℓ : ℕ) : ℝ) + 1) * ((ℓ' - 1)! : ℝ)) := by
    rintro _ rfl t0; exact oneCutMeasure_uniformSize_relabeled_root_eq hk.1 hk.2 t0
  rw [heq_root, oneCutMeasure_uniformSize_eq hn (n - ℓ), ite_eq_left hk,
    hmarg_aux ℓ (by omega) t'', rrtMeasure_singleton hℓ1 t'']
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  have hnl0 : ((n - ℓ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnl1 : ((n - ℓ : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have hfac : ((ℓ - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- Uniform splitting property (pushforward law form): for `2 ≤ n` and `1 ≤ ℓ ≤ n - 1`,
conditionally on `{oneCutUniformRootSize = ℓ}`, the pushforward of `oneCutMeasure n` under
`oneCutUniformRootRelabeledMap hℓ1` equals `rrtMeasure ℓ`. -/
theorem map_cond_oneCutMeasure_uniformRoot_eq_rrtMeasure {n ℓ : ℕ} (hn : 2 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (hℓn : ℓ ≤ n - 1) :
    (ProbabilityTheory.cond (oneCutMeasure n)
      {ω : OneCutSpace n | oneCutUniformRootSize ω = ℓ}).map (oneCutUniformRootRelabeledMap hℓ1) =
      rrtMeasure ℓ := by
  let μc := ProbabilityTheory.cond (oneCutMeasure n)
    {ω : OneCutSpace n | oneCutUniformRootSize ω = ℓ}
  let _instP1 : IsProbabilityMeasure (oneCutMeasure n) := isProbabilityMeasure_oneCutMeasure hn
  have hne0 : (oneCutMeasure n) {ω : OneCutSpace n | oneCutUniformRootSize ω = ℓ} ≠ 0 :=
    fun h0 ↦ (oneCutMeasure_uniformRootSize_pos hn hℓ1 hℓn).ne'
      (by rw [Measure.real, h0, ENNReal.toReal_zero])
  let _instPc : IsProbabilityMeasure μc := ProbabilityTheory.cond_isProbabilityMeasure hne0
  let _instPr : IsProbabilityMeasure (rrtMeasure ℓ) := isProbabilityMeasure_rrtMeasure hℓ1
  refine Measure.ext_of_singleton fun t'' ↦ ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    Measure.map_apply (fun _ _ ↦ measurableSet_oneCutSpace _) (measurableSet_singleton t'')]
  have hinter : {ω : OneCutSpace n | oneCutUniformRootSize ω = ℓ} ∩
      oneCutUniformRootRelabeledMap hℓ1 ⁻¹' {t''} =
      {ω : OneCutSpace n | oneCutUniformRootSize ω = ℓ} ∩
        {ω : OneCutSpace n | oneCutUniformRootRelabeledOpt ℓ ω = some t''} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      oneCutUniformRootRelabeledMap]
    refine ⟨fun ⟨hsz, hget⟩ ↦ ⟨hsz, ?_⟩, fun ⟨hsz, hopt⟩ ↦ ⟨hsz, by simp [hopt]⟩⟩
    unfold oneCutUniformRootRelabeledOpt at hget ⊢; rw [dite_eq_left ⟨hℓ1, hsz⟩] at hget ⊢
    simpa using hget
  rw [show μc (oneCutUniformRootRelabeledMap hℓ1 ⁻¹' {t''}) =
      μc {ω : OneCutSpace n | oneCutUniformRootRelabeledOpt ℓ ω = some t''} by
    rw [ProbabilityTheory.cond_apply (measurableSet_oneCutSpace _),
      ProbabilityTheory.cond_apply (measurableSet_oneCutSpace _), hinter],
    ← Measure.real_def, ← Measure.real_def]
  exact cond_oneCutMeasure_uniform_relabeled_root_eq hn hℓ1 hℓn t''

/-- Equation `\eqref{eq: z}`: for all `2 ≤ n` and `k : ℕ`, the conditional distribution of
`cauchyTailPMF` ($\mathbf{P}(\xi = k) = (k(k+1))^{-1}$) given $\xi < n$ coincides with the
uniform cut-size distribution `\eqref{eq: jump xi}` of $\xi^{(n)}$. -/
theorem cauchyTailPMF_cond_Iio_eq_uniformSize {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (ProbabilityTheory.cond cauchyTailPMF.toMeasure (Set.Iio n)).real {k} =
      (oneCutMeasure n).real {ω : OneCutSpace n | oneCutUniformSize ω = k} := by
  rw [oneCutMeasure_uniformSize_eq hn k]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hIio : cauchyTailPMF.toMeasure.real (Set.Iio n) = ((n : ℝ) - 1) / (n : ℝ) := by
    rw [show Set.Iio n = {m : ℕ | n ≤ m}ᶜ by ext m; simp,
      probReal_compl_eq_one_sub MeasurableSet.of_discrete,
      cauchyTailPMF_toMeasure_real_Ici (by omega : 1 ≤ n)]; field_simp
  split_ifs with hk
  · rcases hk with ⟨hk1, hkn⟩
    rw [ProbabilityTheory.cond_real_of_subset (measurableSet_singleton k)
      (Set.singleton_subset_iff.mpr hkn), hIio]
    have hk_mass : cauchyTailPMF.toMeasure.real {k} = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
      rw [Measure.real, cauchyTailPMF.toMeasure_apply_singleton k (measurableSet_singleton k),
        cauchyTailPMF_apply, ite_eq_right (by omega : k ≠ 0), ENNReal.coe_toReal]; simp [one_div]
    have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1' : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [hk_mass]; field_simp
  · by_cases hkn : k < n
    · obtain rfl : k = 0 := by omega
      rw [ProbabilityTheory.cond_real_of_subset (measurableSet_singleton 0)
        (Set.singleton_subset_iff.mpr hkn)]
      simp [Measure.real, cauchyTailPMF.toMeasure_apply_singleton 0 (measurableSet_singleton 0)]
    · rw [Measure.real, ProbabilityTheory.cond_apply measurableSet_Iio,
        (Set.disjoint_singleton_right.mpr hkn).inter_eq, measure_empty, mul_zero,
        ENNReal.toReal_zero]

/-! ### 4. Sequential Uniform Cutting Process $X_n$ and $X_n \stackrel{d}{=} M_n$ -/

private lemma mem_sector_congrOrderIso {V₁ V₂ : Type*} [Fintype V₁] [LinearOrder V₁]
    [Nonempty V₁] [Fintype V₂] [LinearOrder V₂] [Nonempty V₂] (f : V₁ ≃o V₂)
    (t : SimpleGraph.IncreasingTree V₁) (v x : V₁) :
    f x ∈ (SimpleGraph.IncreasingTree.congrOrderIso f t).2.isTree.sector
      (SimpleGraph.minVertex V₂) (f v) ↔ x ∈ t.2.isTree.sector (SimpleGraph.minVertex V₁) v := by
  simpa [cutSubtreeSet_def, cutLowerVertex_mk_of_le] using
    mem_cutSubtreeSet_congrOrderIso f t s(v, v) x

/-- Single uniform edge-cut step on `s : CutTreeState n` along edge index `idx : Fin (s.size - 1)`:
excises the descendant sector of `cutUpperVertex e`, retaining the root component. -/
noncomputable def CutTreeState.uniformCutStep {n : ℕ} (s : CutTreeState n)
    (idx : Fin (s.size - 1)) : CutTreeState n :=
  have hs : s.verts.Nonempty := Finset.card_pos.mp (by have := idx.2; rw [← s.size_def]; omega)
  let _inst : Nonempty s.verts := hs.to_subtype
  let T := s.toIncreasingTree hs
  let e : Sym2 s.verts := s.stepEdge idx hs
  let verts' : Finset (Set.Icc 1 n) :=
    (Finset.univ \ cutSubtreeFinsetOfVertex T (cutUpperVertex e)).map
      ⟨Subtype.val, Subtype.val_injective⟩
  let G' : SimpleGraph (Set.Icc 1 n) :=
    { Adj := fun u v ↦ u ∈ verts' ∧ v ∈ verts' ∧ s.graph.Adj u v
      symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ s.graph.loopless.irrefl _ h.2.2⟩ }
  { verts := verts', graph := G', adj_mem := fun _ _ h ↦ ⟨h.1, h.2.1⟩
    isIncreasing_induce := fun _ ↦ by
      let eSub := treeEdgeEquivFin T (Fin.cast (by rw [Fintype.card_coe]; rfl) idx)
      have hv : cutUpperVertex e ≠ SimpleGraph.minVertex s.verts := by
        rw [show e = eSub.1 from s.stepEdge_def idx hs]
        exact cutUpperVertex_ne_minVertex ((mem_treeEdgeFinset T).mp eSub.2)
      let iso : ↥(verts' : Set (Set.Icc 1 n)) ≃o
          ↥(T.2.isTree.sector (SimpleGraph.minVertex s.verts) (cutUpperVertex e))ᶜ :=
        { toFun := fun x ↦ ⟨⟨x.1, by
            rcases Finset.mem_map.mp x.2 with ⟨y, _, hyx⟩; exact hyx ▸ y.2⟩, by
            rcases Finset.mem_map.mp x.2 with ⟨y, hy, hyx⟩
            rw [Set.mem_compl_iff,
              show (⟨x.1, hyx ▸ y.2⟩ : s.verts) = y from Subtype.ext hyx.symm,
              ← mem_cutSubtreeFinsetOfVertex T (cutUpperVertex e)]
            exact (Finset.mem_sdiff.mp hy).2⟩
          invFun := fun y ↦ ⟨y.1.1, Finset.mem_map.mpr ⟨y.1, Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, mt (mem_cutSubtreeFinsetOfVertex T _ _).mp y.2⟩, rfl⟩⟩
          left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          map_rel_iff' := Iff.rfl }
      have hcomap : G'.induce (verts' : Set (Set.Icc 1 n)) =
          (T.induceComplSector hv).1.comap iso := by
        have hadj : ∀ x y : s.verts, T.1.Adj x y ↔ s.graph.Adj x.1 y.1 := fun x y ↦ by
          dsimp only [T]; rw [CutTreeState.toIncreasingTree_val, SimpleGraph.induce_adj]
        rw [SimpleGraph.IncreasingTree.induceComplSector_val]; ext a b
        simp only [G', SimpleGraph.comap_adj, hadj, Function.Embedding.subtype_apply,
          Finset.mem_coe.mp a.2, Finset.mem_coe.mp b.2, true_and]; rfl
      rw [hcomap]
      exact (SimpleGraph.isOrderIncreasingTree_comap_iff iso _).mpr (T.induceComplSector hv).2 }

private lemma CutTreeState.verts_uniformCutStep {n : ℕ} (s : CutTreeState n)
    (idx : Fin (s.size - 1)) (hs : s.verts.Nonempty) :
    (s.uniformCutStep idx).verts = (Finset.univ \ cutSubtreeFinsetOfVertex
      (s.toIncreasingTree hs) (cutUpperVertex (s.stepEdge idx hs))).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by rfl

private lemma CutTreeState.graph_uniformCutStep_adj {n : ℕ} (s : CutTreeState n)
    (idx : Fin (s.size - 1)) (u v : Set.Icc 1 n) : (s.uniformCutStep idx).graph.Adj u v ↔
      u ∈ (s.uniformCutStep idx).verts ∧ v ∈ (s.uniformCutStep idx).verts ∧
        s.graph.Adj u v := by rfl

private lemma mem_verts_uniformCutStep_iff {n : ℕ} (s : CutTreeState n) (idx : Fin (s.size - 1))
    (hs : s.verts.Nonempty) [Nonempty s.verts] (z : s.verts) :
    z.1 ∈ (s.uniformCutStep idx).verts ↔ z ∉ (s.toIncreasingTree hs).2.isTree.sector
      (SimpleGraph.minVertex s.verts) (cutUpperVertex (s.stepEdge idx hs)) := by
  rw [s.verts_uniformCutStep idx hs, Finset.mem_map]
  refine ⟨fun ⟨w, hw, hzw⟩ ↦ ?_, fun hz ↦ ⟨z, Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _, mt (mem_cutSubtreeFinsetOfVertex _ _ _).mp hz⟩, rfl⟩⟩
  obtain rfl : w = z := Subtype.ext hzw
  exact mt (mem_cutSubtreeFinsetOfVertex _ _ _).mpr (Finset.mem_sdiff.mp hw).2

private lemma CutTreeState.size_uniformCutStep_eq {n : ℕ} (s : CutTreeState n)
    (idx : Fin (s.size - 1)) (hs : s.verts.Nonempty) :
    (s.uniformCutStep idx).size = s.size -
      (cutSubtreeFinsetOfVertex (s.toIncreasingTree hs)
        (cutUpperVertex (s.stepEdge idx hs))).card := by
  rw [CutTreeState.size_def, s.verts_uniformCutStep idx hs, Finset.card_map,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe,
    ← CutTreeState.size_def]

private lemma CutTreeState.one_le_size_uniformCutStep {n : ℕ} (s : CutTreeState n)
    (idx : Fin (s.size - 1)) : 1 ≤ (s.uniformCutStep idx).size := by
  have hs : s.verts.Nonempty := Finset.card_pos.mp (by have := idx.2; rw [← s.size_def]; omega)
  let _inst : Nonempty s.verts := hs.to_subtype
  have hv : cutUpperVertex (s.stepEdge idx hs) ≠ SimpleGraph.minVertex s.verts := by
    rw [s.stepEdge_def]; exact cutUpperVertex_ne_minVertex ((mem_treeEdgeFinset _).mp
      (treeEdgeEquivFin _ (Fin.cast (by rw [Fintype.card_coe]; rfl) idx)).2)
  exact Finset.card_pos.mpr ⟨(SimpleGraph.minVertex s.verts).1,
    (mem_verts_uniformCutStep_iff s idx hs _).mpr
      ((s.toIncreasingTree hs).minVertex_mem_compl_sector hv)⟩

private lemma CutTreeState.size_uniformCutStep_lt {n : ℕ} (s : CutTreeState n)
    (idx : Fin (s.size - 1)) : (s.uniformCutStep idx).size < s.size := by
  have hs : s.verts.Nonempty := Finset.card_pos.mp (by have := idx.2; rw [← s.size_def]; omega)
  let _inst : Nonempty s.verts := hs.to_subtype
  have hpos : 0 < (cutSubtreeFinsetOfVertex (s.toIncreasingTree hs)
      (cutUpperVertex (s.stepEdge idx hs))).card :=
    Finset.card_pos.mpr ⟨_, (mem_cutSubtreeFinsetOfVertex _ _ _).mpr
      ((s.toIncreasingTree hs).2.isTree.self_mem_sector _ _)⟩
  have h2 : 2 ≤ s.size := by have := idx.2; omega
  rw [s.size_uniformCutStep_eq idx hs]; omega

private def UniformStateIso {n ℓ : ℕ} (s : CutTreeState n) (s' : CutTreeState ℓ) : Prop :=
  ∃ (hs : s.verts.Nonempty) (hs' : s'.verts.Nonempty) (f : s'.verts ≃o s.verts),
    s.toIncreasingTree hs = SimpleGraph.IncreasingTree.congrOrderIso f (s'.toIncreasingTree hs')

private lemma UniformStateIso.size_eq {n ℓ : ℕ} {s : CutTreeState n} {s' : CutTreeState ℓ}
    (h : UniformStateIso s s') : s.size = s'.size := by
  rcases h with ⟨_, _, f, _⟩
  rw [CutTreeState.size_def, CutTreeState.size_def, ← Fintype.card_coe s.verts,
    ← Fintype.card_coe s'.verts, Fintype.card_congr f.toEquiv]

private lemma mem_verts_of_mem_uniformCutStep {n : ℕ} {s : CutTreeState n}
    {idx : Fin (s.size - 1)} {x : Set.Icc 1 n} (hx : x ∈ (s.uniformCutStep idx).verts) :
    x ∈ s.verts := by
  have hs : s.verts.Nonempty := Finset.card_pos.mp (by have := idx.2; rw [← s.size_def]; omega)
  rw [s.verts_uniformCutStep idx hs, Finset.mem_map] at hx; rcases hx with ⟨y, _, hyx⟩
  exact hyx ▸ y.2

private lemma UniformStateIso.uniformCutStep {n ℓ : ℕ} {s : CutTreeState n} {s' : CutTreeState ℓ}
    (h : UniformStateIso s s') (idx : Fin (s.size - 1)) (idx' : Fin (s'.size - 1))
    (hidx : idx.1 = idx'.1) : UniformStateIso (s.uniformCutStep idx) (s'.uniformCutStep idx') := by
  rcases h with ⟨hs, hs', f, hT⟩
  let _inst : Nonempty s.verts := hs.to_subtype; let _inst' : Nonempty s'.verts := hs'.to_subtype
  have hcard : Fintype.card s'.verts = Fintype.card s.verts := Fintype.card_congr f.toEquiv
  have hedge : s.stepEdge idx hs = (s'.stepEdge idx' hs').map f := by
    rw [s.stepEdge_def, s'.stepEdge_def, show Fin.cast (by rw [Fintype.card_coe,
        CutTreeState.size_def]) idx = Fin.cast (congrArg (· - 1) hcard)
        (Fin.cast (by rw [Fintype.card_coe, CutTreeState.size_def]) idx') from
      Fin.ext (by simp [hidx]), hT]
    exact treeEdgeEquivFin_congrOrderIso f (s'.toIncreasingTree hs') _
  have hmem : ∀ x : s'.verts,
      (f x).1 ∈ (s.uniformCutStep idx).verts ↔ x.1 ∈ (s'.uniformCutStep idx').verts := fun x ↦ by
    rw [mem_verts_uniformCutStep_iff s idx hs (f x), mem_verts_uniformCutStep_iff s' idx' hs' x,
      hT, hedge, cutUpperVertex_map_orderIso]
    exact not_congr (mem_sector_congrOrderIso f (s'.toIncreasingTree hs') _ x)
  let hs₁ := Finset.card_pos.mp (s.one_le_size_uniformCutStep idx)
  let hs₁' := Finset.card_pos.mp (s'.one_le_size_uniformCutStep idx')
  let g : (s'.uniformCutStep idx').verts ≃o (s.uniformCutStep idx).verts :=
    { toFun := fun y ↦ ⟨(f ⟨y.1, mem_verts_of_mem_uniformCutStep y.2⟩).1, (hmem _).mpr y.2⟩
      invFun := fun z ↦ ⟨(f.symm ⟨z.1, mem_verts_of_mem_uniformCutStep z.2⟩).1,
        (hmem _).mp (by simp [z.2])⟩
      left_inv := fun _ ↦ Subtype.ext (by simp), right_inv := fun _ ↦ Subtype.ext (by simp)
      map_rel_iff' := fun {_ _} ↦ f.le_iff_le }
  refine ⟨hs₁, hs₁', g, ?_⟩; ext u v
  simp only [CutTreeState.toIncreasingTree_val, SimpleGraph.IncreasingTree.congrOrderIso_apply,
    SimpleGraph.comap_adj, Function.Embedding.subtype_apply,
    CutTreeState.graph_uniformCutStep_adj, u.2, v.2, (g.symm u).2, (g.symm v).2, true_and]
  have hgu : (⟨u.1, mem_verts_of_mem_uniformCutStep u.2⟩ : s.verts) =
      f ⟨(g.symm u).1, mem_verts_of_mem_uniformCutStep (g.symm u).2⟩ :=
    Subtype.ext (congrArg Subtype.val (g.apply_symm_apply u)).symm
  have hgv : (⟨v.1, mem_verts_of_mem_uniformCutStep v.2⟩ : s.verts) =
      f ⟨(g.symm v).1, mem_verts_of_mem_uniformCutStep (g.symm v).2⟩ :=
    Subtype.ext (congrArg Subtype.val (g.apply_symm_apply v)).symm
  have hL : s.graph.Adj u.1 v.1 ↔ (s.toIncreasingTree hs).1.Adj
      ⟨u.1, mem_verts_of_mem_uniformCutStep u.2⟩ ⟨v.1, mem_verts_of_mem_uniformCutStep v.2⟩ := by
    rw [CutTreeState.toIncreasingTree_val, SimpleGraph.induce_adj]
  rw [hL, hgu, hgv, hT]
  simp only [SimpleGraph.IncreasingTree.congrOrderIso_apply, SimpleGraph.comap_adj,
    OrderIso.symm_apply_apply, CutTreeState.toIncreasingTree_val, Function.Embedding.subtype_apply]

private lemma uniformStateIso_ofRecursiveTree {n ℓ : ℕ} [Nonempty (Set.Icc 1 n)] (hℓ1 : 1 ≤ ℓ)
    (ω₁ : OneCutSpace n) (hsz : oneCutUniformRootSize ω₁ = ℓ)
    (idx : Fin ((CutTreeState.ofRecursiveTree ω₁.1.1).size - 1))
    (hedge : (treeEdgeEquivFin ω₁.1.1 (Fin.cast (by simp) idx)).1 = ω₁.1.2) :
    UniformStateIso ((CutTreeState.ofRecursiveTree ω₁.1.1).uniformCutStep idx)
      (CutTreeState.ofRecursiveTree (oneCutUniformRootRelabeledMap hℓ1 ω₁)) := by
  let _instℓ : Nonempty (Set.Icc 1 ℓ) := nonempty_vertexSet hℓ1
  let s₀ := CutTreeState.ofRecursiveTree ω₁.1.1; let s₁ := s₀.uniformCutStep idx
  let t₂ := oneCutUniformRootRelabeledMap hℓ1 ω₁; let s₂ := CutTreeState.ofRecursiveTree t₂
  have hs₀ : s₀.verts.Nonempty := by
    rw [CutTreeState.ofRecursiveTree_verts]; exact Finset.univ_nonempty
  let _inst₀ : Nonempty s₀.verts := hs₀.to_subtype
  have hs₁ : s₁.verts.Nonempty := Finset.card_pos.mp (s₀.one_le_size_uniformCutStep idx)
  have hs₂ : s₂.verts.Nonempty := by
    rw [CutTreeState.ofRecursiveTree_verts]; exact Finset.univ_nonempty
  let f₀ : Set.Icc 1 n ≃o s₀.verts :=
    ⟨⟨fun x ↦ ⟨x, (by rw [CutTreeState.ofRecursiveTree_verts]; exact Finset.mem_univ x)⟩,
      Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  have hT₀ : s₀.toIncreasingTree hs₀ = SimpleGraph.IncreasingTree.congrOrderIso f₀ ω₁.1.1 := by
    ext a b; rw [CutTreeState.toIncreasingTree_val, SimpleGraph.induce_adj,
      CutTreeState.ofRecursiveTree_graph, SimpleGraph.IncreasingTree.congrOrderIso_apply,
      SimpleGraph.comap_adj]; rfl
  have hv : cutUpperVertex ω₁.1.2 ≠ SimpleGraph.minVertex (Set.Icc 1 n) :=
    cutUpperVertex_ne_minVertex ((mem_treeEdgeFinset ω₁.1.1).mp ω₁.2)
  let S := ω₁.1.1.2.isTree.sector (SimpleGraph.minVertex (Set.Icc 1 n)) (cutUpperVertex ω₁.1.2)
  let _instSc : Fintype ↥Sᶜ := Fintype.ofFinite ↥Sᶜ
  have hstep : s₀.stepEdge idx hs₀ = ω₁.1.2.map f₀ := by
    rw [s₀.stepEdge_def, hT₀]
    simpa [f₀, hedge] using treeEdgeEquivFin_congrOrderIso f₀ ω₁.1.1 (Fin.cast (by simp) idx)
  have hmem_s₁ : ∀ x : Set.Icc 1 n, x ∈ s₁.verts ↔ x ∈ Sᶜ := fun x ↦ by
    have hiff := mem_verts_uniformCutStep_iff s₀ idx hs₀ (f₀ x)
    rwa [hT₀, hstep, cutUpperVertex_map_orderIso, mem_sector_congrOrderIso] at hiff
  have hcardSc₀ : Fintype.card ↥Sᶜ = Fintype.card (Set.Icc 1 n) -
      (cutSubtreeFinsetOfVertex ω₁.1.1 (cutUpperVertex ω₁.1.2)).card := by
    have hW : ∀ x, x ∈ Finset.univ \ cutSubtreeFinsetOfVertex ω₁.1.1 (cutUpperVertex ω₁.1.2) ↔
        x ∈ Sᶜ := fun x ↦ by simp [S]
    rw [Fintype.card_congr (Equiv.subtypeEquivRight hW).symm, Fintype.card_coe,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hcardSc : Fintype.card ↥Sᶜ = ℓ := by
    rw [hcardSc₀, card_vertexSet, ← oneCutUniformSize_apply, ← oneCutUniformRootSize_apply, hsz]
  let iso : s₂.verts ≃o s₁.verts :=
    { toFun := fun x ↦ ⟨(orderIsoIccOfCardEq hcardSc x.1).1,
        (hmem_s₁ _).mpr (orderIsoIccOfCardEq hcardSc x.1).2⟩
      invFun := fun y ↦ ⟨(orderIsoIccOfCardEq hcardSc).symm ⟨y.1, (hmem_s₁ _).mp y.2⟩, by
        rw [CutTreeState.ofRecursiveTree_verts]; exact Finset.mem_univ _⟩
      left_inv := fun _ ↦ Subtype.ext (by simp), right_inv := fun _ ↦ Subtype.ext (by simp)
      map_rel_iff' := fun {_ _} ↦ (orderIsoIccOfCardEq hcardSc).le_iff_le }
  refine ⟨hs₁, hs₂, iso, ?_⟩
  have ht₂ : t₂ = relabelToIccOfCardEq hcardSc (ω₁.1.1.induceComplSector hv) := by
    have hopt := oneCutUniformRootRelabeledOpt_eq_some_map hℓ1 hsz
    unfold oneCutUniformRootRelabeledOpt at hopt
    rw [dite_eq_left ⟨hℓ1, hsz⟩, Option.some.injEq] at hopt
    rw [show t₂ = oneCutUniformRootRelabeledMap hℓ1 ω₁ from rfl, ← hopt,
      uniformCutComplRelabeled_eq_relabelToIccOfCardEq _ _ hv hcardSc₀, relabelToIccOfCardEq_comp]
  ext u v
  simp only [CutTreeState.toIncreasingTree_val, SimpleGraph.IncreasingTree.congrOrderIso_apply,
    SimpleGraph.comap_adj, Function.Embedding.subtype_apply, CutTreeState.graph_uniformCutStep_adj,
    u.2, v.2, true_and, CutTreeState.ofRecursiveTree_graph]
  change ω₁.1.1.1.Adj u.1 v.1 ↔ t₂.1.Adj (iso.symm u).1 (iso.symm v).1
  rw [ht₂, relabelToIccOfCardEq_apply_val, SimpleGraph.comap_adj,
    SimpleGraph.IncreasingTree.induceComplSector_val, SimpleGraph.induce_adj]; simp [iso]

/-- Sequential uniform cutting process $(G_t^{\mathrm{unif}})_{t \ge 0}$ on `CutProcessSpace n`. -/
noncomputable def uniformCuttingTreeSeq (n : ℕ) : ℕ → CutProcessSpace n → CutTreeState n
  | 0, ω => CutTreeState.ofRecursiveTree ω.1
  | t + 1, ω =>
      let s := uniformCuttingTreeSeq n t ω
      if h : 2 ≤ s.size then
        s.uniformCutStep (Fin.cast (Nat.max_eq_left (by omega))
          (ω.2 t ⟨s.size, Nat.lt_succ_of_le s.size_le⟩))
      else s

@[simp] lemma uniformCuttingTreeSeq_zero (n : ℕ) (ω : CutProcessSpace n) :
    uniformCuttingTreeSeq n 0 ω = CutTreeState.ofRecursiveTree ω.1 := by rfl

lemma uniformCuttingTreeSeq_succ (n t : ℕ) (ω : CutProcessSpace n) :
    uniformCuttingTreeSeq n (t + 1) ω =
      if h : 2 ≤ (uniformCuttingTreeSeq n t ω).size then
        (uniformCuttingTreeSeq n t ω).uniformCutStep (Fin.cast (Nat.max_eq_left (by omega))
          (ω.2 t ⟨(uniformCuttingTreeSeq n t ω).size,
            Nat.lt_succ_of_le (uniformCuttingTreeSeq n t ω).size_le⟩))
      else uniformCuttingTreeSeq n t ω := by rfl

@[simp] lemma uniformCuttingTreeSeq_succ_of_lt_two {n t : ℕ} {ω : CutProcessSpace n}
    (h : (uniformCuttingTreeSeq n t ω).size < 2) :
    uniformCuttingTreeSeq n (t + 1) ω = uniformCuttingTreeSeq n t ω := by
  rw [uniformCuttingTreeSeq_succ]; simp [not_le_of_gt h]

lemma uniformCuttingTreeSeq_succ_of_two_le {n t : ℕ} {ω : CutProcessSpace n}
    (h : 2 ≤ (uniformCuttingTreeSeq n t ω).size) :
    uniformCuttingTreeSeq n (t + 1) ω =
      (uniformCuttingTreeSeq n t ω).uniformCutStep (Fin.cast (Nat.max_eq_left (by omega))
        (ω.2 t ⟨(uniformCuttingTreeSeq n t ω).size,
          Nat.lt_succ_of_le (uniformCuttingTreeSeq n t ω).size_le⟩)) := by
  rw [uniformCuttingTreeSeq_succ]; simp [h]

/-- Each time-`t` state `uniformCuttingTreeSeq n t` is measurable on `CutProcessSpace n`. -/
theorem measurable_uniformCuttingTreeSeq (n t : ℕ) : Measurable (uniformCuttingTreeSeq n t) := by
  induction t with
  | zero => exact (show Measurable (CutTreeState.ofRecursiveTree (n := n)) from
      fun _ _ ↦ (Set.toFinite _).measurableSet).comp measurable_fst
  | succ t ih =>
    let stepFn : CutTreeState n × StepChoice n → CutTreeState n := fun p ↦
      if h : 2 ≤ p.1.size then p.1.uniformCutStep (Fin.cast (Nat.max_eq_left (by omega))
        (p.2 ⟨p.1.size, Nat.lt_succ_of_le p.1.size_le⟩)) else p.1
    exact (show Measurable stepFn from fun _ _ ↦ (Set.toFinite _).measurableSet).comp
      (ih.prodMk ((measurable_pi_apply t).comp measurable_snd))

/-- Active vertex count `(uniformCuttingTreeSeq n t ω).size` is nonincreasing in `t`. -/
theorem antitone_size_uniformCuttingTreeSeq (n : ℕ) (ω : CutProcessSpace n) :
    Antitone (fun t ↦ (uniformCuttingTreeSeq n t ω).size) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  by_cases h : 2 ≤ (uniformCuttingTreeSeq n t ω).size
  · rw [uniformCuttingTreeSeq_succ_of_two_le h]
    exact ((uniformCuttingTreeSeq n t ω).size_uniformCutStep_lt _).le
  · rw [uniformCuttingTreeSeq_succ_of_lt_two (lt_of_not_ge h)]

/-- For `1 ≤ n`, `(uniformCuttingTreeSeq n t ω).size ≥ 1` at every step `t`. -/
theorem one_le_size_uniformCuttingTreeSeq {n : ℕ} (hn : 1 ≤ n) (t : ℕ) (ω : CutProcessSpace n) :
    1 ≤ (uniformCuttingTreeSeq n t ω).size := by
  induction t with
  | zero => simpa using hn
  | succ t ih =>
    by_cases h : 2 ≤ (uniformCuttingTreeSeq n t ω).size
    · rw [uniformCuttingTreeSeq_succ_of_two_le h]
      exact (uniformCuttingTreeSeq n t ω).one_le_size_uniformCutStep _
    · rw [uniformCuttingTreeSeq_succ_of_lt_two (lt_of_not_ge h)]; exact ih

/-- Quantitative pathwise decay: `(uniformCuttingTreeSeq n t ω).size ≤ max 1 (n - t)`. -/
theorem size_uniformCuttingTreeSeq_le_max_one_sub (n t : ℕ) (ω : CutProcessSpace n) :
    (uniformCuttingTreeSeq n t ω).size ≤ max 1 (n - t) := by
  induction t with
  | zero => simp only [uniformCuttingTreeSeq_zero, CutTreeState.size_ofRecursiveTree]; omega
  | succ t ih =>
    by_cases h : 2 ≤ (uniformCuttingTreeSeq n t ω).size
    · rw [uniformCuttingTreeSeq_succ_of_two_le h]
      have hlt := CutTreeState.size_uniformCutStep_lt (uniformCuttingTreeSeq n t ω)
        (Fin.cast (Nat.max_eq_left (by omega))
          (ω.2 t ⟨(uniformCuttingTreeSeq n t ω).size,
            Nat.lt_succ_of_le (uniformCuttingTreeSeq n t ω).size_le⟩))
      omega
    · rw [uniformCuttingTreeSeq_succ_of_lt_two (lt_of_not_ge h)]; omega

/-- Pathwise isolation of the root by step `n - 1` (`1 ≤ n`). -/
theorem size_uniformCuttingTreeSeq_pred_eq_one {n : ℕ} (hn : 1 ≤ n) (ω : CutProcessSpace n) :
    (uniformCuttingTreeSeq n (n - 1) ω).size = 1 := by
  have h1 := one_le_size_uniformCuttingTreeSeq hn (n - 1) ω
  have h2 := size_uniformCuttingTreeSeq_le_max_one_sub n (n - 1) ω; omega

/-- Number of uniform edge cuts $X_n$ required to isolate the root of $T_n$, with
$X_0 = X_1 = 0$. -/
noncomputable def uniformDeletionCuts (n : ℕ) (ω : CutProcessSpace n) : ℕ :=
  if n ≤ 1 then 0 else sInf {t : ℕ | 1 ≤ t ∧ (uniformCuttingTreeSeq n t ω).size = 1}
lemma uniformDeletionCuts_def (n : ℕ) (ω : CutProcessSpace n) :
    uniformDeletionCuts n ω =
      if n ≤ 1 then 0 else sInf {t : ℕ | 1 ≤ t ∧ (uniformCuttingTreeSeq n t ω).size = 1} := by rfl
lemma uniformDeletionCuts_of_le_one {n : ℕ} (hn : n ≤ 1) (ω : CutProcessSpace n) :
    uniformDeletionCuts n ω = 0 := by rw [uniformDeletionCuts_def, ite_eq_left hn]

private lemma nonempty_uniformHaltingSet {n : ℕ} (hn : 2 ≤ n) (ω : CutProcessSpace n) :
    ({t : ℕ | 1 ≤ t ∧ (uniformCuttingTreeSeq n t ω).size = 1}).Nonempty :=
  ⟨n - 1, by omega, size_uniformCuttingTreeSeq_pred_eq_one (by omega) ω⟩

/-- For `2 ≤ n`, `1 ≤ uniformDeletionCuts n ω` everywhere. -/
theorem one_le_uniformDeletionCuts {n : ℕ} (hn : 2 ≤ n) (ω : CutProcessSpace n) :
    1 ≤ uniformDeletionCuts n ω := by
  rw [uniformDeletionCuts_def, ite_eq_right (by omega)]
  exact (Nat.sInf_mem (nonempty_uniformHaltingSet hn ω)).1

/-- For `2 ≤ n`, `uniformDeletionCuts n ω ≤ n - 1` everywhere. -/
theorem uniformDeletionCuts_le_sub_one {n : ℕ} (hn : 2 ≤ n) (ω : CutProcessSpace n) :
    uniformDeletionCuts n ω ≤ n - 1 := by
  rw [uniformDeletionCuts_def, ite_eq_right (by omega)]
  exact Nat.sInf_le ⟨by omega, size_uniformCuttingTreeSeq_pred_eq_one (by omega) ω⟩

/-- At the halting time `uniformDeletionCuts n ω`, the active tree has size `1` (`1 ≤ n`). -/
theorem size_uniformCuttingTreeSeq_uniformDeletionCuts {n : ℕ} (hn : 1 ≤ n)
    (ω : CutProcessSpace n) :
    (uniformCuttingTreeSeq n (uniformDeletionCuts n ω) ω).size = 1 := by
  by_cases hn1 : n ≤ 1
  · obtain rfl : n = 1 := by omega
    rw [uniformDeletionCuts_of_le_one hn1]; simp
  · have hmem := Nat.sInf_mem (nonempty_uniformHaltingSet (by omega) ω)
    rw [uniformDeletionCuts_def, ite_eq_right hn1]; exact hmem.2

/-- For `2 ≤ n` and `1 ≤ k`, `uniformDeletionCuts n ω ≤ k` iff
`(uniformCuttingTreeSeq n k ω).size = 1`. -/
theorem uniformDeletionCuts_le_iff {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (ω : CutProcessSpace n) :
    uniformDeletionCuts n ω ≤ k ↔ (uniformCuttingTreeSeq n k ω).size = 1 :=
  ⟨fun hle ↦ le_antisymm ((antitone_size_uniformCuttingTreeSeq n ω hle).trans_eq
      (size_uniformCuttingTreeSeq_uniformDeletionCuts (by omega) ω))
    (one_le_size_uniformCuttingTreeSeq (by omega) k ω),
  fun hsz ↦ by rw [uniformDeletionCuts_def, ite_eq_right (by omega)]; exact Nat.sInf_le ⟨hk, hsz⟩⟩

/-- `uniformDeletionCuts n` ($X_n$) is measurable on `CutProcessSpace n`. -/
theorem measurable_uniformDeletionCuts (n : ℕ) : Measurable (uniformDeletionCuts n) := by
  by_cases hn : n ≤ 1
  · rw [show uniformDeletionCuts n = fun _ ↦ 0 from funext (uniformDeletionCuts_of_le_one hn)]
    exact measurable_const
  · have hn2 : 2 ≤ n := by omega
    have hle : ∀ m : ℕ, MeasurableSet {ω : CutProcessSpace n | uniformDeletionCuts n ω ≤ m} :=
      fun m ↦ by
        rcases eq_or_ne m 0 with rfl | hm0
        · rw [show {ω : CutProcessSpace n | uniformDeletionCuts n ω ≤ 0} = ∅ by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            have := one_le_uniformDeletionCuts hn2 ω; omega]
          exact MeasurableSet.empty
        · rw [show {ω : CutProcessSpace n | uniformDeletionCuts n ω ≤ m} =
              uniformCuttingTreeSeq n m ⁻¹' {s : CutTreeState n | s.size = 1} by
            ext ω; simp [uniformDeletionCuts_le_iff hn2 (by omega : 1 ≤ m)]]
          exact measurable_uniformCuttingTreeSeq n m MeasurableSet.of_discrete
    refine measurable_to_countable' fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [show uniformDeletionCuts n ⁻¹' ({0} : Set ℕ) = ∅ by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        have := one_le_uniformDeletionCuts hn2 ω; omega]
      exact MeasurableSet.empty
    · rw [show uniformDeletionCuts n ⁻¹' ({k} : Set ℕ) =
          {ω | uniformDeletionCuts n ω ≤ k} \ {ω | uniformDeletionCuts n ω ≤ k - 1} by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff,
          Set.mem_ofPred_eq]; omega]
      exact (hle k).diff (hle (k - 1))

/-- Restrict a step choice table from size `n` down to `ℓ ≤ n`. -/
def restrictStepChoice {n ℓ : ℕ} (hℓn : ℓ ≤ n) (c : StepChoice n) : StepChoice ℓ :=
  fun m ↦ c ⟨m.1, by omega⟩
lemma restrictStepChoice_def {n ℓ : ℕ} (hℓn : ℓ ≤ n) (c : StepChoice n) :
    restrictStepChoice hℓn c = fun (m : Fin (ℓ + 1)) ↦ c ⟨m.1, by omega⟩ := by rfl
@[simp] lemma restrictStepChoice_apply {n ℓ : ℕ} (hℓn : ℓ ≤ n) (c : StepChoice n)
    (m : Fin (ℓ + 1)) : restrictStepChoice hℓn c m = c ⟨m.1, by omega⟩ := by rfl

private lemma stepChoice_val_eq {n : ℕ} (c : StepChoice n) {m₁ m₂ : Fin (n + 1)}
    (hm : m₁.1 = m₂.1) : (c m₁).1 = (c m₂).1 := by obtain rfl : m₁ = m₂ := Fin.ext hm; rfl

/-- First uniform cut `(T_n, e_0)` extracted from `(T_n, c_0)` (`2 ≤ n`). -/
noncomputable def firstUniformCutFromPair {n : ℕ} (hn : 2 ≤ n)
    (p : RecursiveTree n × StepChoice n) : OneCutSpace n :=
  let _inst : Nonempty (Set.Icc 1 n) := nonempty_vertexSet (by omega)
  let idx : Fin (n - 1) := Fin.cast (Nat.max_eq_left (by omega)) (p.2 ⟨n, Nat.lt_succ_self n⟩)
  let eSub := treeEdgeEquivFin p.1 (Fin.cast (by rw [card_vertexSet]) idx); ⟨(p.1, eSub.1), eSub.2⟩

lemma firstUniformCutFromPair_eq_symm {n : ℕ} (hn : 2 ≤ n) (p : RecursiveTree n × StepChoice n) :
    firstUniformCutFromPair hn p = (oneCutEquivProdFin (by omega)).symm
      (p.1, Fin.cast (Nat.max_eq_left (show 1 ≤ n - 1 by omega))
        (p.2 ⟨n, Nat.lt_succ_self n⟩)) := by
  let _inst : Nonempty (Set.Icc 1 n) := nonempty_vertexSet (by omega)
  refine Subtype.ext ?_; rw [oneCutEquivProdFin_symm_val (by omega)]
  exact Prod.ext rfl (congrArg (fun j ↦ (treeEdgeEquivFin p.1 j).1) (Fin.ext (by simp)))

/-- First uniform cut `(T_n, e_0)` extracted at step `0` from `ω : CutProcessSpace n` (`2 ≤ n`). -/
noncomputable def firstUniformCutOfProcess {n : ℕ} (hn : 2 ≤ n) (ω : CutProcessSpace n) :
    OneCutSpace n := firstUniformCutFromPair hn (ω.1, ω.2 0)

@[simp] lemma firstUniformCutOfProcess_apply {n : ℕ} (hn : 2 ≤ n) (ω : CutProcessSpace n) :
    firstUniformCutOfProcess hn ω = firstUniformCutFromPair hn (ω.1, ω.2 0) := by rfl

private lemma uniformCuttingTreeSeq_succ_iso {n ℓ : ℕ} (hn : 2 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (ω : CutProcessSpace n) (hsz : oneCutUniformRootSize (firstUniformCutOfProcess hn ω) = ℓ) :
    let ω₁ := firstUniformCutOfProcess hn ω
    let hℓn : ℓ ≤ n := by rw [← hsz]; exact (oneCutUniformRootSize_lt _).le
    let ω' : CutProcessSpace ℓ :=
      (oneCutUniformRootRelabeledMap hℓ1 ω₁, fun t ↦ restrictStepChoice hℓn (ω.2 (t + 1)))
    ∀ t : ℕ, UniformStateIso (uniformCuttingTreeSeq n (t + 1) ω)
      (uniformCuttingTreeSeq ℓ t ω') := by
  intro ω₁ hℓn ω' t; let _inst : Nonempty (Set.Icc 1 n) := nonempty_vertexSet (by omega)
  induction t with
  | zero =>
    have h2 : 2 ≤ (uniformCuttingTreeSeq n 0 ω).size := by simpa using hn
    rw [uniformCuttingTreeSeq_succ_of_two_le h2]
    change UniformStateIso ((CutTreeState.ofRecursiveTree ω.1).uniformCutStep _) _
    refine uniformStateIso_ofRecursiveTree hℓ1 ω₁ hsz _ (congrArg (fun j ↦
      (treeEdgeEquivFin ω.1 j).1) (Fin.ext (stepChoice_val_eq (ω.2 0) (by simp))))
  | succ t ih =>
    have hsz_t := ih.size_eq
    by_cases h2 : 2 ≤ (uniformCuttingTreeSeq n (t + 1) ω).size
    · have h2' : 2 ≤ (uniformCuttingTreeSeq ℓ t ω').size := hsz_t ▸ h2
      conv_lhs => rw [uniformCuttingTreeSeq_succ_of_two_le h2]
      conv_rhs => rw [uniformCuttingTreeSeq_succ_of_two_le h2']
      exact ih.uniformCutStep _ _ (stepChoice_val_eq (ω.2 (t + 1)) (by simp [hsz_t]))
    · have h2' : (uniformCuttingTreeSeq ℓ t ω').size < 2 := by omega
      conv_lhs => rw [uniformCuttingTreeSeq_succ_of_lt_two (lt_of_not_ge h2)]
      conv_rhs => rw [uniformCuttingTreeSeq_succ_of_lt_two h2']
      exact ih

/-- First-step halting-time shift for `uniformDeletionCuts n` when the remaining root tree has
size `1 ≤ ℓ` (`2 ≤ n`). -/
theorem uniformDeletionCuts_eq_succ_of_iso {n ℓ : ℕ} (hn : 2 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (ω : CutProcessSpace n) (hsz : oneCutUniformRootSize (firstUniformCutOfProcess hn ω) = ℓ) :
    let ω₁ := firstUniformCutOfProcess hn ω
    let hℓn : ℓ ≤ n := by rw [← hsz]; exact (oneCutUniformRootSize_lt _).le
    uniformDeletionCuts n ω = uniformDeletionCuts ℓ
      (oneCutUniformRootRelabeledMap hℓ1 ω₁, fun t ↦ restrictStepChoice hℓn (ω.2 (t + 1))) + 1 := by
  intro ω₁ hℓn
  let ω' : CutProcessSpace ℓ :=
    (oneCutUniformRootRelabeledMap hℓ1 ω₁, fun t ↦ restrictStepChoice hℓn (ω.2 (t + 1)))
  have hiso := uniformCuttingTreeSeq_succ_iso hn hℓ1 ω hsz
  by_cases hℓ : ℓ ≤ 1
  · obtain rfl : ℓ = 1 := by omega
    rw [uniformDeletionCuts_of_le_one hℓ, zero_add]
    have h1 : (uniformCuttingTreeSeq n 1 ω).size = 1 := by simpa using (hiso 0).size_eq
    exact le_antisymm ((uniformDeletionCuts_le_iff hn le_rfl ω).mpr h1)
      (one_le_uniformDeletionCuts hn ω)
  · have hℓ2 : 2 ≤ ℓ := by omega
    have hj1 : 1 ≤ uniformDeletionCuts ℓ ω' := one_le_uniformDeletionCuts hℓ2 ω'
    have hle : uniformDeletionCuts n ω ≤ uniformDeletionCuts ℓ ω' + 1 := by
      rw [uniformDeletionCuts_le_iff hn (by omega), (hiso _).size_eq]
      exact size_uniformCuttingTreeSeq_uniformDeletionCuts hℓ1 ω'
    have hge : uniformDeletionCuts ℓ ω' + 1 ≤ uniformDeletionCuts n ω := by
      have h1 : 1 ≤ uniformDeletionCuts n ω := one_le_uniformDeletionCuts hn ω
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : uniformDeletionCuts n ω ≠ 0)
      rw [Nat.succ_eq_add_one] at hm
      rw [hm]; refine Nat.succ_le_succ ((uniformDeletionCuts_le_iff hℓ2 ?_ ω').mpr ?_)
      · by_contra hm0; obtain rfl : m = 0 := by omega
        have hsz1 := size_uniformCuttingTreeSeq_uniformDeletionCuts (by omega) ω
        rw [hm, zero_add, (hiso 0).size_eq] at hsz1; simp at hsz1; omega
      · rw [← (hiso m).size_eq, ← hm]
        exact size_uniformCuttingTreeSeq_uniformDeletionCuts (by omega) ω
    exact le_antisymm hle hge

end Papers.arxiv_2408_05168
