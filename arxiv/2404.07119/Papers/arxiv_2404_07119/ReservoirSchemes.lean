module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio J. del Razo, Margarita Kostré,
   "Open reaction-diffusion systems: bridging probabilistic theory and simulations across
   scales", arXiv:2404.07119 (v1), https://arxiv.org/abs/2404.07119, DOI:
   https://doi.org/10.1088/1751-8121/adc520. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.CDF

/-!
# Reservoir Injection Schemes, Sampling Densities, and First-Order Reactions

Formalizes reservoir-injection, sampling-density, and first-order reaction constructions from
del Razo and Kostré (`arXiv:2404.07119v1`) under standard Lean axioms (cap and shell geometry live
in `InterfaceGeometry`):
1. Constant and time-dependent first-order reaction probabilities (`eq:probReact`, `eq:probReact2`).
2. Gillespie (`sec:gillespexact`) vs explicit binomial (`sec:explicitScheme`) equivalence for
   `nR : ℕ`, clamped tau-leaping rate (`sec:tauleapresint`, `eq:tauleap`), Figure 6
   (`alg:injection`, `InjectionExplicit`) sample counting, zero-jump mass, and normalization.
3. Counterexample showing the explicit and Gillespie schemes disagree for `nR = 3 / 2`.
4. Spatial position sampling density normalization in 1D and 2D (`eq:distSampling`).

## Main declarations

* `firstOrderReactProb`, `expMeasure_real_Iic`, `timeDepReactProb`, `timeDepReactProb_bounds`,
  `timeDepReactProb_hasDerivAt_zero`: constant and time-dependent first-order reaction laws.
* `gillespieDeathProb`, `explicitBinomialProb`, `explicitInjectionProb`,
  `gillespieDeathProb_eq_binomial`: integer-count Gillespie vs explicit binomial equivalence.
* `tauLeapStepRate`, `explicitInjectionSampleCount`, `explicitInjectionProb_zero_eq_exp`,
  `explicitInjectionProb_sum_one`: tau-leap clamping, Figure 6 (`alg:injection`,
  `InjectionExplicit`) loop, and normalization.
* `gillespieTwoStepProb`, `explicitTwoStepProb`, `fractional_injection_counterexample`:
  non-equivalence at `nR = 3 / 2`.
* `samplingDensity1D`, `samplingDensity2D`, `integral_samplingDensity1D_eq_one`,
  `integral_samplingDensity2D_eq_one`: normalized 1D and 2D spatial sampling densities.

## Source correspondence

Formalizes `sec:resinteraction` (`sec:tauleapresint`, `eq:tauleap`, `sec:gillespexact`,
`sec:explicitScheme`, Figure 6 (`alg:injection`, `InjectionExplicit`)) and `sec:reactschemes`
(`eq:distSampling`, `eq:probReact`, `eq:probReact2`) of
`CDME_opensystems.tex` (`arXiv:2404.07119v1`);
cap and boundary-shell geometry is in `InterfaceGeometry`.

## Formalization Notes

In `sec:explicitScheme`, the explicit fractional scheme (`n_R = [n_R] + ε`) is claimed to be
exact like Gillespie. `fractional_injection_counterexample` proves their two-jump probabilities
differ strictly at `n_R = 3 / 2` (`[n_R] = 1`, `ε = 1 / 2`) for all `γ > 0` and `τ > 0`.
-/

public section

namespace Papers.arxiv_2404_07119

open MeasureTheory ProbabilityTheory Real Filter Set

/-! ### 1. First-order reaction probability -/

/-- Probability that a first-order reaction with constant rate `lam` fires within time `τ`. -/
noncomputable def firstOrderReactProb (lam τ : ℝ) : ℝ := 1 - Real.exp (-(lam * τ))

theorem firstOrderReactProb_def :
    firstOrderReactProb = fun lam τ ↦ 1 - Real.exp (-(lam * τ)) := by rfl

@[simp]
theorem firstOrderReactProb_apply (lam τ : ℝ) :
    firstOrderReactProb lam τ = 1 - Real.exp (-(lam * τ)) := by rfl

/-- An exponentially distributed waiting time with rate `lam > 0` falls in `[0, τ]` with
probability `1 - exp (-(lam * τ))` for `τ ≥ 0`. -/
theorem expMeasure_real_Iic {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 ≤ τ) :
    (ProbabilityTheory.expMeasure lam).real (Set.Iic τ) = 1 - Real.exp (-(lam * τ)) := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.expMeasure lam) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  rw [← @ProbabilityTheory.cdf_eq_real _ hprob τ,
    ProbabilityTheory.cdf_expMeasure_eq hlam τ, ite_eq_left_iff.mpr (fun hn ↦ absurd hτ hn)]

/-- Reformulation of `expMeasure_real_Iic` in terms of `firstOrderReactProb`. -/
theorem expMeasure_real_Iic_eq_firstOrderReactProb {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 ≤ τ) :
    (ProbabilityTheory.expMeasure lam).real (Set.Iic τ) = firstOrderReactProb lam τ :=
  expMeasure_real_Iic hlam hτ

/-! ### 2. Pure-death Gillespie vs explicit binomial reservoir injection (integer `nR`) -/

/-- Exact transition probability that `k` out of `n` initially available reservoir particles jump
within time `τ` under the pure-death Gillespie waiting-time process with jump rate `γ` per
particle. -/
noncomputable def gillespieDeathProb (γ : ℝ) (n k : ℕ) (τ : ℝ) : ℝ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℝ → ℝ)
    (fun m t ↦ Real.exp (-((m : ℝ) * γ * t)))
    (fun _ ih m t ↦ match m with
      | 0 => 0
      | m + 1 => ∫ s in (0 : ℝ)..t,
          ((m : ℝ) + 1) * γ * Real.exp (-(((m : ℝ) + 1) * γ * s)) * ih m (t - s))
    k n τ

@[simp]
theorem gillespieDeathProb_zero (γ : ℝ) (n : ℕ) (τ : ℝ) :
    gillespieDeathProb γ n 0 τ = Real.exp (-((n : ℝ) * γ * τ)) := by rfl

@[simp]
theorem gillespieDeathProb_zero_succ (γ : ℝ) (k : ℕ) (τ : ℝ) :
    gillespieDeathProb γ 0 (k + 1) τ = 0 := by rfl

theorem gillespieDeathProb_succ_succ (γ : ℝ) (n k : ℕ) (τ : ℝ) :
    gillespieDeathProb γ (n + 1) (k + 1) τ =
      ∫ t in (0 : ℝ)..τ,
        ((n : ℝ) + 1) * γ * Real.exp (-(((n : ℝ) + 1) * γ * t)) *
          gillespieDeathProb γ n k (τ - t) := by rfl

/-- Clamped single-particle jump probability in `unitInterval` for the explicit injection
scheme. -/
noncomputable def injectionJumpProb (γ τ : ℝ) : unitInterval :=
  ⟨max 0 (1 - Real.exp (-(γ * τ))),
    le_max_left 0 _,
    max_le zero_le_one (sub_le_self 1 (Real.exp_pos _).le)⟩

theorem injectionJumpProb_def :
    injectionJumpProb = fun γ τ ↦
      (⟨max 0 (1 - Real.exp (-(γ * τ))),
        le_max_left 0 _,
        max_le zero_le_one (sub_le_self 1 (Real.exp_pos _).le)⟩ : unitInterval) := by rfl

theorem coe_injectionJumpProb_of_nonneg {γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 ≤ τ) :
    (injectionJumpProb γ τ : ℝ) = 1 - Real.exp (-(γ * τ)) := by
  rw [injectionJumpProb]
  exact max_eq_right
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hγ hτ))))

/-- Probability of injecting `k` particles from an integer reservoir count `n` in time `τ`
under the explicit binomial injection scheme. -/
noncomputable def explicitBinomialProb (γ : ℝ) (n k : ℕ) (τ : ℝ) : ℝ :=
  (ProbabilityTheory.binomial n (injectionJumpProb γ τ)).real {k}

theorem explicitBinomialProb_def :
    explicitBinomialProb = fun γ n k τ ↦
      (ProbabilityTheory.binomial n (injectionJumpProb γ τ)).real {k} := by rfl

/-- Closed-form binomial identity for `explicitBinomialProb` when `0 ≤ γ` and `0 ≤ τ`. -/
theorem explicitBinomialProb_eq (γ : ℝ) (n k : ℕ) (τ : ℝ) (hγ : 0 ≤ γ) (hτ : 0 ≤ τ) :
    explicitBinomialProb γ n k τ =
      (n.choose k : ℝ) * (1 - Real.exp (-(γ * τ))) ^ k * (Real.exp (-(γ * τ))) ^ (n - k) := by
  rw [explicitBinomialProb, ProbabilityTheory.binomial_real_singleton,
    coe_injectionJumpProb_of_nonneg hγ hτ]
  ring_nf

/-- Explicit injection probability for a general particle count `m + ε` (`m = ⌊nR⌋`,
`0 ≤ ε < 1`), representing the sum of a `Binomial(m, p₁)` count and an independent
`Bernoulli(p_ε)` fractional jump. -/
noncomputable def explicitInjectionProb (γ : ℝ) (m : ℕ) (ε : ℝ) (k : ℕ) (τ : ℝ) : ℝ :=
  match k with
  | 0 => explicitBinomialProb γ m 0 τ * (1 - firstOrderReactProb (ε * γ) τ)
  | k + 1 =>
      explicitBinomialProb γ m (k + 1) τ * (1 - firstOrderReactProb (ε * γ) τ) +
        explicitBinomialProb γ m k τ * firstOrderReactProb (ε * γ) τ

@[simp]
theorem explicitInjectionProb_zero (γ : ℝ) (m : ℕ) (ε τ : ℝ) :
    explicitInjectionProb γ m ε 0 τ =
      explicitBinomialProb γ m 0 τ * (1 - firstOrderReactProb (ε * γ) τ) := by rfl

@[simp]
theorem explicitInjectionProb_succ (γ : ℝ) (m : ℕ) (ε : ℝ) (k : ℕ) (τ : ℝ) :
    explicitInjectionProb γ m ε (k + 1) τ =
      explicitBinomialProb γ m (k + 1) τ * (1 - firstOrderReactProb (ε * γ) τ) +
        explicitBinomialProb γ m k τ * firstOrderReactProb (ε * γ) τ := by rfl

/-- When the fractional part `ε = 0`, `explicitInjectionProb` reduces to `explicitBinomialProb`. -/
theorem explicitInjectionProb_zero_frac (γ : ℝ) (m k : ℕ) (τ : ℝ) :
    explicitInjectionProb γ m 0 k τ = explicitBinomialProb γ m k τ := by
  cases k <;> simp [firstOrderReactProb]

/-- Closed-form binomial identity for the pure-death Gillespie probabilities for all `n k : ℕ`
and `γ τ : ℝ`. -/
theorem gillespieDeathProb_eq_formula (γ : ℝ) (n k : ℕ) (τ : ℝ) :
    gillespieDeathProb γ n k τ =
      (n.choose k : ℝ) * (1 - Real.exp (-(γ * τ))) ^ k * (Real.exp (-(γ * τ))) ^ (n - k) := by
  induction k generalizing n τ with
  | zero =>
    rw [gillespieDeathProb_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero,
      one_mul, Nat.sub_zero, ← Real.exp_nat_mul]
    congr 1; ring
  | succ k ih =>
    cases n with
    | zero =>
      rw [gillespieDeathProb_zero_succ, Nat.choose_zero_succ, Nat.cast_zero, zero_mul, zero_mul]
    | succ n =>
      rw [gillespieDeathProb_succ_succ]
      simp_rw [ih n]
      by_cases hkn : k ≤ n
      · rw [Nat.succ_sub_succ_eq_sub n k]
        let c : ℝ := (n.choose k : ℝ) * ((n : ℝ) + 1) / ((k : ℝ) + 1)
        let F : ℝ → ℝ := fun t ↦
          -c * (Real.exp (-(γ * τ))) ^ (n - k) *
            (Real.exp (-(γ * t)) - Real.exp (-(γ * τ))) ^ (k + 1)
        have hc : c = ((n + 1).choose (k + 1) : ℝ) := by
          have hchooseR : ((n : ℝ) + 1) * (n.choose k : ℝ) =
              ((n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
            exact_mod_cast Nat.add_one_mul_choose_eq n k
          dsimp [c]; rw [mul_comm _ ((n : ℝ) + 1), hchooseR]
          exact mul_div_cancel_right₀ _ (by positivity)
        have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) τ, HasDerivAt F
            (((n : ℝ) + 1) * γ * Real.exp (-(((n : ℝ) + 1) * γ * t)) *
              ((n.choose k : ℝ) * (1 - Real.exp (-(γ * (τ - t)))) ^ k *
                (Real.exp (-(γ * (τ - t)))) ^ (n - k))) t := by
          intro t _
          have hdF := ((((((hasDerivAt_id' t).const_mul (-γ)).exp.sub_const
            (Real.exp (-(γ * τ)))).pow (k + 1)).const_mul
            (-c * (Real.exp (-(γ * τ))) ^ (n - k))))
          convert hdF using 1
          · funext s; simp only [F, neg_mul, Pi.pow_apply]
          · have hnk : (n : ℝ) + 1 = (k : ℝ) + 1 + ((n - k : ℕ) : ℝ) := by
              exact_mod_cast (by omega : n + 1 = k + 1 + (n - k))
            have hexp_split : Real.exp (-(((n : ℝ) + 1) * γ * t)) =
                Real.exp (-(γ * t)) * (Real.exp (-(γ * t))) ^ k *
                  (Real.exp (-(γ * t))) ^ (n - k) := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
              congr 1; rw [hnk]; ring
            have hexp_diff : Real.exp (-(γ * t)) - Real.exp (-(γ * τ)) =
                Real.exp (-(γ * t)) * (1 - Real.exp (-(γ * (τ - t)))) := by
              rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
            have hexp_tau : Real.exp (-(γ * τ)) =
                Real.exp (-(γ * t)) * Real.exp (-(γ * (τ - t))) := by
              rw [← Real.exp_add]; congr 1; ring
            simp only [neg_mul]
            rw [hexp_split, hexp_diff, mul_pow, hexp_tau, mul_pow]
            have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
            dsimp [c]; push_cast; field_simp [hk0]
        have hint : IntervalIntegrable
            (fun t ↦ ((n : ℝ) + 1) * γ * Real.exp (-(((n : ℝ) + 1) * γ * t)) *
              ((n.choose k : ℝ) * (1 - Real.exp (-(γ * (τ - t)))) ^ k *
                (Real.exp (-(γ * (τ - t)))) ^ (n - k))) volume 0 τ :=
          Continuous.intervalIntegrable (by fun_prop) 0 τ
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
        have hFτ : F τ = 0 := by simp [F]
        have hF0 : F 0 =
            -c * (Real.exp (-(γ * τ))) ^ (n - k) * (1 - Real.exp (-(γ * τ))) ^ (k + 1) := by
          simp [F]
        rw [hFτ, hF0, hc]; ring
      · have hgt : n < k := Nat.lt_of_not_le hkn
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hgt)]
        simp

/-- For integer average reservoir particle count `n : ℕ`, the pure-death Gillespie injection
probabilities agree identically with the explicit binomial injection probabilities for all
`γ ≥ 0` and `τ ≥ 0`. -/
theorem gillespieDeathProb_eq_binomial {γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 ≤ τ) (n k : ℕ) :
    gillespieDeathProb γ n k τ = explicitBinomialProb γ n k τ := by
  rw [gillespieDeathProb_eq_formula, explicitBinomialProb_eq γ n k τ hγ hτ]

/-! ### 3. Fractional-`nR` counterexample (`nR = 3 / 2`) -/

/-- Probability that the first two waiting times `T₀ ~ Exp(nR * γ)` and `T₁ ~ Exp((nR - 1) * γ)`
of the Gillespie pure-death process satisfy `T₀ + T₁ ≤ τ`. -/
noncomputable def gillespieTwoStepProb (γ nR τ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..τ,
    (nR * γ * Real.exp (-(nR * γ * t))) * (1 - Real.exp (-((nR - 1) * γ * (τ - t))))

theorem gillespieTwoStepProb_def :
    gillespieTwoStepProb = fun γ nR τ ↦
      ∫ t in (0 : ℝ)..τ,
        (nR * γ * Real.exp (-(nR * γ * t))) *
          (1 - Real.exp (-((nR - 1) * γ * (τ - t)))) := by rfl

/-- Probability that two particles are injected within time `τ` in the explicit scheme when
`⌊nR⌋ = 1` and fractional part is `ε` (`0 < ε < 1`). -/
noncomputable def explicitTwoStepProb (γ ε τ : ℝ) : ℝ :=
  (1 - Real.exp (-(γ * τ))) * (1 - Real.exp (-(ε * γ * τ)))

theorem explicitTwoStepProb_def :
    explicitTwoStepProb = fun γ ε τ ↦
      (1 - Real.exp (-(γ * τ))) * (1 - Real.exp (-(ε * γ * τ))) := by rfl

@[simp]
theorem explicitTwoStepProb_apply (γ ε τ : ℝ) :
    explicitTwoStepProb γ ε τ =
      (1 - Real.exp (-(γ * τ))) * (1 - Real.exp (-(ε * γ * τ))) := by rfl

/-- Connection between `gillespieTwoStepProb` and the product of independent exponential
waiting-time measures `(expMeasure (nR * γ)).prod (expMeasure ((nR - 1) * γ))`. -/
theorem gillespieTwoStepProb_eq_prod_measure {γ nR τ : ℝ} (hγ : 0 < γ) (hnR : 1 < nR)
    (hτ : 0 ≤ τ) :
    ((ProbabilityTheory.expMeasure (nR * γ)).prod
        (ProbabilityTheory.expMeasure ((nR - 1) * γ))).real
      {p : ℝ × ℝ | p.1 + p.2 ≤ τ} = gillespieTwoStepProb γ nR τ := by
  have hr1 : 0 < nR * γ := mul_pos (by linarith) hγ
  have hr2 : 0 < (nR - 1) * γ := mul_pos (sub_pos.mpr hnR) hγ
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hr1
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hr2
  have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ τ} :=
    isClosed_le (continuous_fst.add continuous_snd) continuous_const |>.measurableSet
  rw [measureReal_def, Measure.prod_apply hmeas_set]
  have hslice : ∀ t : ℝ,
      ProbabilityTheory.expMeasure ((nR - 1) * γ) (Prod.mk t ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ≤ τ}) =
        ENNReal.ofReal (if t ≤ τ then 1 - Real.exp (-((nR - 1) * γ * (τ - t))) else 0) := by
    intro t
    have hpre : Prod.mk t ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ≤ τ} = Set.Iic (τ - t) := by
      ext s; simp [le_sub_iff_add_le']
    rw [hpre, ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
      withDensity_apply _ measurableSet_Iic]
    have htmp := ProbabilityTheory.lintegral_exponentialPDF_eq_antiDeriv hr2 (τ - t)
    change (∫⁻ y in Set.Iic (τ - t), ProbabilityTheory.exponentialPDF ((nR - 1) * γ) y) = _
    simpa [sub_nonneg] using htmp
  simp_rw [hslice]
  have hm1 : Measurable (ProbabilityTheory.gammaPDF 1 (nR * γ)) :=
    (ProbabilityTheory.measurable_gammaPDFReal 1 (nR * γ)).ennreal_ofReal
  have hm2 : Measurable fun t : ℝ ↦
      ENNReal.ofReal (if t ≤ τ then 1 - Real.exp (-((nR - 1) * γ * (τ - t))) else 0) :=
    (Measurable.ite measurableSet_Iic (by fun_prop) measurable_const).ennreal_ofReal
  rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hm1 hm2]
  simp only [Pi.mul_apply]
  let g : ℝ → ℝ := fun t ↦
    (nR * γ * Real.exp (-(nR * γ * t))) * (1 - Real.exp (-((nR - 1) * γ * (τ - t))))
  have hne0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := ae_iff.mpr (by simp)
  have hlint_eq : (∫⁻ t : ℝ, ProbabilityTheory.gammaPDF 1 (nR * γ) t *
        ENNReal.ofReal (if t ≤ τ then 1 - Real.exp (-((nR - 1) * γ * (τ - t))) else 0)) =
      ∫⁻ t : ℝ, ENNReal.ofReal (Set.indicator (Set.Ioc 0 τ) g t) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hne0] with t htne
    by_cases ht0 : t < 0
    · have htnot : t ∉ Set.Ioc 0 τ := fun h ↦ not_lt.mpr h.1.le ht0
      rw [ProbabilityTheory.gammaPDF_of_neg ht0, zero_mul, Set.indicator_of_notMem htnot,
        ENNReal.ofReal_zero]
    · have htpos : 0 < t := lt_of_le_of_ne (not_lt.mp ht0) htne.symm
      have hpdf : ProbabilityTheory.gammaPDF 1 (nR * γ) t =
          ENNReal.ofReal (nR * γ * Real.exp (-(nR * γ * t))) := by
        rw [ProbabilityTheory.gammaPDF_of_nonneg htpos.le, Real.Gamma_one, div_one,
          Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
      by_cases htτ : t ≤ τ
      · have htmem : t ∈ Set.Ioc 0 τ := ⟨htpos, htτ⟩
        rw [hpdf, ite_eq_left_iff.mpr (fun h ↦ absurd htτ h), Set.indicator_of_mem htmem,
          ← ENNReal.ofReal_mul (by positivity)]
      · have htnot : t ∉ Set.Ioc 0 τ := fun h ↦ htτ h.2
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htτ), ENNReal.ofReal_zero, mul_zero,
          Set.indicator_of_notMem htnot, ENNReal.ofReal_zero]
  have hg_nonneg : ∀ t : ℝ, 0 ≤ Set.indicator (Set.Ioc 0 τ) g t := by
    intro t
    by_cases ht : t ∈ Set.Ioc 0 τ
    · rw [Set.indicator_of_mem ht]
      have h2 : 0 ≤ 1 - Real.exp (-((nR - 1) * γ * (τ - t))) := by
        rw [sub_nonneg, Real.exp_le_one_iff, neg_nonpos]
        exact mul_nonneg hr2.le (sub_nonneg.mpr ht.2)
      exact mul_nonneg (by positivity) h2
    · rw [Set.indicator_of_notMem ht]
  have hg_int : Integrable (Set.indicator (Set.Ioc 0 τ) g) volume :=
    ((by fun_prop : Continuous g).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  rw [hlint_eq, ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg hg_nonneg),
    integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hτ]
  rfl

/-- Exact closed form for `gillespieTwoStepProb γ (3 / 2) τ` for all `γ τ : ℝ`. -/
theorem gillespieTwoStepProb_three_halves (γ τ : ℝ) :
    gillespieTwoStepProb γ (3 / 2) τ =
      1 - (3 / 2) * Real.exp (-(1 / 2 * γ * τ)) + (1 / 2) * Real.exp (-(3 / 2 * γ * τ)) := by
  rw [gillespieTwoStepProb]
  let F : ℝ → ℝ := fun t ↦
    -Real.exp (-(3 / 2 * γ * t)) + (3 / 2) * Real.exp (-(1 / 2 * γ * τ)) * Real.exp (-(γ * t))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) τ, HasDerivAt F
      ((3 / 2 * γ * Real.exp (-(3 / 2 * γ * t))) *
        (1 - Real.exp (-((3 / 2 - 1) * γ * (τ - t))))) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ -Real.exp (-(3 / 2 * γ * s)))
        (3 / 2 * γ * Real.exp (-(3 / 2 * γ * t))) t := by
      convert (((hasDerivAt_id' t).const_mul (-(3 / 2 * γ))).exp.neg) using 1
      · funext s; simp only [Pi.neg_apply, neg_mul, mul_assoc]
      · simp only [neg_mul]; ring
    have h2 : HasDerivAt
        (fun s : ℝ ↦ (3 / 2) * Real.exp (-(1 / 2 * γ * τ)) * Real.exp (-(γ * s)))
        (-((3 / 2) * γ * Real.exp (-(1 / 2 * γ * τ)) * Real.exp (-(γ * t)))) t := by
      convert (((hasDerivAt_id' t).const_mul (-γ)).exp.const_mul
        ((3 / 2) * Real.exp (-(1 / 2 * γ * τ)))) using 1
      · funext s; simp only [neg_mul]
      · simp only [neg_mul]; ring
    convert h1.add h2 using 1
    have hrexp : (3 / 2 * γ * Real.exp (-(3 / 2 * γ * t))) *
        Real.exp (-((3 / 2 - 1) * γ * (τ - t))) =
        (3 / 2) * γ * Real.exp (-(1 / 2 * γ * τ)) * Real.exp (-(γ * t)) := by
      rw [mul_assoc, ← Real.exp_add,
        show -(3 / 2 * γ * t) + -((3 / 2 - 1) * γ * (τ - t)) =
          -(1 / 2 * γ * τ) + -(γ * t) by ring, Real.exp_add]
      ring
    rw [mul_sub, mul_one, hrexp]; ring
  have hint : IntervalIntegrable
      (fun t ↦ (3 / 2 * γ * Real.exp (-(3 / 2 * γ * t))) *
        (1 - Real.exp (-((3 / 2 - 1) * γ * (τ - t))))) volume 0 τ :=
    Continuous.intervalIntegrable (by fun_prop) 0 τ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  have hexp_sum : Real.exp (-(1 / 2 * γ * τ)) * Real.exp (-(γ * τ)) =
      Real.exp (-(3 / 2 * γ * τ)) := by rw [← Real.exp_add]; congr 1; ring
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
  linarith [hexp_sum]

/-- For `m = 1` and `k = 2` (`0 ≤ γ`, `0 ≤ τ`), `explicitInjectionProb` agrees with
`explicitTwoStepProb`. -/
theorem explicitInjectionProb_one_two {γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 ≤ τ) (ε : ℝ) :
    explicitInjectionProb γ 1 ε 2 τ = explicitTwoStepProb γ ε τ := by
  rw [explicitInjectionProb_succ, explicitBinomialProb_eq γ 1 2 τ hγ hτ,
    explicitBinomialProb_eq γ 1 1 τ hγ hτ]
  norm_num [firstOrderReactProb_apply, explicitTwoStepProb_apply]

/-- At `nR = 3 / 2` (`m = 1`, `ε = 1 / 2`), the explicit injection algorithm and the Gillespie
pure-death algorithm give strictly different probabilities of two jumps within time `τ > 0` for
every `γ > 0` and `τ > 0`. -/
theorem fractional_injection_counterexample {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) :
    explicitTwoStepProb γ (1 / 2) τ - gillespieTwoStepProb γ (3 / 2) τ =
        (1 / 2) * Real.exp (-(1 / 2 * γ * τ)) * (1 - Real.exp (-(1 / 2 * γ * τ))) ^ 2 ∧
      0 < explicitTwoStepProb γ (1 / 2) τ - gillespieTwoStepProb γ (3 / 2) τ ∧
      gillespieTwoStepProb γ (3 / 2) τ ≠ explicitTwoStepProb γ (1 / 2) τ := by
  rw [explicitTwoStepProb_apply, gillespieTwoStepProb_three_halves]
  let u : ℝ := Real.exp (-(1 / 2 * γ * τ))
  have hu2 : Real.exp (-(γ * τ)) = u ^ 2 := by
    dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hu3 : Real.exp (-(3 / 2 * γ * τ)) = u ^ 3 := by
    dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hdiff : (1 - Real.exp (-(γ * τ))) * (1 - Real.exp (-(1 / 2 * γ * τ))) -
      (1 - (3 / 2) * Real.exp (-(1 / 2 * γ * τ)) + (1 / 2) * Real.exp (-(3 / 2 * γ * τ))) =
      (1 / 2) * u * (1 - u) ^ 2 := by
    change (1 - Real.exp (-(γ * τ))) * (1 - u) -
      (1 - (3 / 2) * u + (1 / 2) * Real.exp (-(3 / 2 * γ * τ))) = (1 / 2) * u * (1 - u) ^ 2
    rw [hu2, hu3]; ring
  have hu_lt : u < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hpos : 0 < (1 / 2) * u * (1 - u) ^ 2 :=
    have : 0 < 1 - u := sub_pos.mpr hu_lt
    have : 0 < u := Real.exp_pos _
    by positivity
  refine ⟨hdiff, hdiff ▸ hpos, ?_⟩
  linarith

/-! ### 4. Clamped tau-leaping rate, explicit loop count, and normalization -/

/-- Clamped tau-leaping rate `γin * (nR - N)` when `(N : ℝ) ≤ nR`, and `0` otherwise. -/
noncomputable def tauLeapStepRate (γin nR : ℝ) (N : ℕ) : ℝ :=
  if (N : ℝ) ≤ nR then γin * (nR - N) else 0

theorem tauLeapStepRate_def : tauLeapStepRate =
    fun (γin nR : ℝ) (N : ℕ) ↦ if (N : ℝ) ≤ nR then γin * (nR - N) else 0 := by rfl

@[simp] theorem tauLeapStepRate_apply (γin nR : ℝ) (N : ℕ) :
    tauLeapStepRate γin nR N = if (N : ℝ) ≤ nR then γin * (nR - N) else 0 := by rfl

/-- The clamped tau-leaping reservoir injection rate is nonnegative for `γin ≥ 0`. -/
theorem tauLeapStepRate_nonneg {γin : ℝ} (hγ : 0 ≤ γin) (nR : ℝ) (N : ℕ) :
    0 ≤ tauLeapStepRate γin nR N := by
  rw [tauLeapStepRate_apply]; split_ifs with h
  exacts [mul_nonneg hγ (sub_nonneg.mpr h), le_rfl]

/-- Once the injected count `N` strictly exceeds `nR`, `tauLeapStepRate` vanishes. -/
theorem tauLeapStepRate_eq_zero_of_gt (γin : ℝ) {nR : ℝ} {N : ℕ} (h : nR < N) :
    tauLeapStepRate γin nR N = 0 := by simp [tauLeapStepRate_apply, not_le.mpr h]

/-- Particles injected by the explicit sampling loop (`m` draws `≤ p1`, 1 draw `≤ pEps`). -/
noncomputable def explicitInjectionSampleCount (m : ℕ) (p1 pEps : ℝ)
    (r : Fin (m + 1) → ℝ) : ℕ :=
  ∑ j : Fin (m + 1), if (j : ℕ) < m then (if r j ≤ p1 then 1 else 0)
    else (if r j ≤ pEps then 1 else 0)

theorem explicitInjectionSampleCount_def : explicitInjectionSampleCount = fun m p1 pEps r ↦
    ∑ j : Fin (m + 1), if (j : ℕ) < m then (if r j ≤ p1 then 1 else 0)
      else (if r j ≤ pEps then 1 else 0) := by rfl

@[simp] theorem explicitInjectionSampleCount_apply (m : ℕ) (p1 pEps : ℝ) (r : Fin (m + 1) → ℝ) :
    explicitInjectionSampleCount m p1 pEps r = ∑ j : Fin (m + 1), if (j : ℕ) < m then
      (if r j ≤ p1 then 1 else 0) else (if r j ≤ pEps then 1 else 0) := by rfl

/-- The explicit loop count equals the first `m` draws below `p1` plus the `Fin.last m` bit. -/
theorem explicitInjectionSampleCount_eq (m : ℕ) (p1 pEps : ℝ) (r : Fin (m + 1) → ℝ) :
    explicitInjectionSampleCount m p1 pEps r =
      (Finset.univ.filter fun j : Fin m ↦ r j.castSucc ≤ p1).card +
        (if r (Fin.last m) ≤ pEps then 1 else 0) := by
  rw [explicitInjectionSampleCount_apply, Fin.sum_univ_castSucc, Finset.card_filter]
  congr 1; exacts [Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt], by simp]

/-- For `nR = m + ε`, the zero-jump probability equals `Real.exp (-(nR * γ * τ))`. -/
theorem explicitInjectionProb_zero_eq_exp {γ τ nR : ℝ} {m : ℕ} {ε : ℝ}
    (hγ : 0 ≤ γ) (hτ : 0 ≤ τ) (hnR : nR = (m : ℝ) + ε) :
    explicitInjectionProb γ m ε 0 τ = Real.exp (-(nR * γ * τ)) := by
  rw [explicitInjectionProb_zero, explicitBinomialProb_eq γ m 0 τ hγ hτ,
    Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, one_mul, Nat.sub_zero,
    ← Real.exp_nat_mul, firstOrderReactProb_apply, sub_sub_cancel, ← Real.exp_add, hnR]
  congr 1; ring

/-- The explicit injection probabilities sum to `1` over `0 ≤ k ≤ m + 1` for `γ, τ ≥ 0`. -/
theorem explicitInjectionProb_sum_one {γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 ≤ τ) (m : ℕ) (ε : ℝ) :
    ∑ k ∈ Finset.range (m + 2), explicitInjectionProb γ m ε k τ = 1 := by
  let p : ℝ := firstOrderReactProb (ε * γ) τ
  have hsum_bin : ∑ k ∈ Finset.range (m + 1), explicitBinomialProb γ m k τ = 1 := by
    simp_rw [explicitBinomialProb_eq γ m _ τ hγ hτ]
    have hpow := add_pow (1 - Real.exp (-(γ * τ))) (Real.exp (-(γ * τ))) m
    rw [sub_add_cancel, one_pow] at hpow
    exact (Finset.sum_congr rfl fun k _ ↦ by ring).trans hpow.symm
  have hshift := Finset.sum_range_succ' (fun k ↦ explicitBinomialProb γ m k τ) (m + 1)
  rw [Finset.sum_range_succ, explicitBinomialProb_eq γ m (m + 1) τ hγ hτ,
    Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero, zero_mul, zero_mul, add_zero,
    hsum_bin] at hshift
  rw [Finset.sum_range_succ']
  simp only [explicitInjectionProb_succ, explicitInjectionProb_zero, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  linear_combination -(1 - p) * hshift + p * hsum_bin

/-! ### 5. Spatial position sampling density normalization -/

/-- Normalized one-particle spatial position sampling density for rate `lam` over `μ`. -/
noncomputable def samplingDensity1D {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (lam : X → ℝ) (x : X) : ℝ := lam x / ∫ z, lam z ∂μ

theorem samplingDensity1D_def {X : Type*} [MeasurableSpace X] : samplingDensity1D =
    fun (μ : Measure X) (lam : X → ℝ) (x : X) ↦ lam x / ∫ z, lam z ∂μ := by rfl

@[simp] theorem samplingDensity1D_apply {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (lam : X → ℝ) (x : X) : samplingDensity1D μ lam x = lam x / ∫ z, lam z ∂μ := by rfl

/-- Pointwise nonnegativity of `samplingDensity1D` when `lam` is nonnegative. -/
theorem samplingDensity1D_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {lam : X → ℝ} (hlam : ∀ z, 0 ≤ lam z) (x : X) : 0 ≤ samplingDensity1D μ lam x :=
  div_nonneg (hlam x) (integral_nonneg hlam)

/-- The `μ`-integral of `samplingDensity1D` is nonnegative when `lam` is nonnegative. -/
theorem integral_samplingDensity1D_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {lam : X → ℝ} (hlam : ∀ z, 0 ≤ lam z) : 0 ≤ ∫ x, samplingDensity1D μ lam x ∂μ :=
  integral_nonneg (samplingDensity1D_nonneg hlam)

/-- When `lam` is `μ`-integrable with nonzero integral, `samplingDensity1D` integrates to `1`. -/
theorem integral_samplingDensity1D_eq_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {lam : X → ℝ} (hint : Integrable lam μ) (hne : (∫ z, lam z ∂μ) ≠ 0) :
    ∫ x, samplingDensity1D μ lam x ∂μ = 1 := by
  simp_rw [samplingDensity1D_apply, div_eq_inv_mul, ← smul_eq_mul]
  rw [hint.integral_smul (∫ z, lam z ∂μ)⁻¹, smul_eq_mul, inv_mul_cancel₀ hne]

/-- Normalized two-particle joint spatial sampling density on `μ.prod μ`. -/
noncomputable def samplingDensity2D {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (lam : X → X → ℝ) (x y : X) : ℝ := lam x y / ∫ p : X × X, lam p.1 p.2 ∂(μ.prod μ)

theorem samplingDensity2D_def {X : Type*} [MeasurableSpace X] : samplingDensity2D =
    fun (μ : Measure X) (lam : X → X → ℝ) (x y : X) ↦
      lam x y / ∫ p : X × X, lam p.1 p.2 ∂(μ.prod μ) := by rfl

@[simp] theorem samplingDensity2D_apply {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (lam : X → X → ℝ) (x y : X) :
    samplingDensity2D μ lam x y = lam x y / ∫ p : X × X, lam p.1 p.2 ∂(μ.prod μ) := by rfl

/-- Pointwise nonnegativity of `samplingDensity2D` when `lam` is nonnegative. -/
theorem samplingDensity2D_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X} {lam : X → X → ℝ}
    (hlam : ∀ x y, 0 ≤ lam x y) (x y : X) : 0 ≤ samplingDensity2D μ lam x y :=
  div_nonneg (hlam x y) (integral_nonneg fun p ↦ hlam p.1 p.2)

/-- The product-measure integral of `samplingDensity2D` is nonnegative when `lam ≥ 0`. -/
theorem integral_samplingDensity2D_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {lam : X → X → ℝ} (hlam : ∀ x y, 0 ≤ lam x y) :
    0 ≤ ∫ p : X × X, samplingDensity2D μ lam p.1 p.2 ∂(μ.prod μ) :=
  integral_nonneg fun p ↦ samplingDensity2D_nonneg hlam p.1 p.2

/-- Normalized integral `1` for integrable `lam` with nonzero total rate on `μ.prod μ`. -/
theorem integral_samplingDensity2D_eq_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {lam : X → X → ℝ} (hint : Integrable (fun p : X × X ↦ lam p.1 p.2) (μ.prod μ))
    (hne : (∫ p : X × X, lam p.1 p.2 ∂(μ.prod μ)) ≠ 0) :
    ∫ p : X × X, samplingDensity2D μ lam p.1 p.2 ∂(μ.prod μ) = 1 := by
  simp_rw [samplingDensity2D_apply, div_eq_inv_mul, ← smul_eq_mul]
  rw [hint.integral_smul _, smul_eq_mul, inv_mul_cancel₀ hne]

/-! ### 6. Time-dependent first-order reaction probability -/

/-- Time-dependent first-order reaction probability over `[t, t + τ]` with rate `lam`. -/
noncomputable def timeDepReactProb (lam : ℝ → ℝ) (t τ : ℝ) : ℝ :=
  1 - Real.exp (-∫ s in t..(t + τ), lam s)

theorem timeDepReactProb_def : timeDepReactProb =
    fun lam t τ ↦ 1 - Real.exp (-∫ s in t..(t + τ), lam s) := by rfl

@[simp] theorem timeDepReactProb_apply (lam : ℝ → ℝ) (t τ : ℝ) :
    timeDepReactProb lam t τ = 1 - Real.exp (-∫ s in t..(t + τ), lam s) := by rfl

/-- For `τ ≥ 0`, `timeDepReactProb lam t τ ∈ [0, 1]` for nonnegative integrable `lam`. -/
theorem timeDepReactProb_bounds {lam : ℝ → ℝ} {t τ : ℝ} (hτ : 0 ≤ τ)
    (hint : IntervalIntegrable lam volume t (t + τ))
    (hlam : ∀ s ∈ Set.Icc t (t + τ), 0 ≤ lam s) :
    0 ≤ timeDepReactProb lam t τ ∧ timeDepReactProb lam t τ ≤ 1 := by
  have hnn : 0 ≤ ∫ s in t..(t + τ), lam s := by
    simpa using intervalIntegral.integral_mono_on (le_add_of_nonneg_right hτ)
      intervalIntegrable_const hint hlam
  rw [timeDepReactProb_apply]
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnn)),
    sub_le_self 1 (Real.exp_pos _).le⟩

/-- Derivative of `τ ↦ timeDepReactProb lam t τ` at `0` equals `lam t`. -/
theorem timeDepReactProb_hasDerivAt_zero {lam : ℝ → ℝ} {t : ℝ}
    (hmeas : StronglyMeasurableAtFilter lam (nhds t) volume) (hcont : ContinuousAt lam t) :
    HasDerivAt (timeDepReactProb lam t) (lam t) 0 := by
  have hI : HasDerivAt (fun u ↦ ∫ s in t..u, lam s) (lam t) (t + 0) := by
    rw [add_zero]
    exact intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl hmeas hcont
  have hshift : HasDerivAt (fun τ : ℝ ↦ t + τ) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_add t
  convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hI.comp 0 hshift).neg.exp using 1
  exacts [by funext τ; simp [timeDepReactProb_apply], by simp]

/-- At `τ = 0`, `firstOrderReactProb r` has derivative `r`, matching `timeDepReactProb`. -/
theorem firstOrderReactProb_hasDerivAt_zero (r : ℝ) : HasDerivAt (firstOrderReactProb r) r 0 := by
  have hmul : HasDerivAt (fun τ : ℝ ↦ -(r * τ)) (-r) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_mul r).neg using 1; ring
  convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hmul.exp using 1
  exacts [by funext τ; simp [firstOrderReactProb_apply], by simp]

end Papers.arxiv_2404_07119
