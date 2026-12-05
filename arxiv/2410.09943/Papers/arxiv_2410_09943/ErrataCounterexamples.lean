module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Okhrati, "Dynamic Estimation of
   Learning Rates Using a Non-Linear Autoregressive Model", arXiv:2410.09943 (v1),
   https://arxiv.org/abs/2410.09943. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2410_09943.Basic
public import Papers.arxiv_2410_09943.OptimizerConsistency
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Counterexamples and Repairs for Source Statement Discrepancies

Formal counterexamples on non-degenerate uniform-noise probability spaces demonstrating the four
mathematical discrepancies documented in `README.md#formalization-notes`:

1. `errata_basicUpdate_conflicts_with_momentumUpdate`: taking Assumption 1(a)
   (`\eqref{eq:Nlar_main}`) literally together with the momentum update rule
   (`\eqref{eq:mu_update_rule}`) forces zero momentum `ρ_t(d) v_t(d) = 0`, ruling out nontrivial
   momentum in Theorem 5 and Proposition 7.
2. `errata_vanishing_f_breaks_th_main`, `errata_zero_b_breaks_nlarcm`, &
   `errata_zero_b_nlarcm_nonconvergent`: omitting `f(x) ≠ 0` for `x ≠ 0` in Theorems 4–5 and `b
   ≠ 0` in Definition 6
   permits `σ_t(d) = 0` and non-convergent learning-rate estimates.
3. `errata_rawLowerClip_vanishes_at_boundary`: the literal formula `\eqref{eq:clbprime}`
   (`rawLowerClip`) drops to `0` at `|x| = B'`, realized explicitly on `Fin 2` by `(1, √3)` with
   `b = 2 B'`, whereas `lowerClip` satisfies `B' ≤ |lowerClip B' (globalClip b g d)|`.
4. `errata_measurable_and_indep_implies_zero_variance` &
   `errata_all_time_indep_contradicts_nlarsm`: an `ℱ_{t+1}`-measurable random variable cannot be
   independent of `ℱ_{t+1}` (as stated by `"independent from all \mathfrak{F}_s, s ≥ 0"` in
   Definitions 6 and 8) unless it has variance `0`, rendering unit-variance noise impossible along
   any non-degenerate `nlarNaturalFiltration` trajectory.

## Main declarations

* `Papers.arxiv_2410_09943.errata_basicUpdate_conflicts_with_momentumUpdate`
* `Papers.arxiv_2410_09943.errata_vanishing_f_breaks_th_main`
* `Papers.arxiv_2410_09943.errata_zero_b_breaks_nlarcm`
* `Papers.arxiv_2410_09943.errata_zero_b_nlarcm_nonconvergent`
* `Papers.arxiv_2410_09943.errata_rawLowerClip_vanishes_at_boundary`
* `Papers.arxiv_2410_09943.errata_measurable_and_indep_implies_zero_variance`
* `Papers.arxiv_2410_09943.errata_all_time_indep_contradicts_nlarsm`

## Source correspondence

Corresponds to `README.md#formalization-notes` items 1–4 against `arXiv:2410.09943v1`.

## Formalization Notes

All items here formalize verified counterexamples and repairs for `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_09943

/-! ### Shared Infinite-Product Uniform Noise Space -/

section UniformNoiseSpace

private noncomputable def stdUnifMeasure : Measure ℝ :=
  uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)

private lemma neg_sqrt3_lt_sqrt3 : -Real.sqrt 3 < Real.sqrt 3 := by
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private lemma isProb_stdUnif : IsProbabilityMeasure stdUnifMeasure :=
  isProbabilityMeasure_uniformMeasure neg_sqrt3_lt_sqrt3

private lemma integral_id_stdUnif : ∫ x, x ∂stdUnifMeasure = 0 := by
  rw [stdUnifMeasure, integral_id_uniformMeasure neg_sqrt3_lt_sqrt3]
  ring

private lemma variance_id_stdUnif : variance id stdUnifMeasure = 1 := by
  rw [stdUnifMeasure, variance_id_uniformMeasure neg_sqrt3_lt_sqrt3]
  have hsq : (Real.sqrt 3 - -Real.sqrt 3) ^ 2 = 12 := by
    calc (Real.sqrt 3 - -Real.sqrt 3) ^ 2
        = 4 * (Real.sqrt 3) ^ 2 := by ring
      _ = 4 * 3 := by rw [Real.sq_sqrt (by norm_num)]
      _ = 12 := by norm_num
  rw [hsq]
  norm_num

private lemma memLp_id_stdUnif : MemLp id 2 stdUnifMeasure := by
  have hIoc : IntegrableOn (fun x : ℝ ↦ ‖id x‖ ^ (2 : ℕ))
      (Set.Ioc (-Real.sqrt 3) (Real.sqrt 3)) :=
    ((continuousOn_id.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hint_sq : Integrable (fun x : ℝ ↦ ‖id x‖ ^ (2 : ℕ)) stdUnifMeasure :=
    integrable_uniformMeasure hIoc
  rw [memLp_two_iff_integrable_sq_norm (measurable_id.aestronglyMeasurable)]
  simpa using hint_sq

private lemma integral_sq_stdUnif : ∫ x, x ^ 2 ∂stdUnifMeasure = 1 := by
  let _ : IsProbabilityMeasure stdUnifMeasure := isProb_stdUnif
  have hvar := variance_eq_sub memLp_id_stdUnif
  rw [variance_id_stdUnif] at hvar
  have h0 : (∫ x, id x ∂stdUnifMeasure) = 0 := integral_id_stdUnif
  simp only [Pi.pow_apply, id_eq] at hvar h0
  rw [h0, zero_pow two_ne_zero, sub_zero] at hvar
  linarith

private noncomputable def seqUnifMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ stdUnifMeasure)

private lemma isProb_seqUnif : IsProbabilityMeasure seqUnifMeasure := by
  let _ : IsProbabilityMeasure stdUnifMeasure := isProb_stdUnif
  exact (inferInstance : IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ stdUnifMeasure)))

private noncomputable def coordEps (t : ℕ) (ω : ℕ → ℝ) (_ : Fin 1) : ℝ :=
  ω t

private noncomputable def coordFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
  Filtration.natural (fun (t : ℕ) (ω : ℕ → ℝ) ↦ ω t)
    fun t ↦ (measurable_pi_apply t).stronglyMeasurable

private lemma coordEps_isNlarNoise :
    IsNlarNoise seqUnifMeasure coordFiltration coordEps 0 := by
  let _ : IsProbabilityMeasure stdUnifMeasure := isProb_stdUnif
  let _ : IsProbabilityMeasure seqUnifMeasure := isProb_seqUnif
  have hind : iIndepFun (fun (t : ℕ) (ω : ℕ → ℝ) ↦ ω t) seqUnifMeasure :=
    iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hmap : ∀ t : ℕ, Measure.map (fun ω : ℕ → ℝ ↦ ω t) seqUnifMeasure = stdUnifMeasure :=
    fun t ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ stdUnifMeasure) t
  rw [isNlarNoise_iff]
  refine ⟨fun t ↦ measurable_pi_apply (t + 1), fun t ↦ ?_, fun t ↦ ?_, ⟨1, fun t ↦ ?_⟩,
    fun t ↦ ?_⟩
  · have hmp : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω (t + 1)) seqUnifMeasure stdUnifMeasure :=
      ⟨measurable_pi_apply (t + 1), hmap (t + 1)⟩
    exact memLp_id_stdUnif.comp_measurePreserving hmp
  · simp only [coordEps]
    have hm : ∫ ω : ℕ → ℝ, ω (t + 1) ∂seqUnifMeasure =
        ∫ y : ℝ, y ∂Measure.map (fun ω : ℕ → ℝ ↦ ω (t + 1)) seqUnifMeasure :=
      (integral_map (f := fun y : ℝ ↦ y)
        (measurable_pi_apply (X := fun _ : ℕ ↦ ℝ) (t + 1)).aemeasurable
        measurable_id.aestronglyMeasurable).symm
    rw [hm, hmap (t + 1)]
    exact integral_id_stdUnif
  · simp only [coordEps]
    have hm : ∫ ω : ℕ → ℝ, (ω (t + 1)) ^ 2 ∂seqUnifMeasure =
        ∫ y : ℝ, y ^ 2 ∂Measure.map (fun ω : ℕ → ℝ ↦ ω (t + 1)) seqUnifMeasure :=
      (integral_map (f := fun y : ℝ ↦ y ^ 2)
        (measurable_pi_apply (X := fun _ : ℕ ↦ ℝ) (t + 1)).aemeasurable
        ((continuous_pow 2).measurable.aestronglyMeasurable)).symm
    rw [hm, hmap (t + 1)]
    exact integral_sq_stdUnif
  · exact hind.indep_comap_natural_of_lt (fun k ↦ (measurable_pi_apply k).stronglyMeasurable)
      (Nat.lt_succ_self t)

end UniformNoiseSpace

/-! ### Errata Counterexample 1: Assumption 1(a) Conflicts with Momentum Update -/

section ConflictBasicMomentum

private noncomputable def momVel : ℕ → ℝ
  | 0 => 1
  | t + 1 =>
      nlarMomentumWeight 1 1 (nlarMomentumAux 1 1 t) (momVel t) * momVel t - 1

private noncomputable def momTheta : ℕ → (ℕ → ℝ) → Fin 1 → ℝ
  | 0, _, _ => 0
  | t + 1, ω, _ =>
      momTheta t ω 0 + nlarMomentumWeight 1 1 (nlarMomentumAux 1 1 t) (momVel t) * momVel t -
        1 + ω (t + 1)

private lemma momTheta_stronglyAdapted :
    StronglyAdapted coordFiltration (fun t ω ↦ momTheta t ω 0) := by
  intro t
  induction t with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
    have hε : Measurable[coordFiltration (k + 1)] (fun ω : ℕ → ℝ ↦ ω (k + 1)) := by
      rw [coordFiltration, Filtration.natural]
      exact Measurable.le
        (le_biSup (fun j ↦ MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω j) inferInstance)
          (by simp : k + 1 ∈ {j | j ≤ k + 1}))
        (comap_measurable (fun ω : ℕ → ℝ ↦ ω (k + 1)))
    have ih' : Measurable[coordFiltration (k + 1)] (fun ω ↦ momTheta k ω 0) :=
      ih.measurable.mono (coordFiltration.mono (Nat.le_succ k)) le_rfl
    have hmom : Measurable[coordFiltration (k + 1)] (fun ω ↦ momTheta (k + 1) ω 0) := by
      simp only [momTheta]
      exact ((ih'.add measurable_const).sub measurable_const).add hε
    exact hmom.stronglyMeasurable (mα := coordFiltration (k + 1))

private lemma partialDeriv_proj0 (x : Fin 1 → ℝ) :
    partialDeriv (fun y : Fin 1 → ℝ ↦ y 0) 0 x = 1 := by
  rw [partialDeriv_def]
  simp_rw [Function.update_self]
  rw [deriv_id'']

/-- On the infinite-product uniform probability space, there exists an adapted momentum trajectory
satisfying `IsNlarNoise`, `IsEventuallyNonzeroGrad`, `HasNoiseScaleSummable`,
`HasEstimatorRegularity`, `HasNlarMomentumUpdate`, `HasNlarVelocityRecurrence`,
`HasMomentumDecay`, and nonzero initial momentum `ρ 0 ω 0 * v 0 ω 0 ≠ 0` that violates the
momentum-free update rule `HasNlarBasicUpdate`. -/
theorem errata_basicUpdate_conflicts_with_momentumUpdate :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ mΩ) (L : (Fin 1 → ℝ) → ℝ)
      (θ ρ v F c b σ k' k ε : ℕ → Ω → Fin 1 → ℝ) (γ : Fin 1 → ℝ),
      IsNlarNoise μ ℱ ε 0 ∧
      IsEventuallyNonzeroGrad μ L θ 0 ∧
      HasNoiseScaleSummable μ ℱ c b F 0 ∧
      HasEstimatorRegularity μ ℱ k' k σ F 0 ∧
      HasNlarMomentumUpdate μ θ ρ v F σ ε γ 0 ∧
      HasNlarVelocityRecurrence μ v ρ F γ 0 ∧
      HasMomentumDecay μ σ ρ v b 0 ∧
      (∀ t ω, σ t ω 0 = noiseMag (c t ω 0) (partialDeriv L 0 (θ t ω)) (F t ω 0)) ∧
      (∀ t ω, F t ω 0 = partialDeriv L 0 (θ t ω)) ∧
      (∀ ω, ρ 0 ω 0 * v 0 ω 0 ≠ 0) ∧
      ¬ HasNlarBasicUpdate μ θ F σ ε γ 0 := by
  let L : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0
  let F : ℕ → (ℕ → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 1
  let c : ℕ → (ℕ → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 1
  let b : ℕ → (ℕ → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 1
  let σ : ℕ → (ℕ → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 1
  let k' : ℕ → (ℕ → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 0
  let k : ℕ → (ℕ → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 1
  let v : ℕ → (ℕ → ℝ) → Fin 1 → ℝ := fun t _ _ ↦ momVel t
  let ρ : ℕ → (ℕ → ℝ) → Fin 1 → ℝ :=
    fun t _ _ ↦ nlarMomentumWeight 1 1 (nlarMomentumAux 1 1 t) (momVel t)
  let γ : Fin 1 → ℝ := fun _ ↦ 1
  refine ⟨ℕ → ℝ, inferInstance, seqUnifMeasure, isProb_seqUnif, coordFiltration, L, momTheta,
    ρ, v, F, c, b, σ, k', k, coordEps, γ, coordEps_isNlarNoise, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [isEventuallyNonzeroGrad_iff]
    exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by
      rw [partialDeriv_proj0]; norm_num
  · rw [hasNoiseScaleSummable_iff]
    refine ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const,
      fun _ ↦ Eventually.of_forall fun _ ↦ zero_lt_one,
      fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num [F, b],
      Eventually.of_forall fun _ ↦ ?_⟩
    simpa [c, b] using ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr fun s ↦ by push_cast; ring
  · rw [hasEstimatorRegularity_iff]
    refine ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const,
      fun t ↦ Eventually.of_forall fun _ ↦ by
        have hpos : 0 < (1 : ℝ) + ∑ _s ∈ Finset.range (t + 1), (1⁻¹ * 1 : ℝ) ^ 2 := by positivity
        simpa [k, σ, F] using hpos.ne',
      Eventually.of_forall fun _ ↦ by simp [k'],
      Eventually.of_forall fun _ ↦ ?_⟩
    simp only [k, one_div]
    exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  · rw [hasNlarMomentumUpdate_iff]
    intro t
    exact Eventually.of_forall fun ω ↦ by
      simp only [stepDiff_apply, momTheta, Fin.isValue, ρ, v, γ, F, σ, coordEps]
      ring
  · rw [hasNlarVelocityRecurrence_iff]
    intro t
    exact Eventually.of_forall fun _ ↦ by
      simp only [v, momVel, ρ, γ, F]
      ring
  · rw [hasMomentumDecay_iff]
    refine Eventually.of_forall fun _ ↦ ?_
    have hsum : Summable (fun s : ℕ ↦ (1 : ℝ) / (((s : ℝ) + 1) * ((s : ℝ) + 2))) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun s ↦ ?_)
        ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two))
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun s ↦ ?_) hsum
    have hbd : |ρ (s + 1) (fun _ ↦ 0) 0| * |v (s + 1) (fun _ ↦ 0) 0| ≤
        nlarMomentumAux 1 1 (s + 1) :=
      abs_nlarMomentumWeight_mul_le zero_le_one le_rfl (nlarMomentumAux_nonneg 1 1 (s + 1))
    simp only [σ, b, inv_one, one_pow, one_mul, abs_one, mul_one]
    have haux : nlarMomentumAux 1 1 (s + 1) = 1 / ((s : ℝ) + 2) := by
      rw [nlarMomentumAux_def]; push_cast; ring
    calc |ρ (s + 1) (fun _ ↦ 0) 0| * |v (s + 1) (fun _ ↦ 0) 0| / ((s : ℝ) + 1)
        ≤ (1 / ((s : ℝ) + 2)) / ((s : ℝ) + 1) := by
          gcongr
          simpa [ρ, v, haux] using hbd
      _ = 1 / (((s : ℝ) + 1) * ((s : ℝ) + 2)) := by field_simp
  · intro t ω
    simp [σ, L, partialDeriv_proj0, c, F]
  · intro t ω
    simp [F, L, partialDeriv_proj0]
  · intro ω
    have hm : nlarMomentumAux 1 1 0 = 1 := by simp [nlarMomentumAux_def]
    simp only [ρ, v, momVel, nlarMomentumWeight_def, hm]
    norm_num
  · intro hbasic
    have h0 := (hasNlarBasicUpdate_iff _ _ _ _ _ _ _).mp hbasic 0
    have hmom : stepDiff momTheta 0 0 =
        fun ω ↦ ρ 0 ω 0 * v 0 ω 0 - 1 + coordEps 1 ω 0 := by
      ext ω
      simp only [stepDiff_apply, momTheta, Fin.isValue, ρ, v, momVel, coordEps]
      ring
    have hae : ∀ᵐ ω ∂seqUnifMeasure, ρ 0 ω 0 * v 0 ω 0 = 0 := by
      filter_upwards [h0] with ω hω
      rw [congrFun hmom ω] at hω
      simp only [γ, F, σ] at hω
      linarith
    let _ : IsProbabilityMeasure seqUnifMeasure := isProb_seqUnif
    obtain ⟨ω, hω⟩ := hae.exists
    have hm : nlarMomentumAux 1 1 0 = 1 := by simp [nlarMomentumAux_def]
    simp only [ρ, v, momVel, nlarMomentumWeight_def, hm] at hω
    norm_num at hω

end ConflictBasicMomentum

/-! ### Errata Counterexample 2: Missing `f(x) ≠ 0` and `b ≠ 0` Conditions -/

section VanishingF

private noncomputable def zeroFTheta : ℕ → (ℕ → ℝ) → Fin 1 → ℝ
  | 0, _, _ => 0
  | t + 1, ω, _ => zeroFTheta t ω 0

/-- Without non-vanishing mapped gradients (`F t ω d ≠ 0` when `partialDeriv L d (θ t ω) ≠ 0`),
the identically zero mapping `F ≡ 0` on the infinite-product uniform probability space satisfies
`IsNlarNoise`, `IsEventuallyNonzeroGrad`, `HasNlarBasicUpdate`, `HasNoiseScaleSummable`, and
`HasEstimatorRegularity`, while `σ t ω 0 = 0` and `nlarBasicEstimator` stays identically `0`
rather than converging to `γ 0 = 1`. -/
theorem errata_vanishing_f_breaks_th_main :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ mΩ) (L : (Fin 1 → ℝ) → ℝ)
      (θ F c b σ k' k ε : ℕ → Ω → Fin 1 → ℝ) (γ : Fin 1 → ℝ),
      IsNlarNoise μ ℱ ε 0 ∧
      IsEventuallyNonzeroGrad μ L θ 0 ∧
      HasNlarBasicUpdate μ θ F σ ε γ 0 ∧
      HasNoiseScaleSummable μ ℱ c b F 0 ∧
      HasEstimatorRegularity μ ℱ k' k σ F 0 ∧
      (∀ t ω, σ t ω 0 = noiseMag (c t ω 0) (partialDeriv L 0 (θ t ω)) (F t ω 0)) ∧
      (∀ t ω, F t ω 0 = (0 : ℝ)) ∧
      (∀ t ω, σ t ω 0 = 0) ∧
      (∀ t ω, nlarBasicEstimator k' k σ F θ t 0 ω = 0) ∧
      γ 0 = 1 := by
  let L : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0
  let F : ℕ → (ℕ → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 0
  let c : ℕ → (ℕ → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 1
  let b : ℕ → (ℕ → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 1
  let σ : ℕ → (ℕ → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 0
  let k' : ℕ → (ℕ → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 0
  let k : ℕ → (ℕ → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 1
  let γ : Fin 1 → ℝ := fun _ ↦ 1
  refine ⟨ℕ → ℝ, inferInstance, seqUnifMeasure, isProb_seqUnif, coordFiltration, L, zeroFTheta,
    F, c, b, σ, k', k, coordEps, γ, coordEps_isNlarNoise, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · rw [isEventuallyNonzeroGrad_iff]
    exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by
      rw [partialDeriv_proj0]; norm_num
  · rw [hasNlarBasicUpdate_iff]
    intro t
    exact Eventually.of_forall fun _ ↦ by simp [stepDiff_apply, zeroFTheta, F, σ]
  · rw [hasNoiseScaleSummable_iff]
    refine ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const,
      fun _ ↦ Eventually.of_forall fun _ ↦ zero_lt_one,
      fun _ ↦ Eventually.of_forall fun _ ↦ by simp [F, b],
      Eventually.of_forall fun _ ↦ ?_⟩
    simpa [c, b] using ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr fun s ↦ by push_cast; ring
  · rw [hasEstimatorRegularity_iff]
    refine ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const,
      fun t ↦ Eventually.of_forall fun _ ↦ by simp [k, F],
      Eventually.of_forall fun _ ↦ by simp [k'],
      Eventually.of_forall fun _ ↦ ?_⟩
    simp only [k, one_div]
    exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  · intro t ω
    simp [σ, L, partialDeriv_proj0, c, F]
  · intro _ _; rfl
  · intro _ _; rfl
  · intro t ω
    simp [nlarBasicEstimator_def, k', k, F]

/-- Setting global clipping scale `b = 0` annihilates `globalClip 0 g 0` and causes
`noiseMag c (g 0) (globalClip 0 g 0)` to vanish whenever `g 0 ≠ 0` and `0 < c`. -/
theorem errata_zero_b_breaks_nlarcm (g : Fin 2 → ℝ) (hg : g 0 ≠ 0) (c : ℝ) (hc : 0 < c) :
    globalClip 0 g 0 = 0 ∧ noiseMag c (g 0) (globalClip 0 g 0) = 0 := by
  have h0 : globalClip 0 g 0 = 0 := by simp [globalClip_def]
  refine ⟨h0, ?_⟩
  rw [h0, noiseMag_of_ne_zero hg, abs_zero, min_eq_right hc.le]

/-- On the infinite-product uniform probability space, setting `b = 0` with `k = 1`, `c = 1`,
`ρ = 1/2`, `lam₀ = 1/2`, and `γ 0 = 1` satisfies every hypothesis of `nlarcm_converges` except
`b ≠ 0`, while `nlarMomentumEstimator` remains identically `1/2` and does not converge to
`γ 0 = 1`. -/
theorem errata_zero_b_nlarcm_nonconvergent :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ mΩ) (L : (Fin 1 → ℝ) → ℝ)
      (θ ρ_proc v σ ε : ℕ → Ω → Fin 1 → ℝ) (γ : Fin 1 → ℝ),
      let F := fun t ω d' ↦ globalClip 0 (fun j ↦ partialDeriv L j (θ t ω)) d'
      Measurable L ∧
      (∀ d' x, DifferentiableAt ℝ
        (fun u : ℝ ↦ let _ := Classical.decEq (Fin 1); L (Function.update x d' u)) (x d')) ∧
      (∀ d', StronglyAdapted ℱ (fun t ω ↦ θ t ω d')) ∧
      StronglyMeasurable[ℱ 0] (fun ω ↦ v 0 ω 0) ∧
      HasNlarMomentumUpdate μ θ ρ_proc v F σ ε γ 0 ∧
      HasNlarVelocityRecurrence μ v ρ_proc F γ 0 ∧
      IsEventuallyNonzeroGrad μ L θ 0 ∧
      (∀ t, Measurable (fun ω ↦ ε (t + 1) ω 0)) ∧
      (∀ t, HasLaw (fun ω ↦ ε (t + 1) ω 0)
        (uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)) μ) ∧
      (∀ t, Indep (MeasurableSpace.comap (fun ω ↦ ε (t + 1) ω 0) inferInstance) (ℱ t) μ) ∧
      (∀ t, ∀ᵐ ω ∂μ, σ t ω 0 = noiseMag 1 (partialDeriv L 0 (θ t ω)) (F t ω 0)) ∧
      (∀ t, ∀ᵐ ω ∂μ, ρ_proc t ω 0 =
        nlarMomentumWeight (1 / 2)
          (nlarMomentumRateSeq 1 (1 / 2) σ F θ t ω 0)
          (nlarMomentumAux 1 (σ t ω 0) t) (v t ω 0)) ∧
      γ 0 = 1 ∧
      ¬ (∀ᵐ ω ∂μ, Tendsto (fun t : ℕ ↦
        nlarMomentumEstimator 1 (fun _ _ ↦ (1 / 2 : ℝ)) σ F θ t 0 ω) atTop (𝓝 (γ 0))) := by
  let _ : IsProbabilityMeasure stdUnifMeasure := isProb_stdUnif
  let _ : IsProbabilityMeasure seqUnifMeasure := isProb_seqUnif
  let L : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0
  let v : ℕ → (ℕ → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 0
  let ρ_proc : ℕ → (ℕ → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 0
  let σ : ℕ → (ℕ → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 0
  let γ : Fin 1 → ℝ := fun _ ↦ 1
  have hind : iIndepFun (fun (t : ℕ) (ω : ℕ → ℝ) ↦ ω t) seqUnifMeasure :=
    iIndepFun_infinitePi (fun _ ↦ measurable_id)
  refine ⟨ℕ → ℝ, inferInstance, seqUnifMeasure, isProb_seqUnif, coordFiltration, L, zeroFTheta,
    ρ_proc, v, σ, coordEps, γ, measurable_pi_apply 0, ?_, ?_, stronglyMeasurable_const,
    ?_, ?_, ?_, fun t ↦ measurable_pi_apply (t + 1), ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro d' x
    have hd0 : d' = 0 := Subsingleton.elim d' 0
    subst hd0
    have heq : (fun u : ℝ ↦
        let _ := Classical.decEq (Fin 1); L (Function.update x 0 u)) = id := by
      ext u; dsimp only [L]; rw [@Function.update_self _ _ (Classical.decEq (Fin 1)) 0 u x]; rfl
    rw [heq]
    exact differentiableAt_id
  · intro d' t
    have hd0 : d' = 0 := Subsingleton.elim d' 0
    subst hd0
    have h0 : ∀ n ω, zeroFTheta n ω 0 = 0 := fun n ω ↦ by
      induction n with
      | zero => rfl
      | succ k ih => exact ih
    simp_rw [h0]
    exact stronglyMeasurable_const
  · rw [hasNlarMomentumUpdate_iff]
    exact fun _ ↦ Eventually.of_forall fun _ ↦ by
      simp [stepDiff_apply, zeroFTheta, ρ_proc, v, σ, globalClip_def]
  · rw [hasNlarVelocityRecurrence_iff]
    exact fun _ ↦ Eventually.of_forall fun _ ↦ by simp [v, ρ_proc, globalClip_def]
  · rw [isEventuallyNonzeroGrad_iff]
    exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by
      rw [partialDeriv_proj0]; norm_num
  · intro t
    exact ⟨(measurable_pi_apply (t + 1)).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ stdUnifMeasure) (t + 1)⟩
  · intro t
    exact hind.indep_comap_natural_of_lt (fun k ↦ (measurable_pi_apply k).stronglyMeasurable)
      (Nat.lt_succ_self t)
  · intro t
    exact Eventually.of_forall fun ω ↦ by
      simp [σ, L, partialDeriv_proj0, globalClip_def]
  · intro t
    exact Eventually.of_forall fun ω ↦ by
      simp [ρ_proc, σ, v, nlarMomentumAux_def, nlarMomentumWeight_def]
  · intro hae
    obtain ⟨ω, hω⟩ := hae.exists
    have hconst : (fun t : ℕ ↦ nlarMomentumEstimator 1 (fun _ _ ↦ (1 / 2 : ℝ)) σ
        (fun t ω d' ↦ globalClip 0 (fun j ↦ partialDeriv L j (zeroFTheta t ω)) d')
        zeroFTheta t 0 ω) = fun _ ↦ (1 / 2 : ℝ) := by
      ext t
      simp [nlarMomentumEstimator_def, globalClip_def]
    rw [hconst] at hω
    have heq : (1 / 2 : ℝ) = γ 0 := tendsto_nhds_unique tendsto_const_nhds hω
    norm_num [γ] at heq

end VanishingF

/-! ### Errata Counterexample 3: Literal `cl^{(B')}` Drops to Zero at `|x| = B'` -/

section BoundaryLowerClip

/-- For every `0 < B'`, setting `b = 2 * B'` and `g = ![1, √3]` on `Fin 2` yields
`globalClip b g 0 = B'`, so `rawLowerClip B' (globalClip b g 0) = 0`, whereas
`lowerClip B' (globalClip b g 0) = B'` and `B' ≤ |lowerClip B' (globalClip b g d)| ≤ |b|` for
every coordinate `d : Fin 2`. -/
theorem errata_rawLowerClip_vanishes_at_boundary {B' : ℝ} (hB' : 0 < B') :
    let g : Fin 2 → ℝ := ![1, Real.sqrt 3]
    let b : ℝ := 2 * B'
    globalClip b g 0 = B' ∧
      rawLowerClip B' (globalClip b g 0) = 0 ∧
      lowerClip B' (globalClip b g 0) = B' ∧
      ∀ d : Fin 2, B' ≤ |lowerClip B' (globalClip b g d)| ∧
        |lowerClip B' (globalClip b g d)| ≤ |b| := by
  intro g b
  have hnorm : Real.sqrt (∑ d' : Fin 2, (g d') ^ 2) = 2 := by
    have hsum : ∑ d' : Fin 2, (g d') ^ 2 = 4 := by
      rw [Fin.sum_univ_two]
      simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [one_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hsum, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hgc0 : globalClip b g 0 = B' := by
    rw [globalClip_def, hnorm]
    simp only [g, b, Matrix.cons_val_zero]
    ring
  refine ⟨hgc0, ?_, ?_, fun d ↦ ?_⟩
  · rw [hgc0, rawLowerClip_def, abs_of_pos hB']
    simp
  · rw [hgc0, lowerClip_def, abs_of_pos hB']
    simp
  · refine ⟨le_abs_lowerClip hB'.le _, ?_⟩
    refine (abs_lowerClip_le hB'.le _).trans (max_le (abs_globalClip_le b g d) ?_)
    rw [abs_of_pos (show 0 < b by linarith)]
    linarith

end BoundaryLowerClip

/-! ### Errata Counterexample 4: Measurable and Independent Implies Variance Zero -/

section AllTimeIndependence

/-- Any integrable `ℱ (t + 1)`-strongly-measurable random variable `X` that is independent of
`ℱ (t + 1)` on a probability space is almost surely equal to its expectation and has variance `0`.
-/
theorem errata_measurable_and_indep_implies_zero_variance
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {t : ℕ} {X : Ω → ℝ}
    (hX_meas : StronglyMeasurable[ℱ (t + 1)] X)
    (hX_int : Integrable X μ)
    (hX_indep : Indep (MeasurableSpace.comap X inferInstance) (ℱ (t + 1)) μ) :
    (X =ᵐ[μ] fun _ ↦ ∫ ω, X ω ∂μ) ∧ variance X μ = 0 := by
  have h1 : μ[X | ℱ (t + 1)] = X :=
    condExp_of_stronglyMeasurable (ℱ.le (t + 1)) hX_meas hX_int
  have h2 : μ[X | ℱ (t + 1)] =ᵐ[μ] fun _ ↦ μ[X] :=
    condExp_indep_eq (hX_meas.measurable.mono (ℱ.le (t + 1)) le_rfl).comap_le (ℱ.le (t + 1))
      (comap_measurable X).stronglyMeasurable hX_indep
  have hae : X =ᵐ[μ] fun _ ↦ ∫ ω, X ω ∂μ := by
    simpa [h1] using h2
  refine ⟨hae, ?_⟩
  have hconst : (fun _ : Ω ↦ ∫ ω, X ω ∂μ) = fun ω ↦ (0 : Ω → ℝ) ω + ∫ ω, X ω ∂μ := by
    ext; simp
  rw [variance_congr hae, hconst,
    variance_add_const (by fun_prop : AEStronglyMeasurable (0 : Ω → ℝ) μ) _,
    variance_zero]

/-- Along any trajectory `θ` equipped with `nlarNaturalFiltration θ hθ` and satisfying
`HasNlarSimpleMomentumUpdate` with nonzero noise scale `c' ≠ 0` and `uniformMeasure (-√3) √3`
noise `ε 1 · d`, independence of `ε 1 · d` from `nlarNaturalFiltration θ hθ s` for every `s : ℕ`
is impossible. -/
theorem errata_all_time_indep_contradicts_nlarsm
    {Ω 𝒟 : Type*} [Countable 𝒟] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {θ ρ_proc v F σ' ε : ℕ → Ω → 𝒟 → ℝ} {γ : 𝒟 → ℝ} {c' : ℝ} {d : 𝒟}
    (hθ : ∀ t d', StronglyMeasurable (fun ω ↦ θ t ω d'))
    (hc' : c' ≠ 0)
    (hrv0 : StronglyMeasurable[nlarNaturalFiltration θ hθ 0]
      (fun ω ↦ ρ_proc 0 ω d * v 0 ω d))
    (hF0 : StronglyMeasurable[nlarNaturalFiltration θ hθ 0] (fun ω ↦ F 0 ω d))
    (hσ'0 : ∀ᵐ ω ∂μ, σ' 0 ω d = c')
    (hupd : HasNlarSimpleMomentumUpdate μ θ ρ_proc v F σ' ε γ d)
    (hε_meas : Measurable (fun ω ↦ ε 1 ω d))
    (hε_law : HasLaw (fun ω ↦ ε 1 ω d) (uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)) μ)
    (hε_all_indep : ∀ s : ℕ, Indep (MeasurableSpace.comap (fun ω ↦ ε 1 ω d) inferInstance)
      (nlarNaturalFiltration θ hθ s) μ) :
    False := by
  let ℱ := nlarNaturalFiltration θ hθ
  have hθ_adp := stronglyAdapted_coord_nlarNaturalFiltration θ hθ d
  let Y : Ω → ℝ := fun ω ↦ c'⁻¹ * (stepDiff θ 0 d ω - ρ_proc 0 ω d * v 0 ω d + γ d * F 0 ω d)
  have hY_meas : StronglyMeasurable[ℱ 1] Y := by
    have hstep : StronglyMeasurable[ℱ 1] (stepDiff θ 0 d) := by
      rw [show stepDiff θ 0 d = fun ω ↦ θ 1 ω d - θ 0 ω d from funext fun _ ↦ stepDiff_apply ..]
      exact (hθ_adp 1).sub ((hθ_adp 0).mono (ℱ.mono (Nat.le_succ 0)))
    have hrv : StronglyMeasurable[ℱ 1] (fun ω ↦ ρ_proc 0 ω d * v 0 ω d) :=
      hrv0.mono (ℱ.mono (Nat.le_succ 0))
    have hF : StronglyMeasurable[ℱ 1] (fun ω ↦ γ d * F 0 ω d) :=
      (hF0.mono (ℱ.mono (Nat.le_succ 0))).const_mul (γ d)
    exact ((hstep.sub hrv).add hF).const_mul c'⁻¹
  have hXY : (fun ω ↦ ε 1 ω d) =ᵐ[μ] Y := by
    filter_upwards [(hasNlarSimpleMomentumUpdate_iff ..).mp hupd 0, hσ'0] with ω hω hσ
    dsimp only [Y]
    rw [hω, hσ]
    field_simp [hc']
    ring
  have hL2 : MemLp (fun ω ↦ ε 1 ω d) 2 μ := hε_law.memLp memLp_id_stdUnif
  have hX_int : Integrable (fun ω ↦ ε 1 ω d) μ := hL2.integrable one_le_two
  have h1 : μ[Y | ℱ 1] = Y :=
    condExp_of_stronglyMeasurable (ℱ.le 1) hY_meas (hX_int.congr hXY)
  have h2 : μ[fun ω ↦ ε 1 ω d | ℱ 1] =ᵐ[μ] μ[Y | ℱ 1] := condExp_congr_ae hXY
  have h3 : μ[fun ω ↦ ε 1 ω d | ℱ 1] =ᵐ[μ] fun _ ↦ μ[fun ω ↦ ε 1 ω d] :=
    condExp_indep_eq hε_meas.comap_le (ℱ.le 1)
      (comap_measurable (fun ω ↦ ε 1 ω d)).stronglyMeasurable (hε_all_indep 1)
  have hconst_ae : (fun ω ↦ ε 1 ω d) =ᵐ[μ] fun _ ↦ ∫ ω, ε 1 ω d ∂μ := by
    filter_upwards [hXY, h2, h3] with ω hω_xy hω_2 hω_3
    rw [hω_xy, ← congrFun h1 ω, ← hω_2, hω_3]
  have hvar0 : variance (fun ω ↦ ε 1 ω d) μ = 0 := by
    have hc : (fun _ : Ω ↦ ∫ ω, ε 1 ω d ∂μ) = fun ω ↦ (0 : Ω → ℝ) ω + ∫ ω, ε 1 ω d ∂μ := by
      ext; simp
    rw [variance_congr hconst_ae, hc,
      variance_add_const (by fun_prop : AEStronglyMeasurable (0 : Ω → ℝ) μ) _, variance_zero]
  have hvar1 : variance (fun ω ↦ ε 1 ω d) μ = 1 := by
    rw [hε_law.variance_eq]
    exact variance_id_stdUnif
  linarith

end AllTimeIndependence

end Papers.arxiv_2410_09943
