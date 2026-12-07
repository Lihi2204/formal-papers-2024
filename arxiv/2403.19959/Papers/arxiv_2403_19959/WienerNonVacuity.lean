module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kolade Adjibi, Allan Martinez, Miguel
   Mascorro, Carlos Montes, Tamer Oraby, Rita Sandoval, Erwin Suazo, "Exact Solutions of
   Stochastic Burgers-KdV Equation with variable coefficients", arXiv:2403.19959 (v1),
   https://arxiv.org/abs/2403.19959. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.HermiteMartingale
public import PaperLib.Probability.FunctionalLimit.Donsker
public import Papers.arxiv_2403_19959.AdditiveNoise
public import Papers.arxiv_2403_19959.ExactExamples
public import Papers.arxiv_2403_19959.MultiplicativeNoise

import PaperLib.Probability.FunctionalLimit.BrownianGluing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_19959.AdvectionNoise
import Papers.arxiv_2403_19959.Example2
import Papers.arxiv_2403_19959.ItoUniqueness
import TauCeti.Probability.Independence.Sup

/-!
# Conditional-Variance Non-Negativity Guards and Joint Non-Vacuity Witnesses

Conditional-variance non-negativity guards for Gaussian conditional distributions of linear
additive-noise and second-order Langevin SDEs, together with joint non-vacuity witnesses on concrete
`[Nontrivial]` probability spaces (`stdWienerInfinitePi` and `(gaussianReal 0 1).prod
stdWienerInfinitePi`) for Adjibi et al., *Exact Solutions of Stochastic Burgers-KdV Equation with
Variable Coefficients* (`arXiv:2403.19959v1`).

## Main declarations

* `Papers.arxiv_2403_19959.deterministicIto_condVar_nonneg`,
  `Papers.arxiv_2403_19959.linearAdditiveSDE_condVar_nonneg`,
  `Papers.arxiv_2403_19959.langevinPosition_condVar_nonneg`,
  `Papers.arxiv_2403_19959.langevinVelocity_condVar_nonneg`
* `Papers.arxiv_2403_19959.nonvacuity_lemma1_gaussian_wiener`,
  `Papers.arxiv_2403_19959.nonvacuity_lemma2_langevin_wiener`,
  `Papers.arxiv_2403_19959.nonvacuity_lemma3_advection_wiener`,
  `Papers.arxiv_2403_19959.nonvacuity_lemma3_additive_wiener`,
  `Papers.arxiv_2403_19959.nonvacuity_prop1_multiplicative_wiener`,
  `Papers.arxiv_2403_19959.nonvacuous_lemma1_linearAdditiveSDE_witness`,
  `Papers.arxiv_2403_19959.nonvacuous_lemma2_langevin_witness`,
  `Papers.arxiv_2403_19959.nonvacuous_lemma3_prop1_examples_witness`

## Source correspondence

* `main.tex` (`arXiv:2403.19959v1`): Section 2 (Lemma 1, lines 203–228; Lemma 2, lines 261–307)
  and Section 3 (Lemma 3, Eqs. (1.1), (1.2), and (1.3); Proposition 1, Eqs. (3.13)–(3.14);
  lines 312–797).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_19959

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology ProbabilityTheory

/-! ### 1. Conditional-Variance Non-Negativity Guards -/

section CondVarGuards

private lemma intervalIntegrable_toNNReal_of_measurable_bdd {f : ℝ≥0 → ℝ}
    (hf : Measurable f) (hf_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |f t| ≤ M)
    (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ f s.toNNReal) volume a b := by
  obtain ⟨M, hM⟩ := hf_bdd (max a.toNNReal b.toNNReal)
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) := ⟨by simp⟩
  refine (integrable_const (max |f 0| (max M 0))).mono'
    ((hf.comp measurable_real_toNNReal).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  rw [Real.norm_eq_abs]
  by_cases hs0 : 0 < s
  · have hs_le : s ≤ ((max a.toNNReal b.toNNReal : ℝ≥0) : ℝ) := by
      have hmax : s ≤ max a b := by
        rcases mem_uIoc.mp hs with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2.trans (le_max_right a b)
        · exact h2.trans (le_max_left a b)
      exact hmax.trans (max_le
        ((Real.le_coe_toNNReal a).trans (NNReal.coe_le_coe.mpr (le_max_left _ _)))
        ((Real.le_coe_toNNReal b).trans (NNReal.coe_le_coe.mpr (le_max_right _ _))))
    have hs_mem : s.toNNReal ∈ Ioc 0 (max a.toNNReal b.toNNReal) :=
      ⟨Real.toNNReal_pos.mpr hs0, Real.toNNReal_le_iff_le_coe.mpr hs_le⟩
    exact ((hM s.toNNReal hs_mem).trans (le_max_left M 0)).trans (le_max_right _ _)
  · rw [Real.toNNReal_of_nonpos (not_lt.mp hs0)]
    exact le_max_left _ _

private lemma continuous_langevinKernelWeight {B : ℝ≥0 → ℝ} (hB : Measurable B)
    (hB_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |B t| ≤ M) (t : ℝ≥0) :
    Continuous (langevinKernelWeight B t) := by
  have hi := intervalIntegrable_toNNReal_of_measurable_bdd hB hB_bdd
  have heq : langevinKernelWeight B t =
      fun s : ℝ≥0 ↦ (∫ r in (0 : ℝ)..(t : ℝ), B r.toNNReal) -
        (∫ r in (0 : ℝ)..(s : ℝ), B r.toNNReal) := by
    ext s; rw [langevinKernelWeight_apply,
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (s : ℝ)) (hi (s : ℝ) (t : ℝ))]
    ring
  rw [heq]
  exact continuous_const.sub
    ((intervalIntegral.continuous_primitive hi 0).comp NNReal.continuous_coe)

/-- Non-negativity of the conditional variance `∫ g² - (∫ g)² / t` for a deterministic-integrand
Brownian Itô integral conditioned on `W_t` (`t₀ ≤ t`, `0 < t`). -/
theorem deterministicIto_condVar_nonneg {g : ℝ≥0 → ℝ} (hg : Measurable g)
    (hg_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |g t| ≤ M) {t₀ t : ℝ≥0}
    (ht : t₀ ≤ t) (ht_pos : 0 < t) :
    0 ≤ (∫ s in (t₀ : ℝ)..(t : ℝ), (g s.toNNReal) ^ 2) -
      (∫ s in (t₀ : ℝ)..(t : ℝ), g s.toNNReal) ^ 2 / (t : ℝ) := by
  have hW := isFilteredPreBrownianReal_gluedWienerProcess
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun s ↦ gluedWienerProcess s ω) :=
    .of_forall continuous_gluedWienerProcess
  let c : ℝ := (∫ s in (t₀ : ℝ)..(t : ℝ), g s.toNNReal) / (t : ℝ)
  have hnonneg :
      0 ≤ Var[deterministicItoIntegral hW g t₀ t - c • gluedWienerProcess t; stdWienerInfinitePi] :=
    variance_nonneg _ _
  rw [variance_sub (memLp_deterministicItoIntegral hW hc hg hg_bdd t₀ t)
      ((hW.hasLaw_eval t).hasGaussianLaw.memLp_two.const_smul c),
    variance_smul, covariance_smul_right, variance_deterministicItoIntegral hW hc hg hg_bdd ht,
    covariance_deterministicItoIntegral_brownian hW hc hg hg_bdd ht,
    variance_brownian_eval hW t] at hnonneg
  have ht_ne : (t : ℝ) ≠ 0 := (NNReal.coe_pos.mpr ht_pos).ne'
  linarith [show (∫ s in (t₀ : ℝ)..(t : ℝ), (g s.toNNReal) ^ 2) -
      2 * (c * ∫ s in (t₀ : ℝ)..(t : ℝ), g s.toNNReal) + c ^ 2 * (t : ℝ) =
    (∫ s in (t₀ : ℝ)..(t : ℝ), (g s.toNNReal) ^ 2) -
      (∫ s in (t₀ : ℝ)..(t : ℝ), g s.toNNReal) ^ 2 / (t : ℝ) by
    dsimp only [c]; field_simp [ht_ne]; ring]

/-- Non-negativity of the `.toNNReal` conditional-variance argument for the linear additive-noise
SDE conditioned on `W_t` (`t₀ ≤ t`, `0 < t`). -/
theorem linearAdditiveSDE_condVar_nonneg {E : ℝ≥0 → ℝ} (hE : Measurable E)
    (hE_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |E t| ≤ M) (σ₀sq : ℝ≥0)
    {t₀ t : ℝ≥0} (ht : t₀ ≤ t) (ht_pos : 0 < t) :
    0 ≤ (σ₀sq : ℝ) + (∫ s in (t₀ : ℝ)..(t : ℝ), (E s.toNNReal) ^ 2) -
      (∫ s in (t₀ : ℝ)..(t : ℝ), E s.toNNReal) ^ 2 / (t : ℝ) := by
  linarith [deterministicIto_condVar_nonneg hE hE_bdd ht ht_pos, σ₀sq.coe_nonneg]

/-- Non-negativity of the `.toNNReal` conditional-variance argument for the second-order Langevin
position process conditioned on `W_t` (`t₀ ≤ t`, `0 < t`). -/
theorem langevinPosition_condVar_nonneg {B K : ℝ≥0 → ℝ} (hB : Measurable B)
    (hB_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |B t| ≤ M) (hK : Measurable K)
    (hK_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |K t| ≤ M)
    {t₀ t : ℝ≥0} (ht : t₀ ≤ t) (ht_pos : 0 < t) :
    0 ≤ (∫ s in (t₀ : ℝ)..(t : ℝ), (langevinKernelWeight B t s.toNNReal * K s.toNNReal) ^ 2) -
      (∫ s in (t₀ : ℝ)..(t : ℝ), langevinKernelWeight B t s.toNNReal * K s.toNNReal) ^ 2 /
        (t : ℝ) := by
  have hw_cont := continuous_langevinKernelWeight hB hB_bdd t
  refine deterministicIto_condVar_nonneg (hw_cont.measurable.mul hK) (fun T ↦ ?_) ht ht_pos
  obtain ⟨M₁, hM₁⟩ := locallyBounded_of_continuous hw_cont T
  obtain ⟨M₂, hM₂⟩ := hK_bdd T
  refine ⟨max M₁ 0 * max M₂ 0, fun s hs ↦ ?_⟩
  rw [Pi.mul_apply, abs_mul]
  exact mul_le_mul ((hM₁ s hs).trans (le_max_left _ _)) ((hM₂ s hs).trans (le_max_left _ _))
    (abs_nonneg _) (le_max_right _ _)

/-- Non-negativity of the `.toNNReal` conditional-variance argument for the second-order Langevin
velocity process conditioned on `W_t` (`t₀ ≤ t`, `0 < t`). -/
theorem langevinVelocity_condVar_nonneg (B : ℝ≥0 → ℝ) {K : ℝ≥0 → ℝ} (hK : Measurable K)
    (hK_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ∈ Ioc 0 T, |K t| ≤ M)
    {t₀ t : ℝ≥0} (ht : t₀ ≤ t) (ht_pos : 0 < t) :
    0 ≤ (B t) ^ 2 * ((∫ s in (t₀ : ℝ)..(t : ℝ), (K s.toNNReal) ^ 2) -
      (∫ s in (t₀ : ℝ)..(t : ℝ), K s.toNNReal) ^ 2 / (t : ℝ)) :=
  mul_nonneg (sq_nonneg _) (deterministicIto_condVar_nonneg hK hK_bdd ht ht_pos)

end CondVarGuards

/-! ### 2. Shared Private Helpers for Joint Non-Vacuity Witnesses -/

section WitnessHelpers

private lemma isPreBrownianReal_prod_snd :
    IsPreBrownianReal (fun (t : ℝ≥0) (p : ℝ × (ℕ → C(unitInterval, ℝ))) ↦ gluedWienerProcess t p.2)
      ((gaussianReal 0 1).prod stdWienerInfinitePi) :=
  ⟨fun I ↦ (isPreBrownianReal_gluedWienerProcess.hasLaw I).comp
    (measurePreserving_snd (μ := gaussianReal 0 1) (ν := stdWienerInfinitePi)).hasLaw⟩

private lemma stdWiener_witness_base :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧ IsProbabilityMeasure stdWienerInfinitePi ∧
      (∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω)) :=
  ⟨inferInstance, inferInstance, .of_forall continuous_gluedWienerProcess⟩

private lemma integral_toNNReal_zero_one_eq {F f : ℝ → ℝ}
    (hderiv : ∀ s : ℝ, HasDerivAt F (f s) s) (hf : Continuous f) :
    (∫ s in (0 : ℝ)..(1 : ℝ), f (s.toNNReal : ℝ)) = F 1 - F 0 := by
  rw [intervalIntegral.integral_congr (g := f) fun s hs ↦ by
    rw [uIcc_of_le zero_le_one] at hs; rw [Real.coe_toNNReal s hs.1]]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    (hf.intervalIntegrable 0 1)

private lemma condVar_zero_one_pos {g : ℝ → ℝ} (hg : Continuous g) (hne : g 0 ≠ g 1) :
    0 < (∫ s in (0 : ℝ)..(1 : ℝ), g s ^ 2) - (∫ s in (0 : ℝ)..(1 : ℝ), g s) ^ 2 / (1 : ℝ) := by
  let c : ℝ := ∫ s in (0 : ℝ)..(1 : ℝ), g s
  have hi1 : IntervalIntegrable (fun s ↦ g s ^ 2) volume 0 1 := (hg.pow 2).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun s ↦ 2 * c * g s) volume 0 1 :=
    (hg.const_mul (2 * c)).intervalIntegrable 0 1
  have hid : ∫ s in (0 : ℝ)..(1 : ℝ), (g s - c) ^ 2 =
      (∫ s in (0 : ℝ)..(1 : ℝ), g s ^ 2) - c ^ 2 := by
    rw [show (fun s ↦ (g s - c) ^ 2) = fun s ↦ g s ^ 2 - 2 * c * g s + c ^ 2 by ext s; ring,
      intervalIntegral.integral_add (hi1.sub hi2) (continuous_const.intervalIntegrable 0 1),
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
    change (∫ s in (0 : ℝ)..(1 : ℝ), g s ^ 2) - 2 * c * c + c ^ 2 = _; ring
  rw [div_one, ← hid]
  refine intervalIntegral.integral_pos zero_lt_one ((hg.sub continuous_const).pow 2).continuousOn
    (fun s _ ↦ sq_nonneg _) ?_
  by_cases h0 : g 0 = c
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, sq_pos_iff.mpr fun h ↦ hne (h0.trans (sub_eq_zero.mp h).symm)⟩
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, sq_pos_iff.mpr (sub_ne_zero.mpr h0)⟩

private lemma langevin_quad_eval (B K : ℝ≥0 → ℝ) (hB : B = fun s : ℝ≥0 ↦ 1 + (s : ℝ) ^ 2)
    (hK : K = fun s : ℝ≥0 ↦ 1 + (s : ℝ)) :
    (∀ s : ℝ, langevinKernelWeight B 1 s.toNNReal =
        4 / 3 - (s.toNNReal : ℝ) - (s.toNNReal : ℝ) ^ 3 / 3) ∧
      (∫ s in (0 : ℝ)..(1 : ℝ), langevinKernelWeight B 1 s.toNNReal * K s.toNNReal) = 61 / 60 ∧
      (∫ s in (0 : ℝ)..(1 : ℝ), K s.toNNReal) = 3 / 2 ∧
      (∫ s in (0 : ℝ)..(1 : ℝ), (K s.toNNReal) ^ 2) = 7 / 3 := by
  subst hB hK
  have hker : ∀ s : ℝ, langevinKernelWeight (fun s : ℝ≥0 ↦ 1 + (s : ℝ) ^ 2) 1 s.toNNReal =
      4 / 3 - (s.toNNReal : ℝ) - (s.toNNReal : ℝ) ^ 3 / 3 := by
    intro s; rw [langevinKernelWeight_apply]
    have hcongr : ∫ r in (s.toNNReal : ℝ)..((1 : ℝ≥0) : ℝ), (1 + (r.toNNReal : ℝ) ^ 2) =
        ∫ r in (s.toNNReal : ℝ)..(1 : ℝ), (1 + r ^ 2) := by
      rw [NNReal.coe_one]; refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rcases le_total (s.toNNReal : ℝ) 1 with h | h
      · rw [uIcc_of_le h] at hr; rw [Real.coe_toNNReal r ((NNReal.coe_nonneg _).trans hr.1)]
      · rw [uIcc_of_ge h] at hr; rw [Real.coe_toNNReal r (zero_le_one.trans hr.1)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ ↦ r + r ^ 3 / 3) (f' := fun r : ℝ ↦ 1 + r ^ 2)
      (a := (s.toNNReal : ℝ)) (b := 1)
      (fun r _ ↦ ((hasDerivAt_id r).add ((hasDerivAt_pow 3 r).div_const 3)).congr_deriv (by ring))
      ((continuous_const.add (continuous_pow 2)).intervalIntegrable _ _)
    rw [hcongr, hftc]; ring
  have hpos_cov : (∫ s in (0 : ℝ)..(1 : ℝ),
      langevinKernelWeight (fun s : ℝ≥0 ↦ 1 + (s : ℝ) ^ 2) 1 s.toNNReal *
        (1 + (s.toNNReal : ℝ))) = 61 / 60 := by
    simp_rw [hker]
    rw [integral_toNNReal_zero_one_eq
      (F := fun s : ℝ ↦ 4 / 3 * s + s ^ 2 / 6 - s ^ 3 / 3 - s ^ 4 / 12 - s ^ 5 / 15)
      (f := fun s : ℝ ↦ (4 / 3 - s - s ^ 3 / 3) * (1 + s))
      (fun s ↦ ((((((hasDerivAt_id s).const_mul (4 / 3)).add
        ((hasDerivAt_pow 2 s).div_const 6)).sub ((hasDerivAt_pow 3 s).div_const 3)).sub
        ((hasDerivAt_pow 4 s).div_const 12)).sub
        ((hasDerivAt_pow 5 s).div_const 15)).congr_deriv (by ring))
      (by fun_prop)]
    norm_num
  have hK1 : (∫ s in (0 : ℝ)..(1 : ℝ), (1 : ℝ) + (s.toNNReal : ℝ)) = 3 / 2 := by
    rw [integral_toNNReal_zero_one_eq (F := fun s : ℝ ↦ s + s ^ 2 / 2) (f := fun s : ℝ ↦ 1 + s)
      (fun s ↦ ((hasDerivAt_id s).add ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv (by ring))
      (continuous_const.add continuous_id)]; norm_num
  have hK2 : (∫ s in (0 : ℝ)..(1 : ℝ), ((1 : ℝ) + (s.toNNReal : ℝ)) ^ 2) = 7 / 3 := by
    rw [integral_toNNReal_zero_one_eq (F := fun s : ℝ ↦ s + s ^ 2 + s ^ 3 / 3)
      (f := fun s : ℝ ↦ (1 + s) ^ 2)
      (fun s ↦ (((hasDerivAt_id s).add (hasDerivAt_pow 2 s)).add
        ((hasDerivAt_pow 3 s).div_const 3)).congr_deriv (by ring))
      ((continuous_const.add continuous_id).pow 2)]; norm_num
  exact ⟨hker, hpos_cov, hK1, hK2⟩

end WitnessHelpers

/-! ### 3. Joint Non-Vacuity Witnesses on `[Nontrivial]` Probability Spaces -/

section NonVacuityWitnesses

/-- Joint non-vacuity witness on `(gaussianReal 0 1).prod stdWienerInfinitePi` (`σ₀² = 1 > 0`)
verifying nontriviality, independence of `X₀` and `W₁`, Gaussianity, mean `1`, variance `2`,
covariance `1`, and conditional law `gaussianReal (w + 1) 1` for `linearAdditiveSDE`. -/
theorem nonvacuity_lemma1_gaussian_wiener :
    let Ω₁ := ℝ × (ℕ → C(unitInterval, ℝ))
    let P₁ : Measure Ω₁ := (gaussianReal 0 1).prod stdWienerInfinitePi
    let W₁ : ℝ≥0 → Ω₁ → ℝ := fun t p ↦ gluedWienerProcess t p.2
    let X₀ : Ω₁ → ℝ := Prod.fst
    let ℱ₁ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₁) :=
      Filtration.natural W₁ fun t ↦
        ((measurable_gluedWienerProcess t).comp measurable_snd).stronglyMeasurable
    Nontrivial Ω₁ ∧
      IsProbabilityMeasure P₁ ∧
      HasLaw X₀ (gaussianReal 0 1) P₁ ∧
      IndepFun X₀ (fun p s ↦ W₁ s p) P₁ ∧
      ∃ hW₁ : IsFilteredPreBrownianReal ℱ₁ W₁ P₁,
        (∀ᵐ p ∂P₁, Continuous (fun t ↦ W₁ t p)) ∧
        IsGaussianProcess (fun s : {s : ℝ≥0 // (0 : ℝ≥0) ≤ s} ↦
          linearAdditiveSDE hW₁ (fun _ ↦ 1) (fun _ ↦ 1) X₀ 0 s.1) P₁ ∧
        P₁[linearAdditiveSDE hW₁ (fun _ ↦ 1) (fun _ ↦ 1) X₀ 0 1] = 1 ∧
        Var[linearAdditiveSDE hW₁ (fun _ ↦ 1) (fun _ ↦ 1) X₀ 0 1; P₁] = 2 ∧
        cov[linearAdditiveSDE hW₁ (fun _ ↦ 1) (fun _ ↦ 1) X₀ 0 1, W₁ 1; P₁] = 1 ∧
        ProbabilityTheory.condDistrib
          (linearAdditiveSDE hW₁ (fun _ ↦ 1) (fun _ ↦ 1) X₀ 0 1) (W₁ 1) P₁ =ᵐ[P₁.map (W₁ 1)]
          fun w ↦ ProbabilityTheory.gaussianReal (w + 1) 1 := by
  intro Ω₁ P₁ W₁ X₀ ℱ₁
  have hX₀_law : HasLaw X₀ (gaussianReal 0 1) P₁ :=
    (measurePreserving_fst (μ := gaussianReal 0 1) (ν := stdWienerInfinitePi)).hasLaw
  have hX₀_indep : IndepFun X₀ (fun p s ↦ W₁ s p) P₁ :=
    indepFun_prod measurable_id (measurable_pi_iff.mpr fun s ↦ measurable_gluedWienerProcess s)
  have hW₁ : IsFilteredPreBrownianReal ℱ₁ W₁ P₁ :=
    isPreBrownianReal_prod_snd.isFilteredPreBrownianReal_natural fun t ↦
      ((measurable_gluedWienerProcess t).comp measurable_snd).stronglyMeasurable
  have hc₁ : ∀ᵐ p ∂P₁, Continuous (fun t ↦ W₁ t p) :=
    .of_forall fun p ↦ continuous_gluedWienerProcess p.2
  have h1m : Measurable (fun _ : ℝ≥0 ↦ (1 : ℝ)) := measurable_const
  have h1b := locallyBounded_of_continuous (E := fun _ : ℝ≥0 ↦ (1 : ℝ)) continuous_const
  refine ⟨inferInstance, inferInstance, hX₀_law, hX₀_indep, hW₁, hc₁,
    linearAdditiveSDE_isGaussianProcess hW₁ hc₁ (fun _ ↦ 1) h1m h1b hX₀_law hX₀_indep 0,
    ?_, ?_, ?_, ?_⟩
  · rw [linearAdditiveSDE_mean hW₁ hc₁ (fun _ ↦ 1) h1m h1b hX₀_law 0 1]; norm_num
  · rw [linearAdditiveSDE_variance hW₁ hc₁ (fun _ ↦ 1) h1m h1b hX₀_law hX₀_indep zero_le_one]
    norm_num
  · rw [linearAdditiveSDE_covariance_brownian hW₁ hc₁ (fun _ ↦ 1) h1m h1b hX₀_law hX₀_indep
      zero_le_one]; norm_num
  · filter_upwards [linearAdditiveSDE_condDistrib hW₁ hc₁ (fun _ ↦ 1) (E := fun _ ↦ 1)
      h1m h1b hX₀_law hX₀_indep zero_le_one zero_lt_one] with w hw
    rw [hw]; simp [add_comm]

/-- Joint non-vacuity witness on standard Wiener space `stdWienerInfinitePi` for the second-order
Langevin position and velocity processes with `B s = 1 + s²` and `K s = 1 + s` on `[0, 1]`, plus
direct verification of `langevinVelocity_ae_eq_sde` for `B(s) = exp s` (`B'(0) = 1 ≠ 0`). -/
theorem nonvacuity_lemma2_langevin_wiener :
    let hW₀ := isFilteredPreBrownianReal_gluedWienerProcess
    let B : ℝ≥0 → ℝ := fun s ↦ 1 + (s : ℝ) ^ 2
    let K : ℝ≥0 → ℝ := fun s ↦ 1 + (s : ℝ)
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      IsProbabilityMeasure stdWienerInfinitePi ∧
      (∀ s : ℝ≥0, B s ≠ 0) ∧
      B 0 ≠ B 1 ∧
      IsItoProcess gluedWienerNaturalFiltration gluedWienerProcess stdWienerInfinitePi
        (langevinPositionPath hW₀ B K 0 0) (langevinVelocity hW₀ B K 0) 0 ∧
      (langevinVelocity hW₀ B K 0 1 =ᵐ[stdWienerInfinitePi] fun ω ↦
        (∫ s in (0 : ℝ)..(1 : ℝ),
          (deriv (fun r : ℝ ↦ 1 + r ^ 2) s / (1 + s ^ 2)) *
            langevinVelocity hW₀ B K 0 s.toNNReal ω) +
        deterministicItoIntegral hW₀ (fun s ↦ B s * K s) 0 1 ω) ∧
      (langevinVelocity hW₀ (fun s ↦ Real.exp (s : ℝ)) 1 0 1 =ᵐ[stdWienerInfinitePi] fun ω ↦
        (∫ s in (0 : ℝ)..(1 : ℝ),
          langevinVelocity hW₀ (fun r ↦ Real.exp (r : ℝ)) 1 0 s.toNNReal ω) +
        deterministicItoIntegral hW₀ (fun s ↦ Real.exp (s : ℝ)) 0 1 ω) ∧
      IsGaussianProcess (fun s : {s : ℝ≥0 // (0 : ℝ≥0) ≤ s} ↦
        langevinPosition hW₀ B K 0 0 s.1) stdWienerInfinitePi ∧
      IsGaussianProcess (fun s : {s : ℝ≥0 // (0 : ℝ≥0) ≤ s} ↦
        langevinVelocity hW₀ B K 0 s.1) stdWienerInfinitePi ∧
      stdWienerInfinitePi[langevinPosition hW₀ B K 0 0 1] = 0 ∧
      stdWienerInfinitePi[langevinVelocity hW₀ B K 0 1] = 0 ∧
      0 < Var[langevinPosition hW₀ B K 0 0 1; stdWienerInfinitePi] ∧
      Var[langevinVelocity hW₀ B K 0 1; stdWienerInfinitePi] = 28 / 3 ∧
      cov[langevinPosition hW₀ B K 0 0 1, gluedWienerProcess 1; stdWienerInfinitePi] = 61 / 60 ∧
      cov[langevinVelocity hW₀ B K 0 1, gluedWienerProcess 1; stdWienerInfinitePi] = 3 ∧
      (0 : ℝ) < (∫ s in (0 : ℝ)..(1 : ℝ),
          (langevinKernelWeight B 1 s.toNNReal * K s.toNNReal) ^ 2) -
        (∫ s in (0 : ℝ)..(1 : ℝ), langevinKernelWeight B 1 s.toNNReal * K s.toNNReal) ^ 2 /
          (1 : ℝ) ∧
      ProbabilityTheory.condDistrib (langevinPosition hW₀ B K 0 0 1) (gluedWienerProcess 1)
        stdWienerInfinitePi =ᵐ[stdWienerInfinitePi.map (gluedWienerProcess 1)]
        (fun w ↦ ProbabilityTheory.gaussianReal (w * (61 / 60))
          ((∫ s in (0 : ℝ)..(1 : ℝ),
            (langevinKernelWeight B 1 s.toNNReal * K s.toNNReal) ^ 2) -
            (∫ s in (0 : ℝ)..(1 : ℝ),
              langevinKernelWeight B 1 s.toNNReal * K s.toNNReal) ^ 2 / (1 : ℝ)).toNNReal) ∧
      ProbabilityTheory.condDistrib (langevinVelocity hW₀ B K 0 1) (gluedWienerProcess 1)
        stdWienerInfinitePi =ᵐ[stdWienerInfinitePi.map (gluedWienerProcess 1)]
        fun w ↦ ProbabilityTheory.gaussianReal (3 * w) (1 / 3 : ℝ).toNNReal := by
  intro hW₀ B K
  obtain ⟨hnt, hprob, hc⟩ := stdWiener_witness_base
  have hB_c : Continuous B := continuous_const.add (NNReal.continuous_coe.pow 2)
  have hK_c : Continuous K := continuous_const.add NNReal.continuous_coe
  have hB_m : Measurable B := hB_c.measurable
  have hB_b := locallyBounded_of_continuous hB_c
  have hK_m : Measurable K := hK_c.measurable
  have hK_b := locallyBounded_of_continuous hK_c
  have hB_ne : ∀ r : ℝ≥0, B r ≠ 0 := fun r ↦ by dsimp only [B]; positivity
  obtain ⟨hker, hpos_cov, hK1, hK2⟩ := langevin_quad_eval B K rfl rfl
  have hg_c : Continuous (fun s : ℝ ↦ langevinKernelWeight B 1 s.toNNReal * K s.toNNReal) :=
    ((continuous_langevinKernelWeight hB_m hB_b 1).comp continuous_real_toNNReal).mul
      (hK_c.comp continuous_real_toNNReal)
  have hB1 : B 1 = 2 := by dsimp only [B]; norm_num
  have hsde_quad := langevinVelocity_ae_eq_sde hW₀ hc (B := fun r : ℝ ↦ 1 + r ^ 2)
    (by fun_prop) (fun s _ ↦ by positivity) hK_m hK_b zero_le_one
  have hsde_exp := langevinVelocity_ae_eq_sde hW₀ hc (B := Real.exp)
    (Real.contDiff_exp.of_le le_top) (fun s _ ↦ (Real.exp_pos s).ne')
    (K := (1 : ℝ≥0 → ℝ)) measurable_const (locallyBounded_of_continuous continuous_const)
    zero_le_one
  have hsde_exp' :
      langevinVelocity hW₀ (fun s ↦ Real.exp (s : ℝ)) 1 0 1 =ᵐ[stdWienerInfinitePi] fun ω ↦
        (∫ s in (0 : ℝ)..(1 : ℝ),
          langevinVelocity hW₀ (fun r ↦ Real.exp (r : ℝ)) 1 0 s.toNNReal ω) +
        deterministicItoIntegral hW₀ (fun s ↦ Real.exp (s : ℝ)) 0 1 ω :=
    hsde_exp.mono fun ω hω ↦ by
      simpa only [NNReal.coe_zero, NNReal.coe_one, Real.deriv_exp,
        div_self (Real.exp_pos _).ne', one_mul, Pi.one_apply, mul_one] using hω
  refine ⟨hnt, hprob, hB_ne, by dsimp only [B]; norm_num,
    isItoProcess_langevinPositionPath_zero hW₀ hc hB_m hB_b hK_m hK_b 0, hsde_quad, hsde_exp',
    langevinPosition_isGaussianProcess hW₀ hc hB_m hB_b hK_m hK_b 0 0,
    langevinVelocity_isGaussianProcess hW₀ hc B hK_m hK_b 0,
    langevinPosition_mean hW₀ hc hB_m hB_b hK_m hK_b 0 0 1,
    langevinVelocity_mean hW₀ hc B hK_m hK_b 0 1,
    ?_, ?_, ?_, ?_, condVar_zero_one_pos hg_c (by rw [hker 0, hker 1]; dsimp only [K]; norm_num),
    ?_, ?_⟩
  · rw [langevinPosition_variance hW₀ hc hB_m hB_b hK_m hK_b 0 zero_le_one,
      NNReal.coe_zero, NNReal.coe_one]
    exact intervalIntegral.integral_pos zero_lt_one (hg_c.pow 2).continuousOn
      (fun _ _ ↦ sq_nonneg _) ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [hker 0]; dsimp only [K]; norm_num⟩
  · rw [langevinVelocity_variance hW₀ hc B hK_m hK_b zero_le_one, NNReal.coe_zero, NNReal.coe_one,
      hK2, hB1]; norm_num
  · rw [langevinPosition_covariance_brownian hW₀ hc hB_m hB_b hK_m hK_b 0 zero_le_one,
      NNReal.coe_zero, NNReal.coe_one, hpos_cov]
  · rw [langevinVelocity_covariance_brownian hW₀ hc B hK_m hK_b zero_le_one, NNReal.coe_zero,
      NNReal.coe_one, hK1, hB1]; norm_num
  · filter_upwards [langevinPosition_condDistrib hW₀ hc hB_m hB_b hK_m hK_b 0 zero_le_one
      zero_lt_one] with w hw
    simp only [NNReal.coe_zero, NNReal.coe_one, zero_add, div_one] at hw ⊢; rw [hw, hpos_cov]
  · filter_upwards [langevinVelocity_condDistrib hW₀ hc B hK_m hK_b zero_le_one zero_lt_one] with
      w hw
    simp only [NNReal.coe_zero, NNReal.coe_one, div_one] at hw
    rw [hw, hK1, hK2, hB1]; congr 1 <;> [ring; norm_num]

/-- Joint non-vacuity witness on standard Wiener space `stdWienerInfinitePi` for the
advection-noise stochastic KdV–Burgers equation on `[0, 1]` with `δ = μ = β = α = σ = 1`, `γ = 0`,
and spatially non-constant traveling wave `kdvBurgersTravelingWave 1 (1 / 2) 1`. -/
theorem nonvacuity_lemma3_advection_wiener :
    let hW₀ := isFilteredPreBrownianReal_gluedWienerProcess
    let U : ℝ → ℝ → ℝ := kdvBurgersTravelingWave 1 (1 / 2) 1
    let u : ℝ≥0 → ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t z ω ↦
      U (t : ℝ) (linearAdditiveSDE hW₀ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ z) 0 t ω)
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      IsProbabilityMeasure stdWienerInfinitePi ∧
      SolvesAdvectionKdVBurgersSPDEOn gluedWienerNaturalFiltration gluedWienerProcess
        stdWienerInfinitePi 0 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 (fun _ ↦ 1) u ∧
      (∀ z ω, u 0 z ω = U 0 z) ∧
      ∀ ω, ∃ z₁ z₂, u 0 z₁ ω ≠ u 0 z₂ ω := by
  intro hW₀ U u
  obtain ⟨hnt, hprob, hc⟩ := stdWiener_witness_base
  have hU : SolvesDetKdVBurgersOn ((0 : ℝ≥0) : ℝ) ((1 : ℝ≥0) : ℝ)
      (fun _ ↦ 1) (fun t ↦ (fun _ ↦ 1) t - (1 / 2) * (fun _ ↦ 1) t ^ 2)
      (fun _ ↦ 1) 0 0 U := by
    rw [show (fun t : ℝ ↦ (1 : ℝ) - (1 / 2) * (1 : ℝ) ^ 2) = fun _ ↦ (1 : ℝ) - (1 : ℝ) ^ 2 / 2
      by ext; norm_num]
    exact solvesDetKdVBurgers_example1_repaired.solvesDetKdVBurgersOn 0 1
  obtain ⟨hsol, hinit⟩ := advectionKdVBurgers_solution_on_Icc_continuous hW₀ hc zero_le_one
    continuous_const continuous_const hU fun _ ↦ rfl
  refine ⟨hnt, hprob, hsol, hinit, fun ω ↦ ⟨0, 20, ?_⟩⟩
  have h0 : u 0 0 ω = U 0 0 := hinit 0 ω
  have h20 : u 0 20 ω = U 0 20 := hinit 20 ω
  rw [h0, h20]; dsimp only [U]
  rw [kdvBurgersTravelingWave_zero, kdvBurgersTravelingWave_zero,
    show (1 / 2 : ℝ) / (10 * 1) * 0 = 0 by norm_num,
    show (1 / 2 : ℝ) / (10 * 1) * 20 = 1 by norm_num,
    sech_zero, Real.tanh_zero, sech_sq_eq_one_sub_tanh_sq]
  have ht_pos : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    exact div_pos (by linarith [Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 1)]) (Real.cosh_pos 1)
  have ht_lt : Real.tanh 1 < 1 := by
    have hsech : 0 < sech 1 ^ 2 := sq_pos_of_pos (sech_pos 1)
    nlinarith [sech_sq_eq_one_sub_tanh_sq 1]
  intro heq; nlinarith

/-- Joint non-vacuity witness on standard Wiener space `stdWienerInfinitePi` for the
additive-noise variable-coefficient Burgers SPDE on `[0, 1]` with `μ = β = exp`, `σ = 1`, and
spatially non-constant exact profile `expBurgersWave`. -/
theorem nonvacuity_lemma3_additive_wiener :
    let hW₀ := isFilteredPreBrownianReal_gluedWienerProcess
    let B : ℝ≥0 → ℝ := fun t ↦ scaledBurgersCoeff Real.exp 0 ((0 : ℝ≥0) : ℝ) (t : ℝ)
    let K : ℝ≥0 → ℝ := fun t ↦ (1 : ℝ) / dampingFactor 0 ((0 : ℝ≥0) : ℝ) (t : ℝ)
    let u : ℝ≥0 → ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t z ω ↦
      dampingFactor 0 ((0 : ℝ≥0) : ℝ) (t : ℝ) *
        (expBurgersWave (t : ℝ) (langevinPositionPath hW₀ B K z 0 t ω) +
          langevinVelocity hW₀ B K 0 t ω / B t)
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      IsProbabilityMeasure stdWienerInfinitePi ∧
      SolvesAdditiveKdVBurgersSPDEOn gluedWienerNaturalFiltration gluedWienerProcess
        stdWienerInfinitePi 0 1 0 Real.exp Real.exp 0 0 (fun _ ↦ 1) u ∧
      (∀ z ω, u 0 z ω = expBurgersWave 0 z) ∧
      ∀ ω, u 0 0 ω ≠ u 0 1 ω := by
  intro hW₀ B K u
  obtain ⟨hnt, hprob, hc⟩ := stdWiener_witness_base
  have hV : SolvesDetKdVBurgersOn ((0 : ℝ≥0) : ℝ) ((1 : ℝ≥0) : ℝ) 0 Real.exp
      (scaledBurgersCoeff Real.exp 0 ((0 : ℝ≥0) : ℝ)) 0 0 expBurgersWave := by
    rw [show scaledBurgersCoeff Real.exp 0 ((0 : ℝ≥0) : ℝ) = Real.exp by
      ext t; simp [scaledBurgersCoeff_apply, dampingFactor_apply]]
    exact expBurgersWave_solvesDetKdVBurgers.solvesDetKdVBurgersOn 0 1
  obtain ⟨hsol, hinit⟩ := additiveKdVBurgers_solution_on_Icc_continuous hW₀ hc zero_le_one
    Real.continuous_exp (fun t _ ↦ Real.exp_pos t) continuous_const continuous_const hV
    fun _ ↦ rfl
  refine ⟨hnt, hprob, hsol, hinit, fun ω ↦ ?_⟩
  have h0 : u 0 0 ω = expBurgersWave 0 0 := hinit 0 ω
  have h1 : u 0 1 ω = expBurgersWave 0 1 := hinit 1 ω
  rw [h0, h1, expBurgersWave_zero, expBurgersWave_zero]
  have hexp : Real.exp (-2 - 1) < Real.exp (-2 - 0) := Real.exp_lt_exp.mpr (by norm_num)
  exact (div_lt_div_of_pos_left two_pos (by positivity) (by linarith)).ne

/-- Joint non-vacuity witness on standard Wiener space `stdWienerInfinitePi` for the
multiplicative-noise linear KdV SPDE on `[0, 1]` with `δ = μ = α = γ = σ = 1` (`σ ≠ 0`) and
spatially non-constant dispersive wave `linearKdVDispWave 1 1 1 1 1` (`k = 1 ≠ 0`). -/
theorem nonvacuity_prop1_multiplicative_wiener :
    let hW₀ := isFilteredPreBrownianReal_gluedWienerProcess
    let v : ℝ → ℝ → ℝ := linearKdVDispWave 1 1 1 1 1
    let σ_ext : ℝ → ℝ := restrictIcc ((0 : ℝ≥0) : ℝ) ((1 : ℝ≥0) : ℝ) (fun _ ↦ 1)
    let X_on : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦
      (1 / 2 : ℝ) * (∫ s in ((0 : ℝ≥0) : ℝ)..(t : ℝ), σ_ext s ^ 2) -
        deterministicItoIntegral hW₀ (fun s ↦ σ_ext (s : ℝ)) 0 t ω
    let u : ℝ≥0 → ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t z ω ↦
      v (t : ℝ) z * Real.exp (-X_on t ω)
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      IsProbabilityMeasure stdWienerInfinitePi ∧
      SolvesMultiplicativeLinearKdVSPDEOn gluedWienerNaturalFiltration gluedWienerProcess
        stdWienerInfinitePi 0 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) u ∧
      (∀ z ω, u 0 z ω = v 0 z) ∧
      ∀ ω, ∃ z, u 0 z ω ≠ u 0 0 ω := by
  intro hW₀ v σ_ext X_on u
  obtain ⟨hnt, hprob, hc⟩ := stdWiener_witness_base
  have hv : SolvesDetLinearKdVOn ((0 : ℝ≥0) : ℝ) ((1 : ℝ≥0) : ℝ)
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) v :=
    (linearKdVDispWave_solvesDetLinearKdV 1 1 1 1 1).solvesDetLinearKdVOn 0 1
  obtain ⟨hsol, hinit⟩ := solvesMultiplicativeLinearKdVSPDEOn_of_solvesDetLinearKdVOn hW₀ hc
    zero_le_one continuousOn_const hv fun _ ↦ rfl
  obtain ⟨z, hz⟩ := linearKdVDispWave_nonconstant one_ne_zero 1 1 1 1
  refine ⟨hnt, hprob, hsol, hinit, fun ω ↦ ⟨z, ?_⟩⟩
  rw [show u 0 z ω = v 0 z from hinit z ω, show u 0 0 ω = v 0 0 from hinit 0 ω]
  exact hz

/-- Joint non-vacuity witness for linear additive-noise SDEs (`σ₀² = 1 > 0`): on the nontrivial
product probability space `Ω = ℝ × (ℕ → C(unitInterval, ℝ))` with
`P = (gaussianReal x₀ 1).prod stdWienerInfinitePi`, `X₀ = Prod.fst ~ N(x₀, 1)` is independent of
`W t ω = gluedWienerProcess t ω.2`, satisfying all Itô, Gaussian, moment, and conditioning
claims jointly. -/
theorem nonvacuous_lemma1_linearAdditiveSDE_witness (x₀ : ℝ) :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (hW : IsFilteredPreBrownianReal ℱ W P) (X₀ : Ω → ℝ),
      (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      HasLaw X₀ (gaussianReal x₀ 1) P ∧
      IndepFun X₀ (fun ω t ↦ W t ω) P ∧
      StronglyMeasurable[ℱ 0] X₀ ∧
      IsItoProcess ℱ W P (linearAdditiveSDE hW 1 1 X₀ 0) (fun _ _ ↦ 1) (fun _ _ ↦ 1) ∧
      IsGaussianProcess (fun t : {t : ℝ≥0 // (0 : ℝ≥0) ≤ t} ↦
        linearAdditiveSDE hW 1 1 X₀ 0 t.1) P ∧
      P[linearAdditiveSDE hW 1 1 X₀ 0 1] = x₀ + 1 ∧
      Var[linearAdditiveSDE hW 1 1 X₀ 0 1; P] = 2 ∧
      cov[linearAdditiveSDE hW 1 1 X₀ 0 1, W 1; P] = 1 ∧
      ProbabilityTheory.condDistrib (linearAdditiveSDE hW 1 1 X₀ 0 1) (W 1) P =ᵐ[P.map (W 1)]
        fun w ↦ ProbabilityTheory.gaussianReal (x₀ + 1 + w) (1 : ℝ≥0) := by
  let Ω := ℝ × (ℕ → C(unitInterval, ℝ))
  let P : Measure Ω := (gaussianReal x₀ 1).prod stdWienerInfinitePi
  let X₀ : Ω → ℝ := Prod.fst; let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ gluedWienerProcess t ω.2
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) :=
    { seq t := .comap Prod.fst inferInstance ⊔ ((gluedWienerNaturalFiltration t).comap Prod.snd)
      mono' _ _ hst :=
        sup_le_sup_left (MeasurableSpace.comap_mono (gluedWienerNaturalFiltration.mono hst)) _
      le' t := sup_le measurable_fst.comap_le
        (measurable_snd.mono le_rfl (gluedWienerNaturalFiltration.le t)).comap_le }
  have hP_snd : P.map Prod.snd = stdWienerInfinitePi := by
    dsimp only [P]; rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hW_pre : IsPreBrownianReal W P :=
    { hasLaw := fun I ↦ by
        have hsub := isFilteredPreBrownianReal_gluedWienerProcess.toIsPreBrownianReal.hasLaw I
        have hg : Measurable (fun ω' ↦ I.restrict (gluedWienerProcess · ω')) :=
          Measurable.of_eval fun i ↦ measurable_gluedWienerProcess i.1
        refine ⟨(hg.comp measurable_snd).aemeasurable, ?_⟩
        rw [show (fun ω : Ω ↦ I.restrict (W · ω)) =
            (fun ω' ↦ I.restrict (gluedWienerProcess · ω')) ∘ Prod.snd from rfl,
          ← Measure.map_map hg measurable_snd, hP_snd]
        exact hsub.map_eq }
  have hW_ad : Adapted ℱ W := fun t ↦
    (isFilteredPreBrownianReal_gluedWienerProcess.adapted t).comp
      (measurable_iff_comap_le.mpr le_sup_right)
  have hW_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (.comap (W t - W s) inferInstance) (ℱ s) P := fun s t hst ↦ by
    let m₁ : MeasurableSpace Ω := MeasurableSpace.comap Prod.fst inferInstance
    let m₂ : MeasurableSpace Ω := (gluedWienerNaturalFiltration s).comap Prod.snd
    let m : MeasurableSpace Ω := MeasurableSpace.comap (W t - W s) inferInstance
    have hind_snd : Indep m₂ m P := by
      rw [Indep_iff]
      rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
      have hAm : MeasurableSet A := gluedWienerNaturalFiltration.le s A hA
      have hBm : MeasurableSet ((gluedWienerProcess t - gluedWienerProcess s) ⁻¹' B) :=
        ((measurable_gluedWienerProcess t).sub (measurable_gluedWienerProcess s)) hB
      have hind0 := (isFilteredPreBrownianReal_gluedWienerProcess.indep_sub hst).symm
      rw [Indep_iff] at hind0
      have hpre : (W t - W s) ⁻¹' B =
          Prod.snd ⁻¹' ((gluedWienerProcess t - gluedWienerProcess s) ⁻¹' B) := rfl
      rw [hpre, ← preimage_inter, ← Measure.map_apply measurable_snd (hAm.inter hBm),
        ← Measure.map_apply measurable_snd hAm, ← Measure.map_apply measurable_snd hBm, hP_snd]
      exact hind0 A _ hA ⟨B, hB, rfl⟩
    have hind_fst_snd : Indep m₁ (.comap Prod.snd inferInstance) P :=
      (IndepFun_iff_Indep Prod.fst Prod.snd P).mp (indepFun_prod measurable_id measurable_id)
    have hm_snd : m ≤ .comap Prod.snd inferInstance := by
      change MeasurableSpace.comap ((gluedWienerProcess t - gluedWienerProcess s) ∘ Prod.snd)
          inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        ((measurable_gluedWienerProcess t).sub (measurable_gluedWienerProcess s)).comap_le
    have h₂ : Indep m₁ (m₂ ⊔ m) P :=
      indep_of_indep_of_le_right hind_fst_snd
        (sup_le (MeasurableSpace.comap_mono (gluedWienerNaturalFiltration.le s)) hm_snd)
    have hsup := (Indep.sup_left hind_snd h₂
      (measurable_snd.mono le_rfl (gluedWienerNaturalFiltration.le s)).comap_le
      measurable_fst.comap_le
      (((measurable_gluedWienerProcess t).sub (measurable_gluedWienerProcess s)).comp
        measurable_snd).comap_le).symm
    rwa [sup_comm] at hsup
  let hW : IsFilteredPreBrownianReal ℱ W P := ⟨hW_pre, hW_ad, hW_indep⟩
  have hc : ∀ ω, Continuous (fun t ↦ W t ω) := fun ω ↦ continuous_gluedWienerProcess ω.2
  have hX₀_law : HasLaw X₀ (gaussianReal x₀ 1) P :=
    ⟨measurable_fst.aemeasurable, by
      dsimp only [X₀, P]; rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hX₀_indep : IndepFun X₀ (fun ω t ↦ W t ω) P :=
    (indepFun_prod measurable_id measurable_id).comp measurable_id
      (Measurable.of_eval measurable_gluedWienerProcess)
  have hX₀_sm : StronglyMeasurable[ℱ 0] X₀ :=
    (Measurable.of_comap_le
      (le_sup_left : MeasurableSpace.comap Prod.fst _ ≤ ℱ 0)).stronglyMeasurable
  have hint1 : ∫ s in (0 : ℝ)..(1 : ℝ), (1 : ℝ≥0 → ℝ) s.toNNReal = 1 := by simp
  have hint2 : ∫ s in (0 : ℝ)..(1 : ℝ), ((1 : ℝ≥0 → ℝ) s.toNNReal) ^ 2 = 1 := by simp
  have h1m : Measurable (1 : ℝ≥0 → ℝ) := measurable_const
  have h1b := locallyBounded_of_continuous (E := (1 : ℝ≥0 → ℝ)) continuous_const
  refine ⟨Ω, inferInstance, inferInstance, P, inferInstance, ℱ, W, hW, X₀, hc, hX₀_law,
    hX₀_indep, hX₀_sm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Pi.one_apply] using isItoProcess_linearAdditiveSDE_zero
      hW (.of_forall hc) (C := 1) (E := 1) h1m h1b h1m h1b hX₀_sm
  · exact linearAdditiveSDE_isGaussianProcess hW (.of_forall hc) 1 h1m h1b hX₀_law
      hX₀_indep 0
  · rw [linearAdditiveSDE_mean hW (.of_forall hc) 1 (E := 1) h1m h1b hX₀_law 0 1,
      NNReal.coe_zero, NNReal.coe_one, hint1]
  · rw [linearAdditiveSDE_variance hW (.of_forall hc) 1 (E := 1) h1m h1b hX₀_law
      hX₀_indep zero_le_one, NNReal.coe_zero, NNReal.coe_one, hint2]; norm_num
  · rw [linearAdditiveSDE_covariance_brownian hW (.of_forall hc) 1 (E := 1) h1m h1b
      hX₀_law hX₀_indep zero_le_one, NNReal.coe_zero, NNReal.coe_one, hint1]
  · refine (linearAdditiveSDE_condDistrib hW (.of_forall hc) 1 (E := 1) h1m h1b hX₀_law
      hX₀_indep zero_le_one zero_lt_one).mono fun w hw ↦ ?_
    rw [hw, NNReal.coe_zero, NNReal.coe_one, hint1, hint2]; dsimp only
    congr 1; · ring
    · rw [show ((1 : ℝ) + 1 - 1 ^ 2 / 1) = ((1 : ℝ≥0) : ℝ) by norm_num, Real.toNNReal_coe]

/-- Joint non-vacuity witness for the second-order Langevin position and velocity processes:
on the nontrivial standard Wiener space `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` with
`B = 1`, `K = 1`, `t₀ = 0`, all pathwise, Itô, Gaussian, moment, covariance, and conditional
distribution conclusions hold jointly (`Var[Z_1] = 1/3`, `cov[Z_1, W_1] = 1/2`, conditional
variance `1/12 > 0`). -/
theorem nonvacuous_lemma2_langevin_witness (z : ℝ) :
    let hW := isFilteredPreBrownianReal_gluedWienerProcess
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
    (∀ ω, Continuous (fun t ↦ gluedWienerProcess t ω)) ∧
    IsItoProcess gluedWienerNaturalFiltration gluedWienerProcess stdWienerInfinitePi
      (langevinPositionPath hW 1 1 z 0) (langevinVelocity hW 1 1 0) 0 ∧
    (∀ᵐ ω ∂stdWienerInfinitePi, ∀ t : ℝ, 0 < t →
      HasDerivAt (fun r ↦ langevinPositionPath hW 1 1 z 0 r.toNNReal ω)
        (langevinVelocity hW 1 1 0 t.toNNReal ω) t) ∧
    IsGaussianProcess (fun t : {t : ℝ≥0 // (0 : ℝ≥0) ≤ t} ↦
      langevinPosition hW 1 1 z 0 t.1) stdWienerInfinitePi ∧
    IsGaussianProcess (fun t : {t : ℝ≥0 // (0 : ℝ≥0) ≤ t} ↦
      langevinVelocity hW 1 1 0 t.1) stdWienerInfinitePi ∧
    stdWienerInfinitePi[langevinPosition hW 1 1 z 0 1] = z ∧
    stdWienerInfinitePi[langevinVelocity hW 1 1 0 1] = 0 ∧
    Var[langevinPosition hW 1 1 z 0 1; stdWienerInfinitePi] = 1 / 3 ∧
    Var[langevinVelocity hW 1 1 0 1; stdWienerInfinitePi] = 1 ∧
    cov[langevinPosition hW 1 1 z 0 1, gluedWienerProcess 1; stdWienerInfinitePi] = 1 / 2 ∧
    cov[langevinVelocity hW 1 1 0 1, gluedWienerProcess 1; stdWienerInfinitePi] = 1 ∧
    ProbabilityTheory.condDistrib (langevinPosition hW 1 1 z 0 1) (gluedWienerProcess 1)
        stdWienerInfinitePi =ᵐ[stdWienerInfinitePi.map (gluedWienerProcess 1)]
      (fun w ↦ ProbabilityTheory.gaussianReal (z + w / 2) (1 / 12 : ℝ≥0)) ∧
    ProbabilityTheory.condDistrib (langevinVelocity hW 1 1 0 1) (gluedWienerProcess 1)
        stdWienerInfinitePi =ᵐ[stdWienerInfinitePi.map (gluedWienerProcess 1)]
      fun w ↦ ProbabilityTheory.gaussianReal w 0 := by
  intro hW
  have hc := gluedWiener_ae_continuous
  have h1m : Measurable (1 : ℝ≥0 → ℝ) := measurable_const
  have h1b := locallyBounded_of_continuous (E := (1 : ℝ≥0 → ℝ)) continuous_const
  have hk_eq : ∀ s ∈ Ioc (0 : ℝ) 1,
      langevinKernelWeight (1 : ℝ≥0 → ℝ) 1 s.toNNReal * (1 : ℝ≥0 → ℝ) s.toNNReal = 1 - s :=
    fun s hs ↦ by simp [langevinKernelWeight_apply, Real.coe_toNNReal s hs.1.le]
  have hint_k : ∫ s in (0 : ℝ)..(1 : ℝ),
      langevinKernelWeight (1 : ℝ≥0 → ℝ) 1 s.toNNReal * (1 : ℝ≥0 → ℝ) s.toNNReal = 1 / 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc hk_eq,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ s - s ^ 2 / 2) (f' := fun s : ℝ ↦ 1 - s)
        (fun s _ ↦ ((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv
          (by ring))
        ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
    norm_num
  have hint_k2 : ∫ s in (0 : ℝ)..(1 : ℝ),
      (langevinKernelWeight (1 : ℝ≥0 → ℝ) 1 s.toNNReal * (1 : ℝ≥0 → ℝ) s.toNNReal) ^ 2 = 1 / 3 := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_fun measurableSet_Ioc (fun s hs ↦ by rw [hk_eq s hs]),
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ s - s ^ 2 + s ^ 3 / 3) (f' := fun s : ℝ ↦ (1 - s) ^ 2)
        (fun s _ ↦ (((hasDerivAt_id s).sub (hasDerivAt_pow 2 s)).add
          ((hasDerivAt_pow 3 s).div_const 3)).congr_deriv (by ring))
        (((continuous_const.sub continuous_id).pow 2).intervalIntegrable 0 1)]
    norm_num
  refine ⟨inferInstance, continuous_gluedWienerProcess,
    isItoProcess_langevinPositionPath_zero hW hc h1m h1b h1m h1b z,
    ae_hasDerivAt_langevinPositionPath hW hc continuous_const h1m h1b z 0,
    langevinPosition_isGaussianProcess hW hc h1m h1b h1m h1b z 0,
    langevinVelocity_isGaussianProcess hW hc 1 h1m h1b 0,
    langevinPosition_mean hW hc h1m h1b h1m h1b z 0 1,
    langevinVelocity_mean hW hc 1 h1m h1b 0 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [langevinPosition_variance hW hc (B := 1) (K := 1) h1m h1b h1m h1b z
      zero_le_one, NNReal.coe_zero, NNReal.coe_one, hint_k2]
  · rw [langevinVelocity_variance hW hc 1 (K := 1) h1m h1b zero_le_one, NNReal.coe_zero,
      NNReal.coe_one]; simp
  · rw [langevinPosition_covariance_brownian hW hc (B := 1) (K := 1) h1m h1b h1m h1b
      z zero_le_one, NNReal.coe_zero, NNReal.coe_one, hint_k]
  · rw [langevinVelocity_covariance_brownian hW hc 1 (K := 1) h1m h1b zero_le_one,
      NNReal.coe_zero, NNReal.coe_one]; simp
  · refine (langevinPosition_condDistrib hW hc (B := 1) (K := 1) h1m h1b h1m h1b
      z zero_le_one zero_lt_one).mono fun w hw ↦ ?_
    rw [hw, NNReal.coe_zero, NNReal.coe_one, hint_k, hint_k2, gaussianReal_ext_iff]
    refine ⟨by ring, ?_⟩
    rw [show (1 / 3 - (1 / 2) ^ 2 / 1 : ℝ) = ((1 / 12 : ℝ≥0) : ℝ) by norm_num, Real.toNNReal_coe]
  · refine (langevinVelocity_condDistrib hW hc 1 (K := 1) h1m h1b zero_le_one
      zero_lt_one).mono fun w hw ↦ ?_
    rw [hw, NNReal.coe_zero, NNReal.coe_one]; simp

/-- Joint non-vacuity witness on standard Wiener space `(ℕ → C(unitInterval, ℝ),
stdWienerInfinitePi)`: the advection-noise KdV–Burgers exact wave, constant-`σ` additive-noise
KdV–Burgers exact wave, variable-coefficient exponential additive-noise Burgers exact wave, and
multiplicative-noise linear KdV dispersive solution (`k = 1 ≠ 0`, spatially non-constant initial
data) all hold jointly. -/
theorem nonvacuous_lemma3_prop1_examples_witness :
    let hW := isFilteredPreBrownianReal_gluedWienerProcess
    let u₁ := example1RepairedSolution gluedWienerProcess
    let u₂ : ℝ≥0 → ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t z ω ↦
      kdvBurgersTravelingWave 1 1 1 (t : ℝ)
          (z + ∫ s in (0 : ℝ)..(t : ℝ), gluedWienerProcess s.toNNReal ω) +
        gluedWienerProcess t ω
    let u₃ := example3Solution hW
    let u_mult : ℝ≥0 → ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t z ω ↦
      linearKdVDispWave 1 0 1 0 1 (t : ℝ) z *
        Real.exp (-multiplicativeGaugeExponent hW (fun _ ↦ 1) 0 t ω)
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
    SolvesAdvectionKdVBurgersSPDEOn gluedWienerNaturalFiltration gluedWienerProcess
      stdWienerInfinitePi 0 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 (fun _ ↦ 1) u₁ ∧
    SolvesAdditiveKdVBurgersSPDEOn gluedWienerNaturalFiltration gluedWienerProcess
      stdWienerInfinitePi 0 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 0 (fun _ ↦ 1) u₂ ∧
    SolvesAdditiveKdVBurgersSPDEOn gluedWienerNaturalFiltration gluedWienerProcess
      stdWienerInfinitePi 0 1 0 Real.exp Real.exp 0 0 (fun _ ↦ 1) u₃ ∧
    SolvesMultiplicativeLinearKdVSPDE gluedWienerNaturalFiltration gluedWienerProcess
      stdWienerInfinitePi (fun _ ↦ 1) 0 (fun _ ↦ 1) 0 (fun _ ↦ 1) u_mult ∧
    (∀ z ω, u_mult 0 z ω = Real.cos z) ∧
    (∃ x : ℝ, ∀ ω, u_mult 0 x ω ≠ u_mult 0 0 ω) := by
  intro hW u₁ u₂ u₃ u_mult
  have hc := gluedWiener_ae_continuous; have hWp := gluedWiener_isStronglyPredictable
  obtain ⟨hmult, hmult0, _⟩ := solvesMultiplicativeLinearKdVSPDE_of_solvesDetLinearKdV hW hc
    (σ := fun _ ↦ (1 : ℝ)) continuous_const (linearKdVDispWave_solvesDetLinearKdV 1 0 1 0 1)
    (fun z ↦ linearKdVDispWave_zero 1 0 1 0 1 z)
  have hmult0' : ∀ z ω, u_mult 0 z ω = Real.cos z := fun z ω ↦ by
    simpa only [one_mul] using hmult0 z ω
  refine ⟨inferInstance, (example1_repaired_solvesAdvectionKdVBurgersSPDEOn hW hc hWp).1,
    (example2_const_sigma_solution_on_Icc hW hc hWp).1,
    (example3Solution_solvesAdditiveKdVBurgersSPDEOn hW hc hWp).1,
    hmult, hmult0', ⟨Real.pi, fun ω ↦ ?_⟩⟩
  rw [hmult0', hmult0']; simp; norm_num

end NonVacuityWitnesses

end Papers.arxiv_2403_19959

end
end
