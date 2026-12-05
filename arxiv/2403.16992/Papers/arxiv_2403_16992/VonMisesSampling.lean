module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Green, Jonathan Lindbloom, Anne Gelb,
   "Complex-Valued Signal Recovery using the Bayesian LASSO", arXiv:2403.16992,
   https://arxiv.org/abs/2403.16992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2403_16992.PhasePosterior
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.VonMises.Angle
public import TauCeti.Probability.Distributions.WrappedCauchy.Angle

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Quantile

/-!
# Best–Fisher Wrapped-Cauchy Rejection Sampling for the von Mises Distribution

Probabilistic and measure-theoretic verification of Best–Fisher (1979) wrapped-Cauchy rejection
sampling for the von Mises distribution in Green, Lindbloom, and Gelb (`arXiv:2403.16992v1`),
connecting `Papers.«arxiv-2403.16992».PhasePosterior` to `TauCeti`'s canonical
`wrappedCauchyPDFReal`, `wrappedCauchyAngleMeasure`, `vonMisesPDFReal`, and `vonMisesAngleMeasure`
under standard Lean axioms.

## Main declarations

* **Wrapped-Cauchy scale and Poisson series**: `bestFisherGamma`,
  `wrappedCauchyPDFReal_bestFisherGamma`, `wrappedCauchyPDFReal_div_two_pi_eq_tsum`.
* **Envelope factorization and acceptance tests**: `bestFisherEnvelopeConst`, `bestFisherC`,
  `vonMisesPDFReal_eq_bestFisher_accept_mul_wrappedCauchy`, `vonMisesPDFReal_le_bestFisherEnvelope`,
  `bestFisher_log_accept_iff`, `bestFisher_log_accept_nonneg_iff`,
  `bestFisher_squeeze_implies_accept`.
* **Proposal pushforward and rejection-sampling target law**: `map_sign_sub_half_uniformMeasure`,
  `bestFisherProposalAngle`, `bestFisherC_proposalAngle`,
  `map_bestFisherProposalAngle_eq_wrappedCauchyAngleMeasure`,
  `map_bestFisherProposalAngle_uniform_eq_wrappedCauchyAngleMeasure`, `bestFisher_acceptance_prob`,
  `bestFisher_rejection_cond_eq_vonMisesAngleMeasure`,
  `bestFisher_rejection_cond_log_eq_vonMisesAngleMeasure`.

## Source correspondence

* `3_proposed_methods.tex`:
  - Wrapped Cauchy Poisson-kernel series `f_{WC}` (line 248):
    `wrappedCauchyPDFReal_div_two_pi_eq_tsum`.
  - `\label{alg:rejAccCauchy}` (Best–Fisher 1979, lines 252–264): `bestFisherGamma`,
    `bestFisherEnvelopeConst`, `bestFisherC`, `bestFisherProposalAngle`,
    `map_bestFisherProposalAngle_eq_wrappedCauchyAngleMeasure`,
    `bestFisher_acceptance_prob`, `bestFisher_rejection_cond_eq_vonMisesAngleMeasure`,
    `bestFisher_rejection_cond_log_eq_vonMisesAngleMeasure`.

## Formalization notes

* Step 5 of `\label{alg:rejAccCauchy}` (`3_proposed_methods.tex`, line 262) writes
  `θ = sgn(u₃ - 0.5) arccos(f)` without shifting by the input location `μ`, which generates
  `vonMisesAngleMeasure 0 κ` rather than `vonMisesAngleMeasure μ κ` (counterexample in
  `ErrataExamples.erratum_rejAccCauchy_step5_missing_shift`);
  `bestFisher_rejection_cond_eq_vonMisesAngleMeasure`
  conditions the location-shifted proposal `wrappedCauchyAngleMeasure μ (bestFisherGamma κ)` to
  obtain `vonMisesAngleMeasure μ κ`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open TauCeti.Probability (wrappedCauchyPDFReal wrappedCauchyPDFReal_apply wrappedCauchyPDF_apply
  continuous_wrappedCauchyPDFReal wrappedCauchyPDFReal_nonneg wrappedCauchyMeasure
  wrappedCauchyMeasure_coe wrappedCauchyMeasure_eq_withDensity wrappedCauchyAngleMeasure
  wrappedCauchyAngleMeasure_eq_withDensity vonMisesPDFReal vonMisesPDFReal_coe_coe
  vonMisesPDFReal_pos continuous_vonMisesPDFReal vonMisesAngleMeasure
  vonMisesAngleMeasure_eq_withDensity isProbabilityMeasure_vonMisesAngleMeasure uniformMeasure
  uniformMeasure_eq_smul uniformMeasure_apply rademacherMeasure rademacherMeasure_eq
  quantile_rademacherMeasure)
open scoped ENNReal NNReal

namespace Papers.arxiv_2403_16992

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Wrapped Cauchy scale parameterization and Poisson kernel (`f_WC`) -/

section WrappedCauchyScale

/-- Wrapped Cauchy scale parameter `γ = -log(bestFisherRho κ)` matching `ρ = exp(-γ)` for
`κ > 0`, totalized to `0` for `κ ≤ 0`. -/
def bestFisherGamma (κ : ℝ) : ℝ≥0 :=
  if 0 < κ then Real.toNNReal (-Real.log (bestFisherRho κ)) else 0

/-- Unfolding equation for `bestFisherGamma`. -/
theorem bestFisherGamma_def (κ : ℝ) :
    bestFisherGamma κ = if 0 < κ then Real.toNNReal (-Real.log (bestFisherRho κ)) else 0 := by
  rw [bestFisherGamma]

/-- Real coercion of `bestFisherGamma κ` for `κ > 0`. -/
@[simp]
theorem coe_bestFisherGamma_of_pos {κ : ℝ} (hκ : 0 < κ) :
    (bestFisherGamma κ : ℝ) = -Real.log (bestFisherRho κ) := by
  rw [bestFisherGamma_def, ite_eq_left hκ, Real.coe_toNNReal]
  exact neg_nonneg.mpr (Real.log_nonpos (bestFisherRho_pos hκ).le (bestFisherRho_lt_one hκ).le)

/-- For `κ ≤ 0`, `bestFisherGamma κ` vanishes. -/
@[simp]
theorem bestFisherGamma_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) : bestFisherGamma κ = 0 := by
  rw [bestFisherGamma_def, ite_eq_right hκ.not_gt]

/-- For `κ > 0`, `bestFisherGamma κ` is strictly positive. -/
theorem bestFisherGamma_pos {κ : ℝ} (hκ : 0 < κ) : 0 < bestFisherGamma κ := by
  rw [← NNReal.coe_pos, coe_bestFisherGamma_of_pos hκ, neg_pos]
  exact Real.log_neg (bestFisherRho_pos hκ) (bestFisherRho_lt_one hκ)

/-- Exponential relation `exp(-bestFisherGamma κ) = bestFisherRho κ` for `κ > 0`. -/
theorem exp_neg_bestFisherGamma_of_pos {κ : ℝ} (hκ : 0 < κ) :
    Real.exp (-(bestFisherGamma κ : ℝ)) = bestFisherRho κ := by
  rw [coe_bestFisherGamma_of_pos hκ, neg_neg, Real.exp_log (bestFisherRho_pos hκ)]

private lemma angle_cos_coe (x : ℝ) :
    Real.Angle.cos (x : AddCircle (2 * Real.pi)) = Real.cos x := Real.Angle.cos_coe x

private lemma angle_cos_neg (θ : AddCircle (2 * Real.pi)) :
    Real.Angle.cos (-θ) = Real.Angle.cos θ := Real.Angle.cos_neg θ

/-- At `γ = bestFisherGamma κ`, `TauCeti`'s canonical wrapped Cauchy density takes the exact
Best–Fisher algebraic form `(1 - ρ²) / (2ρ (r - cos(θ - μ)))`. -/
theorem wrappedCauchyPDFReal_bestFisherGamma {κ : ℝ} (hκ : 0 < κ) (μ θ : ℝ) :
    wrappedCauchyPDFReal (μ : AddCircle (2 * Real.pi)) (bestFisherGamma κ)
        (θ : AddCircle (2 * Real.pi)) =
      (1 - bestFisherRho κ ^ 2) /
        (2 * bestFisherRho κ * (bestFisherR κ - Real.cos (θ - μ))) := by
  rw [wrappedCauchyPDFReal_apply, exp_neg_bestFisherGamma_of_pos hκ, ← AddCircle.coe_sub,
    angle_cos_coe, bestFisherR_def]
  field_simp [(bestFisherRho_pos hκ).ne']

private lemma wrappedCauchyPDFReal_zero_neg (γ : ℝ≥0) (θ : AddCircle (2 * Real.pi)) :
    wrappedCauchyPDFReal (0 : AddCircle (2 * Real.pi)) γ (-θ) =
      wrappedCauchyPDFReal (0 : AddCircle (2 * Real.pi)) γ θ := by
  simp only [wrappedCauchyPDFReal_apply, sub_zero, angle_cos_neg]

private lemma cauchyPDFReal_shift_bound {γ : ℝ≥0} (hγ : 0 < γ) (μ x₀ : ℝ) :
    ∃ u : ℤ → ℝ, Summable u ∧ ∀ k : ℤ, ∀ x ∈ Set.Icc (x₀ - 1) (x₀ + 1),
      ‖cauchyPDFReal μ γ (x + k • (2 * Real.pi))‖ ≤ u k := by
  let M : ℝ := |x₀ - μ| + 1
  let K : ℕ := Nat.ceil (M / Real.pi) + 1
  let u : ℤ → ℝ := fun k ↦
    (if k.natAbs < K then (Real.pi * γ)⁻¹ else 0) + (γ : ℝ) / (Real.pi ^ 3 * (k.natAbs : ℝ) ^ 2)
  have hnat : Summable fun n : ℕ ↦ (γ : ℝ) / (Real.pi ^ 3 * (n : ℝ) ^ 2) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left
      ((γ : ℝ) / Real.pi ^ 3)).congr fun n ↦ by ring
  have hint_tail : Summable fun k : ℤ ↦ (γ : ℝ) / (Real.pi ^ 3 * (k.natAbs : ℝ) ^ 2) :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, hnat.congr fun n ↦ by simp⟩
  have hint_fin : Summable fun k : ℤ ↦ if k.natAbs < K then (Real.pi * γ)⁻¹ else (0 : ℝ) := by
    refine summable_of_ne_finset_zero (s := Finset.Icc (-(K : ℤ)) K) fun k hk ↦ ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    simp [show ¬k.natAbs < K by omega]
  refine ⟨u, hint_fin.add hint_tail, fun k x hx ↦ ?_⟩
  have hx1 : |x - x₀| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hxM : |x - μ| ≤ M := by
    linarith [abs_add_le (x - x₀) (x₀ - μ), show |x - μ| = |(x - x₀) + (x₀ - μ)| by ring_nf]
  rw [Real.norm_of_nonneg (by rw [cauchyPDFReal_def]; positivity), cauchyPDFReal_def]
  by_cases hk : k.natAbs < K
  · have h1 : Real.pi⁻¹ * (γ : ℝ) * ((x + k • (2 * Real.pi) - μ) ^ 2 + (γ : ℝ) ^ 2)⁻¹ ≤
        (Real.pi * γ)⁻¹ := by
      have : (γ : ℝ) ^ 2 ≤ (x + k • (2 * Real.pi) - μ) ^ 2 + (γ : ℝ) ^ 2 :=
        le_add_of_nonneg_left (sq_nonneg _)
      calc
        Real.pi⁻¹ * (γ : ℝ) * ((x + k • (2 * Real.pi) - μ) ^ 2 + (γ : ℝ) ^ 2)⁻¹
            ≤ Real.pi⁻¹ * (γ : ℝ) * ((γ : ℝ) ^ 2)⁻¹ := by gcongr
        _ = (Real.pi * γ)⁻¹ := by field_simp [(NNReal.coe_pos.mpr hγ).ne', Real.pi_ne_zero]
    simpa [u, hk] using le_add_of_le_of_nonneg h1 (by positivity)
  · have hk_pos : (0 : ℝ) < k.natAbs := by
      exact_mod_cast lt_of_lt_of_le (Nat.succ_pos _) (not_lt.mp hk)
    have hM : M < Real.pi * k.natAbs := by
      have hK : (K : ℝ) ≤ k.natAbs := by exact_mod_cast not_lt.mp hk
      have hceil : M / Real.pi < K := by
        have := Nat.le_ceil (M / Real.pi); push_cast [K]; linarith
      calc
        M = Real.pi * (M / Real.pi) := by field_simp [Real.pi_ne_zero]
        _ < Real.pi * K := mul_lt_mul_of_pos_left hceil Real.pi_pos
        _ ≤ Real.pi * k.natAbs := mul_le_mul_of_nonneg_left hK Real.pi_pos.le
    have hdist : Real.pi * k.natAbs ≤ |x + k • (2 * Real.pi) - μ| := by
      have htri := abs_sub (x + k • (2 * Real.pi) - μ) (x - μ)
      rw [show (x + k • (2 * Real.pi) - μ) - (x - μ) = k • (2 * Real.pi) by ring, zsmul_eq_mul,
        abs_mul, abs_of_pos Real.two_pi_pos, ← Int.cast_abs, Int.abs_eq_natAbs,
        Int.cast_natCast] at htri
      rw [zsmul_eq_mul]; linarith
    have hpi_nn : 0 ≤ Real.pi * k.natAbs := mul_nonneg Real.pi_pos.le (Nat.cast_nonneg k.natAbs)
    have habs_nn : 0 ≤ |x + k • (2 * Real.pi) - μ| := abs_nonneg _
    have hsq : (Real.pi * k.natAbs) ^ 2 ≤ (x + k • (2 * Real.pi) - μ) ^ 2 := by
      rw [← sq_abs (x + k • (2 * Real.pi) - μ)]
      exact sq_le_sq' (by linarith) hdist
    have hden : Real.pi ^ 2 * (k.natAbs : ℝ) ^ 2 ≤
        (x + k • (2 * Real.pi) - μ) ^ 2 + (γ : ℝ) ^ 2 := by nlinarith [sq_nonneg (γ : ℝ)]
    have hbound : Real.pi⁻¹ * (γ : ℝ) * ((x + k • (2 * Real.pi) - μ) ^ 2 + (γ : ℝ) ^ 2)⁻¹ ≤
        (γ : ℝ) / (Real.pi ^ 3 * (k.natAbs : ℝ) ^ 2) := by
      calc
        Real.pi⁻¹ * (γ : ℝ) * ((x + k • (2 * Real.pi) - μ) ^ 2 + (γ : ℝ) ^ 2)⁻¹
            ≤ Real.pi⁻¹ * (γ : ℝ) * (Real.pi ^ 2 * (k.natAbs : ℝ) ^ 2)⁻¹ := by gcongr
        _ = (γ : ℝ) / (Real.pi ^ 3 * (k.natAbs : ℝ) ^ 2) := by
            field_simp [Real.pi_ne_zero, hk_pos.ne']
    simpa [u, hk] using le_add_of_nonneg_of_le
      (show 0 ≤ (if k.natAbs < K then (Real.pi * γ)⁻¹ else (0 : ℝ)) by positivity) hbound

/-- Infinite-series Poisson kernel representation matching
`TauCeti.Probability.wrappedCauchyPDFReal`. -/
theorem wrappedCauchyPDFReal_div_two_pi_eq_tsum {γ : ℝ≥0} (hγ : 0 < γ) (μ θ : ℝ) :
    wrappedCauchyPDFReal (μ : AddCircle (2 * Real.pi)) γ (θ : AddCircle (2 * Real.pi)) /
        (2 * Real.pi) =
      ∑' k : ℤ, (γ : ℝ) / (Real.pi * ((γ : ℝ) ^ 2 + (θ - μ + 2 * Real.pi * k) ^ 2)) := by
  let p : AddCircle (2 * Real.pi) → ℝ := QuotientAddGroup.automorphize (cauchyPDFReal μ γ)
  let q : AddCircle (2 * Real.pi) → ℝ := fun z ↦
    wrappedCauchyPDFReal (μ : AddCircle (2 * Real.pi)) γ z / (2 * Real.pi)
  have hsum :
      ∀ x : ℝ, Summable fun k : ℤ ↦ cauchyPDFReal μ γ (x + k • (2 * Real.pi)) := fun x ↦ by
    obtain ⟨u, hu, hle⟩ := cauchyPDFReal_shift_bound hγ μ x
    exact .of_norm_bounded hu fun k ↦ hle k x ⟨by linarith, by linarith⟩
  have hp_cont : Continuous p := by
    rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (2 * Real.pi))).continuous_iff,
      show p ∘ QuotientAddGroup.mk =
          fun x : ℝ ↦ ∑' k : ℤ, cauchyPDFReal μ γ (x + k • (2 * Real.pi)) from
        funext fun x ↦ AddCircle.automorphize_coe (cauchyPDFReal μ γ) x,
      continuous_iff_continuousAt]
    intro x₀
    obtain ⟨u, hu, hle⟩ := cauchyPDFReal_shift_bound hγ μ x₀
    refine (continuousOn_tsum (u := u) (fun k ↦ ?_) hu hle).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))
    simp_rw [cauchyPDFReal_def]
    exact (continuous_const.mul ((by fun_prop : Continuous fun x : ℝ ↦
      (x + k • (2 * Real.pi) - μ) ^ 2 + (γ : ℝ) ^ 2).inv₀ fun _ ↦ by
      positivity)).continuousOn
  have hp0 : 0 ≤ p := fun z ↦ by
    induction z using QuotientAddGroup.induction_on with | H x => ?_
    dsimp [p]; rw [AddCircle.automorphize_coe]
    exact tsum_nonneg fun k ↦ by rw [cauchyPDFReal_def]; positivity
  have hmeas_p :
      (volume : Measure (AddCircle (2 * Real.pi))).withDensity (fun z ↦ ENNReal.ofReal (p z)) =
        wrappedCauchyMeasure (μ : AddCircle (2 * Real.pi)) γ := by
    have hauto : (fun z : AddCircle (2 * Real.pi) ↦ ENNReal.ofReal (p z)) =
        QuotientAddGroup.automorphize (cauchyPDF μ γ) := by
      funext z; induction z using QuotientAddGroup.induction_on with | H x => ?_
      dsimp [p]
      rw [AddCircle.automorphize_coe, AddCircle.automorphize_coe,
        ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by rw [cauchyPDFReal_def]; positivity) (hsum x)]
      exact tsum_congr fun k ↦ (cauchyPDF_def μ γ _).symm
    rw [hauto, ← AddCircle.map_coe_withDensity (measurable_cauchyPDF μ γ),
      ← cauchyMeasure_of_scale_ne_zero μ hγ.ne', ← wrappedCauchyMeasure_coe]
  have hmeas_q :
      (volume : Measure (AddCircle (2 * Real.pi))).withDensity (fun z ↦ ENNReal.ofReal (q z)) =
        wrappedCauchyMeasure (μ : AddCircle (2 * Real.pi)) γ := by
    rw [wrappedCauchyMeasure_eq_withDensity _ hγ, AddCircle.volume_eq_smul_haarAddCircle,
      withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1; funext z
    simp only [q, wrappedCauchyPDF_apply, Pi.smul_apply, smul_eq_mul,
      ← ENNReal.ofReal_mul Real.two_pi_pos.le]
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
  have h_openpos : (volume : Measure (AddCircle (2 * Real.pi))).IsOpenPosMeasure := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact Measure.isOpenPosMeasure_smul AddCircle.haarAddCircle
      (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  have hpq := continuous_eq_of_withDensity_ofReal_eq hp_cont
    ((continuous_wrappedCauchyPDFReal _ _).div_const _) hp0
    (fun z ↦ div_nonneg (wrappedCauchyPDFReal_nonneg _ _ z) Real.two_pi_pos.le)
    (hmeas_p.trans hmeas_q.symm)
  have hval := congrArg
    (fun f : AddCircle (2 * Real.pi) → ℝ ↦ f (θ : AddCircle (2 * Real.pi))) hpq
  dsimp [p, q] at hval
  rw [AddCircle.automorphize_coe] at hval
  rw [← hval]
  refine tsum_congr fun k ↦ ?_
  rw [cauchyPDFReal_def, zsmul_eq_mul,
    show (θ + (k : ℝ) * (2 * Real.pi) - μ) ^ 2 = (θ - μ + 2 * Real.pi * k) ^ 2 by ring]
  field_simp [Real.pi_ne_zero]; ring

end WrappedCauchyScale

/-! ### Best–Fisher envelope factorization and log/squeeze acceptance (`alg:rejAccCauchy`) -/

section EnvelopeFactorization

/-- Constant envelope factor `M(κ) = 2ρ exp(κr - 1) / ((1 - ρ²) κ I₀(κ))` in Best–Fisher
rejection sampling. -/
def bestFisherEnvelopeConst (κ : ℝ) : ℝ :=
  2 * bestFisherRho κ * Real.exp (κ * bestFisherR κ - 1) /
    ((1 - bestFisherRho κ ^ 2) * κ * Real.besselI 0 κ)

/-- Unfolding equation for `bestFisherEnvelopeConst`. -/
theorem bestFisherEnvelopeConst_def (κ : ℝ) :
    bestFisherEnvelopeConst κ =
      2 * bestFisherRho κ * Real.exp (κ * bestFisherR κ - 1) /
        ((1 - bestFisherRho κ ^ 2) * κ * Real.besselI 0 κ) := by
  rw [bestFisherEnvelopeConst]

/-- Positivity of `bestFisherEnvelopeConst κ` for `κ > 0`. -/
theorem bestFisherEnvelopeConst_pos {κ : ℝ} (hκ : 0 < κ) : 0 < bestFisherEnvelopeConst κ := by
  have hρ0 := bestFisherRho_pos hκ
  have hρ1 := bestFisherRho_lt_one hκ
  have h1ρ : 0 < 1 - bestFisherRho κ ^ 2 := by nlinarith
  have hI0 := Real.besselI_zero_left_pos κ
  rw [bestFisherEnvelopeConst_def]; positivity

/-- Acceptance auxiliary scalar `c(κ, θ) = κ (r - cos θ)` for wrapped-Cauchy rejection sampling.
-/
def bestFisherC (κ θ : ℝ) : ℝ := κ * (bestFisherR κ - Real.cos θ)

/-- Unfolding equation for `bestFisherC`. -/
theorem bestFisherC_def (κ θ : ℝ) : bestFisherC κ θ = κ * (bestFisherR κ - Real.cos θ) := by
  rw [bestFisherC]

/-- Symmetry of `bestFisherC` under angle negation. -/
@[simp]
theorem bestFisherC_neg (κ θ : ℝ) : bestFisherC κ (-θ) = bestFisherC κ θ := by
  simp [bestFisherC_def, Real.cos_neg]

/-- For `κ > 0`, `bestFisherC κ θ` is strictly positive for all real angles `θ`. -/
theorem bestFisherC_pos {κ : ℝ} (hκ : 0 < κ) (θ : ℝ) : 0 < bestFisherC κ θ := by
  rw [bestFisherC_def]
  exact mul_pos hκ (sub_pos.mpr ((Real.cos_le_one θ).trans_lt (one_lt_bestFisherR hκ)))

/-- Exact factorization of the von Mises density as envelope constant times acceptance ratio times
the Best–Fisher wrapped Cauchy density. -/
theorem vonMisesPDFReal_eq_bestFisher_accept_mul_wrappedCauchy {κ : ℝ} (hκ : 0 < κ) (μ θ : ℝ) :
    vonMisesPDFReal (μ : AddCircle (2 * Real.pi)) κ (θ : AddCircle (2 * Real.pi)) =
      bestFisherEnvelopeConst κ *
        (bestFisherC κ (θ - μ) * Real.exp (1 - bestFisherC κ (θ - μ))) *
        wrappedCauchyPDFReal (μ : AddCircle (2 * Real.pi)) (bestFisherGamma κ)
          (θ : AddCircle (2 * Real.pi)) := by
  rw [vonMisesPDFReal_coe_coe, wrappedCauchyPDFReal_bestFisherGamma hκ μ θ,
    bestFisherEnvelopeConst_def, bestFisherC_def]
  have hρ0 := (bestFisherRho_pos hκ).ne'
  have h1ρ : 1 - bestFisherRho κ ^ 2 ≠ 0 := by
    have := bestFisherRho_pos hκ; have := bestFisherRho_lt_one hκ; nlinarith
  have hrc : bestFisherR κ - Real.cos (θ - μ) ≠ 0 :=
    (sub_pos.mpr ((Real.cos_le_one _).trans_lt (one_lt_bestFisherR hκ))).ne'
  have hI0 := (Real.besselI_zero_left_pos κ).ne'
  have hexp :
      Real.exp (κ * bestFisherR κ - 1) * Real.exp (1 - κ * (bestFisherR κ - Real.cos (θ - μ))) =
        Real.exp (κ * Real.cos (θ - μ)) := by rw [← Real.exp_add]; congr 1; ring
  calc
    Real.exp (κ * Real.cos (θ - μ)) / Real.besselI 0 κ
        = (Real.exp (κ * bestFisherR κ - 1) *
            Real.exp (1 - κ * (bestFisherR κ - Real.cos (θ - μ)))) / Real.besselI 0 κ := by
          rw [hexp]
    _ = _ := by field_simp [hρ0, h1ρ, hrc, hI0, hκ.ne']

/-- Global wrapped-Cauchy envelope inequality for the von Mises density on `AddCircle (2π)`. -/
theorem vonMisesPDFReal_le_bestFisherEnvelope {κ : ℝ} (hκ : 0 < κ)
    (m θ : AddCircle (2 * Real.pi)) :
    vonMisesPDFReal m κ θ ≤
      bestFisherEnvelopeConst κ * wrappedCauchyPDFReal m (bestFisherGamma κ) θ := by
  induction m using QuotientAddGroup.induction_on with | H μ => ?_
  induction θ using QuotientAddGroup.induction_on with | H x => ?_
  rw [vonMisesPDFReal_eq_bestFisher_accept_mul_wrappedCauchy hκ μ x]
  simpa only [mul_one] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (bestFisher_acceptance_ratio_le_one (bestFisherC κ (x - μ)))
      (bestFisherEnvelopeConst_pos hκ).le)
    (wrappedCauchyPDFReal_nonneg (μ : AddCircle (2 * Real.pi)) (bestFisherGamma κ)
      (x : AddCircle (2 * Real.pi)))

/-- Equivalence between the strict log-acceptance test `0 < log(c / u₂) + 1 - c` and
`u₂ < c exp(1 - c)`. -/
theorem bestFisher_log_accept_iff {c u₂ : ℝ} (hc : 0 < c) (hu₂ : 0 < u₂) :
    0 < Real.log (c / u₂) + 1 - c ↔ u₂ < c * Real.exp (1 - c) := by
  rw [sub_pos, ← sub_lt_iff_lt_add, Real.lt_log_iff_exp_lt (div_pos hc hu₂),
    lt_div_iff₀ hu₂, mul_comm, ← lt_div_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg,
    neg_sub]

/-- Non-strict equivalence between `0 ≤ log(c / u₂) + 1 - c` and `u₂ ≤ c exp(1 - c)`. -/
theorem bestFisher_log_accept_nonneg_iff {c u₂ : ℝ} (hc : 0 < c) (hu₂ : 0 < u₂) :
    0 ≤ Real.log (c / u₂) + 1 - c ↔ u₂ ≤ c * Real.exp (1 - c) := by
  rw [sub_nonneg, ← sub_le_iff_le_add, Real.le_log_iff_exp_le (div_pos hc hu₂),
    le_div_iff₀ hu₂, mul_comm, ← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg,
    neg_sub]

/-- Soundness of the quadratic squeeze bound: `u₂ < c (2 - c)` implies exact acceptance
`u₂ < c exp(1 - c)`. -/
theorem bestFisher_squeeze_implies_accept {c u₂ : ℝ} (hc : 0 < c) (hu₂ : 0 < u₂)
    (hlt : u₂ < c * (2 - c)) : u₂ < c * Real.exp (1 - c) :=
  (bestFisher_log_accept_iff hc hu₂).mp (bestFisher_squeeze_ineq hc hu₂ hlt)

end EnvelopeFactorization

/-! ### Proposal pushforward law (`alg:rejAccCauchy` Steps 2 and 5) -/

section ProposalPushforward

/-- Pushing `uniformMeasure 0 1` forward along `u₃ ↦ sgn(u₃ - 1/2)` yields `rademacherMeasure`.
-/
theorem map_sign_sub_half_uniformMeasure :
    (uniformMeasure 0 1).map (fun u₃ : ℝ ↦ Real.sign (u₃ - 1 / 2)) = rademacherMeasure := by
  have hae : (fun u₃ : ℝ ↦ Real.sign (u₃ - 1 / 2)) =ᵐ[volume.restrict (Set.Ioo 0 1)]
      rademacherMeasure.quantile := by
    have hnot : ∀ᵐ u₃ ∂volume.restrict (Set.Ioo (0 : ℝ) 1), u₃ ≠ 1 / 2 := by
      rw [ae_iff, show {a : ℝ | ¬a ≠ 1 / 2} = {(1 / 2 : ℝ)} by ext; simp,
        Measure.restrict_apply' measurableSet_Ioo]
      exact measure_mono_null Set.inter_subset_left (measure_singleton _)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hnot] with u₃ hu₃ hne
    rw [quantile_rademacherMeasure hu₃]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ite_eq_left hlt.le, Real.sign_of_neg (sub_neg.mpr hlt)]
    · rw [ite_eq_right hgt.not_ge, Real.sign_of_pos (sub_pos.mpr hgt)]
  rw [uniformMeasure_eq_smul]
  norm_num only [sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.map_congr hae]
  exact Measure.map_quantile_volume_Ioo rademacherMeasure

/-- Best–Fisher wrapped-Cauchy proposal angle transform
`θ(s, u₁) = s arccos((1 + r cos(π u₁)) / (r + cos(π u₁)))`. -/
def bestFisherProposalAngle (κ s u₁ : ℝ) : ℝ :=
  s * Real.arccos
    ((1 + bestFisherR κ * Real.cos (Real.pi * u₁)) / (bestFisherR κ + Real.cos (Real.pi * u₁)))

/-- Unfolding equation for `bestFisherProposalAngle`. -/
theorem bestFisherProposalAngle_def (κ s u₁ : ℝ) :
    bestFisherProposalAngle κ s u₁ =
      s * Real.arccos
        ((1 + bestFisherR κ * Real.cos (Real.pi * u₁)) /
          (bestFisherR κ + Real.cos (Real.pi * u₁))) := by
  rw [bestFisherProposalAngle]

/-- Negation symmetry of `bestFisherProposalAngle` in the sign parameter `s`. -/
@[simp]
theorem bestFisherProposalAngle_neg (κ s u₁ : ℝ) :
    bestFisherProposalAngle κ (-s) u₁ = -bestFisherProposalAngle κ s u₁ := by
  simp [bestFisherProposalAngle_def]

/-- Factorization of `bestFisherProposalAngle` as `s * bestFisherProposalAngle κ 1 u₁`. -/
theorem bestFisherProposalAngle_eq_mul_one (κ s u₁ : ℝ) :
    bestFisherProposalAngle κ s u₁ = s * bestFisherProposalAngle κ 1 u₁ := by
  simp [bestFisherProposalAngle_def]

/-- Cosine of the Best–Fisher proposal angle equals the auxiliary ratio `f = (1 + r z)/(r + z)`
for `s ∈ {-1, 1}`. -/
theorem cos_bestFisherProposalAngle {κ : ℝ} (hκ : 0 < κ) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (u₁ : ℝ) :
    Real.cos (bestFisherProposalAngle κ s u₁) =
      (1 + bestFisherR κ * Real.cos (Real.pi * u₁)) /
        (bestFisherR κ + Real.cos (Real.pi * u₁)) := by
  have hf := bestFisher_f_mem_Icc (one_lt_bestFisherR hκ)
    ⟨Real.neg_one_le_cos (Real.pi * u₁), Real.cos_le_one _⟩
  rw [bestFisherProposalAngle_def]
  rcases hs with rfl | rfl
  · simp [Real.cos_arccos hf.1 hf.2]
  · simp [Real.cos_neg, Real.cos_arccos hf.1 hf.2]

/-- Evaluating `bestFisherC` at `bestFisherProposalAngle` recovers the rational cosine expression in
`cos(π u₁)`. -/
theorem bestFisherC_proposalAngle {κ : ℝ} (hκ : 0 < κ) {s : ℝ} (hs : s = 1 ∨ s = -1) (u₁ : ℝ) :
    bestFisherC κ (bestFisherProposalAngle κ s u₁) =
      κ * (bestFisherR κ -
        (1 + bestFisherR κ * Real.cos (Real.pi * u₁)) /
          (bestFisherR κ + Real.cos (Real.pi * u₁))) := by
  rw [bestFisherC_def, cos_bestFisherProposalAngle hκ hs u₁]

private lemma cos_mem_Ioo_of_mem_Ioo_zero_pi {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    Real.cos x ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨by simpa [Real.cos_pi] using
    Real.strictAntiOn_cos ⟨hx.1.le, hx.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hx.2,
   by simpa [Real.cos_zero] using
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1⟩

private lemma mobius_mem_Ioo {r z : ℝ} (hr : 1 < r) (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    (1 + r * z) / (r + z) ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hden : 0 < r + z := by linarith [hz.1]
  exact ⟨(lt_div_iff₀ hden).mpr (by nlinarith [hz.1]),
    (div_lt_iff₀ hden).mpr (by nlinarith [hz.2])⟩

private lemma bestFisherProposalAngle_one_image_Ioo {κ : ℝ} (hκ : 0 < κ) :
    (fun u₁ : ℝ ↦ bestFisherProposalAngle κ 1 u₁) '' Set.Ioo 0 1 = Set.Ioo 0 Real.pi := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u₁, hu₁, rfl⟩
    have hf := mobius_mem_Ioo (one_lt_bestFisherR hκ) (cos_mem_Ioo_of_mem_Ioo_zero_pi
      ⟨mul_pos Real.pi_pos hu₁.1, by nlinarith [Real.pi_pos, hu₁.2]⟩)
    dsimp only; rw [bestFisherProposalAngle_def, one_mul]
    exact ⟨Real.arccos_pos.mpr hf.2, Real.arccos_lt_pi.mpr hf.1⟩
  · intro θ hθ
    have hr := one_lt_bestFisherR hκ
    have hcos := cos_mem_Ioo_of_mem_Ioo_zero_pi hθ
    have hden : 0 < bestFisherR κ - Real.cos θ := by linarith [hcos.2]
    let w : ℝ := (bestFisherR κ * Real.cos θ - 1) / (bestFisherR κ - Real.cos θ)
    have hw_gt : -1 < w := by dsimp [w]; rw [lt_div_iff₀ hden]; nlinarith [hcos.1]
    have hw_lt : w < 1 := by dsimp [w]; rw [div_lt_iff₀ hden]; nlinarith [hcos.2]
    refine ⟨Real.arccos w / Real.pi, ⟨div_pos (Real.arccos_pos.mpr hw_lt) Real.pi_pos,
      (div_lt_one Real.pi_pos).mpr (Real.arccos_lt_pi.mpr hw_gt)⟩, ?_⟩
    have hcos_u : Real.cos (Real.pi * (Real.arccos w / Real.pi)) = w := by
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos hw_gt.le hw_lt.le]
    have hf_eq : (1 + bestFisherR κ * w) / (bestFisherR κ + w) = Real.cos θ := by
      have hden_w : bestFisherR κ + w ≠ 0 := by linarith
      dsimp [w] at hden_w ⊢
      rw [div_eq_iff hden_w]; field_simp [hden.ne']; ring
    dsimp only
    rw [bestFisherProposalAngle_def, one_mul, hcos_u, hf_eq, Real.arccos_cos hθ.1.le hθ.2.le]

private lemma bestFisherProposalAngle_one_injOn {κ : ℝ} (hκ : 0 < κ) :
    Set.InjOn (fun u₁ : ℝ ↦ bestFisherProposalAngle κ 1 u₁) (Set.Ioo 0 1) := by
  intro u₁ hu₁ u₂ hu₂ heq
  have hcos_eq := congrArg Real.cos heq
  dsimp only at hcos_eq
  rw [cos_bestFisherProposalAngle hκ (Or.inl rfl) u₁,
    cos_bestFisherProposalAngle hκ (Or.inl rfl) u₂] at hcos_eq
  have hr := one_lt_bestFisherR hκ
  have hden₁ : bestFisherR κ + Real.cos (Real.pi * u₁) ≠ 0 := by
    linarith [Real.neg_one_le_cos (Real.pi * u₁)]
  have hden₂ : bestFisherR κ + Real.cos (Real.pi * u₂) ≠ 0 := by
    linarith [Real.neg_one_le_cos (Real.pi * u₂)]
  rw [div_eq_div_iff hden₁ hden₂] at hcos_eq
  have hdiff : (bestFisherR κ ^ 2 - 1) *
      (Real.cos (Real.pi * u₁) - Real.cos (Real.pi * u₂)) = 0 := by linarith
  have hcos_pi : Real.cos (Real.pi * u₁) = Real.cos (Real.pi * u₂) := by
    rcases mul_eq_zero.mp hdiff with h0 | h0 <;> nlinarith
  exact mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos
    ⟨(mul_pos Real.pi_pos hu₁.1).le, by nlinarith [Real.pi_pos, hu₁.2]⟩
    ⟨(mul_pos Real.pi_pos hu₂.1).le, by nlinarith [Real.pi_pos, hu₂.2]⟩ hcos_pi)

private lemma hasDerivAt_bestFisherProposalAngle_one {κ : ℝ} (hκ : 0 < κ) {u₁ : ℝ}
    (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u : ℝ ↦ bestFisherProposalAngle κ 1 u)
      (Real.pi * Real.sqrt (bestFisherR κ ^ 2 - 1) /
        (bestFisherR κ + Real.cos (Real.pi * u₁))) u₁ := by
  let r : ℝ := bestFisherR κ
  have hr := one_lt_bestFisherR hκ
  have hr2 : 0 < r ^ 2 - 1 := by nlinarith
  have hpi_u : Real.pi * u₁ ∈ Set.Ioo 0 Real.pi :=
    ⟨mul_pos Real.pi_pos hu₁.1, by nlinarith [Real.pi_pos, hu₁.2]⟩
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hpi_u.1 hpi_u.2
  have hcos := cos_mem_Ioo_of_mem_Ioo_zero_pi hpi_u
  have hden : 0 < r + Real.cos (Real.pi * u₁) := by linarith [hcos.1]
  let f : ℝ → ℝ := fun z ↦ (1 + r * z) / (r + z)
  have hf := mobius_mem_Ioo hr hcos
  have hcos_deriv : HasDerivAt (fun u : ℝ ↦ Real.cos (Real.pi * u))
      (-Real.sin (Real.pi * u₁) * Real.pi) u₁ := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_cos (Real.pi * u₁)).comp u₁ ((hasDerivAt_id' u₁).const_mul Real.pi)
  have hf_deriv : HasDerivAt f ((r ^ 2 - 1) / (r + Real.cos (Real.pi * u₁)) ^ 2)
      (Real.cos (Real.pi * u₁)) := by
    have hnum : HasDerivAt (fun z : ℝ ↦ 1 + r * z) r (Real.cos (Real.pi * u₁)) := by
      simpa using ((hasDerivAt_id' (Real.cos (Real.pi * u₁))).const_mul r).const_add 1
    have hden_d : HasDerivAt (fun z : ℝ ↦ r + z) 1 (Real.cos (Real.pi * u₁)) := by
      simpa using (hasDerivAt_id' (Real.cos (Real.pi * u₁))).const_add r
    exact (hnum.div hden_d hden.ne').congr_deriv (by ring)
  have harccos_deriv : HasDerivAt (fun u : ℝ ↦ Real.arccos (f (Real.cos (Real.pi * u))))
      (-(1 / Real.sqrt (1 - f (Real.cos (Real.pi * u₁)) ^ 2)) *
        ((r ^ 2 - 1) / (r + Real.cos (Real.pi * u₁)) ^ 2 *
          (-Real.sin (Real.pi * u₁) * Real.pi))) u₁ := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_arccos hf.1.ne' hf.2.ne).comp u₁ (hf_deriv.comp u₁ hcos_deriv)
  have hsq_r : Real.sqrt (r ^ 2 - 1) ^ 2 = r ^ 2 - 1 := Real.sq_sqrt hr2.le
  have h1f : 1 - f (Real.cos (Real.pi * u₁)) ^ 2 =
      ((Real.sqrt (r ^ 2 - 1) * Real.sin (Real.pi * u₁)) /
        (r + Real.cos (Real.pi * u₁))) ^ 2 := by
    have hsin2 : Real.sin (Real.pi * u₁) ^ 2 = 1 - Real.cos (Real.pi * u₁) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi * u₁)]
    dsimp [f]; field_simp [hden.ne']; rw [hsq_r, hsin2]; ring
  have hsqrt_f : Real.sqrt (1 - f (Real.cos (Real.pi * u₁)) ^ 2) =
      Real.sqrt (r ^ 2 - 1) * Real.sin (Real.pi * u₁) / (r + Real.cos (Real.pi * u₁)) := by
    rw [h1f, Real.sqrt_sq (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hsin_pos.le) hden.le)]
  have hval : -(1 / Real.sqrt (1 - f (Real.cos (Real.pi * u₁)) ^ 2)) *
        ((r ^ 2 - 1) / (r + Real.cos (Real.pi * u₁)) ^ 2 * (-Real.sin (Real.pi * u₁) * Real.pi)) =
      Real.pi * Real.sqrt (r ^ 2 - 1) / (r + Real.cos (Real.pi * u₁)) := by
    rw [hsqrt_f]
    field_simp [(Real.sqrt_pos.mpr hr2).ne', hsin_pos.ne', hden.ne']
    nlinarith [hsq_r]
  rw [show (fun u : ℝ ↦ bestFisherProposalAngle κ 1 u) =
      fun u : ℝ ↦ Real.arccos (f (Real.cos (Real.pi * u))) from
    funext fun u ↦ by simp [bestFisherProposalAngle_def, f, r]]
  exact harccos_deriv.congr_deriv hval

private lemma sqrt_bestFisherR_sq_sub_one {κ : ℝ} (hκ : 0 < κ) :
    Real.sqrt (bestFisherR κ ^ 2 - 1) = (1 - bestFisherRho κ ^ 2) / (2 * bestFisherRho κ) := by
  have hρ0 := bestFisherRho_pos hκ
  have hρ1 := bestFisherRho_lt_one hκ
  have hnum : 0 ≤ 1 - bestFisherRho κ ^ 2 := by nlinarith
  rw [show bestFisherR κ ^ 2 - 1 = ((1 - bestFisherRho κ ^ 2) / (2 * bestFisherRho κ)) ^ 2 by
      rw [bestFisherR_def]; field_simp [hρ0.ne']; ring,
    Real.sqrt_sq (div_nonneg hnum (by positivity))]

private lemma map_bestFisherProposalAngle_one_uniformMeasure {κ : ℝ} (hκ : 0 < κ) :
    (uniformMeasure 0 1).map (fun u₁ : ℝ ↦ bestFisherProposalAngle κ 1 u₁) =
      (volume.restrict (Set.Ioo 0 Real.pi)).withDensity fun θ : ℝ ↦
        ENNReal.ofReal (wrappedCauchyPDFReal (0 : AddCircle (2 * Real.pi))
          (bestFisherGamma κ) (θ : AddCircle (2 * Real.pi)) / Real.pi) := by
  let φ : ℝ → ℝ := fun u₁ ↦ bestFisherProposalAngle κ 1 u₁
  let φ' : ℝ → ℝ := fun u₁ ↦
    Real.pi * Real.sqrt (bestFisherR κ ^ 2 - 1) / (bestFisherR κ + Real.cos (Real.pi * u₁))
  let f : ℝ → ℝ≥0∞ := fun θ ↦
    ENNReal.ofReal (wrappedCauchyPDFReal (0 : AddCircle (2 * Real.pi))
      (bestFisherGamma κ) (θ : AddCircle (2 * Real.pi)) / Real.pi)
  have hu_eq : uniformMeasure 0 1 =
      (volume.restrict (Set.Ioo 0 1)).withDensity fun u₁ ↦ ENNReal.ofReal |φ' u₁| * f (φ u₁) := by
    rw [uniformMeasure_eq_smul]
    norm_num only [sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have h1 : (1 : ℝ → ℝ≥0∞) =ᵐ[volume.restrict (Set.Ioo 0 1)]
        fun u₁ ↦ ENNReal.ofReal |φ' u₁| * f (φ u₁) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u₁ hu₁
      have hr := one_lt_bestFisherR hκ
      have hden : 0 < bestFisherR κ + Real.cos (Real.pi * u₁) := by
        linarith [Real.neg_one_le_cos (Real.pi * u₁)]
      have hφ'_pos : 0 < φ' u₁ := by
        dsimp [φ']; exact div_pos (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by nlinarith))) hden
      have hwc := wrappedCauchyPDFReal_bestFisherGamma hκ 0 (φ u₁)
      simp only [sub_zero, AddCircle.coe_zero] at hwc
      have hprod : φ' u₁ * (wrappedCauchyPDFReal (0 : AddCircle (2 * Real.pi))
          (bestFisherGamma κ) ((φ u₁ : ℝ) : AddCircle (2 * Real.pi)) / Real.pi) = 1 := by
        rw [hwc, cos_bestFisherProposalAngle hκ (Or.inl rfl) u₁]
        have hdiff : bestFisherR κ -
            (1 + bestFisherR κ * Real.cos (Real.pi * u₁)) /
              (bestFisherR κ + Real.cos (Real.pi * u₁)) =
            (bestFisherR κ ^ 2 - 1) / (bestFisherR κ + Real.cos (Real.pi * u₁)) := by
          field_simp [hden.ne']; ring
        have hρ0 := (bestFisherRho_pos hκ).ne'
        have h1ρ : 1 - bestFisherRho κ ^ 2 ≠ 0 := by
          have := bestFisherRho_pos hκ; have := bestFisherRho_lt_one hκ; nlinarith
        dsimp [φ']
        rw [sqrt_bestFisherR_sq_sub_one hκ, hdiff,
          show bestFisherR κ ^ 2 - 1 = ((1 - bestFisherRho κ ^ 2) / (2 * bestFisherRho κ)) ^ 2 by
            rw [bestFisherR_def]; field_simp [hρ0]; ring]
        field_simp [hρ0, h1ρ, hden.ne', Real.pi_ne_zero]
      dsimp [f]
      rw [abs_of_pos hφ'_pos, ← ENNReal.ofReal_mul hφ'_pos.le, hprod, ENNReal.ofReal_one]
    conv_lhs => rw [← withDensity_one (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))]
    exact withDensity_congr_ae h1
  rw [hu_eq, TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul measurableSet_Ioo
    (fun u₁ hu₁ ↦ (hasDerivAt_bestFisherProposalAngle_one hκ hu₁).hasDerivWithinAt)
    (bestFisherProposalAngle_one_injOn hκ), bestFisherProposalAngle_one_image_Ioo hκ]

/-- Pushing forward `(rademacherMeasure).prod (uniformMeasure 0 1)` by `bestFisherProposalAngle κ`
yields `wrappedCauchyAngleMeasure 0 (bestFisherGamma κ)`. -/
theorem map_bestFisherProposalAngle_eq_wrappedCauchyAngleMeasure {κ : ℝ} (hκ : 0 < κ) :
    (rademacherMeasure.prod (uniformMeasure 0 1)).map
        (fun p : ℝ × ℝ ↦ bestFisherProposalAngle κ p.1 p.2) =
      wrappedCauchyAngleMeasure 0 (bestFisherGamma κ) := by
  let ν : Measure ℝ :=
    (uniformMeasure 0 1).map (fun u₁ : ℝ ↦ bestFisherProposalAngle κ 1 u₁)
  have hmeas_prop : Measurable (fun u₁ : ℝ ↦ bestFisherProposalAngle κ 1 u₁) := by
    rw [show (fun u₁ : ℝ ↦ bestFisherProposalAngle κ 1 u₁) = fun u₁ ↦ 1 * Real.arccos
        ((1 + bestFisherR κ * Real.cos (Real.pi * u₁)) /
          (bestFisherR κ + Real.cos (Real.pi * u₁))) from
      funext fun u₁ ↦ bestFisherProposalAngle_def κ 1 u₁]
    fun_prop
  have hfactor :
      (rademacherMeasure.prod (uniformMeasure 0 1)).map
          (fun p : ℝ × ℝ ↦ bestFisherProposalAngle κ p.1 p.2) =
        (rademacherMeasure.prod ν).map (fun q : ℝ × ℝ ↦ q.1 * q.2) := by
    dsimp [ν]
    rw [show (fun p : ℝ × ℝ ↦ bestFisherProposalAngle κ p.1 p.2) =
        (fun q : ℝ × ℝ ↦ q.1 * q.2) ∘ Prod.map id (fun u₁ ↦ bestFisherProposalAngle κ 1 u₁)
      from funext fun p ↦ bestFisherProposalAngle_eq_mul_one κ p.1 p.2,
      ← Measure.map_map (by fun_prop : Measurable fun q : ℝ × ℝ ↦ q.1 * q.2)
        (measurable_id.prodMap hmeas_prop),
      ← Measure.map_prod_map _ _ measurable_id hmeas_prop, Measure.map_id]
  rw [hfactor]
  let w : ℝ → ℝ≥0∞ := fun θ ↦
    ENNReal.ofReal (wrappedCauchyPDFReal (0 : AddCircle (2 * Real.pi))
      (bestFisherGamma κ) (θ : AddCircle (2 * Real.pi)) / (2 * Real.pi))
  have hw_meas : Measurable w :=
    (((continuous_wrappedCauchyPDFReal _ _).comp
      (AddCircle.continuous_mk' _)).measurable.div_const _).ennreal_ofReal
  have hν_eq : ν = (volume.restrict (Set.Ioo 0 Real.pi)).withDensity (fun θ ↦ 2 * w θ) := by
    dsimp [ν]; rw [map_bestFisherProposalAngle_one_uniformMeasure hκ]
    congr 1; funext θ; dsimp [w]
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    congr 1; field_simp [Real.pi_ne_zero]
  have hν_neg : ν.map (fun θ : ℝ ↦ -θ) =
      (volume.restrict (Set.Ioo (-Real.pi) 0)).withDensity (fun θ ↦ 2 * w θ) := by
    rw [hν_eq, show (fun θ : ℝ ↦ -θ) = (MeasurableEquiv.neg ℝ : ℝ → ℝ) from rfl,
      MeasurableEquiv.map_withDensity]
    have himg : Neg.neg ⁻¹' Set.Ioo (-Real.pi) 0 = Set.Ioo (0 : ℝ) Real.pi := by
      ext x; simp [Set.mem_Ioo]
    have hmap_vol : (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).map (MeasurableEquiv.neg ℝ) =
        volume.restrict (Set.Ioo (-Real.pi) 0) := by
      change (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).map Neg.neg = _
      rw [← himg, ← Measure.restrict_map measurable_neg measurableSet_Ioo,
        (Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq]
    rw [hmap_vol]; congr 1; funext θ
    change 2 * ENNReal.ofReal (wrappedCauchyPDFReal (0 : AddCircle (2 * Real.pi))
      (bestFisherGamma κ) ((-θ : ℝ) : AddCircle (2 * Real.pi)) / (2 * Real.pi)) = _
    rw [AddCircle.coe_neg (2 * Real.pi), wrappedCauchyPDFReal_zero_neg]
  have hradem :
      (rademacherMeasure.prod ν).map (fun q : ℝ × ℝ ↦ q.1 * q.2) =
        (1 / 2 : ℝ≥0∞) • ν.map (fun θ ↦ -θ) + (1 / 2 : ℝ≥0∞) • ν := by
    ext A hA
    have hmul_m : Measurable (fun q : ℝ × ℝ ↦ q.1 * q.2) := measurable_fst.mul measurable_snd
    rw [Measure.map_apply hmul_m hA, Measure.prod_apply (hmul_m hA), rademacherMeasure_eq,
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
      lintegral_dirac]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply measurable_neg hA]
    rw [show Prod.mk (-1 : ℝ) ⁻¹' ((fun q : ℝ × ℝ ↦ q.1 * q.2) ⁻¹' A) =
        (fun θ : ℝ ↦ -θ) ⁻¹' A by ext θ; simp,
      show Prod.mk (1 : ℝ) ⁻¹' ((fun q : ℝ × ℝ ↦ q.1 * q.2) ⁻¹' A) = A by ext θ; simp,
      show (fun θ : ℝ ↦ -θ) = Neg.neg from rfl]
    simp only [ENNReal.smul_def, smul_eq_mul]
    norm_num
  have hhalf_smul : ∀ s : Set ℝ, MeasurableSet s →
      (1 / 2 : ℝ≥0∞) • ((volume.restrict s).withDensity fun θ ↦ 2 * w θ) =
        volume.withDensity (s.indicator w) := fun s hs ↦ by
    rw [← withDensity_smul' (1 / 2 : ℝ≥0∞) _ (by norm_num), withDensity_indicator hs]
    congr 1; funext θ
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, one_div,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hsum :
      volume.withDensity ((Set.Ioo (-Real.pi) 0).indicator w) +
          volume.withDensity ((Set.Ioo 0 Real.pi).indicator w) =
        (volume.restrict (Set.Ico (-Real.pi) Real.pi)).withDensity w := by
    rw [← withDensity_add_left (hw_meas.indicator measurableSet_Ioo)]
    have hae_ind : (Set.Ioo (-Real.pi) 0 ∪ Set.Ioo 0 Real.pi).indicator w =ᵐ[volume]
        (Set.Ico (-Real.pi) Real.pi).indicator w := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨({-Real.pi, (0 : ℝ)} : Set ℝ)ᶜ,
        mem_ae_iff.mpr (by rw [compl_compl]; exact (Set.toFinite _).measure_zero volume),
        fun θ hθ ↦ ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hθ
      have hmem : θ ∈ Set.Ioo (-Real.pi) 0 ∪ Set.Ioo 0 Real.pi ↔
          θ ∈ Set.Ico (-Real.pi) Real.pi := by
        simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ico]
        exact ⟨by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
            exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
          fun ⟨h1, h2⟩ ↦ (lt_or_gt_of_ne hθ.2).elim
            (fun hlt ↦ Or.inl ⟨lt_of_le_of_ne h1 (Ne.symm hθ.1), hlt⟩)
            (fun hgt ↦ Or.inr ⟨hgt, h2⟩)⟩
      by_cases h : θ ∈ Set.Ioo (-Real.pi) 0 ∪ Set.Ioo 0 Real.pi
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mp h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem.mpr h)]
    have hadd : (Set.Ioo (-Real.pi) 0).indicator w + (Set.Ioo 0 Real.pi).indicator w =
        (Set.Ioo (-Real.pi) 0 ∪ Set.Ioo 0 Real.pi).indicator w :=
      (Set.indicator_union_of_disjoint (Set.Ioo_disjoint_Ioo.mpr (by simp)) w).symm
    rw [hadd, withDensity_congr_ae hae_ind, withDensity_indicator measurableSet_Ico]
  rw [hradem, hν_neg, hν_eq, hhalf_smul _ measurableSet_Ioo, hhalf_smul _ measurableSet_Ioo, hsum]
  exact (wrappedCauchyAngleMeasure_eq_withDensity (bestFisherGamma_pos hκ)).symm

/-- Pushing forward independent `(u₃, u₁) ~ U(0, 1)²` via
`bestFisherProposalAngle κ (sgn(u₃ - 1/2)) u₁` produces
`wrappedCauchyAngleMeasure 0 (bestFisherGamma κ)`. -/
theorem map_bestFisherProposalAngle_uniform_eq_wrappedCauchyAngleMeasure {κ : ℝ} (hκ : 0 < κ) :
    ((uniformMeasure 0 1).prod (uniformMeasure 0 1)).map
        (fun p : ℝ × ℝ ↦ bestFisherProposalAngle κ (Real.sign (p.1 - 1 / 2)) p.2) =
      wrappedCauchyAngleMeasure 0 (bestFisherGamma κ) := by
  have hsign_m : Measurable (fun u₃ : ℝ ↦ Real.sign (u₃ - 1 / 2)) := by
    rw [show (fun u₃ : ℝ ↦ Real.sign (u₃ - 1 / 2)) = fun u₃ : ℝ ↦
        if u₃ - 1 / 2 < 0 then -1 else if 0 < u₃ - 1 / 2 then 1 else 0 from funext fun u₃ ↦ by
      rcases lt_trichotomy (u₃ - 1 / 2) 0 with h | h | h
      · rw [Real.sign_of_neg h, ite_eq_left h]
      · rw [h, Real.sign_zero, ite_eq_right (lt_irrefl 0), ite_eq_right (lt_irrefl 0)]
      · rw [Real.sign_of_pos h, ite_eq_right (lt_asymm h), ite_eq_left h]]
    exact Measurable.ite (measurableSet_lt (measurable_id.sub_const _) measurable_const)
      measurable_const
      (Measurable.ite (measurableSet_lt measurable_const (measurable_id.sub_const _))
        measurable_const measurable_const)
  have hprop_m : Measurable (fun p : ℝ × ℝ ↦ bestFisherProposalAngle κ p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ bestFisherProposalAngle κ p.1 p.2) = fun p ↦ p.1 * Real.arccos
        ((1 + bestFisherR κ * Real.cos (Real.pi * p.2)) /
          (bestFisherR κ + Real.cos (Real.pi * p.2))) from
      funext fun p ↦ bestFisherProposalAngle_def κ p.1 p.2]
    fun_prop
  rw [show (fun p : ℝ × ℝ ↦ bestFisherProposalAngle κ (Real.sign (p.1 - 1 / 2)) p.2) =
      (fun p : ℝ × ℝ ↦ bestFisherProposalAngle κ p.1 p.2) ∘
        Prod.map (fun u₃ : ℝ ↦ Real.sign (u₃ - 1 / 2)) id from rfl,
    ← Measure.map_map hprop_m (hsign_m.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hsign_m measurable_id,
    map_sign_sub_half_uniformMeasure, Measure.map_id]
  exact map_bestFisherProposalAngle_eq_wrappedCauchyAngleMeasure hκ

end ProposalPushforward

/-! ### Exact rejection-sampling target law (`alg:rejAccCauchy`) -/

section RejectionCorrectness

private lemma continuous_bestFisher_accept_ratio (κ μ : ℝ) :
    Continuous fun θ : ℝ ↦ bestFisherC κ (θ - μ) * Real.exp (1 - bestFisherC κ (θ - μ)) := by
  have hC : Continuous fun θ : ℝ ↦ bestFisherC κ (θ - μ) := by
    rw [show (fun θ : ℝ ↦ bestFisherC κ (θ - μ)) = fun θ ↦ κ * (bestFisherR κ - Real.cos (θ - μ))
      from funext fun θ ↦ bestFisherC_def κ (θ - μ)]
    fun_prop
  exact hC.mul (Real.continuous_exp.comp (continuous_const.sub hC))

private lemma bestFisher_accept_measurable {κ : ℝ} (μ : ℝ) :
    MeasurableSet {p : ℝ × ℝ |
      p.2 ≤ bestFisherC κ (p.1 - μ) * Real.exp (1 - bestFisherC κ (p.1 - μ))} :=
  (isClosed_le continuous_snd
    ((continuous_bestFisher_accept_ratio κ μ).comp continuous_fst)).measurableSet

private lemma bestFisher_accept_inter_fst_measure {κ : ℝ} (hκ : 0 < κ) (μ : ℝ)
    {B : Set ℝ} (hB : MeasurableSet B) :
    ((wrappedCauchyAngleMeasure (μ : AddCircle (2 * Real.pi)) (bestFisherGamma κ)).prod
        (uniformMeasure 0 1))
        ({p : ℝ × ℝ | p.2 ≤ bestFisherC κ (p.1 - μ) * Real.exp (1 - bestFisherC κ (p.1 - μ))} ∩
          Prod.fst ⁻¹' B) =
      ENNReal.ofReal (bestFisherEnvelopeConst κ)⁻¹ *
        vonMisesAngleMeasure (μ : AddCircle (2 * Real.pi)) κ B := by
  let r : ℝ → ℝ := fun θ ↦ bestFisherC κ (θ - μ) * Real.exp (1 - bestFisherC κ (θ - μ))
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ r p.1}
  have hr_cont : Continuous r := continuous_bestFisher_accept_ratio κ μ
  have hA_meas : MeasurableSet A := bestFisher_accept_measurable μ
  change ((wrappedCauchyAngleMeasure (μ : AddCircle (2 * Real.pi)) (bestFisherGamma κ)).prod
    (uniformMeasure 0 1)) (A ∩ Prod.fst ⁻¹' B) = _
  rw [Measure.prod_apply (hA_meas.inter (measurable_fst hB))]
  have hsec : ∀ θ : ℝ,
      (uniformMeasure 0 1) (Prod.mk θ ⁻¹' (A ∩ Prod.fst ⁻¹' B)) =
        B.indicator (fun t ↦ ENNReal.ofReal (r t)) θ := fun θ ↦ by
    by_cases hθ : θ ∈ B
    · rw [Set.indicator_of_mem hθ,
        show Prod.mk θ ⁻¹' (A ∩ Prod.fst ⁻¹' B) = Set.Iic (r θ) by
          ext u₂; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hθ⟩⟩, uniformMeasure_apply]
      norm_num only [sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
      have hinter : Set.Iic (r θ) ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) (r θ) :=
        Set.ext fun u₂ ↦ ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩,
          fun ⟨h2, h1⟩ ↦ ⟨h1, h2, h1.trans (bestFisher_acceptance_ratio_le_one _)⟩⟩
      rw [hinter, Real.volume_Ioc, sub_zero]
    · rw [Set.indicator_of_notMem hθ,
        show Prod.mk θ ⁻¹' (A ∩ Prod.fst ⁻¹' B) = ∅ by
          ext u₂; exact ⟨fun h ↦ hθ h.2, False.elim⟩, measure_empty]
  simp_rw [hsec]
  have hwc_meas : Measurable fun θ : ℝ ↦
      ENNReal.ofReal (wrappedCauchyPDFReal (μ : AddCircle (2 * Real.pi))
        (bestFisherGamma κ) θ / (2 * Real.pi)) :=
    (((continuous_wrappedCauchyPDFReal _ _).comp
      (AddCircle.continuous_mk' _)).measurable.div_const _).ennreal_ofReal
  rw [wrappedCauchyAngleMeasure_eq_withDensity
      (m := (μ : AddCircle (2 * Real.pi))) (bestFisherGamma_pos hκ),
    lintegral_withDensity_eq_lintegral_mul _ hwc_meas
      ((hr_cont.measurable.ennreal_ofReal).indicator hB)]
  have hfac :
      (fun θ : ℝ ↦ ENNReal.ofReal (wrappedCauchyPDFReal (μ : AddCircle (2 * Real.pi))
          (bestFisherGamma κ) θ / (2 * Real.pi)) * B.indicator (fun t ↦ ENNReal.ofReal (r t)) θ) =
        fun θ : ℝ ↦ ENNReal.ofReal (bestFisherEnvelopeConst κ)⁻¹ *
          B.indicator (fun t ↦ ENNReal.ofReal (vonMisesPDFReal
            (μ : AddCircle (2 * Real.pi)) κ t / (2 * Real.pi))) θ := by
    funext θ
    by_cases hθ : θ ∈ B
    · simp only [Set.indicator_of_mem hθ]
      have hM_pos := bestFisherEnvelopeConst_pos hκ
      rw [← ENNReal.ofReal_mul (div_nonneg (wrappedCauchyPDFReal_nonneg _ _ _)
            Real.two_pi_pos.le),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hM_pos.le)]
      congr 1; dsimp [r]
      rw [vonMisesPDFReal_eq_bestFisher_accept_mul_wrappedCauchy hκ μ θ]
      field_simp [hM_pos.ne', Real.two_pi_pos.ne']
    · simp [hθ]
  have hvm_meas : Measurable (B.indicator fun t : ℝ ↦ ENNReal.ofReal
      (vonMisesPDFReal (μ : AddCircle (2 * Real.pi)) κ t / (2 * Real.pi))) :=
    (((continuous_vonMisesPDFReal _ _).comp
      (AddCircle.continuous_mk' _)).measurable.div_const _).ennreal_ofReal.indicator hB
  rw [show ((fun θ : ℝ ↦ ENNReal.ofReal (wrappedCauchyPDFReal (μ : AddCircle (2 * Real.pi))
      (bestFisherGamma κ) θ / (2 * Real.pi))) * B.indicator (fun t ↦ ENNReal.ofReal (r t))) =
      (fun θ : ℝ ↦ ENNReal.ofReal (wrappedCauchyPDFReal (μ : AddCircle (2 * Real.pi))
        (bestFisherGamma κ) θ / (2 * Real.pi)) *
        B.indicator (fun t ↦ ENNReal.ofReal (r t)) θ) from rfl,
    hfac, lintegral_const_mul _ hvm_meas, setLIntegral_indicator hB,
    ← Measure.restrict_restrict hB, ← withDensity_apply _ hB,
    ← vonMisesAngleMeasure_eq_withDensity hκ.le]

/-- Acceptance probability of Best–Fisher wrapped-Cauchy rejection sampling equals
`(bestFisherEnvelopeConst κ)⁻¹`. -/
theorem bestFisher_acceptance_prob {κ : ℝ} (hκ : 0 < κ) (μ : ℝ) :
    ((wrappedCauchyAngleMeasure (μ : AddCircle (2 * Real.pi)) (bestFisherGamma κ)).prod
        (uniformMeasure 0 1))
        {p : ℝ × ℝ | p.2 ≤ bestFisherC κ (p.1 - μ) * Real.exp (1 - bestFisherC κ (p.1 - μ))} =
      ENNReal.ofReal (bestFisherEnvelopeConst κ)⁻¹ := by
  have := isProbabilityMeasure_vonMisesAngleMeasure (μ : AddCircle (2 * Real.pi)) hκ.le
  simpa using bestFisher_accept_inter_fst_measure hκ μ MeasurableSet.univ

/-- Conditioning `(wrappedCauchyAngleMeasure μ (bestFisherGamma κ)).prod (uniformMeasure 0 1)` on
the acceptance event `u₂ ≤ c exp(1 - c)` and projecting to the angle coordinate yields
`TauCeti.Probability.vonMisesAngleMeasure μ κ`. -/
theorem bestFisher_rejection_cond_eq_vonMisesAngleMeasure {κ : ℝ} (hκ : 0 < κ) (μ : ℝ) :
    ((((wrappedCauchyAngleMeasure (μ : AddCircle (2 * Real.pi)) (bestFisherGamma κ)).prod
        (uniformMeasure 0 1))[|
          {p : ℝ × ℝ | p.2 ≤ bestFisherC κ (p.1 - μ) *
            Real.exp (1 - bestFisherC κ (p.1 - μ))}])).map Prod.fst =
      vonMisesAngleMeasure (μ : AddCircle (2 * Real.pi)) κ := by
  have hA_pos : ENNReal.ofReal (bestFisherEnvelopeConst κ)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (bestFisherEnvelopeConst_pos hκ))).ne'
  ext B hB
  rw [Measure.map_apply measurable_fst hB,
    ProbabilityTheory.cond_apply (bestFisher_accept_measurable μ),
    bestFisher_accept_inter_fst_measure hκ μ hB, bestFisher_acceptance_prob hκ μ, ← mul_assoc,
    ENNReal.inv_mul_cancel hA_pos ENNReal.ofReal_ne_top, one_mul]

/-- Log-form rejection-sampling correctness: conditioning on `0 < u₂ ∧ 0 ≤ log(c / u₂) + 1 - c`
and projecting to the angle coordinate yields `vonMisesAngleMeasure μ κ`. -/
theorem bestFisher_rejection_cond_log_eq_vonMisesAngleMeasure {κ : ℝ} (hκ : 0 < κ) (μ : ℝ) :
    ((((wrappedCauchyAngleMeasure (μ : AddCircle (2 * Real.pi)) (bestFisherGamma κ)).prod
        (uniformMeasure 0 1))[|
          {p : ℝ × ℝ | 0 < p.2 ∧
            0 ≤ Real.log (bestFisherC κ (p.1 - μ) / p.2) + 1 -
              bestFisherC κ (p.1 - μ)}])).map Prod.fst =
      vonMisesAngleMeasure (μ : AddCircle (2 * Real.pi)) κ := by
  let P := (wrappedCauchyAngleMeasure (μ : AddCircle (2 * Real.pi)) (bestFisherGamma κ)).prod
    (uniformMeasure 0 1)
  have hpos_ae : ∀ᵐ p ∂P, 0 < p.2 := by
    rw [ae_iff, show {p : ℝ × ℝ | ¬0 < p.2} = Prod.snd ⁻¹' Set.Iic (0 : ℝ) by ext; simp,
      ← Measure.map_apply measurable_snd measurableSet_Iic, Measure.map_snd_prod, measure_univ,
      one_smul, uniformMeasure_apply,
      show Set.Iic (0 : ℝ) ∩ Set.Ioc (0 : ℝ) 1 = ∅ from
        Set.ext fun u₂ ↦ ⟨fun ⟨h1, h2, _⟩ ↦ by linarith [Set.mem_Iic.mp h1], False.elim⟩]
    simp
  have hae : {p : ℝ × ℝ | 0 < p.2 ∧
        0 ≤ Real.log (bestFisherC κ (p.1 - μ) / p.2) + 1 - bestFisherC κ (p.1 - μ)} =ᵐ[P]
      {p : ℝ × ℝ | p.2 ≤ bestFisherC κ (p.1 - μ) * Real.exp (1 - bestFisherC κ (p.1 - μ))} := by
    filter_upwards [hpos_ae] with p hp2
    exact ⟨fun ⟨_, hlog⟩ ↦ (bestFisher_log_accept_nonneg_iff
      (bestFisherC_pos hκ _) hp2).mp hlog,
      fun hle ↦ ⟨hp2, (bestFisher_log_accept_nonneg_iff (bestFisherC_pos hκ _) hp2).mpr hle⟩⟩
  rw [ProbabilityTheory.cond_congr_ae hae]
  exact bestFisher_rejection_cond_eq_vonMisesAngleMeasure hκ μ

end RejectionCorrectness

end Papers.arxiv_2403_16992

end
