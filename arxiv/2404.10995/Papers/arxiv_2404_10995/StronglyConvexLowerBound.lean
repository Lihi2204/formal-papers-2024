module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Michal Yemini, Hoi-To Wai,
"Clipped SGD Algorithms for Performative Prediction: Tight Bounds for Clipping Bias and Remedies",
arXiv:2404.10995 (v2), https://arxiv.org/abs/2404.10995. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_10995.AppendixA
public import Papers.arxiv_2404_10995.Rollout

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Strongly Convex PCSGD Lower Bound and Bias Amplification

Formalizes Theorem 4 (`\label{thm:lb}`, `main_arxiv.tex` lines 365–372) and Appendix C
(`\label{app:lb}`, lines 1000–1077) of *Clipped SGD Algorithms for Performative Prediction: Tight
Bounds for Clipping Bias and Remedies* (Qiang Li, Michal Yemini, and Hoi-To Wai,
`arXiv:2404.10995v2`), establishing:

1. **Impossibility under literal uncoupled A3 (`not_exists_pcsgd_lower_bound_of_uncoupled_A3`)**:
   under A1 (`IsExpectedStronglyConvex`) and literal uncoupled A3 (`HasBoundedLossGrad`), every
   feasible point `θ_inf ∈ X` satisfies `‖θ_inf - θ_PS‖ ≤ G / μ` independently of `β`, so no
   `Ω(1 / (μ - L * β) ^ 2)` lower bound can hold uniformly as `β ↑ μ / L`.
2. **Repaired Theorem 4 under decision-coupled A3 (`exists_coupled_pcsgd_bias_lower_bound`)**:
   explicit one-dimensional quadratic-Bernoulli shift instance on `EuclideanSpace ℝ (Fin 1)` for
   all `0 < μ ≤ L`, `0 ≤ β < μ / L`, and `0 < c < G`, verifying closed convexity and nonemptiness
   of `X`, A1, A2, decision-coupled A3 (`HasCoupledBoundedLossGrad`), A5 (`IsW1SensitiveOn`),
   unique performative stability at `θ_PS`, existence and uniqueness of the PCSGD fixed point
   `θ_inf ∈ X` (both as a zero of the expected clipped gradient and as a projected-gradient fixed
   point), and the exact closed-form bias amplification identity
   `‖θ_inf - θ_PS‖ ^ 2 = (G - c) ^ 4 / (4 * (G + c) ^ 2 * (μ - L * β) ^ 2)`.

## Main declarations

- **Impossibility under literal uncoupled A3**:
  `not_exists_pcsgd_lower_bound_of_uncoupled_A3`.
- **Appendix C quadratic-Bernoulli shift model (`eq:quad`, lines 1005–1048)**:
  `lbBernoulliProb`, `lbStableCoord`, `lbFixedCoord`, `lbConstraintSet`, `lbBernoulliMeasure`,
  `lbShiftMap`, `lbDistribution`, `lbLoss`, `lbGrad`, `lbStablePoint`, `lbFixedPoint`.
- **Theorem 4 verification and exact bias amplification (`thm:lb`, `app:lb`)**:
  `lbDistribution_isProbabilityMeasure`, `lbModel_isExpectedStronglyConvex`,
  `lbModel_hasLipschitzLossGrad`, `lbModel_hasCoupledBoundedLossGrad`,
  `lbModel_isW1SensitiveOn`, `lbModel_isPerformativeStable`, `lbModel_pcsgd_fixedPoint_iff`,
  `lbModel_metricProj_fixedPoint`, `lbModel_sq_dist_eq`,
  `exists_coupled_pcsgd_bias_lower_bound`.

## Source correspondence

- `\label{thm:lb}` and `\label{app:lb}` (`main_arxiv.tex` lines 365–372, 1000–1077):
  `not_exists_pcsgd_lower_bound_of_uncoupled_A3`, `exists_coupled_pcsgd_bias_lower_bound`,
  and the explicit Appendix C model declarations above.

## Formalization Notes

- **Uncoupled vs. decision-coupled A3 in Theorem 4 (`arXiv:2404.10995v2`,
  lines 365–372; `\label{app:lb}`, lines 1000–1077)**: Appendix C constructs a quadratic loss
  `ℓ(θ; z) = (μ / 2) * (θ + (L / μ) * z) ^ 2` with Bernoulli-shifted distribution
  `Z = (G / L) * Z_tilde - β * θ`, where `‖∇_θ ℓ(θ; Z)‖ ≤ G` holds on the support of `D(θ)`
  (`HasCoupledBoundedLossGrad`), not uniformly over all `(θ, z) ∈ X × Z` (`HasBoundedLossGrad`).
  Under literal uncoupled A3 together with A1, `‖θ - θ_PS‖ ≤ G / μ` holds for all `θ ∈ X`
  (`norm_sub_performativeStable_le`), ruling out an `Ω(1 / (μ - L * β) ^ 2)` lower bound as
  `β ↑ μ / L` (`not_exists_pcsgd_lower_bound_of_uncoupled_A3`). Under decision-coupled A3, the
  Appendix C construction satisfies A1, A2, coupled A3, and A5 with exact bias
  `(G - c) ^ 4 / (4 * (G + c) ^ 2 * (μ - L * β) ^ 2)` (`exists_coupled_pcsgd_bias_lower_bound`).
-/

@[expose] public section

namespace Papers.arxiv_2404_10995

open Filter InformationTheory MeasureTheory Performative ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

/-! ### Impossibility of `Ω(1 / (μ - L * β) ^ 2)` bias under literal uncoupled A3 -/

section UncoupledImpossibility

/-- **Impossibility of Theorem 4 under literal uncoupled A3**: for any `0 < μ`, `0 < L`, and
`0 < G`, there is no positive constant `α` such that every `β ∈ [0, μ / L)` admits an instance
`(X, D, ℓ, g, θ_PS, θ_inf)` on `EuclideanSpace ℝ (Fin 1)` satisfying A1
(`IsExpectedStronglyConvex`), literal uncoupled A3 (`HasBoundedLossGrad`), performative stability
at `θ_PS`, feasibility `θ_inf ∈ X`, and `α / (μ - L * β) ^ 2 ≤ ‖θ_inf - θ_PS‖ ^ 2`. -/
theorem not_exists_pcsgd_lower_bound_of_uncoupled_A3 {μ L G : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hG : 0 < G) :
    ¬ ∃ α : ℝ, 0 < α ∧
      ∀ β : ℝ, 0 ≤ β → β < μ / L →
        ∃ (X : Set (EuclideanSpace ℝ (Fin 1)))
          (D : EuclideanSpace ℝ (Fin 1) → Measure (EuclideanSpace ℝ (Fin 1)))
          (_ : ∀ θ, IsProbabilityMeasure (D θ))
          (ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
          (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
          (θ_PS θ_inf : EuclideanSpace ℝ (Fin 1)),
          IsExpectedStronglyConvex X D ℓ g μ ∧
          HasBoundedLossGrad X g G ∧
          IsPerformativeStableOn X D ℓ θ_PS ∧
          θ_inf ∈ X ∧
          α / (μ - L * β) ^ 2 ≤ ‖θ_inf - θ_PS‖ ^ 2 := by
  rintro ⟨α, hα, hinst⟩
  set δ : ℝ := min (μ / 2) (Real.sqrt α * μ / (2 * G))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt_μ : δ < μ := (min_le_left _ _).trans_lt (by linarith)
  set β : ℝ := (μ - δ) / L
  have hβ_nn : 0 ≤ β := div_nonneg (sub_nonneg.mpr hδ_lt_μ.le) hL.le
  have hβ_lt : β < μ / L := div_lt_div_of_pos_right (by linarith) hL
  obtain ⟨X, D, hDprob, ℓ, g, θ_PS, θ_inf, hsc, hGbd, hps, hinf_mem, hlb⟩ := hinst β hβ_nn hβ_lt
  have _ : IsProbabilityMeasure (D θ_PS) := hDprob θ_PS
  have hdiam : ‖θ_inf - θ_PS‖ ≤ G / μ := norm_sub_performativeStable_le hsc hGbd hinf_mem hps
  have hdiam_sq : ‖θ_inf - θ_PS‖ ^ 2 ≤ G ^ 2 / μ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hdiam 2).trans_eq (div_pow G μ 2)
  have hμLβ : μ - L * β = δ := by dsimp only [β]; field_simp [hL.ne']; ring
  rw [hμLβ] at hlb
  have hδ_sq : δ ^ 2 ≤ α * μ ^ 2 / (4 * G ^ 2) := by
    calc
      δ ^ 2 ≤ (Real.sqrt α * μ / (2 * G)) ^ 2 :=
        pow_le_pow_left₀ hδ_pos.le (min_le_right _ _) 2
      _ = (Real.sqrt α) ^ 2 * μ ^ 2 / (4 * G ^ 2) := by ring
      _ = α * μ ^ 2 / (4 * G ^ 2) := by rw [Real.sq_sqrt hα.le]
  have hlt : G ^ 2 / μ ^ 2 < α / δ ^ 2 := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos hμ) (sq_pos_of_pos hδ_pos)]
    have hmul := mul_le_mul_of_nonneg_left hδ_sq (sq_nonneg G)
    have hsimp : G ^ 2 * (α * μ ^ 2 / (4 * G ^ 2)) = (1 / 4 : ℝ) * (α * μ ^ 2) := by
      field_simp [hG.ne']
    have hpos : 0 < α * μ ^ 2 := mul_pos hα (sq_pos_of_pos hμ)
    linarith
  linarith

end UncoupledImpossibility

/-! ### Appendix C quadratic-Bernoulli shift model (`eq:quad`, lines 1005–1077) -/

section LowerBoundModel

/-- Bernoulli probability `p := (G - c) / (2 * G)` (`0 < p < 1 / 2` when `0 < c < G`). -/
noncomputable def lbBernoulliProb (c G : ℝ) : ℝ :=
  (G - c) / (2 * G)

/-- Coordinate of the performatively stable point `θ_ps_coord := -(G * p) / (μ - L * β)`. -/
noncomputable def lbStableCoord (μ L c G β : ℝ) : ℝ :=
  -(G * lbBernoulliProb c G) / (μ - L * β)

/-- Coordinate of the PCSGD fixed point `θ_inf_coord := -(c * p) / ((1 - p) * (μ - L * β))`. -/
noncomputable def lbFixedCoord (μ L c G β : ℝ) : ℝ :=
  -(c * lbBernoulliProb c G) / ((1 - lbBernoulliProb c G) * (μ - L * β))

/-- Closed convex constraint interval `X := {θ | lbStableCoord ≤ θ 0 ∧ θ 0 ≤ 0}` in
`EuclideanSpace ℝ (Fin 1)`. -/
def lbConstraintSet (μ L c G β : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {θ | lbStableCoord μ L c G β ≤ θ 0 ∧ θ 0 ≤ 0}

/-- Base Bernoulli measure `(1 - p) • δ_0 + p • δ_1` on `ℝ`. -/
noncomputable def lbBernoulliMeasure (c G : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - lbBernoulliProb c G) • Measure.dirac 0 +
    ENNReal.ofReal (lbBernoulliProb c G) • Measure.dirac 1

/-- Decision-dependent shift map `S θ u := single 0 ((G / L) * u - β * θ 0)`. -/
noncomputable def lbShiftMap (L G β : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) (u : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 ((G / L) * u - β * θ 0)

/-- Performative distribution map `D θ := (lbBernoulliMeasure c G).map (lbShiftMap L G β θ)`. -/
noncomputable def lbDistribution (L c G β : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    Measure (EuclideanSpace ℝ (Fin 1)) :=
  (lbBernoulliMeasure c G).map (lbShiftMap L G β θ)

/-- Strongly convex quadratic loss `ℓ(θ; z) := (μ / 2) * (θ 0 + (L / μ) * z 0) ^ 2`. -/
noncomputable def lbLoss (μ L : ℝ) (θ z : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (μ / 2) * (θ 0 + (L / μ) * z 0) ^ 2

/-- Sample gradient `g(θ; z) := single 0 (μ * θ 0 + L * z 0)`. -/
noncomputable def lbGrad (μ L : ℝ) (θ z : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (μ * θ 0 + L * z 0)

/-- Performatively stable point `θ_PS := single 0 (lbStableCoord μ L c G β)`. -/
noncomputable def lbStablePoint (μ L c G β : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (lbStableCoord μ L c G β)

/-- Unique PCSGD fixed point `θ_inf := single 0 (lbFixedCoord μ L c G β)`. -/
noncomputable def lbFixedPoint (μ L c G β : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (lbFixedCoord μ L c G β)

private lemma single_zero_apply_zero (x : ℝ) :
    (EuclideanSpace.single (0 : Fin 1) x) 0 = x := by
  simp [EuclideanSpace.single]

private lemma single_zero_eq_smul (x : ℝ) :
    EuclideanSpace.single (0 : Fin 1) x = x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i; fin_cases i; simp [PiLp.smul_apply]

private lemma continuous_single_zero :
    Continuous (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) x) := by
  have heq : (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) x) =
      fun x : ℝ ↦ x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := funext single_zero_eq_smul
  rw [heq]
  exact continuous_id.smul continuous_const

private lemma continuous_lbShiftMap (L G β : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    Continuous (lbShiftMap L G β θ) :=
  continuous_single_zero.comp ((continuous_const.mul continuous_id).sub continuous_const)

private lemma continuous_lbGrad (μ L : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    Continuous (lbGrad μ L θ) :=
  continuous_single_zero.comp
    (continuous_const.add
      (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)))

private lemma norm_finOne_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private lemma lbBernoulliProb_bounds {c G : ℝ} (hc : 0 < c) (hcG : c < G) :
    0 < lbBernoulliProb c G ∧ lbBernoulliProb c G < 1 / 2 := by
  have hG : 0 < G := hc.trans hcG
  rw [lbBernoulliProb]
  refine ⟨div_pos (sub_pos.mpr hcG) (by positivity), ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma lbBernoulliMeasure_isProb {c G : ℝ} (hc : 0 < c) (hcG : c < G) :
    IsProbabilityMeasure (lbBernoulliMeasure c G) := by
  obtain ⟨hp0, hp_half⟩ := lbBernoulliProb_bounds hc hcG
  refine ⟨?_⟩
  rw [lbBernoulliMeasure, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (by linarith) hp0.le]
  norm_num

/-- Each performative distribution `lbDistribution L c G β θ` is a probability measure. -/
theorem lbDistribution_isProbabilityMeasure {L c G β : ℝ} (hc : 0 < c) (hcG : c < G)
    (θ : EuclideanSpace ℝ (Fin 1)) :
    IsProbabilityMeasure (lbDistribution L c G β θ) := by
  have _ : IsProbabilityMeasure (lbBernoulliMeasure c G) := lbBernoulliMeasure_isProb hc hcG
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_lbShiftMap L G β θ).measurable.aemeasurable).mpr inferInstance

private lemma integral_lbDistribution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {L c G β : ℝ} (hc : 0 < c) (hcG : c < G)
    (θ : EuclideanSpace ℝ (Fin 1)) {f : EuclideanSpace ℝ (Fin 1) → F}
    (hf : Continuous f) :
    ∫ z, f z ∂(lbDistribution L c G β θ) =
      (1 - lbBernoulliProb c G) • f (lbShiftMap L G β θ 0) +
        lbBernoulliProb c G • f (lbShiftMap L G β θ 1) := by
  obtain ⟨hp0, hp_half⟩ := lbBernoulliProb_bounds hc hcG
  have hS : Measurable (lbShiftMap L G β θ) := (continuous_lbShiftMap L G β θ).measurable
  rw [lbDistribution, integral_map hS.aemeasurable hf.aestronglyMeasurable]
  let h : ℝ → F := fun u ↦ f (lbShiftMap L G β θ u)
  have h1 : Integrable h (ENNReal.ofReal (1 - lbBernoulliProb c G) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable h (ENNReal.ofReal (lbBernoulliProb c G) • Measure.dirac 1) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  change ∫ u, h u ∂(lbBernoulliMeasure c G) = _
  rw [lbBernoulliMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal hp0.le]

private lemma integrable_lbDistribution {F : Type*} [NormedAddCommGroup F]
    {L c G β : ℝ} (θ : EuclideanSpace ℝ (Fin 1)) {f : EuclideanSpace ℝ (Fin 1) → F}
    (hf : Continuous f) :
    Integrable f (lbDistribution L c G β θ) := by
  have hS : Measurable (lbShiftMap L G β θ) := (continuous_lbShiftMap L G β θ).measurable
  rw [lbDistribution]
  refine (integrable_map_measure hf.aestronglyMeasurable hS.aemeasurable).mpr ?_
  rw [lbBernoulliMeasure]
  exact Integrable.add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

private lemma lbConstraintSet_closed_convex_nonempty {μ L c G β : ℝ} (hβL : L * β < μ)
    (hc : 0 < c) (hcG : c < G) :
    IsClosed (lbConstraintSet μ L c G β) ∧
      Convex ℝ (lbConstraintSet μ L c G β) ∧
      (lbConstraintSet μ L c G β).Nonempty := by
  obtain ⟨hp0, _⟩ := lbBernoulliProb_bounds hc hcG
  have hG : 0 < G := hc.trans hcG
  have hμ_tilde : 0 < μ - L * β := sub_pos.mpr hβL
  have hps_neg : lbStableCoord μ L c G β < 0 := by
    rw [lbStableCoord]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hG hp0)) hμ_tilde
  have heval_cont : Continuous (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hclosed : IsClosed (lbConstraintSet μ L c G β) := by
    have hpre : lbConstraintSet μ L c G β =
        (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0) ⁻¹' Icc (lbStableCoord μ L c G β) 0 := rfl
    rw [hpre]
    exact isClosed_Icc.preimage heval_cont
  have hconv : Convex ℝ (lbConstraintSet μ L c G β) := by
    intro x hx y hy a b ha hb hab
    constructor <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · nlinarith [hx.1, hy.1]
    · nlinarith [hx.2, hy.2]
  exact ⟨hclosed, hconv, ⟨0, by simp [lbConstraintSet, hps_neg.le]⟩⟩

private lemma hasFDerivAt_lbLoss {μ L : ℝ} (hμ : 0 < μ) (θ z : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun x ↦ lbLoss μ L x z) (innerSL ℝ (lbGrad μ L θ z)) θ := by
  let ev : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hev_apply : ∀ x : EuclideanSpace ℝ (Fin 1), ev x = x 0 := fun x ↦ by
    simp [ev, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 + (L / μ) * z 0) ev θ := by
    have h1 := ev.hasFDerivAt (x := θ) |>.add_const ((L / μ) * z 0)
    simpa only [hev_apply] using h1
  have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 + (L / μ) * z 0) ^ 2)
      ((2 * (θ 0 + (L / μ) * z 0)) • ev) θ := by
    have hpow := (hasDerivAt_pow 2 (θ 0 + (L / μ) * z 0)).comp_hasFDerivAt θ hlin
    simpa only [Function.comp_def, show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
      using hpow
  refine (hsq.const_mul (μ / 2)).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hev_apply,
    innerSL_apply_apply, lbGrad, EuclideanSpace.inner_single_left, conj_trivial]
  field_simp [hμ.ne']

private lemma expectedGrad_lbModel {μ L c G β : ℝ} (hL : 0 < L) (hc : 0 < c) (hcG : c < G)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin 1)) :
    expectedGrad (lbDistribution L c G β) (lbGrad μ L) θ₁ θ₂ =
      EuclideanSpace.single 0 (μ * θ₁ 0 + G * lbBernoulliProb c G - L * β * θ₂ 0) := by
  rw [expectedGrad_apply, integral_lbDistribution hc hcG θ₂ (continuous_lbGrad μ L θ₁)]
  ext i; fin_cases i
  change (1 - lbBernoulliProb c G) * (lbGrad μ L θ₁ (lbShiftMap L G β θ₂ 0)) 0 +
      lbBernoulliProb c G * (lbGrad μ L θ₁ (lbShiftMap L G β θ₂ 1)) 0 =
    (EuclideanSpace.single (0 : Fin 1) (μ * θ₁ 0 + G * lbBernoulliProb c G - L * β * θ₂ 0)) 0
  simp only [lbGrad, lbShiftMap, single_zero_apply_zero]
  field_simp [hL.ne']
  ring

/-- **Assumption A1 (`ass:scvx`)** for the Appendix C quadratic-Bernoulli shift model. -/
theorem lbModel_isExpectedStronglyConvex {μ L c G β : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hβL : L * β < μ) (hc : 0 < c) (hcG : c < G) :
    IsExpectedStronglyConvex (lbConstraintSet μ L c G β) (lbDistribution L c G β)
      (lbLoss μ L) (lbGrad μ L) μ := by
  have hL : 0 < L := hμ.trans_le hμL
  have _ : ∀ θ, IsProbabilityMeasure (lbDistribution L c G β θ) :=
    lbDistribution_isProbabilityMeasure hc hcG
  have hconvX : Convex ℝ (lbConstraintSet μ L c G β) :=
    (lbConstraintSet_closed_convex_nonempty hβL hc hcG).2.1
  have hℓ_cont : ∀ x, Continuous (lbLoss μ L x) := fun x ↦ by
    unfold lbLoss
    exact continuous_const.mul
      ((continuous_const.add
        (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0))).pow 2)
  refine isExpectedStronglyConvex_of_pointwise hμ hconvX ?_ ?_ ?_
  · intro z
    refine ⟨hconvX, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [lbLoss, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      norm_finOne_eq_abs, sq_abs]
    have hzero : (a * ((μ / 2) * (x 0 + L / μ * z 0) ^ 2) +
        b * ((μ / 2) * (y 0 + L / μ * z 0) ^ 2) -
        a * b * (μ / 2 * (x 0 - y 0) ^ 2)) -
        (μ / 2) * (a * x 0 + b * y 0 + L / μ * z 0) ^ 2 = 0 := by
      have hb : b = 1 - a := by linarith
      rw [hb]; ring
    linarith
  · intro θ_bar _ θ _
    exact integrable_lbDistribution θ_bar (hℓ_cont θ)
  · intro θ_bar _ θ _
    have hexp : (fun x ↦ expectedLoss (lbDistribution L c G β) (lbLoss μ L) x θ_bar) =
        fun x ↦ (1 - lbBernoulliProb c G) * lbLoss μ L x (lbShiftMap L G β θ_bar 0) +
          lbBernoulliProb c G * lbLoss μ L x (lbShiftMap L G β θ_bar 1) := by
      ext x
      rw [expectedLoss_apply, integral_lbDistribution hc hcG θ_bar (hℓ_cont x)]
      simp only [smul_eq_mul]
    rw [hexp]
    have hd0 := (hasFDerivAt_lbLoss (L := L) hμ θ (lbShiftMap L G β θ_bar 0)).const_mul
      (1 - lbBernoulliProb c G)
    have hd1 := (hasFDerivAt_lbLoss (L := L) hμ θ (lbShiftMap L G β θ_bar 1)).const_mul
      (lbBernoulliProb c G)
    refine (hd0.add hd1).congr_fderiv ?_
    ext v
    rw [expectedGrad_lbModel hL hc hcG θ θ_bar]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, innerSL_apply_apply, lbGrad, lbShiftMap, EuclideanSpace.inner_single_left,
      conj_trivial, single_zero_apply_zero]
    field_simp [hL.ne']
    ring

/-- **Assumption A2 (`assu:lips`)** for the Appendix C model with Lipschitz constant `L` and
lower bound `ℓ_star = 0`. -/
theorem lbModel_hasLipschitzLossGrad {μ L c G β : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    HasLipschitzLossGrad (lbConstraintSet μ L c G β) (lbLoss μ L) (lbGrad μ L) L 0 := by
  have hL : 0 < L := hμ.trans_le hμL
  refine ⟨hL.le, fun θ z ↦ hasFDerivAt_lbLoss hμ θ z, ?_, ?_⟩
  · intro θ₁ _ θ₂ _ z₁ z₂
    rw [norm_finOne_eq_abs, dist_eq_norm, norm_finOne_eq_abs, norm_finOne_eq_abs]
    simp only [PiLp.sub_apply, lbGrad, single_zero_apply_zero]
    have hrew : (μ * θ₁ 0 + L * z₁ 0) - (μ * θ₂ 0 + L * z₂ 0) =
        μ * (θ₁ 0 - θ₂ 0) + L * (z₁ 0 - z₂ 0) := by ring
    rw [hrew]
    calc
      |μ * (θ₁ 0 - θ₂ 0) + L * (z₁ 0 - z₂ 0)|
          ≤ |μ * (θ₁ 0 - θ₂ 0)| + |L * (z₁ 0 - z₂ 0)| := abs_add_le _ _
      _ = μ * |θ₁ 0 - θ₂ 0| + L * |z₁ 0 - z₂ 0| := by
        rw [abs_mul, abs_mul, abs_of_pos hμ, abs_of_pos hL]
      _ ≤ L * |θ₁ 0 - θ₂ 0| + L * |z₁ 0 - z₂ 0| := by gcongr
      _ = L * (|θ₁ 0 - θ₂ 0| + |z₁ 0 - z₂ 0|) := by ring
  · intro θ _ z
    rw [lbLoss]
    positivity

/-- **Decision-coupled Assumption A3** (`HasCoupledBoundedLossGrad`) for the Appendix C model:
for every `θ ∈ X`, `‖lbGrad μ L θ z‖ ≤ G` holds `(lbDistribution L c G β θ)`-a.e. -/
theorem lbModel_hasCoupledBoundedLossGrad {μ L c G β : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hβL : L * β < μ) (hc : 0 < c) (hcG : c < G) :
    HasCoupledBoundedLossGrad (lbConstraintSet μ L c G β) (lbDistribution L c G β)
      (lbGrad μ L) G := by
  have hL : 0 < L := hμ.trans_le hμL
  have hG : 0 < G := hc.trans hcG
  obtain ⟨hp0, hp_half⟩ := lbBernoulliProb_bounds hc hcG
  have hμ_tilde : 0 < μ - L * β := sub_pos.mpr hβL
  refine ⟨hG.le, fun θ hθ ↦ ?_⟩
  have hS : Measurable (lbShiftMap L G β θ) := (continuous_lbShiftMap L G β θ).measurable
  have hset_meas : MeasurableSet {z : EuclideanSpace ℝ (Fin 1) | ‖lbGrad μ L θ z‖ ≤ G} :=
    (isClosed_le (continuous_lbGrad μ L θ).norm continuous_const).measurableSet
  rw [lbDistribution, ae_map_iff hS.aemeasurable hset_meas]
  have hlo : -(G * lbBernoulliProb c G) ≤ (μ - L * β) * θ 0 := by
    have h1 := mul_le_mul_of_nonneg_left hθ.1 hμ_tilde.le
    rw [lbStableCoord, mul_div_cancel₀ _ hμ_tilde.ne'] at h1
    exact h1
  have hhi : (μ - L * β) * θ 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ_tilde.le hθ.2
  have h0_ok : ‖lbGrad μ L θ (lbShiftMap L G β θ 0)‖ ≤ G := by
    rw [norm_finOne_eq_abs]
    simp only [lbGrad, lbShiftMap, single_zero_apply_zero, mul_zero, zero_sub]
    have hval : μ * θ 0 + L * -(β * θ 0) = (μ - L * β) * θ 0 := by ring
    rw [hval]
    exact abs_le.mpr ⟨by nlinarith, by linarith⟩
  have h1_ok : ‖lbGrad μ L θ (lbShiftMap L G β θ 1)‖ ≤ G := by
    rw [norm_finOne_eq_abs]
    simp only [lbGrad, lbShiftMap, single_zero_apply_zero, mul_one]
    have hval : μ * θ 0 + L * (G / L - β * θ 0) = (μ - L * β) * θ 0 + G := by
      field_simp [hL.ne']; ring
    rw [hval]
    exact abs_le.mpr ⟨by nlinarith, by linarith⟩
  rw [ae_iff, lbBernoulliMeasure]
  have hA_meas : MeasurableSet {u : ℝ | ¬ ‖lbGrad μ L θ (lbShiftMap L G β θ u)‖ ≤ G} :=
    (hset_meas.preimage hS).compl
  have h0_not : (0 : ℝ) ∉ {u : ℝ | ¬ ‖lbGrad μ L θ (lbShiftMap L G β θ u)‖ ≤ G} :=
    not_not.mpr h0_ok
  have h1_not : (1 : ℝ) ∉ {u : ℝ | ¬ ‖lbGrad μ L θ (lbShiftMap L G β θ u)‖ ≤ G} :=
    not_not.mpr h1_ok
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' 0 hA_meas, Measure.dirac_apply' 1 hA_meas,
    Set.indicator_of_notMem h0_not, Set.indicator_of_notMem h1_not]
  simp

/-- **Assumption A5 (`assu:w1`)** for the Appendix C model with sensitivity parameter `β`. -/
theorem lbModel_isW1SensitiveOn {μ L c G β : ℝ} (hβ : 0 ≤ β) (hc : 0 < c) (hcG : c < G) :
    IsW1SensitiveOn (lbConstraintSet μ L c G β) (lbDistribution L c G β) β := by
  have _ : IsProbabilityMeasure (lbBernoulliMeasure c G) := lbBernoulliMeasure_isProb hc hcG
  refine ⟨hβ, fun θ _ θ' _ ↦ ?_⟩
  let μ₀ := lbBernoulliMeasure c G
  have hS := continuous_lbShiftMap L G β θ
  have hS' := continuous_lbShiftMap L G β θ'
  have hdiag_meas : Measurable (fun u : ℝ ↦ (u, u)) := measurable_id.prodMk measurable_id
  have hdiag : TauCeti.IsCoupling (μ₀.map fun u ↦ (u, u)) μ₀ μ₀ := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hdiag_meas]; exact Measure.map_id
    · rw [Measure.snd, Measure.map_map measurable_snd hdiag_meas]; exact Measure.map_id
  have hw := TauCeti.wassersteinEDist_map_le_eLpNorm (p := 1) hdiag
    hS.aestronglyMeasurable hS'.aestronglyMeasurable
  have hconst : ∀ u : ℝ, edist (lbShiftMap L G β θ u) (lbShiftMap L G β θ' u) =
      ENNReal.ofReal (β * ‖θ - θ'‖) := fun u ↦ by
    rw [edist_dist, dist_eq_norm, norm_finOne_eq_abs, norm_finOne_eq_abs]
    simp only [PiLp.sub_apply, lbShiftMap, single_zero_apply_zero]
    have hdiff : ((G / L) * u - β * θ 0) - ((G / L) * u - β * θ' 0) = -(β * (θ 0 - θ' 0)) := by
      ring
    rw [hdiff, abs_neg, abs_mul, abs_of_nonneg hβ]
  have hlp : eLpNorm (fun q : ℝ × ℝ ↦ edist (lbShiftMap L G β θ q.1) (lbShiftMap L G β θ' q.2))
      1 (μ₀.map fun u ↦ (u, u)) = ENNReal.ofReal (β * ‖θ - θ'‖) := by
    have hmeas_d : Measurable (fun q : ℝ × ℝ ↦
        edist (lbShiftMap L G β θ q.1) (lbShiftMap L G β θ' q.2)) :=
      measurable_edist.comp
        ((hS.measurable.comp measurable_fst).prodMk (hS'.measurable.comp measurable_snd))
    rw [eLpNorm_map_measure hmeas_d.aestronglyMeasurable hdiag_meas.aemeasurable]
    have heq : (fun u : ℝ ↦ edist (lbShiftMap L G β θ u) (lbShiftMap L G β θ' u)) =
        fun _ ↦ ENNReal.ofReal (β * ‖θ - θ'‖) := funext hconst
    change eLpNorm (fun u : ℝ ↦ edist (lbShiftMap L G β θ u) (lbShiftMap L G β θ' u)) 1 μ₀ = _
    rw [heq, eLpNorm_const _ one_ne_zero (NeZero.ne μ₀)]
    simp
  rw [lbDistribution, lbDistribution]
  exact hw.trans_eq hlp

/-- `lbStablePoint μ L c G β` is the unique performatively stable point of the Appendix C model
in `lbConstraintSet μ L c G β`. -/
theorem lbModel_isPerformativeStable {μ L c G β : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hβ : 0 ≤ β) (hβL : L * β < μ) (hc : 0 < c) (hcG : c < G) :
    IsPerformativeStableOn (lbConstraintSet μ L c G β) (lbDistribution L c G β) (lbLoss μ L)
        (lbStablePoint μ L c G β) ∧
      ∀ θ' ∈ lbConstraintSet μ L c G β,
        IsPerformativeStableOn (lbConstraintSet μ L c G β) (lbDistribution L c G β)
          (lbLoss μ L) θ' → θ' = lbStablePoint μ L c G β := by
  have hL : 0 < L := hμ.trans_le hμL
  have hG : 0 < G := hc.trans hcG
  obtain ⟨hp0, _⟩ := lbBernoulliProb_bounds hc hcG
  have hμ_tilde : 0 < μ - L * β := sub_pos.mpr hβL
  have hps_mem : lbStablePoint μ L c G β ∈ lbConstraintSet μ L c G β := by
    simp only [lbConstraintSet, lbStablePoint, Set.mem_ofPred_eq, single_zero_apply_zero]
    refine ⟨le_rfl, ?_⟩
    rw [lbStableCoord]
    exact (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hG hp0)) hμ_tilde).le
  have hsc := lbModel_isExpectedStronglyConvex hμ hμL hβL hc hcG
  have hgrad0 : expectedGrad (lbDistribution L c G β) (lbGrad μ L)
      (lbStablePoint μ L c G β) (lbStablePoint μ L c G β) = 0 := by
    rw [expectedGrad_lbModel hL hc hcG]
    ext i; fin_cases i
    change (EuclideanSpace.single (0 : Fin 1)
      (μ * (lbStablePoint μ L c G β) 0 + G * lbBernoulliProb c G -
        L * β * (lbStablePoint μ L c G β) 0)) 0 = 0
    simp only [lbStablePoint, lbStableCoord, single_zero_apply_zero]
    field_simp [hμ_tilde.ne']
    ring
  have hps : IsPerformativeStableOn (lbConstraintSet μ L c G β) (lbDistribution L c G β)
      (lbLoss μ L) (lbStablePoint μ L c G β) := by
    rw [isPerformativeStable_iff_expectedLoss]
    refine ⟨hps_mem, isMinOn_of_isFirstOrderOptimalOn hμ.le (hsc.strongConvexOn hps_mem)
      (hsc.hasFDerivAt hps_mem hps_mem) ?_⟩
    rw [isFirstOrderOptimalOn_iff]
    exact ⟨hps_mem, fun _ _ ↦ by rw [hgrad0, inner_zero_left]⟩
  refine ⟨hps, fun θ' _ hθ' ↦ ?_⟩
  have _ : ∀ θ, IsProbabilityMeasure (lbDistribution L c G β θ) :=
    lbDistribution_isProbabilityMeasure hc hcG
  exact unique_isPerformativeStable hsc (lbModel_hasLipschitzLossGrad hμ hμL)
    (lbModel_isW1SensitiveOn hβ hc hcG) hβL measurable_edist hθ' hps
    (integrable_lbDistribution θ' (continuous_lbGrad μ L _))
    (integrable_lbDistribution _ (continuous_lbGrad μ L _))

/-- **Existence and uniqueness of the PCSGD fixed point (`eq:limiting`, lines 1017–1076)**:
`lbFixedPoint μ L c G β` belongs to `lbConstraintSet μ L c G β`, and for every `θ ∈ X`,
`∫ z, clipVec c (lbGrad μ L θ z) ∂(lbDistribution L c G β θ) = 0 ↔ θ = lbFixedPoint μ L c G β`. -/
theorem lbModel_pcsgd_fixedPoint_iff {μ L c G β : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hβL : L * β < μ) (hc : 0 < c) (hcG : c < G) :
    lbFixedPoint μ L c G β ∈ lbConstraintSet μ L c G β ∧
      ∀ θ ∈ lbConstraintSet μ L c G β,
        (∫ z, clipVec c (lbGrad μ L θ z) ∂(lbDistribution L c G β θ)) = 0 ↔
          θ = lbFixedPoint μ L c G β := by
  have hL : 0 < L := hμ.trans_le hμL
  have hG : 0 < G := hc.trans hcG
  obtain ⟨hp0, hp_half⟩ := lbBernoulliProb_bounds hc hcG
  have hμ_tilde : 0 < μ - L * β := sub_pos.mpr hβL
  set p : ℝ := lbBernoulliProb c G
  have h1p : 0 < 1 - p := by linarith
  have hinf_mem : lbFixedPoint μ L c G β ∈ lbConstraintSet μ L c G β := by
    simp only [lbConstraintSet, lbFixedPoint, Set.mem_ofPred_eq, single_zero_apply_zero,
      lbStableCoord, lbFixedCoord]
    constructor
    · have hnum : c / (1 - p) ≤ G := by
        rw [div_le_iff₀ h1p]
        have h1p_eq : 1 - p = (G + c) / (2 * G) := by
          dsimp only [p, lbBernoulliProb]; field_simp [hG.ne']; ring
        rw [h1p_eq]
        have hdiff : G * ((G + c) / (2 * G)) - c = (G - c) / 2 := by field_simp [hG.ne']; ring
        linarith
      have h1 : -(G * p) ≤ -(c * p / (1 - p)) := by
        have := mul_le_mul_of_nonneg_right hnum hp0.le
        have hrew : c * p / (1 - p) = c / (1 - p) * p := by ring
        linarith
      have hrew : -(c * p) / ((1 - p) * (μ - L * β)) = -(c * p / (1 - p)) / (μ - L * β) := by
        field_simp [h1p.ne', hμ_tilde.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_right h1 hμ_tilde.le
    · exact (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hc hp0)) (mul_pos h1p hμ_tilde)).le
  have hclip_single : ∀ x : ℝ,
      clipVec c (EuclideanSpace.single (0 : Fin 1) x) =
        EuclideanSpace.single (0 : Fin 1) (max (-c) (min c x)) := fun x ↦ by
    have hnorm : ‖EuclideanSpace.single (0 : Fin 1) x‖ = ‖x‖ := by
      rw [norm_finOne_eq_abs, single_zero_apply_zero, Real.norm_eq_abs]
    rw [clipVec_def, hnorm]
    ext i; fin_cases i
    change (min 1 (c / ‖x‖) • EuclideanSpace.single (0 : Fin 1) x) 0 =
      (EuclideanSpace.single (0 : Fin 1) (max (-c) (min c x))) 0
    simp only [PiLp.smul_apply, single_zero_apply_zero, smul_eq_mul]
    simpa only [clipVec_def, smul_eq_mul] using clipVec_real_eq hc.le x
  have hclip_eval : ∀ θ : EuclideanSpace ℝ (Fin 1),
      (∫ z, clipVec c (lbGrad μ L θ z) ∂(lbDistribution L c G β θ)) =
        EuclideanSpace.single 0
          ((1 - p) * max (-c) (min c ((μ - L * β) * θ 0)) +
            p * max (-c) (min c ((μ - L * β) * θ 0 + G))) := fun θ ↦ by
    have hf_cont : Continuous (fun z ↦ clipVec c (lbGrad μ L θ z)) :=
      (continuous_clipVec hc.le).comp (continuous_lbGrad μ L θ)
    rw [integral_lbDistribution hc hcG θ hf_cont]
    have h0 : lbGrad μ L θ (lbShiftMap L G β θ 0) =
        EuclideanSpace.single 0 ((μ - L * β) * θ 0) := by
      ext i; fin_cases i
      change (lbGrad μ L θ (lbShiftMap L G β θ 0)) 0 =
        (EuclideanSpace.single (0 : Fin 1) ((μ - L * β) * θ 0)) 0
      simp only [lbGrad, lbShiftMap, single_zero_apply_zero]
      ring
    have h1 : lbGrad μ L θ (lbShiftMap L G β θ 1) =
        EuclideanSpace.single 0 ((μ - L * β) * θ 0 + G) := by
      ext i; fin_cases i
      change (lbGrad μ L θ (lbShiftMap L G β θ 1)) 0 =
        (EuclideanSpace.single (0 : Fin 1) ((μ - L * β) * θ 0 + G)) 0
      simp only [lbGrad, lbShiftMap, single_zero_apply_zero, mul_one]
      field_simp [hL.ne']; ring
    rw [h0, h1, hclip_single, hclip_single]
    ext i; fin_cases i
    change ((1 - p) • EuclideanSpace.single (0 : Fin 1) (max (-c) (min c ((μ - L * β) * θ 0))) +
        p • EuclideanSpace.single (0 : Fin 1) (max (-c) (min c ((μ - L * β) * θ 0 + G)))) 0 =
      (EuclideanSpace.single (0 : Fin 1)
        ((1 - p) * max (-c) (min c ((μ - L * β) * θ 0)) +
          p * max (-c) (min c ((μ - L * β) * θ 0 + G)))) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, single_zero_apply_zero, smul_eq_mul]
  refine ⟨hinf_mem, fun θ hθ ↦ ?_⟩
  rw [hclip_eval θ]
  set s : ℝ := (μ - L * β) * θ 0
  have hs_lo : -(G * p) ≤ s := by
    have h1 := mul_le_mul_of_nonneg_left hθ.1 hμ_tilde.le
    rw [lbStableCoord, mul_div_cancel₀ _ hμ_tilde.ne'] at h1
    exact h1
  have hs_hi : s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ_tilde.le hθ.2
  have hp_val : G * p = (G - c) / 2 := by
    dsimp only [p, lbBernoulliProb]; field_simp [hG.ne']
  have hsG_ge_c : c ≤ s + G := by linarith
  have hterm1 : max (-c) (min c (s + G)) = c := by
    rw [min_eq_left hsG_ge_c, max_eq_right (by linarith)]
  have hterm0 : max (-c) (min c s) = max (-c) s := by
    rw [min_eq_right (hs_hi.trans hc.le)]
  rw [hterm0, hterm1]
  have hs_inf_ge_negc : -c < -(c * p / (1 - p)) := by
    have hlt : p < 1 - p := by linarith
    have hdiv : p / (1 - p) < 1 := (div_lt_one h1p).mpr hlt
    have hmul : c * (p / (1 - p)) < c := by nlinarith
    have hrew : c * p / (1 - p) = c * (p / (1 - p)) := by ring
    linarith
  constructor
  · intro hzero
    have h0 : (1 - p) * max (-c) s + p * c = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hzero
      simpa only [single_zero_apply_zero, PiLp.zero_apply] using this
    have hmax_eq : max (-c) s = -(p * c) / (1 - p) := by
      field_simp [h1p.ne']; linarith
    have hs_gt : -c < max (-c) s := by
      rw [hmax_eq]
      have hrew : -(p * c) / (1 - p) = -(c * p / (1 - p)) := by ring
      linarith
    have hs_eq : s = -(p * c) / (1 - p) := by
      rcases le_total s (-c) with hle | hge
      · rw [max_eq_left hle] at hs_gt
        exact absurd hs_gt (lt_irrefl _)
      · rwa [max_eq_right hge] at hmax_eq
    ext i; fin_cases i
    change θ 0 = (lbFixedPoint μ L c G β) 0
    simp only [lbFixedPoint, lbFixedCoord, single_zero_apply_zero]
    have hne1 : 1 - p ≠ 0 := h1p.ne'
    have hne2 : μ - L * β ≠ 0 := hμ_tilde.ne'
    dsimp only [s] at hs_eq
    change θ 0 = -(c * p) / ((1 - p) * (μ - L * β))
    field_simp at hs_eq ⊢
    linarith
  · rintro rfl
    have hs_val : s = -(c * p / (1 - p)) := by
      dsimp only [s, lbFixedPoint, lbFixedCoord]
      rw [single_zero_apply_zero]
      change (μ - L * β) * (-(c * p) / ((1 - p) * (μ - L * β))) = -(c * p / (1 - p))
      field_simp [h1p.ne', hμ_tilde.ne']
    have hmax_s : max (-c) s = s := max_eq_right (hs_val ▸ hs_inf_ge_negc.le)
    rw [hmax_s, hs_val]
    ext i; fin_cases i
    change (EuclideanSpace.single (0 : Fin 1) ((1 - p) * -(c * p / (1 - p)) + p * c)) 0 = 0
    rw [single_zero_apply_zero]
    field_simp [h1p.ne']
    ring

/-- Projected-gradient fixed-point identity for `lbFixedPoint` on `lbConstraintSet`. -/
theorem lbModel_metricProj_fixedPoint {μ L c G β : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hβL : L * β < μ) (hc : 0 < c) (hcG : c < G) (γ : ℝ) :
    Optimization.metricProj (lbConstraintSet μ L c G β)
      (lbFixedPoint μ L c G β -
        γ • ∫ z, clipVec c (lbGrad μ L (lbFixedPoint μ L c G β) z)
          ∂(lbDistribution L c G β (lbFixedPoint μ L c G β))) =
      lbFixedPoint μ L c G β := by
  obtain ⟨hmem, hiff⟩ := lbModel_pcsgd_fixedPoint_iff hμ hμL hβL hc hcG
  have h0 := (hiff _ hmem).mpr rfl
  rw [h0, smul_zero, sub_zero, Optimization.metricProj_eq_self hmem]

/-- **Exact closed-form bias amplification identity (`app:lb`, lines 1045–1048)**:
`‖lbFixedPoint μ L c G β - lbStablePoint μ L c G β‖ ^ 2 =
(G - c) ^ 4 / (4 * (G + c) ^ 2 * (μ - L * β) ^ 2)`. -/
theorem lbModel_sq_dist_eq {μ L c G β : ℝ} (hβL : L * β < μ) (hc : 0 < c) (hcG : c < G) :
    ‖lbFixedPoint μ L c G β - lbStablePoint μ L c G β‖ ^ 2 =
      (G - c) ^ 4 / (4 * (G + c) ^ 2 * (μ - L * β) ^ 2) := by
  have hG : 0 < G := hc.trans hcG
  have hμ_tilde : 0 < μ - L * β := sub_pos.mpr hβL
  have hGne : G ≠ 0 := hG.ne'
  have hμne : μ - L * β ≠ 0 := hμ_tilde.ne'
  have hGc_ne : G + c ≠ 0 := (add_pos hG hc).ne'
  have h1p_eq : 1 - lbBernoulliProb c G = (G + c) / (2 * G) := by
    rw [lbBernoulliProb]; field_simp; ring
  have hdiff : lbFixedCoord μ L c G β - lbStableCoord μ L c G β =
      (G - c) ^ 2 / (2 * (G + c) * (μ - L * β)) := by
    rw [lbFixedCoord, lbStableCoord, h1p_eq, lbBernoulliProb]
    field_simp
    ring
  rw [norm_finOne_eq_abs, sq_abs]
  change ((lbFixedPoint μ L c G β) 0 - (lbStablePoint μ L c G β) 0) ^ 2 = _
  simp only [lbFixedPoint, lbStablePoint, single_zero_apply_zero, hdiff]
  field_simp
  ring

/-- **Repaired Theorem 4 (`thm:lb`, lines 365–372, Appendix C lines 1000–1077)** under
decision-coupled A3: for all `0 < μ ≤ L`, `0 ≤ β < μ / L`, and `0 < c < G`, there exists a
closed convex constraint set `X`, probability distribution map `D`, quadratic loss `ℓ`, and
gradient `g` on `EuclideanSpace ℝ (Fin 1)` satisfying A1, A2, decision-coupled A3, and A5,
with unique performatively stable point `θ_PS ∈ X` and unique PCSGD fixed point `θ_inf ∈ X`
whose squared bias satisfies
`‖θ_inf - θ_PS‖ ^ 2 = (G - c) ^ 4 / (4 * (G + c) ^ 2 * (μ - L * β) ^ 2)`. -/
theorem exists_coupled_pcsgd_bias_lower_bound {μ L c G β : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hβ : 0 ≤ β) (hβL : L * β < μ) (hc : 0 < c) (hcG : c < G) :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1)))
      (D : EuclideanSpace ℝ (Fin 1) → Measure (EuclideanSpace ℝ (Fin 1)))
      (_ : ∀ θ, IsProbabilityMeasure (D θ))
      (ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (θ_PS θ_inf : EuclideanSpace ℝ (Fin 1)),
      IsClosed X ∧ Convex ℝ X ∧ X.Nonempty ∧
      IsExpectedStronglyConvex X D ℓ g μ ∧
      HasLipschitzLossGrad X ℓ g L 0 ∧
      HasCoupledBoundedLossGrad X D g G ∧
      IsW1SensitiveOn X D β ∧
      IsPerformativeStableOn X D ℓ θ_PS ∧
      (∀ θ' ∈ X, IsPerformativeStableOn X D ℓ θ' → θ' = θ_PS) ∧
      θ_inf ∈ X ∧
      (∫ z, clipVec c (g θ_inf z) ∂(D θ_inf)) = 0 ∧
      (∀ θ' ∈ X, (∫ z, clipVec c (g θ' z) ∂(D θ')) = 0 ↔ θ' = θ_inf) ∧
      (∀ γ : ℝ,
        Optimization.metricProj X (θ_inf - γ • ∫ z, clipVec c (g θ_inf z) ∂(D θ_inf)) = θ_inf) ∧
      ‖θ_inf - θ_PS‖ ^ 2 = (G - c) ^ 4 / (4 * (G + c) ^ 2 * (μ - L * β) ^ 2) := by
  obtain ⟨hclosed, hconv, hne⟩ := lbConstraintSet_closed_convex_nonempty hβL hc hcG
  obtain ⟨hps, hps_uniq⟩ := lbModel_isPerformativeStable hμ hμL hβ hβL hc hcG
  obtain ⟨hinf_mem, hinf_iff⟩ := lbModel_pcsgd_fixedPoint_iff hμ hμL hβL hc hcG
  exact ⟨lbConstraintSet μ L c G β, lbDistribution L c G β,
    lbDistribution_isProbabilityMeasure hc hcG, lbLoss μ L, lbGrad μ L,
    lbStablePoint μ L c G β, lbFixedPoint μ L c G β, hclosed, hconv, hne,
    lbModel_isExpectedStronglyConvex hμ hμL hβL hc hcG,
    lbModel_hasLipschitzLossGrad hμ hμL,
    lbModel_hasCoupledBoundedLossGrad hμ hμL hβL hc hcG,
    lbModel_isW1SensitiveOn hβ hc hcG,
    hps, hps_uniq, hinf_mem, (hinf_iff _ hinf_mem).mpr rfl, hinf_iff,
    lbModel_metricProj_fixedPoint hμ hμL hβL hc hcG,
    lbModel_sq_dist_eq hβL hc hcG⟩

end LowerBoundModel

end Papers.arxiv_2404_10995
