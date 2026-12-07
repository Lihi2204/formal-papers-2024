module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ashok Cutkosky, "Adam with
   model exponential moving average is effective for nonconvex optimization", arXiv:2405.18199
   (v2), https://arxiv.org/abs/2405.18199v2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.OnlineConvex.DiscountedFTRL
public import Papers.arxiv_2405_18199.Trajectory

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Stochastic Integrability, Orthogonality, and Linearization along O2NC Trajectories

This module proves stochastic moment bounds, martingale-difference orthogonality, the trajectory
lift of the exponential-step linearization identity, and discounted regret integrability along the
Algorithm 1 trajectory of Ahn and Cutkosky (`arXiv:2405.18199v2`), under standard Lean axioms.

## Main declarations

* `integrable_norm_sq_o2ncG`, `integral_norm_sq_o2ncG_le`, `integrable_o2ncG`,
  `integral_norm_o2ncG_le`: first- and second-moment bounds on stochastic gradients `g_k`.
* `integrable_inner_sub_o2ncG_past_alpha`, `integral_inner_sub_o2ncG_past_alpha_eq_zero`,
  `integral_sum_sub_o2ncG_norm_sq_le`: martingale-difference orthogonality and variance bound for
  discounted gradient-noise sums.
* `integrable_sub_o2ncX_of_integrable_o2ncZ`, `integral_sub_o2ncX_eq_integral_inner`,
  `integrable_inner_o2ncG_o2ncZ`, `integral_inner_o2ncG_o2ncZ_eq`,
  `integrable_discountedRegret_o2nc`: trajectory lift of the exponential-step linearization
  identity and discounted regret integrability.

## Source correspondence

From `main_neurips.tex` (`arXiv:2405.18199v2`):

* Section 3, `\label{def:dregret}`: `Optimization.discountedRegret` (re-exported from
  `PaperLib.Optimization.OnlineConvex.DiscountedFTRL`), `integrable_discountedRegret_o2nc`.
* Section 3 & Appendix A, `\label{lem:o2nc}` & `\label{pf:lem:o2nc}`: stochastic moment bounds,
  martingale-difference orthogonality, and trajectory linearization.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_18199

/-! ### Moment Bounds, Orthogonality, and Trajectory Linearization -/

section StochasticIntegrability

/-- Jensen's inequality for the square function on a probability space:
`(E[f])^2 ≤ E[f^2]`. -/
theorem sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf1 : Integrable f μ)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  set m : ℝ := ∫ ω, f ω ∂μ
  have hsq_nonneg : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub : Integrable (fun ω ↦ f ω ^ 2 - (2 * m) * f ω) μ :=
    hf2.sub (hf1.const_mul (2 * m))
  have hsq_eq : ∫ ω, (f ω - m) ^ 2 ∂μ = (∫ ω, f ω ^ 2 ∂μ) - m ^ 2 := by
    have hfun : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ f ω ^ 2 - (2 * m) * f ω + m ^ 2 := by
      ext ω; ring
    rw [hfun, integral_add hsub (integrable_const _),
      integral_sub hf2 (hf1.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change (∫ ω, f ω ^ 2 ∂μ) - 2 * m * m + m ^ 2 = _
    ring
  linarith

private lemma Assump.integral_norm_sub_le {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ν : Measure 𝒵} {G σ : ℝ} (hF : Assump F x₀ stoGrad ν G σ)
    (a : EuclideanSpace ℝ (Fin d)) :
    ∫ r, ‖stoGrad a r - gradient F a‖ ∂ν ≤ σ := by
  have _ := hF.isProb
  have hmem := hF.memLp_stoGrad_sub a
  have hint1 : Integrable (fun r ↦ ‖stoGrad a r - gradient F a‖) ν :=
    (hmem.integrable one_le_two).norm
  have hint2 : Integrable (fun r ↦ ‖stoGrad a r - gradient F a‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
  have hm_sq : (∫ r, ‖stoGrad a r - gradient F a‖ ∂ν) ^ 2 ≤ σ ^ 2 :=
    (sq_integral_le_integral_sq hint1 hint2).trans (hF.integral_norm_sq_sub_le a)
  have hm_nn : 0 ≤ ∫ r, ‖stoGrad a r - gradient F a‖ ∂ν :=
    integral_nonneg fun _ ↦ norm_nonneg _
  nlinarith [hF.sigma_nonneg]

private lemma Assump.integral_norm_stoGrad_le {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ν : Measure 𝒵} {G σ : ℝ} (hF : Assump F x₀ stoGrad ν G σ)
    (a : EuclideanSpace ℝ (Fin d)) :
    ∫ r, ‖stoGrad a r‖ ∂ν ≤ G + σ := by
  have _ := hF.isProb
  have hint1 : Integrable (fun r ↦ ‖stoGrad a r - gradient F a‖) ν :=
    ((hF.memLp_stoGrad_sub a).integrable one_le_two).norm
  have hle : ∫ r, ‖stoGrad a r‖ ∂ν ≤ ∫ r, (‖stoGrad a r - gradient F a‖ + G) ∂ν := by
    refine integral_mono (hF.integrable_stoGrad a).norm (hint1.add (integrable_const G))
      fun r ↦ ?_
    calc ‖stoGrad a r‖ = ‖(stoGrad a r - gradient F a) + gradient F a‖ := by congr 1; abel
      _ ≤ ‖stoGrad a r - gradient F a‖ + ‖gradient F a‖ := norm_add_le _ _
      _ ≤ ‖stoGrad a r - gradient F a‖ + G := by gcongr; exact hF.gradNorm_le a
  have hadd : ∫ r, (‖stoGrad a r - gradient F a‖ + G) ∂ν =
      (∫ r, ‖stoGrad a r - gradient F a‖ ∂ν) + G := by
    rw [integral_add hint1 (integrable_const G), integral_const, probReal_univ, one_smul]
  linarith [hle, hadd, hF.integral_norm_sub_le a]

private def o2ncXNextFactor {d : ℕ} {𝒵 : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (h : Fin k → ℝ × 𝒵) (α : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (o2ncPrefix x₀ stoGrad β alg k h).1 + α • o2ncZPast x₀ stoGrad β alg k h

private lemma measurable_o2ncXNextFactor {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (x₀ : EuclideanSpace ℝ (Fin d))
    (stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (hsto : Measurable (Function.uncurry stoGrad)) (k : ℕ) :
    Measurable (fun q : (Fin k → ℝ × 𝒵) × ℝ ↦ o2ncXNextFactor x₀ stoGrad β alg k q.1 q.2) :=
  (measurable_fst.comp ((measurable_o2ncPrefix x₀ stoGrad β alg halg hsto k).comp
    measurable_fst)).add
    (measurable_snd.smul ((measurable_o2ncZPast x₀ stoGrad β alg halg hsto k).comp measurable_fst))

private lemma integrable_stoGrad_norm_sq_prod {d : ℕ} {𝒵 H : Type*} [MeasurableSpace 𝒵]
    [MeasurableSpace H] {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ν : Measure 𝒵} {G σ : ℝ} (hF : Assump F x₀ stoGrad ν G σ)
    {μH : Measure H} [IsProbabilityMeasure μH]
    (xMap : H → ℝ → EuclideanSpace ℝ (Fin d)) (hx : Measurable (Function.uncurry xMap)) :
    Integrable (fun q : H × ℝ × 𝒵 ↦ ‖stoGrad (xMap q.1 q.2.1) q.2.2‖ ^ 2)
      (μH.prod ((expMeasure 1).prod ν)) := by
  have _ := hF.isProb
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let ψ : H → ℝ × 𝒵 → ℝ := fun h p ↦ ‖stoGrad (xMap h p.1) p.2‖ ^ 2
  have hm_x : Measurable (fun q : H × ℝ × 𝒵 ↦ xMap q.1 q.2.1) :=
    hx.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hm_ψ : Measurable (Function.uncurry ψ) :=
    (hF.measurable_stoGrad.comp (hm_x.prodMk (measurable_snd.comp measurable_snd))).norm.pow_const 2
  have hinner : ∀ h : H, Integrable (ψ h) ((expMeasure 1).prod ν) := by
    intro h
    have hm_h : Measurable (ψ h) := hm_ψ.of_uncurry_left
    rw [integrable_prod_iff hm_h.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun α ↦ hF.integrable_norm_sq_stoGrad (xMap h α), ?_⟩
    refine Integrable.of_bound hm_h.norm.aestronglyMeasurable.integral_prod_right'
      (G ^ 2 + σ ^ 2) (Eventually.of_forall fun α ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hle := hF.integral_norm_sq_stoGrad_le (xMap h α)
    have hnorm_eq : ∀ r, ‖ψ h (α, r)‖ = ‖stoGrad (xMap h α) r‖ ^ 2 := fun r ↦ by
      simp only [ψ, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖stoGrad (xMap h α) r‖)]
    simpa [hnorm_eq] using hle
  change Integrable (Function.uncurry ψ) (μH.prod ((expMeasure 1).prod ν))
  rw [integrable_prod_iff hm_ψ.aestronglyMeasurable]
  refine ⟨Eventually.of_forall hinner, ?_⟩
  refine Integrable.of_bound hm_ψ.norm.aestronglyMeasurable.integral_prod_right'
    (G ^ 2 + σ ^ 2) (Eventually.of_forall fun h ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  calc ∫ p, ‖ψ h p‖ ∂((expMeasure 1).prod ν)
      = ∫ p, ψ h p ∂((expMeasure 1).prod ν) :=
          integral_congr_ae (Eventually.of_forall fun p ↦ by
            dsimp only
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
    _ = ∫ α, (∫ r, ψ h (α, r) ∂ν) ∂(expMeasure 1) := integral_prod _ (hinner h)
    _ ≤ ∫ _α, (G ^ 2 + σ ^ 2) ∂(expMeasure 1) :=
          integral_mono (hinner h).integral_prod_left (integrable_const _) fun α ↦
            hF.integral_norm_sq_stoGrad_le (xMap h α)
    _ = G ^ 2 + σ ^ 2 := by rw [integral_const, probReal_univ, one_smul]

/-- Square-integrability of `‖o2ncG ... k ω‖ ^ 2` under `o2ncMeasure ν`. -/
theorem integrable_norm_sq_o2ncG {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ν : Measure 𝒵} {G σ : ℝ} (hF : Assump F x₀ stoGrad ν G σ) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (k : ℕ) :
    Integrable (fun ω ↦ ‖o2ncG x₀ stoGrad β alg k ω‖ ^ 2) (o2ncMeasure ν) := by
  have _ := hF.isProb
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hx : Measurable (Function.uncurry (o2ncXNextFactor x₀ stoGrad β alg k)) :=
    measurable_o2ncXNextFactor x₀ stoGrad β alg halg hF.measurable_stoGrad k
  have hprod := integrable_stoGrad_norm_sq_prod hF
    (μH := (o2ncMeasure ν).map (o2ncPast k)) (o2ncXNextFactor x₀ stoGrad β alg k) hx
  have hm_x : Measurable (fun q : (Fin k → ℝ × 𝒵) × ℝ × 𝒵 ↦
      o2ncXNextFactor x₀ stoGrad β alg k q.1 q.2.1) :=
    hx.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hm_φ : Measurable (fun q : (Fin k → ℝ × 𝒵) × ℝ × 𝒵 ↦
      ‖stoGrad (o2ncXNextFactor x₀ stoGrad β alg k q.1 q.2.1) q.2.2‖ ^ 2) :=
    (hF.measurable_stoGrad.comp (hm_x.prodMk (measurable_snd.comp measurable_snd))).norm.pow_const 2
  have heq : (fun ω ↦ ‖o2ncG x₀ stoGrad β alg k ω‖ ^ 2) =
      fun ω ↦ ‖stoGrad (o2ncXNextFactor x₀ stoGrad β alg k (o2ncPast k ω) (ω k).1)
        (ω k).2‖ ^ 2 := by
    ext ω; simp only [o2ncG_eq, o2ncX_succ_eq_factor, o2ncXNextFactor]
  rw [heq]
  exact (integrable_past_prod_exp_noise_iff (f := fun h p ↦
    ‖stoGrad (o2ncXNextFactor x₀ stoGrad β alg k h p.1) p.2‖ ^ 2) k
    hm_φ.aestronglyMeasurable).2 hprod

/-- Second-moment bound `E[‖g_k‖^2] ≤ G^2 + σ^2` under `o2ncMeasure ν`. -/
theorem integral_norm_sq_o2ncG_le {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ν : Measure 𝒵} {G σ : ℝ} (hF : Assump F x₀ stoGrad ν G σ) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (k : ℕ) :
    ∫ ω, ‖o2ncG x₀ stoGrad β alg k ω‖ ^ 2 ∂(o2ncMeasure ν) ≤ G ^ 2 + σ ^ 2 := by
  have _ := hF.isProb
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let f : (Fin k → ℝ × 𝒵) → ℝ → 𝒵 → ℝ := fun h α r ↦
    ‖stoGrad (o2ncXNextFactor x₀ stoGrad β alg k h α) r‖ ^ 2
  have hm_x : Measurable (fun q : (Fin k → ℝ × 𝒵) × ℝ × 𝒵 ↦
      o2ncXNextFactor x₀ stoGrad β alg k q.1 q.2.1) :=
    (measurable_o2ncXNextFactor x₀ stoGrad β alg halg hF.measurable_stoGrad k).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hm : AEStronglyMeasurable (fun q : (Fin k → ℝ × 𝒵) × ℝ × 𝒵 ↦ f q.1 q.2.1 q.2.2)
      (((o2ncMeasure ν).map (o2ncPast k)).prod ((expMeasure 1).prod ν)) :=
    ((hF.measurable_stoGrad.comp
      (hm_x.prodMk (measurable_snd.comp measurable_snd))).norm.pow_const 2).aestronglyMeasurable
  have hint := integrable_norm_sq_o2ncG hF β alg halg k
  have heq : (fun ω ↦ ‖o2ncG x₀ stoGrad β alg k ω‖ ^ 2) =
      fun ω ↦ f (o2ncPast k ω) (ω k).1 (ω k).2 := by
    ext ω; simp only [f, o2ncG_eq, o2ncX_succ_eq_factor, o2ncXNextFactor]
  rw [heq, integral_past_alpha_noise k hm (heq ▸ hint)]
  refine (integral_mono_of_nonneg
    (Eventually.of_forall fun ω ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (integrable_const _) (Eventually.of_forall fun ω ↦ ?_)).trans
    (by rw [integral_const, probReal_univ, one_smul])
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (integrable_const _) (Eventually.of_forall fun α ↦ hF.integral_norm_sq_stoGrad_le _)).trans
    (by rw [integral_const, probReal_univ, one_smul])

/-- Integrability of `‖o2ncG ... k ω‖` under `o2ncMeasure ν`. -/
theorem integrable_norm_o2ncG {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ν : Measure 𝒵} {G σ : ℝ} (hF : Assump F x₀ stoGrad ν G σ) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (k : ℕ) :
    Integrable (fun ω ↦ ‖o2ncG x₀ stoGrad β alg k ω‖) (o2ncMeasure ν) := by
  have _ := hF.isProb
  have hpt : ∀ ω, ‖o2ncG x₀ stoGrad β alg k ω‖ ≤ 1 + ‖o2ncG x₀ stoGrad β alg k ω‖ ^ 2 :=
    fun ω ↦ by nlinarith [sq_nonneg (‖o2ncG x₀ stoGrad β alg k ω‖ - 1)]
  refine ((integrable_const (1 : ℝ)).add (integrable_norm_sq_o2ncG hF β alg halg k)).mono'
    ((measurable_o2ncG x₀ stoGrad β alg halg hF.measurable_stoGrad k).norm.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact hpt ω

/-- Bochner integrability of `o2ncG ... k` under `o2ncMeasure ν`. -/
theorem integrable_o2ncG {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ν : Measure 𝒵} {G σ : ℝ} (hF : Assump F x₀ stoGrad ν G σ) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (k : ℕ) :
    Integrable (o2ncG x₀ stoGrad β alg k) (o2ncMeasure ν) :=
  (integrable_norm_iff
    (measurable_o2ncG x₀ stoGrad β alg halg hF.measurable_stoGrad k).aestronglyMeasurable).1
    (integrable_norm_o2ncG hF β alg halg k)

/-- First-moment bound `E[‖g_k‖] ≤ G + σ` under `o2ncMeasure ν`. -/
theorem integral_norm_o2ncG_le {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ν : Measure 𝒵} {G σ : ℝ} (hF : Assump F x₀ stoGrad ν G σ) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (k : ℕ) :
    ∫ ω, ‖o2ncG x₀ stoGrad β alg k ω‖ ∂(o2ncMeasure ν) ≤ G + σ := by
  have _ := hF.isProb
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let f : (Fin k → ℝ × 𝒵) → ℝ → 𝒵 → ℝ := fun h α r ↦
    ‖stoGrad (o2ncXNextFactor x₀ stoGrad β alg k h α) r‖
  have hm_x : Measurable (fun q : (Fin k → ℝ × 𝒵) × ℝ × 𝒵 ↦
      o2ncXNextFactor x₀ stoGrad β alg k q.1 q.2.1) :=
    (measurable_o2ncXNextFactor x₀ stoGrad β alg halg hF.measurable_stoGrad k).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hm : AEStronglyMeasurable (fun q : (Fin k → ℝ × 𝒵) × ℝ × 𝒵 ↦ f q.1 q.2.1 q.2.2)
      (((o2ncMeasure ν).map (o2ncPast k)).prod ((expMeasure 1).prod ν)) :=
    (hF.measurable_stoGrad.comp
      (hm_x.prodMk (measurable_snd.comp measurable_snd))).norm.aestronglyMeasurable
  have hint := integrable_norm_o2ncG hF β alg halg k
  have heq : (fun ω ↦ ‖o2ncG x₀ stoGrad β alg k ω‖) =
      fun ω ↦ f (o2ncPast k ω) (ω k).1 (ω k).2 := by
    ext ω; simp only [f, o2ncG_eq, o2ncX_succ_eq_factor, o2ncXNextFactor]
  rw [heq, integral_past_alpha_noise k hm (heq ▸ hint)]
  refine (integral_mono_of_nonneg
    (Eventually.of_forall fun ω ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (integrable_const _) (Eventually.of_forall fun ω ↦ ?_)).trans
    (by rw [integral_const, probReal_univ, one_smul])
  refine (integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (integrable_const _) (Eventually.of_forall fun α ↦ hF.integral_norm_stoGrad_le _)).trans
    (by rw [integral_const, probReal_univ, one_smul])

/-- Integrability of `⟪o2ncG k ω, u ω⟫` when `u` is measurable and uniformly norm-bounded. -/
theorem integrable_inner_o2ncG_const {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ν : Measure 𝒵} {G σ : ℝ} (hF : Assump F x₀ stoGrad ν G σ) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (k : ℕ)
    {u : (ℕ → ℝ × 𝒵) → EuclideanSpace ℝ (Fin d)} (hu_meas : Measurable u)
    {D : ℝ} (hu_bd : ∀ ω, ‖u ω‖ ≤ D) :
    Integrable (fun ω ↦ ⟪o2ncG x₀ stoGrad β alg k ω, u ω⟫) (o2ncMeasure ν) := by
  have hm : AEStronglyMeasurable (fun ω ↦ ⟪o2ncG x₀ stoGrad β alg k ω, u ω⟫) (o2ncMeasure ν) :=
    (continuous_inner.measurable.comp
      ((measurable_o2ncG x₀ stoGrad β alg halg hF.measurable_stoGrad k).prodMk hu_meas)
      ).aestronglyMeasurable
  refine ((integrable_norm_o2ncG hF β alg halg k).const_mul |D|).mono' hm
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |⟪o2ncG x₀ stoGrad β alg k ω, u ω⟫|
      ≤ ‖o2ncG x₀ stoGrad β alg k ω‖ * ‖u ω‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖o2ncG x₀ stoGrad β alg k ω‖ * |D| :=
        mul_le_mul_of_nonneg_left ((hu_bd ω).trans (le_abs_self D)) (norm_nonneg _)
    _ = |D| * ‖o2ncG x₀ stoGrad β alg k ω‖ := mul_comm _ _

private lemma inner_sub_stoGrad_integrable_and_le {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ν : Measure 𝒵} {G σ : ℝ} (hF : Assump F x₀ stoGrad ν G σ)
    (x w : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun r ↦ ⟪gradient F x - stoGrad x r, w⟫) ν ∧
      ∫ r, ‖⟪gradient F x - stoGrad x r, w⟫‖ ∂ν ≤ σ * ‖w‖ := by
  have _ := hF.isProb
  have hm : AEStronglyMeasurable (fun r ↦ ⟪gradient F x - stoGrad x r, w⟫) ν :=
    (continuous_inner.measurable.comp
      (((measurable_const.sub (hF.measurable_stoGrad.comp
        (measurable_const.prodMk measurable_id)))).prodMk measurable_const)).aestronglyMeasurable
  have hdom : Integrable (fun r ↦ ‖stoGrad x r - gradient F x‖ * ‖w‖) ν :=
    ((hF.memLp_stoGrad_sub x).integrable one_le_two).norm.mul_const _
  have hbd : ∀ r, ‖⟪gradient F x - stoGrad x r, w⟫‖ ≤ ‖stoGrad x r - gradient F x‖ * ‖w‖ := by
    intro r
    rw [Real.norm_eq_abs, ← norm_neg (stoGrad x r - gradient F x), neg_sub]
    exact abs_real_inner_le_norm _ _
  refine ⟨hdom.mono' hm (Eventually.of_forall hbd), ?_⟩
  calc ∫ r, ‖⟪gradient F x - stoGrad x r, w⟫‖ ∂ν
      ≤ ∫ r, ‖stoGrad x r - gradient F x‖ * ‖w‖ ∂ν :=
          integral_mono (hdom.mono' hm (Eventually.of_forall hbd)).norm hdom hbd
    _ = (∫ r, ‖stoGrad x r - gradient F x‖ ∂ν) * ‖w‖ := integral_mul_const _ _
    _ ≤ σ * ‖w‖ := mul_le_mul_of_nonneg_right (hF.integral_norm_sub_le x) (norm_nonneg _)

private lemma integrable_inner_sub_stoGrad_prod {d : ℕ} {𝒵 H : Type*} [MeasurableSpace 𝒵]
    [MeasurableSpace H] {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ν : Measure 𝒵} {G σ : ℝ} (hF : Assump F x₀ stoGrad ν G σ)
    {μH : Measure H} [IsProbabilityMeasure μH]
    (xMap : H → ℝ → EuclideanSpace ℝ (Fin d)) (hx : Measurable (Function.uncurry xMap))
    (v : H → ℝ → EuclideanSpace ℝ (Fin d)) (hv : Measurable (Function.uncurry v))
    (hv_prod : Integrable (fun q : H × ℝ × 𝒵 ↦ v q.1 q.2.1) (μH.prod ((expMeasure 1).prod ν))) :
    Integrable (fun q : H × ℝ × 𝒵 ↦
      ⟪gradient F (xMap q.1 q.2.1) - stoGrad (xMap q.1 q.2.1) q.2.2, v q.1 q.2.1⟫)
      (μH.prod ((expMeasure 1).prod ν)) := by
  have _ := hF.isProb
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let ψ : H → ℝ × 𝒵 → ℝ := fun h p ↦
    ⟪gradient F (xMap h p.1) - stoGrad (xMap h p.1) p.2, v h p.1⟫
  have hm_x : Measurable (fun q : H × ℝ × 𝒵 ↦ xMap q.1 q.2.1) :=
    hx.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hm_grad : Measurable (gradient F) := measurable_gradient_of_differentiable hF.differentiable
  have hm_e : Measurable (fun q : H × ℝ × 𝒵 ↦
      gradient F (xMap q.1 q.2.1) - stoGrad (xMap q.1 q.2.1) q.2.2) :=
    (hm_grad.comp hm_x).sub
      (hF.measurable_stoGrad.comp (hm_x.prodMk (measurable_snd.comp measurable_snd)))
  have hm_ψ : Measurable (Function.uncurry ψ) :=
    continuous_inner.measurable.comp
      (hm_e.prodMk (hv.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))
  have hinner : ∀ᵐ h ∂μH, Integrable (ψ h) ((expMeasure 1).prod ν) := by
    filter_upwards [hv_prod.prod_right_ae] with h hh
    have hm_h : Measurable (ψ h) := hm_ψ.of_uncurry_left
    have hα_int : Integrable (fun α ↦ v h α) (expMeasure 1) :=
      hh.of_comp_fst (IsProbabilityMeasure.ne_zero ν)
    rw [integrable_prod_iff hm_h.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun α ↦
      (inner_sub_stoGrad_integrable_and_le hF (xMap h α) (v h α)).1, ?_⟩
    refine (hα_int.norm.const_mul σ).mono' hm_h.norm.aestronglyMeasurable.integral_prod_right'
      (Eventually.of_forall fun α ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact (inner_sub_stoGrad_integrable_and_le hF (xMap h α) (v h α)).2
  change Integrable (Function.uncurry ψ) (μH.prod ((expMeasure 1).prod ν))
  rw [integrable_prod_iff hm_ψ.aestronglyMeasurable]
  refine ⟨hinner, ?_⟩
  refine (hv_prod.integral_norm_prod_left.const_mul σ).mono'
    hm_ψ.norm.aestronglyMeasurable.integral_prod_right' ?_
  filter_upwards [hinner, hv_prod.prod_right_ae] with h hh_ψ hh_v
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  calc ∫ p, ‖ψ h p‖ ∂((expMeasure 1).prod ν)
      = ∫ α, (∫ r, ‖ψ h (α, r)‖ ∂ν) ∂(expMeasure 1) := integral_prod _ hh_ψ.norm
    _ ≤ ∫ α, (σ * ‖v h α‖) ∂(expMeasure 1) := by
        refine integral_mono hh_ψ.norm.integral_prod_left
          ((hh_v.of_comp_fst (IsProbabilityMeasure.ne_zero ν)).norm.const_mul σ) fun α ↦ ?_
        exact (inner_sub_stoGrad_integrable_and_le hF (xMap h α) (v h α)).2
    _ = σ * ∫ α, ‖v h α‖ ∂(expMeasure 1) := integral_const_mul _ _
    _ = σ * ∫ p : ℝ × 𝒵, ‖v h p.1‖ ∂((expMeasure 1).prod ν) := by
        rw [integral_prod _ hh_v.norm]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun α ↦ ?_)
        dsimp only
        rw [integral_const, probReal_univ, one_smul]

/-- Integrability of `⟪∇F(x_{k+1}) - g_k, v(past_k, α_k)⟫` whenever `v(past_k, α_k)` is
integrable. -/
theorem integrable_inner_sub_o2ncG_past_alpha {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ν : Measure 𝒵} {G σ : ℝ} (hF : Assump F x₀ stoGrad ν G σ) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (k : ℕ)
    {v : (Fin k → ℝ × 𝒵) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hv_meas : Measurable (Function.uncurry v))
    (hv_int : Integrable (fun ω ↦ v (o2ncPast k ω) (ω k).1) (o2ncMeasure ν)) :
    Integrable (fun ω ↦ ⟪gradient F (o2ncX x₀ stoGrad β alg (k + 1) ω) -
      o2ncG x₀ stoGrad β alg k ω, v (o2ncPast k ω) (ω k).1⟫) (o2ncMeasure ν) := by
  have _ := hF.isProb
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hv_prod : Integrable (fun q : (Fin k → ℝ × 𝒵) × ℝ × 𝒵 ↦ v q.1 q.2.1)
      (((o2ncMeasure ν).map (o2ncPast k)).prod ((expMeasure 1).prod ν)) := by
    have hmv : Measurable (fun q : (Fin k → ℝ × 𝒵) × ℝ × 𝒵 ↦ v q.1 q.2.1) :=
      hv_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    exact (integrable_past_prod_exp_noise_iff (f := fun h p ↦ v h p.1) k
      hmv.aestronglyMeasurable).1 hv_int
  have hx := measurable_o2ncXNextFactor x₀ stoGrad β alg halg hF.measurable_stoGrad k
  have hprod := integrable_inner_sub_stoGrad_prod hF
    (μH := (o2ncMeasure ν).map (o2ncPast k)) (o2ncXNextFactor x₀ stoGrad β alg k) hx v hv_meas
    hv_prod
  have hm_x : Measurable (fun q : (Fin k → ℝ × 𝒵) × ℝ × 𝒵 ↦
      o2ncXNextFactor x₀ stoGrad β alg k q.1 q.2.1) :=
    hx.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hm_grad : Measurable (gradient F) := measurable_gradient_of_differentiable hF.differentiable
  have hm_e : Measurable (fun q : (Fin k → ℝ × 𝒵) × ℝ × 𝒵 ↦
      gradient F (o2ncXNextFactor x₀ stoGrad β alg k q.1 q.2.1) -
        stoGrad (o2ncXNextFactor x₀ stoGrad β alg k q.1 q.2.1) q.2.2) :=
    (hm_grad.comp hm_x).sub
      (hF.measurable_stoGrad.comp (hm_x.prodMk (measurable_snd.comp measurable_snd)))
  have hm_φ : Measurable (fun q : (Fin k → ℝ × 𝒵) × ℝ × 𝒵 ↦
      ⟪gradient F (o2ncXNextFactor x₀ stoGrad β alg k q.1 q.2.1) -
        stoGrad (o2ncXNextFactor x₀ stoGrad β alg k q.1 q.2.1) q.2.2, v q.1 q.2.1⟫) :=
    continuous_inner.measurable.comp
      (hm_e.prodMk (hv_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))
  have heq : (fun ω ↦ ⟪gradient F (o2ncX x₀ stoGrad β alg (k + 1) ω) -
      o2ncG x₀ stoGrad β alg k ω, v (o2ncPast k ω) (ω k).1⟫) =
      fun ω ↦ ⟪gradient F (o2ncXNextFactor x₀ stoGrad β alg k (o2ncPast k ω) (ω k).1) -
        stoGrad (o2ncXNextFactor x₀ stoGrad β alg k (o2ncPast k ω) (ω k).1) (ω k).2,
        v (o2ncPast k ω) (ω k).1⟫ := by
    ext ω; simp only [o2ncG_eq, o2ncX_succ_eq_factor, o2ncXNextFactor]
  rw [heq]
  exact (integrable_past_prod_exp_noise_iff (f := fun h p ↦
    ⟪gradient F (o2ncXNextFactor x₀ stoGrad β alg k h p.1) -
      stoGrad (o2ncXNextFactor x₀ stoGrad β alg k h p.1) p.2, v h p.1⟫)
    k hm_φ.aestronglyMeasurable).2 hprod

/-- Martingale-difference orthogonality: `E[⟪∇F(x_{k+1}) - g_k, v(past_k, α_k)⟫] = 0` for any
integrable measurable function `v` of `(o2ncPast k ω, (ω k).1)`. -/
theorem integral_inner_sub_o2ncG_past_alpha_eq_zero {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ν : Measure 𝒵} {G σ : ℝ} (hF : Assump F x₀ stoGrad ν G σ) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (k : ℕ)
    {v : (Fin k → ℝ × 𝒵) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hv_meas : Measurable (Function.uncurry v))
    (hv_int : Integrable (fun ω ↦ v (o2ncPast k ω) (ω k).1) (o2ncMeasure ν)) :
    ∫ ω, ⟪gradient F (o2ncX x₀ stoGrad β alg (k + 1) ω) -
      o2ncG x₀ stoGrad β alg k ω, v (o2ncPast k ω) (ω k).1⟫ ∂(o2ncMeasure ν) = 0 := by
  have _ := hF.isProb
  let f : (Fin k → ℝ × 𝒵) → ℝ → 𝒵 → ℝ := fun h α r ↦
    ⟪gradient F (o2ncXNextFactor x₀ stoGrad β alg k h α) -
      stoGrad (o2ncXNextFactor x₀ stoGrad β alg k h α) r, v h α⟫
  have hm_x : Measurable (fun q : (Fin k → ℝ × 𝒵) × ℝ × 𝒵 ↦
      o2ncXNextFactor x₀ stoGrad β alg k q.1 q.2.1) :=
    (measurable_o2ncXNextFactor x₀ stoGrad β alg halg hF.measurable_stoGrad k).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hm_grad : Measurable (gradient F) := measurable_gradient_of_differentiable hF.differentiable
  have hm_e : Measurable (fun q : (Fin k → ℝ × 𝒵) × ℝ × 𝒵 ↦
      gradient F (o2ncXNextFactor x₀ stoGrad β alg k q.1 q.2.1) -
        stoGrad (o2ncXNextFactor x₀ stoGrad β alg k q.1 q.2.1) q.2.2) :=
    (hm_grad.comp hm_x).sub
      (hF.measurable_stoGrad.comp (hm_x.prodMk (measurable_snd.comp measurable_snd)))
  have hm : AEStronglyMeasurable (fun q : (Fin k → ℝ × 𝒵) × ℝ × 𝒵 ↦ f q.1 q.2.1 q.2.2)
      (((o2ncMeasure ν).map (o2ncPast k)).prod ((expMeasure 1).prod ν)) :=
    (continuous_inner.measurable.comp
      (hm_e.prodMk (hv_meas.comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))).aestronglyMeasurable
  have hint := integrable_inner_sub_o2ncG_past_alpha hF β alg halg k hv_meas hv_int
  have heq : (fun ω ↦ ⟪gradient F (o2ncX x₀ stoGrad β alg (k + 1) ω) -
      o2ncG x₀ stoGrad β alg k ω, v (o2ncPast k ω) (ω k).1⟫) =
      fun ω ↦ f (o2ncPast k ω) (ω k).1 (ω k).2 := by
    ext ω; simp only [f, o2ncG_eq, o2ncX_succ_eq_factor, o2ncXNextFactor]
  rw [heq, integral_past_alpha_noise k hm (heq ▸ hint)]
  have hzero : ∀ ω α, ∫ r, f (o2ncPast k ω) α r ∂ν = 0 := by
    intro ω α
    let x := o2ncXNextFactor x₀ stoGrad β alg k (o2ncPast k ω) α
    let w := v (o2ncPast k ω) α
    have hsub_int : Integrable (fun r ↦ gradient F x - stoGrad x r) ν :=
      (integrable_const (gradient F x)).sub (hF.integrable_stoGrad x)
    have hcomm : ∫ r, ⟪gradient F x - stoGrad x r, w⟫ ∂ν =
        ⟪∫ r, (gradient F x - stoGrad x r) ∂ν, w⟫ := by
      have hre : ∀ r, ⟪gradient F x - stoGrad x r, w⟫ = innerSL ℝ w (gradient F x - stoGrad x r) :=
        fun r ↦ by rw [innerSL_apply_apply, real_inner_comm]
      have hclm := (innerSL ℝ w).integral_comp_comm hsub_int
      simp_rw [hre]
      rw [hclm, innerSL_apply_apply, real_inner_comm]
    rw [show (fun r ↦ f (o2ncPast k ω) α r) = fun r ↦ ⟪gradient F x - stoGrad x r, w⟫ from rfl,
      hcomm, integral_sub (integrable_const _) (hF.integrable_stoGrad x),
      integral_const, probReal_univ, one_smul, hF.integral_stoGrad x, sub_self, inner_zero_left]
  simp [hzero]

private lemma norm_sub_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] (u v : E) {G : ℝ}
    (hu : ‖u‖ ≤ G) : ‖u - v‖ ^ 2 ≤ 2 * G ^ 2 + 2 * ‖v‖ ^ 2 := by
  have htri : ‖u - v‖ ≤ G + ‖v‖ := (norm_sub_le u v).trans (add_le_add hu le_rfl)
  have hsq : ‖u - v‖ ^ 2 ≤ (G + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have htwo : (G + ‖v‖) ^ 2 ≤ 2 * G ^ 2 + 2 * ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg (G - ‖v‖)]
  exact hsq.trans htwo

/-- Integrability of `‖∇F(x_{s+1}) - g_s‖ ^ 2` under `o2ncMeasure ν`. -/
theorem integrable_norm_sq_sub_o2ncG {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ν : Measure 𝒵} {G σ : ℝ} (hF : Assump F x₀ stoGrad ν G σ) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (s : ℕ) :
    Integrable (fun ω ↦ ‖gradient F (o2ncX x₀ stoGrad β alg (s + 1) ω) -
      o2ncG x₀ stoGrad β alg s ω‖ ^ 2) (o2ncMeasure ν) := by
  have _ := hF.isProb
  have hm_grad : Measurable (gradient F) := measurable_gradient_of_differentiable hF.differentiable
  have hm : AEStronglyMeasurable (fun ω ↦ ‖gradient F (o2ncX x₀ stoGrad β alg (s + 1) ω) -
      o2ncG x₀ stoGrad β alg s ω‖ ^ 2) (o2ncMeasure ν) :=
    (((hm_grad.comp (measurable_o2ncX x₀ stoGrad β alg halg hF.measurable_stoGrad (s + 1))).sub
      (measurable_o2ncG x₀ stoGrad β alg halg hF.measurable_stoGrad s)).norm.pow_const
      2).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ 2 * G ^ 2 + 2 * ‖o2ncG x₀ stoGrad β alg s ω‖ ^ 2)
      (o2ncMeasure ν) :=
    (integrable_const (2 * G ^ 2)).add ((integrable_norm_sq_o2ncG hF β alg halg s).const_mul 2)
  refine hdom.mono' hm (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact norm_sub_sq_le_two_mul _ _ (hF.gradNorm_le _)

/-- Variance bound `E[‖∇F(x_{s+1}) - g_s‖ ^ 2] ≤ σ ^ 2` under `o2ncMeasure ν`. -/
theorem integral_norm_sq_sub_o2ncG_le {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ν : Measure 𝒵} {G σ : ℝ} (hF : Assump F x₀ stoGrad ν G σ) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (s : ℕ) :
    ∫ ω, ‖gradient F (o2ncX x₀ stoGrad β alg (s + 1) ω) -
      o2ncG x₀ stoGrad β alg s ω‖ ^ 2 ∂(o2ncMeasure ν) ≤ σ ^ 2 := by
  have _ := hF.isProb
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let f : (Fin s → ℝ × 𝒵) → ℝ → 𝒵 → ℝ := fun h α r ↦
    ‖gradient F (o2ncXNextFactor x₀ stoGrad β alg s h α) -
      stoGrad (o2ncXNextFactor x₀ stoGrad β alg s h α) r‖ ^ 2
  have hm_x : Measurable (fun q : (Fin s → ℝ × 𝒵) × ℝ × 𝒵 ↦
      o2ncXNextFactor x₀ stoGrad β alg s q.1 q.2.1) :=
    (measurable_o2ncXNextFactor x₀ stoGrad β alg halg hF.measurable_stoGrad s).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hm_grad : Measurable (gradient F) := measurable_gradient_of_differentiable hF.differentiable
  have hm_sto : Measurable (fun q : (Fin s → ℝ × 𝒵) × ℝ × 𝒵 ↦
      stoGrad (o2ncXNextFactor x₀ stoGrad β alg s q.1 q.2.1) q.2.2) :=
    hF.measurable_stoGrad.comp (hm_x.prodMk (measurable_snd.comp measurable_snd))
  have hm : AEStronglyMeasurable (fun q : (Fin s → ℝ × 𝒵) × ℝ × 𝒵 ↦ f q.1 q.2.1 q.2.2)
      (((o2ncMeasure ν).map (o2ncPast s)).prod ((expMeasure 1).prod ν)) :=
    (((hm_grad.comp hm_x).sub hm_sto).norm.pow_const 2).aestronglyMeasurable
  have hint := integrable_norm_sq_sub_o2ncG hF β alg halg s
  have heq : (fun ω ↦ ‖gradient F (o2ncX x₀ stoGrad β alg (s + 1) ω) -
      o2ncG x₀ stoGrad β alg s ω‖ ^ 2) = fun ω ↦ f (o2ncPast s ω) (ω s).1 (ω s).2 := by
    ext ω; simp only [f, o2ncG_eq, o2ncX_succ_eq_factor, o2ncXNextFactor]
  rw [heq, integral_past_alpha_noise s hm (heq ▸ hint)]
  refine (integral_mono_of_nonneg
    (Eventually.of_forall fun ω ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (integrable_const _) (Eventually.of_forall fun ω ↦ ?_)).trans
    (by rw [integral_const, probReal_univ, one_smul])
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (integrable_const _) (Eventually.of_forall fun α ↦ ?_)).trans
    (by rw [integral_const, probReal_univ, one_smul])
  simpa [f, norm_sub_rev] using
    hF.integral_norm_sq_sub_le (o2ncXNextFactor x₀ stoGrad β alg s (o2ncPast s ω) α)

/-- Martingale-difference bound `E[‖∑ s < n, β ^ (n - 1 - s) • (∇F(x_{s+1}) - g_s)‖ ^ 2] ≤
σ ^ 2 / (1 - β ^ 2)` for `0 ≤ β < 1`. -/
theorem integral_sum_sub_o2ncG_norm_sq_le {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ν : Measure 𝒵} {G σ : ℝ} (hF : Assump F x₀ stoGrad ν G σ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (n : ℕ) :
    ∫ ω, ‖∑ s ∈ Finset.range n, β ^ (n - 1 - s) •
      (gradient F (o2ncX x₀ stoGrad β alg (s + 1) ω) -
        o2ncG x₀ stoGrad β alg s ω)‖ ^ 2 ∂(o2ncMeasure ν) ≤ σ ^ 2 / (1 - β ^ 2) := by
  have _ := hF.isProb
  let e : ℕ → (ℕ → ℝ × 𝒵) → EuclideanSpace ℝ (Fin d) := fun s ω ↦
    gradient F (o2ncX x₀ stoGrad β alg (s + 1) ω) - o2ncG x₀ stoGrad β alg s ω
  have hm_grad : Measurable (gradient F) := measurable_gradient_of_differentiable hF.differentiable
  have hm_e : ∀ s, Measurable (e s) := fun s ↦
    (hm_grad.comp (measurable_o2ncX x₀ stoGrad β alg halg hF.measurable_stoGrad (s + 1))).sub
      (measurable_o2ncG x₀ stoGrad β alg halg hF.measurable_stoGrad s)
  have hint_inner : ∀ s j, Integrable (fun ω ↦ ⟪e s ω, e j ω⟫) (o2ncMeasure ν) := by
    intro s j
    have hm : AEStronglyMeasurable (fun ω ↦ ⟪e s ω, e j ω⟫) (o2ncMeasure ν) :=
      (continuous_inner.measurable.comp ((hm_e s).prodMk (hm_e j))).aestronglyMeasurable
    have hdom : Integrable (fun ω ↦ (‖e s ω‖ ^ 2 + ‖e j ω‖ ^ 2) / 2) (o2ncMeasure ν) :=
      ((integrable_norm_sq_sub_o2ncG hF β alg halg s).add
        (integrable_norm_sq_sub_o2ncG hF β alg halg j)).div_const 2
    refine hdom.mono' hm (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |⟪e s ω, e j ω⟫| ≤ ‖e s ω‖ * ‖e j ω‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖e s ω‖ ^ 2 + ‖e j ω‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖e s ω‖ - ‖e j ω‖)]
  have horth : ∀ {s j : ℕ}, j < s → ∫ ω, ⟪e s ω, e j ω⟫ ∂(o2ncMeasure ν) = 0 := by
    intro s j hjs
    let v : (Fin s → ℝ × 𝒵) → ℝ → EuclideanSpace ℝ (Fin d) := fun h _ ↦
      gradient F (o2ncPrefix x₀ stoGrad β alg (j + 1)
        (fun i : Fin (j + 1) ↦ h ⟨i.1, by omega⟩)).1 -
        (o2ncPrefix x₀ stoGrad β alg s h).2 ⟨j, hjs⟩
    have hv_meas : Measurable (Function.uncurry v) := by
      have hsub : Measurable (fun h : Fin s → ℝ × 𝒵 ↦
          fun i : Fin (j + 1) ↦ h ⟨i.1, by omega⟩) :=
        Measurable.of_eval fun i ↦ measurable_pi_apply _
      have h1 : Measurable (fun h : Fin s → ℝ × 𝒵 ↦
          gradient F (o2ncPrefix x₀ stoGrad β alg (j + 1)
            (fun i : Fin (j + 1) ↦ h ⟨i.1, by omega⟩)).1) :=
        hm_grad.comp (measurable_fst.comp
          ((measurable_o2ncPrefix x₀ stoGrad β alg halg hF.measurable_stoGrad (j + 1)).comp hsub))
      have h2 : Measurable (fun h : Fin s → ℝ × 𝒵 ↦
          (o2ncPrefix x₀ stoGrad β alg s h).2 ⟨j, hjs⟩) := by
        let idx : Fin s := ⟨j, hjs⟩
        have hpi : Measurable (fun f : Fin s → EuclideanSpace ℝ (Fin d) ↦ f idx) :=
          measurable_pi_apply idx
        exact hpi.comp (measurable_snd.comp
          (measurable_o2ncPrefix x₀ stoGrad β alg halg hF.measurable_stoGrad s))
      exact (h1.sub h2).comp measurable_fst
    have hv_eq : (fun ω ↦ v (o2ncPast s ω) (ω s).1) = e j := by
      ext ω; simp only [v, e]
      rw [← o2ncX_le_eq_factor x₀ stoGrad β alg (by omega : j + 1 ≤ s) ω,
        ← o2ncG_eq_factor x₀ stoGrad β alg hjs ω]
    have hv_eq_pt : ∀ ω, v (o2ncPast s ω) (ω s).1 = e j ω := congr_fun hv_eq
    have hv_int : Integrable (fun ω ↦ v (o2ncPast s ω) (ω s).1) (o2ncMeasure ν) := by
      rw [hv_eq]
      have hdom : Integrable (fun ω ↦ G + ‖o2ncG x₀ stoGrad β alg j ω‖) (o2ncMeasure ν) :=
        (integrable_const G).add (integrable_norm_o2ncG hF β alg halg j)
      refine hdom.mono' (hm_e j).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      exact (norm_sub_le _ _).trans (by gcongr; exact hF.gradNorm_le _)
    have hzero := integral_inner_sub_o2ncG_past_alpha_eq_zero hF β alg halg s hv_meas hv_int
    simpa [e, hv_eq_pt] using hzero
  have hexpand : ∀ ω, ‖∑ s ∈ Finset.range n, β ^ (n - 1 - s) • e s ω‖ ^ 2 =
      ∑ s ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (β ^ (n - 1 - s) * β ^ (n - 1 - j)) * ⟪e s ω, e j ω⟫ := by
    intro ω
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  change ∫ ω, ‖∑ s ∈ Finset.range n, β ^ (n - 1 - s) • e s ω‖ ^ 2 ∂(o2ncMeasure ν) ≤
    σ ^ 2 / (1 - β ^ 2)
  simp_rw [hexpand]
  rw [integral_finsetSum (Finset.range n) (fun s _ ↦ integrable_finsetSum (Finset.range n)
    fun j _ ↦ (hint_inner s j).const_mul _)]
  have hsum_eq :
      ∑ s ∈ Finset.range n, ∫ ω, ∑ j ∈ Finset.range n,
          (β ^ (n - 1 - s) * β ^ (n - 1 - j)) * ⟪e s ω, e j ω⟫ ∂(o2ncMeasure ν) =
        ∑ s ∈ Finset.range n, ∑ j ∈ Finset.range n,
          (β ^ (n - 1 - s) * β ^ (n - 1 - j)) * ∫ ω, ⟪e s ω, e j ω⟫ ∂(o2ncMeasure ν) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [integral_finsetSum (Finset.range n) (fun j _ ↦ (hint_inner s j).const_mul _)]
    refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  rw [hsum_eq]
  have hterm : ∀ s ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (β ^ (n - 1 - s) * β ^ (n - 1 - j)) * ∫ ω, ⟪e s ω, e j ω⟫ ∂(o2ncMeasure ν) ≤
      (β ^ 2) ^ (n - 1 - s) * σ ^ 2 := by
    intro s hs
    have hdiag : (β ^ (n - 1 - s) * β ^ (n - 1 - s)) * ∫ ω, ⟪e s ω, e s ω⟫ ∂(o2ncMeasure ν) ≤
        (β ^ 2) ^ (n - 1 - s) * σ ^ 2 := by
      have hpow : β ^ (n - 1 - s) * β ^ (n - 1 - s) = (β ^ 2) ^ (n - 1 - s) := by ring
      rw [hpow]
      simp_rw [real_inner_self_eq_norm_sq]
      exact mul_le_mul_of_nonneg_left (integral_norm_sq_sub_o2ncG_le hF β alg halg s)
        (pow_nonneg (sq_nonneg β) _)
    have hsum_ite : ∑ j ∈ Finset.range n,
        (if j = s then (β ^ 2) ^ (n - 1 - s) * σ ^ 2 else 0) =
        (β ^ 2) ^ (n - 1 - s) * σ ^ 2 := by
      simp [Finset.sum_ite_eq', hs]
    rw [← hsum_ite]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rcases lt_trichotomy j s with hlt | rfl | hgt
    · rw [horth hlt, mul_zero, ite_eq_right hlt.ne]
    · simpa using hdiag
    · have hzero : ∫ ω, ⟪e s ω, e j ω⟫ ∂(o2ncMeasure ν) = 0 := by
        have hcomm : (fun ω ↦ ⟪e s ω, e j ω⟫) = fun ω ↦ ⟪e j ω, e s ω⟫ := by
          ext ω; exact real_inner_comm _ _
        rw [hcomm]
        exact horth hgt
      rw [hzero, mul_zero, ite_eq_right hgt.ne']
  have hgeom : ∑ s ∈ Finset.range n, (β ^ 2) ^ (n - 1 - s) * σ ^ 2 ≤ σ ^ 2 / (1 - β ^ 2) := by
    have hβ2_lt : β ^ 2 < 1 := by nlinarith
    have hne : β ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hβ2_lt.ne
    have hne' : 1 - β ^ 2 ≠ 0 := sub_ne_zero.2 hβ2_lt.ne'
    have hrev : ∑ s ∈ Finset.range n, (β ^ 2) ^ (n - 1 - s) =
        ∑ j ∈ Finset.range n, (β ^ 2) ^ j := by
      simpa using Finset.sum_range_reflect (fun j ↦ (β ^ 2) ^ j) n
    rw [← Finset.sum_mul, hrev, geom_sum_eq hβ2_lt.ne]
    have hfrac : ((β ^ 2) ^ n - 1) / (β ^ 2 - 1) = (1 - (β ^ 2) ^ n) / (1 - β ^ 2) := by
      field_simp [hne, hne']; ring
    rw [hfrac, mul_comm _ (σ ^ 2), mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (sub_pos.2 hβ2_lt).le
    have hnn : 0 ≤ (β ^ 2) ^ n := pow_nonneg (sq_nonneg β) n
    nlinarith [sq_nonneg σ]
  exact (Finset.sum_le_sum hterm).trans hgeom

/-- Integrability of `F (x_{k+1}) - F (x_k)` whenever `o2ncZ k` is integrable. -/
theorem integrable_sub_o2ncX_of_integrable_o2ncZ {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ν : Measure 𝒵} {G σ : ℝ} (hF : Assump F x₀ stoGrad ν G σ) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (k : ℕ)
    (hz : Integrable (o2ncZ x₀ stoGrad β alg k) (o2ncMeasure ν)) :
    Integrable (fun ω ↦ F (o2ncX x₀ stoGrad β alg (k + 1) ω) -
      F (o2ncX x₀ stoGrad β alg k ω)) (o2ncMeasure ν) := by
  have _ := hF.isProb
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hz_past : Integrable (o2ncZPast x₀ stoGrad β alg k) ((o2ncMeasure ν).map (o2ncPast k)) := by
    have hm_z : AEStronglyMeasurable (o2ncZPast x₀ stoGrad β alg k)
        ((o2ncMeasure ν).map (o2ncPast k)) :=
      (measurable_o2ncZPast x₀ stoGrad β alg halg hF.measurable_stoGrad k).aestronglyMeasurable
    exact (integrable_map_measure hm_z (measurable_o2ncPast k).aemeasurable).2 hz
  have hα_int : Integrable (fun p : ℝ × 𝒵 ↦ |p.1|) ((expMeasure 1).prod ν) := by
    have h1 : Integrable (fun α : ℝ ↦ |α|) (expMeasure 1) := by
      simpa using (TauCeti.Probability.integrable_pow_expMeasure one_pos 1).norm
    exact h1.comp_fst ν
  have hprod : Integrable (fun q : (Fin k → ℝ × 𝒵) × ℝ × 𝒵 ↦
      (G * ‖o2ncZPast x₀ stoGrad β alg k q.1‖) * |q.2.1|)
      (((o2ncMeasure ν).map (o2ncPast k)).prod ((expMeasure 1).prod ν)) :=
    (hz_past.norm.const_mul G).mul_prod hα_int
  have hm_dom : AEStronglyMeasurable
      (fun q : (Fin k → ℝ × 𝒵) × ℝ × 𝒵 ↦ (G * ‖o2ncZPast x₀ stoGrad β alg k q.1‖) * |q.2.1|)
      (((o2ncMeasure ν).map (o2ncPast k)).prod ((expMeasure 1).prod ν)) :=
    (((measurable_o2ncZPast x₀ stoGrad β alg halg hF.measurable_stoGrad k).comp
      measurable_fst).norm.const_mul G |>.mul
      ((measurable_fst.comp measurable_snd).norm)).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ (G * ‖o2ncZ x₀ stoGrad β alg k ω‖) * |(ω k).1|)
      (o2ncMeasure ν) :=
    (integrable_past_prod_exp_noise_iff (f := fun h p ↦
      (G * ‖o2ncZPast x₀ stoGrad β alg k h‖) * |p.1|) k hm_dom).2 hprod
  have hm_diff : AEStronglyMeasurable
      (fun ω ↦ F (o2ncX x₀ stoGrad β alg (k + 1) ω) - F (o2ncX x₀ stoGrad β alg k ω))
      (o2ncMeasure ν) :=
    ((hF.differentiable.continuous.measurable.comp
      (measurable_o2ncX x₀ stoGrad β alg halg hF.measurable_stoGrad (k + 1))).sub
      (hF.differentiable.continuous.measurable.comp
        (measurable_o2ncX x₀ stoGrad β alg halg hF.measurable_stoGrad k))).aestronglyMeasurable
  refine hdom.mono' hm_diff (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, o2ncX_succ]
  have hftc := hF.wellBehaved (o2ncX x₀ stoGrad β alg k ω)
    (o2ncX x₀ stoGrad β alg k ω + (ω k).1 • o2ncZ x₀ stoGrad β alg k ω)
  simp only [add_sub_cancel_left] at hftc
  rw [hftc, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := G * ‖o2ncZ x₀ stoGrad β alg k ω‖ * |(ω k).1|) fun t _ ↦ ?_).trans_eq ?_
  · calc ‖⟪gradient F (o2ncX x₀ stoGrad β alg k ω + t • ((ω k).1 • o2ncZ x₀ stoGrad β alg k ω)),
          (ω k).1 • o2ncZ x₀ stoGrad β alg k ω⟫‖
        ≤ ‖gradient F _‖ * ‖(ω k).1 • o2ncZ x₀ stoGrad β alg k ω‖ := abs_real_inner_le_norm _ _
      _ = ‖gradient F _‖ * (|(ω k).1| * ‖o2ncZ x₀ stoGrad β alg k ω‖) := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ G * (|(ω k).1| * ‖o2ncZ x₀ stoGrad β alg k ω‖) :=
          mul_le_mul_of_nonneg_right (hF.gradNorm_le _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      _ = G * ‖o2ncZ x₀ stoGrad β alg k ω‖ * |(ω k).1| := by ring
  · simp only [sub_zero, abs_one, mul_one]

/-- Integrability of `⟪∇F(x_{k+1}), z_k⟫` whenever `o2ncZ k` is integrable. -/
theorem integrable_inner_gradient_o2ncX_o2ncZ {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ν : Measure 𝒵} {G σ : ℝ} (hF : Assump F x₀ stoGrad ν G σ) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (k : ℕ)
    (hz : Integrable (o2ncZ x₀ stoGrad β alg k) (o2ncMeasure ν)) :
    Integrable (fun ω ↦ ⟪gradient F (o2ncX x₀ stoGrad β alg (k + 1) ω),
      o2ncZ x₀ stoGrad β alg k ω⟫) (o2ncMeasure ν) := by
  have hm_grad : Measurable (gradient F) := measurable_gradient_of_differentiable hF.differentiable
  have hm : AEStronglyMeasurable (fun ω ↦ ⟪gradient F (o2ncX x₀ stoGrad β alg (k + 1) ω),
      o2ncZ x₀ stoGrad β alg k ω⟫) (o2ncMeasure ν) :=
    (continuous_inner.measurable.comp
      ((hm_grad.comp (measurable_o2ncX x₀ stoGrad β alg halg hF.measurable_stoGrad (k + 1))).prodMk
        (measurable_o2ncZ x₀ stoGrad β alg halg hF.measurable_stoGrad k))).aestronglyMeasurable
  refine (hz.norm.const_mul G).mono' hm (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hF.gradNorm_le _) (norm_nonneg _))

/-- Trajectory lift of `integral_sub_expMeasure_eq_integral_inner_div`:
`E[F(x_{k+1}) - F(x_k)] = E[⟪∇F(x_{k+1}), z_k⟫]`. -/
theorem integral_sub_o2ncX_eq_integral_inner {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ν : Measure 𝒵} {G σ : ℝ} (hF : Assump F x₀ stoGrad ν G σ) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (k : ℕ)
    (hz : Integrable (o2ncZ x₀ stoGrad β alg k) (o2ncMeasure ν)) :
    ∫ ω, (F (o2ncX x₀ stoGrad β alg (k + 1) ω) - F (o2ncX x₀ stoGrad β alg k ω))
        ∂(o2ncMeasure ν) =
      ∫ ω, ⟪gradient F (o2ncX x₀ stoGrad β alg (k + 1) ω),
        o2ncZ x₀ stoGrad β alg k ω⟫ ∂(o2ncMeasure ν) := by
  have _ := hF.isProb
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let fL : (Fin k → ℝ × 𝒵) → ℝ → 𝒵 → ℝ := fun h α _ ↦
    F ((o2ncPrefix x₀ stoGrad β alg k h).1 + α • o2ncZPast x₀ stoGrad β alg k h) -
      F (o2ncPrefix x₀ stoGrad β alg k h).1
  let fR : (Fin k → ℝ × 𝒵) → ℝ → 𝒵 → ℝ := fun h α _ ↦
    ⟪gradient F ((o2ncPrefix x₀ stoGrad β alg k h).1 + α • o2ncZPast x₀ stoGrad β alg k h),
      o2ncZPast x₀ stoGrad β alg k h⟫
  have hm_pref := measurable_o2ncPrefix x₀ stoGrad β alg halg hF.measurable_stoGrad k
  have hm_z := measurable_o2ncZPast x₀ stoGrad β alg halg hF.measurable_stoGrad k
  have hm_x : Measurable (fun q : (Fin k → ℝ × 𝒵) × ℝ × 𝒵 ↦
      (o2ncPrefix x₀ stoGrad β alg k q.1).1 + q.2.1 • o2ncZPast x₀ stoGrad β alg k q.1) :=
    (measurable_fst.comp (hm_pref.comp measurable_fst)).add
      ((measurable_fst.comp measurable_snd).smul (hm_z.comp measurable_fst))
  have hmL : AEStronglyMeasurable (fun q : (Fin k → ℝ × 𝒵) × ℝ × 𝒵 ↦ fL q.1 q.2.1 q.2.2)
      (((o2ncMeasure ν).map (o2ncPast k)).prod ((expMeasure 1).prod ν)) :=
    ((hF.differentiable.continuous.measurable.comp hm_x).sub
      (hF.differentiable.continuous.measurable.comp
        (measurable_fst.comp (hm_pref.comp measurable_fst)))).aestronglyMeasurable
  have hm_grad : Measurable (gradient F) := measurable_gradient_of_differentiable hF.differentiable
  have hmR : AEStronglyMeasurable (fun q : (Fin k → ℝ × 𝒵) × ℝ × 𝒵 ↦ fR q.1 q.2.1 q.2.2)
      (((o2ncMeasure ν).map (o2ncPast k)).prod ((expMeasure 1).prod ν)) :=
    (continuous_inner.measurable.comp
      ((hm_grad.comp hm_x).prodMk (hm_z.comp measurable_fst))).aestronglyMeasurable
  have hL_int := integrable_sub_o2ncX_of_integrable_o2ncZ hF β alg halg k hz
  have hR_int := integrable_inner_gradient_o2ncX_o2ncZ hF β alg halg k hz
  have heqL : (fun ω ↦ F (o2ncX x₀ stoGrad β alg (k + 1) ω) -
      F (o2ncX x₀ stoGrad β alg k ω)) = fun ω ↦ fL (o2ncPast k ω) (ω k).1 (ω k).2 := by
    ext ω; dsimp only [fL]
    rw [o2ncX_succ_eq_factor]; rfl
  have heqR : (fun ω ↦ ⟪gradient F (o2ncX x₀ stoGrad β alg (k + 1) ω),
      o2ncZ x₀ stoGrad β alg k ω⟫) = fun ω ↦ fR (o2ncPast k ω) (ω k).1 (ω k).2 := by
    ext ω; dsimp only [fR]
    rw [o2ncX_succ_eq_factor, o2ncZ_eq_factor]
  rw [heqL, heqR, integral_past_alpha_noise k hmL (heqL ▸ hL_int),
    integral_past_alpha_noise k hmR (heqR ▸ hR_int)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  have hconstL : ∀ α, ∫ _r, fL (o2ncPast k ω) α _r ∂ν =
      F ((o2ncPrefix x₀ stoGrad β alg k (o2ncPast k ω)).1 +
        α • o2ncZPast x₀ stoGrad β alg k (o2ncPast k ω)) -
        F (o2ncPrefix x₀ stoGrad β alg k (o2ncPast k ω)).1 := fun α ↦ by
    rw [integral_const, probReal_univ, one_smul]
  have hconstR : ∀ α, ∫ _r, fR (o2ncPast k ω) α _r ∂ν =
      ⟪gradient F ((o2ncPrefix x₀ stoGrad β alg k (o2ncPast k ω)).1 +
        α • o2ncZPast x₀ stoGrad β alg k (o2ncPast k ω)),
        o2ncZPast x₀ stoGrad β alg k (o2ncPast k ω)⟫ := fun α ↦ by
    rw [integral_const, probReal_univ, one_smul]
  simp_rw [hconstL, hconstR]
  have hlem := integral_sub_expMeasure_eq_integral_inner_div one_pos hF.differentiable
    hF.wellBehaved hF.gradNorm_le (o2ncPrefix x₀ stoGrad β alg k (o2ncPast k ω)).1
    (o2ncZPast x₀ stoGrad β alg k (o2ncPast k ω))
  simpa only [div_one] using hlem

/-- Integrability of `⟪o2ncG k ω, o2ncZ k ω⟫` whenever `o2ncZ k` is integrable. -/
theorem integrable_inner_o2ncG_o2ncZ {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ν : Measure 𝒵} {G σ : ℝ} (hF : Assump F x₀ stoGrad ν G σ) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (k : ℕ)
    (hz : Integrable (o2ncZ x₀ stoGrad β alg k) (o2ncMeasure ν)) :
    Integrable (fun ω ↦ ⟪o2ncG x₀ stoGrad β alg k ω, o2ncZ x₀ stoGrad β alg k ω⟫)
      (o2ncMeasure ν) := by
  have h1 := integrable_inner_gradient_o2ncX_o2ncZ hF β alg halg k hz
  have h2 := integrable_inner_sub_o2ncG_past_alpha hF β alg halg k
    (v := fun h _ ↦ o2ncZPast x₀ stoGrad β alg k h)
    ((measurable_o2ncZPast x₀ stoGrad β alg halg hF.measurable_stoGrad k).comp measurable_fst) hz
  have heq : (fun ω ↦ ⟪o2ncG x₀ stoGrad β alg k ω, o2ncZ x₀ stoGrad β alg k ω⟫) =
      fun ω ↦ ⟪gradient F (o2ncX x₀ stoGrad β alg (k + 1) ω), o2ncZ x₀ stoGrad β alg k ω⟫ -
        ⟪gradient F (o2ncX x₀ stoGrad β alg (k + 1) ω) - o2ncG x₀ stoGrad β alg k ω,
          o2ncZPast x₀ stoGrad β alg k (o2ncPast k ω)⟫ := by
    ext ω; rw [← o2ncZ_eq_factor, inner_sub_left]; ring
  rw [heq]
  exact h1.sub h2

/-- Equality `E[⟪g_k, z_k⟫] = E[⟪∇F(x_{k+1}), z_k⟫]` whenever `o2ncZ k` is integrable. -/
theorem integral_inner_o2ncG_o2ncZ_eq {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ν : Measure 𝒵} {G σ : ℝ} (hF : Assump F x₀ stoGrad ν G σ) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (k : ℕ)
    (hz : Integrable (o2ncZ x₀ stoGrad β alg k) (o2ncMeasure ν)) :
    ∫ ω, ⟪o2ncG x₀ stoGrad β alg k ω, o2ncZ x₀ stoGrad β alg k ω⟫ ∂(o2ncMeasure ν) =
      ∫ ω, ⟪gradient F (o2ncX x₀ stoGrad β alg (k + 1) ω),
        o2ncZ x₀ stoGrad β alg k ω⟫ ∂(o2ncMeasure ν) := by
  have h1 := integrable_inner_gradient_o2ncX_o2ncZ hF β alg halg k hz
  have h2 := integrable_inner_sub_o2ncG_past_alpha hF β alg halg k
    (v := fun h _ ↦ o2ncZPast x₀ stoGrad β alg k h)
    ((measurable_o2ncZPast x₀ stoGrad β alg halg hF.measurable_stoGrad k).comp measurable_fst) hz
  have h0 := integral_inner_sub_o2ncG_past_alpha_eq_zero hF β alg halg k
    (v := fun h _ ↦ o2ncZPast x₀ stoGrad β alg k h)
    ((measurable_o2ncZPast x₀ stoGrad β alg halg hF.measurable_stoGrad k).comp measurable_fst) hz
  have heq : (fun ω ↦ ⟪o2ncG x₀ stoGrad β alg k ω, o2ncZ x₀ stoGrad β alg k ω⟫) =
      fun ω ↦ ⟪gradient F (o2ncX x₀ stoGrad β alg (k + 1) ω), o2ncZ x₀ stoGrad β alg k ω⟫ -
        ⟪gradient F (o2ncX x₀ stoGrad β alg (k + 1) ω) - o2ncG x₀ stoGrad β alg k ω,
          o2ncZPast x₀ stoGrad β alg k (o2ncPast k ω)⟫ := by
    ext ω; rw [← o2ncZ_eq_factor, inner_sub_left]; ring
  rw [heq, integral_sub h1 h2, h0, sub_zero]

/-- Integrability of the discounted regret `Optimization.discountedRegret` along the Algorithm 1
trajectory against any measurable norm-bounded comparator `u`. -/
theorem integrable_discountedRegret_o2nc {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {stoGrad : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {ν : Measure 𝒵} {G σ : ℝ} (hF : Assump F x₀ stoGrad ν G σ) (β : ℝ)
    (alg : (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (halg : ∀ k, Measurable (alg k)) (T : ℕ)
    (hz_int : ∀ k < T, Integrable (o2ncZ x₀ stoGrad β alg k) (o2ncMeasure ν))
    {u : (ℕ → ℝ × 𝒵) → EuclideanSpace ℝ (Fin d)} (hu_meas : Measurable u)
    {D : ℝ} (hu_bd : ∀ ω, ‖u ω‖ ≤ D) :
    Integrable (fun ω ↦ Optimization.discountedRegret β
      (fun s ↦ o2ncG x₀ stoGrad β alg s ω) (fun s ↦ o2ncZ x₀ stoGrad β alg s ω) T (u ω))
      (o2ncMeasure ν) := by
  simp_rw [Optimization.discountedRegret_def, inner_sub_right]
  refine integrable_finsetSum (Finset.range T) fun s hs ↦ ?_
  have hsT : s < T := Finset.mem_range.1 hs
  exact ((integrable_inner_o2ncG_o2ncZ hF β alg halg s (hz_int s hsT)).sub
    (integrable_inner_o2ncG_const hF β alg halg s hu_meas hu_bd)).const_mul _

end StochasticIntegrability

end Papers.arxiv_2405_18199

end
